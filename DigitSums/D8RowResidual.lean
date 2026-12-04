import Mathlib
import DigitSums.D8Coverage
import DigitSums.D8Assembly
import DigitSums.D8CorZ

/-!
# D8 Section 6.4: Row 5 of Theorem 6.31, Theorem `pvcc-thm:residual` (work package D8-RES)

Paper: `notes/round4-2026-11-25/papers-staging/D8-central-without-note/central_without_the_note.tex`,
Subsection `pv-sec-conjC`, Theorem `pvcc-thm:residual` (line ~1847), Proposition `pvcc-prop:hbot`
(line ~1782), Lemma `pvcc-lem:double-collar` (line ~1739).

* Part 1. Parameter check. `not_residual_of_neg`: for `κ < 0` (and `C₀, C₄ > 0`) the shared
  statement `D8Coverage.Residual κ C₀ C₄` is FALSE (`n = 4^k` satisfies Row 5 since
  `T(4^k) = 1 > L^κ`). For `κ ≥ 0` the families `4^m`, `2^k - 1` (`T ≤ 1`) are excluded by
  `T(n) > L^κ ≥ 1`. The paper's `κ = min(c₂/20, 1/4)` is positive, which is what is used below.
* Part 2. The named gaps: Proposition `pvcc-prop:hbot` (`PropHbot`), and the second paragraph of
  the proof of Theorem `pvcc-thm:residual` (`PeelTransfer`: Taylor expansion, exceptional set,
  Wiener expansion of `F_hi F_mid P_{D_0}`, Proposition hbot per frequency).
* Part 3. The first paragraph of the proof (pure combinatorics), Lean-checked:
  `T(n; [0, 0.26L)) > ½ L^κ` (`row5_T0`), the pigeonhole runs (`exists_run`), and the full
  configuration (`row5_config`).
* Part 4. `residual_of`: `CorZ → PropHbot κ → PeelTransfer κ C₄ → Residual κ C₀ C₄` for `κ > 0`,
  `C₀, C₄ > 0`, and `residual_of_vinogradov` (Corollary Z from `VinogradovDavenport`).
-/

set_option autoImplicit false

namespace DigitSums.D8RowResidual

open Finset Real ArithmeticFunction DigitSums DigitSums.D8Coverage DigitSums.D8Interfaces
open Filter Topology

/-! ## Part 1: `Residual` is false for `κ < 0` -/

theorem bit_two_pow (m j : ℕ) : bit (2 ^ m) j = if j = m then 1 else 0 := by
  unfold bit
  rcases lt_trichotomy j m with h | h | h
  · rw [if_neg (by omega), Nat.pow_div h.le (by norm_num)]
    obtain ⟨k, hk⟩ : ∃ k, m - j = k + 1 := ⟨m - j - 1, by omega⟩
    rw [hk, pow_succ]; simp
  · subst h; simp
  · rw [if_neg (by omega), Nat.div_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) h)]

theorem bit_two_pow_ne {m j : ℕ} (h : bit (2 ^ m) j ≠ bit (2 ^ m) (j + 1)) :
    j = m ∨ j + 1 = m := by
  rw [bit_two_pow, bit_two_pow] at h
  by_contra hc; push Not at hc
  rw [if_neg hc.1, if_neg hc.2] at h; exact h rfl

/-- **`D8Coverage.Residual` is false for `κ < 0`** (with `C₀, C₄ > 0`): `n = 4^k`, `L = 2k + 1`
has `T(n) = 1 > L^κ` and no transition in the two windows of Row 5, so it satisfies Row 5, but
`primeSum (4^k) = 0` for `k ≥ 2`. So the parameter range `κ ≥ 0` is needed; the paper's
`κ = min(c₂/20, 1/4) > 0`. -/
theorem not_residual_of_neg {κ C₀ C₄ : ℝ} (hκ : κ < 0) (hC₀ : 0 < C₀) (hC₄ : 0 < C₄) :
    ¬ Residual κ C₀ C₄ := by
  rintro ⟨L₀, hL₀⟩
  set k := L₀ + 4 with hk
  set L := 2 * k + 1 with hLdef
  have hLr : (2 : ℝ) ≤ (L : ℝ) := by
    have : 2 ≤ L := by omega
    exact_mod_cast this
  have hlog : 0 < Real.log L := Real.log_pos (by linarith)
  have hn : InRange (2 ^ (2 * k)) L :=
    ⟨by simp [hLdef], Nat.pow_lt_pow_right (by norm_num) (by omega)⟩
  have hrow : Row5 κ C₀ C₄ (2 ^ (2 * k)) L := by
    refine ⟨?_, ?_, ?_⟩
    · have h1 : (L : ℝ) ^ κ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by linarith) hκ
      have h2 : 1 ≤ Ttot (2 ^ (2 * k)) L := by
        unfold Ttot Tj
        apply card_pos.2
        refine ⟨2 * k - 1, ?_⟩
        simp only [mem_filter, mem_range]
        refine ⟨by omega, by positivity, ?_, ?_⟩
        · have : 2 * k - 1 + 1 < L := by omega
          have h' : ((2 * k - 1 + 1 : ℕ) : ℝ) < (L : ℝ) := by exact_mod_cast this
          push_cast at h'; simpa using h'
        · rw [bit_two_pow, bit_two_pow, if_neg (by omega), if_pos (by omega)]; simp
      have : (1 : ℝ) ≤ (Ttot (2 ^ (2 * k)) L : ℝ) := by exact_mod_cast h2
      linarith
    · have hc : (1 : ℝ) ≤ (cLog6 L : ℝ) := by
        have : 0 < cLog6 L := Nat.ceil_pos.2 (by positivity)
        exact_mod_cast this
      have h0 : Tj (2 ^ (2 * k)) L ((L : ℝ) / 2) ((L : ℝ) - cLog6 L) = 0 := by
        unfold Tj
        rw [card_eq_zero, filter_eq_empty_iff]
        rintro j - ⟨-, h2, h3⟩
        have hj := bit_two_pow_ne h3
        have : (j : ℝ) + 1 < 2 * k := by
          have : (L : ℝ) = 2 * k + 1 := by simp [hLdef]
          linarith
        rcases hj with h | h
        · have : ((j : ℕ) : ℝ) = 2 * k := by rw [h]; push_cast; ring
          linarith
        · have : ((j + 1 : ℕ) : ℝ) = 2 * k := by rw [h]; push_cast; ring
          push_cast at this; linarith
      rw [h0]; simp; positivity
    · have h0 : Tj (2 ^ (2 * k)) L (0.26 * L) ((L : ℝ) / 2) = 0 := by
        unfold Tj
        rw [card_eq_zero, filter_eq_empty_iff]
        rintro j - ⟨-, h2, h3⟩
        have hj := bit_two_pow_ne h3
        have hL' : (L : ℝ) = 2 * k + 1 := by simp [hLdef]
        have hk2 : (4 : ℝ) ≤ k := by
          have : 4 ≤ k := by omega
          exact_mod_cast this
        rcases hj with h | h
        · have : ((j : ℕ) : ℝ) = 2 * k := by rw [h]; push_cast; ring
          rw [hL'] at h2; linarith
        · have : ((j + 1 : ℕ) : ℝ) = 2 * k := by rw [h]; push_cast; ring
          push_cast at this; rw [hL'] at h2; linarith
      rw [h0]; simp; positivity
  have hb := hL₀ L (by omega) _ hn hrow
  unfold ConjCBound at hb
  rw [D8Assembly.primeSum_four_pow (by omega)] at hb
  have : 0 < 0.05 * ((2 ^ (2 * k) : ℕ) : ℝ) / Real.sqrt L :=
    div_pos (by positivity) (Real.sqrt_pos.2 (by linarith))
  linarith


/-! ## Part 3a: counting lemmas -/

/-- `T(n; [A, B))` with natural endpoints, as a count over naturals. -/
theorem Tj_nat (n L A B : ℕ) : Tj n L A B =
    ((range L).filter (fun j => A ≤ j ∧ j + 1 < B ∧ bit n j ≠ bit n (j + 1))).card := by
  unfold Tj
  congr 1
  apply filter_congr
  intro j _
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨by exact_mod_cast h1, by exact_mod_cast h2, h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨by exact_mod_cast h1, by exact_mod_cast h2, h3⟩

/-- The top window `[L - c, L)` has at most `c` transitions. -/
theorem Tj_top_le (n L c : ℕ) : Tj n L ((L : ℝ) - c) L ≤ c := by
  unfold Tj
  calc _ ≤ (Ico (L - c) L).card := by
        apply card_le_card
        intro j hj
        simp only [mem_filter, mem_range] at hj
        simp only [mem_Ico]
        refine ⟨?_, hj.1⟩
        have h := hj.2.1
        have : (L : ℝ) ≤ ((j + c : ℕ) : ℝ) := by push_cast; linarith
        have : L ≤ j + c := by exact_mod_cast this
        omega
    _ ≤ c := by simp; omega

/-- No transition in `[A, B)` means `n` is constant on `[A, B)`. -/
theorem const_of_no_trans {n A B : ℕ}
    (h : ∀ j, A ≤ j → j + 1 < B → bit n j = bit n (j + 1)) :
    ∀ i, A ≤ i → i < B → bit n i = bit n A := by
  intro i hAi hiB
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hAi
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [← ih (by omega) (by omega), ← add_assoc]
    exact (h (A + d) (by omega) (by omega)).symm

/-- **Pigeonhole for runs.** If `[A, B) ⊂ [0, L)` contains at most `T` transitions of `n`, it
contains a constant run `[a', b')` with `(b' - a')(T + 1) ≥ B - A`. -/
theorem exists_run (n L : ℕ) : ∀ (T A B : ℕ), A < B → B ≤ L → Tj n L A B ≤ T →
    ∃ a' b', A ≤ a' ∧ a' < b' ∧ b' ≤ B ∧ B - A ≤ (b' - a') * (T + 1) ∧
      ∀ i, a' ≤ i → i < b' → bit n i = bit n a' := by
  intro T
  induction T with
  | zero =>
    intro A B hAB hBL hT
    refine ⟨A, B, le_rfl, hAB, le_rfl, by simp, const_of_no_trans ?_⟩
    intro j h1 h2
    by_contra hne
    have : 0 < Tj n L A B := by
      rw [Tj_nat]; exact card_pos.2 ⟨j, by simp only [mem_filter, mem_range]; exact ⟨by omega, h1, h2, hne⟩⟩
    omega
  | succ T ih =>
    intro A B hAB hBL hT
    by_cases hno : ∀ j, A ≤ j → j + 1 < B → bit n j = bit n (j + 1)
    · refine ⟨A, B, le_rfl, hAB, le_rfl, ?_, const_of_no_trans hno⟩
      have : B - A ≤ (B - A) * (T + 1 + 1) := Nat.le_mul_of_pos_right _ (by omega)
      exact this
    · push Not at hno
      classical
      have hex : ∃ j, A ≤ j ∧ j + 1 < B ∧ bit n j ≠ bit n (j + 1) := by
        obtain ⟨j, h1, h2, h3⟩ := hno; exact ⟨j, h1, h2, h3⟩
      set j0 := Nat.find hex with hj0
      obtain ⟨hj1, hj2, hj3⟩ := Nat.find_spec hex
      have hmin : ∀ j, A ≤ j → j + 1 < j0 + 1 → bit n j = bit n (j + 1) := by
        intro j h1 h2
        by_contra hne
        exact Nat.find_min hex (by omega : j < j0) ⟨h1, by omega, hne⟩
      have hconst := const_of_no_trans hmin
      -- `Tj A B ≥ Tj (j0+1) B + 1`
      have hcount : Tj n L (j0 + 1 : ℕ) B + 1 ≤ Tj n L A B := by
        rw [Tj_nat, Tj_nat]
        have hnot : j0 ∉ (range L).filter
            (fun j => j0 + 1 ≤ j ∧ j + 1 < B ∧ bit n j ≠ bit n (j + 1)) := by
          simp
        rw [← card_insert_of_notMem hnot]
        apply card_le_card
        intro j hj
        simp only [mem_insert, mem_filter, mem_range] at hj ⊢
        rcases hj with rfl | hj
        · exact ⟨by omega, hj1, hj2, hj3⟩
        · exact ⟨hj.1, by omega, hj.2.2⟩
      obtain ⟨a', b', ha1, ha2, ha3, ha4, ha5⟩ :=
        ih (j0 + 1) B (by omega) hBL (by omega)
      by_cases hbig : B - A ≤ (j0 + 1 - A) * (T + 1 + 1)
      · exact ⟨A, j0 + 1, le_rfl, by omega, by omega, hbig, hconst⟩
      · refine ⟨a', b', by omega, ha2, ha3, ?_, ha5⟩
        push Not at hbig
        by_contra hc
        push Not at hc
        -- `y ≤ x + ℓ m'`, `x m < y`, `ℓ m < y` with `m = m' + 1` is impossible
        have e1 : B - A = (j0 + 1 - A) + (B - (j0 + 1)) := by omega
        set x := j0 + 1 - A
        set ℓ := b' - a'
        set y := B - A
        have h1 : y ≤ x + ℓ * (T + 1) := by rw [e1]; omega
        have h2 : y * (T + 1 + 1) ≤ x * (T + 1 + 1) + ℓ * (T + 1) * (T + 1 + 1) := by
          have := Nat.mul_le_mul_right (T + 1 + 1) h1
          rw [add_mul] at this; exact this
        have h3 : ℓ * (T + 1) * (T + 1 + 1) < y * (T + 1) := by
          rw [mul_assoc, mul_comm (T + 1) (T + 1 + 1), ← mul_assoc]
          exact Nat.mul_lt_mul_of_pos_right hc (by omega)
        nlinarith

/-- `(ln L)^k ≤ ε L^κ` for large `L` (`κ > 0`). -/
theorem eventually_logpow_le {κ : ℝ} (hκ : 0 < κ) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, Real.log L ^ k ≤ ε * (L : ℝ) ^ κ := by
  have h := (isLittleO_log_rpow_rpow_atTop (k : ℝ) hκ).bound hε
  have h' := tendsto_natCast_atTop_atTop.eventually (h.and (eventually_ge_atTop (1 : ℝ)))
  filter_upwards [h'] with L ⟨hL, h1⟩
  rw [Real.rpow_natCast, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hL
  exact (le_abs_self _).trans hL

/-- **Paper: proof of Theorem `pvcc-thm:residual`, first paragraph, the display for `T_0`.**
For `κ > 0` and `L` large, every `n` satisfying Row 5 has `T(n; [0, 0.26L)) > ½ L^κ`
(the paper: `> L^κ - C₄(ln L)^13 - C₀(ln L)^4 - ⌈(ln L)^6⌉ - 3 > ½ L^κ`). -/
theorem row5_T0 {κ C₀ C₄ : ℝ} (hκ : 0 < κ) :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ n : ℕ, Row5 κ C₀ C₄ n L →
      (1 / 2 : ℝ) * (L : ℝ) ^ κ < (Tj n L 0 (0.26 * L) : ℝ) := by
  set M := |C₀| + |C₄| + 5 with hM
  have hM0 : 0 < M := by positivity
  obtain ⟨L₁, hL₁⟩ := eventually_atTop.1 ((eventually_logpow_le hκ 13
    (by positivity : (0 : ℝ) < 1 / (2 * M))).and (eventually_ge_atTop 3))
  refine ⟨L₁, fun L hL n hr => ?_⟩
  obtain ⟨hlp, hL3⟩ := hL₁ L hL
  obtain ⟨h1, h2, h3⟩ := hr
  have hL3r : (3 : ℝ) ≤ L := by exact_mod_cast hL3
  have hl1 : 1 ≤ Real.log L := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9; linarith
  set l := Real.log L
  set a : ℝ := 0.26 * L
  -- splitting `[0, L)`
  have s1 := Tj_split n L 0 a L
  have s2 := Tj_split n L a ((L : ℝ) / 2) L
  have s3 := Tj_split n L ((L : ℝ) / 2) ((L : ℝ) - cLog6 L) L
  have s4 := Tj_top_le n L (cLog6 L)
  have hc : (cLog6 L : ℝ) ≤ l ^ 6 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hT : (Ttot n L : ℝ) ≤ Tj n L 0 a + Tj n L a ((L : ℝ) / 2) +
      Tj n L ((L : ℝ) / 2) ((L : ℝ) - cLog6 L) + cLog6 L + 3 := by
    unfold Ttot
    have : Tj n L 0 L ≤ Tj n L 0 a + Tj n L a ((L : ℝ) / 2) +
        Tj n L ((L : ℝ) / 2) ((L : ℝ) - cLog6 L) + cLog6 L + 3 := by omega
    exact_mod_cast this
  have hp4 : l ^ 4 ≤ l ^ 13 := pow_le_pow_right₀ hl1 (by norm_num)
  have hp6 : l ^ 6 ≤ l ^ 13 := pow_le_pow_right₀ hl1 (by norm_num)
  have hp0 : 1 ≤ l ^ 13 := one_le_pow₀ hl1
  have hb : C₄ * l ^ 13 + C₀ * l ^ 4 + (l ^ 6 + 1) + 3 ≤ M * l ^ 13 := by
    have e1 : C₄ * l ^ 13 ≤ |C₄| * l ^ 13 :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
    have e2 : C₀ * l ^ 4 ≤ |C₀| * l ^ 13 :=
      (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)).trans
        (mul_le_mul_of_nonneg_left hp4 (abs_nonneg _))
    rw [hM]; nlinarith
  have hMl : M * l ^ 13 ≤ (1 / 2) * (L : ℝ) ^ κ := by
    have := mul_le_mul_of_nonneg_left hlp hM0.le
    calc M * l ^ 13 ≤ M * (1 / (2 * M) * (L : ℝ) ^ κ) := this
      _ = (1 / 2) * (L : ℝ) ^ κ := by field_simp
  linarith

/-! ## Part 3b: the configuration of the first paragraph of the proof -/

/-- `ρ₁ = ⌊L/(ln L)^5⌋`, `ρ₂ = ⌊L/(ln L)^14⌋`, `⌈ln L⌉`. -/
noncomputable def rho1 (L : ℕ) : ℕ := ⌊(L : ℝ) / Real.log L ^ 5⌋₊
noncomputable def rho2 (L : ℕ) : ℕ := ⌊(L : ℝ) / Real.log L ^ 14⌋₊
noncomputable def cLn (L : ℕ) : ℕ := ⌈Real.log L⌉₊

/-- **The output of the first paragraph of the proof of Theorem `pvcc-thm:residual`.**
Two constant runs `[a₁, b₁) ⊂ [L/2, L - ⌈(ln L)^6⌉)` (digit `d₁`) and
`[a₂, b₂) ⊂ [0.26L, 0.35L)` (digit `d₂`) with the lengths of Lemma `pvcc-lem:double-collar`
(`b_i - a_i ≥ 4ρ_i + 200⌈ln L⌉`, `ρ₁ = ⌊L/(ln L)^5⌋`, `ρ₂ = ⌊L/(ln L)^14⌋`, both `≥ 1`), and,
with `a₁' = a₁ + 3ρ₁`, `t = a₂ + 3ρ₂`: `T_top = T(n; [b₁, L)) ≤ 2(ln L)^6`,
`T_mid = T(n; [b₂, a₁')) ≤ 2C₄(ln L)^13`, `T_0 = T(n; [0, t-1)) ≥ ½L^κ`. -/
def Config (κ C₄ : ℝ) (n L a₁ b₁ a₂ b₂ d₁ d₂ : ℕ) : Prop :=
  d₁ ≤ 1 ∧ d₂ ≤ 1 ∧
  (∀ i, a₁ ≤ i → i < b₁ → bit n i = d₁) ∧ (∀ i, a₂ ≤ i → i < b₂ → bit n i = d₂) ∧
  (L : ℝ) / 2 ≤ a₁ ∧ b₁ + cLog6 L ≤ L ∧ 0.26 * (L : ℝ) ≤ a₂ ∧ (b₂ : ℝ) ≤ 0.35 * L ∧
  1 ≤ rho1 L ∧ 1 ≤ rho2 L ∧
  a₁ + 4 * rho1 L + 200 * cLn L ≤ b₁ ∧ a₂ + 4 * rho2 L + 200 * cLn L ≤ b₂ ∧
  (Tj n L b₁ L : ℝ) ≤ 2 * Real.log L ^ 6 ∧
  (Tj n L b₂ (a₁ + 3 * rho1 L) : ℝ) ≤ 2 * C₄ * Real.log L ^ 13 ∧
  (1 / 2 : ℝ) * (L : ℝ) ^ κ ≤ (Tj n L 0 (((a₂ + 3 * rho2 L : ℕ) : ℝ) - 1) : ℝ)

theorem eventually_log_ge (X : ℝ) : ∀ᶠ L : ℕ in atTop, X ≤ Real.log L :=
  (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop X)

/-- A run of length `ℓ` found by pigeonhole in a window of length `≥ W` with at most `T ≤ C l^k`
transitions (`l ≥ 1`) has `W ≤ ℓ (C + 1) l^k`. -/
theorem run_len {W ℓ T C l : ℝ} {k : ℕ} (hl : 1 ≤ l) (_hC : 0 ≤ C) (hℓ : 0 ≤ ℓ)
    (hW : W ≤ ℓ * (T + 1)) (hT : T ≤ C * l ^ k) : W ≤ ℓ * ((C + 1) * l ^ k) := by
  have : T + 1 ≤ (C + 1) * l ^ k := by
    have := one_le_pow₀ (n := k) hl; nlinarith
  exact hW.trans (mul_le_mul_of_nonneg_left this hℓ)


theorem len_of {ℓ ρ c W Q : ℝ} (hQ : 0 < Q) (h1 : W ≤ ℓ * Q) (h2 : 4 * ρ * Q ≤ W / 2)
    (h3 : 200 * c * Q ≤ W / 2) : 4 * ρ + 200 * c ≤ ℓ := by
  by_contra h; push Not at h
  have : (4 * ρ + 200 * c) * Q > ℓ * Q := mul_lt_mul_of_pos_right h hQ
  nlinarith

theorem k3_gen {ρ l L C M : ℝ} {k : ℕ} (hρ : 0 ≤ ρ) (hl : 0 ≤ l) (hle : ρ * l ^ (k + 1) ≤ L)
    (hCl : (C + 1) * M ≤ l) : ρ * ((C + 1) * l ^ k) * M ≤ L := by
  calc ρ * ((C + 1) * l ^ k) * M = ρ * l ^ k * ((C + 1) * M) := by ring
    _ ≤ ρ * l ^ k * l := mul_le_mul_of_nonneg_left hCl (by positivity)
    _ = ρ * l ^ (k + 1) := by ring
    _ ≤ L := hle

theorem k4_gen {c l L C D : ℝ} {k : ℕ} (hl : 1 ≤ l) (hc : c ≤ l + 1) (_hc0 : 0 ≤ c) (hC : 0 ≤ C)
    (hCD : C + 1 ≤ D) (hk : k + 1 ≤ 14) (h14 : l ^ 14 * (10 ^ 4 * D) ≤ L) :
    200 * c * ((C + 1) * l ^ k) * 25 ≤ L := by
  have hlk : l ^ (k + 1) ≤ l ^ 14 := pow_le_pow_right₀ hl hk
  have hc2 : c ≤ 2 * l := by linarith
  have hD : 0 ≤ D := by linarith
  calc 200 * c * ((C + 1) * l ^ k) * 25 = 5000 * (c * (C + 1) * l ^ k) := by ring
    _ ≤ 5000 * ((2 * l) * D * l ^ k) := by
        gcongr
    _ = 10 ^ 4 * D * l ^ (k + 1) := by ring
    _ ≤ 10 ^ 4 * D * l ^ 14 := by gcongr
    _ ≤ L := by linarith

theorem top_aux {C l : ℝ} (hl : C + 2 ≤ l) (hC : 0 ≤ C) (hl1 : 1 ≤ l) : C * l ^ 4 + 2 ≤ l ^ 6 := by
  have h4 : 1 ≤ l ^ 4 := one_le_pow₀ hl1
  have h2 : l ≤ l ^ 2 := by nlinarith
  calc C * l ^ 4 + 2 ≤ C * l ^ 4 + 2 * l ^ 4 := by linarith
    _ = (C + 2) * l ^ 4 := by ring
    _ ≤ l ^ 2 * l ^ 4 := mul_le_mul_of_nonneg_right (hl.trans h2) (by positivity)
    _ = l ^ 6 := by ring

theorem mid_aux {C₀ C₄ l : ℝ} (hC₄ : 0 < C₄) (hq : (C₀ + 1) / C₄ ≤ l) (hl1 : 1 ≤ l) :
    C₀ * l ^ 4 + 1 ≤ C₄ * l ^ 13 := by
  rw [div_le_iff₀ hC₄] at hq
  have h4 : 1 ≤ l ^ 4 := one_le_pow₀ hl1
  have h8 : 1 ≤ l ^ 8 := one_le_pow₀ hl1
  have h9 : l ≤ l ^ 9 := by
    have : l ^ 9 = l * l ^ 8 := by ring
    rw [this]; nlinarith
  have hq' : C₀ + 1 ≤ C₄ * l ^ 9 := hq.trans (by nlinarith)
  calc C₀ * l ^ 4 + 1 ≤ (C₀ + 1) * l ^ 4 := by nlinarith
    _ ≤ C₄ * l ^ 9 * l ^ 4 := mul_le_mul_of_nonneg_right hq' (by positivity)
    _ = C₄ * l ^ 13 := by ring

-- the proof below is long; the heartbeat budget is raised for it only
set_option maxHeartbeats 1000000 in
/-- **Paper: proof of Theorem `pvcc-thm:residual`, first paragraph** ("By the pigeonhole
principle, … `T_0 > ½ L^κ`"). For `κ, C₀, C₄ > 0` and `L` large, every `n` satisfying Row 5
has the configuration `Config` (runs, lengths, `T_top`, `T_mid`, `T_0`). -/
theorem row5_config {κ C₀ C₄ : ℝ} (hκ : 0 < κ) (hC₀ : 0 < C₀) (hC₄ : 0 < C₄) :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ n : ℕ, Row5 κ C₀ C₄ n L →
      ∃ a₁ b₁ a₂ b₂ d₁ d₂ : ℕ, Config κ C₄ n L a₁ b₁ a₂ b₂ d₁ d₂ := by
  obtain ⟨LT, hLT⟩ := row5_T0 (C₀ := C₀) (C₄ := C₄) hκ
  set ε : ℝ := 1 / (10 ^ 4 * (C₀ + C₄ + 2)) with hε
  have hε0 : 0 < ε := by positivity
  set X : ℝ := 100 * (C₀ + C₄ + 2) + (C₀ + 1) / C₄ + 10 with hX
  have ev1 := eventually_logpow_le (κ := 1) one_pos 14 hε0
  obtain ⟨L₁, hL₁⟩ := eventually_atTop.1 ((ev1.and (eventually_log_ge X)).and
    (eventually_ge_atTop LT))
  refine ⟨L₁, fun L hL n hr => ?_⟩
  obtain ⟨⟨hlp, hlX⟩, hLLT⟩ := hL₁ L hL
  rw [Real.rpow_one] at hlp
  have hT0 := hLT L hLLT n hr
  obtain ⟨-, hr2, hr3⟩ := hr
  set l := Real.log L with hl
  have hX10 : 10 ≤ X := by
    have : 0 ≤ (C₀ + 1) / C₄ := by positivity
    rw [hX]; nlinarith
  have hl10 : 10 ≤ l := hX10.trans hlX
  have hl1 : 1 ≤ l := by linarith
  have hl0 : 0 < l := by linarith
  have hLpos : (0 : ℝ) < L := by
    by_contra h; push Not at h
    have : (L : ℝ) = 0 := le_antisymm h (Nat.cast_nonneg L)
    rw [hl, this, Real.log_zero] at hl10; linarith
  have hεle : ε * (L : ℝ) ≤ L / (10 ^ 4 * (C₀ + C₄ + 2)) := by rw [hε]; ring_nf; rfl
  have hp14 : l ^ 14 * (10 ^ 4 * (C₀ + C₄ + 2)) ≤ L := by
    have := hlp.trans hεle
    rwa [le_div_iff₀ (by positivity)] at this
  have hl5_14 : l ^ 5 ≤ l ^ 14 := pow_le_pow_right₀ hl1 (by norm_num)
  have hl6_14 : l ^ 6 ≤ l ^ 14 := pow_le_pow_right₀ hl1 (by norm_num)
  have hl13_14 : l ^ 13 ≤ l ^ 14 := pow_le_pow_right₀ hl1 (by norm_num)
  have hl14big : 10 ^ 14 ≤ l ^ 14 := pow_le_pow_left₀ (by norm_num) hl10 14
  have hL2e4 : l ^ 14 * (2 * 10 ^ 4) ≤ L := le_trans (by nlinarith) hp14
  -- `ρ`'s
  have hρ2le : (rho2 L : ℝ) * l ^ 14 ≤ L := by
    have := Nat.floor_le (a := (L : ℝ) / l ^ 14) (by positivity)
    unfold rho2; rw [← hl]; rwa [le_div_iff₀ (by positivity)] at this
  have hρ1le : (rho1 L : ℝ) * l ^ 5 ≤ L := by
    have := Nat.floor_le (a := (L : ℝ) / l ^ 5) (by positivity)
    unfold rho1; rw [← hl]; rwa [le_div_iff₀ (by positivity)] at this
  have hρ2one : 1 ≤ rho2 L := by
    unfold rho2; rw [← hl]
    apply Nat.le_floor; rw [Nat.cast_one, le_div_iff₀ (by positivity)]; nlinarith
  have hρ1one : 1 ≤ rho1 L := by
    unfold rho1; rw [← hl]
    apply Nat.le_floor; rw [Nat.cast_one, le_div_iff₀ (by positivity)]; nlinarith
  have hcLn : (cLn L : ℝ) ≤ l + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hc6 : (cLog6 L : ℝ) ≤ l ^ 6 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hc6L : cLog6 L ≤ L := by
    have : (cLog6 L : ℝ) ≤ L := by nlinarith
    exact_mod_cast this
  -- Run 1 in `[⌈L/2⌉, L - ⌈(ln L)^6⌉)`
  set A₁ := ⌈(L : ℝ) / 2⌉₊
  set B₁ := L - cLog6 L
  have hB₁r : (B₁ : ℝ) = L - cLog6 L := by rw [Nat.cast_sub hc6L]
  have hA₁r : (A₁ : ℝ) < L / 2 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hA₁r' : (L : ℝ) / 2 ≤ A₁ := Nat.le_ceil _
  have hW1 : (L : ℝ) / 3 ≤ (B₁ : ℝ) - A₁ := by rw [hB₁r]; nlinarith
  have hAB1 : A₁ < B₁ := by
    have : (A₁ : ℝ) < B₁ := by linarith [show (0 : ℝ) < L / 3 by positivity]
    exact_mod_cast this
  have hm1 : Tj n L A₁ B₁ ≤ Tj n L ((L : ℝ) / 2) ((L : ℝ) - cLog6 L) :=
    Tj_mono' hA₁r' (le_of_eq hB₁r)
  have hTr1 : (Tj n L A₁ B₁ : ℝ) < C₀ * l ^ 4 :=
    lt_of_le_of_lt (by exact_mod_cast hm1) hr2
  obtain ⟨a₁, b₁, ha₁, hab₁, hb₁, hlen₁, hc₁⟩ := exists_run n L ⌊C₀ * l ^ 4⌋₊ A₁ B₁ hAB1
    (by omega) (Nat.le_floor hTr1.le)
  -- Run 2 in `[⌈0.26L⌉, ⌊0.35L⌋)`
  set A₂ := ⌈0.26 * (L : ℝ)⌉₊
  set B₂ := ⌊0.35 * (L : ℝ)⌋₊
  have hA₂r : (A₂ : ℝ) < 0.26 * L + 1 := Nat.ceil_lt_add_one (by positivity)
  have hA₂r' : 0.26 * (L : ℝ) ≤ A₂ := Nat.le_ceil _
  have hB₂r : 0.35 * (L : ℝ) - 1 < B₂ := Nat.sub_one_lt_floor _
  have hB₂r' : (B₂ : ℝ) ≤ 0.35 * L := Nat.floor_le (by positivity)
  have hW2 : 0.08 * (L : ℝ) ≤ (B₂ : ℝ) - A₂ := by nlinarith
  have hAB2 : A₂ < B₂ := by
    have : (A₂ : ℝ) < B₂ := by linarith [show (0 : ℝ) < 0.08 * L by positivity]
    exact_mod_cast this
  have hB₂L : B₂ ≤ L := by
    have : (B₂ : ℝ) ≤ L := by linarith
    exact_mod_cast this
  have hB₂half : (B₂ : ℝ) ≤ L / 2 := by linarith
  have hm2 : Tj n L A₂ B₂ ≤ Tj n L (0.26 * L) ((L : ℝ) / 2) := Tj_mono' hA₂r' hB₂half
  have hTr2 : (Tj n L A₂ B₂ : ℝ) < C₄ * l ^ 13 :=
    lt_of_le_of_lt (by exact_mod_cast hm2) hr3
  obtain ⟨a₂, b₂, ha₂, hab₂, hb₂, hlen₂, hc₂⟩ := exists_run n L ⌊C₄ * l ^ 13⌋₊ A₂ B₂ hAB2
    hB₂L (Nat.le_floor hTr2.le)
  -- lengths
  have hlen₁r : (B₁ : ℝ) - A₁ ≤ ((b₁ : ℝ) - a₁) * (⌊C₀ * l ^ 4⌋₊ + 1) := by
    have h := (Nat.cast_le (α := ℝ)).2 hlen₁
    push_cast [Nat.cast_sub hAB1.le, Nat.cast_sub hab₁.le] at h; exact h
  have hlen₂r : (B₂ : ℝ) - A₂ ≤ ((b₂ : ℝ) - a₂) * (⌊C₄ * l ^ 13⌋₊ + 1) := by
    have h := (Nat.cast_le (α := ℝ)).2 hlen₂
    push_cast [Nat.cast_sub hAB2.le, Nat.cast_sub hab₂.le] at h; exact h
  have hab₁r : (a₁ : ℝ) < b₁ := by exact_mod_cast hab₁
  have hab₂r : (a₂ : ℝ) < b₂ := by exact_mod_cast hab₂
  have hlX' : 100 * (C₀ + C₄ + 2) ≤ l := by
    have : 0 ≤ (C₀ + 1) / C₄ := by positivity
    linarith
  have hD : 0 < C₀ + C₄ + 2 := by positivity
  have hρ1r0 : (0 : ℝ) ≤ rho1 L := Nat.cast_nonneg _
  have hρ2r0 : (0 : ℝ) ≤ rho2 L := Nat.cast_nonneg _
  have hcLn0 : (0 : ℝ) ≤ cLn L := Nat.cast_nonneg _
  have hlen1 : a₁ + 4 * rho1 L + 200 * cLn L ≤ b₁ := by
    have q3 := k3_gen (k := 4) hρ1r0 hl0.le hρ1le (show (C₀ + 1) * 24 ≤ l by nlinarith)
    have q4 := k4_gen (k := 4) hl1 hcLn hcLn0 hC₀.le (show C₀ + 1 ≤ C₀ + C₄ + 2 by linarith)
      (by norm_num) hp14
    have := len_of (ℓ := (b₁ : ℝ) - a₁) (ρ := rho1 L) (c := cLn L) (W := (L : ℝ) / 3)
      (by positivity)
      (run_len hl1 hC₀.le (by linarith) (hW1.trans hlen₁r) (Nat.floor_le (by positivity)))
      (by nlinarith) (by nlinarith)
    have h' : ((a₁ + 4 * rho1 L + 200 * cLn L : ℕ) : ℝ) ≤ b₁ := by push_cast; linarith
    exact_mod_cast h'
  have hlen2 : a₂ + 4 * rho2 L + 200 * cLn L ≤ b₂ := by
    have q3 := k3_gen (k := 13) hρ2r0 hl0.le hρ2le (show (C₄ + 1) * 100 ≤ l by nlinarith)
    have q4 := k4_gen (k := 13) hl1 hcLn hcLn0 hC₄.le (show C₄ + 1 ≤ C₀ + C₄ + 2 by linarith)
      (by norm_num) hp14
    have := len_of (ℓ := (b₂ : ℝ) - a₂) (ρ := rho2 L) (c := cLn L) (W := 0.08 * (L : ℝ))
      (by positivity)
      (run_len hl1 hC₄.le (by linarith) (hW2.trans hlen₂r) (Nat.floor_le (by positivity)))
      (by nlinarith) (by nlinarith)
    have h' : ((a₂ + 4 * rho2 L + 200 * cLn L : ℕ) : ℝ) ≤ b₂ := by push_cast; linarith
    exact_mod_cast h'
  -- positions
  have ha₁r : (L : ℝ) / 2 ≤ a₁ := hA₁r'.trans (by exact_mod_cast ha₁)
  have hb₁r : (b₁ : ℝ) ≤ (L : ℝ) - cLog6 L := by rw [← hB₁r]; exact_mod_cast hb₁
  have ha₂r : 0.26 * (L : ℝ) ≤ a₂ := hA₂r'.trans (by exact_mod_cast ha₂)
  have hb₂r : (b₂ : ℝ) ≤ 0.35 * L := (by exact_mod_cast hb₂ : (b₂ : ℝ) ≤ B₂).trans hB₂r'
  refine ⟨a₁, b₁, a₂, b₂, bit n a₁, bit n a₂, bit_le_one _ _, bit_le_one _ _, hc₁, hc₂,
    ha₁r, by omega, ha₂r, hb₂r, hρ1one, hρ2one, hlen1, hlen2, ?_, ?_, ?_⟩
  · -- `T_top`
    have m1 : Tj n L b₁ L ≤ Tj n L ((L : ℝ) / 2) L :=
      Tj_mono' (ha₁r.trans hab₁r.le) le_rfl
    have m2 := Tj_split n L ((L : ℝ) / 2) ((L : ℝ) - cLog6 L) L
    have m3 := Tj_top_le n L (cLog6 L)
    have : (Tj n L b₁ L : ℝ) ≤ Tj n L ((L : ℝ) / 2) ((L : ℝ) - cLog6 L) + cLog6 L + 1 := by
      have : Tj n L b₁ L ≤ Tj n L ((L : ℝ) / 2) ((L : ℝ) - cLog6 L) + cLog6 L + 1 := by omega
      exact_mod_cast this
    have : C₀ * l ^ 4 + 2 ≤ l ^ 6 := top_aux (by linarith) hC₀.le hl1
    linarith
  · -- `T_mid`
    have hρ1r : ((a₁ + 3 * rho1 L : ℕ) : ℝ) ≤ (L : ℝ) - cLog6 L := by
      have : a₁ + 3 * rho1 L ≤ b₁ := by omega
      exact (by exact_mod_cast this : ((a₁ + 3 * rho1 L : ℕ) : ℝ) ≤ b₁).trans hb₁r
    have m1 : Tj n L b₂ ((a₁ + 3 * rho1 L : ℕ) : ℝ) ≤ Tj n L (0.26 * L) ((L : ℝ) - cLog6 L) :=
      Tj_mono' (ha₂r.trans hab₂r.le) hρ1r
    have m2 := Tj_split n L (0.26 * L) ((L : ℝ) / 2) ((L : ℝ) - cLog6 L)
    have hT : (Tj n L b₂ ((a₁ + 3 * rho1 L : ℕ) : ℝ) : ℝ) ≤
        Tj n L (0.26 * L) ((L : ℝ) / 2) + Tj n L ((L : ℝ) / 2) ((L : ℝ) - cLog6 L) + 1 := by
      have : Tj n L b₂ ((a₁ + 3 * rho1 L : ℕ) : ℝ) ≤
          Tj n L (0.26 * L) ((L : ℝ) / 2) + Tj n L ((L : ℝ) / 2) ((L : ℝ) - cLog6 L) + 1 := by
        omega
      exact_mod_cast this
    have hq : (C₀ + 1) / C₄ ≤ l := by
      have : 0 ≤ 100 * (C₀ + C₄ + 2) := by positivity
      linarith
    have : C₀ * l ^ 4 + 1 ≤ C₄ * l ^ 13 := mid_aux hC₄ hq hl1
    push_cast at hT ⊢
    linarith
  · -- `T_0`
    have : 0.26 * (L : ℝ) ≤ ((a₂ + 3 * rho2 L : ℕ) : ℝ) - 1 := by
      have : (a₂ : ℝ) + 1 ≤ ((a₂ + 3 * rho2 L : ℕ) : ℝ) := by
        have : a₂ + 1 ≤ a₂ + 3 * rho2 L := by omega
        exact_mod_cast this
      linarith
    have m := Tj_mono' (n := n) (L := L) (le_refl (0 : ℝ)) this
    exact hT0.le.trans (by exact_mod_cast m)

/-! ## Part 2: the named gaps -/

/-- The prime sum of Proposition `pvcc-prop:hbot`:
`Σ_{1 ≤ x < n, x odd} Λ(x) H_bot(x mod 2^t) e(ϑ x)`, with `H_bot = D8Coverage.Hbot`
(`H_bot(u) = (-1)^{s_t(u) + s_t((n - u) mod 2^t)}`). -/
noncomputable def HbotSum (n t : ℕ) (ϑ : ℝ) : ℂ :=
  ∑ x ∈ (Ico 1 n).filter Odd, (Λ x : ℂ) * ((Hbot n t x : ℤ) : ℂ) * e (ϑ * x)

/-- **Not proved here (named gap): Proposition `pvcc-prop:hbot`** (D8 §6.4, line ~1782, "A
prime-sum bound for `H_bot`"): "Let `κ ∈ (0, 1/4]` be fixed, `L ≥ L₀(κ)`, `n ∈ [2^{L-1}, 2^L)`
(`X := 2^L`), and `t ∈ [0.26L, 0.35L]` be an integer. Suppose `T₀ := T(n; [0, t-1)) ≥ ½ L^κ` …
Then uniformly for all `ϑ ∈ ℝ`,
`|Σ_{1 ≤ x < n, x odd} Λ(x) H_bot(x mod 2^t) e(ϑx)| ≪_κ n exp(-¼ L^{κ/2})`."
(`T` in the 6.3/6.4 convention, `Tj`.) The paper's proof uses Dirichlet's approximation theorem,
Vaughan's identity, Lemma `pvcc-lem:weyl`, the truncated Perron formula, orthogonality of the
characters modulo `2^k`, Lemmas `pvmb-lem:add_contract` and `lem:wg15-Q`. Provisional in the paper
(Section 6). -/
def PropHbot (κ : ℝ) : Prop :=
  ∃ C : ℝ, ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ n : ℕ, InRange n L → ∀ t : ℕ,
    0.26 * (L : ℝ) ≤ t → (t : ℝ) ≤ 0.35 * L →
    (1 / 2 : ℝ) * (L : ℝ) ^ κ ≤ (Tj n L 0 ((t : ℝ) - 1) : ℝ) →
    ∀ ϑ : ℝ, ‖HbotSum n t ϑ‖ ≤ C * n * Real.exp (-(1 / 4) * (L : ℝ) ^ (κ / 2))

/-- **Not proved here (named gap): the second paragraph of the proof of Theorem
`pvcc-thm:residual`** (D8 §6.4, line ~1864): "it suffices to bound `S_n(½ + β)` by `O(nL^{-10})`
uniformly for `|β| ≤ η` [`K = 5·10^5`, `η = K√(ln L/L)`]. Taylor-expand `e(βD(x)) =
P_{D₀}(βY(x)) + E_tail(x)` … as in Step 1 of the proof of Theorem `thm:wgZ` …, and remove the
powers of 2. The exceptional set `E = E_{a₁'} ∪ E_t` of Lemma `pvcc-lem:double-collar` …
Outside `E`, expand `F_hi F_mid P_{D₀}` in additive characters `e(kx/2^L)` on `ℤ/2^Lℤ` and apply
Proposition `pvcc-prop:hbot` to each frequency."
Stated as: for every constant `C_h` of Proposition hbot there is `C` such that, for large `L`,
every `n` in the configuration of the first paragraph (`Config`, Lean-checked from Row 5 in
`row5_config`) for which the Proposition-hbot bound holds at `t = a₂ + 3ρ₂` has
`|S_n(½ + β)| ≤ C n L^{-2}` for `|β| ≤ 5·10^5 √(ln L/L)` (`NearHalf`; the paper proves the
stronger `O(nL^{-10})`). This step uses Step 1 of the proof of Theorem Z (`thm:wgZ`, the Taylor
expansion and the bound `‖P_{D₀}‖_A ≤ exp(O((ln L)^2))`), which is NOT `D8Interfaces.ThmZ`'s
statement and is not formalized; Lemma `pvcc-lem:double-collar` (identity, `|E|`, Wiener bound),
which IS formalized (`D8Coverage.double_collar_identity`, `D8Coverage.card_E_le`,
`D8Analytic5.double_collar_wiener`). -/
def PeelTransfer (κ C₄ : ℝ) : Prop :=
  ∀ Ch : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ n : ℕ, InRange n L →
    ∀ a₁ b₁ a₂ b₂ d₁ d₂ : ℕ, Config κ C₄ n L a₁ b₁ a₂ b₂ d₁ d₂ →
    (∀ ϑ : ℝ, ‖HbotSum n (a₂ + 3 * rho2 L) ϑ‖ ≤
      Ch * n * Real.exp (-(1 / 4) * (L : ℝ) ^ (κ / 2))) →
    NearHalf n L (5 * 10 ^ 5) C

/-! ## Part 4: Theorem `pvcc-thm:residual` -/

/-- **Paper: D8 Section 6.4, Theorem `pvcc-thm:residual`** (label `pvcc-thm:residual`), in the
form `D8Coverage.Residual κ C₀ C₄` used by `D8Assembly.conjC_every_large_n'`.
For `κ > 0` (the paper's `κ = min(c₂/20, 1/4)`) and `C₀, C₄ > 0` (the paper's `C₀ = C_IV + 1`,
`C₄ = 1`), from Corollary Z, Proposition `pvcc-prop:hbot` (`PropHbot κ`) and the second paragraph
of the proof (`PeelTransfer κ C₄`). Covered (Lean-checked): the first paragraph of the proof
(`row5_config`: pigeonhole runs, lengths, `T_top`, `T_mid`, `T₀ > ½L^κ`, `t ∈ [0.26L, 0.35L]`),
and the final step through Theorem N (`D8TheoremNI.thmN`) and Corollary Z
(`D8Assembly.assemblyNZpos_of_corZ`, `K = 5·10^5`). For `κ < 0` the statement is false
(`not_residual_of_neg`). -/
theorem residual_of {κ C₀ C₄ : ℝ} (hκ : 0 < κ) (hC₀ : 0 < C₀) (hC₄ : 0 < C₄)
    (hZ : CorZ) (hH : PropHbot κ) (hP : PeelTransfer κ C₄) : Residual κ C₀ C₄ := by
  obtain ⟨Ch, LH, hLH⟩ := hH
  obtain ⟨C, hC, LP, hLP⟩ := hP Ch
  obtain ⟨Lc, hLc⟩ := row5_config (C₀ := C₀) hκ hC₀ hC₄
  obtain ⟨LA, hLA⟩ := D8Assembly.assemblyNZpos_of_corZ hZ (5 * 10 ^ 5) C (by norm_num)
    (by norm_num) hC
  refine ⟨max (max LH LP) (max Lc LA), fun L hL n hn hr => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hL
  obtain ⟨⟨hL1, hL2⟩, hL3, hL4⟩ := hL
  obtain ⟨a₁, b₁, a₂, b₂, d₁, d₂, hcfg⟩ := hLc L hL3 n hr
  have hcfg' := hcfg
  obtain ⟨-, -, -, -, -, -, ha₂, hb₂, -, -, -, hlen₂, -, -, hT0⟩ := hcfg'
  have ht1 : 0.26 * (L : ℝ) ≤ ((a₂ + 3 * rho2 L : ℕ) : ℝ) :=
    ha₂.trans (by exact_mod_cast (by omega : a₂ ≤ a₂ + 3 * rho2 L))
  have ht2 : ((a₂ + 3 * rho2 L : ℕ) : ℝ) ≤ 0.35 * L :=
    (by exact_mod_cast (by omega : a₂ + 3 * rho2 L ≤ b₂) : ((a₂ + 3 * rho2 L : ℕ) : ℝ) ≤ b₂).trans hb₂
  have hbound := hLH L hL1 n hn (a₂ + 3 * rho2 L) ht1 ht2 hT0
  exact hLA L hL4 n hn (hLP L hL2 n hn a₁ b₁ a₂ b₂ d₁ d₂ hcfg hbound)

/-- Theorem `pvcc-thm:residual` with Corollary Z discharged by the Lean-checked
`D8CorZ.corZ_of_Vinogradov` (published input `VinogradovDavenport`). -/
theorem residual_of_vinogradov {κ C₀ C₄ : ℝ} (hκ : 0 < κ) (hC₀ : 0 < C₀) (hC₄ : 0 < C₄)
    (hV : PublishedInputs.VinogradovDavenport) (hH : PropHbot κ) (hP : PeelTransfer κ C₄) :
    Residual κ C₀ C₄ :=
  residual_of hκ hC₀ hC₄ (D8CorZ.corZ_of_Vinogradov hV) hH hP

/-- The form used by `D8Assembly.conjC_every_large_n'`: `C₀ = C_IV + 1` with `C_IV ≥ 0`. -/
theorem residual_CIV {κ C_IV C₄ : ℝ} (hκ : 0 < κ) (hCIV : 0 ≤ C_IV) (hC₄ : 0 < C₄)
    (hV : PublishedInputs.VinogradovDavenport) (hH : PropHbot κ) (hP : PeelTransfer κ C₄) :
    Residual κ (C_IV + 1) C₄ :=
  residual_of_vinogradov hκ (by linarith) hC₄ hV hH hP

#print axioms not_residual_of_neg
#print axioms exists_run
#print axioms row5_T0
#print axioms row5_config
#print axioms residual_of
#print axioms residual_of_vinogradov
#print axioms residual_CIV

end DigitSums.D8RowResidual
