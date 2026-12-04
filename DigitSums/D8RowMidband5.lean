import Mathlib
import DigitSums.D8RowMidband4
import DigitSums.D8Exhaustive

/-!
# D8 Row 4, continuation (work package D8-MB4): Lemma `pvmb-lem:parity_cancel` by its analytic proof

Paper: `notes/round4-2026-11-25/papers-staging/D8-central-without-note/central_without_the_note.tex`
(md5 `9f926721…`), Subsection `pv-sec-midband`, Lemma `pvmb-lem:parity_cancel` (Lemma 6.21),
first part (the pair `Y₁ ≠ Y₂`), following its written proof (no exhaustive computation):

* `s12_split`: `s₁₂(z) = s₆(z) + s₆(⌊z/64⌋)` (bits 0–5 and 6–11).
* `Psi_diff`: for `Y(t) = Y_lo + 64 t`, `Ψ(Y(t₂)) - Ψ(Y(t₁)) = Σ_ε σ_ε G(γ_ε, Q_ε)` with
  `γ_ε = ⌊(Y_lo + 16|ε| + c_ε)/64⌋` (carry into bit 6) and `Q_ε = ⌊(N_I - Y_lo - 16|ε| - d_ε)/64⌋`
  (`= N_hi - δ_ε`), `G(γ, Q) = s₆(t₂+γ) - s₆(t₁+γ) - s₆(Q-t₂) + s₆(Q-t₁)`; this is step (ii) of
  the proof, with no restriction on valuations (as `s₆` is `64`-periodic).
* `sum_collapse`: if `(γ_ε, Q_ε)` is the same for all `ε ≠ 1`, the sum is `σ_1 (G₁ - G₀)`
  (`Σ_ε σ_ε = 0`).
* `table_A`, `table_B`: step (iii), the choice of `t₁, t₂ ∈ [t₀, t₀ + 16)`, checked by the kernel
  over the `32` values `N_hi < 64` with `N_hi mod 8 ∈ {2,3,4,5}` (a `32 × 2 × 256`-case table
  in place of the paper's case analysis of `g_M`).
* `parity_pair`: Cases A/B and (i) (outgoing carries and borrows) by `omega`, giving the pair for
  `k ∈ {1, 2}`, i.e. `D8RowMidband.ParityCancelExhaustive k` (in particular the `k = 2`
  statement `D8RowMidband2.ParityCancelExhaustiveTwo`, previously only Python-checked).
-/

set_option autoImplicit false

namespace DigitSums.D8RowMidband5

open Finset DigitSums.D8RowMidband

/-! ## Part 1: digit sums on two 6-bit halves -/

/-- `s₆(z) = s(z mod 64)` for an integer `z`. -/
def s6 (z : ℤ) : ℕ := s (Int.toNat (z % 64))

theorem s6_congr {x y : ℤ} (h : x % 64 = y % 64) : s6 x = s6 y := by
  unfold s6; rw [h]

theorem s12_split (z : ℤ) : s12 z = s6 z + s6 (z / 64) := by
  unfold s12 s6
  have h1 : 0 ≤ z % 64 := Int.emod_nonneg _ (by norm_num)
  have h2 : 0 ≤ z / 64 % 64 := Int.emod_nonneg _ (by norm_num)
  have h1' : z % 64 < 64 := Int.emod_lt_of_pos _ (by norm_num)
  obtain ⟨a, ha⟩ : ∃ a : ℕ, (a : ℤ) = z % 64 := ⟨_, Int.toNat_of_nonneg h1⟩
  obtain ⟨b, hb⟩ : ∃ b : ℕ, (b : ℤ) = z / 64 % 64 := ⟨_, Int.toNat_of_nonneg h2⟩
  have hab : z % 4096 = ((a + 2 ^ 6 * b : ℕ) : ℤ) := by push_cast; rw [ha, hb]; omega
  rw [hab, ← ha, ← hb, Int.toNat_natCast, Int.toNat_natCast, Int.toNat_natCast]
  exact D8Exhaustive.s_add_two_pow_mul 6 a b (by omega)

/-! ## Part 2: the reduction to bits 6–11 -/

/-- `σ_ε = (-1)^{|ε| + k}`. -/
def sg {k : ℕ} (ε : Fin k → Bool) : ℤ := (-1 : ℤ) ^ (wt ε + k)

def gam {k : ℕ} (c : (Fin k → Bool) → ℤ) (Ylo : ℤ) (ε : Fin k → Bool) : ℤ :=
  (Ylo + 16 * wt ε + c ε) / 64

def Qv {k : ℕ} (NI : ℤ) (d : (Fin k → Bool) → ℤ) (Ylo : ℤ) (ε : Fin k → Bool) : ℤ :=
  (NI - Ylo - 16 * wt ε - d ε) / 64

/-- `G(γ, Q) = s₆(t₂+γ) - s₆(t₁+γ) - s₆(Q-t₂) + s₆(Q-t₁)`. -/
def G (t₁ t₂ γ Q : ℤ) : ℤ := (s6 (t₂ + γ) : ℤ) - s6 (t₁ + γ) - s6 (Q - t₂) + s6 (Q - t₁)

theorem Psi_term (NI Ylo t w c' d' : ℤ) :
    (s12 (Ylo + 64 * t + w + c') : ℤ) - s12 (NI - (Ylo + 64 * t) - w - d') =
      (s6 (Ylo + w + c') : ℤ) + s6 (t + (Ylo + w + c') / 64) - s6 (NI - Ylo - w - d') -
        s6 ((NI - Ylo - w - d') / 64 - t) := by
  rw [s12_split, s12_split]
  rw [s6_congr (x := Ylo + 64 * t + w + c') (y := Ylo + w + c') (by omega),
    s6_congr (x := (Ylo + 64 * t + w + c') / 64) (y := t + (Ylo + w + c') / 64) (by omega),
    s6_congr (x := NI - (Ylo + 64 * t) - w - d') (y := NI - Ylo - w - d') (by omega),
    s6_congr (x := (NI - (Ylo + 64 * t) - w - d') / 64) (y := (NI - Ylo - w - d') / 64 - t)
      (by omega)]
  push_cast; ring

/-- **Step (ii) of the proof of Lemma `pvmb-lem:parity_cancel`.** -/
theorem Psi_diff (k : ℕ) (NI : ℤ) (c d : (Fin k → Bool) → ℤ) (Ylo t₁ t₂ : ℤ) :
    Psi k NI c d (Ylo + 64 * t₂) - Psi k NI c d (Ylo + 64 * t₁) =
      ∑ ε : Fin k → Bool, sg ε * G t₁ t₂ (gam c Ylo ε) (Qv NI d Ylo ε) := by
  unfold Psi
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro ε _
  have e1 := Psi_term NI Ylo t₂ (16 * wt ε) (c ε) (d ε)
  have e2 := Psi_term NI Ylo t₁ (16 * wt ε) (c ε) (d ε)
  have r1 : Ylo + 64 * t₂ + 16 * (wt ε : ℤ) + c ε = Ylo + 64 * t₂ + 16 * wt ε + c ε := rfl
  rw [show NI - (Ylo + 64 * t₂) - 16 * (wt ε : ℤ) - d ε = NI - (Ylo + 64 * t₂) - 16 * wt ε - d ε
    from rfl] at e1
  rw [e1, e2]
  unfold sg G gam Qv
  ring

/-- The all-ones `ε = 1`. -/
def one (k : ℕ) : Fin k → Bool := fun _ => true

theorem sum_collapse {k : ℕ} (hk : k = 1 ∨ k = 2) (F : (Fin k → Bool) → ℤ) (F0 : ℤ)
    (h : ∀ ε, ε ≠ one k → F ε = F0) :
    ∑ ε : Fin k → Bool, sg ε * F ε = sg (one k) * (F (one k) - F0) := by
  have hs : ∑ ε : Fin k → Bool, sg ε = 0 := by
    rcases hk with rfl | rfl <;> decide
  have e : ∑ ε : Fin k → Bool, sg ε * F ε = ∑ ε : Fin k → Bool, sg ε * (F ε - F0) := by
    have : ∑ ε : Fin k → Bool, sg ε * (F ε - F0) =
        ∑ ε : Fin k → Bool, sg ε * F ε - (∑ ε : Fin k → Bool, sg ε) * F0 := by
      rw [sum_mul, ← sum_sub_distrib]; apply sum_congr rfl; intro ε _; ring
    rw [this, hs]; ring
  rw [e, sum_eq_single (one k)]
  · intro ε _ hε; rw [h ε hε]; ring
  · intro h'; exact absurd (mem_univ _) h'

theorem wt_le {k : ℕ} (ε : Fin k → Bool) : wt ε ≤ k := by
  unfold wt; exact (card_filter_le _ _).trans (by simp)

theorem wt_lt {k : ℕ} (hk : k = 1 ∨ k = 2) (ε : Fin k → Bool) (h : ε ≠ one k) : wt ε + 1 ≤ k := by
  rcases hk with rfl | rfl <;> revert ε <;> decide

theorem wt_one {k : ℕ} : wt (one k) = k := by
  unfold wt one; simp

/-! ## Part 3: step (iii), the choice of `t₁, t₂`, as a kernel-checked table -/

/-- `s₆` through the 8-bit digit sum (for kernel evaluation). -/
def s6c (z : ℤ) : ℕ := D8Exhaustive.s8 (Int.toNat (z % 64))

theorem s6c_eq (z : ℤ) : s6c z = s6 z := by
  unfold s6c s6
  rw [D8Exhaustive.s8_eq]
  congr 1
  have h1 : 0 ≤ z % 64 := Int.emod_nonneg _ (by norm_num)
  have h2 : z % 64 < 64 := Int.emod_lt_of_pos _ (by norm_num)
  have : Int.toNat (z % 64) < 256 := by omega
  exact Nat.mod_eq_of_lt this

def Gc (t₁ t₂ γ Q : ℤ) : ℤ := (s6c (t₂ + γ) : ℤ) - s6c (t₁ + γ) - s6c (Q - t₂) + s6c (Q - t₁)

theorem Gc_eq (t₁ t₂ γ Q : ℤ) : Gc t₁ t₂ γ Q = G t₁ t₂ γ Q := by
  unfold Gc G; simp only [s6c_eq]

/-- `t₀ = 32` if `N_hi < 30`, else `0`. -/
def t0 (Nhi : ℕ) : ℤ := if Nhi < 30 then 32 else 0

/-- Some `t₁ ≠ t₂ ∈ [t₀, t₀+16)` make `G(γ₁, N_hi - q₁) - G(γ₀, N_hi - q₀)` odd. -/
def okP (Nhi : ℕ) (g1 q1 g0 q0 : ℤ) : Bool :=
  (List.range 16).any fun a => (List.range 16).any fun b =>
    decide (a ≠ b) && decide ((Gc (t0 Nhi + a) (t0 Nhi + b) g1 ((Nhi : ℤ) - q1) -
      Gc (t0 Nhi + a) (t0 Nhi + b) g0 ((Nhi : ℤ) - q0)) % 2 = 1)

/-- **Step (iii) of the proof of Lemma `pvmb-lem:parity_cancel`, as a table.** For each of the
`32` values `N_hi < 64` with `N_hi mod 8 ∈ {2,3,4,5}` and each outcome of Cases A/B
(`(γ₁, Q₁; γ₀, Q₀)` = `(1, N_hi-1; 0, N_hi-1)`, `(1, N_hi-2; 0, N_hi-1)` in Case A,
`(0, N_hi-1; 0, N_hi)`, `(1, N_hi-1; 0, N_hi)` in Case B), suitable `t₁ ≠ t₂` exist.
Kernel evaluation (`decide +kernel`); it replaces the paper's case analysis of `v₂(t+1)`,
`v₂(N_hi - t)` and `g_M` by a search over `t₁, t₂`. -/
theorem table : ∀ Nhi < 64, (Nhi % 8 = 2 ∨ Nhi % 8 = 3 ∨ Nhi % 8 = 4 ∨ Nhi % 8 = 5) →
    okP Nhi 1 1 0 1 = true ∧ okP Nhi 1 2 0 1 = true ∧ okP Nhi 0 1 0 0 = true ∧
      okP Nhi 1 1 0 0 = true := by
  decide +kernel

theorem okP_spec {Nhi : ℕ} {g1 q1 g0 q0 : ℤ} (h : okP Nhi g1 q1 g0 q0 = true) :
    ∃ a b : ℕ, a < 16 ∧ b < 16 ∧ a ≠ b ∧
      Odd (G (t0 Nhi + a) (t0 Nhi + b) g1 ((Nhi : ℤ) - q1) -
        G (t0 Nhi + a) (t0 Nhi + b) g0 ((Nhi : ℤ) - q0)) := by
  unfold okP at h
  rw [List.any_eq_true] at h
  obtain ⟨a, ha, h⟩ := h
  rw [List.any_eq_true] at h
  obtain ⟨b, hb, h⟩ := h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨a, b, List.mem_range.1 ha, List.mem_range.1 hb, h.1, ?_⟩
  rw [← Gc_eq, ← Gc_eq, Int.odd_iff]; exact h.2


/-! ## Part 4: Cases A and B, and the pair -/

/-- **Cases A and B of the proof of Lemma `pvmb-lem:parity_cancel`**: the choice of `Y_lo` and the
resulting carries into, and borrows from, bit `6` (`γ_ε`, `Q_ε = N_hi - δ_ε`). -/
theorem cases_AB {k : ℕ} (hk : k = 1 ∨ k = 2) (NI : ℕ) (hNI : NI < 4096)
    (c d : (Fin k → Bool) → ℤ) (hc : ∀ ε, 0 ≤ c ε ∧ c ε ≤ 3) (hd : ∀ ε, 0 ≤ d ε ∧ d ε ≤ 4) :
    ∃ Ylo g1 q1 g0 q0 : ℤ, 0 ≤ Ylo ∧ Ylo < 64 ∧
      ((g1 = 1 ∧ q1 = 1 ∧ g0 = 0 ∧ q0 = 1) ∨ (g1 = 1 ∧ q1 = 2 ∧ g0 = 0 ∧ q0 = 1) ∨
        (g1 = 0 ∧ q1 = 1 ∧ g0 = 0 ∧ q0 = 0) ∨ (g1 = 1 ∧ q1 = 1 ∧ g0 = 0 ∧ q0 = 0)) ∧
      (∀ ε, ε ≠ one k → gam c Ylo ε = g0 ∧ Qv (NI : ℤ) d Ylo ε = ((NI / 64 : ℕ) : ℤ) - q0) ∧
      gam c Ylo (one k) = g1 ∧ Qv (NI : ℤ) d Ylo (one k) = ((NI / 64 : ℕ) : ℤ) - q1 := by
  have hk' : (k : ℤ) = 1 ∨ (k : ℤ) = 2 := by rcases hk with rfl | rfl <;> simp
  have hw1 : (wt (one k) : ℤ) = k := by rw [wt_one]
  have hwl : ∀ ε, ε ≠ one k → (wt ε : ℤ) + 1 ≤ k := fun ε h => by exact_mod_cast wt_lt hk ε h
  have hw0 : ∀ ε : Fin k → Bool, (0 : ℤ) ≤ wt ε := fun ε => Nat.cast_nonneg _
  obtain ⟨hc1, hc2⟩ := hc (one k)
  obtain ⟨hd1, hd2⟩ := hd (one k)
  set cs := c (one k)
  set ds := d (one k)
  have hNIr : ((NI / 64 : ℕ) : ℤ) = (NI : ℤ) / 64 := by push_cast; rfl
  rw [hNIr]
  have hNI' : (NI : ℤ) < 4096 := by exact_mod_cast hNI
  have hNI0 : (0 : ℤ) ≤ NI := Nat.cast_nonneg _
  unfold gam Qv
  by_cases hA : (NI : ℤ) % 64 < 44
  · -- Case A
    have hcase : ∃ Ylo : ℤ, Ylo = max (64 - 16 * k - cs) ((NI : ℤ) % 64 + 1) := ⟨_, rfl⟩
    obtain ⟨Ylo, hY⟩ := hcase
    have hY1 : 64 - 16 * (k : ℤ) - cs ≤ Ylo := hY ▸ le_max_left _ _
    have hY2 : (NI : ℤ) % 64 + 1 ≤ Ylo := hY ▸ le_max_right _ _
    have hY3 : Ylo = 64 - 16 * (k : ℤ) - cs ∨ Ylo = (NI : ℤ) % 64 + 1 := by
      rw [hY]; rcases le_total (64 - 16 * (k : ℤ) - cs) ((NI : ℤ) % 64 + 1) with h | h
      · right; exact max_eq_right h
      · left; exact max_eq_left h
    by_cases hq : -64 ≤ (NI : ℤ) % 64 - Ylo - 16 * k - ds
    · refine ⟨Ylo, 1, 1, 0, 1, by omega, by omega, Or.inl ⟨rfl, rfl, rfl, rfl⟩, ?_, ?_, ?_⟩
      · intro ε hε
        have := hwl ε hε; have := hw0 ε; have := hc ε; have := hd ε
        constructor <;> omega
      · rw [hw1]; omega
      · rw [hw1]; omega
    · refine ⟨Ylo, 1, 2, 0, 1, by omega, by omega, Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩), ?_, ?_, ?_⟩
      · intro ε hε
        have := hwl ε hε; have := hw0 ε; have := hc ε; have := hd ε
        constructor <;> omega
      · rw [hw1]; omega
      · rw [hw1]; omega
  · -- Case B
    set Ylo := (NI : ℤ) % 64 - 16 * k - ds + 1 with hY
    by_cases hg : Ylo + 16 * k + cs < 64
    · refine ⟨Ylo, 0, 1, 0, 0, by omega, by omega,
        Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)), ?_, ?_, ?_⟩
      · intro ε hε
        have := hwl ε hε; have := hw0 ε; have := hc ε; have := hd ε
        constructor <;> omega
      · rw [hw1]; omega
      · rw [hw1]; omega
    · refine ⟨Ylo, 1, 1, 0, 0, by omega, by omega,
        Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩)), ?_, ?_, ?_⟩
      · intro ε hε
        have := hwl ε hε; have := hw0 ε; have := hc ε; have := hd ε
        constructor <;> omega
      · rw [hw1]; omega
      · rw [hw1]; omega

/-- **Lemma `pvmb-lem:parity_cancel`, the pair** (Lemma 6.21, first assertion), by the written
analytic proof: for `k ∈ {1, 2}`, every 12-bit block `N_I` with the transition at bits `(7, 8)`
(`⌊N_I/64⌋ mod 8 ∈ {2,3,4,5}`), all incoming carries `c_ε ∈ {0,…,3}` and borrows
`d_ε ∈ {0,…,4}`, there are `Y₁ ≠ Y₂ ∈ [0, 2^12)` with identical outgoing carries and borrows at
bit `12` for every `ε` and `Ψ(Y₂) - Ψ(Y₁)` odd. This is exactly the Prop
`D8RowMidband.ParityCancelExhaustive k`. Covered: steps (i)–(iii) of the proof (step (iii) as a
kernel-checked table of `32 × 4` rows). Not covered here: the "Consequently" bound
`(1 - 2^{-11})^K`. -/
theorem parity_pair (k : ℕ) (hk : k = 1 ∨ k = 2) : ParityCancelExhaustive k := by
  intro NI hNI htr c d hc hd
  have hNhi : NI / 64 < 64 := by omega
  have htr' : NI / 64 % 8 = 2 ∨ NI / 64 % 8 = 3 ∨ NI / 64 % 8 = 4 ∨ NI / 64 % 8 = 5 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at htr; exact htr
  obtain ⟨T1, T2, T3, T4⟩ := table (NI / 64) hNhi htr'
  obtain ⟨Ylo, g1, q1, g0, q0, hY0, hY1, hopt, hrest, hg1, hq1⟩ := cases_AB hk NI hNI c d hc hd
  have hok : okP (NI / 64) g1 q1 g0 q0 = true := by
    rcases hopt with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩
    exacts [T1, T2, T3, T4]
  obtain ⟨a, b, ha, hb, hab, hodd⟩ := okP_spec hok
  set t₁ := t0 (NI / 64) + a with ht₁
  set t₂ := t0 (NI / 64) + b with ht₂
  have hk' : (k : ℤ) = 1 ∨ (k : ℤ) = 2 := by rcases hk with rfl | rfl <;> simp
  have hwk : ∀ ε : Fin k → Bool, (wt ε : ℤ) ≤ k := fun ε => by exact_mod_cast wt_le ε
  have hw0 : ∀ ε : Fin k → Bool, (0 : ℤ) ≤ wt ε := fun ε => Nat.cast_nonneg _
  have hNI' : (NI : ℤ) < 4096 := by exact_mod_cast hNI
  have hNI0 : (0 : ℤ) ≤ NI := Nat.cast_nonneg _
  -- `t₀` and the position of `N_I`
  have ht0 : (NI / 64 < 30 ∧ t0 (NI / 64) = 32) ∨ (30 ≤ NI / 64 ∧ t0 (NI / 64) = 0) := by
    unfold t0; by_cases h : NI / 64 < 30
    · left; exact ⟨h, by simp [h]⟩
    · right; exact ⟨by omega, by simp [h]⟩
  have hNIr : ((NI / 64 : ℕ) : ℤ) = (NI : ℤ) / 64 := by push_cast; rfl
  have haz : (a : ℤ) < 16 := by exact_mod_cast ha
  have hbz : (b : ℤ) < 16 := by exact_mod_cast hb
  have habz : (a : ℤ) ≠ b := by exact_mod_cast hab
  refine ⟨Ylo + 64 * t₁, Ylo + 64 * t₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rcases ht0 with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  · rcases ht0 with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  · rcases ht0 with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  · rcases ht0 with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  · omega
  · intro ε
    have := hwk ε; have := hw0 ε; have := hc ε; have := hd ε
    rcases ht0 with ⟨h1, h⟩ | ⟨h1, h⟩
    · have : (NI : ℤ) / 64 < 30 := by rw [← hNIr]; exact_mod_cast h1
      constructor <;> omega
    · have : 30 ≤ (NI : ℤ) / 64 := by rw [← hNIr]; exact_mod_cast h1
      constructor <;> omega
  · rw [Psi_diff, sum_collapse hk _ (G t₁ t₂ g0 ((NI / 64 : ℕ) - q0))
      (fun ε hε => by rw [(hrest ε hε).1, (hrest ε hε).2]), hg1, hq1]
    have hs : Odd (sg (one k)) := by unfold sg; exact Odd.pow (by decide)
    exact Int.odd_mul.2 ⟨hs, hodd⟩

/-- `D8RowMidband2.ParityCancelExhaustiveTwo` (the `k = 2` computation, previously only
Python-checked) holds, by the analytic proof. -/
theorem parityCancelExhaustiveTwo : D8RowMidband2.ParityCancelExhaustiveTwo :=
  parity_pair 2 (Or.inr rfl)


/-! ## Part 5: the transition block of the transfer-matrix chain (the "Consequently" clause) -/

/-- The state of the chain at the lower end of a block: the carries `γ_ε` into, and borrows
`δ_ε` from, that position. -/
abbrev St (k : ℕ) := (Fin k → Bool) → ℤ × ℤ

/-- **The transition block** `I_ℓ` (12 bits, restriction of each `h_i` equal to `h* = 16`,
restriction of `e₁` zero, `N|_{I_ℓ} = N_I`) as a block of `D8Analytic.chain`: it reads the 12-bit
digit `u = Y|_{I_ℓ}`, contributes the phase `½ Σ_ε (s₁₂(u + 16|ε| + γ_ε) + s₁₂(N_I - u - 16|ε| - δ_ε))`
(so `e(phase) = (-1)^{…}`) and outputs the carries and borrows at bit `12`. -/
noncomputable def transBlk (k : ℕ) (NI : ℤ) : D8Analytic.Blk (St k) where
  B := 4096
  out := fun st u => fun ε =>
    (((u : ℤ) + 16 * wt ε + (st ε).1) / 4096, -((NI - u - 16 * wt ε - (st ε).2) / 4096))
  φ := fun st u => (1 / 2 : ℝ) * ∑ ε : Fin k → Bool,
    (((s12 ((u : ℤ) + 16 * wt ε + (st ε).1) : ℕ) : ℝ) + (s12 (NI - u - 16 * wt ε - (st ε).2) : ℕ))

theorem even_Psi_sub {k : ℕ} (NI : ℤ) (c d : (Fin k → Bool) → ℤ) (Y : ℤ) :
    Even (Psi k NI c d Y - ∑ ε : Fin k → Bool,
      ((s12 (Y + 16 * wt ε + c ε) : ℤ) + s12 (NI - Y - 16 * wt ε - d ε))) := by
  unfold Psi
  rw [← sum_sub_distrib]
  apply Finset.even_sum
  intro ε _
  rcases neg_one_pow_eq_or ℤ (wt ε + k) with h | h <;> rw [h]
  · exact ⟨-(s12 (NI - Y - 16 * wt ε - d ε) : ℤ), by ring⟩
  · exact ⟨-(s12 (Y + 16 * wt ε + c ε) : ℤ), by ring⟩

/-- **The transition-block column bound** of the proof of Lemma `pvmb-lem:parity_cancel`
("in every row the pair `Y₁, Y₂` … lies in the same entry and contributes opposite signs, so that
row sum is at most `2^{-12}(2^{12} - 2) = 1 - 2^{-11}`"), for every state with carries in
`{0,…,3}` and borrows in `{0,…,4}`, `k ∈ {1,2}`, and `N_I` with the transition at bits `(7,8)`. -/
theorem colNorm_trans {k : ℕ} (hk : k = 1 ∨ k = 2) (NI : ℕ) (hNI : NI < 4096)
    (htr : NI / 64 % 8 ∈ ({2, 3, 4, 5} : Finset ℕ)) (st : St k)
    (hst : ∀ ε, 0 ≤ (st ε).1 ∧ (st ε).1 ≤ 3 ∧ 0 ≤ (st ε).2 ∧ (st ε).2 ≤ 4) :
    D8Analytic.colNorm (transBlk k NI) st ≤ 1 - 2 ^ (-11 : ℤ) := by
  obtain ⟨Y₁, Y₂, h10, h11, h20, h21, hne, hcb, hodd⟩ := parity_pair k hk NI hNI htr
    (fun ε => (st ε).1) (fun ε => (st ε).2) (fun ε => ⟨(hst ε).1, (hst ε).2.1⟩)
    (fun ε => ⟨(hst ε).2.2.1, (hst ε).2.2.2⟩)
  obtain ⟨y1, rfl⟩ : ∃ y : ℕ, (y : ℤ) = Y₁ := ⟨Y₁.toNat, Int.toNat_of_nonneg h10⟩
  obtain ⟨y2, rfl⟩ : ∃ y : ℕ, (y : ℤ) = Y₂ := ⟨Y₂.toNat, Int.toNat_of_nonneg h20⟩
  have hy1 : y1 < 4096 := by exact_mod_cast h11
  have hy2 : y2 < 4096 := by exact_mod_cast h21
  have hne' : y1 ≠ y2 := fun h => hne (by rw [h])
  have hout : (transBlk k NI).out st y1 = (transBlk k NI).out st y2 := by
    funext ε
    simp only [transBlk]
    rw [(hcb ε).1, (hcb ε).2]
  -- the phase difference is half an odd integer
  set P1 := ∑ ε : Fin k → Bool, ((s12 ((y1 : ℤ) + 16 * wt ε + (st ε).1) : ℤ) +
    s12 ((NI : ℤ) - y1 - 16 * wt ε - (st ε).2)) with hP1
  set P2 := ∑ ε : Fin k → Bool, ((s12 ((y2 : ℤ) + 16 * wt ε + (st ε).1) : ℤ) +
    s12 ((NI : ℤ) - y2 - 16 * wt ε - (st ε).2)) with hP2
  have hoddP : Odd (P2 - P1) := by
    have e1 := even_Psi_sub (NI : ℤ) (fun ε => (st ε).1) (fun ε => (st ε).2) (y1 : ℤ)
    have e2 := even_Psi_sub (NI : ℤ) (fun ε => (st ε).1) (fun ε => (st ε).2) (y2 : ℤ)
    have : P2 - P1 = (Psi k NI (fun ε => (st ε).1) (fun ε => (st ε).2) y2 -
        Psi k NI (fun ε => (st ε).1) (fun ε => (st ε).2) y1) -
        ((Psi k NI (fun ε => (st ε).1) (fun ε => (st ε).2) y2 - P2) -
          (Psi k NI (fun ε => (st ε).1) (fun ε => (st ε).2) y1 - P1)) := by ring
    rw [this]
    exact hodd.sub_even (e2.sub e1)
  obtain ⟨m, hm⟩ := hoddP
  have hφ : (transBlk k NI).φ st y2 - (transBlk k NI).φ st y1 = (m : ℝ) + 1 / 2 := by
    simp only [transBlk]
    have : ((P2 - P1 : ℤ) : ℝ) = 2 * m + 1 := by rw [hm]; push_cast; ring
    rw [hP1, hP2] at this
    push_cast at this
    rw [← mul_sub, ← sum_sub_distrib]
    rw [← sum_sub_distrib] at this
    have e : ∀ ε : Fin k → Bool,
        ((s12 ((y2 : ℤ) + 16 * wt ε + (st ε).1) : ℝ) + (s12 ((NI : ℤ) - y2 - 16 * wt ε - (st ε).2) : ℝ)) -
        ((s12 ((y1 : ℤ) + 16 * wt ε + (st ε).1) : ℝ) + (s12 ((NI : ℤ) - y1 - 16 * wt ε - (st ε).2) : ℝ)) =
        ((s12 ((y2 : ℤ) + 16 * wt ε + (st ε).1) : ℝ) + (s12 ((NI : ℤ) - y2 - 16 * wt ε - (st ε).2) : ℝ) -
        ((s12 ((y1 : ℤ) + 16 * wt ε + (st ε).1) : ℝ) + (s12 ((NI : ℤ) - y1 - 16 * wt ε - (st ε).2) : ℝ))) :=
      fun ε => rfl
    rw [this]; ring
  have hpair := D8Analytic.colNorm_le_pair (transBlk k NI) st y1 y2 hy1 hy2 hne' hout _ hφ
  have hzero : ‖1 + ClassicalIneq.eC ((m : ℝ) + 1 / 2)‖ = 0 := by
    rw [ClassicalIneq.eC_add]
    have h1 : ClassicalIneq.eC (m : ℝ) = 1 := by
      have := ClassicalIneq.eC_intCast m; exact_mod_cast this
    have h2 : ClassicalIneq.eC (1 / 2 : ℝ) = -1 := by
      unfold ClassicalIneq.eC
      rw [show (2 : ℂ) * Real.pi * Complex.I * ((1 / 2 : ℝ) : ℂ) = Real.pi * Complex.I by
        push_cast; ring, Complex.exp_pi_mul_I]
    rw [h1, h2]; simp
  rw [hzero] at hpair
  refine hpair.trans (le_of_eq ?_)
  simp only [transBlk]
  norm_num


/-- `x_ε = Σ_i ε_i h_i + ε₁ε₂ e₁` (the `e₁` term only when `k = 2`). -/
def xe {k : ℕ} (h : Fin k → ℕ) (e1 : ℕ) (ε : Fin k → Bool) : ℕ :=
  (∑ i : Fin k, if ε i then h i else 0) + if k = 2 ∧ ε = one k then e1 else 0

/-- **Lemma `pvmb-lem:parity_cancel`, the "Consequently" bound** (named, not yet proved). Paper:
"for any `λ ≥ 12`, any `N ≥ 0`, any shifts `h` whose restrictions to `K` disjoint 12-bit blocks
`I_ℓ = [j_ℓ - 7, j_ℓ + 5) ⊂ [0, λ)` centered at bit transitions `(n_{j_ℓ}, n_{j_ℓ+1}) ∈ {01, 10}`
of `N` all equal `h* = 16` (numbered from the bottom, and any `0 ≤ e₁ < 2^{min I₁}` when `k = 2`),
`|E_{Y ∈ ℤ/2^λ} (-1)^{Δ_{h;e₁} s_λ(Y) - Δ_{-h;-e₁} s_λ(N - Y)}| ≤ (1 - 2^{-11})^K`."
Blocks are given by their lower ends `lo = j_ℓ - 7 ∈ Bs`; the exponent is taken mod 2, so the
signs `σ_ε` are dropped. Proved ingredients: the pair (`parity_pair`) and the transition-block
column bound `colNorm_trans`; what is left is the carry/borrow transducer identity (the average
equals `D8Analytic.chain` over the blocks `[0, lo₁)`, `I₁`, gap, …, with `transBlk` on each `I_ℓ`
and generic blocks elsewhere, states in `{0..3} × {0..4}` preserved), after which
`D8Analytic.chain_bound` with `colNorm_le_one`/`colNorm_trans` gives the bound. -/
def ParityCancelBound (k : ℕ) : Prop :=
  ∀ (lam N e1 : ℕ) (h : Fin k → ℕ) (Bs : Finset ℕ),
    (∀ lo ∈ Bs, lo + 12 ≤ lam) → (∀ lo ∈ Bs, ∀ lo' ∈ Bs, lo < lo' → lo + 12 ≤ lo') →
    (∀ lo ∈ Bs, bit N (lo + 7) ≠ bit N (lo + 8)) → (∀ lo ∈ Bs, ∀ i, h i / 2 ^ lo % 4096 = 16) →
    (∀ lo ∈ Bs, e1 < 2 ^ lo) →
    ‖(1 / 2 ^ lam : ℝ) * ∑ Y ∈ range (2 ^ lam), (-1 : ℝ) ^ (∑ ε : Fin k → Bool,
        (s ((Y + xe h e1 ε) % 2 ^ lam) + s (Int.toNat (((N : ℤ) - Y - xe h e1 ε) % 2 ^ lam))))‖ ≤
      (1 - 2 ^ (-11 : ℤ)) ^ Bs.card

end DigitSums.D8RowMidband5

#print axioms DigitSums.D8RowMidband5.table
#print axioms DigitSums.D8RowMidband5.Psi_diff
#print axioms DigitSums.D8RowMidband5.sum_collapse
#print axioms DigitSums.D8RowMidband5.parity_pair
#print axioms DigitSums.D8RowMidband5.parityCancelExhaustiveTwo
#print axioms DigitSums.D8RowMidband5.colNorm_trans
