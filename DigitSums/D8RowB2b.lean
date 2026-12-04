import Mathlib
import DigitSums.D8RowB2
import DigitSums.D8Analytic5

/-!
# D8 Row 3, continued (work package D8-B3): Theorem `pv-thm:wg115-B` from Input V and
Proposition `pv-prop:wg115-RB`

Paper: `papers-staging/D8-central-without-note/central_without_the_note.tex`, Subsections
`pv-sec-inputv` and `pv-sec-wg115`.

* Part 1. The window selection in the proof of Theorem `pv-thm:wg115-B` (the "heavy parts"
  argument), for any additive count `f` with `f a b ≤ b - a` (`select`).
* Part 2. `S_k`, `C(u)`, `V_λ`, `F_{ν₁,μ₂,c}`, the Wiener norm, and the named inputs `InputV`
  (Proposition `pviv-prop:inputV`), `RBwith A C` (Proposition `pv-prop:wg115-RB` with an explicit
  `O`-constant `C`) and `RemCompat` (the conclusion of Remark `pviv-rem:compat`, from Lemma
  `pv-lem:wg115-WF`).
* Part 3. `thmBsup_of : InputV → RBwith 1 (11/4) → RemCompat → ThmBsup 1` (Theorem
  `pv-thm:wg115-B`, first conclusion, `A = 1`), and Row 3 / Theorem 6.31 (b) from these.
-/

set_option autoImplicit false

namespace DigitSums.D8RowB2b

open Finset

/-! ## Part 1: the window selection of the proof of Theorem `pv-thm:wg115-B` -/

section Abstract

variable (f : ℕ → ℕ → ℕ)

/-- `f` counts something on `[a, b)`, additively. -/
def Additive : Prop := ∀ a b c, a ≤ b → b ≤ c → f a c = f a b + f b c

/-- At most one per position. -/
def Bounded : Prop := ∀ a b, a ≤ b → f a b ≤ b - a

variable {f}

theorem split_sum (hA : Additive f) (a w : ℕ) : ∀ m,
    f a (a + m * w) = ∑ i ∈ range m, f (a + i * w) (a + i * w + w)
  | 0 => by
    have h := hA a a a le_rfl le_rfl
    simp only [zero_mul, add_zero, sum_range_zero]; omega
  | m + 1 => by
    rw [sum_range_succ, ← split_sum hA a w m,
      show a + (m + 1) * w = a + m * w + w by ring]
    exact hA _ _ _ (by omega) (by omega)

/-- **One step**: cut `[a, a + ℓ)` into `m` parts of width `w = ⌊ℓ/m⌋` and a remainder. Either two
heavy parts (at least `M`) have indices at least `2` apart, or two adjacent parts carry all but
`(m-2)(M-1) + (m-1)` of the count. -/
theorem step (hA : Additive f) (hB : Bounded f) (a ℓ m M : ℕ) (hm : 2 ≤ m) (hM : 1 ≤ M)
    (hcount : m * M ≤ f a (a + ℓ)) :
    (∃ i j, i + 2 ≤ j ∧ j < m ∧ M ≤ f (a + i * (ℓ / m)) (a + i * (ℓ / m) + ℓ / m) ∧
        M ≤ f (a + j * (ℓ / m)) (a + j * (ℓ / m) + ℓ / m)) ∨
    (∃ i, i + 1 < m ∧
        f a (a + ℓ) ≤ f (a + i * (ℓ / m)) (a + i * (ℓ / m) + 2 * (ℓ / m)) + (m - 2) * (M - 1) + (m - 1)) := by
  set w := ℓ / m with hw
  set g : ℕ → ℕ := fun i => f (a + i * w) (a + i * w + w) with hg
  have hmw : m * w ≤ ℓ := Nat.mul_div_le ℓ m
  have hrem : ℓ - m * w ≤ m - 1 := by
    have h1 := Nat.div_add_mod ℓ m
    have h2 := Nat.mod_lt ℓ (show 0 < m by omega)
    rw [← hw] at h1
    omega
  have htot : f a (a + ℓ) = ∑ i ∈ range m, g i + f (a + m * w) (a + ℓ) := by
    rw [hA a (a + m * w) (a + ℓ) (by omega) (by omega), split_sum hA a w m]
  have hr : f (a + m * w) (a + ℓ) ≤ m - 1 := by
    have := hB (a + m * w) (a + ℓ) (by omega); omega
  classical
  set H := (range m).filter (fun i => M ≤ g i) with hH
  by_cases hfar : ∃ i ∈ H, ∃ j ∈ H, i + 2 ≤ j
  · obtain ⟨i, hi, j, hj, hij⟩ := hfar
    simp only [hH, mem_filter, mem_range] at hi hj
    exact Or.inl ⟨i, j, hij, hj.1, hi.2, hj.2⟩
  push Not at hfar
  have hne : H.Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    have hlight : ∀ i ∈ range m, g i ≤ M - 1 := by
      intro i hi
      by_contra hc
      have : i ∈ H := by simp only [hH, mem_filter]; exact ⟨hi, by omega⟩
      rw [hemp] at this; simp at this
    have : ∑ i ∈ range m, g i ≤ m * (M - 1) := by
      have := sum_le_card_nsmul (range m) g (M - 1) hlight
      simpa only [card_range, smul_eq_mul] using this
    have h3 : m * (M - 1) + m = m * M := by
      rw [← Nat.mul_succ]; congr 1; omega
    omega
  set i0 := H.min' hne with hi0
  have hi0H : i0 ∈ H := min'_mem H hne
  have hi0m : i0 < m := by simp only [hH, mem_filter, mem_range] at hi0H; exact hi0H.1
  set j := if i0 + 1 < m then i0 else i0 - 1 with hj
  have hjm : j + 1 < m := by rw [hj]; split_ifs with h <;> omega
  have hheavy : ∀ i ∈ range m, i ≠ j → i ≠ j + 1 → g i ≤ M - 1 := by
    intro i hi h1 h2
    by_contra hc
    have hiH : i ∈ H := by simp only [hH, mem_filter]; exact ⟨hi, by omega⟩
    have hle : i0 ≤ i := min'_le H i hiH
    have hfar' := hfar i0 hi0H i hiH
    have him := mem_range.1 hi
    rw [hj] at h1 h2
    split_ifs at h1 h2 with h <;> omega
  refine Or.inr ⟨j, hjm, ?_⟩
  have hsub : ({j, j + 1} : Finset ℕ) ⊆ range m := by
    intro x hx; simp only [mem_insert, mem_singleton] at hx; rw [mem_range]; omega
  have hsplit := sum_sdiff hsub (f := g)
  rw [sum_pair (by omega)] at hsplit
  have hcard : (range m \ {j, j + 1}).card = m - 2 := by
    rw [card_sdiff_of_subset hsub, card_range, card_pair (by omega)]
  have hrest : ∑ i ∈ range m \ {j, j + 1}, g i ≤ (m - 2) * (M - 1) := by
    have := sum_le_card_nsmul (range m \ {j, j + 1}) g (M - 1) (by
      intro i hi
      simp only [mem_sdiff, mem_insert, mem_singleton, not_or] at hi
      exact hheavy i hi.1 hi.2.1 hi.2.2)
    rwa [hcard, smul_eq_mul] at this
  have hpair : g j + g (j + 1) = f (a + j * w) (a + j * w + 2 * w) := by
    simp only [hg]
    rw [hA (a + j * w) (a + j * w + w) (a + j * w + 2 * w) (by linarith) (by linarith)]
    congr 2 <;> ring
  omega

/-- **The repeated step** with `m = 14`: each step keeps two adjacent parts, so the length
shrinks by a factor of at least `7`, and loses at most `12 M + 1` of the count. -/
theorem iterate (hA : Additive f) (hB : Bounded f) (M τ' : ℕ) (hM : 1 ≤ M) (hMτ : 2 * τ' + 2 ≤ M) :
    ∀ k a ℓ, ℓ < 14 * 7 ^ k → 14 * M + k * (12 * M + 1) ≤ f a (a + ℓ) →
    ∃ i j w, a ≤ i ∧ i + 2 * w ≤ j ∧ j + w ≤ a + ℓ ∧ 2 * τ' + 2 ≤ w ∧ 14 * w ≤ ℓ ∧
      M ≤ f i (i + w) ∧ M ≤ f j (j + w) := by
  intro k
  induction k with
  | zero =>
    intro a ℓ hℓ hc
    have := hB a (a + ℓ) (by omega)
    simp at hℓ; omega
  | succ k ih =>
    intro a ℓ hℓ hc
    have hfl := hB a (a + ℓ) (by omega)
    set w := ℓ / 14 with hw
    have h14 : 14 * w ≤ ℓ := Nat.mul_div_le ℓ 14
    have hlt : ℓ < 14 * (w + 1) := by
      have := Nat.lt_mul_div_succ ℓ (show 0 < 14 by norm_num); rw [hw]; linarith
    have hwτ : 2 * τ' + 2 ≤ w := by
      by_contra hcon
      have : 14 * (w + 1) ≤ 14 * M := by omega
      have h2 : k * (12 * M + 1) ≥ 0 := Nat.zero_le _
      omega
    rcases step hA hB a ℓ 14 M (by norm_num) hM (by
        have : (k + 1) * (12 * M + 1) ≥ 0 := Nat.zero_le _
        omega) with ⟨i, j, hij, hj14, hi, hj⟩ | ⟨i, hi14, hrest⟩
    · refine ⟨a + i * w, a + j * w, w, by omega, ?_, ?_, hwτ, h14, hi, hj⟩
      · have : (i + 2) * w ≤ j * w := Nat.mul_le_mul_right w hij
        nlinarith
      · have : (j + 1) * w ≤ 14 * w := Nat.mul_le_mul_right w (by omega)
        nlinarith
    · rw [← hw] at hrest
      have hP : 7 ^ (k + 1) = 7 * 7 ^ k := by ring
      have hℓ' : 2 * w < 14 * 7 ^ k := by omega
      have hc' : 14 * M + k * (12 * M + 1) ≤ f (a + i * w) (a + i * w + 2 * w) := by
        have e : (k + 1) * (12 * M + 1) = k * (12 * M + 1) + 12 * M + 1 := by ring
        have e2 : (14 - 2) * (M - 1) = 12 * M - 12 := by omega
        omega
      obtain ⟨i', j', w', h1, h2, h3, h4, h5, h6, h7⟩ := ih (a + i * w) (2 * w) hℓ' hc'
      refine ⟨i', j', w', by omega, h2, ?_, h4, by omega, h6, h7⟩
      have : (i + 2) * w ≤ 14 * w := Nat.mul_le_mul_right w (by omega)
      nlinarith

/-- **Window selection** (proof of Theorem `pv-thm:wg115-B`, first paragraph). If `[a, b)` with
`b - a ≤ m₀ ρ_max` carries at least `T_need = (m₀ + 14k) M + 20 τ + 30`, there are windows
`[σ₁, σ₁ + ρ)`, `[σ₂, σ₂ + ρ)` with `M` each, `σ₂ ≥ σ₁ + 2ρ`, `2τ + 2 ≤ ρ ≤ ρ_max`, inside
`[a, σ_end)` with `σ_end ≤ b` and `f a σ_end ≤ T_need`. The paper's side conditions:
`M₀ > 4τ + 7` (here `M ≥ 2τ + 3` suffices), `⌈log_{10/3} L⌉ ≥ 6` (`6 ≤ k`), and here also
`k ≤ 20τ + 29` and `b - a < 14 · 7^k` (both hold in the theorem's setting, `k = ⌈log_{10/3} L⌉`). -/
theorem select (hA : Additive f) (hB : Bounded f) (a b M τ' m0 ρmax k : ℕ)
    (hab : a ≤ b) (h1 : b - a ≤ m0 * ρmax) (hm0 : 14 ≤ m0) (hM : 2 * τ' + 3 ≤ M)
    (hk6 : 6 ≤ k) (hkτ : k ≤ 20 * τ' + 29) (hL : b - a < 14 * 7 ^ k)
    (hcount : (m0 + 14 * k) * M + 20 * τ' + 30 ≤ f a b) :
    ∃ σ1 σ2 ρ σend, a ≤ σ1 ∧ σ1 + 2 * ρ ≤ σ2 ∧ σ2 + ρ ≤ σend ∧ σend ≤ b ∧
      2 * τ' + 2 ≤ ρ ∧ ρ ≤ ρmax ∧ M ≤ f σ1 (σ1 + ρ) ∧ M ≤ f σ2 (σ2 + ρ) ∧
      f a σend ≤ (m0 + 14 * k) * M + 20 * τ' + 30 := by
  set Tn := (m0 + 14 * k) * M + 20 * τ' + 30 with hTn
  classical
  have hex : ∃ t, Tn ≤ f a (a + t) := ⟨b - a, by rwa [show a + (b - a) = b by omega]⟩
  set t := Nat.find hex with ht
  have hts : Tn ≤ f a (a + t) := Nat.find_spec hex
  have htb : t ≤ b - a := Nat.find_min' hex (by rwa [show a + (b - a) = b by omega])
  have htle : f a (a + t) ≤ Tn := by
    rcases Nat.eq_zero_or_pos t with h0 | hpos
    · have := hB a (a + t) (by omega); omega
    · have hmin := Nat.find_min hex (show t - 1 < t by omega)
      have hsp := hA a (a + (t - 1)) (a + t) (by omega) (by omega)
      have hb1 := hB (a + (t - 1)) (a + t) (by omega)
      omega
  have hfl := hB a (a + t) (by omega)
  -- the first round, with `m₀` parts
  set w := t / m0 with hw
  have hm0w : m0 * w ≤ t := Nat.mul_div_le t m0
  have hlt : t < m0 * (w + 1) := by
    have := Nat.lt_mul_div_succ t (show 0 < m0 by omega); rw [hw]; linarith
  have hwρ : w ≤ ρmax := by
    rw [hw]; apply Nat.div_le_of_le_mul; exact le_trans htb (by linarith)
  have hm0M : m0 * M ≤ Tn := by
    have : m0 * M ≤ (m0 + 14 * k) * M := Nat.mul_le_mul_right M (by omega)
    omega
  have hwτ : 2 * τ' + 2 ≤ w := by
    by_contra hcon
    have : m0 * (w + 1) ≤ m0 * M := Nat.mul_le_mul_left m0 (by omega)
    omega
  have hM1 : 1 ≤ M := by omega
  rcases step hA hB a t m0 M (by omega) hM1 (by omega) with
      ⟨i, j, hij, hjm, hi, hj⟩ | ⟨i, him, hrest⟩
  · refine ⟨a + i * w, a + j * w, w, a + t, by omega, ?_, ?_, by omega, hwτ, hwρ, hi, hj, htle⟩
    · have : (i + 2) * w ≤ j * w := Nat.mul_le_mul_right w hij
      nlinarith
    · have : (j + 1) * w ≤ m0 * w := Nat.mul_le_mul_right w (by omega)
      nlinarith
  · -- zoom into two adjacent parts and iterate with `m = 14`
    rw [← hw] at hrest
    have h2w : 2 * w ≤ t := by
      have : 2 * w ≤ m0 * w := Nat.mul_le_mul_right w (by omega)
      omega
    have hc' : 14 * M + k * (12 * M + 1) ≤ f (a + i * w) (a + i * w + 2 * w) := by
      have e1 : (m0 - 2) * (M - 1) + 2 * M + m0 = m0 * M + 2 := by
        obtain ⟨m', rfl⟩ : ∃ m', m0 = m' + 2 := ⟨m0 - 2, by omega⟩
        obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
        simp only [Nat.add_sub_cancel]; ring
      have e2 : (m0 + 14 * k) * M = m0 * M + 14 * (k * M) := by ring
      have e3 : k * (12 * M + 1) = 12 * (k * M) + k := by ring
      have e4 : 6 * M ≤ k * M := Nat.mul_le_mul_right M hk6
      omega
    obtain ⟨i', j', w', h1', h2', h3', h4', h5', h6', h7'⟩ :=
      iterate hA hB M τ' hM1 (by omega) k (a + i * w) (2 * w) (by omega) hc'
    refine ⟨i', j', w', a + t, by omega, h2', ?_, by omega, h4', by omega, h6', h7', htle⟩
    have : (i + 2) * w ≤ m0 * w := Nat.mul_le_mul_right w (by omega)
    nlinarith

end Abstract

/-! ## Part 2: the objects of Subsection 6.1 and the named inputs -/

open DigitSums.D8Coverage DigitSums.D8RowB2

/-- The 6.1 count with natural endpoints: `T(n; [a, b))`. -/
noncomputable def fT (n L : ℕ) (a b : ℕ) : ℕ := Tp n L a b

theorem fT_additive (n L : ℕ) : Additive (fT n L) := by
  intro a b c hab hbc
  unfold fT
  exact Tp_add n L (by exact_mod_cast hab) (by exact_mod_cast hbc)

theorem fT_bounded (n L : ℕ) : Bounded (fT n L) := by
  intro a b hab
  unfold fT Tp
  calc _ ≤ (Ico a b).card := by
        apply card_le_card
        intro p hp
        simp only [mem_filter, mem_range] at hp
        obtain ⟨-, h1, h2, -⟩ := hp
        have h1' : a ≤ p := by exact_mod_cast h1
        have h2' : p < b := by exact_mod_cast h2
        exact mem_Ico.2 ⟨h1', h2'⟩
    _ = b - a := Nat.card_Ico a b

/-- `c_j(u) = 1[(u mod 2^j) > (n mod 2^j)]`, the borrow into bit `j` in `n - u`. -/
def bor (n j u : ℕ) : ℕ := if n % 2 ^ j < u % 2 ^ j then 1 else 0

/-- `C(u) = Σ_{j=1}^{L-1} c_j(u)`. -/
def Cb (n L u : ℕ) : ℕ := ∑ j ∈ Ico 1 L, bor n j u

/-- `V_λ(u) = (-1)^{Σ_{j=1}^{λ-1} c_j(u)}`. -/
def Vl (n lam u : ℕ) : ℂ := (-1) ^ (∑ j ∈ Ico 1 lam, bor n j u)

/-- `S_k = Σ_{1 ≤ m < n} Λ(m) (-1)^{C(m)} e(k m / 2^L)`. -/
noncomputable def Sk (n L : ℕ) (k : ℤ) : ℂ :=
  ∑ m ∈ Ico 1 n, (ArithmeticFunction.vonMangoldt m : ℂ) * (-1) ^ (Cb n L m) *
    Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) * m / 2 ^ L))

/-- `F_{ν₁, μ₂, c}(y) = V_{μ₂}(y + 2^{ν₁} c) V_{μ₂}(y)` on `ℤ/2^{μ₂}` (read on `[0, 2^{μ₂})`; the
first argument is reduced modulo `2^{μ₂}`, the period of `V_{μ₂}`). -/
def Fw (n ν1 μ2 : ℕ) (c : ℤ) (y : ℕ) : ℂ :=
  Vl n μ2 ((((y : ℤ) + 2 ^ ν1 * c) % 2 ^ μ2).toNat) * Vl n μ2 y

/-- The discrete Wiener norm `‖F‖_A = Σ_{h mod 2^{μ₂}} |F̂(h)|` (`D8Analytic5.W`). -/
noncomputable def wien (μ2 : ℕ) (F : ℕ → ℂ) : ℝ := D8Analytic5.W (2 ^ μ2) F

/-- **Published-in-paper input: Proposition `pviv-prop:inputV` (Input V)**, D8 Subsection 6.1
(provisional). "Let `L ≥ 200`, `n ∈ [2^{L-1}, 2^L)`, and `k ∈ ℤ`. Let `τ, ρ, σ₁, σ₂, M` be
positive integers satisfying `⌈2L/3⌉ ≤ σ₁`, `2τ+2 ≤ ρ`, `σ₂ ≥ σ₁+2ρ`, `E' := L-σ₂-ρ ≥ 40ρ`, and
suppose `T(n;W₁) ≥ M` and `T(n;W₂) ≥ M`, where `W₁ := [σ₁,σ₁+ρ)` and `W₂ := [σ₂,σ₂+ρ)`. Set
`μ₂ := σ₂+2ρ+2`, and let `F_max` be any upper bound satisfying
`‖F_{ν₁,μ₂,c}‖_A ≤ 2^{max(0,⌈L/2⌉-2ρ-ν₁)/2} F_max` for every `ν₁ ∈ [⌊(L-τ-4)/2⌋-2ρ, σ₂-2ρ]` and
every `c ∈ ℤ`. Put `Off₀ := F_max² · (4L) · 2^{-E'+7ρ+6}`. Then there is an absolute constant
`L_V ≥ 200` such that, if `L ≥ L_V`, then with `c₁ := 2^{-29}`, `c₂ := 1/8`, `C_V := 8`,
`|S_k| ≤ n L^{C_V} (e^{-c₁M} + 2^{-c₂ρ} + 2^{-c₂τ} + 2^{-(E'-2)/4} + Off₀^{1/4})`."
`ν₁ ≥ 1` is the standing convention `1 ≤ ν₁ < μ₂` of the definition of `F`. -/
def InputV : Prop :=
  ∃ LV : ℕ, 200 ≤ LV ∧ ∀ L ≥ LV, ∀ n : ℕ, InRange n L → ∀ k : ℤ, ∀ τ ρ σ1 σ2 M : ℕ,
    0 < τ → 0 < ρ → 0 < σ1 → 0 < σ2 → 0 < M →
    c2L3 L ≤ σ1 → 2 * τ + 2 ≤ ρ → σ1 + 2 * ρ ≤ σ2 → σ2 + ρ + 40 * ρ ≤ L →
    M ≤ fT n L σ1 (σ1 + ρ) → M ≤ fT n L σ2 (σ2 + ρ) →
    ∀ Fmax : ℝ,
      (∀ ν1 : ℕ, 1 ≤ ν1 → ((L : ℤ) - τ - 4) / 2 - 2 * ρ ≤ ν1 → ν1 + 2 * ρ ≤ σ2 → ∀ c : ℤ,
        wien (σ2 + 2 * ρ + 2) (Fw n ν1 (σ2 + 2 * ρ + 2) c) ≤
          (2 : ℝ) ^ ((max 0 ((cL2 L : ℤ) - 2 * ρ - ν1) : ℤ) / (2 : ℝ)) * Fmax) →
      ‖Sk n L k‖ ≤ n * (L : ℝ) ^ 8 *
        (Real.exp (-(c1 * M)) + (2 : ℝ) ^ (-(c2 * ρ)) + (2 : ℝ) ^ (-(c2 * τ)) +
          (2 : ℝ) ^ (-(((L : ℝ) - σ2 - ρ - 2) / 4)) +
          (Fmax ^ 2 * (4 * L) * (2 : ℝ) ^ (-((L : ℝ) - σ2 - ρ) + 7 * ρ + 6)) ^ (1 / 4 : ℝ))

/-- **Proposition `pv-prop:wg115-RB` (route B)** with an explicit constant `C` in its
`O(n L^{-A-1})`: "Let `A ≥ 1`, `K = 2^17(A+10)^{1/2}`, `η = K(ln L/L)^{1/2}`, `C_T = 8π²e²K²`. For
`L ≥ L₀(A)` and `|δ| ≤ η`, `S_n(1/2+δ) = (-1)^{s(n)} Σ_{k mod 2^L} p_k S_k + O(nL^{-A-1})`,
`Σ_k |p_k| ≤ e^{3C_T(ln L)²}`." The paper's statement has an unspecified constant (`RB A`); its
proof (Taylor truncation at degree `⌈C_T ln L⌉`) gives an error `≤ (n+1) L^{-C_T}`-size, so every
`C > 0` is available. Theorem `pv-thm:wg115-B`'s constant `4` needs `C ≤ 11/4`. -/
def RBwith (A C : ℝ) : Prop :=
  ∃ L0 : ℕ, ∀ L ≥ L0, ∀ n : ℕ, InRange n L → ∀ δ : ℝ, |δ| ≤ etaB A L →
    ∃ p : ℕ → ℂ, ∑ k ∈ range (2 ^ L), ‖p k‖ ≤ Real.exp (3 * CT A * Real.log L ^ 2) ∧
      ‖D8Coverage.Sn n (1 / 2 + δ) - (-1) ^ (DigitSums.s n) * ∑ k ∈ range (2 ^ L), p k * Sk n L k‖
        ≤ C * n * (L : ℝ) ^ (-A - 1)

/-- Proposition `pv-prop:wg115-RB` as printed (some constant). -/
def RB (A : ℝ) : Prop := ∃ C : ℝ, RBwith A C

/-- The exponent of Remark `pviv-rem:compat`:
`log₂ F_max ≤ (3ρ+3)/2 + 2R + 4R log₂(L+2) + 5 log₂(L+3) + 9`. -/
noncomputable def PhiC (L ρ R : ℕ) : ℝ :=
  (3 * ρ + 3) / 2 + 2 * R + 4 * R * Real.logb 2 (L + 2) + 5 * Real.logb 2 (L + 3) + 9

/-- **Remark `pviv-rem:compat`** (its conclusion, from Lemma `pv-lem:wg115-WF`): in the setting
of Theorem `pv-thm:wg115-B` (windows `W₁, W₂ ⊂ [σ_a, σ_end)`, `σ₂ + ρ ≤ σ_end`, `E' ≥ 40ρ`,
`ρ ≥ 4`), for every `ν₁ ∈ [⌊(L-τ-4)/2⌋-2ρ, σ₂-2ρ]` and `c ∈ ℤ`,
`‖F_{ν₁,μ₂,c}‖_A ≤ 2^{max(0,⌈L/2⌉-2ρ-ν₁)/2} F_max` with
`log₂ F_max = (3ρ+3)/2 + 2R + 4R log₂(L+2) + 5 log₂(L+3) + 9`, `R = 1 + T(n; [⌈L/2⌉, σ_end))`.
To be proved from Lemma `pv-lem:wg115-WF` (continuation). -/
def RemCompat : Prop :=
  ∀ L n : ℕ, InRange n L → ∀ τ ρ σ2 σend : ℕ, 4 ≤ ρ → c2L3 L ≤ σ2 → σ2 + ρ ≤ σend →
    σ2 + ρ + 40 * ρ ≤ L →
    ∀ ν1 : ℕ, 1 ≤ ν1 → ((L : ℤ) - τ - 4) / 2 - 2 * ρ ≤ ν1 → ν1 + 2 * ρ ≤ σ2 → ∀ c : ℤ,
      wien (σ2 + 2 * ρ + 2) (Fw n ν1 (σ2 + 2 * ρ + 2) c) ≤
        (2 : ℝ) ^ ((max 0 ((cL2 L : ℤ) - 2 * ρ - ν1) : ℤ) / (2 : ℝ)) *
          (2 : ℝ) ^ PhiC L ρ (1 + fT n L (cL2 L) σend)

/-! ## Part 3: Theorem `pv-thm:wg115-B` (first conclusion) from Input V, RB and the Remark -/

theorem two_rpow (y : ℝ) : (2 : ℝ) ^ y = Real.exp (Real.log 2 * y) :=
  Real.rpow_def_of_pos (by norm_num) y

/-- `Off₀^{1/4} ≤ 2^{-Y}` once the exponent of `Off₀` is at most `-4Y`. -/
theorem off_bound (X lb e Y : ℝ) (Lr : ℝ) (hL : 0 < Lr) (hlb : lb = Real.logb 2 (4 * Lr))
    (hexp : 2 * X + lb + e ≤ -4 * Y) :
    (((2 : ℝ) ^ X) ^ 2 * (4 * Lr) * (2 : ℝ) ^ e) ^ (1 / 4 : ℝ) ≤ (2 : ℝ) ^ (-Y) := by
  have h4 : (4 * Lr) = (2 : ℝ) ^ lb := by
    rw [hlb, Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]
  have hsq : ((2 : ℝ) ^ X) ^ 2 = (2 : ℝ) ^ (2 * X) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; push_cast; ring
  rw [h4, hsq, ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num),
    ← Real.rpow_mul (by norm_num)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  linarith

/-- `L` large for Theorem B's proof: `⌈log_{10/3} L⌉ ≥ 6` and `L < 14 · 7^{⌈log_{10/3} L⌉}`. -/
theorem k_facts (L : ℕ) (hL : 1000 ≤ L) :
    6 ≤ ⌈Real.logb (10 / 3) L⌉₊ ∧ L < 14 * 7 ^ ⌈Real.logb (10 / 3) L⌉₊ := by
  have hLr : (1000 : ℝ) ≤ L := by exact_mod_cast hL
  have hl3 : 0 < Real.log (10 / 3) := Real.log_pos (by norm_num)
  have hLpos : (0 : ℝ) < L := by linarith
  constructor
  · have : ((5 : ℕ) : ℝ) < Real.logb (10 / 3) L := by
      unfold Real.logb
      rw [lt_div_iff₀ hl3]
      have h1 : (5 : ℝ) * Real.log (10 / 3) = Real.log ((10 / 3) ^ 5) := by
        rw [Real.log_pow]; norm_num
      push_cast; rw [h1]
      exact Real.log_lt_log (by norm_num) (by norm_num; linarith)
    exact Nat.lt_ceil.2 this
  · set k := ⌈Real.logb (10 / 3) L⌉₊
    have hk : Real.logb (10 / 3) L ≤ k := Nat.le_ceil _
    have h1 : (L : ℝ) ≤ (10 / 3 : ℝ) ^ k := by
      calc (L : ℝ) = (10 / 3 : ℝ) ^ (Real.logb (10 / 3) L) :=
            (Real.rpow_logb (by norm_num) (by norm_num) hLpos).symm
        _ ≤ (10 / 3 : ℝ) ^ (k : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hk
        _ = (10 / 3 : ℝ) ^ k := Real.rpow_natCast _ _
    have h2 : (10 / 3 : ℝ) ^ k ≤ 7 ^ k := pow_le_pow_left₀ (by norm_num) (by norm_num) k
    have h3 : (L : ℝ) < 14 * 7 ^ k := by
      have : (0 : ℝ) < 7 ^ k := by positivity
      linarith
    exact_mod_cast h3

/-- The five terms of Input V, each at most `2^{-Y}`. -/
theorem five_terms (Y M ρ τ E' X lb Lr : ℝ) (hL : 0 < Lr) (hlb : lb = Real.logb 2 (4 * Lr))
    (hM : Y * Real.log 2 ≤ c1 * M) (hρ : Y ≤ c2 * ρ) (hτ : Y ≤ c2 * τ) (hE : Y ≤ (E' - 2) / 4)
    (hoff : 2 * X + lb + (-E' + 7 * ρ + 6) ≤ -4 * Y) :
    Real.exp (-(c1 * M)) + (2 : ℝ) ^ (-(c2 * ρ)) + (2 : ℝ) ^ (-(c2 * τ)) +
        (2 : ℝ) ^ (-((E' - 2) / 4)) +
        (((2 : ℝ) ^ X) ^ 2 * (4 * Lr) * (2 : ℝ) ^ (-E' + 7 * ρ + 6)) ^ (1 / 4 : ℝ)
      ≤ 5 * (2 : ℝ) ^ (-Y) := by
  have ha : Real.exp (-(c1 * M)) ≤ (2 : ℝ) ^ (-Y) := by
    rw [two_rpow]; apply Real.exp_le_exp.2; linarith
  have hb : (2 : ℝ) ^ (-(c2 * ρ)) ≤ (2 : ℝ) ^ (-Y) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hc : (2 : ℝ) ^ (-(c2 * τ)) ≤ (2 : ℝ) ^ (-Y) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hd : (2 : ℝ) ^ (-((E' - 2) / 4)) ≤ (2 : ℝ) ^ (-Y) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have he := off_bound X lb (-E' + 7 * ρ + 6) Y Lr hL hlb hoff
  linarith

/-- `L^8 · 2^{-Y} · e^{3 C_T (ln L)²} = L^{-2}/4` at `A = 1`. -/
theorem key_identity (L : ℕ) (hL : 0 < L) :
    Real.exp (3 * CT 1 * Real.log L ^ 2) * ((L : ℝ) ^ 8 * (2 : ℝ) ^ (-Yb 1 L)) =
      (L : ℝ) ^ (-(1 : ℝ) - 1) / 4 := by
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  set x := Real.log L with hx
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hY : Yb 1 L * Real.log 2 = 3 * CT 1 * x ^ 2 + 2 * x + 8 * x + 2 * Real.log 2 := by
    unfold Yb Delta CV Real.logb
    field_simp
    ring
  have h8 : (L : ℝ) ^ 8 = Real.exp (8 * x) := by
    rw [hx, ← Real.exp_log hLr, ← Real.exp_nat_mul, Real.exp_log hLr]; norm_num
  have hm2 : (L : ℝ) ^ (-(1 : ℝ) - 1) = Real.exp (-2 * x) := by
    rw [Real.rpow_def_of_pos hLr, hx]; ring_nf
  have h4 : (1 / 4 : ℝ) = Real.exp (-(2 * Real.log 2)) := by
    rw [Real.exp_neg, show 2 * Real.log 2 = Real.log 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num, Real.exp_log (by norm_num)]
    norm_num
  rw [two_rpow, h8, hm2, div_eq_mul_one_div, h4, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  congr 1
  have : Real.log 2 * -Yb 1 L = -(Yb 1 L * Real.log 2) := by ring
  rw [this, hY]; ring

/-- **Paper: D8 Subsection 6.2, Theorem `pv-thm:wg115-B`, first conclusion at `A = 1`**, from
Input V (`InputV`), Proposition `pv-prop:wg115-RB` with its `O`-constant `≤ 11/4`
(`RBwith 1 (11/4)`) and the conclusion of Remark `pviv-rem:compat` (`RemCompat`). Covered: the
window selection (`select`), the check that each term of Input V is at most
`2^{-Δ-C_V log₂L-2}`, and the combination with route B. Not covered: the three inputs. -/
theorem thmBsup_of (hV : InputV) (hRB : RBwith 1 (11 / 4)) (hC : RemCompat) : ThmBsup 1 := by
  obtain ⟨LV, -, hV⟩ := hV
  obtain ⟨L0, hRB⟩ := hRB
  refine ⟨max (max LV L0) 1000, ?_⟩
  intro L hL n hn σa σb h1 h2 h3 h4 h5 h6 δ hδ
  simp only [ge_iff_le, max_le_iff] at hL
  obtain ⟨⟨hLV, hL0⟩, hL1000⟩ := hL
  have hLr : (1000 : ℝ) ≤ L := by exact_mod_cast hL1000
  have hLpos : (0 : ℝ) < L := by linarith
  obtain ⟨hk6, hkL⟩ := k_facts L hL1000
  have hl2a := Real.log_two_gt_d9
  have hl2b := Real.log_two_lt_d9
  have hl2 : 0 < Real.log 2 := by linarith
  have hx0 : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
  have hCT := CT_one_nonneg
  -- the parameters
  have hD0 : 0 ≤ Delta 1 L := by
    unfold Delta; apply div_nonneg _ hl2.le; positivity
  have hlL : Real.logb 2 L = Real.log L / Real.log 2 := rfl
  have hlLx : Real.log L ≤ Real.logb 2 L := by
    rw [hlL, le_div_iff₀ hl2]; nlinarith
  have hlb : Real.logb 2 (4 * L) = 2 + Real.logb 2 L := by
    unfold Real.logb
    rw [Real.log_mul (by norm_num) hLpos.ne', show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    field_simp; push_cast; ring
  have hY : Yb 1 L = Delta 1 L + 8 * Real.logb 2 L + 2 := by unfold Yb CV; ring
  have hY2 : 2 ≤ Yb 1 L := by rw [hY]; nlinarith
  have hτY : 8 * Yb 1 L ≤ (tauB 1 L : ℝ) := by
    have := Nat.le_ceil (Yb 1 L / c2); unfold tauB; unfold c2 at this ⊢
    rw [div_div_eq_mul_div, div_one] at this ⊢; linarith
  have hτY' : (tauB 1 L : ℝ) < 8 * Yb 1 L + 1 := by
    have := Nat.ceil_lt_add_one (show 0 ≤ Yb 1 L / c2 by unfold c2; positivity)
    unfold tauB; unfold c2 at this ⊢
    rw [div_div_eq_mul_div, div_one] at this ⊢; linarith
  have hMY : Yb 1 L * Real.log 2 * 2 ^ 29 + 16 ≤ (M0B 1 L : ℝ) := by
    have := Nat.le_ceil (Yb 1 L * Real.log 2 / c1); unfold M0B; unfold c1 at this ⊢
    rw [div_div_eq_mul_div, div_one] at this ⊢; push_cast; linarith
  set τ := tauB 1 L with hτdef
  set M0 := M0B 1 L with hM0def
  set k := ⌈Real.logb (10 / 3) L⌉₊ with hkdef
  set m0 := m0B L σa σb with hm0def
  set ρmax := rhoMax L σb with hρmaxdef
  have hM : 2 * τ + 3 ≤ M0 := by
    have : ((2 * τ + 3 : ℕ) : ℝ) ≤ M0 := by push_cast; nlinarith
    exact_mod_cast this
  have hkτ : k ≤ 20 * τ + 29 := by
    have hl3 : 1 ≤ Real.log (10 / 3) := one_le_log_ten_thirds
    have h1 : Real.logb (10 / 3) L ≤ Real.log L := by
      unfold Real.logb; rw [div_le_iff₀ (by linarith)]; nlinarith
    have h2 := Nat.ceil_lt_add_one (show 0 ≤ Real.logb (10 / 3) (L : ℝ) by
      unfold Real.logb; exact div_nonneg hx0 (by linarith))
    have : (k : ℝ) ≤ ((20 * τ + 29 : ℕ) : ℝ) := by push_cast; rw [hkdef]; nlinarith
    exact_mod_cast this
  have hσbL : σb < L := by omega
  have hρpos : 0 < ρmax := by omega
  have h1' : σb - σa ≤ m0 * ρmax := by
    have hc : ((σb : ℝ) - σa) / ρmax ≤ m0 := by
      rw [hm0def]; unfold m0B
      exact (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)
    have hρr : (0 : ℝ) < ρmax := by exact_mod_cast hρpos
    rw [div_le_iff₀ hρr] at hc
    have : ((σb - σa : ℕ) : ℝ) ≤ ((m0 * ρmax : ℕ) : ℝ) := by
      rw [Nat.cast_sub h2.le]; push_cast; exact hc
    exact_mod_cast this
  have hL' : σb - σa < 14 * 7 ^ k := by omega
  have hcount : (m0 + 14 * k) * M0 + 20 * τ + 30 ≤ fT n L σa σb := by
    have := h4; unfold TneedB at this; unfold fT; exact_mod_cast this
  obtain ⟨σ1, σ2, ρ, σend, hs1, hs12, hs2e, hseb, hρτ, hρρ, hW1, hW2, hTend⟩ :=
    select (fT_additive n L) (fT_bounded n L) σa σb M0 τ m0 ρmax k h2.le h1'
      (le_max_left _ _) hM hk6 hkτ hL' hcount
  have h40ρ : 40 * ρ ≤ L - σb := by
    have := Nat.mul_div_le (L - σb) 40
    have : 40 * ρ ≤ 40 * ρmax := Nat.mul_le_mul_left 40 hρρ
    rw [hρmaxdef] at this; unfold rhoMax at this; omega
  have h40 : σ2 + ρ + 40 * ρ ≤ L := by omega
  have hτ1 : 1 ≤ τ := by
    have : (1 : ℝ) ≤ τ := by linarith
    exact_mod_cast this
  have hc2 : c2L3 L ≤ σ2 := by omega
  have hc23pos : 1 ≤ c2L3 L := by
    unfold c2L3; exact Nat.one_le_iff_ne_zero.2 (by
      rw [Ne, Nat.ceil_eq_zero, not_le]; positivity)
  set R := 1 + fT n L (cL2 L) σend with hRdef
  have hF := hC L n hn τ ρ σ2 σend (by omega) hc2 hs2e h40
  -- Input V for every frequency
  have hcl : cL2 L ≤ σa := by
    have : cL2 L ≤ c2L3 L := Nat.ceil_mono (by linarith)
    omega
  have hRle : (R : ℝ) ≤ 1 + (fT n L (cL2 L) σa : ℝ) + (TneedB 1 L σa σb : ℝ) := by
    have hsplit := fT_additive n L (cL2 L) σa σend hcl (by omega)
    have : fT n L σa σend ≤ TneedB 1 L σa σb := hTend
    rw [hRdef, hsplit]; push_cast
    have : (fT n L σa σend : ℝ) ≤ TneedB 1 L σa σb := by exact_mod_cast this
    linarith
  set lb := Real.logb 2 (4 * L) with hlbdef
  have hE6 : 16 * ((fT n L (cL2 L) σa : ℝ) + TneedB 1 L σa σb + 2) * lb + 8 * Delta 1 L +
      8 * (8 + 4) * lb ≤ ((L - σb : ℕ) : ℝ) := by
    have := h6; unfold CV at this; exact this
  have hEr : ((L - σb : ℕ) : ℝ) = L - σb := by rw [Nat.cast_sub hσbL.le]
  have hρE : 40 * (ρ : ℝ) ≤ L - σb := by
    rw [← hEr]; exact_mod_cast h40ρ
  have hσ2b : (σ2 : ℝ) + ρ ≤ σb := by exact_mod_cast (show σ2 + ρ ≤ σb by omega)
  have hlb2 : 2 ≤ lb := by rw [hlb]; have : 0 ≤ Real.logb 2 L := le_trans hx0 hlLx; linarith
  have hL2 : Real.logb 2 ((L : ℝ) + 2) ≤ lb :=
    Real.logb_le_logb_of_le (by norm_num) (by linarith) (by linarith)
  have hL3 : Real.logb 2 ((L : ℝ) + 3) ≤ lb :=
    Real.logb_le_logb_of_le (by norm_num) (by linarith) (by linarith)
  have hP0 : (0 : ℝ) ≤ fT n L (cL2 L) σa := Nat.cast_nonneg _
  have hT0 : (0 : ℝ) ≤ TneedB 1 L σa σb := Nat.cast_nonneg _
  have hR1 : (1 : ℝ) ≤ R := by rw [hRdef]; push_cast; linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ fT n L (cL2 L) σend)]
  have hSk : ∀ k' : ℕ, ‖Sk n L k'‖ ≤ n * (L : ℝ) ^ 8 * (5 * (2 : ℝ) ^ (-Yb 1 L)) := by
    intro k'
    have hVk := hV L hLV n hn k' τ ρ σ1 σ2 M0 (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) hρτ hs12 h40 hW1 hW2 _ hF
    refine hVk.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have hρr : (2 * (τ : ℝ) + 2) ≤ ρ := by exact_mod_cast hρτ
    apply five_terms (Yb 1 L) M0 ρ τ ((L : ℝ) - σ2 - ρ) (PhiC L ρ R) lb L hLpos hlbdef
    · unfold c1
      rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
      linarith
    · unfold c2; linarith
    · unfold c2; linarith
    · have hPT : 0 ≤ ((fT n L (cL2 L) σa : ℝ) + TneedB 1 L σa σb) * lb :=
        mul_nonneg (by linarith) (by linarith)
      rw [hY]; rw [hlb] at hE6 hPT; rw [hEr] at hE6
      have : 0 ≤ Real.logb 2 L := le_trans hx0 hlLx
      linarith
    · unfold PhiC
      have hR0 : (0 : ℝ) ≤ R := by linarith
      have q1 : (R : ℝ) * Real.logb 2 ((L : ℝ) + 2) ≤ R * lb := mul_le_mul_of_nonneg_left hL2 hR0
      have q2 : (R : ℝ) * lb ≤ (1 + (fT n L (cL2 L) σa : ℝ) + TneedB 1 L σa σb) * lb :=
        mul_le_mul_of_nonneg_right hRle (by linarith)
      have q3 : (R : ℝ) * 2 ≤ R * lb := mul_le_mul_of_nonneg_left hlb2 hR0
      have q4 : 0 ≤ (fT n L (cL2 L) σa : ℝ) * lb := mul_nonneg hP0 (by linarith)
      have q5 : 0 ≤ (TneedB 1 L σa σb : ℝ) * lb := mul_nonneg hT0 (by linarith)
      have hlL' : Real.logb 2 L ≤ lb := by rw [hlb]; linarith
      rw [hY]; rw [hEr] at hE6
      linarith
  -- route B
  obtain ⟨p, hp1, hp2⟩ := hRB L hL0 n hn δ hδ
  set B := (n : ℝ) * (L : ℝ) ^ 8 * (5 * (2 : ℝ) ^ (-Yb 1 L)) with hB
  have hB0 : 0 ≤ B := by positivity
  have hsum : ‖∑ k ∈ range (2 ^ L), p k * Sk n L k‖ ≤
      Real.exp (3 * CT 1 * Real.log L ^ 2) * B := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ k ∈ range (2 ^ L), ‖p k * Sk n L k‖ ≤ ∑ k ∈ range (2 ^ L), ‖p k‖ * B :=
          sum_le_sum (fun k _ => by
            rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hSk k) (norm_nonneg _))
      _ = (∑ k ∈ range (2 ^ L), ‖p k‖) * B := (sum_mul _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hp1 hB0
  have hneg : ‖(-1 : ℂ) ^ (DigitSums.s n) * ∑ k ∈ range (2 ^ L), p k * Sk n L k‖ =
      ‖∑ k ∈ range (2 ^ L), p k * Sk n L k‖ := by
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  have key := key_identity L (by omega)
  have hEB : Real.exp (3 * CT 1 * Real.log L ^ 2) * B = 5 * n * ((L : ℝ) ^ (-(1 : ℝ) - 1) / 4) := by
    rw [← key, hB]; ring
  have htri := norm_sub_norm_le (D8Coverage.Sn n (1 / 2 + δ))
    ((-1 : ℂ) ^ (DigitSums.s n) * ∑ k ∈ range (2 ^ L), p k * Sk n L k)
  rw [hneg] at htri
  have : ‖D8Coverage.Sn n (1 / 2 + δ)‖ ≤ 11 / 4 * n * (L : ℝ) ^ (-(1 : ℝ) - 1) +
      5 * n * ((L : ℝ) ^ (-(1 : ℝ) - 1) / 4) := by linarith
  have e : (11 / 4 : ℝ) * n * (L : ℝ) ^ (-(1 : ℝ) - 1) + 5 * n * ((L : ℝ) ^ (-(1 : ℝ) - 1) / 4) =
      4 * n * (L : ℝ) ^ (-(1 : ℝ) - 1) := by ring
  linarith

/-- Row 3 (`D8Coverage.CorB2` at `T₂ = T2B2`) from Input V, route B and Remark `pviv-rem:compat`. -/
theorem corB2_of_inputs (hV : InputV) (hRB : RBwith 1 (11 / 4)) (hC : RemCompat) : CorB2 T2B2 :=
  corB2_of_thmB (thmBsup_of hV hRB hC)

/-- **Theorem `pvcc-thm:conjC-all-n` (b)** with Row 3 reduced to Input V, route B (constant
`≤ 11/4`) and Remark `pviv-rem:compat`. -/
theorem conjC_every_large_n_inputs (κ C₄ : ℝ)
    (h1 : D8Coverage.ThmRpoly κ) (hW : D8Assembly.WSNearHalf 1)
    (hV : InputV) (hRB : RBwith 1 (11 / 4)) (hC : RemCompat)
    (h4 : MidBand (3 * 2 ^ 90 + 1) C₄) (h5 : Residual κ (3 * 2 ^ 90 + 1) C₄)
    (hZ : D8Interfaces.CorZ) :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ n : ℕ, InRange n L → NonExc n → ConjCBound n L :=
  conjC_every_large_n_B2 κ C₄ h1 hW (thmBsup_of hV hRB hC) h4 h5 hZ

#print axioms select
#print axioms thmBsup_of
#print axioms corB2_of_inputs
#print axioms conjC_every_large_n_inputs

end DigitSums.D8RowB2b
