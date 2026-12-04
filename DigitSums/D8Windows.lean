import Mathlib
import DigitSums.D8Coverage
import DigitSums.D8Assembly
import DigitSums.D8CorZ

/-!
# D8 Section 5 (`sec:windows`): Theorems W5, W14 and Corollary WS (work package D8-W)

Paper: `papers-staging/D8-central-without-note/central_without_the_note.tex`, Section 5,
Subsection `sec:wg15` (Theorem `thm:wg15-W5`, Theorem `thm:wg15-W14`, Corollary `cor:wg15-WS`).

* `W5Hyp A n L`, `W14Hyp A n L`: the hypotheses of Theorems W5 and W14, as printed (notation
  paragraph of `sec:wg15`: `ℓ = ⌈log₂ L⌉`, `ρ_A = 8(A+12)ℓ`, `M₀(A) = ⌈2^30 (A+12) ln L⌉ + 24`,
  `Δ = (A+8)ℓ`, `σ_max(ρ) = ⌊2L/3⌋ - 9ρ - (2A+10)ℓ - 12`; `T_W(n)` = the WG15 count `Tp`).
* `corWS` (**Corollary WS, Lean-checked, no hypotheses**): for every `A` there is `L₀` such that
  for `L ≥ L₀`, if `[L/2, 0.74L)` contains at least `2^39 (A+13)(ln L)^2` transitions of `n`, then
  the hypothesis of W5 or of W14 holds. The proof is our own covering argument (multi-scale
  windows for W5, a dyadic zoom for W14), not the paper's Lemma `lem:wg15-S2`; it gives the
  printed statement.
* `ThmW5`, `ThmW14`: the statements of Theorems W5 and W14 (conclusion `|S(n; 1/2+δ)| ≤ n L^{-A}`
  for `|δ| ≤ 0.04`). Their proofs (Proposition W, Lemma `lem:wg15-I`, the Vaughan arrangement) are
  NOT formalized here; they enter as hypotheses.
* `ws_conclusion`, `wsNearHalf_of`: Corollary WS combined with `ThmW5 A` and `ThmW14 A` gives
  exactly `D8Assembly.WSNearHalf A`.
* `corWSBand_of_W`, `corWSBand_of_W_Vin`: Row 2 (`D8Coverage.CorWSBand`) from `ThmW5 1`,
  `ThmW14 1` and Corollary Z (or the Vinogradov–Davenport input); Theorem N is
  `D8TheoremNI.thmN`, Remark `rem:wg15-band` is `D8Assembly.corWSBand_of`.

`A` is taken to be a natural number (the paper says `A ≥ 1`; the downstream use is `A = 1`).
-/

set_option autoImplicit false

namespace DigitSums.D8Windows

open Finset DigitSums.D8Coverage

/-! ## Notation of `sec:wg15` -/

/-- `ℓ = ⌈log₂ L⌉`. -/
def ell (L : ℕ) : ℕ := Nat.clog 2 L

/-- `ρ_A = 8(A+12)ℓ`. -/
def rhoA (A L : ℕ) : ℕ := 8 * (A + 12) * ell L

/-- `M₀(A) = ⌈2^30 (A+12) ln L⌉ + 24`. -/
noncomputable def M0 (A L : ℕ) : ℕ := ⌈(2 : ℝ) ^ 30 * ((A : ℝ) + 12) * Real.log L⌉₊ + 24

/-- `Δ = (A+8)ℓ`. -/
def Delta (A L : ℕ) : ℕ := (A + 8) * ell L

/-- `σ_max(ρ) = ⌊2L/3⌋ - 9ρ - (2A+10)ℓ - 12` (an integer; `2 * L / 3` is `⌊2L/3⌋`). -/
def sigmaMax (A L ρ : ℕ) : ℤ := ((2 * L / 3 : ℕ) : ℤ) - 9 * ρ - (2 * A + 10) * ell L - 12

/-- `T_W(n)` for `W = [σ, σ+ρ)`: the transitions `p ∈ W`, `p ≤ L-2`, `n_p ≠ n_{p+1}`. -/
noncomputable def TW (n L σ ρ : ℕ) : ℕ := Tp n L (σ : ℝ) ((σ + ρ : ℕ) : ℝ)

/-- **Hypothesis of Theorem W5 (`thm:wg15-W5`)**: some `W = [σ, σ+ρ)` with `ρ_A ≤ ρ ≤ L/1000`
and `⌈L/2⌉ + 1 ≤ σ ≤ σ_max(ρ)` has `T_W(n) ≥ M₀(A)`. -/
def W5Hyp (A n L : ℕ) : Prop :=
  ∃ σ ρ : ℕ, rhoA A L ≤ ρ ∧ (ρ : ℝ) ≤ (L : ℝ) / 1000 ∧ cL2 L + 1 ≤ σ ∧
    (σ : ℤ) ≤ sigmaMax A L ρ ∧ M0 A L ≤ TW n L σ ρ

/-- **Hypothesis of Theorem W14 (`thm:wg15-W14`)**: `W_i = [σ_i, σ_i+ρ)` with
`ρ_A ≤ ρ ≤ L/1000`, `T_{W_i}(n) ≥ M₀(A)`, `λ_I = L - 5 - σ₁ - 4ρ`, `σ₁ ≥ λ_I + 1` and
`max(σ₁+4ρ+8, 2L-2σ₁-8ρ+(A+6)ℓ-9) ≤ σ₂ ≤ 0.75L - 0.75Δ - 5.5ρ - 6 - ℓ/2`. -/
def W14Hyp (A n L : ℕ) : Prop :=
  ∃ σ₁ σ₂ ρ : ℕ, rhoA A L ≤ ρ ∧ (ρ : ℝ) ≤ (L : ℝ) / 1000 ∧
    M0 A L ≤ TW n L σ₁ ρ ∧ M0 A L ≤ TW n L σ₂ ρ ∧
    ((L : ℤ) - 5 - σ₁ - 4 * ρ) + 1 ≤ σ₁ ∧
    (σ₁ : ℤ) + 4 * ρ + 8 ≤ σ₂ ∧
    2 * (L : ℤ) - 2 * σ₁ - 8 * ρ + ((A : ℤ) + 6) * ell L - 9 ≤ σ₂ ∧
    (σ₂ : ℝ) ≤ 0.75 * (L : ℝ) - 0.75 * (Delta A L : ℝ) - 5.5 * ρ - 6 - (ell L : ℝ) / 2

/-- The conclusion of Theorems W5 and W14: `|S(n; 1/2+δ)| ≤ n L^{-A}` for all `|δ| ≤ 0.04`
(`S(n; α) = Σ_{u ≤ n-1} Λ(u) e(α D(u))` is `D8Coverage.Sn`). -/
def WConcl (A n L : ℕ) : Prop :=
  ∀ δ : ℝ, |δ| ≤ 0.04 → ‖D8Coverage.Sn n (1 / 2 + δ)‖ ≤ n / (L : ℝ) ^ A

/-- **Theorem W5 (`thm:wg15-W5`)**, first sentence, as a statement: for `L ≥ L₀(A)` and
`n ∈ [2^{L-1}, 2^L)`, the hypothesis of W5 gives `|S(n; 1/2+δ)| ≤ n L^{-A}` for `|δ| ≤ 0.04`.
Not proved here (rests on Proposition W, Lemma `lem:wg15-I`, Vaughan's identity, Lemma `lem:wgD`). -/
def ThmW5 (A : ℕ) : Prop :=
  ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ n : ℕ, InRange n L → W5Hyp A n L → WConcl A n L

/-- **Theorem W14 (`thm:wg15-W14`)** as a statement (same conclusion, hypothesis `W14Hyp`).
Not proved here. -/
def ThmW14 (A : ℕ) : Prop :=
  ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ n : ℕ, InRange n L → W14Hyp A n L → WConcl A n L

/-! ## Transition sets -/

/-- The set counted by `Tp n L a b`. -/
noncomputable def TS (n L : ℕ) (a b : ℝ) : Finset ℕ :=
  (range L).filter (fun p : ℕ => a ≤ (p : ℝ) ∧ (p : ℝ) < b ∧ p + 2 ≤ L ∧ bit n p ≠ bit n (p + 1))

theorem Tp_eq_card (n L : ℕ) (a b : ℝ) : Tp n L a b = (TS n L a b).card := rfl

/-- A set of transitions inside a window is counted by `T_W`. -/
theorem card_le_TW {n L : ℕ} {a b : ℝ} {S : Finset ℕ} (hS : S ⊆ TS n L a b) {σ ρ : ℕ}
    (hw : ∀ p ∈ S, σ ≤ p ∧ p < σ + ρ) : S.card ≤ TW n L σ ρ := by
  unfold TW
  rw [Tp_eq_card]
  apply card_le_card
  intro p hp
  have h1 := hS hp
  have h2 := hw p hp
  simp only [TS, mem_filter, mem_range] at h1 ⊢
  refine ⟨h1.1, by exact_mod_cast h2.1, by exact_mod_cast h2.2, h1.2.2.2⟩

/-- Fibre bound: if a window is light, the transitions of `S` that it contains number `< M`. -/
theorem card_fiber_le {n L : ℕ} {a b : ℝ} {S : Finset ℕ} (hS : S ⊆ TS n L a b) {M : ℕ}
    (σ ρ : ℕ) (hlight : S.Nonempty → TW n L σ ρ < M)
    (hw : ∀ p ∈ S, σ ≤ p ∧ p < σ + ρ) : S.card ≤ M - 1 := by
  rcases S.eq_empty_or_nonempty with h | h
  · simp [h]
  · have := card_le_TW hS hw
    have := hlight h
    omega

/-- Elementary: either all of `P 0..K` hold, or `P K` fails, or there is a last failure `j < K`. -/
theorem levels_cases (P : ℕ → Prop) (K : ℕ) :
    (∀ k ≤ K, P k) ∨ ¬ P K ∨ ∃ j < K, ¬ P j ∧ P (j + 1) := by
  induction K with
  | zero =>
    by_cases h : P 0
    · exact Or.inl (fun k hk => by rwa [Nat.le_zero.1 hk])
    · exact Or.inr (Or.inl h)
  | succ K ih =>
    by_cases h : P (K + 1)
    · rcases ih with h1 | h1 | ⟨j, hj, h2⟩
      · left; intro k hk
        rcases Nat.lt_or_ge k (K + 1) with h3 | h3
        · exact h1 k (by omega)
        · rwa [show k = K + 1 by omega]
      · exact Or.inr (Or.inr ⟨K, by omega, h1, h⟩)
      · exact Or.inr (Or.inr ⟨j, by omega, h2⟩)
    · exact Or.inr (Or.inl h)

/-! ## The covering argument, for fixed `A, L, n` -/

section Cover

variable (A L n : ℕ)

/-- `c = (2A+10)ℓ + 12`. -/
def cc : ℕ := (2 * A + 10) * ell L + 12
/-- `E = ⌊2L/3⌋`. -/
def EE : ℕ := 2 * L / 3
/-- `a₀ = ⌈L/2⌉ + 1`. -/
noncomputable def a0 : ℕ := cL2 L + 1
/-- The number of scales: `K = ⌊log₂ ⌊L/(1000 ρ_A)⌋⌋`. -/
def KK : ℕ := Nat.log 2 (L / (1000 * rhoA A L))
/-- The widths `ρ_k = ρ_A 2^k`. -/
def rk (k : ℕ) : ℕ := rhoA A L * 2 ^ k
/-- The start of the W14 zone, `s* = E + 1 - 9ρ_A - c`. -/
def ss : ℕ := EE L + 1 - 9 * rhoA A L - cc A L

/-- All transitions in `[L/2, 0.74L)`. -/
noncomputable def Ptot : Finset ℕ := TS n L ((L : ℝ) / 2) (0.74 * L)

/-- The W5 zone: `a₀ ≤ p` and `p + 9ρ_A + c ≤ E`. -/
noncomputable def Pb : Finset ℕ :=
  (Ptot L n).filter (fun p => a0 L ≤ p ∧ p + 9 * rhoA A L + cc A L ≤ EE L)

/-- The W14 zone: `E < p + 9ρ_A + c`. -/
noncomputable def Pc : Finset ℕ :=
  (Ptot L n).filter (fun p => EE L < p + 9 * rhoA A L + cc A L)

/-- Level of a W5-zone position: `min(K, ⌊log₂((E - c - p)/(9ρ_A))⌋)`. -/
def lev (p : ℕ) : ℕ := min (KK A L) (Nat.log 2 ((EE L - cc A L - p) / (9 * rhoA A L)))

/-- Window index of `p` at scale `k` in the W5 zone (windows aligned at `a₀`). -/
noncomputable def qb (k p : ℕ) : ℕ := (p - a0 L) / rk A L k

/-- Window index of `p` at scale `k` in the W14 zone (windows aligned at `s*`). -/
def qc (k p : ℕ) : ℕ := (p - ss A L) / rk A L k

/-- The window of scale `k` containing `p` in the W14 zone is heavy. -/
noncomputable def heavy (k p : ℕ) : Prop :=
  M0 A L ≤ TW n L (ss A L + qc A L k p * rk A L k) (rk A L k)

variable {A L n}

theorem Pb_sub : Pb A L n ⊆ TS n L ((L : ℝ) / 2) (0.74 * L) := filter_subset _ _
theorem Pc_sub : Pc A L n ⊆ TS n L ((L : ℝ) / 2) (0.74 * L) := filter_subset _ _

theorem rk_pos (hr : 0 < rhoA A L) (k : ℕ) : 0 < rk A L k := by
  unfold rk; positivity

theorem rk_le_top (hr : 0 < rhoA A L) (hbig : 1000 * rhoA A L ≤ L) {k : ℕ} (hk : k ≤ KK A L) :
    ((rk A L k : ℕ) : ℝ) ≤ (L : ℝ) / 1000 := by
  have h1 : rk A L k ≤ rk A L (KK A L) := by
    unfold rk; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hk)
  have h2 : rk A L (KK A L) * 1000 ≤ L := by
    unfold rk KK
    set m := L / (1000 * rhoA A L)
    have hm : 1 ≤ m := by
      rw [Nat.le_div_iff_mul_le (by positivity)]; omega
    have h3 : 2 ^ Nat.log 2 m ≤ m := Nat.pow_log_le_self 2 (by omega)
    have h4 : (1000 * rhoA A L) * m ≤ L := Nat.mul_div_le L _
    calc rhoA A L * 2 ^ Nat.log 2 m * 1000 ≤ rhoA A L * m * 1000 := by
          gcongr
      _ = (1000 * rhoA A L) * m := by ring
      _ ≤ L := h4
  have h5 : rk A L k * 1000 ≤ L := le_trans (Nat.mul_le_mul_right _ h1) h2
  have : ((rk A L k : ℕ) : ℝ) * 1000 ≤ (L : ℝ) := by exact_mod_cast h5
  linarith

theorem L_lt_top (hr : 0 < rhoA A L) : L < 2000 * rk A L (KK A L) := by
  unfold rk KK
  set m := L / (1000 * rhoA A L)
  have h1 : m < 2 ^ (Nat.log 2 m).succ := Nat.lt_pow_succ_log_self (by norm_num) m
  have h2 : L < (m + 1) * (1000 * rhoA A L) := by
    have := Nat.lt_div_mul_add (a := L) (b := 1000 * rhoA A L) (by positivity)
    simp only [m] at *
    nlinarith
  have h3 : m + 1 ≤ 2 ^ (Nat.log 2 m) * 2 := by
    rw [Nat.succ_eq_add_one, pow_succ] at h1; omega
  calc L < (m + 1) * (1000 * rhoA A L) := h2
    _ ≤ (2 ^ (Nat.log 2 m) * 2) * (1000 * rhoA A L) := Nat.mul_le_mul_right _ h3
    _ = 2000 * (rhoA A L * 2 ^ Nat.log 2 m) := by ring

/-! ### Part (b): the W5 zone -/

theorem Pb_window (hr : 0 < rhoA A L) {p : ℕ} (hp : a0 L ≤ p) (k : ℕ) :
    a0 L + qb A L k p * rk A L k ≤ p ∧ p < a0 L + qb A L k p * rk A L k + rk A L k := by
  unfold qb
  have h1 := Nat.div_mul_le_self (p - a0 L) (rk A L k)
  have h2 := Nat.lt_div_mul_add (a := p - a0 L) (rk_pos hr k)
  omega

theorem lev_le (p : ℕ) : lev A L p ≤ KK A L := min_le_left _ _

theorem nine_rk_le (hr : 0 < rhoA A L) {p : ℕ} (hp : p + 9 * rhoA A L + cc A L ≤ EE L) :
    9 * rk A L (lev A L p) + cc A L + p ≤ EE L := by
  set y := (EE L - cc A L - p) / (9 * rhoA A L)
  have hy : 1 ≤ y := by
    rw [Nat.le_div_iff_mul_le (by omega)]; omega
  have h1 : 2 ^ lev A L p ≤ y := by
    calc 2 ^ lev A L p ≤ 2 ^ Nat.log 2 y := Nat.pow_le_pow_right (by norm_num) (min_le_right _ _)
      _ ≤ y := Nat.pow_log_le_self 2 (by omega)
  have h2 : (9 * rhoA A L) * y ≤ EE L - cc A L - p := Nat.mul_div_le _ _
  have h3 : 9 * rk A L (lev A L p) ≤ (9 * rhoA A L) * y := by
    unfold rk
    calc 9 * (rhoA A L * 2 ^ lev A L p) = (9 * rhoA A L) * 2 ^ lev A L p := by ring
      _ ≤ (9 * rhoA A L) * y := Nat.mul_le_mul_left _ h1
  omega

/-- A W5-zone window is admissible for Theorem W5. -/
theorem Pb_valid (hr : 0 < rhoA A L) (hbig : 1000 * rhoA A L ≤ L) {p : ℕ} (hp1 : a0 L ≤ p)
    (hp2 : p + 9 * rhoA A L + cc A L ≤ EE L) (hheavy : M0 A L ≤
      TW n L (a0 L + qb A L (lev A L p) p * rk A L (lev A L p)) (rk A L (lev A L p))) :
    W5Hyp A n L := by
  have h9 := nine_rk_le hr hp2
  have hkK := lev_le (A := A) (L := L) p
  generalize lev A L p = k at h9 hheavy hkK
  have hw := Pb_window hr hp1 k
  refine ⟨a0 L + qb A L k p * rk A L k, rk A L k, ?_, rk_le_top hr hbig hkK, ?_, ?_, hheavy⟩
  · unfold rk; exact Nat.le_mul_of_pos_right _ (by positivity)
  · unfold a0; omega
  · unfold sigmaMax
    have h : a0 L + qb A L k p * rk A L k + 9 * rk A L k + cc A L ≤ EE L := by omega
    have hc : ((cc A L : ℕ) : ℤ) = (2 * (A : ℤ) + 10) * ell L + 12 := by unfold cc; push_cast; ring
    have hE : ((EE L : ℕ) : ℤ) = ((2 * L / 3 : ℕ) : ℤ) := rfl
    zify at h
    rw [← hE]
    push_cast
    linarith

/-- Under `¬ W5Hyp`: each fibre of the W5 zone has fewer than `M₀` elements. -/
theorem Pb_fiber (hr : 0 < rhoA A L) (hbig : 1000 * rhoA A L ≤ L) (hW5 : ¬ W5Hyp A n L) (k q : ℕ) :
    ((Pb A L n).filter (fun p => lev A L p = k ∧ qb A L k p = q)).card ≤ M0 A L - 1 := by
  apply card_fiber_le (subset_trans (filter_subset _ _) Pb_sub) (a0 L + q * rk A L k) (rk A L k)
  · rintro ⟨p, hp⟩
    simp only [Pb, mem_filter] at hp
    obtain ⟨⟨-, hp1, hp2⟩, hk, hq⟩ := hp
    by_contra hcon
    apply hW5
    apply Pb_valid hr hbig hp1 hp2
    rw [hk, hq]; omega
  · intro p hp
    simp only [Pb, mem_filter] at hp
    obtain ⟨⟨-, hp1, -⟩, -, hq⟩ := hp
    have := Pb_window hr hp1 k
    rw [hq] at this
    omega

/-- The base index of level `k < K`. -/
noncomputable def baseb (k : ℕ) : ℕ := (EE L - cc A L - 18 * rk A L k - a0 L) / rk A L k

theorem Pb_cover (hr : 0 < rhoA A L) :
    Pb A L n ⊆ ((range (KK A L)).biUnion (fun k => (Ico (baseb (A := A) (L := L) k)
        (baseb (A := A) (L := L) k + 10)).biUnion
        (fun q => (Pb A L n).filter (fun p => lev A L p = k ∧ qb A L k p = q)))) ∪
      (range 2000).biUnion (fun q => (Pb A L n).filter
        (fun p => lev A L p = KK A L ∧ qb A L (KK A L) p = q)) := by
  intro p hp
  have hp' := hp
  simp only [Pb, Ptot, TS, mem_filter, mem_range] at hp'
  obtain ⟨⟨hpL, -⟩, hp1, hp2⟩ := hp'
  rcases Nat.lt_or_ge (lev A L p) (KK A L) with hk | hk
  · apply mem_union_left
    simp only [mem_biUnion, mem_range, mem_Ico, mem_filter]
    refine ⟨lev A L p, hk, qb A L (lev A L p) p, ?_, hp, rfl, rfl⟩
    set k := lev A L p
    have hlog : Nat.log 2 ((EE L - cc A L - p) / (9 * rhoA A L)) = k := by
      have : k = min (KK A L) (Nat.log 2 ((EE L - cc A L - p) / (9 * rhoA A L))) := rfl
      omega
    have hlt := Nat.lt_pow_succ_log_self (b := 2) (by norm_num)
      ((EE L - cc A L - p) / (9 * rhoA A L))
    rw [hlog, Nat.div_lt_iff_lt_mul (by omega)] at hlt
    have hX : 2 ^ k.succ * (9 * rhoA A L) = 18 * rk A L k := by
      unfold rk; rw [pow_succ]; ring
    rw [hX] at hlt
    have h9 : 9 * rk A L k + cc A L + p ≤ EE L := nine_rk_le hr hp2
    have hX0 := rk_pos hr k
    have hlo : EE L - cc A L - 18 * rk A L k - a0 L ≤ p - a0 L := by omega
    have hhi : p - a0 L ≤ (EE L - cc A L - 18 * rk A L k - a0 L) + 9 * rk A L k := by omega
    unfold baseb qb
    constructor
    · exact Nat.div_le_div_right hlo
    · have := Nat.div_le_div_right (c := rk A L k) hhi
      rw [Nat.add_mul_div_right _ _ hX0] at this
      omega
  · apply mem_union_right
    have hkK : lev A L p = KK A L := le_antisymm (lev_le p) hk
    simp only [mem_biUnion, mem_range, mem_filter]
    refine ⟨qb A L (KK A L) p, ?_, hp, hkK, rfl⟩
    unfold qb
    rw [Nat.div_lt_iff_lt_mul (rk_pos hr _)]
    have := L_lt_top hr (A := A)
    omega

theorem Pb_card (hr : 0 < rhoA A L) (hbig : 1000 * rhoA A L ≤ L) (hW5 : ¬ W5Hyp A n L) :
    (Pb A L n).card ≤ (10 * KK A L + 2000) * (M0 A L - 1) := by
  calc (Pb A L n).card ≤ _ := card_le_card (Pb_cover hr)
    _ ≤ _ := card_union_le _ _
    _ ≤ KK A L * (10 * (M0 A L - 1)) + 2000 * (M0 A L - 1) := by
        gcongr
        · calc _ ≤ (range (KK A L)).card * (10 * (M0 A L - 1)) := by
                apply card_biUnion_le_card_mul
                intro k _
                calc _ ≤ (Ico (baseb (A := A) (L := L) k) (baseb (A := A) (L := L) k + 10)).card
                      * (M0 A L - 1) := by
                      apply card_biUnion_le_card_mul
                      intro q _
                      exact Pb_fiber hr hbig hW5 k q
                  _ = 10 * (M0 A L - 1) := by simp
            _ = _ := by simp
        · calc _ ≤ (range 2000).card * (M0 A L - 1) := by
                apply card_biUnion_le_card_mul
                intro q _
                exact Pb_fiber hr hbig hW5 _ q
            _ = _ := by simp
    _ = _ := by ring

/-! ### Part (c): the W14 zone, a dyadic zoom -/

open Classical in
/-- No two heavy windows of a common scale `k ≤ K` in the W14 zone are `21` windows apart. -/
def NoSep : Prop :=
  ∀ p₁ ∈ Pc A L n, ∀ p₂ ∈ Pc A L n, ∀ k ≤ KK A L, heavy A L n k p₁ → heavy A L n k p₂ →
    qc A L k p₂ < qc A L k p₁ + 21

theorem qc_succ (k p : ℕ) : qc A L (k + 1) p = qc A L k p / 2 := by
  unfold qc rk; rw [Nat.div_div_eq_div_mul, pow_succ, mul_assoc]

theorem ss_le_of_Pc {p : ℕ} (hp : p ∈ Pc A L n) : ss A L ≤ p := by
  simp only [Pc, mem_filter] at hp
  unfold ss; omega

theorem Pc_window (hr : 0 < rhoA A L) {p : ℕ} (hp : ss A L ≤ p) (k : ℕ) :
    ss A L + qc A L k p * rk A L k ≤ p ∧ p < ss A L + qc A L k p * rk A L k + rk A L k := by
  unfold qc
  have h1 := Nat.div_mul_le_self (p - ss A L) (rk A L k)
  have h2 := Nat.lt_div_mul_add (a := p - ss A L) (rk_pos hr k)
  omega

theorem qc_mono {k p₁ p₂ : ℕ} (h : p₁ ≤ p₂) : qc A L k p₁ ≤ qc A L k p₂ := by
  unfold qc; exact Nat.div_le_div_right (by omega)

open Classical in
theorem Pc_fiber (hr : 0 < rhoA A L) (k q : ℕ) :
    ((Pc A L n).filter (fun p => ¬ heavy A L n k p ∧ qc A L k p = q)).card ≤ M0 A L - 1 := by
  apply card_fiber_le (subset_trans (filter_subset _ _) Pc_sub) (ss A L + q * rk A L k) (rk A L k)
  · rintro ⟨p, hp⟩
    simp only [mem_filter] at hp
    obtain ⟨-, hh, hq⟩ := hp
    unfold heavy at hh
    rw [hq] at hh
    omega
  · intro p hp
    simp only [mem_filter] at hp
    obtain ⟨hp0, -, hq⟩ := hp
    have := Pc_window hr (ss_le_of_Pc hp0) k
    rw [hq] at this
    omega

open Classical in
theorem Pc_top (hr : 0 < rhoA A L) :
    ((Pc A L n).filter (fun p => ¬ heavy A L n (KK A L) p)).card ≤ 2000 * (M0 A L - 1) := by
  have hsub : (Pc A L n).filter (fun p => ¬ heavy A L n (KK A L) p) ⊆ (range 2000).biUnion
      (fun q => (Pc A L n).filter (fun p => ¬ heavy A L n (KK A L) p ∧ qc A L (KK A L) p = q)) := by
    intro p hp
    simp only [mem_filter] at hp
    simp only [mem_biUnion, mem_range, mem_filter]
    refine ⟨qc A L (KK A L) p, ?_, hp.1, hp.2, rfl⟩
    have hpL : p < L := by
      have := hp.1; simp only [Pc, Ptot, TS, mem_filter, mem_range] at this; exact this.1.1
    unfold qc
    rw [Nat.div_lt_iff_lt_mul (rk_pos hr _)]
    have := L_lt_top hr (A := A)
    omega
  calc _ ≤ _ := card_le_card hsub
    _ ≤ (range 2000).card * (M0 A L - 1) := card_biUnion_le_card_mul _ _ _
        (fun q _ => Pc_fiber hr _ q)
    _ = _ := by simp

open Classical in
theorem Pc_mid (hr : 0 < rhoA A L) (hsep : NoSep (A := A) (L := L) (n := n)) {j : ℕ}
    (hj : j < KK A L) :
    ((Pc A L n).filter (fun p => ¬ heavy A L n j p ∧ heavy A L n (j + 1) p)).card ≤
      42 * (M0 A L - 1) := by
  by_cases hne : ((Pc A L n).filter (fun p => heavy A L n (j + 1) p)).Nonempty
  · set a := ((Pc A L n).filter (fun p => heavy A L n (j + 1) p)).min' hne
    have ha : a ∈ (Pc A L n).filter (fun p => heavy A L n (j + 1) p) := min'_mem _ _
    set Q := qc A L (j + 1) a
    have hsub : (Pc A L n).filter (fun p => ¬ heavy A L n j p ∧ heavy A L n (j + 1) p) ⊆
        (Ico (2 * Q) (2 * Q + 42)).biUnion
        (fun q => (Pc A L n).filter (fun p => ¬ heavy A L n j p ∧ qc A L j p = q)) := by
      intro p hp
      simp only [mem_filter] at hp ha
      simp only [mem_biUnion, mem_Ico, mem_filter]
      refine ⟨qc A L j p, ?_, hp.1, hp.2.1, rfl⟩
      have hap : a ≤ p := min'_le _ _ (by simp only [mem_filter]; exact ⟨hp.1, hp.2.2⟩)
      have h1 : Q ≤ qc A L (j + 1) p := qc_mono hap
      have h2 : qc A L (j + 1) p < Q + 21 := hsep a ha.1 p hp.1 (j + 1) hj ha.2 hp.2.2
      rw [qc_succ] at h1 h2
      have : Q = qc A L (j + 1) a := rfl
      omega
    calc _ ≤ _ := card_le_card hsub
      _ ≤ (Ico (2 * Q) (2 * Q + 42)).card * (M0 A L - 1) := card_biUnion_le_card_mul _ _ _
          (fun q _ => Pc_fiber hr _ q)
      _ = _ := by simp
  · rw [not_nonempty_iff_eq_empty] at hne
    have : (Pc A L n).filter (fun p => ¬ heavy A L n j p ∧ heavy A L n (j + 1) p) = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro p hp
      simp only [mem_filter] at hp
      have : p ∈ (Pc A L n).filter (fun p => heavy A L n (j + 1) p) := by
        simp only [mem_filter]; exact ⟨hp.1, hp.2.2⟩
      rw [hne] at this; simp at this
    rw [this]; simp

open Classical in
theorem Pc_bottom (hr : 0 < rhoA A L) (hsep : NoSep (A := A) (L := L) (n := n)) :
    ((Pc A L n).filter (fun p => ∀ k ≤ KK A L, heavy A L n k p)).card ≤ 21 * rhoA A L := by
  by_cases hne : ((Pc A L n).filter (fun p => heavy A L n 0 p)).Nonempty
  · set a := ((Pc A L n).filter (fun p => heavy A L n 0 p)).min' hne
    have ha : a ∈ (Pc A L n).filter (fun p => heavy A L n 0 p) := min'_mem _ _
    set Q := qc A L 0 a
    have hr0 : rk A L 0 = rhoA A L := by simp [rk]
    have hsub : (Pc A L n).filter (fun p => ∀ k ≤ KK A L, heavy A L n k p) ⊆
        Ico (ss A L + Q * rhoA A L) (ss A L + Q * rhoA A L + 21 * rhoA A L) := by
      intro p hp
      simp only [mem_filter] at hp ha
      simp only [mem_Ico]
      have hh0 := hp.2 0 (Nat.zero_le _)
      have hap : a ≤ p := min'_le _ _ (by simp only [mem_filter]; exact ⟨hp.1, hh0⟩)
      have h1 : Q ≤ qc A L 0 p := qc_mono hap
      have h2 : qc A L 0 p < Q + 21 := hsep a ha.1 p hp.1 0 (Nat.zero_le _) ha.2 hh0
      have hs := ss_le_of_Pc hp.1
      unfold qc at h1 h2
      rw [hr0] at h1 h2
      rw [Nat.le_div_iff_mul_le hr] at h1
      rw [Nat.div_lt_iff_lt_mul hr] at h2
      have : (Q + 21) * rhoA A L = Q * rhoA A L + 21 * rhoA A L := by ring
      omega
    calc _ ≤ _ := card_le_card hsub
      _ = _ := by simp
  · rw [not_nonempty_iff_eq_empty] at hne
    have : (Pc A L n).filter (fun p => ∀ k ≤ KK A L, heavy A L n k p) = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro p hp
      simp only [mem_filter] at hp
      have : p ∈ (Pc A L n).filter (fun p => heavy A L n 0 p) := by
        simp only [mem_filter]; exact ⟨hp.1, hp.2 0 (Nat.zero_le _)⟩
      rw [hne] at this; simp at this
    rw [this]; simp

open Classical in
theorem Pc_card (hr : 0 < rhoA A L) (hsep : NoSep (A := A) (L := L) (n := n)) :
    (Pc A L n).card ≤ (2000 + 42 * KK A L) * (M0 A L - 1) + 21 * rhoA A L := by
  have hcov : Pc A L n ⊆ ((Pc A L n).filter (fun p => ¬ heavy A L n (KK A L) p) ∪
      (range (KK A L)).biUnion
        (fun j => (Pc A L n).filter (fun p => ¬ heavy A L n j p ∧ heavy A L n (j + 1) p))) ∪
      (Pc A L n).filter (fun p => ∀ k ≤ KK A L, heavy A L n k p) := by
    intro p hp
    rcases levels_cases (fun k => heavy A L n k p) (KK A L) with h | h | ⟨j, hj, h1, h2⟩
    · apply mem_union_right; simp only [mem_filter]; exact ⟨hp, h⟩
    · apply mem_union_left; apply mem_union_left; simp only [mem_filter]; exact ⟨hp, h⟩
    · apply mem_union_left; apply mem_union_right
      simp only [mem_biUnion, mem_range, mem_filter]
      exact ⟨j, hj, hp, h1, h2⟩
  calc (Pc A L n).card ≤ _ := card_le_card hcov
    _ ≤ _ := card_union_le _ _
    _ ≤ _ := Nat.add_le_add_right (card_union_le _ _) _
    _ ≤ 2000 * (M0 A L - 1) + KK A L * (42 * (M0 A L - 1)) + 21 * rhoA A L := by
        gcongr
        · exact Pc_top hr
        · calc _ ≤ (range (KK A L)).card * (42 * (M0 A L - 1)) :=
                card_biUnion_le_card_mul _ _ _ (fun j hj => Pc_mid hr hsep (mem_range.1 hj))
            _ = _ := by simp
        · exact Pc_bottom hr hsep
    _ = _ := by ring

/-! ### Two separated heavy windows give the hypothesis of W14 -/

/-- The "large `L`" condition used by the covering argument. -/
def Big (A L : ℕ) : Prop := 1 ≤ ell L ∧ 100000 * (A + 12) * (ell L + 1) ≤ L

theorem Big.rpos (h : Big A L) : 0 < rhoA A L := by
  unfold rhoA; have := h.1; positivity

theorem Big.lin (h : Big A L) :
    100000 * (A * ell L) + 100000 * A + 1200000 * ell L + 1200000 ≤ L := by
  have := h.2; nlinarith

theorem Big.r1000 (h : Big A L) : 1000 * rhoA A L ≤ L := by
  have := h.lin; have := h.1; unfold rhoA; nlinarith

theorem Big.Ebig (h : Big A L) : 9 * rhoA A L + cc A L + L / 4 ≤ EE L := by
  have := h.lin; have := h.1
  have hr : rhoA A L = 8 * (A * ell L) + 96 * ell L := by unfold rhoA; ring
  have hc : cc A L = 2 * (A * ell L) + 10 * ell L + 12 := by unfold cc; ring
  unfold EE; omega

theorem W14_of_sep (hB : Big A L) {p₁ p₂ : ℕ} (h₁ : p₁ ∈ Pc A L n) (h₂ : p₂ ∈ Pc A L n) {k : ℕ}
    (hk : k ≤ KK A L) (hh₁ : heavy A L n k p₁) (hh₂ : heavy A L n k p₂)
    (hq : qc A L k p₁ + 21 ≤ qc A L k p₂) : W14Hyp A n L := by
  have hr := hB.rpos
  have hw1 := Pc_window hr (ss_le_of_Pc h₁) k
  have hw2 := Pc_window hr (ss_le_of_Pc h₂) k
  have hmul : (qc A L k p₁ + 21) * rk A L k ≤ qc A L k p₂ * rk A L k := Nat.mul_le_mul_right _ hq
  have hmul' : qc A L k p₁ * rk A L k + 21 * rk A L k ≤ qc A L k p₂ * rk A L k := by
    have : (qc A L k p₁ + 21) * rk A L k = qc A L k p₁ * rk A L k + 21 * rk A L k := by ring
    omega
  have hρ : rhoA A L ≤ rk A L k := by unfold rk; exact Nat.le_mul_of_pos_right _ (by positivity)
  have hρL := rk_le_top hr hB.r1000 hk
  have hp2 : (p₂ : ℝ) < 0.74 * L := by
    simp only [Pc, Ptot, TS, mem_filter] at h₂; exact h₂.1.2.2.1
  unfold heavy at hh₁ hh₂
  have hlin := hB.lin
  have hℓ := hB.1
  have hEb := hB.Ebig
  have hru : rhoA A L = 8 * (A * ell L) + 96 * ell L := by unfold rhoA; ring
  have hc : cc A L = 2 * (A * ell L) + 10 * ell L + 12 := by unfold cc; ring
  have hD : Delta A L = A * ell L + 8 * ell L := by unfold Delta; ring
  have hss : ss A L = EE L + 1 - 9 * rhoA A L - cc A L := rfl
  have hE3 : 2 * L ≤ 3 * EE L + 2 := by unfold EE; omega
  generalize qc A L k p₁ * rk A L k = X₁ at hw1 hmul' hh₁
  generalize qc A L k p₂ * rk A L k = X₂ at hw2 hmul' hh₂
  generalize rk A L k = ρ at *
  refine ⟨ss A L + X₁, ss A L + X₂, ρ, hρ, hρL, hh₁, hh₂, ?_, ?_, ?_, ?_⟩
  · push_cast; omega
  · push_cast; omega
  · have : ((A : ℤ) + 6) * (ell L : ℤ) = ((A * ell L : ℕ) : ℤ) + 6 * (ell L : ℤ) := by
      push_cast; ring
    rw [this]; push_cast; omega
  · have h1 : ((ss A L + X₂ : ℕ) : ℝ) ≤ p₂ := by exact_mod_cast (by omega : ss A L + X₂ ≤ p₂)
    have h2 : ((100000 * (A * ell L) + 100000 * A + 1200000 * ell L + 1200000 : ℕ) : ℝ) ≤ L := by
      exact_mod_cast hlin
    have h3 : ((Delta A L : ℕ) : ℝ) = ((A * ell L : ℕ) : ℝ) + 8 * (ell L : ℝ) := by
      rw [hD]; push_cast; ring
    push_cast at h2
    rw [h3]
    have hA0 : (0 : ℝ) ≤ A := by positivity
    have hu0 : (0 : ℝ) ≤ ((A * ell L : ℕ) : ℝ) := by positivity
    have hl0 : (0 : ℝ) ≤ (ell L : ℝ) := by positivity
    push_cast at hu0 h1 ⊢
    linarith

/-! ### The count -/

theorem nosep_of (hB : Big A L) (h14 : ¬ W14Hyp A n L) : NoSep (A := A) (L := L) (n := n) := by
  intro p₁ h₁ p₂ h₂ k hk hh₁ hh₂
  by_contra hcon
  exact h14 (W14_of_sep hB h₁ h₂ hk hh₁ hh₂ (by omega))

theorem Ptot_card (hB : Big A L) (h5 : ¬ W5Hyp A n L) (h14 : ¬ W14Hyp A n L) :
    (Ptot L n).card ≤
      1 + (10 * KK A L + 2000) * (M0 A L - 1) + ((2000 + 42 * KK A L) * (M0 A L - 1) + 21 * rhoA A L) := by
  have hcov : Ptot L n ⊆ ({cL2 L} ∪ Pb A L n) ∪ Pc A L n := by
    intro p hp
    by_cases h1 : p < a0 L
    · apply mem_union_left; apply mem_union_left
      rw [mem_singleton]
      have h2 : (L : ℝ) / 2 ≤ p := by
        simp only [Ptot, TS, mem_filter] at hp; exact hp.2.1
      have h3 : cL2 L ≤ p := by unfold cL2; exact Nat.ceil_le.2 h2
      unfold a0 at h1; omega
    · by_cases h4 : p + 9 * rhoA A L + cc A L ≤ EE L
      · apply mem_union_left; apply mem_union_right
        simp only [Pb, mem_filter]; exact ⟨hp, by omega, h4⟩
      · apply mem_union_right
        simp only [Pc, mem_filter]; exact ⟨hp, by omega⟩
  calc (Ptot L n).card ≤ _ := card_le_card hcov
    _ ≤ _ := card_union_le _ _
    _ ≤ _ := Nat.add_le_add_right (card_union_le _ _) _
    _ ≤ _ := by
        gcongr
        · simp
        · exact Pb_card hB.rpos hB.r1000 h5
        · exact Pc_card hB.rpos (nosep_of hB h14)

end Cover

/-! ## Asymptotics: the count bound is below `2^39 (A+13) (ln L)^2` for large `L` -/

theorem ell_pos {L : ℕ} (hL : 2 ≤ L) : 1 ≤ ell L := Nat.clog_pos (by norm_num) (by omega)

theorem ell_le_log {L : ℕ} (hL : 2 ≤ L) : (ell L : ℝ) ≤ 2 * Real.log L + 1 := by
  have h1 : 2 ^ (ell L).pred < L := Nat.pow_pred_clog_lt_self 2 (by omega)
  have h2 : ((2 : ℝ) ^ (ell L).pred) < (L : ℝ) := by exact_mod_cast h1
  have h3 : Real.log ((2 : ℝ) ^ (ell L).pred) < Real.log L :=
    Real.log_lt_log (by positivity) h2
  rw [Real.log_pow] at h3
  have h4 : (ell L : ℝ) ≤ ((ell L).pred : ℝ) + 1 := by
    have : ell L ≤ (ell L).pred + 1 := by rcases ell L with _ | m <;> simp
    exact_mod_cast this
  have h5 := Real.log_two_gt_d9
  have h6 : (0 : ℝ) ≤ ((ell L).pred : ℝ) := by positivity
  nlinarith

theorem log_le_two_sqrt {L : ℕ} : Real.log L ≤ 2 * Real.sqrt L := by
  have := Real.log_le_rpow_div (x := (L : ℝ)) (ε := 1 / 2) (by positivity) (by norm_num)
  rw [← Real.sqrt_eq_rpow] at this
  linarith

theorem KK_le_ell (A L : ℕ) : KK A L ≤ ell L := by
  unfold KK ell
  calc Nat.log 2 (L / (1000 * rhoA A L)) ≤ Nat.log 2 L := Nat.log_mono_right (Nat.div_le_self _ _)
    _ ≤ Nat.clog 2 L := Nat.log_le_clog 2 L

theorem M0_le (A L : ℕ) (_hx : 0 ≤ Real.log L) :
    (M0 A L : ℝ) ≤ 2 ^ 30 * ((A : ℝ) + 12) * Real.log L + 25 := by
  unfold M0
  have := Nat.ceil_lt_add_one (a := (2 : ℝ) ^ 30 * ((A : ℝ) + 12) * Real.log L) (by positivity)
  push_cast; linarith

/-- For large `L`: `Big A L`, and the count bound is `< 2^39 (A+13)(ln L)^2`. -/
theorem eventually_big (A : ℕ) : ∃ L₀ : ℕ, ∀ L ≥ L₀, Big A L ∧
    ((1 + (10 * KK A L + 2000) * (M0 A L - 1) + ((2000 + 42 * KK A L) * (M0 A L - 1) +
      21 * rhoA A L) : ℕ) : ℝ) < 2 ^ 39 * ((A : ℝ) + 13) * Real.log L ^ 2 := by
  set C : ℝ := 100000 * ((A : ℝ) + 12)
  refine ⟨max (⌈(8 * C + 2) ^ 2⌉₊) (⌈Real.exp 20⌉₊ + 2), fun L hL => ?_⟩
  have hL1 : (8 * C + 2) ^ 2 ≤ (L : ℝ) := Nat.ceil_le.1 (le_trans (le_max_left _ _) hL)
  have hL2 : Real.exp 20 ≤ (L : ℝ) := by
    have := Nat.ceil_le.1 (le_trans (Nat.le_add_right _ 2) (le_trans (le_max_right _ _) hL))
    exact this
  have hL3 : 2 ≤ L := le_trans (Nat.le_add_left _ _) (le_trans (le_max_right _ _) hL)
  have hLpos : (0 : ℝ) < L := by positivity
  have hx : 20 ≤ Real.log L := by
    rw [Real.le_log_iff_exp_le hLpos]; exact hL2
  have hℓ := ell_le_log hL3
  have hℓ1 := ell_pos hL3
  have hC : 0 ≤ C := by positivity
  have hsq : 8 * C + 2 ≤ Real.sqrt L := by
    rw [show 8 * C + 2 = Real.sqrt ((8 * C + 2) ^ 2) by rw [Real.sqrt_sq (by positivity)]]
    exact Real.sqrt_le_sqrt hL1
  have hsqsq : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hLpos.le
  have hlog := log_le_two_sqrt (L := L)
  refine ⟨⟨hℓ1, ?_⟩, ?_⟩
  · have h1 : ((100000 * (A + 12) * (ell L + 1) : ℕ) : ℝ) ≤ L := by
      push_cast
      have hl0 : (0 : ℝ) ≤ ell L := by positivity
      have : (100000 * ((A : ℝ) + 12)) * ((ell L : ℝ) + 1) ≤ C * (4 * Real.sqrt L + 2) := by
        apply mul_le_mul_of_nonneg_left _ hC; linarith
      nlinarith
    exact_mod_cast h1
  · have hK := KK_le_ell A L
    have hnat : (1 + (10 * KK A L + 2000) * (M0 A L - 1) + ((2000 + 42 * KK A L) * (M0 A L - 1) +
        21 * rhoA A L) : ℕ) ≤ 1 + (52 * ell L + 4000) * M0 A L + 168 * ((A + 12) * ell L) := by
      have hM : M0 A L - 1 ≤ M0 A L := Nat.sub_le _ _
      have hr : 21 * rhoA A L = 168 * ((A + 12) * ell L) := by unfold rhoA; ring
      have e3 : (10 * ell L + 2000) * M0 A L + (2000 + 42 * ell L) * M0 A L =
          (52 * ell L + 4000) * M0 A L := by ring
      have e1 : (10 * KK A L + 2000) * (M0 A L - 1) ≤ (10 * ell L + 2000) * M0 A L :=
        Nat.mul_le_mul (by omega) hM
      have e2 : (2000 + 42 * KK A L) * (M0 A L - 1) ≤ (2000 + 42 * ell L) * M0 A L :=
        Nat.mul_le_mul (by omega) hM
      omega
    have hnatR : ((1 + (10 * KK A L + 2000) * (M0 A L - 1) + ((2000 + 42 * KK A L) * (M0 A L - 1) +
        21 * rhoA A L) : ℕ) : ℝ) ≤ 1 + (52 * (ell L : ℝ) + 4000) * (M0 A L : ℝ) +
          168 * (((A : ℝ) + 12) * ell L) := by
      have h := (Nat.cast_le (α := ℝ)).2 hnat
      refine le_trans h (le_of_eq ?_)
      push_cast; ring
    have hM := M0_le A L (by linarith)
    set x := Real.log L
    set B : ℝ := (A : ℝ) + 12
    have hB : 12 ≤ B := by simp only [B]; linarith [(Nat.cast_nonneg A : (0 : ℝ) ≤ A)]
    set l : ℝ := (ell L : ℝ)
    have hl0 : 1 ≤ l := by simp only [l]; exact_mod_cast hℓ1
    have hM0 : (0 : ℝ) ≤ (M0 A L : ℝ) := by positivity
    -- (52 l + 4000) M ≤ (104 x + 4052)(2^30 B x + 25)
    have s1 : (52 * l + 4000) * (M0 A L : ℝ) ≤ (104 * x + 4052) * (2 ^ 30 * B * x + 25) := by
      apply mul_le_mul (by linarith) hM hM0 (by linarith)
    have s2 : 168 * (B * l) ≤ 168 * (B * (2 * x + 1)) := by
      have : B * l ≤ B * (2 * x + 1) := mul_le_mul_of_nonneg_left hℓ (by linarith)
      linarith
    have hxB : 0 ≤ B * x := by nlinarith
    have s3 : (104 * x + 4052) * (2 ^ 30 * B * x + 25) + 1 + 168 * (B * (2 * x + 1)) <
        2 ^ 39 * (B + 1) * x ^ 2 := by
      have hx2 : 20 * x ≤ x ^ 2 := by nlinarith
      have hBx2 : 20 * (B * x) ≤ B * x ^ 2 := by nlinarith
      nlinarith
    calc _ ≤ _ := hnatR
      _ < 2 ^ 39 * (B + 1) * x ^ 2 := by linarith
      _ = 2 ^ 39 * ((A : ℝ) + 13) * Real.log L ^ 2 := by simp only [B, x]; ring

/-! ## Corollary WS -/

/-- **Corollary WS (`cor:wg15-WS`).** Paper: D8 §5, Corollary `cor:wg15-WS`: "If `[L/2, 0.74L)`
contains at least `2^39 (A+13)(ln L)^2` transitions of `n` and `L ≥ L₀(A)`, the hypothesis of
Theorem W5 or of Theorem W14 holds." Lean-checked with no hypotheses, for every natural `A`
(also `A = 0`) and every `n` (no range condition on `n` is needed). The transition count is the
WG15 count `Tp` of Section 5. The proof is a covering argument different from the paper's. -/
theorem corWS (A : ℕ) : ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ n : ℕ,
    2 ^ 39 * ((A : ℝ) + 13) * Real.log L ^ 2 ≤ (Tp n L ((L : ℝ) / 2) (0.74 * L) : ℝ) →
    W5Hyp A n L ∨ W14Hyp A n L := by
  obtain ⟨L₀, hL₀⟩ := eventually_big A
  refine ⟨L₀, fun L hL n hT => ?_⟩
  obtain ⟨hB, hlt⟩ := hL₀ L hL
  by_contra hcon
  rw [not_or] at hcon
  have hc := Ptot_card (n := n) hB hcon.1 hcon.2
  have hc' : (Tp n L ((L : ℝ) / 2) (0.74 * L) : ℝ) ≤
      ((1 + (10 * KK A L + 2000) * (M0 A L - 1) + ((2000 + 42 * KK A L) * (M0 A L - 1) +
        21 * rhoA A L) : ℕ) : ℝ) := by
    rw [Tp_eq_card]; exact_mod_cast hc
  linarith

/-! ## Theorems W5, W14 through Corollary WS -/

/-- **`WSNearHalf A`** (the statement named in `D8Assembly`; Theorems W5/W14 through Corollary
WS), derived from Corollary WS (proved above) and the statements of Theorems W5 and W14 (taken
as hypotheses `ThmW5 A`, `ThmW14 A`; not proved here). -/
theorem ws_conclusion (A : ℕ) (h5 : ThmW5 A) (h14 : ThmW14 A) : ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ n : ℕ,
    InRange n L →
    2 ^ 39 * ((A : ℝ) + 13) * Real.log L ^ 2 ≤ (Tp n L ((L : ℝ) / 2) (0.74 * L) : ℝ) →
    ∀ δ : ℝ, |δ| ≤ 0.04 → ‖D8Coverage.Sn n (1 / 2 + δ)‖ ≤ n / (L : ℝ) ^ A := by
  obtain ⟨L1, hL1⟩ := corWS A
  obtain ⟨L5, hL5⟩ := h5
  obtain ⟨L14, hL14⟩ := h14
  refine ⟨max L1 (max L5 L14), fun L hL n hn hT => ?_⟩
  rcases hL1 L (le_trans (le_max_left _ _) hL) n hT with h | h
  · exact hL5 L (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL) n hn h
  · exact hL14 L (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL) n hn h

/-- `D8Assembly.WSNearHalf A` from the statements of Theorems W5 and W14 (Corollary WS proved). -/
theorem wsNearHalf_of (A : ℕ) (h5 : ThmW5 A) (h14 : ThmW14 A) : D8Assembly.WSNearHalf A := by
  obtain ⟨L₀, h⟩ := ws_conclusion A h5 h14
  exact ⟨L₀, fun L hL n hn hT δ hδ => h L hL n hn hT δ hδ⟩

/-- Row 2 of Table `pvcc-tab:cases` (`D8Coverage.CorWSBand`) from Theorems W5 and W14 at `A = 1`
and Corollary Z (Theorem N is `D8TheoremNI.thmN`; Corollary WS is `corWS`; Remark
`rem:wg15-band` is `D8Assembly.corWSBand_of`). -/
theorem corWSBand_of_W (h5 : ThmW5 1) (h14 : ThmW14 1) (hZ : D8Interfaces.CorZ) : CorWSBand :=
  D8Assembly.corWSBand_of D8TheoremNI.thmN hZ (wsNearHalf_of 1 h5 h14)

/-- Row 2 (`D8Coverage.CorWSBand`) from Theorems W5 and W14 at `A = 1` and the published
Vinogradov–Davenport bound (`PublishedInputs.VinogradovDavenport`), through
`D8CorZ.corZ_of_Vinogradov` (Corollary Z). Theorem Z itself is not used. -/
theorem corWSBand_of_W_Vin (h5 : ThmW5 1) (h14 : ThmW14 1)
    (hV : PublishedInputs.VinogradovDavenport) : CorWSBand :=
  corWSBand_of_W h5 h14 (D8CorZ.corZ_of_Vinogradov hV)

end DigitSums.D8Windows

#print axioms DigitSums.D8Windows.corWSBand_of_W_Vin
#print axioms DigitSums.D8Windows.corWS
#print axioms DigitSums.D8Windows.ws_conclusion
#print axioms DigitSums.D8Windows.wsNearHalf_of
#print axioms DigitSums.D8Windows.corWSBand_of_W
