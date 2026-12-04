import Mathlib
import DigitSums.D8RowB2c

/-!
# D8 Row 3, continued (work package D8-B4, part 2): Remark `pviv-rem:compat` from Lemma
`pv-lem:wg115-WF`

Paper: `papers-staging/D8-central-without-note/central_without_the_note.tex` (md5 9f926721…),
Lemma `pv-lem:wg115-WF` and Remark `pviv-rem:compat`.

* `LemmaWF`: the statement of Lemma `pv-lem:wg115-WF` (the Wiener norm of `F` at `α = 1/2`), as
  printed, as a named `Prop` (its proof from Lemmas E, B, R is the continuation).
* `remCompat_of_WF : LemmaWF → RemCompat`: the arithmetic of Remark `pviv-rem:compat`.
* `thmBsup_of_VWF : InputV → LemmaWF → ThmBsup 1`.
-/

set_option autoImplicit false

namespace DigitSums.D8RowB2d

open Finset DigitSums.D8Coverage DigitSums.D8RowB2 DigitSums.D8RowB2b

/-- The right-hand side of Lemma `pv-lem:wg115-WF`:
`256 (3 + ν₁ ln 2) 2^{(d+e)/2} (3 + m ln 2) (m+2)^3 (2^{R-1} (m+2)^{2R})²`. -/
noncomputable def WFbound (ν1 d m e R : ℕ) : ℝ :=
  256 * (3 + ν1 * Real.log 2) * (2 : ℝ) ^ (((d + e : ℕ) : ℝ) / 2) * (3 + m * Real.log 2) *
    ((m : ℝ) + 2) ^ 3 * (2 ^ (R - 1) * ((m : ℝ) + 2) ^ (2 * R)) ^ 2

/-- **Lemma `pv-lem:wg115-WF` (the Wiener norm at `α = 1/2`)**, D8 Subsection `pv-sec-wg115`, as
printed: "Let `V(y) = (-1)^{Σ_{j=1}^{μ₂-1} c_j(y)}` on `ℤ/2^{μ₂}`, `c ∈ ℤ`,
`F(y) = V(y + 2^{ν₁}c) V(y)`. Cut `[ν₁, μ₂)` into `dip = [ν₁, ν₁+d)`, `mid` of length `m ≥ 4`, and
`over` of length `e ≥ 1`, and let `R = 1 + T(n; mid)`. Then
`‖F‖_A ≤ 256 (3 + ν₁ ln 2) 2^{(d+e)/2} (3 + m ln 2)(m+2)^3 (2^{R-1}(m+2)^{2R})²`."
With the standing conventions of Subsection 6.1: `L ≥ 1`, `n ∈ [2^{L-1}, 2^L)`, `1 ≤ ν₁ < μ₂ ≤ L`,
`T(n; W)` the count of positions `p ∈ W` with `n_p ≠ n_{p+1}` (`fT`). Its proof (Lemmas
`pv-lem:wg115-E`, `pv-lem:wg115-B`, `pv-lem:wg115-R`) is not formalized here. -/
def LemmaWF : Prop :=
  ∀ L n : ℕ, InRange n L → ∀ ν1 d m e : ℕ, 1 ≤ ν1 → 4 ≤ m → 1 ≤ e → ν1 + d + m + e ≤ L →
    ∀ c : ℤ, wien (ν1 + d + m + e) (Fw n ν1 (ν1 + d + m + e) c) ≤
      WFbound ν1 d m e (1 + fT n L (ν1 + d) (ν1 + d + m))

theorem fT_mono (n L a b a' b' : ℕ) (ha : a' ≤ a) (hb : b ≤ b') : fT n L a b ≤ fT n L a' b' := by
  unfold fT Tp
  apply card_le_card
  intro p hp
  simp only [mem_filter, mem_range] at hp ⊢
  obtain ⟨h0, h1, h2, h3, h4⟩ := hp
  refine ⟨h0, ?_, ?_, h3, h4⟩
  · have : (a' : ℝ) ≤ a := by exact_mod_cast ha
    linarith
  · have : (b : ℝ) ≤ b' := by exact_mod_cast hb
    linarith

theorem cL2_le_c2L3 (L : ℕ) : cL2 L ≤ c2L3 L := by
  unfold cL2 c2L3
  apply Nat.ceil_mono
  have : (0 : ℝ) ≤ L := by positivity
  linarith

theorem two_rpow_logb {x : ℝ} (hx : 0 < x) (k : ℕ) :
    (2 : ℝ) ^ ((k : ℝ) * Real.logb 2 x) = x ^ k := by
  rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hx,
    Real.rpow_natCast]

/-- **Remark `pviv-rem:compat`** from Lemma `pv-lem:wg115-WF`: the cut
`dip = [ν₁, max(ν₁+1, ⌈L/2⌉))`, `mid = [max(ν₁+1, ⌈L/2⌉), σ₂+ρ)`, `over = [σ₂+ρ, μ₂)`, and the
bound on `log₂ F_max`. -/
theorem remCompat_of_WF (hWF : LemmaWF) : RemCompat := by
  intro L n hn τ ρ σ2 σend hρ hσ2 hσe hE ν1 hν1 _ hν1hi c
  have hc := cL2_le_c2L3 L
  set D := max (ν1 + 1) (cL2 L) with hD
  have hD1 : ν1 + 1 ≤ D := le_max_left _ _
  have hD2 : cL2 L ≤ D := le_max_right _ _
  have hD3 : D ≤ σ2 := max_le (by omega) (by omega)
  have hsum : ν1 + (D - ν1) + (σ2 + ρ - D) + (ρ + 2) = σ2 + 2 * ρ + 2 := by omega
  have hW := hWF L n hn ν1 (D - ν1) (σ2 + ρ - D) (ρ + 2) hν1 (by omega) (by omega) (by omega) c
  rw [hsum] at hW
  refine hW.trans ?_
  set R' := 1 + fT n L (ν1 + (D - ν1)) (ν1 + (D - ν1) + (σ2 + ρ - D)) with hR'
  set R := 1 + fT n L (cL2 L) σend with hR
  have hRR : R' ≤ R := by
    have := fT_mono n L (ν1 + (D - ν1)) (ν1 + (D - ν1) + (σ2 + ρ - D)) (cL2 L) σend (by omega) (by omega)
    omega
  set m := σ2 + ρ - D with hm
  set d := D - ν1 with hd
  set X : ℤ := max 0 ((cL2 L : ℤ) - 2 * ρ - ν1) with hX
  have hX0 : 0 ≤ X := le_max_left _ _
  have hdX : (d : ℤ) ≤ 2 * ρ + 1 + X := by
    have : (cL2 L : ℤ) - 2 * ρ - ν1 ≤ X := le_max_right _ _
    rw [hd, hD]; omega
  have hmL : m ≤ L := by omega
  have hν1L : ν1 ≤ L := by omega
  have hLr : (0 : ℝ) ≤ L := by positivity
  have hl2 := Real.log_two_lt_d9
  have hl2' : 0 < Real.log 2 := Real.log_pos one_lt_two
  -- the factors
  have f1 : 3 + (ν1 : ℝ) * Real.log 2 ≤ L + 3 := by
    have : (ν1 : ℝ) ≤ L := by exact_mod_cast hν1L
    nlinarith
  have f3 : 3 + (m : ℝ) * Real.log 2 ≤ L + 3 := by
    have : (m : ℝ) ≤ L := by exact_mod_cast hmL
    nlinarith
  have hmr : (m : ℝ) ≤ L := by exact_mod_cast hmL
  have f4 : ((m : ℝ) + 2) ^ 3 ≤ ((L : ℝ) + 3) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
  have f5 : (2 ^ (R' - 1) * ((m : ℝ) + 2) ^ (2 * R')) ^ 2 ≤ 2 ^ (2 * R) * ((L : ℝ) + 2) ^ (4 * R) := by
    have a1 : (2 : ℝ) ^ (R' - 1) ≤ 2 ^ R := pow_le_pow_right₀ (by norm_num) (by omega)
    have a2 : ((m : ℝ) + 2) ^ (2 * R') ≤ ((L : ℝ) + 2) ^ (2 * R) :=
      (pow_le_pow_left₀ (by positivity) (by linarith) _).trans
        (pow_le_pow_right₀ (by linarith) (by omega))
    calc (2 ^ (R' - 1) * ((m : ℝ) + 2) ^ (2 * R')) ^ 2 ≤ (2 ^ R * ((L : ℝ) + 2) ^ (2 * R)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (mul_le_mul a1 a2 (by positivity) (by positivity)) 2
      _ = 2 ^ (2 * R) * ((L : ℝ) + 2) ^ (4 * R) := by
          rw [mul_pow, ← pow_mul, ← pow_mul]; ring_nf
  have f2 : (2 : ℝ) ^ (((d + (ρ + 2) : ℕ) : ℝ) / 2) ≤
      (2 : ℝ) ^ ((X : ℝ) / 2) * (2 : ℝ) ^ ((3 * (ρ : ℝ) + 3) / 2) := by
    rw [← Real.rpow_add (by norm_num)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have : ((d : ℤ) : ℝ) ≤ ((2 * ρ + 1 + X : ℤ) : ℝ) := by exact_mod_cast hdX
    push_cast at this ⊢
    linarith
  -- the target
  have hPhi : (2 : ℝ) ^ PhiC L ρ R = (2 : ℝ) ^ ((3 * (ρ : ℝ) + 3) / 2) * 2 ^ (2 * R) *
      ((L : ℝ) + 2) ^ (4 * R) * ((L : ℝ) + 3) ^ 5 * 2 ^ 9 := by
    unfold PhiC
    have h1 := two_rpow_logb (show (0 : ℝ) < L + 2 by positivity) (4 * R)
    have h2 := two_rpow_logb (show (0 : ℝ) < L + 3 by positivity) 5
    rw [Real.rpow_add (by norm_num), Real.rpow_add (by norm_num), Real.rpow_add (by norm_num),
      Real.rpow_add (by norm_num)]
    push_cast at h1 h2
    rw [show 4 * (R : ℝ) * Real.logb 2 ((L : ℝ) + 2) = (4 * (R : ℝ)) * Real.logb 2 ((L : ℝ) + 2) by ring,
      h1, h2, show (2 * (R : ℝ)) = ((2 * R : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast,
      show (9 : ℝ) = ((9 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [hPhi]
  have hXr : ((max 0 ((cL2 L : ℤ) - 2 * ρ - ν1) : ℤ) : ℝ) / 2 = (X : ℝ) / 2 := rfl
  rw [hXr]
  unfold WFbound
  have p1 : (0 : ℝ) ≤ 3 + (ν1 : ℝ) * Real.log 2 := by positivity
  have p2 : (0 : ℝ) ≤ (2 : ℝ) ^ (((d + (ρ + 2) : ℕ) : ℝ) / 2) := by positivity
  have p3 : (0 : ℝ) ≤ 3 + (m : ℝ) * Real.log 2 := by positivity
  have p4 : (0 : ℝ) ≤ ((m : ℝ) + 2) ^ 3 := by positivity
  have p5 : (0 : ℝ) ≤ (2 ^ (R' - 1) * ((m : ℝ) + 2) ^ (2 * R')) ^ 2 := by positivity
  set A := (2 : ℝ) ^ ((X : ℝ) / 2) * (2 : ℝ) ^ ((3 * (ρ : ℝ) + 3) / 2)
  calc 256 * (3 + (ν1 : ℝ) * Real.log 2) * (2 : ℝ) ^ (((d + (ρ + 2) : ℕ) : ℝ) / 2) *
        (3 + (m : ℝ) * Real.log 2) * ((m : ℝ) + 2) ^ 3 * (2 ^ (R' - 1) * ((m : ℝ) + 2) ^ (2 * R')) ^ 2
      ≤ 256 * ((L : ℝ) + 3) * A * ((L : ℝ) + 3) * ((L : ℝ) + 3) ^ 3 *
          (2 ^ (2 * R) * ((L : ℝ) + 2) ^ (4 * R)) := by gcongr
    _ ≤ 2 ^ ((X : ℝ) / 2) * ((2 : ℝ) ^ ((3 * (ρ : ℝ) + 3) / 2) * 2 ^ (2 * R) *
          ((L : ℝ) + 2) ^ (4 * R) * ((L : ℝ) + 3) ^ 5 * 2 ^ 9) := by
        have hA : 0 ≤ (2 : ℝ) ^ ((X : ℝ) / 2) := by positivity
        have hB : 0 ≤ (2 : ℝ) ^ ((3 * (ρ : ℝ) + 3) / 2) := by positivity
        have hC : 0 ≤ (2 : ℝ) ^ (2 * R) * ((L : ℝ) + 2) ^ (4 * R) := by positivity
        have hL3 : 0 ≤ ((L : ℝ) + 3) ^ 5 := by positivity
        simp only [A]
        nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hA hB) hC) hL3]

/-- **Theorem `pv-thm:wg115-B`, first conclusion, at `A = 1`**, from Input V and Lemma
`pv-lem:wg115-WF` (route B is Lean-proved, `D8RowB2c.rbwith`; Remark compat is
`remCompat_of_WF`). -/
theorem thmBsup_of_VWF (hV : InputV) (hWF : LemmaWF) : ThmBsup 1 :=
  D8RowB2c.thmBsup_of_VC hV (remCompat_of_WF hWF)

end DigitSums.D8RowB2d

#print axioms DigitSums.D8RowB2d.remCompat_of_WF
#print axioms DigitSums.D8RowB2d.thmBsup_of_VWF
