import DigitSums.H1.SH.CoreLamTypeI
import DigitSums.H1.SH.CoreLamTypeII
/-!
# Core estimate of `prop:small-height` for `f = Λ`: assembly

Specialisation of the reusable steps (`CoreLamChar`, `CoreLamTypeI`, `CoreLamTypeII`) to `Λ`
through Vaughan's identity `vaughan_lambda`:

* `typeI_triple`, `core_per_q`, `core_structural`: `CoreSum Λ` is at most four explicit terms
  (principal Type I, nonprincipal Type I, Type II, `(n, qs) > 1` errors);
* `term1_le` … `term4_le`: each term is `≪ log⁴(4N) (4N)^{3ε₁} (N/√(sT) + N/A)`,
  `A = N^{η/16}`;
* `integrable_of_bounds`: integrability of `F̃` (for the Mellin data).
-/

open Finset MeasureTheory Complex
open scoped ArithmeticFunction.Moebius ArithmeticFunction.vonMangoldt

noncomputable section

namespace DigitSums.H1.SH

open DigitSums.H1.Spec (e)

namespace CoreLam

lemma lamPair_mul {q s : ℕ} (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ s) (m n : ℕ) :
    lamPair χ ψ (m * n) = lamPair χ ψ m * lamPair χ ψ n := by
  simp only [lamPair, Nat.cast_mul, map_mul]; ring

lemma lamPair_one_one (q s : ℕ) [NeZero q] (n : ℕ) :
    lamPair (1 : DirichletCharacter ℂ q) (1 : DirichletCharacter ℂ s) n
      = if Nat.Coprime n s then 1 else 0 := by
  simp only [lamPair, primitiveCharacter_one_apply, one_mul, one_apply_nat]

lemma norm_lamPair_le {q s : ℕ} (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ s)
    (n : ℕ) : ‖lamPair χ ψ n‖ ≤ 1 := by
  simp only [lamPair, norm_mul]
  calc ‖χ.primitiveCharacter (n : ZMod χ.conductor)‖ * ‖ψ (n : ZMod s)‖ ≤ 1 * 1 :=
        mul_le_mul (DirichletCharacter.norm_le_one _ _) (DirichletCharacter.norm_le_one _ _)
          (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

lemma card_primeFactors_le_self (n : ℕ) : (n.primeFactors.card : ℝ) ≤ n := by
  have : n.primeFactors ⊆ Icc 1 n := by
    intro p hp
    have hp' := Nat.mem_primeFactors.1 hp
    exact Finset.mem_Icc.2 ⟨hp'.1.one_lt.le, Nat.le_of_dvd (Nat.pos_of_ne_zero hp'.2.2) hp'.2.1⟩
  have h := Finset.card_le_card this
  rw [Nat.card_Icc] at h
  exact_mod_cast (h.trans (by omega))

/-- The `(n, m) > 1` error for `Λ` with a weight bounded by `1`. -/
lemma vonMangoldt_noncoprime_le (m X : ℕ) (hm : 1 ≤ m) (hX : 1 ≤ X) (G : ℕ → ℂ)
    (hG : ∀ n, ‖G n‖ ≤ 1) (Lg : ℝ) (hLg : Real.log X ≤ Lg) :
    ∑ n ∈ (Icc 1 X).filter (fun n => ¬ Nat.Coprime n m),
        ‖DigitSums.H1.Spec.vonMangoldtC n‖ * ‖G n‖ ≤ m * Lg := by
  have h1 : ∀ n, ‖DigitSums.H1.Spec.vonMangoldtC n‖ = Λ n := fun n => by
    simp [DigitSums.H1.Spec.vonMangoldtC, ArithmeticFunction.vonMangoldt_nonneg]
  calc ∑ n ∈ (Icc 1 X).filter (fun n => ¬ Nat.Coprime n m),
        ‖DigitSums.H1.Spec.vonMangoldtC n‖ * ‖G n‖
      ≤ ∑ n ∈ (Icc 1 X).filter (fun n => ¬ Nat.Coprime n m), Λ n := by
        refine Finset.sum_le_sum fun n _ => ?_
        rw [h1]
        exact mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg (hG n)
    _ ≤ (m.primeFactors.card : ℝ) * Real.log X :=
        DigitSums.H4P.HL.C.sum_vonMangoldt_not_coprime_le m X (by omega) hX
    _ ≤ m * Lg := by
        have hlog : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast hX)
        exact mul_le_mul (card_primeFactors_le_self m) hLg hlog (by positivity)

open Classical in
/-- The Type I part of Vaughan's identity for one triple `(q, χ, ψ)`. -/
theorem typeI_triple (Cpv : ℝ) (hCpv : 0 < Cpv)
    (hT1 : ∀ (m : ℕ), 2 ≤ m → ∀ χ : DirichletCharacter ℂ m, χ ≠ 1 →
      ∀ (a b : ℝ) (g g' : ℝ → ℂ), 0 ≤ a → a ≤ b →
        (∀ x ∈ Set.Icc a b, HasDerivAt g (g' x) x) → IntervalIntegrable g' volume a b →
        ‖∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, χ (n : ZMod m) * g n‖
          ≤ Cpv * Real.sqrt m * Real.log m * (‖g b‖ + ∫ x in a..b, ‖g' x‖))
    {M : ℝ} (hM : ∀ y, |deriv Real.smoothTransition y| ≤ M)
    {Δ L U' β N : ℝ} (hΔ : 0 < Δ) (hLU : L + 2 * Δ ≤ U') (hN : 1 ≤ N)
    {s q : ℕ} (hs : 1 ≤ s) (hq : 1 ≤ q) (hqs : Nat.Coprime q s) {Q' : ℝ}
    (hqQ : (q : ℝ) ≤ 2 * Q') (hQs4 : 2 * Q' * s ≤ 4 * N)
    (u0 : ℕ) (hu0 : 1 ≤ u0) (hu0N : ((u0 ^ 2 : ℕ) : ℝ) ≤ 4 * N)
    (hγ : |β| * ((u0 ^ 2 : ℕ) : ℝ) * s ≤ 1 / 2)
    (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ s) (G : ℕ → ℂ)
    (hG : ∀ n : ℕ, G n = Fw Real.smoothTransition Δ L U' β n) :
    ‖∑ b ∈ Icc 1 u0, (μ b : ℂ) * lamPair χ ψ b *
        ∑ k ∈ Icc 1 (⌊2 * N⌋₊ / b), lamPair χ ψ k * (Real.log k : ℂ) * G (b * k)‖
      + ‖∑ ℓ ∈ Icc 1 (u0 ^ 2), (cI u0 ℓ : ℂ) * lamPair χ ψ ℓ *
          ∑ k ∈ Icc 1 (⌊2 * N⌋₊ / ℓ), lamPair χ ψ k * G (ℓ * k)‖
      ≤ (if χ = 1 ∧ ψ = 1 then
            (Real.log (4 * N) * (1 + 4 * M) + Real.log (4 * N)) * (s.divisors.card : ℝ) *
              (4 * N / (1 + N * |β|) * (1 + Real.log u0) + u0)
            + Real.log (4 * N) * ((Real.log (4 * N) * (1 + 4 * M) + Real.log (4 * N)) *
              (s.divisors.card : ℝ) * (4 * N / (1 + N * |β|) * (1 + Real.log ((u0 ^ 2 : ℕ) : ℝ))
                + ((u0 ^ 2 : ℕ) : ℝ)))
          else 0)
        + ((u0 : ℝ) * 1 + ((u0 ^ 2 : ℕ) : ℝ) * Real.log (4 * N)) *
            (Cpv * Real.sqrt (2 * Q' * s) * Real.log (4 * N) *
              (Real.log (4 * N) * (1 + 4 * M + 4 * Real.pi * N * |β|) + Real.log (4 * N))) := by
  have hq' : NeZero q := ⟨by omega⟩
  have hϱ := isStepC_smoothTransition
  set Lg := Real.log (4 * N) with hLgdef
  have hLg1 : 1 ≤ Lg := by
    rw [hLgdef]
    have : Real.exp 1 ≤ 4 * N := by
      have := Real.exp_one_lt_d9; linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (4 * N) := Real.log_le_log (Real.exp_pos 1) this
  have hX : ((⌊2 * N⌋₊ : ℕ) : ℝ) ≤ 2 * N := Nat.floor_le (by linarith)
  have hwlog := wOk_log hN
  have hw1 : WOk (fun _ => (1 : ℝ)) (fun _ => 0) Lg N := wOk_one hLg1
  have hM0 := M_nonneg hM
  have hβ0 := abs_nonneg β
  -- rewrite the second sum with the weight `w = 1`
  have hI2 : ∑ ℓ ∈ Icc 1 (u0 ^ 2), (cI u0 ℓ : ℂ) * lamPair χ ψ ℓ *
        ∑ k ∈ Icc 1 (⌊2 * N⌋₊ / ℓ), lamPair χ ψ k * G (ℓ * k)
      = ∑ ℓ ∈ Icc 1 (u0 ^ 2), (cI u0 ℓ : ℂ) * lamPair χ ψ ℓ *
        ∑ k ∈ Icc 1 (⌊2 * N⌋₊ / ℓ), lamPair χ ψ k * (((fun _ => (1 : ℝ)) (k : ℝ) : ℝ) : ℂ) *
          G (ℓ * k) := by
    simp
  rw [hI2]
  have hcI : ∀ ℓ ∈ Icc 1 (u0 ^ 2), ‖(cI u0 ℓ : ℂ)‖ ≤ Lg := by
    intro ℓ hℓ
    rw [Complex.norm_real, Real.norm_eq_abs]
    refine (abs_cI_le u0 ℓ).trans (Real.log_le_log ?_ ?_)
    · have := (Finset.mem_Icc.1 hℓ).1; exact_mod_cast this
    · have := (Finset.mem_Icc.1 hℓ).2
      have : (ℓ : ℝ) ≤ ((u0 ^ 2 : ℕ) : ℝ) := by exact_mod_cast this
      linarith
  have hμ : ∀ b ∈ Icc 1 u0, ‖((μ b : ℤ) : ℂ)‖ ≤ 1 := fun b _ => by
    rw [Complex.norm_intCast]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  have hENP0 : 0 ≤ ((u0 : ℝ) * 1 + ((u0 ^ 2 : ℕ) : ℝ) * Lg) *
      (Cpv * Real.sqrt (2 * Q' * s) * Lg * (Lg * (1 + 4 * M + 4 * Real.pi * N * |β|) + Lg)) := by
    positivity
  by_cases hpr : χ = 1 ∧ ψ = 1
  · obtain ⟨rfl, rfl⟩ := hpr
    rw [if_pos ⟨rfl, rfl⟩]
    have hlam := lamPair_one_one q s
    have hγ1 : |β| * u0 * s ≤ 1 / 2 := by
      refine le_trans ?_ hγ
      have : (u0 : ℝ) ≤ ((u0 ^ 2 : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_self_pow (by norm_num) u0
      have hs0 : (0 : ℝ) ≤ s := by positivity
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this hβ0) hs0
    have h1 := typeI_p hϱ hM hΔ hLU hN hX hs (lamPair 1 1) hlam hwlog G hG u0 hγ1
      (fun b => ((μ b : ℤ) : ℂ)) 1 zero_le_one hμ
    have h2 := typeI_p hϱ hM hΔ hLU hN hX hs (lamPair 1 1) hlam hw1 G hG (u0 ^ 2) hγ
      (fun ℓ => (cI u0 ℓ : ℂ)) Lg (by linarith) hcI
    simp only [one_mul] at h1
    linarith
  · rw [if_neg hpr, zero_add]
    set r := χ.conductor with hr
    have hr0 : NeZero r := ⟨DirichletCharacter.conductor_ne_zero χ⟩
    have hrq : r ∣ q := DirichletCharacter.conductor_dvd_level χ
    have hrs : Nat.Coprime r s := Nat.Coprime.coprime_dvd_left hrq hqs
    have hs' : NeZero s := ⟨by omega⟩
    set χ' := χ.primitiveCharacter
    have hne : χ' ≠ 1 ∨ ψ ≠ 1 := by
      by_cases h : χ = 1
      · exact Or.inr fun hψ => hpr ⟨h, hψ⟩
      · exact Or.inl (primitiveCharacter_ne_one χ h)
    set ω := combChar χ' ψ with hω
    have hω1 : ω ≠ 1 := combChar_ne_one hrs χ' ψ hne
    have hm2 : 2 ≤ r * s := by
      rcases Nat.lt_or_ge (r * s) 2 with h | h
      · exfalso
        have hr1 : 1 ≤ r := Nat.pos_of_ne_zero (NeZero.ne r)
        have h1 : r * s = 1 := by
          have : 1 ≤ r * s := Nat.mul_le_mul hr1 hs
          omega
        exact hω1 (DirichletCharacter.level_one' ω h1)
      · exact h
    have hlam : ∀ n : ℕ, lamPair χ ψ n = ω (n : ZMod (r * s)) := fun n =>
      (combChar_apply χ' ψ n).symm
    have hrle : ((r * s : ℕ) : ℝ) ≤ 2 * Q' * s := by
      have : (r : ℝ) ≤ q := by exact_mod_cast Nat.le_of_dvd hq hrq
      push_cast
      have hs0 : (0 : ℝ) ≤ s := by positivity
      nlinarith
    have hsq : Real.sqrt ((r * s : ℕ) : ℝ) ≤ Real.sqrt (2 * Q' * s) := Real.sqrt_le_sqrt hrle
    have hlog : Real.log ((r * s : ℕ) : ℝ) ≤ Lg :=
      Real.log_le_log (by have : (2 : ℝ) ≤ ((r * s : ℕ) : ℝ) := by exact_mod_cast hm2
                          linarith) (hrle.trans hQs4)
    have hlogm : 0 ≤ Real.log ((r * s : ℕ) : ℝ) :=
      Real.log_nonneg (by have : (2 : ℝ) ≤ ((r * s : ℕ) : ℝ) := by exact_mod_cast hm2
                          linarith)
    have h1 := typeI_np Cpv hCpv hT1 hϱ hM hΔ hLU hN hX hm2 ω hω1 (lamPair χ ψ) hlam hwlog G hG
      u0 (fun b => ((μ b : ℤ) : ℂ)) 1 hμ
    have h2 := typeI_np Cpv hCpv hT1 hϱ hM hΔ hLU hN hX hm2 ω hω1 (lamPair χ ψ) hlam hw1 G hG
      (u0 ^ 2) (fun ℓ => (cI u0 ℓ : ℂ)) Lg hcI
    have hE : Cpv * Real.sqrt ((r * s : ℕ) : ℝ) * Real.log ((r * s : ℕ) : ℝ) *
        (Lg * (1 + 4 * M + 4 * Real.pi * N * |β|) + Real.log (4 * N))
        ≤ Cpv * Real.sqrt (2 * Q' * s) * Lg *
          (Lg * (1 + 4 * M + 4 * Real.pi * N * |β|) + Lg) := by
      rw [← hLgdef]
      have hA : 0 ≤ Lg * (1 + 4 * M + 4 * Real.pi * N * |β|) + Lg := by positivity
      gcongr
    have hE0 : 0 ≤ Cpv * Real.sqrt ((r * s : ℕ) : ℝ) * Real.log ((r * s : ℕ) : ℝ) *
        (Lg * (1 + 4 * M + 4 * Real.pi * N * |β|) + Real.log (4 * N)) := by
      rw [← hLgdef]; positivity
    have h1' := h1.trans (mul_le_mul_of_nonneg_left hE (by positivity))
    have h2' := h2.trans (mul_le_mul_of_nonneg_left hE (by positivity))
    have : ((u0 : ℝ) * 1 + ((u0 ^ 2 : ℕ) : ℝ) * Lg) *
        (Cpv * Real.sqrt (2 * Q' * s) * Lg * (Lg * (1 + 4 * M + 4 * Real.pi * N * |β|) + Lg))
        = (u0 : ℝ) * 1 * (Cpv * Real.sqrt (2 * Q' * s) * Lg *
            (Lg * (1 + 4 * M + 4 * Real.pi * N * |β|) + Lg))
          + ((u0 ^ 2 : ℕ) : ℝ) * Lg * (Cpv * Real.sqrt (2 * Q' * s) * Lg *
            (Lg * (1 + 4 * M + 4 * Real.pi * N * |β|) + Lg)) := by ring
    rw [this]
    push_cast at h1' h2' ⊢
    linarith

/-- The Type II sum of Vaughan's identity for `Λ`. -/
def IIsum (u0 X : ℕ) (lam G : ℕ → ℂ) : ℂ :=
  ∑ m ∈ Icc 1 X, ∑ k ∈ Icc 1 (X / m),
    (aII u0 m : ℂ) * (bIILam u0 k : ℂ) * lam m * lam k * G (m * k)

/-- The Type I bound for the principal pair. -/
def EPb (M N β : ℝ) (s u0 : ℕ) : ℝ :=
  (Real.log (4 * N) * (1 + 4 * M) + Real.log (4 * N)) * (s.divisors.card : ℝ) *
      (4 * N / (1 + N * |β|) * (1 + Real.log u0) + u0)
    + Real.log (4 * N) * ((Real.log (4 * N) * (1 + 4 * M) + Real.log (4 * N)) *
      (s.divisors.card : ℝ) * (4 * N / (1 + N * |β|) * (1 + Real.log ((u0 ^ 2 : ℕ) : ℝ))
        + ((u0 ^ 2 : ℕ) : ℝ)))

/-- The Type I bound for a nonprincipal pair. -/
def ENPb (Cpv M N β Q' : ℝ) (s u0 : ℕ) : ℝ :=
  ((u0 : ℝ) * 1 + ((u0 ^ 2 : ℕ) : ℝ) * Real.log (4 * N)) *
    (Cpv * Real.sqrt (2 * Q' * s) * Real.log (4 * N) *
      (Real.log (4 * N) * (1 + 4 * M + 4 * Real.pi * N * |β|) + Real.log (4 * N)))

open Classical in
/-- **One modulus `q`**: Steps 1–6 for `Λ`, with the Type II part kept as it is. -/
theorem core_per_q (Cpv : ℝ) (hCpv : 0 < Cpv)
    (hT1 : ∀ (m : ℕ), 2 ≤ m → ∀ χ : DirichletCharacter ℂ m, χ ≠ 1 →
      ∀ (a b : ℝ) (g g' : ℝ → ℂ), 0 ≤ a → a ≤ b →
        (∀ x ∈ Set.Icc a b, HasDerivAt g (g' x) x) → IntervalIntegrable g' volume a b →
        ‖∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, χ (n : ZMod m) * g n‖
          ≤ Cpv * Real.sqrt m * Real.log m * (‖g b‖ + ∫ x in a..b, ‖g' x‖))
    {M : ℝ} (hM : ∀ y, |deriv Real.smoothTransition y| ≤ M)
    {Δ Lq Uq β N : ℝ} (hΔ : 0 < Δ) (hLU : Lq + 2 * Δ ≤ Uq) (hN : 1 ≤ N) (hNL : N ≤ Lq)
    {s q : ℕ} (hs : 1 ≤ s) (hq : 1 ≤ q) (hqs : Nat.Coprime q s) {Q' : ℝ}
    (hqQ : (q : ℝ) ≤ 2 * Q') (hQs4 : 2 * Q' * s ≤ 4 * N)
    (a : ℕ) (h' : ℤ) (hh' : IsCoprime h' (s : ℤ))
    (u0 : ℕ) (hu0 : 1 ≤ u0) (hu0N : (u0 : ℝ) < N) (hu0sq : ((u0 ^ 2 : ℕ) : ℝ) ≤ 4 * N)
    (hγ : |β| * ((u0 ^ 2 : ℕ) : ℝ) * s ≤ 1 / 2) :
    ‖∑ n ∈ Icc 1 ⌊2 * N⌋₊, (if n ≡ a [MOD q] then
        DigitSums.H1.Spec.vonMangoldtC n * Fw Real.smoothTransition Δ Lq Uq β n *
          e ((h' : ℝ) * n / s) else 0)‖
      ≤ Real.sqrt s / ((q.totient : ℝ) * s.totient) *
          (EPb M N β s u0 + (q.totient : ℝ) * s.totient * ENPb Cpv M N β Q' s u0)
        + Real.sqrt s / ((q.totient : ℝ) * s.totient) *
          ∑ χ : DirichletCharacter ℂ q, ∑ ψ : DirichletCharacter ℂ s,
            ‖IIsum u0 ⌊2 * N⌋₊ (lamPair χ ψ) (fun n => Fw Real.smoothTransition Δ Lq Uq β n)‖
        + (Real.sqrt s + s) * q * Real.log (4 * N) := by
  have hq' : NeZero q := ⟨by omega⟩
  have hs' : NeZero s := ⟨by omega⟩
  have hϱ := isStepC_smoothTransition
  set X := ⌊2 * N⌋₊ with hXdef
  set G : ℕ → ℂ := fun n => Fw Real.smoothTransition Δ Lq Uq β n with hGdef
  set f := DigitSums.H1.Spec.vonMangoldtC
  set Lg := Real.log (4 * N) with hLgdef
  have hX1 : 1 ≤ X := Nat.le_floor (by push_cast; linarith)
  have hXr : (X : ℝ) ≤ 2 * N := Nat.floor_le (by linarith)
  have hlogX : Real.log X ≤ Lg :=
    Real.log_le_log (by exact_mod_cast hX1) (by linarith)
  have hGn : ∀ n, ‖G n‖ ≤ 1 := fun n => by
    simp only [hGdef, Fw, norm_mul, norm_e_eq_one', mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (wI_nonneg hϱ _ _ _ _)]
    exact wI_le_one hϱ _ _ _ _
  have hφq : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.2 hq
  have hφs : (0 : ℝ) < s.totient := by exact_mod_cast Nat.totient_pos.2 hs
  set W := Real.sqrt s / ((q.totient : ℝ) * s.totient) with hW
  have hW0 : 0 ≤ W := by positivity
  -- Step 2
  have h2 := char_expansion_core q s a h' hh' (Icc 1 X) f G
  -- errors
  have hE1 : ∑ n ∈ (Icc 1 X).filter (fun n => ¬ Nat.Coprime n (q * s)), ‖f n‖ * ‖G n‖
      ≤ (q * s : ℕ) * Lg :=
    vonMangoldt_noncoprime_le (q * s) X (Nat.mul_le_mul hq hs) hX1 G hGn Lg hlogX
  have hE2 : ∑ n ∈ (Icc 1 X).filter (fun n => ¬ Nat.Coprime n q), ‖f n‖ * ‖G n‖ ≤ q * Lg :=
    vonMangoldt_noncoprime_le q X hq hX1 G hGn Lg hlogX
  -- Steps 3–6 for each pair
  have hG0 : ∀ n, n ≤ u0 → G n = 0 := by
    intro n hn
    simp only [hGdef, Fw]
    have : (n : ℝ) ≤ Lq := by
      have : (n : ℝ) ≤ u0 := by exact_mod_cast hn
      linarith
    rw [wI_eq_zero hϱ hΔ (Or.inl this)]; simp
  have hpair : ∀ (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ s),
      ‖∑ n ∈ Icc 1 X, f n * χ (n : ZMod q) * ψ (n : ZMod s) * G n‖
        ≤ ((if χ = 1 ∧ ψ = 1 then EPb M N β s u0 else 0) + ENPb Cpv M N β Q' s u0)
          + ‖IIsum u0 X (lamPair χ ψ) G‖ + q * Lg := by
    intro χ ψ
    refine (primitive_replace q s χ ψ (Icc 1 X) f G).trans ?_
    refine add_le_add ?_ hE2
    have hV := vaughan_lambda u0 X hu0 (lamPair χ ψ) (lamPair_mul χ ψ) G hG0
    have e1 : ∑ n ∈ Icc 1 X, f n * χ.primitiveCharacter (n : ZMod χ.conductor) *
        ψ (n : ZMod s) * G n = ∑ n ∈ Icc 1 X, (Λ n : ℂ) * lamPair χ ψ n * G n :=
      Finset.sum_congr rfl fun n _ => by
        simp only [f, DigitSums.H1.Spec.vonMangoldtC, lamPair]; ring
    rw [e1, hV]
    have hTI := typeI_triple Cpv hCpv hT1 hM hΔ hLU hN hs hq hqs hqQ hQs4 u0 hu0 hu0sq hγ χ ψ G
      (fun n => rfl)
    refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans ?_) le_rfl)
    simp only [EPb, ENPb]
    convert hTI
  refine h2.trans ?_
  have hsum : ∑ χ : DirichletCharacter ℂ q, ∑ ψ : DirichletCharacter ℂ s,
      ‖∑ n ∈ Icc 1 X, f n * χ (n : ZMod q) * ψ (n : ZMod s) * G n‖
      ≤ (EPb M N β s u0 + (q.totient : ℝ) * s.totient * ENPb Cpv M N β Q' s u0)
        + ∑ χ : DirichletCharacter ℂ q, ∑ ψ : DirichletCharacter ℂ s,
            ‖IIsum u0 X (lamPair χ ψ) G‖
        + (q.totient : ℝ) * s.totient * (q * Lg) := by
    refine (Finset.sum_le_sum fun χ _ => Finset.sum_le_sum fun ψ _ => hpair χ ψ).trans
      (le_of_eq ?_)
    simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    have hcq := card_dirichletCharacter q
    have hcs := card_dirichletCharacter s
    rw [Finset.card_univ] at hcq hcs
    rw [hcq, hcs]
    simp [ite_and]
    ring
  calc W * ∑ χ : DirichletCharacter ℂ q, ∑ ψ : DirichletCharacter ℂ s,
        ‖∑ n ∈ Icc 1 X, f n * χ (n : ZMod q) * ψ (n : ZMod s) * G n‖
        + ∑ n ∈ (Icc 1 X).filter (fun n => ¬ Nat.Coprime n (q * s)), ‖f n‖ * ‖G n‖
      ≤ W * ((EPb M N β s u0 + (q.totient : ℝ) * s.totient * ENPb Cpv M N β Q' s u0)
        + ∑ χ : DirichletCharacter ℂ q, ∑ ψ : DirichletCharacter ℂ s,
            ‖IIsum u0 X (lamPair χ ψ) G‖
        + (q.totient : ℝ) * s.totient * (q * Lg)) + (q * s : ℕ) * Lg :=
        add_le_add (mul_le_mul_of_nonneg_left hsum hW0) hE1
    _ = W * (EPb M N β s u0 + (q.totient : ℝ) * s.totient * ENPb Cpv M N β Q' s u0)
        + W * ∑ χ : DirichletCharacter ℂ q, ∑ ψ : DirichletCharacter ℂ s,
            ‖IIsum u0 X (lamPair χ ψ) G‖
        + (Real.sqrt s + s) * q * Lg := by
        rw [hW]; push_cast; field_simp; ring

/-- The Type II bound of `typeII_summed`, specialised. -/
def TIIb (CLS CK2 ε1 Ba C1 C2 T1 N Q' : ℝ) (s u0 : ℕ) (Qs : Finset ℕ) : ℝ :=
  ((Nat.log 2 ⌊2 * N⌋₊ + 1 : ℕ) : ℝ) ^ 2 * (Ba * Real.log (4 * N) * (C1 / (2 * Real.pi) * CK2 *
      (2 * Q') ^ ε1 * CLS *
      (4 * N + 8 * (Nat.log 2 ⌊2 * Q'⌋₊ + 1) * Real.sqrt (s * T1) *
        Real.sqrt (N / u0) * Real.sqrt (2 * N) + 8 * ⌊2 * Q'⌋₊ * (s * T1) * Real.sqrt (2 * N))
    + Qs.card * s.totient * (C2 * I2 * (2 * N) / (2 * Real.pi))))

open Classical in
/-- **The structural bound** for `CoreSum Λ`: four explicit terms. -/
theorem core_structural (Cpv : ℝ) (hCpv : 0 < Cpv)
    (hT1 : ∀ (m : ℕ), 2 ≤ m → ∀ χ : DirichletCharacter ℂ m, χ ≠ 1 →
      ∀ (a b : ℝ) (g g' : ℝ → ℂ), 0 ≤ a → a ≤ b →
        (∀ x ∈ Set.Icc a b, HasDerivAt g (g' x) x) → IntervalIntegrable g' volume a b →
        ‖∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, χ (n : ZMod m) * g n‖
          ≤ Cpv * Real.sqrt m * Real.log m * (‖g b‖ + ∫ x in a..b, ‖g' x‖))
    {M : ℝ} (hM : ∀ y, |deriv Real.smoothTransition y| ≤ M)
    (CLS : ℝ) (hCLS : 0 < CLS) (hLS : LSHyp CLS)
    (CK2 ε1 : ℝ) (hK2 : ∀ X : ℝ, 1 ≤ X → ∀ m : ℕ, 1 ≤ m →
      ∑ q ∈ (Icc 1 ⌊X⌋₊).filter (m ∣ ·), (1 : ℝ) / Nat.totient q ≤ CK2 * X ^ ε1 / Nat.totient m)
    (hCK2 : 0 ≤ CK2)
    (N η β : ℝ) (h' : ℤ) (s : ℕ) (Qs : Finset ℕ) (a : ℕ → ℕ) (L U : ℕ → ℝ) (Q' : ℝ)
    (hN : 2 ≤ N) (hs : 1 ≤ s) (hh' : IsCoprime h' (s : ℤ)) (hQ' : 1 / 2 ≤ Q')
    (hQs4 : 2 * Q' * s ≤ 4 * N)
    (hQs : ∀ q ∈ Qs, 1 ≤ q ∧ (q : ℝ) ≤ 2 * Q' ∧ Nat.Coprime q s)
    (hLU : ∀ q ∈ Qs, N ≤ L q ∧ L q + 2 * N ^ (1 - η / 16) ≤ U q ∧ U q ≤ 2 * N)
    (u0 : ℕ) (hu0 : 1 ≤ u0) (hu0N : (u0 : ℝ) < N) (hu0sq : ((u0 ^ 2 : ℕ) : ℝ) ≤ 4 * N)
    (hγ : |β| * ((u0 ^ 2 : ℕ) : ℝ) * s ≤ 1 / 2)
    (Ftq : ℕ → ℝ → ℂ) (C1 C2 T1 : ℝ) (hT1' : 1 ≤ T1) (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2)
    (hMD : MellinData Qs (fun q x => Fw Real.smoothTransition (N ^ (1 - η / 16)) (L q) (U q) β x)
      Ftq C1 C2 T1)
    (Ba : ℝ) (hBa : 0 < Ba) (hBa' : ∀ m : ℕ, (m : ℝ) ≤ 4 * N → ‖(aII u0 m : ℂ)‖ ≤ Ba) :
    CoreSum DigitSums.H1.Spec.vonMangoldtC N η β h' s Qs a L U
      ≤ Real.sqrt s / s.totient * (∑ q ∈ Qs, 1 / (q.totient : ℝ)) * EPb M N β s u0
        + Qs.card * Real.sqrt s * ENPb Cpv M N β Q' s u0
        + Real.sqrt s / s.totient * TIIb CLS CK2 ε1 Ba C1 C2 T1 N Q' s u0 Qs
        + Qs.card * ((Real.sqrt s + s) * (2 * Q') * Real.log (4 * N)) := by
  have hN1 : (1 : ℝ) ≤ N := by linarith
  have hΔ : 0 < N ^ (1 - η / 16) := Real.rpow_pos_of_pos (by linarith) _
  have hφs : (0 : ℝ) < s.totient := by exact_mod_cast Nat.totient_pos.2 hs
  have hLg0 : 0 ≤ Real.log (4 * N) := Real.log_nonneg (by linarith)
  have hper : ∀ q ∈ Qs, ‖∑ n ∈ Icc 1 ⌊2 * N⌋₊, (if n ≡ a q [MOD q] then
        DigitSums.H1.Spec.vonMangoldtC n * Fw Real.smoothTransition (N ^ (1 - η / 16)) (L q) (U q) β n * e ((h' : ℝ) * n / s) else 0)‖
      ≤ Real.sqrt s / s.totient * (1 / (q.totient : ℝ)) * EPb M N β s u0
        + Real.sqrt s * ENPb Cpv M N β Q' s u0
        + Real.sqrt s / s.totient * ((1 / (q.totient : ℝ)) *
          ∑ χ : DirichletCharacter ℂ q, ∑ ψ : DirichletCharacter ℂ s,
            ‖IIsum u0 ⌊2 * N⌋₊ (lamPair χ ψ) (fun n => Fw Real.smoothTransition (N ^ (1 - η / 16)) (L q) (U q) β n)‖)
        + (Real.sqrt s + s) * (2 * Q') * Real.log (4 * N) := by
    intro q hq
    obtain ⟨hq1, hq2, hq3⟩ := hQs q hq
    obtain ⟨h1, h2, h3⟩ := hLU q hq
    have hφq : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.2 hq1
    have := core_per_q Cpv hCpv hT1 hM hΔ h2 hN1 h1 hs hq1 hq3 hq2 hQs4 (a q) h' hh' u0 hu0 hu0N
      hu0sq hγ
    have hq2' : (Real.sqrt s + s) * q * Real.log (4 * N) ≤ (Real.sqrt s + s) * (2 * Q') * Real.log (4 * N) := by gcongr
    calc _ ≤ _ := this
      _ = Real.sqrt s / s.totient * (1 / (q.totient : ℝ)) * EPb M N β s u0
        + Real.sqrt s * ENPb Cpv M N β Q' s u0
        + Real.sqrt s / s.totient * ((1 / (q.totient : ℝ)) *
          ∑ χ : DirichletCharacter ℂ q, ∑ ψ : DirichletCharacter ℂ s,
            ‖IIsum u0 ⌊2 * N⌋₊ (lamPair χ ψ) (fun n => Fw Real.smoothTransition (N ^ (1 - η / 16)) (L q) (U q) β n)‖)
        + (Real.sqrt s + s) * q * Real.log (4 * N) := by
          have e1 : Real.sqrt s / ((q.totient : ℝ) * s.totient) * ((q.totient : ℝ) * s.totient *
              ENPb Cpv M N β Q' s u0) = Real.sqrt s * ENPb Cpv M N β Q' s u0 := by
            field_simp
          have e2 : Real.sqrt s / ((q.totient : ℝ) * s.totient)
              = Real.sqrt s / s.totient * (1 / (q.totient : ℝ)) := by
            field_simp
          rw [mul_add, e1, e2]
          ring
      _ ≤ _ := by linarith
  unfold CoreSum
  have hII : ∑ q ∈ Qs, (1 / (q.totient : ℝ)) * ∑ χ : DirichletCharacter ℂ q,
      ∑ ψ : DirichletCharacter ℂ s, ‖IIsum u0 ⌊2 * N⌋₊ (lamPair χ ψ) (fun n => Fw Real.smoothTransition (N ^ (1 - η / 16)) (L q) (U q) β n)‖
      ≤ TIIb CLS CK2 ε1 Ba C1 C2 T1 N Q' s u0 Qs := by
    -- Type II
    have hsupp : ∀ q ∈ Qs, ∀ x : ℝ, 2 * N ≤ x → Fw Real.smoothTransition (N ^ (1 - η / 16)) (L q) (U q) β x = 0 := by
      intro q hq x hx
      simp only [Fw]
      rw [wI_eq_zero isStepC_smoothTransition hΔ (Or.inr (by linarith [(hLU q hq).2.2]))]
      simp
    have hb : ∀ k : ℕ, (k : ℝ) ≤ 4 * N → ‖(bIILam u0 k : ℂ)‖ ≤ Real.log (4 * N) := by
      intro k hk
      rw [Complex.norm_real, Real.norm_eq_abs]
      refine (abs_bIILam_le u0 k).trans ?_
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · simp [h0, hLg0]
      · exact Real.log_le_log (by exact_mod_cast h0) hk
    have hLgpos : 0 < Real.log (4 * N) := Real.log_pos (by linarith)
    have := typeII_summed CLS hCLS hLS CK2 ε1 hK2 s hs Q' hQ' Qs hQs N hN1
      (fun q x => Fw Real.smoothTransition (N ^ (1 - η / 16)) (L q) (U q) β x) Ftq C1 C2 T1 hT1'
      hC1 hC2 hCK2 hMD hsupp u0 hu0 (fun m => (aII u0 m : ℂ)) (fun k => (bIILam u0 k : ℂ))
      (fun m hm => by simp [aII_eq_zero_of_le u0 m hm])
      (fun k hk => by simp [bIILam_eq_zero_of_le u0 k hk]) Ba (Real.log (4 * N)) hBa hLgpos hBa' hb
    exact this.trans (le_of_eq (by simp only [TIIb]))
  calc _ ≤ ∑ q ∈ Qs, (Real.sqrt s / s.totient * (1 / (q.totient : ℝ)) * EPb M N β s u0
        + Real.sqrt s * ENPb Cpv M N β Q' s u0
        + Real.sqrt s / s.totient * ((1 / (q.totient : ℝ)) *
          ∑ χ : DirichletCharacter ℂ q, ∑ ψ : DirichletCharacter ℂ s,
            ‖IIsum u0 ⌊2 * N⌋₊ (lamPair χ ψ) (fun n => Fw Real.smoothTransition (N ^ (1 - η / 16)) (L q) (U q) β n)‖)
        + (Real.sqrt s + s) * (2 * Q') * Real.log (4 * N)) := Finset.sum_le_sum hper
    _ = Real.sqrt s / s.totient * (∑ q ∈ Qs, 1 / (q.totient : ℝ)) * EPb M N β s u0
        + Qs.card * Real.sqrt s * ENPb Cpv M N β Q' s u0
        + Real.sqrt s / s.totient * (∑ q ∈ Qs, (1 / (q.totient : ℝ)) *
          ∑ χ : DirichletCharacter ℂ q, ∑ ψ : DirichletCharacter ℂ s,
            ‖IIsum u0 ⌊2 * N⌋₊ (lamPair χ ψ) (fun n => Fw Real.smoothTransition (N ^ (1 - η / 16)) (L q) (U q) β n)‖)
        + Qs.card * ((Real.sqrt s + s) * (2 * Q') * Real.log (4 * N)) := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
          ← Finset.sum_mul]
        ring
    _ ≤ _ := by
        have := mul_le_mul_of_nonneg_left hII (by positivity : (0:ℝ) ≤ Real.sqrt s / s.totient)
        linarith

/-! ### Bookkeeping of the powers of `N` (`A = N^{η/16}`) -/

lemma sqrt_le_self_of_one_le {x : ℝ} (hx : 1 ≤ x) : Real.sqrt x ≤ x :=
  Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩

lemma term4_le (N A Q' T Lg Qc : ℝ) (s : ℕ) (hA : 1 ≤ A) (hs : 1 ≤ s) (hQ' : 1 / 2 ≤ Q')
    (hT : 1 ≤ T) (hQ : Q' ^ 2 * s * T ≤ N / A ^ 16) (hc : Qc ≤ 2 * Q') (_hc0 : 0 ≤ Qc)
    (hLg : 0 ≤ Lg) (hN : 0 < N) :
    Qc * ((Real.sqrt s + s) * (2 * Q') * Lg) ≤ 8 * Lg * (N / A) := by
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hss : Real.sqrt s ≤ s := sqrt_le_self_of_one_le hs1
  have hA16 : A ≤ A ^ 16 := le_self_pow₀ hA (by norm_num)
  have h1 : N / A ^ 16 ≤ N / A := div_le_div_of_nonneg_left hN.le (by positivity) hA16
  have h2 : Q' ^ 2 * s ≤ N / A := by
    have : Q' ^ 2 * s ≤ Q' ^ 2 * s * T := le_mul_of_one_le_right (by positivity) hT
    linarith
  calc Qc * ((Real.sqrt s + s) * (2 * Q') * Lg) ≤ (2 * Q') * ((s + s) * (2 * Q') * Lg) := by
        gcongr
    _ = 8 * Lg * (Q' ^ 2 * s) := by ring
    _ ≤ 8 * Lg * (N / A) := by gcongr

lemma term2_le (Cpv M N A Q' β : ℝ) (s u0 : ℕ) (Qc : ℝ) (hCpv : 0 ≤ Cpv) (hM : 0 ≤ M)
    (hA : 1 ≤ A) (hs : 1 ≤ s) (hQ' : 1 / 2 ≤ Q') (hN : 0 < N)
    (hQ : Q' ^ 2 * s * (1 + N * |β|) ≤ N / A ^ 16) (hc : Qc ≤ 2 * Q') (_hc0 : 0 ≤ Qc)
    (hu1 : 1 ≤ u0) (hu0 : (u0 : ℝ) ≤ A ^ 4) (hLg : 1 ≤ Real.log (4 * N)) :
    Qc * Real.sqrt s * ENPb Cpv M N β Q' s u0
      ≤ 8 * Cpv * (2 + 4 * M + 4 * Real.pi) * Real.log (4 * N) ^ 3 * (N / A) := by
  set Lg := Real.log (4 * N)
  set T := 1 + N * |β|
  have hT : 1 ≤ T := by have := abs_nonneg β; have : 0 ≤ N * |β| := by positivity
                        linarith
  have hu1r : (1 : ℝ) ≤ u0 := by exact_mod_cast hu1
  have hu2 : ((u0 ^ 2 : ℕ) : ℝ) = (u0 : ℝ) ^ 2 := by push_cast; ring
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hA16 : A ^ 8 * A ≤ A ^ 16 := by
    rw [← pow_succ]; exact pow_le_pow_right₀ hA (by norm_num)
  -- the factors
  have f1 : (u0 : ℝ) * 1 + ((u0 ^ 2 : ℕ) : ℝ) * Lg ≤ 2 * A ^ 8 * Lg := by
    rw [hu2]
    have : (u0 : ℝ) ≤ (u0 : ℝ) ^ 2 := by nlinarith
    have h8 : (u0 : ℝ) ^ 2 ≤ A ^ 8 := by
      calc (u0 : ℝ) ^ 2 ≤ (A ^ 4) ^ 2 := by gcongr
        _ = A ^ 8 := by ring
    nlinarith
  have f2 : Lg * (1 + 4 * M + 4 * Real.pi * N * |β|) + Lg ≤ Lg * (2 + 4 * M + 4 * Real.pi) * T := by
    have : 2 + 4 * M + 4 * Real.pi * N * |β| ≤ (2 + 4 * M + 4 * Real.pi) * T := by
      have h0 : 0 ≤ N * |β| := by positivity
      have hp := Real.pi_pos
      nlinarith
    nlinarith
  have f3 : Qc * Real.sqrt s * Real.sqrt (2 * Q' * s) ≤ 4 * (Q' ^ 2 * s) := by
    have e : Real.sqrt (2 * Q' * s) = Real.sqrt (2 * Q') * Real.sqrt s := Real.sqrt_mul (by linarith) _
    have hsq : Real.sqrt s * Real.sqrt s = s := Real.mul_self_sqrt (by positivity)
    have h2q : Real.sqrt (2 * Q') ≤ 2 * Q' := sqrt_le_self_of_one_le (by linarith)
    rw [e]
    calc Qc * Real.sqrt s * (Real.sqrt (2 * Q') * Real.sqrt s)
        = Qc * Real.sqrt (2 * Q') * (Real.sqrt s * Real.sqrt s) := by ring
      _ ≤ (2 * Q') * (2 * Q') * s := by rw [hsq]; gcongr
      _ = 4 * (Q' ^ 2 * s) := by ring
  unfold ENPb
  have hLg0 : 0 ≤ Lg := by linarith
  calc Qc * Real.sqrt s * (((u0 : ℝ) * 1 + ((u0 ^ 2 : ℕ) : ℝ) * Lg) *
        (Cpv * Real.sqrt (2 * Q' * s) * Lg *
          (Lg * (1 + 4 * M + 4 * Real.pi * N * |β|) + Lg)))
      = (Qc * Real.sqrt s * Real.sqrt (2 * Q' * s)) * ((u0 : ℝ) * 1 + ((u0 ^ 2 : ℕ) : ℝ) * Lg)
          * (Cpv * Lg) * (Lg * (1 + 4 * M + 4 * Real.pi * N * |β|) + Lg) := by ring
    _ ≤ (4 * (Q' ^ 2 * s)) * (2 * A ^ 8 * Lg) * (Cpv * Lg) * (Lg * (2 + 4 * M + 4 * Real.pi) * T) := by
        gcongr
    _ = 8 * Cpv * (2 + 4 * M + 4 * Real.pi) * Lg ^ 3 * (A ^ 8 * (Q' ^ 2 * s * T)) := by ring
    _ ≤ 8 * Cpv * (2 + 4 * M + 4 * Real.pi) * Lg ^ 3 * (N / A) := by
        gcongr
        calc A ^ 8 * (Q' ^ 2 * s * T) ≤ A ^ 8 * (N / A ^ 16) := by gcongr
          _ ≤ N / A := by
            rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith [hN.le]

lemma sqrt_div_totient_le (s : ℕ) (hs : 1 ≤ s) :
    Real.sqrt s / s.totient ≤ (s.divisors.card : ℝ) / Real.sqrt s := by
  have hK := K1 s
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  have hφ : (0 : ℝ) < s.totient := by exact_mod_cast Nat.totient_pos.2 hs
  have hsq : 0 < Real.sqrt s := Real.sqrt_pos.2 hs0
  rw [div_le_div_iff₀ hφ hsq, ← sq, Real.sq_sqrt hs0.le]
  linarith

lemma s_div_totient_le (s : ℕ) (hs : 1 ≤ s) :
    (s : ℝ) / s.totient ≤ (s.divisors.card : ℝ) := by
  have hφ : (0 : ℝ) < s.totient := by exact_mod_cast Nat.totient_pos.2 hs
  rw [div_le_iff₀ hφ]; linarith [K1 s]

lemma term1_le (M N A β Sq Sinv : ℝ) (s u0 : ℕ) (hM : 0 ≤ M) (hA : 1 ≤ A) (hs : 1 ≤ s)
    (hN : 1 ≤ N) (hA9 : A ^ 9 ≤ N) (hu1 : 1 ≤ u0) (hu0 : (u0 : ℝ) ≤ A ^ 4)
    (hLg : 1 ≤ Real.log (4 * N)) (hSq : Sq ≤ Sinv) (hSq0 : 0 ≤ Sq) :
    Real.sqrt s / s.totient * Sq * EPb M N β s u0
      ≤ 16 * (2 + 4 * M) * Sinv * (s.divisors.card : ℝ) ^ 2 * Real.log (4 * N) ^ 3 *
          (N / Real.sqrt (s * (1 + N * |β|)) + N / A) := by
  set Lg := Real.log (4 * N) with hLgd
  set T := 1 + N * |β| with hTd
  set τ := (s.divisors.card : ℝ) with hτd
  have hT : 1 ≤ T := by have : 0 ≤ N * |β| := by positivity
                        linarith
  have hu1r : (1 : ℝ) ≤ u0 := by exact_mod_cast hu1
  have hu2 : ((u0 ^ 2 : ℕ) : ℝ) = (u0 : ℝ) ^ 2 := by push_cast; ring
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  have hτ1 : 1 ≤ τ := by
    rw [hτd]; exact_mod_cast Finset.card_pos.2 ⟨1, Nat.mem_divisors.2 ⟨one_dvd s, by omega⟩⟩
  have h8 : (u0 : ℝ) ^ 2 ≤ A ^ 8 := by
    calc (u0 : ℝ) ^ 2 ≤ (A ^ 4) ^ 2 := by gcongr
      _ = A ^ 8 := by ring
  have hA8N : A ^ 8 ≤ N := le_trans (pow_le_pow_right₀ hA (by norm_num)) hA9
  have hlog2 : 1 + Real.log ((u0 ^ 2 : ℕ) : ℝ) ≤ 2 * Lg := by
    rw [hu2]
    have : Real.log ((u0 : ℝ) ^ 2) ≤ Lg :=
      Real.log_le_log (by positivity) (by linarith)
    linarith
  have hlog1 : 1 + Real.log u0 ≤ 2 * Lg := by
    have : Real.log u0 ≤ Lg := Real.log_le_log (by positivity) (by nlinarith)
    linarith
  set J := 4 * N / T * (2 * Lg) + A ^ 8 with hJ
  have hJ1 : 4 * N / T * (1 + Real.log u0) + u0 ≤ J := by
    have : (u0 : ℝ) ≤ A ^ 8 := by nlinarith
    have : 4 * N / T * (1 + Real.log u0) ≤ 4 * N / T * (2 * Lg) :=
      mul_le_mul_of_nonneg_left hlog1 (by positivity)
    linarith
  have hJ2 : 4 * N / T * (1 + Real.log ((u0 ^ 2 : ℕ) : ℝ)) + ((u0 ^ 2 : ℕ) : ℝ) ≤ J := by
    rw [hu2] at hlog2 ⊢
    have : 4 * N / T * (1 + Real.log ((u0 : ℝ) ^ 2)) ≤ 4 * N / T * (2 * Lg) :=
      mul_le_mul_of_nonneg_left hlog2 (by positivity)
    linarith
  have hV0 : Lg * (1 + 4 * M) + Lg = Lg * (2 + 4 * M) := by ring
  have hEP : EPb M N β s u0 ≤ 2 * Lg * (Lg * (2 + 4 * M)) * τ * J := by
    unfold EPb
    rw [← hLgd, ← hTd, hV0]
    have hc : 0 ≤ Lg * (2 + 4 * M) * τ := by positivity
    have e1 := mul_le_mul_of_nonneg_left hJ1 hc
    have e2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hJ2 hc) (by linarith : 0 ≤ Lg)
    have : Lg * (2 + 4 * M) * τ * J ≤ Lg * (Lg * (2 + 4 * M) * τ * J) := by
      have : 0 ≤ Lg * (2 + 4 * M) * τ * J := by positivity
      nlinarith
    nlinarith
  have hW : Real.sqrt s / s.totient ≤ τ / Real.sqrt s := sqrt_div_totient_le s hs
  have hsq0 : 0 < Real.sqrt s := Real.sqrt_pos.2 hs0
  have hJs : J / Real.sqrt s ≤ 8 * Lg * (N / Real.sqrt (s * T) + N / A) := by
    rw [hJ, add_div]
    have hsT : Real.sqrt (s * T) ≤ Real.sqrt s * T := by
      rw [Real.sqrt_mul hs0.le]
      exact mul_le_mul_of_nonneg_left (sqrt_le_self_of_one_le hT) hsq0.le
    have a1 : 4 * N / T * (2 * Lg) / Real.sqrt s ≤ 8 * Lg * (N / Real.sqrt (s * T)) := by
      have hpos : 0 < Real.sqrt (s * T) := Real.sqrt_pos.2 (by positivity)
      rw [div_le_iff₀ hsq0]
      have key : N / T ≤ N / Real.sqrt (s * T) * Real.sqrt s := by
        rw [div_le_iff₀ (by positivity : (0:ℝ) < T), div_mul_eq_mul_div, div_mul_eq_mul_div,
          le_div_iff₀ hpos]
        have := mul_le_mul_of_nonneg_left hsT (by linarith : (0:ℝ) ≤ N)
        linarith
      have : 4 * N / T * (2 * Lg) = 8 * Lg * (N / T) := by ring
      rw [this, mul_assoc (8 * Lg)]
      exact mul_le_mul_of_nonneg_left key (by positivity)
    have a2 : A ^ 8 / Real.sqrt s ≤ N / A := by
      have : Real.sqrt s ≥ 1 := by rw [ge_iff_le, Real.one_le_sqrt]; exact_mod_cast hs
      rw [div_le_div_iff₀ hsq0 (by positivity)]
      have : A ^ 8 * A ≤ N := by rw [← pow_succ]; exact hA9
      nlinarith
    have : 0 ≤ N / A := by positivity
    nlinarith
  have hSinv : 0 ≤ Sinv := hSq0.trans hSq
  calc Real.sqrt s / s.totient * Sq * EPb M N β s u0
      ≤ (τ / Real.sqrt s) * Sinv * (2 * Lg * (Lg * (2 + 4 * M)) * τ * J) := by
        have hEP0 : 0 ≤ EPb M N β s u0 := by
          unfold EPb; have := Real.log_nonneg (by linarith : (1:ℝ) ≤ u0)
          have : 0 ≤ Real.log ((u0 ^ 2 : ℕ) : ℝ) := Real.log_nonneg (by rw [hu2]; nlinarith)
          positivity
        gcongr
    _ = 2 * (2 + 4 * M) * Sinv * τ ^ 2 * Lg ^ 2 * (J / Real.sqrt s) := by ring
    _ ≤ 2 * (2 + 4 * M) * Sinv * τ ^ 2 * Lg ^ 2 * (8 * Lg * (N / Real.sqrt (s * T) + N / A)) := by
        gcongr
    _ = 16 * (2 + 4 * M) * Sinv * τ ^ 2 * Lg ^ 3 * (N / Real.sqrt (s * T) + N / A) := by ring

lemma natLog_le_two_log (n : ℕ) : ((Nat.log 2 n : ℕ) : ℝ) ≤ 2 * Real.log n := by
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · simp [h0]
  have hpow : ((2 ^ Nat.log 2 n : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.pow_log_le_self 2 h0.ne'
  have h1 : Real.log ((2 ^ Nat.log 2 n : ℕ) : ℝ) ≤ Real.log n :=
    Real.log_le_log (by positivity) hpow
  push_cast at h1
  rw [Real.log_pow] at h1
  have h2 := Real.log_two_gt_d9
  have : (0 : ℝ) ≤ Nat.log 2 n := by positivity
  nlinarith

lemma t3_c2 (W C T T1 τ Lg A N K' u0 sv : ℝ) (hW : 0 ≤ W) (hC : 0 ≤ C) (hT : 0 < T)
    (hτ : 0 ≤ τ) (hA : 1 ≤ A) (hN : 0 ≤ N) (hsv : 0 < sv) (hK0 : 0 ≤ K')
    (hWs : W * Real.sqrt sv ≤ τ) (hT1 : Real.sqrt T1 ≤ Real.sqrt (8 * Real.pi) * A * Real.sqrt T)
    (hNu : Real.sqrt (N / u0) * Real.sqrt (2 * N) ≤ 2 * N / A ^ 2) (hK : K' ≤ 3 * Lg) :
    W * (C / Real.sqrt T) * (8 * K' * Real.sqrt (sv * T1) * Real.sqrt (N / u0) * Real.sqrt (2 * N))
      ≤ 48 * Real.sqrt (8 * Real.pi) * C * τ * Lg * (N / A) := by
  have hsT : 0 < Real.sqrt T := Real.sqrt_pos.2 hT
  have hr : Real.sqrt T1 / Real.sqrt T ≤ Real.sqrt (8 * Real.pi) * A := by
    rw [div_le_iff₀ hsT]; exact hT1
  have hLg : 0 ≤ Lg := by linarith
  calc W * (C / Real.sqrt T) * (8 * K' * Real.sqrt (sv * T1) * Real.sqrt (N / u0) *
        Real.sqrt (2 * N))
      = 8 * C * K' * (W * Real.sqrt sv) * (Real.sqrt T1 / Real.sqrt T) *
          (Real.sqrt (N / u0) * Real.sqrt (2 * N)) := by
        rw [Real.sqrt_mul hsv.le]; ring
    _ ≤ 8 * C * (3 * Lg) * τ * (Real.sqrt (8 * Real.pi) * A) * (2 * N / A ^ 2) := by
        gcongr
    _ = 48 * Real.sqrt (8 * Real.pi) * C * τ * Lg * (N / A ^ 2 * A) := by ring
    _ ≤ 48 * Real.sqrt (8 * Real.pi) * C * τ * Lg * (N / A) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith

lemma t3_c3 (W C T T1 τ A N R0 Q' sv : ℝ) (hW : 0 ≤ W) (hC : 0 ≤ C) (hT : 0 < T)
    (hτ : 0 ≤ τ) (hA : 1 ≤ A) (hN : 0 < N) (hsv : 0 < sv) (hR0 : 0 ≤ R0) (hR : R0 ≤ 2 * Q')
    (hWs : W * sv ≤ τ * Real.sqrt sv) (hT1 : T1 ≤ 8 * Real.pi * A ^ 2 * T) (hT10 : 0 ≤ T1)
    (hQ : Q' * Real.sqrt sv * Real.sqrt T ≤ Real.sqrt N / A ^ 8) :
    W * (C / Real.sqrt T) * (8 * R0 * (sv * T1) * Real.sqrt (2 * N))
      ≤ 128 * Real.pi * Real.sqrt 2 * C * τ * (N / A) := by
  have hsT : 0 < Real.sqrt T := Real.sqrt_pos.2 hT
  have hr : T1 / Real.sqrt T ≤ 8 * Real.pi * A ^ 2 * Real.sqrt T := by
    rw [div_le_iff₀ hsT, mul_assoc, Real.mul_self_sqrt hT.le]; exact hT1
  have hsN : Real.sqrt (2 * N) = Real.sqrt 2 * Real.sqrt N := Real.sqrt_mul (by norm_num) _
  have hNN : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hN.le
  have hQ0 : 0 ≤ Q' := by
    have : 0 ≤ R0 := hR0; linarith
  calc W * (C / Real.sqrt T) * (8 * R0 * (sv * T1) * Real.sqrt (2 * N))
      = 8 * C * R0 * (W * sv) * (T1 / Real.sqrt T) * Real.sqrt (2 * N) := by ring
    _ ≤ 8 * C * (2 * Q') * (τ * Real.sqrt sv) * (8 * Real.pi * A ^ 2 * Real.sqrt T) *
          Real.sqrt (2 * N) := by gcongr
    _ = 128 * Real.pi * Real.sqrt 2 * C * τ * A ^ 2 * (Q' * Real.sqrt sv * Real.sqrt T) *
          Real.sqrt N := by rw [hsN]; ring
    _ ≤ 128 * Real.pi * Real.sqrt 2 * C * τ * A ^ 2 * (Real.sqrt N / A ^ 8) * Real.sqrt N := by
        gcongr
    _ = 128 * Real.pi * Real.sqrt 2 * C * τ * (A ^ 2 * (Real.sqrt N * Real.sqrt N) / A ^ 8) := by
        ring
    _ = 128 * Real.pi * Real.sqrt 2 * C * τ * (N / A ^ 6) := by
        rw [hNN]; congr 1; field_simp
    _ ≤ 128 * Real.pi * Real.sqrt 2 * C * τ * (N / A) := by
        gcongr
        exact le_self_pow₀ hA (by norm_num)

lemma t3_c4 (W CA N A Qc sv φs : ℝ) (hCA : 0 ≤ CA) (hN : 2 ≤ N) (hA : 1 ≤ A) (hAN : A ≤ N)
    (hsv : 1 ≤ sv) (hsv4 : sv ≤ 4 * N) (hφ : 0 < φs) (hW : W = Real.sqrt sv / φs)
    (hQc0 : 0 ≤ Qc) (hQc : Qc ≤ 4 * N) :
    W * (Qc * φs * (CA * N ^ (-(6 : ℝ)) * I2 * (2 * N) / (2 * Real.pi)))
      ≤ 16 * CA * I2 * (N / A) := by
  have hI2 := I2_nonneg
  have hN0 : 0 < N := by linarith
  have hpi := Real.pi_pos
  have hN6 : N ^ (-(6 : ℝ)) = 1 / N ^ 6 := by
    rw [Real.rpow_neg hN0.le, one_div]; norm_cast
  have e : W * (Qc * φs * (CA * N ^ (-(6 : ℝ)) * I2 * (2 * N) / (2 * Real.pi)))
      = Real.sqrt sv * Qc * CA * I2 / (Real.pi * N ^ 5) := by
    rw [hW, hN6]; field_simp
  rw [e, div_le_iff₀ (by positivity)]
  have hss : Real.sqrt sv ≤ 4 * N := (sqrt_le_self_of_one_le hsv).trans hsv4
  have hpi1 : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
  have hNA : 1 ≤ N / A := by rw [le_div_iff₀ (by linarith)]; linarith
  have hN25 : N ^ 2 ≤ N ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h1 : 1 ≤ (N / A) * Real.pi := by nlinarith
  have hN5 : N ^ 2 ≤ (N / A) * Real.pi * N ^ 5 := by
    have : N ^ 5 ≤ (N / A) * Real.pi * N ^ 5 := le_mul_of_one_le_left (by positivity) h1
    linarith
  have hc : 0 ≤ CA * I2 := by positivity
  calc Real.sqrt sv * Qc * CA * I2 ≤ (4 * N) * (4 * N) * CA * I2 := by gcongr
    _ = 16 * N ^ 2 * (CA * I2) := by ring
    _ ≤ 16 * ((N / A) * Real.pi * N ^ 5) * (CA * I2) := by gcongr
    _ = 16 * CA * I2 * (N / A) * (Real.pi * N ^ 5) := by ring

lemma t3_sizes (N A Q' T : ℝ) (s : ℕ) (hA : 1 ≤ A) (hN : 2 ≤ N) (hs : 1 ≤ s) (hQ' : 1 / 2 ≤ Q')
    (hT : 1 ≤ T) (hQ : Q' ^ 2 * s * T ≤ N / A ^ 16) :
    2 * Q' ≤ 4 * N ∧ (s : ℝ) ≤ 4 * N ∧ Q' * Real.sqrt s * Real.sqrt T ≤ Real.sqrt N / A ^ 8 := by
  have hN0 : 0 < N := by linarith
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hQsT : Q' ^ 2 * s * T ≤ N := hQ.trans (div_le_self hN0.le (one_le_pow₀ hA))
  have h14 : (1 / 4 : ℝ) ≤ Q' ^ 2 := by nlinarith
  have hsT1 : (1 : ℝ) ≤ s * T := one_le_mul_of_one_le_of_one_le hs1 hT
  refine ⟨?_, ?_, ?_⟩
  · have : Q' ^ 2 ≤ Q' ^ 2 * s * T := by
      rw [mul_assoc]; exact le_mul_of_one_le_right (by positivity) hsT1
    nlinarith
  · have h1 : (1 / 4) * (s : ℝ) ≤ Q' ^ 2 * s := mul_le_mul_of_nonneg_right h14 hs0.le
    have h2 : Q' ^ 2 * (s : ℝ) ≤ Q' ^ 2 * s * T := le_mul_of_one_le_right (by positivity) hT
    linarith
  · have hQ0 : 0 ≤ Q' := by linarith
    have e1 : Q' * Real.sqrt s * Real.sqrt T = Real.sqrt (Q' ^ 2 * s * T) := by
      rw [Real.sqrt_mul (by positivity) T, Real.sqrt_mul (by positivity) s,
        Real.sqrt_sq hQ0]
    have e2 : Real.sqrt N / A ^ 8 = Real.sqrt (N / A ^ 16) := by
      rw [Real.sqrt_div' _ (by positivity), show (A ^ 16 : ℝ) = (A ^ 8) ^ 2 by ring,
        Real.sqrt_sq (by positivity)]
    rw [e1, e2]
    exact Real.sqrt_le_sqrt hQ

lemma t3_sum3 (x1 x2 x3 C τ Lg P1 P2 : ℝ) (hC : 0 ≤ C) (hτ : 0 ≤ τ) (hLg : 1 ≤ Lg)
    (hP1 : 0 ≤ P1) (hP2 : 0 ≤ P2) (h1 : x1 ≤ 4 * C * τ * P1)
    (h2 : x2 ≤ 48 * Real.sqrt (8 * Real.pi) * C * τ * Lg * P2)
    (h3 : x3 ≤ 128 * Real.pi * Real.sqrt 2 * C * τ * P2) :
    x1 + x2 + x3 ≤ C * τ * Lg * (4 + 48 * Real.sqrt (8 * Real.pi) + 128 * Real.pi * Real.sqrt 2) *
      (P1 + P2) := by
  set Q := C * τ * (P1 + P2) with hQ
  have hQ0 : 0 ≤ Q := by positivity
  have hp := Real.pi_pos
  have hs8 : 0 ≤ Real.sqrt (8 * Real.pi) := Real.sqrt_nonneg _
  have hs2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  have e1 : 4 * C * τ * P1 ≤ 4 * Lg * Q := by
    have : C * τ * P1 ≤ Q := by rw [hQ]; nlinarith [mul_nonneg hC hτ]
    nlinarith
  have e2 : 48 * Real.sqrt (8 * Real.pi) * C * τ * Lg * P2 ≤ 48 * Real.sqrt (8 * Real.pi) * Lg * Q := by
    have : C * τ * P2 ≤ Q := by rw [hQ]; nlinarith [mul_nonneg hC hτ]
    have h0 : 0 ≤ 48 * Real.sqrt (8 * Real.pi) * Lg := by positivity
    nlinarith
  have e3 : 128 * Real.pi * Real.sqrt 2 * C * τ * P2 ≤ 128 * Real.pi * Real.sqrt 2 * Lg * Q := by
    have : C * τ * P2 ≤ Q := by rw [hQ]; nlinarith [mul_nonneg hC hτ]
    have h0 : 0 ≤ 128 * Real.pi * Real.sqrt 2 := by positivity
    have : C * τ * P2 ≤ Lg * Q := by nlinarith
    nlinarith
  have : C * τ * Lg * (4 + 48 * Real.sqrt (8 * Real.pi) + 128 * Real.pi * Real.sqrt 2) * (P1 + P2)
      = 4 * Lg * Q + 48 * Real.sqrt (8 * Real.pi) * Lg * Q + 128 * Real.pi * Real.sqrt 2 * Lg * Q := by
    rw [hQ]; ring
  linarith

lemma t3_assemble (I' Lg Cτ Z c c' Xb Wt C τ K3 P1 P2 CA : ℝ) (hI'0 : 0 ≤ I') (hI : I' ≤ 3 * Lg)
    (hLg : 1 ≤ Lg) (hCτ : 0 ≤ Cτ) (hZ : 0 ≤ Z) (hc0 : 0 ≤ c) (hcc : c ≤ c') (hC : 0 ≤ C)
    (hτ : 0 ≤ τ) (hK3 : 0 ≤ K3) (hP1 : 0 ≤ P1) (hP2 : 0 ≤ P2) (hCA : 0 ≤ CA)
    (hX : Xb ≤ C * τ * Lg * K3 * (P1 + P2)) (hW : Wt ≤ 16 * CA * I2 * P2) :
    I' ^ 2 * (Cτ * Z * Lg) * (c * Xb + Wt)
      ≤ 9 * Cτ * Z * Lg ^ 4 * (c' * C * τ * K3 + 16 * CA * I2) * (P1 + P2) := by
  have hI2 := I2_nonneg
  have hLg0 : 0 ≤ Lg := by linarith
  have hX' : c * Xb ≤ c' * (C * τ * Lg * K3 * (P1 + P2)) :=
    (mul_le_mul_of_nonneg_left hX hc0).trans
      (mul_le_mul_of_nonneg_right hcc (by positivity))
  have hW' : Wt ≤ 16 * CA * I2 * Lg * (P1 + P2) := by
    have : 16 * CA * I2 * P2 ≤ 16 * CA * I2 * Lg * (P1 + P2) := by
      have h0 : 0 ≤ 16 * CA * I2 := by positivity
      have : P2 ≤ Lg * (P1 + P2) := by nlinarith
      nlinarith
    linarith
  have hsum : c * Xb + Wt ≤ Lg * ((c' * C * τ * K3 + 16 * CA * I2) * (P1 + P2)) := by
    have : c' * (C * τ * Lg * K3 * (P1 + P2)) + 16 * CA * I2 * Lg * (P1 + P2)
        = Lg * ((c' * C * τ * K3 + 16 * CA * I2) * (P1 + P2)) := by ring
    linarith
  have hI2' : I' ^ 2 ≤ 9 * Lg ^ 2 := by nlinarith
  have hB : 0 ≤ (c' * C * τ * K3 + 16 * CA * I2) * (P1 + P2) := by
    have : 0 ≤ c' := hc0.trans hcc
    positivity
  calc I' ^ 2 * (Cτ * Z * Lg) * (c * Xb + Wt)
      ≤ (9 * Lg ^ 2) * (Cτ * Z * Lg) * (Lg * ((c' * C * τ * K3 + 16 * CA * I2) * (P1 + P2))) := by
        have h1 : 0 ≤ Cτ * Z * Lg := by positivity
        have h0 : 0 ≤ c * Xb + Wt ∨ c * Xb + Wt < 0 := le_or_gt 0 _
        rcases h0 with h0 | h0
        · exact mul_le_mul (mul_le_mul_of_nonneg_right hI2' h1) hsum h0 (by positivity)
        · have : I' ^ 2 * (Cτ * Z * Lg) * (c * Xb + Wt) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (by positivity) h0.le
          exact this.trans (by positivity)
    _ = 9 * Cτ * Z * Lg ^ 4 * (c' * C * τ * K3 + 16 * CA * I2) * (P1 + P2) := by ring

lemma term3_le (C CK2 CLS CA Cτ Z ε1 N A Q' β : ℝ) (s u0 : ℕ) (Qs : Finset ℕ)
    (hC : 0 ≤ C) (hCK2 : 0 ≤ CK2) (hCLS : 0 ≤ CLS) (hCA : 0 ≤ CA) (hCτ : 0 ≤ Cτ) (hZ : 1 ≤ Z)
    (hZQ : (2 * Q') ^ ε1 ≤ Z) (hA : 1 ≤ A) (hA9 : A ^ 9 ≤ N) (hN : 2 ≤ N) (hs : 1 ≤ s)
    (hQ' : 1 / 2 ≤ Q') (hQ : Q' ^ 2 * s * (1 + N * |β|) ≤ N / A ^ 16)
    (hcard : (Qs.card : ℝ) ≤ 2 * Q') (hu0 : A ^ 4 / 2 ≤ u0) (hLg : 1 ≤ Real.log (4 * N)) :
    Real.sqrt s / s.totient * TIIb CLS CK2 ε1 (Cτ * Z) (C * (1 + N * |β|) ^ (-(1 / 2 : ℝ)))
        (CA * N ^ (-(6 : ℝ))) (A ^ 2 * (1 + 8 * Real.pi * N * |β|)) N Q' s u0 Qs
      ≤ 9 * Cτ * Z * Real.log (4 * N) ^ 4 *
          (C / (2 * Real.pi) * CK2 * CLS * Z * (s.divisors.card : ℝ) *
              (4 + 48 * Real.sqrt (8 * Real.pi) + 128 * Real.pi * Real.sqrt 2) + 16 * CA * I2) *
          (N / Real.sqrt (s * (1 + N * |β|)) + N / A) := by
  have hpi := Real.pi_pos
  have hN0 : 0 < N := by linarith
  have hβN : 0 ≤ N * |β| := by positivity
  have hT : 1 ≤ 1 + N * |β| := by linarith
  have hT0 : 0 < 1 + N * |β| := by linarith
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hφ : (0 : ℝ) < s.totient := by exact_mod_cast Nat.totient_pos.2 hs
  have hτ0 : (0 : ℝ) ≤ s.divisors.card := by positivity
  have hsq0 : 0 < Real.sqrt s := Real.sqrt_pos.2 hs0
  have hsqT : 0 < Real.sqrt (1 + N * |β|) := Real.sqrt_pos.2 hT0
  have hLg0 : 0 ≤ Real.log (4 * N) := by linarith
  obtain ⟨h2Q, hs4, hQsq⟩ := t3_sizes N A Q' (1 + N * |β|) s hA hN hs hQ' hT hQ
  have hAN : A ≤ N := (le_self_pow₀ hA (by norm_num : (9 : ℕ) ≠ 0)).trans hA9
  -- `W = √s/φ(s)`
  have hWτ : Real.sqrt s / s.totient ≤ (s.divisors.card : ℝ) / Real.sqrt s :=
    sqrt_div_totient_le s hs
  have hWs : Real.sqrt s / s.totient * s ≤ (s.divisors.card : ℝ) * Real.sqrt s := by
    have h := s_div_totient_le s hs
    have : Real.sqrt s / s.totient * s = (s : ℝ) / s.totient * Real.sqrt s := by
      field_simp
    rw [this]; exact mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg _)
  have hWss : Real.sqrt s / s.totient * Real.sqrt s ≤ (s.divisors.card : ℝ) := by
    have : Real.sqrt s / s.totient * Real.sqrt s * Real.sqrt s = Real.sqrt s / s.totient * s := by
      rw [mul_assoc, Real.mul_self_sqrt hs0.le]
    have h := hWs
    rw [← this] at h
    exact le_of_mul_le_mul_right (by linarith) hsq0
  have hC1 : C * (1 + N * |β|) ^ (-(1 / 2 : ℝ)) = C / Real.sqrt (1 + N * |β|) := by
    rw [rpow_neg_half_eq hT0, div_eq_mul_inv]
  set T1 := A ^ 2 * (1 + 8 * Real.pi * N * |β|) with hT1d
  have hT1T : T1 ≤ 8 * Real.pi * A ^ 2 * (1 + N * |β|) := by
    have h8 : (1 : ℝ) ≤ 8 * Real.pi := by linarith [Real.pi_gt_three]
    have : 1 + 8 * Real.pi * N * |β| ≤ 8 * Real.pi * (1 + N * |β|) := by nlinarith
    calc A ^ 2 * (1 + 8 * Real.pi * N * |β|) ≤ A ^ 2 * (8 * Real.pi * (1 + N * |β|)) := by gcongr
      _ = _ := by ring
  have hT10 : 0 ≤ T1 := by positivity
  have hsT1 : Real.sqrt T1 ≤ Real.sqrt (8 * Real.pi) * A * Real.sqrt (1 + N * |β|) := by
    calc Real.sqrt T1 ≤ Real.sqrt (8 * Real.pi * A ^ 2 * (1 + N * |β|)) := Real.sqrt_le_sqrt hT1T
      _ = Real.sqrt (8 * Real.pi) * A * Real.sqrt (1 + N * |β|) := by
          rw [Real.sqrt_mul (show (0:ℝ) ≤ 8 * Real.pi * A ^ 2 by positivity),
            Real.sqrt_mul (show (0:ℝ) ≤ 8 * Real.pi by positivity) (A ^ 2),
            Real.sqrt_sq (by linarith : (0:ℝ) ≤ A)]
  have hu0pos : 0 < (u0 : ℝ) := lt_of_lt_of_le (by positivity) hu0
  have hNu : Real.sqrt (N / u0) * Real.sqrt (2 * N) ≤ 2 * N / A ^ 2 := by
    rw [← Real.sqrt_mul (by positivity), Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [div_pow, show (2 * N) ^ 2 = 4 * N ^ 2 by ring, show (A ^ 2) ^ 2 = A ^ 4 by ring,
      div_mul_eq_mul_div, div_le_div_iff₀ hu0pos (by positivity)]
    nlinarith [sq_nonneg N]
  -- counts
  have hI : ((Nat.log 2 ⌊2 * N⌋₊ + 1 : ℕ) : ℝ) ≤ 3 * Real.log (4 * N) := by
    push_cast
    have h1 := natLog_le_two_log ⌊2 * N⌋₊
    have h2 : Real.log (⌊2 * N⌋₊ : ℝ) ≤ Real.log (4 * N) := by
      rcases Nat.eq_zero_or_pos ⌊2 * N⌋₊ with h0 | h0
      · rw [h0]; simp; linarith
      · exact Real.log_le_log (by exact_mod_cast h0)
          ((Nat.floor_le (by linarith)).trans (by linarith))
    linarith
  have hK : ((Nat.log 2 ⌊2 * Q'⌋₊ : ℕ) : ℝ) + 1 ≤ 3 * Real.log (4 * N) := by
    have h1 := natLog_le_two_log ⌊2 * Q'⌋₊
    have h2 : Real.log (⌊2 * Q'⌋₊ : ℝ) ≤ Real.log (4 * N) := by
      rcases Nat.eq_zero_or_pos ⌊2 * Q'⌋₊ with h0 | h0
      · rw [h0]; simp; linarith
      · exact Real.log_le_log (by exact_mod_cast h0)
          ((Nat.floor_le (by linarith)).trans h2Q)
    linarith
  have hR0 : ((⌊2 * Q'⌋₊ : ℕ) : ℝ) ≤ 2 * Q' := Nat.floor_le (by linarith)
  -- the three pieces of the main term
  set W := Real.sqrt s / s.totient with hWd
  set τ := (s.divisors.card : ℝ) with hτd
  set Lg := Real.log (4 * N) with hLgd
  set P1 := N / Real.sqrt (s * (1 + N * |β|)) with hP1d
  have c1 : W * (C / Real.sqrt (1 + N * |β|)) * (4 * N) ≤ 4 * C * τ * P1 := by
    rw [hP1d, Real.sqrt_mul hs0.le]
    calc W * (C / Real.sqrt (1 + N * |β|)) * (4 * N)
        ≤ τ / Real.sqrt s * (C / Real.sqrt (1 + N * |β|)) * (4 * N) := by gcongr
      _ = 4 * C * τ * (N / (Real.sqrt s * Real.sqrt (1 + N * |β|))) := by field_simp
  have c2 := t3_c2 W C (1 + N * |β|) T1 τ Lg A N (((Nat.log 2 ⌊2 * Q'⌋₊ : ℕ) : ℝ) + 1) u0 s
    (by positivity) hC hT0 hτ0 hA hN0.le hs0 (by positivity) hWss hsT1 hNu hK
  have c3 := t3_c3 W C (1 + N * |β|) T1 τ A N ((⌊2 * Q'⌋₊ : ℕ) : ℝ) Q' s (by positivity) hC hT0
    hτ0 hA hN0 hs0 (by positivity) hR0 hWs hT1T hT10 hQsq
  have c4 := t3_c4 W CA N A (Qs.card : ℝ) s s.totient hCA hN hA hAN hs1 hs4 hφ hWd
    (by positivity) (hcard.trans h2Q)
  have hP2 : 0 ≤ N / A := by positivity
  have hP1 : 0 ≤ P1 := by positivity
  have hmain : W * (C / Real.sqrt (1 + N * |β|)) *
      (4 * N + 8 * (((Nat.log 2 ⌊2 * Q'⌋₊ : ℕ) : ℝ) + 1) * Real.sqrt (s * T1) *
        Real.sqrt (N / u0) * Real.sqrt (2 * N) + 8 * ((⌊2 * Q'⌋₊ : ℕ) : ℝ) * (s * T1) *
          Real.sqrt (2 * N))
      ≤ C * τ * Lg * (4 + 48 * Real.sqrt (8 * Real.pi) + 128 * Real.pi * Real.sqrt 2) *
          (P1 + N / A) := by
    rw [mul_add, mul_add]
    exact t3_sum3 _ _ _ C τ Lg P1 (N / A) hC hτ0 hLg hP1 hP2 c1 c2 c3
  -- assembly
  unfold TIIb
  rw [hC1]
  have hZQ0 : 0 ≤ (2 * Q') ^ ε1 := Real.rpow_nonneg (by linarith) _
  have hstep : W * (((Nat.log 2 ⌊2 * N⌋₊ + 1 : ℕ) : ℝ) ^ 2 * (Cτ * Z * Lg *
        (C / Real.sqrt (1 + N * |β|) / (2 * Real.pi) * CK2 * (2 * Q') ^ ε1 * CLS *
        (4 * N + 8 * (((Nat.log 2 ⌊2 * Q'⌋₊ : ℕ) : ℝ) + 1) * Real.sqrt (s * T1) *
          Real.sqrt (N / u0) * Real.sqrt (2 * N) + 8 * ((⌊2 * Q'⌋₊ : ℕ) : ℝ) * (s * T1) *
            Real.sqrt (2 * N))
        + Qs.card * s.totient * (CA * N ^ (-(6 : ℝ)) * I2 * (2 * N) / (2 * Real.pi)))))
      = ((Nat.log 2 ⌊2 * N⌋₊ + 1 : ℕ) : ℝ) ^ 2 * (Cτ * Z * Lg) *
          (CK2 * (2 * Q') ^ ε1 * CLS / (2 * Real.pi) *
          (W * (C / Real.sqrt (1 + N * |β|)) *
          (4 * N + 8 * (((Nat.log 2 ⌊2 * Q'⌋₊ : ℕ) : ℝ) + 1) * Real.sqrt (s * T1) *
            Real.sqrt (N / u0) * Real.sqrt (2 * N) + 8 * ((⌊2 * Q'⌋₊ : ℕ) : ℝ) * (s * T1) *
              Real.sqrt (2 * N)))
          + W * (Qs.card * s.totient * (CA * N ^ (-(6 : ℝ)) * I2 * (2 * N) / (2 * Real.pi)))) := by
    ring
  rw [hstep]
  have hfin := t3_assemble (((Nat.log 2 ⌊2 * N⌋₊ + 1 : ℕ) : ℝ)) Lg Cτ Z
    (CK2 * (2 * Q') ^ ε1 * CLS / (2 * Real.pi)) (CK2 * Z * CLS / (2 * Real.pi)) _ _ C τ
    (4 + 48 * Real.sqrt (8 * Real.pi) + 128 * Real.pi * Real.sqrt 2) P1 (N / A) CA
    (by positivity) hI hLg hCτ (by linarith) (by positivity) (by gcongr) hC hτ0 (by positivity)
    hP1 hP2 hCA hmain c4
  refine hfin.trans (le_of_eq ?_)
  ring

/-- Integrability of `F̃` from its two bounds. -/
lemma integrable_of_bounds (Ft : ℝ → ℂ) (hc : Continuous Ft) (C1 C2 T1 : ℝ) (hC1 : 0 ≤ C1)
    (hC2 : 0 ≤ C2) (hT1 : 0 ≤ T1) (h1 : ∀ t, ‖Ft t‖ ≤ C1)
    (h2 : ∀ t, T1 ≤ |t| → ‖Ft t‖ ≤ C2 * (1 + |t|) ^ (-(2 : ℝ))) : Integrable Ft := by
  set K := C2 + C1 * (1 + T1) ^ 2 with hK
  refine (integrable_I2.const_mul K).mono' hc.aestronglyMeasurable
    (Filter.Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs]
  have hp : 0 < (1 + |t|) ^ (-(2 : ℝ)) := Real.rpow_pos_of_pos (by positivity) _
  by_cases ht : T1 ≤ |t|
  · calc ‖Ft t‖ ≤ C2 * (1 + |t|) ^ (-(2 : ℝ)) := h2 t ht
      _ ≤ K * (1 + |t|) ^ (-(2 : ℝ)) := by
          gcongr; rw [hK]; nlinarith [sq_nonneg (1 + T1)]
  · push Not at ht
    have h3 : 1 ≤ (1 + T1) ^ 2 * (1 + |t|) ^ (-(2 : ℝ)) := by
      rw [Real.rpow_neg (by positivity), Real.rpow_two, ← div_eq_mul_inv,
        le_div_iff₀ (by positivity), one_mul]
      have : 0 ≤ |t| := abs_nonneg t
      nlinarith
    calc ‖Ft t‖ ≤ C1 := h1 t
      _ ≤ C1 * ((1 + T1) ^ 2 * (1 + |t|) ^ (-(2 : ℝ))) := le_mul_of_one_le_right hC1 h3
      _ ≤ K * (1 + |t|) ^ (-(2 : ℝ)) := by
          rw [← mul_assoc]; gcongr; rw [hK]; linarith

end CoreLam

end DigitSums.H1.SH
