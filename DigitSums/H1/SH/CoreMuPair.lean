import DigitSums.H1.SH.CoreMuTypeII
/-!
# Core estimate of `prop:small-height` for `f = μ`: one pair `(χ, ψ)`

For fixed `q`, `g ∣ s` and a pair `(χ mod q, ψ mod s/g)`, the sum
`S = ∑_{m ≤ X/g} μ(m) χ(m) ψ_s(m) F_q(gm)` is written (`conv_sum`) as
`∑_{d ∣ (qs)^∞} λ(d) ∑_k μ(k) λ(k) F_q(gdk)`; the `d` beyond a cut cost the length of the
`k`-sum, and for the `d` below the cut Vaughan's identity (`vaughan_moebius`) splits the inner sum
into a Type I sum, bounded by `typeI_np` / `typeI_p`, and a Type II sum `TII`, kept as it is.

* `S_le_generic`: the bookkeeping, for any cut;
* `S_le_np`: nonprincipal pairs, `λ = χ* ψ_s`, cut `gd ≤ N/A⁸`;
* `S_le_p`: the principal pair, `λ = 1`, cut `d ≤ A⁴`.
-/

open Finset MeasureTheory Complex
open scoped ArithmeticFunction.Moebius

noncomputable section

namespace DigitSums.H1.SH

open DigitSums.H1.Spec (e)

namespace CoreMu

open Classical CoreLam

/-- The Type II sum of Vaughan's identity for the inner sum at `d`. -/
def TII (u0 X g d : ℕ) (F : ℕ → ℂ) (lam : ℕ → ℂ) : ℂ :=
  ∑ m ∈ Icc 1 (X / g / d), ∑ k ∈ Icc 1 (X / g / d / m),
    (aII u0 m : ℂ) * (bIIMu u0 k : ℂ) * lam m * lam k * F (g * (d * (m * k)))

lemma norm_moebius_le (n : ℕ) : ‖((μ n : ℤ) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_intCast]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one

/-- The trivial bound for an inner sum. -/
lemma inner_trivial (Y : ℕ) (lam G : ℕ → ℂ) (hlam : ∀ n, ‖lam n‖ ≤ 1) (hG : ∀ n, ‖G n‖ ≤ 1) :
    ‖∑ k ∈ Icc 1 Y, (μ k : ℂ) * lam k * G k‖ ≤ Y := by
  refine (norm_sum_le _ _).trans ?_
  calc ∑ k ∈ Icc 1 Y, ‖(μ k : ℂ) * lam k * G k‖ ≤ ∑ k ∈ Icc 1 Y, (1 : ℝ) := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [norm_mul, norm_mul]
        calc ‖(μ k : ℂ)‖ * ‖lam k‖ * ‖G k‖ ≤ 1 * 1 * 1 := by
              gcongr
              · exact norm_moebius_le k
              · exact hlam k
              · exact hG k
          _ = 1 := by ring
    _ = Y := by simp

/-- **The bookkeeping for one pair** (any cut). -/
theorem S_le_generic (P Z : ℕ) (lam : ℕ → ℂ) (hlam : ∀ m n, lam (m * n) = lam m * lam n)
    (hlam1 : ∀ n, ‖lam n‖ ≤ 1) (G : ℕ → ℂ) (hG1 : ∀ n, ‖G n‖ ≤ 1) (cut : ℕ → Prop)
    (EI Btail : ℝ) (hEI : 0 ≤ EI) (hB : 0 ≤ Btail) (T : ℕ → ℂ)
    (hin : ∀ d ∈ Icc 1 Z, cut d →
      ‖∑ k ∈ Icc 1 (Z / d), (μ k : ℂ) * lam k * G (d * k)‖ ≤ EI + ‖T d‖)
    (htail : ∀ d ∈ Icc 1 Z, ¬ cut d → ((Z / d : ℕ) : ℝ) ≤ Btail) :
    ‖∑ m ∈ Icc 1 Z, (μ m : ℂ) * (if Nat.Coprime m P then 1 else 0) * lam m * G m‖
      ≤ (((Icc 1 Z).filter (Sm P)).card : ℝ) * (EI + Btail)
        + ∑ d ∈ (Icc 1 Z).filter cut, ‖((hP P d : ℤ) : ℂ)‖ * ‖lam d‖ * ‖T d‖ := by
  rw [conv_sum P Z lam hlam G]
  refine (norm_sum_le _ _).trans ?_
  have hpt : ∀ d ∈ Icc 1 Z, ‖((hP P d : ℤ) : ℂ) * lam d *
        ∑ k ∈ Icc 1 (Z / d), (μ k : ℂ) * lam k * G (d * k)‖
      ≤ (if Sm P d then EI + Btail else 0)
        + (if cut d then ‖((hP P d : ℤ) : ℂ)‖ * ‖lam d‖ * ‖T d‖ else 0) := by
    intro d hd
    rw [norm_mul, norm_mul]
    have h1 := norm_hP_le P d
    have h2 := hlam1 d
    have hh0 : 0 ≤ ‖((hP P d : ℤ) : ℂ)‖ := norm_nonneg _
    by_cases hc : cut d
    · rw [if_pos hc]
      have := hin d hd hc
      have hT := norm_nonneg (T d)
      calc ‖((hP P d : ℤ) : ℂ)‖ * ‖lam d‖ * ‖∑ k ∈ Icc 1 (Z / d), (μ k : ℂ) * lam k * G (d * k)‖
          ≤ ‖((hP P d : ℤ) : ℂ)‖ * ‖lam d‖ * (EI + ‖T d‖) := by gcongr
        _ = ‖((hP P d : ℤ) : ℂ)‖ * ‖lam d‖ * EI + ‖((hP P d : ℤ) : ℂ)‖ * ‖lam d‖ * ‖T d‖ := by
            ring
        _ ≤ (if Sm P d then EI + Btail else 0) + ‖((hP P d : ℤ) : ℂ)‖ * ‖lam d‖ * ‖T d‖ := by
            gcongr
            split_ifs with hs
            · have : ‖((hP P d : ℤ) : ℂ)‖ * ‖lam d‖ ≤ 1 := by
                rw [if_pos hs] at h1; nlinarith [norm_nonneg (lam d)]
              nlinarith
            · rw [if_neg hs] at h1
              have : ‖((hP P d : ℤ) : ℂ)‖ = 0 := le_antisymm h1 hh0
              rw [this]; simp
    · rw [if_neg hc, add_zero]
      have := inner_trivial (Z / d) lam (fun k => G (d * k)) hlam1 (fun k => hG1 _)
      have := htail d hd hc
      split_ifs with hs
      · rw [if_pos hs] at h1
        calc ‖((hP P d : ℤ) : ℂ)‖ * ‖lam d‖ *
              ‖∑ k ∈ Icc 1 (Z / d), (μ k : ℂ) * lam k * G (d * k)‖
            ≤ 1 * 1 * Btail := by
              gcongr
              exact (inner_trivial (Z / d) lam (fun k => G (d * k)) hlam1
                (fun k => hG1 _)).trans this
          _ ≤ EI + Btail := by linarith
      · rw [if_neg hs] at h1
        have : ‖((hP P d : ℤ) : ℂ)‖ = 0 := le_antisymm h1 hh0
        rw [this]; simp
  refine (Finset.sum_le_sum hpt).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter, Finset.sum_const,
    nsmul_eq_mul]

end CoreMu

end DigitSums.H1.SH

namespace DigitSums.H1.SH

namespace CoreMu

open Classical CoreLam

lemma natdiv_le (X g d : ℕ) (hg : 1 ≤ g) (hd : 1 ≤ d) :
    ((X / g / d : ℕ) : ℝ) ≤ (X : ℝ) / ((g * d : ℕ) : ℝ) := by
  rw [Nat.div_div_eq_div_mul]
  exact Nat.cast_div_le

lemma Sm_q_of (q s d : ℕ) (h1 : Sm (q * s) d) (h2 : Nat.Coprime d s) : Sm q d := by
  intro p hp hpd
  rcases (Nat.Prime.dvd_mul hp).1 (h1 p hp hpd) with h | h
  · exact h
  · have h3 : p ∣ Nat.gcd d s := Nat.dvd_gcd hpd h
    rw [h2] at h3
    exact absurd (Nat.le_of_dvd one_pos h3) (by have := hp.two_le; omega)

lemma lamPair_mul' {q s : ℕ} (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ s)
    (m n : ℕ) : lamPair χ ψ (m * n) = lamPair χ ψ m * lamPair χ ψ n := by
  simp only [lamPair, Nat.cast_mul, map_mul]; ring

lemma norm_lamPair_le' {q s : ℕ} (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ s)
    (n : ℕ) : ‖lamPair χ ψ n‖ ≤ 1 := by
  simp only [lamPair, norm_mul]
  calc ‖χ.primitiveCharacter (n : ZMod χ.conductor)‖ * ‖ψ (n : ZMod s)‖ ≤ 1 * 1 :=
        mul_le_mul (DirichletCharacter.norm_le_one _ _) (DirichletCharacter.norm_le_one _ _)
          (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-- **A nonprincipal pair.** -/
theorem S_le_np (Cpv : ℝ) (hCpv : 0 < Cpv)
    (hT1 : ∀ (m : ℕ), 2 ≤ m → ∀ χ : DirichletCharacter ℂ m, χ ≠ 1 →
      ∀ (a b : ℝ) (g g' : ℝ → ℂ), 0 ≤ a → a ≤ b →
        (∀ x ∈ Set.Icc a b, HasDerivAt g (g' x) x) → IntervalIntegrable g' volume a b →
        ‖∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, χ (n : ZMod m) * g n‖
          ≤ Cpv * Real.sqrt m * Real.log m * (‖g b‖ + ∫ x in a..b, ‖g' x‖))
    {M : ℝ} (hM : ∀ y, |deriv Real.smoothTransition y| ≤ M)
    {Δ Lq Uq β N A : ℝ} (hΔ : 0 < Δ) (hLU : Lq + 2 * Δ ≤ Uq) (hN : 1 ≤ N) (hNL : N ≤ Lq)
    (hA : 1 < A) (F : ℕ → ℂ) (hF : ∀ n : ℕ, F n = Fw Real.smoothTransition Δ Lq Uq β n)
    {s q g : ℕ} (hs : 1 ≤ s) (hq : 1 ≤ q) (hqs : Nat.Coprime q s) (hgs : g ∣ s)
    [NeZero (s / g)] {Q' : ℝ} (hqQ : (q : ℝ) ≤ 2 * Q') (hQs4 : 2 * Q' * s ≤ 4 * N)
    (u0 : ℕ) (hu0 : 1 ≤ u0) (hu0A : (u0 : ℝ) ≤ A ^ 4) (D : ℝ)
    (hD : ∀ ℓ ∈ Icc 1 (u0 ^ 2), ‖(mmI u0 ℓ : ℂ)‖ ≤ D)
    (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ (s / g)) (hpr : ¬ (χ = 1 ∧ ψ = 1)) :
    ‖∑ m ∈ Icc 1 (⌊2 * N⌋₊ / g), (μ m : ℂ) * χ (m : ZMod q) *
        lift (Nat.div_dvd_of_dvd hgs) ψ (m : ZMod s) * F (g * m)‖
      ≤ (((Icc 1 ⌊2 * N⌋₊).filter (Sm (q * s))).card : ℝ) *
          (((u0 ^ 2 : ℕ) : ℝ) * D * (Cpv * Real.sqrt (2 * Q' * s) * Real.log (4 * N) *
            (Real.log (4 * N) * (1 + 4 * M + 4 * Real.pi * N * |β|) + Real.log (4 * N)))
            + 2 * A ^ 8)
        + ∑ d ∈ Icc 1 ⌊N / (g * A ^ 8)⌋₊,
            (if Sm q d ∧ Nat.Coprime d χ.conductor then
              ‖TII u0 ⌊2 * N⌋₊ g d F (lamPair χ (lift (Nat.div_dvd_of_dvd hgs) ψ))‖ else 0) := by
  have hq' : NeZero q := ⟨by omega⟩
  have hs' : NeZero s := ⟨by omega⟩
  have hϱ := isStepC_smoothTransition
  have hg1 : 1 ≤ g := Nat.pos_of_dvd_of_pos hgs (by omega)
  have hgr : (1 : ℝ) ≤ g := by exact_mod_cast hg1
  have hA0 : 0 < A := by linarith
  have hA8 : 1 < A ^ 8 := one_lt_pow₀ hA (by norm_num)
  set X := ⌊2 * N⌋₊ with hXd
  have hXr : (X : ℝ) ≤ 2 * N := Nat.floor_le (by linarith)
  set Lg := Real.log (4 * N) with hLgd
  have hLg1 : 1 ≤ Lg := by
    rw [hLgd]
    have : Real.exp 1 ≤ 4 * N := by have := Real.exp_one_lt_d9; linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (4 * N) := Real.log_le_log (Real.exp_pos 1) this
  set ψs := lift (Nat.div_dvd_of_dvd hgs) ψ with hψs
  set lam := lamPair χ ψs with hlamd
  have hlamm : ∀ m n, lam (m * n) = lam m * lam n := lamPair_mul' χ ψs
  have hlam1 : ∀ n, ‖lam n‖ ≤ 1 := norm_lamPair_le' χ ψs
  set G : ℕ → ℂ := fun m => F (g * m) with hGd
  have hG1 : ∀ n, ‖G n‖ ≤ 1 := fun n => by
    simp only [hGd, hF, Fw, norm_mul, norm_e_eq_one', mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (wI_nonneg hϱ _ _ _ _)]
    exact wI_le_one hϱ _ _ _ _
  -- the twist
  have e0 : ∑ m ∈ Icc 1 (X / g), (μ m : ℂ) * χ (m : ZMod q) * ψs (m : ZMod s) * F (g * m)
      = ∑ m ∈ Icc 1 (X / g), (μ m : ℂ) * (if Nat.Coprime m (q * s) then 1 else 0) * lam m * G m :=
    Finset.sum_congr rfl fun m _ => by
      rw [mul_assoc ((μ m : ℂ)), chi_psi_eq χ ψs m]; simp only [hGd, hlamd]; ring
  rw [e0]
  -- the Type I constant
  set EI := ((u0 ^ 2 : ℕ) : ℝ) * D * (Cpv * Real.sqrt (2 * Q' * s) * Lg *
      (Lg * (1 + 4 * M + 4 * Real.pi * N * |β|) + Lg)) with hEId
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD 1 (Finset.mem_Icc.2 ⟨le_rfl,
    Nat.one_le_pow _ _ (by omega)⟩))
  have hM0 := M_nonneg hM
  have hEI0 : 0 ≤ EI := by
    have : 0 ≤ 2 * Q' * s := by
      have : (0 : ℝ) ≤ q := by positivity
      have : (0 : ℝ) ≤ s := by positivity
      nlinarith
    positivity
  -- the character `ω = χ* ψ_s`
  set r := χ.conductor with hr
  have hr0 : NeZero r := ⟨DirichletCharacter.conductor_ne_zero χ⟩
  have hrq : r ∣ q := DirichletCharacter.conductor_dvd_level χ
  have hrs : Nat.Coprime r s := Nat.Coprime.coprime_dvd_left hrq hqs
  have hne : χ.primitiveCharacter ≠ 1 ∨ ψs ≠ 1 := by
    by_cases h : χ = 1
    · refine Or.inr (lift_ne_one _ fun hψ => hpr ⟨h, hψ⟩)
    · exact Or.inl (primitiveCharacter_ne_one χ h)
  set ω := combChar χ.primitiveCharacter ψs with hω
  have hω1 : ω ≠ 1 := combChar_ne_one hrs χ.primitiveCharacter ψs hne
  have hm2 : 2 ≤ r * s := by
    rcases Nat.lt_or_ge (r * s) 2 with h | h
    · exfalso
      have hr1 : 1 ≤ r := Nat.pos_of_ne_zero (NeZero.ne r)
      have h1 : r * s = 1 := by
        have : 1 ≤ r * s := Nat.mul_le_mul hr1 hs
        omega
      exact hω1 (DirichletCharacter.level_one' ω h1)
    · exact h
  have hlamω : ∀ n : ℕ, lam n = ω (n : ZMod (r * s)) := fun n =>
    (combChar_apply χ.primitiveCharacter ψs n).symm
  have hrle : ((r * s : ℕ) : ℝ) ≤ 2 * Q' * s := by
    have : (r : ℝ) ≤ q := by exact_mod_cast Nat.le_of_dvd hq hrq
    push_cast
    have hs0 : (0 : ℝ) ≤ s := by positivity
    nlinarith
  have hm2r : (2 : ℝ) ≤ ((r * s : ℕ) : ℝ) := by exact_mod_cast hm2
  have hsq : Real.sqrt ((r * s : ℕ) : ℝ) ≤ Real.sqrt (2 * Q' * s) := Real.sqrt_le_sqrt hrle
  have hlog : Real.log ((r * s : ℕ) : ℝ) ≤ Lg :=
    Real.log_le_log (by linarith) (hrle.trans hQs4)
  have hlogm : 0 ≤ Real.log ((r * s : ℕ) : ℝ) := Real.log_nonneg (by linarith)
  -- apply the generic bound
  have hgen := S_le_generic (q * s) (X / g) lam hlamm hlam1 G hG1
    (fun d => ((g * d : ℕ) : ℝ) ≤ N / A ^ 8) EI (2 * A ^ 8) hEI0 (by positivity)
    (fun d => TII u0 X g d F lam) ?hin ?htail
  case hin =>
    intro d hd hcut
    have hd1 : 1 ≤ d := (Finset.mem_Icc.1 hd).1
    set c := g * d with hcd
    have hc1 : 1 ≤ c := Nat.mul_le_mul hg1 hd1
    have hc0 : (0 : ℝ) < c := by exact_mod_cast hc1
    have hcN : (c : ℝ) ≤ N := by
      have : N / A ^ 8 ≤ N := div_le_self (by linarith) hA8.le
      exact (show ((g * d : ℕ) : ℝ) ≤ N / A ^ 8 from hcut).trans this
    -- Vaughan
    have hvan : ∀ n, n ≤ u0 → G (d * n) = 0 := by
      intro n hn
      simp only [hGd, hF, Fw]
      have : ((g * (d * n) : ℕ) : ℝ) ≤ Lq := by
        have h1 : ((g * (d * n) : ℕ) : ℝ) = (c : ℝ) * n := by rw [hcd]; push_cast; ring
        have h2 : (n : ℝ) ≤ A ^ 4 := (by exact_mod_cast hn : (n : ℝ) ≤ u0).trans hu0A
        have h3 : (c : ℝ) * n ≤ N / A ^ 8 * A ^ 4 :=
          mul_le_mul hcut h2 (by positivity) (by positivity)
        have h4 : N / A ^ 8 * A ^ 4 ≤ N := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          have : A ^ 4 ≤ A ^ 8 := pow_le_pow_right₀ hA.le (by norm_num)
          nlinarith
        rw [h1]; linarith
      rw [wI_eq_zero hϱ hΔ (Or.inl this)]; simp
    have hV := vaughan_moebius u0 (X / g / d) hu0 lam hlamm (fun n => G (d * n)) hvan
    have e1 : X / g / d = (X / g) / d := rfl
    rw [hV]
    refine (norm_add_le _ _).trans (add_le_add ?_ (le_of_eq ?_))
    · rw [norm_neg]
      -- Type I via `typeI_np` with the rescaled weight
      have hGs : ∀ n : ℕ, G (d * n) = Fw Real.smoothTransition (Δ / c) (Lq / c) (Uq / c)
          (β * c) n := by
        intro n
        simp only [hGd, hF]
        rw [← Fw_scale _ _ _ _ _ _ _ hc0]
        congr 1; rw [hcd]; push_cast; ring
      have hΔc : 0 < Δ / c := div_pos hΔ hc0
      have hLUc : Lq / c + 2 * (Δ / c) ≤ Uq / c := by
        rw [mul_div_assoc', ← add_div]
        exact div_le_div_of_nonneg_right hLU hc0.le
      have hNc : 1 ≤ N / c := by rw [le_div_iff₀ hc0]; linarith
      have hXc : ((X / g / d : ℕ) : ℝ) ≤ 2 * (N / c) := by
        refine (natdiv_le X g d hg1 hd1).trans ?_
        rw [mul_div_assoc']
        exact div_le_div_of_nonneg_right hXr hc0.le
      have hw1 : WOk (fun _ => (1 : ℝ)) (fun _ => 0) Lg (N / c) := wOk_one hLg1
      have h1 := typeI_np Cpv hCpv hT1 hϱ hM hΔc hLUc hNc hXc hm2 ω hω1 lam hlamω hw1
        (fun n => G (d * n)) hGs (u0 ^ 2) (fun ℓ => (mmI u0 ℓ : ℂ)) D hD
      have eI : ∑ ℓ ∈ Icc 1 (u0 ^ 2), (mmI u0 ℓ : ℂ) * lam ℓ *
            ∑ k ∈ Icc 1 (X / g / d / ℓ), lam k * G (d * (ℓ * k))
          = ∑ ℓ ∈ Icc 1 (u0 ^ 2), (fun ℓ => (mmI u0 ℓ : ℂ)) ℓ * lam ℓ *
            ∑ k ∈ Icc 1 (X / g / d / ℓ), lam k * (((fun _ => (1 : ℝ)) (k : ℝ) : ℝ) : ℂ) *
              (fun n => G (d * n)) (ℓ * k) := by simp
      rw [eI]
      refine h1.trans ?_
      have hNβ : 4 * Real.pi * (N / c) * |β * c| = 4 * Real.pi * N * |β| := by
        rw [abs_mul, abs_of_pos hc0]; field_simp
      have hl4 : Real.log (4 * (N / c)) ≤ Lg :=
        Real.log_le_log (by have := hNc; positivity) (by
          have : N / c ≤ N := div_le_self (by linarith) (by exact_mod_cast hc1)
          linarith)
      rw [hNβ, hEId]
      have hB : 0 ≤ Lg * (1 + 4 * M + 4 * Real.pi * N * |β|) := by positivity
      have hl0 : 0 ≤ Real.log (4 * (N / c)) := Real.log_nonneg (by linarith)
      have hE : Cpv * Real.sqrt ((r * s : ℕ) : ℝ) * Real.log ((r * s : ℕ) : ℝ) *
          (Lg * (1 + 4 * M + 4 * Real.pi * N * |β|) + Real.log (4 * (N / c)))
          ≤ Cpv * Real.sqrt (2 * Q' * s) * Lg *
            (Lg * (1 + 4 * M + 4 * Real.pi * N * |β|) + Lg) := by
        gcongr
      have hV0 : (0 : ℝ) ≤ ((u0 ^ 2 : ℕ) : ℝ) * D := by positivity
      exact mul_le_mul_of_nonneg_left hE hV0
    · rfl
  case htail =>
    intro d hd hcut
    have hd1 : 1 ≤ d := (Finset.mem_Icc.1 hd).1
    have hc0 : (0 : ℝ) < ((g * d : ℕ) : ℝ) := by
      have : 1 ≤ g * d := Nat.mul_le_mul hg1 hd1
      exact_mod_cast this
    push Not at hcut
    refine (natdiv_le X g d hg1 hd1).trans ?_
    rw [div_le_iff₀ hc0]
    have h2 : 2 * N = 2 * A ^ 8 * (N / A ^ 8) := by field_simp
    nlinarith
  refine hgen.trans (add_le_add ?_ ?_)
  · -- the count
    have hsub : (Icc 1 (X / g)).filter (Sm (q * s)) ⊆ (Icc 1 X).filter (Sm (q * s)) := by
      intro d hd
      simp only [Finset.mem_filter, Finset.mem_Icc] at hd ⊢
      exact ⟨⟨hd.1.1, hd.1.2.trans (Nat.div_le_self X g)⟩, hd.2⟩
    have := Finset.card_le_card hsub
    have hc : (((Icc 1 (X / g)).filter (Sm (q * s))).card : ℝ)
        ≤ (((Icc 1 X).filter (Sm (q * s))).card : ℝ) := by exact_mod_cast this
    exact mul_le_mul_of_nonneg_right hc (by positivity)
  · -- the Type II terms
    have hsub : (Icc 1 (X / g)).filter (fun d => ((g * d : ℕ) : ℝ) ≤ N / A ^ 8)
        ⊆ Icc 1 ⌊N / (g * A ^ 8)⌋₊ := by
      intro d hd
      simp only [Finset.mem_filter, Finset.mem_Icc] at hd ⊢
      refine ⟨hd.1.1, Nat.le_floor ?_⟩
      rw [le_div_iff₀ (by positivity)]
      have h := hd.2
      push_cast at h
      rw [le_div_iff₀ (by positivity)] at h
      nlinarith
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub fun d _ _ => by
      split_ifs <;> positivity)
    refine Finset.sum_le_sum fun d _ => ?_
    have h1 := norm_hP_le (q * s) d
    have hh0 : 0 ≤ ‖((hP (q * s) d : ℤ) : ℂ)‖ := norm_nonneg _
    by_cases hS : Sm (q * s) d
    · by_cases hcs : Nat.Coprime d s
      · by_cases hcr : Nat.Coprime d r
        · rw [if_pos ⟨Sm_q_of q s d hS hcs, hcr⟩]
          rw [if_pos hS] at h1
          have := hlam1 d
          calc ‖((hP (q * s) d : ℤ) : ℂ)‖ * ‖lam d‖ * ‖TII u0 X g d F lam‖
              ≤ 1 * 1 * ‖TII u0 X g d F lam‖ := by gcongr
            _ = _ := by ring
        · have : lam d = 0 := by
            simp only [hlamd, lamPair]
            rw [MulChar.map_nonunit χ.primitiveCharacter (by rwa [ZMod.isUnit_iff_coprime]),
              zero_mul]
          rw [this, norm_zero, mul_zero, zero_mul]
          split_ifs <;> positivity
      · have : lam d = 0 := by
          simp only [hlamd, lamPair, hψs]
          rw [lift_apply, if_neg hcs, mul_zero]
        rw [this, norm_zero, mul_zero, zero_mul]
        split_ifs <;> positivity
    · rw [if_neg hS] at h1
      have : ‖((hP (q * s) d : ℤ) : ℂ)‖ = 0 := le_antisymm h1 hh0
      rw [this, zero_mul, zero_mul]
      split_ifs <;> positivity


/-- **The principal pair.** -/
theorem S_le_p {M : ℝ} (hM : ∀ y, |deriv Real.smoothTransition y| ≤ M)
    {Δ Lq Uq β N A : ℝ} (hΔ : 0 < Δ) (hLU : Lq + 2 * Δ ≤ Uq) (hN : 1 ≤ N) (hNL : N ≤ Lq)
    (hA : 1 < A) (F : ℕ → ℂ) (hF : ∀ n : ℕ, F n = Fw Real.smoothTransition Δ Lq Uq β n)
    {s q g : ℕ} (hs : 1 ≤ s) (hgs : g ∣ s) [NeZero (s / g)]
    (hsA : (s : ℝ) * A ^ 8 < N) (hβs : |β| * s * A ^ 12 ≤ 1 / 2)
    (u0 : ℕ) (hu0 : 1 ≤ u0) (hu0A : (u0 : ℝ) ≤ A ^ 4) (D : ℝ)
    (hD : ∀ ℓ ∈ Icc 1 (u0 ^ 2), ‖(mmI u0 ℓ : ℂ)‖ ≤ D) :
    ‖∑ m ∈ Icc 1 (⌊2 * N⌋₊ / g), (μ m : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q) *
        lift (Nat.div_dvd_of_dvd hgs) (1 : DirichletCharacter ℂ (s / g)) (m : ZMod s) * F (g * m)‖
      ≤ (((Icc 1 ⌊2 * N⌋₊).filter (Sm (q * s))).card : ℝ) *
          (D * (Real.log (4 * N) * (1 + 4 * M) + Real.log (4 * N)) *
            (4 * N / (g * (1 + N * |β|)) * (1 + Real.log ((u0 ^ 2 : ℕ) : ℝ)) + ((u0 ^ 2 : ℕ) : ℝ))
            + 2 * N / (g * A ^ 4))
        + ∑ d ∈ Icc 1 ⌊A ^ 4⌋₊, ‖TII u0 ⌊2 * N⌋₊ g d F (fun _ => 1)‖ := by
  have hϱ := isStepC_smoothTransition
  have hg1 : 1 ≤ g := Nat.pos_of_dvd_of_pos hgs (by omega)
  have hgr : (1 : ℝ) ≤ g := by exact_mod_cast hg1
  have hgs' : (g : ℝ) ≤ s := by exact_mod_cast Nat.le_of_dvd (by omega) hgs
  have hA0 : 0 < A := by linarith
  set X := ⌊2 * N⌋₊ with hXd
  have hXr : (X : ℝ) ≤ 2 * N := Nat.floor_le (by linarith)
  set Lg := Real.log (4 * N) with hLgd
  have hLg1 : 1 ≤ Lg := by
    rw [hLgd]
    have : Real.exp 1 ≤ 4 * N := by have := Real.exp_one_lt_d9; linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (4 * N) := Real.log_le_log (Real.exp_pos 1) this
  set lam : ℕ → ℂ := fun _ => 1 with hlamd
  have hlamm : ∀ m n, lam (m * n) = lam m * lam n := fun m n => by simp [hlamd]
  have hlam1 : ∀ n, ‖lam n‖ ≤ 1 := fun n => by simp [hlamd]
  set G : ℕ → ℂ := fun m => F (g * m) with hGd
  have hG1 : ∀ n, ‖G n‖ ≤ 1 := fun n => by
    simp only [hGd, hF, Fw, norm_mul, norm_e_eq_one', mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (wI_nonneg hϱ _ _ _ _)]
    exact wI_le_one hϱ _ _ _ _
  have e0 : ∑ m ∈ Icc 1 (X / g), (μ m : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q) *
        lift (Nat.div_dvd_of_dvd hgs) (1 : DirichletCharacter ℂ (s / g)) (m : ZMod s) * F (g * m)
      = ∑ m ∈ Icc 1 (X / g), (μ m : ℂ) * (if Nat.Coprime m (q * s) then 1 else 0) * lam m * G m :=
    Finset.sum_congr rfl fun m _ => by
      rw [lift_one, mul_assoc ((μ m : ℂ)), one_one_eq q s m]; simp only [hGd, hlamd]; ring
  rw [e0]
  set EI := D * (Lg * (1 + 4 * M) + Lg) *
      (4 * N / (g * (1 + N * |β|)) * (1 + Real.log ((u0 ^ 2 : ℕ) : ℝ)) + ((u0 ^ 2 : ℕ) : ℝ))
    with hEId
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD 1 (Finset.mem_Icc.2 ⟨le_rfl,
    Nat.one_le_pow _ _ (by omega)⟩))
  have hM0 := M_nonneg hM
  have hu2 : (1 : ℝ) ≤ ((u0 ^ 2 : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow _ _ (by omega)
  have hEI0 : 0 ≤ EI := by
    have := Real.log_nonneg hu2
    have : 0 ≤ N * |β| := by positivity
    positivity
  have hgen := S_le_generic (q * s) (X / g) lam hlamm hlam1 G hG1
    (fun d => (d : ℝ) ≤ A ^ 4) EI (2 * N / (g * A ^ 4)) hEI0 (by positivity)
    (fun d => TII u0 X g d F lam) ?hin ?htail
  case hin =>
    intro d hd hcut
    have hd1 : 1 ≤ d := (Finset.mem_Icc.1 hd).1
    set c := g * d with hcd
    have hc1 : 1 ≤ c := Nat.mul_le_mul hg1 hd1
    have hc0 : (0 : ℝ) < c := by exact_mod_cast hc1
    have hcs : (c : ℝ) ≤ s * A ^ 4 := by
      rw [hcd]; push_cast
      exact mul_le_mul hgs' hcut (by positivity) (by positivity)
    have hA4 : 1 ≤ A ^ 4 := one_le_pow₀ hA.le
    have hcN : (c : ℝ) ≤ N := by
      have : (s : ℝ) * A ^ 4 ≤ s * A ^ 8 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hA.le (by norm_num)) (by positivity)
      linarith
    have hvan : ∀ n, n ≤ u0 → G (d * n) = 0 := by
      intro n hn
      simp only [hGd, hF, Fw]
      have : ((g * (d * n) : ℕ) : ℝ) ≤ Lq := by
        have h1 : ((g * (d * n) : ℕ) : ℝ) = (c : ℝ) * n := by rw [hcd]; push_cast; ring
        have h2 : (n : ℝ) ≤ A ^ 4 := (by exact_mod_cast hn : (n : ℝ) ≤ u0).trans hu0A
        have h3 : (c : ℝ) * n ≤ s * A ^ 4 * A ^ 4 :=
          mul_le_mul hcs h2 (by positivity) (by positivity)
        have h4 : (s : ℝ) * A ^ 4 * A ^ 4 = s * A ^ 8 := by ring
        rw [h1]; linarith
      rw [wI_eq_zero hϱ hΔ (Or.inl this)]; simp
    have hV := vaughan_moebius u0 (X / g / d) hu0 lam hlamm (fun n => G (d * n)) hvan
    rw [hV]
    refine (norm_add_le _ _).trans (add_le_add ?_ (le_of_eq rfl))
    rw [norm_neg]
    have hGs : ∀ n : ℕ, G (d * n) = Fw Real.smoothTransition (Δ / c) (Lq / c) (Uq / c)
        (β * c) n := by
      intro n
      simp only [hGd, hF]
      rw [← Fw_scale _ _ _ _ _ _ _ hc0]
      congr 1; rw [hcd]; push_cast; ring
    have hΔc : 0 < Δ / c := div_pos hΔ hc0
    have hLUc : Lq / c + 2 * (Δ / c) ≤ Uq / c := by
      rw [mul_div_assoc', ← add_div]
      exact div_le_div_of_nonneg_right hLU hc0.le
    have hNc : 1 ≤ N / c := by rw [le_div_iff₀ hc0]; linarith
    have hXc : ((X / g / d : ℕ) : ℝ) ≤ 2 * (N / c) := by
      refine (natdiv_le X g d hg1 hd1).trans ?_
      rw [mul_div_assoc']
      exact div_le_div_of_nonneg_right hXr hc0.le
    have hw1 : WOk (fun _ => (1 : ℝ)) (fun _ => 0) Lg (N / c) := wOk_one hLg1
    have hγ : |β * c| * ((u0 ^ 2 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) ≤ 1 / 2 := by
      rw [abs_mul, abs_of_pos hc0, Nat.cast_one, mul_one]
      have hu8 : ((u0 ^ 2 : ℕ) : ℝ) ≤ A ^ 8 := by
        push_cast
        calc (u0 : ℝ) ^ 2 ≤ (A ^ 4) ^ 2 := by gcongr
          _ = A ^ 8 := by ring
      calc |β| * c * ((u0 ^ 2 : ℕ) : ℝ) ≤ |β| * (s * A ^ 4) * A ^ 8 := by gcongr
        _ = |β| * s * A ^ 12 := by ring
        _ ≤ 1 / 2 := hβs
    have hlam' : ∀ n : ℕ, lam n = if Nat.Coprime n 1 then 1 else 0 := fun n => by
      simp [hlamd]
    have h1 := typeI_p hϱ hM hΔc hLUc hNc hXc le_rfl lam hlam' hw1 (fun n => G (d * n)) hGs
      (u0 ^ 2) hγ (fun ℓ => (mmI u0 ℓ : ℂ)) D hD0 hD
    have eI : ∑ ℓ ∈ Icc 1 (u0 ^ 2), (mmI u0 ℓ : ℂ) * lam ℓ *
          ∑ k ∈ Icc 1 (X / g / d / ℓ), lam k * G (d * (ℓ * k))
        = ∑ ℓ ∈ Icc 1 (u0 ^ 2), (fun ℓ => (mmI u0 ℓ : ℂ)) ℓ * lam ℓ *
          ∑ k ∈ Icc 1 (X / g / d / ℓ), lam k * (((fun _ => (1 : ℝ)) (k : ℝ) : ℝ) : ℂ) *
            (fun n => G (d * n)) (ℓ * k) := by simp
    rw [eI]
    refine h1.trans ?_
    have hτ1 : ((Nat.divisors 1).card : ℝ) = 1 := by simp
    rw [hτ1, mul_one, hEId]
    have hl4 : Real.log (4 * (N / c)) ≤ Lg :=
      Real.log_le_log (by have := hNc; positivity) (by
        have : N / c ≤ N := div_le_self (by linarith) (by exact_mod_cast hc1)
        linarith)
    have hNβ : 4 * (N / c) / (1 + N / c * |β * c|) ≤ 4 * N / (g * (1 + N * |β|)) := by
      have e : N / c * |β * c| = N * |β| := by rw [abs_mul, abs_of_pos hc0]; field_simp
      rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
      have hgc : (g : ℝ) ≤ c := by
        rw [hcd]; push_cast
        exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast hd1)
      have hT : 0 < 1 + N * |β| := by positivity
      have hNcg : N / c * g ≤ N := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hc0]; nlinarith
      nlinarith
    have hl0 := Real.log_nonneg hu2
    have hl0' : 0 ≤ Real.log (4 * (N / c)) := Real.log_nonneg (by linarith)
    gcongr
  case htail =>
    intro d hd hcut
    have hd1 : 1 ≤ d := (Finset.mem_Icc.1 hd).1
    have hc0 : (0 : ℝ) < ((g * d : ℕ) : ℝ) := by
      have : 1 ≤ g * d := Nat.mul_le_mul hg1 hd1
      exact_mod_cast this
    push Not at hcut
    refine (natdiv_le X g d hg1 hd1).trans ?_
    rw [div_le_div_iff₀ hc0 (by positivity)]
    push_cast
    have : (X : ℝ) * (g * A ^ 4) ≤ 2 * N * (g * A ^ 4) := by gcongr
    have : 2 * N * (g * A ^ 4) ≤ 2 * N * (g * d) := by gcongr
    linarith
  refine hgen.trans (add_le_add ?_ ?_)
  · have hsub : (Icc 1 (X / g)).filter (Sm (q * s)) ⊆ (Icc 1 X).filter (Sm (q * s)) := by
      intro d hd
      simp only [Finset.mem_filter, Finset.mem_Icc] at hd ⊢
      exact ⟨⟨hd.1.1, hd.1.2.trans (Nat.div_le_self X g)⟩, hd.2⟩
    have := Finset.card_le_card hsub
    have hc : (((Icc 1 (X / g)).filter (Sm (q * s))).card : ℝ)
        ≤ (((Icc 1 X).filter (Sm (q * s))).card : ℝ) := by exact_mod_cast this
    exact mul_le_mul_of_nonneg_right hc (by positivity)
  · have hsub : (Icc 1 (X / g)).filter (fun d : ℕ => (d : ℝ) ≤ A ^ 4) ⊆ Icc 1 ⌊A ^ 4⌋₊ := by
      intro d hd
      simp only [Finset.mem_filter, Finset.mem_Icc] at hd ⊢
      exact ⟨hd.1.1, Nat.le_floor hd.2⟩
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub fun d _ _ => by positivity)
    refine Finset.sum_le_sum fun d _ => ?_
    have h1 := norm_hP_le (q * s) d
    have hh0 : 0 ≤ ‖((hP (q * s) d : ℤ) : ℂ)‖ := norm_nonneg _
    have hh1 : ‖((hP (q * s) d : ℤ) : ℂ)‖ ≤ 1 := h1.trans (by split_ifs <;> norm_num)
    calc ‖((hP (q * s) d : ℤ) : ℂ)‖ * ‖lam d‖ * ‖TII u0 X g d F lam‖
        ≤ 1 * 1 * ‖TII u0 X g d F lam‖ := by gcongr; exact hlam1 d
      _ = _ := by ring

end CoreMu

end DigitSums.H1.SH
