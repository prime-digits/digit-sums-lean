import DigitSums.H1.SH.CoreMuPair
/-!
# Core estimate of `prop:small-height` for `f = μ`: the structural split

`core_split_mu`: `CoreSum μ` is bounded by four explicit sums over `q ∈ Qs` and `g ∣ s`:
the principal-pair Type I and tail terms `Σ1a`, the principal-pair Type II terms `Σ1b`, the
nonprincipal Type I and tail terms `Σ2` and the nonprincipal Type II terms `Σ3` (whose `ψ` run
over all characters modulo `s`, the lifts `ψ_s` of the `ψ mod s/g` being among them).
-/

open Finset MeasureTheory Complex
open scoped ArithmeticFunction.Moebius

noncomputable section

namespace DigitSums.H1.SH

open DigitSums.H1.Spec (e)

namespace CoreMu

open Classical CoreLam

/-- The weight `F_q`. -/
def Fq (N η β : ℝ) (L U : ℕ → ℝ) (q : ℕ) : ℕ → ℂ :=
  fun n => Fw Real.smoothTransition (N ^ (1 - η / 16)) (L q) (U q) β n

/-- The number of `d ≤ 2N` with `d ∣ (qs)^∞`. -/
def cnt (N : ℝ) (q s : ℕ) : ℝ := (((Icc 1 ⌊2 * N⌋₊).filter (Sm (q * s))).card : ℝ)

/-- `√s''/φ(s'')`, `s'' = s/g`. -/
def W2 (s g : ℕ) : ℝ := Real.sqrt ((s / g : ℕ) : ℝ) / ((s / g).totient : ℝ)

/-- The Type I bound for a nonprincipal pair. -/
def EInp (Cpv M N β Q' : ℝ) (s u0 : ℕ) (D : ℝ) : ℝ :=
  ((u0 ^ 2 : ℕ) : ℝ) * D * (Cpv * Real.sqrt (2 * Q' * s) * Real.log (4 * N) *
    (Real.log (4 * N) * (1 + 4 * M + 4 * Real.pi * N * |β|) + Real.log (4 * N)))

/-- The Type I bound for the principal pair. -/
def EIp (M N β : ℝ) (u0 g : ℕ) (D : ℝ) : ℝ :=
  D * (Real.log (4 * N) * (1 + 4 * M) + Real.log (4 * N)) *
    (4 * N / (g * (1 + N * |β|)) * (1 + Real.log ((u0 ^ 2 : ℕ) : ℝ)) + ((u0 ^ 2 : ℕ) : ℝ))

lemma W2_nonneg (s g : ℕ) : 0 ≤ W2 s g := by unfold W2; positivity

lemma cnt_nonneg (N : ℝ) (q s : ℕ) : 0 ≤ cnt N q s := by unfold cnt; positivity

/-- Summing over the lifts `ψ_s` only. -/
lemma sum_lift_le {s s2 : ℕ} [NeZero s] [NeZero s2] (h : s2 ∣ s)
    (f : DirichletCharacter ℂ s → ℝ) (hf : ∀ ψ, 0 ≤ f ψ) :
    ∑ ψ : DirichletCharacter ℂ s2, f (lift h ψ) ≤ ∑ ψ : DirichletCharacter ℂ s, f ψ := by
  rw [← Finset.sum_image (f := f) (fun x _ y _ hxy => lift_injective h hxy)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun ψ _ _ => hf ψ

/-- **One modulus `q`.** -/
theorem per_q_mu (Cpv : ℝ) (hCpv : 0 < Cpv)
    (hT1 : ∀ (m : ℕ), 2 ≤ m → ∀ χ : DirichletCharacter ℂ m, χ ≠ 1 →
      ∀ (a b : ℝ) (g g' : ℝ → ℂ), 0 ≤ a → a ≤ b →
        (∀ x ∈ Set.Icc a b, HasDerivAt g (g' x) x) → IntervalIntegrable g' volume a b →
        ‖∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, χ (n : ZMod m) * g n‖
          ≤ Cpv * Real.sqrt m * Real.log m * (‖g b‖ + ∫ x in a..b, ‖g' x‖))
    {M : ℝ} (hM : ∀ y, |deriv Real.smoothTransition y| ≤ M)
    (N η β : ℝ) (h' : ℤ) (s q : ℕ) (aq : ℕ) (Lq Uq Q' A : ℝ)
    (hN : 1 ≤ N) (hs : 1 ≤ s) (hh' : IsCoprime h' (s : ℤ)) (hQs4 : 2 * Q' * s ≤ 4 * N)
    (hq : 1 ≤ q) (hqQ : (q : ℝ) ≤ 2 * Q') (hqs : Nat.Coprime q s) (ha : Nat.Coprime aq q)
    (hLU : N ≤ Lq ∧ Lq + 2 * N ^ (1 - η / 16) ≤ Uq)
    (hA : 1 < A) (hsA : (s : ℝ) * A ^ 8 < N) (hβs : |β| * s * A ^ 12 ≤ 1 / 2)
    (u0 : ℕ) (hu0 : 1 ≤ u0) (hu0A : (u0 : ℝ) ≤ A ^ 4) (D : ℝ)
    (hD : ∀ ℓ ∈ Icc 1 (u0 ^ 2), ‖(mmI u0 ℓ : ℂ)‖ ≤ D) :
    ‖∑ n ∈ Icc 1 ⌊2 * N⌋₊, (if n ≡ aq [MOD q] then
        DigitSums.H1.Spec.moebiusC n *
          Fw Real.smoothTransition (N ^ (1 - η / 16)) Lq Uq β n * e ((h' : ℝ) * n / s) else 0)‖
      ≤ ∑ g ∈ s.divisors,
          ((1 / (q.totient : ℝ)) * W2 s g * (cnt N q s * (EIp M N β u0 g D + 2 * N / (g * A ^ 4)))
          + (1 / (q.totient : ℝ)) * W2 s g * ∑ d ∈ Icc 1 ⌊A ^ 4⌋₊,
              ‖TII u0 ⌊2 * N⌋₊ g d (fun n => Fw Real.smoothTransition (N ^ (1 - η / 16)) Lq Uq β n)
                (fun _ => 1)‖
          + Real.sqrt ((s / g : ℕ) : ℝ) * cnt N q s * (EInp Cpv M N β Q' s u0 D + 2 * A ^ 8)
          + (1 / (q.totient : ℝ)) * W2 s g * ∑ d ∈ Icc 1 ⌊N / (g * A ^ 8)⌋₊,
              (if Sm q d then ∑ χ : DirichletCharacter ℂ q, ∑ ψ : DirichletCharacter ℂ s,
                (if Nat.Coprime χ.conductor d then
                  ‖TII u0 ⌊2 * N⌋₊ g d
                    (fun n => Fw Real.smoothTransition (N ^ (1 - η / 16)) Lq Uq β n)
                    (lamPair χ ψ)‖ else 0) else 0)) := by
  have hq' : NeZero q := ⟨by omega⟩
  have hs' : NeZero s := ⟨by omega⟩
  set X := ⌊2 * N⌋₊ with hXd
  set F : ℕ → ℂ := fun n => Fw Real.smoothTransition (N ^ (1 - η / 16)) Lq Uq β n with hFd
  have hΔ : 0 < N ^ (1 - η / 16) := Real.rpow_pos_of_pos (by linarith) _
  have e0 : ∑ n ∈ Icc 1 X, (if n ≡ aq [MOD q] then
        DigitSums.H1.Spec.moebiusC n *
          Fw Real.smoothTransition (N ^ (1 - η / 16)) Lq Uq β n * e ((h' : ℝ) * n / s) else 0)
      = ∑ n ∈ Icc 1 X, (if n ≡ aq [MOD q] then (μ n : ℂ) * F n * e ((h' : ℝ) * n / s) else 0) :=
    rfl
  rw [e0, step2_sum X q aq s (by omega) h' F]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun g hg => ?_)
  have hgs : g ∣ s := Nat.dvd_of_mem_divisors hg
  have hg1 : 1 ≤ g := Nat.pos_of_dvd_of_pos hgs (by omega)
  have hs2pos : 0 < s / g := Nat.div_pos (Nat.le_of_dvd (by omega) hgs) hg1
  haveI : NeZero (s / g) := ⟨hs2pos.ne'⟩
  rw [norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (norm_moebius_le g)).trans ?_
  -- characters
  refine (char_expansion_g q s g (by omega) hgs hqs aq ha h' hh' (Icc 1 (X / g))
    (fun m => (μ m : ℂ)) (fun m => F (g * m))).trans ?_
  set PR := cnt N q s * (EIp M N β u0 g D + 2 * N / (g * A ^ 4))
    + ∑ d ∈ Icc 1 ⌊A ^ 4⌋₊, ‖TII u0 X g d F (fun _ => 1)‖ with hPR
  set NP : DirichletCharacter ℂ q → DirichletCharacter ℂ (s / g) → ℝ := fun χ ψ =>
    cnt N q s * (EInp Cpv M N β Q' s u0 D + 2 * A ^ 8)
    + ∑ d ∈ Icc 1 ⌊N / (g * A ^ 8)⌋₊,
        (if Sm q d ∧ Nat.Coprime d χ.conductor then
          ‖TII u0 X g d F (lamPair χ (lift (Nat.div_dvd_of_dvd hgs) ψ))‖ else 0) with hNP
  have hPR0 : 0 ≤ PR := by
    have hc := cnt_nonneg N q s
    have : 0 ≤ EIp M N β u0 g D + 2 * N / (g * A ^ 4) := by
      unfold EIp
      have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD 1 (Finset.mem_Icc.2 ⟨le_rfl,
        Nat.one_le_pow _ _ (by omega)⟩))
      have hM0 := M_nonneg hM
      have hu2 : (1 : ℝ) ≤ ((u0 ^ 2 : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow _ _ (by omega)
      have := Real.log_nonneg hu2
      have : 0 ≤ Real.log (4 * N) := Real.log_nonneg (by linarith)
      have : 0 ≤ N * |β| := by positivity
      have : 0 < A := by linarith
      positivity
    have : 0 ≤ ∑ d ∈ Icc 1 ⌊A ^ 4⌋₊, ‖TII u0 X g d F (fun _ => 1)‖ :=
      Finset.sum_nonneg fun _ _ => norm_nonneg _
    positivity
  have hNP0 : ∀ χ ψ, 0 ≤ NP χ ψ := by
    intro χ ψ
    have hc := cnt_nonneg N q s
    have : 0 ≤ EInp Cpv M N β Q' s u0 D + 2 * A ^ 8 := by
      unfold EInp
      have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD 1 (Finset.mem_Icc.2 ⟨le_rfl,
        Nat.one_le_pow _ _ (by omega)⟩))
      have hM0 := M_nonneg hM
      have : 0 ≤ Real.log (4 * N) := Real.log_nonneg (by linarith)
      have : 0 ≤ N * |β| := by positivity
      positivity
    have : 0 ≤ ∑ d ∈ Icc 1 ⌊N / (g * A ^ 8)⌋₊,
        (if Sm q d ∧ Nat.Coprime d χ.conductor then
          ‖TII u0 X g d F (lamPair χ (lift (Nat.div_dvd_of_dvd hgs) ψ))‖ else 0) :=
      Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
    positivity
  have hpair : ∀ (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ (s / g)),
      ‖∑ m ∈ Icc 1 (X / g), (fun m => (μ m : ℂ)) m * χ (m : ZMod q) *
          lift (Nat.div_dvd_of_dvd hgs) ψ (m : ZMod s) * (fun m => F (g * m)) m‖
        ≤ (if χ = 1 ∧ ψ = 1 then PR else 0) + NP χ ψ := by
    intro χ ψ
    by_cases hpr : χ = 1 ∧ ψ = 1
    · rw [if_pos hpr]
      obtain ⟨rfl, rfl⟩ := hpr
      have := S_le_p hM hΔ hLU.2 hN hLU.1 hA F (fun n => rfl) hs hgs (q := q) hsA hβs u0 hu0
        hu0A D hD
      exact this.trans (le_add_of_nonneg_right (hNP0 _ _))
    · rw [if_neg hpr, zero_add]
      exact S_le_np Cpv hCpv hT1 hM hΔ hLU.2 hN hLU.1 hA F (fun n => rfl) hs hq hqs hgs hqQ
        hQs4 u0 hu0 hu0A D hD χ ψ hpr
  have hφq : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.2 hq
  have hφs : (0 : ℝ) < (s / g).totient := by exact_mod_cast Nat.totient_pos.2 hs2pos
  set NPII : ℝ := ∑ d ∈ Icc 1 ⌊N / (g * A ^ 8)⌋₊,
      (if Sm q d then ∑ χ : DirichletCharacter ℂ q, ∑ ψ : DirichletCharacter ℂ s,
        (if Nat.Coprime χ.conductor d then ‖TII u0 X g d F (lamPair χ ψ)‖ else 0)
      else 0) with hNPII
  have hII : ∑ χ : DirichletCharacter ℂ q, ∑ ψ : DirichletCharacter ℂ (s / g),
      ∑ d ∈ Icc 1 ⌊N / (g * A ^ 8)⌋₊, (if Sm q d ∧ Nat.Coprime d χ.conductor then
          ‖TII u0 X g d F (lamPair χ (lift (Nat.div_dvd_of_dvd hgs) ψ))‖ else 0) ≤ NPII := by
    have e1 : ∑ χ : DirichletCharacter ℂ q, ∑ ψ : DirichletCharacter ℂ (s / g),
        ∑ d ∈ Icc 1 ⌊N / (g * A ^ 8)⌋₊, (if Sm q d ∧ Nat.Coprime d χ.conductor then
          ‖TII u0 X g d F (lamPair χ (lift (Nat.div_dvd_of_dvd hgs) ψ))‖ else 0)
        = ∑ d ∈ Icc 1 ⌊N / (g * A ^ 8)⌋₊, ∑ χ : DirichletCharacter ℂ q,
          ∑ ψ : DirichletCharacter ℂ (s / g), (if Sm q d ∧ Nat.Coprime d χ.conductor then
            ‖TII u0 X g d F (lamPair χ (lift (Nat.div_dvd_of_dvd hgs) ψ))‖ else 0) := by
      calc _ = ∑ χ : DirichletCharacter ℂ q, ∑ d ∈ Icc 1 ⌊N / (g * A ^ 8)⌋₊,
            ∑ ψ : DirichletCharacter ℂ (s / g), (if Sm q d ∧ Nat.Coprime d χ.conductor then
              ‖TII u0 X g d F (lamPair χ (lift (Nat.div_dvd_of_dvd hgs) ψ))‖ else 0) :=
            Finset.sum_congr rfl fun χ _ => Finset.sum_comm
        _ = _ := Finset.sum_comm
    rw [e1, hNPII]
    refine Finset.sum_le_sum fun d _ => ?_
    by_cases hSd : Sm q d
    · rw [if_pos hSd]
      refine Finset.sum_le_sum fun χ _ => ?_
      have := sum_lift_le (Nat.div_dvd_of_dvd hgs) (fun ψ =>
        if Nat.Coprime χ.conductor d then ‖TII u0 X g d F (lamPair χ ψ)‖ else 0)
        (fun ψ => by split_ifs <;> positivity)
      refine le_trans (le_of_eq ?_) this
      refine Finset.sum_congr rfl fun ψ _ => ?_
      by_cases hc : Nat.Coprime d χ.conductor
      · rw [if_pos ⟨hSd, hc⟩, if_pos (Nat.Coprime.symm hc)]
      · rw [if_neg (fun h => hc h.2), if_neg (fun h => hc (Nat.Coprime.symm h))]
    · rw [if_neg hSd]
      refine le_of_eq (Finset.sum_eq_zero fun χ _ => Finset.sum_eq_zero fun ψ _ => ?_)
      rw [if_neg (fun h => hSd h.1)]
  have hsum : ∑ χ : DirichletCharacter ℂ q, ∑ ψ : DirichletCharacter ℂ (s / g),
      ‖∑ m ∈ Icc 1 (X / g), (fun m => (μ m : ℂ)) m * χ (m : ZMod q) *
          lift (Nat.div_dvd_of_dvd hgs) ψ (m : ZMod s) * (fun m => F (g * m)) m‖
      ≤ PR + (q.totient : ℝ) * (s / g).totient * (cnt N q s * (EInp Cpv M N β Q' s u0 D + 2 * A ^ 8))
        + NPII := by
    refine (Finset.sum_le_sum fun χ _ => Finset.sum_le_sum fun ψ _ => hpair χ ψ).trans ?_
    rw [Finset.sum_congr rfl fun χ _ => Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hP : ∑ χ : DirichletCharacter ℂ q, ∑ ψ : DirichletCharacter ℂ (s / g),
        (if χ = 1 ∧ ψ = 1 then PR else 0) = PR := by
      rw [Finset.sum_eq_single (1 : DirichletCharacter ℂ q)]
      · rw [Finset.sum_eq_single (1 : DirichletCharacter ℂ (s / g))]
        · simp
        · intro ψ _ hψ; simp [hψ]
        · simp
      · intro χ _ hχ
        exact Finset.sum_eq_zero fun ψ _ => by simp [hχ]
      · simp
    have hcq := card_dirichletCharacter q
    have hcs := card_dirichletCharacter (s / g)
    have hconst : ∑ χ : DirichletCharacter ℂ q, ∑ ψ : DirichletCharacter ℂ (s / g),
        cnt N q s * (EInp Cpv M N β Q' s u0 D + 2 * A ^ 8)
        = (q.totient : ℝ) * (s / g).totient *
          (cnt N q s * (EInp Cpv M N β Q' s u0 D + 2 * A ^ 8)) := by
      rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, hcq, hcs]; ring
    have hNPs : ∑ χ : DirichletCharacter ℂ q, ∑ ψ : DirichletCharacter ℂ (s / g), NP χ ψ
        = (q.totient : ℝ) * (s / g).totient *
            (cnt N q s * (EInp Cpv M N β Q' s u0 D + 2 * A ^ 8))
          + ∑ χ : DirichletCharacter ℂ q, ∑ ψ : DirichletCharacter ℂ (s / g),
            ∑ d ∈ Icc 1 ⌊N / (g * A ^ 8)⌋₊, (if Sm q d ∧ Nat.Coprime d χ.conductor then
              ‖TII u0 X g d F (lamPair χ (lift (Nat.div_dvd_of_dvd hgs) ψ))‖ else 0) := by
      rw [← hconst, hNP]
      rw [Finset.sum_congr rfl fun χ _ => Finset.sum_add_distrib, Finset.sum_add_distrib]
    rw [hP, hNPs]
    linarith [hII]
  have hW : Real.sqrt ((s / g : ℕ) : ℝ) / ((q.totient : ℝ) * (s / g).totient)
      = (1 / (q.totient : ℝ)) * W2 s g := by
    unfold W2; field_simp
  rw [hW]
  calc (1 / (q.totient : ℝ)) * W2 s g * ∑ χ : DirichletCharacter ℂ q,
        ∑ ψ : DirichletCharacter ℂ (s / g),
          ‖∑ m ∈ Icc 1 (X / g), (fun m => (μ m : ℂ)) m * χ (m : ZMod q) *
            lift (Nat.div_dvd_of_dvd hgs) ψ (m : ZMod s) * (fun m => F (g * m)) m‖
      ≤ (1 / (q.totient : ℝ)) * W2 s g * (PR + (q.totient : ℝ) * (s / g).totient *
          (cnt N q s * (EInp Cpv M N β Q' s u0 D + 2 * A ^ 8)) + NPII) :=
        mul_le_mul_of_nonneg_left hsum (by have := W2_nonneg s g; positivity)
    _ = _ := by
        rw [hPR]
        unfold W2
        field_simp

end CoreMu

end DigitSums.H1.SH
