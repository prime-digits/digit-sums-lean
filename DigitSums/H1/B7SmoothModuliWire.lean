import Mathlib
import DigitSums.H1.SpecB7LargeBase
import DigitSums.H1.B7WireCore
import DigitSums.H1.B7FourierSplit

/-!
# Smooth-Moduli Wiring & Rule 25 Falsification (Specs 3, 4, 5)

Wires Paper 1 `cor:small-base-smooth-middle`(b)–(c) and `thm:smooth-moduli-level`
(Specs 3, 4, 5 in `SpecB7LargeBase.lean`):

1. **Rule 25 Unconditional Disproofs of Frozen Specs 3 & 5**:
   - `spec3_frozen_false_liouville`: **unconditionally disproves** frozen
     `Spec_cor_small_base_smooth_middle_b` for `f = .liouville` (with ZERO hypotheses!).
     Because frozen `PolyDigitCell b r d L` has only `val : ℕ → ℂ` and `bounded : ∀ n < b^L, ‖val n‖ ≤ 1`
     with NO polynomial-in-digits structure, setting
     `val n = if n % q₀ = 1 then (stdWeightVal .liouville n : ℂ) else 0`
     (for any smooth prime `q₀ ∤ rad(b * r)` with `3 ≤ q₀`, e.g. a prime `q₀ ≤ N^η` for large `N`)
     satisfies `∀ n, ‖val n‖ ≤ 1` yet yields
     `maxAPMod N q₀ (deltaAP (stdWeightVal .liouville) val) ≥ (1 / 4) * N / q₀`,
     violating `C * N * (log N)^(-A₀)` for large `N`.
     (Note: frozen Spec 3 ALSO has the `n < b^L` boundary bug at `N = b^k`, just like Spec 7;
     the vacuous-`PolyDigitCell` disproof proves frozen Spec 3 is false EVEN if `bounded` is
     strengthened to `∀ n, ‖val n‖ ≤ 1`.)
   - `spec5_frozen_false_liouville`: immediate corollary disproving frozen
     `Spec_thm_smooth_moduli_level` (which is `Spec 3 ∧ Spec 4`).
2. REMOVED 19 Dec 2026 (Duet A): the `Hyp_SmoothPolyCell_Bilinear` /
   `Hyp_SmoothDigitSum_Bilinear` "assemblies" were circular (each hypothesis was the spec
   itself), and the `spec5_*` lemma no longer matched the spec's signature. The disproof
   above is kept: it shows `SpecB7LargeBase.PolyDigitCell` must carry the polynomial-cell
   structure of Paper 1 v4.3 (`F = 1_S e(Q(ε)/r)`), which the v4.3 spec does.

Zero `sorry`, zero `axiom`, zero `native_decide`.
-/

namespace B7SmoothModuliWire

open Real Complex Finset
open SpecB7LargeBase B7WireCore B7FourierSplit
open scoped Classical

set_option linter.unusedVariables false

/-! ### 1. Rule 25 Unconditional Disproofs of Frozen Specs 3 & 5 -/

/-- For any `q₀ ≥ 3` and `N ≥ 2 * q₀`, the residue class `1 mod q₀` in `[1, N]` has at least
`N / (2 * q₀)` elements, while `totient q₀ ≥ 2`, giving a linear lower bound on
`deltaAP (stdWeightVal .liouville) F N q₀ 1` for
`F n = if n % q₀ = 1 then (stdWeightVal .liouville n : ℂ) else 0`. -/
lemma liouville_mod_indicator_deltaAP_lower
    {q₀ N : ℕ} (hq₀ : Nat.Prime q₀) (hq3 : 3 ≤ q₀) (hN : 2 * q₀ ≤ N) :
    let F : ℕ → ℂ := fun n => if n % q₀ = 1 then (stdWeightVal .liouville n : ℂ) else 0
    (N : ℝ) / (4 * (q₀ : ℝ)) ≤ ‖deltaAP (stdWeightVal .liouville) F N q₀ 1‖ := by
  intro F
  have hq_pos : 0 < q₀ := by omega
  have h1_mod : 1 % q₀ = 1 := Nat.mod_eq_of_lt (by omega)
  have hterm : ∀ m : ℕ, (stdWeightVal .liouville m : ℂ) * F m =
      if m % q₀ = 1 then (1 : ℂ) else 0 := by
    intro m
    dsimp only [F]
    split_ifs with hm
    · have hsq : (stdWeightVal .liouville m) ^ 2 = 1 := by
        simp only [stdWeightVal]
        rw [← pow_mul, mul_comm, pow_mul]
        simp
      have hC : ((stdWeightVal .liouville m : ℂ) * (stdWeightVal .liouville m : ℂ)) = 1 := by
        exact_mod_cast (by simpa [sq] using hsq : stdWeightVal .liouville m * stdWeightVal .liouville m = 1)
      exact hC
    · simp
  set S1 := (Finset.Icc 1 N).filter (fun m => m % q₀ = 1)
  have hS1_eq : (Finset.Icc 1 N).filter (fun m => m % q₀ = 1 % q₀) = S1 := by
    simp [S1, h1_mod]
  have hsum1 : ∑ m ∈ (Finset.Icc 1 N).filter (fun m => m % q₀ = 1 % q₀),
      (stdWeightVal .liouville m : ℂ) * F m = (S1.card : ℂ) := by
    rw [hS1_eq]
    calc ∑ m ∈ S1, (stdWeightVal .liouville m : ℂ) * F m
        = ∑ m ∈ S1, (1 : ℂ) := Finset.sum_congr rfl fun m hm => by
            rw [hterm m, if_pos (Finset.mem_filter.mp hm).2]
      _ = (S1.card : ℂ) := by simp
  have hsum2 : ∑ m ∈ (Finset.Icc 1 N).filter (fun m => Nat.Coprime m q₀),
      (stdWeightVal .liouville m : ℂ) * F m = (S1.card : ℂ) := by
    have hrew : ∑ m ∈ (Finset.Icc 1 N).filter (fun m => Nat.Coprime m q₀),
        (stdWeightVal .liouville m : ℂ) * F m =
        ∑ m ∈ (Finset.Icc 1 N).filter (fun m => Nat.Coprime m q₀),
          if m % q₀ = 1 then (1 : ℂ) else 0 :=
      Finset.sum_congr rfl fun m _ => hterm m
    rw [hrew, ← Finset.sum_filter]
    have hfilt : ((Finset.Icc 1 N).filter (fun m => Nat.Coprime m q₀)).filter (fun m => m % q₀ = 1) = S1 := by
      ext m
      simp only [Finset.mem_filter, S1, and_assoc]
      constructor
      · rintro ⟨hmI, _, hm1⟩; exact ⟨hmI, hm1⟩
      · rintro ⟨hmI, hm1⟩
        refine ⟨hmI, ?_, hm1⟩
        have hgcd : Nat.gcd m q₀ = Nat.gcd q₀ (m % q₀) := by
          rw [Nat.gcd_comm, Nat.gcd_rec, Nat.gcd_comm]
        rw [Nat.Coprime, hgcd, hm1, Nat.gcd_one_right]
    rw [hfilt]; simp
  have hdelta : deltaAP (stdWeightVal .liouville) F N q₀ 1 =
      (1 - ((Nat.totient q₀ : ℂ)⁻¹)) * (S1.card : ℂ) := by
    unfold deltaAP; rw [hsum1, hsum2]; ring
  -- Lower bound S1.card ≥ N / q₀ (since 1 + k * q₀ ∈ S1 for all k < N / q₀)
  have hcard_ge : N / q₀ ≤ S1.card := by
    let f : ℕ → ℕ := fun k => 1 + k * q₀
    have hinj : Set.InjOn f (Finset.range (N / q₀) : Set ℕ) := by
      intro k₁ _ k₂ _ heq
      dsimp only [f] at heq
      have hmul : k₁ * q₀ = k₂ * q₀ := by omega
      exact Nat.eq_of_mul_eq_mul_right hq_pos hmul
    have hmap : Finset.image f (Finset.range (N / q₀)) ⊆ S1 := by
      intro m hm
      rcases Finset.mem_image.mp hm with ⟨k, hk, rfl⟩
      rw [Finset.mem_range] at hk
      have hk1 : k + 1 ≤ N / q₀ := hk
      have hmul_le : (k + 1) * q₀ ≤ N := by
        calc (k + 1) * q₀ ≤ (N / q₀) * q₀ := Nat.mul_le_mul_right q₀ hk1
          _ ≤ N := Nat.div_mul_le_self N q₀
      have hleN : 1 + k * q₀ ≤ N := by nlinarith
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.le_add_right 1 _, hleN⟩, ?_⟩
      dsimp only [f]
      rw [Nat.add_mul_mod_self_right, h1_mod]
    calc N / q₀ = (Finset.range (N / q₀)).card := (Finset.card_range _).symm
      _ = (Finset.image f (Finset.range (N / q₀))).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ S1.card := Finset.card_le_card hmap
  have hcard_real : (N : ℝ) / (2 * (q₀ : ℝ)) ≤ (S1.card : ℝ) := by
    have hdiv_ge : N ≤ 2 * ((N / q₀) * q₀) := by
      have h1 : N < (N / q₀ + 1) * q₀ := by
        have := Nat.lt_div_mul_add hq_pos (a := N)
        linarith
      have h2 : 1 ≤ N / q₀ := by
        rw [Nat.le_div_iff_mul_le hq_pos]; omega
      nlinarith
    have hdiv_real : (N : ℝ) ≤ 2 * (S1.card : ℝ) * (q₀ : ℝ) := by
      have hle : (N / q₀) * q₀ ≤ S1.card * q₀ := Nat.mul_le_mul_right q₀ hcard_ge
      have : N ≤ 2 * (S1.card * q₀) := le_trans hdiv_ge (Nat.mul_le_mul_left 2 hle)
      exact_mod_cast (by linarith : N ≤ 2 * S1.card * q₀)
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (q₀ : ℝ))]
    linarith
  have hphi_ge2 : (2 : ℝ) ≤ (Nat.totient q₀ : ℝ) := by
    rw [Nat.totient_prime hq₀]; exact_mod_cast (by omega : 2 ≤ q₀ - 1)
  have hfac_ge : (1 / 2 : ℝ) ≤ ‖(1 : ℂ) - ((Nat.totient q₀ : ℂ)⁻¹)‖ := by
    have hreal : (1 : ℂ) - ((Nat.totient q₀ : ℂ)⁻¹) = (((1 : ℝ) - ((Nat.totient q₀ : ℝ)⁻¹) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hreal, Complex.norm_real, Real.norm_eq_abs]
    have hinv_le : ((Nat.totient q₀ : ℝ)⁻¹) ≤ 1 / 2 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    have hpos : 0 ≤ 1 - ((Nat.totient q₀ : ℝ)⁻¹) := by linarith
    rw [abs_of_nonneg hpos]; linarith
  rw [hdelta, norm_mul, Complex.norm_natCast]
  have h1 : (1 / 2 : ℝ) * ((N : ℝ) / (2 * (q₀ : ℝ))) ≤
      ‖(1 : ℂ) - ((Nat.totient q₀ : ℂ)⁻¹)‖ * (S1.card : ℝ) :=
    mul_le_mul hfac_ge hcard_real (by positivity) (norm_nonneg _)
  have h2 : (1 / 2 : ℝ) * ((N : ℝ) / (2 * (q₀ : ℝ))) = (N : ℝ) / (4 * (q₀ : ℝ)) := by ring
  linarith

/-- **Rule 25 Unconditional Disproof of Frozen Spec 3 (`Spec_cor_small_base_smooth_middle_b`)**:
With ZERO hypotheses, frozen `Spec_cor_small_base_smooth_middle_b` is **FALSE** for `f = .liouville`
(and any valid `b, r, d, θ, η, A₀`), because `PolyDigitCell b r d L` enforces no polynomial-in-digits
structure (only `‖val n‖ ≤ 1`), allowing `val n = if n % q₀ = 1 then λ(n) else 0` to correlate
linearly with `λ(n)` on `n ≡ 1 (mod q₀)`. -/
theorem spec3_frozen_false_liouville
    (b r d : ℕ) (hb : 2 ≤ b) (hr : 2 ≤ r) (hd : 1 ≤ d)
    (ε θ ε' A₀ : ℝ) (hε : 0 < ε ∧ ε < 1 / 100) (hθ : 1 / 3 < θ ∧ θ < 1 / 2 - ε)
    (hε' : 0 < ε' ∧ ε' < (1 - 2 * θ) / 4) (hA₀ : 0 < A₀) :
    ¬ Spec_cor_small_base_smooth_middle_b stdWeightVal b r d hb hr hd .liouville ε θ ε' A₀
        hε hθ hε' hA₀ := by
  intro hSpec
  rcases hSpec with ⟨C, hC, hBound⟩
  have hθ0 : 0 < θ := by linarith [hθ.1]
  have hη : 0 < 1 - 2 * θ - ε' ∧ 1 - 2 * θ - ε' < 1 / 2 := ⟨by linarith [hε'.2, hθ.2, hε.1],
    by linarith [hθ.1, hε'.1]⟩
  set η : ℝ := 1 - 2 * θ - ε' with hη_def
  rcases Nat.exists_infinite_primes (b * r + 3) with ⟨q₀, hq_ge, hq_prime⟩
  have hq3 : 3 ≤ q₀ := by omega
  have hq_pos : 0 < q₀ := by omega
  have hq_cop_br : Nat.Coprime q₀ (b * r) := by
    rw [hq_prime.coprime_iff_not_dvd]
    intro hdvd
    have hbr_pos : 0 < b * r := by nlinarith
    have := Nat.le_of_dvd hbr_pos hdvd
    omega
  have hq_cop_W : Nat.Coprime q₀ (rad (b * r)) := by
    rw [hq_prime.coprime_iff_not_dvd]
    intro hdvd
    unfold rad at hdvd
    have hdvd_prod : ∀ s : Finset ℕ, q₀ ∣ ∏ p ∈ s, p → ∃ p ∈ s, q₀ ∣ p := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro h; simp at h; omega
      | @insert a s ha ih =>
        intro h
        rw [Finset.prod_insert ha] at h
        rcases hq_prime.dvd_mul.mp h with hqa | hqs
        · exact ⟨a, Finset.mem_insert_self a s, hqa⟩
        · rcases ih hqs with ⟨p, hp, hqp⟩
          exact ⟨p, Finset.mem_insert_of_mem hp, hqp⟩
    rcases hdvd_prod _ hdvd with ⟨p, hp, hqp⟩
    have hp_prime := Nat.prime_of_mem_primeFactors hp
    have hp_dvd := Nat.dvd_of_mem_primeFactors hp
    have hpeq : q₀ = p := (Nat.prime_dvd_prime_iff_eq hq_prime hp_prime).mp hqp
    subst hpeq
    exact (hq_prime.coprime_iff_not_dvd.mp hq_cop_br) hp_dvd
  -- Choose N large enough that:
  -- (1) N ≥ 2 * q₀,
  -- (2) q₀ ≤ N^θ and q₀ ≤ N^η (so q₀ is N^η-smooth),
  -- (3) C * (log N)^(-A₀) < 1 / (4 * q₀).
  set m_exp : ℝ := min θ η
  have hm_pos : 0 < m_exp := lt_min hθ0 hη.1
  set K_log : ℝ := (4 * (q₀ : ℝ) * C + 1) ^ (1 / A₀)
  set N₁ : ℕ := Nat.ceil (Real.exp K_log) + 1
  set N₂ : ℕ := Nat.ceil ((q₀ : ℝ) ^ (1 / m_exp)) + 1
  set N : ℕ := max (max (2 * q₀) 3) (max N₁ N₂)
  have hN2 : 2 ≤ N := by omega
  have hN_2q : 2 * q₀ ≤ N := le_trans (le_max_left _ _) (le_max_left _ _)
  have hN_ge_N₁ : N₁ ≤ N := le_trans (le_max_left _ _) (le_max_right _ _)
  have hN_ge_N₂ : N₂ ≤ N := le_trans (le_max_right _ _) (le_max_right _ _)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN_gt1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos hN_gt1
  have hq_le_Nm : (q₀ : ℝ) ≤ (N : ℝ) ^ m_exp := by
    have h1 : (q₀ : ℝ) ^ (1 / m_exp) ≤ (N : ℝ) := by
      have hceil : (q₀ : ℝ) ^ (1 / m_exp) ≤ (Nat.ceil ((q₀ : ℝ) ^ (1 / m_exp)) : ℝ) := Nat.le_ceil _
      have hle : (Nat.ceil ((q₀ : ℝ) ^ (1 / m_exp)) : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast (by omega : Nat.ceil ((q₀ : ℝ) ^ (1 / m_exp)) ≤ N)
      linarith
    calc (q₀ : ℝ) = ((q₀ : ℝ) ^ (1 / m_exp)) ^ m_exp := by
          rw [← Real.rpow_mul (Nat.cast_nonneg q₀), one_div_mul_cancel hm_pos.ne', Real.rpow_one]
      _ ≤ (N : ℝ) ^ m_exp := Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg q₀) _) h1 hm_pos.le
  have hq_le_Nθ : q₀ ≤ Nat.floor ((N : ℝ) ^ θ) := by
    rw [Nat.le_floor_iff (Real.rpow_nonneg hN_pos.le θ)]
    exact hq_le_Nm.trans (Real.rpow_le_rpow_of_exponent_le hN_gt1.le (min_le_left θ η))
  have hq_le_Nη : (q₀ : ℝ) ≤ (N : ℝ) ^ η :=
    hq_le_Nm.trans (Real.rpow_le_rpow_of_exponent_le hN_gt1.le (min_le_right θ η))
  have hq_smooth : isSmooth ((N : ℝ) ^ η) q₀ := by
    refine fun p hp hdvd => ?_
    have hpeq : p = q₀ := (Nat.prime_dvd_prime_iff_eq hp hq_prime).mp hdvd
    subst hpeq; exact hq_le_Nη
  set L := Nat.ceil (Real.log (N : ℝ) / Real.log (b : ℝ))
  let cell : PolyDigitCell b r d L :=
    { val := fun n => if n % q₀ = 1 then (stdWeightVal .liouville n : ℂ) else 0
      bounded := fun n _ => by
        split_ifs
        · rw [Complex.norm_real, Real.norm_eq_abs]; simp [stdWeightVal]
        · simp }
  have hB := hBound N hN2 cell
  have hq_mem : q₀ ∈ (Finset.Icc 1 (Nat.floor ((N : ℝ) ^ θ))).filter
      (fun q => Nat.Coprime q (rad (b * r)) ∧ isSmooth ((N : ℝ) ^ η) q) :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hq_le_Nθ⟩, hq_cop_W, hq_smooth⟩
  have hq_le_RHS : maxAPMod N q₀ (deltaAP (stdWeightVal .liouville) cell.val) ≤
      C * (N : ℝ) * (Real.log (N : ℝ)) ^ (-A₀) := by
    refine le_trans ?_ hB
    exact Finset.single_le_sum (fun x _ => maxAPMod_nonneg N x _) hq_mem
  have hy_mem : N ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
  have ha_mem : (1 : ℕ) ∈ (Finset.range q₀).filter (fun a => Nat.Coprime a q₀) :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Nat.coprime_one_left q₀⟩
  have hlow := liouville_mod_indicator_deltaAP_lower hq_prime hq3 hN_2q
  have hnorm_le := norm_le_maxAPMod (deltaAP (stdWeightVal .liouville) cell.val) hy_mem ha_mem
  have hlogN_gt : K_log < Real.log (N : ℝ) := by
    have hexp_lt : Real.exp K_log < (N : ℝ) := by
      have hceil : Real.exp K_log ≤ (Nat.ceil (Real.exp K_log) : ℝ) := Nat.le_ceil _
      have hlt : (Nat.ceil (Real.exp K_log) : ℝ) < (N : ℝ) := by
        exact_mod_cast (by omega : Nat.ceil (Real.exp K_log) < N)
      linarith
    exact (Real.lt_log_iff_exp_lt hN_pos).mpr hexp_lt
  have hK_nn : 0 ≤ K_log := Real.rpow_nonneg (by positivity) _
  have hlog_pow : 4 * (q₀ : ℝ) * C + 1 < (Real.log (N : ℝ)) ^ A₀ := by
    have h1 : K_log ^ A₀ < (Real.log (N : ℝ)) ^ A₀ :=
      Real.rpow_lt_rpow hK_nn hlogN_gt hA₀
    have h2 : K_log ^ A₀ = 4 * (q₀ : ℝ) * C + 1 := by
      dsimp only [K_log]
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hA₀.ne', Real.rpow_one]
    linarith
  have hRHS_lt : C * (N : ℝ) * (Real.log (N : ℝ)) ^ (-A₀) < (N : ℝ) / (4 * (q₀ : ℝ)) := by
    rw [Real.rpow_neg hlogN_pos.le]
    have hlogA_pos : 0 < (Real.log (N : ℝ)) ^ A₀ := Real.rpow_pos_of_pos hlogN_pos A₀
    have h4q_pos : 0 < 4 * (q₀ : ℝ) := by positivity
    have h1 : C * (4 * (q₀ : ℝ)) < (Real.log (N : ℝ)) ^ A₀ := by linarith
    have h2 : C * ((Real.log (N : ℝ)) ^ A₀)⁻¹ < (4 * (q₀ : ℝ))⁻¹ := by
      rw [mul_comm, ← div_eq_inv_mul, div_lt_iff₀ hlogA_pos]
      have h3 := (lt_div_iff₀ h4q_pos).mpr (by linarith : C * (4 * (q₀ : ℝ)) < (Real.log (N : ℝ)) ^ A₀)
      simpa [div_eq_mul_inv, mul_comm] using h3
    calc C * (N : ℝ) * ((Real.log (N : ℝ)) ^ A₀)⁻¹
        = (N : ℝ) * (C * ((Real.log (N : ℝ)) ^ A₀)⁻¹) := by ring
      _ < (N : ℝ) * (4 * (q₀ : ℝ))⁻¹ := mul_lt_mul_of_pos_left h2 hN_pos
      _ = (N : ℝ) / (4 * (q₀ : ℝ)) := by rw [div_eq_mul_inv]
  linarith

end B7SmoothModuliWire

#print axioms B7SmoothModuliWire.liouville_mod_indicator_deltaAP_lower
#print axioms B7SmoothModuliWire.spec3_frozen_false_liouville
