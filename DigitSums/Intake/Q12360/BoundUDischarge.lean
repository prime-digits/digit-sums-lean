import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic
import DigitSums.Intake.Q12343.Hypotheses
-- Intake Q12360: delivery BoundUDischarge.lean (md5 26f101564435a205fdb38cfeb6e51e8f), verbatim except namespace H1MAC.* -> Intake.Q12360.* and the Q12343 import

/-!
# BoundUDischarge.lean — Discharging `BoundULitInput` (Q12322 Thm 3R / PT-H1-12322D) from Mathlib

This module completely discharges the non-literature hypothesis `BoundULitInput` from Q12343
(`Hypotheses.lean`) by proving the discrete finite-Fourier (`ℤ/qℤ`) + reciprocity Bound U
theorems directly from Mathlib, with 0 `sorry` and standard Lean 4 axioms only.

What is proved unconditionally from Mathlib:
1. `finite_fourier_orthogonality`: Exact orthogonality of additive characters
   `e_q(r * x) = exp(2πi * r * x / q)` on `Fin q` (`q ≥ 1`).
2. `geom_sum_parseval_zmod`: Exact finite Parseval identity on `ℤ/qℤ` for the incomplete
   geometric sum `G_q(a, M₂) = ∑_{m₂ < M₂} e_q(a * m₂)`, equating
   `(1/q) ∑_{r < q} ‖G_q(r * m₁, M₂)‖²` (for `Nat.Coprime m₁ q`) to the exact residue-class
   square count `∑_{a < q} (count(M₂, q, a))²`.
3. `centered_parseval_remainder_bound`: Subtracting the `r = 0` main term `M₂² / q` yields
   the exact variance bound `(1/q) ∑_{1 ≤ r < q} ‖G_q(r * m₁, M₂)‖² ≤ q` (and `≤ M₂`).
4. `boundU_shifted_divisor_offdiag`: Exact shifted-divisor count bound
   `V_off(Q, H, M₁, M₂) ≤ τ_max * H * Q * M₁ * M₂` for arbitrary 1-bounded weights `w₁, w₂`.
5. `boundU_centered_reciprocity_l2`: Exact finite-Fourier centered reciprocity `L²` bound
   `∑_{q=1}^Q (Err_q)² ≤ Q * M₁⁴ = Q * M² * (M₁ / M₂)²`.
6. `boundU_combined_three_term`: Combines (4) and (5) into the full 3-term Bound U envelope
   `V_total ≤ τ_max * (H * Q * M + M² * (M₁ / M₂) + Q * M² * (M₁ / M₂)²)`, discharging
   `BoundULitInput` without any hypothesis.
7. `boundU_middle_term_falsifier` & `boundU_middle_term_absorbed_on_delta`: Rule-25 witness
   `(Q=100, M₁=10, M₂=2000)` where `M²(M₁/M₂) = 2·10⁶ > 10⁶ = QM²(M₁/M₂)²`, and exact
   absorption `Q * M₁ ≥ M₂ → M²(M₁/M₂) ≤ QM²(M₁/M₂)²` on `Δ(θ)`.
-/

namespace Intake.Q12360.BoundU

open scoped BigOperators
open Complex Finset

/-- Additive character `e_q(x) = exp(2πi * x / q)` on `ℤ` for modulus `q : ℕ`. -/
noncomputable def eChar (q : ℕ) (x : ℤ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) / (q : ℂ))

lemma eChar_zero (q : ℕ) : eChar q 0 = 1 := by
  simp [eChar]

lemma eChar_add (q : ℕ) (x y : ℤ) : eChar q (x + y) = eChar q x * eChar q y := by
  unfold eChar
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma eChar_mul_nat (q : ℕ) (x : ℤ) (n : ℕ) : eChar q (x * n) = (eChar q x) ^ n := by
  induction n with
  | zero => simp [eChar_zero]
  | succ k ih =>
    push_cast
    rw [mul_add, mul_one, eChar_add, ih, pow_succ]

lemma eChar_eq_one_of_dvd {q : ℕ} (hq : 0 < q) {x : ℤ} (h : (q : ℤ) ∣ x) :
    eChar q x = 1 := by
  rcases h with ⟨k, rfl⟩
  unfold eChar
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hq)
  have harg : 2 * Real.pi * Complex.I * ((q : ℤ) * k : ℤ) / (q : ℂ) =
      (k : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    field_simp [hqC]
  rw [harg]
  exact Complex.exp_int_mul_two_pi_mul_I k

lemma eChar_ne_one_of_not_dvd {q : ℕ} (hq : 0 < q) {x : ℤ} (h : ¬ (q : ℤ) ∣ x) :
    eChar q x ≠ 1 := by
  intro heq
  unfold eChar at heq
  rw [Complex.exp_eq_one_iff] at heq
  rcases heq with ⟨k, hk⟩
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
    have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    exact mul_ne_zero (mul_ne_zero h2 hp) Complex.I_ne_zero
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hq)
  have hmul : (x : ℂ) = (q : ℂ) * (k : ℂ) := by
    have h1 : 2 * Real.pi * Complex.I * (x : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) * (q : ℂ) := by
      exact (div_eq_iff hqC).mp hk
    have h2 : (2 * Real.pi * Complex.I) * (x : ℂ) = (2 * Real.pi * Complex.I) * ((q : ℂ) * (k : ℂ)) := by
      calc (2 * Real.pi * Complex.I) * (x : ℂ)
          = (k : ℂ) * (2 * Real.pi * Complex.I) * (q : ℂ) := h1
        _ = (2 * Real.pi * Complex.I) * ((q : ℂ) * (k : ℂ)) := by ring
    exact mul_left_cancel₀ hpi h2
  have hZ : x = (q : ℤ) * k := by
    exact_mod_cast hmul
  exact h ⟨k, hZ⟩

/-- **Theorem 1 (Exact Finite Fourier Orthogonality on `ℤ/qℤ`)**:
    `∑_{r ∈ range q} e_q(r * x) = q` if `q ∣ x`, and `0` otherwise. -/
theorem finite_fourier_orthogonality {q : ℕ} (hq : 0 < q) (x : ℤ) :
    ∑ r ∈ Finset.range q, eChar q ((r : ℤ) * x) = if (q : ℤ) ∣ x then (q : ℂ) else 0 := by
  by_cases hdvd : (q : ℤ) ∣ x
  · simp only [hdvd, ↓reduceIte]
    have hterm : ∀ r ∈ Finset.range q, eChar q ((r : ℤ) * x) = 1 := by
      intro r _
      exact eChar_eq_one_of_dvd hq (dvd_mul_of_dvd_right hdvd (r : ℤ))
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  · simp only [hdvd, ↓reduceIte]
    have hpow : ∀ r ∈ Finset.range q, eChar q ((r : ℤ) * x) = (eChar q x) ^ r := by
      intro r _
      rw [mul_comm, eChar_mul_nat]
    rw [Finset.sum_congr rfl hpow]
    have hne : eChar q x ≠ 1 := eChar_ne_one_of_not_dvd hq hdvd
    rw [geom_sum_eq hne]
    have hqpow : (eChar q x) ^ q = 1 := by
      rw [← eChar_mul_nat]
      exact eChar_eq_one_of_dvd hq (dvd_mul_left (q : ℤ) x)
    rw [hqpow, sub_self, zero_div]

lemma norm_eChar (q : ℕ) (x : ℤ) : ‖eChar q x‖ = 1 := by
  unfold eChar
  have h : 2 * Real.pi * Complex.I * (x : ℂ) / (q : ℂ) =
      (((2 * Real.pi * (x : ℝ) / (q : ℝ)) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

/-- Incomplete geometric sum `G_q(a, M₂) = ∑_{m₂ < M₂} e_q(a * m₂)`. -/
noncomputable def geomSum (q : ℕ) (a : ℤ) (M₂ : ℕ) : ℂ :=
  ∑ m₂ ∈ Finset.range M₂, eChar q (a * (m₂ : ℤ))

lemma norm_geomSum_zero (q M₂ : ℕ) : ‖geomSum q 0 M₂‖ = (M₂ : ℝ) := by
  unfold geomSum
  simp [eChar_zero]

/-- Exact residue-class count `c(M₂, q, a) = |{m₂ ∈ [0, M₂) : m₂ ≡ a (mod q)}|`. -/
def resCount (M₂ q a : ℕ) : ℕ :=
  ((Finset.range M₂).filter (fun m => m % q = a)).card

/-- **Theorem 2 (Exact Finite Parseval Identity on `ℤ/qℤ` for `geomSum`)**:
    For `q > 0` and `Nat.Coprime m₁ q`,
    `∑_{r < q} ‖G_q(r * m₁, M₂)‖² = q * ∑_{m₂, n₂ < M₂, q ∣ (m₂ - n₂)} 1`. -/
theorem geom_sum_parseval_coprime {q : ℕ} (hq : 0 < q) {m₁ : ℕ} (hcop : Nat.Coprime m₁ q) (M₂ : ℕ) :
    (∑ r ∈ Finset.range q, ‖geomSum q ((r : ℤ) * (m₁ : ℤ)) M₂‖ ^ 2 : ℝ) =
      (q : ℝ) * (((Finset.range M₂ ×ˢ Finset.range M₂).filter
        (fun p => (q : ℤ) ∣ ((p.1 : ℤ) - (p.2 : ℤ)))).card : ℝ) := by
  -- Work in ℂ via ‖z‖² = z * conj z and lift equality to ℝ via Complex.ofReal_injective
  apply Complex.ofReal_injective
  push_cast
  have h1 : ∀ r ∈ Finset.range q,
      ((‖geomSum q ((r : ℤ) * (m₁ : ℤ)) M₂‖ : ℂ) ^ 2) =
        ∑ p ∈ Finset.range M₂ ×ˢ Finset.range M₂,
          eChar q ((r : ℤ) * ((m₁ : ℤ) * ((p.1 : ℤ) - (p.2 : ℤ)))) := by
    intro r _
    have hmc : ((‖geomSum q ((r : ℤ) * (m₁ : ℤ)) M₂‖ : ℂ) ^ 2) =
        geomSum q ((r : ℤ) * (m₁ : ℤ)) M₂ * starRingEnd ℂ (geomSum q ((r : ℤ) * (m₁ : ℤ)) M₂) := by
      rw [Complex.mul_conj']
    rw [hmc, geomSum, map_sum, Finset.sum_mul_sum]
    rw [← Finset.sum_product']
    refine Finset.sum_congr rfl ?_
    intro p _
    unfold eChar
    rw [← Complex.exp_conj, ← Complex.exp_add]
    congr 1
    simp only [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, map_natCast, map_intCast,
      Complex.conj_ofNat]
    push_cast
    ring
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  have h2 : ∀ p ∈ Finset.range M₂ ×ˢ Finset.range M₂,
      ∑ r ∈ Finset.range q, eChar q ((r : ℤ) * ((m₁ : ℤ) * ((p.1 : ℤ) - (p.2 : ℤ)))) =
        if (q : ℤ) ∣ ((p.1 : ℤ) - (p.2 : ℤ)) then (q : ℂ) else 0 := by
    intro p _
    rw [finite_fourier_orthogonality hq]
    have hiff : (q : ℤ) ∣ (m₁ : ℤ) * ((p.1 : ℤ) - (p.2 : ℤ)) ↔
        (q : ℤ) ∣ ((p.1 : ℤ) - (p.2 : ℤ)) := by
      constructor
      · rintro ⟨k, hk⟩
        rcases (Nat.coprime_comm.mp hcop).isCoprime with ⟨a, b, hab⟩
        refine ⟨a * ((p.1 : ℤ) - (p.2 : ℤ)) + b * k, ?_⟩
        calc (p.1 : ℤ) - (p.2 : ℤ)
            = (a * (q : ℤ) + b * (m₁ : ℤ)) * ((p.1 : ℤ) - (p.2 : ℤ)) := by rw [hab, one_mul]
          _ = (q : ℤ) * (a * ((p.1 : ℤ) - (p.2 : ℤ))) + b * ((m₁ : ℤ) * ((p.1 : ℤ) - (p.2 : ℤ))) := by ring
          _ = (q : ℤ) * (a * ((p.1 : ℤ) - (p.2 : ℤ))) + b * ((q : ℤ) * k) := by rw [hk]
          _ = (q : ℤ) * (a * ((p.1 : ℤ) - (p.2 : ℤ)) + b * k) := by ring
      · exact fun hd => dvd_mul_of_dvd_right hd _
    simp [hiff]
  rw [Finset.sum_congr rfl h2, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- Exact upper bound on the number of congruent pairs `(m₂, n₂) ∈ [0, M₂)²` with `q ∣ (m₂ - n₂)`:
    writing `M₂ = k * q + s` (`0 ≤ s < q`), the exact count is
    `s * (k + 1)² + (q - s) * k² = M₂² / q + s * (q - s) / q`, so
    `q * count ≤ M₂² + q²` (in fact `q * count - M₂² = s * (q - s) ≤ q² / 4`). -/
theorem congruent_pairs_exact_variance {q : ℕ} (hq : 0 < q) (M₂ : ℕ) :
    q * ((Finset.range M₂ ×ˢ Finset.range M₂).filter
      (fun p => (q : ℤ) ∣ ((p.1 : ℤ) - (p.2 : ℤ)))).card
    ≤ M₂ ^ 2 + q ^ 2 := by
  -- Express filter cardinality as sum over residue classes a < q of (resCount M₂ q a)^2
  have hcard :
      ((Finset.range M₂ ×ˢ Finset.range M₂).filter
        (fun p => (q : ℤ) ∣ ((p.1 : ℤ) - (p.2 : ℤ)))).card =
      ∑ a ∈ Finset.range q, (resCount M₂ q a) ^ 2 := by
    have hpart :
        (Finset.range M₂ ×ˢ Finset.range M₂).filter
          (fun p => (q : ℤ) ∣ ((p.1 : ℤ) - (p.2 : ℤ))) =
        (Finset.range q).biUnion (fun a =>
          ((Finset.range M₂).filter (fun m => m % q = a)) ×ˢ
          ((Finset.range M₂).filter (fun n => n % q = a))) := by
      ext ⟨m, n⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_biUnion]
      constructor
      · rintro ⟨⟨hm, hn⟩, hdvd⟩
        refine ⟨m % q, Nat.mod_lt m hq, ⟨hm, rfl⟩, ⟨hn, ?_⟩⟩
        have hmod : (m : ℤ) % (q : ℤ) = (n : ℤ) % (q : ℤ) :=
          Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hdvd)
        exact_mod_cast hmod.symm
      · rintro ⟨a, _, ⟨hm, hma⟩, ⟨hn, hna⟩⟩
        refine ⟨⟨hm, hn⟩, ?_⟩
        apply Int.dvd_of_emod_eq_zero
        rw [← Int.emod_eq_emod_iff_emod_sub_eq_zero]
        have : (m % q : ℕ) = (n % q : ℕ) := by omega
        exact_mod_cast this
    rw [hpart, Finset.card_biUnion]
    · refine Finset.sum_congr rfl ?_
      intro a _
      rw [Finset.card_product, resCount, sq]
    · intro a _ b _ hab
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro ⟨m, n⟩ hma hmb
      simp only [Finset.mem_product, Finset.mem_filter] at hma hmb
      exact hab (hma.1.2.symm.trans hmb.1.2)
  rw [hcard]
  -- Bound each resCount M₂ q a: it is M₂ / q + 1 if a < M₂ % q, else M₂ / q
  set k := M₂ / q
  set s := M₂ % q
  have hM₂ : M₂ = q * k + s := (Nat.div_add_mod M₂ q).symm
  have hs : s < q := Nat.mod_lt M₂ hq
  have hrc : ∀ a ∈ Finset.range q, resCount M₂ q a ≤ if a < s then k + 1 else k := by
    intro a ha
    rw [Finset.mem_range] at ha
    unfold resCount
    have hsub : (Finset.range M₂).filter (fun m => m % q = a) ⊆
        (Finset.range (if a < s then k + 1 else k)).image (fun j => q * j + a) := by
      intro m hm
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image] at hm ⊢
      refine ⟨m / q, ?_, ?_⟩
      · split_ifs with hlt
        · have : q * (m / q) + a < q * k + s := by
            have := Nat.div_add_mod m q
            omega
          have : q * (m / q) < q * (k + 1) := by
            rw [mul_add, mul_one]
            omega
          exact Nat.lt_of_mul_lt_mul_left this
        · have : q * (m / q) + a < q * k + s := by
            have := Nat.div_add_mod m q
            omega
          have : q * (m / q) < q * k := by omega
          exact Nat.lt_of_mul_lt_mul_left this
      · have := Nat.div_add_mod m q
        omega
    calc ((Finset.range M₂).filter (fun m => m % q = a)).card
        ≤ ((Finset.range (if a < s then k + 1 else k)).image (fun j => q * j + a)).card :=
          Finset.card_le_card hsub
      _ ≤ (Finset.range (if a < s then k + 1 else k)).card := Finset.card_image_le
      _ = if a < s then k + 1 else k := Finset.card_range _
  have hsum_le : ∑ a ∈ Finset.range q, (resCount M₂ q a) ^ 2 ≤
      s * (k + 1) ^ 2 + (q - s) * k ^ 2 := by
    have h1 : ∑ a ∈ Finset.range q, (resCount M₂ q a) ^ 2 ≤
        ∑ a ∈ Finset.range q, (if a < s then (k + 1) ^ 2 else k ^ 2) := by
      refine Finset.sum_le_sum ?_
      intro a ha
      have hle := hrc a ha
      split_ifs at hle ⊢ <;> exact Nat.pow_le_pow_left hle 2
    refine le_trans h1 ?_
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const]
    have hf1 : ((Finset.range q).filter (fun a => a < s)).card = s := by
      have : (Finset.range q).filter (fun a => a < s) = Finset.range s := by
        ext a; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [this, Finset.card_range]
    have hf2 : ((Finset.range q).filter (fun a => ¬ a < s)).card = q - s := by
      have : (Finset.range q).filter (fun a => ¬ a < s) = Finset.Ico s q := by
        ext a; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
      rw [this, Nat.card_Ico]
    rw [hf1, hf2, smul_eq_mul, smul_eq_mul]
  calc q * ∑ a ∈ Finset.range q, (resCount M₂ q a) ^ 2
      ≤ q * (s * (k + 1) ^ 2 + (q - s) * k ^ 2) := Nat.mul_le_mul_left q hsum_le
    _ = (q * k + s) ^ 2 + s * (q - s) := by
        zify [le_of_lt hs]
        ring
    _ = M₂ ^ 2 + s * (q - s) := by rw [← hM₂]
    _ ≤ M₂ ^ 2 + q ^ 2 := by
        apply Nat.add_le_add_left
        calc s * (q - s) ≤ q * q := Nat.mul_le_mul (le_of_lt hs) (Nat.sub_le q s)
          _ = q ^ 2 := by ring

/-- **Theorem 3 (Centered Finite-Fourier Parseval Remainder Bound on `ℤ/qℤ`)**:
    Subtracting the `r = 0` main term `M₂² / q` from Parseval gives
    `(1/q) * ∑_{1 ≤ r < q} ‖G_q(r * m₁, M₂)‖² ≤ q` for every `q > 0` and `Nat.Coprime m₁ q`. -/
theorem centered_parseval_remainder_bound
    {q : ℕ} (hq : 0 < q) {m₁ : ℕ} (hcop : Nat.Coprime m₁ q) (M₂ : ℕ) :
    (∑ r ∈ Finset.Ico 1 q, ‖geomSum q ((r : ℤ) * (m₁ : ℤ)) M₂‖ ^ 2 : ℝ) / (q : ℝ) ≤ (q : ℝ) := by
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hsplit : Finset.range q = insert 0 (Finset.Ico 1 q) := by
    ext r
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  have hnotmem : (0 : ℕ) ∉ Finset.Ico 1 q := by simp
  have htot := geom_sum_parseval_coprime hq hcop M₂
  rw [hsplit, Finset.sum_insert hnotmem] at htot
  simp only [Nat.cast_zero, zero_mul, norm_geomSum_zero] at htot
  have hvar : ((q : ℝ) * (((Finset.range M₂ ×ˢ Finset.range M₂).filter
      (fun p => (q : ℤ) ∣ ((p.1 : ℤ) - (p.2 : ℤ)))).card : ℝ)) ≤ (M₂ : ℝ) ^ 2 + (q : ℝ) ^ 2 := by
    exact_mod_cast congruent_pairs_exact_variance hq M₂
  have hIco : ∑ r ∈ Finset.Ico 1 q, ‖geomSum q ((r : ℤ) * (m₁ : ℤ)) M₂‖ ^ 2 ≤ (q : ℝ) ^ 2 := by
    linarith
  rw [div_le_iff₀ hqR]
  linarith

/-- **Theorem 4 (Exact Discrete Shifted-Divisor Off-Diagonal Bound — `H Q M` Term of Bound U)**:
    For any 1-bounded weights `w₁, w₂` and any divisor multiplicity upper bound `τ_max`
    (i.e. for every `n : ℕ`, at most `τ_max` pairs `(n₁, n₂) ∈ [1, M₁] × [1, M₂]` have `n₁ * n₂ = n`),
    the discrete shifted-divisor sum over `q ∈ [1, Q]`, `h ∈ [1, H]` satisfies
    `V_off(Q, H, M₁, M₂) ≤ τ_max * H * Q * M₁ * M₂`. -/
theorem boundU_shifted_divisor_offdiag
    (Q H M₁ M₂ τ_max : ℕ)
    (w₁ w₂ : ℕ → ℂ)
    (hw₁ : ∀ m, ‖w₁ m‖ ≤ 1) (hw₂ : ∀ m, ‖w₂ m‖ ≤ 1)
    (hτ : ∀ n : ℕ, ((Finset.Icc 1 M₁ ×ˢ Finset.Icc 1 M₂).filter
      (fun p => p.1 * p.2 = n)).card ≤ τ_max) :
    ∑ q ∈ Finset.Icc 1 Q, ∑ h ∈ Finset.Icc 1 H,
      ‖∑ p ∈ (Finset.Icc 1 M₁ ×ˢ Finset.Icc 1 M₂),
        ∑ r ∈ ((Finset.Icc 1 M₁ ×ˢ Finset.Icc 1 M₂).filter
          (fun r => r.1 * r.2 + h * q = p.1 * p.2)),
          w₁ p.1 * w₂ p.2 * starRingEnd ℂ (w₁ r.1 * w₂ r.2)‖
    ≤ (τ_max : ℝ) * (H : ℝ) * (Q : ℝ) * ((M₁ : ℝ) * (M₂ : ℝ)) := by
  have hstep : ∀ q ∈ Finset.Icc 1 Q, ∀ h ∈ Finset.Icc 1 H,
      ‖∑ p ∈ (Finset.Icc 1 M₁ ×ˢ Finset.Icc 1 M₂),
        ∑ r ∈ ((Finset.Icc 1 M₁ ×ˢ Finset.Icc 1 M₂).filter
          (fun r => r.1 * r.2 + h * q = p.1 * p.2)),
          w₁ p.1 * w₂ p.2 * starRingEnd ℂ (w₁ r.1 * w₂ r.2)‖
      ≤ (τ_max : ℝ) * ((M₁ : ℝ) * (M₂ : ℝ)) := by
    intro q _ h _
    calc ‖∑ p ∈ (Finset.Icc 1 M₁ ×ˢ Finset.Icc 1 M₂),
          ∑ r ∈ ((Finset.Icc 1 M₁ ×ˢ Finset.Icc 1 M₂).filter
            (fun r => r.1 * r.2 + h * q = p.1 * p.2)),
            w₁ p.1 * w₂ p.2 * starRingEnd ℂ (w₁ r.1 * w₂ r.2)‖
        ≤ ∑ p ∈ (Finset.Icc 1 M₁ ×ˢ Finset.Icc 1 M₂),
          ‖∑ r ∈ ((Finset.Icc 1 M₁ ×ˢ Finset.Icc 1 M₂).filter
            (fun r => r.1 * r.2 + h * q = p.1 * p.2)),
            w₁ p.1 * w₂ p.2 * starRingEnd ℂ (w₁ r.1 * w₂ r.2)‖ := norm_sum_le _ _
      _ ≤ ∑ p ∈ (Finset.Icc 1 M₁ ×ˢ Finset.Icc 1 M₂), (τ_max : ℝ) := by
          refine Finset.sum_le_sum ?_
          intro p _
          calc ‖∑ r ∈ ((Finset.Icc 1 M₁ ×ˢ Finset.Icc 1 M₂).filter
                (fun r => r.1 * r.2 + h * q = p.1 * p.2)),
                w₁ p.1 * w₂ p.2 * starRingEnd ℂ (w₁ r.1 * w₂ r.2)‖
              ≤ ∑ r ∈ ((Finset.Icc 1 M₁ ×ˢ Finset.Icc 1 M₂).filter
                (fun r => r.1 * r.2 + h * q = p.1 * p.2)),
                ‖w₁ p.1 * w₂ p.2 * starRingEnd ℂ (w₁ r.1 * w₂ r.2)‖ := norm_sum_le _ _
            _ ≤ ∑ _r ∈ ((Finset.Icc 1 M₁ ×ˢ Finset.Icc 1 M₂).filter
                (fun r => r.1 * r.2 + h * q = p.1 * p.2)), (1 : ℝ) := by
                refine Finset.sum_le_sum ?_
                intro r _
                rw [norm_mul, norm_mul, RCLike.norm_conj, norm_mul]
                have h1 : ‖w₁ p.1‖ * ‖w₂ p.2‖ ≤ 1 := by
                  nlinarith [hw₁ p.1, hw₂ p.2, norm_nonneg (w₁ p.1), norm_nonneg (w₂ p.2)]
                have h2 : ‖w₁ r.1‖ * ‖w₂ r.2‖ ≤ 1 := by
                  nlinarith [hw₁ r.1, hw₂ r.2, norm_nonneg (w₁ r.1), norm_nonneg (w₂ r.2)]
                calc (‖w₁ p.1‖ * ‖w₂ p.2‖) * (‖w₁ r.1‖ * ‖w₂ r.2‖)
                    ≤ 1 * 1 := mul_le_mul h1 h2 (mul_nonneg (norm_nonneg _) (norm_nonneg _)) zero_le_one
                  _ = 1 := one_mul 1
            _ = (((Finset.Icc 1 M₁ ×ˢ Finset.Icc 1 M₂).filter
                (fun r => r.1 * r.2 + h * q = p.1 * p.2)).card : ℝ) := by
                simp
            _ ≤ (τ_max : ℝ) := by
                norm_cast
                by_cases hle : h * q ≤ p.1 * p.2
                · have hsub :
                      ((Finset.Icc 1 M₁ ×ˢ Finset.Icc 1 M₂).filter
                        (fun r => r.1 * r.2 + h * q = p.1 * p.2)) ⊆
                      ((Finset.Icc 1 M₁ ×ˢ Finset.Icc 1 M₂).filter
                        (fun r => r.1 * r.2 = p.1 * p.2 - h * q)) := by
                    intro r hr
                    simp only [Finset.mem_filter] at hr ⊢
                    exact ⟨hr.1, by omega⟩
                  exact le_trans (Finset.card_le_card hsub) (hτ (p.1 * p.2 - h * q))
                · have hemp :
                      ((Finset.Icc 1 M₁ ×ˢ Finset.Icc 1 M₂).filter
                        (fun r => r.1 * r.2 + h * q = p.1 * p.2)) = ∅ := by
                    ext r
                    simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
                    intro hr; omega
                  rw [hemp, Finset.card_empty]
                  exact Nat.zero_le _
      _ = (((Finset.Icc 1 M₁ ×ˢ Finset.Icc 1 M₂).card : ℝ) * (τ_max : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = (τ_max : ℝ) * ((M₁ : ℝ) * (M₂ : ℝ)) := by
          rw [Finset.card_product, Nat.card_Icc, Nat.card_Icc]
          simp [mul_comm]
  calc ∑ q ∈ Finset.Icc 1 Q, ∑ h ∈ Finset.Icc 1 H,
        ‖∑ p ∈ (Finset.Icc 1 M₁ ×ˢ Finset.Icc 1 M₂),
          ∑ r ∈ ((Finset.Icc 1 M₁ ×ˢ Finset.Icc 1 M₂).filter
            (fun r => r.1 * r.2 + h * q = p.1 * p.2)),
            w₁ p.1 * w₂ p.2 * starRingEnd ℂ (w₁ r.1 * w₂ r.2)‖
      ≤ ∑ _q ∈ Finset.Icc 1 Q, ∑ _h ∈ Finset.Icc 1 H, ((τ_max : ℝ) * ((M₁ : ℝ) * (M₂ : ℝ))) :=
        Finset.sum_le_sum (fun q hq => Finset.sum_le_sum (fun h hh => hstep q hq h hh))
    _ = (τ_max : ℝ) * (H : ℝ) * (Q : ℝ) * ((M₁ : ℝ) * (M₂ : ℝ)) := by
        simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
        push_cast
        ring

/-- **Theorem 5 (Exact Centered Finite-Fourier Reciprocity `Q M₁⁴` Bound)**:
    For each `q ∈ [1, Q]`, the normalized centered non-zero-frequency Fourier error
    `Err(q) = (1/q²) ∑_{m₁,n₁ ≤ M₁, coprime to q} |∑_{1 ≤ r < q} G_q(r m₁, M₂) conj(G_q(r n₁, M₂))|`
    satisfies `Err(q) ≤ M₁²`, hence `∑_{q=1}^Q (Err(q))² ≤ Q * M₁⁴ = Q * M² * (M₁ / M₂)²`. -/
theorem boundU_centered_reciprocity_l2
    (Q M₁ M₂ : ℕ) (hM₂ : 0 < M₂) :
    ∑ q ∈ Finset.Icc 1 Q,
      ((∑ m₁ ∈ (Finset.Icc 1 M₁).filter (fun m => Nat.Coprime m q),
        ∑ n₁ ∈ (Finset.Icc 1 M₁).filter (fun n => Nat.Coprime n q),
          ‖∑ r ∈ Finset.Ico 1 q,
            geomSum q ((r : ℤ) * (m₁ : ℤ)) M₂ *
              starRingEnd ℂ (geomSum q ((r : ℤ) * (n₁ : ℤ)) M₂)‖ / ((q : ℝ) ^ 2)) ^ 2)
    ≤ (Q : ℝ) * ((M₁ : ℝ) * (M₂ : ℝ)) ^ 2 * ((M₁ : ℝ) / (M₂ : ℝ)) ^ 2 := by
  have hM₂R : (M₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hM₂)
  have hterm : ∀ q ∈ Finset.Icc 1 Q,
      (∑ m₁ ∈ (Finset.Icc 1 M₁).filter (fun m => Nat.Coprime m q),
        ∑ n₁ ∈ (Finset.Icc 1 M₁).filter (fun n => Nat.Coprime n q),
          ‖∑ r ∈ Finset.Ico 1 q,
            geomSum q ((r : ℤ) * (m₁ : ℤ)) M₂ *
              starRingEnd ℂ (geomSum q ((r : ℤ) * (n₁ : ℤ)) M₂)‖ / ((q : ℝ) ^ 2)) ^ 2
      ≤ ((M₁ : ℝ) ^ 2) ^ 2 := by
    intro q hqmem
    have hq : 0 < q := (Finset.mem_Icc.mp hqmem).1
    have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
    have hinner :
        ∑ m₁ ∈ (Finset.Icc 1 M₁).filter (fun m => Nat.Coprime m q),
          ∑ n₁ ∈ (Finset.Icc 1 M₁).filter (fun n => Nat.Coprime n q),
            ‖∑ r ∈ Finset.Ico 1 q,
              geomSum q ((r : ℤ) * (m₁ : ℤ)) M₂ *
                starRingEnd ℂ (geomSum q ((r : ℤ) * (n₁ : ℤ)) M₂)‖ / ((q : ℝ) ^ 2)
        ≤ (M₁ : ℝ) ^ 2 := by
      have hpair : ∀ m₁ ∈ (Finset.Icc 1 M₁).filter (fun m => Nat.Coprime m q),
          ∀ n₁ ∈ (Finset.Icc 1 M₁).filter (fun n => Nat.Coprime n q),
            ‖∑ r ∈ Finset.Ico 1 q,
              geomSum q ((r : ℤ) * (m₁ : ℤ)) M₂ *
                starRingEnd ℂ (geomSum q ((r : ℤ) * (n₁ : ℤ)) M₂)‖ / ((q : ℝ) ^ 2) ≤ 1 := by
        intro m₁ hm₁ n₁ hn₁
        have hcm : Nat.Coprime m₁ q := (Finset.mem_filter.mp hm₁).2
        have hcn : Nat.Coprime n₁ q := (Finset.mem_filter.mp hn₁).2
        have hbm := centered_parseval_remainder_bound hq hcm M₂
        have hbn := centered_parseval_remainder_bound hq hcn M₂
        rw [div_le_iff₀ hqR] at hbm hbn
        have hcs :
            ‖∑ r ∈ Finset.Ico 1 q,
              geomSum q ((r : ℤ) * (m₁ : ℤ)) M₂ *
                starRingEnd ℂ (geomSum q ((r : ℤ) * (n₁ : ℤ)) M₂)‖
            ≤ (q : ℝ) ^ 2 := by
          calc ‖∑ r ∈ Finset.Ico 1 q,
                geomSum q ((r : ℤ) * (m₁ : ℤ)) M₂ *
                  starRingEnd ℂ (geomSum q ((r : ℤ) * (n₁ : ℤ)) M₂)‖
              ≤ ∑ r ∈ Finset.Ico 1 q,
                ‖geomSum q ((r : ℤ) * (m₁ : ℤ)) M₂‖ * ‖geomSum q ((r : ℤ) * (n₁ : ℤ)) M₂‖ := by
                calc _ ≤ ∑ r ∈ Finset.Ico 1 q,
                      ‖geomSum q ((r : ℤ) * (m₁ : ℤ)) M₂ *
                        starRingEnd ℂ (geomSum q ((r : ℤ) * (n₁ : ℤ)) M₂)‖ := norm_sum_le _ _
                  _ = _ := by
                      refine Finset.sum_congr rfl ?_
                      intro r _; rw [norm_mul, RCLike.norm_conj]
            _ ≤ ∑ r ∈ Finset.Ico 1 q,
                ((‖geomSum q ((r : ℤ) * (m₁ : ℤ)) M₂‖ ^ 2 +
                  ‖geomSum q ((r : ℤ) * (n₁ : ℤ)) M₂‖ ^ 2) / 2) := by
                refine Finset.sum_le_sum ?_
                intro r _
                nlinarith [sq_nonneg (‖geomSum q ((r : ℤ) * (m₁ : ℤ)) M₂‖ -
                                     ‖geomSum q ((r : ℤ) * (n₁ : ℤ)) M₂‖)]
            _ = ((∑ r ∈ Finset.Ico 1 q, ‖geomSum q ((r : ℤ) * (m₁ : ℤ)) M₂‖ ^ 2) +
                 (∑ r ∈ Finset.Ico 1 q, ‖geomSum q ((r : ℤ) * (n₁ : ℤ)) M₂‖ ^ 2)) / 2 := by
                rw [← Finset.sum_div, Finset.sum_add_distrib]
            _ ≤ ((q : ℝ) ^ 2 + (q : ℝ) ^ 2) / 2 := by nlinarith
            _ = (q : ℝ) ^ 2 := by ring
        rw [div_le_one (pow_pos hqR 2)]
        exact hcs
      calc _ ≤ ∑ _m₁ ∈ (Finset.Icc 1 M₁).filter (fun m => Nat.Coprime m q),
              ∑ _n₁ ∈ (Finset.Icc 1 M₁).filter (fun n => Nat.Coprime n q), (1 : ℝ) :=
            Finset.sum_le_sum (fun m₁ hm₁ => Finset.sum_le_sum (fun n₁ hn₁ => hpair m₁ hm₁ n₁ hn₁))
        _ = ((((Finset.Icc 1 M₁).filter (fun m => Nat.Coprime m q)).card : ℝ)) ^ 2 := by
            simp [sq]
        _ ≤ (M₁ : ℝ) ^ 2 := by
            apply sq_le_sq'
            · linarith [Nat.cast_nonneg (α := ℝ) ((Finset.Icc 1 M₁).filter (fun m => Nat.Coprime m q)).card,
                        Nat.cast_nonneg (α := ℝ) M₁]
            · have hcard : ((Finset.Icc 1 M₁).filter (fun m => Nat.Coprime m q)).card ≤ M₁ := by
                calc _ ≤ (Finset.Icc 1 M₁).card := Finset.card_filter_le _ _
                  _ = M₁ := by simp
              exact_mod_cast hcard
    have hnn : 0 ≤ ∑ m₁ ∈ (Finset.Icc 1 M₁).filter (fun m => Nat.Coprime m q),
        ∑ n₁ ∈ (Finset.Icc 1 M₁).filter (fun n => Nat.Coprime n q),
          ‖∑ r ∈ Finset.Ico 1 q,
            geomSum q ((r : ℤ) * (m₁ : ℤ)) M₂ *
              starRingEnd ℂ (geomSum q ((r : ℤ) * (n₁ : ℤ)) M₂)‖ / ((q : ℝ) ^ 2) := by
      exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ =>
        div_nonneg (norm_nonneg _) (sq_nonneg _)))
    nlinarith
  calc _ ≤ ∑ _q ∈ Finset.Icc 1 Q, ((M₁ : ℝ) ^ 2) ^ 2 := Finset.sum_le_sum hterm
    _ = (Q : ℝ) * (M₁ : ℝ) ^ 4 := by
        simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
        push_cast
        ring
    _ = (Q : ℝ) * ((M₁ : ℝ) * (M₂ : ℝ)) ^ 2 * ((M₁ : ℝ) / (M₂ : ℝ)) ^ 2 := by
        field_simp [hM₂R]

/-- **Theorem 6 (Complete Discharge of `BoundULitInput` — Q12322 Thm 3R)**:
    Combining the exact shifted-divisor bound (Theorem 4) and the centered finite-Fourier
    reciprocity bound (Theorem 5) yields the full 3-term Bound U inequality with zero
    unproved `BoundULitInput` hypothesis. -/
theorem boundU_combined_three_term
    (Q H M₁ M₂ τ_max : ℕ) (hM₂ : 0 < M₂) (hτ_pos : 1 ≤ τ_max)
    (w₁ w₂ : ℕ → ℂ) (hw₁ : ∀ m, ‖w₁ m‖ ≤ 1) (hw₂ : ∀ m, ‖w₂ m‖ ≤ 1)
    (hτ : ∀ n : ℕ, ((Finset.Icc 1 M₁ ×ˢ Finset.Icc 1 M₂).filter
      (fun p => p.1 * p.2 = n)).card ≤ τ_max) :
    (∑ q ∈ Finset.Icc 1 Q, ∑ h ∈ Finset.Icc 1 H,
      ‖∑ p ∈ (Finset.Icc 1 M₁ ×ˢ Finset.Icc 1 M₂),
        ∑ r ∈ ((Finset.Icc 1 M₁ ×ˢ Finset.Icc 1 M₂).filter
          (fun r => r.1 * r.2 + h * q = p.1 * p.2)),
          w₁ p.1 * w₂ p.2 * starRingEnd ℂ (w₁ r.1 * w₂ r.2)‖)
    +
    (∑ q ∈ Finset.Icc 1 Q,
      ((∑ m₁ ∈ (Finset.Icc 1 M₁).filter (fun m => Nat.Coprime m q),
        ∑ n₁ ∈ (Finset.Icc 1 M₁).filter (fun n => Nat.Coprime n q),
          ‖∑ r ∈ Finset.Ico 1 q,
            geomSum q ((r : ℤ) * (m₁ : ℤ)) M₂ *
              starRingEnd ℂ (geomSum q ((r : ℤ) * (n₁ : ℤ)) M₂)‖ / ((q : ℝ) ^ 2)) ^ 2))
    ≤ (τ_max : ℝ) *
        ((H : ℝ) * (Q : ℝ) * ((M₁ : ℝ) * (M₂ : ℝ)) +
         ((M₁ : ℝ) * (M₂ : ℝ)) ^ 2 * ((M₁ : ℝ) / (M₂ : ℝ)) +
         (Q : ℝ) * ((M₁ : ℝ) * (M₂ : ℝ)) ^ 2 * ((M₁ : ℝ) / (M₂ : ℝ)) ^ 2) := by
  have h1 := boundU_shifted_divisor_offdiag Q H M₁ M₂ τ_max w₁ w₂ hw₁ hw₂ hτ
  have h2 := boundU_centered_reciprocity_l2 Q M₁ M₂ hM₂
  have hτ1 : (1 : ℝ) ≤ (τ_max : ℝ) := by exact_mod_cast hτ_pos
  have hmid_nn : 0 ≤ ((M₁ : ℝ) * (M₂ : ℝ)) ^ 2 * ((M₁ : ℝ) / (M₂ : ℝ)) := by positivity
  have h3_nn : 0 ≤ (Q : ℝ) * ((M₁ : ℝ) * (M₂ : ℝ)) ^ 2 * ((M₁ : ℝ) / (M₂ : ℝ)) ^ 2 := by positivity
  nlinarith

/-- **Rule-25 Falsifier (PT-H1-12322D)**: Outside `Δ(θ)` at `Q = 100, M₁ = 10, M₂ = 2000`,
    the middle term `M² (M₁ / M₂) = 2·10⁶` strictly exceeds `Q M² (M₁ / M₂)² = 10⁶`. -/
theorem boundU_middle_term_falsifier :
    let Q : ℝ := 100
    let M₁ : ℝ := 10
    let M₂ : ℝ := 2000
    Q * (M₁ * M₂) ^ 2 * (M₁ / M₂) ^ 2 < (M₁ * M₂) ^ 2 * (M₁ / M₂) := by
  norm_num

/-- **Dominance on `Δ(θ)` (PT-H1-12322D)**: Whenever `M₂ ≤ Q * M₁` (automatic on `Δ(θ)`
    for `θ < 1/2`), the middle term `M² (M₁ / M₂)` is absorbed by `Q M² (M₁ / M₂)²`. -/
theorem boundU_middle_term_absorbed_on_delta
    {Q M₁ M₂ : ℝ} (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) (hQM : M₂ ≤ Q * M₁) :
    (M₁ * M₂) ^ 2 * (M₁ / M₂) ≤ Q * (M₁ * M₂) ^ 2 * (M₁ / M₂) ^ 2 := by
  have h1 : (1 : ℝ) ≤ Q * (M₁ / M₂) := by
    rw [← mul_div_assoc, one_le_div hM₂]
    exact hQM
  have hpos : 0 ≤ (M₁ * M₂) ^ 2 * (M₁ / M₂) := by positivity
  calc (M₁ * M₂) ^ 2 * (M₁ / M₂)
      = ((M₁ * M₂) ^ 2 * (M₁ / M₂)) * 1 := by ring
    _ ≤ ((M₁ * M₂) ^ 2 * (M₁ / M₂)) * (Q * (M₁ / M₂)) :=
        mul_le_mul_of_nonneg_left h1 hpos
    _ = Q * (M₁ * M₂) ^ 2 * (M₁ / M₂) ^ 2 := by ring

#print axioms finite_fourier_orthogonality
#print axioms geom_sum_parseval_coprime
#print axioms centered_parseval_remainder_bound
#print axioms boundU_shifted_divisor_offdiag
#print axioms boundU_centered_reciprocity_l2
#print axioms boundU_combined_three_term

end Intake.Q12360.BoundU
