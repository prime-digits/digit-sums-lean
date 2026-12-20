import Mathlib
import DigitSums.H4.IntPUniformEq9Asm

/-!
# G2 pairs, eq9 (thread peq9): the counting leaves with savings before `P`

Ports of `claimP_eq9_count_good`, `claimP_eq9_bad_single`, `claimP_eq9_badpairs_both`,
`claimP_eq9_badpairs`, `claimP_eq9_count`: each statement now takes `d` and puts its exponents
(`θ`, `ρ`) before `∀ P, P.natDegree = d`; constants and thresholds stay after `P`.  The proofs are the
public ones (after `subst` of `P.natDegree = d`).
-/

open Finset Polynomial
open scoped Classical
set_option linter.unusedVariables false

namespace H4.IntPU

open H4.Int H4.IntP

noncomputable section

/-- `claimP_eq9_count_good` with `θ` before `P`. -/
theorem eq9_count_goodPU (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd0 : 3 ≤ d)
    (θY : ℝ) (hθY : 0 < θY) (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ P : ℤ[X], P.natDegree = d → ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ Y : ℝ, ((b : ℝ) ^ ν) ^ θY ≤ Y →
      ∀ (k k' : ℤ) (w : ℕ), (b : ℝ) ^ w ≤ ((b : ℝ) ^ ν) ^ (0.9 : ℝ) → ∀ k1 k2 : ℕ,
        (∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ ((b : ℝ) ^ ν) ^ ρ →
          ¬ ((b : ℤ) ^ w ∣ (q : ℤ) * claimP_eq9_topA P k k' k1 k2)) →
        (((Finset.range (4 * b * b ^ ν)).filter (fun x : ℕ => ¬ (Y ^ (-(1 / 4 : ℝ)) ≤
            dist1 (((k : ℝ) * (((derivative (Pk P k1)).eval (x : ℤ) : ℤ) : ℝ) +
              (k' : ℝ) * (((derivative (Pk P k2)).eval (x : ℤ) : ℤ) : ℝ)) / (b : ℝ) ^ w)))).card
            : ℝ) ≤ 16 * ((b : ℝ) ^ ν) ^ (-θ) * ((4 * b * b ^ ν : ℕ) : ℝ) := by
  set h : ℕ := d - 1 with hh
  have hh2 : 2 ≤ h := by omega
  obtain ⟨C0, K0, hC0, hK0, hPAC⟩ := H4.poly_arc_count h (by omega)
  have hdR : (3 : ℝ) ≤ d := by exact_mod_cast hd0
  have hh2R : (2 : ℝ) ≤ h := by exact_mod_cast hh2
  have hhR : (h : ℝ) ≤ d := by exact_mod_cast (by omega : h ≤ d)
  set τ : ℝ := min (min (θY / (1000 * (K0 + d))) (1 / (4 * (K0 + d))))
    (ρ / (2 * (K0 + 1))) with hτdef
  have hKd : 0 < K0 + d := by positivity
  have hτ : 0 < τ := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  have hτ2 : τ * (K0 + h) ≤ 1 / 4 := by
    have h1 : τ ≤ 1 / (4 * (K0 + d)) := (min_le_left _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  have hτK : τ * K0 ≤ 1 / 4 := by nlinarith
  have hτρ : τ * (K0 + 1) ≤ ρ / 2 := by
    have h1 : τ ≤ ρ / (2 * (K0 + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  refine ⟨min (θY / 4) (τ / 2), lt_min (by positivity) (by positivity), ?_⟩
  intro P hPd
  subst hPd
  have hd : 3 ≤ P.natDegree := hd0
  obtain ⟨n1, H1⟩ := claim_eq9_tend b hb τ hτ 2
  obtain ⟨n2, H2⟩ := claim_eq9_tend b hb (1 / 2) (by norm_num) C0
  obtain ⟨n3, H3⟩ := claim_eq9_tend b hb (ρ / 2) (by positivity) C0
  refine ⟨max n1 (max n2 n3), fun ν hν Y hY k k' w hbw k1 k2 hgood => ?_⟩
  set X : ℝ := (b : ℝ) ^ ν with hXdef
  have hX00 : 0 ≤ X := by positivity
  have hXT : 2 ≤ X ^ τ := H1 ν (le_trans (le_max_left _ _) hν)
  have hX1 : 1 < X := by
    by_contra hc
    push_neg at hc
    have := Real.rpow_le_one hX00 hc hτ.le
    linarith
  have hX0 : 0 < X := by linarith
  have hC0X : C0 ≤ X ^ (1 / 2 : ℝ) :=
    H2 ν (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν)
  have hC0ρ : C0 ≤ X ^ (ρ / 2) :=
    H3 ν (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hν)
  set T : ℝ := X ^ τ with hT
  set Hn : ℕ := ⌊X ^ τ⌋₊ with hHn
  have hH1 : 1 ≤ Hn := Nat.le_floor (by push_cast; linarith)
  have hHle : (Hn : ℝ) ≤ X ^ τ := Nat.floor_le (by positivity)
  have hHlt : X ^ τ < Hn + 1 := Nat.lt_floor_add_one _
  set N : ℕ := 4 * b * b ^ ν with hNdef
  have hbR : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hN : (N : ℝ) = 4 * b * X := by rw [hNdef]; push_cast; rfl
  have hNX : 4 * X ≤ (N : ℝ) := by rw [hN]; nlinarith
  have hTK : T ^ K0 = X ^ (τ * K0) := by rw [hT, ← Real.rpow_mul hX0.le]
  have hrp : ∀ e1 e2 : ℝ, e1 ≤ e2 → X ^ e1 ≤ X ^ e2 := fun e1 e2 he =>
    Real.rpow_le_rpow_of_exponent_le hX1.le he
  have hcond1 : C0 * T ^ K0 ≤ N := by
    rw [hTK]
    have a := hrp _ _ hτK
    calc C0 * X ^ (τ * K0) ≤ X ^ (1 / 2 : ℝ) * X ^ (1 / 4 : ℝ) :=
          mul_le_mul hC0X a (by positivity) (by positivity)
      _ = X ^ (3 / 4 : ℝ) := by rw [← Real.rpow_add hX0]; norm_num
      _ ≤ X ^ (1 : ℝ) := hrp _ _ (by norm_num)
      _ ≤ N := by rw [Real.rpow_one]; linarith
  -- coefficients
  set c : ℕ → ℝ := fun i => ((k : ℝ) * (((derivative (Pk P k1)).coeff i : ℤ) : ℝ) +
    (k' : ℝ) * (((derivative (Pk P k2)).coeff i : ℤ) : ℝ)) / (b : ℝ) ^ w with hc
  have hpoly : ∀ x : ℕ, ((k : ℝ) * (((derivative (Pk P k1)).eval (x : ℤ) : ℤ) : ℝ) +
      (k' : ℝ) * (((derivative (Pk P k2)).eval (x : ℤ) : ℤ) : ℝ)) / (b : ℝ) ^ w =
      ∑ i ∈ Finset.range (h + 1), c i * (x : ℝ) ^ i - 0 := by
    intro x
    rw [Polynomial.eval_eq_sum_range' (n := h + 1) (p := derivative (Pk P k1)) (by
      have := claimP_eq9_natDegree_dPk P k1; omega)]
    rw [Polynomial.eval_eq_sum_range' (n := h + 1) (p := derivative (Pk P k2)) (by
      have := claimP_eq9_natDegree_dPk P k2; omega)]
    push_cast
    rw [sub_zero, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hc]
    ring
  -- Diophantine condition
  have hdio : ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ C0 * T ^ K0 * Hn →
      C0 * T ^ K0 * Hn ^ h / (N : ℝ) ^ h < dist1 (q * c h) := by
    intro q hq1 hq
    have hqX : (q : ℝ) ≤ X ^ ρ := by
      calc (q : ℝ) ≤ C0 * T ^ K0 * Hn := hq
        _ ≤ X ^ (ρ / 2) * X ^ (τ * K0) * X ^ τ := by rw [hTK]; gcongr
        _ = X ^ (ρ / 2 + τ * (K0 + 1)) := by
            rw [← Real.rpow_add hX0, ← Real.rpow_add hX0]; ring_nf
        _ ≤ X ^ ρ := hrp _ _ (by linarith)
    have hnd := hgood q hq1 hqX
    set m : ℤ := (q : ℤ) * claimP_eq9_topA P k k' k1 k2 with hm
    set Bn : ℤ := (b : ℤ) ^ w with hBn
    have hBpos : 0 < Bn := by rw [hBn]; positivity
    have hBnR : ((Bn : ℤ) : ℝ) = (b : ℝ) ^ w := by rw [hBn]; push_cast; rfl
    have hd1 := claimP_eq9_dist1_ndvd m Bn hBpos hnd
    have heq : (q : ℝ) * c h = (m : ℝ) / (Bn : ℝ) := by
      rw [hBnR, hm, hc]; unfold claimP_eq9_topA; push_cast; ring
    rw [heq]
    refine lt_of_lt_of_le ?_ hd1
    have hHh : (Hn : ℝ) ^ h ≤ X ^ (τ * h) := by
      calc (Hn : ℝ) ^ h ≤ (X ^ τ) ^ h := pow_le_pow_left₀ (Nat.cast_nonneg _) hHle h
        _ = X ^ (τ * h) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hX0.le]
    have hNh : X ^ (2 : ℝ) ≤ (N : ℝ) ^ h := by
      calc X ^ (2 : ℝ) = X ^ (2 : ℕ) := by norm_cast
        _ ≤ X ^ h := pow_le_pow_right₀ hX1.le hh2
        _ ≤ (N : ℝ) ^ h := pow_le_pow_left₀ hX0.le (by linarith) h
    have hX2 : 0 < X ^ (2 : ℝ) := by positivity
    have hlhs : C0 * T ^ K0 * Hn ^ h / (N : ℝ) ^ h ≤ X ^ (-(5 / 4 : ℝ)) := by
      rw [div_le_iff₀ (lt_of_lt_of_le hX2 hNh), hTK]
      calc C0 * X ^ (τ * K0) * (Hn : ℝ) ^ h ≤ X ^ (1 / 2 : ℝ) * X ^ (τ * K0) * X ^ (τ * h) := by
            gcongr
        _ = X ^ (1 / 2 + τ * K0 + τ * h) := by rw [Real.rpow_add hX0, Real.rpow_add hX0]
        _ ≤ X ^ (3 / 4 : ℝ) := hrp _ _ (by nlinarith)
        _ = X ^ (-(5 / 4 : ℝ)) * X ^ (2 : ℝ) := by rw [← Real.rpow_add hX0]; norm_num
        _ ≤ X ^ (-(5 / 4 : ℝ)) * (N : ℝ) ^ h := by gcongr
    have hlt : X ^ (-(5 / 4 : ℝ)) < X ^ (-(0.9 : ℝ)) :=
      Real.rpow_lt_rpow_of_exponent_lt hX1 (by norm_num)
    have hgeB : X ^ (-(0.9 : ℝ)) ≤ 1 / (Bn : ℝ) := by
      rw [hBnR, Real.rpow_neg hX0.le, one_div]
      exact inv_anti₀ (by positivity) hbw
    linarith
  have hcount := hPAC N Hn T (Y ^ (-(1 / 4 : ℝ))) 0 c hXT hcond1 hH1
    (Real.rpow_nonneg (le_trans (Real.rpow_nonneg hX00 _) hY) _) hdio
  have hsub : ((Finset.range N).filter (fun x : ℕ => ¬ (Y ^ (-(1 / 4 : ℝ)) ≤
      dist1 (((k : ℝ) * (((derivative (Pk P k1)).eval (x : ℤ) : ℤ) : ℝ) +
        (k' : ℝ) * (((derivative (Pk P k2)).eval (x : ℤ) : ℤ) : ℝ)) / (b : ℝ) ^ w)))).card ≤
      ((Finset.range N).filter (fun t : ℕ =>
        dist1 (∑ i ∈ Finset.range (h + 1), c i * (t : ℝ) ^ i - 0) ≤ Y ^ (-(1 / 4 : ℝ)))).card := by
    refine Finset.card_le_card fun x hx => ?_
    simp only [Finset.mem_filter] at hx ⊢
    refine ⟨hx.1, ?_⟩
    rw [← hpoly x]
    push_neg at hx
    exact hx.2.le
  have hsubR := (Nat.cast_le (α := ℝ)).2 hsub
  have hNpos : (0 : ℝ) < N := by linarith
  set θ := min (θY / 4) (τ / 2) with hθ
  have hY0 : 0 < X ^ θY := by positivity
  have hη : Y ^ (-(1 / 4 : ℝ)) ≤ X ^ (-θ) := by
    calc Y ^ (-(1 / 4 : ℝ)) ≤ (X ^ θY) ^ (-(1 / 4 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos hY0 hY (by norm_num)
      _ = X ^ (-(θY / 4)) := by rw [← Real.rpow_mul hX0.le]; ring_nf
      _ ≤ X ^ (-θ) := hrp _ _ (by have := min_le_left (θY / 4) (τ / 2); linarith)
  have hHinv : 8 / ((Hn : ℝ) + 1) ≤ 8 * X ^ (-θ) := by
    have e1 : 8 / ((Hn : ℝ) + 1) ≤ 8 / X ^ τ :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) hHlt.le
    have e2 : 8 / X ^ τ = 8 * X ^ (-τ) := by rw [Real.rpow_neg hX0.le]; ring
    have e3 : X ^ (-τ) ≤ X ^ (-θ) := hrp _ _ (by have := min_le_right (θY / 4) (τ / 2); linarith)
    linarith
  have hlog : 2 * (1 + Real.log Hn) / T ≤ 6 * X ^ (-θ) := by
    have hl := Real.log_le_rpow_div (Nat.cast_nonneg Hn) (by norm_num : (0 : ℝ) < 1 / 2)
    have hs : (Hn : ℝ) ^ (1 / 2 : ℝ) ≤ X ^ (τ / 2) := by
      calc (Hn : ℝ) ^ (1 / 2 : ℝ) ≤ (X ^ τ) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hHle (by norm_num)
        _ = X ^ (τ / 2) := by rw [← Real.rpow_mul hX0.le]; ring_nf
    have h1 : 1 ≤ X ^ (τ / 2) := Real.one_le_rpow hX1.le (by positivity)
    have hTpos : 0 < T := by positivity
    have hsplit : T = X ^ (τ / 2) * X ^ (τ / 2) := by rw [hT, ← Real.rpow_add hX0]; ring_nf
    have e3 : X ^ (-(τ / 2)) ≤ X ^ (-θ) :=
      hrp _ _ (by have := min_le_right (θY / 4) (τ / 2); linarith)
    have e4 : X ^ (-(τ / 2)) * X ^ (τ / 2) = 1 := by
      rw [← Real.rpow_add hX0]; simp
    rw [div_le_iff₀ hTpos, hsplit]
    have : 2 * (1 + Real.log Hn) ≤ 6 * X ^ (τ / 2) := by
      have : Real.log Hn ≤ 2 * X ^ (τ / 2) := by
        calc Real.log Hn ≤ (Hn : ℝ) ^ (1 / 2 : ℝ) / (1 / 2) := hl
          _ ≤ X ^ (τ / 2) / (1 / 2) := by gcongr
          _ = 2 * X ^ (τ / 2) := by ring
      linarith
    have hp : 0 < X ^ (τ / 2) := by positivity
    calc 2 * (1 + Real.log Hn) ≤ 6 * X ^ (τ / 2) := this
      _ = 6 * (X ^ (-(τ / 2)) * X ^ (τ / 2)) * X ^ (τ / 2) := by rw [e4]; ring
      _ ≤ 6 * (X ^ (-θ) * X ^ (τ / 2)) * X ^ (τ / 2) := by gcongr
      _ = 6 * X ^ (-θ) * (X ^ (τ / 2) * X ^ (τ / 2)) := by ring
  have hX : 0 ≤ X ^ (-θ) := by positivity
  calc _ ≤ _ := hsubR
    _ ≤ 2 * Y ^ (-(1 / 4 : ℝ)) * N + 8 * N / ((Hn : ℝ) + 1) + 2 * N * (1 + Real.log Hn) / T :=
        hcount
    _ = (2 * Y ^ (-(1 / 4 : ℝ)) + 8 / ((Hn : ℝ) + 1) + 2 * (1 + Real.log Hn) / T) * N := by
        field_simp
    _ ≤ (2 * X ^ (-θ) + 8 * X ^ (-θ) + 6 * X ^ (-θ)) * N := by gcongr
    _ = 16 * X ^ (-θ) * N := by ring


/-- `claimP_eq9_bad_single` with `ρ, θ` before `P`. -/
theorem eq9_bad_singlePU (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd0 : 3 ≤ d) (u : ℝ)
    (hu : 0 < u) (θY : ℝ) (hθY : 0 < θY) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ θ : ℝ, 0 < θ ∧ ∀ P : ℤ[X], P.natDegree = d → ∃ C : ℝ, 0 ≤ C ∧ ∀ ν : ℕ,
      ∀ K, Kok b u ν K → ∀ Y : ℝ, ((b : ℝ) ^ ν) ^ θY ≤ Y → ∀ (k : ℤ) (w : ℕ),
        k ≠ 0 → |(k : ℝ)| * Y ^ (0.008 : ℝ) ≤ (b : ℝ) ^ w →
        (((Finset.Ico K (2 * K)).filter (fun y : ℕ =>
          ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ ((b : ℝ) ^ ν) ^ ρ ∧
            (b : ℤ) ^ w ∣ (q : ℤ) * (k * (derivative (Pk P y)).coeff (P.natDegree - 1)))).card
            : ℝ) ≤ C * ((b : ℝ) ^ ν) ^ (-θ) * (K : ℝ) := by
  have hd1 : 1 ≤ d := by omega
  have hdR : (3 : ℝ) ≤ d := by exact_mod_cast hd0
  set a : ℝ := 0.008 * θY with ha
  have ha0 : 0 < a := by positivity
  set ρ : ℝ := a / (4 * d) with hρ
  have hρ0 : 0 < ρ := by positivity
  refine ⟨ρ, hρ0, a / (2 * d), by positivity, ?_⟩
  intro P hPd
  subst hPd
  have hd : 3 ≤ P.natDegree := hd0
  set d := P.natDegree with hdd
  have hlead0 : P.leadingCoeff ≠ 0 := by
    intro h; rw [Polynomial.leadingCoeff_eq_zero] at h
    have : P.natDegree = 0 := by rw [h, Polynomial.natDegree_zero]
    omega
  set L0 : ℕ := P.leadingCoeff.natAbs * d with hL0
  have hL01 : 1 ≤ L0 := by
    have : 1 ≤ P.leadingCoeff.natAbs := Int.natAbs_pos.2 hlead0
    rw [hL0]; nlinarith
  refine ⟨2 * L0, by positivity, fun ν K hK Y hY k w hk hkw => ?_⟩
  set X : ℝ := (b : ℝ) ^ ν with hX
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
  have hX1 : 1 ≤ X := one_le_pow₀ hb1
  have hX0 : 0 < X := by linarith
  have hK1 : 1 ≤ K := Kok_one_le hb hu hK
  have hKR : (1 : ℝ) ≤ K := by exact_mod_cast hK1
  have hkabs : (1 : ℝ) ≤ |(k : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hk
  have hYa : X ^ a ≤ Y ^ (0.008 : ℝ) := by
    calc X ^ a = (X ^ θY) ^ (0.008 : ℝ) := by rw [← Real.rpow_mul hX0.le, ha]; ring_nf
      _ ≤ Y ^ (0.008 : ℝ) := Real.rpow_le_rpow (by positivity) hY (by norm_num)
  set Qn : ℕ := ⌊X ^ ρ⌋₊ with hQn
  have hQn : (Qn : ℝ) ≤ X ^ ρ := Nat.floor_le (by positivity)
  set E : ℝ := 2 * (K : ℝ) * (L0 : ℝ) * X ^ (-((a - ρ) / d)) with hE
  -- per multiplier q
  have hper : ∀ q ∈ Finset.Icc 1 Qn, (((Finset.Ico K (2 * K)).filter (fun y : ℕ =>
      (b : ℤ) ^ w ∣ (q : ℤ) * (k * (derivative (Pk P y)).coeff (P.natDegree - 1)))).card : ℝ)
      ≤ E := by
    intro q hq
    have hq1 : 1 ≤ q := (Finset.mem_Icc.1 hq).1
    have hqX : (q : ℝ) ≤ X ^ ρ := le_trans (by exact_mod_cast (Finset.mem_Icc.1 hq).2) hQn
    set A : ℕ := q * k.natAbs * L0 with hA
    have hA1 : 1 ≤ A := by
      have : 1 ≤ k.natAbs := Int.natAbs_pos.2 hk
      rw [hA]; have := Nat.mul_le_mul (Nat.mul_le_mul hq1 this) hL01; simpa using this
    set g : ℕ := b ^ w with hg
    have hg0 : g ≠ 0 := by rw [hg]; positivity
    set c : ℕ := Nat.gcd g A with hc
    have hc0 : 0 < c := Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hg0)
    set g1 : ℕ := g / c with hg1
    have hg1c : g1 * c = g := Nat.div_mul_cancel (Nat.gcd_dvd_left g A)
    have hg10 : g1 ≠ 0 := by intro h; rw [h, zero_mul] at hg1c; exact hg0 hg1c.symm
    obtain ⟨g2, hg20, hg2d, hg2y⟩ := claimP_eq9_rootmod g1 d hg10 hd1
    -- lower bound for g1
    have hcA : (c : ℝ) ≤ A := by exact_mod_cast Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right g A)
    have hAR : (A : ℝ) ≤ X ^ ρ * |(k : ℝ)| * L0 := by
      have hkn : ((k.natAbs : ℕ) : ℝ) = |(k : ℝ)| := by
        rw [Nat.cast_natAbs, Int.cast_abs]
      rw [hA]; push_cast
      rw [hkn]
      gcongr
    have hgR : ((g : ℕ) : ℝ) = (b : ℝ) ^ w := by rw [hg]; push_cast; rfl
    have hg1R : X ^ (a - ρ) / L0 ≤ (g1 : ℝ) := by
      have e1 : (g1 : ℝ) * c = (b : ℝ) ^ w := by rw [← hgR]; exact_mod_cast hg1c
      have hcpos : (0 : ℝ) < c := by exact_mod_cast hc0
      have hL0R : (0 : ℝ) < L0 := by exact_mod_cast hL01
      have e2 : |(k : ℝ)| * X ^ a ≤ (g1 : ℝ) * c := by
        rw [e1]; refine le_trans ?_ hkw; gcongr
      have e3 : (g1 : ℝ) * c ≤ (g1 : ℝ) * (X ^ ρ * |(k : ℝ)| * L0) := by
        gcongr; exact hcA.trans hAR
      have e4 : X ^ (a - ρ) * X ^ ρ = X ^ a := by rw [← Real.rpow_add hX0]; ring_nf
      rw [div_le_iff₀ hL0R]
      have hXρ : 0 < X ^ ρ := by positivity
      have : |(k : ℝ)| * X ^ ρ * (X ^ (a - ρ)) ≤ |(k : ℝ)| * X ^ ρ * ((g1 : ℝ) * L0) := by
        nlinarith
      have hkρ : 0 < |(k : ℝ)| * X ^ ρ := by positivity
      exact le_of_mul_le_mul_left this hkρ
    have hg2R : (X ^ (a - ρ) / L0) ^ ((d : ℝ)⁻¹) ≤ (g2 : ℝ) := by
      have h1 : (X ^ (a - ρ) / L0) ≤ (g2 : ℝ) ^ d :=
        hg1R.trans (by exact_mod_cast hg2d)
      have h2 := Real.rpow_le_rpow (by positivity) h1 (by positivity : (0 : ℝ) ≤ (d : ℝ)⁻¹)
      rwa [Real.pow_rpow_inv_natCast (Nat.cast_nonneg _) (by omega)] at h2
    have hg2pos : (0 : ℝ) < g2 := by exact_mod_cast Nat.pos_of_ne_zero hg20
    -- the count
    have hsub : (Finset.Ico K (2 * K)).filter (fun y : ℕ =>
        (b : ℤ) ^ w ∣ (q : ℤ) * (k * (derivative (Pk P y)).coeff (P.natDegree - 1))) ⊆
        (Finset.Ioc 0 (2 * K)).filter (fun y => g2 ∣ y) := by
      intro y hy
      simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Ioc] at hy ⊢
      obtain ⟨⟨hy1, hy2⟩, hdv⟩ := hy
      refine ⟨⟨by omega, by omega⟩, hg2y y (by omega) ?_⟩
      rw [claimP_eq9_coeff_top P (by omega) y] at hdv
      have hdvN : g ∣ A * y ^ d := by
        have := Int.natAbs_dvd_natAbs.2 hdv
        rw [hg]
        have e : ((q : ℤ) * (k * (P.leadingCoeff * (d : ℤ) * (y : ℤ) ^ d))).natAbs =
            A * y ^ d := by
          rw [hA, hL0]; simp [Int.natAbs_mul, Int.natAbs_pow]; ring
        rw [e] at this
        simpa [Int.natAbs_pow] using this
      -- divide by the gcd
      obtain ⟨A1, hA1e⟩ := Nat.gcd_dvd_right g A
      have hcop : Nat.Coprime g1 A1 := by
        have := Nat.coprime_div_gcd_div_gcd (m := g) (n := A) hc0
        have hA1' : A / c = A1 := by
          rw [show A = c * A1 from hA1e]; exact Nat.mul_div_cancel_left _ hc0
        rw [hA1'] at this
        exact this
      have h1 : g1 * c ∣ (A1 * y ^ d) * c := by
        rw [hg1c]
        have : A * y ^ d = (A1 * y ^ d) * c := by
          rw [show A = c * A1 from hA1e]; ring
        rw [← this]; exact hdvN
      have h2 : g1 ∣ A1 * y ^ d := Nat.dvd_of_mul_dvd_mul_right hc0 h1
      exact hcop.dvd_of_dvd_mul_left h2
    have hcnt := Finset.card_le_card hsub
    rw [Nat.Ioc_filter_dvd_card_eq_div] at hcnt
    have hcntR : (((Finset.Ico K (2 * K)).filter (fun y : ℕ =>
        (b : ℤ) ^ w ∣ (q : ℤ) * (k * (derivative (Pk P y)).coeff (P.natDegree - 1)))).card : ℝ)
        ≤ 2 * (K : ℝ) / g2 := by
      refine le_trans ((Nat.cast_le (α := ℝ)).2 hcnt) ?_
      rw [le_div_iff₀ hg2pos]
      have := Nat.div_mul_le_self (2 * K) g2
      exact_mod_cast this
    refine hcntR.trans ?_
    -- 2K/g2 ≤ E
    have hL0R : (1 : ℝ) ≤ L0 := by exact_mod_cast hL01
    have e5 : (X ^ (a - ρ) / L0) ^ ((d : ℝ)⁻¹) =
        X ^ ((a - ρ) / d) / (L0 : ℝ) ^ ((d : ℝ)⁻¹) := by
      rw [Real.div_rpow (by positivity) (by positivity), ← Real.rpow_mul hX0.le]; ring_nf
    have e6 : (L0 : ℝ) ^ ((d : ℝ)⁻¹) ≤ L0 :=
      Real.rpow_le_self_of_one_le hL0R (by
        rw [inv_le_one₀ (by positivity)]; exact_mod_cast hd1)
    have hpos : 0 < X ^ ((a - ρ) / d) / (L0 : ℝ) ^ ((d : ℝ)⁻¹) := by positivity
    rw [div_le_iff₀ hg2pos, hE]
    have hneg : X ^ (-((a - ρ) / d)) * X ^ ((a - ρ) / d) = 1 := by
      rw [← Real.rpow_add hX0]; simp
    calc 2 * (K : ℝ) = 2 * (K : ℝ) * (X ^ (-((a - ρ) / d)) * X ^ ((a - ρ) / d)) := by
          rw [hneg, mul_one]
      _ = 2 * (K : ℝ) * X ^ (-((a - ρ) / d)) *
          ((X ^ ((a - ρ) / d) / (L0 : ℝ) ^ ((d : ℝ)⁻¹)) * (L0 : ℝ) ^ ((d : ℝ)⁻¹)) := by
          field_simp
      _ ≤ 2 * (K : ℝ) * X ^ (-((a - ρ) / d)) * ((g2 : ℝ) * L0) := by
          gcongr
          · exact e5 ▸ hg2R
      _ = _ := by ring
  -- union over q
  have hsubU : (Finset.Ico K (2 * K)).filter (fun y : ℕ =>
      ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ X ^ ρ ∧
        (b : ℤ) ^ w ∣ (q : ℤ) * (k * (derivative (Pk P y)).coeff (P.natDegree - 1))) ⊆
      (Finset.Icc 1 Qn).biUnion (fun q => (Finset.Ico K (2 * K)).filter (fun y : ℕ =>
        (b : ℤ) ^ w ∣ (q : ℤ) * (k * (derivative (Pk P y)).coeff (P.natDegree - 1)))) := by
    intro y hy
    simp only [Finset.mem_filter] at hy
    obtain ⟨hy, q, hq1, hqX, hdv⟩ := hy
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨q, ⟨hq1, Nat.le_floor hqX⟩, hy, hdv⟩
  have hU := (Finset.card_le_card hsubU).trans Finset.card_biUnion_le
  have hUR : (((Finset.Ico K (2 * K)).filter (fun y : ℕ =>
      ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ X ^ ρ ∧
        (b : ℤ) ^ w ∣ (q : ℤ) * (k * (derivative (Pk P y)).coeff (P.natDegree - 1)))).card : ℝ)
      ≤ (Qn : ℝ) * E := by
    refine le_trans ((Nat.cast_le (α := ℝ)).2 hU) ?_
    push_cast
    refine (Finset.sum_le_sum hper).trans ?_
    rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    push_cast
    simp
  refine hUR.trans ?_
  have hE0 : 0 ≤ E := by positivity
  have hexp : X ^ ρ * X ^ (-((a - ρ) / d)) ≤ X ^ (-(a / (2 * d))) := by
    rw [← Real.rpow_add hX0]
    refine Real.rpow_le_rpow_of_exponent_le hX1 ?_
    have hd0 : (0 : ℝ) < d := by linarith
    rw [hρ]
    rw [show a / (4 * d) + -((a - a / (4 * d)) / d) = a / d * (1 / 4 - 1 + 1 / (4 * d)) by
      field_simp; ring]
    rw [show -(a / (2 * d)) = a / d * (-(1 / 2)) by ring]
    have had : 0 ≤ a / d := by positivity
    have h4 : 1 / (4 * (d : ℝ)) ≤ 1 / 12 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    nlinarith
  calc (Qn : ℝ) * E ≤ X ^ ρ * E := by gcongr
    _ = 2 * L0 * (X ^ ρ * X ^ (-((a - ρ) / d))) * K := by rw [hE]; ring
    _ ≤ 2 * L0 * X ^ (-(a / (2 * d))) * K := by gcongr
    _ = _ := by push_cast; ring

/-- `claimP_eq9_badpairs_both` with `ρ, θ` before `P`. -/
theorem eq9_badpairs_bothPU (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd0 : 3 ≤ d) (u : ℝ)
    (hu : 0 < u) (θY : ℝ) (hθY : 0 < θY) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ θ : ℝ, 0 < θ ∧ ∀ P : ℤ[X], P.natDegree = d → ∃ C : ℝ, 0 ≤ C ∧
      ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
      ∀ K, Kok b u ν K → ∀ Y : ℝ, ((b : ℝ) ^ ν) ^ θY ≤ Y → ∀ (k k' : ℤ) (w : ℕ),
        k ≠ 0 → k' ≠ 0 → (|(k : ℝ)| + |(k' : ℝ)|) * Y ^ (0.008 : ℝ) ≤ (b : ℝ) ^ w →
        ((((Finset.Ico K (2 * K)) ×ˢ (Finset.Ico K (2 * K))).filter (fun p : ℕ × ℕ =>
          ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ ((b : ℝ) ^ ν) ^ ρ ∧
            (b : ℤ) ^ w ∣ (q : ℤ) * claimP_eq9_topA P k k' p.1 p.2)).card : ℝ)
          ≤ C * ((b : ℝ) ^ ν) ^ (-θ) * (K : ℝ) ^ 2 := by
  set a0 : ℝ := 0.008 * θY with ha0
  have ha00 : 0 < a0 := by positivity
  obtain ⟨θf, hθf, νf, Hf⟩ := claimP_eq9_fiber b hb d (by omega) u hu (a0 / 2) (by positivity)
  set ρ : ℝ := min (a0 / 4) (θf / 2) with hρ
  have hρ0 : 0 < ρ := lt_min (by positivity) (by positivity)
  refine ⟨ρ, hρ0, θf / 2, by positivity, ?_⟩
  intro P hPd
  subst hPd
  have hd : 3 ≤ P.natDegree := hd0
  set d := P.natDegree with hdd
  have hlead0 : P.leadingCoeff ≠ 0 := by
    intro h; rw [Polynomial.leadingCoeff_eq_zero] at h
    have : P.natDegree = 0 := by rw [h, Polynomial.natDegree_zero]
    omega
  set L0 : ℕ := P.leadingCoeff.natAbs * d with hL0
  obtain ⟨nL, HL⟩ := claim_eq9_tend b hb (a0 / 4) (by positivity) (L0 : ℝ)
  refine ⟨28, by norm_num, max νf nL,
    fun ν hν K hK Y hY k k' w hk hk' hkw => ?_⟩
  set X : ℝ := (b : ℝ) ^ ν with hX
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
  have hX1 : 1 ≤ X := one_le_pow₀ hb1
  have hX0 : 0 < X := by linarith
  have hK1 : 1 ≤ K := Kok_one_le hb hu hK
  have hKR : (1 : ℝ) ≤ K := by exact_mod_cast hK1
  have hrp : ∀ e1 e2 : ℝ, e1 ≤ e2 → X ^ e1 ≤ X ^ e2 := fun e1 e2 he =>
    Real.rpow_le_rpow_of_exponent_le hX1 he
  have hYa : X ^ a0 ≤ Y ^ (0.008 : ℝ) := by
    calc X ^ a0 = (X ^ θY) ^ (0.008 : ℝ) := by rw [← Real.rpow_mul hX0.le, ha0]; ring_nf
      _ ≤ Y ^ (0.008 : ℝ) := Real.rpow_le_rpow (by positivity) hY (by norm_num)
  have hkg : |(k' : ℝ)| * X ^ a0 ≤ (b : ℝ) ^ w := by
    refine le_trans ?_ hkw
    have hY0 : 0 ≤ Y := le_trans (by positivity) hY
    have hYc : 0 ≤ Y ^ (0.008 : ℝ) := Real.rpow_nonneg hY0 _
    calc |(k' : ℝ)| * X ^ a0 ≤ |(k' : ℝ)| * Y ^ (0.008 : ℝ) :=
          mul_le_mul_of_nonneg_left hYa (abs_nonneg _)
      _ ≤ (|(k : ℝ)| + |(k' : ℝ)|) * Y ^ (0.008 : ℝ) := by
          have := abs_nonneg (k : ℝ); nlinarith
  have hLX : (L0 : ℝ) ≤ X ^ (a0 / 4) := HL ν (le_trans (le_max_right _ _) hν)
  set Qn : ℕ := ⌊X ^ ρ⌋₊ with hQn
  have hQn : (Qn : ℝ) ≤ X ^ ρ := Nat.floor_le (by positivity)
  set I := Finset.Ico K (2 * K) with hI
  have hIc : I.card = K := by rw [hI, Nat.card_Ico]; omega
  set g : ℕ := b ^ w with hg
  have hg0 : 0 < g := by rw [hg]; positivity
  have hgZ : ((g : ℕ) : ℤ) = (b : ℤ) ^ w := by rw [hg]; push_cast; rfl
  have hgR : ((g : ℕ) : ℝ) = (b : ℝ) ^ w := by rw [hg]; push_cast; rfl
  -- fibres
  have hper : ∀ q ∈ Finset.Icc 1 Qn, ((((I ×ˢ I).filter (fun p : ℕ × ℕ =>
      (b : ℤ) ^ w ∣ (q : ℤ) * claimP_eq9_topA P k k' p.1 p.2)).card : ℕ) : ℝ) ≤
      (K : ℝ) * (28 * X ^ (-θf) * K) := by
    intro q hq
    have hq1 : 1 ≤ q := (Finset.mem_Icc.1 hq).1
    have hqX : (q : ℝ) ≤ X ^ ρ := le_trans (by exact_mod_cast (Finset.mem_Icc.1 hq).2) hQn
    rw [Finset.card_filter, Finset.sum_product]
    simp only [← Finset.card_filter]
    push_cast
    have hcardI : (K : ℝ) * (28 * X ^ (-θf) * K) = ∑ _k1 ∈ I, (28 * X ^ (-θf) * K) := by
      rw [Finset.sum_const, hIc, nsmul_eq_mul]
    rw [hcardI]
    refine Finset.sum_le_sum fun k1 _ => ?_
    set A : ℤ := (q : ℤ) * k * (P.leadingCoeff * (d : ℤ) * (k1 : ℤ) ^ d) with hA
    set A' : ℤ := (q : ℤ) * k' * (P.leadingCoeff * (d : ℤ)) with hA'
    have hA'0 : A' ≠ 0 := by
      rw [hA']
      have : (d : ℤ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
      have : (q : ℤ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
      positivity
    have hA'abs : |(A' : ℝ)| = q * |(k' : ℝ)| * L0 := by
      rw [hA', hL0]; push_cast
      simp only [abs_mul, Nat.abs_cast, Nat.cast_natAbs, Int.cast_abs]
    have hAg : |(A' : ℝ)| * X ^ (a0 / 2) ≤ g := by
      rw [hA'abs, hgR]
      refine le_trans ?_ hkg
      have e : X ^ a0 = X ^ (a0 / 4) * X ^ (a0 / 4) * X ^ (a0 / 2) := by
        rw [← Real.rpow_add hX0, ← Real.rpow_add hX0]; ring_nf
      rw [e]
      have hq' : (q : ℝ) ≤ X ^ (a0 / 4) := hqX.trans (hrp _ _ (min_le_left _ _))
      have : 0 ≤ |(k' : ℝ)| := abs_nonneg _
      have : 0 ≤ X ^ (a0 / 2) := by positivity
      calc (q : ℝ) * |(k' : ℝ)| * L0 * X ^ (a0 / 2) =
            |(k' : ℝ)| * ((q : ℝ) * L0) * X ^ (a0 / 2) := by ring
        _ ≤ |(k' : ℝ)| * (X ^ (a0 / 4) * X ^ (a0 / 4)) * X ^ (a0 / 2) := by gcongr
        _ = _ := by ring
    have hF := Hf ν (le_trans (le_max_left _ _) hν) K hK A A' g hg0 hA'0 hAg
    have hset : I.filter (fun k2 => (b : ℤ) ^ w ∣ (q : ℤ) * claimP_eq9_topA P k k' (k1, k2).1 (k1, k2).2)
        = I.filter (fun y : ℕ => (g : ℤ) ∣ A + A' * (y : ℤ) ^ d) := by
      refine Finset.filter_congr fun y _ => ?_
      rw [hgZ]
      have e : (q : ℤ) * claimP_eq9_topA P k k' (k1, y).1 (k1, y).2 = A + A' * (y : ℤ) ^ d := by
        simp only [claimP_eq9_topA]
        rw [claimP_eq9_coeff_top P (by omega) k1, claimP_eq9_coeff_top P (by omega) y, hA, hA']
        ring
      rw [e]
    rw [hset]
    exact hF
  -- union over `q`
  have hsubU : (I ×ˢ I).filter (fun p : ℕ × ℕ =>
      ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ X ^ ρ ∧
        (b : ℤ) ^ w ∣ (q : ℤ) * claimP_eq9_topA P k k' p.1 p.2) ⊆
      (Finset.Icc 1 Qn).biUnion (fun q => (I ×ˢ I).filter (fun p : ℕ × ℕ =>
        (b : ℤ) ^ w ∣ (q : ℤ) * claimP_eq9_topA P k k' p.1 p.2)) := by
    intro p hp
    simp only [Finset.mem_filter] at hp
    obtain ⟨hp, q, hq1, hqX, hdv⟩ := hp
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨q, ⟨hq1, Nat.le_floor hqX⟩, hp, hdv⟩
  have hU := (Finset.card_le_card hsubU).trans Finset.card_biUnion_le
  have hUR := (Nat.cast_le (α := ℝ)).2 hU
  push_cast at hUR
  refine hUR.trans ?_
  refine (Finset.sum_le_sum hper).trans ?_
  rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
  simp only [add_tsub_cancel_right]
  have hexp : X ^ ρ * X ^ (-θf) ≤ X ^ (-(θf / 2)) := by
    rw [← Real.rpow_add hX0]
    exact hrp _ _ (by have := min_le_right (a0 / 4) (θf / 2); linarith)
  have hXθ : 0 ≤ X ^ (-θf) := by positivity
  calc (Qn : ℝ) * ((K : ℝ) * (28 * X ^ (-θf) * K)) ≤ X ^ ρ * ((K : ℝ) * (28 * X ^ (-θf) * K)) := by
        gcongr
    _ = 28 * (X ^ ρ * X ^ (-θf)) * (K : ℝ) ^ 2 := by ring
    _ ≤ 28 * X ^ (-(θf / 2)) * (K : ℝ) ^ 2 := by gcongr



/-- `claimP_eq9_badpairs` with `ρ, θ` before `P`. -/
theorem eq9_badpairsPU (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd0 : 3 ≤ d) (u : ℝ)
    (hu : 0 < u) (θY : ℝ) (hθY : 0 < θY) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ θ : ℝ, 0 < θ ∧ ∀ P : ℤ[X], P.natDegree = d → ∃ C : ℝ, 0 ≤ C ∧
      ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
      ∀ K, Kok b u ν K → ∀ Y : ℝ, ((b : ℝ) ^ ν) ^ θY ≤ Y → ∀ (k k' : ℤ) (w : ℕ),
        (k ≠ 0 ∨ k' ≠ 0) → (|(k : ℝ)| + |(k' : ℝ)|) * Y ^ (0.008 : ℝ) ≤ (b : ℝ) ^ w →
        ((((Finset.Ico K (2 * K)) ×ˢ (Finset.Ico K (2 * K))).filter (fun p : ℕ × ℕ =>
          ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ ((b : ℝ) ^ ν) ^ ρ ∧
            (b : ℤ) ^ w ∣ (q : ℤ) * claimP_eq9_topA P k k' p.1 p.2)).card : ℝ)
          ≤ C * ((b : ℝ) ^ ν) ^ (-θ) * (K : ℝ) ^ 2 := by
  obtain ⟨ρ1, hρ1, θ1, hθ1, H1'⟩ := eq9_bad_singlePU b hb d hd0 u hu θY hθY
  obtain ⟨ρ2, hρ2, θ2, hθ2, H2'⟩ := eq9_badpairs_bothPU b hb d hd0 u hu θY hθY
  refine ⟨min ρ1 ρ2, lt_min hρ1 hρ2, min θ1 θ2, lt_min hθ1 hθ2, ?_⟩
  intro P hPd
  obtain ⟨C1, hC1, H1⟩ := H1' P hPd
  obtain ⟨C2, hC2, ν2, H2⟩ := H2' P hPd
  subst hPd
  have hd : 3 ≤ P.natDegree := hd0
  refine ⟨C1 + C2, by positivity, ν2,
    fun ν hν K hK Y hY k k' w hk hkw => ?_⟩
  set X : ℝ := (b : ℝ) ^ ν with hX
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
  have hX1 : 1 ≤ X := one_le_pow₀ hb1
  have hX0 : 0 < X := by linarith
  have hK1 : 1 ≤ K := Kok_one_le hb hu hK
  have hKR : (1 : ℝ) ≤ K := by exact_mod_cast hK1
  set I := Finset.Ico K (2 * K) with hI
  have hIc : I.card = K := by rw [hI, Nat.card_Ico]; omega
  have hρm : ∀ q : ℕ, (q : ℝ) ≤ X ^ min ρ1 ρ2 → (q : ℝ) ≤ X ^ ρ1 ∧ (q : ℝ) ≤ X ^ ρ2 :=
    fun q hq => ⟨hq.trans (Real.rpow_le_rpow_of_exponent_le hX1 (min_le_left _ _)),
      hq.trans (Real.rpow_le_rpow_of_exponent_le hX1 (min_le_right _ _))⟩
  have hpow : ∀ e, min θ1 θ2 ≤ e → X ^ (-e) ≤ X ^ (-min θ1 θ2) :=
    fun e he => Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have hK2 : (K : ℝ) ≤ (K : ℝ) ^ 2 := by nlinarith
  have hfin : ∀ (S : Finset (ℕ × ℕ)) (B : ℝ), (S.card : ℝ) ≤ B → B ≤ (C1 + C2) * X ^ (-min θ1 θ2) * (K : ℝ) ^ 2 →
      (S.card : ℝ) ≤ (C1 + C2) * X ^ (-min θ1 θ2) * (K : ℝ) ^ 2 := fun S B h1 h2 => h1.trans h2
  by_cases hk0 : k = 0
  · -- label 2 only
    have hk' : k' ≠ 0 := hk.resolve_left (not_not.2 hk0)
    have hkw' : |(k' : ℝ)| * Y ^ (0.008 : ℝ) ≤ (b : ℝ) ^ w := by
      rw [hk0] at hkw; simpa using hkw
    have hS := H1 ν K hK Y hY k' w hk' hkw'
    have hsub : (I ×ˢ I).filter (fun p : ℕ × ℕ => ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ X ^ min ρ1 ρ2 ∧
        (b : ℤ) ^ w ∣ (q : ℤ) * claimP_eq9_topA P k k' p.1 p.2) ⊆
        I ×ˢ (I.filter (fun y : ℕ => ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ X ^ ρ1 ∧
          (b : ℤ) ^ w ∣ (q : ℤ) * (k' * (derivative (Pk P y)).coeff (P.natDegree - 1)))) := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
      obtain ⟨⟨h1, h2⟩, q, hq1, hqX, hdv⟩ := hp
      refine ⟨h1, h2, q, hq1, (hρm q hqX).1, ?_⟩
      simpa [claimP_eq9_topA, hk0] using hdv
    have hc := Finset.card_le_card hsub
    rw [Finset.card_product, hIc] at hc
    refine hfin _ _ ((Nat.cast_le (α := ℝ)).2 hc) ?_
    push_cast
    have a1 := mul_le_mul_of_nonneg_left (hpow θ1 (min_le_left _ _)) hC1
    have hXm : 0 ≤ X ^ (-min θ1 θ2) := by positivity
    calc (K : ℝ) * _ ≤ (K : ℝ) * (C1 * X ^ (-θ1) * K) := mul_le_mul_of_nonneg_left hS (by positivity)
      _ ≤ (K : ℝ) * (C1 * X ^ (-min θ1 θ2) * K) := by gcongr
      _ ≤ _ := by
          have : 0 ≤ C2 * X ^ (-min θ1 θ2) * (K : ℝ) ^ 2 := by positivity
          nlinarith
  · by_cases hk0' : k' = 0
    · -- label 1 only
      have hkw' : |(k : ℝ)| * Y ^ (0.008 : ℝ) ≤ (b : ℝ) ^ w := by
        rw [hk0'] at hkw; simpa using hkw
      have hS := H1 ν K hK Y hY k w hk0 hkw'
      have hsub : (I ×ˢ I).filter (fun p : ℕ × ℕ => ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ X ^ min ρ1 ρ2 ∧
          (b : ℤ) ^ w ∣ (q : ℤ) * claimP_eq9_topA P k k' p.1 p.2) ⊆
          (I.filter (fun y : ℕ => ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ X ^ ρ1 ∧
            (b : ℤ) ^ w ∣ (q : ℤ) * (k * (derivative (Pk P y)).coeff (P.natDegree - 1)))) ×ˢ I := by
        intro p hp
        simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
        obtain ⟨⟨h1, h2⟩, q, hq1, hqX, hdv⟩ := hp
        refine ⟨⟨h1, q, hq1, (hρm q hqX).1, ?_⟩, h2⟩
        simpa [claimP_eq9_topA, hk0'] using hdv
      have hc := Finset.card_le_card hsub
      rw [Finset.card_product, hIc] at hc
      refine hfin _ _ ((Nat.cast_le (α := ℝ)).2 hc) ?_
      push_cast
      have hXm : 0 ≤ X ^ (-min θ1 θ2) := by positivity
      calc _ * (K : ℝ) ≤ (C1 * X ^ (-θ1) * K) * K := mul_le_mul_of_nonneg_right hS (by positivity)
        _ ≤ (C1 * X ^ (-min θ1 θ2) * K) * K :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hpow θ1 (min_le_left _ _)) hC1) (by positivity))
              (by positivity)
        _ ≤ _ := by
            have : 0 ≤ C2 * X ^ (-min θ1 θ2) * (K : ℝ) ^ 2 := by positivity
            nlinarith
    · have hS := H2 ν hν K hK Y hY k k' w hk0 hk0' hkw
      have hsub : (I ×ˢ I).filter (fun p : ℕ × ℕ => ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ X ^ min ρ1 ρ2 ∧
          (b : ℤ) ^ w ∣ (q : ℤ) * claimP_eq9_topA P k k' p.1 p.2) ⊆
          (I ×ˢ I).filter (fun p : ℕ × ℕ => ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ X ^ ρ2 ∧
          (b : ℤ) ^ w ∣ (q : ℤ) * claimP_eq9_topA P k k' p.1 p.2) := by
        intro p hp
        simp only [Finset.mem_filter] at hp ⊢
        obtain ⟨h1, q, hq1, hqX, hdv⟩ := hp
        exact ⟨h1, q, hq1, (hρm q hqX).2, hdv⟩
      have hc := Finset.card_le_card hsub
      refine hfin _ _ ((Nat.cast_le (α := ℝ)).2 hc) ?_
      have hXm : 0 ≤ X ^ (-min θ1 θ2) := by positivity
      calc _ ≤ C2 * X ^ (-θ2) * (K : ℝ) ^ 2 := hS
        _ ≤ C2 * X ^ (-min θ1 θ2) * (K : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hpow θ2 (min_le_right _ _)) hC2) (by positivity)
        _ ≤ _ := by
            have : 0 ≤ C1 * X ^ (-min θ1 θ2) * (K : ℝ) ^ 2 := by positivity
            nlinarith


/-- `claimP_eq9_count` with `θ` before `P`. -/
theorem eq9_countPU (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd0 : 3 ≤ d) (u : ℝ)
    (hu : 0 < u) (θY : ℝ) (hθY : 0 < θY) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ P : ℤ[X], P.natDegree = d → ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
      ∀ K, Kok b u ν K → ∀ Y : ℝ,
      ((b : ℝ) ^ ν) ^ θY ≤ Y → ∀ (k k' : ℤ) (w : ℕ), (k ≠ 0 ∨ k' ≠ 0) →
        (b : ℝ) ^ w ≤ ((b : ℝ) ^ ν) ^ (0.9 : ℝ) →
        (|(k : ℝ)| + |(k' : ℝ)|) * Y ^ (0.008 : ℝ) ≤ (b : ℝ) ^ w →
        (∑ k1 ∈ Finset.Ico K (2 * K), ∑ k2 ∈ Finset.Ico K (2 * K),
          (((Finset.range (4 * b * b ^ ν)).filter (fun x : ℕ => ¬ (Y ^ (-(1 / 4 : ℝ)) ≤
            dist1 (((k : ℝ) * (((derivative (Pk P k1)).eval (x : ℤ) : ℤ) : ℝ) +
              (k' : ℝ) * (((derivative (Pk P k2)).eval (x : ℤ) : ℤ) : ℝ)) / (b : ℝ) ^ w)))).card
            : ℝ)) / (((4 * b * b ^ ν : ℕ) : ℝ) * (K : ℝ) ^ 2)
          ≤ C * ((b : ℝ) ^ ν) ^ (-θ) := by
  obtain ⟨ρ, hρ, θb, hθb, HB'⟩ := eq9_badpairsPU b hb d hd0 u hu θY hθY
  obtain ⟨θg, hθg, HG'⟩ := eq9_count_goodPU b hb d hd0 θY hθY ρ hρ
  refine ⟨min θb θg, lt_min hθb hθg, ?_⟩
  intro P hPd
  obtain ⟨Cb, hCb, νb, HB⟩ := HB' P hPd
  obtain ⟨νg, HG⟩ := HG' P hPd
  refine ⟨Cb + 16, by positivity, max νb νg,
    fun ν hν K hK Y hY k k' w hk hbw hkw => ?_⟩
  have hνb : νb ≤ ν := le_trans (le_max_left _ _) hν
  have hνg : νg ≤ ν := le_trans (le_max_right _ _) hν
  set X : ℝ := (b : ℝ) ^ ν with hXdef
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
  have hX1 : 1 ≤ X := one_le_pow₀ hb1
  set N : ℕ := 4 * b * b ^ ν with hNdef
  have hNpos : (0 : ℝ) < N := by
    have : 0 < N := by rw [hNdef]; positivity
    exact_mod_cast this
  have hK1 : 1 ≤ K := Kok_one_le hb hu hK
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK1
  set I := Finset.Ico K (2 * K) with hI
  have hIc : I.card = K := by rw [hI, Nat.card_Ico]; omega
  set B : ℕ × ℕ → Prop := fun p => ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ X ^ ρ ∧
    (b : ℤ) ^ w ∣ (q : ℤ) * claimP_eq9_topA P k k' p.1 p.2 with hB
  set cnt : ℕ → ℕ → ℝ := fun k1 k2 =>
    (((Finset.range N).filter (fun x : ℕ => ¬ (Y ^ (-(1 / 4 : ℝ)) ≤
      dist1 (((k : ℝ) * (((derivative (Pk P k1)).eval (x : ℤ) : ℤ) : ℝ) +
        (k' : ℝ) * (((derivative (Pk P k2)).eval (x : ℤ) : ℤ) : ℝ)) / (b : ℝ) ^ w)))).card : ℝ)
    with hcnt
  have hpair : ∀ k1 k2, cnt k1 k2 ≤ (if B (k1, k2) then (N : ℝ) else 0) + 16 * X ^ (-θg) * N := by
    intro k1 k2
    have hX0 : 0 ≤ 16 * X ^ (-θg) * N := by positivity
    by_cases hbad : B (k1, k2)
    · rw [if_pos hbad]
      have : cnt k1 k2 ≤ N := by
        simp only [hcnt]
        have := Finset.card_filter_le (Finset.range N) (fun x : ℕ => ¬ (Y ^ (-(1 / 4 : ℝ)) ≤
          dist1 (((k : ℝ) * (((derivative (Pk P k1)).eval (x : ℤ) : ℤ) : ℝ) +
            (k' : ℝ) * (((derivative (Pk P k2)).eval (x : ℤ) : ℤ) : ℝ)) / (b : ℝ) ^ w)))
        rw [Finset.card_range] at this
        exact_mod_cast this
      linarith
    · rw [if_neg hbad, zero_add]
      refine HG ν hνg Y hY k k' w hbw k1 k2 fun q hq1 hqX hdvd => hbad ⟨q, hq1, hqX, hdvd⟩
  have hsum : ∑ k1 ∈ I, ∑ k2 ∈ I, cnt k1 k2 ≤
      ((I ×ˢ I).filter B).card * (N : ℝ) + (K : ℝ) ^ 2 * (16 * X ^ (-θg) * N) := by
    calc ∑ k1 ∈ I, ∑ k2 ∈ I, cnt k1 k2
        ≤ ∑ k1 ∈ I, ∑ k2 ∈ I, ((if B (k1, k2) then (N : ℝ) else 0) + 16 * X ^ (-θg) * N) :=
          Finset.sum_le_sum fun k1 _ => Finset.sum_le_sum fun k2 _ => hpair k1 k2
      _ = ∑ p ∈ I ×ˢ I, ((if B p then (N : ℝ) else 0) + 16 * X ^ (-θg) * N) :=
          (Finset.sum_product (s := I) (t := I)
            (f := fun p => (if B p then (N : ℝ) else 0) + 16 * X ^ (-θg) * N)).symm
      _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
            Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, Finset.card_product,
            hIc]
          push_cast; ring
  have hbadc := HB ν hνb K hK Y hY k k' w hk hkw
  have hbadc' : (((I ×ˢ I).filter B).card : ℝ) ≤ Cb * X ^ (-θb) * (K : ℝ) ^ 2 := hbadc
  have hpow : ∀ e, min θb θg ≤ e → X ^ (-e) ≤ X ^ (-min θb θg) :=
    fun e he => Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have a1 := mul_le_mul_of_nonneg_left (hpow θb (min_le_left _ _)) hCb
  have a2 := hpow θg (min_le_right _ _)
  show (∑ k1 ∈ I, ∑ k2 ∈ I, cnt k1 k2) / ((N : ℝ) * (K : ℝ) ^ 2) ≤ (Cb + 16) * X ^ (-min θb θg)
  rw [div_le_iff₀ (by positivity)]
  have hK2 : (0 : ℝ) < (K : ℝ) ^ 2 := by positivity
  have hXg : 0 ≤ X ^ (-θg) := by positivity
  have hXb : 0 ≤ X ^ (-min θb θg) := by positivity
  calc _ ≤ _ := hsum
    _ ≤ Cb * X ^ (-θb) * (K : ℝ) ^ 2 * N + (K : ℝ) ^ 2 * (16 * X ^ (-θg) * N) := by
        gcongr
    _ = (Cb * X ^ (-θb) + 16 * X ^ (-θg)) * ((N : ℝ) * (K : ℝ) ^ 2) := by ring
    _ ≤ (Cb * X ^ (-min θb θg) + 16 * X ^ (-min θb θg)) * ((N : ℝ) * (K : ℝ) ^ 2) := by
        gcongr
    _ = _ := by ring

end

end H4.IntPU

#print axioms H4.IntPU.eq9_count_goodPU
#print axioms H4.IntPU.eq9_bad_singlePU
#print axioms H4.IntPU.eq9_badpairs_bothPU
#print axioms H4.IntPU.eq9_badpairsPU
#print axioms H4.IntPU.eq9_countPU
