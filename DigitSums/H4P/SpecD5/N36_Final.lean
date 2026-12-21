import DigitSums.H4P.SpecD5.N36_Cover
import DigitSums.H4P.SpecD5.N36_Prim

/-!
# N3.6 part 16 (R6): assembly, `lem:selberg` from the named inputs

`selberg_window_of_inputs : Inputs.GRH → Lit_Dav00_Ch20_psi_GRH → Lit_Dav00_Ch16_17_19_explicit →
SelbergWindow`.  General `ψ mod q ≤ X` is reduced to its primitive character `ψ*` (conductor `≤ q ≤ X`)
at cost `U · (Σ_n ‖z^ψ_n − z^{ψ*}_n‖)² ≤ 64 U L⁴`.
-/

open ArithmeticFunction

namespace N36

theorem selberg_window_of_inputs (hGRH : DigitSums.Inputs.GRH) (h20 : Lit_Dav00_Ch20_psi_GRH)
    (hLit : Lit_Dav00_Ch16_17_19_explicit) : SelbergWindow := by
  classical
  obtain ⟨Cp, hCp, hprim⟩ := primitive_total hGRH h20 hLit
  refine ⟨2 * Cp + 128, by positivity, ?_⟩
  intro X hX q _ hq ψ U hU1 hUX
  haveI hnz : NeZero ψ.conductor := ⟨DirichletCharacter.conductor_ne_zero ψ⟩
  set ψs := ψ.primitiveCharacter with hψs
  have hcq : ψ.conductor ≤ q := Nat.le_of_dvd (NeZero.pos q) (DirichletCharacter.conductor_dvd_level ψ)
  have hc : (ψ.conductor : ℝ) ≤ X := le_trans (by exact_mod_cast hcq) hq
  have h1 := hprim X hX ψ.conductor hc ψs (DirichletCharacter.primitiveCharacter_isPrimitive ψ) U hU1 hUX
  have hX0 : 0 < X := by linarith
  have hL1 : 1 ≤ Real.log (2 * X) := by
    have h4 : (4 : ℝ) ≤ 2 * X := by linarith
    have : Real.log 4 ≤ Real.log (2 * X) := Real.log_le_log (by norm_num) h4
    have h3 : (1 : ℝ) ≤ Real.log 4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      have := Real.log_two_gt_d9
      push_cast; linarith
    linarith
  set L := Real.log (2 * X) with hL
  set N := ⌊4 * X⌋₊ with hN
  have hN1 : 1 ≤ N := by
    have : (1 : ℝ) ≤ 4 * X := by linarith
    exact Nat.le_floor (by simpa using this)
  have hNle : (N : ℝ) ≤ 4 * X := Nat.floor_le (by linarith)
  -- the cost sequence
  set a : ℕ → ℂ := fun n => zseq ψ X n - zseq ψs X n with ha
  set T : ℝ := ∑ n ∈ Finset.range (N + 1), ‖a n‖ with hT
  have hTle : T ≤ 8 * L ^ 2 := by
    have hz : T ≤ ∑ n ∈ Finset.range (N + 1),
        2 * (if Nat.Coprime n q then (0 : ℝ) else vonMangoldt n) :=
      Finset.sum_le_sum fun n _ => zdiff_norm_le ψ X n
    rw [← Finset.mul_sum] at hz
    have hb := bad_sum_le q N (NeZero.pos q) hN1
    have hω : (q.primeFactors.card : ℝ) ≤ 2 * L := by
      have h1 := card_primeFactors_mul_log_two_le q (NeZero.pos q)
      have hq0 : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
      have h2 : Real.log q ≤ L := by
        rw [hL]; exact Real.log_le_log hq0 (by linarith)
      have h3 := Real.log_two_gt_d9
      have h4 : (0 : ℝ) ≤ q.primeFactors.card := Nat.cast_nonneg _
      nlinarith
    have hlogN : Real.log N ≤ 2 * L := by
      have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
      have h1 : Real.log N ≤ Real.log (4 * X) := Real.log_le_log hN0 hNle
      have h2 : Real.log (4 * X) = Real.log 2 + L := by
        rw [hL, ← Real.log_mul (by norm_num) (by positivity)]; congr 1; ring
      have h3 := Real.log_two_lt_d9
      linarith
    have h4 : (0 : ℝ) ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN1)
    have h5 : (0 : ℝ) ≤ q.primeFactors.card := Nat.cast_nonneg _
    nlinarith [mul_le_mul hω hlogN h4 (by linarith)]
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun n _ => norm_nonneg _
  -- the window sums of the difference
  have hD := window_sq_sum a U N
  have hdec : ∀ m : ℤ, Wwin ψ X U m = Wwin ψs X U m +
      ∑ n ∈ (Finset.range (N + 1)).filter (fun n : ℕ => m < (n : ℤ) ∧ (n : ℤ) ≤ m + U), a n := by
    intro m
    unfold Wwin
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp [ha]
  have hpt : ∀ m : ℤ, ‖Wwin ψ X U m‖ ^ 2 ≤ 2 * ‖Wwin ψs X U m‖ ^ 2 + 2 *
      ‖∑ n ∈ (Finset.range (N + 1)).filter (fun n : ℕ => m < (n : ℤ) ∧ (n : ℤ) ≤ m + U), a n‖ ^ 2 := by
    intro m
    rw [hdec m]
    set x := ‖Wwin ψs X U m‖
    set y := ‖∑ n ∈ (Finset.range (N + 1)).filter
      (fun n : ℕ => m < (n : ℤ) ∧ (n : ℤ) ≤ m + U), a n‖
    have hw := norm_add_le (Wwin ψs X U m)
      (∑ n ∈ (Finset.range (N + 1)).filter (fun n : ℕ => m < (n : ℤ) ∧ (n : ℤ) ≤ m + U), a n)
    calc _ ≤ (x + y) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hw 2
      _ ≤ 2 * x ^ 2 + 2 * y ^ 2 := by nlinarith [sq_nonneg (x - y)]
  have hsum := Finset.sum_le_sum (s := Finset.Ico (-(U : ℤ)) ((N : ℤ) + 1)) (fun m _ => hpt m)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have hU1' : (1 : ℝ) ≤ U := by exact_mod_cast hU1
  have hTsq : T ^ 2 ≤ 64 * L ^ 4 := by
    have : T ^ 2 ≤ (8 * L ^ 2) ^ 2 := pow_le_pow_left₀ hT0 hTle 2
    nlinarith
  have hX1 : 1 ≤ X := by linarith
  have hLpos : 0 ≤ L ^ 4 := by positivity
  have h2 : (U : ℝ) * T ^ 2 ≤ 64 * U * X * L ^ 4 := by
    have h3 : (U : ℝ) * T ^ 2 ≤ U * (64 * L ^ 4) :=
      mul_le_mul_of_nonneg_left hTsq (by positivity)
    have h4 : (U : ℝ) * (64 * L ^ 4) ≤ 64 * U * X * L ^ 4 := by
      have : (0 : ℝ) ≤ 64 * U * L ^ 4 := by positivity
      nlinarith
    linarith
  calc ∑ m ∈ Finset.Ico (-(U : ℤ)) ((⌊4 * X⌋₊ : ℤ) + 1), ‖Wwin ψ X U m‖ ^ 2
      ≤ 2 * ∑ m ∈ Finset.Ico (-(U : ℤ)) ((N : ℤ) + 1), ‖Wwin ψs X U m‖ ^ 2 +
        2 * ∑ m ∈ Finset.Ico (-(U : ℤ)) ((N : ℤ) + 1),
          ‖∑ n ∈ (Finset.range (N + 1)).filter
            (fun n : ℕ => m < (n : ℤ) ∧ (n : ℤ) ≤ m + U), a n‖ ^ 2 := hsum
    _ ≤ 2 * (Cp * U * X * L ^ 4) + 2 * (64 * U * X * L ^ 4) := by
        exact add_le_add (mul_le_mul_of_nonneg_left h1 (by norm_num))
          (mul_le_mul_of_nonneg_left (hD.trans h2) (by norm_num))
    _ = (2 * Cp + 128) * U * X * L ^ 4 := by ring

end N36
