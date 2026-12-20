import DigitSums.H4P.HL.UR.CubeBox.IntMCPD_Eq9Poly

/-!
# Duet D3 (20 Dec): `Eq9MCPP`, `d ≥ 3`, T3c on good `k₁` — the counting leaf for any degree

`eq9_countGoodG` (PROVED, no `P`): for an integer polynomial `f` of degree `1 ≤ e ≤ d − 1` whose
leading coefficient survives every multiplier `q ≤ X^ρ` modulo `b^w` (`b^w ≤ X^{0.9}`), the
uniform-`x` density on `[0, 4bX)` of `‖f(x)/b^w‖ < Y^{-1/4}` is `≤ 16 X^{-θ}`, `θ` from `θ_Y`,
`ρ` and `poly_arc_count e` (before `P`). This is `H4.IntPU.eq9_count_goodPU` (degree `d − 1`, the
public top coefficient) with a general `f` and degree, proved as `IntMC.eq9_countG` with the
small-leading-coefficient hypothesis replaced by the non-divisibility one
(`claimP_eq9_dist1_ndvd`). For T3c, `f = l (g_{k₁,lab0} − g_{k₁,ι})` has degree `e = d − 2 ≥ 1`
(`labPG_diff`), and `t3cBadK_holds` removes the `k₁` for which the hypothesis fails.
-/

open Finset Polynomial
open scoped Classical

namespace H4P.HL.UR.DC.IntMCP

open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.MultiCorner H4P.HL.UR.DC.IntMC
open H4 H4.Int H4.IntP H4.IntPU

set_option maxHeartbeats 4000000 in
/-- **PROVED**: the counting leaf for a general integer polynomial test whose leading coefficient
has no small multiplier divisible by `b^w` (no `P`). -/
theorem eq9_countGoodG (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (θY : ℝ) (hθY : 0 < θY)
    (ρe : ℝ) (hρe : 0 < ρe) :
    ∃ θ : ℝ, 0 < θ ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ Y : ℝ,
      ((b : ℝ) ^ ν) ^ θY ≤ Y → ∀ (f : ℤ[X]) (w : ℕ), 1 ≤ f.natDegree → f.natDegree ≤ d - 1 →
        (b : ℝ) ^ w ≤ ((b : ℝ) ^ ν) ^ (0.9 : ℝ) →
        (∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ ((b : ℝ) ^ ν) ^ ρe →
          ¬ ((b : ℤ) ^ w ∣ (q : ℤ) * f.leadingCoeff)) →
        (((Finset.range (4 * b * b ^ ν)).filter (fun x : ℕ => ¬ (Y ^ (-(1 / 4 : ℝ)) ≤
          H4.dist1 (((f.eval (x : ℤ) : ℤ) : ℝ) / (b : ℝ) ^ w)))).card : ℝ) /
          ((4 * b * b ^ ν : ℕ) : ℝ) ≤ 16 * ((b : ℝ) ^ ν) ^ (-θ) := by
  choose C0f K0f hC0f hK0f hPACf using fun e : ℕ => H4.poly_arc_count (e + 1) (by omega)
  set Kmx : ℝ := ∑ e ∈ Finset.range d, K0f e with hKmx
  set Cmx : ℝ := ∑ e ∈ Finset.range d, C0f e with hCmx
  have hKle : ∀ e, e < d → K0f e ≤ Kmx := fun e he =>
    Finset.single_le_sum (f := K0f) (fun i _ => (hK0f i).le) (Finset.mem_range.2 he)
  have hCle : ∀ e, e < d → C0f e ≤ Cmx := fun e he =>
    Finset.single_le_sum (f := C0f) (fun i _ => (hC0f i).le) (Finset.mem_range.2 he)
  have hKmx0 : 0 ≤ Kmx := Finset.sum_nonneg fun i _ => (hK0f i).le
  have hCmx0 : 0 ≤ Cmx := Finset.sum_nonneg fun i _ => (hC0f i).le
  have hdR : (3 : ℝ) ≤ d := by exact_mod_cast hd
  set τ : ℝ := min (min (θY / (1000 * (Kmx + d))) (1 / (40 * (Kmx + d))))
    (ρe / (2 * (Kmx + 1))) with hτdef
  have hKd : (0 : ℝ) < Kmx + d := by linarith
  have hτ : 0 < τ := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  have hτ2 : τ * (Kmx + d) ≤ 1 / 40 := by
    have h1 : τ ≤ 1 / (40 * (Kmx + d)) := (min_le_left _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  have hτ3 : τ * (Kmx + 1) ≤ ρe / 2 := by
    have h1 : τ ≤ ρe / (2 * (Kmx + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  refine ⟨min (θY / 4) (τ / 2), lt_min (by positivity) (half_pos hτ), ?_⟩
  obtain ⟨n1, H1⟩ := claim_eq9_tend b hb τ hτ 2
  obtain ⟨n2, H2⟩ := claim_eq9_tend b hb (1 / 100) (by norm_num) Cmx
  obtain ⟨n3, H3⟩ := claim_eq9_tend b hb (ρe / 2) (by positivity) Cmx
  refine ⟨max n1 (max n2 n3), fun ν hν Y hY f w hf1 hfd hbw hnd => ?_⟩
  set e : ℕ := f.natDegree with he
  have hepos : 1 ≤ e := hf1
  have hed : e - 1 < d := by omega
  set C0 := C0f (e - 1) with hC0
  set K0 := K0f (e - 1) with hK0
  have hC0p : 0 < C0 := hC0f _
  have hK0p : 0 < K0 := hK0f _
  have hPAC := hPACf (e - 1)
  rw [show e - 1 + 1 = e by omega] at hPAC
  have hK0le : K0 ≤ Kmx := hKle _ hed
  have hC0le : C0 ≤ Cmx := hCle _ hed
  have heR : (1 : ℝ) ≤ e := by exact_mod_cast hepos
  have heD : (e : ℝ) ≤ d := by exact_mod_cast (show e ≤ d by omega)
  set X : ℝ := (b : ℝ) ^ ν with hXdef
  have hX00 : 0 ≤ X := by positivity
  have hXT : 2 ≤ X ^ τ := H1 ν (le_trans (le_max_left _ _) hν)
  have hX1 : 1 < X := by
    by_contra hc
    push_neg at hc
    have := Real.rpow_le_one hX00 hc hτ.le
    linarith
  have hX0 : 0 < X := by linarith
  have hrp : ∀ e1 e2 : ℝ, e1 ≤ e2 → X ^ e1 ≤ X ^ e2 := fun e1 e2 he =>
    Real.rpow_le_rpow_of_exponent_le hX1.le he
  have hC0X : C0 ≤ X ^ (1 / 100 : ℝ) :=
    hC0le.trans (H2 ν (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν))
  have hC0a : C0 ≤ X ^ (ρe / 2) :=
    hC0le.trans (H3 ν (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hν))
  set T : ℝ := X ^ τ with hT
  set Hn : ℕ := ⌊X ^ τ⌋₊ with hHn
  have hH1 : 1 ≤ Hn := Nat.le_floor (by push_cast; linarith)
  have hHle : (Hn : ℝ) ≤ X ^ τ := Nat.floor_le (by positivity)
  have hHlt : X ^ τ < Hn + 1 := Nat.lt_floor_add_one _
  set N : ℕ := 4 * b * b ^ ν with hNdef
  have hN : (N : ℝ) = 4 * b * X := by rw [hNdef]; push_cast; rfl
  have hbR : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hXN : X ≤ (N : ℝ) := by rw [hN]; nlinarith
  have hTK : T ^ K0 = X ^ (τ * K0) := by rw [hT, ← Real.rpow_mul hX0.le]
  have hτK0 : τ * K0 ≤ 1 / 40 := by nlinarith
  -- C0 T^K0 ≤ N
  have hcond1 : C0 * T ^ K0 ≤ N := by
    rw [hTK, hN]
    have a := hrp _ _ hτK0
    calc C0 * X ^ (τ * K0) ≤ X ^ (1 / 100 : ℝ) * X ^ (1 / 40 : ℝ) :=
          mul_le_mul hC0X a (by positivity) (by positivity)
      _ = X ^ (1 / 100 + 1 / 40 : ℝ) := by rw [← Real.rpow_add hX0]
      _ ≤ X ^ (1 : ℝ) := hrp _ _ (by norm_num)
      _ ≤ 4 * b * X := by rw [Real.rpow_one]; nlinarith
  -- coefficients
  set c : ℕ → ℝ := fun i => ((f.coeff i : ℤ) : ℝ) / (b : ℝ) ^ w with hc
  have hpoly : ∀ x : ℕ, (((f.eval (x : ℤ) : ℤ) : ℝ) / (b : ℝ) ^ w) =
      ∑ i ∈ Finset.range (e + 1), c i * (x : ℝ) ^ i - 0 := by
    intro x
    rw [Polynomial.eval_eq_sum_range' (n := e + 1) (by omega)]
    push_cast
    rw [sub_zero, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hc]
    ring
  have hlead0 : f.leadingCoeff ≠ 0 := by
    intro h0
    rw [Polynomial.leadingCoeff_eq_zero] at h0
    have : f.natDegree = 0 := by rw [h0]; simp
    omega
  set a1 : ℝ := |((f.leadingCoeff : ℤ) : ℝ)| with ha1def
  have ha1 : 1 ≤ a1 := by
    rw [ha1def, ← Int.cast_abs]; exact_mod_cast Int.one_le_abs hlead0
  -- Diophantine condition
  have hdio : ∀ qq : ℕ, 1 ≤ qq → (qq : ℝ) ≤ C0 * T ^ K0 * Hn →
      C0 * T ^ K0 * Hn ^ e / (N : ℝ) ^ e < H4.dist1 (qq * c e) := by
    intro qq hq1 hq
    have hq' : (qq : ℝ) ≤ C0 * X ^ (τ * (K0 + 1)) := by
      calc (qq : ℝ) ≤ C0 * T ^ K0 * Hn := hq
        _ ≤ C0 * X ^ (τ * K0) * X ^ τ := by rw [hTK]; gcongr
        _ = C0 * X ^ (τ * (K0 + 1)) := by
            rw [mul_assoc, ← Real.rpow_add hX0]; ring_nf
    have hqX : (qq : ℝ) ≤ X ^ ρe := by
      have hpos : 0 < X ^ (ρe / 2) := by positivity
      calc (qq : ℝ) ≤ C0 * X ^ (τ * (K0 + 1)) := hq'
        _ ≤ X ^ (ρe / 2) * X ^ (ρe / 2) :=
            mul_le_mul hC0a (hrp _ _ (by nlinarith)) (by positivity) (by positivity)
        _ = X ^ ρe := by rw [← Real.rpow_add hX0]; ring_nf
    set mm : ℤ := qq * f.leadingCoeff with hmm
    set Bn : ℤ := (b : ℤ) ^ w with hBn
    have hBpos : 0 < Bn := by rw [hBn]; positivity
    have hBnR : ((Bn : ℤ) : ℝ) = (b : ℝ) ^ w := by rw [hBn]; push_cast; rfl
    have hd1 := claimP_eq9_dist1_ndvd mm Bn hBpos (hnd qq hq1 hqX)
    have heq : (qq : ℝ) * c e = (mm : ℝ) / (Bn : ℝ) := by
      rw [hBnR, hmm, hc]
      simp only [Polynomial.leadingCoeff]
      push_cast; ring
    rw [heq]
    refine lt_of_lt_of_le ?_ hd1
    have hHh : (Hn : ℝ) ^ e ≤ X ^ (τ * e) := by
      calc (Hn : ℝ) ^ e ≤ (X ^ τ) ^ e := pow_le_pow_left₀ (Nat.cast_nonneg _) hHle e
        _ = X ^ (τ * e) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hX0.le]
    have hNh : X ^ (e : ℝ) ≤ (N : ℝ) ^ e := by
      rw [Real.rpow_natCast]
      exact pow_le_pow_left₀ hX0.le hXN e
    have hXe : 0 < X ^ (e : ℝ) := by positivity
    have hτe : τ * K0 + τ * e ≤ 1 / 40 := by nlinarith
    have hlhs : C0 * T ^ K0 * Hn ^ e / (N : ℝ) ^ e ≤ X ^ (-(0.95 : ℝ)) := by
      rw [div_le_iff₀ (lt_of_lt_of_le hXe hNh), hTK]
      calc C0 * X ^ (τ * K0) * (Hn : ℝ) ^ e
          ≤ X ^ (1 / 100 : ℝ) * X ^ (τ * K0) * X ^ (τ * e) := by gcongr
        _ = X ^ (1 / 100 + τ * K0 + τ * e) := by rw [Real.rpow_add hX0, Real.rpow_add hX0]
        _ ≤ X ^ ((e : ℝ) - 0.95) := hrp _ _ (by linarith)
        _ = X ^ (-(0.95 : ℝ)) * X ^ (e : ℝ) := by rw [← Real.rpow_add hX0]; ring_nf
        _ ≤ X ^ (-(0.95 : ℝ)) * (N : ℝ) ^ e := by gcongr
    have hlt : X ^ (-(0.95 : ℝ)) < X ^ (-(0.9 : ℝ)) :=
      Real.rpow_lt_rpow_of_exponent_lt hX1 (by norm_num)
    have hgeB : X ^ (-(0.9 : ℝ)) ≤ 1 / (Bn : ℝ) := by
      rw [hBnR, Real.rpow_neg hX0.le, one_div]
      exact inv_anti₀ (by positivity) hbw
    linarith
  have hcount := hPAC N Hn T (Y ^ (-(1 / 4 : ℝ))) 0 c hXT hcond1 hH1
    (Real.rpow_nonneg (le_trans (Real.rpow_nonneg hX00 _) hY) _) hdio
  have hsub : ((Finset.range N).filter (fun x : ℕ => ¬ (Y ^ (-(1 / 4 : ℝ)) ≤
      H4.dist1 (((f.eval (x : ℤ) : ℤ) : ℝ) / (b : ℝ) ^ w)))).card ≤
      ((Finset.range N).filter (fun t : ℕ =>
        H4.dist1 (∑ i ∈ Finset.range (e + 1), c i * (t : ℝ) ^ i - 0)
          ≤ Y ^ (-(1 / 4 : ℝ)))).card := by
    refine Finset.card_le_card fun x hx => ?_
    simp only [Finset.mem_filter] at hx ⊢
    refine ⟨hx.1, ?_⟩
    rw [← hpoly x]
    push_neg at hx
    exact hx.2.le
  have hsubR := (Nat.cast_le (α := ℝ)).2 hsub
  have hNpos : (0 : ℝ) < N := lt_of_lt_of_le hX0 hXN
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
    have e3 : X ^ (-τ) ≤ X ^ (-θ) :=
      hrp _ _ (by have := min_le_right (θY / 4) (τ / 2); linarith)
    linarith
  have hlog : 2 * (1 + Real.log Hn) / T ≤ 6 * X ^ (-θ) := by
    have hl := Real.log_le_rpow_div (Nat.cast_nonneg Hn) (by norm_num : (0 : ℝ) < 1 / 2)
    have hs : (Hn : ℝ) ^ (1 / 2 : ℝ) ≤ X ^ (τ / 2) := by
      calc (Hn : ℝ) ^ (1 / 2 : ℝ) ≤ (X ^ τ) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hHle (by norm_num)
        _ = X ^ (τ / 2) := by rw [← Real.rpow_mul hX0.le]; ring_nf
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
      have h1 : 1 ≤ X ^ (τ / 2) := Real.one_le_rpow hX1.le (by positivity)
      linarith
    have hp : 0 < X ^ (τ / 2) := by positivity
    calc 2 * (1 + Real.log Hn) ≤ 6 * X ^ (τ / 2) := this
      _ = 6 * (X ^ (-(τ / 2)) * X ^ (τ / 2)) * X ^ (τ / 2) := by rw [e4]; ring
      _ ≤ 6 * (X ^ (-θ) * X ^ (τ / 2)) * X ^ (τ / 2) := by gcongr
      _ = 6 * X ^ (-θ) * (X ^ (τ / 2) * X ^ (τ / 2)) := by ring
  change (_ : ℝ) / (N : ℝ) ≤ 16 * X ^ (-θ)
  rw [div_le_iff₀ hNpos]
  have hX : 0 ≤ X ^ (-θ) := by positivity
  calc _ ≤ _ := hsubR
    _ ≤ 2 * Y ^ (-(1 / 4 : ℝ)) * N + 8 * N / ((Hn : ℝ) + 1) + 2 * N * (1 + Real.log Hn) / T :=
        hcount
    _ = (2 * Y ^ (-(1 / 4 : ℝ)) + 8 / ((Hn : ℝ) + 1) + 2 * (1 + Real.log Hn) / T) * N := by
        field_simp
    _ ≤ (2 * X ^ (-θ) + 8 * X ^ (-θ) + 6 * X ^ (-θ)) * N := by gcongr
    _ = 16 * X ^ (-θ) * N := by ring

/-- **PROVED (T3c, good `k₁`)**: for `k₁ ≥ 1` outside the bad set of `t3cBadK_holds`, the uniform-`x`
density of the T3c failure event `‖l (g_{k₁,lab0} − g_{k₁,ι})(x)/b^w‖ < Y^{-1/4}` is
`≤ 16 X^{-θ}`. -/
theorem t3cGood_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (θY : ℝ) (hθY : 0 < θY)
    (ρe : ℝ) (hρe : 0 < ρe) :
    ∃ θ : ℝ, 0 < θ ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ Y : ℝ, ((b : ℝ) ^ ν) ^ θY ≤ Y →
      ∀ P : ℤ[X], P.natDegree = d → ∀ {q : ℕ} (ρ : (Fin q → Bool) → ℤ) (ι : Fin q → Bool)
        (l : ℤ) (w : ℕ) (k : ℕ), 1 ≤ k → l ≠ 0 → ρ (lab0 q) ≠ ρ ι →
        (b : ℝ) ^ w ≤ ((b : ℝ) ^ ν) ^ (0.9 : ℝ) →
        (∀ q' : ℕ, 1 ≤ q' → (q' : ℝ) ≤ ((b : ℝ) ^ ν) ^ ρe →
          ¬ ((b : ℤ) ^ w ∣ (q' : ℤ) *
            (l * (labPG P ρ k (lab0 q) - labPG P ρ k ι).leadingCoeff))) →
        (((Finset.range (4 * b * b ^ ν)).filter (fun x : ℕ => ¬ (Y ^ (-(1 / 4 : ℝ)) ≤
          H4.dist1 (((Polynomial.C l * (labPG P ρ k (lab0 q) - labPG P ρ k ι)).eval (x : ℤ) : ℤ)
            / (b : ℝ) ^ w)))).card : ℝ) /
          ((4 * b * b ^ ν : ℕ) : ℝ) ≤ 16 * ((b : ℝ) ^ ν) ^ (-θ) := by
  obtain ⟨θ, hθ, ν0, H⟩ := eq9_countGoodG b hb d hd θY hθY ρe hρe
  refine ⟨θ, hθ, ν0, fun ν hν Y hY P hPd q ρ ι l w k hk hl hρ hbw hnd => ?_⟩
  have hP0 : P.leadingCoeff ≠ 0 := by
    intro h; rw [Polynomial.leadingCoeff_eq_zero] at h
    have : P.natDegree = 0 := by rw [h, Polynomial.natDegree_zero]
    omega
  obtain ⟨hdeg, hlead⟩ := labPG_diff P (by omega) hP0 ρ k hk ι hρ
  have hCl : (Polynomial.C l : ℤ[X]) ≠ 0 := by simpa using hl
  have hdeg' : (Polynomial.C l * (labPG P ρ k (lab0 q) - labPG P ρ k ι)).natDegree = d - 2 := by
    rw [Polynomial.natDegree_C_mul hl, hdeg, hPd]
  have hlead' : (Polynomial.C l * (labPG P ρ k (lab0 q) - labPG P ρ k ι)).leadingCoeff =
      l * (labPG P ρ k (lab0 q) - labPG P ρ k ι).leadingCoeff := by
    rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
  refine H ν hν Y hY _ w (by omega) (by omega) hbw ?_
  rw [hlead']
  exact hnd

end H4P.HL.UR.DC.IntMCP

#print axioms H4P.HL.UR.DC.IntMCP.eq9_countGoodG
#print axioms H4P.HL.UR.DC.IntMCP.t3cGood_holds
