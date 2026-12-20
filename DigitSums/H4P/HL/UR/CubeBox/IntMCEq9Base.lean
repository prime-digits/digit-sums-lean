import DigitSums.H4P.HL.UR.CubeBox.IntMCEq9Asm
import DigitSums.H4.IntUniformEq9Base

/-!
# mcL (G3-CORNERS §13.2, (B)): the family base estimate for any polynomial test

The base events of §7 for the family (the single test at path `0`, the base test, the mixed test
at `(0, lab0)`, and the new same-path test) are all of the form `‖f(z_0)/b^w‖ < Y^{-1/4}`,
`z_0 = x + Σ_h q_h u_h`, for an integer polynomial `f` of degree `1 ≤ e ≤ d - 1` with
`|lead f| Y^{0.007} ≤ b^w ≤ X^{0.9}` (G3-CORNERS §13.2, table). Here:

* `eq9_countG` (PROVED, no `P` at all): the uniform-`x` density of such an event is
  `≤ 16 X^{-θ}`, `θ` from `θ_Y` and `poly_arc_count e`, `e ≤ d - 1` (the proof of
  `claim_eq9_count`, with `k P'` replaced by a general `f`: `poly_arc_count` sees only the top
  coefficient; degree `e ≥ 1` instead of `d - 1 ≥ 2`, so the exponents are re-balanced:
  `τ (K + d) ≤ 1/40`, `C₀ ≤ X^{0.01}`);
* `eq9_transferMC` (PROVED from the family `StabilityMC`, `MassMC` bodies, any guard): the
  `(x, M, u)`-part of the family law of `F(z_0)` against uniform `x` (port of `eq9_transferU`);
* `MC.bmassP`, `eq9PolyBaseMC_of` : stability + mass ⟹ (B), savings before `P`.
-/

open Finset Polynomial

namespace H4P.HL.UR.DC.IntMC

open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.MultiCorner
open H4.Int H4.IntU
open scoped Classical

set_option maxHeartbeats 4000000 in
/-- **PROVED**: the counting leaf for a general integer polynomial test (no `P`). -/
theorem eq9_countG (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (θY : ℝ) (hθY : 0 < θY) :
    ∃ θ : ℝ, 0 < θ ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ Y : ℝ,
      ((b : ℝ) ^ ν) ^ θY ≤ Y → ∀ (f : ℤ[X]) (w : ℕ), 1 ≤ f.natDegree → f.natDegree ≤ d - 1 →
        (b : ℝ) ^ w ≤ ((b : ℝ) ^ ν) ^ (0.9 : ℝ) →
        (|(f.leadingCoeff : ℝ)|) * Y ^ (0.007 : ℝ) ≤ (b : ℝ) ^ w →
        (((Finset.range (4 * b ^ ν)).filter (fun x : ℕ => ¬ (Y ^ (-(1 / 4 : ℝ)) ≤
          H4.dist1 (((f.eval (x : ℤ) : ℤ) : ℝ) / (b : ℝ) ^ w)))).card : ℝ) /
          ((4 * b ^ ν : ℕ) : ℝ) ≤ 16 * ((b : ℝ) ^ ν) ^ (-θ) := by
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
  set τ : ℝ := min (θY / (1000 * (Kmx + d))) (1 / (40 * (Kmx + d))) with hτdef
  have hKd : (0 : ℝ) < Kmx + d := by linarith
  have hτ : 0 < τ := lt_min (by positivity) (by positivity)
  have hτ1 : τ * (Kmx + 1) ≤ θY / 1000 := by
    have h1 : τ ≤ θY / (1000 * (Kmx + d)) := min_le_left _ _
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  have hτ2 : τ * (Kmx + d) ≤ 1 / 40 := by
    have h1 : τ ≤ 1 / (40 * (Kmx + d)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  refine ⟨min (θY / 4) (τ / 2), lt_min (by positivity) (half_pos hτ), ?_⟩
  obtain ⟨n1, H1⟩ := claim_eq9_tend b hb τ hτ 2
  obtain ⟨n2, H2⟩ := claim_eq9_tend b hb (1 / 100) (by norm_num) Cmx
  obtain ⟨n3, H3⟩ := claim_eq9_tend b hb (0.006 * θY) (by positivity) (Cmx + 1)
  refine ⟨max n1 (max n2 n3), fun ν hν Y hY f w hf1 hfd hbw hkw => ?_⟩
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
  have hC0a : C0 + 1 ≤ X ^ (0.006 * θY) := by
    have := H3 ν (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hν)
    linarith
  set T : ℝ := X ^ τ with hT
  set Hn : ℕ := ⌊X ^ τ⌋₊ with hHn
  have hH1 : 1 ≤ Hn := Nat.le_floor (by push_cast; linarith)
  have hHle : (Hn : ℝ) ≤ X ^ τ := Nat.floor_le (by positivity)
  have hHlt : X ^ τ < Hn + 1 := Nat.lt_floor_add_one _
  set N : ℕ := 4 * b ^ ν with hNdef
  have hN : (N : ℝ) = 4 * X := by rw [hNdef]; push_cast; rfl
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
      _ ≤ 4 * X := by rw [Real.rpow_one]; linarith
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
    have hXs : X ^ (τ * (K0 + 1)) ≤ X ^ (0.001 * θY) := hrp _ _ (by nlinarith)
    have hYp : X ^ (0.007 * θY) ≤ Y ^ (0.007 : ℝ) := by
      calc X ^ (0.007 * θY) = (X ^ θY) ^ (0.007 : ℝ) := by
            rw [← Real.rpow_mul hX0.le]; ring_nf
        _ ≤ Y ^ (0.007 : ℝ) := Real.rpow_le_rpow (by positivity) hY (by norm_num)
    have hqa : (qq : ℝ) < Y ^ (0.007 : ℝ) := by
      have hpos : 0 < X ^ (0.001 * θY) := by positivity
      have e1 : X ^ (0.006 * θY) * X ^ (0.001 * θY) = X ^ (0.007 * θY) := by
        rw [← Real.rpow_add hX0]; ring_nf
      calc (qq : ℝ) ≤ C0 * X ^ (τ * (K0 + 1)) := hq'
        _ ≤ C0 * X ^ (0.001 * θY) := by gcongr
        _ < X ^ (0.006 * θY) * X ^ (0.001 * θY) := by
            apply mul_lt_mul_of_pos_right _ hpos; linarith
        _ = X ^ (0.007 * θY) := e1
        _ ≤ _ := hYp
    set mm : ℤ := qq * f.leadingCoeff with hmm
    have hm0 : mm ≠ 0 :=
      mul_ne_zero (by exact_mod_cast (by omega : qq ≠ 0)) hlead0
    set Bn : ℤ := (b : ℤ) ^ w with hBn
    have hBpos : 0 < Bn := by rw [hBn]; positivity
    have hBnR : ((Bn : ℤ) : ℝ) = (b : ℝ) ^ w := by rw [hBn]; push_cast; rfl
    have hmB : |mm| < Bn := by
      have hmR : |(mm : ℝ)| = (qq : ℝ) * a1 := by
        rw [hmm, ha1def]; push_cast
        rw [abs_mul, Nat.abs_cast]
      have ha0 : 0 < a1 := by linarith
      have : |(mm : ℝ)| < (Bn : ℝ) := by
        rw [hmR, hBnR]
        calc (qq : ℝ) * a1 < Y ^ (0.007 : ℝ) * a1 := mul_lt_mul_of_pos_right hqa ha0
          _ = a1 * Y ^ (0.007 : ℝ) := by ring
          _ ≤ (b : ℝ) ^ w := hkw
      rw [← Int.cast_abs] at this
      exact_mod_cast this
    have hd1 := claim_eq9_dist1_int mm Bn hBpos hm0 hmB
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
      rw [hN, Real.rpow_natCast]
      exact pow_le_pow_left₀ hX0.le (by linarith) e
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
  have hNpos : (0 : ℝ) < N := by rw [hN]; linarith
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


set_option maxHeartbeats 4000000 in
/-- **PROVED** (port of `eq9_transferU`, under any guard `G`): from the family stability and mass
statements (the bodies of `StabilityMC`, `MassMC`), the `(x, M, u)`-part of the family law of an
event of `z_0 = x + Σ_h q_h u_h` is at most its uniform-`x` density plus a power. -/
theorem eq9_transferMC (G : Prm → Prop) (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (q : ℕ)
    (hS : RegimeU d (fun pr => G pr → ∃ c2 : ℝ, 0 < c2 ∧ ∃ η : ℝ, 0 < η ∧ ForPU b d pr
      (fun _ cts => ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ m : ℕ,
        ∀ ρ : (Fin q → Bool) → ℤ, FamOK b ν η m ρ → ∀ (u : Fin (cts ν).H → ℕ → ℤ) (y : ℕ → ℤ),
        (∀ h M, (|u h M| : ℝ) ≤ ((b : ℝ) ^ ν) ^ ((cts ν).Δ / 10)) →
        (∀ M, (|y M| : ℝ) ≤ ((b : ℝ) ^ ν) ^ ((cts ν).Δ / 10)) →
        ∑ x ∈ Finset.Ico (-((cts ν).Xn : ℤ)) (5 * (cts ν).Xn), ∑ M ∈ (cts ν).Mset,
          |MC.WextP (cts ν) m ρ 1
              (x + ∑ h : Fin (cts ν).H, (cts ν).q h M * u h M + ((cts ν).Q : ℤ) * y M) M
            - MC.WextP (cts ν) m ρ 1 x M| / MC.ZP (cts ν) m 1
              / (4 * ((cts ν).Xn : ℝ) * (cts ν).Mset.card)
          ≤ C * ((b : ℝ) ^ ν) ^ (-c2))))
    (hM : RegimeU d (fun pr => G pr → ∃ c : ℝ, 0 < c ∧ ∃ η : ℝ, 0 < η ∧ ForPU b d pr
      (fun _ cts => ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ m : ℕ,
        ∀ ρ : (Fin q → Bool) → ℤ, FamOK b ν η m ρ →
        |∑ x ∈ Finset.range (4 * (cts ν).Xn), ∑ M ∈ (cts ν).Mset, MC.jwP (cts ν) m ρ x M - 1|
          ≤ C * ((b : ℝ) ^ ν) ^ (-c) ∧
        ∑ x ∈ Finset.range (4 * (cts ν).Xn),
            |∑ M ∈ (cts ν).Mset, MC.jwP (cts ν) m ρ x M - ((4 * (cts ν).Xn : ℕ) : ℝ)⁻¹|
          ≤ C * ((b : ℝ) ^ ν) ^ (-c)))) :
    RegimeU d (fun pr => G pr → ∃ c : ℝ, 0 < c ∧ ∃ η : ℝ, 0 < η ∧ ForPU b d pr (fun _ cts =>
      ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ m : ℕ, ∀ ρ : (Fin q → Bool) → ℤ,
        FamOK b ν η m ρ → ∀ F : ℤ → Prop,
        ∑ x ∈ Finset.Ico (cts ν).Xn (2 * (cts ν).Xn), ∑ M ∈ (cts ν).Mset, ∑ u ∈ (cts ν).ubox,
          (if F ((x : ℤ) + ∑ h : Fin (cts ν).H, (cts ν).q h M * (u h : ℤ)) then 0
            else MC.jwP (cts ν) m ρ x M * ∏ h : Fin (cts ν).H, (((cts ν).R h : ℝ))⁻¹)
        ≤ (((Finset.range (4 * (cts ν).Xn)).filter (fun x : ℕ => ¬ F x)).card : ℝ) /
            ((4 * (cts ν).Xn : ℕ) : ℝ) + C * (cts ν).Xr ^ (-c))) := by
  refine regimeU_mono (regimeU_and (eq9_basic3U d hd) (regimeU_and hS hM)) ?_
  rintro pr ⟨⟨hη, hηΔ, hχ, hχ1⟩, hst', hms'⟩ hg
  obtain ⟨c2, hc2, ηs, hηs, hst⟩ := hst' hg
  obtain ⟨cm, hcm, ηm, hηm, hms⟩ := hms' hg
  refine ⟨min c2 cm, lt_min hc2 hcm, min ηs ηm, lt_min hηs hηm, ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨C2, hC2, ν2, H2⟩ := hst P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨Cm, hCm, νm, Hm⟩ := hms P hPd hlead CP hCP ν1 bands hbands
  subst hPd
  refine ⟨C2 + Cm, by positivity, max ν2 νm, fun ν hν m ρ hF F => ?_⟩
  set ct : Ctx := ⟨b, P, withCP pr CP, ν, bands ν⟩ with hct
  have hb1' : 1 ≤ b := by omega
  have hFs : FamOK b ν ηs m ρ := famOK_mono hb1' (min_le_left _ _) hF
  have hFm : FamOK b ν ηm m ρ := famOK_mono hb1' (min_le_right _ _) hF
  have hηc : 0 < ct.pr.η1 := hη
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
  have hX1 : 1 ≤ ct.Xr := one_le_pow₀ hb1
  have hX0 : 0 ≤ ct.Xr := by linarith
  have hZ0 : 0 ≤ MC.ZP ct m 1 := MC.ZP_nonneg ct m 1
  set D : ℝ := 4 * (ct.Xn : ℝ) * ct.Mset.card with hD
  have hD0 : 0 ≤ D := by positivity
  have hjw : ∀ (x : ℤ) M, MC.jwP ct m ρ x M = MC.WextP ct m ρ 1 x M / MC.ZP ct m 1 / D :=
    fun x M => rfl
  have hW0 : ∀ (x : ℤ) M, 0 ≤ MC.WextP ct m ρ 1 x M := by
    intro x M
    unfold MC.WextP
    split_ifs
    · unfold MC.WP
      refine Finset.prod_nonneg fun τ _ => ?_
      unfold H4.ptent
      have : 0 ≤ 1 * MC.sigP ct τ := by unfold MC.sigP Ctx.Xr; positivity
      exact mul_nonneg (inv_nonneg.2 this) (le_max_left _ _)
    · exact le_rfl
  have hWs : ∀ (x : ℤ) M, MC.WextP ct m ρ 1 x M ≠ 0 → 0 ≤ x ∧ x < 4 * (ct.Xn : ℤ) := by
    intro x M h
    unfold MC.WextP at h
    split_ifs at h with h1
    · exact h1
    · exact absurd rfl h
  have hstab := H2 ν (le_trans (le_max_left _ _) hν) m ρ hFs
  have hmass := (Hm ν (le_trans (le_max_right _ _) hν) m ρ hFm).2
  set K : ℝ := (((Finset.range (4 * ct.Xn)).filter (fun x : ℕ => ¬ F x)).card : ℝ) /
      ((4 * ct.Xn : ℕ) : ℝ) + (C2 + Cm) * ct.Xr ^ (-min c2 cm) with hK
  have hpow : ∀ c, min c2 cm ≤ c → ct.Xr ^ (-c) ≤ ct.Xr ^ (-min c2 cm) := fun c hc =>
    Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have hper : ∀ u ∈ ct.ubox, ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ ct.Mset,
      (if F ((x : ℤ) + ∑ h : Fin ct.H, ct.q h M * (u h : ℤ)) then 0 else MC.jwP ct m ρ x M)
        ≤ K := by
    intro u hu
    set S : ℕ → ℤ := fun M => ∑ h : Fin ct.H, ct.q h M * (u h : ℤ) with hS
    have hu' : ∀ (h : Fin ct.H) (M : ℕ),
        (|((u h : ℕ) : ℤ)| : ℝ) ≤ ((b : ℝ) ^ ν) ^ (ct.Δ / 10) := by
      intro h M
      have hR : u h < ct.R h := by
        have := Fintype.mem_piFinset.1 hu h
        simpa using this
      have e1 : ((u h : ℕ) : ℝ) ≤ ct.Xr ^ ct.η h := by
        have : ((u h : ℕ) : ℝ) < (ct.R h : ℝ) := by exact_mod_cast hR
        have h2 : (ct.R h : ℝ) ≤ ct.Xr ^ ct.η h := by
          unfold Ctx.R; exact Nat.floor_le (Real.rpow_nonneg hX0 _)
        linarith
      have hηh : ct.η h ≤ ct.Δ / 10 := by
        unfold Ctx.η
        have : ct.pr.χ ^ (2 * (h : ℕ)) ≤ 1 := pow_le_one₀ hχ.le hχ1
        have : ct.pr.χ ^ (2 * (h : ℕ)) * ct.pr.η1 ≤ ct.pr.η1 := by nlinarith
        exact this.trans hηΔ
      have e2 : ct.Xr ^ ct.η h ≤ ct.Xr ^ (ct.Δ / 10) :=
        Real.rpow_le_rpow_of_exponent_le hX1 hηh
      push_cast
      rw [abs_of_nonneg (Nat.cast_nonneg _)]
      exact e1.trans e2
    have hst' := hstab (fun h _ => ((u h : ℕ) : ℤ)) (fun _ => 0) hu' (fun _ => by
      simp only [abs_zero, Int.cast_zero]; positivity)
    simp only [mul_zero, add_zero] at hst'
    have hsplit : ∀ (x : ℕ) M, (if F ((x : ℤ) + S M) then 0 else MC.jwP ct m ρ x M) ≤
        (if F ((x : ℤ) + S M) then 0
          else MC.WextP ct m ρ 1 ((x : ℤ) + S M) M / MC.ZP ct m 1 / D) +
        |MC.WextP ct m ρ 1 ((x : ℤ) + S M) M - MC.WextP ct m ρ 1 x M| / MC.ZP ct m 1 / D := by
      intro x M
      have hE : 0 ≤ |MC.WextP ct m ρ 1 ((x : ℤ) + S M) M - MC.WextP ct m ρ 1 x M|
          / MC.ZP ct m 1 / D := by positivity
      split_ifs
      · linarith
      · rw [hjw, ← add_div, ← add_div]
        refine div_le_div_of_nonneg_right (div_le_div_of_nonneg_right ?_ hZ0) hD0
        have := le_abs_self (MC.WextP ct m ρ 1 x M - MC.WextP ct m ρ 1 ((x : ℤ) + S M) M)
        rw [abs_sub_comm] at this
        linarith
    have hmain : ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ ct.Mset,
        (if F ((x : ℤ) + S M) then 0
          else MC.WextP ct m ρ 1 ((x : ℤ) + S M) M / MC.ZP ct m 1 / D)
        ≤ (((Finset.range (4 * ct.Xn)).filter (fun x : ℕ => ¬ F x)).card : ℝ) /
            ((4 * ct.Xn : ℕ) : ℝ) + Cm * ct.Xr ^ (-cm) := by
      rw [Finset.sum_comm]
      have h1 : ∀ M ∈ ct.Mset, ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn),
          (if F ((x : ℤ) + S M) then 0
            else MC.WextP ct m ρ 1 ((x : ℤ) + S M) M / MC.ZP ct m 1 / D)
          ≤ ∑ x ∈ Finset.range (4 * ct.Xn), (if F (x : ℤ) then 0 else MC.jwP ct m ρ x M) := by
        intro M _
        refine claim_eq9_shift _ (S M) (4 * ct.Xn)
          (fun z => if F z then 0 else MC.WextP ct m ρ 1 z M / MC.ZP ct m 1 / D)
          (fun z => ?_) (fun z hz => ?_)
        · split_ifs
          · exact le_rfl
          · exact div_nonneg (div_nonneg (hW0 _ _) hZ0) hD0
        · split_ifs at hz with hF
          · exact absurd rfl hz
          · have : MC.WextP ct m ρ 1 z M ≠ 0 := by
              intro h0; apply hz; rw [h0]; simp
            have := hWs z M this
            exact ⟨this.1, by exact_mod_cast this.2⟩
      refine (Finset.sum_le_sum h1).trans ?_
      rw [Finset.sum_comm]
      have h2 : ∀ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ ct.Mset,
          (if F (x : ℤ) then 0 else MC.jwP ct m ρ x M)
          ≤ (if F (x : ℤ) then 0 else ((4 * ct.Xn : ℕ) : ℝ)⁻¹) +
            |∑ M ∈ ct.Mset, MC.jwP ct m ρ x M - ((4 * ct.Xn : ℕ) : ℝ)⁻¹| := by
        intro x _
        split_ifs
        · simp
        · have := le_abs_self (∑ M ∈ ct.Mset, MC.jwP ct m ρ x M - ((4 * ct.Xn : ℕ) : ℝ)⁻¹)
          linarith
      refine (Finset.sum_le_sum h2).trans ?_
      rw [Finset.sum_add_distrib]
      refine add_le_add (le_of_eq ?_) hmass
      rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul,
        div_eq_mul_inv]
    have herr : ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ ct.Mset,
        |MC.WextP ct m ρ 1 ((x : ℤ) + S M) M - MC.WextP ct m ρ 1 x M| / MC.ZP ct m 1 / D
          ≤ C2 * ct.Xr ^ (-c2) := by
      refine le_trans ?_ hst'
      have hinj : Set.InjOn (fun x : ℕ => (x : ℤ))
          ((Finset.Ico ct.Xn (2 * ct.Xn) : Finset ℕ) : Set ℕ) := by
        intro x _ y _ h; simpa using h
      rw [← Finset.sum_image (f := fun z : ℤ => ∑ M ∈ ct.Mset,
        |MC.WextP ct m ρ 1 (z + S M) M - MC.WextP ct m ρ 1 z M| / MC.ZP ct m 1 / D) hinj]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun z _ _ =>
        Finset.sum_nonneg fun M _ => by positivity)
      intro z hz
      simp only [Finset.mem_image, Finset.mem_Ico] at hz
      obtain ⟨x, ⟨h1, h2⟩, rfl⟩ := hz
      rw [Finset.mem_Ico]
      change -(ct.Xn : ℤ) ≤ (x : ℤ) ∧ (x : ℤ) < 5 * (ct.Xn : ℤ)
      constructor <;> omega
    calc ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ ct.Mset,
          (if F ((x : ℤ) + S M) then 0 else MC.jwP ct m ρ x M)
        ≤ ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ ct.Mset,
          ((if F ((x : ℤ) + S M) then 0
              else MC.WextP ct m ρ 1 ((x : ℤ) + S M) M / MC.ZP ct m 1 / D) +
            |MC.WextP ct m ρ 1 ((x : ℤ) + S M) M - MC.WextP ct m ρ 1 x M| / MC.ZP ct m 1 / D) :=
          Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun M _ => hsplit x M
      _ = _ + _ := by simp only [Finset.sum_add_distrib]
      _ ≤ _ := add_le_add hmain herr
      _ ≤ K := by
          rw [hK]
          have a1 := mul_le_mul_of_nonneg_left (hpow cm (min_le_right _ _)) hCm
          have a2 := mul_le_mul_of_nonneg_left (hpow c2 (min_le_left _ _)) hC2
          nlinarith
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  have hsumu : ∑ u ∈ ct.ubox, ∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹ ≤ 1 := by
    unfold Ctx.ubox
    rw [← Finset.prod_univ_sum (ι := Fin ct.H) (fun h => Finset.range (ct.R h))
      (fun h (_ : ℕ) => ((ct.R h : ℝ))⁻¹)]
    refine Finset.prod_le_one₀ (fun h _ => ?_) fun h _ => ?_
    · exact Finset.sum_nonneg fun _ _ => inv_nonneg.2 (Nat.cast_nonneg _)
    · simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      by_cases h0 : (ct.R h : ℝ) = 0
      · simp [h0]
      · rw [mul_inv_cancel₀ h0]
  have hP0 : 0 ≤ ∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹ :=
    Finset.prod_nonneg fun _ _ => inv_nonneg.2 (Nat.cast_nonneg _)
  calc ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ ct.Mset, ∑ u ∈ ct.ubox,
        (if F ((x : ℤ) + ∑ h : Fin ct.H, ct.q h M * (u h : ℤ)) then 0
          else MC.jwP ct m ρ x M * ∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹)
      = ∑ u ∈ ct.ubox, (∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹) *
          ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ ct.Mset,
            (if F ((x : ℤ) + ∑ h : Fin ct.H, ct.q h M * (u h : ℤ)) then 0
              else MC.jwP ct m ρ x M) := by
        refine Eq.trans (Finset.sum_congr rfl fun x _ => Finset.sum_comm) ?_
        refine Eq.trans Finset.sum_comm ?_
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun M _ => ?_
        split_ifs <;> ring
    _ ≤ ∑ u ∈ ct.ubox, (∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹) * K :=
        Finset.sum_le_sum fun u hu => mul_le_mul_of_nonneg_left (hper u hu) hP0
    _ = (∑ u ∈ ct.ubox, ∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹) * K := by rw [Finset.sum_mul]
    _ ≤ 1 * K := mul_le_mul_of_nonneg_right hsumu hK0
    _ = K := one_mul K


/-- the `(x, M, u)`-part of the family law of the base points `z_0 = x + Σ_h q_h u_h` where the
event `F` fails. -/
noncomputable def MC.bmassP (ct : Ctx) {q : ℕ} (m : ℕ) (ρ : (Fin q → Bool) → ℤ)
    (F : ℤ → Prop) : ℝ :=
  ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ ct.Mset, ∑ u ∈ ct.ubox,
    if F ((x : ℤ) + ∑ h : Fin ct.H, ct.q h M * (u h : ℤ)) then 0
    else MC.jwP ct m ρ x M * ∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹

/-- **(B)**, the family base estimate (G3-CORNERS §13.2): for every integer polynomial `f` of
degree `1 ≤ e ≤ d - 1` with `|lead f| Y^{0.007} ≤ b^w ≤ X^{0.9}`, the family-law mass of
`‖f(z_0)/b^w‖ < Y^{-1/4}` is a power, savings and offset exponent before `P`. -/
def Eq9PolyBaseMC (G : Prm → Prop) (b d q : ℕ) : Prop :=
  RegimeU d (fun pr => G pr → ∃ θ : ℝ, 0 < θ ∧ ∃ η : ℝ, 0 < η ∧ ForPU b d pr (fun _ cts =>
    ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ m : ℕ, ∀ ρ : (Fin q → Bool) → ℤ,
      FamOK b ν η m ρ → ∀ (f : ℤ[X]) (w : ℕ), 1 ≤ f.natDegree → f.natDegree ≤ d - 1 →
        (b : ℝ) ^ w ≤ ((b : ℝ) ^ ν) ^ (0.9 : ℝ) →
        |(f.leadingCoeff : ℝ)| * ((cts ν).Y : ℝ) ^ (0.007 : ℝ) ≤ (b : ℝ) ^ w →
        MC.bmassP (cts ν) m ρ (fun z => ((cts ν).Y : ℝ) ^ (-(1 / 4 : ℝ)) ≤
          H4.dist1 (((f.eval z : ℤ) : ℝ) / (b : ℝ) ^ w)) ≤ C * ((b : ℝ) ^ ν) ^ (-θ)))

set_option maxHeartbeats 2000000 in
/-- **PROVED** (from the family stability and mass bodies, any guard): (B) (port of
`eq9BaseU_holds`, with `eq9_countG` for a general polynomial). -/
theorem eq9PolyBaseMC_of (G : Prm → Prop) (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (q : ℕ)
    (hS : RegimeU d (fun pr => G pr → ∃ c2 : ℝ, 0 < c2 ∧ ∃ η : ℝ, 0 < η ∧ ForPU b d pr
      (fun _ cts => ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ m : ℕ,
        ∀ ρ : (Fin q → Bool) → ℤ, FamOK b ν η m ρ → ∀ (u : Fin (cts ν).H → ℕ → ℤ) (y : ℕ → ℤ),
        (∀ h M, (|u h M| : ℝ) ≤ ((b : ℝ) ^ ν) ^ ((cts ν).Δ / 10)) →
        (∀ M, (|y M| : ℝ) ≤ ((b : ℝ) ^ ν) ^ ((cts ν).Δ / 10)) →
        ∑ x ∈ Finset.Ico (-((cts ν).Xn : ℤ)) (5 * (cts ν).Xn), ∑ M ∈ (cts ν).Mset,
          |MC.WextP (cts ν) m ρ 1
              (x + ∑ h : Fin (cts ν).H, (cts ν).q h M * u h M + ((cts ν).Q : ℤ) * y M) M
            - MC.WextP (cts ν) m ρ 1 x M| / MC.ZP (cts ν) m 1
              / (4 * ((cts ν).Xn : ℝ) * (cts ν).Mset.card)
          ≤ C * ((b : ℝ) ^ ν) ^ (-c2))))
    (hM : RegimeU d (fun pr => G pr → ∃ c : ℝ, 0 < c ∧ ∃ η : ℝ, 0 < η ∧ ForPU b d pr
      (fun _ cts => ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ m : ℕ,
        ∀ ρ : (Fin q → Bool) → ℤ, FamOK b ν η m ρ →
        |∑ x ∈ Finset.range (4 * (cts ν).Xn), ∑ M ∈ (cts ν).Mset, MC.jwP (cts ν) m ρ x M - 1|
          ≤ C * ((b : ℝ) ^ ν) ^ (-c) ∧
        ∑ x ∈ Finset.range (4 * (cts ν).Xn),
            |∑ M ∈ (cts ν).Mset, MC.jwP (cts ν) m ρ x M - ((4 * (cts ν).Xn : ℕ) : ℝ)⁻¹|
          ≤ C * ((b : ℝ) ^ ν) ^ (-c)))) :
    Eq9PolyBaseMC G b d q := by
  refine regimeU_mono (regimeU_and (eq9_transferMC G b hb d hd q hS hM)
    (lGrowthU_holds b hb d hd)) ?_
  rintro pr ⟨htr', hLg⟩ hg
  obtain ⟨c, hc, η, hη, htr⟩ := htr' hg
  obtain ⟨θY, hθY, HL0⟩ := hLg 1 one_pos
  obtain ⟨θ, hθ, νk, Hk⟩ := eq9_countG b hb d hd θY hθY
  refine ⟨min θ c, lt_min hθ hc, η, hη, ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨C, hC, νt, Ht⟩ := htr P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨νL, HL⟩ := HL0 P hPd hlead CP hCP ν1 bands hbands
  refine ⟨16 + C, by positivity, max (max νt νL) (max νk 1),
    fun ν hν m ρ hF f w hf1 hfd hbw hkw => ?_⟩
  have hνt : νt ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hν
  have hνL : νL ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hν
  have hνk : νk ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν
  have hν1 : 1 ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hν
  set ct : Ctx := ⟨b, P, withCP pr CP, ν, bands ν⟩ with hct
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have hX1 : (1 : ℝ) ≤ (b : ℝ) ^ ν := one_le_pow₀ hb1.le
  have hY : ((b : ℝ) ^ ν) ^ θY ≤ (ct.Y : ℝ) := by
    have h1 := HL ν hνL
    have h2 := claim_eq9_L_le_Y ct hb
    have h3 : 1 < ((b : ℝ) ^ ν) ^ θY := Real.one_lt_rpow (one_lt_pow₀ hb1 (by omega)) hθY
    by_contra hlt
    push_neg at hlt
    have : max 1 (ct.Y : ℝ) < ((b : ℝ) ^ ν) ^ θY := max_lt h3 hlt
    have : (ct.L 1 : ℝ) ≤ max 1 (ct.Y : ℝ) := h2
    linarith
  have h1 := Ht ν hνt m ρ hF (fun z => (ct.Y : ℝ) ^ (-(1 / 4 : ℝ)) ≤
    H4.dist1 (((f.eval z : ℤ) : ℝ) / (b : ℝ) ^ w))
  have h2 := Hk ν hνk (ct.Y : ℝ) hY f w hf1 hfd hbw hkw
  have hpow : ∀ e, min θ c ≤ e → ((b : ℝ) ^ ν) ^ (-e) ≤ ((b : ℝ) ^ ν) ^ (-min θ c) :=
    fun e he => Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have a1 := mul_le_mul_of_nonneg_left (hpow θ (min_le_left _ _)) (by norm_num : (0 : ℝ) ≤ 16)
  have a2 := mul_le_mul_of_nonneg_left (hpow c (min_le_right _ _)) hC
  have h1' : MC.bmassP ct m ρ (fun z => (ct.Y : ℝ) ^ (-(1 / 4 : ℝ)) ≤
      H4.dist1 (((f.eval z : ℤ) : ℝ) / (b : ℝ) ^ w)) ≤
      (((Finset.range (4 * ct.Xn)).filter (fun x : ℕ => ¬ ((ct.Y : ℝ) ^ (-(1 / 4 : ℝ)) ≤
        H4.dist1 (((f.eval (x : ℤ) : ℤ) : ℝ) / (b : ℝ) ^ w)))).card : ℝ) /
          ((4 * ct.Xn : ℕ) : ℝ) + C * ((b : ℝ) ^ ν) ^ (-c) := h1
  have h2' : (((Finset.range (4 * ct.Xn)).filter (fun x : ℕ => ¬ ((ct.Y : ℝ) ^ (-(1 / 4 : ℝ)) ≤
        H4.dist1 (((f.eval (x : ℤ) : ℤ) : ℝ) / (b : ℝ) ^ w)))).card : ℝ) /
          ((4 * ct.Xn : ℕ) : ℝ) ≤ 16 * ((b : ℝ) ^ ν) ^ (-θ) := h2
  show MC.bmassP ct m ρ _ ≤ (16 + C) * ((b : ℝ) ^ ν) ^ (-min θ c)
  nlinarith

end H4P.HL.UR.DC.IntMC

#print axioms H4P.HL.UR.DC.IntMC.eq9_countG
#print axioms H4P.HL.UR.DC.IntMC.eq9_transferMC
#print axioms H4P.HL.UR.DC.IntMC.eq9PolyBaseMC_of
