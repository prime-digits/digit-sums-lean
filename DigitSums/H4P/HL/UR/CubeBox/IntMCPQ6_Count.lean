import DigitSums.H4P.HL.UR.CubeBox.IntMCPQ5_Eq9Shift
import DigitSums.H4P.HL.UR.CubeBox.IntMCPD_Eq9FCount
import DigitSums.H4.IntPQUniformEq9D

/-!
# App. G, `d = 2` pairs (IntMCPQ6): counting for path-`0` tests with TWO offsets

At `d = 2` the path-`0` slope of a label `(k, ι)` is `g_{k,ι} = (Q_k(· + ρ_ι))'` (`labPG`), a LINEAR
polynomial with the public top coefficient `2 a k²` for every offset (`labPG_top`). A mixed test
`‖(k g_{k₁,ι₁} + k' g_{k_i,ι₂})(z₀)/b^w‖` is therefore a linear test `c x + e` whose slope is the
public `claimPQ_eq9_topA P k k' k₁ k_i`; the two offsets only move the constant `e`, which is in
general NOT an `x`-shift. The general-linear arc count is the general-polynomial leaf
`IntMCP.eq9_countGoodG` (no `P`), used at its degree parameter `3` (so `1 ≤ deg f ≤ 2`) for `f` of
degree `1`; the bad dilates are the public `d = 2` ones (`bad_singleQU`, `badpairsQU`).

* **`PMCQ9.countSQ`** (same dilate, `k + k' ≠ 0`), **`PMCQ9.countDQ`** (two dilates,
  `k ≠ 0 ∨ k' ≠ 0`): uniform density over `(k₁, k₂, x)` `≤ C X^{-θ}`, `θ` before `P`, no condition
  on `ρ`.
-/

open Finset Polynomial
open scoped Classical
set_option linter.unusedVariables false

namespace H4P.HL.UR.DC.IntMCPQ

open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.MultiCorner H4P.HL.UR.DC.IntMC H4P.HL.UR.DC.IntMCP
open H4 H4.Int H4.IntP H4.IntPU H4.IntPQ H4.IntPQU

noncomputable section

namespace PMCQ9

theorem labPGQ_coeff (P : ℤ[X]) (hd : P.natDegree = 2) (hP0 : P.leadingCoeff ≠ 0) {q : ℕ}
    (ρ : (Fin q → Bool) → ℤ) (k : ℕ) (hk : 1 ≤ k) (ι : Fin q → Bool) :
    (labPG P ρ k ι).coeff (P.natDegree - 1) = (derivative (Pk P k)).coeff (P.natDegree - 1) ∧
    ∀ n, P.natDegree - 1 < n → (labPG P ρ k ι).coeff n = 0 := by
  obtain ⟨h1, h2⟩ := labPG_top P (by omega) hP0 ρ k hk ι
  refine ⟨?_, fun n hn => Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)⟩
  rw [← h2, Polynomial.leadingCoeff, h1]

theorem fPairQ_coeff (P : ℤ[X]) (hd : P.natDegree = 2) (hP0 : P.leadingCoeff ≠ 0) {q : ℕ}
    (ρ : (Fin q → Bool) → ℤ) (k k' : ℤ) (k1 k2 : ℕ) (hk1 : 1 ≤ k1) (hk2 : 1 ≤ k2)
    (ι1 ι2 : Fin q → Bool) :
    (PMC9.fPair P ρ k k' k1 k2 ι1 ι2).coeff (P.natDegree - 1) = claimPQ_eq9_topA P k k' k1 k2 ∧
    ∀ n, P.natDegree - 1 < n → (PMC9.fPair P ρ k k' k1 k2 ι1 ι2).coeff n = 0 := by
  obtain ⟨a1, b1⟩ := labPGQ_coeff P hd hP0 ρ k1 hk1 ι1
  obtain ⟨a2, b2⟩ := labPGQ_coeff P hd hP0 ρ k2 hk2 ι2
  unfold PMC9.fPair claimPQ_eq9_topA
  refine ⟨?_, fun n hn => ?_⟩
  · rw [coeff_add, coeff_C_mul, coeff_C_mul, a1, a2]
  · rw [coeff_add, coeff_C_mul, coeff_C_mul, b1 n hn, b2 n hn]; ring

theorem topAQ_same (P : ℤ[X]) (k k' : ℤ) (k1 : ℕ) :
    claimPQ_eq9_topA P k k' k1 k1 = (k + k') * (derivative (Pk P k1)).coeff (P.natDegree - 1) := by
  unfold claimPQ_eq9_topA; ring

theorem dcoeffQ_ne (P : ℤ[X]) (hd : P.natDegree = 2) (hP0 : P.leadingCoeff ≠ 0) (k : ℕ)
    (hk : 1 ≤ k) : (derivative (Pk P k)).coeff (P.natDegree - 1) ≠ 0 := by
  rw [claimP_eq9_coeff_top P (by omega)]
  refine mul_ne_zero (mul_ne_zero hP0 (by exact_mod_cast (by omega : P.natDegree ≠ 0)))
    (pow_ne_zero _ (by exact_mod_cast (by omega : k ≠ 0)))

theorem fPairQ_lead (P : ℤ[X]) (hd : P.natDegree = 2) (hP0 : P.leadingCoeff ≠ 0) {q : ℕ}
    (ρ : (Fin q → Bool) → ℤ) (k k' : ℤ) (k1 k2 : ℕ) (hk1 : 1 ≤ k1) (hk2 : 1 ≤ k2)
    (ι1 ι2 : Fin q → Bool) (hA : claimPQ_eq9_topA P k k' k1 k2 ≠ 0) :
    (PMC9.fPair P ρ k k' k1 k2 ι1 ι2).natDegree = 1 ∧
    (PMC9.fPair P ρ k k' k1 k2 ι1 ι2).leadingCoeff = claimPQ_eq9_topA P k k' k1 k2 := by
  obtain ⟨h1, h2⟩ := fPairQ_coeff P hd hP0 ρ k k' k1 k2 hk1 hk2 ι1 ι2
  have := MC.natDeg_lead_of _ _ _ h1 hA h2
  rw [hd] at this
  exact this

set_option maxHeartbeats 4000000 in
/-- **PROVED: counting, same dilate, `d = 2`, any two offsets** (`k + k' ≠ 0`). -/
theorem countSQ (b : ℕ) (hb : 2 ≤ b) (u : ℝ) (hu : 0 < u) (θY : ℝ) (hθY : 0 < θY) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ P : ℤ[X], P.natDegree = 2 → ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
      ∀ K, Kok b u ν K → ∀ Y : ℝ, ((b : ℝ) ^ ν) ^ θY ≤ Y →
      ∀ {q : ℕ} (ρ : (Fin q → Bool) → ℤ) (ι1 ι2 : Fin q → Bool) (k k' : ℤ) (w : ℕ),
        k + k' ≠ 0 → (b : ℝ) ^ w ≤ ((b : ℝ) ^ ν) ^ (0.9 : ℝ) →
        (|(k : ℝ)| + |(k' : ℝ)|) * Y ^ (0.008 : ℝ) ≤ (b : ℝ) ^ w →
        (∑ k1 ∈ Finset.Ico K (2 * K), ∑ k2 ∈ Finset.Ico K (2 * K),
          (((Finset.range (4 * b * b ^ ν)).filter (fun x : ℕ => ¬ (Y ^ (-(1 / 4 : ℝ)) ≤
            H4.dist1 ((((PMC9.fPair P ρ k k' k1 k1 ι1 ι2).eval (x : ℤ) : ℤ) : ℝ) /
              (b : ℝ) ^ w)))).card : ℝ)) / (((4 * b * b ^ ν : ℕ) : ℝ) * (K : ℝ) ^ 2)
          ≤ C * ((b : ℝ) ^ ν) ^ (-θ) := by
  obtain ⟨ρe, hρe, θb, hθb, HB'⟩ := bad_singleQU b hb 2 rfl u hu θY hθY
  obtain ⟨θg, hθg, νg, HG⟩ := eq9_countGoodG b hb 3 le_rfl θY hθY ρe hρe
  refine ⟨min θb θg, lt_min hθb hθg, fun P hPd => ?_⟩
  obtain ⟨Cb, hCb, HB⟩ := HB' P hPd
  have hP0 : P.leadingCoeff ≠ 0 := by
    intro h; rw [Polynomial.leadingCoeff_eq_zero] at h
    have : P.natDegree = 0 := by rw [h, Polynomial.natDegree_zero]
    omega
  refine ⟨Cb + 16, by positivity, νg, fun ν hν K hK Y hY q ρ ι1 ι2 k k' w hk hbw hkw => ?_⟩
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
  set Bad : ℕ → Prop := fun y => ∃ q' : ℕ, 1 ≤ q' ∧ (q' : ℝ) ≤ X ^ ρe ∧
    (b : ℤ) ^ w ∣ (q' : ℤ) * ((k + k') * (derivative (Pk P y)).coeff (P.natDegree - 1)) with hBad
  set cnt : ℕ → ℝ := fun k1 =>
    (((Finset.range N).filter (fun x : ℕ => ¬ (Y ^ (-(1 / 4 : ℝ)) ≤
      H4.dist1 ((((PMC9.fPair P ρ k k' k1 k1 ι1 ι2).eval (x : ℤ) : ℤ) : ℝ) / (b : ℝ) ^ w)))).card
        : ℝ) with hcnt
  have hper : ∀ k1 ∈ I, cnt k1 ≤ (if Bad k1 then (N : ℝ) else 0) + 16 * X ^ (-θg) * N := by
    intro k1 hk1m
    have hk1 : 1 ≤ k1 := le_trans hK1 (Finset.mem_Ico.1 hk1m).1
    have hX0 : 0 ≤ 16 * X ^ (-θg) * N := by positivity
    by_cases hbad : Bad k1
    · rw [if_pos hbad]
      have : cnt k1 ≤ N := by
        simp only [hcnt]
        have := Finset.card_filter_le (Finset.range N) (fun x : ℕ => ¬ (Y ^ (-(1 / 4 : ℝ)) ≤
          H4.dist1 ((((PMC9.fPair P ρ k k' k1 k1 ι1 ι2).eval (x : ℤ) : ℤ) : ℝ) / (b : ℝ) ^ w)))
        rw [Finset.card_range] at this
        exact_mod_cast this
      linarith
    · rw [if_neg hbad, zero_add]
      have hA : claimPQ_eq9_topA P k k' k1 k1 ≠ 0 := by
        rw [topAQ_same]
        exact mul_ne_zero hk (dcoeffQ_ne P hPd hP0 k1 hk1)
      obtain ⟨hdeg, hlead⟩ := fPairQ_lead P hPd hP0 ρ k k' k1 k1 hk1 hk1 ι1 ι2 hA
      have h := HG ν hν Y hY (PMC9.fPair P ρ k k' k1 k1 ι1 ι2) w (by simp [hdeg])
        (by simp [hdeg]) hbw (by
          intro q' hq1 hqX hdv
          apply hbad
          refine ⟨q', hq1, hqX, ?_⟩
          rw [hlead, topAQ_same] at hdv
          exact hdv)
      rw [div_le_iff₀ hNpos] at h
      exact h
  have hsum : ∑ k1 ∈ I, cnt k1 ≤ ((I.filter Bad).card : ℝ) * N + (K : ℝ) * (16 * X ^ (-θg) * N) := by
    refine (Finset.sum_le_sum hper).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const,
      nsmul_eq_mul, nsmul_eq_mul, hIc]
  have hbadc : ((I.filter Bad).card : ℝ) ≤ Cb * X ^ (-θb) * (K : ℝ) := by
    have hkw' : |((k + k' : ℤ) : ℝ)| * Y ^ (0.008 : ℝ) ≤ (b : ℝ) ^ w := by
      have hY0 : 0 ≤ Y ^ (0.008 : ℝ) := by
        have : 0 < Y := lt_of_lt_of_le (by positivity) hY
        positivity
      refine le_trans ?_ hkw
      push_cast
      exact mul_le_mul_of_nonneg_right (abs_add_le _ _) hY0
    exact HB ν K hK Y hY (k + k') w hk hkw'
  have hpow : ∀ e, min θb θg ≤ e → X ^ (-e) ≤ X ^ (-min θb θg) :=
    fun e he => Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have a1 := mul_le_mul_of_nonneg_left (hpow θb (min_le_left _ _)) hCb
  have a2 := hpow θg (min_le_right _ _)
  have e1 : ∑ k1 ∈ I, ∑ _k2 ∈ I, cnt k1 = (K : ℝ) * ∑ k1 ∈ I, cnt k1 := by
    simp only [Finset.sum_const, nsmul_eq_mul, hIc, Finset.mul_sum]
  show (∑ k1 ∈ I, ∑ _k2 ∈ I, cnt k1) / ((N : ℝ) * (K : ℝ) ^ 2) ≤ (Cb + 16) * X ^ (-min θb θg)
  rw [e1, div_le_iff₀ (by positivity)]
  have hXg : 0 ≤ X ^ (-θg) := by positivity
  calc (K : ℝ) * ∑ k1 ∈ I, cnt k1
      ≤ (K : ℝ) * (((I.filter Bad).card : ℝ) * N + (K : ℝ) * (16 * X ^ (-θg) * N)) :=
        mul_le_mul_of_nonneg_left hsum hKpos.le
    _ ≤ (K : ℝ) * ((Cb * X ^ (-θb) * (K : ℝ)) * N + (K : ℝ) * (16 * X ^ (-θg) * N)) := by
        gcongr
    _ = (Cb * X ^ (-θb) + 16 * X ^ (-θg)) * ((N : ℝ) * (K : ℝ) ^ 2) := by ring
    _ ≤ (Cb * X ^ (-min θb θg) + 16 * X ^ (-min θb θg)) * ((N : ℝ) * (K : ℝ) ^ 2) := by
        gcongr
    _ = _ := by ring

set_option maxHeartbeats 4000000 in
/-- **PROVED: counting, two dilates, `d = 2`, any two offsets** (`k ≠ 0 ∨ k' ≠ 0`). -/
theorem countDQ (b : ℕ) (hb : 2 ≤ b) (u : ℝ) (hu : 0 < u) (θY : ℝ) (hθY : 0 < θY) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ P : ℤ[X], P.natDegree = 2 → ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
      ∀ K, Kok b u ν K → ∀ Y : ℝ, ((b : ℝ) ^ ν) ^ θY ≤ Y →
      ∀ {q : ℕ} (ρ : (Fin q → Bool) → ℤ) (ι1 ι2 : Fin q → Bool) (k k' : ℤ) (w : ℕ),
        (k ≠ 0 ∨ k' ≠ 0) → (b : ℝ) ^ w ≤ ((b : ℝ) ^ ν) ^ (0.9 : ℝ) →
        (|(k : ℝ)| + |(k' : ℝ)|) * Y ^ (0.008 : ℝ) ≤ (b : ℝ) ^ w →
        (∑ k1 ∈ Finset.Ico K (2 * K), ∑ k2 ∈ Finset.Ico K (2 * K),
          (((Finset.range (4 * b * b ^ ν)).filter (fun x : ℕ => ¬ (Y ^ (-(1 / 4 : ℝ)) ≤
            H4.dist1 ((((PMC9.fPair P ρ k k' k1 k2 ι1 ι2).eval (x : ℤ) : ℤ) : ℝ) /
              (b : ℝ) ^ w)))).card : ℝ)) / (((4 * b * b ^ ν : ℕ) : ℝ) * (K : ℝ) ^ 2)
          ≤ C * ((b : ℝ) ^ ν) ^ (-θ) := by
  obtain ⟨ρe, hρe, θb, hθb, HB'⟩ := badpairsQU b hb 2 rfl u hu θY hθY
  obtain ⟨θg, hθg, νg, HG⟩ := eq9_countGoodG b hb 3 le_rfl θY hθY ρe hρe
  refine ⟨min θb θg, lt_min hθb hθg, fun P hPd => ?_⟩
  obtain ⟨Cb, hCb, νb, HB⟩ := HB' P hPd
  have hP0 : P.leadingCoeff ≠ 0 := by
    intro h; rw [Polynomial.leadingCoeff_eq_zero] at h
    have : P.natDegree = 0 := by rw [h, Polynomial.natDegree_zero]
    omega
  refine ⟨Cb + 16, by positivity, max νb νg,
    fun ν hν K hK Y hY q ρ ι1 ι2 k k' w hk hbw hkw => ?_⟩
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
  set B : ℕ × ℕ → Prop := fun p => ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ X ^ ρe ∧
    (b : ℤ) ^ w ∣ (q : ℤ) * claimPQ_eq9_topA P k k' p.1 p.2 with hB
  set cnt : ℕ → ℕ → ℝ := fun k1 k2 =>
    (((Finset.range N).filter (fun x : ℕ => ¬ (Y ^ (-(1 / 4 : ℝ)) ≤
      H4.dist1 ((((PMC9.fPair P ρ k k' k1 k2 ι1 ι2).eval (x : ℤ) : ℤ) : ℝ) / (b : ℝ) ^ w)))).card
        : ℝ) with hcnt
  have hpair : ∀ k1 ∈ I, ∀ k2 ∈ I,
      cnt k1 k2 ≤ (if B (k1, k2) then (N : ℝ) else 0) + 16 * X ^ (-θg) * N := by
    intro k1 hk1m k2 hk2m
    have hk1 : 1 ≤ k1 := le_trans hK1 (Finset.mem_Ico.1 hk1m).1
    have hk2 : 1 ≤ k2 := le_trans hK1 (Finset.mem_Ico.1 hk2m).1
    have hX0 : 0 ≤ 16 * X ^ (-θg) * N := by positivity
    by_cases hbad : B (k1, k2)
    · rw [if_pos hbad]
      have : cnt k1 k2 ≤ N := by
        simp only [hcnt]
        have := Finset.card_filter_le (Finset.range N) (fun x : ℕ => ¬ (Y ^ (-(1 / 4 : ℝ)) ≤
          H4.dist1 ((((PMC9.fPair P ρ k k' k1 k2 ι1 ι2).eval (x : ℤ) : ℤ) : ℝ) / (b : ℝ) ^ w)))
        rw [Finset.card_range] at this
        exact_mod_cast this
      linarith
    · rw [if_neg hbad, zero_add]
      have hA : claimPQ_eq9_topA P k k' k1 k2 ≠ 0 := by
        intro h0
        apply hbad
        refine ⟨1, le_rfl, ?_, by rw [h0]; simp⟩
        push_cast
        exact Real.one_le_rpow hX1 hρe.le
      obtain ⟨hdeg, hlead⟩ := fPairQ_lead P hPd hP0 ρ k k' k1 k2 hk1 hk2 ι1 ι2 hA
      have h := HG ν hνg Y hY (PMC9.fPair P ρ k k' k1 k2 ι1 ι2) w (by simp [hdeg])
        (by simp [hdeg]) hbw (by
          intro q' hq1 hqX hdv
          apply hbad
          exact ⟨q', hq1, hqX, by rw [hlead] at hdv; exact hdv⟩)
      rw [div_le_iff₀ hNpos] at h
      exact h
  have hsum : ∑ k1 ∈ I, ∑ k2 ∈ I, cnt k1 k2 ≤
      ((I ×ˢ I).filter B).card * (N : ℝ) + (K : ℝ) ^ 2 * (16 * X ^ (-θg) * N) := by
    calc ∑ k1 ∈ I, ∑ k2 ∈ I, cnt k1 k2
        ≤ ∑ k1 ∈ I, ∑ k2 ∈ I, ((if B (k1, k2) then (N : ℝ) else 0) + 16 * X ^ (-θg) * N) :=
          Finset.sum_le_sum fun k1 hk1 => Finset.sum_le_sum fun k2 hk2 => hpair k1 hk1 k2 hk2
      _ = ∑ p ∈ I ×ˢ I, ((if B p then (N : ℝ) else 0) + 16 * X ^ (-θg) * N) :=
          (Finset.sum_product (s := I) (t := I)
            (f := fun p => (if B p then (N : ℝ) else 0) + 16 * X ^ (-θg) * N)).symm
      _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
            Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, Finset.card_product,
            hIc]
          push_cast; ring
  have hbadc' : (((I ×ˢ I).filter B).card : ℝ) ≤ Cb * X ^ (-θb) * (K : ℝ) ^ 2 :=
    HB ν hνb K hK Y hY k k' w hk hkw hbw
  have hpow : ∀ e, min θb θg ≤ e → X ^ (-e) ≤ X ^ (-min θb θg) :=
    fun e he => Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have a1 := mul_le_mul_of_nonneg_left (hpow θb (min_le_left _ _)) hCb
  have a2 := hpow θg (min_le_right _ _)
  show (∑ k1 ∈ I, ∑ k2 ∈ I, cnt k1 k2) / ((N : ℝ) * (K : ℝ) ^ 2) ≤ (Cb + 16) * X ^ (-min θb θg)
  rw [div_le_iff₀ (by positivity)]
  have hXg : 0 ≤ X ^ (-θg) := by positivity
  calc _ ≤ _ := hsum
    _ ≤ Cb * X ^ (-θb) * (K : ℝ) ^ 2 * N + (K : ℝ) ^ 2 * (16 * X ^ (-θg) * N) := by
        gcongr
    _ = (Cb * X ^ (-θb) + 16 * X ^ (-θg)) * ((N : ℝ) * (K : ℝ) ^ 2) := by ring
    _ ≤ (Cb * X ^ (-min θb θg) + 16 * X ^ (-min θb θg)) * ((N : ℝ) * (K : ℝ) ^ 2) := by
        gcongr
    _ = _ := by ring

end PMCQ9

end

end H4P.HL.UR.DC.IntMCPQ

#print axioms H4P.HL.UR.DC.IntMCPQ.PMCQ9.countSQ
#print axioms H4P.HL.UR.DC.IntMCPQ.PMCQ9.countDQ
