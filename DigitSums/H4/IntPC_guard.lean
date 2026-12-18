import Mathlib
import DigitSums.H4.IntPairSkeleton

/-!
# Q8010b node `claimP_guard` (PR l.44, INT l.111; pair, `d ≥ 3`)

PR l.44 (pair case: averaged guard). INT's proof (`IntC_claim_guard.lean`) is followed: average
the marked indicator over the coordinate box, move each copy back to `x` by stability
(`claimP_stability`, shifts depending on `M` only), and count with the `(x, k₁, k₂)`-marginal
(`claimP_mass`). The count is now over the box `(k, x) ∈ [K, 2K) × [0, 4bX)` (PR: "Use (3) and
Erdős–Turán on the corresponding box before restricting the interval"):
* for `k` with no small multiple `q ≤ C T^κ H` of `a_d k^d / b^l` near an integer, the
  one-variable arc bound `H4.poly_arc_count` (Weyl inverse + Erdős–Turán) in `x` applies;
* the remaining `k` are counted, for each such `q`, with `β = q a_d / b^l`: if `β K^d ≥ X^ρ`
  by `H4.poly_arc_count` in `k` (leading coefficient `β`, `K ≥ X^u`); otherwise directly
  (`β k^d` runs through `O(X^ρ)` integers, each hit by `O(δ/(βK^{d-1}) + 1)` values of `k`), using
  the averaged lower bound `a_d K^d / b^l ≥ X^{ε-d} b^{-C}` of PR l.44 (`l ≤ top - min_h w_h`).
INT lemmas called by name: `H4.Int.claim_guard_shift`, `H4.Int.claim_guard_tend`.
-/

open Finset Polynomial
open scoped Classical
set_option linter.unusedVariables false

namespace H4.IntP

open H4.Int

noncomputable section

theorem claimP_guard_dist1_ge (y : ℝ) (h0 : 0 ≤ y) (h1 : y ≤ 1 / 2) : y ≤ dist1 y := by
  unfold dist1
  rcases le_or_gt (round y) 0 with hz | hz
  · have : ((round y : ℤ) : ℝ) ≤ 0 := by exact_mod_cast hz
    rw [abs_of_nonneg (by linarith)]; linarith
  · have : (1 : ℝ) ≤ ((round y : ℤ) : ℝ) := by exact_mod_cast hz
    rw [abs_of_nonpos (by linarith)]; linarith

theorem claimP_guard_powdiff (d : ℕ) (hd : 1 ≤ d) (K x y : ℝ) (hK : 0 ≤ K) (hKy : K ≤ y)
    (hyx : y ≤ x) : (x - y) * K ^ (d - 1) ≤ x ^ d - y ^ d := by
  have hy0 : 0 ≤ y := hK.trans hKy
  have hx0 : 0 ≤ x := hy0.trans hyx
  have hg := Commute.geom_sum₂_mul (Commute.all x y) d
  rw [← hg]
  have hterm : K ^ (d - 1) ≤ ∑ i ∈ range d, x ^ i * y ^ (d - 1 - i) := by
    have h0 : (0 : ℕ) ∈ range d := Finset.mem_range.2 (by omega)
    have := Finset.single_le_sum (f := fun i => x ^ i * y ^ (d - 1 - i))
      (fun i _ => by positivity) h0
    simp only [pow_zero, one_mul, Nat.sub_zero] at this
    exact (pow_le_pow_left₀ hK hKy _).trans this
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right hterm (by linarith)

/-- one fibre of `k ↦ round (β k^d)`: the hits of one integer form a short interval. -/
theorem claimP_guard_fibre (d : ℕ) (hd : 1 ≤ d) (K : ℕ) (hK : 1 ≤ K) (β δ : ℝ) (hβ : 0 < β)
    (hδ : 0 ≤ δ) (z : ℤ) (s : Finset ℕ)
    (hs : ∀ j ∈ s, |β * ((K : ℝ) + j) ^ d - z| ≤ δ) :
    (s.card : ℝ) ≤ 2 * δ / (β * (K : ℝ) ^ (d - 1)) + 1 := by
  rcases s.eq_empty_or_nonempty with he | hne
  · rw [he]; simp; positivity
  set j0 := s.min' hne with hj0
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hKd : 0 < β * (K : ℝ) ^ (d - 1) := by positivity
  set L : ℝ := 2 * δ / (β * (K : ℝ) ^ (d - 1)) with hL
  have hL0 : 0 ≤ L := by positivity
  have hsub : s ⊆ Finset.Icc j0 (j0 + ⌊L⌋₊) := by
    intro j hj
    have hj0le : j0 ≤ j := s.min'_le j hj
    rw [Finset.mem_Icc]
    refine ⟨hj0le, ?_⟩
    have h1 := hs j hj
    have h2 := hs j0 (s.min'_mem hne)
    have hjr : (j0 : ℝ) ≤ j := by exact_mod_cast hj0le
    have hpd := claimP_guard_powdiff d hd K ((K : ℝ) + j) ((K : ℝ) + j0) (by positivity)
      (by have : (0:ℝ) ≤ j0 := by positivity
          linarith) (by linarith)
    have hdiff : β * (((K : ℝ) + j) ^ d - ((K : ℝ) + j0) ^ d) ≤ 2 * δ := by
      have a1 := (abs_le.1 h1).2
      have a2 := (abs_le.1 h2).1
      nlinarith
    have hmain : ((j : ℝ) - j0) * (β * (K : ℝ) ^ (d - 1)) ≤ 2 * δ := by
      have := mul_le_mul_of_nonneg_left hpd hβ.le
      nlinarith
    have hle : (j : ℝ) - j0 ≤ L := by
      rw [hL, le_div_iff₀ hKd]; exact hmain
    have hnat : j - j0 ≤ ⌊L⌋₊ := by
      apply Nat.le_floor
      push_cast [hj0le]
      exact hle
    omega
  have hc := Finset.card_le_card hsub
  rw [Nat.card_Icc] at hc
  have : ((j0 + ⌊L⌋₊ + 1 - j0 : ℕ) : ℝ) = (⌊L⌋₊ : ℝ) + 1 := by
    rw [show j0 + ⌊L⌋₊ + 1 - j0 = ⌊L⌋₊ + 1 by omega]; push_cast; ring
  have hcr : (s.card : ℝ) ≤ ((j0 + ⌊L⌋₊ + 1 - j0 : ℕ) : ℝ) := by exact_mod_cast hc
  rw [this] at hcr
  have := Nat.floor_le hL0
  linarith

/-- direct count of `k ∈ [K, 2K)` with `‖β k^d‖ ≤ δ`. -/
theorem claimP_guard_elem (d : ℕ) (hd : 1 ≤ d) (K : ℕ) (hK : 1 ≤ K) (β δ : ℝ) (hβ : 0 < β)
    (hδ : 0 ≤ δ) :
    (((range K).filter (fun j : ℕ => dist1 (β * ((K : ℝ) + j) ^ d) ≤ δ)).card : ℝ) ≤
      (β * (2 * (K : ℝ)) ^ d + δ + 1) * (2 * δ / (β * (K : ℝ) ^ (d - 1)) + 1) := by
  set s := (range K).filter (fun j : ℕ => dist1 (β * ((K : ℝ) + j) ^ d) ≤ δ) with hsdef
  set f : ℕ → ℤ := fun j => round (β * ((K : ℝ) + j) ^ d) with hf
  set U : ℕ := ⌊β * (2 * (K : ℝ)) ^ d + δ⌋₊ with hU
  set t : Finset ℤ := Finset.Icc 0 (U : ℤ) with ht
  have hmaps : ∀ j ∈ s, f j ∈ t := by
    intro j hj
    rw [hsdef, Finset.mem_filter, Finset.mem_range] at hj
    obtain ⟨hjK, hdj⟩ := hj
    have hv0 : 0 ≤ β * ((K : ℝ) + j) ^ d := by positivity
    have hv1 : β * ((K : ℝ) + j) ^ d ≤ β * (2 * (K : ℝ)) ^ d := by
      apply mul_le_mul_of_nonneg_left _ hβ.le
      apply pow_le_pow_left₀ (by positivity)
      have : (j : ℝ) ≤ K := by exact_mod_cast hjK.le
      linarith
    have hd1 : |β * ((K : ℝ) + j) ^ d - f j| ≤ δ := hdj
    have hfr := abs_le.1 hd1
    rw [ht, Finset.mem_Icc]
    constructor
    · have : (-1 : ℝ) < f j := by
        have := round_le (β * ((K : ℝ) + j) ^ d) 0
        simp only [Int.cast_zero, sub_zero] at this
        rw [abs_of_nonneg hv0] at this
        have h2 := abs_sub_round (β * ((K : ℝ) + j) ^ d)
        have h3 := (abs_le.1 h2).2
        simp only [hf]
        linarith
      have : (-1 : ℤ) < f j := by exact_mod_cast this
      omega
    · have h1 : ((f j : ℤ) : ℝ) ≤ β * (2 * (K : ℝ)) ^ d + δ := by linarith
      have h2 : f j ≤ ⌊β * (2 * (K : ℝ)) ^ d + δ⌋ := Int.le_floor.2 h1
      have h3 : (⌊β * (2 * (K : ℝ)) ^ d + δ⌋ : ℤ) = ((⌊β * (2 * (K : ℝ)) ^ d + δ⌋₊ : ℕ) : ℤ) := by
        rw [Int.natCast_floor_eq_floor (by positivity)]
      rw [h3] at h2
      exact h2
  have hcard := Finset.card_eq_sum_card_fiberwise hmaps
  have hfib : ∀ z ∈ t, (((s.filter (fun j => f j = z)).card : ℕ) : ℝ) ≤
      2 * δ / (β * (K : ℝ) ^ (d - 1)) + 1 := by
    intro z _
    refine claimP_guard_fibre d hd K hK β δ hβ hδ z _ ?_
    intro j hj
    rw [Finset.mem_filter] at hj
    obtain ⟨hjs, hjz⟩ := hj
    rw [hsdef, Finset.mem_filter] at hjs
    have : dist1 (β * ((K : ℝ) + j) ^ d) = |β * ((K : ℝ) + j) ^ d - f j| := rfl
    rw [← hjz, ← this]
    exact hjs.2
  have hcardR : (s.card : ℝ) = ∑ z ∈ t, (((s.filter (fun j => f j = z)).card : ℕ) : ℝ) := by
    rw [hcard]; push_cast; rfl
  rw [hcardR]
  have htc : (t.card : ℝ) ≤ β * (2 * (K : ℝ)) ^ d + δ + 1 := by
    rw [ht, Int.card_Icc]
    have : ((U : ℤ) + 1 - 0).toNat = U + 1 := by omega
    rw [this]; push_cast
    have := Nat.floor_le (show 0 ≤ β * (2 * (K : ℝ)) ^ d + δ by positivity)
    linarith
  calc ∑ z ∈ t, (((s.filter (fun j => f j = z)).card : ℕ) : ℝ)
      ≤ ∑ z ∈ t, (2 * δ / (β * (K : ℝ) ^ (d - 1)) + 1) := Finset.sum_le_sum hfib
    _ = (t.card : ℝ) * (2 * δ / (β * (K : ℝ) ^ (d - 1)) + 1) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right htc (by positivity)

/-- Weyl count of `k ∈ [K, 2K)` with `‖β k^d‖ ≤ δ` (`H4.poly_arc_count` in `j = k - K`). -/
theorem claimP_guard_weyl (d : ℕ) (hd : 1 ≤ d) (Cp Kp : ℝ) (hCp : 0 < Cp)
    (hPAC : ∀ (N H : ℕ) (T η α : ℝ) (c : ℕ → ℝ),
      2 ≤ T → Cp * T ^ Kp ≤ N → 1 ≤ H → 0 ≤ η →
      (∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Cp * T ^ Kp * H → Cp * T ^ Kp * H ^ d / (N : ℝ) ^ d < dist1 (q * c d)) →
      ((((Finset.range N).filter (fun t : ℕ =>
          dist1 (∑ i ∈ Finset.range (d + 1), c i * (t : ℝ) ^ i - α) ≤ η)).card : ℝ))
        ≤ 2 * η * N + 8 * N / (H + 1) + 2 * N * (1 + Real.log H) / T)
    (K H' : ℕ) (T' β δ : ℝ) (hT' : 2 ≤ T') (hKT : Cp * T' ^ Kp ≤ K) (hH' : 1 ≤ H') (hδ : 0 ≤ δ)
    (hβ : 0 < β) (hlow : Cp * T' ^ Kp * (H' : ℝ) ^ d < β * (K : ℝ) ^ d)
    (hhalf : Cp * T' ^ Kp * H' * β ≤ 1 / 2) :
    (((range K).filter (fun j : ℕ => dist1 (β * ((K : ℝ) + j) ^ d) ≤ δ)).card : ℝ) ≤
      2 * δ * K + 8 * K / (H' + 1) + 2 * K * (1 + Real.log H') / T' := by
  have hT0 : 0 < T' := by linarith
  have hK0 : (0 : ℝ) < K := lt_of_lt_of_le (by positivity) hKT
  set c : ℕ → ℝ := fun i => β * (K : ℝ) ^ (d - i) * (d.choose i : ℝ) with hc
  have h := hPAC K H' T' δ 0 c hT' hKT hH' hδ (by
    intro q hq1 hqle
    have hcd : c d = β := by simp [hc]
    rw [hcd]
    have hq0 : (1 : ℝ) ≤ q := by exact_mod_cast hq1
    have hqb : (q : ℝ) * β ≤ 1 / 2 := by
      have := mul_le_mul_of_nonneg_right hqle hβ.le
      linarith
    refine lt_of_lt_of_le ?_ (claimP_guard_dist1_ge _ (by positivity) hqb)
    rw [div_lt_iff₀ (by positivity)]
    have hbk : 0 < β * (K : ℝ) ^ d := by positivity
    calc Cp * T' ^ Kp * (H' : ℝ) ^ d < β * (K : ℝ) ^ d := hlow
      _ ≤ (q : ℝ) * β * (K : ℝ) ^ d := by nlinarith)
  refine le_trans (le_of_eq ?_) h
  congr 2
  refine Finset.filter_congr fun j _ => ?_
  have : β * ((K : ℝ) + j) ^ d = ∑ i ∈ Finset.range (d + 1), c i * (j : ℝ) ^ i - 0 := by
    rw [sub_zero, add_comm, add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hc]; ring
  rw [this]

theorem claimP_guard_mulpow (X C e1 e2 : ℝ) (hX : 0 < X) (h : C ≤ X ^ (e2 - e1)) :
    C * X ^ e1 ≤ X ^ e2 := by
  calc C * X ^ e1 ≤ X ^ (e2 - e1) * X ^ e1 := mul_le_mul_of_nonneg_right h (by positivity)
    _ = X ^ e2 := by rw [← Real.rpow_add hX]; ring_nf

theorem claimP_guard_Pk_eval (P : ℤ[X]) (k : ℕ) (n : ℤ) :
    (Pk P k).eval n = P.eval ((k : ℤ) * n) := by
  unfold Pk; simp [eval_comp]

set_option maxHeartbeats 4000000 in
/-- the averaged guard count on the box `[K, 2K) × [0, 4bX)` (PR l.44). -/
theorem claimP_guard_boxcount (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : 1 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) (CP : ℕ) (ε : ℝ) (hε : 0 < ε) (u : ℝ) (hu : 0 < u) :
    ∃ τ : ℝ, 0 < τ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K : ℕ,
      ((b : ℝ) ^ ν) ^ u ≤ K → ∀ l : ℕ, (ν : ℝ) ≤ l →
      (b : ℝ) ^ l * ((b : ℝ) ^ ν) ^ ε ≤ (b : ℝ) ^ CP * ((b : ℝ) ^ ν) ^ P.natDegree * (K : ℝ) ^ P.natDegree →
      ∀ θ : ℝ, 0 ≤ θ →
      ∑ k ∈ Ico K (2 * K), (((range (4 * b * b ^ ν)).filter (fun n : ℕ =>
          dist1 ((((Pk P k).eval (n : ℤ) : ℤ) : ℝ) / (b : ℝ) ^ l) ≤ θ)).card : ℝ)
        ≤ K * (4 * b * (b : ℝ) ^ ν) * (2 * θ + C * ((b : ℝ) ^ ν) ^ (-τ)) := by
  set d := P.natDegree with hdd
  obtain ⟨Cp, Kp, hCp, hKp, hPAC⟩ := H4.poly_arc_count d hd
  have hdr : (1 : ℝ) ≤ d := by exact_mod_cast hd
  set a : ℝ := (P.leadingCoeff : ℝ) with ha
  have ha0 : 0 < a := by rw [ha]; exact_mod_cast hlead
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have hb0 : (0 : ℝ) < b := by linarith
  set ρ : ℝ := min (min ε u) 1 / 4 with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρε : ρ ≤ ε / 4 := by
    rw [hρ]; have := min_le_left (min ε u) 1; have := min_le_left ε u; linarith
  have hρu : ρ ≤ u / 4 := by
    rw [hρ]; have := min_le_left (min ε u) 1; have := min_le_right ε u; linarith
  have hρ1 : ρ ≤ 1 / 4 := by rw [hρ]; have := min_le_right (min ε u) 1; linarith
  set κ : ℝ := 4 * (2 * Kp + d + 1) with hκ
  have hκ0 : 0 < κ := by positivity
  set τ' : ℝ := ρ / κ with hτ'
  set τ : ℝ := τ' / κ with hτ
  have hτ'0 : 0 < τ' := by positivity
  have hτ0 : 0 < τ := by positivity
  -- exponent facts
  have hK1 : ∀ s : ℝ, 0 < s → (2 * Kp + d) * (s / κ) ≤ s / 4 := by
    intro s hs
    rw [hκ, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hK2 : ∀ s : ℝ, 0 < s → (2 * Kp + 1) * (s / κ) ≤ s / 4 := by
    intro s hs
    rw [hκ, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hK3 : ∀ s : ℝ, 0 < s → s / κ ≤ s / 4 := by
    intro s hs
    rw [hκ, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have e1 := hK1 ρ hρ0      -- (2Kp+d) τ' ≤ ρ/4
  have e2 := hK2 τ' hτ'0    -- (2Kp+1) τ ≤ τ'/4
  have e3 := hK1 τ' hτ'0    -- (2Kp+d) τ ≤ τ'/4
  have e4 := hK3 ρ hρ0      -- τ' ≤ ρ/4
  have e5 := hK3 τ' hτ'0    -- τ ≤ τ'/4
  rw [← hτ'] at e1 e4
  rw [← hτ] at e2 e3 e5
  have hKpτ' : 2 * Kp * τ' ≤ ρ / 4 := by nlinarith
  have hKpτ : 2 * Kp * τ ≤ τ' / 4 := by nlinarith
  have hd1τ' : (2 * Kp + 1) * τ' ≤ (2 * Kp + d) * τ' := by nlinarith
  have hd1τ : (2 * Kp + 1) * τ ≤ (2 * Kp + d) * τ := by nlinarith
  -- constants
  set C1 : ℝ := 14 + (2 ^ d + 2) * (2 * Cp * (b : ℝ) ^ CP / a + 1) with hC1
  have hC10 : 0 ≤ C1 := by positivity
  -- eventual facts
  obtain ⟨ν1, H1⟩ := claim_guard_tend b hb (2 * τ) (by positivity) 2
  obtain ⟨ν2, H2⟩ := claim_guard_tend b hb (1 - 2 * Kp * τ) (by linarith) Cp
  obtain ⟨ν3, H3⟩ := claim_guard_tend b hb (2 * τ') (by positivity) 2
  obtain ⟨ν4, HH4⟩ := claim_guard_tend b hb (u - 2 * Kp * τ') (by linarith) Cp
  obtain ⟨ν5, H5⟩ := claim_guard_tend b hb (ρ - (2 * Kp + d) * τ') (by linarith) (Cp + 1)
  obtain ⟨ν6, H6⟩ := claim_guard_tend b hb (1 - ((2 * Kp + 1) * τ' + (2 * Kp + 1) * τ))
    (by linarith) (2 * Cp * Cp * a)
  obtain ⟨ν7, H7⟩ := claim_guard_tend b hb (d - τ' - (2 * Kp + d) * τ) (by linarith) Cp
  refine ⟨τ, hτ0, 12 + Cp * C1, by positivity,
    max (max (max ν1 ν2) (max ν3 ν4)) (max (max ν5 ν6) ν7),
    fun ν hν K hK l hl hlK θ hθ => ?_⟩
  have hν1 := H1 ν (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) hν)
  have hν2 := H2 ν (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) hν)
  have hν3 := H3 ν (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)) hν)
  have hν4 := HH4 ν (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)) hν)
  have hν5 := H5 ν (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)) hν)
  have hν6 := H6 ν (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)) hν)
  have hν7 := H7 ν (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hν))
  set X : ℝ := (b : ℝ) ^ ν with hX
  have hX1 : 1 ≤ X := one_le_pow₀ hb1.le
  have hX0 : 0 < X := by linarith
  have hXp : ∀ s c : ℝ, (X ^ s) ^ c = X ^ (s * c) := fun s c => (Real.rpow_mul hX0.le s c).symm
  have hXn : ∀ s : ℝ, ∀ n : ℕ, (X ^ s) ^ n = X ^ (s * n) := by
    intro s n; rw [← Real.rpow_natCast, hXp]
  have hKr : X ^ u ≤ (K : ℝ) := hK
  have hKpos : (0 : ℝ) < K := lt_of_lt_of_le (by positivity) hKr
  have hK1n : 1 ≤ K := by
    have : (0 : ℕ) < K := by exact_mod_cast hKpos
    omega
  set N : ℕ := 4 * b * b ^ ν with hN
  have hNr : (N : ℝ) = 4 * b * X := by simp [hN, hX]
  have hXN : X ≤ (N : ℝ) := by rw [hNr]; nlinarith
  have hblX : X ≤ (b : ℝ) ^ l := by
    rw [hX]; exact pow_le_pow_right₀ hb1.le (by exact_mod_cast hl)
  have hbl0 : 0 < (b : ℝ) ^ l := by positivity
  -- x-Weyl parameters
  set T : ℝ := X ^ (2 * τ) with hT
  set H : ℕ := ⌊X ^ τ⌋₊ with hH
  have hXτ1 : 1 ≤ X ^ τ := Real.one_le_rpow hX1 hτ0.le
  have hH1 : 1 ≤ H := (Nat.one_le_floor_iff _).2 hXτ1
  have hHle : (H : ℝ) ≤ X ^ τ := Nat.floor_le (by positivity)
  have hHlt : X ^ τ < (H : ℝ) + 1 := Nat.lt_floor_add_one _
  have hTK : T ^ Kp = X ^ (2 * τ * Kp) := by rw [hT, hXp]
  have hCT : Cp * T ^ Kp ≤ N := by
    rw [hTK]
    have := claimP_guard_mulpow X Cp (2 * τ * Kp) 1 hX0 (by
      have : (1 : ℝ) - 2 * τ * Kp = 1 - 2 * Kp * τ := by ring
      rw [this]; exact hν2)
    rw [Real.rpow_one] at this
    linarith
  set Q : ℝ := Cp * T ^ Kp * H with hQ
  have hQle : Q ≤ Cp * X ^ ((2 * Kp + 1) * τ) := by
    rw [hQ, hTK, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hCp.le
    calc X ^ (2 * τ * Kp) * (H : ℝ) ≤ X ^ (2 * τ * Kp) * X ^ τ :=
          mul_le_mul_of_nonneg_left hHle (by positivity)
      _ = _ := by rw [← Real.rpow_add hX0]; ring_nf
  have hQ0 : 0 ≤ Q := by positivity
  set δ : ℝ := Cp * T ^ Kp * (H : ℝ) ^ d / (N : ℝ) ^ d with hδ
  have hδ0 : 0 ≤ δ := by positivity
  have hδle : δ ≤ Cp * X ^ ((2 * Kp + d) * τ) / X ^ d := by
    rw [hδ]
    apply div_le_div₀ (by positivity) _ (by positivity) (pow_le_pow_left₀ hX0.le hXN d)
    rw [hTK, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hCp.le
    calc X ^ (2 * τ * Kp) * (H : ℝ) ^ d ≤ X ^ (2 * τ * Kp) * (X ^ τ) ^ d :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hHle d) (by positivity)
      _ = _ := by rw [hXn, ← Real.rpow_add hX0]; ring_nf
  have hXd : X ^ d = X ^ (d : ℝ) := (Real.rpow_natCast X d).symm
  have hδτ' : δ ≤ X ^ (-τ') := by
    refine hδle.trans ?_
    rw [div_le_iff₀ (by positivity), hXd, ← Real.rpow_add hX0]
    have := claimP_guard_mulpow X Cp ((2 * Kp + d) * τ) (-τ' + d) hX0 (by
      have : -τ' + (d : ℝ) - (2 * Kp + d) * τ = d - τ' - (2 * Kp + d) * τ := by ring
      rw [this]; exact hν7)
    exact this
  have hδ1 : δ ≤ 1 := hδτ'.trans (Real.rpow_le_one_of_one_le_of_nonpos hX1 (by linarith))
  -- the error terms of the arc bound
  have herr : ∀ (H0 : ℕ) (s : ℝ), 0 < s → X ^ s < (H0 : ℝ) + 1 → 1 ≤ H0 → (H0 : ℝ) ≤ X ^ s →
      8 / ((H0 : ℝ) + 1) + 2 * (1 + Real.log H0) / X ^ (2 * s) ≤ 12 * X ^ (-s) := by
    intro H0 s hs hlt h1 hle
    have hH1' : (8 : ℝ) / ((H0 : ℝ) + 1) ≤ 8 * X ^ (-s) := by
      rw [Real.rpow_neg hX0.le, div_le_iff₀ (by positivity)]
      calc (8 : ℝ) = 8 * (X ^ s)⁻¹ * X ^ s := by field_simp
        _ ≤ 8 * (X ^ s)⁻¹ * ((H0 : ℝ) + 1) :=
            mul_le_mul_of_nonneg_left hlt.le (by positivity)
    have hlog : 1 + Real.log H0 ≤ 2 * X ^ s := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < H0 by exact_mod_cast h1)
      linarith
    have hT2 : X ^ (2 * s) = X ^ s * X ^ s := by rw [← Real.rpow_add hX0]; ring_nf
    have hH2 : 2 * (1 + Real.log H0) / X ^ (2 * s) ≤ 4 * X ^ (-s) := by
      rw [div_le_iff₀ (by positivity), hT2, Real.rpow_neg hX0.le]
      have : 4 * (X ^ s)⁻¹ * (X ^ s * X ^ s) = 4 * X ^ s := by field_simp
      rw [this]; linarith
    linarith
  -- bad multipliers for one `q`
  have hbadq : ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Q →
      (((range K).filter (fun j : ℕ =>
        dist1 ((q * a / (b : ℝ) ^ l) * ((K : ℝ) + j) ^ d) ≤ δ)).card : ℝ) ≤ C1 * K * X ^ (-τ') := by
    intro q hq1 hqQ
    have hq1r : (1 : ℝ) ≤ q := by exact_mod_cast hq1
    set β : ℝ := q * a / (b : ℝ) ^ l with hβ
    have hβ0 : 0 < β := by positivity
    by_cases hreg : X ^ ρ ≤ β * (K : ℝ) ^ d
    · -- Weyl in `k`
      set T' : ℝ := X ^ (2 * τ') with hT'
      set H' : ℕ := ⌊X ^ τ'⌋₊ with hH'
      have hXτ'1 : 1 ≤ X ^ τ' := Real.one_le_rpow hX1 hτ'0.le
      have hH'1 : 1 ≤ H' := (Nat.one_le_floor_iff _).2 hXτ'1
      have hH'le : (H' : ℝ) ≤ X ^ τ' := Nat.floor_le (by positivity)
      have hH'lt : X ^ τ' < (H' : ℝ) + 1 := Nat.lt_floor_add_one _
      have hT'K : T' ^ Kp = X ^ (2 * τ' * Kp) := by rw [hT', hXp]
      have hKT : Cp * T' ^ Kp ≤ K := by
        rw [hT'K]
        refine le_trans ?_ hKr
        exact claimP_guard_mulpow X Cp (2 * τ' * Kp) u hX0 (by
          have : u - 2 * τ' * Kp = u - 2 * Kp * τ' := by ring
          rw [this]; exact hν4)
      have hlow : Cp * T' ^ Kp * (H' : ℝ) ^ d < β * (K : ℝ) ^ d := by
        refine lt_of_lt_of_le ?_ hreg
        have h1 : Cp * T' ^ Kp * (H' : ℝ) ^ d ≤ Cp * X ^ ((2 * Kp + d) * τ') := by
          rw [hT'K, mul_assoc]
          apply mul_le_mul_of_nonneg_left _ hCp.le
          calc X ^ (2 * τ' * Kp) * (H' : ℝ) ^ d ≤ X ^ (2 * τ' * Kp) * (X ^ τ') ^ d :=
                mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hH'le d) (by positivity)
            _ = _ := by rw [hXn, ← Real.rpow_add hX0]; ring_nf
        have h2 := claimP_guard_mulpow X (Cp + 1) ((2 * Kp + d) * τ') ρ hX0 hν5
        have h3 : 0 < X ^ ((2 * Kp + d) * τ') := by positivity
        linarith
      have hhalf : Cp * T' ^ Kp * H' * β ≤ 1 / 2 := by
        have h1 : Cp * T' ^ Kp * H' ≤ Cp * X ^ ((2 * Kp + 1) * τ') := by
          rw [hT'K, mul_assoc]
          apply mul_le_mul_of_nonneg_left _ hCp.le
          calc X ^ (2 * τ' * Kp) * (H' : ℝ) ≤ X ^ (2 * τ' * Kp) * X ^ τ' :=
                mul_le_mul_of_nonneg_left hH'le (by positivity)
            _ = _ := by rw [← Real.rpow_add hX0]; ring_nf
        have h2 : β ≤ Cp * X ^ ((2 * Kp + 1) * τ) * a / X := by
          rw [hβ]
          apply div_le_div₀ (by positivity) _ hX0 hblX
          exact mul_le_mul_of_nonneg_right (hqQ.trans hQle) ha0.le
        have h3 := claimP_guard_mulpow X (2 * Cp * Cp * a) ((2 * Kp + 1) * τ' + (2 * Kp + 1) * τ)
          1 hX0 hν6
        rw [Real.rpow_one, Real.rpow_add hX0] at h3
        calc Cp * T' ^ Kp * H' * β ≤ Cp * X ^ ((2 * Kp + 1) * τ') * (Cp * X ^ ((2 * Kp + 1) * τ) * a / X) :=
              mul_le_mul h1 h2 hβ0.le (by positivity)
          _ = (2 * Cp * Cp * a * (X ^ ((2 * Kp + 1) * τ') * X ^ ((2 * Kp + 1) * τ))) / X / 2 := by
              field_simp
          _ ≤ X / X / 2 := by gcongr
          _ = 1 / 2 := by rw [div_self hX0.ne']
      have hw := claimP_guard_weyl d hd Cp Kp hCp hPAC K H' T' β δ hν3 hKT hH'1 hδ0 hβ0 hlow hhalf
      have he := herr H' τ' hτ'0 hH'lt hH'1 hH'le
      have hC1' : 14 ≤ C1 := by
        have : (0:ℝ) ≤ (2 ^ d + 2) * (2 * Cp * (b : ℝ) ^ CP / a + 1) := by positivity
        linarith [hC1]
      have hXτ'0 : 0 < X ^ (-τ') := by positivity
      calc _ ≤ 2 * δ * K + 8 * K / (H' + 1) + 2 * K * (1 + Real.log H') / T' := hw
        _ = K * (2 * δ + (8 / ((H' : ℝ) + 1) + 2 * (1 + Real.log H') / X ^ (2 * τ'))) := by
            rw [hT']; ring
        _ ≤ K * (2 * X ^ (-τ') + 12 * X ^ (-τ')) := by
            apply mul_le_mul_of_nonneg_left _ hKpos.le
            linarith
        _ = 14 * (K * X ^ (-τ')) := by ring
        _ ≤ C1 * (K * X ^ (-τ')) := mul_le_mul_of_nonneg_right hC1' (by positivity)
        _ = C1 * K * X ^ (-τ') := by ring
    · -- direct count
      push_neg at hreg
      have hel := claimP_guard_elem d hd K hK1n β δ hβ0 hδ0
      have hdpos : 0 < d := by omega
      have hKd1 : (K : ℝ) ^ d = (K : ℝ) ^ (d - 1) * K := by
        rw [← pow_succ]; congr 1; omega
      -- first factor
      have hf1 : β * (2 * (K : ℝ)) ^ d + δ + 1 ≤ (2 ^ d + 2) * X ^ ρ := by
        have hXρ1 : 1 ≤ X ^ ρ := Real.one_le_rpow hX1 hρ0.le
        rw [mul_pow]
        have : β * (2 ^ d * (K : ℝ) ^ d) = 2 ^ d * (β * (K : ℝ) ^ d) := by ring
        rw [this]
        have : 2 ^ d * (β * (K : ℝ) ^ d) ≤ 2 ^ d * X ^ ρ :=
          mul_le_mul_of_nonneg_left hreg.le (by positivity)
        nlinarith
      -- lower bound `β K^d ≥ a X^ε / (b^CP X^d)`
      have hβK : a * X ^ ε ≤ β * (K : ℝ) ^ d * ((b : ℝ) ^ CP * X ^ d) := by
        have h1 : a * ((b : ℝ) ^ l * X ^ ε) ≤ a * ((b : ℝ) ^ CP * X ^ d * (K : ℝ) ^ d) :=
          mul_le_mul_of_nonneg_left hlK ha0.le
        have h2 : β * (K : ℝ) ^ d * ((b : ℝ) ^ CP * X ^ d) * (b : ℝ) ^ l
            = q * (a * ((b : ℝ) ^ CP * X ^ d * (K : ℝ) ^ d)) := by
          rw [hβ]; field_simp
        have h3 : a * ((b : ℝ) ^ CP * X ^ d * (K : ℝ) ^ d) ≤
            q * (a * ((b : ℝ) ^ CP * X ^ d * (K : ℝ) ^ d)) := by
          have : 0 ≤ a * ((b : ℝ) ^ CP * X ^ d * (K : ℝ) ^ d) := by positivity
          nlinarith
        have h4 : a * X ^ ε * (b : ℝ) ^ l ≤ β * (K : ℝ) ^ d * ((b : ℝ) ^ CP * X ^ d) * (b : ℝ) ^ l := by
          rw [h2]; nlinarith
        exact le_of_mul_le_mul_right h4 hbl0
      have hβK0 : 0 < β * (K : ℝ) ^ d := by positivity
      have hf2 : 2 * δ / (β * (K : ℝ) ^ (d - 1)) ≤
          2 * Cp * (b : ℝ) ^ CP / a * K * X ^ ((2 * Kp + d) * τ - ε) := by
        have hrw : 2 * δ / (β * (K : ℝ) ^ (d - 1)) = 2 * δ * K / (β * (K : ℝ) ^ d) := by
          rw [hKd1]; field_simp
        rw [hrw, div_le_iff₀ hβK0]
        have hδX : δ * X ^ d ≤ Cp * X ^ ((2 * Kp + d) * τ) := by
          have := hδle; rw [le_div_iff₀ (by positivity)] at this; exact this
        have hsplit : X ^ ((2 * Kp + d) * τ - ε) * X ^ ε = X ^ ((2 * Kp + d) * τ) := by
          rw [← Real.rpow_add hX0]; ring_nf
        -- multiply hβK by the positive factor
        have hfac : 0 ≤ 2 * Cp * (b : ℝ) ^ CP / a * K * X ^ ((2 * Kp + d) * τ - ε) := by positivity
        have key := mul_le_mul_of_nonneg_left hβK hfac
        have lhs : 2 * Cp * (b : ℝ) ^ CP / a * K * X ^ ((2 * Kp + d) * τ - ε) * (a * X ^ ε)
            = 2 * K * (b : ℝ) ^ CP * (Cp * X ^ ((2 * Kp + d) * τ)) := by
          rw [← hsplit]; field_simp
        rw [lhs] at key
        have hbc : 0 < (b : ℝ) ^ CP := by positivity
        have : 2 * δ * K * ((b : ℝ) ^ CP * X ^ d) ≤ 2 * K * (b : ℝ) ^ CP * (Cp * X ^ ((2 * Kp + d) * τ)) := by
          have := mul_le_mul_of_nonneg_left hδX (show 0 ≤ 2 * (K : ℝ) * (b : ℝ) ^ CP by positivity)
          nlinarith
        have hpos : 0 < (b : ℝ) ^ CP * X ^ d := by positivity
        have h5 : 2 * δ * K * ((b : ℝ) ^ CP * X ^ d) ≤
            2 * Cp * (b : ℝ) ^ CP / a * K * X ^ ((2 * Kp + d) * τ - ε) * (β * (K : ℝ) ^ d) *
              ((b : ℝ) ^ CP * X ^ d) := by
          calc _ ≤ _ := this
            _ ≤ _ := by rw [mul_assoc _ (β * (K : ℝ) ^ d)]; linarith
        exact le_of_mul_le_mul_right h5 hpos
      -- combine
      have hexp1 : X ^ ρ * X ^ ((2 * Kp + d) * τ - ε) ≤ X ^ (-τ') := by
        rw [← Real.rpow_add hX0]
        exact Real.rpow_le_rpow_of_exponent_le hX1 (by nlinarith)
      have hexp2 : X ^ ρ ≤ K * X ^ (-τ') := by
        have : X ^ ρ * X ^ τ' ≤ X ^ u := by
          rw [← Real.rpow_add hX0]
          exact Real.rpow_le_rpow_of_exponent_le hX1 (by nlinarith)
        have h2 : X ^ ρ = X ^ ρ * X ^ τ' * X ^ (-τ') := by
          rw [mul_assoc, ← Real.rpow_add hX0]; simp
        rw [h2]
        exact mul_le_mul_of_nonneg_right (this.trans hKr) (by positivity)
      set A1 : ℝ := 2 * Cp * (b : ℝ) ^ CP / a with hA1
      have hA10 : 0 ≤ A1 := by positivity
      have hC1' : (2 ^ d + 2) * (A1 + 1) ≤ C1 := by linarith [hC1]
      calc _ ≤ (β * (2 * (K : ℝ)) ^ d + δ + 1) * (2 * δ / (β * (K : ℝ) ^ (d - 1)) + 1) := hel
        _ ≤ ((2 ^ d + 2) * X ^ ρ) * (A1 * K * X ^ ((2 * Kp + d) * τ - ε) + 1) :=
            mul_le_mul hf1 (by linarith) (by positivity) (by positivity)
        _ = (2 ^ d + 2) * (A1 * K * (X ^ ρ * X ^ ((2 * Kp + d) * τ - ε)) + X ^ ρ) := by ring
        _ ≤ (2 ^ d + 2) * (A1 * K * X ^ (-τ') + K * X ^ (-τ')) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            have := mul_le_mul_of_nonneg_left hexp1 (show 0 ≤ A1 * K by positivity)
            linarith
        _ = (2 ^ d + 2) * (A1 + 1) * (K * X ^ (-τ')) := by ring
        _ ≤ C1 * (K * X ^ (-τ')) := mul_le_mul_of_nonneg_right hC1' (by positivity)
        _ = C1 * K * X ^ (-τ') := by ring
  -- assembly over `k = K + j`
  rw [Finset.sum_Ico_eq_sum_range, show 2 * K - K = K by omega]
  set c : ℕ → ℕ → ℝ := fun j i => (P.coeff i : ℝ) * (((K + j : ℕ) : ℝ)) ^ i / (b : ℝ) ^ l with hc
  have hcd : ∀ j, c j d = a * ((K : ℝ) + j) ^ d / (b : ℝ) ^ l := by
    intro j; simp only [hc, ha, hdd, Polynomial.leadingCoeff]; push_cast; ring
  set good : ℕ → Prop := fun j => ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Q → δ < dist1 (q * c j d) with hgood
  have hfil : ∀ j, ((range N).filter (fun n : ℕ =>
      dist1 ((((Pk P (K + j)).eval (n : ℤ) : ℤ) : ℝ) / (b : ℝ) ^ l) ≤ θ)) =
      (range N).filter (fun n : ℕ => dist1 (∑ i ∈ Finset.range (d + 1), c j i * (n : ℝ) ^ i - 0) ≤ θ) := by
    intro j
    refine Finset.filter_congr fun n _ => ?_
    have : ((((Pk P (K + j)).eval (n : ℤ) : ℤ) : ℝ) / (b : ℝ) ^ l) =
        ∑ i ∈ Finset.range (d + 1), c j i * (n : ℝ) ^ i - 0 := by
      rw [claimP_guard_Pk_eval, Polynomial.eval_eq_sum_range, sub_zero]
      push_cast
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [hc]; push_cast
      simp only [mul_pow]; ring
    rw [this]
  have hone : ∀ j, (((range N).filter (fun n : ℕ =>
      dist1 ((((Pk P (K + j)).eval (n : ℤ) : ℤ) : ℝ) / (b : ℝ) ^ l) ≤ θ)).card : ℝ) ≤
      (N : ℝ) * (2 * θ + 12 * X ^ (-τ)) + (N : ℝ) * (if good j then 0 else 1) := by
    intro j
    by_cases hg : good j
    · rw [if_pos hg, hfil j]
      have h := hPAC N H T θ 0 (c j) hν1 hCT hH1 hθ hg
      have he := herr H τ hτ0 hHlt hH1 hHle
      have hN0 : (0 : ℝ) ≤ N := by positivity
      calc _ ≤ 2 * θ * N + 8 * N / (H + 1) + 2 * N * (1 + Real.log H) / T := h
        _ = N * (2 * θ + (8 / ((H : ℝ) + 1) + 2 * (1 + Real.log H) / X ^ (2 * τ))) := by
            rw [hT]; ring
        _ ≤ N * (2 * θ + 12 * X ^ (-τ)) := by
            apply mul_le_mul_of_nonneg_left _ hN0; linarith
        _ = _ := by ring
    · rw [if_neg hg]
      have h1 : (((range N).filter (fun n : ℕ =>
          dist1 ((((Pk P (K + j)).eval (n : ℤ) : ℤ) : ℝ) / (b : ℝ) ^ l) ≤ θ)).card : ℝ) ≤ N := by
        have := Finset.card_filter_le (range N) (fun n : ℕ =>
          dist1 ((((Pk P (K + j)).eval (n : ℤ) : ℤ) : ℝ) / (b : ℝ) ^ l) ≤ θ)
        rw [Finset.card_range] at this
        exact_mod_cast this
      have : (0 : ℝ) ≤ (N : ℝ) * (2 * θ + 12 * X ^ (-τ)) := by positivity
      linarith
  -- the bad multipliers
  set B : Finset ℕ := (range K).filter (fun j => ¬ good j) with hB
  have hBsub : B ⊆ (Finset.Icc 1 ⌊Q⌋₊).biUnion (fun q => (range K).filter (fun j : ℕ =>
        dist1 ((q * a / (b : ℝ) ^ l) * ((K : ℝ) + j) ^ d) ≤ δ)) := by
    intro j hj
    rw [hB, Finset.mem_filter] at hj
    obtain ⟨hjK, hjg⟩ := hj
    simp only [hgood, not_forall, not_lt] at hjg
    obtain ⟨q, hq1, hqQ, hq⟩ := hjg
    rw [Finset.mem_biUnion]
    refine ⟨q, Finset.mem_Icc.2 ⟨hq1, Nat.le_floor hqQ⟩, Finset.mem_filter.2 ⟨hjK, ?_⟩⟩
    rw [hcd] at hq
    have : (q * a / (b : ℝ) ^ l) * ((K : ℝ) + j) ^ d = (q : ℝ) * (a * ((K : ℝ) + j) ^ d / (b : ℝ) ^ l) := by
      ring
    rw [this]; exact hq
  have hBcard : (B.card : ℝ) ≤ Cp * C1 * K * X ^ (-τ) := by
    have h1 := Finset.card_le_card hBsub
    have h2 := Finset.card_biUnion_le (s := Finset.Icc 1 ⌊Q⌋₊) (t := fun q => (range K).filter
      (fun j : ℕ => dist1 ((q * a / (b : ℝ) ^ l) * ((K : ℝ) + j) ^ d) ≤ δ))
    have h3 : (B.card : ℝ) ≤ ∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, (((range K).filter (fun j : ℕ =>
        dist1 ((q * a / (b : ℝ) ^ l) * ((K : ℝ) + j) ^ d) ≤ δ)).card : ℝ) := by
      exact_mod_cast h1.trans h2
    have h4 : ∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, (((range K).filter (fun j : ℕ =>
        dist1 ((q * a / (b : ℝ) ^ l) * ((K : ℝ) + j) ^ d) ≤ δ)).card : ℝ) ≤
        ∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, C1 * K * X ^ (-τ') := by
      refine Finset.sum_le_sum fun q hq => ?_
      rw [Finset.mem_Icc] at hq
      exact hbadq q hq.1 ((Nat.cast_le.2 hq.2).trans (Nat.floor_le hQ0))
    rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul] at h4
    have h5 : ((⌊Q⌋₊ + 1 - 1 : ℕ) : ℝ) ≤ Cp * X ^ ((2 * Kp + 1) * τ) := by
      rw [show ⌊Q⌋₊ + 1 - 1 = ⌊Q⌋₊ by omega]
      exact (Nat.floor_le hQ0).trans hQle
    have h6 : X ^ ((2 * Kp + 1) * τ) * X ^ (-τ') ≤ X ^ (-τ) := by
      rw [← Real.rpow_add hX0]
      exact Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
    have h7 : ((⌊Q⌋₊ + 1 - 1 : ℕ) : ℝ) * (C1 * K * X ^ (-τ')) ≤
        Cp * X ^ ((2 * Kp + 1) * τ) * (C1 * K * X ^ (-τ')) :=
      mul_le_mul_of_nonneg_right h5 (by positivity)
    have h8 : Cp * X ^ ((2 * Kp + 1) * τ) * (C1 * K * X ^ (-τ')) =
        Cp * C1 * K * (X ^ ((2 * Kp + 1) * τ) * X ^ (-τ')) := by ring
    have h9 : Cp * C1 * K * (X ^ ((2 * Kp + 1) * τ) * X ^ (-τ')) ≤ Cp * C1 * K * X ^ (-τ) :=
      mul_le_mul_of_nonneg_left h6 (by positivity)
    linarith
  have hsumB : ∑ j ∈ range K, (N : ℝ) * (if good j then 0 else 1) = N * B.card := by
    rw [← Finset.mul_sum, hB, Finset.natCast_card_filter]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hg : good j <;> simp [hg]
  calc ∑ j ∈ range K, (((range N).filter (fun n : ℕ =>
          dist1 ((((Pk P (K + j)).eval (n : ℤ) : ℤ) : ℝ) / (b : ℝ) ^ l) ≤ θ)).card : ℝ)
      ≤ ∑ j ∈ range K, ((N : ℝ) * (2 * θ + 12 * X ^ (-τ)) + (N : ℝ) * (if good j then 0 else 1)) :=
        Finset.sum_le_sum fun j _ => hone j
    _ = K * ((N : ℝ) * (2 * θ + 12 * X ^ (-τ))) + N * B.card := by
        rw [Finset.sum_add_distrib, hsumB, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ K * ((N : ℝ) * (2 * θ + 12 * X ^ (-τ))) + N * (Cp * C1 * K * X ^ (-τ)) := by
        have : (0 : ℝ) ≤ N := by positivity
        nlinarith
    _ = K * (4 * b * X) * (2 * θ + (12 + Cp * C1) * X ^ (-τ)) := by rw [hNr]; ring

/-- one copy moved back to `x` (INT §6 ¶3, steps A–D of `claim_guard_main`, for a generic
weight `w` supported on `[0, N)`). -/
theorem claimP_guard_shiftavg (N : ℕ) (Ms : Finset ℕ) (w : ℤ → ℕ → ℝ) (mk : ℤ → ℝ) (S : ℕ → ℤ)
    (κ : ℝ) (hw0 : ∀ x M, 0 ≤ w x M) (hwz : ∀ x : ℤ, ¬ (0 ≤ x ∧ x < N) → ∀ M, w x M = 0)
    (hmk : ∀ n, 0 ≤ mk n ∧ mk n ≤ 1) :
    ∑ x ∈ range N, ∑ M ∈ Ms, w x M * mk ((x : ℤ) + S M) ≤
      ∑ x ∈ range N, ∑ M ∈ Ms, |w ((x : ℤ) + S M) M - w x M| +
        (∑ x ∈ range N, mk x * κ + ∑ x ∈ range N, |∑ M ∈ Ms, w x M - κ|) := by
  have hA : ∀ (x : ℕ) M, w x M * mk ((x : ℤ) + S M) ≤
      w ((x : ℤ) + S M) M * mk ((x : ℤ) + S M) + |w ((x : ℤ) + S M) M - w x M| := by
    intro x M
    obtain ⟨m0, m1⟩ := hmk ((x : ℤ) + S M)
    have h1 := hw0 x M
    have h2 := hw0 ((x : ℤ) + S M) M
    have h3 := neg_abs_le (w ((x : ℤ) + S M) M - w x M)
    have h4 := abs_nonneg (w ((x : ℤ) + S M) M - w x M)
    nlinarith
  have hC : ∑ x ∈ range N, ∑ M ∈ Ms, w ((x : ℤ) + S M) M * mk ((x : ℤ) + S M)
      ≤ ∑ x ∈ range N, ∑ M ∈ Ms, w x M * mk x := by
    rw [sum_comm, sum_comm (s := range N)]
    refine sum_le_sum fun M _ => ?_
    exact claim_guard_shift N (fun n => w n M * mk n) (fun n => mul_nonneg (hw0 n M) (hmk n).1)
      (fun n hn => by simp [hwz n hn M]) (S M)
  have hD : ∑ x ∈ range N, ∑ M ∈ Ms, w x M * mk x ≤
      ∑ x ∈ range N, mk x * κ + ∑ x ∈ range N, |∑ M ∈ Ms, w x M - κ| := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    rw [← sum_mul]
    obtain ⟨m0, m1⟩ := hmk x
    have h1 := le_abs_self (∑ M ∈ Ms, w x M - κ)
    have hab := abs_nonneg (∑ M ∈ Ms, w x M - κ)
    have h3 := mul_le_mul_of_nonneg_left h1 m0
    have h4 := mul_le_of_le_one_left hab m1
    nlinarith
  calc _ ≤ ∑ x ∈ range N, ∑ M ∈ Ms, (w ((x : ℤ) + S M) M * mk ((x : ℤ) + S M) +
          |w ((x : ℤ) + S M) M - w x M|) := sum_le_sum fun x _ => sum_le_sum fun M _ => hA x M
    _ = ∑ x ∈ range N, ∑ M ∈ Ms, w ((x : ℤ) + S M) M * mk ((x : ℤ) + S M) +
          ∑ x ∈ range N, ∑ M ∈ Ms, |w ((x : ℤ) + S M) M - w x M| := by
        rw [← sum_add_distrib]; exact sum_congr rfl fun x _ => sum_add_distrib
    _ ≤ _ := by linarith

/-- the pair guard estimate at one scale (INT `claim_guard_main` with the pair law). -/
theorem claimP_guard_main (pc : PCtx) (ii : Bool) (l : ℕ) (θ Bm Bs Bc : ℝ)
    (hmass : ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ range pc.xN,
      |∑ M ∈ pc.base.Mset, pc.jw x M k1 k2 - ((pc.xN : ℝ) * (pc.K : ℝ) ^ 2)⁻¹| ≤ Bm)
    (hstab : ∀ u ∈ pc.base.ubox, ∀ y < pc.base.Y, ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox,
        ∑ x ∈ Ico (-(pc.Xn : ℤ)) (pc.xN + pc.Xn), ∑ M ∈ pc.base.Mset,
        |pc.Wext 1 (pc.base.pos x M u y) M k1 k2 - pc.Wext 1 x M k1 k2| / pc.Z 1 /
          ((pc.xN : ℝ) * pc.base.Mset.card * (pc.K : ℝ) ^ 2) ≤ Bs)
    (hcount : ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, (((range pc.xN).filter (fun n : ℕ =>
        dist1 ((((Pk pc.P (kOf k1 k2 ii)).eval (n : ℤ) : ℤ) : ℝ) / (pc.b : ℝ) ^ l) ≤ θ)).card : ℝ) *
          ((pc.xN : ℝ) * (pc.K : ℝ) ^ 2)⁻¹ ≤ Bc)
    (hB : 0 ≤ Bc + Bm + Bs) :
    ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ range pc.xN, ∑ M ∈ pc.base.Mset, pc.jw x M k1 k2 *
      (((pc.base.ubox ×ˢ range pc.base.Y).filter (fun uy =>
        dist1 ((((Pk pc.P (kOf k1 k2 ii)).eval (pc.base.pos x M uy.1 uy.2) : ℤ) : ℝ) /
          (pc.b : ℝ) ^ l) ≤ θ)).card : ℝ) /
      ((∏ h : Fin pc.H, (pc.base.R h : ℝ)) * pc.base.Y) ≤ Bc + Bm + Bs := by
  set D : ℝ := (∏ h : Fin pc.H, (pc.base.R h : ℝ)) * pc.base.Y with hD
  set mk : ℕ → ℤ → ℝ := fun k n =>
    if dist1 ((((Pk pc.P k).eval n : ℤ) : ℝ) / (pc.b : ℝ) ^ l) ≤ θ then 1 else 0 with hmk
  have hmk01 : ∀ k n, 0 ≤ mk k n ∧ mk k n ≤ 1 := by
    intro k n; simp only [hmk]; split_ifs <;> norm_num
  set den : ℝ := (pc.xN : ℝ) * pc.base.Mset.card * (pc.K : ℝ) ^ 2 with hden
  have hden0 : 0 ≤ den := by positivity
  have hZ0 : 0 ≤ pc.Z 1 := pc.Z_nonneg 1
  set κ : ℝ := ((pc.xN : ℝ) * (pc.K : ℝ) ^ 2)⁻¹ with hκ
  set box := pc.base.ubox ×ˢ range pc.base.Y with hbox
  set F : (Fin pc.base.H → ℕ) × ℕ → ℝ := fun uy =>
    ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ range pc.xN, ∑ M ∈ pc.base.Mset,
      pc.jw x M k1 k2 * mk (kOf k1 k2 ii) (pc.base.pos x M uy.1 uy.2) with hF
  have hcardF : ∀ (k1 k2 x M : ℕ), (((pc.base.ubox ×ˢ range pc.base.Y).filter (fun uy =>
        dist1 ((((Pk pc.P (kOf k1 k2 ii)).eval (pc.base.pos x M uy.1 uy.2) : ℤ) : ℝ) /
          (pc.b : ℝ) ^ l) ≤ θ)).card : ℝ)
      = ∑ uy ∈ box, mk (kOf k1 k2 ii) (pc.base.pos x M uy.1 uy.2) := by
    intro k1 k2 x M
    rw [Finset.natCast_card_filter]
  have e : ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ range pc.xN, ∑ M ∈ pc.base.Mset,
      pc.jw x M k1 k2 * (((pc.base.ubox ×ˢ range pc.base.Y).filter (fun uy =>
        dist1 ((((Pk pc.P (kOf k1 k2 ii)).eval (pc.base.pos x M uy.1 uy.2) : ℤ) : ℝ) /
          (pc.b : ℝ) ^ l) ≤ θ)).card : ℝ) / D
      = ∑ uy ∈ box, F uy / D := by
    calc _ = ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ range pc.xN, ∑ M ∈ pc.base.Mset, ∑ uy ∈ box,
          pc.jw x M k1 k2 * mk (kOf k1 k2 ii) (pc.base.pos x M uy.1 uy.2) / D := by
          refine sum_congr rfl fun k1 _ => sum_congr rfl fun k2 _ =>
            sum_congr rfl fun x _ => sum_congr rfl fun M _ => ?_
          rw [hcardF, mul_sum, sum_div]
      _ = ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ range pc.xN, ∑ uy ∈ box, ∑ M ∈ pc.base.Mset,
          pc.jw x M k1 k2 * mk (kOf k1 k2 ii) (pc.base.pos x M uy.1 uy.2) / D :=
          sum_congr rfl fun k1 _ => sum_congr rfl fun k2 _ => sum_congr rfl fun x _ => sum_comm
      _ = ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ uy ∈ box, ∑ x ∈ range pc.xN, ∑ M ∈ pc.base.Mset,
          pc.jw x M k1 k2 * mk (kOf k1 k2 ii) (pc.base.pos x M uy.1 uy.2) / D :=
          sum_congr rfl fun k1 _ => sum_congr rfl fun k2 _ => sum_comm
      _ = ∑ k1 ∈ pc.kbox, ∑ uy ∈ box, ∑ k2 ∈ pc.kbox, ∑ x ∈ range pc.xN, ∑ M ∈ pc.base.Mset,
          pc.jw x M k1 k2 * mk (kOf k1 k2 ii) (pc.base.pos x M uy.1 uy.2) / D :=
          sum_congr rfl fun k1 _ => sum_comm
      _ = ∑ uy ∈ box, ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ range pc.xN, ∑ M ∈ pc.base.Mset,
          pc.jw x M k1 k2 * mk (kOf k1 k2 ii) (pc.base.pos x M uy.1 uy.2) / D := sum_comm
      _ = _ := by
          refine sum_congr rfl fun uy _ => ?_
          simp only [hF, sum_div]
  rw [e]
  have hFb : ∀ uy ∈ box, F uy ≤ Bc + Bm + Bs := by
    rintro ⟨u, y⟩ huy
    rw [hbox, mem_product, mem_range] at huy
    obtain ⟨hu, hy⟩ := huy
    set S : ℕ → ℤ := fun M => (∑ h : Fin pc.base.H, pc.base.q h M * (u h : ℤ)) +
      (pc.base.Q : ℤ) * y with hS
    have hpos : ∀ (x : ℤ) M, pc.base.pos x M u y = x + S M := by
      intro x M; simp only [Ctx.pos, hS]; ring
    have hper : ∀ k1 k2, ∑ x ∈ range pc.xN, ∑ M ∈ pc.base.Mset,
        pc.jw x M k1 k2 * mk (kOf k1 k2 ii) (pc.base.pos x M u y) ≤
        ∑ x ∈ range pc.xN, ∑ M ∈ pc.base.Mset,
          |pc.Wext 1 (pc.base.pos x M u y) M k1 k2 - pc.Wext 1 x M k1 k2| / pc.Z 1 / den +
        (∑ x ∈ range pc.xN, mk (kOf k1 k2 ii) x * κ +
          ∑ x ∈ range pc.xN, |∑ M ∈ pc.base.Mset, pc.jw x M k1 k2 - κ|) := by
      intro k1 k2
      have h := claimP_guard_shiftavg pc.xN pc.base.Mset (fun x M => pc.jw x M k1 k2)
        (mk (kOf k1 k2 ii)) S κ (fun x M => pc.jw_nonneg x M k1 k2)
        (fun x hx M => by
          simp only [PCtx.jw, PCtx.Wext]
          rw [if_neg (by exact hx)]
          simp)
        (hmk01 _)
      simp only [hpos]
      refine h.trans (le_of_eq ?_)
      congr 1
      refine sum_congr rfl fun x _ => sum_congr rfl fun M _ => ?_
      simp only [PCtx.jw]
      rw [← hden, ← sub_div, ← sub_div, abs_div, abs_div, abs_of_nonneg hZ0,
        abs_of_nonneg hden0]
    -- stability part
    have hB2 : ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ range pc.xN, ∑ M ∈ pc.base.Mset,
        |pc.Wext 1 (pc.base.pos x M u y) M k1 k2 - pc.Wext 1 x M k1 k2| / pc.Z 1 / den ≤ Bs := by
      refine le_trans ?_ (hstab u hu y hy)
      refine sum_le_sum fun k1 _ => sum_le_sum fun k2 _ => ?_
      have hinj : Set.InjOn (fun x : ℕ => (x : ℤ)) (range pc.xN) := by
        intro a _ c _ h; simpa using h
      rw [← Finset.sum_image (f := fun x : ℤ => ∑ M ∈ pc.base.Mset,
        |pc.Wext 1 (pc.base.pos x M u y) M k1 k2 - pc.Wext 1 x M k1 k2| / pc.Z 1 / den) hinj]
      apply sum_le_sum_of_subset_of_nonneg
      · intro n hn
        rw [mem_image] at hn
        obtain ⟨x, hx, rfl⟩ := hn
        rw [mem_range] at hx
        rw [mem_Ico]
        constructor <;> push_cast <;> omega
      · intro _ _ _; exact sum_nonneg fun _ _ => by positivity
    have hcnt : ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ range pc.xN, mk (kOf k1 k2 ii) x * κ
        ≤ Bc := by
      refine le_trans (le_of_eq ?_) hcount
      refine sum_congr rfl fun k1 _ => sum_congr rfl fun k2 _ => ?_
      rw [← sum_mul, Finset.natCast_card_filter]
    calc F (u, y) ≤ ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox,
          (∑ x ∈ range pc.xN, ∑ M ∈ pc.base.Mset,
            |pc.Wext 1 (pc.base.pos x M u y) M k1 k2 - pc.Wext 1 x M k1 k2| / pc.Z 1 / den +
          (∑ x ∈ range pc.xN, mk (kOf k1 k2 ii) x * κ +
            ∑ x ∈ range pc.xN, |∑ M ∈ pc.base.Mset, pc.jw x M k1 k2 - κ|)) :=
          sum_le_sum fun k1 _ => sum_le_sum fun k2 _ => hper k1 k2
      _ = ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ range pc.xN, ∑ M ∈ pc.base.Mset,
            |pc.Wext 1 (pc.base.pos x M u y) M k1 k2 - pc.Wext 1 x M k1 k2| / pc.Z 1 / den +
          (∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ range pc.xN, mk (kOf k1 k2 ii) x * κ +
            ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ range pc.xN,
              |∑ M ∈ pc.base.Mset, pc.jw x M k1 k2 - κ|) := by
          simp only [sum_add_distrib]
      _ ≤ Bs + (Bc + Bm) := add_le_add hB2 (add_le_add hcnt hmass)
      _ = Bc + Bm + Bs := by ring
  have hcardbox : (box.card : ℝ) = D := by
    simp only [hbox, Ctx.ubox, card_product, Fintype.card_piFinset, card_range, hD]
    push_cast
    rfl
  have hD0 : 0 ≤ D := by rw [← hcardbox]; positivity
  calc ∑ uy ∈ box, F uy / D ≤ ∑ uy ∈ box, (Bc + Bm + Bs) / D :=
        sum_le_sum fun uy huy => div_le_div_of_nonneg_right (hFb uy huy) hD0
    _ = D * (Bc + Bm + Bs) / D := by
        rw [sum_const, nsmul_eq_mul, hcardbox, mul_div_assoc]
    _ ≤ Bc + Bm + Bs := by
        rcases hD0.lt_or_eq with h | h
        · rw [mul_div_cancel_left₀ _ h.ne']
        · rw [← h]; simpa using hB

/-- the pair upper edge in powers: `l + εν ≤ ⌈d(1+t)ν⌉ + C_P` gives
`b^l X^ε ≤ b^{C_P+1} X^d K^d` (`X^t = K`). -/
theorem claimP_guard_top (b ν K l CP d : ℕ) (hb : 2 ≤ b) (hν : 1 ≤ ν) (hK : 1 ≤ K) (ε : ℝ)
    (ht0 : 0 ≤ tv b ν K)
    (h : (l : ℝ) + ε * ν ≤ (⌈(d : ℝ) * (1 + tv b ν K) * ν⌉₊ : ℝ) + CP) :
    (b : ℝ) ^ l * ((b : ℝ) ^ ν) ^ ε ≤ (b : ℝ) ^ (CP + 1) * ((b : ℝ) ^ ν) ^ d * (K : ℝ) ^ d := by
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have hb0 : (0 : ℝ) < b := by linarith
  have hX1 : (1 : ℝ) < (b : ℝ) ^ ν := one_lt_pow₀ hb1 (by omega)
  have hXt : ((b : ℝ) ^ ν) ^ tv b ν K = K := by
    unfold tv; exact Real.rpow_logb (by positivity) hX1.ne' (by exact_mod_cast hK)
  set t := tv b ν K with ht
  have hXr : ((b : ℝ) ^ ν) = (b : ℝ) ^ (ν : ℝ) := (Real.rpow_natCast _ _).symm
  have q1 : (b : ℝ) ^ l = (b : ℝ) ^ (l : ℝ) := (Real.rpow_natCast _ _).symm
  have q2 : ((b : ℝ) ^ ν) ^ ε = (b : ℝ) ^ ((ν : ℝ) * ε) := by
    rw [hXr, ← Real.rpow_mul hb0.le]
  have q3 : ((b : ℝ) ^ ν) ^ d = (b : ℝ) ^ ((ν : ℝ) * d) := by
    rw [hXr, ← Real.rpow_natCast ((b : ℝ) ^ (ν : ℝ)) d, ← Real.rpow_mul hb0.le]
  have q4 : (K : ℝ) ^ d = (b : ℝ) ^ ((ν : ℝ) * t * d) := by
    rw [← hXt, hXr, ← Real.rpow_mul hb0.le, ← Real.rpow_natCast ((b : ℝ) ^ ((ν : ℝ) * t)) d,
      ← Real.rpow_mul hb0.le]
  have q5 : (b : ℝ) ^ (CP + 1) = (b : ℝ) ^ (((CP + 1 : ℕ)) : ℝ) := (Real.rpow_natCast _ _).symm
  rw [q1, q2, q3, q4, q5, ← Real.rpow_add hb0, ← Real.rpow_add hb0, ← Real.rpow_add hb0]
  apply Real.rpow_le_rpow_of_exponent_le hb1.le
  have hc : (⌈(d : ℝ) * (1 + t) * ν⌉₊ : ℝ) < (d : ℝ) * (1 + t) * ν + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  push_cast
  nlinarith

set_option maxHeartbeats 4000000 in
theorem claimP_guard_holds (h_mass : claimP_mass) (h_stability : claimP_stability) :
    claimP_guard := by
  intro b hb P hd hlead γ hγ D u hu
  have hms := pregime_and (h_mass b hb P hd hlead γ hγ D u hu)
    (h_stability b hb P hd hlead γ hγ D u hu)
  intro m E hE a0 c0 l' ha hc0 CP hCP
  obtain ⟨k0, hk⟩ := hms m E hE a0 c0 l' ha hc0 CP hCP
  refine ⟨k0, fun k hk1 hk2 => ?_⟩
  obtain ⟨η0, hη0, H⟩ := hk k hk1 hk2
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hE.1
  have hd0 : (0 : ℝ) < P.natDegree := by exact_mod_cast (by omega : 0 < P.natDegree)
  set Δk : ℝ := 2 * lam P.natDegree / (m : ℝ) ^ k with hΔk
  have hΔk0 : 0 < Δk := by rw [hΔk]; unfold lam; positivity
  refine ⟨min η0 (min (1 / 2) (Δk / 10)), lt_min hη0 (lt_min (by norm_num) (by positivity)),
    fun η1 hη1 hη1' => ?_⟩
  obtain ⟨χ0, hχ0, G⟩ := H η1 hη1 (lt_of_lt_of_le hη1' (min_le_left _ _))
  have hη1Δ : η1 ≤ Δk / 10 :=
    (lt_of_lt_of_le hη1' (le_trans (min_le_right _ _) (min_le_right _ _))).le
  refine ⟨min χ0 1, lt_min hχ0 one_pos, fun χ hχ hχ' => ?_⟩
  obtain ⟨Gm, Gs⟩ := G χ hχ (lt_of_lt_of_le hχ' (min_le_left _ _))
  have hχ1 : χ ≤ 1 := (lt_of_lt_of_le hχ' (min_le_right _ _)).le
  intro ν1 bands hbands
  obtain ⟨cm, hcm, Cm, hCm, νm, Hm⟩ := Gm ν1 bands hbands
  obtain ⟨c2, hc2, C2, hC2, νs, Hs⟩ := Gs ν1 bands hbands
  set pp : PPrm := ⟨m, E, a0, k, CP, η1, χ⟩ with hpp
  have hDl : ∀ ν K, Dl P.natDegree (pp.at b ν K) = Δk := fun ν K => rfl
  -- the band count is bounded (as in `claim_L_growth_P`)
  set Hmax : ℕ := ⌈4 * (3 * (P.natDegree : ℝ) + 2) / Δk⌉₊ with hHmax
  have hHb : ∀ ν, ν1 ≤ ν → CP + 1 ≤ ν → ∀ K, Kok b u ν K → (bands ν K).H ≤ Hmax := by
    intro ν hν hCPν K hK
    obtain ⟨hH1, hbot, htop, hcont, hlen⟩ := hbands ν hν K hK
    rw [hDl] at hlen
    have tele : ∀ n, n < (bands ν K).H → ∑ h ∈ Finset.range (n + 1),
        (((bands ν K).top h : ℝ) - (bands ν K).bot h) = (bands ν K).top n - (bands ν K).bot 0 := by
      intro n
      induction n with
      | zero => intro _; simp
      | succ n ih =>
        intro hn
        rw [Finset.sum_range_succ, ih (by omega), hcont n (by omega)]
        ring
    have hsum := tele ((bands ν K).H - 1) (by omega)
    rw [show (bands ν K).H - 1 + 1 = (bands ν K).H by omega, htop, hbot] at hsum
    have hlow : ∀ h ∈ Finset.range (bands ν K).H,
        Δk * ν / 4 ≤ ((bands ν K).top h : ℝ) - (bands ν K).bot h :=
      fun h hh => (hlen h (Finset.mem_range.1 hh)).1
    have hcn := Finset.card_nsmul_le_sum _ _ _ hlow
    rw [Finset.card_range, nsmul_eq_mul, hsum] at hcn
    have hνr : (1 : ℝ) ≤ ν := by exact_mod_cast (by omega : 1 ≤ ν)
    have hCPr : (CP : ℝ) + 1 ≤ ν := by exact_mod_cast hCPν
    obtain ⟨ht0, ht2⟩ := tv_bounds hb (by omega) (Kok_one_le hb hu hK) hK.2
    have hceil : ((⌈(P.natDegree : ℝ) * (1 + tv b ν K) * ν⌉₊ : ℕ) : ℝ)
        ≤ (P.natDegree : ℝ) * (1 + tv b ν K) * ν + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have htv : (P.natDegree : ℝ) * (1 + tv b ν K) * ν ≤ 3 * (P.natDegree : ℝ) * ν := by
      have : (1 + tv b ν K) ≤ 3 := by linarith
      have h0 : (0 : ℝ) ≤ P.natDegree * ν := by positivity
      nlinarith
    have hA : (0 : ℝ) ≤ ((2 * Aex ν : ℕ) : ℝ) := by positivity
    unfold topP at hcn
    push_cast at hcn hA hceil
    have hCPe : (((pp.at b ν K).CP : ℕ) : ℝ) = CP := rfl
    rw [hCPe] at hcn
    have key : ((bands ν K).H : ℝ) * (Δk * ν) ≤ 4 * ((3 * (P.natDegree : ℝ) + 2) * ν) := by
      nlinarith
    have hle : ((bands ν K).H : ℝ) ≤ 4 * (3 * (P.natDegree : ℝ) + 2) / Δk := by
      rw [le_div_iff₀ hΔk0]
      have hν0 : (0 : ℝ) < ν := by linarith
      nlinarith
    exact Nat.cast_le.1 (hle.trans (Nat.le_ceil _))
  -- the guard margin `ε`
  set ε : ℝ := χ * χ ^ (2 * Hmax) * η1 with hε
  have hε0 : 0 < ε := by positivity
  obtain ⟨τ, hτ, Cg, hCg, νg, Hg⟩ :=
    claimP_guard_boxcount b hb P (by omega) hlead (CP + 1) ε hε0 u hu
  refine ⟨1, one_pos, fun c4 hc4 _ => ?_⟩
  set c : ℝ := min (min c4 τ) (min cm c2) with hc
  have hc0' : 0 < c := lt_min (lt_min hc4 hτ) (lt_min hcm hc2)
  refine ⟨c, hc0', 2 + Cg + Cm + C2, by positivity,
    max (max ν1 (CP + 1)) (max νg (max νm νs)), fun ν hν K hK ii l hl1 hl2 => ?_⟩
  have hν1 : ν1 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hν
  have hνCP : CP + 1 ≤ ν :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hν
  have hνg : νg ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν
  have hνm : νm ≤ ν :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hν
  have hνs : νs ≤ ν :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hν
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  set X : ℝ := (b : ℝ) ^ ν with hX
  have hX1 : 1 ≤ X := one_le_pow₀ hb1.le
  have hX0 : 0 < X := by linarith
  have hK1 : 1 ≤ K := Kok_one_le hb hu hK
  set pc : PCtx := ⟨b, P, pp.at b ν K, ν, K, bands ν K⟩ with hpc
  -- box coordinates within the stability range
  have hRb : ∀ h : ℕ, (pc.base.R h : ℝ) ≤ X ^ (Δk / 10) := by
    intro h
    have hηh : pc.base.η h ≤ Δk / 10 := by
      show χ ^ (2 * h) * η1 ≤ Δk / 10
      have : χ ^ (2 * h) ≤ 1 := pow_le_one₀ hχ.le hχ1
      nlinarith
    calc (pc.base.R h : ℝ) ≤ X ^ pc.base.η h := Nat.floor_le (Real.rpow_nonneg hX0.le _)
      _ ≤ X ^ (Δk / 10) := Real.rpow_le_rpow_of_exponent_le hX1 hηh
  have hstab : ∀ uu ∈ pc.base.ubox, ∀ y < pc.base.Y, ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox,
      ∑ x ∈ Ico (-(pc.Xn : ℤ)) (pc.xN + pc.Xn), ∑ M ∈ pc.base.Mset,
      |pc.Wext 1 (pc.base.pos x M uu y) M k1 k2 - pc.Wext 1 x M k1 k2| / pc.Z 1 /
        ((pc.xN : ℝ) * pc.base.Mset.card * (pc.K : ℝ) ^ 2) ≤ C2 * X ^ (-c2) := by
    intro uu huu y hy
    rw [Ctx.ubox, Fintype.mem_piFinset] at huu
    refine Hs ν hνs K hK (fun h _ _ _ => (uu h : ℤ)) (fun _ _ _ => (y : ℤ))
      (fun h _ _ _ => ?_) (fun _ _ _ => ?_)
    · have h1 : ((uu h : ℤ) : ℝ) ≤ pc.base.R h := by
        have := Finset.mem_range.1 (huu h)
        exact_mod_cast this.le
      rw [abs_of_nonneg (by positivity)]
      exact h1.trans (hRb h)
    · have h1 : ((y : ℤ) : ℝ) ≤ pc.base.Y := by exact_mod_cast hy.le
      rw [abs_of_nonneg (by positivity)]
      exact h1.trans (hRb _)
  have hmass := (Hm ν hνm K hK).2
  -- the lower edge is at distance `≥ εν` below the top
  have hHν : (bands ν K).H ≤ Hmax := hHb ν hν1 hνCP K hK
  have hwd : ε * ν ≤ pc.base.wd (pc.H - 1) := by
    show χ * χ ^ (2 * Hmax) * η1 * ν ≤ χ * (χ ^ (2 * ((bands ν K).H - 1)) * η1) * ν
    have : χ ^ (2 * Hmax) ≤ χ ^ (2 * ((bands ν K).H - 1)) :=
      pow_le_pow_of_le_one hχ.le hχ1 (by omega)
    have hνr : (0 : ℝ) ≤ ν := by positivity
    have := mul_le_mul_of_nonneg_left this hχ.le
    have := mul_le_mul_of_nonneg_right this hη1.le
    have := mul_le_mul_of_nonneg_right this hνr
    nlinarith
  have hl1' : (ν : ℝ) ≤ l := by
    have : (0 : ℝ) ≤ ν := by positivity
    linarith
  obtain ⟨ht0, -⟩ := tv_bounds hb (by omega) hK1 hK.2
  have htop := claimP_guard_top b ν K l CP P.natDegree hb (by omega) hK1 ε ht0 (by
    have h2 : (l : ℝ) + pc.base.wd (pc.H - 1) ≤ pc.top := hl2
    have h3 : (pc.top : ℝ) = (⌈(P.natDegree : ℝ) * (1 + tv b ν K) * ν⌉₊ : ℝ) + CP := by
      show ((topP P.natDegree ν (tv b ν K) CP : ℕ) : ℝ) = _
      unfold topP; push_cast; ring
    linarith)
  have hθ0 : (0 : ℝ) ≤ X ^ (-c4) := by positivity
  have hbox := Hg ν hνg K hK.1 l hl1' (by
    have : (b : ℝ) ^ (CP + 1) * ((b : ℝ) ^ ν) ^ P.natDegree * (K : ℝ) ^ P.natDegree =
      (b : ℝ) ^ (CP + 1) * ((b : ℝ) ^ ν) ^ P.natDegree * (K : ℝ) ^ P.natDegree := rfl
    exact htop) (X ^ (-c4)) hθ0
  have hkc : pc.kbox.card = K := by
    show (Finset.Ico K (2 * K)).card = K
    simp; omega
  have hred : ∀ f : ℕ → ℝ, ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, f (kOf k1 k2 ii) =
      K * ∑ k ∈ pc.kbox, f k := by
    intro f
    cases ii
    · simp only [kOf, Bool.false_eq_true, if_false, Finset.sum_const, hkc, nsmul_eq_mul]
      rw [Finset.mul_sum]
    · simp only [kOf, if_true]
      rw [Finset.sum_const, hkc, nsmul_eq_mul]
  have hxN : (pc.xN : ℝ) = 4 * b * X := by
    show ((4 * b * b ^ ν : ℕ) : ℝ) = _
    push_cast; rfl
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK1
  have hcount : ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, (((range pc.xN).filter (fun n : ℕ =>
      dist1 ((((Pk pc.P (kOf k1 k2 ii)).eval (n : ℤ) : ℤ) : ℝ) / (pc.b : ℝ) ^ l) ≤ X ^ (-c4))).card : ℝ) *
        ((pc.xN : ℝ) * (pc.K : ℝ) ^ 2)⁻¹ ≤ 2 * X ^ (-c4) + Cg * X ^ (-τ) := by
    rw [hred (fun k => (((range pc.xN).filter (fun n : ℕ =>
      dist1 ((((Pk pc.P k).eval (n : ℤ) : ℤ) : ℝ) / (pc.b : ℝ) ^ l) ≤ X ^ (-c4))).card : ℝ) *
        ((pc.xN : ℝ) * (pc.K : ℝ) ^ 2)⁻¹), ← Finset.sum_mul]
    have hb' : ∑ k ∈ pc.kbox, (((range pc.xN).filter (fun n : ℕ =>
      dist1 ((((Pk pc.P k).eval (n : ℤ) : ℤ) : ℝ) / (pc.b : ℝ) ^ l) ≤ X ^ (-c4))).card : ℝ)
        ≤ K * (4 * b * X) * (2 * X ^ (-c4) + Cg * X ^ (-τ)) := hbox
    have hKK : (pc.K : ℝ) = K := rfl
    have key : ∀ S A : ℝ, S ≤ K * (4 * b * X) * A →
        (K : ℝ) * (S * ((4 * b * X) * (K : ℝ) ^ 2)⁻¹) ≤ A := by
      intro S A h
      have hN : (0 : ℝ) < 4 * b * X := by positivity
      have e : (K : ℝ) * (S * ((4 * b * X) * (K : ℝ) ^ 2)⁻¹) = S / ((4 * b * X) * K) := by
        field_simp
      rw [e, div_le_iff₀ (by positivity)]
      calc S ≤ K * (4 * b * X) * A := h
        _ = A * ((4 * b * X) * K) := by ring
    rw [hxN, hKK]
    exact key _ _ hb'
  have hmain := claimP_guard_main pc ii l (X ^ (-c4)) (Cm * X ^ (-cm)) (C2 * X ^ (-c2))
    (2 * X ^ (-c4) + Cg * X ^ (-τ)) hmass hstab hcount (by positivity)
  refine le_trans hmain ?_
  have hpow : ∀ a : ℝ, c ≤ a → X ^ (-a) ≤ X ^ (-c) := fun a ha =>
    Real.rpow_le_rpow_of_exponent_le hX1 (neg_le_neg ha)
  have e1 := hpow c4 (le_trans (min_le_left _ _) (min_le_left _ _))
  have e2 := hpow τ (le_trans (min_le_left _ _) (min_le_right _ _))
  have e3 := hpow cm (le_trans (min_le_right _ _) (min_le_left _ _))
  have e4 := hpow c2 (le_trans (min_le_right _ _) (min_le_right _ _))
  have f2 := mul_le_mul_of_nonneg_left e2 hCg
  have f3 := mul_le_mul_of_nonneg_left e3 hCm
  have f4 := mul_le_mul_of_nonneg_left e4 hC2
  nlinarith

end

end H4.IntP
