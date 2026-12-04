import DigitSums.D2Explicit2

/-!
# D2 §"Every cube-free case": the margins of `pv-lem:e48-margins`, levels `16 ≤ ℓ ≤ 10^8`

Paper: `papers/D2-squarefree/two_summands_elementary.tex`, Subsection `pv-sec:e48-cubefree`,
Lemma `pv-lem:e48-margins` (computer-assisted).  The margins are

* `m₃(ℓ,P)  = min(A/8 − (5/4)τ₃(P), A/5 − 2τ₃(P)) − ∑_{3≤p≤P} e_{p³}(ℓ) − t₃(ℓ)`,
* `m₃¹(ℓ,P) = A − 2τ₃(P) − ∑_{3≤p≤P} e_{p³}(ℓ) − t₃(ℓ)`,

with `a_ℓ = 2^{-ℓ} C(ℓ,⌈ℓ/2⌉)` (`gammaE ℓ`), `σ₃(P) = ∑_{3≤p≤P} p^{-3}`, `τ₃(P) = ∑_{p>P} p^{-3}`,
`A = a_ℓ (1 − 2σ₃(P))`, `t₃(ℓ) = 2.0801·2^{-2ℓ/3} + 2^{-ℓ}`.

The paper decides these margins for `16 ≤ ℓ ≤ 6000` by an integer-arithmetic program and treats
`6000 ≤ ℓ ≤ 10^8` by a separate analytic estimate.  Here both ranges are Lean-checked (kernel),
from:

* `a_ℓ`: the exact inequality `(⌈ℓ/2⌉ + 1/4) a_ℓ² ≥ (33/4)(12870/2^16)²` for `ℓ ≥ 15`
  (`gamma_sq_lower`, a monotone-quantity argument anchored at `ℓ = 16`; no numerics);
* `σ₃(P)`: exact rationals; `τ₃(P) = τ₃(2) − σ₃(P)` with `τ₃(2) ≤ U` proved
  (`tau3_two_le`, a kernel-checked sum of `⌈10^{15}/n³⌉` over `n ≤ 1500` prime to `30030`, plus
  a tail bound);
* `t₃(ℓ)`: proved monotone bound;
* `e_{p³}(ℓ)`: **hypotheses**, exactly the two kinds of admissible values the paper's program uses:
  - `OrbitHyp`: `e_{p³}(ℓ) ≤ 2 V_w^{⌊ℓ/B⌋}`, `B = ⌈log₂ p³⌉ + w − 1`, for `w ∈ {4,6,8,10,12}` and the
    paper's stated `V_w` (Lemma `lem:e42-orbit`(a) + `cor:e46-classes`; not formalized);
  - `PairHyp`: the certified pair bounds of `cor:e46-classes` for `p = 3,5,7` at the levels `ℓ₀`
    listed in `pairTab`, each rounded *up* to three significant digits, admissible at every
    `ℓ ≥ ℓ₀` (remark after `lem:e46-block`); the admissibility (`lem:e46-cells` and the
    outward-rounded cell computation) is not formalized.

The decision is by blocks `[ℓ₁, ℓ₂]` with one prime `P` per block: on a block, `a_ℓ` is bounded
below by its value bound at `ℓ₂`, and the `e`'s and `t₃` by their bounds at `ℓ₁`.  A Boolean checker
in exact `ℚ` arithmetic (`check3`, `check31`) is proved sound (`check3_sound`, `check31_sound`) and
evaluated by the kernel (`decide`).
-/

open Finset

namespace DigitSums
namespace D2Margins

open DigitSums.D2Explicit DigitSums.D2Explicit2

/-! ### Definitions (paper notation) -/

/-- `σ₃(P) = ∑_{3 ≤ p ≤ P} p^{-3}` (primes). -/
noncomputable def sigma3 (P : ℕ) : ℝ := ∑ p ∈ oddPrimesLe P, 1 / (p : ℝ) ^ 3

/-- `τ₃(P) = ∑_{p > P} p^{-3}` (primes; a `tsum`, summable by `summable_tau3`). -/
noncomputable def tau3 (P : ℕ) : ℝ :=
  ∑' p : ℕ, if p.Prime ∧ P < p then 1 / (p : ℝ) ^ 3 else 0

/-- `t₃(ℓ) = 2.0801 · 2^{-2ℓ/3} + 2^{-ℓ}` (real powers). -/
noncomputable def t3 (ℓ : ℕ) : ℝ :=
  20801 / 10000 * (2 : ℝ) ^ (-(2 * (ℓ : ℝ) / 3)) + (2 : ℝ) ^ (-(ℓ : ℝ))

/-- `m₃(ℓ, P)`; `ep p` stands for `e_{p³}(ℓ)`. -/
noncomputable def m3 (ℓ P : ℕ) (ep : ℕ → ℝ) : ℝ :=
  min (gammaE ℓ * (1 - 2 * sigma3 P) / 8 - 5 / 4 * tau3 P)
      (gammaE ℓ * (1 - 2 * sigma3 P) / 5 - 2 * tau3 P)
    - ∑ p ∈ oddPrimesLe P, ep p - t3 ℓ

/-- `m₃¹(ℓ, P)`; `ep p` stands for `e_{p³}(ℓ)`. -/
noncomputable def m31 (ℓ P : ℕ) (ep : ℕ → ℝ) : ℝ :=
  gammaE ℓ * (1 - 2 * sigma3 P) - 2 * tau3 P - ∑ p ∈ oddPrimesLe P, ep p - t3 ℓ

/-- The paper's stated constants `V_4 = 0.9675`, `V_6 = 0.8946`, `V_8 = 0.8505`, `V_10 = 0.8178`,
`V_12 = 0.7981` of `lem:window` (as rationals; `1` for other `w`, never used). -/
def VwQ (w : ℕ) : ℚ :=
  if w = 4 then 9675 / 10000 else if w = 6 then 8946 / 10000 else if w = 8 then 8505 / 10000
  else if w = 10 then 8178 / 10000 else if w = 12 then 7981 / 10000 else 1

/-- The window widths. -/
def wSet : Finset ℕ := {4, 6, 8, 10, 12}

/-- **Hypothesis (orbit bound).** `e_{p³}(ℓ) ≤ 2 V_w^{⌊ℓ/B⌋}` with `B = ⌈log₂ p³⌉ + w − 1`, for every
odd prime `p ≤ 211` and every `w ∈ {4,6,8,10,12}`.  Paper: "By Lemma `lem:e42-orbit`(a) one may take
`e_q(ℓ) = 2 min_w V_w^{⌊ℓ/B⌋}`, `B = ⌈log₂ q⌉ + w − 1`" (Subsection `pv-sec:e48-cubefree`), with
`q = p³`.  Not formalized (it rests on `lem:window`). -/
def OrbitHyp (ℓ : ℕ) (ep : ℕ → ℝ) : Prop :=
  ∀ p ∈ oddPrimesLe 211, ∀ w ∈ wSet,
    ep p ≤ 2 * ((VwQ w : ℚ) : ℝ) ^ (ℓ / (Nat.clog 2 (p ^ 3) + w - 1))


/-! ### The lower bound for `a_ℓ` -/

/-- `g k = C(2k,k)/4^k`. -/
noncomputable def gC (k : ℕ) : ℝ := (Nat.centralBinom k : ℝ) / 4 ^ k

theorem gammaE_even (k : ℕ) : gammaE (2 * k) = gC k := by
  rw [gammaE, gammaNum, gC, show (2 * k + 1) / 2 = k by omega, ← Nat.centralBinom_eq_two_mul_choose,
    pow_mul]
  norm_num

theorem gammaE_odd (k : ℕ) : gammaE (2 * k + 1) = gC (k + 1) := by
  have h : Nat.centralBinom (k + 1) = 2 * (2 * k + 1).choose (k + 1) := by
    rw [Nat.centralBinom_eq_two_mul_choose, show 2 * (k + 1) = (2 * k + 1) + 1 by ring,
      Nat.choose_succ_succ, ← Nat.choose_symm_half]
    ring
  rw [gammaE, gammaNum, gC, show (2 * k + 1 + 1) / 2 = k + 1 by omega, h]
  push_cast
  rw [pow_succ, pow_succ, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
  field_simp

theorem gC_succ (k : ℕ) : gC (k + 1) = gC k * ((2 * k + 1) / (2 * k + 2)) := by
  have h := Nat.succ_mul_centralBinom_succ k
  have h' : ((k : ℝ) + 1) * (Nat.centralBinom (k + 1) : ℝ) =
      2 * (2 * k + 1) * (Nat.centralBinom k : ℝ) := by exact_mod_cast h
  have hc : (Nat.centralBinom (k + 1) : ℝ) = 2 * (2 * k + 1) * Nat.centralBinom k / (k + 1) := by
    field_simp; linarith
  rw [gC, gC, hc, pow_succ]
  field_simp
  ring

/-- The anchor constant `F = (33/4)(12870/2^16)² = (8 + 1/4) a_16²`. -/
def FcQ : ℚ := 33 / 4 * 12870 ^ 2 / 2 ^ 32

theorem gC_sq_lower (k : ℕ) (hk : 8 ≤ k) : ((FcQ : ℚ) : ℝ) ≤ ((k : ℝ) + 1 / 4) * gC k ^ 2 := by
  induction k, hk using Nat.le_induction with
  | base =>
    have : Nat.centralBinom 8 = 12870 := by decide
    rw [gC, this, FcQ]; push_cast; norm_num
  | succ k hk ih =>
    rw [gC_succ]
    have hk' : (8 : ℝ) ≤ k := by exact_mod_cast hk
    have hg : 0 ≤ gC k ^ 2 := sq_nonneg _
    have key : ((k : ℝ) + 1 / 4) ≤ ((k + 1 : ℕ) + 1 / 4) * ((2 * k + 1) / (2 * k + 2)) ^ 2 := by
      push_cast
      rw [div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity)]
      nlinarith
    calc ((FcQ : ℚ) : ℝ) ≤ ((k : ℝ) + 1 / 4) * gC k ^ 2 := ih
      _ ≤ (((k + 1 : ℕ) : ℝ) + 1 / 4) * ((2 * k + 1) / (2 * k + 2)) ^ 2 * gC k ^ 2 :=
          mul_le_mul_of_nonneg_right key hg
      _ = _ := by ring

/-- **`(⌈ℓ/2⌉ + 1/4) a_ℓ² ≥ F`** for `ℓ ≥ 15`. -/
theorem gamma_sq_lower (ℓ : ℕ) (hℓ : 15 ≤ ℓ) :
    ((FcQ : ℚ) : ℝ) ≤ ((((ℓ + 1) / 2 : ℕ) : ℝ) + 1 / 4) * gammaE ℓ ^ 2 := by
  rcases Nat.even_or_odd' ℓ with ⟨k, rfl | rfl⟩
  · rw [gammaE_even, show (2 * k + 1) / 2 = k by omega]
    exact gC_sq_lower k (by omega)
  · rw [gammaE_odd, show (2 * k + 1 + 1) / 2 = k + 1 by omega]
    exact gC_sq_lower (k + 1) (by omega)

theorem gammaE_nonneg (ℓ : ℕ) : 0 ≤ gammaE ℓ := by
  rw [gammaE]; positivity

/-! ### `t₃` -/

theorem two_rpow_neg_nat (n : ℕ) : (2 : ℝ) ^ (-(n : ℝ)) = 1 / 2 ^ n := by
  rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div]

theorem t3_le {l1 ℓ : ℕ} (h : l1 ≤ ℓ) :
    t3 ℓ ≤ ((20801 / 10000 / 4 ^ (l1 / 3) + 1 / 2 ^ l1 : ℚ) : ℝ) := by
  have e1 : (2 : ℝ) ^ (-(2 * (ℓ : ℝ) / 3)) ≤ (2 : ℝ) ^ (-((2 * (l1 / 3) : ℕ) : ℝ)) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have : 3 * (l1 / 3) ≤ ℓ := by omega
    have : (3 : ℝ) * ((l1 / 3 : ℕ) : ℝ) ≤ ℓ := by exact_mod_cast this
    push_cast
    linarith
  have e2 : (2 : ℝ) ^ (-(ℓ : ℝ)) ≤ (2 : ℝ) ^ (-(l1 : ℝ)) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have : (l1 : ℝ) ≤ ℓ := by exact_mod_cast h
    linarith
  rw [two_rpow_neg_nat] at e1
  rw [two_rpow_neg_nat, two_rpow_neg_nat] at e2
  rw [pow_mul] at e1
  unfold t3
  push_cast
  norm_num at e1 ⊢
  have : (20801 : ℝ) / 10000 * 2 ^ (-(2 * (ℓ : ℝ) / 3)) ≤ 20801 / 10000 * ((4 : ℝ) ^ (l1 / 3))⁻¹ := by
    gcongr
  calc _ ≤ 20801 / 10000 * ((4 : ℝ) ^ (l1 / 3))⁻¹ + ((2 : ℝ) ^ l1)⁻¹ := add_le_add this (by simpa [one_div] using e2)
    _ = _ := by ring

/-! ### `σ₃` and `τ₃` -/

theorem summable_tau3 (P : ℕ) :
    Summable (fun p : ℕ => if p.Prime ∧ P < p then 1 / (p : ℝ) ^ 3 else 0) := by
  refine Summable.of_nonneg_of_le (fun p => by split_ifs <;> positivity) (fun p => ?_)
    (Real.summable_one_div_nat_pow.2 (by norm_num : 1 < 3))
  split_ifs <;> simp

/-- `σ₃(P) + τ₃(P) = τ₃(2)` for `P ≥ 2`. -/
theorem sigma3_add_tau3 (P : ℕ) (hP : 2 ≤ P) : sigma3 P + tau3 P = tau3 2 := by
  have hfin : (fun p : ℕ => if p ∈ oddPrimesLe P then 1 / (p : ℝ) ^ 3 else 0) =
      fun p => if p ∈ oddPrimesLe P then 1 / (p : ℝ) ^ 3 else 0 := rfl
  have hs : Summable (fun p : ℕ => if p ∈ oddPrimesLe P then 1 / (p : ℝ) ^ 3 else 0) :=
    summable_of_ne_finset_zero (s := oddPrimesLe P) (fun p hp => by simp [hp])
  have hσ : sigma3 P = ∑' p : ℕ, if p ∈ oddPrimesLe P then 1 / (p : ℝ) ^ 3 else 0 := by
    rw [tsum_eq_sum (s := oddPrimesLe P) (fun p hp => by simp [hp]), sigma3]
    exact sum_congr rfl (fun p hp => by simp [hp])
  rw [hσ, tau3, tau3, ← hs.tsum_add (summable_tau3 P)]
  congr 1
  ext p
  simp only [oddPrimesLe, mem_filter, mem_Icc]
  by_cases hp : p.Prime
  · by_cases h1 : p ≤ P
    · by_cases h2 : 3 ≤ p
      · simp [hp, h1, h2, show 2 < p by omega, show ¬ P < p by omega]
      · have : p = 2 := by have := hp.two_le; omega
        subst this; simp [show ¬ P < 2 by omega]
    · simp [hp, h1, show 2 < p by omega, show P < p by omega]
  · simp [hp]

/-- `1/n³ ≤ ⌈D/n³⌉/D`. -/
theorem inv_cube_le_ceil (n D : ℕ) (hn : 0 < n) (hD : 0 < D) :
    1 / (n : ℝ) ^ 3 ≤ (((D + n ^ 3 - 1) / n ^ 3 : ℕ) : ℝ) / D := by
  have hm : 0 < n ^ 3 := by positivity
  have h1 := Nat.lt_div_mul_add (a := D + n ^ 3 - 1) hm
  have h2 : D ≤ (D + n ^ 3 - 1) / n ^ 3 * n ^ 3 := by
    generalize (D + n ^ 3 - 1) / n ^ 3 * n ^ 3 = t at h1; omega
  have h2' : (D : ℝ) ≤ (((D + n ^ 3 - 1) / n ^ 3 : ℕ) : ℝ) * (n : ℝ) ^ 3 := by exact_mod_cast h2
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

/-- The filter used for the finite part of `τ₃(2)`: prime to `30030`, or one of `3,5,7,11,13`. -/
def Qf (n : ℕ) : Prop := Nat.Coprime n 30030 ∨ n = 3 ∨ n = 5 ∨ n = 7 ∨ n = 11 ∨ n = 13

instance : DecidablePred Qf := fun n => by unfold Qf; infer_instance

theorem Qf_of_prime (p : ℕ) (hp : p.Prime) (h2 : 2 < p) : Qf p := by
  by_cases h13 : p ≤ 13
  · interval_cases p <;> simp_all [Qf] <;> norm_num at hp
  · left
    rw [Nat.Prime.coprime_iff_not_dvd hp]
    intro h
    rw [show (30030 : ℕ) = 2 * 3 * 5 * 7 * 11 * 13 by norm_num] at h
    simp only [Nat.Prime.dvd_mul hp] at h
    rcases h with (((((h | h) | h) | h) | h) | h) <;> have := Nat.le_of_dvd (by norm_num) h <;> omega

/-- The certified numerator: `∑_{2 < n ≤ 1500, Qf n} ⌈10^{15}/n³⌉`. -/
def NS : ℕ := 49762815379557

set_option maxRecDepth 100000 in
theorem ceil_sum_cube : ∑ n ∈ (Ioc 2 1500).filter Qf, (10 ^ 15 + n ^ 3 - 1) / n ^ 3 ≤ NS := by
  decide +kernel

/-- The rational upper bound `U` for `τ₃(2)`. -/
def UQ : ℚ := (NS : ℚ) / 10 ^ 15 + 1 / 1500 ^ 2

/-- **`τ₃(2) ≤ U`** (rigorous). -/
theorem tau3_two_le : tau3 2 ≤ ((UQ : ℚ) : ℝ) := by
  have hgt : sigmaGt 1500 ≤ 1 / 1500 := by
    have := sigmaGt_le 1500 750 (by norm_num) (fun _ => True) (fun _ _ _ _ => trivial)
    have he : (Ioc 1500 (2 * 750)).filter (fun _ => True) = ∅ := by decide
    rw [he, sum_empty] at this
    norm_num at this ⊢
    exact this
  have hfin : ∑ n ∈ (Ioc 2 1500).filter Qf, 1 / (n : ℝ) ^ 3 ≤ (NS : ℝ) / 10 ^ 15 := by
    calc _ ≤ ∑ n ∈ (Ioc 2 1500).filter Qf,
          (((10 ^ 15 + n ^ 3 - 1) / n ^ 3 : ℕ) : ℝ) / (10 ^ 15 : ℕ) := by
          apply sum_le_sum; intro n hn
          simp only [mem_filter, mem_Ioc] at hn
          exact inv_cube_le_ceil n _ (by omega) (by norm_num)
      _ = ((∑ n ∈ (Ioc 2 1500).filter Qf, (10 ^ 15 + n ^ 3 - 1) / n ^ 3 : ℕ) : ℝ) /
          (10 ^ 15 : ℕ) := by rw [← sum_div]; push_cast; rfl
      _ ≤ (NS : ℝ) / 10 ^ 15 := by
          have h' : ((∑ n ∈ (Ioc 2 1500).filter Qf, (10 ^ 15 + n ^ 3 - 1) / n ^ 3 : ℕ) : ℝ) ≤
              NS := by exact_mod_cast ceil_sum_cube
          push_cast at h' ⊢
          gcongr; norm_num
  unfold tau3
  apply Real.tsum_le_of_sum_le (fun p => by dsimp only; split_ifs <;> positivity)
  intro s
  rw [← sum_filter_add_sum_filter_not s (fun n => n ≤ 1500)]
  have hU : ((UQ : ℚ) : ℝ) = (NS : ℝ) / 10 ^ 15 + 1 / 1500 * (1 / 1500) := by
    rw [UQ]; push_cast; ring
  rw [hU]
  apply add_le_add
  · refine le_trans ?_ hfin
    rw [sum_filter]
    calc ∑ a ∈ s, (if a ≤ 1500 then (if a.Prime ∧ 2 < a then 1 / (a : ℝ) ^ 3 else 0) else 0)
        = ∑ a ∈ s.filter (fun a => a ≤ 1500 ∧ a.Prime ∧ 2 < a), 1 / (a : ℝ) ^ 3 := by
          rw [sum_filter]; apply sum_congr rfl; intro a _
          by_cases h1 : a ≤ 1500 <;> by_cases h2 : a.Prime ∧ 2 < a <;> simp [h1, h2]
      _ ≤ ∑ a ∈ (Ioc 2 1500).filter Qf, 1 / (a : ℝ) ^ 3 := by
          apply sum_le_sum_of_subset_of_nonneg
          · intro a ha
            simp only [mem_filter, mem_Ioc] at ha ⊢
            exact ⟨⟨ha.2.2.2, ha.2.1⟩, Qf_of_prime a ha.2.2.1 ha.2.2.2⟩
          · intro _ _ _; positivity
  · calc ∑ x ∈ s.filter (fun n => ¬ n ≤ 1500), (if x.Prime ∧ 2 < x then 1 / (x : ℝ) ^ 3 else 0)
        ≤ ∑ x ∈ s.filter (fun n => ¬ n ≤ 1500),
            1 / 1500 * (if x.Prime ∧ 1500 < x then 1 / (x : ℝ) ^ 2 else 0) := by
          apply sum_le_sum; intro x hx
          simp only [mem_filter] at hx
          have hx' : (1500 : ℝ) < x := by exact_mod_cast (show 1500 < x by omega)
          by_cases hp : x.Prime
          · rw [if_pos ⟨hp, by omega⟩, if_pos ⟨hp, by omega⟩]
            rw [div_mul_div_comm, one_mul]
            apply one_div_le_one_div_of_le (by positivity)
            rw [pow_succ' (x : ℝ) 2]
            exact mul_le_mul_of_nonneg_right hx'.le (sq_nonneg _)
          · simp [hp]
      _ = 1 / 1500 * ∑ x ∈ s.filter (fun n => ¬ n ≤ 1500),
            (if x.Prime ∧ 1500 < x then 1 / (x : ℝ) ^ 2 else 0) := by rw [mul_sum]
      _ ≤ 1 / 1500 * sigmaGt 1500 := by
          gcongr
          exact (summable_sigmaGt 1500).sum_le_tsum _ (fun p _ => by split_ifs <;> positivity)
      _ ≤ 1 / 1500 * (1 / 1500) := by gcongr

/-! ### The odd primes up to `211` -/

/-- The odd primes `≤ 211`. -/
def primesL : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
  73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173,
  179, 181, 191, 193, 197, 199, 211]

set_option maxRecDepth 20000 in
theorem oddPrimesLe211 : oddPrimesLe 211 = primesL.toFinset := by decide

theorem primesL_nodup : primesL.Nodup := by decide

/-- `{p ∈ primesL : p ≤ P}`. -/
def psL (P : ℕ) : List ℕ := primesL.filter (fun p => decide (p ≤ P))

theorem psL_nodup (P : ℕ) : (psL P).Nodup := primesL_nodup.filter _

theorem mem_primesL {p : ℕ} : p ∈ primesL ↔ p ∈ oddPrimesLe 211 := by
  rw [oddPrimesLe211, List.mem_toFinset]

theorem oddPrimesLe_eq (P : ℕ) (hP : P ≤ 211) : oddPrimesLe P = (psL P).toFinset := by
  ext p
  rw [List.mem_toFinset, psL, List.mem_filter, mem_primesL]
  simp only [oddPrimesLe, mem_filter, mem_Icc, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨⟨h1, by omega⟩, h3⟩, h2⟩
  · rintro ⟨⟨⟨h1, _⟩, h3⟩, h2⟩; exact ⟨⟨h1, h2⟩, h3⟩

theorem sum_oddPrimesLe (P : ℕ) (hP : P ≤ 211) (f : ℕ → ℝ) :
    ∑ p ∈ oddPrimesLe P, f p = ((psL P).map f).sum := by
  rw [oddPrimesLe_eq P hP, List.sum_toFinset _ (psL_nodup P)]

/-! ### The certified pair bounds and the hypotheses -/

/-- Certified pair bounds `(p, ℓ₀, v)`: `v` is the outward-rounded pair bound of `cor:e46-classes`
for `q = p³` at level `ℓ₀` (`scripts/verify-T003R/pair/pair_<p>_b<b>_o<o>.out`, second hex column, the
least over the block lengths and offsets at that `ℓ₀`), rounded **up** to three significant digits.
Only the entries used below are listed. -/
def pairTab : List (ℕ × ℕ × ℚ) := [(3, 16, 323 / 10 ^ 4), (3, 27, 333 / 10 ^ 5), (3, 28, 278 / 10 ^ 5), (3, 35, 703 / 10 ^ 6),
  (3, 104, 174 / 10 ^ 10), (5, 27, 381 / 10 ^ 5), (5, 28, 324 / 10 ^ 5), (5, 35, 814 / 10 ^ 6),
  (5, 104, 565 / 10 ^ 10), (7, 28, 308 / 10 ^ 5), (7, 35, 748 / 10 ^ 6), (7, 104, 328 / 10 ^ 10)]

/-- **Hypothesis (pair bounds).** Each certified pair value of `pairTab` at level `ℓ₀` bounds
`e_{p³}(ℓ)` for `ℓ ≥ ℓ₀` (paper: "a value admissible at `ℓ` is admissible at every `ℓ' ≥ ℓ`";
the values are those of the outward-rounded program of `lem:e46-margins` with `q = p³`; their
admissibility is not formalized). -/
def PairHyp (ℓ : ℕ) (ep : ℕ → ℝ) : Prop :=
  ∀ x ∈ pairTab, x.2.1 ≤ ℓ → ep x.1 ≤ ((x.2.2 : ℚ) : ℝ)

/-! ### The checker -/

/-- A block `[l1, l2]` decided with the prime `P`, the window `w` for the orbit bounds, and the
exponent cap `cap` (the orbit bound is used with exponent `min(⌊l1/B⌋, cap)`, a weaker bound). -/
structure Blk where
  l1 : ℕ
  l2 : ℕ
  P : ℕ
  w : ℕ
  cap : ℕ

def orbQ (b : Blk) (p : ℕ) : ℚ := 2 * VwQ b.w ^ min (b.l1 / (Nat.clog 2 (p ^ 3) + b.w - 1)) b.cap

def stepQ (l1 p : ℕ) (acc : ℚ) (x : ℕ × ℕ × ℚ) : ℚ :=
  if x.1 = p ∧ x.2.1 ≤ l1 then min acc x.2.2 else acc

/-- The bound for `e_{p³}(ℓ)` used on block `b`. -/
def eQ (b : Blk) (p : ℕ) : ℚ := pairTab.foldl (stepQ b.l1 p) (orbQ b p)

def sigQ (P : ℕ) : ℚ := ((psL P).map fun p : ℕ => (1 : ℚ) / (p : ℚ) ^ 3).sum

def SQ (b : Blk) : ℚ := ((psL b.P).map (eQ b)).sum

def tQ (l1 : ℕ) : ℚ := 20801 / 10000 / 4 ^ (l1 / 3) + 1 / 2 ^ l1

def kQ (b : Blk) : ℚ := (((b.l2 + 1) / 2 : ℕ) : ℚ) + 1 / 4

def brOK (b : Blk) (K R : ℚ) : Bool := decide (0 < K) && decide (R ^ 2 * kQ b < K ^ 2 * FcQ)

def baseOK (b : Blk) : Bool := decide (b.w ∈ wSet) && decide (15 ≤ b.l1) && decide (b.P ∈ primesL)

/-- The check for `m₃ > c a_ℓ` on block `b` (both branches of the minimum). -/
def check3 (c : ℚ) (b : Blk) : Bool :=
  baseOK b && brOK b ((1 - 2 * sigQ b.P) / 8 - c) (5 / 4 * (UQ - sigQ b.P) + SQ b + tQ (min b.l1 3000)) &&
    brOK b ((1 - 2 * sigQ b.P) / 5 - c) (2 * (UQ - sigQ b.P) + SQ b + tQ (min b.l1 3000))

/-- The check for `m₃¹ > c a_ℓ` on block `b`. -/
def check31 (c : ℚ) (b : Blk) : Bool :=
  baseOK b && brOK b ((1 - 2 * sigQ b.P) - c) (2 * (UQ - sigQ b.P) + SQ b + tQ (min b.l1 3000))

/-! ### Soundness of the checker -/

theorem VwQ_nonneg (w : ℕ) : 0 ≤ VwQ w := by unfold VwQ; split_ifs <;> norm_num
theorem VwQ_le_one (w : ℕ) : VwQ w ≤ 1 := by unfold VwQ; split_ifs <;> norm_num

theorem foldl_step_ge (l1 ℓ : ℕ) (hl : l1 ≤ ℓ) (ep : ℕ → ℝ) (hP : PairHyp ℓ ep) (p : ℕ) :
    ∀ (L : List (ℕ × ℕ × ℚ)), (∀ x ∈ L, x ∈ pairTab) → ∀ acc : ℚ, ep p ≤ (acc : ℝ) →
      ep p ≤ ((L.foldl (stepQ l1 p) acc : ℚ) : ℝ) := by
  intro L
  induction L with
  | nil => intro _ acc h; simpa using h
  | cons x L ih =>
    intro hL acc h
    rw [List.foldl_cons]
    apply ih (fun y hy => hL y (List.mem_cons_of_mem _ hy))
    unfold stepQ
    split_ifs with hc
    · rw [Rat.cast_min]
      apply le_min h
      have := hP x (hL x (by simp)) (le_trans hc.2 hl)
      rwa [hc.1] at this
    · exact h

theorem ep_le_eQ (b : Blk) (hw : b.w ∈ wSet) (ℓ : ℕ) (hl : b.l1 ≤ ℓ) (ep : ℕ → ℝ)
    (hO : OrbitHyp ℓ ep) (hP : PairHyp ℓ ep) (p : ℕ) (hp : p ∈ oddPrimesLe 211) :
    ep p ≤ ((eQ b p : ℚ) : ℝ) := by
  apply foldl_step_ge b.l1 ℓ hl ep hP p pairTab (fun x hx => hx)
  refine le_trans (hO p hp b.w hw) ?_
  unfold orbQ
  push_cast
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact pow_le_pow_of_le_one (by exact_mod_cast VwQ_nonneg _) (by exact_mod_cast VwQ_le_one _)
    (le_trans (min_le_left _ _) (Nat.div_le_div_right hl))

theorem sum_ep_le (b : Blk) (hw : b.w ∈ wSet) (hP211 : b.P ≤ 211) (ℓ : ℕ) (hl : b.l1 ≤ ℓ)
    (ep : ℕ → ℝ) (hO : OrbitHyp ℓ ep) (hP : PairHyp ℓ ep) :
    ∑ p ∈ oddPrimesLe b.P, ep p ≤ ((SQ b : ℚ) : ℝ) := by
  rw [sum_oddPrimesLe b.P hP211, SQ, Rat.cast_list_sum, List.map_map]
  apply List.sum_le_sum
  intro p hp
  apply ep_le_eQ b hw ℓ hl ep hO hP p
  rw [← mem_primesL]
  exact (List.mem_filter.1 hp).1

theorem sigma3_eq (P : ℕ) (hP : P ≤ 211) : sigma3 P = ((sigQ P : ℚ) : ℝ) := by
  rw [sigma3, sum_oddPrimesLe P hP, sigQ, Rat.cast_list_sum, List.map_map]
  congr 1
  apply List.map_congr_left
  intro p _
  simp

theorem tau3_le (P : ℕ) (hP : P ≤ 211) (hP2 : 2 ≤ P) :
    tau3 P ≤ ((UQ - sigQ P : ℚ) : ℝ) := by
  have h := sigma3_add_tau3 P hP2
  rw [sigma3_eq P hP] at h
  have := tau3_two_le
  push_cast
  linarith

/-- The final algebra: from `a ≥ 0`, `F ≤ k a²`, `K > 0`, `R ≤ R'` and `R'² k < K² F`, get `R < aK`. -/
theorem key_ineq (a K R R' k F : ℝ) (ha : 0 ≤ a) (hk : 0 < k) (hF : F ≤ k * a ^ 2) (hK : 0 < K)
    (hR : R ≤ R') (h : R' ^ 2 * k < K ^ 2 * F) : R < a * K := by
  suffices R' < a * K by linarith
  rcases lt_or_ge R' (a * K) with hc | hc
  · exact hc
  exfalso
  have h0 : 0 ≤ a * K := mul_nonneg ha hK.le
  have h1 : (a * K) ^ 2 ≤ R' ^ 2 := pow_le_pow_left₀ h0 hc 2
  have h2 : K ^ 2 * F ≤ K ^ 2 * (k * a ^ 2) := mul_le_mul_of_nonneg_left hF (sq_nonneg K)
  have h3 : k * (a * K) ^ 2 ≤ k * R' ^ 2 := mul_le_mul_of_nonneg_left h1 hk.le
  nlinarith

/-- Common facts on a block that passed `baseOK`. -/
theorem block_facts (b : Blk) (hb : baseOK b = true) (ℓ : ℕ) (h1 : b.l1 ≤ ℓ) (h2 : ℓ ≤ b.l2) :
    b.w ∈ wSet ∧ b.P ≤ 211 ∧ 2 ≤ b.P ∧ b.P ∈ oddPrimesLe 211 ∧ 0 ≤ gammaE ℓ ∧
      0 < ((kQ b : ℚ) : ℝ) ∧ ((FcQ : ℚ) : ℝ) ≤ ((kQ b : ℚ) : ℝ) * gammaE ℓ ^ 2 := by
  unfold baseOK at hb
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
  obtain ⟨⟨hw, hl1⟩, hPm⟩ := hb
  have hPo := mem_primesL.1 hPm
  have hP' := hPo
  simp only [oddPrimesLe, mem_filter, mem_Icc] at hP'
  refine ⟨hw, hP'.1.2, by omega, hPo, gammaE_nonneg ℓ, by rw [kQ]; positivity, ?_⟩
  refine le_trans (gamma_sq_lower ℓ (by omega)) ?_
  rw [kQ]; push_cast
  gcongr

/-- **Soundness of `check3`.** -/
theorem check3_sound (c : ℚ) (b : Blk) (hb : check3 c b = true) (ℓ : ℕ) (h1 : b.l1 ≤ ℓ)
    (h2 : ℓ ≤ b.l2) (ep : ℕ → ℝ) (hO : OrbitHyp ℓ ep) (hP : PairHyp ℓ ep) :
    (c : ℝ) * gammaE ℓ < m3 ℓ b.P ep := by
  simp only [check3, brOK, Bool.and_eq_true, decide_eq_true_eq] at hb
  obtain ⟨⟨hbase, hK1, hR1⟩, hK2, hR2⟩ := hb
  obtain ⟨hw, hP211, hP2, -, ha, hk, hF⟩ := block_facts b hbase ℓ h1 h2
  have hσ := sigma3_eq b.P hP211
  have hτ := tau3_le b.P hP211 hP2
  have hS := sum_ep_le b hw hP211 ℓ h1 ep hO hP
  have ht : t3 ℓ ≤ ((tQ (min b.l1 3000) : ℚ) : ℝ) := t3_le (le_trans (min_le_left _ _) h1)
  have hK1' : (0 : ℝ) < (((1 - 2 * sigQ b.P) / 8 - c : ℚ) : ℝ) := by exact_mod_cast hK1
  have hK2' : (0 : ℝ) < (((1 - 2 * sigQ b.P) / 5 - c : ℚ) : ℝ) := by exact_mod_cast hK2
  have hR1' : ((5 / 4 * (UQ - sigQ b.P) + SQ b + tQ (min b.l1 3000) : ℚ) : ℝ) ^ 2 * ((kQ b : ℚ) : ℝ) <
      (((1 - 2 * sigQ b.P) / 8 - c : ℚ) : ℝ) ^ 2 * ((FcQ : ℚ) : ℝ) := by exact_mod_cast hR1
  have hR2' : ((2 * (UQ - sigQ b.P) + SQ b + tQ (min b.l1 3000) : ℚ) : ℝ) ^ 2 * ((kQ b : ℚ) : ℝ) <
      (((1 - 2 * sigQ b.P) / 5 - c : ℚ) : ℝ) ^ 2 * ((FcQ : ℚ) : ℝ) := by exact_mod_cast hR2
  have b1 := key_ineq (gammaE ℓ) _ (5 / 4 * tau3 b.P + ∑ p ∈ oddPrimesLe b.P, ep p + t3 ℓ) _ _ _
    ha hk hF hK1' (by push_cast at hτ ⊢; linarith) hR1'
  have b2 := key_ineq (gammaE ℓ) _ (2 * tau3 b.P + ∑ p ∈ oddPrimesLe b.P, ep p + t3 ℓ) _ _ _
    ha hk hF hK2' (by push_cast at hτ ⊢; linarith) hR2'
  push_cast at b1 b2
  unfold m3
  rw [hσ]
  rcases min_cases (gammaE ℓ * (1 - 2 * ((sigQ b.P : ℚ) : ℝ)) / 8 - 5 / 4 * tau3 b.P)
      (gammaE ℓ * (1 - 2 * ((sigQ b.P : ℚ) : ℝ)) / 5 - 2 * tau3 b.P) with ⟨hm, _⟩ | ⟨hm, _⟩ <;>
    rw [hm] <;> nlinarith

/-- **Soundness of `check31`.** -/
theorem check31_sound (c : ℚ) (b : Blk) (hb : check31 c b = true) (ℓ : ℕ) (h1 : b.l1 ≤ ℓ)
    (h2 : ℓ ≤ b.l2) (ep : ℕ → ℝ) (hO : OrbitHyp ℓ ep) (hP : PairHyp ℓ ep) :
    (c : ℝ) * gammaE ℓ < m31 ℓ b.P ep := by
  simp only [check31, brOK, Bool.and_eq_true, decide_eq_true_eq] at hb
  obtain ⟨hbase, hK1, hR1⟩ := hb
  obtain ⟨hw, hP211, hP2, -, ha, hk, hF⟩ := block_facts b hbase ℓ h1 h2
  have hσ := sigma3_eq b.P hP211
  have hτ := tau3_le b.P hP211 hP2
  have hS := sum_ep_le b hw hP211 ℓ h1 ep hO hP
  have ht : t3 ℓ ≤ ((tQ (min b.l1 3000) : ℚ) : ℝ) := t3_le (le_trans (min_le_left _ _) h1)
  have hK1' : (0 : ℝ) < (((1 - 2 * sigQ b.P) - c : ℚ) : ℝ) := by exact_mod_cast hK1
  have hR1' : ((2 * (UQ - sigQ b.P) + SQ b + tQ (min b.l1 3000) : ℚ) : ℝ) ^ 2 * ((kQ b : ℚ) : ℝ) <
      (((1 - 2 * sigQ b.P) - c : ℚ) : ℝ) ^ 2 * ((FcQ : ℚ) : ℝ) := by exact_mod_cast hR1
  have b1 := key_ineq (gammaE ℓ) _ (2 * tau3 b.P + ∑ p ∈ oddPrimesLe b.P, ep p + t3 ℓ) _ _ _
    ha hk hF hK1' (by push_cast at hτ ⊢; linarith) hR1'
  push_cast at b1
  unfold m31
  rw [hσ]
  nlinarith

/-! ### Covering -/

def covers : List Blk → ℕ → ℕ → Bool
  | [], lo, hi => decide (hi < lo)
  | b :: bs, lo, hi => decide (b.l1 ≤ lo) && covers bs (b.l2 + 1) hi

theorem covers_sound : ∀ (bs : List Blk) (lo hi : ℕ), covers bs lo hi = true →
    ∀ ℓ, lo ≤ ℓ → ℓ ≤ hi → ∃ b ∈ bs, b.l1 ≤ ℓ ∧ ℓ ≤ b.l2
  | [], lo, hi, h, ℓ, h1, h2 => by simp [covers] at h; omega
  | b :: bs, lo, hi, h, ℓ, h1, h2 => by
    simp only [covers, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases hl : ℓ ≤ b.l2
    · exact ⟨b, by simp, by omega, hl⟩
    · obtain ⟨b', hb', h'⟩ := covers_sound bs (b.l2 + 1) hi h.2 ℓ (by omega) h2
      exact ⟨b', List.mem_cons_of_mem _ hb', h'⟩

/-! ### The blocks and the kernel checks -/

/-- `m₃(27, 5) > 0`. -/
def block27 : Blk := ⟨27, 27, 5, 4, 1⟩

/-- Blocks for `m₃ > 0.0283 a_ℓ`, `28 ≤ ℓ ≤ 10^8`. -/
def blocksM3 : List Blk :=
  [⟨28, 34, 7, 4, 1⟩, ⟨35, 222, 7, 4, 1⟩, ⟨223, 890, 7, 4, 1⟩, ⟨891, 2390, 13, 12, 40⟩,
   ⟨2391, 88259024, 163, 12, 138⟩, ⟨88259025, 100000000, 137, 6, 180⟩]

/-- Blocks for `m₃¹ > 0.0283 a_ℓ`, `16 ≤ ℓ ≤ 10^8`. -/
def blocksM31 : List Blk :=
  [⟨16, 142, 3, 4, 1⟩, ⟨143, 37210, 7, 4, 1⟩, ⟨37211, 100000000, 59, 6, 134⟩]

-- Kernel evaluation of the exact-rational checker (`decide +kernel`; numbers up to a few thousand
-- digits, e.g. `(7981/10000)^138`).
theorem block27_ok : check3 0 block27 = true := by decide +kernel

theorem blocksM3_ok : blocksM3.all (check3 (283 / 10000)) = true := by decide +kernel

theorem blocksM31_ok : blocksM31.all (check31 (283 / 10000)) = true := by decide +kernel

theorem blocksM3_cover : covers blocksM3 28 (10 ^ 8) = true := by decide

theorem blocksM31_cover : covers blocksM31 16 (10 ^ 8) = true := by decide

theorem baseOK_of_check3 {c : ℚ} {b : Blk} (h : check3 c b = true) : baseOK b = true := by
  simp only [check3, Bool.and_eq_true] at h; exact h.1.1

theorem baseOK_of_check31 {c : ℚ} {b : Blk} (h : check31 c b = true) : baseOK b = true := by
  simp only [check31, Bool.and_eq_true] at h; exact h.1

/-! ### Main theorems -/

/-- **`m₃(27, 5) > 0`.**  Paper: D2 Subsection `pv-sec:e48-cubefree`, proof of Lemma
`pv-lem:e48-margins` ("The least value of `ℓ` with `m₃ > 0` from there on is `27`
(`m₃(27,5) > 3.95·10^{-3}`)").  Covered: positivity of `m₃(27,5)` for every choice of the values
`e_{p³}(27)` obeying the orbit and pair bounds (`OrbitHyp`, `PairHyp`: hypotheses). Not covered:
the numerical value `3.95·10^{-3}` (not used later), the admissibility of the `e_{p³}`. -/
theorem margin27 (ep : ℕ → ℝ) (hO : OrbitHyp 27 ep) (hP : PairHyp 27 ep) : 0 < m3 27 5 ep := by
  have := check3_sound 0 block27 block27_ok 27 le_rfl le_rfl ep hO hP
  simpa [block27] using this

/-- **`pv-lem:e48-margins`, second claim, for `28 ≤ ℓ ≤ 10^8`:** some prime `P ≤ 211` has
`m₃(ℓ, P) > 0.0283 a_ℓ` (the paper states `≥`).  Paper: D2 Subsection `pv-sec:e48-cubefree`,
Lemma `pv-lem:e48-margins` (label `pv-lem:e48-margins`); the paper's program covers
`ℓ ≤ 6000`, its "Tail I" estimate `6000 ≤ ℓ ≤ 10^8`.  Hypotheses: the orbit and pair bounds for
`e_{p³}(ℓ)` (`OrbitHyp`, `PairHyp`).  Not covered: `ℓ > 10^8` (the paper's "Tail II", with `P` the
largest prime `≤ ℓ`), and the admissibility of the `e_{p³}` values. -/
theorem e48_margins_m3 (ℓ : ℕ) (h1 : 28 ≤ ℓ) (h2 : ℓ ≤ 10 ^ 8) (ep : ℕ → ℝ)
    (hO : OrbitHyp ℓ ep) (hP : PairHyp ℓ ep) :
    ∃ P ∈ oddPrimesLe 211, 283 / 10000 * gammaE ℓ < m3 ℓ P ep := by
  obtain ⟨b, hb, hl1, hl2⟩ := covers_sound _ _ _ blocksM3_cover ℓ h1 h2
  have hc := List.all_eq_true.1 blocksM3_ok b hb
  refine ⟨b.P, (block_facts b (baseOK_of_check3 hc) ℓ hl1 hl2).2.2.2.1, ?_⟩
  have := check3_sound _ b hc ℓ hl1 hl2 ep hO hP
  push_cast at this
  exact this

/-- **`pv-lem:e48-margins`, first claim, for `27 ≤ ℓ ≤ 10^8`:** some prime `P ≤ 211` has
`m₃(ℓ, P) > 0`.  Same hypotheses and scope as `e48_margins_m3`. -/
theorem e48_margins_pos (ℓ : ℕ) (h1 : 27 ≤ ℓ) (h2 : ℓ ≤ 10 ^ 8) (ep : ℕ → ℝ)
    (hO : OrbitHyp ℓ ep) (hP : PairHyp ℓ ep) : ∃ P ∈ oddPrimesLe 211, 0 < m3 ℓ P ep := by
  rcases Nat.lt_or_ge ℓ 28 with h | h
  · obtain rfl : ℓ = 27 := by omega
    exact ⟨5, by decide, margin27 ep hO hP⟩
  · obtain ⟨P, hP', hm⟩ := e48_margins_m3 ℓ h h2 ep hO hP
    exact ⟨P, hP', lt_of_le_of_lt (by have := gammaE_nonneg ℓ; positivity) hm⟩

/-- **`pv-lem:e48-margins`, third claim, for `16 ≤ ℓ ≤ 10^8`:** some prime `P ≤ 211` has
`m₃¹(ℓ, P) > 0.0283 a_ℓ` (the paper states `≥`).  Same hypotheses and scope as
`e48_margins_m3`. -/
theorem e48_margins_m31 (ℓ : ℕ) (h1 : 16 ≤ ℓ) (h2 : ℓ ≤ 10 ^ 8) (ep : ℕ → ℝ)
    (hO : OrbitHyp ℓ ep) (hP : PairHyp ℓ ep) :
    ∃ P ∈ oddPrimesLe 211, 283 / 10000 * gammaE ℓ < m31 ℓ P ep := by
  obtain ⟨b, hb, hl1, hl2⟩ := covers_sound _ _ _ blocksM31_cover ℓ h1 h2
  have hc := List.all_eq_true.1 blocksM31_ok b hb
  refine ⟨b.P, (block_facts b (baseOK_of_check31 hc) ℓ hl1 hl2).2.2.2.1, ?_⟩
  have := check31_sound _ b hc ℓ hl1 hl2 ep hO hP
  push_cast at this
  exact this

end D2Margins
end DigitSums

#print axioms DigitSums.D2Margins.margin27
#print axioms DigitSums.D2Margins.e48_margins_m3
#print axioms DigitSums.D2Margins.e48_margins_pos
#print axioms DigitSums.D2Margins.e48_margins_m31
#print axioms DigitSums.D2Margins.tau3_two_le
#print axioms DigitSums.D2Margins.gamma_sq_lower
#print axioms DigitSums.D2Margins.check3_sound
#print axioms DigitSums.D2Margins.check31_sound
