import DigitSums.D5EveryGRH3

/-!
# D5 §13 (end): Peak ½ of the error budget, and Theorem `thm:e2a-every` from [Pra] and [RS]

Paper: `notes/round4-2026-11-25/papers-staging/D5-prime-plus-integer/prime_plus_integer_every_n.tex`,
Section `sec:e2a-grh`. Builds on `D5EveryGRH` (B7), `D5EveryGRH2`, `D5EveryGRH3` (B11 parts 1–2).

Proved here (Lean-checked, statement fidelity not yet refereed):
* Part A, Case 1 (no long run): `amp_bound` (the carry amplitudes of Lemma A′, from the proof of
  `LemmaAprime.Ap_low`), `Osum_eq_Ssum`, `norm_Sodd_case1` (`e_C1,odd`), `norm_Sn_case1`
  (`e_C1,prime`, Proposition B′).
* Part B: `classB_char`, `classB_Wt`, `OsetB_Wt` — the carry-class bounds for two arbitrary
  disjoint blocks in `[1, L)`.
* Part C, Case 2 (a long run): `reset2`, `Del_eq`, `decomp2`, `ign2`, `expansion2`, `exc_bound2`,
  `remainder_bound2`, `gap_FF2`, `cs1_2` — Proposition `prop:e2a-cs1` with `r = 2`.
* Part D: `rel_arith`, `case1_rel`, `peakHalf_rel`, `peakHalfSmall_of_Pra`, and
  `theorem_e2a_every : Pra → RSpsiTheta → TheoremE2aEvery`.
-/

namespace DigitSums.D5EveryGRH4

open Finset Real DigitSums DigitSums.D5EveryGRH2 DigitSums.D5EveryGRH3 ArithmeticFunction

/-! ## Part A: Case 1 (no long run), the odd-integer model through the carry amplitudes of
Lemma A′ -/

/-- The carry amplitudes of Lemma A′ (the proof of `LemmaAprime.Ap_low`, with `κ = 0`, `λ = L`):
`‖A_L(0)‖ + ‖A_L(1)‖ ≤ 2^L (159/160)^S`, `S = ⌊(⌊L/2⌋ - 1)/(⌊(R-1)/2⌋ + 3)⌋`. -/
theorem amp_bound {L n R : ℕ} (hR : 1 ≤ R) (hrun : NoRun n L R) {α : ℝ}
    (hα : dnorm (α - 1 / 2) ≤ 0.04) (t : ℝ) :
    ‖Ssum (n / 2 ^ 0 % 2 ^ L) α t L 0‖ + ‖Ssum (n / 2 ^ 0 % 2 ^ L) α t L 1‖ ≤
      2 ^ L * (159 / 160) ^ ((L / 2 - 1) / ((R - 1) / 2 + 3)) := by
  obtain ⟨B, hB⟩ : ∃ B, B = (R - 1) / 2 + 3 := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = (L / 2 - 1) / B := ⟨_, rfl⟩
  rw [← hB, ← hS]
  set m := n / 2 ^ 0 % 2 ^ L with hm
  have hB0 : 0 < B := by omega
  have hSB : S * B ≤ L / 2 - 1 := by rw [hS]; exact Nat.div_mul_le_self _ _
  have hW := Wmass_mono m α t (show 2 * (S * B) ≤ L by omega)
  rw [← tot_massAt] at hW
  have hbd : ∀ s < S, ∃ istar, s * B ≤ istar ∧ istar + 3 ≤ s * B + B ∧
      (∀ k, s * B ≤ k → k < istar → ebit m k = true ∧ dbit m k = true) ∧
        (ebit m istar = false ∨ dbit m istar = false) := by
    intro s hs
    have hsB : (s + 1) * B ≤ S * B := Nat.mul_le_mul_right B hs
    rw [add_mul, one_mul] at hsB
    have h2B : R + 4 ≤ 2 * B := by omega
    have := boundary_block (n := n) (Q := L) (R := R) (κ := 0) (lam := L) (i := s * B) hrun
      (by omega) (by omega)
    rw [← hB] at this
    exact this
  have hbl := blocks_le (a := acoef α t) (fun k => acoef_nonneg _ _ k)
    (fun k => acoef_le _ _ k) (acoef_good hα) (ebit m) (dbit m) (massAt m α t)
    (fun k => ⟨by unfold massAt; positivity, by unfold massAt; positivity⟩)
    (mass_step m α t) B S hbd
  rw [tot_massAt_zero, mul_one] at hbl
  have h2 : (0 : ℝ) < 2 ^ L := by positivity
  calc ‖Ssum m α t L 0‖ + ‖Ssum m α t L 1‖
      = 2 ^ L * ((‖Ssum m α t L 0‖ + ‖Ssum m α t L 1‖) / 2 ^ L) := by field_simp
    _ ≤ 2 ^ L * (159 / 160) ^ S := mul_le_mul_of_nonneg_left (hW.trans hbl) h2.le

theorem ee_half' : ee (1 / 2) = -1 := by
  unfold ee
  rw [show 2 * (π : ℂ) * Complex.I * ((1 / 2 : ℝ) : ℂ) = π * Complex.I by push_cast; ring,
    Complex.exp_pi_mul_I]

theorem ee_nat_half (x : ℕ) : ee ((1 / 2 : ℝ) * x) = (-1) ^ x := by
  rw [mul_comm, ee_mul_nat, ee_half']

theorem Dst_eq_Dz {n L x : ℕ} (hnL : n < 2 ^ L) (hx : x ≤ n) :
    Dst n x L = D5TheoremG.Dz n x := by
  unfold Dst D5TheoremG.Dz
  rw [chain_b (by omega) hnL hx, sum_filter]

/-- **The odd-integer model through two carry amplitudes**: for `n < 2^L`,
`Σ_{u ≤ n odd} e(αD(u)) = (A_L(0; t = 0) - A_L(0; t = 1/2))/2`. -/
theorem Osum_eq_Ssum {n L : ℕ} (hnL : n < 2 ^ L) (α : ℝ) :
    ∑ u ∈ D5EveryGRH2.Oset n, ee (α * (D5TheoremG.Dz n u : ℝ)) =
      (Ssum n α 0 L 0 - Ssum n α (1 / 2) L 0) / 2 := by
  classical
  have hO : D5EveryGRH2.Oset n = (range (2 ^ L)).filter (fun x => x < n + 1 ∧ x % 2 = 1) := by
    ext x; simp only [D5EveryGRH2.Oset, mem_filter, mem_range]; omega
  rw [hO, sum_filter]
  unfold Ssum
  rw [← sum_sub_distrib, sum_div]
  refine sum_congr rfl fun x hx => ?_
  rw [mem_range] at hx
  have hc : carry n x L = 0 ↔ x ≤ n := (chain_a_le_iff hx hnL).symm
  by_cases hxn : x ≤ n
  · rw [if_pos (hc.2 hxn), if_pos (hc.2 hxn), Dst_eq_Dz hnL hxn, zero_mul, add_zero, ee_add,
      show (1 / 2 : ℝ) * x = (1 / 2 : ℝ) * (x : ℕ) from rfl, ee_nat_half]
    rcases Nat.mod_two_eq_zero_or_one x with h | h
    · rw [if_neg (by omega), (Nat.even_iff.2 h).neg_one_pow]; ring
    · rw [if_pos ⟨by omega, h⟩, (Nat.odd_iff.2 h).neg_one_pow]; ring
  · rw [if_neg (fun h => hxn (hc.1 h)), if_neg (fun h => hxn (hc.1 h)), if_neg (by omega)]; ring

/-- **Case 1, the odd-integer model** (D5 §13, proof of `thm:e2a-every`, item 2, Case 1, `e_C1,odd`):
for `n < 2^L` without `R + 1` equal consecutive digits and `‖α - 1/2‖ ≤ 0.04`,
`‖S_{n,odd}(α)‖ ≤ 2 · 2^L (159/160)^S + 2`. -/
theorem norm_Sodd_case1 {n L R : ℕ} (hnL : n < 2 ^ L) (hR : 1 ≤ R) (hrun : NoRun n L R) {α : ℝ}
    (hα : dnorm (α - 1 / 2) ≤ 0.04) :
    ‖D5EveryGRH.Sodd n α‖ ≤ 2 * (2 ^ L * (159 / 160) ^ ((L / 2 - 1) / ((R - 1) / 2 + 3))) + 2 := by
  have hm : n / 2 ^ 0 % 2 ^ L = n := by rw [pow_zero, Nat.div_one, Nat.mod_eq_of_lt hnL]
  have h0 := amp_bound hR hrun hα 0
  have h1 := amp_bound hR hrun hα (1 / 2)
  rw [hm] at h0 h1
  have hO : ‖∑ u ∈ D5EveryGRH2.Oset n, ee (α * (D5TheoremG.Dz n u : ℝ))‖ ≤
      2 ^ L * (159 / 160) ^ ((L / 2 - 1) / ((R - 1) / 2 + 3)) := by
    rw [Osum_eq_Ssum hnL, norm_div, Complex.norm_ofNat]
    have := norm_sub_le (Ssum n α 0 L 0) (Ssum n α (1 / 2) L 0)
    have := norm_nonneg (Ssum n α 0 L 1); have := norm_nonneg (Ssum n α (1 / 2) L 1)
    linarith
  -- from `u ≤ n` to `u < n` (as in `D5EveryGRH2.norm_Sodd_middle`)
  set A := (range n).filter (fun u => u % 2 = 1)
  have hAO : A ⊆ D5EveryGRH2.Oset n := by
    intro u hu; simp only [A, D5EveryGRH2.Oset, mem_filter, mem_range] at hu ⊢; exact ⟨by omega, hu.2⟩
  have hdiff : (D5EveryGRH2.Oset n \ A).card ≤ 1 := by
    apply card_le_one.2
    intro a ha b hb
    simp only [A, D5EveryGRH2.Oset, mem_sdiff, mem_filter, mem_range, not_and] at ha hb
    have h1 : ¬ a < n := fun h => ha.2 h ha.1.2
    have h2 : ¬ b < n := fun h => hb.2 h hb.1.2
    omega
  have hsplit := sum_sdiff hAO (f := fun u => ee (α * (D5TheoremG.Dz n u : ℝ)))
  have hA : ‖∑ u ∈ A, ee (α * (D5TheoremG.Dz n u : ℝ))‖ ≤
      2 ^ L * (159 / 160) ^ ((L / 2 - 1) / ((R - 1) / 2 + 3)) + 1 := by
    have he : ∑ u ∈ A, ee (α * (D5TheoremG.Dz n u : ℝ)) =
        ∑ u ∈ D5EveryGRH2.Oset n, ee (α * (D5TheoremG.Dz n u : ℝ)) -
          ∑ u ∈ D5EveryGRH2.Oset n \ A, ee (α * (D5TheoremG.Dz n u : ℝ)) := by rw [← hsplit]; ring
    have hn := norm_sum_le (D5EveryGRH2.Oset n \ A) (fun u => ee (α * (D5TheoremG.Dz n u : ℝ)))
    simp only [norm_ee, sum_const, nsmul_eq_mul, mul_one] at hn
    have : ((D5EveryGRH2.Oset n \ A).card : ℝ) ≤ 1 := by exact_mod_cast hdiff
    rw [he]; refine (norm_sub_le _ _).trans ?_; linarith
  have hSodd : D5EveryGRH.Sodd n α = 2 * ∑ u ∈ A, ee (α * (D5TheoremG.Dz n u : ℝ)) := by
    unfold D5EveryGRH.Sodd; simp only [A, Dz_cast]
  rw [hSodd, norm_mul, Complex.norm_ofNat]
  linarith

/-- **Case 1, the primes** (D5 §13, proof of `thm:e2a-every`, item 2, Case 1, `e_C1,prime`):
Proposition B′ (`UstarFinal.propBp`, unconditional) with `x = n - 1`, `Q = L`, `ϑ = 0`. If
`6 ln L · 88800 (R+5) ≤ (L-2) ln 2`, then `‖S_n(α)‖ ≤ 7000 L⁴ n / L⁶`. -/
theorem norm_Sn_case1 {n R : ℕ} (hL : 200 ≤ n.size) (hR : 1 ≤ R) (hrun : NoRun n n.size R)
    (hkey : 6 * Real.log n.size * (88800 * ((R : ℝ) + 5)) ≤ ((n.size : ℝ) - 2) * Real.log 2)
    {α : ℝ} (hα : dnorm (α - 1 / 2) ≤ 0.04) :
    ‖Sn n α‖ ≤ 7000 * (n.size : ℝ) ^ 4 * (n / (n.size : ℝ) ^ 6) := by
  set L := n.size with hLdef
  have hpow : 2 ^ (L - 1) ≤ n := D5TheoremG.two_pow_pred_le_size (by omega)
  have hnlt : n < 2 ^ L := Nat.lt_size_self n
  have hLr : (200 : ℝ) ≤ L := by exact_mod_cast hL
  have hpowr : (2 : ℝ) ^ (L - 1) ≤ n := by exact_mod_cast hpow
  have hnltr : (n : ℝ) < 2 ^ L := by exact_mod_cast hnlt
  have h22 : (2 : ℝ) ^ (L - 1) = 2 * 2 ^ (L - 2) := by
    rw [← pow_succ']; congr 1; omega
  have h2ge' : (4 : ℝ) ≤ 2 ^ (L - 2) := by
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (L - 2) := pow_le_pow_right₀ (by norm_num) (by omega)
  set x : ℝ := (n : ℝ) - 1 with hxdef
  have hxlow : (2 : ℝ) ^ (L - 2) ≤ x := by rw [hxdef]; linarith
  have hx2 : 2 ≤ x := by linarith
  have hxpos : 0 < x := by linarith
  have hxn : x ≤ n := by rw [hxdef]; linarith
  have hB := UstarFinal.propBp hnlt hR hrun hx2 0 hα
  rw [← Sn_eq_sum (le_trans Nat.one_le_two_pow hpow) α] at hB
  have hlog2 := Real.log_two_gt_d9
  have hlog2' := Real.log_two_lt_d9
  have hlogx_up : Real.log x ≤ L := by
    have : Real.log x ≤ Real.log ((2 : ℝ) ^ L) := Real.log_le_log hxpos (by linarith)
    rw [Real.log_pow] at this
    nlinarith
  have hlogx_low : ((L : ℝ) - 2) * Real.log 2 ≤ Real.log x := by
    have := Real.log_le_log (by positivity) hxlow
    rw [Real.log_pow] at this
    have hc : ((L - 2 : ℕ) : ℝ) = (L : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
    rw [hc] at this; exact this
  have hlogx0 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  set δ := 1 / (88800 * ((R : ℝ) + 5))
  have hδ0 : 0 < δ := by positivity
  have hrp : x ^ (1 - δ) = x * x ^ (-δ) := by
    rw [sub_eq_add_neg, Real.rpow_add hxpos, Real.rpow_one]
  have hsave : x ^ (-δ) ≤ ((L : ℝ) ^ 6)⁻¹ := by
    rw [Real.rpow_def_of_pos hxpos]
    have hL6 : ((L : ℝ) ^ 6)⁻¹ = Real.exp (-(6 * Real.log L)) := by
      rw [Real.exp_neg, show 6 * Real.log L = Real.log ((L : ℝ) ^ 6) by
        rw [Real.log_pow]; push_cast; ring, Real.exp_log (by positivity)]
    rw [hL6, Real.exp_le_exp]
    have hR5 : 0 < 88800 * ((R : ℝ) + 5) := by positivity
    have : 6 * Real.log L ≤ δ * Real.log x := by
      simp only [δ]
      rw [one_div_mul_eq_div, le_div_iff₀ hR5]
      linarith
    linarith
  have hK : 1.002 * (4000 * Real.sqrt 3) ≤ 7000 := by
    have : Real.sqrt 3 ≤ 1.733 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    nlinarith
  have hL6pos : (0 : ℝ) < (L : ℝ) ^ 6 := by positivity
  calc ‖Sn n α‖ ≤ 1.002 * (4000 * Real.sqrt 3) * Real.log x ^ 4 * x ^ (1 - δ) := hB
    _ ≤ 7000 * (L : ℝ) ^ 4 * (n * ((L : ℝ) ^ 6)⁻¹) := by
        apply mul_le_mul (mul_le_mul hK (pow_le_pow_left₀ hlogx0 hlogx_up 4) (by positivity)
          (by norm_num)) _ (Real.rpow_nonneg hxpos.le _) (by positivity)
        rw [hrp]
        exact mul_le_mul hxn hsave (Real.rpow_nonneg hxpos.le _) (Nat.cast_nonneg n)
    _ = 7000 * (L : ℝ) ^ 4 * (n / (L : ℝ) ^ 6) := by rw [div_eq_mul_inv]

/-! ## Part B: the carry-class bounds for two arbitrary disjoint blocks in `[1, L)` -/

section Blocks

variable {n L : ℕ}

/-- `D_B(u) = Σ_{j ∈ B} (u_j - v_j)`. -/
def DB (n : ℕ) (B : Finset ℕ) (u : ℕ) : ℤ := ∑ j ∈ B, dd n u j

/-- Stuck positions of `x` in `B`. -/
def MB (n L : ℕ) (B : Finset ℕ) (x : ℕ) : ℕ := ((St' n L x).filter (fun j => j ∈ B)).card

theorem MB_le (n L : ℕ) (B : Finset ℕ) (x : ℕ) : MB n L B x ≤ B.card :=
  card_le_card (fun j hj => (mem_filter.1 hj).2)

/-- `|e(αD_{B₀}) - 1|² |e(αD_{B₁}) - 1|²`. -/
noncomputable def WB (n : ℕ) (B0 B1 : Finset ℕ) (α : ℝ) (u : ℕ) : ℝ :=
  ‖ee (α * (DB n B0 u : ℝ)) - 1‖ ^ 2 * ‖ee (α * (DB n B1 u : ℝ)) - 1‖ ^ 2

theorem DB_phi {B : Finset ℕ} {x : ℕ} (hx : x % 2 = 1) (A : Finset ℕ) (hB : ∀ j ∈ B, 1 ≤ j ∧ j < L) :
    DB n B (phi n L x A) =
      ∑ j ∈ St' n L x, if j ∈ B then 2 * (if j ∈ A then (1 : ℤ) else 0) - 1 else 0 := by
  unfold DB
  rw [sum_congr rfl fun j hj => dd_phi (n := n) (L := L) hx A (hB j hj).1 (hB j hj).2]
  rw [← sum_filter, ← sum_filter]
  apply sum_congr _ (fun _ _ => rfl)
  ext j; rw [mem_filter, mem_filter]; tauto

theorem classB_char {B0 B1 : Finset ℕ} {x : ℕ} (hnL : n < 2 ^ L) (hL : 1 ≤ L) (hx : x ∈ D5EveryGRH2.Oset n)
    (hB0 : ∀ j ∈ B0, 1 ≤ j ∧ j < L) (hB1 : ∀ j ∈ B1, 1 ≤ j ∧ j < L)
    (hdisj : Disjoint B0 B1) (β₀ β₁ : ℝ) :
    ∑ u ∈ (D5EveryGRH2.Oset n).filter (fun u => ckey n L u = ckey n L x),
        ee (β₀ * (DB n B0 u : ℝ) + β₁ * (DB n B1 u : ℝ)) =
      ((2 ^ kst n L x * Real.cos (2 * π * β₀) ^ MB n L B0 x *
        Real.cos (2 * π * β₁) ^ MB n L B1 x : ℝ) : ℂ) := by
  have hx' := hx
  simp only [D5EveryGRH2.Oset, mem_filter, mem_range] at hx'
  rw [Oclass_eq hnL hL hx, sum_image (phi_injOn x)]
  set θ : ℕ → ℝ := fun j => (if j ∈ B0 then β₀ else 0) + (if j ∈ B1 then β₁ else 0)
  have hterm : ∀ A ∈ (St' n L x).powerset,
      ee (β₀ * (DB n B0 (phi n L x A) : ℝ) + β₁ * (DB n B1 (phi n L x A) : ℝ)) =
      ee (∑ j ∈ St' n L x, θ j * (2 * (if j ∈ A then 1 else 0) - 1)) := by
    intro A _
    rw [DB_phi hx'.2 A hB0, DB_phi hx'.2 A hB1]
    congr 1
    push_cast
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    simp only [θ]
    split_ifs <;> push_cast <;> ring
  rw [sum_congr rfl hterm, subset_sum]
  simp_rw [ee_add_ee_neg]
  rw [← Complex.ofReal_prod]
  congr 1
  rw [prod_mul_distrib, prod_const]
  have hcos : ∀ j ∈ St' n L x, Real.cos (2 * π * θ j) =
      (if j ∈ B0 then Real.cos (2 * π * β₀) else 1) *
        (if j ∈ B1 then Real.cos (2 * π * β₁) else 1) := by
    intro j _
    simp only [θ]
    by_cases h0 : j ∈ B0 <;> by_cases h1 : j ∈ B1
    · exact (Finset.disjoint_left.1 hdisj h0 h1).elim
    · simp [h0, h1]
    · simp [h0, h1]
    · simp [h0, h1]
  rw [prod_congr rfl hcos, prod_mul_distrib, prod_ite, prod_ite]
  simp only [prod_const, one_pow, mul_one]
  unfold kst MB
  ring

/-- **One class**: `Σ_{u in the class} |e(αD₀)-1|²|e(αD₁)-1|² ≤ 2^k (2πα)⁴ (g+T)²` for `|α| ≤ 1/4`. -/
theorem classB_Wt {B0 B1 : Finset ℕ} {x : ℕ} (hnL : n < 2 ^ L) (hL : 1 ≤ L) (hx : x ∈ D5EveryGRH2.Oset n)
    (hB0 : ∀ j ∈ B0, 1 ≤ j ∧ j < L) (hB1 : ∀ j ∈ B1, 1 ≤ j ∧ j < L)
    (hdisj : Disjoint B0 B1) {gw : ℕ} (hgw0 : B0.card ≤ gw) (hgw1 : B1.card ≤ gw)
    {α : ℝ} (hα : |α| ≤ 1 / 4) :
    ∑ u ∈ (D5EveryGRH2.Oset n).filter (fun u => ckey n L u = ckey n L x), WB n B0 B1 α u ≤
      2 ^ kst n L x * ((2 * π * α) ^ 4 * (gw : ℝ) ^ 2) := by
  set C := (D5EveryGRH2.Oset n).filter (fun u => ckey n L u = ckey n L x)
  have hre : ∀ β₀ β₁ : ℝ, ∑ u ∈ C, Real.cos (2 * π * (β₀ * (DB n B0 u : ℝ) + β₁ * (DB n B1 u : ℝ))) =
      2 ^ kst n L x * Real.cos (2 * π * β₀) ^ MB n L B0 x * Real.cos (2 * π * β₁) ^ MB n L B1 x := by
    intro β₀ β₁
    have h := congrArg Complex.re (classB_char hnL hL hx hB0 hB1 hdisj β₀ β₁)
    rw [Complex.re_sum, Complex.ofReal_re] at h
    rw [← h]
    exact sum_congr rfl fun u _ => (D5TheoremG.re_ee _).symm
  have hW : ∀ u, WB n B0 B1 α u = 4 - 4 * Real.cos (2 * π * (α * (DB n B0 u : ℝ) + 0 * (DB n B1 u : ℝ)))
      - 4 * Real.cos (2 * π * (0 * (DB n B0 u : ℝ) + α * (DB n B1 u : ℝ)))
      + 2 * Real.cos (2 * π * (α * (DB n B0 u : ℝ) + α * (DB n B1 u : ℝ)))
      + 2 * Real.cos (2 * π * (α * (DB n B0 u : ℝ) + (-α) * (DB n B1 u : ℝ))) := by
    intro u
    unfold WB
    rw [normsq_ee_sub_one, normsq_ee_sub_one]
    set a := 2 * π * (α * (DB n B0 u : ℝ))
    set b := 2 * π * (α * (DB n B1 u : ℝ))
    have e1 : 2 * π * (α * (DB n B0 u : ℝ) + 0 * (DB n B1 u : ℝ)) = a := by simp [a]
    have e2 : 2 * π * (0 * (DB n B0 u : ℝ) + α * (DB n B1 u : ℝ)) = b := by simp [b]
    have e3 : 2 * π * (α * (DB n B0 u : ℝ) + α * (DB n B1 u : ℝ)) = a + b := by simp [a, b]; ring
    have e4 : 2 * π * (α * (DB n B0 u : ℝ) + (-α) * (DB n B1 u : ℝ)) = a - b := by
      simp [a, b]; ring
    rw [e1, e2, e3, e4, Real.cos_add, Real.cos_sub]
    ring
  rw [sum_congr rfl fun u _ => hW u]
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const]
  rw [hre, hre, hre, hre]
  have hcard : C.card = 2 ^ kst n L x := by
    simp only [C]
    rw [Oclass_eq hnL hL hx, card_image_of_injOn (phi_injOn x), card_powerset]; rfl
  rw [hcard]
  simp only [mul_zero, Real.cos_zero, one_pow, mul_one, mul_neg, Real.cos_neg]
  set c := Real.cos (2 * π * α)
  have hc0 : 0 ≤ c := by
    apply Real.cos_nonneg_of_mem_Icc; constructor <;>
      nlinarith [abs_le.1 hα, Real.pi_pos]
  have hc1 : c ≤ 1 := Real.cos_le_one _
  have hcc : 1 - c ≤ (2 * π * α) ^ 2 / 2 := by linarith [Real.one_sub_sq_div_two_le_cos (x := 2 * π * α)]
  obtain ⟨p0, q0⟩ := one_sub_pow_le hc0 hc1 (MB n L B0 x)
  obtain ⟨p1, q1⟩ := one_sub_pow_le hc0 hc1 (MB n L B1 x)
  have hM0 : (MB n L B0 x : ℝ) ≤ (gw : ℝ) := by exact_mod_cast (MB_le n L B0 x).trans hgw0
  have hM1 : (MB n L B1 x : ℝ) ≤ (gw : ℝ) := by exact_mod_cast (MB_le n L B1 x).trans hgw1
  have h2k : (0 : ℝ) ≤ 2 ^ kst n L x := by positivity
  have hkey : 4 * ((1 - c ^ MB n L B0 x) * (1 - c ^ MB n L B1 x)) ≤
      (2 * π * α) ^ 4 * (gw : ℝ) ^ 2 := by
    have hs : 0 ≤ (2 * π * α) ^ 2 := sq_nonneg _
    have a0 : 1 - c ^ MB n L B0 x ≤ (gw : ℝ) * ((2 * π * α) ^ 2 / 2) :=
      q0.trans (mul_le_mul hM0 hcc (by linarith) (by positivity))
    have a1 : 1 - c ^ MB n L B1 x ≤ (gw : ℝ) * ((2 * π * α) ^ 2 / 2) :=
      q1.trans (mul_le_mul hM1 hcc (by linarith) (by positivity))
    have := mul_le_mul a0 a1 p1 (by positivity)
    nlinarith
  have : (2 : ℝ) ^ kst n L x * 4 - 4 * (2 ^ kst n L x * c ^ MB n L B0 x) -
      4 * (2 ^ kst n L x * c ^ MB n L B1 x) +
      2 * (2 ^ kst n L x * c ^ MB n L B0 x * c ^ MB n L B1 x) +
      2 * (2 ^ kst n L x * c ^ MB n L B0 x * c ^ MB n L B1 x) =
      2 ^ kst n L x * (4 * ((1 - c ^ MB n L B0 x) * (1 - c ^ MB n L B1 x))) := by ring
  rw [nsmul_eq_mul]
  push_cast at hkey this ⊢
  rw [this]
  exact mul_le_mul_of_nonneg_left hkey h2k

/-- **All odd `u ≤ n`**: `Σ |e(αD₀)-1|²|e(αD₁)-1|² ≤ (2^L/2) (2πα)⁴ (g+T)²`. -/
theorem OsetB_Wt {B0 B1 : Finset ℕ} (hnL : n < 2 ^ L) (hL : 1 ≤ L) (hB0 : ∀ j ∈ B0, 1 ≤ j ∧ j < L) (hB1 : ∀ j ∈ B1, 1 ≤ j ∧ j < L)
    (hdisj : Disjoint B0 B1) {gw : ℕ} (hgw0 : B0.card ≤ gw) (hgw1 : B1.card ≤ gw) {α : ℝ}
    (hα : |α| ≤ 1 / 4) :
    ∑ u ∈ D5EveryGRH2.Oset n, WB n B0 B1 α u ≤ 2 ^ L / 2 * ((2 * π * α) ^ 4 * (gw : ℝ) ^ 2) := by
  classical
  set K := (2 * π * α) ^ 4 * (gw : ℝ) ^ 2
  have hK : 0 ≤ K := by positivity
  rw [← sum_fiberwise_of_maps_to (g := ckey n L) (t := (D5EveryGRH2.Oset n).image (ckey n L))
      (fun u hu => mem_image_of_mem _ hu)]
  have hcl : ∀ b ∈ (D5EveryGRH2.Oset n).image (ckey n L),
      ∑ u ∈ (D5EveryGRH2.Oset n).filter (fun u => ckey n L u = b), WB n B0 B1 α u ≤
        ((D5EveryGRH2.Oset n).filter (fun u => ckey n L u = b)).card * K := by
    intro b hb
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hb
    have hcard : ((D5EveryGRH2.Oset n).filter (fun u => ckey n L u = ckey n L x)).card =
        2 ^ kst n L x := by
      rw [Oclass_eq hnL hL hx, card_image_of_injOn (phi_injOn x), card_powerset]; rfl
    rw [hcard]; push_cast
    exact classB_Wt hnL hL hx hB0 hB1 hdisj hgw0 hgw1 hα
  refine (sum_le_sum hcl).trans ?_
  rw [← sum_mul, ← Nat.cast_sum, ← card_eq_sum_card_fiberwise (fun u hu => mem_image_of_mem _ hu)]
  exact mul_le_mul_of_nonneg_right (D5EveryGRH3.card_Oset_le hnL hL) hK


end Blocks

/-! ## Part C: Case 2 (a long run): the buffer, the reset and the two windows -/

section Run

/-- The buffer `B₀ = [a₀, a₀ + T)` agrees with the run digit `b`: the exceptional set `Exc`. -/
def Exc2 (b a₀ T u : ℕ) : Prop := ∀ j, a₀ ≤ j → j < a₀ + T → bit u j = b

/-- The window `I_i = [a₀ + T + i g, a₀ + T + (i+1) g)`. -/
def Iw (a₀ T g i : ℕ) : Finset ℕ := Ico (a₀ + T + i * g) (a₀ + T + i * g + g)

/-- `Ψ(u) = 1[u ∉ Exc, c_L(u) = 0]`. -/
noncomputable def Psi2 (n L b a₀ T u : ℕ) : ℂ :=
  by classical exact if ¬ Exc2 b a₀ T u ∧ carry n u L = 0 then 1 else 0

/-- `D_out(u)`: the digit differences outside the two windows. -/
noncomputable def Dout2 (n L a₀ T g u : ℕ) : ℤ :=
  by classical exact ∑ j ∈ (range L).filter (fun j => ¬ (a₀ + T ≤ j ∧ j < a₀ + T + 2 * g)), dd n u j

/-- The run hypothesis: the digits of `n` on `[a₀, a₀ + T + 2g)` all equal `b`. -/
def RunAt (n b a₀ T g : ℕ) : Prop := ∀ j, a₀ ≤ j → j < a₀ + T + 2 * g → bit n j = b

/-- **The reset** (proof of `prop:e2a-cs1`): for `u ∉ Exc`, the carry is `1 - b` at every position
of `[a₀ + T, a₀ + T + 2g]`, whatever the bits of `u` there. -/
theorem reset2 {n b a₀ T g u : ℕ} (hb : b ≤ 1) (hrun : RunAt n b a₀ T g) (hE : ¬ Exc2 b a₀ T u) :
    ∀ j, a₀ + T ≤ j → j ≤ a₀ + T + 2 * g → carry n u j = 1 - b := by
  obtain ⟨k, hk1, hk2, hk⟩ : ∃ k, a₀ ≤ k ∧ k < a₀ + T ∧ bit u k ≠ b := by
    by_contra h; push Not at h; exact hE fun j h1 h2 => h j h1 h2
  have hnk : bit n k = b := hrun k hk1 (by omega)
  have hstart : carry n u (k + 1) = 1 - b := by
    rw [carry_reset (by rwa [hnk]), hnk]
  have key : ∀ j, k + 1 ≤ j → j ≤ a₀ + T + 2 * g → carry n u j = 1 - b := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => intro _; exact hstart
    | succ j hj ih =>
      intro hjt
      have ih := ih (by omega)
      have hbn : bit n j = b := hrun j (by omega) (by omega)
      simp only [carry]
      rw [if_neg (by rw [ih, hbn]; omega), ih]
  intro j h1 h2
  exact key j (by omega) h2

theorem dd_stuck {n u j : ℕ} (h : carry n u j ≠ bit n j) : dd n u j = 2 * (bit u j : ℤ) - 1 := by
  unfold dd ybit
  rw [if_neg h]
  have := bit_le_one u j
  push_cast [Nat.cast_sub this]; ring

/-- On a window, for `u ∉ Exc`, `D_i(u) = 2 m - g` with `m` the number of `1`s of `u` there. -/
theorem Del_eq {n b a₀ T g u i : ℕ} (hb : b ≤ 1) (hrun : RunAt n b a₀ T g) (hE : ¬ Exc2 b a₀ T u)
    (hi : i < 2) :
    DB n (Iw a₀ T g i) u = 2 * (∑ j ∈ Iw a₀ T g i, (bit u j : ℤ)) - g := by
  unfold DB
  rw [sum_congr rfl fun j hj => dd_stuck (by
    simp only [Iw, mem_Ico] at hj
    have hc := reset2 hb hrun hE j (by nlinarith) (by
      interval_cases i <;> omega)
    have hn := hrun j (by omega) (by interval_cases i <;> omega)
    rw [hc, hn]; omega)]
  rw [sum_sub_distrib, ← mul_sum]; simp [Iw]

/-- **The decomposition** `D = D_out + D₀ + D₁` for `u ≤ n < 2^L` (windows inside `[0, L)`). -/
theorem decomp2 {n L a₀ T g u : ℕ} (hnL : n < 2 ^ L) (hun : u ≤ n) (htop : a₀ + T + 2 * g ≤ L) :
    D5TheoremG.Dz n u = Dout2 n L a₀ T g u + DB n (Iw a₀ T g 0) u + DB n (Iw a₀ T g 1) u := by
  classical
  have huL : u < 2 ^ L := by omega
  have hD : D5TheoremG.Dz n u = ∑ j ∈ range L, dd n u j := by
    unfold D5TheoremG.Dz dd
    rw [← chain_a_ychain huL hnL hun, s_ychain, s_eq_sum_bit huL]
    push_cast; rw [sum_sub_distrib]
  have hmid : (range L).filter (fun j => ¬ ¬ (a₀ + T ≤ j ∧ j < a₀ + T + 2 * g)) =
      Iw a₀ T g 0 ∪ Iw a₀ T g 1 := by
    ext j; simp only [mem_filter, mem_range, not_not, Iw, mem_union, mem_Ico]; omega
  have hdisj : Disjoint (Iw a₀ T g 0) (Iw a₀ T g 1) := by
    rw [disjoint_left]; intro j h0 h1; simp only [Iw, mem_Ico] at h0 h1; omega
  rw [hD, ← sum_filter_add_sum_filter_not (range L) (fun j => ¬ (a₀ + T ≤ j ∧ j < a₀ + T + 2 * g)),
    hmid, sum_union hdisj]
  unfold Dout2 DB
  ring

theorem ign2_core {n b a₀ T g i u u' : ℕ} (hb : b ≤ 1) (hrun : RunAt n b a₀ T g) (hi : i < 2)
    (hlow : ∀ j < a₀ + T + i * g, bit u j = bit u' j)
    (hhigh : ∀ j, a₀ + T + i * g + g ≤ j → bit u j = bit u' j) :
    (Exc2 b a₀ T u ↔ Exc2 b a₀ T u') ∧
    (¬ Exc2 b a₀ T u → ∀ j, (j ≤ a₀ + T + i * g ∨ a₀ + T + i * g + g ≤ j) →
      carry n u j = carry n u' j) := by
  have hEE : Exc2 b a₀ T u ↔ Exc2 b a₀ T u' := by
    constructor
    · intro h j h1 h2; rw [← hlow j (by nlinarith)]; exact h j h1 h2
    · intro h j h1 h2; rw [hlow j (by nlinarith)]; exact h j h1 h2
  refine ⟨hEE, fun hE j hj => ?_⟩
  have hE' : ¬ Exc2 b a₀ T u' := fun h => hE (hEE.2 h)
  rcases hj with hj | hj
  · exact (carry_congr_of_free_bits (L := a₀ + T + i * g) (fun k hk _ => (hlow k hk).symm) j hj).symm
  · have htop : a₀ + T + i * g + g ≤ a₀ + T + 2 * g := by interval_cases i <;> omega
    have hc : carry n u (a₀ + T + i * g + g) = carry n u' (a₀ + T + i * g + g) := by
      rw [reset2 hb hrun hE _ (by omega) htop, reset2 hb hrun hE' _ (by omega) htop]
    exact carry_congr_above hc (fun m hm => hhigh m hm) j hj

open Classical in
theorem Psi2_eq (n L b a₀ T u : ℕ) :
    Psi2 n L b a₀ T u = if ¬ Exc2 b a₀ T u ∧ carry n u L = 0 then 1 else 0 := by
  unfold Psi2; congr

theorem Psi2_01 (n L b a₀ T u : ℕ) : Psi2 n L b a₀ T u = 0 ∨ Psi2 n L b a₀ T u = 1 := by
  classical
  rw [Psi2_eq]; split_ifs <;> simp

theorem norm_Psi2_le (n L b a₀ T u : ℕ) : ‖Psi2 n L b a₀ T u‖ ≤ 1 := by
  rcases Psi2_01 n L b a₀ T u with h | h <;> rw [h] <;> simp

/-- **`Ψ`, `ΨD_out` and `ΨD_{i'}` (`i' ≠ i`) ignore the window `I_i`** (proof of `prop:e2a-cs1`). -/
theorem ign2 {n L b a₀ T g i : ℕ} (hb : b ≤ 1) (hrun : RunAt n b a₀ T g) (hi : i < 2)
    (htop : a₀ + T + 2 * g ≤ L) :
    D5EveryGRH.IgnoresWindow L (a₀ + T + i * g) g (Psi2 n L b a₀ T) ∧
    D5EveryGRH.IgnoresWindow L (a₀ + T + i * g) g
      (fun u => Psi2 n L b a₀ T u * (Dout2 n L a₀ T g u : ℂ)) ∧
    ∀ i', i' < 2 → i' ≠ i → D5EveryGRH.IgnoresWindow L (a₀ + T + i * g) g
      (fun u => Psi2 n L b a₀ T u * (DB n (Iw a₀ T g i') u : ℂ)) := by
  classical
  have conv : ∀ u u' : ℕ, u % 2 ^ (a₀ + T + i * g) = u' % 2 ^ (a₀ + T + i * g) →
      u / 2 ^ (a₀ + T + i * g + g) = u' / 2 ^ (a₀ + T + i * g + g) →
      (∀ j < a₀ + T + i * g, bit u j = bit u' j) ∧
        (∀ j, a₀ + T + i * g + g ≤ j → bit u j = bit u' j) := by
    intro u u' h1 h2
    refine ⟨fun j hj => ?_, fun j hj => ?_⟩
    · rw [← bit_mod_two_pow hj, h1, bit_mod_two_pow hj]
    · have e : j = (a₀ + T + i * g + g) + (j - (a₀ + T + i * g + g)) := by omega
      rw [e, ← bit_div_two_pow, h2, bit_div_two_pow]
  have core : ∀ u u' : ℕ, u % 2 ^ (a₀ + T + i * g) = u' % 2 ^ (a₀ + T + i * g) →
      u / 2 ^ (a₀ + T + i * g + g) = u' / 2 ^ (a₀ + T + i * g + g) →
      Psi2 n L b a₀ T u = Psi2 n L b a₀ T u' ∧
      (Psi2 n L b a₀ T u ≠ 0 → ∀ j, (j < a₀ + T + i * g ∨ a₀ + T + i * g + g ≤ j) →
        dd n u j = dd n u' j) := by
    intro u u' h1 h2
    obtain ⟨hlow, hhigh⟩ := conv u u' h1 h2
    obtain ⟨hEE, hcar⟩ := ign2_core (n := n) hb hrun hi hlow hhigh
    by_cases hE : Exc2 b a₀ T u
    · have hE' : Exc2 b a₀ T u' := hEE.1 hE
      refine ⟨by simp [Psi2_eq, hE, hE'], fun h => absurd (by simp [Psi2_eq, hE]) h⟩
    · have hE' : ¬ Exc2 b a₀ T u' := fun h => hE (hEE.2 h)
      have hcL := hcar hE L (Or.inr (by interval_cases i <;> omega))
      refine ⟨by simp only [Psi2_eq, hE, hE', not_false_eq_true, true_and, hcL], fun _ j hj => ?_⟩
      rcases hj with hj | hj
      · exact dd_congr (hlow j hj) (hcar hE j (Or.inl hj.le))
      · exact dd_congr (hhigh j hj) (hcar hE j (Or.inr hj))
  refine ⟨fun u u' _ _ h1 h2 => (core u u' h1 h2).1, fun u u' _ _ h1 h2 => ?_, ?_⟩
  · obtain ⟨hP, hd⟩ := core u u' h1 h2
    show Psi2 n L b a₀ T u * _ = Psi2 n L b a₀ T u' * _
    rw [hP]
    by_cases h0 : Psi2 n L b a₀ T u' = 0
    · simp [h0]
    · congr 2
      unfold Dout2
      refine sum_congr rfl fun j hj => hd (by rwa [hP]) j ?_
      simp only [mem_filter, mem_range, not_and, not_lt] at hj
      by_cases h : a₀ + T ≤ j
      · right; have := hj.2 h; interval_cases i <;> omega
      · left; nlinarith
  · intro i' hi' hne u u' _ _ h1 h2
    obtain ⟨hP, hd⟩ := core u u' h1 h2
    show Psi2 n L b a₀ T u * _ = Psi2 n L b a₀ T u' * _
    rw [hP]
    by_cases h0 : Psi2 n L b a₀ T u' = 0
    · simp [h0]
    · congr 2
      unfold DB
      refine sum_congr rfl fun j hj => hd (by rwa [hP]) j ?_
      simp only [Iw, mem_Ico] at hj
      interval_cases i <;> interval_cases i' <;> simp_all <;> omega

theorem exc2_self {n b a₀ T g : ℕ} (hrun : RunAt n b a₀ T g) : Exc2 b a₀ T n :=
  fun j h1 h2 => hrun j h1 (by omega)

open Classical in
theorem Psi2_ite {n L b a₀ T g u : ℕ} (hnL : n < 2 ^ L) (hrun : RunAt n b a₀ T g) (hu : u < 2 ^ L) :
    Psi2 n L b a₀ T u = if u < n ∧ ¬ Exc2 b a₀ T u then 1 else 0 := by
  rw [Psi2_eq]
  have hnE := exc2_self hrun
  have hc : carry n u L = 0 ↔ u ≤ n := (chain_a_le_iff hu hnL).symm
  by_cases h1 : u < n
  · by_cases h2 : Exc2 b a₀ T u
    · simp [h2]
    · simp [h2, hc.2 h1.le, h1]
  · by_cases h3 : u = n
    · subst h3; simp [hnE]
    · have : ¬ carry n u L = 0 := fun h => by have := hc.1 h; omega
      simp [h1, this]

/-- `#Exc ≤ 2^{L-T}`. -/
noncomputable def Ecard2 (L b a₀ T : ℕ) : ℕ :=
  by classical exact ((range (2 ^ L)).filter (fun u => Exc2 b a₀ T u)).card

theorem Ecard2_le {L b a₀ T : ℕ} (h : a₀ + T ≤ L) : Ecard2 L b a₀ T ≤ 2 ^ (L - T) := by
  classical
  unfold Ecard2
  have := card_prescribed_bits_le (L := L) (T := T) (k := a₀) h (fun _ => b)
  convert this using 2
  ext u; simp only [mem_filter]; rfl

theorem ee_intCast' (k : ℤ) : ee (k : ℝ) = 1 := by
  unfold ee
  rw [show 2 * (π : ℂ) * Complex.I * ((k : ℝ) : ℂ) = k * (2 * π * Complex.I) by push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I k

/-- `Ψ e(α Re Q + β Re R)`. -/
noncomputable def FF2 (n L b a₀ T : ℕ) (α β : ℝ) (Q R : ℕ → ℂ) (u : ℕ) : ℂ :=
  Psi2 n L b a₀ T u * ee (α * (Q u).re + β * (R u).re)

noncomputable def PQ2 (n L b a₀ T g : ℕ) : ℕ → ℂ := fun u => Psi2 n L b a₀ T u * (Dout2 n L a₀ T g u : ℂ)
noncomputable def PR2 (n L b a₀ T g i : ℕ) : ℕ → ℂ :=
  fun u => Psi2 n L b a₀ T u * (DB n (Iw a₀ T g i) u : ℂ)

/-- The remainder `G = Ψ e(αD_out)(e(βD₀) - 1)(e(βD₁) - 1)`. -/
noncomputable def Gr2 (n L b a₀ T g : ℕ) (α β : ℝ) (u : ℕ) : ℂ :=
  Psi2 n L b a₀ T u * ee (α * (Dout2 n L a₀ T g u : ℝ)) * (ee (β * (DB n (Iw a₀ T g 0) u : ℝ)) - 1) *
    (ee (β * (DB n (Iw a₀ T g 1) u : ℝ)) - 1)

/-- **The expansion of `prop:e2a-cs1`** (`r = 2`): with `α = h + β`, `2h ∈ ℤ`, for `u < 2^L`,
`Ψ e(αD) = F_{0} + F_{1} - F_∅ + G`; the phases `(-1)^g` of the two windows cancel. -/
theorem expansion2 {n L b a₀ T g : ℕ} (hb : b ≤ 1) (hrun : RunAt n b a₀ T g) (hnL : n < 2 ^ L)
    (htop : a₀ + T + 2 * g ≤ L) {α β h : ℝ} (hαβ : α = h + β) {k : ℤ} (hk : 2 * h = k)
    {u : ℕ} (hu : u < 2 ^ L) :
    Psi2 n L b a₀ T u * ee (α * (D5TheoremG.Dz n u : ℝ)) =
      FF2 n L b a₀ T α β (PQ2 n L b a₀ T g) (PR2 n L b a₀ T g 0) u +
        FF2 n L b a₀ T α β (PQ2 n L b a₀ T g) (PR2 n L b a₀ T g 1) u -
        FF2 n L b a₀ T α β (PQ2 n L b a₀ T g) (fun _ => 0) u + Gr2 n L b a₀ T g α β u := by
  classical
  unfold FF2 PQ2 PR2 Gr2
  rcases Psi2_01 n L b a₀ T u with h0 | h1
  · rw [h0]; simp
  · rw [h1]
    have h' := h1
    rw [Psi2_eq] at h'
    split_ifs at h' with hc
    · have hun : u ≤ n := (chain_a_le_iff hu hnL).2 hc.2
      rw [decomp2 hnL hun htop]
      have e0 := Del_eq (i := 0) hb hrun hc.1 (by norm_num)
      have e1 := Del_eq (i := 1) hb hrun hc.1 (by norm_num)
      set D0 := DB n (Iw a₀ T g 0) u
      set D1 := DB n (Iw a₀ T g 1) u
      set m0 := ∑ j ∈ Iw a₀ T g 0, (bit u j : ℤ)
      set m1 := ∑ j ∈ Iw a₀ T g 1, (bit u j : ℤ)
      have hph : ee (α * ((D0 : ℝ) + D1)) = ee (β * ((D0 : ℝ) + D1)) := by
        have : α * ((D0 : ℝ) + D1) = β * ((D0 : ℝ) + D1) + ((k * (m0 + m1 - g) : ℤ) : ℝ) := by
          rw [e0, e1, hαβ]; push_cast
          have : h = k / 2 := by linarith
          rw [this]; ring
        rw [this, ee_add, ee_intCast', mul_one]
      simp only [one_mul, Complex.intCast_re, Complex.zero_re, mul_zero, add_zero]
      push_cast
      have hA : ee (α * ((Dout2 n L a₀ T g u : ℝ) + D0 + D1)) =
          ee (α * (Dout2 n L a₀ T g u : ℝ)) * (ee (β * (D0 : ℝ)) * ee (β * (D1 : ℝ))) := by
        rw [show α * ((Dout2 n L a₀ T g u : ℝ) + D0 + D1) = α * (Dout2 n L a₀ T g u : ℝ) +
          α * ((D0 : ℝ) + D1) by ring, ee_add, hph, mul_add, ee_add]
      rw [hA, ee_add, ee_add]
      ring
    · exact absurd h' (by norm_num)

/-- **The exceptional set** (proof of `prop:e2a-csr`, first sentence): replacing `S_n - S_{n,odd}`
by `Δ(Ψ e(αD))` costs at most `(L + 2) #E(n)`. -/
theorem exc_bound2 {n L b a₀ T g : ℕ} (hnL : n < 2 ^ L) (hrun : RunAt n b a₀ T g) (α : ℝ) :
    ‖(Sn n α - D5EveryGRH.Sodd n α) -
        Delta L (fun u => Psi2 n L b a₀ T u * ee (α * (D5TheoremG.Dz n u : ℝ)))‖ ≤
      ((L : ℝ) + 2) * Ecard2 L b a₀ T := by
  classical
  set eD : ℕ → ℂ := fun u => ee (α * (D5TheoremG.Dz n u : ℝ))
  have hnX : n ≤ 2 ^ L := hnL.le
  -- the two sums with `Ψ`
  have hP : ∀ f : ℕ → ℂ, ∀ p : ℕ → Prop, [DecidablePred p] →
      ∑ u ∈ (range (2 ^ L)).filter p, f u * Psi2 n L b a₀ T u =
        ∑ u ∈ ((range n).filter p).filter (fun u => ¬ Exc2 b a₀ T u), f u := by
    intro f p _
    rw [sum_congr rfl fun u hu => by
      rw [Psi2_ite hnL hrun (mem_range.1 (mem_filter.1 hu).1), mul_ite, mul_one, mul_zero]]
    rw [← sum_filter]
    apply sum_congr _ (fun _ _ => rfl)
    ext u; simp only [mem_filter, mem_range]; constructor
    · rintro ⟨⟨-, hp⟩, h1, h2⟩; exact ⟨⟨h1, hp⟩, h2⟩
    · rintro ⟨⟨h1, hp⟩, h2⟩; exact ⟨⟨by omega, hp⟩, h1, h2⟩
  have hS : Sn n α = ∑ u ∈ range n, (Λ u : ℂ) * eD u := by
    unfold Sn; simp only [eD, Dz_cast]
  have hO : D5EveryGRH.Sodd n α = 2 * ∑ u ∈ (range n).filter (fun u => u % 2 = 1), eD u := by
    unfold D5EveryGRH.Sodd; simp only [eD, Dz_cast]
  have hD : Delta L (fun u => Psi2 n L b a₀ T u * eD u) =
      ∑ u ∈ ((range n).filter (fun _ => True)).filter (fun u => ¬ Exc2 b a₀ T u), (Λ u : ℂ) * eD u -
        2 * ∑ u ∈ ((range n).filter (fun u => u % 2 = 1)).filter (fun u => ¬ Exc2 b a₀ T u), eD u := by
    unfold Delta
    have h1 := hP (fun u => (Λ u : ℂ) * eD u) (fun _ => True)
    have h2 := hP eD (fun u => u % 2 = 1)
    have hT : (range (2 ^ L)).filter (fun _ => True) = range (2 ^ L) :=
      filter_true_of_mem (fun _ _ => trivial)
    rw [hT] at h1
    have e1 : ∑ u ∈ range (2 ^ L), (Λ u : ℂ) * (Psi2 n L b a₀ T u * eD u) =
        ∑ u ∈ range (2 ^ L), (Λ u : ℂ) * eD u * Psi2 n L b a₀ T u :=
      sum_congr rfl fun u _ => by ring
    have e2 : ∑ u ∈ (range (2 ^ L)).filter (fun u => u % 2 = 1), Psi2 n L b a₀ T u * eD u =
        ∑ u ∈ (range (2 ^ L)).filter (fun u => u % 2 = 1), eD u * Psi2 n L b a₀ T u :=
      sum_congr rfl fun u _ => by ring
    rw [e1, e2, h1, h2]
  have hTn : (range n).filter (fun _ => True) = range n := filter_true_of_mem (fun _ _ => trivial)
  rw [hD, hS, hO, hTn]
  rw [← sum_filter_add_sum_filter_not (range n) (fun u => ¬ Exc2 b a₀ T u),
    ← sum_filter_add_sum_filter_not ((range n).filter (fun u => u % 2 = 1)) (fun u => ¬ Exc2 b a₀ T u)]
  set E := (range (2 ^ L)).filter (fun u => Exc2 b a₀ T u)
  have hEc : (Ecard2 L b a₀ T : ℝ) = E.card := by unfold Ecard2; congr
  rw [hEc]
  have hE1 : (range n).filter (fun u => ¬ ¬ Exc2 b a₀ T u) ⊆ E := by
    intro u hu; simp only [mem_filter, mem_range, not_not, E] at hu ⊢; exact ⟨by omega, hu.2⟩
  have hE2 : ((range n).filter (fun u => u % 2 = 1)).filter (fun u => ¬ ¬ Exc2 b a₀ T u) ⊆ E := by
    intro u hu; simp only [mem_filter, mem_range, not_not, E] at hu ⊢; exact ⟨by omega, hu.2⟩
  have hb1 : ‖∑ u ∈ (range n).filter (fun u => ¬ ¬ Exc2 b a₀ T u), (Λ u : ℂ) * eD u‖ ≤ L * E.card := by
    refine (norm_sum_le _ _).trans ?_
    have : ∀ u ∈ (range n).filter (fun u => ¬ ¬ Exc2 b a₀ T u), ‖(Λ u : ℂ) * eD u‖ ≤ L := by
      intro u hu
      rw [norm_mul, norm_ee, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg vonMangoldt_nonneg]
      have hu' : u < 2 ^ L := by simp at hu; omega
      refine (D5EveryGRH.vonMangoldt_le_logB hu').trans ?_
      push_cast; rw [Real.log_pow]
      have := Real.log_two_lt_d9
      have : (0 : ℝ) ≤ L := by positivity
      nlinarith
    refine (sum_le_sum this).trans ?_
    rw [sum_const, nsmul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast card_le_card hE1) (by positivity)
  have hb2 : ‖∑ u ∈ ((range n).filter (fun u => u % 2 = 1)).filter (fun u => ¬ ¬ Exc2 b a₀ T u), eD u‖
      ≤ E.card := by
    refine (norm_sum_le _ _).trans ?_
    simp only [eD, norm_ee, sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast card_le_card hE2
  set sA := ∑ u ∈ (range n).filter (fun u => ¬ Exc2 b a₀ T u), (Λ u : ℂ) * eD u
  set sB := ∑ u ∈ (range n).filter (fun u => ¬ ¬ Exc2 b a₀ T u), (Λ u : ℂ) * eD u
  set sC := ∑ u ∈ ((range n).filter (fun u => u % 2 = 1)).filter (fun u => ¬ Exc2 b a₀ T u), eD u
  set sD := ∑ u ∈ ((range n).filter (fun u => u % 2 = 1)).filter (fun u => ¬ ¬ Exc2 b a₀ T u), eD u
  have : sA + sB - 2 * (sC + sD) - (sA - 2 * sC) = sB - 2 * sD := by ring
  rw [this]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, Complex.norm_ofNat]
  linarith

theorem normsq_Gr2_le (n L b a₀ T g : ℕ) (α β : ℝ) (u : ℕ) :
    ‖Gr2 n L b a₀ T g α β u‖ ^ 2 ≤ WB n (Iw a₀ T g 0) (Iw a₀ T g 1) β u := by
  unfold Gr2 WB
  rw [norm_mul, norm_mul, norm_mul, norm_ee, mul_one]
  have h := norm_Psi2_le n L b a₀ T u
  have h0 := norm_nonneg (Psi2 n L b a₀ T u)
  have ha_ := norm_nonneg (ee (β * (DB n (Iw a₀ T g 0) u : ℝ)) - 1)
  have hb_ := norm_nonneg (ee (β * (DB n (Iw a₀ T g 1) u : ℝ)) - 1)
  have : ‖Psi2 n L b a₀ T u‖ ^ 2 ≤ 1 := by nlinarith
  calc (‖Psi2 n L b a₀ T u‖ * ‖ee (β * (DB n (Iw a₀ T g 0) u : ℝ)) - 1‖ * ‖ee (β * (DB n (Iw a₀ T g 1) u : ℝ)) - 1‖) ^ 2
      = ‖Psi2 n L b a₀ T u‖ ^ 2 * (‖ee (β * (DB n (Iw a₀ T g 0) u : ℝ)) - 1‖ ^ 2 *
          ‖ee (β * (DB n (Iw a₀ T g 1) u : ℝ)) - 1‖ ^ 2) := by ring
    _ ≤ 1 * (‖ee (β * (DB n (Iw a₀ T g 0) u : ℝ)) - 1‖ ^ 2 * ‖ee (β * (DB n (Iw a₀ T g 1) u : ℝ)) - 1‖ ^ 2) :=
        mul_le_mul_of_nonneg_right this (by positivity)
    _ = _ := one_mul _

theorem norm_Gr2_le (n L b a₀ T g : ℕ) (α β : ℝ) (u : ℕ) : ‖Gr2 n L b a₀ T g α β u‖ ≤ 4 := by
  unfold Gr2
  rw [norm_mul, norm_mul, norm_mul, norm_ee, mul_one]
  have h := norm_Psi2_le n L b a₀ T u
  have ha_ : ‖ee (β * (DB n (Iw a₀ T g 0) u : ℝ)) - 1‖ ≤ 2 := (norm_sub_le _ _).trans (by simp [norm_ee]; norm_num)
  have hb_ : ‖ee (β * (DB n (Iw a₀ T g 1) u : ℝ)) - 1‖ ≤ 2 := (norm_sub_le _ _).trans (by simp [norm_ee]; norm_num)
  have := norm_nonneg (Psi2 n L b a₀ T u)
  have := norm_nonneg (ee (β * (DB n (Iw a₀ T g 0) u : ℝ)) - 1)
  have := norm_nonneg (ee (β * (DB n (Iw a₀ T g 1) u : ℝ)) - 1)
  calc _ ≤ 1 * 2 * 2 := mul_le_mul (mul_le_mul h ha_ (by positivity) (by norm_num)) hb_ (by positivity)
        (by norm_num)
    _ = 4 := by norm_num

theorem Gr2_zero {n L b a₀ T g : ℕ} (hnL : n < 2 ^ L) (hrun : RunAt n b a₀ T g) (α β : ℝ) {u : ℕ}
    (hu : u < 2 ^ L) (hun : n ≤ u) : Gr2 n L b a₀ T g α β u = 0 := by
  classical
  unfold Gr2; rw [Psi2_ite hnL hrun hu, if_neg (by omega)]; simp

theorem le_of_sq_le {P B : ℝ} (hB : 0 ≤ B) (h : P ^ 2 ≤ B ^ 2) : P ≤ B := by
  nlinarith [sq_nonneg (P - B), sq_nonneg (P + B)]

/-- **The remainder term** of `prop:e2a-csr` (`r = 2`): by Cauchy–Schwarz on the primes and on the
odd integers, with `Σ_{odd u ≤ n} |G|² ≤ (2^L/2)(2πα)⁴(g+T)²` (`Oset_Wt`, the conditional
independence of the blocks), and the even prime powers. -/
theorem remainder_bound2 {n L b a₀ T g : ℕ} (hnL : n < 2 ^ L) (hrun : RunAt n b a₀ T g)
    (ha₀ : 1 ≤ a₀) (htop : a₀ + T + 2 * g ≤ L) (hL13 : 13 ≤ L)
    (α : ℝ) {β : ℝ} (hβ : |β| ≤ 1 / 4) :
    ‖Delta L (Gr2 n L b a₀ T g α β)‖ ≤
      2 ^ L * Real.sqrt L * ((2 * π * β) ^ 2 * (g : ℝ)) +
        2 ^ L * ((2 * π * β) ^ 2 * (g : ℝ)) + 4 * (L + 1) := by
  classical
  set O := D5EveryGRH2.Oset n
  set κ := (2 * π * β) ^ 2 * (g : ℝ)
  have hκ : 0 ≤ κ := by positivity
  set X : ℝ := 2 ^ L
  have hX : 0 ≤ X := by positivity
  have hB : ∀ i, i < 2 → ∀ j ∈ Iw a₀ T g i, 1 ≤ j ∧ j < L := by
    intro i hi j hj; simp only [Iw, mem_Ico] at hj; interval_cases i <;> omega
  have hdisj : Disjoint (Iw a₀ T g 0) (Iw a₀ T g 1) := by
    rw [disjoint_left]; intro j h0 h1; simp only [Iw, mem_Ico] at h0 h1; omega
  have hcard : ∀ i, (Iw a₀ T g i).card ≤ g := fun i => by simp [Iw]
  have hSW : ∑ u ∈ O, ‖Gr2 n L b a₀ T g α β u‖ ^ 2 ≤ X / 2 * κ ^ 2 := by
    have := OsetB_Wt hnL (by omega) (hB 0 (by norm_num)) (hB 1 (by norm_num)) hdisj (hcard 0) (hcard 1) hβ
    have hk : (2 * π * β) ^ 4 * ((g : ℕ) : ℝ) ^ 2 = κ ^ 2 := by simp only [κ]; ring
    rw [hk] at this
    exact (sum_le_sum fun u _ => normsq_Gr2_le n L b a₀ T g α β u).trans this
  have hO : O ⊆ (range (2 ^ L)).filter (fun u => u % 2 = 1) := by
    intro u hu; simp only [O, D5EveryGRH2.Oset, mem_filter, mem_range] at hu ⊢
    exact ⟨by omega, hu.2⟩
  have hout : ∀ u ∈ (range (2 ^ L)).filter (fun u => u % 2 = 1), u ∉ O → Gr2 n L b a₀ T g α β u = 0 := by
    intro u hu hnO
    simp only [O, D5EveryGRH2.Oset, mem_filter, mem_range, not_and] at hu hnO
    exact Gr2_zero hnL hrun α β hu.1 (by by_contra h; exact hnO (by omega) hu.2)
  have hodd : ∑ u ∈ (range (2 ^ L)).filter (fun u => u % 2 = 1), Gr2 n L b a₀ T g α β u =
      ∑ u ∈ O, Gr2 n L b a₀ T g α β u := (sum_subset hO hout).symm
  have hoddΛ : ∑ u ∈ (range (2 ^ L)).filter (fun u => u % 2 = 1), (Λ u : ℂ) * Gr2 n L b a₀ T g α β u =
      ∑ u ∈ O, (Λ u : ℂ) * Gr2 n L b a₀ T g α β u :=
    (sum_subset hO fun u hu hnO => by rw [hout u hu hnO, mul_zero]).symm
  -- (c) primes
  set P := ∑ u ∈ O, Λ u * ‖Gr2 n L b a₀ T g α β u‖
  have hP0 : 0 ≤ P := sum_nonneg fun u _ => mul_nonneg vonMangoldt_nonneg (norm_nonneg _)
  have hΛsq : ∑ u ∈ O, (Λ u) ^ 2 ≤ 7 / 6 * (2 ^ L * L) := by
    refine le_trans ?_ (D3Carries.sum_vonMangoldt_sq_le_seven_sixths hL13)
    apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => sq_nonneg _)
    intro u hu; simp only [O, D5EveryGRH2.Oset, mem_filter, mem_range, mem_Icc] at hu ⊢
    constructor <;> omega
  have hPsq : P ^ 2 ≤ (X * Real.sqrt L * κ) ^ 2 := by
    have h := sum_mul_sq_le_sq_mul_sq O (fun u => Λ u) (fun u => ‖Gr2 n L b a₀ T g α β u‖)
    have hL0 : (0 : ℝ) ≤ L := by positivity
    calc P ^ 2 ≤ (∑ u ∈ O, Λ u ^ 2) * ∑ u ∈ O, ‖Gr2 n L b a₀ T g α β u‖ ^ 2 := h
      _ ≤ (7 / 6 * (X * L)) * (X / 2 * κ ^ 2) :=
          mul_le_mul hΛsq hSW (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
      _ ≤ X ^ 2 * L * κ ^ 2 := by
          nlinarith [mul_nonneg (mul_nonneg (sq_nonneg X) hL0) (sq_nonneg κ)]
      _ = (X * Real.sqrt L * κ) ^ 2 := by
          rw [show (X * Real.sqrt L * κ) ^ 2 = X ^ 2 * (Real.sqrt L) ^ 2 * κ ^ 2 by ring,
            Real.sq_sqrt hL0]
  have hP := le_of_sq_le (by positivity) hPsq
  -- (d) odd integers
  set Q := ∑ u ∈ O, ‖Gr2 n L b a₀ T g α β u‖
  have hQsq : Q ^ 2 ≤ (X / 2 * κ) ^ 2 := by
    have h := sum_mul_sq_le_sq_mul_sq O (fun _ => (1 : ℝ)) (fun u => ‖Gr2 n L b a₀ T g α β u‖)
    simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at h
    have hc := D5EveryGRH3.card_Oset_le (n := n) (L := L) hnL (by omega)
    calc Q ^ 2 ≤ (O.card : ℝ) * ∑ u ∈ O, ‖Gr2 n L b a₀ T g α β u‖ ^ 2 := h
      _ ≤ (X / 2) * (X / 2 * κ ^ 2) := mul_le_mul hc hSW (sum_nonneg fun _ _ => sq_nonneg _)
          (by positivity)
      _ = (X / 2 * κ) ^ 2 := by ring
  have hQ := le_of_sq_le (by positivity) hQsq
  -- (e) even
  have heven : ‖∑ u ∈ (range (2 ^ L)).filter (fun u => ¬ u % 2 = 1), (Λ u : ℂ) * Gr2 n L b a₀ T g α β u‖ ≤
      4 * (L + 1) := by
    refine (norm_sum_le _ _).trans ?_
    have hs : ∑ u ∈ (range (2 ^ L)).filter (fun u => ¬ u % 2 = 1), ‖(Λ u : ℂ) * Gr2 n L b a₀ T g α β u‖ ≤
        ∑ u ∈ (range (2 * 2 ^ L)).filter (fun u => u % 2 = 0), 4 * Λ u := by
      refine (sum_le_sum fun u _ => ?_).trans (sum_le_sum_of_subset_of_nonneg ?_ fun u _ _ =>
        mul_nonneg (by norm_num) vonMangoldt_nonneg)
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg vonMangoldt_nonneg]
        nlinarith [norm_Gr2_le n L b a₀ T g α β u, vonMangoldt_nonneg (n := u)]
      · intro u hu; simp only [mem_filter, mem_range] at hu ⊢; omega
    refine hs.trans ?_
    rw [← mul_sum]
    have := D5EveryGRH.even_vonMangoldt_sum L
    have := Real.log_two_lt_d9
    have : (0 : ℝ) ≤ L := by positivity
    nlinarith
  -- assemble
  unfold Delta
  rw [← sum_filter_add_sum_filter_not (range (2 ^ L)) (fun u => u % 2 = 1), hoddΛ, hodd]
  have hnP : ‖∑ u ∈ O, (Λ u : ℂ) * Gr2 n L b a₀ T g α β u‖ ≤ P := by
    refine (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun u _ => ?_))
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg vonMangoldt_nonneg]
  have hnQ : ‖∑ u ∈ O, Gr2 n L b a₀ T g α β u‖ ≤ Q := norm_sum_le _ _
  calc _ ≤ ‖∑ u ∈ O, (Λ u : ℂ) * Gr2 n L b a₀ T g α β u +
          ∑ u ∈ (range (2 ^ L)).filter (fun u => ¬ u % 2 = 1), (Λ u : ℂ) * Gr2 n L b a₀ T g α β u‖ +
        ‖2 * ∑ u ∈ O, Gr2 n L b a₀ T g α β u‖ := norm_sub_le _ _
    _ ≤ (P + 4 * (L + 1)) + 2 * Q := by
        rw [norm_mul, Complex.norm_ofNat]
        have := norm_add_le (∑ u ∈ O, (Λ u : ℂ) * Gr2 n L b a₀ T g α β u)
          (∑ u ∈ (range (2 ^ L)).filter (fun u => ¬ u % 2 = 1), (Λ u : ℂ) * Gr2 n L b a₀ T g α β u)
        linarith
    _ ≤ _ := by simp only [X] at hP hQ; nlinarith


theorem ign_comb2 {L a g : ℕ} {P Q R : ℕ → ℂ} (α β : ℝ) (hP : D5EveryGRH.IgnoresWindow L a g P)
    (hQ : D5EveryGRH.IgnoresWindow L a g Q) (hR : D5EveryGRH.IgnoresWindow L a g R) :
    D5EveryGRH.IgnoresWindow L a g (fun u => P u * ee (α * (Q u).re + β * (R u).re)) := by
  intro u u' hu hu' h1 h2
  simp only [hP u u' hu hu' h1 h2, hQ u u' hu hu' h1 h2, hR u u' hu hu' h1 h2]

/-- The three proper-subset terms of `prop:e2a-cs1`, by Proposition `prop:e2a-gap`. -/
theorem gap_FF2 {C_P : ℝ} (hP : D5EveryGRH.Pra2 C_P) {n L b a₀ T g : ℕ} (hL2 : 2 ≤ L) (hg : 1 ≤ g)
    (hb : b ≤ 1) (hrun : RunAt n b a₀ T g) (ha₀ : 1 ≤ a₀) (htop : a₀ + T + 2 * g ≤ L) (α β : ℝ)
    {i : ℕ} (hi : i < 2) {R : ℕ → ℂ} (hR : D5EveryGRH.IgnoresWindow L (a₀ + T + i * g) g R) :
    ‖Delta L (FF2 n L b a₀ T α β (PQ2 n L b a₀ T g) R)‖ ≤
      2 * D5EveryGRH.CG C_P * L * (2 ^ L : ℝ) * (2 : ℝ) ^ (-(g : ℝ) / 3) := by
  obtain ⟨hΨ, hQ, -⟩ := ign2 (n := n) hb hrun hi htop
  have hign := ign_comb2 α β hΨ hQ hR
  exact D5EveryGRH.prop_gap hP hL2 (by omega) hg (by interval_cases i <;> omega) _ (fun u _ => by
    unfold FF2; rw [norm_mul, norm_ee, mul_one]; exact norm_Psi2_le n L b a₀ T u) hign

/-- **Proposition `prop:e2a-cs1`** (`r = 2`, `E_gap` from Proposition `prop:e2a-gap`), pointwise: for
`n < 2^L` with a run of the digit `b` on `[a₀, a₀ + T + 2g)`, `a₀ ≥ 1`, `L ≥ 13`, `g ≥ 1`, and
`α = h + β` with `2h ∈ ℤ`, `|β| ≤ 1/4`,
`|S_n(α) - S_{n,odd}(α)| ≤ 3·2C_G L 2^L 2^{-g/3} + 2^L(√L+1)(2πβ)² g + 4(L+1) + (L+2) 2^{L-T}`. -/
theorem cs1_2 {C_P : ℝ} (hP : D5EveryGRH.Pra2 C_P) {n L b a₀ T g : ℕ} (hnL : n < 2 ^ L)
    (hL13 : 13 ≤ L) (hg : 1 ≤ g) (hb : b ≤ 1) (hrun : RunAt n b a₀ T g) (ha₀ : 1 ≤ a₀)
    (htop : a₀ + T + 2 * g ≤ L) {α β h : ℝ} (hαβ : α = h + β) {k : ℤ} (hk : 2 * h = k)
    (hβ : |β| ≤ 1 / 4) :
    ‖Sn n α - D5EveryGRH.Sodd n α‖ ≤
      3 * (2 * D5EveryGRH.CG C_P * L * (2 ^ L : ℝ) * (2 : ℝ) ^ (-(g : ℝ) / 3)) +
      (2 ^ L * Real.sqrt L * ((2 * π * β) ^ 2 * (g : ℝ)) +
        2 ^ L * ((2 * π * β) ^ 2 * (g : ℝ)) + 4 * (L + 1)) +
      ((L : ℝ) + 2) * 2 ^ (L - T) := by
  have hexc := exc_bound2 (b := b) (a₀ := a₀) (T := T) (g := g) hnL hrun α
  have hE : (Ecard2 L b a₀ T : ℝ) ≤ 2 ^ (L - T) := by exact_mod_cast Ecard2_le (by omega)
  have hD : Delta L (fun u => Psi2 n L b a₀ T u * ee (α * (D5TheoremG.Dz n u : ℝ))) =
      Delta L (FF2 n L b a₀ T α β (PQ2 n L b a₀ T g) (PR2 n L b a₀ T g 0)) +
        Delta L (FF2 n L b a₀ T α β (PQ2 n L b a₀ T g) (PR2 n L b a₀ T g 1)) -
        Delta L (FF2 n L b a₀ T α β (PQ2 n L b a₀ T g) (fun _ => 0)) +
        Delta L (Gr2 n L b a₀ T g α β) := by
    rw [← Delta_comb]; exact Delta_congr fun u hu => expansion2 hb hrun hnL htop hαβ hk hu
  obtain ⟨-, -, h3⟩ := ign2 (n := n) (L := L) (i := 1) hb hrun (by norm_num) htop
  obtain ⟨-, -, h3'⟩ := ign2 (n := n) (L := L) (i := 0) hb hrun (by norm_num) htop
  have g1 := gap_FF2 hP (n := n) (by omega) hg hb hrun ha₀ htop α β (i := 1) (by norm_num)
    (R := PR2 n L b a₀ T g 0) (h3 0 (by norm_num) (by norm_num))
  have g2 := gap_FF2 hP (n := n) (by omega) hg hb hrun ha₀ htop α β (i := 0) (by norm_num)
    (R := PR2 n L b a₀ T g 1) (h3' 1 (by norm_num) (by norm_num))
  have g3 := gap_FF2 hP (n := n) (by omega) hg hb hrun ha₀ htop α β (i := 0) (by norm_num)
    (R := fun _ => 0) ign_const_zero
  have hR := remainder_bound2 hnL hrun ha₀ htop hL13 α hβ
  have hL0 : (0 : ℝ) ≤ L + 2 := by positivity
  have hEx := mul_le_mul_of_nonneg_left hE hL0
  set Z := Delta L (fun u => Psi2 n L b a₀ T u * ee (α * (D5TheoremG.Dz n u : ℝ)))
  have : Sn n α - D5EveryGRH.Sodd n α = ((Sn n α - D5EveryGRH.Sodd n α) - Z) + Z := by ring
  rw [this]
  refine (norm_add_le _ _).trans ?_
  have hZ : ‖Z‖ ≤ 3 * (2 * D5EveryGRH.CG C_P * L * (2 ^ L : ℝ) * (2 : ℝ) ^ (-(g : ℝ) / 3)) +
      (2 ^ L * Real.sqrt L * ((2 * π * β) ^ 2 * (g : ℝ)) +
        2 ^ L * ((2 * π * β) ^ 2 * (g : ℝ)) + 4 * (L + 1)) := by
    rw [hD]
    have t1 := norm_add_le (Delta L (FF2 n L b a₀ T α β (PQ2 n L b a₀ T g) (PR2 n L b a₀ T g 0)) +
        Delta L (FF2 n L b a₀ T α β (PQ2 n L b a₀ T g) (PR2 n L b a₀ T g 1)) -
        Delta L (FF2 n L b a₀ T α β (PQ2 n L b a₀ T g) (fun _ => 0))) (Delta L (Gr2 n L b a₀ T g α β))
    have t2 := norm_sub_le (Delta L (FF2 n L b a₀ T α β (PQ2 n L b a₀ T g) (PR2 n L b a₀ T g 0)) +
        Delta L (FF2 n L b a₀ T α β (PQ2 n L b a₀ T g) (PR2 n L b a₀ T g 1)))
        (Delta L (FF2 n L b a₀ T α β (PQ2 n L b a₀ T g) (fun _ => 0)))
    have t3 := norm_add_le (Delta L (FF2 n L b a₀ T α β (PQ2 n L b a₀ T g) (PR2 n L b a₀ T g 0)))
        (Delta L (FF2 n L b a₀ T α β (PQ2 n L b a₀ T g) (PR2 n L b a₀ T g 1)))
    linarith
  linarith

end Run

/-! ## Part D: the assembly -/

-- A long chain of real inequalities in one declaration: the default heartbeat budget is too small.
set_option maxHeartbeats 2000000 in
/-- The arithmetic of `D5EveryGRH3.peak0_rel`, for any quantity `Z` bounded as in `csr2`: with `ℓ = ⌊log₂ L⌋`, `g = 9ℓ`, `T = 2ℓ`, `r = 2`, for
`L` large in the explicit sense below and `|α| ≤ η = 210 (ln L / L)^{1/2}`,
`840 ln L · |S_n(α) - S_{n,odd}(α)| ≤ ε 2^L`. -/
theorem rel_arith {C_P : ℝ} {ε : ℝ} (hε : 0 < ε) {n : ℕ}
    (h7 : 10 ^ 7 ≤ n.size) (hlog : Real.log n.size / n.size < min 1e-7 (ε / 80640))
    (hpow : (n.size : ℝ) ^ 3 / 2 ^ n.size < min (1 / 8) (ε / 26880))
    (hlog6 : Real.log n.size ^ 6 / n.size < (ε / (4 * 65197440000)) ^ 2)
    (hbig : 161280 * D5EveryGRH.CG C_P / ε ≤ n.size)
    {α : ℝ} (hα : |α| ≤ D5TheoremG.eta 210 n.size) (Z : ℝ)
    (hZ : Z ≤ 3 * (2 * D5EveryGRH.CG C_P * n.size * (2 ^ n.size : ℝ) *
        (2 : ℝ) ^ (-((9 * Nat.log 2 n.size : ℕ) : ℝ) / 3)) +
      (2 ^ n.size * Real.sqrt n.size * ((2 * π * α) ^ 2 * (((9 * Nat.log 2 n.size + 2 * Nat.log 2 n.size : ℕ)) : ℝ)) +
        2 ^ n.size * ((2 * π * α) ^ 2 * (((9 * Nat.log 2 n.size + 2 * Nat.log 2 n.size : ℕ)) : ℝ)) +
        4 * (n.size + 1)) +
      ((n.size : ℝ) + 2) * (2 * 2 ^ (n.size - 2 * Nat.log 2 n.size))) :
    840 * Real.log n.size * Z ≤ ε * 2 ^ n.size := by
  set L := n.size with hLdef
  set ℓ := Nat.log 2 L with hℓdef
  set c := D5EveryGRH.CG C_P
  have hc0 : 0 ≤ c := CG_nonneg C_P
  have hLr : (10 : ℝ) ^ 7 ≤ L := by exact_mod_cast h7
  have hLpos : (0 : ℝ) < L := by linarith
  have hlog1 : Real.log L / L < 1e-7 := lt_of_lt_of_le hlog (min_le_left _ _)
  have hlog2 : Real.log L / L < ε / 80640 := lt_of_lt_of_le hlog (min_le_right _ _)
  have hpow1 : (L : ℝ) ^ 3 / 2 ^ L < 1 / 8 := lt_of_lt_of_le hpow (min_le_left _ _)
  have hpow2 : (L : ℝ) ^ 3 / 2 ^ L < ε / 26880 := lt_of_lt_of_le hpow (min_le_right _ _)
  obtain ⟨hη1, -, -⟩ := D5EveryGRH2.middle_large h7 hlog1 hpow1
  set η := D5TheoremG.eta 210 L
  have hη0 : 0 ≤ η := D5TheoremG.eta_nonneg L
  have hpi3 := Real.pi_gt_three
  have hpi4 := Real.pi_lt_four
  have hα4 : |α| ≤ 1 / 4 := by nlinarith
  -- logarithms
  set lg := Real.log L
  have hl1 : 1 ≤ lg := by
    rw [show (1 : ℝ) = Real.log (Real.exp 1) by simp]
    exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hlL : lg ≤ L := by linarith [Real.log_le_sub_one_of_pos hLpos]
  -- `ℓ`
  have hL0 : L ≠ 0 := by omega
  have h2ℓ : 2 ^ ℓ ≤ L := Nat.pow_log_le_self 2 hL0
  have h2ℓ' : L < 2 ^ (ℓ + 1) := Nat.lt_pow_succ_log_self (by norm_num) L
  have h2ℓR : (L : ℝ) / 2 ≤ 2 ^ ℓ := by
    have : (L : ℝ) < 2 ^ (ℓ + 1) := by exact_mod_cast h2ℓ'
    rw [pow_succ] at this; linarith
  have hℓl : (ℓ : ℝ) ≤ 2 * lg := by
    have h := Real.log_le_log (by positivity) (show ((2 ^ ℓ : ℕ) : ℝ) ≤ L by exact_mod_cast h2ℓ)
    push_cast at h; rw [Real.log_pow] at h
    have := Real.log_two_gt_d9
    nlinarith
  have hℓ1 : 1 ≤ ℓ := by
    rw [hℓdef]; exact Nat.le_log_of_pow_le (by norm_num) (by omega)
  have hlsmall : lg ≤ 1e-7 * L := by rw [div_lt_iff₀ hLpos] at hlog1; linarith
  have hgT : 1 + 2 * (9 * ℓ + 2 * ℓ) ≤ L := by
    have : (1 : ℝ) + 2 * (9 * ℓ + 2 * ℓ) ≤ L := by nlinarith
    exact_mod_cast this
  -- the pointwise bound of `prop:e2a-csr`
  have hcsr := hZ
  set X : ℝ := 2 ^ L
  have hXpos : 0 < X := by positivity
  -- term 1
  have hrp : (2 : ℝ) ^ (-((9 * ℓ : ℕ) : ℝ) / 3) = 1 / ((2 : ℝ) ^ ℓ) ^ 3 := by
    rw [show -((9 * ℓ : ℕ) : ℝ) / 3 = -((3 * ℓ : ℕ) : ℝ) by push_cast; ring, Real.rpow_neg (by norm_num),
      Real.rpow_natCast, ← pow_mul, one_div]; ring_nf
  have hL3 : (L : ℝ) ^ 3 / 8 ≤ ((2 : ℝ) ^ ℓ) ^ 3 := by
    have hL2 : (0 : ℝ) ≤ (L : ℝ) / 2 := by positivity
    have := pow_le_pow_left₀ hL2 h2ℓR 3
    rw [div_pow] at this; norm_num at this; linarith
  have ht1 : 3 * (2 * c * L * X * (2 : ℝ) ^ (-((9 * ℓ : ℕ) : ℝ) / 3)) ≤ 48 * c * X / L ^ 2 := by
    rw [hrp]
    have hp : 0 < ((2 : ℝ) ^ ℓ) ^ 3 := by positivity
    rw [show 3 * (2 * c * L * X * (1 / ((2 : ℝ) ^ ℓ) ^ 3)) = 6 * c * L * X / ((2 : ℝ) ^ ℓ) ^ 3 by ring,
      div_le_div_iff₀ hp (by positivity)]
    have : 6 * c * L * X * L ^ 2 * 8 ≤ 48 * c * X * (L ^ 3) := by nlinarith [mul_nonneg hc0 hXpos.le]
    nlinarith [mul_le_mul_of_nonneg_left hL3 (by positivity : (0 : ℝ) ≤ 48 * c * X)]
  -- term 2
  have hηsq : η ^ 2 = 210 ^ 2 * (lg / L) := D5TheoremG.eta_sq L
  have hα2 : (2 * π * α) ^ 2 ≤ 4 * π ^ 2 * η ^ 2 := by
    have : α ^ 2 ≤ η ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hα 2
    have e : (2 * π * α) ^ 2 = 4 * π ^ 2 * α ^ 2 := by ring
    rw [e]; exact mul_le_mul_of_nonneg_left this (by positivity)
  have hκ : (2 * π * α) ^ 2 * (((9 * ℓ + 2 * ℓ : ℕ)) : ℝ) ≤ 40 * 44100 * 22 * lg ^ 2 / L := by
    push_cast
    have h1 : (2 * π * α) ^ 2 ≤ 40 * 44100 * lg / L := by
      rw [hηsq] at hα2
      have : π ^ 2 ≤ 10 := by
        have hp := Real.pi_lt_d2; have hp0 := Real.pi_pos
        calc π ^ 2 = π * π := sq π
          _ ≤ 3.15 * 3.15 := mul_le_mul hp.le hp.le hp0.le (by norm_num)
          _ ≤ 10 := by norm_num
      calc (2 * π * α) ^ 2 ≤ 4 * π ^ 2 * (210 ^ 2 * (lg / L)) := hα2
        _ ≤ 4 * 10 * (210 ^ 2 * (lg / L)) := by
            have : 0 ≤ 210 ^ 2 * (lg / L) := by positivity
            nlinarith
        _ = 40 * 44100 * lg / L := by ring
    have h2 : (9 * (ℓ : ℝ) + 2 * ℓ) ≤ 22 * lg := by linarith
    calc (2 * π * α) ^ 2 * (9 * (ℓ : ℝ) + 2 * ℓ) ≤ (40 * 44100 * lg / L) * (22 * lg) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = 40 * 44100 * 22 * lg ^ 2 / L := by ring
  have hsq1 : 1 ≤ Real.sqrt L := by rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by linarith)
  have hκ0 : 0 ≤ (2 * π * α) ^ 2 * (((9 * ℓ + 2 * ℓ : ℕ)) : ℝ) := by positivity
  have ht2 : X * Real.sqrt L * ((2 * π * α) ^ 2 * (((9 * ℓ + 2 * ℓ : ℕ)) : ℝ)) +
      X * ((2 * π * α) ^ 2 * (((9 * ℓ + 2 * ℓ : ℕ)) : ℝ)) ≤
      2 * X * Real.sqrt L * (40 * 44100 * 22 * lg ^ 2 / L) := by
    have h1 := mul_le_mul_of_nonneg_left hκ (by positivity : (0 : ℝ) ≤ X * Real.sqrt L)
    have h2 := mul_le_mul_of_nonneg_left hsq1 (mul_nonneg hXpos.le hκ0)
    linarith
  -- term 4
  have hT : (2 : ℝ) ^ (L - 2 * ℓ) ≤ 4 * X / L ^ 2 := by
    have hTL : 2 * ℓ ≤ L := by omega
    have he : (2 : ℝ) ^ (L - 2 * ℓ) * ((2 : ℝ) ^ ℓ) ^ 2 = X := by
      rw [← pow_mul, ← pow_add]; congr 1; omega
    have hL2 : (0 : ℝ) ≤ (L : ℝ) / 2 := by positivity
    have hsq : ((L : ℝ) / 2) ^ 2 ≤ ((2 : ℝ) ^ ℓ) ^ 2 := pow_le_pow_left₀ hL2 h2ℓR 2
    rw [le_div_iff₀ (by positivity)]
    have h0 : (0 : ℝ) ≤ (2 : ℝ) ^ (L - 2 * ℓ) := by positivity
    have h1 := mul_le_mul_of_nonneg_left hsq h0
    rw [he] at h1
    have e2 : (2 : ℝ) ^ (L - 2 * ℓ) * ((L : ℝ) / 2) ^ 2 = (2 : ℝ) ^ (L - 2 * ℓ) * (L : ℝ) ^ 2 / 4 := by ring
    rw [e2] at h1
    linarith
  have ht4 : ((L : ℝ) + 2) * (2 * (2 : ℝ) ^ (L - 2 * ℓ)) ≤ 24 * X / L := by
    have := mul_le_mul_of_nonneg_left hT (by positivity : (0 : ℝ) ≤ 2 * ((L : ℝ) + 2))
    have h3 : 2 * ((L : ℝ) + 2) * (4 * X / L ^ 2) ≤ 24 * X / L := by
      rw [show 2 * ((L : ℝ) + 2) * (4 * X / L ^ 2) = 8 * ((L : ℝ) + 2) * X / L ^ 2 by ring,
        div_le_div_iff₀ (by positivity) hLpos]
      have hh : (L : ℝ) + 2 ≤ 3 * L := by linarith
      have := mul_le_mul_of_nonneg_left hh (by positivity : (0 : ℝ) ≤ 8 * X * L)
      have e : 24 * X * (L : ℝ) ^ 2 = 8 * X * L * (3 * L) := by ring
      rw [e]; linarith
    linarith
  -- assemble the pointwise bound
  have hB : Z ≤ 48 * c * X / L ^ 2 +
      2 * X * Real.sqrt L * (40 * 44100 * 22 * lg ^ 2 / L) + 4 * (L + 1) + 24 * X / L := by
    push_cast at hcsr
    push_cast at ht1 ht2 ht4
    linarith [hcsr]
  have hlg0 : 0 ≤ lg := by linarith
  have hρ : 0 ≤ 840 * lg := by positivity
  -- each term against `ε X / 4`
  have e1 : 840 * lg * (48 * c * X / L ^ 2) ≤ ε * X / 4 := by
    have hcL : 161280 * c ≤ ε * L := by rw [div_le_iff₀ hε] at hbig; linarith
    have a : 840 * lg * (48 * c * X / L ^ 2) = 40320 * c * X * lg / L ^ 2 := by ring
    rw [a, div_le_iff₀ (by positivity)]
    have b : 40320 * c * X * lg ≤ 40320 * c * X * L := mul_le_mul_of_nonneg_left hlL (by positivity)
    have b2 : 40320 * c * X * L * 4 ≤ ε * L * X * L := by
      have := mul_le_mul_of_nonneg_right hcL (by positivity : (0 : ℝ) ≤ X * L)
      linarith
    have e : ε * X / 4 * (L : ℝ) ^ 2 = ε * L * X * L / 4 := by ring
    rw [e]; linarith
  have e2 : 840 * lg * (2 * X * Real.sqrt L * (40 * 44100 * 22 * lg ^ 2 / L)) ≤ ε * X / 4 := by
    set k := ε / (4 * 65197440000)
    have hk : 0 < k := by positivity
    have h6 : lg ^ 6 ≤ (k * Real.sqrt L) ^ 2 := by
      rw [div_lt_iff₀ hLpos] at hlog6
      rw [mul_pow, Real.sq_sqrt hLpos.le]; linarith
    have h3 : lg ^ 3 ≤ k * Real.sqrt L := by
      apply le_of_sq_le (by positivity); rw [← pow_mul]; exact h6
    have hs : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hLpos.le
    have a : 840 * lg * (2 * X * Real.sqrt L * (40 * 44100 * 22 * lg ^ 2 / L)) =
        65197440000 * X * (lg ^ 3 * Real.sqrt L) / L := by ring
    rw [a, div_le_iff₀ hLpos]
    have b : lg ^ 3 * Real.sqrt L ≤ k * Real.sqrt L * Real.sqrt L :=
      mul_le_mul_of_nonneg_right h3 (Real.sqrt_nonneg _)
    rw [mul_assoc k, hs] at b
    have b2 := mul_le_mul_of_nonneg_left b (by positivity : (0 : ℝ) ≤ 65197440000 * X)
    have e : 65197440000 * X * (k * L) = ε * X / 4 * L := by simp only [k]; field_simp
    linarith
  have e3 : 840 * lg * (4 * ((L : ℝ) + 1)) ≤ ε * X / 4 := by
    have h1 : 26880 * (L : ℝ) ^ 3 ≤ ε * X := by
      rw [div_lt_iff₀ hXpos] at hpow2; linarith
    have h2 : 840 * lg * (4 * ((L : ℝ) + 1)) ≤ 6720 * (L : ℝ) ^ 3 := by
      have a : lg * ((L : ℝ) + 1) ≤ L * (2 * L) := mul_le_mul hlL (by linarith) (by positivity) (by positivity)
      have b : (L : ℝ) * (2 * L) * 1 ≤ L * (2 * L) * L := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      nlinarith
    linarith
  have e4 : 840 * lg * (24 * X / L) ≤ ε * X / 4 := by
    rw [div_lt_iff₀ hLpos] at hlog2
    have a : 840 * lg * (24 * X / L) = 20160 * X * lg / L := by ring
    rw [a, div_le_iff₀ hLpos]
    have := mul_le_mul_of_nonneg_left hlog2.le (by positivity : (0 : ℝ) ≤ 20160 * X)
    have e : 20160 * X * (ε / 80640 * L) = ε * X / 4 * L := by ring
    linarith
  have hBm := mul_le_mul_of_nonneg_left hB hρ
  have : 840 * lg * (48 * c * X / L ^ 2 + 2 * X * Real.sqrt L * (40 * 44100 * 22 * lg ^ 2 / L) +
      4 * (L + 1) + 24 * X / L) = 840 * lg * (48 * c * X / L ^ 2) +
      840 * lg * (2 * X * Real.sqrt L * (40 * 44100 * 22 * lg ^ 2 / L)) +
      840 * lg * (4 * ((L : ℝ) + 1)) + 840 * lg * (24 * X / L) := by ring
  linarith


-- A long chain of real inequalities in one declaration: the default heartbeat budget is too small.
set_option maxHeartbeats 1000000 in
/-- **Case 1, relative form**: for `n` with `L` large (explicit conditions), `R = 20⌊log₂ L⌋`,
no run longer than `R`, and `‖α - 1/2‖ ≤ 0.04`: `840 ln L · |S_n(α) - S_{n,odd}(α)| ≤ ε 2^L`. -/
theorem case1_rel {ε : ℝ} (hε : 0 < ε) {n : ℕ} (h7 : 10 ^ 7 ≤ n.size)
    (hlog2 : Real.log n.size ^ 2 / n.size < 1e-8)
    (hbig : 17640000 / ε ≤ n.size) (hpow : (n.size : ℝ) ^ 3 / 2 ^ n.size < ε / 10080)
    (hrun : NoRun n n.size (20 * Nat.log 2 n.size)) {α : ℝ} (hα : dnorm (α - 1 / 2) ≤ 0.04) :
    840 * Real.log n.size * ‖Sn n α - D5EveryGRH.Sodd n α‖ ≤ ε * 2 ^ n.size := by
  set L := n.size with hLdef
  set ℓ := Nat.log 2 L with hℓdef
  set lg := Real.log L
  have hLr : (10 : ℝ) ^ 7 ≤ L := by exact_mod_cast h7
  have hLpos : (0 : ℝ) < L := by linarith
  have hl1 : 1 ≤ lg := by
    rw [show (1 : ℝ) = Real.log (Real.exp 1) by simp]
    exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hlL : lg ≤ L := by linarith [Real.log_le_sub_one_of_pos hLpos]
  have hL0 : L ≠ 0 := by omega
  have h2ℓ : 2 ^ ℓ ≤ L := Nat.pow_log_le_self 2 hL0
  have hℓl : (ℓ : ℝ) ≤ 2 * lg := by
    have h := Real.log_le_log (by positivity) (show ((2 ^ ℓ : ℕ) : ℝ) ≤ L by exact_mod_cast h2ℓ)
    push_cast at h; rw [Real.log_pow] at h
    have := Real.log_two_gt_d9
    nlinarith
  have hℓ1 : 1 ≤ ℓ := by rw [hℓdef]; exact Nat.le_log_of_pow_le (by norm_num) (by omega)
  have hsq : lg ^ 2 ≤ 1e-8 * L := by rw [div_lt_iff₀ hLpos] at hlog2; linarith
  have hlg_lg2 : lg ≤ lg ^ 2 := by nlinarith
  set R := 20 * ℓ with hRdef
  have hR1 : 1 ≤ R := by omega
  have hRr : (R : ℝ) ≤ 40 * lg := by rw [hRdef]; push_cast; linarith
  -- the primes
  have hkey : 6 * lg * (88800 * ((R : ℝ) + 5)) ≤ ((L : ℝ) - 2) * Real.log 2 := by
    have h1 : (R : ℝ) + 5 ≤ 45 * lg := by linarith
    have h2 : 6 * lg * (88800 * ((R : ℝ) + 5)) ≤ 6 * lg * (88800 * (45 * lg)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have := Real.log_two_gt_d9
    nlinarith
  have hSn := D5EveryGRH4.norm_Sn_case1 (n := n) (R := R) (by omega) hR1 hrun hkey hα
  have hnX : (n : ℝ) ≤ 2 ^ L := by exact_mod_cast (Nat.lt_size_self n).le
  have hX : (0 : ℝ) < 2 ^ L := by positivity
  have hSn' : ‖Sn n α‖ ≤ 7000 * (2 ^ L : ℝ) / L ^ 2 := by
    refine hSn.trans ?_
    have e : 7000 * (L : ℝ) ^ 4 * (n / (L : ℝ) ^ 6) = 7000 * n / L ^ 2 := by field_simp
    rw [e]; apply div_le_div_of_nonneg_right _ (by positivity); linarith
  -- the odd integers
  have hSo := norm_Sodd_case1 (Nat.lt_size_self n) hR1 hrun hα
  set S := (L / 2 - 1) / ((R - 1) / 2 + 3)
  set B := (R - 1) / 2 + 3
  have hB43 : (B : ℝ) ≤ 43 * lg := by
    have : B ≤ R + 3 := by omega
    have : (B : ℝ) ≤ R + 3 := by exact_mod_cast this
    linarith
  have hS : 320 * lg ≤ S := by
    have hdm := Nat.div_add_mod (L / 2 - 1) B
    have hmod := Nat.mod_lt (L / 2 - 1) (show 0 < B by omega)
    have hlt : L / 2 - 1 < B * (S + 1) := by
      have : B * S = B * ((L / 2 - 1) / B) := rfl
      nlinarith
    have hltR : (L : ℝ) / 2 - 2 < B * (S + 1) := by
      have h1 : ((L / 2 - 1 : ℕ) : ℝ) < (B * (S + 1) : ℕ) := by exact_mod_cast hlt
      have h2 : (L : ℝ) / 2 - 2 ≤ ((L / 2 - 1 : ℕ) : ℝ) := by
        have : L ≤ 2 * (L / 2) + 1 := by omega
        have : (L : ℝ) ≤ 2 * ((L / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast this
        rw [Nat.cast_sub (by omega)]; push_cast; linarith
      push_cast at h1; linarith
    by_contra hc
    push Not at hc
    have : (B : ℝ) * (S + 1) ≤ 43 * lg * (320 * lg + 1) :=
      mul_le_mul hB43 (by linarith) (by positivity) (by positivity)
    nlinarith
  have hq : ((159 : ℝ) / 160) ^ S ≤ 1 / (L : ℝ) ^ 2 := by
    have h1 : (159 : ℝ) / 160 ≤ Real.exp (-(1 / 160)) := by
      have := Real.add_one_le_exp (-(1 / 160 : ℝ)); linarith
    have h2 : ((159 : ℝ) / 160) ^ S ≤ Real.exp (-(1 / 160)) ^ S := pow_le_pow_left₀ (by norm_num) h1 S
    rw [← Real.exp_nat_mul] at h2
    have h3 : Real.exp (S * -(1 / 160)) ≤ Real.exp (-(2 * lg)) := Real.exp_le_exp.2 (by linarith)
    have h4 : Real.exp (-(2 * lg)) = 1 / (L : ℝ) ^ 2 := by
      rw [Real.exp_neg, show 2 * lg = Real.log ((L : ℝ) ^ 2) by rw [Real.log_pow]; push_cast; ring,
        Real.exp_log (by positivity), one_div]
    linarith
  have hSo' : ‖D5EveryGRH.Sodd n α‖ ≤ 2 * (2 ^ L / (L : ℝ) ^ 2) + 2 := by
    refine hSo.trans ?_
    have := mul_le_mul_of_nonneg_left hq hX.le
    rw [mul_one_div] at this; linarith
  -- assemble
  have hn := norm_sub_le (Sn n α) (D5EveryGRH.Sodd n α)
  have hε1 : 17640000 ≤ ε * L := by rw [div_le_iff₀ hε] at hbig; linarith
  have hp : 10080 * (L : ℝ) ^ 3 ≤ ε * 2 ^ L := by rw [div_lt_iff₀ hX] at hpow; linarith
  have hL3 : (L : ℝ) ≤ L ^ 3 := by nlinarith
  have hlg0 : 0 ≤ lg := by linarith
  have t1 : 840 * lg * (7000 * (2 ^ L : ℝ) / L ^ 2) ≤ ε * 2 ^ L / 3 := by
    rw [show 840 * lg * (7000 * (2 ^ L : ℝ) / L ^ 2) = 5880000 * 2 ^ L * lg / L ^ 2 by ring,
      div_le_iff₀ (by positivity)]
    have a : 5880000 * (2 : ℝ) ^ L * lg ≤ 5880000 * 2 ^ L * L := mul_le_mul_of_nonneg_left hlL (by positivity)
    have b : 5880000 * (2 : ℝ) ^ L * L * 3 ≤ ε * L * 2 ^ L * L := by
      have := mul_le_mul_of_nonneg_right hε1 (by positivity : (0 : ℝ) ≤ 2 ^ L * L); nlinarith
    have e : ε * 2 ^ L / 3 * (L : ℝ) ^ 2 = ε * L * 2 ^ L * L / 3 := by ring
    rw [e]; linarith
  have t2 : 840 * lg * (2 * (2 ^ L / (L : ℝ) ^ 2) + 2) ≤ ε * 2 ^ L / 3 := by
    have a : 840 * lg * (2 * (2 ^ L / (L : ℝ) ^ 2)) ≤ ε * 2 ^ L / 6 := by
      rw [show 840 * lg * (2 * (2 ^ L / (L : ℝ) ^ 2)) = 1680 * 2 ^ L * lg / L ^ 2 by ring,
        div_le_iff₀ (by positivity)]
      have a1 : 1680 * (2 : ℝ) ^ L * lg ≤ 1680 * 2 ^ L * L := mul_le_mul_of_nonneg_left hlL (by positivity)
      have b1 : 1680 * (2 : ℝ) ^ L * L * 6 ≤ ε * L * 2 ^ L * L := by
        have := mul_le_mul_of_nonneg_right hε1 (by positivity : (0 : ℝ) ≤ 2 ^ L * L); nlinarith
      have e : ε * 2 ^ L / 6 * (L : ℝ) ^ 2 = ε * L * 2 ^ L * L / 6 := by ring
      rw [e]; linarith
    have b : 840 * lg * 2 ≤ ε * 2 ^ L / 6 := by nlinarith
    linarith
  have hsum : 840 * lg * ‖Sn n α - D5EveryGRH.Sodd n α‖ ≤
      840 * lg * (7000 * (2 ^ L : ℝ) / L ^ 2) + 840 * lg * (2 * (2 ^ L / (L : ℝ) ^ 2) + 2) := by
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  linarith

/-- A failure of `NoRun` is a run: `R + 1` equal digits at `p, …, p + R`. -/
theorem run_of_not_NoRun {n Q R : ℕ} (h : ¬ NoRun n Q R) :
    ∃ p, p + R < Q ∧ ∀ j, p ≤ j → j ≤ p + R → bit n j = bit n p := by
  unfold NoRun at h
  push Not at h
  obtain ⟨p, hp, hall⟩ := h
  refine ⟨p, hp, fun j h1 h2 => ?_⟩
  induction j, h1 using Nat.le_induction with
  | base => rfl
  | succ j hj ih => rw [← hall j hj (by omega), ih (by omega)]

-- A long chain of real inequalities in one declaration: the default heartbeat budget is too small.
set_option maxHeartbeats 1000000 in
/-- **Peak ½, pointwise in relative form** (D5 §13, proof of `thm:e2a-every`, item 2): for `L`
large (explicit conditions) and `|α - h| ≤ η`, `h = ±1/2`:
`840 ln L · |S_n(α) - S_{n,odd}(α)| ≤ ε 2^L`. Case 1 (no run longer than `R = 20⌊log₂ L⌋`):
`case1_rel`; Case 2: `cs1_2` and the arithmetic `rel_arith`. -/
theorem peakHalf_rel {C_P : ℝ} (hP : D5EveryGRH.Pra2 C_P) {ε : ℝ} (hε : 0 < ε) {n : ℕ}
    (h7 : 10 ^ 7 ≤ n.size) (hlog : Real.log n.size / n.size < min 1e-7 (ε / 80640))
    (hpow : (n.size : ℝ) ^ 3 / 2 ^ n.size < min (1 / 8) (ε / 26880))
    (hlog6 : Real.log n.size ^ 6 / n.size < (ε / (4 * 65197440000)) ^ 2)
    (hbig : 161280 * D5EveryGRH.CG C_P / ε ≤ n.size)
    (hlog2 : Real.log n.size ^ 2 / n.size < 1e-8)
    (hbig2 : 17640000 / ε ≤ n.size) (hpow2 : (n.size : ℝ) ^ 3 / 2 ^ n.size < ε / 10080)
    {α h : ℝ} (hh : h = 1 / 2 ∨ h = -1 / 2) (hα : |α - h| ≤ D5TheoremG.eta 210 n.size) :
    840 * Real.log n.size * ‖Sn n α - D5EveryGRH.Sodd n α‖ ≤ ε * 2 ^ n.size := by
  set L := n.size with hLdef
  set ℓ := Nat.log 2 L with hℓdef
  set η := D5TheoremG.eta 210 L
  have hLr : (10 : ℝ) ^ 7 ≤ L := by exact_mod_cast h7
  have hLpos : (0 : ℝ) < L := by linarith
  have hl1 : 1 ≤ Real.log L := by
    rw [show (1 : ℝ) = Real.log (Real.exp 1) by simp]
    exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hη0 : 0 ≤ η := D5TheoremG.eta_nonneg L
  have hηsmall : η ≤ 0.04 := by
    have hsq : η ^ 2 ≤ 0.04 ^ 2 := by
      rw [D5TheoremG.eta_sq]
      have h1 : Real.log L ≤ Real.log L ^ 2 := by nlinarith
      have h2 : Real.log L / L ≤ Real.log L ^ 2 / L := div_le_div_of_nonneg_right h1 hLpos.le
      nlinarith
    nlinarith
  by_cases hrun : NoRun n L (20 * ℓ)
  · -- Case 1
    have hd : dnorm (α - 1 / 2) ≤ 0.04 := by
      rcases hh with rfl | rfl
      · have := dnorm_le_int (α - 1 / 2) 0
        simp only [Int.cast_zero, sub_zero] at this; linarith
      · have := dnorm_le_int (α - 1 / 2) (-1)
        rw [show α - 1 / 2 - ((-1 : ℤ) : ℝ) = α - -1 / 2 by push_cast; ring] at this; linarith
    exact case1_rel hε h7 hlog2 hbig2 hpow2 hrun hd
  · -- Case 2
    obtain ⟨p, hp, hall⟩ := run_of_not_NoRun hrun
    have hrunAt : RunAt n (bit n p) (p + 1) (2 * ℓ) (9 * ℓ) := fun j h1 h2 => hall j (by omega) (by omega)
    have hL0 : L ≠ 0 := by omega
    have hℓ1 : 1 ≤ ℓ := by rw [hℓdef]; exact Nat.le_log_of_pow_le (by norm_num) (by omega)
    obtain ⟨k, hk⟩ : ∃ k : ℤ, 2 * h = k := by
      rcases hh with rfl | rfl
      · exact ⟨1, by norm_num⟩
      · exact ⟨-1, by norm_num⟩
    have hpi3 := Real.pi_gt_three
    have hβ4 : |α - h| ≤ 1 / 4 := by linarith
    have hcs := cs1_2 hP (Nat.lt_size_self n) (by omega) (by omega : 1 ≤ 9 * ℓ) (bit_le_one n p)
      hrunAt (by omega) (by omega) (show α = h + (α - h) by ring) hk hβ4
    have hZ := rel_arith (C_P := C_P) hε h7 hlog hpow hlog6 hbig hα ‖Sn n α - D5EveryGRH.Sodd n α‖
    apply hZ
    refine hcs.trans ?_
    have hX : (0 : ℝ) ≤ 2 ^ L := by positivity
    have hκ : (2 * π * (α - h)) ^ 2 * ((9 * ℓ : ℕ) : ℝ) ≤
        (2 * π * (α - h)) ^ 2 * (((9 * ℓ + 2 * ℓ : ℕ)) : ℝ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast (by omega : 9 * ℓ ≤ 9 * ℓ + 2 * ℓ)) (sq_nonneg _)
    have hs := mul_le_mul_of_nonneg_left hκ (by positivity : (0 : ℝ) ≤ 2 ^ L * Real.sqrt L)
    have hs2 := mul_le_mul_of_nonneg_left hκ hX
    have he : ((L : ℝ) + 2) * 2 ^ (L - 2 * ℓ) ≤ ((L : ℝ) + 2) * (2 * 2 ^ (L - 2 * ℓ)) := by
      have : (0 : ℝ) ≤ 2 ^ (L - 2 * ℓ) := by positivity
      nlinarith
    push_cast at hs hs2 ⊢
    linarith

/-- **Peak ½ of the error budget, from [Pra]** (D5 §13, proof of `thm:e2a-every`, item 2):
`D5EveryGRH2.PeakHalfSmall`. Case 1 by Proposition B′ (`UstarFinal.propBp`, unconditional) and the
carry amplitudes of Lemma A′; Case 2 by Proposition `prop:e2a-cs1` (`r = 2`, with Proposition
`prop:e2a-gap`). -/
theorem peakHalfSmall_of_Pra (hPra : D5EveryGRH.Pra) : D5EveryGRH2.PeakHalfSmall := by
  obtain ⟨C_P, hP⟩ := D5EveryGRH.pra2_of_pra hPra
  intro ε hε
  have ev : ∀ᶠ L : ℕ in Filter.atTop, 10 ^ 7 ≤ L ∧ Real.log L / L < min 1e-7 (ε / 80640) ∧
      (L : ℝ) ^ 3 / 2 ^ L < min (1 / 8) (ε / 26880) ∧
      Real.log L ^ 6 / L < (ε / (4 * 65197440000)) ^ 2 ∧
      ⌈161280 * D5EveryGRH.CG C_P / ε⌉₊ ≤ L ∧ Real.log L ^ 2 / L < 1e-8 ∧
      ⌈17640000 / ε⌉₊ ≤ L ∧ (L : ℝ) ^ 3 / 2 ^ L < ε / 10080 := by
    filter_upwards [Filter.eventually_ge_atTop (10 ^ 7),
      D5TheoremG.eventually_log_pow_div 1
        (lt_min (by norm_num : (0 : ℝ) < 1e-7) (by positivity : (0 : ℝ) < ε / 80640)),
      D5TheoremG.eventually_pow_div_two_pow
        (lt_min (by norm_num : (0 : ℝ) < 1 / 8) (by positivity : (0 : ℝ) < ε / 26880)),
      D5TheoremG.eventually_log_pow_div 6 (by positivity : (0 : ℝ) < (ε / (4 * 65197440000)) ^ 2),
      Filter.eventually_ge_atTop ⌈161280 * D5EveryGRH.CG C_P / ε⌉₊,
      D5TheoremG.eventually_log_pow_div 2 (by norm_num : (0 : ℝ) < 1e-8),
      Filter.eventually_ge_atTop ⌈17640000 / ε⌉₊,
      D5TheoremG.eventually_pow_div_two_pow (by positivity : (0 : ℝ) < ε / 10080)]
      with L h1 h2 h3 h4 h5 h6 h7 h8
    exact ⟨h1, by simpa only [pow_one] using h2, h3, h4, h5, h6, h7, h8⟩
  obtain ⟨L₀, hL₀⟩ := Filter.eventually_atTop.1 ev
  refine ⟨L₀, fun n hn => ?_⟩
  obtain ⟨h7, hlog, hpow, hlog6, hbig, hlog2, hbig2, hpow2⟩ := hL₀ _ hn
  have hbig' : 161280 * D5EveryGRH.CG C_P / ε ≤ n.size := (Nat.le_ceil _).trans (by exact_mod_cast hbig)
  have hbig2' : 17640000 / ε ≤ n.size := (Nat.le_ceil _).trans (by exact_mod_cast hbig2)
  set L := n.size with hLdef
  set η := D5TheoremG.eta 210 L
  set lg := Real.log L
  have hLr : (10 : ℝ) ^ 7 ≤ L := by exact_mod_cast h7
  have hLpos : (0 : ℝ) < L := by linarith
  have hlg1 : 1 ≤ lg := by
    rw [show (1 : ℝ) = Real.log (Real.exp 1) by simp]
    exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hX : (0 : ℝ) < 2 ^ L := by positivity
  have hη0 : 0 ≤ η := D5TheoremG.eta_nonneg L
  have hpt : ∀ α h : ℝ, (h = 1 / 2 ∨ h = -1 / 2) → |α - h| ≤ η →
      ‖D5EveryGRH2.fErr n α‖ ≤ ε * 2 ^ L / (840 * lg) := by
    intro α h hh hα
    have hr := peakHalf_rel hP hε h7 hlog hpow hlog6 hbig' hlog2 hbig2' hpow2 hh hα
    rw [le_div_iff₀ (by positivity)]
    have hf : ‖D5EveryGRH2.fErr n α‖ ≤ ‖Sn n α - D5EveryGRH.Sodd n α‖ := by
      unfold D5EveryGRH2.fErr
      rw [Real.norm_eq_abs, ← Complex.sub_re]; exact Complex.abs_re_le_norm _
    nlinarith [mul_le_mul_of_nonneg_left hf (by positivity : (0 : ℝ) ≤ 840 * lg)]
  have hI1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := -1 / 2) (b := -1 / 2 + η)
    (f := D5EveryGRH2.fErr n) (C := ε * 2 ^ L / (840 * lg)) (fun α hα => by
      rw [Set.uIoc_of_le (by linarith)] at hα
      exact hpt α (-1 / 2) (Or.inr rfl) (abs_le.2 ⟨by linarith [hα.1], by linarith [hα.2]⟩))
  have hI2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 1 / 2 - η) (b := 1 / 2)
    (f := D5EveryGRH2.fErr n) (C := ε * 2 ^ L / (840 * lg)) (fun α hα => by
      rw [Set.uIoc_of_le (by linarith)] at hα
      exact hpt α (1 / 2) (Or.inl rfl) (abs_le.2 ⟨by linarith [hα.1], by linarith [hα.2]⟩))
  rw [Real.norm_eq_abs] at hI1 hI2
  rw [show |-1 / 2 + η - -1 / 2| = η by rw [abs_of_nonneg (by linarith)]; ring] at hI1
  rw [show |(1 : ℝ) / 2 - (1 / 2 - η)| = η by rw [abs_of_nonneg (by linarith)]; ring] at hI2
  refine (abs_add_le _ _).trans ?_
  have htot : ε * 2 ^ L / (840 * lg) * η + ε * 2 ^ L / (840 * lg) * η =
      ε * 2 ^ L / (840 * lg) * (2 * η) := by ring
  -- as in `peak0Small_of_Pra`
  have hη : η ≤ 210 * lg / Real.sqrt L := by
    simp only [η, D5TheoremG.eta]
    rw [Real.sqrt_div' _ hLpos.le, mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
    calc Real.sqrt lg ≤ Real.sqrt (lg ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = lg := Real.sqrt_sq (by linarith)
  have hn2 : (2 : ℝ) ^ L ≤ 2 * n := by
    have : (2 : ℝ) ^ (L - 1) ≤ n := by exact_mod_cast D5TheoremG.two_pow_pred_le_size (by omega)
    have e : (2 : ℝ) ^ L = 2 * 2 ^ (L - 1) := by rw [← pow_succ']; congr 1; omega
    linarith
  have hsL : 0 < Real.sqrt L := Real.sqrt_pos.2 hLpos
  have key : ε * 2 ^ L / (840 * lg) * (2 * η) ≤ ε * 2 ^ L / (840 * lg) * (2 * (210 * lg / Real.sqrt L)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have e : ε * 2 ^ L / (840 * lg) * (2 * (210 * lg / Real.sqrt L)) = ε * 2 ^ L / (2 * Real.sqrt L) := by
    field_simp; ring
  rw [e] at key
  have fin : ε * 2 ^ L / (2 * Real.sqrt L) ≤ ε * n / Real.sqrt L := by
    rw [div_le_div_iff₀ (by positivity) hsL]
    nlinarith [mul_le_mul_of_nonneg_left hn2 (by positivity : (0 : ℝ) ≤ ε * Real.sqrt L)]
  linarith

/-- **Theorem `thm:e2a-every`** (D5 §13, label `thm:e2a-every`), as printed (`TheoremE2aEvery`:
main bound `n/(17√L)` and both "in particular" clauses, `L₀` existential), from the published
inputs [Pra] (Prachar's mean-square theorem under GRH, in the form of [GY98, (1.4)]) and [RS]
(`ψ - θ < 1.43√x`) only. Everything else (Theorem U* and Propositions B, B′, Lemma A′, the
elementary steps) is Lean-checked in this project. -/
theorem theorem_e2a_every (hPra : D5EveryGRH.Pra) (hRS : D5TheoremJ.RSpsiTheta) :
    D5EveryGRH.TheoremE2aEvery :=
  D5EveryGRH3.theorem_e2a_every_of_peakHalf hPra (peakHalfSmall_of_Pra hPra) hRS

end DigitSums.D5EveryGRH4

#print axioms DigitSums.D5EveryGRH4.amp_bound
#print axioms DigitSums.D5EveryGRH4.norm_Sodd_case1
#print axioms DigitSums.D5EveryGRH4.norm_Sn_case1
#print axioms DigitSums.D5EveryGRH4.OsetB_Wt
#print axioms DigitSums.D5EveryGRH4.ign2
#print axioms DigitSums.D5EveryGRH4.expansion2
#print axioms DigitSums.D5EveryGRH4.cs1_2
#print axioms DigitSums.D5EveryGRH4.case1_rel
#print axioms DigitSums.D5EveryGRH4.peakHalf_rel
#print axioms DigitSums.D5EveryGRH4.peakHalfSmall_of_Pra
#print axioms DigitSums.D5EveryGRH4.theorem_e2a_every
