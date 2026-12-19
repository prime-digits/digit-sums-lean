import Mathlib
import DigitSums.H1A.GapLowWeight
import DigitSums.H1A.GapCloseDescent
import DigitSums.H1A.ColumnFinalProof
import DigitSums.H1A.Box
import DigitSums.H1A.Mass
import DigitSums.H1A.SamplerCoreMain
import DigitSums.H1A.ThmMainV43
/-!
# The v4.3-faithful gap node and `thm:main` from it (`GapClose`)

## Where the gap node sits in Paper 1 v4.3

v4.3 proves `thm:main` (Cor. 3.x, l. 1276) part (i) from `cor:base` (`thm:main-unified`(a)) with
`b = 2`, `r = 2^d` (l. 1297).  Inside the proof of `cor:base` (ll. 453–1272) the descent splits each
top-shell phase into high parts (sampler, `prop:sampler`) and a terminal part of
*physical one-letter phases* (ll. 887–1111).  For `b = 2` a Walsh mask `S` on the free bits is the
one-letter pattern with slopes `u_i = (r/2) S_i`; its defects (adjacent slopes with `u' ≠ 2u mod r`)
are the mask bits, so "defects ≤ K₀ = ε Z(n)" is "weight ≤ ε Z(n)".  v4.3 bounds such a pattern
on each top cell by `O(Y e^{-c Z_*})`, `Z_* = n^{1/4}/(log 2n)^{3/4}` (`= gapY n`), after paying
`exp(C_* (1 + K₀) log 2n)` for pattern count × Fourier mass, and closes the bookkeeping by
"choosing `C_* ε < c_*/4`" (ll. 1107–1111).  So v4.3 proves the terminal estimate only for weight
`≤ ε Z(n)` with `ε` small *in terms of the saving constant `c_*`*.

`H1AGapLW.prop_gap_lowWeight_eff` asks for every weight multiplier `K ∈ ℕ` (weight `≤ K Z(n)`,
in particular `K = 1`, i.e. `ε = 1`).  For `K ≥ 1` the mass `exp(C_* K Z_*)` exceeds the
zero-free-region saving `e^{-c_* Z_*}` and v4.3's argument gives nothing; that node is STRONGER
than what v4.3 proves.

`prop_gap_v43` below is the faithful node: the admissible weight `Z(n)/(16 (cI+1))` is tied to the
node's own decay rate `1/(cI+1)`.  v4.3's one-letter estimate implies it: take `c' = 1/(cI+1)` with
`c' ≤ c_*/2` and `C_* c'/16 < c_*/4`.  The descent (`GapCloseDescent`) only feeds terminal masks of
weight `≤ Wterm · Z(n)/E_eta ≤ Z(n)/(16 c_gap_inv)`, so it closes `thm:main` from this node.

Remaining difference with v4.3's one-letter step: the Lean node also carries the additive twist
`e(j m / 2^u)` (`u = ⌊17n/25⌋`, any `j ∈ ℤ`), which comes from the v2-route Fourier expansion of the
band `[k, u)` in `Descent.lean`; v4.3's terminal patterns have no such twist.  v4.3's argument
accommodates it by taking the `S`-free gap of the two-Dirichlet-approximation step inside
`[u, n - 8l]` (the band `[k,u)` carries no mask bit, and the top region `[u, n-l)` of length
`≍ n` carries at most `ε Z(n)` of them), so that the twist's denominator `2^u` divides `q'`.
-/

namespace GapClose

open Finset DigitSums.H1A.Spec DigitSums.H1A.InternalSpecs D40cWalsh H1Descent
open scoped BigOperators Classical

noncomputable section

/-- **v4.3-faithful terminal (one-letter, `b = 2`) node.**  Collar `l ≤ a n`, top shell
`[2^{n-1}, 2^n)`, cell scalars `|sc z| ≤ 1`, Walsh masks off the band `[⌊8n/25⌋, ⌊17n/25⌋)` of
weight `≤ Z(n)/(16(cI+1))`, additive twist `e(j m/2^{⌊17n/25⌋})`; decay `e^{-gapY(n)/(cI+1)}`. -/
def prop_gap_v43 : Prop :=
  ∃ a : ℝ, 0 < a ∧ ∃ cI Cn : ℕ,
    ∀ n : ℕ, 1 ≤ n →
      let k := 8 * n / 25
      let u := 17 * n / 25
      let H : ℝ := (2 : ℝ) ^ u
      ∀ l : ℕ, (l : ℝ) ≤ a * (n : ℝ) → 2 * l ≤ n →
        ∀ (sc : Label → ℂ) (mask : Label → Word n),
          (∀ z ∈ cells n l, ‖sc z‖ ≤ 1) →
          (∀ z ∈ cells n l, ∀ i : Fin n, k ≤ i.val → i.val < u → mask z i = 0) →
          (∀ z ∈ cells n l, ((Finset.univ.filter (fun i : Fin n => mask z i ≠ 0)).card : ℝ) ≤
            Z n / (16 * ((cI : ℝ) + 1))) →
          ∀ (L U : ℕ) (j : ℤ), 2 ^ (n - 1) ≤ L → L ≤ U → U ≤ 2 ^ n →
            ‖(∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U),
                ((weightDn m : ℝ) : ℂ) *
                  (sc (label n l m) * walshChar (mask (label n l m)) (bits n m)) *
                  eC (((j : ℝ) * (m : ℝ)) / H)) / (2 : ℂ) ^ n‖ ≤
              ((Cn : ℝ) + 1) * Real.exp (-(gapY n / ((cI : ℝ) + 1)))

/-- The old node implies the new one (`K = 1`): `prop_gap_v43` is weaker. -/
theorem prop_gap_v43_of_lowWeight_eff (h : H1AGapLW.prop_gap_lowWeight_eff) : prop_gap_v43 := by
  obtain ⟨a, ha, cInv, Cn, _, _, hg⟩ := h
  refine ⟨a, ha, cInv 1, Cn 1, ?_⟩
  intro n hn k u H l hl h2l sc mask hsc hmask hwt L U j hL hLU hU
  refine hg 1 n hn l hl h2l sc mask hsc hmask ?_ L U j hL hLU hU
  intro z hz
  have hZ : 0 ≤ Z n := by
    unfold Z
    have : (1 : ℝ) ≤ 2 * (n : ℝ) := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    exact div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (Real.rpow_nonneg (Real.log_nonneg this) _)
  have h16 : Z n / (16 * ((cInv 1 : ℝ) + 1)) ≤ Z n := by
    apply div_le_self hZ
    have : (0 : ℝ) ≤ (cInv 1 : ℝ) := Nat.cast_nonneg _
    nlinarith
  have := hwt z hz
  unfold H1AGapLW.wt
  push_cast
  linarith

/-- And the full v2 node implies it too. -/
theorem prop_gap_v43_of_prop_gap (h : prop_gap) : prop_gap_v43 :=
  prop_gap_v43_of_lowWeight_eff (H1AGapLW.prop_gap_lowWeight_eff_of_prop_gap h)

theorem independentPrefixes_of_gap_v43
    (hbox : DigitSums.H1A.InternalSpecs.prop_box)
    (hsamp : DigitSums.H1A.InternalSpecs.prop_sampler)
    (hgap : prop_gap_v43)
    (hmass : DigitSums.H1A.InternalSpecs.lem_mass) :
    D40Bridge.independentPrefixes := by
  obtain ⟨K_box, hKb_comp, hbox_spec⟩ := hbox
  obtain ⟨W_samp, K_samp, hWs_comp, hKs_comp, hsamp_spec⟩ := hsamp
  obtain ⟨a_gap, ha_gap, cI, Cn, hgap_spec⟩ := hgap
  obtain ⟨A_gap, hAg⟩ := exists_nat_ge ((2 : ℝ) / a_gap)
  set C_gap_nat : ℕ := Cn + 1 with hCgn
  set c_gap_inv : ℕ := cI + 1 with hcgi
  have hc_gap : (0 : ℝ) < 1 / ((cI : ℝ) + 1) := by positivity
  have hC_gap : (0 : ℝ) < (Cn : ℝ) + 1 := by positivity
  have hCg : (Cn : ℝ) + 1 ≤ (C_gap_nat : ℝ) := by rw [hCgn]; push_cast; exact le_rfl
  have hcg : 1 / (1 / ((cI : ℝ) + 1)) ≤ (c_gap_inv : ℝ) := by
    rw [hcgi, one_div_one_div]; push_cast; exact le_rfl
  let k : ℕ → ℕ := descentK K_box W_samp K_samp A_gap C_gap_nat c_gap_inv
  refine ⟨k, computable_descentK hKb_comp hWs_comp hKs_comp A_gap C_gap_nat c_gap_inv, ?_⟩
  intro d hd n hn P T hP
  set N0 := descentN0 K_box W_samp K_samp A_gap C_gap_nat c_gap_inv d
  by_cases hn_big : 2 * N0 ≤ n
  · have hKw : (0 : ℝ) < (cI : ℝ) + 1 ∧ (cI : ℝ) + 1 ≤ (c_gap_inv : ℝ) :=
      ⟨by positivity, by rw [hcgi]; push_cast; exact le_rfl⟩
    exact GapCloseDescent.independent_prefixes_large_n_t (Kw := (cI : ℝ) + 1)
      hbox_spec hsamp_spec ha_gap hc_gap hC_gap
      (fun n hn l hl h2l sc mask hsc hmask hwt L U j hL hLU hU =>
        le_of_le_of_eq (hgap_spec n hn l hl h2l sc mask hsc hmask hwt L U j hL hLU hU)
          (by rw [show -(gapY n / ((cI : ℝ) + 1)) = -(1 / ((cI : ℝ) + 1)) * gapY n by ring]))
      hmass hAg hCg hcg d hd hKw n hn_big P T hP
  · -- Small-`n` regime (`1 ≤ n < 2 * N0`): `trivial_cellSum_bound` (`≤ n + 2`)
    -- together with `Z n ≤ 4 * n < 8 * N0 < scale (k d)`, so `exp(-Z n / scale (k d)) ≥ exp(-1) ≥ 1 / 3`,
    -- and `scale (k d) / 3 ≥ (8 * N0 + 1) / 3 ≥ 2 * N0 + 2 ≥ n + 2`.
    push_neg at hn_big
    have htriv := trivial_cellSum_bound (width n (k d)) P T
    have hR_ge : 2 ^ 18 ≤ descentBase K_box W_samp K_samp A_gap C_gap_nat c_gap_inv d := by
      unfold descentBase
      have h1 : 1 ≤ 4 * c_gap_inv * (massBudget (boxScaleBound K_box W_samp A_gap d)
          (totalTests W_samp A_gap d) + 4 * (blockCountBound W_samp A_gap d *
          threshMult (boxScaleBound K_box W_samp A_gap d) (totalTests W_samp A_gap d)) + 8 + 1) + 4 := by omega
      have h2 : 1 ≤ collarRecip W_samp A_gap d d + sampScaleBound W_samp K_samp A_gap d +
          totalTests W_samp A_gap d + boxScaleBound K_box W_samp A_gap d +
          massBudget (boxScaleBound K_box W_samp A_gap d) (totalTests W_samp A_gap d) +
          C_gap_nat + c_gap_inv + 16 := by omega
      calc 2 ^ 18 = 2 ^ 18 * 1 * 1 := by ring
        _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2
    have hN0_ge : 2 ^ 18 ≤ N0 := le_trans hR_ge (Nat.le_self_pow (by norm_num) _)
    have hk_ge : 8 * N0 ≤ k d := le_trans (le_max_right _ _) (le_max_right _ _)
    have hsc_ge : 8 * (N0 : ℝ) + 1 ≤ scale (k d) := by
      unfold scale; exact_mod_cast (show 8 * N0 + 1 ≤ k d + 1 by omega)
    have hZ_le_4n : Z n ≤ 4 * (n : ℝ) := by
      unfold Z
      have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hlog_ge : (1 / 2 : ℝ) ≤ Real.log (2 * (n : ℝ)) := by
        have h1 : Real.log 2 ≤ Real.log (2 * (n : ℝ)) := Real.log_le_log (by norm_num) (by linarith)
        linarith [Real.log_two_gt_d9]
      have hden : (1 / 4 : ℝ) ≤ Real.log (2 * (n : ℝ)) ^ (7 / 4 : ℝ) := by
        have h1 : (1 / 2 : ℝ) ^ (7 / 4 : ℝ) ≤ Real.log (2 * (n : ℝ)) ^ (7 / 4 : ℝ) :=
          Real.rpow_le_rpow (by norm_num) hlog_ge (by norm_num)
        have h2 : (1 / 4 : ℝ) ≤ (1 / 2 : ℝ) ^ (7 / 4 : ℝ) := by
          have : (1 / 2 : ℝ) ^ (2 : ℝ) ≤ (1 / 2 : ℝ) ^ (7 / 4 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
          calc (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ (2 : ℝ) := by norm_num
            _ ≤ (1 / 2 : ℝ) ^ (7 / 4 : ℝ) := this
        linarith
      have hnum : (n : ℝ) ^ (1 / 4 : ℝ) ≤ (n : ℝ) := by
        calc (n : ℝ) ^ (1 / 4 : ℝ) ≤ (n : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hn' (by norm_num)
          _ = (n : ℝ) := Real.rpow_one _
      calc (n : ℝ) ^ (1 / 4 : ℝ) / Real.log (2 * (n : ℝ)) ^ (7 / 4 : ℝ)
          ≤ (n : ℝ) / (1 / 4 : ℝ) := div_le_div₀ (by linarith) hnum (by norm_num) hden
        _ = 4 * (n : ℝ) := by ring
    have hZ_div_le1 : Z n / scale (k d) ≤ 1 := by
      rw [div_le_one (by unfold scale; positivity)]
      have hn_lt : (n : ℝ) ≤ 2 * (N0 : ℝ) := by exact_mod_cast (le_of_lt hn_big)
      linarith
    have hexp_ge : (1 / 3 : ℝ) ≤ Real.exp (-(Z n / scale (k d))) := by
      have h1 : Real.exp (-1) ≤ Real.exp (-(Z n / scale (k d))) :=
        Real.exp_le_exp.mpr (by linarith)
      have h2 : (1 / 3 : ℝ) ≤ Real.exp (-1) := by
        rw [Real.exp_neg, one_div]
        exact inv_anti₀ (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
      linarith
    have hn_le_N0 : (n : ℝ) + 2 ≤ scale (k d) * (1 / 3 : ℝ) := by
      have hn_lt : (n : ℝ) ≤ 2 * (N0 : ℝ) := by exact_mod_cast (le_of_lt hn_big)
      have hN0' : (2 ^ 18 : ℝ) ≤ (N0 : ℝ) := by exact_mod_cast hN0_ge
      linarith
    calc ∑ z ∈ cells n (width n (k d)), ‖cellSum (width n (k d)) z (P z) 0 (T z)‖
        ≤ (n : ℝ) + 2 := htriv
      _ ≤ scale (k d) * (1 / 3 : ℝ) := hn_le_N0
      _ ≤ scale (k d) * Real.exp (-(Z n / scale (k d))) :=
          mul_le_mul_of_nonneg_left hexp_ge (by unfold scale; positivity)

/-- **`thm:main` (Spec, = v4.3 Cor. `thm:main`(i)) from the v4.3-faithful gap node.**
All other inputs are proved: `prop:box` (`D40dBox.prop_box_proved`), `prop:sampler`
(`ColumnCS.prop_sampler_proved`), `lem:mass` (`D40cMass.lem_mass_proved`). -/
theorem thm_main_of_gap_v43 (hgap : prop_gap_v43) : DigitSums.H1A.Spec.thm_main :=
  D40Bridge.thm_main_part_prefix
    (independentPrefixes_of_gap_v43 D40dBox.prop_box_proved ColumnCS.prop_sampler_proved hgap
      D40cMass.lem_mass_proved)

/-- v4.3 `thm:main`(i) (`ThmMainV43.part_i`) from the v4.3-faithful gap node. -/
theorem part_i_of_gap_v43 (hgap : prop_gap_v43) : ThmMainV43.part_i :=
  ThmMainV43.part_i_of_spec (thm_main_of_gap_v43 hgap)

/-! ## Non-vacuity certificate: the node contains a quantitative PNT

Specializing `l = 0`, `sc = 1`, `mask = 0`, `j = 0`, `[L,U) = [2^{n-1}, 2^n)` turns `prop_gap_v43`
into the prime number theorem on dyadic shells with error `2^n e^{-c n^{1/4}/(log 2n)^{3/4}}`.
Mathlib has only the weak PNT (`Chebyshev.tendsto_psi_div_atTop`, no error term), so the node
cannot be closed from Mathlib alone: an analytic input (zero-free region + explicit formula, as in
v4.3 ll. 966–1004) is unavoidable. -/

lemma sum_odd_two (a k : ℕ) (ha : a % 2 = 0) :
    ∑ m ∈ Finset.Ico a (a + 2 * k), (if m % 2 = 1 then (2 : ℝ) else 0) = 2 * k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : a + 2 * (k + 1) = (a + 2 * k + 1) + 1 := by ring
    rw [e, Finset.sum_Ico_succ_top (by omega), Finset.sum_Ico_succ_top (by omega), ih]
    have h1 : (a + 2 * k) % 2 = 0 := by omega
    have h2 : (a + 2 * k + 1) % 2 = 1 := by omega
    simp only [h1, h2, show ¬ ((0 : ℕ) = 1) from by norm_num, if_false]
    push_cast; ring

theorem dyadic_pnt_of_gap_v43 (h : prop_gap_v43) :
    ∃ cI Cn : ℕ, ∀ n : ℕ, 2 ≤ n →
      |∑ m ∈ Finset.Ico (2 ^ (n - 1)) (2 ^ n), ArithmeticFunction.vonMangoldt m -
          (2 : ℝ) ^ (n - 1)| ≤
        ((Cn : ℝ) + 1) * (2 : ℝ) ^ n * Real.exp (-(gapY n / ((cI : ℝ) + 1))) := by
  obtain ⟨a, ha, cI, Cn, hg⟩ := h
  refine ⟨cI, Cn, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hZ := ThmMainV43.Z_nonneg hn1
  have hb := hg n hn1 0 (by simp; positivity) (by omega) (fun _ => 1) (fun _ => 0)
    (fun _ _ => by simp) (fun _ _ _ _ _ => rfl)
    (fun _ _ => by simp; positivity) (2 ^ (n - 1)) (2 ^ n) 0
    le_rfl (Nat.pow_le_pow_right (by norm_num) (by omega)) le_rfl
  have hfilt : (range (2 ^ n)).filter (fun m => 2 ^ (n - 1) ≤ m ∧ m < 2 ^ n) =
      Finset.Ico (2 ^ (n - 1)) (2 ^ n) := by
    ext m; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; tauto
  have hw : ∀ x : Word n, walshChar (0 : Word n) x = 1 := by
    intro x; unfold walshChar dotF2; simp
  have hsum : (∑ m ∈ (range (2 ^ n)).filter (fun m => 2 ^ (n - 1) ≤ m ∧ m < 2 ^ n),
        ((weightDn m : ℝ) : ℂ) * ((fun _ => (1 : ℂ)) (label n 0 m) *
          walshChar ((fun _ => (0 : Word n)) (label n 0 m)) (bits n m)) *
        eC ((((0 : ℤ) : ℝ) * (m : ℝ)) / (2 : ℝ) ^ (17 * n / 25))) =
      ((∑ m ∈ Finset.Ico (2 ^ (n - 1)) (2 ^ n), weightDn m : ℝ) : ℂ) := by
    rw [hfilt]; push_cast
    refine Finset.sum_congr rfl fun m _ => ?_
    simp [hw, eC]
  have hshell : 2 ^ n = 2 ^ (n - 1) + 2 * 2 ^ (n - 2) := by
    have e1 : n = (n - 2) + 2 := by omega
    have e2 : n - 1 = (n - 2) + 1 := by omega
    rw [e2]; conv_lhs => rw [e1]
    ring
  have hev : 2 ^ (n - 1) % 2 = 0 := by
    have e2 : n - 1 = (n - 2) + 1 := by omega
    rw [e2, pow_succ]; simp
  have hodd := sum_odd_two (2 ^ (n - 1)) (2 ^ (n - 2)) hev
  rw [← hshell] at hodd
  have hW : ∑ m ∈ Finset.Ico (2 ^ (n - 1)) (2 ^ n), weightDn m =
      ∑ m ∈ Finset.Ico (2 ^ (n - 1)) (2 ^ n), ArithmeticFunction.vonMangoldt m - (2 : ℝ) ^ (n - 1) := by
    unfold weightDn
    rw [Finset.sum_sub_distrib, hodd]
    have e2 : (2 : ℝ) ^ (n - 1) = 2 * 2 ^ (n - 2) := by
      have : n - 1 = (n - 2) + 1 := by omega
      rw [this, pow_succ]; ring
    rw [e2]; push_cast; ring
  rw [hsum, hW] at hb
  have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  rw [show ((2 : ℂ) ^ n) = (((2 : ℝ) ^ n : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_div,
    Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos h2n, div_le_iff₀ h2n] at hb
  linarith

end

end GapClose

#print axioms GapClose.prop_gap_v43_of_lowWeight_eff
#print axioms GapClose.prop_gap_v43_of_prop_gap
#print axioms GapClose.thm_main_of_gap_v43
#print axioms GapClose.part_i_of_gap_v43
#print axioms GapClose.dyadic_pnt_of_gap_v43
