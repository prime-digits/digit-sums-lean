import DigitSums.H1.B7TinySplit
import DigitSums.Intake.Q11904.B7LowHeightModR

/-!
# Intake Q11904: the digit node `B7TinySplit.Hyp_ModR_TinyRoughDecay` (row 7.3(b))

`cor:large-base-full`(b) is reduced in the tree (`B7TinySplit.spec7_frozen_of_weil_bv_four_nodes`)
to Bombieri-Vinogradov plus three nodes; one of them is the digit node
`Hyp_ModR_TinyRoughDecay`: `|F̂(h)| ≪_A (log N)^{-A}` for every rough tiny frequency `h`
(height `< T = max 1 ((log N)^{C₀})`, no `rad(br)`-smooth witness) and every mod-`r` digit
function `F`.

It is proved here from two unconditional theorems of the Q11904 delivery
(`DigitSums/Intake/Q11904/B7LowHeightModR.lean`, Mathlib only):

* `norm_dft_modR_le_exp_hits` : `‖F̂(h)‖ ≤ exp(-#hits/(2000 r²))`;
* `non_W_smooth_hits_decay`   : if `h/P` has a reduced approximation `a₀/r₀` with `r₀` not
  `br`-smooth, `r₀ ≤ C (log N)^B`, `|h/P - a₀/r₀| ≤ C (log N)^B / N`, then
  `exp(-#hits/(2000 r²)) ≤ C_ns (log N)^{-E} / (4 (1 + log N)^3)`.

The bridge: a height witness `j` (`j + P‖jξ‖ < T`) reduced by `g = gcd(round(jξ), j)` gives
`a₀/r₀` with `r₀ ∣ j`; `r₀` is again a witness, so roughness makes `r₀` non-smooth.
No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Intake.Q11904.TinyRough

open Real Finset
open scoped Classical

/-- The tree's mod-`r` digit functions are digit functions in the delivery's sense. -/
lemma isModR_of_tree {b r L : ℕ} {F : ℕ → ℂ} (hF : SpecB7LargeBase.isModRDigitFn b r L F) :
    Intake.Q11904.B7LowHeightModR.isModRDigitFn b r L F :=
  ⟨hF.1, fun m n hm hn hd => hF.2.1 m n hm hn hd⟩

/-- The two normalized DFTs agree. -/
lemma dft_eq (P : ℕ) (F : ℕ → ℂ) (h : ℕ) :
    B7LargeBaseWire.dft P F h = Intake.Q11904.B7LowHeightModR.dft P F h := rfl

lemma dvd_rad {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) (hpn : p ∣ n) :
    p ∣ SpecB7LargeBase.rad n := by
  unfold SpecB7LargeBase.rad
  exact Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨hp, hpn, hn⟩)

/-- **The digit node `Hyp_ModR_TinyRoughDecay` holds (unconditional).** -/
theorem hyp_modR_tinyRoughDecay : B7TinySplit.Hyp_ModR_TinyRoughDecay := by
  intro r b hr hb C₀ A hC₀ hA
  have hb2 : 2 ≤ b := by omega
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set Cr : ℝ := 1 + (Real.log 2) ^ (-C₀) with hCr
  have hCr_pos : 0 < Cr := by positivity
  obtain ⟨Cns, hCns, hdec⟩ :=
    Intake.Q11904.B7LowHeightModR.non_W_smooth_hits_decay (b := b) (r := r)
      (B_r0 := C₀) (B_beta := C₀) (C_r0 := Cr) (C_beta := Cr) hb2 (by omega) hC₀.le hC₀.le
      hCr_pos hCr_pos A
  refine ⟨Cns, hCns, ?_⟩
  intro N hN L P F hF h hhP hh0 hnotH hnotS
  -- basic sizes
  have hNP : N ≤ P := (B7LowHeightSplit.P_bounds hb2 hN).1
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hPpos : (0 : ℝ) < (P : ℝ) := lt_of_lt_of_le hNpos (by exact_mod_cast hNP)
  have hlogN : Real.log 2 ≤ Real.log (N : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hN)
  have hlogNpos : 0 < Real.log (N : ℝ) := lt_of_lt_of_le hlog2 hlogN
  set x : ℝ := (Real.log (N : ℝ)) ^ C₀ with hx
  have hxpos : 0 < x := Real.rpow_pos_of_pos hlogNpos _
  have hx2 : (Real.log 2) ^ C₀ ≤ x := Real.rpow_le_rpow hlog2.le hlogN hC₀.le
  set T : ℝ := B7LowHeightSplit.thrT N C₀ with hT
  have hT1 : 1 ≤ T := le_max_left _ _
  have hTx : T ≤ Cr * x := by
    have h1 : (1 : ℝ) ≤ (Real.log 2) ^ (-C₀) * x := by
      calc (1 : ℝ) = (Real.log 2) ^ (-C₀) * (Real.log 2) ^ C₀ := by
              rw [← Real.rpow_add hlog2]; simp
        _ ≤ (Real.log 2) ^ (-C₀) * x :=
              mul_le_mul_of_nonneg_left hx2 (Real.rpow_nonneg hlog2.le _)
    have : T = max 1 x := rfl
    rw [this, hCr]
    apply max_le
    · nlinarith
    · nlinarith [Real.rpow_nonneg hlog2.le (-C₀)]
  -- a height witness
  set ξ : ℝ := (h : ℝ) / (P : ℝ) with hξ
  have hw : ∃ j : ℕ, 1 ≤ j ∧ (j : ℝ) + (P : ℝ) * DigitSums.H1.Spec.dnint ((j : ℝ) * ξ) < T := by
    by_contra hcon
    push Not at hcon
    exact hnotH (fun j hj => hcon j hj)
  obtain ⟨j, hj1, hjT⟩ := hw
  set k : ℤ := round ((j : ℝ) * ξ) with hk
  set g : ℕ := Nat.gcd k.natAbs j with hg
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_right _ (by omega)
  set r₀ : ℕ := j / g with hr₀
  set a₀ : ℤ := k / (g : ℤ) with ha₀
  have hr₀g : r₀ * g = j := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have hgk : (g : ℤ) ∣ k := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
  have ha₀g : a₀ * (g : ℤ) = k := Int.ediv_mul_cancel hgk
  have hr₀1 : 1 ≤ r₀ := by
    rcases Nat.eq_zero_or_pos r₀ with h0 | h0
    · rw [h0, zero_mul] at hr₀g; omega
    · exact h0
  have hcop : Nat.Coprime a₀.natAbs r₀ := by
    have : a₀.natAbs = k.natAbs / g := by
      rw [ha₀, Int.natAbs_ediv_of_dvd hgk]; simp
    rw [this]
    exact Nat.coprime_div_gcd_div_gcd hgpos
  -- real identities
  have hgR : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hgpos
  have hjR : (j : ℝ) = (r₀ : ℝ) * (g : ℝ) := by exact_mod_cast hr₀g.symm
  have hkR : (k : ℝ) = (a₀ : ℝ) * (g : ℝ) := by exact_mod_cast ha₀g.symm
  have hr₀R : (1 : ℝ) ≤ (r₀ : ℝ) := by exact_mod_cast hr₀1
  set d : ℝ := DigitSums.H1.Spec.dnint ((j : ℝ) * ξ) with hd
  have hd_eq : d = |(j : ℝ) * ξ - (k : ℝ)| := rfl
  have hd0 : 0 ≤ d := abs_nonneg _
  -- r₀ ξ - a₀ = (j ξ - k) / g
  have hlin : (r₀ : ℝ) * ξ - (a₀ : ℝ) = ((j : ℝ) * ξ - (k : ℝ)) / (g : ℝ) := by
    rw [hjR, hkR]; field_simp
  have hdr₀ : DigitSums.H1.Spec.dnint ((r₀ : ℝ) * ξ) ≤ d / (g : ℝ) := by
    have h1 : DigitSums.H1.Spec.dnint ((r₀ : ℝ) * ξ) ≤ |(r₀ : ℝ) * ξ - (a₀ : ℝ)| :=
      round_le _ a₀
    rw [hlin, abs_div, abs_of_pos hgR] at h1
    rw [hd_eq]; exact h1
  -- r₀ is a height witness
  have hr₀T : (r₀ : ℝ) + (P : ℝ) * DigitSums.H1.Spec.dnint ((r₀ : ℝ) * ξ) < T := by
    have hg1 : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hgpos
    calc (r₀ : ℝ) + (P : ℝ) * DigitSums.H1.Spec.dnint ((r₀ : ℝ) * ξ)
        ≤ (r₀ : ℝ) + (P : ℝ) * (d / (g : ℝ)) := by
          have := mul_le_mul_of_nonneg_left hdr₀ hPpos.le; linarith
      _ = ((j : ℝ) + (P : ℝ) * d) / (g : ℝ) := by rw [hjR]; field_simp
      _ < T / (g : ℝ) := div_lt_div_of_pos_right hjT hgR
      _ ≤ T := div_le_self (by linarith) hg1
  -- hence r₀ is not `br`-smooth
  have hnotWS : ¬ Intake.Q11904.B7LowHeightModR.isWSmooth (b * r) r₀ := by
    intro hs
    apply hnotS
    refine ⟨r₀, hr₀1, ?_, hr₀T⟩
    intro p hp hpr
    exact dvd_rad (by positivity) hp (hs p hp hpr)
  -- size of r₀ and of the approximation error
  have hjltT : (j : ℝ) < T := by
    have : 0 ≤ (P : ℝ) * d := mul_nonneg hPpos.le hd0
    linarith
  have hr₀le : (r₀ : ℝ) ≤ Cr * (Real.log (N : ℝ)) ^ C₀ := by
    have : (r₀ : ℝ) ≤ (j : ℝ) := by exact_mod_cast Nat.div_le_self j g
    linarith
  have happrox : |ξ - (a₀ : ℝ) / (r₀ : ℝ)| ≤ Cr * (Real.log (N : ℝ)) ^ C₀ / (N : ℝ) := by
    have hr₀pos : (0 : ℝ) < (r₀ : ℝ) := by linarith
    have heq : ξ - (a₀ : ℝ) / (r₀ : ℝ) = ((r₀ : ℝ) * ξ - (a₀ : ℝ)) / (r₀ : ℝ) := by
      field_simp
    rw [heq, hlin, abs_div, abs_div, abs_of_pos hgR, abs_of_pos hr₀pos, ← hd_eq]
    have hPd : (P : ℝ) * d < T := by linarith
    have hdT : d ≤ T / (N : ℝ) := by
      rw [le_div_iff₀ hNpos]
      have : (N : ℝ) * d ≤ (P : ℝ) * d :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hNP) hd0
      linarith
    have hden : 1 ≤ (g : ℝ) * (r₀ : ℝ) := by
      have hg1 : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hgpos
      nlinarith
    calc d / (g : ℝ) / (r₀ : ℝ) = d / ((g : ℝ) * (r₀ : ℝ)) := by rw [div_div]
      _ ≤ d := div_le_self hd0 hden
      _ ≤ T / (N : ℝ) := hdT
      _ ≤ Cr * (Real.log (N : ℝ)) ^ C₀ / (N : ℝ) :=
          div_le_div_of_nonneg_right hTx hNpos.le
  -- the two delivery theorems
  have hbound := hdec N hN h ⟨a₀, r₀, hr₀1, hnotWS, hcop, hr₀le, happrox⟩
  have hdft := Intake.Q11904.B7LowHeightModR.norm_dft_modR_le_exp_hits (by omega) hb
    (isModR_of_tree hF) h
  rw [dft_eq]
  calc ‖Intake.Q11904.B7LowHeightModR.dft P F h‖ ≤ _ := hdft
    _ ≤ Cns * (Real.log (N : ℝ)) ^ (-A) / (4 * (1 + Real.log (N : ℝ)) ^ 3) := hbound
    _ ≤ Cns * (Real.log (N : ℝ)) ^ (-A) := by
        apply div_le_self (by positivity)
        have : (1 : ℝ) ≤ (1 + Real.log (N : ℝ)) ^ 3 := one_le_pow₀ (by linarith)
        linarith

section Wire
open SpecB7LargeBase B7WireCore B7FourierSplit B7LargeBaseWire B7LowHeightSplit B7TinyCount B7TinySplit

/-- **`cor:large-base-full`(b), frozen Spec 7, with the digit node discharged**: the tree's
`B7TinySplit.spec7_frozen_of_weil_bv_four_nodes` with `Hyp_ModR_TinyRoughDecay` supplied by
`hyp_modR_tinyRoughDecay`.  Remaining inputs: Weil-Kloosterman, `Pub_BombieriVinogradov`,
`Hyp_BV_SmoothDenomTwist` (BV modulo `qj`), and the open nodes `Hyp_ExpSumAP_MidHeight`,
`Hyp_ModR_BandL1`. -/
theorem spec7_frozen_of_weil_bv_three_nodes
    (hW : DigitSums.H1.RedM.WeilKloosterman)
    (hBV : Pub_BombieriVinogradov)
    (θ ε σ₀ : ℝ) (hθ : 1 / 3 < θ ∧ θ < 4 / 9)
    (hε : 0 < ε ∧ ε < min (4 / 9 - θ) (1 / 10))
    (hσ₀ : 0 < σ₀ ∧ σ₀ < 1 / 2)
    (hBVt : Hyp_BV_SmoothDenomTwist θ)
    (hMid : Hyp_ExpSumAP_MidHeight θ σ₀) (hL1 : Hyp_ModR_BandL1 σ₀) :
    ∃ (δ_star : ℝ) (hδ : 0 < δ_star ∧ δ_star ≤ 1 / 20),
      ∀ (f : ArithWeight) (r b : ℕ) (hr : 2 ≤ r) (hb : 2 * r < b)
        (hcond1 : 2 * Real.log ((r : ℝ) * (5 + Real.log (b : ℝ))) / Real.log (b : ℝ) < 1 / 20)
        (hcond2 : ((1 / 2) * Real.log (r : ℝ) + Real.log (Mp b 1)) / Real.log (b : ℝ) < (1 / 2) * δ_star)
        (A₀ : ℝ) (hA₀ : 0 < A₀),
        Spec_cor_large_base_full_b stdWeightVal f r b hr hb θ ε δ_star A₀
          hθ hε hδ hcond1 hcond2 hA₀ :=
  spec7_frozen_of_weil_bv_four_nodes hW hBV θ ε σ₀ hθ hε hσ₀ hBVt
    hyp_modR_tinyRoughDecay hMid hL1

end Wire

end Intake.Q11904.TinyRough

#print axioms Intake.Q11904.TinyRough.hyp_modR_tinyRoughDecay
#print axioms Intake.Q11904.TinyRough.spec7_frozen_of_weil_bv_three_nodes
