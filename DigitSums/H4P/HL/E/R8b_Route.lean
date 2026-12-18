import DigitSums.H4P.HL.E.R8b_Systems
import DigitSums.H4P.HL.E.R9_Defs

/-!
# Node R8 (Duet E, seat R8b): the route without `MajorantM4` for R15, and R9's `R8Dom`

Paper: `H4-final-v7.3.tex`, `lem:majorant-m4` l.294–330, its uses at l.380–391 (R15's second
moment, "the same proof therefore bounds this average by `≪ e^{c_d S(y)}` for every `y ≠ 0`",
l.384) and l.407 (the boundary strip).

STATUS: COMPILED by seat r8 on 2026-12-18 (Lean v4.37.0-rc1, rc=0, no `sorry`; `#print axioms` of
the main results: propext, Classical.choice, Quot.sound; see /home/claude/gatetools/ax-r8.lean).

## Route decision (what R15 needs from R8)

R15's `NodeHyps` consumes from R8 exactly `SecondMoment` and the boundary strip
(`BoundaryStrip`, which R15 uses only at `B = ⌊B_Pel⌋₊`, E's `BoundaryStripLe`). Both are
consequences of the single **upper bound** `MajorantExc` (formsAvg `≤ C e^{c S_w(y)}` for every
`y ≠ 0`), the paper's own claim at l.384:

* `goodBound_of_majorantExc`: for `y ∉ E_w`, `y ≠ 0` and `S_w(y) ≤ w^{-1/2} ≤ 1`, so the bound
  is `≤ C e^{|c|}`; no `1 + o(1)` asymptotic is used.
* `secondMoment_of_exc`: `SecondMoment` from `MajorantExc` + `GBParams` + `SystemTZ` +
  `ZeroShift` + `MeanSqExp` (all but `MajorantExc` elementary), via D's reductions.
* `boundaryStripLe_of_majorantExc`: the strip with the constant `C e^{|c|}` in place of `2`.

So R15 does not need `MajorantM4` (the full `1 + o(1)` forms condition); it needs only the
upper-bound sieve computation. `MajorantM4` remains needed by R9's dense-model step
(`E/R9_Defs.lean`, `ModelStep`), not by R15.

`r8Dom_of` proves R9's `R8Dom` (the domination of the cut weights by `μ`), which E's R9 seat
listed as "a node of R8", from `GBParams` alone, with `C = 4 max(B/χ(0)², 1)²`.
-/

open Finset Filter Real
open H4P.SpecHL H4P.HL2a H4P.HL H4P.HL.C3 H4P.HL.D.R15 H4P.HL.D.R8 H4P.HL.E.R8

namespace H4P.HL.E.R8b

/-! ## Good shifts -/

/-- `y ∈ Y \ E_w`: `y ≠ 0` and `S_w(y) ≤ w^{-1/2}`. -/
theorem good_shift {w : ℕ} {X : ℝ} {y : ℤ} (hy : y ∈ yWin (Xp w X) \ D.R15.Ew w X) :
    y ≠ 0 ∧ SwR (w : ℝ) y.natAbs ≤ 1 / Real.sqrt w := by
  obtain ⟨hyY, hyE⟩ := mem_sdiff.mp hy
  have hIoo : y ∈ Ioo (-(⌈Xp w X⌉₊ : ℤ)) ⌈Xp w X⌉₊ :=
    (mem_Ioo_ceil_iff _ y).mpr ((mem_yWin _ y).mp hyY)
  have hn : ¬ (y = 0 ∨ 1 / Real.sqrt w < SwR w y.natAbs) := fun h =>
    hyE (by unfold D.R15.Ew EwCont; exact mem_filter.mpr ⟨hIoo, h⟩)
  push_neg at hn
  exact hn

/-- `w^{-1/2} ≤ 1` for every natural `w` (`1/0 = 0` in Lean). -/
theorem inv_sqrt_le_one (w : ℕ) : 1 / Real.sqrt w ≤ 1 := by
  rcases Nat.eq_zero_or_pos w with h0 | hpos
  · rw [h0, Nat.cast_zero, Real.sqrt_zero, div_zero]; norm_num
  · have h1 : (1 : ℝ) ≤ Real.sqrt w := Real.one_le_sqrt.mpr (by exact_mod_cast hpos)
    rw [div_le_one (by linarith)]; exact h1

/-- On good shifts, `C e^{c S_w(y)} ≤ max C 0 · e^{|c|}`. -/
theorem exc_le_const {w : ℕ} {X : ℝ} {y : ℤ} (hy : y ∈ yWin (Xp w X) \ D.R15.Ew w X) (C c : ℝ) :
    C * Real.exp (c * SwR (w : ℝ) y.natAbs) ≤ max C 0 * Real.exp |c| := by
  have hS0 := SwR_nonneg (w : ℝ) y.natAbs
  have hS1 : SwR (w : ℝ) y.natAbs ≤ 1 := (good_shift hy).2.trans (inv_sqrt_le_one w)
  have hexp : Real.exp (c * SwR (w : ℝ) y.natAbs) ≤ Real.exp |c| := by
    apply Real.exp_le_exp.mpr
    calc c * SwR (w : ℝ) y.natAbs ≤ |c| * SwR (w : ℝ) y.natAbs :=
          mul_le_mul_of_nonneg_right (le_abs_self c) hS0
      _ ≤ |c| := mul_le_of_le_one_right (abs_nonneg c) hS1
  exact (mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.exp_pos _).le).trans
    (mul_le_mul_of_nonneg_left hexp (le_max_right C 0))

/-! ## `GoodBound` and `SecondMoment` from `MajorantExc` -/

/-- **D's `GoodBound` from `MajorantExc`** (no `MajorantM4`). CONDITIONAL on `MajorantExc`,
`GBParams`, `SystemTZ`; PROVED (compiled). -/
theorem goodBound_of_majorantExc {d k : ℕ} (hk : 1 ≤ k) (hkd : k ≤ d) {η κ Cc B : ℝ}
    (hCc : 1 ≤ Cc) (hB : 0 ≤ B) {χ : ℝ → ℝ} (hχ : ChiAdm χ) {w : ℝ → ℕ}
    (hE : MajorantExc d η ((d : ℝ) + 2) Cc κ χ w) (hP : GBParams d η κ B w)
    (hS : SystemTZ d η κ Cc w) : GoodBound d k η w := by
  obtain ⟨C, c', hEev⟩ := hE
  set cc : ℝ := max (B / χ 0 ^ 2) 1
  refine ⟨(4 * cc ^ 2) ^ (d + 1 - k + 1) * (max C 0 * Real.exp |c'|), ?_⟩
  filter_upwards [hEev, hP, hS] with X hEX hPX hSX
  intro H b r hv y hy u hu
  have hy0 : y ≠ 0 := (good_shift hy).1
  obtain ⟨hR1, hN, hN1, hX', hdomP⟩ := hPX H b r hv
  set N := Ns d (w X) H
  obtain ⟨p, hp, hp1, hp2⟩ := Nat.exists_prime_lt_and_le_two_mul (8 * N) (by omega)
  have hNp : N ≤ p := by omega
  have hc : 1 ≤ cc := le_max_right _ _
  have hD := slotDom_of hχ hR1 hB hX' hdomP
  have hyY : y ∈ yWin (Xp (w X) X) := (mem_sdiff.mp hy).1
  have hy' : |(y : ℝ)| < Xp (w X) X := (mem_yWin _ y).mp hyY
  have hu' : (u : ℝ) ≤ 2 * Xp (w X) X := Int.le_floor.mp (mem_Ioc.mp hu).2
  have hΦ := abs_Phi_le (H := H) (b := b) (r := r) hk hkd hR1.le hc hD y u p hNp hN hX' hu' hy'
  have hsys := sysOK_one (X := X) hk hkd hCc hu hN1 hp hp1 hp2 (hSX H b r hv k hk hkd p hp1.le)
  have hF := hEX H b r hv y hyY hy0 u p _ 1 (sysJ k d) (fun _ => 0) (fun _ => 2 * Hp (w X) H)
    (Icc 1 (N : ℤ)) (sysP (primorial (w X)) r k d) hsys
  have hpow : 0 ≤ (4 * cc ^ 2) ^ (d + 1 - k + 1) := by positivity
  exact hΦ.trans (mul_le_mul_of_nonneg_left (hF.trans (exc_le_const hy C c')) hpow)

/-- **R15's `SecondMoment` from `MajorantExc`** (no `MajorantM4`), through E's
`excPointwise_of`, `meanSq_of` and D's `excSecondMoment_of`, `secondMoment_of_good_exc`
(REPORTED). CONDITIONAL on `MajorantExc`, `GBParams`, `SystemTZ`, `ZeroShift`, `MeanSqExp`
(the last four are proved in `R8b_Params`, `R8b_Systems`, `R8b_Exc`); PROVED (compiled). -/
theorem secondMoment_of_exc {d k : ℕ} (hk : 1 ≤ k) (hkd : k ≤ d) {η κ Cc B : ℝ} (hη : 0 < η)
    (hCc : 1 ≤ Cc) (hB : 0 ≤ B) {χ : ℝ → ℝ} (hχ : ChiAdm χ) {w : ℝ → ℕ}
    (hWlog : ∀ᶠ X : ℝ in atTop, (primorial (w X) : ℝ) ≤ Real.log X)
    (hE : MajorantExc d η ((d : ℝ) + 2) Cc κ χ w) (hP : GBParams d η κ B w)
    (hS : SystemTZ d η κ Cc w) (hZ : ZeroShift d k η w) (hMS : MeanSqExp w) :
    SecondMoment d k η w := by
  have hd : 1 ≤ d := le_trans hk hkd
  obtain ⟨C₀, c, hEP⟩ := excPointwise_of hk hkd hCc hB hχ hE hP hS hZ
  exact secondMoment_of_good_exc d k hd η hη w hWlog
    (goodBound_of_majorantExc hk hkd hCc hB hχ hE hP hS)
    (excSecondMoment_of d k hd η hη w hWlog _ hEP (meanSq_of hMS C₀ c))

/-! ## The boundary strip from `MajorantExc` -/

/-- **R15's boundary strip (at `B ≤ ⌊B_Pel⌋₊`) from `MajorantExc`** (no `MajorantM4`); the
proof of E's `boundaryStripLe_of_majorantM4` with the constant `K₀ = max C 0 · e^{|c|}` in
place of `2`. CONDITIONAL on `MajorantExc`, `GBParams`, `Strip2TZ`, `StripParams`; PROVED (compiled). -/
theorem boundaryStripLe_of_majorantExc {K : KappaData} {κ' : ℝ} {d k : ℕ} (hk : 1 ≤ k)
    (hkd : k ≤ d) {η κ Cc B : ℝ} (hCc : 2 ≤ Cc) (hB : 0 ≤ B) {χ : ℝ → ℝ} (hχ : ChiAdm χ)
    {w : ℝ → ℕ} (hE : MajorantExc d η ((d : ℝ) + 2) Cc κ χ w) (hP : GBParams d η κ B w)
    (hT : Strip2TZ K κ' d k η κ Cc w) (hSP : StripParams K κ' d k η w) :
    BoundaryStripLe K κ' d k η w := by
  intro Q ε hε
  obtain ⟨C, c', hEev⟩ := hE
  set K0 : ℝ := max C 0 * Real.exp |c'| with hK0
  have hK00 : 0 ≤ K0 := mul_nonneg (le_max_right _ _) (Real.exp_pos _).le
  set c : ℝ := max (B / χ 0 ^ 2) 1
  set Cp : ℝ := 4 * c ^ 2
  have hc : 1 ≤ c := le_max_right _ _
  have hCp : 0 ≤ Cp := by positivity
  filter_upwards [hEev, hP, hT Q, hSP (2 * Cp ^ 2 * K0) Q ε hε] with X hEX hPX hTX hSPX
  intro H b r hv q' hq' b' hb'
  obtain ⟨hR1, hN, hN1, hX', hdomP⟩ := hPX H b r hv
  obtain ⟨hL1, hLsq, hLN, hqLN, hfin⟩ := hSPX H b r hv q' hq' b' hb'
  set N := Ns d (w X) H
  set L := L0 K κ' k (w X) H
  set q := q' * primorial (w X) ^ b'
  have hq1 : 1 ≤ q := by
    have h1 := (mem_Icc.mp hq').1
    have h2 : 0 < primorial (w X) ^ b' := pow_pos (HL2a.primorial_pos _) _
    exact Nat.mul_pos (by omega) h2
  have hqL : L ≤ q * L := Nat.le_mul_of_pos_left _ hq1
  obtain ⟨p, hp, hp1, hp2⟩ := Nat.exists_prime_lt_and_le_two_mul (8 * N) (by omega)
  have hNp : N ≤ p := by omega
  have hD := slotDom_of hχ hR1 hB hX' hdomP
  have hper : ∀ y ∈ yWin (Xp (w X) X) \ D.R15.Ew (w X) X, ∀ u ∈ uWin (Xp (w X) X) N,
      (1 / (N : ℝ)) * ∑ x ∈ strip N q L, avgL q L (FkU d k (w X) X H b r y u) x ^ 2 ≤
        2 * Cp ^ 2 * K0 * (q * L : ℕ) / N := by
    intro y hy u hu
    have hyY : y ∈ yWin (Xp (w X) X) := (mem_sdiff.mp hy).1
    have hy0 : y ≠ 0 := (good_shift hy).1
    have hg := abs_FkU_le (H := H) hR1.le hc hD hkd y u p hNp hX'
    have hFA : ∀ (I : Finset ℤ) (e : ℤ), (∃ a₁ a₂ : ℤ, I = Icc a₁ a₂) →
        I ⊆ Icc 1 (p : ℤ) → #I = q * L → |e| ≤ ((q * L : ℕ) : ℤ) →
        formsAvg χ (w X) (Rpar κ (w X) H) b r y u p I (fun _ => 0) (fun _ => L) (P2 q e)
          (fun _ => k) ≤ K0 := by
      intro I e hIcc hIsub hIcard he
      have hsys : SysOK d ((d : ℝ) + 2) Cc κ (w X) X H u p (fun _ : Fin 2 => k)
          (fun _ : Fin 2 => (0 : ℤ)) (fun _ => L) I (P2 q e) :=
        { hu := hu
          hN := hp
          hN8 := hp1.le
          hN16 := by omega
          hL1 := by norm_num
          hL := by
            have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
            push_cast; linarith
          hm1 := by norm_num
          hm := by simpa using hCc
          hjj := fun _ => hkd
          hM := fun _ => ⟨hLsq, hLN.trans hNp⟩
          hI := hIcc
          hIsub := hIsub
          hIcard := by rw [hIcard]; exact hLsq.trans (by exact_mod_cast hqL)
          hP := hTX H b r hv q' hq' b' hb' e (by simpa [q, L, mul_assoc] using he) p hp1.le }
      exact (hEX H b r hv y hyY hy0 u p 2 2 _ _ _ I (P2 q e) hsys).trans
        (exc_le_const hy C c')
    have hqLz : ((q * L : ℕ) : ℤ) ≤ N := by exact_mod_cast hqLN
    set Ir : Finset ℤ := Icc ((N : ℤ) - (q * L : ℕ) + 1) N
    have hIr : #Ir = q * L := by simp only [Ir, Int.card_Icc]; omega
    set Il : Finset ℤ := Icc 1 ((q * L : ℕ) : ℤ)
    have hIl : #Il = q * L := by simp only [Il, Int.card_Icc]; omega
    have hqLpos : 0 < q * L := Nat.mul_pos hq1 hL1
    have hRt := piece_le (χ := χ) (FkU d k (w X) X H b r y u) Cp hCp hR1.le y u p hg q L hL1 0 Ir
      (by rw [hIr]; exact hqLpos)
    have hLp := piece_le (χ := χ) (FkU d k (w X) X H b r y u) Cp hCp hR1.le y u p hg q L hL1
      (-((q * L : ℕ) : ℤ)) Il (by rw [hIl]; exact hqLpos)
    have hFr := hFA Ir 0 ⟨_, _, rfl⟩
      (Icc_subset_Icc (by omega) (by exact_mod_cast hNp)) hIr (by simp only [abs_zero]; positivity)
    have hFl := hFA Il (-((q * L : ℕ) : ℤ)) ⟨_, _, rfl⟩
      (Icc_subset_Icc le_rfl (by have : (N : ℤ) ≤ p := by exact_mod_cast hNp
                                 omega)) hIl (by rw [abs_neg, abs_of_nonneg (Int.natCast_nonneg _)])
    set A : ℤ → ℝ := fun x => avgL q L (FkU d k (w X) X H b r y u) x ^ 2
    have hA0 : ∀ x, 0 ≤ A x := fun x => sq_nonneg _
    have hsub : strip N q L ⊆ Icc (1 - ((q * L : ℕ) : ℤ)) 0 ∪ Ir := by
      intro x hx
      simp only [strip, U1win, mem_filter, mem_Icc] at hx
      simp only [Ir, mem_union, mem_Icc]
      omega
    have hdisj : Disjoint (Icc (1 - ((q * L : ℕ) : ℤ)) 0) Ir := by
      rw [disjoint_left]; intro x h1 h2; simp only [Ir, mem_Icc] at h1 h2; omega
    have hshift : ∑ x ∈ Icc (1 - ((q * L : ℕ) : ℤ)) 0, A x =
        ∑ x ∈ Il, A (x + -((q * L : ℕ) : ℤ)) := by
      refine Finset.sum_nbij' (fun x => x + ((q * L : ℕ) : ℤ))
        (fun x => x + -((q * L : ℕ) : ℤ)) ?_ ?_ ?_ ?_ ?_
      · intro x hx; simp only [Il, mem_Icc] at hx ⊢; omega
      · intro x hx; simp only [Il, mem_Icc] at hx ⊢; omega
      · intro x _; ring
      · intro x _; ring
      · intro x _; congr 1; ring
    have hsum : ∑ x ∈ strip N q L, A x ≤
        Cp ^ 2 * (q * L : ℕ) * K0 + Cp ^ 2 * (q * L : ℕ) * K0 := by
      calc ∑ x ∈ strip N q L, A x
          ≤ ∑ x ∈ Icc (1 - ((q * L : ℕ) : ℤ)) 0 ∪ Ir, A x :=
            sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => hA0 x
        _ = ∑ x ∈ Il, A (x + -((q * L : ℕ) : ℤ)) + ∑ x ∈ Ir, A (x + 0) := by
            rw [sum_union hdisj, hshift]; simp only [add_zero]
        _ ≤ Cp ^ 2 * #Il * K0 + Cp ^ 2 * #Ir * K0 := by
            gcongr
            · exact hLp.trans (mul_le_mul_of_nonneg_left hFl (by positivity))
            · exact hRt.trans (mul_le_mul_of_nonneg_left hFr (by positivity))
        _ = _ := by rw [hIl, hIr]
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
    calc (1 / (N : ℝ)) * ∑ x ∈ strip N q L, A x
        ≤ (1 / (N : ℝ)) * (Cp ^ 2 * (q * L : ℕ) * K0 + Cp ^ 2 * (q * L : ℕ) * K0) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 2 * Cp ^ 2 * K0 * (q * L : ℕ) / N := by ring
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
  have hYsub : #(yWin (Xp (w X) X) \ D.R15.Ew (w X) X) ≤ #(yWin (Xp (w X) X)) :=
    card_le_card sdiff_subset
  have hconst : 0 ≤ 2 * Cp ^ 2 * K0 * (q * L : ℕ) / N := by positivity
  calc ∑ y ∈ yWin (Xp (w X) X) \ D.R15.Ew (w X) X, ∑ u ∈ uWin (Xp (w X) X) N,
          (1 / (N : ℝ)) * ∑ x ∈ strip N q L, avgL q L (FkU d k (w X) X H b r y u) x ^ 2
      ≤ ∑ y ∈ yWin (Xp (w X) X) \ D.R15.Ew (w X) X, ∑ u ∈ uWin (Xp (w X) X) N,
          2 * Cp ^ 2 * K0 * (q * L : ℕ) / N :=
        sum_le_sum fun y hy => sum_le_sum fun u hu => hper y hy u hu
    _ = #(yWin (Xp (w X) X) \ D.R15.Ew (w X) X) * #(uWin (Xp (w X) X) N) *
          (2 * Cp ^ 2 * K0 * (q * L : ℕ) / N) := by
        simp only [sum_const, nsmul_eq_mul]; ring
    _ ≤ #(yWin (Xp (w X) X)) * #(uWin (Xp (w X) X) N) *
          (2 * Cp ^ 2 * K0 * (q * L : ℕ) / N) := by
        have hY : (#(yWin (Xp (w X) X) \ D.R15.Ew (w X) X) : ℝ) ≤ #(yWin (Xp (w X) X)) := by
          exact_mod_cast hYsub
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hY (Nat.cast_nonneg _)) hconst
    _ = (2 * Cp ^ 2 * K0 * (q * L : ℕ) * #(yWin (Xp (w X) X)) * #(uWin (Xp (w X) X) N)) / N := by
        ring
    _ ≤ (ε * N * Xp (w X) X ^ 2) / N := by
        apply div_le_div_of_nonneg_right _ hN0.le
        simpa [q, L, mul_assoc] using hfin
    _ = ε * Xp (w X) X ^ 2 := by field_simp

/-! ## R9's `R8Dom` -/

/-- **R9's `R8Dom` from `GBParams`** with `C = 4 max(B/χ(0)², 1)²`: the cut weights
`F^{(y)}_{j,u}` (`E/R9_Defs.lean`) are dominated by `μ^{(y)}_{u,j}` for `j ∈ J_k`. Each factor
is supported on `(X', 2^{d+1} X']` (the cut), where `GBParams` gives `Λ̃_j ≤ c ν_j`; a product
of two such factors is `≤ 4c² μ` (E's `pair_le`) or `0`. CONDITIONAL on `GBParams` (proved in
`R8b_Params`); PROVED (compiled). -/
theorem r8Dom_of {χ : ℝ → ℝ} (hχ : ChiAdm χ) {d k : ℕ} (hk : 1 ≤ k) (hkd : k ≤ d)
    {η κ B : ℝ} (hB : 0 ≤ B) {w : ℝ → ℕ} (hP : GBParams d η κ B w) :
    E.R9.R8Dom χ κ d k η (4 * max (B / χ 0 ^ 2) 1 ^ 2) w := by
  filter_upwards [hP] with X hPX
  intro H b r hv y _hy u _hu j hj n
  obtain ⟨hR1, -, -, hX', hdomP⟩ := hPX H b r hv
  set cc : ℝ := max (B / χ 0 ^ 2) 1 with hcc
  have hc : 1 ≤ cc := le_max_right _ _
  have hD := slotDom_of hχ hR1 hB hX' hdomP
  have hR : 1 ≤ Rpar κ (w X) H := hR1.le
  have hjd : j ≤ d := by
    rcases mem_insert.mp hj with h | h
    · omega
    · exact (mem_Icc.mp h).2
  have hX0 : 0 ≤ Xp (w X) X := hX'.le
  have h21 : (2 : ℝ) ^ (d + 1) * Xp (w X) X ≤ 2 ^ (d + 2) * Xp (w X) X :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) hX0
  have h2 : (2 : ℝ) * Xp (w X) X ≤ 2 ^ (d + 2) * Xp (w X) X := by
    have h2' : (2 : ℝ) ≤ 2 ^ (d + 2) := by
      calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ (d + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
    exact mul_le_mul_of_nonneg_right h2' hX0
  -- a product of two factors supported on the cut
  have key : ∀ (A : ℤ → ℝ) (j' : ℕ),
      (∀ z, A z ≠ 0 → Xp (w X) X < z ∧ (z : ℝ) ≤ 2 ^ (d + 2) * Xp (w X) X) →
      (∀ z : ℤ, Xp (w X) X < z → (z : ℝ) ≤ 2 ^ (d + 2) * Xp (w X) X →
        |A z| ≤ cc * (nuW χ (w X) (Rpar κ (w X) H) (bJ b r j') z + 1)) →
      ∀ z, |A z * A (z + y)| ≤ 4 * cc ^ 2 * muP χ (w X) (Rpar κ (w X) H) (bJ b r j') y z := by
    intro A j' hA hAb z
    have hμ := muP_ge χ (w X) (Rpar κ (w X) H) hR (bJ b r j') y z
    have hμ0 : 0 ≤ 4 * cc ^ 2 * muP χ (w X) (Rpar κ (w X) H) (bJ b r j') y z :=
      mul_nonneg (by positivity) (by linarith)
    by_cases h1 : A z = 0
    · rw [h1, zero_mul, abs_zero]; exact hμ0
    by_cases h2' : A (z + y) = 0
    · rw [h2', mul_zero, abs_zero]; exact hμ0
    obtain ⟨a1, a2⟩ := hA z h1
    obtain ⟨b1, b2⟩ := hA (z + y) h2'
    exact pair_le A j' y z hR (by linarith) (hAb z a1 a2) (hAb (z + y) b1 b2)
  -- localisation
  have hloc : ∀ F : ℤ → ℝ,
      (∀ z, |F z| ≤ 4 * cc ^ 2 * muP χ (w X) (Rpar κ (w X) H) (bJ b r j) y z) →
      |locU (Ns d (w X) H) F u n| ≤ 4 * cc ^ 2 * E.R9.mu χ κ (w X) H b r j y u n := by
    intro F hF
    have hμ := muP_ge χ (w X) (Rpar κ (w X) H) hR (bJ b r j) y (u + n)
    unfold locU indN E.R9.mu
    split_ifs
    · rw [mul_one]; exact hF _
    · rw [mul_zero, abs_zero]; exact mul_nonneg (by positivity) (by linarith)
  have hnu : ∀ (j' : ℕ) (z : ℤ), 0 ≤ cc * (nuW χ (w X) (Rpar κ (w X) H) (bJ b r j') z + 1) :=
    fun j' z => mul_nonneg (by linarith)
      (by linarith [nuW_nonneg χ (w X) (Rpar κ (w X) H) hR (bJ b r j') z])
  unfold E.R9.Fcut
  split_ifs with hj0
  · -- `j = 0`: `Λ̃_0` is cut to `(X', 2X']`
    subst hj0
    apply hloc
    refine key (LtZ (w X) b r X 0) 0 ?_ ?_
    · intro z h
      unfold LtZ at h
      rw [if_pos rfl] at h
      split_ifs at h with hx
      · exact ⟨(lt_of_mem_xWin hx).1, (lt_of_mem_xWin hx).2.trans h2⟩
      · exact absurd rfl h
    · intro z hz hz'
      exact abs_LtZ_le X 0 z hR hc (hD 0 (Nat.zero_le _) z hz hz')
  · apply hloc
    intro z
    unfold Fy
    split_ifs with hjk
    · rw [hjk]
      refine key (fZ d k (w X) b r X) k ?_ ?_ z
      · intro z' h
        obtain ⟨a1, a2⟩ := fZ_support (d := d) (k := k) (b := b) (r := r) hX' z' h
        exact ⟨a1, a2.trans h21⟩
      · intro z' hz hz'
        exact abs_fZ_le d k X z' hR hc (hD k hkd z' hz hz')
    · refine key (E.R9.LtC d (w X) b r X j) j ?_ ?_ z
      · intro z' h
        unfold E.R9.LtC E.R9.cutI at h
        rw [if_neg hj0] at h
        split_ifs at h with hcut
        · exact ⟨hcut.1, hcut.2.trans h21⟩
        · exact absurd (mul_zero _) h
      · intro z' hz hz'
        unfold E.R9.LtC E.R9.cutI
        rw [if_neg hj0]
        split_ifs
        · rw [mul_one]; exact abs_LtZ_le X j z' hR hc (hD j hjd z' hz hz')
        · rw [mul_zero, abs_zero]; exact hnu j z'

end H4P.HL.E.R8b
