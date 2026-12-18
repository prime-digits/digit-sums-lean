import DigitSums.H4P.HL.E.R8_GoodBound
import DigitSums.H4P.HL.D.R8_SecondMoment

/-!
# Node R8, consumer bridge R8.9 (Duet E): R15's `SecondMoment` from R8

Consumer: R15's `SecondMoment` (l.384–391 of v7.3; R7's `hL2`). Duet D reduced it
(`D/R8_SecondMoment.lean`, REPORTED) to `GoodBound` (proved here from `MajorantM4` in
`R8_GoodBound.lean`) and `ExcSecondMoment`, and `ExcSecondMoment` to `ExcPointwise` + `MeanSq`.

STATUS: COMPILED by seat r8 on 2026-12-18 (Lean v4.37.0-rc1, rc=0, no `sorry`; `#print axioms` of
the main results: propext, Classical.choice, Quot.sound; see /home/claude/gatetools/ax-r8.lean).

## The exceptional shifts (l.384)

The paper: "the same proof therefore bounds this average by `≪ e^{c_d S(y)}` for every `y ≠ 0`"
(`MajorantExc`, R8.9, OPEN — the paper's own claim; its proof is the local-factor computation
of R8.5 with the extra factor `∏_{p | y, p > w}(1 + O(1/p))`, see the main file). With it:

* `y ≠ 0`, `y ∈ E`: `|Φ(y,u)| ≤ C'^L formsAvg ≤ C'^L C e^{c S(y)}` (`abs_Phi_le`, which does not
  use `y ∉ E`).
* `y = 0`: the degenerate term, `|Φ(0,u)| ≤ X'^{1/2}` (`ZeroShift`, OPEN, elementary:
  `|F_j| ≤ (W/φ(W))² log² X`, so `|Φ(0,u)| ≤ (log X)^{O(d)}`).
* `∑_{|y|<X'} e^{2cS(y)} ≪_c X'` (`MeanSqExp`, OPEN, elementary: `e^{2cS(y)} ≤ ∑_{e | y} g(e)`
  with `g` multiplicative, `g(p) ≪ 1/p`, supported on squarefree `e` with prime factors `> w`).

Then D's `excSecondMoment_of` and `secondMoment_of_good_exc` (REPORTED) give `SecondMoment`.
-/

open Finset Filter Real
open H4P.SpecHL H4P.HL2a H4P.HL H4P.HL.C3 H4P.HL.D.R15 H4P.HL.D.R8

namespace H4P.HL.E.R8

/-- **R8.9-zero (open, elementary).** The degenerate shift `y = 0`. -/
def ZeroShift (d k : ℕ) (η : ℝ) (w : ℝ → ℕ) : Prop :=
  EvU d η w fun X H b r => ∀ u ∈ uWin (Xp (w X) X) (Ns d (w X) H),
    |Phi d k (w X) X H b r 0 u| ≤ Xp (w X) X ^ (1 / 2 : ℝ)

/-- **R8.9-mean (open, elementary).** `∑_{|y|<X'} e^{c S_w(y)} ≪_c X'`. -/
def MeanSqExp (w : ℝ → ℕ) : Prop :=
  ∀ c : ℝ, ∃ C : ℝ, ∀ᶠ X : ℝ in atTop,
    ∑ y ∈ yWin (Xp (w X) X), Real.exp (c * SwR (w X) y.natAbs) ≤ C * Xp (w X) X

/-- The one-variable system of `R8_GoodBound` satisfies `SysOK` at a Bertrand prime. -/
theorem sysOK_one {d k : ℕ} (hk : 1 ≤ k) (hkd : k ≤ d) {Cc κ : ℝ} (hCc : 1 ≤ Cc) {w : ℕ}
    {X : ℝ} {H r : ℕ} {u : ℤ} (hu : u ∈ uWin (Xp w X) (Ns d w H)) (hN1 : 1 ≤ Ns d w H)
    {p : ℕ} (hp : p.Prime) (hp1 : 8 * Ns d w H < p) (hp2 : p ≤ 2 * (8 * Ns d w H))
    (hTZ : TZForms d (Apar κ w ^ Cc) p (fun _ : Fin 1 => (0 : ℤ)) (fun _ => 2 * Hp w H)
      (sysP (primorial w) r k d)) :
    SysOK d ((d : ℝ) + 2) Cc κ w X H u p (sysJ k d) (fun _ => 0) (fun _ => 2 * Hp w H)
      (Icc 1 (Ns d w H : ℤ)) (sysP (primorial w) r k d) := by
  set N := Ns d w H
  set M := 2 * Hp w H
  have hNp : N ≤ p := by omega
  have hHp1 : 1 ≤ M := by
    rcases Nat.eq_zero_or_pos M with h0 | h0
    · exfalso
      have : N = 0 := by
        show Ns d w H = 0
        unfold Ns
        rw [show 2 * Hp w H = 0 from h0, zero_pow (by omega), mul_zero]
      omega
    · exact h0
  have hMN : M ≤ N := by
    have h1 : M ≤ M ^ d := Nat.le_self_pow (by omega) M
    have h2 : M ^ d ≤ primorial w ^ (d - 1) * M ^ d :=
      Nat.le_mul_of_pos_left _ (pow_pos (HL2a.primorial_pos _) _)
    exact h1.trans h2
  have hsqrt : ∀ n : ℕ, M ≤ n → (2 * (Hp w H : ℝ)) ^ (1 / 2 : ℝ) ≤ n := by
    intro n hn
    have hM1 : (1 : ℝ) ≤ 2 * (Hp w H : ℝ) := by
      have : (1 : ℝ) ≤ ((2 * Hp w H : ℕ) : ℝ) := by exact_mod_cast hHp1
      push_cast at this; exact this
    calc (2 * (Hp w H : ℝ)) ^ (1 / 2 : ℝ) ≤ (2 * (Hp w H : ℝ)) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num)
      _ = (M : ℝ) := by
          rw [Real.rpow_one]; show _ = ((2 * Hp w H : ℕ) : ℝ); push_cast; ring
      _ ≤ n := by exact_mod_cast hn
  exact
    { hu := hu
      hN := hp
      hN8 := hp1.le
      hN16 := by omega
      hL1 := by omega
      hL := by
        have : d + 1 - k + 1 ≤ d + 2 := by omega
        exact_mod_cast this
      hm1 := le_rfl
      hm := by simpa using hCc
      hjj := by
        intro i
        induction i using Fin.cases with
        | zero => simp [sysJ]
        | succ i => simp only [sysJ, Fin.cons_succ]; have := i.isLt; omega
      hM := fun _ => ⟨hsqrt M le_rfl, hMN.trans hNp⟩
      hI := ⟨1, N, rfl⟩
      hIsub := Icc_subset_Icc le_rfl (by exact_mod_cast hNp)
      hIcard := by rw [Int.card_Icc]; exact hsqrt _ (by omega)
      hP := hTZ }

/-- **`ExcPointwise` from `MajorantExc` + `ZeroShift`**, with the majorant
`g_X(y) = X'^{1/2}` at `y = 0` and `C₀ e^{c S_w(y)}` otherwise. -/
theorem excPointwise_of {d k : ℕ} (hk : 1 ≤ k) (hkd : k ≤ d) {η κ Cc B : ℝ} (hCc : 1 ≤ Cc)
    (hB : 0 ≤ B) {χ : ℝ → ℝ} (hχ : ChiAdm χ) {w : ℝ → ℕ}
    (hE : MajorantExc d η ((d : ℝ) + 2) Cc κ χ w) (hP : GBParams d η κ B w)
    (hS : SystemTZ d η κ Cc w) (hZ : ZeroShift d k η w) :
    ∃ C₀ c : ℝ, ExcPointwise d k η w fun X y =>
      if y = 0 then Xp (w X) X ^ (1 / 2 : ℝ) else C₀ * Real.exp (c * SwR (w X) y.natAbs) := by
  obtain ⟨C, c', hEev⟩ := hE
  set cc : ℝ := max (B / χ 0 ^ 2) 1
  refine ⟨(4 * cc ^ 2) ^ (d + 1 - k + 1) * C, c', ?_⟩
  filter_upwards [hEev, hP, hS, hZ] with X hEX hPX hSX hZX
  intro H b r hv y hy u hu
  beta_reduce
  by_cases hy0 : y = 0
  · subst hy0; rw [if_pos rfl]; exact hZX H b r hv u hu
  rw [if_neg hy0]
  obtain ⟨hR1, hN, hN1, hX', hdomP⟩ := hPX H b r hv
  set N := Ns d (w X) H
  obtain ⟨p, hp, hp1, hp2⟩ := Nat.exists_prime_lt_and_le_two_mul (8 * N) (by omega)
  have hNp : N ≤ p := by omega
  have hc : 1 ≤ cc := le_max_right _ _
  have hD := slotDom_of hχ hR1 hB hX' hdomP
  have hyY : y ∈ yWin (Xp (w X) X) := Ew_subset_yWin (w X) X hX'.le hy
  have hy' : |(y : ℝ)| < Xp (w X) X := (mem_yWin _ y).mp hyY
  have hu' : (u : ℝ) ≤ 2 * Xp (w X) X := Int.le_floor.mp (mem_Ioc.mp hu).2
  have hΦ := abs_Phi_le (H := H) (b := b) (r := r) hk hkd hR1.le hc hD y u p hNp hN hX' hu' hy'
  have hsys := sysOK_one (X := X) hk hkd hCc hu hN1 hp hp1 hp2 (hSX H b r hv k hk hkd p hp1.le)
  have hF := hEX H b r hv y hyY hy0 u p _ 1 (sysJ k d) (fun _ => 0) (fun _ => 2 * Hp (w X) H)
    (Icc 1 (N : ℤ)) (sysP (primorial (w X)) r k d) hsys
  have hpow : 0 ≤ (4 * cc ^ 2) ^ (d + 1 - k + 1) := by positivity
  calc |Phi d k (w X) X H b r y u|
      ≤ (4 * cc ^ 2) ^ (d + 1 - k + 1) * formsAvg χ (w X) (Rpar κ (w X) H) b r y u p
          (Icc 1 (N : ℤ)) (fun _ => 0) (fun _ => 2 * Hp (w X) H) (sysP (primorial (w X)) r k d)
          (sysJ k d) := hΦ
    _ ≤ (4 * cc ^ 2) ^ (d + 1 - k + 1) * (C * Real.exp (c' * SwR (w X) y.natAbs)) :=
        mul_le_mul_of_nonneg_left hF hpow
    _ = (4 * cc ^ 2) ^ (d + 1 - k + 1) * C * Real.exp (c' * SwR (w X) y.natAbs) := by ring

/-- **`MeanSq` for that majorant** from `MeanSqExp`. -/
theorem meanSq_of {w : ℝ → ℕ} (hMS : MeanSqExp w) (C₀ c : ℝ) :
    MeanSq w fun X y =>
      if y = 0 then Xp (w X) X ^ (1 / 2 : ℝ) else C₀ * Real.exp (c * SwR (w X) y.natAbs) := by
  obtain ⟨C, hC⟩ := hMS (2 * c)
  refine ⟨1 + C₀ ^ 2 * max C 0, ?_⟩
  filter_upwards [hC, eventually_gt_atTop (0 : ℝ)] with X hCX hX0
  -- `X' ≥ 0` for `X > 0`
  have hXp : 0 ≤ Xp (w X) X := by
    unfold Xp; have := HL2a.primorial_pos (w X); positivity
  set Y := yWin (Xp (w X) X)
  set ex : ℤ → ℝ := fun y => Real.exp (2 * c * SwR (w X) y.natAbs)
  have hpt : ∀ y ∈ Y, (if y = 0 then Xp (w X) X ^ (1 / 2 : ℝ)
      else C₀ * Real.exp (c * SwR (w X) y.natAbs)) ^ 2 ≤
        (if y = 0 then Xp (w X) X else 0) + C₀ ^ 2 * ex y := by
    intro y _
    have hex : 0 ≤ C₀ ^ 2 * ex y := by positivity
    split_ifs with h
    · rw [← Real.rpow_natCast, ← Real.rpow_mul hXp]; norm_num; linarith
    · rw [mul_pow, ← Real.exp_natCast_mul]
      simp only [ex, zero_add]
      have : ((2 : ℕ) : ℝ) * (c * SwR (w X) y.natAbs) = 2 * c * SwR (w X) y.natAbs := by
        push_cast; ring
      rw [this]
  have hsum0 : ∑ y ∈ Y, (if y = 0 then Xp (w X) X else 0) ≤ Xp (w X) X := by
    rw [sum_ite_eq']; split_ifs <;> linarith
  have hex : ∑ y ∈ Y, ex y ≤ max C 0 * Xp (w X) X :=
    hCX.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hXp)
  calc ∑ y ∈ Y, (if y = 0 then Xp (w X) X ^ (1 / 2 : ℝ)
        else C₀ * Real.exp (c * SwR (w X) y.natAbs)) ^ 2
      ≤ ∑ y ∈ Y, ((if y = 0 then Xp (w X) X else 0) + C₀ ^ 2 * ex y) := sum_le_sum hpt
    _ = ∑ y ∈ Y, (if y = 0 then Xp (w X) X else 0) + C₀ ^ 2 * ∑ y ∈ Y, ex y := by
        rw [sum_add_distrib, mul_sum]
    _ ≤ Xp (w X) X + C₀ ^ 2 * (max C 0 * Xp (w X) X) := by
        gcongr
    _ = (1 + C₀ ^ 2 * max C 0) * Xp (w X) X := by ring

/-- **R15's `SecondMoment` from R8** (`MajorantM4`, `MajorantExc`) and the open elementary
sub-nodes `GBParams`, `SystemTZ`, `ZeroShift`, `MeanSqExp`, through D's reductions (REPORTED). -/
theorem secondMoment_of_R8 {d k : ℕ} (hk : 1 ≤ k) (hkd : k ≤ d) {η κ Cc B : ℝ} (hη : 0 < η)
    (hCc : 1 ≤ Cc) (hB : 0 ≤ B) {χ : ℝ → ℝ} (hχ : ChiAdm χ) {w : ℝ → ℕ}
    (hWlog : ∀ᶠ X : ℝ in atTop, (primorial (w X) : ℝ) ≤ Real.log X)
    (hM : MajorantM4 d η ((d : ℝ) + 2) Cc κ χ w)
    (hE : MajorantExc d η ((d : ℝ) + 2) Cc κ χ w) (hP : GBParams d η κ B w)
    (hS : SystemTZ d η κ Cc w) (hZ : ZeroShift d k η w) (hMS : MeanSqExp w) :
    SecondMoment d k η w := by
  have hd : 1 ≤ d := le_trans hk hkd
  obtain ⟨C₀, c, hEP⟩ := excPointwise_of hk hkd hCc hB hχ hE hP hS hZ
  exact secondMoment_of_good_exc d k hd η hη w hWlog
    (goodBound_of_majorantM4 hk hkd hCc hB hχ hM hP hS)
    (excSecondMoment_of d k hd η hη w hWlog _ hEP (meanSq_of hMS C₀ c))

end H4P.HL.E.R8
