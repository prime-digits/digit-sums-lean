import DigitSums.H4P.HL.E.T1Prop34Shift

/-!
# T1Prop34: [TZ18, Prop. 3.4], case `K' = 0`, for `μ^{(y)}_{u,j}` (products of `U^m_{q_j[L]}` duals)

For `1`-bounded `f_{j,ω}` and `F_j = 𝒟^m_{q_j[L]}((f_{j,ω})_ω)` with `q_j r_j = Q`, `0 ≤ r_j ≤ R`:
`|E_x (μ(x) - 1) ∏_{j<K} F_j(x)| ≤ K (2mRT/L) E|μ - 1| + (2^{2^m} ε)^{1/2^m}`
whenever `MajorantM4` holds at the point with accuracy `ε` (`MPt`) and the clearing box
`□(Q[T], …, Q[T])` meets its size conditions. Proof: `K0_abstract` (clearing denominators +
Gowers–Cauchy–Schwarz), `shiftInv_qL`, and `guForms_sub` for the box `□(Q[T]^m)`.
-/

open Finset MvPolynomial
open H4P.SpecHL H4P.HL2a H4P.HL H4P.HL.C3 H4P.HL.D.R15 H4P.HL.D.R8
open H4P.HL.E.R9f.CFZBox

namespace H4P.HL.E.T1Dens

/-- `‖μ - 1‖^{2^m}_{U^m(Q[T])}` is at most `2^{2^m} ε`. -/
theorem guU_sub {d : ℕ} {Lmax Cc : ℝ} {χ : ℝ → ℝ} {w : ℕ} {Rr : ℝ} {b r j : ℕ} {y u : ℤ}
    {Nt : ℕ} [NeZero Nt] {Hr AC ε : ℝ} (hM : MPt d Lmax Cc χ w Rr b r y u Nt Hr AC ε)
    (hj : j ≤ d) (hε : 0 ≤ ε) (hd : 1 ≤ d) (m : ℕ) (Q : ℤ) (hQ : Q ≠ 0) (T : ℕ)
    (hσC : ((2 * m : ℕ) : ℝ) + 1 ≤ Cc) (hL : ((2 ^ m : ℕ) : ℝ) ≤ Lmax)
    (hT : Hr ≤ T ∧ T ≤ Nt) (hT1 : 1 ≤ T) (hNt : Hr ≤ Nt)
    (hQC : (m : ℝ) * |(Q : ℝ)| ≤ AC) (hQT : (m : ℝ) * (|(Q : ℝ)| * T) ≤ AC * Nt) :
    |boxPow (fun _ : Fin m => Q) (fun _ => Icc (1 : ℤ) T)
        (fun z => mT χ w Rr (bJ b r j) y u Nt z - 1)| ≤ 2 ^ (2 ^ m) * ε := by
  have h := guForms_sub (τ := Empty) hM hj hε hd (fun _ : Fin m => C Q) Empty.elim Empty.elim
    (fun _ => 0) (fun _ => T) (by simpa using hσC) hL (fun a => a.elim) (fun _ => hT)
    (fun a => a.elim) (fun _ => hT1) hNt (fun _ => by simpa using hQ)
    (fun _ => (totalDegree_C Q).le.trans (Nat.zero_le _))
    (abs_nonneg (Q : ℝ)) (fun _ s => by
      rw [coeff_C]; split_ifs
      · exact le_rfl
      · simp) hQC (BR := |(Q : ℝ)|) (BS := T) (fun _ _ _ => by simp)
    (fun _ p h1 h2 => by
      rw [abs_le]; constructor
      · have : (0 : ℝ) ≤ p := by exact_mod_cast (by omega : (0 : ℤ) ≤ p)
        have : (0 : ℝ) ≤ T := by positivity
        linarith
      · have : p ≤ (T : ℤ) := by omega
        exact_mod_cast this) hQT
  have hne : (boxS (Empty.elim : Empty → ℤ) (Empty.elim : Empty → ℕ)).Nonempty :=
    boxS_nonempty _ _ (fun a => a.elim)
  simp only [eval_C, zero_add] at h
  rw [avg_const hne] at h
  exact h

set_option maxHeartbeats 800000 in
/-- **[TZ18, Prop. 3.4], `K' = 0`, for `μ`.** -/
theorem K0_mu {d : ℕ} {Lmax Cc : ℝ} {χ : ℝ → ℝ} {w : ℕ} {Rr : ℝ} {b r j : ℕ} {y u : ℤ}
    {Nt : ℕ} [NeZero Nt] {Hr AC ε : ℝ} (hM : MPt d Lmax Cc χ w Rr b r y u Nt Hr AC ε)
    (hj : j ≤ d) (hε : 0 ≤ ε) (hd : 1 ≤ d) (m : ℕ) (Q : ℤ) (hQ : Q ≠ 0) (T : ℕ)
    (hσC : ((2 * m : ℕ) : ℝ) + 1 ≤ Cc) (hLm : ((2 ^ m : ℕ) : ℝ) ≤ Lmax)
    (hT : Hr ≤ T ∧ T ≤ Nt) (hT1 : 1 ≤ T) (hNt : Hr ≤ Nt)
    (hQC : (m : ℝ) * |(Q : ℝ)| ≤ AC) (hQT : (m : ℝ) * (|(Q : ℝ)| * T) ≤ AC * Nt)
    {K L : ℕ} (hL1 : 1 ≤ L) (q rr : Fin K → ℤ) (hqr : ∀ k, q k * rr k = Q) {Rm : ℝ}
    (hrr : ∀ k, 0 ≤ rr k ∧ (rr k : ℝ) ≤ Rm)
    (f : Fin K → (Fin m → Bool) → ZMod Nt → ℝ) (hf : ∀ k ω z, |f k ω z| ≤ 1) :
    |avg univ (fun x => (mT χ w Rr (bJ b r j) y u Nt x - 1) *
        ∏ k, gDual (Fintype.piFinset fun _ : Fin m => Icc (1 : ℤ) L ×ˢ Icc (1 : ℤ) L)
          (fun θ i => q k * ((θ i).1 - (θ i).2)) (f k) x)| ≤
      K * (2 * m * Rm * T / L) * avg univ (fun x => |mT χ w Rr (bJ b r j) y u Nt x - 1|) +
        (2 ^ (2 ^ m) * ε) ^ ((2 ^ m : ℕ) : ℝ)⁻¹ := by
  have hinv : ∀ k, ShiftInv (Fintype.piFinset fun _ : Fin m => Icc (1 : ℤ) L ×ˢ Icc (1 : ℤ) L)
      (fun θ i => q k * ((θ i).1 - (θ i).2)) (fun _ => Q) (fun _ => Icc (1 : ℤ) T)
      (2 * m * Rm * T / L) := by
    intro k p hp g hg
    have := shiftInv_qL (m := m) (T := T) hL1 (q k) (rr k) (hrr k).1 p hp g hg
    rw [hqr k] at this
    refine this.trans ?_
    have hLr : (0 : ℝ) < L := by exact_mod_cast hL1
    refine div_le_div_of_nonneg_right ?_ hLr.le
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hrr k).2 (by positivity))
      (by positivity)
  have h0 := K0_abstract (fun _ : Fin m => Q) (fun _ => Icc (1 : ℤ) T)
    (fun _ => nonempty_Icc.2 (by exact_mod_cast hT1))
    (fun x => mT χ w Rr (bJ b r j) y u Nt x - 1)
    (fun _ => Fintype.piFinset fun _ : Fin m => Icc (1 : ℤ) L ×ˢ Icc (1 : ℤ) L)
    (fun k θ i => q k * ((θ i).1 - (θ i).2)) f hf hinv
  refine h0.trans (add_le_add le_rfl ?_)
  have hg := guU_sub hM hj hε hd m Q hQ T hσC hLm hT hT1 hNt hQC hQT
  exact Real.rpow_le_rpow (abs_nonneg _) hg (by positivity)

end H4P.HL.E.T1Dens

#print axioms H4P.HL.E.T1Dens.K0_mu
#print axioms H4P.HL.E.T1Dens.guForms_sub
