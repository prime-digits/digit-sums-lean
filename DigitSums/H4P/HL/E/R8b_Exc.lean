import DigitSums.H4P.HL.E.R8b_Params

/-!
# Node R8 (Duet E, seat R8b): the elementary exceptional-shift facts `ZeroShift`, `MeanSqExp`

Paper: `H4-final-v7.3.tex`, l.384–391 (R15's second moment over the exceptional shifts). The
two statements are the open elementary sub-nodes R8.9-zero and R8.9-mean of the earlier Duet E
seat (`E/R8_SecondMoment.lean`).

STATUS: COMPILED by seat r8 on 2026-12-18 (Lean v4.37.0-rc1, rc=0, no `sorry`; `#print axioms` of
the main results: propext, Classical.choice, Quot.sound; see /home/claude/gatetools/ax-r8.lean).

* `zeroShift_of`: `|Φ(0,u)| ≤ X'^{1/2}` for large `X`. Every factor of `Φ(0,u)` is a product
  of two values of `Λ̃_j` or of `f = (Λ̃_k − 1)1_{cut}` at arguments `z ≤ (2^d+2)X'`, each
  `≤ log(Wz + b_j) ≤ 2 log X`; so `|Φ(0,u)| ≤ (2 log X)^{2(d−k+2)} ≤ X'^{1/2}`. Uses
  `W ≤ log X` (D's `hWlog`).
* `meanSqExp_of`: `∑_{|y|<X'} e^{c S_w(y)} ≤ (1 + 2e^{3a}) X'`, `a = e^{max(c,0)} − 1`:
  `e^{c'/p} ≤ 1 + a/p` (convexity), expand `∏_{p | y, p > w}(1 + a/p)` over subsets `t`,
  count the nonzero multiples of `∏ t` in `(−X', X')` (`≤ 2X'/∏ t`), and
  `∏_{p < X'}(1 + a/p²) ≤ exp(a ζ(2)) ≤ e^{3a}` (Mathlib's `hasSum_zeta_two`). Uses
  `W ≤ log X` only for `X' ≥ 1`.
-/

open Finset Filter Real
open H4P.SpecHL H4P.HL2a H4P.HL H4P.HL.C3 H4P.HL.D.R15 H4P.HL.D.R8 H4P.HL.E.R8

namespace H4P.HL.E.R8b

/-! ## `Λ̃ ≤ 2 log X` -/

/-- `Λ̃_j(t) ≤ log(Wt + b_j)`. -/
theorem lamTilde_le_log (w b r j t : ℕ) :
    LamTilde w b r j t ≤ Real.log ((primorial w * t + (b + shift r j) : ℕ) : ℝ) := by
  have hW0 : (0 : ℝ) < primorial w := by exact_mod_cast HL2a.primorial_pos w
  have ha1 : (Nat.totient (primorial w) : ℝ) / primorial w ≤ 1 := by
    rw [div_le_one hW0]; exact_mod_cast Nat.totient_le _
  have hv : ∀ n : ℕ, 0 ≤ vMp n ∧ vMp n ≤ Real.log n := by
    intro n
    unfold vMp vM
    split_ifs
    · exact ⟨ArithmeticFunction.vonMangoldt_nonneg, ArithmeticFunction.vonMangoldt_le_log⟩
    · exact ⟨le_rfl, Real.log_natCast_nonneg n⟩
  unfold LamTilde
  obtain ⟨hv0, hv1⟩ := hv (primorial w * t + (b + shift r j))
  calc (Nat.totient (primorial w) : ℝ) / primorial w * vMp (primorial w * t + (b + shift r j))
      ≤ 1 * vMp (primorial w * t + (b + shift r j)) := mul_le_mul_of_nonneg_right ha1 hv0
    _ = vMp (primorial w * t + (b + shift r j)) := one_mul _
    _ ≤ _ := hv1

/-- `log n ≤ 2 log X` for `n ≤ X²`, `X ≥ 1`. -/
theorem log_le_two_log {n : ℕ} {X : ℝ} (hX : 1 ≤ X) (hn : (n : ℝ) ≤ X ^ 2) :
    Real.log n ≤ 2 * Real.log X := by
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · rw [h0, Nat.cast_zero, Real.log_zero]; have := Real.log_nonneg hX; linarith
  · have h := Real.log_le_log (by exact_mod_cast hpos) hn
    rwa [Real.log_pow, Nat.cast_ofNat] at h

/-! ## A crude bound for `pelOp` -/

/-- `|Λ(f_0, (f_i))| ≤ T_0 T^{#J}` for `|f_0| ≤ T_0`, `|f_i| ≤ T`, `f_0` supported on `[N]`. -/
theorem abs_pelOp_le {ι : Type*} (N M : ℕ) (J : Finset ι) (P : ι → ℕ → ℤ) (f0 : ℤ → ℝ)
    (f : ι → ℤ → ℝ) (hf0 : ∀ x, x ∉ Icc (1 : ℤ) N → f0 x = 0) (T0 T : ℝ) (hT : 0 ≤ T)
    (h0 : ∀ x, |f0 x| ≤ T0) (h1 : ∀ i ∈ J, ∀ z, |f i z| ≤ T) :
    |pelOp N M J P f0 f| ≤ T0 * T ^ #J := by
  have hT0 : 0 ≤ T0 := (abs_nonneg _).trans (h0 0)
  have hc : 0 ≤ T0 * T ^ #J := mul_nonneg hT0 (pow_nonneg hT _)
  rw [pelOp_eq_sum N M J P f0 f hf0]
  have hterm : ∀ x ∈ Icc (1 : ℤ) N, ∀ m ∈ Icc 1 M,
      |f0 x * ∏ i ∈ J, f i (x + P i m)| ≤ T0 * T ^ #J := by
    intro x _ m _
    rw [abs_mul, abs_prod]
    refine mul_le_mul (h0 x) ?_ (prod_nonneg fun _ _ => abs_nonneg _) hT0
    calc ∏ i ∈ J, |f i (x + P i m)| ≤ ∏ _i ∈ J, T :=
          prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i hi => h1 i hi _)
      _ = T ^ #J := prod_const _
  have hS : |∑ x ∈ Icc (1 : ℤ) N, ∑ m ∈ Icc 1 M, f0 x * ∏ i ∈ J, f i (x + P i m)| ≤
      (N : ℝ) * M * (T0 * T ^ #J) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ x ∈ Icc (1 : ℤ) N, |∑ m ∈ Icc 1 M, f0 x * ∏ i ∈ J, f i (x + P i m)|
        ≤ ∑ _x ∈ Icc (1 : ℤ) N, ∑ _m ∈ Icc 1 M, T0 * T ^ #J :=
          sum_le_sum fun x hx =>
            (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m hm => hterm x hx m hm)
      _ = (N : ℝ) * M * (T0 * T ^ #J) := by
          rw [sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, Int.card_Icc, Nat.card_Icc,
            add_sub_cancel_right, Nat.add_sub_cancel, Int.toNat_natCast]
          ring
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / ((N : ℝ) * M))]
  rcases eq_or_lt_of_le (by positivity : (0 : ℝ) ≤ (N : ℝ) * M) with h | h
  · rw [← h, div_zero, zero_mul]; exact hc
  · refine (mul_le_mul_of_nonneg_left hS (by positivity)).trans (le_of_eq ?_)
    rw [← mul_assoc, one_div_mul_cancel h.ne', one_mul]

/-! ## `ZeroShift` -/

/-- **R8.9-zero (`ZeroShift`)** from `W ≤ log X`. PROVED (compiled). -/
theorem zeroShift_of {d k : ℕ} (hk : 1 ≤ k) (hkd : k ≤ d) {η : ℝ} (hη : 0 < η) {w : ℝ → ℕ}
    (hWlog : ∀ᶠ X : ℝ in atTop, (primorial (w X) : ℝ) ≤ Real.log X) : ZeroShift d k η w := by
  have hd : 1 ≤ d := le_trans hk hkd
  have hpowlog := (isLittleO_pow_log_id_atTop (n := 4 * (d + 1) + 1)).bound
    (by positivity : (0 : ℝ) < 1 / 2 ^ (4 * (d + 1) + 1))
  have hpowlog2 := (isLittleO_pow_log_id_atTop (n := d)).bound one_pos
  filter_upwards [hWlog, ev_logs η hη 0, hpowlog, hpowlog2,
    eventually_ge_atTop ((2 : ℝ) ^ d + 4)] with X hWX hl hpl hpl2 hXbig
  obtain ⟨hlog, h2, h3⟩ := hl
  intro H b r hv u hu
  obtain ⟨hH1, hH2, hadm⟩ := hv
  obtain ⟨hX0, hXp1, -, -, -, hNsX, -⟩ :=
    inst_facts d hd X η 0 le_rfl (w X) H hlog h2 h3 hWX hH1 hH2
  have hW0 : (0 : ℝ) < primorial (w X) := by exact_mod_cast HL2a.primorial_pos (w X)
  have hX1 : (1 : ℝ) ≤ X := by
    have : Real.log X ≤ X := by nlinarith
    linarith
  -- `(2 log X)^{4(d+1)+1} ≤ X` and `(log X)^d ≤ X`
  have hLe : (2 * Real.log X) ^ (4 * (d + 1) + 1) ≤ X := by
    have h := hpl
    simp only [Real.norm_eq_abs, id] at h
    rw [abs_of_nonneg (pow_nonneg (by linarith : (0 : ℝ) ≤ Real.log X) _), abs_of_pos hX0] at h
    have h2pos : (0 : ℝ) < 2 ^ (4 * (d + 1) + 1) := by positivity
    rw [mul_pow]
    calc (2 : ℝ) ^ (4 * (d + 1) + 1) * Real.log X ^ (4 * (d + 1) + 1)
        ≤ 2 ^ (4 * (d + 1) + 1) * (1 / 2 ^ (4 * (d + 1) + 1) * X) :=
          mul_le_mul_of_nonneg_left h h2pos.le
      _ = X := by field_simp
  have hLd : Real.log X ^ d ≤ X := by
    have h := hpl2
    simp only [Real.norm_eq_abs, id, one_mul] at h
    calc Real.log X ^ d ≤ |Real.log X ^ d| := le_abs_self _
      _ ≤ |X| := h
      _ = X := abs_of_pos hX0
  have hWXp : (primorial (w X) : ℝ) * Xp (w X) X = X := by
    unfold Xp; exact mul_div_cancel₀ X hW0.ne'
  -- the range of the arguments
  set R : ℝ := (2 ^ d + 2) * Xp (w X) X with hR
  have hR0 : 0 ≤ R := mul_nonneg (by positivity) (by linarith)
  have hzrange : ∀ z : ℤ, (z : ℝ) ≤ R → ∀ j ≤ d,
      LamTilde (w X) b r j z.toNat ≤ 2 * Real.log X := by
    intro z hz j hj
    refine (lamTilde_le_log _ _ _ _ _).trans (log_le_two_log hX1 ?_)
    have hzt : ((z.toNat : ℕ) : ℝ) ≤ R := by
      rcases le_or_gt 0 z with h | h
      · have : ((z.toNat : ℕ) : ℝ) = (z : ℝ) := by
          rw [← Int.cast_natCast, Int.toNat_of_nonneg h]
        rw [this]; exact hz
      · rw [Int.toNat_of_nonpos h.le, Nat.cast_zero]; exact hR0
    have hbj : ((b + shift r j : ℕ) : ℝ) ≤ 2 * (primorial (w X) : ℝ) ^ d := bJ_le hd hadm hj
    have hWd : (primorial (w X) : ℝ) ^ d ≤ X :=
      (pow_le_pow_left₀ hW0.le hWX d).trans hLd
    have hA : (primorial (w X) : ℝ) * (z.toNat : ℝ) ≤ (2 ^ d + 2) * X := by
      calc (primorial (w X) : ℝ) * (z.toNat : ℝ) ≤ primorial (w X) * R :=
            mul_le_mul_of_nonneg_left hzt hW0.le
        _ = (2 ^ d + 2) * ((primorial (w X) : ℝ) * Xp (w X) X) := by rw [hR]; ring
        _ = (2 ^ d + 2) * X := by rw [hWXp]
    have hXX : ((2 : ℝ) ^ d + 4) * X ≤ X * X := mul_le_mul_of_nonneg_right hXbig hX0.le
    rw [Nat.cast_add, Nat.cast_mul]
    nlinarith
  have hLt : ∀ j ≤ d, ∀ z : ℤ, (z : ℝ) ≤ R → |LtZ (w X) b r X j z| ≤ 2 * Real.log X := by
    intro j hj z hz
    obtain ⟨h0, h1⟩ := LtZ_bounds (w X) b r X j z
    rw [abs_of_nonneg h0]; exact h1.trans (hzrange z hz j hj)
  have hfZ : ∀ z : ℤ, (z : ℝ) ≤ R → |fZ d k (w X) b r X z| ≤ 2 * Real.log X := by
    intro z hz
    have hl := hzrange z hz k hkd
    have hl0 := lamTilde_nonneg' (w X) b r k z.toNat
    unfold fZ C3.R5BU.fbu fk
    split_ifs
    · rw [mul_one, abs_le]; constructor <;> linarith
    · rw [mul_zero, abs_zero]; linarith
  have hpair : ∀ A : ℤ → ℝ, (∀ z : ℤ, (z : ℝ) ≤ R → |A z| ≤ 2 * Real.log X) →
      ∀ z : ℤ, (z : ℝ) ≤ R → |A z * A (z + 0)| ≤ (2 * Real.log X) ^ 2 := by
    intro A hA z hz
    rw [add_zero, abs_mul, sq]
    exact mul_le_mul (hA z hz) (hA z hz) (abs_nonneg _) (by linarith)
  have hT0 : (0 : ℝ) ≤ (2 * Real.log X) ^ 2 := sq_nonneg _
  have hloc : ∀ G : ℤ → ℝ, (∀ z : ℤ, (z : ℝ) ≤ R → |G z| ≤ (2 * Real.log X) ^ 2) →
      ∀ n : ℤ, |locU (Ns d (w X) H) G u n| ≤ (2 * Real.log X) ^ 2 := by
    intro G hG n
    unfold locU indN
    split_ifs with hn
    · rw [mul_one]
      apply hG
      have hu' : (u : ℝ) ≤ 2 * Xp (w X) X := Int.le_floor.mp (mem_Ioc.mp hu).2
      have hn' : (n : ℝ) ≤ Ns d (w X) H := by exact_mod_cast hn.2
      push_cast
      rw [hR]
      linarith
    · rw [mul_zero, abs_zero]; exact hT0
  -- the final exponent count
  have ha1 : (1 : ℝ) ≤ 2 * Real.log X := by linarith
  have hkey : (2 * Real.log X) ^ (4 * (d + 1)) ≤ Xp (w X) X := by
    unfold Xp
    rw [le_div_iff₀ hW0]
    calc (2 * Real.log X) ^ (4 * (d + 1)) * primorial (w X)
        ≤ (2 * Real.log X) ^ (4 * (d + 1)) * (2 * Real.log X) :=
          mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg (by linarith) _)
      _ = (2 * Real.log X) ^ (4 * (d + 1) + 1) := (pow_succ _ _).symm
      _ ≤ X := hLe
  have hfin : (2 * Real.log X) ^ 2 * ((2 * Real.log X) ^ 2) ^ #(Icc k d) ≤
      Xp (w X) X ^ (1 / 2 : ℝ) := by
    rw [Nat.card_Icc, ← pow_succ', ← pow_mul, ← Real.sqrt_eq_rpow]
    have hle1 : (2 * Real.log X) ^ (2 * (d + 1 - k + 1)) ≤ (2 * Real.log X) ^ (2 * (d + 1)) :=
      pow_le_pow_right₀ ha1 (by omega)
    have hsq : ((2 * Real.log X) ^ (2 * (d + 1))) ^ 2 = (2 * Real.log X) ^ (4 * (d + 1)) := by
      rw [← pow_mul]; congr 1; ring
    calc (2 * Real.log X) ^ (2 * (d + 1 - k + 1)) ≤ (2 * Real.log X) ^ (2 * (d + 1)) := hle1
      _ = Real.sqrt (((2 * Real.log X) ^ (2 * (d + 1))) ^ 2) :=
          (Real.sqrt_sq (pow_nonneg (by linarith) _)).symm
      _ ≤ Real.sqrt (Xp (w X) X) := Real.sqrt_le_sqrt (by rw [hsq]; exact hkey)
  unfold Phi
  refine (abs_pelOp_le _ _ _ _ _ _ ?_ ((2 * Real.log X) ^ 2) ((2 * Real.log X) ^ 2) hT0
    ?_ ?_).trans hfin
  · intro x hx
    simp only [locU, indN]
    rw [if_neg (by simpa [mem_Icc] using hx), mul_zero]
  · exact hloc _ (hpair (LtZ (w X) b r X 0) (hLt 0 (Nat.zero_le _)))
  · intro j hj z
    refine hloc _ (fun z' hz' => ?_) z
    unfold Fy
    split_ifs
    · exact hpair (fZ d k (w X) b r X) hfZ z' hz'
    · exact hpair (LtZ (w X) b r X j) (hLt j (mem_Icc.mp hj).2) z' hz'

/-! ## `MeanSqExp` -/

/-- `e^{ct} ≤ 1 + (e^c − 1) t` for `t ∈ [0, 1]` (convexity of `exp`). -/
theorem exp_mul_le_one_add {c t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.exp (c * t) ≤ 1 + (Real.exp c - 1) * t := by
  have h := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ c) (by linarith : (0 : ℝ) ≤ 1 - t)
    ht0 (by ring : 1 - t + t = 1)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at h
  rw [mul_comm c t]
  linarith

/-- `e^{c S_w(n)} ≤ ∏_{p | n, p > w} (1 + (e^c − 1)/p)`. -/
theorem exp_SwR_le (w : ℝ) (n : ℕ) {c : ℝ} :
    Real.exp (c * SwR w n) ≤ ∏ p ∈ n.primeFactors.filter (fun p : ℕ => w < (p : ℝ)),
      (1 + (Real.exp c - 1) * (1 / (p : ℝ))) := by
  unfold SwR
  rw [mul_sum, Real.exp_sum]
  refine prod_le_prod₀ (fun p _ => (Real.exp_pos _).le) fun p hp => ?_
  have hp' := Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1
  have h1 : (1 : ℝ) ≤ p := by exact_mod_cast hp'.one_lt.le
  exact exp_mul_le_one_add (by positivity) (by rw [div_le_one (by linarith)]; exact h1)

/-- The nonzero multiples of `m ≥ 1` in `(−X', X')` number at most `2X'/m`. -/
theorem card_multiples_yWin {X' : ℝ} (hX : 0 ≤ X') {m : ℕ} (hm : 1 ≤ m) :
    (#((yWin X').filter (fun y : ℤ => y ≠ 0 ∧ m ∣ y.natAbs)) : ℝ) ≤ 2 * X' / m := by
  set S : Finset ℕ := (Ioc 0 ⌊X'⌋₊).filter (fun x => m ∣ x) with hSdef
  have hS : #S = ⌊X'⌋₊ / m := Nat.Ioc_filter_dvd_card_eq_div ⌊X'⌋₊ m
  set Yp := (yWin X').filter (fun y : ℤ => y ≠ 0 ∧ m ∣ y.natAbs ∧ 0 < y)
  set Yn := (yWin X').filter (fun y : ℤ => y ≠ 0 ∧ m ∣ y.natAbs ∧ y < 0)
  have hsplit : (yWin X').filter (fun y : ℤ => y ≠ 0 ∧ m ∣ y.natAbs) ⊆ Yp ∪ Yn := by
    intro y hy
    rw [mem_filter] at hy
    simp only [Yp, Yn, mem_union, mem_filter]
    rcases lt_or_gt_of_ne hy.2.1 with h | h
    · right; exact ⟨hy.1, hy.2.1, hy.2.2, h⟩
    · left; exact ⟨hy.1, hy.2.1, hy.2.2, h⟩
  have hmap : ∀ T : Finset ℤ, (∀ y ∈ T, y ∈ yWin X' ∧ y ≠ 0 ∧ m ∣ y.natAbs) →
      Set.InjOn Int.natAbs (T : Set ℤ) → #T ≤ #S := by
    intro T hT hinj
    refine card_le_card_of_injOn Int.natAbs (fun y hy => ?_) hinj
    obtain ⟨h1, h2, h3⟩ := hT y (mem_coe.mp hy)
    have hlt : |(y : ℝ)| < X' := (mem_yWin X' y).mp h1
    simp only [S, mem_coe, mem_filter, mem_Ioc]
    refine ⟨⟨Int.natAbs_pos.mpr h2, Nat.le_floor ?_⟩, h3⟩
    rw [Nat.cast_natAbs, Int.cast_abs]
    exact hlt.le
  have hYp : #Yp ≤ #S := hmap Yp
    (fun y hy => ⟨(mem_filter.mp hy).1, (mem_filter.mp hy).2.1, (mem_filter.mp hy).2.2.1⟩)
    (fun y hy y' hy' h => by
      rcases Int.natAbs_eq_natAbs_iff.mp h with h' | h'
      · exact h'
      · have a1 := (mem_filter.mp (mem_coe.mp hy)).2.2.2
        have a2 := (mem_filter.mp (mem_coe.mp hy')).2.2.2
        omega)
  have hYn : #Yn ≤ #S := hmap Yn
    (fun y hy => ⟨(mem_filter.mp hy).1, (mem_filter.mp hy).2.1, (mem_filter.mp hy).2.2.1⟩)
    (fun y hy y' hy' h => by
      rcases Int.natAbs_eq_natAbs_iff.mp h with h' | h'
      · exact h'
      · have a1 := (mem_filter.mp (mem_coe.mp hy)).2.2.2
        have a2 := (mem_filter.mp (mem_coe.mp hy')).2.2.2
        omega)
  have hcard : #((yWin X').filter (fun y : ℤ => y ≠ 0 ∧ m ∣ y.natAbs)) ≤ 2 * (⌊X'⌋₊ / m) := by
    calc #((yWin X').filter (fun y : ℤ => y ≠ 0 ∧ m ∣ y.natAbs)) ≤ #(Yp ∪ Yn) :=
          card_le_card hsplit
      _ ≤ #Yp + #Yn := card_union_le _ _
      _ ≤ #S + #S := add_le_add hYp hYn
      _ = 2 * (⌊X'⌋₊ / m) := by rw [hS, two_mul]
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  calc (#((yWin X').filter (fun y : ℤ => y ≠ 0 ∧ m ∣ y.natAbs)) : ℝ)
      ≤ 2 * ((⌊X'⌋₊ / m : ℕ) : ℝ) := by exact_mod_cast hcard
    _ ≤ 2 * ((⌊X'⌋₊ : ℝ) / m) := by
        have := (Nat.cast_div_le (α := ℝ) (m := ⌊X'⌋₊) (n := m))
        linarith
    _ ≤ 2 * (X' / m) := by
        have := div_le_div_of_nonneg_right (Nat.floor_le hX) hm0.le
        linarith
    _ = 2 * X' / m := by ring

/-- **R8.9-mean (`MeanSqExp`)** from `W ≤ log X` (used only for `X' ≥ 1`). PROVED (compiled). -/
theorem meanSqExp_of {w : ℝ → ℕ}
    (hWlog : ∀ᶠ X : ℝ in atTop, (primorial (w X) : ℝ) ≤ Real.log X) : MeanSqExp w := by
  intro c
  set c' : ℝ := max c 0 with hc'
  set a : ℝ := Real.exp c' - 1 with ha
  have ha0 : 0 ≤ a := by
    have h1 := Real.add_one_le_exp c'
    have h2 : 0 ≤ c' := le_max_right _ _
    rw [ha]; linarith
  refine ⟨1 + 2 * Real.exp (3 * a), ?_⟩
  filter_upwards [hWlog, ev_logs 1 one_pos 0] with X hWX hl
  obtain ⟨hlog, h2, -⟩ := hl
  have hW0 : (0 : ℝ) < primorial (w X) := by exact_mod_cast HL2a.primorial_pos (w X)
  have hlX : Real.log X ≤ X := by nlinarith
  have hXp1 : 1 ≤ Xp (w X) X := by
    unfold Xp; rw [le_div_iff₀ hW0]; linarith
  set X' := Xp (w X) X with hX'
  set Y := yWin X' with hY
  set Q : Finset ℕ := (range ⌈X'⌉₊).filter Nat.Prime with hQ
  set F : Finset ℕ → ℝ := fun t => ∏ p ∈ t, a * (1 / (p : ℝ)) with hF
  have hF0 : ∀ t, 0 ≤ F t := fun t => prod_nonneg fun p _ => mul_nonneg ha0 (by positivity)
  -- pointwise: `e^{c S(y)} ≤ ∑_{t ⊆ Q} 1_{∏t | y} F(t)`
  have hpt : ∀ y ∈ Y, y ≠ 0 → Real.exp (c * SwR ((w X : ℕ) : ℝ) y.natAbs) ≤
      ∑ t ∈ Q.powerset, (if (∏ p ∈ t, p) ∣ y.natAbs then F t else 0) := by
    intro y hy hy0
    have hn0 : 0 < y.natAbs := Int.natAbs_pos.mpr hy0
    have hnX : ((y.natAbs : ℕ) : ℝ) < X' := by
      rw [Nat.cast_natAbs, Int.cast_abs]; exact (mem_yWin X' y).mp hy
    have hnQ : y.natAbs < ⌈X'⌉₊ := by
      have h := hnX.trans_le (Nat.le_ceil X')
      exact_mod_cast h
    have hPQ : y.natAbs.primeFactors.filter (fun p : ℕ => ((w X : ℕ) : ℝ) < (p : ℝ)) ⊆ Q := by
      intro p hp
      have hp1 := (mem_filter.mp hp).1
      have hpr := Nat.prime_of_mem_primeFactors hp1
      have hpd := Nat.dvd_of_mem_primeFactors hp1
      exact mem_filter.mpr ⟨mem_range.mpr ((Nat.le_of_dvd hn0 hpd).trans_lt hnQ), hpr⟩
    calc Real.exp (c * SwR ((w X : ℕ) : ℝ) y.natAbs)
        ≤ Real.exp (c' * SwR ((w X : ℕ) : ℝ) y.natAbs) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left c 0) (SwR_nonneg _ _))
      _ ≤ ∏ p ∈ y.natAbs.primeFactors.filter (fun p : ℕ => ((w X : ℕ) : ℝ) < (p : ℝ)),
            (1 + a * (1 / (p : ℝ))) := exp_SwR_le _ _
      _ = ∑ t ∈ (y.natAbs.primeFactors.filter
            (fun p : ℕ => ((w X : ℕ) : ℝ) < (p : ℝ))).powerset, F t := prod_one_add _
      _ = ∑ t ∈ (y.natAbs.primeFactors.filter
            (fun p : ℕ => ((w X : ℕ) : ℝ) < (p : ℝ))).powerset,
            (if (∏ p ∈ t, p) ∣ y.natAbs then F t else 0) := by
          refine sum_congr rfl fun t ht => ?_
          rw [if_pos]
          have hsub : t ⊆ y.natAbs.primeFactors := (mem_powerset.mp ht).trans (filter_subset _ _)
          exact (Finset.prod_dvd_prod_of_subset t y.natAbs.primeFactors (fun p => p) hsub).trans
            (Nat.prod_primeFactors_dvd y.natAbs)
      _ ≤ ∑ t ∈ Q.powerset, (if (∏ p ∈ t, p) ∣ y.natAbs then F t else 0) := by
          refine sum_le_sum_of_subset_of_nonneg (powerset_mono.mpr hPQ) fun t _ _ => ?_
          split_ifs
          · exact hF0 t
          · exact le_rfl
  -- `F(t) · 2X'/∏t = 2X' ∏_{p∈t} a/p²`
  have hG : ∀ t : Finset ℕ, 2 * X' / ((∏ p ∈ t, p : ℕ) : ℝ) * F t =
      2 * X' * ∏ p ∈ t, (a * (1 / (p : ℝ) ^ 2)) := by
    intro t
    rw [Nat.cast_prod]
    have h : ∏ p ∈ t, (a * (1 / (p : ℝ) ^ 2)) =
        (∏ p ∈ t, (a * (1 / (p : ℝ)))) / ∏ p ∈ t, (p : ℝ) := by
      rw [← prod_div_distrib]; refine prod_congr rfl fun p _ => ?_; ring
    rw [h]
    simp only [hF]
    ring
  have h0Y : (0 : ℤ) ∈ Y := (mem_yWin X' 0).mpr (by rw [Int.cast_zero, abs_zero]; linarith)
  have hS0 : SwR ((w X : ℕ) : ℝ) (0 : ℤ).natAbs = 0 := by simp [SwR]
  have hsplit := add_sum_erase Y (fun y : ℤ => Real.exp (c * SwR ((w X : ℕ) : ℝ) y.natAbs)) h0Y
  simp only [hS0, mul_zero, Real.exp_zero] at hsplit
  have hE : ∑ y ∈ Y.erase 0, Real.exp (c * SwR ((w X : ℕ) : ℝ) y.natAbs) ≤
      2 * X' * Real.exp (3 * a) := by
    calc ∑ y ∈ Y.erase 0, Real.exp (c * SwR ((w X : ℕ) : ℝ) y.natAbs)
        ≤ ∑ y ∈ Y.erase 0, ∑ t ∈ Q.powerset,
            (if (∏ p ∈ t, p) ∣ y.natAbs then F t else 0) :=
          sum_le_sum fun y hy => hpt y (mem_of_mem_erase hy) (ne_of_mem_erase hy)
      _ = ∑ t ∈ Q.powerset, ∑ y ∈ Y.erase 0,
            (if (∏ p ∈ t, p) ∣ y.natAbs then F t else 0) := sum_comm
      _ = ∑ t ∈ Q.powerset,
            (#((Y.erase 0).filter (fun y : ℤ => (∏ p ∈ t, p) ∣ y.natAbs)) : ℝ) * F t := by
          refine sum_congr rfl fun t _ => ?_
          rw [← sum_filter, sum_const, nsmul_eq_mul]
      _ ≤ ∑ t ∈ Q.powerset, 2 * X' / ((∏ p ∈ t, p : ℕ) : ℝ) * F t := by
          refine sum_le_sum fun t ht => mul_le_mul_of_nonneg_right ?_ (hF0 t)
          have hm : 1 ≤ ∏ p ∈ t, p :=
            Finset.prod_pos fun p hp => (mem_filter.mp (mem_powerset.mp ht hp)).2.pos
          have hsub : (Y.erase 0).filter (fun y : ℤ => (∏ p ∈ t, p) ∣ y.natAbs) ⊆
              (yWin X').filter (fun y : ℤ => y ≠ 0 ∧ (∏ p ∈ t, p) ∣ y.natAbs) := by
            intro y hy
            obtain ⟨hy1, hy2⟩ := mem_filter.mp hy
            exact mem_filter.mpr ⟨mem_of_mem_erase hy1, ne_of_mem_erase hy1, hy2⟩
          have hc : ((#((Y.erase 0).filter (fun y : ℤ => (∏ p ∈ t, p) ∣ y.natAbs)) : ℕ) : ℝ) ≤
              #((yWin X').filter (fun y : ℤ => y ≠ 0 ∧ (∏ p ∈ t, p) ∣ y.natAbs)) := by
            exact_mod_cast card_le_card hsub
          exact hc.trans (card_multiples_yWin (by linarith) hm)
      _ = ∑ t ∈ Q.powerset, 2 * X' * ∏ p ∈ t, (a * (1 / (p : ℝ) ^ 2)) :=
          sum_congr rfl fun t _ => hG t
      _ = 2 * X' * ∏ p ∈ Q, (1 + a * (1 / (p : ℝ) ^ 2)) := by
          rw [← mul_sum, prod_one_add]
      _ ≤ 2 * X' * Real.exp (∑ p ∈ Q, a * (1 / (p : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left
            (Real.prod_one_add_le_exp_sum Q fun p => mul_nonneg ha0 (by positivity))
            (by linarith)
      _ ≤ 2 * X' * Real.exp (3 * a) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by linarith)
          rw [← mul_sum]
          have hz := sum_le_hasSum Q (fun i _ => by positivity) hasSum_zeta_two
          have hpi : Real.pi ^ 2 / 6 ≤ 3 := by nlinarith [Real.pi_pos, Real.pi_le_four]
          have := mul_le_mul_of_nonneg_left (hz.trans hpi) ha0
          linarith
  rw [← hsplit]
  have he0 : 0 ≤ Real.exp (3 * a) := (Real.exp_pos _).le
  nlinarith

end H4P.HL.E.R8b
