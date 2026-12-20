import Mathlib
import DigitSums.H1.P1B1.TermFullTypeICylLog

/-!
# prop:term-full Step 2, Type I: the dyadic windows chosen (Duet E, thread b1cyl, 20 Dec 2026)

Paper: "Lemma base-digits (ii) on dyadic `U ∈ (U0, 4QA]` (window `m' = ⌈log_b(4U²)⌉`) bounds the inner
sum by `exp(O(k'(log n)²))`". Here the windows of `typeI_step2_log` are fixed:
`J_k = 1`, all windows start at one position `a0`, and the `k`-th has length
`m_k = winLen = 2 + 2⌈η s + k log_b 2⌉ = 2 + 2⌈log_b(U0 2^k)⌉` (so `4 (U0 2^k)² ≤ b^{m_k}`,
`U0 = b^{η s}`). The window hypotheses then reduce to

* `startsIn a0 (a0 + M) 0 bs ≤ P0`, `M = winLen K ≈ 2 log_b(AQ)`: at most `P0` block starts (prescribed
  digits and segment ends) in one interior window of length `M` below the cut `j0`;
* `64 C_T (b (3 + M log b))^{1 + P0} ≤ exp(η s log b / 4)`: the window factor; with
  `P0 ≪ k' log n`, `M ≪ n` this is the paper's `exp(O(k'(log n)²)) ≤ exp(c √n)`.

`typeI_step2_window` is `typeI_step2_log` under these two hypotheses.

No `sorry`, no `axiom`, no `native_decide`.
-/

namespace DigitSums.H1.P1B1.TermFullTypeICyl

open Finset
open scoped BigOperators
open DigitSums.H1.EndBlock DigitSums.H1.P1B1.DivisorMoments DigitSums.H1.P1B1.SegBlocks
open DigitSums.H1.P1B1.WindowClip DigitSums.H1.P1B1.TermFullTypeINum

lemma startsIn_mono_right (a : ℕ) {c c' : ℕ} (hcc : c ≤ c') :
    ∀ (bs : List Blk) (i : ℕ), startsIn a c i bs ≤ startsIn a c' i bs
  | [], _ => le_refl _
  | B :: bs, i => by
      have ih := startsIn_mono_right a hcc bs (i + B.len)
      simp only [startsIn]
      have : (if a < i ∧ i < c then 1 else 0) ≤ (if a < i ∧ i < c' then 1 else 0) := by
        split_ifs <;> omega
      omega

/-- The window length for the `k`-th dyadic range: `2 + 2⌈η s + k log_b 2⌉`. -/
noncomputable def winLen (b : ℕ) (s η : ℝ) (k : ℕ) : ℕ := 2 + 2 * ⌈η * s + k * Real.logb b 2⌉₊

lemma winLen_mono (b : ℕ) (hb : 2 ≤ b) (s η : ℝ) {k k' : ℕ} (hk : k ≤ k') :
    winLen b s η k ≤ winLen b s η k' := by
  unfold winLen
  have : 0 ≤ Real.logb b 2 := Real.logb_nonneg (by exact_mod_cast (show 1 < b by omega)) (by norm_num)
  have : (k : ℝ) * Real.logb b 2 ≤ k' * Real.logb b 2 :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hk) this
  have := Nat.ceil_mono (show η * s + k * Real.logb b 2 ≤ η * s + k' * Real.logb b 2 by linarith)
  omega

/-- `winLen ≤ 4 + 2 (η s + k log_b 2) = 4 + 2 log_b(U0 2^k)`: with `U0 2^K ≍ AQ` the windows have
length `2 log_b(AQ) + O(1)`, below `(1 - 1.6 ε) n` in the paper's range `AQ ≤ N^{1/2-0.8ε}`. -/
lemma winLen_le (b : ℕ) (s η : ℝ) (k : ℕ) (h0 : 0 ≤ η * s + k * Real.logb b 2) :
    (winLen b s η k : ℝ) ≤ 4 + 2 * (η * s + k * Real.logb b 2) := by
  unfold winLen
  have := Nat.ceil_lt_add_one h0
  push_cast
  linarith

/-- `4 (b^{η s} 2^k)² ≤ b^{winLen}`. -/
lemma dyU_window {b : ℕ} (hb : 2 ≤ b) (s η : ℝ) (k : ℕ) :
    4 * TermFullDigital.dyU (Real.exp (η * s * Real.log b)) k ^ 2 ≤ (b : ℝ) ^ winLen b s η k := by
  unfold TermFullDigital.dyU winLen
  have hb2 : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hb0 : (0 : ℝ) < b := by linarith
  have hlogb : 0 < Real.log b := Real.log_pos (by linarith)
  set y := η * s + k * Real.logb b 2
  have hU : Real.exp (η * s * Real.log b) * 2 ^ k = Real.exp (y * Real.log b) := by
    have h2 : (2 : ℝ) ^ k = Real.exp (k * Real.log 2) := by
      rw [← Real.log_pow, Real.exp_log (by positivity)]
    rw [h2, ← Real.exp_add]
    congr 1
    simp only [y, Real.logb]
    field_simp
  have hle : Real.exp (y * Real.log b) ≤ (b : ℝ) ^ ⌈y⌉₊ := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hb0, mul_comm (Real.log b)]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (Nat.le_ceil _) hlogb.le)
  have h4 : (4 : ℝ) ≤ (b : ℝ) ^ 2 := by nlinarith
  rw [hU]
  calc 4 * Real.exp (y * Real.log b) ^ 2 ≤ (b : ℝ) ^ 2 * ((b : ℝ) ^ ⌈y⌉₊) ^ 2 := by
        gcongr
    _ = (b : ℝ) ^ (2 + 2 * ⌈y⌉₊) := by ring

/-- **Type I Step 2 with the windows fixed.** -/
theorem typeI_step2_window (C : TwCyl) {b m : ℕ} (hb : 2 ≤ b) (hZ : C.Z ⊆ range m)
    (hd : C.Disj) {l : ℕ} (hl : 1 ≤ l) (bs : List Blk) (hbs : C.TCompat b 0 bs)
    (hlen : totLen bs = m) {j0 : ℕ} (hj : j0 ≤ m)
    (A Q C0 B : ℕ) (α : ℕ → ℂ) (hα : ∀ u, ‖α u‖ ≤ (T C0 u : ℝ)) (a_q : ℕ → ℕ)
    (hBb : b ∣ B) (hBr : C.r0 ∣ B)
    (Lf Rf : ℕ → ℕ) (hLu : ∀ u, 1 ≤ u → u ≤ Lf u) (hRm : ∀ u, Rf u ≤ b ^ m)
    {s η : ℝ} (hs : 0 < s) (hη : 0 < η) (K : ℕ)
    (hlow : ∀ u : ℕ, 2 ≤ u → (u : ℝ) < Real.exp (η * s * Real.log b) →
      Real.logb b ((u : ℝ) * (C.r0 : ℝ)) + 2 ≤ (l : ℝ))
    (htop : ((A * Q : ℕ) : ℝ) < Real.exp (η * s * Real.log b) * 2 ^ K)
    {CT : ℝ} (hCT : ∀ n : ℕ, 1 ≤ n → (T (C0 + 4) n : ℝ) ≤ CT * Real.sqrt n)
    (a0 P0 : ℕ)
    (hwin : startsIn a0 (a0 + winLen b s η K) 0 bs ≤ P0)
    (hfitM : a0 + winLen b s η K ≤ j0)
    (hl2 : (l : ℝ) ≤ 2 * η * s)
    (hfree : s ^ 2 / 2 ≤ (j0 : ℝ) - npres bs - l * nsegs bs)
    (hη2 : η ^ 2 ≤ cb b / (16 * Real.log b))
    (hlarge : ((C0 + 4 : ℕ) : ℝ) * Real.log (1 + η * s * Real.log b) ≤ cb b * s / (10 * η))
    (hbig : 64 * CT * ((b : ℝ) * (3 + (winLen b s η K : ℝ) * Real.log b)) ^ (1 + P0)
      ≤ Real.exp (η * s * Real.log b / 4)) :
    ∑ q ∈ (Icc 1 Q).filter (fun q => Nat.Coprime q B),
      ∑ u ∈ (Icc 1 A).filter (fun u => Nat.Coprime u q ∧ Nat.Coprime u B),
        ‖α u‖ * ‖∑ x ∈ (range (b ^ m)).filter (fun x => x % u = 0 % u ∧ x % q = a_q q % q),
            (if x ∈ Ico (Lf u) (Rf u) then ((Real.log ((x : ℝ) / u) : ℝ) : ℂ) else 0) * C.g b x -
            ((q.totient : ℂ))⁻¹ *
            ∑ x ∈ (range (b ^ m)).filter (fun x => x % u = 0 % u ∧ Nat.Coprime x q),
              (if x ∈ Ico (Lf u) (Rf u) then ((Real.log ((x : ℝ) / u) : ℝ) : ℂ) else 0) * C.g b x‖ ≤
      2 * (m * Real.log b) * (3 * (cardZ b m C.Z C.dv : ℝ) * (1 + Real.log (A * Q : ℕ)) ^ (C0 + 4) *
          Real.exp (-(η * Real.log b / 4 * s)) +
        4 * (1 + Real.log A) ^ C0 * ((1 + Real.log Q) ^ 2 * ((b ^ j0 : ℕ) + A) + A * Q)) := by
  set M := winLen b s η K with hM
  have hb2 : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hlogb : 0 ≤ Real.log b := Real.log_nonneg (by linarith)
  set mk : ℕ → ℕ := fun k => winLen b s η k with hmk
  have hmkM : ∀ k < K, mk k ≤ M := fun k hk => winLen_mono b hb s η hk.le
  set X := (b : ℝ) * (3 + (M : ℝ) * Real.log b) with hX
  have hX1 : 1 ≤ X := by
    have : 0 ≤ (M : ℝ) * Real.log b := mul_nonneg (Nat.cast_nonneg _) hlogb
    rw [hX]; nlinarith
  have hWin : ∀ k < K, 8 * ((b : ℝ) * (3 + (mk k : ℝ) * Real.log b)) ^
      (1 + startsIn (a0) (a0 + 1 * mk k) 0 bs / 1) ≤ 8 * X ^ (1 + P0) := by
    intro k hk
    have hs1 : startsIn a0 (a0 + 1 * mk k) 0 bs ≤ P0 :=
      (startsIn_mono_right a0 (by have := hmkM k hk; omega) bs 0).trans hwin
    have hbase1 : 1 ≤ (b : ℝ) * (3 + (mk k : ℝ) * Real.log b) := by
      have : 0 ≤ (mk k : ℝ) * Real.log b := mul_nonneg (Nat.cast_nonneg _) hlogb
      nlinarith
    have hbaseX : (b : ℝ) * (3 + (mk k : ℝ) * Real.log b) ≤ X := by
      rw [hX]
      have : (mk k : ℝ) ≤ M := by exact_mod_cast hmkM k hk
      have : (mk k : ℝ) * Real.log b ≤ M * Real.log b := mul_le_mul_of_nonneg_right this hlogb
      nlinarith
    rw [Nat.div_one]
    have e1 := pow_le_pow_right₀ hbase1 (show 1 + startsIn a0 (a0 + 1 * mk k) 0 bs ≤ 1 + P0 by omega)
    have e2 := pow_le_pow_left₀ (by linarith) hbaseX (1 + P0)
    linarith
  have h := typeI_step2_log C hb hZ hd hl bs hbs hlen hj A Q C0 B α hα a_q hBb hBr Lf Rf hLu hRm
    hs hη K hlow htop (fun _ => a0) mk (fun _ => 1) (fun _ _ => le_refl _)
    (fun k hk => by simp only [one_mul]; have := hmkM k hk; omega)
    (fun k _ => dyU_window hb s η k) hCT (Wmax := 8 * X ^ (1 + P0)) (by positivity)
    hWin hl2 hfree hη2 hlarge (by rw [hX]; nlinarith [hbig])
  exact h

end DigitSums.H1.P1B1.TermFullTypeICyl

#print axioms DigitSums.H1.P1B1.TermFullTypeICyl.dyU_window
#print axioms DigitSums.H1.P1B1.TermFullTypeICyl.winLen_mono
#print axioms DigitSums.H1.P1B1.TermFullTypeICyl.winLen_le
#print axioms DigitSums.H1.P1B1.TermFullTypeICyl.typeI_step2_window
