import Mathlib
import DigitSums.H1.P1B1.TermFullTypeICylSplit

/-!
# prop:term-full Step 2, Type I, for the actual pieces `w_u(x) f(x) 1_{[L_u, R_u)}(x)`
(Duet E, thread b1cyl, 20 Dec 2026)

Paper 1 v4.2, prop:term-full, Step 2: for `u ∼ A`, `(u, b) = 1`, the Type I part of `Λ_I f` is
`∑_u μ(u) ∑_v log v f(uv) 1[uv ∈ I_u]`, i.e. (with `x = uv`) the cylinder `f` weighted by
`log(x/u) 1_{I_u}(x)`. This file proves the Type I bound for every such weight:

* `pair_bound`: one pair `(u, q)`: partial summation (`abel_bound`) removes a nondecreasing weight
  `0 ≤ w ≤ W_t` at cost `2 W_t`; the radix split (`interval_kap_bound`) of every partial interval
  `[L, y)` into the sub-cylinders `g_c` (top `m - j0` digits fixed) plus endpoint intervals.
* `typeI_step2_cyl`: the whole Type I sum over `q ≤ Q`, `u ≤ A` is at most
  `2 W_t (3 #Z (1 + log AQ)^{C₀+4} exp(-(η log b/4) √n) + ∑_q ∑_u τ_{C₀}(u) rem(u,q))`,
  `rem(u,q) = 2 (b^{j0}/(uq) + 2 + φ(q)⁻¹ (b^{j0}/u + 2))`, by `TermFullTypeINum.typeI_step2_sqrt`
  applied to each `g_c` with the block list `bsTop` (`bsTop_facts`) and `∑_c #Z_c ≤ #Z`
  (`sum_cardZ_top_le`). The geometric hypotheses are on the ORIGINAL block list `bs`, with the
  windows and the free-digit count taken below the cut `j0`.
* `typeI_step2_log`: the case `w_u(x) = log(x/u)`, `u ≤ L_u`, `R_u ≤ b^m`, with `W_t = m log b`.

No `sorry`, no `axiom`, no `native_decide`.
-/

namespace DigitSums.H1.P1B1.TermFullTypeICyl

open Finset
open scoped BigOperators
open DigitSums.H1.EndBlock DigitSums.H1.P1B1.DivisorMoments DigitSums.H1.P1B1.SegBlocks
open DigitSums.H1.P1B1.WindowClip DigitSums.H1.P1B1.TermFullTypeINum

/-- The endpoint remainder for one pair `(u, q)` at cut `b^{j0} = P`. -/
noncomputable def remUQ (P u q : ℕ) : ℝ :=
  2 * ((P : ℝ) / ((u : ℝ) * q) + 2 + ((q.totient : ℝ))⁻¹ * ((P : ℝ) / u + 2))

lemma remUQ_nonneg (P u q : ℕ) : 0 ≤ remUQ P u q := by unfold remUQ; positivity

lemma kap_weight_eq (N u q aq : ℕ) (G : ℕ → ℂ) (L R : ℕ) (w : ℕ → ℝ) :
    ∑ x ∈ range N, kap u q aq x * ((if x ∈ Ico L R then (w x : ℂ) else 0) * G x) =
      ∑ x ∈ Ico L R, (w x : ℂ) * (if x ∈ range N then kap u q aq x * G x else 0) := by
  have h1 : ∀ x ∈ range N, kap u q aq x * ((if x ∈ Ico L R then (w x : ℂ) else 0) * G x) =
      if x ∈ Ico L R then (w x : ℂ) * (kap u q aq x * G x) else 0 := by
    intro x _; split_ifs <;> ring
  have h2 : ∀ x ∈ Ico L R, (w x : ℂ) * (if x ∈ range N then kap u q aq x * G x else 0) =
      if x ∈ range N then (w x : ℂ) * (kap u q aq x * G x) else 0 := by
    intro x _; split_ifs <;> ring
  rw [sum_congr rfl h1, sum_congr rfl h2, sum_ite_mem, sum_ite_mem, inter_comm]

lemma kap_interval_eq (N u q aq : ℕ) (G : ℕ → ℂ) (L y : ℕ) :
    ∑ x ∈ Ico L y, (if x ∈ range N then kap u q aq x * G x else 0) =
      ∑ x ∈ range N, (if x ∈ Ico L y then kap u q aq x * G x else 0) := by
  rw [sum_ite_mem, sum_ite_mem, inter_comm]

/-- **One pair `(u, q)`.** -/
theorem pair_bound (C : TwCyl) {b m j0 : ℕ} (hb : 1 ≤ b) (hj : j0 ≤ m) {u q aq : ℕ}
    (hu : 1 ≤ u) (hq : 1 ≤ q) (huq : Nat.Coprime u q) (L R : ℕ) (w : ℕ → ℝ) {Wt : ℝ}
    (hWt : 0 ≤ Wt) (hmono : ∀ x y, L ≤ x → x ≤ y → y < R → w x ≤ w y)
    (hw0 : L < R → 0 ≤ w L) (hwW : ∀ x, L ≤ x → x < R → w x ≤ Wt) :
    ‖∑ x ∈ range (b ^ m), kap u q aq x * ((if x ∈ Ico L R then (w x : ℂ) else 0) * C.g b x)‖ ≤
      2 * Wt * (∑ c ∈ (range (b ^ (m - j0))).filter (Cons C b j0),
          ‖∑ x ∈ range (b ^ m), kap u q aq x * (topCyl C b m j0 c).g b x‖ + remUQ (b ^ j0) u q) := by
  rw [kap_weight_eq]
  have hM0 : 0 ≤ ∑ c ∈ (range (b ^ (m - j0))).filter (Cons C b j0),
      ‖∑ x ∈ range (b ^ m), kap u q aq x * (topCyl C b m j0 c).g b x‖ + remUQ (b ^ j0) u q :=
    add_nonneg (sum_nonneg fun _ _ => norm_nonneg _) (remUQ_nonneg _ _ _)
  refine abel_bound L R w _ hM0 hWt (fun y _ _ => ?_) hmono hw0 hwW
  rw [kap_interval_eq]
  have := interval_kap_bound C (aq := aq) hb hj hu hq huq L y
  unfold remUQ
  exact this

/-- **Type I of prop:term-full Step 2 on the actual weighted pieces.** -/
theorem typeI_step2_cyl (C : TwCyl) {b m : ℕ} (hb : 2 ≤ b) (hZ : C.Z ⊆ range m)
    (hd : C.Disj) {l : ℕ} (hl : 1 ≤ l) (bs : List Blk) (hbs : C.TCompat b 0 bs)
    (hlen : totLen bs = m) {j0 : ℕ} (hj : j0 ≤ m)
    (A Q C0 B : ℕ) (α : ℕ → ℂ) (hα : ∀ u, ‖α u‖ ≤ (T C0 u : ℝ)) (a_q : ℕ → ℕ)
    (hBb : b ∣ B) (hBr : C.r0 ∣ B)
    (Lf Rf : ℕ → ℕ) (w : ℕ → ℕ → ℝ) {Wt : ℝ} (hWt : 0 ≤ Wt)
    (hmono : ∀ u, 1 ≤ u → ∀ x y, Lf u ≤ x → x ≤ y → y < Rf u → w u x ≤ w u y)
    (hw0 : ∀ u, 1 ≤ u → Lf u < Rf u → 0 ≤ w u (Lf u))
    (hwW : ∀ u, 1 ≤ u → ∀ x, Lf u ≤ x → x < Rf u → w u x ≤ Wt)
    {s η : ℝ} (hs : 0 < s) (hη : 0 < η) (K : ℕ)
    (hlow : ∀ u : ℕ, 2 ≤ u → (u : ℝ) < Real.exp (η * s * Real.log b) →
      Real.logb b ((u : ℝ) * (C.r0 : ℝ)) + 2 ≤ (l : ℝ))
    (htop : ((A * Q : ℕ) : ℝ) < Real.exp (η * s * Real.log b) * 2 ^ K)
    (sk mk Jk : ℕ → ℕ) (hJ : ∀ k < K, 1 ≤ Jk k) (hfit : ∀ k < K, sk k + Jk k * mk k ≤ j0)
    (hUm : ∀ k < K, 4 * TermFullDigital.dyU (Real.exp (η * s * Real.log b)) k ^ 2 ≤ (b : ℝ) ^ mk k)
    {CT : ℝ} (hCT : ∀ n : ℕ, 1 ≤ n → (T (C0 + 4) n : ℝ) ≤ CT * Real.sqrt n)
    {Wmax : ℝ} (hW0 : 0 ≤ Wmax)
    (hWin : ∀ k < K, 8 * ((b : ℝ) * (3 + (mk k : ℝ) * Real.log b)) ^
        (1 + startsIn (sk k) (sk k + Jk k * mk k) 0 bs / Jk k) ≤ Wmax)
    (hl2 : (l : ℝ) ≤ 2 * η * s)
    (hfree : s ^ 2 / 2 ≤ (j0 : ℝ) - npres bs - l * nsegs bs)
    (hη2 : η ^ 2 ≤ cb b / (16 * Real.log b))
    (hlarge : ((C0 + 4 : ℕ) : ℝ) * Real.log (1 + η * s * Real.log b) ≤ cb b * s / (10 * η))
    (hWbig : 8 * CT * Wmax ≤ Real.exp (η * s * Real.log b / 4)) :
    ∑ q ∈ (Icc 1 Q).filter (fun q => Nat.Coprime q B),
      ∑ u ∈ (Icc 1 A).filter (fun u => Nat.Coprime u q ∧ Nat.Coprime u B),
        ‖α u‖ * ‖∑ x ∈ (range (b ^ m)).filter (fun x => x % u = 0 % u ∧ x % q = a_q q % q),
            (if x ∈ Ico (Lf u) (Rf u) then (w u x : ℂ) else 0) * C.g b x - ((q.totient : ℂ))⁻¹ *
            ∑ x ∈ (range (b ^ m)).filter (fun x => x % u = 0 % u ∧ Nat.Coprime x q),
              (if x ∈ Ico (Lf u) (Rf u) then (w u x : ℂ) else 0) * C.g b x‖ ≤
      2 * Wt * (3 * (cardZ b m C.Z C.dv : ℝ) * (1 + Real.log (A * Q : ℕ)) ^ (C0 + 4) *
          Real.exp (-(η * Real.log b / 4 * s)) +
        ∑ q ∈ (Icc 1 Q).filter (fun q => Nat.Coprime q B),
          ∑ u ∈ (Icc 1 A).filter (fun u => Nat.Coprime u q ∧ Nat.Coprime u B),
            (T C0 u : ℝ) * remUQ (b ^ j0) u q) := by
  have hb1 : 1 ≤ b := by omega
  set Cs := (range (b ^ (m - j0))).filter (Cons C b j0) with hCs
  set E := (1 + Real.log (A * Q : ℕ)) ^ (C0 + 4) * Real.exp (-(η * Real.log b / 4 * s)) with hE
  have hE0 : 0 ≤ E := by
    rw [hE]; exact mul_nonneg (pow_nonneg (one_add_log_nonneg _) _) (Real.exp_pos _).le
  set Phi : ℕ → ℕ → ℕ → ℝ := fun c u q =>
    ‖∑ x ∈ range (b ^ m), kap u q (a_q q) x * (topCyl C b m j0 c).g b x‖ with hPhi
  -- Step 1: each pair
  have hpair : ∀ q ∈ (Icc 1 Q).filter (fun q => Nat.Coprime q B),
      ∀ u ∈ (Icc 1 A).filter (fun u => Nat.Coprime u q ∧ Nat.Coprime u B),
      ‖α u‖ * ‖∑ x ∈ (range (b ^ m)).filter (fun x => x % u = 0 % u ∧ x % q = a_q q % q),
            (if x ∈ Ico (Lf u) (Rf u) then (w u x : ℂ) else 0) * C.g b x - ((q.totient : ℂ))⁻¹ *
            ∑ x ∈ (range (b ^ m)).filter (fun x => x % u = 0 % u ∧ Nat.Coprime x q),
              (if x ∈ Ico (Lf u) (Rf u) then (w u x : ℂ) else 0) * C.g b x‖ ≤
        2 * Wt * (∑ c ∈ Cs, ‖α u‖ * Phi c u q) + 2 * Wt * ((T C0 u : ℝ) * remUQ (b ^ j0) u q) := by
    intro q hq u hu
    have hq1 : 1 ≤ q := (mem_Icc.1 (mem_filter.1 hq).1).1
    have hu1 : 1 ≤ u := (mem_Icc.1 (mem_filter.1 hu).1).1
    have huq : Nat.Coprime u q := (mem_filter.1 hu).2.1
    rw [typeI_eq_kap]
    have h := pair_bound C (aq := a_q q) hb1 hj hu1 hq1 huq (Lf u) (Rf u) (w u) hWt
      (hmono u hu1) (hw0 u hu1) (hwW u hu1)
    have hαn := norm_nonneg (α u)
    calc ‖α u‖ * ‖∑ x ∈ range (b ^ m), kap u q (a_q q) x *
            ((if x ∈ Ico (Lf u) (Rf u) then (w u x : ℂ) else 0) * C.g b x)‖
        ≤ ‖α u‖ * (2 * Wt * (∑ c ∈ Cs, Phi c u q + remUQ (b ^ j0) u q)) :=
          mul_le_mul_of_nonneg_left h hαn
      _ = 2 * Wt * (∑ c ∈ Cs, ‖α u‖ * Phi c u q) + 2 * Wt * (‖α u‖ * remUQ (b ^ j0) u q) := by
          rw [← mul_sum]; ring
      _ ≤ _ := by
          have h1 : ‖α u‖ * remUQ (b ^ j0) u q ≤ (T C0 u : ℝ) * remUQ (b ^ j0) u q :=
            mul_le_mul_of_nonneg_right (hα u) (remUQ_nonneg _ _ _)
          have h3 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 2 * Wt by linarith)
          linarith
  -- Step 3: each sub-cylinder
  have hcyl : ∀ c ∈ Cs, ∑ q ∈ (Icc 1 Q).filter (fun q => Nat.Coprime q B),
      ∑ u ∈ (Icc 1 A).filter (fun u => Nat.Coprime u q ∧ Nat.Coprime u B), ‖α u‖ * Phi c u q ≤
        3 * (cardZ b m (topCyl C b m j0 c).Z (topCyl C b m j0 c).dv : ℝ) * E := by
    intro c hc
    by_cases hcard : (cardZ b m (topCyl C b m j0 c).Z (topCyl C b m j0 c).dv : ℝ) = 0
    · have hz : ∀ x ∈ range (b ^ m), (topCyl C b m j0 c).g b x = 0 := fun x hx =>
        g_eq_zero_of_cardZ _ (by exact_mod_cast hcard) (mem_range.1 hx)
      have h0 : ∀ q u, Phi c u q = 0 := by
        intro q u
        simp only [hPhi]
        rw [sum_eq_zero fun x hx => by rw [hz x hx, mul_zero], norm_zero]
      simp only [h0, mul_zero, sum_const_zero, hcard, zero_mul, le_refl]
    obtain ⟨hT1, hT2, hT3, hT4, hT5⟩ := bsTop_facts C bs hbs hlen hj c
    have hZ' : (topCyl C b m j0 c).Z ⊆ range m := by
      intro s hs
      rcases mem_union.1 hs with h | h
      · exact hZ h
      · exact mem_range.2 (mem_Ico.1 h).2
    have hfit' : ∀ k < K, sk k + Jk k * mk k ≤ m := fun k hk => (hfit k hk).trans hj
    have hWin' : ∀ k < K, 8 * ((b : ℝ) * (3 + (mk k : ℝ) * Real.log b)) ^
        (1 + startsIn (sk k) (sk k + Jk k * mk k) 0 (bsTop b j0 m bs) / Jk k) ≤ Wmax := by
      intro k hk
      refine le_trans ?_ (hWin k hk)
      have hbase : 1 ≤ (b : ℝ) * (3 + (mk k : ℝ) * Real.log b) := by
        have : (2 : ℝ) ≤ b := by exact_mod_cast hb
        have : 0 ≤ (mk k : ℝ) * Real.log b :=
          mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by linarith))
        nlinarith
      gcongr
      exact hT5 _ _ (hfit k hk)
    have hfree' : s ^ 2 / 2 ≤ (m : ℝ) - npres (bsTop b j0 m bs) - l * nsegs (bsTop b j0 m bs) := by
      have h3 : (npres (bsTop b j0 m bs) : ℝ) ≤ npres bs + ((m : ℝ) - j0) := by
        have : ((npres bs + (m - j0) : ℕ) : ℝ) = npres bs + ((m : ℝ) - j0) := by
          push_cast [Nat.cast_sub hj]; ring
        rw [← this]; exact_mod_cast hT3
      have h4 : (nsegs (bsTop b j0 m bs) : ℝ) ≤ nsegs bs := by exact_mod_cast hT4
      have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg _
      nlinarith
    have h := typeI_step2_sqrt (topCyl C b m j0 c) hb hZ' hd hl (bsTop b j0 m bs) hT1 hT2 hcard
      A Q C0 B α hα a_q hBb hBr hs hη K hlow htop sk mk Jk hJ hfit' hUm hCT hW0 hWin' hl2 hfree'
      hη2 hlarge hWbig
    refine le_trans (le_of_eq ?_) (h.trans (le_of_eq (by rw [hE]; ring)))
    refine sum_congr rfl fun q _ => sum_congr rfl fun u _ => ?_
    simp only [hPhi]
    rw [typeI_eq_kap]
  have hswap : (∑ q ∈ (Icc 1 Q).filter (fun q => Nat.Coprime q B),
      ∑ u ∈ (Icc 1 A).filter (fun u => Nat.Coprime u q ∧ Nat.Coprime u B), ∑ c ∈ Cs, ‖α u‖ * Phi c u q)
      = ∑ c ∈ Cs, ∑ q ∈ (Icc 1 Q).filter (fun q => Nat.Coprime q B),
          ∑ u ∈ (Icc 1 A).filter (fun u => Nat.Coprime u q ∧ Nat.Coprime u B), ‖α u‖ * Phi c u q := by
    rw [sum_comm]; exact sum_congr rfl fun q _ => sum_comm
  have hmain : (∑ q ∈ (Icc 1 Q).filter (fun q => Nat.Coprime q B),
      ∑ u ∈ (Icc 1 A).filter (fun u => Nat.Coprime u q ∧ Nat.Coprime u B), ∑ c ∈ Cs, ‖α u‖ * Phi c u q)
      ≤ 3 * (cardZ b m C.Z C.dv : ℝ) * E := by
    rw [hswap]
    refine (sum_le_sum hcyl).trans ?_
    rw [← sum_mul, ← mul_sum]
    have hsum : (∑ c ∈ Cs, (cardZ b m (topCyl C b m j0 c).Z (topCyl C b m j0 c).dv : ℝ)) ≤
      cardZ b m C.Z C.dv := by
      rw [← Nat.cast_sum]; exact_mod_cast sum_cardZ_top_le C hb1 hj
    nlinarith
  calc _ ≤ ∑ q ∈ (Icc 1 Q).filter (fun q => Nat.Coprime q B),
        ∑ u ∈ (Icc 1 A).filter (fun u => Nat.Coprime u q ∧ Nat.Coprime u B),
          (2 * Wt * (∑ c ∈ Cs, ‖α u‖ * Phi c u q) + 2 * Wt * ((T C0 u : ℝ) * remUQ (b ^ j0) u q)) :=
        sum_le_sum fun q hq => sum_le_sum fun u hu => hpair q hq u hu
    _ = 2 * Wt * (∑ q ∈ (Icc 1 Q).filter (fun q => Nat.Coprime q B),
        ∑ u ∈ (Icc 1 A).filter (fun u => Nat.Coprime u q ∧ Nat.Coprime u B), ∑ c ∈ Cs, ‖α u‖ * Phi c u q)
        + 2 * Wt * (∑ q ∈ (Icc 1 Q).filter (fun q => Nat.Coprime q B),
          ∑ u ∈ (Icc 1 A).filter (fun u => Nat.Coprime u q ∧ Nat.Coprime u B),
            (T C0 u : ℝ) * remUQ (b ^ j0) u q) := by
        simp only [mul_sum, sum_add_distrib]
    _ ≤ _ := by
        rw [mul_add]
        rw [hE] at hmain
        have h3 := mul_le_mul_of_nonneg_left hmain (show (0 : ℝ) ≤ 2 * Wt by linarith)
        linarith

end DigitSums.H1.P1B1.TermFullTypeICyl

#print axioms DigitSums.H1.P1B1.TermFullTypeICyl.pair_bound
#print axioms DigitSums.H1.P1B1.TermFullTypeICyl.typeI_step2_cyl
