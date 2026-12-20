import DigitSums.H1.D1220.B2IINodes
import DigitSums.H1.D1220.B2Small
import DigitSums.H1.D1220.B3SamplerAssembly

/-!
# D1220.B2 — the low tail of `ν^♭_II` (`Node_IITailF`), proved from `SignedTypeI`

Paper 1 v4.3, l.1500–1503 and l.2011 ("perform the shell reduction of Section `sec:full-level`,
keeping all `m`"): the shell reduction is done on the whole weight `ν`, before the split
`ν = ν^♯ + ν^♭_I + ν^♭_II + ν^♭_sm` (`SW.decomp_real`).  So, on `m < X = b^{n-⌊εn/4⌋}`,
`ν^♭_II = ν − ν^♯ − ν^♭_I − ν^♭_sm` and
* `ν`: `|ν| ≤ 1`, so `|Δ(q,a)| ≤ X/q + (X+1)/φ(q) + 1` (one class), and the `q`-sums give
  `(2X + 1 + Q) (1 + log Q)^{2C₀} ≪ N n^{2C₀} b^{-εn/4} ≪ N n^{-A}` (`Q ≤ N^{1/2}`);
* `ν^♯`, `ν^♭_sm`: the proved nodes `signedSharpTrivial`, `signedSmallTerms` on `[L, min(R,X))`;
* `ν^♭_I`: the node `SignedTypeI s` (from Theorem 1.1(b3)) on `[L, min(R,X))`.
-/

namespace D1220.B2

open SpecB1B5 Finset
open scoped BigOperators Classical

/-! ## 1. Linear algebra -/

lemma deltaDisc_sub4 (f1 f2 f3 f4 : ℕ → ℝ) (F : ℕ → ℂ) (I : Finset ℕ) (q a : ℕ) :
    deltaDisc (fun m => f1 m - f2 m - f3 m - f4 m) F I q a =
      deltaDisc f1 F I q a - deltaDisc f2 F I q a - deltaDisc f3 F I q a -
        deltaDisc f4 F I q a := by
  simp only [deltaDisc, Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib]
  ring

lemma maxUnitNorm_neg (q : ℕ) (g : ℕ → ℂ) :
    maxUnitNorm q (fun a => -g a) = maxUnitNorm q g := by
  unfold maxUnitNorm
  simp only [nnNorm_neg]

lemma maxUnitNorm_sub4_le (q : ℕ) (g1 g2 g3 g4 : ℕ → ℂ) :
    maxUnitNorm q (fun a => g1 a - g2 a - g3 a - g4 a) ≤
      maxUnitNorm q g1 + maxUnitNorm q g2 + maxUnitNorm q g3 + maxUnitNorm q g4 := by
  have e : ∀ a, g1 a - g2 a - g3 a - g4 a = (fun a => (fun a => g1 a + -g2 a) a + -g3 a) a + -g4 a :=
    fun a => by ring
  rw [D1220.B3.maxUnitNorm_congr e]
  refine (D1220.B3.maxUnitNorm_add_le _ _ _).trans ?_
  rw [maxUnitNorm_neg]
  refine add_le_add ((D1220.B3.maxUnitNorm_add_le _ _ _).trans ?_) le_rfl
  rw [maxUnitNorm_neg]
  refine add_le_add ((D1220.B3.maxUnitNorm_add_le _ _ _).trans ?_) le_rfl
  rw [maxUnitNorm_neg]

/-- `ν^♭_II = ν − ν^♯ − ν^♭_I − ν^♭_sm` on `m ≥ 1`. -/
lemma wII_eq (s : SW) (b r B : ℕ) (ε : ℝ) (n m : ℕ) (hm : 1 ≤ m) :
    wII s b r B ε n m = s.real m - pieceFn s .sharp b r B (ε / 10) n m -
      pieceFn s .typeI b r B (ε / 10) n m - pieceFn s .small b r B (ε / 10) n m := by
  have := s.decomp_real b r B (ε / 10) n m hm
  unfold wII
  linarith

/-! ## 2. The trivial bound for `ν` -/

lemma nu_delta_le (s : SW) (F : ℕ → ℂ) (hF : ∀ m, ‖F m‖ ≤ 1) (L R q a : ℕ) (hq : 1 ≤ q) :
    ‖deltaDisc s.real F (Ico L R) q a‖ ≤
      (R : ℝ) / q + ((R : ℝ) + 1) / Nat.totient q + 1 := by
  have h := norm_deltaDisc_le_dvd ({0} : Finset ℕ) (fun _ => 1) s.real F hF L R q a hq
    (fun _ _ => ⟨le_rfl, Nat.coprime_one_left _⟩)
    (fun m _ => by simpa using (SW.abs_real_le_one s m))
  simpa using h

lemma nu_wf_le (s : SW) (F : ℕ → ℂ) (hF : ∀ m, ‖F m‖ ≤ 1) (L R W : ℕ) (a : ℤ) (Q0 : ℝ)
    (C0 : ℕ) (lam : ℕ → ℂ) (hQ01 : 1 ≤ Q0) (hwf : IsWellFactorable Q0 C0 lam) :
    ‖∑ q ∈ (Icc 1 ⌊Q0⌋₊).filter (fun q => Nat.Coprime q W ∧ Nat.Coprime q a.natAbs),
        lam q * deltaDisc s.real F (Ico L R) q (a.natAbs % q)‖ ≤
      ((R : ℝ) + ((R : ℝ) + 1) + 1 * (⌊Q0⌋₊ : ℝ)) * Lg ⌊Q0⌋₊ ^ (2 * C0) := by
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ q ∈ Icc 1 ⌊Q0⌋₊, ‖lam q * deltaDisc s.real F (Ico L R) q (a.natAbs % q)‖ ≤
      (tauK C0 q : ℝ) * ((R : ℝ) / q + ((R : ℝ) + 1) / Nat.totient q + 1) := by
    intro q hq
    have hq1 : 1 ≤ q := (Finset.mem_Icc.1 hq).1
    rw [norm_mul]
    exact mul_le_mul (wf_lam_le hQ01 hwf q hq1) (nu_delta_le s F hF L R q _ hq1)
      (norm_nonneg _) (Nat.cast_nonneg _)
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun _ _ _ => norm_nonneg _)).trans ?_
  refine (Finset.sum_le_sum hterm).trans ?_
  exact qsum_le ⌊Q0⌋₊ C0 (R : ℝ) ((R : ℝ) + 1) 1 (Nat.cast_nonneg _) (by positivity) zero_le_one

lemma nu_unf_le (s : SW) (F : ℕ → ℂ) (hF : ∀ m, ‖F m‖ ≤ 1) (L R W Qt : ℕ) :
    ∑ q ∈ (Icc 1 Qt).filter (fun q => Nat.Coprime q W),
        maxUnitNorm q (fun a => deltaDisc s.real F (Ico L R) q a) ≤
      ((R : ℝ) + ((R : ℝ) + 1) + 1 * (Qt : ℝ)) * Lg Qt ^ (2 * 1) := by
  have hterm : ∀ q ∈ Icc 1 Qt, maxUnitNorm q (fun a => deltaDisc s.real F (Ico L R) q a) ≤
      (tauK 1 q : ℝ) * ((R : ℝ) / q + ((R : ℝ) + 1) / Nat.totient q + 1) := by
    intro q hq
    have hq1 : 1 ≤ q := (Finset.mem_Icc.1 hq).1
    rw [dv_tauK_one (by omega), Nat.cast_one, one_mul]
    exact maxUnitNorm_le' (by positivity) fun a => nu_delta_le s F hF L R q a hq1
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun _ _ _ => D1220.B3.maxUnitNorm_nonneg _ _)).trans ?_
  refine (Finset.sum_le_sum hterm).trans ?_
  exact qsum_le Qt 1 (R : ℝ) ((R : ℝ) + 1) 1 (Nat.cast_nonneg _) (by positivity) zero_le_one

/-! ## 3. Arithmetic -/

/-- `(2R' + 1 + Q) (1 + log Q)^k ≪ N n^{-A}` for `R' ≤ b^{n-⌊εn/4⌋}`, `Q ≤ N^{1/2}`,
`k ≤ 2C₀`. -/
lemma nu_tail_arith (b : ℕ) (hb : 2 ≤ b) (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1 / 100) (C0 : ℕ)
    (A : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 1 ≤ n → ∀ R' Q : ℕ, R' ≤ b ^ (n - ⌊ε * n / 4⌋₊) →
      (Q : ℝ) ≤ ((b ^ n : ℕ) : ℝ) ^ ((1 : ℝ) / 2) → ∀ k : ℕ, k ≤ 2 * C0 →
        ((R' : ℝ) + ((R' : ℝ) + 1) + 1 * (Q : ℝ)) * Lg Q ^ k ≤
          K * ((b ^ n : ℕ) : ℝ) * (n : ℝ) ^ (-A) := by
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have hb0 : (0 : ℝ) < b := by linarith
  have hlog : 0 < Real.log b := Real.log_pos hb1
  set β : ℝ := 1 + Real.log b with hβ
  have hβ1 : 1 ≤ β := by linarith
  obtain ⟨K', hK', hKb⟩ := D1220.B3.poly_mul_bpow_le' b hb ((2 * C0 : ℕ) : ℝ) (ε / 4) A
    (by linarith)
  refine ⟨(2 * b + 2) * β ^ (2 * C0) * K', by positivity, ?_⟩
  intro n hn R' Q hR' hQ k hk
  set s := ⌊ε * n / 4⌋₊ with hs
  set X := b ^ (n - s) with hX
  set N : ℝ := ((b ^ n : ℕ) : ℝ) with hN
  set x : ℝ := (n : ℝ) with hx
  have hx1 : (1 : ℝ) ≤ x := by show (1 : ℝ) ≤ (n : ℝ); exact_mod_cast hn
  have hN1 : (1 : ℝ) ≤ N := by
    simp only [hN]; exact_mod_cast Nat.one_le_pow _ _ (by omega)
  have hsn : s ≤ n := by
    have h1 : (s : ℝ) ≤ ε * n / 4 := Nat.floor_le (by positivity)
    have : (s : ℝ) ≤ n := by nlinarith
    exact_mod_cast this
  set E : ℝ := (b : ℝ) ^ (-(ε / 4 * n)) with hE
  have hE0 : 0 ≤ E := by positivity
  have hNr : N = (b : ℝ) ^ (n : ℝ) := by
    rw [hN, Nat.cast_pow, Real.rpow_natCast]
  have hNE : N * E = (b : ℝ) ^ ((n : ℝ) + -(ε / 4 * n)) := by
    rw [Real.rpow_add hb0, hNr]
  have hXle : (X : ℝ) ≤ b * N * E := by
    have e : (b : ℝ) * N * E = (b : ℝ) ^ ((1 : ℝ) + n + (-(ε / 4 * n))) := by
      rw [Real.rpow_add hb0, Real.rpow_add hb0, Real.rpow_one, Real.rpow_natCast, hN, Nat.cast_pow]
    rw [e, hX, Nat.cast_pow, ← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le hb1.le
    rw [Nat.cast_sub hsn]
    have h1 : (s : ℝ) ≤ ε * n / 4 := Nat.floor_le (by positivity)
    have h2 : ε * n / 4 - 1 < (s : ℝ) := by
      have := Nat.lt_floor_add_one (ε * n / 4); simp only [hs]; linarith
    nlinarith
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hNE1 : 1 ≤ N * E := by
    rw [hNE]; exact Real.one_le_rpow hb1.le (by nlinarith)
  have hQNE : (Q : ℝ) ≤ N * E := by
    refine hQ.trans ?_
    rw [hNE, hNr, ← Real.rpow_mul hb0.le]
    exact Real.rpow_le_rpow_of_exponent_le hb1.le (by nlinarith)
  have hR'r : (R' : ℝ) ≤ b * N * E := le_trans (by exact_mod_cast hR') hXle
  have hsum : (R' : ℝ) + ((R' : ℝ) + 1) + 1 * (Q : ℝ) ≤ (2 * b + 2) * (N * E) := by
    nlinarith
  -- logarithm
  have hQN : Q ≤ b ^ n := by
    have h1 : N ^ ((1 : ℝ) / 2) ≤ N := by
      calc N ^ ((1 : ℝ) / 2) ≤ N ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
        _ = N := Real.rpow_one N
    have : (Q : ℝ) ≤ ((b ^ n : ℕ) : ℝ) := hQ.trans h1
    exact_mod_cast this
  have hLQ : Lg Q ≤ β * x := by
    refine (Lg_mono hQN).trans ((Lg_pow_le hb hn).trans (le_of_eq ?_))
    simp only [hβ, hx]; ring
  have hLk : Lg Q ^ k ≤ (β * x) ^ (2 * C0) :=
    (pow_le_pow_right₀ (one_le_Lg Q) hk).trans (pow_le_pow_left₀ (Lg_nonneg Q) hLQ _)
  have hKx : x ^ (2 * C0) * E ≤ K' * x ^ (-A) := by
    have := hKb n hn
    rw [Real.rpow_natCast] at this
    exact this
  have hs0 : 0 ≤ (R' : ℝ) + ((R' : ℝ) + 1) + 1 * (Q : ℝ) := by positivity
  calc ((R' : ℝ) + ((R' : ℝ) + 1) + 1 * (Q : ℝ)) * Lg Q ^ k
      ≤ ((2 * b + 2) * (N * E)) * (β * x) ^ (2 * C0) :=
        mul_le_mul hsum hLk (pow_nonneg (Lg_nonneg Q) _) (by positivity)
    _ = (2 * b + 2) * β ^ (2 * C0) * N * (x ^ (2 * C0) * E) := by rw [mul_pow]; ring
    _ ≤ (2 * b + 2) * β ^ (2 * C0) * N * (K' * x ^ (-A)) := by
        apply mul_le_mul_of_nonneg_left hKx; positivity
    _ = (2 * b + 2) * β ^ (2 * C0) * K' * N * x ^ (-A) := by ring

/-! ## 4. The tail node -/

/-- **`Node_IITailF` is proved** from the Type I node `SignedTypeI s` (Theorem 1.1(b3)) and the
proved nodes `ν^♯`, `ν^♭_sm`. -/
theorem node_IITailF (s : SW) (hI : SignedTypeI s) : Node_IITailF s := by
  intro b r d C0 ε A hb hr hd hC0 hε hε1 hA
  obtain ⟨B1, h1⟩ := hI.1 b r d C0 ε A hb hr hd hC0 hε hε1 hA
  obtain ⟨B2, h2⟩ := hI.2 b r d ε A hb hr hd hε hε1 hA
  obtain ⟨B3, h3⟩ := (signedSharpTrivial s).1 b r d C0 ε A hb hr hd hC0 hε hε1 hA
  obtain ⟨B4, h4⟩ := (signedSharpTrivial s).2 b r d ε A hb hr hd hε hε1 hA
  obtain ⟨B5, h5⟩ := (signedSmallTerms s).1 b r d C0 ε A hb hr hd hC0 hε hε1 hA
  obtain ⟨B6, h6⟩ := (signedSmallTerms s).2 b r d ε A hb hr hd hε hε1 hA
  obtain ⟨K, hK, hKb⟩ := nu_tail_arith b hb ε hε hε1 C0 A
  refine ⟨max (max (max B1 B2) (max B3 B4)) (max B5 B6), fun B hB => ?_⟩
  obtain ⟨c1, hc1, g1⟩ := h1 B (by omega)
  obtain ⟨c2, hc2, g2⟩ := h2 B (by omega)
  obtain ⟨c3, hc3, g3⟩ := h3 B (by omega)
  obtain ⟨c4, hc4, g4⟩ := h4 B (by omega)
  obtain ⟨c5, hc5, g5⟩ := h5 B (by omega)
  obtain ⟨c6, hc6, g6⟩ := h6 B (by omega)
  refine ⟨K + c1 + c2 + c3 + c4 + c5 + c6, by positivity, ?_⟩
  intro n hn t Q Qs vs hQ hQs L R hL hLR hR
  set F := polyCellTest b r n t Q Qs vs with hFdef
  have hF : ∀ m, ‖F m‖ ≤ 1 := norm_polyCellTest_le' b r n t Q Qs vs
  set X := b ^ (n - ⌊ε * n / 4⌋₊) with hX
  have hX1 : 1 ≤ X := Nat.one_le_pow _ _ (by omega)
  have hXn : X ≤ b ^ n := Nat.pow_le_pow_right (by omega) (Nat.sub_le _ _)
  set L' := min L X with hL'
  set R' := min R X with hR'
  have hset : (Ico L R).filter (fun m => m < X) = Ico L' R' := by
    ext m; simp only [mem_filter, mem_Ico, hL', hR']; omega
  have hL'1 : 1 ≤ L' := le_min hL hX1
  have hL'R' : L' ≤ R' := min_le_min hLR le_rfl
  have hR'n : R' ≤ b ^ n := (min_le_left _ _).trans hR
  have hR'X : R' ≤ X := min_le_right _ _
  set N : ℝ := ((b ^ n : ℕ) : ℝ) with hN
  set np : ℝ := (n : ℝ) ^ (-A) with hnp
  have hNnp : 0 ≤ N * np := by positivity
  have hdec : ∀ q a, deltaDisc (wII s b r B ε n) F (Ico L' R') q a =
      deltaDisc s.real F (Ico L' R') q a -
        deltaDisc (pieceFn s .sharp b r B (ε / 10) n) F (Ico L' R') q a -
        deltaDisc (pieceFn s .typeI b r B (ε / 10) n) F (Ico L' R') q a -
        deltaDisc (pieceFn s .small b r B (ε / 10) n) F (Ico L' R') q a := by
    intro q a
    rw [← deltaDisc_sub4]
    refine deltaDisc_congr _ _ _ _ _ _ fun m hm => ?_
    have hm1 : 1 ≤ m := le_trans hL'1 (Finset.mem_Ico.1 hm).1
    exact wII_eq s b r B ε n m hm1
  rw [hset]
  constructor
  · intro a Q0 lam hdat
    obtain ⟨ha, hQ01, hQ0, hwf⟩ := hdat
    set S := (Icc 1 ⌊Q0⌋₊).filter (fun q => Nat.Coprime q (radNat (b * r)) ∧
      Nat.Coprime q a.natAbs) with hS
    have hsplit : wfL (wII s b r B ε n) (radNat (b * r)) F (Ico L' R') a Q0 lam =
        ‖(∑ q ∈ S, lam q * deltaDisc s.real F (Ico L' R') q (a.natAbs % q)) -
          (∑ q ∈ S, lam q * deltaDisc (pieceFn s .sharp b r B (ε / 10) n) F (Ico L' R') q
            (a.natAbs % q)) -
          (∑ q ∈ S, lam q * deltaDisc (pieceFn s .typeI b r B (ε / 10) n) F (Ico L' R') q
            (a.natAbs % q)) -
          (∑ q ∈ S, lam q * deltaDisc (pieceFn s .small b r B (ε / 10) n) F (Ico L' R') q
            (a.natAbs % q))‖ := by
      unfold wfL
      simp_rw [hdec, mul_sub, Finset.sum_sub_distrib]
      rfl
    rw [hsplit]
    have e0 := nu_wf_le s F hF L' R' (radNat (b * r)) a Q0 C0 lam hQ01 hwf
    have hQ0N : ((⌊Q0⌋₊ : ℕ) : ℝ) ≤ N ^ ((1 : ℝ) / 2) := by
      refine (Nat.floor_le (by linarith)).trans (hQ0.trans ?_)
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.one_le_pow _ _ (by omega))
        (by linarith)
    have e0' := hKb n hn R' ⌊Q0⌋₊ hR'X hQ0N (2 * C0) le_rfl
    have e3 := g3 n hn t Q Qs vs hQ hQs L' R' hL'1 hL'R' hR'n a ha Q0 lam hQ01 hQ0 hwf
    have e1 := g1 n hn t Q Qs vs hQ hQs L' R' hL'1 hL'R' hR'n a ha Q0 lam hQ01 hQ0 hwf
    have e5 := g5 n hn t Q Qs vs hQ hQs L' R' hL'1 hL'R' hR'n a ha Q0 lam hQ01 hQ0 hwf
    simp only [discInterval] at e1 e3 e5
    have hn1 := norm_sub_le
      ((∑ q ∈ S, lam q * deltaDisc s.real F (Ico L' R') q (a.natAbs % q)) -
          (∑ q ∈ S, lam q * deltaDisc (pieceFn s .sharp b r B (ε / 10) n) F (Ico L' R') q
            (a.natAbs % q)) -
          (∑ q ∈ S, lam q * deltaDisc (pieceFn s .typeI b r B (ε / 10) n) F (Ico L' R') q
            (a.natAbs % q)))
      (∑ q ∈ S, lam q * deltaDisc (pieceFn s .small b r B (ε / 10) n) F (Ico L' R') q
            (a.natAbs % q))
    have hn2 := norm_sub_le
      ((∑ q ∈ S, lam q * deltaDisc s.real F (Ico L' R') q (a.natAbs % q)) -
          (∑ q ∈ S, lam q * deltaDisc (pieceFn s .sharp b r B (ε / 10) n) F (Ico L' R') q
            (a.natAbs % q)))
      (∑ q ∈ S, lam q * deltaDisc (pieceFn s .typeI b r B (ε / 10) n) F (Ico L' R') q
            (a.natAbs % q))
    have hn3 := norm_sub_le
      (∑ q ∈ S, lam q * deltaDisc s.real F (Ico L' R') q (a.natAbs % q))
      (∑ q ∈ S, lam q * deltaDisc (pieceFn s .sharp b r B (ε / 10) n) F (Ico L' R') q
            (a.natAbs % q))
    have : 0 ≤ c2 * N * np := by positivity
    have : 0 ≤ c4 * N * np := by positivity
    have : 0 ≤ c6 * N * np := by positivity
    nlinarith
  · have hsplit : unfL (wII s b r B ε n) (radNat (b * r)) F (Ico L' R') (Qthird b n ε) ≤
        ∑ q ∈ (Icc 1 (Qthird b n ε)).filter (fun q => Nat.Coprime q (radNat (b * r))),
          (maxUnitNorm q (fun a => deltaDisc s.real F (Ico L' R') q a) +
            maxUnitNorm q (fun a => deltaDisc (pieceFn s .sharp b r B (ε / 10) n) F
              (Ico L' R') q a) +
            maxUnitNorm q (fun a => deltaDisc (pieceFn s .typeI b r B (ε / 10) n) F
              (Ico L' R') q a) +
            maxUnitNorm q (fun a => deltaDisc (pieceFn s .small b r B (ε / 10) n) F
              (Ico L' R') q a)) := by
      unfold unfL
      refine Finset.sum_le_sum fun q _ => ?_
      rw [D1220.B3.maxUnitNorm_congr (hdec q)]
      exact maxUnitNorm_sub4_le q _ _ _ _
    refine hsplit.trans ?_
    simp only [Finset.sum_add_distrib]
    have e0 := nu_unf_le s F hF L' R' (radNat (b * r)) (Qthird b n ε)
    have hQtN : ((Qthird b n ε : ℕ) : ℝ) ≤ N ^ ((1 : ℝ) / 2) := by
      unfold Qthird
      refine (Nat.floor_le (by positivity)).trans ?_
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.one_le_pow _ _ (by omega))
        (by linarith)
    have e0' := hKb n hn R' (Qthird b n ε) hR'X hQtN (2 * 1) (by omega)
    have e2 := g2 n hn t Q Qs vs hQ hQs L' R' hL'1 hL'R' hR'n
    have e4 := g4 n hn t Q Qs vs hQ hQs L' R' hL'1 hL'R' hR'n
    have e6 := g6 n hn t Q Qs vs hQ hQs L' R' hL'1 hL'R' hR'n
    simp only [discInterval] at e2 e4 e6
    have : 0 ≤ c1 * N * np := by positivity
    have : 0 ≤ c3 * N * np := by positivity
    have : 0 ≤ c5 * N * np := by positivity
    have e2' : ∑ q ∈ (Icc 1 (Qthird b n ε)).filter (fun q => Nat.Coprime q (radNat (b * r))),
        maxUnitNorm q (fun a => deltaDisc (pieceFn s .typeI b r B (ε / 10) n) F (Ico L' R') q a)
          ≤ c2 * N * np := e2
    have e4' : ∑ q ∈ (Icc 1 (Qthird b n ε)).filter (fun q => Nat.Coprime q (radNat (b * r))),
        maxUnitNorm q (fun a => deltaDisc (pieceFn s .sharp b r B (ε / 10) n) F (Ico L' R') q a)
          ≤ c4 * N * np := e4
    have e6' : ∑ q ∈ (Icc 1 (Qthird b n ε)).filter (fun q => Nat.Coprime q (radNat (b * r))),
        maxUnitNorm q (fun a => deltaDisc (pieceFn s .small b r B (ε / 10) n) F (Ico L' R') q a)
          ≤ c6 * N * np := e6
    nlinarith

end D1220.B2
