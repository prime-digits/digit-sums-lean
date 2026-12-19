import DigitSums.H4P.HL.UR.DCFinal

/-!
# DCCore — `CoreDualCorrInput` from the dual-inserted Proposition `box` (`lem:dual-insert`)

Paper 4 v7.6, joint proof of `thm:ur-uniform` / `cor:prime-tuples` (l.454–462): "for any
`1`-bounded `U^r`-dual function `D` on `ℤ/Mℤ` (`M ≥ 4N`), applying Lemma `dual-insert` directly
in the Heath-Brown assembly (whose bound is completely independent of `M`) yields
`|∑_{n∈I} F(n) D(n)| ≪ N^{1-c'}`."

* `coreDualCorr_of_dualBox : DualBoxInput → CoreDualCorrInput` — that sentence, formalized with the
  family assembly `DCAssembly.goalG` (family index = `(M, g)`), the saving `c'` chosen before `P`.
* `coreDualCorr_of_cubeBox : CubeBoxInput → CoreDualCorrInput` (with `dualBox_of_cubeBox`).
* Final theorems: `ur_uniform_of_cubeBox`, `prime_tuples_of_cubeBox_and_KKL26`,
  `dual_insert_of_cubeBox` (= `DualBoxInput`), and the `DualBoxInput` versions.

No `sorry`, standard axioms only.
-/

open Finset BigOperators Polynomial

namespace H4P.HL.UR.DC

open H4P.SpecHL H4P.HL.UR

/-- Index of the dual family: a modulus `M ≥ 1` (as `NeZero M`) and a `1`-bounded `g` on `ℤ/Mℤ`. -/
structure DualIdx where
  M : ℕ
  hM : NeZero M
  g : ZMod M → ℂ
  hg : ∀ x, ‖g x‖ ≤ 1

/-- `G_i(n) = e(γ s_b(P(n))) · 𝒟_r g_i(n mod M_i)`. -/
noncomputable def Gd (b : ℕ) (P : ℤ[X]) (γ : ℝ) (r : ℕ) (i : DualIdx) (n : ℕ) : ℂ :=
  e (γ * (sb b (P.eval (n : ℤ)) : ℝ)) * @dualFn r i.M i.hM i.g (n : ZMod i.M)

lemma Gd_norm (b : ℕ) (P : ℤ[X]) (γ : ℝ) (r : ℕ) (i : DualIdx) (n : ℕ) :
    ‖Gd b P γ r i n‖ ≤ 1 := by
  unfold Gd
  haveI := i.hM
  rw [norm_mul, norm_e, one_mul]
  exact norm_dualFn_le_one r i.M i.g i.hg _

lemma SEG_of_dualSingle (b : ℕ) (P : ℤ[X]) (γ : ℝ) (r : ℕ) (u₀ c₁ : ℝ) (D : ℕ)
    (h : DualSingle b P γ r u₀ c₁ D) : ∃ C₁ : ℝ, ∃ X₁ : ℕ, SEG (Gd b P γ r) u₀ c₁ C₁ X₁ D := by
  obtain ⟨C₁, X₁, hC⟩ := h
  refine ⟨C₁, X₁, fun i X hX k hk hku a a' ha ha' R hR => ?_⟩
  haveI := i.hM
  have := hC X hX k hk hku a a' ha ha' R hR i.M i.g i.hg
  have heq : ∑ x ∈ Ico a a', Gd b P γ r i (k * x) * e (R.eval (x : ℝ))
      = ∑ x ∈ Ico a a', psi1 b P γ k R x * dualFn r i.M i.g ((k * x : ℕ) : ZMod i.M) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    unfold Gd psi1
    rw [e_add]
    ring
  rw [heq]; exact this

lemma PEG_of_dualPair (b : ℕ) (P : ℤ[X]) (γ : ℝ) (r : ℕ) (u c₂ : ℝ) (D : ℕ)
    (h : DualPair b P γ r u c₂ D) : ∃ C₂ : ℝ, ∃ X₂ : ℕ, PEG (Gd b P γ r) u c₂ C₂ X₂ D := by
  obtain ⟨C₂, X₂, hC⟩ := h
  refine ⟨C₂, X₂, fun i X hX K hKu hKX a a' haa R hR => ?_⟩
  haveI := i.hM
  have := hC X hX K hKu hKX a a' haa R hR i.M i.g i.g i.hg i.hg
  have heq : ∀ k₁ k₂ x, Gd b P γ r i (k₁ * x) * (starRingEnd ℂ) (Gd b P γ r i (k₂ * x))
      * e ((R k₁ k₂).eval (x : ℝ))
      = psi2 b P γ k₁ k₂ (R k₁ k₂) x * (dualFn r i.M i.g ((k₁ * x : ℕ) : ZMod i.M) *
          starRingEnd ℂ (dualFn r i.M i.g ((k₂ * x : ℕ) : ZMod i.M))) := by
    intro k₁ k₂ x
    unfold Gd psi2
    rw [e_add, e_sub, e_neg, map_mul]
    ring
  simp_rw [heq]
  exact this

/-- Conversion of the four core weights to `IsWeight`. -/
lemma isWeight_of_core (f₀ : ℕ → ℝ)
    (hf₀ : f₀ = (fun _ => 1) ∨
      f₀ = (fun n => ArithmeticFunction.vonMangoldt n) ∨
      f₀ = (fun n => (ArithmeticFunction.moebius n : ℝ)) ∨
      f₀ = (fun n => (ArithmeticFunction.liouville n : ℝ))) : IsWeight f₀ := by
  rcases hf₀ with h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h)))

set_option maxHeartbeats 1000000 in
/-- **`lem:dual-insert` + Heath-Brown assembly ⟹ clause (ii) of `thm:ur-uniform`**
(`CoreDualCorrInput`, four core weights), uniformly in `M ≥ 4N` and `1`-bounded `g`, with the
saving chosen before `P`. -/
theorem coreDualCorr_of_dualBox (h : DualBoxInput) : CoreDualCorrInput := by
  constructor
  intro b hb d hd γ hγ D₀ r hr
  obtain ⟨u₀, hu₀, c₁, hc₁, c₂, hc₂, hP⟩ := h b hb d hd γ hγ D₀ r hr
  set cA := assemblySaving u₀ c₁ c₂ with hcAdef
  have hcA : 0 < cA := assemblySaving_pos u₀ c₁ hu₀ hc₁ c₂ hc₂
  set c' := min (min c₁ cA) (1 / 2) with hc'def
  have hc'0 : 0 < c' := lt_min (lt_min hc₁ hcA) (by norm_num)
  have hc'1 : c' ≤ c₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hc'A : c' ≤ cA := (min_le_left _ _).trans (min_le_right _ _)
  have hc'h : c' ≤ 1 / 2 := min_le_right _ _
  refine ⟨c', hc'0, fun P hPd hPl f₀ hf₀ => ?_⟩
  obtain ⟨hS, hPair⟩ := hP P hPd hPl
  have hSEG := SEG_of_dualSingle b P γ r u₀ c₁ D₀ hS
  have hPEG : ∀ u : ℝ, 0 < u → ∃ C₂ : ℝ, ∃ X₂ : ℕ, PEG (Gd b P γ r) u (c₂ u) C₂ X₂ D₀ :=
    fun u hu => PEG_of_dualPair b P γ r u (c₂ u) D₀ (hPair u hu)
  -- the assembly bound for `f₀`, for all large `N`
  obtain ⟨C, N₀, hW⟩ : ∃ C : ℝ, ∃ N₀ : ℕ, ∀ i : DualIdx, ∀ N : ℕ, N₀ ≤ N →
      ∀ a a' : ℕ, N ≤ a → a' ≤ 2 * N → ∀ R : ℝ[X], R.natDegree ≤ D₀ →
        ‖∑ n ∈ Ico a a', ((f₀ n : ℝ) : ℂ) * (Gd b P γ r i n * e (R.eval (n : ℝ)))‖
          ≤ C * (N : ℝ) ^ (1 - c') := by
    have mono : ∀ (cc : ℝ), c' ≤ cc → ∀ (C : ℝ) (N₀ : ℕ),
        (∀ i : DualIdx, ∀ N : ℕ, N₀ ≤ N →
          ∀ a a' : ℕ, N ≤ a → a' ≤ 2 * N → ∀ R : ℝ[X], R.natDegree ≤ D₀ →
            ‖∑ n ∈ Ico a a', ((f₀ n : ℝ) : ℂ) * (Gd b P γ r i n * e (R.eval (n : ℝ)))‖
              ≤ C * (N : ℝ) ^ (1 - cc)) →
        ∃ C : ℝ, ∃ N₀ : ℕ, ∀ i : DualIdx, ∀ N : ℕ, N₀ ≤ N →
          ∀ a a' : ℕ, N ≤ a → a' ≤ 2 * N → ∀ R : ℝ[X], R.natDegree ≤ D₀ →
            ‖∑ n ∈ Ico a a', ((f₀ n : ℝ) : ℂ) * (Gd b P γ r i n * e (R.eval (n : ℝ)))‖
              ≤ C * (N : ℝ) ^ (1 - c') := by
      intro cc hcc C N₀ hb'
      refine ⟨max C 0, max N₀ 1, fun i N hN a a' ha ha' R hR => ?_⟩
      have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast le_trans (le_max_right _ _) hN
      refine (hb' i N (le_trans (le_max_left _ _) hN) a a' ha ha' R hR).trans ?_
      exact mul_le_mul (le_max_left _ _) (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith))
        (by positivity) (le_max_right _ _)
    rcases hf₀ with rfl | rfl | rfl | rfl
    · obtain ⟨C, N₀, hb'⟩ := goalG_one u₀ c₁ hu₀ (Gd b P γ r) D₀ hSEG
      refine mono c₁ hc'1 C N₀ fun i N hN a a' ha ha' R hR => ?_
      simpa using hb' i N hN a a' ha ha' R hR
    · obtain ⟨C, N₀, hb'⟩ := goalG u₀ c₁ hu₀ hc₁ c₂ hc₂ (Gd b P γ r) (Gd_norm b P γ r)
        (fun n => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) H4.PA.dec_vonMangoldt D₀ hSEG hPEG
      exact mono cA hc'A C N₀ hb'
    · obtain ⟨C, N₀, hb'⟩ := goalG u₀ c₁ hu₀ hc₁ c₂ hc₂ (Gd b P γ r) (Gd_norm b P γ r)
        (fun n => ((ArithmeticFunction.moebius n : ℝ) : ℂ)) H4.PA.dec_moebius D₀ hSEG hPEG
      exact mono cA hc'A C N₀ hb'
    · obtain ⟨C, N₀, hb'⟩ := goalG u₀ c₁ hu₀ hc₁ c₂ hc₂ (Gd b P γ r) (Gd_norm b P γ r)
        (fun n => ((ArithmeticFunction.liouville n : ℝ) : ℂ)) H4.PA.dec_liouville D₀ hSEG hPEG
      exact mono cA hc'A C N₀ hb'
  -- small `N`: trivial bound
  have hwt := isWeight_of_core f₀ hf₀
  set B₀ : ℝ := (N₀ : ℝ) * (Real.log (2 * N₀) + 1) with hB₀def
  have hB₀ : 0 ≤ B₀ := by
    rcases Nat.eq_zero_or_pos N₀ with h0 | hpos
    · simp [hB₀def, h0]
    · have : (1 : ℝ) ≤ N₀ := by exact_mod_cast hpos
      have : 0 ≤ Real.log (2 * N₀) := Real.log_nonneg (by linarith)
      positivity
  refine ⟨max C 0 + B₀, fun N hN a a' ha ha' R hR M _ hM g hg => ?_⟩
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNc : (1 : ℝ) ≤ (N : ℝ) ^ (1 - c') := Real.one_le_rpow hNr (by linarith)
  have hsum : ∑ n ∈ Ico a a', Fur f₀ b P γ R a a' n * dualFn r M g (n : ZMod M)
      = ∑ n ∈ Ico a a', ((f₀ n : ℝ) : ℂ) *
          (Gd b P γ r ⟨M, inferInstance, g, hg⟩ n * e (R.eval (n : ℝ))) := by
    refine Finset.sum_congr rfl fun n hn => ?_
    unfold Fur Gd
    rw [if_pos hn, e_add]
    ring
  rcases le_or_gt N₀ N with hNN | hNN
  · rw [hsum]
    refine (hW ⟨M, inferInstance, g, hg⟩ N hNN a a' ha ha' R hR).trans ?_
    have : C * (N : ℝ) ^ (1 - c') ≤ max C 0 * (N : ℝ) ^ (1 - c') :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    nlinarith
  · -- trivial bound for `N < N₀`
    have hterm : ∀ n ∈ Ico a a', ‖Fur f₀ b P γ R a a' n * dualFn r M g (n : ZMod M)‖
        ≤ Real.log (2 * N) + 1 := by
      intro n hn
      have hn' := Finset.mem_Ico.1 hn
      unfold Fur
      rw [if_pos hn, norm_mul, norm_mul, norm_e, mul_one, Complex.norm_real, Real.norm_eq_abs]
      have h1 := H4P.HL.E.T12.abs_weight_le_log_add_one f₀ hwt N n hN (by omega) (by omega)
      have h2 := norm_dualFn_le_one r M g hg (n : ZMod M)
      have h0 : 0 ≤ |f₀ n| := abs_nonneg _
      calc |f₀ n| * ‖dualFn r M g (n : ZMod M)‖ ≤ |f₀ n| * 1 :=
            mul_le_mul_of_nonneg_left h2 h0
        _ ≤ Real.log (2 * N) + 1 := by linarith
    have hcard : ((Ico a a').card : ℝ) ≤ N := by
      rw [Nat.card_Ico]
      have : a' - a ≤ N := by omega
      exact_mod_cast this
    have hlog0 : 0 ≤ Real.log (2 * N) + 1 := by
      have := Real.log_nonneg (show (1 : ℝ) ≤ 2 * N by linarith); linarith
    have htriv : ‖∑ n ∈ Ico a a', Fur f₀ b P γ R a a' n * dualFn r M g (n : ZMod M)‖
        ≤ (N : ℝ) * (Real.log (2 * N) + 1) := by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcard hlog0
    have hmono : (N : ℝ) * (Real.log (2 * N) + 1) ≤ B₀ := by
      have hNN' : (N : ℝ) ≤ N₀ := by exact_mod_cast hNN.le
      have hl : Real.log (2 * N) ≤ Real.log (2 * N₀) :=
        Real.log_le_log (by linarith) (by linarith)
      rw [hB₀def]
      exact mul_le_mul hNN' (by linarith) hlog0 (by linarith)
    have hC0 : 0 ≤ max C 0 * (N : ℝ) ^ (1 - c') :=
      mul_nonneg (le_max_right _ _) (by positivity)
    calc _ ≤ B₀ := htriv.trans hmono
      _ ≤ B₀ * (N : ℝ) ^ (1 - c') := le_mul_of_one_le_right hB₀ hNc
      _ ≤ (max C 0 + B₀) * (N : ℝ) ^ (1 - c') := by nlinarith

/-- `CubeBoxInput ⟹ CoreDualCorrInput`. -/
theorem coreDualCorr_of_cubeBox (h : CubeBoxInput) : CoreDualCorrInput :=
  coreDualCorr_of_dualBox (dualBox_of_cubeBox h)

/-! ### Final theorems -/

/-- **`thm:ur-uniform`** (exact frozen spec `H4P.SpecHL.ur_uniform`) from the dual-inserted
Proposition `box` (`lem:dual-insert`). -/
theorem ur_uniform_of_dualBox (h : DualBoxInput) : type_of% @H4P.SpecHL.ur_uniform :=
  ur_uniform_of_coreDualCorr (coreDualCorr_of_dualBox h)

/-- **`thm:ur-uniform`** (exact frozen spec) from the dual-free cube box. -/
theorem ur_uniform_of_cubeBox (h : CubeBoxInput) : type_of% @H4P.SpecHL.ur_uniform :=
  ur_uniform_of_coreDualCorr (coreDualCorr_of_cubeBox h)

/-- **`cor:prime-tuples`** (exact frozen spec) from the cube box and [KKL26, Thm 1.1]. -/
theorem prime_tuples_of_cubeBox_and_KKL26 (h : CubeBoxInput) (hKKL : KKL26_PolyPET) :
    type_of% @H4P.SpecHL.prime_tuples :=
  prime_tuples_of_coreDualCorr_and_KKL26 (coreDualCorr_of_cubeBox h) hKKL

/-- **`cor:prime-tuples`** (exact frozen spec) from `lem:dual-insert` and [KKL26, Thm 1.1]. -/
theorem prime_tuples_of_dualBox_and_KKL26 (h : DualBoxInput) (hKKL : KKL26_PolyPET) :
    type_of% @H4P.SpecHL.prime_tuples :=
  prime_tuples_of_coreDualCorr_and_KKL26 (coreDualCorr_of_dualBox h) hKKL

/-- **`lem:dual-insert`** (its conclusion, `DualBoxInput`) from the dual-free cube box. -/
theorem dual_insert_of_cubeBox (h : CubeBoxInput) : DualBoxInput := dualBox_of_cubeBox h

end H4P.HL.UR.DC

#print axioms H4P.HL.UR.DC.coreDualCorr_of_dualBox
#print axioms H4P.HL.UR.DC.coreDualCorr_of_cubeBox
#print axioms H4P.HL.UR.DC.ur_uniform_of_dualBox
#print axioms H4P.HL.UR.DC.ur_uniform_of_cubeBox
#print axioms H4P.HL.UR.DC.prime_tuples_of_cubeBox_and_KKL26
#print axioms H4P.HL.UR.DC.prime_tuples_of_dualBox_and_KKL26
#print axioms H4P.HL.UR.DC.dual_insert_of_cubeBox
