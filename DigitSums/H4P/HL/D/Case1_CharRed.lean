import DigitSums.H4P.HL.D.Case1_Main
import DigitSums.H4P.HL.D.G8_StatCount
import DigitSums.H4P.HL.C_L1c

/-!
# Step `eq:case1-char` of Case 1 of `lem:grh-L2` (v7.1 l.204–215): proof of `CharReduction`

Paper: `final-papers/v7.1/H4-final-v7.1.tex`, l.204–215. Assembly (OURS) of the proved nodes
G3 (`C_L1b`: Parseval, the boundary piece of the smooth cutoff `w = cutoffW X X₁`) and
G4 (`C_L1c`: removal of `(n, q) > 1`, character expansion + Cauchy–Schwarz over `χ mod q` with the
exact mean square `∑_χ |τ(χ̄)|² = φ(q)²`, and `χ ↦ χ*`).

* `charRed_pointwise`: for `(a, q) = 1`, `X ≥ 2` and every `ξ`,
  `|S_w(a/q + ξ)|² ≤ 4 ∑_{χ mod q} |S_w(ξ, χ*)|² + (4φ(q) + 2) E²` with `E = ω(q) log ⌊2X⌋`
  (`S_w(α) = ∑_{X<n≤2X} Λ(n) w(n) e(nα)`);
* `charReduction : CharReduction` — the display `eq:case1-char` exactly as stated in
  `Case1_Defs.lean` (with the paper's factor `q/φ(q) ≥ 1`; the proof gives it with factor `1`);
* `case1_of_perChar : PerCharBound → C3.Case1` (feeds `case1_of_charRed_perChar`);
* `case1_of_grh_nodes`: Case 1 from GRH, `RvM_LocalCount` and the open nodes G5, G6, G7, G9 only
  (`eq:case1-char` and G8 are now proved).

The arc `J = [t, t + 1/V]` is moved by `−a/q` onto the window `|ξ − λ| ≤ 1/(2V)`
(`t + 1/(2V) = a/q + λ`). The error terms: boundary piece `≤ (2X₁+2)(log 2X)² ≪ X L^{-A-8} + L²`;
the `(n,q) > 1` and `χ ↦ χ*` costs `≤ 6 q E² ≤ 24 q³ L² ≤ 24 L^{3B+2}` pointwise, over a window
of length `1/V ≤ 1`. (The paper's finer `V^{-1}` bookkeeping is not needed: `L^{O(1)} ≪ X L^{-A}`.)
-/

open MeasureTheory Set Complex
open H4P.SpecHL
open scoped Real

namespace H4P.HL.D.Case1

open H4P.HL.C3

lemma norm_e_one (t : ℝ) : ‖e t‖ = 1 := by
  unfold e
  rw [Complex.norm_exp]
  simp

lemma continuous_e' : Continuous e := by unfold e; fun_prop

/-- `S_w(α) = ∑_{X<n≤2X} Λ(n) w(n) e(nα)` (l.204). -/
noncomputable def Pw (A X α : ℝ) : ℂ :=
  ∑ n ∈ win X, (vM n : ℂ) * (wc A X n : ℂ) * e (n * α)

lemma X1_pos {A X : ℝ} (hX : 2 ≤ X) : 0 < X1 A X := by
  unfold X1
  have : 0 < Real.log X := Real.log_pos (by linarith)
  exact mul_pos (by linarith) (Real.rpow_pos_of_pos this _)

lemma continuous_Pw (A X : ℝ) : Continuous (fun α => Pw A X α) := by
  unfold Pw
  exact continuous_finsetSum _ (fun n _ =>
    continuous_const.mul (continuous_e'.comp (continuous_const.mul continuous_id)))

lemma continuous_Sw (A X : ℝ) {r : ℕ} (χ : DirichletCharacter ℂ r) :
    Continuous (fun ξ => Sw A X ξ χ) := by
  unfold Sw
  exact continuous_finsetSum _ (fun n _ =>
    continuous_const.mul (continuous_e'.comp (continuous_const.mul continuous_id)))

lemma sq_add_le_two {x y : ℝ} : (x + y) ^ 2 ≤ 2 * x ^ 2 + 2 * y ^ 2 := by
  nlinarith [sq_nonneg (x - y)]

/-- **Pointwise form of `eq:case1-char`.** -/
theorem charRed_pointwise (q : ℕ) [NeZero q] (a : ℤ) (ha : Int.gcd a q = 1) (A X : ℝ)
    (hX : 2 ≤ X) (ξ : ℝ) :
    ‖Pw A X (ξ + (a : ℝ) / q)‖ ^ 2 ≤
      4 * ∑ χ : DirichletCharacter ℂ q, ‖Sw A X ξ χ.primitiveCharacter‖ ^ 2 +
        (4 * q.totient + 2) * ((q.primeFactors.card : ℝ) * Real.log (⌊2 * X⌋₊ : ℕ)) ^ 2 := by
  classical
  set N : ℕ := ⌊2 * X⌋₊ with hNdef
  set E : ℝ := (q.primeFactors.card : ℝ) * Real.log (N : ℕ) with hE
  set s : Finset ℕ := win X with hs
  have hN : 1 ≤ N := Nat.le_floor (by push_cast; linarith)
  have hsN : s ⊆ Finset.Icc 1 N := by
    intro n hn
    rw [hs, win, Finset.mem_Ioc] at hn
    exact Finset.mem_Icc.mpr ⟨by omega, hn.2⟩
  have hE0 : 0 ≤ E := mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast hN))
  set c : ℕ → ℂ := fun n => (vM n : ℂ) * (wc A X n : ℂ) * e (n * ξ) with hc
  set ψ : ℕ → ℂ := fun n => (ZMod.stdAddChar ((a : ZMod q) * (n : ZMod q)) : ℂ) with hψ
  have hψe : ∀ n : ℕ, ψ n = e ((a : ℝ) * n / q) := by
    intro n
    have := DigitSums.H4P.HL.C.stdAddChar_intCast q (a * (n : ℤ))
    push_cast at this
    simp only [hψ]; rw [this]
  have hau : IsUnit (a : ZMod q) :=
    (ZMod.isUnit_intCast_iff_isCoprime a q).mpr (Int.isCoprime_iff_gcd_eq_one.mpr ha).symm
  have hcb : ∀ n ∈ s, ‖c n‖ ≤ 1 * ArithmeticFunction.vonMangoldt n := by
    intro n _
    simp only [hc, norm_mul, norm_e_one, mul_one, one_mul, Complex.norm_real, Real.norm_eq_abs]
    have h0 : 0 ≤ vM n := ArithmeticFunction.vonMangoldt_nonneg
    have hw0 : 0 ≤ wc A X n := DigitSums.H4P.HL.C.cutoffW_nonneg _ _ _
    have hw1 : wc A X n ≤ 1 := DigitSums.H4P.HL.C.cutoffW_le_one _ _ _
    rw [abs_of_nonneg h0, abs_of_nonneg hw0]
    exact mul_le_of_le_one_right h0 hw1
  have hcψb : ∀ n ∈ s, ‖c n * ψ n‖ ≤ 1 * ArithmeticFunction.vonMangoldt n := by
    intro n hn
    rw [norm_mul, hψe, norm_e_one, mul_one]; exact hcb n hn
  -- `S_w(a/q + ξ) = ∑ c(n) ψ(an)`
  have hP : Pw A X (ξ + (a : ℝ) / q) = ∑ n ∈ s, c n * ψ n := by
    unfold Pw
    apply Finset.sum_congr rfl; intro n _
    simp only [hc, hψe]
    have he : e (n * (ξ + (a : ℝ) / q)) = e (n * ξ) * e ((a : ℝ) * n / q) := by
      rw [← DigitSums.H4P.HL.C.e_add]; congr 1; ring
    rw [he]; ring
  -- step 1: drop `(n, q) > 1`
  set s' := s.filter (fun n => Nat.Coprime n q) with hs'
  have h1 := DigitSums.H4P.HL.C.not_coprime_part_le q N (NeZero.ne q) hN s hsN
    (fun n => c n * ψ n) 1 zero_le_one hcψb
  rw [one_mul, ← hE] at h1
  set Mx := ∑ n ∈ s', c n * ψ n with hMx
  -- step 2: Cauchy–Schwarz over `χ mod q`
  have h2 := DigitSums.H4P.HL.C.char_cauchy_schwarz q (a : ZMod q) hau s'
    (fun n hn => (Finset.mem_filter.mp hn).2) c
  -- step 3: back to the full sum, and `χ ↦ χ*`
  have h3 : ∀ χ : DirichletCharacter ℂ q,
      ‖∑ n ∈ s', c n * χ n‖ ≤ ‖Sw A X ξ χ.primitiveCharacter‖ + E := by
    intro χ
    have hfull : ∑ n ∈ s', c n * χ n = ∑ n ∈ s, c n * χ n := by
      apply Finset.sum_filter_of_ne
      intro n _ hne
      by_contra hcop
      apply hne
      have : χ n = 0 := χ.map_nonunit (by rw [ZMod.isUnit_iff_coprime]; exact hcop)
      rw [this, mul_zero]
    have hd := DigitSums.H4P.HL.C.primitive_diff_le_log q N hN χ s hsN c 1 zero_le_one hcb
    rw [one_mul, ← hE] at hd
    have hSw : ∑ n ∈ s, c n * χ.primitiveCharacter n = Sw A X ξ χ.primitiveCharacter := by
      unfold Sw
      have hsub : s ⊆ Finset.range (N + 1) := by
        intro n hn; have := hsN hn; rw [Finset.mem_Icc] at this
        exact Finset.mem_range.mpr (by omega)
      rw [Finset.sum_subset hsub]
      · apply Finset.sum_congr rfl; intro n _; simp only [hc]; ring
      · intro n hn hns
        have hle : n ≤ ⌊X⌋₊ := by
          rw [hs, win, Finset.mem_Ioc] at hns
          rw [Finset.mem_range] at hn
          omega
        have hnX : (n : ℝ) ≤ X :=
          (Nat.cast_le.mpr hle).trans (Nat.floor_le (by linarith))
        have : wc A X n = 0 :=
          DigitSums.H4P.HL.C.cutoffW_eq_zero X (X1 A X) n (X1_pos hX) (Or.inl hnX)
        simp only [hc]; rw [this]; push_cast; ring
    rw [hfull]
    calc ‖∑ n ∈ s, c n * χ n‖
        = ‖∑ n ∈ s, c n * χ.primitiveCharacter n -
            (∑ n ∈ s, c n * χ.primitiveCharacter n - ∑ n ∈ s, c n * χ n)‖ := by ring_nf
      _ ≤ ‖∑ n ∈ s, c n * χ.primitiveCharacter n‖ +
            ‖∑ n ∈ s, c n * χ.primitiveCharacter n - ∑ n ∈ s, c n * χ n‖ := norm_sub_le _ _
      _ ≤ ‖Sw A X ξ χ.primitiveCharacter‖ + E := by rw [hSw] at hd ⊢; linarith
  -- assemble
  have hcard : (Finset.univ : Finset (DirichletCharacter ℂ q)).card = q.totient := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
    exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
  have hM2 : ‖Mx‖ ^ 2 ≤ 2 * ∑ χ : DirichletCharacter ℂ q, ‖Sw A X ξ χ.primitiveCharacter‖ ^ 2 +
      2 * q.totient * E ^ 2 := by
    refine h2.trans ?_
    have : ∀ χ : DirichletCharacter ℂ q, ‖∑ n ∈ s', c n * χ n‖ ^ 2 ≤
        2 * ‖Sw A X ξ χ.primitiveCharacter‖ ^ 2 + 2 * E ^ 2 := by
      intro χ
      have := h3 χ
      have h0 := norm_nonneg (∑ n ∈ s', c n * χ n)
      have : ‖∑ n ∈ s', c n * χ n‖ ^ 2 ≤ (‖Sw A X ξ χ.primitiveCharacter‖ + E) ^ 2 :=
        pow_le_pow_left₀ h0 this 2
      linarith [sq_add_le_two (x := ‖Sw A X ξ χ.primitiveCharacter‖) (y := E)]
    refine (Finset.sum_le_sum fun χ _ => this χ).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, hcard, nsmul_eq_mul]
    ring
  have hPM : ‖Pw A X (ξ + (a : ℝ) / q)‖ ≤ ‖Mx‖ + E := by
    rw [hP]
    calc ‖∑ n ∈ s, c n * ψ n‖ = ‖Mx + (∑ n ∈ s, c n * ψ n - Mx)‖ := by ring_nf
      _ ≤ ‖Mx‖ + ‖∑ n ∈ s, c n * ψ n - Mx‖ := norm_add_le _ _
      _ ≤ ‖Mx‖ + E := by linarith
  have hP2 : ‖Pw A X (ξ + (a : ℝ) / q)‖ ^ 2 ≤ (‖Mx‖ + E) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hPM 2
  nlinarith [sq_add_le_two (x := ‖Mx‖) (y := E)]

lemma int_two_add (f g : ℝ → ℝ) (s : Set ℝ) (hf : IntegrableOn f s) (hg : IntegrableOn g s) :
    ∫ x in s, (2 * f x + 2 * g x) = 2 * (∫ x in s, f x) + 2 * (∫ x in s, g x) := by
  rw [integral_add (hf.const_mul 2) (hg.const_mul 2), integral_const_mul, integral_const_mul]

/-- `ω(q) ≤ q`. -/
lemma card_primeFactors_le (q : ℕ) : q.primeFactors.card ≤ q := by
  refine le_trans (Finset.card_le_card ?_) (Nat.card_divisors_le_self q)
  intro p hp
  rw [Nat.mem_primeFactors] at hp
  exact Nat.mem_divisors.mpr ⟨hp.2.1, hp.2.2⟩

/-- **`eq:case1-char` (v7.1 l.204–215), proved.** -/
theorem charReduction : CharReduction := by
  intro A hA δ hδ
  have hB := expB_pos (by linarith : (0 : ℝ) ≤ A)
  obtain ⟨K1, hK10, hK1⟩ := log_rpow_le (3 * expB A + 2 + A) 1 (by linarith) one_pos
  obtain ⟨K2, hK20, hK2⟩ := log_rpow_le (2 + A) 1 (by linarith) one_pos
  refine ⟨24 + 48 * K1 + 16 * K2, ?_⟩
  intro X V t q _ a lam hX hV1 hV2 hCA hfar
  have hq1 : 1 ≤ q := hCA.1
  have hF : FarRegime A δ X V q lam := ⟨hX, hV1, hV2, hq1, hCA.2.1, hCA.2.2.2.2, hfar⟩
  obtain ⟨hL1, hVpos, -, -, -, -⟩ := far_facts hA hF
  have hXpos : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  set L := Real.log X with hLdef
  have hLpos : 0 < L := by linarith
  have hV1' : 1 ≤ V := le_trans (Real.one_le_rpow hX1 hδ.le) hV1
  set X₁ := X1 A X with hX₁
  have hX₁pos : 0 < X₁ := X1_pos hX
  -- the decomposition `S = S_w + S_bd`
  set Bf : ℝ → ℂ := fun α => ∑ n ∈ win X,
    ((vM n * (1 - DigitSums.H4P.HL.C.cutoffW X X₁ n) : ℝ) : ℂ) * e (n * α) with hBf
  have hdec : ∀ α, S X α = Pw A X α + Bf α := by
    intro α
    simp only [S, Pw, hBf, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro n _
    simp only [wc, hX₁]; push_cast; ring
  have hcontB : Continuous (fun α => ‖Bf α‖ ^ 2) := by
    have : Continuous Bf := continuous_finsetSum _ (fun n _ =>
      continuous_const.mul (continuous_e'.comp (continuous_const.mul continuous_id)))
    exact this.norm.pow 2
  have hcontP : Continuous (fun α => ‖Pw A X α‖ ^ 2) := (continuous_Pw A X).norm.pow 2
  -- step 1: `∫_J |S|² ≤ 2 ∫_J |S_w|² + 2 ∫_J |S_bd|²`
  have hstep1 : ∫ α in Icc t (t + 1 / V), ‖S X α‖ ^ 2 ≤
      2 * (∫ α in Icc t (t + 1 / V), ‖Pw A X α‖ ^ 2) +
        2 * (∫ α in Icc t (t + 1 / V), ‖Bf α‖ ^ 2) := by
    have heq := int_two_add (fun α => ‖Pw A X α‖ ^ 2) (fun α => ‖Bf α‖ ^ 2) (Icc t (t + 1 / V))
      hcontP.integrableOn_Icc hcontB.integrableOn_Icc
    rw [← heq]
    apply setIntegral_mono ((H4P.HL.C2.L2.continuous_normSq_S X).integrableOn_Icc)
      (((hcontP.const_mul 2).add (hcontB.const_mul 2)).integrableOn_Icc)
    intro α
    show ‖S X α‖ ^ 2 ≤ 2 * ‖Pw A X α‖ ^ 2 + 2 * ‖Bf α‖ ^ 2
    rw [hdec α]
    have := norm_add_le (Pw A X α) (Bf α)
    have h0 := norm_nonneg (Pw A X α + Bf α)
    have : ‖Pw A X α + Bf α‖ ^ 2 ≤ (‖Pw A X α‖ + ‖Bf α‖) ^ 2 := pow_le_pow_left₀ h0 this 2
    linarith [sq_add_le_two (x := ‖Pw A X α‖) (y := ‖Bf α‖)]
  -- the boundary piece (G3)
  have hbd : ∫ α in Icc t (t + 1 / V), ‖Bf α‖ ^ 2 ≤ (2 * X₁ + 2) * Real.log (2 * X) ^ 2 :=
    DigitSums.H4P.HL.C.boundary_piece_smooth X X₁ hX1 hX₁pos V hV1' t
  -- translation `α = a/q + ξ`
  have hcen : t + 1 / (2 * V) = (a : ℝ) / q + lam := hCA.2.2.2.1
  have hhalf : 1 / V = 1 / (2 * V) + 1 / (2 * V) := by field_simp; ring
  have e1 : t = lam - 1 / (2 * V) + (a : ℝ) / q := by linarith
  have e2 : t + 1 / V = lam + 1 / (2 * V) + (a : ℝ) / q := by linarith
  have hw : lam - 1 / (2 * V) ≤ lam + 1 / (2 * V) := by
    have : 0 < 1 / (2 * V) := by positivity
    linarith
  have htr : ∫ α in Icc t (t + 1 / V), ‖Pw A X α‖ ^ 2 =
      ∫ ξ in Win lam V, ‖Pw A X (ξ + (a : ℝ) / q)‖ ^ 2 := by
    unfold Win
    rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hw, e2, e1,
      ← intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_comp_add_right (fun α => ‖Pw A X α‖ ^ 2) ((a : ℝ) / q)]
  -- step 2: the pointwise bound (G4), integrated over the window
  set E : ℝ := (q.primeFactors.card : ℝ) * Real.log (⌊2 * X⌋₊ : ℕ) with hE
  set Kc : ℝ := (4 * q.totient + 2) * E ^ 2 with hKc
  set Sig := ∑ χ : DirichletCharacter ℂ q, ∫ ξ in Win lam V, ‖Sw A X ξ χ.primitiveCharacter‖ ^ 2
    with hSig
  have hKc0 : 0 ≤ Kc := by positivity
  have hcontSw : ∀ χ : DirichletCharacter ℂ q,
      Continuous (fun ξ => ‖Sw A X ξ χ.primitiveCharacter‖ ^ 2) :=
    fun χ => (continuous_Sw A X χ.primitiveCharacter).norm.pow 2
  have hvol : volume.real (Win lam V) = 1 / V := by
    unfold Win; rw [Real.volume_real_Icc]
    rw [max_eq_left (by linarith)]; linarith
  have hstep2 : ∫ ξ in Win lam V, ‖Pw A X (ξ + (a : ℝ) / q)‖ ^ 2 ≤ 4 * Sig + Kc := by
    have hcP : Continuous (fun ξ => ‖Pw A X (ξ + (a : ℝ) / q)‖ ^ 2) :=
      hcontP.comp (continuous_id.add continuous_const)
    have hcR : Continuous (fun ξ => 4 * ∑ χ : DirichletCharacter ℂ q,
        ‖Sw A X ξ χ.primitiveCharacter‖ ^ 2 + Kc) :=
      (continuous_const.mul (continuous_finsetSum _ (fun χ _ => hcontSw χ))).add continuous_const
    have hWin : Win lam V = Icc (lam - 1 / (2 * V)) (lam + 1 / (2 * V)) := rfl
    have hIS : IntegrableOn (fun ξ => 4 * ∑ χ : DirichletCharacter ℂ q,
        ‖Sw A X ξ χ.primitiveCharacter‖ ^ 2) (Win lam V) := by
      rw [hWin]
      exact (continuous_const.mul (continuous_finsetSum _ (fun χ _ => hcontSw χ))).integrableOn_Icc
    have hIK : IntegrableOn (fun _ : ℝ => Kc) (Win lam V) := by
      rw [hWin]; exact continuous_const.integrableOn_Icc
    have hIχ : ∀ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)),
        Integrable (fun ξ => ‖Sw A X ξ χ.primitiveCharacter‖ ^ 2) (volume.restrict (Win lam V)) := by
      intro χ _; rw [hWin]; exact (hcontSw χ).integrableOn_Icc
    refine (setIntegral_mono (by rw [hWin]; exact hcP.integrableOn_Icc) (by rw [hWin]; exact hcR.integrableOn_Icc)
      (fun ξ => charRed_pointwise q a hCA.2.2.1 A X hX ξ)).trans ?_
    rw [integral_add hIS hIK, integral_const_mul, integral_finsetSum _ hIχ, setIntegral_const,
      smul_eq_mul, hvol]
    have : 1 / V * Kc ≤ Kc := by
      apply mul_le_of_le_one_left hKc0; rw [div_le_one (by linarith)]; exact hV1'
    linarith
  -- step 3: the error terms are `≪ X L^{-A}`
  have hLA : 0 ≤ L ^ (-A) := Real.rpow_nonneg hLpos.le _
  have hXrpow : X ^ (1 : ℝ) = X := Real.rpow_one X
  have hlog2X : Real.log (2 * X) ≤ 2 * L := by
    rw [Real.log_mul (by norm_num) hXpos.ne']
    have : Real.log 2 ≤ L := Real.log_le_log (by norm_num) hX
    linarith
  have hlog2X0 : 0 ≤ Real.log (2 * X) := Real.log_nonneg (by linarith)
  have hqR : (q : ℝ) ≤ L ^ expB A := hCA.2.1
  have hq1R : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hE : E ≤ (q : ℝ) * (2 * L) := by
    have hN1 : (1 : ℝ) ≤ (⌊2 * X⌋₊ : ℕ) := by
      exact_mod_cast (Nat.le_floor (by push_cast; linarith) : 1 ≤ ⌊2 * X⌋₊)
    have hlogN : Real.log (⌊2 * X⌋₊ : ℕ) ≤ 2 * L :=
      (Real.log_le_log (by linarith) (Nat.floor_le (by linarith))).trans hlog2X
    have hω : (q.primeFactors.card : ℝ) ≤ q := by exact_mod_cast card_primeFactors_le q
    exact mul_le_mul hω hlogN (Real.log_nonneg hN1) (by linarith)
  have hE0 : 0 ≤ E := mul_nonneg (by positivity)
    (Real.log_nonneg (by exact_mod_cast (Nat.le_floor (by push_cast; linarith) : 1 ≤ ⌊2 * X⌋₊)))
  have hφ : (q.totient : ℝ) ≤ q := by exact_mod_cast Nat.totient_le q
  have hKcb : Kc ≤ 24 * K1 * (X * L ^ (-A)) := by
    have h1 : Kc ≤ 6 * q * ((q : ℝ) * (2 * L)) ^ 2 := by
      rw [hKc]
      apply mul_le_mul (by linarith) (pow_le_pow_left₀ hE0 hE 2) (by positivity) (by positivity)
    have h2 : 6 * (q : ℝ) * ((q : ℝ) * (2 * L)) ^ 2 = 24 * ((q : ℝ) ^ 3 * L ^ (2 : ℝ)) := by
      rw [show L ^ (2 : ℝ) = L ^ (2 : ℕ) by exact_mod_cast Real.rpow_natCast L 2]; ring
    have h3 : (q : ℝ) ^ 3 ≤ L ^ (3 * expB A) := by
      calc (q : ℝ) ^ 3 ≤ (L ^ expB A) ^ 3 := pow_le_pow_left₀ (by linarith) hqR 3
        _ = L ^ (3 * expB A) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]; congr 1; push_cast; ring
    have h4 : L ^ (3 * expB A) * L ^ (2 : ℝ) ≤ K1 * X * L ^ (-A) := by
      rw [← Real.rpow_add hLpos]
      have := absorb (A := A) hLpos (hK1 X hX1)
      rw [hXrpow] at this; exact this
    calc Kc ≤ 6 * q * ((q : ℝ) * (2 * L)) ^ 2 := h1
      _ = 24 * ((q : ℝ) ^ 3 * L ^ (2 : ℝ)) := h2
      _ ≤ 24 * (L ^ (3 * expB A) * L ^ (2 : ℝ)) := by
          gcongr
      _ ≤ 24 * (K1 * X * L ^ (-A)) := by linarith
      _ = 24 * K1 * (X * L ^ (-A)) := by ring
  have hbdb : (2 * X₁ + 2) * Real.log (2 * X) ^ 2 ≤ (8 + 8 * K2) * (X * L ^ (-A)) := by
    have h1 : (2 * X₁ + 2) * Real.log (2 * X) ^ 2 ≤ (2 * X₁ + 2) * (4 * L ^ (2 : ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      rw [show L ^ (2 : ℝ) = L ^ (2 : ℕ) by exact_mod_cast Real.rpow_natCast L 2]
      nlinarith
    have h2 : X₁ * L ^ (2 : ℝ) ≤ X * L ^ (-A) := by
      rw [hX₁, X1, mul_assoc, ← Real.rpow_add hLpos]
      apply mul_le_mul_of_nonneg_left _ hXpos.le
      exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
    have h3 : L ^ (2 : ℝ) ≤ K2 * X * L ^ (-A) := by
      have := absorb (A := A) hLpos (hK2 X hX1)
      rw [hXrpow] at this; exact this
    have hexp : (2 * X₁ + 2) * (4 * L ^ (2 : ℝ)) = 8 * (X₁ * L ^ (2 : ℝ)) + 8 * L ^ (2 : ℝ) := by
      ring
    linarith
  -- conclusion
  have hSig0 : 0 ≤ Sig := Finset.sum_nonneg (fun χ _ => setIntegral_nonneg_of_ae_restrict
    (Filter.Eventually.of_forall fun _ => sq_nonneg _))
  have hqφ : 1 ≤ (q : ℝ) / (q.totient : ℝ) := by
    have hφ0 : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr (by omega)
    rw [le_div_iff₀ hφ0]; linarith
  have hfirst : 8 * Sig ≤ (24 + 48 * K1 + 16 * K2) * ((q : ℝ) / (q.totient : ℝ) * Sig) := by
    have : Sig ≤ (q : ℝ) / (q.totient : ℝ) * Sig := le_mul_of_one_le_left hSig0 hqφ
    have hC : (8 : ℝ) ≤ 24 + 48 * K1 + 16 * K2 := by linarith
    calc 8 * Sig ≤ (24 + 48 * K1 + 16 * K2) * Sig := mul_le_mul_of_nonneg_right hC hSig0
      _ ≤ (24 + 48 * K1 + 16 * K2) * ((q : ℝ) / (q.totient : ℝ) * Sig) :=
          mul_le_mul_of_nonneg_left this (by linarith)
  have hXL : 0 ≤ X * L ^ (-A) := mul_nonneg hXpos.le hLA
  have hmid : (48 * K1 + 16 + 16 * K2) * (X * L ^ (-A)) ≤
      (24 + 48 * K1 + 16 * K2) * X * L ^ (-A) := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (by linarith) hXL
  rw [htr] at hstep1
  calc ∫ α in Icc t (t + 1 / V), ‖S X α‖ ^ 2
      ≤ 2 * (4 * Sig + Kc) + 2 * ((2 * X₁ + 2) * Real.log (2 * X) ^ 2) := by linarith
    _ ≤ 8 * Sig + (48 * K1 + 16 + 16 * K2) * (X * L ^ (-A)) := by linarith
    _ ≤ (24 + 48 * K1 + 16 * K2) * ((q : ℝ) / (q.totient : ℝ) * Sig) +
          (24 + 48 * K1 + 16 * K2) * X * L ^ (-A) := by linarith

/-- **Case 1 from the per-character bound alone** (`eq:case1-char` is now proved). -/
theorem case1_of_perChar (hPC : PerCharBound) : C3.Case1 :=
  case1_of_charRed_perChar charReduction hPC

/-- **Case 1 of `lem:grh-L2` (v7.1 l.200–257)** from GRH ([Alp26]), the local zero count
`Inputs.RvM_LocalCount` (Davenport, Ch. 16) and the remaining open nodes G5, G6, G7, G9. -/
theorem case1_of_grh_nodes (hGRH : Inputs.DirichletGRH) (hR : Inputs.RvM_LocalCount)
    (h5 : G5_ExplicitFormula) (h6 : G6_NonStationary) (h7 : G7_StationaryPhase)
    (h9 : G9_MainL2) : C3.Case1 :=
  case1_of_grh hGRH charReduction h5 h6 h7 (g8_statCount hR) h9

end H4P.HL.D.Case1

#print axioms H4P.HL.D.Case1.charRed_pointwise
#print axioms H4P.HL.D.Case1.charReduction
#print axioms H4P.HL.D.Case1.case1_of_perChar
#print axioms H4P.HL.D.Case1.case1_of_grh_nodes
