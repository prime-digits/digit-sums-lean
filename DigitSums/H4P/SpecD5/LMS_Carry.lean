import DigitSums.H4P.SpecD5.LMS_Gallagher
import DigitSums.H4P.HL.UR.CubeBox.IntMCQD2_Q12275

/-!
# H4P.SpecD5.LMS_Carry — Step 1 (carries) of `app:lms` (Paper 4 v8, l.1309–1314)

Plan: `d1220-docs/p4v8/LMS-PLAN.md`, node **N3.1**.

* `windowSq_le_trunc` (PROVED): for every `L`, with `Q = b^L`, `N' = ⌊4X⌋+1+U`,
  `I(θ) ≤ Ĩ_L(θ) + ⌊N'/Q⌋ · U · (U log 4X)²`, where `Ĩ_L` uses the truncated character
  `g_L(n) = e(γ s_b(n mod Q))`. A window `(m-U, m]` with `m mod Q ≥ U` (or `m < Q`) has constant
  `⌊n/Q⌋`, so `|W_U[a^θ](m)| = |W_U[ã^θ](m)|`; the other windows number `≤ ⌊N'/Q⌋ U` and are
  bounded trivially by `U log 4X`. The paper uses Brun–Titchmarsh [HR74] here; the trivial bound
  only loses `log² X` and needs no literature input.
* `TruncWindowNode` (OPEN): the bound `Ĩ_L(θ) ≪ X U² X^{-δ}` for some `L` with `b^L ≥ U X^δ`
  (paper Steps 2–5, with `Q ≥ U X^{ε₁}`).
* `window_of_trunc : TruncWindowNode → WindowNode` (PROVED), hence
  `lms_all_scales_of_trunc : TruncWindowNode → Spec_thm_lms_all_scales`.

Numerical falsification: `d1220-scripts/lms_nodes_check.py` ("N3.1 exact form").
-/

open Finset

namespace H4P.SpecD5.LMS

open H4P.SpecHL H4P.SpecD5

/-- Digit split `s_b(n) = s_b(n mod b^L) + s_b(⌊n/b^L⌋)` (tree: `Q12275.sb_split_pow`). -/
lemma sb_nat_split (b : ℕ) (hb : 2 ≤ b) (L n : ℕ) :
    sb b (n : ℤ) = sb b ((n % b ^ L : ℕ) : ℤ) + sb b ((n / b ^ L : ℕ) : ℤ) := by
  have h := H4P.HL.UR.DC.IntMCQD2.Q12275.sb_split_pow b hb L n
  simp only [H4P.HL.UR.DC.IntMCQD2.Q12275.sb, Int.natAbs_natCast] at h
  simp only [sb, Int.toNat_natCast]
  exact h

/-- `ã^θ_n = Λ(n) e(γ s_b(n mod b^L)) e(nθ)`. -/
noncomputable def coefT (b : ℕ) (γ : ℝ) (L : ℕ) (θ : ℝ) (n : ℕ) : ℂ :=
  (vM n : ℂ) * e (γ * (sb b ((n % b ^ L : ℕ) : ℤ) : ℝ)) * e (n * θ)

/-- `Ĩ_L(θ) = ‖W_U[ã^θ]‖²`. -/
noncomputable def windowSqT (b : ℕ) (γ X : ℝ) (U L : ℕ) (θ : ℝ) : ℝ :=
  ∑ m ∈ range (⌊4 * X⌋₊ + 1 + U), ‖H4P.HL.D.G10.Gw (lmsSet X) (coefT b γ L θ) U m‖ ^ 2

/-- On a window without a multiple of `Q` (i.e. `m < Q` or `m mod Q ≥ U`), `⌊n/Q⌋ = ⌊m/Q⌋`. -/
lemma div_eq_of_good (Q U m n : ℕ) (hQ : 0 < Q) (hgood : ¬ (0 < m / Q ∧ m % Q < U))
    (hnm : n ≤ m) (hmn : m < n + U) : n / Q = m / Q := by
  refine le_antisymm (Nat.div_le_div_right hnm) ?_
  by_cases h0 : m / Q = 0
  · rw [h0]; exact Nat.zero_le _
  · have hU : U ≤ m % Q := by
      by_contra h; exact hgood ⟨Nat.pos_of_ne_zero h0, by omega⟩
    rw [Nat.le_div_iff_mul_le hQ]
    have := Nat.div_add_mod m Q
    have : Q * (m / Q) = m / Q * Q := mul_comm _ _
    omega

lemma Gw_good (b : ℕ) (hb : 2 ≤ b) (γ X θ : ℝ) (U L m : ℕ)
    (hgood : ¬ (0 < m / b ^ L ∧ m % b ^ L < U)) :
    H4P.HL.D.G10.Gw (lmsSet X) (coefθ (chiDig b γ) θ) U m =
      e (γ * (sb b ((m / b ^ L : ℕ) : ℤ) : ℝ)) *
        H4P.HL.D.G10.Gw (lmsSet X) (coefT b γ L θ) U m := by
  have hQ : 0 < b ^ L := pow_pos (by omega) L
  unfold H4P.HL.D.G10.Gw
  rw [mul_sum]
  refine sum_congr rfl (fun n hn => ?_)
  obtain ⟨-, hnm, hmn⟩ := mem_filter.mp hn
  have hdiv := div_eq_of_good (b ^ L) U m n hQ hgood hnm hmn
  unfold coefθ coefT chiDig
  rw [sb_nat_split b hb L n, hdiv]
  push_cast
  rw [mul_add, DigitSums.H4P.HL.C.e_add]
  ring

lemma norm_Gw_bad (b : ℕ) (γ X θ : ℝ) (hX : 1 ≤ X) (U m : ℕ) :
    ‖H4P.HL.D.G10.Gw (lmsSet X) (coefθ (chiDig b γ) θ) U m‖ ≤ U * Real.log (4 * X) := by
  unfold H4P.HL.D.G10.Gw
  set F := (lmsSet X).filter (fun n => n ≤ m ∧ m < n + U)
  have hcard : F.card ≤ U := by
    have hsub : F ⊆ Ioc (m - U) m := by
      intro n hn
      obtain ⟨hn1, hnm, hmn⟩ := mem_filter.mp hn
      have : 1 ≤ n := by have := (mem_Ioc.mp hn1).1; omega
      exact mem_Ioc.mpr ⟨by omega, hnm⟩
    calc F.card ≤ (Ioc (m - U) m).card := card_le_card hsub
      _ = m - (m - U) := Nat.card_Ioc _ _
      _ ≤ U := by omega
  have hterm : ∀ n ∈ F, ‖coefθ (chiDig b γ) θ n‖ ≤ Real.log (4 * X) := by
    intro n hn
    obtain ⟨hn1, -, -⟩ := mem_filter.mp hn
    have hn1' := mem_Ioc.mp hn1
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hn4 : (n : ℝ) ≤ 4 * X :=
      le_trans (by exact_mod_cast hn1'.2) (Nat.floor_le (by positivity))
    have hv : 0 ≤ vM n := ArithmeticFunction.vonMangoldt_nonneg
    unfold coefθ chiDig
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hv, norm_e, norm_e,
      mul_one, mul_one]
    exact ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log hnpos hn4)
  calc ‖∑ n ∈ F, coefθ (chiDig b γ) θ n‖ ≤ ∑ n ∈ F, ‖coefθ (chiDig b γ) θ n‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ F, Real.log (4 * X) := sum_le_sum hterm
    _ = F.card * Real.log (4 * X) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ U * Real.log (4 * X) := by
        have : 0 ≤ Real.log (4 * X) := Real.log_nonneg (by linarith)
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) this

lemma card_bad (Q U N : ℕ) :
    ((range N).filter (fun m => 0 < m / Q ∧ m % Q < U)).card ≤ N / Q * U := by
  have hsub : (range N).filter (fun m => 0 < m / Q ∧ m % Q < U) ⊆
      (Icc 1 (N / Q) ×ˢ range U).image (fun p => p.1 * Q + p.2) := by
    intro m hm
    obtain ⟨hmN, h1, h2⟩ := mem_filter.mp hm
    refine mem_image.mpr ⟨(m / Q, m % Q), ?_, ?_⟩
    · refine mem_product.mpr ⟨mem_Icc.mpr ⟨h1, Nat.div_le_div_right ?_⟩, mem_range.mpr h2⟩
      exact (mem_range.mp hmN).le
    · simp only; rw [mul_comm]; exact Nat.div_add_mod m Q
  calc _ ≤ ((Icc 1 (N / Q) ×ˢ range U).image (fun p => p.1 * Q + p.2)).card := card_le_card hsub
    _ ≤ (Icc 1 (N / Q) ×ˢ range U).card := card_image_le
    _ = N / Q * U := by rw [card_product, Nat.card_Icc, card_range]; congr 1

/-- **N3.1 (Step 1, carries).** For `X ≥ 1` and every `U, L`:
`I(θ) ≤ Ĩ_L(θ) + ⌊(⌊4X⌋+1+U)/b^L⌋ · U · (U log 4X)²`. -/
theorem windowSq_le_trunc (b : ℕ) (hb : 2 ≤ b) (γ X : ℝ) (hX : 1 ≤ X) (U L : ℕ) (θ : ℝ) :
    windowSq (chiDig b γ) X U θ ≤ windowSqT b γ X U L θ +
      (((⌊4 * X⌋₊ + 1 + U) / b ^ L : ℕ) : ℝ) * U * (U * Real.log (4 * X)) ^ 2 := by
  have hQ : 0 < b ^ L := pow_pos (by omega) L
  set N := ⌊4 * X⌋₊ + 1 + U
  set P : ℕ → Prop := fun m => 0 < m / b ^ L ∧ m % b ^ L < U
  have hlog : 0 ≤ U * Real.log (4 * X) :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by linarith))
  unfold windowSq
  rw [← sum_filter_add_sum_filter_not (range N) P]
  have hgoodsum : ∑ m ∈ (range N).filter (fun m => ¬ P m),
      ‖H4P.HL.D.G10.Gw (lmsSet X) (coefθ (chiDig b γ) θ) U m‖ ^ 2 ≤ windowSqT b γ X U L θ := by
    unfold windowSqT
    calc _ = ∑ m ∈ (range N).filter (fun m => ¬ P m),
          ‖H4P.HL.D.G10.Gw (lmsSet X) (coefT b γ L θ) U m‖ ^ 2 := by
          refine sum_congr rfl (fun m hm => ?_)
          rw [Gw_good b hb γ X θ U L m (mem_filter.mp hm).2, norm_mul, norm_e, one_mul]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
  have hbadsum : ∑ m ∈ (range N).filter P,
      ‖H4P.HL.D.G10.Gw (lmsSet X) (coefθ (chiDig b γ) θ) U m‖ ^ 2 ≤
        ((N / b ^ L : ℕ) : ℝ) * U * (U * Real.log (4 * X)) ^ 2 := by
    calc _ ≤ ∑ _m ∈ (range N).filter P, (U * Real.log (4 * X)) ^ 2 :=
          sum_le_sum (fun m _ => pow_le_pow_left₀ (norm_nonneg _)
            (norm_Gw_bad b γ X θ hX U m) 2)
      _ = ((range N).filter P).card * (U * Real.log (4 * X)) ^ 2 := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ ((N / b ^ L * U : ℕ) : ℝ) * (U * Real.log (4 * X)) ^ 2 := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast card_bad (b ^ L) U N
      _ = _ := by push_cast; ring
  linarith

/-! ### The truncated window node and the reduction -/

/-- **N3' (OPEN).** Steps 2–5 of `app:lms`: for some `L` with `b^L ≥ U X^δ`, the truncated window
sum satisfies `Ĩ_L(θ) ≤ C X U² X^{-δ}` (`U = ⌊V/6⌋`, all large `X`, all `V ∈ [X^{β₀}, X]`, `θ`). -/
def TruncWindowNode : Prop :=
  ∀ (b : ℕ) (γ : ℝ), 2 ≤ b → CertifiedPhase b γ → Lit_Alp26_GRH →
    ∀ β₀ : ℝ, 0 < β₀ → β₀ ≤ 1 → ∃ δ : ℝ, 0 < δ ∧ ∃ C X₀ : ℝ,
      ∀ X : ℝ, X₀ ≤ X → ∀ V : ℝ, X ^ β₀ ≤ V → V ≤ X → ∀ θ : ℝ, ∃ L : ℕ,
        (⌊V / 6⌋₊ : ℝ) * X ^ δ ≤ (b : ℝ) ^ L ∧
        windowSqT b γ X ⌊V / 6⌋₊ L θ ≤ C * X * (⌊V / 6⌋₊ : ℝ) ^ 2 * X ^ (-δ)

/-- `log² (4X) ≤ (256/δ²) X^{δ/2}` for `X ≥ 1`, `0 < δ ≤ 1`. -/
lemma log_sq_le (X δ : ℝ) (hX : 1 ≤ X) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    Real.log (4 * X) ^ 2 ≤ 256 / δ ^ 2 * X ^ (δ / 2) := by
  have hX0 : 0 < X := by linarith
  have hl0 : 0 ≤ Real.log (4 * X) := Real.log_nonneg (by linarith)
  have h1 : Real.log (4 * X) ≤ (4 * X) ^ (δ / 4) / (δ / 4) :=
    Real.log_le_rpow_div (by positivity) (by positivity)
  have h4 : (4 : ℝ) ^ (δ / 4) ≤ 4 := by
    calc (4 : ℝ) ^ (δ / 4) ≤ 4 ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 4 := Real.rpow_one 4
  have h2 : Real.log (4 * X) ≤ 16 / δ * X ^ (δ / 4) := by
    refine h1.trans ?_
    rw [Real.mul_rpow (by norm_num) hX0.le]
    have hxp : 0 ≤ X ^ (δ / 4) := by positivity
    calc 4 ^ (δ / 4) * X ^ (δ / 4) / (δ / 4) ≤ 4 * X ^ (δ / 4) / (δ / 4) := by gcongr
      _ = 16 / δ * X ^ (δ / 4) := by field_simp; ring
  calc Real.log (4 * X) ^ 2 ≤ (16 / δ * X ^ (δ / 4)) ^ 2 := pow_le_pow_left₀ hl0 h2 2
    _ = 256 / δ ^ 2 * (X ^ (δ / 4)) ^ 2 := by ring
    _ = 256 / δ ^ 2 * X ^ (δ / 2) := by
        have : (X ^ (δ / 4)) ^ 2 = X ^ (δ / 2) := by
          rw [← Real.rpow_mul_natCast hX0.le]; ring_nf
        rw [this]

/-- **Reduction.** `TruncWindowNode → WindowNode`. -/
theorem window_of_trunc (hT : TruncWindowNode) : WindowNode := by
  intro b γ hb hcert hGRH β₀ hβ₀ hβ₁
  obtain ⟨δ, hδ, C, X₀, hT'⟩ := hT b γ hb hcert hGRH β₀ hβ₀ hβ₁
  set δ' := min δ 1
  have hδ' : 0 < δ' := lt_min hδ one_pos
  have hδ'1 : δ' ≤ 1 := min_le_right _ _
  have hδ'δ : δ' ≤ δ := min_le_left _ _
  set C' := max C 0
  refine ⟨δ' / 2, by positivity, C' + 1536 / δ' ^ 2, max X₀ 1, ?_⟩
  intro X hX V hV1 hV2 θ
  have hX1 : 1 ≤ X := le_trans (le_max_right _ _) hX
  have hX0 : 0 < X := by linarith
  set U := ⌊V / 6⌋₊
  obtain ⟨L, hQ, hw⟩ := hT' X (le_trans (le_max_left _ _) hX) V hV1 hV2 θ
  have hVpos : 0 < V := lt_of_lt_of_le (by positivity) hV1
  have hUX : (U : ℝ) ≤ X := by
    have : (U : ℝ) ≤ V / 6 := Nat.floor_le (by positivity)
    linarith
  have hU0 : (0 : ℝ) ≤ U := Nat.cast_nonneg _
  have hXd : 0 < X ^ δ' := by positivity
  have hXδ : X ^ δ' ≤ X ^ δ := Real.rpow_le_rpow_of_exponent_le hX1 hδ'δ
  -- main part
  have hmain : windowSqT b γ X U L θ ≤ C' * X * (U : ℝ) ^ 2 * X ^ (-(δ' / 2)) := by
    refine hw.trans ?_
    have hp : X ^ (-δ) ≤ X ^ (-(δ' / 2)) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
    have : 0 ≤ X * (U : ℝ) ^ 2 := by positivity
    calc C * X * (U : ℝ) ^ 2 * X ^ (-δ) ≤ C' * X * (U : ℝ) ^ 2 * X ^ (-δ) := by
          have := mul_le_mul_of_nonneg_right (le_max_left C 0)
            (mul_nonneg this (Real.rpow_nonneg hX0.le (-δ)))
          linarith
      _ ≤ C' * X * (U : ℝ) ^ 2 * X ^ (-(δ' / 2)) := by
          have : 0 ≤ C' * X * (U : ℝ) ^ 2 := by positivity
          exact mul_le_mul_of_nonneg_left hp this
  -- bad windows
  have hQpos : 0 < (b : ℝ) ^ L := by have : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
                                     positivity
  have hK : (((⌊4 * X⌋₊ + 1 + U) / b ^ L : ℕ) : ℝ) * U ≤ 6 * X * X ^ (-δ') := by
    have hnum : ((⌊4 * X⌋₊ + 1 + U : ℕ) : ℝ) ≤ 6 * X := by
      push_cast
      have : (⌊4 * X⌋₊ : ℝ) ≤ 4 * X := Nat.floor_le (by positivity)
      linarith
    have hdiv : (((⌊4 * X⌋₊ + 1 + U) / b ^ L : ℕ) : ℝ) ≤ 6 * X / (b : ℝ) ^ L := by
      calc (((⌊4 * X⌋₊ + 1 + U) / b ^ L : ℕ) : ℝ) ≤
            ((⌊4 * X⌋₊ + 1 + U : ℕ) : ℝ) / ((b ^ L : ℕ) : ℝ) := Nat.cast_div_le
        _ ≤ 6 * X / (b : ℝ) ^ L := by
            rw [Nat.cast_pow]; exact div_le_div_of_nonneg_right hnum hQpos.le
    rcases eq_or_lt_of_le hU0 with hU | hU
    · rw [← hU, mul_zero]; positivity
    calc (((⌊4 * X⌋₊ + 1 + U) / b ^ L : ℕ) : ℝ) * U ≤ 6 * X / (b : ℝ) ^ L * U :=
          mul_le_mul_of_nonneg_right hdiv hU0
      _ ≤ 6 * X / ((U : ℝ) * X ^ δ') * U := by
          gcongr; exact (mul_le_mul_of_nonneg_left hXδ hU0).trans hQ
      _ = 6 * X * X ^ (-δ') := by rw [Real.rpow_neg hX0.le]; field_simp
  have hlog := log_sq_le X δ' hX1 hδ' hδ'1
  have hbad : (((⌊4 * X⌋₊ + 1 + U) / b ^ L : ℕ) : ℝ) * U * (U * Real.log (4 * X)) ^ 2 ≤
      1536 / δ' ^ 2 * X * (U : ℝ) ^ 2 * X ^ (-(δ' / 2)) := by
    have hl2 : 0 ≤ Real.log (4 * X) ^ 2 := sq_nonneg _
    calc (((⌊4 * X⌋₊ + 1 + U) / b ^ L : ℕ) : ℝ) * U * (U * Real.log (4 * X)) ^ 2
        = ((((⌊4 * X⌋₊ + 1 + U) / b ^ L : ℕ) : ℝ) * U) * (U : ℝ) ^ 2 *
            Real.log (4 * X) ^ 2 := by ring
      _ ≤ (6 * X * X ^ (-δ')) * (U : ℝ) ^ 2 * (256 / δ' ^ 2 * X ^ (δ' / 2)) := by
          gcongr
      _ = 1536 / δ' ^ 2 * X * (U : ℝ) ^ 2 * (X ^ (-δ') * X ^ (δ' / 2)) := by ring
      _ = 1536 / δ' ^ 2 * X * (U : ℝ) ^ 2 * X ^ (-(δ' / 2)) := by
          rw [← Real.rpow_add hX0]; congr 2; ring
  have hcarry := windowSq_le_trunc b hb γ X hX1 U L θ
  calc windowSq (chiDig b γ) X U θ ≤ _ := hcarry
    _ ≤ C' * X * (U : ℝ) ^ 2 * X ^ (-(δ' / 2)) +
        1536 / δ' ^ 2 * X * (U : ℝ) ^ 2 * X ^ (-(δ' / 2)) := add_le_add hmain hbad
    _ = (C' + 1536 / δ' ^ 2) * X * (U : ℝ) ^ 2 * X ^ (-(δ' / 2)) := by ring

/-- **Reduction to Steps 2–5.** `TruncWindowNode → Spec_thm_lms_all_scales`. -/
theorem lms_all_scales_of_trunc (hT : TruncWindowNode) : Spec_thm_lms_all_scales :=
  lms_all_scales_of_window (window_of_trunc hT)

end H4P.SpecD5.LMS

#print axioms H4P.SpecD5.LMS.windowSq_le_trunc
#print axioms H4P.SpecD5.LMS.window_of_trunc
#print axioms H4P.SpecD5.LMS.lms_all_scales_of_trunc
