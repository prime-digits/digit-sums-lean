import DigitSums.H4P.HL.D.Case1_Defs

/-!
# Case 1 of `lem:grh-L2` (v7.1 l.200–257) from its steps

Paper: `final-papers/v7.1/H4-final-v7.1.tex`, l.200–257. The node statements are in
`Case1_Defs.lean`. This file proves (OURS, the assembly of Case 1):

* `perChar_of_nodes`: under GRH, G5 + G6 + G7 + G8 + G9 ⟹ the per-character bound
  (the pointwise decomposition of `S_w(ξ, χ*)` of l.217–240 and the `L²` triangle inequality,
  l.221, l.226, l.240, l.251);
* `case1_of_charRed_perChar`: `eq:case1-char` + the per-character bound ⟹ `C3.Case1`
  (summing over `χ mod q`, `q |λ| ≤ L^{-B}` "so the factor `q` cancels identically", l.251–256,
  and `q V^{-1} X^{O(1)} L^{O(1)} ≪ X L^{-A}`, l.221, l.240);
* `case1_of_grh`: the combination.
-/

open MeasureTheory Set Complex
open H4P.SpecHL
open scoped Real

namespace H4P.HL.D.Case1

open H4P.HL.C3

/-! ### Elementary lemmas -/

/-- `(log X)^c ≤ K X^δ` for `X ≥ 1` (from `log x ≤ x^ε/ε`). -/
theorem log_rpow_le (c δ : ℝ) (hc : 0 ≤ c) (hδ : 0 < δ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ X : ℝ, 1 ≤ X → Real.log X ^ c ≤ K * X ^ δ := by
  rcases eq_or_lt_of_le hc with h | h
  · subst h
    refine ⟨1, zero_le_one, fun X hX => ?_⟩
    rw [Real.rpow_zero, one_mul]; exact Real.one_le_rpow hX hδ.le
  · refine ⟨((δ / c) ^ c)⁻¹, by have : 0 < δ / c := div_pos hδ h; positivity, fun X hX => ?_⟩
    have hε : 0 < δ / c := div_pos hδ h
    have hL0 : 0 ≤ Real.log X := Real.log_nonneg hX
    have h1 : Real.log X ≤ X ^ (δ / c) / (δ / c) := Real.log_le_rpow_div (by linarith) hε
    calc Real.log X ^ c ≤ (X ^ (δ / c) / (δ / c)) ^ c := Real.rpow_le_rpow hL0 h1 h.le
      _ = ((δ / c) ^ c)⁻¹ * X ^ δ := by
        rw [Real.div_rpow (Real.rpow_nonneg (by linarith) _) hε.le, ← Real.rpow_mul (by linarith),
          div_mul_cancel₀ _ h.ne', div_eq_mul_inv, mul_comm]

/-- `L^c ≤ K X^δ L^{-A}` from `L^{c+A} ≤ K X^δ` (`L > 0`). -/
theorem absorb {L X δ A c K : ℝ} (hL : 0 < L) (hK : L ^ (c + A) ≤ K * X ^ δ) :
    L ^ c ≤ K * X ^ δ * L ^ (-A) := by
  have : L ^ c = L ^ (c + A) * L ^ (-A) := by
    rw [← Real.rpow_add hL]; congr 1; ring
  rw [this]; exact mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg hL.le _)

/-- Consequences of the far regime: `L ≥ 1`, `V > 0`, `1/V < |λ|/2`, `T = X|λ| ≥ √X`,
`|λ| ≤ 1`, `q|λ| ≤ L^{-B}`. -/
theorem far_facts {A δ X V : ℝ} {q : ℕ} {lam : ℝ} (hA : 1 ≤ A) (h : FarRegime A δ X V q lam) :
    1 ≤ Real.log X ∧ 0 < V ∧ 1 / V < |lam| / 2 ∧ Real.sqrt X ≤ X * |lam| ∧ |lam| ≤ 1 ∧
      (q : ℝ) * |lam| ≤ (Real.log X ^ expB A)⁻¹ := by
  obtain ⟨hX, hV1, hV2, hq1, hqB, hlam, hfar⟩ := h
  have hXpos : 0 < X := by linarith
  have hLpos : 0 < Real.log X := Real.log_pos (by linarith)
  have hB := expB_pos (by linarith : (0 : ℝ) ≤ A)
  have hK := expK_pos (by linarith : (0 : ℝ) ≤ A)
  have hL1 : 1 ≤ Real.log X := by
    by_contra hcon
    push Not at hcon
    have : Real.log X ^ expB A < 1 := Real.rpow_lt_one hLpos.le hcon hB
    have : (1 : ℝ) ≤ q := by exact_mod_cast hq1
    linarith
  have hLK : 1 ≤ Real.log X ^ expK A := Real.one_le_rpow hL1 hK.le
  have hLB : 1 ≤ Real.log X ^ expB A := Real.one_le_rpow hL1 hB.le
  have hVpos : 0 < V := lt_of_lt_of_le (Real.rpow_pos_of_pos hXpos δ) hV1
  have hq1' : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hU : 2 < |lam| * V := by linarith
  have hlampos : 0 < |lam| := by
    by_contra hc; push Not at hc
    have : |lam| * V ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc hVpos.le
    linarith
  refine ⟨hL1, hVpos, ?_, ?_, ?_, ?_⟩
  · rw [div_lt_div_iff₀ hVpos (by norm_num)]; linarith
  · have hsq : X ^ (1 / 2 : ℝ) = Real.sqrt X := (Real.sqrt_eq_rpow X).symm
    rw [hsq] at hV2
    have hs0 : 0 < Real.sqrt X := Real.sqrt_pos.mpr hXpos
    have hss : Real.sqrt X * Real.sqrt X = X := Real.mul_self_sqrt hXpos.le
    have : 2 < |lam| * Real.sqrt X := lt_of_lt_of_le hU (mul_le_mul_of_nonneg_left hV2 hlampos.le)
    nlinarith
  · have hqL : 1 ≤ (q : ℝ) * Real.log X ^ expB A := by nlinarith
    calc |lam| ≤ 1 / ((q : ℝ) * Real.log X ^ expB A) := hlam
      _ ≤ 1 := by rw [div_le_one (by linarith)]; exact hqL
  · have hqL : 0 < (q : ℝ) * Real.log X ^ expB A := by positivity
    calc (q : ℝ) * |lam| ≤ q * (1 / ((q : ℝ) * Real.log X ^ expB A)) :=
          mul_le_mul_of_nonneg_left hlam (by positivity)
      _ = (Real.log X ^ expB A)⁻¹ := by field_simp

/-- For `ξ` in the window: `ξ ≠ 0` and `|ξ| ≤ 2` (l.207: `|ξ − λ| ≤ |λ|/4`). -/
theorem win_facts {lam V ξ : ℝ} (hV : 0 < V) (hU : 1 / V < |lam| / 2) (hlam : |lam| ≤ 1)
    (hξ : ξ ∈ Win lam V) : ξ ≠ 0 ∧ |ξ| ≤ 2 := by
  unfold Win at hξ
  obtain ⟨h1, h2⟩ := hξ
  have hd : |ξ - lam| ≤ 1 / (2 * V) := abs_le.mpr ⟨by linarith, by linarith⟩
  have h2V : 1 / (2 * V) = (1 / V) / 2 := by field_simp
  have hd' : |ξ - lam| < |lam| / 4 := by rw [h2V] at hd; linarith
  constructor
  · intro h0; rw [h0, zero_sub, abs_neg] at hd'
    have : 0 < 1 / V := by positivity
    linarith
  · have : |ξ| ≤ |ξ - lam| + |lam| := by
      calc |ξ| = |(ξ - lam) + lam| := by ring_nf
        _ ≤ |ξ - lam| + |lam| := abs_add_le _ _
    linarith

/-! ### Assembly 1: the per-character bound from G5–G9 -/

set_option maxHeartbeats 1600000 in
/-- **Per-character assembly (OURS, l.217–251).** Under GRH, the statements G5, G6, G7, G8, G9
imply the per-character bound: for `ξ` in the window,
`S_w(ξ,χ*) = −M(ξ,χ*) + O(X^{1/2} L) + O(1) + O(X^{1/2} L^{2A+21} T^{-1/2})` (GRH puts every zero
of `𝒵` on `Re s = 1/2`, so G7 applies to it; G8 counts `𝒵`), and the `L²` triangle inequality
over a window of length `1/V`. -/
theorem perChar_of_nodes (hGRH : Inputs.DirichletGRH) (h5 : G5_ExplicitFormula)
    (h6 : G6_NonStationary) (h7 : G7_StationaryPhase) (h8 : G8_StatCount) (h9 : G9_MainL2) :
    PerCharBound := by
  intro A hA δ hδ
  obtain ⟨C5, hC5⟩ := h5 hGRH A hA
  obtain ⟨C6, hC6⟩ := h6 hGRH A hA δ hδ
  obtain ⟨C7, hC7⟩ := h7 A hA δ hδ
  obtain ⟨C8, hC8⟩ := h8 A hA δ hδ
  obtain ⟨C9, hC9⟩ := h9 A hA δ hδ
  refine ⟨2 * |C9| + 6 * (C5 ^ 2 + 4 * C6 ^ 2 + (C7 * C8) ^ 2), ?_⟩
  intro X V q lam hF r _ χ hχ hrq
  obtain ⟨hL1, hVpos, hU, hT, hlam1, hqlam⟩ := far_facts hA hF
  have hX : 2 ≤ X := hF.1
  have hXpos : 0 < X := by linarith
  have hLpos : 0 < Real.log X := by linarith
  set L := Real.log X with hLdef
  set T := X * |lam| with hTdef
  have hsX : 0 < Real.sqrt X := Real.sqrt_pos.mpr hXpos
  have hTpos : 0 < T := lt_of_lt_of_le hsX hT
  have hsT : 0 < Real.sqrt T := Real.sqrt_pos.mpr hTpos
  have hrB : (r : ℝ) ≤ L ^ expB A := le_trans (by exact_mod_cast hrq) hF.2.2.2.2.1
  obtain ⟨hfin, h8b⟩ := hC8 X V q lam hF r χ hχ hrq
  obtain ⟨hint, h9b⟩ := hC9 X V q lam hF r χ hχ hrq
  -- the error terms
  set P := L ^ (2 * A + 20) with hPdef
  have hP0 : 0 ≤ P := Real.rpow_nonneg hLpos.le _
  set a := |C5| * Real.sqrt X * L with hadef
  set b := 2 * |C6| with hbdef
  set d := |C7| * |C8| * L * Real.sqrt X * P / Real.sqrt T with hddef
  set E := a + b + d with hEdef
  have ha0 : 0 ≤ a := by positivity
  have hb0 : 0 ≤ b := by positivity
  have hd0 : 0 ≤ d := by positivity
  -- pointwise bound
  have hpt : ∀ ξ ∈ Win lam V, ‖Sw A X ξ χ‖ ^ 2 ≤ 2 * ‖mainTerm χ A X lam ξ‖ ^ 2 + 2 * E ^ 2 := by
    intro ξ hξ
    obtain ⟨hξ0, hξ2⟩ := win_facts hVpos hU hlam1 hξ
    obtain ⟨_, h5b⟩ := hC5 X hX ξ hξ0 hξ2 r χ hχ hrB
    obtain ⟨h6a, h6b⟩ := hC6 X V q lam hF ξ hξ r χ hχ hrq
    have hXinv : X⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have hX2inv : (X ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
    have hE5 : ‖Sw A X ξ χ - ((if r = 1 then Mw A X ξ 1 else 0) - zsum χ A X ξ)‖ ≤ a := by
      refine h5b.trans ?_
      rw [hadef]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hsX.le) hLpos.le
    have hpole : ‖(if r = 1 then Mw A X ξ 1 else 0)‖ ≤ |C6| := by
      split_ifs
      · calc ‖Mw A X ξ 1‖ ≤ C6 * X⁻¹ := h6a
          _ ≤ |C6| * X⁻¹ := mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
          _ ≤ |C6| * 1 := mul_le_mul_of_nonneg_left hXinv (abs_nonneg _)
          _ = |C6| := mul_one _
      · simp
    have hns : ‖zsum χ A X ξ - zsumZ χ A X lam ξ‖ ≤ |C6| :=
      calc ‖zsum χ A X ξ - zsumZ χ A X lam ξ‖ ≤ C6 * (X ^ 2)⁻¹ := h6b
          _ ≤ |C6| * (X ^ 2)⁻¹ := mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
          _ ≤ |C6| * 1 := mul_le_mul_of_nonneg_left hX2inv (abs_nonneg _)
          _ = |C6| := mul_one _
    -- the stationary remainder
    set R7 := |C7| * Real.sqrt X * P / (T * Real.sqrt T) with hR7
    have hR70 : 0 ≤ R7 := by positivity
    have hrem : ‖zsumZ χ A X lam ξ - mainTerm χ A X lam ξ‖ ≤ d := by
      have hZ : zsumZ χ A X lam ξ - mainTerm χ A X lam ξ =
          ∑ ρ ∈ hfin.toFinset, (mult χ ρ : ℂ) * (Mw A X ξ ρ - statMain A X lam ξ ρ.im) := by
        unfold zsumZ mainTerm
        rw [finsum_mem_eq_finite_toFinset_sum _ hfin, finsum_mem_eq_finite_toFinset_sum _ hfin,
          ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun ρ _ => by ring)
      have hcnt : ∑ ρ ∈ hfin.toFinset, (mult χ ρ : ℝ) ≤ C8 * T * L := by
        rw [← finsum_mem_eq_finite_toFinset_sum _ hfin]; exact h8b
      have hterm : ∀ ρ ∈ hfin.toFinset,
          ‖(mult χ ρ : ℂ) * (Mw A X ξ ρ - statMain A X lam ξ ρ.im)‖ ≤ (mult χ ρ : ℝ) * R7 := by
        intro ρ hρ
        rw [Set.Finite.mem_toFinset] at hρ
        obtain ⟨hNT, hsgn, hlo, hhi⟩ := hρ
        have hre : ρ.re = 1 / 2 :=
          H4P.HL.C2.harvest.GRHForms.primitiveZerosOnLine_of_specGRH hGRH r χ hχ ρ hNT.1 hNT.2.1
            hNT.2.2
        have hρeq : ρ = 1 / 2 + (ρ.im : ℂ) * I :=
          Complex.ext (by norm_num [hre]) (by norm_num)
        have h7b := hC7 X V q lam hF ξ hξ ρ.im hsgn hlo hhi
        rw [← hρeq] at h7b
        rw [norm_mul, Complex.norm_natCast]
        refine mul_le_mul_of_nonneg_left (h7b.trans ?_) (Nat.cast_nonneg _)
        rw [hR7]
        gcongr
        exact le_abs_self _
      rw [hZ]
      calc ‖∑ ρ ∈ hfin.toFinset, (mult χ ρ : ℂ) * (Mw A X ξ ρ - statMain A X lam ξ ρ.im)‖
          ≤ ∑ ρ ∈ hfin.toFinset, (mult χ ρ : ℝ) * R7 :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
        _ = (∑ ρ ∈ hfin.toFinset, (mult χ ρ : ℝ)) * R7 := (Finset.sum_mul _ _ _).symm
        _ ≤ (|C8| * T * L) * R7 := by
            refine mul_le_mul_of_nonneg_right (hcnt.trans ?_) hR70
            gcongr; exact le_abs_self _
        _ = d := by
            rw [hR7, hddef]
            have hsT2 : Real.sqrt T * Real.sqrt T = T := Real.mul_self_sqrt hTpos.le
            field_simp
    have hsum : ‖Sw A X ξ χ + mainTerm χ A X lam ξ‖ ≤ E := by
      have heq : Sw A X ξ χ + mainTerm χ A X lam ξ =
          (Sw A X ξ χ - ((if r = 1 then Mw A X ξ 1 else 0) - zsum χ A X ξ)) +
            (if r = 1 then Mw A X ξ 1 else 0) - (zsum χ A X ξ - zsumZ χ A X lam ξ) -
            (zsumZ χ A X lam ξ - mainTerm χ A X lam ξ) := by ring
      rw [heq, hEdef, hbdef]
      have n1 := norm_sub_le
        ((Sw A X ξ χ - ((if r = 1 then Mw A X ξ 1 else 0) - zsum χ A X ξ)) +
          (if r = 1 then Mw A X ξ 1 else 0) - (zsum χ A X ξ - zsumZ χ A X lam ξ))
        (zsumZ χ A X lam ξ - mainTerm χ A X lam ξ)
      have n2 := norm_sub_le
        ((Sw A X ξ χ - ((if r = 1 then Mw A X ξ 1 else 0) - zsum χ A X ξ)) +
          (if r = 1 then Mw A X ξ 1 else 0)) (zsum χ A X ξ - zsumZ χ A X lam ξ)
      have n3 := norm_add_le
        (Sw A X ξ χ - ((if r = 1 then Mw A X ξ 1 else 0) - zsum χ A X ξ))
        (if r = 1 then Mw A X ξ 1 else 0)
      linarith
    have hn : ‖Sw A X ξ χ‖ ≤ ‖mainTerm χ A X lam ξ‖ + E := by
      have : Sw A X ξ χ = (Sw A X ξ χ + mainTerm χ A X lam ξ) - mainTerm χ A X lam ξ := by ring
      rw [this]
      refine (norm_sub_le _ _).trans ?_
      linarith
    have hm0 := norm_nonneg (mainTerm χ A X lam ξ)
    have hS0 := norm_nonneg (Sw A X ξ χ)
    have hE0 : 0 ≤ E := by positivity
    nlinarith [sq_nonneg (‖mainTerm χ A X lam ξ‖ - E)]
  -- continuity of `S_w`
  have hcSw : Continuous (fun ξ : ℝ => Sw A X ξ χ) := by
    unfold Sw
    refine continuous_finsetSum _ (fun n _ => ?_)
    exact continuous_const.mul
      (DigitSums.H4P.HL.C.continuous_e.comp (continuous_const.mul continuous_id))
  have hWin : Win lam V = Icc (lam - 1 / (2 * V)) (lam + 1 / (2 * V)) := rfl
  have hvol : volume.real (Win lam V) = 1 / V := by
    rw [hWin, Real.volume_real_Icc_of_le (by
      have : 0 < 1 / (2 * V) := by positivity
      linarith)]
    field_simp; ring
  have hint2 : IntegrableOn (fun ξ => 2 * ‖mainTerm χ A X lam ξ‖ ^ 2 + 2 * E ^ 2) (Win lam V) := by
    refine (hint.const_mul 2).add ?_
    rw [hWin]; exact continuous_const.integrableOn_Icc
  have hA1 : ∫ ξ in Win lam V, (2 * ‖mainTerm χ A X lam ξ‖ ^ 2 + 2 * E ^ 2) =
      (∫ ξ in Win lam V, 2 * ‖mainTerm χ A X lam ξ‖ ^ 2) + ∫ _ξ in Win lam V, (2 * E ^ 2 : ℝ) :=
    integral_add (hint.const_mul 2) (by rw [hWin]; exact continuous_const.integrableOn_Icc)
  have hA2 : (∫ ξ in Win lam V, 2 * ‖mainTerm χ A X lam ξ‖ ^ 2) =
      2 * ∫ ξ in Win lam V, ‖mainTerm χ A X lam ξ‖ ^ 2 := integral_const_mul 2 _
  have hA3 : (∫ _ξ in Win lam V, (2 * E ^ 2 : ℝ)) = 1 / V * (2 * E ^ 2) := by
    rw [setIntegral_const, hvol, smul_eq_mul]
  have hI : ∫ ξ in Win lam V, ‖Sw A X ξ χ‖ ^ 2 ≤
      2 * (∫ ξ in Win lam V, ‖mainTerm χ A X lam ξ‖ ^ 2) + 2 * E ^ 2 * (1 / V) := by
    have hmono : ∫ ξ in Win lam V, ‖Sw A X ξ χ‖ ^ 2
        ≤ ∫ ξ in Win lam V, (2 * ‖mainTerm χ A X lam ξ‖ ^ 2 + 2 * E ^ 2) := by
      refine setIntegral_mono_on ?_ hint2 (by rw [hWin]; exact measurableSet_Icc) hpt
      rw [hWin]; exact (hcSw.norm.pow 2).integrableOn_Icc
    rw [hA1, hA2, hA3] at hmono
    linarith
  -- the bound on `E²`
  have hE2 : E ^ 2 ≤ 3 * (C5 ^ 2 * (X * L ^ 2) + 4 * C6 ^ 2 +
      (C7 * C8) ^ 2 * (Real.sqrt X * L ^ (4 * A + 42))) := by
    have h3 : E ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + d ^ 2) := by
      rw [hEdef]; nlinarith [sq_nonneg (a - b), sq_nonneg (a - d), sq_nonneg (b - d)]
    have hsXX : Real.sqrt X * Real.sqrt X = X := Real.mul_self_sqrt hXpos.le
    have hsTT : Real.sqrt T * Real.sqrt T = T := Real.mul_self_sqrt hTpos.le
    have ha2 : a ^ 2 = C5 ^ 2 * (X * L ^ 2) := by
      rw [hadef, mul_pow, mul_pow, sq_abs, sq, sq (Real.sqrt X), hsXX]; ring
    have hb2 : b ^ 2 = 4 * C6 ^ 2 := by rw [hbdef, mul_pow, sq_abs]; norm_num
    have hPP : L ^ 2 * P ^ 2 = L ^ (4 * A + 42) := by
      rw [hPdef, ← Real.rpow_natCast (L ^ (2 * A + 20)) 2, ← Real.rpow_mul hLpos.le,
        ← Real.rpow_natCast L 2, ← Real.rpow_add hLpos]
      congr 1; push_cast; ring
    have hd2 : d ^ 2 ≤ (C7 * C8) ^ 2 * (Real.sqrt X * L ^ (4 * A + 42)) := by
      have hd2e : d ^ 2 = (C7 * C8) ^ 2 * (L ^ 2 * P ^ 2) * (X / T) := by
        rw [hddef, div_pow, mul_pow, mul_pow, mul_pow, mul_pow, sq_abs, sq_abs, sq (Real.sqrt X),
          hsXX, sq (Real.sqrt T), hsTT]
        ring
      rw [hd2e, hPP]
      have hXT : X / T ≤ Real.sqrt X := by
        rw [div_le_iff₀ hTpos]
        calc X = Real.sqrt X * Real.sqrt X := hsXX.symm
          _ ≤ Real.sqrt X * T := mul_le_mul_of_nonneg_left hT hsX.le
      have hc0 : 0 ≤ (C7 * C8) ^ 2 * L ^ (4 * A + 42) := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hXT hc0]
    rw [← ha2, ← hb2]; linarith
  -- conclusion
  have hlamX : 0 ≤ |lam| * X * L ^ (2 * A + 22) := by positivity
  have h9' : ∫ ξ in Win lam V, ‖mainTerm χ A X lam ξ‖ ^ 2 ≤
      |C9| * (|lam| * X * L ^ (2 * A + 22)) := by
    calc ∫ ξ in Win lam V, ‖mainTerm χ A X lam ξ‖ ^ 2 ≤ C9 * |lam| * X * L ^ (2 * A + 22) := h9b
      _ = C9 * (|lam| * X * L ^ (2 * A + 22)) := by ring
      _ ≤ |C9| * (|lam| * X * L ^ (2 * A + 22)) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) hlamX
  have hVinv : 0 < 1 / V := by positivity
  set W := X * L ^ 2 + Real.sqrt X * L ^ (4 * A + 42) + 1 with hW
  have hE2' : E ^ 2 ≤ 3 * (C5 ^ 2 + 4 * C6 ^ 2 + (C7 * C8) ^ 2) * W := by
    have h1 : 0 ≤ X * L ^ 2 := by positivity
    have h2 : 0 ≤ Real.sqrt X * L ^ (4 * A + 42) := by positivity
    have : C5 ^ 2 * (X * L ^ 2) + 4 * C6 ^ 2 + (C7 * C8) ^ 2 * (Real.sqrt X * L ^ (4 * A + 42))
        ≤ (C5 ^ 2 + 4 * C6 ^ 2 + (C7 * C8) ^ 2) * W := by
      rw [hW]
      nlinarith [sq_nonneg C5, sq_nonneg C6, sq_nonneg (C7 * C8), mul_nonneg (sq_nonneg C5) h2,
        mul_nonneg (sq_nonneg C5) (zero_le_one' ℝ), mul_nonneg (sq_nonneg C6) h1,
        mul_nonneg (sq_nonneg C6) h2, mul_nonneg (sq_nonneg (C7 * C8)) h1,
        mul_nonneg (sq_nonneg (C7 * C8)) (zero_le_one' ℝ)]
    linarith
  have hWV : 2 * E ^ 2 * (1 / V) ≤ 6 * (C5 ^ 2 + 4 * C6 ^ 2 + (C7 * C8) ^ 2) * (W / V) := by
    have := mul_le_mul_of_nonneg_right hE2' hVinv.le
    rw [div_eq_mul_one_div W V]; nlinarith
  have hW0 : 0 ≤ W / V := by positivity
  have hK0 : 0 ≤ C5 ^ 2 + 4 * C6 ^ 2 + (C7 * C8) ^ 2 := by positivity
  calc ∫ ξ in Win lam V, ‖Sw A X ξ χ‖ ^ 2
      ≤ 2 * (∫ ξ in Win lam V, ‖mainTerm χ A X lam ξ‖ ^ 2) + 2 * E ^ 2 * (1 / V) := hI
    _ ≤ 2 * (|C9| * (|lam| * X * L ^ (2 * A + 22))) +
        6 * (C5 ^ 2 + 4 * C6 ^ 2 + (C7 * C8) ^ 2) * (W / V) := by linarith
    _ ≤ (2 * |C9| + 6 * (C5 ^ 2 + 4 * C6 ^ 2 + (C7 * C8) ^ 2)) *
        (|lam| * X * L ^ (2 * A + 22) + W / V) := by
          nlinarith [mul_nonneg (abs_nonneg C9) hW0, mul_nonneg hK0 hlamX]

end H4P.HL.D.Case1
