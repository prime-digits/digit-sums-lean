import DigitSums.H4P.HL.D.Case1

/-!
# `C3.Case1` from `eq:case1-char` and the per-character bound (v7.1 l.251–256)

OURS (assembly). Summing the per-character bound over the `φ(q)` characters `χ mod q`, the factor
`q/φ(q)` becomes `q`; `q|λ| ≤ 1/Q = L^{-B}` gives `q |λ| X L^{2A+22} ≤ X L^{-A-8}` (l.254, "the
factor `q` cancels identically"), and the `V^{-1}` terms are `≤ L^B X^{-δ} X^{O(1)} L^{O(1)}
≪ X L^{-A}` (l.221, l.240).
-/

open MeasureTheory Set
open H4P.SpecHL

namespace H4P.HL.D.Case1

open H4P.HL.C3

/-- **`eq:case1-char` + per-character bound ⟹ Case 1.** -/
theorem case1_of_charRed_perChar (hCR : CharReduction) (hPC : PerCharBound) : C3.Case1 := by
  intro A hA δ hδ
  obtain ⟨Ccr, hCcr⟩ := hCR A hA δ hδ
  obtain ⟨Cpc, hCpc⟩ := hPC A hA δ hδ
  have hB := expB_pos (by linarith : (0 : ℝ) ≤ A)
  obtain ⟨K1, hK10, hK1⟩ := log_rpow_le (expB A + 2 + A) δ (by linarith) hδ
  obtain ⟨K2, hK20, hK2⟩ := log_rpow_le (expB A + (4 * A + 42) + A) δ (by linarith) hδ
  obtain ⟨K3, hK30, hK3⟩ := log_rpow_le (expB A + A) δ (by linarith) hδ
  refine ⟨|Ccr| * |Cpc| * (1 + K1 + K2 + K3) + |Ccr|, ?_⟩
  intro X hX V hV1 hV2 t q a lam hCA hfar
  have hq1 : 1 ≤ q := hCA.1
  have : NeZero q := ⟨by omega⟩
  have hF : FarRegime A δ X V q lam := ⟨hX, hV1, hV2, hq1, hCA.2.1, hCA.2.2.2.2, hfar⟩
  obtain ⟨hL1, hVpos, -, -, -, hqlam⟩ := far_facts hA hF
  have hXpos : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  have hLpos : 0 < Real.log X := by linarith
  set L := Real.log X with hLdef
  have hXd : 0 < X ^ δ := Real.rpow_pos_of_pos hXpos δ
  set Bd := |lam| * X * L ^ (2 * A + 22) +
    (X * L ^ 2 + Real.sqrt X * L ^ (4 * A + 42) + 1) / V with hBd
  -- step 1: drop the minor-arc restriction
  have h1 : arcL2 X (expb A) (expD A) t V ≤ ∫ α in Icc t (t + 1 / V), ‖S X α‖ ^ 2 :=
    setIntegral_mono_set ((H4P.HL.C2.L2.continuous_normSq_S X).integrableOn_Icc)
      (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      (Filter.Eventually.of_forall (fun _ hx => hx.1))
  -- step 2: `eq:case1-char`
  have h2 := hCcr X V t q a lam hX hV1 hV2 hCA hfar
  -- step 3: per character
  have h3 : ∀ χ : DirichletCharacter ℂ q,
      ∫ ξ in Win lam V, ‖Sw A X ξ χ.primitiveCharacter‖ ^ 2 ≤ Cpc * Bd := by
    intro χ
    have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
    exact hCpc X V q lam hF χ.conductor χ.primitiveCharacter χ.primitiveCharacter_isPrimitive
      (Nat.le_of_dvd (by omega) χ.conductor_dvd_level)
  have hcard : (Finset.univ : Finset (DirichletCharacter ℂ q)).card = q.totient := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
    exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
  have hphi : (0 : ℝ) < q.totient := by
    exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hsum : ∑ χ : DirichletCharacter ℂ q, ∫ ξ in Win lam V, ‖Sw A X ξ χ.primitiveCharacter‖ ^ 2
      ≤ q.totient * (Cpc * Bd) := by
    have := Finset.sum_le_card_nsmul (Finset.univ : Finset (DirichletCharacter ℂ q)) _ _
      (fun χ _ => h3 χ)
    rw [hcard, nsmul_eq_mul] at this
    exact this
  have hsum0 : 0 ≤ ∑ χ : DirichletCharacter ℂ q,
      ∫ ξ in Win lam V, ‖Sw A X ξ χ.primitiveCharacter‖ ^ 2 :=
    Finset.sum_nonneg (fun χ _ => setIntegral_nonneg_of_ae_restrict
      (Filter.Eventually.of_forall fun _ => sq_nonneg _))
  set Y := ((q : ℝ) / (q.totient : ℝ)) *
    ∑ χ : DirichletCharacter ℂ q, ∫ ξ in Win lam V, ‖Sw A X ξ χ.primitiveCharacter‖ ^ 2 with hY
  have hY0 : 0 ≤ Y := mul_nonneg (by positivity) hsum0
  have hYle : Y ≤ (q : ℝ) * (|Cpc| * Bd) := by
    have hBd0 : 0 ≤ Bd := by rw [hBd]; positivity
    calc Y ≤ ((q : ℝ) / (q.totient : ℝ)) * (q.totient * (Cpc * Bd)) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = (q : ℝ) * (Cpc * Bd) := by field_simp
      _ ≤ (q : ℝ) * (|Cpc| * Bd) := by gcongr; exact le_abs_self _
  -- step 4: `q · Bd ≪ X L^{-A}`
  have hqB : (q : ℝ) ≤ L ^ expB A := hCA.2.1
  have hLA : 0 ≤ L ^ (-A) := Real.rpow_nonneg hLpos.le _
  have hXLA : 0 ≤ X * L ^ (-A) := mul_nonneg hXpos.le hLA
  have hb1 : (q : ℝ) * (|lam| * X * L ^ (2 * A + 22)) ≤ X * L ^ (-A) := by
    have e1 : (q : ℝ) * (|lam| * X * L ^ (2 * A + 22)) = ((q : ℝ) * |lam|) * (X * L ^ (2 * A + 22)) := by
      ring
    rw [e1]
    calc ((q : ℝ) * |lam|) * (X * L ^ (2 * A + 22)) ≤ (L ^ expB A)⁻¹ * (X * L ^ (2 * A + 22)) :=
          mul_le_mul_of_nonneg_right hqlam (by positivity)
      _ = X * L ^ (-A - 8) := by
          rw [← Real.rpow_neg hLpos.le, mul_comm, mul_assoc, ← Real.rpow_add hLpos]
          congr 2; unfold expB; ring
      _ ≤ X * L ^ (-A) := by
          gcongr
          linarith
  have hsX : Real.sqrt X ≤ X := by
    rw [Real.sqrt_le_left]
    · nlinarith
    · linarith
  have hb2 : (q : ℝ) * ((X * L ^ 2 + Real.sqrt X * L ^ (4 * A + 42) + 1) / V)
      ≤ (K1 + K2 + K3) * (X * L ^ (-A)) := by
    have hqV : (q : ℝ) / V ≤ L ^ expB A / X ^ δ := by
      rw [div_le_div_iff₀ hVpos hXd]
      exact mul_le_mul hqB hV1 hXd.le (Real.rpow_nonneg hLpos.le _)
    have e2 : (q : ℝ) * ((X * L ^ 2 + Real.sqrt X * L ^ (4 * A + 42) + 1) / V) =
        ((q : ℝ) / V) * (X * L ^ 2 + Real.sqrt X * L ^ (4 * A + 42) + 1) := by ring
    rw [e2]
    have hW0 : 0 ≤ X * L ^ 2 + Real.sqrt X * L ^ (4 * A + 42) + 1 := by positivity
    refine (mul_le_mul_of_nonneg_right hqV hW0).trans ?_
    -- three absorptions
    have a1 : L ^ expB A * L ^ (2 : ℝ) ≤ K1 * X ^ δ * L ^ (-A) := by
      rw [← Real.rpow_add hLpos]
      exact absorb hLpos (by rw [show expB A + 2 + A = expB A + 2 + A by ring]; exact hK1 X hX1)
    have a2 : L ^ expB A * L ^ (4 * A + 42) ≤ K2 * X ^ δ * L ^ (-A) := by
      rw [← Real.rpow_add hLpos]
      exact absorb hLpos (hK2 X hX1)
    have a3 : L ^ expB A ≤ K3 * X ^ δ * L ^ (-A) := absorb hLpos (hK3 X hX1)
    have hL2 : L ^ (2 : ℕ) = L ^ (2 : ℝ) := (Real.rpow_natCast L 2).symm ▸ by norm_num
    rw [hL2]
    have eq3 : L ^ expB A / X ^ δ * (X * L ^ (2 : ℝ) + Real.sqrt X * L ^ (4 * A + 42) + 1) =
        (L ^ expB A * L ^ (2 : ℝ)) * X / X ^ δ + (L ^ expB A * L ^ (4 * A + 42)) * Real.sqrt X / X ^ δ
          + L ^ expB A / X ^ δ := by ring
    rw [eq3]
    have t1 : (L ^ expB A * L ^ (2 : ℝ)) * X / X ^ δ ≤ K1 * (X * L ^ (-A)) := by
      rw [div_le_iff₀ hXd]
      calc (L ^ expB A * L ^ (2 : ℝ)) * X ≤ (K1 * X ^ δ * L ^ (-A)) * X :=
            mul_le_mul_of_nonneg_right a1 hXpos.le
        _ = K1 * (X * L ^ (-A)) * X ^ δ := by ring
    have t2 : (L ^ expB A * L ^ (4 * A + 42)) * Real.sqrt X / X ^ δ ≤ K2 * (X * L ^ (-A)) := by
      rw [div_le_iff₀ hXd]
      calc (L ^ expB A * L ^ (4 * A + 42)) * Real.sqrt X
          ≤ (K2 * X ^ δ * L ^ (-A)) * X :=
            mul_le_mul a2 hsX (Real.sqrt_nonneg _) (by positivity)
        _ = K2 * (X * L ^ (-A)) * X ^ δ := by ring
    have t3 : L ^ expB A / X ^ δ ≤ K3 * (X * L ^ (-A)) := by
      rw [div_le_iff₀ hXd]
      calc L ^ expB A ≤ K3 * X ^ δ * L ^ (-A) := a3
        _ ≤ K3 * X ^ δ * L ^ (-A) * X := le_mul_of_one_le_right (by positivity) hX1
        _ = K3 * (X * L ^ (-A)) * X ^ δ := by ring
    linarith
  have hqBd : (q : ℝ) * Bd ≤ (1 + K1 + K2 + K3) * (X * L ^ (-A)) := by
    rw [hBd, mul_add]; linarith
  -- conclusion
  have hfin : Ccr * Y + Ccr * X * L ^ (-A) ≤
      (|Ccr| * |Cpc| * (1 + K1 + K2 + K3) + |Ccr|) * X * L ^ (-A) := by
    have c1 : Ccr * Y ≤ |Ccr| * Y := mul_le_mul_of_nonneg_right (le_abs_self _) hY0
    have c2 : |Ccr| * Y ≤ |Ccr| * ((q : ℝ) * (|Cpc| * Bd)) :=
      mul_le_mul_of_nonneg_left hYle (abs_nonneg _)
    have c3 : (q : ℝ) * (|Cpc| * Bd) ≤ |Cpc| * ((1 + K1 + K2 + K3) * (X * L ^ (-A))) := by
      rw [show (q : ℝ) * (|Cpc| * Bd) = |Cpc| * ((q : ℝ) * Bd) by ring]
      exact mul_le_mul_of_nonneg_left hqBd (abs_nonneg _)
    have c4 : Ccr * X * L ^ (-A) ≤ |Ccr| * X * L ^ (-A) := by
      rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_right (le_abs_self _) hXLA
    have c5 := mul_le_mul_of_nonneg_left c3 (abs_nonneg Ccr)
    nlinarith
  calc arcL2 X (expb A) (expD A) t V ≤ ∫ α in Icc t (t + 1 / V), ‖S X α‖ ^ 2 := h1
    _ ≤ Ccr * Y + Ccr * X * L ^ (-A) := h2
    _ ≤ _ := hfin

/-- **Case 1 of `lem:grh-L2` under GRH (v7.1 l.200–257).** From GRH ([Alp26]), the step
`eq:case1-char` and the node statements G5, G6, G7, G8, G9 (each as the paper uses it). -/
theorem case1_of_grh (hGRH : Inputs.DirichletGRH) (hCR : CharReduction)
    (h5 : G5_ExplicitFormula) (h6 : G6_NonStationary) (h7 : G7_StationaryPhase)
    (h8 : G8_StatCount) (h9 : G9_MainL2) : C3.Case1 :=
  case1_of_charRed_perChar hCR (perChar_of_nodes hGRH h5 h6 h7 h8 h9)

end H4P.HL.D.Case1

#print axioms H4P.HL.D.Case1.perChar_of_nodes
#print axioms H4P.HL.D.Case1.case1_of_charRed_perChar
#print axioms H4P.HL.D.Case1.case1_of_grh
