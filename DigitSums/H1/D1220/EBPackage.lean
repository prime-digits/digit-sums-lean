import Mathlib
import DigitSums.H1.D1220.EBCharNodes
import DigitSums.H1.D1220.EBLandau
import DigitSums.H1.D1220.EBDigital

/-!
# D1220.EB — packaging: the nodes give prop:base-endblock-char (row 4.3)

`char_of_nodes : NodesHyp → Spec_BaseEndblockChar`.

`NodesHyp` is the quantified form of the eight nodes of `EBAssembly` exactly as the proof of
prop:base-endblock (paper l. 1416–1477) produces them: for each `b` a width `κ_*`; for each
`r0, W0` constants `C0` (minor arcs and freezing, `n^{O(1)}`), `C1` (`a_η ≪ n`), `C2, T0`
(`n^{O(1)} τ(r_0)` in the inner sum), `c` (eq:eb-digital-base); then for each `K` (bad/good
threshold `λ_K`) and `E` (`= 1/(3ε)`) an implied constant `CK` of eq:eb-leaf-good and a
threshold `n0` beyond which the nodes hold.

Small `n < n0` are handled by the crude bound `charLHS ≤ D · Σ_{m<N} |Λ f| ≤ D N n log b`
(`charLHS_crude`) together with `M_f ≥ 1` (non-empty cylinder) or `Λ f ≡ 0` (empty cylinder).
Large `n` use `assembly_bound` then `bracket_le` with `K = 2(A + C2 + 1)`,
`E = K/2 + 1 + C2 + A` (paper l. 1477: "Choosing `K` large in terms of `A`, then `ε` small").

`rows_of_nodesD`: rows 4.3 and 4.2 from `Node_DigitalConcrete` (eq:eb-digital-base stated on the
repo's `redSum`, `EBDigital`) and `NodesHypD` (the other seven nodes, with `B*` pinned to the
concrete `BstarFam`).

Caveat (why the reduction is only partly "strictly smaller"): seven of the eight nodes are still
stated on the abstract `CMData` (`minor`, `freeze`, `a_η`, `Inner(η)`, `good`, `s_o`), which is
existentially quantified.  Each node is a strictly weaker *kind* of statement than 4.3
(Split: an identity/inequality with no decay; Minor/Freeze: exponential decay of one explicit
error; aBound: `a_η ≪ n`; LeafGood: a zero-density count; Inner: a divisor-type bound;
BadConductor: a zero-free region), but as long as the data is abstract, `Node_Split` can be met
by `minor := charLHS`, so the eight-node package is only checked at the level of the
assembly inequality, not tied to the paper's objects.  Only `B*` is concrete so far.
-/

open Finset
open scoped BigOperators

noncomputable section

namespace D1220.EB

open DigitSums.H1.EndBlock

lemma norm_charSum_le {d : ℕ} (g : ℕ → ℂ) (N : ℕ) (χ : DirichletCharacter ℂ d) :
    ‖charSum g N χ‖ ≤ ∑ m ∈ range N, ‖g m‖ := by
  unfold charSum
  refine (norm_sum_le _ _).trans (sum_le_sum fun m _ => ?_)
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (DirichletCharacter.norm_le_one χ _)

lemma primSum_le (g : ℕ → ℂ) (N d : ℕ) [NeZero d] :
    primSum g N d ≤ (d.totient : ℝ) * ∑ m ∈ range N, ‖g m‖ := by
  unfold primSum
  refine (sum_le_sum fun ψ _ => norm_charSum_le g N ψ).trans ?_
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_prim_le d)
    (sum_nonneg fun _ _ => norm_nonneg _)

/-- Crude bound `charLHS ≤ D · Σ_{m<N} |Λ f(m)|`. -/
lemma charLHS_crude (b n W0 : ℕ) (C : TwCyl) :
    charLHS b n W0 C ≤ (Dn n : ℝ) * ∑ m ∈ range (b ^ n), ‖LamF b C m‖ := by
  unfold charLHS
  set S := ∑ m ∈ range (b ^ n), ‖LamF b C m‖
  have hS : 0 ≤ S := sum_nonneg fun _ _ => norm_nonneg _
  have hterm : ∀ d ∈ (Icc 2 (Dn n)).filter (fun d => Nat.Coprime d W0),
      ((d.totient : ℝ))⁻¹ * primSum (LamF b C) (b ^ n) d ≤ S := by
    intro d hd
    have hd2 := (mem_Icc.1 (mem_filter.1 hd).1).1
    have : NeZero d := ⟨by omega⟩
    have hφ : (0 : ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.2 (by omega)
    calc ((d.totient : ℝ))⁻¹ * primSum (LamF b C) (b ^ n) d
        ≤ ((d.totient : ℝ))⁻¹ * ((d.totient : ℝ) * S) :=
          mul_le_mul_of_nonneg_left (primSum_le _ _ d) (by positivity)
      _ = S := by field_simp
  refine (sum_le_sum hterm).trans ?_
  rw [sum_const, nsmul_eq_mul]
  have : ((Icc 2 (Dn n)).filter (fun d => Nat.Coprime d W0)).card ≤ Dn n := by
    refine (card_filter_le _ _).trans ?_
    rw [Nat.card_Icc]; omega
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast this) hS

/-- `Σ_{m<b^n} |Λ f(m)| ≤ b^n · n log b`. -/
lemma sum_LamF_le {b : ℕ} (hb : 2 ≤ b) (C : TwCyl) (n : ℕ) :
    ∑ m ∈ range (b ^ n), ‖LamF b C m‖ ≤ (b : ℝ) ^ n * (n * Real.log b) := by
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hterm : ∀ m ∈ range (b ^ n), ‖LamF b C m‖ ≤ n * Real.log b := by
    intro m hm
    refine (norm_LamF_le b C m).trans (ArithmeticFunction.vonMangoldt_le_log.trans ?_)
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · subst h0; simp only [Nat.cast_zero, Real.log_zero]
      exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ b)))
    · have hlt : (m : ℝ) ≤ (b : ℝ) ^ n := by exact_mod_cast (mem_range.1 hm).le
      have := Real.log_le_log (by exact_mod_cast h0) hlt
      rwa [Real.log_pow] at this
  refine (sum_le_sum hterm).trans ?_
  rw [sum_const, card_range, nsmul_eq_mul]
  push_cast; exact le_rfl

/-- The quantified nodes, as produced by the proof of prop:base-endblock. -/
def NodesHyp : Prop :=
  ∀ b : ℕ, 2 ≤ b → ∃ κs : ℝ, 0 < κs ∧
    ∀ r0 W0 : ℕ, 1 ≤ r0 → Nat.Coprime r0 b → RadMultiple b r0 W0 →
    ∃ C0 C1 C2 T0 c : ℝ, 0 ≤ C0 ∧ 0 ≤ C1 ∧ 0 ≤ C2 ∧ 0 ≤ T0 ∧ 0 < c ∧
    ∀ K E : ℝ, 0 < K → 0 < E → ∃ CK : ℝ, 0 ≤ CK ∧ ∃ n0 : ℕ,
      ∀ n : ℕ, n0 ≤ n → 1 ≤ n → ∀ κ : ℝ, κ ≤ κs → ∀ C : TwCyl, IsTwEndBlock b n κ r0 C →
        ∃ d : CMData, AllNodes d n (Mf b n C) (charLHS b n W0 C) C0 C1 C2 T0 c K CK E

/-- Small `n`: `charLHS ≤ K_s M_f n^{-A}` for `1 ≤ n ≤ n0`. -/
lemma small_n_bound {b : ℕ} (hb : 2 ≤ b) (W0 : ℕ) (A : ℝ) (hA : 0 < A) (n0 : ℕ) :
    ∃ Ks : ℝ, 0 ≤ Ks ∧ ∀ n : ℕ, 1 ≤ n → n ≤ n0 → ∀ κ : ℝ, ∀ r0 : ℕ, ∀ C : TwCyl,
      IsTwEndBlock b n κ r0 C → charLHS b n W0 C ≤ Ks * Mf b n C * (n : ℝ) ^ (-A) := by
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
  have hlb : 0 ≤ Real.log b := Real.log_nonneg hb1
  set S0 : ℝ := Real.exp ((n0 : ℝ) / 160000) * ((b : ℝ) ^ n0 * (n0 * Real.log b)) with hS0
  have hS00 : 0 ≤ S0 := by positivity
  refine ⟨S0 * (n0 : ℝ) ^ A, by positivity, fun n hn hnn0 κ r0 C hC => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hcr := charLHS_crude b n W0 C
  by_cases hbad : ∃ s ∈ C.Z, b ≤ C.dv s
  · have hz : ∀ m, LamF b C m = 0 := by
      intro m; unfold LamF; rw [g_eq_zero_of_bad (by omega) C hbad m, mul_zero]
    have : ∑ m ∈ range (b ^ n), ‖LamF b C m‖ = 0 := by simp [hz]
    rw [this, mul_zero] at hcr
    have : 0 ≤ S0 * (n0 : ℝ) ^ A * Mf b n C * (n : ℝ) ^ (-A) := by
      unfold Mf; positivity
    linarith
  simp only [not_exists, not_and, not_le] at hbad
  have hMf1 : 1 ≤ Mf b n C := by
    rw [Mf_eq (by omega) C hC.Zsub hbad]; exact one_le_pow₀ hb1
  have hsum := sum_LamF_le hb C n
  have hD : (Dn n : ℝ) ≤ Real.exp ((n0 : ℝ) / 160000) :=
    (Dn_le n).trans (Real.exp_le_exp.2 (by
      have : (n : ℝ) ≤ n0 := by exact_mod_cast hnn0
      linarith))
  have hbn : (b : ℝ) ^ n ≤ (b : ℝ) ^ n0 := pow_le_pow_right₀ hb1 hnn0
  have hnn : (n : ℝ) ≤ n0 := by exact_mod_cast hnn0
  have h1 : charLHS b n W0 C ≤ S0 := by
    refine hcr.trans ?_
    rw [hS0]
    have : ∑ m ∈ range (b ^ n), ‖LamF b C m‖ ≤ (b : ℝ) ^ n0 * (n0 * Real.log b) :=
      hsum.trans (mul_le_mul hbn (mul_le_mul_of_nonneg_right hnn hlb) (by positivity)
        (by positivity))
    exact mul_le_mul hD this (sum_nonneg fun _ _ => norm_nonneg _) (Real.exp_pos _).le
  -- `S0 = S0 n^A n^{-A} ≤ S0 n0^A M_f n^{-A}`
  have hpow : (n : ℝ) ^ A * (n : ℝ) ^ (-A) = 1 := by
    rw [← Real.rpow_add hn0]; simp
  have hnA : (n : ℝ) ^ A ≤ (n0 : ℝ) ^ A := Real.rpow_le_rpow hn0.le hnn hA.le
  have hnegA : 0 < (n : ℝ) ^ (-A) := Real.rpow_pos_of_pos hn0 _
  calc charLHS b n W0 C ≤ S0 := h1
    _ = S0 * ((n : ℝ) ^ A * (n : ℝ) ^ (-A)) := by rw [hpow, mul_one]
    _ ≤ S0 * ((n0 : ℝ) ^ A * (n : ℝ) ^ (-A)) := by gcongr
    _ = S0 * (n0 : ℝ) ^ A * 1 * (n : ℝ) ^ (-A) := by ring
    _ ≤ S0 * (n0 : ℝ) ^ A * Mf b n C * (n : ℝ) ^ (-A) := by gcongr

/-- **Packaging**: the quantified nodes give prop:base-endblock-char. -/
theorem char_of_nodes (h : NodesHyp) : Spec_BaseEndblockChar := by
  intro b hb
  obtain ⟨κs, hκs, hb'⟩ := h b hb
  refine ⟨κs, hκs, fun r0 W0 hr0 hcop hW A hA => ?_⟩
  obtain ⟨C0, C1, C2, T0, c, hC0, hC1, hC2, hT0, hc, hK⟩ := hb' r0 W0 hr0 hcop hW
  obtain ⟨CK, hCK, n0, hn0⟩ := hK (2 * (A + C2 + 1)) (2 * (A + C2 + 1) / 2 + 1 + C2 + A)
    (by positivity) (by positivity)
  obtain ⟨K', hK'⟩ := bracket_le C0 C1 C2 T0 c A hC0 hC1 hC2 hT0 hc hA
  obtain ⟨Ks, hKs0, hKs⟩ := small_n_bound hb W0 A hA n0
  refine ⟨Ks + (1 + CK) * |K'|, fun n hn κ hκ C hC => ?_⟩
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hMf0 : 0 ≤ Mf b n C := Nat.cast_nonneg _
  have hpA : 0 < (n : ℝ) ^ (-A) := Real.rpow_pos_of_pos hnR _
  rcases le_or_gt n n0 with hsmall | hlarge
  · have := hKs n hn hsmall κ r0 C hC
    have : 0 ≤ (1 + CK) * |K'| * Mf b n C * (n : ℝ) ^ (-A) := by positivity
    nlinarith
  obtain ⟨d, hd⟩ := hn0 n hlarge.le hn κ hκ C hC
  have hasm := assembly_bound d n hn _ _ C0 C1 C2 T0 c _ CK _ hMf0 hT0 hC1 hd
  have hbr := hK' n hn
  set X := 2 * Real.exp (-(n : ℝ) / 80000) * (n : ℝ) ^ C0
  set Y := (n : ℝ) ^ (1 - 2 * (A + C2 + 1) / 2) * ((n : ℝ) ^ C2 * T0 + 4 * (n : ℝ) ^ (2 : ℝ) *
      Real.exp (-c * Real.sqrt n))
  set Z := (1 + (n : ℝ) ^ (2 * (A + C2 + 1) / 2)) * (C1 * n) *
      ((n : ℝ) ^ C2 * T0 * (n : ℝ) ^ (-(2 * (A + C2 + 1) / 2 + 1 + C2 + A)) +
        4 * (n : ℝ) ^ (2 : ℝ) * Real.exp (-c * Real.sqrt n))
  have hX : 0 ≤ X := by positivity
  have hY : 0 ≤ Y := by positivity
  have hZ : 0 ≤ Z := by positivity
  have hasm' : charLHS b n W0 C ≤ Mf b n C * (X + CK * Y + CK * Z) := by
    refine hasm.trans (le_of_eq ?_); simp only [X, Y, Z]; ring
  have h2 : X + CK * Y + CK * Z ≤ (1 + CK) * (X + Y + Z) := by nlinarith
  have h3 : (1 + CK) * (X + Y + Z) ≤ (1 + CK) * (|K'| * (n : ℝ) ^ (-A)) :=
    mul_le_mul_of_nonneg_left (hbr.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hpA.le))
      (by positivity)
  have h4 : charLHS b n W0 C ≤ (1 + CK) * |K'| * Mf b n C * (n : ℝ) ^ (-A) := by
    calc charLHS b n W0 C ≤ Mf b n C * (X + CK * Y + CK * Z) := hasm'
      _ ≤ Mf b n C * ((1 + CK) * (|K'| * (n : ℝ) ^ (-A))) :=
          mul_le_mul_of_nonneg_left (h2.trans h3) hMf0
      _ = _ := by ring
  have : 0 ≤ Ks * Mf b n C * (n : ℝ) ^ (-A) := by positivity
  nlinarith

/-- Row 4.2 from the nodes (with `LandauSum` discharged in `EBLandau`). -/
theorem char_and_prog_of_nodes (h : NodesHyp) :
    Spec_BaseEndblockChar ∧ Spec_BaseEndblock :=
  ⟨char_of_nodes h, base_endblock_of_char' (char_of_nodes h)⟩

end D1220.EB

namespace D1220.EB

/-- With `B*` concrete: the concrete digital node plus the other seven nodes give `NodesHyp`. -/
theorem nodesHyp_of_digital (hdig : ∀ b r0 : ℕ, 2 ≤ b → Node_DigitalConcrete b r0) (h : NodesHypD) :
    NodesHyp := by
  intro b hb
  obtain ⟨κs, hκs, h1⟩ := h b hb
  refine ⟨κs, hκs, fun r0 W0 hr0 hcop hW => ?_⟩
  obtain ⟨C0, C1, C2, T0, hC0, hC1, hC2, hT0, h2⟩ := h1 r0 W0 hr0 hcop hW
  obtain ⟨c', hc', nd, hnd⟩ := digital_of_concrete (hdig b r0 hb)
  refine ⟨C0, C1, C2, T0, c', hC0, hC1, hC2, hT0, hc', fun K E hK hE => ?_⟩
  obtain ⟨CK, hCK, n0, h3⟩ := h2 K E hK hE
  refine ⟨CK, hCK, max n0 nd, fun n hn hn1 κ hκ C hC => ?_⟩
  obtain ⟨d, m', G, hG, hS, hB, hS1, hmin, hfr, ha, hgood, hin, hbad⟩ :=
    h3 n (le_of_max_le_left hn) hn1 κ hκ C hC
  exact ⟨d, hS1, hmin, hfr, ha, hgood, hin,
    hnd n m' (le_of_max_le_right hn) hn1 G hG hS d hB, hbad⟩

/-- **Rows 4.3 and 4.2 from the concrete digital node and the remaining seven nodes.** -/
theorem rows_of_nodesD (hdig : ∀ b r0 : ℕ, 2 ≤ b → Node_DigitalConcrete b r0) (h : NodesHypD) :
    Spec_BaseEndblockChar ∧ Spec_BaseEndblock :=
  char_and_prog_of_nodes (nodesHyp_of_digital hdig h)

end D1220.EB
