import Mathlib
import DigitSums.H1.D1220.EBMinor

/-!
# D1220.EB — `Node_ArcsUnit`: the major-arc weight lies in `[0,1]` once `4P² < N`
-/

open Finset
open scoped BigOperators Classical

noncomputable section

namespace D1220.EB

lemma bump_ne_zero_le {w : ℝ → ℝ} (hw : IsBump w) {x : ℝ} (hx : w x ≠ 0) : |x| ≤ 2 := by
  by_contra h
  exact hx (hw.2.2 x (lt_of_not_ge h))

/-- Two arcs with a common point of nonzero weight are the same arc. -/
lemma arc_unique {w : ℝ → ℝ} (hw : IsBump w) {P N : ℕ} (hPN : 4 * P ^ 2 < N) (α : ℝ)
    {v1 a1 v2 a2 : ℕ} (hv1 : 1 ≤ v1) (hv2 : 1 ≤ v2) (hv1P : v1 ≤ P) (hv2P : v2 ≤ P)
    (hc1 : Nat.Coprime a1 v1) (hc2 : Nat.Coprime a2 v2)
    (h1 : w ((v1 : ℝ) * N * (α - (a1 : ℝ) / v1) / P) ≠ 0)
    (h2 : w ((v2 : ℝ) * N * (α - (a2 : ℝ) / v2) / P) ≠ 0) : v1 = v2 ∧ a1 = a2 := by
  have hP : 1 ≤ P := hv1.trans hv1P
  have hPr : (0 : ℝ) < P := by exact_mod_cast hP
  have hNr : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by nlinarith)
  have hv1r : (0 : ℝ) < v1 := by exact_mod_cast hv1
  have hv2r : (0 : ℝ) < v2 := by exact_mod_cast hv2
  have b1 := bump_ne_zero_le hw h1
  have b2 := bump_ne_zero_le hw h2
  -- `|v1 N (α − a1/v1)| ≤ 2P`, i.e. `|v1 α − a1| ≤ 2P/N`
  have e1 : |(v1 : ℝ) * α - a1| * N ≤ 2 * P := by
    have : (v1 : ℝ) * N * (α - (a1 : ℝ) / v1) / P = ((v1 : ℝ) * α - a1) * N / P := by
      field_simp
    rw [this, abs_div, abs_mul, abs_of_pos hNr, abs_of_pos hPr, div_le_iff₀ hPr] at b1
    linarith
  have e2 : |(v2 : ℝ) * α - a2| * N ≤ 2 * P := by
    have : (v2 : ℝ) * N * (α - (a2 : ℝ) / v2) / P = ((v2 : ℝ) * α - a2) * N / P := by
      field_simp
    rw [this, abs_div, abs_mul, abs_of_pos hNr, abs_of_pos hPr, div_le_iff₀ hPr] at b2
    linarith
  -- `a1 v2 − a2 v1 = v1 (v2 α − a2) − v2 (v1 α − a1)`
  have hint : |((a1 * v2 : ℕ) : ℝ) - ((a2 * v1 : ℕ) : ℝ)| < 1 := by
    have hid : ((a1 * v2 : ℕ) : ℝ) - ((a2 * v1 : ℕ) : ℝ) =
        (v1 : ℝ) * ((v2 : ℝ) * α - a2) - (v2 : ℝ) * ((v1 : ℝ) * α - a1) := by push_cast; ring
    rw [hid]
    have hP2 : ((4 * P ^ 2 : ℕ) : ℝ) < N := by exact_mod_cast hPN
    push_cast at hP2
    have hv1P' : (v1 : ℝ) ≤ P := by exact_mod_cast hv1P
    have hv2P' : (v2 : ℝ) ≤ P := by exact_mod_cast hv2P
    have t : |(v1 : ℝ) * ((v2 : ℝ) * α - a2) - (v2 : ℝ) * ((v1 : ℝ) * α - a1)| * N ≤
        (v1 : ℝ) * (2 * P) + (v2 : ℝ) * (2 * P) := by
      calc |(v1 : ℝ) * ((v2 : ℝ) * α - a2) - (v2 : ℝ) * ((v1 : ℝ) * α - a1)| * N
          ≤ ((v1 : ℝ) * |(v2 : ℝ) * α - a2| + (v2 : ℝ) * |(v1 : ℝ) * α - a1|) * N := by
            gcongr
            refine (abs_sub _ _).trans ?_
            rw [abs_mul, abs_mul, abs_of_pos hv1r, abs_of_pos hv2r]
        _ = (v1 : ℝ) * (|(v2 : ℝ) * α - a2| * N) + (v2 : ℝ) * (|(v1 : ℝ) * α - a1| * N) := by ring
        _ ≤ (v1 : ℝ) * (2 * P) + (v2 : ℝ) * (2 * P) := by gcongr
    have t2 : (v1 : ℝ) * (2 * P) + (v2 : ℝ) * (2 * P) ≤ 4 * (P : ℝ) ^ 2 := by nlinarith
    by_contra hc
    have hc' := le_of_not_gt hc
    have : (1 : ℝ) * N ≤ 4 * (P : ℝ) ^ 2 := by
      calc (1 : ℝ) * N ≤ |(v1 : ℝ) * ((v2 : ℝ) * α - a2) - (v2 : ℝ) * ((v1 : ℝ) * α - a1)| * N :=
            mul_le_mul_of_nonneg_right hc' hNr.le
        _ ≤ _ := t.trans t2
    linarith
  have heq : a1 * v2 = a2 * v1 := by
    have hz : |(((a1 * v2 : ℕ) : ℤ) - ((a2 * v1 : ℕ) : ℤ) : ℤ)| < 1 := by
      have : ((|(((a1 * v2 : ℕ) : ℤ) - ((a2 * v1 : ℕ) : ℤ) : ℤ)| : ℤ) : ℝ) < 1 := by
        push_cast at hint ⊢; exact hint
      exact_mod_cast this
    have : (((a1 * v2 : ℕ) : ℤ) - ((a2 * v1 : ℕ) : ℤ) : ℤ) = 0 := by
      rw [abs_lt] at hz; omega
    omega
  have hd1 : v1 ∣ v2 := by
    have : v1 ∣ a1 * v2 := ⟨a2, by rw [heq]; ring⟩
    exact (Nat.Coprime.symm hc1).dvd_of_dvd_mul_left this
  have hd2 : v2 ∣ v1 := by
    have : v2 ∣ a2 * v1 := ⟨a1, by rw [← heq]; ring⟩
    exact (Nat.Coprime.symm hc2).dvd_of_dvd_mul_left this
  have hv : v1 = v2 := Nat.dvd_antisymm hd1 hd2
  subst hv
  refine ⟨rfl, ?_⟩
  exact Nat.eq_of_mul_eq_mul_right (by omega) heq

/-- **`0 ≤ W ≤ 1`** for an admissible bump once `4P² < N`. -/
theorem majW_unit {w : ℝ → ℝ} (hw : IsBump w) {P N : ℕ} (hPN : 4 * P ^ 2 < N) (α : ℝ) :
    0 ≤ majW w P N α ∧ majW w P N α ≤ 1 := by
  unfold majW
  refine ⟨sum_nonneg fun v _ => sum_nonneg fun a _ => (hw.1 _).1, ?_⟩
  by_cases hex : ∃ v ∈ Icc 1 P, ∃ a ∈ (Icc 0 v).filter (fun a => Nat.Coprime a v),
      w ((v : ℝ) * N * (α - (a : ℝ) / v) / P) ≠ 0
  · obtain ⟨v0, hv0, a0, ha0, hne⟩ := hex
    have hv0' := mem_Icc.1 hv0
    have hc0 := (mem_filter.1 ha0).2
    rw [sum_eq_single v0]
    · rw [sum_eq_single a0]
      · exact (hw.1 _).2
      · intro a ha hne'
        by_contra hz
        exact hne' (arc_unique hw hPN α (mem_Icc.1 (hv0)).1 hv0'.1 hv0'.2 hv0'.2
          (mem_filter.1 ha).2 hc0 hz hne).2
      · intro h; exact absurd ha0 h
    · intro v hv hvne
      refine sum_eq_zero fun a ha => ?_
      by_contra hz
      have hv' := mem_Icc.1 hv
      exact hvne (arc_unique hw hPN α hv'.1 hv0'.1 hv'.2 hv0'.2 (mem_filter.1 ha).2 hc0 hz hne).1
    · intro h; exact absurd hv0 h
  · push Not at hex
    rw [sum_eq_zero fun v hv => sum_eq_zero fun a ha => hex v hv a ha]
    norm_num

/-- `Node_ArcsUnit` holds for every admissible bump once `4P² < b^n`. -/
theorem arcsUnit {w : ℝ → ℝ} (hw : IsBump w) (b n : ℕ) (h : 4 * Pn n ^ 2 < b ^ n) :
    Node_ArcsUnit w b n := fun _ _ => majW_unit hw h _

lemma four_Pn_sq_lt {b n : ℕ} (hb : 2 ≤ b) (hn : 3 ≤ n) : 4 * Pn n ^ 2 < b ^ n := by
  have hP : (Pn n : ℝ) ≤ Real.exp ((n : ℝ) / 10000) :=
    Nat.floor_le (Real.exp_pos _).le
  have hP0 : (0 : ℝ) ≤ Pn n := Nat.cast_nonneg _
  have hsq : (Pn n : ℝ) ^ 2 ≤ Real.exp ((n : ℝ) / 5000) := by
    calc (Pn n : ℝ) ^ 2 ≤ Real.exp ((n : ℝ) / 10000) ^ 2 := by gcongr
      _ = Real.exp ((n : ℝ) / 5000) := by rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  have hl2 := Real.log_two_gt_d9
  have hnr : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have h2n : (2 : ℝ) ^ n = Real.exp (n * Real.log 2) := by
    rw [Real.exp_natCast_mul, Real.exp_log (by norm_num)]
  have h4 : (4 : ℝ) = Real.exp (2 * Real.log 2) := by
    rw [show (2 : ℝ) * Real.log 2 = ((2 : ℕ) : ℝ) * Real.log 2 by norm_num, Real.exp_natCast_mul,
      Real.exp_log (by norm_num)]; norm_num
  have hlt : 4 * Real.exp ((n : ℝ) / 5000) < (2 : ℝ) ^ n := by
    rw [h2n, h4, ← Real.exp_add, Real.exp_lt_exp]; nlinarith
  have hb2 : (2 : ℝ) ^ n ≤ (b : ℝ) ^ n := by
    gcongr; exact_mod_cast hb
  have : (4 * Pn n ^ 2 : ℝ) < (b : ℝ) ^ n := by nlinarith
  exact_mod_cast this

/-- `NodesHypM` without `Node_ArcsUnit` (now proved, `majW_unit`). -/
def NodesHypM' : Prop :=
  ∀ b : ℕ, 2 ≤ b → ∃ κs : ℝ, 0 < κs ∧ ∃ w : ℝ → ℝ, IsBump w ∧
    ∀ r0 W0 : ℕ, 1 ≤ r0 → Nat.Coprime r0 b → RadMultiple b r0 W0 →
    ∃ Cc C1 C2 T0 : ℝ, 0 ≤ Cc ∧ 0 ≤ C1 ∧ 0 ≤ C2 ∧ 0 ≤ T0 ∧
    ∀ K E : ℝ, 0 < K → 0 < E → ∃ CK : ℝ, 0 ≤ CK ∧ ∃ n0 : ℕ,
      ∀ n : ℕ, n0 ≤ n → 1 ≤ n → ∀ κ : ℝ, κ ≤ κs → ∀ C : DigitSums.H1.EndBlock.TwCyl,
        IsTwEndBlock b n κ r0 C →
        Lit_VinogradovShift w b n Cc ∧ Node_SampledL1 b n C Cc ∧
        ∃ (d : CMData) (m' : ℕ) (G : ℕ → DigitSums.H1.EndBlock.TwCyl),
          (∀ u, IsSubcell b n r0 m' (G u)) ∧
          (∀ u v, SameInterior n m' (G u) (G v)) ∧ d.Bstar = BstarFam b r0 n m' G ∧
          Node_MajorSplit d w b n W0 C ∧ Node_Freeze d n (Mf b n C) (2 * Cc) ∧
          Node_aBound d n C1 ∧ Lit_LeafGood d n K CK ∧ Node_Inner d n (Mf b n C) C2 T0 ∧
          Lit_BadConductor d n E

theorem nodesHypM_of_M' (h : NodesHypM') : NodesHypM := by
  intro b hb
  obtain ⟨κs, hκs, w, hw, h1⟩ := h b hb
  refine ⟨κs, hκs, w, hw, fun r0 W0 hr0 hcop hW => ?_⟩
  obtain ⟨Cc, C1, C2, T0, hCc, hC1, hC2, hT0, h2⟩ := h1 r0 W0 hr0 hcop hW
  refine ⟨Cc, C1, C2, T0, hCc, hC1, hC2, hT0, fun K E hK hE => ?_⟩
  obtain ⟨CK, hCK, n0, h3⟩ := h2 K E hK hE
  refine ⟨CK, hCK, max n0 3, fun n hn hn1 κ hκ C hC => ?_⟩
  obtain ⟨hV, hL, rest⟩ := h3 n (le_of_max_le_left hn) hn1 κ hκ C hC
  exact ⟨arcsUnit hw b n (four_Pn_sq_lt hb (le_of_max_le_right hn)), hV, hL, rest⟩

/-- **Rows 4.3 and 4.2** from `Node_DigitalConcrete` and `NodesHypM'`. -/
theorem rows_of_nodesM' (hdig : ∀ b r0 : ℕ, 2 ≤ b → Node_DigitalConcrete b r0) (h : NodesHypM') :
    Spec_BaseEndblockChar ∧ Spec_BaseEndblock :=
  rows_of_nodesM hdig (nodesHypM_of_M' h)

end D1220.EB
