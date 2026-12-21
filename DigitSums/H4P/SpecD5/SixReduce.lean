import DigitSums.H4P.SpecD5.SixElem

/-!
# H4P.SpecD5.SixReduce — reductions inside the statement of Theorem `six-start`

* `six_start_of_abs` : the second sentence of `six-start` (normalisation `r/|I|` for
  `|I| ≥ X/(2L^C)`) follows from the first (normalisation `1/X`) applied with `A + 2C`.
  So `Spec_six_start` is equivalent to its first conjunct `Spec_six_start_abs`.
* `admissible_card_*` : the admissible residue classes of the `d = 7` application.
-/

open Finset Filter

namespace H4P.SpecD5.Six

open H4P.SpecHL

/-- The first conjunct of `Spec_six_start` (normalisation `1/X`). -/
def Spec_six_start_abs : Prop :=
  ∀ θ : ℝ, 0 ≤ θ → θ < 1 / 3 → AllCenterL2 θ →
  ∀ d : ℕ, 2 ≤ d → ∀ η : ℝ, θ < η → η ≤ 1 / (d : ℝ) → ∀ s : ℝ, 1 ≤ s →
  ∀ A : ℝ, 0 < A → ∀ C : ℝ, 0 ≤ C →
    ∃ K X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∀ H : ℕ, X ^ η ≤ (H : ℝ) → (H : ℝ) ≤ X ^ (1 / (d : ℝ)) →
      lsNorm H s (startSup d X C) ≤ K * Real.log X ^ (-A)

theorem sel_finite (X C : ℝ) : Finite (Sel X C) := by
  have hsub : {σ : ℕ × ℕ × ℕ × ℕ | Selector X C σ} ⊆
      Set.Iic (⌊2 * X⌋₊ + ⌈Real.log X ^ C⌉₊, ⌊2 * X⌋₊ + ⌈Real.log X ^ C⌉₊,
        ⌊2 * X⌋₊ + ⌈Real.log X ^ C⌉₊, ⌊2 * X⌋₊ + ⌈Real.log X ^ C⌉₊) := by
    rintro ⟨r, a, u, v⟩ ⟨h1, h2, h3, h4, h5, h6⟩
    dsimp only at h1 h2 h3 h4 h5 h6
    have hr : r ≤ ⌈Real.log X ^ C⌉₊ := by
      have := Nat.le_ceil (Real.log X ^ C)
      exact_mod_cast h2.trans this
    simp only [Set.mem_Iic, Prod.mk_le_mk]
    refine ⟨by omega, by omega, by omega, by omega⟩
  exact (Set.Finite.subset (Set.finite_Iic _) hsub).to_subtype

theorem startNum_nonneg (d h : ℕ) (X : ℝ) (hX : 3 ≤ X) (σ : ℕ × ℕ × ℕ × ℕ) :
    0 ≤ startNum d h X σ := by
  have hL : 0 ≤ Real.log X := by
    have : (1 : ℝ) ≤ X := by linarith
    exact Real.log_nonneg this
  unfold startNum
  positivity

theorem startSup_nonneg (d : ℕ) (X C : ℝ) (hX : 3 ≤ X) (h : ℕ) : 0 ≤ startSup d X C h :=
  Real.iSup_nonneg fun σ => div_nonneg (startNum_nonneg d h X hX _) (by linarith)

theorem startSupRel_le (d : ℕ) (X C : ℝ) (hX : 3 ≤ X) (h : ℕ) :
    0 ≤ startSupRel d X C h ∧
      startSupRel d X C h ≤ 2 * Real.log X ^ (2 * C) * startSup d X C h := by
  haveI := sel_finite X C
  have hL : 1 ≤ Real.log X := by
    have h3 : Real.exp 1 ≤ 3 := by
      have := Real.exp_one_lt_d9; linarith
    rw [Real.le_log_iff_exp_le (by linarith)]; linarith
  have hLC : 0 < Real.log X ^ C := Real.rpow_pos_of_pos (by linarith) _
  have hX0 : 0 < X := by linarith
  have hsup := startSup_nonneg d X C hX h
  have hrhs : 0 ≤ 2 * Real.log X ^ (2 * C) * startSup d X C h :=
    mul_nonneg (by have := Real.rpow_pos_of_pos (show 0 < Real.log X by linarith) (2 * C); linarith)
      hsup
  have hterm : ∀ σ : Sel X C,
      0 ≤ (if X ≤ 2 * Real.log X ^ C * ((σ.1.2.2.2 : ℝ) - σ.1.2.2.1) then
        (σ.1.1 : ℝ) * startNum d h X σ.1 / ((σ.1.2.2.2 : ℝ) - σ.1.2.2.1) else 0) ∧
      (if X ≤ 2 * Real.log X ^ C * ((σ.1.2.2.2 : ℝ) - σ.1.2.2.1) then
        (σ.1.1 : ℝ) * startNum d h X σ.1 / ((σ.1.2.2.2 : ℝ) - σ.1.2.2.1) else 0) ≤
        2 * Real.log X ^ (2 * C) * startSup d X C h := by
    intro σ
    split_ifs with hc
    · have hI : 0 < ((σ.1.2.2.2 : ℝ) - σ.1.2.2.1) := by
        by_contra hneg
        push Not at hneg
        nlinarith
      have hnum := startNum_nonneg d h X hX σ.1
      have hr : (σ.1.1 : ℝ) ≤ Real.log X ^ C := σ.2.2.1
      have hle : startNum d h X σ.1 / X ≤ startSup d X C h :=
        le_ciSup (Finite.bddAbove_range (fun σ : Sel X C => startNum d h X σ.1 / X)) σ
      refine ⟨by positivity, ?_⟩
      have hmul : Real.log X ^ (2 * C) = Real.log X ^ C * Real.log X ^ C := by
        rw [← Real.rpow_add (by linarith)]; ring_nf
      rw [hmul, div_le_iff₀ hI]
      have h1 : startNum d h X σ.1 ≤ X * startSup d X C h := by
        rwa [div_le_iff₀ hX0, mul_comm] at hle
      calc (σ.1.1 : ℝ) * startNum d h X σ.1
          ≤ Real.log X ^ C * (X * startSup d X C h) :=
            mul_le_mul hr h1 hnum hLC.le
        _ ≤ Real.log X ^ C * (2 * Real.log X ^ C * ((σ.1.2.2.2 : ℝ) - σ.1.2.2.1)
              * startSup d X C h) := by
            apply mul_le_mul_of_nonneg_left _ hLC.le
            exact mul_le_mul_of_nonneg_right hc hsup
        _ = 2 * (Real.log X ^ C * Real.log X ^ C) * startSup d X C h *
              ((σ.1.2.2.2 : ℝ) - σ.1.2.2.1) := by ring
    · exact ⟨le_refl _, hrhs⟩
  exact ⟨Real.iSup_nonneg fun σ => (hterm σ).1, Real.iSup_le (fun σ => (hterm σ).2) hrhs⟩

theorem six_start_of_abs : Spec_six_start_abs → Spec_six_start := by
  intro hab θ hθ0 hθ1 hL d hd η hη1 hη2 s hs A hA C hC
  obtain ⟨K, X₀, hK⟩ := hab θ hθ0 hθ1 hL d hd η hη1 hη2 s hs (A + 2 * C) (by linarith) C hC
  refine ⟨2 * K, max X₀ 3, fun X hX H h1 h2 => ?_⟩
  have hX3 : 3 ≤ X := le_trans (le_max_right _ _) hX
  have hKX := hK X (le_trans (le_max_left _ _) hX) H h1 h2
  have hLg : 1 ≤ Real.log X := by
    have h3 : Real.exp 1 ≤ 3 := by
      have := Real.exp_one_lt_d9; linarith
    rw [Real.le_log_iff_exp_le (by linarith)]; linarith
  have hLpos : 0 < Real.log X := by linarith
  have hnn := lsNorm_nonneg H s (startSup d X C)
  have hpow : 0 < Real.log X ^ (-(A + 2 * C)) := Real.rpow_pos_of_pos hLpos _
  have hK0 : 0 ≤ K := by
    by_contra hneg
    push Not at hneg
    nlinarith
  have hmono : Real.log X ^ (-(A + 2 * C)) ≤ Real.log X ^ (-A) :=
    Real.rpow_le_rpow_of_exponent_le hLg (by linarith)
  have hpowA : 0 < Real.log X ^ (-A) := Real.rpow_pos_of_pos hLpos _
  constructor
  · calc lsNorm H s (startSup d X C) ≤ K * Real.log X ^ (-(A + 2 * C)) := hKX
      _ ≤ K * Real.log X ^ (-A) := mul_le_mul_of_nonneg_left hmono hK0
      _ ≤ 2 * K * Real.log X ^ (-A) := by nlinarith
  · have hrel : lsNorm H s (startSupRel d X C) ≤
        lsNorm H s (fun h => 2 * Real.log X ^ (2 * C) * startSup d X C h) := by
      apply lsNorm_mono H s hs
      intro h
      obtain ⟨a0, a1⟩ := startSupRel_le d X C hX3 h
      rw [abs_of_nonneg a0, abs_of_nonneg (le_trans a0 a1)]
      exact a1
    rw [lsNorm_const_mul H s hs _ (by positivity) _] at hrel
    have hCpos : 0 < Real.log X ^ (2 * C) := Real.rpow_pos_of_pos hLpos _
    have heq : Real.log X ^ (2 * C) * Real.log X ^ (-(A + 2 * C)) = Real.log X ^ (-A) := by
      rw [← Real.rpow_add hLpos]; ring_nf
    calc lsNorm H s (startSupRel d X C)
        ≤ 2 * Real.log X ^ (2 * C) * lsNorm H s (startSup d X C) := hrel
      _ ≤ 2 * Real.log X ^ (2 * C) * (K * Real.log X ^ (-(A + 2 * C))) :=
          mul_le_mul_of_nonneg_left hKX (by positivity)
      _ = 2 * K * Real.log X ^ (-A) := by rw [← heq]; ring

/-! ### The `d = 7` admissible classes -/

/-- `{0} ∪ {h, h², …, h^d}` read in `ZMod p` (the set whose size is `ν_p(h)`). -/
def admissibleZ (d p : ℕ) [NeZero p] : Finset (ZMod p) :=
  univ.filter fun h : ZMod p =>
    ((range (d + 1)).image (fun j => if j = 0 then (0 : ZMod p) else h ^ j)).card < p

theorem nu_eq_card (d h p : ℕ) :
    nu d h p = ((range (d + 1)).image
      (fun j => if j = 0 then (0 : ZMod p) else (h : ZMod p) ^ j)).card := by
  unfold nu
  congr 1
  refine Finset.image_congr fun j _ => ?_
  by_cases hj : j = 0 <;> simp [shift, hj]

theorem admissible_card_2 : (admissibleZ 7 2).card = 1 := by decide
theorem admissible_card_3 : (admissibleZ 7 3).card = 2 := by decide
theorem admissible_card_5 : (admissibleZ 7 5).card = 3 := by decide
theorem admissible_card_7 : (admissibleZ 7 7).card = 5 := by decide

end H4P.SpecD5.Six
