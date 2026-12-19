import DigitSums.H4P.HL.E.T1DensGen

/-!
# T1Dens (size facts): the box scale `M = ⌊A^{-1} H_*'⌋` against `(H_*')^{1/2}`, `N_*`, `N_TZ`

For `0 < κ ≤ 1`, `w → ∞`, `W ≤ log X`: for all large `X`, uniformly in the data,
`A ≥ 2`, `N_* ≥ 1`, `R ≥ 1`, `(H_*')^{1/2} ≤ M`, `1 ≤ (H_*')^{1/2}`, `M^d ≤ N_*`.
(From R15's `inst_facts` with `e = 2/κ + 2`: `W^{2/κ+2} ≤ H_*'`, so `4A² ≤ H_*'`.)
-/

open Finset Filter Real
open H4P.SpecHL H4P.HL2a H4P.HL H4P.HL.C3 H4P.HL.D.R15 H4P.HL.D.R8 H4P.HL.E.R9

namespace H4P.HL.E.T1Dens

theorem two_le_primorial {n : ℕ} (hn : 2 ≤ n) : 2 ≤ primorial n :=
  le_trans (by decide : 2 ≤ primorial 2) (primorial_mono hn)

/-- The deterministic size facts at one point. -/
def SizeFacts (κ : ℝ) (d : ℕ) (w H : ℕ) : Prop :=
  2 ≤ Apar κ w ∧ 1 ≤ Ns d w H ∧ 1 ≤ Rpar κ w H ∧
    (2 * (Hp w H : ℝ)) ^ (1 / 2 : ℝ) ≤ (T1Core.Mbox κ w H : ℝ) ∧
    1 ≤ (2 * (Hp w H : ℝ)) ^ (1 / 2 : ℝ) ∧
    ((T1Core.Mbox κ w H : ℕ) : ℝ) ^ d ≤ (Ns d w H : ℝ)

theorem sizeFacts_ev (κ : ℝ) (hκ : 0 < κ) (hκ1 : κ ≤ 1) (d : ℕ) (hd : 1 ≤ d) (η : ℝ) (hη : 0 < η)
    (w : ℝ → ℕ) (hw : Tendsto w atTop atTop)
    (hWlog : ∀ᶠ X : ℝ in atTop, (primorial (w X) : ℝ) ≤ Real.log X) :
    EvU d η w fun X H _b _r => SizeFacts κ d (w X) H := by
  have hS := R9.sizeOK_of κ hκ.le d hd η hη w hWlog
  unfold SizeOK EvU at hS
  unfold EvU
  set e : ℝ := 2 / κ + 2 with he
  have he0 : 0 ≤ e := by positivity
  filter_upwards [hWlog, ev_logs η hη e, hw.eventually_ge_atTop 2, hS] with X hWX hlogs hw2 hSX
  intro H b r hv
  obtain ⟨-, -, hR1, hN1⟩ := hSX H b r hv
  obtain ⟨hlog, h2, h3⟩ := hlogs
  obtain ⟨hH1, hH2, -⟩ := hv
  obtain ⟨-, -, -, hHp3, hWe, -, -⟩ :=
    inst_facts d hd X η e he0 (w X) H hlog h2 h3 hWX hH1 hH2
  set W : ℝ := (primorial (w X) : ℝ) with hW
  have hW2 : (2 : ℝ) ≤ W := by rw [hW]; exact_mod_cast two_le_primorial hw2
  have hW0 : 0 < W := by linarith
  set A := Apar κ (w X) with hA
  have hAW : A = W ^ (1 / κ) := rfl
  have h1k : 1 ≤ 1 / κ := by rw [le_div_iff₀ hκ]; linarith
  have hA2 : 2 ≤ A := by
    rw [hAW]
    calc (2 : ℝ) ≤ W := hW2
      _ = W ^ (1 : ℝ) := (Real.rpow_one W).symm
      _ ≤ W ^ (1 / κ) := Real.rpow_le_rpow_of_exponent_le (by linarith) h1k
  have hA0 : 0 < A := by linarith
  set Y : ℝ := 2 * (Hp (w X) H : ℝ) with hY
  have hY6 : 6 ≤ Y := by
    have : (3 : ℝ) ≤ Hp (w X) H := by exact_mod_cast hHp3
    rw [hY]; linarith
  -- `4 A² ≤ Y`
  have h4A : 4 * A ^ 2 ≤ Y := by
    have hA2' : A ^ 2 = W ^ (2 / κ) := by
      rw [hAW, ← Real.rpow_natCast, ← Real.rpow_mul hW0.le]; congr 1; push_cast; ring
    have hWe' : W ^ e = W ^ (2 / κ) * W ^ (2 : ℝ) := by rw [he, Real.rpow_add hW0]
    have hW22 : (4 : ℝ) ≤ W ^ (2 : ℝ) := by
      rw [Real.rpow_two]; nlinarith
    have hpos : 0 ≤ W ^ (2 / κ) := by positivity
    calc 4 * A ^ 2 = W ^ (2 / κ) * 4 := by rw [hA2']; ring
      _ ≤ W ^ (2 / κ) * W ^ (2 : ℝ) := mul_le_mul_of_nonneg_left hW22 hpos
      _ = W ^ e := hWe'.symm
      _ ≤ Y := hWe
  set sY : ℝ := Y ^ (1 / 2 : ℝ) with hsY
  have hsY' : sY = Real.sqrt Y := by rw [hsY, Real.sqrt_eq_rpow]
  have hsY1 : 1 ≤ sY := by
    rw [hsY']; rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
  have hsYsq : sY * sY = Y := by rw [hsY']; exact Real.mul_self_sqrt (by linarith)
  have h2A : 2 * A ≤ sY := by
    rw [hsY', Real.le_sqrt (by linarith) (by linarith)]; nlinarith
  set y : ℝ := A⁻¹ * Y with hy
  have hy2 : 2 * sY ≤ y := by
    rw [hy, ← hsYsq, inv_mul_eq_div, le_div_iff₀ hA0]; nlinarith
  have hyY : y ≤ Y := by
    rw [hy, inv_mul_le_iff₀ hA0]; nlinarith
  have hMb : (T1Core.Mbox κ (w X) H : ℝ) = (⌊y⌋₊ : ℝ) := rfl
  have hfl1 : y - 1 ≤ (⌊y⌋₊ : ℝ) := by have := Nat.lt_floor_add_one y; linarith
  have hfl2 : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le (by linarith)
  refine ⟨hA2, hN1, hR1, ?_, hsY1, ?_⟩
  · rw [hMb]; linarith
  · rw [hMb, R8b.Ns_cast]
    have hMY : (⌊y⌋₊ : ℝ) ^ d ≤ Y ^ d := pow_le_pow_left₀ (Nat.cast_nonneg _) (hfl2.trans hyY) d
    have hW1 : (1 : ℝ) ≤ W ^ (d - 1) := one_le_pow₀ (by linarith)
    calc (⌊y⌋₊ : ℝ) ^ d ≤ Y ^ d := hMY
      _ = 1 * Y ^ d := (one_mul _).symm
      _ ≤ W ^ (d - 1) * Y ^ d := mul_le_mul_of_nonneg_right hW1 (by positivity)

end H4P.HL.E.T1Dens
