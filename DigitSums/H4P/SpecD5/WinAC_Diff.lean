import DigitSums.H4P.SpecD5.WinAC_Fourier

/-!
# H4P.SpecD5.WinAC_Diff — `lem:appJ-diff` (Paper 4 v8, App. L, l.1476–1485)

With `n = b^L`, `g_L(w) = e(γ s_b(w))` on `ℤ/nℤ` (`gL`), `F_D(w) = g_L(w + D) \overline{g_L(w)}`:
its normalised DFT is `\widehat{F_D}(s) = Phi gL D s` (definitional), and
* `E_D |\widehat{F_D}(s)|² = ∑_{s₁} |ĝ_L(s₁)|² |ĝ_L(s₁ - s)|² ≤ sup_{s'} |ĝ_L(s')|²`,
* `∑_s |\widehat{F_D}(s)|² = 1`.
Also the bridge `psiHat gL s = ghat b γ L s.val` and the sup bound of `lem:appJ-sup` in this
notation. No `sorry`.
-/

open Finset

namespace H4P.SpecD5.WinAC

open H4P.SpecD5.WinAC.Fourier

/-- `g_L` on `ℤ/b^Lℤ`: `w ↦ e(γ s_b(w))`, `w ∈ [0, b^L)`. -/
noncomputable def gL (b : ℕ) (γ : ℝ) (L : ℕ) : ZMod (b ^ L) → ℂ :=
  fun w => H4P.SpecD5.gDig b γ (w.val : ℤ)

lemma norm_gL (b : ℕ) (γ : ℝ) (L : ℕ) (w : ZMod (b ^ L)) : ‖gL b γ L w‖ = 1 := by
  unfold gL H4P.SpecD5.gDig
  exact norm_e _

/-- `\widehat{F_D}(s) = n⁻¹ ∑_w g_L(w + D) \overline{g_L(w)} e(-sw/n)`: this is `Phi (gL) D s`. -/
noncomputable def FDhat (b : ℕ) (γ : ℝ) (L : ℕ) [NeZero (b ^ L)] (D s : ZMod (b ^ L)) : ℂ :=
  Phi (gL b γ L) D s

/-- **`lem:appJ-diff`**, first part: `E_D |F̂_D(s)|² = ∑_{s₁} |ĝ(s₁)|² |ĝ(s₁ - s)|²`. -/
theorem appJ_diff_eq (b : ℕ) (γ : ℝ) (L : ℕ) [NeZero (b ^ L)] (s : ZMod (b ^ L)) :
    (1 / ((b ^ L : ℕ) : ℝ)) * ∑ D : ZMod (b ^ L), ‖FDhat b γ L D s‖ ^ 2 =
      ∑ s₁ : ZMod (b ^ L), ‖psiHat (gL b γ L) s₁‖ ^ 2 * ‖psiHat (gL b γ L) (s₁ - s)‖ ^ 2 :=
  lem_allbase_phi_parseval_x (Nat.pos_of_ne_zero (NeZero.ne _)) _ s

/-- **`lem:appJ-diff`**, the bound: `E_D |F̂_D(s)|² ≤ M` whenever `|ĝ(s')|² ≤ M` for all `s'`. -/
theorem appJ_diff_le (b : ℕ) (γ : ℝ) (L : ℕ) [NeZero (b ^ L)] (s : ZMod (b ^ L)) (M : ℝ)
    (hM : ∀ r : ZMod (b ^ L), ‖psiHat (gL b γ L) r‖ ^ 2 ≤ M) :
    (1 / ((b ^ L : ℕ) : ℝ)) * ∑ D : ZMod (b ^ L), ‖FDhat b γ L D s‖ ^ 2 ≤ M :=
  lem_allbase_phi_parseval_bound (Nat.pos_of_ne_zero (NeZero.ne _)) _ (norm_gL b γ L) s M hM

/-- **`lem:appJ-diff`**, second part: `∑_s |F̂_D(s)|² = 1` for every `D`. -/
theorem appJ_diff_sum (b : ℕ) (γ : ℝ) (L : ℕ) [NeZero (b ^ L)] (D : ZMod (b ^ L)) :
    ∑ s : ZMod (b ^ L), ‖FDhat b γ L D s‖ ^ 2 = 1 :=
  lem_allbase_phi_parseval_b (Nat.pos_of_ne_zero (NeZero.ne _)) _ (norm_gL b γ L) D

/-- Bridge: `psiHat gL s = ghat b γ L s.val` (the DFT of `WindowSup`/`AppM`). -/
theorem psiHat_gL_eq_ghat (b : ℕ) (γ : ℝ) (L : ℕ) [NeZero (b ^ L)] (s : ZMod (b ^ L)) :
    psiHat (gL b γ L) s = H4P.SpecD5.ghat b γ L (s.val : ℤ) := by
  have hB : 0 < b ^ L := Nat.pos_of_ne_zero (NeZero.ne _)
  unfold psiHat H4P.SpecD5.ghat
  have hc : ((b ^ L : ℕ) : ℂ) = (b : ℂ) ^ L := by push_cast; rfl
  rw [hc]
  congr 1
  refine Finset.sum_nbij (fun x : ZMod (b ^ L) => x.val) ?_ ?_ ?_ ?_
  · intro x _; exact Finset.mem_range.mpr x.val_lt
  · intro x1 _ x2 _ heq; exact (ZMod.val_injective _) heq
  · intro k hk
    refine ⟨(k : ZMod (b ^ L)), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hk)⟩
  · intro x _
    have hxlt := x.val_lt
    rw [Nat.mod_eq_of_lt hxlt]
    unfold gL H4P.SpecD5.gDig
    congr 1
    rw [eZMod, ← e_neg]
    -- (s*x).val = (s.val * x.val) % b^L
    rw [ZMod.val_mul]
    set q := s.val * x.val / b ^ L
    have hdm : b ^ L * q + s.val * x.val % b ^ L = s.val * x.val := Nat.div_add_mod _ _
    have hBr : ((b ^ L : ℕ) : ℝ) ≠ 0 := by positivity
    have hreal : -(((s.val * x.val % b ^ L : ℕ) : ℝ) / ((b ^ L : ℕ) : ℝ)) =
        -((x.val : ℝ) * ((s.val : ℤ) : ℝ) / ((b : ℝ) ^ L)) + ((q : ℤ) : ℝ) := by
      have h1 : ((s.val * x.val % b ^ L : ℕ) : ℝ) = (s.val : ℝ) * x.val - ((b ^ L : ℕ) : ℝ) * q := by
        have : ((b ^ L * q + s.val * x.val % b ^ L : ℕ) : ℝ) = ((s.val * x.val : ℕ) : ℝ) := by
          rw [hdm]
        push_cast at this ⊢; linarith
      rw [h1]
      have hb : ((b ^ L : ℕ) : ℝ) = (b : ℝ) ^ L := by push_cast; rfl
      rw [hb] at hBr ⊢
      push_cast
      field_simp
      ring
    rw [hreal, e_add, e_int, mul_one]; rfl

/-- `lem:appJ-sup` in this notation: `|ĝ_L(s)|² ≤ (9/8) n^{-σ^*}`. -/
theorem psiHat_gL_sq_le (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (L : ℕ) [NeZero (b ^ L)] (s : ZMod (b ^ L)) :
    ‖psiHat (gL b γ L) s‖ ^ 2 ≤ 9 / 8 * ((b : ℝ) ^ L) ^ (-(H4P.SpecD5.sigmaStar b γ)) := by
  rw [psiHat_gL_eq_ghat]
  exact (H4P.SpecD5.WindowSup.appJ_sup_full b hb γ L _).2.2

/-- **`lem:appJ-diff`** combined with **`lem:appJ-sup`**:
`E_D |F̂_D(s)|² ≤ (9/8) n^{-σ^*}`. -/
theorem appJ_diff_sup (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (L : ℕ) [NeZero (b ^ L)] (s : ZMod (b ^ L)) :
    (1 / ((b ^ L : ℕ) : ℝ)) * ∑ D : ZMod (b ^ L), ‖FDhat b γ L D s‖ ^ 2 ≤
      9 / 8 * ((b : ℝ) ^ L) ^ (-(H4P.SpecD5.sigmaStar b γ)) :=
  appJ_diff_le b γ L s _ (psiHat_gL_sq_le b hb γ L)

end H4P.SpecD5.WinAC
