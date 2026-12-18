import DigitSums.H4P.HL.D.G6_NonStationary
import DigitSums.H4P.HL.D.G9_MainL2

/-!
# Node G6 (Case 1 of `lem:grh-L2`, v7.1 l.222–226): assembly — PROVED

Paper: `final-papers/v7.1/H4-final-v7.1.tex`, l.217–226. From the analytic core in
`G6_NonStationary.lean` (`pole_bound`, `zero_bound`), GRH and the local zero count
`Inputs.RvM_LocalCount`, we prove (OURS):

* `far_geom`: for `ξ` in the window (`|ξ − λ| ≤ |λ|/4`) and a zero ordinate `γ` outside the
  stationary range `𝒵` (l.224), `|2πξx + γ| ≥ (|γ| + T)/4` on `[X, 2X]` (`T = X|λ|`);
* `zero_tail`: `∑_ρ m_ρ (|γ| + T)^{-12} ≤ C r T^{-8}` over all nontrivial zeros of a primitive
  `L(s, χ*)` mod `r` (summable), by shells `⌊|γ|⌋ = n` and `rvm_interval`;
* `g6_nonStationary : G6_NonStationary` (from `RvM_LocalCount`), with `k = 4` for the pole and
  `k = 12` for the zeros (the paper uses `k = 6` for the zeros; any `k ≥ 6` works, we take 12 so
  that the cruder count `log y ≤ y` suffices);
* the corollaries `case1_of_grh_G57`, `grhL2_of_nodes_G57` discharging G6 in the assemblies.
-/

open MeasureTheory Set Complex
open H4P.SpecHL
open scoped Real

namespace H4P.HL.D.Case1

open H4P.HL.C3

/-! ### Far-regime geometry -/

/-- The geometry for `λ > 0`. -/
theorem far_geom_pos {X lam ξ γ : ℝ} (hX : 0 < X) (hlam : 0 < lam) (hξ : |ξ - lam| ≤ lam / 4)
    (hnot : ¬ (γ * lam < 0 ∧ π / 2 * (X * lam) ≤ |γ| ∧ |γ| ≤ 10 * π * (X * lam)))
    (x : ℝ) (hx : x ∈ Icc X (2 * X)) :
    (|γ| + X * lam) / 4 ≤ |2 * π * ξ * x + γ| := by
  obtain ⟨hξ1, hξ2⟩ := abs_le.mp hξ
  have hpi := Real.pi_gt_three
  have hξ0 : 0 < ξ := by linarith
  have hx0 : 0 < x := by linarith [hx.1]
  have hs_lo : 2 * π * (3 / 4 * lam) * X ≤ 2 * π * ξ * x := by
    have h1 : 3 / 4 * lam * X ≤ ξ * x :=
      mul_le_mul (by linarith) hx.1 hX.le hξ0.le
    nlinarith
  have hs_hi : 2 * π * ξ * x ≤ 2 * π * (5 / 4 * lam) * (2 * X) := by
    have h1 : ξ * x ≤ 5 / 4 * lam * (2 * X) :=
      mul_le_mul (by linarith) hx.2 hx0.le (by linarith)
    nlinarith
  set T := X * lam with hT
  have hT0 : 0 < T := by positivity
  rcases le_or_gt 0 γ with hγ | hγ
  · rw [abs_of_nonneg hγ, abs_of_nonneg (show 0 ≤ 2 * π * ξ * x + γ by nlinarith)]
    nlinarith
  · have hγa : |γ| = -γ := abs_of_neg hγ
    have hneg : γ * lam < 0 := mul_neg_of_neg_of_pos hγ hlam
    rcases lt_or_ge (-γ) (π / 2 * T) with h1 | h1
    · rw [hγa, abs_of_nonneg (show 0 ≤ 2 * π * ξ * x + γ by nlinarith)]
      nlinarith
    · have h2 : 10 * π * T < -γ := by
        by_contra hc; push Not at hc
        exact hnot ⟨hneg, by rw [hγa]; exact h1, by rw [hγa]; exact hc⟩
      rw [hγa, abs_of_neg (show 2 * π * ξ * x + γ < 0 by nlinarith)]
      nlinarith

/-- **Far-regime geometry (l.207, l.224–226).** For `|ξ − λ| ≤ |λ|/4`, `λ ≠ 0`, and `γ` outside
the stationary range of `𝒵`: `|2πξx + γ| ≥ (|γ| + T)/4` on `[X, 2X]`, `T = X|λ|`. -/
theorem far_geom {X lam ξ γ : ℝ} (hX : 0 < X) (hlam : lam ≠ 0) (hξ : |ξ - lam| ≤ |lam| / 4)
    (hnot : ¬ (γ * lam < 0 ∧ π / 2 * (X * |lam|) ≤ |γ| ∧ |γ| ≤ 10 * π * (X * |lam|)))
    (x : ℝ) (hx : x ∈ Icc X (2 * X)) :
    (|γ| + X * |lam|) / 4 ≤ |2 * π * ξ * x + γ| := by
  rcases lt_or_gt_of_ne hlam with hl | hl
  · have hla : |lam| = -lam := abs_of_neg hl
    rw [hla] at hξ hnot ⊢
    have hξ' : |(-ξ) - (-lam)| ≤ -lam / 4 := by
      rw [show (-ξ) - (-lam) = -(ξ - lam) by ring, abs_neg]; exact hξ
    have hnot' : ¬ ((-γ) * (-lam) < 0 ∧ π / 2 * (X * -lam) ≤ |-γ| ∧ |-γ| ≤ 10 * π * (X * -lam)) := by
      rw [abs_neg, show (-γ) * (-lam) = γ * lam by ring]; exact hnot
    have := far_geom_pos hX (by linarith) hξ' hnot' x hx
    rw [abs_neg, show 2 * π * -ξ * x + -γ = -(2 * π * ξ * x + γ) by ring, abs_neg] at this
    exact this
  · rw [abs_of_pos hl] at hξ hnot ⊢
    exact far_geom_pos hX hl hξ hnot x hx

/-! ### The tail of the zero sum -/

theorem sum_inv_sq_le (M : ℕ) :
    ∑ n ∈ Finset.range M, (((n : ℝ) + 1) ^ 2)⁻¹ ≤ 2 - 2 / ((M : ℝ) + 1) := by
  induction M with
  | zero => norm_num
  | succ M ih =>
    rw [Finset.sum_range_succ]
    have key : 2 / ((M : ℝ) + 1) - 2 / ((M : ℝ) + 1 + 1) - (((M : ℝ) + 1) ^ 2)⁻¹ =
        (M : ℝ) / (((M : ℝ) + 1) ^ 2 * ((M : ℝ) + 2)) := by
      field_simp; ring
    have : 0 ≤ (M : ℝ) / (((M : ℝ) + 1) ^ 2 * ((M : ℝ) + 2)) := by positivity
    push_cast
    linarith

/-- **The tail of the zero sum.** Over the nontrivial zeros of a primitive `L(s, χ)` mod `r`,
for `T ≥ 1`: `∑_ρ m_ρ (|γ| + T)^{-12}` converges and is `≤ C r T^{-8}`. -/
theorem zero_tail (hR : Inputs.RvM_LocalCount) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r), χ.IsPrimitive →
      ∀ T : ℝ, 1 ≤ T →
        Summable (fun ρ : NTZ χ => (mult χ ρ : ℝ) * ((|(ρ : ℂ).im| + T) ^ 12)⁻¹) ∧
        ∑' ρ : NTZ χ, (mult χ ρ : ℝ) * ((|(ρ : ℂ).im| + T) ^ 12)⁻¹ ≤ C * r * (T ^ 8)⁻¹ := by
  obtain ⟨C, hC0, hC⟩ := rvm_interval hR
  refine ⟨32 * C, by positivity, ?_⟩
  intro r _ χ hχ T hT
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne r)
  have hT0 : 0 < T := by linarith
  set f : NTZ χ → ℝ := fun ρ => (mult χ ρ : ℝ) * ((|(ρ : ℂ).im| + T) ^ 12)⁻¹ with hf
  have hf0 : 0 ≤ f := fun ρ => by simp only [hf]; positivity
  -- shells: for each `n`, the zeros with `⌊|γ|⌋ = n` number `≤ 16 C r (n + T)²`
  have hshell : ∀ n : ℕ, ∀ P : Finset ℂ, (∀ z ∈ P, z ∈ NTZ χ ∧ ⌊|z.im|⌋₊ = n) →
      ∑ z ∈ P, (mult χ z : ℝ) ≤ 16 * C * r * ((n : ℝ) + T) ^ 2 := by
    intro n P hP
    obtain ⟨hfin, hsum⟩ := hC r χ hχ (-((n : ℝ) + 1)) ((n : ℝ) + 1)
      (by have := (Nat.cast_nonneg n : (0:ℝ) ≤ n); linarith)
    have hsub : ∑ z ∈ P, (mult χ z : ℝ) ≤ ∑ᶠ z ∈ ZBox χ (-((n : ℝ) + 1)) ((n : ℝ) + 1),
        (mult χ z : ℝ) := by
      rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro z hz
        rw [Set.Finite.mem_toFinset]
        obtain ⟨hn, hfl⟩ := hP z hz
        have h2 := Nat.lt_floor_add_one |z.im|
        rw [hfl] at h2
        have := abs_le.mp (le_of_lt h2)
        exact ⟨hn, by linarith [neg_abs_le z.im], by linarith [le_abs_self z.im]⟩
      · intro _ _ _; positivity
    refine hsub.trans (hsum.trans ?_)
    have hmax : max |-((n : ℝ) + 1)| |(n : ℝ) + 1| = (n : ℝ) + 1 := by
      rw [abs_neg, max_self, abs_of_pos (by positivity)]
    rw [hmax]
    have hlog : Real.log ((r : ℝ) * ((n : ℝ) + 1 + 3)) ≤ (r : ℝ) * ((n : ℝ) + 1 + 3) := by
      have := Real.log_le_sub_one_of_pos (show 0 < (r : ℝ) * ((n : ℝ) + 1 + 3) by positivity)
      linarith
    have hlog0 : 0 ≤ Real.log ((r : ℝ) * ((n : ℝ) + 1 + 3)) :=
      Real.log_nonneg (by nlinarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)])
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have e1 : (n : ℝ) + 1 - -((n : ℝ) + 1) + 2 ≤ 4 * ((n : ℝ) + T) := by linarith
    have e2 : (r : ℝ) * ((n : ℝ) + 1 + 3) ≤ 4 * r * ((n : ℝ) + T) := by nlinarith
    calc C * ((n : ℝ) + 1 - -((n : ℝ) + 1) + 2) * Real.log ((r : ℝ) * ((n : ℝ) + 1 + 3))
        ≤ C * (4 * ((n : ℝ) + T)) * (4 * r * ((n : ℝ) + T)) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left e1 hC0) (hlog.trans e2) hlog0
          positivity
      _ = 16 * C * r * ((n : ℝ) + T) ^ 2 := by ring
  -- finite sums
  have hfinite : ∀ u : Finset (NTZ χ), ∑ ρ ∈ u, f ρ ≤ 32 * C * r * (T ^ 8)⁻¹ := by
    intro u
    classical
    set Z : Finset ℂ := u.map (Function.Embedding.subtype _) with hZ
    have hZN : ∀ z ∈ Z, z ∈ NTZ χ := by
      intro z hz
      rw [hZ, Finset.mem_map] at hz
      obtain ⟨ρ, -, rfl⟩ := hz
      exact ρ.2
    have hsumZ : ∑ ρ ∈ u, f ρ = ∑ z ∈ Z, (mult χ z : ℝ) * ((|z.im| + T) ^ 12)⁻¹ := by
      rw [hZ, Finset.sum_map]; rfl
    rw [hsumZ]
    set M := Z.sup (fun z => ⌊|z.im|⌋₊) with hM
    rw [← Finset.sum_fiberwise_of_maps_to (s := Z) (t := Finset.range (M + 1))
      (g := fun z => ⌊|z.im|⌋₊) (fun z hz => Finset.mem_range.mpr
        (Nat.lt_succ_of_le (Finset.le_sup (f := fun z => ⌊|z.im|⌋₊) hz)))]
    have hfib : ∀ n ∈ Finset.range (M + 1),
        ∑ z ∈ Z with ⌊|z.im|⌋₊ = n, (mult χ z : ℝ) * ((|z.im| + T) ^ 12)⁻¹ ≤
          16 * C * r * (T ^ 8)⁻¹ * (((n : ℝ) + 1) ^ 2)⁻¹ := by
      intro n _
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have hnT : 0 < (n : ℝ) + T := by linarith
      have hle : ∀ z ∈ Z.filter (fun z => ⌊|z.im|⌋₊ = n),
          (mult χ z : ℝ) * ((|z.im| + T) ^ 12)⁻¹ ≤ (mult χ z : ℝ) * (((n : ℝ) + T) ^ 12)⁻¹ := by
        intro z hz
        rw [Finset.mem_filter] at hz
        have h1 := Nat.floor_le (abs_nonneg z.im)
        rw [hz.2] at h1
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        apply inv_anti₀ (by positivity)
        exact pow_le_pow_left₀ hnT.le (by linarith) _
      refine (Finset.sum_le_sum hle).trans ?_
      rw [← Finset.sum_mul]
      have hcnt := hshell n (Z.filter (fun z => ⌊|z.im|⌋₊ = n)) (fun z hz => by
        rw [Finset.mem_filter] at hz; exact ⟨hZN z hz.1, hz.2⟩)
      calc (∑ z ∈ Z with ⌊|z.im|⌋₊ = n, (mult χ z : ℝ)) * (((n : ℝ) + T) ^ 12)⁻¹
          ≤ (16 * C * r * ((n : ℝ) + T) ^ 2) * (((n : ℝ) + T) ^ 12)⁻¹ :=
            mul_le_mul_of_nonneg_right hcnt (by positivity)
        _ = 16 * C * r * (((n : ℝ) + T) ^ 10)⁻¹ := by field_simp
        _ ≤ 16 * C * r * (T ^ 8)⁻¹ * (((n : ℝ) + 1) ^ 2)⁻¹ := by
            rw [mul_assoc (16 * C * r), ← mul_inv]
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            apply inv_anti₀ (by positivity)
            rw [show ((n : ℝ) + T) ^ 10 = ((n : ℝ) + T) ^ 8 * ((n : ℝ) + T) ^ 2 by ring]
            exact mul_le_mul (pow_le_pow_left₀ hT0.le (by linarith) _)
              (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity) (by positivity)
    refine (Finset.sum_le_sum hfib).trans ?_
    rw [← Finset.mul_sum]
    have h2 := sum_inv_sq_le (M + 1)
    have h3 : 0 ≤ 2 / (((M + 1 : ℕ) : ℝ) + 1) := by positivity
    have hK : 0 ≤ 16 * C * r * (T ^ 8)⁻¹ := by positivity
    calc 16 * C * r * (T ^ 8)⁻¹ * ∑ n ∈ Finset.range (M + 1), (((n : ℝ) + 1) ^ 2)⁻¹
        ≤ 16 * C * r * (T ^ 8)⁻¹ * 2 := mul_le_mul_of_nonneg_left (by linarith) hK
      _ = 32 * C * r * (T ^ 8)⁻¹ := by ring
  exact ⟨summable_of_sum_le hf0 hfinite, Real.tsum_le_of_sum_le hf0 hfinite⟩

/-! ### G6 -/

/-- `X / X₁ = L^{A+10}`. -/
theorem X_div_X1 (A X : ℝ) (hX : 0 < X) (hL : 0 < Real.log X) :
    X / X1 A X = Real.log X ^ (A + 10) := by
  unfold X1
  have h1 : 0 < Real.log X ^ (-A - 10) := Real.rpow_pos_of_pos hL _
  rw [div_mul_eq_div_div, div_self hX.ne', one_div, ← Real.rpow_neg hL.le]
  congr 1; ring

set_option maxHeartbeats 1600000 in
/-- **Node G6 (l.222–226), PROVED from GRH and the local zero count.** In the far regime, for
`ξ` in the window and primitive `χ* mod r`, `r ≤ q`: `|𝓜_{w,ξ}(1)| ≪ X^{-1}` (`k = 4`
integrations by parts) and `|∑_{ρ ∉ 𝒵} 𝓜_{w,ξ}(ρ)| ≪ X^{-2}` (`k = 12`, summed with the shell
count `zero_tail`; GRH puts every zero on `Re s = 1/2`). The zero sum `zsum` is absolutely
convergent (its summability is part of the proof, not assumed). -/
theorem g6_nonStationary (hR : Inputs.RvM_LocalCount) : G6_NonStationary := by
  intro hGRH A hA δ hδ
  obtain ⟨Cp, hCp0, hCp⟩ := pole_bound 4
  obtain ⟨Cz, hCz0, hCz⟩ := zero_bound 12
  obtain ⟨Ct, hCt0, hCt⟩ := zero_tail hR
  have hB0 := expB_pos (by linarith : (0 : ℝ) ≤ A)
  obtain ⟨K', hK'0, hK'⟩ := log_rpow_le (12 * (A + 10) + expB A) 1 (by nlinarith) one_pos
  obtain ⟨C8, hC8⟩ := g8_statCount hR A hA δ hδ
  refine ⟨Cp + Cz * Ct * K', ?_⟩
  intro X V q lam hF ξ hξ r _ χ hχ hrq
  obtain ⟨hL1, hVpos, hU, hT, hlam1, -⟩ := far_facts hA hF
  have hX : 2 ≤ X := hF.1
  have hXpos : 0 < X := by linarith
  have hLpos : 0 < Real.log X := by linarith
  set L := Real.log X with hLdef
  set T := X * |lam| with hTdef
  have hpi := Real.pi_gt_three
  have hsX : 0 < Real.sqrt X := Real.sqrt_pos.mpr hXpos
  have hsXX : Real.sqrt X * Real.sqrt X = X := Real.mul_self_sqrt hXpos.le
  have hTpos : 0 < T := lt_of_lt_of_le hsX hT
  have hlampos : 0 < |lam| := by
    have : 0 < 1 / V := by positivity
    linarith
  have hlam0 : lam ≠ 0 := abs_pos.mp hlampos
  -- the window
  have hξl : |ξ - lam| ≤ |lam| / 4 := by
    obtain ⟨h1, h2⟩ := hξ
    have h2V : 1 / (2 * V) = (1 / V) / 2 := by field_simp
    rw [abs_le]; constructor <;> linarith
  have hξlo : 3 / 4 * |lam| ≤ |ξ| := by
    have := abs_sub_abs_le_abs_sub lam ξ
    rw [abs_sub_comm] at this; linarith
  have hξhi : |ξ| ≤ 5 / 4 * |lam| := by
    have := abs_sub_abs_le_abs_sub ξ lam; linarith
  have hξ0 : ξ ≠ 0 := fun h => by rw [h, abs_zero] at hξlo; linarith
  -- `X₁`
  have hX1pos : 0 < X1 A X := by unfold X1; positivity
  have hX1le : X1 A X ≤ X := by
    unfold X1
    have : L ^ (-A - 10) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL1 (by linarith)
    calc X * L ^ (-A - 10) ≤ X * 1 := mul_le_mul_of_nonneg_left this hXpos.le
      _ = X := mul_one X
  -- `T ≥ 2 X^{1/2} L^K` and `|ξ| X₁ ≥ X^{1/2}`
  have hTK : 2 * Real.sqrt X * L ^ expK A ≤ T := by
    have hV2 : V ≤ Real.sqrt X := by rw [Real.sqrt_eq_rpow]; exact hF.2.2.1
    have hfar : 2 * L ^ expK A < |lam| * V := hF.2.2.2.2.2.2
    have h1 : 2 * L ^ expK A * Real.sqrt X ≤ |lam| * V * Real.sqrt X :=
      mul_le_mul_of_nonneg_right hfar.le hsX.le
    have h2 : |lam| * V * Real.sqrt X ≤ |lam| * Real.sqrt X * Real.sqrt X := by
      have := mul_le_mul_of_nonneg_left hV2 hlampos.le
      nlinarith
    rw [hTdef]; nlinarith
  have hξX1 : Real.sqrt X ≤ |ξ| * X1 A X := by
    have hK1 : 1 ≤ L ^ expK A * L ^ (-A - 10) := by
      rw [← Real.rpow_add hLpos]
      apply Real.one_le_rpow hL1
      unfold expK expB; linarith
    have hX1e : X1 A X = X * L ^ (-A - 10) := rfl
    have h0 : 0 ≤ L ^ (-A - 10) := Real.rpow_nonneg hLpos.le _
    have h1 : 3 / 4 * T * L ^ (-A - 10) ≤ |ξ| * X1 A X := by
      rw [hX1e, hTdef]
      have := mul_le_mul_of_nonneg_right hξlo (mul_nonneg hXpos.le h0)
      nlinarith
    have h2 : 3 / 4 * (2 * Real.sqrt X * L ^ expK A) * L ^ (-A - 10) ≤ 3 / 4 * T * L ^ (-A - 10) :=
      mul_le_mul_of_nonneg_right (by linarith) h0
    nlinarith
  have hCtot : 0 ≤ Cz * Ct * K' := by positivity
  constructor
  · -- the pole term
    have hp := hCp A X ξ hXpos hX1pos hξ0
    have hy : Real.sqrt X ≤ 2 * π * |ξ| * X1 A X := by
      have : |ξ| * X1 A X ≤ 2 * π * |ξ| * X1 A X := by
        have := mul_nonneg (abs_nonneg ξ) hX1pos.le
        nlinarith
      linarith
    have h4 : (1 / (2 * π * |ξ| * X1 A X)) ^ 4 ≤ (X ^ 2)⁻¹ := by
      have : 1 / (2 * π * |ξ| * X1 A X) ≤ 1 / Real.sqrt X :=
        one_div_le_one_div_of_le hsX hy
      calc (1 / (2 * π * |ξ| * X1 A X)) ^ 4 ≤ (1 / Real.sqrt X) ^ 4 :=
            pow_le_pow_left₀ (by positivity) this 4
        _ = (X ^ 2)⁻¹ := by
            rw [div_pow, one_pow, show Real.sqrt X ^ 4 = (Real.sqrt X * Real.sqrt X) ^ 2 by ring,
              hsXX, one_div]
    calc ‖Mw A X ξ 1‖ ≤ Cp * X * (1 / (2 * π * |ξ| * X1 A X)) ^ 4 := hp
      _ ≤ Cp * X * (X ^ 2)⁻¹ := mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = Cp * X⁻¹ := by field_simp
      _ ≤ (Cp + Cz * Ct * K') * X⁻¹ :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · -- the zeros outside `𝒵`
    have hfin : (Zst χ X lam).Finite := (hC8 X V q lam hF r χ hχ hrq).1
    classical
    set F : NTZ χ → ℂ := fun ρ => (mult χ ρ : ℂ) * Mw A X ξ ρ with hF'
    set H : NTZ χ → ℂ := fun ρ => if (ρ : ℂ) ∈ Zst χ X lam then F ρ else 0 with hH
    set D : NTZ χ → ℂ := fun ρ => if (ρ : ℂ) ∈ Zst χ X lam then 0 else F ρ with hD
    set b : NTZ χ → ℝ := fun ρ => (mult χ ρ : ℝ) * ((|(ρ : ℂ).im| + T) ^ 12)⁻¹ with hb
    set K0 : ℝ := Cz * X * L ^ (12 * (A + 10)) with hK0
    have hK00 : 0 ≤ K0 := by positivity
    -- `zsumZ` as a finite sum over the subtype
    set tZ : Finset (NTZ χ) := hfin.toFinset.subtype (· ∈ NTZ χ) with htZ
    have hHsum : HasSum H (zsumZ χ A X lam ξ) := by
      have h0 : ∀ ρ ∉ tZ, H ρ = 0 := by
        intro ρ hρ
        simp only [hH]
        split_ifs with hz
        · exact absurd (by rw [htZ, Finset.mem_subtype]; exact hfin.mem_toFinset.mpr hz) hρ
        · rfl
      have : HasSum H (∑ ρ ∈ tZ, H ρ) := hasSum_sum_of_ne_finset_zero h0
      convert this using 1
      have e1 : ∑ ρ ∈ tZ, H ρ = ∑ ρ ∈ tZ, F ρ := Finset.sum_congr rfl (fun ρ hρ => by
        rw [htZ, Finset.mem_subtype] at hρ
        have hz := hfin.mem_toFinset.mp hρ
        simp only [hH, hz, ↓reduceIte])
      have e2 : ∑ ρ ∈ tZ, F ρ = ∑ z ∈ hfin.toFinset, (mult χ z : ℂ) * Mw A X ξ z :=
        Finset.sum_subtype_of_mem (fun z => (mult χ z : ℂ) * Mw A X ξ z)
          (fun z hz => (hfin.mem_toFinset.mp hz).1)
      rw [e1, e2]
      unfold zsumZ
      rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
    -- the bound for each zero outside `𝒵`
    have hDb : ∀ ρ, ‖D ρ‖ ≤ K0 * b ρ := by
      intro ρ
      simp only [hD]
      split_ifs with hz
      · rw [norm_zero]; simp only [hb]; positivity
      · have hN := ρ.2
        set γ := (ρ : ℂ).im with hγ
        have hre : (ρ : ℂ).re = 1 / 2 :=
          H4P.HL.C2.harvest.GRHForms.primitiveZerosOnLine_of_specGRH hGRH r χ hχ ρ hN.1 hN.2.1
            hN.2.2
        have hρeq : (ρ : ℂ) = 1 / 2 + (γ : ℂ) * I :=
          Complex.ext (by norm_num [hre]) (by norm_num [hγ])
        have hnot : ¬ (γ * lam < 0 ∧ π / 2 * (X * |lam|) ≤ |γ| ∧ |γ| ≤ 10 * π * (X * |lam|)) :=
          fun h => hz ⟨hN, h⟩
        set N := |γ| + T with hNdef
        have hNpos : 0 < N := by positivity
        have hcN : |2 * π * ξ| ≤ 4 * π * N / X := by
          rw [le_div_iff₀ hXpos, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
          have h1 : 2 * π * |ξ| * X ≤ 2 * π * (5 / 4 * |lam|) * X := by
            have := mul_le_mul_of_nonneg_left hξhi (by positivity : (0 : ℝ) ≤ 2 * π)
            nlinarith
          have h2 : T ≤ N := by rw [hNdef]; linarith [abs_nonneg γ]
          rw [hTdef] at h2
          nlinarith
        have hz1 := hCz A X ξ γ N hXpos hX1pos hX1le hξ0 hNpos (by rw [hNdef]; linarith) hcN
          (far_geom hXpos hlam0 hξl hnot)
        rw [← hρeq] at hz1
        rw [norm_mul, Complex.norm_natCast]
        simp only [hb]
        have hX12 : X ^ (-1 / 2 : ℝ) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
        have hpow : (X / (N * X1 A X)) ^ 12 = L ^ (12 * (A + 10)) * (N ^ 12)⁻¹ := by
          rw [show X / (N * X1 A X) = (X / X1 A X) * N⁻¹ by field_simp, mul_pow, inv_pow,
            X_div_X1 A X hXpos hLpos, ← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]
          congr 2; push_cast; ring
        have hM : ‖Mw A X ξ ρ‖ ≤ K0 * (N ^ 12)⁻¹ := by
          refine hz1.trans ?_
          rw [hpow, hK0]
          have h0 : 0 ≤ L ^ (12 * (A + 10)) * (N ^ 12)⁻¹ := by positivity
          calc Cz * X * X ^ (-1 / 2 : ℝ) * (L ^ (12 * (A + 10)) * (N ^ 12)⁻¹)
              ≤ Cz * X * 1 * (L ^ (12 * (A + 10)) * (N ^ 12)⁻¹) := by gcongr
            _ = Cz * X * L ^ (12 * (A + 10)) * (N ^ 12)⁻¹ := by ring
        calc (mult χ ρ : ℝ) * ‖Mw A X ξ ρ‖ ≤ (mult χ ρ : ℝ) * (K0 * (N ^ 12)⁻¹) :=
              mul_le_mul_of_nonneg_left hM (Nat.cast_nonneg _)
          _ = K0 * ((mult χ ρ : ℝ) * ((|γ| + T) ^ 12)⁻¹) := by rw [hNdef]; ring
    obtain ⟨hbs, hbt⟩ := hCt r χ hχ T (le_trans (by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by linarith)) hT)
    have hDs : Summable D := Summable.of_norm_bounded (hbs.mul_left K0) hDb
    have hFeq : zsum χ A X ξ = (∑' ρ, D ρ) + zsumZ χ A X lam ξ := by
      unfold zsum
      have : (fun ρ : NTZ χ => (mult χ ρ : ℂ) * Mw A X ξ ρ) = fun ρ => D ρ + H ρ := by
        funext ρ; simp only [hD, hH, hF']; split_ifs <;> simp
      rw [this, hDs.tsum_add hHsum.summable, hHsum.tsum_eq]
    rw [hFeq, add_sub_cancel_right]
    have hnorm := tsum_of_norm_bounded (hbs.hasSum.mul_left K0) hDb
    -- the arithmetic
    have hrL : (r : ℝ) ≤ L ^ expB A :=
      le_trans (by exact_mod_cast hrq) hF.2.2.2.2.1
    have hP : L ^ (12 * (A + 10)) * r ≤ K' * X := by
      calc L ^ (12 * (A + 10)) * r ≤ L ^ (12 * (A + 10)) * L ^ expB A :=
            mul_le_mul_of_nonneg_left hrL (by positivity)
        _ = L ^ (12 * (A + 10) + expB A) := (Real.rpow_add hLpos _ _).symm
        _ ≤ K' * X ^ (1 : ℝ) := hK' X (by linarith)
        _ = K' * X := by rw [Real.rpow_one]
    have hT8 : X ^ 4 ≤ T ^ 8 := by
      calc X ^ 4 = Real.sqrt X ^ 8 := by
            rw [show Real.sqrt X ^ 8 = (Real.sqrt X * Real.sqrt X) ^ 4 by ring, hsXX]
        _ ≤ T ^ 8 := pow_le_pow_left₀ hsX.le hT 8
    have hT8inv : (T ^ 8)⁻¹ ≤ (X ^ 4)⁻¹ := inv_anti₀ (by positivity) hT8
    calc ‖∑' ρ, D ρ‖ ≤ K0 * ∑' ρ, b ρ := hnorm
      _ ≤ K0 * (Ct * r * (T ^ 8)⁻¹) := mul_le_mul_of_nonneg_left hbt hK00
      _ ≤ K0 * (Ct * r * (X ^ 4)⁻¹) := by gcongr
      _ = Cz * Ct * X * (L ^ (12 * (A + 10)) * r) * (X ^ 4)⁻¹ := by rw [hK0]; ring
      _ ≤ Cz * Ct * X * (K' * X) * (X ^ 4)⁻¹ := by gcongr
      _ = Cz * Ct * K' * (X ^ 2)⁻¹ := by field_simp
      _ ≤ (Cp + Cz * Ct * K') * (X ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-! ### Consequences: G6 discharged in the assemblies -/

/-- Case 1 of `lem:grh-L2` from GRH, the local zero count and the open nodes G5, G7
(G6, G8, G9 proved). -/
theorem case1_of_grh_G57 (hGRH : Inputs.DirichletGRH) (hR : Inputs.RvM_LocalCount)
    (h5 : G5_ExplicitFormula) (h7 : G7_StationaryPhase) : C3.Case1 :=
  case1_of_grh_G567 hGRH hR h5 (g6_nonStationary hR) h7

/-- The per-character bound from GRH, the local zero count, G5 and G7. -/
theorem perChar_of_G57 (hGRH : Inputs.DirichletGRH) (hR : Inputs.RvM_LocalCount)
    (h5 : G5_ExplicitFormula) (h7 : G7_StationaryPhase) : PerCharBound :=
  perChar_of_G567 hGRH hR h5 (g6_nonStationary hR) h7

end H4P.HL.D.Case1

namespace H4P.HL.D

/-- **G0 without G6, G9.** `lem:grh-L2` from the local zero count and the open children G5, G7
and `LiftMeanSquare`, each under GRH. -/
theorem grhL2_of_nodes_G57 (hR : Case1.Inputs.RvM_LocalCount)
    (h5 : Inputs.DirichletGRH → Case1.G5_ExplicitFormula)
    (h7 : Inputs.DirichletGRH → Case1.G7_StationaryPhase)
    (hL : Inputs.DirichletGRH → Case2.LiftMeanSquare) :
    H4P.HL.C2.Stmt.GrhL2 :=
  grhL2_of_nodes_G567 hR h5 (fun _ => Case1.g6_nonStationary hR) h7 hL

end H4P.HL.D

#print axioms H4P.HL.D.Case1.far_geom
#print axioms H4P.HL.D.Case1.zero_tail
#print axioms H4P.HL.D.Case1.g6_nonStationary
#print axioms H4P.HL.D.Case1.case1_of_grh_G57
#print axioms H4P.HL.D.Case1.perChar_of_G57
#print axioms H4P.HL.D.grhL2_of_nodes_G57
