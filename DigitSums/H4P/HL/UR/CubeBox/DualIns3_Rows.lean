import DigitSums.H4P.HL.UR.CubeBox.DualIns3_Tw
import DigitSums.H4P.HL.UR.CubeBox.DualIns3_U2
import DigitSums.H4P.HL.UR.CubeBox.DualIns2_Rows

/-!
# DualIns3: `Deg2DualPair` at `r = 2` (PROVED), and the rows from its `r ≥ 3` part

`dualFn 2` is an `ℓ¹`-combination of mass `≤ 1` of characters `n ↦ χ(ξn)` of `ℤ/Mℤ`
(`dualFn_two_expand`), and `χ(ξ · k x)` is a linear phase `e(θ x)` in `x`.  So the pair sum with
`D₁(k₁x) conj D₂(k₂x)` inserted is bounded, pair by pair, by the plain pair sum with one extra
linear twist, which is the twisted plain `d = 2` pair box at `q = 0` (`twPair_deg2`, twists of
degree `≤ max D₀ 1`).  No Fejér offsets, no corners: the window does not arise.

Here (no `sorry`):
* `chiZ_natCast_mul`: `χ(ξ · (k x)) = e((ξ.val k / M) x)`;
* `pair_dual_le_char`: one pair, the dual-inserted sum is `≤` a character-twisted sum;
* **`deg2DualPair_r2`**: the `r = 2` instance of `Deg2DualPair`;
* `Deg2DualPairGe3` (OPEN): `Deg2DualPair` restricted to `r ≥ 3`;
* **`deg2DualPair_of_ge3`**: `Deg2DualPairGe3 → Deg2DualPair`;
* the row theorems `ur_uniform_holds_or_reduced3`, `prime_tuples_holds_or_reduced3`,
  `dual_insert_holds_or_reduced3` from `Deg2DualPairGe3`.
-/

open Finset Polynomial

namespace H4P.HL.UR.DC.DualIns3

open H4P.HL.UR.DC
open H4P.SpecHL (dualFn)

noncomputable section

theorem chiZ_natCast_mul {M : ℕ} [NeZero M] (ξ : ZMod M) (k x : ℕ) :
    chiZ (ξ * ((k * x : ℕ) : ZMod M)) = CubeBox.e (((ξ.val * k : ℕ) : ℝ) / M * x) := by
  have h1 : ξ * ((k * x : ℕ) : ZMod M) = ((ξ.val * k * x : ℕ) : ZMod M) := by
    push_cast; rw [ZMod.natCast_zmod_val]; ring
  rw [h1]
  unfold chiZ CubeBox.e
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_natCast]
  congr 1
  push_cast
  ring

/-- one pair: the dual-inserted sum is bounded by a character-twisted sum. -/
theorem pair_dual_le_char {M : ℕ} [NeZero M] (D₁ D₂ : ZMod M → ℂ) (c₁ c₂ : ZMod M → ℂ)
    (hc₁ : ∑ ξ : ZMod M, ‖c₁ ξ‖ ≤ 1) (hc₂ : ∑ ξ : ZMod M, ‖c₂ ξ‖ ≤ 1)
    (hD₁ : ∀ n, D₁ n = ∑ ξ : ZMod M, c₁ ξ * chiZ (ξ * n))
    (hD₂ : ∀ n, D₂ n = ∑ ξ : ZMod M, c₂ ξ * chiZ (ξ * n))
    (ψ : ℕ → ℂ) (I : Finset ℕ) (k₁ k₂ : ℕ) :
    ∃ η₁ η₂ : ZMod M,
      ‖∑ x ∈ I, ψ x * (D₁ ((k₁ * x : ℕ) : ZMod M) * starRingEnd ℂ (D₂ ((k₂ * x : ℕ) : ZMod M)))‖
        ≤ ‖∑ x ∈ I, ψ x * (chiZ (η₁ * ((k₁ * x : ℕ) : ZMod M)) *
            chiZ (η₂ * ((k₂ * x : ℕ) : ZMod M)))‖ := by
  set T : ZMod M → ZMod M → ℂ := fun η₁ η₂ => ∑ x ∈ I, ψ x *
    (chiZ (η₁ * ((k₁ * x : ℕ) : ZMod M)) * chiZ (η₂ * ((k₂ * x : ℕ) : ZMod M))) with hT
  obtain ⟨p, -, hp⟩ := Finset.exists_max_image (Finset.univ : Finset (ZMod M × ZMod M))
    (fun p => ‖T p.1 p.2‖) Finset.univ_nonempty
  refine ⟨p.1, p.2, ?_⟩
  have hpt : ∀ x, ψ x * (D₁ ((k₁ * x : ℕ) : ZMod M) * starRingEnd ℂ (D₂ ((k₂ * x : ℕ) : ZMod M)))
      = ∑ ξ : ZMod M, ∑ ξ' : ZMod M, (c₁ ξ * starRingEnd ℂ (c₂ ξ')) *
          (ψ x * (chiZ (ξ * ((k₁ * x : ℕ) : ZMod M)) * chiZ (-ξ' * ((k₂ * x : ℕ) : ZMod M)))) := by
    intro x
    rw [hD₁, hD₂, map_sum, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ξ' _ => ?_
    rw [map_mul, conj_chiZ, show -(ξ' * ((k₂ * x : ℕ) : ZMod M)) = -ξ' * ((k₂ * x : ℕ) : ZMod M)
      by ring]
    ring
  have hexp : ∑ x ∈ I, ψ x * (D₁ ((k₁ * x : ℕ) : ZMod M) *
        starRingEnd ℂ (D₂ ((k₂ * x : ℕ) : ZMod M)))
      = ∑ ξ : ZMod M, ∑ ξ' : ZMod M, (c₁ ξ * starRingEnd ℂ (c₂ ξ')) * T ξ (-ξ') := by
    calc _ = ∑ x ∈ I, ∑ ξ : ZMod M, ∑ ξ' : ZMod M, (c₁ ξ * starRingEnd ℂ (c₂ ξ')) *
          (ψ x * (chiZ (ξ * ((k₁ * x : ℕ) : ZMod M)) * chiZ (-ξ' * ((k₂ * x : ℕ) : ZMod M)))) :=
          Finset.sum_congr rfl fun x _ => hpt x
      _ = ∑ ξ : ZMod M, ∑ x ∈ I, ∑ ξ' : ZMod M, (c₁ ξ * starRingEnd ℂ (c₂ ξ')) *
          (ψ x * (chiZ (ξ * ((k₁ * x : ℕ) : ZMod M)) * chiZ (-ξ' * ((k₂ * x : ℕ) : ZMod M)))) :=
          Finset.sum_comm
      _ = ∑ ξ : ZMod M, ∑ ξ' : ZMod M, ∑ x ∈ I, (c₁ ξ * starRingEnd ℂ (c₂ ξ')) *
          (ψ x * (chiZ (ξ * ((k₁ * x : ℕ) : ZMod M)) * chiZ (-ξ' * ((k₂ * x : ℕ) : ZMod M)))) :=
          Finset.sum_congr rfl fun ξ _ => Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun ξ _ => Finset.sum_congr rfl fun ξ' _ => ?_
          rw [hT, Finset.mul_sum]
  rw [hexp]
  have hTp : ∀ ξ ξ' : ZMod M, ‖T ξ (-ξ')‖ ≤ ‖T p.1 p.2‖ :=
    fun ξ ξ' => hp (ξ, -ξ') (Finset.mem_univ _)
  calc ‖∑ ξ : ZMod M, ∑ ξ' : ZMod M, (c₁ ξ * starRingEnd ℂ (c₂ ξ')) * T ξ (-ξ')‖
      ≤ ∑ ξ : ZMod M, ∑ ξ' : ZMod M, ‖c₁ ξ‖ * ‖c₂ ξ'‖ * ‖T p.1 p.2‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ξ _ => ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ξ' _ => ?_)
        rw [norm_mul, norm_mul, Complex.norm_conj]
        exact mul_le_mul_of_nonneg_left (hTp ξ ξ') (by positivity)
    _ = (∑ ξ : ZMod M, ‖c₁ ξ‖) * (∑ ξ' : ZMod M, ‖c₂ ξ'‖) * ‖T p.1 p.2‖ := by
        rw [Finset.sum_mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun ξ _ => ?_
        rw [Finset.sum_mul]
    _ ≤ 1 * 1 * ‖T p.1 p.2‖ := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul hc₁ hc₂ (by positivity) zero_le_one)
          (norm_nonneg _)
    _ = ‖T p.1 p.2‖ := by ring

/-- the twisted pair phase absorbs two linear phases. -/
theorem psi2_mul_e (b : ℕ) (P : ℤ[X]) (γ : ℝ) (k₁ k₂ : ℕ) (R : ℝ[X]) (s t : ℝ) (x : ℕ) :
    CubeBox.psi2 b P γ k₁ k₂ R x * (CubeBox.e (s * x) * CubeBox.e (t * x))
      = CubeBox.psi2 b P γ k₁ k₂ (R + Polynomial.C (s + t) * Polynomial.X) x := by
  unfold CubeBox.psi2
  rw [← CubeBox.e_add, ← CubeBox.e_add]
  congr 1
  simp only [eval_add, eval_mul, eval_C, eval_X]
  ring

theorem natDegree_twist_le (R : ℝ[X]) (D : ℕ) (hR : R.natDegree ≤ D) (θ : ℝ) :
    (R + Polynomial.C θ * Polynomial.X).natDegree ≤ max D 1 :=
  (natDegree_add_le _ _).trans (max_le_max hR ((natDegree_C_mul_le _ _).trans natDegree_X_le))

/-- **PROVED**: `Deg2DualPair` at `r = 2`: the pair clause of `lem:dual-insert` for quadratic `P`
with `U²` dual functions inserted (savings `c₂(u)` before `P`, uniform in `M`, `g₁`, `g₂`). -/
theorem deg2DualPair_r2 (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z)
    (D₀ : ℕ) :
    ∃ c₂ : ℝ → ℝ, (∀ u, 0 < u → 0 < c₂ u) ∧ ∀ P : ℤ[X], P.natDegree = 2 →
      0 < P.leadingCoeff → ∀ u : ℝ, 0 < u → DualPair b P γ 2 u (c₂ u) D₀ := by
  classical
  have hT := fun u (hu : 0 < u) => twPair_deg2 b hb γ hγ (max D₀ 1) u hu
  let c : ℝ → ℝ := fun u => if hu : 0 < u then (hT u hu).choose else 1
  have hc : ∀ u, 0 < u → 0 < c u := fun u hu => by
    simp only [c, hu, dite_true]; exact (hT u hu).choose_spec.1
  refine ⟨c, hc, fun P hPd hPl u hu => ?_⟩
  have hTP := (hT u hu).choose_spec.2 P hPd hPl
  have hcu : c u = (hT u hu).choose := by simp only [c, hu, dite_true]
  rw [hcu]
  obtain ⟨C, X₂, hC⟩ := hTP
  obtain ⟨N, hN⟩ := CubeBoxBridge.eventually_eval_nonneg P (by omega) hPl
  refine ⟨C, max X₂ (max N 1), fun X hX K hKu hKX a a' haa R hR M _ g₁ g₂ hg₁ hg₂ => ?_⟩
  have hX2 : X₂ ≤ X := le_of_max_le_left hX
  have hXN : N ≤ X := le_trans (le_max_left _ _) (le_of_max_le_right hX)
  have hX1 : 1 ≤ X := le_trans (le_max_right _ _) (le_of_max_le_right hX)
  have hK1 : 1 ≤ K := by
    have h1 : (1 : ℝ) ≤ (X : ℝ) ^ u := Real.one_le_rpow (by exact_mod_cast hX1) hu.le
    exact_mod_cast h1.trans hKu
  have hpos : ∀ k x : ℕ, 1 ≤ k → X ≤ x → 0 ≤ P.eval ((k * x : ℕ) : ℤ) := by
    intro k x hk hx
    apply hN
    calc N ≤ X := hXN
      _ ≤ x := hx
      _ = 1 * x := (one_mul x).symm
      _ ≤ k * x := Nat.mul_le_mul_right x hk
  obtain ⟨e₁, he₁, hD₁⟩ := dualFn_two_expand g₁ hg₁
  obtain ⟨e₂, he₂, hD₂⟩ := dualFn_two_expand g₂ hg₂
  have hpair : ∀ k₁ k₂, ∃ η : ZMod M × ZMod M,
      ‖∑ x ∈ Ico (a k₁ k₂) (a' k₁ k₂), CubeBox.psi2 b P γ k₁ k₂ (R k₁ k₂) x *
        (dualFn 2 M g₁ ((k₁ * x : ℕ) : ZMod M) *
          starRingEnd ℂ (dualFn 2 M g₂ ((k₂ * x : ℕ) : ZMod M)))‖
      ≤ ‖∑ x ∈ Ico (a k₁ k₂) (a' k₁ k₂), CubeBox.psi2 b P γ k₁ k₂ (R k₁ k₂) x *
          (chiZ (η.1 * ((k₁ * x : ℕ) : ZMod M)) * chiZ (η.2 * ((k₂ * x : ℕ) : ZMod M)))‖ := by
    intro k₁ k₂
    obtain ⟨η₁, η₂, h⟩ := pair_dual_le_char (dualFn 2 M g₁) (dualFn 2 M g₂) e₁ e₂ he₁ he₂ hD₁ hD₂
      (CubeBox.psi2 b P γ k₁ k₂ (R k₁ k₂)) (Ico (a k₁ k₂) (a' k₁ k₂)) k₁ k₂
    exact ⟨(η₁, η₂), h⟩
  choose η hη using hpair
  set θ : ℕ → ℕ → ℝ := fun k₁ k₂ => (((η k₁ k₂).1.val * k₁ : ℕ) : ℝ) / M
    + (((η k₁ k₂).2.val * k₂ : ℕ) : ℝ) / M with hθ
  set R' : ℕ → ℕ → ℝ[X] := fun k₁ k₂ => R k₁ k₂ + Polynomial.C (θ k₁ k₂) * Polynomial.X
    with hR'def
  have hR' : ∀ k₁ k₂, (R' k₁ k₂).natDegree ≤ max D₀ 1 :=
    fun k₁ k₂ => natDegree_twist_le _ _ (hR k₁ k₂) _
  have hmain := hC X hX2 K hKu hKX a a' haa R' hR'
  -- bridge `DC.psi2 = CubeBox.psi2` on the windows
  have hbr : ∀ k₁ ∈ Ico K (2 * K), ∀ k₂ ∈ Ico K (2 * K),
      ∑ x ∈ Ico (a k₁ k₂) (a' k₁ k₂), psi2 b P γ k₁ k₂ (R k₁ k₂) x *
        (dualFn 2 M g₁ ((k₁ * x : ℕ) : ZMod M) *
          starRingEnd ℂ (dualFn 2 M g₂ ((k₂ * x : ℕ) : ZMod M)))
      = ∑ x ∈ Ico (a k₁ k₂) (a' k₁ k₂), CubeBox.psi2 b P γ k₁ k₂ (R k₁ k₂) x *
        (dualFn 2 M g₁ ((k₁ * x : ℕ) : ZMod M) *
          starRingEnd ℂ (dualFn 2 M g₂ ((k₂ * x : ℕ) : ZMod M))) := by
    intro k₁ hk₁ k₂ hk₂
    refine Finset.sum_congr rfl fun x hx => ?_
    have hk₁' : 1 ≤ k₁ := le_trans hK1 (Finset.mem_Ico.mp hk₁).1
    have hk₂' : 1 ≤ k₂ := le_trans hK1 (Finset.mem_Ico.mp hk₂).1
    have hxX : X ≤ x := (haa k₁ k₂).1.trans (Finset.mem_Ico.mp hx).1
    rw [CubeBoxBridge.psi2_eq b P γ k₁ k₂ (R k₁ k₂) x (hpos k₁ x hk₁' hxX) (hpos k₂ x hk₂' hxX)]
  have htw : ∀ k₁ k₂,
      ∑ x ∈ Ico (a k₁ k₂) (a' k₁ k₂), CubeBox.psi2 b P γ k₁ k₂ (R k₁ k₂) x *
          (chiZ ((η k₁ k₂).1 * ((k₁ * x : ℕ) : ZMod M)) *
            chiZ ((η k₁ k₂).2 * ((k₂ * x : ℕ) : ZMod M)))
        = ∑ x ∈ Ico (a k₁ k₂) (a' k₁ k₂), CubeBox.psi2 b P γ k₁ k₂ (R' k₁ k₂) x := by
    intro k₁ k₂
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [chiZ_natCast_mul, chiZ_natCast_mul, psi2_mul_e]
  calc ∑ k₁ ∈ Ico K (2 * K), ∑ k₂ ∈ Ico K (2 * K),
        ‖∑ x ∈ Ico (a k₁ k₂) (a' k₁ k₂), psi2 b P γ k₁ k₂ (R k₁ k₂) x *
          (dualFn 2 M g₁ ((k₁ * x : ℕ) : ZMod M) *
            starRingEnd ℂ (dualFn 2 M g₂ ((k₂ * x : ℕ) : ZMod M)))‖
      = ∑ k₁ ∈ Ico K (2 * K), ∑ k₂ ∈ Ico K (2 * K),
        ‖∑ x ∈ Ico (a k₁ k₂) (a' k₁ k₂), CubeBox.psi2 b P γ k₁ k₂ (R k₁ k₂) x *
          (dualFn 2 M g₁ ((k₁ * x : ℕ) : ZMod M) *
            starRingEnd ℂ (dualFn 2 M g₂ ((k₂ * x : ℕ) : ZMod M)))‖ :=
        Finset.sum_congr rfl fun k₁ hk₁ => Finset.sum_congr rfl fun k₂ hk₂ => by
          rw [hbr k₁ hk₁ k₂ hk₂]
    _ ≤ ∑ k₁ ∈ Ico K (2 * K), ∑ k₂ ∈ Ico K (2 * K),
        ‖∑ x ∈ Ico (a k₁ k₂) (a' k₁ k₂), CubeBox.psi2 b P γ k₁ k₂ (R' k₁ k₂) x‖ :=
        Finset.sum_le_sum fun k₁ _ => Finset.sum_le_sum fun k₂ _ => by
          rw [← htw k₁ k₂]; exact hη k₁ k₂
    _ ≤ C * (K : ℝ) ^ 2 * (X : ℝ) ^ (1 - (hT u hu).choose) := hmain

/-! ### The rows from the `r ≥ 3` part -/

/-- **The remaining open node of rows 1.3, 1.4, 4.1** (OPEN): `DualIns2.Deg2DualPair` restricted
to `r ≥ 3` (the `r = 2` instance is `deg2DualPair_r2`). -/
def Deg2DualPairGe3 : Prop :=
  ∀ b : ℕ, 2 ≤ b → ∀ γ : ℝ, (∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) → ∀ D₀ r : ℕ, 3 ≤ r →
    ∃ c₂ : ℝ → ℝ, (∀ u, 0 < u → 0 < c₂ u) ∧ ∀ P : ℤ[X], P.natDegree = 2 →
      0 < P.leadingCoeff → ∀ u : ℝ, 0 < u → DualPair b P γ r u (c₂ u) D₀

/-- **PROVED**: `Deg2DualPair` from its `r ≥ 3` part. -/
theorem deg2DualPair_of_ge3 (h : Deg2DualPairGe3) : DualIns2.Deg2DualPair := by
  intro b hb γ hγ D₀ r hr
  rcases Nat.lt_or_ge r 3 with hr3 | hr3
  · obtain rfl : r = 2 := by omega
    exact deg2DualPair_r2 b hb γ hγ D₀
  · exact h b hb γ hγ D₀ r hr3

/-- **PROVED**: conversely `Deg2DualPair` gives its `r ≥ 3` part (nothing is lost). -/
theorem ge3_of_deg2DualPair (h : DualIns2.Deg2DualPair) : Deg2DualPairGe3 :=
  fun b hb γ hγ D₀ r hr => h b hb γ hγ D₀ r (by omega)

/-- **Row 1.3 / 1.4: `thm:ur-uniform`** (frozen spec) from `Deg2DualPairGe3`. -/
theorem ur_uniform_holds_or_reduced3 (h : Deg2DualPairGe3) : type_of% @H4P.SpecHL.ur_uniform :=
  DualIns2.ur_uniform_holds_or_reduced (deg2DualPair_of_ge3 h)

/-- **Row 4.1: `cor:prime-tuples`** (frozen spec) from `Deg2DualPairGe3` and [KKL26]. -/
theorem prime_tuples_holds_or_reduced3 (h : Deg2DualPairGe3) (hKKL : H4P.HL.UR.KKL26_PolyPET) :
    type_of% @H4P.SpecHL.prime_tuples :=
  DualIns2.prime_tuples_holds_or_reduced (deg2DualPair_of_ge3 h) hKKL

/-- **`lem:dual-insert`** (`DualBoxInput`) from `Deg2DualPairGe3`. -/
theorem dual_insert_holds_or_reduced3 (h : Deg2DualPairGe3) : DualBoxInput :=
  DualIns2.dual_insert_holds_or_reduced (deg2DualPair_of_ge3 h)

end

end H4P.HL.UR.DC.DualIns3

#print axioms H4P.HL.UR.DC.DualIns3.chiZ_natCast_mul
#print axioms H4P.HL.UR.DC.DualIns3.pair_dual_le_char
#print axioms H4P.HL.UR.DC.DualIns3.deg2DualPair_r2
#print axioms H4P.HL.UR.DC.DualIns3.deg2DualPair_of_ge3
#print axioms H4P.HL.UR.DC.DualIns3.ge3_of_deg2DualPair
#print axioms H4P.HL.UR.DC.DualIns3.ur_uniform_holds_or_reduced3
#print axioms H4P.HL.UR.DC.DualIns3.prime_tuples_holds_or_reduced3
#print axioms H4P.HL.UR.DC.DualIns3.dual_insert_holds_or_reduced3
