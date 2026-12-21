import DigitSums.H4P.HL.UR.CubeBox.DualIns2_Q0
import DigitSums.H4P.HL.UR.CubeBox.DualIns2_CubeAt
import DigitSums.H4P.HL.UR.CubeBox.Bridge

/-!
# DualIns2: rows 1.3, 1.4, 4.1 from the `d = 2` pair clause of `lem:dual-insert` alone

The rows consume `DualBoxInput` (`DCCore.ur_uniform_of_dualBox`,
`DCCore.prime_tuples_of_dualBox_and_KKL26`), the conclusion of `lem:dual-insert`.  That statement
is pointwise in `(b, d, γ, D₀, r)`.  Here the existing chain
`MC data → PureSingleCube/NonResPair → PurePairCube → CubeSingle/CubePair → DualSingle/DualPair`
is run at ONE point (`DualIns2_CubeAt` copies the Q11762 step pointwise), so every point except
the `d = 2` pair clause is closed by proved theorems, and the rows reduce to

* **`Deg2DualPair`** (OPEN): `DualPair b P γ r u (c₂ u) D₀` for quadratic `P` (`c₂` before `P`),
  i.e. exactly the pair clause of the paper's `lem:dual-insert` at `d = 2`.

Here (no `sorry`):
* **`dualSingle_at`**: the single clause of `DualBoxInput` at every `d ≥ 1` (proved);
* **`dualPair_at_ne2`**: the pair clause at every `d ≠ 2` (proved);
* **`dualBox_of_deg2DualPair`**: `Deg2DualPair → DualBoxInput`;
* **`deg2DualPair_of_winOpen`**: `Deg2PairWinOpen → Deg2DualPair` (the old route still applies);
* the row theorems `ur_uniform_holds_or_reduced`, `prime_tuples_holds_or_reduced`,
  `dual_insert_holds_or_reduced`.
-/

open Finset Polynomial

namespace H4P.HL.UR.DC.DualIns2

open H4P.HL.UR.DC H4P.HL.UR.DC.MultiCorner

/-! ### Bridges `CubeBox.Cube* → DC.Cube*` at one polynomial (copied from `Bridge.lean`) -/

theorem cubeSingle_bridge (b : ℕ) (P : ℤ[X]) (γ : ℝ) (r : ℕ) (u₀ c₁ : ℝ) (D₀ : ℕ)
    (hPd : 1 ≤ P.natDegree) (hPl : 0 < P.leadingCoeff)
    (hS : CubeBox.CubeSingle b P γ r u₀ c₁ D₀) : DC.CubeSingle b P γ r u₀ c₁ D₀ := by
  obtain ⟨N, hN⟩ := CubeBoxBridge.eventually_eval_nonneg P hPd hPl
  have hpos : ∀ X k x : ℕ, N ≤ X → 1 ≤ k → X ≤ x → 0 ≤ P.eval ((k * x : ℕ) : ℤ) := by
    intro X k x hX hk hx
    apply hN
    calc N ≤ X := hX
      _ ≤ x := hx
      _ = 1 * x := (one_mul x).symm
      _ ≤ k * x := Nat.mul_le_mul_right x hk
  obtain ⟨C₁, X₁, hC⟩ := hS
  refine ⟨C₁, max X₁ N, fun X hX k hk hku a a' ha haa ha' R hR => ?_⟩
  obtain ⟨J, hJ1, hJ2, hb'⟩ :=
    hC X (le_of_max_le_left hX) k hk hku a a' ha haa ha' R hR
  refine ⟨J, hJ1, hJ2, ?_⟩
  rw [CubeBoxBridge.locCube_eq, CubeBoxBridge.win_congr _ (CubeBox.psi1 b P γ k R) a (a' - a)
    (fun x hx => CubeBoxBridge.psi1_eq b P γ k R x
      (hpos X k x (le_of_max_le_right hX) hk (ha.trans hx)))]
  exact hb'

theorem cubePair_bridge (b : ℕ) (P : ℤ[X]) (γ : ℝ) (r : ℕ) (u c₂ : ℝ) (D₀ : ℕ) (hu : 0 < u)
    (hPd : 1 ≤ P.natDegree) (hPl : 0 < P.leadingCoeff)
    (hPair : CubeBox.CubePair b P γ r u c₂ D₀) : DC.CubePair b P γ r u c₂ D₀ := by
  obtain ⟨N, hN⟩ := CubeBoxBridge.eventually_eval_nonneg P hPd hPl
  have hpos : ∀ X k x : ℕ, N ≤ X → 1 ≤ k → X ≤ x → 0 ≤ P.eval ((k * x : ℕ) : ℤ) := by
    intro X k x hX hk hx
    apply hN
    calc N ≤ X := hX
      _ ≤ x := hx
      _ = 1 * x := (one_mul x).symm
      _ ≤ k * x := Nat.mul_le_mul_right x hk
  obtain ⟨C₂, X₂, hC⟩ := hPair
  refine ⟨C₂, max X₂ (max N 1), fun X hX K hKu hKX a a' haa R hR => ?_⟩
  have hXN : N ≤ X := le_trans (le_max_left _ _) (le_of_max_le_right hX)
  have hX1 : 1 ≤ X := le_trans (le_max_right _ _) (le_of_max_le_right hX)
  obtain ⟨J, hJ, hb'⟩ := hC X (le_of_max_le_left hX) K hKu hKX a a' haa R hR
  refine ⟨J, hJ, ?_⟩
  have hK1 : 1 ≤ K := by
    have h1 : (1 : ℝ) ≤ (X : ℝ) ^ u := Real.one_le_rpow (by exact_mod_cast hX1) hu.le
    exact_mod_cast h1.trans hKu
  convert hb' using 3 with k₁ hk₁ k₂ hk₂
  have hk₁' : 1 ≤ k₁ := le_trans hK1 (Finset.mem_Ico.mp hk₁).1
  have hk₂' : 1 ≤ k₂ := le_trans hK1 (Finset.mem_Ico.mp hk₂).1
  rw [CubeBoxBridge.locCube_eq, CubeBoxBridge.win_congr _ (CubeBox.psi2 b P γ k₁ k₂ (R k₁ k₂))
    (a k₁ k₂) _ (fun x hx => CubeBoxBridge.psi2_eq b P γ k₁ k₂ (R k₁ k₂) x
      (hpos X k₁ x hXN hk₁' ((haa k₁ k₂).1.trans hx))
      (hpos X k₂ x hXN hk₂' ((haa k₁ k₂).1.trans hx)))]

/-! ### The single clause, every degree -/

/-- `PureSingleCube` at one point `(b, d, γ, q)`, `q ≥ 2`, every `d ≥ 1` (proved pieces). -/
theorem pureSingle_at (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 1 ≤ d) (γ : ℝ)
    (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (q : ℕ) (hq : 2 ≤ q) :
    ∃ u₀ : ℝ, 0 < u₀ ∧ ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ P : ℤ[X], P.natDegree = d →
      0 < P.leadingCoeff → CubeBox.PureSingleCube b P γ q u₀ c₁ := by
  rcases Nat.lt_or_ge d 2 with hd1 | hd2
  · have hd' : d = 1 := by omega
    subst hd'
    exact PureDigitCube.pureSingleCube_deg_one b hb γ hγ q (by omega)
  have hMC : ∃ u₀ : ℝ, 0 < u₀ ∧ ∃ c : ℝ, 0 < c ∧ ∃ η : ℝ, 0 < η ∧
      ∀ P : ℤ[X], P.natDegree = d → 0 < P.leadingCoeff → MCSingle b P γ q u₀ c η := by
    rcases Nat.lt_or_ge d 3 with hd3 | hd3
    · have hd' : d = 2 := by omega
      subst hd'
      exact IntMCQD2.mcSingle_deg2_holds b hb γ hγ q
    · exact IntMCD.mcSingle_deg3_holds b hb d hd3 γ hγ q
  obtain ⟨u₀, hu₀, c, hc, η, hη, hS⟩ := hMC
  exact ⟨u₀, hu₀, min (c / 2) (min η (1 / 2)), lt_min (by linarith) (lt_min hη (by norm_num)),
    fun P hPd hPl => pureSingleCube_of_mc b P γ q u₀ c η hc hη (hS P hPd hPl)⟩

/-- **PROVED**: the single clause of `DualBoxInput` at every point. -/
theorem dualSingle_at (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 1 ≤ d) (γ : ℝ)
    (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D₀ r : ℕ) (hr : 2 ≤ r) :
    ∃ u₀ : ℝ, 0 < u₀ ∧ ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ P : ℤ[X], P.natDegree = d →
      0 < P.leadingCoeff → DualSingle b P γ r u₀ c₁ D₀ := by
  obtain ⟨u₀, hu₀, c₁, hc₁, hS⟩ := CubeBox.dualIns2_cubeSingle_at b d γ D₀ r hr
    (pureSingle_at b hb d hd γ hγ (max r D₀) (le_trans hr (le_max_left _ _)))
  exact ⟨u₀, hu₀, c₁, hc₁, fun P hPd hPl => dualSingle_of_cubeSingle b P γ r u₀ c₁ D₀
    (cubeSingle_bridge b P γ r u₀ c₁ D₀ (by omega) hPl (hS P hPd hPl))⟩

/-! ### The pair clause from pair data at one point -/

/-- `DualPair` at one point from `NonResPair` data there. -/
theorem dualPair_of_nonRes_at (b : ℕ) (d : ℕ) (hd : 1 ≤ d) (γ : ℝ) (D₀ r : ℕ) (hr : 2 ≤ r)
    (h : ∃ c₂ : ℝ → ℝ, (∀ u, 0 < u → 0 < c₂ u) ∧ ∀ P : ℤ[X], P.natDegree = d →
      0 < P.leadingCoeff → ∀ u : ℝ, 0 < u →
        PureDigitCubeWire.NonResPair b P γ (max r D₀) u (c₂ u)) :
    ∃ c₂ : ℝ → ℝ, (∀ u, 0 < u → 0 < c₂ u) ∧ ∀ P : ℤ[X], P.natDegree = d →
      0 < P.leadingCoeff → ∀ u : ℝ, 0 < u → DualPair b P γ r u (c₂ u) D₀ := by
  obtain ⟨c₂, hc₂, hN⟩ := h
  have hpure : ∃ c₂' : ℝ → ℝ, (∀ u, 0 < u → 0 < c₂' u) ∧ ∀ P : ℤ[X], P.natDegree = d →
      0 < P.leadingCoeff → ∀ u : ℝ, 0 < u →
        CubeBox.PurePairCube b P γ (max r D₀) u (c₂' u) :=
    ⟨fun u => min (c₂ u) (u / 3), fun u hu => lt_min (hc₂ u hu) (by linarith),
      fun P hPd hPl u hu => PureDigitCube.purePairCube_of_nonresonant b P γ (max r D₀) u (c₂ u)
        hu (hc₂ u hu) (hN P hPd hPl u hu)⟩
  obtain ⟨c, hc, hP⟩ := CubeBox.dualIns2_cubePair_at b d γ D₀ r hr hpure
  exact ⟨c, hc, fun P hPd hPl u hu => dualPair_of_cubePair b P γ r u (c u) D₀
    (cubePair_bridge b P γ r u (c u) D₀ hu (by omega) hPl (hP P hPd hPl u hu))⟩

/-- `DualPair` at one point from fixed-offset `MCPair` data there (`q = max r D₀`). -/
theorem dualPair_of_mc_at (b : ℕ) (d : ℕ) (hd : 1 ≤ d) (γ : ℝ) (D₀ r : ℕ) (hr : 2 ≤ r)
    (h : ∀ u : ℝ, 0 < u → ∃ c : ℝ, 0 < c ∧ ∃ η : ℝ, 0 < η ∧
      ∀ P : ℤ[X], P.natDegree = d → 0 < P.leadingCoeff → MCPair b P γ (max r D₀) u c η) :
    ∃ c₂ : ℝ → ℝ, (∀ u, 0 < u → 0 < c₂ u) ∧ ∀ P : ℤ[X], P.natDegree = d →
      0 < P.leadingCoeff → ∀ u : ℝ, 0 < u → DualPair b P γ r u (c₂ u) D₀ := by
  classical
  let c : ℝ → ℝ := fun u => if hu : 0 < u then (h u hu).choose else 1
  let η : ℝ → ℝ := fun u => if hu : 0 < u then (h u hu).choose_spec.2.choose else 1
  have hc : ∀ u, 0 < u → 0 < c u := fun u hu => by
    simp only [c, dif_pos hu]; exact (h u hu).choose_spec.1
  have hη : ∀ u, 0 < u → 0 < η u := fun u hu => by
    simp only [η, dif_pos hu]; exact (h u hu).choose_spec.2.choose_spec.1
  have hM : ∀ u (hu : 0 < u), ∀ P : ℤ[X], P.natDegree = d → 0 < P.leadingCoeff →
      MCPair b P γ (max r D₀) u (c u) (η u) := fun u hu P hPd hPl => by
    simp only [c, η, dif_pos hu]; exact (h u hu).choose_spec.2.choose_spec.2 P hPd hPl
  refine dualPair_of_nonRes_at b d hd γ D₀ r hr
    ⟨fun u => min (c u / 2) (min (η u) (1 / 2)),
      fun u hu => lt_min (by linarith [hc u hu]) (lt_min (hη u hu) (by norm_num)),
      fun P hPd hPl u hu => nonResPair_of_mc b P γ (max r D₀) u (c u) (η u) (hη u hu)
        (hM u hu P hPd hPl)⟩

/-- **PROVED**: the pair clause of `DualBoxInput` at every point with `d ≠ 2`. -/
theorem dualPair_at_ne2 (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 1 ≤ d) (hd2 : d ≠ 2) (γ : ℝ)
    (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D₀ r : ℕ) (hr : 2 ≤ r) :
    ∃ c₂ : ℝ → ℝ, (∀ u, 0 < u → 0 < c₂ u) ∧ ∀ P : ℤ[X], P.natDegree = d →
      0 < P.leadingCoeff → ∀ u : ℝ, 0 < u → DualPair b P γ r u (c₂ u) D₀ := by
  rcases Nat.lt_or_ge d 3 with hd3 | hd3
  · have hd' : d = 1 := by omega
    subst hd'
    exact dualPair_of_nonRes_at b 1 le_rfl γ D₀ r hr
      (IntMCLow1.nonResPair_deg1 b hb γ hγ (max r D₀) (le_trans hr (le_max_left _ _)))
  · exact dualPair_of_mc_at b d hd γ D₀ r hr
      (fun u hu => IntMCPD.mcPair_deg3_holds b hb d hd3 γ hγ (max r D₀) u hu)

/-! ### The one open node and the rows -/

/-- **The single open node of rows 1.3, 1.4, 4.1** (OPEN): the pair clause of `lem:dual-insert`
(`DualPair`, dual functions `D₁(k₁x) · conj D₂(k₂x)` inserted, uniform in `M`, `g₁`, `g₂`) for
quadratic `P`, savings `c₂(u)` chosen before `P`. -/
def Deg2DualPair : Prop :=
  ∀ b : ℕ, 2 ≤ b → ∀ γ : ℝ, (∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) → ∀ D₀ r : ℕ, 2 ≤ r →
    ∃ c₂ : ℝ → ℝ, (∀ u, 0 < u → 0 < c₂ u) ∧ ∀ P : ℤ[X], P.natDegree = 2 →
      0 < P.leadingCoeff → ∀ u : ℝ, 0 < u → DualPair b P γ r u (c₂ u) D₀

/-- **PROVED**: `lem:dual-insert` (`DualBoxInput`) from its `d = 2` pair clause alone. -/
theorem dualBox_of_deg2DualPair (h : Deg2DualPair) : DualBoxInput := by
  intro b hb d hd γ hγ D₀ r hr
  obtain ⟨u₀, hu₀, c₁, hc₁, hS⟩ := dualSingle_at b hb d hd γ hγ D₀ r hr
  have hP : ∃ c₂ : ℝ → ℝ, (∀ u, 0 < u → 0 < c₂ u) ∧ ∀ P : ℤ[X], P.natDegree = d →
      0 < P.leadingCoeff → ∀ u : ℝ, 0 < u → DualPair b P γ r u (c₂ u) D₀ := by
    by_cases hd2 : d = 2
    · subst hd2; exact h b hb γ hγ D₀ r hr
    · exact dualPair_at_ne2 b hb d hd hd2 γ hγ D₀ r hr
  obtain ⟨c₂, hc₂, hPP⟩ := hP
  exact ⟨u₀, hu₀, c₁, hc₁, c₂, hc₂, fun P hPd hPl =>
    ⟨hS P hPd hPl, fun u hu => hPP P hPd hPl u hu⟩⟩

/-- **PROVED**: the old route still closes the new node (`Deg2PairWinOpen → Deg2DualPair`). -/
theorem deg2DualPair_of_winOpen (h : IntMCLow3.Deg2PairWinOpen) : Deg2DualPair :=
  fun b hb γ hγ D₀ r hr => dualPair_of_mc_at b 2 (by norm_num) γ D₀ r hr
    (fun u hu => IntMCLow3.deg2Pair_of_win h b hb γ hγ (max r D₀)
      (le_trans hr (le_max_left _ _)) u hu)

/-- **Row 1.3 / 1.4: `thm:ur-uniform`** (frozen spec) from the one open node `Deg2DualPair`. -/
theorem ur_uniform_holds_or_reduced (h : Deg2DualPair) : type_of% @H4P.SpecHL.ur_uniform :=
  ur_uniform_of_dualBox (dualBox_of_deg2DualPair h)

/-- **Row 4.1: `cor:prime-tuples`** (frozen spec) from `Deg2DualPair` and [KKL26]. -/
theorem prime_tuples_holds_or_reduced (h : Deg2DualPair) (hKKL : H4P.HL.UR.KKL26_PolyPET) :
    type_of% @H4P.SpecHL.prime_tuples :=
  prime_tuples_of_dualBox_and_KKL26 (dualBox_of_deg2DualPair h) hKKL

/-- **`lem:dual-insert`** (`DualBoxInput`) from `Deg2DualPair`. -/
theorem dual_insert_holds_or_reduced (h : Deg2DualPair) : DualBoxInput :=
  dualBox_of_deg2DualPair h

end H4P.HL.UR.DC.DualIns2

#print axioms H4P.HL.UR.DC.DualIns2.dualSingle_at
#print axioms H4P.HL.UR.DC.DualIns2.dualPair_at_ne2
#print axioms H4P.HL.UR.DC.DualIns2.dualBox_of_deg2DualPair
#print axioms H4P.HL.UR.DC.DualIns2.deg2DualPair_of_winOpen
#print axioms H4P.HL.UR.DC.DualIns2.ur_uniform_holds_or_reduced
#print axioms H4P.HL.UR.DC.DualIns2.prime_tuples_holds_or_reduced
#print axioms H4P.HL.UR.DC.DualIns2.dual_insert_holds_or_reduced
