import DigitSums.H4P.HL.UR.DCCore
import DigitSums.H4P.HL.UR.CubeBox.Q11762

/-!
# Bridge: the app's `cubeBox_of_pureDigitCube` (Q11762) to the repository's `CubeBoxInput`

Q11762 is a standalone file: it restates Duet A's definitions in its own namespace
`H4P.HL.UR.DC.CubeBox`. Every restated definition is definitionally the repository's, except the
digit sum: Q11762 uses `(Nat.digits b n.natAbs).sum`, the repository's `H4P.SpecHL.sb` uses
`(Nat.digits b n.toNat).sum`. They agree for `n ≥ 0`, and every argument `P(kx)` in `CubeBoxInput`
is `≥ 0` once `X` is past the last sign change of `P` (positive leading coefficient). So the two
`CubeBoxInput`s agree after enlarging the threshold `X₁`, which this file proves.

Result (no `sorry`, standard axioms only):
`cubeBox_of_pureDigitCube : CubeBox.PureDigitCubeInput → H4P.HL.UR.DC.CubeBoxInput`,
hence `thm:ur-uniform`, `cor:prime-tuples` (with [KKL26]) and `lem:dual-insert` from
`PureDigitCubeInput`.
-/

open Finset BigOperators Polynomial Filter

namespace H4P.HL.UR.DC.CubeBoxBridge

/-- An integer polynomial of positive degree with positive leading coefficient is `≥ 0` at all
large natural numbers. -/
lemma eventually_eval_nonneg (P : ℤ[X]) (hd : 1 ≤ P.natDegree) (hl : 0 < P.leadingCoeff) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 0 ≤ P.eval (n : ℤ) := by
  set Q : ℝ[X] := P.map (Int.castRingHom ℝ) with hQ
  have hinj : Function.Injective (Int.castRingHom ℝ) := Int.cast_injective
  have hdegQ : 0 < Q.degree := by
    rw [hQ, Polynomial.degree_map_eq_of_injective hinj]
    exact Polynomial.natDegree_pos_iff_degree_pos.mp (by omega)
  have hlQ : 0 ≤ Q.leadingCoeff := by
    rw [hQ, Polynomial.leadingCoeff_map_of_injective hinj, eq_intCast]
    exact_mod_cast hl.le
  have ht := Polynomial.tendsto_atTop_of_leadingCoeff_nonneg (P := Q) hdegQ hlQ
  obtain ⟨A, hA⟩ := Filter.eventually_atTop.mp (ht.eventually (Filter.eventually_ge_atTop 0))
  refine ⟨⌈A⌉₊, fun n hn => ?_⟩
  have hAn : A ≤ (n : ℝ) := (Nat.le_ceil A).trans (by exact_mod_cast hn)
  have h := hA (n : ℝ) hAn
  have : Q.eval (n : ℝ) = ((P.eval (n : ℤ) : ℤ) : ℝ) := by
    rw [hQ, Polynomial.eval_natCast_map]; simp
  rw [this] at h
  exact_mod_cast h

lemma sb_eq (b : ℕ) (n : ℤ) (hn : 0 ≤ n) : H4P.SpecHL.sb b n = CubeBox.sb b n := by
  unfold H4P.SpecHL.sb CubeBox.sb
  congr 2
  omega

lemma locCube_eq (r : ℕ) (A : ℤ → ℂ) (Y J : ℕ) :
    H4P.HL.UR.DC.locCube r A Y J = CubeBox.locCube r A Y J := rfl

lemma win_congr (F G : ℕ → ℂ) (a Y : ℕ) (h : ∀ x, a ≤ x → F x = G x) :
    H4P.HL.UR.DC.win F a Y = CubeBox.win G a Y := by
  funext y
  unfold H4P.HL.UR.DC.win CubeBox.win
  split_ifs with hy
  · exact h _ (by omega)
  · rfl

lemma psi1_eq (b : ℕ) (P : ℤ[X]) (γ : ℝ) (k : ℕ) (R : ℝ[X]) (x : ℕ)
    (hx : 0 ≤ P.eval ((k * x : ℕ) : ℤ)) :
    H4P.HL.UR.DC.psi1 b P γ k R x = CubeBox.psi1 b P γ k R x := by
  unfold H4P.HL.UR.DC.psi1 CubeBox.psi1
  rw [sb_eq b _ hx]; rfl

lemma psi2_eq (b : ℕ) (P : ℤ[X]) (γ : ℝ) (k₁ k₂ : ℕ) (R : ℝ[X]) (x : ℕ)
    (h₁ : 0 ≤ P.eval ((k₁ * x : ℕ) : ℤ)) (h₂ : 0 ≤ P.eval ((k₂ * x : ℕ) : ℤ)) :
    H4P.HL.UR.DC.psi2 b P γ k₁ k₂ R x = CubeBox.psi2 b P γ k₁ k₂ R x := by
  unfold H4P.HL.UR.DC.psi2 CubeBox.psi2
  rw [sb_eq b _ h₁, sb_eq b _ h₂]; rfl

/-- **`CubeBoxInput` (repository definition) from Q11762's `PureDigitCubeInput`.** -/
theorem cubeBox_of_pureDigitCube (h : CubeBox.PureDigitCubeInput) :
    H4P.HL.UR.DC.CubeBoxInput := by
  intro b hb d hd γ hγ D₀ r hr
  obtain ⟨u₀, hu₀, c₁, hc₁, c₂, hc₂, hP⟩ :=
    CubeBox.cubeBox_of_pureDigitCube h b hb d hd γ hγ D₀ r hr
  refine ⟨u₀, hu₀, c₁, hc₁, c₂, hc₂, fun P hPd hPl => ?_⟩
  obtain ⟨hS, hPair⟩ := hP P hPd hPl
  obtain ⟨N, hN⟩ := eventually_eval_nonneg P (by omega) hPl
  have hpos : ∀ X k x : ℕ, N ≤ X → 1 ≤ k → X ≤ x → 0 ≤ P.eval ((k * x : ℕ) : ℤ) := by
    intro X k x hX hk hx
    apply hN
    calc N ≤ X := hX
      _ ≤ x := hx
      _ = 1 * x := (one_mul x).symm
      _ ≤ k * x := Nat.mul_le_mul_right x hk
  refine ⟨?_, fun u hu => ?_⟩
  · obtain ⟨C₁, X₁, hC⟩ := hS
    refine ⟨C₁, max X₁ N, fun X hX k hk hku a a' ha haa ha' R hR => ?_⟩
    obtain ⟨J, hJ1, hJ2, hb'⟩ :=
      hC X (le_of_max_le_left hX) k hk hku a a' ha haa ha' R hR
    refine ⟨J, hJ1, hJ2, ?_⟩
    rw [locCube_eq, win_congr _ (CubeBox.psi1 b P γ k R) a (a' - a)
      (fun x hx => psi1_eq b P γ k R x (hpos X k x (le_of_max_le_right hX) hk (ha.trans hx)))]
    exact hb'
  · obtain ⟨C₂, X₂, hC⟩ := hPair u hu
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
    rw [locCube_eq, win_congr _ (CubeBox.psi2 b P γ k₁ k₂ (R k₁ k₂)) (a k₁ k₂) _
      (fun x hx => psi2_eq b P γ k₁ k₂ (R k₁ k₂) x
        (hpos X k₁ x hXN hk₁' ((haa k₁ k₂).1.trans hx))
        (hpos X k₂ x hXN hk₂' ((haa k₁ k₂).1.trans hx)))]

/-- **`thm:ur-uniform`** (frozen spec) from `PureDigitCubeInput`. -/
theorem ur_uniform_of_pureDigitCube (h : CubeBox.PureDigitCubeInput) :
    type_of% @H4P.SpecHL.ur_uniform :=
  H4P.HL.UR.DC.ur_uniform_of_cubeBox (cubeBox_of_pureDigitCube h)

/-- **`cor:prime-tuples`** (frozen spec) from `PureDigitCubeInput` and [KKL26, Thm 1.1]. -/
theorem prime_tuples_of_pureDigitCube_and_KKL26 (h : CubeBox.PureDigitCubeInput)
    (hKKL : H4P.HL.UR.KKL26_PolyPET) : type_of% @H4P.SpecHL.prime_tuples :=
  H4P.HL.UR.DC.prime_tuples_of_cubeBox_and_KKL26 (cubeBox_of_pureDigitCube h) hKKL

/-- **`lem:dual-insert`** (its conclusion `DualBoxInput`) from `PureDigitCubeInput`. -/
theorem dual_insert_of_pureDigitCube (h : CubeBox.PureDigitCubeInput) :
    H4P.HL.UR.DC.DualBoxInput :=
  H4P.HL.UR.DC.dual_insert_of_cubeBox (cubeBox_of_pureDigitCube h)

end H4P.HL.UR.DC.CubeBoxBridge

#print axioms H4P.HL.UR.DC.CubeBoxBridge.cubeBox_of_pureDigitCube
#print axioms H4P.HL.UR.DC.CubeBoxBridge.ur_uniform_of_pureDigitCube
#print axioms H4P.HL.UR.DC.CubeBoxBridge.prime_tuples_of_pureDigitCube_and_KKL26
#print axioms H4P.HL.UR.DC.CubeBoxBridge.dual_insert_of_pureDigitCube
