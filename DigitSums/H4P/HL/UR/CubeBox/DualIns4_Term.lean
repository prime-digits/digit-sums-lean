import DigitSums.H4P.HL.UR.H4P_UrDualElim
import DigitSums.H4.GowersDefs
import DigitSums.H4P.HL.UR.DCFinal

/-!
# DualIns4 (node N6b in the `q = 0` terminal shape): carried dual factors and their removal

Paper 4, `lem:dual-insert` (v8 §4, App. G terminal): the construction runs on the plain pair sum
with the dual product `D₁(k₁x) conj D₂(k₂x)` carried as a `1`-bounded factor.  At the terminal
corners (positions `z ω + Q y`, `ω ∈ {0,1}^N`, terminal variable `y ∈ [0, Y)`), the carried
factor is a product of `2^N · m` dual functions at AFFINE arguments in `y`, all with slope
`b_i Q`, and it is removed by `r` unrestricted `y`-shift steps
(`H4P.HL.UR.dual_insert_simultaneous_elim`).  The output is the Fejér `r`-cube, in `y`, of the
dual-free terminal product, i.e. a cube with `N + r` directions whose `r` new directions are the
`y`-translates `Q s_j`.

Here (no `sorry`):
* `dualProdI`: the dual product indexed by any finite type, `dualProdI_eq_dualProd` (reindexing),
  `norm_dualProdI_le_one`;
* **`pairWeight_eq`**: the pair weight `D₁(k₁x) conj D₂(k₂x)` is a `Bool`-indexed dual product
  with arguments `k_i x` (slopes `k₁, k₂`);
* **`dualProdI_affine`**: restriction along `x = x₀ + Q y` stays a dual product (slopes `b_i Q`);
* **`dualProdI_mul_conj_shift`**: one Cauchy–Schwarz / van der Corput step `W(n) conj W(n + h)`
  stays a dual product (index `ι ⊕ ι`): the carried factor is closed under the High stage's
  differencing;
* **`cube_dualProdI`**: the carried factor at the terminal corners
  `∏_ω 𝒞^{|ω|} W(z ω + Q y)` is ONE dual product (index `{0,1}^N × ι`) at affine arguments in `y`;
* **`term_dual_elim`** (N6b at the `q = 0` terminal): for any terminal integrand `F` and any carried
  dual product `W`,
  `‖Y⁻¹ Σ_{y<Y} ∏_ω 𝒞^{|ω|}(F · W)(z ω + Q y)‖^{2^r}
      ≤ (1 + (J-1)/Y)^{2^r-1} Σ_{s ∈ (-J,J)^r} Fej_J(s) ‖Y⁻¹ Σ_{y<Y} cubeProdZ (termA F) y s‖`,
  uniformly in `M`, `g`, the number of copies, `N`, `z`, `Q`;
* **`cubeProdZ_termA_of_mem`** / **`cubeProdZ_termA_of_not_mem`**: the right side is the dual-free
  `(N + r)`-cube `∏_{ω'} ∏_ω 𝒞^{|ω'|+|ω|} F(z ω + Q(y + ω'·s))` (with the range cut-off).
-/

open Finset BigOperators

namespace H4P.HL.UR.DC.DualIns4

open H4P.SpecHL H4P.HL.UR

noncomputable section

/-- `H4.cpow ω = 𝒞^{|ω|}`. -/
theorem cpow_eq_conjPow {N : ℕ} (ω : Fin N → Bool) (z : ℂ) :
    H4.cpow ω z = conjPow (cubeWeight ω) z := rfl

theorem cpow_mul {N : ℕ} (ω : Fin N → Bool) (z w : ℂ) :
    H4.cpow ω (z * w) = H4.cpow ω z * H4.cpow ω w := by
  rw [cpow_eq_conjPow, cpow_eq_conjPow, cpow_eq_conjPow, conjPow_mul]

/-! ### Dual products over a finite index -/

/-- `∏_{i ∈ ι} 𝒞^{ε_i} D_{g_i}(a_i + b_i y)` with `D_g = dualFn r M g`. -/
def dualProdI {ι : Type*} [Fintype ι] (r M : ℕ) [NeZero M] (g : ι → ZMod M → ℂ) (ε : ι → ℕ)
    (a b : ι → ZMod M) (y : ℤ) : ℂ :=
  ∏ i, conjPow (ε i) (dualFn r M (g i) (a i + b i * (y : ZMod M)))

theorem dualProdI_eq_dualProd {ι : Type*} [Fintype ι] (r M : ℕ) [NeZero M]
    (g : ι → ZMod M → ℂ) (ε : ι → ℕ) (a b : ι → ZMod M) (y : ℤ) :
    dualProdI r M g ε a b y =
      dualProd r M (Fintype.card ι) (fun j => g ((Fintype.equivFin ι).symm j))
        (fun j => ε ((Fintype.equivFin ι).symm j)) (fun j => a ((Fintype.equivFin ι).symm j))
        (fun j => b ((Fintype.equivFin ι).symm j)) y := by
  unfold dualProdI dualProd
  exact (Equiv.prod_comp (Fintype.equivFin ι).symm
    (fun i => conjPow (ε i) (dualFn r M (g i) (a i + b i * (y : ZMod M))))).symm

theorem norm_dualProdI_le_one {ι : Type*} [Fintype ι] (r M : ℕ) [NeZero M]
    (g : ι → ZMod M → ℂ) (hg : ∀ i x, ‖g i x‖ ≤ 1) (ε : ι → ℕ) (a b : ι → ZMod M) (y : ℤ) :
    ‖dualProdI r M g ε a b y‖ ≤ 1 := by
  classical
  unfold dualProdI
  exact prod_norm_le_one _ _ fun i _ => by
    rw [norm_conjPow]; exact norm_dualFn_le_one r M (g i) (hg i) _

/-- the pair weight is a `Bool`-indexed dual product with slopes `k₁, k₂`. -/
theorem pairWeight_eq (r M : ℕ) [NeZero M] (g₁ g₂ : ZMod M → ℂ) (k₁ k₂ x : ℕ) :
    dualFn r M g₁ ((k₁ * x : ℕ) : ZMod M) * starRingEnd ℂ (dualFn r M g₂ ((k₂ * x : ℕ) : ZMod M))
      = dualProdI (ι := Bool) r M (fun i => if i then g₂ else g₁) (fun i => if i then 1 else 0)
          (fun _ => 0) (fun i => if i then (k₂ : ZMod M) else (k₁ : ZMod M)) (x : ℤ) := by
  unfold dualProdI
  rw [Fintype.prod_bool]
  simp only [ite_true, Bool.false_eq_true, ite_false, zero_add]
  have h0 : ∀ z : ℂ, conjPow 0 z = z := fun z => by unfold conjPow; simp
  have h1 : ∀ z : ℂ, conjPow 1 z = starRingEnd ℂ z := fun z => by unfold conjPow; simp
  rw [h0, h1]
  push_cast
  ring

/-- restriction along `x = x₀ + Q y`: still a dual product, slopes multiplied by `Q`. -/
theorem dualProdI_affine {ι : Type*} [Fintype ι] (r M : ℕ) [NeZero M]
    (g : ι → ZMod M → ℂ) (ε : ι → ℕ) (a b : ι → ZMod M) (x₀ Q y : ℤ) :
    dualProdI r M g ε a b (x₀ + Q * y)
      = dualProdI r M g ε (fun i => a i + b i * (x₀ : ZMod M)) (fun i => b i * (Q : ZMod M)) y := by
  unfold dualProdI
  refine Finset.prod_congr rfl fun i _ => ?_
  congr 2
  push_cast
  ring

/-- one differencing step: `W(n) conj W(n + h)` is a dual product on `ι ⊕ ι`. -/
theorem dualProdI_mul_conj_shift {ι : Type*} [Fintype ι] (r M : ℕ) [NeZero M]
    (g : ι → ZMod M → ℂ) (ε : ι → ℕ) (a b : ι → ZMod M) (n h : ℤ) :
    dualProdI r M g ε a b n * starRingEnd ℂ (dualProdI r M g ε a b (n + h))
      = dualProdI (ι := ι ⊕ ι) r M (Sum.elim g g) (Sum.elim ε (fun i => ε i + 1))
          (Sum.elim a (fun i => a i + b i * (h : ZMod M))) (Sum.elim b b) n := by
  unfold dualProdI
  rw [Fintype.prod_sum_type, map_prod]
  simp only [Sum.elim_inl, Sum.elim_inr]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← conjPow_conj, conjPow_add]
  have h1 : ∀ z : ℂ, conjPow 1 z = starRingEnd ℂ z := fun z => by unfold conjPow; simp
  rw [← h1, ← conjPow_add, ← conjPow_add]
  congr 2
  push_cast
  ring

/-- the carried factor at the terminal corners is ONE dual product, affine in `y`. -/
theorem cube_dualProdI {ι : Type*} [Fintype ι] (r M : ℕ) [NeZero M]
    (g : ι → ZMod M → ℂ) (ε : ι → ℕ) (a b : ι → ZMod M) (N : ℕ) (z : (Fin N → Bool) → ℤ)
    (Q y : ℤ) :
    ∏ ω : Fin N → Bool, H4.cpow ω (dualProdI r M g ε a b (z ω + Q * y))
      = dualProdI (ι := (Fin N → Bool) × ι) r M (fun p => g p.2)
          (fun p => cubeWeight p.1 + ε p.2) (fun p => a p.2 + b p.2 * (z p.1 : ZMod M))
          (fun p => b p.2 * (Q : ZMod M)) y := by
  unfold dualProdI
  rw [Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun ω _ => ?_
  rw [cpow_eq_conjPow, conjPow_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← conjPow_add]
  congr 2
  push_cast
  ring

/-- the elimination theorem for a dual product over any finite index. -/
theorem dualI_elim (r M : ℕ) [NeZero M] {ι : Type*} [Fintype ι] (Y J : ℕ) (hY : 1 ≤ Y)
    (hJ : 1 ≤ J) (A : ℤ → ℂ) (hA : ∀ y : ℤ, y ∉ Ico (0 : ℤ) Y → A y = 0)
    (g : ι → ZMod M → ℂ) (hg : ∀ i x, ‖g i x‖ ≤ 1) (ε : ι → ℕ) (a b : ι → ZMod M) :
    ‖((Y : ℂ)⁻¹) * ∑ y ∈ Ico (0 : ℤ) Y, A y * dualProdI r M g ε a b y‖ ^ (2 ^ r) ≤
      (1 + ((J : ℝ) - 1) / (Y : ℝ)) ^ (2 ^ r - 1) *
        ∑ s ∈ Fintype.piFinset (fun _ : Fin r => Ioo (-(J : ℤ)) J),
          (∏ j : Fin r, fejerWeight J (s j)) *
          ‖((Y : ℂ)⁻¹) * ∑ y ∈ Ico (0 : ℤ) Y, cubeProdZ A y s‖ := by
  simp_rw [dualProdI_eq_dualProd]
  exact dual_insert_simultaneous_elim r M (Fintype.card ι) Y J hY hJ A hA _
    (fun j x => hg _ x) _ _ _

/-- the dual-free terminal product, cut off to `[0, Y)`. -/
def termA (N : ℕ) (z : (Fin N → Bool) → ℤ) (Q : ℤ) (F : ℤ → ℂ) (Y : ℕ) (y : ℤ) : ℂ :=
  if y ∈ Ico (0 : ℤ) Y then ∏ ω : Fin N → Bool, H4.cpow ω (F (z ω + Q * y)) else 0

/-- **N6b at the `q = 0` terminal (PROVED)**: `r` unrestricted `y`-shift steps remove any carried
dual product from the terminal mean, uniformly in `M`, the `g_i`, the number of copies, `N`, `z`,
`Q`; the output is the Fejér `r`-cube in `y` of the dual-free terminal product. -/
theorem term_dual_elim (r M : ℕ) [NeZero M] {ι : Type*} [Fintype ι] (g : ι → ZMod M → ℂ)
    (hg : ∀ i x, ‖g i x‖ ≤ 1) (ε : ι → ℕ) (a b : ι → ZMod M) (N : ℕ) (z : (Fin N → Bool) → ℤ)
    (Q : ℤ) (F : ℤ → ℂ) (Y J : ℕ) (hY : 1 ≤ Y) (hJ : 1 ≤ J) :
    ‖((Y : ℂ)⁻¹) * ∑ y ∈ Ico (0 : ℤ) Y, ∏ ω : Fin N → Bool,
        H4.cpow ω (F (z ω + Q * y) * dualProdI r M g ε a b (z ω + Q * y))‖ ^ (2 ^ r) ≤
      (1 + ((J : ℝ) - 1) / (Y : ℝ)) ^ (2 ^ r - 1) *
        ∑ s ∈ Fintype.piFinset (fun _ : Fin r => Ioo (-(J : ℤ)) J),
          (∏ j : Fin r, fejerWeight J (s j)) *
          ‖((Y : ℂ)⁻¹) * ∑ y ∈ Ico (0 : ℤ) Y, cubeProdZ (termA N z Q F Y) y s‖ := by
  have hA : ∀ y : ℤ, y ∉ Ico (0 : ℤ) Y → termA N z Q F Y y = 0 := by
    intro y hy; unfold termA; rw [if_neg hy]
  have hsum : ∑ y ∈ Ico (0 : ℤ) Y, ∏ ω : Fin N → Bool,
        H4.cpow ω (F (z ω + Q * y) * dualProdI r M g ε a b (z ω + Q * y))
      = ∑ y ∈ Ico (0 : ℤ) Y, termA N z Q F Y y *
          dualProdI (ι := (Fin N → Bool) × ι) r M (fun p => g p.2)
            (fun p => cubeWeight p.1 + ε p.2) (fun p => a p.2 + b p.2 * (z p.1 : ZMod M))
            (fun p => b p.2 * (Q : ZMod M)) y := by
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [← cube_dualProdI r M g ε a b N z Q y]
    unfold termA
    rw [if_pos hy, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun ω _ => cpow_mul ω _ _
  have hel := dualI_elim (ι := (Fin N → Bool) × ι) r M Y J hY hJ (termA N z Q F Y) hA
    (fun p => g p.2) (fun p x => hg p.2 x) (fun p => cubeWeight p.1 + ε p.2)
    (fun p => a p.2 + b p.2 * (z p.1 : ZMod M)) (fun p => b p.2 * (Q : ZMod M))
  rw [hsum]
  exact hel

/-- unfolding the output: in range, `cubeProdZ (termA …) y s` is the dual-free `(N + r)`-cube. -/
theorem cubeProdZ_termA_of_mem {r : ℕ} (N : ℕ) (z : (Fin N → Bool) → ℤ) (Q : ℤ) (F : ℤ → ℂ)
    (Y : ℕ) (y : ℤ) (s : Fin r → ℤ)
    (hin : ∀ ω' : Fin r → Bool, y + (∑ j : Fin r, if ω' j then s j else 0) ∈ Ico (0 : ℤ) Y) :
    cubeProdZ (termA N z Q F Y) y s
      = ∏ ω' : Fin r → Bool, ∏ ω : Fin N → Bool,
          conjPow (cubeWeight ω' + cubeWeight ω)
            (F (z ω + Q * (y + ∑ j : Fin r, if ω' j then s j else 0))) := by
  unfold cubeProdZ
  refine Finset.prod_congr rfl fun ω' _ => ?_
  unfold termA
  rw [if_pos (hin ω'), conjPow_prod]
  refine Finset.prod_congr rfl fun ω _ => ?_
  rw [cpow_eq_conjPow, conjPow_add]

/-- out of range, `cubeProdZ (termA …) y s = 0`. -/
theorem cubeProdZ_termA_of_not_mem {r : ℕ} (N : ℕ) (z : (Fin N → Bool) → ℤ) (Q : ℤ)
    (F : ℤ → ℂ) (Y : ℕ) (y : ℤ) (s : Fin r → ℤ) (ω' : Fin r → Bool)
    (hout : y + (∑ j : Fin r, if ω' j then s j else 0) ∉ Ico (0 : ℤ) Y) :
    cubeProdZ (termA N z Q F Y) y s = 0 := by
  classical
  unfold cubeProdZ
  refine Finset.prod_eq_zero (Finset.mem_univ ω') ?_
  unfold termA
  rw [if_neg hout]
  unfold conjPow
  split_ifs <;> simp

end

end H4P.HL.UR.DC.DualIns4

#print axioms H4P.HL.UR.DC.DualIns4.pairWeight_eq
#print axioms H4P.HL.UR.DC.DualIns4.dualProdI_affine
#print axioms H4P.HL.UR.DC.DualIns4.dualProdI_mul_conj_shift
#print axioms H4P.HL.UR.DC.DualIns4.cube_dualProdI
#print axioms H4P.HL.UR.DC.DualIns4.term_dual_elim
#print axioms H4P.HL.UR.DC.DualIns4.cubeProdZ_termA_of_mem
#print axioms H4P.HL.UR.DC.DualIns4.cubeProdZ_termA_of_not_mem
