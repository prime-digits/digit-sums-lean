import Mathlib
import DigitSums.H1.RedMParseval
import DigitSums.H1.SquareDiscard

/-!
# (B4) of `prop:both` for the `X` side, nonzero lifts: multiplicities and pair cells

Source: `/tmp/final/P1.tex`, proof of `prop:both`, (B4) and its proof, ll. 2156–2170. The text:
"For each fixed `p, n`, `E_{v,shift,z,j≠0} |S_X|² ≺ A²/Q`, normalizing the last sums by `WL`.
… First restrict to units and `z ≠ 0`. … The products `jz'` are nonzero of size `≺ WL/d ≍ R`,
with divisor multiplicity. Parseval costs `≺ R` times the number of pairs in the class …
Summed over `D` for this `d`, there are `≪ A²/d` pairs since `d ∣ x' - x ≠ 0`. Before
normalization the cost per divisor is `≺ d² R A²/d = q₁A²`. Divide by `q₁ W L`."

Here, for the concrete mode sum
`S_X(b, z, j) = Σ_{x, x' ∈ X, b(x̄' - x̄) ≡ z} c(x, x') e(j b x̄ / q)` (`b` a unit mod `q`):
* `reach_card_le`: the number of `(z, j)` with `jz` in one class mod `q` is at most
  `T · (2 J₀ Z₀ / q + 1)` when every product value has at most `T` factorizations
  (`|z| ≤ Z₀`, `|j| ≤ J₀`); `fiber_card_le`: `T ≤ 2 τ(|n|)` for nonzero `Z, J` (the text's
  "divisor multiplicity").
* `gcd_unit_mul`, `gcd_inv_sub`: `(x̄' - x̄, q) = (x - x', q)` for units (the text's
  `d ∣ x' - x`).
* `b4_nonzero`: `Σ_{b unit} Σ_{z∈Z} Σ_{j∈J} |S_X(b,z,j)|²
   ≤ q · M · μ² · Σ_{x,x' ∈ X, x ≢ x' (q)} (x - x', q)`,
  when no `z ∈ Z` is `≡ 0 (mod q)` (the text's `z ≠ 0` restriction, `|z| < q`), every frequency is
  reached by at most `M` pairs `(z, j)`, at most `μ` elements of `X` share a residue, `|c| ≤ 1`
  and all `x ∈ X` are units mod `q`. With `M ≺ 1` (`J₀Z₀ ≍ N^ε q`), `μ ≺ 1` and the divisor sum
  `Σ_{x ≢ x'} (x - x', q) ≺ A²`, this is the text's `≺ q A²`, i.e. `≺ A²/Q` after dividing by
  `q W L`.

Rigor: proved in Lean (standard axioms).
-/

open Finset
open scoped BigOperators ComplexConjugate

noncomputable section

namespace DigitSums.H1.RedM

set_option linter.unusedSectionVars false

variable {q : ℕ} [NeZero q]

/-! ### Multiplicity of a frequency -/

/-- Integers in `[-M, M]` in one class modulo `q`: at most `2M/q + 1`. -/
lemma card_int_class_le (M : ℕ) (c : ZMod q) :
    ((Finset.Icc (-(M : ℤ)) M).filter (fun n : ℤ => (n : ZMod q) = c)).card
      ≤ (2 * M) / q + 1 := by
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  set r := (c + (M : ZMod q)).val with hr
  calc ((Finset.Icc (-(M : ℤ)) M).filter (fun n : ℤ => (n : ZMod q) = c)).card
      ≤ ((Finset.Icc 0 (2 * M)).filter (fun n : ℕ => n ≡ r [MOD q])).card := by
        apply Finset.card_le_card_of_injOn (fun n : ℤ => (n + M).toNat)
        · intro n hn
          simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_ofPred_eq] at hn
          simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_ofPred_eq]
          refine ⟨⟨Nat.zero_le _, by omega⟩, ?_⟩
          rw [← ZMod.natCast_eq_natCast_iff, hr, ZMod.natCast_zmod_val]
          have : (((n + M).toNat : ℕ) : ZMod q) = ((n + M : ℤ) : ZMod q) := by
            rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
          rw [this]; push_cast; rw [hn.2]
        · intro n1 h1 n2 h2 h
          simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_ofPred_eq] at h1 h2
          simp only at h
          omega
    _ ≤ (2 * M) / q + 1 - 0 / q := SquareDiscard_aux_nat 0 (2 * M) q r hq
    _ = (2 * M) / q + 1 := by simp

/-- **Multiplicity of a frequency** (`prop:both`, l. 2164): if `|z| ≤ Z₀`, `|j| ≤ J₀` and each
value `jz` has at most `T` factorizations, at most `T (2J₀Z₀/q + 1)` pairs reach `(D, t)`.

Rigor: proved in Lean (standard axioms). -/
theorem reach_card_le (Z J : Finset ℤ) (Z0 J0 : ℕ) (hZ : ∀ z ∈ Z, |z| ≤ Z0)
    (hJ : ∀ j ∈ J, |j| ≤ J0) (T : ℕ)
    (hT : ∀ n : ℤ, ((Z ×ˢ J).filter (fun p => p.2 * p.1 = n)).card ≤ T) (D t : ZMod q) :
    (reach Z J D t).card ≤ T * ((2 * (J0 * Z0)) / q + 1) := by
  classical
  refine le_trans (Finset.card_le_mul_card_image_of_maps_to (f := fun p : ℤ × ℤ => p.2 * p.1)
    (t := (Finset.Icc (-((J0 * Z0 : ℕ) : ℤ)) (J0 * Z0 : ℕ)).filter
      (fun n : ℤ => (n : ZMod q) = t * D)) ?_ T ?_) ?_
  · intro p hp
    simp only [reach, Finset.mem_filter, Finset.mem_product] at hp
    simp only [Finset.mem_filter, Finset.mem_Icc]
    have h1 := hZ p.1 hp.1.1
    have h2 := hJ p.2 hp.1.2
    have h3 : |p.2 * p.1| ≤ ((J0 * Z0 : ℕ) : ℤ) := by
      rw [abs_mul]; push_cast
      exact mul_le_mul h2 h1 (abs_nonneg _) (by positivity)
    refine ⟨abs_le.mp h3, ?_⟩
    have := hp.2.2; push_cast at this ⊢; exact this
  · intro n _
    refine le_trans (Finset.card_le_card ?_) (hT n)
    intro p hp
    simp only [reach, Finset.mem_filter] at hp ⊢
    exact ⟨hp.1.1, hp.2⟩
  · exact Nat.mul_le_mul_left _ (card_int_class_le _ _)

/-- Divisor multiplicity (`prop:both`, l. 2164; `z, j ≠ 0`): `n` has at most `2 τ(|n|)`
factorizations `n = j z`.

Rigor: proved in Lean (standard axioms). -/
theorem fiber_card_le (Z J : Finset ℤ) (hZ : ∀ z ∈ Z, z ≠ 0) (hJ : ∀ j ∈ J, j ≠ 0) (n : ℤ) :
    ((Z ×ˢ J).filter (fun p => p.2 * p.1 = n)).card ≤ 2 * (n.natAbs.divisors.card) := by
  classical
  by_cases hn : n = 0
  · rw [hn]
    have : (Z ×ˢ J).filter (fun p => p.2 * p.1 = 0) = ∅ := by
      apply Finset.filter_false_of_mem
      intro p hp
      rw [Finset.mem_product] at hp
      exact mul_ne_zero (hJ _ hp.2) (hZ _ hp.1)
    rw [this]; simp
  · refine le_trans (Finset.card_le_card_of_injOn
      (fun p : ℤ × ℤ => (p.1.natAbs, decide (0 < p.1)))
      (t := n.natAbs.divisors ×ˢ (Finset.univ : Finset Bool)) ?_ ?_) ?_
    rotate_left 2
    · rw [Finset.card_product, Finset.card_univ, Fintype.card_bool, mul_comm]
    · intro p hp
      simp only [Finset.coe_filter, Finset.mem_product, Set.mem_ofPred_eq] at hp
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Nat.mem_divisors,
        Finset.mem_univ, and_true]
      refine ⟨?_, Int.natAbs_ne_zero.mpr hn⟩
      rw [← hp.2, Int.natAbs_mul]
      exact Dvd.intro_left _ rfl
    · intro p1 h1 p2 h2 h
      simp only [Finset.coe_filter, Finset.mem_product, Set.mem_ofPred_eq] at h1 h2
      simp only [Prod.mk.injEq] at h
      have hz1 := hZ _ h1.1.1
      have hz2 := hZ _ h2.1.1
      have hz : p1.1 = p2.1 := by
        rcases Int.natAbs_eq p1.1 with e1 | e1 <;> rcases Int.natAbs_eq p2.1 with e2 | e2
        · rw [e1, e2, h.1]
        · exfalso
          have a1 : 0 < p1.1 := by
            rw [e1]; exact_mod_cast Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hz1)
          have a2 : ¬ 0 < p2.1 := by
            rw [e2]; simp
          have := h.2; simp [a1, a2] at this
        · exfalso
          have a1 : ¬ 0 < p1.1 := by rw [e1]; simp
          have a2 : 0 < p2.1 := by
            rw [e2]; exact_mod_cast Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hz2)
          have := h.2; simp [a1, a2] at this
        · rw [e1, e2, h.1]
      have hj : p1.2 = p2.2 := by
        have e : p1.2 * p1.1 = p2.2 * p1.1 := by rw [h1.2, hz, h2.2]
        exact mul_right_cancel₀ hz1 e
      exact Prod.ext hz hj

/-! ### Unit multipliers do not change the gcd with `q` -/

lemma dvd_val_iff_of_unit (u : ZMod q) (hu : IsUnit u) (D : ZMod q) (d : ℕ) (hd : d ∣ q) :
    d ∣ (u * D).val ↔ d ∣ D.val := by
  have key : ∀ y : ZMod q, d ∣ y.val ↔ ZMod.castHom hd (ZMod d) y = 0 := by
    intro y
    rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff]
  rw [key, key, map_mul]
  exact (hu.map (ZMod.castHom hd (ZMod d))).mul_right_eq_zero

/-- `((u D).val, q) = (D.val, q)` for a unit `u`.

Rigor: proved in Lean (standard axioms). -/
theorem gcd_unit_mul (u : ZMod q) (hu : IsUnit u) (D : ZMod q) :
    Nat.gcd (u * D).val q = Nat.gcd D.val q := by
  apply Nat.dvd_antisymm
  · exact Nat.dvd_gcd ((dvd_val_iff_of_unit u hu D _ (Nat.gcd_dvd_right _ _)).mp
      (Nat.gcd_dvd_left _ _)) (Nat.gcd_dvd_right _ _)
  · exact Nat.dvd_gcd ((dvd_val_iff_of_unit u hu D _ (Nat.gcd_dvd_right _ _)).mpr
      (Nat.gcd_dvd_left _ _)) (Nat.gcd_dvd_right _ _)

/-- `(x̄' - x̄, q) = (x - x', q)` for units `x, x'` (`prop:both`, l. 2165: `d ∣ x' - x`).

Rigor: proved in Lean (standard axioms). -/
theorem gcd_inv_sub (x x' : ZMod q) (hx : IsUnit x) (hx' : IsUnit x') :
    Nat.gcd (x'⁻¹ - x⁻¹).val q = Nat.gcd (x - x').val q := by
  have e : x'⁻¹ - x⁻¹ = (x⁻¹ * x'⁻¹) * (x - x') := by
    have h1 := ZMod.mul_inv_of_unit x hx
    have h2 := ZMod.mul_inv_of_unit x' hx'
    linear_combination (x⁻¹) * h2 - (x'⁻¹) * h1
  rw [e]
  apply gcd_unit_mul
  have hi : ∀ y : ZMod q, IsUnit y → IsUnit y⁻¹ := by
    rintro _ ⟨u, rfl⟩
    rw [ZMod.inv_coe_unit]; exact Units.isUnit _
  exact (hi x hx).mul (hi x' hx')

/-! ### The concrete `X`-side mode sum -/

/-- `S_X(b, z, j) = Σ_{x, x' ∈ X, z ≡ b (x̄' - x̄)} c(x, x') e(j b x̄ / q)`. -/
def SX (X : Finset ℤ) (c : ℤ → ℤ → ℂ) (b : (ZMod q)ˣ) (z j : ℤ) : ℂ :=
  ∑ x ∈ X, ∑ x' ∈ X, if (z : ZMod q) = b * (((x' : ZMod q))⁻¹ - ((x : ZMod q))⁻¹) then
    c x x' * psi q ((j : ZMod q) * b * ((x : ZMod q))⁻¹) else 0

/-- Pair weights `C(r, D) = Σ_{x̄ = r, x̄' - x̄ = D} c(x, x')`. -/
def pairC (X : Finset ℤ) (c : ℤ → ℤ → ℂ) (r D : ZMod q) : ℂ :=
  ∑ x ∈ X, ∑ x' ∈ X, if ((x : ZMod q))⁻¹ = r ∧ ((x' : ZMod q))⁻¹ - ((x : ZMod q))⁻¹ = D then
    c x x' else 0

/-- Number of pairs in the cell `(r, D)`. -/
def cellN (X : Finset ℤ) (r D : ZMod q) : ℝ :=
  ∑ x ∈ X, ∑ x' ∈ X, if ((x : ZMod q))⁻¹ = r ∧ ((x' : ZMod q))⁻¹ - ((x : ZMod q))⁻¹ = D then
    (1 : ℝ) else 0

lemma unit_eq_iff (b : (ZMod q)ˣ) (z D : ZMod q) :
    D = z * ((b⁻¹ : (ZMod q)ˣ) : ZMod q) ↔ z = b * D := by
  constructor
  · intro h; rw [h, mul_comm z, ← mul_assoc, Units.mul_inv, one_mul]
  · intro h; rw [h, mul_comm, ← mul_assoc, Units.inv_mul, one_mul]

lemma SX_eq (X : Finset ℤ) (c : ℤ → ℤ → ℂ) (b : (ZMod q)ˣ) (z j : ℤ) :
    SX X c b z j = modeSum (pairC X c) b z j := by
  classical
  unfold modeSum pairC SX
  symm
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun x' _ => ?_)
  simp_rw [ite_mul, zero_mul, ite_and]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_univ, if_true]
  by_cases h : (z : ZMod q) = b * (((x' : ZMod q))⁻¹ - ((x : ZMod q))⁻¹)
  · rw [if_pos h, if_pos ((unit_eq_iff b _ _).mpr h)]
  · rw [if_neg h, if_neg (fun h' => h ((unit_eq_iff b _ _).mp h'))]

lemma norm_pairC_le (X : Finset ℤ) (c : ℤ → ℤ → ℂ) (hc : ∀ x x', ‖c x x'‖ ≤ 1)
    (r D : ZMod q) : ‖pairC X c r D‖ ≤ cellN X r D := by
  unfold pairC cellN
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x' _ => ?_)
  split_ifs
  · exact hc x x'
  · simp

lemma cellN_nonneg (X : Finset ℤ) (r D : ZMod q) : 0 ≤ cellN X r D := by
  unfold cellN
  refine Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun x' _ => ?_
  split_ifs <;> norm_num

lemma cellN_le (X : Finset ℤ) (μ : ℕ)
    (hμ : ∀ r : ZMod q, (X.filter (fun x : ℤ => ((x : ZMod q))⁻¹ = r)).card ≤ μ) (r D : ZMod q) :
    cellN X r D ≤ (μ : ℝ) ^ 2 := by
  classical
  calc cellN X r D ≤ ∑ x ∈ X, ∑ x' ∈ X, (if ((x : ZMod q))⁻¹ = r then (1 : ℝ) else 0) *
        (if ((x' : ZMod q))⁻¹ = D + r then (1 : ℝ) else 0) := by
        unfold cellN
        refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun x' _ => ?_
        by_cases h : ((x : ZMod q))⁻¹ = r ∧ ((x' : ZMod q))⁻¹ - ((x : ZMod q))⁻¹ = D
        · rw [if_pos h, if_pos h.1, if_pos (by linear_combination h.2 + h.1)]; norm_num
        · rw [if_neg h]; split_ifs <;> norm_num
    _ = (∑ x ∈ X, if ((x : ZMod q))⁻¹ = r then (1 : ℝ) else 0) *
        (∑ x' ∈ X, if ((x' : ZMod q))⁻¹ = D + r then (1 : ℝ) else 0) := by
        rw [Finset.sum_mul_sum]
    _ ≤ (μ : ℝ) * μ := by
        rw [Finset.sum_boole, Finset.sum_boole]
        exact mul_le_mul (by exact_mod_cast hμ r) (by exact_mod_cast hμ (D + r))
          (by positivity) (by positivity)
    _ = (μ : ℝ) ^ 2 := by ring

lemma sum_r_cellN (X : Finset ℤ) (D : ZMod q) :
    ∑ r, cellN X r D = ∑ x ∈ X, ∑ x' ∈ X,
      if ((x' : ZMod q))⁻¹ - ((x : ZMod q))⁻¹ = D then (1 : ℝ) else 0 := by
  classical
  unfold cellN
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun x' _ => ?_)
  simp_rw [ite_and]
  rw [Finset.sum_ite_eq]
  simp

lemma sum_cellN (X : Finset ℤ) (g : ZMod q → ℝ) :
    ∑ D, g D * ∑ r, cellN X r D = ∑ x ∈ X, ∑ x' ∈ X,
      g (((x' : ZMod q))⁻¹ - ((x : ZMod q))⁻¹) := by
  classical
  simp_rw [sum_r_cellN, Finset.mul_sum, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun x' _ => ?_)
  rw [Finset.sum_ite_eq]
  simp

/-- **(B4) for the `X` side, units and `z ≢ 0`** (`prop:both`, ll. 2156–2166).
For `X` a finite set of integers that are units mod `q`, coefficients `|c| ≤ 1`, at most `μ`
elements of `X` per inverse class, `Z` free of multiples of `q`, and at most `M` pairs `(z, j)`
reaching any frequency at a nonzero difference:
`Σ_{b unit} Σ_{z∈Z} Σ_{j∈J} |S_X(b,z,j)|² ≤ q M μ² Σ_{x, x' ∈ X, x ≢ x'} (x - x', q)`.

Rigor: proved in Lean (standard axioms). -/
theorem b4_nonzero (X : Finset ℤ) (hX : ∀ x ∈ X, IsUnit (x : ZMod q)) (c : ℤ → ℤ → ℂ)
    (hc : ∀ x x', ‖c x x'‖ ≤ 1) (μ : ℕ)
    (hμ : ∀ r : ZMod q, (X.filter (fun x : ℤ => ((x : ZMod q))⁻¹ = r)).card ≤ μ)
    (Z J : Finset ℤ) (hZ0 : ∀ z ∈ Z, (z : ZMod q) ≠ 0) (M : ℝ) (hM0 : 0 ≤ M)
    (hM : ∀ D t : ZMod q, D ≠ 0 → ((reach Z J D t).card : ℝ) ≤ M) :
    ∑ b : (ZMod q)ˣ, ∑ z ∈ Z, ∑ j ∈ J, ‖SX X c b z j‖ ^ 2
      ≤ (q : ℝ) * M * (μ : ℝ) ^ 2 * ∑ x ∈ X, ∑ x' ∈ X,
          (if (x : ZMod q) = x' then (0 : ℝ) else
            (Nat.gcd ((x : ZMod q) - x').val q : ℝ)) := by
  classical
  set M' : ZMod q → ℝ := fun D => if D = 0 then 0 else M with hM'def
  have hM' : ∀ D t : ZMod q, ((reach Z J D t).card : ℝ) ≤ M' D := by
    intro D t
    by_cases hD : D = 0
    · have : reach Z J D t = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro p hp
        simp only [reach, Finset.mem_filter, Finset.mem_product] at hp
        obtain ⟨b, hb⟩ := hp.2.1
        rw [hD, mul_zero] at hb
        exact hZ0 _ hp.1.1 hb
      rw [this]; simp [hM'def, hD]
    · simp only [hM'def, if_neg hD]; exact hM D t hD
  set g : ZMod q → ℝ := fun D => if D = 0 then 0 else (Nat.gcd D.val q : ℝ) with hgdef
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  calc ∑ b : (ZMod q)ˣ, ∑ z ∈ Z, ∑ j ∈ J, ‖SX X c b z j‖ ^ 2
      = ∑ b : (ZMod q)ˣ, ∑ z ∈ Z, ∑ j ∈ J, ‖modeSum (pairC X c) b z j‖ ^ 2 := by
        simp_rw [SX_eq]
    _ ≤ (q : ℝ) * ∑ D, (Nat.gcd D.val q : ℝ) * M' D * ∑ r, ‖pairC X c r D‖ ^ 2 :=
        modeSum_mean_square _ _ _ M' hM'
    _ ≤ (q : ℝ) * ∑ D, ((Nat.gcd D.val q : ℝ) * M' D) * ((μ : ℝ) ^ 2 * ∑ r, cellN X r D) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun D _ => ?_) hq0
        have hM'0 : 0 ≤ M' D := by simp only [hM'def]; split_ifs <;> linarith
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (Nat.cast_nonneg _) hM'0)
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun r _ => ?_
        have h1 := norm_pairC_le X c hc r D
        have h2 := cellN_le X μ hμ r D
        have h3 := cellN_nonneg X r D
        calc ‖pairC X c r D‖ ^ 2 ≤ cellN X r D * cellN X r D := by
              rw [sq]; exact mul_le_mul h1 h1 (norm_nonneg _) h3
          _ ≤ (μ : ℝ) ^ 2 * cellN X r D := mul_le_mul_of_nonneg_right h2 h3
    _ = (q : ℝ) * M * (μ : ℝ) ^ 2 * ∑ D, g D * ∑ r, cellN X r D := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun D _ => ?_
        simp only [hM'def, hgdef]
        split_ifs <;> ring
    _ = (q : ℝ) * M * (μ : ℝ) ^ 2 * ∑ x ∈ X, ∑ x' ∈ X,
          g (((x' : ZMod q))⁻¹ - ((x : ZMod q))⁻¹) := by rw [sum_cellN]
    _ = _ := by
        refine congrArg _ (Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun x' hx' => ?_)
        have ux := hX x hx
        have ux' := hX x' hx'
        simp only [hgdef]
        by_cases h : (x : ZMod q) = x'
        · rw [if_pos h, h, sub_self, if_pos rfl]
        · rw [if_neg h]
          have hne : ((x' : ZMod q))⁻¹ - ((x : ZMod q))⁻¹ ≠ 0 := by
            intro he
            apply h
            have h1 := ZMod.mul_inv_of_unit _ ux
            have h2 := ZMod.mul_inv_of_unit _ ux'
            linear_combination (-(x : ZMod q)) * h2 + (x' : ZMod q) * h1
              + (x : ZMod q) * x' * he
          rw [if_neg hne, gcd_inv_sub _ _ ux ux']

end DigitSums.H1.RedM
