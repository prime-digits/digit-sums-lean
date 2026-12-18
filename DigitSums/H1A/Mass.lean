import Mathlib
import DigitSums.H1A.Spec
import DigitSums.H1A.InternalSpecs
/-!
# Unconditional Proof of `DigitSums.H1A.InternalSpecs.lem_mass` (`D40cMass`)

Proves `DigitSums.H1A.InternalSpecs.lem_mass` (both `lem_mass_part_min_l1` and `lem_mass_part_props`)
unconditionally with zero `sorry`, zero `admit`, and zero `axiom`.

## Proof architecture
1. **Basic `phaseVal` and `degreeLE` algebra**:
   Multiplicativity, conjugation/negation, unit modulus, closure of `degreeLE m` under
   addition, negation, affine pullbacks, and Walsh characters `walshPhase S` (`degreeLE 1`).
2. **Torsion finiteness and attainment of `sSup` in `Lcost`**:
   Any `A : Phase n` with `degreeLE m A` satisfies `(2 ^ m : ℕ) • (A x - A 0) = 0` for all `x`.
   Since every `k`-torsion element of `AddCircle (1 : ℝ)` lies in the range of `Fin k`,
   every normalized `degreeLE (j - 1)` phase lies in the finite range of
   `(Word n → Fin (2 ^ (j - 1)))`, so `corrSet j P` is finite and nonempty, hence attains `sSup`.
3. **Parseval positivity**:
   For `j ≥ 2`, every Walsh character has `degreeLE (j - 1)`, and Walsh Parseval gives
   `∑ S, ‖walshHat (phaseVal P) S‖^2 = 1`, so `sSup > 0` and `Lcost j P ≥ 0`.
4. **Min-`ℓ¹` characterization (`lem_mass_part_min_l1`)**:
   - Lower bound: pair any expansion `e(P) = ∑ c_α e(A_α)` with `conj (e(P))` and average.
   - Exact attainment: if `A₀` attains `sSup` with `c₀ = phaseAvg (P - A₀)`, then
     `e(P)(x) = ∑_{h : Word n} ((2^n * conj c₀)⁻¹) * e(P(·) - P(· + h) + A₀(· + h))(x)`,
     whose terms have `degreeLE (j - 1)` and `ℓ¹` sum `‖c₀‖⁻¹ = exp(Lcost j P)`.
5. **Five structural properties (`lem_mass_part_props`)**:
   Subadditivity (product expansion indexed via `Nat.pair`), negation and lower-degree
   invariance (bijection on `sSup` sets), affine pullback (pulling back an attaining expansion),
   and `S`-bit zeroing (induction on `S` via the 4-term fibre-selector expansion with factor `2`).
-/

namespace D40cMass

open Finset DigitSums.H1A.Spec DigitSums.H1A.InternalSpecs
open scoped BigOperators Classical

noncomputable section

/-! ## Section 1: Basic `phaseVal`, `phaseAvg`, and `degreeLE` helpers -/

lemma phaseVal_norm {n : ℕ} (P : Phase n) (x : Word n) :
    ‖phaseVal P x‖ = 1 := by
  have hmem : (AddCircle.toCircle (P x) : ℂ) ∈ Metric.sphere (0 : ℂ) 1 :=
    (AddCircle.toCircle (P x)).2
  simpa [phaseVal, mem_sphere_zero_iff_norm] using hmem

lemma phaseVal_zero {n : ℕ} (x : Word n) :
    phaseVal (fun _ : Word n => (0 : AddCircle (1 : ℝ))) x = 1 := by
  simp [phaseVal]

lemma phaseVal_add {n : ℕ} (P Q : Phase n) (x : Word n) :
    phaseVal (fun y => P y + Q y) x = phaseVal P x * phaseVal Q x := by
  simp only [phaseVal, AddCircle.toCircle_add, Circle.coe_mul]

lemma toCircle_neg_eq_conj (a : AddCircle (1 : ℝ)) :
    (AddCircle.toCircle (-a) : ℂ) = starRingEnd ℂ (AddCircle.toCircle a : ℂ) := by
  rw [AddCircle.toCircle_neg, Circle.coe_inv_eq_conj]

lemma phaseVal_neg {n : ℕ} (P : Phase n) (x : Word n) :
    phaseVal (fun y => -P y) x = starRingEnd ℂ (phaseVal P x) :=
  toCircle_neg_eq_conj (P x)

lemma phaseVal_sub {n : ℕ} (P Q : Phase n) (x : Word n) :
    phaseVal (fun y => P y - Q y) x = phaseVal P x * starRingEnd ℂ (phaseVal Q x) := by
  have h : (fun y => P y - Q y) = (fun y => P y + (-Q y)) := by
    funext y; exact sub_eq_add_neg (P y) (Q y)
  rw [h, phaseVal_add, phaseVal_neg]

lemma phaseVal_mul_conj {n : ℕ} (P : Phase n) (x : Word n) :
    phaseVal P x * starRingEnd ℂ (phaseVal P x) = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, phaseVal_norm]
  norm_num

lemma phaseAvg_neg {n : ℕ} (P : Phase n) :
    phaseAvg (fun x => -P x) = starRingEnd ℂ (phaseAvg P) := by
  unfold phaseAvg
  rw [map_div₀, map_sum, map_pow]
  have h2 : starRingEnd ℂ (2 : ℂ) = (2 : ℂ) := map_ofNat (starRingEnd ℂ) 2
  rw [h2]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  exact phaseVal_neg P x

lemma phaseAvg_sub_swap_norm {n : ℕ} (P Q : Phase n) :
    ‖phaseAvg (fun x => Q x - P x)‖ = ‖phaseAvg (fun x => P x - Q x)‖ := by
  have h : (fun x => Q x - P x) = (fun x => -(P x - Q x)) := by
    funext x; abel
  rw [h, phaseAvg_neg, Complex.norm_conj]

lemma phaseAvg_add_const_norm {n : ℕ} (P : Phase n) (c : AddCircle (1 : ℝ)) :
    ‖phaseAvg (fun x => P x + c)‖ = ‖phaseAvg P‖ := by
  unfold phaseAvg
  have hsum : (∑ x : Word n, phaseVal (fun y => P y + c) x) =
      (∑ x : Word n, phaseVal P x) * (AddCircle.toCircle c : ℂ) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _
    exact phaseVal_add P (fun _ => c) x
  rw [hsum, mul_div_right_comm, norm_mul]
  have hc : ‖(AddCircle.toCircle c : ℂ)‖ = 1 := by
    have hmem : (AddCircle.toCircle c : ℂ) ∈ Metric.sphere (0 : ℂ) 1 :=
      (AddCircle.toCircle c).2
    simpa [mem_sphere_zero_iff_norm] using hmem
  rw [hc, mul_one]

lemma card_word (n : ℕ) : Fintype.card (Word n) = 2 ^ n := by
  simp [Word, Fintype.card_pi, ZMod.card]

lemma phaseAvg_norm_le_one {n : ℕ} (P : Phase n) :
    ‖phaseAvg P‖ ≤ 1 := by
  unfold phaseAvg
  rw [norm_div, norm_pow, Complex.norm_ofNat]
  have hsum : ‖∑ x : Word n, phaseVal P x‖ ≤ (2 : ℝ) ^ n := by
    calc ‖∑ x : Word n, phaseVal P x‖
        ≤ ∑ x : Word n, ‖phaseVal P x‖ := norm_sum_le _ _
      _ = ∑ _x : Word n, (1 : ℝ) := Finset.sum_congr rfl (fun x _ => phaseVal_norm P x)
      _ = (Fintype.card (Word n) : ℝ) := by simp
      _ = (2 : ℝ) ^ n := by rw [card_word]; push_cast; rfl
  exact (div_le_one (by positivity)).mpr hsum

lemma degreeLE_const {n : ℕ} (m : ℕ) (c : AddCircle (1 : ℝ)) :
    degreeLE m (fun _ : Word n => c) := by
  induction m generalizing c with
  | zero => intro x y; rfl
  | succ m ih =>
    intro h
    have hzero : (fun _ : Word n => c - c) = (fun _ : Word n => (0 : AddCircle (1 : ℝ))) := by
      funext _; exact sub_self c
    simpa using ih 0

lemma degreeLE_zero_phase {n : ℕ} (m : ℕ) :
    degreeLE m (fun _ : Word n => (0 : AddCircle (1 : ℝ))) :=
  degreeLE_const m 0

lemma degreeLE_succ_of_degreeLE {n : ℕ} {m : ℕ} {P : Phase n} (hP : degreeLE m P) :
    degreeLE (m + 1) P := by
  induction m generalizing P with
  | zero =>
    intro h x y
    show P (x + h) - P x = P (y + h) - P y
    simp only [hP (x + h) x, hP (y + h) y, sub_self]
  | succ m ih =>
    intro h
    exact ih (hP h)

lemma degreeLE_mono {n : ℕ} {m k : ℕ} (hmk : m ≤ k) {P : Phase n} (hP : degreeLE m P) :
    degreeLE k P := by
  induction hmk with
  | refl => exact hP
  | step _ ih => exact degreeLE_succ_of_degreeLE ih

lemma degreeLE_add {n : ℕ} {m : ℕ} {P Q : Phase n}
    (hP : degreeLE m P) (hQ : degreeLE m Q) :
    degreeLE m (fun x => P x + Q x) := by
  induction m generalizing P Q with
  | zero =>
    intro x y
    show P x + Q x = P y + Q y
    rw [hP x y, hQ x y]
  | succ m ih =>
    intro h
    have heq : (fun x => (P (x + h) + Q (x + h)) - (P x + Q x)) =
        (fun x => (P (x + h) - P x) + (Q (x + h) - Q x)) := by
      funext x; abel
    rw [heq]
    exact ih (hP h) (hQ h)

lemma degreeLE_neg {n : ℕ} {m : ℕ} {P : Phase n} (hP : degreeLE m P) :
    degreeLE m (fun x => -P x) := by
  induction m generalizing P with
  | zero =>
    intro x y
    show -P x = -P y
    rw [hP x y]
  | succ m ih =>
    intro h
    have heq : (fun x => -P (x + h) - -P x) = (fun x => -(P (x + h) - P x)) := by
      funext x; abel
    rw [heq]
    exact ih (hP h)

lemma degreeLE_sub {n : ℕ} {m : ℕ} {P Q : Phase n}
    (hP : degreeLE m P) (hQ : degreeLE m Q) :
    degreeLE m (fun x => P x - Q x) := by
  have heq : (fun x => P x - Q x) = (fun x => P x + (-Q x)) := by
    funext x; exact sub_eq_add_neg _ _
  rw [heq]
  exact degreeLE_add hP (degreeLE_neg hQ)

lemma degreeLE_affine_pullback {n k m : ℕ} {P : Phase n} (hP : degreeLE m P)
    (T : Word k →ₗ[ZMod 2] Word n) (v : Word n) :
    degreeLE m (fun y => P (T y + v)) := by
  induction m generalizing P with
  | zero =>
    intro x y
    exact hP (T x + v) (T y + v)
  | succ m ih =>
    intro h
    have heq : (fun y => P (T (y + h) + v) - P (T y + v)) =
        (fun y => (fun z => P (z + T h) - P z) (T y + v)) := by
      funext y
      rw [map_add]
      have hassoc : T y + T h + v = (T y + v) + T h := by abel
      rw [hassoc]
    rw [heq]
    exact ih (hP (T h))

lemma degreeLE_shift {n m : ℕ} {P : Phase n} (hP : degreeLE m P) (h : Word n) :
    degreeLE m (fun x => P (x + h)) := by
  simpa using degreeLE_affine_pullback hP LinearMap.id h

lemma degreeLE_diff_pred {n j : ℕ} (hj : 1 ≤ j) {P : Phase n} (hP : degreeLE j P) (h : Word n) :
    degreeLE (j - 1) (fun x => P (x + h) - P x) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  simpa using hP h

/-! ## Section 2: Walsh characters as degree-1 phases and Walsh Parseval -/

def halfCircle : AddCircle (1 : ℝ) := ((1 / 2 : ℝ) : AddCircle (1 : ℝ))

lemma halfCircle_add_self : halfCircle + halfCircle = 0 := by
  unfold halfCircle
  rw [← QuotientAddGroup.mk_add]
  have h1 : (1 / 2 : ℝ) + (1 / 2 : ℝ) = (1 : ℝ) := by norm_num
  rw [h1, AddCircle.coe_eq_zero_iff]
  exact ⟨1, by simp⟩

lemma halfCircle_neg : -halfCircle = halfCircle :=
  neg_eq_of_add_eq_zero_right halfCircle_add_self

lemma halfCircle_ne_zero : halfCircle ≠ 0 := by
  unfold halfCircle
  rw [ne_eq, AddCircle.coe_eq_zero_iff]
  rintro ⟨k, hk⟩
  simp only [zsmul_eq_mul, mul_one] at hk
  have h2k : ((2 * k : ℤ) : ℝ) = (1 : ℝ) := by
    push_cast; linarith
  have h2k_int : (2 * k : ℤ) = 1 := by exact_mod_cast h2k
  omega

lemma toCircle_halfCircle : (AddCircle.toCircle halfCircle : ℂ) = -1 := by
  set z : ℂ := (AddCircle.toCircle halfCircle : ℂ)
  have hsq : z * z = 1 := by
    have h0 : AddCircle.toCircle (halfCircle + halfCircle) = 1 := by
      rw [halfCircle_add_self]; exact AddCircle.toCircle_zero
    have h1 : (AddCircle.toCircle halfCircle : ℂ) * (AddCircle.toCircle halfCircle : ℂ) = 1 := by
      rw [← Circle.coe_mul, ← AddCircle.toCircle_add, h0]; rfl
    exact h1
  have hne1 : z ≠ 1 := by
    intro h1
    have h1' : AddCircle.toCircle halfCircle = 1 := Subtype.ext h1
    have h0 : halfCircle = 0 :=
      AddCircle.injective_toCircle (by norm_num : (1 : ℝ) ≠ 0)
        (by rw [AddCircle.toCircle_zero]; exact h1')
    exact halfCircle_ne_zero h0
  have hfac : (z - 1) * (z + 1) = 0 := by linear_combination hsq
  rcases mul_eq_zero.mp hfac with h | h
  · exact absurd (sub_eq_zero.mp h) hne1
  · linear_combination h

def walshPhase {n : ℕ} (S : Word n) : Phase n :=
  fun x => if dotF2 S x = 0 then 0 else halfCircle

lemma phaseVal_walshPhase {n : ℕ} (S x : Word n) :
    phaseVal (walshPhase S) x = walshChar S x := by
  unfold phaseVal walshPhase walshChar
  by_cases h : dotF2 S x = 0
  · simp [h]
  · simp [h, toCircle_halfCircle]

lemma dotF2_add_right {n : ℕ} (S x y : Word n) :
    dotF2 S (x + y) = dotF2 S x + dotF2 S y := by
  unfold dotF2
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp [mul_add]

lemma zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a; decide

lemma degreeLE_one_walshPhase {n : ℕ} (S : Word n) :
    degreeLE 1 (walshPhase S) := by
  intro h x y
  have hstep : ∀ u : Word n, walshPhase S (u + h) - walshPhase S u = walshPhase S h := by
    intro u
    unfold walshPhase
    rw [dotF2_add_right]
    rcases zmod2_eq_zero_or_one (dotF2 S u) with hu | hu <;>
    rcases zmod2_eq_zero_or_one (dotF2 S h) with hh | hh
    · simp [hu, hh]
    · simp [hu, hh]
    · simp [hu, hh]
    · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      simp [hu, hh, h11, halfCircle_neg]
  show walshPhase S (x + h) - walshPhase S x = walshPhase S (y + h) - walshPhase S y
  rw [hstep x, hstep y]

lemma walshChar_mul_eq_add {n : ℕ} (S x y : Word n) :
    walshChar S x * walshChar S y = walshChar S (x + y) := by
  unfold walshChar
  rw [dotF2_add_right]
  rcases zmod2_eq_zero_or_one (dotF2 S x) with hx | hx <;>
  rcases zmod2_eq_zero_or_one (dotF2 S y) with hy | hy
  · simp [hx, hy]
  · simp [hx, hy]
  · simp [hx, hy]
  · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    simp [hx, hy, h11]

lemma walshChar_conj {n : ℕ} (S x : Word n) :
    starRingEnd ℂ (walshChar S x) = walshChar S x := by
  unfold walshChar
  split_ifs <;> simp

lemma dotF2_comm {n : ℕ} (a b : Word n) : dotF2 a b = dotF2 b a := by
  unfold dotF2
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma sum_walshChar_eq_ite {n : ℕ} (v : Word n) :
    (∑ S : Word n, walshChar S v) = if v = 0 then (2 : ℂ) ^ n else 0 := by
  by_cases hv : v = 0
  · subst hv
    have hdot : ∀ S : Word n, dotF2 S (0 : Word n) = 0 := by
      intro S; unfold dotF2; simp
    simp [walshChar, hdot, card_word]
  · rw [if_neg hv]
    have hex : ∃ i : Fin n, v i ≠ 0 := by
      by_contra hall
      push_neg at hall
      apply hv; funext i; exact hall i
    obtain ⟨i, hi⟩ := hex
    have hi1 : v i = 1 := by
      rcases zmod2_eq_zero_or_one (v i) with h0 | h1
      · exact absurd h0 hi
      · exact h1
    let e : Word n := Pi.single i (1 : ZMod 2)
    have hdot_e : dotF2 e v = 1 := by
      unfold dotF2
      rw [Finset.sum_eq_single i]
      · simp [e, hi1]
      · intro j _ hji
        simp [e, Pi.single_eq_of_ne hji]
      · intro hi'; exact absurd (Finset.mem_univ i) hi'
    have hneg : ∀ S : Word n, walshChar (S + e) v = -walshChar S v := by
      intro S
      have hadd : dotF2 (S + e) v = dotF2 S v + 1 := by
        rw [dotF2_comm, dotF2_add_right, dotF2_comm v S, dotF2_comm v e, hdot_e]
      unfold walshChar
      rw [hadd]
      rcases zmod2_eq_zero_or_one (dotF2 S v) with h0 | h1
      · simp [h0]
      · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
        simp [h1, h11]
    have hbij : (∑ S : Word n, walshChar (S + e) v) = ∑ S : Word n, walshChar S v :=
      Fintype.sum_equiv (Equiv.addRight e) _ _ (fun _ => rfl)
    have hsum_neg : (∑ S : Word n, walshChar S v) = -(∑ S : Word n, walshChar S v) := by
      calc (∑ S : Word n, walshChar S v)
          = ∑ S : Word n, walshChar (S + e) v := hbij.symm
        _ = ∑ S : Word n, (-walshChar S v) := Finset.sum_congr rfl (fun S _ => hneg S)
        _ = -(∑ S : Word n, walshChar S v) := Finset.sum_neg_distrib _
    have h2 : (2 : ℂ) * (∑ S : Word n, walshChar S v) = 0 := by
      linear_combination hsum_neg
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

lemma word_add_eq_zero_iff {n : ℕ} (x y : Word n) : x + y = 0 ↔ x = y := by
  constructor
  · intro h
    funext i
    have hi : x i + y i = 0 := congrFun h i
    rcases zmod2_eq_zero_or_one (x i) with hx | hx <;>
    rcases zmod2_eq_zero_or_one (y i) with hy | hy <;>
    simp [hx, hy] at hi ⊢
  · rintro rfl
    funext i
    rcases zmod2_eq_zero_or_one (x i) with hx | hx
    · simp [hx]
    · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      simp [hx, h11]

lemma walsh_parseval_phase {n : ℕ} (P : Phase n) :
    ∑ S : Word n, ‖walshHat (phaseVal P) S‖ ^ 2 = 1 := by
  have hC : (∑ S : Word n, ((‖walshHat (phaseVal P) S‖ ^ 2 : ℝ) : ℂ)) = 1 := by
    have hterm : ∀ S : Word n, ((‖walshHat (phaseVal P) S‖ ^ 2 : ℝ) : ℂ) =
        walshHat (phaseVal P) S * starRingEnd ℂ (walshHat (phaseVal P) S) := by
      intro S
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp_rw [hterm]
    unfold walshHat
    have h2n : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
    have hconj2 : starRingEnd ℂ ((2 : ℂ) ^ n) = (2 : ℂ) ^ n := by
      rw [map_pow, map_ofNat]
    calc ∑ S : Word n,
          ((∑ x : Word n, phaseVal P x * walshChar S x) / (2 : ℂ) ^ n) *
          starRingEnd ℂ ((∑ y : Word n, phaseVal P y * walshChar S y) / (2 : ℂ) ^ n)
        = (∑ S : Word n,
            (∑ x : Word n, phaseVal P x * walshChar S x) *
            (∑ y : Word n, starRingEnd ℂ (phaseVal P y) * walshChar S y)) /
          ((2 : ℂ) ^ n * (2 : ℂ) ^ n) := by
          rw [Finset.sum_div]
          apply Finset.sum_congr rfl
          intro S _
          rw [map_div₀, hconj2, map_sum, div_mul_div_comm]
          congr 2
          apply Finset.sum_congr rfl
          intro y _
          rw [map_mul, walshChar_conj]
      _ = (∑ x : Word n, ∑ y : Word n,
            phaseVal P x * starRingEnd ℂ (phaseVal P y) *
            (∑ S : Word n, walshChar S (x + y))) /
          ((2 : ℂ) ^ n * (2 : ℂ) ^ n) := by
          congr 1
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro x _
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro y _
          apply Finset.sum_congr rfl
          intro S _
          rw [← walshChar_mul_eq_add]
          ring
      _ = (∑ x : Word n, (2 : ℂ) ^ n) / ((2 : ℂ) ^ n * (2 : ℂ) ^ n) := by
          congr 1
          apply Finset.sum_congr rfl
          intro x _
          simp_rw [sum_walshChar_eq_ite, word_add_eq_zero_iff]
          rw [Finset.sum_eq_single x]
          · simp [phaseVal_mul_conj]
          · intro y _ hyx
            have hne : x ≠ y := fun h => hyx h.symm
            simp [hne]
          · intro hx; exact absurd (Finset.mem_univ x) hx
      _ = 1 := by
          have hcard : (∑ _x : Word n, (2 : ℂ) ^ n) = (2 : ℂ) ^ n * (2 : ℂ) ^ n := by
            simp [card_word]
          rw [hcard, div_self (mul_ne_zero h2n h2n)]
  have hR : ((∑ S : Word n, ‖walshHat (phaseVal P) S‖ ^ 2 : ℝ) : ℂ) = (1 : ℂ) := by
    simpa [Complex.ofReal_sum] using hC
  exact_mod_cast hR

lemma walshHat_eq_phaseAvg_sub {n : ℕ} (P : Phase n) (S : Word n) :
    walshHat (phaseVal P) S = phaseAvg (fun x => P x - walshPhase S x) := by
  unfold walshHat phaseAvg
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  rw [phaseVal_sub, phaseVal_walshPhase, walshChar_conj]

/-! ## Section 3: Torsion finiteness and attainment of `sSup` in `Lcost` -/

lemma word_add_self {n : ℕ} (x : Word n) : x + x = 0 :=
  (word_add_eq_zero_iff x x).mpr rfl

lemma degreeLE_two_pow_torsion {n m : ℕ} {A : Phase n} (hA : degreeLE m A) (x : Word n) :
    (2 ^ m : ℕ) • (A x - A 0) = 0 := by
  induction m generalizing A with
  | zero =>
    simp [hA x 0]
  | succ m ih =>
    have hD : degreeLE m (fun y => A (y + x) - A y) := hA x
    have hstep := ih hD
    have hxx : x + x = 0 := word_add_self x
    have h0x : (0 : Word n) + x = x := zero_add x
    rw [hxx, h0x] at hstep
    have hdiff : (A 0 - A x) - (A x - A 0) = -(2 • (A x - A 0)) := by
      rw [two_nsmul]; abel
    rw [hdiff, smul_neg, neg_eq_zero] at hstep
    have hmul : (2 ^ (m + 1) : ℕ) • (A x - A 0) = (2 ^ m : ℕ) • (2 • (A x - A 0)) := by
      rw [pow_succ, mul_nsmul]
      exact smul_comm _ _ _
    rw [hmul]
    exact hstep

lemma torsion_addCircle_mem_range (k : ℕ) (hk : 0 < k) (z : AddCircle (1 : ℝ)) (hz : k • z = 0) :
    ∃ q : Fin k, (((q.val : ℝ) / (k : ℝ)) : AddCircle (1 : ℝ)) = z := by
  refine Quotient.inductionOn z (fun r hr => ?_) hz
  have hr' : (((k : ℝ) * r : ℝ) : AddCircle (1 : ℝ)) = 0 := by
    have h1 : k • (r : AddCircle (1 : ℝ)) = ((k • r : ℝ) : AddCircle (1 : ℝ)) := by
      rw [← QuotientAddGroup.mk_nsmul]
    rw [nsmul_eq_mul] at h1
    exact h1.symm.trans hr
  rw [AddCircle.coe_eq_zero_iff] at hr'
  obtain ⟨m, hm⟩ := hr'
  simp only [zsmul_eq_mul, mul_one] at hm
  have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hk)
  have hkZ : (k : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hk)
  have hmod_nonneg : 0 ≤ m % (k : ℤ) := Int.emod_nonneg m hkZ
  have hmod_lt : m % (k : ℤ) < (k : ℤ) := Int.emod_lt_of_pos m (by exact_mod_cast hk)
  let q : Fin k := ⟨(m % (k : ℤ)).toNat, by omega⟩
  refine ⟨q, ?_⟩
  rw [← sub_eq_zero, ← QuotientAddGroup.mk_sub, AddCircle.coe_eq_zero_iff]
  refine ⟨-(m / (k : ℤ)), ?_⟩
  simp only [zsmul_eq_mul, mul_one]
  have hdiv : (k : ℤ) * (m / (k : ℤ)) + m % (k : ℤ) = m := Int.mul_ediv_add_emod m (k : ℤ)
  have hq_cast : (q.val : ℝ) = ((m % (k : ℤ) : ℤ) : ℝ) := by
    have hq_int : ((q.val : ℕ) : ℤ) = m % (k : ℤ) := Int.toNat_of_nonneg hmod_nonneg
    exact_mod_cast hq_int
  have hdivR : (k : ℝ) * ((m / (k : ℤ) : ℤ) : ℝ) + (q.val : ℝ) = (m : ℝ) := by
    rw [hq_cast]
    exact_mod_cast hdiv
  have hr_eq : r = (m : ℝ) / (k : ℝ) := by
    field_simp [hkR]
    linarith
  rw [hr_eq]
  field_simp [hkR]
  push_cast
  linarith

def corrSet {n : ℕ} (j : ℕ) (P : Phase n) : Set ℝ :=
  {r : ℝ | ∃ A : Phase n, degreeLE (j - 1) A ∧ r = ‖phaseAvg (fun x => P x - A x)‖}

lemma corrSet_eq_zero_at_origin {n : ℕ} (j : ℕ) (P : Phase n) :
    corrSet j P =
      {r : ℝ | ∃ A : Phase n, degreeLE (j - 1) A ∧ A 0 = 0 ∧
        r = ‖phaseAvg (fun x => P x - A x)‖} := by
  ext r
  constructor
  · rintro ⟨A, hA, rfl⟩
    let A' : Phase n := fun x => A x - A 0
    refine ⟨A', degreeLE_sub hA (degreeLE_const (j - 1) (A 0)), sub_self (A 0), ?_⟩
    have hsub : (fun x => P x - A' x) = (fun x => (P x - A x) + A 0) := by
      funext x; simp [A']; abel
    rw [hsub, phaseAvg_add_const_norm]
  · rintro ⟨A, hA, _, rfl⟩
    exact ⟨A, hA, rfl⟩

lemma corrSet_finite {n : ℕ} (j : ℕ) (P : Phase n) :
    (corrSet j P).Finite := by
  rw [corrSet_eq_zero_at_origin]
  let k : ℕ := 2 ^ (j - 1)
  let eval : (Word n → Fin k) → ℝ := fun g =>
    ‖phaseAvg (fun x => P x - (((g x).val : ℝ) / (k : ℝ) : AddCircle (1 : ℝ)))‖
  refine (Set.finite_range eval).subset ?_
  rintro r ⟨A, hA, hA0, rfl⟩
  have htor : ∀ x : Word n, ∃ q : Fin k,
      (((q.val : ℝ) / (k : ℝ)) : AddCircle (1 : ℝ)) = A x := by
    intro x
    have hx := degreeLE_two_pow_torsion hA x
    rw [hA0, sub_zero] at hx
    exact torsion_addCircle_mem_range k (by positivity) (A x) hx
  choose g hg using htor
  refine ⟨g, ?_⟩
  simp only [eval, hg]

lemma corrSet_nonempty {n : ℕ} (j : ℕ) (P : Phase n) :
    (corrSet j P).Nonempty :=
  ⟨‖phaseAvg (fun x => P x - (0 : AddCircle (1 : ℝ)))‖,
    fun _ => 0, degreeLE_zero_phase (j - 1), rfl⟩

lemma corrSet_attains_sSup {n : ℕ} (j : ℕ) (P : Phase n) :
    ∃ A₀ : Phase n, degreeLE (j - 1) A₀ ∧
      ‖phaseAvg (fun x => P x - A₀ x)‖ = sSup (corrSet j P) := by
  have hmem : sSup (corrSet j P) ∈ corrSet j P :=
    Set.Nonempty.csSup_mem (corrSet_nonempty j P) (corrSet_finite j P)
  obtain ⟨A₀, hA₀, hEq⟩ := hmem
  exact ⟨A₀, hA₀, hEq.symm⟩

lemma corrSet_sSup_pos {n j : ℕ} (hj : 2 ≤ j) (P : Phase n) :
    0 < sSup (corrSet j P) := by
  have hpars := walsh_parseval_phase P
  have hex : ∃ S : Word n, 0 < ‖walshHat (phaseVal P) S‖ ^ 2 := by
    by_contra hall
    push_neg at hall
    have hzero : ∀ S : Word n, ‖walshHat (phaseVal P) S‖ ^ 2 = 0 := fun S =>
      le_antisymm (hall S) (sq_nonneg _)
    have hsum0 : ∑ S : Word n, ‖walshHat (phaseVal P) S‖ ^ 2 = 0 :=
      Finset.sum_eq_zero (fun S _ => hzero S)
    linarith
  obtain ⟨S, hS⟩ := hex
  have hpos : 0 < ‖walshHat (phaseVal P) S‖ := by
    nlinarith [norm_nonneg (walshHat (phaseVal P) S)]
  have hmem : ‖walshHat (phaseVal P) S‖ ∈ corrSet j P := by
    refine ⟨walshPhase S, degreeLE_mono (by omega : 1 ≤ j - 1) (degreeLE_one_walshPhase S), ?_⟩
    rw [walshHat_eq_phaseAvg_sub]
  exact lt_of_lt_of_le hpos (le_csSup (corrSet_finite j P).bddAbove hmem)

lemma corrSet_sSup_le_one {n : ℕ} (j : ℕ) (P : Phase n) :
    sSup (corrSet j P) ≤ 1 := by
  refine csSup_le (corrSet_nonempty j P) ?_
  rintro r ⟨A, _, rfl⟩
  exact phaseAvg_norm_le_one (fun x => P x - A x)

lemma exp_neg_Lcost {n j : ℕ} (hj : 2 ≤ j) (P : Phase n) :
    Real.exp (-Lcost j P) = sSup (corrSet j P) := by
  unfold Lcost
  rw [neg_neg]
  exact Real.exp_log (corrSet_sSup_pos hj P)

lemma exp_Lcost {n j : ℕ} (hj : 2 ≤ j) (P : Phase n) :
    Real.exp (Lcost j P) = (sSup (corrSet j P))⁻¹ := by
  have h := exp_neg_Lcost hj P
  rw [Real.exp_neg] at h
  have hinv := congrArg Inv.inv h
  simpa using hinv

/-! ## Section 4: Min-`ℓ¹` characterization (`lem_mass_part_min_l1`) -/

lemma l1_lower_bound {n j : ℕ} (hj : 2 ≤ j) (P : Phase n)
    (ι : Finset ℕ) (c : ℕ → ℂ) (A : ℕ → Phase n)
    (hA : ∀ α ∈ ι, degreeLE (j - 1) (A α))
    (hexp : ∀ x : Word n, phaseVal P x = ∑ α ∈ ι, c α * phaseVal (A α) x) :
    Real.exp (Lcost j P) ≤ ∑ α ∈ ι, ‖c α‖ := by
  have h1 : (1 : ℂ) = ∑ α ∈ ι, c α * phaseAvg (fun x => A α x - P x) := by
    have h2n : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
    have hsum : (∑ x : Word n, phaseVal P x * starRingEnd ℂ (phaseVal P x)) = (2 : ℂ) ^ n := by
      calc (∑ x : Word n, phaseVal P x * starRingEnd ℂ (phaseVal P x))
          = ∑ _x : Word n, (1 : ℂ) := Finset.sum_congr rfl (fun x _ => phaseVal_mul_conj P x)
        _ = (2 : ℂ) ^ n := by simp [card_word]
    have havg1 : (∑ x : Word n, phaseVal P x * starRingEnd ℂ (phaseVal P x)) / (2 : ℂ) ^ n = 1 := by
      rw [hsum, div_self h2n]
    rw [← havg1]
    have hrew : (∑ x : Word n, phaseVal P x * starRingEnd ℂ (phaseVal P x)) =
        ∑ α ∈ ι, c α * (∑ x : Word n, phaseVal (fun y => A α y - P y) x) := by
      calc (∑ x : Word n, phaseVal P x * starRingEnd ℂ (phaseVal P x))
          = ∑ x : Word n, (∑ α ∈ ι, c α * phaseVal (A α) x) * starRingEnd ℂ (phaseVal P x) := by
            apply Finset.sum_congr rfl; intro x _; rw [hexp x]
        _ = ∑ x : Word n, ∑ α ∈ ι, c α * (phaseVal (A α) x * starRingEnd ℂ (phaseVal P x)) := by
            apply Finset.sum_congr rfl; intro x _
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl; intro α _; ring
        _ = ∑ α ∈ ι, ∑ x : Word n, c α * phaseVal (fun y => A α y - P y) x := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro α _
            apply Finset.sum_congr rfl; intro x _
            rw [phaseVal_sub]
        _ = ∑ α ∈ ι, c α * (∑ x : Word n, phaseVal (fun y => A α y - P y) x) := by
            apply Finset.sum_congr rfl; intro α _; rw [Finset.mul_sum]
    rw [hrew, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro α _
    unfold phaseAvg
    ring
  have hnorm1 : (1 : ℝ) ≤ (∑ α ∈ ι, ‖c α‖) * sSup (corrSet j P) := by
    calc (1 : ℝ) = ‖(1 : ℂ)‖ := by simp
      _ = ‖∑ α ∈ ι, c α * phaseAvg (fun x => A α x - P x)‖ := by rw [← h1]
      _ ≤ ∑ α ∈ ι, ‖c α * phaseAvg (fun x => A α x - P x)‖ := norm_sum_le _ _
      _ = ∑ α ∈ ι, ‖c α‖ * ‖phaseAvg (fun x => P x - A α x)‖ := by
          apply Finset.sum_congr rfl; intro α _
          rw [norm_mul, phaseAvg_sub_swap_norm]
      _ ≤ ∑ α ∈ ι, ‖c α‖ * sSup (corrSet j P) := by
          apply Finset.sum_le_sum; intro α hα
          have hmem : ‖phaseAvg (fun x => P x - A α x)‖ ∈ corrSet j P :=
            ⟨A α, hA α hα, rfl⟩
          exact mul_le_mul_of_nonneg_left
            (le_csSup (corrSet_finite j P).bddAbove hmem) (norm_nonneg _)
      _ = (∑ α ∈ ι, ‖c α‖) * sSup (corrSet j P) := by rw [← Finset.sum_mul]
  have hs_pos : 0 < sSup (corrSet j P) := corrSet_sSup_pos hj P
  rw [exp_Lcost hj P]
  exact (inv_le_iff_one_le_mul₀ hs_pos).mpr (by linarith)

lemma l1_attained {n j : ℕ} (hj : 2 ≤ j) (P : Phase n) (hP : degreeLE j P) :
    ∃ (ι : Finset ℕ) (c : ℕ → ℂ) (A : ℕ → Phase n),
      (∀ α ∈ ι, degreeLE (j - 1) (A α)) ∧
      (∀ x : Word n, phaseVal P x = ∑ α ∈ ι, c α * phaseVal (A α) x) ∧
      ∑ α ∈ ι, ‖c α‖ = Real.exp (Lcost j P) := by
  obtain ⟨A₀, hA₀, hA₀_sup⟩ := corrSet_attains_sSup j P
  set c₀ : ℂ := phaseAvg (fun x => P x - A₀ x)
  have hc₀_norm : ‖c₀‖ = sSup (corrSet j P) := hA₀_sup
  have hs_pos : 0 < sSup (corrSet j P) := corrSet_sSup_pos hj P
  have hc₀_ne : c₀ ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hc₀_norm; linarith
  have hconj_ne : starRingEnd ℂ c₀ ≠ 0 := by
    intro h0
    have h1 := congrArg (starRingEnd ℂ) h0
    simp at h1
    exact hc₀_ne h1
  have h2n_ne : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  let e : Word n ≃ Fin (Fintype.card (Word n)) := Fintype.equivFin (Word n)
  let N : ℕ := Fintype.card (Word n)
  let ι : Finset ℕ := Finset.range N
  let coeff : ℂ := ((2 : ℂ) ^ n * starRingEnd ℂ c₀)⁻¹
  let c : ℕ → ℂ := fun _ => coeff
  let A : ℕ → Phase n := fun k =>
    if hk : k < N then
      let h : Word n := e.symm ⟨k, hk⟩
      fun y => P y - P (y + h) + A₀ (y + h)
    else
      fun _ => 0
  refine ⟨ι, c, A, ?_, ?_, ?_⟩
  · intro α hα
    have hα_lt : α < N := Finset.mem_range.mp hα
    simp only [A, dif_pos hα_lt]
    set h : Word n := e.symm ⟨α, hα_lt⟩
    have heq : (fun y => P y - P (y + h) + A₀ (y + h)) =
        (fun y => -(P (y + h) - P y) + A₀ (y + h)) := by
      funext y; abel
    rw [heq]
    exact degreeLE_add
      (degreeLE_neg (degreeLE_diff_pred (by omega) hP h))
      (degreeLE_shift hA₀ h)
  · intro x
    have hsum_range :
        (∑ α ∈ ι, c α * phaseVal (A α) x) =
        coeff * ∑ h : Word n, phaseVal (fun y => P y - P (y + h) + A₀ (y + h)) x := by
      rw [← Finset.mul_sum]
      congr 1
      have h1 : (∑ α ∈ Finset.range N, phaseVal (A α) x) =
          ∑ k : Fin N, phaseVal (fun y => P y - P (y + e.symm k) + A₀ (y + e.symm k)) x := by
        rw [Finset.sum_range]
        apply Finset.sum_congr rfl
        intro k _
        simp [A, k.isLt]
      rw [h1]
      exact Fintype.sum_equiv e.symm _ _ (fun _ => rfl)
    rw [hsum_range]
    have hinner :
        (∑ h : Word n, phaseVal (fun y => P y - P (y + h) + A₀ (y + h)) x) =
        phaseVal P x * ((2 : ℂ) ^ n * starRingEnd ℂ c₀) := by
      have hsplit : ∀ h : Word n,
          phaseVal (fun y => P y - P (y + h) + A₀ (y + h)) x =
          phaseVal P x * phaseVal (fun u => -(P u - A₀ u)) (x + h) := by
        intro h
        have harg : P x - P (x + h) + A₀ (x + h) = P x + -(P (x + h) - A₀ (x + h)) := by abel
        simp only [phaseVal]
        rw [harg, AddCircle.toCircle_add, Circle.coe_mul]
      simp_rw [hsplit, ← Finset.mul_sum]
      congr 1
      have hshift :
          (∑ h : Word n, phaseVal (fun u => -(P u - A₀ u)) (x + h)) =
          ∑ u : Word n, phaseVal (fun u => -(P u - A₀ u)) u :=
        Fintype.sum_equiv (Equiv.addLeft x) _ _ (fun _ => rfl)
      rw [hshift]
      have havg : phaseAvg (fun u => -(P u - A₀ u)) = starRingEnd ℂ c₀ :=
        phaseAvg_neg (fun u => P u - A₀ u)
      unfold phaseAvg at havg
      calc (∑ u : Word n, phaseVal (fun u => -(P u - A₀ u)) u)
          = (2 : ℂ) ^ n * ((∑ u : Word n, phaseVal (fun u => -(P u - A₀ u)) u) / (2 : ℂ) ^ n) := by
            field_simp [h2n_ne]
        _ = (2 : ℂ) ^ n * starRingEnd ℂ c₀ := by rw [havg]
    rw [hinner]
    have hden_ne : (2 : ℂ) ^ n * starRingEnd ℂ c₀ ≠ 0 := mul_ne_zero h2n_ne hconj_ne
    simp only [coeff]
    field_simp [hden_ne]
  · have hnorm_coeff : ‖coeff‖ = ((2 : ℝ) ^ n * sSup (corrSet j P))⁻¹ := by
      simp only [coeff, norm_inv, norm_mul, norm_pow, Complex.norm_ofNat, Complex.norm_conj,
        hc₀_norm]
    have hN : (N : ℝ) = (2 : ℝ) ^ n := by
      simp only [N, card_word]; push_cast; rfl
    calc ∑ α ∈ ι, ‖c α‖
        = (N : ℝ) * ‖coeff‖ := by simp [ι, c]
      _ = (2 : ℝ) ^ n * ((2 : ℝ) ^ n * sSup (corrSet j P))⁻¹ := by rw [hN, hnorm_coeff]
      _ = (sSup (corrSet j P))⁻¹ := by
          have h2r : (2 : ℝ) ^ n ≠ 0 := by positivity
          have hs_ne : sSup (corrSet j P) ≠ 0 := ne_of_gt hs_pos
          field_simp [h2r, hs_ne]
      _ = Real.exp (Lcost j P) := (exp_Lcost hj P).symm

theorem lem_mass_part_min_l1_proved : DigitSums.H1A.InternalSpecs.lem_mass_part_min_l1 := by
  intro n j hj P hP
  exact ⟨fun ι c A hA hexp => l1_lower_bound hj P ι c A hA hexp, l1_attained hj P hP⟩

/-! ## Section 5: Structural properties of `Lcost` (`lem_mass_part_props`) -/

lemma Lcost_add_le {n j : ℕ} (hj : 2 ≤ j) (P Q : Phase n)
    (hP : degreeLE j P) (hQ : degreeLE j Q) :
    Lcost j (fun x => P x + Q x) ≤ Lcost j P + Lcost j Q := by
  obtain ⟨ι₁, c₁, A₁, hA₁, hexp₁, hsum₁⟩ := l1_attained hj P hP
  obtain ⟨ι₂, c₂, A₂, hA₂, hexp₂, hsum₂⟩ := l1_attained hj Q hQ
  let ι : Finset ℕ := (ι₁ ×ˢ ι₂).image (fun p => Nat.pair p.1 p.2)
  let c : ℕ → ℂ := fun k => c₁ (Nat.unpair k).1 * c₂ (Nat.unpair k).2
  let A : ℕ → Phase n := fun k x => A₁ (Nat.unpair k).1 x + A₂ (Nat.unpair k).2 x
  have hdeg : ∀ k ∈ ι, degreeLE (j - 1) (A k) := by
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨⟨α, β⟩, hab, rfl⟩
    rcases Finset.mem_product.mp hab with ⟨hα, hβ⟩
    simp only [A, Nat.unpair_pair]
    exact degreeLE_add (hA₁ α hα) (hA₂ β hβ)
  have hinj : Set.InjOn (fun p : ℕ × ℕ => Nat.pair p.1 p.2) ((ι₁ ×ˢ ι₂ : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    intro p _ q _ hpq
    have h := congrArg Nat.unpair hpq
    simpa [Nat.unpair_pair] using h
  have hexp : ∀ x : Word n, phaseVal (fun y => P y + Q y) x = ∑ k ∈ ι, c k * phaseVal (A k) x := by
    intro x
    rw [phaseVal_add, hexp₁ x, hexp₂ x, Finset.sum_mul_sum, ← Finset.sum_product']
    rw [Finset.sum_image (fun p hp q hq hpq => hinj hp hq hpq)]
    apply Finset.sum_congr rfl
    rintro ⟨α, β⟩ _
    simp only [c, A, Nat.unpair_pair, phaseVal_add]
    ring
  have hsum : ∑ k ∈ ι, ‖c k‖ = Real.exp (Lcost j P + Lcost j Q) := by
    rw [Finset.sum_image (fun p hp q hq hpq => hinj hp hq hpq)]
    calc ∑ p ∈ ι₁ ×ˢ ι₂, ‖c (Nat.pair p.1 p.2)‖
        = ∑ p ∈ ι₁ ×ˢ ι₂, ‖c₁ p.1‖ * ‖c₂ p.2‖ := by
          apply Finset.sum_congr rfl
          rintro ⟨α, β⟩ _
          simp [c, Nat.unpair_pair, norm_mul]
      _ = (∑ α ∈ ι₁, ‖c₁ α‖) * (∑ β ∈ ι₂, ‖c₂ β‖) := by
          rw [Finset.sum_mul_sum, Finset.sum_product]
      _ = Real.exp (Lcost j P) * Real.exp (Lcost j Q) := by rw [hsum₁, hsum₂]
      _ = Real.exp (Lcost j P + Lcost j Q) := (Real.exp_add _ _).symm
  have hlb := l1_lower_bound hj (fun x => P x + Q x) ι c A hdeg hexp
  rw [hsum] at hlb
  exact Real.exp_le_exp.mp hlb

lemma Lcost_neg_eq {n j : ℕ} (P : Phase n) :
    Lcost j (fun x => -P x) = Lcost j P := by
  have hset : corrSet j (fun x => -P x) = corrSet j P := by
    ext r
    constructor
    · rintro ⟨A, hA, rfl⟩
      refine ⟨fun x => -A x, degreeLE_neg hA, ?_⟩
      have h1 : (fun x => -P x - A x) = (fun x => -(P x - (-A x))) := by
        funext x; abel
      rw [h1, phaseAvg_neg, Complex.norm_conj]
    · rintro ⟨A, hA, rfl⟩
      refine ⟨fun x => -A x, degreeLE_neg hA, ?_⟩
      have h1 : (fun x => -P x - -A x) = (fun x => -(P x - A x)) := by
        funext x; abel
      rw [h1, phaseAvg_neg, Complex.norm_conj]
  change -Real.log (sSup (corrSet j (fun x => -P x))) = -Real.log (sSup (corrSet j P))
  rw [hset]

lemma Lcost_add_lower_eq {n j : ℕ} (P R : Phase n) (hR : degreeLE (j - 1) R) :
    Lcost j (fun x => P x + R x) = Lcost j P := by
  have hset : corrSet j (fun x => P x + R x) = corrSet j P := by
    ext r
    constructor
    · rintro ⟨A, hA, rfl⟩
      refine ⟨fun x => A x - R x, degreeLE_sub hA hR, ?_⟩
      have h1 : (fun x => (P x + R x) - A x) = (fun x => P x - (A x - R x)) := by
        funext x; abel
      rw [h1]
    · rintro ⟨A, hA, rfl⟩
      refine ⟨fun x => A x + R x, degreeLE_add hA hR, ?_⟩
      have h1 : (fun x => (P x + R x) - (A x + R x)) = (fun x => P x - A x) := by
        funext x; abel
      rw [h1]
  change -Real.log (sSup (corrSet j (fun x => P x + R x))) = -Real.log (sSup (corrSet j P))
  rw [hset]

lemma Lcost_affine_pullback_le {n m j : ℕ} (hj : 2 ≤ j) (P : Phase n)
    (T : Word m →ₗ[ZMod 2] Word n) (v : Word n) (hP : degreeLE j P) :
    Lcost j (fun y => P (T y + v)) ≤ Lcost j P := by
  obtain ⟨ι, c, A, hA, hexp, hsum⟩ := l1_attained hj P hP
  let A' : ℕ → Phase m := fun α y => A α (T y + v)
  have hA' : ∀ α ∈ ι, degreeLE (j - 1) (A' α) := fun α hα =>
    degreeLE_affine_pullback (hA α hα) T v
  have hexp' : ∀ y : Word m, phaseVal (fun z => P (T z + v)) y =
      ∑ α ∈ ι, c α * phaseVal (A' α) y := fun y => hexp (T y + v)
  have hlb := l1_lower_bound hj (fun z => P (T z + v)) ι c A' hA' hexp'
  rw [hsum] at hlb
  exact Real.exp_le_exp.mp hlb

def zeroBitsMap {n : ℕ} (S : Finset (Fin n)) : Word n →ₗ[ZMod 2] Word n where
  toFun x i := if i ∈ S then 0 else x i
  map_add' x y := by
    funext i; by_cases hi : i ∈ S <;> simp [hi]
  map_smul' a x := by
    funext i; by_cases hi : i ∈ S <;> simp [hi]

lemma zeroBits_eq_pullback {n : ℕ} (S : Finset (Fin n)) (P : Phase n) :
    zeroBits S P = fun x => P (zeroBitsMap S x + 0) := by
  funext x
  simp [zeroBits, zeroBitsMap]

lemma degreeLE_zeroBits {n m : ℕ} (S : Finset (Fin n)) {P : Phase n} (hP : degreeLE m P) :
    degreeLE m (zeroBits S P) := by
  rw [zeroBits_eq_pullback]
  exact degreeLE_affine_pullback hP (zeroBitsMap S) 0

lemma zeroBits_single_step {n j : ℕ} (hj : 2 ≤ j) (P : Phase n) (hP : degreeLE j P) (i₀ : Fin n) :
    Lcost j P ≤ Lcost j (zeroBits {i₀} P) + Real.log 2 := by
  let P₀ : Phase n := zeroBits {i₀} P
  have hP₀ : degreeLE j P₀ := degreeLE_zeroBits {i₀} hP
  obtain ⟨ι, c, A, hA, hexp₀, hsum₀⟩ := l1_attained hj P₀ hP₀
  let e : Word n := Pi.single i₀ (1 : ZMod 2)
  let W : Phase n := walshPhase e
  have hW : degreeLE (j - 1) W := degreeLE_mono (by omega : 1 ≤ j - 1) (degreeLE_one_walshPhase e)
  let D : Phase n := fun y => P (y + e) - P y
  have hD : degreeLE (j - 1) D := degreeLE_diff_pred (by omega) hP e
  let R : Phase n := fun x => D (zeroBitsMap {i₀} x + 0)
  have hR : degreeLE (j - 1) R := degreeLE_affine_pullback hD (zeroBitsMap {i₀}) 0
  -- Express `phaseVal P x` as a 4-term linear combination of `P₀, P₀+W, P₀+R, P₀+R+W`.
  have hdot_e : ∀ x : Word n, dotF2 e x = x i₀ := by
    intro x
    unfold dotF2
    rw [Finset.sum_eq_single i₀]
    · simp [e]
    · intro i _ hi
      simp [e, Pi.single_eq_of_ne hi]
    · intro hi; exact absurd (Finset.mem_univ i₀) hi
  have h4 : ∀ x : Word n,
      phaseVal P x =
        (1 / 2 : ℂ) * phaseVal P₀ x +
        (1 / 2 : ℂ) * phaseVal (fun y => P₀ y + W y) x +
        (1 / 2 : ℂ) * phaseVal (fun y => P₀ y + R y) x +
        (-(1 / 2 : ℂ)) * phaseVal (fun y => P₀ y + R y + W y) x := by
    intro x
    have hP₀_val : P₀ x = P (zeroBitsMap {i₀} x) := rfl
    have hR_val : R x = P (zeroBitsMap {i₀} x + e) - P (zeroBitsMap {i₀} x) := by
      simp [R, D]
    have hP₀R : P₀ x + R x = P (zeroBitsMap {i₀} x + e) := by
      rw [hP₀_val, hR_val]; abel
    have hW_val : phaseVal W x = if x i₀ = 0 then (1 : ℂ) else -1 := by
      rw [phaseVal_walshPhase]
      unfold walshChar
      rw [hdot_e]
    rw [phaseVal_add P₀ W, phaseVal_add P₀ R, phaseVal_add (fun y => P₀ y + R y) W,
      phaseVal_add P₀ R, hW_val]
    rcases zmod2_eq_zero_or_one (x i₀) with hx0 | hx1
    · have hxeq : zeroBitsMap {i₀} x = x := by
        funext i
        by_cases hi : i = i₀
        · subst hi; simp [zeroBitsMap, hx0]
        · simp [zeroBitsMap, hi]
      have hP0x : P₀ x = P x := by rw [hP₀_val, hxeq]
      have hv : phaseVal P₀ x = phaseVal P x := by
        simp only [phaseVal]; rw [hP0x]
      simp only [hx0, ↓reduceIte, hv]
      ring
    · have h10 : (1 : ZMod 2) ≠ 0 := by decide
      have hxeq : zeroBitsMap {i₀} x + e = x := by
        funext i
        by_cases hi : i = i₀
        · subst hi; simp [zeroBitsMap, e, hx1]
        · simp [zeroBitsMap, e, Pi.single_eq_of_ne hi, hi]
      have hP1x : phaseVal P₀ x * phaseVal R x = phaseVal P x := by
        rw [← phaseVal_add P₀ R]
        change (AddCircle.toCircle (P₀ x + R x) : ℂ) = (AddCircle.toCircle (P x) : ℂ)
        rw [hP₀R, hxeq]
      simp only [hx1, h10, ↓reduceIte]
      linear_combination -hP1x
  -- Index the 4 copies of `ι` disjointly via `k ↦ 4 * α + r` (`r ∈ {0, 1, 2, 3}`).
  let ι0 : Finset ℕ := ι.image (fun α => 4 * α)
  let ι1 : Finset ℕ := ι.image (fun α => 4 * α + 1)
  let ι2 : Finset ℕ := ι.image (fun α => 4 * α + 2)
  let ι3 : Finset ℕ := ι.image (fun α => 4 * α + 3)
  let ι' : Finset ℕ := ι0 ∪ (ι1 ∪ (ι2 ∪ ι3))
  let c' : ℕ → ℂ := fun k =>
    if k % 4 = 3 then -(1 / 2 : ℂ) * c (k / 4) else (1 / 2 : ℂ) * c (k / 4)
  let A' : ℕ → Phase n := fun k y =>
    if k % 4 = 0 then A (k / 4) y
    else if k % 4 = 1 then A (k / 4) y + W y
    else if k % 4 = 2 then A (k / 4) y + R y
    else A (k / 4) y + R y + W y
  have hdisj : ∀ r₁ r₂ : ℕ, r₁ < 4 → r₂ < 4 → r₁ ≠ r₂ →
      Disjoint (ι.image (fun α => 4 * α + r₁)) (ι.image (fun α => 4 * α + r₂)) := by
    intro r₁ r₂ hr₁ hr₂ hne
    rw [Finset.disjoint_left]
    intro k hk₁ hk₂
    rcases Finset.mem_image.mp hk₁ with ⟨α₁, _, rfl⟩
    rcases Finset.mem_image.mp hk₂ with ⟨α₂, _, hEq⟩
    omega
  have hdisj23 : Disjoint ι2 ι3 := hdisj 2 3 (by omega) (by omega) (by omega)
  have hdisj1_23 : Disjoint ι1 (ι2 ∪ ι3) :=
    Finset.disjoint_union_right.mpr
      ⟨hdisj 1 2 (by omega) (by omega) (by omega),
       hdisj 1 3 (by omega) (by omega) (by omega)⟩
  have hdisj0_123 : Disjoint ι0 (ι1 ∪ (ι2 ∪ ι3)) :=
    Finset.disjoint_union_right.mpr
      ⟨by simpa [ι0] using hdisj 0 1 (by omega) (by omega) (by omega),
       Finset.disjoint_union_right.mpr
         ⟨by simpa [ι0] using hdisj 0 2 (by omega) (by omega) (by omega),
          by simpa [ι0] using hdisj 0 3 (by omega) (by omega) (by omega)⟩⟩
  have hA' : ∀ k ∈ ι', degreeLE (j - 1) (A' k) := by
    intro k hk
    have hmem : k ∈ ι0 ∨ k ∈ ι1 ∨ k ∈ ι2 ∨ k ∈ ι3 := by
      simpa [ι', Finset.mem_union, or_assoc] using hk
    rcases hmem with h0 | h1 | h2 | h3
    · rcases Finset.mem_image.mp h0 with ⟨α, hα, rfl⟩
      have hm : (4 * α) % 4 = 0 := by omega
      have hd : (4 * α) / 4 = α := by omega
      have hEq : A' (4 * α) = A α := by funext y; simp [A', hm, hd]
      rw [hEq]; exact hA α hα
    · rcases Finset.mem_image.mp h1 with ⟨α, hα, rfl⟩
      have hm : (4 * α + 1) % 4 = 1 := by omega
      have hd : (4 * α + 1) / 4 = α := by omega
      have hEq : A' (4 * α + 1) = fun y => A α y + W y := by funext y; simp [A', hm, hd]
      rw [hEq]; exact degreeLE_add (hA α hα) hW
    · rcases Finset.mem_image.mp h2 with ⟨α, hα, rfl⟩
      have hm : (4 * α + 2) % 4 = 2 := by omega
      have hd : (4 * α + 2) / 4 = α := by omega
      have hEq : A' (4 * α + 2) = fun y => A α y + R y := by funext y; simp [A', hm, hd]
      rw [hEq]; exact degreeLE_add (hA α hα) hR
    · rcases Finset.mem_image.mp h3 with ⟨α, hα, rfl⟩
      have hm : (4 * α + 3) % 4 = 3 := by omega
      have hd : (4 * α + 3) / 4 = α := by omega
      have hEq : A' (4 * α + 3) = fun y => A α y + R y + W y := by funext y; simp [A', hm, hd]
      rw [hEq]; exact degreeLE_add (degreeLE_add (hA α hα) hR) hW
  have hinj_r : ∀ r : ℕ, Function.Injective (fun α : ℕ => 4 * α + r) := by
    intro r α₁ α₂ h
    have h' : 4 * α₁ + r = 4 * α₂ + r := h
    omega
  have hexp' : ∀ x : Word n, phaseVal P x = ∑ k ∈ ι', c' k * phaseVal (A' k) x := by
    intro x
    rw [h4 x]
    have hsplit : (∑ k ∈ ι', c' k * phaseVal (A' k) x) =
        (∑ k ∈ ι0, c' k * phaseVal (A' k) x) +
        (∑ k ∈ ι1, c' k * phaseVal (A' k) x) +
        (∑ k ∈ ι2, c' k * phaseVal (A' k) x) +
        (∑ k ∈ ι3, c' k * phaseVal (A' k) x) := by
      simp only [ι']
      rw [Finset.sum_union hdisj0_123, Finset.sum_union hdisj1_23, Finset.sum_union hdisj23]
      ring
    rw [hsplit]
    have hs0 : (∑ k ∈ ι0, c' k * phaseVal (A' k) x) = (1 / 2 : ℂ) * phaseVal P₀ x := by
      rw [Finset.sum_image (fun α₁ _ α₂ _ h => by omega)]
      rw [hexp₀ x, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro α _
      have hm : (4 * α) % 4 = 0 := by omega
      have hd : (4 * α) / 4 = α := by omega
      have hAeq : A' (4 * α) = A α := by funext y; simp [A', hm, hd]
      simp only [c', hm, hd, hAeq]; norm_num; ring
    have hs1 : (∑ k ∈ ι1, c' k * phaseVal (A' k) x) =
        (1 / 2 : ℂ) * phaseVal (fun y => P₀ y + W y) x := by
      rw [Finset.sum_image (fun α₁ _ α₂ _ h => hinj_r 1 h)]
      rw [phaseVal_add P₀ W, hexp₀ x, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro α _
      have hm : (4 * α + 1) % 4 = 1 := by omega
      have hd : (4 * α + 1) / 4 = α := by omega
      have hAeq : A' (4 * α + 1) = fun y => A α y + W y := by funext y; simp [A', hm, hd]
      simp only [c', hm, hd, hAeq, phaseVal_add]; norm_num; ring
    have hs2 : (∑ k ∈ ι2, c' k * phaseVal (A' k) x) =
        (1 / 2 : ℂ) * phaseVal (fun y => P₀ y + R y) x := by
      rw [Finset.sum_image (fun α₁ _ α₂ _ h => hinj_r 2 h)]
      rw [phaseVal_add P₀ R, hexp₀ x, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro α _
      have hm : (4 * α + 2) % 4 = 2 := by omega
      have hd : (4 * α + 2) / 4 = α := by omega
      have hAeq : A' (4 * α + 2) = fun y => A α y + R y := by funext y; simp [A', hm, hd]
      simp only [c', hm, hd, hAeq, phaseVal_add]; norm_num; ring
    have hs3 : (∑ k ∈ ι3, c' k * phaseVal (A' k) x) =
        (-(1 / 2 : ℂ)) * phaseVal (fun y => P₀ y + R y + W y) x := by
      rw [Finset.sum_image (fun α₁ _ α₂ _ h => hinj_r 3 h)]
      rw [phaseVal_add (fun y => P₀ y + R y) W, phaseVal_add P₀ R, hexp₀ x,
        Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro α _
      have hm : (4 * α + 3) % 4 = 3 := by omega
      have hd : (4 * α + 3) / 4 = α := by omega
      have hAeq : A' (4 * α + 3) = fun y => A α y + R y + W y := by funext y; simp [A', hm, hd]
      simp only [c', hm, hd, hAeq, phaseVal_add]; norm_num; ring
    rw [hs0, hs1, hs2, hs3]
  have hsum' : ∑ k ∈ ι', ‖c' k‖ = Real.exp (Lcost j P₀ + Real.log 2) := by
    have hsplit : (∑ k ∈ ι', ‖c' k‖) =
        (∑ k ∈ ι0, ‖c' k‖) + (∑ k ∈ ι1, ‖c' k‖) + (∑ k ∈ ι2, ‖c' k‖) + (∑ k ∈ ι3, ‖c' k‖) := by
      simp only [ι']
      rw [Finset.sum_union hdisj0_123, Finset.sum_union hdisj1_23, Finset.sum_union hdisj23]
      ring
    rw [hsplit]
    have hhalf_norm : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
    have hnhalf_norm : ‖(-(1 / 2 : ℂ))‖ = (1 / 2 : ℝ) := by norm_num
    have hs0 : (∑ k ∈ ι0, ‖c' k‖) = (1 / 2 : ℝ) * ∑ α ∈ ι, ‖c α‖ := by
      rw [Finset.sum_image (fun α₁ _ α₂ _ h => by omega), Finset.mul_sum]
      apply Finset.sum_congr rfl; intro α _
      have hm : (4 * α) % 4 = 0 := by omega
      have hd : (4 * α) / 4 = α := by omega
      simp [c', hm, hd, norm_mul, hhalf_norm]
    have hs1 : (∑ k ∈ ι1, ‖c' k‖) = (1 / 2 : ℝ) * ∑ α ∈ ι, ‖c α‖ := by
      rw [Finset.sum_image (fun α₁ _ α₂ _ h => hinj_r 1 h), Finset.mul_sum]
      apply Finset.sum_congr rfl; intro α _
      have hm : (4 * α + 1) % 4 = 1 := by omega
      have hd : (4 * α + 1) / 4 = α := by omega
      simp [c', hm, hd, norm_mul, hhalf_norm]
    have hs2 : (∑ k ∈ ι2, ‖c' k‖) = (1 / 2 : ℝ) * ∑ α ∈ ι, ‖c α‖ := by
      rw [Finset.sum_image (fun α₁ _ α₂ _ h => hinj_r 2 h), Finset.mul_sum]
      apply Finset.sum_congr rfl; intro α _
      have hm : (4 * α + 2) % 4 = 2 := by omega
      have hd : (4 * α + 2) / 4 = α := by omega
      simp [c', hm, hd, norm_mul, hhalf_norm]
    have hs3 : (∑ k ∈ ι3, ‖c' k‖) = (1 / 2 : ℝ) * ∑ α ∈ ι, ‖c α‖ := by
      rw [Finset.sum_image (fun α₁ _ α₂ _ h => hinj_r 3 h), Finset.mul_sum]
      apply Finset.sum_congr rfl; intro α _
      have hm : (4 * α + 3) % 4 = 3 := by omega
      have hd : (4 * α + 3) / 4 = α := by omega
      simp [c', hm, hd, norm_mul, hnhalf_norm]
    rw [hs0, hs1, hs2, hs3, hsum₀, Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    ring
  have hlb := l1_lower_bound hj P ι' c' A' hA' hexp'
  rw [hsum'] at hlb
  exact Real.exp_le_exp.mp hlb

lemma zeroBits_insert {n : ℕ} (i₀ : Fin n) (S : Finset (Fin n)) (P : Phase n) :
    zeroBits (insert i₀ S) P = zeroBits {i₀} (zeroBits S P) := by
  funext x
  unfold zeroBits
  congr 1
  funext i
  by_cases hi0 : i = i₀
  · subst hi0; simp
  · by_cases hiS : i ∈ S <;> simp [hi0, hiS]

lemma Lcost_zeroBits_sub_le {n j : ℕ} (hj : 2 ≤ j) (P : Phase n) (S : Finset (Fin n))
    (hP : degreeLE j P) :
    Lcost j P - Lcost j (zeroBits S P) ≤ (S.card : ℝ) * Real.log 2 := by
  induction S using Finset.induction_on with
  | empty =>
    have h0 : zeroBits (∅ : Finset (Fin n)) P = P := by
      funext x; simp [zeroBits]
    rw [h0]; simp
  | @insert i₀ S hi₀ ih =>
    rw [zeroBits_insert]
    have hstep := zeroBits_single_step hj (zeroBits S P) (degreeLE_zeroBits S hP) i₀
    have hcard : (insert i₀ S).card = S.card + 1 := by
      rw [Finset.card_insert_eq_ite, if_neg hi₀]
    rw [hcard]
    push_cast
    linarith

theorem lem_mass_part_props_proved : DigitSums.H1A.InternalSpecs.lem_mass_part_props := by
  intro n j hj
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro P Q hP hQ
    exact Lcost_add_le hj P Q hP hQ
  · intro P _
    exact Lcost_neg_eq P
  · intro P R _ hR
    exact Lcost_add_lower_eq P R hR
  · intro m P T v hP
    exact Lcost_affine_pullback_le hj P T v hP
  · intro P S hP
    exact Lcost_zeroBits_sub_le hj P S hP

theorem lem_mass_proved : DigitSums.H1A.InternalSpecs.lem_mass :=
  ⟨lem_mass_part_min_l1_proved, lem_mass_part_props_proved⟩

end

end D40cMass
