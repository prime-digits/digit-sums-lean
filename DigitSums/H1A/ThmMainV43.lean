import Mathlib
import DigitSums.H1A.Spec
/-!
# `thm:main` of Paper 1 v4.3 (frozen `P1v43.tex`, ll. 1276–1295), faithful encoding

v4.3 `thm:main` is the corollary "Binary specialization and prime/signed means".  It has three parts:

* (i)  binary cells, l. 1279–1284: for each `d ≥ 1` effective `a_d, c_d, C_d > 0`, `l = ⌊a_d n⌋`,
       `∑_z sup_{deg P_z ≤ d, I_z ⊂ [0,N)} N⁻¹ |∑_{m ∈ z ∩ I_z} D_n(m) e(P_z(m))| ≤ C_d e^{-c_d Z(n)}`,
       and every single interval/polynomial gets `C_{d,β} exp(-c_{d,β} n^β)` for `0 < β < 1/4`;
* (ii) unweighted primes, ll. 1286–1292;
* (iii) Möbius and Liouville, l. 1293.

`Spec.thm_main` (re-anchored to v2 `thm:main`, whose statement is word-for-word part (i)) encodes
only part (i), with the three effective constants packed in one computable `k(d)`
(`a = 1/(k+2)`, `c = 1/(k+1)`, `C = 2(k+1)`).  Here part (i) is written with three separate
computable constants (`a = 1/(A+2)`, `c = 1/(cI+1)`, `C = CC+1`) and proved EQUIVALENT to
`Spec.thm_main` (`part_i_iff_spec`); the direction `part_i → Spec` coarsens the collar, which is free
(a coarse cell is a disjoint union of fine cells, and a coarse `(P, I)` restricts to each fine cell).
Part (iii) is exactly `Spec.thm_signed` (interval clause with effective constants, Gowers clause
ineffective via [TZ]).  Part (ii) is encoded as `unweighted`.

Separate existentials for (i), (ii), (iii) are equivalent to shared constants `a_d, c_d, C_d`:
shrinking `c` and enlarging `C` keeps every bound, and (i) is stable under coarsening.
-/

namespace ThmMainV43

open Finset DigitSums.H1A.Spec
open scoped BigOperators Classical

noncomputable section

/-- Part (i), cell clause, for constants `a = 1/(A+2)`, `c = 1/(cI+1)`, `C = CC+1`. -/
def cellBound (d A cI CC : ℕ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ (P : Label → Phase n) (L U : Label → ℕ),
    (∀ z ∈ cells n (n / (A + 2)), degreeLE d (P z)) →
    (∀ z ∈ cells n (n / (A + 2)), L z ≤ U z) →
    ∑ z ∈ cells n (n / (A + 2)), ‖cellSum (n / (A + 2)) z (P z) (L z) (U z)‖ ≤
      ((CC : ℝ) + 1) * Real.exp (-(Z n / ((cI : ℝ) + 1)))

/-- v4.3 `thm:main`(i): effective (computable) constants, cell bound and single-interval rate. -/
def part_i : Prop :=
  ∃ A cI CC : ℕ → ℕ, Computable A ∧ Computable cI ∧ Computable CC ∧
    ∀ d : ℕ, 1 ≤ d → cellBound d (A d) (cI d) (CC d) ∧ pureRate d

/-- v4.3 `thm:main`(ii) for degree `d`: primes in `I ⊂ [0,N)` against `2 ∑_{odd m ≥ 3} e(P(m))/log m`
with error `O_d(N e^{-c'_d Z(n)}/log N)`, and prime vs odd-integer means differ by `O_d(1/log N)`. -/
def unweighted (d : ℕ) : Prop :=
  (∃ c' C' : ℝ, 0 < c' ∧ 0 < C' ∧ ∀ n : ℕ, 2 ≤ n → ∀ P : Phase n, degreeLE d P → ∀ L U : ℕ,
    ‖∑ p ∈ (range (2 ^ n)).filter (fun p => p.Prime ∧ L ≤ p ∧ p < U), phaseAt P p -
      2 * ∑ m ∈ (range (2 ^ n)).filter (fun m => m % 2 = 1 ∧ 3 ≤ m ∧ L ≤ m ∧ m < U),
        phaseAt P m / ((Real.log (m : ℝ) : ℝ) : ℂ)‖ ≤
      C' * ((2 : ℝ) ^ n / Real.log ((2 : ℝ) ^ n)) * Real.exp (-c' * Z n)) ∧
  (∃ C'' : ℝ, 0 < C'' ∧ ∀ n : ℕ, 2 ≤ n → ∀ P : Phase n, degreeLE d P →
    ‖(∑ p ∈ (range (2 ^ n)).filter Nat.Prime, phaseAt P p) /
        (((range (2 ^ n)).filter Nat.Prime).card : ℂ) -
      (∑ m ∈ (range (2 ^ n)).filter (fun m => m % 2 = 1), phaseAt P m) / ((2 : ℂ) ^ (n - 1))‖ ≤
      C'' / Real.log ((2 : ℝ) ^ n))

/-- v4.3 `thm:main`(iii) = `Spec.thm_signed` (same statement). -/
def part_iii : Prop := thm_signed

/-- **v4.3 `thm:main`** (all three parts). -/
def thm_main_v43 : Prop := part_i ∧ (∀ d : ℕ, 1 ≤ d → unweighted d) ∧ part_iii

/-! ## Coarsening the collar -/

/-- The coarse label of a fine label (collar `l` → collar `l' ≤ l`). -/
def co (l l' : ℕ) (z : Label) : Label := (z.1 % 2 ^ l', z.2 / 2 ^ (l - l'))

lemma co_label {n l l' m : ℕ} (h : l' ≤ l) (hl : l ≤ n) :
    co l l' (label n l m) = label n l' m := by
  simp only [co, label]
  refine Prod.ext ?_ ?_
  · exact Nat.mod_mod_of_dvd m (pow_dvd_pow 2 h)
  · show m / 2 ^ (n - l) / 2 ^ (l - l') = m / 2 ^ (n - l')
    rw [Nat.div_div_eq_div_mul, ← pow_add]
    congr 2
    omega

lemma co_mem {n l l' : ℕ} (h : l' ≤ l) (hl : l ≤ n) {z : Label} (hz : z ∈ cells n l) :
    co l l' z ∈ cells n l' := by
  obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hz
  rw [co_label h hl]
  exact Finset.mem_image_of_mem _ hm

lemma cellSum_split {n l l' : ℕ} (h : l' ≤ l) (hl : l ≤ n) (z : Label) (P : Phase n)
    (L U : ℕ) :
    cellSum l' z P L U =
      ∑ z' ∈ (cells n l).filter (fun z' => co l l' z' = z), cellSum l z' P L U := by
  unfold cellSum
  have hmaps : ∀ m ∈ (range (2 ^ n)).filter (fun m => label n l' m = z),
      label n l m ∈ (cells n l).filter (fun z' => co l l' z' = z) := by
    intro m hm
    obtain ⟨hm1, hm2⟩ := Finset.mem_filter.mp hm
    exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hm1, by rw [co_label h hl, hm2]⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun z' hz' => ?_
  have hco : co l l' z' = z := (Finset.mem_filter.mp hz').2
  congr 1
  ext m
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · intro hm
    exact ⟨hm.1.1, hm.2⟩
  · intro hm
    have h2 : label n l' m = z := by rw [← co_label h hl, hm.2, hco]
    exact ⟨⟨hm.1, h2⟩, hm.2⟩

/-- Coarsening is free: the coarse cell total is at most the fine cell total for the restricted data. -/
lemma coarse_le {n l l' : ℕ} (h : l' ≤ l) (hl : l ≤ n) (P : Label → Phase n)
    (L U : Label → ℕ) :
    ∑ z ∈ cells n l', ‖cellSum l' z (P z) (L z) (U z)‖ ≤
      ∑ z' ∈ cells n l, ‖cellSum l z' (P (co l l' z')) (L (co l l' z')) (U (co l l' z'))‖ := by
  calc ∑ z ∈ cells n l', ‖cellSum l' z (P z) (L z) (U z)‖
      = ∑ z ∈ cells n l', ‖∑ z' ∈ (cells n l).filter (fun z' => co l l' z' = z),
          cellSum l z' (P z) (L z) (U z)‖ := by
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [cellSum_split h hl]
    _ ≤ ∑ z ∈ cells n l', ∑ z' ∈ (cells n l).filter (fun z' => co l l' z' = z),
          ‖cellSum l z' (P (co l l' z')) (L (co l l' z')) (U (co l l' z'))‖ := by
        refine Finset.sum_le_sum fun z _ => (norm_sum_le _ _).trans (le_of_eq ?_)
        refine Finset.sum_congr rfl fun z' hz' => ?_
        rw [(Finset.mem_filter.mp hz').2]
    _ = ∑ z' ∈ cells n l,
          ‖cellSum l z' (P (co l l' z')) (L (co l l' z')) (U (co l l' z'))‖ :=
        Finset.sum_fiberwise_of_maps_to (fun z' hz' => co_mem h hl hz') _

lemma Z_nonneg {n : ℕ} (hn : 1 ≤ n) : 0 ≤ Z n := by
  unfold Z
  have : (1 : ℝ) ≤ 2 * (n : ℝ) := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  exact div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    (Real.rpow_nonneg (Real.log_nonneg this) _)

lemma computable_max : Computable₂ (max : ℕ → ℕ → ℕ) := by
  have : (fun p : ℕ × ℕ => max p.1 p.2) = fun p => if p.1 ≤ p.2 then p.2 else p.1 := by
    ext ⟨a, b⟩; simp [max_def]
  exact Primrec₂.to_comp (Primrec.ite (Primrec.nat_le.comp Primrec.fst Primrec.snd)
    Primrec.snd Primrec.fst)

/-- `Spec.thm_main → part (i)`. -/
theorem part_i_of_spec (h : thm_main) : part_i := by
  obtain ⟨k, hk, hall⟩ := h
  refine ⟨k, k, fun d => 2 * k d + 1, hk, hk,
    (Primrec.succ.to_comp).comp ((Primrec.nat_mul.to_comp).comp (Computable.const 2) hk), ?_⟩
  intro d hd
  refine ⟨?_, (hall d hd).2⟩
  intro n hn P L U hP hLU
  have hs := (hall d hd).1 n hn P L U hP hLU
  refine le_of_le_of_eq hs ?_
  unfold scale
  push_cast
  ring

/-- `part (i) → Spec.thm_main` (coarsen to the collar `n/(max(A,cI,CC)+2)`). -/
theorem spec_of_part_i (h : part_i) : thm_main := by
  obtain ⟨A, cI, CC, hA, hcI, hCC, hall⟩ := h
  refine ⟨fun d => max (A d) (max (cI d) (CC d)),
    computable_max.comp hA (computable_max.comp hcI hCC), ?_⟩
  intro d hd
  refine ⟨?_, (hall d hd).2⟩
  intro n hn P L U hP hLU
  set k := max (A d) (max (cI d) (CC d)) with hkdef
  have hAk : A d ≤ k := le_max_left _ _
  have hcIk : cI d ≤ k := le_trans (le_max_left _ _) (le_max_right _ _)
  have hCCk : CC d ≤ k := le_trans (le_max_right _ _) (le_max_right _ _)
  have hll : width n k ≤ n / (A d + 2) := Nat.div_le_div_left (by omega) (by omega)
  have hln : n / (A d + 2) ≤ n := Nat.div_le_self _ _
  refine le_trans (coarse_le hll hln P L U) ?_
  have hb := (hall d hd).1 n hn (fun z' => P (co _ (width n k) z'))
    (fun z' => L (co _ (width n k) z')) (fun z' => U (co _ (width n k) z'))
    (fun z' hz' => hP _ (co_mem hll hln hz')) (fun z' hz' => hLU _ (co_mem hll hln hz'))
  refine le_trans hb ?_
  unfold scale
  have hZ := Z_nonneg hn
  have h1 : ((CC d : ℝ) + 1) ≤ 2 * ((k : ℝ) + 1) := by
    have : (CC d : ℝ) ≤ k := by exact_mod_cast hCCk
    linarith
  have h2 : Real.exp (-(Z n / ((cI d : ℝ) + 1))) ≤ Real.exp (-(Z n / ((k : ℝ) + 1))) := by
    apply Real.exp_le_exp.mpr
    have : (cI d : ℝ) + 1 ≤ (k : ℝ) + 1 := by
      have : (cI d : ℝ) ≤ k := by exact_mod_cast hcIk
      linarith
    have := div_le_div_of_nonneg_left hZ (by positivity) this
    linarith
  exact mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)

/-- **Part (i) of v4.3 `thm:main` is equivalent to `Spec.thm_main`.** -/
theorem part_i_iff_spec : part_i ↔ thm_main := ⟨spec_of_part_i, part_i_of_spec⟩

/-- Part (iii) of v4.3 `thm:main` is `Spec.thm_signed`. -/
theorem part_iii_iff_spec : part_iii ↔ thm_signed := Iff.rfl

end

end ThmMainV43

#print axioms ThmMainV43.part_i_iff_spec
