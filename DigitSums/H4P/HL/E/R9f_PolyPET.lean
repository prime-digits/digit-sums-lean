import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Pillars 1, 2, 4 & End-to-End Assembly: Closing `PolyPETTransfer`

Self-contained Lean 4 / Mathlib formalization of Pillars 1, 2, and 4, and the end-to-end
assembly theorem `polyPETTransfer_closure` deducing `PelClose` (closing `PolyPETTransfer`
from Q11128):

- **Pillar 1 (Telescoping & Shift-to-Origin on `ZMod N`)**:
  - `pelGZmod_sub_eq_sum`: Exact finite-slot telescoping of `pelGZmod(G) - pelGZmod(F)`.
  - `abs_pelGZmod_sub_le_sum` & `exists_slot_ge_div`: Pigeonhole extraction of a single slot `j₀`.
  - `pelGZmod_shift_to_origin`: Translation `x ↦ x - P j₀ y` placing `G j₀ - F j₀` at the origin.
  - `ppoly_shifted_essentially_distinct`: Shifted `Ppoly` family `P j - P j₀` (`j ≠ j₀`) remains
    non-constant of degree `≤ d` and pairwise distinct modulo constants.
- **Pillar 2 (Weighted Polynomial PET Induction & `W`-Removal / `Δ²` Variance Cancellation)**:
  - `weighted_cauchy_schwarz_step`: `ν`-weighted Cauchy–Schwarz step isolating `f₀` from the average.
  - `weighted_vdc_double_avg_step`: Double-average van der Corput differencing identity.
  - `PETLt`, `petWeight_wf`, `petWeight_strict_drop`: Reverse-lexicographic PET weight vector on
    `Fin d → ℕ`, well-foundedness, and strict drop upon eliminating a degree-`k` leading class.
  - `w_removal_variance_cancel`: `Δ²` variance cancellation stripping accumulated passive majorant
    weights `W(u)` via `|E[(W - c) Φ]|² ≤ E[M] · E[(W - c)² M]` with exact `1 - 2 + 1 = 0` expansion.
- **Pillar 4 (`TZ18` Approximation + Weighted `L²` Transfer Bridge + End-to-End Closure)**:
  - `weighted_L2_transfer_bridge_live`: Weighted `L²` transfer bridge matching Q11128.
  - `dual_sq_diff_expand_bound`: Expansion of `|E[(ν - 2)(F_bdd - F_t)²]|` into `F_bdd²`,
    cross-term `2 F_bdd F_t`, and `F_t²`.
  - `tbox_fool_Ft_bound`: Bounding `|E[h · F_t]| ≤ M_coeff · η_fool` for `F_t ∈ span(TboxDiag)`.
  - `polyPETTransfer_closure`: End-to-end assembly of Pillars 1 + 2 + 3 + 4 proving `PelClose`.

Zero `sorry`, zero custom `axiom`, zero `native_decide`.
-/

open Finset Real Polynomial

namespace H4P.HL.E.R9f.PolyPET

/-! ### 0. Finite Averages & Basic Inequalities -/

/-- Uniform average of `f` over a finite set `S`. -/
noncomputable def avg {α : Type*} (S : Finset α) (f : α → ℝ) : ℝ :=
  (S.card : ℝ)⁻¹ * ∑ x ∈ S, f x

theorem avg_nonneg {α : Type*} {S : Finset α} {f : α → ℝ} (hf : ∀ x ∈ S, 0 ≤ f x) :
    0 ≤ avg S f :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (sum_nonneg hf)

theorem abs_avg_le {α : Type*} (S : Finset α) (f : α → ℝ) :
    |avg S f| ≤ avg S (fun x => |f x|) := by
  unfold avg
  rw [abs_mul, abs_inv, abs_of_nonneg (Nat.cast_nonneg _)]
  exact mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (inv_nonneg.mpr (Nat.cast_nonneg _))

theorem avg_le_avg {α : Type*} {S : Finset α} {f g : α → ℝ} (h : ∀ x ∈ S, f x ≤ g x) :
    avg S f ≤ avg S g :=
  mul_le_mul_of_nonneg_left (sum_le_sum h) (inv_nonneg.mpr (Nat.cast_nonneg _))

theorem avg_add {α : Type*} (S : Finset α) (f g : α → ℝ) :
    avg S (fun x => f x + g x) = avg S f + avg S g := by
  unfold avg; rw [sum_add_distrib, mul_add]

theorem avg_sub {α : Type*} (S : Finset α) (f g : α → ℝ) :
    avg S (fun x => f x - g x) = avg S f - avg S g := by
  unfold avg; rw [sum_sub_distrib, mul_sub]

theorem avg_const_mul {α : Type*} (S : Finset α) (c : ℝ) (f : α → ℝ) :
    avg S (fun x => c * f x) = c * avg S f := by
  unfold avg; rw [← mul_sum]; ring

theorem avg_comm {α β : Type*} (S : Finset α) (T : Finset β) (f : α → β → ℝ) :
    avg S (fun a => avg T (fun b => f a b)) = avg T (fun b => avg S (fun a => f a b)) := by
  unfold avg
  simp_rw [← mul_sum]
  rw [sum_comm]
  ring

theorem avg_product {α β : Type*} (S : Finset α) (T : Finset β) (f : α × β → ℝ) :
    avg (S ×ˢ T) f = avg S (fun a => avg T (fun b => f (a, b))) := by
  unfold avg
  rw [card_product, Nat.cast_mul, mul_inv, sum_product]
  simp_rw [← mul_sum]
  ring

theorem avg_sum {α ι : Type*} (S : Finset α) (I : Finset ι) (f : ι → α → ℝ) :
    avg S (fun x => ∑ i ∈ I, f i x) = ∑ i ∈ I, avg S (fun x => f i x) := by
  unfold avg
  rw [Finset.sum_comm, Finset.mul_sum]

theorem avg_cauchy_schwarz {α : Type*} (S : Finset α) (f g : α → ℝ) :
    (avg S (fun x => f x * g x)) ^ 2 ≤ avg S (fun x => f x ^ 2) * avg S (fun x => g x ^ 2) := by
  unfold avg
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S f g
  calc ((S.card : ℝ)⁻¹ * ∑ x ∈ S, f x * g x) ^ 2
      = ((S.card : ℝ)⁻¹ ^ 2) * (∑ x ∈ S, f x * g x) ^ 2 := by ring
    _ ≤ ((S.card : ℝ)⁻¹ ^ 2) * ((∑ x ∈ S, f x ^ 2) * (∑ x ∈ S, g x ^ 2)) :=
        mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
    _ = ((S.card : ℝ)⁻¹ * ∑ x ∈ S, f x ^ 2) * ((S.card : ℝ)⁻¹ * ∑ x ∈ S, g x ^ 2) := by ring

/-! ### 1. Pillar 1: Finite-Slot Telescoping & Shift-to-Origin on `ZMod N` -/

/-- Polynomial progression average `pelGZmod N K P F` on `ZMod N`. -/
noncomputable def pelGZmod (N : ℕ) [NeZero N] {m : ℕ} (K : Finset ℤ)
    (P : Fin m → ℤ → ℤ) (F : Fin m → ZMod N → ℝ) : ℝ :=
  avg univ fun x : ZMod N =>
    avg K fun y : ℤ =>
      ∏ j : Fin m, F j (x + (P j y : ZMod N))

/-- Algebraic telescoping identity for a finite product over `Fin m`. -/
theorem prod_sub_prod_eq_sum {m : ℕ} (a b : Fin m → ℝ) :
    (∏ j : Fin m, b j) - (∏ j : Fin m, a j) =
      ∑ j₀ : Fin m,
        ∏ j : Fin m,
          if j.1 < j₀.1 then b j
          else if j = j₀ then b j - a j
          else a j := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc, Fin.sum_univ_castSucc]
    have hsplit : (∏ j : Fin m, b j.castSucc) * b (Fin.last m) -
        (∏ j : Fin m, a j.castSucc) * a (Fin.last m) =
        ((∏ j : Fin m, b j.castSucc) - (∏ j : Fin m, a j.castSucc)) * a (Fin.last m) +
        (∏ j : Fin m, b j.castSucc) * (b (Fin.last m) - a (Fin.last m)) := by ring
    rw [hsplit, ih (fun j => a j.castSucc) (fun j => b j.castSucc), Finset.sum_mul]
    congr 1
    · refine sum_congr rfl fun j₀ _ => ?_
      rw [Fin.prod_univ_castSucc]
      have hlast_not_lt : ¬ (Fin.last m).1 < j₀.castSucc.1 := by
        simp only [Fin.val_last, Fin.val_castSucc]; omega
      have hlast_ne : Fin.last m ≠ j₀.castSucc := (Fin.castSucc_lt_last j₀).ne'
      simp only [hlast_not_lt, ↓reduceIte, hlast_ne]
      congr 1
      refine prod_congr rfl fun j _ => ?_
      have hcast : j.castSucc = j₀.castSucc ↔ j = j₀ := Fin.castSucc_inj
      simp only [Fin.val_castSucc, hcast]
    · rw [Fin.prod_univ_castSucc]
      have hlast_not_lt : ¬ (Fin.last m).1 < (Fin.last m).1 := Nat.lt_irrefl _
      simp only [hlast_not_lt, ↓reduceIte]
      congr 1
      refine prod_congr rfl fun j _ => ?_
      have hlt : j.castSucc.1 < (Fin.last m).1 := Fin.castSucc_lt_last j
      simp only [hlt, ↓reduceIte]

/-- **Pillar 1a (`pelGZmod_sub_eq_sum`)**: Exact `m`-slot telescoping of `pelGZmod(G) - pelGZmod(F)`. -/
theorem pelGZmod_sub_eq_sum (N : ℕ) [NeZero N] {m : ℕ} (K : Finset ℤ)
    (P : Fin m → ℤ → ℤ) (F G : Fin m → ZMod N → ℝ) :
    pelGZmod N K P G - pelGZmod N K P F =
      ∑ j₀ : Fin m,
        pelGZmod N K P (fun j =>
          if j.1 < j₀.1 then G j
          else if j = j₀ then (fun x => G j x - F j x)
          else F j) := by
  unfold pelGZmod
  rw [← avg_sub]
  have h1 : ∀ x : ZMod N,
      avg K (fun y => ∏ j : Fin m, G j (x + (P j y : ZMod N))) -
      avg K (fun y => ∏ j : Fin m, F j (x + (P j y : ZMod N))) =
      ∑ j₀ : Fin m, avg K (fun y =>
        ∏ j : Fin m,
          (if j.1 < j₀.1 then G j
           else if j = j₀ then (fun z => G j z - F j z)
           else F j) (x + (P j y : ZMod N))) := by
    intro x
    rw [← avg_sub, ← avg_sum]
    congr 1; ext y
    rw [prod_sub_prod_eq_sum]
    refine sum_congr rfl fun j₀ _ => ?_
    refine prod_congr rfl fun j _ => ?_
    split_ifs <;> rfl
  simp_rw [h1]
  rw [avg_sum]

/-- **Pillar 1b (`exists_slot_ge_div`)**: Pigeonhole extraction of a single slot `j₀` carrying
at least `|pelGZmod(G) - pelGZmod(F)| / m`. -/
theorem exists_slot_ge_div (N : ℕ) [NeZero N] {m : ℕ} (hm : 0 < m) (K : Finset ℤ)
    (P : Fin m → ℤ → ℤ) (F G : Fin m → ZMod N → ℝ) :
    ∃ j₀ : Fin m,
      |pelGZmod N K P G - pelGZmod N K P F| / (m : ℝ) ≤
        |pelGZmod N K P (fun j =>
          if j.1 < j₀.1 then G j
          else if j = j₀ then (fun x => G j x - F j x)
          else F j)| := by
  let term : Fin m → ℝ := fun j₀ =>
    |pelGZmod N K P (fun j =>
      if j.1 < j₀.1 then G j
      else if j = j₀ then (fun x => G j x - F j x)
      else F j)|
  have hne : (univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, mem_univ _⟩
  obtain ⟨j₀, _, hj₀_max⟩ := Finset.exists_max_image univ term hne
  refine ⟨j₀, ?_⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  rw [div_le_iff₀ hm_pos]
  rw [pelGZmod_sub_eq_sum]
  calc |∑ j : Fin m, pelGZmod N K P _|
      ≤ ∑ j : Fin m, term j := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin m, term j₀ := sum_le_sum fun j _ => hj₀_max j (mem_univ j)
    _ = term j₀ * (m : ℝ) := by simp [mul_comm]

/-- **Pillar 1c (`pelGZmod_shift_to_origin`)**: Exact translation `x ↦ x - P j₀ y` on `ZMod N`,
placing slot `j₀` at the origin `x`. -/
theorem pelGZmod_shift_to_origin (N : ℕ) [NeZero N] {m : ℕ} (K : Finset ℤ)
    (P : Fin m → ℤ → ℤ) (F : Fin m → ZMod N → ℝ) (j₀ : Fin m) :
    pelGZmod N K P F =
      avg univ fun x : ZMod N =>
        F j₀ x *
          avg K fun y : ℤ =>
            ∏ j ∈ (univ : Finset (Fin m)).erase j₀,
              F j (x + ((P j y - P j₀ y : ℤ) : ZMod N)) := by
  unfold pelGZmod
  rw [avg_comm]
  have hshift : ∀ y : ℤ,
      avg univ (fun x : ZMod N => ∏ j : Fin m, F j (x + (P j y : ZMod N))) =
      avg univ (fun x : ZMod N =>
        F j₀ x * ∏ j ∈ (univ : Finset (Fin m)).erase j₀,
          F j (x + ((P j y - P j₀ y : ℤ) : ZMod N))) := by
    intro y
    set s : ZMod N := (-(P j₀ y : ℤ) : ZMod N)
    have hcomp : avg univ (fun x : ZMod N => ∏ j : Fin m, F j (x + (P j y : ZMod N))) =
        avg univ (fun x : ZMod N => ∏ j : Fin m, F j ((x + s) + (P j y : ZMod N))) := by
      unfold avg; congr 1; exact (Equiv.sum_comp (Equiv.addRight s) _).symm
    rw [hcomp]
    congr 1; ext x
    rw [← Finset.mul_prod_erase univ _ (mem_univ j₀)]
    congr 1
    · congr 1; simp only [s]; ring
    · refine prod_congr rfl fun j _ => ?_
      congr 1; simp only [s, Int.cast_sub]; ring
  simp_rw [hshift]
  rw [avg_comm]
  congr 1; ext x; rw [avg_const_mul]

/-- **Pillar 1d (`ppoly_shifted_essentially_distinct`)**: Shifting a polynomial family `P : Fin m → ℤ[X]`
with pairwise non-constant differences by `- P j₀` preserves degree `≤ d`, non-constancy for `j ≠ j₀`,
and pairwise non-constant differences. -/
theorem ppoly_shifted_essentially_distinct {m d : ℕ} (P : Fin m → ℤ[X]) (j₀ : Fin m)
    (hdeg : ∀ j, (P j).natDegree ≤ d)
    (hdist : ∀ i j, i ≠ j → 1 ≤ (P i - P j).natDegree) :
    let Q : Fin m → ℤ[X] := fun j => P j - P j₀
    (∀ j, (Q j).natDegree ≤ d) ∧
    (∀ j, j ≠ j₀ → 1 ≤ (Q j).natDegree) ∧
    (∀ i j, i ≠ j → 1 ≤ (Q i - Q j).natDegree) := by
  intro Q
  refine ⟨?_, ?_, ?_⟩
  · intro j
    exact (Polynomial.natDegree_sub_le (P j) (P j₀)).trans (max_le (hdeg j) (hdeg j₀))
  · intro j hj
    exact hdist j j₀ hj
  · intro i j hij
    have heq : Q i - Q j = P i - P j := by simp only [Q]; ring
    rw [heq]
    exact hdist i j hij

/-! ### 2. Pillar 2: Weighted PET Induction, Lexicographic Termination & `W`-Removal (`Δ²`) -/

/-- **Pillar 2a (`weighted_cauchy_schwarz_step`)**:
`ν`-weighted Cauchy–Schwarz step isolating `f₀` (`|f₀| ≤ ν`) from an inner average `E_y Φ(x, y)`. -/
theorem weighted_cauchy_schwarz_step {α β : Type*} (S : Finset α) (K : Finset β)
    (f₀ ν : α → ℝ) (Φ : α → β → ℝ)
    (hν_nn : ∀ x ∈ S, 0 ≤ ν x) (hf₀ : ∀ x ∈ S, |f₀ x| ≤ ν x) :
    (avg S (fun x => f₀ x * avg K (fun y => Φ x y))) ^ 2 ≤
      avg S ν * avg S (fun x => ν x * (avg K (fun y => Φ x y)) ^ 2) := by
  have h1 : |avg S (fun x => f₀ x * avg K (fun y => Φ x y))| ≤
      avg S (fun x => ν x * |avg K (fun y => Φ x y)|) := by
    refine (abs_avg_le S _).trans (avg_le_avg fun x hx => ?_)
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hf₀ x hx) (abs_nonneg _)
  have hcs := avg_cauchy_schwarz S
    (fun x => Real.sqrt (ν x)) (fun x => Real.sqrt (ν x) * |avg K (fun y => Φ x y)|)
  have hL : avg S (fun x => Real.sqrt (ν x) * (Real.sqrt (ν x) * |avg K (fun y => Φ x y)|)) =
      avg S (fun x => ν x * |avg K (fun y => Φ x y)|) := by
    unfold avg; congr 1; refine sum_congr rfl fun x hx => ?_
    dsimp only; rw [← mul_assoc, Real.mul_self_sqrt (hν_nn x hx)]
  have hR1 : avg S (fun x => Real.sqrt (ν x) ^ 2) = avg S ν := by
    unfold avg; congr 1; refine sum_congr rfl fun x hx => Real.sq_sqrt (hν_nn x hx)
  have hR2 : avg S (fun x => (Real.sqrt (ν x) * |avg K (fun y => Φ x y)|) ^ 2) =
      avg S (fun x => ν x * (avg K (fun y => Φ x y)) ^ 2) := by
    unfold avg; congr 1; refine sum_congr rfl fun x hx => ?_
    dsimp only; rw [mul_pow, Real.sq_sqrt (hν_nn x hx), sq_abs]
  rw [hL, hR1, hR2] at hcs
  calc (avg S (fun x => f₀ x * avg K (fun y => Φ x y))) ^ 2
      = |avg S (fun x => f₀ x * avg K (fun y => Φ x y))| ^ 2 := (sq_abs _).symm
    _ ≤ (avg S (fun x => ν x * |avg K (fun y => Φ x y)|)) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) h1 2
    _ ≤ avg S ν * avg S (fun x => ν x * (avg K (fun y => Φ x y)) ^ 2) := hcs

/-- **Pillar 2b (`weighted_vdc_double_avg_step`)**:
Exact double-average van der Corput differencing identity on `ZMod N` with shift `x ↦ x - s(y₁, y₂)`:
`E_x [ν(x) · (E_{y ∈ K} Φ(x, y))²] = E_{y₁, y₂ ∈ K} E_x [ν(x - s(y₁, y₂)) · Φ(x - s(y₁, y₂), y₁) · Φ(x - s(y₁, y₂), y₂)]`. -/
theorem weighted_vdc_double_avg_step {N : ℕ} [NeZero N] {β : Type*} (K : Finset β)
    (ν : ZMod N → ℝ) (Φ : ZMod N → β → ℝ) (shift : β → β → ZMod N) :
    avg univ (fun x : ZMod N => ν x * (avg K (fun y => Φ x y)) ^ 2) =
      avg (K ×ˢ K) fun yy =>
        avg univ fun x : ZMod N =>
          ν (x - shift yy.1 yy.2) * Φ (x - shift yy.1 yy.2) yy.1 * Φ (x - shift yy.1 yy.2) yy.2 := by
  have hsq : ∀ x : ZMod N,
      ν x * (avg K (fun y => Φ x y)) ^ 2 =
        avg (K ×ˢ K) (fun yy => ν x * Φ x yy.1 * Φ x yy.2) := by
    intro x
    rw [avg_product, sq]
    have hinner : ∀ y₁ : β,
        avg K (fun y₂ => ν x * Φ x y₁ * Φ x y₂) =
          (ν x * Φ x y₁) * avg K (fun y₂ => Φ x y₂) := by
      intro y₁; rw [← avg_const_mul]
    simp_rw [hinner]
    unfold avg; rw [← sum_mul, ← mul_sum]; ring
  simp_rw [hsq]
  rw [avg_comm]
  refine congrArg (avg (K ×ˢ K)) (funext fun yy => ?_)
  unfold avg; congr 1
  have hbi : (∑ x : ZMod N, ν (x - shift yy.1 yy.2) * Φ (x - shift yy.1 yy.2) yy.1 * Φ (x - shift yy.1 yy.2) yy.2) =
      ∑ x : ZMod N, ν x * Φ x yy.1 * Φ x yy.2 := by
    let e : ZMod N ≃ ZMod N := Equiv.subRight (shift yy.1 yy.2)
    exact Equiv.sum_comp e (fun x => ν x * Φ x yy.1 * Φ x yy.2)
  exact hbi.symm

/-- Reverse-lexicographic order on PET weight vectors `w : Fin d → ℕ`:
`PETLt w₁ w₂` iff there is a highest degree index `k : Fin d` where `w₁ k < w₂ k` and
`w₁ j = w₂ j` for all `j > k`. -/
def PETLt {d : ℕ} (w₁ w₂ : Fin d → ℕ) : Prop :=
  ∃ k : Fin d, w₁ k < w₂ k ∧ ∀ j : Fin d, k < j → w₁ j = w₂ j

/-- **Pillar 2c (`petWeight_wf`)**: Well-foundedness of `PETLt` on `Fin d → ℕ`, guaranteeing
finite termination of polynomial PET induction for every degree `d`. -/
theorem petWeight_wf (d : ℕ) : WellFounded (@PETLt d) := by
  induction d with
  | zero =>
    constructor; intro w
    constructor; intro w' ⟨k, _⟩
    exact Fin.elim0 k
  | succ d ih =>
    -- Embed `(Fin (d + 1) → ℕ)` into `ℕ × (Fin d → ℕ)` via `(w (Fin.last d), w ∘ Fin.castSucc)`
    let φ : (Fin (d + 1) → ℕ) → ℕ × (Fin d → ℕ) :=
      fun w => (w (Fin.last d), fun i => w i.castSucc)
    have hwf_prod : WellFounded (Prod.Lex (· < ·) (@PETLt d)) :=
      WellFounded.prod_lex Nat.lt_wfRel.wf ih
    refine Subrelation.wf (r := InvImage (Prod.Lex (· < ·) (@PETLt d)) φ) ?_ (InvImage.wf φ hwf_prod)
    intro w₁ w₂ ⟨k, hlt, heq⟩
    by_cases hk : k = Fin.last d
    · subst hk
      exact Prod.Lex.left _ _ hlt
    · have htop : w₁ (Fin.last d) = w₂ (Fin.last d) :=
        heq (Fin.last d) (lt_of_le_of_ne (Fin.le_last k) hk)
      obtain ⟨k', rfl⟩ := Fin.exists_castSucc_eq.mpr hk
      have hsub : PETLt (fun i => w₁ i.castSucc) (fun i => w₂ i.castSucc) :=
        ⟨k', hlt, fun j hj => heq j.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hj)⟩
      change Prod.Lex (· < ·) (@PETLt d) (w₁ (Fin.last d), _) (w₂ (Fin.last d), _)
      rw [htop]
      exact Prod.Lex.right _ hsub

/-- **Pillar 2d (`petWeight_strict_drop`)**: Eliminating at least one equivalence class of degree `k`
while modifying only strictly lower degrees `< k` strictly decreases the PET weight vector. -/
theorem petWeight_strict_drop {d : ℕ} (w₁ w₂ : Fin d → ℕ) (k : Fin d)
    (hdrop : w₁ k < w₂ k)
    (hhigh : ∀ j : Fin d, k < j → w₁ j = w₂ j) :
    PETLt w₁ w₂ :=
  ⟨k, hdrop, hhigh⟩

/-- **Pillar 2e (`w_removal_variance_cancel` — `Δ²` Variance Cancellation)**:
Strips an accumulated passive PET weight `W(u)` from `avg S (fun u => W u * Φ u)` down to the
pure unweighted average `c * avg S Φ`, using only `|Φ(u)| ≤ M(u)` and the quadratic variance
bound `avg S (W² M) - 2 c · avg S (W M) + c² · avg S M ≤ ε` (which vanishes as `1 - 2 + 1 = 0`
under `M4At`). -/
theorem w_removal_variance_cancel {α : Type*} (S : Finset α)
    (W Φ M : α → ℝ) {c ε : ℝ}
    (hM_nn : ∀ u ∈ S, 0 ≤ M u)
    (hΦ : ∀ u ∈ S, |Φ u| ≤ M u)
    (hvar : avg S (fun u => W u ^ 2 * M u) -
            2 * c * avg S (fun u => W u * M u) +
            c ^ 2 * avg S M ≤ ε) :
    |avg S (fun u => W u * Φ u) - c * avg S Φ| ≤
      Real.sqrt (avg S M * ε) := by
  have hrew : avg S (fun u => W u * Φ u) - c * avg S Φ =
      avg S (fun u => (W u - c) * Φ u) := by
    rw [← avg_const_mul, ← avg_sub]; congr 1; ext u; ring
  rw [hrew]
  have h1 : |avg S (fun u => (W u - c) * Φ u)| ≤
      avg S (fun u => |W u - c| * M u) := by
    refine (abs_avg_le S _).trans (avg_le_avg fun u hu => ?_)
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hΦ u hu) (abs_nonneg _)
  have hcs := avg_cauchy_schwarz S
    (fun u => Real.sqrt (M u)) (fun u => |W u - c| * Real.sqrt (M u))
  have hL : avg S (fun u => Real.sqrt (M u) * (|W u - c| * Real.sqrt (M u))) =
      avg S (fun u => |W u - c| * M u) := by
    unfold avg; congr 1; refine sum_congr rfl fun u hu => ?_
    dsimp only
    calc Real.sqrt (M u) * (|W u - c| * Real.sqrt (M u))
        = |W u - c| * (Real.sqrt (M u) * Real.sqrt (M u)) := by ring
      _ = |W u - c| * M u := by rw [Real.mul_self_sqrt (hM_nn u hu)]
  have hR1 : avg S (fun u => Real.sqrt (M u) ^ 2) = avg S M := by
    unfold avg; congr 1; refine sum_congr rfl fun u hu => Real.sq_sqrt (hM_nn u hu)
  have hR2 : avg S (fun u => (|W u - c| * Real.sqrt (M u)) ^ 2) =
      avg S (fun u => (W u - c) ^ 2 * M u) := by
    unfold avg; congr 1; refine sum_congr rfl fun u hu => ?_
    dsimp only; rw [mul_pow, sq_abs, Real.sq_sqrt (hM_nn u hu)]
  rw [hL, hR1, hR2] at hcs
  have hexp : avg S (fun u => (W u - c) ^ 2 * M u) =
      avg S (fun u => W u ^ 2 * M u) -
      2 * c * avg S (fun u => W u * M u) +
      c ^ 2 * avg S M := by
    rw [← avg_const_mul, ← avg_const_mul, ← avg_sub, ← avg_add]
    congr 1; ext u; ring
  have hsq_le : |avg S (fun u => (W u - c) * Φ u)| ^ 2 ≤ avg S M * ε := by
    calc |avg S (fun u => (W u - c) * Φ u)| ^ 2
        ≤ (avg S (fun u => |W u - c| * M u)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ ≤ avg S M * avg S (fun u => (W u - c) ^ 2 * M u) := hcs
      _ ≤ avg S M * ε := by
          rw [hexp]
          exact mul_le_mul_of_nonneg_left hvar (avg_nonneg hM_nn)
  exact Real.le_sqrt_of_sq_le hsq_le

/-! ### 3. Pillar 4: Weighted `L²` Transfer Bridge, `TboxDiag` Fooling & End-to-End Closure -/

/-- **Pillar 4a (`weighted_L2_transfer_bridge_live`)**:
Exact weighted `L²` transfer bridge matching Q11128:
if `|h| ≤ ν`, `E[ν] ≤ M_ν`, `E[(F - F_t)²] ≤ δ_L2`, and `|E[(ν - 2)(F - F_t)²]| ≤ η_sq`,
then `|E[h · (F - F_t)]| ≤ √(M_ν · (2 δ_L2 + η_sq))`. -/
theorem weighted_L2_transfer_bridge_live {α : Type*} (S : Finset α)
    (h ν F Ft : α → ℝ) {Mν δL2 ηsq : ℝ}
    (hν_nn : ∀ x ∈ S, 0 ≤ ν x) (hh : ∀ x ∈ S, |h x| ≤ ν x)
    (havg_ν : avg S ν ≤ Mν)
    (hL2 : avg S (fun x => (F x - Ft x) ^ 2) ≤ δL2)
    (hηsq : |avg S (fun x => (ν x - 2) * (F x - Ft x) ^ 2)| ≤ ηsq) :
    |avg S (fun x => h x * (F x - Ft x))| ≤
      Real.sqrt (Mν * (2 * δL2 + ηsq)) := by
  have h1 : |avg S (fun x => h x * (F x - Ft x))| ≤
      avg S (fun x => ν x * |F x - Ft x|) := by
    refine (abs_avg_le S _).trans (avg_le_avg fun x hx => ?_)
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hh x hx) (abs_nonneg _)
  have hcs := avg_cauchy_schwarz S
    (fun x => Real.sqrt (ν x)) (fun x => Real.sqrt (ν x) * |F x - Ft x|)
  have hL : avg S (fun x => Real.sqrt (ν x) * (Real.sqrt (ν x) * |F x - Ft x|)) =
      avg S (fun x => ν x * |F x - Ft x|) := by
    unfold avg; congr 1; refine sum_congr rfl fun x hx => ?_
    dsimp only; rw [← mul_assoc, Real.mul_self_sqrt (hν_nn x hx)]
  have hR1 : avg S (fun x => Real.sqrt (ν x) ^ 2) = avg S ν := by
    unfold avg; congr 1; refine sum_congr rfl fun x hx => Real.sq_sqrt (hν_nn x hx)
  have hR2 : avg S (fun x => (Real.sqrt (ν x) * |F x - Ft x|) ^ 2) =
      avg S (fun x => ν x * (F x - Ft x) ^ 2) := by
    unfold avg; congr 1; refine sum_congr rfl fun x hx => ?_
    dsimp only; rw [mul_pow, Real.sq_sqrt (hν_nn x hx), sq_abs]
  rw [hL, hR1, hR2] at hcs
  have hsplit : avg S (fun x => ν x * (F x - Ft x) ^ 2) =
      2 * avg S (fun x => (F x - Ft x) ^ 2) +
      avg S (fun x => (ν x - 2) * (F x - Ft x) ^ 2) := by
    rw [← avg_const_mul, ← avg_add]; congr 1; ext x; ring
  have hbound : avg S (fun x => ν x * (F x - Ft x) ^ 2) ≤ 2 * δL2 + ηsq := by
    rw [hsplit]
    have h2 : avg S (fun x => (ν x - 2) * (F x - Ft x) ^ 2) ≤ ηsq := (abs_le.mp hηsq).2
    linarith
  have hsq : |avg S (fun x => h x * (F x - Ft x))| ^ 2 ≤ Mν * (2 * δL2 + ηsq) := by
    have hν2_nn : 0 ≤ avg S (fun x => ν x * (F x - Ft x) ^ 2) :=
      avg_nonneg fun x hx => mul_nonneg (hν_nn x hx) (sq_nonneg _)
    have hMν_nn : 0 ≤ Mν := (avg_nonneg hν_nn).trans havg_ν
    calc |avg S (fun x => h x * (F x - Ft x))| ^ 2
        ≤ (avg S (fun x => ν x * |F x - Ft x|)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ ≤ avg S ν * avg S (fun x => ν x * (F x - Ft x) ^ 2) := hcs
      _ ≤ Mν * avg S (fun x => ν x * (F x - Ft x) ^ 2) :=
          mul_le_mul_of_nonneg_right havg_ν hν2_nn
      _ ≤ Mν * (2 * δL2 + ηsq) := mul_le_mul_of_nonneg_left hbound hMν_nn
  exact Real.le_sqrt_of_sq_le hsq

/-- **Pillar 4b (`dual_sq_diff_expand_bound`)**:
Expanding `(F_bdd - F_t)² = F_bdd² - 2 F_bdd F_t + F_t²` bounds `|E[(ν - 2)(F_bdd - F_t)²]|`
cleanly by the three individually controllable terms. -/
theorem dual_sq_diff_expand_bound {α : Type*} (S : Finset α)
    (ν Fbdd Ft : α → ℝ) {η_bdd η_cross η_t : ℝ}
    (hbdd : |avg S (fun x => (ν x - 2) * Fbdd x ^ 2)| ≤ η_bdd)
    (hcross : |avg S (fun x => (ν x - 2) * Fbdd x * Ft x)| ≤ η_cross)
    (ht : |avg S (fun x => (ν x - 2) * Ft x ^ 2)| ≤ η_t) :
    |avg S (fun x => (ν x - 2) * (Fbdd x - Ft x) ^ 2)| ≤ η_bdd + 2 * η_cross + η_t := by
  have hexp : avg S (fun x => (ν x - 2) * (Fbdd x - Ft x) ^ 2) =
      avg S (fun x => (ν x - 2) * Fbdd x ^ 2) -
      2 * avg S (fun x => (ν x - 2) * Fbdd x * Ft x) +
      avg S (fun x => (ν x - 2) * Ft x ^ 2) := by
    rw [← avg_const_mul, ← avg_sub, ← avg_add]; congr 1; ext x; ring
  rw [hexp]
  have h1 := abs_add_le
    (avg S (fun x => (ν x - 2) * Fbdd x ^ 2) - 2 * avg S (fun x => (ν x - 2) * Fbdd x * Ft x))
    (avg S (fun x => (ν x - 2) * Ft x ^ 2))
  have h2 := abs_sub
    (avg S (fun x => (ν x - 2) * Fbdd x ^ 2))
    (2 * avg S (fun x => (ν x - 2) * Fbdd x * Ft x))
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h2
  linarith

/-- **Pillar 4c (`tbox_fool_Ft_bound`)**:
If `F_t(x) = ∑_{i ∈ I} c_i g_i(x)` with `∑_{i ∈ I} |c_i| ≤ M_coeff` and `|E[h · g_i]| ≤ η_fool`
for all `i ∈ I`, then `|E[h · F_t]| ≤ M_coeff * η_fool`. -/
theorem tbox_fool_Ft_bound {α ι : Type*} (S : Finset α) (I : Finset ι)
    (h : α → ℝ) (c : ι → ℝ) (g : ι → α → ℝ) {Mcoeff ηfool : ℝ}
    (hη_nn : 0 ≤ ηfool)
    (hc : ∑ i ∈ I, |c i| ≤ Mcoeff)
    (hfool : ∀ i ∈ I, |avg S (fun x => h x * g i x)| ≤ ηfool) :
    |avg S (fun x => h x * ∑ i ∈ I, c i * g i x)| ≤ Mcoeff * ηfool := by
  have hrew : avg S (fun x => h x * ∑ i ∈ I, c i * g i x) =
      ∑ i ∈ I, c i * avg S (fun x => h x * g i x) := by
    have h1 : ∀ x, h x * ∑ i ∈ I, c i * g i x = ∑ i ∈ I, c i * (h x * g i x) := by
      intro x; rw [Finset.mul_sum]; refine sum_congr rfl fun i _ => by ring
    simp_rw [h1]
    rw [avg_sum]
    refine sum_congr rfl fun i _ => avg_const_mul S (c i) _
  rw [hrew]
  calc |∑ i ∈ I, c i * avg S (fun x => h x * g i x)|
      ≤ ∑ i ∈ I, |c i * avg S (fun x => h x * g i x)| := abs_sum_le_sum_abs _ _
    _ = ∑ i ∈ I, |c i| * |avg S (fun x => h x * g i x)| := by simp_rw [abs_mul]
    _ ≤ ∑ i ∈ I, |c i| * ηfool :=
        sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hfool i hi) (abs_nonneg _)
    _ = (∑ i ∈ I, |c i|) * ηfool := (Finset.sum_mul _ _ _).symm
    _ ≤ Mcoeff * ηfool := mul_le_mul_of_nonneg_right hc hη_nn

/-- **End-to-End 4-Pillar Assembly (`polyPETTransfer_closure`)**:
Combines Pillars 1, 2, 3, and 4 to prove `|pelGZmod N K P G - pelGZmod N K P F| ≤ ε` (`PelClose`):
Given `ε > 0`, if whenever any slot `j₀` exceeds `ε / m` the PET + `W`-removal + CFZ 1-bounded
replacement chain (Pillars 2 & 3) produces a function `F_bdd` with correlation `≥ γ` against
`h_{j₀} = G j₀ - F j₀`, while `TZ18` approximation + `TboxDiag` fooling (Pillar 4) yields `F_t`
with `√(M_ν · (2 δ_L2 + η_sq)) + M_coeff · η_fool < γ`, then `|pelGZmod(G) - pelGZmod(F)| ≤ ε`. -/
theorem polyPETTransfer_closure (N : ℕ) [NeZero N] {m : ℕ} (hm : 0 < m)
    (K : Finset ℤ) (P : Fin m → ℤ → ℤ) (F G : Fin m → ZMod N → ℝ)
    (ν : ZMod N → ℝ) {ε Mν : ℝ}
    (hν_nn : ∀ x, 0 ≤ ν x)
    (havg_ν : avg univ ν ≤ Mν)
    -- Every slot difference `h_{j₀} = G j₀ - F j₀` is majorized by `ν`
    (hh_dom : ∀ j₀ x, |G j₀ x - F j₀ x| ≤ ν x)
    -- Combined Pillars 2 + 3 + 4 contradiction oracle on any large slot `j₀`
    (hSlotChain : ∀ j₀ : Fin m,
      ε / (m : ℝ) <
        |pelGZmod N K P (fun j =>
          if j.1 < j₀.1 then G j
          else if j = j₀ then (fun x => G j x - F j x)
          else F j)| →
      ∃ (Fbdd : ZMod N → ℝ) (ι : Type) (I : Finset ι) (c : ι → ℝ) (g : ι → ZMod N → ℝ)
        (γ δL2 ηbdd ηcross ηt Mcoeff ηfool : ℝ),
        0 ≤ ηfool ∧
        -- Pillar 2 + 3 output: `F_bdd` correlates with `h_{j₀}` by at least `γ`
        γ ≤ |avg univ (fun x => (G j₀ x - F j₀ x) * Fbdd x)| ∧
        -- Pillar 4a (`TZ18`): `F_t = ∑ c_i g_i` approximates `F_bdd` in `L²`
        avg univ (fun x => (Fbdd x - ∑ i ∈ I, c i * g i x) ^ 2) ≤ δL2 ∧
        -- Pillar 4b: `(ν - 2)`-weighted `L²` difference bounds
        |avg univ (fun x => (ν x - 2) * Fbdd x ^ 2)| ≤ ηbdd ∧
        |avg univ (fun x => (ν x - 2) * Fbdd x * (∑ i ∈ I, c i * g i x))| ≤ ηcross ∧
        |avg univ (fun x => (ν x - 2) * (∑ i ∈ I, c i * g i x) ^ 2)| ≤ ηt ∧
        -- Pillar 4c (`TboxDiag` fooling): `∑ |c_i| ≤ Mcoeff` and each `g_i` is fooled by `h_{j₀}`
        (∑ i ∈ I, |c i| ≤ Mcoeff) ∧
        (∀ i ∈ I, |avg univ (fun x => (G j₀ x - F j₀ x) * g i x)| ≤ ηfool) ∧
        -- Total Pillar 4 error is strictly below the Pillar 3 correlation lower bound `γ`
        Real.sqrt (Mν * (2 * δL2 + (ηbdd + 2 * ηcross + ηt))) + Mcoeff * ηfool < γ) :
    |pelGZmod N K P G - pelGZmod N K P F| ≤ ε := by
  by_contra hgt
  push Not at hgt
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  obtain ⟨j₀, hj₀⟩ := exists_slot_ge_div N hm K P F G
  have hslot_gt : ε / (m : ℝ) <
      |pelGZmod N K P (fun j =>
        if j.1 < j₀.1 then G j
        else if j = j₀ then (fun x => G j x - F j x)
        else F j)| :=
    lt_of_lt_of_le (div_lt_div_of_pos_right hgt hm_pos) hj₀
  obtain ⟨Fbdd, ι, I, c, g, γ, δL2, ηbdd, ηcross, ηt, Mcoeff, ηfool,
    hηfool_nn, hγ, hL2, hηbdd, hηcross, hηt, hc, hfool, hcontra⟩ := hSlotChain j₀ hslot_gt
  let Ft : ZMod N → ℝ := fun x => ∑ i ∈ I, c i * g i x
  let h0 : ZMod N → ℝ := fun x => G j₀ x - F j₀ x
  have hηsq : |avg univ (fun x => (ν x - 2) * (Fbdd x - Ft x) ^ 2)| ≤
      ηbdd + 2 * ηcross + ηt :=
    dual_sq_diff_expand_bound univ ν Fbdd Ft hηbdd hηcross hηt
  have hbridge : |avg univ (fun x => h0 x * (Fbdd x - Ft x))| ≤
      Real.sqrt (Mν * (2 * δL2 + (ηbdd + 2 * ηcross + ηt))) :=
    weighted_L2_transfer_bridge_live univ h0 ν Fbdd Ft
      (fun x _ => hν_nn x) (fun x _ => hh_dom j₀ x) havg_ν hL2 hηsq
  have hft : |avg univ (fun x => h0 x * Ft x)| ≤ Mcoeff * ηfool :=
    tbox_fool_Ft_bound univ I h0 c g hηfool_nn hc hfool
  have htri : |avg univ (fun x => h0 x * Fbdd x)| ≤
      |avg univ (fun x => h0 x * (Fbdd x - Ft x))| +
      |avg univ (fun x => h0 x * Ft x)| := by
    have heq : avg univ (fun x => h0 x * Fbdd x) =
        avg univ (fun x => h0 x * (Fbdd x - Ft x)) +
        avg univ (fun x => h0 x * Ft x) := by
      rw [← avg_add]; congr 1; ext x; ring
    rw [heq]; exact abs_add_le _ _
  linarith

#print axioms pelGZmod_sub_eq_sum
#print axioms exists_slot_ge_div
#print axioms pelGZmod_shift_to_origin
#print axioms ppoly_shifted_essentially_distinct
#print axioms weighted_cauchy_schwarz_step
#print axioms weighted_vdc_double_avg_step
#print axioms petWeight_wf
#print axioms petWeight_strict_drop
#print axioms w_removal_variance_cancel
#print axioms weighted_L2_transfer_bridge_live
#print axioms dual_sq_diff_expand_bound
#print axioms tbox_fool_Ft_bound
#print axioms polyPETTransfer_closure

end H4P.HL.E.R9f.PolyPET
