import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Pillar 3: Box-Norm GCS, Exact `2D`-Hypercube Identity, and Iterated CFZ 1-Bounded Replacement

Self-contained Lean 4 / Mathlib formalization of Pillar 3 for closing `PolyPETTransfer`:
1. Multi-progression box inner products `boxInner`, `boxPow`, `boxDualGen`, `dual` on `ZMod N`,
   Gowers–Cauchy–Schwarz (`boxInner_gcs`), and hypercube XOR vertex symmetry (`boxInner_xor_vertex`).
2. **Exact `2D`-Hypercube Identity (`avg_mul_boxDualGen_sq_eq_boxInner_double`)**:
   `E_x [w(x) · (boxDualGen a S F x)²] = boxInner (a ⊕ a) (S ⊕ S) (doubleCube w F)`
   and its immediate GCS corollary (`abs_avg_mul_boxDualGen_sq_le`), eliminating clearing denominators
   for `|E[(μ_w - 1) · Ψ²]|`.
3. **Uniform-`T` CFZ One-Step 1-Bounded Replacement** (`cfz_one_step_replace`,
   `cfz_avg_one_step_replace`) using `clamp_T(Ψ)/T` with explicit `δ³ / (8 M_ν^{3/2} C_4^{1/2})`
   main term and `δ η_2 / (4 M_ν^{1/2} C_4^{1/2})` error term.
4. **Iterated `2^D - 1`-Step CFZ 1-Bounded Replacement** (`cfz_iterated_1bdd_replacement`):
   replaces all `2^D - 1` non-origin vertices of an averaged `D`-box norm `E_a boxPow_{D, a}(h)`
   with 1-bounded functions `|B a ω x| ≤ 1`, yielding a 1-bounded averaged box dual `F_bdd`
   with explicit iterated lower bound `cfzIter K0 K1 η_2 (2^D - 1) δ ≤ E_x[h(x) · F_bdd(x)]`.

Zero `sorry`, zero custom `axiom`, zero `native_decide`.
-/

open Finset Real

namespace H4P.HL.E.R9f.CFZBox

/-! ### 1. Finite Averages and Basic Inequalities -/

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

theorem avg_const {α : Type*} {S : Finset α} (hS : S.Nonempty) (c : ℝ) :
    avg S (fun _ => c) = c := by
  unfold avg
  rw [sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hS.card_pos.ne'),
    one_mul]

theorem avg_const_le_one {α : Type*} (S : Finset α) : avg S (fun _ => (1 : ℝ)) ≤ 1 := by
  unfold avg
  rw [sum_const, nsmul_eq_mul, mul_one]
  by_cases h : S.card = 0
  · simp [h]
  · rw [inv_mul_cancel₀ (Nat.cast_ne_zero.mpr h)]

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

theorem avg_cauchy_schwarz {α : Type*} (S : Finset α) (f g : α → ℝ) :
    (avg S (fun x => f x * g x)) ^ 2 ≤ avg S (fun x => f x ^ 2) * avg S (fun x => g x ^ 2) := by
  unfold avg
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S f g
  calc ((S.card : ℝ)⁻¹ * ∑ x ∈ S, f x * g x) ^ 2
      = ((S.card : ℝ)⁻¹ ^ 2) * (∑ x ∈ S, f x * g x) ^ 2 := by ring
    _ ≤ ((S.card : ℝ)⁻¹ ^ 2) * ((∑ x ∈ S, f x ^ 2) * (∑ x ∈ S, g x ^ 2)) :=
        mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
    _ = ((S.card : ℝ)⁻¹ * ∑ x ∈ S, f x ^ 2) * ((S.card : ℝ)⁻¹ * ∑ x ∈ S, g x ^ 2) := by ring

theorem avg_sq_ge_sq_avg {α : Type*} (S : Finset α) (f : α → ℝ) :
    (avg S f) ^ 2 ≤ avg S (fun x => f x ^ 2) := by
  have hcs := avg_cauchy_schwarz S (fun _ => (1 : ℝ)) f
  have h1 : avg S (fun x => (1 : ℝ) * f x) = avg S f := by simp
  have h2 : avg S (fun _ => (1 : ℝ) ^ 2) ≤ 1 := by simpa using avg_const_le_one S
  rw [h1] at hcs
  calc (avg S f) ^ 2 ≤ avg S (fun _ => (1 : ℝ) ^ 2) * avg S (fun x => f x ^ 2) := hcs
    _ ≤ 1 * avg S (fun x => f x ^ 2) :=
        mul_le_mul_of_nonneg_right h2 (avg_nonneg fun _ _ => sq_nonneg _)
    _ = avg S (fun x => f x ^ 2) := one_mul _

theorem abs_prod_le_one {ι : Type*} (s : Finset ι) {f : ι → ℝ} (hf : ∀ i ∈ s, |f i| ≤ 1) :
    |∏ i ∈ s, f i| ≤ 1 := by
  rw [abs_prod]
  exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) hf

/-! ### 2. Multi-Progression Box Inner Products & Duals on `ZMod N` -/

/-- `x + ∑_i a_i * (if ω i then p_i.2 else p_i.1)` in `ZMod N`. -/
def boxPt {N m : ℕ} (a : Fin m → ℤ) (x : ZMod N) (p : Fin m → ℤ × ℤ) (ω : Fin m → Bool) :
    ZMod N :=
  x + ((∑ i, a i * (if ω i then (p i).2 else (p i).1) : ℤ) : ZMod N)

/-- `x + ∑_i (if ω i then h_i else 0)` in `ZMod N`. -/
def cubePt {N m : ℕ} (x : ZMod N) (h : Fin m → ℤ) (ω : Fin m → Bool) : ZMod N :=
  x + ((∑ i, if ω i then h i else 0 : ℤ) : ZMod N)

/-- Difference average over `p ∈ ∏_i (S_i × S_i)` of `Φ(i ↦ a_i (p_i.1 - p_i.2))`. -/
noncomputable def diffAvg {m : ℕ} (a : Fin m → ℤ) (S : Fin m → Finset ℤ)
    (Φ : (Fin m → ℤ) → ℝ) : ℝ :=
  avg (Fintype.piFinset fun i => S i ×ˢ S i) fun p =>
    Φ (fun i => a i * ((p i).1 - (p i).2))

/-- Generalized multi-function box dual at vertex `0 = (fun _ => false)`. -/
noncomputable def boxDualGen {N m : ℕ} (a : Fin m → ℤ) (S : Fin m → Finset ℤ)
    (F : (Fin m → Bool) → ZMod N → ℝ) (x : ZMod N) : ℝ :=
  diffAvg a S fun h =>
    ∏ ω ∈ (univ : Finset (Fin m → Bool)).erase (fun _ => false), F ω (cubePt x h ω)

/-- Single-function box dual `dual a S f = boxDualGen a S (fun _ => f)`. -/
noncomputable def dual {N m : ℕ} (a : Fin m → ℤ) (S : Fin m → Finset ℤ)
    (f : ZMod N → ℝ) (x : ZMod N) : ℝ :=
  boxDualGen a S (fun _ => f) x

/-- Multi-progression box inner product on `ZMod N`. -/
noncomputable def boxInner {N m : ℕ} [NeZero N] (a : Fin m → ℤ) (S : Fin m → Finset ℤ)
    (F : (Fin m → Bool) → ZMod N → ℝ) : ℝ :=
  avg univ fun x =>
    avg (Fintype.piFinset fun i => S i ×ˢ S i) fun p =>
      ∏ ω : Fin m → Bool, F ω (boxPt a x p ω)

/-- `2^m`-th power of the box norm: `boxInner a S (fun _ => f)`. -/
noncomputable def boxPow {N m : ℕ} [NeZero N] (a : Fin m → ℤ) (S : Fin m → Finset ℤ)
    (f : ZMod N → ℝ) : ℝ :=
  boxInner a S (fun _ => f)

/-- Pairing `f₀` with `boxDualGen a S F` equals `boxInner a S (Function.update F 0 f₀)`. -/
theorem avg_mul_boxDualGen_eq_boxInner {N m : ℕ} [NeZero N] (a : Fin m → ℤ) (S : Fin m → Finset ℤ)
    (f₀ : ZMod N → ℝ) (F : (Fin m → Bool) → ZMod N → ℝ) :
    avg univ (fun x => f₀ x * boxDualGen a S F x) =
      boxInner a S (Function.update F (fun _ => false) f₀) := by
  unfold boxDualGen diffAvg boxInner
  set P := Fintype.piFinset fun i : Fin m => S i ×ˢ S i
  have h1 : avg univ (fun x => f₀ x * avg P (fun p =>
      ∏ ω ∈ (univ : Finset (Fin m → Bool)).erase (fun _ => false),
        F ω (cubePt x (fun i => a i * ((p i).1 - (p i).2)) ω))) =
      avg P (fun p => avg univ (fun x =>
        f₀ x * ∏ ω ∈ (univ : Finset (Fin m → Bool)).erase (fun _ => false),
          F ω (cubePt x (fun i => a i * ((p i).1 - (p i).2)) ω))) := by
    rw [← avg_comm]; congr 1; ext x; rw [avg_const_mul]
  rw [h1]
  have hswap : ∀ G : (Fin m → ℤ × ℤ) → ℝ,
      avg P G = avg P (fun p => G (fun i => ((p i).2, (p i).1))) := by
    intro G; unfold avg; congr 1
    let sw : (Fin m → ℤ × ℤ) ≃ (Fin m → ℤ × ℤ) :=
      { toFun := fun p i => ((p i).2, (p i).1)
        invFun := fun p i => ((p i).2, (p i).1)
        left_inv := fun p => by ext i <;> rfl
        right_inv := fun p => by ext i <;> rfl }
    refine Finset.sum_bij (fun p _ => sw p) ?_ (fun _ _ _ _ h => sw.injective h) ?_ (fun _ _ => rfl)
    · intro p hp; simp only [P, Fintype.mem_piFinset, mem_product] at hp ⊢
      exact fun i => ⟨(hp i).2, (hp i).1⟩
    · intro p hp; refine ⟨sw p, ?_, sw.apply_symm_apply p⟩
      simp only [P, Fintype.mem_piFinset, mem_product] at hp ⊢
      exact fun i => ⟨(hp i).2, (hp i).1⟩
  rw [hswap, avg_comm (S := univ) (T := P)]
  congr 1; ext p
  set s₀ : ZMod N := ((∑ i : Fin m, a i * (p i).1 : ℤ) : ZMod N)
  have htrans : avg univ (fun x : ZMod N =>
        f₀ x * ∏ ω ∈ (univ : Finset (Fin m → Bool)).erase (fun _ => false),
          F ω (cubePt x (fun i => a i * ((p i).2 - (p i).1)) ω)) =
      avg univ (fun x : ZMod N =>
        f₀ (x + s₀) * ∏ ω ∈ (univ : Finset (Fin m → Bool)).erase (fun _ => false),
          F ω (cubePt (x + s₀) (fun i => a i * ((p i).2 - (p i).1)) ω)) := by
    unfold avg; congr 1; exact (Equiv.sum_comp (Equiv.addRight s₀) _).symm
  rw [htrans]
  congr 1; ext x
  have hpt0 : x + s₀ = boxPt a x p (fun _ => false) := by unfold boxPt; simp [s₀]
  have hpt : ∀ ω : Fin m → Bool,
      cubePt (x + s₀) (fun i => a i * ((p i).2 - (p i).1)) ω = boxPt a x p ω := by
    intro ω; unfold cubePt boxPt; rw [add_assoc]; congr 1
    simp only [s₀, ← Int.cast_add, ← Finset.sum_add_distrib]; congr 1
    refine sum_congr rfl fun i _ => ?_
    cases ω i
    · simp
    · simp; ring
  rw [← Finset.mul_prod_erase univ _ (mem_univ (fun _ : Fin m => false))]
  simp only [Function.update_self]; rw [hpt0]; congr 1
  refine prod_congr rfl fun ω hω => ?_
  rw [Function.update_of_ne (mem_erase.mp hω).1, ← hpt0, hpt ω]

/-- **Hypercube XOR Vertex Symmetry (`boxInner_xor_vertex`)**:
For any vertex `ω₀ : Fin m → Bool`, flipping coordinates where `ω₀ i = true` moves `ω₀`
to the origin `0 = (fun _ => false)` without changing `boxInner`. -/
theorem boxInner_xor_vertex {N m : ℕ} [NeZero N] (a : Fin m → ℤ) (S : Fin m → Finset ℤ)
    (F : (Fin m → Bool) → ZMod N → ℝ) (ω₀ : Fin m → Bool) :
    boxInner a S F = boxInner a S (fun ω => F (fun i => xor (ω i) (ω₀ i))) := by
  unfold boxInner
  refine congrArg (avg univ) (funext fun x => ?_)
  set P := Fintype.piFinset fun i : Fin m => S i ×ˢ S i
  let sw : (Fin m → ℤ × ℤ) ≃ (Fin m → ℤ × ℤ) :=
    { toFun := fun p i => if ω₀ i then ((p i).2, (p i).1) else p i
      invFun := fun p i => if ω₀ i then ((p i).2, (p i).1) else p i
      left_inv := fun p => by funext i; cases h : ω₀ i <;> simp [h]
      right_inv := fun p => by funext i; cases h : ω₀ i <;> simp [h] }
  have hmem : ∀ p, p ∈ P ↔ sw p ∈ P := by
    intro p; simp only [P, Fintype.mem_piFinset, mem_product, sw, Equiv.coe_fn_mk]
    constructor <;> intro h i
    · cases h0 : ω₀ i <;> simp [(h i).1, (h i).2]
    · have hi := h i; cases h0 : ω₀ i
      · simp [h0] at hi; exact hi
      · simp [h0] at hi; exact ⟨hi.2, hi.1⟩
  unfold avg; congr 1
  refine Finset.sum_bij (fun p _ => sw p) (fun p hp => (hmem p).mp hp)
    (fun _ _ _ _ h => sw.injective h)
    (fun q hq => ⟨sw.symm q, (hmem _).mpr (by rw [sw.apply_symm_apply]; exact hq), sw.apply_symm_apply q⟩)
    (fun p _ => ?_)
  let eB : (Fin m → Bool) ≃ (Fin m → Bool) :=
    { toFun := fun ω i => xor (ω i) (ω₀ i)
      invFun := fun ω i => xor (ω i) (ω₀ i)
      left_inv := fun ω => by funext i; dsimp; cases ω i <;> cases ω₀ i <;> rfl
      right_inv := fun ω => by funext i; dsimp; cases ω i <;> cases ω₀ i <;> rfl }
  rw [← Equiv.prod_comp eB]
  refine prod_congr rfl fun ω _ => ?_
  dsimp only [eB, Equiv.coe_fn_mk]
  congr 1
  unfold boxPt; congr 2
  refine sum_congr rfl fun i _ => ?_
  cases h1 : ω i <;> cases h2 : ω₀ i <;> simp [sw, h1, h2]

/-! ### 3. Gowers–Cauchy–Schwarz for `boxInner` -/

theorem boxInner_succ_split {N m : ℕ} [NeZero N]
    (a : Fin (m + 1) → ℤ) (S : Fin (m + 1) → Finset ℤ)
    (F : (Fin (m + 1) → Bool) → ZMod N → ℝ) :
    let a' : Fin m → ℤ := fun i => a i.succ
    let S' : Fin m → Finset ℤ := fun i => S i.succ
    let P' := Fintype.piFinset fun i : Fin m => S' i ×ˢ S' i
    boxInner a S F =
      avg univ (fun x : ZMod N =>
        avg P' (fun p' =>
          (avg (S 0) fun s =>
            ∏ ω' : Fin m → Bool,
              F (Fin.cons false ω') (boxPt a' (x + ((a 0 * s : ℤ) : ZMod N)) p' ω')) *
          (avg (S 0) fun t =>
            ∏ ω' : Fin m → Bool,
              F (Fin.cons true ω') (boxPt a' (x + ((a 0 * t : ℤ) : ZMod N)) p' ω')))) := by
  intro a' S' P'
  unfold boxInner
  refine congrArg (avg univ) (funext fun x => ?_)
  let e : (Fin (m + 1) → ℤ × ℤ) ≃ (ℤ × ℤ) × (Fin m → ℤ × ℤ) :=
    { toFun := fun p => (p 0, fun i => p i.succ)
      invFun := fun q => Fin.cons q.1 q.2
      left_inv := fun p => by funext i; refine Fin.cases rfl (fun j => rfl) i
      right_inv := fun ⟨q0, q'⟩ => by ext <;> simp }
  have he_mem : ∀ p, p ∈ Fintype.piFinset (fun i : Fin (m + 1) => S i ×ˢ S i) ↔
      e p ∈ (S 0 ×ˢ S 0) ×ˢ P' := by
    intro p
    simp only [Fintype.mem_piFinset, mem_product, e, Equiv.coe_fn_mk, P', S']
    constructor
    · intro h; exact ⟨h 0, fun i => h i.succ⟩
    · intro ⟨h0, h'⟩ i; exact Fin.cases h0 h' i
  have hbij : avg (Fintype.piFinset fun i : Fin (m + 1) => S i ×ˢ S i)
      (fun p => ∏ ω : Fin (m + 1) → Bool, F ω (boxPt a x p ω)) =
      avg ((S 0 ×ˢ S 0) ×ˢ P')
        (fun q => ∏ ω : Fin (m + 1) → Bool, F ω (boxPt a x (e.symm q) ω)) := by
    unfold avg
    have hcard : (Fintype.piFinset fun i : Fin (m + 1) => S i ×ˢ S i).card =
        ((S 0 ×ˢ S 0) ×ˢ P').card :=
      Finset.card_bij (fun p _ => e p) (fun p hp => (he_mem p).mp hp)
        (fun _ _ _ _ h => e.injective h)
        (fun q hq => ⟨e.symm q, (he_mem _).mpr (by simpa using hq), e.apply_symm_apply q⟩)
    rw [hcard]; congr 1
    refine Finset.sum_bij (fun p _ => e p) (fun p hp => (he_mem p).mp hp)
      (fun _ _ _ _ h => e.injective h)
      (fun q hq => ⟨e.symm q, (he_mem _).mpr (by simpa using hq), e.apply_symm_apply q⟩)
      (fun p _ => by simp)
  rw [hbij, avg_product, avg_comm]
  congr 1; ext p'
  rw [avg_product]
  have hsplit : ∀ s t : ℤ,
      ∏ ω : Fin (m + 1) → Bool, F ω (boxPt a x (Fin.cons (s, t) p') ω) =
        (∏ ω' : Fin m → Bool,
          F (Fin.cons false ω') (boxPt a' (x + ((a 0 * s : ℤ) : ZMod N)) p' ω')) *
        (∏ ω' : Fin m → Bool,
          F (Fin.cons true ω') (boxPt a' (x + ((a 0 * t : ℤ) : ZMod N)) p' ω')) := by
    intro s t
    let eB : (Fin (m + 1) → Bool) ≃ Bool × (Fin m → Bool) :=
      { toFun := fun ω => (ω 0, fun i => ω i.succ)
        invFun := fun bω => Fin.cons bω.1 bω.2
        left_inv := fun ω => by ext i; refine Fin.cases rfl (fun j => rfl) i
        right_inv := fun ⟨b, ω'⟩ => by ext <;> simp }
    rw [← Equiv.prod_comp eB.symm, Fintype.prod_prod_type, Fintype.prod_bool, mul_comm]
    congr 1
    · refine prod_congr rfl fun ω' _ => ?_
      congr 1
      simp only [eB, Equiv.coe_fn_symm_mk, boxPt, Fin.sum_univ_succ, Fin.cons_zero,
        Fin.cons_succ, Bool.false_eq_true, ↓reduceIte, Int.cast_add, a']
      ring
    · refine prod_congr rfl fun ω' _ => ?_
      congr 1
      simp only [eB, Equiv.coe_fn_symm_mk, boxPt, Fin.sum_univ_succ, Fin.cons_zero,
        Fin.cons_succ, ↓reduceIte, Int.cast_add, a']
      ring
  have h1 : avg (S 0) (fun s => avg (S 0) (fun t =>
      ∏ ω : Fin (m + 1) → Bool, F ω (boxPt a x (e.symm ((s, t), p')) ω))) =
      avg (S 0) (fun s =>
        (∏ ω' : Fin m → Bool,
          F (Fin.cons false ω') (boxPt a' (x + ((a 0 * s : ℤ) : ZMod N)) p' ω')) *
        (avg (S 0) fun t =>
          ∏ ω' : Fin m → Bool,
            F (Fin.cons true ω') (boxPt a' (x + ((a 0 * t : ℤ) : ZMod N)) p' ω'))) := by
    congr 1; ext s
    simp only [e, Equiv.coe_fn_symm_mk, hsplit s]
    exact avg_const_mul _ _ _
  rw [h1]; unfold avg; rw [← sum_mul]; ring

theorem boxPow_nonneg {N m : ℕ} [NeZero N] (hm : 1 ≤ m)
    (a : Fin m → ℤ) (S : Fin m → Finset ℤ) (f : ZMod N → ℝ) :
    0 ≤ boxPow a S f := by
  cases m with
  | zero => omega
  | succ m' =>
    unfold boxPow
    rw [boxInner_succ_split]
    exact avg_nonneg fun x _ => avg_nonneg fun p' _ => mul_self_nonneg _

theorem boxInner_succ_sq_le {N m : ℕ} [NeZero N]
    (a : Fin (m + 1) → ℤ) (S : Fin (m + 1) → Finset ℤ)
    (F : (Fin (m + 1) → Bool) → ZMod N → ℝ) :
    let F₀ : (Fin (m + 1) → Bool) → ZMod N → ℝ := fun ω => F (Fin.cons false (fun i => ω i.succ))
    let F₁ : (Fin (m + 1) → Bool) → ZMod N → ℝ := fun ω => F (Fin.cons true (fun i => ω i.succ))
    (boxInner a S F) ^ 2 ≤ boxInner a S F₀ * boxInner a S F₁ := by
  intro F₀ F₁
  rw [boxInner_succ_split a S F, boxInner_succ_split a S F₀, boxInner_succ_split a S F₁]
  have hF0_eq : ∀ (b : Bool) (ω' : Fin m → Bool), F₀ (Fin.cons b ω') = F (Fin.cons false ω') :=
    fun _ _ => rfl
  have hF1_eq : ∀ (b : Bool) (ω' : Fin m → Bool), F₁ (Fin.cons b ω') = F (Fin.cons true ω') :=
    fun _ _ => rfl
  simp_rw [hF0_eq, hF1_eq]
  set a' : Fin m → ℤ := fun i => a i.succ
  set S' : Fin m → Finset ℤ := fun i => S i.succ
  set P' := Fintype.piFinset fun i : Fin m => S' i ×ˢ S' i
  let u : ZMod N × (Fin m → ℤ × ℤ) → ℝ := fun xp =>
    avg (S 0) fun s =>
      ∏ ω' : Fin m → Bool, F (Fin.cons false ω') (boxPt a' (xp.1 + ((a 0 * s : ℤ) : ZMod N)) xp.2 ω')
  let v : ZMod N × (Fin m → ℤ × ℤ) → ℝ := fun xp =>
    avg (S 0) fun t =>
      ∏ ω' : Fin m → Bool, F (Fin.cons true ω') (boxPt a' (xp.1 + ((a 0 * t : ℤ) : ZMod N)) xp.2 ω')
  have hcs := avg_cauchy_schwarz ((univ : Finset (ZMod N)) ×ˢ P') u v
  rw [avg_product, avg_product, avg_product] at hcs
  simp_rw [sq] at hcs ⊢
  exact hcs

theorem boxInner_equiv {N m : ℕ} [NeZero N] (e : Fin m ≃ Fin m)
    (a : Fin m → ℤ) (S : Fin m → Finset ℤ)
    (F : (Fin m → Bool) → ZMod N → ℝ) :
    boxInner (a ∘ e) (S ∘ e) (fun ω => F (ω ∘ e.symm)) = boxInner a S F := by
  unfold boxInner
  refine congrArg (avg univ) (funext fun x => ?_)
  let ep : (Fin m → ℤ × ℤ) ≃ (Fin m → ℤ × ℤ) := Equiv.arrowCongr e (Equiv.refl _)
  have hmem : ∀ p, p ∈ Fintype.piFinset (fun i : Fin m => (S ∘ e) i ×ˢ (S ∘ e) i) ↔
      ep p ∈ Fintype.piFinset (fun i : Fin m => S i ×ˢ S i) := by
    intro p
    simp only [Fintype.mem_piFinset, ep, Equiv.arrowCongr_apply, Equiv.refl_apply, Function.comp_apply]
    constructor
    · intro h i; simpa using h (e.symm i)
    · intro h i; simpa using h (e i)
  unfold avg
  have hcard : (Fintype.piFinset fun i : Fin m => (S ∘ e) i ×ˢ (S ∘ e) i).card =
      (Fintype.piFinset fun i : Fin m => S i ×ˢ S i).card :=
    Finset.card_bij (fun p _ => ep p) (fun p hp => (hmem p).mp hp)
      (fun _ _ _ _ h => ep.injective h)
      (fun q hq => ⟨ep.symm q, (hmem _).mpr (by simpa using hq), ep.apply_symm_apply q⟩)
  rw [hcard]; congr 1
  refine Finset.sum_bij (fun p _ => ep p) (fun p hp => (hmem p).mp hp)
    (fun _ _ _ _ h => ep.injective h)
    (fun q hq => ⟨ep.symm q, (hmem _).mpr (by simpa using hq), ep.apply_symm_apply q⟩)
    (fun p _ => ?_)
  let eB : (Fin m → Bool) ≃ (Fin m → Bool) := Equiv.arrowCongr e (Equiv.refl _)
  rw [← Equiv.prod_comp eB.symm]
  refine prod_congr rfl fun ω _ => ?_
  have hω : (eB.symm ω) ∘ e.symm = ω := by ext i; simp [eB]
  dsimp only
  rw [hω]; congr 1; unfold boxPt; congr 2
  rw [← Equiv.sum_comp e.symm]
  refine sum_congr rfl fun i _ => ?_
  simp [ep, eB]

theorem boxInner_gcs_aux {N m : ℕ} [NeZero N]
    (a : Fin m → ℤ) (S : Fin m → Finset ℤ) :
    ∀ (k : ℕ) (_hk : k ≤ m) (F : (Fin m → Bool) → ZMod N → ℝ),
      (∀ ω₁ ω₂ : Fin m → Bool, (∀ i : Fin m, i.1 < k → ω₁ i = ω₂ i) → F ω₁ = F ω₂) →
      |boxInner a S F| ^ (2 ^ k) ≤
        ∏ ω : Fin k → Bool,
          |boxPow a S (F (fun i => if h : i.1 < k then ω ⟨i.1, h⟩ else false))| := by
  intro k
  induction k with
  | zero =>
    intro _ F hF
    simp only [pow_zero, pow_one, Finset.univ_unique, Finset.prod_singleton]
    unfold boxPow
    refine le_of_eq (congrArg (fun G => |boxInner a S G|) ?_)
    ext ω x
    exact congrFun (hF ω _ (fun _ hi => absurd hi (Nat.not_lt_zero _))) x
  | succ k ih =>
    intro hk F hF
    have hkm : k < m := hk
    let e : Fin m ≃ Fin m := Equiv.swap ⟨0, by omega⟩ ⟨k, hkm⟩
    let j0 : Fin m := ⟨k, hkm⟩
    let F₀ : (Fin m → Bool) → ZMod N → ℝ := fun ω => F (Function.update ω j0 false)
    let F₁ : (Fin m → Bool) → ZMod N → ℝ := fun ω => F (Function.update ω j0 true)
    have hsq : (boxInner a S F) ^ 2 ≤ boxInner a S F₀ * boxInner a S F₁ := by
      cases m with
      | zero => omega
      | succ m' =>
        have hswap := boxInner_equiv e a S F
        have hswap0 := boxInner_equiv e a S F₀
        have hswap1 := boxInner_equiv e a S F₁
        rw [← hswap, ← hswap0, ← hswap1]
        have hcs := boxInner_succ_sq_le (a ∘ e) (S ∘ e) (fun ω => F (ω ∘ e.symm))
        refine hcs.trans_eq ?_
        congr 1
        · congr 1; ext ω x
          have harg : (Fin.cons false (fun i : Fin m' => ω i.succ)) ∘ e.symm =
              Function.update (ω ∘ e.symm) j0 false := by
            ext i
            by_cases hi : i = j0
            · subst hi; have he0 : e.symm j0 = 0 := by simp [e, j0]
              simp [he0]
            · have hene : e.symm i ≠ 0 := by
                intro h; have : i = e 0 := by rw [← h, Equiv.apply_symm_apply]
                exact hi (by simpa [e, j0] using this)
              obtain ⟨j, hj⟩ := Fin.eq_succ_of_ne_zero hene
              simp [Function.update_of_ne hi, hj]
          simp [F₀, harg]
        · congr 1; ext ω x
          have harg : (Fin.cons true (fun i : Fin m' => ω i.succ)) ∘ e.symm =
              Function.update (ω ∘ e.symm) j0 true := by
            ext i
            by_cases hi : i = j0
            · subst hi; have he0 : e.symm j0 = 0 := by simp [e, j0]
              simp [he0]
            · have hene : e.symm i ≠ 0 := by
                intro h; have : i = e 0 := by rw [← h, Equiv.apply_symm_apply]
                exact hi (by simpa [e, j0] using this)
              obtain ⟨j, hj⟩ := Fin.eq_succ_of_ne_zero hene
              simp [Function.update_of_ne hi, hj]
          simp [F₁, harg]
    have hF₀ : ∀ ω₁ ω₂ : Fin m → Bool, (∀ i : Fin m, i.1 < k → ω₁ i = ω₂ i) → F₀ ω₁ = F₀ ω₂ := by
      intro ω₁ ω₂ h; refine hF _ _ fun i hi => ?_
      by_cases hij : i = j0
      · subst hij; simp
      · have hilt : i.1 < k := by have : i.1 ≠ k := fun h' => hij (Fin.ext h'); omega
        simp [Function.update_of_ne hij, h i hilt]
    have hF₁ : ∀ ω₁ ω₂ : Fin m → Bool, (∀ i : Fin m, i.1 < k → ω₁ i = ω₂ i) → F₁ ω₁ = F₁ ω₂ := by
      intro ω₁ ω₂ h; refine hF _ _ fun i hi => ?_
      by_cases hij : i = j0
      · subst hij; simp
      · have hilt : i.1 < k := by have : i.1 ≠ k := fun h' => hij (Fin.ext h'); omega
        simp [Function.update_of_ne hij, h i hilt]
    have ih0 := ih (Nat.le_of_succ_le hk) F₀ hF₀
    have ih1 := ih (Nat.le_of_succ_le hk) F₁ hF₁
    have hstep : |boxInner a S F| ^ (2 ^ (k + 1)) ≤
        |boxInner a S F₀| ^ (2 ^ k) * |boxInner a S F₁| ^ (2 ^ k) := by
      have habs : |boxInner a S F| ^ 2 ≤ |boxInner a S F₀| * |boxInner a S F₁| := by
        rw [sq_abs]; exact hsq.trans (by rw [← abs_mul]; exact le_abs_self _)
      calc |boxInner a S F| ^ (2 ^ (k + 1))
          = (|boxInner a S F| ^ 2) ^ (2 ^ k) := by rw [← pow_mul]; ring_nf
        _ ≤ (|boxInner a S F₀| * |boxInner a S F₁|) ^ (2 ^ k) :=
            pow_le_pow_left₀ (sq_nonneg _) habs _
        _ = |boxInner a S F₀| ^ (2 ^ k) * |boxInner a S F₁| ^ (2 ^ k) := mul_pow _ _ _
    refine hstep.trans ((mul_le_mul ih0 ih1 (pow_nonneg (abs_nonneg _) _)
      (Finset.prod_nonneg fun _ _ => abs_nonneg _)).trans_eq ?_)
    let eB : (Fin (k + 1) → Bool) ≃ Bool × (Fin k → Bool) :=
      { toFun := fun ω => (ω ⟨k, Nat.lt_succ_self k⟩, fun i => ω ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
        invFun := fun bω i => if h : i.1 < k then bω.2 ⟨i.1, h⟩ else bω.1
        left_inv := fun ω => by
          ext i
          by_cases h : i.1 < k
          · simp [h]
          · have hi : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by change i.1 = k; have := i.2; omega)
            subst hi; simp
        right_inv := fun ⟨b, ω'⟩ => by
          ext
          · simp
          · rename_i i; simp [i.2] }
    rw [← Equiv.prod_comp eB.symm, Fintype.prod_prod_type, Fintype.prod_bool, mul_comm]
    congr 1
    · refine prod_congr rfl fun ω' _ => ?_
      congr 2; ext x
      refine congrFun (hF _ _ fun i hi => ?_) x
      by_cases hilt : i.1 < k
      · have hne : i ≠ j0 := fun h => by subst h; exact Nat.lt_irrefl k hilt
        simp [eB, hilt, hi, Function.update_of_ne hne]
      · have hi_eq : i = j0 := Fin.ext (by change i.1 = k; omega)
        subst hi_eq; simp [eB, j0]
    · refine prod_congr rfl fun ω' _ => ?_
      congr 2; ext x
      refine congrFun (hF _ _ fun i hi => ?_) x
      by_cases hilt : i.1 < k
      · have hne : i ≠ j0 := fun h => by subst h; exact Nat.lt_irrefl k hilt
        simp [eB, hilt, hi, Function.update_of_ne hne]
      · have hi_eq : i = j0 := Fin.ext (by change i.1 = k; omega)
        subst hi_eq; simp [eB, j0]

/-- Gowers–Cauchy–Schwarz inequality for `boxInner` on `ZMod N`. -/
theorem boxInner_gcs {N m : ℕ} [NeZero N]
    (a : Fin m → ℤ) (S : Fin m → Finset ℤ)
    (F : (Fin m → Bool) → ZMod N → ℝ) :
    |boxInner a S F| ^ (2 ^ m) ≤ ∏ ω : Fin m → Bool, |boxPow a S (F ω)| := by
  have h := boxInner_gcs_aux a S m le_rfl F (fun ω₁ ω₂ h => by congr 1; ext i; exact h i i.2)
  refine h.trans_eq ?_
  refine prod_congr rfl fun ω _ => ?_
  have hω : (fun i : Fin m => if h : i.1 < m then ω ⟨i.1, h⟩ else false) = ω := by
    ext i; simp [i.2]
  rw [hω]

theorem abs_boxPow_le_one {N m : ℕ} [NeZero N]
    (a : Fin m → ℤ) (S : Fin m → Finset ℤ) (f : ZMod N → ℝ)
    (hf : ∀ x, |f x| ≤ 1) : |boxPow a S f| ≤ 1 := by
  unfold boxPow boxInner
  refine (abs_avg_le _ _).trans ?_
  refine (avg_le_avg fun x _ => (abs_avg_le _ _).trans ?_).trans (avg_const_le_one _)
  refine (avg_le_avg fun p _ => ?_).trans (avg_const_le_one _)
  exact abs_prod_le_one _ fun _ _ => hf _

/-! ### 4. Exact `2D`-Hypercube Identity & GCS Bound for `E[w · (boxDualGen F)²]` -/

@[simp] theorem fin_append_addNat {α : Type*} {D : ℕ} (f g : Fin D → α) (i : Fin D) :
    Fin.append f g (i.addNat D) = g i := by
  have h : i.addNat D = Fin.natAdd D i := by ext; simp [Fin.addNat, Fin.natAdd, Nat.add_comm]
  rw [h, Fin.append_right]

/-- The `2D`-hypercube function `doubleCube w F` encoding `w(x) · (boxDualGen a S F x)²`.
For `ω : Fin (D + D) → Bool`, let `ωL := ω ∘ Fin.castAdd D` and `ωR := ω ∘ Fin.natAdd D`:
- `(0, 0) ↦ w`
- `(ωL ≠ 0, 0) ↦ F ωL`
- `(0, ωR ≠ 0) ↦ F ωR`
- `(ωL ≠ 0, ωR ≠ 0) ↦ 1`. -/
def doubleCube {N D : ℕ} (w : ZMod N → ℝ) (F : (Fin D → Bool) → ZMod N → ℝ) :
    (Fin (D + D) → Bool) → ZMod N → ℝ := fun ω =>
  let ωL : Fin D → Bool := fun i => ω (Fin.castAdd D i)
  let ωR : Fin D → Bool := fun i => ω (Fin.natAdd D i)
  if ωL = fun _ => false then
    if ωR = fun _ => false then w else F ωR
  else
    if ωR = fun _ => false then F ωL else fun _ => 1

@[simp] theorem doubleCube_append {N D : ℕ} (w : ZMod N → ℝ) (F : (Fin D → Bool) → ZMod N → ℝ)
    (ω1 ω2 : Fin D → Bool) :
    doubleCube w F (Fin.append ω1 ω2) =
      if ω1 = fun _ => false then
        if ω2 = fun _ => false then w else F ω2
      else
        if ω2 = fun _ => false then F ω1 else fun _ => 1 := by
  unfold doubleCube
  have hL : (fun i : Fin D => Fin.append ω1 ω2 (Fin.castAdd D i)) = ω1 := by ext i; simp
  have hR : (fun i : Fin D => Fin.append ω1 ω2 (Fin.natAdd D i)) = ω2 := by ext i; simp
  rw [hL, hR]

/-- **Exact `2D`-Hypercube Identity (`avg_mul_boxDualGen_sq_eq_boxInner_double`)**:
`E_x [w(x) · (boxDualGen a S F x)²] = boxInner (a ⊕ a) (S ⊕ S) (doubleCube w F)`.
Eliminates clearing denominators when bounding `|E[(μ_w - 1) · Ψ²]|` for CFZ replacement! -/
theorem avg_mul_boxDualGen_sq_eq_boxInner_double {N D : ℕ} [NeZero N]
    (a : Fin D → ℤ) (S : Fin D → Finset ℤ)
    (w : ZMod N → ℝ) (F : (Fin D → Bool) → ZMod N → ℝ) :
    avg univ (fun x => w x * (boxDualGen a S F x) ^ 2) =
      boxInner (Fin.append a a) (Fin.append S S) (doubleCube w F) := by
  have h1 : avg univ (fun x => w x * (boxDualGen a S F x) ^ 2) =
      avg univ (fun x => w x * boxDualGen (Fin.append a a) (Fin.append S S) (doubleCube w F) x) := by
    refine congrArg (avg univ) (funext fun x => congrArg (w x * ·) ?_)
    unfold boxDualGen diffAvg
    set P := Fintype.piFinset fun i : Fin D => S i ×ˢ S i
    set P2 := Fintype.piFinset fun i : Fin (D + D) => (Fin.append S S) i ×ˢ (Fin.append S S) i
    let eP : (Fin (D + D) → ℤ × ℤ) ≃ (Fin D → ℤ × ℤ) × (Fin D → ℤ × ℤ) :=
      { toFun := fun p => (fun i => p (Fin.castAdd D i), fun i => p (Fin.natAdd D i))
        invFun := fun pq => Fin.append pq.1 pq.2
        left_inv := fun p => by
          funext i; refine Fin.addCases (fun j => by simp) (fun j => by simp) i
        right_inv := fun ⟨p1, p2⟩ => by
          ext i <;> simp }
    have hPmem : ∀ p, p ∈ P2 ↔ eP p ∈ P ×ˢ P := by
      intro p
      simp only [P2, P, Fintype.mem_piFinset, mem_product, eP, Equiv.coe_fn_mk]
      constructor
      · intro h
        exact ⟨fun i => by simpa using h (Fin.castAdd D i),
               fun i => by simpa using h (Fin.natAdd D i)⟩
      · intro ⟨h1, h2⟩ i
        refine Fin.addCases (fun j => by simpa using h1 j) (fun j => by simpa using h2 j) i
    have havg_eq : avg P2 (fun p =>
          ∏ ω ∈ (univ : Finset (Fin (D + D) → Bool)).erase (fun _ => false),
            doubleCube w F ω (cubePt x (fun i => Fin.append a a i * ((p i).1 - (p i).2)) ω)) =
        avg (P ×ˢ P) (fun pq =>
          ∏ ω ∈ (univ : Finset (Fin (D + D) → Bool)).erase (fun _ => false),
            doubleCube w F ω (cubePt x (fun i => Fin.append a a i * ((eP.symm pq i).1 - (eP.symm pq i).2)) ω)) := by
      unfold avg
      have hcard : P2.card = (P ×ˢ P).card :=
        Finset.card_bij (fun p _ => eP p) (fun p hp => (hPmem p).mp hp)
          (fun _ _ _ _ h => eP.injective h)
          (fun pq hpq => ⟨eP.symm pq, (hPmem _).mpr (by simpa using hpq), eP.apply_symm_apply pq⟩)
      rw [hcard]; congr 1
      refine Finset.sum_bij (fun p _ => eP p) (fun p hp => (hPmem p).mp hp)
        (fun _ _ _ _ h => eP.injective h)
        (fun pq hpq => ⟨eP.symm pq, (hPmem _).mpr (by simpa using hpq), eP.apply_symm_apply pq⟩)
        (fun p _ => by simp)
    rw [havg_eq, avg_product]
    have hprod_split : ∀ p1 p2 : Fin D → ℤ × ℤ,
        (∏ ω ∈ (univ : Finset (Fin (D + D) → Bool)).erase (fun _ => false),
          doubleCube w F ω (cubePt x (fun i => Fin.append a a i * ((eP.symm (p1, p2) i).1 - (eP.symm (p1, p2) i).2)) ω)) =
        (∏ ω1 ∈ (univ : Finset (Fin D → Bool)).erase (fun _ => false),
          F ω1 (cubePt x (fun i => a i * ((p1 i).1 - (p1 i).2)) ω1)) *
        (∏ ω2 ∈ (univ : Finset (Fin D → Bool)).erase (fun _ => false),
          F ω2 (cubePt x (fun i => a i * ((p2 i).1 - (p2 i).2)) ω2)) := by
      intro p1 p2
      let h12 : Fin (D + D) → ℤ := fun i =>
        Fin.append a a i * ((eP.symm (p1, p2) i).1 - (eP.symm (p1, p2) i).2)
      let eB : (Fin (D + D) → Bool) ≃ (Fin D → Bool) × (Fin D → Bool) :=
        { toFun := fun ω => (fun i => ω (Fin.castAdd D i), fun i => ω (Fin.natAdd D i))
          invFun := fun ω12 => Fin.append ω12.1 ω12.2
          left_inv := fun ω => by
            funext i; refine Fin.addCases (fun j => by simp) (fun j => by simp) i
          right_inv := fun ⟨ω1, ω2⟩ => by ext i <;> simp }
      set Z : Fin D → Bool := fun _ => false
      set Z2 : Fin (D + D) → Bool := fun _ => false
      have heBZ : eB Z2 = (Z, Z) := rfl
      -- Split `(univ.erase Z2)` via `eB` into `(ω1, ω2) ≠ (Z, Z)`
      have hbijB : (∏ ω ∈ (univ : Finset (Fin (D + D) → Bool)).erase Z2,
            doubleCube w F ω (cubePt x h12 ω)) =
          ∏ ω12 ∈ (univ : Finset ((Fin D → Bool) × (Fin D → Bool))).erase (Z, Z),
            doubleCube w F (eB.symm ω12) (cubePt x h12 (eB.symm ω12)) := by
        refine Finset.prod_bij (fun ω _ => eB ω) ?_ (fun _ _ _ _ h => eB.injective h) ?_ (fun ω _ => by simp)
        · intro ω hω; rw [mem_erase] at hω ⊢
          exact ⟨fun h => hω.1 (eB.injective (h.trans heBZ.symm)), mem_univ _⟩
        · intro ω12 hω12; rw [mem_erase] at hω12
          refine ⟨eB.symm ω12, mem_erase.mpr ⟨fun h => hω12.1 (by rw [← eB.apply_symm_apply ω12, h]; exact heBZ), mem_univ _⟩,
            eB.apply_symm_apply ω12⟩
      rw [hbijB]
      -- On `(ω1, ω2) ≠ (Z, Z)`, factors with `ω1 ≠ Z ∧ ω2 ≠ Z` equal `1`, leaving `(ω1 ≠ Z, Z)` and `(Z, ω2 ≠ Z)`
      let S1 : Finset ((Fin D → Bool) × (Fin D → Bool)) :=
        ((univ : Finset (Fin D → Bool)).erase Z).image (fun ω1 => (ω1, Z))
      let S2 : Finset ((Fin D → Bool) × (Fin D → Bool)) :=
        ((univ : Finset (Fin D → Bool)).erase Z).image (fun ω2 => (Z, ω2))
      have hsub : S1 ∪ S2 ⊆ (univ : Finset ((Fin D → Bool) × (Fin D → Bool))).erase (Z, Z) := by
        intro pq hpq
        rw [mem_erase]; refine ⟨?_, mem_univ _⟩
        rcases mem_union.mp hpq with h1 | h2
        · rcases mem_image.mp h1 with ⟨ω1, hω1, rfl⟩
          intro h; exact (mem_erase.mp hω1).1 (congrArg Prod.fst h)
        · rcases mem_image.mp h2 with ⟨ω2, hω2, rfl⟩
          intro h; exact (mem_erase.mp hω2).1 (congrArg Prod.snd h)
      rw [← Finset.prod_subset hsub]
      · rw [Finset.prod_union]
        · congr 1
          · rw [Finset.prod_image (fun _ _ _ _ h => congrArg Prod.fst h)]
            refine prod_congr rfl fun ω1 hω1 => ?_
            have hne : ω1 ≠ Z := (mem_erase.mp hω1).1
            have hcube : cubePt x h12 (eB.symm (ω1, Z)) =
                cubePt x (fun i => a i * ((p1 i).1 - (p1 i).2)) ω1 := by
              unfold cubePt; congr 2
              rw [Fin.sum_univ_add]
              have hright : ∑ i : Fin D, (if (eB.symm (ω1, Z)) (Fin.natAdd D i) then h12 (Fin.natAdd D i) else 0) = 0 := by
                refine Finset.sum_eq_zero fun i _ => ?_; simp [eB, Z]
              rw [hright, add_zero]
              refine sum_congr rfl fun i _ => ?_
              simp [eB, h12, eP]
            rw [hcube]
            change doubleCube w F (Fin.append ω1 Z) _ = _
            rw [doubleCube_append]; simp [hne, Z]
          · rw [Finset.prod_image (fun _ _ _ _ h => congrArg Prod.snd h)]
            refine prod_congr rfl fun ω2 hω2 => ?_
            have hne : ω2 ≠ Z := (mem_erase.mp hω2).1
            have hcube : cubePt x h12 (eB.symm (Z, ω2)) =
                cubePt x (fun i => a i * ((p2 i).1 - (p2 i).2)) ω2 := by
              unfold cubePt; congr 2
              rw [Fin.sum_univ_add]
              have hleft : ∑ i : Fin D, (if (eB.symm (Z, ω2)) (Fin.castAdd D i) then h12 (Fin.castAdd D i) else 0) = 0 := by
                refine Finset.sum_eq_zero fun i _ => ?_; simp [eB, Z]
              rw [hleft, zero_add]
              refine sum_congr rfl fun i _ => ?_
              simp [eB, h12, eP]
            rw [hcube]
            change doubleCube w F (Fin.append Z ω2) _ = _
            rw [doubleCube_append]; simp [hne, Z]
        · rw [Finset.disjoint_left]
          intro pq hp1 hp2
          rcases mem_image.mp hp1 with ⟨ω1, hω1, rfl⟩
          rcases mem_image.mp hp2 with ⟨ω2, _, heq⟩
          exact (mem_erase.mp hω1).1 (congrArg Prod.fst heq).symm
      · intro ⟨ω1, ω2⟩ hmem hnot
        have hne1 : ω1 ≠ Z := by
          intro h; subst h
          have hne2 : ω2 ≠ Z := fun h2 => (mem_erase.mp hmem).1 (by rw [h2])
          exact hnot (mem_union_right S1 (mem_image.mpr ⟨ω2, mem_erase.mpr ⟨hne2, mem_univ _⟩, rfl⟩))
        have hne2 : ω2 ≠ Z := by
          intro h; subst h
          exact hnot (mem_union_left S2 (mem_image.mpr ⟨ω1, mem_erase.mpr ⟨hne1, mem_univ _⟩, rfl⟩))
        change doubleCube w F (Fin.append ω1 ω2) _ = _
        rw [doubleCube_append]; simp [hne1, hne2, Z]
    simp_rw [hprod_split, avg_const_mul]
    rw [sq]
    unfold avg; rw [← sum_mul]; ring
  rw [h1, avg_mul_boxDualGen_eq_boxInner]
  congr 1; ext ω x
  by_cases h0 : ω = fun _ => false
  · subst h0
    simp only [Function.update_self]
    unfold doubleCube; simp
  · rw [Function.update_of_ne h0]

/-- **GCS Bound via Exact `2D`-Hypercube Identity (`abs_avg_mul_boxDualGen_sq_le`)**:
`|E_x[w(x) · (boxDualGen a S F x)²]|^(2^(2D)) ≤ |boxPow_{2D}(w)| · (∏_{ω ≠ 0} |boxPow_{2D}(F ω)|)²`.
For `w = μ_w - 1` and `|F ω| ≤ ν` (or `1`), this bounds `|E[(μ_w - 1) · Ψ²]|` directly from `M4At`
at `2^{2D}` forms with ZERO clearing denominators! -/
theorem abs_avg_mul_boxDualGen_sq_le {N D : ℕ} [NeZero N]
    (a : Fin D → ℤ) (S : Fin D → Finset ℤ)
    (w : ZMod N → ℝ) (F : (Fin D → Bool) → ZMod N → ℝ) :
    let a2 := Fin.append a a
    let S2 := Fin.append S S
    |avg univ (fun x => w x * (boxDualGen a S F x) ^ 2)| ^ (2 ^ (D + D)) ≤
      |boxPow a2 S2 w| *
        (∏ ω ∈ (univ : Finset (Fin D → Bool)).erase (fun _ => false),
          |boxPow a2 S2 (F ω)|) ^ 2 := by
  intro a2 S2
  rw [avg_mul_boxDualGen_sq_eq_boxInner_double]
  refine (boxInner_gcs a2 S2 (doubleCube w F)).trans ?_
  let eB : (Fin (D + D) → Bool) ≃ (Fin D → Bool) × (Fin D → Bool) :=
    { toFun := fun ω => (fun i => ω (Fin.castAdd D i), fun i => ω (Fin.natAdd D i))
      invFun := fun ω12 => Fin.append ω12.1 ω12.2
      left_inv := fun ω => by
        funext i; refine Fin.addCases (fun j => by simp) (fun j => by simp) i
      right_inv := fun ⟨ω1, ω2⟩ => by ext i <;> simp }
  rw [← Equiv.prod_comp eB.symm]
  set Z : Fin D → Bool := fun _ => false
  rw [← Finset.mul_prod_erase univ _ (mem_univ (Z, Z))]
  have h00 : |boxPow a2 S2 (doubleCube w F (eB.symm (Z, Z)))| = |boxPow a2 S2 w| := by
    congr 2; change doubleCube w F (Fin.append Z Z) = w; rw [doubleCube_append]; simp [Z]
  rw [h00]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  let S1 : Finset ((Fin D → Bool) × (Fin D → Bool)) :=
    ((univ : Finset (Fin D → Bool)).erase Z).image (fun ω1 => (ω1, Z))
  let S2f : Finset ((Fin D → Bool) × (Fin D → Bool)) :=
    ((univ : Finset (Fin D → Bool)).erase Z).image (fun ω2 => (Z, ω2))
  have hsub : S1 ∪ S2f ⊆ (univ : Finset ((Fin D → Bool) × (Fin D → Bool))).erase (Z, Z) := by
    intro pq hpq
    rw [mem_erase]; refine ⟨?_, mem_univ _⟩
    rcases mem_union.mp hpq with h1 | h2
    · rcases mem_image.mp h1 with ⟨ω1, hω1, rfl⟩
      intro h; exact (mem_erase.mp hω1).1 (congrArg Prod.fst h)
    · rcases mem_image.mp h2 with ⟨ω2, hω2, rfl⟩
      intro h; exact (mem_erase.mp hω2).1 (congrArg Prod.snd h)
  have hsplit : (∏ x ∈ (univ : Finset ((Fin D → Bool) × (Fin D → Bool))).erase (Z, Z),
        |boxPow a2 S2 (doubleCube w F (eB.symm x))|) =
      (∏ x ∈ S1 ∪ S2f, |boxPow a2 S2 (doubleCube w F (eB.symm x))|) *
      (∏ x ∈ ((univ : Finset ((Fin D → Bool) × (Fin D → Bool))).erase (Z, Z)) \ (S1 ∪ S2f),
        |boxPow a2 S2 (doubleCube w F (eB.symm x))|) := by
    rw [← Finset.prod_sdiff hsub, mul_comm]
  rw [hsplit]
  have hrest_le : (∏ x ∈ ((univ : Finset ((Fin D → Bool) × (Fin D → Bool))).erase (Z, Z)) \ (S1 ∪ S2f),
        |boxPow a2 S2 (doubleCube w F (eB.symm x))|) ≤ 1 := by
    refine Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun ⟨ω1, ω2⟩ hx => ?_
    rw [mem_sdiff] at hx
    have hne1 : ω1 ≠ Z := by
      intro h; subst h
      have hne2 : ω2 ≠ Z := fun h2 => (mem_erase.mp hx.1).1 (by rw [h2])
      exact hx.2 (mem_union_right S1 (mem_image.mpr ⟨ω2, mem_erase.mpr ⟨hne2, mem_univ _⟩, rfl⟩))
    have hne2 : ω2 ≠ Z := by
      intro h; subst h
      exact hx.2 (mem_union_left S2f (mem_image.mpr ⟨ω1, mem_erase.mpr ⟨hne1, mem_univ _⟩, rfl⟩))
    have h1 : doubleCube w F (eB.symm (ω1, ω2)) = fun _ => 1 := by
      change doubleCube w F (Fin.append ω1 ω2) = _; rw [doubleCube_append]; simp [hne1, hne2, Z]
    rw [h1]
    exact abs_boxPow_le_one a2 S2 (fun _ => 1) (fun _ => by simp)
  have hmain_eq : (∏ x ∈ S1 ∪ S2f, |boxPow a2 S2 (doubleCube w F (eB.symm x))|) =
      (∏ ω ∈ (univ : Finset (Fin D → Bool)).erase Z, |boxPow a2 S2 (F ω)|) ^ 2 := by
    rw [Finset.prod_union, sq]
    · congr 1
      · rw [Finset.prod_image (fun _ _ _ _ h => congrArg Prod.fst h)]
        refine prod_congr rfl fun ω1 hω1 => ?_
        have hne : ω1 ≠ Z := (mem_erase.mp hω1).1
        congr 2; change doubleCube w F (Fin.append ω1 Z) = F ω1; rw [doubleCube_append]; simp [hne, Z]
      · rw [Finset.prod_image (fun _ _ _ _ h => congrArg Prod.snd h)]
        refine prod_congr rfl fun ω2 hω2 => ?_
        have hne : ω2 ≠ Z := (mem_erase.mp hω2).1
        congr 2; change doubleCube w F (Fin.append Z ω2) = F ω2; rw [doubleCube_append]; simp [hne, Z]
    · rw [Finset.disjoint_left]
      intro pq hp1 hp2
      rcases mem_image.mp hp1 with ⟨ω1, hω1, rfl⟩
      rcases mem_image.mp hp2 with ⟨ω2, _, heq⟩
      exact (mem_erase.mp hω1).1 (congrArg Prod.fst heq).symm
  rw [hmain_eq]
  calc (∏ ω ∈ (univ : Finset (Fin D → Bool)).erase Z, |boxPow a2 S2 (F ω)|) ^ 2 * _
      ≤ (∏ ω ∈ (univ : Finset (Fin D → Bool)).erase Z, |boxPow a2 S2 (F ω)|) ^ 2 * 1 :=
        mul_le_mul_of_nonneg_left hrest_le (sq_nonneg _)
    _ = _ := mul_one _

/-! ### 5. Uniform-`T` CFZ One-Step 1-Bounded Replacement -/

/-- Clamping function `clamp T t = max (-T) (min T t)`. -/
def clamp (T t : ℝ) : ℝ := max (-T) (min T t)

theorem abs_clamp_le {T : ℝ} (hT : 0 ≤ T) (t : ℝ) : |clamp T t| ≤ T := by
  unfold clamp
  rw [abs_le]
  constructor
  · exact le_max_left _ _
  · exact max_le (by linarith) (min_le_left _ _)

theorem clamp_mul_self_ge_sq {T : ℝ} (hT : 0 ≤ T) (t : ℝ) :
    clamp T t ^ 2 ≤ clamp T t * t := by
  unfold clamp
  by_cases h1 : t ≥ T
  · have hmin : min T t = T := min_eq_left h1
    have hmax : max (-T) T = T := max_eq_right (by linarith)
    rw [hmin, hmax, sq]; exact mul_le_mul_of_nonneg_left h1 hT
  · push Not at h1
    rw [min_eq_right h1.le]
    by_cases h2 : t ≤ -T
    · rw [max_eq_left h2, sq]
      nlinarith
    · push Not at h2
      rw [max_eq_right h2.le, sq]

theorem sq_sub_clamp_sq_le_fourth {T : ℝ} (hT : 0 < T) (t : ℝ) :
    t ^ 2 - clamp T t ^ 2 ≤ t ^ 4 / T ^ 2 := by
  unfold clamp
  by_cases h1 : T ≤ t
  · rw [min_eq_left h1, max_eq_right (by linarith : -T ≤ T)]
    have hT2 : 0 < T ^ 2 := sq_pos_of_pos hT
    rw [le_div_iff₀ hT2]
    have ht2 : T ^ 2 ≤ t ^ 2 := by nlinarith
    nlinarith [sq_nonneg T]
  · push Not at h1
    rw [min_eq_right h1.le]
    by_cases h2 : t ≤ -T
    · rw [max_eq_left h2]
      have hT2 : 0 < T ^ 2 := sq_pos_of_pos hT
      rw [le_div_iff₀ hT2]
      have ht2 : T ^ 2 ≤ t ^ 2 := by nlinarith
      nlinarith [sq_nonneg T]
    · push Not at h2
      rw [max_eq_right h2.le, sub_self]
      positivity

/-- **Uniform-`T` CFZ One-Step 1-Bounded Replacement (`cfz_one_step_replace`)**:
If `|h| ≤ ν`, `E[ν] ≤ M_ν`, `|E[(ν - 2) Ψ²]| ≤ η_2`, `E[Ψ⁴] ≤ C_4`, and `δ ≤ |E[h · Ψ]|`,
then `b(x) := clamp T (Ψ x) / T` with `T = √(4 M_ν C_4 / δ²)` satisfies `|b(x)| ≤ 1` and
`δ³ / (8 M_ν^{3/2} C_4^{1/2}) - δ η_2 / (4 M_ν^{1/2} C_4^{1/2}) ≤ E[b · Ψ]`. -/
theorem cfz_one_step_replace {α : Type*} (S : Finset α)
    (h ν Ψ : α → ℝ) {Mν C4 δ η2 : ℝ}
    (hMν : 0 < Mν) (hC4 : 0 < C4) (hδ : 0 < δ)
    (hν_nn : ∀ x ∈ S, 0 ≤ ν x) (hh : ∀ x ∈ S, |h x| ≤ ν x)
    (havg_ν : avg S ν ≤ Mν)
    (hη2 : |avg S (fun x => (ν x - 2) * Ψ x ^ 2)| ≤ η2)
    (h4 : avg S (fun x => Ψ x ^ 4) ≤ C4)
    (hcorr : δ ≤ |avg S (fun x => h x * Ψ x)|) :
    let T : ℝ := Real.sqrt (4 * Mν * C4 / δ ^ 2)
    let b : α → ℝ := fun x => clamp T (Ψ x) / T
    (∀ x, |b x| ≤ 1) ∧
    δ ^ 3 / (8 * Mν ^ (3 / 2 : ℝ) * C4 ^ (1 / 2 : ℝ)) -
      δ * η2 / (4 * Mν ^ (1 / 2 : ℝ) * C4 ^ (1 / 2 : ℝ)) ≤
      avg S (fun x => b x * Ψ x) := by
  intro T b
  have hT_sq_pos : 0 < 4 * Mν * C4 / δ ^ 2 := by positivity
  have hT_pos : 0 < T := Real.sqrt_pos.mpr hT_sq_pos
  have hT_sq : T ^ 2 = 4 * Mν * C4 / δ ^ 2 := Real.sq_sqrt hT_sq_pos.le
  refine ⟨?_, ?_⟩
  · intro x
    simp only [b, abs_div, abs_of_pos hT_pos]
    exact (div_le_one hT_pos).mpr (abs_clamp_le hT_pos.le (Ψ x))
  · -- Step 1: Weighted Cauchy–Schwarz gives `δ² ≤ M_ν · E[ν Ψ²]`
    have hcs := avg_cauchy_schwarz S
      (fun x => Real.sqrt (ν x)) (fun x => Real.sqrt (ν x) * |Ψ x|)
    have hL : avg S (fun x => Real.sqrt (ν x) * (Real.sqrt (ν x) * |Ψ x|)) =
        avg S (fun x => ν x * |Ψ x|) := by
      unfold avg; congr 1; refine sum_congr rfl fun x hx => ?_
      dsimp only; rw [← mul_assoc, Real.mul_self_sqrt (hν_nn x hx)]
    have hR1 : avg S (fun x => Real.sqrt (ν x) ^ 2) = avg S ν := by
      unfold avg; congr 1; refine sum_congr rfl fun x hx => Real.sq_sqrt (hν_nn x hx)
    have hR2 : avg S (fun x => (Real.sqrt (ν x) * |Ψ x|) ^ 2) = avg S (fun x => ν x * Ψ x ^ 2) := by
      unfold avg; congr 1; refine sum_congr rfl fun x hx => ?_
      dsimp only; rw [mul_pow, Real.sq_sqrt (hν_nn x hx), sq_abs]
    rw [hL, hR1, hR2] at hcs
    have hδ_le : δ ≤ avg S (fun x => ν x * |Ψ x|) := by
      refine hcorr.trans ((abs_avg_le S _).trans (avg_le_avg fun x hx => ?_))
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hh x hx) (abs_nonneg _)
    have hδ2_le : δ ^ 2 ≤ Mν * avg S (fun x => ν x * Ψ x ^ 2) := by
      calc δ ^ 2 ≤ (avg S (fun x => ν x * |Ψ x|)) ^ 2 := pow_le_pow_left₀ hδ.le hδ_le 2
        _ ≤ avg S ν * avg S (fun x => ν x * Ψ x ^ 2) := hcs
        _ ≤ Mν * avg S (fun x => ν x * Ψ x ^ 2) :=
            mul_le_mul_of_nonneg_right havg_ν (avg_nonneg fun x hx => mul_nonneg (hν_nn x hx) (sq_nonneg _))
    -- Step 2: `E[ν Ψ²] = 2 E[Ψ²] + E[(ν - 2) Ψ²]`, so `E[Ψ²] ≥ δ²/(2 M_ν) - η_2/2`
    have hsplit : avg S (fun x => ν x * Ψ x ^ 2) =
        2 * avg S (fun x => Ψ x ^ 2) + avg S (fun x => (ν x - 2) * Ψ x ^ 2) := by
      rw [← avg_const_mul, ← avg_add]; congr 1; ext x; ring
    have hΨ2_ge : δ ^ 2 / (2 * Mν) - η2 / 2 ≤ avg S (fun x => Ψ x ^ 2) := by
      have h1 : δ ^ 2 / Mν ≤ avg S (fun x => ν x * Ψ x ^ 2) := (div_le_iff₀ hMν).mpr (by linarith)
      have h2 : avg S (fun x => (ν x - 2) * Ψ x ^ 2) ≤ η2 := (abs_le.mp hη2).2
      rw [hsplit] at h1
      have : δ ^ 2 / (2 * Mν) = (δ ^ 2 / Mν) / 2 := by ring
      linarith
    -- Step 3: `E[b Ψ] = (1/T) E[clamp_T(Ψ) Ψ] ≥ (1/T) E[clamp_T(Ψ)²] ≥ (1/T) (E[Ψ²] - C_4/T²)`
    have hstep3 : (1 / T) * (avg S (fun x => Ψ x ^ 2) - C4 / T ^ 2) ≤ avg S (fun x => b x * Ψ x) := by
      have hb_eq : avg S (fun x => b x * Ψ x) = (1 / T) * avg S (fun x => clamp T (Ψ x) * Ψ x) := by
        rw [← avg_const_mul]; congr 1; ext x; simp only [b]; ring
      rw [hb_eq]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hclamp_ge : avg S (fun x => clamp T (Ψ x) ^ 2) ≤ avg S (fun x => clamp T (Ψ x) * Ψ x) :=
        avg_le_avg fun x _ => clamp_mul_self_ge_sq hT_pos.le (Ψ x)
      have hdiff_le : avg S (fun x => Ψ x ^ 2) - avg S (fun x => clamp T (Ψ x) ^ 2) ≤ C4 / T ^ 2 := by
        rw [← avg_sub]
        calc avg S (fun x => Ψ x ^ 2 - clamp T (Ψ x) ^ 2)
            ≤ avg S (fun x => Ψ x ^ 4 / T ^ 2) :=
              avg_le_avg fun x _ => sq_sub_clamp_sq_le_fourth hT_pos (Ψ x)
          _ = (1 / T ^ 2) * avg S (fun x => Ψ x ^ 4) := by
              rw [← avg_const_mul]; congr 1; ext x; ring
          _ ≤ (1 / T ^ 2) * C4 := mul_le_mul_of_nonneg_left h4 (by positivity)
          _ = C4 / T ^ 2 := by ring
      linarith
    -- Step 4: Substitute `T = √(4 M_ν C_4 / δ²)`
    have hT_eval : T = 2 * Mν ^ (1 / 2 : ℝ) * C4 ^ (1 / 2 : ℝ) / δ := by
      have h1 : 4 * Mν * C4 / δ ^ 2 = (2 * Mν ^ (1 / 2 : ℝ) * C4 ^ (1 / 2 : ℝ) / δ) ^ 2 := by
        rw [div_pow, mul_pow, mul_pow]
        have hM : (Mν ^ (1 / 2 : ℝ)) ^ 2 = Mν := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hMν.le]; norm_num
        have hC : (C4 ^ (1 / 2 : ℝ)) ^ 2 = C4 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hC4.le]; norm_num
        rw [hM, hC]; ring
      rw [show T = Real.sqrt (4 * Mν * C4 / δ ^ 2) from rfl, h1,
        Real.sqrt_sq (by positivity)]
    have hC4_T2 : C4 / T ^ 2 = δ ^ 2 / (4 * Mν) := by
      rw [hT_sq]; field_simp
    have hM32 : Mν * Mν ^ (1 / 2 : ℝ) = Mν ^ (3 / 2 : ℝ) := by
      conv_lhs => arg 1; rw [← Real.rpow_one Mν]
      rw [← Real.rpow_add hMν]; norm_num
    have hfinal : (1 / T) * (δ ^ 2 / (2 * Mν) - η2 / 2 - C4 / T ^ 2) =
        δ ^ 3 / (8 * Mν ^ (3 / 2 : ℝ) * C4 ^ (1 / 2 : ℝ)) -
          δ * η2 / (4 * Mν ^ (1 / 2 : ℝ) * C4 ^ (1 / 2 : ℝ)) := by
      rw [hC4_T2, hT_eval, ← hM32]
      have hM12 : Mν ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hMν _).ne'
      have hC12 : C4 ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hC4 _).ne'
      field_simp
      ring
    rw [← hfinal]
    refine le_trans ?_ hstep3
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    linarith

/-- **Averaged Uniform-`T` CFZ One-Step 1-Bounded Replacement (`cfz_avg_one_step_replace`)**:
Averages over any finite index set `A` using a single uniform truncation height `T` and Jensen's
inequality, with zero case-splitting on individual `a ∈ A`. -/
theorem cfz_avg_one_step_replace {α β : Type*} (A : Finset α) (S : Finset β)
    (h ν : β → ℝ) (Ψ : α → β → ℝ) {Mν C4 δ η2 : ℝ}
    (hMν : 0 < Mν) (hC4 : 0 < C4) (hδ : 0 < δ)
    (hν_nn : ∀ x ∈ S, 0 ≤ ν x) (hh : ∀ x ∈ S, |h x| ≤ ν x)
    (havg_ν : avg S ν ≤ Mν)
    (hη2 : avg A (fun a => |avg S (fun x => (ν x - 2) * Ψ a x ^ 2)|) ≤ η2)
    (h4 : avg A (fun a => avg S (fun x => Ψ a x ^ 4)) ≤ C4)
    (hcorr : δ ≤ |avg A (fun a => avg S (fun x => h x * Ψ a x))|) :
    let T : ℝ := Real.sqrt (4 * Mν * C4 / δ ^ 2)
    let b : α → β → ℝ := fun a x => clamp T (Ψ a x) / T
    (∀ a x, |b a x| ≤ 1) ∧
    δ ^ 3 / (8 * Mν ^ (3 / 2 : ℝ) * C4 ^ (1 / 2 : ℝ)) -
      δ * η2 / (4 * Mν ^ (1 / 2 : ℝ) * C4 ^ (1 / 2 : ℝ)) ≤
      avg A (fun a => avg S (fun x => b a x * Ψ a x)) := by
  intro T b
  have h1 := cfz_one_step_replace (A ×ˢ S)
    (fun ax => h ax.2) (fun ax => ν ax.2) (fun ax => Ψ ax.1 ax.2)
    (η2 := η2)
    hMν hC4 hδ
    (fun ax hax => hν_nn ax.2 (mem_product.mp hax).2)
    (fun ax hax => hh ax.2 (mem_product.mp hax).2)
    (by
      rw [avg_product]
      calc avg A (fun _ => avg S ν) ≤ avg A (fun _ => Mν) := avg_le_avg fun _ _ => havg_ν
        _ = Mν * avg A (fun _ => (1 : ℝ)) := by rw [← avg_const_mul]; simp
        _ ≤ Mν * 1 := mul_le_mul_of_nonneg_left (avg_const_le_one A) hMν.le
        _ = Mν := mul_one _)
    (by
      rw [avg_product]
      exact (abs_avg_le A _).trans hη2)
    (by rwa [avg_product])
    (by rwa [avg_product])
  refine ⟨fun a x => h1.1 (a, x), ?_⟩
  have hrew : avg (A ×ˢ S) (fun ax => clamp T (Ψ ax.1 ax.2) / T * Ψ ax.1 ax.2) =
      avg A (fun a => avg S (fun x => b a x * Ψ a x)) := avg_product A S _
  rw [← hrew]
  exact h1.2

/-! ### 6. Iterated `2^D - 1`-Step CFZ 1-Bounded Replacement on Averaged Box Norms -/

/-- One-step CFZ threshold map `cfzStep K0 K1 η2 t = t³ / K0 - t · η2 / K1`. -/
noncomputable def cfzStep (K0 K1 η2 t : ℝ) : ℝ :=
  t ^ 3 / K0 - t * η2 / K1

/-- `r`-fold iterate of `cfzStep K0 K1 η2`. -/
noncomputable def cfzIter (K0 K1 η2 : ℝ) : ℕ → ℝ → ℝ
  | 0, t => t
  | r + 1, t => cfzStep K0 K1 η2 (cfzIter K0 K1 η2 r t)

/-- **Iterated CFZ 1-Bounded Replacement (`cfz_iterated_1bdd_replacement`)**:
Given an averaged `D`-box norm `δ ≤ |avg A (fun a => boxPow (aVec a) S h)|` with `|h| ≤ ν`,
`E[ν] ≤ M_ν`, and uniform `2D`-hypercube pseudorandomness (`η_2`) and fourth-moment (`C_4`)
bounds for partially replaced box duals, there exists a 1-bounded family
`B : α → (Fin D → Bool) → ZMod N → ℝ` (`|B a ω x| ≤ 1`) such that
`F_bdd(x) := avg A (fun a => boxDualGen (aVec a) S (B a) x)` satisfies
`cfzIter (8 M_ν^{3/2} C_4^{1/2}) (4 M_ν^{1/2} C_4^{1/2}) η_2 (2^D - 1) δ ≤ avg univ (fun x => h x * F_bdd x)`. -/
theorem cfz_iterated_1bdd_replacement {α : Type*} {N D : ℕ} [NeZero N]
    (A : Finset α) (aVec : α → Fin D → ℤ) (S : Fin D → Finset ℤ)
    (h ν : ZMod N → ℝ) {Mν C4 δ η2 : ℝ}
    (hMν : 0 < Mν) (hC4 : 0 < C4) (_hδ : 0 < δ)
    (hν_nn : ∀ x, 0 ≤ ν x) (hh : ∀ x, |h x| ≤ ν x)
    (havg_ν : avg univ ν ≤ Mν)
    -- Uniform 4th-moment & `2D`-hypercube pseudorandomness bounds for any partially replaced family
    (hη2_unif : ∀ (F : α → (Fin D → Bool) → ZMod N → ℝ),
      (∀ a ω x, |F a ω x| ≤ max (ν x) 1) →
      avg A (fun a => |avg univ (fun x => (ν x - 2) * (boxDualGen (aVec a) S (F a) x) ^ 2)|) ≤ η2)
    (hC4_unif : ∀ (F : α → (Fin D → Bool) → ZMod N → ℝ),
      (∀ a ω x, |F a ω x| ≤ max (ν x) 1) →
      avg A (fun a => avg univ (fun x => (boxDualGen (aVec a) S (F a) x) ^ 4)) ≤ C4)
    (hpos : ∀ r ≤ 2 ^ D - 1,
      0 < cfzIter (8 * Mν ^ (3 / 2 : ℝ) * C4 ^ (1 / 2 : ℝ))
                  (4 * Mν ^ (1 / 2 : ℝ) * C4 ^ (1 / 2 : ℝ)) η2 r δ)
    (hstart : δ ≤ |avg A (fun a => boxPow (aVec a) S h)|) :
    ∃ B : α → (Fin D → Bool) → ZMod N → ℝ,
      (∀ a ω x, |B a ω x| ≤ 1) ∧
      cfzIter (8 * Mν ^ (3 / 2 : ℝ) * C4 ^ (1 / 2 : ℝ))
              (4 * Mν ^ (1 / 2 : ℝ) * C4 ^ (1 / 2 : ℝ)) η2 (2 ^ D - 1) δ ≤
        |avg univ (fun x => h x * avg A (fun a => boxDualGen (aVec a) S (B a) x))| := by
  classical
  set K0 : ℝ := 8 * Mν ^ (3 / 2 : ℝ) * C4 ^ (1 / 2 : ℝ)
  set K1 : ℝ := 4 * Mν ^ (1 / 2 : ℝ) * C4 ^ (1 / 2 : ℝ)
  set Z : Fin D → Bool := fun _ => false
  set nonZero : Finset (Fin D → Bool) := univ.erase Z
  have hcard_nz : nonZero.card = 2 ^ D - 1 := by
    rw [Finset.card_erase_of_mem (mem_univ Z), Finset.card_univ, Fintype.card_pi]
    simp
  -- Enumerate the `2^D - 1` non-zero vertices
  let eNZ : Fin (2 ^ D - 1) ≃ nonZero :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard_nz])).symm
  -- Induction on `r ≤ 2^D - 1`: replace vertices `eNZ 0, ..., eNZ (r - 1)` by 1-bounded functions
  have hind : ∀ r : ℕ, (hr : r ≤ 2 ^ D - 1) →
      ∃ F : α → (Fin D → Bool) → ZMod N → ℝ,
        (∀ a, F a Z = h) ∧
        (∀ a (i : Fin (2 ^ D - 1)), i.1 < r → ∀ x, |F a (eNZ i).1 x| ≤ 1) ∧
        (∀ a (i : Fin (2 ^ D - 1)), r ≤ i.1 → F a (eNZ i).1 = h) ∧
        cfzIter K0 K1 η2 r δ ≤ |avg A (fun a => boxInner (aVec a) S (F a))| := by
    intro r
    induction r with
    | zero =>
      intro _
      refine ⟨fun _ _ => h, fun _ => rfl, fun _ i hi => absurd hi (Nat.not_lt_zero _),
        fun _ _ _ => rfl, hstart⟩
    | succ r ih =>
      intro hr
      obtain ⟨F, hFZ, hFbdd, hFh, hcorr⟩ := ih (Nat.le_of_succ_le hr)
      let idx : Fin (2 ^ D - 1) := ⟨r, hr⟩
      let ωstar : Fin D → Bool := (eNZ idx).1
      have hωstar_ne : ωstar ≠ Z := (mem_erase.mp (eNZ idx).2).1
      -- Shift `ωstar` to the origin `Z` via XOR symmetry
      let Fsh : α → (Fin D → Bool) → ZMod N → ℝ :=
        fun a ω => F a (fun i => xor (ω i) (ωstar i))
      have hFsh_Z : ∀ a, Fsh a Z = h := by
        intro a
        have hxor : (fun i => xor (Z i) (ωstar i)) = ωstar := by
          ext i; simp [Z]
        change F a (fun i => xor (Z i) (ωstar i)) = h
        rw [hxor]
        exact hFh a idx le_rfl
      have hFsh_dom : ∀ a ω x, |Fsh a ω x| ≤ max (ν x) 1 := by
        intro a ω x
        set ω' : Fin D → Bool := fun i => xor (ω i) (ωstar i)
        by_cases h0 : ω' = Z
        · change |F a ω' x| ≤ _
          rw [h0, hFZ a]; exact (hh x).trans (le_max_left _ _)
        · have hmem : ω' ∈ nonZero := mem_erase.mpr ⟨h0, mem_univ _⟩
          let j : Fin (2 ^ D - 1) := eNZ.symm ⟨ω', hmem⟩
          have hj : (eNZ j).1 = ω' := congrArg Subtype.val (eNZ.apply_symm_apply ⟨ω', hmem⟩)
          change |F a ω' x| ≤ _
          rw [← hj]
          by_cases hlt : j.1 < r
          · exact (hFbdd a j hlt x).trans (le_max_right _ _)
          · rw [hFh a j (Nat.le_of_not_lt hlt)]; exact (hh x).trans (le_max_left _ _)
      have hcorr_sh : cfzIter K0 K1 η2 r δ ≤
          |avg A (fun a => avg univ (fun x => h x * boxDualGen (aVec a) S (Fsh a) x))| := by
        refine hcorr.trans_eq (congrArg abs ?_)
        refine congrArg (avg A) (funext fun a => ?_)
        rw [boxInner_xor_vertex (aVec a) S (F a) ωstar, avg_mul_boxDualGen_eq_boxInner]
        congr 1; ext ω x
        by_cases h0 : ω = Z
        · subst h0; rw [Function.update_self]; exact congrFun (hFsh_Z a) x
        · rw [Function.update_of_ne h0]
      have hδr_pos : 0 < cfzIter K0 K1 η2 r δ := hpos r (Nat.le_of_succ_le hr)
      obtain ⟨hb_bdd, hb_corr⟩ := cfz_avg_one_step_replace A univ h ν
        (fun a => boxDualGen (aVec a) S (Fsh a))
        hMν hC4 hδr_pos (fun x _ => hν_nn x) (fun x _ => hh x) havg_ν
        (hη2_unif Fsh hFsh_dom) (hC4_unif Fsh hFsh_dom) hcorr_sh
      -- Define updated family `F'` replacing `ωstar` by `b a`
      let b : α → ZMod N → ℝ := fun a x =>
        clamp (Real.sqrt (4 * Mν * C4 / (cfzIter K0 K1 η2 r δ) ^ 2))
              (boxDualGen (aVec a) S (Fsh a) x) /
        Real.sqrt (4 * Mν * C4 / (cfzIter K0 K1 η2 r δ) ^ 2)
      let F' : α → (Fin D → Bool) → ZMod N → ℝ :=
        fun a => Function.update (F a) ωstar (b a)
      refine ⟨F', ?_, ?_, ?_, ?_⟩
      · intro a; simp only [F', Function.update_of_ne hωstar_ne.symm, hFZ a]
      · intro a i hi x
        by_cases hir : i.1 = r
        · have hi_eq : i = idx := Fin.ext hir
          subst hi_eq
          simp only [F', ωstar, Function.update_self]
          exact hb_bdd a x
        · have hne : (eNZ i).1 ≠ ωstar := fun h =>
            hir (congrArg Fin.val (eNZ.injective (Subtype.ext h)))
          simp only [F', Function.update_of_ne hne]
          exact hFbdd a i (by omega) x
      · intro a i hi
        have hne : (eNZ i).1 ≠ ωstar := fun h => by
          have : i = idx := eNZ.injective (Subtype.ext h)
          rw [this] at hi; exact absurd hi (Nat.not_le.mpr (Nat.lt_succ_self r))
        simp only [F', Function.update_of_ne hne]
        exact hFh a i (Nat.le_of_succ_le hi)
      · have hrew : avg A (fun a => boxInner (aVec a) S (F' a)) =
            avg A (fun a => avg univ (fun x => b a x * boxDualGen (aVec a) S (Fsh a) x)) := by
          refine congrArg (avg A) (funext fun a => ?_)
          rw [boxInner_xor_vertex (aVec a) S (F' a) ωstar, avg_mul_boxDualGen_eq_boxInner]
          congr 1; ext ω x
          by_cases h0 : ω = Z
          · subst h0
            have hxor : (fun i => xor (Z i) (ωstar i)) = ωstar := by ext i; simp [Z]
            rw [Function.update_self]; simp only [F', hxor, Function.update_self]
          · rw [Function.update_of_ne h0]
            have hxor_ne : (fun i => xor (ω i) (ωstar i)) ≠ ωstar := by
              intro h; apply h0; ext i
              have := congrFun h i
              cases h1 : ω i <;> cases h2 : ωstar i <;> simp [h1, h2] at this <;> simp [Z]
            simp only [F', Fsh, Function.update_of_ne hxor_ne]
        rw [hrew]
        exact hb_corr.trans (le_abs_self _)
  obtain ⟨F, hFZ, hFbdd, _, hcorr⟩ := hind (2 ^ D - 1) le_rfl
  let B : α → (Fin D → Bool) → ZMod N → ℝ :=
    fun a ω => if ω = Z then (fun _ => 0) else F a ω
  refine ⟨B, ?_, ?_⟩
  · intro a ω x
    simp only [B]
    split_ifs with h0
    · simp
    · have hmem : ω ∈ nonZero := mem_erase.mpr ⟨h0, mem_univ _⟩
      let j : Fin (2 ^ D - 1) := eNZ.symm ⟨ω, hmem⟩
      have hj : (eNZ j).1 = ω := congrArg Subtype.val (eNZ.apply_symm_apply ⟨ω, hmem⟩)
      rw [← hj]
      exact hFbdd a j j.2 x
  · have hpair : avg A (fun a => boxInner (aVec a) S (F a)) =
        avg univ (fun x => h x * avg A (fun a => boxDualGen (aVec a) S (B a) x)) := by
      have h1 : ∀ a, boxInner (aVec a) S (F a) =
          avg univ (fun x => h x * boxDualGen (aVec a) S (B a) x) := by
        intro a
        rw [avg_mul_boxDualGen_eq_boxInner]
        congr 1; ext ω x
        by_cases h0 : ω = Z
        · subst h0; rw [Function.update_self, hFZ a]
        · rw [Function.update_of_ne h0]; simp [B, h0]
      simp_rw [h1]
      rw [avg_comm]
      congr 1; ext x; rw [avg_const_mul]
    rwa [← hpair]

#print axioms boxInner_xor_vertex
#print axioms boxInner_gcs
#print axioms avg_mul_boxDualGen_sq_eq_boxInner_double
#print axioms abs_avg_mul_boxDualGen_sq_le
#print axioms cfz_one_step_replace
#print axioms cfz_avg_one_step_replace
#print axioms cfz_iterated_1bdd_replacement

end H4P.HL.E.R9f.CFZBox
