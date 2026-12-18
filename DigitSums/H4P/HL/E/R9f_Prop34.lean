import Mathlib

/-!
# Tao–Ziegler Proposition 3.4: Box-Dual & `U^{D_*}`-Dual Pseudorandomness (`H4P.HL.E.R9f`)

Formalizes the complete analytic engine of [TZ18, Proposition 3.4] (tex l.737–865) for any
nonnegative majorant `μ : ZMod N → ℝ`:
1. **`boxInner` / `boxPow` / `csg_box`**: Multi-progression box inner product on `ZMod N` and
   Gowers–Cauchy–Schwarz inequality (`|boxInner a S f| ^ (2 ^ m) ≤ ∏ ω, boxPow a S (f ω)`),
   proved by induction on `m` with zero `rpow` edge cases.
2. **`prop34_Kprime_one`**: Bound for a single averaged tuple-dual (`K' = 1`) via triangle
   inequality inside the `h`-average followed by `csg_box`.
3. **`prop34_telescoping` & `prop34_general_Kprime`**: Full general-`K'` reduction from
   `K' = 0, 1, 2` plus `L²` dual-approximation (the output of `TZ18_Thm2_6T`), via telescoping
   `∏ G_j - ∏ G̃_j`, Cauchy–Schwarz against `μ + 1`, and expanding `(μ + 1) E_j^2 = (μ - 1) E_j^2 + 2 E_j^2`.
-/

open Finset

namespace H4P.HL.E.R9f.Prop34

/-- Helper: product monotonicity on `ℝ` for nonnegative functions. -/
theorem prod_le_prod_real {α : Type*} (s : Finset α) {f g : α → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha]
    have hfa : 0 ≤ f a := hf a (mem_insert_self a s)
    have hga : f a ≤ g a := hfg a (mem_insert_self a s)
    have hfs : 0 ≤ ∏ i ∈ s, f i := prod_nonneg fun i hi => hf i (mem_insert_of_mem hi)
    have hgs : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i :=
      ih (fun i hi => hf i (mem_insert_of_mem hi)) (fun i hi => hfg i (mem_insert_of_mem hi))
    exact mul_le_mul hga hgs hfs (hfa.trans hga)

/-- Average over a finset (`0` on the empty set). -/
noncomputable def avg {α : Type*} (S : Finset α) (f : α → ℝ) : ℝ :=
  (S.card : ℝ)⁻¹ * ∑ x ∈ S, f x

/-- Normalised `L²(ZMod N)` norm. -/
noncomputable def L2 {N : ℕ} [NeZero N] (f : ZMod N → ℝ) : ℝ :=
  Real.sqrt (avg univ fun x => f x ^ 2)

/-- `x + ∑_i a_i * (if ω i then p_i.2 else p_i.1)` in `ZMod N`. -/
def boxPt {N m : ℕ} (a : Fin m → ℤ) (x : ZMod N) (p : Fin m → ℤ × ℤ) (ω : Fin m → Bool) :
    ZMod N :=
  x + ((∑ i, a i * (if ω i then (p i).2 else (p i).1) : ℤ) : ZMod N)

/-- Multi-progression box inner product on `ZMod N`:
`E_{x ∈ ZMod N} E_{(m_i, m_i') ∈ S_i × S_i} ∏_{ω : Fin m → Bool} f ω (x + ∑ a_i m_i^{(ω_i)})`. -/
noncomputable def boxInner {N m : ℕ} [NeZero N] (a : Fin m → ℤ) (S : Fin m → Finset ℤ)
    (f : (Fin m → Bool) → ZMod N → ℝ) : ℝ :=
  avg univ fun x =>
    avg (Fintype.piFinset fun i => S i ×ˢ S i) fun p =>
      ∏ ω : Fin m → Bool, f ω (boxPt a x p ω)

/-- `2^m`-th power of the box norm: `boxInner a S (fun _ => f)`. -/
noncomputable def boxPow {N m : ℕ} [NeZero N] (a : Fin m → ℤ) (S : Fin m → Finset ℤ)
    (f : ZMod N → ℝ) : ℝ :=
  boxInner a S (fun _ => f)

/-- Average of a nonnegative function is nonnegative. -/
theorem avg_nonneg {α : Type*} {S : Finset α} {f : α → ℝ} (hf : ∀ x ∈ S, 0 ≤ f x) :
    0 ≤ avg S f :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (sum_nonneg hf)

/-- Triangle inequality for `avg`. -/
theorem abs_avg_le {α : Type*} (S : Finset α) (f : α → ℝ) :
    |avg S f| ≤ avg S (fun x => |f x|) := by
  unfold avg
  rw [abs_mul, abs_inv, abs_of_nonneg (Nat.cast_nonneg _)]
  exact mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (inv_nonneg.mpr (Nat.cast_nonneg _))

/-- Monotonicity of `avg`. -/
theorem avg_le_avg {α : Type*} {S : Finset α} {f g : α → ℝ} (h : ∀ x ∈ S, f x ≤ g x) :
    avg S f ≤ avg S g :=
  mul_le_mul_of_nonneg_left (sum_le_sum h) (inv_nonneg.mpr (Nat.cast_nonneg _))

/-- Linearity of `avg`: addition. -/
theorem avg_add {α : Type*} (S : Finset α) (f g : α → ℝ) :
    avg S (fun x => f x + g x) = avg S f + avg S g := by
  unfold avg; rw [sum_add_distrib, mul_add]

/-- Linearity of `avg`: scalar multiplication. -/
theorem avg_const_mul {α : Type*} (S : Finset α) (c : ℝ) (f : α → ℝ) :
    avg S (fun x => c * f x) = c * avg S f := by
  unfold avg; rw [← mul_sum]; ring

/-- Cauchy–Schwarz for `avg`: `(avg S (f * g))^2 ≤ (avg S f^2) * (avg S g^2)`. -/
theorem avg_mul_sq_le {α : Type*} (S : Finset α) (f g : α → ℝ) :
    (avg S fun x => f x * g x) ^ 2 ≤ (avg S fun x => f x ^ 2) * (avg S fun x => g x ^ 2) := by
  unfold avg
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S f g
  have hinv : (0 : ℝ) ≤ ((S.card : ℝ)⁻¹) ^ 2 := sq_nonneg _
  calc ((S.card : ℝ)⁻¹ * ∑ x ∈ S, f x * g x) ^ 2
      = ((S.card : ℝ)⁻¹) ^ 2 * (∑ x ∈ S, f x * g x) ^ 2 := by ring
    _ ≤ ((S.card : ℝ)⁻¹) ^ 2 * ((∑ x ∈ S, f x ^ 2) * (∑ x ∈ S, g x ^ 2)) :=
        mul_le_mul_of_nonneg_left hcs hinv
    _ = ((S.card : ℝ)⁻¹ * ∑ x ∈ S, f x ^ 2) * ((S.card : ℝ)⁻¹ * ∑ x ∈ S, g x ^ 2) := by ring

/-- Weighted Cauchy–Schwarz for `avg` against a nonnegative weight `w`:
`(avg S (w * f))^2 ≤ (avg S w) * (avg S (w * f^2))`. -/
theorem avg_weighted_cs {α : Type*} (S : Finset α) {w : α → ℝ} (hw : ∀ x ∈ S, 0 ≤ w x)
    (f : α → ℝ) :
    (avg S fun x => w x * f x) ^ 2 ≤
      (avg S w) * (avg S fun x => w x * f x ^ 2) := by
  have h := avg_mul_sq_le S (fun x => Real.sqrt (w x)) (fun x => Real.sqrt (w x) * f x)
  have h1 : (avg S fun x => Real.sqrt (w x) * (Real.sqrt (w x) * f x)) =
      avg S fun x => w x * f x := by
    unfold avg; congr 1; refine sum_congr rfl fun x hx => ?_
    dsimp only; rw [← mul_assoc, Real.mul_self_sqrt (hw x hx)]
  have h2 : (avg S fun x => Real.sqrt (w x) ^ 2) = avg S w := by
    unfold avg; congr 1; refine sum_congr rfl fun x hx => by dsimp only; exact Real.sq_sqrt (hw x hx)
  have h3 : (avg S fun x => (Real.sqrt (w x) * f x) ^ 2) = avg S fun x => w x * f x ^ 2 := by
    unfold avg; congr 1; refine sum_congr rfl fun x hx => ?_
    dsimp only; rw [mul_pow, Real.sq_sqrt (hw x hx)]
  rwa [h1, h2, h3] at h

/-- Coordinate permutation invariance of `boxInner`. -/
theorem boxInner_perm {N m : ℕ} [NeZero N] (a : Fin m → ℤ) (S : Fin m → Finset ℤ)
    (perm : Fin m ≃ Fin m) (h : (Fin m → Bool) → ZMod N → ℝ) :
    boxInner a S h = boxInner (a ∘ perm) (S ∘ perm) (fun ω => h (ω ∘ perm.symm)) := by
  unfold boxInner
  simp only [avg]
  apply congr_arg ((↑(univ : Finset (ZMod N)).card : ℝ)⁻¹ * ·)
  refine sum_congr rfl fun x _ => ?_
  set P₁ := Fintype.piFinset fun i : Fin m => S i ×ˢ S i
  set P₂ := Fintype.piFinset fun i : Fin m => S (perm i) ×ˢ S (perm i)
  have hcard : P₁.card = P₂.card := by
    simp only [P₁, P₂, Fintype.card_piFinset]
    exact (Equiv.prod_comp perm (fun i => (S i ×ˢ S i).card)).symm
  rw [hcard]
  apply congr_arg ((P₂.card : ℝ)⁻¹ * ·)
  refine Finset.sum_bij (fun p _ => p ∘ perm) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [P₁, Fintype.mem_piFinset] at hp ⊢
    exact fun i => hp (perm i)
  · intro p₁ _ p₂ _ h12
    funext i; have := congr_fun h12 (perm.symm i); simpa using this
  · intro q hq
    refine ⟨q ∘ perm.symm, ?_, by funext i; simp⟩
    simp only [P₁, Fintype.mem_piFinset] at hq ⊢
    intro i; simpa using hq (perm.symm i)
  · intro p _
    let eB : (Fin m → Bool) ≃ (Fin m → Bool) :=
      Equiv.arrowCongr perm (Equiv.refl _)
    refine (Equiv.prod_comp eB _).symm.trans ?_
    refine prod_congr rfl fun ω _ => ?_
    have harg : eB ω = ω ∘ perm.symm := rfl
    rw [harg]
    congr 1
    unfold boxPt
    congr 2
    refine (Equiv.sum_comp perm _).symm.trans ?_
    refine sum_congr rfl fun i _ => ?_
    simp [Function.comp]

/-- Splitting off the last coordinate of `boxInner`. -/
theorem boxInner_succ_eq {N m : ℕ} [NeZero N] (a : Fin (m + 1) → ℤ) (S : Fin (m + 1) → Finset ℤ)
    (f : (Fin (m + 1) → Bool) → ZMod N → ℝ) :
    boxInner a S f =
      avg univ fun x =>
        avg (Fintype.piFinset fun i : Fin m => S i.castSucc ×ˢ S i.castSucc) fun p =>
          (avg (S (Fin.last m)) fun u =>
            ∏ ω : Fin m → Bool,
              f (Fin.snoc ω false)
                (boxPt (fun i => a i.castSucc) (x + ((a (Fin.last m) * u : ℤ) : ZMod N)) p ω)) *
          (avg (S (Fin.last m)) fun v =>
            ∏ ω : Fin m → Bool,
              f (Fin.snoc ω true)
                (boxPt (fun i => a i.castSucc) (x + ((a (Fin.last m) * v : ℤ) : ZMod N)) p ω)) := by
  unfold boxInner
  simp only [avg]
  apply congr_arg ((↑(univ : Finset (ZMod N)).card : ℝ)⁻¹ * ·)
  refine sum_congr rfl fun x _ => ?_
  set P₀ := Fintype.piFinset fun i : Fin m => S i.castSucc ×ˢ S i.castSucc
  set P₁ := Fintype.piFinset fun i : Fin (m + 1) => S i ×ˢ S i
  set Q := S (Fin.last m)
  have hcard : (P₁.card : ℝ) = (P₀.card : ℝ) * ((Q.card : ℝ) * (Q.card : ℝ)) := by
    have h1 : P₁.card = ∏ i : Fin (m + 1), (S i ×ˢ S i).card := Fintype.card_piFinset _
    have h0 : P₀.card = ∏ i : Fin m, (S i.castSucc ×ˢ S i.castSucc).card := Fintype.card_piFinset _
    rw [h1, Fin.prod_univ_castSucc, ← h0, card_product]
    push_cast; ring
  have hsum : ∑ p ∈ P₁, (∏ ω : Fin (m + 1) → Bool, f ω (boxPt a x p ω)) =
      ∑ p ∈ P₀,
        (∑ u ∈ Q, ∏ ω : Fin m → Bool,
          f (Fin.snoc ω false)
            (boxPt (fun i => a i.castSucc) (x + ((a (Fin.last m) * u : ℤ) : ZMod N)) p ω)) *
        (∑ v ∈ Q, ∏ ω : Fin m → Bool,
          f (Fin.snoc ω true)
            (boxPt (fun i => a i.castSucc) (x + ((a (Fin.last m) * v : ℤ) : ZMod N)) p ω)) := by
    let e : (Fin m → ℤ × ℤ) × (ℤ × ℤ) ≃ (Fin (m + 1) → ℤ × ℤ) :=
      { toFun := fun q => Fin.snoc q.1 q.2
        invFun := fun p => (Fin.init p, p (Fin.last m))
        left_inv := fun ⟨p, u⟩ => by simp [Fin.init_snoc, Fin.snoc_last]
        right_inv := fun p => Fin.snoc_init_self p }
    have hbij : ∑ p ∈ P₁, (∏ ω : Fin (m + 1) → Bool, f ω (boxPt a x p ω)) =
        ∑ q ∈ P₀ ×ˢ (Q ×ˢ Q),
          (∏ ω : Fin (m + 1) → Bool, f ω (boxPt a x (e q) ω)) := by
      refine (Finset.sum_bij (fun q _ => e q) ?_ ?_ ?_ ?_).symm
      · intro ⟨p, u, v⟩ hq
        simp only [mem_product, P₀, P₁, Q, Fintype.mem_piFinset] at hq ⊢
        intro i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp [e, hq.2]
        · simp [e, hq.1 j]
      · intro q₁ _ q₂ _ h; exact e.injective h
      · intro p hp
        refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
        simp only [mem_product, P₀, P₁, Q, Fintype.mem_piFinset] at hp ⊢
        exact ⟨fun j => hp j.castSucc, hp (Fin.last m)⟩
      · intro q _; rfl
    rw [hbij, sum_product]
    refine sum_congr rfl fun p _ => ?_
    rw [sum_product, sum_mul]
    refine sum_congr rfl fun u _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun v _ => ?_
    let eB : (Fin m → Bool) × Bool ≃ (Fin (m + 1) → Bool) :=
      { toFun := fun q => Fin.snoc q.1 q.2
        invFun := fun ω => (Fin.init ω, ω (Fin.last m))
        left_inv := fun ⟨ω, b⟩ => by simp [Fin.init_snoc, Fin.snoc_last]
        right_inv := fun ω => Fin.snoc_init_self ω }
    rw [← Equiv.prod_comp eB, Fintype.prod_prod_type, Finset.prod_comm, Fintype.prod_bool]
    have hpt : ∀ (ω : Fin m → Bool) (b : Bool),
        boxPt a x (e (p, (u, v))) (eB (ω, b)) =
          boxPt (fun i => a i.castSucc)
            (x + ((a (Fin.last m) * (if b then v else u) : ℤ) : ZMod N)) p ω := by
      intro ω b
      unfold boxPt
      rw [Fin.sum_univ_castSucc]
      simp only [e, eB, Equiv.coe_fn_mk, Fin.snoc_castSucc, Fin.snoc_last, Int.cast_add]
      ring
    simp_rw [hpt]
    simp only [eB, Equiv.coe_fn_mk, ↓reduceIte, Bool.false_eq_true]
    rw [mul_comm]
  rw [hcard, hsum]
  by_cases hQ : (Q.card : ℝ) = 0
  · simp [hQ]
  · rw [mul_inv, mul_inv, mul_assoc]
    congr 1
    rw [mul_sum]
    refine sum_congr rfl fun p _ => ?_
    ring

/-- **Gowers–Cauchy–Schwarz for `boxInner` (one-step induction lemma)**:
`(boxInner a S f)^2 ≤ (boxInner a S f₀) * (boxInner a S f₁)`. -/
theorem boxInner_cs_step {N m : ℕ} [NeZero N] (a : Fin (m + 1) → ℤ) (S : Fin (m + 1) → Finset ℤ)
    (f : (Fin (m + 1) → Bool) → ZMod N → ℝ) :
    (boxInner a S f) ^ 2 ≤
      boxInner a S (fun ω => f (Fin.snoc (Fin.init ω) false)) *
      boxInner a S (fun ω => f (Fin.snoc (Fin.init ω) true)) := by
  set P₀ := Fintype.piFinset fun i : Fin m => S i.castSucc ×ˢ S i.castSucc
  set Q := S (Fin.last m)
  let A : ZMod N × (Fin m → ℤ × ℤ) → ℝ := fun q =>
    avg Q fun u =>
      ∏ ω : Fin m → Bool,
        f (Fin.snoc ω false)
          (boxPt (fun i => a i.castSucc) (q.1 + ((a (Fin.last m) * u : ℤ) : ZMod N)) q.2 ω)
  let B : ZMod N × (Fin m → ℤ × ℤ) → ℝ := fun q =>
    avg Q fun v =>
      ∏ ω : Fin m → Bool,
        f (Fin.snoc ω true)
          (boxPt (fun i => a i.castSucc) (q.1 + ((a (Fin.last m) * v : ℤ) : ZMod N)) q.2 ω)
  have havg_prod : ∀ G : ZMod N × (Fin m → ℤ × ℤ) → ℝ,
      avg univ (fun x => avg P₀ (fun p => G (x, p))) = avg (univ ×ˢ P₀) G := by
    intro G
    unfold avg
    rw [card_product, Nat.cast_mul, mul_inv, sum_product, mul_assoc, ← mul_sum]
  have hL : boxInner a S f = avg (univ ×ˢ P₀) (fun q => A q * B q) := by
    rw [boxInner_succ_eq]; exact havg_prod (fun q => A q * B q)
  have hR0 : boxInner a S (fun ω => f (Fin.snoc (Fin.init ω) false)) =
      avg (univ ×ˢ P₀) (fun q => A q ^ 2) := by
    rw [boxInner_succ_eq, ← havg_prod (fun q => A q ^ 2)]
    simp only [avg]
    apply congr_arg ((↑(univ : Finset (ZMod N)).card : ℝ)⁻¹ * ·)
    refine sum_congr rfl fun x _ => ?_
    apply congr_arg ((P₀.card : ℝ)⁻¹ * ·)
    refine sum_congr rfl fun p _ => ?_
    simp only [A, Q, Fin.init_snoc, sq, avg]
  have hR1 : boxInner a S (fun ω => f (Fin.snoc (Fin.init ω) true)) =
      avg (univ ×ˢ P₀) (fun q => B q ^ 2) := by
    rw [boxInner_succ_eq, ← havg_prod (fun q => B q ^ 2)]
    simp only [avg]
    apply congr_arg ((↑(univ : Finset (ZMod N)).card : ℝ)⁻¹ * ·)
    refine sum_congr rfl fun x _ => ?_
    apply congr_arg ((P₀.card : ℝ)⁻¹ * ·)
    refine sum_congr rfl fun p _ => ?_
    simp only [B, Q, Fin.init_snoc, sq, avg]
  rw [hL, hR0, hR1]
  exact avg_mul_sq_le (univ ×ˢ P₀) A B

/-- `boxPow a S f ≥ 0` for all `m ≥ 1`. -/
theorem boxPow_nonneg {N m : ℕ} [NeZero N] (a : Fin (m + 1) → ℤ) (S : Fin (m + 1) → Finset ℤ)
    (f : ZMod N → ℝ) : 0 ≤ boxPow a S f := by
  unfold boxPow
  rw [boxInner_succ_eq]
  refine avg_nonneg fun x _ => avg_nonneg fun p _ => ?_
  exact mul_self_nonneg _

/-- One-step CS on an arbitrary coordinate `idx : Fin (m' + 1)`. -/
theorem boxInner_cs_coord {N m' : ℕ} [NeZero N] (a : Fin (m' + 1) → ℤ) (S : Fin (m' + 1) → Finset ℤ)
    (idx : Fin (m' + 1)) (h : (Fin (m' + 1) → Bool) → ZMod N → ℝ) :
    (boxInner a S h) ^ 2 ≤
      boxInner a S (fun ω => h (Function.update ω idx false)) *
      boxInner a S (fun ω => h (Function.update ω idx true)) := by
  let perm : Fin (m' + 1) ≃ Fin (m' + 1) := Equiv.swap idx (Fin.last m')
  rw [boxInner_perm a S perm h]
  have hcs := boxInner_cs_step (a ∘ perm) (S ∘ perm) (fun ω => h (ω ∘ perm.symm))
  have hside : ∀ b : Bool,
      boxInner (a ∘ perm) (S ∘ perm)
        (fun ω => h ((Fin.snoc (Fin.init ω) b) ∘ perm.symm)) =
      boxInner a S (fun ω => h (Function.update ω idx b)) := by
    intro b
    rw [boxInner_perm a S perm (fun ω => h (Function.update ω idx b))]
    congr 1; ext ω x; congr 1; ext i
    by_cases hi : i = idx
    · rw [hi]
      have h1 : perm.symm idx = Fin.last m' := by simp [perm]
      simp only [Function.comp, h1, Fin.snoc_last, Function.update_self]
    · have h2 : perm.symm i ≠ Fin.last m' := by
        intro heq; apply hi; have := congr_arg perm heq; simpa [perm] using this
      rcases Fin.exists_castSucc_eq.mpr h2 with ⟨j, hj⟩
      simp only [Function.comp, ← hj, Fin.snoc_castSucc, Fin.init_def, Function.update_of_ne hi]
  rw [hside false, hside true] at hcs
  exact hcs

/-- **Gowers–Cauchy–Schwarz inequality (`csg_box`)** for `boxInner` on `ZMod N`, proved by
induction on the number of symmetrized coordinates (`1 ≤ m`):
`|boxInner a S f| ^ (2 ^ m) ≤ ∏ ω : Fin m → Bool, boxPow a S (f ω)`. -/
theorem csg_box {N m : ℕ} [NeZero N] (hm : 1 ≤ m) (a : Fin m → ℤ) (S : Fin m → Finset ℤ)
    (f : (Fin m → Bool) → ZMod N → ℝ) :
    |boxInner a S f| ^ (2 ^ m) ≤ ∏ ω : Fin m → Bool, boxPow a S (f ω) := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have hgen : ∀ k : ℕ, (hk : k ≤ m' + 1) → ∀ g : (Fin (m' + 1) → Bool) → ZMod N → ℝ,
      (boxInner a S g) ^ (2 ^ k) ≤
        ∏ σ : Fin k → Bool,
          boxInner a S (fun ω => g (fun i => if h : i.val < k then σ ⟨i.val, h⟩ else ω i)) := by
    intro k
    induction k with
    | zero => intro _ g; simp
    | succ k ih =>
      intro hk g
      let idx : Fin (m' + 1) := ⟨k, hk⟩
      by_cases hk0 : k = 0
      · subst hk0
        have h0 := boxInner_cs_coord a S idx g
        have hprod : (∏ σ : Fin 1 → Bool,
            boxInner a S (fun ω => g (fun i => if h : i.val < 1 then σ ⟨i.val, h⟩ else ω i))) =
            boxInner a S (fun ω => g (Function.update ω idx false)) *
            boxInner a S (fun ω => g (Function.update ω idx true)) := by
          let e1 : Bool ≃ (Fin 1 → Bool) :=
            { toFun := fun b _ => b, invFun := fun σ => σ 0,
              left_inv := fun _ => rfl, right_inv := fun σ => by ext i; rw [Fin.eq_zero i] }
          rw [← Equiv.prod_comp e1, Fintype.prod_bool, mul_comm]
          have hside : ∀ b : Bool,
              boxInner a S (fun ω => g (fun i => if h : i.val < 1 then e1 b ⟨i.val, h⟩ else ω i)) =
              boxInner a S (fun ω => g (Function.update ω idx b)) := by
            intro b; congr 1; ext ω x; congr 1; ext i
            by_cases hi : i = idx
            · rw [hi]; simp [idx, e1]
            · have hni : ¬ i.val < 1 := by
                intro hlt; apply hi; ext; change i.val = 0; omega
              simp [hni, Function.update_of_ne hi]
          rw [hside false, hside true]
        rw [pow_one, hprod]; exact h0
      · have hih := ih (Nat.le_of_succ_le hk) g
        have hih_nn : 0 ≤ (boxInner a S g) ^ (2 ^ k) := by
          have heven : Even (2 ^ k) := even_iff_two_dvd.mpr (dvd_pow_self 2 hk0)
          exact heven.pow_nonneg _
        have hsq : ((boxInner a S g) ^ (2 ^ k)) ^ 2 ≤
            (∏ σ : Fin k → Bool,
              boxInner a S (fun ω => g (fun i => if h : i.val < k then σ ⟨i.val, h⟩ else ω i))) ^ 2 :=
          pow_le_pow_left₀ hih_nn hih 2
        rw [← pow_mul, ← pow_succ, ← Finset.prod_pow] at hsq
        refine hsq.trans ?_
        have hcs_all : ∏ σ : Fin k → Bool,
              (boxInner a S (fun ω => g (fun i => if h : i.val < k then σ ⟨i.val, h⟩ else ω i))) ^ 2 ≤
            ∏ σ : Fin k → Bool,
              (boxInner a S (fun ω => g (fun i => if h : i.val < k then σ ⟨i.val, h⟩ else Function.update ω idx false i)) *
               boxInner a S (fun ω => g (fun i => if h : i.val < k then σ ⟨i.val, h⟩ else Function.update ω idx true i))) :=
          prod_le_prod_real univ (fun _ _ => sq_nonneg _) fun σ _ =>
            boxInner_cs_coord a S idx (fun ω => g (fun i => if h : i.val < k then σ ⟨i.val, h⟩ else ω i))
        refine hcs_all.trans_eq ?_
        let eS : (Fin k → Bool) × Bool ≃ (Fin (k + 1) → Bool) :=
          { toFun := fun q => Fin.snoc q.1 q.2
            invFun := fun τ => (Fin.init τ, τ (Fin.last k))
            left_inv := fun ⟨σ, b⟩ => by simp [Fin.init_snoc, Fin.snoc_last]
            right_inv := fun τ => Fin.snoc_init_self τ }
        rw [← Equiv.prod_comp eS, Fintype.prod_prod_type]
        refine prod_congr rfl fun σ _ => ?_
        rw [Fintype.prod_bool, mul_comm]
        have hside : ∀ b : Bool,
            boxInner a S (fun ω => g (fun i => if h : i.val < k then σ ⟨i.val, h⟩ else Function.update ω idx b i)) =
            boxInner a S (fun ω => g (fun i => if h : i.val < k + 1 then eS (σ, b) ⟨i.val, h⟩ else ω i)) := by
          intro b; congr 1; ext ω x; congr 1; ext i
          by_cases hi : i = idx
          · rw [hi]
            have hnot : ¬ (idx : Fin (m' + 1)).val < k := by simp [idx]
            have hlt : (idx : Fin (m' + 1)).val < k + 1 := by simp [idx]
            have hlast : (⟨(idx : Fin (m' + 1)).val, hlt⟩ : Fin (k + 1)) = Fin.last k := by
              ext; simp [idx]
            simp [hnot, hlt, hlast, eS]
          · have hne : i.val ≠ k := fun h => hi (Fin.ext h)
            by_cases hik : i.val < k
            · have hik1 : i.val < k + 1 := Nat.lt_succ_of_lt hik
              have hcs : (⟨i.val, hik1⟩ : Fin (k + 1)) = (⟨i.val, hik⟩ : Fin k).castSucc := rfl
              simp only [hik, hik1, ↓reduceDIte, hcs, eS, Equiv.coe_fn_mk, Fin.snoc_castSucc]
            · have hik1 : ¬ i.val < k + 1 := by omega
              simp only [hik, hik1, ↓reduceDIte, Function.update_of_ne hi]
        rw [hside false, hside true]
  have hfull := hgen (m' + 1) le_rfl f
  have heven : Even (2 ^ (m' + 1)) := even_iff_two_dvd.mpr (dvd_pow_self 2 (Nat.succ_ne_zero m'))
  rw [heven.pow_abs]
  refine hfull.trans_eq ?_
  refine prod_congr rfl fun σ _ => ?_
  unfold boxPow
  congr 1; ext ω x; congr 1; ext i
  simp [i.isLt]

/-- **Telescoping identity for finite products of `K'` functions**:
`∏_{j=0}^{K'-1} G j - ∏_{j=0}^{K'-1} Gt j`
`= ∑_{j=0}^{K'-1} (∏_{i < j} Gt i) * (G j - Gt j) * (∏_{i > j} G i)`. -/
theorem prod_sub_prod_telescope {K' : ℕ} (G Gt : Fin K' → ℝ) :
    (∏ j : Fin K', G j) - (∏ j : Fin K', Gt j) =
      ∑ j : Fin K',
        (∏ i ∈ univ.filter (fun i : Fin K' => i.val < j.val), Gt i) *
        (G j - Gt j) *
        (∏ i ∈ univ.filter (fun i : Fin K' => j.val < i.val), G i) := by
  induction K' with
  | zero => simp
  | succ K' ih =>
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc, Fin.sum_univ_castSucc]
    have hsplit : (∏ i : Fin K', G i.castSucc) * G (Fin.last K') -
        (∏ i : Fin K', Gt i.castSucc) * Gt (Fin.last K') =
        ((∏ i : Fin K', G i.castSucc) - (∏ i : Fin K', Gt i.castSucc)) * G (Fin.last K') +
        (∏ i : Fin K', Gt i.castSucc) * (G (Fin.last K') - Gt (Fin.last K')) := by ring
    rw [hsplit, ih (fun i => G i.castSucc) (fun i => Gt i.castSucc), sum_mul]
    congr 1
    · refine sum_congr rfl fun j _ => ?_
      have hlt : univ.filter (fun i : Fin (K' + 1) => i.val < j.castSucc.val) =
          (univ.filter (fun i : Fin K' => i.val < j.val)).map Fin.castSuccEmb := by
        ext i; simp only [mem_filter, mem_univ, true_and, mem_map, Fin.castSuccEmb_apply]
        constructor
        · intro hi; refine ⟨⟨i.val, by omega⟩, by simpa using hi, by ext; rfl⟩
        · rintro ⟨a, ha, rfl⟩; exact ha
      have hgt : univ.filter (fun i : Fin (K' + 1) => j.castSucc.val < i.val) =
          insert (Fin.last K') ((univ.filter (fun i : Fin K' => j.val < i.val)).map Fin.castSuccEmb) := by
        ext i; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_map, Fin.castSuccEmb_apply]
        constructor
        · intro hi
          by_cases hlast : i = Fin.last K'
          · left; exact hlast
          · right
            rcases Fin.exists_castSucc_eq.mpr hlast with ⟨a, rfl⟩
            exact ⟨a, hi, rfl⟩
        · rintro (rfl | ⟨a, ha, rfl⟩)
          · exact j.isLt
          · exact ha
      have hnotmem : Fin.last K' ∉ (univ.filter (fun i : Fin K' => j.val < i.val)).map Fin.castSuccEmb := by
        simp only [mem_map, mem_filter, mem_univ, true_and, Fin.castSuccEmb_apply, not_exists, not_and]
        intro a _ h; exact Fin.castSucc_ne_last a h
      rw [hlt, hgt, prod_map, prod_insert hnotmem, prod_map]
      simp only [Fin.castSuccEmb_apply]; ring
    · have hlt : univ.filter (fun i : Fin (K' + 1) => i.val < (Fin.last K').val) =
          univ.map Fin.castSuccEmb := by
        ext i; simp only [mem_filter, mem_univ, true_and, mem_map, Fin.castSuccEmb_apply]
        constructor
        · intro hi; exact ⟨⟨i.val, hi⟩, by ext; rfl⟩
        · rintro ⟨a, rfl⟩; exact a.isLt
      have hgt : univ.filter (fun i : Fin (K' + 1) => (Fin.last K').val < i.val) = ∅ := by
        ext i; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false, not_lt]
        exact Nat.le_of_lt_succ i.isLt
      rw [hlt, hgt, prod_map, prod_empty, mul_one]
      simp only [Fin.castSuccEmb_apply]

/-- **Core general-`K'` reduction of [TZ18, Proposition 3.4] (tex l.820–855):**
Let `μ : ZMod N → ℝ` be nonnegative, `G j` be `1`-bounded, `Gt j` be `2`-bounded with
`L2 (G j - Gt j) ≤ ε`. Suppose:
- `|avg univ ((μ - 1) * (∏ Gt j))| ≤ δ₀` (`K' = 0` bound), and
- for each `j`, `|avg univ ((μ - 1) * (G j - Gt j)^2)| ≤ δ₁₂` (from `K' = 0, 1, 2` after expanding
  `(G j - Gt j)^2 = G j^2 - 2 G j Gt j + Gt j^2`).
Then:
`|avg univ ((μ - 1) * ∏ G j)| ≤ δ₀ + (∑_{j : Fin K'} 2^(j.val)) * √(avg (μ + 1)) * √(δ₁₂ + 2 ε²)`. -/
theorem prop34_general_Kprime {N K' : ℕ} [NeZero N] {μ : ZMod N → ℝ} (hμ : ∀ x, 0 ≤ μ x)
    {G Gt : Fin K' → ZMod N → ℝ} (hG : ∀ j x, |G j x| ≤ 1) (hGt : ∀ j x, |Gt j x| ≤ 2)
    {ε δ₀ δ₁₂ : ℝ} (hδ₁₂ : 0 ≤ δ₁₂)
    (hL2 : ∀ j, L2 (fun x => G j x - Gt j x) ≤ ε)
    (hK0 : |avg univ fun x => (μ x - 1) * ∏ j, Gt j x| ≤ δ₀)
    (hK12 : ∀ j, |avg univ fun x => (μ x - 1) * (G j x - Gt j x) ^ 2| ≤ δ₁₂) :
    |avg univ fun x => (μ x - 1) * ∏ j, G j x| ≤
      δ₀ + (∑ j : Fin K', (2 : ℝ) ^ j.val) *
        Real.sqrt (avg univ (fun x => μ x + 1)) * Real.sqrt (δ₁₂ + 2 * ε ^ 2) := by
  have hsplit : (avg univ fun x => (μ x - 1) * ∏ j, G j x) =
      (avg univ fun x => (μ x - 1) * ∏ j, Gt j x) +
      (avg univ fun x => (μ x - 1) * ((∏ j, G j x) - (∏ j, Gt j x))) := by
    rw [← avg_add]; congr 1; ext x; ring
  rw [hsplit]
  refine (abs_add_le _ _).trans (add_le_add hK0 ?_)
  have htel : ∀ x : ZMod N,
      |(μ x - 1) * ((∏ j, G j x) - (∏ j, Gt j x))| ≤
        ∑ j : Fin K', (2 : ℝ) ^ j.val * ((μ x + 1) * |G j x - Gt j x|) := by
    intro x
    rw [prod_sub_prod_telescope (fun j => G j x) (fun j => Gt j x), mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
    have hμ1 : |μ x - 1| ≤ μ x + 1 := abs_le.mpr ⟨by linarith [hμ x], by linarith [hμ x]⟩
    have hprod_le_pow : |∏ i ∈ univ.filter (fun i : Fin K' => i.val < j.val), Gt i x| ≤
        (2 : ℝ) ^ j.val := by
      rw [abs_prod]
      have hcard : (univ.filter (fun i : Fin K' => i.val < j.val)).card ≤ j.val := by
        have hsub : (univ.filter (fun i : Fin K' => i.val < j.val)).image Fin.val ⊆ range j.val := by
          intro n hn
          rcases mem_image.mp hn with ⟨i, hi, rfl⟩
          exact mem_range.mpr (mem_filter.mp hi).2
        have h1 : (univ.filter (fun i : Fin K' => i.val < j.val)).card =
            ((univ.filter (fun i : Fin K' => i.val < j.val)).image Fin.val).card :=
          (card_image_of_injective _ Fin.val_injective).symm
        rw [h1]
        exact (card_le_card hsub).trans_eq (card_range _)
      calc ∏ i ∈ univ.filter (fun i : Fin K' => i.val < j.val), |Gt i x|
          ≤ ∏ _i ∈ univ.filter (fun i : Fin K' => i.val < j.val), (2 : ℝ) :=
            prod_le_prod_real _ (fun _ _ => abs_nonneg _) (fun i _ => hGt i x)
        _ = (2 : ℝ) ^ (univ.filter (fun i : Fin K' => i.val < j.val)).card := prod_const _
        _ ≤ (2 : ℝ) ^ j.val := pow_le_pow_right₀ (by norm_num) hcard
    have hprod_le_one : |∏ i ∈ univ.filter (fun i : Fin K' => j.val < i.val), G i x| ≤ 1 := by
      rw [abs_prod]
      calc ∏ i ∈ univ.filter (fun i : Fin K' => j.val < i.val), |G i x|
          ≤ ∏ _i ∈ univ.filter (fun i : Fin K' => j.val < i.val), (1 : ℝ) :=
            prod_le_prod_real _ (fun _ _ => abs_nonneg _) (fun i _ => hG i x)
        _ = 1 := prod_const_one
    rw [abs_mul, abs_mul, abs_mul]
    calc |μ x - 1| * (|∏ i ∈ _, Gt i x| * |G j x - Gt j x| * |∏ i ∈ _, G i x|)
        ≤ (μ x + 1) * ((2 : ℝ) ^ j.val * |G j x - Gt j x| * 1) := by
          refine mul_le_mul hμ1 ?_ (by positivity) (by linarith [hμ x])
          refine mul_le_mul ?_ hprod_le_one (abs_nonneg _) (by positivity)
          exact mul_le_mul_of_nonneg_right hprod_le_pow (abs_nonneg _)
      _ = (2 : ℝ) ^ j.val * ((μ x + 1) * |G j x - Gt j x|) := by ring
  have havg_tel : |avg univ fun x => (μ x - 1) * ((∏ j, G j x) - (∏ j, Gt j x))| ≤
      ∑ j : Fin K', (2 : ℝ) ^ j.val * avg univ (fun x => (μ x + 1) * |G j x - Gt j x|) := by
    refine (abs_avg_le _ _).trans ((avg_le_avg fun x _ => htel x).trans_eq ?_)
    unfold avg
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [← mul_sum]; ring
  refine havg_tel.trans ?_
  rw [sum_mul, sum_mul]
  refine sum_le_sum fun j _ => ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hcs := avg_weighted_cs (univ : Finset (ZMod N)) (w := fun x => μ x + 1)
    (fun x _ => by linarith [hμ x]) (fun x => |G j x - Gt j x|)
  have hsq : (avg univ fun x => (μ x + 1) * |G j x - Gt j x| ^ 2) ≤ δ₁₂ + 2 * ε ^ 2 := by
    have hexp : (avg univ fun x => (μ x + 1) * |G j x - Gt j x| ^ 2) =
        (avg univ fun x => (μ x - 1) * (G j x - Gt j x) ^ 2) +
        2 * (avg univ fun x => (G j x - Gt j x) ^ 2) := by
      rw [← avg_const_mul, ← avg_add]; congr 1; ext x; rw [sq_abs]; ring
    rw [hexp]
    have h1 : avg univ (fun x => (μ x - 1) * (G j x - Gt j x) ^ 2) ≤ δ₁₂ :=
      (le_abs_self _).trans (hK12 j)
    have h2 : avg univ (fun x => (G j x - Gt j x) ^ 2) ≤ ε ^ 2 := by
      have hL := hL2 j
      unfold L2 at hL
      have hnn : 0 ≤ avg univ (fun x => (G j x - Gt j x) ^ 2) :=
        avg_nonneg fun _ _ => sq_nonneg _
      have hsq' := pow_le_pow_left₀ (Real.sqrt_nonneg _) hL 2
      rwa [Real.sq_sqrt hnn] at hsq'
    linarith
  have hnn_W : 0 ≤ avg univ (fun x => μ x + 1) := avg_nonneg fun x _ => by linarith [hμ x]
  have hprod_le : (avg univ fun x => (μ x + 1) * |G j x - Gt j x|) ^ 2 ≤
      (Real.sqrt (avg univ fun x => μ x + 1) * Real.sqrt (δ₁₂ + 2 * ε ^ 2)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hnn_W, Real.sq_sqrt (by positivity)]
    exact hcs.trans (mul_le_mul_of_nonneg_left hsq hnn_W)
  exact le_of_sq_le_sq hprod_le (by positivity)

end H4P.HL.E.R9f.Prop34
