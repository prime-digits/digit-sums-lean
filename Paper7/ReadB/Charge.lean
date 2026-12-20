/-
  ReadB/Charge.lean — lem:charge (paper §5), the erasure inequality, in full.

  Setting (the form used in §6): `X` uniform on a finite set `F ⊆ {0,1}^N` of words that agree
  outside a coordinate set `I`; a map `t` (the term) with tested set `S (t x)`, such that
  * `t y = t x` forces `y` to agree with `x` on `S (t x)` (`x` satisfies its term), and
  * privacy: if `y ∈ F` agrees with `x` on `S (t x)` then `t y = t x`.
  All laws are uniform laws on finite sets or their conditional laws, so every entropy is an
  average of logarithms of cardinalities; the conditional law of `X_i` given `(t(X), X_{<i})` is
  the law of `y_i` for `y` uniform on the class `cls i x`.
-/
import Mathlib
import ReadB.Entropy
import ReadB.ChargeScalar

open Finset Real

namespace ReadB

/-! ## Generic finite tools -/

/-- Tower property for a key function: averaging over the classes of `κ` first. -/
theorem sum_tower {α K : Type*} [DecidableEq K] (F : Finset α) (κ : α → K) (φ : α → ℝ) :
    ∑ x ∈ F, φ x = ∑ x ∈ F, (∑ y ∈ F.filter (fun y => κ y = κ x), φ y)
      / ((F.filter (fun y => κ y = κ x)).card : ℝ) := by
  rw [← sum_fiberwise_of_maps_to (s := F) (t := F.image κ) (g := κ)
      (fun x hx => mem_image_of_mem κ hx) φ,
    ← sum_fiberwise_of_maps_to (s := F) (t := F.image κ) (g := κ)
      (fun x hx => mem_image_of_mem κ hx)]
  apply sum_congr rfl
  intro k hk
  obtain ⟨x0, hx0, rfl⟩ := mem_image.1 hk
  have hfib : ∀ x ∈ F.filter (fun x => κ x = κ x0),
      (∑ y ∈ F.filter (fun y => κ y = κ x), φ y) / ((F.filter (fun y => κ y = κ x)).card : ℝ)
      = (∑ y ∈ F.filter (fun y => κ y = κ x0), φ y)
          / ((F.filter (fun y => κ y = κ x0)).card : ℝ) := by
    intro x hx; rw [(mem_filter.1 hx).2]
  rw [sum_congr rfl hfib, sum_const, nsmul_eq_mul]
  have hne : (F.filter (fun y => κ y = κ x0)).Nonempty := ⟨x0, mem_filter.2 ⟨hx0, rfl⟩⟩
  have hpos : (0 : ℝ) < (F.filter (fun y => κ y = κ x0)).card := by
    exact_mod_cast hne.card_pos
  field_simp

/-- Tower property with an indicator: for `g` constant on the classes of `κ`,
`∑ g(x) 1[P0 x] = ∑ g(x) · (fraction of the class of x satisfying P0)`. -/
theorem sum_tower_ind {α K : Type*} [DecidableEq K] (F : Finset α) (κ : α → K) (g : α → ℝ)
    (P0 : α → Prop) [DecidablePred P0]
    (hg : ∀ x ∈ F, ∀ y ∈ F, κ y = κ x → g y = g x) :
    ∑ x ∈ F, g x * (if P0 x then 1 else 0)
      = ∑ x ∈ F, g x * ((((F.filter (fun y => κ y = κ x)).filter P0).card : ℝ)
          / ((F.filter (fun y => κ y = κ x)).card : ℝ)) := by
  rw [sum_tower F κ]
  apply sum_congr rfl
  intro x hx
  have : ∑ y ∈ F.filter (fun y => κ y = κ x), g y * (if P0 y then 1 else 0)
      = g x * (((F.filter (fun y => κ y = κ x)).filter P0).card : ℝ) := by
    rw [sum_congr rfl (g := fun y => g x * (if P0 y then 1 else 0))]
    · rw [← mul_sum, sum_boole]
    · intro y hy
      rw [hg x hx y (mem_filter.1 hy).1 (mem_filter.1 hy).2]
  rw [this, mul_div_assoc]

/-- Marginalisation of a product law on `Fin N → Bool`. -/
theorem sum_prod_marg {N : ℕ} (f : Fin N → Bool → ℝ) (hf : ∀ j, f j true + f j false = 1)
    (i : Fin N) (g : Bool → ℝ) :
    ∑ e : Fin N → Bool, (∏ j, f j (e j)) * g (e i) = f i true * g true + f i false * g false := by
  classical
  set f' : Fin N → Bool → ℝ := fun j b => if j = i then f j b * g b else f j b with hf'
  have h1 : ∀ e : Fin N → Bool, ∏ j, f' j (e j) = (∏ j, f j (e j)) * g (e i) := by
    intro e
    rw [← mul_prod_erase univ (fun j => f' j (e j)) (mem_univ i),
      ← mul_prod_erase univ (fun j => f j (e j)) (mem_univ i)]
    have : ∏ j ∈ univ.erase i, f' j (e j) = ∏ j ∈ univ.erase i, f j (e j) :=
      prod_congr rfl fun j hj => by simp [hf', ne_of_mem_erase hj]
    rw [this]; simp only [hf', if_pos rfl]; ring
  rw [sum_congr rfl fun e _ => (h1 e).symm, ← Fintype.prod_sum,
    ← mul_prod_erase univ _ (mem_univ i)]
  rw [prod_eq_one]
  · simp only [hf', if_pos rfl, Fintype.sum_bool, mul_one]
  · intro j hj
    simp only [hf', if_neg (ne_of_mem_erase hj), Fintype.sum_bool, hf j]

theorem sum_prod_one {N : ℕ} (f : Fin N → Bool → ℝ) (hf : ∀ j, f j true + f j false = 1) :
    ∑ e : Fin N → Bool, ∏ j, f j (e j) = 1 := by
  have := sum_prod_marg f hf
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [← Fintype.prod_sum]; simp
  · have h := this ⟨0, hN⟩ (fun _ => 1)
    simpa [hf] using h

/-! ## The charge setting -/

variable {N : ℕ} {τ : Type*} [DecidableEq τ]

/-- Key of `x` at level `i`: its term and its bits before `i`. -/
def ckey (t : (Fin N → Bool) → τ) (i : ℕ) (x : Fin N → Bool) : τ × (Fin N → Bool) :=
  (t x, fun j => if (j : ℕ) < i then x j else false)

/-- The class of `x` at level `i`: words of `F` with the same term and the same bits before `i`. -/
def cls (F : Finset (Fin N → Bool)) (t : (Fin N → Bool) → τ) (i : ℕ) (x : Fin N → Bool) :
    Finset (Fin N → Bool) :=
  F.filter fun y => ckey t i y = ckey t i x

/-- Conditional probability `P(X_i = a | t(X), X_{<i})` at `x`. -/
noncomputable def pc (F : Finset (Fin N → Bool)) (t : (Fin N → Bool) → τ) (i : Fin N)
    (x : Fin N → Bool) (a : Bool) : ℝ :=
  (((cls F t i x).filter fun y => y i = a).card : ℝ) / (cls F t i x).card

theorem self_mem_cls {F : Finset (Fin N → Bool)} {t : (Fin N → Bool) → τ} {x : Fin N → Bool}
    (hx : x ∈ F) (i : ℕ) : x ∈ cls F t i x := mem_filter.2 ⟨hx, rfl⟩

theorem ckey_succ (t : (Fin N → Bool) → τ) (i : Fin N) (x y : Fin N → Bool) :
    ckey t (i + 1) y = ckey t (i + 1) x ↔ ckey t i y = ckey t i x ∧ y i = x i := by
  simp only [ckey, Prod.mk.injEq, funext_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨⟨h1, fun j => ?_⟩, ?_⟩
    · have := h2 j
      by_cases hj : (j : ℕ) < i
      · rw [if_pos (by omega), if_pos (by omega)] at this; simp [hj, this]
      · simp [hj]
    · have := h2 i; simpa using this
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨h1, fun j => ?_⟩
    by_cases hj : (j : ℕ) < i
    · have := h2 j; simp only [hj, if_true] at this; simp [show (j : ℕ) < i + 1 by omega, this]
    · by_cases hji : (j : ℕ) = i
      · have : j = i := Fin.ext hji
        subst this; simp [h3]
      · simp [show ¬ (j : ℕ) < i + 1 by omega]

theorem cls_succ (F : Finset (Fin N → Bool)) (t : (Fin N → Bool) → τ) (i : Fin N)
    (x : Fin N → Bool) :
    cls F t (i + 1) x = (cls F t i x).filter fun y => y i = x i := by
  ext y; simp only [cls, mem_filter, ckey_succ]; tauto

theorem cls_top {F : Finset (Fin N → Bool)} (t : (Fin N → Bool) → τ) {x : Fin N → Bool}
    (hx : x ∈ F) : cls F t N x = {x} := by
  ext y
  simp only [cls, mem_filter, mem_singleton]
  constructor
  · rintro ⟨_, h⟩
    funext j
    have := congrArg (fun k => k.2 j) h
    simpa [ckey, j.isLt] using this
  · rintro rfl; exact ⟨hx, rfl⟩

theorem cls_card_pos {F : Finset (Fin N → Bool)} {t : (Fin N → Bool) → τ} {x : Fin N → Bool}
    (hx : x ∈ F) (i : ℕ) : (0 : ℝ) < (cls F t i x).card := by
  exact_mod_cast card_pos.2 ⟨x, self_mem_cls hx i⟩

theorem pc_self {F : Finset (Fin N → Bool)} {t : (Fin N → Bool) → τ} {x : Fin N → Bool}
    (hx : x ∈ F) (i : Fin N) :
    pc F t i x (x i) = ((cls F t (i + 1) x).card : ℝ) / (cls F t i x).card := by
  rw [pc, cls_succ]

theorem pc_self_pos {F : Finset (Fin N → Bool)} {t : (Fin N → Bool) → τ} {x : Fin N → Bool}
    (hx : x ∈ F) (i : Fin N) : 0 < pc F t i x (x i) := by
  rw [pc_self hx]; exact div_pos (cls_card_pos hx _) (cls_card_pos hx _)

theorem pc_le_one (F : Finset (Fin N → Bool)) (t : (Fin N → Bool) → τ) (i : Fin N)
    (x : Fin N → Bool) (a : Bool) : pc F t i x a ≤ 1 := by
  unfold pc
  rcases (cls F t i x).card.eq_zero_or_pos with h | h
  · simp [h]
  · rw [div_le_one (by exact_mod_cast h)]; exact_mod_cast card_filter_le _ _

theorem pc_nonneg (F : Finset (Fin N → Bool)) (t : (Fin N → Bool) → τ) (i : Fin N)
    (x : Fin N → Bool) (a : Bool) : 0 ≤ pc F t i x a := by unfold pc; positivity

theorem pc_add {F : Finset (Fin N → Bool)} {t : (Fin N → Bool) → τ} {x : Fin N → Bool}
    (hx : x ∈ F) (i : Fin N) : pc F t i x true + pc F t i x false = 1 := by
  unfold pc
  rw [← add_div, div_eq_one_iff_eq (cls_card_pos hx _).ne']
  have := card_filter_add_card_filter_not (s := cls F t i x) (fun y => y i = true)
  have e : ((cls F t i x).filter fun y => ¬ y i = true) = (cls F t i x).filter fun y => y i = false := by
    congr 1; ext y; simp
  rw [e] at this
  exact_mod_cast this

/-- `pc` depends only on the key. -/
theorem pc_congr {F : Finset (Fin N → Bool)} {t : (Fin N → Bool) → τ} {x y : Fin N → Bool}
    (i : Fin N) (h : ckey t i y = ckey t i x) (a : Bool) : pc F t i y a = pc F t i x a := by
  unfold pc cls; rw [h]

/-- **Chain rule (telescoping).** `∑_i log P(X_i = x_i | t, x_{<i}) = - log |class of t(x)|`. -/
theorem sum_log_pc {F : Finset (Fin N → Bool)} (t : (Fin N → Bool) → τ) {x : Fin N → Bool}
    (hx : x ∈ F) :
    ∑ i : Fin N, Real.log (pc F t i x (x i)) = - Real.log (cls F t 0 x).card := by
  have h : ∀ i : Fin N, Real.log (pc F t i x (x i))
      = Real.log (cls F t (i + 1) x).card - Real.log (cls F t i x).card := by
    intro i
    rw [pc_self hx, Real.log_div (cls_card_pos hx _).ne' (cls_card_pos hx _).ne']
  rw [sum_congr rfl fun i _ => h i,
    Fin.sum_univ_eq_sum_range (fun i => Real.log (cls F t (i + 1) x).card
      - Real.log (cls F t i x).card), sum_range_sub (fun i => Real.log (cls F t i x).card),
    cls_top t hx]
  simp

/-! ## Step 1 (eq:chain) and Step 2 -/

/-- `E log (P(X_i = x_i | t, X_{<i}) / P(X_i = x_i))`, i.e. `E KL(p' ‖ p)` at site `i`. -/
noncomputable def Dsite (F : Finset (Fin N → Bool)) (t : (Fin N → Bool) → τ) (i : Fin N) : ℝ :=
  (F.card : ℝ)⁻¹ * ∑ x ∈ F, Real.log (pc F t i x (x i) / margAt F i (x i))

/-- `H(t(X))` for `X` uniform on `F`: `log |F| - E log |class of t(X)|`. -/
noncomputable def Hterm (F : Finset (Fin N → Bool)) (t : (Fin N → Bool) → τ) : ℝ :=
  Real.log F.card - (F.card : ℝ)⁻¹ * ∑ x ∈ F, Real.log (F.filter fun y => t y = t x).card

/-- Total correlation of the uniform law on `F`. -/
noncomputable def TC (F : Finset (Fin N → Bool)) : ℝ :=
  ∑ i, binEntropy (marg F i) - Real.log F.card

theorem margAt_eq (F : Finset (Fin N → Bool)) (i : Fin N) (a : Bool) :
    margAt F i a = if a then marg F i else 1 - marg F i := rfl

theorem sum_log_margAt (F : Finset (Fin N → Bool)) (hF : F.Nonempty) (i : Fin N) :
    ∑ x ∈ F, Real.log (margAt F i (x i)) = - (F.card : ℝ) * binEntropy (marg F i) := by
  have hc : (0 : ℝ) < F.card := by exact_mod_cast hF.card_pos
  have hsplit : ∑ x ∈ F, Real.log (margAt F i (x i))
      = (F.filter fun x => x i = true).card * Real.log (marg F i)
        + (F.filter fun x => x i = false).card * Real.log (1 - marg F i) := by
    rw [← sum_filter_add_sum_filter_not F (fun x => x i = true)]
    congr 1
    · rw [sum_congr rfl (g := fun _ => Real.log (marg F i))]
      · simp
      · intro x hx; simp [margAt, (mem_filter.1 hx).2]
    · have e : (F.filter fun x => ¬ x i = true) = F.filter fun x => x i = false := by
        congr 1; ext x; simp
      rw [e, sum_congr rfl (g := fun _ => Real.log (1 - marg F i))]
      · simp
      · intro x hx; simp [margAt, (mem_filter.1 hx).2]
  rw [hsplit]
  have h1 : ((F.filter fun x => x i = true).card : ℝ) = F.card * marg F i := by
    unfold marg; field_simp
  have h0 : ((F.filter fun x => x i = false).card : ℝ) = F.card * (1 - marg F i) := by
    rw [one_sub_marg F hF]; field_simp
  rw [h1, h0, binEntropy, Real.log_inv, Real.log_inv]
  ring

theorem TC_nonneg (F : Finset (Fin N → Bool)) (hF : F.Nonempty) : 0 ≤ TC F := by
  unfold TC; linarith [log_card_le_sum_binEntropy F hF]

/-- **Step 1, eq:chain.** `∑_i E KL(p'‖p) = H(t(X)) + TC(X)`. -/
theorem sum_Dsite (F : Finset (Fin N → Bool)) (hF : F.Nonempty) (t : (Fin N → Bool) → τ) :
    ∑ i, Dsite F t i = Hterm F t + TC F := by
  have hc : (0 : ℝ) < F.card := by exact_mod_cast hF.card_pos
  have hsplit : ∀ i, Dsite F t i = (F.card : ℝ)⁻¹ * ∑ x ∈ F, Real.log (pc F t i x (x i))
      + binEntropy (marg F i) := by
    intro i
    unfold Dsite
    rw [sum_congr rfl (g := fun x => Real.log (pc F t i x (x i)) - Real.log (margAt F i (x i)))
      (fun x hx => Real.log_div (pc_self_pos hx i).ne' (margAt_pos F hF hx i).ne'),
      sum_sub_distrib, sum_log_margAt F hF i]
    field_simp; ring
  rw [sum_congr rfl fun i _ => hsplit i, sum_add_distrib, ← mul_sum, sum_comm,
    sum_congr rfl fun x hx => sum_log_pc t hx]
  have : ∀ x ∈ F, (cls F t 0 x) = F.filter fun y => t y = t x := by
    intro x hx; ext y; simp [cls, ckey]
  rw [sum_congr rfl fun x hx => by rw [this x hx]]
  unfold Hterm TC
  rw [sum_neg_distrib]; ring

/-- **Step 2.** At every site, `E KL(p'‖p) ≤ H(X_i)`. -/
theorem Dsite_le_binEntropy (F : Finset (Fin N → Bool)) (hF : F.Nonempty)
    (t : (Fin N → Bool) → τ) (i : Fin N) : Dsite F t i ≤ binEntropy (marg F i) := by
  have hc : (0 : ℝ) < F.card := by exact_mod_cast hF.card_pos
  unfold Dsite
  rw [sum_congr rfl (g := fun x => Real.log (pc F t i x (x i)) - Real.log (margAt F i (x i)))
      (fun x hx => Real.log_div (pc_self_pos hx i).ne' (margAt_pos F hF hx i).ne'),
      sum_sub_distrib, sum_log_margAt F hF i]
  have : ∑ x ∈ F, Real.log (pc F t i x (x i)) ≤ 0 :=
    sum_nonpos fun x hx => Real.log_nonpos (pc_self_pos hx i).le (pc_le_one _ _ _ _ _)
  have e : (F.card : ℝ)⁻¹ * (∑ x ∈ F, Real.log (pc F t i x (x i))
      - -(F.card : ℝ) * binEntropy (marg F i))
      = (F.card : ℝ)⁻¹ * ∑ x ∈ F, Real.log (pc F t i x (x i)) + binEntropy (marg F i) := by
    field_simp; ring
  rw [e]
  have : (F.card : ℝ)⁻¹ * ∑ x ∈ F, Real.log (pc F t i x (x i)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) this
  linarith

/-! ## Step 3: moderate sites -/

/-- The weight `W_i = h(p_i(x_i)) / p_i(x_i)`. -/
noncomputable def wgt (F : Finset (Fin N → Bool)) (i : Fin N) (x : Fin N → Bool) : ℝ :=
  binEntropy (marg F i) / margAt F i (x i)

theorem wgt_nonneg (F : Finset (Fin N → Bool)) (i : Fin N) (x : Fin N → Bool) :
    0 ≤ wgt F i x := by
  unfold wgt
  have h0 := marg_nonneg F i; have h1 := marg_le_one F i
  apply div_nonneg (binEntropy_nonneg h0 h1)
  rw [margAt_eq]; split_ifs <;> linarith

/-- `R = max(p'/p, (1-p')/(1-p))`. -/
noncomputable def Rm (F : Finset (Fin N → Bool)) (t : (Fin N → Bool) → τ) (i : Fin N)
    (x : Fin N → Bool) : ℝ :=
  max (pc F t i x true / marg F i) (pc F t i x false / (1 - marg F i))

/-- The excess `e_i = (E[1_O R] - 1)_+`. -/
noncomputable def eExc (F : Finset (Fin N → Bool)) (t : (Fin N → Bool) → τ)
    (S : τ → Finset (Fin N)) (i : Fin N) : ℝ :=
  max ((F.card : ℝ)⁻¹ * ∑ x ∈ F, (if i ∈ S (t x) then 0 else Rm F t i x) - 1) 0

theorem tower_pc (F : Finset (Fin N → Bool)) (t : (Fin N → Bool) → τ) (i : Fin N)
    (g : (Fin N → Bool) → ℝ) (hg : ∀ x ∈ F, ∀ y ∈ F, ckey t i y = ckey t i x → g y = g x)
    (a : Bool) :
    ∑ x ∈ F, (if x i = a then g x else 0) = ∑ x ∈ F, g x * pc F t i x a := by
  have h := sum_tower_ind F (ckey t i) g (fun x => x i = a) hg
  rw [show ∑ x ∈ F, (if x i = a then g x else 0) = ∑ x ∈ F, g x * (if x i = a then 1 else 0) by
    simp [mul_ite], h]
  rfl

theorem pc_tested {F : Finset (Fin N → Bool)} {t : (Fin N → Bool) → τ} {S : τ → Finset (Fin N)}
    (hdet : ∀ x ∈ F, ∀ y ∈ F, t y = t x → ∀ j ∈ S (t x), y j = x j)
    {x : Fin N → Bool} (hx : x ∈ F) {i : Fin N} (hi : i ∈ S (t x)) : pc F t i x (x i) = 1 := by
  unfold pc
  have : ((cls F t i x).filter fun y => y i = x i) = cls F t i x := by
    apply filter_true_of_mem
    intro y hy
    have hy' := mem_filter.1 hy
    exact hdet x hx y hy'.1 (congrArg Prod.fst hy'.2) i hi
  rw [this, div_self (cls_card_pos hx _).ne']

set_option maxHeartbeats 1000000 in
/-- **Step 3.** At a moderate site, `E KL(p'‖p) ≤ E[1_{i∈S} W_i] + e_i`. -/
theorem Dsite_moderate (F : Finset (Fin N → Bool)) (hF : F.Nonempty) (t : (Fin N → Bool) → τ)
    (S : τ → Finset (Fin N)) (hdet : ∀ x ∈ F, ∀ y ∈ F, t y = t x → ∀ j ∈ S (t x), y j = x j)
    (i : Fin N) (hp0 : 0 < marg F i) (hp1 : marg F i < 1) :
    Dsite F t i ≤ (F.card : ℝ)⁻¹ * ∑ x ∈ F, (if i ∈ S (t x) then wgt F i x else 0)
      + eExc F t S i := by
  have hc : (0 : ℝ) < F.card := by exact_mod_cast hF.card_pos
  set p := marg F i with hpdef
  set n := (F.card : ℝ) with hn
  have hq : 0 < 1 - p := by linarith
  -- abbreviations
  set u : (Fin N → Bool) → ℝ := fun x => pc F t i x true with hu
  have hpc0 : ∀ x ∈ F, pc F t i x false = 1 - u x := fun x hx => by
    have := pc_add (t := t) hx i; simp only [hu]; linarith
  have hgO : ∀ (φ : (Fin N → Bool) → ℝ), (∀ x ∈ F, ∀ y ∈ F, ckey t i y = ckey t i x → φ y = φ x) →
      ∀ x ∈ F, ∀ y ∈ F, ckey t i y = ckey t i x →
        (if i ∈ S (t y) then 0 else φ y) = (if i ∈ S (t x) then 0 else φ x) := by
    intro φ hφ x hx y hy h
    have ht : t y = t x := congrArg Prod.fst h
    rw [ht, hφ x hx y hy h]
  have hpcc : ∀ a, ∀ x ∈ F, ∀ y ∈ F, ckey t i y = ckey t i x → pc F t i y a = pc F t i x a :=
    fun a x _ y _ h => pc_congr i h a
  -- q's, P's
  set q1 := n⁻¹ * ∑ x ∈ F, (if i ∈ S (t x) then (if x i = true then 1 else 0) else 0) with hq1
  set q0 := n⁻¹ * ∑ x ∈ F, (if i ∈ S (t x) then (if x i = false then 1 else 0) else 0) with hq0
  set Pp := n⁻¹ * ∑ x ∈ F, (if i ∈ S (t x) then 0 else max (u x - p) 0) with hPp
  set Pm := n⁻¹ * ∑ x ∈ F, (if i ∈ S (t x) then 0 else max (p - u x) 0) with hPm
  set Ku := n⁻¹ * ∑ x ∈ F, (if i ∈ S (t x) then 0 else klB (u x) p) with hKu
  -- (a) decomposition of Dsite
  have hlogs : ∀ x ∈ F, Real.log (pc F t i x (x i) / margAt F i (x i))
      = (if i ∈ S (t x) then (if x i = true then Real.log (1 / p) else Real.log (1 / (1 - p)))
          else 0)
        + ((if x i = true then (if i ∈ S (t x) then 0 else Real.log (u x) - Real.log p) else 0)
          + (if x i = false then (if i ∈ S (t x) then 0
              else Real.log (pc F t i x false) - Real.log (1 - p)) else 0)) := by
    intro x hx
    by_cases hS : i ∈ S (t x)
    · rw [pc_tested hdet hx hS, if_pos hS]
      cases hxi : x i <;> simp [margAt_eq, hxi, hS, ← hpdef]
    · rw [if_neg hS]
      have hpos := pc_self_pos (t := t) hx i
      cases hxi : x i
      · rw [hxi] at hpos
        simp only [hxi, margAt_eq, Bool.false_eq_true, if_false, hS, if_true, zero_add]
        rw [Real.log_div hpos.ne' hq.ne']
      · rw [hxi] at hpos
        simp only [hxi, margAt_eq, if_true, hS, if_false, zero_add]
        rw [Real.log_div hpos.ne' hp0.ne']; simp [hu]
  have hT1 : ∑ x ∈ F, (if x i = true then (if i ∈ S (t x) then 0 else Real.log (u x) - Real.log p)
      else 0) = ∑ x ∈ F, (if i ∈ S (t x) then 0 else Real.log (u x) - Real.log p) * u x := by
    apply tower_pc F t i _ _ true
    apply hgO _ (fun x hx y hy h => by simp only [hu]; rw [pc_congr i h])
  have hT0 : ∑ x ∈ F, (if x i = false then (if i ∈ S (t x) then 0
      else Real.log (pc F t i x false) - Real.log (1 - p)) else 0)
      = ∑ x ∈ F, (if i ∈ S (t x) then 0 else Real.log (pc F t i x false) - Real.log (1 - p))
        * pc F t i x false := by
    apply tower_pc F t i _ _ false
    apply hgO _ (fun x hx y hy h => by rw [pc_congr i h])
  have hDs : Dsite F t i = (q1 * Real.log (1 / p) + q0 * Real.log (1 / (1 - p))) + Ku := by
    unfold Dsite
    rw [sum_congr rfl hlogs, sum_add_distrib, sum_add_distrib, hT1, hT0, ← sum_add_distrib]
    have e1 : ∀ x ∈ F, (if i ∈ S (t x) then 0 else Real.log (u x) - Real.log p) * u x
        + (if i ∈ S (t x) then 0 else Real.log (pc F t i x false) - Real.log (1 - p))
          * pc F t i x false = (if i ∈ S (t x) then 0 else klB (u x) p) := by
      intro x hx
      split_ifs
      · ring
      · rw [hpc0 x hx, klB, binEntropy, Real.log_inv, Real.log_inv]; ring
    have e2 : ∀ x ∈ F, (if i ∈ S (t x) then (if x i = true then Real.log (1 / p)
        else Real.log (1 / (1 - p))) else 0)
        = (if i ∈ S (t x) then (if x i = true then 1 else 0) else 0) * Real.log (1 / p)
          + (if i ∈ S (t x) then (if x i = false then 1 else 0) else 0) * Real.log (1 / (1 - p)) := by
      intro x hx
      by_cases hS : i ∈ S (t x) <;> cases hxi : x i <;> simp [hS, hxi]
    rw [sum_congr rfl e1, sum_congr rfl e2, sum_add_distrib, ← sum_mul, ← sum_mul]
    simp only [hq1, hq0, hKu]; ring
  -- (b) the untested part via the secants
  have hKub : Ku ≤ Pp / (1 - p) * Real.log (1 / p) + Pm / p * Real.log (1 / (1 - p)) := by
    have : ∀ x ∈ F, (if i ∈ S (t x) then 0 else klB (u x) p)
        ≤ (if i ∈ S (t x) then 0 else max (u x - p) 0) / (1 - p) * Real.log (1 / p)
          + (if i ∈ S (t x) then 0 else max (p - u x) 0) / p * Real.log (1 / (1 - p)) := by
      intro x hx
      split_ifs
      · simp
      · exact klB_secant hp0 hp1 (pc_nonneg _ _ _ _ _) (pc_le_one _ _ _ _ _)
    have h := sum_le_sum this
    rw [sum_add_distrib, ← sum_mul, ← sum_mul, ← sum_div, ← sum_div] at h
    simp only [hKu, hPp, hPm]
    have hn0 : 0 ≤ n⁻¹ := by positivity
    have := mul_le_mul_of_nonneg_left h hn0
    rw [mul_add] at this
    calc _ ≤ _ := this
      _ = _ := by ring
  -- (c) the weights on tested sites
  have hW : n⁻¹ * ∑ x ∈ F, (if i ∈ S (t x) then wgt F i x else 0)
      = binEntropy p * (q1 / p + q0 / (1 - p)) := by
    have : ∀ x ∈ F, (if i ∈ S (t x) then wgt F i x else 0)
        = binEntropy p * ((if i ∈ S (t x) then (if x i = true then 1 else 0) else 0) / p
          + (if i ∈ S (t x) then (if x i = false then 1 else 0) else 0) / (1 - p)) := by
      intro x hx
      unfold wgt; rw [margAt_eq]
      by_cases hS : i ∈ S (t x) <;> cases hxi : x i <;> simp [hS, hxi, div_eq_mul_inv, ← hpdef]
    rw [sum_congr rfl this, ← mul_sum, sum_add_distrib, ← sum_div, ← sum_div]
    simp only [hq1, hq0]; field_simp
  -- (d) the two linear relations
  have hO : n⁻¹ * ∑ x ∈ F, (if i ∈ S (t x) then (0:ℝ) else 1) = 1 - (q0 + q1) := by
    have : ∀ x ∈ F, (if i ∈ S (t x) then (0:ℝ) else 1)
        = 1 - ((if i ∈ S (t x) then (if x i = false then 1 else 0) else 0)
          + (if i ∈ S (t x) then (if x i = true then 1 else 0) else 0)) := by
      intro x hx
      by_cases hS : i ∈ S (t x) <;> cases hxi : x i <;> simp [hS, hxi]
    rw [sum_congr rfl this, sum_sub_distrib, sum_add_distrib]
    simp only [hq1, hq0, sum_const, nsmul_eq_mul, mul_one]
    field_simp; ring
  have hR : ∀ x ∈ F, (if i ∈ S (t x) then 0 else Rm F t i x)
      = (if i ∈ S (t x) then (0:ℝ) else 1) + (if i ∈ S (t x) then 0 else max (u x - p) 0) / p
        + (if i ∈ S (t x) then 0 else max (p - u x) 0) / (1 - p) := by
    intro x hx
    split_ifs
    · simp
    · unfold Rm; rw [hpc0 x hx, ← hpdef]; simp only [hu]
      rcases le_total p (pc F t i x true) with h | h
      · have hd : (1 - pc F t i x true) / (1 - p) ≤ pc F t i x true / p := by
          rw [div_le_div_iff₀ hq hp0]; nlinarith
        rw [max_eq_left hd, max_eq_left (show (0:ℝ) ≤ pc F t i x true - p by linarith),
          max_eq_right (show p - pc F t i x true ≤ 0 by linarith)]
        field_simp; ring
      · have hd : pc F t i x true / p ≤ (1 - pc F t i x true) / (1 - p) := by
          rw [div_le_div_iff₀ hp0 hq]; nlinarith
        rw [max_eq_right hd, max_eq_right (show pc F t i x true - p ≤ 0 by linarith),
          max_eq_left (show (0:ℝ) ≤ p - pc F t i x true by linarith)]
        field_simp; ring
  have h1 : Pp / p + Pm / (1 - p) ≤ (q0 + q1) + eExc F t S i := by
    have hE : n⁻¹ * ∑ x ∈ F, (if i ∈ S (t x) then 0 else Rm F t i x)
        = (1 - (q0 + q1)) + Pp / p + Pm / (1 - p) := by
      rw [sum_congr rfl hR, sum_add_distrib, sum_add_distrib, ← sum_div, ← sum_div, mul_add,
        mul_add, hO]
      simp only [hPp, hPm]; ring
    have := le_max_left (n⁻¹ * ∑ x ∈ F, (if i ∈ S (t x) then 0 else Rm F t i x) - 1) 0
    unfold eExc; rw [← hn]; linarith
  have h2 : Pp - Pm = p * (q0 + q1) - q1 := by
    -- E[1_O (u - p)] = E[1_O 1(x_i = 1)] - p E[1_O]
    have hdiff : ∀ x ∈ F, (if i ∈ S (t x) then 0 else max (u x - p) 0)
        - (if i ∈ S (t x) then 0 else max (p - u x) 0)
        = (if i ∈ S (t x) then 0 else 1) * u x - p * (if i ∈ S (t x) then (0:ℝ) else 1) := by
      intro x hx; split_ifs
      · ring
      · rcases le_total p (u x) with h | h
        · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
        · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
    have htow : ∑ x ∈ F, (if i ∈ S (t x) then (0:ℝ) else 1) * u x
        = ∑ x ∈ F, (if x i = true then (if i ∈ S (t x) then (0:ℝ) else 1) else 0) := by
      rw [tower_pc F t i _ _ true]
      apply hgO _ (fun _ _ _ _ _ => rfl)
    have hmarg : n⁻¹ * ∑ x ∈ F, (if x i = true then (1:ℝ) else 0) = p := by
      rw [sum_boole]; simp only [hpdef, marg, hn]; field_simp
    have hsplit : ∀ x ∈ F, (if x i = true then (if i ∈ S (t x) then (0:ℝ) else 1) else 0)
        = (if x i = true then (1:ℝ) else 0)
          - (if i ∈ S (t x) then (if x i = true then 1 else 0) else 0) := by
      intro x hx; split_ifs <;> simp
    have : Pp - Pm = n⁻¹ * (∑ x ∈ F, (if x i = true then (1:ℝ) else 0)
        - ∑ x ∈ F, (if i ∈ S (t x) then (if x i = true then 1 else 0) else 0))
        - p * (n⁻¹ * ∑ x ∈ F, (if i ∈ S (t x) then (0:ℝ) else 1)) := by
      simp only [hPp, hPm]
      rw [← mul_sub, ← sum_sub_distrib, sum_congr rfl hdiff, sum_sub_distrib, htow,
        sum_congr rfl hsplit, sum_sub_distrib, ← mul_sum]
      ring
    rw [this, hO, mul_sub, hmarg]
    simp only [hq1]; ring
  obtain ⟨hPpb, hPmb⟩ := charge_step3 hp0 hp1 h1 h2
  have hcomb := charge_combine hp0 hp1 hPpb hPmb hKub
  have he0 : 0 ≤ eExc F t S i := le_max_right _ _
  have hh : binEntropy p * eExc F t S i ≤ eExc F t S i := by
    have : binEntropy p ≤ 1 := by
      have := binEntropy_le_log_two (p := p)
      have := Real.log_two_lt_d9; norm_num at this; linarith
    nlinarith
  rw [hDs, hW]
  linarith

/-! ## Step 4: the erasure word -/

section Erasure

variable (F : Finset (Fin N → Bool)) (t : (Fin N → Bool) → τ) (S : τ → Finset (Fin N))

/-- The symbol `â_i` maximising `P(X_i = a | t, X_{<i}) / p_i(a)` (ties towards `1`). -/
noncomputable def ahat (i : Fin N) (x : Fin N → Bool) : Bool :=
  decide (pc F t i x false / (1 - marg F i) ≤ pc F t i x true / marg F i)

theorem ahat_congr {i : Fin N} {x y : Fin N → Bool} (h : ckey t i y = ckey t i x) :
    ahat F t i y = ahat F t i x := by
  unfold ahat; rw [pc_congr i h, pc_congr i h]

open Classical in
/-- Used sites: moderate with positive excess. -/
noncomputable def Used (η : ℝ) : Finset (Fin N) :=
  univ.filter fun i => η ≤ marg F i ∧ marg F i ≤ 1 - η ∧ 0 < eExc F t S i

/-- Site `i` of `x` may be erased. -/
def Er (η : ℝ) (i : Fin N) (x : Fin N → Bool) : Prop :=
  i ∈ Used F t S η ∧ i ∉ S (t x) ∧ x i = ahat F t i x

open Classical in
/-- Erasure probability `ū_i` given `X = x`. -/
noncomputable def ubar (σ η : ℝ) (i : Fin N) (x : Fin N → Bool) : ℝ :=
  if Er F t S η i x then σ / margAt F i (x i) else 0

theorem mem_Used {η : ℝ} {i : Fin N} :
    i ∈ Used F t S η ↔ η ≤ marg F i ∧ marg F i ≤ 1 - η ∧ 0 < eExc F t S i := by
  classical
  unfold Used; simp

theorem margAt_ge_of_used {η : ℝ} {i : Fin N} (hi : i ∈ Used F t S η) (a : Bool) :
    η ≤ margAt F i a := by
  obtain ⟨h1, h2, _⟩ := (mem_Used F t S).1 hi
  rw [margAt_eq]; split_ifs <;> linarith

/-- `E ū_i = σ (1 + e_i)` at a used site. -/
theorem sum_ubar (hF : F.Nonempty) {σ η : ℝ} (hη0 : 0 < η) {i : Fin N}
    (hi : i ∈ Used F t S η) :
    (F.card : ℝ)⁻¹ * ∑ x ∈ F, ubar F t S σ η i x = σ * (1 + eExc F t S i) := by
  classical
  obtain ⟨hpη, hpη', he⟩ := (mem_Used F t S).1 hi
  have hc : (0 : ℝ) < F.card := by exact_mod_cast hF.card_pos
  set p := marg F i with hpdef
  have hp0 : 0 < p := by linarith
  have hq : 0 < 1 - p := by linarith
  set g : Bool → (Fin N → Bool) → ℝ := fun a x =>
    if i ∉ S (t x) ∧ ahat F t i x = a then σ / margAt F i a else 0 with hg
  have hgc : ∀ a, ∀ x ∈ F, ∀ y ∈ F, ckey t i y = ckey t i x → g a y = g a x := by
    intro a x _ y _ h
    have ht : t y = t x := congrArg Prod.fst h
    simp only [hg, ht, ahat_congr F t h]
  have hsplit : ∀ x ∈ F, ubar F t S σ η i x
      = (if x i = true then g true x else 0) + (if x i = false then g false x else 0) := by
    intro x hx
    unfold ubar Er
    simp only [hg]
    cases hxi : x i <;> by_cases hS : i ∈ S (t x) <;> cases ha : ahat F t i x <;>
      simp [hxi, hS, ha, hi]
  rw [sum_congr rfl hsplit, sum_add_distrib, tower_pc F t i _ (hgc true) true,
    tower_pc F t i _ (hgc false) false, ← sum_add_distrib]
  have hR : ∀ x ∈ F, g true x * pc F t i x true + g false x * pc F t i x false
      = σ * (if i ∈ S (t x) then 0 else Rm F t i x) := by
    intro x hx
    simp only [hg]
    by_cases hS : i ∈ S (t x)
    · simp [hS]
    · simp only [hS, not_false_eq_true, true_and, if_false]
      unfold Rm
      rw [← hpdef]
      cases ha : ahat F t i x
      · have : ¬ (pc F t i x false / (1 - p) ≤ pc F t i x true / p) := by
          unfold ahat at ha; rw [← hpdef] at ha; simpa using ha
        rw [max_eq_right (le_of_lt (not_le.1 this))]
        simp [margAt_eq, ← hpdef]; ring
      · have : pc F t i x false / (1 - p) ≤ pc F t i x true / p := by
          unfold ahat at ha; rw [← hpdef] at ha; simpa using ha
        rw [max_eq_left this]
        simp [margAt_eq, ← hpdef]; ring
  rw [sum_congr rfl hR, ← mul_sum]
  have hE : eExc F t S i = (F.card : ℝ)⁻¹ * ∑ x ∈ F, (if i ∈ S (t x) then 0 else Rm F t i x) - 1 := by
    unfold eExc at he ⊢
    rcases le_total ((F.card : ℝ)⁻¹ * ∑ x ∈ F, (if i ∈ S (t x) then 0 else Rm F t i x) - 1) 0
      with h | h
    · rw [max_eq_right h] at he; exact absurd he (lt_irrefl 0)
    · rw [max_eq_left h]
  rw [hE]; ring

/-- The erasure word. -/
def eword (x e : Fin N → Bool) : Fin N → Option Bool := fun j => if e j then none else some (x j)

/-- **The word `Y` determines `X`** (privacy). -/
theorem eword_inj {η : ℝ}
    (hpriv : ∀ x ∈ F, ∀ y ∈ F, (∀ j ∈ S (t x), y j = x j) → t y = t x)
    {x x' e e' : Fin N → Bool} (hx : x ∈ F) (hx' : x' ∈ F)
    (he : ∀ j, e j = true → Er F t S η j x) (he' : ∀ j, e' j = true → Er F t S η j x')
    (hY : eword x e = eword x' e') : x = x' := by
  have hYj : ∀ j, eword x e j = eword x' e' j := fun j => congrFun hY j
  -- agreement on S (t x)
  have hS : ∀ j ∈ S (t x), x' j = x j := by
    intro j hj
    have hej : e j = false := by
      by_contra h; simp only [Bool.not_eq_false] at h; exact (he j h).2.1 hj
    have := hYj j
    unfold eword at this
    rw [hej] at this
    cases hej' : e' j
    · rw [hej'] at this; simpa using this.symm
    · rw [hej'] at this; simp at this
  have ht : t x' = t x := hpriv x hx x' hx' hS
  have key : ∀ k : ℕ, ∀ j : Fin N, (j : ℕ) < k → x' j = x j := by
    intro k
    induction k with
    | zero => intro j hj; omega
    | succ k ih =>
      intro j hj
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | hj
      · exact ih j hj
      · have := hYj j
        unfold eword at this
        cases hej : e j <;> cases hej' : e' j <;> rw [hej, hej'] at this <;> simp at this
        · exact this.symm
        · have h1 := (he j hej).2.2
          have h2 := (he' j hej').2.2
          have hk : ckey t j x' = ckey t j x := by
            simp only [ckey, Prod.mk.injEq, ht, true_and]
            funext l
            by_cases hl : (l : ℕ) < j
            · simp only [hl, if_true]; exact ih l (by omega)
            · simp [hl]
          rw [h1, h2, ahat_congr F t hk]
  funext j
  exact (key N j j.isLt).symm

theorem ubar_bounds (hF : F.Nonempty) {σ η : ℝ} (hσ : 0 < σ) (hση : σ < η / 2) {j : Fin N}
    {x : Fin N → Bool} (hx : x ∈ F) :
    0 ≤ ubar F t S σ η j x ∧ ubar F t S σ η j x < 1 := by
  classical
  unfold ubar
  split_ifs with h
  · have hm := margAt_ge_of_used F t S h.1 (x j)
    have hη : 0 < η := by linarith
    have hm0 : 0 < margAt F j (x j) := by linarith
    refine ⟨by positivity, ?_⟩
    rw [div_lt_one hm0]; linarith
  · exact ⟨le_rfl, one_pos⟩

/-- The Gibbs inequality for the erasure word against the product law `Q*`:
`H(X) + H(Y|X) = H(Y) ≤ cross entropy`, in the form `-TC ≤ ∑_{used} E ψ`. -/
theorem erasure_gibbs (hF : F.Nonempty)
    (hpriv : ∀ x ∈ F, ∀ y ∈ F, (∀ j ∈ S (t x), y j = x j) → t y = t x)
    {σ η : ℝ} (hσ : 0 < σ) (hση : σ < η / 2) (hη : η / 2 < 1 / 4) :
    - TC F ≤ ∑ j ∈ Used F t S η,
      (F.card : ℝ)⁻¹ * ∑ x ∈ F, psi σ (ubar F t S σ η j x) (margAt F j (x j)) := by
  classical
  have hc : (0 : ℝ) < F.card := by exact_mod_cast hF.card_pos
  set n := (F.card : ℝ) with hn
  have hσ1 : 0 < 1 - σ := by linarith
  set f : Fin N → (Fin N → Bool) → Bool → ℝ :=
    fun j x b => if b then ubar F t S σ η j x else 1 - ubar F t S σ η j x with hf
  set qv : Fin N → Option Bool → ℝ := fun j o =>
    Option.elim o (if j ∈ Used F t S η then σ else 0)
      (fun a => if j ∈ Used F t S η then (1 - σ) * margAt F j a else margAt F j a) with hqv
  set s := (F ×ˢ (univ : Finset (Fin N → Bool))).filter
    (fun ω => ∀ j, ω.2 j = true → Er F t S η j ω.1) with hs
  set P : (Fin N → Bool) × (Fin N → Bool) → ℝ := fun ω => n⁻¹ * ∏ j, f j ω.1 (ω.2 j) with hP
  set Q : (Fin N → Bool) × (Fin N → Bool) → ℝ :=
    fun ω => ∏ j, qv j (eword ω.1 ω.2 j) with hQ
  have hf1 : ∀ j x, f j x true + f j x false = 1 := by intro j x; simp [hf]
  have hfnn : ∀ j, ∀ x ∈ F, ∀ b, 0 ≤ f j x b := by
    intro j x hx b
    have := ubar_bounds F t S hF hσ hση (j := j) hx
    cases b <;> simp [hf] <;> linarith
  have hmarg_nn : ∀ j a, 0 ≤ margAt F j a := by
    intro j a; rw [margAt_eq]; split_ifs
    · exact marg_nonneg F j
    · linarith [marg_le_one F j]
  have hqvnn : ∀ j o, 0 ≤ qv j o := by
    intro j o; cases o <;> simp only [hqv, Option.elim] <;> split_ifs <;>
      first | positivity | exact hmarg_nn _ _ | exact mul_nonneg hσ1.le (hmarg_nn _ _) | exact le_rfl
  have hqvsum : ∀ j, ∑ o, qv j o = 1 := by
    intro j
    rw [Fintype.sum_option, Fintype.sum_bool]
    simp only [hqv, Option.elim, margAt_eq, if_true, Bool.false_eq_true, if_false]
    split_ifs <;> ring
  -- P vanishes off s
  have hPoff : ∀ ω ∈ F ×ˢ (univ : Finset (Fin N → Bool)), P ω ≠ 0 →
      ∀ j, ω.2 j = true → Er F t S η j ω.1 := by
    intro ω _ hPω j hj
    by_contra hE
    apply hPω
    simp only [hP]
    rw [prod_eq_zero (mem_univ j)]
    · ring
    · simp only [hf, hj, if_true]; unfold ubar; rw [if_neg hE]
  have hsumP : ∀ g : (Fin N → Bool) × (Fin N → Bool) → ℝ,
      ∑ ω ∈ s, P ω * g ω = ∑ x ∈ F, ∑ e : Fin N → Bool, P (x, e) * g (x, e) := by
    intro g
    rw [hs, sum_filter_of_ne, sum_product]
    intro ω hω hne
    exact hPoff ω hω (left_ne_zero_of_mul hne)
  -- Gibbs
  have hPnn : ∀ ω ∈ s, 0 ≤ P ω := by
    intro ω hω
    have hx := (mem_product.1 (mem_filter.1 hω).1).1
    exact mul_nonneg (by positivity) (prod_nonneg fun j _ => hfnn j _ hx _)
  have hP1 : ∑ ω ∈ s, P ω = 1 := by
    have := hsumP (fun _ => 1)
    simp only [mul_one] at this
    rw [this]
    simp only [hP]
    rw [sum_congr rfl fun x _ => by rw [← mul_sum, sum_prod_one _ (hf1 · x), mul_one]]
    rw [sum_const, nsmul_eq_mul, ← hn]; field_simp
  have hQpos : ∀ ω ∈ s, 0 < Q ω := by
    intro ω hω
    have hω' := mem_filter.1 hω
    have hx := (mem_product.1 hω'.1).1
    apply prod_pos
    intro j _
    unfold eword
    cases hej : ω.2 j
    · simp only [Bool.false_eq_true, if_false, hqv, Option.elim]
      have := margAt_pos F hF hx j
      split_ifs <;> positivity
    · have hU := (hω'.2 j hej).1
      simp only [if_true, hqv, Option.elim, hU]; exact hσ
  have hQ1 : ∑ ω ∈ s, Q ω ≤ 1 := by
    have hinj : Set.InjOn (fun ω : (Fin N → Bool) × (Fin N → Bool) => eword ω.1 ω.2) s := by
      intro ω hω ω' hω' hY
      have h1 := mem_filter.1 hω; have h2 := mem_filter.1 hω'
      have hxx := eword_inj F t S hpriv (mem_product.1 h1.1).1 (mem_product.1 h2.1).1 h1.2 h2.2 hY
      have hee : ω.2 = ω'.2 := by
        funext j
        have := congrFun hY j
        simp only [eword] at this
        cases h : ω.2 j <;> cases h' : ω'.2 j <;> rw [h, h'] at this <;> simp_all
      exact Prod.ext hxx hee
    have : ∑ ω ∈ s, Q ω = ∑ y ∈ s.image (fun ω => eword ω.1 ω.2), ∏ j, qv j (y j) := by
      rw [sum_image hinj]
    rw [this]
    calc _ ≤ ∑ y : Fin N → Option Bool, ∏ j, qv j (y j) :=
          sum_le_univ_sum_of_nonneg fun y => prod_nonneg fun j _ => hqvnn j _
      _ = ∏ j, ∑ o, qv j o := (Fintype.prod_sum _).symm
      _ = 1 := by rw [prod_congr rfl fun j _ => hqvsum j]; simp
  have hG := gibbs s P Q hPnn hP1 (fun ω hω => (hQpos ω hω).le) hQ1
    (fun ω hω _ => hQpos ω hω)
  -- evaluate the Gibbs sum
  set φ : Fin N → (Fin N → Bool) → Bool → ℝ := fun j x b =>
    Real.log (f j x b) - Real.log (qv j (if b then none else some (x j))) with hφ
  have hterm : ∀ ω ∈ s, P ω * Real.log (P ω / Q ω)
      = P ω * (- Real.log n + ∑ j, φ j ω.1 (ω.2 j)) := by
    intro ω hω
    by_cases h0 : P ω = 0
    · rw [h0]; ring
    have hprod : ∏ j, f j ω.1 (ω.2 j) ≠ 0 := by
      intro h; apply h0; simp only [hP, h, mul_zero]
    have hfj : ∀ j ∈ univ, f j ω.1 (ω.2 j) ≠ 0 := prod_ne_zero_iff.1 hprod
    have hQω := hQpos ω hω
    have hqj : ∀ j ∈ univ, qv j (eword ω.1 ω.2 j) ≠ 0 := prod_ne_zero_iff.1 hQω.ne'
    congr 1
    rw [Real.log_div h0 hQω.ne']
    simp only [hP, hQ]
    rw [Real.log_mul (by positivity) hprod, Real.log_inv, Real.log_prod hfj, Real.log_prod hqj,
      add_sub_assoc, ← sum_sub_distrib]
    simp only [hφ, eword]
  rw [sum_congr rfl hterm, hsumP (fun ω => - Real.log n + ∑ j, φ j ω.1 (ω.2 j))] at hG
  have hinner : ∀ x ∈ F, ∑ e : Fin N → Bool, P (x, e) * (- Real.log n + ∑ j, φ j x (e j))
      = n⁻¹ * (- Real.log n + ∑ j, (f j x true * φ j x true + f j x false * φ j x false)) := by
    intro x hx
    simp only [hP]
    have : ∀ e : Fin N → Bool, n⁻¹ * (∏ j, f j x (e j)) * (- Real.log n + ∑ j, φ j x (e j))
        = n⁻¹ * ((∏ j, f j x (e j)) * (- Real.log n)
          + ∑ j, (∏ l, f l x (e l)) * φ j x (e j)) := by
      intro e
      rw [mul_add, mul_add, mul_sum, mul_sum]
      congr 1
      · ring
      · exact sum_congr rfl fun j _ => by ring
    rw [sum_congr rfl fun e _ => this e, ← mul_sum, sum_add_distrib, ← sum_mul,
      sum_prod_one _ (hf1 · x), sum_comm]
    rw [sum_congr rfl fun j _ => sum_prod_marg (fun l b => f l x b) (hf1 · x) j (φ j x)]
    ring
  have hV : ∀ j, ∀ x ∈ F, f j x true * φ j x true + f j x false * φ j x false
      = (if j ∈ Used F t S η then psi σ (ubar F t S σ η j x) (margAt F j (x j)) else 0)
        - Real.log (margAt F j (x j)) := by
    intro j x hx
    have hm := margAt_pos F hF hx j
    by_cases hU : j ∈ Used F t S η
    · simp only [hφ, hf, hqv, if_true, Bool.false_eq_true, if_false, Option.elim, hU]
      rw [Real.log_mul hσ1.ne' hm.ne', psi, Real.log_div hm.ne' hσ.ne', binEntropy,
        Real.log_inv, Real.log_inv]
      ring
    · have hu : ubar F t S σ η j x = 0 := by
        unfold ubar; rw [if_neg]; exact fun h => hU h.1
      simp only [hφ, hf, hqv, if_true, Bool.false_eq_true, if_false, Option.elim, hU, hu]
      simp
  rw [sum_congr rfl hinner] at hG
  rw [sum_congr rfl fun x hx => by rw [sum_congr rfl fun j _ => hV j x hx]] at hG
  -- rearrange
  have hsplit : ∑ x ∈ F, n⁻¹ * (- Real.log n + ∑ j, ((if j ∈ Used F t S η then
        psi σ (ubar F t S σ η j x) (margAt F j (x j)) else 0) - Real.log (margAt F j (x j))))
      = - Real.log n + ∑ j, binEntropy (marg F j)
        + ∑ j ∈ Used F t S η, n⁻¹ * ∑ x ∈ F, psi σ (ubar F t S σ η j x) (margAt F j (x j)) := by
    simp only [mul_add, mul_sum, mul_sub, sum_add_distrib, sum_sub_distrib]
    rw [sum_const, nsmul_eq_mul, sum_comm (s := F) (t := univ),
      sum_comm (s := F) (t := univ)]
    have h1 : ∀ j, ∑ x ∈ F, n⁻¹ * Real.log (margAt F j (x j)) = - binEntropy (marg F j) := by
      intro j; rw [← mul_sum, sum_log_margAt F hF j, ← hn]; field_simp
    rw [sum_congr rfl fun j _ => h1 j, sum_neg_distrib]
    have h2 : ∑ j, ∑ x ∈ F, n⁻¹ * (if j ∈ Used F t S η then
        psi σ (ubar F t S σ η j x) (margAt F j (x j)) else 0)
        = ∑ j ∈ Used F t S η, ∑ x ∈ F, n⁻¹ * psi σ (ubar F t S σ η j x) (margAt F j (x j)) := by
      rw [← sum_filter_add_sum_filter_not univ (fun j => j ∈ Used F t S η)]
      rw [sum_congr rfl (g := fun j => ∑ x ∈ F, n⁻¹ * psi σ (ubar F t S σ η j x) (margAt F j (x j)))]
      · rw [sum_eq_zero (s := univ.filter fun j => ¬ j ∈ Used F t S η)]
        · rw [add_zero]; congr 1; ext j; simp
        · intro j hj
          have h := (mem_filter.1 hj).2
          exact sum_eq_zero fun x _ => by rw [if_neg h, mul_zero]
      · intro j hj; exact sum_congr rfl fun x _ => by rw [if_pos (mem_filter.1 hj).2]
    rw [h2]
    field_simp
    ring
  rw [hsplit] at hG
  unfold TC
  linarith

/-- **Step 4, eq:excess.** `∑_{used} e_i ≤ T/σ + 4 |Used| σ / η²`. -/
theorem excess_bound (hF : F.Nonempty)
    (hpriv : ∀ x ∈ F, ∀ y ∈ F, (∀ j ∈ S (t x), y j = x j) → t y = t x)
    {σ η : ℝ} (hσ : 0 < σ) (hση : σ < η / 2) (hη : η / 2 < 1 / 4) :
    ∑ j ∈ Used F t S η, eExc F t S j
      ≤ TC F / σ + 4 * (Used F t S η).card * σ / η ^ 2 := by
  classical
  have hc : (0 : ℝ) < F.card := by exact_mod_cast hF.card_pos
  have hη0 : 0 < η := by linarith
  have hG := erasure_gibbs F t S hF hpriv hσ hση hη
  have hpsi : ∀ j ∈ Used F t S η, (F.card : ℝ)⁻¹ * ∑ x ∈ F,
      psi σ (ubar F t S σ η j x) (margAt F j (x j))
      ≤ σ - σ * (1 + eExc F t S j) + 4 * σ ^ 2 / η ^ 2 := by
    intro j hj
    rw [← sum_ubar F t S hF hη0 hj]
    have : ∀ x ∈ F, psi σ (ubar F t S σ η j x) (margAt F j (x j))
        ≤ σ - ubar F t S σ η j x + 4 * σ ^ 2 / η ^ 2 := by
      intro x hx
      unfold ubar
      split_ifs with h
      · exact psi_erase_le hσ hση hη (margAt_ge_of_used F t S h.1 _)
          (by rw [margAt_eq]; split_ifs <;> linarith [marg_le_one F j, marg_nonneg F j])
      · exact psi_zero_le hσ hση hη
    have h := sum_le_sum this
    rw [sum_add_distrib, sum_sub_distrib, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul] at h
    have := mul_le_mul_of_nonneg_left h (inv_nonneg.2 hc.le)
    calc _ ≤ _ := this
      _ = _ := by field_simp
  have h2 := sum_le_sum hpsi
  rw [sum_add_distrib, sum_sub_distrib, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul] at h2
  have key : σ * ∑ j ∈ Used F t S η, eExc F t S j
      ≤ TC F + (Used F t S η).card * (4 * σ ^ 2 / η ^ 2) := by
    have e : ∑ j ∈ Used F t S η, σ * (1 + eExc F t S j)
        = (Used F t S η).card * σ + σ * ∑ j ∈ Used F t S η, eExc F t S j := by
      rw [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul]; ring
    rw [e] at h2
    linarith
  rw [div_add_div _ _ hσ.ne' (by positivity), le_div_iff₀ (by positivity)]
  have : (TC F + (Used F t S η).card * (4 * σ ^ 2 / η ^ 2)) * (σ * η ^ 2)
      = (TC F * η ^ 2 + σ * (4 * (Used F t S η).card * σ)) * σ := by
    field_simp
  nlinarith [mul_le_mul_of_nonneg_right key (show 0 ≤ σ * η ^ 2 by positivity)]

end Erasure

/-! ## lem:charge -/

theorem mem_of_nonconst (F : Finset (Fin N → Bool)) (I : Finset (Fin N))
    (hI : ∀ x ∈ F, ∀ y ∈ F, ∀ i ∉ I, y i = x i) {i : Fin N}
    (h0 : 0 < marg F i) (h1 : marg F i < 1) : i ∈ I := by
  by_contra hi
  unfold marg at h0 h1
  have hpos : 0 < (F.filter fun x => x i = true).card := by
    by_contra h; push_neg at h; rw [Nat.le_zero.1 h] at h0; simp at h0
  obtain ⟨x, hx⟩ := card_pos.1 hpos
  have hx' := mem_filter.1 hx
  have hall : F.filter (fun y => y i = true) = F := by
    apply filter_true_of_mem; intro y hy; rw [hI x hx'.1 y hy i hi]; exact hx'.2
  rw [hall, div_self] at h1
  · exact lt_irrefl _ h1
  · have : 0 < F.card := card_pos.2 ⟨x, hx'.1⟩
    exact_mod_cast this.ne'

/-- **lem:charge.** For `X` uniform on `F` (words agreeing off `I`) and a private term map `t`
with tested sets `S`, and all `0 < σ < η/2 < 1/4`:
`H(t(X)) ≤ E ∑_{i ∈ S} W_i + |I| h(η) + T/σ + 4|I|σ/η²`. -/
theorem charge (F : Finset (Fin N → Bool)) (hF : F.Nonempty) (t : (Fin N → Bool) → τ)
    (S : τ → Finset (Fin N)) (I : Finset (Fin N))
    (hI : ∀ x ∈ F, ∀ y ∈ F, ∀ i ∉ I, y i = x i)
    (hdet : ∀ x ∈ F, ∀ y ∈ F, t y = t x → ∀ j ∈ S (t x), y j = x j)
    (hpriv : ∀ x ∈ F, ∀ y ∈ F, (∀ j ∈ S (t x), y j = x j) → t y = t x)
    {σ η : ℝ} (hσ : 0 < σ) (hση : σ < η / 2) (hη : η / 2 < 1 / 4) :
    Hterm F t ≤ (F.card : ℝ)⁻¹ * ∑ x ∈ F, ∑ i ∈ S (t x), wgt F i x
      + I.card * binEntropy η + TC F / σ + 4 * I.card * σ / η ^ 2 := by
  classical
  have hc : (0 : ℝ) < F.card := by exact_mod_cast hF.card_pos
  have hη0 : 0 < η := by linarith
  have hη1 : η < 1 / 2 := by linarith
  have hhη : 0 ≤ binEntropy η := binEntropy_nonneg hη0.le (by linarith)
  set n := (F.card : ℝ) with hn
  set A : Fin N → ℝ := fun i => n⁻¹ * ∑ x ∈ F, (if i ∈ S (t x) then wgt F i x else 0) with hA
  have hA0 : ∀ i, 0 ≤ A i := fun i => mul_nonneg (by positivity)
    (sum_nonneg fun x _ => by split_ifs; exacts [wgt_nonneg F i x, le_rfl])
  have he0 : ∀ i, 0 ≤ eExc F t S i := fun i => le_max_right _ _
  have hsite : ∀ i, Dsite F t i ≤ A i + (if i ∈ I then binEntropy η else 0)
      + (if i ∈ Used F t S η then eExc F t S i else 0) := by
    intro i
    set p := marg F i with hp
    have hp0 := marg_nonneg F i; have hp1 := marg_le_one F i
    by_cases hmod : η ≤ p ∧ p ≤ 1 - η
    · have hiI : i ∈ I := mem_of_nonconst F I hI (by linarith) (by linarith)
      have h := Dsite_moderate F hF t S hdet i (by linarith) (by linarith)
      rw [if_pos hiI]
      by_cases hU : i ∈ Used F t S η
      · rw [if_pos hU]; simp only [hA]; linarith
      · rw [if_neg hU]
        have : eExc F t S i = 0 := by
          by_contra hne
          exact hU ((mem_Used F t S).2 ⟨hmod.1, hmod.2, lt_of_le_of_ne (he0 i) (Ne.symm hne)⟩)
        simp only [hA]; linarith
    · have h := Dsite_le_binEntropy F hF t i
      have hU : 0 ≤ (if i ∈ Used F t S η then eExc F t S i else 0) := by
        split_ifs; exacts [he0 i, le_rfl]
      by_cases hnc : 0 < p ∧ p < 1
      · have hiI : i ∈ I := mem_of_nonconst F I hI hnc.1 hnc.2
        rw [if_pos hiI]
        have hle : binEntropy p ≤ binEntropy η := by
          rcases not_and_or.1 hmod with h1 | h1
          · push_neg at h1
            exact binEntropy_strictMonoOn.monotoneOn ⟨hp0, by linarith⟩ ⟨hη0.le, by linarith⟩ h1.le
          · push_neg at h1
            rw [← binEntropy_one_sub p]
            exact binEntropy_strictMonoOn.monotoneOn ⟨by linarith, by linarith⟩
              ⟨hη0.le, by linarith⟩ (by linarith)
        linarith [hA0 i]
      · have hz : binEntropy p = 0 := by
          rw [binEntropy_eq_zero]
          rcases not_and_or.1 hnc with h1 | h1
          · left; linarith
          · right; linarith
        have : 0 ≤ (if i ∈ I then binEntropy η else 0) := by split_ifs; exacts [hhη, le_rfl]
        linarith [hA0 i]
  have hsum := sum_le_sum fun i (_ : i ∈ univ) => hsite i
  rw [sum_Dsite F hF t, sum_add_distrib, sum_add_distrib, sum_ite_mem, sum_ite_mem, univ_inter,
    univ_inter, sum_const, nsmul_eq_mul] at hsum
  have hAsum : ∑ i, A i = n⁻¹ * ∑ x ∈ F, ∑ i ∈ S (t x), wgt F i x := by
    simp only [hA]
    rw [← mul_sum, sum_comm]
    congr 1
    exact sum_congr rfl fun x _ => by rw [sum_ite_mem, univ_inter]
  rw [hAsum] at hsum
  have hex := excess_bound F t S hF hpriv hσ hση hη
  have hUI : (Used F t S η).card ≤ I.card := by
    apply card_le_card
    intro i hi
    obtain ⟨h1, h2, _⟩ := (mem_Used F t S).1 hi
    exact mem_of_nonconst F I hI (by linarith) (by linarith)
  have hUI' : 4 * ((Used F t S η).card : ℝ) * σ / η ^ 2 ≤ 4 * I.card * σ / η ^ 2 := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    have : ((Used F t S η).card : ℝ) ≤ I.card := by exact_mod_cast hUI
    nlinarith
  have hT := TC_nonneg F hF
  linarith

end ReadB
