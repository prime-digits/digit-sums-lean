import Mathlib
import DigitSums.H1A.ColumnTV
import DigitSums.H1A.Box

/-!
# The ideal cube is the Cartesian box average (`ColumnBox`)

* `boxAvg_update_succ_eq`: adding one direction in coordinate `r` to `cartesianBoxAvg`
  is averaging `cartesianBoxAvg` of the multiplicative derivatives `dG r G u u'` over independent
  uniform endpoints `u, u'`.
* `cubeAt`: the ideal cube with a fixed base point; `idealCube_eq_avg_cubeAt`,
  `cubeAt_shift` (translation invariance in assigned coordinates), `avg_cubeAt_eq_boxAvg`, and
  `idealCube_eq_boxAvg`: when every coordinate is assigned to at least one operand, the ideal
  cube equals `Re (cartesianBoxAvg mw (sCount asg) G)`, `sCount asg r = #{i | asg i = r}`.
-/

namespace ColumnCS

open Finset DigitSums.H1A.Spec DigitSums.H1A.InternalSpecs D40dBox
open scoped BigOperators ComplexConjugate

noncomputable section

/-- Base point of `cartesianBoxAvg_update_succ_real`: coordinate `r` is `v`, the others `xr`. -/
def xfun {t : ℕ} (mw : Fin t → ℕ) (r : Fin t)
    (xr : ∀ b : {b : Fin t // b ≠ r}, ZMod (2 ^ mw b.1)) (v : ZMod (2 ^ mw r)) : Cyc mw :=
  fun b => if hb : b = r then hb ▸ v else xr ⟨b, hb⟩

lemma xfun_add_unitAt {t : ℕ} (mw : Fin t → ℕ) (r : Fin t)
    (xr : ∀ b : {b : Fin t // b ≠ r}, ZMod (2 ^ mw b.1)) (v u : ZMod (2 ^ mw r)) :
    xfun mw r xr v + unitAt mw r u = xfun mw r xr (v + u) := by
  funext b
  by_cases hb : b = r
  · subst hb; simp [xfun, unitAt]
  · simp [xfun, unitAt, hb, Pi.single_apply]

lemma conjBy_conj (k : ℕ) (z : ℂ) : conjBy k (conj z) = conj (conjBy k z) := by
  unfold conjBy; split_ifs <;> simp

lemma prod_conjBy_mul_conj {ι : Type*} (s : Finset ι) (c : ι → ℕ) (a b : ι → ℂ) :
    ∏ i ∈ s, conjBy (c i) (a i * conj (b i)) =
      (∏ i ∈ s, conjBy (c i) (a i)) * conj (∏ i ∈ s, conjBy (c i) (b i)) := by
  rw [map_prod, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [conjBy_mul, conjBy_conj]

/-- Recursion for the Cartesian box average in one coordinate. -/
theorem boxAvg_update_succ_eq {t : ℕ} (mw s : Fin t → ℕ) (r : Fin t) (G : Cyc mw → ℂ) :
    cartesianBoxAvg mw (Function.update s r (s r + 1)) G =
      (∑ u : ZMod (2 ^ mw r), ∑ u' : ZMod (2 ^ mw r), cartesianBoxAvg mw s (dG mw r G u u')) /
        ((2 : ℂ) ^ mw r) ^ 2 := by
  have hupd := cartesianBoxAvg_update_succ_real mw s r G
  simp only at hupd
  have h2 := hupd.2
  set E := ∑ b ∈ Finset.univ.erase r, mw b + ∑ b : Fin t, mw b * s b
  set Φ : (∀ b : {b : Fin t // b ≠ r}, ZMod (2 ^ mw b.1)) → (∀ b : Fin t, Fin (s b) → ZMod (2 ^ mw b)) →
      ZMod (2 ^ mw r) → ℂ := fun xr h v =>
    ∏ ω : (∀ b : Fin t, Fin (s b) → Bool),
      conjBy (∑ b : Fin t, (Finset.univ.filter (fun l : Fin (s b) => ω b l = true)).card)
        (G (xfun mw r xr v + fun b => ∑ l : Fin (s b), if ω b l then h b l else 0)) with hΦ
  -- each derivative's box average
  have h1 : ∀ u u' : ZMod (2 ^ mw r), cartesianBoxAvg mw s (dG mw r G u u') =
      (∑ xr : (∀ b : {b : Fin t // b ≠ r}, ZMod (2 ^ mw b.1)),
        ∑ h : (∀ b : Fin t, Fin (s b) → ZMod (2 ^ mw b)),
          (∑ v : ZMod (2 ^ mw r), Φ xr h (v + u) * conj (Φ xr h (v + u'))) / (2 : ℂ) ^ mw r) /
        (2 : ℂ) ^ E := by
    intro u u'
    rw [(cartesianBoxAvg_update_succ_real mw s r (dG mw r G u u')).1]
    congr 1
    refine sum_congr rfl fun xr _ => sum_congr rfl fun h _ => ?_
    congr 1
    refine sum_congr rfl fun v _ => ?_
    simp only [hΦ, dG]
    rw [← prod_conjBy_mul_conj]
    refine prod_congr rfl fun ω _ => ?_
    congr 2
    · congr 1
      rw [← xfun_add_unitAt mw r xr v u]
      funext b; simp only [Pi.add_apply, xfun]; abel
    · congr 2
      rw [← xfun_add_unitAt mw r xr v u']
      funext b; simp only [Pi.add_apply, xfun]; abel
  set q : ℂ := (2 : ℂ) ^ mw r with hq
  have hq0 : q ≠ 0 := by simp [hq]
  have hcard : ((Fintype.card (ZMod (2 ^ mw r)) : ℕ) : ℂ) = q := by
    rw [ZMod.card]; push_cast; rfl
  have h2' : cartesianBoxAvg mw (Function.update s r (s r + 1)) G =
      (((∑ xr : (∀ b : {b : Fin t // b ≠ r}, ZMod (2 ^ mw b.1)),
          ∑ h : (∀ b : Fin t, Fin (s b) → ZMod (2 ^ mw b)),
            ‖(∑ v : ZMod (2 ^ mw r), Φ xr h v) / (2 : ℂ) ^ mw r‖ ^ 2) /
          ((2 : ℝ) ^ E) : ℝ) : ℂ) := by
    rw [h2]; rfl
  clear_value Φ
  have key : ∀ xr h, ∑ u : ZMod (2 ^ mw r), ∑ u' : ZMod (2 ^ mw r),
      ∑ v : ZMod (2 ^ mw r), Φ xr h (v + u) * conj (Φ xr h (v + u')) =
      q * ((∑ a : ZMod (2 ^ mw r), Φ xr h a) * conj (∑ b : ZMod (2 ^ mw r), Φ xr h b)) := by
    intro xr h
    calc _ = ∑ u : ZMod (2 ^ mw r), ∑ v : ZMod (2 ^ mw r), ∑ u' : ZMod (2 ^ mw r),
            Φ xr h (v + u) * conj (Φ xr h (v + u')) := sum_congr rfl fun u _ => sum_comm
      _ = ∑ v : ZMod (2 ^ mw r), ∑ u : ZMod (2 ^ mw r), ∑ u' : ZMod (2 ^ mw r),
            Φ xr h (v + u) * conj (Φ xr h (v + u')) := sum_comm
      _ = ∑ _v : ZMod (2 ^ mw r),
            ((∑ a : ZMod (2 ^ mw r), Φ xr h a) * conj (∑ b : ZMod (2 ^ mw r), Φ xr h b)) := by
          refine sum_congr rfl fun v _ => ?_
          rw [map_sum, sum_mul_sum]
          have e1 : ∀ c : ZMod (2 ^ mw r) → ℂ, ∑ u : ZMod (2 ^ mw r), c (v + u) =
              ∑ a : ZMod (2 ^ mw r), c a := fun c => Fintype.sum_equiv (Equiv.addLeft v) _ _
                (fun _ => rfl)
          rw [← e1 (fun a => ∑ j : ZMod (2 ^ mw r), Φ xr h a * conj (Φ xr h j))]
          refine sum_congr rfl fun u _ => ?_
          exact e1 (fun b => Φ xr h (v + u) * conj (Φ xr h b))
      _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul, hcard]
  rw [h2']
  rw [show (∑ u : ZMod (2 ^ mw r), ∑ u' : ZMod (2 ^ mw r), cartesianBoxAvg mw s (dG mw r G u u')) =
      ∑ u : ZMod (2 ^ mw r), ∑ u' : ZMod (2 ^ mw r),
        (∑ xr : (∀ b : {b : Fin t // b ≠ r}, ZMod (2 ^ mw b.1)),
          ∑ h : (∀ b : Fin t, Fin (s b) → ZMod (2 ^ mw b)),
            (∑ v : ZMod (2 ^ mw r), Φ xr h (v + u) * conj (Φ xr h (v + u'))) / q) /
          (2 : ℂ) ^ E from sum_congr rfl fun u _ => sum_congr rfl fun u' _ => h1 u u']
  simp only [← sum_div]
  rw [show (∑ u : ZMod (2 ^ mw r), ∑ u' : ZMod (2 ^ mw r),
        ∑ xr : (∀ b : {b : Fin t // b ≠ r}, ZMod (2 ^ mw b.1)),
          ∑ h : (∀ b : Fin t, Fin (s b) → ZMod (2 ^ mw b)),
            ∑ v : ZMod (2 ^ mw r), Φ xr h (v + u) * conj (Φ xr h (v + u'))) =
      ∑ xr : (∀ b : {b : Fin t // b ≠ r}, ZMod (2 ^ mw b.1)),
          ∑ h : (∀ b : Fin t, Fin (s b) → ZMod (2 ^ mw b)),
            ∑ u : ZMod (2 ^ mw r), ∑ u' : ZMod (2 ^ mw r),
            ∑ v : ZMod (2 ^ mw r), Φ xr h (v + u) * conj (Φ xr h (v + u')) by
    calc _ = ∑ u : ZMod (2 ^ mw r), ∑ xr : (∀ b : {b : Fin t // b ≠ r}, ZMod (2 ^ mw b.1)),
            ∑ u' : ZMod (2 ^ mw r), ∑ h : (∀ b : Fin t, Fin (s b) → ZMod (2 ^ mw b)),
            ∑ v : ZMod (2 ^ mw r), Φ xr h (v + u) * conj (Φ xr h (v + u')) :=
          sum_congr rfl fun u _ => sum_comm
      _ = ∑ xr : (∀ b : {b : Fin t // b ≠ r}, ZMod (2 ^ mw b.1)), ∑ u : ZMod (2 ^ mw r),
            ∑ u' : ZMod (2 ^ mw r), ∑ h : (∀ b : Fin t, Fin (s b) → ZMod (2 ^ mw b)),
            ∑ v : ZMod (2 ^ mw r), Φ xr h (v + u) * conj (Φ xr h (v + u')) := sum_comm
      _ = ∑ xr : (∀ b : {b : Fin t // b ≠ r}, ZMod (2 ^ mw b.1)), ∑ u : ZMod (2 ^ mw r),
            ∑ h : (∀ b : Fin t, Fin (s b) → ZMod (2 ^ mw b)), ∑ u' : ZMod (2 ^ mw r),
            ∑ v : ZMod (2 ^ mw r), Φ xr h (v + u) * conj (Φ xr h (v + u')) :=
          sum_congr rfl fun xr _ => sum_congr rfl fun u _ => sum_comm
      _ = _ := sum_congr rfl fun xr _ => sum_comm]
  simp_rw [key]
  push_cast
  simp_rw [← Complex.mul_conj', ← hq]
  have hcq : conj q = q := by rw [hq, map_pow, map_ofNat]
  have hE0 : (2 : ℂ) ^ E ≠ 0 := by simp
  rw [div_div, div_div, div_eq_div_iff hE0 (by simp [hq0])]
  rw [sum_mul, sum_mul]
  refine sum_congr rfl fun xr _ => ?_
  rw [sum_mul, sum_mul]
  refine sum_congr rfl fun h _ => ?_
  rw [map_div₀, hcq]
  field_simp

/-! ## The ideal cube with a fixed base point -/

/-- Number of operands assigned to coordinate `r`: the order of the box norm in coordinate `r`. -/
def sCount {t k : ℕ} (asg : Fin k → Fin t) : Fin t → ℕ :=
  fun r => (univ.filter (fun i => asg i = r)).card

/-- Ideal cube at a fixed base point `Y`: average over independent uniform endpoint pairs of the
iterated multiplicative derivatives. -/
def cubeAt {t : ℕ} (mw : Fin t → ℕ) : (k : ℕ) → (Fin k → Fin t) → (Cyc mw → ℂ) → Cyc mw → ℂ
  | 0, _, G, Y => G Y
  | k + 1, asg, G, Y =>
      (∑ x : ZMod (2 ^ mw (asg 0)), ∑ x' : ZMod (2 ^ mw (asg 0)),
        cubeAt mw k (Fin.tail asg) (dG mw (asg 0) G x x') Y) / ((2 : ℂ) ^ mw (asg 0)) ^ 2

lemma sCount_eq_sum {t m : ℕ} (a : Fin m → Fin t) (r : Fin t) :
    sCount a r = ∑ i, if a i = r then 1 else 0 := by
  unfold sCount; rw [card_filter]

lemma sCount_succ {t k : ℕ} (asg : Fin (k + 1) → Fin t) :
    sCount asg = Function.update (sCount (Fin.tail asg)) (asg 0)
      (sCount (Fin.tail asg) (asg 0) + 1) := by
  funext r
  rw [sCount_eq_sum, Fin.sum_univ_succ]
  by_cases hr : r = asg 0
  · subst hr
    rw [Function.update_self, sCount_eq_sum (Fin.tail asg), if_pos rfl, add_comm]; rfl
  · rw [Function.update_of_ne hr, sCount_eq_sum (Fin.tail asg), if_neg (Ne.symm hr), zero_add]
    rfl

lemma boxAvg_zero_orders {t : ℕ} (mw : Fin t → ℕ) (G : Cyc mw → ℂ) :
    cartesianBoxAvg mw (fun _ => 0) G = (∑ Y, G Y) / (2 : ℂ) ^ (∑ r, mw r) := by
  unfold cartesianBoxAvg
  have hsum_h : ∀ x : Cyc mw,
      ∑ h : (∀ b : Fin t, Fin 0 → ZMod (2 ^ mw b)),
        ∏ ω : (∀ b : Fin t, Fin 0 → Bool),
          conjBy (∑ b : Fin t, (Finset.univ.filter (fun l : Fin 0 => ω b l = true)).card)
            (G (fun b => x b + ∑ l : Fin 0, if ω b l then h b l else 0)) = G x := by
    intro x
    have huniqueH : Unique (∀ b : Fin t, Fin 0 → ZMod (2 ^ mw b)) :=
      ⟨⟨fun _ i => Fin.elim0 i⟩, fun f => by funext b i; exact Fin.elim0 i⟩
    have huniqueΩ : Unique (∀ b : Fin t, Fin 0 → Bool) :=
      ⟨⟨fun _ i => Fin.elim0 i⟩, fun f => by funext b i; exact Fin.elim0 i⟩
    rw [Fintype.sum_unique, Fintype.prod_unique]
    simp [conjBy]
  simp_rw [hsum_h]
  congr 2
  refine sum_congr rfl fun b _ => by ring

/-- Averaging the ideal cube over the base point gives the Cartesian box average with orders
`sCount asg`. -/
theorem avg_cubeAt_eq_boxAvg {t : ℕ} (mw : Fin t → ℕ) : ∀ (k : ℕ) (asg : Fin k → Fin t)
    (G : Cyc mw → ℂ),
    (∑ Y, cubeAt mw k asg G Y) / (2 : ℂ) ^ (∑ r, mw r) = cartesianBoxAvg mw (sCount asg) G := by
  intro k
  induction k with
  | zero =>
    intro asg G
    have : sCount asg = fun _ => 0 := by funext r; simp [sCount]
    rw [this, boxAvg_zero_orders]; rfl
  | succ k ih =>
    intro asg G
    rw [sCount_succ, boxAvg_update_succ_eq, ← sum_congr rfl fun u _ => sum_congr rfl fun u' _ =>
      ih (Fin.tail asg) (dG mw (asg 0) G u u')]
    simp only [cubeAt]
    rw [← sum_div, div_right_comm]; congr 1
    rw [sum_comm]
    simp only [sum_div]
    refine sum_congr rfl fun u _ => ?_
    rw [sum_comm]

/-! ## Translation invariance -/

lemma unitAt_add {t : ℕ} (mw : Fin t → ℕ) (r : Fin t) (a b : ZMod (2 ^ mw r)) :
    unitAt mw r (a + b) = unitAt mw r a + unitAt mw r b := by
  unfold unitAt; exact Pi.single_add (f := fun r => ZMod (2 ^ mw r)) r a b

lemma cubeAt_comp_add {t : ℕ} (mw : Fin t → ℕ) : ∀ (k : ℕ) (asg : Fin k → Fin t)
    (G : Cyc mw → ℂ) (v Y : Cyc mw),
    cubeAt mw k asg (fun Z => G (Z + v)) Y = cubeAt mw k asg G (Y + v) := by
  intro k
  induction k with
  | zero => intro asg G v Y; rfl
  | succ k ih =>
    intro asg G v Y
    simp only [cubeAt]
    congr 1
    refine sum_congr rfl fun x _ => sum_congr rfl fun x' _ => ?_
    have : dG mw (asg 0) (fun Z => G (Z + v)) x x' =
        fun Z => dG mw (asg 0) G x x' (Z + v) := by
      funext Z; simp only [dG]; rw [add_right_comm Z v, add_right_comm Z v]
    rw [this, ih]

lemma cubeAt_shift {t : ℕ} (mw : Fin t → ℕ) : ∀ (k : ℕ) (asg : Fin k → Fin t)
    (G : Cyc mw → ℂ) (Y c : Cyc mw), (∀ r, (∀ i, asg i ≠ r) → c r = 0) →
    cubeAt mw k asg G (Y + c) = cubeAt mw k asg G Y := by
  intro k
  induction k with
  | zero =>
    intro asg G Y c hc
    have : c = 0 := by funext r; exact hc r (fun i => i.elim0)
    rw [this, add_zero]
  | succ k ih =>
    intro asg G Y c hc
    set r0 := asg 0
    set c' : Cyc mw := c - unitAt mw r0 (c r0)
    have hc' : ∀ r, (∀ j, Fin.tail asg j ≠ r) → c' r = 0 := by
      intro r hr
      by_cases h0 : r = r0
      · subst h0; simp [c', unitAt]
      · have hcr : c r = 0 := hc r (fun i => by
          refine Fin.cases ?_ (fun j => ?_) i
          · exact fun h => h0 h.symm
          · exact hr j)
        simp [c', unitAt, hcr, Pi.single_apply, h0]
    have hsplit : Y + c = (Y + unitAt mw r0 (c r0)) + c' := by
      simp only [c']; abel
    rw [hsplit]
    simp only [cubeAt]
    congr 1
    rw [show (∑ x : ZMod (2 ^ mw r0), ∑ x' : ZMod (2 ^ mw r0),
          cubeAt mw k (Fin.tail asg) (dG mw r0 G x x') (Y + unitAt mw r0 (c r0) + c')) =
        ∑ x : ZMod (2 ^ mw r0), ∑ x' : ZMod (2 ^ mw r0),
          cubeAt mw k (Fin.tail asg) (dG mw r0 G (c r0 + x) (c r0 + x')) Y from
      sum_congr rfl fun x _ => sum_congr rfl fun x' _ => by
        rw [ih _ _ _ _ hc', ← cubeAt_comp_add]
        congr 1
        funext Z; simp only [dG, unitAt_add, add_assoc]]
    have e1 : ∀ φ : ZMod (2 ^ mw r0) → ℂ, ∑ x, φ (c r0 + x) = ∑ x, φ x := fun φ =>
      Fintype.sum_equiv (Equiv.addLeft (c r0)) _ _ (fun _ => rfl)
    calc _ = ∑ x : ZMod (2 ^ mw r0), ∑ x' : ZMod (2 ^ mw r0),
          cubeAt mw k (Fin.tail asg) (dG mw r0 G x (c r0 + x')) Y :=
        e1 (fun z => ∑ x' : ZMod (2 ^ mw r0),
          cubeAt mw k (Fin.tail asg) (dG mw r0 G z (c r0 + x')) Y)
      _ = _ := sum_congr rfl fun x _ =>
        e1 (fun z => cubeAt mw k (Fin.tail asg) (dG mw r0 G x z) Y)

/-- With every coordinate assigned, the ideal cube does not depend on the base point and equals
the Cartesian box average. -/
theorem cubeAt_eq_boxAvg {t : ℕ} (mw : Fin t → ℕ) (k : ℕ) (asg : Fin k → Fin t)
    (hsurj : ∀ r, ∃ i, asg i = r) (G : Cyc mw → ℂ) (Y : Cyc mw) :
    cubeAt mw k asg G Y = cartesianBoxAvg mw (sCount asg) G := by
  have hsupp : ∀ c : Cyc mw, ∀ r, (∀ i, asg i ≠ r) → c r = 0 := by
    intro c r hr; obtain ⟨i, hi⟩ := hsurj r; exact absurd hi (hr i)
  have hconst : ∀ Y', cubeAt mw k asg G Y' = cubeAt mw k asg G 0 := by
    intro Y'
    have := cubeAt_shift mw k asg G 0 Y' (hsupp Y')
    rwa [zero_add] at this
  rw [← avg_cubeAt_eq_boxAvg, hconst Y]
  simp_rw [hconst]
  rw [sum_const, card_univ, card_cyclic_tuple, nsmul_eq_mul]
  push_cast
  field_simp

/-- The ideal cube average is the average of the real part of `cubeAt` over the base points
`y ω`. -/
theorem idealCube_eq_avg {t : ℕ} (mw : Fin t → ℕ) : ∀ (k : ℕ) (asg : Fin k → Fin t)
    (S : Fin k → Finset ℕ) (y : (Fin k → ℕ) → Cyc mw) (G : Cyc mw → ℂ),
    idealCube mw k asg S y G =
      (∑ ω ∈ Fintype.piFinset S, (cubeAt mw k asg G (y ω)).re) /
        ((Fintype.piFinset S).card : ℝ) := by
  intro k
  induction k with
  | zero =>
    intro asg S y G
    rw [Fintype.piFinset_of_isEmpty]
    have hu : (univ : Finset (Fin 0 → ℕ)) = {Fin.elim0} := by
      ext x; simp only [mem_univ, mem_singleton, true_iff]; funext i; exact i.elim0
    rw [hu, sum_singleton, card_singleton]
    simp [idealCube, cubeAt]
  | succ k ih =>
    intro asg S y G
    simp only [idealCube]
    simp_rw [ih]
    rw [sum_piFinset_cons, card_piFinset_cons]
    simp only [cubeAt]
    set q : ℕ := 2 ^ mw (asg 0)
    have hq2 : ((2 : ℂ) ^ mw (asg 0)) ^ 2 = (((q : ℝ) ^ 2 : ℝ) : ℂ) := by
      simp [q]
    simp_rw [hq2, Complex.div_ofReal_re, Complex.re_sum]
    rw [mul_comm ((S 0).card : ℝ), ← div_div]
    congr 1
    rw [sum_div]
    refine sum_congr rfl fun ω _ => ?_
    simp only [sum_div]
    rw [Finset.sum_comm (s := Fintype.piFinset (Fin.tail S))]
    refine sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm (s := Fintype.piFinset (Fin.tail S))]
    refine sum_congr rfl fun x' _ => sum_congr rfl fun ρ _ => ?_
    simp only [q]
    push_cast
    ring

/-- With every coordinate assigned, the ideal cube is the real part of the box average. -/
theorem idealCube_eq_boxAvg {t : ℕ} (mw : Fin t → ℕ) (k : ℕ) (asg : Fin k → Fin t)
    (hsurj : ∀ r, ∃ i, asg i = r) (S : Fin k → Finset ℕ) (hS : ∀ i, (S i).Nonempty)
    (y : (Fin k → ℕ) → Cyc mw) (G : Cyc mw → ℂ) :
    idealCube mw k asg S y G = (cartesianBoxAvg mw (sCount asg) G).re := by
  rw [idealCube_eq_avg]
  simp_rw [cubeAt_eq_boxAvg mw k asg hsurj G]
  rw [sum_const, nsmul_eq_mul]
  have hne : (Fintype.piFinset S).Nonempty := Fintype.piFinset_nonempty.2 hS
  have hc : ((Fintype.piFinset S).card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.2 hne).ne'
  field_simp

end

end ColumnCS
