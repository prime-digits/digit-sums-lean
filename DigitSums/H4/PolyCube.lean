import Mathlib
import DigitSums.H4.Spec
import DigitSums.H4.Defs
import DigitSums.H4.GowersDefs
import DigitSums.H4.SbMod

open Finset

namespace H4

theorem degree_sub_comp_lt (n : ℕ) (Q : Polynomial ℝ) (hQ : Q.degree < (n + 1 : ℕ)) (c : ℝ) :
    (Q - Q.comp (Polynomial.X + Polynomial.C c)).degree < n := by
  by_cases h0 : Q = 0
  · subst h0; simp
  · have hX : (Polynomial.X + Polynomial.C c : Polynomial ℝ).natDegree = 1 := by
      exact Polynomial.natDegree_X_add_C c
    have hdeg : (Q.comp (Polynomial.X + Polynomial.C c)).degree = Q.degree := by
      rw [Polynomial.degree_eq_natDegree h0, Polynomial.degree_eq_natDegree
        (by intro h; apply h0; simpa [Polynomial.comp_eq_zero_iff] using h), Polynomial.natDegree_comp, hX]
      simp
    have hlc : (Q.comp (Polynomial.X + Polynomial.C c)).leadingCoeff = Q.leadingCoeff := by
      rw [Polynomial.leadingCoeff_comp (by rw [hX]; norm_num)]
      simp
    have := Polynomial.degree_sub_lt_left (p := Q) (q := Q.comp (Polynomial.X + Polynomial.C c))
      hdeg.symm h0 hlc.symm
    refine lt_of_lt_of_le this ?_
    rw [Polynomial.degree_eq_natDegree h0] at hQ ⊢
    have h2 : Q.natDegree < n + 1 := by exact_mod_cast hQ
    exact_mod_cast Nat.lt_succ_iff.mp h2

theorem sum_cons {s : ℕ} (F : (Fin (s+1) → Bool) → ℝ) :
    ∑ ω, F ω = ∑ ω' : Fin s → Bool, F (Fin.cons true ω') + ∑ ω' : Fin s → Bool, F (Fin.cons false ω') := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (s+1) => Bool)), Fintype.sum_prod_type,
      Fintype.sum_bool]
  rfl

theorem card_cons_true {s : ℕ} (b : Bool) (ω : Fin s → Bool) :
    (Finset.univ.filter (fun i : Fin (s+1) => (Fin.cons b ω : Fin (s+1) → Bool) i = true)).card
      = (if b then 1 else 0) + (Finset.univ.filter (fun i => ω i = true)).card := by
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
  simp

theorem poly_cube_alt_sum_deg (s : ℕ) (Q : Polynomial ℝ) (hQ : Q.degree < s) (x : ℝ) (h : Fin s → ℝ) :
    ∑ ω : Fin s → Bool, (-1 : ℝ) ^ (Finset.univ.filter (fun i => ω i = true)).card
      * Q.eval (x + ∑ i, if ω i then h i else 0) = 0 := by
  induction s generalizing Q x with
  | zero => 
    have : Q = 0 := Polynomial.degree_eq_bot.mp (by simpa using hQ)
    subst this; simp
  | succ s ih =>
    rw [sum_cons]
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    have := ih (Q - Q.comp (Polynomial.X + Polynomial.C (h 0))) (degree_sub_comp_lt _ _ hQ _) x
      (fun i => h i.succ)
    simp only [Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_C, mul_sub, Finset.sum_sub_distrib] at this
    have e1 : ∀ y : Fin s → Bool, (-1 : ℝ) ^ #{i | (Fin.cons true y : Fin (s+1) → Bool) i = true}
        = - (-1) ^ #{i | y i = true} := by
      intro y; rw [card_cons_true]; rw [pow_add]; simp
    have e0 : ∀ y : Fin s → Bool, (-1 : ℝ) ^ #{i | (Fin.cons false y : Fin (s+1) → Bool) i = true}
        = (-1) ^ #{i | y i = true} := by
      intro y; rw [card_cons_true]; simp
    simp only [e1, e0]
    simp only [if_true, Bool.false_eq_true, if_false, zero_add, neg_mul, Finset.sum_neg_distrib]
    simp only [show ∀ S : ℝ, x + (h 0 + S) = x + S + h 0 from fun S => by ring]
    linarith

/-- the alternating sum of a polynomial of degree `< s` over an `s`-cube vanishes. -/
theorem poly_cube_alt_sum (s : ℕ) (Q : Polynomial ℝ) (hQ : Q.natDegree < s) (x : ℝ) (h : Fin s → ℝ) :
    ∑ ω : Fin s → Bool, (-1 : ℝ) ^ (Finset.univ.filter (fun i => ω i = true)).card
      * Q.eval (x + ∑ i, if ω i then h i else 0) = 0 :=
  poly_cube_alt_sum_deg s Q (lt_of_le_of_lt Polynomial.degree_le_natDegree (by exact_mod_cast hQ)) x h

/-- cubes whose vertices all lie in `[0, A')` with `(s+1)A' ≤ L` lift to integer cubes. -/
theorem cube_lift (s L A' : ℕ) [NeZero L] (hA' : (s + 1) * A' ≤ L) (x : ZMod L)
    (h : Fin s → ZMod L) (hv : ∀ ω, (cvert x h ω).val < A') (ω : Fin s → Bool) :
    ((cvert x h ω).val : ℤ) = (x.val : ℤ)
      + ∑ i, if ω i then ((cvert x h (fun j => decide (j = i))).val - (x.val : ℤ)) else 0 := by
  have hx : x.val < A' := by simpa [cvert] using hv (fun _ => false)
  have hte : ∀ i, (cvert x h (fun j => decide (j = i))) = x + h i := by
    intro i; simp [cvert]
  set t : Fin s → ℤ := fun i => ((cvert x h (fun j => decide (j = i))).val : ℤ) - x.val with ht
  have ht1 : ∀ i, t i ≤ (A' : ℤ) - 1 ∧ -((A' : ℤ) - 1) ≤ t i := by
    intro i
    have h1 := hv (fun j => decide (j = i))
    have h2 : (x.val : ℤ) ≤ A' - 1 := by omega
    have h3 : ((cvert x h (fun j => decide (j = i))).val : ℤ) ≤ A' - 1 := by omega
    simp only [ht]
    constructor <;> omega
  have ht2 : ∀ i, ((t i : ℤ) : ZMod L) = h i := by
    intro i; simp only [ht]; push_cast; rw [hte i]; simp
  change ((cvert x h ω).val : ℤ) = (x.val : ℤ) + ∑ i, if ω i then t i else 0
  set W : ℤ := (x.val : ℤ) + ∑ i, if ω i then t i else 0 with hWdef
  have hW : ((W : ℤ) : ZMod L) = cvert x h ω := by
    simp only [hWdef, cvert]
    push_cast
    rw [ZMod.natCast_zmod_val]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    split_ifs
    · exact ht2 i
    · simp
  have hmod : (((cvert x h ω).val : ℤ) : ZMod L) = ((W : ℤ) : ZMod L) := by
    rw [hW]; simp
  have hd : (L : ℤ) ∣ W - ((cvert x h ω).val : ℤ) :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ L).mp hmod
  have hv0 := hv ω
  have hup : (∑ i : Fin s, if ω i then t i else 0) ≤ ∑ _i : Fin s, ((A' : ℤ) - 1) :=
    Finset.sum_le_sum (fun i _ => by
      have := ht1 i
      have : (1 : ℤ) ≤ A' := by omega
      split_ifs <;> omega)
  have hlo : ∑ _i : Fin s, (-((A' : ℤ) - 1)) ≤ (∑ i : Fin s, if ω i then t i else 0) :=
    Finset.sum_le_sum (fun i _ => by
      have := ht1 i
      have : (1 : ℤ) ≤ A' := by omega
      split_ifs <;> omega)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hup hlo
  have hLc : ((s : ℤ) + 1) * A' ≤ L := by exact_mod_cast hA'
  have hA1 : (1 : ℤ) ≤ A' := by omega
  have hxv : (x.val : ℤ) ≤ A' - 1 := by omega
  have hvv : ((cvert x h ω).val : ℤ) ≤ A' - 1 := by omega
  have hs0 : (0 : ℤ) ≤ s := by positivity
  have habs : |W - ((cvert x h ω).val : ℤ)| < L := by
    rw [abs_lt]
    constructor <;> nlinarith [Int.natCast_nonneg x.val, Int.natCast_nonneg (cvert x h ω).val]
  have := Int.eq_zero_of_abs_lt_dvd hd habs
  omega

theorem conj_e (t : ℝ) : (starRingEnd ℂ) (Spec.e t) = Spec.e (-t) := by
  unfold Spec.e
  rw [← Complex.exp_conj]
  congr 1
  simp [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]

theorem cpow_e {s : ℕ} (ω : Fin s → Bool) (t : ℝ) :
    cpow ω (Spec.e t)
      = Spec.e ((-1 : ℝ) ^ (Finset.univ.filter (fun i => ω i = true)).card * t) := by
  unfold cpow
  split_ifs with he
  · rw [he.neg_one_pow, one_mul]
  · rw [conj_e]
    have : (-1 : ℝ) ^ (Finset.univ.filter (fun i => ω i = true)).card = -1 :=
      (Nat.not_even_iff_odd.mp he).neg_one_pow
    rw [this]; congr 1; ring

theorem cpow_mul' {s : ℕ} (ω : Fin s → Bool) (a b : ℂ) :
    cpow ω (a * b) = cpow ω a * cpow ω b := by
  unfold cpow; split_ifs
  · rfl
  · exact map_mul _ _ _

theorem cpow_zero' {s : ℕ} (ω : Fin s → Bool) : cpow ω (0 : ℂ) = 0 := by
  unfold cpow; split_ifs <;> simp

theorem prod_e {ι : Type*} (S : Finset ι) (g : ι → ℝ) :
    ∏ i ∈ S, Spec.e (g i) = Spec.e (∑ i ∈ S, g i) := by
  unfold Spec.e
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.mul_sum]

/-- the polynomial twist disappears from the Gowers cube of an interval-supported function. -/
theorem gcube_poly_twist (s L A' : ℕ) [NeZero L] (hs : 1 ≤ s) (hA' : (s + 1) * A' ≤ L)
    (J : ZMod L → Prop) [DecidablePred J] (hJ : ∀ y, J y → y.val < A')
    (Q : Polynomial ℝ) (hQ : Q.natDegree < s) (f : ZMod L → ℂ) :
    gcube s L (fun y => if J y then Spec.e (Q.eval (y.val : ℝ)) * f y else 0)
      = gcube s L (fun y => if J y then f y else 0) := by
  unfold gcube gip
  congr 1
  apply Finset.sum_congr rfl; intro x _
  apply Finset.sum_congr rfl; intro h _
  by_cases hall : ∀ ω, J (cvert x h ω)
  · have hv : ∀ ω, (cvert x h ω).val < A' := fun ω => hJ _ (hall ω)
    have hR : ∀ ω : Fin s → Bool, ((cvert x h ω).val : ℝ) = (x.val : ℝ)
        + ∑ i, if ω i then (((cvert x h (fun j => decide (j = i))).val : ℝ) - (x.val : ℝ)) else 0 := by
      intro ω
      have := cube_lift s L A' hA' x h hv ω
      exact_mod_cast this
    have hsum := poly_cube_alt_sum s Q hQ (x.val : ℝ)
      (fun i => ((cvert x h (fun j => decide (j = i))).val : ℝ) - (x.val : ℝ))
    simp only [← hR] at hsum
    have hL : ∏ ω : Fin s → Bool, cpow ω
        ((fun y => if J y then Spec.e (Q.eval (y.val : ℝ)) * f y else 0) (cvert x h ω))
        = (∏ ω : Fin s → Bool, cpow ω (Spec.e (Q.eval ((cvert x h ω).val : ℝ))))
          * ∏ ω : Fin s → Bool, cpow ω (f (cvert x h ω)) := by
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl; intro ω _
      simp only [if_pos (hall ω), cpow_mul']
    have hR2 : ∏ ω : Fin s → Bool, cpow ω
        ((fun y => if J y then f y else 0) (cvert x h ω))
        = ∏ ω : Fin s → Bool, cpow ω (f (cvert x h ω)) := by
      apply Finset.prod_congr rfl; intro ω _
      simp only [if_pos (hall ω)]
    rw [hL, hR2]
    have h1 : ∏ ω : Fin s → Bool, cpow ω (Spec.e (Q.eval ((cvert x h ω).val : ℝ))) = 1 := by
      simp only [cpow_e]
      rw [prod_e, hsum, Spec.e]; simp
    rw [h1, one_mul]
  · push_neg at hall
    obtain ⟨ω0, h0⟩ := hall
    rw [Finset.prod_eq_zero (Finset.mem_univ ω0) (by simp only [if_neg h0, cpow_zero']),
      Finset.prod_eq_zero (Finset.mem_univ ω0) (by simp only [if_neg h0, cpow_zero'])]

end H4
