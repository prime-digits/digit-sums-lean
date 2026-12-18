import Mathlib
import DigitSums.H4.Spec
import DigitSums.H4.Defs
import DigitSums.H4.GowersDefs

open Finset

namespace H4

namespace GCSAux

/-! ### Cube bookkeeping: splitting one direction -/

lemma card_insertNth {s : ℕ} (i : Fin (s + 1)) (b : Bool) (ω : Fin s → Bool) :
    (univ.filter (fun j => (Fin.insertNth i b ω : Fin (s + 1) → Bool) j = true)).card =
      (univ.filter (fun j => ω j = true)).card + (if b then 1 else 0) := by
  rw [card_filter, card_filter, Fin.sum_univ_succAbove _ i]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  cases b <;> simp [add_comm]

lemma cpow_insertNth {s : ℕ} (i : Fin (s + 1)) (b : Bool) (ω : Fin s → Bool) (z : ℂ) :
    cpow (Fin.insertNth i b ω : Fin (s + 1) → Bool) z =
      if b then (starRingEnd ℂ) (cpow ω z) else cpow ω z := by
  unfold cpow
  rw [card_insertNth]
  cases b
  · simp
  · simp only [ite_true, Nat.even_add_one]
    split_ifs <;> simp

lemma cvert_insertNth {s L : ℕ} (i : Fin (s + 1)) (x t : ZMod L) (h : Fin s → ZMod L)
    (b : Bool) (ω : Fin s → Bool) :
    cvert x (Fin.insertNth i t h : Fin (s + 1) → ZMod L) (Fin.insertNth i b ω) =
      cvert (x + if b then t else 0) h ω := by
  unfold cvert
  rw [Fin.sum_univ_succAbove _ i]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  ring

lemma cpow_mul {s : ℕ} (ω : Fin s → Bool) (a b : ℂ) : cpow ω (a * b) = cpow ω a * cpow ω b := by
  unfold cpow; split_ifs <;> simp

lemma cpow_conj {s : ℕ} (ω : Fin s → Bool) (a : ℂ) :
    cpow ω ((starRingEnd ℂ) a) = (starRingEnd ℂ) (cpow ω a) := by
  unfold cpow; split_ifs <;> simp

lemma norm_cpow {s : ℕ} (ω : Fin s → Bool) (a : ℂ) : ‖cpow ω a‖ = ‖a‖ := by
  unfold cpow; split_ifs <;> simp

lemma cpow_one {s : ℕ} (ω : Fin s → Bool) : cpow ω 1 = 1 := by
  unfold cpow; split_ifs <;> simp

lemma prod_split {M : Type*} [CommMonoid M] {s : ℕ} (i : Fin (s + 1))
    (G : (Fin (s + 1) → Bool) → M) :
    ∏ ω, G ω = (∏ ω : Fin s → Bool, G (Fin.insertNth i false ω)) *
      ∏ ω : Fin s → Bool, G (Fin.insertNth i true ω) := by
  rw [← (Fin.insertNthEquiv (fun _ => Bool) i).prod_comp, Fintype.prod_prod_type,
    Fintype.prod_bool, mul_comm]
  rfl

lemma sum_split {M : Type*} [AddCommMonoid M] {s L : ℕ} [NeZero L] (i : Fin (s + 1))
    (G : (Fin (s + 1) → ZMod L) → M) :
    ∑ h, G h = ∑ t : ZMod L, ∑ h : Fin s → ZMod L, G (Fin.insertNth i t h) := by
  rw [← (Fin.insertNthEquiv (fun _ => ZMod L) i).sum_comp, Fintype.sum_prod_type]
  rfl

/-- the `s`-dimensional face product. -/
noncomputable def face (s L : ℕ) (A : (Fin s → Bool) → ZMod L → ℂ) (x : ZMod L)
    (h : Fin s → ZMod L) : ℂ :=
  ∏ ω : Fin s → Bool, cpow ω (A ω (cvert x h ω))

/-- the `s`-dimensional face sum. -/
noncomputable def Pf (s L : ℕ) [NeZero L] (A : (Fin s → Bool) → ZMod L → ℂ)
    (h : Fin s → ZMod L) : ℂ :=
  ∑ x : ZMod L, face s L A x h

lemma face_split {s L : ℕ} (i : Fin (s + 1))
    (F : (Fin (s + 1) → Bool) → ZMod L → ℂ) (x t : ZMod L) (h : Fin s → ZMod L) :
    face (s + 1) L F x (Fin.insertNth i t h) =
      face s L (fun ω => F (Fin.insertNth i false ω)) x h *
        (starRingEnd ℂ) (face s L (fun ω => F (Fin.insertNth i true ω)) (x + t) h) := by
  unfold face
  rw [prod_split i]
  simp only [cpow_insertNth, cvert_insertNth, ite_true, Bool.false_eq_true, ite_false,
    add_zero, map_prod]

lemma gip_eq_face (s L : ℕ) [NeZero L] (F : (Fin s → Bool) → ZMod L → ℂ) :
    gip s L F = ((L : ℂ) ^ (s + 1))⁻¹ * ∑ x : ZMod L, ∑ h : Fin s → ZMod L, face s L F x h :=
  rfl

lemma gip_split {s L : ℕ} [NeZero L] (i : Fin (s + 1))
    (F : (Fin (s + 1) → Bool) → ZMod L → ℂ) :
    gip (s + 1) L F = ((L : ℂ) ^ (s + 1 + 1))⁻¹ *
      ∑ h : Fin s → ZMod L, Pf s L (fun ω => F (Fin.insertNth i false ω)) h *
        (starRingEnd ℂ) (Pf s L (fun ω => F (Fin.insertNth i true ω)) h) := by
  rw [gip_eq_face]
  congr 1
  calc ∑ x : ZMod L, ∑ h : Fin (s + 1) → ZMod L, face (s + 1) L F x h
      = ∑ x : ZMod L, ∑ t : ZMod L, ∑ h : Fin s → ZMod L,
          face s L (fun ω => F (Fin.insertNth i false ω)) x h *
            (starRingEnd ℂ) (face s L (fun ω => F (Fin.insertNth i true ω)) (x + t) h) := by
        refine sum_congr rfl fun x _ => ?_
        rw [sum_split i]
        simp only [face_split]
    _ = ∑ x : ZMod L, ∑ h : Fin s → ZMod L, ∑ y : ZMod L,
          face s L (fun ω => F (Fin.insertNth i false ω)) x h *
            (starRingEnd ℂ) (face s L (fun ω => F (Fin.insertNth i true ω)) y h) := by
        refine sum_congr rfl fun x _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun h _ => ?_
        exact Equiv.sum_comp (Equiv.addLeft x) (fun y => face s L
          (fun ω => F (Fin.insertNth i false ω)) x h *
            (starRingEnd ℂ) (face s L (fun ω => F (Fin.insertNth i true ω)) y h))
    _ = ∑ h : Fin s → ZMod L, Pf s L (fun ω => F (Fin.insertNth i false ω)) h *
        (starRingEnd ℂ) (Pf s L (fun ω => F (Fin.insertNth i true ω)) h) := by
        rw [sum_comm]
        refine sum_congr rfl fun h _ => ?_
        simp only [Pf, map_sum, sum_mul, mul_sum]
        exact sum_comm

/-- the squared-norm sum. -/
noncomputable def R (s L : ℕ) [NeZero L] (A : (Fin s → Bool) → ZMod L → ℂ) : ℝ :=
  ∑ h : Fin s → ZMod L, ‖Pf s L A h‖ ^ 2

lemma R_nonneg (s L : ℕ) [NeZero L] (A : (Fin s → Bool) → ZMod L → ℂ) : 0 ≤ R s L A :=
  sum_nonneg fun _ _ => sq_nonneg _

lemma gip_sym {s L : ℕ} [NeZero L] (i : Fin (s + 1)) (F : (Fin (s + 1) → Bool) → ZMod L → ℂ)
    (hF : ∀ ω, F (Fin.insertNth i true ω) = F (Fin.insertNth i false ω)) :
    gip (s + 1) L F = ((((L : ℝ) ^ (s + 1 + 1))⁻¹ * R s L (fun ω => F (Fin.insertNth i false ω))
      : ℝ) : ℂ) := by
  rw [gip_split i]
  simp only [hF, Complex.mul_conj', R]
  push_cast
  rfl

lemma gcube_eq (s L : ℕ) [NeZero L] (f : ZMod L → ℂ) :
    gcube (s + 1) L f = ((((L : ℝ) ^ (s + 1 + 1))⁻¹ * R s L (fun _ => f) : ℝ) : ℂ) :=
  gip_sym 0 (fun _ => f) (fun _ => rfl)

lemma gcube_re (s L : ℕ) [NeZero L] (f : ZMod L → ℂ) :
    (gcube (s + 1) L f).re = ((L : ℝ) ^ (s + 1 + 1))⁻¹ * R s L (fun _ => f) := by
  rw [gcube_eq]; rfl

lemma gcube_re_nonneg {s L : ℕ} [NeZero L] (hs : 1 ≤ s) (f : ZMod L → ℂ) :
    0 ≤ (gcube s L f).re := by
  obtain ⟨s, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
  rw [gcube_re]
  exact mul_nonneg (by positivity) (R_nonneg _ _ _)

/-- freeze coordinate `i` at `b`. -/
def D {s L : ℕ} (i : Fin s) (b : Bool) (F : (Fin s → Bool) → ZMod L → ℂ) :
    (Fin s → Bool) → ZMod L → ℂ :=
  fun ω => F (Function.update ω i b)

lemma gip_D {s L : ℕ} [NeZero L] (i : Fin (s + 1)) (b : Bool)
    (F : (Fin (s + 1) → Bool) → ZMod L → ℂ) :
    gip (s + 1) L (D i b F) = ((((L : ℝ) ^ (s + 1 + 1))⁻¹ *
      R s L (fun ω => F (Fin.insertNth i b ω)) : ℝ) : ℂ) := by
  rw [gip_sym i]
  · simp only [D, Fin.update_insertNth]
  · intro ω; simp only [D, Fin.update_insertNth]

lemma gip_cs {s L : ℕ} [NeZero L] (i : Fin (s + 1)) (F : (Fin (s + 1) → Bool) → ZMod L → ℂ) :
    ‖gip (s + 1) L F‖ ^ 2 ≤ (gip (s + 1) L (D i false F)).re * (gip (s + 1) L (D i true F)).re := by
  rw [gip_D, gip_D, gip_split i, Complex.ofReal_re, Complex.ofReal_re]
  set P0 := Pf s L (fun ω => F (Fin.insertNth i false ω))
  set P1 := Pf s L (fun ω => F (Fin.insertNth i true ω))
  set c : ℝ := ((L : ℝ) ^ (s + 1 + 1))⁻¹ with hc
  have hc0 : 0 ≤ c := by positivity
  have h1 : ‖((L : ℂ) ^ (s + 1 + 1))⁻¹ * ∑ h, P0 h * (starRingEnd ℂ) (P1 h)‖ ≤
      c * ∑ h, ‖P0 h‖ * ‖P1 h‖ := by
    rw [norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
    gcongr
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    simp [norm_mul]
  have h2 : (∑ h, ‖P0 h‖ * ‖P1 h‖) ^ 2 ≤ (∑ h, ‖P0 h‖ ^ 2) * ∑ h, ‖P1 h‖ ^ 2 :=
    sum_mul_sq_le_sq_mul_sq _ _ _
  calc _ ≤ (c * ∑ h, ‖P0 h‖ * ‖P1 h‖) ^ 2 := by gcongr
    _ = c ^ 2 * (∑ h, ‖P0 h‖ * ‖P1 h‖) ^ 2 := by ring
    _ ≤ c ^ 2 * ((∑ h, ‖P0 h‖ ^ 2) * ∑ h, ‖P1 h‖ ^ 2) := by gcongr
    _ = _ := by simp only [R]; ring

lemma gip_D_re_nonneg {s L : ℕ} [NeZero L] (i : Fin (s + 1)) (b : Bool)
    (F : (Fin (s + 1) → Bool) → ZMod L → ℂ) : 0 ≤ (gip (s + 1) L (D i b F)).re := by
  rw [gip_D, Complex.ofReal_re]
  exact mul_nonneg (by positivity) (R_nonneg _ _ _)

lemma norm_gip_D {s L : ℕ} [NeZero L] (i : Fin (s + 1)) (b : Bool)
    (F : (Fin (s + 1) → Bool) → ZMod L → ℂ) :
    ‖gip (s + 1) L (D i b F)‖ = (gip (s + 1) L (D i b F)).re := by
  rw [gip_D, Complex.ofReal_re, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
  exact mul_nonneg (by positivity) (R_nonneg _ _ _)

lemma prod_D {s L : ℕ} [NeZero L] (i : Fin (s + 1)) (b : Bool)
    (F : (Fin (s + 1) → Bool) → ZMod L → ℂ) (Φ : (ZMod L → ℂ) → ℝ) :
    ∏ ω, Φ (D i b F ω) = (∏ ω : Fin s → Bool, Φ (F (Fin.insertNth i b ω))) ^ 2 := by
  rw [prod_split i]
  simp only [D, Fin.update_insertNth]
  ring

lemma gcs_aux (s L : ℕ) [NeZero L] : ∀ k ≤ s + 1, ∀ F : (Fin (s + 1) → Bool) → ZMod L → ℂ,
    (∀ ω ω', (∀ j : Fin (s + 1), j.val < k → ω j = ω' j) → F ω = F ω') →
    ‖gip (s + 1) L F‖ ^ (2 ^ (s + 1)) ≤ ∏ ω, (gcube (s + 1) L (F ω)).re := by
  intro k
  induction k with
  | zero =>
    intro _ F hF
    have hc : F = fun _ => F (fun _ => false) :=
      funext fun ω => hF _ _ (fun j hj => absurd hj (Nat.not_lt_zero _))
    rw [hc]
    change ‖gcube (s + 1) L (F fun _ => false)‖ ^ _ ≤
      ∏ _ω : Fin (s + 1) → Bool, (gcube (s + 1) L (F fun _ => false)).re
    rw [prod_const, gcube_eq, Complex.ofReal_re, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (by positivity) (R_nonneg _ _ _))]
    simp
  | succ k ih =>
    intro hk F hF
    set i : Fin (s + 1) := ⟨k, by omega⟩ with hi
    have hD : ∀ b, ‖gip (s + 1) L (D i b F)‖ ^ (2 ^ (s + 1)) ≤
        ∏ ω, (gcube (s + 1) L (D i b F ω)).re := by
      intro b
      refine ih (by omega) _ (fun ω ω' hωω' => ?_)
      simp only [D]
      apply hF
      intro j hj
      by_cases hji : j = i
      · subst hji; simp
      · rw [Function.update_of_ne hji, Function.update_of_ne hji]
        apply hωω'
        have : j.val ≠ k := fun h => hji (Fin.ext h)
        omega
    set Q : Bool → ℝ := fun b =>
      ∏ ω : Fin s → Bool, (gcube (s + 1) L (F (Fin.insertNth i b ω))).re with hQ
    have hQ0 : ∀ b, 0 ≤ Q b := fun b =>
      prod_nonneg fun _ _ => gcube_re_nonneg (by omega) _
    have hg : ∀ b, (gip (s + 1) L (D i b F)).re ^ (2 ^ s) ≤ Q b := by
      intro b
      have h := hD b
      rw [norm_gip_D, prod_D i b F (fun f => (gcube (s + 1) L f).re), pow_succ, pow_mul] at h
      exact (pow_le_pow_iff_left₀ (pow_nonneg (gip_D_re_nonneg i b F) _) (hQ0 b)
        two_ne_zero).1 h
    calc ‖gip (s + 1) L F‖ ^ (2 ^ (s + 1)) = (‖gip (s + 1) L F‖ ^ 2) ^ (2 ^ s) := by
          rw [← pow_mul, pow_succ, mul_comm]
      _ ≤ ((gip (s + 1) L (D i false F)).re * (gip (s + 1) L (D i true F)).re) ^ (2 ^ s) := by
          gcongr
          exact gip_cs i F
      _ = (gip (s + 1) L (D i false F)).re ^ (2 ^ s) *
            (gip (s + 1) L (D i true F)).re ^ (2 ^ s) := mul_pow _ _ _
      _ ≤ Q false * Q true := by
          gcongr
          · exact pow_nonneg (gip_D_re_nonneg i true F) _
          · exact hQ0 false
          · exact hg false
          · exact hg true
      _ = ∏ ω, (gcube (s + 1) L (F ω)).re := by
          rw [prod_split i (fun ω => (gcube (s + 1) L (F ω)).re), hQ]

lemma gcs_pow (s L : ℕ) [NeZero L] (hs : 1 ≤ s) (F : (Fin s → Bool) → ZMod L → ℂ) :
    ‖gip s L F‖ ^ (2 ^ s) ≤ ∏ ω, (gcube s L (F ω)).re := by
  obtain ⟨s, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
  refine gcs_aux s L (s + 1) le_rfl F (fun ω ω' h => ?_)
  congr 1
  funext j
  exact h j j.isLt

lemma pow_two_pow_rpow (s : ℕ) {a : ℝ} (ha : 0 ≤ a) : (a ^ (2 ^ s)) ^ ((1 : ℝ) / 2 ^ s) = a := by
  have hn : (2 ^ s : ℕ) ≠ 0 := by positivity
  have := Real.pow_rpow_inv_natCast ha hn
  rw [show ((1 : ℝ) / 2 ^ s) = (((2 ^ s : ℕ) : ℝ))⁻¹ by push_cast; ring]
  exact this

lemma gnorm_nonneg' {s L : ℕ} [NeZero L] (hs : 1 ≤ s) (f : ZMod L → ℂ) : 0 ≤ gnorm s L f :=
  Real.rpow_nonneg (gcube_re_nonneg hs f) _

lemma cpow_add {s : ℕ} (ω : Fin s → Bool) (a b : ℂ) : cpow ω (a + b) = cpow ω a + cpow ω b := by
  unfold cpow; split_ifs <;> simp

lemma cpow_zero {s : ℕ} (ω : Fin s → Bool) : cpow ω 0 = 0 := by
  unfold cpow; split_ifs <;> simp

/-! ### scalar multiples -/

lemma Pf_smul (s L : ℕ) [NeZero L] (c : ℂ) (f : ZMod L → ℂ) (h : Fin s → ZMod L) :
    Pf s L (fun _ => fun y => c * f y) h =
      (∏ ω : Fin s → Bool, cpow ω c) * Pf s L (fun _ => f) h := by
  simp only [Pf, face, cpow_mul, prod_mul_distrib, mul_sum]

lemma norm_prod_cpow (s : ℕ) (c : ℂ) : ‖∏ ω : Fin s → Bool, cpow ω c‖ = ‖c‖ ^ (2 ^ s) := by
  rw [norm_prod]
  simp [norm_cpow]

lemma gcube_re_smul (s L : ℕ) [NeZero L] (c : ℂ) (f : ZMod L → ℂ) :
    (gcube (s + 1) L (fun y => c * f y)).re = ‖c‖ ^ (2 ^ (s + 1)) * (gcube (s + 1) L f).re := by
  rw [gcube_re, gcube_re]
  simp only [R, Pf_smul, norm_mul, norm_prod_cpow, mul_pow, ← mul_sum]
  rw [← pow_mul, ← pow_succ]
  ring

/-! ### the mean inequality helpers -/

lemma face_one (s L : ℕ) (x : ZMod L) (h : Fin s → ZMod L) :
    face s L (fun _ => fun _ => (1 : ℂ)) x h = 1 := by
  simp [face, cpow_one]

lemma gcube_one (s L : ℕ) [NeZero L] : gcube s L (fun _ => (1 : ℂ)) = 1 := by
  have hL : (L : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne L
  unfold gcube
  rw [gip_eq_face]
  simp only [face_one, sum_const, card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  push_cast
  field_simp
  ring

lemma gnorm_one (s L : ℕ) [NeZero L] : gnorm s L (fun _ => (1 : ℂ)) = 1 := by
  simp [gnorm, gcube_one]

/-! ### characters -/

/-- the additive character `y ↦ e(ξ y / L)`. -/
noncomputable def chi (L : ℕ) (ξ : ℤ) (y : ZMod L) : ℂ := Spec.e ((ξ : ℝ) * (y.val : ℝ) / L)

lemma e_add' (x y : ℝ) : Spec.e (x + y) = Spec.e x * Spec.e y := by
  unfold Spec.e; push_cast; rw [← Complex.exp_add]; ring_nf

lemma norm_e' (x : ℝ) : ‖Spec.e x‖ = 1 := by
  unfold Spec.e
  have : (2 * Real.pi * Complex.I * x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

lemma e_int (n : ℤ) : Spec.e (n : ℝ) = 1 := by
  unfold Spec.e
  rw [show (2 * Real.pi * Complex.I * (((n : ℝ)) : ℂ)) = n * (2 * Real.pi * Complex.I) by
    push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I n

lemma chi_add {L : ℕ} [NeZero L] (ξ : ℤ) (a b : ZMod L) :
    chi L ξ (a + b) = chi L ξ a * chi L ξ b := by
  unfold chi
  rw [← e_add']
  have hL : (L : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne L
  have hv : (a.val : ℝ) + b.val = (a + b).val + L * (((a.val + b.val) / L : ℕ) : ℝ) := by
    rw [ZMod.val_add]
    exact_mod_cast (Nat.mod_add_div _ _).symm
  generalize (a.val + b.val) / L = q at hv ⊢
  have : (ξ : ℝ) * a.val / L + ξ * b.val / L =
      ξ * (a + b).val / L + ((ξ * (q : ℤ) : ℤ) : ℝ) := by
    calc (ξ : ℝ) * a.val / L + ξ * b.val / L = ξ * ((a.val : ℝ) + b.val) / L := by ring
      _ = ξ * ((a + b).val + L * (q : ℝ)) / L := by rw [hv]
      _ = _ := by push_cast; field_simp
  rw [this, e_add', e_int, mul_one]

lemma norm_chi (L : ℕ) (ξ : ℤ) (y : ZMod L) : ‖chi L ξ y‖ = 1 := norm_e' _

lemma chi_mul_conj {L : ℕ} [NeZero L] (ξ : ℤ) (y t : ZMod L) :
    chi L ξ y * (starRingEnd ℂ) (chi L ξ (y + t)) = (starRingEnd ℂ) (chi L ξ t) := by
  rw [chi_add, map_mul, ← mul_assoc, Complex.mul_conj', norm_chi]
  simp

lemma cvert_add {s L : ℕ} (x t : ZMod L) (h : Fin s → ZMod L) (ω : Fin s → Bool) :
    cvert (x + t) h ω = cvert x h ω + t := by
  unfold cvert; ring

lemma face_chi {s L : ℕ} [NeZero L] (ξ : ℤ) (x t : ZMod L) (h : Fin s → ZMod L) :
    face (s + 1) L (fun _ => chi L ξ) x (Fin.insertNth 0 t h) =
      ∏ ω : Fin s → Bool, cpow ω ((starRingEnd ℂ) (chi L ξ t)) := by
  rw [face_split]
  unfold face
  rw [map_prod, ← prod_mul_distrib]
  refine prod_congr rfl fun ω _ => ?_
  rw [← cpow_conj, ← cpow_mul, cvert_add, chi_mul_conj]

lemma face_chi_indep {s L : ℕ} [NeZero L] (ξ : ℤ) (x : ZMod L) (h : Fin (s + 1) → ZMod L) :
    face (s + 1) L (fun _ => chi L ξ) x h = face (s + 1) L (fun _ => chi L ξ) 0 h := by
  rw [← Fin.insertNth_self_removeNth 0 h, face_chi, face_chi]

lemma norm_face_chi {s L : ℕ} (ξ : ℤ) (x : ZMod L) (h : Fin s → ZMod L) :
    ‖face s L (fun _ => chi L ξ) x h‖ = 1 := by
  unfold face
  rw [norm_prod]
  simp [norm_cpow, norm_chi]

lemma Pf_chi {s L : ℕ} [NeZero L] (ξ : ℤ) (f : ZMod L → ℂ) (h : Fin (s + 1) → ZMod L) :
    Pf (s + 1) L (fun _ => fun y => chi L ξ y * f y) h =
      face (s + 1) L (fun _ => chi L ξ) 0 h * Pf (s + 1) L (fun _ => f) h := by
  unfold Pf
  rw [mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [← face_chi_indep ξ x h]
  simp only [face, cpow_mul, prod_mul_distrib]

lemma gcube_chi {s L : ℕ} [NeZero L] (ξ : ℤ) (f : ZMod L → ℂ) :
    gcube (s + 1 + 1) L (fun y => chi L ξ y * f y) = gcube (s + 1 + 1) L f := by
  rw [gcube_eq, gcube_eq]
  simp only [R, Pf_chi, norm_mul, norm_face_chi, one_mul]

/-! ### multilinear expansion -/

lemma face_add {s L : ℕ} (f g : ZMod L → ℂ) (x : ZMod L) (h : Fin s → ZMod L) :
    face s L (fun _ => fun y => f y + g y) x h =
      ∑ S : (Fin s → Bool) → Bool, face s L (fun ω => if S ω then f else g) x h := by
  unfold face
  calc ∏ ω : Fin s → Bool, cpow ω (f (cvert x h ω) + g (cvert x h ω))
      = ∏ ω : Fin s → Bool, ∑ b : Bool, cpow ω ((if b then f else g) (cvert x h ω)) :=
        prod_congr rfl fun ω _ => by rw [Fintype.sum_bool]; simp [cpow_add]
    _ = _ := by rw [Fintype.prod_sum]

lemma gcube_add {s L : ℕ} [NeZero L] (f g : ZMod L → ℂ) :
    gcube s L (fun y => f y + g y) =
      ∑ S : (Fin s → Bool) → Bool, gip s L (fun ω => if S ω then f else g) := by
  unfold gcube
  simp only [gip_eq_face, face_add, ← mul_sum]
  congr 1
  calc ∑ x : ZMod L, ∑ h : Fin s → ZMod L, ∑ S : (Fin s → Bool) → Bool,
        face s L (fun ω => if S ω then f else g) x h
      = ∑ x : ZMod L, ∑ S : (Fin s → Bool) → Bool, ∑ h : Fin s → ZMod L,
        face s L (fun ω => if S ω then f else g) x h := sum_congr rfl fun _ _ => sum_comm
    _ = _ := sum_comm

lemma gnorm_zero' {s L : ℕ} [NeZero L] (hs : 1 ≤ s) : gnorm s L (fun _ => (0 : ℂ)) = 0 := by
  have hface : ∀ x (h : Fin s → ZMod L), face s L (fun _ => fun _ => (0 : ℂ)) x h = 0 := by
    intro x h
    exact prod_eq_zero (mem_univ (fun _ => false)) (cpow_zero _)
  unfold gnorm gcube
  rw [gip_eq_face]
  simp only [hface, sum_const_zero, mul_zero, Complex.zero_re]
  exact Real.zero_rpow (by positivity)

end GCSAux

open GCSAux

theorem gcube_real_nonneg (s L : ℕ) [NeZero L] (hs : 1 ≤ s) (f : ZMod L → ℂ) :
    (gcube s L f).im = 0 ∧ 0 ≤ (gcube s L f).re := by
  obtain ⟨s, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
  refine ⟨?_, gcube_re_nonneg hs f⟩
  rw [gcube_eq, Complex.ofReal_im]

/-- Gowers–Cauchy–Schwarz inequality. -/
theorem gcs (s L : ℕ) [NeZero L] (hs : 1 ≤ s) (F : (Fin s → Bool) → ZMod L → ℂ) :
    ‖gip s L F‖ ≤ ∏ ω, gnorm s L (F ω) := by
  have hn : (2 ^ s : ℕ) ≠ 0 := by positivity
  have h := gcs_pow s L hs F
  unfold gnorm
  rw [Real.finsetProd_rpow _ _ (fun ω _ => gcube_re_nonneg hs _)]
  calc ‖gip s L F‖ = (‖gip s L F‖ ^ (2 ^ s : ℕ)) ^ (((2 ^ s : ℕ) : ℝ)⁻¹) :=
        (Real.pow_rpow_inv_natCast (norm_nonneg _) hn).symm
    _ ≤ (∏ ω, (gcube s L (F ω)).re) ^ (((2 ^ s : ℕ) : ℝ)⁻¹) := by
        gcongr
    _ = _ := by congr 1; push_cast; ring


theorem gnorm_smul (s L : ℕ) [NeZero L] (hs : 1 ≤ s) (c : ℂ) (f : ZMod L → ℂ) :
    gnorm s L (fun y => c * f y) = ‖c‖ * gnorm s L f := by
  obtain ⟨s, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
  unfold gnorm
  rw [gcube_re_smul, Real.mul_rpow (by positivity) (gcube_re_nonneg hs f),
    pow_two_pow_rpow _ (norm_nonneg _)]

theorem gnorm_add_le (s L : ℕ) [NeZero L] (hs : 2 ≤ s) (f g : ZMod L → ℂ) :
    gnorm s L (fun y => f y + g y) ≤ gnorm s L f + gnorm s L g := by
  have hs1 : 1 ≤ s := by omega
  have key : (gcube s L (fun y => f y + g y)).re ≤ (gnorm s L f + gnorm s L g) ^ (2 ^ s) := by
    calc (gcube s L (fun y => f y + g y)).re ≤ ‖gcube s L (fun y => f y + g y)‖ :=
          Complex.re_le_norm _
      _ = ‖∑ S : (Fin s → Bool) → Bool, gip s L (fun ω => if S ω then f else g)‖ := by
          rw [gcube_add]
      _ ≤ ∑ S : (Fin s → Bool) → Bool, ‖gip s L (fun ω => if S ω then f else g)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ S : (Fin s → Bool) → Bool, ∏ ω, gnorm s L (if S ω then f else g) :=
          sum_le_sum fun S _ => gcs s L hs1 _
      _ = ∑ S : (Fin s → Bool) → Bool, ∏ ω, (if S ω then gnorm s L f else gnorm s L g) := by
          refine sum_congr rfl fun S _ => prod_congr rfl fun ω _ => ?_
          split_ifs <;> rfl
      _ = ∏ ω : Fin s → Bool, ∑ b : Bool, (if b then gnorm s L f else gnorm s L g) :=
          (Fintype.prod_sum (fun (_ : Fin s → Bool) (b : Bool) =>
            if b then gnorm s L f else gnorm s L g)).symm
      _ = (gnorm s L f + gnorm s L g) ^ (2 ^ s) := by
          simp [Fintype.sum_bool, prod_const]
  have hab : 0 ≤ gnorm s L f + gnorm s L g :=
    add_nonneg (gnorm_nonneg' hs1 f) (gnorm_nonneg' hs1 g)
  calc gnorm s L (fun y => f y + g y)
      ≤ ((gnorm s L f + gnorm s L g) ^ (2 ^ s)) ^ ((1 : ℝ) / 2 ^ s) :=
        Real.rpow_le_rpow (gcube_re_nonneg hs1 _) key (by positivity)
    _ = gnorm s L f + gnorm s L g := pow_two_pow_rpow s hab

theorem gnorm_sum_le (s L : ℕ) [NeZero L] (hs : 2 ≤ s) {ι : Type*} (T : Finset ι)
    (a : ι → ℂ) (g : ι → ZMod L → ℂ) :
    gnorm s L (fun y => ∑ i ∈ T, a i * g i y) ≤ ∑ i ∈ T, ‖a i‖ * gnorm s L (g i) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    rw [gnorm_zero' (by omega)]
  | insert j T hj ih =>
    simp only [sum_insert hj]
    calc gnorm s L (fun y => a j * g j y + ∑ i ∈ T, a i * g i y)
        ≤ gnorm s L (fun y => a j * g j y) + gnorm s L (fun y => ∑ i ∈ T, a i * g i y) :=
          gnorm_add_le s L hs _ _
      _ ≤ ‖a j‖ * gnorm s L (g j) + ∑ i ∈ T, ‖a i‖ * gnorm s L (g i) := by
          rw [gnorm_smul s L (by omega)]
          exact add_le_add le_rfl ih

/-- the mean inequality. -/
theorem mean_le_gnorm (s L : ℕ) [NeZero L] (hs : 1 ≤ s) (f : ZMod L → ℂ) :
    ‖((L : ℂ))⁻¹ * ∑ y, f y‖ ≤ gnorm s L f := by
  classical
  have hL : (L : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne L
  let ω0 : Fin s → Bool := fun _ => false
  let F : (Fin s → Bool) → ZMod L → ℂ := fun ω => if ω = ω0 then f else fun _ => 1
  have hface : ∀ x (h : Fin s → ZMod L), face s L F x h = f x := by
    intro x h
    unfold face
    rw [Fintype.prod_eq_single ω0]
    · simp [F, ω0, cpow, cvert]
    · intro ω hω
      simp [F, hω, cpow_one]
  have hgip : gip s L F = (L : ℂ)⁻¹ * ∑ y, f y := by
    rw [gip_eq_face]
    simp only [hface, sum_const, card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin,
      nsmul_eq_mul]
    rw [← mul_sum]
    push_cast
    field_simp
    ring
  have h := gcs s L hs F
  rw [hgip, Fintype.prod_eq_single ω0 (fun ω hω => by simp [F, hω, gnorm_one])] at h
  simpa [F] using h

/-- additive characters are invisible to `U^s`, `s ≥ 2`. -/
theorem gnorm_char_mul (s L : ℕ) [NeZero L] (hs : 2 ≤ s) (ξ : ℤ) (f : ZMod L → ℂ) :
    gnorm s L (fun y => Spec.e ((ξ : ℝ) * (y.val : ℝ) / L) * f y) = gnorm s L f := by
  obtain ⟨s, rfl⟩ : ∃ t, s = t + 1 + 1 := ⟨s - 2, by omega⟩
  unfold gnorm
  change (gcube (s + 1 + 1) L (fun y => chi L ξ y * f y)).re ^ _ = _
  rw [gcube_chi]

end H4
