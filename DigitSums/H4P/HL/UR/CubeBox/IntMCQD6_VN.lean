import DigitSums.H4P.HL.UR.CubeBox.IntMCQD6_Diff

/-!
# Duet D6 (20 Dec), d = 2 terminal: the von Neumann step for label products

For functions `g_0, …, g_n : ℤ/L → ℂ` bounded by `1` and integer multipliers `d_i`,
`Vq k (n+1) g d = E_W gcube_k (y ↦ Π_i g_i(y + d_i W))`.

* **`vn_step`**: `‖Vq(g, d)‖² ≤ E_t Re Vq(g^t, d')` with `g^t_i = dif ((d_{i+1} - d_0) t) g_{i+1}`,
  `d'_i = d_{i+1} - d_0` (translate by `-d_0 W`, Cauchy–Schwarz in `(x, h)`, expand the square
  in `W`): one label fewer, one derivative direction more.
* **`vq_chain`**: `Re Vq(g, d)^{2^n} ≤ E_{t ∈ (ℤ/L)^n} Re gcube_k(difs ((d_n - d_j) t_j)_j g_n)`.
* **`vq_bound`** (with `IntMCQD6_Diff`): if `d_n ≠ d_j` for `j < n`,
  `Re Vq(g, d)^{2^n} ≤ Π_j |d_n - d_j| · Re gcube_{k+n}(g_n)`.
-/

open Finset

namespace H4P.HL.UR.DC.IntMCQ.D6

open H4 H4.GCSAux

variable {L : ℕ}

theorem gcube_translate' [NeZero L] (s : ℕ) (f : ZMod L → ℂ) (a : ZMod L) :
    gcube s L (fun y => f (y + a)) = gcube s L f := by
  unfold gcube gip
  congr 1
  rw [← Equiv.sum_comp (Equiv.addRight a)
    (fun x => ∑ h : Fin s → ZMod L, ∏ ω : Fin s → Bool, cpow ω (f (cvert x h ω)))]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun h _ => ?_
  refine Finset.prod_congr rfl fun ω _ => ?_
  simp [cvert_add]

theorem face_mul (k : ℕ) (P Q : ZMod L → ℂ) (x : ZMod L) (h : Fin k → ZMod L) :
    face k L (fun _ => fun y => P y * Q y) x h =
      face k L (fun _ => P) x h * face k L (fun _ => Q) x h := by
  unfold face
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun ω _ => cpow_mul _ _ _

theorem face_mul_conj (k : ℕ) (P Q : ZMod L → ℂ) (x : ZMod L) (h : Fin k → ZMod L) :
    face k L (fun _ => fun y => P y * (starRingEnd ℂ) (Q y)) x h =
      face k L (fun _ => P) x h * (starRingEnd ℂ) (face k L (fun _ => Q) x h) := by
  unfold face
  rw [map_prod, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun ω _ => by rw [cpow_mul, cpow_conj]

theorem norm_face_le (k : ℕ) (P : ZMod L → ℂ) (hP : ∀ y, ‖P y‖ ≤ 1) (x : ZMod L)
    (h : Fin k → ZMod L) : ‖face k L (fun _ => P) x h‖ ≤ 1 := by
  unfold face
  rw [norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun ω _ => by
    rw [norm_cpow]; exact hP _

/-- the label product at shift `W`. -/
noncomputable def lp {n : ℕ} (g : Fin n → ZMod L → ℂ) (d : Fin n → ℤ) (W : ZMod L) :
    ZMod L → ℂ :=
  fun y => ∏ i, g i (y + (d i : ZMod L) * W)

/-- the shift-averaged `k`-cube of the label product. -/
noncomputable def Vq [NeZero L] (k : ℕ) {n : ℕ} (g : Fin n → ZMod L → ℂ) (d : Fin n → ℤ) : ℂ :=
  (L : ℂ)⁻¹ * ∑ W : ZMod L, gcube k L (lp g d W)

/-- multipliers after removing label `0`. -/
def dstep {n : ℕ} (d : Fin (n + 1) → ℤ) : Fin n → ℤ := fun i => d i.succ - d 0

/-- functions after removing label `0`. -/
noncomputable def gstep {n : ℕ} (g : Fin (n + 1) → ZMod L → ℂ) (d : Fin (n + 1) → ℤ)
    (t : ZMod L) : Fin n → ZMod L → ℂ :=
  fun i => dif ((dstep d i : ZMod L) * t) (g i.succ)

theorem norm_lp_le {n : ℕ} (g : Fin n → ZMod L → ℂ) (hg : ∀ i y, ‖g i y‖ ≤ 1) (d : Fin n → ℤ)
    (W y : ZMod L) : ‖lp g d W y‖ ≤ 1 := by
  unfold lp
  rw [norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => hg _ _

theorem lp_translate {n : ℕ} (g : Fin (n + 1) → ZMod L → ℂ) (d : Fin (n + 1) → ℤ)
    (W : ZMod L) :
    (fun y => lp g d W (y + -((d 0 : ZMod L) * W))) =
      fun y => g 0 y * lp (fun i => g i.succ) (dstep d) W y := by
  funext y
  unfold lp dstep
  rw [Fin.prod_univ_succ]
  congr 1
  · congr 1; ring
  · refine Finset.prod_congr rfl fun i _ => ?_
    congr 1
    push_cast
    ring

theorem lp_gstep {n : ℕ} (g : Fin (n + 1) → ZMod L → ℂ) (d : Fin (n + 1) → ℤ) (t W : ZMod L) :
    lp (gstep g d t) (dstep d) W = fun y =>
      lp (fun i => g i.succ) (dstep d) W y *
        (starRingEnd ℂ) (lp (fun i => g i.succ) (dstep d) (W + t) y) := by
  funext y
  unfold lp gstep dif
  rw [map_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  congr 3
  ring

theorem gcube_eq_sum_face [NeZero L] (k : ℕ) (P : ZMod L → ℂ) :
    gcube k L P = ((L : ℂ) ^ (k + 1))⁻¹ * ∑ x : ZMod L, ∑ h : Fin k → ZMod L,
      face k L (fun _ => P) x h := rfl

theorem gcube_lp_eq [NeZero L] (k : ℕ) {n : ℕ} (g : Fin (n + 1) → ZMod L → ℂ)
    (d : Fin (n + 1) → ℤ) (W : ZMod L) :
    gcube k L (lp g d W) = ((L : ℂ) ^ (k + 1))⁻¹ * ∑ x : ZMod L, ∑ h : Fin k → ZMod L,
      face k L (fun _ => g 0) x h * face k L (fun _ => lp (fun i => g i.succ) (dstep d) W) x h := by
  rw [← gcube_translate' k (lp g d W) (-((d 0 : ZMod L) * W)), lp_translate, gcube_eq_sum_face]
  simp only [face_mul]

theorem Vq_re [NeZero L] (k : ℕ) {n : ℕ} (g : Fin n → ZMod L → ℂ) (d : Fin n → ℤ) :
    (Vq k g d).re = (L : ℝ)⁻¹ * ∑ W : ZMod L, (gcube k L (lp g d W)).re := by
  unfold Vq
  have : ((L : ℂ))⁻¹ = (((L : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [this, Complex.re_ofReal_mul, Complex.re_sum]

theorem Vq_re_nonneg [NeZero L] (k : ℕ) (hk : 1 ≤ k) {n : ℕ} (g : Fin n → ZMod L → ℂ)
    (d : Fin n → ℤ) : 0 ≤ (Vq k g d).re := by
  rw [Vq_re]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun W _ =>
    (gcube_real_nonneg k L hk _).2)

/-- **PROVED: the von Neumann step.** -/
theorem vn_step [NeZero L] (k : ℕ) {n : ℕ} (g : Fin (n + 1) → ZMod L → ℂ)
    (hg : ∀ i y, ‖g i y‖ ≤ 1) (d : Fin (n + 1) → ℤ) :
    ‖Vq k g d‖ ^ 2 ≤ (L : ℝ)⁻¹ * ∑ t : ZMod L, (Vq k (gstep g d t) (dstep d)).re := by
  have hLr : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  have hLc : (L : ℂ) ≠ 0 := by exact_mod_cast hLr.ne'
  set g' : Fin n → ZMod L → ℂ := fun i => g i.succ with hg'
  set B : ZMod L → ZMod L → (Fin k → ZMod L) → ℂ :=
    fun W x h => face k L (fun _ => lp g' (dstep d) W) x h with hB
  set A : ZMod L → (Fin k → ZMod L) → ℂ := fun x h => face k L (fun _ => g 0) x h with hA
  set N : ZMod L × (Fin k → ZMod L) → ℝ := fun p => ‖∑ W : ZMod L, B W p.1 p.2‖ with hN
  -- the shift sum as a single (x, h) sum
  have hS : ∑ W : ZMod L, gcube k L (lp g d W) = ((L : ℂ) ^ (k + 1))⁻¹ *
      ∑ x : ZMod L, ∑ h : Fin k → ZMod L, A x h * ∑ W : ZMod L, B W x h := by
    simp only [gcube_lp_eq]
    rw [← Finset.mul_sum]
    congr 1
    simp only [hA, hB, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
  -- triangle inequality
  have hT : ‖∑ W : ZMod L, gcube k L (lp g d W)‖ ≤ ((L : ℝ) ^ (k + 1))⁻¹ *
      ∑ p : ZMod L × (Fin k → ZMod L), N p := by
    rw [hS, norm_mul, norm_inv, norm_pow, Complex.norm_natCast, Fintype.sum_prod_type]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ =>
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun h _ => ?_))
    rw [norm_mul]
    calc ‖A x h‖ * ‖∑ W : ZMod L, B W x h‖ ≤ 1 * ‖∑ W : ZMod L, B W x h‖ :=
          mul_le_mul_of_nonneg_right (norm_face_le k _ (hg 0) x h) (norm_nonneg _)
      _ = N (x, h) := one_mul _
  -- Cauchy–Schwarz
  have hcard : ((Finset.univ : Finset (ZMod L × (Fin k → ZMod L))).card : ℝ) = (L : ℝ) ^ (k + 1) := by
    simp only [Finset.card_univ, Fintype.card_prod, ZMod.card, Fintype.card_fun,
      Fintype.card_fin]
    push_cast; ring
  have hCS := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (ZMod L × (Fin k → ZMod L))))
    (f := N)
  rw [hcard] at hCS
  -- expanding the square
  have hsq : ∀ p : ZMod L × (Fin k → ZMod L), N p ^ 2 = (∑ t : ZMod L, ∑ W : ZMod L,
      face k L (fun _ => lp (gstep g d t) (dstep d) W) p.1 p.2).re := by
    intro p
    have e1 : (N p : ℝ) ^ 2 = ((∑ W : ZMod L, B W p.1 p.2) *
        (starRingEnd ℂ) (∑ W : ZMod L, B W p.1 p.2)).re := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    rw [e1, map_sum, Finset.sum_mul_sum]
    congr 1
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun W _ => ?_
    rw [← Equiv.sum_comp (Equiv.addLeft W)]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [Equiv.coe_addLeft, hB]
    rw [lp_gstep, face_mul_conj]
  have hsum : ∑ p : ZMod L × (Fin k → ZMod L), N p ^ 2 =
      (L : ℝ) ^ (k + 1) * (L : ℝ) * ∑ t : ZMod L, (Vq k (gstep g d t) (dstep d)).re := by
    simp only [hsq, ← Complex.re_sum]
    have e2 : ∀ t : ZMod L, (Vq k (gstep g d t) (dstep d)) = (L : ℂ)⁻¹ * ((L : ℂ) ^ (k + 1))⁻¹ *
        ∑ W : ZMod L, ∑ x : ZMod L, ∑ h : Fin k → ZMod L,
          face k L (fun _ => lp (gstep g d t) (dstep d) W) x h := by
      intro t
      unfold Vq
      simp only [gcube_eq_sum_face, ← Finset.mul_sum, mul_assoc]
    have e3 : ∑ p : ZMod L × (Fin k → ZMod L), ∑ t : ZMod L, ∑ W : ZMod L,
        face k L (fun _ => lp (gstep g d t) (dstep d) W) p.1 p.2
        = ∑ t : ZMod L, ((L : ℂ) ^ (k + 1) * (L : ℂ)) * Vq k (gstep g d t) (dstep d) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [e2, Fintype.sum_prod_type]
      have hc : ((L : ℂ) ^ (k + 1) * (L : ℂ)) * ((L : ℂ)⁻¹ * ((L : ℂ) ^ (k + 1))⁻¹) = 1 := by
        field_simp
      rw [← mul_assoc, hc, one_mul]
      symm
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
    have e4 : ((L : ℂ) ^ (k + 1) * (L : ℂ)) = (((L : ℝ) ^ (k + 1) * (L : ℝ) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [e3, ← Finset.mul_sum, e4, Complex.re_ofReal_mul, Complex.re_sum]
  -- assemble
  have hV : ‖Vq k g d‖ = (L : ℝ)⁻¹ * ‖∑ W : ZMod L, gcube k L (lp g d W)‖ := by
    unfold Vq
    rw [norm_mul, norm_inv, Complex.norm_natCast]
  rw [hV]
  have hP : 0 ≤ ∑ p : ZMod L × (Fin k → ZMod L), N p :=
    Finset.sum_nonneg fun _ _ => norm_nonneg _
  calc ((L : ℝ)⁻¹ * ‖∑ W : ZMod L, gcube k L (lp g d W)‖) ^ 2
      ≤ ((L : ℝ)⁻¹ * (((L : ℝ) ^ (k + 1))⁻¹ * ∑ p : ZMod L × (Fin k → ZMod L), N p)) ^ 2 := by
        gcongr
    _ = (L : ℝ)⁻¹ ^ 2 * (((L : ℝ) ^ (k + 1))⁻¹) ^ 2 *
          (∑ p : ZMod L × (Fin k → ZMod L), N p) ^ 2 := by ring
    _ ≤ (L : ℝ)⁻¹ ^ 2 * (((L : ℝ) ^ (k + 1))⁻¹) ^ 2 *
          ((L : ℝ) ^ (k + 1) * ∑ p : ZMod L × (Fin k → ZMod L), N p ^ 2) :=
        mul_le_mul_of_nonneg_left hCS (by positivity)
    _ = (L : ℝ)⁻¹ * ∑ t : ZMod L, (Vq k (gstep g d t) (dstep d)).re := by
        rw [hsum]
        field_simp

theorem difs_insertNth {n : ℕ} (c : Fin (n + 1) → ℤ) (t : ZMod L) (t' : Fin n → ZMod L)
    (H : ZMod L → ℂ) :
    difs (fun j => (c j : ZMod L) * (Fin.insertNth 0 t t' : Fin (n + 1) → ZMod L) j) H =
      difs (fun j => (c j.succ : ZMod L) * t' j) (dif ((c 0 : ZMod L) * t) H) := by
  rw [difs_succ]
  congr 1 <;> (try funext j) <;> simp [Fin.tail, Fin.insertNth_zero']

/-- the claim of `vq_chain` at `n`. -/
def ChainAt [NeZero L] (k n : ℕ) : Prop := ∀ g : Fin (n + 1) → ZMod L → ℂ,
    (∀ i y, ‖g i y‖ ≤ 1) → ∀ d : Fin (n + 1) → ℤ,
    (Vq k g d).re ^ (2 ^ n) ≤ ((L : ℝ)⁻¹) ^ n * ∑ t : Fin n → ZMod L,
      (gcube k L (difs (fun j => ((d (Fin.last n) - d j.castSucc : ℤ) : ZMod L) * t j)
        (g (Fin.last n)))).re

theorem chainAt_zero [NeZero L] (k : ℕ) : ChainAt (L := L) k 0 := by
  intro g _ d
  have hLr : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  have hlp : ∀ W : ZMod L, gcube k L (lp g d W) = gcube k L (g 0) := by
    intro W
    have : lp g d W = fun y => g 0 (y + (d 0 : ZMod L) * W) := by
      funext y; unfold lp; rw [Fin.prod_univ_one]
    rw [this, gcube_translate']
  rw [Vq_re]
  simp only [hlp, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, pow_zero,
    pow_one, one_mul, Finset.univ_unique, Finset.sum_singleton]
  rw [difs_zero]
  have hl : (Fin.last 0 : Fin 1) = 0 := rfl
  rw [hl]
  have : (L : ℝ)⁻¹ * ((L : ℝ) * (gcube k L (g 0)).re) = (gcube k L (g 0)).re := by
    field_simp
  rw [this]

theorem chainAt_succ [NeZero L] (k : ℕ) (hk : 1 ≤ k) (n : ℕ) (IH : ChainAt (L := L) k n) :
    ChainAt (L := L) k (n + 1) := by
  intro g hg d
  have hLr : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  set X : ZMod L → ℝ := fun t => (Vq k (gstep g d t) (dstep d)).re with hXdef
  have hX0 : ∀ t, 0 ≤ X t := fun t => Vq_re_nonneg k hk _ _
  have hgs : ∀ t i y, ‖gstep g d t i y‖ ≤ 1 := fun t i y => norm_dif_le _ _ (hg _) y
  have hstep := vn_step k g hg d
  have hv0 := Vq_re_nonneg k hk g d
  have hv2 : (Vq k g d).re ^ 2 ≤ (L : ℝ)⁻¹ * ∑ t : ZMod L, X t :=
    (pow_le_pow_left₀ hv0 (Complex.re_le_norm _) 2).trans hstep
  -- Jensen over t
  have hw : ∑ _t : ZMod L, ((L : ℝ))⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_inv_cancel₀ hLr.ne']
  have hJ := Real.pow_arith_mean_le_arith_mean_pow (Finset.univ : Finset (ZMod L))
    (fun _ => ((L : ℝ))⁻¹) X (fun _ _ => by positivity) hw (fun t _ => hX0 t) (2 ^ n)
  have hIH : ∀ t : ZMod L, X t ^ (2 ^ n) ≤ ((L : ℝ)⁻¹) ^ n * ∑ t' : Fin n → ZMod L,
      (gcube k L (difs (fun j => ((dstep d (Fin.last n) - dstep d j.castSucc : ℤ) : ZMod L)
        * t' j) (gstep g d t (Fin.last n)))).re :=
    fun t => IH (gstep g d t) (hgs t) (dstep d)
  have e1 : (Vq k g d).re ^ (2 ^ (n + 1)) = ((Vq k g d).re ^ 2) ^ (2 ^ n) := by
    rw [← pow_mul, pow_succ, mul_comm]
  rw [e1]
  calc ((Vq k g d).re ^ 2) ^ (2 ^ n) ≤ ((L : ℝ)⁻¹ * ∑ t : ZMod L, X t) ^ (2 ^ n) :=
        pow_le_pow_left₀ (by positivity) hv2 _
    _ = (∑ t : ZMod L, (L : ℝ)⁻¹ * X t) ^ (2 ^ n) := by rw [Finset.mul_sum]
    _ ≤ ∑ t : ZMod L, (L : ℝ)⁻¹ * X t ^ (2 ^ n) := hJ
    _ ≤ ∑ t : ZMod L, (L : ℝ)⁻¹ * (((L : ℝ)⁻¹) ^ n * ∑ t' : Fin n → ZMod L,
          (gcube k L (difs (fun j => ((dstep d (Fin.last n) - dstep d j.castSucc : ℤ) : ZMod L)
            * t' j) (gstep g d t (Fin.last n)))).re) :=
        Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (hIH t) (by positivity)
    _ = ∑ t : ZMod L, (((L : ℝ)⁻¹) ^ n * (L : ℝ)⁻¹) * ∑ t' : Fin n → ZMod L,
          (gcube k L (difs (fun j => ((d (Fin.last (n + 1)) - d j.castSucc : ℤ) : ZMod L) *
            (Fin.insertNth 0 t t' : Fin (n + 1) → ZMod L) j) (g (Fin.last (n + 1))))).re := by
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [← mul_assoc, mul_comm ((L : ℝ)⁻¹) ((L : ℝ)⁻¹ ^ n)]
        refine congrArg (HMul.hMul _) (Finset.sum_congr rfl fun t' _ => ?_)
        have h1 : (fun j : Fin n => ((dstep d (Fin.last n) - dstep d j.castSucc : ℤ) : ZMod L)
            * t' j) = fun j => ((d (Fin.last (n + 1)) - d j.succ.castSucc : ℤ) : ZMod L) * t' j := by
          funext j
          unfold dstep
          rw [Fin.succ_last, Fin.succ_castSucc]
          congr 1
          push_cast; ring
        have h2 : gstep g d t (Fin.last n) =
            dif (((d (Fin.last (n + 1)) - d (Fin.castSucc 0) : ℤ) : ZMod L) * t)
              (g (Fin.last (n + 1))) := by
          unfold gstep dstep
          rw [Fin.succ_last, Fin.castSucc_zero]
        have := difs_insertNth (fun j => d (Fin.last (n + 1)) - d j.castSucc) t t'
          (g (Fin.last (n + 1)))
        try simp only at this
        rw [this, h1, h2]
    _ = ((L : ℝ)⁻¹) ^ (n + 1) * ∑ t : Fin (n + 1) → ZMod L,
          (gcube k L (difs (fun j => ((d (Fin.last (n + 1)) - d j.castSucc : ℤ) : ZMod L) * t j)
            (g (Fin.last (n + 1))))).re := by
        rw [sum_split 0, pow_succ, Finset.mul_sum]

/-- **PROVED: iterated von Neumann.** -/
theorem vq_chain [NeZero L] (k : ℕ) (hk : 1 ≤ k) (n : ℕ) : ChainAt (L := L) k n := by
  induction n with
  | zero => exact chainAt_zero k
  | succ n ih => exact chainAt_succ k hk n ih

/-- **PROVED: the label-product bound.** With pairwise distinct last multiplier,
`Re Vq(g, d)^{2^n} ≤ Π_j |d_n - d_j| · Re gcube_{k+n}(g_n)`. -/
theorem vq_bound [NeZero L] (k : ℕ) (hk : 1 ≤ k) (n : ℕ) (g : Fin (n + 1) → ZMod L → ℂ)
    (hg : ∀ i y, ‖g i y‖ ≤ 1) (d : Fin (n + 1) → ℤ)
    (hd : ∀ j : Fin n, d (Fin.last n) - d j.castSucc ≠ 0) :
    (Vq k g d).re ^ (2 ^ n) ≤ (∏ j : Fin n, ((d (Fin.last n) - d j.castSucc).natAbs : ℝ)) *
      (gcube (k + n) L (g (Fin.last n))).re := by
  have hLr : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  have h1 := vq_chain (L := L) k hk n g hg d
  have h2 := sum_pi_mul_le (L := L) n (fun j => d (Fin.last n) - d j.castSucc) hd
    (fun u => (gcube k L (difs u (g (Fin.last n)))).re)
    (fun u => (gcube_real_nonneg k L hk _).2)
  have h3 : ∑ u : Fin n → ZMod L, (gcube k L (difs u (g (Fin.last n)))).re
      = (L : ℝ) ^ n * (gcube (k + n) L (g (Fin.last n))).re := by
    rw [← Complex.re_sum, sum_gcube_difs]
    have : ((L : ℂ) ^ n) = (((L : ℝ) ^ n : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.re_ofReal_mul]
  calc (Vq k g d).re ^ (2 ^ n)
      ≤ ((L : ℝ)⁻¹) ^ n * ∑ t : Fin n → ZMod L,
        (gcube k L (difs (fun j => ((d (Fin.last n) - d j.castSucc : ℤ) : ZMod L) * t j)
          (g (Fin.last n)))).re := h1
    _ ≤ ((L : ℝ)⁻¹) ^ n * ((∏ j : Fin n, ((d (Fin.last n) - d j.castSucc).natAbs : ℝ)) *
          ∑ u : Fin n → ZMod L, (gcube k L (difs u (g (Fin.last n)))).re) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by
        rw [h3]
        have hc : ((L : ℝ)⁻¹) ^ n * (L : ℝ) ^ n = 1 := by
          rw [← mul_pow, inv_mul_cancel₀ hLr.ne', one_pow]
        linear_combination ((∏ j : Fin n, ((d (Fin.last n) - d j.castSucc).natAbs : ℝ)) *
          (gcube (k + n) L (g (Fin.last n))).re) * hc

end H4P.HL.UR.DC.IntMCQ.D6

#print axioms H4P.HL.UR.DC.IntMCQ.D6.vn_step
#print axioms H4P.HL.UR.DC.IntMCQ.D6.vq_chain
#print axioms H4P.HL.UR.DC.IntMCQ.D6.vq_bound
