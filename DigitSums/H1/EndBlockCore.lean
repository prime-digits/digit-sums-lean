import Mathlib
import DigitSums.H1.EndBlockTools

/-!
# End-block cylinders (Paper 1 v4.3, §`sec:endblock`) — digit Fourier core

Definitions for Lemma `lem:base-digits`:
* `dig b s x` — the base-`b` digit `ε_s(x)`;
* `DL b L z = b^{-L} ∑_{y<b^L} e(yz)` and `D_L(z) = ∏_{s<L} D_1(b^s z)` (`DL_eq_prod`);
* the per-segment bound `∑_{c<b^L} |D_L((c+w)/b^L + φ)| ≤ 3 + L log b` (`sum_norm_DL_le`);
* per-position cylinders `Vp`, the product formula `|V| = ∏_{free s} |D_1(b^s ϑ + θ_s)|`
  (`norm_Vp_eq`), block lists (`Blk`, `PCompat`) and the `L¹` bound `integral_Vp_le`.
-/

namespace DigitSums.H1.EndBlock
open scoped BigOperators
open Complex Real Finset MeasureTheory

/-- The base-`b` digit `ε_s(x)`. -/
def dig (b s x : ℕ) : ℕ := x / b ^ s % b

lemma sum_range_mul_split {M : Type*} [AddCommMonoid M] (f : ℕ → M) (a c : ℕ) :
    ∑ x ∈ range (a * c), f x = ∑ d ∈ range c, ∑ x ∈ range a, f (x + a * d) := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ]
    congr 1
    refine Finset.sum_congr rfl fun x _ => by rw [add_comm]

lemma dig_add_low {b m s x d : ℕ} (hb : 1 ≤ b) (hs : s < m) :
    dig b s (x + b ^ m * d) = dig b s x := by
  unfold dig
  have hbs : 0 < b ^ s := pow_pos hb s
  have : b ^ m * d = b ^ s * (b * (b ^ (m - s - 1) * d)) := by
    rw [← mul_assoc, ← mul_assoc, ← pow_succ, ← pow_add]
    congr 2; omega
  rw [this, Nat.add_mul_div_left _ _ hbs, Nat.add_mul_mod_self_left]

lemma dig_add_top {b m x d : ℕ} (hb : 1 ≤ b) (hx : x < b ^ m) (hd : d < b) :
    dig b m (x + b ^ m * d) = d := by
  unfold dig
  have hbm : 0 < b ^ m := pow_pos hb m
  rw [Nat.add_mul_div_left _ _ hbm, Nat.div_eq_of_lt hx, zero_add, Nat.mod_eq_of_lt hd]

/-- Digit factorization: `∑_{x<b^m} ∏_{s<m} h_s(ε_s(x)) = ∏_{s<m} ∑_{d<b} h_s(d)`. -/
lemma sum_prod_dig {M : Type*} [CommSemiring M] {b : ℕ} (hb : 1 ≤ b) (h : ℕ → ℕ → M) (m : ℕ) :
    ∑ x ∈ range (b ^ m), ∏ s ∈ range m, h s (dig b s x) =
      ∏ s ∈ range m, ∑ d ∈ range b, h s d := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, sum_range_mul_split, Finset.prod_range_succ, ← ih, Finset.sum_mul_sum,
      Finset.sum_comm]
    refine Finset.sum_congr rfl fun d hd => Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.mem_range] at hd hx
    rw [Finset.prod_range_succ, dig_add_top hb ‹_› ‹_›]
    congr 1
    exact Finset.prod_congr rfl fun s hs => by rw [dig_add_low hb (Finset.mem_range.1 hs)]

lemma mod_pow_eq_sum_dig (b x : ℕ) (m : ℕ) :
    x % b ^ m = ∑ s ∈ range m, dig b s x * b ^ s := by
  induction m with
  | zero => simp [Nat.mod_one]
  | succ m ih =>
    rw [Nat.mod_pow_succ, ih, Finset.sum_range_succ]; unfold dig; ring

lemma eq_sum_dig {b x m : ℕ} (hx : x < b ^ m) : x = ∑ s ∈ range m, dig b s x * b ^ s := by
  rw [← mod_pow_eq_sum_dig, Nat.mod_eq_of_lt hx]

lemma dig_eq_zero_of_ge {b s x m : ℕ} (hb : 1 ≤ b) (hx : x < b ^ m) (hs : m ≤ s) : dig b s x = 0 := by
  unfold dig
  have : x < b ^ s := lt_of_lt_of_le hx (Nat.pow_le_pow_right hb hs)
  rw [Nat.div_eq_of_lt this, Nat.zero_mod]

/-- `D_L(z) = b^{-L} ∑_{y<b^L} e(yz)`. -/
noncomputable def DL (b L : ℕ) (z : ℝ) : ℂ :=
  ((b : ℂ) ^ L)⁻¹ * ∑ y ∈ range (b ^ L), ee ((y : ℝ) * z)

lemma ee_sum (s : Finset ℕ) (f : ℕ → ℝ) : ee (∑ i ∈ s, f i) = ∏ i ∈ s, ee (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ee_zero]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, ee_add, ih]

/-- `D_L(z) = ∏_{s<L} D_1(b^s z)`. -/
lemma DL_eq_prod {b : ℕ} (hb : 1 ≤ b) (L : ℕ) (z : ℝ) :
    DL b L z = ∏ s ∈ range L, DL b 1 ((b : ℝ) ^ s * z) := by
  unfold DL
  simp only [pow_one]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, inv_pow]
  congr 1
  rw [← sum_prod_dig (M := ℂ) hb (fun s d => ee ((d : ℝ) * ((b : ℝ) ^ s * z))) L]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [← ee_sum]
  congr 1
  conv_lhs => rw [eq_sum_dig (Finset.mem_range.1 hy)]
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ => by ring

lemma ee_add_int (x : ℝ) (k : ℤ) : ee (x + k) = ee x := by rw [ee_add, ee_int, mul_one]

lemma DL_add_int (b L : ℕ) (z : ℝ) (k : ℤ) : DL b L (z + k) = DL b L z := by
  unfold DL; congr 1
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [mul_add, show ((y : ℝ) * (k : ℝ)) = ((y * k : ℤ) : ℝ) by push_cast; ring, ee_add_int]

lemma norm_ee (x : ℝ) : ‖ee x‖ = 1 := by
  unfold ee
  rw [show 2 * Real.pi * Complex.I * (x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

lemma norm_DL_le_one {b : ℕ} (hb : 1 ≤ b) (L : ℕ) (z : ℝ) : ‖DL b L z‖ ≤ 1 := by
  unfold DL
  have hB : (0 : ℝ) < (b : ℝ) ^ L := by positivity
  rw [norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
  calc ((b : ℝ) ^ L)⁻¹ * ‖∑ y ∈ range (b ^ L), ee ((y : ℝ) * z)‖
      ≤ ((b : ℝ) ^ L)⁻¹ * ∑ y ∈ range (b ^ L), ‖ee ((y : ℝ) * z)‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ = 1 := by simp [norm_ee]; field_simp

lemma continuous_ee : Continuous ee := by unfold ee; fun_prop

lemma continuous_DL (b L : ℕ) : Continuous (DL b L) := by
  unfold DL ee; fun_prop


lemma ee_natCast_mul (j : ℕ) (z : ℝ) : ee ((j : ℝ) * z) = ee z ^ j := by
  unfold ee
  rw [← Complex.exp_natCast_mul]; congr 1; push_cast; ring

lemma norm_ee_sub_one (x : ℝ) : ‖ee x - 1‖ = 2 * |Real.sin (Real.pi * x)| := by
  unfold ee
  have h := Complex.norm_exp_I_mul_ofReal_sub_one (2 * Real.pi * x)
  rw [show Complex.I * ((2 * Real.pi * x : ℝ) : ℂ) = 2 * Real.pi * Complex.I * (x : ℂ) by
    push_cast; ring] at h
  rw [h, Real.norm_eq_abs, abs_mul, abs_two, show 2 * Real.pi * x / 2 = Real.pi * x by ring]

/-- `|∑_{j<B} e(jz)| · |sin πz| ≤ 1`. -/
lemma norm_geom_ee_mul_sin_le (B : ℕ) (z : ℝ) :
    ‖∑ j ∈ range B, ee ((j : ℝ) * z)‖ * |Real.sin (Real.pi * z)| ≤ 1 := by
  have hg := geom_sum_mul (ee z) B
  simp_rw [ee_natCast_mul]
  have h1 : ‖(∑ i ∈ range B, ee z ^ i) * (ee z - 1)‖ = ‖ee z ^ B - 1‖ := by rw [hg]
  rw [norm_mul, norm_ee_sub_one, ← ee_natCast_mul, norm_ee_sub_one] at h1
  have h2 : |Real.sin (Real.pi * ((B : ℝ) * z))| ≤ 1 := Real.abs_sin_le_one _
  nlinarith [norm_nonneg (∑ i ∈ range B, ee z ^ i)]

/-- Jordan: `sin(π w) ≥ 2 min(w, 1-w)` on `[0,1]`. -/
lemma sin_pi_ge {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 1) :
    2 * min w (1 - w) ≤ Real.sin (Real.pi * w) := by
  rcases le_total w (1 / 2) with hw | hw
  · have := Real.mul_le_sin (x := Real.pi * w) (by positivity) (by nlinarith [Real.pi_pos])
    have hpi : 2 / Real.pi * (Real.pi * w) = 2 * w := by field_simp
    rw [hpi] at this
    exact le_trans (by have := min_le_left w (1 - w); linarith) this
  · have := Real.mul_le_sin (x := Real.pi * (1 - w)) (by nlinarith [Real.pi_pos])
      (by nlinarith [Real.pi_pos])
    have hpi : 2 / Real.pi * (Real.pi * (1 - w)) = 2 * (1 - w) := by field_simp
    rw [hpi, show Real.pi * (1 - w) = Real.pi - Real.pi * w by ring, Real.sin_pi_sub] at this
    exact le_trans (by have := min_le_right w (1 - w); linarith) this

/-- The weight `a(0)=1`, `a(c)=1/(2c)`. -/
noncomputable def aw (c : ℕ) : ℝ := if c = 0 then 1 else 1 / (2 * (c : ℝ))

lemma aw_nonneg (c : ℕ) : 0 ≤ aw c := by unfold aw; split_ifs <;> positivity

/-- Pointwise bound `‖D_L((c+y)/B)‖ ≤ a(c) + a(B-1-c)` for `0 ≤ y < 1`, `c < B = b^L`. -/
lemma norm_DL_pt {b L c : ℕ} (hb : 1 ≤ b) (hc : c < b ^ L) {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) :
    ‖DL b L (((c : ℝ) + y) / (b : ℝ) ^ L)‖ ≤ aw c + aw (b ^ L - 1 - c) := by
  set B : ℕ := b ^ L with hBdef
  have hBpos : (0 : ℝ) < (B : ℝ) := by rw [hBdef]; push_cast; positivity
  by_cases hend : c = 0 ∨ c = B - 1
  · have h1 := norm_DL_le_one hb L (((c : ℝ) + y) / (b : ℝ) ^ L)
    rcases hend with h | h
    · have : aw c = 1 := by simp [aw, h]
      linarith [aw_nonneg (B - 1 - c)]
    · have : aw (B - 1 - c) = 1 := by simp [aw, h]
      linarith [aw_nonneg c]
  push Not at hend
  have hc1 : 1 ≤ c := Nat.one_le_iff_ne_zero.2 hend.1
  have hc2 : c + 2 ≤ B := by omega
  set w : ℝ := ((c : ℝ) + y) / (b : ℝ) ^ L with hw
  have hBR : (b : ℝ) ^ L = (B : ℝ) := by rw [hBdef]; push_cast; rfl
  have hcR : (1 : ℝ) ≤ c := by exact_mod_cast hc1
  have hc2R : (c : ℝ) + 2 ≤ B := by exact_mod_cast hc2
  have hw0 : (c : ℝ) / B ≤ w := by rw [hw, hBR]; gcongr; linarith
  have hw1 : ((B : ℝ) - 1 - c) / B ≤ 1 - w := by
    rw [hw, hBR, le_sub_iff_add_le, ← add_div, div_le_one hBpos]; linarith
  have hwpos : 0 < w := lt_of_lt_of_le (by positivity) hw0
  have hwlt : w < 1 := by
    have : 0 < ((B : ℝ) - 1 - c) / B := div_pos (by linarith) hBpos
    linarith
  -- lower bound on sin
  have hsin := sin_pi_ge hwpos.le hwlt.le
  set μ : ℝ := min (c : ℝ) ((B : ℝ) - 1 - c) with hμ
  have hμpos : 1 ≤ μ := le_min hcR (by linarith)
  have hmin : μ / B ≤ min w (1 - w) := by
    rw [hμ]
    apply le_min
    · exact le_trans (div_le_div_of_nonneg_right (min_le_left _ _) hBpos.le) hw0
    · exact le_trans (div_le_div_of_nonneg_right (min_le_right _ _) hBpos.le) hw1
  have hsinpos : 0 < Real.sin (Real.pi * w) := by
    have : 0 < μ / B := div_pos (by linarith) hBpos
    linarith
  have hgeo := norm_geom_ee_mul_sin_le B w
  rw [abs_of_pos hsinpos] at hgeo
  have hnorm : ‖DL b L w‖ = (B : ℝ)⁻¹ * ‖∑ j ∈ range B, ee ((j : ℝ) * w)‖ := by
    unfold DL; rw [norm_mul, norm_inv, norm_pow, Complex.norm_natCast, hBR]
  -- ‖D‖ ≤ 1/(2 μ)
  have hD : ‖DL b L w‖ ≤ 1 / (2 * μ) := by
    rw [hnorm]
    have hS : ‖∑ j ∈ range B, ee ((j : ℝ) * w)‖ ≤ 1 / Real.sin (Real.pi * w) := by
      rw [le_div_iff₀ hsinpos]; exact hgeo
    have h2 : 2 * μ / B ≤ Real.sin (Real.pi * w) := by
      have := mul_le_mul_of_nonneg_left hmin (by norm_num : (0:ℝ) ≤ 2); rw [mul_div_assoc]; linarith
    calc (B : ℝ)⁻¹ * ‖∑ j ∈ range B, ee ((j : ℝ) * w)‖
        ≤ (B : ℝ)⁻¹ * (1 / Real.sin (Real.pi * w)) := by gcongr
      _ ≤ (B : ℝ)⁻¹ * (1 / (2 * μ / B)) := by
          gcongr
      _ = 1 / (2 * μ) := by field_simp
  -- compare with the weights
  have hac : aw c = 1 / (2 * (c : ℝ)) := by simp [aw, hend.1]
  have hBc : B - 1 - c ≠ 0 := by omega
  have hac' : aw (B - 1 - c) = 1 / (2 * ((B : ℝ) - 1 - c)) := by
    simp only [aw, hBc, if_false]
    congr 2
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  rw [hac, hac']
  rcases min_choice (c : ℝ) ((B : ℝ) - 1 - c) with h | h
  · rw [hμ, h] at hD
    have : 0 ≤ 1 / (2 * ((B : ℝ) - 1 - c)) := by
      apply div_nonneg zero_le_one; linarith
    linarith
  · rw [hμ, h] at hD
    have : 0 ≤ 1 / (2 * (c : ℝ)) := by positivity
    linarith

lemma sum_aw (B : ℕ) (hB : 1 ≤ B) :
    ∑ c ∈ range B, aw c = 1 + (harmonic (B - 1) : ℝ) / 2 := by
  obtain ⟨n, rfl⟩ : ∃ n, B = n + 1 := ⟨B - 1, by omega⟩
  rw [Finset.sum_range_succ', Nat.add_sub_cancel, harmonic]
  simp only [aw, Nat.succ_ne_zero, if_false, if_true]
  push_cast
  rw [Finset.sum_div, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ => by field_simp

/-- Sum over a full period of a `B`-periodic function on `ℤ` is shift invariant. -/
lemma sum_range_shift_periodic (F : ℤ → ℝ) (B : ℕ) (hF : ∀ x, F (x + B) = F x) (n : ℤ) :
    ∑ k ∈ range B, F (k + n) = ∑ k ∈ range B, F k := by
  have step : ∀ n : ℤ, ∑ k ∈ range B, F (k + (n + 1)) = ∑ k ∈ range B, F (k + n) := by
    intro n
    rcases Nat.eq_zero_or_pos B with hB | hB
    · simp [hB]
    obtain ⟨B', rfl⟩ : ∃ B', B = B' + 1 := ⟨B - 1, by omega⟩
    rw [Finset.sum_range_succ, Finset.sum_range_succ' (fun k => F (k + n))]
    have h1 : F (((B' : ℕ) : ℤ) + (n + 1)) = F ((0 : ℕ) + n) := by
      rw [← hF ((0 : ℕ) + n)]; congr 1; push_cast; ring
    rw [h1]; congr 1
    refine Finset.sum_congr rfl fun k _ => by congr 1; push_cast; ring
  induction n using Int.induction_on with
  | zero => simp
  | succ i ih => rw [step, ih]
  | pred i ih => rw [← ih, ← step]; congr 2; funext k; congr 1; ring

/-- **Per-segment sum**: for `L ≥ 1`, `b ≥ 2`, any `w, φ`:
`∑_{k<b^L} ‖D_L((k+w)/b^L + φ)‖ ≤ 3 + L log b`. -/
lemma sum_norm_DL_le {b L : ℕ} (hb : 2 ≤ b) (w φ : ℝ) :
    ∑ k ∈ range (b ^ L), ‖DL b L (((k : ℝ) + w) / (b : ℝ) ^ L + φ)‖ ≤ 3 + L * Real.log b := by
  have hb1 : 1 ≤ b := by omega
  set B : ℕ := b ^ L with hBdef
  have hB1 : 1 ≤ B := Nat.one_le_pow _ _ (by omega)
  have hBR : (b : ℝ) ^ L = (B : ℝ) := by rw [hBdef]; push_cast; rfl
  have hBpos : (0 : ℝ) < B := by exact_mod_cast hB1
  set t : ℝ := w + B * φ
  set y : ℝ := Int.fract t
  set F : ℤ → ℝ := fun c => ‖DL b L (((c : ℝ) + y) / B)‖ with hFdef
  have hF : ∀ x, F (x + B) = F x := by
    intro x
    simp only [hFdef]
    rw [show (((x + (B : ℤ) : ℤ) : ℝ) + y) / B = ((x : ℝ) + y) / B + ((1 : ℤ) : ℝ) by
      push_cast; field_simp; ring, DL_add_int]
  have hrw : ∀ k : ℕ, ‖DL b L (((k : ℝ) + w) / (b : ℝ) ^ L + φ)‖ = F ((k : ℤ) + ⌊t⌋) := by
    intro k
    simp only [hFdef]
    congr 2
    rw [hBR]
    have : t = ⌊t⌋ + y := (Int.floor_add_fract t).symm
    field_simp
    push_cast
    linarith
  simp_rw [hrw]
  rw [sum_range_shift_periodic F B hF ⌊t⌋]
  have hy0 : 0 ≤ y := Int.fract_nonneg t
  have hy1 : y < 1 := Int.fract_lt_one t
  calc ∑ k ∈ range B, F k ≤ ∑ c ∈ range B, (aw c + aw (B - 1 - c)) := by
        refine Finset.sum_le_sum fun c hc => ?_
        simp only [hFdef, Int.cast_natCast]
        rw [← hBR]
        exact norm_DL_pt hb1 (Finset.mem_range.1 hc) hy0 hy1
    _ = 2 + (harmonic (B - 1) : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.sum_range_reflect (fun c => aw c) B, sum_aw B hB1]
        ring
    _ ≤ 3 + L * Real.log b := by
        have h1 := harmonic_le_one_add_log (B - 1)
        have h2 : Real.log ((B - 1 : ℕ) : ℝ) ≤ Real.log B := by
          rcases Nat.eq_zero_or_pos (B - 1) with h | h
          · rw [h]; simp; exact Real.log_nonneg (by exact_mod_cast hB1)
          · exact Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast Nat.sub_le B 1)
        have h3 : Real.log (B : ℝ) = L * Real.log b := by rw [← hBR, Real.log_pow]
        linarith


/-! ## Block lists and the `L¹` bound -/

/-- A block of consecutive digit positions: one prescribed position, or a free segment of
length `L` with twist phase `φ` (the phase at its `k`-th position is `b^k φ`). -/
inductive Blk
  | pres : Blk
  | seg : ℕ → ℝ → Blk

/-- Number of positions of a block. -/
def Blk.len : Blk → ℕ
  | .pres => 1
  | .seg L _ => L

/-- Total number of positions of a block list. -/
def totLen : List Blk → ℕ
  | [] => 0
  | B :: bs => B.len + totLen bs

/-- The rescaled product `Q(w)`: `pres` contributes `1`, `seg L φ` at relative position `i`
contributes `|D_L(b^i w + φ)|`. -/
noncomputable def Qf (b : ℕ) : List Blk → ℝ → ℝ
  | [], _ => 1
  | .pres :: bs, w => Qf b bs ((b : ℝ) * w)
  | .seg L φ :: bs, w => ‖DL b L (w + φ)‖ * Qf b bs ((b : ℝ) ^ L * w)

/-- Weight of a block in the `L¹` bound. -/
noncomputable def wt (b : ℕ) : Blk → ℝ
  | .pres => 1
  | .seg L _ => (3 + L * Real.log b) / (b : ℝ) ^ L

lemma Qf_nonneg (b : ℕ) : ∀ (bs : List Blk) (w : ℝ), 0 ≤ Qf b bs w
  | [], _ => by simp [Qf]
  | .pres :: bs, w => by simp only [Qf]; exact Qf_nonneg b bs _
  | .seg L φ :: bs, w => by simp only [Qf]; exact mul_nonneg (norm_nonneg _) (Qf_nonneg b bs _)

lemma Qf_le_one {b : ℕ} (hb : 1 ≤ b) : ∀ (bs : List Blk) (w : ℝ), Qf b bs w ≤ 1
  | [], _ => by simp [Qf]
  | .pres :: bs, w => by simp only [Qf]; exact Qf_le_one hb bs _
  | .seg L φ :: bs, w => by
      simp only [Qf]
      exact mul_le_one₀ (norm_DL_le_one hb L _) (Qf_nonneg b bs _) (Qf_le_one hb bs _)

lemma Qf_continuous (b : ℕ) : ∀ bs : List Blk, Continuous (Qf b bs)
  | [] => by simp only [Qf]; exact continuous_const
  | .pres :: bs => by
      simp only [Qf]; exact (Qf_continuous b bs).comp (continuous_const.mul continuous_id)
  | .seg L φ :: bs => by
      simp only [Qf]
      exact ((continuous_DL b L).comp (continuous_id.add continuous_const)).norm.mul
        ((Qf_continuous b bs).comp (continuous_const.mul continuous_id))

lemma Qf_add_int (b : ℕ) : ∀ (bs : List Blk) (w : ℝ) (k : ℤ), Qf b bs (w + k) = Qf b bs w
  | [], _, _ => by simp [Qf]
  | .pres :: bs, w, k => by
      simp only [Qf]
      rw [mul_add, show (b : ℝ) * (k : ℝ) = ((b * k : ℤ) : ℝ) by push_cast; ring, Qf_add_int]
  | .seg L φ :: bs, w, k => by
      simp only [Qf]
      rw [show w + k + φ = (w + φ) + k by ring, DL_add_int, mul_add,
        show (b : ℝ) ^ L * (k : ℝ) = ((b ^ L * k : ℤ) : ℝ) by push_cast; ring, Qf_add_int]

/-- One block of the integral: if `F` is continuous, nonnegative, `1`-periodic and
`∑_{k<B} G((k+w)/B) ≤ C` for all `w`, then `∫_0^1 G(w) F(Bw) dw ≤ (C/B) ∫_0^1 F`. -/
lemma integral_block {G F : ℝ → ℝ} {B : ℕ} (hB : 1 ≤ B) (hG : Continuous G) (hF : Continuous F)
    (hFper : ∀ w : ℝ, ∀ k : ℤ, F (w + k) = F w) (hFnn : ∀ w, 0 ≤ F w) {C : ℝ}
    (hC : ∀ w : ℝ, ∑ k ∈ range B, G (((k : ℝ) + w) / B) ≤ C) :
    ∫ w in (0 : ℝ)..1, G w * F ((B : ℝ) * w) ≤ C / B * ∫ w in (0 : ℝ)..1, F w := by
  have hBpos : (0 : ℝ) < B := by exact_mod_cast hB
  set H : ℝ → ℝ := fun v => G (v / B) * F v with hH
  have hHc : Continuous H := (hG.comp (continuous_id.div_const _)).mul hF
  have h1 : ∫ w in (0 : ℝ)..1, G w * F ((B : ℝ) * w) = ∫ w in (0 : ℝ)..1, H ((B : ℝ) * w) := by
    refine intervalIntegral.integral_congr fun w _ => ?_
    simp only [hH]; rw [mul_div_cancel_left₀ _ hBpos.ne']
  rw [h1, intervalIntegral.integral_comp_mul_left _ hBpos.ne', mul_zero, mul_one, smul_eq_mul]
  have h2 : ∫ v in (0 : ℝ)..(B : ℝ), H v =
      ∑ k ∈ range B, ∫ v in ((k : ℕ) : ℝ)..(((k + 1 : ℕ)) : ℝ), H v := by
    rw [intervalIntegral.sum_integral_adjacent_intervals (a := fun k : ℕ => (k : ℝ))
      (fun k _ => hHc.intervalIntegrable _ _)]
    simp
  have h3 : ∀ k : ℕ, ∫ v in ((k : ℕ) : ℝ)..(((k + 1 : ℕ)) : ℝ), H v =
      ∫ v in (0 : ℝ)..1, G (((k : ℝ) + v) / B) * F v := by
    intro k
    have := intervalIntegral.integral_comp_add_right H (a := 0) (b := 1) (k : ℝ)
    simp only [zero_add] at this
    rw [Nat.cast_succ, add_comm (k : ℝ) 1, ← this]
    refine intervalIntegral.integral_congr fun v _ => ?_
    simp only [hH]
    rw [add_comm v]
    congr 1
    have := hFper v k
    rw [Int.cast_natCast] at this
    rw [add_comm]; exact this
  rw [h2]
  simp_rw [h3]
  rw [← intervalIntegral.integral_finsetSum
    (f := fun (k : ℕ) (v : ℝ) => G (((k : ℝ) + v) / B) * F v)
    (fun k _ => ((hG.comp ((continuous_const.add continuous_id).div_const _)).mul
      hF).intervalIntegrable _ _)]
  have h4 : ∫ v in (0 : ℝ)..1, ∑ k ∈ range B, G (((k : ℝ) + v) / B) * F v ≤
      ∫ v in (0 : ℝ)..1, C * F v := by
    refine intervalIntegral.integral_mono_on zero_le_one ?_ ?_ fun v _ => ?_
    · exact (continuous_finsetSum _ fun k _ =>
        (hG.comp ((continuous_const.add continuous_id).div_const _)).mul hF).intervalIntegrable _ _
    · exact (continuous_const.mul hF).intervalIntegrable _ _
    · rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (hC v) (hFnn v)
  rw [intervalIntegral.integral_const_mul] at h4
  calc (B : ℝ)⁻¹ * ∫ v in (0 : ℝ)..1, ∑ k ∈ range B, G (((k : ℝ) + v) / B) * F v
      ≤ (B : ℝ)⁻¹ * (C * ∫ v in (0 : ℝ)..1, F v) :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = C / B * ∫ w in (0 : ℝ)..1, F w := by ring

/-- **`L¹` bound for a block list**: `∫_0^1 Q ≤ ∏ wt`. -/
lemma integral_Qf_le {b : ℕ} (hb : 2 ≤ b) :
    ∀ bs : List Blk, ∫ w in (0 : ℝ)..1, Qf b bs w ≤ (bs.map (wt b)).prod
  | [] => by simp [Qf]
  | .pres :: bs => by
      have hb1 : 1 ≤ b := by omega
      simp only [Qf, List.map_cons, List.prod_cons, wt, one_mul]
      have := integral_block (G := fun _ => (1 : ℝ)) (F := Qf b bs) (B := b) hb1
        continuous_const (Qf_continuous b bs) (Qf_add_int b bs) (Qf_nonneg b bs) (C := b)
        (fun w => by simp)
      have hbpos : (0 : ℝ) < b := by exact_mod_cast hb1
      simp only [one_mul] at this
      rw [div_self hbpos.ne', one_mul] at this
      exact le_trans this (integral_Qf_le hb bs)
  | .seg L φ :: bs => by
      have hb1 : 1 ≤ b := by omega
      simp only [Qf, List.map_cons, List.prod_cons, wt]
      have hB : 1 ≤ b ^ L := Nat.one_le_pow _ _ (by omega)
      have := integral_block (G := fun w => ‖DL b L (w + φ)‖) (F := Qf b bs) (B := b ^ L) hB
        ((continuous_DL b L).comp (continuous_id.add continuous_const)).norm
        (Qf_continuous b bs) (Qf_add_int b bs) (Qf_nonneg b bs) (C := 3 + L * Real.log b)
        (fun w => by
          have := sum_norm_DL_le (L := L) hb w φ
          simpa using this)
      push_cast at this
      have hpos : 0 ≤ (3 + L * Real.log b) / (b : ℝ) ^ L := by
        have : 0 ≤ Real.log b := Real.log_nonneg (by exact_mod_cast hb1)
        positivity
      exact le_trans this (mul_le_mul_of_nonneg_left (integral_Qf_le hb bs) hpos)


/-! ## Per-position cylinders and the product formula -/

/-- `x` satisfies the digit prescriptions `ε_s(x) = dv s` for `s ∈ Z`. -/
def inZ (b : ℕ) (Z : Finset ℕ) (dv : ℕ → ℕ) (x : ℕ) : Prop := ∀ s ∈ Z, dig b s x = dv s

instance (b : ℕ) (Z : Finset ℕ) (dv : ℕ → ℕ) : DecidablePred (inZ b Z dv) :=
  fun x => by unfold inZ; infer_instance

/-- `#Z`: number of `x < b^m` satisfying the prescriptions. -/
def cardZ (b m : ℕ) (Z : Finset ℕ) (dv : ℕ → ℕ) : ℕ :=
  ((range (b ^ m)).filter (inZ b Z dv)).card

/-- Per-position twisted cylinder transform:
`V(ϑ) = (#Z)⁻¹ ∑_{x<b^m} 1_Z(x) e(∑_{s<m} ε_s(x) θ_s) e(xϑ)`. -/
noncomputable def Vp (b m : ℕ) (Z : Finset ℕ) (dv : ℕ → ℕ) (θ : ℕ → ℝ) (ϑ : ℝ) : ℂ :=
  ((cardZ b m Z dv : ℂ))⁻¹ * ∑ x ∈ range (b ^ m),
    (if inZ b Z dv x then ee (∑ s ∈ range m, (dig b s x : ℝ) * θ s) else 0) * ee ((x : ℝ) * ϑ)

/-- The free-position product `∏_{s∈[a,c), s∉Z} |D_1(b^s ϑ + θ_s)|`. -/
noncomputable def Pfree (b : ℕ) (Z : Finset ℕ) (θ : ℕ → ℝ) (ϑ : ℝ) (a c : ℕ) : ℝ :=
  ∏ s ∈ Ico a c, (if s ∈ Z then 1 else ‖DL b 1 ((b : ℝ) ^ s * ϑ + θ s)‖)

lemma Pfree_nonneg (b : ℕ) (Z : Finset ℕ) (θ : ℕ → ℝ) (ϑ : ℝ) (a c : ℕ) :
    0 ≤ Pfree b Z θ ϑ a c :=
  Finset.prod_nonneg fun s _ => by split_ifs <;> positivity

lemma prod_ind_eq {b m : ℕ} {Z : Finset ℕ} (hZ : Z ⊆ range m) (dv : ℕ → ℕ) (x : ℕ)
    {M : Type*} [CommMonoidWithZero M] [Nontrivial M] :
    ∏ s ∈ range m, (if s ∈ Z then (if dig b s x = dv s then (1 : M) else 0) else 1) =
      if inZ b Z dv x then 1 else 0 := by
  have : ∀ s ∈ range m, (if s ∈ Z then (if dig b s x = dv s then (1 : M) else 0) else 1) =
      if (s ∈ Z → dig b s x = dv s) then 1 else 0 := by
    intro s _; by_cases h : s ∈ Z <;> simp [h]
  rw [Finset.prod_congr rfl this, Finset.prod_boole]
  congr 1
  apply propext
  constructor
  · intro H s hs; exact H s (hZ hs) hs
  · intro H s _ hs; exact H s hs

lemma cardZ_eq {b m : ℕ} (hb : 1 ≤ b) {Z : Finset ℕ} (hZ : Z ⊆ range m) {dv : ℕ → ℕ}
    (hdv : ∀ s ∈ Z, dv s < b) :
    (cardZ b m Z dv : ℝ) = (b : ℝ) ^ ((range m).filter (· ∉ Z)).card := by
  unfold cardZ
  rw [Finset.card_filter, Nat.cast_sum]
  have h1 : ∀ x ∈ range (b ^ m), ((if inZ b Z dv x then 1 else 0 : ℕ) : ℝ) =
      ∏ s ∈ range m, (if s ∈ Z then (if dig b s x = dv s then (1 : ℝ) else 0) else 1) := by
    intro x _; rw [prod_ind_eq hZ]; split_ifs <;> simp
  rw [Finset.sum_congr rfl h1,
    sum_prod_dig (M := ℝ) hb (fun s d => if s ∈ Z then (if d = dv s then (1 : ℝ) else 0) else 1) m,
    ← Finset.prod_filter_mul_prod_filter_not (range m) (· ∈ Z)]
  have h2 : ∏ s ∈ (range m).filter (· ∈ Z),
      ∑ d ∈ range b, (if s ∈ Z then (if d = dv s then (1 : ℝ) else 0) else 1) = 1 := by
    refine Finset.prod_eq_one fun s hs => ?_
    have hsZ : s ∈ Z := (Finset.mem_filter.1 hs).2
    simp only [hsZ, if_true]
    rw [Finset.sum_ite_eq' (range b) (dv s)]
    simp [hdv s hsZ]
  have h3 : ∏ s ∈ (range m).filter (· ∉ Z),
      ∑ d ∈ range b, (if s ∈ Z then (if d = dv s then (1 : ℝ) else 0) else 1) =
      (b : ℝ) ^ ((range m).filter (· ∉ Z)).card := by
    rw [← Finset.prod_const]
    refine Finset.prod_congr rfl fun s hs => ?_
    have hsZ : s ∉ Z := (Finset.mem_filter.1 hs).2
    simp [hsZ]
  rw [h2, h3, one_mul]

lemma sum_free_eq {b : ℕ} (z : ℝ) :
    ∑ d ∈ range b, ee ((d : ℝ) * z) = (b : ℂ) * DL b 1 z := by
  unfold DL
  rcases Nat.eq_zero_or_pos b with hb | hb
  · simp [hb]
  · rw [pow_one, pow_one, ← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast hb.ne'), one_mul]

/-- **Product formula**: `|V(ϑ)| = ∏_{s<m, s∉Z} |D_1(b^s ϑ + θ_s)|`. -/
theorem norm_Vp_eq {b m : ℕ} (hb : 1 ≤ b) {Z : Finset ℕ} (hZ : Z ⊆ range m) {dv : ℕ → ℕ}
    (hdv : ∀ s ∈ Z, dv s < b) (θ : ℕ → ℝ) (ϑ : ℝ) :
    ‖Vp b m Z dv θ ϑ‖ = Pfree b Z θ ϑ 0 m := by
  set h : ℕ → ℕ → ℂ := fun s d =>
    (if s ∈ Z then (if d = dv s then (1 : ℂ) else 0) else 1) *
      ee ((d : ℝ) * ((b : ℝ) ^ s * ϑ + θ s)) with hh
  have hterm : ∀ x ∈ range (b ^ m),
      (if inZ b Z dv x then ee (∑ s ∈ range m, (dig b s x : ℝ) * θ s) else 0) * ee ((x : ℝ) * ϑ) =
        ∏ s ∈ range m, h s (dig b s x) := by
    intro x hx
    simp only [hh]
    rw [Finset.prod_mul_distrib, prod_ind_eq hZ, ← ee_sum]
    have hxsum : (x : ℝ) = ∑ s ∈ range m, (dig b s x : ℝ) * (b : ℝ) ^ s := by
      conv_lhs => rw [eq_sum_dig (Finset.mem_range.1 hx)]
      push_cast; rfl
    have : ∑ s ∈ range m, (dig b s x : ℝ) * ((b : ℝ) ^ s * ϑ + θ s) =
        (∑ s ∈ range m, (dig b s x : ℝ) * θ s) + (x : ℝ) * ϑ := by
      rw [hxsum, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ => by ring
    rw [this, ee_add]
    split_ifs <;> simp
  unfold Vp
  rw [Finset.sum_congr rfl hterm, sum_prod_dig (M := ℂ) hb h m, norm_mul, norm_prod,
    norm_inv, Complex.norm_natCast, cardZ_eq hb hZ hdv,
    ← Finset.prod_filter_mul_prod_filter_not (range m) (· ∈ Z)]
  have h2 : ∏ s ∈ (range m).filter (· ∈ Z), ‖∑ d ∈ range b, h s d‖ = 1 := by
    refine Finset.prod_eq_one fun s hs => ?_
    have hsZ : s ∈ Z := (Finset.mem_filter.1 hs).2
    simp only [hh, hsZ, if_true, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq' (range b) (dv s)]
    simp [hdv s hsZ, norm_ee]
  have h3 : ∏ s ∈ (range m).filter (· ∉ Z), ‖∑ d ∈ range b, h s d‖ =
      (b : ℝ) ^ ((range m).filter (· ∉ Z)).card *
        ∏ s ∈ (range m).filter (· ∉ Z), ‖DL b 1 ((b : ℝ) ^ s * ϑ + θ s)‖ := by
    rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun s hs => ?_
    have hsZ : s ∉ Z := (Finset.mem_filter.1 hs).2
    simp only [hh, hsZ, if_false, one_mul]
    rw [sum_free_eq, norm_mul, Complex.norm_natCast]
  rw [h2, h3, one_mul, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  unfold Pfree
  rw [Nat.Ico_zero_eq_range, Finset.prod_ite, Finset.prod_const_one, one_mul]


/-! ## Compatible block lists -/

/-- A block list starting at position `i` is compatible with prescribed set `Z` and phases `θ`:
each `pres` block sits on a prescribed position; each `seg L φ` block is a run of `L ≥ 1` free
positions on which `θ_{i+k} = b^k φ`. -/
def PCompat (b : ℕ) (Z : Finset ℕ) (θ : ℕ → ℝ) : ℕ → List Blk → Prop
  | _, [] => True
  | i, .pres :: bs => i ∈ Z ∧ PCompat b Z θ (i + 1) bs
  | i, .seg L φ :: bs =>
      1 ≤ L ∧ (∀ k < L, i + k ∉ Z ∧ θ (i + k) = (b : ℝ) ^ k * φ) ∧ PCompat b Z θ (i + L) bs

/-- Number of `pres` blocks. -/
def npres : List Blk → ℕ
  | [] => 0
  | .pres :: bs => npres bs + 1
  | .seg _ _ :: bs => npres bs

/-- Segment factor `3 + |J| log b` (and `1` for a prescribed position). -/
noncomputable def segW (b : ℕ) : Blk → ℝ
  | .pres => 1
  | .seg L _ => 3 + L * Real.log b

lemma Pfree_eq_Qf {b : ℕ} (hb : 1 ≤ b) (Z : Finset ℕ) (θ : ℕ → ℝ) (ϑ : ℝ) :
    ∀ (bs : List Blk) (i : ℕ), PCompat b Z θ i bs →
      Pfree b Z θ ϑ i (i + totLen bs) = Qf b bs ((b : ℝ) ^ i * ϑ)
  | [], i, _ => by simp [Pfree, totLen, Qf]
  | .pres :: bs, i, h => by
      obtain ⟨hi, hrest⟩ := h
      have ih := Pfree_eq_Qf hb Z θ ϑ bs (i + 1) hrest
      simp only [totLen, Blk.len, Qf] at ih ⊢
      unfold Pfree at ih ⊢
      rw [← Finset.prod_Ico_consecutive _ (Nat.le_succ i) (by omega), Nat.Ico_succ_singleton,
        Finset.prod_singleton, if_pos hi, one_mul, show i + (1 + totLen bs) = i + 1 + totLen bs by
          ring, ih, pow_succ]
      ring_nf
  | .seg L φ :: bs, i, h => by
      obtain ⟨hL, hseg, hrest⟩ := h
      have ih := Pfree_eq_Qf hb Z θ ϑ bs (i + L) hrest
      simp only [totLen, Blk.len, Qf] at ih ⊢
      unfold Pfree at ih ⊢
      rw [← Finset.prod_Ico_consecutive _ (Nat.le_add_right i L) (by omega),
        show i + (L + totLen bs) = i + L + totLen bs by ring, ih, pow_add]
      congr 1
      · rw [Finset.prod_Ico_eq_prod_range, Nat.add_sub_cancel_left, DL_eq_prod hb]
        rw [norm_prod]
        refine Finset.prod_congr rfl fun k hk => ?_
        obtain ⟨hkZ, hkθ⟩ := hseg k (Finset.mem_range.1 hk)
        rw [if_neg hkZ, hkθ, pow_add]
        congr 2; ring
      · ring_nf

lemma card_Z_eq_npres (b : ℕ) (Z : Finset ℕ) (θ : ℕ → ℝ) :
    ∀ (bs : List Blk) (i : ℕ), PCompat b Z θ i bs →
      ((Ico i (i + totLen bs)).filter (· ∈ Z)).card = npres bs
  | [], i, _ => by simp [totLen, npres]
  | .pres :: bs, i, h => by
      obtain ⟨hi, hrest⟩ := h
      have ih := card_Z_eq_npres b Z θ bs (i + 1) hrest
      simp only [totLen, Blk.len, npres] at ih ⊢
      rw [← Finset.Ico_union_Ico_eq_Ico (Nat.le_succ i) (by omega : i + 1 ≤ i + (1 + totLen bs)),
        Finset.filter_union, Finset.card_union_of_disjoint
          (Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive _ _ _)),
        Nat.Ico_succ_singleton, show i + (1 + totLen bs) = i + 1 + totLen bs by ring, ih]
      rw [Finset.filter_singleton, if_pos hi, Finset.card_singleton]; ring
  | .seg L φ :: bs, i, h => by
      obtain ⟨hL, hseg, hrest⟩ := h
      have ih := card_Z_eq_npres b Z θ bs (i + L) hrest
      simp only [totLen, Blk.len, npres] at ih ⊢
      rw [← Finset.Ico_union_Ico_eq_Ico (Nat.le_add_right i L) (by omega : i + L ≤ i + (L + totLen bs)),
        Finset.filter_union, Finset.card_union_of_disjoint
          (Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive _ _ _)),
        show i + (L + totLen bs) = i + L + totLen bs by ring, ih]
      have : (Ico i (i + L)).filter (· ∈ Z) = ∅ := by
        refine Finset.filter_eq_empty_iff.2 fun s hs => ?_
        obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hs
        have := (hseg (s - i) (by omega)).1
        rwa [show i + (s - i) = s by omega] at this
      rw [this, Finset.card_empty, zero_add]

lemma prod_wt_eq {b : ℕ} (hb : 1 ≤ b) :
    ∀ bs : List Blk, (bs.map (wt b)).prod =
      (b : ℝ) ^ npres bs / (b : ℝ) ^ totLen bs * (bs.map (segW b)).prod
  | [] => by simp [npres, totLen]
  | .pres :: bs => by
      have hbpos : (0 : ℝ) < b := by exact_mod_cast hb
      simp only [List.map_cons, List.prod_cons, wt, segW, npres, totLen, Blk.len,
        prod_wt_eq hb bs]
      rw [pow_succ, pow_add]; field_simp
  | .seg L φ :: bs => by
      have hbpos : (0 : ℝ) < b := by exact_mod_cast hb
      simp only [List.map_cons, List.prod_cons, wt, segW, npres, totLen, Blk.len,
        prod_wt_eq hb bs]
      rw [pow_add]; field_simp

/-- **Lemma `lem:base-digits`(i), per-position form.** -/
theorem integral_Vp_le {b m : ℕ} (hb : 2 ≤ b) {Z : Finset ℕ} (hZ : Z ⊆ range m) {dv : ℕ → ℕ}
    (hdv : ∀ s ∈ Z, dv s < b) (θ : ℕ → ℝ) (bs : List Blk) (hbs : PCompat b Z θ 0 bs)
    (hlen : totLen bs = m) :
    ∫ ϑ in (0 : ℝ)..1, ‖Vp b m Z dv θ ϑ‖ ≤
      (b : ℝ) ^ Z.card / (b : ℝ) ^ m * (bs.map (segW b)).prod := by
  have hb1 : 1 ≤ b := by omega
  have hpt : ∀ ϑ, ‖Vp b m Z dv θ ϑ‖ = Qf b bs ϑ := by
    intro ϑ
    rw [norm_Vp_eq hb1 hZ hdv, ← hlen]
    have := Pfree_eq_Qf hb1 Z θ ϑ bs 0 hbs
    simpa using this
  simp_rw [hpt]
  have hcard : Z.card = npres bs := by
    have := card_Z_eq_npres b Z θ bs 0 hbs
    rw [zero_add, hlen, Nat.Ico_zero_eq_range] at this
    rw [← this, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hZ]
  rw [hcard, ← hlen, ← prod_wt_eq hb1]
  exact integral_Qf_le hb bs

end DigitSums.H1.EndBlock
