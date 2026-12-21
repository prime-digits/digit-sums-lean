import Mathlib

open Real

namespace DigitSums.H1.Q13246

noncomputable section

def gg (w : ℝ) : ℝ := Real.log (w ^ 2) / w ^ 2
def GG (x : ℝ) : ℝ := (Real.log (x ^ 2) + 2) / x

lemma log_le_div_e {t : ℝ} (ht : 0 < t) : Real.log t ≤ t / Real.exp 1 := by
  have h := Real.log_le_sub_one_of_pos (div_pos ht (Real.exp_pos 1))
  rw [Real.log_div ht.ne' (Real.exp_pos 1).ne', Real.log_exp] at h
  linarith

lemma e_gt : (2.718 : ℝ) < Real.exp 1 := by
  have := Real.exp_one_gt_d9; linarith

lemma gg_le {w : ℝ} (hw : w ≠ 0) : gg w ≤ 0.368 := by
  have hp : 0 < w ^ 2 := by positivity
  unfold gg
  rw [div_le_iff₀ hp]
  have h := log_le_div_e hp
  have : w ^ 2 / Real.exp 1 ≤ 0.368 * w ^ 2 := by
    rw [div_le_iff₀ (Real.exp_pos 1)]
    nlinarith [e_gt]
  linarith

lemma gg_form {w : ℝ} : gg w = 2 * Real.log |w| / w ^ 2 := by
  unfold gg
  rw [← sq_abs w, Real.log_pow, sq_abs]; norm_num

lemma gg_form_pos {w : ℝ} (hw : 0 < w) : gg w = 2 * Real.log w / w ^ 2 := by
  rw [gg_form, abs_of_pos hw]

lemma gg_neg (w : ℝ) : gg (-w) = gg w := by simp [gg]

lemma gg_nonneg {w : ℝ} (hw : 1 ≤ w) : 0 ≤ gg w := by
  unfold gg
  apply div_nonneg _ (by positivity)
  apply Real.log_nonneg; nlinarith

lemma gg_nonpos {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 1) : gg w ≤ 0 := by
  unfold gg
  apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
  apply Real.log_nonpos (by positivity); nlinarith

lemma GG_form {x : ℝ} (hx : 0 < x) : GG x = (2 * Real.log x + 2) / x := by
  unfold GG; rw [Real.log_pow]; norm_num

lemma GG_le {x : ℝ} (hx : 0 < x) : GG x ≤ 2 / 2.718 + 2 / x := by
  rw [GG_form hx]
  have h := log_le_div_e hx
  have h2 : Real.log x ≤ x / 2.718 := by
    refine h.trans ?_
    exact div_le_div_of_nonneg_left hx.le (by norm_num) e_gt.le
  rw [div_le_iff₀ hx]
  have : (2 / 2.718 + 2 / x) * x = 2 * x / 2.718 + 2 := by field_simp
  rw [this]
  have : 2 * x / 2.718 = 2 * (x / 2.718) := by ring
  linarith

lemma gg_anti {x y : ℝ} (hx : 2 ≤ x) (hxy : x ≤ y) : gg y ≤ gg x := by
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  rw [gg_form_pos hx0, gg_form_pos hy0, div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : Real.log y ≤ Real.log x + (y / x - 1) := by
    have := Real.log_le_sub_one_of_pos (div_pos hy0 hx0)
    rw [Real.log_div hy0.ne' hx0.ne'] at this; linarith
  have hl : 1 / 2 ≤ Real.log x := by
    have := Real.log_two_gt_d9
    have := Real.log_le_log (by norm_num) hx
    linarith
  have h2 : Real.log y * x ^ 2 ≤ Real.log x * x ^ 2 + x * (y - x) := by
    have : (y / x - 1) * x ^ 2 = x * (y - x) := by field_simp
    nlinarith [sq_nonneg x]
  have h4 : x ≤ Real.log x * (y + x) := by nlinarith
  have h3 : x * (y - x) ≤ Real.log x * (y ^ 2 - x ^ 2) := by
    have e : Real.log x * (y ^ 2 - x ^ 2) = (y - x) * (Real.log x * (y + x)) := by ring
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left h4 (sub_nonneg.2 hxy)]
  nlinarith

lemma gg_step {b : ℝ} (hb : 4 ≤ b) : gg b ≤ GG (b - 1) - GG b := by
  have hb0 : 0 < b := by linarith
  have hb1 : 0 < b - 1 := by linarith
  rw [gg_form_pos hb0, GG_form hb0, GG_form hb1]
  set L := Real.log b with hL
  set l := Real.log (b - 1) with hl
  have h1 : L ≤ l + 1 / (b - 1) := by
    have := Real.log_le_sub_one_of_pos (div_pos hb0 hb1)
    rw [Real.log_div hb0.ne' hb1.ne'] at this
    have e : b / (b - 1) - 1 = 1 / (b - 1) := by field_simp; ring
    linarith
  have hL4 : 1.386 ≤ L := by
    have h2 := Real.log_two_gt_d9
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    have := Real.log_le_log (by norm_num) hb
    linarith
  have key : b ≤ L * (b - 1) := by nlinarith
  have h5 : (2 * l + 2) / (b - 1) ≥ (2 * L + 2) / (b - 1) - 2 / (b - 1) ^ 2 := by
    have : (2 * l + 2) / (b - 1) - ((2 * L + 2) / (b - 1) - 2 / (b - 1) ^ 2)
        = 2 * (l + 1 / (b - 1) - L) / (b - 1) := by field_simp; ring
    have h6 : 0 ≤ 2 * (l + 1 / (b - 1) - L) / (b - 1) := by
      apply div_nonneg _ hb1.le; linarith
    linarith
  have h7 : (2 * L + 2) / (b - 1) - 2 / (b - 1) ^ 2 - (2 * L + 2) / b - 2 * L / b ^ 2
      = 2 * (L * (b - 1) - b) / (b ^ 2 * (b - 1) ^ 2) := by
    field_simp; ring
  have h8 : 0 ≤ 2 * (L * (b - 1) - b) / (b ^ 2 * (b - 1) ^ 2) := by
    apply div_nonneg _ (by positivity); linarith
  linarith

lemma tel (t H : ℕ → ℝ) (m : ℕ) (hH : ∀ n, 0 ≤ H n) (ht0 : ∀ n, 0 ≤ t (n + m))
    (hle : ∀ n, t (n + m) ≤ H n - H (n + 1)) :
    Summable t ∧ ∑' n, t n ≤ ∑ i ∈ Finset.range m, t i + H 0 := by
  have hpart : ∀ n, ∑ i ∈ Finset.range n, t (i + m) ≤ H 0 := by
    intro n
    calc _ ≤ ∑ i ∈ Finset.range n, (H i - H (i + 1)) :=
          Finset.sum_le_sum (fun i _ => hle i)
      _ = H 0 - H n := Finset.sum_range_sub' H n
      _ ≤ H 0 := by linarith [hH n]
  have hs : Summable (fun n => t (n + m)) := summable_of_sum_range_le ht0 hpart
  have hs' : Summable t := (summable_nat_add_iff m).1 hs
  refine ⟨hs', ?_⟩
  rw [← hs'.sum_add_tsum_nat_add m]
  have := Real.tsum_le_of_sum_range_le ht0 hpart
  linarith

lemma GG_nonneg {x : ℝ} (hx : 1 ≤ x) : 0 ≤ GG x := by
  unfold GG
  apply div_nonneg _ (by linarith)
  have : 0 ≤ Real.log (x ^ 2) := Real.log_nonneg (by nlinarith)
  linarith

def Fu (u : ℝ) (k : ℤ) : ℝ := if k = 0 then 0 else gg (u + k)

lemma pos_part (u : ℝ) (hu0 : 0 < u) (hu : u ≤ 1 / 2) :
    Summable (fun n : ℕ => Fu u n) ∧
      ∑' n : ℕ, Fu u n ≤ 3 * 0.368 + (2 / 2.718 + 2 / 3) := by
  have hF : ∀ n : ℕ, 1 ≤ n → Fu u n = gg (u + n) := by
    intro n hn
    have : (n : ℤ) ≠ 0 := by omega
    unfold Fu
    rw [if_neg this]
    simp
  obtain ⟨hs, hsum⟩ := tel (fun n : ℕ => Fu u n) (fun j => GG ((j : ℝ) + 3)) 4
    (fun j => GG_nonneg (by have : (0:ℝ) ≤ j := Nat.cast_nonneg j; linarith))
    (by
      intro n
      rw [hF (n + 4) (by omega)]
      apply gg_nonneg
      have : (0:ℝ) ≤ n := Nat.cast_nonneg n
      push_cast; linarith)
    (by
      intro n
      show Fu u ((n + 4 : ℕ) : ℤ) ≤ _
      rw [hF (n + 4) (by omega)]
      have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
      have h1 : gg (u + ((n + 4 : ℕ) : ℝ)) ≤ gg ((n:ℝ) + 4) :=
        gg_anti (by linarith) (by push_cast; linarith)
      have h2 := gg_step (b := (n:ℝ) + 4) (by linarith)
      have e1 : (n:ℝ) + 4 - 1 = (n:ℝ) + 3 := by ring
      have e2 : (((n + 1 : ℕ) : ℝ)) + 3 = (n:ℝ) + 4 := by push_cast; ring
      rw [e2]
      rw [e1] at h2
      linarith)
  refine ⟨hs, hsum.trans ?_⟩
  have e0 : Fu u ((0:ℕ):ℤ) = 0 := by simp [Fu]
  have hh : ∀ n : ℕ, 1 ≤ n → Fu u n ≤ 0.368 := by
    intro n hn
    rw [hF n hn]
    apply gg_le
    have : (1:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  have h1 := hh 1 le_rfl
  have h2 := hh 2 (by norm_num)
  have h3 := hh 3 (by norm_num)
  have g3 := GG_le (x := ((0:ℕ):ℝ) + 3) (by norm_num)
  simp only [Nat.cast_zero, zero_add] at g3 e0 ⊢
  simp only [Nat.cast_ofNat, Nat.cast_one] at h1 h2 h3 ⊢
  linarith

lemma neg_part (u : ℝ) (hu0 : 0 < u) (hu : u ≤ 1 / 2) :
    Summable (fun n : ℕ => Fu u (-((n : ℤ) + 1))) ∧
      ∑' n : ℕ, Fu u (-((n : ℤ) + 1)) ≤ 3 * 0.368 + (2 / 2.718 + 2 / 3.5) := by
  have hF : ∀ n : ℕ, Fu u (-((n : ℤ) + 1)) = gg (((n : ℝ) + 1) - u) := by
    intro n
    have : (-((n : ℤ) + 1)) ≠ 0 := by omega
    have e : u + ((-((n : ℤ) + 1) : ℤ) : ℝ) = -(((n : ℝ) + 1) - u) := by push_cast; ring
    simp only [Fu, this, ite_false, e, gg_neg]
  obtain ⟨hs, hsum⟩ := tel (fun n : ℕ => Fu u (-((n : ℤ) + 1)))
    (fun j => GG ((j : ℝ) + 3.5)) 4
    (fun j => GG_nonneg (by have : (0:ℝ) ≤ j := Nat.cast_nonneg j; linarith))
    (by
      intro n
      show 0 ≤ Fu u (-(((n + 4 : ℕ) : ℤ) + 1))
      rw [hF]
      apply gg_nonneg
      have : (0:ℝ) ≤ n := Nat.cast_nonneg n
      push_cast; linarith)
    (by
      intro n
      show Fu u (-(((n + 4 : ℕ) : ℤ) + 1)) ≤ _
      rw [hF]
      have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
      have h1 : gg ((((n + 4 : ℕ) : ℝ) + 1) - u) ≤ gg ((n:ℝ) + 4.5) :=
        gg_anti (by linarith) (by push_cast; linarith)
      have h2 := gg_step (b := (n:ℝ) + 4.5) (by linarith)
      have e1 : (n:ℝ) + 4.5 - 1 = (n:ℝ) + 3.5 := by ring
      have e2 : (((n + 1 : ℕ) : ℝ)) + 3.5 = (n:ℝ) + 4.5 := by push_cast; ring
      rw [e2]
      rw [e1] at h2
      linarith)
  refine ⟨hs, hsum.trans ?_⟩
  have hh : ∀ n : ℕ, 1 ≤ n → Fu u (-((n : ℤ) + 1)) ≤ 0.368 := by
    intro n hn
    rw [hF n]
    apply gg_le
    have : (1:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have e0 : Fu u (-(((0:ℕ) : ℤ) + 1)) ≤ 0 := by
    rw [hF 0]
    apply gg_nonpos <;> simp <;> linarith
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  have h1 := hh 1 le_rfl
  have h2 := hh 2 (by norm_num)
  have h3 := hh 3 (by norm_num)
  have g3 := GG_le (x := ((0:ℕ):ℝ) + 3.5) (by norm_num)
  simp only [Nat.cast_zero, zero_add] at g3 e0 ⊢
  simp only [Nat.cast_ofNat, Nat.cast_one] at h1 h2 h3 ⊢
  norm_num at g3 h1 h2 h3 e0 ⊢
  linarith

theorem log_sum_bound (u : ℝ) (hu0 : 0 < u) (hu : u ≤ 1 / 2) :
    Summable (fun k : ℤ => if k = 0 then (0 : ℝ) else Real.log ((u + k) ^ 2) / (u + k) ^ 2) ∧
    ∑' k : ℤ, (if k = 0 then (0 : ℝ) else Real.log ((u + k) ^ 2) / (u + k) ^ 2) ≤ 0.511 * π ^ 2 := by
  change Summable (Fu u) ∧ ∑' k : ℤ, Fu u k ≤ 0.511 * π ^ 2
  obtain ⟨s1, b1⟩ := pos_part u hu0 hu
  obtain ⟨s2, b2⟩ := neg_part u hu0 hu
  refine ⟨Summable.of_nat_of_neg_add_one s1 s2, ?_⟩
  rw [tsum_of_nat_of_neg_add_one s1 s2]
  have hpi := Real.pi_gt_d2
  nlinarith

end

end DigitSums.H1.Q13246
