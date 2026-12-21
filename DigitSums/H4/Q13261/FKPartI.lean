import Mathlib
import DigitSums.H4.Q13261.Q13261Cert
import DigitSums.H4.Q13261.FKKernel
import DigitSums.H4.Q13261.FKFejer
import DigitSums.H4.Q13261.FKSetup

/-!
# Q13313 / FKPartI: `I_2(μ;H) ≤ 4 s_2` (Schur) for finitely supported measures on `[0,1)`
-/

namespace Q13313

open Finset Complex

/-- the Schur kernel profile: `1` up to circular distance 1, then `1/(4(c-1)²)`. -/
noncomputable def gk (c : ℕ) : ℝ := if c ≤ 1 then 1 else 1 / (4 * ((c : ℝ) - 1) ^ 2)

lemma gk_nonneg (c : ℕ) : 0 ≤ gk c := by unfold gk; split_ifs <;> positivity

lemma gk_anti {c d : ℕ} (h : c ≤ d) : gk d ≤ gk c := by
  unfold gk
  by_cases hd : d ≤ 1
  · have : c ≤ 1 := by omega
    simp [hd, this]
  · by_cases hc : c ≤ 1
    · simp only [hc, hd, ite_true, ite_false]
      have : 0 ≤ 1 / (4 * ((d : ℝ) - 1) ^ 2) := by positivity
      have h1 : 1 / (4 * ((d : ℝ) - 1) ^ 2) ≤ 1 := by
        rw [div_le_one (by have : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
                           nlinarith)]
        have : (2 : ℝ) ≤ d := by exact_mod_cast (by omega : 2 ≤ d)
        nlinarith
      exact h1
    · simp only [hc, hd, ite_false]
      have hc2 : (2 : ℝ) ≤ c := by exact_mod_cast (by omega : 2 ≤ c)
      have hcd : (c : ℝ) ≤ d := by exact_mod_cast h
      apply one_div_le_one_div_of_le (by nlinarith)
      nlinarith

lemma gk_sum_succ : ∀ N : ℕ, ∑ z ∈ range N, gk (z + 1) ≤ 3 / 2 := by
  have key : ∀ N : ℕ, ∑ z ∈ range (N + 1), gk (z + 1) ≤ 3 / 2 - 1 / (2 * ((N : ℝ) + 1)) := by
    intro N
    induction N with
    | zero => simp [gk]; norm_num
    | succ N ih =>
      rw [sum_range_succ]
      have hg : gk (N + 1 + 1) = 1 / (4 * ((N : ℝ) + 1) ^ 2) := by
        unfold gk
        rw [if_neg (by omega)]
        push_cast; ring_nf
      rw [hg]
      have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      have : 1 / (4 * ((N : ℝ) + 1) ^ 2) ≤ 1 / (2 * ((N : ℝ) + 1)) - 1 / (2 * (((N + 1 : ℕ) : ℝ) + 1)) := by
        push_cast
        rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_pos hN hN, mul_pos (mul_pos hN hN) hN]
      linarith
  intro N
  rcases N with _ | N
  · simp; norm_num
  · have := key N
    have h2 : (0 : ℝ) ≤ 1 / (2 * ((N : ℝ) + 1)) := by positivity
    linarith

lemma gk_sum_zero : ∀ N : ℕ, ∑ z ∈ range N, gk z ≤ 5 / 2 := by
  intro N
  rcases N with _ | N
  · simp; norm_num
  · rw [sum_range_succ']
    have := gk_sum_succ N
    have h0 : gk 0 = 1 := by simp [gk]
    linarith

/-- circular distance of a residue `z ∈ Fin H` to `0`. -/
def cd {H : ℕ} (z : Fin H) : ℕ := min z.val (H - z.val)

lemma gk_cd_le {H : ℕ} (z : Fin H) : gk (cd z) ≤ gk z.val + gk (H - z.val) := by
  unfold cd
  rcases le_total z.val (H - z.val) with h | h
  · rw [min_eq_left h]; linarith [gk_nonneg (H - z.val)]
  · rw [min_eq_right h]; linarith [gk_nonneg z.val]

lemma sum_gk_cd (H : ℕ) [NeZero H] : ∑ z : Fin H, gk (cd z) ≤ 4 := by
  have h1 : ∑ z : Fin H, gk (cd z) ≤ ∑ z : Fin H, (gk z.val + gk (H - z.val)) :=
    sum_le_sum fun z _ => gk_cd_le z
  rw [sum_add_distrib] at h1
  have h2 : ∑ z : Fin H, gk z.val = ∑ z ∈ range H, gk z := Fin.sum_univ_eq_sum_range gk H
  have h3 : ∑ z : Fin H, gk (H - z.val) = ∑ z ∈ range H, gk (H - z) :=
    Fin.sum_univ_eq_sum_range (fun z => gk (H - z)) H
  have h4 : ∑ z ∈ range H, gk (H - z) = ∑ z ∈ range H, gk (z + 1) := by
    rw [← sum_range_reflect]
    refine sum_congr rfl fun z hz => ?_
    have := mem_range.mp hz
    congr 1; omega
  linarith [gk_sum_zero H, gk_sum_succ H]


lemma sin_pi_ge {y t : ℝ} (ht0 : 0 ≤ t) (hty : t ≤ y) (hty' : t ≤ 1 - y) (hy1 : y ≤ 1) :
    2 * t ≤ Real.sin (Real.pi * y) := by
  rcases le_total y (1 / 2) with h | h
  · have := Real.mul_le_sin (x := Real.pi * y) (by nlinarith [Real.pi_pos, ht0]) (by nlinarith [Real.pi_pos])
    have e : 2 / Real.pi * (Real.pi * y) = 2 * y := by field_simp
    rw [e] at this; linarith
  · have := Real.mul_le_sin (x := Real.pi * (1 - y)) (by nlinarith [Real.pi_pos, ht0]) (by nlinarith [Real.pi_pos])
    have e : 2 / Real.pi * (Real.pi * (1 - y)) = 2 * (1 - y) := by field_simp
    rw [e] at this
    have e2 : Real.sin (Real.pi * (1 - y)) = Real.sin (Real.pi * y) := by
      rw [mul_sub, mul_one, Real.sin_pi_sub]
    rw [e2] at this; linarith

/-- core geometric bound, ordered case. -/
lemma Phi_core {H : ℕ} (hH : 1 ≤ H) {a b : ℕ} (hba : b ≤ a) (haH : a < H) (y : ℝ)
    (hy1 : (((a - b : ℕ) : ℝ) - 1) / H < y) (hy2 : y < (((a - b : ℕ) : ℝ) + 1) / H) (hy3 : y < 1) :
    Phi H y ≤ gk (min (a - b) (H - (a - b))) := by
  have hHpos : (0 : ℝ) < H := by exact_mod_cast hH
  set c := a - b with hc
  have hcH : c < H := by omega
  by_cases hmin : min c (H - c) ≤ 1
  · have : gk (min c (H - c)) = 1 := by unfold gk; rw [if_pos hmin]
    rw [this]; exact Phi_le_one hH y
  · push_neg at hmin
    have hc2 : 2 ≤ c := by
      have := (lt_min_iff.mp hmin).1; omega
    have hHc2 : 2 ≤ H - c := by
      have := (lt_min_iff.mp hmin).2; omega
    set e := min c (H - c) with he
    have he2 : 2 ≤ e := by omega
    have hec : e ≤ c := min_le_left _ _
    have heHc : e ≤ H - c := min_le_right _ _
    set t : ℝ := ((e : ℝ) - 1) / H with ht
    have he2r : (2 : ℝ) ≤ e := by exact_mod_cast he2
    have ht0 : 0 ≤ t := by rw [ht]; apply div_nonneg <;> linarith
    have hecr : (e : ℝ) ≤ (c : ℝ) := by exact_mod_cast hec
    have heHcr : (e : ℝ) ≤ (H : ℝ) - (c : ℝ) := by
      have : ((e : ℕ) : ℝ) ≤ ((H - c : ℕ) : ℝ) := by exact_mod_cast heHc
      rwa [Nat.cast_sub hcH.le] at this
    have hty : t ≤ y := by
      have : t ≤ (((c : ℝ)) - 1) / H := by rw [ht]; gcongr
      linarith
    have hty' : t ≤ 1 - y := by
      have h1 : 1 - y > 1 - ((c : ℝ) + 1) / H := by linarith
      have h2 : 1 - ((c : ℝ) + 1) / H = ((H : ℝ) - c - 1) / H := by field_simp; ring
      have h3 : t ≤ ((H : ℝ) - c - 1) / H := by rw [ht]; gcongr
      linarith
    have hsin := sin_pi_ge ht0 hty hty' hy3.le
    have htpos : 0 < t := by rw [ht]; apply div_pos <;> linarith
    have hsinpos : 0 < Real.sin (Real.pi * y) := by linarith
    have hP := Phi_le_arc H hH y hsinpos.ne'
    have hsq : 4 * t ^ 2 ≤ Real.sin (Real.pi * y) ^ 2 := by nlinarith
    have hgk : gk e = 1 / (4 * ((e : ℝ) - 1) ^ 2) := by unfold gk; rw [if_neg (by omega)]
    rw [hgk]
    calc Phi H y ≤ 1 / ((H : ℝ) ^ 2 * Real.sin (Real.pi * y) ^ 2) := hP
      _ ≤ 1 / ((H : ℝ) ^ 2 * (4 * t ^ 2)) := by
          apply one_div_le_one_div_of_le (by positivity)
          nlinarith [sq_nonneg (H : ℝ)]
      _ = 1 / (4 * ((e : ℝ) - 1) ^ 2) := by
          rw [ht]; field_simp

end Q13313
