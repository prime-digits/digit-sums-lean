import DigitSums.H1.D1220.B3PCFL13
import DigitSums.H1.D1220.B3Divisor

/-!
# D1220 / (b3): Q13198, divisor convolution `τ_k * τ_2 = τ_{k+2}` and the second moment
-/

namespace D1220.B3

open SpecB1B5 D1220.B3Div
open scoped BigOperators Classical
open Finset

theorem multiples_card (w u : ℕ) (hw : w ≠ 0) (hu : u ∣ w) :
    ((w.divisors).filter (fun d => u ∣ d)).card = ((w / u).divisors).card := by
  obtain ⟨c, rfl⟩ := hu
  have hu0 : u ≠ 0 := left_ne_zero_of_mul hw
  have hc0 : c ≠ 0 := right_ne_zero_of_mul hw
  rw [Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hu0)]
  refine card_bij (fun d _ => d / u) ?_ ?_ ?_
  · intro d hd
    rw [mem_filter, Nat.mem_divisors] at hd
    obtain ⟨⟨hdw, _⟩, k, rfl⟩ := hd
    rw [Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hu0), Nat.mem_divisors]
    exact ⟨(Nat.mul_dvd_mul_iff_left (Nat.pos_of_ne_zero hu0)).1 hdw, hc0⟩
  · intro d hd d' hd' h
    rw [mem_filter] at hd hd'
    obtain ⟨k, rfl⟩ := hd.2
    obtain ⟨k', rfl⟩ := hd'.2
    rw [Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hu0),
      Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hu0)] at h
    rw [h]
  · intro e he
    rw [Nat.mem_divisors] at he
    refine ⟨u * e, ?_, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hu0)⟩
    rw [mem_filter, Nat.mem_divisors]
    exact ⟨⟨Nat.mul_dvd_mul_left u he.1, hw⟩, dvd_mul_right _ _⟩

theorem tauK_conv (k w : ℕ) (hw : w ≠ 0) :
    ∑ u ∈ w.divisors, tauK k u * tauK 2 (w / u) = tauK (k + 2) w := by
  rw [dv_tauK_succ (k + 1) w]
  simp_rw [dv_tauK_succ k]
  rw [sum_comm' (t' := w.divisors) (s' := fun u => (w.divisors).filter (fun d => u ∣ d))]
  · refine sum_congr rfl fun u hu => ?_
    rw [sum_const, smul_eq_mul, tauK_two_eq_card, multiples_card w u hw (Nat.dvd_of_mem_divisors hu)]
    ring
  · intro d u
    simp only [mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hdw, _⟩, hud, _⟩
      exact ⟨⟨⟨hdw, hw⟩, hud⟩, hud.trans hdw, hw⟩
    · rintro ⟨⟨⟨hdw, _⟩, hud⟩, _, _⟩
      refine ⟨⟨hdw, hw⟩, hud, ?_⟩
      rintro rfl
      exact hw (zero_dvd_iff.1 hdw)

/-- Second moment: `Σ_{w ≤ W} τ_k(w)² ≤ W Lg(W)^{k k}`. -/
theorem sum_tauK_sq_le (W k : ℕ) :
    ∑ w ∈ Icc 1 W, (tauK k w : ℝ) ^ 2 ≤ (W : ℝ) * Lg W ^ (k * k) := by
  have h := sum_tauK_sq_div_le W k
  have : ∑ w ∈ Icc 1 W, (tauK k w : ℝ) ^ 2 ≤ ∑ w ∈ Icc 1 W, (W : ℝ) * ((tauK k w : ℝ) ^ 2 / w) := by
    refine sum_le_sum fun w hw => ?_
    have hw1 := mem_Icc.1 hw
    have hw0 : (0 : ℝ) < w := by exact_mod_cast hw1.1
    have hwW : (w : ℝ) ≤ W := by exact_mod_cast hw1.2
    rw [← mul_div_assoc, le_div_iff₀ hw0]
    nlinarith [sq_nonneg (tauK k w : ℝ)]
  refine this.trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)

end D1220.B3
