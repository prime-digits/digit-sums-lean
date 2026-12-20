import Mathlib
import DigitSums.H1.D1220.EBAssembly

/-!
# D1220.EB — the bracket of `assembly_bound` is `O(n^{-A})` (choice of `K`, then `ε`)

Paper l. 1477: "Choosing `K` large in terms of `A`, then `ε` small".  With
`K = 2(A + C2 + 1)` and `E = 1/(3ε) = K/2 + 1 + C2 + A` the bracket is `≤ K' n^{-A}`.
-/

open Finset
open scoped BigOperators

noncomputable section

namespace D1220.EB

theorem bracket_le (C0 C1 C2 T0 c A : ℝ) (hC0 : 0 ≤ C0) (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2)
    (hT0 : 0 ≤ T0) (hc : 0 < c) (hA : 0 < A) :
    ∃ K' : ℝ, ∀ n : ℕ, 1 ≤ n →
      2 * Real.exp (-(n : ℝ) / 80000) * (n : ℝ) ^ C0 +
        (n : ℝ) ^ (1 - (2 * (A + C2 + 1)) / 2) * ((n : ℝ) ^ C2 * T0 + 4 * (n : ℝ) ^ (2 : ℝ) *
          Real.exp (-c * Real.sqrt n)) +
        (1 + (n : ℝ) ^ ((2 * (A + C2 + 1)) / 2)) * (C1 * n) *
          ((n : ℝ) ^ C2 * T0 * (n : ℝ) ^ (-((2 * (A + C2 + 1)) / 2 + 1 + C2 + A)) +
            4 * (n : ℝ) ^ (2 : ℝ) * Real.exp (-c * Real.sqrt n)) ≤ K' * (n : ℝ) ^ (-A) := by
  obtain ⟨K1, hK1, h1⟩ := poly_le_exp_sqrt (C0 + A) (1 / 80000) (by linarith) (by norm_num)
  obtain ⟨K2, hK2, h2⟩ := poly_le_exp_sqrt (3 + A) c (by linarith) hc
  obtain ⟨K3, hK3, h3⟩ := poly_le_exp_sqrt (A + C2 + 1 + 3 + A) c (by linarith) hc
  refine ⟨2 * K1 + T0 + 4 * K2 + 2 * C1 * T0 + 8 * C1 * K3, fun n hn => ?_⟩
  have hx : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hx0 : (0 : ℝ) < n := by linarith
  set x : ℝ := (n : ℝ) with hxdef
  have hs1 : Real.sqrt x ≤ x := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith
  have hpA : 0 < x ^ (-A) := Real.rpow_pos_of_pos hx0 _
  have rp : ∀ u v : ℝ, x ^ u * x ^ v = x ^ (u + v) := fun u v => (Real.rpow_add hx0 u v).symm
  -- term 1
  have t1 : 2 * Real.exp (-x / 80000) * x ^ C0 ≤ 2 * K1 * x ^ (-A) := by
    have h := h1 x hx
    have he : Real.exp (1 / 80000 * Real.sqrt x) ≤ Real.exp (x / 80000) := by
      rw [Real.exp_le_exp]; linarith
    have : x ^ C0 = x ^ (C0 + A) * x ^ (-A) := by rw [rp]; ring_nf
    rw [this]
    have hE : Real.exp (-x / 80000) * Real.exp (x / 80000) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    calc 2 * Real.exp (-x / 80000) * (x ^ (C0 + A) * x ^ (-A))
        ≤ 2 * Real.exp (-x / 80000) * ((K1 * Real.exp (x / 80000)) * x ^ (-A)) := by
          gcongr; exact h.trans (mul_le_mul_of_nonneg_left he hK1.le)
      _ = 2 * K1 * (Real.exp (-x / 80000) * Real.exp (x / 80000)) * x ^ (-A) := by ring
      _ = 2 * K1 * x ^ (-A) := by rw [hE]; ring
  -- exp(-c√x) x^B ≤ K
  have ed : ∀ (B K : ℝ), 0 < K → (∀ y : ℝ, 1 ≤ y → y ^ B ≤ K * Real.exp (c * Real.sqrt y)) →
      Real.exp (-c * Real.sqrt x) * x ^ B ≤ K := by
    intro B K _ hK
    have h := hK x hx
    have hE : Real.exp (-c * Real.sqrt x) * Real.exp (c * Real.sqrt x) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    calc Real.exp (-c * Real.sqrt x) * x ^ B
        ≤ Real.exp (-c * Real.sqrt x) * (K * Real.exp (c * Real.sqrt x)) := by gcongr
      _ = K := by rw [mul_comm K, ← mul_assoc, hE, one_mul]
  -- term 2
  have e1 : 1 - 2 * (A + C2 + 1) / 2 = -A - C2 := by ring
  have t2 : x ^ (1 - 2 * (A + C2 + 1) / 2) * (x ^ C2 * T0 + 4 * x ^ (2 : ℝ) *
      Real.exp (-c * Real.sqrt x)) ≤ (T0 + 4 * K2) * x ^ (-A) := by
    rw [e1, mul_add]
    have a1 : x ^ (-A - C2) * (x ^ C2 * T0) = T0 * x ^ (-A) := by
      rw [← mul_assoc, rp]; ring_nf
    have a2 : x ^ (-A - C2) * (4 * x ^ (2 : ℝ) * Real.exp (-c * Real.sqrt x)) ≤
        4 * K2 * x ^ (-A) := by
      have hle : x ^ (-A - C2) ≤ x ^ (-A) := Real.rpow_le_rpow_of_exponent_le hx (by linarith)
      have k := ed (3 + A) K2 hK2 h2
      have hid : x ^ (3 + A) * x ^ (-A) * x ^ (-(1 + A)) = x ^ (2 : ℝ) * x ^ (-A) := by
        rw [rp, rp, rp]; congr 1; ring
      have hle1 : x ^ (-(1 + A)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx (by linarith)
      calc x ^ (-A - C2) * (4 * x ^ (2 : ℝ) * Real.exp (-c * Real.sqrt x))
          ≤ x ^ (-A) * (4 * x ^ (2 : ℝ) * Real.exp (-c * Real.sqrt x)) := by gcongr
        _ = 4 * Real.exp (-c * Real.sqrt x) * (x ^ (2 : ℝ) * x ^ (-A)) := by ring
        _ = 4 * (Real.exp (-c * Real.sqrt x) * x ^ (3 + A)) * x ^ (-A) * x ^ (-(1 + A)) := by
            rw [← hid]; ring
        _ ≤ 4 * K2 * x ^ (-A) * 1 := by gcongr
        _ = 4 * K2 * x ^ (-A) := by ring
    linarith
  -- term 3
  have t3 : (1 + x ^ (2 * (A + C2 + 1) / 2)) * (C1 * x) *
      (x ^ C2 * T0 * x ^ (-(2 * (A + C2 + 1) / 2 + 1 + C2 + A)) +
        4 * x ^ (2 : ℝ) * Real.exp (-c * Real.sqrt x)) ≤ (2 * C1 * T0 + 8 * C1 * K3) * x ^ (-A) := by
    have hk : 1 ≤ x ^ (2 * (A + C2 + 1) / 2) := Real.one_le_rpow hx (by positivity)
    have h2k : 1 + x ^ (2 * (A + C2 + 1) / 2) ≤ 2 * x ^ (2 * (A + C2 + 1) / 2) := by linarith
    have hin0 : 0 ≤ x ^ C2 * T0 * x ^ (-(2 * (A + C2 + 1) / 2 + 1 + C2 + A)) +
        4 * x ^ (2 : ℝ) * Real.exp (-c * Real.sqrt x) := by positivity
    have hx1 : x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
    calc (1 + x ^ (2 * (A + C2 + 1) / 2)) * (C1 * x) *
          (x ^ C2 * T0 * x ^ (-(2 * (A + C2 + 1) / 2 + 1 + C2 + A)) +
            4 * x ^ (2 : ℝ) * Real.exp (-c * Real.sqrt x))
        ≤ (2 * x ^ (2 * (A + C2 + 1) / 2)) * (C1 * x) *
          (x ^ C2 * T0 * x ^ (-(2 * (A + C2 + 1) / 2 + 1 + C2 + A)) +
            4 * x ^ (2 : ℝ) * Real.exp (-c * Real.sqrt x)) := by gcongr
      _ = 2 * C1 * T0 * (x ^ (2 * (A + C2 + 1) / 2) * x ^ (1 : ℝ) * x ^ C2 *
            x ^ (-(2 * (A + C2 + 1) / 2 + 1 + C2 + A))) +
          8 * C1 * (Real.exp (-c * Real.sqrt x) *
            (x ^ (2 * (A + C2 + 1) / 2) * x ^ (1 : ℝ) * x ^ (2 : ℝ))) := by
          rw [← hx1]; ring
      _ = 2 * C1 * T0 * x ^ (-A) +
          8 * C1 * (Real.exp (-c * Real.sqrt x) * x ^ (A + C2 + 1 + 3 + A) * x ^ (-A)) := by
          have ha3 : x ^ (2 * (A + C2 + 1) / 2) * x ^ (1 : ℝ) * x ^ C2 *
              x ^ (-(2 * (A + C2 + 1) / 2 + 1 + C2 + A)) = x ^ (-A) := by
            rw [rp, rp, rp]; congr 1; ring
          have hb3 : x ^ (2 * (A + C2 + 1) / 2) * x ^ (1 : ℝ) * x ^ (2 : ℝ) =
              x ^ (A + C2 + 1 + 3 + A) * x ^ (-A) := by
            rw [rp, rp, rp]; congr 1; ring
          rw [ha3, hb3]; ring
      _ ≤ 2 * C1 * T0 * x ^ (-A) + 8 * C1 * (K3 * x ^ (-A)) := by
          gcongr
          exact ed _ K3 hK3 h3
      _ = _ := by ring
  have : 2 * Real.exp (-x / 80000) * x ^ C0 = 2 * Real.exp (-(n : ℝ) / 80000) * (n : ℝ) ^ C0 := rfl
  linarith [t1, t2, t3]

end D1220.EB
