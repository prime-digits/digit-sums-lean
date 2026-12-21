import DigitSums.H4P.SpecD5.LMS_Carry
import DigitSums.H4P.SpecD5.LMS_Product
import DigitSums.H4P.SpecD5.LMS_OneStep
import DigitSums.H4P.SpecD5.LMS_SupDecay
import DigitSums.H4P.SpecD5.N310_Holder3
import DigitSums.H4P.SpecD5.N311_Exponents

/-! Q13046: Steps 4–5 of `app:lms` as pure statements (vector part, then real-number part). -/

open Finset

namespace H4P.SpecD5.LMS.S45

/-- **Step 4 + the split `∑ ĉ W_h = ∑ ĉ E_h + ∑ ĉ M_h`.** For vectors `W = E + M`:
`‖∑ c W‖² ≤ 2 (∑|c|^p)^{2/p} (max‖E‖²)^{(2-p)/p}(∑‖E‖²)^{2(p-1)/p} + 2 (∑ |c| ‖M‖)²`. -/
theorem vec_step4 {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] (s : Finset ℕ)
    (c : ℕ → ℂ) (E M : ℕ → V) {p A1 : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) (hA1 : 0 ≤ A1)
    (hE : ∀ h ∈ s, ‖E h‖ ^ 2 ≤ A1) :
    ‖∑ h ∈ s, c h • (E h + M h)‖ ^ 2 ≤
      2 * ((∑ h ∈ s, ‖c h‖ ^ p) ^ (2 / p) * A1 ^ ((2 - p) / p) *
          (∑ h ∈ s, ‖E h‖ ^ 2) ^ (2 * (p - 1) / p)) + 2 * (∑ h ∈ s, ‖c h‖ * ‖M h‖) ^ 2 := by
  have hM : (0 : ℝ) ≤ Real.sqrt A1 := Real.sqrt_nonneg _
  have h1 := LMSHolder3.holder3_norm s c E hp1 hp2 hM (fun h hh => by
    have := hE h hh
    exact Real.le_sqrt_of_sq_le this)
  have hsq : (Real.sqrt A1) ^ 2 = A1 := Real.sq_sqrt hA1
  rw [hsq] at h1
  have h2 : ‖∑ h ∈ s, c h • (E h + M h)‖ ≤ ‖∑ h ∈ s, c h • E h‖ + ∑ h ∈ s, ‖c h‖ * ‖M h‖ := by
    simp_rw [smul_add]
    rw [sum_add_distrib]
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    exact (norm_sum_le _ _).trans (sum_le_sum fun h _ => (norm_smul _ _).le)
  have h3 : ‖∑ h ∈ s, c h • (E h + M h)‖ ^ 2 ≤
      2 * ‖∑ h ∈ s, c h • E h‖ ^ 2 + 2 * (∑ h ∈ s, ‖c h‖ * ‖M h‖) ^ 2 := by
    have h4 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    nlinarith [sq_nonneg (‖∑ h ∈ s, c h • E h‖ - ∑ h ∈ s, ‖c h‖ * ‖M h‖)]
  linarith

/-- The product of the three Hölder factors, rewritten as a monomial times the Step 4 chain. -/
theorem T1_eq {p ω CH C3 C4 X U Q l1 lam : ℝ} (hp1 : 1 < p) (hCH : 0 < CH) (hC3 : 0 < C3) (hC4 : 0 < C4)
    (hX : 0 < X) (hU : 0 < U) (hQ : 0 < Q) (hl : 0 < l1) (hlam : 0 < lam) :
    (CH * Q ^ ω) ^ (2 / p) * (C3 * X * U ^ (3 / 2 : ℝ) * l1 ^ 4) ^ ((2 - p) / p) *
        (C4 * X * Q * U * lam) ^ (2 * (p - 1) / p) =
      (CH ^ (2 / p) * C3 ^ ((2 - p) / p) * C4 ^ (2 * (p - 1) / p) * (l1 ^ 4) ^ ((2 - p) / p) *
          lam ^ (2 * (p - 1) / p)) *
        (X * U ^ 2 * (Q ^ (2 * ω / p) * U ^ (-((2 - p) / (2 * p))) * (Q / U) ^ (2 * (p - 1) / p))) := by
  have hp0 : 0 < p := by linarith
  set a : ℝ := (2 - p) / p with ha
  set c : ℝ := 2 * (p - 1) / p with hc
  have hac : a + c = 1 := by rw [ha, hc]; field_simp; ring
  have hl4 : 0 < l1 ^ 4 := by positivity
  have P1 : (CH * Q ^ ω) ^ (2 / p) = CH ^ (2 / p) * Q ^ (2 * ω / p) := by
    rw [Real.mul_rpow hCH.le (Real.rpow_nonneg hQ.le _), ← Real.rpow_mul hQ.le]; congr 2; ring
  have P2 : (C3 * X * U ^ (3 / 2 : ℝ) * l1 ^ 4) ^ a =
      C3 ^ a * X ^ a * U ^ (3 / 2 * a) * (l1 ^ 4) ^ a := by
    rw [Real.mul_rpow (by positivity) hl4.le, Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow hC3.le hX.le, ← Real.rpow_mul hU.le]
  have P3 : (C4 * X * Q * U * lam) ^ c = C4 ^ c * X ^ c * Q ^ c * U ^ c * lam ^ c := by
    rw [Real.mul_rpow (by positivity) hlam.le, Real.mul_rpow (by positivity) hU.le,
      Real.mul_rpow (by positivity) hQ.le, Real.mul_rpow hC4.le hX.le]
  have hX1 : X ^ a * X ^ c = X := by
    rw [← Real.rpow_add hX, hac, Real.rpow_one]
  have hU1 : U ^ (3 / 2 * a) * U ^ c = U ^ 2 * U ^ (-(a / 2)) * (U ^ c)⁻¹ := by
    rw [← Real.rpow_neg hU.le c, show (U ^ 2 : ℝ) = U ^ (2 : ℝ) by norm_cast,
      ← Real.rpow_add hU, ← Real.rpow_add hU, ← Real.rpow_add hU]
    congr 1; linarith
  rw [P1, P2, P3, Real.div_rpow hQ.le hU.le]
  rw [show -((2 - p) / (2 * p)) = -(a / 2) by rw [ha]; field_simp]
  rw [div_eq_mul_inv (Q ^ c) (U ^ c)]
  have key : CH ^ (2 / p) * Q ^ (2 * ω / p) * (C3 ^ a * X ^ a * U ^ (3 / 2 * a) * (l1 ^ 4) ^ a) *
      (C4 ^ c * X ^ c * Q ^ c * U ^ c * lam ^ c) =
      (CH ^ (2 / p) * C3 ^ a * C4 ^ c * (l1 ^ 4) ^ a * lam ^ c) *
        ((X ^ a * X ^ c) * (U ^ (3 / 2 * a) * U ^ c) * (Q ^ (2 * ω / p) * Q ^ c)) := by ring
  rw [key, hX1, hU1]; ring

open LMSExp in
set_option maxHeartbeats 1600000 in
/-- **Step 5, numerical part.** -/
theorem final_numeric {b p ω κ β₀ CH C3 C4 C5 : ℝ} (hb : 1 ≤ b) (hp1 : 1 < p) (hp2 : p ≤ 2)
    (hω : 0 ≤ ω) (hg : 0 < gap p ω) (hκ : 0 < κ) (hβ : 0 < β₀)
    (hCH : 0 < CH) (hC3 : 0 < C3) (hC4 : 0 < C4) (hC5 : 0 < C5) :
    ∃ C : ℝ, 0 < C ∧ ∀ X U Q : ℝ, 2 ≤ X → 1 ≤ U → U ≤ Q → Q ≤ b * U * X ^ (eps1 β₀ κ p ω) →
      X ^ β₀ ≤ 12 * U →
      2 * ((CH * Q ^ ω) ^ (2 / p) * (C3 * X * U ^ (3 / 2 : ℝ) * Real.log (2 * X) ^ 4) ^ ((2 - p) / p) *
          (C4 * X * Q * U * Real.log (4 * X)) ^ (2 * (p - 1) / p)) +
        2 * (C5 * X ^ (1 / 2 : ℝ) * Q ^ (1 - κ / 2) * Real.log (2 * X) ^ 3) ^ 2 ≤
        C * X * U ^ 2 * X ^ (-(delta' β₀ κ p ω / 2)) := by
  have hp0 : 0 < p := by linarith
  have hd := delta'_pos hβ hκ hp0 hω hg
  obtain ⟨CL, hCL, hlog⟩ := log_absorb hd 6
  have hsav := three_savings hβ hκ hp0 hω hg
  have hε0 : 0 ≤ eps1 β₀ κ p ω := (eps1_pos hβ hκ hp0 hω hg).le
  set a : ℝ := (2 - p) / p with ha
  set c : ℝ := 2 * (p - 1) / p with hc
  have ha0 : 0 ≤ a := div_nonneg (by linarith) hp0.le
  have hc0 : 0 ≤ c := div_nonneg (by linarith) hp0.le
  set K1 : ℝ := CH ^ (2 / p) * C3 ^ a * C4 ^ c * 2 ^ c * b ^ ((2 * ω + 2 * p - 2) / p) * 12 ^ (gap p ω / p)
    with hK1
  set K2 : ℝ := C5 ^ 2 * b ^ 2 * 12 ^ κ with hK2
  have hK1p : 0 < K1 := by positivity
  have hK2p : 0 < K2 := by positivity
  refine ⟨(2 * K1 + 2 * K2) * CL, by positivity, ?_⟩
  intro X U Q hX hU hUQ hQ hXU
  have hX0 : 0 < X := by linarith
  have hU0 : 0 < U := by linarith
  have hQ0 : 0 < Q := by linarith
  have hb0 : 0 < b := by linarith
  set ε := eps1 β₀ κ p ω with hε
  set δ := delta' β₀ κ p ω with hδ
  set l1 := Real.log (2 * X) with hl1
  have hl1ge : 1 ≤ l1 := by
    rw [hl1, ← Real.log_exp 1]
    apply Real.log_le_log (Real.exp_pos 1)
    have := Real.exp_one_lt_d9
    nlinarith
  have hlam : Real.log (4 * X) ≤ 2 * l1 := by
    have : Real.log (4 * X) = Real.log 2 + Real.log (2 * X) := by
      rw [← Real.log_mul (by norm_num) (by positivity)]; ring_nf
    rw [this, hl1]
    have : Real.log 2 ≤ Real.log (2 * X) := Real.log_le_log (by norm_num) (by linarith)
    linarith
  have hlam0 : 0 < Real.log (4 * X) := Real.log_pos (by linarith)
  have hl0 : 0 < l1 := by linarith
  -- first term
  have e1 := T1_eq (p := p) (ω := ω) (CH := CH) (C3 := C3) (C4 := C4) hp1 hCH hC3 hC4 hX0 hU0 hQ0 hl0 hlam0
  have ch := LMSExp.step4_chain (p := p) (ω := ω) (b := b) (U := U) (Q := Q) (X := X) (ε := ε)
    hp1 hω hb hU hUQ hQ (by linarith) hε0
  have hUg : U ^ (-(gap p ω / p)) ≤ 12 ^ (gap p ω / p) * X ^ (-(β₀ * gap p ω / p)) := by
    have h1 : X ^ β₀ / 12 ≤ U := by rw [div_le_iff₀ (by norm_num)]; linarith
    have hneg : -(gap p ω / p) ≤ 0 := by
      have : 0 ≤ gap p ω / p := by positivity
      linarith
    have h2 : U ^ (-(gap p ω / p)) ≤ (X ^ β₀ / 12) ^ (-(gap p ω / p)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) h1 hneg
    refine h2.trans (le_of_eq ?_)
    rw [Real.rpow_neg (by positivity), Real.div_rpow (by positivity) (by norm_num),
      ← Real.rpow_mul hX0.le, inv_div, div_eq_mul_inv, ← Real.rpow_neg hX0.le]
    congr 2; ring
  have hB : 4 * a + c ≤ 4 := by
    have : 4 * a + c = (6 - 2 * p) / p := by rw [ha, hc]; field_simp; ring
    rw [this, div_le_iff₀ hp0]; linarith
  have hk : (l1 ^ 4) ^ a * Real.log (4 * X) ^ c ≤ 2 ^ c * l1 ^ 4 := by
    have h1 : (l1 ^ 4) ^ a = l1 ^ (4 * a) := by
      rw [show (l1 ^ 4 : ℝ) = l1 ^ (4 : ℝ) by norm_cast, ← Real.rpow_mul hl0.le]
    have h2 : Real.log (4 * X) ^ c ≤ (2 * l1) ^ c := Real.rpow_le_rpow hlam0.le hlam hc0
    rw [Real.mul_rpow (by norm_num) hl0.le] at h2
    have h3 : l1 ^ (4 * a) * l1 ^ c ≤ l1 ^ (4 : ℝ) := by
      rw [← Real.rpow_add hl0]
      exact Real.rpow_le_rpow_of_exponent_le hl1ge hB
    rw [h1, show (l1 ^ 4 : ℝ) = l1 ^ (4 : ℝ) by norm_cast]
    calc l1 ^ (4 * a) * Real.log (4 * X) ^ c ≤ l1 ^ (4 * a) * (2 ^ c * l1 ^ c) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 2 ^ c * (l1 ^ (4 * a) * l1 ^ c) := by ring
      _ ≤ 2 ^ c * l1 ^ (4 : ℝ) := mul_le_mul_of_nonneg_left h3 (by positivity)
  have hchain : Q ^ (2 * ω / p) * U ^ (-((2 - p) / (2 * p))) * (Q / U) ^ (2 * (p - 1) / p) ≤
      b ^ ((2 * ω + 2 * p - 2) / p) * 12 ^ (gap p ω / p) * X ^ (-δ) := by
    have hXe : X ^ (-(β₀ * gap p ω / p)) * X ^ (ε * (2 * ω + 2 * p - 2) / p) ≤ X ^ (-δ) := by
      rw [← Real.rpow_add hX0]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) hsav.2.2
    calc _ ≤ b ^ ((2 * ω + 2 * p - 2) / p) * U ^ (-(gap p ω / p)) * X ^ (ε * (2 * ω + 2 * p - 2) / p) := ch
      _ ≤ b ^ ((2 * ω + 2 * p - 2) / p) * (12 ^ (gap p ω / p) * X ^ (-(β₀ * gap p ω / p))) *
            X ^ (ε * (2 * ω + 2 * p - 2) / p) := by gcongr
      _ = b ^ ((2 * ω + 2 * p - 2) / p) * 12 ^ (gap p ω / p) *
            (X ^ (-(β₀ * gap p ω / p)) * X ^ (ε * (2 * ω + 2 * p - 2) / p)) := by ring
      _ ≤ b ^ ((2 * ω + 2 * p - 2) / p) * 12 ^ (gap p ω / p) * X ^ (-δ) := by gcongr
  have hT1 : (CH * Q ^ ω) ^ (2 / p) * (C3 * X * U ^ (3 / 2 : ℝ) * l1 ^ 4) ^ a *
      (C4 * X * Q * U * Real.log (4 * X)) ^ c ≤ K1 * l1 ^ 4 * (X * U ^ 2 * X ^ (-δ)) := by
    rw [e1]
    have hpos : 0 ≤ CH ^ (2 / p) * C3 ^ a * C4 ^ c := by positivity
    calc (CH ^ (2 / p) * C3 ^ a * C4 ^ c * (l1 ^ 4) ^ a * Real.log (4 * X) ^ c) *
          (X * U ^ 2 * (Q ^ (2 * ω / p) * U ^ (-((2 - p) / (2 * p))) * (Q / U) ^ (2 * (p - 1) / p)))
        = (CH ^ (2 / p) * C3 ^ a * C4 ^ c) * ((l1 ^ 4) ^ a * Real.log (4 * X) ^ c) *
          (X * U ^ 2 * (Q ^ (2 * ω / p) * U ^ (-((2 - p) / (2 * p))) * (Q / U) ^ (2 * (p - 1) / p))) := by ring
      _ ≤ (CH ^ (2 / p) * C3 ^ a * C4 ^ c) * (2 ^ c * l1 ^ 4) *
          (X * U ^ 2 * (b ^ ((2 * ω + 2 * p - 2) / p) * 12 ^ (gap p ω / p) * X ^ (-δ))) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hk hpos) _ (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_left hchain (by positivity)
      _ = K1 * l1 ^ 4 * (X * U ^ 2 * X ^ (-δ)) := by rw [hK1]; ring
  -- second term
  have hT2 : (C5 * X ^ (1 / 2 : ℝ) * Q ^ (1 - κ / 2) * l1 ^ 3) ^ 2 ≤
      K2 * l1 ^ 6 * (X * U ^ 2 * X ^ (-δ)) := by
    have hQk : Q ^ (-κ) ≤ 12 ^ κ * X ^ (-(κ * β₀)) := by
      have h1 : X ^ β₀ / 12 ≤ U := by rw [div_le_iff₀ (by norm_num)]; linarith
      have h2 : Q ^ (-κ) ≤ U ^ (-κ) := Real.rpow_le_rpow_of_nonpos hU0 hUQ (by linarith)
      have h3 : U ^ (-κ) ≤ (X ^ β₀ / 12) ^ (-κ) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by linarith)
      refine h2.trans (h3.trans (le_of_eq ?_))
      rw [Real.rpow_neg (by positivity), Real.div_rpow (by positivity) (by norm_num),
        ← Real.rpow_mul hX0.le, inv_div, div_eq_mul_inv, ← Real.rpow_neg hX0.le]
      congr 2; ring
    have hsq : (C5 * X ^ (1 / 2 : ℝ) * Q ^ (1 - κ / 2) * l1 ^ 3) ^ 2 =
        C5 ^ 2 * X * (Q ^ 2 * Q ^ (-κ)) * l1 ^ 6 := by
      have e1 : (X ^ (1 / 2 : ℝ)) ^ 2 = X := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hX0.le]; norm_num
      have e2 : (Q ^ (1 - κ / 2)) ^ 2 = Q ^ 2 * Q ^ (-κ) := by
        rw [show (Q ^ 2 : ℝ) = Q ^ (2 : ℝ) by norm_cast, ← Real.rpow_add hQ0,
          ← Real.rpow_natCast, ← Real.rpow_mul hQ0.le]
        congr 1; push_cast; ring
      calc (C5 * X ^ (1 / 2 : ℝ) * Q ^ (1 - κ / 2) * l1 ^ 3) ^ 2
          = C5 ^ 2 * (X ^ (1 / 2 : ℝ)) ^ 2 * (Q ^ (1 - κ / 2)) ^ 2 * l1 ^ 6 := by ring
        _ = _ := by rw [e1, e2]
    have hQ2 : Q ^ 2 ≤ b ^ 2 * U ^ 2 * X ^ (2 * ε) := by
      have h := pow_le_pow_left₀ hQ0.le hQ 2
      calc Q ^ 2 ≤ (b * U * X ^ ε) ^ 2 := h
        _ = b ^ 2 * U ^ 2 * (X ^ ε) ^ 2 := by ring
        _ = _ := by
          have e : (X ^ ε) ^ 2 = X ^ (2 * ε) := by
            rw [← Real.rpow_natCast (X ^ ε) 2, ← Real.rpow_mul hX0.le]; push_cast; ring_nf
          rw [e]
    have hXe : X ^ (2 * ε) * X ^ (-(κ * β₀)) ≤ X ^ (-δ) := by
      rw [← Real.rpow_add hX0]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [hsav.2.1])
    rw [hsq]
    calc C5 ^ 2 * X * (Q ^ 2 * Q ^ (-κ)) * l1 ^ 6
        ≤ C5 ^ 2 * X * ((b ^ 2 * U ^ 2 * X ^ (2 * ε)) * (12 ^ κ * X ^ (-(κ * β₀)))) * l1 ^ 6 := by
          gcongr
      _ = K2 * l1 ^ 6 * (X * U ^ 2 * (X ^ (2 * ε) * X ^ (-(κ * β₀)))) := by rw [hK2]; ring
      _ ≤ K2 * l1 ^ 6 * (X * U ^ 2 * X ^ (-δ)) := by gcongr
  -- combine
  have hl4 : l1 ^ 4 ≤ l1 ^ 6 := pow_le_pow_right₀ hl1ge (by norm_num)
  have hlg := hlog X (by linarith)
  have hXd : X ^ (δ / 2) * X ^ (-δ) = X ^ (-(δ / 2)) := by
    rw [← Real.rpow_add hX0]; congr 1; ring
  have hXU : 0 ≤ X * U ^ 2 * X ^ (-δ) := by positivity
  calc 2 * ((CH * Q ^ ω) ^ (2 / p) * (C3 * X * U ^ (3 / 2 : ℝ) * l1 ^ 4) ^ a *
          (C4 * X * Q * U * Real.log (4 * X)) ^ c) +
        2 * (C5 * X ^ (1 / 2 : ℝ) * Q ^ (1 - κ / 2) * l1 ^ 3) ^ 2
      ≤ 2 * (K1 * l1 ^ 4 * (X * U ^ 2 * X ^ (-δ))) + 2 * (K2 * l1 ^ 6 * (X * U ^ 2 * X ^ (-δ))) := by
        gcongr
    _ ≤ ((2 * K1 + 2 * K2) * l1 ^ 6) * (X * U ^ 2 * X ^ (-δ)) := by
        have : K1 * l1 ^ 4 ≤ K1 * l1 ^ 6 := mul_le_mul_of_nonneg_left hl4 hK1p.le
        nlinarith [mul_le_mul_of_nonneg_right this hXU, hK2p, hXU, pow_nonneg hl0.le 6]
    _ ≤ ((2 * K1 + 2 * K2) * (CL * X ^ (δ / 2))) * (X * U ^ 2 * X ^ (-δ)) := by gcongr
    _ = (2 * K1 + 2 * K2) * CL * X * U ^ 2 * X ^ (-(δ / 2)) := by
        rw [← hXd]; ring

end H4P.SpecD5.LMS.S45

#print axioms H4P.SpecD5.LMS.S45.vec_step4
#print axioms H4P.SpecD5.LMS.S45.T1_eq
#print axioms H4P.SpecD5.LMS.S45.final_numeric
