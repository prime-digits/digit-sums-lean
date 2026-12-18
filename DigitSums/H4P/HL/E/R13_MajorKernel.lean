import DigitSums.H4P.HL.E.R13_ParsevalSharp
import DigitSums.H4P.HL.C_T7b
import DigitSums.H4P.HL_WPrimary

/-!
# R13.6c (Duet E): the kernel off the diagonal of the major arcs (`lem:parseval-sharp`)

Paper: `notes/duet/out/D/h4-v7.2/H4-final-v7.3.tex`, proof of `lem:parseval-sharp`, l.288:

> For `α = a₁/q₁ + ξ₁` and `β = a₂/q₂ + ξ₂` in `𝔐'`: if `q(a₂/q₂ - a₁/q₁) ∉ ℤ`, then
> `‖q(β - α)‖ ≥ (q₁q₂)⁻¹ - 2q L^{2D}/X' ≥ ½ L^{-4b}`, so `K_{q,L₀}(β - α) ≤ L^{8b}/L₀² ≪ X^{-η/2}`.

## Main results (DRAFT: written, not compiled — `/home/claude/gate/READY` was absent)

* `distZ_add_le`, `distZ_neg`, `distZ_add_int`, `distZ_natMul_le`: the calculus of `‖·‖`.
* `norm_sum_e_le`: `|∑_{t=1}^{L} e(tθ)| ≤ 1/(2‖θ‖)`.
* `Kq_le_of_distZ` (**R13.6c-i**): `K_{q,L}(ξ) ≤ 1/(4 L² ‖qξ‖²)` (the paper's
  `K ≤ min(1, (4L₀²‖qξ‖²)⁻¹)`, l.274).
* `distZ_offdiag` (**R13.6c-ii**): `q(c₂ - c₁) ∉ ℤ ⇒ ‖q(c₂ - c₁)‖ ≥ 1/(q₁q₂)`, from
  `HL_WPrimary.centre_separation`.
* `distZ_center_le` (**R13.6c-iii**): moving inside arcs of radius `ρ` costs at most `2qρ`.
* `L0_ge`, `L0_large` (**R13.6c-iv**): `L₀ ≥ C (log X)^N` eventually, for `k ≥ 1`, `η > 0`,
  `W ≤ log X` (any `κ`, `D_*`).
* `eventually_logpow_le`: `C (log X)^r ≤ X^s` eventually (`s > 0`).
-/

open Finset Filter

namespace H4P.HL.E.R13Major

open H4P.SpecHL H4P.HL H4P.HL.E.R13

/-! ### The distance to the nearest integer -/

theorem distZ_nonneg (x : ℝ) : 0 ≤ distZ x := abs_nonneg _

theorem distZ_add_le (x y : ℝ) : distZ (x + y) ≤ distZ x + distZ y := by
  unfold distZ
  calc |x + y - round (x + y)| ≤ |x + y - ((round x + round y : ℤ) : ℝ)| := round_le _ _
    _ = |(x - round x) + (y - round y)| := by congr 1; push_cast; ring
    _ ≤ |x - round x| + |y - round y| := abs_add_le _ _

theorem distZ_neg (x : ℝ) : distZ (-x) = distZ x := by
  have h1 : ∀ y : ℝ, distZ (-y) ≤ distZ y := fun y => by
    unfold distZ
    calc |-y - round (-y)| ≤ |-y - ((-round y : ℤ) : ℝ)| := round_le _ _
      _ = |y - round y| := by rw [← abs_neg]; congr 1; push_cast; ring
  refine le_antisymm (h1 x) ?_
  have h2 := h1 (-x)
  rwa [neg_neg] at h2

theorem distZ_add_int (x : ℝ) (m : ℤ) : distZ (x + m) = distZ x := by
  unfold distZ
  rw [round_add_intCast]
  congr 1
  push_cast
  ring

theorem distZ_natMul_le (n : ℕ) (x : ℝ) : distZ ((n : ℝ) * x) ≤ n * distZ x := by
  unfold distZ
  calc |(n : ℝ) * x - round ((n : ℝ) * x)| ≤ |(n : ℝ) * x - (((n : ℤ) * round x : ℤ) : ℝ)| :=
        round_le _ _
    _ = (n : ℝ) * |x - round x| := by
        rw [show (n : ℝ) * x - (((n : ℤ) * round x : ℤ) : ℝ) = (n : ℝ) * (x - round x) by
          push_cast; ring, abs_mul, Nat.abs_cast]

/-! ### R13.6c-i: the Fejér-type kernel -/

/-- `|∑_{t=1}^{L} e(tθ)| ≤ 1/(2‖θ‖)` (geometric sum and `|e(θ) - 1| ≥ 4‖θ‖`). -/
theorem norm_sum_e_le (L : ℕ) (θ : ℝ) (hθ : 0 < distZ θ) :
    ‖∑ t ∈ Icc 1 L, e ((t : ℝ) * θ)‖ ≤ 1 / (2 * distZ θ) := by
  obtain ⟨z, hz⟩ : ∃ z : ℂ, z = e θ := ⟨_, rfl⟩
  have hpow : ∀ t : ℕ, e ((t : ℝ) * θ) = z ^ t := fun t => by rw [hz]; exact e_nat_mul t θ
  have hsum : ∑ t ∈ Icc 1 L, e ((t : ℝ) * θ) = z * ∑ i ∈ range L, z ^ i := by
    rw [mul_sum, ← Finset.Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, Nat.add_sub_cancel]
    refine sum_congr rfl fun i _ => ?_
    rw [hpow, pow_add, pow_one]
  have hgeom : (∑ i ∈ range L, z ^ i) * (z - 1) = z ^ L - 1 := geom_sum_mul z L
  have hz1 : ‖z‖ = 1 := by rw [hz]; exact norm_e θ
  have hzL : ‖z ^ L - 1‖ ≤ 2 := by
    calc ‖z ^ L - 1‖ ≤ ‖z ^ L‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow, hz1, one_pow, norm_one]; norm_num
  have hlow : 4 * distZ θ ≤ ‖z - 1‖ := by rw [hz]; exact DigitSums.H4P.HL.C.norm_e_sub_one_ge θ
  have hpos : 0 < ‖z - 1‖ := by linarith
  have hS : ‖∑ i ∈ range L, z ^ i‖ ≤ 2 / ‖z - 1‖ := by
    rw [le_div_iff₀ hpos, ← norm_mul, hgeom]; exact hzL
  have hδ0 : distZ θ ≠ 0 := ne_of_gt hθ
  rw [hsum, norm_mul, hz1, one_mul]
  calc ‖∑ i ∈ range L, z ^ i‖ ≤ 2 / ‖z - 1‖ := hS
    _ ≤ 2 / (4 * distZ θ) := by
        rw [div_le_div_iff₀ hpos (by linarith)]
        nlinarith
    _ = 1 / (2 * distZ θ) := by field_simp <;> ring

/-- **R13.6c-i**: `K_{q,L}(ξ) ≤ 1/(4 L² ‖qξ‖²)` for `L ≥ 1`, `‖qξ‖ > 0`. -/
theorem Kq_le_of_distZ (q L : ℕ) (hL : 1 ≤ L) (ξ : ℝ) (hδ : 0 < distZ ((q : ℝ) * ξ)) :
    Kq q L ξ ≤ 1 / (4 * (L : ℝ) ^ 2 * distZ ((q : ℝ) * ξ) ^ 2) := by
  unfold Kq
  have h1 : ∑ t ∈ Icc 1 L, e ((q : ℝ) * t * ξ) = ∑ t ∈ Icc 1 L, e ((t : ℝ) * ((q : ℝ) * ξ)) :=
    sum_congr rfl fun t _ => by congr 1; ring
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hL0 : (L : ℝ) ≠ 0 := ne_of_gt hL'
  have hδ0 : distZ ((q : ℝ) * ξ) ≠ 0 := ne_of_gt hδ
  have hn : ‖(1 / (L : ℂ))‖ = 1 / (L : ℝ) := by rw [norm_div, norm_one, Complex.norm_natCast]
  obtain ⟨S, hSdef⟩ : ∃ S : ℝ, S = ‖∑ t ∈ Icc 1 L, e ((t : ℝ) * ((q : ℝ) * ξ))‖ := ⟨_, rfl⟩
  have hS := norm_sum_e_le L ((q : ℝ) * ξ) hδ
  rw [← hSdef] at hS
  rw [h1, norm_mul, hn, ← hSdef]
  have h2 : 1 / (L : ℝ) * S ≤ 1 / (L : ℝ) * (1 / (2 * distZ ((q : ℝ) * ξ))) :=
    mul_le_mul_of_nonneg_left hS (by positivity)
  have hS0 : 0 ≤ S := by rw [hSdef]; exact norm_nonneg _
  calc (1 / (L : ℝ) * S) ^ 2 ≤ (1 / (L : ℝ) * (1 / (2 * distZ ((q : ℝ) * ξ)))) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h2 2
    _ = 1 / (4 * (L : ℝ) ^ 2 * distZ ((q : ℝ) * ξ) ^ 2) := by field_simp <;> ring

/-! ### R13.6c-ii/iii: separation of distinct shifted centres -/

/-- **R13.6c-ii** (l.288, via `HL_WPrimary.centre_separation`): if `q(a₂/q₂ - a₁/q₁) ∉ ℤ` then
`‖q(a₂/q₂ - a₁/q₁)‖ ≥ 1/(q₁q₂)`. -/
theorem distZ_offdiag (q q₁ q₂ : ℕ) (a₁ a₂ : ℤ) (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    (hoff : ¬ ∃ j : ℤ, (q : ℝ) * ((a₂ : ℝ) / q₂ - (a₁ : ℝ) / q₁) = j) :
    1 / ((q₁ : ℝ) * q₂) ≤ distZ ((q : ℝ) * ((a₂ : ℝ) / q₂ - (a₁ : ℝ) / q₁)) := by
  have e1 : (((q : ℤ) * a₂ : ℤ) : ℝ) / q₂ - (((q : ℤ) * a₁ : ℤ) : ℝ) / q₁ =
      (q : ℝ) * ((a₂ : ℝ) / q₂ - (a₁ : ℝ) / q₁) := by
    push_cast; ring
  have h := centre_separation ((q : ℤ) * a₂) ((q : ℤ) * a₁) q₂ q₁ hq₂ hq₁ (by
    rintro ⟨k, hk⟩
    exact hoff ⟨k, by rw [← e1]; exact hk⟩)
  calc 1 / ((q₁ : ℝ) * q₂) = 1 / ((q₂ : ℝ) * q₁) := by rw [mul_comm]
    _ ≤ distZ ((((q : ℤ) * a₂ : ℤ) : ℝ) / q₂ - (((q : ℤ) * a₁ : ℤ) : ℝ) / q₁) := h
    _ = distZ ((q : ℝ) * ((a₂ : ℝ) / q₂ - (a₁ : ℝ) / q₁)) := by rw [e1]

/-- **R13.6c-iii**: for `‖α - c₁‖, ‖β - c₂‖ ≤ ρ`, `‖q(c₂ - c₁)‖ ≤ ‖q(β - α)‖ + 2qρ`. -/
theorem distZ_center_le (q : ℕ) (α β c₁ c₂ ρ : ℝ) (h₁ : distZ (α - c₁) ≤ ρ)
    (h₂ : distZ (β - c₂) ≤ ρ) :
    distZ ((q : ℝ) * (c₂ - c₁)) ≤ distZ ((q : ℝ) * (β - α)) + 2 * q * ρ := by
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have e : (q : ℝ) * (c₂ - c₁) =
      ((q : ℝ) * (β - α) + -((q : ℝ) * (β - c₂))) + (q : ℝ) * (α - c₁) := by ring
  have h2' : distZ (-((q : ℝ) * (β - c₂))) ≤ q * ρ := by
    rw [distZ_neg]; exact (distZ_natMul_le q _).trans (mul_le_mul_of_nonneg_left h₂ hq)
  have h1' : distZ ((q : ℝ) * (α - c₁)) ≤ q * ρ :=
    (distZ_natMul_le q _).trans (mul_le_mul_of_nonneg_left h₁ hq)
  rw [e]
  have s1 := distZ_add_le ((q : ℝ) * (β - α) + -((q : ℝ) * (β - c₂))) ((q : ℝ) * (α - c₁))
  have s2 := distZ_add_le ((q : ℝ) * (β - α)) (-((q : ℝ) * (β - c₂)))
  linarith

/-! ### Asymptotics: powers of `log X` against powers of `X` -/

/-- `C (log X)^r ≤ X^s` for all large `X` (`s > 0`). -/
theorem eventually_logpow_le (C r s : ℝ) (hs : 0 < s) :
    ∀ᶠ X : ℝ in atTop, C * Real.log X ^ r ≤ X ^ s := by
  have hc : (0 : ℝ) < 1 / (|C| + 1) := by positivity
  filter_upwards [(isLittleO_log_rpow_rpow_atTop r hs).bound hc, eventually_ge_atTop (0 : ℝ)]
    with X hX hX0
  have hXs : 0 ≤ X ^ s := Real.rpow_nonneg hX0 s
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hXs] at hX
  have h1 : C * Real.log X ^ r ≤ |C| * |Real.log X ^ r| := by
    calc C * Real.log X ^ r ≤ |C * Real.log X ^ r| := le_abs_self _
      _ = |C| * |Real.log X ^ r| := abs_mul _ _
  have h2 : |C| * |Real.log X ^ r| ≤ |C| * (1 / (|C| + 1) * X ^ s) :=
    mul_le_mul_of_nonneg_left hX (abs_nonneg _)
  have h3 : |C| * (1 / (|C| + 1)) ≤ 1 := by
    rw [mul_one_div, div_le_one (by positivity)]; linarith
  have h4 : |C| * (1 / (|C| + 1) * X ^ s) ≤ X ^ s := by
    rw [← mul_assoc]
    nlinarith
  linarith

/-- For `1 ≤ W ≤ L`: `L^{-|y|} ≤ W^y`. -/
theorem rpow_ge_of_le (W Lg y : ℝ) (hW : 1 ≤ W) (hWL : W ≤ Lg) : Lg ^ (-|y|) ≤ W ^ y := by
  rcases le_total 0 y with hy | hy
  · have h1 : Lg ^ (-|y|) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (hW.trans hWL) (neg_nonpos.2 (abs_nonneg y))
    exact h1.trans (Real.one_le_rpow hW hy)
  · rw [abs_of_nonpos hy, neg_neg]
    exact Real.rpow_le_rpow_of_nonpos (by linarith) hWL hy

/-- **R13.6c-iv (pointwise)**: `L₀ ≥ L^{-|c|} · 2(H/W - 1) - 1`, `c = (2D_* + k)/κ`, for `k ≥ 1`
and `W ≤ L`. -/
theorem L0_ge (K : C3.KappaData) (κ : ℝ) (k w H : ℕ) (hk : 1 ≤ k) (Lg : ℝ)
    (hWL : (primorial w : ℝ) ≤ Lg) :
    Lg ^ (-|(2 * (K.Dstar : ℝ) + k) / κ|) * (2 * ((H : ℝ) / primorial w - 1)) - 1 ≤
      (D.R15.L0 K κ k w H : ℝ) := by
  have hW1 : (1 : ℝ) ≤ primorial w := by exact_mod_cast HL2a.primorial_pos w
  have hLg0 : (0 : ℝ) ≤ Lg := by linarith
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = (primorial w : ℝ) ^ (-((2 * (K.Dstar : ℝ) + k) / κ)) :=
    ⟨_, rfl⟩
  have hA' : Lg ^ (-|(2 * (K.Dstar : ℝ) + k) / κ|) ≤ A := by
    have := rpow_ge_of_le (primorial w) Lg (-((2 * (K.Dstar : ℝ) + k) / κ)) hW1 hWL
    rwa [abs_neg, ← hA] at this
  obtain ⟨h, hh⟩ : ∃ h : ℝ, h = (D.R15.Hp w H : ℝ) := ⟨_, rfl⟩
  have hHp : (H : ℝ) / primorial w - 1 ≤ h := by
    rw [hh]; unfold D.R15.Hp; exact (Nat.sub_one_lt_floor _).le
  have hh0 : 0 ≤ h := by rw [hh]; exact Nat.cast_nonneg _
  have hB : 2 * h ≤ (2 * h) ^ k := by
    rcases Nat.eq_zero_or_pos (D.R15.Hp w H) with h0 | h0
    · rw [hh, h0, Nat.cast_zero, mul_zero]; exact pow_nonneg le_rfl k
    · have h1 : (1 : ℝ) ≤ 2 * h := by
        have : (1 : ℝ) ≤ h := by rw [hh]; exact_mod_cast h0
        linarith
      exact le_self_pow₀ h1 (by omega)
  have hL0 : (D.R15.L0 K κ k w H : ℝ) = ⌊A * (2 * h) ^ k⌋₊ := by
    rw [hA, hh]; rfl
  have hfl : A * (2 * h) ^ k - 1 ≤ (D.R15.L0 K κ k w H : ℝ) := by
    rw [hL0]; exact (Nat.sub_one_lt_floor _).le
  have hc0 : 0 ≤ Lg ^ (-|(2 * (K.Dstar : ℝ) + k) / κ|) := Real.rpow_nonneg hLg0 _
  have hB0 : 0 ≤ (2 * h) ^ k := pow_nonneg (by linarith) k
  have s1 : Lg ^ (-|(2 * (K.Dstar : ℝ) + k) / κ|) * (2 * ((H : ℝ) / primorial w - 1)) ≤
      Lg ^ (-|(2 * (K.Dstar : ℝ) + k) / κ|) * (2 * h) ^ k :=
    mul_le_mul_of_nonneg_left (by linarith) hc0
  have s2 : Lg ^ (-|(2 * (K.Dstar : ℝ) + k) / κ|) * (2 * h) ^ k ≤ A * (2 * h) ^ k :=
    mul_le_mul_of_nonneg_right hA' hB0
  linarith

/-- **R13.6c-iv**: for `k ≥ 1`, `η > 0` and `W(X) ≤ log X` eventually, `L₀ ≥ C (log X)^N`
eventually, uniformly in `H ≥ X^η`. -/
theorem L0_large (K : C3.KappaData) (κ : ℝ) (k : ℕ) (hk : 1 ≤ k) (η : ℝ) (hη : 0 < η)
    (w : ℝ → ℕ) (C N : ℝ) (hC : 0 ≤ C) (hN : 0 ≤ N)
    (hW : ∀ᶠ X : ℝ in atTop, (primorial (w X) : ℝ) ≤ Real.log X) :
    ∀ᶠ X : ℝ in atTop, ∀ H : ℕ, X ^ η ≤ (H : ℝ) →
      C * Real.log X ^ N ≤ (D.R15.L0 K κ k (w X) H : ℝ) := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = |(2 * (K.Dstar : ℝ) + k) / κ| := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by rw [hc]; exact abs_nonneg _
  filter_upwards [hW, eventually_logpow_le (C + 2) (N + c + 1) η hη,
    Real.tendsto_log_atTop.eventually_ge_atTop 1] with X hWX hpow hL1
  intro H hH
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = Real.log X := ⟨_, rfl⟩
  rw [← hL] at hWX hpow hL1 ⊢
  have hLpos : 0 < L := by linarith
  have hW1 : (1 : ℝ) ≤ primorial (w X) := by exact_mod_cast HL2a.primorial_pos (w X)
  have hWpos : (0 : ℝ) < primorial (w X) := by linarith
  have key := L0_ge K κ k (w X) H hk L hWX
  rw [← hc] at key
  have e1 : L ^ (N + c + 1) = L ^ (N + c) * L := by rw [Real.rpow_add hLpos, Real.rpow_one]
  have e2 : L ^ (-c) * L ^ (N + c) = L ^ N := by
    rw [← Real.rpow_add hLpos]; congr 1; ring
  have hcl1 : L ^ (-c) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL1 (neg_nonpos.2 hc0)
  have hcl0 : 0 ≤ L ^ (-c) := Real.rpow_nonneg hLpos.le _
  have hN1 : 1 ≤ L ^ N := Real.one_le_rpow hL1 hN
  have hNc0 : 0 ≤ L ^ (N + c) := Real.rpow_nonneg hLpos.le _
  -- `H/W ≥ (C+2) L^{N+c}`
  have hHL : (H : ℝ) ≤ (H : ℝ) / primorial (w X) * L := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hWpos]
    have hH0 : (0 : ℝ) ≤ H := Nat.cast_nonneg H
    nlinarith
  have hHW : (C + 2) * L ^ (N + c) ≤ (H : ℝ) / primorial (w X) := by
    have : (C + 2) * L ^ (N + c) * L ≤ (H : ℝ) / primorial (w X) * L := by
      calc (C + 2) * L ^ (N + c) * L = (C + 2) * L ^ (N + c + 1) := by rw [e1]; ring
        _ ≤ X ^ η := hpow
        _ ≤ H := hH
        _ ≤ (H : ℝ) / primorial (w X) * L := hHL
    exact le_of_mul_le_mul_right this hLpos
  have e3 : L ^ (-c) * (2 * ((C + 2) * L ^ (N + c) - 1)) =
      2 * (C + 2) * L ^ N - 2 * L ^ (-c) := by
    rw [← e2]; ring
  have s1 : L ^ (-c) * (2 * ((C + 2) * L ^ (N + c) - 1)) ≤
      L ^ (-c) * (2 * ((H : ℝ) / primorial (w X) - 1)) :=
    mul_le_mul_of_nonneg_left (by linarith) hcl0
  have hCL : 0 ≤ C * L ^ N := mul_nonneg hC (by linarith)
  have hCL' : C ≤ C * L ^ N := by nlinarith
  linarith

end H4P.HL.E.R13Major
