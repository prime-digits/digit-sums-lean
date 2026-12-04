import Mathlib
import DigitSums.D8Windows6
import DigitSums.D8RowMidband8
import DigitSums.D8RowB2m

/-!
# D8 Section 5, seventh part (L001, part 1): `D8Windows6.EpsTBound` and `D8Windows2.PropW`

Paper: `notes/round4-2026-11-25/papers-staging/D8-central-without-note/central_without_the_note.tex`,
Section 5, Proposition `prop:wg15-W`, Steps 2–5 and 7.

Proves unconditionally (zero open hypotheses):
* `epsTBound : D8Windows6.EpsTBound`
* `propW : D8Windows2.PropW` (via `D8Windows6.propW_of_eps epsTBound`).

Architecture:
* Discrete Jackson smoothing `D8RowB2j.conv_KJ` on `ℤ/2^{μ₂}ℤ` with `J = Q₀ * 2^{2ρ - 1}` and
  `T_J = 2^{μ₁ - ρ}` (avoiding real Fejér smoothing).
* Step 4 uses exact complete-period counting in `u` (`card_u_dist_mod_lt`) and
  `D8RowMidband8.sum_two_pow_v2_IccZ_le` in `v` (using `(P4)`).
* Step 5 uses `D8RowB2m.parseval_shift` (diagonal), `D8RowMidband8.sum_coef_mul_le_one`
  (Parseval + Cauchy–Schwarz), `D8RowB2j.lemma_OD_first` (off-diagonal `min` sum in `u`,
  using `(P2)` and `(P3)`), and `D8Windows4.step6_G` (Step 6).
-/

set_option autoImplicit false

namespace DigitSums.D8Windows7

open Finset BigOperators ClassicalIneq
open DigitSums.D8Interfaces DigitSums.D8Analytic DigitSums.D8Analytic5 DigitSums.D8Coverage
open DigitSums.D8Windows2 DigitSums.D8Windows3 DigitSums.D8Windows4
open DigitSums.D8Windows5 DigitSums.D8Windows6
open DigitSums.D8RowB2j DigitSums.D8RowB2m DigitSums.D8RowMidband8

private abbrev conj (z : ℂ) : ℂ := starRingEnd ℂ z

private theorem eC_add_int (x : ℝ) (k : ℤ) : eC (x + (k : ℤ)) = eC x := by
  rw [eC_add]
  have hk : eC (k : ℤ) = 1 := by
    unfold eC; push_cast
    rw [show 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) = (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by ring]
    exact Complex.exp_int_mul_two_pi_mul_I k
  rw [hk, mul_one]

/-! ## Part 1: `G`-function locality, `DII` link, and exact period counting -/

/-- `D8Exhaustive.G` four-point average equals `D8Windows3.DII` when `lam ≤ L`. -/
theorem G_four_eq_DII {n L lam : ℕ} (hl : lam ≤ L) (α : ℝ) (h1 h2 e : ℕ) :
    ((1 / (2 ^ lam : ℕ) : ℝ) : ℂ) * ∑ Y ∈ range (2 ^ lam),
      (D8Exhaustive.G n L lam α (Y + h1 + h2 + e) * conj (D8Exhaustive.G n L lam α (Y + h1))) *
      conj (D8Exhaustive.G n L lam α (Y + h2) * conj (D8Exhaustive.G n L lam α Y)) =
      DII α lam n h1 h2 e := by
  unfold DII
  congr 1
  apply sum_congr rfl; intro Y _
  simp only [conj, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
  unfold D8Exhaustive.G
  rw [conj_e, conj_e, ← D8Exhaustive.e_add, ← D8Exhaustive.e_add, ← D8Exhaustive.e_add]
  have hp0 : D8Exhaustive.Gphase n L lam Y = pv lam n 0 0 0 Y := by
    simpa using Gphase_eq_pv hl 0 Y
  have hp1 : D8Exhaustive.Gphase n L lam (Y + h1) = pv lam n h1 0 0 Y := Gphase_eq_pv hl h1 Y
  have hp2 : D8Exhaustive.Gphase n L lam (Y + h2) = pv lam n h2 0 0 Y := Gphase_eq_pv hl h2 Y
  have hp3 : D8Exhaustive.Gphase n L lam (Y + h1 + h2 + e) = pv lam n (h1 + h2 + e) 0 0 Y := by
    rw [show Y + h1 + h2 + e = Y + (h1 + h2 + e) by ring]; exact Gphase_eq_pv hl (h1 + h2 + e) Y
  rw [hp0, hp1, hp2, hp3]
  unfold D8Exhaustive.e eC
  congr 1
  simp only [Fin.sum_univ_four, sgII, Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast; ring

/-- Key locality of `F(y) = G_λ(y + 2^{μ₁} * c) * conj (G_λ(y))`: it depends on `y` ONLY through
`⌊y / 2^{μ₁}⌋ % 2^{λ - μ₁}` and `1[n % 2^{μ₁} < y % 2^{μ₁}]`. -/
theorem G_pair_local {n L μ₁ lam c : ℕ} (h12 : μ₁ ≤ lam) (hlL : lam ≤ L) (α : ℝ)
    (y1 y2 : ℕ) (hq : (y1 / 2 ^ μ₁) % 2 ^ (lam - μ₁) = (y2 / 2 ^ μ₁) % 2 ^ (lam - μ₁))
    (hb : (n % 2 ^ μ₁ < y1 % 2 ^ μ₁) ↔ (n % 2 ^ μ₁ < y2 % 2 ^ μ₁)) :
    D8Exhaustive.G n L lam α (y1 + 2 ^ μ₁ * c) * conj (D8Exhaustive.G n L lam α y1) =
      D8Exhaustive.G n L lam α (y2 + 2 ^ μ₁ * c) * conj (D8Exhaustive.G n L lam α y2) := by
  have hdiff : ∀ y : ℕ, D8Exhaustive.Gphase n L lam (y + 2 ^ μ₁ * c) - D8Exhaustive.Gphase n L lam y =
      ((s (((y / 2 ^ μ₁) % 2 ^ (lam - μ₁) + c) % 2 ^ (lam - μ₁)) : ℤ) -
        (s ((y / 2 ^ μ₁) % 2 ^ (lam - μ₁)) : ℤ)) -
      ((s ((((n / 2 ^ μ₁ : ℕ) : ℤ) - ((y / 2 ^ μ₁) % 2 ^ (lam - μ₁) : ℕ) - c -
          (if n % 2 ^ μ₁ < y % 2 ^ μ₁ then 1 else 0)) % (2 ^ (lam - μ₁) : ℤ)).toNat : ℤ) -
       (s ((((n / 2 ^ μ₁ : ℕ) : ℤ) - ((y / 2 ^ μ₁) % 2 ^ (lam - μ₁) : ℕ) -
          (if n % 2 ^ μ₁ < y % 2 ^ μ₁ then 1 else 0)) % (2 ^ (lam - μ₁) : ℤ)).toNat : ℤ)) := by
    intro y
    unfold D8Exhaustive.Gphase
    rw [min_eq_left hlL]
    have hpow : 2 ^ lam = 2 ^ μ₁ * 2 ^ (lam - μ₁) := by rw [← pow_add, Nat.add_sub_cancel' h12]
    set u := y % 2 ^ μ₁
    set t := (y / 2 ^ μ₁) % 2 ^ (lam - μ₁)
    have hu : u < 2 ^ μ₁ := Nat.mod_lt _ (by positivity)
    have ht : t < 2 ^ (lam - μ₁) := Nat.mod_lt _ (by positivity)
    have hymod : y % 2 ^ lam = u + 2 ^ μ₁ * t := by
      have h1 := Nat.mod_add_div y (2 ^ μ₁)
      have h2 := Nat.mod_add_div (y / 2 ^ μ₁) (2 ^ (lam - μ₁))
      have h3 : y = (u + 2 ^ μ₁ * t) + 2 ^ lam * (y / 2 ^ μ₁ / 2 ^ (lam - μ₁)) := by
        calc y = u + 2 ^ μ₁ * (y / 2 ^ μ₁) := h1.symm
          _ = u + 2 ^ μ₁ * (t + 2 ^ (lam - μ₁) * (y / 2 ^ μ₁ / 2 ^ (lam - μ₁))) := by congr 2; exact h2.symm
          _ = (u + 2 ^ μ₁ * t) + (2 ^ μ₁ * 2 ^ (lam - μ₁)) * (y / 2 ^ μ₁ / 2 ^ (lam - μ₁)) := by ring
          _ = (u + 2 ^ μ₁ * t) + 2 ^ lam * (y / 2 ^ μ₁ / 2 ^ (lam - μ₁)) := by rw [← hpow]
      have hlt : u + 2 ^ μ₁ * t < 2 ^ lam := by rw [hpow]; nlinarith
      conv_lhs => rw [h3]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
    have hycmod : (y + 2 ^ μ₁ * c) % 2 ^ lam = u + 2 ^ μ₁ * ((t + c) % 2 ^ (lam - μ₁)) := by
      have h1 : (y + 2 ^ μ₁ * c) % 2 ^ lam = (y % 2 ^ lam + 2 ^ μ₁ * c) % 2 ^ lam := by
        simp only [Nat.add_mod, Nat.mod_mod]
      rw [h1, hymod]
      have h2 := Nat.mod_add_div (t + c) (2 ^ (lam - μ₁))
      have h3 : u + 2 ^ μ₁ * t + 2 ^ μ₁ * c =
          (u + 2 ^ μ₁ * ((t + c) % 2 ^ (lam - μ₁))) + 2 ^ lam * ((t + c) / 2 ^ (lam - μ₁)) := by
        rw [hpow]; nlinarith
      have hlt : u + 2 ^ μ₁ * ((t + c) % 2 ^ (lam - μ₁)) < 2 ^ lam := by
        have := Nat.mod_lt (t + c) (by positivity : 0 < 2 ^ (lam - μ₁))
        rw [hpow]; nlinarith
      rw [h3, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
    have hs1 : s (y % 2 ^ lam) = s u + s t := by
      rw [hymod, D8Exhaustive.s_add_two_pow_mul μ₁ u t hu]
    have hs2 : s ((y + 2 ^ μ₁ * c) % 2 ^ lam) = s u + s ((t + c) % 2 ^ (lam - μ₁)) := by
      rw [hycmod, D8Exhaustive.s_add_two_pow_mul μ₁ u _ hu]
    have hsub : ∀ k : ℕ, D8Exhaustive.sQ lam ((n : ℤ) - ((y + 2 ^ μ₁ * k : ℕ) : ℤ)) =
        s ((((n % 2 ^ μ₁ : ℕ) : ℤ) - (u : ℤ)) % (2 ^ μ₁ : ℤ)).toNat +
        s ((((n / 2 ^ μ₁ : ℕ) : ℤ) - (t : ℤ) - (k : ℤ) -
          (if n % 2 ^ μ₁ < u then 1 else 0)) % (2 ^ (lam - μ₁) : ℤ)).toNat := by
      intro k
      unfold D8Exhaustive.sQ
      set n0 := n % 2 ^ μ₁
      set n1 := n / 2 ^ μ₁
      set b : ℤ := if n0 < u then 1 else 0
      set lo : ℤ := ((n0 : ℤ) - (u : ℤ)) % (2 ^ μ₁ : ℤ)
      set hi : ℤ := ((n1 : ℤ) - (t : ℤ) - (k : ℤ) - b) % (2 ^ (lam - μ₁) : ℤ)
      have hlo_nn : 0 ≤ lo := Int.emod_nonneg _ (by positivity)
      have hlo_lt : lo < (2 ^ μ₁ : ℤ) := Int.emod_lt_of_pos _ (by positivity)
      have hhi_nn : 0 ≤ hi := Int.emod_nonneg _ (by positivity)
      have hhi_lt : hi < (2 ^ (lam - μ₁) : ℤ) := Int.emod_lt_of_pos _ (by positivity)
      have hlo_eq : (n0 : ℤ) - (u : ℤ) = lo - b * (2 ^ μ₁ : ℤ) := by
        have hn0_lt : n0 < 2 ^ μ₁ := Nat.mod_lt _ (by positivity)
        have hn0_Z : (n0 : ℤ) < (2 ^ μ₁ : ℤ) := by exact_mod_cast hn0_lt
        have hu_Z : (u : ℤ) < (2 ^ μ₁ : ℤ) := by exact_mod_cast hu
        by_cases hlt : n0 < u
        · simp only [b, hlt, ↓reduceIte, one_mul, lo]
          have h2 : ((n0 : ℤ) - (u : ℤ)) % (2 ^ μ₁ : ℤ) = (n0 : ℤ) - (u : ℤ) + (2 ^ μ₁ : ℤ) := by
            rw [← Int.add_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]
          omega
        · simp only [b, hlt, ↓reduceIte, zero_mul, sub_zero, lo]
          rw [Int.emod_eq_of_lt (by omega) (by omega)]
      have hdiv_n : (n : ℤ) = (n0 : ℤ) + (2 ^ μ₁ : ℤ) * (n1 : ℤ) := by
        have := Nat.mod_add_div n (2 ^ μ₁); exact_mod_cast this.symm
      have hdiv_y : (y : ℤ) % (2 ^ lam : ℤ) = (u : ℤ) + (2 ^ μ₁ : ℤ) * (t : ℤ) := by
        have : (y : ℤ) % (2 ^ lam : ℤ) = ((y % 2 ^ lam : ℕ) : ℤ) := by push_cast; rfl
        rw [this, hymod]; push_cast; rfl
      have hcong : ((n : ℤ) - ((y + 2 ^ μ₁ * k : ℕ) : ℤ)) % (2 ^ lam : ℤ) = lo + (2 ^ μ₁ : ℤ) * hi := by
        have hlt_tot : lo + (2 ^ μ₁ : ℤ) * hi < (2 ^ lam : ℤ) := by
          rw [show (2 ^ lam : ℤ) = (2 ^ μ₁ : ℤ) * (2 ^ (lam - μ₁) : ℤ) by exact_mod_cast hpow]
          nlinarith
        have hnn_tot : 0 ≤ lo + (2 ^ μ₁ : ℤ) * hi := by positivity
        have hdvd : (2 ^ lam : ℤ) ∣ (((n : ℤ) - ((y + 2 ^ μ₁ * k : ℕ) : ℤ)) - (lo + (2 ^ μ₁ : ℤ) * hi)) := by
          have hy_q : ∃ qy : ℤ, (y : ℤ) = (u : ℤ) + (2 ^ μ₁ : ℤ) * (t : ℤ) + (2 ^ lam : ℤ) * qy := by
            refine ⟨(y : ℤ) / (2 ^ lam : ℤ), ?_⟩
            have := Int.emod_add_mul_ediv (y : ℤ) (2 ^ lam : ℤ)
            linarith [hdiv_y]
          obtain ⟨qy, hqy⟩ := hy_q
          have hhi_q : ∃ qh : ℤ, (n1 : ℤ) - (t : ℤ) - (k : ℤ) - b - hi = (2 ^ (lam - μ₁) : ℤ) * qh := by
            refine ⟨((n1 : ℤ) - (t : ℤ) - (k : ℤ) - b) / (2 ^ (lam - μ₁) : ℤ), ?_⟩
            have := Int.emod_add_mul_ediv ((n1 : ℤ) - (t : ℤ) - (k : ℤ) - b) (2 ^ (lam - μ₁) : ℤ)
            dsimp only [hi]; linarith
          obtain ⟨qh, hqh⟩ := hhi_q
          refine ⟨qh - qy, ?_⟩
          have hpowZ : (2 ^ lam : ℤ) = (2 ^ μ₁ : ℤ) * (2 ^ (lam - μ₁) : ℤ) := by exact_mod_cast hpow
          push_cast
          calc (n : ℤ) - ((y : ℤ) + (2 ^ μ₁ : ℤ) * (k : ℤ)) - (lo + (2 ^ μ₁ : ℤ) * hi)
              = ((n0 : ℤ) - (u : ℤ) - lo) + (2 ^ μ₁ : ℤ) * ((n1 : ℤ) - (t : ℤ) - (k : ℤ) - hi) - (2 ^ lam : ℤ) * qy := by
                rw [hdiv_n, hqy]; ring
            _ = (2 ^ μ₁ : ℤ) * ((n1 : ℤ) - (t : ℤ) - (k : ℤ) - b - hi) - (2 ^ lam : ℤ) * qy := by
                rw [hlo_eq]; ring
            _ = (2 ^ lam : ℤ) * (qh - qy) := by rw [hqh, hpowZ]; ring
        obtain ⟨q, hq⟩ := hdvd
        have heq : (n : ℤ) - ((y + 2 ^ μ₁ * k : ℕ) : ℤ) = lo + (2 ^ μ₁ : ℤ) * hi + (2 ^ lam : ℤ) * q := by linarith
        rw [heq, Int.add_mul_emod_self_left, Int.emod_eq_of_lt hnn_tot hlt_tot]
      rw [hcong]
      have htoNat : (lo + (2 ^ μ₁ : ℤ) * hi).toNat = lo.toNat + 2 ^ μ₁ * hi.toNat := by
        have hnn_all : 0 ≤ lo + (2 ^ μ₁ : ℤ) * hi := by positivity
        zify [hnn_all, hlo_nn, hhi_nn]
        rw [Int.toNat_of_nonneg hnn_all, Int.toNat_of_nonneg hlo_nn, Int.toNat_of_nonneg hhi_nn]
      have hlo_nat : lo.toNat < 2 ^ μ₁ := by
        have : (lo.toNat : ℤ) < (2 ^ μ₁ : ℤ) := by rw [Int.toNat_of_nonneg hlo_nn]; exact hlo_lt
        exact_mod_cast this
      rw [htoNat, D8Exhaustive.s_add_two_pow_mul μ₁ lo.toNat hi.toNat hlo_nat]
    have hsub0 := hsub 0
    simp only [mul_zero, add_zero, Nat.cast_zero, sub_zero] at hsub0
    have hsubc := hsub c
    rw [hs1, hs2, hsub0, hsubc]; push_cast; ring
  unfold D8Exhaustive.G
  simp only [conj, conj_e, ← D8Exhaustive.e_add]
  congr 1
  have hEq : D8Exhaustive.Gphase n L lam (y1 + 2 ^ μ₁ * c) - D8Exhaustive.Gphase n L lam y1 =
      D8Exhaustive.Gphase n L lam (y2 + 2 ^ μ₁ * c) - D8Exhaustive.Gphase n L lam y2 := by
    rw [hdiff y1, hdiff y2, hq]; simp only [hb]
  calc α * (D8Exhaustive.Gphase n L lam (y1 + 2 ^ μ₁ * c) : ℝ) + -(α * (D8Exhaustive.Gphase n L lam y1 : ℝ))
      = α * ((D8Exhaustive.Gphase n L lam (y1 + 2 ^ μ₁ * c) - D8Exhaustive.Gphase n L lam y1 : ℤ) : ℝ) := by push_cast; ring
    _ = α * ((D8Exhaustive.Gphase n L lam (y2 + 2 ^ μ₁ * c) - D8Exhaustive.Gphase n L lam y2 : ℤ) : ℝ) := by rw [hEq]
    _ = _ := by push_cast; ring

/-- Exact period-based count of `u ∈ Ioc U (2 * U)` with `dist_mod (2^μ₁) (u * v - a) < T` when
`2^μ₁ ∣ U` and `v > 0`: at most `U * (2 * T / 2^μ₁ + 2^{v₂(v)} / 2^μ₁)`. -/
theorem card_u_dist_mod_lt (μ₁ U T v : ℕ) (a : ℤ) (hv : 0 < v) (hdiv : 2 ^ μ₁ ∣ U) (hT : T ≤ 2 ^ μ₁) :
    (((Ioc U (2 * U)).filter (fun u : ℕ =>
        ((u : ℤ) * (v : ℤ) - a) % (2 ^ μ₁ : ℤ) < (T : ℤ) ∨
        (2 ^ μ₁ : ℤ) - (T : ℤ) < ((u : ℤ) * (v : ℤ) - a) % (2 ^ μ₁ : ℤ))).card : ℝ) ≤
      (U : ℝ) * (2 * (T : ℝ) / ((2 ^ μ₁ : ℕ) : ℝ) + ((2 ^ (v.factorization 2) : ℕ) : ℝ) / ((2 ^ μ₁ : ℕ) : ℝ)) := by
  set M := 2 ^ μ₁
  set t := v.factorization 2
  by_cases ht : μ₁ ≤ t
  · have hge1 : (1 : ℝ) ≤ ((2 ^ t : ℕ) : ℝ) / (M : ℝ) := by
      rw [one_le_div (by positivity : (0 : ℝ) < M)]
      exact_mod_cast Nat.pow_le_pow_right (by norm_num) ht
    have hc : (((Ioc U (2 * U)).filter (fun u : ℕ =>
        ((u : ℤ) * (v : ℤ) - a) % (2 ^ μ₁ : ℤ) < (T : ℤ) ∨
        (2 ^ μ₁ : ℤ) - (T : ℤ) < ((u : ℤ) * (v : ℤ) - a) % (2 ^ μ₁ : ℤ))).card : ℝ) ≤ (U : ℝ) := by
      have h1 : ((Ioc U (2 * U)).filter (fun u : ℕ =>
          ((u : ℤ) * (v : ℤ) - a) % (2 ^ μ₁ : ℤ) < (T : ℤ) ∨
          (2 ^ μ₁ : ℤ) - (T : ℤ) < ((u : ℤ) * (v : ℤ) - a) % (2 ^ μ₁ : ℤ))).card ≤ (Ioc U (2 * U)).card := card_le_card (filter_subset _ _)
      have := h1.trans (by rw [Nat.card_Ioc]; omega : (Ioc U (2 * U)).card ≤ U)
      exact_mod_cast this
    nlinarith [show (0 : ℝ) ≤ 2 * (T : ℝ) / (M : ℝ) by positivity, Nat.cast_nonneg (α := ℝ) U]
  · push Not at ht
    set P := 2 ^ (μ₁ - t)
    have hPpos : 0 < P := by positivity
    have hMP : M = 2 ^ t * P := by simp only [M, P, ← pow_add]; congr 1; omega
    obtain ⟨K, hK⟩ := hdiv
    have hUP : U = P * (2 ^ t * K) := by rw [hK, hMP]; ring
    set Q := 2 ^ t * K
    have hv_split : v = 2 ^ t * (v / 2 ^ t) := (Nat.mul_div_cancel' (Nat.ordProj_dvd v 2)).symm
    set v' := v / 2 ^ t
    have hv'_odd : v' % 2 = 1 := by
      have hne : v ≠ 0 := by omega
      have hndvd : ¬ 2 ^ (t + 1) ∣ v := by
        intro h; have := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hne).1 h; omega
      by_contra hev
      have h2 : 2 ∣ v' := by omega
      obtain ⟨w, hw⟩ := h2
      apply hndvd; refine ⟨w, ?_⟩; rw [hv_split, hw, pow_succ]; ring
    set badR : Finset ℕ := (range P).filter (fun k : ℕ =>
      ((k : ℤ) * (2 ^ t : ℤ) - a) % (M : ℤ) < (T : ℤ) ∨
      (M : ℤ) - (T : ℤ) < ((k : ℤ) * (2 ^ t : ℤ) - a) % (M : ℤ))
    have hbadR_tight : badR.card ≤ (2 * T) / 2 ^ t + 1 := by
      by_cases hT0 : T = 0
      · subst hT0
        have : badR = ∅ := by
          rw [filter_eq_empty_iff]; intro k _; simp only [Nat.cast_zero, sub_zero, not_or, not_lt]
          exact ⟨Int.emod_nonneg _ (by positivity), (Int.emod_lt_of_pos _ (by positivity)).le⟩
        rw [this, card_empty]; exact Nat.zero_le _
      set a' := a - ((T - 1 : ℕ) : ℤ)
      set r0 := ((-a') % (2 ^ t : ℤ)).toNat
      let ψ : ℕ → ℕ := fun k => ((((k : ℤ) * (2 ^ t : ℤ) - a') % (M : ℤ)).toNat) / 2 ^ t
      have hψ_inj : Set.InjOn ψ (badR : Set ℕ) := by
        intro k1 hk1 k2 hk2 heq
        have hk1' := mem_range.1 (mem_filter.1 hk1).1
        have hk2' := mem_range.1 (mem_filter.1 hk2).1
        have hmod_eq : ∀ k : ℕ, ((((k : ℤ) * (2 ^ t : ℤ) - a') % (M : ℤ)).toNat) % 2 ^ t = r0 := by
          intro k
          have hnn : 0 ≤ ((k : ℤ) * (2 ^ t : ℤ) - a') % (M : ℤ) := Int.emod_nonneg _ (by positivity)
          have hdvd : (2 ^ t : ℤ) ∣ (M : ℤ) := ⟨P, by exact_mod_cast hMP⟩
          have h1 : (((k : ℤ) * (2 ^ t : ℤ) - a') % (M : ℤ)) % (2 ^ t : ℤ) = (-a') % (2 ^ t : ℤ) := by
            rw [Int.emod_emod_of_dvd _ hdvd, sub_eq_add_neg, Int.mul_comm, Int.mul_add_emod_self_left]
          have hnn2 : 0 ≤ (-a') % (2 ^ t : ℤ) := Int.emod_nonneg _ (by positivity)
          have h2 : ((((((k : ℤ) * (2 ^ t : ℤ) - a') % (M : ℤ)).toNat % 2 ^ t : ℕ) : ℤ)) =
              ((r0 : ℕ) : ℤ) := by
            rw [Int.natCast_emod, Int.toNat_of_nonneg hnn, show ((2 ^ t : ℕ) : ℤ) = (2 ^ t : ℤ) by push_cast; rfl, h1,
              show (r0 : ℤ) = (-a') % (2 ^ t : ℤ) from Int.toNat_of_nonneg hnn2]
          exact_mod_cast h2
        have hval : ((((k1 : ℤ) * (2 ^ t : ℤ) - a') % (M : ℤ)).toNat) =
            ((((k2 : ℤ) * (2 ^ t : ℤ) - a') % (M : ℤ)).toNat) := by
          have h1 := Nat.div_add_mod ((((k1 : ℤ) * (2 ^ t : ℤ) - a') % (M : ℤ)).toNat) (2 ^ t)
          have h2 := Nat.div_add_mod ((((k2 : ℤ) * (2 ^ t : ℤ) - a') % (M : ℤ)).toNat) (2 ^ t)
          dsimp only [ψ] at heq; rw [hmod_eq k1, heq] at h1; rw [hmod_eq k2] at h2; omega
        have hnn1 : 0 ≤ ((k1 : ℤ) * (2 ^ t : ℤ) - a') % (M : ℤ) := Int.emod_nonneg _ (by positivity)
        have hnn2 : 0 ≤ ((k2 : ℤ) * (2 ^ t : ℤ) - a') % (M : ℤ) := Int.emod_nonneg _ (by positivity)
        have hZ : ((k1 : ℤ) * (2 ^ t : ℤ) - a') % (M : ℤ) = ((k2 : ℤ) * (2 ^ t : ℤ) - a') % (M : ℤ) := by omega
        have hdvd : (M : ℤ) ∣ (((k1 : ℤ) - (k2 : ℤ)) * (2 ^ t : ℤ)) := by
          have := Int.emod_eq_emod_iff_emod_sub_eq_zero.1 hZ
          rw [show ((k1 : ℤ) * (2 ^ t : ℤ) - a') - ((k2 : ℤ) * (2 ^ t : ℤ) - a') = ((k1 : ℤ) - (k2 : ℤ)) * (2 ^ t : ℤ) by ring] at this
          exact Int.dvd_of_emod_eq_zero this
        have hPdvd : (P : ℤ) ∣ ((k1 : ℤ) - (k2 : ℤ)) := by
          rw [show (M : ℤ) = (2 ^ t : ℤ) * (P : ℤ) by exact_mod_cast hMP] at hdvd
          obtain ⟨q, hq⟩ := hdvd
          refine ⟨q, ?_⟩
          have h2t : (0 : ℤ) < 2 ^ t := by positivity
          nlinarith
        obtain ⟨q, hq⟩ := hPdvd
        have hk1Z : (k1 : ℤ) < (P : ℤ) := by exact_mod_cast hk1'
        have hk2Z : (k2 : ℤ) < (P : ℤ) := by exact_mod_cast hk2'
        have hq0 : q = 0 := by nlinarith
        rw [hq0, mul_zero] at hq; omega
      have hψ_sub : badR.image ψ ⊆ range ((2 * T) / 2 ^ t + 1) := by
        intro y hy; obtain ⟨k, hk, rfl⟩ := mem_image.1 hy
        have hcond := (mem_filter.1 hk).2
        have hnn : 0 ≤ ((k : ℤ) * (2 ^ t : ℤ) - a) % (M : ℤ) := Int.emod_nonneg _ (by positivity)
        have hlt : ((k : ℤ) * (2 ^ t : ℤ) - a) % (M : ℤ) < (M : ℤ) := Int.emod_lt_of_pos _ (by positivity)
        have hshift : ((k : ℤ) * (2 ^ t : ℤ) - a') % (M : ℤ) =
            ((((k : ℤ) * (2 ^ t : ℤ) - a) % (M : ℤ)) + ((T - 1 : ℕ) : ℤ)) % (M : ℤ) := by
          simp only [a']; rw [show (k : ℤ) * (2 ^ t : ℤ) - (a - ((T - 1 : ℕ) : ℤ)) =
            ((k : ℤ) * (2 ^ t : ℤ) - a) + ((T - 1 : ℕ) : ℤ) by ring]
          simp only [Int.add_emod, Int.emod_emod]
        have hlt2T : (((k : ℤ) * (2 ^ t : ℤ) - a') % (M : ℤ)).toNat < 2 * T := by
          rw [hshift]
          rcases hcond with h1 | h2
          · by_cases hltM : ((k : ℤ) * (2 ^ t : ℤ) - a) % (M : ℤ) + ((T - 1 : ℕ) : ℤ) < (M : ℤ)
            · rw [Int.emod_eq_of_lt (by omega) hltM]; omega
            · have : (((k : ℤ) * (2 ^ t : ℤ) - a) % (M : ℤ) + ((T - 1 : ℕ) : ℤ)) % (M : ℤ) < (M : ℤ) :=
                Int.emod_lt_of_pos _ (by positivity)
              omega
          · have h2' : 0 ≤ ((k : ℤ) * (2 ^ t : ℤ) - a) % (M : ℤ) + ((T - 1 : ℕ) : ℤ) - (M : ℤ) := by omega
            have h3 : ((((k : ℤ) * (2 ^ t : ℤ) - a) % (M : ℤ)) + ((T - 1 : ℕ) : ℤ)) % (M : ℤ) =
                ((k : ℤ) * (2 ^ t : ℤ) - a) % (M : ℤ) + ((T - 1 : ℕ) : ℤ) - (M : ℤ) := by
              rw [← Int.sub_emod_right, Int.emod_eq_of_lt h2' (by omega)]
            rw [h3]; omega
        rw [mem_range]; dsimp only [ψ]
        exact Nat.lt_succ_of_le (Nat.div_le_div_right hlt2T.le)
      rw [← card_image_of_injOn hψ_inj]
      exact (card_le_card hψ_sub).trans (by rw [card_range])
    have hcount_eq : ((Ioc U (2 * U)).filter (fun u : ℕ =>
        ((u : ℤ) * (v : ℤ) - a) % (M : ℤ) < (T : ℤ) ∨
        (M : ℤ) - (T : ℤ) < ((u : ℤ) * (v : ℤ) - a) % (M : ℤ))).card = Q * badR.card := by
      have hbij : ((Ioc U (2 * U)).filter (fun u : ℕ =>
          ((u : ℤ) * (v : ℤ) - a) % (M : ℤ) < (T : ℤ) ∨
          (M : ℤ) - (T : ℤ) < ((u : ℤ) * (v : ℤ) - a) % (M : ℤ))).card =
          (range Q ×ˢ badR).card := by
        refine Finset.card_bij (fun (u : ℕ) _ => ((u - (U + 1)) / P, (u * v') % P)) ?_ ?_ ?_
        · intro u hu; simp only [mem_filter, mem_Ioc] at hu
          simp only [mem_product, mem_range, badR, mem_filter]
          refine ⟨(Nat.div_lt_iff_lt_mul hPpos).2 (by rw [mul_comm, ← hUP]; omega), Nat.mod_lt _ hPpos, ?_⟩
          have hmod_eq : (((u * v') % P : ℕ) : ℤ) * (2 ^ t : ℤ) ≡ (u : ℤ) * (v : ℤ) [ZMOD (M : ℤ)] := by
            rw [Int.modEq_iff_dvd]
            have h1 : (u : ℤ) * (v : ℤ) = ((u * v' : ℕ) : ℤ) * (2 ^ t : ℤ) := by
              rw [hv_split]; push_cast; ring
            rw [h1, ← sub_mul, show (M : ℤ) = (P : ℤ) * (2 ^ t : ℤ) by exact_mod_cast (by rw [hMP, mul_comm])]
            apply mul_dvd_mul_right
            exact Int.modEq_iff_dvd.1 (by exact_mod_cast Nat.mod_modEq (u * v') P)
          have hmod2 : ((((u * v') % P : ℕ) : ℤ) * (2 ^ t : ℤ) - a) % (M : ℤ) =
              ((u : ℤ) * (v : ℤ) - a) % (M : ℤ) := Int.ModEq.sub_right a hmod_eq
          rw [hmod2]; exact hu.2
        · intro u1 hu1 u2 hu2 heq
          simp only [mem_filter, mem_Ioc] at hu1 hu2
          have hq : (u1 - (U + 1)) / P = (u2 - (U + 1)) / P := congrArg Prod.fst heq
          have hr : (u1 * v') % P = (u2 * v') % P := congrArg Prod.snd heq
          have hcop : Nat.Coprime v' P := (Nat.coprime_pow_right_iff (by omega : 0 < μ₁ - t) v' 2).2
            (Nat.coprime_two_right.2 (Nat.odd_iff.2 hv'_odd))
          have hu_mod : u1 % P = u2 % P := Nat.ModEq.cancel_right_of_coprime hcop.symm hr
          have hsub_mod : (u1 - (U + 1)) % P = (u2 - (U + 1)) % P := by
            have h1 : (U + 1 + (u1 - (U + 1))) % P = (U + 1 + (u2 - (U + 1))) % P := by
              rw [show U + 1 + (u1 - (U + 1)) = u1 by omega, show U + 1 + (u2 - (U + 1)) = u2 by omega, hu_mod]
            have hZ : (((u1 - (U + 1) : ℕ) : ℤ) - ((u2 - (U + 1) : ℕ) : ℤ)) % (P : ℤ) = 0 := by
              have h2 : ((U + 1 + (u1 - (U + 1)) : ℕ) : ℤ) % (P : ℤ) = ((U + 1 + (u2 - (U + 1)) : ℕ) : ℤ) % (P : ℤ) := by exact_mod_cast h1
              have h3 := Int.emod_eq_emod_iff_emod_sub_eq_zero.1 h2
              rwa [show ((U + 1 + (u1 - (U + 1)) : ℕ) : ℤ) - ((U + 1 + (u2 - (U + 1)) : ℕ) : ℤ) =
                ((u1 - (U + 1) : ℕ) : ℤ) - ((u2 - (U + 1) : ℕ) : ℤ) by push_cast; ring] at h3
            have hZ' : (((u1 - (U + 1) : ℕ) : ℤ) % (P : ℤ)) = (((u2 - (U + 1) : ℕ) : ℤ) % (P : ℤ)) :=
              Int.emod_eq_emod_iff_emod_sub_eq_zero.2 hZ
            exact_mod_cast hZ'
          have hd1 := Nat.div_add_mod (u1 - (U + 1)) P
          have hd2 := Nat.div_add_mod (u2 - (U + 1)) P
          rw [hq, hsub_mod] at hd1; omega
        · intro ⟨q, k⟩ hqk
          simp only [mem_product, mem_range, badR, mem_filter] at hqk
          have hcop : Nat.Coprime v' P := (Nat.coprime_pow_right_iff (by omega : 0 < μ₁ - t) v' 2).2
            (Nat.coprime_two_right.2 (Nat.odd_iff.2 hv'_odd))
          set inv := Nat.gcdA v' P
          set rZ := (((k : ℤ) - ((U + 1 + q * P : ℕ) : ℤ) * (v' : ℤ)) * inv) % (P : ℤ)
          set r := rZ.toNat
          have hr_lt : r < P := by
            have hltZ : rZ < (P : ℤ) := Int.emod_lt_of_pos (((k : ℤ) - ((U + 1 + q * P : ℕ) : ℤ) * (v' : ℤ)) * inv) (by positivity : (0 : ℤ) < P)
            have hnnZ : 0 ≤ rZ := Int.emod_nonneg (((k : ℤ) - ((U + 1 + q * P : ℕ) : ℤ) * (v' : ℤ)) * inv) (by positivity : (P : ℤ) ≠ 0)
            omega
          set u := U + 1 + q * P + r
          have hu_mem : u ∈ Ioc U (2 * U) := by
            simp only [mem_Ioc, u]; constructor; omega
            have : (q + 1) * P ≤ Q * P := Nat.mul_le_mul_right P hqk.1
            rw [mul_comm Q P, ← hUP] at this; rw [add_mul, one_mul] at this; omega
          have hu_mod : (u * v') % P = k := by
            have hbez : (v' : ℤ) * inv ≡ 1 [ZMOD (P : ℤ)] := by
              have := Nat.gcd_eq_gcd_ab v' P
              rw [hcop.gcd_eq_one] at this
              rw [Int.modEq_iff_dvd]; refine ⟨Nat.gcdB v' P, ?_⟩; dsimp only [inv]; push_cast at this; linarith
            have h1 : (r : ℤ) * (v' : ℤ) ≡ (k : ℤ) - ((U + 1 + q * P : ℕ) : ℤ) * (v' : ℤ) [ZMOD (P : ℤ)] := by
              have hr_eq : (r : ℤ) = rZ := Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))
              rw [hr_eq]
              calc rZ * (v' : ℤ) ≡ (((k : ℤ) - ((U + 1 + q * P : ℕ) : ℤ) * (v' : ℤ)) * inv) * (v' : ℤ) [ZMOD (P : ℤ)] :=
                    Int.ModEq.mul_right _ (Int.mod_modEq _ _)
                _ = ((k : ℤ) - ((U + 1 + q * P : ℕ) : ℤ) * (v' : ℤ)) * ((v' : ℤ) * inv) := by ring
                _ ≡ ((k : ℤ) - ((U + 1 + q * P : ℕ) : ℤ) * (v' : ℤ)) * 1 [ZMOD (P : ℤ)] :=
                    Int.ModEq.mul_left _ hbez
                _ = _ := mul_one _
            have h2 : ((u * v' : ℕ) : ℤ) ≡ (k : ℤ) [ZMOD (P : ℤ)] := by
              have : ((u * v' : ℕ) : ℤ) = ((U + 1 + q * P : ℕ) : ℤ) * (v' : ℤ) + (r : ℤ) * (v' : ℤ) := by
                simp only [u]; push_cast; ring
              rw [this]; simpa using h1.add_left (((U + 1 + q * P : ℕ) : ℤ) * (v' : ℤ))
            have h3 : ((u * v' : ℕ) : ℤ) % (P : ℤ) = (k : ℤ) % (P : ℤ) := h2
            have hk_mod : (k : ℤ) % (P : ℤ) = (k : ℤ) := Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hqk.2.1)
            rw [hk_mod] at h3
            exact_mod_cast h3
          refine ⟨u, mem_filter.2 ⟨hu_mem, ?_⟩, ?_⟩
          · have hmod_eq : (((u * v') % P : ℕ) : ℤ) * (2 ^ t : ℤ) ≡ (u : ℤ) * (v : ℤ) [ZMOD (M : ℤ)] := by
              rw [Int.modEq_iff_dvd]
              have h1 : (u : ℤ) * (v : ℤ) = ((u * v' : ℕ) : ℤ) * (2 ^ t : ℤ) := by
                rw [hv_split]; push_cast; ring
              rw [h1, ← sub_mul, show (M : ℤ) = (P : ℤ) * (2 ^ t : ℤ) by exact_mod_cast (by rw [hMP, mul_comm])]
              apply mul_dvd_mul_right
              exact Int.modEq_iff_dvd.1 (by exact_mod_cast Nat.mod_modEq (u * v') P)
            have hmod2 : ((u : ℤ) * (v : ℤ) - a) % (M : ℤ) =
                ((k : ℤ) * (2 ^ t : ℤ) - a) % (M : ℤ) := by
              rw [← hu_mod]; exact (Int.ModEq.sub_right a hmod_eq).symm
            rw [hmod2]; exact hqk.2.2
          · refine Prod.ext ?_ hu_mod
            simp only [u, show U + 1 + q * P + r - (U + 1) = r + q * P by omega]
            rw [Nat.add_mul_div_right _ _ hPpos, Nat.div_eq_of_lt hr_lt, zero_add]
      rw [hbij, card_product, card_range]
    have hMcast : (2 ^ μ₁ : ℤ) = (M : ℤ) := by simp [M]
    simp_rw [hMcast]
    rw [hcount_eq]; push_cast
    have hQ : (Q : ℝ) = (U : ℝ) / (P : ℝ) := by
      rw [eq_div_iff (by positivity : (P : ℝ) ≠ 0), mul_comm]; exact_mod_cast hUP.symm
    have hbadR_R : (badR.card : ℝ) ≤ 2 * (T : ℝ) / ((2 ^ t : ℕ) : ℝ) + 1 := by
      have h1 : (badR.card : ℝ) ≤ (((2 * T) / 2 ^ t : ℕ) : ℝ) + 1 := by exact_mod_cast hbadR_tight
      have h2 : (((2 * T) / 2 ^ t : ℕ) : ℝ) ≤ 2 * (T : ℝ) / ((2 ^ t : ℕ) : ℝ) := by
        rw [le_div_iff₀ (by positivity)]; exact_mod_cast Nat.div_mul_le_self (2 * T) (2 ^ t)
      linarith
    have hMR : (M : ℝ) = ((2 ^ t : ℕ) : ℝ) * (P : ℝ) := by exact_mod_cast hMP
    calc (Q : ℝ) * (badR.card : ℝ)
        ≤ (U : ℝ) / (P : ℝ) * (2 * (T : ℝ) / ((2 ^ t : ℕ) : ℝ) + 1) := by
          rw [hQ]; exact mul_le_mul_of_nonneg_left hbadR_R (by positivity)
      _ = (U : ℝ) * (2 * (T : ℝ) / (M : ℝ) + (2 : ℝ) ^ t / (M : ℝ)) := by
          have hPne : (P : ℝ) ≠ 0 := by positivity
          have h2tne : ((2 ^ t : ℕ) : ℝ) ≠ 0 := by positivity
          rw [hMR]; push_cast; field_simp

/-! ## Part 2: Step 2 (truncation at `μ₂`) and Step 3 (van der Corput in `u`) -/

/-- Truncated correlation `T_{μ₂}(r, v) = Σ_{u ∈ I(v, r)} G_{μ₂}(u(v+dr)) conj(G_{μ₂}(uv))`. -/
noncomputable def TcorrG (U x d n L μ₂ : ℕ) (α : ℝ) (r v : ℕ) : ℂ :=
  ∑ u ∈ Ioc U (2 * U), if u * (v + d * r) ≤ x ∧ u * v ≤ x then
    D8Exhaustive.G n L μ₂ α (u * (v + d * r)) * conj (D8Exhaustive.G n L μ₂ α (u * v)) else 0

/-- **Step 2 of Proposition W**: truncation from `fNQ` to `G_{μ₂}` at `μ₂ = σ + 2ρ + 2`. -/
theorem win_step2 (L n μo μi σ ρ r : ℕ) (α : ℝ)
    (hμo : 1 ≤ μo) (hμi : 1 ≤ μi) (hP : PCond L μo μi σ ρ)
    (hr1 : 1 ≤ r) (hr2 : r < 2 ^ ρ) :
    let U := 2 ^ (μo - 1)
    let V := 2 ^ (μi - 1)
    let d := 2 ^ (σ - μo)
    let μ₂ := σ + 2 * ρ + 2
    ∑ v ∈ Ioc V (2 * V), ‖Tcorr U (n - 1) d (fNQ n L α) r v‖ ^ 2 ≤
      ∑ v ∈ Ioc V (2 * V), ‖TcorrG U (n - 1) d n L μ₂ α r v‖ ^ 2 +
      8 * (U : ℝ) ^ 2 * (V : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ)) := by
  intro U V d μ₂
  obtain ⟨⟨hμoσ, hμ₂L⟩, _, _, ⟨hρ24, _, hP4c⟩⟩ := hP
  set B := 2 ^ (σ + ρ)
  have hB_lt : ∀ u ∈ Ioc U (2 * U), u * (d * r) + 1 ≤ B := by
    intro u hu
    have hu2 : u ≤ 2 ^ μo := by
      have := (mem_Ioc.1 hu).2
      rw [show 2 * U = 2 ^ μo by simp only [U]; rw [← pow_succ', show μo - 1 + 1 = μo by omega]] at this
      exact this
    have h1 : u * (d * r) < 2 ^ μo * (d * 2 ^ ρ) :=
      Nat.mul_lt_mul_of_le_of_lt hu2 (Nat.mul_lt_mul_of_pos_left hr2 (by positivity)) (by positivity)
    have h2 : 2 ^ μo * (d * 2 ^ ρ) = B := by
      simp only [d, B, ← pow_add]; congr 1; omega
    omega
  have hpt : ∀ v ∈ Ioc V (2 * V),
      ‖Tcorr U (n - 1) d (fNQ n L α) r v‖ ^ 2 ≤
        ‖TcorrG U (n - 1) d n L μ₂ α r v‖ ^ 2 +
        4 * (U : ℝ) * (((Ioc U (2 * U)).filter (fun u => ¬ Good n μ₂ B (u * v))).card : ℝ) := by
    intro v _
    have hTle : ‖Tcorr U (n - 1) d (fNQ n L α) r v‖ ≤ (U : ℝ) := by
      calc ‖Tcorr U (n - 1) d (fNQ n L α) r v‖
          ≤ ∑ u ∈ Ioc U (2 * U), (1 : ℝ) := (norm_sum_le _ _).trans (sum_le_sum fun u _ => by
            split_ifs
            · rw [norm_mul, Complex.norm_conj, fNQ_eq_f, fNQ_eq_f, norm_f, norm_f, mul_one]
            · simp)
        _ = (U : ℝ) := by rw [sum_const, Nat.card_Ioc, show 2 * U - U = U by omega, nsmul_eq_mul, mul_one]
    have hTGle : ‖TcorrG U (n - 1) d n L μ₂ α r v‖ ≤ (U : ℝ) := by
      calc ‖TcorrG U (n - 1) d n L μ₂ α r v‖
          ≤ ∑ u ∈ Ioc U (2 * U), (1 : ℝ) := (norm_sum_le _ _).trans (sum_le_sum fun u _ => by
            split_ifs
            · rw [norm_mul, Complex.norm_conj, norm_G, norm_G, mul_one]
            · simp)
        _ = (U : ℝ) := by rw [sum_const, Nat.card_Ioc, show 2 * U - U = U by omega, nsmul_eq_mul, mul_one]
    have hdiff : ‖Tcorr U (n - 1) d (fNQ n L α) r v - TcorrG U (n - 1) d n L μ₂ α r v‖ ≤
        2 * (((Ioc U (2 * U)).filter (fun u => ¬ Good n μ₂ B (u * v))).card : ℝ) := by
      unfold Tcorr TcorrG; rw [← sum_sub_distrib]
      calc ‖∑ u ∈ Ioc U (2 * U), _‖
          ≤ ∑ u ∈ Ioc U (2 * U), (if ¬ Good n μ₂ B (u * v) then (2 : ℝ) else 0) :=
            (norm_sum_le _ _).trans (sum_le_sum fun u hu => by
              by_cases hg : Good n μ₂ B (u * v)
              · simp only [hg, not_true_eq_false, ↓reduceIte]
                split_ifs
                · have hg' : Good n μ₂ (u * (d * r) + 1) (u * v) := by
                    have hle := hB_lt u hu
                    exact ⟨lt_of_lt_of_le hg.1 (Nat.sub_le_sub_left hle _), le_trans (by exact_mod_cast hle) hg.2⟩
                  have heq := trunc_pair n L μ₂ α (u * (d * r)) (u * v) hg'
                  rw [fNQ_eq_f, fNQ_eq_f, show u * (v + d * r) = u * v + u * (d * r) by ring, heq, sub_self, norm_zero]
                · simp
              · simp only [hg, not_false_eq_true, ↓reduceIte]
                split_ifs
                · refine (norm_sub_le _ _).trans ?_
                  rw [norm_mul, Complex.norm_conj, fNQ_eq_f, fNQ_eq_f, norm_f, norm_f, mul_one,
                    norm_mul, Complex.norm_conj, norm_G, norm_G, mul_one]; norm_num
                · simp)
        _ = 2 * (((Ioc U (2 * U)).filter (fun u => ¬ Good n μ₂ B (u * v))).card : ℝ) := by
            rw [← sum_filter, sum_const, nsmul_eq_mul]; ring
    have hsq : ‖Tcorr U (n - 1) d (fNQ n L α) r v‖ ^ 2 - ‖TcorrG U (n - 1) d n L μ₂ α r v‖ ^ 2 ≤
        2 * (U : ℝ) * ‖Tcorr U (n - 1) d (fNQ n L α) r v - TcorrG U (n - 1) d n L μ₂ α r v‖ := by
      have htri : ‖Tcorr U (n - 1) d (fNQ n L α) r v‖ - ‖TcorrG U (n - 1) d n L μ₂ α r v‖ ≤
          ‖Tcorr U (n - 1) d (fNQ n L α) r v - TcorrG U (n - 1) d n L μ₂ α r v‖ := norm_sub_norm_le _ _
      have hsum : ‖Tcorr U (n - 1) d (fNQ n L α) r v‖ + ‖TcorrG U (n - 1) d n L μ₂ α r v‖ ≤ 2 * (U : ℝ) := by linarith
      have hnn : 0 ≤ ‖Tcorr U (n - 1) d (fNQ n L α) r v‖ + ‖TcorrG U (n - 1) d n L μ₂ α r v‖ := by positivity
      calc ‖Tcorr U (n - 1) d (fNQ n L α) r v‖ ^ 2 - ‖TcorrG U (n - 1) d n L μ₂ α r v‖ ^ 2
          = (‖Tcorr U (n - 1) d (fNQ n L α) r v‖ + ‖TcorrG U (n - 1) d n L μ₂ α r v‖) *
            (‖Tcorr U (n - 1) d (fNQ n L α) r v‖ - ‖TcorrG U (n - 1) d n L μ₂ α r v‖) := by ring
        _ ≤ (‖Tcorr U (n - 1) d (fNQ n L α) r v‖ + ‖TcorrG U (n - 1) d n L μ₂ α r v‖) *
            ‖Tcorr U (n - 1) d (fNQ n L α) r v - TcorrG U (n - 1) d n L μ₂ α r v‖ :=
            mul_le_mul_of_nonneg_left htri hnn
        _ ≤ 2 * (U : ℝ) * ‖Tcorr U (n - 1) d (fNQ n L α) r v - TcorrG U (n - 1) d n L μ₂ α r v‖ :=
            mul_le_mul_of_nonneg_right hsum (norm_nonneg _)
    nlinarith
  have hbad_u : ∀ u ∈ Ioc U (2 * U),
      (((Ioc V (2 * V)).filter (fun v => ¬ Good n μ₂ B (u * v))).card : ℝ) ≤
        2 * (V : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ)) := by
    intro u hu
    have hu1 : U < u := (mem_Ioc.1 hu).1
    have hu2 : u ≤ 2 * U := (mem_Ioc.1 hu).2
    have hupos : 0 < u := by have : 1 ≤ U := Nat.one_le_two_pow; omega
    have hcount_int : ∀ a : ℤ,
        (((Ioc V (2 * V)).filter (fun v : ℕ => (((u : ℤ) * (v : ℤ) - a) % (2 ^ μ₂ : ℤ)) < (B : ℤ))).card : ℝ) ≤
          (V : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ)) := by
      intro a
      set M2 := 2 ^ μ₂
      set qmin : ℤ := ((u : ℤ) * (V : ℤ) - a) / (M2 : ℤ)
      set qmax : ℤ := ((u : ℤ) * ((2 * V : ℕ) : ℤ) - a) / (M2 : ℤ)
      have hq_sub : ∀ v ∈ Ioc V (2 * V),
          ((u : ℤ) * (v : ℤ) - a) / (M2 : ℤ) ∈ Icc qmin qmax := by
        intro v hv; simp only [mem_Ioc] at hv; simp only [mem_Icc]
        exact ⟨Int.ediv_le_ediv (by positivity) (by nlinarith), Int.ediv_le_ediv (by positivity) (by push_cast; nlinarith)⟩
      have hfiber : ∀ q : ℤ,
          (((Ioc V (2 * V)).filter (fun v : ℕ =>
            ((u : ℤ) * (v : ℤ) - a) / (M2 : ℤ) = q ∧
            ((u : ℤ) * (v : ℤ) - a) % (M2 : ℤ) < (B : ℤ))).card) ≤ B / u + 1 := by
        intro q
        set S : Finset ℕ := (Ioc V (2 * V)).filter (fun v : ℕ =>
          ((u : ℤ) * (v : ℤ) - a) / (M2 : ℤ) = q ∧
          ((u : ℤ) * (v : ℤ) - a) % (M2 : ℤ) < (B : ℤ))
        by_cases hne : S.Nonempty
        · set vmin : ℕ := S.min' hne
          have hsub : S ⊆ Icc vmin (vmin + B / u) := by
            intro v hv
            have hge : vmin ≤ v := Finset.min'_le S v hv
            have hv1 : ((u : ℤ) * (vmin : ℤ) - a) / (M2 : ℤ) = q ∧ ((u : ℤ) * (vmin : ℤ) - a) % (M2 : ℤ) < (B : ℤ) :=
              (mem_filter.1 (Finset.min'_mem S hne)).2
            have hv2 := (mem_filter.1 hv).2
            have hdiv1 := Int.emod_add_mul_ediv ((u : ℤ) * (vmin : ℤ) - a) (M2 : ℤ)
            have hdiv2 := Int.emod_add_mul_ediv ((u : ℤ) * (v : ℤ) - a) (M2 : ℤ)
            have hnn1 : 0 ≤ ((u : ℤ) * (vmin : ℤ) - a) % (M2 : ℤ) := Int.emod_nonneg _ (by positivity)
            have hdiff : (u : ℤ) * ((v - vmin : ℕ) : ℤ) < (B : ℤ) := by
              rw [Nat.cast_sub hge, mul_sub]; rw [hv1.1] at hdiv1; rw [hv2.1] at hdiv2; linarith [hv1.2, hv2.2, hnn1]
            have hdiffN : u * (v - vmin) < B := by exact_mod_cast hdiff
            have hle : v - vmin ≤ B / u := (Nat.le_div_iff_mul_le hupos).2 (by rw [mul_comm]; omega)
            simp only [mem_Icc]; omega
          exact (card_le_card hsub).trans (by rw [Nat.card_Icc, add_assoc, Nat.add_sub_cancel_left])
        · rw [Finset.not_nonempty_iff_eq_empty.1 hne, card_empty]; exact Nat.zero_le _
      have hcard_le : ((Ioc V (2 * V)).filter (fun v : ℕ => (((u : ℤ) * (v : ℤ) - a) % (M2 : ℤ)) < (B : ℤ))).card ≤
          (Icc qmin qmax).card * (B / u + 1) := by
        have hbi : (Ioc V (2 * V)).filter (fun v : ℕ => (((u : ℤ) * (v : ℤ) - a) % (M2 : ℤ)) < (B : ℤ)) ⊆
            (Icc qmin qmax).biUnion (fun q => (Ioc V (2 * V)).filter (fun v : ℕ =>
              ((u : ℤ) * (v : ℤ) - a) / (M2 : ℤ) = q ∧
              ((u : ℤ) * (v : ℤ) - a) % (M2 : ℤ) < (B : ℤ))) := by
          intro v hv; simp only [mem_filter] at hv; rw [mem_biUnion]
          exact ⟨((u : ℤ) * (v : ℤ) - a) / (M2 : ℤ), hq_sub v hv.1, mem_filter.2 ⟨hv.1, rfl, hv.2⟩⟩
        calc _ ≤ ∑ q ∈ Icc qmin qmax, ((Ioc V (2 * V)).filter (fun v : ℕ =>
                ((u : ℤ) * (v : ℤ) - a) / (M2 : ℤ) = q ∧
                ((u : ℤ) * (v : ℤ) - a) % (M2 : ℤ) < (B : ℤ))).card := (card_le_card hbi).trans card_biUnion_le
          _ ≤ ∑ _q ∈ Icc qmin qmax, (B / u + 1) := sum_le_sum fun q _ => hfiber q
          _ = (Icc qmin qmax).card * (B / u + 1) := by rw [sum_const, smul_eq_mul]
      have hqcard : ((Icc qmin qmax).card : ℝ) ≤ (u : ℝ) * (V : ℝ) / (M2 : ℝ) + 2 := by
        have h1 : qmax - qmin ≤ ((u * V / M2 : ℕ) : ℤ) + 1 := by
          have hd1 := Int.emod_add_mul_ediv ((u : ℤ) * (V : ℤ) - a) (M2 : ℤ)
          have hd2 := Int.emod_add_mul_ediv ((u : ℤ) * ((2 * V : ℕ) : ℤ) - a) (M2 : ℤ)
          have hm1 : ((u : ℤ) * (V : ℤ) - a) % (M2 : ℤ) < (M2 : ℤ) := Int.emod_lt_of_pos _ (by positivity)
          have hm2 : 0 ≤ ((u : ℤ) * ((2 * V : ℕ) : ℤ) - a) % (M2 : ℤ) := Int.emod_nonneg _ (by positivity)
          have hdm : ((u * V % M2 : ℕ) : ℤ) + (M2 : ℤ) * ((u * V / M2 : ℕ) : ℤ) = (u : ℤ) * (V : ℤ) := by
            have := Nat.mod_add_div (u * V) M2; exact_mod_cast this
          have hMpos : (0 : ℤ) < M2 := by positivity
          have hmm : ((u * V % M2 : ℕ) : ℤ) < (M2 : ℤ) := by exact_mod_cast Nat.mod_lt (u * V) (by positivity)
          have hmul_lt : (M2 : ℤ) * (qmax - qmin) < (M2 : ℤ) * (((u * V / M2 : ℕ) : ℤ) + 2) := by
            have h2V : ((2 * V : ℕ) : ℤ) = 2 * (V : ℤ) := by push_cast; ring
            have hu2V : (u : ℤ) * (2 * (V : ℤ)) = 2 * ((u : ℤ) * (V : ℤ)) := by ring
            dsimp only [qmin, qmax]; rw [h2V, hu2V] at hd2 hm2 ⊢; linarith
          nlinarith
        have hqle : qmin ≤ qmax := Int.ediv_le_ediv (by positivity) (by push_cast; nlinarith)
        have hcZ : ((Icc qmin qmax).card : ℤ) = qmax + 1 - qmin := by
          rw [Int.card_Icc]; omega
        have hdivR : ((u * V / M2 : ℕ) : ℝ) ≤ (u : ℝ) * (V : ℝ) / (M2 : ℝ) := by
          rw [le_div_iff₀ (by positivity)]
          have : (u * V / M2) * M2 ≤ u * V := Nat.div_mul_le_self (u * V) M2
          exact_mod_cast this
        have h1R : ((Icc qmin qmax).card : ℝ) ≤ ((u * V / M2 : ℕ) : ℝ) + 2 := by
          have : ((Icc qmin qmax).card : ℤ) ≤ ((u * V / M2 : ℕ) : ℤ) + 2 := by omega
          exact_mod_cast this
        linarith
      have hBu : ((B / u + 1 : ℕ) : ℝ) ≤ 2 * (B : ℝ) / (u : ℝ) := by
        have h1 : (B / u : ℕ) ≥ 1 := by
          apply Nat.div_pos _ hupos
          have : 2 * U = 2 ^ μo := by simp only [U]; rw [← pow_succ', show μo - 1 + 1 = μo by omega]
          have : 2 ^ μo ≤ B := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        have h2 : ((B / u : ℕ) : ℝ) ≤ (B : ℝ) / (u : ℝ) := by
          rw [le_div_iff₀ (by positivity)]; exact_mod_cast Nat.div_mul_le_self B u
        have h3 : (1 : ℝ) ≤ (B : ℝ) / (u : ℝ) := (by exact_mod_cast h1 : (1 : ℝ) ≤ ((B / u : ℕ) : ℝ)).trans h2
        rw [Nat.cast_add, Nat.cast_one]
        linarith [h2, h3, show 2 * (B : ℝ) / (u : ℝ) = (B : ℝ) / (u : ℝ) + (B : ℝ) / (u : ℝ) by ring]
      have hB_M2 : (B : ℝ) / (M2 : ℝ) = (2 : ℝ) ^ (-(ρ : ℝ)) / 4 := by
        simp only [B, M2, μ₂]
        have : ((2 ^ (σ + 2 * ρ + 2) : ℕ) : ℝ) = (2 : ℝ) ^ (σ + ρ) * (2 : ℝ) ^ ρ * 4 := by
          push_cast; rw [← pow_add, show σ + ρ + ρ = σ + 2 * ρ by omega, pow_succ, pow_succ]; ring
        rw [this, Nat.cast_pow, Nat.cast_ofNat, Real.rpow_neg (by norm_num), Real.rpow_natCast]; field_simp
      have hB_u : 4 * (B : ℝ) / (u : ℝ) ≤ (V : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ)) / 2 := by
        have hu_ge : (U : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu1.le
        have h1 : 4 * (B : ℝ) / (u : ℝ) ≤ 4 * (B : ℝ) / (U : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hu_ge
        refine h1.trans ?_
        rw [div_le_iff₀ (by positivity)]
        have h2 : 4 * (B : ℝ) ≤ (V : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ)) / 2 * (U : ℝ) ↔
            8 * (B : ℝ) * (2 : ℝ) ^ ρ ≤ (V : ℝ) * (U : ℝ) := by
          rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]
          constructor <;> intro h
          · have := mul_le_mul_of_nonneg_right h (show 0 ≤ 2 * (2 : ℝ) ^ ρ by positivity)
            field_simp at this; linarith
          · rw [show (V : ℝ) * ((2 : ℝ) ^ ρ)⁻¹ / 2 * (U : ℝ) = (V : ℝ) * (U : ℝ) / (2 * (2 : ℝ) ^ ρ) by ring,
              le_div_iff₀ (by positivity)]; linarith
        rw [h2]
        have hN : 8 * B * 2 ^ ρ ≤ V * U := by
          have hL : 8 * B * 2 ^ ρ = 2 ^ (σ + 2 * ρ + 3) := by
            simp only [B]; rw [show 8 = 2 ^ 3 by norm_num, ← pow_add, ← pow_add]; congr 1; omega
          have hR : V * U = 2 ^ (μi + μo - 2) := by
            simp only [V, U, ← pow_add]; congr 1; omega
          rw [hL, hR]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
        exact_mod_cast hN
      calc (((Ioc V (2 * V)).filter (fun v : ℕ => (((u : ℤ) * (v : ℤ) - a) % (M2 : ℤ)) < (B : ℤ))).card : ℝ)
          ≤ ((Icc qmin qmax).card : ℝ) * ((B / u + 1 : ℕ) : ℝ) := by exact_mod_cast hcard_le
        _ ≤ ((u : ℝ) * (V : ℝ) / (M2 : ℝ) + 2) * (2 * (B : ℝ) / (u : ℝ)) :=
            mul_le_mul hqcard hBu (by positivity) (by positivity)
        _ = 2 * (V : ℝ) * ((B : ℝ) / (M2 : ℝ)) + 4 * (B : ℝ) / (u : ℝ) := by field_simp; ring
        _ ≤ (V : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ)) := by rw [hB_M2]; linarith
    have hsub : (Ioc V (2 * V)).filter (fun v : ℕ => ¬ Good n μ₂ B (u * v)) ⊆
        (Ioc V (2 * V)).filter (fun v : ℕ => (((u : ℤ) * (v : ℤ) - ((2 ^ μ₂ - B : ℕ) : ℤ)) % (2 ^ μ₂ : ℤ)) < (B : ℤ)) ∪
        (Ioc V (2 * V)).filter (fun v : ℕ => (((u : ℤ) * (v : ℤ) - ((n : ℤ) - ((B - 1 : ℕ) : ℤ))) % (2 ^ μ₂ : ℤ)) < (B : ℤ)) := by
      intro v hv; simp only [mem_filter, Good, not_and_or, not_lt, not_le, mem_union] at hv ⊢
      have hB_le : B ≤ 2 ^ μ₂ := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hB1 : 1 ≤ B := Nat.one_le_two_pow
      rcases hv.2 with h1 | h2
      · left; refine ⟨hv.1, ?_⟩
        have hlt : (u * v) % 2 ^ μ₂ < 2 ^ μ₂ := Nat.mod_lt _ (by positivity)
        have hZ : (((u : ℤ) * (v : ℤ) - ((2 ^ μ₂ - B : ℕ) : ℤ)) % (2 ^ μ₂ : ℤ)) =
            (((u * v) % 2 ^ μ₂ : ℕ) : ℤ) - ((2 ^ μ₂ - B : ℕ) : ℤ) := by
          have h1' : ((u : ℤ) * (v : ℤ)) % (2 ^ μ₂ : ℤ) = (((u * v) % 2 ^ μ₂ : ℕ) : ℤ) := by
            rw [← Nat.cast_mul]; push_cast; rfl
          have h2' : ((2 ^ μ₂ - B : ℕ) : ℤ) < (2 ^ μ₂ : ℤ) := by exact_mod_cast Nat.sub_lt (by positivity) (by positivity)
          rw [Int.sub_emod, h1', Int.emod_eq_of_lt (by positivity) h2', Int.emod_eq_of_lt (by omega) (by omega)]
        rw [hZ]; omega
      · right; refine ⟨hv.1, ?_⟩
        have hnn : 0 ≤ ((n : ℤ) - ((u * v : ℕ) : ℤ)) % (2 ^ μ₂ : ℤ) := Int.emod_nonneg _ (by positivity)
        have hneg : (((u : ℤ) * (v : ℤ) - ((n : ℤ) - ((B - 1 : ℕ) : ℤ))) % (2 ^ μ₂ : ℤ)) =
            (((B - 1 : ℕ) : ℤ) - (((n : ℤ) - ((u * v : ℕ) : ℤ)) % (2 ^ μ₂ : ℤ))) % (2 ^ μ₂ : ℤ) := by
          rw [show (u : ℤ) * (v : ℤ) - ((n : ℤ) - ((B - 1 : ℕ) : ℤ)) =
            ((B - 1 : ℕ) : ℤ) - ((n : ℤ) - ((u * v : ℕ) : ℤ)) by push_cast; ring]
          simp only [Int.sub_emod, Int.emod_emod]
        have hB_Z : (B : ℤ) ≤ (2 ^ μ₂ : ℤ) := by exact_mod_cast hB_le
        have hBm1_Z : ((B - 1 : ℕ) : ℤ) = (B : ℤ) - 1 := by omega
        rw [hneg, Int.emod_eq_of_lt (by omega) (by omega)]; omega
    have hcard_tot := (card_le_card hsub).trans (card_union_le _ _)
    have hR : (((Ioc V (2 * V)).filter (fun v : ℕ => ¬ Good n μ₂ B (u * v))).card : ℝ) ≤
        (((Ioc V (2 * V)).filter (fun v : ℕ => (((u : ℤ) * (v : ℤ) - ((2 ^ μ₂ - B : ℕ) : ℤ)) % (2 ^ μ₂ : ℤ)) < (B : ℤ))).card : ℝ) +
        (((Ioc V (2 * V)).filter (fun v : ℕ => (((u : ℤ) * (v : ℤ) - ((n : ℤ) - ((B - 1 : ℕ) : ℤ))) % (2 ^ μ₂ : ℤ)) < (B : ℤ))).card : ℝ) := by
      exact_mod_cast hcard_tot
    linarith [hcount_int ((2 ^ μ₂ - B : ℕ) : ℤ), hcount_int ((n : ℤ) - ((B - 1 : ℕ) : ℤ))]
  calc ∑ v ∈ Ioc V (2 * V), ‖Tcorr U (n - 1) d (fNQ n L α) r v‖ ^ 2
      ≤ ∑ v ∈ Ioc V (2 * V), (‖TcorrG U (n - 1) d n L μ₂ α r v‖ ^ 2 +
          4 * (U : ℝ) * (((Ioc U (2 * U)).filter (fun u => ¬ Good n μ₂ B (u * v))).card : ℝ)) :=
        sum_le_sum hpt
    _ = (∑ v ∈ Ioc V (2 * V), ‖TcorrG U (n - 1) d n L μ₂ α r v‖ ^ 2) +
        4 * (U : ℝ) * ∑ v ∈ Ioc V (2 * V), (((Ioc U (2 * U)).filter (fun u => ¬ Good n μ₂ B (u * v))).card : ℝ) := by
        rw [sum_add_distrib, ← mul_sum]
    _ ≤ (∑ v ∈ Ioc V (2 * V), ‖TcorrG U (n - 1) d n L μ₂ α r v‖ ^ 2) +
        8 * (U : ℝ) ^ 2 * (V : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ)) := by
        have hswap : ∑ v ∈ Ioc V (2 * V), (((Ioc U (2 * U)).filter (fun u => ¬ Good n μ₂ B (u * v))).card : ℝ) =
            ∑ u ∈ Ioc U (2 * U), (((Ioc V (2 * V)).filter (fun v => ¬ Good n μ₂ B (u * v))).card : ℝ) := by
          simp_rw [card_filter, Nat.cast_sum]; rw [sum_comm]
        rw [hswap]
        have hsum_bad : ∑ u ∈ Ioc U (2 * U), (((Ioc V (2 * V)).filter (fun v => ¬ Good n μ₂ B (u * v))).card : ℝ) ≤
            (U : ℝ) * (2 * (V : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ))) := by
          calc _ ≤ ∑ _u ∈ Ioc U (2 * U), (2 * (V : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ))) := sum_le_sum hbad_u
            _ = (U : ℝ) * (2 * (V : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ))) := by
                rw [sum_const, Nat.card_Ioc, show 2 * U - U = U by omega, nsmul_eq_mul]
        nlinarith [show (0 : ℝ) ≤ 4 * (U : ℝ) by positivity]

/-- **Step 3 of Proposition W**: van der Corput in `u` with step `q = 2^{μ₁}` and length `S = 2^{ρ/2}`. -/
theorem win_step3 (L n μo μi σ ρ r : ℕ) (α : ℝ)
    (hμo : 1 ≤ μo) (hμi : 1 ≤ μi) (hP : PCond L μo μi σ ρ) :
    let U : ℕ := 2 ^ (μo - 1)
    let V : ℕ := 2 ^ (μi - 1)
    let d : ℕ := 2 ^ (σ - μo)
    let μ₁ : ℕ := μo - 2 * ρ
    let q : ℕ := 2 ^ μ₁
    let S : ℕ := 2 ^ (ρ / 2)
    let μ₂ : ℕ := σ + 2 * ρ + 2
    let g0 : ℕ → ℕ → ℕ → ℂ := fun s v y =>
      D8Exhaustive.G n L μ₂ α (y + q * s * v) * conj (D8Exhaustive.G n L μ₂ α y)
    let g1 : ℕ → ℕ → ℕ → ℂ := fun s v y =>
      D8Exhaustive.G n L μ₂ α (y + q * s * (v + d * r)) * conj (D8Exhaustive.G n L μ₂ α y)
    ∑ v ∈ Ioc V (2 * V), ‖TcorrG U (n - 1) d n L μ₂ α r v‖ ^ 2 ≤
      (2 * (U : ℝ) / (S : ℝ)) * ((U : ℝ) * (V : ℝ) +
        2 * ∑ s ∈ Ico 1 S, ∑ u ∈ Ioc U (2 * U),
          ‖∑ v ∈ (Ioc V (2 * V)).filter (fun v => (u + q * s) * (v + d * r) ≤ n - 1 ∧ u + q * s ≤ 2 * U),
            g1 s v (u * (v + d * r)) * conj (g0 s v (u * v))‖) := by
  intro U V d μ₁ q S μ₂ g0 g1
  obtain ⟨⟨hμoσ, hμ₂L⟩, _, _, ⟨hρ24, hP4b, hP4c⟩⟩ := hP
  have hS1 : 1 ≤ S := Nat.one_le_two_pow
  have hqS : q * S ≤ U := by
    simp only [q, S, U, ← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hSpos : (0 : ℝ) < S := by positivity
  let h : ℕ → ℕ → ℂ := fun v u =>
    if u ∈ Ioc U (2 * U) ∧ u * (v + d * r) ≤ n - 1 ∧ u * v ≤ n - 1 then
      D8Exhaustive.G n L μ₂ α (u * (v + d * r)) * conj (D8Exhaustive.G n L μ₂ α (u * v))
    else 0
  have hvdc : ∀ v ∈ Ioc V (2 * V),
      ‖TcorrG U (n - 1) d n L μ₂ α r v‖ ^ 2 ≤
        (2 * (U : ℝ) / (S : ℝ)) * ((U : ℝ) +
          2 * ∑ s ∈ Ico 1 S, (1 - (s : ℝ) / (S : ℝ)) *
            (∑ u ∈ Ioc U (2 * U), h v (u + q * s) * conj (h v u)).re) := by
    intro v _
    let z : ℤ → ℂ := fun k => if k ∈ Ico ((U + 1 : ℕ) : ℤ) ((U + 1 : ℕ) + U) then h v k.toNat else 0
    have hzs : ∀ k, k ∉ Ico ((U + 1 : ℕ) : ℤ) ((U + 1 : ℕ) + U) → z k = 0 := by
      intro k hk; simp only [z, if_neg hk]
    have hvdc' := lemma_wg15_V z ((U + 1 : ℕ) : ℤ) U q S hS1 hqS hzs
    have hIe : Ioc U (2 * U) = Ico (U + 1) (U + 1 + U) := Ioc_eq_Ico U
    have hzk : ∀ k ∈ Ico (U + 1) (U + 1 + U), z (k : ℤ) = h v k := by
      intro k hk; simp only [z]
      rw [if_pos (by simp only [mem_Ico] at hk ⊢; omega), Int.toNat_natCast]
    have hzk2 : ∀ s : ℕ, ∀ k ∈ Ico (U + 1) (U + 1 + U),
        z ((k : ℤ) + (q : ℤ) * (s : ℤ)) = h v (k + q * s) := by
      intro s k hk; simp only [z]
      have e : (k : ℤ) + (q : ℤ) * (s : ℤ) = ((k + q * s : ℕ) : ℤ) := by push_cast; ring
      rw [e, Int.toNat_natCast]
      by_cases hm : k + q * s ∈ Ioc U (2 * U)
      · rw [if_pos]; rw [hIe] at hm; simp only [mem_Ico] at hm ⊢; omega
      · rw [if_neg (by rw [hIe] at hm; simp only [mem_Ico] at hm ⊢; push_cast; omega)]
        symm; simp only [h, hm, false_and, ↓reduceIte]
    have hs1 : ∑ k ∈ Ico ((U + 1 : ℕ) : ℤ) ((U + 1 : ℕ) + U), z k = TcorrG U (n - 1) d n L μ₂ α r v := by
      rw [sum_Ico_int', ← hIe]; unfold TcorrG
      exact sum_congr rfl fun u hu => by rw [hzk u (by rwa [← hIe])]; simp only [h, hu, true_and]
    have hs2 : ∑ k ∈ Ico ((U + 1 : ℕ) : ℤ) ((U + 1 : ℕ) + U), ‖z k‖ ^ 2 ≤ (U : ℝ) := by
      rw [sum_Ico_int' (fun k => ‖z k‖ ^ 2), ← hIe]
      calc ∑ u ∈ Ioc U (2 * U), ‖z (u : ℤ)‖ ^ 2
          ≤ ∑ _u ∈ Ioc U (2 * U), (1 : ℝ) := sum_le_sum fun u hu => by
            rw [hzk u (by rwa [← hIe])]; simp only [h]; split_ifs
            · rw [norm_mul, Complex.norm_conj, norm_G, norm_G]; norm_num
            · simp
        _ = (U : ℝ) := by rw [sum_const, Nat.card_Ioc, show 2 * U - U = U by omega, nsmul_eq_mul, mul_one]
    have hs3 : ∀ s : ℕ, ∑ k ∈ Ico ((U + 1 : ℕ) : ℤ) ((U + 1 : ℕ) + U),
        z (k + (q : ℤ) * (s : ℤ)) * conj (z k) = ∑ u ∈ Ioc U (2 * U), h v (u + q * s) * conj (h v u) := by
      intro s; rw [sum_Ico_int' (fun k => z (k + (q : ℤ) * (s : ℤ)) * conj (z k)), ← hIe]
      exact sum_congr rfl fun u hu => by rw [hzk2 s u (by rwa [← hIe]), hzk u (by rwa [← hIe])]
    rw [hs1] at hvdc'; simp only [hs3] at hvdc'
    exact hvdc'.trans (mul_le_mul_of_nonneg_left (add_le_add hs2 le_rfl) (by positivity))
  have hsum_v := sum_le_sum hvdc
  rw [← mul_sum] at hsum_v
  refine hsum_v.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [sum_add_distrib, sum_const, Nat.card_Ioc, show 2 * V - V = V by omega, nsmul_eq_mul, mul_comm (V : ℝ), ← mul_sum]
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [sum_comm]
  apply sum_le_sum; intro s hs
  rw [← mul_sum]
  have h1s : 0 ≤ 1 - (s : ℝ) / (S : ℝ) := by
    rw [sub_nonneg, div_le_one hSpos]; exact_mod_cast (mem_Ico.1 hs).2.le
  have h1s' : 1 - (s : ℝ) / (S : ℝ) ≤ 1 := by linarith [show (0 : ℝ) ≤ (s : ℝ) / (S : ℝ) by positivity]
  have hinner : ∑ v ∈ Ioc V (2 * V), (∑ u ∈ Ioc U (2 * U), h v (u + q * s) * conj (h v u)).re ≤
      ∑ u ∈ Ioc U (2 * U),
        ‖∑ v ∈ (Ioc V (2 * V)).filter (fun v => (u + q * s) * (v + d * r) ≤ n - 1 ∧ u + q * s ≤ 2 * U),
          g1 s v (u * (v + d * r)) * conj (g0 s v (u * v))‖ := by
    rw [← Complex.re_sum, sum_comm]
    refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans (sum_le_sum fun u hu => le_of_eq ?_))
    congr 1
    rw [sum_filter]
    apply sum_congr rfl; intro v hv
    simp only [h]
    have hu1 := (mem_Ioc.1 hu).1; have hu2 := (mem_Ioc.1 hu).2
    by_cases hc : (u + q * s) * (v + d * r) ≤ n - 1 ∧ u + q * s ≤ 2 * U
    · have h1 : u + q * s ∈ Ioc U (2 * U) := mem_Ioc.2 ⟨by omega, hc.2⟩
      have h2 : (u + q * s) * v ≤ n - 1 := le_trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) hc.1
      have h3 : u * (v + d * r) ≤ n - 1 := le_trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)) hc.1
      have h4 : u * v ≤ n - 1 := le_trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) h3
      simp only [hc, h1, h2, h3, h4, hu, and_self, ↓reduceIte, g1, g0, conj, map_mul, RingHomCompTriple.comp_apply,
        RingHom.id_apply]
      rw [show (u + q * s) * (v + d * r) = u * (v + d * r) + q * s * (v + d * r) by ring,
        show (u + q * s) * v = u * v + q * s * v by ring]
      ring
    · simp only [hc, ↓reduceIte]
      have hnot : ¬ (u + q * s ∈ Ioc U (2 * U) ∧ (u + q * s) * (v + d * r) ≤ n - 1 ∧ (u + q * s) * v ≤ n - 1) := by
        rintro ⟨h1, h2, _⟩; exact hc ⟨h2, (mem_Ioc.1 h1).2⟩
      simp only [hnot, ↓reduceIte, zero_mul]
  have hnn : 0 ≤ ∑ u ∈ Ioc U (2 * U),
      ‖∑ v ∈ (Ioc V (2 * V)).filter (fun v => (u + q * s) * (v + d * r) ≤ n - 1 ∧ u + q * s ≤ 2 * U),
        g1 s v (u * (v + d * r)) * conj (g0 s v (u * v))‖ := sum_nonneg fun _ _ => norm_nonneg _
  nlinarith

/-! ## Part 3: Step 4 (Discrete Jackson smoothing) and Step 5 (Fourier split) -/

/-- `g_ω` for Proposition W: `G_{μ₂}(y + q * s * v) * conj (G_{μ₂}(y))`. -/
noncomputable def FwW (n L μ₂ q s : ℕ) (α : ℝ) (v y : ℕ) : ℂ :=
  D8Exhaustive.G n L μ₂ α (y + q * s * v) * conj (D8Exhaustive.G n L μ₂ α y)

theorem FwW_periodic (n L μ₂ q s : ℕ) (α : ℝ) (v y t : ℕ) :
    FwW n L μ₂ q s α v (y + 2 ^ μ₂ * t) = FwW n L μ₂ q s α v y := by
  unfold FwW
  rw [show y + 2 ^ μ₂ * t + q * s * v = (y + q * s * v) + 2 ^ μ₂ * t by ring,
    G_periodic, G_periodic]

theorem FwW_mod (n L μ₂ q s : ℕ) (α : ℝ) (v y : ℕ) :
    FwW n L μ₂ q s α v (y % 2 ^ μ₂) = FwW n L μ₂ q s α v y := by
  conv_rhs => rw [← Nat.mod_add_div y (2 ^ μ₂)]
  exact (FwW_periodic n L μ₂ q s α v (y % 2 ^ μ₂) (y / 2 ^ μ₂)).symm

theorem FwW_mod_v {n L μ₁ μ₂ s : ℕ} (h12 : μ₁ ≤ μ₂) (α : ℝ) (v y : ℕ) :
    FwW n L μ₂ (2 ^ μ₁) s α v y = FwW n L μ₂ (2 ^ μ₁) s α (v % 2 ^ (μ₂ - μ₁)) y := by
  unfold FwW
  have h1 : 2 ^ μ₁ * s * v = 2 ^ μ₁ * s * (v % 2 ^ (μ₂ - μ₁)) + 2 ^ μ₂ * (s * (v / 2 ^ (μ₂ - μ₁))) := by
    have hd := Nat.mod_add_div v (2 ^ (μ₂ - μ₁))
    have hp : 2 ^ μ₁ * 2 ^ (μ₂ - μ₁) = 2 ^ μ₂ := by rw [← pow_add, Nat.add_sub_cancel' h12]
    calc 2 ^ μ₁ * s * v = 2 ^ μ₁ * s * (v % 2 ^ (μ₂ - μ₁) + 2 ^ (μ₂ - μ₁) * (v / 2 ^ (μ₂ - μ₁))) := by rw [hd]
      _ = 2 ^ μ₁ * s * (v % 2 ^ (μ₂ - μ₁)) + (2 ^ μ₁ * 2 ^ (μ₂ - μ₁)) * (s * (v / 2 ^ (μ₂ - μ₁))) := by ring
      _ = _ := by rw [hp]
  rw [h1, ← add_assoc, G_periodic]

theorem norm_FwW (n L μ₂ q s : ℕ) (α : ℝ) (v y : ℕ) : ‖FwW n L μ₂ q s α v y‖ = 1 := by
  unfold FwW; rw [norm_mul, Complex.norm_conj, norm_G, norm_G, mul_one]

/-- Discrete Jackson convolution of `FwW` on `ℤ/2^{μ₂}ℤ`. -/
noncomputable def FwW_sm (n L μ₂ q s J : ℕ) (α : ℝ) (v y : ℕ) : ℂ :=
  conv_KJ (2 ^ μ₂) J (FwW n L μ₂ q s α v) y

theorem norm_FwW_sm_le (n L μ₂ q s J : ℕ) (α : ℝ) (v y : ℕ) (hN0 : 8 ≤ 2 ^ μ₂) (hJ : 1 ≤ J) (h4J : 4 * J < 2 ^ μ₂) :
    ‖FwW_sm n L μ₂ q s J α v y‖ ≤ 1 :=
  conv_KJ_norm_le_one (2 ^ μ₂) J hN0 hJ h4J (FwW n L μ₂ q s α v) (fun _ _ => (norm_FwW _ _ _ _ _ _ _ _).le) y

/-- Pointwise smoothing error outside the boundary layer `dist_mod (2^{μ₁}) y ≥ T_J` and
`dist_mod (2^{μ₁}) (y - n) ≥ T_J`. -/
theorem FwW_sm_err_outside {n L μ₁ μ₂ s J T_J : ℕ} (h12 : μ₁ ≤ μ₂) (h2L : μ₂ ≤ L)
    (hN0 : 8 ≤ 2 ^ μ₂) (hJ : 1 ≤ J) (h4J : 4 * J < 2 ^ μ₂) (hT2 : 2 ≤ T_J) (hT_le : 2 * T_J ≤ 2 ^ μ₁)
    (α : ℝ) (v y : ℕ)
    (hy1 : (T_J : ℤ) ≤ (y : ℤ) % (2 ^ μ₁ : ℤ) ∧ (y : ℤ) % (2 ^ μ₁ : ℤ) ≤ (2 ^ μ₁ : ℤ) - (T_J : ℤ))
    (hy2 : (T_J : ℤ) ≤ ((y : ℤ) - (n : ℤ)) % (2 ^ μ₁ : ℤ) ∧ ((y : ℤ) - (n : ℤ)) % (2 ^ μ₁ : ℤ) ≤ (2 ^ μ₁ : ℤ) - (T_J : ℤ)) :
    ‖FwW_sm n L μ₂ (2 ^ μ₁) s J α v y - FwW n L μ₂ (2 ^ μ₁) s α v y‖ ≤
      1 / 3 * ((2 ^ μ₂ : ℝ) / ((J : ℝ) * (T_J : ℝ))) ^ 3 := by
  set N0 : ℕ := 2 ^ μ₂
  have h2T : 2 * T_J ≤ N0 := hT_le.trans (Nat.pow_le_pow_right (by norm_num) h12)
  have hN0R : (N0 : ℝ) = (2 ^ μ₂ : ℝ) := by simp [N0]
  rw [← FwW_mod n L μ₂ (2 ^ μ₁) s α v y, ← hN0R]
  refine conv_KJ_approx N0 J T_J hN0 hJ h4J hT2 h2T (FwW n L μ₂ (2 ^ μ₁) s α v)
    (fun _ _ => (norm_FwW _ _ _ _ _ _ _ _).le) y ?_
  intro t ht hnear
  have ht' := mem_range.1 ht
  set y' := (y % N0 + N0 - t) % N0
  have hpow : N0 = 2 ^ μ₁ * 2 ^ (μ₂ - μ₁) := by simp only [N0, ← pow_add, Nat.add_sub_cancel' h12]
  have hdvd1 : (2 ^ μ₁ : ℤ) ∣ (N0 : ℤ) := ⟨2 ^ (μ₂ - μ₁), by exact_mod_cast hpow⟩
  set δ : ℤ := if t < T_J then -(t : ℤ) else ((N0 - t : ℕ) : ℤ)
  have hδ_abs : -(T_J : ℤ) < δ ∧ δ < (T_J : ℤ) := by
    simp only [δ]; split_ifs with hlt <;> omega
  have hy'δ : (y' : ℤ) ≡ (y : ℤ) + δ [ZMOD (N0 : ℤ)] := by
    rw [Int.modEq_iff_dvd]
    have h1 : (y' : ℤ) = ((y % N0 + N0 - t : ℕ) : ℤ) % (N0 : ℤ) := by push_cast; rfl
    have h2 : ((y % N0 + N0 - t : ℕ) : ℤ) = ((y % N0 : ℕ) : ℤ) + (N0 : ℤ) - (t : ℤ) := by omega
    have h3 : (y' : ℤ) % (N0 : ℤ) = ((y : ℤ) + δ) % (N0 : ℤ) := by
      rw [h1, Int.emod_emod, h2]
      have hyN : ((y % N0 : ℕ) : ℤ) = (y : ℤ) % (N0 : ℤ) := by push_cast; rfl
      rw [hyN]
      simp only [δ]; split_ifs with hlt
      · rw [show (y : ℤ) % (N0 : ℤ) + (N0 : ℤ) - (t : ℤ) = ((y : ℤ) % (N0 : ℤ) + -(t : ℤ)) + (N0 : ℤ) by ring,
          Int.add_emod_right, Int.add_emod, Int.emod_emod, ← Int.add_emod]
      · rw [show (y : ℤ) % (N0 : ℤ) + (N0 : ℤ) - (t : ℤ) = (y : ℤ) % (N0 : ℤ) + ((N0 - t : ℕ) : ℤ) by omega,
          Int.add_emod, Int.emod_emod, ← Int.add_emod]
    exact Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.1 h3.symm)
  have hy_mod : (y : ℤ) % (2 ^ μ₁ : ℤ) = ((y % 2 ^ μ₁ : ℕ) : ℤ) := by push_cast; rfl
  have hy'_mod_Z : (y' : ℤ) % (2 ^ μ₁ : ℤ) = (y : ℤ) % (2 ^ μ₁ : ℤ) + δ := by
    have h1 : (y' : ℤ) % (2 ^ μ₁ : ℤ) = ((y : ℤ) + δ) % (2 ^ μ₁ : ℤ) := Int.ModEq.of_dvd hdvd1 hy'δ
    have h2 : ((y : ℤ) + δ) % (2 ^ μ₁ : ℤ) = ((y : ℤ) % (2 ^ μ₁ : ℤ) + δ) % (2 ^ μ₁ : ℤ) := by
      simp only [Int.add_emod, Int.emod_emod]
    rw [h1, h2, Int.emod_eq_of_lt (by omega) (by omega)]
  have hq : (y' / 2 ^ μ₁) % 2 ^ (μ₂ - μ₁) = (y / 2 ^ μ₁) % 2 ^ (μ₂ - μ₁) := by
    have hdiv : ((y' : ℤ) - (y' : ℤ) % (2 ^ μ₁ : ℤ)) ≡ ((y : ℤ) - (y : ℤ) % (2 ^ μ₁ : ℤ)) [ZMOD (N0 : ℤ)] := by
      rw [hy'_mod_Z]
      have h0 := hy'δ.sub_right ((y : ℤ) % (2 ^ μ₁ : ℤ) + δ)
      rwa [show (y : ℤ) + δ - ((y : ℤ) % (2 ^ μ₁ : ℤ) + δ) = (y : ℤ) - (y : ℤ) % (2 ^ μ₁ : ℤ) by ring] at h0
    have hdiv1 : (y' : ℤ) - (y' : ℤ) % (2 ^ μ₁ : ℤ) = (2 ^ μ₁ : ℤ) * ((y' / 2 ^ μ₁ : ℕ) : ℤ) := by
      have h0 : ((y' % 2 ^ μ₁ : ℕ) : ℤ) + (2 ^ μ₁ : ℤ) * ((y' / 2 ^ μ₁ : ℕ) : ℤ) = (y' : ℤ) := by exact_mod_cast Nat.mod_add_div y' (2 ^ μ₁)
      have h1 : (y' : ℤ) % (2 ^ μ₁ : ℤ) = ((y' % 2 ^ μ₁ : ℕ) : ℤ) := by push_cast; rfl
      linarith
    have hdiv2 : (y : ℤ) - (y : ℤ) % (2 ^ μ₁ : ℤ) = (2 ^ μ₁ : ℤ) * ((y / 2 ^ μ₁ : ℕ) : ℤ) := by
      have h0 : ((y % 2 ^ μ₁ : ℕ) : ℤ) + (2 ^ μ₁ : ℤ) * ((y / 2 ^ μ₁ : ℕ) : ℤ) = (y : ℤ) := by exact_mod_cast Nat.mod_add_div y (2 ^ μ₁)
      linarith
    rw [hdiv1, hdiv2, Int.modEq_iff_dvd, show (N0 : ℤ) = (2 ^ μ₁ : ℤ) * (2 ^ (μ₂ - μ₁) : ℤ) by exact_mod_cast hpow] at hdiv
    obtain ⟨k, hk⟩ := hdiv
    have hqZ : (2 ^ (μ₂ - μ₁) : ℤ) ∣ (((y' / 2 ^ μ₁ : ℕ) : ℤ) - ((y / 2 ^ μ₁ : ℕ) : ℤ)) := by
      refine ⟨-k, ?_⟩
      have hpos : (0 : ℤ) < 2 ^ μ₁ := by positivity
      nlinarith
    have hqZ' : (((y' / 2 ^ μ₁ : ℕ) : ℤ) % (2 ^ (μ₂ - μ₁) : ℤ)) = (((y / 2 ^ μ₁ : ℕ) : ℤ) % (2 ^ (μ₂ - μ₁) : ℤ)) :=
      (Int.modEq_iff_dvd.2 hqZ).symm
    exact_mod_cast hqZ'
  have hb : (n % 2 ^ μ₁ < y' % 2 ^ μ₁) ↔ (n % 2 ^ μ₁ < y % 2 ^ μ₁) := by
    have hy'_nat : ((y' % 2 ^ μ₁ : ℕ) : ℤ) = ((y % 2 ^ μ₁ : ℕ) : ℤ) + δ := by
      have : (y' : ℤ) % (2 ^ μ₁ : ℤ) = ((y' % 2 ^ μ₁ : ℕ) : ℤ) := by push_cast; rfl
      rw [← this, hy'_mod_Z, hy_mod]
    have hn_mod : ((n % 2 ^ μ₁ : ℕ) : ℤ) = (n : ℤ) % (2 ^ μ₁ : ℤ) := by push_cast; rfl
    have hsub_mod : ((y : ℤ) - (n : ℤ)) % (2 ^ μ₁ : ℤ) =
        (((y % 2 ^ μ₁ : ℕ) : ℤ) - ((n % 2 ^ μ₁ : ℕ) : ℤ)) % (2 ^ μ₁ : ℤ) := by
      rw [Int.sub_emod, hy_mod, ← hn_mod]
    have hy_lt : y % 2 ^ μ₁ < 2 ^ μ₁ := Nat.mod_lt _ (by positivity)
    have hn_lt : n % 2 ^ μ₁ < 2 ^ μ₁ := Nat.mod_lt _ (by positivity)
    by_cases hlt : n % 2 ^ μ₁ < y % 2 ^ μ₁
    · have h1 : ((y : ℤ) - (n : ℤ)) % (2 ^ μ₁ : ℤ) = ((y % 2 ^ μ₁ : ℕ) : ℤ) - ((n % 2 ^ μ₁ : ℕ) : ℤ) := by
        rw [hsub_mod, Int.emod_eq_of_lt (by omega) (by omega)]
      omega
    · have h1 : ((y : ℤ) - (n : ℤ)) % (2 ^ μ₁ : ℤ) =
          if n % 2 ^ μ₁ = y % 2 ^ μ₁ then 0 else ((y % 2 ^ μ₁ : ℕ) : ℤ) - ((n % 2 ^ μ₁ : ℕ) : ℤ) + (2 ^ μ₁ : ℤ) := by
        split_ifs with heq
        · rw [hsub_mod, heq, sub_self, Int.zero_emod]
        · rw [hsub_mod, ← Int.add_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]
      split_ifs at h1 <;> omega
  rw [FwW_mod n L μ₂ (2 ^ μ₁) s α v y]
  unfold FwW
  rw [show 2 ^ μ₁ * s * v = 2 ^ μ₁ * (s * v) by ring]
  exact G_pair_local h12 h2L α y' y hq hb

/-- **Step 4 of Proposition W**: smoothing error summed over `(u, v)` using exact period counting in `u`
and `D8RowMidband8.sum_two_pow_v2_IccZ_le` in `v`. -/
theorem win_step4 (L n μo μi σ ρ r s : ℕ) (α : ℝ)
    (hμo : 1 ≤ μo) (hμi : 1 ≤ μi) (hP : PCond L μo μi σ ρ)
    (hr1 : 1 ≤ r) (hr2 : r < 2 ^ ρ) (hs1 : 1 ≤ s) (hs2 : s < 2 ^ (ρ / 2)) :
    let U := 2 ^ (μo - 1)
    let V := 2 ^ (μi - 1)
    let d := 2 ^ (σ - μo)
    let μ₁ := μo - 2 * ρ
    let q := 2 ^ μ₁
    let μ₂ := σ + 2 * ρ + 2
    let Q₀ := 2 ^ (μ₂ - μ₁)
    let J := Q₀ * 2 ^ (2 * ρ - 1)
    ∑ u ∈ Ioc U (2 * U),
      ‖∑ v ∈ (Ioc V (2 * V)).filter (fun v => (u + q * s) * (v + d * r) ≤ n - 1 ∧ u + q * s ≤ 2 * U),
        (FwW n L μ₂ q s α (v + d * r) (u * (v + d * r)) * conj (FwW n L μ₂ q s α v (u * v)) -
         FwW_sm n L μ₂ q s J α (v + d * r) (u * (v + d * r)) * conj (FwW_sm n L μ₂ q s J α v (u * v)))‖ ≤
      40 * (U : ℝ) * (V : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ)) := by
  intro U V d μ₁ q μ₂ Q₀ J
  obtain ⟨⟨hμoσ, hμ₂L⟩, hP2, _, ⟨hρ24, hP4b, hP4c⟩⟩ := hP
  set T_J := 2 ^ (μ₁ - ρ)
  have h12 : μ₁ ≤ μ₂ := by omega
  have h2L : μ₂ ≤ L := by omega
  have hN0_8 : 8 ≤ 2 ^ μ₂ := le_trans (by norm_num : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hJ1 : 1 ≤ J := Nat.mul_pos Nat.one_le_two_pow Nat.one_le_two_pow
  have h4J : 4 * J < 2 ^ μ₂ := by
    have hlog : 1 ≤ Nat.clog 2 (L + 3) := Nat.clog_pos (by norm_num) (by omega)
    calc 4 * J = 2 ^ (2 + (μ₂ - μ₁) + (2 * ρ - 1)) := by
          simp only [J, Q₀]; rw [show 4 = 2 ^ 2 by norm_num, ← pow_add, ← pow_add]; congr 1; omega
      _ < 2 ^ μ₂ := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hT2 : 2 ≤ T_J := le_trans (by norm_num : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hT_le : 2 * T_J ≤ 2 ^ μ₁ := by
    simp only [T_J]; rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hN0_JT : 1 / 3 * ((2 ^ μ₂ : ℝ) / ((J : ℝ) * (T_J : ℝ))) ^ 3 ≤ (2 : ℝ) ^ (-(ρ : ℝ)) := by
    have heq : (2 ^ μ₂ : ℝ) / ((J : ℝ) * (T_J : ℝ)) = 2 * (2 : ℝ) ^ (-(ρ : ℝ)) := by
      have hN : (2 ^ μ₂ : ℝ) = ((Q₀ : ℝ) * (2 : ℝ) ^ μ₁) := by
        simp only [Q₀]; push_cast; rw [← pow_add, Nat.sub_add_cancel h12]
      have hJeq : (J : ℝ) = (Q₀ : ℝ) * (2 : ℝ) ^ (2 * ρ - 1) := by simp only [J]; push_cast; rfl
      have hTeq : (T_J : ℝ) = (2 : ℝ) ^ (μ₁ - ρ) := by simp only [T_J]; push_cast; rfl
      rw [hN, hJeq, hTeq, Real.rpow_neg (by norm_num), Real.rpow_natCast]
      have h1 : (2 : ℝ) ^ μ₁ = (2 : ℝ) ^ (μ₁ - ρ) * (2 : ℝ) ^ ρ := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
      have h2 : (2 : ℝ) ^ (2 * ρ - 1) * 2 = (2 : ℝ) ^ ρ * (2 : ℝ) ^ ρ := by
        rw [← pow_succ, ← pow_add]; congr 1; omega
      have hQ0ne : (Q₀ : ℝ) ≠ 0 := by positivity
      rw [h1]; field_simp; nlinarith [h2]
    rw [heq]
    have hpow : 1 / 3 * (2 * (2 : ℝ) ^ (-(ρ : ℝ))) ^ 3 = (8 / 3 : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ)) * ((2 : ℝ) ^ (-(ρ : ℝ))) ^ 2 := by ring
    have hsmall : (8 / 3 : ℝ) * ((2 : ℝ) ^ (-(ρ : ℝ))) ^ 2 ≤ 1 := by
      have hρR : (24 : ℝ) ≤ (ρ : ℝ) := by exact_mod_cast hρ24
      have h1 : (2 : ℝ) ^ (-(ρ : ℝ)) ≤ (2 : ℝ) ^ (-(24 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have h2 : (2 : ℝ) ^ (-(24 : ℝ)) ≤ 1 / 4 := by rw [Real.rpow_neg (by norm_num)]; norm_num
      have h12 : (2 : ℝ) ^ (-(ρ : ℝ)) ≤ 1 / 4 := h1.trans h2
      nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-(ρ : ℝ))]
    rw [hpow]; nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-(ρ : ℝ))]
  let isBad : ℕ → Prop := fun y =>
    ((y : ℤ) % (2 ^ μ₁ : ℤ) < (T_J : ℤ) ∨ (2 ^ μ₁ : ℤ) - (T_J : ℤ) < (y : ℤ) % (2 ^ μ₁ : ℤ)) ∨
    (((y : ℤ) - (n : ℤ)) % (2 ^ μ₁ : ℤ) < (T_J : ℤ) ∨ (2 ^ μ₁ : ℤ) - (T_J : ℤ) < ((y : ℤ) - (n : ℤ)) % (2 ^ μ₁ : ℤ))
  have hpt : ∀ u ∈ Ioc U (2 * U), ∀ v ∈ Ioc V (2 * V),
      ‖FwW n L μ₂ q s α (v + d * r) (u * (v + d * r)) * conj (FwW n L μ₂ q s α v (u * v)) -
       FwW_sm n L μ₂ q s J α (v + d * r) (u * (v + d * r)) * conj (FwW_sm n L μ₂ q s J α v (u * v))‖ ≤
        2 * (2 : ℝ) ^ (-(ρ : ℝ)) +
        (if isBad (u * (v + d * r)) then (2 : ℝ) else 0) +
        (if isBad (u * v) then (2 : ℝ) else 0) := by
    intro u _ v _
    set A1 := FwW n L μ₂ q s α (v + d * r) (u * (v + d * r))
    set B1 := FwW_sm n L μ₂ q s J α (v + d * r) (u * (v + d * r))
    set A0 := FwW n L μ₂ q s α v (u * v)
    set B0 := FwW_sm n L μ₂ q s J α v (u * v)
    have hsplit : A1 * conj A0 - B1 * conj B0 = (A1 - B1) * conj A0 + B1 * conj (A0 - B0) := by
      simp only [conj, map_sub]; ring
    have hA0 : ‖conj A0‖ = 1 := by rw [Complex.norm_conj]; exact norm_FwW _ _ _ _ _ _ _ _
    have hB1 : ‖B1‖ ≤ 1 := norm_FwW_sm_le _ _ _ _ _ _ _ _ _ hN0_8 hJ1 h4J
    have h1 : ‖A1 - B1‖ ≤ (2 : ℝ) ^ (-(ρ : ℝ)) + (if isBad (u * (v + d * r)) then (2 : ℝ) else 0) := by
      by_cases hb : isBad (u * (v + d * r))
      · simp only [hb, ↓reduceIte]
        have : ‖A1 - B1‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [norm_FwW]; linarith [hB1])
        linarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-(ρ : ℝ))]
      · simp only [hb, ↓reduceIte, add_zero]
        simp only [isBad, not_or, not_lt] at hb
        rw [norm_sub_rev]
        exact (FwW_sm_err_outside h12 h2L hN0_8 hJ1 h4J hT2 hT_le α (v + d * r) (u * (v + d * r)) hb.1 hb.2).trans hN0_JT
    have h0 : ‖A0 - B0‖ ≤ (2 : ℝ) ^ (-(ρ : ℝ)) + (if isBad (u * v) then (2 : ℝ) else 0) := by
      by_cases hb : isBad (u * v)
      · simp only [hb, ↓reduceIte]
        have : ‖A0 - B0‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [norm_FwW]; linarith [norm_FwW_sm_le n L μ₂ q s J α v (u * v) hN0_8 hJ1 h4J])
        linarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-(ρ : ℝ))]
      · simp only [hb, ↓reduceIte, add_zero]
        simp only [isBad, not_or, not_lt] at hb
        rw [norm_sub_rev]
        exact (FwW_sm_err_outside h12 h2L hN0_8 hJ1 h4J hT2 hT_le α v (u * v) hb.1 hb.2).trans hN0_JT
    calc ‖A1 * conj A0 - B1 * conj B0‖
        ≤ ‖A1 - B1‖ * ‖conj A0‖ + ‖B1‖ * ‖conj (A0 - B0)‖ := by rw [hsplit]; exact (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])
      _ ≤ ‖A1 - B1‖ + ‖A0 - B0‖ := by rw [hA0, mul_one, Complex.norm_conj]; nlinarith [norm_nonneg (A0 - B0)]
      _ ≤ _ := by linarith
  have hbad_sum : ∀ shift : ℕ, shift ≤ V →
      ∑ v ∈ Ioc V (2 * V), (((Ioc U (2 * U)).filter (fun u => isBad (u * (v + shift)))).card : ℝ) ≤
        9 * (U : ℝ) * (V : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ)) := by
    intro shift hsh
    have hdivU : 2 ^ μ₁ ∣ U := Nat.pow_dvd_pow 2 (by omega)
    have hper_v : ∀ v ∈ Ioc V (2 * V),
        (((Ioc U (2 * U)).filter (fun u => isBad (u * (v + shift)))).card : ℝ) ≤
          2 * (U : ℝ) * (2 * (T_J : ℝ) / ((2 ^ μ₁ : ℕ) : ℝ) + ((2 ^ ((v + shift).factorization 2) : ℕ) : ℝ) / ((2 ^ μ₁ : ℕ) : ℝ)) := by
      intro v hv
      have hvpos : 0 < v + shift := by have := (mem_Ioc.1 hv).1; omega
      have hsub : (Ioc U (2 * U)).filter (fun u : ℕ => isBad (u * (v + shift))) ⊆
          (Ioc U (2 * U)).filter (fun u : ℕ =>
            ((u : ℤ) * ((v + shift : ℕ) : ℤ) - 0) % (2 ^ μ₁ : ℤ) < (T_J : ℤ) ∨
            (2 ^ μ₁ : ℤ) - (T_J : ℤ) < ((u : ℤ) * ((v + shift : ℕ) : ℤ) - 0) % (2 ^ μ₁ : ℤ)) ∪
          (Ioc U (2 * U)).filter (fun u : ℕ =>
            ((u : ℤ) * ((v + shift : ℕ) : ℤ) - (n : ℤ)) % (2 ^ μ₁ : ℤ) < (T_J : ℤ) ∨
            (2 ^ μ₁ : ℤ) - (T_J : ℤ) < ((u : ℤ) * ((v + shift : ℕ) : ℤ) - (n : ℤ)) % (2 ^ μ₁ : ℤ)) := by
        intro u hu; simp only [mem_filter, mem_union, isBad, sub_zero, Nat.cast_mul] at hu ⊢
        rcases hu.2 with h1 | h2; exact Or.inl ⟨hu.1, h1⟩; exact Or.inr ⟨hu.1, h2⟩
      have h1 := card_u_dist_mod_lt μ₁ U T_J (v + shift) 0 hvpos hdivU (by omega)
      have h2 := card_u_dist_mod_lt μ₁ U T_J (v + shift) (n : ℤ) hvpos hdivU (by omega)
      have hc : (((Ioc U (2 * U)).filter (fun u : ℕ => isBad (u * (v + shift)))).card : ℝ) ≤
          (((Ioc U (2 * U)).filter (fun u : ℕ =>
            ((u : ℤ) * ((v + shift : ℕ) : ℤ) - 0) % (2 ^ μ₁ : ℤ) < (T_J : ℤ) ∨
            (2 ^ μ₁ : ℤ) - (T_J : ℤ) < ((u : ℤ) * ((v + shift : ℕ) : ℤ) - 0) % (2 ^ μ₁ : ℤ))).card : ℝ) +
          (((Ioc U (2 * U)).filter (fun u : ℕ =>
            ((u : ℤ) * ((v + shift : ℕ) : ℤ) - (n : ℤ)) % (2 ^ μ₁ : ℤ) < (T_J : ℤ) ∨
            (2 ^ μ₁ : ℤ) - (T_J : ℤ) < ((u : ℤ) * ((v + shift : ℕ) : ℤ) - (n : ℤ)) % (2 ^ μ₁ : ℤ))).card : ℝ) := by
        exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
      linarith
    have hT_div : (T_J : ℝ) / ((2 ^ μ₁ : ℕ) : ℝ) = (2 : ℝ) ^ (-(ρ : ℝ)) := by
      simp only [T_J]; push_cast
      rw [show (2 : ℝ) ^ μ₁ = (2 : ℝ) ^ (μ₁ - ρ) * (2 : ℝ) ^ ρ by rw [← pow_add, Nat.sub_add_cancel (by omega)],
        Real.rpow_neg (by norm_num), Real.rpow_natCast]; field_simp
    have hsum_v2 : ∑ v ∈ Ioc V (2 * V), ((2 ^ ((v + shift).factorization 2) : ℕ) : ℝ) ≤
        8 * (V : ℝ) * ((μi : ℝ) + 2) := by
      have hsub : (Ioc V (2 * V)).image (fun v => ((v + shift : ℕ) : ℤ)) ⊆
          (Icc (-(4 * (V : ℤ))) (4 * (V : ℤ))).filter (· ≠ 0) := by
        intro z hz; obtain ⟨v, hv, rfl⟩ := mem_image.1 hz
        simp only [mem_Ioc] at hv; simp only [mem_filter, mem_Icc]; omega
      have hlog : Nat.log 2 (4 * V) + 1 = μi + 2 := by
        have : 4 * V = 2 ^ (μi + 1) := by simp only [V]; rw [show 4 = 2 ^ 2 by norm_num, ← pow_add]; congr 1; omega
        rw [this, Nat.log_pow (by norm_num)]
      have h1 : ∑ v ∈ Ioc V (2 * V), ((2 ^ ((v + shift).factorization 2) : ℕ) : ℝ) =
          ∑ z ∈ (Ioc V (2 * V)).image (fun v => ((v + shift : ℕ) : ℤ)), (2 : ℝ) ^ (z.natAbs.factorization 2) := by
        rw [Finset.sum_image (by intro a _ b _ h; dsimp only at h; have h1' : a + shift = b + shift := by { exact_mod_cast h }; omega)]
        apply sum_congr rfl; intro v _; simp only [Int.natAbs_natCast, Nat.cast_pow, Nat.cast_ofNat]
      rw [h1]
      calc _ ≤ ∑ z ∈ (Icc (-(4 * (V : ℤ))) (4 * (V : ℤ))).filter (· ≠ 0), (2 : ℝ) ^ (z.natAbs.factorization 2) :=
            sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
        _ ≤ 2 * ((4 * V : ℕ) : ℝ) * ((Nat.log 2 (4 * V) + 1 : ℕ) : ℝ) := by
            simpa [Nat.cast_mul, Nat.cast_ofNat] using sum_two_pow_v2_IccZ_le (4 * V)
        _ = 8 * (V : ℝ) * ((μi : ℝ) + 2) := by rw [hlog]; push_cast; ring
    have hP4_bound : 16 * ((μi : ℝ) + 2) ≤ ((2 ^ μ₁ : ℕ) : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ)) := by
      have hc : 16 * (μi + 3) ≤ 2 ^ (Nat.clog 2 (16 * (μi + 3))) := Nat.le_pow_clog (by norm_num) _
      have hN : 16 * (μi + 2) ≤ 2 ^ (μ₁ - ρ) := le_trans (by omega) (hc.trans (Nat.pow_le_pow_right (by norm_num) (by omega)))
      have hR : 16 * ((μi : ℝ) + 2) ≤ (2 : ℝ) ^ (μ₁ - ρ) := by exact_mod_cast hN
      have heq : ((2 ^ μ₁ : ℕ) : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ)) = (2 : ℝ) ^ (μ₁ - ρ) := by
        push_cast; rw [show (2 : ℝ) ^ μ₁ = (2 : ℝ) ^ (μ₁ - ρ) * (2 : ℝ) ^ ρ by rw [← pow_add, Nat.sub_add_cancel (by omega)],
          Real.rpow_neg (by norm_num), Real.rpow_natCast]; field_simp
      linarith
    calc ∑ v ∈ Ioc V (2 * V), (((Ioc U (2 * U)).filter (fun u => isBad (u * (v + shift)))).card : ℝ)
        ≤ ∑ v ∈ Ioc V (2 * V), 2 * (U : ℝ) * (2 * (2 : ℝ) ^ (-(ρ : ℝ)) + ((2 ^ ((v + shift).factorization 2) : ℕ) : ℝ) / ((2 ^ μ₁ : ℕ) : ℝ)) :=
          sum_le_sum fun v hv => by rw [← hT_div, ← mul_div_assoc]; exact hper_v v hv
      _ = 4 * (U : ℝ) * (V : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ)) +
          2 * (U : ℝ) / ((2 ^ μ₁ : ℕ) : ℝ) * ∑ v ∈ Ioc V (2 * V), ((2 ^ ((v + shift).factorization 2) : ℕ) : ℝ) := by
          simp_rw [mul_add, sum_add_distrib, sum_const, Nat.card_Ioc, show 2 * V - V = V by omega, nsmul_eq_mul]
          congr 1; ring; rw [mul_sum]; apply sum_congr rfl; intro v _; ring
      _ ≤ 4 * (U : ℝ) * (V : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ)) +
          2 * (U : ℝ) / ((2 ^ μ₁ : ℕ) : ℝ) * (8 * (V : ℝ) * ((μi : ℝ) + 2)) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum_v2 (by positivity))
      _ ≤ 4 * (U : ℝ) * (V : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ)) + (U : ℝ) * (V : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ)) := by
          apply add_le_add le_rfl
          have h1 : 2 * (U : ℝ) / ((2 ^ μ₁ : ℕ) : ℝ) * (8 * (V : ℝ) * ((μi : ℝ) + 2)) =
              (U : ℝ) * (V : ℝ) * ((16 * ((μi : ℝ) + 2)) / ((2 ^ μ₁ : ℕ) : ℝ)) := by ring
          rw [h1]
          have h2 : (16 * ((μi : ℝ) + 2)) / ((2 ^ μ₁ : ℕ) : ℝ) ≤ (2 : ℝ) ^ (-(ρ : ℝ)) :=
            (div_le_iff₀ (by positivity)).2 (by linarith)
          exact mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ 9 * (U : ℝ) * (V : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ)) := by
          linarith [show (0 : ℝ) ≤ (U : ℝ) * (V : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ)) by positivity]
  have hdr_le_V : d * r ≤ V := by
    calc d * r ≤ 2 ^ (σ - μo) * 2 ^ ρ := Nat.mul_le_mul_left _ hr2.le
      _ = 2 ^ (σ - μo + ρ) := (pow_add 2 _ _).symm
      _ ≤ 2 ^ (μi - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  calc ∑ u ∈ Ioc U (2 * U), ‖∑ v ∈ (Ioc V (2 * V)).filter _, _‖
      ≤ ∑ u ∈ Ioc U (2 * U), ∑ v ∈ Ioc V (2 * V),
          (2 * (2 : ℝ) ^ (-(ρ : ℝ)) + (if isBad (u * (v + d * r)) then (2 : ℝ) else 0) +
           (if isBad (u * v) then (2 : ℝ) else 0)) := by
        apply sum_le_sum; intro u hu
        refine (norm_sum_le _ _).trans ?_
        calc _ ≤ ∑ v ∈ (Ioc V (2 * V)).filter _, _ := sum_le_sum fun v hv => hpt u hu v (mem_filter.1 hv).1
          _ ≤ ∑ v ∈ Ioc V (2 * V), _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
    _ = 2 * (U : ℝ) * (V : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ)) +
        2 * (∑ v ∈ Ioc V (2 * V), (((Ioc U (2 * U)).filter (fun u => isBad (u * (v + d * r)))).card : ℝ)) +
        2 * (∑ v ∈ Ioc V (2 * V), (((Ioc U (2 * U)).filter (fun u => isBad (u * v))).card : ℝ)) := by
        simp_rw [sum_add_distrib]
        have hA : ∑ _u ∈ Ioc U (2 * U), ∑ _v ∈ Ioc V (2 * V), 2 * (2 : ℝ) ^ (-(ρ : ℝ)) =
            2 * (U : ℝ) * (V : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ)) := by
          simp_rw [sum_const, Nat.card_Ioc, show 2 * V - V = V by omega, show 2 * U - U = U by omega, nsmul_eq_mul]; ring
        have hB : ∀ sh : ℕ, ∑ u ∈ Ioc U (2 * U), ∑ v ∈ Ioc V (2 * V), (if isBad (u * (v + sh)) then (2 : ℝ) else 0) =
            2 * ∑ v ∈ Ioc V (2 * V), (((Ioc U (2 * U)).filter (fun u => isBad (u * (v + sh)))).card : ℝ) := by
          intro sh; rw [sum_comm, mul_sum]; apply sum_congr rfl; intro v _
          rw [← sum_filter, sum_const, nsmul_eq_mul]; ring
        rw [hA, hB (d * r), show (∑ u ∈ Ioc U (2 * U), ∑ v ∈ Ioc V (2 * V), if isBad (u * v) then (2 : ℝ) else 0) =
          ∑ u ∈ Ioc U (2 * U), ∑ v ∈ Ioc V (2 * V), if isBad (u * (v + 0)) then (2 : ℝ) else 0 by simp, hB 0]; simp
    _ ≤ 2 * (U : ℝ) * (V : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ)) +
        2 * (9 * (U : ℝ) * (V : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ))) +
        2 * (9 * (U : ℝ) * (V : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ))) :=
        add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hbad_sum (d * r) hdr_le_V) (by norm_num)))
          (mul_le_mul_of_nonneg_left (hbad_sum 0 (Nat.zero_le _)) (by norm_num))
    _ ≤ 40 * (U : ℝ) * (V : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ)) := by
        linarith [show (0 : ℝ) ≤ (U : ℝ) * (V : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ)) by positivity]

/-- Unsmoothing the diagonal `L^1` error for `FwW_sm` back to `FwW`. -/
private theorem win_unsmooth_diag_err {n L μ₁ μ₂ s J T_J : ℕ} (h12 : μ₁ ≤ μ₂) (h2L : μ₂ ≤ L)
    (hN0 : 8 ≤ 2 ^ μ₂) (hJ : 1 ≤ J) (h4J : 4 * J < 2 ^ μ₂) (hT2 : 2 ≤ T_J) (hT_le : 2 * T_J ≤ 2 ^ μ₁)
    (α : ℝ) (v0 dr h1 : ℕ)
    (hN0_JT : 1 / 3 * ((2 ^ μ₂ : ℝ) / ((J : ℝ) * (T_J : ℝ))) ^ 3 ≤ (T_J : ℝ) / ((2 ^ μ₁ : ℕ) : ℝ)) :
    ‖((1 / (2 ^ μ₂ : ℕ) : ℝ) : ℂ) * ∑ Y ∈ range (2 ^ μ₂),
        (FwW_sm n L μ₂ (2 ^ μ₁) s J α (v0 + dr) ((Y + h1) % 2 ^ μ₂) * conj (FwW_sm n L μ₂ (2 ^ μ₁) s J α v0 Y) -
         FwW n L μ₂ (2 ^ μ₁) s α (v0 + dr) (Y + h1) * conj (FwW n L μ₂ (2 ^ μ₁) s α v0 Y))‖ ≤
      18 * (T_J : ℝ) / ((2 ^ μ₁ : ℕ) : ℝ) := by
  set N0 := 2 ^ μ₂
  set M1 := 2 ^ μ₁
  have h1_err : ∀ w : ℕ, (∑ Y ∈ range N0, ‖FwW_sm n L μ₂ M1 s J α w Y - FwW n L μ₂ M1 s α w Y‖) / (N0 : ℝ) ≤
      9 * (T_J : ℝ) / (M1 : ℝ) := by
    intro w
    let isBad : ℕ → Prop := fun Y =>
      ((Y : ℤ) % (M1 : ℤ) < (T_J : ℤ) ∨ (M1 : ℤ) - (T_J : ℤ) < (Y : ℤ) % (M1 : ℤ)) ∨
      (((Y : ℤ) - (n : ℤ)) % (M1 : ℤ) < (T_J : ℤ) ∨ (M1 : ℤ) - (T_J : ℤ) < ((Y : ℤ) - (n : ℤ)) % (M1 : ℤ))
    have hbad_cnt : (((range N0).filter isBad).card : ℝ) ≤ 4 * (N0 : ℝ) * ((T_J : ℝ) / (M1 : ℝ)) := by
      have hper : ∀ a : ℤ,
          ((range N0).filter (fun Y : ℕ => ((Y : ℤ) - a) % (M1 : ℤ) < (T_J : ℤ) ∨ (M1 : ℤ) - (T_J : ℤ) < ((Y : ℤ) - a) % (M1 : ℤ))).card ≤
            2 ^ (μ₂ - μ₁) * (2 * T_J) := by
        intro a
        have hN0_eq : N0 = M1 * 2 ^ (μ₂ - μ₁) := by simp only [N0, M1, ← pow_add, Nat.add_sub_cancel' h12]
        have h1' : ((range N0).filter (fun Y : ℕ => ((Y : ℤ) - a) % (M1 : ℤ) < (T_J : ℤ) ∨ (M1 : ℤ) - (T_J : ℤ) < ((Y : ℤ) - a) % (M1 : ℤ))).card =
            2 ^ (μ₂ - μ₁) * ((range M1).filter (fun Y : ℕ => ((Y : ℤ) - a) % (M1 : ℤ) < (T_J : ℤ) ∨ (M1 : ℤ) - (T_J : ℤ) < ((Y : ℤ) - a) % (M1 : ℤ))).card := by
          have := D8Windows3.sum_range_mul_split M1 (2 ^ (μ₂ - μ₁)) (fun Y : ℕ => if ((Y : ℤ) - a) % (M1 : ℤ) < (T_J : ℤ) ∨ (M1 : ℤ) - (T_J : ℤ) < ((Y : ℤ) - a) % (M1 : ℤ) then (1 : ℕ) else 0)
          simp_rw [card_filter, hN0_eq]
          rw [this]
          have hper_t : ∀ y0 Y1 : ℕ, (((y0 + M1 * Y1 : ℕ) : ℤ) - a) % (M1 : ℤ) = ((y0 : ℤ) - a) % (M1 : ℤ) := by
            intro y0 Y1; push_cast; rw [show (y0 : ℤ) + (M1 : ℤ) * (Y1 : ℤ) - a = ((y0 : ℤ) - a) + (M1 : ℤ) * (Y1 : ℤ) by ring,
              Int.add_mul_emod_self_left]
          simp_rw [hper_t, sum_const, card_range, smul_eq_mul, ← mul_sum]
        rw [h1']; apply Nat.mul_le_mul_left
        let φ : ℕ → ℕ := fun Y => (((Y : ℤ) - a) % (M1 : ℤ)).toNat
        have hinj : Set.InjOn φ (((range M1).filter (fun Y : ℕ => ((Y : ℤ) - a) % (M1 : ℤ) < (T_J : ℤ) ∨ (M1 : ℤ) - (T_J : ℤ) < ((Y : ℤ) - a) % (M1 : ℤ))) : Set ℕ) := by
          intro y1 hy1 y2 hy2 heq
          have hy1' := mem_range.1 (mem_filter.1 hy1).1; have hy2' := mem_range.1 (mem_filter.1 hy2).1
          have hnn1 : 0 ≤ ((y1 : ℤ) - a) % (M1 : ℤ) := Int.emod_nonneg _ (by positivity)
          have hnn2 : 0 ≤ ((y2 : ℤ) - a) % (M1 : ℤ) := Int.emod_nonneg _ (by positivity)
          have hZ : ((y1 : ℤ) - a) % (M1 : ℤ) = ((y2 : ℤ) - a) % (M1 : ℤ) := by dsimp only [φ] at heq; omega
          have := Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.1 hZ)
          rw [show ((y1 : ℤ) - a) - ((y2 : ℤ) - a) = (y1 : ℤ) - (y2 : ℤ) by ring] at this
          obtain ⟨q, hq⟩ := this
          have hy1Z : (y1 : ℤ) < (M1 : ℤ) := by exact_mod_cast hy1'
          have hy2Z : (y2 : ℤ) < (M1 : ℤ) := by exact_mod_cast hy2'
          have hq0 : q = 0 := by nlinarith
          rw [hq0, mul_zero] at hq; omega
        have hsub : ((range M1).filter (fun Y : ℕ => ((Y : ℤ) - a) % (M1 : ℤ) < (T_J : ℤ) ∨ (M1 : ℤ) - (T_J : ℤ) < ((Y : ℤ) - a) % (M1 : ℤ))).image φ ⊆
            range T_J ∪ Ico (M1 - T_J) M1 := by
          intro z hz; obtain ⟨Y, hY, rfl⟩ := mem_image.1 hz
          have hc := (mem_filter.1 hY).2
          have hnn : 0 ≤ ((Y : ℤ) - a) % (M1 : ℤ) := Int.emod_nonneg _ (by positivity)
          have hlt : ((Y : ℤ) - a) % (M1 : ℤ) < (M1 : ℤ) := Int.emod_lt_of_pos _ (by positivity)
          simp only [mem_union, mem_range, mem_Ico, φ]
          rcases hc with h1 | h2; exact Or.inl (by omega); exact Or.inr ⟨by omega, by omega⟩
        rw [← card_image_of_injOn hinj]
        exact (card_le_card hsub).trans ((card_union_le _ _).trans (by rw [card_range, Nat.card_Ico]; omega))
      have hsub : (range N0).filter isBad ⊆
          (range N0).filter (fun Y : ℕ => ((Y : ℤ) - 0) % (M1 : ℤ) < (T_J : ℤ) ∨ (M1 : ℤ) - (T_J : ℤ) < ((Y : ℤ) - 0) % (M1 : ℤ)) ∪
          (range N0).filter (fun Y : ℕ => ((Y : ℤ) - (n : ℤ)) % (M1 : ℤ) < (T_J : ℤ) ∨ (M1 : ℤ) - (T_J : ℤ) < ((Y : ℤ) - (n : ℤ)) % (M1 : ℤ)) := by
        intro Y hY; simp only [mem_filter, mem_union, isBad, sub_zero] at hY ⊢
        rcases hY.2 with h1 | h2; exact Or.inl ⟨hY.1, h1⟩; exact Or.inr ⟨hY.1, h2⟩
      have hN : ((range N0).filter isBad).card ≤ 2 ^ (μ₂ - μ₁) * (4 * T_J) := by
        have := (card_le_card hsub).trans (card_union_le _ _)
        linarith [hper 0, hper (n : ℤ)]
      have hN0_eq : (N0 : ℝ) = (M1 : ℝ) * ((2 ^ (μ₂ - μ₁) : ℕ) : ℝ) := by
        simp only [N0, M1]; push_cast; rw [← pow_add, Nat.add_sub_cancel' h12]
      calc (((range N0).filter isBad).card : ℝ) ≤ ((2 ^ (μ₂ - μ₁) : ℕ) : ℝ) * (4 * (T_J : ℝ)) := by exact_mod_cast hN
        _ = 4 * (N0 : ℝ) * ((T_J : ℝ) / (M1 : ℝ)) := by
            have hM1ne : (M1 : ℝ) ≠ 0 := by positivity
            rw [hN0_eq]; field_simp
    rw [div_le_iff₀ (by positivity)]
    calc ∑ Y ∈ range N0, ‖FwW_sm n L μ₂ M1 s J α w Y - FwW n L μ₂ M1 s α w Y‖
        ≤ ∑ Y ∈ range N0, ((T_J : ℝ) / (M1 : ℝ) + if isBad Y then (2 : ℝ) else 0) := by
          apply sum_le_sum; intro Y _
          by_cases hb : isBad Y
          · simp only [hb, ↓reduceIte]
            have : ‖FwW_sm n L μ₂ M1 s J α w Y - FwW n L μ₂ M1 s α w Y‖ ≤ 2 :=
              (norm_sub_le _ _).trans (by rw [norm_FwW]; linarith [norm_FwW_sm_le n L μ₂ M1 s J α w Y hN0 hJ h4J])
            linarith [show (0 : ℝ) ≤ (T_J : ℝ) / (M1 : ℝ) by positivity]
          · simp only [hb, ↓reduceIte, add_zero]
            simp only [isBad, not_or, not_lt] at hb
            exact (FwW_sm_err_outside h12 h2L hN0 hJ h4J hT2 hT_le α w Y hb.1 hb.2).trans hN0_JT
      _ = (N0 : ℝ) * ((T_J : ℝ) / (M1 : ℝ)) + 2 * (((range N0).filter isBad).card : ℝ) := by
          rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← sum_filter, sum_const, nsmul_eq_mul]; ring
      _ ≤ (N0 : ℝ) * ((T_J : ℝ) / (M1 : ℝ)) + 2 * (4 * (N0 : ℝ) * ((T_J : ℝ) / (M1 : ℝ))) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hbad_cnt (by norm_num))
      _ = 9 * (T_J : ℝ) / (M1 : ℝ) * (N0 : ℝ) := by ring
  have hshift : ∑ Y ∈ range N0, ‖FwW_sm n L μ₂ M1 s J α (v0 + dr) ((Y + h1) % N0) - FwW n L μ₂ M1 s α (v0 + dr) (Y + h1)‖ =
      ∑ Y ∈ range N0, ‖FwW_sm n L μ₂ M1 s J α (v0 + dr) Y - FwW n L μ₂ M1 s α (v0 + dr) Y‖ := by
    refine Finset.sum_bij (fun Y _ => (Y + h1) % N0) (fun _ _ => mem_range.2 (Nat.mod_lt _ (by positivity))) ?_ ?_ ?_
    · intro a ha b hb heq; rw [mem_range] at ha hb
      have : (a : ℤ) ≡ (b : ℤ) [ZMOD (N0 : ℤ)] := by
        have h1' : ((a + h1 : ℕ) : ℤ) ≡ ((b + h1 : ℕ) : ℤ) [ZMOD (N0 : ℤ)] := by exact_mod_cast heq
        simpa using h1'.sub_right (h1 : ℤ)
      have := Int.modEq_iff_dvd.1 this; obtain ⟨q, hq⟩ := this
      have haZ : (a : ℤ) < (N0 : ℤ) := by exact_mod_cast ha
      have hbZ : (b : ℤ) < (N0 : ℤ) := by exact_mod_cast hb
      have hq0 : q = 0 := by nlinarith
      rw [hq0, mul_zero] at hq; omega
    · intro z hz; rw [mem_range] at hz
      refine ⟨(z + N0 - h1 % N0) % N0, mem_range.2 (Nat.mod_lt _ (by positivity)), ?_⟩
      have h1' := Nat.mod_lt h1 (by positivity : 0 < N0)
      have hZ : (((z + N0 - h1 % N0) % N0 + h1 : ℕ) : ℤ) % (N0 : ℤ) = (z : ℤ) := by
        have h2 : (((z + N0 - h1 % N0) % N0 + h1 : ℕ) : ℤ) % (N0 : ℤ) =
            ((z : ℤ) + (N0 : ℤ) - ((h1 % N0 : ℕ) : ℤ) + (h1 : ℤ)) % (N0 : ℤ) := by
          rw [Nat.cast_add, Int.add_emod, show (((z + N0 - h1 % N0) % N0 : ℕ) : ℤ) % (N0 : ℤ) =
            ((z + N0 - h1 % N0 : ℕ) : ℤ) % (N0 : ℤ) by push_cast; rw [Int.emod_emod], ← Int.add_emod]
          congr 1; omega
        have hdivZ : ((h1 % N0 : ℕ) : ℤ) + (N0 : ℤ) * ((h1 / N0 : ℕ) : ℤ) = (h1 : ℤ) := by
          exact_mod_cast Nat.mod_add_div h1 N0
        rw [h2, show (z : ℤ) + (N0 : ℤ) - ((h1 % N0 : ℕ) : ℤ) + (h1 : ℤ) =
          (z : ℤ) + (N0 : ℤ) * (1 + ((h1 / N0 : ℕ) : ℤ)) by linarith,
          Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hz)]
      exact_mod_cast hZ
    · intro Y _; rw [FwW_mod n L μ₂ M1 s α (v0 + dr) (Y + h1)]
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), one_div, inv_mul_eq_div]
  have htri : ‖∑ Y ∈ range N0,
      (FwW_sm n L μ₂ M1 s J α (v0 + dr) ((Y + h1) % N0) * conj (FwW_sm n L μ₂ M1 s J α v0 Y) -
       FwW n L μ₂ M1 s α (v0 + dr) (Y + h1) * conj (FwW n L μ₂ M1 s α v0 Y))‖ ≤
      (∑ Y ∈ range N0, ‖FwW_sm n L μ₂ M1 s J α (v0 + dr) ((Y + h1) % N0) - FwW n L μ₂ M1 s α (v0 + dr) (Y + h1)‖) +
      (∑ Y ∈ range N0, ‖FwW_sm n L μ₂ M1 s J α v0 Y - FwW n L μ₂ M1 s α v0 Y‖) := by
    rw [← sum_add_distrib]
    refine (norm_sum_le _ _).trans (sum_le_sum fun Y _ => ?_)
    set A1 := FwW_sm n L μ₂ M1 s J α (v0 + dr) ((Y + h1) % N0)
    set B1 := FwW n L μ₂ M1 s α (v0 + dr) (Y + h1)
    set A0 := FwW_sm n L μ₂ M1 s J α v0 Y
    set B0 := FwW n L μ₂ M1 s α v0 Y
    have hsp : A1 * conj A0 - B1 * conj B0 = (A1 - B1) * conj A0 + B1 * conj (A0 - B0) := by simp only [conj, map_sub]; ring
    rw [hsp]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, Complex.norm_conj]
      exact mul_le_of_le_one_right (norm_nonneg _) (norm_FwW_sm_le _ _ _ _ _ _ _ _ _ hN0 hJ h4J)
    · rw [norm_mul, Complex.norm_conj, norm_FwW, one_mul]
  calc _ ≤ ((∑ Y ∈ range N0, ‖FwW_sm n L μ₂ M1 s J α (v0 + dr) ((Y + h1) % N0) - FwW n L μ₂ M1 s α (v0 + dr) (Y + h1)‖) +
          (∑ Y ∈ range N0, ‖FwW_sm n L μ₂ M1 s J α v0 Y - FwW n L μ₂ M1 s α v0 Y‖)) / (N0 : ℝ) :=
        div_le_div_of_nonneg_right htri (by positivity)
    _ = (∑ Y ∈ range N0, ‖FwW_sm n L μ₂ M1 s J α (v0 + dr) Y - FwW n L μ₂ M1 s α (v0 + dr) Y‖) / (N0 : ℝ) +
        (∑ Y ∈ range N0, ‖FwW_sm n L μ₂ M1 s J α v0 Y - FwW n L μ₂ M1 s α v0 Y‖) / (N0 : ℝ) := by
        rw [add_div, hshift]
    _ ≤ 9 * (T_J : ℝ) / (M1 : ℝ) + 9 * (T_J : ℝ) / (M1 : ℝ) := add_le_add (h1_err (v0 + dr)) (h1_err v0)
    _ = _ := by ring

/-- Centered representative of `h ∈ [0, N0)` in `(-N0/2, N0/2]`. -/
private def symR (N0 h : ℕ) : ℤ :=
  if 2 * h ≤ N0 then (h : ℤ) else (h : ℤ) - (N0 : ℤ)

private theorem Ktil_symR (N0 J h : ℕ) (hN0 : 1 ≤ N0) :
    Ktil N0 J (symR N0 h) = Ktil N0 J (h : ℤ) := by
  unfold Ktil symR
  apply sum_congr rfl; intro t _
  congr 1
  by_cases hle : 2 * h ≤ N0
  · simp [hle]
  · simp only [hle, ↓reduceIte, Int.cast_sub, Int.cast_natCast]
    have hN0ne : (N0 : ℝ) ≠ 0 := by positivity
    have harg : -(((h : ℝ) - (N0 : ℝ)) * (t : ℝ)) / (N0 : ℝ) = -((h : ℝ) * (t : ℝ)) / (N0 : ℝ) + ((t : ℤ) : ℝ) := by
      push_cast; field_simp; ring
    rw [harg, eC_add_int]

private theorem symR_abs_lt_twoJ (N0 J h : ℕ) (hN0 : 8 ≤ N0) (hJ1 : 1 ≤ J) (h4J : 4 * J < N0)
    (hh : h < N0) (hK : Ktil N0 J (h : ℤ) ≠ 0) :
    |symR N0 h| < 2 * (J : ℤ) := by
  obtain ⟨-, -, -, hsupp, -⟩ := vdc_jackson_b N0 J hN0 hJ1 h4J
  have hKs : Ktil N0 J (symR N0 h) ≠ 0 := by rwa [Ktil_symR N0 J h (by omega)]
  have h2le : 2 * |symR N0 h| ≤ (N0 : ℤ) := by
    unfold symR
    split_ifs with hle
    · rw [abs_of_nonneg (by positivity)]; omega
    · rw [abs_of_nonpos (by omega)]; omega
  by_contra hge; push Not at hge
  exact hKs (hsupp (symR N0 h) hge h2le)

/-- Conjugation commutes with `conv_KJ` because `KJ` is real. -/
private theorem conj_conv_KJ (N0 J : ℕ) (F : ℕ → ℂ) (y : ℕ) :
    conj (conv_KJ N0 J F y) = conv_KJ N0 J (fun x => conj (F x)) y := by
  unfold conv_KJ
  simp only [conj, map_sum, map_mul, Complex.conj_ofReal]

set_option maxHeartbeats 400000 in
/-- Abstract diagonal + off-diagonal Fourier bound on `ℤ/N₀ℤ` for `conv_KJ G1 * conj (conv_KJ G0)`
using `D8RowB2m.parseval_shift` + `D8RowMidband8.sum_coef_mul_le_one`. -/
private theorem win_step5_fourier (μ₁ μ₂ J Q₀ u dr v0 a0 b0 : ℕ)
    (G1 G0 : ℕ → ℂ) (M1 : ℝ)
    (h12 : μ₁ ≤ μ₂) (hQ0 : Q₀ = 2 ^ (μ₂ - μ₁)) (hN0 : 8 ≤ 2 ^ μ₂) (hJ : 1 ≤ J) (h4J : 4 * J < 2 ^ μ₁)
    (ha0b0 : a0 ≤ b0) (hcard : ((b0 - a0 : ℕ) : ℝ) ≤ M1)
    (hG1 : ∀ y, ‖G1 y‖ ≤ 1) (hG0 : ∀ y, ‖G0 y‖ ≤ 1) :
    let N0 : ℕ := 2 ^ μ₂
    let K : ℕ := 2 ^ μ₁
    ‖∑ v' ∈ Ico a0 b0, conv_KJ N0 J G1 (u * (v0 + Q₀ * v' + dr)) * conj (conv_KJ N0 J G0 (u * (v0 + Q₀ * v')))‖ ≤
      M1 * ‖((1 / (N0 : ℕ) : ℝ) : ℂ) * ∑ Y ∈ range N0,
          conv_KJ N0 J G1 ((Y + u * dr) % N0) * conj (conv_KJ N0 J G0 Y)‖ +
      ∑ H ∈ (Icc (-(4 * (J : ℤ))) (4 * (J : ℤ))).filter (· ≠ 0),
        (if (K : ℤ) ∣ H * (u : ℤ) then M1
         else min M1 (1 / (2 * dn (((H * (u : ℤ) : ℤ) : ℝ) / (K : ℝ))))) := by
  intro N0 K
  have hN0_1 : 1 ≤ N0 := by omega
  have h4J_N0 : 4 * J < N0 := h4J.trans_le (Nat.pow_le_pow_right (by norm_num) h12)
  have hQ0K : Q₀ * K = N0 := by rw [hQ0]; simp only [N0, K, ← pow_add, Nat.sub_add_cancel h12]
  set G1t := conv_KJ N0 J G1
  set G0c := fun x => conj (G0 x)
  set G0t := conv_KJ N0 J G0c
  have hG1t_le : ∀ y ∈ range N0, ‖G1t y‖ ≤ 1 := fun y _ => conv_KJ_norm_le_one N0 J hN0 hJ h4J_N0 G1 (fun x _ => hG1 x) y
  have hG0t_le : ∀ y ∈ range N0, ‖G0t y‖ ≤ 1 := fun y _ => conv_KJ_norm_le_one N0 J hN0 hJ h4J_N0 G0c (fun x _ => by simp only [G0c, Complex.norm_conj]; exact hG0 x) y
  have hG1f : ∀ y, G1t y = ∑ h ∈ range N0, coef N0 G1t h * eC ((h : ℝ) * (y : ℝ) / N0) :=
    fun y => by dsimp only [G1t]; rw [← conv_KJ_periodic]; exact fourier_inv N0 hN0_1 (conv_KJ N0 J G1) y
  have hG0f : ∀ y, G0t y = ∑ h ∈ range N0, coef N0 G0t h * eC ((h : ℝ) * (y : ℝ) / N0) :=
    fun y => by dsimp only [G0t]; rw [← conv_KJ_periodic]; exact fourier_inv N0 hN0_1 (conv_KJ N0 J G0c) y
  -- Rewrite sum via `conj_conv_KJ` and expand in Fourier modes `h1, h0 ∈ range N0`
  have hexp : ∑ v' ∈ Ico a0 b0, conv_KJ N0 J G1 (u * (v0 + Q₀ * v' + dr)) * conj (conv_KJ N0 J G0 (u * (v0 + Q₀ * v'))) =
      ((b0 - a0 : ℕ) : ℂ) * ((1 / (N0 : ℂ)) * ∑ Y ∈ range N0, G1t ((Y + u * dr) % N0) * G0t Y) +
      ∑ h1 ∈ range N0, ∑ h0 ∈ range N0,
        if h0 = (N0 - h1) % N0 then 0 else
        coef N0 G1t h1 * coef N0 G0t h0 *
          eC (((h1 : ℝ) * ((u * dr : ℕ) : ℝ) + ((h1 : ℝ) + h0) * ((u * v0 : ℕ) : ℝ)) / N0) *
          ∑ v' ∈ Ico a0 b0, eC ((((symR N0 h1 + symR N0 h0) * (u : ℤ) : ℤ) : ℝ) / K * (v' : ℝ)) := by
    have hpt : ∀ v' ∈ Ico a0 b0,
        conv_KJ N0 J G1 (u * (v0 + Q₀ * v' + dr)) * conj (conv_KJ N0 J G0 (u * (v0 + Q₀ * v'))) =
        ∑ h1 ∈ range N0, ∑ h0 ∈ range N0,
          coef N0 G1t h1 * coef N0 G0t h0 *
            eC (((h1 : ℝ) * ((u * dr : ℕ) : ℝ) + ((h1 : ℝ) + h0) * ((u * v0 : ℕ) : ℝ)) / N0) *
            eC ((((symR N0 h1 + symR N0 h0) * (u : ℤ) : ℤ) : ℝ) / K * (v' : ℝ)) := by
      intro v' _
      rw [conj_conv_KJ]; change G1t _ * G0t _ = _
      rw [hG1f _, hG0f _, sum_mul]
      apply sum_congr rfl; intro h1 _; rw [mul_sum]; apply sum_congr rfl; intro h0 _
      have he : eC ((h1 : ℝ) * ((u * (v0 + Q₀ * v' + dr) : ℕ) : ℝ) / N0) *
          eC ((h0 : ℝ) * ((u * (v0 + Q₀ * v') : ℕ) : ℝ) / N0) =
          eC (((h1 : ℝ) * ((u * dr : ℕ) : ℝ) + ((h1 : ℝ) + h0) * ((u * v0 : ℕ) : ℝ)) / N0) *
          eC ((((symR N0 h1 + symR N0 h0) * (u : ℤ) : ℤ) : ℝ) / K * (v' : ℝ)) := by
        rw [← eC_add, ← eC_add]
        have hQ0KR : (Q₀ : ℝ) * (K : ℝ) = (N0 : ℝ) := by exact_mod_cast hQ0K
        set k1 : ℤ := if 2 * h1 ≤ N0 then 0 else -1
        set k0 : ℤ := if 2 * h0 ≤ N0 then 0 else -1
        have hs1 : (symR N0 h1 : ℝ) = (h1 : ℝ) + (k1 : ℝ) * (N0 : ℝ) := by
          unfold symR; simp only [k1]; split_ifs <;> push_cast <;> ring
        have hs0 : (symR N0 h0 : ℝ) = (h0 : ℝ) + (k0 : ℝ) * (N0 : ℝ) := by
          unfold symR; simp only [k0]; split_ifs <;> push_cast <;> ring
        have hdiff : (h1 : ℝ) * ((u * (v0 + Q₀ * v' + dr) : ℕ) : ℝ) / N0 +
            (h0 : ℝ) * ((u * (v0 + Q₀ * v') : ℕ) : ℝ) / N0 =
            (((h1 : ℝ) * ((u * dr : ℕ) : ℝ) + ((h1 : ℝ) + h0) * ((u * v0 : ℕ) : ℝ)) / N0 +
            (((symR N0 h1 + symR N0 h0) * (u : ℤ) : ℤ) : ℝ) / K * (v' : ℝ)) +
            ((-(k1 + k0) * (Q₀ : ℤ) * (u : ℤ) * (v' : ℤ) : ℤ) : ℝ) := by
          have hQ0ne : (Q₀ : ℝ) ≠ 0 := by rw [hQ0]; positivity
          have hKne : (K : ℝ) ≠ 0 := by positivity
          push_cast; rw [hs1, hs0, ← hQ0KR]; field_simp; ring
        rw [hdiff, eC_add_int]
      calc coef N0 G1t h1 * eC ((h1 : ℝ) * ((u * (v0 + Q₀ * v' + dr) : ℕ) : ℝ) / N0) *
            (coef N0 G0t h0 * eC ((h0 : ℝ) * ((u * (v0 + Q₀ * v') : ℕ) : ℝ) / N0))
          = coef N0 G1t h1 * coef N0 G0t h0 *
            (eC ((h1 : ℝ) * ((u * (v0 + Q₀ * v' + dr) : ℕ) : ℝ) / N0) *
             eC ((h0 : ℝ) * ((u * (v0 + Q₀ * v') : ℕ) : ℝ) / N0)) := by ring
        _ = _ := by rw [he]; ring
    rw [sum_congr rfl hpt, sum_comm]
    have hswap : ∑ h1 ∈ range N0, ∑ v' ∈ Ico a0 b0, ∑ h0 ∈ range N0,
        coef N0 G1t h1 * coef N0 G0t h0 *
          eC (((h1 : ℝ) * ((u * dr : ℕ) : ℝ) + ((h1 : ℝ) + h0) * ((u * v0 : ℕ) : ℝ)) / N0) *
          eC ((((symR N0 h1 + symR N0 h0) * (u : ℤ) : ℤ) : ℝ) / K * (v' : ℝ)) =
        ∑ h1 ∈ range N0, ∑ h0 ∈ range N0,
          coef N0 G1t h1 * coef N0 G0t h0 *
            eC (((h1 : ℝ) * ((u * dr : ℕ) : ℝ) + ((h1 : ℝ) + h0) * ((u * v0 : ℕ) : ℝ)) / N0) *
            ∑ v' ∈ Ico a0 b0, eC ((((symR N0 h1 + symR N0 h0) * (u : ℤ) : ℤ) : ℝ) / K * (v' : ℝ)) := by
      apply sum_congr rfl; intro h1 _; rw [sum_comm]; apply sum_congr rfl; intro h0 _; rw [← mul_sum]
    rw [hswap, ← parseval_shift N0 hN0_1 G0t G1t (u * dr), mul_sum, ← sum_add_distrib]
    apply sum_congr rfl; intro h1 hh1
    have hh1lt : h1 < N0 := mem_range.1 hh1
    have hmem : (N0 - h1) % N0 ∈ range N0 := mem_range.2 (Nat.mod_lt _ (by omega))
    rw [← add_sum_erase _ _ hmem]
    have hrest : ∀ f : ℕ → ℂ, ∑ h0 ∈ range N0,
          (if h0 = (N0 - h1) % N0 then (0 : ℂ) else f h0) =
        ∑ h0 ∈ (range N0).erase ((N0 - h1) % N0), f h0 := by
      intro f; rw [← add_sum_erase _ _ hmem]; simp only [↓reduceIte, zero_add]
      apply sum_congr rfl; intro h0 hh0; simp only [ne_of_mem_erase hh0, ↓reduceIte]
    rw [hrest]; congr 1
    have hdvd : (N0 : ℤ) ∣ ((h1 : ℤ) + ((N0 - h1) % N0 : ℕ)) := by
      by_cases h0 : h1 = 0; subst h0; simp
      rw [Nat.mod_eq_of_lt (by omega)]; exact ⟨1, by omega⟩
    obtain ⟨kz, hkz⟩ := hdvd
    have he1 : eC (((h1 : ℝ) * ((u * dr : ℕ) : ℝ) + ((h1 : ℝ) + ((N0 - h1) % N0 : ℕ)) * ((u * v0 : ℕ) : ℝ)) / N0) =
        eC ((h1 : ℝ) * ((u * dr : ℕ) : ℝ) / N0) := by
      have hkzR : ((h1 : ℝ) + ((N0 - h1) % N0 : ℕ)) = (N0 : ℝ) * (kz : ℝ) := by
        have h0 : (((h1 : ℤ) + (((N0 - h1) % N0 : ℕ) : ℤ) : ℤ) : ℝ) = (((N0 : ℤ) * kz : ℤ) : ℝ) := by exact_mod_cast hkz
        push_cast at h0; exact h0
      have hN0ne : (N0 : ℝ) ≠ 0 := by positivity
      have harg : ((h1 : ℝ) * ((u * dr : ℕ) : ℝ) + ((h1 : ℝ) + ((N0 - h1) % N0 : ℕ)) * ((u * v0 : ℕ) : ℝ)) / N0 =
          (h1 : ℝ) * ((u * dr : ℕ) : ℝ) / N0 + ((kz * ((u * v0 : ℕ) : ℤ) : ℤ) : ℝ) := by
        rw [hkzR]; push_cast; field_simp
      rw [harg, eC_add_int]
    have he2 : ∀ v' ∈ Ico a0 b0,
        eC ((((symR N0 h1 + symR N0 ((N0 - h1) % N0)) * (u : ℤ) : ℤ) : ℝ) / K * (v' : ℝ)) = 1 := by
      intro v' _
      have hK_dvd : (K : ℤ) ∣ (symR N0 h1 + symR N0 ((N0 - h1) % N0)) := by
        have hN0_dvd : (N0 : ℤ) ∣ (symR N0 h1 + symR N0 ((N0 - h1) % N0)) := by
          have h1' : (N0 : ℤ) ∣ (symR N0 h1 - (h1 : ℤ)) := by
            unfold symR; split_ifs <;> [exact ⟨0, by ring⟩; exact ⟨-1, by ring⟩]
          have h2' : (N0 : ℤ) ∣ (symR N0 ((N0 - h1) % N0) - (((N0 - h1) % N0 : ℕ) : ℤ)) := by
            unfold symR; split_ifs <;> [exact ⟨0, by ring⟩; exact ⟨-1, by ring⟩]
          have hsum := dvd_add (dvd_add h1' h2') ⟨kz, hkz⟩
          have heq : (symR N0 h1 - (h1 : ℤ)) + (symR N0 ((N0 - h1) % N0) - (((N0 - h1) % N0 : ℕ) : ℤ)) +
              ((h1 : ℤ) + (((N0 - h1) % N0 : ℕ) : ℤ)) = symR N0 h1 + symR N0 ((N0 - h1) % N0) := by ring
          rwa [heq] at hsum
        exact dvd_trans ⟨(Q₀ : ℤ), by rw [← hQ0K]; push_cast; ring⟩ hN0_dvd
      obtain ⟨kt, hkt⟩ := hK_dvd
      have hKne : (K : ℝ) ≠ 0 := by positivity
      have harg : ((((symR N0 h1 + symR N0 ((N0 - h1) % N0)) * (u : ℤ) : ℤ) : ℝ) / K * (v' : ℝ)) =
          (0 : ℝ) + ((kt * (u : ℤ) * (v' : ℤ) : ℤ) : ℝ) := by
        have hktR : ((symR N0 h1 + symR N0 ((N0 - h1) % N0) : ℤ) : ℝ) = (K : ℝ) * (kt : ℝ) := by exact_mod_cast hkt
        push_cast at hktR ⊢; rw [hktR]; field_simp; ring
      rw [harg, eC_add_int]; simp [eC]
    rw [he1, sum_congr rfl he2, sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]; ring
  rw [hexp]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · -- Diagonal term
    rw [norm_mul, Complex.norm_natCast]
    have heqY : (1 / (N0 : ℂ)) * ∑ Y ∈ range N0, G1t ((Y + u * dr) % N0) * G0t Y =
        ((1 / (N0 : ℕ) : ℝ) : ℂ) * ∑ Y ∈ range N0, conv_KJ N0 J G1 ((Y + u * dr) % N0) * conj (conv_KJ N0 J G0 Y) := by
      congr 1; simp; apply sum_congr rfl; intro Y _; rw [conj_conv_KJ]
    rw [heqY]
    exact mul_le_mul_of_nonneg_right hcard (norm_nonneg _)
  · -- Off-diagonal term: group by `H = symR N0 h1 + symR N0 h0` and apply `sum_coef_mul_le_one`!
    let W : ℤ → ℝ := fun H =>
      if (K : ℤ) ∣ H * (u : ℤ) then M1
      else min M1 (1 / (2 * dn (((H * (u : ℤ) : ℤ) : ℝ) / (K : ℝ))))
    have hgeom : ∀ H : ℤ, ‖∑ v' ∈ Ico a0 b0, eC (((H * (u : ℤ) : ℤ) : ℝ) / (K : ℝ) * (v' : ℝ))‖ ≤ W H := by
      intro H
      have hcard' : ‖∑ v' ∈ Ico a0 b0, eC (((H * (u : ℤ) : ℤ) : ℝ) / (K : ℝ) * (v' : ℝ))‖ ≤ M1 := by
        calc ‖∑ v' ∈ Ico a0 b0, eC _‖ ≤ ∑ _v' ∈ Ico a0 b0, (1 : ℝ) :=
              (norm_sum_le _ _).trans (sum_le_sum fun _ _ => (norm_eC _).le)
          _ = ((b0 - a0 : ℕ) : ℝ) := by rw [sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
          _ ≤ M1 := hcard
      dsimp only [W]
      by_cases hdvd : (K : ℤ) ∣ H * (u : ℤ)
      · simp only [hdvd, ↓reduceIte]; exact hcard'
      · simp only [hdvd, ↓reduceIte]; refine le_min hcard' ?_
        set θ : ℝ := ((H * (u : ℤ) : ℤ) : ℝ) / (K : ℝ)
        have hdn_pos : 0 < dn θ := by
          have hnonint : ∀ k : ℤ, θ ≠ (k : ℝ) := by
            intro k heq
            have hKne : (K : ℝ) ≠ 0 := by positivity
            have hZ : ((H * (u : ℤ) : ℤ) : ℝ) = (((K : ℤ) * k : ℤ) : ℝ) := by
              have := congrArg (· * (K : ℝ)) heq; simp only [θ, div_mul_cancel₀ _ hKne] at this; push_cast at this ⊢; linarith
            exact hdvd ⟨k, by exact_mod_cast hZ⟩
          rcases eq_or_lt_of_le (abs_nonneg (θ - (round θ : ℝ))) with heq | hlt
          · exfalso; exact hnonint (round θ) (by linarith [abs_eq_zero.1 heq.symm])
          · exact hlt
        have heqI : ∑ v' ∈ Ico a0 b0, eC (θ * (v' : ℝ)) =
            ∑ k ∈ Ico (a0 : ℤ) ((a0 : ℤ) + ((b0 - a0 : ℕ) : ℤ)), eC ((k : ℝ) * θ) := by
          refine Finset.sum_bij (fun m _ => (m : ℤ)) ?_ ?_ ?_ ?_
          · intro m hm; simp only [mem_Ico] at hm ⊢; omega
          · intro m1 _ m2 _ h; exact_mod_cast h
          · intro k hk; simp only [mem_Ico] at hk; exact ⟨k.toNat, mem_Ico.2 (by omega), Int.toNat_of_nonneg (by omega)⟩
          · intro m _; push_cast; rw [mul_comm]
        rw [heqI]; exact norm_geom_sum_Ico_le_inv_dn (a0 : ℤ) (b0 - a0) θ hdn_pos
    -- Bound double sum over `(h1, h0)` by `∑_{H ∈ Icc (-4J) (4J), H ≠ 0} (∑_{h1 < N0} ‖coef G1t h1 * coef G0t ((H%N0 + N0 - h1) % N0)‖) * W H`
    calc ‖∑ h1 ∈ range N0, ∑ h0 ∈ range N0, if h0 = (N0 - h1) % N0 then (0 : ℂ) else _‖
        ≤ ∑ h1 ∈ range N0, ∑ h0 ∈ range N0,
            if h0 = (N0 - h1) % N0 ∨ Ktil N0 J h1 = 0 ∨ Ktil N0 J h0 = 0 then (0 : ℝ)
            else ‖coef N0 G1t h1 * coef N0 G0t h0‖ * W (symR N0 h1 + symR N0 h0) := by
          refine (norm_sum_le _ _).trans (sum_le_sum fun h1 _ => (norm_sum_le _ _).trans (sum_le_sum fun h0 _ => ?_))
          by_cases hdiag : h0 = (N0 - h1) % N0
          · simp [hdiag]
          · by_cases hK1 : Ktil N0 J h1 = 0
            · have hc1 : coef N0 G1t h1 = 0 := by rw [coef_conv_KJ N0 J hN0_1, hK1, mul_zero]
              simp [hdiag, hK1, hc1]
            · by_cases hK0 : Ktil N0 J h0 = 0
              · have hc0 : coef N0 G0t h0 = 0 := by rw [coef_conv_KJ N0 J hN0_1, hK0, mul_zero]
                simp [hdiag, hK1, hK0, hc0]
              · simp only [hdiag, hK1, hK0, or_self, ↓reduceIte]
                rw [norm_mul, norm_mul, norm_eC, mul_one]
                exact mul_le_mul_of_nonneg_left (hgeom _) (norm_nonneg _)
      _ ≤ ∑ H ∈ (Icc (-(4 * (J : ℤ))) (4 * (J : ℤ))).filter (· ≠ 0),
            (∑ h1 ∈ range N0, ‖coef N0 G1t h1 * coef N0 G0t (((H % (N0 : ℤ)).toNat + N0 - h1) % N0)‖) * W H := by
          -- Group `(h1, h0)` by `H = symR N0 h1 + symR N0 h0` via `sum_fiberwise_of_maps_to`!
          rw [← sum_product']
          set S_nz := (range N0 ×ˢ range N0).filter (fun p =>
            ¬ (p.2 = (N0 - p.1) % N0 ∨ Ktil N0 J p.1 = 0 ∨ Ktil N0 J p.2 = 0))
          have hrew : ∑ p ∈ range N0 ×ˢ range N0,
              (if p.2 = (N0 - p.1) % N0 ∨ Ktil N0 J p.1 = 0 ∨ Ktil N0 J p.2 = 0 then (0 : ℝ)
               else ‖coef N0 G1t p.1 * coef N0 G0t p.2‖ * W (symR N0 p.1 + symR N0 p.2)) =
              ∑ p ∈ S_nz, ‖coef N0 G1t p.1 * coef N0 G0t p.2‖ * W (symR N0 p.1 + symR N0 p.2) := by
            rw [sum_filter]; apply sum_congr rfl; intro p _; split_ifs <;> rfl
          rw [hrew]
          have hmaps : ∀ p ∈ S_nz, symR N0 p.1 + symR N0 p.2 ∈ (Icc (-(4 * (J : ℤ))) (4 * (J : ℤ))).filter (· ≠ 0) := by
            intro ⟨h1, h0⟩ hp; simp only [S_nz, mem_filter, mem_product, mem_range, not_or] at hp
            obtain ⟨⟨h1lt, h0lt⟩, hdiag, hK1, hK0⟩ := hp
            have ha1 := symR_abs_lt_twoJ N0 J h1 hN0 hJ h4J_N0 h1lt hK1
            have ha0 := symR_abs_lt_twoJ N0 J h0 hN0 hJ h4J_N0 h0lt hK0
            have hne : symR N0 h1 + symR N0 h0 ≠ 0 := by
              intro h00
              have hdvdN : (N0 : ℤ) ∣ ((h1 : ℤ) + (h0 : ℤ)) := by
                have ha : (N0 : ℤ) ∣ ((h1 : ℤ) - symR N0 h1) := by unfold symR; split_ifs <;> [exact ⟨0, by ring⟩; exact ⟨1, by ring⟩]
                have hb : (N0 : ℤ) ∣ ((h0 : ℤ) - symR N0 h0) := by unfold symR; split_ifs <;> [exact ⟨0, by ring⟩; exact ⟨1, by ring⟩]
                have hs := dvd_add ha hb
                rwa [show ((h1 : ℤ) - symR N0 h1) + ((h0 : ℤ) - symR N0 h0) = (h1 : ℤ) + (h0 : ℤ) by linarith] at hs
              obtain ⟨k, hk⟩ := hdvdN
              have h1Z : (h1 : ℤ) < (N0 : ℤ) := by exact_mod_cast h1lt
              have h0Z : (h0 : ℤ) < (N0 : ℤ) := by exact_mod_cast h0lt
              have hk0 : 0 ≤ k := by nlinarith
              have hk1 : k ≤ 1 := by nlinarith
              have : k = 0 ∨ k = 1 := by omega
              rcases this with rfl | rfl
              · have : h1 = 0 ∧ h0 = 0 := by omega
                rcases this with ⟨rfl, rfl⟩; exact hdiag (by simp)
              · apply hdiag; rw [Nat.mod_eq_of_lt (by omega)]; omega
            simp only [mem_filter, mem_Icc]
            have htri := abs_add_le (symR N0 h1) (symR N0 h0)
            rcases abs_le.1 (show |symR N0 h1 + symR N0 h0| ≤ 4 * (J : ℤ) by linarith) with ⟨hlo, hhi⟩
            exact ⟨⟨hlo, hhi⟩, hne⟩
          rw [← Finset.sum_fiberwise_of_maps_to hmaps]
          apply sum_le_sum; intro H _
          rw [sum_mul]
          -- Each fiber element `p = (h1, h0)` has `h0 = ((H % N0).toNat + N0 - h1) % N0`
          have hfiber_eq : ∀ p ∈ S_nz.filter (fun p => symR N0 p.1 + symR N0 p.2 = H),
              p.2 = ((H % (N0 : ℤ)).toNat + N0 - p.1) % N0 := by
            intro ⟨h1, h0⟩ hp; simp only [mem_filter, S_nz, mem_product, mem_range] at hp
            obtain ⟨⟨⟨h1lt, h0lt⟩, _⟩, hH⟩ := hp
            have hcong : ((h1 : ℤ) + (h0 : ℤ)) % (N0 : ℤ) = H % (N0 : ℤ) := by
              rw [← hH]; apply Int.ModEq.add
              · unfold symR; split_ifs <;> [rfl; exact (Int.sub_emod_right _ _).symm]
              · unfold symR; split_ifs <;> [rfl; exact (Int.sub_emod_right _ _).symm]
            have hHnat : ((H % (N0 : ℤ)).toNat : ℤ) = H % (N0 : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))
            have h2 : (((H % (N0 : ℤ)).toNat + N0 - h1 : ℕ) : ℤ) % (N0 : ℤ) = (h0 : ℤ) % (N0 : ℤ) := by
              have hsub : (((H % (N0 : ℤ)).toNat + N0 - h1 : ℕ) : ℤ) = H % (N0 : ℤ) + (N0 : ℤ) - (h1 : ℤ) := by omega
              rw [hsub, ← hcong, show ((h1 : ℤ) + (h0 : ℤ)) % (N0 : ℤ) + (N0 : ℤ) - (h1 : ℤ) =
                (((h1 : ℤ) + (h0 : ℤ)) % (N0 : ℤ) - (h1 : ℤ)) + (N0 : ℤ) by ring, Int.add_emod_right,
                Int.sub_emod, Int.emod_emod, ← Int.sub_emod, show (h1 : ℤ) + (h0 : ℤ) - (h1 : ℤ) = (h0 : ℤ) by ring]
            have h3 : ((H % (N0 : ℤ)).toNat + N0 - h1) % N0 = h0 % N0 := by exact_mod_cast h2
            rw [Nat.mod_eq_of_lt h0lt] at h3; exact h3.symm
          have hinj : Set.InjOn Prod.fst ((S_nz.filter (fun p => symR N0 p.1 + symR N0 p.2 = H)) : Set (ℕ × ℕ)) := by
            intro p1 hp1 p2 hp2 heq
            exact Prod.ext heq (by rw [hfiber_eq p1 hp1, hfiber_eq p2 hp2, heq])
          calc ∑ p ∈ S_nz.filter (fun p => symR N0 p.1 + symR N0 p.2 = H),
                ‖coef N0 G1t p.1 * coef N0 G0t p.2‖ * W (symR N0 p.1 + symR N0 p.2)
              = ∑ p ∈ S_nz.filter (fun p => symR N0 p.1 + symR N0 p.2 = H),
                  ‖coef N0 G1t p.1 * coef N0 G0t (((H % (N0 : ℤ)).toNat + N0 - p.1) % N0)‖ * W H :=
                sum_congr rfl fun p hp => by rw [(mem_filter.1 hp).2, hfiber_eq p hp]
            _ = ∑ h1 ∈ (S_nz.filter (fun p => symR N0 p.1 + symR N0 p.2 = H)).image Prod.fst,
                  ‖coef N0 G1t h1 * coef N0 G0t (((H % (N0 : ℤ)).toNat + N0 - h1) % N0)‖ * W H :=
                (Finset.sum_image (f := fun h1 => ‖coef N0 G1t h1 * coef N0 G0t (((H % (N0 : ℤ)).toNat + N0 - h1) % N0)‖ * W H) hinj).symm
            _ ≤ ∑ h1 ∈ range N0, ‖coef N0 G1t h1 * coef N0 G0t (((H % (N0 : ℤ)).toNat + N0 - h1) % N0)‖ * W H :=
                sum_le_sum_of_subset_of_nonneg (fun h1 hh1 => by
                  obtain ⟨p, hp, rfl⟩ := mem_image.1 hh1; exact (mem_product.1 (mem_filter.1 (mem_filter.1 hp).1).1).1)
                  (fun _ _ _ => mul_nonneg (norm_nonneg _) (by
                    dsimp only [W]; split_ifs
                    · linarith [show (0 : ℝ) ≤ ((b0 - a0 : ℕ) : ℝ) by positivity]
                    · refine le_min (by linarith [show (0 : ℝ) ≤ ((b0 - a0 : ℕ) : ℝ) by positivity]) ?_
                      have : 0 ≤ dn (((H * (u : ℤ) : ℤ) : ℝ) / (K : ℝ)) := abs_nonneg _; positivity))
      _ ≤ ∑ H ∈ (Icc (-(4 * (J : ℤ))) (4 * (J : ℤ))).filter (· ≠ 0), W H := by
          apply sum_le_sum; intro H _
          have hWnn : 0 ≤ W H := by
            dsimp only [W]; split_ifs
            · linarith [show (0 : ℝ) ≤ ((b0 - a0 : ℕ) : ℝ) by positivity]
            · refine le_min (by linarith [show (0 : ℝ) ≤ ((b0 - a0 : ℕ) : ℝ) by positivity]) ?_
              have : 0 ≤ dn (((H * (u : ℤ) : ℤ) : ℝ) / (K : ℝ)) := abs_nonneg _; positivity
          exact mul_le_of_le_one_left hWnn (sum_coef_mul_le_one N0 hN0_1 G1t G0t hG1t_le hG0t_le (H % (N0 : ℤ)).toNat)

private theorem FwW_sm_mod_v {n L μ₁ μ₂ s J : ℕ} (h12 : μ₁ ≤ μ₂) (α : ℝ) (v y : ℕ) :
    FwW_sm n L μ₂ (2 ^ μ₁) s J α v y = FwW_sm n L μ₂ (2 ^ μ₁) s J α (v % 2 ^ (μ₂ - μ₁)) y := by
  unfold FwW_sm conv_KJ
  apply sum_congr rfl; intro t _
  rw [FwW_mod_v h12 α v _]

set_option maxHeartbeats 600000 in
private theorem win_step5_per_u (L n U V d μ₁ μ₂ Q₀ J T_J r s ρ u : ℕ) (α : ℝ) (M1 : ℝ)
    (hs1 : 1 ≤ s) (h12 : μ₁ ≤ μ₂) (h2L : μ₂ ≤ L) (hQ0 : Q₀ = 2 ^ (μ₂ - μ₁))
    (hN0_8 : 8 ≤ 2 ^ μ₂) (hJ1 : 1 ≤ J) (h4J : 4 * J < 2 ^ μ₁) (h4J_N0 : 4 * J < 2 ^ μ₂)
    (hT2 : 2 ≤ T_J) (hT_le : 2 * T_J ≤ 2 ^ μ₁)
    (hT_div : (T_J : ℝ) / ((2 ^ μ₁ : ℕ) : ℝ) = (2 : ℝ) ^ (-(ρ : ℝ)))
    (hN0_JT : 1 / 3 * ((2 ^ μ₂ : ℝ) / ((J : ℝ) * (T_J : ℝ))) ^ 3 ≤ (T_J : ℝ) / ((2 ^ μ₁ : ℕ) : ℝ))
    (hM1 : M1 = (V : ℝ) / (Q₀ : ℝ) + 1) :
    ‖∑ v ∈ (Ioc V (2 * V)).filter (fun v => (u + 2 ^ μ₁ * s) * (v + d * r) ≤ n - 1 ∧ u + 2 ^ μ₁ * s ≤ 2 * U),
      FwW_sm n L μ₂ (2 ^ μ₁) s J α (v + d * r) (u * (v + d * r)) *
      conj (FwW_sm n L μ₂ (2 ^ μ₁) s J α v (u * v))‖ ≤
      M1 * ∑ v0 ∈ range Q₀,
        (‖DII α μ₂ n (u * d * r) (2 ^ μ₁ * s * v0) (2 ^ μ₁ * s * d * r)‖ + 18 * (2 : ℝ) ^ (-(ρ : ℝ))) +
      (Q₀ : ℝ) * ∑ H ∈ (Icc (-(4 * (J : ℤ))) (4 * (J : ℤ))).filter (· ≠ 0),
        (if ((2 ^ μ₁ : ℕ) : ℤ) ∣ H * (u : ℤ) then M1
         else min M1 (1 / (2 * dn (((H * (u : ℤ) : ℤ) : ℝ) / ((2 ^ μ₁ : ℕ) : ℝ))))) := by
  have hQpos : 0 < Q₀ := by rw [hQ0]; positivity
  have hM1nn : 0 ≤ M1 := by rw [hM1]; positivity
  set S_v := (Ioc V (2 * V)).filter (fun v => (u + 2 ^ μ₁ * s) * (v + d * r) ≤ n - 1 ∧ u + 2 ^ μ₁ * s ≤ 2 * U)
  by_cases hUcond : u + 2 ^ μ₁ * s ≤ 2 * U
  · set Vhi := min (2 * V) ((n - 1) / (u + 2 ^ μ₁ * s) - d * r)
    have hSv_eq : S_v = Ioc V Vhi := by
      ext v; simp only [S_v, mem_filter, mem_Ioc, hUcond, and_true, Vhi, le_min_iff]
      have huqs_pos : 0 < u + 2 ^ μ₁ * s := by have : 1 ≤ 2 ^ μ₁ := Nat.one_le_two_pow; nlinarith
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        have h4 : v + d * r ≤ (n - 1) / (u + 2 ^ μ₁ * s) := (Nat.le_div_iff_mul_le huqs_pos).2 (by rw [mul_comm]; exact h3)
        exact ⟨h1, h2, by omega⟩
      · rintro ⟨h1, h2, h3⟩
        have h4 : v + d * r ≤ (n - 1) / (u + 2 ^ μ₁ * s) := by omega
        exact ⟨⟨h1, h2⟩, by rw [mul_comm]; exact (Nat.le_div_iff_mul_le huqs_pos).1 h4⟩
    have hpart : ∑ v ∈ S_v,
        FwW_sm n L μ₂ (2 ^ μ₁) s J α (v + d * r) (u * (v + d * r)) *
        conj (FwW_sm n L μ₂ (2 ^ μ₁) s J α v (u * v)) =
        ∑ v0 ∈ range Q₀, ∑ v' ∈ Ico ((V + Q₀ - v0) / Q₀) ((max V Vhi + Q₀ - v0) / Q₀),
          FwW_sm n L μ₂ (2 ^ μ₁) s J α (v0 + d * r) (u * (v0 + Q₀ * v' + d * r)) *
          conj (FwW_sm n L μ₂ (2 ^ μ₁) s J α v0 (u * (v0 + Q₀ * v'))) := by
      rw [← Finset.sum_sigma (range Q₀) (fun v0 => Ico ((V + Q₀ - v0) / Q₀) ((max V Vhi + Q₀ - v0) / Q₀))
        (fun p => FwW_sm n L μ₂ (2 ^ μ₁) s J α (p.1 + d * r) (u * (p.1 + Q₀ * p.2 + d * r)) *
          conj (FwW_sm n L μ₂ (2 ^ μ₁) s J α p.1 (u * (p.1 + Q₀ * p.2))))]
      refine Finset.sum_bij (fun v _ => ⟨v % Q₀, v / Q₀⟩) ?_ ?_ ?_ ?_
      · intro v hv; rw [hSv_eq, mem_Ioc] at hv
        simp only [mem_sigma, mem_range, mem_Ico]
        refine ⟨Nat.mod_lt _ hQpos, ?_, ?_⟩
        · by_contra hgt; push Not at hgt
          have h1 := Nat.div_add_mod (V + Q₀ - v % Q₀) Q₀
          have h2 := Nat.mod_add_div v Q₀
          have h3 := Nat.mod_lt (V + Q₀ - v % Q₀) hQpos
          have h4 := Nat.mul_le_mul_left Q₀ (show v / Q₀ + 1 ≤ (V + Q₀ - v % Q₀) / Q₀ by omega)
          have h5 : v % Q₀ < Q₀ := Nat.mod_lt v hQpos
          have hexp : Q₀ * (v / Q₀ + 1) = Q₀ * (v / Q₀) + Q₀ := by ring
          omega
        · have hle : v / Q₀ + 1 ≤ (max V Vhi + Q₀ - v % Q₀) / Q₀ := (Nat.le_div_iff_mul_le hQpos).2 (by
            rw [mul_comm]; have h2 := Nat.mod_add_div v Q₀; have h3 : Vhi ≤ max V Vhi := le_max_right _ _
            have h4 : v % Q₀ < Q₀ := Nat.mod_lt v hQpos
            have hmul : Q₀ * (v / Q₀ + 1) = Q₀ * (v / Q₀) + Q₀ := by ring
            omega)
          omega
      · intro v1 _ v2 _ heq
        have h1 : v1 % Q₀ = v2 % Q₀ := congrArg Sigma.fst heq
        have h2 : v1 / Q₀ = v2 / Q₀ := by simpa using congrArg Sigma.snd heq
        have hd1 := Nat.mod_add_div v1 Q₀; have hd2 := Nat.mod_add_div v2 Q₀
        rw [h1, h2] at hd1; linarith
      · intro ⟨v0, v'⟩ hp; simp only [mem_sigma, mem_range, mem_Ico] at hp
        refine ⟨v0 + Q₀ * v', ?_, ?_⟩
        · rw [hSv_eq, mem_Ioc]
          have h1 : V < v0 + Q₀ * v' := by
            have hd := Nat.div_add_mod (V + Q₀ - v0) Q₀
            have hm := Nat.mod_lt (V + Q₀ - v0) hQpos
            have hmul := Nat.mul_le_mul_left Q₀ hp.2.1
            omega
          have h2 : v0 + Q₀ * v' ≤ max V Vhi := by
            have hd := Nat.div_add_mod (max V Vhi + Q₀ - v0) Q₀
            have hmul := Nat.mul_le_mul_left Q₀ (show v' + 1 ≤ (max V Vhi + Q₀ - v0) / Q₀ by omega)
            have hexp : Q₀ * (v' + 1) = Q₀ * v' + Q₀ := by ring
            omega
          have h3 : V < Vhi := by by_contra hle; rw [max_eq_left (by omega)] at h2; omega
          rw [max_eq_right h3.le] at h2; exact ⟨h1, h2⟩
        · have hm : (v0 + Q₀ * v') % Q₀ = v0 := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp.1]
          have hd : (v0 + Q₀ * v') / Q₀ = v' := by rw [Nat.add_mul_div_left _ _ hQpos, Nat.div_eq_of_lt hp.1, zero_add]
          ext; exact hm; simp [hd]
      · intro v _
        have hmod : v = v % Q₀ + Q₀ * (v / Q₀) := (Nat.mod_add_div v Q₀).symm
        have hsm1 : FwW_sm n L μ₂ (2 ^ μ₁) s J α (v + d * r) (u * (v + d * r)) =
            FwW_sm n L μ₂ (2 ^ μ₁) s J α (v % Q₀ + d * r) (u * (v + d * r)) := by
          rw [FwW_sm_mod_v h12 α (v + d * r), FwW_sm_mod_v h12 α (v % Q₀ + d * r)]
          have h1 : (v + d * r) % 2 ^ (μ₂ - μ₁) = (v % Q₀ + d * r) % 2 ^ (μ₂ - μ₁) := by
            rw [hQ0]; simp [Nat.add_mod]
          rw [h1]
        have hsm0 : FwW_sm n L μ₂ (2 ^ μ₁) s J α v (u * v) =
            FwW_sm n L μ₂ (2 ^ μ₁) s J α (v % Q₀) (u * v) := by
          rw [hQ0]; exact FwW_sm_mod_v h12 α v (u * v)
        have harg1 : u * (v + d * r) = u * (v % Q₀ + Q₀ * (v / Q₀) + d * r) := by rw [← hmod]
        have harg0 : u * v = u * (v % Q₀ + Q₀ * (v / Q₀)) := by rw [← hmod]
        rw [hsm1, hsm0]
        exact congrArg₂ (· * ·)
          (congrArg (FwW_sm n L μ₂ (2 ^ μ₁) s J α (v % Q₀ + d * r)) harg1)
          (congrArg (fun z => conj (FwW_sm n L μ₂ (2 ^ μ₁) s J α (v % Q₀) z)) harg0)
    rw [hpart]
    refine (norm_sum_le _ _).trans ?_
    have hper_v0 : ∀ v0 ∈ range Q₀,
        ‖∑ v' ∈ Ico ((V + Q₀ - v0) / Q₀) ((max V Vhi + Q₀ - v0) / Q₀),
          FwW_sm n L μ₂ (2 ^ μ₁) s J α (v0 + d * r) (u * (v0 + Q₀ * v' + d * r)) *
          conj (FwW_sm n L μ₂ (2 ^ μ₁) s J α v0 (u * (v0 + Q₀ * v')))‖ ≤
        M1 * (‖DII α μ₂ n (u * d * r) (2 ^ μ₁ * s * v0) (2 ^ μ₁ * s * d * r)‖ + 18 * (2 : ℝ) ^ (-(ρ : ℝ))) +
        ∑ H ∈ (Icc (-(4 * (J : ℤ))) (4 * (J : ℤ))).filter (· ≠ 0),
          (if ((2 ^ μ₁ : ℕ) : ℤ) ∣ H * (u : ℤ) then M1
           else min M1 (1 / (2 * dn (((H * (u : ℤ) : ℤ) : ℝ) / ((2 ^ μ₁ : ℕ) : ℝ))))) := by
      intro v0 hv0
      have ha0b0 : (V + Q₀ - v0) / Q₀ ≤ (max V Vhi + Q₀ - v0) / Q₀ :=
        Nat.div_le_div_right (by have := le_max_left V Vhi; omega)
      have hcard_le : (((max V Vhi + Q₀ - v0) / Q₀ - (V + Q₀ - v0) / Q₀ : ℕ) : ℝ) ≤ M1 := by
        have hmax_le : max V Vhi ≤ 2 * V := max_le (by omega) (min_le_left _ _)
        have h1 : (max V Vhi + Q₀ - v0) / Q₀ - (V + Q₀ - v0) / Q₀ ≤ V / Q₀ + 1 := by
          have hd1 := Nat.div_add_mod (V + Q₀ - v0) Q₀
          have hd2 := Nat.div_add_mod (max V Vhi + Q₀ - v0) Q₀
          have hm1 := Nat.mod_lt (V + Q₀ - v0) hQpos
          have hm2 := Nat.mod_lt (max V Vhi + Q₀ - v0) hQpos
          have hd3 := Nat.div_add_mod V Q₀
          have hv0' := mem_range.1 hv0
          by_contra hlt; push Not at hlt
          have hge : (V + Q₀ - v0) / Q₀ + V / Q₀ + 2 ≤ (max V Vhi + Q₀ - v0) / Q₀ := by omega
          have hmul := Nat.mul_le_mul_left Q₀ hge
          have hm3 := Nat.mod_lt V hQpos
          have hsub : max V Vhi + Q₀ - v0 = (V + Q₀ - v0) + (max V Vhi - V) := by omega
          have hdiff : max V Vhi - V ≤ V := by omega
          have hexp : Q₀ * ((V + Q₀ - v0) / Q₀ + V / Q₀ + 2) =
              Q₀ * ((V + Q₀ - v0) / Q₀) + Q₀ * (V / Q₀) + 2 * Q₀ := by ring
          omega
        have h2 : ((V / Q₀ : ℕ) : ℝ) ≤ (V : ℝ) / (Q₀ : ℝ) := by
          rw [le_div_iff₀ (by positivity)]; exact_mod_cast Nat.div_mul_le_self V Q₀
        have h3 : (((max V Vhi + Q₀ - v0) / Q₀ - (V + Q₀ - v0) / Q₀ : ℕ) : ℝ) ≤ ((V / Q₀ : ℕ) : ℝ) + 1 := by
          exact_mod_cast h1
        rw [hM1]; linarith
      have hFwW_sm_eq : ∀ w y, conv_KJ (2 ^ μ₂) J (FwW n L μ₂ (2 ^ μ₁) s α w) y = FwW_sm n L μ₂ (2 ^ μ₁) s J α w y :=
        fun _ _ => rfl
      have hf := win_step5_fourier μ₁ μ₂ J Q₀ u (d * r) v0
        ((V + Q₀ - v0) / Q₀) ((max V Vhi + Q₀ - v0) / Q₀)
        (FwW n L μ₂ (2 ^ μ₁) s α (v0 + d * r)) (FwW n L μ₂ (2 ^ μ₁) s α v0) M1
        h12 hQ0 hN0_8 hJ1 h4J ha0b0 hcard_le (fun y => (norm_FwW _ _ _ _ _ _ _ _).le) (fun y => (norm_FwW _ _ _ _ _ _ _ _).le)
      dsimp only at hf
      simp_rw [hFwW_sm_eq] at hf
      refine hf.trans (add_le_add ?_ le_rfl)
      have huns := win_unsmooth_diag_err (n := n) (s := s) h12 h2L hN0_8 hJ1 h4J_N0 hT2 hT_le α v0 (d * r) (u * (d * r)) hN0_JT
      have hDII : ((1 / (2 ^ μ₂ : ℕ) : ℝ) : ℂ) * ∑ Y ∈ range (2 ^ μ₂),
          FwW n L μ₂ (2 ^ μ₁) s α (v0 + d * r) (Y + u * (d * r)) * conj (FwW n L μ₂ (2 ^ μ₁) s α v0 Y) =
          DII α μ₂ n (u * d * r) (2 ^ μ₁ * s * v0) (2 ^ μ₁ * s * d * r) := by
        rw [← G_four_eq_DII h2L α (u * d * r) (2 ^ μ₁ * s * v0) (2 ^ μ₁ * s * d * r)]
        apply congrArg (((1 / (2 ^ μ₂ : ℕ) : ℝ) : ℂ) * ·)
        apply sum_congr rfl; intro Y _
        unfold FwW
        rw [show Y + u * (d * r) + 2 ^ μ₁ * s * (v0 + d * r) = Y + u * d * r + 2 ^ μ₁ * s * v0 + 2 ^ μ₁ * s * d * r by ring,
          show Y + u * (d * r) = Y + u * d * r by ring]
      have hdiag_le : ‖((1 / (2 ^ μ₂ : ℕ) : ℝ) : ℂ) * ∑ Y ∈ range (2 ^ μ₂),
          FwW_sm n L μ₂ (2 ^ μ₁) s J α (v0 + d * r) ((Y + u * (d * r)) % 2 ^ μ₂) * conj (FwW_sm n L μ₂ (2 ^ μ₁) s J α v0 Y)‖ ≤
          ‖DII α μ₂ n (u * d * r) (2 ^ μ₁ * s * v0) (2 ^ μ₁ * s * d * r)‖ + 18 * (2 : ℝ) ^ (-(ρ : ℝ)) := by
        have hsub : ((1 / (2 ^ μ₂ : ℕ) : ℝ) : ℂ) * ∑ Y ∈ range (2 ^ μ₂),
            FwW_sm n L μ₂ (2 ^ μ₁) s J α (v0 + d * r) ((Y + u * (d * r)) % 2 ^ μ₂) * conj (FwW_sm n L μ₂ (2 ^ μ₁) s J α v0 Y) -
            DII α μ₂ n (u * d * r) (2 ^ μ₁ * s * v0) (2 ^ μ₁ * s * d * r) =
            ((1 / (2 ^ μ₂ : ℕ) : ℝ) : ℂ) * ∑ Y ∈ range (2 ^ μ₂),
              (FwW_sm n L μ₂ (2 ^ μ₁) s J α (v0 + d * r) ((Y + u * (d * r)) % 2 ^ μ₂) * conj (FwW_sm n L μ₂ (2 ^ μ₁) s J α v0 Y) -
               FwW n L μ₂ (2 ^ μ₁) s α (v0 + d * r) (Y + u * (d * r)) * conj (FwW n L μ₂ (2 ^ μ₁) s α v0 Y)) := by
          rw [← hDII, ← mul_sub, ← sum_sub_distrib]
        have htri := norm_sub_norm_le
          (((1 / (2 ^ μ₂ : ℕ) : ℝ) : ℂ) * ∑ Y ∈ range (2 ^ μ₂),
            FwW_sm n L μ₂ (2 ^ μ₁) s J α (v0 + d * r) ((Y + u * (d * r)) % 2 ^ μ₂) * conj (FwW_sm n L μ₂ (2 ^ μ₁) s J α v0 Y))
          (DII α μ₂ n (u * d * r) (2 ^ μ₁ * s * v0) (2 ^ μ₁ * s * d * r))
        rw [hsub] at htri; rw [mul_div_assoc, hT_div] at huns; linarith
      exact mul_le_mul_of_nonneg_left hdiag_le hM1nn
    calc ∑ v0 ∈ range Q₀, ‖∑ v' ∈ _, _‖
        ≤ ∑ v0 ∈ range Q₀, _ := sum_le_sum hper_v0
      _ = _ := by rw [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
  · have hemp : S_v = ∅ := by rw [filter_eq_empty_iff]; intro v _; simp [hUcond]
    rw [hemp, sum_empty, norm_zero]
    exact add_nonneg (mul_nonneg hM1nn (sum_nonneg fun _ _ => by positivity))
      (mul_nonneg (by positivity) (sum_nonneg fun _ _ => by
        split_ifs; exact hM1nn
        exact le_min hM1nn (div_nonneg (by norm_num) (mul_nonneg (by norm_num) (abs_nonneg _)))))

private theorem win_step5_offdiag (L μo μi σ ρ U V μ₁ μ₂ Q₀ J : ℕ) (M1 : ℝ)
    (hU : U = 2 ^ (μo - 1)) (hV : V = 2 ^ (μi - 1))
    (hμ₁ : μ₁ = μo - 2 * ρ) (hμ₂ : μ₂ = σ + 2 * ρ + 2)
    (hQ0 : Q₀ = 2 ^ (μ₂ - μ₁)) (hJ : J = Q₀ * 2 ^ (2 * ρ - 1))
    (hP : PCond L μo μi σ ρ) (hμo : 1 ≤ μo) (hμi : 1 ≤ μi)
    (h4J : 4 * J < 2 ^ μ₁) (h4J_N0 : 4 * J < 2 ^ μ₂)
    (hM1 : M1 = (V : ℝ) / (Q₀ : ℝ) + 1) (hV_Q0 : (Q₀ : ℝ) * M1 ≤ 2 * (V : ℝ)) :
    (Q₀ : ℝ) * ∑ u ∈ Ioc U (2 * U),
      ∑ H ∈ (Icc (-(4 * (J : ℤ))) (4 * (J : ℤ))).filter (· ≠ 0),
        (if ((2 ^ μ₁ : ℕ) : ℤ) ∣ H * (u : ℤ) then M1
         else min M1 (1 / (2 * dn (((H * (u : ℤ) : ℤ) : ℝ) / ((2 ^ μ₁ : ℕ) : ℝ))))) ≤
      4 * (U : ℝ) * (V : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ)) := by
  obtain ⟨⟨hμoσ, hμ₂L⟩, hP2, hP3, ⟨hρ24, hP4b, hP4c⟩⟩ := hP
  have hM1nn : 0 ≤ M1 := by rw [hM1]; positivity
  rw [sum_comm]
  have hper_H : ∀ H ∈ (Icc (-(4 * (J : ℤ))) (4 * (J : ℤ))).filter (· ≠ 0),
      ∑ u ∈ Ioc U (2 * U),
          (if ((2 ^ μ₁ : ℕ) : ℤ) ∣ H * (u : ℤ) then M1
           else min M1 (1 / (2 * dn (((H * (u : ℤ) : ℤ) : ℝ) / ((2 ^ μ₁ : ℕ) : ℝ))))) ≤
        2 * (U : ℝ) * (M1 * (2 : ℝ) ^ (H.natAbs.factorization 2) / (2 : ℝ) ^ μ₁ + (μ₁ : ℝ)) := by
    intro H hH
    have hHne : H ≠ 0 := (mem_filter.1 hH).2
    have hH1 : 0 < |H| := abs_pos.2 hHne
    have hH2 : |H| < (2 : ℤ) ^ μ₁ := by
      have := mem_Icc.1 (mem_filter.1 hH).1
      have h4J_Z : (4 * (J : ℤ)) < (2 : ℤ) ^ μ₁ := by exact_mod_cast h4J
      rw [abs_lt]; omega
    have hreidx : ∑ u ∈ Ioc U (2 * U),
          (if ((2 ^ μ₁ : ℕ) : ℤ) ∣ H * (u : ℤ) then M1
           else min M1 (1 / (2 * dn (((H * (u : ℤ) : ℤ) : ℝ) / ((2 ^ μ₁ : ℕ) : ℝ))))) =
        ∑ bz ∈ Ico ((U + 1 : ℕ) : ℤ) (((U + 1 : ℕ) : ℤ) + (U : ℤ)),
          (if ((2 : ℤ) ^ μ₁) ∣ H * bz then M1
           else min M1 (1 / (2 * dn ((H * bz : ℝ) / (2 : ℝ) ^ μ₁)))) := by
      refine Finset.sum_bij (fun u _ => (u : ℤ)) ?_ ?_ ?_ ?_
      · intro u hu; simp only [mem_Ioc, mem_Ico] at hu ⊢; omega
      · intro u1 _ u2 _ h; exact_mod_cast h
      · intro bz hbz; simp only [mem_Ico] at hbz; exact ⟨bz.toNat, mem_Ioc.2 (by omega), Int.toNat_of_nonneg (by omega)⟩
      · intro u _; push_cast; rfl
    rw [hreidx]
    have hleU : 2 ^ μ₁ ≤ U := by rw [hU]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    exact lemma_OD_first μ₁ H hH1 hH2 ((U + 1 : ℕ) : ℤ) U hleU M1 hM1nn
  have hsum_v2 := sum_two_pow_v2_IccZ_le (4 * J)
  have hcard_H : (((Icc (-(4 * (J : ℤ))) (4 * (J : ℤ))).filter (· ≠ 0)).card : ℝ) ≤ 8 * (J : ℝ) := by
    have hsub : (Icc (-(4 * (J : ℤ))) (4 * (J : ℤ))).filter (· ≠ 0) ⊆ (Icc (-(4 * (J : ℤ))) (4 * (J : ℤ))).erase 0 := by
      intro x hx; simp only [mem_filter, mem_erase] at hx ⊢; exact ⟨hx.2, hx.1⟩
    have h0mem : (0 : ℤ) ∈ Icc (-(4 * (J : ℤ))) (4 * (J : ℤ)) := by simp only [mem_Icc]; omega
    have hc : ((Icc (-(4 * (J : ℤ))) (4 * (J : ℤ))).erase 0).card = 8 * J := by
      rw [card_erase_of_mem h0mem, Int.card_Icc]; omega
    exact_mod_cast (card_le_card hsub).trans hc.le
  have hlog4J : ((Nat.log 2 (4 * J) + 1 : ℕ) : ℝ) ≤ (L : ℝ) + 3 := by
    have h4J_le : 4 * J ≤ 2 ^ L := h4J_N0.le.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
    have h1 : Nat.log 2 (4 * J) ≤ L := by
      have := Nat.log_mono_right (b := 2) h4J_le; rwa [Nat.log_pow (by norm_num)] at this
    exact_mod_cast (by omega : Nat.log 2 (4 * J) + 1 ≤ L + 3)
  have ht1 : 2 * (V : ℝ) * (2 * (U : ℝ)) * (2 * ((4 * J : ℕ) : ℝ) * ((L : ℝ) + 3)) / (2 : ℝ) ^ μ₁ ≤
      2 * (U : ℝ) * (V : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ)) := by
    have h1 : 16 * (J : ℝ) * ((L : ℝ) + 3) ≤ (2 : ℝ) ^ μ₁ * (2 : ℝ) ^ (-(ρ : ℝ)) := by
      have hc : L + 3 ≤ 2 ^ (Nat.clog 2 (L + 3)) := Nat.le_pow_clog (by norm_num) _
      have hN : 16 * J * (L + 3) ≤ 2 ^ (μ₁ - ρ) := by
        calc 16 * J * (L + 3) ≤ 16 * J * 2 ^ (Nat.clog 2 (L + 3)) := Nat.mul_le_mul_left _ hc
          _ = 2 ^ (4 + (μ₂ - μ₁) + (2 * ρ - 1) + Nat.clog 2 (L + 3)) := by
              rw [hJ, hQ0, show 16 = 2 ^ 4 by norm_num, ← pow_add, ← pow_add, ← pow_add]; congr 1; omega
          _ ≤ 2 ^ (μ₁ - ρ) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hR : 16 * (J : ℝ) * ((L : ℝ) + 3) ≤ (2 : ℝ) ^ (μ₁ - ρ) := by exact_mod_cast hN
      have heq : (2 : ℝ) ^ μ₁ * (2 : ℝ) ^ (-(ρ : ℝ)) = (2 : ℝ) ^ (μ₁ - ρ) := by
        rw [show (2 : ℝ) ^ μ₁ = (2 : ℝ) ^ (μ₁ - ρ) * (2 : ℝ) ^ ρ by rw [← pow_add, Nat.sub_add_cancel (by omega)],
          Real.rpow_neg (by norm_num), Real.rpow_natCast]; field_simp
      linarith
    rw [div_le_iff₀ (by positivity)]
    have : 2 * (V : ℝ) * (2 * (U : ℝ)) * (2 * ((4 * J : ℕ) : ℝ) * ((L : ℝ) + 3)) =
        2 * (U : ℝ) * (V : ℝ) * (16 * (J : ℝ) * ((L : ℝ) + 3)) := by push_cast; ring
    rw [this]; nlinarith [show (0 : ℝ) ≤ (U : ℝ) * (V : ℝ) by positivity]
  have ht2 : (Q₀ : ℝ) * (2 * (U : ℝ)) * (8 * (J : ℝ) * (μ₁ : ℝ)) ≤ 2 * (U : ℝ) * (V : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ)) := by
    have h1 : 8 * (Q₀ : ℝ) * (J : ℝ) * (μ₁ : ℝ) ≤ (V : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ)) := by
      have hc : 1 + μo ≤ 2 ^ (Nat.clog 2 (1 + μo)) := Nat.le_pow_clog (by norm_num) _
      have hN : 8 * Q₀ * J * μ₁ ≤ 2 ^ (μi - 1 - ρ) := by
        calc 8 * Q₀ * J * μ₁ ≤ 8 * Q₀ * J * 2 ^ (Nat.clog 2 (1 + μo)) :=
              Nat.mul_le_mul_left _ ((show μ₁ ≤ 1 + μo by omega).trans hc)
          _ = 2 ^ (3 + (μ₂ - μ₁) + (μ₂ - μ₁) + (2 * ρ - 1) + Nat.clog 2 (1 + μo)) := by
              rw [hJ, hQ0, show 8 = 2 ^ 3 by norm_num, ← pow_add, ← pow_add, ← pow_add, ← pow_add]; congr 1; omega
          _ ≤ 2 ^ (μi - 1 - ρ) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hR : 8 * (Q₀ : ℝ) * (J : ℝ) * (μ₁ : ℝ) ≤ (2 : ℝ) ^ (μi - 1 - ρ) := by exact_mod_cast hN
      have heq : (V : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ)) = (2 : ℝ) ^ (μi - 1 - ρ) := by
        rw [hV]; push_cast
        rw [show (2 : ℝ) ^ (μi - 1) = (2 : ℝ) ^ (μi - 1 - ρ) * (2 : ℝ) ^ ρ by rw [← pow_add, Nat.sub_add_cancel (by omega)],
          Real.rpow_neg (by norm_num), Real.rpow_natCast]; field_simp
      linarith
    nlinarith [show (0 : ℝ) ≤ (U : ℝ) by positivity]
  calc (Q₀ : ℝ) * ∑ H ∈ (Icc (-(4 * (J : ℤ))) (4 * (J : ℤ))).filter (· ≠ 0), ∑ u ∈ Ioc U (2 * U), _
      ≤ (Q₀ : ℝ) * ∑ H ∈ (Icc (-(4 * (J : ℤ))) (4 * (J : ℤ))).filter (· ≠ 0),
          2 * (U : ℝ) * (M1 * (2 : ℝ) ^ (H.natAbs.factorization 2) / (2 : ℝ) ^ μ₁ + (μ₁ : ℝ)) :=
        mul_le_mul_of_nonneg_left (sum_le_sum hper_H) (by positivity)
    _ = ((Q₀ : ℝ) * M1) * (2 * (U : ℝ)) *
          (∑ H ∈ (Icc (-(4 * (J : ℤ))) (4 * (J : ℤ))).filter (· ≠ 0), (2 : ℝ) ^ (H.natAbs.factorization 2)) / (2 : ℝ) ^ μ₁ +
        (Q₀ : ℝ) * (2 * (U : ℝ)) * ((((Icc (-(4 * (J : ℤ))) (4 * (J : ℤ))).filter (· ≠ 0)).card : ℝ) * (μ₁ : ℝ)) := by
        have hsum_add : ∑ H ∈ (Icc (-(4 * (J : ℤ))) (4 * (J : ℤ))).filter (· ≠ 0),
            2 * (U : ℝ) * (M1 * (2 : ℝ) ^ (H.natAbs.factorization 2) / (2 : ℝ) ^ μ₁ + (μ₁ : ℝ)) =
            2 * (U : ℝ) * M1 / (2 : ℝ) ^ μ₁ *
              (∑ H ∈ (Icc (-(4 * (J : ℤ))) (4 * (J : ℤ))).filter (· ≠ 0), (2 : ℝ) ^ (H.natAbs.factorization 2)) +
            2 * (U : ℝ) * ((((Icc (-(4 * (J : ℤ))) (4 * (J : ℤ))).filter (· ≠ 0)).card : ℝ) * (μ₁ : ℝ)) := by
          rw [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul, mul_add]
          congr 1
          rw [mul_sum, mul_sum]
          apply sum_congr rfl; intro H _; ring
        rw [hsum_add]; ring
    _ ≤ (2 * (V : ℝ)) * (2 * (U : ℝ)) * (2 * ((4 * J : ℕ) : ℝ) * ((L : ℝ) + 3)) / (2 : ℝ) ^ μ₁ +
        (Q₀ : ℝ) * (2 * (U : ℝ)) * (8 * (J : ℝ) * (μ₁ : ℝ)) := by
        apply add_le_add
        · apply div_le_div_of_nonneg_right _ (by positivity)
          have h1 := hsum_v2.trans (mul_le_mul_of_nonneg_left hlog4J (by positivity))
          have h2 := mul_le_mul hV_Q0 (le_refl (2 * (U : ℝ))) (by positivity) (by positivity)
          exact mul_le_mul h2 h1 (sum_nonneg fun _ _ => by positivity) (by positivity)
        · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard_H (by positivity)) (by positivity)
    _ ≤ 4 * (U : ℝ) * (V : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ)) := by linarith

/-- **Step 5 of Proposition W** (for fixed `r, s`): combines `win_step5_per_u` and `win_step5_offdiag`. -/
theorem win_step5_rs (L n μo μi σ ρ r s : ℕ) (α : ℝ)
    (hμo : 1 ≤ μo) (hμi : 1 ≤ μi) (hP : PCond L μo μi σ ρ)
    (_hr1 : 1 ≤ r) (_hr2 : r < 2 ^ ρ) (hs1 : 1 ≤ s) (_hs2 : s < 2 ^ (ρ / 2)) :
    let U : ℕ := 2 ^ (μo - 1)
    let V : ℕ := 2 ^ (μi - 1)
    let d : ℕ := 2 ^ (σ - μo)
    let μ₁ : ℕ := μo - 2 * ρ
    let q : ℕ := 2 ^ μ₁
    let μ₂ : ℕ := σ + 2 * ρ + 2
    let Q₀ : ℕ := 2 ^ (μ₂ - μ₁)
    let J : ℕ := Q₀ * 2 ^ (2 * ρ - 1)
    ∑ u ∈ Ioc U (2 * U),
      ‖∑ v ∈ (Ioc V (2 * V)).filter (fun v => (u + q * s) * (v + d * r) ≤ n - 1 ∧ u + q * s ≤ 2 * U),
        FwW_sm n L μ₂ q s J α (v + d * r) (u * (v + d * r)) * conj (FwW_sm n L μ₂ q s J α v (u * v))‖ ≤
      ((V : ℝ) / (Q₀ : ℝ) + 1) *
        ∑ u ∈ Ioc U (2 * U), ∑ v0 ∈ range Q₀,
          ‖DII α μ₂ n (u * d * r) (q * s * v0) (q * s * d * r)‖ +
      40 * (U : ℝ) * (V : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ)) := by
  intro U V d μ₁ q μ₂ Q₀ J
  have hP0 := hP
  obtain ⟨⟨hμoσ, hμ₂L⟩, hP2, hP3, ⟨hρ24, hP4b, hP4c⟩⟩ := hP
  have h12 : μ₁ ≤ μ₂ := by omega
  have h2L : μ₂ ≤ L := by omega
  have hN0_8 : 8 ≤ 2 ^ μ₂ := le_trans (by norm_num : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hQ0_le_V : Q₀ ≤ V / 2 := by
    calc Q₀ = 2 ^ (μ₂ - μ₁) := rfl
      _ ≤ 2 ^ (μi - 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = V / 2 := by
        simp only [V]; rw [show μi - 1 = (μi - 2) + 1 by omega, pow_succ, Nat.mul_div_cancel _ (by norm_num)]
  have hJ1 : 1 ≤ J := Nat.mul_pos Nat.one_le_two_pow Nat.one_le_two_pow
  have h4J : 4 * J < 2 ^ μ₁ := by
    have hlog : 1 ≤ Nat.clog 2 (L + 3) := Nat.clog_pos (by norm_num) (by omega)
    calc 4 * J = 2 ^ (2 + (μ₂ - μ₁) + (2 * ρ - 1)) := by
          simp only [J, Q₀]; rw [show 4 = 2 ^ 2 by norm_num, ← pow_add, ← pow_add]; congr 1; omega
      _ < 2 ^ μ₁ := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have h4J_N0 : 4 * J < 2 ^ μ₂ := h4J.trans_le (Nat.pow_le_pow_right (by norm_num) h12)
  set T_J := 2 ^ (μ₁ - ρ)
  have hT2 : 2 ≤ T_J := le_trans (by norm_num : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hT_le : 2 * T_J ≤ 2 ^ μ₁ := by simp only [T_J]; rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hT_div : (T_J : ℝ) / ((2 ^ μ₁ : ℕ) : ℝ) = (2 : ℝ) ^ (-(ρ : ℝ)) := by
    simp only [T_J]; push_cast
    rw [show (2 : ℝ) ^ μ₁ = (2 : ℝ) ^ (μ₁ - ρ) * (2 : ℝ) ^ ρ by rw [← pow_add, Nat.sub_add_cancel (by omega)],
      Real.rpow_neg (by norm_num), Real.rpow_natCast]; field_simp
  have hN0_JT : 1 / 3 * ((2 ^ μ₂ : ℝ) / ((J : ℝ) * (T_J : ℝ))) ^ 3 ≤ (T_J : ℝ) / ((2 ^ μ₁ : ℕ) : ℝ) := by
    rw [hT_div]
    have heq : (2 ^ μ₂ : ℝ) / ((J : ℝ) * (T_J : ℝ)) = 2 * (2 : ℝ) ^ (-(ρ : ℝ)) := by
      have hN : (2 ^ μ₂ : ℝ) = ((Q₀ : ℝ) * (2 : ℝ) ^ μ₁) := by
        simp only [Q₀]; push_cast; rw [← pow_add, Nat.sub_add_cancel h12]
      have hJeq : (J : ℝ) = (Q₀ : ℝ) * (2 : ℝ) ^ (2 * ρ - 1) := by simp only [J]; push_cast; rfl
      have hTeq : (T_J : ℝ) = (2 : ℝ) ^ (μ₁ - ρ) := by simp only [T_J]; push_cast; rfl
      rw [hN, hJeq, hTeq, Real.rpow_neg (by norm_num), Real.rpow_natCast]
      have h1 : (2 : ℝ) ^ μ₁ = (2 : ℝ) ^ (μ₁ - ρ) * (2 : ℝ) ^ ρ := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
      have h2 : (2 : ℝ) ^ (2 * ρ - 1) * 2 = (2 : ℝ) ^ ρ * (2 : ℝ) ^ ρ := by rw [← pow_succ, ← pow_add]; congr 1; omega
      have hQ0ne : (Q₀ : ℝ) ≠ 0 := by positivity
      rw [h1]; field_simp; nlinarith [h2]
    rw [heq]
    have hρR : (24 : ℝ) ≤ (ρ : ℝ) := by exact_mod_cast hρ24
    have h1 : (2 : ℝ) ^ (-(ρ : ℝ)) ≤ 1 / 4 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (show -(ρ : ℝ) ≤ -(24 : ℝ) by linarith)).trans
        (by rw [Real.rpow_neg (by norm_num)]; norm_num)
    have hpow : 1 / 3 * (2 * (2 : ℝ) ^ (-(ρ : ℝ))) ^ 3 = (8 / 3 : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ)) * ((2 : ℝ) ^ (-(ρ : ℝ))) ^ 2 := by ring
    rw [hpow]; nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-(ρ : ℝ))]
  set M1 : ℝ := (V : ℝ) / (Q₀ : ℝ) + 1
  have hV_Q0 : (Q₀ : ℝ) * M1 ≤ 2 * (V : ℝ) := by
    have h1 : (Q₀ : ℝ) ≤ (V : ℝ) := by exact_mod_cast (hQ0_le_V.trans (Nat.div_le_self V 2))
    have h2 : (Q₀ : ℝ) * M1 = (V : ℝ) + (Q₀ : ℝ) := by
      have hQ0ne : (Q₀ : ℝ) ≠ 0 := by positivity
      dsimp only [M1]; field_simp
    linarith
  have hsum_u : ∑ u ∈ Ioc U (2 * U),
      ‖∑ v ∈ (Ioc V (2 * V)).filter (fun v => (u + q * s) * (v + d * r) ≤ n - 1 ∧ u + q * s ≤ 2 * U),
        FwW_sm n L μ₂ q s J α (v + d * r) (u * (v + d * r)) * conj (FwW_sm n L μ₂ q s J α v (u * v))‖ ≤
      M1 * ∑ u ∈ Ioc U (2 * U), ∑ v0 ∈ range Q₀,
        (‖DII α μ₂ n (u * d * r) (q * s * v0) (q * s * d * r)‖ + 18 * (2 : ℝ) ^ (-(ρ : ℝ))) +
      (Q₀ : ℝ) * ∑ u ∈ Ioc U (2 * U),
        ∑ H ∈ (Icc (-(4 * (J : ℤ))) (4 * (J : ℤ))).filter (· ≠ 0),
          (if ((2 ^ μ₁ : ℕ) : ℤ) ∣ H * (u : ℤ) then M1
           else min M1 (1 / (2 * dn (((H * (u : ℤ) : ℤ) : ℝ) / ((2 ^ μ₁ : ℕ) : ℝ))))) := by
    have h1 := sum_le_sum fun u (_ : u ∈ Ioc U (2 * U)) =>
      win_step5_per_u L n U V d μ₁ μ₂ Q₀ J T_J r s ρ u α M1 hs1 h12 h2L rfl hN0_8 hJ1 h4J h4J_N0 hT2 hT_le hT_div hN0_JT rfl
    rw [sum_add_distrib, ← mul_sum, ← mul_sum] at h1
    exact h1
  have hoff_le := win_step5_offdiag L μo μi σ ρ U V μ₁ μ₂ Q₀ J M1 rfl rfl rfl rfl rfl rfl hP0 hμo hμi h4J h4J_N0 rfl hV_Q0
  have hdiag_err : M1 *
        ∑ u ∈ Ioc U (2 * U), ∑ v0 ∈ range Q₀,
          (‖DII α μ₂ n (u * d * r) (q * s * v0) (q * s * d * r)‖ + 18 * (2 : ℝ) ^ (-(ρ : ℝ))) ≤
      M1 * ∑ u ∈ Ioc U (2 * U), ∑ v0 ∈ range Q₀, ‖DII α μ₂ n (u * d * r) (q * s * v0) (q * s * d * r)‖ +
      36 * (U : ℝ) * (V : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ)) := by
    simp_rw [sum_add_distrib, sum_const, card_range, Nat.card_Ioc, show 2 * U - U = U by omega, nsmul_eq_mul, mul_add]
    apply add_le_add le_rfl
    have hre : M1 * ((U : ℝ) * ((Q₀ : ℝ) * (18 * (2 : ℝ) ^ (-(ρ : ℝ))))) =
        ((Q₀ : ℝ) * M1) * (18 * (U : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ))) := by ring
    rw [hre]
    nlinarith [show (0 : ℝ) ≤ 18 * (U : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ)) by positivity]
  linarith

/-! ## Part 4: Step 7 Assembly — `epsTBound` and `propW` -/

/-- **Steps 2–5 and 7 of Proposition `prop:wg15-W`**: `D8Windows6.EpsTBound`, PROVED unconditionally! -/
theorem epsTBound : D8Windows6.EpsTBound := by
  intro L n hn α hα μo μi σ ρ hμo hμi hP o ho
  have hP0 := hP
  obtain ⟨⟨hμoσ, hμ₂L⟩, hP2, hP3, ⟨hρ24, hP4b, hP4c⟩⟩ := hP
  set U : ℕ := 2 ^ (μo - 1)
  set V : ℕ := 2 ^ (μi - 1)
  set d : ℕ := 2 ^ (σ - μo)
  set R : ℕ := 2 ^ ρ
  set S : ℕ := 2 ^ (ρ / 2)
  set μ₁ : ℕ := μo - 2 * ρ
  set q : ℕ := 2 ^ μ₁
  set μ₂ : ℕ := σ + 2 * ρ + 2
  set Q₀ : ℕ := 2 ^ (μ₂ - μ₁)
  set J : ℕ := Q₀ * 2 ^ (2 * ρ - 1)
  have hdnα : dn (α - 1 / 2) ≤ 0.04 := (dn_le_abs _).trans hα
  have hQ0_le_V : Q₀ ≤ V / 2 := by
    calc Q₀ = 2 ^ (μ₂ - μ₁) := rfl
      _ ≤ 2 ^ (μi - 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = V / 2 := by
        simp only [V]; rw [show μi - 1 = (μi - 2) + 1 by omega, pow_succ, Nat.mul_div_cancel _ (by norm_num)]
  have hV_Q0 : ((V : ℝ) / (Q₀ : ℝ) + 1) * (Q₀ : ℝ) ≤ 2 * (V : ℝ) := by
    have h1 : (Q₀ : ℝ) ≤ (V : ℝ) := by exact_mod_cast (hQ0_le_V.trans (Nat.div_le_self V 2))
    have h2 : ((V : ℝ) / (Q₀ : ℝ) + 1) * (Q₀ : ℝ) = (V : ℝ) + (Q₀ : ℝ) := by
      have hQ0ne : (Q₀ : ℝ) ≠ 0 := by positivity
      field_simp
    linarith
  have hper_r : ∀ r ∈ Ico 1 R,
      ∑ v ∈ Ioc V (2 * V), ‖Tcorr U (n - 1) d (fNQ n L α) r v‖ ^ 2 ≤
        8 * (U : ℝ) ^ 2 * (V : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ)) +
        (2 * (U : ℝ) / (S : ℝ)) * ((U : ℝ) * (V : ℝ) +
          2 * ∑ s ∈ Ico 1 S,
            (((V : ℝ) / (Q₀ : ℝ) + 1) *
              ∑ u ∈ Ioc U (2 * U), ∑ v0 ∈ range Q₀,
                ‖DII α μ₂ n (u * d * r) (q * s * v0) (q * s * d * r)‖ +
             80 * (U : ℝ) * (V : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ)))) := by
    intro r hr
    have hr1 := (mem_Ico.1 hr).1; have hr2 := (mem_Ico.1 hr).2
    have h2 := win_step2 L n μo μi σ ρ r α hμo hμi hP0 hr1 hr2
    have h3 := win_step3 L n μo μi σ ρ r α hμo hμi hP0
    refine h2.trans ?_
    rw [add_comm]
    apply add_le_add le_rfl
    refine h3.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by norm_num))) (by positivity))
    apply sum_le_sum; intro s hs
    have hs1 := (mem_Ico.1 hs).1; have hs2 := (mem_Ico.1 hs).2
    have h4 := win_step4 L n μo μi σ ρ r s α hμo hμi hP0 hr1 hr2 hs1 hs2
    have h5 := win_step5_rs L n μo μi σ ρ r s α hμo hμi hP0 hr1 hr2 hs1 hs2
    have htri : ∑ u ∈ Ioc U (2 * U),
        ‖∑ v ∈ (Ioc V (2 * V)).filter (fun v => (u + q * s) * (v + d * r) ≤ n - 1 ∧ u + q * s ≤ 2 * U),
          FwW n L μ₂ q s α (v + d * r) (u * (v + d * r)) * conj (FwW n L μ₂ q s α v (u * v))‖ ≤
        (∑ u ∈ Ioc U (2 * U),
          ‖∑ v ∈ (Ioc V (2 * V)).filter (fun v => (u + q * s) * (v + d * r) ≤ n - 1 ∧ u + q * s ≤ 2 * U),
            (FwW n L μ₂ q s α (v + d * r) (u * (v + d * r)) * conj (FwW n L μ₂ q s α v (u * v)) -
             FwW_sm n L μ₂ q s J α (v + d * r) (u * (v + d * r)) * conj (FwW_sm n L μ₂ q s J α v (u * v)))‖) +
        (∑ u ∈ Ioc U (2 * U),
          ‖∑ v ∈ (Ioc V (2 * V)).filter (fun v => (u + q * s) * (v + d * r) ≤ n - 1 ∧ u + q * s ≤ 2 * U),
            FwW_sm n L μ₂ q s J α (v + d * r) (u * (v + d * r)) * conj (FwW_sm n L μ₂ q s J α v (u * v))‖) := by
      rw [← sum_add_distrib]; apply sum_le_sum; intro u _
      rw [sum_sub_distrib]; exact norm_le_norm_sub_add _ _
    exact htri.trans (by linarith)
  have hDII_sum : ∑ s ∈ Ico 1 S, ∑ u ∈ Ioc U (2 * U), ∑ r ∈ Ico 1 R, ∑ v0 ∈ range Q₀,
        ‖DII α μ₂ n (u * d * r) (q * s * v0) (q * s * d * r)‖ ≤
      (S : ℝ) * (U : ℝ) * (R : ℝ) * (Q₀ : ℝ) * (4 * (1 - (2 : ℝ)⁻¹ ^ 24) ^ Gcount n σ ρ o) := by
    have hper_su : ∀ s ∈ Ico 1 S, ∀ u ∈ Ioc U (2 * U),
        ∑ r ∈ Ico 1 R, ∑ v0 ∈ range Q₀, ‖DII α μ₂ n (u * d * r) (q * s * v0) (q * s * d * r)‖ ≤
          (R : ℝ) * (Q₀ : ℝ) * (4 * (1 - (2 : ℝ)⁻¹ ^ 24) ^ Gcount n σ ρ o) := by
      intro s hs u hu
      have hs1 := (mem_Ico.1 hs).1; have hs2 := (mem_Ico.1 hs).2
      have hu1 : 2 ^ μo < 2 * u := by
        have := (mem_Ioc.1 hu).1
        rw [show 2 ^ μo = 2 * U by simp only [U]; rw [← pow_succ', show μo - 1 + 1 = μo by omega]]; omega
      have hu2 : u ≤ 2 ^ μo := by
        have := (mem_Ioc.1 hu).2
        rwa [show 2 * U = 2 ^ μo by simp only [U]; rw [← pow_succ', show μo - 1 + 1 = μo by omega]] at this
      have h6 := step6_G α hdnα n σ ρ μo o u s (by omega) ho hμoσ (by omega) hu1 hu2 hs1 hs2
      have hden_pos : (0 : ℝ) < ((R - 1 : ℕ) : ℝ) * (Q₀ : ℝ) := by
        have hR2 : 2 ≤ R := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega : 1 ≤ ρ))
        have : 1 ≤ R - 1 := by omega
        positivity
      have h6_rew : (∑ r ∈ Ico 1 R, ∑ v0 ∈ range Q₀, ‖DII α μ₂ n (u * d * r) (q * s * v0) (q * s * d * r)‖) /
          (((R - 1 : ℕ) : ℝ) * (Q₀ : ℝ)) ≤ 4 * (1 - (2 : ℝ)⁻¹ ^ 24) ^ Gcount n σ ρ o := by
        simpa only [R, Q₀, μ₂, μ₁, d, q, Nat.cast_pow, Nat.cast_ofNat] using h6
      rw [div_le_iff₀ hden_pos] at h6_rew
      have hRm1 : ((R - 1 : ℕ) : ℝ) ≤ (R : ℝ) := by exact_mod_cast Nat.sub_le R 1
      have h6' : ∑ r ∈ Ico 1 R, ∑ v0 ∈ range Q₀, ‖DII α μ₂ n (u * d * r) (q * s * v0) (q * s * d * r)‖ ≤
          4 * (1 - (2 : ℝ)⁻¹ ^ 24) ^ Gcount n σ ρ o * (((R - 1 : ℕ) : ℝ) * (Q₀ : ℝ)) := h6_rew
      have hnn : 0 ≤ 4 * (1 - (2 : ℝ)⁻¹ ^ 24) ^ Gcount n σ ρ o := by positivity
      calc _ ≤ 4 * (1 - (2 : ℝ)⁻¹ ^ 24) ^ Gcount n σ ρ o * ((R : ℝ) * (Q₀ : ℝ)) :=
            h6'.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hRm1 (by positivity)) hnn)
        _ = _ := by ring
    calc _ ≤ ∑ _s ∈ Ico 1 S, ∑ _u ∈ Ioc U (2 * U), ((R : ℝ) * (Q₀ : ℝ) * (4 * (1 - (2 : ℝ)⁻¹ ^ 24) ^ Gcount n σ ρ o)) :=
          sum_le_sum fun s hs => sum_le_sum fun u hu => hper_su s hs u hu
      _ = ((Ico 1 S).card : ℝ) * ((Ioc U (2 * U)).card : ℝ) * ((R : ℝ) * (Q₀ : ℝ) * (4 * (1 - (2 : ℝ)⁻¹ ^ 24) ^ Gcount n σ ρ o)) := by
          simp_rw [sum_const, nsmul_eq_mul]; ring
      _ ≤ (S : ℝ) * (U : ℝ) * (R : ℝ) * (Q₀ : ℝ) * (4 * (1 - (2 : ℝ)⁻¹ ^ 24) ^ Gcount n σ ρ o) := by
          have hcS : ((Ico 1 S).card : ℝ) ≤ (S : ℝ) := by rw [Nat.card_Ico]; exact_mod_cast Nat.sub_le S 1
          have hcU : ((Ioc U (2 * U)).card : ℝ) = (U : ℝ) := by rw [Nat.card_Ioc]; exact_mod_cast (show 2 * U - U = U by omega)
          rw [hcU]
          have h1 := mul_le_mul_of_nonneg_right hcS (show 0 ≤ (U : ℝ) * ((R : ℝ) * (Q₀ : ℝ) * (4 * (1 - (2 : ℝ)⁻¹ ^ 24) ^ Gcount n σ ρ o)) by positivity)
          linarith
  have hS_ge : (2 : ℝ) ^ ((ρ : ℝ) / 2) / 2 ≤ (S : ℝ) := by
    have h1 : (ρ : ℝ) / 2 - 1 ≤ ((ρ / 2 : ℕ) : ℝ) := by
      have : ρ ≤ 2 * (ρ / 2) + 1 := by omega
      have : (ρ : ℝ) ≤ 2 * ((ρ / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast this
      linarith
    have h2 : (2 : ℝ) ^ ((ρ : ℝ) / 2 - 1) ≤ (2 : ℝ) ^ ((ρ / 2 : ℕ) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
    rw [Real.rpow_sub (by norm_num), Real.rpow_one, Real.rpow_natCast] at h2
    simpa only [S, Nat.cast_pow, Nat.cast_ofNat] using h2
  have hinvS : 1 / (S : ℝ) ≤ 2 * (2 : ℝ) ^ (-(ρ : ℝ) / 2) := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : (2 : ℝ) ^ (-(ρ : ℝ) / 2) * (2 : ℝ) ^ ((ρ : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add (by norm_num), show -(ρ : ℝ) / 2 + (ρ : ℝ) / 2 = 0 by ring, Real.rpow_zero]
    nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-(ρ : ℝ) / 2)]
  have h2ρ_small : (2 : ℝ) ^ (-(ρ : ℝ)) ≤ (2 : ℝ) ^ (-(ρ : ℝ) / 2) / 1000 := by
    have h1 : (2 : ℝ) ^ (-(ρ : ℝ)) = (2 : ℝ) ^ (-(ρ : ℝ) / 2) * (2 : ℝ) ^ (-(ρ : ℝ) / 2) := by
      rw [← Real.rpow_add (by norm_num)]; congr 1; ring
    have h2 : (2 : ℝ) ^ (-(ρ : ℝ) / 2) ≤ 1 / 1000 := by
      have hρR : (24 : ℝ) ≤ (ρ : ℝ) := by exact_mod_cast hρ24
      calc (2 : ℝ) ^ (-(ρ : ℝ) / 2) ≤ (2 : ℝ) ^ (-(12 : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ ≤ 1 / 1000 := by rw [Real.rpow_neg (by norm_num)]; norm_num
    rw [h1]; nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-(ρ : ℝ) / 2)]
  have hcardR : ((Ico 1 R).card : ℝ) ≤ (R : ℝ) := by rw [Nat.card_Ico]; exact_mod_cast Nat.sub_le R 1
  have hcardS : ((Ico 1 S).card : ℝ) ≤ (S : ℝ) := by rw [Nat.card_Ico]; exact_mod_cast Nat.sub_le S 1
  calc ∑ r ∈ Ico 1 R, ∑ v ∈ Ioc V (2 * V), ‖Tcorr U (n - 1) d (fNQ n L α) r v‖ ^ 2
      ≤ ∑ r ∈ Ico 1 R, (8 * (U : ℝ) ^ 2 * (V : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ)) +
          (2 * (U : ℝ) / (S : ℝ)) * ((U : ℝ) * (V : ℝ) +
            2 * ∑ s ∈ Ico 1 S,
              (((V : ℝ) / (Q₀ : ℝ) + 1) *
                ∑ u ∈ Ioc U (2 * U), ∑ v0 ∈ range Q₀,
                  ‖DII α μ₂ n (u * d * r) (q * s * v0) (q * s * d * r)‖ +
               80 * (U : ℝ) * (V : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ))))) := sum_le_sum hper_r
    _ = ((Ico 1 R).card : ℝ) * (8 * (U : ℝ) ^ 2 * (V : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ))) +
        ((Ico 1 R).card : ℝ) * (2 * (U : ℝ) ^ 2 * (V : ℝ) / (S : ℝ)) +
        (4 * (U : ℝ) / (S : ℝ)) * ((V : ℝ) / (Q₀ : ℝ) + 1) *
          (∑ s ∈ Ico 1 S, ∑ u ∈ Ioc U (2 * U), ∑ r ∈ Ico 1 R, ∑ v0 ∈ range Q₀,
            ‖DII α μ₂ n (u * d * r) (q * s * v0) (q * s * d * r)‖) +
        ((Ico 1 R).card : ℝ) * ((Ico 1 S).card : ℝ) * (4 * (U : ℝ) / (S : ℝ)) * (80 * (U : ℝ) * (V : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ))) := by
        simp_rw [sum_add_distrib, mul_add, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
        have hswap : ∑ r ∈ Ico 1 R, ∑ s ∈ Ico 1 S, ∑ u ∈ Ioc U (2 * U), ∑ v0 ∈ range Q₀,
            ‖DII α μ₂ n (u * d * r) (q * s * v0) (q * s * d * r)‖ =
            ∑ s ∈ Ico 1 S, ∑ u ∈ Ioc U (2 * U), ∑ r ∈ Ico 1 R, ∑ v0 ∈ range Q₀,
              ‖DII α μ₂ n (u * d * r) (q * s * v0) (q * s * d * r)‖ := by
          rw [sum_comm]; apply sum_congr rfl; intro s _; rw [sum_comm]
        rw [hswap]; ring
    _ ≤ (R : ℝ) * (8 * (U : ℝ) ^ 2 * (V : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ))) +
        (R : ℝ) * (2 * (U : ℝ) ^ 2 * (V : ℝ) * (2 * (2 : ℝ) ^ (-(ρ : ℝ) / 2))) +
        (4 * (U : ℝ) / (S : ℝ)) * ((V : ℝ) / (Q₀ : ℝ) + 1) *
          ((S : ℝ) * (U : ℝ) * (R : ℝ) * (Q₀ : ℝ) * (4 * (1 - (2 : ℝ)⁻¹ ^ 24) ^ Gcount n σ ρ o)) +
        (R : ℝ) * (S : ℝ) * (4 * (U : ℝ) / (S : ℝ)) * (80 * (U : ℝ) * (V : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ))) := by
        apply add_le_add (add_le_add (add_le_add _ _) _) _
        · exact mul_le_mul_of_nonneg_right hcardR (by positivity)
        · have h1 : 2 * (U : ℝ) ^ 2 * (V : ℝ) / (S : ℝ) ≤ 2 * (U : ℝ) ^ 2 * (V : ℝ) * (2 * (2 : ℝ) ^ (-(ρ : ℝ) / 2)) := by
            rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hinvS (by positivity)
          exact mul_le_mul hcardR h1 (by positivity) (by positivity)
        · exact mul_le_mul_of_nonneg_left hDII_sum (by positivity)
        · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul hcardR hcardS (by positivity) (by positivity)) (by positivity)) (by positivity)
    _ ≤ 2 * (R : ℝ) * (V : ℝ) * (U : ℝ) ^ 2 * (32 * (1 - (2 : ℝ)⁻¹ ^ 24) ^ Gcount n σ ρ o + 6 * (2 : ℝ) ^ (-(ρ : ℝ) / 2)) := by
        have hDII_simp : (4 * (U : ℝ) / (S : ℝ)) * ((V : ℝ) / (Q₀ : ℝ) + 1) *
            ((S : ℝ) * (U : ℝ) * (R : ℝ) * (Q₀ : ℝ) * (4 * (1 - (2 : ℝ)⁻¹ ^ 24) ^ Gcount n σ ρ o)) ≤
            32 * (R : ℝ) * (V : ℝ) * (U : ℝ) ^ 2 * (1 - (2 : ℝ)⁻¹ ^ 24) ^ Gcount n σ ρ o := by
          have h1 : (4 * (U : ℝ) / (S : ℝ)) * ((V : ℝ) / (Q₀ : ℝ) + 1) *
              ((S : ℝ) * (U : ℝ) * (R : ℝ) * (Q₀ : ℝ) * (4 * (1 - (2 : ℝ)⁻¹ ^ 24) ^ Gcount n σ ρ o)) =
              (((V : ℝ) / (Q₀ : ℝ) + 1) * (Q₀ : ℝ)) * (16 * (R : ℝ) * (U : ℝ) ^ 2 * (1 - (2 : ℝ)⁻¹ ^ 24) ^ Gcount n σ ρ o) := by
            have hSne : (S : ℝ) ≠ 0 := by positivity
            field_simp; ring
          rw [h1]
          nlinarith [hV_Q0, show (0 : ℝ) ≤ 16 * (R : ℝ) * (U : ℝ) ^ 2 * (1 - (2 : ℝ)⁻¹ ^ 24) ^ Gcount n σ ρ o by positivity]
        have hS_cancel : (R : ℝ) * (S : ℝ) * (4 * (U : ℝ) / (S : ℝ)) * (80 * (U : ℝ) * (V : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ))) =
            320 * (R : ℝ) * (V : ℝ) * (U : ℝ) ^ 2 * (2 : ℝ) ^ (-(ρ : ℝ)) := by
          have hSne : (S : ℝ) ≠ 0 := by positivity
          field_simp; ring
        rw [hS_cancel]
        have hUVR : (0 : ℝ) ≤ (R : ℝ) * (V : ℝ) * (U : ℝ) ^ 2 := by positivity
        have hsmall : 328 * (2 : ℝ) ^ (-(ρ : ℝ)) ≤ 8 * (2 : ℝ) ^ (-(ρ : ℝ) / 2) := by
          linarith [h2ρ_small, Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-(ρ : ℝ) / 2)]
        have hGnn : (0 : ℝ) ≤ (1 - (2 : ℝ)⁻¹ ^ 24) ^ Gcount n σ ρ o := by positivity
        nlinarith
    _ = 2 * (2 : ℝ) ^ ρ * (2 : ℝ) ^ (μi - 1) * ((2 : ℝ) ^ (μo - 1)) ^ 2 *
        (32 * (1 - (2 : ℝ)⁻¹ ^ 24) ^ Gcount n σ ρ o + 6 * (2 : ℝ) ^ (-(ρ : ℝ) / 2)) := by
        simp only [R, U, V]; push_cast; ring

/-- **Proposition `prop:wg15-W` (`D8Windows2.PropW`), PROVED unconditionally with `C = 11`!** -/
theorem propW : D8Windows2.PropW :=
  D8Windows6.propW_of_eps epsTBound

end DigitSums.D8Windows7

#print axioms DigitSums.D8Windows7.G_four_eq_DII
#print axioms DigitSums.D8Windows7.G_pair_local
#print axioms DigitSums.D8Windows7.card_u_dist_mod_lt
#print axioms DigitSums.D8Windows7.win_step2
#print axioms DigitSums.D8Windows7.win_step3
#print axioms DigitSums.D8Windows7.win_step4
#print axioms DigitSums.D8Windows7.win_step5_rs
#print axioms DigitSums.D8Windows7.epsTBound
#print axioms DigitSums.D8Windows7.propW
