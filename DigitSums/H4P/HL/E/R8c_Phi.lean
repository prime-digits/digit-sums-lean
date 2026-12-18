import DigitSums.H4P.HL.E.R8c_Fourier
import DigitSums.H4P.HL.E.R8c_Zeta

/-!
# Seat r8c: the one-variable Goldston–Yıldırım factor `Φ`

Paper: `h4v73.tex`, `lem:majorant-m4`, main-term evaluation l.325–329.

For `L = log R`, `z = a(ξ)/L` (`a(ξ) = 1 - 2πiξ`), and the primes `w < p < Y`, put
`Z_p(s,s') = (1 - p^{-1-s})(1 - p^{-1-s'}) / (1 - p^{-1-s-s'})` and
`Φ(ξ,ξ') = N θ(ξ) θ(ξ') ∏_{w<p<Y} Z_p(z,z')`, `N = (φ(W)/W) L = ∏_{p ≤ w}(1-1/p) · L`.
We prove (`phi_main`): for `L` large, `w ≤ log L` and `Y ≥ exp(2L²)`,
`‖∫Φ - ∫₀¹ χ'²‖ ≤ ε` and `∫‖Φ‖ ≤ C₁` (with `C₁` depending on `χ` only).

The only analytic inputs are `ζ(1+s) = 1/s + O(1)` (`zsum_near_one`), the crude bounds
`|ζ_Y(s)|, |ζ_Y(s)^{-1}| ≤ ζ(Re s)` (`norm_FY_le`, `norm_FY_inv_le`), the truncation
estimate `norm_zsum_sub_FY`, and the decay of `θ` (`theta_decay`). No Input is used.
-/

open Real Complex MeasureTheory Set Filter Topology Finset

namespace H4P.HL.E.R8c

/-! ## A product lemma -/

theorem norm_prod_sub_one_le {α : Type*} (s : Finset α) (c : α → ℂ) (e : α → ℝ)
    (he : ∀ a ∈ s, ‖c a - 1‖ ≤ e a) :
    ‖∏ a ∈ s, c a - 1‖ ≤ ∏ a ∈ s, (1 + e a) - 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha]
    have h1 := he a (mem_insert_self a s)
    have h2 := ih fun b hb => he b (mem_insert_of_mem hb)
    have hca : ‖c a‖ ≤ 1 + e a := by
      have := norm_le_norm_add_norm_sub' (c a) 1
      have : ‖c a‖ ≤ ‖(1 : ℂ)‖ + ‖c a - 1‖ := by
        calc ‖c a‖ = ‖1 + (c a - 1)‖ := by ring_nf
          _ ≤ _ := norm_add_le _ _
      simp at this; linarith
    have e0 : 0 ≤ e a := (norm_nonneg _).trans h1
    have hP : 0 ≤ ∏ b ∈ s, (1 + e b) - 1 := (norm_nonneg _).trans h2
    calc ‖c a * ∏ b ∈ s, c b - 1‖ = ‖c a * (∏ b ∈ s, c b - 1) + (c a - 1)‖ := by ring_nf
      _ ≤ ‖c a‖ * ‖∏ b ∈ s, c b - 1‖ + ‖c a - 1‖ := by
          refine (norm_add_le _ _).trans ?_; rw [norm_mul]
      _ ≤ (1 + e a) * (∏ b ∈ s, (1 + e b) - 1) + e a := by
          gcongr
      _ = (1 + e a) * ∏ b ∈ s, (1 + e b) - 1 := by ring

theorem prod_one_add_le_exp {α : Type*} (s : Finset α) (e : α → ℝ) (he : ∀ a ∈ s, 0 ≤ e a) :
    ∏ a ∈ s, (1 + e a) ≤ Real.exp (∑ a ∈ s, e a) := by
  rw [Real.exp_sum]
  refine prod_le_prod₀ (fun a ha => by linarith [he a ha]) fun a _ => ?_
  linarith [Real.add_one_le_exp (e a)]

theorem norm_prod_sub_one_le_exp {α : Type*} (s : Finset α) (c : α → ℂ) (e : α → ℝ)
    (he : ∀ a ∈ s, ‖c a - 1‖ ≤ e a) :
    ‖∏ a ∈ s, c a - 1‖ ≤ Real.exp (∑ a ∈ s, e a) - 1 := by
  have := norm_prod_sub_one_le s c e he
  have := prod_one_add_le_exp s e fun a ha => (norm_nonneg _).trans (he a ha)
  linarith

/-! ## Prime powers -/

theorem norm_ppow {p : ℕ} (hp : p.Prime) (s : ℂ) : ‖(p : ℂ) ^ (-s)‖ = (p : ℝ) ^ (-s.re) :=
  norm_cpow_eq hp.pos s

theorem norm_ppow_le_one {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : 0 ≤ s.re) :
    ‖(p : ℂ) ^ (-s)‖ ≤ 1 := by
  rw [norm_ppow hp]
  exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hp.one_lt.le) (by linarith)

theorem norm_ppow_lt_one {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : 0 < s.re) :
    ‖(p : ℂ) ^ (-s)‖ < 1 := by
  rw [norm_ppow hp]; exact norm_cpow_prime_lt_one hp hs

theorem one_sub_ppow_ne {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : 0 < s.re) :
    1 - (p : ℂ) ^ (-s) ≠ 0 := by
  intro h
  have : (p : ℂ) ^ (-s) = 1 := by linear_combination -h
  have := norm_ppow_lt_one hp hs
  rw [‹(p : ℂ) ^ (-s) = 1›] at this; simp at this

theorem ppow_one_add {p : ℕ} (hp : p.Prime) (s : ℂ) :
    (p : ℂ) ^ (-(1 + s)) = (p : ℂ)⁻¹ * (p : ℂ) ^ (-s) := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [neg_add, Complex.cpow_add _ _ hp0, Complex.cpow_neg_one]

theorem ppow_add {p : ℕ} (hp : p.Prime) (s s' : ℂ) :
    (p : ℂ) ^ (-(s + s')) = (p : ℂ) ^ (-s) * (p : ℂ) ^ (-s') := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [neg_add, Complex.cpow_add _ _ hp0]

/-- `‖1 - p^{-s}‖ ≤ 2 ‖s‖ log p` when `‖s‖ log p ≤ 1`. -/
theorem norm_one_sub_ppow_le {p : ℕ} (hp : p.Prime) {s : ℂ}
    (hs : ‖s‖ * Real.log p ≤ 1) : ‖1 - (p : ℂ) ^ (-s)‖ ≤ 2 * (‖s‖ * Real.log p) := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [Complex.cpow_def_of_ne_zero hp0]
  have hlog : Complex.log (p : ℂ) = (Real.log p : ℂ) := by
    rw [← Complex.natCast_log]
  have hn : ‖Complex.log (p : ℂ) * -s‖ = ‖s‖ * Real.log p := by
    rw [hlog, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hp.one_lt.le))]; ring
  rw [norm_sub_rev, ← hn]
  exact Complex.norm_exp_sub_one_le (by rw [hn]; exact hs)

/-! ## The local factors -/

/-- The primes `w < p < Y`. -/
def PS (w Y : ℕ) : Finset ℕ := Y.primesBelow.filter fun p => w < p

theorem mem_PS {w Y p : ℕ} : p ∈ PS w Y ↔ p < Y ∧ p.Prime ∧ w < p := by
  simp [PS, Nat.mem_primesBelow, and_assoc]

/-- `Z_p(s,s') = (1 - p^{-1-s})(1 - p^{-1-s'})(1 - p^{-1-s-s'})^{-1}`. -/
noncomputable def Zp (p : ℕ) (s s' : ℂ) : ℂ :=
  (1 - (p : ℂ) ^ (-(1 + s))) * (1 - (p : ℂ) ^ (-(1 + s'))) * (1 - (p : ℂ) ^ (-(1 + s + s')))⁻¹

/-- `N = ∏_{p ≤ w} (1 - 1/p) · L`. -/
noncomputable def Nf (w : ℕ) (L : ℝ) : ℝ := (∏ p ∈ (w + 1).primesBelow, (1 - 1 / (p : ℝ))) * L

/-- `z = a(ξ)/L`. -/
noncomputable def zz (L ξ : ℝ) : ℂ := aa ξ / L

/-- `Φ(ξ,ξ') = N θ(ξ) θ(ξ') ∏_{w<p<Y} Z_p(z, z')`. -/
noncomputable def Phi (χ : ℝ → ℝ) (w Y : ℕ) (L : ℝ) (x : ℝ × ℝ) : ℂ :=
  (Nf w L : ℂ) * theta χ x.1 * theta χ x.2 * ∏ p ∈ PS w Y, Zp p (zz L x.1) (zz L x.2)

/-- The small-prime correction `B = ∏_{p ≤ w} (1 - 1/p) Z_p^{-1}`. -/
noncomputable def Bf (w : ℕ) (s s' : ℂ) : ℂ :=
  ∏ p ∈ (w + 1).primesBelow, ((1 - 1 / (p : ℂ)) * (Zp p s s')⁻¹)

theorem zz_re {L : ℝ} (_hL : 0 < L) (ξ : ℝ) : (zz L ξ).re = 1 / L := by
  simp [zz, Complex.div_ofReal_re, aa_re]

theorem norm_zz {L : ℝ} (hL : 0 < L) (ξ : ℝ) : ‖zz L ξ‖ = ‖aa ξ‖ / L := by
  rw [zz, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL]

theorem Zp_ne_zero {p : ℕ} (hp : p.Prime) {s s' : ℂ} (hs : 0 ≤ s.re) (hs' : 0 ≤ s'.re) :
    Zp p s s' ≠ 0 := by
  unfold Zp
  refine mul_ne_zero (mul_ne_zero ?_ ?_) (inv_ne_zero ?_) <;>
    exact one_sub_ppow_ne hp (by simp; linarith)

theorem FY_inv_eq (Y : ℕ) (s : ℂ) : (FY Y s)⁻¹ = ∏ p ∈ Y.primesBelow, (1 - (p : ℂ) ^ (-s)) := by
  rw [FY, ← prod_inv_distrib]; simp

theorem prod_Zp_all (Y : ℕ) (s s' : ℂ) :
    ∏ p ∈ Y.primesBelow, Zp p s s' =
      (FY Y (1 + s))⁻¹ * (FY Y (1 + s'))⁻¹ * FY Y (1 + s + s') := by
  rw [FY_inv_eq, FY_inv_eq, FY, ← prod_mul_distrib, ← prod_mul_distrib]
  rfl

theorem primesBelow_filter_not_lt {w Y : ℕ} (hY : w + 1 ≤ Y) :
    Y.primesBelow.filter (fun p => ¬ w < p) = (w + 1).primesBelow := by
  ext p
  simp only [mem_filter, Nat.mem_primesBelow, not_lt]
  constructor
  · rintro ⟨⟨_, hp⟩, hpw⟩; exact ⟨by omega, hp⟩
  · rintro ⟨h1, hp⟩; exact ⟨⟨by omega, hp⟩, by omega⟩

/-- `N ∏_{w<p<Y} Z_p = L · ζ_Y(1+s+s') ζ_Y(1+s)^{-1} ζ_Y(1+s')^{-1} · B`. -/
theorem Nf_prod_PS {w Y : ℕ} (hY : w + 1 ≤ Y) (L : ℝ) {s s' : ℂ} (hs : 0 ≤ s.re)
    (hs' : 0 ≤ s'.re) :
    (Nf w L : ℂ) * ∏ p ∈ PS w Y, Zp p s s' =
      L * ((FY Y (1 + s))⁻¹ * (FY Y (1 + s'))⁻¹ * FY Y (1 + s + s')) * Bf w s s' := by
  have hsplit := prod_filter_mul_prod_filter_not Y.primesBelow (fun p => w < p)
    (fun p => Zp p s s')
  rw [prod_Zp_all Y s s', primesBelow_filter_not_lt hY] at hsplit
  have hne : ∏ p ∈ (w + 1).primesBelow, Zp p s s' ≠ 0 :=
    prod_ne_zero_iff.mpr fun p hp => Zp_ne_zero (Nat.prime_of_mem_primesBelow hp) hs hs'
  rw [← hsplit, Bf, prod_mul_distrib, prod_inv_distrib, Nf, PS]
  push_cast
  field_simp

/-! ## `ζ_Y(1+s) = 1/s + O(1)` -/

theorem exp_bound {L : ℝ} (hL : 4 ≤ L) : (2 * L + 4) * Real.exp (-L) ≤ 1 := by
  have h := Real.quadratic_le_exp_of_nonneg (x := L) (by linarith)
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos L)]
  nlinarith

theorem rpow_neg_le_exp {L : ℝ} (hL : 0 < L) {Y : ℕ} (hY : Real.exp (2 * L ^ 2) ≤ Y)
    {σ : ℝ} (hσ : 1 / L ≤ σ) : (Y : ℝ) ^ (-(σ / 2)) ≤ Real.exp (-L) := by
  have hY0 : 0 < (Y : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hY
  have hlog : 2 * L ^ 2 ≤ Real.log Y := by
    have := Real.log_le_log (Real.exp_pos _) hY
    rwa [Real.log_exp] at this
  rw [Real.rpow_def_of_pos hY0]
  apply Real.exp_le_exp.mpr
  have h1 : 1 ≤ σ * L := (div_le_iff₀ hL).mp hσ
  have h2 : 0 ≤ σ := le_trans (by positivity) hσ
  nlinarith [mul_le_mul_of_nonneg_left hlog h2]

theorem FY_near {L : ℝ} (hL : 4 ≤ L) {Y : ℕ} (hY : Real.exp (2 * L ^ 2) ≤ Y) {s : ℂ}
    (hre : 1 / L ≤ s.re) (hn : ‖s‖ ≤ 1) : ‖FY Y (1 + s) - 1 / s‖ ≤ 5 := by
  have hL0 : 0 < L := by linarith
  have hσ0 : 0 < s.re := lt_of_lt_of_le (by positivity) hre
  have hσ1 : s.re ≤ 1 := (Complex.re_le_norm s).trans hn
  have h1 := zsum_near_one hσ0 hn
  have hY1 : 1 ≤ Y := by
    have : (1 : ℝ) ≤ Y := le_trans (Real.one_le_exp (by positivity)) hY
    exact_mod_cast this
  have h2 := norm_zsum_sub_FY (s := 1 + s) (by simp; linarith) hY1
  have hre' : (1 + s).re = 1 + s.re := by simp
  rw [hre'] at h2
  have e1 : (1 + s.re - 1) / 2 = s.re / 2 := by ring
  have e2 : (1 + (1 + s.re)) / 2 = 1 + s.re / 2 := by ring
  rw [e1, e2] at h2
  have hz : zR (1 + s.re / 2) ≤ 2 * L + 4 := by
    refine (zR_le (by linarith) (by linarith)).trans ?_
    have : 1 / (1 + s.re / 2 - 1) = 2 / s.re := by
      rw [show 1 + s.re / 2 - 1 = s.re / 2 by ring]; field_simp
    rw [this]
    have : 2 / s.re ≤ 2 * L := by
      rw [div_le_iff₀ hσ0]
      have := (div_le_iff₀ hL0).mp hre
      nlinarith
    linarith
  have hp := rpow_neg_le_exp hL0 hY hre
  have h3 : ‖zsum (1 + s) - FY Y (1 + s)‖ ≤ 1 := by
    refine h2.trans ?_
    calc (Y : ℝ) ^ (-(s.re / 2)) * zR (1 + s.re / 2) ≤ Real.exp (-L) * (2 * L + 4) := by
          gcongr
          · exact zR_nonneg _
      _ ≤ 1 := by linarith [exp_bound hL]
  calc ‖FY Y (1 + s) - 1 / s‖ = ‖(zsum (1 + s) - 1 / s) - (zsum (1 + s) - FY Y (1 + s))‖ := by
        ring_nf
    _ ≤ ‖zsum (1 + s) - 1 / s‖ + ‖zsum (1 + s) - FY Y (1 + s)‖ := norm_sub_le _ _
    _ ≤ 5 := by linarith

theorem Q_bound {u₁ u₂ u₃ : ℂ} {r : ℝ} (hr : r ≤ 1 / 20) (h1 : ‖u₁‖ ≤ 5 * r)
    (h2 : ‖u₂‖ ≤ 5 * r) (h3 : ‖u₃‖ ≤ 10 * r) :
    ‖(1 + u₃) / ((1 + u₁) * (1 + u₂)) - 1‖ ≤ 40 * r := by
  have hr0 : 0 ≤ r := by linarith [norm_nonneg u₁]
  have hn1 : 3 / 4 ≤ ‖1 + u₁‖ := by
    have := norm_sub_norm_le (1 : ℂ) (-u₁); simp at this; linarith
  have hn2 : 3 / 4 ≤ ‖1 + u₂‖ := by
    have := norm_sub_norm_le (1 : ℂ) (-u₂); simp at this; linarith
  have hne1 : 1 + u₁ ≠ 0 := by intro h; rw [h] at hn1; simp at hn1; linarith
  have hne2 : 1 + u₂ ≠ 0 := by intro h; rw [h] at hn2; simp at hn2; linarith
  have e : (1 + u₃) / ((1 + u₁) * (1 + u₂)) - 1 =
      (u₃ - u₁ - u₂ - u₁ * u₂) / ((1 + u₁) * (1 + u₂)) := by
    field_simp; ring
  rw [e, norm_div, norm_mul, div_le_iff₀ (by positivity)]
  have hnum : ‖u₃ - u₁ - u₂ - u₁ * u₂‖ ≤ 10 * r + 5 * r + 5 * r + 5 * r * (5 * r) := by
    calc ‖u₃ - u₁ - u₂ - u₁ * u₂‖ ≤ ‖u₃‖ + ‖u₁‖ + ‖u₂‖ + ‖u₁‖ * ‖u₂‖ := by
          refine (norm_sub_le _ _).trans ?_
          rw [norm_mul]
          gcongr
          refine (norm_sub_le _ _).trans ?_
          gcongr
          exact norm_sub_le _ _
      _ ≤ _ := by gcongr
  have hp : 9 / 16 ≤ ‖1 + u₁‖ * ‖1 + u₂‖ := by nlinarith
  nlinarith

/-- `L ζ_Y(1+s+s') ζ_Y(1+s)^{-1} ζ_Y(1+s')^{-1} = k(ξ,ξ') (1 + O(r))` on the box. -/
theorem LA_sub_kk {L : ℝ} (hL : 4 ≤ L) {Y : ℕ} (hY : Real.exp (2 * L ^ 2) ≤ Y) {ξ ξ' r : ℝ}
    (hr : r ≤ 1 / 20) (h1 : ‖zz L ξ‖ ≤ r) (h2 : ‖zz L ξ'‖ ≤ r) :
    ‖(L : ℂ) * ((FY Y (1 + zz L ξ))⁻¹ * (FY Y (1 + zz L ξ'))⁻¹ * FY Y (1 + zz L ξ + zz L ξ'))
      - kk ξ ξ'‖ ≤ ‖kk ξ ξ'‖ * (40 * r) := by
  have hL0 : 0 < L := by linarith
  set s := zz L ξ with hs
  set s' := zz L ξ' with hs'
  have hsre : s.re = 1 / L := zz_re hL0 ξ
  have hs're : s'.re = 1 / L := zz_re hL0 ξ'
  have hs0 : s ≠ 0 := by intro h; rw [h] at hsre; simp at hsre; linarith [hL0]
  have hs0' : s' ≠ 0 := by intro h; rw [h] at hs're; simp at hs're; linarith [hL0]
  have hss : (s + s').re = 2 / L := by rw [Complex.add_re, hsre, hs're]; ring
  have hss0 : s + s' ≠ 0 := by
    intro h; rw [h] at hss; simp at hss; have : (0 : ℝ) < 2 / L := by positivity
    linarith
  have hr1 : r ≤ 1 := by linarith
  set e₁ := FY Y (1 + s) - 1 / s with he₁
  set e₂ := FY Y (1 + s') - 1 / s' with he₂
  set e₃ := FY Y (1 + (s + s')) - 1 / (s + s') with he₃
  have b1 : ‖e₁‖ ≤ 5 := FY_near hL hY (by rw [hsre]) (h1.trans hr1)
  have b2 : ‖e₂‖ ≤ 5 := FY_near hL hY (by rw [hs're]) (h2.trans hr1)
  have b3 : ‖e₃‖ ≤ 5 := FY_near hL hY (by rw [hss]; gcongr; norm_num)
    ((norm_add_le _ _).trans (by linarith))
  have hu1 : ‖s * e₁‖ ≤ 5 * r := by rw [norm_mul]; nlinarith [norm_nonneg s, norm_nonneg e₁]
  have hu2 : ‖s' * e₂‖ ≤ 5 * r := by rw [norm_mul]; nlinarith [norm_nonneg s', norm_nonneg e₂]
  have hu3 : ‖(s + s') * e₃‖ ≤ 10 * r := by
    rw [norm_mul]
    have : ‖s + s'‖ ≤ 2 * r := (norm_add_le _ _).trans (by linarith)
    nlinarith [norm_nonneg (s + s'), norm_nonneg e₃]
  have hQ := Q_bound hr hu1 hu2 hu3
  have hn1 : 1 + s * e₁ ≠ 0 := by
    intro h
    have : ‖s * e₁‖ = 1 := by
      have : s * e₁ = -1 := by linear_combination h
      rw [this]; simp
    linarith
  have hn2 : 1 + s' * e₂ ≠ 0 := by
    intro h
    have : ‖s' * e₂‖ = 1 := by
      have : s' * e₂ = -1 := by linear_combination h
      rw [this]; simp
    linarith
  have hF1 : FY Y (1 + s) = (1 + s * e₁) / s := by rw [he₁]; field_simp; ring
  have hF2 : FY Y (1 + s') = (1 + s' * e₂) / s' := by rw [he₂]; field_simp; ring
  have hF3 : FY Y (1 + s + s') = (1 + (s + s') * e₃) / (s + s') := by
    rw [he₃, ← add_assoc]; field_simp; ring
  have hkk : kk ξ ξ' = L * s * s' / (s + s') := by
    rw [hs, hs', kk, zz, zz]
    have hLc : (L : ℂ) ≠ 0 := by exact_mod_cast hL0.ne'
    have := aa_add_ne ξ ξ'
    field_simp
  have key : (L : ℂ) * ((FY Y (1 + s))⁻¹ * (FY Y (1 + s'))⁻¹ * FY Y (1 + s + s')) - kk ξ ξ' =
      kk ξ ξ' * ((1 + (s + s') * e₃) / ((1 + s * e₁) * (1 + s' * e₂)) - 1) := by
    rw [hF1, hF2, hF3, hkk]
    field_simp
  rw [key, norm_mul]
  exact mul_le_mul_of_nonneg_left hQ (norm_nonneg _)

/-! ## The small-prime factor `B` -/

theorem card_primesBelow_succ_le (w : ℕ) : ((w + 1).primesBelow).card ≤ w := by
  have : (w + 1).primesBelow ⊆ (range (w + 1)).erase 0 := by
    intro p hp
    have := Nat.mem_primesBelow.mp hp
    simp only [Finset.mem_erase, Finset.mem_range]
    exact ⟨this.2.ne_zero, this.1⟩
  refine (Finset.card_le_card this).trans ?_
  rw [card_erase_of_mem (by simp), card_range]; omega

theorem norm_inv_one_sub_le {z : ℂ} {x : ℝ} (hz : ‖z‖ ≤ x) (hx : x < 1) :
    ‖(1 - z)⁻¹‖ ≤ (1 - x)⁻¹ := by
  have h1 : 1 - x ≤ ‖1 - z‖ := by
    have := norm_sub_norm_le (1 : ℂ) z; simp at this; linarith
  rw [norm_inv]
  exact inv_anti₀ (by linarith) h1

theorem norm_ppow_one_add_le {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : 0 ≤ s.re) :
    ‖(p : ℂ) ^ (-(1 + s))‖ ≤ 1 / p := by
  rw [ppow_one_add hp, norm_mul, norm_inv]
  have := norm_ppow_le_one hp hs
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  simp only [Complex.norm_natCast]
  rw [one_div]
  exact mul_le_of_le_one_right (by positivity) this

theorem bp_eq {p : ℕ} (_hp : p.Prime) {s s' : ℂ} (_hs : 0 ≤ s.re) (_hs' : 0 ≤ s'.re) :
    (1 - 1 / (p : ℂ)) * (Zp p s s')⁻¹ =
      (1 - 1 / (p : ℂ)) * (1 - (p : ℂ) ^ (-(1 + s + s'))) *
        (1 - (p : ℂ) ^ (-(1 + s)))⁻¹ * (1 - (p : ℂ) ^ (-(1 + s')))⁻¹ := by
  rw [Zp, mul_inv, mul_inv, inv_inv]; ring

theorem norm_bp_le {p : ℕ} (hp : p.Prime) {s s' : ℂ} (hs : 0 ≤ s.re) (hs' : 0 ≤ s'.re) :
    ‖(1 - 1 / (p : ℂ)) * (Zp p s s')⁻¹‖ ≤ 3 := by
  rw [bp_eq hp hs hs']
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hc : 1 / (p : ℝ) ≤ 1 / 2 := by gcongr
  have hc0 : 0 < 1 / (p : ℝ) := by positivity
  have n1 : ‖(1 - (p : ℂ) ^ (-(1 + s)))⁻¹‖ ≤ (1 - 1 / (p : ℝ))⁻¹ :=
    norm_inv_one_sub_le (norm_ppow_one_add_le hp hs) (by linarith)
  have n2 : ‖(1 - (p : ℂ) ^ (-(1 + s')))⁻¹‖ ≤ (1 - 1 / (p : ℝ))⁻¹ :=
    norm_inv_one_sub_le (norm_ppow_one_add_le hp hs') (by linarith)
  have n3 : ‖1 - (p : ℂ) ^ (-(1 + s + s'))‖ ≤ 1 + 1 / p := by
    have h := norm_ppow_one_add_le hp (s := s + s') (by simp; linarith)
    rw [← add_assoc] at h
    refine (norm_sub_le _ _).trans ?_; rw [norm_one]; linarith
  have n0 : ‖1 - 1 / (p : ℂ)‖ = 1 - 1 / p := by
    have : (1 : ℂ) - 1 / (p : ℂ) = ((1 - 1 / (p : ℝ) : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  rw [norm_mul, norm_mul, norm_mul, n0]
  calc (1 - 1 / (p : ℝ)) * ‖1 - (p : ℂ) ^ (-(1 + s + s'))‖ *
        ‖(1 - (p : ℂ) ^ (-(1 + s)))⁻¹‖ * ‖(1 - (p : ℂ) ^ (-(1 + s')))⁻¹‖
      ≤ (1 - 1 / (p : ℝ)) * (1 + 1 / p) * (1 - 1 / (p : ℝ))⁻¹ * (1 - 1 / (p : ℝ))⁻¹ := by
        have hq : 0 < 1 - 1 / (p : ℝ) := by linarith
        gcongr
    _ = (1 + 1 / p) / (1 - 1 / p) := by field_simp
    _ ≤ 3 := by rw [div_le_iff₀ (by linarith)]; linarith

theorem norm_Bf_le (w : ℕ) {s s' : ℂ} (hs : 0 ≤ s.re) (hs' : 0 ≤ s'.re) :
    ‖Bf w s s'‖ ≤ 3 ^ w := by
  rw [Bf, norm_prod]
  calc ∏ p ∈ (w + 1).primesBelow, ‖(1 - 1 / (p : ℂ)) * (Zp p s s')⁻¹‖
      ≤ ∏ p ∈ (w + 1).primesBelow, (3 : ℝ) :=
        prod_le_prod₀ (fun _ _ => norm_nonneg _) fun p hp =>
          norm_bp_le (Nat.prime_of_mem_primesBelow hp) hs hs'
    _ = 3 ^ ((w + 1).primesBelow).card := prod_const _
    _ ≤ 3 ^ w := pow_le_pow_right₀ (by norm_num) (card_primesBelow_succ_le w)

theorem norm_bp_sub_one_le {p : ℕ} (hp : p.Prime) {s s' : ℂ} (hs : 0 ≤ s.re)
    (hs' : 0 ≤ s'.re) {r : ℝ} (h1 : ‖s‖ ≤ r) (hlog : r * Real.log p ≤ 1) :
    ‖(1 - 1 / (p : ℂ)) * (Zp p s s')⁻¹ - 1‖ ≤ 16 * r := by
  rw [bp_eq hp hs hs']
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  set X := (p : ℂ) ^ (-s) with hX
  set X' := (p : ℂ) ^ (-s') with hX'
  have e1 : (p : ℂ) ^ (-(1 + s)) = (p : ℂ)⁻¹ * X := ppow_one_add hp s
  have e2 : (p : ℂ) ^ (-(1 + s')) = (p : ℂ)⁻¹ * X' := ppow_one_add hp s'
  have e3 : (p : ℂ) ^ (-(1 + s + s')) = (p : ℂ)⁻¹ * (X * X') := by
    rw [add_assoc, ppow_one_add hp, ppow_add hp]
  have hX1 : ‖X‖ ≤ 1 := norm_ppow_le_one hp hs
  have hX1' : ‖X'‖ ≤ 1 := norm_ppow_le_one hp hs'
  have hc : ‖(p : ℂ)⁻¹‖ = 1 / p := by simp
  have hcX : ‖(p : ℂ)⁻¹ * X‖ ≤ 1 / 2 := by
    rw [norm_mul, hc]
    calc 1 / (p : ℝ) * ‖X‖ ≤ 1 / 2 * 1 := by gcongr
      _ = 1 / 2 := by ring
  have hcX' : ‖(p : ℂ)⁻¹ * X'‖ ≤ 1 / 2 := by
    rw [norm_mul, hc]
    calc 1 / (p : ℝ) * ‖X'‖ ≤ 1 / 2 * 1 := by gcongr
      _ = 1 / 2 := by ring
  have d1 : 1 / 2 ≤ ‖1 - (p : ℂ)⁻¹ * X‖ := by
    have := norm_sub_norm_le (1 : ℂ) ((p : ℂ)⁻¹ * X); rw [norm_one] at this; linarith
  have d2 : 1 / 2 ≤ ‖1 - (p : ℂ)⁻¹ * X'‖ := by
    have := norm_sub_norm_le (1 : ℂ) ((p : ℂ)⁻¹ * X'); rw [norm_one] at this; linarith
  have dne1 : 1 - (p : ℂ)⁻¹ * X ≠ 0 := by intro h; rw [h] at d1; simp at d1; linarith
  have dne2 : 1 - (p : ℂ)⁻¹ * X' ≠ 0 := by intro h; rw [h] at d2; simp at d2; linarith
  rw [e1, e2, e3]
  have key : (1 - 1 / (p : ℂ)) * (1 - (p : ℂ)⁻¹ * (X * X')) * (1 - (p : ℂ)⁻¹ * X)⁻¹ *
      (1 - (p : ℂ)⁻¹ * X')⁻¹ - 1 =
      -((p : ℂ)⁻¹ * (1 - X) * (1 - X')) / ((1 - (p : ℂ)⁻¹ * X) * (1 - (p : ℂ)⁻¹ * X')) := by
    rw [eq_div_iff (mul_ne_zero dne1 dne2)]
    have i1 := mul_inv_cancel₀ dne1
    have i2 := mul_inv_cancel₀ dne2
    linear_combination ((1 - 1 / (p : ℂ)) * (1 - (p : ℂ)⁻¹ * (X * X')) *
      ((1 - (p : ℂ)⁻¹ * X') * (1 - (p : ℂ)⁻¹ * X')⁻¹)) * i1 +
      ((1 - 1 / (p : ℂ)) * (1 - (p : ℂ)⁻¹ * (X * X'))) * i2
  rw [key, norm_div, norm_neg, norm_mul, norm_mul, norm_mul, hc]
  have hlog0 : 0 ≤ Real.log p := Real.log_nonneg (by linarith)
  have hr0 : 0 ≤ r := (norm_nonneg s).trans h1
  have hsl : ‖s‖ * Real.log p ≤ 1 := (mul_le_mul_of_nonneg_right h1 hlog0).trans hlog
  have m1 : ‖1 - X‖ ≤ 2 * (r * Real.log p) :=
    (norm_one_sub_ppow_le hp hsl).trans (by gcongr)
  have m2 : ‖1 - X'‖ ≤ 2 := (norm_sub_le _ _).trans (by simp; linarith)
  have hlp : Real.log p / p ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < p by linarith)]
  rw [div_le_iff₀ (by positivity)]
  calc 1 / (p : ℝ) * ‖1 - X‖ * ‖1 - X'‖ ≤ 1 / p * (2 * (r * Real.log p)) * 2 := by gcongr
    _ = 4 * r * (Real.log p / p) := by ring
    _ ≤ 4 * r * 1 := by gcongr
    _ = 16 * r * (1 / 2 * (1 / 2)) := by ring
    _ ≤ 16 * r * (‖1 - (p : ℂ)⁻¹ * X‖ * ‖1 - (p : ℂ)⁻¹ * X'‖) := by gcongr

theorem norm_Bf_sub_one_le (w : ℕ) {s s' : ℂ} (hs : 0 ≤ s.re) (hs' : 0 ≤ s'.re) {r : ℝ}
    (h1 : ‖s‖ ≤ r) (hrw : r * w ≤ 1) :
    ‖Bf w s s' - 1‖ ≤ Real.exp (16 * r * w) - 1 := by
  rw [Bf]
  have hr0 : 0 ≤ r := (norm_nonneg s).trans h1
  refine (norm_prod_sub_one_le_exp _ _ (fun _ => 16 * r) fun p hp => ?_).trans ?_
  · have hp' := Nat.mem_primesBelow.mp hp
    refine norm_bp_sub_one_le hp'.2 hs hs' h1 ?_
    have : Real.log p ≤ w := by
      have h0 : (0 : ℝ) < p := by exact_mod_cast hp'.2.pos
      have := Real.log_le_sub_one_of_pos h0
      have : (p : ℝ) ≤ w := by exact_mod_cast Nat.lt_succ_iff.mp hp'.1
      linarith
    exact (mul_le_mul_of_nonneg_left this hr0).trans hrw
  · rw [sum_const, nsmul_eq_mul]
    have : (((w + 1).primesBelow).card : ℝ) ≤ w := by exact_mod_cast card_primesBelow_succ_le w
    have : (((w + 1).primesBelow).card : ℝ) * (16 * r) ≤ 16 * r * w := by nlinarith
    linarith [Real.exp_le_exp.mpr this]

/-! ## Pointwise bounds for `Φ` -/

theorem three_pow_le {L : ℝ} (hL : 1 ≤ L) {w : ℕ} (hw : (w : ℝ) ≤ Real.log L) :
    (3 : ℝ) ^ w ≤ L ^ 2 := by
  have h3 : Real.log 3 ≤ 2 := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)]
  have hL0 : 0 < L := by linarith
  have h30 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hl : 0 ≤ Real.log L := Real.log_nonneg hL
  calc (3 : ℝ) ^ w = Real.exp (w * Real.log 3) := by
        rw [Real.exp_natCast_mul, Real.exp_log (by norm_num)]
    _ ≤ Real.exp (2 * Real.log L) := by
        apply Real.exp_le_exp.mpr
        have : (w : ℝ) * Real.log 3 ≤ Real.log L * 2 :=
          mul_le_mul hw h3 h30 hl
        linarith
    _ = L ^ 2 := by rw [two_mul, Real.exp_add, Real.exp_log hL0]; ring

theorem succ_le_Y {L : ℝ} (hL : 1 ≤ L) {w Y : ℕ} (hw : (w : ℝ) ≤ Real.log L)
    (hY : Real.exp (2 * L ^ 2) ≤ Y) : w + 1 ≤ Y := by
  have h1 : Real.log L ≤ L - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have h2 : L ≤ Real.exp (2 * L ^ 2) := by
    have := Real.add_one_le_exp (2 * L ^ 2); nlinarith
  have : ((w + 1 : ℕ) : ℝ) ≤ Y := by push_cast; linarith
  exact_mod_cast this

theorem zz_re_nonneg {L : ℝ} (hL : 0 < L) (ξ : ℝ) : 0 ≤ (zz L ξ).re := by
  rw [zz_re hL]; positivity

theorem norm_NP_le {L : ℝ} (hL : 100 ≤ L) {w Y : ℕ} (hw : (w : ℝ) ≤ Real.log L)
    (hY : Real.exp (2 * L ^ 2) ≤ Y) (ξ ξ' : ℝ) :
    ‖(Nf w L : ℂ) * ∏ p ∈ PS w Y, Zp p (zz L ξ) (zz L ξ')‖ ≤ L ^ 6 := by
  have hL0 : 0 < L := by linarith
  rw [Nf_prod_PS (succ_le_Y (by linarith) hw hY) L (zz_re_nonneg hL0 ξ) (zz_re_nonneg hL0 ξ')]
  have r1 : (1 + zz L ξ).re = 1 + 1 / L := by simp [zz_re hL0]
  have r2 : (1 + zz L ξ').re = 1 + 1 / L := by simp [zz_re hL0]
  have r3 : (1 + zz L ξ + zz L ξ').re = 1 + 2 / L := by simp [zz_re hL0]; ring
  have hinv : 1 / L ≤ 1 / 2 := by gcongr; linarith
  have hinv0 : 0 < 1 / L := by positivity
  have z1 : zR (1 + 1 / L) ≤ L + 4 := by
    refine (zR_le (by linarith) (by linarith)).trans (le_of_eq ?_)
    field_simp; ring
  have z3 : zR (1 + 2 / L) ≤ L / 2 + 4 := by
    have h2 : 2 / L ≤ 1 := by rw [div_le_one hL0]; linarith
    have h20 : 0 < 2 / L := by positivity
    refine (zR_le (by linarith) (by linarith)).trans (le_of_eq ?_)
    field_simp; ring
  have n1 := norm_FY_inv_le (s := 1 + zz L ξ) (by rw [r1]; linarith) Y
  have n2 := norm_FY_inv_le (s := 1 + zz L ξ') (by rw [r2]; linarith) Y
  have h20 : 0 < 2 / L := by positivity
  have n3 := norm_FY_le (s := 1 + zz L ξ + zz L ξ') (by rw [r3]; linarith) Y
  rw [r1] at n1; rw [r2] at n2; rw [r3] at n3
  have nB := norm_Bf_le w (zz_re_nonneg hL0 ξ) (zz_re_nonneg hL0 ξ')
  have h3 := three_pow_le (by linarith) hw
  rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hL0]
  calc L * (‖(FY Y (1 + zz L ξ))⁻¹‖ * ‖(FY Y (1 + zz L ξ'))⁻¹‖ *
        ‖FY Y (1 + zz L ξ + zz L ξ')‖) * ‖Bf w (zz L ξ) (zz L ξ')‖
      ≤ L * ((L + 4) * (L + 4) * (L / 2 + 4)) * L ^ 2 := by
        have b1 := n1.trans z1
        have b2 := n2.trans z1
        have b3 := n3.trans z3
        have b4 := nB.trans h3
        gcongr
    _ ≤ L * L ^ 3 * L ^ 2 := by
        have a1 : L + 4 ≤ L * (11 / 10) := by linarith
        have a2 : L / 2 + 4 ≤ L * (6 / 10) := by linarith
        have : (L + 4) * (L + 4) * (L / 2 + 4) ≤ L * (11 / 10) * (L * (11 / 10)) * (L * (6 / 10)) := by
          gcongr
        have : (L + 4) * (L + 4) * (L / 2 + 4) ≤ L ^ 3 := by nlinarith [pow_pos hL0 3]
        gcongr
    _ = L ^ 6 := by ring

theorem Phi_eq (χ : ℝ → ℝ) (w Y : ℕ) (L : ℝ) (x : ℝ × ℝ) :
    Phi χ w Y L x = theta χ x.1 * theta χ x.2 *
      ((Nf w L : ℂ) * ∏ p ∈ PS w Y, Zp p (zz L x.1) (zz L x.2)) := by
  rw [Phi]; ring

theorem norm_Phi_le (χ : ℝ → ℝ) {L : ℝ} (hL : 100 ≤ L) {w Y : ℕ} (hw : (w : ℝ) ≤ Real.log L)
    (hY : Real.exp (2 * L ^ 2) ≤ Y) (x : ℝ × ℝ) :
    ‖Phi χ w Y L x‖ ≤ L ^ 6 * (‖theta χ x.1‖ * ‖theta χ x.2‖) := by
  rw [Phi_eq, norm_mul, norm_mul, mul_comm]
  gcongr
  exact norm_NP_le hL hw hY x.1 x.2

/-- In-box comparison: `‖Φ - θθ'k‖ ≤ ‖θθ'k‖ (40 r (1+β) + β)`, `β = e^{16 r w} - 1`. -/
theorem norm_Phi_sub_le {χ : ℝ → ℝ} {L : ℝ} (hL : 100 ≤ L) {w Y : ℕ}
    (hw : (w : ℝ) ≤ Real.log L) (hY : Real.exp (2 * L ^ 2) ≤ Y) {r : ℝ} (hr : r ≤ 1 / 20)
    (hrw : r * w ≤ 1) {x : ℝ × ℝ} (h1 : ‖zz L x.1‖ ≤ r) (h2 : ‖zz L x.2‖ ≤ r) :
    ‖Phi χ w Y L x - theta χ x.1 * theta χ x.2 * kk x.1 x.2‖ ≤
      ‖theta χ x.1‖ * ‖theta χ x.2‖ * ‖kk x.1 x.2‖ *
        (40 * r * (1 + (Real.exp (16 * r * w) - 1)) + (Real.exp (16 * r * w) - 1)) := by
  have hL0 : 0 < L := by linarith
  have hs := zz_re_nonneg hL0 x.1
  have hs' := zz_re_nonneg hL0 x.2
  rw [Phi_eq, Nf_prod_PS (succ_le_Y (by linarith) hw hY) L hs hs']
  set A := (L : ℂ) * ((FY Y (1 + zz L x.1))⁻¹ * (FY Y (1 + zz L x.2))⁻¹ *
    FY Y (1 + zz L x.1 + zz L x.2))
  set B := Bf w (zz L x.1) (zz L x.2)
  set β := Real.exp (16 * r * w) - 1
  have hA : ‖A - kk x.1 x.2‖ ≤ ‖kk x.1 x.2‖ * (40 * r) := LA_sub_kk (by linarith) hY hr h1 h2
  have hB1 : ‖B - 1‖ ≤ β := norm_Bf_sub_one_le w hs hs' h1 hrw
  have hB : ‖B‖ ≤ 1 + β := by
    have : ‖B‖ ≤ ‖(1 : ℂ)‖ + ‖B - 1‖ := by
      calc ‖B‖ = ‖1 + (B - 1)‖ := by ring_nf
        _ ≤ _ := norm_add_le _ _
    rw [norm_one] at this; linarith
  have hr0 : 0 ≤ r := (norm_nonneg _).trans h1
  have e : theta χ x.1 * theta χ x.2 * (A * B) - theta χ x.1 * theta χ x.2 * kk x.1 x.2 =
      theta χ x.1 * theta χ x.2 * ((A - kk x.1 x.2) * B + kk x.1 x.2 * (B - 1)) := by ring
  rw [e, norm_mul, norm_mul, mul_assoc (‖theta χ x.1‖ * ‖theta χ x.2‖)]
  gcongr
  calc ‖(A - kk x.1 x.2) * B + kk x.1 x.2 * (B - 1)‖
      ≤ ‖A - kk x.1 x.2‖ * ‖B‖ + ‖kk x.1 x.2‖ * ‖B - 1‖ := by
        refine (norm_add_le _ _).trans ?_; rw [norm_mul, norm_mul]
    _ ≤ ‖kk x.1 x.2‖ * (40 * r) * (1 + β) + ‖kk x.1 x.2‖ * β := by gcongr
    _ = _ := by ring

/-! ## Integration -/

/-- `G(ξ) = ‖θ(ξ)‖ (1 + |ξ|)`. -/
noncomputable def G1 (χ : ℝ → ℝ) (ξ : ℝ) : ℝ := ‖theta χ ξ‖ * (1 + |ξ|)

/-- `G` restricted to `|ξ| > T`. -/
noncomputable def H1 (χ : ℝ → ℝ) (T : ℝ) : ℝ → ℝ := {ξ : ℝ | T < |ξ|}.indicator (G1 χ)

/-- The comparison kernel `θ(ξ) θ(ξ') k(ξ,ξ')`. -/
noncomputable def Kf (χ : ℝ → ℝ) (x : ℝ × ℝ) : ℂ := theta χ x.1 * theta χ x.2 * kk x.1 x.2

theorem G1_nonneg (χ : ℝ → ℝ) (ξ : ℝ) : 0 ≤ G1 χ ξ := by unfold G1; positivity

theorem H1_nonneg (χ : ℝ → ℝ) (T ξ : ℝ) : 0 ≤ H1 χ T ξ :=
  Set.indicator_nonneg (fun ξ _ => G1_nonneg χ ξ) ξ

theorem H1_le (χ : ℝ → ℝ) (T ξ : ℝ) : H1 χ T ξ ≤ G1 χ ξ :=
  Set.indicator_le_self' (fun ξ _ => G1_nonneg χ ξ) ξ

theorem H1_eq {χ : ℝ → ℝ} {T ξ : ℝ} (hξ : T < |ξ|) : H1 χ T ξ = G1 χ ξ :=
  Set.indicator_of_mem (show ξ ∈ {ξ : ℝ | T < |ξ|} from hξ) _

theorem G1_integrable {χ : ℝ → ℝ} (h : ChiHyp χ) : Integrable (G1 χ) :=
  theta_weight_integrable h

theorem H1_integrable {χ : ℝ → ℝ} (h : ChiHyp χ) (T : ℝ) : Integrable (H1 χ T) :=
  (G1_integrable h).indicator (measurableSet_lt measurable_const continuous_abs.measurable)

theorem continuous_kk2 : Continuous fun x : ℝ × ℝ => kk x.1 x.2 := by
  have hc : Continuous aa := by unfold aa; fun_prop
  unfold kk
  exact ((hc.comp continuous_fst).mul (hc.comp continuous_snd)).div
    ((hc.comp continuous_fst).add (hc.comp continuous_snd)) fun x => aa_add_ne x.1 x.2

theorem continuous_Kf {χ : ℝ → ℝ} (h : ChiHyp χ) : Continuous (Kf χ) :=
  (((theta_continuous h).comp continuous_fst).mul ((theta_continuous h).comp continuous_snd)).mul
    continuous_kk2

theorem continuous_zz (L : ℝ) : Continuous (zz L) := by
  unfold zz aa; fun_prop

theorem continuous_Zp {p : ℕ} (hp : p.Prime) {L : ℝ} (hL : 0 < L) :
    Continuous fun x : ℝ × ℝ => Zp p (zz L x.1) (zz L x.2) := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have c1 : Continuous fun x : ℝ × ℝ => zz L x.1 := (continuous_zz L).comp continuous_fst
  have c2 : Continuous fun x : ℝ × ℝ => zz L x.2 := (continuous_zz L).comp continuous_snd
  unfold Zp
  refine ((continuous_const.sub ((continuous_const.add c1).neg.const_cpow (Or.inl hp0))).mul
    (continuous_const.sub ((continuous_const.add c2).neg.const_cpow (Or.inl hp0)))).mul
    ((continuous_const.sub (((continuous_const.add c1).add c2).neg.const_cpow
      (Or.inl hp0))).inv₀ fun x => ?_)
  refine one_sub_ppow_ne hp ?_
  show 0 < (1 + zz L x.1 + zz L x.2).re
  simp only [Complex.add_re, Complex.one_re, zz_re hL]
  positivity

theorem continuous_Phi {χ : ℝ → ℝ} (h : ChiHyp χ) (w Y : ℕ) {L : ℝ} (hL : 0 < L) :
    Continuous (Phi χ w Y L) := by
  unfold Phi
  refine ((continuous_const.mul ((theta_continuous h).comp continuous_fst)).mul
    ((theta_continuous h).comp continuous_snd)).mul ?_
  exact continuous_multiset_prod _ fun p hp => continuous_Zp (mem_PS.mp hp).2.1 hL

theorem norm_Kf_le (χ : ℝ → ℝ) (x : ℝ × ℝ) : ‖Kf χ x‖ ≤ 25 * (G1 χ x.1 * G1 χ x.2) := by
  unfold Kf G1
  rw [norm_mul, norm_mul]
  have hk := (norm_kk_le x.1 x.2).trans
    (by gcongr; exacts [norm_aa_le x.1, norm_aa_le x.2] :
      ‖aa x.1‖ * ‖aa x.2‖ / 2 ≤ 7 * (1 + |x.1|) * (7 * (1 + |x.2|)) / 2)
  calc ‖theta χ x.1‖ * ‖theta χ x.2‖ * ‖kk x.1 x.2‖
      ≤ ‖theta χ x.1‖ * ‖theta χ x.2‖ * (7 * (1 + |x.1|) * (7 * (1 + |x.2|)) / 2) := by gcongr
    _ ≤ 25 * (‖theta χ x.1‖ * (1 + |x.1|) * (‖theta χ x.2‖ * (1 + |x.2|))) := by
        have : 0 ≤ ‖theta χ x.1‖ * (1 + |x.1|) * (‖theta χ x.2‖ * (1 + |x.2|)) := by positivity
        nlinarith

/-- The pointwise comparison bound. -/
theorem norm_Phi_sub_Kf_le {χ : ℝ → ℝ} {L T : ℝ} (hL : 100 ≤ L) (hT : 1 ≤ T) {w Y : ℕ}
    (hw : (w : ℝ) ≤ Real.log L) (hY : Real.exp (2 * L ^ 2) ≤ Y) {r : ℝ}
    (hrdef : 7 * (1 + T) / L ≤ r) (hr : r ≤ 1 / 20) (hrw : r * w ≤ 1) (x : ℝ × ℝ) :
    ‖Phi χ w Y L x - Kf χ x‖ ≤
      25 * (40 * r * (1 + (Real.exp (16 * r * w) - 1)) + (Real.exp (16 * r * w) - 1)) *
        (G1 χ x.1 * G1 χ x.2) +
      (L ^ 6 + 25) * (H1 χ T x.1 * G1 χ x.2 + G1 χ x.1 * H1 χ T x.2) := by
  have hL0 : 0 < L := by linarith
  have hr0 : 0 ≤ r := le_trans (by positivity) hrdef
  have hβ : 0 ≤ Real.exp (16 * r * w) - 1 := by
    have : 0 ≤ 16 * r * w := by positivity
    linarith [Real.one_le_exp this]
  have hη : 0 ≤ 40 * r * (1 + (Real.exp (16 * r * w) - 1)) + (Real.exp (16 * r * w) - 1) := by
    positivity
  have hg1 := G1_nonneg χ x.1
  have hg2 := G1_nonneg χ x.2
  have hh1 := H1_nonneg χ T x.1
  have hh2 := H1_nonneg χ T x.2
  by_cases hbox : |x.1| ≤ T ∧ |x.2| ≤ T
  · have hz : ∀ ξ : ℝ, |ξ| ≤ T → ‖zz L ξ‖ ≤ r := fun ξ hξ => by
      rw [norm_zz hL0]
      refine le_trans ?_ hrdef
      gcongr
      exact (norm_aa_le ξ).trans (by gcongr)
    have h1 := norm_Phi_sub_le (χ := χ) hL hw hY hr hrw (hz _ hbox.1) (hz _ hbox.2)
    have hk : ‖theta χ x.1‖ * ‖theta χ x.2‖ * ‖kk x.1 x.2‖ ≤ 25 * (G1 χ x.1 * G1 χ x.2) := by
      have := norm_Kf_le χ x; unfold Kf at this; rwa [norm_mul, norm_mul] at this
    have : 0 ≤ (L ^ 6 + 25) * (H1 χ T x.1 * G1 χ x.2 + G1 χ x.1 * H1 χ T x.2) := by positivity
    unfold Kf
    calc _ ≤ _ := h1
      _ ≤ 25 * (G1 χ x.1 * G1 χ x.2) *
          (40 * r * (1 + (Real.exp (16 * r * w) - 1)) + (Real.exp (16 * r * w) - 1)) := by gcongr
      _ ≤ _ := by linarith
  · have hout : G1 χ x.1 * G1 χ x.2 ≤ H1 χ T x.1 * G1 χ x.2 + G1 χ x.1 * H1 χ T x.2 := by
      rw [not_and_or] at hbox
      rcases hbox with h | h
      · rw [H1_eq (not_le.mp h)]; nlinarith
      · rw [H1_eq (not_le.mp h)]; nlinarith
    have hP := norm_Phi_le χ hL hw hY x
    have hK := norm_Kf_le χ x
    have hθ : ‖theta χ x.1‖ * ‖theta χ x.2‖ ≤ G1 χ x.1 * G1 χ x.2 := by
      unfold G1
      have a1 : ‖theta χ x.1‖ ≤ ‖theta χ x.1‖ * (1 + |x.1|) := by
        nlinarith [norm_nonneg (theta χ x.1), abs_nonneg x.1]
      have a2 : ‖theta χ x.2‖ ≤ ‖theta χ x.2‖ * (1 + |x.2|) := by
        nlinarith [norm_nonneg (theta χ x.2), abs_nonneg x.2]
      exact mul_le_mul a1 a2 (norm_nonneg _) (by positivity)
    have hL6 : 0 ≤ L ^ 6 := by positivity
    have : 0 ≤ 25 * (40 * r * (1 + (Real.exp (16 * r * w) - 1)) + (Real.exp (16 * r * w) - 1)) *
        (G1 χ x.1 * G1 χ x.2) := by positivity
    calc ‖Phi χ w Y L x - Kf χ x‖ ≤ ‖Phi χ w Y L x‖ + ‖Kf χ x‖ := norm_sub_le _ _
      _ ≤ L ^ 6 * (G1 χ x.1 * G1 χ x.2) + 25 * (G1 χ x.1 * G1 χ x.2) := by
          gcongr; exact hP.trans (by gcongr)
      _ = (L ^ 6 + 25) * (G1 χ x.1 * G1 χ x.2) := by ring
      _ ≤ (L ^ 6 + 25) * (H1 χ T x.1 * G1 χ x.2 + G1 χ x.1 * H1 χ T x.2) := by gcongr
      _ ≤ _ := by linarith

theorem sqrt_sqrt_pow_four {L : ℝ} (hL : 0 ≤ L) : (√(√L)) ^ 4 = L := by
  have h1 : (√(√L)) ^ 2 = √L := Real.sq_sqrt (Real.sqrt_nonneg L)
  calc (√(√L)) ^ 4 = ((√(√L)) ^ 2) ^ 2 := by ring
    _ = L := by rw [h1, Real.sq_sqrt hL]

theorem le_sqrt_sqrt {M L : ℝ} (hM : 0 ≤ M) (h : M ^ 4 ≤ L) : M ≤ √(√L) := by
  have e : √(√(M ^ 4)) = M := by
    rw [show M ^ 4 = (M ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity), Real.sqrt_sq hM]
  rw [← e]; exact Real.sqrt_le_sqrt (Real.sqrt_le_sqrt h)

theorem integral_mul_prod_vol (f g : ℝ → ℝ) :
    ∫ x : ℝ × ℝ, f x.1 * g x.2 = (∫ x, f x) * ∫ x, g x := by
  rw [Measure.volume_eq_prod]; exact integral_prod_mul f g

theorem integral_G1_le {χ : ℝ → ℝ} (h : ChiHyp χ) {C : ℝ}
    (hC : ∀ ξ : ℝ, ‖theta χ ξ‖ * (1 + |ξ|) ≤ C * (1 + ξ ^ 2)⁻¹) : ∫ ξ, G1 χ ξ ≤ C * π := by
  rw [← integral_univ_inv_one_add_sq, ← integral_const_mul]
  exact integral_mono (G1_integrable h) (integrable_inv_one_add_sq.const_mul C) fun ξ => hC ξ

theorem integral_H1_le {χ : ℝ → ℝ} (h : ChiHyp χ) {C T : ℝ} (hC0 : 0 ≤ C) (hT : 1 ≤ T)
    (hC : ∀ ξ : ℝ, T ≤ |ξ| → ‖theta χ ξ‖ * (1 + |ξ|) ≤ C * (T ^ 28)⁻¹ * (1 + ξ ^ 2)⁻¹) :
    ∫ ξ, H1 χ T ξ ≤ C * (T ^ 28)⁻¹ * π := by
  rw [← integral_univ_inv_one_add_sq, ← integral_const_mul]
  refine integral_mono (H1_integrable h T) (integrable_inv_one_add_sq.const_mul _) fun ξ => ?_
  by_cases hξ : T < |ξ|
  · rw [H1_eq hξ]; exact hC ξ hξ.le
  · have : H1 χ T ξ = 0 := Set.indicator_of_notMem (show ξ ∉ {ξ : ℝ | T < |ξ|} from hξ) _
    rw [this]; dsimp only; positivity

/-- **(F1)–(F2) for `Φ`.** PROVED (no Input). For `L` large, `w ≤ log L`, `Y ≥ exp(2L²)`:
`Φ` is integrable, `‖∫Φ - ∫₀¹ χ'²‖ ≤ ε` and `∫‖Φ‖ ≤ C₁`. -/
theorem phi_main {χ : ℝ → ℝ} (h : ChiHyp χ) :
    ∃ C₁ : ℝ, ∀ ε : ℝ, 0 < ε → ∃ L₀ : ℝ, ∀ L : ℝ, L₀ ≤ L → ∀ w : ℕ, (w : ℝ) ≤ Real.log L →
      ∀ Y : ℕ, Real.exp (2 * L ^ 2) ≤ Y →
        Integrable (Phi χ w Y L) ∧
        ‖(∫ x, Phi χ w Y L x) - ((∫ t in (0 : ℝ)..1, (deriv χ t) ^ 2 : ℝ) : ℂ)‖ ≤ ε ∧
        ∫ x, ‖Phi χ w Y L x‖ ≤ C₁ := by
  obtain ⟨C, hC0, hC1, hC2⟩ := theta_decay h
  set A := C * π with hA
  have hA0 : 0 ≤ A := by positivity
  have hI1 : ∫ ξ, G1 χ ξ ≤ A := integral_G1_le h hC1
  have hI10 : 0 ≤ ∫ ξ, G1 χ ξ := integral_nonneg (G1_nonneg χ)
  refine ⟨25 * A ^ 2 + 1, fun ε hε => ?_⟩
  set f : ℝ → ℝ := fun u => (25 * (560 * u ^ 3 * Real.exp (896 * u ^ 2) +
    (Real.exp (896 * u ^ 2) - 1)) + 52 * u ^ 4) * A ^ 2 with hfdef
  have hf : Tendsto (fun T : ℝ => f T⁻¹) atTop (𝓝 0) := by
    have hc : Continuous f := by rw [hfdef]; fun_prop
    have h0 : f 0 = 0 := by simp [hfdef]
    have := (hc.tendsto 0).comp (tendsto_inv_atTop_zero (𝕜 := ℝ))
    rwa [h0] at this
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp
    (hf.eventually (ge_mem_nhds (lt_min hε one_pos : (0 : ℝ) < min ε 1)))
  set M := max T₀ 8 with hMdef
  refine ⟨M ^ 4, fun L hL w hw Y hY => ?_⟩
  have hM8 : (8 : ℝ) ≤ M := le_max_right _ _
  have hL4 : (8 : ℝ) ^ 4 ≤ L := le_trans (pow_le_pow_left₀ (by norm_num) hM8 4) hL
  have hL0 : 0 ≤ L := le_trans (by norm_num) hL4
  set T := √(√L) with hTdef
  have hTM : M ≤ T := le_sqrt_sqrt (by linarith) hL
  have hT8 : 8 ≤ T := hM8.trans hTM
  have hT0 : 0 < T := by linarith
  have hT4 : T ^ 4 = L := sqrt_sqrt_pow_four hL0
  have hL100 : 100 ≤ L := by norm_num at hL4; linarith
  have hLpos : 0 < L := by linarith
  set u := T⁻¹ with hudef
  have hu0 : 0 < u := inv_pos.mpr hT0
  have huT : u * T = 1 := inv_mul_cancel₀ hT0.ne'
  have hu8 : u ≤ 1 / 8 := by rw [hudef, one_div]; exact inv_anti₀ (by norm_num) hT8
  have hfu : f u ≤ min ε 1 := hT₀ T ((le_max_left _ _).trans hTM)
  set r := 7 * (1 + T) / L with hrdef
  have hr0 : 0 ≤ r := by positivity
  have hr14 : r ≤ 14 * u ^ 3 := by
    rw [hrdef, ← hT4, div_le_iff₀ (by positivity)]
    have : u ^ 3 * T ^ 4 = T := by
      calc u ^ 3 * T ^ 4 = (u * T) ^ 3 * T := by ring
        _ = T := by rw [huT]; ring
    nlinarith
  have hlogT : Real.log L ≤ 4 * T := by
    rw [← hT4, Real.log_pow]
    have := Real.log_le_sub_one_of_pos hT0
    push_cast; linarith
  have hw4 : (w : ℝ) ≤ 4 * T := hw.trans hlogT
  have hw0 : (0 : ℝ) ≤ w := Nat.cast_nonneg w
  have hu2 : u ^ 2 ≤ 1 / 64 := by
    have : u ^ 2 ≤ (1 / 8) ^ 2 := pow_le_pow_left₀ hu0.le hu8 2
    linarith
  have hu3 : u ^ 3 ≤ 1 / 512 := by
    have : u ^ 3 ≤ (1 / 8) ^ 3 := pow_le_pow_left₀ hu0.le hu8 3
    linarith
  have hr : r ≤ 1 / 20 := by linarith
  have hrw' : r * w ≤ 56 * u ^ 2 := by
    calc r * w ≤ 14 * u ^ 3 * (4 * T) := mul_le_mul hr14 hw4 hw0 (by positivity)
      _ = 56 * u ^ 2 * (u * T) := by ring
      _ = 56 * u ^ 2 := by rw [huT]; ring
  have hrw : r * w ≤ 1 := by linarith
  have hbd := norm_Phi_sub_Kf_le (χ := χ) hL100 (by linarith) hw hY (le_refl r) hr hrw
  set η := 40 * r * (1 + (Real.exp (16 * r * w) - 1)) + (Real.exp (16 * r * w) - 1) with hηdef
  have hexp : Real.exp (16 * r * w) ≤ Real.exp (896 * u ^ 2) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hη : η ≤ 560 * u ^ 3 * Real.exp (896 * u ^ 2) + (Real.exp (896 * u ^ 2) - 1) := by
    rw [hηdef]
    have : 40 * r ≤ 560 * u ^ 3 := by linarith
    have e1 : 1 + (Real.exp (16 * r * w) - 1) = Real.exp (16 * r * w) := by ring
    rw [e1]
    have := mul_le_mul this hexp (Real.exp_pos _).le (by positivity)
    linarith
  have hη0 : 0 ≤ η := by
    have : 0 ≤ 16 * r * w := by positivity
    have := Real.one_le_exp this
    rw [hηdef]; positivity
  -- integrability
  have iG := G1_integrable h
  have iH := H1_integrable h T
  have iGG : Integrable (fun x : ℝ × ℝ => G1 χ x.1 * G1 χ x.2) := by
    rw [Measure.volume_eq_prod]; exact iG.mul_prod iG
  have iHG : Integrable (fun x : ℝ × ℝ => H1 χ T x.1 * G1 χ x.2) := by
    rw [Measure.volume_eq_prod]; exact iH.mul_prod iG
  have iGH : Integrable (fun x : ℝ × ℝ => G1 χ x.1 * H1 χ T x.2) := by
    rw [Measure.volume_eq_prod]; exact iG.mul_prod iH
  have iS : Integrable (fun x : ℝ × ℝ => H1 χ T x.1 * G1 χ x.2 + G1 χ x.1 * H1 χ T x.2) :=
    iHG.add iGH
  set bnd : ℝ × ℝ → ℝ := fun x => 25 * η * (G1 χ x.1 * G1 χ x.2) +
    (L ^ 6 + 25) * (H1 χ T x.1 * G1 χ x.2 + G1 χ x.1 * H1 χ T x.2) with hbnddef
  have ibnd : Integrable bnd :=
    (iGG.const_mul _).add (iS.const_mul _)
  have hpt : ∀ x, ‖Phi χ w Y L x - Kf χ x‖ ≤ bnd x := fun x => by
    have := hbd x; simp only [hbnddef]; linarith
  have iK : Integrable (Kf χ) :=
    (iGG.const_mul 25).mono' (continuous_Kf h).aestronglyMeasurable
      (Eventually.of_forall fun x => norm_Kf_le χ x)
  have iD : Integrable fun x => Phi χ w Y L x - Kf χ x :=
    ibnd.mono' ((continuous_Phi h w Y hLpos).sub (continuous_Kf h)).aestronglyMeasurable
      (Eventually.of_forall hpt)
  have iP : Integrable (Phi χ w Y L) := by
    convert iD.add iK using 1; ext x; simp
  -- the integral of the bound
  set I1 := ∫ ξ, G1 χ ξ
  set IH := ∫ ξ, H1 χ T ξ
  have hIH : IH ≤ A * (T ^ 28)⁻¹ := by
    have := integral_H1_le h hC0 (by linarith) (hC2 T (by linarith))
    rw [hA]; linarith [show C * (T ^ 28)⁻¹ * π = C * π * (T ^ 28)⁻¹ by ring]
  have hIH0 : 0 ≤ IH := integral_nonneg (H1_nonneg χ T)
  have hibnd : ∫ x, bnd x = 25 * η * (I1 * I1) + (L ^ 6 + 25) * (IH * I1 + I1 * IH) := by
    simp only [hbnddef]
    rw [integral_add (iGG.const_mul _) (iS.const_mul _), integral_const_mul,
      integral_const_mul, integral_add iHG iGH,
      integral_mul_prod_vol, integral_mul_prod_vol, integral_mul_prod_vol]
  have hT28 : (L ^ 6 + 25) * (T ^ 28)⁻¹ ≤ 26 * u ^ 4 := by
    rw [← hT4]
    have e : ((T ^ 4) ^ 6 + 25) * (T ^ 28)⁻¹ = u ^ 4 + 25 * u ^ 28 := by
      rw [hudef]; field_simp
    rw [e]
    have : u ^ 28 ≤ u ^ 4 := pow_le_pow_of_le_one hu0.le (by linarith) (by norm_num)
    linarith
  have hbndle : ∫ x, bnd x ≤ min ε 1 := by
    rw [hibnd]
    have h1 : I1 * I1 ≤ A ^ 2 := by nlinarith
    have h2 : (L ^ 6 + 25) * (IH * I1 + I1 * IH) ≤ 52 * u ^ 4 * A ^ 2 := by
      have hL6 : 0 ≤ L ^ 6 + 25 := by positivity
      calc (L ^ 6 + 25) * (IH * I1 + I1 * IH) = 2 * I1 * ((L ^ 6 + 25) * IH) := by ring
        _ ≤ 2 * A * ((L ^ 6 + 25) * (A * (T ^ 28)⁻¹)) := by gcongr
        _ = 2 * A ^ 2 * ((L ^ 6 + 25) * (T ^ 28)⁻¹) := by ring
        _ ≤ 2 * A ^ 2 * (26 * u ^ 4) := by gcongr
        _ = 52 * u ^ 4 * A ^ 2 := by ring
    have h3 : 25 * η * (I1 * I1) ≤ 25 * (560 * u ^ 3 * Real.exp (896 * u ^ 2) +
        (Real.exp (896 * u ^ 2) - 1)) * A ^ 2 := by
      have := mul_le_mul hη h1 (by positivity) (by
        have : 1 ≤ Real.exp (896 * u ^ 2) := Real.one_le_exp (by positivity)
        positivity)
      nlinarith
    have : f u = (25 * (560 * u ^ 3 * Real.exp (896 * u ^ 2) +
      (Real.exp (896 * u ^ 2) - 1)) + 52 * u ^ 4) * A ^ 2 := rfl
    linarith
  refine ⟨iP, ?_, ?_⟩
  · rw [← plancherel_kk h]
    have e : (∫ p : ℝ × ℝ, theta χ p.1 * theta χ p.2 * kk p.1 p.2) = ∫ x, Kf χ x := rfl
    rw [e, ← integral_sub iP iK]
    refine (norm_integral_le_integral_norm _).trans ?_
    refine (integral_mono iD.norm ibnd hpt).trans ?_
    exact hbndle.trans (min_le_left _ _)
  · have hpt2 : ∀ x, ‖Phi χ w Y L x‖ ≤ 25 * (G1 χ x.1 * G1 χ x.2) + bnd x := fun x => by
      have := norm_Kf_le χ x
      have := hpt x
      have := norm_le_norm_add_norm_sub' (Phi χ w Y L x) (Kf χ x)
      linarith
    have i2 : Integrable fun x : ℝ × ℝ => 25 * (G1 χ x.1 * G1 χ x.2) + bnd x :=
      (iGG.const_mul 25).add ibnd
    refine (integral_mono iP.norm i2 hpt2).trans ?_
    rw [integral_add (iGG.const_mul 25) ibnd, integral_const_mul,
      integral_mul_prod_vol]
    have h1 : I1 * I1 ≤ A ^ 2 := by nlinarith
    have := min_le_right ε 1
    linarith

end H4P.HL.E.R8c
