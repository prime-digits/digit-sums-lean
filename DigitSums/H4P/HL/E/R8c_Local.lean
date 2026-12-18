import DigitSums.H4P.HL.E.R8c_Phi

/-!
# Seat r8c: the local factors `E_p` and the correction `G = ∏_p E_p / ∏_{p,a} Z_p`

Paper: `h4v73.tex` l.325 ("Thus `G = 1 + O(w^{-1/2} + (log w)^{-1})`") and l.384.

For an index set `ι` (`k = |ι|`), local densities `ω_p(V)` and exponents `s, s' : ι → ℂ`
(`Re ≥ 0`), the local factor of the Euler product is
`E_p = ∑_{U, U' ⊆ ι} ω'_p(U ∪ U') ∏_a (-p^{-s_a})^{[a∈U]} (-p^{-s'_a})^{[a∈U']}`
(`ω'_p(∅) = 1`). With `X = p^{-s}`, the model factor (`ω_p(V) = p^{-|V|}`) is
`∏_a (1 - X_a/p - X'_a/p + X_a X'_a/p)`, which differs from `∏_a Z_p(s_a, s'_a)` by
`∏_a (1 + O(p^{-2}))`. Hence (`G_bounds`) with `B = 16k/w + 8^k(|K|/w + 2∑_{p∈E} 1/p)`,
`‖G - 1‖ ≤ e^B - 1` and `‖G‖ ≤ e^B`. PROVED; no Input.
-/

open Real Complex MeasureTheory Set Filter Topology Finset

namespace H4P.HL.E.R8c

/-! ## Sums over pairs of subsets -/

/-- `c` or `1`. -/
noncomputable def bf (b : Bool) (c : ℂ) : ℂ := if b then c else 1

theorem norm_bf_le {b : Bool} {c : ℂ} (hc : ‖c‖ ≤ 1) : ‖bf b c‖ ≤ 1 := by
  cases b <;> simp [bf, hc]

theorem sum_powerset_prod_bool {ι : Type*} [Fintype ι] [DecidableEq ι] (F : ι → Bool → ℂ) :
    ∑ U ∈ (univ : Finset ι).powerset, ∏ a, F a (decide (a ∈ U)) =
      ∏ a, (F a true + F a false) := by
  rw [prod_add]
  refine sum_congr rfl fun U _ => ?_
  have e : ∀ a, F a (decide (a ∈ U)) = if a ∈ U then F a true else F a false := fun a => by
    by_cases h : a ∈ U <;> simp [h]
  simp only [e]
  rw [prod_ite]
  congr 1
  · congr 1; ext a; simp
  · congr 1; ext a; simp

theorem sum_powerset_prod_bool2 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : ι → Bool → Bool → ℂ) :
    ∑ U ∈ (univ : Finset ι).powerset, ∑ U' ∈ (univ : Finset ι).powerset,
      ∏ a, F a (decide (a ∈ U)) (decide (a ∈ U')) =
      ∏ a, ((F a true true + F a true false) + (F a false true + F a false false)) := by
  have h1 : ∀ U : Finset ι, ∑ U' ∈ (univ : Finset ι).powerset,
      ∏ a, F a (decide (a ∈ U)) (decide (a ∈ U')) =
      ∏ a, (F a (decide (a ∈ U)) true + F a (decide (a ∈ U)) false) := fun U =>
    sum_powerset_prod_bool (fun a b' => F a (decide (a ∈ U)) b')
  simp only [h1]
  exact sum_powerset_prod_bool (fun a b => F a b true + F a b false)

/-! ## The local factor -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `ω'_p(V)`: `1` at `V = ∅`, else `ω_p(V)`. -/
noncomputable def ωe (ω : ℕ → Finset ι → ℝ) (p : ℕ) (V : Finset ι) : ℝ :=
  if V = ∅ then 1 else ω p V

/-- The monomial `∏_a (-p^{-s_a})^{[a∈U]} (-p^{-s'_a})^{[a∈U']}`. -/
noncomputable def mono (p : ℕ) (s s' : ι → ℂ) (U U' : Finset ι) : ℂ :=
  ∏ a, (bf (decide (a ∈ U)) (-(p : ℂ) ^ (-s a)) * bf (decide (a ∈ U')) (-(p : ℂ) ^ (-s' a)))

/-- The local factor `E_p`. -/
noncomputable def Ep (ω : ℕ → Finset ι → ℝ) (p : ℕ) (s s' : ι → ℂ) : ℂ :=
  ∑ U ∈ (univ : Finset ι).powerset, ∑ U' ∈ (univ : Finset ι).powerset,
    (ωe ω p (U ∪ U') : ℂ) * mono p s s' U U'

/-- The model local factor (`ω_p(V) = p^{-|V|}`). -/
noncomputable def E0p (p : ℕ) (s s' : ι → ℂ) : ℂ :=
  ∑ U ∈ (univ : Finset ι).powerset, ∑ U' ∈ (univ : Finset ι).powerset,
    (((1 / (p : ℝ)) ^ (U ∪ U').card : ℝ) : ℂ) * mono p s s' U U'

/-- `1 - X/p - X'/p + X X'/p`. -/
noncomputable def Zt (p : ℕ) (X X' : ℂ) : ℂ := 1 - X / p - X' / p + X * X' / p

theorem E0p_eq (p : ℕ) (s s' : ι → ℂ) :
    E0p p s s' = ∏ a, Zt p ((p : ℂ) ^ (-s a)) ((p : ℂ) ^ (-s' a)) := by
  have hw : ∀ U U' : Finset ι, (((1 / (p : ℝ)) ^ (U ∪ U').card : ℝ) : ℂ) =
      ∏ a, bf (decide (a ∈ U) || decide (a ∈ U')) (1 / (p : ℂ)) := fun U U' => by
    have : ∀ a, bf (decide (a ∈ U) || decide (a ∈ U')) (1 / (p : ℂ)) =
        if a ∈ U ∪ U' then 1 / (p : ℂ) else 1 := fun a => by
      by_cases h1 : a ∈ U <;> by_cases h2 : a ∈ U' <;> simp [bf, h1, h2]
    simp only [this]
    rw [prod_ite, prod_const_one, mul_one, prod_const]
    push_cast
    congr 2
    ext a; simp
  unfold E0p mono
  simp only [hw, ← prod_mul_distrib]
  rw [sum_powerset_prod_bool2 (fun a b b' => bf (b || b') (1 / (p : ℂ)) *
    (bf b (-(p : ℂ) ^ (-s a)) * bf b' (-(p : ℂ) ^ (-s' a))))]
  refine prod_congr rfl fun a _ => ?_
  simp [bf, Zt]
  ring

theorem norm_mono_le {p : ℕ} (hp : p.Prime) {s s' : ι → ℂ} (hs : ∀ a, 0 ≤ (s a).re)
    (hs' : ∀ a, 0 ≤ (s' a).re) (U U' : Finset ι) : ‖mono p s s' U U'‖ ≤ 1 := by
  unfold mono
  rw [norm_prod]
  refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun a _ => ?_
  rw [norm_mul]
  have h1 : ‖bf (decide (a ∈ U)) (-(p : ℂ) ^ (-s a))‖ ≤ 1 :=
    norm_bf_le (by rw [norm_neg]; exact norm_ppow_le_one hp (hs a))
  have h2 : ‖bf (decide (a ∈ U')) (-(p : ℂ) ^ (-s' a))‖ ≤ 1 :=
    norm_bf_le (by rw [norm_neg]; exact norm_ppow_le_one hp (hs' a))
  calc _ ≤ 1 * 1 := mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
    _ = 1 := by ring

theorem norm_Ep_sub_E0p_le {ω : ℕ → Finset ι → ℝ} {p : ℕ} (hp : p.Prime) {s s' : ι → ℂ}
    (hs : ∀ a, 0 ≤ (s a).re) (hs' : ∀ a, 0 ≤ (s' a).re) {δ : ℝ}
    (hδ : ∀ V : Finset ι, |ωe ω p V - (1 / (p : ℝ)) ^ V.card| ≤ δ) :
    ‖Ep ω p s s' - E0p p s s'‖ ≤ 4 ^ Fintype.card ι * δ := by
  unfold Ep E0p
  rw [← sum_sub_distrib]
  simp only [← sum_sub_distrib, ← sub_mul]
  have hb : ∀ U U' : Finset ι,
      ‖((ωe ω p (U ∪ U') : ℝ) : ℂ) - (((1 / (p : ℝ)) ^ (U ∪ U').card : ℝ) : ℂ)‖ *
        ‖mono p s s' U U'‖ ≤ δ := fun U U' => by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have := norm_mono_le hp hs hs' U U'
    have h0 := (abs_nonneg _).trans (hδ (U ∪ U'))
    calc _ ≤ δ * 1 := mul_le_mul (hδ _) this (norm_nonneg _) h0
      _ = δ := by ring
  calc ‖∑ U ∈ (univ : Finset ι).powerset, ∑ U' ∈ (univ : Finset ι).powerset,
        (((ωe ω p (U ∪ U') : ℝ) : ℂ) - (((1 / (p : ℝ)) ^ (U ∪ U').card : ℝ) : ℂ)) *
          mono p s s' U U'‖
      ≤ ∑ U ∈ (univ : Finset ι).powerset, ∑ U' ∈ (univ : Finset ι).powerset, δ := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun U _ => ?_)
        refine (norm_sum_le _ _).trans (sum_le_sum fun U' _ => ?_)
        rw [norm_mul]; exact hb U U'
    _ = 4 ^ Fintype.card ι * δ := by
        simp only [sum_const, card_powerset, card_univ, nsmul_eq_mul]
        push_cast
        rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]; ring

/-! ## The factor `Zt/Z_p` -/

theorem Zp_eq_X {p : ℕ} (hp : p.Prime) (s s' : ℂ) :
    Zp p s s' = (1 - (p : ℂ) ^ (-s) / p) * (1 - (p : ℂ) ^ (-s') / p) *
      (1 - (p : ℂ) ^ (-s) * (p : ℂ) ^ (-s') / p)⁻¹ := by
  unfold Zp
  rw [ppow_one_add hp, ppow_one_add hp, add_assoc, ppow_one_add hp, ppow_add hp]
  ring

theorem norm_Zt_div_Zp_sub_one_le {p : ℕ} (hp : p.Prime) {s s' : ℂ} (hs : 0 ≤ s.re)
    (hs' : 0 ≤ s'.re) :
    ‖Zt p ((p : ℂ) ^ (-s)) ((p : ℂ) ^ (-s')) / Zp p s s' - 1‖ ≤ 16 / (p : ℝ) ^ 2 := by
  rw [Zp_eq_X hp]
  set X := (p : ℂ) ^ (-s)
  set X' := (p : ℂ) ^ (-s')
  have hX : ‖X‖ ≤ 1 := norm_ppow_le_one hp hs
  have hX' : ‖X'‖ ≤ 1 := norm_ppow_le_one hp hs'
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hpn : ‖(p : ℂ)‖ = p := by simp
  have hdiv : ∀ Z : ℂ, ‖Z‖ ≤ 1 → ‖Z / p‖ ≤ 1 / 2 := fun Z hZ => by
    rw [norm_div, hpn, div_le_iff₀ (by linarith)]; linarith
  have d1 : 1 / 2 ≤ ‖1 - X / p‖ := by
    have := norm_sub_norm_le (1 : ℂ) (X / p); rw [norm_one] at this; linarith [hdiv X hX]
  have d2 : 1 / 2 ≤ ‖1 - X' / p‖ := by
    have := norm_sub_norm_le (1 : ℂ) (X' / p); rw [norm_one] at this; linarith [hdiv X' hX']
  have hXX : ‖X * X'‖ ≤ 1 := by
    rw [norm_mul]; calc ‖X‖ * ‖X'‖ ≤ 1 * 1 := mul_le_mul hX hX' (norm_nonneg _) zero_le_one
      _ = 1 := by ring
  have d3 : 1 / 2 ≤ ‖1 - X * X' / p‖ := by
    have := norm_sub_norm_le (1 : ℂ) (X * X' / p); rw [norm_one] at this
    linarith [hdiv (X * X') hXX]
  have n1 : 1 - X / p ≠ 0 := by intro h; rw [h] at d1; simp at d1; linarith
  have n2 : 1 - X' / p ≠ 0 := by intro h; rw [h] at d2; simp at d2; linarith
  have n3 : 1 - X * X' / p ≠ 0 := by intro h; rw [h] at d3; simp at d3; linarith
  have hD : (1 - X / p) * (1 - X' / p) ≠ 0 := mul_ne_zero n1 n2
  have key : Zt p X X' / ((1 - X / p) * (1 - X' / p) * (1 - X * X' / p)⁻¹) - 1 =
      (-(X * X' * (1 - X) * (1 - X')) / (p : ℂ) ^ 2) * ((1 - X / p) * (1 - X' / p))⁻¹ := by
    rw [div_eq_mul_inv, mul_inv ((1 - X / p) * (1 - X' / p)), inv_inv]
    have hi := mul_inv_cancel₀ hD
    unfold Zt
    linear_combination hi
  rw [key, norm_mul, norm_inv, norm_div, norm_neg, norm_mul, norm_mul, norm_mul, norm_mul,
    norm_pow, hpn]
  have m1 : ‖1 - X‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
  have m2 : ‖1 - X'‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
  have hd : 1 / 4 ≤ ‖1 - X / p‖ * ‖1 - X' / p‖ := by nlinarith
  have hnum : ‖X‖ * ‖X'‖ * ‖1 - X‖ * ‖1 - X'‖ ≤ 4 := by
    calc ‖X‖ * ‖X'‖ * ‖1 - X‖ * ‖1 - X'‖ ≤ 1 * 1 * 2 * 2 := by gcongr
      _ = 4 := by norm_num
  have hinv : (‖1 - X / p‖ * ‖1 - X' / p‖)⁻¹ ≤ 4 := by
    calc (‖1 - X / p‖ * ‖1 - X' / p‖)⁻¹ ≤ (1 / 4)⁻¹ := inv_anti₀ (by norm_num) hd
      _ = 4 := by norm_num
  have hp2' : (0 : ℝ) < (p : ℝ) ^ 2 := by positivity
  calc ‖X‖ * ‖X'‖ * ‖1 - X‖ * ‖1 - X'‖ / (p : ℝ) ^ 2 * (‖1 - X / p‖ * ‖1 - X' / p‖)⁻¹
      ≤ 4 / (p : ℝ) ^ 2 * 4 := by gcongr
    _ = 16 / (p : ℝ) ^ 2 := by ring

theorem half_le_norm_Zt {p : ℕ} (hp : p.Prime) (hp6 : 6 ≤ p) {s s' : ℂ} (hs : 0 ≤ s.re)
    (hs' : 0 ≤ s'.re) : 1 / 2 ≤ ‖Zt p ((p : ℂ) ^ (-s)) ((p : ℂ) ^ (-s'))‖ := by
  set X := (p : ℂ) ^ (-s)
  set X' := (p : ℂ) ^ (-s')
  have hX : ‖X‖ ≤ 1 := norm_ppow_le_one hp hs
  have hX' : ‖X'‖ ≤ 1 := norm_ppow_le_one hp hs'
  have hp6' : (6 : ℝ) ≤ p := by exact_mod_cast hp6
  have hpn : ‖(p : ℂ)‖ = p := by simp
  have hdiv : ∀ Z : ℂ, ‖Z‖ ≤ 1 → ‖Z / p‖ ≤ 1 / 6 := fun Z hZ => by
    rw [norm_div, hpn, div_le_iff₀ (by linarith)]; linarith
  have hXX : ‖X * X'‖ ≤ 1 := by
    rw [norm_mul]; calc ‖X‖ * ‖X'‖ ≤ 1 * 1 := mul_le_mul hX hX' (norm_nonneg _) zero_le_one
      _ = 1 := by ring
  unfold Zt
  have e : (1 : ℂ) - X / p - X' / p + X * X' / p = 1 - (X / p + X' / p - X * X' / p) := by ring
  rw [e]
  have h3 : ‖X / p + X' / p - X * X' / p‖ ≤ 1 / 2 := by
    refine (norm_sub_le _ _).trans ?_
    have := norm_add_le (X / p) (X' / p)
    linarith [hdiv X hX, hdiv X' hX', hdiv (X * X') hXX]
  have := norm_sub_norm_le (1 : ℂ) (X / p + X' / p - X * X' / p)
  rw [norm_one] at this; linarith

/-! ## The local hypotheses and `δ_p` -/

/-- Local copy of the hypotheses of `GYLocalE` (same fields). -/
structure LocHyp (w : ℕ) (K : ℝ) (E : Finset ℕ) (ω : ℕ → Finset ι → ℝ) : Prop where
  nonneg : ∀ p V, 0 ≤ ω p V
  anti : ∀ p V V', V ⊆ V' → ω p V' ≤ ω p V
  single : ∀ p : ℕ, p.Prime → w < p → ∀ a : ι, ω p {a} = 1 / p
  off : ∀ p : ℕ, p.Prime → w < p → p ∉ E → ∀ V : Finset ι, 2 ≤ V.card →
      |ω p V - (1 / (p : ℝ)) ^ V.card| ≤ K / (p : ℝ) ^ 2

/-- `δ_p = |K|/p² + 2/p·[p ∈ E]`. -/
noncomputable def dlt (K : ℝ) (E : Finset ℕ) (p : ℕ) : ℝ :=
  |K| / (p : ℝ) ^ 2 + if p ∈ E then 2 / (p : ℝ) else 0

theorem dlt_nonneg (K : ℝ) (E : Finset ℕ) (p : ℕ) : 0 ≤ dlt K E p := by
  unfold dlt; split_ifs <;> positivity

theorem ωe_delta {w : ℕ} {K : ℝ} {E : Finset ℕ} {ω : ℕ → Finset ι → ℝ} (h : LocHyp w K E ω)
    {p : ℕ} (hp : p.Prime) (hwp : w < p) (V : Finset ι) :
    |ωe ω p V - (1 / (p : ℝ)) ^ V.card| ≤ dlt K E p := by
  have hd0 := dlt_nonneg K E p
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have hp0 : (0 : ℝ) < p := by linarith
  unfold ωe
  split_ifs with hV
  · subst hV; simpa using hd0
  · obtain ⟨a, ha⟩ := Finset.nonempty_of_ne_empty hV
    by_cases h1 : V.card = 1
    · obtain ⟨b, rfl⟩ := Finset.card_eq_one.mp h1
      rw [h.single p hp hwp b]; simpa using hd0
    have h2 : 2 ≤ V.card := by
      have := Finset.card_pos.mpr ⟨a, ha⟩; omega
    by_cases hE : p ∈ E
    · have hω0 := h.nonneg p V
      have hω1 : ω p V ≤ 1 / p := by
        rw [← h.single p hp hwp a]; exact h.anti p {a} V (by simpa using ha)
      have hq0 : 0 ≤ (1 / (p : ℝ)) ^ V.card := by positivity
      have hq1 : (1 / (p : ℝ)) ^ V.card ≤ 1 / p := by
        have : (1 / (p : ℝ)) ≤ 1 := by rw [div_le_one hp0]; exact hp1
        calc (1 / (p : ℝ)) ^ V.card ≤ (1 / (p : ℝ)) ^ 1 :=
              pow_le_pow_of_le_one (by positivity) this (by omega)
          _ = 1 / p := pow_one _
      unfold dlt; simp only [hE, ↓reduceIte]
      have : 0 ≤ |K| / (p : ℝ) ^ 2 := by positivity
      have e2 : 2 / (p : ℝ) = 2 * (1 / p) := by ring
      rw [abs_le, e2]; constructor
      · have : 0 ≤ 1 / (p : ℝ) := by positivity
        linarith
      · have : 0 ≤ 1 / (p : ℝ) := by positivity
        linarith
    · have := h.off p hp hwp hE V h2
      unfold dlt; simp only [hE, ↓reduceIte, add_zero]
      refine this.trans ?_
      gcongr; exact le_abs_self K

/-! ## The correction `G` -/

/-- `z_a = a(ξ_a)/L`, `z'_a = a(ξ'_a)/L`. -/
noncomputable def zv (L : ℝ) (x : ι → ℝ × ℝ) (a : ι) : ℂ := zz L (x a).1

noncomputable def zv' (L : ℝ) (x : ι → ℝ × ℝ) (a : ι) : ℂ := zz L (x a).2

/-- `G(x) = ∏_{w<p<Y} E_p(z,z') / ∏_a Z_p(z_a, z'_a)`. -/
noncomputable def Gf (ω : ℕ → Finset ι → ℝ) (w Y : ℕ) (L : ℝ) (x : ι → ℝ × ℝ) : ℂ :=
  ∏ p ∈ PS w Y, (Ep ω p (zv L x) (zv' L x) / ∏ a, Zp p (zv L x a) (zv' L x a))

theorem norm_mul_sub_one_le {A B : ℂ} {α β : ℝ} (hA : ‖A - 1‖ ≤ Real.exp α - 1)
    (hB : ‖B - 1‖ ≤ Real.exp β - 1) : ‖A * B - 1‖ ≤ Real.exp (α + β) - 1 := by
  have hA' : ‖A‖ ≤ Real.exp α := by
    have : ‖A‖ ≤ ‖(1 : ℂ)‖ + ‖A - 1‖ := by
      calc ‖A‖ = ‖1 + (A - 1)‖ := by ring_nf
        _ ≤ _ := norm_add_le _ _
    rw [norm_one] at this; linarith
  have hβ : 0 ≤ Real.exp β - 1 := (norm_nonneg _).trans hB
  calc ‖A * B - 1‖ = ‖A * (B - 1) + (A - 1)‖ := by ring_nf
    _ ≤ ‖A‖ * ‖B - 1‖ + ‖A - 1‖ := by
        refine (norm_add_le _ _).trans ?_; rw [norm_mul]
    _ ≤ Real.exp α * (Real.exp β - 1) + (Real.exp α - 1) := by gcongr
    _ = Real.exp (α + β) - 1 := by rw [Real.exp_add]; ring

theorem sum_Ioc_inv_sq_le {w : ℕ} (hw : 1 ≤ w) (N : ℕ) :
    ∑ n ∈ Ioc w N, (1 : ℝ) / (n : ℝ) ^ 2 ≤ 1 / w := by
  have hw' : (1 : ℝ) ≤ w := by exact_mod_cast hw
  have key : ∀ N, w ≤ N → ∑ n ∈ Ioc w N, (1 : ℝ) / (n : ℝ) ^ 2 ≤ 1 / w - 1 / N := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base => simp
    | succ N hN ih =>
      rw [sum_Ioc_succ_top hN]
      have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hw.trans hN
      have : (1 : ℝ) / ((N + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / N - 1 / ((N + 1 : ℕ) : ℝ) := by
        push_cast
        rw [div_sub_div _ _ (by positivity) (by positivity),
          div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      linarith
  rcases le_or_gt w N with h | h
  · have := key N h
    have : (0 : ℝ) ≤ 1 / N := by positivity
    linarith
  · rw [Finset.Ioc_eq_empty (by omega)]; simp

theorem sum_PS_inv_sq_le {w : ℕ} (hw : 1 ≤ w) (Y : ℕ) :
    ∑ p ∈ PS w Y, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 1 / w := by
  refine le_trans ?_ (sum_Ioc_inv_sq_le hw Y)
  refine sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun _ _ _ => by positivity
  have := mem_PS.mp hp
  simp only [Finset.mem_Ioc]; omega

theorem G_bounds {w : ℕ} (hw : 6 ≤ w) {K : ℝ} {E : Finset ℕ} {ω : ℕ → Finset ι → ℝ}
    (hω : LocHyp w K E ω) {L : ℝ} (hL : 0 < L) (Y : ℕ) (x : ι → ℝ × ℝ) :
    ‖Gf ω w Y L x - 1‖ ≤ Real.exp (16 * Fintype.card ι / w +
        8 ^ Fintype.card ι * (|K| / w + 2 * ∑ p ∈ E, (1 : ℝ) / p)) - 1 ∧
      ‖Gf ω w Y L x‖ ≤ Real.exp (16 * Fintype.card ι / w +
        8 ^ Fintype.card ι * (|K| / w + 2 * ∑ p ∈ E, (1 : ℝ) / p)) := by
  set k := Fintype.card ι
  have hs : ∀ a, 0 ≤ (zv L x a).re := fun a => zz_re_nonneg hL _
  have hs' : ∀ a, 0 ≤ (zv' L x a).re := fun a => zz_re_nonneg hL _
  have hw1 : 1 ≤ w := by omega
  have hw0 : (0 : ℝ) < w := by exact_mod_cast (show 0 < w by omega)
  -- the two factors
  set hh : ℕ × ι → ℂ := fun q => Zt q.1 ((q.1 : ℂ) ^ (-zv L x q.2)) ((q.1 : ℂ) ^ (-zv' L x q.2)) /
    Zp q.1 (zv L x q.2) (zv' L x q.2) with hhdef
  set rr : ℕ → ℂ := fun p => Ep ω p (zv L x) (zv' L x) / E0p p (zv L x) (zv' L x) with hrrdef
  have hfac : ∀ p ∈ PS w Y, Ep ω p (zv L x) (zv' L x) / ∏ a, Zp p (zv L x a) (zv' L x a) =
      (∏ a, hh (p, a)) * rr p := fun p hp => by
    have hpp := (mem_PS.mp hp).2.1
    have hp6 : 6 ≤ p := by have := (mem_PS.mp hp).2.2; omega
    have hE0 : E0p p (zv L x) (zv' L x) ≠ 0 := by
      rw [E0p_eq]
      refine prod_ne_zero_iff.mpr fun a _ => fun h0 => ?_
      have := half_le_norm_Zt hpp hp6 (hs a) (hs' a)
      rw [h0] at this; simp at this; linarith
    have hZ : ∀ a, Zp p (zv L x a) (zv' L x a) ≠ 0 := fun a => Zp_ne_zero hpp (hs a) (hs' a)
    simp only [hhdef, hrrdef]
    rw [prod_div_distrib, ← E0p_eq]
    field_simp
  have hG : Gf ω w Y L x = (∏ q ∈ PS w Y ×ˢ (univ : Finset ι), hh q) * ∏ p ∈ PS w Y, rr p := by
    rw [Gf, prod_congr rfl hfac, prod_mul_distrib, prod_product]
  have hA : ‖∏ q ∈ PS w Y ×ˢ (univ : Finset ι), hh q - 1‖ ≤
      Real.exp (16 * k / w) - 1 := by
    refine (norm_prod_sub_one_le_exp _ _ (fun q => 16 / (q.1 : ℝ) ^ 2) fun q hq => ?_).trans ?_
    · have hq1 := (mem_PS.mp (mem_product.mp hq).1).2.1
      exact norm_Zt_div_Zp_sub_one_le hq1 (hs q.2) (hs' q.2)
    · rw [sum_product]
      simp only [sum_const, card_univ, nsmul_eq_mul]
      have : ∑ p ∈ PS w Y, (k : ℝ) * (16 / (p : ℝ) ^ 2) ≤ 16 * (k : ℝ) / (w : ℝ) := by
        rw [← mul_sum]
        have := sum_PS_inv_sq_le hw1 Y
        have e : ∑ p ∈ PS w Y, 16 / (p : ℝ) ^ 2 = 16 * ∑ p ∈ PS w Y, 1 / (p : ℝ) ^ 2 := by
          rw [mul_sum]; refine sum_congr rfl fun p _ => by ring
        rw [e]
        have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        calc (k : ℝ) * (16 * ∑ p ∈ PS w Y, 1 / (p : ℝ) ^ 2) ≤ k * (16 * (1 / w)) := by gcongr
          _ = 16 * k / w := by ring
      linarith [Real.exp_le_exp.mpr this]
  have hB : ‖∏ p ∈ PS w Y, rr p - 1‖ ≤
      Real.exp (8 ^ k * (|K| / w + 2 * ∑ p ∈ E, (1 : ℝ) / p)) - 1 := by
    refine (norm_prod_sub_one_le_exp _ _ (fun p => 8 ^ k * dlt K E p) fun p hp => ?_).trans ?_
    · have hpp := (mem_PS.mp hp).2.1
      have hwp := (mem_PS.mp hp).2.2
      have hp6 : 6 ≤ p := by omega
      have hE0n : (1 / 2 : ℝ) ^ k ≤ ‖E0p p (zv L x) (zv' L x)‖ := by
        rw [E0p_eq, norm_prod]
        calc (1 / 2 : ℝ) ^ k = ∏ _a : ι, (1 / 2 : ℝ) := by rw [prod_const, card_univ]
          _ ≤ _ := prod_le_prod₀ (fun _ _ => by norm_num) fun a _ =>
              half_le_norm_Zt hpp hp6 (hs a) (hs' a)
      have hE0 : E0p p (zv L x) (zv' L x) ≠ 0 := by
        intro h0; rw [h0, norm_zero] at hE0n
        have : (0 : ℝ) < (1 / 2) ^ k := by positivity
        linarith
      have hd := norm_Ep_sub_E0p_le hpp hs hs' (ωe_delta hω hpp hwp)
      simp only [hrrdef]
      rw [div_sub_one hE0, norm_div, div_le_iff₀ (norm_pos_iff.mpr hE0)]
      calc ‖Ep ω p (zv L x) (zv' L x) - E0p p (zv L x) (zv' L x)‖ ≤ 4 ^ k * dlt K E p := hd
        _ = 8 ^ k * dlt K E p * (1 / 2) ^ k := by
            rw [show (8 : ℝ) = 4 * 2 by norm_num, mul_pow]
            have h2 : (2 : ℝ) ^ k * (1 / 2) ^ k = 1 := by rw [← mul_pow]; norm_num
            linear_combination (-(4 : ℝ) ^ k * dlt K E p) * h2
        _ ≤ 8 ^ k * dlt K E p * ‖E0p p (zv L x) (zv' L x)‖ := by
            have := dlt_nonneg K E p
            gcongr
    · rw [← mul_sum]
      have hs1 : ∑ p ∈ PS w Y, dlt K E p ≤ |K| / w + 2 * ∑ p ∈ E, (1 : ℝ) / p := by
        unfold dlt
        rw [sum_add_distrib]
        have a1 : ∑ p ∈ PS w Y, |K| / (p : ℝ) ^ 2 ≤ |K| / w := by
          have := sum_PS_inv_sq_le hw1 Y
          have e : ∑ p ∈ PS w Y, |K| / (p : ℝ) ^ 2 = |K| * ∑ p ∈ PS w Y, 1 / (p : ℝ) ^ 2 := by
            rw [mul_sum]; refine sum_congr rfl fun p _ => by ring
          rw [e]
          calc |K| * ∑ p ∈ PS w Y, 1 / (p : ℝ) ^ 2 ≤ |K| * (1 / w) := by
                gcongr
            _ = |K| / w := by ring
        have a2 : ∑ p ∈ PS w Y, (if p ∈ E then 2 / (p : ℝ) else 0) ≤
            2 * ∑ p ∈ E, (1 : ℝ) / p := by
          rw [← sum_filter, mul_sum]
          calc ∑ p ∈ PS w Y with p ∈ E, 2 / (p : ℝ) ≤ ∑ p ∈ E, 2 / (p : ℝ) :=
                sum_le_sum_of_subset_of_nonneg (fun p hp => (mem_filter.mp hp).2)
                  fun _ _ _ => by positivity
            _ = ∑ p ∈ E, 2 * (1 / (p : ℝ)) := sum_congr rfl fun p _ => by ring
        linarith
      have : 8 ^ k * ∑ p ∈ PS w Y, dlt K E p ≤
          8 ^ k * (|K| / w + 2 * ∑ p ∈ E, (1 : ℝ) / p) := by gcongr
      linarith [Real.exp_le_exp.mpr this]
  have hGm := norm_mul_sub_one_le hA hB
  rw [← hG] at hGm
  refine ⟨hGm, ?_⟩
  have : ‖Gf ω w Y L x‖ ≤ ‖(1 : ℂ)‖ + ‖Gf ω w Y L x - 1‖ := by
    calc ‖Gf ω w Y L x‖ = ‖1 + (Gf ω w Y L x - 1)‖ := by ring_nf
      _ ≤ _ := norm_add_le _ _
  rw [norm_one] at this; linarith

end H4P.HL.E.R8c
