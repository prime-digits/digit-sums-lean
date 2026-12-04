import DigitSums.D8TheoremRpoly8

/-!
# D8 §4: Theorem R^poly — the Siegel term `I₂` (work package D8-R8)

Paper: `notes/round4-2026-11-25/papers-staging/D8-central-without-note/central_without_the_note.tex`
(Section `sec:few`, proof of Theorem `thm:wg14-poly`, paragraph "Small frequencies, from `Λ̃_W` to
`M`", the part "For `I₂` …").

The paper factors `χ̃ = χ₂ χ_o` and expands `χ_o` by a Gauss sum of odd conductor. Here the
character is expanded at its full conductor `q` (`char_expand`: the discrete Fourier inversion on
`ZMod q` with Mathlib's `IsPrimitive.fourierTransform_eq_inv_mul_gaussSum`; only primitive-unit
frequencies `j/q` occur, with `Σ_j |c_j| ≤ q`), and the power of `2` in `q` is absorbed in the
good-position count: with `q = 2^e q_o`, every frequency `θ = j/q + b/d` has `2^e θ = c/(d q_o)` with
`d q_o` odd and `d q_o ∤ c` as soon as `q_o ≥ 2` (`dec_odd_gen`). No bound `|τ(χ)| = √q` is needed
(the trivial `|τ| ≤ q` costs only a factor `√w`).

Status: Lean-checked (kernel); statement fidelity not yet refereed.
-/

set_option autoImplicit false

namespace DigitSums.D8TheoremRpoly9

open Finset Real DigitSums
open scoped ZMod

/-! ## Part 1: the character at its full conductor -/

/-- The Fourier coefficients `c_j = τ(χ) χ⁻¹(-j) / q`. -/
noncomputable def cf {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (j : ZMod q) : ℂ :=
  (q : ℂ)⁻¹ * (χ⁻¹ (-j) * gaussSum χ ZMod.stdAddChar)

lemma ee_eq_exp (x : ℝ) : ee x = Complex.exp (2 * Real.pi * Complex.I * x) := rfl

/-- **The character expanded at its conductor**: for primitive `χ` mod `q`,
`χ(m) = Σ_{j mod q} c_j e(j m / q)`. -/
theorem char_expand {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (m : ℕ) :
    χ (m : ZMod q) = ∑ j : ZMod q, cf χ j * ee ((j.val : ℝ) * m / q) := by
  have h := congrFun (ZMod.dft.symm_apply_apply (χ : ZMod q → ℂ)) (m : ZMod q)
  rw [ZMod.invDFT_apply] at h
  rw [← h, smul_eq_mul, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [hχ.fourierTransform_eq_inv_mul_gaussSum, smul_eq_mul]
  have hj : j * (m : ZMod q) = ((j.val * m : ℕ) : ZMod q) := by
    push_cast; rw [ZMod.natCast_zmod_val]
  rw [hj, ZMod.stdAddChar_apply, ZMod.toCircle_natCast, ee_eq_exp]
  unfold cf
  push_cast
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (((j.val : ℂ) * m) / q) =
    2 * Real.pi * Complex.I * ((j.val : ℂ) * m / q) by ring]
  ring_nf

lemma norm_gaussSum_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    ‖gaussSum χ ZMod.stdAddChar‖ ≤ q := by
  unfold gaussSum
  refine (norm_sum_le _ _).trans ?_
  calc ∑ a : ZMod q, ‖χ a * ZMod.stdAddChar a‖ ≤ ∑ _a : ZMod q, (1 : ℝ) := by
        refine sum_le_sum fun a _ => ?_
        rw [norm_mul, ZMod.stdAddChar_apply, Circle.norm_coe, mul_one]
        exact DirichletCharacter.norm_le_one χ a
    _ = q := by simp [ZMod.card]

lemma norm_cf_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (j : ZMod q) : ‖cf χ j‖ ≤ 1 := by
  unfold cf
  have hq : (0 : ℝ) < q := by exact_mod_cast (NeZero.pos q)
  rw [norm_mul, norm_mul, norm_inv, Complex.norm_natCast]
  have h1 := DirichletCharacter.norm_le_one χ⁻¹ (-j)
  have h2 := norm_gaussSum_le χ
  rw [inv_mul_le_iff₀ hq, mul_one]
  calc ‖χ⁻¹ (-j)‖ * ‖gaussSum χ ZMod.stdAddChar‖ ≤ 1 * q :=
        mul_le_mul h1 h2 (norm_nonneg _) (by norm_num)
    _ = q := one_mul _

/-- Only unit frequencies occur: `c_j ≠ 0 ⇒ (j, q) = 1`. -/
lemma coprime_of_cf_ne {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {j : ZMod q}
    (h : cf χ j ≠ 0) : Nat.Coprime j.val q := by
  by_contra hc
  apply h
  have hnu : ¬ IsUnit (-j) := by
    rw [IsUnit.neg_iff, ← ZMod.natCast_zmod_val j, ZMod.isUnit_iff_coprime]; exact hc
  unfold cf
  rw [MulChar.map_nonunit _ hnu]; simp

/-! ## Part 2: Lemma `lem:wg14-dec` for a frequency with a power of `2` in its denominator -/

open DigitSums.D8TheoremRpoly8 (dec_odd card_good_ge cos_good_le three_quarters_le_cos
  cos_pi_div_five_le_one Tb_mono)
open DigitSums.D8TheoremRpoly7 (lam)

/-- **Lemma `lem:wg14-dec`, general form**: if `θ 2^e = c/D` with `D` odd, `D ∤ c`, `D ≤ 2^B`,
then for `t ≤ n < 2^L`, `‖2α‖ ≤ 1/20`, `k* ≥ 1`:
`|Σ_{m<t odd} e(θm) e(αD(m))| ≤ 2^{k*} + 2L 2^L 2^T cos(π/5)^{⌊(k*-1-e)/B⌋ - T}`. -/
theorem dec_odd_gen {n L t : ℕ} (hn : n < 2 ^ L) (ht : t ≤ n) (θ : ℝ) (e : ℕ) {c : ℤ} {D : ℕ}
    (hD : Odd D) (hc : ¬ (D : ℤ) ∣ c) (hθ : θ * 2 ^ e = (c : ℝ) / D) {B : ℕ} (hB : D ≤ 2 ^ B)
    {α : ℝ} (hα : dnorm (2 * α) ≤ 1 / 20) {kstar : ℕ} (hks : 1 ≤ kstar) :
    ‖∑ m ∈ (range t).filter (fun m => m % 2 = 1),
        ee (θ * m) * ee (α * D8TheoremRpoly4.Dr n m)‖ ≤
      2 ^ kstar + 2 * L * 2 ^ L * 2 ^ DigitSums.D8TheoremRpoly7.Tb n L *
        Real.cos (Real.pi / 5) ^ ((kstar - 1 - e) / B - DigitSums.D8TheoremRpoly7.Tb n L) := by
  set ρ := Real.cos (Real.pi / 5) with hρ
  set T := DigitSums.D8TheoremRpoly7.Tb n L
  have hρ34 : 3 / 4 ≤ ρ := three_quarters_le_cos
  have hρ1 : ρ ≤ 1 := cos_pi_div_five_le_one
  have hρ0 : 0 ≤ ρ := by linarith
  refine (dec_odd hn ht θ α hks).trans ?_
  gcongr
  have hterm : ∀ k ∈ (range L).filter (fun k => kstar ≤ k),
      2 * ∏ j ∈ range k, lam n 1 1 θ α j ≤ 2 * 2 ^ L * 2 ^ T * ρ ^ ((kstar - 1 - e) / B - T) := by
    intro k hk
    rw [mem_filter, mem_range] at hk
    set m := (k - 1 - e) / B
    set G0 := (Ico 1 (1 + B * m)).filter (fun j => 1 / 4 ≤ dnorm ((c : ℝ) / D * 2 ^ j))
    set G := G0.image (· + e)
    have hBm : B * m ≤ k - 1 - e := Nat.mul_div_le (k - 1 - e) B
    have hG : ∀ j ∈ G, 1 ≤ j ∧ j < k ∧ |Real.cos (Real.pi * (θ * 2 ^ j + 2 * α))| ≤ ρ := by
      intro j hj
      obtain ⟨i, hi, rfl⟩ := mem_image.1 hj
      rw [mem_filter, mem_Ico] at hi
      refine ⟨by omega, by omega, cos_good_le ?_ hα⟩
      rw [pow_add, show θ * (2 ^ i * 2 ^ e) = θ * 2 ^ e * 2 ^ i by ring, hθ]
      exact hi.2
    have hcard : m ≤ G.card := by
      rw [card_image_of_injective _ (add_left_injective e)]
      exact card_good_ge hD hc hB 1 m
    have hp := DigitSums.D8TheoremRpoly7.prod_lam_le n 1 1 θ α k hρ34 hρ1 G hG
    have hTk : DigitSums.D8TheoremRpoly7.Tb n k ≤ T := Tb_mono n hk.1.le
    have hm : (kstar - 1 - e) / B ≤ m := Nat.div_le_div_right (by omega)
    have h1 : (2 : ℝ) ^ k ≤ 2 ^ L := pow_le_pow_right₀ (by norm_num) hk.1.le
    have h2 : (2 : ℝ) ^ DigitSums.D8TheoremRpoly7.Tb n k ≤ 2 ^ T :=
      pow_le_pow_right₀ (by norm_num) hTk
    have h3 : ρ ^ (G.card - DigitSums.D8TheoremRpoly7.Tb n k) ≤ ρ ^ ((kstar - 1 - e) / B - T) :=
      pow_le_pow_of_le_one hρ0 hρ1 (by omega)
    calc 2 * ∏ j ∈ range k, lam n 1 1 θ α j
        ≤ 2 * (2 ^ k * 2 ^ DigitSums.D8TheoremRpoly7.Tb n k *
            ρ ^ (G.card - DigitSums.D8TheoremRpoly7.Tb n k)) := by linarith
      _ ≤ 2 * (2 ^ L * 2 ^ T * ρ ^ ((kstar - 1 - e) / B - T)) := by gcongr
      _ = _ := by ring
  refine (sum_le_sum hterm).trans ?_
  rw [sum_const, nsmul_eq_mul]
  have hc' : (((range L).filter (fun k => kstar ≤ k)).card : ℝ) ≤ L := by
    exact_mod_cast (card_filter_le _ _).trans (card_range L).le
  have : 0 ≤ 2 * 2 ^ L * 2 ^ T * ρ ^ ((kstar - 1 - e) / B - T) := by positivity
  nlinarith

/-! ## Part 3: the twisted Siegel sums -/

/-- The bound of `dec_odd_gen`. -/
noncomputable def DeltaGen (n L kstar B e : ℕ) : ℝ :=
  2 ^ kstar + 2 * L * 2 ^ L * 2 ^ DigitSums.D8TheoremRpoly7.Tb n L *
    Real.cos (Real.pi / 5) ^ ((kstar - 1 - e) / B - DigitSums.D8TheoremRpoly7.Tb n L)

lemma DeltaGen_nonneg (n L kstar B e : ℕ) : 0 ≤ DeltaGen n L kstar B e := by
  unfold DeltaGen
  have : 0 ≤ Real.cos (Real.pi / 5) := by linarith [three_quarters_le_cos]
  positivity

/-- **The twisted Siegel sum** (proof of `thm:wg14-poly`, "If `(d, q_o) > 1` then `χ̃(m) = 0` for
`d ∣ m`. If `(d, q_o) = 1`, expand … every frequency is non-zero modulo `1`, so Lemma `lem:wg14-dec`
… gives `|Σ_{m<t odd, d∣m} χ̃(m) E(m)| ≤ 4√q_o Δ*`"): for a primitive `χ` mod `q = 2^e q_o` with
`q_o` odd, `q_o ≥ 2`, `d` odd, `d q_o ≤ 2^B`, `t ≤ n < 2^L`, `‖2α‖ ≤ 1/20`, `k* ≥ 1`:
`|Σ_{m<t odd, d∣m} χ(m) e(αD(m))| ≤ q Δ`. -/
theorem siegel_twisted {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    {e qo : ℕ} (hq : q = 2 ^ e * qo) (hqo : Odd qo) (hqo2 : 2 ≤ qo) {d : ℕ} (hd : Odd d)
    {B : ℕ} (hB : d * qo ≤ 2 ^ B) {n L t : ℕ} (hn : n < 2 ^ L) (ht : t ≤ n) {α : ℝ}
    (hα : dnorm (2 * α) ≤ 1 / 20) {kstar : ℕ} (hks : 1 ≤ kstar) :
    ‖∑ m ∈ (range t).filter (fun m => m % 2 = 1),
        (if d ∣ m then χ (m : ZMod q) * ee (α * D8TheoremRpoly4.Dr n m) else 0)‖ ≤
      q * DeltaGen n L kstar B e := by
  have hΔ := DeltaGen_nonneg n L kstar B e
  have hq0 : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  by_cases hcop : Nat.Coprime d qo
  swap
  · -- `χ(m) = 0` when `d ∣ m`
    have hz : ∀ m, (if d ∣ m then χ (m : ZMod q) * ee (α * D8TheoremRpoly4.Dr n m) else 0) = 0 := by
      intro m
      split_ifs with hdm
      · have hnu : ¬ IsUnit (m : ZMod q) := by
          rw [ZMod.isUnit_iff_coprime]
          intro hmq
          apply hcop
          have h1 : Nat.Coprime d q := Nat.Coprime.coprime_dvd_left hdm hmq
          exact Nat.Coprime.coprime_dvd_right (by rw [hq]; exact dvd_mul_left _ _) h1
        rw [MulChar.map_nonunit _ hnu, zero_mul]
      · rfl
    simp only [hz, sum_const_zero, norm_zero]; positivity
  have hd1 : 1 ≤ d := hd.pos
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd1
  have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  set S := (range t).filter (fun m => m % 2 = 1)
  set E : ℕ → ℂ := fun m => ee (α * D8TheoremRpoly4.Dr n m)
  -- the inner twisted sums
  set Tw : ℕ → ZMod q → ℂ := fun b j =>
    ∑ m ∈ S, ee (((b : ℝ) / d + (j.val : ℝ) / q) * m) * E m with hTw
  have hexp : ∑ m ∈ S, (if d ∣ m then χ (m : ZMod q) * E m else 0) =
      (1 / (d : ℂ)) * ∑ b ∈ range d, ∑ j : ZMod q, cf χ j * Tw b j := by
    have h1 : ∀ m, (if d ∣ m then χ (m : ZMod q) * E m else 0) =
        (1 / (d : ℂ)) * ∑ b ∈ range d, ∑ j : ZMod q,
          cf χ j * (ee (((b : ℝ) / d + (j.val : ℝ) / q) * m) * E m) := by
      intro m
      have hb := DigitSums.D8TheoremRpoly5.sum_ee_bm hd1 m
      have : (if d ∣ m then χ (m : ZMod q) * E m else 0) =
          (1 / (d : ℂ)) * ((∑ b ∈ range d, ee ((b : ℝ) * m / d)) * (χ (m : ZMod q) * E m)) := by
        rw [hb]; split_ifs <;> field_simp <;> simp
      rw [this, char_expand χ hχ m, sum_mul]
      congr 1
      refine sum_congr rfl fun b _ => ?_
      rw [sum_mul, mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [show ((b : ℝ) / d + (j.val : ℝ) / q) * m = (b : ℝ) * m / d + (j.val : ℝ) * m / q by ring,
        ee_add]
      ring
    rw [sum_congr rfl fun m _ => h1 m, ← mul_sum]
    congr 1
    rw [sum_comm]
    refine sum_congr rfl fun b _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [hTw, mul_sum]
  -- each twisted sum is bounded by `Δ` (when the coefficient is non-zero)
  have hTwb : ∀ b ∈ range d, ∀ j : ZMod q, ‖cf χ j * Tw b j‖ ≤ DeltaGen n L kstar B e := by
    intro b _ j
    by_cases hcj : cf χ j = 0
    · rw [hcj, zero_mul, norm_zero]; exact hΔ
    have hvq := coprime_of_cf_ne χ hcj
    set v := j.val
    have hDo : Odd (d * qo) := hd.mul hqo
    have hθ : ((b : ℝ) / d + (v : ℝ) / q) * 2 ^ e =
        (((b * 2 ^ e * qo + v * d : ℕ) : ℤ) : ℝ) / ((d * qo : ℕ) : ℝ) := by
      rw [hq]; push_cast
      have hqoR : (0 : ℝ) < qo := by exact_mod_cast (show 0 < qo by omega)
      field_simp
    have hndvd : ¬ ((d * qo : ℕ) : ℤ) ∣ ((b * 2 ^ e * qo + v * d : ℕ) : ℤ) := by
      rw [Int.natCast_dvd_natCast]
      intro h
      have h1 : qo ∣ b * 2 ^ e * qo + v * d := dvd_trans (dvd_mul_left qo d) h
      have h2 : qo ∣ v * d := (Nat.dvd_add_right (dvd_mul_left qo _)).1 h1
      have hvqo : Nat.Coprime v qo :=
        Nat.Coprime.coprime_dvd_right (by rw [hq]; exact dvd_mul_left _ _) hvq
      have h3 : qo ∣ d := (Nat.Coprime.symm hvqo).dvd_of_dvd_mul_left h2
      have h4 : qo ∣ 1 := by
        have := Nat.Coprime.gcd_eq_one hcop
        rw [← this]; exact Nat.dvd_gcd h3 dvd_rfl
      have := Nat.le_of_dvd one_pos h4; omega
    have hdec := dec_odd_gen hn ht _ e hDo hndvd hθ hB hα hks
    rw [norm_mul]
    have := norm_cf_le χ j
    calc ‖cf χ j‖ * ‖Tw b j‖ ≤ 1 * DeltaGen n L kstar B e :=
          mul_le_mul this hdec (norm_nonneg _) (by norm_num)
      _ = _ := one_mul _
  rw [hexp, norm_mul]
  have hsum : ‖∑ b ∈ range d, ∑ j : ZMod q, cf χ j * Tw b j‖ ≤ d * (q * DeltaGen n L kstar B e) := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ b ∈ range d, ‖∑ j : ZMod q, cf χ j * Tw b j‖
        ≤ ∑ _b ∈ range d, (q * DeltaGen n L kstar B e) := by
          refine sum_le_sum fun b hb => (norm_sum_le _ _).trans ?_
          calc ∑ j : ZMod q, ‖cf χ j * Tw b j‖ ≤ ∑ _j : ZMod q, DeltaGen n L kstar B e :=
                sum_le_sum fun j _ => hTwb b hb j
            _ = q * DeltaGen n L kstar B e := by simp [ZMod.card]
      _ = d * (q * DeltaGen n L kstar B e) := by simp
  rw [norm_div, norm_one, Complex.norm_natCast]
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hdR]
  linarith

/-! ## Part 4: the partial sums `A(t)` of the Siegel term -/

/-- **The sieve for `A(t)`** (proof of `thm:wg14-poly`, "`A(t) = Σ_{m<t odd} 1_{(m,W')=1} χ̃(m) E(m)`"):
with FL (`w ≥ 2`, `s ≥ 10`), a primitive `χ` mod `q = 2^e q_o` (`q_o` odd, `≥ 2`), `w^s q_o ≤ 2^B`,
`t ≤ n < 2^L`, `‖2α‖ ≤ 1/20`, `k* ≥ 1`:
`|A(t)| ≤ t C₇ e^{-s} |V| + 2 w^s + w^s q Δ`. -/
theorem A_bound {C₇ : ℝ} (hFL : D8TheoremRpoly.FLK C₇) (hC₇ : 0 ≤ C₇) {w : ℝ} (hw : 2 ≤ w)
    {s : ℝ} (hs : 10 ≤ s) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    {e qo : ℕ} (hq : q = 2 ^ e * qo) (hqo : Odd qo) (hqo2 : 2 ≤ qo) {B : ℕ}
    (hB : w ^ s * qo ≤ 2 ^ B) {n L t : ℕ} (hn : n < 2 ^ L) (ht : t ≤ n) {α : ℝ}
    (hα : dnorm (2 * α) ≤ 1 / 20) {kstar : ℕ} (hks : 1 ≤ kstar) :
    ‖∑ m ∈ (range t).filter (fun m => m % 2 = 1),
        (if Nat.Coprime m (D8TheoremRpoly.Podd w) then (1 : ℂ) else 0) *
          (χ (m : ZMod q) * ee (α * D8TheoremRpoly4.Dr n m))‖ ≤
      t * (C₇ * Real.exp (-s) * |D8TheoremRpoly.Vodd w|) + 2 * w ^ s +
        w ^ s * (q * DeltaGen n L kstar B e) := by
  obtain ⟨lp, lm, hsp, hsm, hbp, hbm, hconv, ⟨θp, hθp, hp⟩, ⟨θm, hθm, hm⟩⟩ := hFL w hw s hs
  set P := D8TheoremRpoly.Podd w
  have hP : Odd P := DigitSums.D8TheoremRpoly5.odd_Podd w
  have hP0 : P ≠ 0 := by rintro h; rw [h] at hP; exact absurd hP (by decide)
  set S := (range t).filter (fun m => m % 2 = 1)
  set f : ℕ → ℂ := fun m => χ (m : ZMod q) * ee (α * D8TheoremRpoly4.Dr n m) with hf
  have hf1 : ∀ m, ‖f m‖ ≤ 1 := fun m => by
    simp only [hf]; rw [norm_mul, norm_ee, mul_one]; exact DirichletCharacter.norm_le_one χ _
  have hsv := DigitSums.D8TheoremRpoly5.sieve_error_le hP lp lm hconv t f hf1
  have hD : 0 ≤ w ^ s := Real.rpow_nonneg (by linarith) s
  have hΔ := DeltaGen_nonneg n L kstar B e
  -- the convolution part
  have hconvsum : ∑ m ∈ S, ((D8TheoremRpoly.convOne lp (Nat.gcd m P) : ℝ) : ℂ) * f m =
      ∑ d ∈ P.divisors, ((lp d : ℝ) : ℂ) * ∑ m ∈ S, (if d ∣ m then f m else 0) := by
    have : ∀ m, ((D8TheoremRpoly.convOne lp (Nat.gcd m P) : ℝ) : ℂ) * f m =
        ∑ d ∈ P.divisors, ((lp d : ℝ) : ℂ) * (if d ∣ m then f m else 0) := by
      intro m
      unfold D8TheoremRpoly.convOne
      rw [DigitSums.D8TheoremRpoly5.gcd_divisors hP0, sum_filter, Complex.ofReal_sum, sum_mul]
      refine sum_congr rfl fun d _ => ?_
      split_ifs <;> simp
    simp_rw [this]; rw [sum_comm]; simp_rw [mul_sum]
  have hmainb : ‖∑ d ∈ P.divisors, ((lp d : ℝ) : ℂ) * ∑ m ∈ S, (if d ∣ m then f m else 0)‖ ≤
      w ^ s * (q * DeltaGen n L kstar B e) := by
    refine (norm_sum_le _ _).trans ?_
    have hper : ∀ d ∈ P.divisors, ‖((lp d : ℝ) : ℂ) * ∑ m ∈ S, (if d ∣ m then f m else 0)‖ ≤
        |lp d| * (q * DeltaGen n L kstar B e) := by
      intro d hd
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      by_cases hl : lp d = 0
      · rw [hl]; simp
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have hdo : Odd d := Odd.of_dvd_nat hP (Nat.dvd_of_mem_divisors hd)
      have hdB : d * qo ≤ 2 ^ B := by
        have h1 : (d : ℝ) ≤ w ^ s := (hsp d hl).2
        have : ((d * qo : ℕ) : ℝ) ≤ 2 ^ B := by
          push_cast
          calc (d : ℝ) * qo ≤ w ^ s * qo := mul_le_mul_of_nonneg_right h1 (by positivity)
            _ ≤ 2 ^ B := hB
        exact_mod_cast this
      exact siegel_twisted χ hχ hq hqo hqo2 hdo hdB hn ht hα hks
    refine (sum_le_sum hper).trans ?_
    rw [← sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    simpa using DigitSums.D8TheoremRpoly5.sum_supp_le (P := P) (w ^ s) hD lp (c := 1)
      (by norm_num) (fun d hd => (hsp d hd).2) hbp
  -- the sieve part
  have hdiff : ∑ d ∈ P.divisors, (lp d - lm d) / d =
      (θp - θm) * C₇ * Real.exp (-s) * D8TheoremRpoly.Vodd w := by
    rw [show (fun d : ℕ => (lp d - lm d) / d) = fun d => lp d / d - lm d / d by
      funext d; ring, sum_sub_distrib, hp, hm]; ring
  have h1 : t / 2 * |∑ d ∈ P.divisors, (lp d - lm d) / d| ≤
      t * (C₇ * Real.exp (-s) * |D8TheoremRpoly.Vodd w|) := by
    rw [hdiff, abs_mul, abs_mul, abs_mul, abs_of_nonneg hC₇, abs_of_pos (Real.exp_pos _)]
    have : |θp - θm| ≤ 2 := (abs_sub _ _).trans (by linarith)
    have hX : 0 ≤ C₇ * Real.exp (-s) * |D8TheoremRpoly.Vodd w| := by positivity
    calc (t : ℝ) / 2 * (|θp - θm| * C₇ * Real.exp (-s) * |D8TheoremRpoly.Vodd w|)
        = t / 2 * |θp - θm| * (C₇ * Real.exp (-s) * |D8TheoremRpoly.Vodd w|) := by ring
      _ ≤ t / 2 * 2 * (C₇ * Real.exp (-s) * |D8TheoremRpoly.Vodd w|) := by gcongr
      _ = _ := by ring
  have h2 : ∑ d ∈ P.divisors, |lp d - lm d| ≤ 2 * w ^ s := by
    refine DigitSums.D8TheoremRpoly5.sum_supp_le (w ^ s) hD (fun d => lp d - lm d) (by norm_num)
      (fun d hd => ?_) (fun d => ?_)
    · by_cases h : lp d = 0
      · have : lm d ≠ 0 := by intro h'; apply hd; simp [h, h']
        exact (hsm d this).2
      · exact (hsp d h).2
    · exact (abs_sub _ _).trans (by linarith [hbp d, hbm d])
  have hsplit : ∑ m ∈ S, (if Nat.Coprime m P then (1 : ℂ) else 0) * f m =
      ∑ m ∈ S, ((((if Nat.Coprime m P then 1 else 0 : ℝ) -
          D8TheoremRpoly.convOne lp (Nat.gcd m P) : ℝ) : ℂ) * f m) +
        ∑ m ∈ S, ((D8TheoremRpoly.convOne lp (Nat.gcd m P) : ℝ) : ℂ) * f m := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun m _ => ?_
    split_ifs <;> push_cast <;> ring
  show ‖∑ m ∈ S, (if Nat.Coprime m P then (1 : ℂ) else 0) * f m‖ ≤ _
  rw [hsplit, hconvsum]
  refine (norm_add_le _ _).trans ?_
  linarith

/-! ## Part 5: partial summation and `I₂` -/

/-- **Partial summation** with a non-negative non-increasing weight:
`|Σ_{i<n} a_i f_i| ≤ f_0 max_{k ≤ n} |Σ_{i<k} a_i|`. (The paper uses
`(1-β̃)∫_1^∞ t^{β̃-2} dt = 1`; for `f(m) = m^{β̃-1}` the discrete form suffices.) -/
theorem abel_le (a : ℕ → ℂ) (f : ℕ → ℝ) (n : ℕ) (hf0 : ∀ i, 0 ≤ f i)
    (hanti : ∀ i, f (i + 1) ≤ f i) {M : ℝ} (hM : ∀ k ≤ n, ‖∑ i ∈ range k, a i‖ ≤ M) :
    ‖∑ i ∈ range n, (f i : ℂ) * a i‖ ≤ f 0 * M := by
  have hM0 : 0 ≤ M := by have := hM 0 (Nat.zero_le _); simpa using this
  have hby := Finset.sum_range_by_parts (fun i => ((f i : ℝ) : ℂ)) a n
  simp only [smul_eq_mul] at hby
  rw [hby]
  refine (norm_sub_le _ _).trans ?_
  have h1 : ‖((f (n - 1) : ℝ) : ℂ) * ∑ i ∈ range n, a i‖ ≤ f (n - 1) * M := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hf0 _)]
    exact mul_le_mul_of_nonneg_left (hM n le_rfl) (hf0 _)
  have h2 : ‖∑ i ∈ range (n - 1), (((f (i + 1) : ℝ) : ℂ) - ((f i : ℝ) : ℂ)) *
      ∑ j ∈ range (i + 1), a j‖ ≤ ∑ i ∈ range (n - 1), (f i - f (i + 1)) * M := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
    rw [norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonpos (by linarith [hanti i]), neg_sub]
    exact mul_le_mul_of_nonneg_left (hM (i + 1) (by simp at hi; omega)) (by linarith [hanti i])
  rw [← sum_mul, Finset.sum_range_sub'] at h2
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; simpa using mul_nonneg (hf0 0) hM0
  · have : f (n - 1 - 1 + 1) = f (n - 1) ∨ n = 1 := by
      rcases Nat.lt_or_ge 1 n with h | h
      · left; congr 1; omega
      · right; omega
    have e : (n - 1) = (n - 1 - 1) + 1 ∨ n = 1 := by omega
    rcases Nat.lt_or_ge 1 n with h | h
    · -- `n ≥ 2`
      nlinarith [h1, h2]
    · have hn1 : n = 1 := by omega
      subst hn1
      simp only [Nat.sub_self, range_zero, sum_empty, norm_zero, add_zero] at h1 ⊢
      linarith

/-- `f(i) = max(i,1)^{β-1}`: the weight of `I₂`. -/
noncomputable def fβ (β : ℝ) (i : ℕ) : ℝ := ((max i 1 : ℕ) : ℝ) ^ (β - 1)

lemma fβ_nonneg (β : ℝ) (i : ℕ) : 0 ≤ fβ β i := Real.rpow_nonneg (by positivity) _

lemma fβ_anti {β : ℝ} (hβ : β ≤ 1) (i : ℕ) : fβ β (i + 1) ≤ fβ β i := by
  unfold fβ
  refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by linarith)
  exact_mod_cast (by omega : max i 1 ≤ max (i + 1) 1)

lemma fβ_zero (β : ℝ) : fβ β 0 = 1 := by unfold fβ; simp

/-- **The Siegel term** (D8 §4, proof of `thm:wg14-poly`: "For `I₂` (absent if there is no Siegel
zero of level `w`), partial summation gives `|I₂| ≤ 4V' max_{t≤n} |A(t)|` …"): with the hypotheses
of `A_bound` and `β ≤ 1`,
`|I₂'| = |Σ_{m<n odd} 1_{(m,W')=1} χ(m) m^{β-1} E(m)| ≤ n C₇e^{-s}|V| + 2w^s + w^s q Δ`. -/
theorem I2_bound {C₇ : ℝ} (hFL : D8TheoremRpoly.FLK C₇) (hC₇ : 0 ≤ C₇) {w : ℝ} (hw : 2 ≤ w)
    {s : ℝ} (hs : 10 ≤ s) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    {e qo : ℕ} (hq : q = 2 ^ e * qo) (hqo : Odd qo) (hqo2 : 2 ≤ qo) {B : ℕ}
    (hB : w ^ s * qo ≤ 2 ^ B) {n L : ℕ} (hn : n < 2 ^ L) {α β : ℝ} (hβ : β ≤ 1)
    (hα : dnorm (2 * α) ≤ 1 / 20) {kstar : ℕ} (hks : 1 ≤ kstar) :
    ‖D8TheoremRpoly6.I2 n w q χ β α‖ ≤
      n * (C₇ * Real.exp (-s) * |D8TheoremRpoly.Vodd w|) + 2 * w ^ s +
        w ^ s * (q * DeltaGen n L kstar B e) := by
  set a : ℕ → ℂ := fun m => if m % 2 = 1 then
    (if Nat.Coprime m (D8TheoremRpoly.Podd w) then (1 : ℂ) else 0) *
      (χ (m : ZMod q) * ee (α * D8TheoremRpoly4.Dr n m)) else 0 with ha
  have hI2 : D8TheoremRpoly6.I2 n w q χ β α = ∑ i ∈ range n, ((fβ β i : ℝ) : ℂ) * a i := by
    unfold D8TheoremRpoly6.I2
    rw [sum_filter]
    refine sum_congr rfl fun m _ => ?_
    simp only [ha]
    split_ifs with h1 h2
    · have : max m 1 = m := by omega
      unfold fβ; rw [this]; ring
    · simp
    · simp
  rw [hI2]
  have hpart : ∀ k ≤ n, ‖∑ i ∈ range k, a i‖ ≤
      n * (C₇ * Real.exp (-s) * |D8TheoremRpoly.Vodd w|) + 2 * w ^ s +
        w ^ s * (q * DeltaGen n L kstar B e) := by
    intro k hk
    have h := A_bound hFL hC₇ hw hs χ hχ hq hqo hqo2 hB hn hk hα hks
    have e1 : ∑ i ∈ range k, a i = ∑ m ∈ (range k).filter (fun m => m % 2 = 1),
        (if Nat.Coprime m (D8TheoremRpoly.Podd w) then (1 : ℂ) else 0) *
          (χ (m : ZMod q) * ee (α * D8TheoremRpoly4.Dr n m)) := by
      rw [sum_filter]
    rw [e1]
    refine h.trans ?_
    have : (k : ℝ) ≤ n := by exact_mod_cast hk
    have : 0 ≤ C₇ * Real.exp (-s) * |D8TheoremRpoly.Vodd w| := by positivity
    nlinarith
  have := abel_le a (fβ β) n (fβ_nonneg β) (fβ_anti hβ) hpart
  rwa [fβ_zero, one_mul] at this

end DigitSums.D8TheoremRpoly9

#print axioms DigitSums.D8TheoremRpoly9.char_expand
#print axioms DigitSums.D8TheoremRpoly9.dec_odd_gen
#print axioms DigitSums.D8TheoremRpoly9.siegel_twisted
#print axioms DigitSums.D8TheoremRpoly9.A_bound
#print axioms DigitSums.D8TheoremRpoly9.abel_le
#print axioms DigitSums.D8TheoremRpoly9.I2_bound
