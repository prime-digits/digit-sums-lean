import Mathlib

/-!
# D13 Shifted-Correlation Parseval, L¹-C Bound, and General D-Divisor Bound

Self-contained formalization of the finite Fourier / Parseval identities and bounds on `ZMod B`
from D13 (`multibase_level_bv_and_chen.tex`), valid for all integer moduli `B ≥ 1` (prime or
composite) and all unimodular functions `ψ : ZMod B → ℂ`.

Paper label mapping:
- `lem_allbase_phi_parseval_b`, `lem_allbase_phi_parseval_x`, `lem_allbase_phi_parseval_bound`:
  `lem:allbase_psi_hat` (`eq:phi_parseval`)
- `lem_allbase_char_sq_bound`: `lem:allbase_psi_hat` elementary character bound `|φ(x)|² ≤ 1 - (2/g²)(1 - cos(2πx))`
- `lem_shifted_parseval_exact`: `lem:shifted_parseval` (`eq:exact_c_parseval`)
- `lem_shifted_parseval_D_bound`: `lem:shifted_parseval` (`eq:general_D_bound`)
- `lem_l1_c_bound`: `lem:l1_c_bound` (`∑_{t mod B} |C(t + d, t; s)| ≤ 1`)
-/

namespace DigitSums.D13Parseval

open scoped BigOperators Classical

/-- Complex additive character `e(x) = exp(2π i x)`. -/
noncomputable def e (x : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * x)

lemma norm_e (x : ℝ) : ‖e x‖ = 1 := by
  unfold e
  have h : (2 * Real.pi * Complex.I * (x : ℂ)) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

lemma e_add (x y : ℝ) : e (x + y) = e x * e y := by
  unfold e
  rw [← Complex.exp_add]
  congr 1; push_cast; ring

lemma e_neg (x : ℝ) : e (-x) = star (e x) := by
  unfold e
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp [Complex.conj_ofReal, map_ofNat]

lemma e_int (n : ℤ) : e (n : ℝ) = 1 := by
  unfold e
  have h : 2 * Real.pi * Complex.I * ((n : ℝ) : ℂ) = (n : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

/-- Additive character on `ZMod B`: `eZMod B a = e(a.val / B)`. -/
noncomputable def eZMod {B : ℕ} (a : ZMod B) : ℂ :=
  e ((a.val : ℝ) / B)

lemma norm_eZMod {B : ℕ} (a : ZMod B) : ‖eZMod a‖ = 1 := norm_e _

lemma eZMod_zero {B : ℕ} : eZMod (0 : ZMod B) = 1 := by
  simp [eZMod, e]

lemma eZMod_add {B : ℕ} (hB : 0 < B) (a b : ZMod B) :
    eZMod (a + b) = eZMod a * eZMod b := by
  haveI : NeZero B := ⟨hB.ne'⟩
  unfold eZMod
  set k : ℕ := (a.val + b.val) / B
  have hval : ((a + b).val : ℤ) = (a.val : ℤ) + (b.val : ℤ) - (B : ℤ) * (k : ℤ) := by
    rw [ZMod.val_add]
    have hdiv : B * k + (a.val + b.val) % B = a.val + b.val := Nat.div_add_mod (a.val + b.val) B
    omega
  have hBne : (B : ℝ) ≠ 0 := by positivity
  have hreal : (((a + b).val : ℝ) / B) = (a.val : ℝ) / B + (b.val : ℝ) / B + ((- (k : ℤ) : ℤ) : ℝ) := by
    have h1 : (((a + b).val : ℝ)) = (a.val : ℝ) + (b.val : ℝ) - (B : ℝ) * (k : ℝ) := by
      exact_mod_cast hval
    rw [h1, Int.cast_neg, Int.cast_natCast]; field_simp [hBne]; ring
  rw [hreal, e_add, e_add, e_int, mul_one]

lemma eZMod_neg {B : ℕ} (hB : 0 < B) (a : ZMod B) :
    eZMod (-a) = star (eZMod a) := by
  have h1 : eZMod (-a) * eZMod a = 1 := by
    rw [← eZMod_add hB, neg_add_cancel, eZMod_zero]
  have h2 : star (eZMod a) * eZMod a = 1 := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_eZMod]
    simp
  have hne : eZMod a ≠ 0 := by
    intro h0; rw [h0, mul_zero] at h1; exact zero_ne_one h1
  exact mul_right_cancel₀ hne (h1.trans h2.symm)

lemma eZMod_sub {B : ℕ} (hB : 0 < B) (a b : ZMod B) :
    eZMod (a - b) = eZMod a * star (eZMod b) := by
  rw [sub_eq_add_neg, eZMod_add hB, eZMod_neg hB]

lemma eZMod_nsmul {B : ℕ} (hB : 0 < B) (a : ZMod B) (n : ℕ) :
    eZMod (a * (n : ZMod B)) = (eZMod a) ^ n := by
  induction n with
  | zero => simp [eZMod_zero]
  | succ n ih =>
    rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one, eZMod_add hB, ih, pow_succ]

lemma sum_eZMod_mul {B : ℕ} [NeZero B] (hB : 0 < B) (a : ZMod B) :
    ∑ x : ZMod B, eZMod (a * x) = if a = 0 then (B : ℂ) else 0 := by
  have hbij : ∑ x : ZMod B, eZMod (a * x) = ∑ k ∈ Finset.range B, (eZMod a) ^ k := by
    refine Finset.sum_nbij (fun x : ZMod B => x.val) ?_ ?_ ?_ ?_
    · intro x _; exact Finset.mem_range.mpr x.val_lt
    · intro x1 _ x2 _ heq; exact (ZMod.val_injective B) heq
    · intro k hk
      refine ⟨(k : ZMod B), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hk)⟩
    · intro x _
      conv_lhs => rw [← ZMod.natCast_zmod_val x]
      exact eZMod_nsmul hB a x.val
  rw [hbij]
  split_ifs with ha
  · subst ha; simp [eZMod_zero]
  · have hne : eZMod a ≠ 1 := by
      intro heq
      unfold eZMod e at heq
      rw [Complex.exp_eq_one_iff] at heq
      rcases heq with ⟨n, hn⟩
      have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hreal_eq : ((a.val : ℝ) / B : ℂ) = (n : ℂ) := by
        apply mul_left_cancel₀ hpi
        calc 2 * Real.pi * Complex.I * ((a.val : ℝ) / B : ℂ)
            = (n : ℂ) * (2 * Real.pi * Complex.I) := by
              convert hn using 1; push_cast; ring
          _ = 2 * Real.pi * Complex.I * (n : ℂ) := by ring
      have hreal : (a.val : ℝ) / B = (n : ℝ) := by exact_mod_cast hreal_eq
      have hBpos : (0 : ℝ) < B := by positivity
      have ha_lt : (a.val : ℝ) < B := by exact_mod_cast a.val_lt
      have ha_pos : (0 : ℝ) < a.val := by
        have : a.val ≠ 0 := fun h0 => ha ((ZMod.val_eq_zero a).mp h0)
        positivity
      have h0 : (0 : ℝ) < (n : ℝ) := by rw [← hreal]; positivity
      have h1 : (n : ℝ) < 1 := by rw [← hreal]; exact (div_lt_one hBpos).mpr ha_lt
      have hn0 : 0 < n := by exact_mod_cast h0
      have hn1 : n < 1 := by exact_mod_cast h1
      omega
    rw [geom_sum_eq hne]
    have hpow : (eZMod a) ^ B = 1 := by
      rw [← eZMod_nsmul hB a B, ZMod.natCast_self, mul_zero, eZMod_zero]
    rw [hpow, sub_self, zero_div]

/-! ### Fourier transform, autocorrelation `Φ`, and shifted correlation `C` on `ZMod B` -/

/-- Normalized Fourier coefficient `ψ̂(r) = (1/B) ∑_{x : ZMod B} ψ(x) e(-r x / B)`. -/
noncomputable def psiHat {B : ℕ} [NeZero B] (ψ : ZMod B → ℂ) (r : ZMod B) : ℂ :=
  (1 / (B : ℂ)) * ∑ x : ZMod B, ψ x * star (eZMod (r * x))

/-- Shifted autocorrelation `Φ(x; b) = (1/B) ∑_{y : ZMod B} ψ(y + x) conj(ψ(y)) e(-b y / B)`. -/
noncomputable def Phi {B : ℕ} [NeZero B] (ψ : ZMod B → ℂ) (x b : ZMod B) : ℂ :=
  (1 / (B : ℂ)) * ∑ y : ZMod B, ψ (y + x) * star (ψ y) * star (eZMod (b * y))

/-- Shifted correlation `C(r₁, r₂; s) = (1/B) ∑_{Δ : ZMod B} e(s Δ / B) Φ(Δ; r₁) conj(Φ(Δ; r₂))`. -/
noncomputable def Ccorr {B : ℕ} [NeZero B] (ψ : ZMod B → ℂ) (r1 r2 s : ZMod B) : ℂ :=
  (1 / (B : ℂ)) * ∑ Δ : ZMod B, eZMod (s * Δ) * Phi ψ Δ r1 * star (Phi ψ Δ r2)

lemma parseval_zmod {B : ℕ} [NeZero B] (hB : 0 < B) (f : ZMod B → ℂ) :
    ∑ r : ZMod B, ‖psiHat f r‖ ^ 2 = (1 / (B : ℝ)) * ∑ x : ZMod B, ‖f x‖ ^ 2 := by
  have hBne : (B : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hB.ne'
  have hcomplex : ((∑ r : ZMod B, ‖psiHat f r‖ ^ 2 : ℝ) : ℂ) =
      (((1 / (B : ℝ)) * ∑ x : ZMod B, ‖f x‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    have hterm : ∀ r : ZMod B, (‖psiHat f r‖ ^ 2 : ℂ) = psiHat f r * star (psiHat f r) := by
      intro r; symm; rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]; norm_cast
    rw [Finset.sum_congr rfl (fun r _ => hterm r)]
    have hstar_psi : ∀ r : ZMod B,
        star (psiHat f r) = (1 / (B : ℂ)) * ∑ y : ZMod B, star (f y) * eZMod (r * y) := by
      intro r
      unfold psiHat
      rw [star_mul, star_sum, show star (1 / (B : ℂ)) = 1 / (B : ℂ) by simp, mul_comm]
      congr 1; apply Finset.sum_congr rfl; intro y _
      rw [star_mul, star_star, mul_comm]
    trans (1 / (B : ℂ) ^ 2) * ∑ x : ZMod B, ∑ y : ZMod B,
        f x * star (f y) * ∑ r : ZMod B, eZMod ((y - x) * r)
    · rw [Finset.mul_sum]
      calc ∑ r : ZMod B, psiHat f r * star (psiHat f r)
          = ∑ r : ZMod B, (1 / (B : ℂ) ^ 2) *
            ((∑ x : ZMod B, f x * star (eZMod (r * x))) *
             (∑ y : ZMod B, star (f y) * eZMod (r * y))) := by
            apply Finset.sum_congr rfl; intro r _
            rw [hstar_psi r]; unfold psiHat; ring
        _ = (1 / (B : ℂ) ^ 2) * ∑ r : ZMod B, ∑ x : ZMod B, ∑ y : ZMod B,
              f x * star (f y) * eZMod ((y - x) * r) := by
            rw [← Finset.mul_sum]
            congr 1
            apply Finset.sum_congr rfl; intro r _
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl; intro x _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro y _
            have he : star (eZMod (r * x)) * eZMod (r * y) = eZMod ((y - x) * r) := by
              rw [mul_comm, ← eZMod_sub hB]
              congr 1; ring
            calc f x * star (eZMod (r * x)) * (star (f y) * eZMod (r * y))
                = f x * star (f y) * (star (eZMod (r * x)) * eZMod (r * y)) := by ring
              _ = f x * star (f y) * eZMod ((y - x) * r) := by rw [he]
        _ = (1 / (B : ℂ) ^ 2) * ∑ x : ZMod B, ∑ y : ZMod B,
              f x * star (f y) * ∑ r : ZMod B, eZMod ((y - x) * r) := by
            congr 1
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro x _
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro y _
            rw [← Finset.mul_sum]
        _ = ∑ x : ZMod B, (1 / (B : ℂ) ^ 2) * (∑ y : ZMod B,
              f x * star (f y) * ∑ r : ZMod B, eZMod ((y - x) * r)) := Finset.mul_sum _ _ _
    · simp_rw [sum_eZMod_mul hB, sub_eq_zero]
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro x _
      simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast; field_simp [hBne]
  exact_mod_cast hcomplex

lemma fourier_inversion_zmod {B : ℕ} [NeZero B] (hB : 0 < B) (f : ZMod B → ℂ) (x : ZMod B) :
    ∑ r : ZMod B, psiHat f r * eZMod (r * x) = f x := by
  have hBne : (B : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hB.ne'
  simp only [psiHat]
  calc ∑ r : ZMod B, (1 / (B : ℂ) * ∑ y : ZMod B, f y * star (eZMod (r * y))) * eZMod (r * x)
      = (1 / (B : ℂ)) * ∑ r : ZMod B, ∑ y : ZMod B, f y * eZMod ((x - y) * r) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro r _
        rw [mul_assoc, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro y _
        have he : star (eZMod (r * y)) * eZMod (r * x) = eZMod ((x - y) * r) := by
          rw [mul_comm, ← eZMod_sub hB]; congr 1; ring
        rw [mul_assoc, he]
    _ = (1 / (B : ℂ)) * ∑ y : ZMod B, f y * ∑ r : ZMod B, eZMod ((x - y) * r) := by
        congr 1; rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro y _; rw [← Finset.mul_sum]
    _ = (1 / (B : ℂ)) * ∑ y : ZMod B, if x = y then f y * (B : ℂ) else 0 := by
        congr 1; apply Finset.sum_congr rfl; intro y _
        simp only [sum_eZMod_mul hB, sub_eq_zero, mul_ite, mul_zero]
    _ = f x := by
        simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        field_simp [hBne]

lemma phi_eq_fourier {B : ℕ} [NeZero B] (hB : 0 < B) (ψ : ZMod B → ℂ) (x b : ZMod B) :
    Phi ψ x b = ∑ r : ZMod B, psiHat ψ r * star (psiHat ψ (r - b)) * eZMod (r * x) := by
  have hBne : (B : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hB.ne'
  unfold Phi
  have hsub : ∀ y : ZMod B,
      ψ (y + x) * star (ψ y) * star (eZMod (b * y)) =
      ∑ r1 : ZMod B, ∑ r2 : ZMod B,
        psiHat ψ r1 * star (psiHat ψ r2) * eZMod (r1 * x) * eZMod ((r1 - r2 - b) * y) := by
    intro y
    conv_lhs => rw [← fourier_inversion_zmod hB ψ (y + x), ← fourier_inversion_zmod hB ψ y]
    rw [star_sum, Finset.sum_mul]
    conv_lhs => rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro r1 _
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro r2 _
    rw [star_mul]
    have he : eZMod (r1 * (y + x)) * star (eZMod (r2 * y)) * star (eZMod (b * y)) =
        eZMod (r1 * x) * eZMod ((r1 - r2 - b) * y) := by
      rw [mul_add, eZMod_add hB, ← eZMod_neg hB, ← eZMod_neg hB]
      rw [← eZMod_add hB, ← eZMod_add hB, ← eZMod_add hB, ← eZMod_add hB]
      congr 1; ring
    calc psiHat ψ r1 * eZMod (r1 * (y + x)) * (star (eZMod (r2 * y)) * star (psiHat ψ r2)) * star (eZMod (b * y))
        = psiHat ψ r1 * star (psiHat ψ r2) * (eZMod (r1 * (y + x)) * star (eZMod (r2 * y)) * star (eZMod (b * y))) := by ring
      _ = psiHat ψ r1 * star (psiHat ψ r2) * eZMod (r1 * x) * eZMod ((r1 - r2 - b) * y) := by
          rw [he]; ring
  rw [Finset.sum_congr rfl (fun y _ => hsub y)]
  rw [Finset.sum_comm]
  calc (1 / (B : ℂ)) * ∑ r1 : ZMod B, ∑ y : ZMod B, ∑ r2 : ZMod B,
        psiHat ψ r1 * star (psiHat ψ r2) * eZMod (r1 * x) * eZMod ((r1 - r2 - b) * y)
      = (1 / (B : ℂ)) * ∑ r1 : ZMod B, ∑ r2 : ZMod B,
          psiHat ψ r1 * star (psiHat ψ r2) * eZMod (r1 * x) * ∑ y : ZMod B, eZMod ((r1 - r2 - b) * y) := by
        congr 1; apply Finset.sum_congr rfl; intro r1 _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro r2 _
        rw [← Finset.mul_sum]
    _ = ∑ r1 : ZMod B, psiHat ψ r1 * star (psiHat ψ (r1 - b)) * eZMod (r1 * x) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro r1 _
        simp_rw [sum_eZMod_mul hB]
        have hcond : ∀ r2 : ZMod B, (r1 - r2 - b = 0) ↔ r2 = r1 - b := by
          intro r2; constructor
          · intro h; linear_combination -h
          · intro h; linear_combination -h
        simp_rw [hcond, mul_ite, mul_zero]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        field_simp [hBne]

/-! ### 1. `lem:allbase_psi_hat` (`eq:phi_parseval`) & elementary character bound -/

/-- **D13 `eq:phi_parseval` (first identity)**: For any `B ≥ 1` and unimodular `ψ : ZMod B → ℂ`,
`∑_{b : ZMod B} |Φ(x; b)|² = 1`. -/
theorem lem_allbase_phi_parseval_b {B : ℕ} [NeZero B] (hB : 0 < B) (ψ : ZMod B → ℂ)
    (hψ : ∀ y, ‖ψ y‖ = 1) (x : ZMod B) :
    ∑ b : ZMod B, ‖Phi ψ x b‖ ^ 2 = 1 := by
  have hPhi : ∀ b : ZMod B, Phi ψ x b = psiHat (fun y => ψ (y + x) * star (ψ y)) b := fun _ => rfl
  simp_rw [hPhi]
  rw [parseval_zmod hB]
  have hnorm : ∀ y : ZMod B, ‖ψ (y + x) * star (ψ y)‖ ^ 2 = 1 := by
    intro y; rw [norm_mul, norm_star, hψ, hψ]; norm_num
  simp_rw [hnorm]
  rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
  have hBne : (B : ℝ) ≠ 0 := by positivity
  field_simp [hBne]

/-- **D13 `eq:phi_parseval` (second identity)**: For any `B ≥ 1` and `ψ : ZMod B → ℂ`,
`(1/B) ∑_{x : ZMod B} |Φ(x; b)|² = ∑_{r : ZMod B} |ψ̂(r)|² |ψ̂(r - b)|²`. -/
theorem lem_allbase_phi_parseval_x {B : ℕ} [NeZero B] (hB : 0 < B) (ψ : ZMod B → ℂ) (b : ZMod B) :
    (1 / (B : ℝ)) * ∑ x : ZMod B, ‖Phi ψ x b‖ ^ 2 =
      ∑ r : ZMod B, ‖psiHat ψ r‖ ^ 2 * ‖psiHat ψ (r - b)‖ ^ 2 := by
  let g : ZMod B → ℂ := fun x => Phi ψ x b
  have hg_hat : ∀ r : ZMod B, psiHat g r = psiHat ψ r * star (psiHat ψ (r - b)) := by
    intro r
    unfold psiHat g
    have hBne : (B : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hB.ne'
    simp_rw [phi_eq_fourier hB ψ _ b, Finset.sum_mul]
    rw [Finset.sum_comm]
    calc (1 / (B : ℂ)) * ∑ r' : ZMod B, ∑ x : ZMod B,
          psiHat ψ r' * star (psiHat ψ (r' - b)) * eZMod (r' * x) * star (eZMod (r * x))
        = (1 / (B : ℂ)) * ∑ r' : ZMod B,
            psiHat ψ r' * star (psiHat ψ (r' - b)) * ∑ x : ZMod B, eZMod ((r' - r) * x) := by
          congr 1; apply Finset.sum_congr rfl; intro r' _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro x _
          have he : eZMod (r' * x) * star (eZMod (r * x)) = eZMod ((r' - r) * x) := by
            rw [← eZMod_sub hB]; congr 1; ring
          rw [mul_assoc, he]
      _ = psiHat ψ r * star (psiHat ψ (r - b)) := by
          simp_rw [sum_eZMod_mul hB, sub_eq_zero, mul_ite, mul_zero]
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          field_simp [hBne]
  rw [← parseval_zmod hB g]
  apply Finset.sum_congr rfl; intro r _
  rw [hg_hat r, norm_mul, norm_star, mul_pow]

/-- Corollary of `eq:phi_parseval`: `(1/B) ∑_x |Φ(x; b)|² ≤ M` whenever `∀ r, |ψ̂(r)|² ≤ M`. -/
theorem lem_allbase_phi_parseval_bound {B : ℕ} [NeZero B] (hB : 0 < B) (ψ : ZMod B → ℂ)
    (hψ : ∀ y, ‖ψ y‖ = 1) (b : ZMod B) (M : ℝ) (hM : ∀ r : ZMod B, ‖psiHat ψ r‖ ^ 2 ≤ M) :
    (1 / (B : ℝ)) * ∑ x : ZMod B, ‖Phi ψ x b‖ ^ 2 ≤ M := by
  rw [lem_allbase_phi_parseval_x hB ψ b]
  have hsum_one : ∑ r : ZMod B, ‖psiHat ψ r‖ ^ 2 = 1 := by
    rw [parseval_zmod hB]
    simp_rw [hψ, one_pow, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
    have hBne : (B : ℝ) ≠ 0 := by positivity
    field_simp [hBne]
  calc ∑ r : ZMod B, ‖psiHat ψ r‖ ^ 2 * ‖psiHat ψ (r - b)‖ ^ 2
      ≤ ∑ r : ZMod B, ‖psiHat ψ r‖ ^ 2 * M := by
        apply Finset.sum_le_sum; intro r _
        exact mul_le_mul_of_nonneg_left (hM (r - b)) (sq_nonneg _)
    _ = (∑ r : ZMod B, ‖psiHat ψ r‖ ^ 2) * M := (Finset.sum_mul _ _ _).symm
    _ = M := by rw [hsum_one, one_mul]

/-- **D13 `lem:allbase_psi_hat` elementary character bound**: for every integer `g ≥ 2` and `x : ℝ`,
`|(1/g) ∑_{d < g} e(x d)|² ≤ 1 - (2/g²)(1 - cos(2π x))`. -/
theorem lem_allbase_char_sq_bound (g : ℕ) (hg : 2 ≤ g) (x : ℝ) :
    ‖(1 / (g : ℂ)) * ∑ d ∈ Finset.range g, e (x * d)‖ ^ 2 ≤
      1 - (2 / (g : ℝ) ^ 2) * (1 - Real.cos (2 * Real.pi * x)) := by
  have hgpos : (0 : ℝ) < g := by positivity
  have hsq : ‖∑ d ∈ Finset.range g, e (x * d)‖ ^ 2 =
      ∑ d1 ∈ Finset.range g, ∑ d2 ∈ Finset.range g, Real.cos (2 * Real.pi * x * ((d1 : ℝ) - d2)) := by
    have hcomplex : ((‖∑ d ∈ Finset.range g, e (x * d)‖ ^ 2 : ℝ) : ℂ) =
        ∑ d1 ∈ Finset.range g, ∑ d2 ∈ Finset.range g, e (x * ((d1 : ℝ) - d2)) := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
      rw [map_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro d1 _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro d2 _
      rw [← Complex.star_def, ← e_neg, ← e_add]
      congr 1; ring
    have hre := congrArg Complex.re hcomplex
    simp only [Complex.ofReal_re, Complex.re_sum] at hre
    rw [hre]
    apply Finset.sum_congr rfl; intro d1 _
    apply Finset.sum_congr rfl; intro d2 _
    unfold e
    have harg : 2 * Real.pi * Complex.I * ((x * ((d1 : ℝ) - d2) : ℝ) : ℂ) =
        ((2 * Real.pi * x * ((d1 : ℝ) - d2) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_ofReal_mul_I_re]
  have hpull : ‖(1 / (g : ℂ)) * ∑ d ∈ Finset.range g, e (x * d)‖ ^ 2 =
      (1 / (g : ℝ) ^ 2) * ‖∑ d ∈ Finset.range g, e (x * d)‖ ^ 2 := by
    rw [norm_mul, mul_pow, one_div, norm_inv, Complex.norm_natCast, inv_pow, one_div]
  rw [hpull, hsq]
  -- Each term cos(θ) ≤ 1, and the two pairs (1, 0) and (0, 1) give cos(2π x)
  have hpair : ∑ d1 ∈ Finset.range g, ∑ d2 ∈ Finset.range g,
      (1 - Real.cos (2 * Real.pi * x * ((d1 : ℝ) - d2))) ≥
      2 * (1 - Real.cos (2 * Real.pi * x)) := by
    have hnn : ∀ p ∈ (Finset.range g ×ˢ Finset.range g),
        0 ≤ 1 - Real.cos (2 * Real.pi * x * ((p.1 : ℝ) - p.2)) := by
      intro p _; linarith [Real.cos_le_one (2 * Real.pi * x * ((p.1 : ℝ) - p.2))]
    have hpair_sub : ({(1, 0), (0, 1)} : Finset (ℕ × ℕ)) ⊆ Finset.range g ×ˢ Finset.range g := by
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_product, Finset.mem_range] at hp ⊢
      rcases hp with rfl | rfl <;> omega
    have hsum_prod : ∑ d1 ∈ Finset.range g, ∑ d2 ∈ Finset.range g,
        (1 - Real.cos (2 * Real.pi * x * ((d1 : ℝ) - d2))) =
        ∑ p ∈ Finset.range g ×ˢ Finset.range g,
          (1 - Real.cos (2 * Real.pi * x * ((p.1 : ℝ) - p.2))) :=
      (Finset.sum_product (Finset.range g) (Finset.range g)
        (fun p : ℕ × ℕ => 1 - Real.cos (2 * Real.pi * x * ((p.1 : ℝ) - p.2)))).symm
    rw [hsum_prod]
    calc 2 * (1 - Real.cos (2 * Real.pi * x))
        = ∑ p ∈ ({(1, 0), (0, 1)} : Finset (ℕ × ℕ)),
            (1 - Real.cos (2 * Real.pi * x * ((p.1 : ℝ) - p.2))) := by
          rw [Finset.sum_pair (by decide)]
          have hcos_neg : Real.cos (2 * Real.pi * x * ((0 : ℝ) - 1)) = Real.cos (2 * Real.pi * x) := by
            rw [show 2 * Real.pi * x * ((0 : ℝ) - 1) = -(2 * Real.pi * x) by ring, Real.cos_neg]
          have hcos_pos : Real.cos (2 * Real.pi * x * ((1 : ℝ) - 0)) = Real.cos (2 * Real.pi * x) := by
            ring_nf
          simp [hcos_neg, hcos_pos]; ring
      _ ≤ ∑ p ∈ Finset.range g ×ˢ Finset.range g,
            (1 - Real.cos (2 * Real.pi * x * ((p.1 : ℝ) - p.2))) :=
          Finset.sum_le_sum_of_subset_of_nonneg hpair_sub (fun p hp _ => hnn p hp)
  have hsum_split : ∑ d1 ∈ Finset.range g, ∑ d2 ∈ Finset.range g,
      (1 - Real.cos (2 * Real.pi * x * ((d1 : ℝ) - d2))) =
      (g : ℝ) ^ 2 - ∑ d1 ∈ Finset.range g, ∑ d2 ∈ Finset.range g,
        Real.cos (2 * Real.pi * x * ((d1 : ℝ) - d2)) := by
    simp_rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    ring
  have hbound : ∑ d1 ∈ Finset.range g, ∑ d2 ∈ Finset.range g,
      Real.cos (2 * Real.pi * x * ((d1 : ℝ) - d2)) ≤
      (g : ℝ) ^ 2 - 2 * (1 - Real.cos (2 * Real.pi * x)) := by
    linarith
  calc (1 / (g : ℝ) ^ 2) * ∑ d1 ∈ Finset.range g, ∑ d2 ∈ Finset.range g,
        Real.cos (2 * Real.pi * x * ((d1 : ℝ) - d2))
      ≤ (1 / (g : ℝ) ^ 2) * ((g : ℝ) ^ 2 - 2 * (1 - Real.cos (2 * Real.pi * x))) :=
        mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = 1 - (2 / (g : ℝ) ^ 2) * (1 - Real.cos (2 * Real.pi * x)) := by
        field_simp [hgpos.ne']

/-! ### 2. `lem:l1_c_bound` (`∑_t |C(t + d, t; s)| ≤ 1`) -/

lemma Ccorr_eq_fourier {B : ℕ} [NeZero B] (hB : 0 < B) (ψ : ZMod B → ℂ) (r1 r2 s : ZMod B) :
    Ccorr ψ r1 r2 s =
      ∑ u : ZMod B, psiHat ψ u * star (psiHat ψ (u - r1)) *
        star (psiHat ψ (u + s)) * psiHat ψ (u + s - r2) := by
  have hBne : (B : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hB.ne'
  unfold Ccorr
  simp_rw [phi_eq_fourier hB ψ _ r1, phi_eq_fourier hB ψ _ r2, star_sum]
  calc (1 / (B : ℂ)) * ∑ Δ : ZMod B,
        eZMod (s * Δ) *
        (∑ u : ZMod B, psiHat ψ u * star (psiHat ψ (u - r1)) * eZMod (u * Δ)) *
        (∑ v : ZMod B, star (psiHat ψ v * star (psiHat ψ (v - r2)) * eZMod (v * Δ)))
      = (1 / (B : ℂ)) * ∑ u : ZMod B, ∑ v : ZMod B,
          psiHat ψ u * star (psiHat ψ (u - r1)) * star (psiHat ψ v) * psiHat ψ (v - r2) *
          ∑ Δ : ZMod B, eZMod ((u + s - v) * Δ) := by
        congr 1
        trans ∑ Δ : ZMod B, ∑ u : ZMod B, ∑ v : ZMod B,
            psiHat ψ u * star (psiHat ψ (u - r1)) * star (psiHat ψ v) * psiHat ψ (v - r2) *
            eZMod ((u + s - v) * Δ)
        · apply Finset.sum_congr rfl; intro Δ _
          conv_lhs => arg 1; rw [Finset.mul_sum]
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl; intro u _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro v _
          rw [star_mul, star_mul, star_star]
          have he : eZMod (s * Δ) * eZMod (u * Δ) * star (eZMod (v * Δ)) = eZMod ((u + s - v) * Δ) := by
            rw [← eZMod_add hB, ← eZMod_sub hB]; congr 1; ring
          calc eZMod (s * Δ) * (psiHat ψ u * star (psiHat ψ (u - r1)) * eZMod (u * Δ)) *
                (star (eZMod (v * Δ)) * (psiHat ψ (v - r2) * star (psiHat ψ v)))
              = psiHat ψ u * star (psiHat ψ (u - r1)) * star (psiHat ψ v) * psiHat ψ (v - r2) *
                (eZMod (s * Δ) * eZMod (u * Δ) * star (eZMod (v * Δ))) := by ring
            _ = psiHat ψ u * star (psiHat ψ (u - r1)) * star (psiHat ψ v) * psiHat ψ (v - r2) *
                eZMod ((u + s - v) * Δ) := by rw [he]
        · rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro u _
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro v _
          rw [← Finset.mul_sum]
    _ = ∑ u : ZMod B, psiHat ψ u * star (psiHat ψ (u - r1)) *
          star (psiHat ψ (u + s)) * psiHat ψ (u + s - r2) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro u _
        simp_rw [sum_eZMod_mul hB]
        have hcond : ∀ v : ZMod B, (u + s - v = 0) ↔ v = u + s := by
          intro v; constructor
          · intro h; linear_combination -h
          · intro h; linear_combination -h
        simp_rw [hcond, mul_ite, mul_zero]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        field_simp [hBne]

/-- **D13 Lemma `lem:l1_c_bound`**: For every `B ≥ 1`, every unimodular `ψ : ZMod B → ℂ`,
and all `d, s : ZMod B`, `∑_{t : ZMod B} |C(t + d, t; s)| ≤ 1`. -/
theorem lem_l1_c_bound {B : ℕ} [NeZero B] (hB : 0 < B) (ψ : ZMod B → ℂ)
    (hψ : ∀ y, ‖ψ y‖ = 1) (d s : ZMod B) :
    ∑ t : ZMod B, ‖Ccorr ψ (t + d) t s‖ ≤ 1 := by
  have hparse : ∑ u : ZMod B, ‖psiHat ψ u‖ ^ 2 = 1 := by
    rw [parseval_zmod hB]
    have h1 : ∑ x : ZMod B, ‖ψ x‖ ^ 2 = (B : ℝ) := by
      simp_rw [hψ, one_pow, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
    rw [h1, one_div_mul_cancel (by positivity : (B : ℝ) ≠ 0)]
  have hcs : ∀ a b : ZMod B,
      ∑ u : ZMod B, ‖psiHat ψ (u + a)‖ * ‖psiHat ψ (u + b)‖ ≤ 1 := by
    intro a b
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun u : ZMod B => ‖psiHat ψ (u + a)‖) (fun u : ZMod B => ‖psiHat ψ (u + b)‖)
    have hshift : ∀ c : ZMod B, ∑ u : ZMod B, ‖psiHat ψ (u + c)‖ ^ 2 = 1 := by
      intro c
      have hbij : ∑ u : ZMod B, ‖psiHat ψ (u + c)‖ ^ 2 = ∑ v : ZMod B, ‖psiHat ψ v‖ ^ 2 := by
        refine Finset.sum_nbij (fun u : ZMod B => u + c) (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
        · intro u1 _ u2 _ heq; exact add_right_cancel heq
        · intro v _; exact ⟨v - c, Finset.mem_univ _, sub_add_cancel v c⟩
      rw [hbij, hparse]
    rw [hshift a, hshift b, mul_one] at h1
    exact le_of_sq_le_sq (by rw [one_pow]; exact h1) zero_le_one
  have hstep1 : ∑ t : ZMod B, ‖Ccorr ψ (t + d) t s‖ ≤
      ∑ t : ZMod B, ∑ u : ZMod B,
        (‖psiHat ψ u‖ * ‖psiHat ψ (u + s)‖) *
        (‖psiHat ψ ((u - t) + (-d))‖ * ‖psiHat ψ ((u - t) + s)‖) := by
    apply Finset.sum_le_sum; intro t _
    rw [Ccorr_eq_fourier hB ψ (t + d) t s]
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    apply Finset.sum_congr rfl; intro u _
    simp only [norm_mul, norm_star]
    have h1 : u - (t + d) = (u - t) + (-d) := by rw [← sub_sub, sub_eq_add_neg (u - t)]
    have h2 : u + s - t = (u - t) + s := by rw [sub_eq_add_neg, add_right_comm, ← sub_eq_add_neg]
    rw [h1, h2]; ring
  have hstep2 : ∑ t : ZMod B, ∑ u : ZMod B,
        (‖psiHat ψ u‖ * ‖psiHat ψ (u + s)‖) *
        (‖psiHat ψ ((u - t) + (-d))‖ * ‖psiHat ψ ((u - t) + s)‖) =
      (∑ u : ZMod B, ‖psiHat ψ (u + 0)‖ * ‖psiHat ψ (u + s)‖) *
      (∑ v : ZMod B, ‖psiHat ψ (v + (-d))‖ * ‖psiHat ψ (v + s)‖) := by
    rw [Finset.sum_comm, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro u _
    rw [add_zero, ← Finset.mul_sum]
    apply congrArg ((‖psiHat ψ u‖ * ‖psiHat ψ (u + s)‖) * ·)
    refine Finset.sum_nbij (fun t : ZMod B => u - t) (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
    · intro t1 _ t2 _ heq
      have h := congrArg (u - ·) heq
      simpa [sub_sub_cancel] using h
    · intro v _; exact ⟨u - v, Finset.mem_univ _, sub_sub_cancel u v⟩
  calc ∑ t : ZMod B, ‖Ccorr ψ (t + d) t s‖
      ≤ (∑ u : ZMod B, ‖psiHat ψ (u + 0)‖ * ‖psiHat ψ (u + s)‖) *
        (∑ v : ZMod B, ‖psiHat ψ (v + (-d))‖ * ‖psiHat ψ (v + s)‖) := hstep2 ▸ hstep1
    _ ≤ 1 * 1 := mul_le_mul (hcs 0 s) (hcs (-d) s)
        (Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)) zero_le_one
    _ = 1 := one_mul 1

/-! ### 3. `lem:shifted_parseval` (`eq:exact_c_parseval` and `eq:general_D_bound`) -/

lemma norm_Phi_neg {B : ℕ} [NeZero B] (hB : 0 < B) (ψ : ZMod B → ℂ) (x b : ZMod B) :
    ‖Phi ψ (-x) b‖ = ‖Phi ψ x (-b)‖ := by
  have hEq : Phi ψ (-x) b = star (eZMod (b * x)) * star (Phi ψ x (-b)) := by
    have hstarPhi : star (Phi ψ x (-b)) =
        (1 / (B : ℂ)) * ∑ z : ZMod B, star (ψ (z + x)) * ψ z * eZMod (-b * z) := by
      unfold Phi
      rw [star_mul, star_sum, show star (1 / (B : ℂ)) = 1 / (B : ℂ) by simp, mul_comm]
      congr 1; apply Finset.sum_congr rfl; intro z _
      rw [star_mul, star_mul, star_star, star_star]; ring
    rw [hstarPhi, ← mul_assoc, mul_comm (star (eZMod (b * x))), mul_assoc, Finset.mul_sum]
    unfold Phi
    congr 1
    have hbij : ∑ y : ZMod B, ψ (y + -x) * star (ψ y) * star (eZMod (b * y)) =
        ∑ z : ZMod B, ψ z * star (ψ (z + x)) * star (eZMod (b * (z + x))) := by
      have h := Equiv.sum_comp (Equiv.subRight x)
        (fun z : ZMod B => ψ z * star (ψ (z + x)) * star (eZMod (b * (z + x))))
      rw [← h]
      apply Finset.sum_congr rfl; intro y _
      simp [sub_eq_add_neg]
    rw [hbij]
    apply Finset.sum_congr rfl; intro z _
    have he : star (eZMod (b * (z + x))) = star (eZMod (b * x)) * eZMod (-b * z) := by
      rw [← eZMod_neg hB, ← eZMod_neg hB, ← eZMod_add hB]; congr 1; ring
    rw [he]; ring
  rw [hEq, norm_mul, norm_star, norm_star, norm_eZMod, one_mul]

/-- **D13 `lem:shifted_parseval` (`eq:exact_c_parseval`)**: For any `B ≥ 1`, `ψ : ZMod B → ℂ`,
and `d, s : ZMod B`,
`∑_{r2 : ZMod B} |C(r2 + d, r2; s)|² = (1/B) ∑_{x : ZMod B} |Φ(x; s)|² |Φ(x; s + d)|²`. -/
theorem lem_shifted_parseval_exact {B : ℕ} [NeZero B] (hB : 0 < B) (ψ : ZMod B → ℂ) (d s : ZMod B) :
    ∑ r2 : ZMod B, ‖Ccorr ψ (r2 + d) r2 s‖ ^ 2 =
      (1 / (B : ℝ)) * ∑ x : ZMod B, ‖Phi ψ x s‖ ^ 2 * ‖Phi ψ x (s + d)‖ ^ 2 := by
  let F : ZMod B → ℂ := fun x => star (eZMod (d * x)) * Phi ψ x (-s) * star (Phi ψ x (-(s + d)))
  have hC_eq : ∀ r2 : ZMod B, Ccorr ψ (r2 + d) r2 s = psiHat F r2 := by
    intro r2
    rw [Ccorr_eq_fourier hB ψ (r2 + d) r2 s]
    unfold psiHat F
    simp_rw [phi_eq_fourier hB ψ _ (-s), phi_eq_fourier hB ψ _ (-(s + d)), star_sum]
    have hBne : (B : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hB.ne'
    calc ∑ u : ZMod B, psiHat ψ u * star (psiHat ψ (u - (r2 + d))) *
          star (psiHat ψ (u + s)) * psiHat ψ (u + s - r2)
        = (1 / (B : ℂ)) * ∑ u : ZMod B, ∑ v : ZMod B,
            psiHat ψ u * star (psiHat ψ (u + s)) * star (psiHat ψ v) * psiHat ψ (v + s + d) *
            ∑ x : ZMod B, eZMod ((u - v - d - r2) * x) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro u _
          simp_rw [sum_eZMod_mul hB]
          have hcond : ∀ v : ZMod B, (u - v - d - r2 = 0) ↔ v = u - (r2 + d) := by
            intro v; constructor
            · intro h; linear_combination -h
            · intro h; linear_combination -h
          simp_rw [hcond, mul_ite, mul_zero]
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          have hsub : u - (r2 + d) + s + d = u + s - r2 := by ring
          rw [hsub]
          field_simp [hBne]
      _ = (1 / (B : ℂ)) * ∑ x : ZMod B,
            star (eZMod (d * x)) *
            (∑ u : ZMod B, psiHat ψ u * star (psiHat ψ (u - -s)) * eZMod (u * x)) *
            (∑ v : ZMod B, star (psiHat ψ v * star (psiHat ψ (v - -(s + d))) * eZMod (v * x))) *
            star (eZMod (r2 * x)) := by
          congr 1
          trans ∑ x : ZMod B, ∑ u : ZMod B, ∑ v : ZMod B,
              psiHat ψ u * star (psiHat ψ (u + s)) * star (psiHat ψ v) * psiHat ψ (v + s + d) *
              eZMod ((u - v - d - r2) * x)
          · trans ∑ u : ZMod B, ∑ x : ZMod B, ∑ v : ZMod B,
                psiHat ψ u * star (psiHat ψ (u + s)) * star (psiHat ψ v) * psiHat ψ (v + s + d) *
                eZMod ((u - v - d - r2) * x)
            · apply Finset.sum_congr rfl; intro u _
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl; intro v _
              rw [Finset.mul_sum]
            · exact Finset.sum_comm
          · apply Finset.sum_congr rfl; intro x _
            symm
            conv_lhs => arg 1; arg 1; rw [Finset.mul_sum]
            rw [Finset.sum_mul, Finset.sum_mul]
            apply Finset.sum_congr rfl; intro u _
            conv_lhs => arg 1; rw [Finset.mul_sum]
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl; intro v _
            symm
            rw [star_mul, star_mul, star_star, sub_neg_eq_add, sub_neg_eq_add]
            have h1 : v + (s + d) = v + s + d := by ring
            rw [h1]
            have he : star (eZMod (d * x)) * eZMod (u * x) * star (eZMod (v * x)) * star (eZMod (r2 * x)) =
                eZMod ((u - v - d - r2) * x) := by
              rw [← eZMod_neg hB, ← eZMod_neg hB, ← eZMod_neg hB, ← eZMod_add hB,
                ← eZMod_add hB, ← eZMod_add hB]
              congr 1; ring
            calc psiHat ψ u * star (psiHat ψ (u + s)) * star (psiHat ψ v) * psiHat ψ (v + s + d) *
                  eZMod ((u - v - d - r2) * x)
                = psiHat ψ u * star (psiHat ψ (u + s)) * star (psiHat ψ v) * psiHat ψ (v + s + d) *
                  (star (eZMod (d * x)) * eZMod (u * x) * star (eZMod (v * x)) * star (eZMod (r2 * x))) := by
                    rw [he]
              _ = star (eZMod (d * x)) * (psiHat ψ u * star (psiHat ψ (u + s)) * eZMod (u * x)) *
                  (star (eZMod (v * x)) * (psiHat ψ (v + s + d) * star (psiHat ψ v))) *
                  star (eZMod (r2 * x)) := by ring
  simp_rw [hC_eq]
  rw [parseval_zmod hB F]
  congr 1
  have hnorm : ∀ x : ZMod B, ‖F x‖ ^ 2 = ‖Phi ψ (-x) s‖ ^ 2 * ‖Phi ψ (-x) (s + d)‖ ^ 2 := by
    intro x
    simp only [F, norm_mul, norm_star, norm_eZMod, one_mul, mul_pow]
    rw [norm_Phi_neg hB ψ x s, norm_Phi_neg hB ψ x (s + d)]
  simp_rw [hnorm]
  exact Fintype.sum_equiv (Equiv.neg (ZMod B)) _ _ (fun _ => rfl)

/-- **D13 `lem:shifted_parseval` (`eq:general_D_bound`)**: For any `B ≥ 1`, `D ∣ B`, units
`a_tilde v : (ZMod B)ˣ`, shift `s0 : ZMod B`, unimodular `ψ : ZMod B → ℂ`, and `M ≥ 0` with
`∀ r, |ψ̂(r)|² ≤ M`, the `(z0, d)`-average with `D ∣ d z0` is bounded by `D · τ(B) · M`. -/
theorem lem_shifted_parseval_D_bound {B D : ℕ} [NeZero B] (hB : 0 < B) (hD : D ∣ B)
    (a_tilde v : (ZMod B)ˣ) (s0 : ZMod B) (ψ : ZMod B → ℂ) (hψ : ∀ y, ‖ψ y‖ = 1)
    (M : ℝ) (hM_nn : 0 ≤ M) (hM : ∀ r : ZMod B, ‖psiHat ψ r‖ ^ 2 ≤ M) :
    (1 / (B : ℝ)) * ∑ z0 ∈ Finset.range B,
      ∑ d ∈ (Finset.range B).filter (fun d => D ∣ d * z0),
        (1 / (B : ℝ)) * ∑ x : ZMod B,
          ‖Phi ψ x (((d * z0 / D : ℕ) : ZMod B) * (a_tilde : ZMod B) + s0)‖ ^ 2 *
          ‖Phi ψ x (((d * z0 / D : ℕ) : ZMod B) * (a_tilde : ZMod B) + s0 + (v : ZMod B) * (d : ZMod B))‖ ^ 2 ≤
      (D : ℝ) * (B.divisors.card : ℝ) * M := by
  have hD_pos : 0 < D := Nat.pos_of_dvd_of_pos hD hB
  have hB_pos : (0 : ℝ) < B := by positivity
  -- Partition d ∈ range B by E = gcd(d, B) ∈ B.divisors
  have hpart : ∀ z0 ∈ Finset.range B,
      ∑ d ∈ (Finset.range B).filter (fun d => D ∣ d * z0),
        (1 / (B : ℝ)) * ∑ x : ZMod B,
          ‖Phi ψ x (((d * z0 / D : ℕ) : ZMod B) * (a_tilde : ZMod B) + s0)‖ ^ 2 *
          ‖Phi ψ x (((d * z0 / D : ℕ) : ZMod B) * (a_tilde : ZMod B) + s0 + (v : ZMod B) * (d : ZMod B))‖ ^ 2 =
      ∑ E ∈ B.divisors,
        ∑ d ∈ (Finset.range B).filter (fun d => Nat.gcd d B = E ∧ D ∣ d * z0),
          (1 / (B : ℝ)) * ∑ x : ZMod B,
            ‖Phi ψ x (((d * z0 / D : ℕ) : ZMod B) * (a_tilde : ZMod B) + s0)‖ ^ 2 *
            ‖Phi ψ x (((d * z0 / D : ℕ) : ZMod B) * (a_tilde : ZMod B) + s0 + (v : ZMod B) * (d : ZMod B))‖ ^ 2 := by
    intro z0 _
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun d => Nat.gcd d B) (t := B.divisors)]
    · apply Finset.sum_congr rfl; intro E _
      congr 1; ext d; simp only [Finset.mem_filter, Finset.mem_range]; tauto
    · intro d _; exact Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d B, hB.ne'⟩
  rw [Finset.sum_congr rfl hpart, Finset.sum_comm, Finset.mul_sum]
  calc ∑ E ∈ B.divisors, (1 / (B : ℝ)) * ∑ z0 ∈ Finset.range B,
        ∑ d ∈ (Finset.range B).filter (fun d => Nat.gcd d B = E ∧ D ∣ d * z0),
          (1 / (B : ℝ)) * ∑ x : ZMod B,
            ‖Phi ψ x (((d * z0 / D : ℕ) : ZMod B) * (a_tilde : ZMod B) + s0)‖ ^ 2 *
            ‖Phi ψ x (((d * z0 / D : ℕ) : ZMod B) * (a_tilde : ZMod B) + s0 + (v : ZMod B) * (d : ZMod B))‖ ^ 2
      ≤ ∑ _E ∈ B.divisors, (D : ℝ) * M := by
        apply Finset.sum_le_sum; intro E hE
        have hE_dvd : E ∣ B := Nat.dvd_of_mem_divisors hE
        have hE_pos : 0 < E := Nat.pos_of_mem_divisors hE
        set g0 := Nat.gcd D E
        set E' := E / g0
        have hg0_pos : 0 < g0 := Nat.gcd_pos_of_pos_left E hD_pos
        have hg0_dvd_D : g0 ∣ D := Nat.gcd_dvd_left D E
        have hg0_dvd_E : g0 ∣ E := Nat.gcd_dvd_right D E
        have hE'_pos : 0 < E' := Nat.div_pos (Nat.le_of_dvd hE_pos hg0_dvd_E) hg0_pos
        have hE'_dvd_B : E' ∣ B := (Nat.div_dvd_of_dvd hg0_dvd_E).trans hE_dvd
        -- Define the slice S_E of valid pairs (z0, d)
        let SE : Finset (ℕ × ℕ) :=
          (Finset.range B ×ˢ Finset.range B).filter (fun p => Nat.gcd p.2 B = E ∧ D ∣ p.2 * p.1)
        let b1 : ℕ × ℕ → ZMod B := fun p => (((p.2 * p.1 / D : ℕ) : ZMod B) * (a_tilde : ZMod B) + s0)
        let b2 : ℕ × ℕ → ZMod B := fun p => b1 p + (v : ZMod B) * (p.2 : ZMod B)
        let B1set : Finset (ZMod B) := Finset.univ.filter (fun b => E' ∣ (b - s0).val)
        -- For every p ∈ SE, b1 p ∈ B1set
        have hb1_mem : ∀ p ∈ SE, b1 p ∈ B1set := by
          intro p hp
          simp only [SE, B1set, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
            Finset.mem_univ, true_and] at hp ⊢
          have hsub : b1 p - s0 = ((p.2 * p.1 / D : ℕ) : ZMod B) * (a_tilde : ZMod B) := by
            simp [b1]
          rw [hsub]
          have hE'_dvd_q : E' ∣ (p.2 * p.1 / D) := by
            have hE_dvd_d : E ∣ p.2 := hp.2.1 ▸ Nat.gcd_dvd_left p.2 B
            have hmul : E' * D ∣ p.2 * p.1 := by
              have h1 : E' * g0 = E := Nat.div_mul_cancel hg0_dvd_E
              have hcop : Nat.Coprime (D / g0) E' := Nat.coprime_div_gcd_div_gcd hg0_pos
              have hE_dvd_prod : E ∣ p.2 * p.1 := dvd_mul_of_dvd_left hE_dvd_d p.1
              have hD_dvd_prod : D ∣ p.2 * p.1 := hp.2.2
              have h_dg0 : (D / g0) ∣ (p.2 * p.1 / g0) := by
                rcases hD_dvd_prod with ⟨k, hk⟩
                refine ⟨k, ?_⟩
                have hDg0 : (D / g0) * g0 = D := Nat.div_mul_cancel hg0_dvd_D
                have hprod : p.2 * p.1 = (D / g0 * k) * g0 := by
                  calc p.2 * p.1 = D * k := hk
                    _ = (D / g0 * g0) * k := by rw [hDg0]
                    _ = (D / g0 * k) * g0 := by ring
                rw [hprod, Nat.mul_div_cancel _ hg0_pos]
              have h_E' : E' ∣ (p.2 * p.1 / g0) := by
                rcases hE_dvd_prod with ⟨k, hk⟩
                refine ⟨k, ?_⟩
                have hprod : p.2 * p.1 = (E' * k) * g0 := by
                  calc p.2 * p.1 = E * k := hk
                    _ = (E' * g0) * k := by rw [h1]
                    _ = (E' * k) * g0 := by ring
                rw [hprod, Nat.mul_div_cancel _ hg0_pos]
              have hprod_dvd : (D / g0) * E' ∣ (p.2 * p.1 / g0) := hcop.mul_dvd_of_dvd_of_dvd h_dg0 h_E'
              have hg0_dvd_prod : g0 ∣ p.2 * p.1 := hg0_dvd_D.trans hD_dvd_prod
              rcases hprod_dvd with ⟨k, hk⟩
              refine ⟨k, ?_⟩
              have hDg0 : (D / g0) * g0 = D := Nat.div_mul_cancel hg0_dvd_D
              calc p.2 * p.1 = (p.2 * p.1 / g0) * g0 := (Nat.div_mul_cancel hg0_dvd_prod).symm
                _ = (D / g0) * E' * k * g0 := by rw [hk]
                _ = E' * ((D / g0) * g0) * k := by ring
                _ = E' * D * k := by rw [hDg0]
            exact (Nat.dvd_div_iff_mul_dvd hp.2.2).mpr (by rw [mul_comm]; exact hmul)
          have hE'_dvd_val : E' ∣ (((p.2 * p.1 / D : ℕ) : ZMod B) * (a_tilde : ZMod B)).val := by
            have hval_eq : (((p.2 * p.1 / D : ℕ) : ZMod B) * (a_tilde : ZMod B)).val =
                ((p.2 * p.1 / D) * (a_tilde : ZMod B).val) % B := by
              rw [← ZMod.val_natCast, Nat.cast_mul, ZMod.natCast_zmod_val]
            rw [hval_eq]
            have h1 : E' ∣ (p.2 * p.1 / D) * (a_tilde : ZMod B).val := dvd_mul_of_dvd_left hE'_dvd_q _
            exact (Nat.dvd_mod_iff hE'_dvd_B).mpr h1
          exact hE'_dvd_val
        -- Fiber bound: for each (b1_0, b2_0), at most E pairs p ∈ SE map to (b1_0, b2_0)
        have hfiber : ∀ b1_0 b2_0 : ZMod B,
            (SE.filter (fun p => b1 p = b1_0 ∧ b2 p = b2_0)).card ≤ E := by
          intro b1_0 b2_0
          set Fset := SE.filter (fun p => b1 p = b1_0 ∧ b2 p = b2_0)
          -- All p ∈ Fset have the same d = p.2
          have hd_eq : ∀ p1 ∈ Fset, ∀ p2 ∈ Fset, p1.2 = p2.2 := by
            intro p1 hp1 p2 hp2
            simp only [Fset, SE, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp1 hp2
            have h1 : (v : ZMod B) * (p1.2 : ZMod B) = b2_0 - b1_0 := by
              have : b1 p1 + (v : ZMod B) * (p1.2 : ZMod B) = b2_0 := hp1.2.2
              rw [hp1.2.1] at this; linear_combination this
            have h2 : (v : ZMod B) * (p2.2 : ZMod B) = b2_0 - b1_0 := by
              have : b1 p2 + (v : ZMod B) * (p2.2 : ZMod B) = b2_0 := hp2.2.2
              rw [hp2.2.1] at this; linear_combination this
            have h3 : (p1.2 : ZMod B) = (p2.2 : ZMod B) := by
              have hv : ((v⁻¹ : (ZMod B)ˣ) : ZMod B) * ((v : ZMod B) * (p1.2 : ZMod B)) =
                  ((v⁻¹ : (ZMod B)ˣ) : ZMod B) * ((v : ZMod B) * (p2.2 : ZMod B)) := by rw [h1, h2]
              simpa [← mul_assoc] using hv
            have hv1 : (p1.2 : ZMod B).val = p1.2 := ZMod.val_natCast_of_lt hp1.1.1.2
            have hv2 : (p2.2 : ZMod B).val = p2.2 := ZMod.val_natCast_of_lt hp2.1.1.2
            rw [← hv1, ← hv2, h3]
          by_cases hne : Fset.Nonempty
          · rcases hne with ⟨p0, hp0⟩
            set d0 := p0.2
            have hp0_mem := hp0
            simp only [Fset, SE, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp0_mem
            have hgcd_d0 : Nat.gcd d0 B = E := hp0_mem.1.2.1
            have hB_div_E_pos : 0 < B / E := Nat.div_pos (Nat.le_of_dvd hB hE_dvd) hE_pos
            -- Any two p1, p2 ∈ Fset have (B / E) ∣ (p1.1 - p2.1)
            have hstep : ∀ p1 ∈ Fset, ∀ p2 ∈ Fset, p1.1 % (B / E) = p2.1 % (B / E) := by
              intro p1 hp1 p2 hp2
              have hd1 : p1.2 = d0 := hd_eq p1 hp1 p0 hp0
              have hd2 : p2.2 = d0 := hd_eq p2 hp2 p0 hp0
              simp only [Fset, SE, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp1 hp2
              have hq_eq : ((p1.2 * p1.1 / D : ℕ) : ZMod B) = ((p2.2 * p2.1 / D : ℕ) : ZMod B) := by
                have h1 : ((p1.2 * p1.1 / D : ℕ) : ZMod B) * (a_tilde : ZMod B) =
                    ((p2.2 * p2.1 / D : ℕ) : ZMod B) * (a_tilde : ZMod B) := by
                  have ha := hp1.2.1
                  have hb := hp2.2.1
                  simp only [b1] at ha hb
                  linear_combination ha - hb
                have hmul := congrArg (· * ((a_tilde⁻¹ : (ZMod B)ˣ) : ZMod B)) h1
                simpa [mul_assoc] using hmul
              have hB_dvd_q : (B : ℤ) ∣ ((p1.2 * p1.1 / D : ℕ) : ℤ) - ((p2.2 * p2.1 / D : ℕ) : ℤ) := by
                rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
                simp only [Int.cast_sub, Int.cast_natCast]
                exact sub_eq_zero.mpr hq_eq
              have hDB_dvd : (D * B : ℤ) ∣ (d0 : ℤ) * ((p1.1 : ℤ) - (p2.1 : ℤ)) := by
                rcases hB_dvd_q with ⟨k, hk⟩
                refine ⟨k, ?_⟩
                have h1 : (D : ℤ) * ((p1.2 * p1.1 / D : ℕ) : ℤ) = (d0 : ℤ) * (p1.1 : ℤ) := by
                  rw [← hd1]; exact_mod_cast Nat.mul_div_cancel' hp1.1.2.2
                have h2 : (D : ℤ) * ((p2.2 * p2.1 / D : ℕ) : ℤ) = (d0 : ℤ) * (p2.1 : ℤ) := by
                  rw [← hd2]; exact_mod_cast Nat.mul_div_cancel' hp2.1.2.2
                nlinarith
              have hB_dvd_d0 : (B : ℤ) ∣ (d0 : ℤ) * ((p1.1 : ℤ) - (p2.1 : ℤ)) :=
                (dvd_mul_left (B : ℤ) (D : ℤ)).trans hDB_dvd
              have hBE_dvd : ((B / E : ℕ) : ℤ) ∣ ((p1.1 : ℤ) - (p2.1 : ℤ)) := by
                have hcop : Nat.Coprime (d0 / E) (B / E) := by
                  rw [← hgcd_d0]; exact Nat.coprime_div_gcd_div_gcd (by omega)
                have hcop' : IsCoprime ((d0 / E : ℕ) : ℤ) ((B / E : ℕ) : ℤ) := by
                  exact_mod_cast hcop.isCoprime
                have hE_dvd_d0 : E ∣ d0 := hgcd_d0 ▸ Nat.gcd_dvd_left d0 B
                have hB_eq : ((B / E : ℕ) : ℤ) * (E : ℤ) = (B : ℤ) := by
                  exact_mod_cast Nat.div_mul_cancel hE_dvd
                have hd0_eq : ((d0 / E : ℕ) : ℤ) * (E : ℤ) = (d0 : ℤ) := by
                  exact_mod_cast Nat.div_mul_cancel hE_dvd_d0
                have hmul : ((B / E : ℕ) : ℤ) ∣ ((d0 / E : ℕ) : ℤ) * ((p1.1 : ℤ) - (p2.1 : ℤ)) := by
                  rcases hB_dvd_d0 with ⟨k, hk⟩
                  refine ⟨k, ?_⟩
                  have hE_ne : (E : ℤ) ≠ 0 := by positivity
                  apply mul_right_cancel₀ hE_ne
                  calc ((d0 / E : ℕ) : ℤ) * ((p1.1 : ℤ) - (p2.1 : ℤ)) * (E : ℤ)
                      = (((d0 / E : ℕ) : ℤ) * (E : ℤ)) * ((p1.1 : ℤ) - (p2.1 : ℤ)) := by ring
                    _ = (d0 : ℤ) * ((p1.1 : ℤ) - (p2.1 : ℤ)) := by rw [hd0_eq]
                    _ = (B : ℤ) * k := hk
                    _ = ((B / E : ℕ) : ℤ) * (E : ℤ) * k := by rw [← hB_eq]
                    _ = ((B / E : ℕ) : ℤ) * k * (E : ℤ) := by ring
                exact hcop'.symm.dvd_of_dvd_mul_left hmul
              have hmod : (p1.1 : ℤ) % ((B / E : ℕ) : ℤ) = (p2.1 : ℤ) % ((B / E : ℕ) : ℤ) :=
                Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hBE_dvd)
              have : ((p1.1 % (B / E) : ℕ) : ℤ) = ((p2.1 % (B / E) : ℕ) : ℤ) := by
                simpa [Int.natCast_emod] using hmod
              exact_mod_cast this
            -- Inject Fset into range E via p ↦ p.1 / (B / E)
            have hinj : Set.InjOn (fun p : ℕ × ℕ => p.1 / (B / E)) (Fset : Set (ℕ × ℕ)) := by
              intro p1 hp1 p2 hp2 heq
              dsimp only at heq
              have h1 := hd_eq p1 hp1 p2 hp2
              have h2 := hstep p1 hp1 p2 hp2
              have hd1 := Nat.div_add_mod p1.1 (B / E)
              have hd2 := Nat.div_add_mod p2.1 (B / E)
              rw [heq, h2] at hd1
              have hf : p1.1 = p2.1 := by omega
              exact Prod.ext hf h1
            have hmaps : Set.MapsTo (fun p : ℕ × ℕ => p.1 / (B / E)) (Fset : Set (ℕ × ℕ))
                (Finset.range E : Set ℕ) := by
              intro p hp
              simp only [Fset, SE, Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
                Finset.mem_range] at hp ⊢
              exact (Nat.div_lt_iff_lt_mul hB_div_E_pos).mpr (by rw [mul_comm, Nat.div_mul_cancel hE_dvd]; exact hp.1.1.1)
            calc Fset.card ≤ (Finset.range E).card := Finset.card_le_card_of_injOn _ hmaps hinj
              _ = E := Finset.card_range E
          · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
            exact Nat.zero_le E
        -- Cardinality of B1set ≤ B / E'
        have hB1_card : (B1set.card : ℝ) ≤ (B : ℝ) * (D : ℝ) / (E : ℝ) := by
          have hcard_nat : B1set.card ≤ B / E' := by
            have hinj : Set.InjOn (fun b : ZMod B => (b - s0).val / E') (B1set : Set (ZMod B)) := by
              intro x hx y hy heq
              dsimp only at heq
              simp only [B1set, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
              have h1 : (x - s0).val = (y - s0).val := by
                rw [← Nat.mul_div_cancel' hx, ← Nat.mul_div_cancel' hy, heq]
              have h2 : x - s0 = y - s0 := (ZMod.val_injective B) h1
              linear_combination h2
            have hmaps : Set.MapsTo (fun b : ZMod B => (b - s0).val / E') (B1set : Set (ZMod B))
                (Finset.range (B / E') : Set ℕ) := by
              intro x _
              simp only [Finset.mem_coe, Finset.mem_range]
              exact (Nat.div_lt_iff_lt_mul hE'_pos).mpr (by rw [Nat.div_mul_cancel hE'_dvd_B]; exact (x - s0).val_lt)
            calc B1set.card ≤ (Finset.range (B / E')).card := Finset.card_le_card_of_injOn _ hmaps hinj
              _ = B / E' := Finset.card_range _
          have hE'_eq : (E' : ℝ) * (g0 : ℝ) = (E : ℝ) := by exact_mod_cast Nat.div_mul_cancel hg0_dvd_E
          have hg0_le_D : (g0 : ℝ) ≤ (D : ℝ) := by exact_mod_cast Nat.le_of_dvd hD_pos hg0_dvd_D
          have hdiv_le : ((B / E' : ℕ) : ℝ) ≤ (B : ℝ) / (E' : ℝ) := by
            rw [le_div_iff₀ (by positivity)]
            exact_mod_cast Nat.div_mul_le_self B E'
          calc (B1set.card : ℝ) ≤ ((B / E' : ℕ) : ℝ) := by exact_mod_cast hcard_nat
            _ ≤ (B : ℝ) / (E' : ℝ) := hdiv_le
            _ = (B : ℝ) * (g0 : ℝ) / (E : ℝ) := by
                rw [← hE'_eq]; field_simp [show (E' : ℝ) ≠ 0 by positivity, show (g0 : ℝ) ≠ 0 by positivity]
            _ ≤ (B : ℝ) * (D : ℝ) / (E : ℝ) := by
                apply div_le_div_of_nonneg_right _ (by positivity)
                exact mul_le_mul_of_nonneg_left hg0_le_D (by positivity)
        -- Rewrite the E-slice over SE and group by (b1, b2) ∈ B1set × univ
        have hslice_eq : (1 / (B : ℝ)) * ∑ z0 ∈ Finset.range B,
            ∑ d ∈ (Finset.range B).filter (fun d => Nat.gcd d B = E ∧ D ∣ d * z0),
              (1 / (B : ℝ)) * ∑ x : ZMod B,
                ‖Phi ψ x (((d * z0 / D : ℕ) : ZMod B) * (a_tilde : ZMod B) + s0)‖ ^ 2 *
                ‖Phi ψ x (((d * z0 / D : ℕ) : ZMod B) * (a_tilde : ZMod B) + s0 + (v : ZMod B) * (d : ZMod B))‖ ^ 2 =
            (1 / (B : ℝ)) * ∑ p ∈ SE, (1 / (B : ℝ)) * ∑ x : ZMod B,
              ‖Phi ψ x (b1 p)‖ ^ 2 * ‖Phi ψ x (b2 p)‖ ^ 2 := by
          congr 1
          rw [Finset.sum_filter, Finset.sum_product]
          apply Finset.sum_congr rfl; intro z0 _
          rw [Finset.sum_filter]
        rw [hslice_eq]
        have hgroup : ∑ p ∈ SE, (1 / (B : ℝ)) * ∑ x : ZMod B, ‖Phi ψ x (b1 p)‖ ^ 2 * ‖Phi ψ x (b2 p)‖ ^ 2 ≤
            (E : ℝ) * ∑ b1_0 ∈ B1set, ∑ b2_0 : ZMod B,
              (1 / (B : ℝ)) * ∑ x : ZMod B, ‖Phi ψ x b1_0‖ ^ 2 * ‖Phi ψ x b2_0‖ ^ 2 := by
          rw [← Finset.sum_fiberwise_of_maps_to (g := fun p => (b1 p, b2 p)) (t := B1set ×ˢ Finset.univ)]
          · rw [Finset.sum_product, Finset.mul_sum]
            apply Finset.sum_le_sum; intro b1_0 _
            rw [Finset.mul_sum]
            apply Finset.sum_le_sum; intro b2_0 _
            have hconst : ∀ p ∈ SE.filter (fun p => (b1 p, b2 p) = (b1_0, b2_0)),
                (1 / (B : ℝ)) * ∑ x : ZMod B, ‖Phi ψ x (b1 p)‖ ^ 2 * ‖Phi ψ x (b2 p)‖ ^ 2 =
                (1 / (B : ℝ)) * ∑ x : ZMod B, ‖Phi ψ x b1_0‖ ^ 2 * ‖Phi ψ x b2_0‖ ^ 2 := by
              intro p hp
              have hpair := (Finset.mem_filter.mp hp).2
              rw [Prod.mk.injEq] at hpair
              rw [hpair.1, hpair.2]
            rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            have hflt : SE.filter (fun p => (b1 p, b2 p) = (b1_0, b2_0)) =
                SE.filter (fun p => b1 p = b1_0 ∧ b2 p = b2_0) := by
              ext p; simp [Prod.mk.injEq]
            rw [hflt]
            exact_mod_cast hfiber b1_0 b2_0
          · intro p hp
            exact Finset.mem_product.mpr ⟨hb1_mem p hp, Finset.mem_univ _⟩
        calc (1 / (B : ℝ)) * ∑ p ∈ SE, (1 / (B : ℝ)) * ∑ x : ZMod B,
              ‖Phi ψ x (b1 p)‖ ^ 2 * ‖Phi ψ x (b2 p)‖ ^ 2
            ≤ (1 / (B : ℝ)) * ((E : ℝ) * ∑ b1_0 ∈ B1set, ∑ b2_0 : ZMod B,
                (1 / (B : ℝ)) * ∑ x : ZMod B, ‖Phi ψ x b1_0‖ ^ 2 * ‖Phi ψ x b2_0‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hgroup (by positivity)
          _ = ((E : ℝ) / (B : ℝ)) * ∑ b1_0 ∈ B1set,
                ((1 / (B : ℝ)) * ∑ x : ZMod B, ‖Phi ψ x b1_0‖ ^ 2) := by
              have hinner : ∀ b1_0 ∈ B1set,
                  ∑ b2_0 : ZMod B, (1 / (B : ℝ)) * ∑ x : ZMod B, ‖Phi ψ x b1_0‖ ^ 2 * ‖Phi ψ x b2_0‖ ^ 2 =
                  (1 / (B : ℝ)) * ∑ x : ZMod B, ‖Phi ψ x b1_0‖ ^ 2 := by
                intro b1_0 _
                rw [← Finset.mul_sum, Finset.sum_comm]
                congr 1; apply Finset.sum_congr rfl; intro x _
                rw [← Finset.mul_sum, lem_allbase_phi_parseval_b hB ψ hψ x, mul_one]
              rw [Finset.sum_congr rfl hinner]; ring
          _ ≤ ((E : ℝ) / (B : ℝ)) * ∑ _b1_0 ∈ B1set, M := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              apply Finset.sum_le_sum; intro b1_0 _
              exact lem_allbase_phi_parseval_bound hB ψ hψ b1_0 M hM
          _ = ((E : ℝ) / (B : ℝ)) * ((B1set.card : ℝ) * M) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ((E : ℝ) / (B : ℝ)) * (((B : ℝ) * (D : ℝ) / (E : ℝ)) * M) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              exact mul_le_mul_of_nonneg_right hB1_card hM_nn
          _ = (D : ℝ) * M := by
              field_simp [hB_pos.ne', show (E : ℝ) ≠ 0 by positivity]
    _ = (D : ℝ) * (B.divisors.card : ℝ) * M := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring

end DigitSums.D13Parseval
