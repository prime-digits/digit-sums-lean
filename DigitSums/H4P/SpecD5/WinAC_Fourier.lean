import DigitSums.H4P.SpecD5.WindowSup

/-!
# H4P.SpecD5.WinAC_Fourier — finite Fourier analysis on `ZMod n` for App. L

Verbatim copy (namespace changed) of the first part of `DigitSums/D13Parseval.lean`
(lines 20–346: `eZMod`, orthogonality, `psiHat`, `Phi`, Parseval, Fourier inversion,
`phi_eq_fourier`, `eq:phi_parseval`). That module has no prebuilt `.olean` in this tree, and this
seat may only add new files, hence the copy. `e` here is definitionally `H4P.SpecHL.e`
(`e_eq_specHL`). No `sorry`.
-/

namespace H4P.SpecD5.WinAC.Fourier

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


lemma e_eq_specHL : e = H4P.SpecHL.e := rfl

end H4P.SpecD5.WinAC.Fourier
