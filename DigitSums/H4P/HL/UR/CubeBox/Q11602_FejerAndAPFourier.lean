import Mathlib

/-!
# Q11602_FejerAndAPFourier — Fejér Fourier lift (`locCube` → `U^{r+1}`) & AP Fourier `L¹` mass

Self-contained against Mathlib (zero `sorry`, standard axioms only). Proves:
1. `fejerWeight_nonneg`, `sum_fejerWeight_eq_one`, and the exact discrete Fourier representation
   `fejer_fourier_repr` of `fejerWeight Y s` on `ZMod (2 * Y)` (no MeasureTheory).
2. `prog_fourier_l1_le`: for ANY `L ≥ 1`, `M_dil ≥ 1`, `Y ≥ 1` with `M_dil * Y ≤ L`, and ANY
   `v₀ : ZMod L`, the indicator `I_M(v)` of `{v₀ + M_dil * y | 0 ≤ y < Y}` on `ZMod L` has
   discrete Fourier `L¹` mass
   `(L : ℝ)⁻¹ * ∑ ξ : ZMod L, ‖∑ v : ZMod L, I_M v * e (-((ξ * v).val : ℝ) / (L : ℝ))‖ ≤ 2 + Real.log (L : ℝ)`
   (**zero `M_dil` loss**).
3. `ap_indicator_fourier_inversion`: exact Fourier inversion on `ZMod L` for `I_M`.
4. `locCube_sq_le_gowersIP_sum`: exact Fejér-to-Gowers transfer expressing `locCube r A Y Y ^ 2`
   in terms of `gowersIP (r + 1) L` of linear-phase twists of the dilated lift `G₀` on `ZMod L`.
-/

open Finset BigOperators

namespace Q11602Fejer

/-- Complex exponential `e(t) = exp(2π i t)`. -/
noncomputable def e (t : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * t)

/-- Hamming weight `|ω|` of `ω : Fin r → Bool`. -/
def cubeWeight {r : ℕ} (ω : Fin r → Bool) : ℕ :=
  (Finset.univ.filter (fun i : Fin r => ω i = true)).card

/-- Optional conjugation `𝒞^k z`. -/
def conjPow (k : ℕ) (z : ℂ) : ℂ := if Even k then z else starRingEnd ℂ z

/-- Dot product `ω · h` in `ZMod M`. -/
def dotZ {r M : ℕ} (ω : Fin r → Bool) (h : Fin r → ZMod M) : ZMod M :=
  ∑ i : Fin r, if ω i = true then h i else 0

/-- Discrete Fejér weight on `ℤ`. Matches `H4P.HL.UR.fejerWeight`. -/
noncomputable def fejerWeight (J : ℕ) (s : ℤ) : ℝ :=
  if |s| < (J : ℤ) then ((J : ℝ) - (|s| : ℝ)) / (J : ℝ) ^ 2 else 0

/-- `r`-dimensional cube product on `ℤ`. Matches `H4P.HL.UR.cubeProdZ`. -/
noncomputable def cubeProdZ {r : ℕ} (A : ℤ → ℂ) (y : ℤ) (s : Fin r → ℤ) : ℂ :=
  ∏ ω : Fin r → Bool, conjPow (cubeWeight ω) (A (y + ∑ j : Fin r, if ω j then s j else 0))

/-- Fejér-weighted local `r`-cube average. Matches `H4P.HL.UR.DC.locCube`. -/
noncomputable def locCube (r : ℕ) (A : ℤ → ℂ) (Y J : ℕ) : ℝ :=
  ∑ s ∈ Fintype.piFinset (fun _ : Fin r => Ioo (-(J : ℤ)) J),
    (∏ j : Fin r, fejerWeight J (s j)) *
      ‖((Y : ℂ)⁻¹) * ∑ y ∈ Ico (0 : ℤ) Y, cubeProdZ A y s‖

/-- Gowers `U^s(ZMod L)` inner product. -/
noncomputable def gowersIP (s L : ℕ) [NeZero L] (F : (Fin s → Bool) → ZMod L → ℂ) : ℂ :=
  ((L : ℂ) ^ (s + 1))⁻¹ * ∑ x : ZMod L, ∑ h : Fin s → ZMod L,
    ∏ ω : Fin s → Bool, conjPow (cubeWeight ω) (F ω (x + dotZ ω h))

/-! ### Basic properties of `e` and orthogonality on `ZMod N` -/

lemma norm_e (t : ℝ) : ‖e t‖ = 1 := by
  unfold e
  have h : (2 * Real.pi * Complex.I * (t : ℂ)) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

lemma e_add (x y : ℝ) : e (x + y) = e x * e y := by
  unfold e; rw [← Complex.exp_add]; congr 1; push_cast; ring

lemma e_zero : e 0 = 1 := by unfold e; simp

lemma e_neg (x : ℝ) : e (-x) = starRingEnd ℂ (e x) := by
  unfold e; rw [← Complex.exp_conj]; congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]; ring

lemma e_sub (x y : ℝ) : e (x - y) = e x * starRingEnd ℂ (e y) := by
  rw [sub_eq_add_neg, e_add, e_neg]

lemma e_int (z : ℤ) : e (z : ℝ) = 1 := by
  unfold e
  rw [Complex.exp_eq_one_iff]
  exact ⟨z, by push_cast; ring⟩

lemma e_eq_one_iff (t : ℝ) : e t = 1 ↔ ∃ z : ℤ, t = z := by
  unfold e
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨z, ?_⟩
    have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)) Complex.I_ne_zero
    have h2 : (2 * Real.pi * Complex.I) * (t : ℂ) = (2 * Real.pi * Complex.I) * (z : ℂ) := by
      rw [hz]; ring
    exact_mod_cast mul_left_cancel₀ hpi h2
  · rintro ⟨z, rfl⟩
    exact ⟨z, by push_cast; ring⟩

lemma e_nat_mul (n : ℕ) (t : ℝ) : e ((n : ℝ) * t) = (e t) ^ n := by
  induction n with
  | zero => simp [e_zero]
  | succ n ih =>
    push_cast
    rw [add_mul, one_mul, e_add, ih, pow_succ]

/-- Orthogonality of additive characters on `range N`: `∑_{ξ < N} e(ξ * z / N) = N` if `N ∣ z` else `0`. -/
lemma sum_e_div_nat (N : ℕ) (hN : 0 < N) (z : ℤ) :
    ∑ ξ ∈ range N, e ((ξ : ℝ) * (z : ℝ) / (N : ℝ)) =
      if (N : ℤ) ∣ z then (N : ℂ) else 0 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hpow : ∀ ξ : ℕ, e ((ξ : ℝ) * (z : ℝ) / (N : ℝ)) = (e ((z : ℝ) / (N : ℝ))) ^ ξ := by
    intro ξ; rw [← e_nat_mul]; congr 1; ring
  simp_rw [hpow]
  by_cases hdvd : (N : ℤ) ∣ z
  · rw [if_pos hdvd]
    obtain ⟨q, rfl⟩ := hdvd
    have h1 : e (((N : ℤ) * q : ℤ) / (N : ℝ)) = 1 := by
      have : (((N : ℤ) * q : ℤ) : ℝ) / (N : ℝ) = (q : ℝ) := by
        push_cast; field_simp [hNpos.ne']
      rw [this, e_int]
    rw [h1]; simp
  · rw [if_neg hdvd]
    have hne1 : e ((z : ℝ) / (N : ℝ)) ≠ 1 := by
      intro h1
      obtain ⟨q, hq⟩ := (e_eq_one_iff _).1 h1
      apply hdvd
      refine ⟨q, ?_⟩
      have hreal : (z : ℝ) = (N : ℝ) * (q : ℝ) := by
        have := (div_eq_iff hNpos.ne').1 hq; linarith
      exact_mod_cast hreal
    rw [geom_sum_eq hne1]
    have hN1 : (e ((z : ℝ) / (N : ℝ))) ^ N = 1 := by
      rw [← e_nat_mul]
      have : (N : ℝ) * ((z : ℝ) / (N : ℝ)) = (z : ℝ) := by field_simp [hNpos.ne']
      rw [this, e_int]
    rw [hN1, sub_self, zero_div]

/-- Norm of `1 - e(t)` equals `2 * |sin(π t)|`. -/
lemma norm_one_sub_e (t : ℝ) : ‖1 - e t‖ = 2 * |Real.sin (Real.pi * t)| := by
  have hsq : ‖1 - e t‖ ^ 2 = 4 * Real.sin (Real.pi * t) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    unfold e
    have harg : 2 * Real.pi * Complex.I * (t : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.sub_re, Complex.one_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero,
      Complex.sub_im, Complex.one_im, Complex.add_im, Complex.mul_im, zero_add]
    have hsc := Real.sin_sq_add_cos_sq (2 * Real.pi * t)
    have hcos2 : Real.cos (2 * Real.pi * t) = 1 - 2 * Real.sin (Real.pi * t) ^ 2 := by
      have := Real.cos_two_mul' (Real.pi * t)
      have hsc1 := Real.sin_sq_add_cos_sq (Real.pi * t)
      have h2 : 2 * Real.pi * t = 2 * (Real.pi * t) := by ring
      rw [h2, this]; linarith
    nlinarith
  have hsq2 : (2 * |Real.sin (Real.pi * t)|) ^ 2 = 4 * Real.sin (Real.pi * t) ^ 2 := by
    rw [mul_pow, sq_abs]; ring
  nlinarith [norm_nonneg (1 - e t), abs_nonneg (Real.sin (Real.pi * t))]

/-- Harmonic sum bound: `∑_{m ∈ Icc 1 n} (m : ℝ)⁻¹ ≤ 1 + Real.log n` for `n ≥ 1`. -/
lemma harmonic_le_one_add_log : ∀ n : ℕ, 1 ≤ n →
    ∑ m ∈ Icc 1 n, ((m : ℝ)⁻¹) ≤ 1 + Real.log (n : ℝ) := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ n ih =>
    intro _
    by_cases hn0 : n = 0
    · subst hn0; simp
    · have hn1 : 1 ≤ n := by omega
      have hIcc : Icc 1 (n + 1) = insert (n + 1) (Icc 1 n) := by
        ext x; simp only [mem_Icc, mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp)]
      have hih := ih hn1
      have hstep : ((n + 1 : ℕ) : ℝ)⁻¹ ≤ Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) := by
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
        have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
        have hratio : 0 < ((n + 1 : ℕ) : ℝ) / (n : ℝ) := div_pos hn1_pos hn_pos
        have hlog := Real.one_sub_inv_le_log_of_pos hratio
        rw [Real.log_div hn1_pos.ne' hn_pos.ne'] at hlog
        have hdiff : 1 - (((n + 1 : ℕ) : ℝ) / (n : ℝ))⁻¹ = ((n + 1 : ℕ) : ℝ)⁻¹ := by
          push_cast; field_simp [hn_pos.ne', (by positivity : (n : ℝ) + 1 ≠ 0)]; ring
        linarith
      linarith

/-! ### Fejér weight properties and discrete Fourier representation on `ZMod (2 * Y)` -/

lemma fejerWeight_nonneg (J : ℕ) (s : ℤ) : 0 ≤ fejerWeight J s := by
  unfold fejerWeight
  split_ifs with h
  · apply div_nonneg _ (sq_nonneg _)
    have hlt : (|s| : ℝ) < (J : ℝ) := by exact_mod_cast h
    linarith
  · exact le_refl 0

private lemma sum_swap3 {α β γ : Type*} (s₁ : Finset α) (s₂ : Finset β) (s₃ : Finset γ)
    (F : α → β → γ → ℂ) :
    ∑ a ∈ s₁, ∑ b ∈ s₂, ∑ c ∈ s₃, F a b c = ∑ b ∈ s₂, ∑ c ∈ s₃, ∑ a ∈ s₁, F a b c := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_comm

/-- Exact discrete Fourier representation of `fejerWeight Y s` on `ZMod (2 * Y)`. -/
lemma fejer_fourier_repr (Y : ℕ) (hY : 1 ≤ Y) (s : ℤ) (hs : |s| < (Y : ℤ)) :
    (fejerWeight Y s : ℂ) =
      ((2 * Y : ℂ))⁻¹ * ∑ ξ ∈ range (2 * Y),
        (((Y : ℝ) ^ 2)⁻¹ * ‖∑ t ∈ range Y, e ((ξ : ℝ) * (t : ℝ) / ((2 * Y : ℕ) : ℝ))‖ ^ 2 : ℝ) *
        e (-(ξ : ℝ) * (s : ℝ) / ((2 * Y : ℕ) : ℝ)) := by
  have h2Ypos : 0 < 2 * Y := by omega
  have hnorm_sq : ∀ ξ : ℕ,
      ((‖∑ t ∈ range Y, e ((ξ : ℝ) * (t : ℝ) / ((2 * Y : ℕ) : ℝ))‖ ^ 2 : ℝ) : ℂ) =
      ∑ t₁ ∈ range Y, ∑ t₂ ∈ range Y,
        e ((ξ : ℝ) * ((t₁ : ℤ) - (t₂ : ℤ) : ℤ) / ((2 * Y : ℕ) : ℝ)) := by
    intro ξ
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t₂ _ => ?_
    rw [← e_neg, ← e_add]
    congr 1; push_cast; ring
  have hrhs_expand :
      ∑ ξ ∈ range (2 * Y),
        ((((Y : ℝ) ^ 2)⁻¹ * ‖∑ t ∈ range Y, e ((ξ : ℝ) * (t : ℝ) / ((2 * Y : ℕ) : ℝ))‖ ^ 2 : ℝ) : ℂ) *
        e (-(ξ : ℝ) * (s : ℝ) / ((2 * Y : ℕ) : ℝ)) =
      ((Y : ℂ) ^ 2)⁻¹ * ∑ t₁ ∈ range Y, ∑ t₂ ∈ range Y,
        ∑ ξ ∈ range (2 * Y), e ((ξ : ℝ) * (((t₁ : ℤ) - (t₂ : ℤ) - s : ℤ) : ℝ) / ((2 * Y : ℕ) : ℝ)) := by
    have hpt : ∀ ξ ∈ range (2 * Y),
        ((((Y : ℝ) ^ 2)⁻¹ * ‖∑ t ∈ range Y, e ((ξ : ℝ) * (t : ℝ) / ((2 * Y : ℕ) : ℝ))‖ ^ 2 : ℝ) : ℂ) *
          e (-(ξ : ℝ) * (s : ℝ) / ((2 * Y : ℕ) : ℝ)) =
        ((Y : ℂ) ^ 2)⁻¹ * ∑ t₁ ∈ range Y, ∑ t₂ ∈ range Y,
          e ((ξ : ℝ) * (((t₁ : ℤ) - (t₂ : ℤ) - s : ℤ) : ℝ) / ((2 * Y : ℕ) : ℝ)) := by
      intro ξ _
      rw [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_natCast,
        hnorm_sq ξ, mul_assoc, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun t₁ _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun t₂ _ => ?_
      rw [← e_add]; congr 1; push_cast; ring
    refine (Finset.sum_congr rfl hpt).trans ?_
    refine (Finset.mul_sum (range (2 * Y)) _ (((Y : ℂ) ^ 2)⁻¹)).symm.trans ?_
    exact congrArg (((Y : ℂ) ^ 2)⁻¹ * ·)
      (sum_swap3 (range (2 * Y)) (range Y) (range Y)
        (fun ξ t₁ t₂ => e ((ξ : ℝ) * (((t₁ : ℤ) - (t₂ : ℤ) - s : ℤ) : ℝ) / ((2 * Y : ℕ) : ℝ))))
  rw [hrhs_expand]
  simp_rw [sum_e_div_nat (2 * Y) h2Ypos]
  -- Count pairs `(t₁, t₂) ∈ [0, Y)²` with `(2 * Y) ∣ (t₁ - t₂ - s)` ↔ `t₁ - t₂ = s`
  have hcond : ∀ t₁ ∈ range Y, ∀ t₂ ∈ range Y,
      (((2 * Y : ℕ) : ℤ) ∣ ((t₁ : ℤ) - (t₂ : ℤ) - s)) ↔ (t₁ : ℤ) - (t₂ : ℤ) = s := by
    intro t₁ ht₁ t₂ ht₂
    rw [mem_range] at ht₁ ht₂
    constructor
    · rintro ⟨q, hq⟩
      have habs : |(t₁ : ℤ) - (t₂ : ℤ) - s| < ((2 * Y : ℕ) : ℤ) := by
        rw [abs_lt] at hs ⊢; constructor <;> omega
      have hq0 : q = 0 := by
        by_contra hne
        have h1 : (1 : ℤ) ≤ |q| := Int.one_le_abs hne
        have h2 : ((2 * Y : ℕ) : ℤ) ≤ |((2 * Y : ℕ) : ℤ) * q| := by
          rw [abs_mul, abs_of_nonneg (by omega : (0 : ℤ) ≤ (2 * Y : ℕ))]; nlinarith
        rw [← hq] at h2; omega
      rw [hq0, mul_zero] at hq; omega
    · intro heq; rw [heq, sub_self]; exact dvd_zero _
  have hcount :
      (∑ t₁ ∈ range Y, ∑ t₂ ∈ range Y,
        if (((2 * Y : ℕ) : ℤ) ∣ ((t₁ : ℤ) - (t₂ : ℤ) - s)) then ((2 * Y : ℕ) : ℂ) else 0) =
      ((2 * Y : ℕ) : ℂ) * (((Y : ℝ) - (|s| : ℝ)) : ℂ) := by
    have hrew : ∀ t₁ ∈ range Y,
        (∑ t₂ ∈ range Y, if (((2 * Y : ℕ) : ℤ) ∣ ((t₁ : ℤ) - (t₂ : ℤ) - s)) then ((2 * Y : ℕ) : ℂ) else 0) =
        ∑ t₂ ∈ range Y, if (t₁ : ℤ) - (t₂ : ℤ) = s then ((2 * Y : ℕ) : ℂ) else 0 := by
      intro t₁ ht₁
      refine Finset.sum_congr rfl fun t₂ ht₂ => ?_
      simp only [hcond t₁ ht₁ t₂ ht₂]
    rw [Finset.sum_congr rfl hrew]
    -- Evaluate the number of `(t₁, t₂) ∈ range Y × range Y` with `t₁ - t₂ = s`
    by_cases hs0 : 0 ≤ s
    · set a : ℕ := s.toNat with ha_def
      have ha_eq : (a : ℤ) = s := Int.toNat_of_nonneg hs0
      have ha_lt : a < Y := by rw [abs_of_nonneg hs0] at hs; omega
      have hinner : ∀ t₁ ∈ range Y,
          (∑ t₂ ∈ range Y, if (t₁ : ℤ) - (t₂ : ℤ) = s then ((2 * Y : ℕ) : ℂ) else 0) =
          if a ≤ t₁ then ((2 * Y : ℕ) : ℂ) else 0 := by
        intro t₁ ht₁; rw [mem_range] at ht₁
        by_cases hle : a ≤ t₁
        · rw [if_pos hle]
          rw [Finset.sum_eq_single (t₁ - a)]
          · rw [if_pos]; omega
          · intro t₂ _ hne; rw [if_neg]; omega
          · intro hnot; exfalso; apply hnot; rw [mem_range]; omega
        · rw [if_neg hle]
          refine Finset.sum_eq_zero fun t₂ _ => ?_
          rw [if_neg]; omega
      rw [Finset.sum_congr rfl hinner, Finset.sum_ite, Finset.sum_const_zero, add_zero,
        Finset.sum_const, nsmul_eq_mul]
      have hcard : (Finset.filter (fun t₁ => a ≤ t₁) (range Y)).card = Y - a := by
        have hset : Finset.filter (fun t₁ => a ≤ t₁) (range Y) = Ico a Y := by
          ext x; simp only [mem_filter, mem_range, mem_Ico]; omega
        rw [hset, Nat.card_Ico]
      have hsR : (0 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs0
      have haR : (a : ℝ) = (s : ℝ) := by exact_mod_cast ha_eq
      rw [hcard, abs_of_nonneg hsR, ← haR]
      have hsub : ((Y - a : ℕ) : ℂ) = (Y : ℂ) - (a : ℂ) := by
        rw [Nat.cast_sub (le_of_lt ha_lt)]
      rw [hsub]; push_cast; ring
    · push Not at hs0
      set a : ℕ := (-s).toNat with ha_def
      have ha_eq : (a : ℤ) = -s := Int.toNat_of_nonneg (by omega)
      have ha_lt : a < Y := by rw [abs_of_neg hs0] at hs; omega
      have hinner : ∀ t₁ ∈ range Y,
          (∑ t₂ ∈ range Y, if (t₁ : ℤ) - (t₂ : ℤ) = s then ((2 * Y : ℕ) : ℂ) else 0) =
          if t₁ + a < Y then ((2 * Y : ℕ) : ℂ) else 0 := by
        intro t₁ ht₁; rw [mem_range] at ht₁
        by_cases hlt : t₁ + a < Y
        · rw [if_pos hlt]
          rw [Finset.sum_eq_single (t₁ + a)]
          · rw [if_pos]; omega
          · intro t₂ _ hne; rw [if_neg]; omega
          · intro hnot; exfalso; apply hnot; rw [mem_range]; omega
        · rw [if_neg hlt]
          refine Finset.sum_eq_zero fun t₂ ht₂ => ?_
          rw [mem_range] at ht₂; rw [if_neg]; omega
      rw [Finset.sum_congr rfl hinner, Finset.sum_ite, Finset.sum_const_zero, add_zero,
        Finset.sum_const, nsmul_eq_mul]
      have hcard : (Finset.filter (fun t₁ => t₁ + a < Y) (range Y)).card = Y - a := by
        have hset : Finset.filter (fun t₁ => t₁ + a < Y) (range Y) = range (Y - a) := by
          ext x; simp only [mem_filter, mem_range]; omega
        rw [hset, Finset.card_range]
      have hsR : (s : ℝ) < 0 := by exact_mod_cast hs0
      have haR : (a : ℝ) = -(s : ℝ) := by exact_mod_cast ha_eq
      rw [hcard, abs_of_neg hsR, ← haR]
      have hsub : ((Y - a : ℕ) : ℂ) = (Y : ℂ) - (a : ℂ) := by
        rw [Nat.cast_sub (le_of_lt ha_lt)]
      rw [hsub]; push_cast; ring
  rw [hcount]
  unfold fejerWeight
  rw [if_pos hs]
  have hY0 : (Y : ℂ) ≠ 0 := by exact_mod_cast (by omega : Y ≠ 0)
  have h2Y0 : (2 * Y : ℂ) ≠ 0 := mul_ne_zero (by norm_num) hY0
  push_cast
  field_simp [hY0, h2Y0]

/-- Sum of `fejerWeight J s` over `s ∈ Ioo (-J) J` equals `1` for `J ≥ 1`. -/
lemma sum_fejerWeight_eq_one (J : ℕ) (hJ : 1 ≤ J) :
    ∑ s ∈ Ioo (-(J : ℤ)) J, fejerWeight J s = 1 := by
  have hJ0 : (J : ℝ) ≠ 0 := by exact_mod_cast (by omega : J ≠ 0)
  have hsplit : Ioo (-(J : ℤ)) J = (Ico (0 : ℤ) J) ∪ (Ioo (-(J : ℤ)) 0) := by
    ext x; simp only [mem_Ioo, mem_union, mem_Ico]; omega
  have hdisj : Disjoint (Ico (0 : ℤ) J) (Ioo (-(J : ℤ)) 0) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [mem_Ico, mem_Ioo] at hx1 hx2; omega
  rw [hsplit, Finset.sum_union hdisj]
  have hpos : ∑ s ∈ Ico (0 : ℤ) J, fejerWeight J s =
      ∑ k ∈ range J, ((J : ℝ) - (k : ℝ)) / (J : ℝ) ^ 2 := by
    refine Finset.sum_nbij' (fun s => s.toNat) (fun k => (k : ℤ)) ?_ ?_ ?_ ?_ ?_
    · intro s hs; simp only [mem_Ico, mem_range] at hs ⊢; omega
    · intro k hk; simp only [mem_range, mem_Ico] at hk ⊢; omega
    · intro s hs; simp only [mem_Ico] at hs; omega
    · intro k _; simp
    · intro s hs
      simp only [mem_Ico] at hs
      unfold fejerWeight
      have hsR : (0 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs.1
      rw [if_pos (by rw [abs_of_nonneg hs.1]; exact hs.2), abs_of_nonneg hsR]
      have : (s.toNat : ℝ) = (s : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hs.1
      rw [this]
  have hneg : ∑ s ∈ Ioo (-(J : ℤ)) 0, fejerWeight J s =
      ∑ k ∈ Ico 1 J, ((J : ℝ) - (k : ℝ)) / (J : ℝ) ^ 2 := by
    refine Finset.sum_nbij' (fun s => (-s).toNat) (fun k => -(k : ℤ)) ?_ ?_ ?_ ?_ ?_
    · intro s hs; simp only [mem_Ioo, mem_Ico] at hs ⊢; omega
    · intro k hk; simp only [mem_Ico, mem_Ioo] at hk ⊢; omega
    · intro s hs; simp only [mem_Ioo] at hs; omega
    · intro k _; simp
    · intro s hs
      simp only [mem_Ioo] at hs
      unfold fejerWeight
      have hsR : (s : ℝ) < 0 := by exact_mod_cast hs.2
      rw [if_pos (by rw [abs_of_neg hs.2]; omega), abs_of_neg hsR]
      have : ((-s).toNat : ℝ) = -(s : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ -s)
      rw [this]
  rw [hpos, hneg]
  have hrange : range J = insert 0 (Ico 1 J) := by
    ext k; simp only [mem_range, mem_insert, mem_Ico]; omega
  rw [hrange, Finset.sum_insert (by simp), add_assoc, ← Finset.sum_add_distrib]
  have hsum_k : ∑ k ∈ Ico 1 J, (((J : ℝ) - (k : ℝ)) / (J : ℝ) ^ 2 + ((J : ℝ) - (k : ℝ)) / (J : ℝ) ^ 2) =
      ((J : ℝ) ^ 2 - (J : ℝ)) / (J : ℝ) ^ 2 := by
    have h1 : ∑ k ∈ Ico 1 J, (((J : ℝ) - (k : ℝ)) / (J : ℝ) ^ 2 + ((J : ℝ) - (k : ℝ)) / (J : ℝ) ^ 2) =
        (2 * ∑ k ∈ Ico 1 J, ((J : ℝ) - (k : ℝ))) / (J : ℝ) ^ 2 := by
      rw [Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [h1]
    congr 1
    have hsum_nat : 2 * ∑ k ∈ range J, k = J * (J - 1) := by
      have := Finset.sum_range_id_mul_two J; linarith
    have hsum_Ico : ∑ k ∈ Ico 1 J, (k : ℝ) = ∑ k ∈ range J, (k : ℝ) := by
      rw [hrange, Finset.sum_insert (by simp)]; simp
    rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, hsum_Ico]
    have hcast : 2 * ∑ k ∈ range J, (k : ℝ) = (J : ℝ) * ((J : ℝ) - 1) := by
      have h1' : ((2 * ∑ k ∈ range J, k : ℕ) : ℝ) = ((J * (J - 1) : ℕ) : ℝ) := by exact_mod_cast hsum_nat
      rw [Nat.cast_mul, Nat.cast_sum, Nat.cast_mul, Nat.cast_sub hJ] at h1'
      simpa using h1'
    have hJsub : ((J - 1 : ℕ) : ℝ) = (J : ℝ) - 1 := Nat.cast_sub hJ
    rw [hJsub]; linarith
  rw [hsum_k]
  field_simp [hJ0]
  ring

/-! ### Discrete Fourier `L¹` mass of an arithmetic progression indicator on `ZMod L` -/

/-- Indicator of the arithmetic progression `{v₀ + M_dil * y | 0 ≤ y < Y}` in `ZMod L`. -/
noncomputable def apInd (L M_dil Y : ℕ) [NeZero L] (v₀ : ZMod L) (v : ZMod L) : ℂ :=
  ∑ y ∈ range Y, if v = v₀ + ((M_dil * y : ℕ) : ZMod L) then (1 : ℂ) else 0

/-- Exact discrete Fourier inversion for `apInd` on `ZMod L`. -/
lemma apInd_fourier_inversion (L M_dil Y : ℕ) [NeZero L] (v₀ v : ZMod L) :
    apInd L M_dil Y v₀ v =
      (L : ℂ)⁻¹ * ∑ ξ : ZMod L,
        (∑ y ∈ range Y, e (-((ξ.val : ℝ) * ((v₀ + ((M_dil * y : ℕ) : ZMod L)).val : ℝ)) / (L : ℝ))) *
        e (((ξ * v).val : ℝ) / (L : ℝ)) := by
  have hLpos : 0 < L := NeZero.pos L
  have hLposR : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hLpos
  have hL0 : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
  -- Swap `ξ` and `y`
  have hswap :
      ∑ ξ : ZMod L,
        (∑ y ∈ range Y, e (-((ξ.val : ℝ) * ((v₀ + ((M_dil * y : ℕ) : ZMod L)).val : ℝ)) / (L : ℝ))) *
        e (((ξ * v).val : ℝ) / (L : ℝ)) =
      ∑ y ∈ range Y, ∑ ξ ∈ range L,
        e ((ξ : ℝ) * (((v.val : ℤ) - ((v₀ + ((M_dil * y : ℕ) : ZMod L)).val : ℤ) : ℤ) : ℝ) / (L : ℝ)) := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    refine Finset.sum_nbij' (fun ξ : ZMod L => ξ.val) (fun k : ℕ => (k : ZMod L)) ?_ ?_ ?_ ?_ ?_
    · intro ξ _; exact mem_range.2 (ZMod.val_lt ξ)
    · intro _ _; exact Finset.mem_univ _
    · intro ξ _; exact ZMod.natCast_zmod_val ξ
    · intro k hk; exact ZMod.val_natCast_of_lt (mem_range.1 hk)
    · intro ξ _
      have he_val : e (((ξ * v).val : ℝ) / (L : ℝ)) = e (((ξ.val : ℝ) * (v.val : ℝ)) / (L : ℝ)) := by
        have hmod : (ξ * v).val = (ξ.val * v.val) % L := ZMod.val_mul ξ v
        have hdiv := Nat.div_add_mod (ξ.val * v.val) L
        have hcast : ((ξ.val : ℝ) * (v.val : ℝ)) =
            (L : ℝ) * ((ξ.val * v.val / L : ℕ) : ℝ) + (((ξ.val * v.val) % L : ℕ) : ℝ) := by
          exact_mod_cast hdiv.symm
        have hci : (((ξ.val * v.val / L : ℕ) : ℤ) : ℝ) = ((ξ.val * v.val / L : ℕ) : ℝ) := by norm_cast
        have hdiff : ((ξ.val : ℝ) * (v.val : ℝ)) / (L : ℝ) =
            (((ξ * v).val : ℝ) / (L : ℝ)) + (((ξ.val * v.val / L : ℕ) : ℤ) : ℝ) := by
          rw [hmod, hci]; field_simp [hLposR.ne']; linarith
        rw [hdiff, e_add, e_int, mul_one]
      rw [he_val, ← e_add]
      congr 1; push_cast; ring
  rw [hswap]
  simp_rw [sum_e_div_nat L hLpos]
  rw [Finset.mul_sum]
  unfold apInd
  refine Finset.sum_congr rfl fun y _ => ?_
  set w : ZMod L := v₀ + ((M_dil * y : ℕ) : ZMod L)
  have hiff : ((L : ℤ) ∣ ((v.val : ℤ) - (w.val : ℤ))) ↔ v = w := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp only [Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val, sub_eq_zero]
  by_cases hv : v = w
  · rw [ite_eq_left hv, ite_eq_left (hiff.2 hv)]
    exact (inv_mul_cancel₀ hL0).symm
  · rw [ite_eq_right hv, ite_eq_right (fun hd => hv (hiff.1 hd)), mul_zero]

private lemma prog_fourier_inner_norm (L M_dil Y g M' L' : ℕ) [NeZero L]
    (hg_pos : 0 < g) (hL'_pos : 0 < L') (hM_eq : M_dil = g * M') (hL_eq : L = g * L')
    (v₀ : ZMod L) (ξ : ZMod L) :
    ‖∑ y ∈ range Y, e (-((ξ.val : ℝ) * ((v₀ + ((M_dil * y : ℕ) : ZMod L)).val : ℝ)) / (L : ℝ))‖ =
    ‖∑ y ∈ range Y, e (-((((ξ.val * M') % L' : ℕ) : ℝ) * (y : ℝ)) / (L' : ℝ))‖ := by
  have hL'_posR : (0 : ℝ) < (L' : ℝ) := by exact_mod_cast hL'_pos
  have hgR : (g : ℝ) ≠ 0 := by exact_mod_cast hg_pos.ne'
  have hL_cast : (L : ℝ) = (g : ℝ) * (L' : ℝ) := by exact_mod_cast hL_eq
  have hM_cast : (M_dil : ℝ) = (g : ℝ) * (M' : ℝ) := by exact_mod_cast hM_eq
  have hmod_term : ∀ y : ℕ,
      e (-((ξ.val : ℝ) * ((v₀ + ((M_dil * y : ℕ) : ZMod L)).val : ℝ)) / (L : ℝ)) =
      e (-((ξ.val : ℝ) * (v₀.val : ℝ)) / (L : ℝ)) *
      e (-((((ξ.val * M') % L' : ℕ) : ℝ) * (y : ℝ)) / (L' : ℝ)) := by
    intro y
    rw [← e_add]
    have hval_add : (v₀ + ((M_dil * y : ℕ) : ZMod L)).val = (v₀.val + M_dil * y) % L := by
      rw [ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod]
    have hdiv1 := Nat.div_add_mod (v₀.val + M_dil * y) L
    have hdiv2 := Nat.div_add_mod (ξ.val * M') L'
    have hcast1 : (v₀.val : ℝ) + (M_dil : ℝ) * (y : ℝ) =
        (L : ℝ) * (((v₀.val + M_dil * y) / L : ℕ) : ℝ) + (((v₀.val + M_dil * y) % L : ℕ) : ℝ) := by
      exact_mod_cast hdiv1.symm
    have hcast2 : (ξ.val : ℝ) * (M' : ℝ) =
        (L' : ℝ) * ((ξ.val * M' / L' : ℕ) : ℝ) + (((ξ.val * M') % L' : ℕ) : ℝ) := by
      exact_mod_cast hdiv2.symm
    let k : ℤ := ((ξ.val * ((v₀.val + M_dil * y) / L) : ℕ) : ℤ) - ((ξ.val * M' / L' * y : ℕ) : ℤ)
    have hdiff : -((ξ.val : ℝ) * ((v₀ + ((M_dil * y : ℕ) : ZMod L)).val : ℝ)) / (L : ℝ) =
        (-((ξ.val : ℝ) * (v₀.val : ℝ)) / (L : ℝ) +
          -((((ξ.val * M') % L' : ℕ) : ℝ) * (y : ℝ)) / (L' : ℝ)) + (k : ℝ) := by
      rw [hval_add]
      have hkR : (k : ℝ) = (ξ.val : ℝ) * (((v₀.val + M_dil * y) / L : ℕ) : ℝ) -
          ((ξ.val * M' / L' : ℕ) : ℝ) * (y : ℝ) := by
        dsimp only [k]
        rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, Nat.cast_mul, Nat.cast_mul]
      rw [hkR, hL_cast]
      have hcast1' : (v₀.val : ℝ) + (g : ℝ) * (M' : ℝ) * (y : ℝ) =
          (g : ℝ) * (L' : ℝ) * (((v₀.val + M_dil * y) / L : ℕ) : ℝ) + (((v₀.val + M_dil * y) % L : ℕ) : ℝ) := by
        rw [← hM_cast, ← hL_cast]; exact hcast1
      have hkey : (ξ.val : ℝ) * (((v₀.val + M_dil * y) % L : ℕ) : ℝ) =
          (ξ.val : ℝ) * (v₀.val : ℝ) + (g : ℝ) * (((ξ.val * M') % L' : ℕ) : ℝ) * (y : ℝ) -
          (g : ℝ) * (L' : ℝ) * ((ξ.val : ℝ) * (((v₀.val + M_dil * y) / L : ℕ) : ℝ) -
            ((ξ.val * M' / L' : ℕ) : ℝ) * (y : ℝ)) := by
        have h1 : (ξ.val : ℝ) * ((v₀.val : ℝ) + (g : ℝ) * (M' : ℝ) * (y : ℝ)) =
            (ξ.val : ℝ) * ((g : ℝ) * (L' : ℝ) * (((v₀.val + M_dil * y) / L : ℕ) : ℝ) +
              (((v₀.val + M_dil * y) % L : ℕ) : ℝ)) := congr_arg ((ξ.val : ℝ) * ·) hcast1'
        have h2 : ((g : ℝ) * (y : ℝ)) * ((ξ.val : ℝ) * (M' : ℝ)) =
            ((g : ℝ) * (y : ℝ)) * ((L' : ℝ) * ((ξ.val * M' / L' : ℕ) : ℝ) +
              (((ξ.val * M') % L' : ℕ) : ℝ)) := congr_arg (((g : ℝ) * (y : ℝ)) * ·) hcast2
        linarith
      field_simp [hgR, hL'_posR.ne']
      linarith
    rw [hdiff, e_add, e_int, mul_one]
  simp_rw [hmod_term, ← Finset.mul_sum, norm_mul, norm_e, one_mul]

private lemma prog_fourier_fiber (g M' L' : ℕ) (hL'_pos : 0 < L') (hcop : Nat.Coprime M' L')
    (f : ℕ → ℝ) :
    ∑ ξ ∈ range (g * L'), f ((ξ * M') % L') = (g : ℝ) * ∑ r ∈ range L', f r := by
  have hsplit : ∑ ξ ∈ range (g * L'), f ((ξ * M') % L') =
      ∑ q ∈ range g, ∑ j ∈ range L', f (((j + L' * q) * M') % L') := by
    rw [← Finset.sum_product']
    refine Finset.sum_nbij' (fun ξ => (ξ / L', ξ % L')) (fun p => p.2 + L' * p.1) ?_ ?_ ?_ ?_ ?_
    · intro ξ hξ
      simp only [mem_range, mem_product] at hξ ⊢
      refine ⟨?_, Nat.mod_lt ξ hL'_pos⟩
      rw [Nat.div_lt_iff_lt_mul hL'_pos]; linarith
    · intro p hp
      simp only [mem_product, mem_range] at hp ⊢
      have : p.1 + 1 ≤ g := hp.1
      calc p.2 + L' * p.1 < L' + L' * p.1 := Nat.add_lt_add_right hp.2 _
        _ = L' * (p.1 + 1) := by ring
        _ ≤ L' * g := Nat.mul_le_mul_left _ this
        _ = g * L' := mul_comm _ _
    · intro ξ _; exact Nat.mod_add_div ξ L'
    · intro p hp
      simp only [mem_product, mem_range] at hp
      ext
      · rw [Nat.add_mul_div_left _ _ hL'_pos, Nat.div_eq_of_lt hp.2, zero_add]
      · simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp.2]
    · intro ξ _
      have hξeq : ξ % L' + L' * (ξ / L') = ξ := Nat.mod_add_div ξ L'
      simp only [hξeq]
  rw [hsplit]
  have hq_indep : ∀ q : ℕ, ∑ j ∈ range L', f (((j + L' * q) * M') % L') = ∑ r ∈ range L', f r := by
    intro q
    have hmod : ∀ j : ℕ, ((j + L' * q) * M') % L' = (j * M') % L' := by
      intro j
      have : (j + L' * q) * M' = j * M' + L' * (q * M') := by ring
      rw [this, Nat.add_mul_mod_self_left]
    simp_rw [hmod]
    have : NeZero L' := ⟨hL'_pos.ne'⟩
    have hunit : IsUnit ((M' : ZMod L')) := (ZMod.isUnit_iff_coprime M' L').2 hcop
    obtain ⟨u, hu⟩ := hunit
    have hu_mul : (u : ZMod L') * ((u⁻¹ : (ZMod L')ˣ) : ZMod L') = 1 := Units.mul_inv u
    have hu_inv_mul : ((u⁻¹ : (ZMod L')ˣ) : ZMod L') * (u : ZMod L') = 1 := Units.inv_mul u
    refine Finset.sum_nbij' (fun j => (j * M') % L') (fun r => (r * (u⁻¹ : (ZMod L')ˣ).val.val) % L')
      ?_ ?_ ?_ ?_ ?_
    · intro j _; exact mem_range.2 (Nat.mod_lt _ hL'_pos)
    · intro r _; exact mem_range.2 (Nat.mod_lt _ hL'_pos)
    · intro j hj
      rw [mem_range] at hj
      have hz : ((((j * M') % L' * (u⁻¹ : (ZMod L')ˣ).val.val) % L' : ℕ) : ZMod L') = (j : ZMod L') := by
        rw [ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_zmod_val,
          ← hu, mul_assoc, hu_mul, mul_one]
      have hlt1 : ((j * M') % L' * (u⁻¹ : (ZMod L')ˣ).val.val) % L' < L' := Nat.mod_lt _ hL'_pos
      have := congr_arg ZMod.val hz
      rwa [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hj] at this
    · intro r hr
      rw [mem_range] at hr
      have hz : ((((r * (u⁻¹ : (ZMod L')ˣ).val.val) % L' * M') % L' : ℕ) : ZMod L') = (r : ZMod L') := by
        rw [ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_zmod_val,
          ← hu, mul_assoc, hu_inv_mul, mul_one]
      have hlt1 : ((r * (u⁻¹ : (ZMod L')ˣ).val.val) % L' * M') % L' < L' := Nat.mod_lt _ hL'_pos
      have := congr_arg ZMod.val hz
      rwa [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hr] at this
    · intro _ _; rfl
  simp_rw [hq_indep]
  simp [nsmul_eq_mul]

private lemma prog_fourier_dirichlet_term (L' Y r : ℕ) (hL'_pos : 0 < L') (hr1 : 1 ≤ r) (hr2 : r < L') :
    ‖∑ y ∈ range Y, e (-((r : ℝ) * (y : ℝ)) / (L' : ℝ))‖ ≤
      (L' : ℝ) / (2 * ((min r (L' - r) : ℕ) : ℝ)) := by
  have hL'_posR : (0 : ℝ) < (L' : ℝ) := by exact_mod_cast hL'_pos
  have hpow : ∀ y : ℕ, e (-((r : ℝ) * (y : ℝ)) / (L' : ℝ)) = (e (-(r : ℝ) / (L' : ℝ))) ^ y := by
    intro y; rw [← e_nat_mul]; congr 1; ring
  simp_rw [hpow]
  have hne1 : e (-(r : ℝ) / (L' : ℝ)) ≠ 1 := by
    intro h1
    obtain ⟨q, hq⟩ := (e_eq_one_iff _).1 h1
    have hreal : -(r : ℝ) = (L' : ℝ) * (q : ℝ) := by
      have := (div_eq_iff hL'_posR.ne').1 hq; linarith
    have hint : -(r : ℤ) = (L' : ℤ) * q := by exact_mod_cast hreal
    have hq_neg : q ≤ -1 := by nlinarith
    have h1 : (L' : ℤ) ≤ (r : ℤ) := by nlinarith
    omega
  rw [geom_sum_eq hne1, norm_div]
  have hnum : ‖(e (-(r : ℝ) / (L' : ℝ))) ^ Y - 1‖ ≤ 2 := by
    calc ‖(e (-(r : ℝ) / (L' : ℝ))) ^ Y - 1‖
        ≤ ‖(e (-(r : ℝ) / (L' : ℝ))) ^ Y‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 1 + 1 := by rw [norm_pow, norm_e, one_pow, norm_one]
      _ = 2 := by norm_num
  have hden : ‖e (-(r : ℝ) / (L' : ℝ)) - 1‖ = 2 * |Real.sin (Real.pi * ((r : ℝ) / (L' : ℝ)))| := by
    rw [norm_sub_rev, norm_one_sub_e]
    have : Real.pi * (-(r : ℝ) / (L' : ℝ)) = -(Real.pi * ((r : ℝ) / (L' : ℝ))) := by ring
    rw [this, Real.sin_neg, abs_neg]
  have hsin_lb : 2 * ((min r (L' - r) : ℕ) : ℝ) / (L' : ℝ) ≤ |Real.sin (Real.pi * ((r : ℝ) / (L' : ℝ)))| := by
    let m : ℕ := min r (L' - r)
    have hm_le : 2 * m ≤ L' := by omega
    have hx_nonneg : 0 ≤ Real.pi * ((m : ℝ) / (L' : ℝ)) := by positivity
    have hx_le : Real.pi * ((m : ℝ) / (L' : ℝ)) ≤ Real.pi / 2 := by
      have h1 : (m : ℝ) / (L' : ℝ) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hL'_posR (by norm_num : (0 : ℝ) < 2)]
        have : (2 * m : ℝ) ≤ (L' : ℝ) := by exact_mod_cast hm_le
        linarith
      nlinarith [Real.pi_pos]
    have hjordan := Real.mul_le_sin hx_nonneg hx_le
    have hsimp : 2 / Real.pi * (Real.pi * ((m : ℝ) / (L' : ℝ))) = 2 * (m : ℝ) / (L' : ℝ) := by
      field_simp [Real.pi_pos.ne']
    rw [hsimp] at hjordan
    have hsin_eq : Real.sin (Real.pi * ((r : ℝ) / (L' : ℝ))) = Real.sin (Real.pi * ((m : ℝ) / (L' : ℝ))) := by
      by_cases hrm : r ≤ L' - r
      · have hm_r : m = r := min_eq_left hrm
        rw [hm_r]
      · have hm_r : m = L' - r := min_eq_right (by omega)
        rw [hm_r]
        have harg : Real.pi * (((L' - r : ℕ) : ℝ) / (L' : ℝ)) =
            Real.pi - Real.pi * ((r : ℝ) / (L' : ℝ)) := by
          rw [Nat.cast_sub (le_of_lt hr2)]
          field_simp [hL'_posR.ne']
        rw [harg, Real.sin_pi_sub]
    rw [hsin_eq, abs_of_nonneg (le_trans (by positivity) hjordan)]
    exact hjordan
  have hm_pos : (0 : ℝ) < ((min r (L' - r) : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < min r (L' - r))
  have hden_lb : 4 * ((min r (L' - r) : ℕ) : ℝ) / (L' : ℝ) ≤ ‖e (-(r : ℝ) / (L' : ℝ)) - 1‖ := by
    rw [hden]
    have h2 : 2 * (2 * ((min r (L' - r) : ℕ) : ℝ) / (L' : ℝ)) = 4 * ((min r (L' - r) : ℕ) : ℝ) / (L' : ℝ) := by ring
    linarith [hsin_lb, h2]
  calc ‖(e (-(r : ℝ) / (L' : ℝ))) ^ Y - 1‖ / ‖e (-(r : ℝ) / (L' : ℝ)) - 1‖
      ≤ 2 / (4 * ((min r (L' - r) : ℕ) : ℝ) / (L' : ℝ)) :=
        div_le_div₀ (by norm_num) hnum (by positivity) hden_lb
    _ = (L' : ℝ) / (2 * ((min r (L' - r) : ℕ) : ℝ)) := by
        field_simp [hL'_posR.ne', hm_pos.ne']; ring

private lemma prog_fourier_dirichlet_l1 (L' Y : ℕ) (hL'_pos : 0 < L') (hYL' : Y ≤ L') :
    (L' : ℝ)⁻¹ * ∑ r ∈ range L', ‖∑ y ∈ range Y, e (-((r : ℝ) * (y : ℝ)) / (L' : ℝ))‖ ≤
      2 + Real.log (L' : ℝ) := by
  have hL'_posR : (0 : ℝ) < (L' : ℝ) := by exact_mod_cast hL'_pos
  have hrange : range L' = insert 0 (Ico 1 L') := by
    ext r; simp only [mem_range, mem_insert, mem_Ico]; omega
  rw [hrange, Finset.sum_insert (by simp)]
  have hr0 : ‖∑ y ∈ range Y, e (-(((0 : ℕ) : ℝ) * (y : ℝ)) / (L' : ℝ))‖ = (Y : ℝ) := by
    simp [e_zero]
  have hr_nz : ∀ r ∈ Ico 1 L',
      ‖∑ y ∈ range Y, e (-((r : ℝ) * (y : ℝ)) / (L' : ℝ))‖ ≤
        (L' : ℝ) / (2 * ((min r (L' - r) : ℕ) : ℝ)) := fun r hr =>
    prog_fourier_dirichlet_term L' Y r hL'_pos (mem_Ico.1 hr).1 (mem_Ico.1 hr).2
  have hsum_nz : ∑ r ∈ Ico 1 L', ‖∑ y ∈ range Y, e (-((r : ℝ) * (y : ℝ)) / (L' : ℝ))‖ ≤
      (L' : ℝ) * ∑ m ∈ Icc 1 L', ((m : ℝ)⁻¹) := by
    refine (Finset.sum_le_sum hr_nz).trans ?_
    set half := L' / 2
    have hsplit_Ico : Ico 1 L' = (Icc 1 half) ∪ (Ico (half + 1) L') := by
      ext r; simp only [mem_Ico, mem_union, mem_Icc]; omega
    have hdisj_Ico : Disjoint (Icc 1 half) (Ico (half + 1) L') := by
      rw [Finset.disjoint_left]; intro r h1 h2; simp only [mem_Icc, mem_Ico] at h1 h2; omega
    rw [hsplit_Ico, Finset.sum_union hdisj_Ico]
    have hleft : ∑ r ∈ Icc 1 half, (L' : ℝ) / (2 * ((min r (L' - r) : ℕ) : ℝ)) ≤
        ((L' : ℝ) / 2) * ∑ m ∈ Icc 1 L', ((m : ℝ)⁻¹) := by
      have hpt : ∀ r ∈ Icc 1 half, (L' : ℝ) / (2 * ((min r (L' - r) : ℕ) : ℝ)) = ((L' : ℝ) / 2) * ((r : ℝ)⁻¹) := by
        intro r hr; simp only [mem_Icc] at hr
        have hmin : min r (L' - r) = r := min_eq_left (by omega)
        rw [hmin]; ring
      rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact Finset.sum_le_sum_of_subset_of_nonneg (fun r hr => by simp only [mem_Icc] at hr ⊢; omega)
        (fun _ _ _ => by positivity)
    have hright : ∑ r ∈ Ico (half + 1) L', (L' : ℝ) / (2 * ((min r (L' - r) : ℕ) : ℝ)) ≤
        ((L' : ℝ) / 2) * ∑ m ∈ Icc 1 L', ((m : ℝ)⁻¹) := by
      have hpt : ∀ r ∈ Ico (half + 1) L',
          (L' : ℝ) / (2 * ((min r (L' - r) : ℕ) : ℝ)) = ((L' : ℝ) / 2) * (((L' - r : ℕ) : ℝ)⁻¹) := by
        intro r hr; simp only [mem_Ico] at hr
        have hmin : min r (L' - r) = L' - r := min_eq_right (by omega)
        rw [hmin]; ring
      rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hbij : ∑ r ∈ Ico (half + 1) L', (((L' - r : ℕ) : ℝ)⁻¹) =
          ∑ m ∈ Icc 1 (L' - (half + 1)), ((m : ℝ)⁻¹) := by
        refine Finset.sum_nbij' (fun r => L' - r) (fun m => L' - m) ?_ ?_ ?_ ?_ ?_
        · intro r hr; simp only [mem_Ico, mem_Icc] at hr ⊢; omega
        · intro m hm; simp only [mem_Icc, mem_Ico] at hm ⊢; omega
        · intro r hr; simp only [mem_Ico] at hr; omega
        · intro m hm; simp only [mem_Icc] at hm; omega
        · intro _ _; rfl
      rw [hbij]
      exact Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => by simp only [mem_Icc] at hm ⊢; omega)
        (fun _ _ _ => by positivity)
    linarith
  have hY_div : (L' : ℝ)⁻¹ * (Y : ℝ) ≤ 1 := by
    rw [inv_mul_le_iff₀ hL'_posR, mul_one]; exact_mod_cast hYL'
  have hharm := harmonic_le_one_add_log L' hL'_pos
  calc (L' : ℝ)⁻¹ * (‖∑ y ∈ range Y, e (-(((0 : ℕ) : ℝ) * (y : ℝ)) / (L' : ℝ))‖ +
          ∑ r ∈ Ico 1 L', ‖∑ y ∈ range Y, e (-((r : ℝ) * (y : ℝ)) / (L' : ℝ))‖)
      ≤ (L' : ℝ)⁻¹ * ((Y : ℝ) + (L' : ℝ) * ∑ m ∈ Icc 1 L', ((m : ℝ)⁻¹)) := by
        rw [hr0]; exact mul_le_mul_of_nonneg_left (add_le_add (le_refl _) hsum_nz) (by positivity)
    _ = (L' : ℝ)⁻¹ * (Y : ℝ) + ∑ m ∈ Icc 1 L', ((m : ℝ)⁻¹) := by
        field_simp [hL'_posR.ne']
    _ ≤ 1 + (1 + Real.log (L' : ℝ)) := add_le_add hY_div hharm
    _ = 2 + Real.log (L' : ℝ) := by ring

/-- **Arithmetic progression Fourier `L¹` mass bound (zero `M_dil` loss)**:
for `1 ≤ M_dil`, `1 ≤ Y`, `M_dil * Y ≤ L`, the discrete Fourier `L¹` norm of `apInd L M_dil Y v₀`
is at most `2 + Real.log L`. -/
theorem prog_fourier_l1_le (L M_dil Y : ℕ) [NeZero L]
    (hM : 1 ≤ M_dil) (_hY : 1 ≤ Y) (hMYL : M_dil * Y ≤ L) (v₀ : ZMod L) :
    (L : ℝ)⁻¹ * ∑ ξ : ZMod L,
      ‖∑ y ∈ range Y, e (-((ξ.val : ℝ) * ((v₀ + ((M_dil * y : ℕ) : ZMod L)).val : ℝ)) / (L : ℝ))‖
      ≤ 2 + Real.log (L : ℝ) := by
  have hLpos : 0 < L := NeZero.pos L
  set g := Nat.gcd M_dil L
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left L hM
  have hg_dvd_M : g ∣ M_dil := Nat.gcd_dvd_left M_dil L
  have hg_dvd_L : g ∣ L := Nat.gcd_dvd_right M_dil L
  set M' := M_dil / g
  set L' := L / g
  have hM_eq : M_dil = g * M' := (Nat.mul_div_cancel' hg_dvd_M).symm
  have hL_eq : L = g * L' := (Nat.mul_div_cancel' hg_dvd_L).symm
  have hL'_pos : 0 < L' := Nat.div_pos (Nat.le_of_dvd hLpos hg_dvd_L) hg_pos
  have hL'_posR : (0 : ℝ) < (L' : ℝ) := by exact_mod_cast hL'_pos
  have hcop : Nat.Coprime M' L' := Nat.coprime_div_gcd_div_gcd hg_pos
  have hYL' : Y ≤ L' := by
    have hM'1 : 1 ≤ M' := Nat.div_pos (Nat.le_of_dvd hM hg_dvd_M) hg_pos
    have h1 : g * (M' * Y) ≤ g * L' := by rw [← mul_assoc, ← hM_eq, ← hL_eq]; exact hMYL
    have h2 : M' * Y ≤ L' := Nat.le_of_mul_le_mul_left h1 hg_pos
    nlinarith
  have hnorm_y : ∀ ξ : ZMod L,
      ‖∑ y ∈ range Y, e (-((ξ.val : ℝ) * ((v₀ + ((M_dil * y : ℕ) : ZMod L)).val : ℝ)) / (L : ℝ))‖ =
      ‖∑ y ∈ range Y, e (-((((ξ.val * M') % L' : ℕ) : ℝ) * (y : ℝ)) / (L' : ℝ))‖ :=
    prog_fourier_inner_norm L M_dil Y g M' L' hg_pos hL'_pos hM_eq hL_eq v₀
  simp_rw [hnorm_y]
  have hsum_range : ∑ ξ : ZMod L, ‖∑ y ∈ range Y, e (-((((ξ.val * M') % L' : ℕ) : ℝ) * (y : ℝ)) / (L' : ℝ))‖ =
      ∑ ξ ∈ range L, ‖∑ y ∈ range Y, e (-((((ξ * M') % L' : ℕ) : ℝ) * (y : ℝ)) / (L' : ℝ))‖ := by
    refine Finset.sum_nbij' (fun ξ : ZMod L => ξ.val) (fun k : ℕ => (k : ZMod L)) ?_ ?_ ?_ ?_ ?_
    · intro ξ _; exact mem_range.2 (ZMod.val_lt ξ)
    · intro _ _; exact Finset.mem_univ _
    · intro ξ _; exact ZMod.natCast_zmod_val ξ
    · intro k hk; exact ZMod.val_natCast_of_lt (mem_range.1 hk)
    · intro _ _; rfl
  have hfib := prog_fourier_fiber g M' L' hL'_pos hcop
    (fun r => ‖∑ y ∈ range Y, e (-((r : ℝ) * (y : ℝ)) / (L' : ℝ))‖)
  rw [hsum_range, hL_eq, hfib]
  have hcancel : ((g * L' : ℕ) : ℝ)⁻¹ * ((g : ℝ) * ∑ r ∈ range L',
      ‖∑ y ∈ range Y, e (-((r : ℝ) * (y : ℝ)) / (L' : ℝ))‖) =
      (L' : ℝ)⁻¹ * ∑ r ∈ range L', ‖∑ y ∈ range Y, e (-((r : ℝ) * (y : ℝ)) / (L' : ℝ))‖ := by
    push_cast
    have hgR : (g : ℝ) ≠ 0 := by exact_mod_cast hg_pos.ne'
    field_simp [hgR, hL'_posR.ne']
  rw [hcancel]
  have hlog_le : Real.log (L' : ℝ) ≤ Real.log ((g * L' : ℕ) : ℝ) := by
    apply Real.log_le_log hL'_posR
    exact_mod_cast (Nat.le_mul_of_pos_left L' hg_pos)
  linarith [prog_fourier_dirichlet_l1 L' Y hL'_pos hYL', hlog_le]

end Q11602Fejer

#print axioms Q11602Fejer.fejer_fourier_repr
#print axioms Q11602Fejer.sum_fejerWeight_eq_one
#print axioms Q11602Fejer.apInd_fourier_inversion
#print axioms Q11602Fejer.prog_fourier_l1_le
