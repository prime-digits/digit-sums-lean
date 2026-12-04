import Mathlib
import DigitSums.ClassicalIneq
import DigitSums.D8Exhaustive

/-!
# D8 analytic lemmas (work package W7e)

Paper: `papers/D8-central-without-note/central_without_the_note.tex`.

Part 1. Section 6.1, Lemma `pviv-lem:vdc_jackson` (van der Corput along a progression and the
Jackson kernel): `vdc_jackson_a` (from `ClassicalIneq.vdc_step`) and `vdc_jackson_b` (all four
claims on the normalized squared Fejér kernel; also `cJ_le`, `FJ_eq`).

Part 2. §3.1, Lemma `lem:wgW` (Windows): `lem_wgW`, the transfer-matrix argument for a block chain
(`chain`, `colNorm`, `chain_bound`, `colNorm_le_pair`), with the trigonometric inequalities
(`one_sub_abs_cos_ge`, `one_sub_cos_ge_dn2`, `one_sub_cos_near_half`), and the bridge from
`D8Exhaustive`'s Lemma P model to window blocks (`isWindow_typeII`, `isWindow_typeI`,
`isWindow_freeII`, `isWindow_freeI`).

Part 3. §3.1, Lemma `lem:wgAv` (Averaged forms): the averaging argument (`avg_prod_bound`,
`lem_wgAv`, `avg_subset`, `avg_two_to_one`).

No published input is used; no hypothesis is taken. Not covered: `lem:wgG`, `lem:wg15-add`,
`pvmb-lem:add_contract`, `pvmb-lem:char_contract`, `pvmb-lem:collar_peel`, Theorem N.
-/

set_option autoImplicit false

namespace DigitSums.D8Analytic

open Finset ComplexConjugate DigitSums.ClassicalIneq

/-! ## Part 1 (a): van der Corput along a progression -/

/-- **Paper: D8 Section 6.1, Lemma `pviv-lem:vdc_jackson` (a).**
For `w : ℤ → ℂ` supported on the `J` consecutive integers `[a, a+J)` and integers `K, S ≥ 1`:
`|Σ_j w_j|² ≤ ((J + K(S-1))/S) Σ_{|s|<S} (1 - |s|/S) Σ_j w_{j+Ks} \bar w_j`.
The inner sum over `j` is taken over `[a, a+J)`, which is the full sum over `ℤ` because `w`
vanishes outside. Also: the right-hand double sum is real and non-negative.
Fully covered (it is `ClassicalIneq.vdc_step`; `K = 0` would also be allowed). -/
theorem vdc_jackson_a (w : ℤ → ℂ) (a : ℤ) (J K S : ℕ) (_hK : 1 ≤ K) (hS : 1 ≤ S)
    (hw : ∀ j, j ∉ Ico a (a + J) → w j = 0) :
    ‖∑ j ∈ Ico a (a + J), w j‖ ^ 2 ≤
      ((J + K * (S - 1) : ℕ) : ℝ) / S * (fejerCorr w (Ico a (a + J)) K S).re ∧
    (fejerCorr w (Ico a (a + J)) K S).im = 0 :=
  ⟨vdc_step w a J K S hS hw, (vdc_step_nonneg w a J K S hS hw).1⟩

/-- The inner correlation over `[a, a+J)` equals the correlation over any larger window: so
`fejerCorr` is the paper's sum over all `j ∈ ℤ`. -/
theorem corr_eq_of_support (w : ℤ → ℂ) (I I' : Finset ℤ) (hII' : I ⊆ I')
    (hw : ∀ j, j ∉ I → w j = 0) (h : ℤ) : corr w I h = corr w I' h := by
  unfold corr
  apply Finset.sum_subset hII'
  intro j _ hj
  rw [hw j hj, map_zero, mul_zero]

/-! ## Part 1 (b): the Jackson kernel -/

/-- `S_J(θ) = Σ_{k<J} e(kθ)`. -/
noncomputable def Sg (J : ℕ) (θ : ℝ) : ℂ := ∑ k ∈ range J, eC (k * θ)

theorem norm_eC_sub_one (x : ℝ) : ‖eC x - 1‖ = 2 * |Real.sin (Real.pi * x)| := by
  have he : eC x = Complex.exp (Complex.I * ((2 * Real.pi * x : ℝ) : ℂ)) := by
    unfold eC; congr 1; push_cast; ring
  rw [he, Complex.norm_exp_I_mul_ofReal_sub_one, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    show 2 * Real.pi * x / 2 = Real.pi * x by ring]
  norm_num

theorem Sg_mul (J : ℕ) (θ : ℝ) : Sg J θ * (eC θ - 1) = eC (J * θ) - 1 := by
  unfold Sg
  have : ∀ k ∈ range J, eC (k * θ) = eC θ ^ k := fun k _ => eC_natMul k θ
  rw [sum_congr rfl this, geom_sum_mul, eC_natMul]

/-- The Fejér kernel as the paper defines it: `F_J(t) = J^{-1}(sin(πJt/N₀)/sin(πt/N₀))²`,
`F_J(t) = J` at `t ≡ 0 (mod N₀)`. -/
noncomputable def FJ (N0 J : ℕ) (t : ℤ) : ℝ :=
  if (N0 : ℤ) ∣ t then J
  else (1 / J) * (Real.sin (Real.pi * J * t / N0) / Real.sin (Real.pi * t / N0)) ^ 2

/-- `F_J(t) = |S_J(t/N₀)|²/J`. -/
theorem FJ_eq (N0 J : ℕ) (hN0 : 1 ≤ N0) (t : ℤ) :
    FJ N0 J t = ‖Sg J (t / N0)‖ ^ 2 / J := by
  unfold FJ
  split_ifs with h
  · obtain ⟨m, rfl⟩ := h
    have hS : Sg J (((N0 : ℤ) * m : ℤ) / N0 : ℝ) = J := by
      unfold Sg
      have : ∀ k ∈ range J, eC (k * ((((N0 : ℤ) * m : ℤ) : ℝ) / N0)) = 1 := by
        intro k _
        have hN : (N0 : ℝ) ≠ 0 := by positivity
        rw [show (k : ℝ) * ((((N0 : ℤ) * m : ℤ) : ℝ) / N0) = ((k * m : ℤ) : ℝ) by
          push_cast; field_simp]
        exact eC_intCast _
      rw [sum_congr rfl this]; simp
    rw [hS, Complex.norm_natCast]
    rcases Nat.eq_zero_or_pos J with hJ | hJ
    · subst hJ; simp
    · field_simp
  · set θ : ℝ := t / N0 with hθ
    have hs : Real.sin (Real.pi * θ) ≠ 0 := by
      intro h0
      rw [Real.sin_eq_zero_iff] at h0
      obtain ⟨m, hm⟩ := h0
      apply h
      refine ⟨m, ?_⟩
      have hN : (N0 : ℝ) ≠ 0 := by positivity
      have : (m : ℝ) = t / N0 := by
        have := hm; rw [hθ] at this
        field_simp at this ⊢
        nlinarith [Real.pi_pos]
      have h2 : (t : ℝ) = N0 * m := by rw [this]; field_simp
      exact_mod_cast h2
    have key := congrArg norm (Sg_mul J θ)
    rw [norm_mul, norm_eC_sub_one, norm_eC_sub_one] at key
    have hpos : 0 < |Real.sin (Real.pi * θ)| := abs_pos.mpr hs
    have hS : ‖Sg J θ‖ = |Real.sin (Real.pi * (J * θ))| / |Real.sin (Real.pi * θ)| := by
      rw [eq_div_iff hpos.ne']; linarith
    rw [hS]; simp only [div_pow, sq_abs]
    rw [show Real.pi * J * t / N0 = Real.pi * (J * θ) by rw [hθ]; ring,
      show Real.pi * t / N0 = Real.pi * θ by rw [hθ]; ring]
    ring

/-! ### Counting lemmas -/

theorem sum_ind (J : ℕ) (c : ℤ) :
    ∑ k ∈ range J, (if (k : ℤ) = c then (1 : ℤ) else 0) = if 0 ≤ c ∧ c < J then 1 else 0 := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [sum_range_succ, ih]
    push_cast
    split_ifs <;> omega

theorem pair_count (J : ℕ) (d : ℤ) :
    ∑ k ∈ range J, ∑ l ∈ range J, (if d + k - l = 0 then (1 : ℤ) else 0) = max 0 (J - |d|) := by
  induction J with
  | zero => simp
  | succ J ih =>
    have h1 : ∀ k ∈ range (J + 1), ∑ l ∈ range (J + 1), (if d + k - l = 0 then (1 : ℤ) else 0) =
        ∑ l ∈ range J, (if d + k - l = 0 then (1 : ℤ) else 0) +
          (if d + k - J = 0 then 1 else 0) := by
      intro k _; rw [sum_range_succ]
    rw [sum_congr rfl h1, sum_add_distrib, sum_range_succ, sum_range_succ (fun k => if d + (k:ℤ) - J = 0 then (1:ℤ) else 0), ih]
    have hA : ∑ l ∈ range J, (if d + ((J : ℕ) : ℤ) - l = 0 then (1 : ℤ) else 0) =
        if 0 ≤ d + J ∧ d + J < J then 1 else 0 := by
      rw [← sum_ind]; apply sum_congr rfl; intro l _; congr 1; apply propext; omega
    have hB : ∑ k ∈ range J, (if d + (k : ℤ) - J = 0 then (1 : ℤ) else 0) =
        if 0 ≤ J - d ∧ J - d < J then 1 else 0 := by
      rw [← sum_ind]; apply sum_congr rfl; intro l _; congr 1; apply propext; omega
    rw [hA, hB]
    push_cast
    rcases le_total 0 d with hd | hd
    · rw [abs_of_nonneg hd]; split_ifs <;> omega
    · rw [abs_of_nonpos hd]; split_ifs <;> omega

theorem sum_abs_row (J : ℕ) : 2 * ∑ k ∈ range J, |(k : ℤ) - J| = J * (J + 1) := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [sum_range_succ]
    have : ∀ k ∈ range J, |(k : ℤ) - ((J + 1 : ℕ) : ℤ)| = |(k : ℤ) - J| + 1 := by
      intro k hk
      simp only [mem_range] at hk
      rw [abs_of_nonpos (by push_cast; omega), abs_of_nonpos (by omega)]; push_cast; ring
    rw [sum_congr rfl this, sum_add_distrib]
    simp only [sum_const, card_range, nsmul_eq_mul, mul_one]
    rw [abs_of_nonpos (by push_cast; omega)]
    push_cast
    linear_combination ih

theorem sum_abs_diff (J : ℕ) :
    3 * ∑ k ∈ range J, ∑ l ∈ range J, |(k : ℤ) - l| = (J : ℤ) ^ 3 - J := by
  induction J with
  | zero => simp
  | succ J ih =>
    have h1 : ∀ k ∈ range (J + 1), ∑ l ∈ range (J + 1), |(k : ℤ) - l| =
        ∑ l ∈ range J, |(k : ℤ) - l| + |(k : ℤ) - J| := by
      intro k _; rw [sum_range_succ]
    rw [sum_congr rfl h1, sum_add_distrib, sum_range_succ, sum_range_succ (fun k => |(k : ℤ) - J|)]
    have hsym : ∑ l ∈ range J, |((J : ℕ) : ℤ) - l| = ∑ k ∈ range J, |(k : ℤ) - J| := by
      apply sum_congr rfl; intro k _; rw [abs_sub_comm]
    have hr := sum_abs_row J
    rw [hsym]
    push_cast
    simp only [sub_self, abs_zero, add_zero]
    nlinarith [ih, hr]

/-- `#{(k,l,k',l') ∈ [0,J)⁴ : k - l + k' - l' = 0}`, times `3`, is `2J³ + J`. -/
theorem quad_count (J : ℕ) :
    3 * ∑ k ∈ range J, ∑ l ∈ range J, ∑ k' ∈ range J, ∑ l' ∈ range J,
      (if (k : ℤ) - l + k' - l' = 0 then (1 : ℤ) else 0) = 2 * (J : ℤ) ^ 3 + J := by
  have h : ∀ k ∈ range J, ∀ l ∈ range J, ∑ k' ∈ range J, ∑ l' ∈ range J,
      (if (k : ℤ) - l + k' - l' = 0 then (1 : ℤ) else 0) = J - |(k : ℤ) - l| := by
    intro k hk l hl
    simp only [mem_range] at hk hl
    rw [pair_count]
    have : |(k : ℤ) - l| ≤ J := by
      rw [abs_le]; constructor <;> omega
    omega
  rw [sum_congr rfl (fun k hk => sum_congr rfl (h k hk))]
  simp only [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
  rw [mul_sub, sum_abs_diff]
  ring

/-! ### Orthogonality and the Fourier transform of `F_J²` -/

theorem sin_ne_zero_of_not_dvd (N0 : ℕ) (hN0 : 1 ≤ N0) (m : ℤ) (h : ¬ (N0 : ℤ) ∣ m) :
    Real.sin (Real.pi * (m / N0)) ≠ 0 := by
  intro h0
  rw [Real.sin_eq_zero_iff] at h0
  obtain ⟨c, hc⟩ := h0
  apply h
  refine ⟨c, ?_⟩
  have hN : (N0 : ℝ) ≠ 0 := by positivity
  have h2 : (m : ℝ) = N0 * c := by
    field_simp at hc
    nlinarith [Real.pi_pos]
  exact_mod_cast h2

theorem orth (N0 : ℕ) (hN0 : 1 ≤ N0) (m : ℤ) :
    ∑ t ∈ range N0, eC (m * t / N0) = if (N0 : ℤ) ∣ m then (N0 : ℂ) else 0 := by
  have hN : (N0 : ℝ) ≠ 0 := by positivity
  have hpow : ∀ t ∈ range N0, eC (m * t / N0) = eC (m / N0) ^ t := by
    intro t _; rw [← eC_natMul]; congr 1; ring
  rw [sum_congr rfl hpow]
  split_ifs with h
  · obtain ⟨c, hc⟩ := h
    have : eC (m / N0) = 1 := by
      rw [show (m : ℝ) / N0 = (c : ℤ) by rw [hc]; push_cast; field_simp]
      exact eC_intCast c
    rw [this]; simp
  · have hne : eC (m / N0) - 1 ≠ 0 := by
      intro h0
      have := congrArg norm h0
      rw [norm_eC_sub_one, norm_zero] at this
      exact sin_ne_zero_of_not_dvd N0 hN0 m h (by
        have : |Real.sin (Real.pi * (m / N0))| = 0 := by linarith
        exact abs_eq_zero.mp this)
    have hgeom := geom_sum_mul (eC (m / N0)) N0
    rw [← eC_natMul, show (N0 : ℝ) * (m / N0) = (m : ℤ) by field_simp, eC_intCast, sub_self]
      at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right hne

theorem normsq_Sg (J : ℕ) (θ : ℝ) :
    ((‖Sg J θ‖ ^ 2 : ℝ) : ℂ) = ∑ k ∈ range J, ∑ l ∈ range J, eC (((k : ℝ) - l) * θ) := by
  have hm := Complex.mul_conj (Sg J θ)
  rw [Complex.normSq_eq_norm_sq] at hm
  rw [← hm]
  unfold Sg
  rw [map_sum, sum_mul_sum]
  apply sum_congr rfl; intro k _; apply sum_congr rfl; intro l _
  rw [conj_eC, ← eC_add]; congr 1; ring

/-- The count `#{(k,l,k',l') ∈ [0,J)⁴ : N₀ ∣ k - l + k' - l' - h}`. -/
def cnt (N0 J : ℕ) (h : ℤ) : ℤ :=
  ∑ k ∈ range J, ∑ l ∈ range J, ∑ k' ∈ range J, ∑ l' ∈ range J,
    (if (N0 : ℤ) ∣ ((k : ℤ) - l + k' - l' - h) then 1 else 0)

theorem FJ_sq_fourier (N0 J : ℕ) (hN0 : 1 ≤ N0) (hJ : 1 ≤ J) (h : ℤ) :
    ∑ t ∈ range N0, ((FJ N0 J t ^ 2 : ℝ) : ℂ) * eC (-(h * t) / N0) =
      ((N0 : ℝ) / J ^ 2 : ℝ) * (cnt N0 J h : ℂ) := by
  have hN : (N0 : ℝ) ≠ 0 := by positivity
  have hJ' : (J : ℝ) ≠ 0 := by positivity
  have hF : ∀ t : ℕ, ((FJ N0 J t ^ 2 : ℝ) : ℂ) * eC (-(h * t) / N0) =
      ((1 / J ^ 2 : ℝ) : ℂ) * ∑ k ∈ range J, ∑ l ∈ range J, ∑ k' ∈ range J, ∑ l' ∈ range J,
        eC ((((k : ℤ) - l + k' - l' - h : ℤ) : ℝ) * t / N0) := by
    intro t
    rw [FJ_eq N0 J hN0, div_pow, show (‖Sg J ((t : ℤ) / N0)‖ ^ 2) ^ 2 / (J : ℝ) ^ 2 =
      (1 / J ^ 2) * (‖Sg J ((t : ℤ) / N0)‖ ^ 2 * ‖Sg J ((t : ℤ) / N0)‖ ^ 2) by ring]
    rw [Complex.ofReal_mul, Complex.ofReal_mul, normsq_Sg]
    simp only [sum_mul, mul_sum]
    apply sum_congr rfl; intro k _; apply sum_congr rfl; intro l _
    apply sum_congr rfl; intro k' _; apply sum_congr rfl; intro l' _
    rw [show ((((k : ℤ) - l + k' - l' - h : ℤ) : ℝ) * t / N0) =
      ((k : ℝ) - l) * ((t : ℤ) / N0) + (((k' : ℝ) - l') * ((t : ℤ) / N0) + (-(h * t) / N0)) by
        push_cast; ring, eC_add, eC_add]
    ring
  rw [sum_congr rfl (fun t _ => hF t), ← mul_sum]
  have hswap : ∑ t ∈ range N0, ∑ k ∈ range J, ∑ l ∈ range J, ∑ k' ∈ range J, ∑ l' ∈ range J,
        eC ((((k : ℤ) - l + k' - l' - h : ℤ) : ℝ) * t / N0) =
      ∑ k ∈ range J, ∑ l ∈ range J, ∑ k' ∈ range J, ∑ l' ∈ range J,
        ∑ t ∈ range N0, eC ((((k : ℤ) - l + k' - l' - h : ℤ) : ℝ) * t / N0) := by
    rw [sum_comm]; apply sum_congr rfl; intro k _
    rw [sum_comm]; apply sum_congr rfl; intro l _
    rw [sum_comm]; apply sum_congr rfl; intro k' _
    rw [sum_comm]
  rw [hswap]
  simp only [orth N0 hN0]
  unfold cnt
  push_cast
  simp only [mul_sum]
  apply sum_congr rfl; intro k _; apply sum_congr rfl; intro l _
  apply sum_congr rfl; intro k' _; apply sum_congr rfl; intro l' _
  split_ifs <;> simp [div_eq_mul_inv, mul_comm]

/-! ### The normalized squared Fejér kernel -/

/-- `Σ_{t mod N₀} F_J(t)²`. -/
noncomputable def Zn (N0 J : ℕ) : ℝ := ∑ t ∈ range N0, FJ N0 J t ^ 2

/-- The Jackson kernel `K_J(t) = c_J F_J(t)²` with `c_J = 1/Σ_t F_J(t)²`. -/
noncomputable def KJ (N0 J : ℕ) (t : ℤ) : ℝ := FJ N0 J t ^ 2 / Zn N0 J

/-- `K̃_J(h) = Σ_{t mod N₀} K_J(t) e(-ht/N₀)`. -/
noncomputable def Ktil (N0 J : ℕ) (h : ℤ) : ℂ :=
  ∑ t ∈ range N0, ((KJ N0 J t : ℝ) : ℂ) * eC (-(h * t) / N0)

theorem cnt_nonneg (N0 J : ℕ) (h : ℤ) : 0 ≤ cnt N0 J h := by
  unfold cnt
  apply sum_nonneg; intro _ _; apply sum_nonneg; intro _ _; apply sum_nonneg; intro _ _
  apply sum_nonneg; intro _ _; split_ifs <;> norm_num

theorem cnt_zero_ge (N0 J : ℕ) : 2 * (J : ℤ) ^ 3 + J ≤ 3 * cnt N0 J 0 := by
  rw [← quad_count]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  unfold cnt
  apply sum_le_sum; intro _ _; apply sum_le_sum; intro _ _; apply sum_le_sum; intro _ _
  apply sum_le_sum; intro _ _
  split_ifs with h1 h2 <;> norm_num
  exact h2 (by rw [h1]; simp)

theorem Zn_eq (N0 J : ℕ) (hN0 : 1 ≤ N0) (hJ : 1 ≤ J) :
    Zn N0 J = (N0 : ℝ) / J ^ 2 * cnt N0 J 0 := by
  have h := FJ_sq_fourier N0 J hN0 hJ 0
  simp only [Int.cast_zero, zero_mul, neg_zero, zero_div, eC_zero, mul_one] at h
  unfold Zn
  apply Complex.ofReal_injective
  push_cast at h ⊢
  exact h

theorem Zn_ge (N0 J : ℕ) (hN0 : 1 ≤ N0) (hJ : 1 ≤ J) : 2 / 3 * (N0 : ℝ) * J ≤ Zn N0 J := by
  rw [Zn_eq N0 J hN0 hJ]
  have hc := cnt_zero_ge N0 J
  have hc' : 2 * (J : ℝ) ^ 3 + J ≤ 3 * cnt N0 J 0 := by exact_mod_cast hc
  have hJp : (0 : ℝ) < J := by exact_mod_cast hJ
  have hNp : (0 : ℝ) < N0 := by exact_mod_cast hN0
  rw [show (N0 : ℝ) / J ^ 2 * cnt N0 J 0 = N0 * cnt N0 J 0 / J ^ 2 by ring,
    le_div_iff₀ (by positivity)]
  nlinarith [mul_pos hNp hJp]

theorem Zn_pos (N0 J : ℕ) (hN0 : 1 ≤ N0) (hJ : 1 ≤ J) : 0 < Zn N0 J :=
  lt_of_lt_of_le (by have : (0:ℝ) < N0 := by exact_mod_cast hN0
                     have : (0:ℝ) < J := by exact_mod_cast hJ
                     positivity) (Zn_ge N0 J hN0 hJ)

theorem Ktil_eq (N0 J : ℕ) (hN0 : 1 ≤ N0) (hJ : 1 ≤ J) (h : ℤ) :
    Ktil N0 J h = ((cnt N0 J h / cnt N0 J 0 : ℝ) : ℂ) := by
  unfold Ktil KJ
  have hZ := Zn_pos N0 J hN0 hJ
  have hs : ∀ t ∈ range N0, (((FJ N0 J t ^ 2 / Zn N0 J : ℝ)) : ℂ) * eC (-(h * t) / N0) =
      ((1 / Zn N0 J : ℝ) : ℂ) * (((FJ N0 J t ^ 2 : ℝ) : ℂ) * eC (-(h * t) / N0)) := by
    intro t _; push_cast; ring
  rw [sum_congr rfl hs, ← mul_sum, FJ_sq_fourier N0 J hN0 hJ h, Zn_eq N0 J hN0 hJ]
  have hc0 : (0 : ℝ) < cnt N0 J 0 := by
    have := cnt_zero_ge N0 J
    have : (0 : ℤ) < cnt N0 J 0 := by nlinarith [pow_pos (show (0:ℤ) < J by exact_mod_cast hJ) 3]
    exact_mod_cast this
  have hNp : (0 : ℝ) < N0 := by exact_mod_cast hN0
  have hJp : (0 : ℝ) < J := by exact_mod_cast hJ
  push_cast
  have hN' : (N0 : ℂ) ≠ 0 := by exact_mod_cast hNp.ne'
  have hJ'' : (J : ℂ) ≠ 0 := by exact_mod_cast hJp.ne'
  have hc' : (cnt N0 J 0 : ℂ) ≠ 0 := by exact_mod_cast hc0.ne'
  field_simp

theorem cnt_eq_zero (N0 J : ℕ) (hJ : 4 * J < N0) (h : ℤ) (h1 : 2 * (J : ℤ) ≤ |h|)
    (h2 : 2 * |h| ≤ N0) : cnt N0 J h = 0 := by
  unfold cnt
  apply sum_eq_zero; intro k hk; apply sum_eq_zero; intro l hl
  apply sum_eq_zero; intro k' hk'; apply sum_eq_zero; intro l' hl'
  simp only [mem_range] at hk hl hk' hl'
  simp only [ite_eq_right_iff, one_ne_zero, imp_false]
  rintro ⟨c, hc⟩
  rcases lt_trichotomy c 0 with hc0 | hc0 | hc0
  · have : (N0 : ℤ) * c ≤ -(N0 : ℤ) := by nlinarith
    rcases abs_cases h with ⟨ha, _⟩ | ⟨ha, _⟩ <;> omega
  · subst hc0
    rcases abs_cases h with ⟨ha, _⟩ | ⟨ha, _⟩ <;> omega
  · have : (N0 : ℤ) ≤ (N0 : ℤ) * c := by nlinarith
    rcases abs_cases h with ⟨ha, _⟩ | ⟨ha, _⟩ <;> omega

/-! ### The tail of the Jackson kernel -/

theorem sin_lower (N0 : ℕ) (t : ℤ) (h2 : 2 * |t| ≤ N0) (hN0 : 1 ≤ N0) :
    2 * |(t : ℝ)| / N0 ≤ |Real.sin (Real.pi * t / N0)| := by
  have hNp : (0 : ℝ) < N0 := by exact_mod_cast hN0
  have h2' : 2 * |(t : ℝ)| ≤ N0 := by exact_mod_cast h2
  rcases le_total 0 t with ht | ht
  · have ht' : (0 : ℝ) ≤ t := by exact_mod_cast ht
    rw [abs_of_nonneg ht'] at h2' ⊢
    have hx : Real.pi * t / N0 ≤ Real.pi / 2 := by
      rw [div_le_div_iff₀ hNp (by norm_num)]; nlinarith [Real.pi_pos]
    have h1 := Real.mul_le_sin (x := Real.pi * t / N0) (by positivity) hx
    have : 2 / Real.pi * (Real.pi * t / N0) = 2 * t / N0 := by field_simp
    rw [this] at h1
    exact le_trans h1 (le_abs_self _)
  · have ht' : (t : ℝ) ≤ 0 := by exact_mod_cast ht
    rw [abs_of_nonpos ht'] at h2' ⊢
    have hx : Real.pi * (-t) / N0 ≤ Real.pi / 2 := by
      rw [div_le_div_iff₀ hNp (by norm_num)]; nlinarith [Real.pi_pos]
    have h1 := Real.mul_le_sin (x := Real.pi * (-t) / N0)
      (div_nonneg (mul_nonneg Real.pi_pos.le (by linarith)) hNp.le) hx
    have : 2 / Real.pi * (Real.pi * (-t) / N0) = 2 * (-t) / N0 := by field_simp
    rw [this, show Real.pi * (-(t : ℝ)) / N0 = -(Real.pi * t / N0) by ring, Real.sin_neg] at h1
    exact le_trans h1 (neg_le_abs _)

theorem FJ_le (N0 J : ℕ) (hN0 : 1 ≤ N0) (hJ : 1 ≤ J) (t : ℤ) (h1 : 1 ≤ |t|)
    (h2 : 2 * |t| ≤ N0) : FJ N0 J t ≤ (N0 : ℝ) ^ 2 / (4 * J * (t : ℝ) ^ 2) := by
  have hndvd : ¬ (N0 : ℤ) ∣ t := by
    rintro ⟨c, hc⟩
    rcases lt_trichotomy c 0 with hc0 | hc0 | hc0
    · have : (N0 : ℤ) * c ≤ -(N0 : ℤ) := by nlinarith
      rcases abs_cases t with ⟨ha, _⟩ | ⟨ha, _⟩ <;> omega
    · subst hc0; rcases abs_cases t with ⟨ha, _⟩ | ⟨ha, _⟩ <;> omega
    · have : (N0 : ℤ) ≤ (N0 : ℤ) * c := by nlinarith
      rcases abs_cases t with ⟨ha, _⟩ | ⟨ha, _⟩ <;> omega
  unfold FJ
  simp only [hndvd, ite_false]
  have hNp : (0 : ℝ) < N0 := by exact_mod_cast hN0
  have hJp : (0 : ℝ) < J := by exact_mod_cast hJ
  have ht1 : (1 : ℝ) ≤ |(t : ℝ)| := by exact_mod_cast h1
  have hb := sin_lower N0 t h2 hN0
  have hbpos : 0 < 2 * |(t : ℝ)| / N0 := by positivity
  have ha : Real.sin (Real.pi * J * t / N0) ^ 2 ≤ 1 := by
    rw [sq_le_one_iff_abs_le_one]; exact Real.abs_sin_le_one _
  have hb2 : (2 * |(t : ℝ)| / N0) ^ 2 ≤ Real.sin (Real.pi * t / N0) ^ 2 := by
    rw [← sq_abs (Real.sin _)]; exact pow_le_pow_left₀ hbpos.le hb 2
  have hsq : (2 * |(t : ℝ)| / N0) ^ 2 = 4 * (t : ℝ) ^ 2 / N0 ^ 2 := by
    rw [div_pow, mul_pow, sq_abs]; ring
  rw [hsq] at hb2
  have htp : 0 < (t : ℝ) ^ 2 := by nlinarith [sq_abs (t : ℝ)]
  have hspos : 0 < Real.sin (Real.pi * t / N0) ^ 2 :=
    lt_of_lt_of_le (div_pos (by linarith) (by positivity)) hb2
  rw [div_pow, show (1 : ℝ) / J * (Real.sin (Real.pi * J * t / N0) ^ 2 /
      Real.sin (Real.pi * t / N0) ^ 2) = Real.sin (Real.pi * J * t / N0) ^ 2 /
      (J * Real.sin (Real.pi * t / N0) ^ 2) by field_simp]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have : 4 * (t : ℝ) ^ 2 ≤ N0 ^ 2 * Real.sin (Real.pi * t / N0) ^ 2 := by
    rw [div_le_iff₀ (by positivity)] at hb2; linarith
  nlinarith [mul_le_mul_of_nonneg_right ha (by positivity : (0:ℝ) ≤ 4 * J * (t : ℝ) ^ 2),
    mul_le_mul_of_nonneg_left this hJp.le]

theorem sum_inv_pow4_le (T : ℕ) (hT : 1 ≤ T) (M : ℕ) (hM : T ≤ M) :
    ∑ m ∈ Icc T M, 1 / (m : ℝ) ^ 4 ≤ 1 / (T : ℝ) ^ 4 + 1 / (3 * (T : ℝ) ^ 3) -
      1 / (3 * (M : ℝ) ^ 3) := by
  induction M, hM using Nat.le_induction with
  | base => simp
  | succ M hTM ih =>
    rw [sum_Icc_succ_top (by omega)]
    have hMp : (1 : ℝ) ≤ M := by exact_mod_cast le_trans hT hTM
    have step : 1 / ((M + 1 : ℕ) : ℝ) ^ 4 ≤ 1 / (3 * (M : ℝ) ^ 3) -
        1 / (3 * ((M + 1 : ℕ) : ℝ) ^ 3) := by
      push_cast
      rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
        (by positivity)]
      nlinarith [pow_pos (show (0:ℝ) < M by linarith) 3, pow_pos (show (0:ℝ) < M by linarith) 4,
        pow_pos (show (0:ℝ) < M by linarith) 5, pow_pos (show (0:ℝ) < M by linarith) 6,
        pow_pos (show (0:ℝ) < M by linarith) 7, pow_pos (show (0:ℝ) < M by linarith) 2]
    linarith

theorem sum_int_inv_pow4 (T N0 : ℕ) (hT : 1 ≤ T) (A : Finset ℤ)
    (hA : ∀ t ∈ A, (T : ℤ) ≤ |t| ∧ |t| ≤ N0) :
    ∑ t ∈ A, 1 / (t : ℝ) ^ 4 ≤ 2 * (1 / (T : ℝ) ^ 4 + 1 / (3 * (T : ℝ) ^ 3)) := by
  have hf : ∀ t : ℤ, 0 ≤ 1 / (t : ℝ) ^ 4 := fun t => by positivity
  have hsub : A ⊆ Icc (T : ℤ) N0 ∪ Icc (-(N0 : ℤ)) (-T) := by
    intro t ht
    obtain ⟨h1, h2⟩ := hA t ht
    simp only [mem_union, mem_Icc]
    rcases abs_cases t with ⟨ha, _⟩ | ⟨ha, _⟩ <;> omega
  have hpos : ∑ t ∈ Icc (T : ℤ) N0, 1 / (t : ℝ) ^ 4 = ∑ m ∈ Icc T N0, 1 / (m : ℝ) ^ 4 := by
    apply sum_nbij' (i := fun t : ℤ => t.toNat) (j := fun m : ℕ => (m : ℤ))
    · intro t ht; simp only [mem_Icc] at ht ⊢; omega
    · intro m hm; simp only [mem_Icc] at hm ⊢; omega
    · intro t ht; simp only [mem_Icc] at ht; omega
    · intro m _; simp
    · intro t ht
      simp only [mem_Icc] at ht
      have : ((t.toNat : ℕ) : ℤ) = t := by omega
      have h' : ((t.toNat : ℕ) : ℝ) = (t : ℝ) := by exact_mod_cast this
      rw [h']
  have hneg : ∑ t ∈ Icc (-(N0 : ℤ)) (-T), 1 / (t : ℝ) ^ 4 = ∑ m ∈ Icc T N0, 1 / (m : ℝ) ^ 4 := by
    apply sum_nbij' (i := fun t : ℤ => (-t).toNat) (j := fun m : ℕ => -(m : ℤ))
    · intro t ht; simp only [mem_Icc] at ht ⊢; omega
    · intro m hm; simp only [mem_Icc] at hm ⊢; omega
    · intro t ht; simp only [mem_Icc] at ht; omega
    · intro m _; simp
    · intro t ht
      simp only [mem_Icc] at ht
      have : (((-t).toNat : ℕ) : ℤ) = -t := by omega
      have h' : (((-t).toNat : ℕ) : ℝ) = -(t : ℝ) := by exact_mod_cast this
      rw [h']; ring
  calc ∑ t ∈ A, 1 / (t : ℝ) ^ 4
      ≤ ∑ t ∈ Icc (T : ℤ) N0 ∪ Icc (-(N0 : ℤ)) (-T), 1 / (t : ℝ) ^ 4 :=
        sum_le_sum_of_subset_of_nonneg hsub (fun t _ _ => hf t)
    _ ≤ ∑ t ∈ Icc (T : ℤ) N0, 1 / (t : ℝ) ^ 4 + ∑ t ∈ Icc (-(N0 : ℤ)) (-T), 1 / (t : ℝ) ^ 4 :=
        le_of_eq (sum_union (disjoint_left.mpr (fun a h1 h2 => by
          simp only [mem_Icc] at h1 h2; omega)))
    _ ≤ _ := by
        rw [hpos, hneg]
        rcases le_or_gt T N0 with hTN | hTN
        · have := sum_inv_pow4_le T hT N0 hTN
          have h3 : 0 ≤ 1 / (3 * (N0 : ℝ) ^ 3) := by positivity
          linarith
        · rw [Icc_eq_empty (by omega), sum_empty]
          have : (0 : ℝ) ≤ 1 / (T : ℝ) ^ 4 + 1 / (3 * (T : ℝ) ^ 3) := by positivity
          linarith

theorem FJ_nonneg (N0 J : ℕ) (hN0 : 1 ≤ N0) (t : ℤ) : 0 ≤ FJ N0 J t := by
  rw [FJ_eq N0 J hN0]; positivity

/-- `c_J ≤ 3/(2 N₀ J)`. -/
theorem cJ_le (N0 J : ℕ) (hN0 : 1 ≤ N0) (hJ : 1 ≤ J) :
    1 / Zn N0 J ≤ 3 / (2 * N0 * J) := by
  have h := Zn_ge N0 J hN0 hJ
  have : (0 : ℝ) < N0 := by exact_mod_cast hN0
  have : (0 : ℝ) < J := by exact_mod_cast hJ
  rw [div_le_div_iff₀ (Zn_pos N0 J hN0 hJ) (by positivity)]
  linarith

theorem KJ_le (N0 J : ℕ) (hN0 : 1 ≤ N0) (hJ : 1 ≤ J) (t : ℤ) (h1 : 1 ≤ |t|)
    (h2 : 2 * |t| ≤ N0) : KJ N0 J t ≤ 3 * (N0 : ℝ) ^ 3 / (32 * J ^ 3) * (1 / (t : ℝ) ^ 4) := by
  have hNp : (0 : ℝ) < N0 := by exact_mod_cast hN0
  have hJp : (0 : ℝ) < J := by exact_mod_cast hJ
  have ht1 : (1 : ℝ) ≤ |(t : ℝ)| := by exact_mod_cast h1
  have htp : 0 < (t : ℝ) ^ 2 := by nlinarith [sq_abs (t : ℝ)]
  have hF := FJ_le N0 J hN0 hJ t h1 h2
  have hF0 := FJ_nonneg N0 J hN0 t
  have hF2 : FJ N0 J t ^ 2 ≤ ((N0 : ℝ) ^ 2 / (4 * J * (t : ℝ) ^ 2)) ^ 2 :=
    pow_le_pow_left₀ hF0 hF 2
  have hc := cJ_le N0 J hN0 hJ
  unfold KJ
  rw [div_eq_mul_one_div]
  calc FJ N0 J t ^ 2 * (1 / Zn N0 J)
      ≤ ((N0 : ℝ) ^ 2 / (4 * J * (t : ℝ) ^ 2)) ^ 2 * (3 / (2 * N0 * J)) :=
        mul_le_mul hF2 hc (by have := Zn_pos N0 J hN0 hJ; positivity) (by positivity)
    _ = 3 * (N0 : ℝ) ^ 3 / (32 * J ^ 3) * (1 / (t : ℝ) ^ 4) := by
        field_simp; ring

/-- **Paper: D8 Section 6.1, Lemma `pviv-lem:vdc_jackson` (b).**
For integers `N₀ ≥ 8` and `1 ≤ J < N₀/4`, the normalized squared Fejér kernel
`K_J(t) = c_J F_J(t)²` on `ℤ/N₀` (with `F_J` as in the paper, `FJ`, and `c_J` fixed by
`Σ_{t mod N₀} K_J(t) = 1`):
* is non-negative and sums to `1` over a period;
* has `K̃_J(h) = Σ_t K_J(t) e(-ht/N₀)` real with `0 ≤ K̃_J(h) ≤ 1`;
* has `K̃_J(h) = 0` for `2J ≤ |h| ≤ N₀/2`;
* has tail `Σ_{T ≤ |t| ≤ N₀/2} K_J(t) ≤ (1/6)(N₀/(JT))³` for integers `2 ≤ T ≤ N₀/2`.
The tail sum runs over the integers `t` with `T ≤ |t|`, `2|t| ≤ N₀`; for even `N₀` it counts the
residue `N₀/2` twice, so it is at least the sum over residues (the statement is if anything
stronger). Also `c_J ≤ 3/(2N₀J)` (`cJ_le`). Fully covered, for integer `T`. -/
theorem vdc_jackson_b (N0 J : ℕ) (hN0 : 8 ≤ N0) (hJ1 : 1 ≤ J) (hJ : 4 * J < N0) :
    (∀ t, 0 ≤ KJ N0 J t) ∧
    ∑ t ∈ range N0, KJ N0 J t = 1 ∧
    (∀ h : ℤ, ∃ r : ℝ, Ktil N0 J h = r ∧ 0 ≤ r ∧ r ≤ 1) ∧
    (∀ h : ℤ, 2 * (J : ℤ) ≤ |h| → 2 * |h| ≤ N0 → Ktil N0 J h = 0) ∧
    (∀ T : ℕ, 2 ≤ T → 2 * T ≤ N0 →
      ∑ t ∈ (Icc (-(N0 : ℤ)) N0).filter (fun t => (T : ℤ) ≤ |t| ∧ 2 * |t| ≤ N0), KJ N0 J t ≤
        1 / 6 * ((N0 : ℝ) / (J * T)) ^ 3) := by
  have hN1 : 1 ≤ N0 := by omega
  have hZ := Zn_pos N0 J hN1 hJ1
  have hKnn : ∀ t, 0 ≤ KJ N0 J t := fun t => by unfold KJ; positivity
  have hsum : ∑ t ∈ range N0, KJ N0 J t = 1 := by
    unfold KJ; rw [← sum_div]; exact div_self hZ.ne'
  refine ⟨hKnn, hsum, ?_, ?_, ?_⟩
  · intro h
    refine ⟨cnt N0 J h / cnt N0 J 0, Ktil_eq N0 J hN1 hJ1 h, ?_, ?_⟩
    · have := cnt_nonneg N0 J h; have := cnt_nonneg N0 J 0
      have : (0 : ℝ) ≤ cnt N0 J h := by exact_mod_cast cnt_nonneg N0 J h
      have : (0 : ℝ) ≤ cnt N0 J 0 := by exact_mod_cast cnt_nonneg N0 J 0
      positivity
    · have hn : ‖Ktil N0 J h‖ ≤ 1 := by
        unfold Ktil
        calc ‖∑ t ∈ range N0, ((KJ N0 J t : ℝ) : ℂ) * eC (-(h * t) / N0)‖
            ≤ ∑ t ∈ range N0, ‖((KJ N0 J t : ℝ) : ℂ) * eC (-(h * t) / N0)‖ := norm_sum_le _ _
          _ = ∑ t ∈ range N0, KJ N0 J t := by
              apply sum_congr rfl; intro t _
              rw [norm_mul, norm_eC, mul_one, Complex.norm_real, Real.norm_eq_abs,
                abs_of_nonneg (hKnn t)]
          _ = 1 := hsum
      rw [Ktil_eq N0 J hN1 hJ1 h, Complex.norm_real, Real.norm_eq_abs] at hn
      exact le_trans (le_abs_self _) hn
  · intro h h1 h2
    rw [Ktil_eq N0 J hN1 hJ1 h, cnt_eq_zero N0 J hJ h h1 h2]; simp
  · intro T hT hTN
    set A := (Icc (-(N0 : ℤ)) N0).filter (fun t => (T : ℤ) ≤ |t| ∧ 2 * |t| ≤ N0)
    have hA : ∀ t ∈ A, (T : ℤ) ≤ |t| ∧ |t| ≤ N0 := by
      intro t ht; simp only [A, mem_filter] at ht; constructor <;> omega
    set C := 3 * (N0 : ℝ) ^ 3 / (32 * J ^ 3)
    have hle : ∑ t ∈ A, KJ N0 J t ≤ ∑ t ∈ A, C * (1 / (t : ℝ) ^ 4) := by
      apply sum_le_sum; intro t ht
      simp only [A, mem_filter] at ht
      exact KJ_le N0 J hN1 hJ1 t (by omega) ht.2.2
    rw [← mul_sum] at hle
    have h4 := sum_int_inv_pow4 T N0 (by omega) A hA
    have hNp : (0 : ℝ) < N0 := by exact_mod_cast hN1
    have hJp : (0 : ℝ) < J := by exact_mod_cast hJ1
    have hTp : (2 : ℝ) ≤ T := by exact_mod_cast hT
    have hCp : 0 ≤ C := by positivity
    have h5 : 2 * (1 / (T : ℝ) ^ 4 + 1 / (3 * (T : ℝ) ^ 3)) ≤ 5 / 3 * (1 / (T : ℝ) ^ 3) := by
      rw [show (T : ℝ) ^ 4 = T * T ^ 3 by ring]
      have : 1 / ((T : ℝ) * T ^ 3) ≤ 1 / 2 * (1 / (T : ℝ) ^ 3) := by
        rw [show (1 : ℝ) / 2 * (1 / (T : ℝ) ^ 3) = 1 / (2 * T ^ 3) by field_simp]
        apply one_div_le_one_div_of_le (by positivity)
        nlinarith [pow_pos (show (0:ℝ) < T by linarith) 3]
      have e : 1 / (3 * (T : ℝ) ^ 3) = 1 / 3 * (1 / (T : ℝ) ^ 3) := by field_simp
      rw [e]; linarith
    calc ∑ t ∈ A, KJ N0 J t ≤ C * ∑ t ∈ A, 1 / (t : ℝ) ^ 4 := hle
      _ ≤ C * (5 / 3 * (1 / (T : ℝ) ^ 3)) :=
          mul_le_mul_of_nonneg_left (le_trans h4 h5) hCp
      _ = 5 / 32 * ((N0 : ℝ) / (J * T)) ^ 3 := by simp only [C]; field_simp
      _ ≤ 1 / 6 * ((N0 : ℝ) / (J * T)) ^ 3 := by
          apply mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

/-! ## Part 2: Lemma `lem:wgW` (Windows), the transfer-matrix bound

### Trigonometric facts -/

theorem norm_one_add_eC (θ : ℝ) : ‖1 + eC θ‖ = 2 * |Real.cos (Real.pi * θ)| := by
  have h : 1 + eC θ = Complex.exp (((Real.pi * θ : ℝ) : ℂ) * Complex.I) *
      (2 * Complex.cos ((Real.pi * θ : ℝ) : ℂ)) := by
    rw [Complex.two_cos, mul_add, ← Complex.exp_add, ← Complex.exp_add]
    unfold eC
    rw [show ((Real.pi * θ : ℝ) : ℂ) * Complex.I + -((Real.pi * θ : ℝ) : ℂ) * Complex.I = 0 by ring,
      Complex.exp_zero, show ((Real.pi * θ : ℝ) : ℂ) * Complex.I + ((Real.pi * θ : ℝ) : ℂ) *
        Complex.I = 2 * Real.pi * Complex.I * θ by push_cast; ring]
    ring
  rw [h, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, ← Complex.ofReal_cos, norm_mul,
    Complex.norm_real, Real.norm_eq_abs]
  norm_num

theorem abs_cos_pi_eq (x : ℝ) : |Real.cos (Real.pi * x)| = Real.cos (Real.pi * dn x) := by
  have h1 : Real.pi * x = Real.pi * (x - round x) + (round x : ℤ) * Real.pi := by ring
  rw [h1, Real.cos_add_int_mul_pi, abs_mul, show |((-1 : ℝ)) ^ round x| = 1 by simp, one_mul]
  unfold dn
  rw [← Real.cos_abs (Real.pi * (x - round x)), abs_mul, abs_of_pos Real.pi_pos]
  apply abs_of_nonneg
  apply Real.cos_nonneg_of_mem_Icc
  have := abs_sub_round x
  constructor <;> nlinarith [Real.pi_pos, abs_nonneg (x - round x)]

/-- `1 - |cos πx| ≥ 4‖x‖²`. -/
theorem one_sub_abs_cos_ge (x : ℝ) : 4 * dn x ^ 2 ≤ 1 - |Real.cos (Real.pi * x)| := by
  rw [abs_cos_pi_eq]
  set u := dn x with hu
  have hu0 : 0 ≤ u := dn_nonneg x
  have hu1 : u ≤ 1 / 2 := abs_sub_round x
  -- concavity of sin on [0, π]: sin(πu/2) ≥ 2u · sin(π/4)
  have hconc := (strictConcaveOn_sin_Icc.concaveOn).2
    (show Real.pi / 4 ∈ Set.Icc 0 Real.pi by constructor <;> linarith [Real.pi_pos])
    (show (0 : ℝ) ∈ Set.Icc 0 Real.pi by constructor <;> linarith [Real.pi_pos])
    (show 0 ≤ 2 * u by linarith) (show 0 ≤ 1 - 2 * u by linarith) (by ring)
  simp only [smul_eq_mul, Real.sin_zero, mul_zero, add_zero, Real.sin_pi_div_four] at hconc
  have hs : Real.sqrt 2 * u ≤ Real.sin (Real.pi * u / 2) := by
    rw [show Real.pi * u / 2 = 2 * u * (Real.pi / 4) by ring]; linarith
  have hcos : Real.cos (Real.pi * u) = 1 - 2 * Real.sin (Real.pi * u / 2) ^ 2 := by
    have := Real.sin_sq_add_cos_sq (Real.pi * u / 2)
    have h2 : Real.cos (Real.pi * u) = Real.cos (2 * (Real.pi * u / 2)) := by ring_nf
    rw [h2, Real.cos_two_mul]; linarith
  have hsq : (Real.sqrt 2 * u) ^ 2 = 2 * u ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
  have h0 : 0 ≤ Real.sqrt 2 * u := by positivity
  have := pow_le_pow_left₀ h0 hs 2
  rw [hcos]; nlinarith

theorem dn_two_mul_le (x : ℝ) : dn (2 * x) ≤ 2 * dn x := by
  unfold dn
  have := round_le (2 * x) (2 * round x)
  calc |2 * x - round (2 * x)| ≤ |2 * x - ((2 * round x : ℤ) : ℝ)| := this
    _ = 2 * |x - round x| := by push_cast; rw [← abs_two, ← abs_mul]; congr 1; ring

/-- `1 - |cos πα| ≥ ‖2α‖²` and `1 - |cos 2πα| ≥ ‖2α‖²`. -/
theorem one_sub_cos_ge_dn2 (α : ℝ) :
    dn (2 * α) ^ 2 ≤ 1 - |Real.cos (Real.pi * α)| ∧
    dn (2 * α) ^ 2 ≤ 1 - |Real.cos (Real.pi * (2 * α))| := by
  have h1 := one_sub_abs_cos_ge α
  have h2 := one_sub_abs_cos_ge (2 * α)
  have h3 := dn_two_mul_le α
  have h0 := dn_nonneg (2 * α)
  constructor
  · nlinarith
  · nlinarith

/-- If `‖α - 1/2‖ ≤ 0.04` then `1 - |cos πα| > 1/2`. -/
theorem one_sub_cos_near_half (α : ℝ) (h : dn (α - 1 / 2) ≤ 0.04) :
    1 / 2 < 1 - |Real.cos (Real.pi * α)| := by
  have e : |Real.cos (Real.pi * α)| = |Real.sin (Real.pi * ((α - 1 / 2) - round (α - 1 / 2)))| := by
    have : Real.pi * α = Real.pi * ((α - 1 / 2) - round (α - 1 / 2)) + Real.pi / 2 +
        (round (α - 1 / 2) : ℤ) * Real.pi := by ring
    rw [this, Real.cos_add_int_mul_pi, Real.cos_add_pi_div_two, abs_mul,
      show |((-1 : ℝ)) ^ round (α - 1 / 2)| = 1 by simp, one_mul, abs_neg]
  rw [e]
  have h1 := Real.abs_sin_le_abs (x := Real.pi * ((α - 1 / 2) - round (α - 1 / 2)))
  rw [abs_mul, abs_of_pos Real.pi_pos] at h1
  have h2 : |(α - 1 / 2) - round (α - 1 / 2)| ≤ 0.04 := h
  have := Real.pi_lt_d2
  nlinarith [abs_nonneg ((α - 1 / 2) - round (α - 1 / 2)), Real.pi_pos]

/-! ### The transfer chain

Reading the digits of `Y` upwards in blocks: a block has `B` digit strings `x ∈ [0, B)`; from the
incoming state `s` (carries of the points, borrows) the string `x` leads to the outgoing state
`out s x` and contributes the phase `e(φ s x)`. The value of the chain from state `s` is the
expectation over all digit strings of the product of the phases, times a final unimodular factor
`g` of the last state. A block of one binary digit is a one-step matrix; an `8`-digit window is
the product of eight one-step matrices (a block with `B = 256`). -/

/-- A block of the chain. -/
structure Blk (σ : Type) where
  B : ℕ
  out : σ → ℕ → σ
  φ : σ → ℕ → ℝ

/-- The chain value `Γ(bs, g, s) = E_x e(φ(s,x)) Γ(rest, g, out(s,x))`. -/
noncomputable def chain {σ : Type} : List (Blk σ) → (σ → ℂ) → σ → ℂ
  | [], g, s => g s
  | b :: bs, g, s => ((1 / b.B : ℝ) : ℂ) * ∑ x ∈ range b.B, eC (b.φ s x) * chain bs g (b.out s x)

/-- `ℓ¹`-norm of the column of state `s` of the block's transfer matrix:
`Σ_{s'} |(1/B) Σ_{x : out(s,x) = s'} e(φ(s,x))|`. -/
noncomputable def colNorm {σ : Type} [DecidableEq σ] (b : Blk σ) (s : σ) : ℝ :=
  ∑ s' ∈ (range b.B).image (b.out s),
    ‖((1 / b.B : ℝ) : ℂ) * ∑ x ∈ (range b.B).filter (fun x => b.out s x = s'), eC (b.φ s x)‖

theorem colNorm_le_sum {σ : Type} [DecidableEq σ] (b : Blk σ) (s : σ) (f : ℕ → ℂ)
    (hf : ∀ s', ∑ x ∈ (range b.B).filter (fun x => b.out s x = s'), eC (b.φ s x) =
      ∑ x ∈ (range b.B).filter (fun x => b.out s x = s'), f x) :
    colNorm b s ≤ (1 / b.B) * ∑ x ∈ range b.B, ‖f x‖ := by
  unfold colNorm
  have h1 : ∀ s' ∈ (range b.B).image (b.out s),
      ‖((1 / b.B : ℝ) : ℂ) * ∑ x ∈ (range b.B).filter (fun x => b.out s x = s'), eC (b.φ s x)‖ ≤
        (1 / b.B) * ∑ x ∈ (range b.B).filter (fun x => b.out s x = s'), ‖f x‖ := by
    intro s' _
    rw [hf, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
  refine le_trans (sum_le_sum h1) ?_
  rw [← mul_sum, sum_fiberwise_of_maps_to (fun x hx => mem_image_of_mem _ hx)]

/-- Every column has `ℓ¹`-norm at most `1`. -/
theorem colNorm_le_one {σ : Type} [DecidableEq σ] (b : Blk σ) (s : σ) : colNorm b s ≤ 1 := by
  refine le_trans (colNorm_le_sum b s (fun x => eC (b.φ s x)) (fun _ => rfl)) ?_
  simp only [norm_eC, sum_const, card_range, nsmul_eq_mul, mul_one]
  rcases Nat.eq_zero_or_pos b.B with h | h
  · simp [h]
  · rw [one_div_mul_cancel (by exact_mod_cast h.ne')]

/-- A column in which two strings `x₁ ≠ x₂` reach the same state with phases differing by `θ`
has `ℓ¹`-norm at most `(B - 2 + |1 + e(θ)|)/B`. -/
theorem colNorm_le_pair {σ : Type} [DecidableEq σ] (b : Blk σ) (s : σ) (x1 x2 : ℕ)
    (h1 : x1 < b.B) (h2 : x2 < b.B) (hne : x1 ≠ x2) (hout : b.out s x1 = b.out s x2) (θ : ℝ)
    (hθ : b.φ s x2 - b.φ s x1 = θ) :
    colNorm b s ≤ (1 / b.B) * (b.B - 2 + ‖1 + eC θ‖) := by
  set f : ℕ → ℂ := fun x => if x = x1 then eC (b.φ s x1) + eC (b.φ s x2)
    else if x = x2 then 0 else eC (b.φ s x)
  have hf : ∀ s', ∑ x ∈ (range b.B).filter (fun x => b.out s x = s'), eC (b.φ s x) =
      ∑ x ∈ (range b.B).filter (fun x => b.out s x = s'), f x := by
    intro s'
    by_cases hs : b.out s x1 = s'
    · have m1 : x1 ∈ (range b.B).filter (fun x => b.out s x = s') := by simp [h1, hs]
      have m2 : x2 ∈ ((range b.B).filter (fun x => b.out s x = s')).erase x1 := by
        simp [h2, ← hout, hs, Ne.symm hne]
      rw [← add_sum_erase _ _ m1, ← add_sum_erase _ _ m1, ← add_sum_erase _ _ m2,
        ← add_sum_erase _ _ m2]
      have hrest : ∀ x ∈ (((range b.B).filter (fun x => b.out s x = s')).erase x1).erase x2,
          eC (b.φ s x) = f x := by
        intro x hx
        simp only [mem_erase] at hx
        simp [f, hx.1, hx.2.1]
      rw [sum_congr rfl hrest]
      simp [f, Ne.symm hne]
      ring
    · apply sum_congr rfl
      intro x hx
      simp only [mem_filter] at hx
      have hx1 : x ≠ x1 := fun h => hs (h ▸ hx.2)
      have hx2 : x ≠ x2 := fun h => hs (by rw [hout]; exact h ▸ hx.2)
      simp [f, hx1, hx2]
  refine le_trans (colNorm_le_sum b s f hf) ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have m1 : x1 ∈ range b.B := mem_range.mpr h1
  have m2 : x2 ∈ (range b.B).erase x1 := by simp [h2, Ne.symm hne]
  rw [← add_sum_erase _ _ m1, ← add_sum_erase _ _ m2]
  have hrest : ∀ x ∈ ((range b.B).erase x1).erase x2, ‖f x‖ = 1 := by
    intro x hx
    simp only [mem_erase] at hx
    simp [f, hx.1, hx.2.1, norm_eC]
  rw [sum_congr rfl hrest]
  simp only [f, ite_true, Ne.symm hne, ite_false, sum_const, nsmul_eq_mul, mul_one]
  have hc : (((range b.B).erase x1).erase x2).card = b.B - 2 := by
    rw [card_erase_of_mem m2, card_erase_of_mem m1, card_range]; omega
  rw [hc]
  have hB : 2 ≤ b.B := by omega
  have hn : ‖eC (b.φ s x1) + eC (b.φ s x2)‖ = ‖1 + eC θ‖ := by
    rw [← hθ, show b.φ s x2 = b.φ s x1 + (b.φ s x2 - b.φ s x1) by ring, eC_add, ← mul_one_add,
      norm_mul, norm_eC, one_mul]
    congr 3; ring
  rw [hn]
  push_cast [Nat.cast_sub hB]
  rw [norm_zero]
  linarith

/-- **The chain bound**: if every column of every block has `ℓ¹`-norm at most `β b`, then
`|Γ| ≤ Π β`. -/
theorem chain_bound {σ : Type} [DecidableEq σ] (β : Blk σ → ℝ) (g : σ → ℂ)
    (hg : ∀ s, ‖g s‖ ≤ 1) :
    ∀ (bs : List (Blk σ)), (∀ b ∈ bs, 0 ≤ β b ∧ ∀ s, colNorm b s ≤ β b) →
      ∀ s, ‖chain bs g s‖ ≤ (bs.map β).prod
  | [], _, s => by simpa [chain] using hg s
  | b :: bs, hb, s => by
    have ih := chain_bound β g hg bs (fun b' hb' => hb b' (List.mem_cons_of_mem _ hb'))
    have hb0 := hb b List.mem_cons_self
    simp only [chain, List.map_cons, List.prod_cons]
    have hregroup : ∑ x ∈ range b.B, eC (b.φ s x) * chain bs g (b.out s x) =
        ∑ s' ∈ (range b.B).image (b.out s),
          (∑ x ∈ (range b.B).filter (fun x => b.out s x = s'), eC (b.φ s x)) * chain bs g s' := by
      rw [← sum_fiberwise_of_maps_to (fun x hx => mem_image_of_mem (b.out s) hx)]
      apply sum_congr rfl; intro s' _
      rw [sum_mul]; apply sum_congr rfl; intro x hx
      simp only [mem_filter] at hx; rw [hx.2]
    rw [hregroup, mul_sum]
    have hP : 0 ≤ (bs.map β).prod := le_trans (norm_nonneg _) (ih s)
    calc ‖∑ s' ∈ (range b.B).image (b.out s), ((1 / b.B : ℝ) : ℂ) *
            ((∑ x ∈ (range b.B).filter (fun x => b.out s x = s'), eC (b.φ s x)) * chain bs g s')‖
        ≤ ∑ s' ∈ (range b.B).image (b.out s), ‖((1 / b.B : ℝ) : ℂ) *
            (∑ x ∈ (range b.B).filter (fun x => b.out s x = s'), eC (b.φ s x))‖ *
              (bs.map β).prod := by
          refine le_trans (norm_sum_le _ _) (sum_le_sum fun s' _ => ?_)
          rw [← mul_assoc, norm_mul]
          exact mul_le_mul_of_nonneg_left (ih s') (norm_nonneg _)
      _ = colNorm b s * (bs.map β).prod := by rw [colNorm, sum_mul]
      _ ≤ β b * (bs.map β).prod := mul_le_mul_of_nonneg_right (hb0.2 s) hP

theorem prod_map_ite_filter {β : Type} (P : β → Prop) [DecidablePred P] (f : β → ℝ) :
    ∀ l : List β, (l.map (fun b => if P b then f b else 1)).prod = ((l.filter P).map f).prod
  | [] => by simp
  | b :: l => by
    rw [List.map_cons, List.prod_cons, prod_map_ite_filter P f l, List.filter_cons]
    by_cases h : P b <;> simp [h]

theorem prod_le_pow_of_le {β : Type} (f : β → ℝ) (q : ℝ) (hf : ∀ b, 0 ≤ f b ∧ f b ≤ q) :
    ∀ l : List β, (l.map f).prod ≤ q ^ l.length
  | [] => by simp
  | b :: l => by
    rw [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
    have h0 : 0 ≤ (l.map f).prod := List.prod_nonneg (fun x hx => by
      obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx; exact (hf y).1)
    exact mul_le_mul (hf b).2 (prod_le_pow_of_le f q hf l) h0 (le_trans (hf b).1 (hf b).2)

/-- The factor `c_i` of Lemma `lem:wgW`: `|cos πα|` on `n`-good windows,
`max(|cos πα|, |cos 2πα|)` otherwise. -/
noncomputable def cfac (α : ℝ) (good : Prop) [Decidable good] : ℝ :=
  if good then |Real.cos (Real.pi * α)|
  else max |Real.cos (Real.pi * α)| |Real.cos (Real.pi * (2 * α))|

theorem cfac_nonneg (α : ℝ) (good : Prop) [Decidable good] : 0 ≤ cfac α good := by
  unfold cfac; split_ifs
  · exact abs_nonneg _
  · exact le_trans (abs_nonneg _) (le_max_left _ _)

theorem cfac_le_one (α : ℝ) (good : Prop) [Decidable good] : cfac α good ≤ 1 := by
  unfold cfac; split_ifs
  · exact Real.abs_cos_le_one _
  · exact max_le (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)

theorem dn2_le_one_sub_cfac (α : ℝ) (good : Prop) [Decidable good] :
    dn (2 * α) ^ 2 ≤ 1 - cfac α good := by
  obtain ⟨h1, h2⟩ := one_sub_cos_ge_dn2 α
  unfold cfac; split_ifs
  · exact h1
  · rcases le_total |Real.cos (Real.pi * α)| |Real.cos (Real.pi * (2 * α))| with h | h
    · rw [max_eq_right h]; exact h2
    · rw [max_eq_left h]; exact h1

/-- Hypothesis "`b` is an isolated window block": `256` digit strings, and from every incoming
state two strings `x₁ ≠ x₂` reach the same outgoing state with phases differing by `dα`,
`d = ±1`, or `d = ±2` if the window is not `n`-good. This is what Lemma `lem:wgP` provides
(see `wgP_typeII_window`, `wgP_typeI_window`, `wgP_free_window` below). -/
def IsWindow {σ : Type} (α : ℝ) (good : Prop) (b : Blk σ) : Prop :=
  b.B = 256 ∧ ∀ s, ∃ x1 < 256, ∃ x2 < 256, x1 ≠ x2 ∧ b.out s x1 = b.out s x2 ∧
    ∃ d : ℤ, b.φ s x2 - b.φ s x1 = d * α ∧ (d = 1 ∨ d = -1 ∨ (¬ good ∧ (d = 2 ∨ d = -2)))

theorem colNorm_window {σ : Type} [DecidableEq σ] (α : ℝ) (good : Prop) [Decidable good]
    (b : Blk σ) (hb : IsWindow α good b) (s : σ) :
    colNorm b s ≤ 1 - 2 ^ (-7 : ℤ) * (1 - cfac α good) := by
  obtain ⟨hB, hp⟩ := hb
  obtain ⟨x1, h1, x2, h2, hne, hout, d, hd, hdd⟩ := hp s
  have h := colNorm_le_pair b s x1 x2 (by omega) (by omega) hne hout (d * α) hd
  rw [norm_one_add_eC, hB] at h
  have hc : |Real.cos (Real.pi * (d * α))| ≤ cfac α good := by
    unfold cfac
    rcases hdd with rfl | rfl | ⟨hg, rfl | rfl⟩
    · split_ifs <;> simp
    · split_ifs <;> simp [Real.cos_neg]
    · simp only [hg, ite_false]; push_cast; exact le_max_right _ _
    · simp only [hg, ite_false]; push_cast
      rw [show Real.pi * (-2 * α) = -(Real.pi * (2 * α)) by ring, Real.cos_neg]
      exact le_max_right _ _
  refine le_trans h ?_
  rw [zpow_neg]
  norm_num
  linarith

/-- **Paper: D8 §3.1, Lemma `lem:wgW` (Windows), the transfer-matrix argument of its proof.**
Let the digits of `Y` be read upwards in blocks (a `Blk` chain; `chain bs g s` is the expectation
`E_Y e(α · phase) g(final state)` from the initial state `s`, `|g| ≤ 1`). Suppose the blocks in
`bs` satisfying `W` are isolated windows in the sense of `IsWindow` (with `good b` = "`n`-good"),
the other blocks being arbitrary (columns of `ℓ¹`-norm `≤ 1`, which always holds). Then
* `|Γ| ≤ Π_i (1 - 2⁻⁷(1 - c_i))` over the windows, `c_i` as in the paper (`cfac`);
* this product is `≤ (1 - 2⁻⁷‖2α‖²)^K`, `K` the number of windows;
* if `‖α - 1/2‖ ≤ 0.04`, `|Γ| ≤ (1 - 2⁻⁸)^{K_g}`, `K_g` the number of `n`-good windows.
What is covered: the whole proof of the lemma once `Γ` is written as a block chain, which is
the paper's first sentence ("reading the digits of `Y` upwards, the state evolves
deterministically"). Not formalized: the identification of the paper's
`Γ = E_Y e(α Σ_j σ_j[s_λ(Y + H_j) - s_{Q*}(n - Y - H_j)])` with such a chain for actual integers
(for type II windows below `Q*` the window part of this is `D8Exhaustive.point_model`). -/
theorem lem_wgW {σ : Type} [DecidableEq σ] (α : ℝ) (bs : List (Blk σ)) (g : σ → ℂ)
    (hg : ∀ s, ‖g s‖ ≤ 1) (W good : Blk σ → Prop) [DecidablePred W] [DecidablePred good]
    (hwin : ∀ b ∈ bs, W b → IsWindow α (good b) b) (s : σ) :
    ‖chain bs g s‖ ≤
      ((bs.filter W).map (fun b => 1 - 2 ^ (-7 : ℤ) * (1 - cfac α (good b)))).prod ∧
    ((bs.filter W).map (fun b => 1 - 2 ^ (-7 : ℤ) * (1 - cfac α (good b)))).prod ≤
      (1 - 2 ^ (-7 : ℤ) * dn (2 * α) ^ 2) ^ (bs.filter W).length ∧
    (dn (α - 1 / 2) ≤ 0.04 →
      ‖chain bs g s‖ ≤ (1 - 2 ^ (-8 : ℤ)) ^ (bs.filter (fun b => W b ∧ good b)).length) := by
  have hfac0 : ∀ b : Blk σ, 0 ≤ 1 - 2 ^ (-7 : ℤ) * (1 - cfac α (good b)) := by
    intro b
    have := cfac_nonneg α (good b)
    have := cfac_le_one α (good b)
    rw [zpow_neg]; norm_num; nlinarith
  have hcol : ∀ b ∈ bs, 0 ≤ (if W b then 1 - 2 ^ (-7 : ℤ) * (1 - cfac α (good b)) else 1) ∧
      ∀ s, colNorm b s ≤ (if W b then 1 - 2 ^ (-7 : ℤ) * (1 - cfac α (good b)) else 1) := by
    intro b hb
    split_ifs with hW
    · exact ⟨hfac0 b, colNorm_window α (good b) b (hwin b hb hW)⟩
    · exact ⟨zero_le_one, colNorm_le_one b⟩
  refine ⟨?_, ?_, ?_⟩
  · have := chain_bound _ g hg bs hcol s
    rwa [prod_map_ite_filter] at this
  · apply prod_le_pow_of_le
    intro b
    refine ⟨hfac0 b, ?_⟩
    have := dn2_le_one_sub_cfac α (good b)
    have : (0 : ℝ) < 2 ^ (-7 : ℤ) := by positivity
    nlinarith
  · intro hα
    have hcol' : ∀ b ∈ bs, (0 : ℝ) ≤ (if W b ∧ good b then 1 - (2 : ℝ) ^ (-8 : ℤ) else 1) ∧
        ∀ s, colNorm b s ≤ (if W b ∧ good b then 1 - (2 : ℝ) ^ (-8 : ℤ) else 1) := by
      intro b hb
      split_ifs with hWg
      · refine ⟨by rw [zpow_neg]; norm_num, fun s => ?_⟩
        refine le_trans (colNorm_window α (good b) b (hwin b hb hWg.1) s) ?_
        have h1 := one_sub_cos_near_half α hα
        unfold cfac
        simp only [hWg.2, ite_true]
        rw [zpow_neg, zpow_neg]; norm_num; linarith
      · exact ⟨zero_le_one, colNorm_le_one b⟩
    have := chain_bound _ g hg bs hcol' s
    rwa [prod_map_ite_filter, List.map_const', List.prod_replicate] at this

/-! ### Lemma P supplies the window blocks

Bridge from `D8Exhaustive`'s finite model of Lemma P (`lem:wgP`) to `IsWindow`: a block whose
outgoing state is a function of the model's outgoing tuple, whose phase is `α` times the model's
window phase (plus any constant depending on the incoming state), and whose incoming tuple is in
the model's range, is an isolated window block; it is `n`-good unless the lowest six digits of
`n` on the window are equal (and always in `n`-free windows). -/

theorem pair_aux (φ : ℕ → ℝ) (P : ℕ → ℤ) (κ α : ℝ) (hφ : ∀ x, φ x = α * P x + κ) (x1 x2 : ℕ)
    (D : ℤ → Prop) (hd : D (P x2 - P x1)) : ∃ d : ℤ, φ x2 - φ x1 = d * α ∧ D d :=
  ⟨P x2 - P x1, by rw [hφ, hφ]; push_cast; ring, hd⟩

open DigitSums.D8Exhaustive in
theorem isWindow_typeII {σ : Type} (α : ℝ) (nI : ℕ) (hn : nI < 256) (b : Blk σ)
    (hB : b.B = 256) (c1 c2 c3 b0 b1 b2 b3 : σ → ℕ)
    (hr : ∀ s, c1 s ≤ 1 ∧ c2 s ≤ 1 ∧ c3 s ≤ 3 ∧ b0 s ≤ 1 ∧ b1 s ≤ 1 ∧ b2 s ≤ 1 ∧ b3 s ≤ 1)
    (hout : ∀ s x1 x2, stII nI (c1 s) (c2 s) (c3 s) (b0 s) (b1 s) (b2 s) (b3 s) x1 =
      stII nI (c1 s) (c2 s) (c3 s) (b0 s) (b1 s) (b2 s) (b3 s) x2 → b.out s x1 = b.out s x2)
    (κ : σ → ℝ)
    (hφ : ∀ s x, b.φ s x = α * phII nI (c1 s) (c2 s) (c3 s) (b0 s) (b1 s) (b2 s) (b3 s) x + κ s) :
    IsWindow α (¬ LowSixConst nI) b := by
  refine ⟨hB, fun s => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hr s
  obtain ⟨x1, hx1, x2, hx2, hne, hst, hd⟩ :=
    lem_wgP_typeII nI hn (c1 s) (c2 s) (c3 s) (b0 s) (b1 s) (b2 s) (b3 s) h1 h2 h3 h4 h5 h6 h7
  refine ⟨x1, hx1, x2, hx2, hne, hout s x1 x2 hst, ?_⟩
  obtain ⟨d, hd1, hd2⟩ := pair_aux (b.φ s) _ (κ s) α (hφ s) x1 x2
    (fun d => D1 d ∨ (LowSixConst nI ∧ D12 d)) hd
  exact ⟨d, hd1, by simp only [D1, D12] at hd2; tauto⟩

open DigitSums.D8Exhaustive in
theorem isWindow_typeI {σ : Type} (α : ℝ) (nI : ℕ) (hn : nI < 256) (b : Blk σ)
    (hB : b.B = 256) (c1 b0 b1 : σ → ℕ) (hr : ∀ s, c1 s ≤ 1 ∧ b0 s ≤ 1 ∧ b1 s ≤ 1)
    (hout : ∀ s x1 x2, stI nI (c1 s) (b0 s) (b1 s) x1 = stI nI (c1 s) (b0 s) (b1 s) x2 →
      b.out s x1 = b.out s x2)
    (κ : σ → ℝ) (hφ : ∀ s x, b.φ s x = α * phI nI (c1 s) (b0 s) (b1 s) x + κ s) :
    IsWindow α (¬ LowSixConst nI) b := by
  refine ⟨hB, fun s => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hr s
  obtain ⟨x1, hx1, x2, hx2, hne, hst, hd⟩ := lem_wgP_typeI nI hn (c1 s) (b0 s) (b1 s) h1 h2 h3
  refine ⟨x1, hx1, x2, hx2, hne, hout s x1 x2 hst, ?_⟩
  obtain ⟨d, hd1, hd2⟩ := pair_aux (b.φ s) _ (κ s) α (hφ s) x1 x2
    (fun d => D1 d ∨ (LowSixConst nI ∧ D12 d)) hd
  exact ⟨d, hd1, by simp only [D1, D12] at hd2; tauto⟩

open DigitSums.D8Exhaustive in
theorem isWindow_freeII {σ : Type} (α : ℝ) (b : Blk σ) (hB : b.B = 256) (c1 c2 c3 : σ → ℕ)
    (hr : ∀ s, c1 s ≤ 1 ∧ c2 s ≤ 1 ∧ c3 s ≤ 3)
    (hout : ∀ s x1 x2, stFII (c1 s) (c2 s) (c3 s) x1 = stFII (c1 s) (c2 s) (c3 s) x2 →
      b.out s x1 = b.out s x2)
    (κ : σ → ℝ) (hφ : ∀ s x, b.φ s x = α * phFII (c1 s) (c2 s) (c3 s) x + κ s) :
    IsWindow α True b := by
  refine ⟨hB, fun s => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hr s
  obtain ⟨x1, hx1, x2, hx2, hne, hst, hd⟩ := lem_wgP_free.2 (c1 s) h1 (c2 s) h2 (c3 s) h3
  refine ⟨x1, hx1, x2, hx2, hne, hout s x1 x2 hst, ?_⟩
  obtain ⟨d, hd1, hd2⟩ := pair_aux (b.φ s) _ (κ s) α (hφ s) x1 x2 _ hd
  exact ⟨d, hd1, by simp only [D1] at hd2; tauto⟩

open DigitSums.D8Exhaustive in
theorem isWindow_freeI {σ : Type} (α : ℝ) (b : Blk σ) (hB : b.B = 256) (c1 : σ → ℕ)
    (hr : ∀ s, c1 s ≤ 1)
    (hout : ∀ s x1 x2, stFI (c1 s) x1 = stFI (c1 s) x2 → b.out s x1 = b.out s x2)
    (κ : σ → ℝ) (hφ : ∀ s x, b.φ s x = α * phFI (c1 s) x + κ s) :
    IsWindow α True b := by
  refine ⟨hB, fun s => ?_⟩
  obtain ⟨x1, hx1, x2, hx2, hne, hst, hd⟩ := lem_wgP_free.1 (c1 s) (hr s)
  refine ⟨x1, hx1, x2, hx2, hne, hout s x1 x2 hst, ?_⟩
  obtain ⟨d, hd1, hd2⟩ := pair_aux (b.φ s) _ (κ s) α (hφ s) x1 x2 _ hd
  exact ⟨d, hd1, by simp only [D1] at hd2; tauto⟩

/-! ## Part 3: Lemma `lem:wgAv` (Averaged forms), the averaging step

The coordinates `i ∈ ι` are the digit blocks of the shifts on the windows of a tiling (and, with
`δ_i = 0`, any remaining digits). If the shifts are uniform on the product of the blocks (the
blocks of a uniform residue are independent and uniform; that bijection is not formalized here),
and for every fixed shift `|Γ| ≤ Π_i (1 - δ_i 1_i)` with `1_i` the indicator that window `i` is
isolated (Lemma `lem:wgW`), then `E|Γ| ≤ Π_i (1 - δ_i P(window i isolated))`. -/

open Fintype in
/-- The averaging identity behind `lem:wgAv`: independence turns the expectation of the product
into the product of expectations. -/
theorem avg_prod_bound {ι α : Type} [Fintype ι] [DecidableEq ι] (D : ι → Finset α) (hD : ∀ i, (D i).Nonempty)
    (A : ι → α → Prop) [∀ i, DecidablePred (A i)] (δ : ι → ℝ) (F : (ι → α) → ℝ)
    (hF : ∀ h ∈ piFinset D, F h ≤ ∏ i, (1 - δ i * if A i (h i) then 1 else 0)) :
    (∑ h ∈ piFinset D, F h) / ∏ i, ((D i).card : ℝ) ≤
      ∏ i, (1 - δ i * (((D i).filter (A i)).card : ℝ) / (D i).card) := by
  have hpos : ∀ i, (0 : ℝ) < (D i).card := fun i => by exact_mod_cast (hD i).card_pos
  have h1 : ∑ h ∈ piFinset D, F h ≤ ∏ i, ∑ a ∈ D i, (1 - δ i * if A i a then 1 else 0) := by
    rw [prod_univ_sum]
    exact sum_le_sum hF
  have h2 : ∀ i, ∑ a ∈ D i, (1 - δ i * if A i a then (1 : ℝ) else 0) =
      (D i).card - δ i * ((D i).filter (A i)).card := by
    intro i
    rw [sum_sub_distrib, ← mul_sum, sum_boole]
    simp
  simp only [h2] at h1
  rw [div_le_iff₀ (prod_pos fun i _ => hpos i)]
  calc ∑ h ∈ piFinset D, F h ≤ ∏ i, ((D i).card - δ i * ((D i).filter (A i)).card : ℝ) := h1
    _ = (∏ i, (1 - δ i * (((D i).filter (A i)).card : ℝ) / (D i).card)) *
          ∏ i, ((D i).card : ℝ) := by
        rw [← prod_mul_distrib]
        apply Finset.prod_congr rfl; intro i _
        field_simp [(hpos i).ne']

/-- Uniform on a subset `S ⊆ U` instead of `U` costs at most the factor `|U|/|S|` (for `f ≥ 0`);
with `S` the non-zero residues modulo `2^ρ` this is the paper's factor `2^ρ/(2^ρ - 1) ≤ 2`. -/
theorem avg_subset {α : Type} (S U : Finset α) (hSU : S ⊆ U) (hS : S.Nonempty) (f : α → ℝ)
    (hf : ∀ x ∈ U, 0 ≤ f x) :
    (∑ x ∈ S, f x) / S.card ≤ (U.card / S.card) * ((∑ x ∈ U, f x) / U.card) := by
  have hSp : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  have hUp : (0 : ℝ) < U.card := by exact_mod_cast (hS.mono hSU).card_pos
  rw [show (U.card : ℝ) / S.card * ((∑ x ∈ U, f x) / U.card) = (∑ x ∈ U, f x) / S.card by
    field_simp]
  exact div_le_div_of_nonneg_right (sum_le_sum_of_subset_of_nonneg hSU fun x hx _ => hf x hx)
    hSp.le

/-- An at most `2`-to-`1` image of a uniform variable on `V` costs at most the factor
`2|U|/|V|` (for `f ≥ 0`); with `V = [1, R)` and `|U| = R ≥ 2` this is `2R/(R-1) ≤ 4`. -/
theorem avg_two_to_one {α β : Type} [DecidableEq α] (V : Finset β) (U : Finset α) (τ : β → α)
    (hτ : ∀ v ∈ V, τ v ∈ U) (h2 : ∀ a ∈ U, (V.filter (fun v => τ v = a)).card ≤ 2)
    (hV : V.Nonempty) (f : α → ℝ) (hf : ∀ x ∈ U, 0 ≤ f x) :
    (∑ v ∈ V, f (τ v)) / V.card ≤ (2 * U.card / V.card) * ((∑ x ∈ U, f x) / U.card) := by
  have hVp : (0 : ℝ) < V.card := by exact_mod_cast hV.card_pos
  have hUne : U.Nonempty := by obtain ⟨v, hv⟩ := hV; exact ⟨τ v, hτ v hv⟩
  have hUp : (0 : ℝ) < U.card := by exact_mod_cast hUne.card_pos
  rw [show (2 * U.card : ℝ) / V.card * ((∑ x ∈ U, f x) / U.card) = (2 * ∑ x ∈ U, f x) / V.card by
    field_simp]
  apply div_le_div_of_nonneg_right _ hVp.le
  rw [← sum_fiberwise_of_maps_to hτ, mul_sum]
  apply sum_le_sum; intro a ha
  have : ∀ v ∈ V.filter (fun v => τ v = a), f (τ v) = f a := by
    intro v hv; simp only [mem_filter] at hv; rw [hv.2]
  rw [sum_congr rfl this, sum_const, nsmul_eq_mul]
  have hc : ((V.filter (fun v => τ v = a)).card : ℝ) ≤ 2 := by exact_mod_cast h2 a ha
  nlinarith [hf a ha]

open Fintype in
/-- **Paper: D8 §3.1, Lemma `lem:wgAv` (Averaged forms), the averaging core of (a) and (b).**
(a) Type I: windows `i` whose `8`-digit blocks of `h` are uniform on `[0,256)`, window `i`
isolated iff its block is `8` (the digits of `2³`): `E|Γ| ≤ Π_i (1 - 2⁻⁸ δ_i)`.
(b) Type II: blocks of `(h₁, h₂)` uniform on `[0,256)²`, isolated iff both are `8`:
`E|Γ| ≤ Π_i (1 - 2⁻¹⁶ δ_i)`.
Combined with `avg_subset` (factor `2` for non-zero residues) and `avg_two_to_one` (factor `4`)
this gives the four bounds of the lemma. Covered: the averaging argument of the proof, given the
per-shift bound `|Γ| ≤ Π(1 - δ_i 1_i)` (which is `lem_wgW` applied to the isolated windows).
Not formalized: that the digit blocks of a uniform residue are independent and uniform, and the
tiling count (`≥ ⌊ρ/8⌋ - 1` windows, at most one straddling). -/
theorem lem_wgAv {ι : Type} [Fintype ι] [DecidableEq ι] (δ : ι → ℝ) :
    (∀ F : (ι → ℕ) → ℝ,
      (∀ h ∈ piFinset (fun _ => range 256), F h ≤ ∏ i, (1 - δ i * if h i = 8 then 1 else 0)) →
      (∑ h ∈ piFinset (fun _ => range 256), F h) / ∏ _i : ι, (256 : ℝ) ≤
        ∏ i, (1 - 2 ^ (-8 : ℤ) * δ i)) ∧
    (∀ F : (ι → ℕ × ℕ) → ℝ,
      (∀ h ∈ piFinset (fun _ => range 256 ×ˢ range 256),
        F h ≤ ∏ i, (1 - δ i * if h i = (8, 8) then 1 else 0)) →
      (∑ h ∈ piFinset (fun _ => range 256 ×ˢ range 256), F h) / ∏ _i : ι, (65536 : ℝ) ≤
        ∏ i, (1 - 2 ^ (-16 : ℤ) * δ i)) := by
  constructor
  · intro F hF
    have := avg_prod_bound (fun _ => range 256) (fun _ => ⟨0, by simp⟩) (fun _ a => a = 8) δ F hF
    have hc : ((range 256).filter (fun a => a = 8)).card = 1 := by decide
    simp only [hc, Finset.card_range] at this
    refine le_trans (le_of_eq (by norm_num)) (le_trans this (le_of_eq ?_))
    apply Finset.prod_congr rfl; intro i _; rw [zpow_neg]; norm_num; ring
  · intro F hF
    have := avg_prod_bound (fun _ => range 256 ×ˢ range 256) (fun _ => ⟨(0, 0), by simp⟩)
      (fun _ a => a = (8, 8)) δ F hF
    have hc : ((range 256 ×ˢ range 256).filter (fun a => a = (8, 8))).card = 1 := by
      rw [filter_eq']; simp
    simp only [hc, card_product, Finset.card_range] at this
    refine le_trans (le_of_eq (by norm_num)) (le_trans this (le_of_eq ?_))
    apply Finset.prod_congr rfl; intro i _; rw [zpow_neg]; norm_num; ring

end DigitSums.D8Analytic

#print axioms DigitSums.D8Analytic.vdc_jackson_a
#print axioms DigitSums.D8Analytic.vdc_jackson_b
#print axioms DigitSums.D8Analytic.cJ_le
#print axioms DigitSums.D8Analytic.FJ_eq
#print axioms DigitSums.D8Analytic.chain_bound
#print axioms DigitSums.D8Analytic.colNorm_le_pair
#print axioms DigitSums.D8Analytic.lem_wgW
#print axioms DigitSums.D8Analytic.isWindow_typeII
#print axioms DigitSums.D8Analytic.isWindow_typeI
#print axioms DigitSums.D8Analytic.isWindow_freeII
#print axioms DigitSums.D8Analytic.isWindow_freeI
#print axioms DigitSums.D8Analytic.one_sub_cos_ge_dn2
#print axioms DigitSums.D8Analytic.one_sub_cos_near_half
#print axioms DigitSums.D8Analytic.avg_prod_bound
#print axioms DigitSums.D8Analytic.avg_subset
#print axioms DigitSums.D8Analytic.avg_two_to_one
#print axioms DigitSums.D8Analytic.lem_wgAv
