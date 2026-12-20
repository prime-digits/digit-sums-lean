import Mathlib
-- Intake Q12344: delivery H4Quad_CarryAutocorr.lean (md5 46a609fcb6dcaa9b185d1dbffe7a6047), verbatim except namespace H4Quad.* -> Intake.Q12344.*

/-!
# H4 Quadratic Nonlinear Formalization — Part I:
# Universal All-Base Carry-Autocorrelation Contraction (PT-H4-12312A / Q12312 Thm 3.3 + Q12329 Sec 3.1)

Self-contained Mathlib formalization of the AI-cleared-twice (Q12312, Q12329)
universal all-base carry-autocorrelation contraction:
1. Complex additive character `e(x) = exp(2πix)`, base-`b` `W`-digit sum `digitSum b W n`,
   normalized DFT `gHat b γ W t`, and Fejér kernel `fejerKernel M θ`.
2. Exact Parseval identity (`parseval_gHat`) and Shifted Parseval identity (`shifted_parseval_gHat`).
3. Exact Fejér-Parseval identity (`fejer_parseval_eq`) and upper bound (`fejer_parseval_le`).
4. Exact 2-state carry-transducer matrix recurrence (`autocorrCarry_succ`, `autocorrCarry_eq_mul_vec`).
5. Exact row-ℓ¹ conservation (`carryMat_row_l1_eq_one`, `carryMat_norm_le`).
6. Quantitative complex triangle-inequality contraction (`complex_add_e_norm_le`).
7. Explicit 3-digit witness contractions (`witness_0_bm1_0_row0`, `witness_bm1_0_bm1_row1`)
   and the exact universal all-base 3-digit contraction bound
   `λ₃(b, γ) = 1 - 4(b-1)/(b^5(b+1)) * sin²(π(b-1)γ) < 1` (`three_digit_avg_contraction`).
8. Iterated `3r`-digit average autocorrelation decay (`autocorr_avg_decay_pow`).
9. Q12329 Sec 3.1 `S_eff < 2q` Parseval edge-case repair (`s_eff_edge_case_parseval`)
   and Q12312 window/multiplicity lemmas (`window_fits_in_W`, `block_multiplicity_le_b`).

Zero `sorry`, zero custom axioms.
-/

open scoped BigOperators
open Complex Real Finset

namespace Intake.Q12344.CarryAutocorr

/-! ### 1. Basic definitions: character `e`, `W`-digit sum, DFT `gHat`, autocorrelation, Fejér kernel -/

noncomputable def e (x : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (x : ℂ))

lemma e_zero : e 0 = 1 := by
  simp [e]

lemma e_add (x y : ℝ) : e (x + y) = e x * e y := by
  simp only [e, Complex.ofReal_add, mul_add, Complex.exp_add]

lemma e_neg (x : ℝ) : e (-x) = starRingEnd ℂ (e x) := by
  simp only [e, Complex.ofReal_neg, mul_neg]
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  ring

lemma e_sub (x y : ℝ) : e (x - y) = e x * starRingEnd ℂ (e y) := by
  rw [sub_eq_add_neg, e_add, e_neg]

lemma e_int (k : ℤ) : e (k : ℝ) = 1 := by
  simp only [e, Complex.ofReal_intCast]
  have h : (2 : ℂ) * Real.pi * Complex.I * (k : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) := by ring
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

lemma norm_e (x : ℝ) : ‖e x‖ = 1 := by
  simp only [e]
  have h : (2 : ℂ) * Real.pi * Complex.I * (x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

lemma e_mul_conj_self (x : ℝ) : e x * starRingEnd ℂ (e x) = 1 := by
  rw [← e_neg, ← e_add, add_neg_cancel, e_zero]

/-- Orthogonality of `N`-th roots of unity on `Finset.range N`. -/
lemma sum_e_div_eq (N : ℕ) (hN : 0 < N) (k : ℤ) :
    ∑ t ∈ Finset.range N, e ((t : ℝ) * (k : ℝ) / (N : ℝ)) =
      if (N : ℤ) ∣ k then (N : ℂ) else 0 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  by_cases hdiv : (N : ℤ) ∣ k
  · rw [if_pos hdiv]
    rcases hdiv with ⟨m, rfl⟩
    have hterm : ∀ t ∈ Finset.range N, e ((t : ℝ) * ((N : ℤ) * m : ℤ) / (N : ℝ)) = 1 := by
      intro t _
      have harg : (t : ℝ) * ((N : ℤ) * m : ℤ) / (N : ℝ) = ((t : ℤ) * m : ℤ) := by
        push_cast; field_simp [hN0]
      rw [harg, e_int]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  · rw [if_neg hdiv]
    set z : ℂ := e ((k : ℝ) / (N : ℝ)) with hz_def
    have hz_pow : ∀ t : ℕ, e ((t : ℝ) * (k : ℝ) / (N : ℝ)) = z ^ t := by
      intro t
      induction t with
      | zero => simp [e_zero]
      | succ t ih =>
        rw [pow_succ, ← ih, hz_def, ← e_add]
        congr 1
        push_cast; ring
    have hz_N : z ^ N = 1 := by
      rw [← hz_pow N]
      have harg : (N : ℝ) * (k : ℝ) / (N : ℝ) = (k : ℝ) := by field_simp [hN0]
      rw [harg, e_int]
    have hz_ne : z ≠ 1 := by
      intro h1
      rw [hz_def, e, Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨m, hm⟩
      have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hkn : (((k : ℝ) / (N : ℝ) : ℝ) : ℂ) = (m : ℂ) := by
        apply mul_left_cancel₀ hpi
        calc (2 * Real.pi * Complex.I) * (((k : ℝ) / (N : ℝ) : ℝ) : ℂ)
            = (m : ℂ) * (2 * Real.pi * Complex.I) := hm
          _ = (2 * Real.pi * Complex.I) * (m : ℂ) := by ring
      have hknR : (k : ℝ) / (N : ℝ) = (m : ℝ) := by
        exact_mod_cast hkn
      have hkm : (k : ℝ) = (N : ℝ) * (m : ℝ) := by rw [(div_eq_iff hN0).mp hknR, mul_comm]
      have hkmZ : k = (N : ℤ) * m := by exact_mod_cast hkm
      exact hdiv ⟨m, hkmZ⟩
    calc ∑ t ∈ Finset.range N, e ((t : ℝ) * (k : ℝ) / (N : ℝ))
        = ∑ t ∈ Finset.range N, z ^ t := Finset.sum_congr rfl (fun t _ => hz_pow t)
      _ = (z ^ N - 1) / (z - 1) := geom_sum_eq hz_ne N
      _ = 0 := by rw [hz_N, sub_self, zero_div]

/-- Sum of the lowest `W` base-`b` digits of `n`. -/
def digitSum (b : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | W + 1, n => (n % b) + digitSum b W (n / b)

lemma digitSum_mod_pow (b W n : ℕ) : digitSum b W (n % b ^ W) = digitSum b W n := by
  induction W generalizing n with
  | zero => rfl
  | succ W ih =>
    simp only [digitSum]
    have h1 : n % b ^ (W + 1) % b = n % b := by
      rw [pow_succ']
      exact Nat.mod_mul_right_mod n b (b ^ W)
    have h2 : n % b ^ (W + 1) / b = (n / b) % b ^ W := by
      rw [pow_succ']
      exact Nat.mod_mul_right_div_self n b (b ^ W)
    rw [h1, h2, ih]

/-- Digit-sum exponential `g_W(n) = e(γ s_b,W(n))`. -/
noncomputable def gW (b : ℕ) (γ : ℝ) (W n : ℕ) : ℂ :=
  e (γ * (digitSum b W n : ℝ))

/-- Normalized DFT of `g_W` on `ℤ / b^W ℤ`. -/
noncomputable def gHat (b : ℕ) (γ : ℝ) (W t : ℕ) : ℂ :=
  (1 / (b ^ W : ℂ)) * ∑ n ∈ Finset.range (b ^ W),
    gW b γ W n * e (-((t : ℝ) * (n : ℝ) / (b ^ W : ℝ)))

/-- Cyclic autocorrelation of `g_W` at shift `h ∈ ℕ` with incoming carry `c ∈ {0, 1}`. -/
noncomputable def autocorrCarry (b : ℕ) (γ : ℝ) (W h : ℕ) (c : Fin 2) : ℂ :=
  (1 / (b ^ W : ℂ)) * ∑ n ∈ Finset.range (b ^ W),
    e (γ * ((digitSum b W n : ℝ) - (digitSum b W (n + h + c.val) : ℝ)))

/-- Standard cyclic autocorrelation `A_W(h)` (carry `c = 0`). -/
noncomputable def autocorr (b : ℕ) (γ : ℝ) (W h : ℕ) : ℂ :=
  autocorrCarry b γ W h 0

/-- Normalized Fejér kernel `D_M(θ) = (1/M^2) |∑_{m<M} e(mθ)|^2`. -/
noncomputable def fejerKernel (M : ℕ) (θ : ℝ) : ℝ :=
  (1 / (M : ℝ) ^ 2) * ‖∑ m ∈ Finset.range M, e ((m : ℝ) * θ)‖ ^ 2

lemma fejerKernel_nonneg (M : ℕ) (θ : ℝ) : 0 ≤ fejerKernel M θ := by
  unfold fejerKernel
  positivity

lemma fejerKernel_le_one (M : ℕ) (hM : 0 < M) (θ : ℝ) : fejerKernel M θ ≤ 1 := by
  unfold fejerKernel
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hnorm : ‖∑ m ∈ Finset.range M, e ((m : ℝ) * θ)‖ ≤ (M : ℝ) := by
    calc ‖∑ m ∈ Finset.range M, e ((m : ℝ) * θ)‖
        ≤ ∑ m ∈ Finset.range M, ‖e ((m : ℝ) * θ)‖ := norm_sum_le _ _
      _ = ∑ _m ∈ Finset.range M, (1 : ℝ) := Finset.sum_congr rfl (fun m _ => norm_e _)
      _ = (M : ℝ) := by simp
  have hsq : ‖∑ m ∈ Finset.range M, e ((m : ℝ) * θ)‖ ^ 2 ≤ (M : ℝ) ^ 2 := by
    nlinarith [norm_nonneg (∑ m ∈ Finset.range M, e ((m : ℝ) * θ))]
  rw [one_div_mul_eq_div, div_le_one (by positivity)]
  exact hsq

/-! ### 2. Exact Parseval and Shifted Parseval identities -/

/-- Exact Shifted Parseval identity:
    `∑_{t < b^W} |gHat(t)|^2 * e(-h * t / b^W) = A_W(h)` for all `b ≥ 2`, `W`, `h`. -/
theorem shifted_parseval_gHat (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (W h : ℕ) :
    ∑ t ∈ Finset.range (b ^ W),
      ((‖gHat b γ W t‖ ^ 2 : ℝ) : ℂ) * e (-((h : ℝ) * (t : ℝ) / (b ^ W : ℝ))) =
    autocorr b γ W h := by
  set N := b ^ W with hN_def
  have hNpos : 0 < N := pow_pos (by omega) W
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hNpos.ne'
  have hNneR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNpos.ne'
  -- Rewrite |gHat(t)|^2 = gHat(t) * conj(gHat(t))
  have hnorm_sq : ∀ t : ℕ, ((‖gHat b γ W t‖ ^ 2 : ℝ) : ℂ) =
      gHat b γ W t * starRingEnd ℂ (gHat b γ W t) := by
    intro t
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp_rw [hnorm_sq]
  have hNC : ((b : ℂ) ^ W) = (N : ℂ) := by dsimp only [N]; push_cast; rfl
  have hNR : ((b : ℝ) ^ W) = (N : ℝ) := by dsimp only [N]; push_cast; rfl
  -- Expand gHat(t) * conj(gHat(t))
  have hexp : ∀ t ∈ Finset.range N,
      gHat b γ W t * starRingEnd ℂ (gHat b γ W t) * e (-((h : ℝ) * (t : ℝ) / (b ^ W : ℝ))) =
      (1 / (N : ℂ) ^ 2) * ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range N,
        gW b γ W n * starRingEnd ℂ (gW b γ W m) *
          e ((t : ℝ) * ((m : ℤ) - (n : ℤ) - (h : ℤ) : ℤ) / (N : ℝ)) := by
    intro t _
    unfold gHat
    rw [hNC, hNR, map_mul, map_div₀, map_one, Complex.conj_natCast, map_sum]
    have hconj : ∀ m ∈ Finset.range N,
        starRingEnd ℂ (gW b γ W m * e (-((t : ℝ) * (m : ℝ) / (N : ℝ)))) =
        starRingEnd ℂ (gW b γ W m) * e ((t : ℝ) * (m : ℝ) / (N : ℝ)) := by
      intro m _
      rw [map_mul, ← e_neg, neg_neg]
    rw [Finset.sum_congr rfl hconj]
    rw [show (1 / (N : ℂ)) * (∑ n ∈ Finset.range N, gW b γ W n * e (-((t : ℝ) * (n : ℝ) / (N : ℝ)))) *
        ((1 / (N : ℂ)) * ∑ m ∈ Finset.range N, starRingEnd ℂ (gW b γ W m) * e ((t : ℝ) * (m : ℝ) / (N : ℝ))) *
        e (-((h : ℝ) * (t : ℝ) / (N : ℝ)))
      = (1 / (N : ℂ) ^ 2) *
        ((∑ n ∈ Finset.range N, gW b γ W n * e (-((t : ℝ) * (n : ℝ) / (N : ℝ)))) *
         (∑ m ∈ Finset.range N, starRingEnd ℂ (gW b γ W m) * e ((t : ℝ) * (m : ℝ) / (N : ℝ))) *
         e (-((h : ℝ) * (t : ℝ) / (N : ℝ)))) by ring]
    congr 1
    rw [Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro n _
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro m _
    have hphase : e (-((t : ℝ) * (n : ℝ) / (N : ℝ))) * e ((t : ℝ) * (m : ℝ) / (N : ℝ)) *
        e (-((h : ℝ) * (t : ℝ) / (N : ℝ))) =
        e ((t : ℝ) * ((m : ℤ) - (n : ℤ) - (h : ℤ) : ℤ) / (N : ℝ)) := by
      rw [← e_add, ← e_add]
      congr 1
      push_cast; ring
    calc gW b γ W n * e (-((t : ℝ) * (n : ℝ) / (N : ℝ))) *
          (starRingEnd ℂ (gW b γ W m) * e ((t : ℝ) * (m : ℝ) / (N : ℝ))) *
          e (-((h : ℝ) * (t : ℝ) / (N : ℝ)))
        = gW b γ W n * starRingEnd ℂ (gW b γ W m) *
          (e (-((t : ℝ) * (n : ℝ) / (N : ℝ))) * e ((t : ℝ) * (m : ℝ) / (N : ℝ)) *
           e (-((h : ℝ) * (t : ℝ) / (N : ℝ)))) := by ring
      _ = gW b γ W n * starRingEnd ℂ (gW b γ W m) *
          e ((t : ℝ) * ((m : ℤ) - (n : ℤ) - (h : ℤ) : ℤ) / (N : ℝ)) := by rw [hphase]
  rw [Finset.sum_congr rfl hexp, ← Finset.mul_sum]
  -- Swap sums: ∑_t ∑_n ∑_m = ∑_n ∑_m ∑_t
  rw [Finset.sum_comm]
  have hswap : ∀ n ∈ Finset.range N,
      ∑ t ∈ Finset.range N, ∑ m ∈ Finset.range N,
        gW b γ W n * starRingEnd ℂ (gW b γ W m) *
          e ((t : ℝ) * ((m : ℤ) - (n : ℤ) - (h : ℤ) : ℤ) / (N : ℝ)) =
      (N : ℂ) * (gW b γ W n * starRingEnd ℂ (gW b γ W ((n + h) % N))) := by
    intro n hn
    rw [Finset.sum_comm]
    have hinner : ∀ m ∈ Finset.range N,
        ∑ t ∈ Finset.range N,
          gW b γ W n * starRingEnd ℂ (gW b γ W m) *
            e ((t : ℝ) * ((m : ℤ) - (n : ℤ) - (h : ℤ) : ℤ) / (N : ℝ)) =
        if m = (n + h) % N then
          (N : ℂ) * (gW b γ W n * starRingEnd ℂ (gW b γ W m))
        else 0 := by
      intro m hm
      rw [← Finset.mul_sum, sum_e_div_eq N hNpos]
      have hiff : ((N : ℤ) ∣ (m : ℤ) - (n : ℤ) - (h : ℤ)) ↔ m = (n + h) % N := by
        rw [Finset.mem_range] at hm
        constructor
        · intro hdiv
          have hmod : ((m : ℤ) % (N : ℤ)) = (((n + h : ℕ) : ℤ) % (N : ℤ)) := by
            apply Int.ModEq.eq
            rw [Int.modEq_iff_dvd]
            have : ((n + h : ℕ) : ℤ) - (m : ℤ) = -((m : ℤ) - (n : ℤ) - (h : ℤ)) := by push_cast; ring
            rw [this]
            exact dvd_neg.mpr hdiv
          have hm1 : (m : ℤ) % (N : ℤ) = (m : ℤ) := Int.emod_eq_of_lt (Int.natCast_nonneg m) (by exact_mod_cast hm)
          rw [hm1] at hmod
          have hm2 : (((n + h : ℕ) : ℤ) % (N : ℤ)) = (((n + h) % N : ℕ) : ℤ) := by
            exact_mod_cast (Int.natCast_emod (n + h) N).symm
          rw [hm2] at hmod
          exact_mod_cast hmod
        · rintro rfl
          have h1 : ((((n + h) % N : ℕ) : ℤ)) ≡ ((n + h : ℕ) : ℤ) [ZMOD (N : ℤ)] := by
            rw [Int.ModEq, Int.natCast_emod, Int.emod_emod]
          rw [Int.modEq_iff_dvd] at h1
          have : (((n + h) % N : ℕ) : ℤ) - (n : ℤ) - (h : ℤ) =
              -(((n + h : ℕ) : ℤ) - (((n + h) % N : ℕ) : ℤ)) := by push_cast; ring
          rw [this]
          exact dvd_neg.mpr h1
      by_cases heq : m = (n + h) % N
      · rw [if_pos (hiff.mpr heq), if_pos heq]; ring
      · rw [if_neg (fun hd => heq (hiff.mp hd)), if_neg heq, mul_zero]
    rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq' (Finset.range N) ((n + h) % N)]
    rw [if_pos (Finset.mem_range.mpr (Nat.mod_lt _ hNpos))]
  rw [Finset.sum_congr rfl hswap, ← Finset.mul_sum]
  rw [show (1 / (N : ℂ) ^ 2) * ((N : ℂ) * ∑ n ∈ Finset.range N,
      gW b γ W n * starRingEnd ℂ (gW b γ W ((n + h) % N))) =
      (1 / (N : ℂ)) * ∑ n ∈ Finset.range N,
      gW b γ W n * starRingEnd ℂ (gW b γ W ((n + h) % N)) by field_simp [hNne]]
  unfold autocorr autocorrCarry
  rw [← hNC]
  congr 1
  apply Finset.sum_congr rfl
  intro n _
  unfold gW
  rw [digitSum_mod_pow, ← e_sub]
  congr 1
  simp only [Fin.val_zero, add_zero]
  ring

/-- Exact Parseval identity: `∑_{t < b^W} |gHat(t)|^2 = 1`. -/
theorem parseval_gHat (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (W : ℕ) :
    ∑ t ∈ Finset.range (b ^ W), ‖gHat b γ W t‖ ^ 2 = 1 := by
  have h := shifted_parseval_gHat b hb γ W 0
  have hlhs : ∑ t ∈ Finset.range (b ^ W),
      ((‖gHat b γ W t‖ ^ 2 : ℝ) : ℂ) * e (-((0 : ℕ) * (t : ℝ) / (b ^ W : ℝ))) =
      ((∑ t ∈ Finset.range (b ^ W), ‖gHat b γ W t‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    apply Finset.sum_congr rfl
    intro t _
    simp [e_zero]
  have hrhs : autocorr b γ W 0 = 1 := by
    unfold autocorr autocorrCarry
    have hNne : (b : ℂ) ^ W ≠ 0 := pow_ne_zero W (Nat.cast_ne_zero.mpr (by omega))
    have hterm : ∀ n ∈ Finset.range (b ^ W),
        e (γ * ((digitSum b W n : ℝ) - (digitSum b W (n + 0 + (0 : Fin 2).val) : ℝ))) = 1 := by
      intro n _
      simp [e_zero]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    push_cast
    field_simp [hNne]
  rw [hlhs, hrhs] at h
  exact_mod_cast h

/-! ### 3. Exact Fejér-Parseval identity and upper bound -/

/-- Exact Fejér-Parseval identity connecting the Fejér-weighted Fourier sum to autocorrelation. -/
theorem fejer_parseval_le (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (W M K q : ℕ) (hM : 0 < M) (φ : ℝ) :
    ∑ t ∈ Finset.range (b ^ W),
      ‖gHat b γ W t‖ ^ 2 * fejerKernel M ((K * q : ℕ) * (t : ℝ) / (b ^ W : ℝ) - φ) ≤
    (1 / (M : ℝ) ^ 2) * ∑ m₁ ∈ Finset.range M, ∑ m₂ ∈ Finset.range M,
      ‖autocorr b γ W (Int.natAbs ((m₁ : ℤ) - (m₂ : ℤ)) * (K * q))‖ := by
  set N := b ^ W
  set step := K * q
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  -- Write the LHS as a complex sum and take Re / norm
  have hNR : ((b : ℝ) ^ W) = (N : ℝ) := by dsimp only [N]; push_cast; rfl
  have hcomplex :
      ((∑ t ∈ Finset.range N,
          ‖gHat b γ W t‖ ^ 2 * fejerKernel M ((step : ℕ) * (t : ℝ) / (b ^ W : ℝ) - φ) : ℝ) : ℂ) =
      (1 / (M : ℂ) ^ 2) * ∑ m₁ ∈ Finset.range M, ∑ m₂ ∈ Finset.range M,
        e (-(((m₁ : ℤ) - (m₂ : ℤ) : ℤ) : ℝ) * φ) *
        (∑ t ∈ Finset.range N,
          ((‖gHat b γ W t‖ ^ 2 : ℝ) : ℂ) *
            e (((m₁ : ℤ) - (m₂ : ℤ) : ℤ) * (step : ℝ) * (t : ℝ) / (b ^ W : ℝ))) := by
    have hterm : ∀ t ∈ Finset.range N,
        ((‖gHat b γ W t‖ ^ 2 : ℝ) : ℂ) *
          ((fejerKernel M ((step : ℕ) * (t : ℝ) / (b ^ W : ℝ) - φ) : ℝ) : ℂ) =
        (1 / (M : ℂ) ^ 2) * ∑ m₁ ∈ Finset.range M, ∑ m₂ ∈ Finset.range M,
          e (-(((m₁ : ℤ) - (m₂ : ℤ) : ℤ) : ℝ) * φ) *
          (((‖gHat b γ W t‖ ^ 2 : ℝ) : ℂ) *
            e (((m₁ : ℤ) - (m₂ : ℤ) : ℤ) * (step : ℝ) * (t : ℝ) / (b ^ W : ℝ))) := by
      intro t _
      unfold fejerKernel
      set θ := (step : ℕ) * (t : ℝ) / (b ^ W : ℝ) - φ
      have hsq : ((‖∑ m ∈ Finset.range M, e ((m : ℝ) * θ)‖ ^ 2 : ℝ) : ℂ) =
          (∑ m₁ ∈ Finset.range M, e ((m₁ : ℝ) * θ)) *
          starRingEnd ℂ (∑ m₂ ∈ Finset.range M, e ((m₂ : ℝ) * θ)) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hMsq : (((M : ℝ) ^ 2 : ℝ) : ℂ) = (M : ℂ) ^ 2 := by push_cast; rfl
      rw [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one, hMsq, hsq, map_sum]
      have hconj : ∀ m₂ ∈ Finset.range M,
          starRingEnd ℂ (e ((m₂ : ℝ) * θ)) = e (-((m₂ : ℝ) * θ)) := by
        intro m₂ _; rw [← e_neg]
      rw [Finset.sum_congr rfl hconj]
      rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m₁ _
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m₂ _
      have hphase : e ((m₁ : ℝ) * θ) * e (-((m₂ : ℝ) * θ)) =
          e (-(((m₁ : ℤ) - (m₂ : ℤ) : ℤ) : ℝ) * φ) *
          e (((m₁ : ℤ) - (m₂ : ℤ) : ℤ) * (step : ℝ) * (t : ℝ) / (b ^ W : ℝ)) := by
        rw [← e_add, ← e_add]
        congr 1; dsimp only [θ]; push_cast; ring
      calc ((‖gHat b γ W t‖ ^ 2 : ℝ) : ℂ) *
            ((1 / (M : ℂ) ^ 2) * (e ((m₁ : ℝ) * θ) * e (-((m₂ : ℝ) * θ))))
          = (1 / (M : ℂ) ^ 2) *
            ((e ((m₁ : ℝ) * θ) * e (-((m₂ : ℝ) * θ))) * ((‖gHat b γ W t‖ ^ 2 : ℝ) : ℂ)) := by ring
        _ = (1 / (M : ℂ) ^ 2) *
            (e (-(((m₁ : ℤ) - (m₂ : ℤ) : ℤ) : ℝ) * φ) *
             (((‖gHat b γ W t‖ ^ 2 : ℝ) : ℂ) *
              e (((m₁ : ℤ) - (m₂ : ℤ) : ℤ) * (step : ℝ) * (t : ℝ) / (b ^ W : ℝ)))) := by
          rw [hphase]; ring
    rw [Complex.ofReal_sum]
    simp_rw [Complex.ofReal_mul]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro m₁ _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro m₂ _
    rw [← Finset.mul_sum]
  -- Bound the real nonneg LHS by the norm of the RHS
  have hlhs_nn : 0 ≤ ∑ t ∈ Finset.range N,
      ‖gHat b γ W t‖ ^ 2 * fejerKernel M ((step : ℕ) * (t : ℝ) / (b ^ W : ℝ) - φ) := by
    apply Finset.sum_nonneg
    intro t _
    exact mul_nonneg (sq_nonneg _) (fejerKernel_nonneg _ _)
  have hnorm_lhs : ∑ t ∈ Finset.range N,
      ‖gHat b γ W t‖ ^ 2 * fejerKernel M ((step : ℕ) * (t : ℝ) / (b ^ W : ℝ) - φ) =
      ‖((∑ t ∈ Finset.range N,
          ‖gHat b γ W t‖ ^ 2 * fejerKernel M ((step : ℕ) * (t : ℝ) / (b ^ W : ℝ) - φ) : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_of_nonneg hlhs_nn]
  change ∑ t ∈ Finset.range N, ‖gHat b γ W t‖ ^ 2 * fejerKernel M ((step : ℕ) * (t : ℝ) / (b ^ W : ℝ) - φ) ≤ _
  rw [hnorm_lhs, hcomplex, norm_mul]
  have hMnorm : ‖(1 / (M : ℂ) ^ 2)‖ = 1 / (M : ℝ) ^ 2 := by
    rw [norm_div, norm_one, norm_pow, Complex.norm_natCast]
  rw [hMnorm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc ‖∑ m₁ ∈ Finset.range M, ∑ m₂ ∈ Finset.range M,
        e (-(((m₁ : ℤ) - (m₂ : ℤ) : ℤ) : ℝ) * φ) *
        (∑ t ∈ Finset.range N,
          ((‖gHat b γ W t‖ ^ 2 : ℝ) : ℂ) *
            e (((m₁ : ℤ) - (m₂ : ℤ) : ℤ) * (step : ℝ) * (t : ℝ) / (b ^ W : ℝ)))‖
      ≤ ∑ m₁ ∈ Finset.range M, ‖∑ m₂ ∈ Finset.range M,
        e (-(((m₁ : ℤ) - (m₂ : ℤ) : ℤ) : ℝ) * φ) *
        (∑ t ∈ Finset.range N,
          ((‖gHat b γ W t‖ ^ 2 : ℝ) : ℂ) *
            e (((m₁ : ℤ) - (m₂ : ℤ) : ℤ) * (step : ℝ) * (t : ℝ) / (b ^ W : ℝ)))‖ := norm_sum_le _ _
    _ ≤ ∑ m₁ ∈ Finset.range M, ∑ m₂ ∈ Finset.range M,
        ‖e (-(((m₁ : ℤ) - (m₂ : ℤ) : ℤ) : ℝ) * φ) *
        (∑ t ∈ Finset.range N,
          ((‖gHat b γ W t‖ ^ 2 : ℝ) : ℂ) *
            e (((m₁ : ℤ) - (m₂ : ℤ) : ℤ) * (step : ℝ) * (t : ℝ) / (b ^ W : ℝ)))‖ := by
      apply Finset.sum_le_sum
      intro m₁ _
      exact norm_sum_le _ _
    _ = ∑ m₁ ∈ Finset.range M, ∑ m₂ ∈ Finset.range M,
        ‖autocorr b γ W (Int.natAbs ((m₁ : ℤ) - (m₂ : ℤ)) * step)‖ := by
      apply Finset.sum_congr rfl
      intro m₁ _
      apply Finset.sum_congr rfl
      intro m₂ _
      rw [norm_mul, norm_e, one_mul]
      by_cases hle : m₁ ≤ m₂
      · have harg : ∀ t : ℕ,
            ((m₁ : ℤ) - (m₂ : ℤ) : ℤ) * (step : ℝ) * (t : ℝ) / (b ^ W : ℝ) =
            -(((Int.natAbs ((m₁ : ℤ) - (m₂ : ℤ)) * step : ℕ) : ℝ) * (t : ℝ) / (b ^ W : ℝ)) := by
          intro t
          have habs : ((Int.natAbs ((m₁ : ℤ) - (m₂ : ℤ)) : ℕ) : ℤ) = (m₂ : ℤ) - (m₁ : ℤ) := by
            omega
          have habsR : ((Int.natAbs ((m₁ : ℤ) - (m₂ : ℤ)) : ℕ) : ℝ) = (m₂ : ℝ) - (m₁ : ℝ) := by
            have := congrArg (Int.cast (R := ℝ)) habs
            simpa using this
          push_cast
          rw [habsR]; ring
        simp_rw [harg]
        dsimp only [N]
        rw [shifted_parseval_gHat b hb γ W]
      · have hlt : m₂ < m₁ := Nat.lt_of_not_ge hle
        have harg : ∀ t : ℕ,
            ((m₁ : ℤ) - (m₂ : ℤ) : ℤ) * (step : ℝ) * (t : ℝ) / (b ^ W : ℝ) =
            (((Int.natAbs ((m₁ : ℤ) - (m₂ : ℤ)) * step : ℕ) : ℝ) * (t : ℝ) / (b ^ W : ℝ)) := by
          intro t
          have habs : ((Int.natAbs ((m₁ : ℤ) - (m₂ : ℤ)) : ℕ) : ℤ) = (m₁ : ℤ) - (m₂ : ℤ) := by
            omega
          have habsR : ((Int.natAbs ((m₁ : ℤ) - (m₂ : ℤ)) : ℕ) : ℝ) = (m₁ : ℝ) - (m₂ : ℝ) := by
            have := congrArg (Int.cast (R := ℝ)) habs
            simpa using this
          push_cast
          rw [habsR]
        simp_rw [harg]
        rw [← Complex.norm_conj, map_sum]
        have hconj_t : ∀ t ∈ Finset.range N,
            starRingEnd ℂ (((‖gHat b γ W t‖ ^ 2 : ℝ) : ℂ) *
              e (((Int.natAbs ((m₁ : ℤ) - (m₂ : ℤ)) * step : ℕ) : ℝ) * (t : ℝ) / (b ^ W : ℝ))) =
            ((‖gHat b γ W t‖ ^ 2 : ℝ) : ℂ) *
              e (-(((Int.natAbs ((m₁ : ℤ) - (m₂ : ℤ)) * step : ℕ) : ℝ) * (t : ℝ) / (b ^ W : ℝ))) := by
          intro t _
          rw [map_mul, Complex.conj_ofReal, ← e_neg]
        rw [Finset.sum_congr rfl hconj_t]
        dsimp only [N]
        rw [shifted_parseval_gHat b hb γ W]

/-! ### 4. Exact 2-state Carry Transducer Matrix Recurrence -/

/-- The 2x2 carry-transducer matrix `N_d(b, γ)` acting on `(autocorrCarry(_, _, 0), autocorrCarry(_, _, 1))`. -/
noncomputable def carryMat (b : ℕ) (γ : ℝ) (d : ℕ) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun i j =>
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => ((b - d : ℕ) : ℂ) / (b : ℂ)
    | ⟨0, _⟩, ⟨1, _⟩ => ((d : ℂ) / (b : ℂ)) * e ((b : ℝ) * γ)
    | ⟨1, _⟩, ⟨0, _⟩ => (((b - 1 - d : ℕ) : ℂ) / (b : ℂ)) * e (-γ)
    | ⟨1, _⟩, ⟨1, _⟩ => (((d + 1 : ℕ) : ℂ) / (b : ℂ)) * e (((b - 1 : ℕ) : ℝ) * γ)

/-- Exact 1-step carry-transducer recurrence for `autocorrCarry`. -/
theorem autocorrCarry_succ (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (W h : ℕ) (c : Fin 2) :
    autocorrCarry b γ (W + 1) h c =
      e (-(γ * ((h % b : ℕ) : ℝ))) *
        ∑ c' : Fin 2, carryMat b γ (h % b) c c' * autocorrCarry b γ W (h / b) c' := by
  have hb0 : 0 < b := by omega
  have hbne : (b : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hb0.ne'
  have hWne : ((b ^ W : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_pos hb0 W).ne'
  unfold autocorrCarry
  -- Split ∑_{n < b^{W+1}} into ∑_{n₀ < b} ∑_{n' < b^W} via n = n₀ + b * n'
  have hsplit : ∑ n ∈ Finset.range (b ^ (W + 1)),
      e (γ * ((digitSum b (W + 1) n : ℝ) - (digitSum b (W + 1) (n + h + c.val) : ℝ))) =
      ∑ n₀ ∈ Finset.range b, ∑ n' ∈ Finset.range (b ^ W),
        e (γ * ((digitSum b (W + 1) (n₀ + b * n') : ℝ) -
                (digitSum b (W + 1) (n₀ + b * n' + h + c.val) : ℝ))) := by
    rw [pow_succ']
    -- Bijection Finset.range (b * b^W) ↔ Finset.range b × Finset.range (b^W)
    rw [← Finset.sum_product']
    refine Finset.sum_bij (fun n _ => (n % b, n / b)) ?_ ?_ ?_ ?_
    · intro n hn
      rw [Finset.mem_range] at hn
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
      exact ⟨Nat.mod_lt n hb0, Nat.div_lt_of_lt_mul hn⟩
    · intro n₁ _ n₂ _ heq
      have h1 : n₁ % b = n₂ % b := congrArg Prod.fst heq
      have h2 : n₁ / b = n₂ / b := congrArg Prod.snd heq
      have e1 := Nat.mod_add_div n₁ b
      have e2 := Nat.mod_add_div n₂ b
      rw [← e1, ← e2, h1, h2]
    · intro p hp
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
      refine ⟨p.1 + b * p.2, ?_, ?_⟩
      · rw [Finset.mem_range]
        calc p.1 + b * p.2 < b + b * p.2 := Nat.add_lt_add_right hp.1 _
          _ = b * (p.2 + 1) := by ring
          _ ≤ b * b ^ W := Nat.mul_le_mul_left b hp.2
      · ext
        · simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp.1]
        · simp [Nat.add_mul_div_left _ _ hb0, Nat.div_eq_of_lt hp.1]
    · intro n _
      dsimp only
      rw [Nat.mod_add_div]
  rw [hsplit]
  set d := h % b with hd_def
  set h' := h / b with hh'_def
  have hd_lt : d < b := Nat.mod_lt h hb0
  have hh_eq : h = d + b * h' := (Nat.mod_add_div h b).symm
  -- Evaluate each n₀ ∈ Finset.range b according to whether n₀ + d + c.val < b
  have hinner : ∀ n₀ ∈ Finset.range b,
      ∑ n' ∈ Finset.range (b ^ W),
        e (γ * ((digitSum b (W + 1) (n₀ + b * n') : ℝ) -
                (digitSum b (W + 1) (n₀ + b * n' + h + c.val) : ℝ))) =
      if n₀ + d + c.val < b then
        e (-(γ * ((d + c.val : ℕ) : ℝ))) *
          ∑ n' ∈ Finset.range (b ^ W),
            e (γ * ((digitSum b W n' : ℝ) - (digitSum b W (n' + h' + 0) : ℝ)))
      else
        e (γ * ((b : ℝ) - ((d + c.val : ℕ) : ℝ))) *
          ∑ n' ∈ Finset.range (b ^ W),
            e (γ * ((digitSum b W n' : ℝ) - (digitSum b W (n' + h' + 1) : ℝ))) := by
    intro n₀ hn₀
    rw [Finset.mem_range] at hn₀
    have hdig1 : ∀ n', digitSum b (W + 1) (n₀ + b * n') = n₀ + digitSum b W n' := by
      intro n'
      simp only [digitSum, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hn₀,
        Nat.add_mul_div_left _ _ hb0, Nat.div_eq_of_lt hn₀, zero_add]
    by_cases hcarry : n₀ + d + c.val < b
    · rw [if_pos hcarry, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n' _
      have hsum_eq : n₀ + b * n' + h + c.val = (n₀ + d + c.val) + b * (n' + h') := by
        rw [hh_eq]; ring
      have hdig2 : digitSum b (W + 1) (n₀ + b * n' + h + c.val) =
          (n₀ + d + c.val) + digitSum b W (n' + h' + 0) := by
        rw [hsum_eq]
        simp only [digitSum, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hcarry,
          Nat.add_mul_div_left _ _ hb0, Nat.div_eq_of_lt hcarry, zero_add, add_zero]
      rw [hdig1, hdig2, ← e_add]
      congr 1; push_cast; ring
    · rw [if_neg hcarry, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n' _
      have hge : b ≤ n₀ + d + c.val := Nat.le_of_not_lt hcarry
      have hlt2b : n₀ + d + c.val - b < b := by
        have hc : c.val ≤ 1 := Nat.le_of_lt_succ c.isLt
        omega
      have hsum_eq : n₀ + b * n' + h + c.val = (n₀ + d + c.val - b) + b * (n' + h' + 1) := by
        have hsub : (n₀ + d + c.val - b) + b = n₀ + d + c.val := Nat.sub_add_cancel hge
        calc n₀ + b * n' + h + c.val
            = (n₀ + d + c.val) + b * n' + b * h' := by rw [hh_eq]; ring
          _ = ((n₀ + d + c.val - b) + b) + b * n' + b * h' := by rw [hsub]
          _ = (n₀ + d + c.val - b) + b * (n' + h' + 1) := by ring
      have hdig2 : digitSum b (W + 1) (n₀ + b * n' + h + c.val) =
          (n₀ + d + c.val - b) + digitSum b W (n' + h' + 1) := by
        rw [hsum_eq]
        simp only [digitSum, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt2b,
          Nat.add_mul_div_left _ _ hb0, Nat.div_eq_of_lt hlt2b, zero_add]
      rw [hdig1, hdig2, ← e_add]
      congr 1
      have hsubR : ((n₀ + d + c.val - b : ℕ) : ℝ) = (n₀ : ℝ) + (d : ℝ) + (c.val : ℝ) - (b : ℝ) := by
        rw [Nat.cast_sub hge]; push_cast; rfl
      push_cast [hsubR]; ring
  rw [Finset.sum_congr rfl hinner]
  -- Count how many n₀ < b satisfy n₀ + d + c.val < b vs ≥ b
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have hcard1 : (Finset.filter (fun n₀ => n₀ + d + c.val < b) (Finset.range b)).card =
      b - d - c.val := by
    have hfilt : Finset.filter (fun n₀ => n₀ + d + c.val < b) (Finset.range b) =
        Finset.range (b - d - c.val) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [hfilt, Finset.card_range]
  have hcard2 : (Finset.filter (fun n₀ => ¬ n₀ + d + c.val < b) (Finset.range b)).card =
      d + c.val := by
    have h1 := Finset.card_filter_add_card_filter_not (s := Finset.range b)
      (p := fun n₀ => n₀ + d + c.val < b)
    rw [Finset.card_range, hcard1] at h1
    have hc : c.val ≤ 1 := Nat.le_of_lt_succ c.isLt
    omega
  rw [hcard1, hcard2]
  rw [Fin.sum_univ_two]
  fin_cases c
  · -- c = 0
    dsimp only [Fin.isValue]
    simp only [Fin.val_zero, Fin.val_one, add_zero, Nat.sub_zero, carryMat]
    have hpow : (b : ℂ) ^ (W + 1) = (b : ℂ) * (b : ℂ) ^ W := by rw [pow_succ']
    rw [hpow]
    have he1 : e (-(γ * (d : ℝ))) * e ((b : ℝ) * γ) = e (γ * ((b : ℝ) - (d : ℝ))) := by
      rw [← e_add]; congr 1; ring
    rw [← he1]; ring
  · -- c = 1
    dsimp only [Fin.isValue]
    simp only [Fin.val_one, carryMat]
    have hpow : (b : ℂ) ^ (W + 1) = (b : ℂ) * (b : ℂ) ^ W := by rw [pow_succ']
    rw [hpow]
    have hsub_comm : b - d - 1 = b - 1 - d := by omega
    rw [hsub_comm]
    have he0 : e (-(γ * (d : ℝ))) * e (-γ) = e (-(γ * ((d + 1 : ℕ) : ℝ))) := by
      rw [← e_add]; congr 1; push_cast; ring
    have he1 : e (-(γ * (d : ℝ))) * e (((b - 1 : ℕ) : ℝ) * γ) =
        e (γ * ((b : ℝ) - ((d + 1 : ℕ) : ℝ))) := by
      rw [← e_add]; congr 1
      have hb1 : ((b - 1 : ℕ) : ℝ) = (b : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ b)]; simp
      rw [hb1]; push_cast; ring
    simp only [Fin.val_zero, Fin.val_one]
    rw [← he0, ← he1]; ring

/-! ### 5. Exact Row-ℓ¹ Conservation (PT-H4-12312A: `column_l1_conservation`) -/

/-- Row-ℓ¹ norm of a 2x2 complex matrix at row `c`. -/
noncomputable def rowL1 (M : Matrix (Fin 2) (Fin 2) ℂ) (c : Fin 2) : ℝ :=
  ∑ j : Fin 2, ‖M c j‖

/-- Exact row-ℓ¹ conservation of `carryMat`: for every `b ≥ 2`, `γ`, `d < b`, and `c ∈ {0, 1}`,
    `∑_{j} ‖carryMat b γ d c j‖ = 1`. -/
theorem carryMat_rowL1_eq_one (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (d : ℕ) (hd : d < b) (c : Fin 2) :
    rowL1 (carryMat b γ d) c = 1 := by
  unfold rowL1
  rw [Fin.sum_univ_two]
  have hbpos : (0 : ℝ) < b := by positivity
  fin_cases c
  · simp only [Fin.zero_eta, carryMat, norm_mul, norm_div, Complex.norm_natCast, norm_e, mul_one]
    have hsub : ((b - d : ℕ) : ℝ) = (b : ℝ) - (d : ℝ) := Nat.cast_sub hd.le
    rw [hsub]
    field_simp [hbpos.ne']
    ring
  · simp only [Fin.mk_one, carryMat, norm_mul, norm_div, Complex.norm_natCast, norm_e, mul_one]
    have hsub : ((b - 1 - d : ℕ) : ℝ) = (b : ℝ) - 1 - (d : ℝ) := by
      have : d + 1 ≤ b := hd
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      simp
    rw [hsub]
    push_cast
    field_simp [hbpos.ne']
    ring

/-- Submultiplicativity of row-ℓ¹ norms for matrix products. -/
lemma rowL1_mul_le (A B : Matrix (Fin 2) (Fin 2) ℂ) (c : Fin 2)
    (hB : ∀ j : Fin 2, rowL1 B j ≤ 1) :
    rowL1 (A * B) c ≤ rowL1 A c := by
  unfold rowL1
  calc ∑ k : Fin 2, ‖(A * B) c k‖
      = ∑ k : Fin 2, ‖∑ j : Fin 2, A c j * B j k‖ := by
        simp [Matrix.mul_apply]
    _ ≤ ∑ k : Fin 2, ∑ j : Fin 2, ‖A c j‖ * ‖B j k‖ := by
        apply Finset.sum_le_sum
        intro k _
        calc ‖∑ j : Fin 2, A c j * B j k‖
            ≤ ∑ j : Fin 2, ‖A c j * B j k‖ := norm_sum_le _ _
          _ = ∑ j : Fin 2, ‖A c j‖ * ‖B j k‖ := by simp_rw [norm_mul]
    _ = ∑ j : Fin 2, ‖A c j‖ * (∑ k : Fin 2, ‖B j k‖) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j _
        rw [← Finset.mul_sum]
    _ ≤ ∑ j : Fin 2, ‖A c j‖ * 1 := by
        apply Finset.sum_le_sum
        intro j _
        exact mul_le_mul_of_nonneg_left (hB j) (norm_nonneg _)
    _ = ∑ j : Fin 2, ‖A c j‖ := by simp

/-- Every 3-digit product `N_{d0} * N_{d1} * N_{d2}` has row-ℓ¹ norm ≤ 1. -/
lemma carryMat3_rowL1_le_one (b : ℕ) (hb : 2 ≤ b) (γ : ℝ)
    (d₀ d₁ d₂ : ℕ) (h0 : d₀ < b) (h1 : d₁ < b) (h2 : d₂ < b) (c : Fin 2) :
    rowL1 (carryMat b γ d₀ * carryMat b γ d₁ * carryMat b γ d₂) c ≤ 1 := by
  calc rowL1 (carryMat b γ d₀ * carryMat b γ d₁ * carryMat b γ d₂) c
      ≤ rowL1 (carryMat b γ d₀ * carryMat b γ d₁) c :=
        rowL1_mul_le _ _ c (fun j => (carryMat_rowL1_eq_one b hb γ d₂ h2 j).le)
    _ ≤ rowL1 (carryMat b γ d₀) c :=
        rowL1_mul_le _ _ c (fun j => (carryMat_rowL1_eq_one b hb γ d₁ h1 j).le)
    _ = 1 := carryMat_rowL1_eq_one b hb γ d₀ h0 c

/-! ### 6. Quantitative Complex Triangle-Inequality Contraction -/

/-- Exact modulus-squared identity: `‖a + c * e(θ)‖^2 = (a + c)^2 - 4 a c sin²(π θ)`. -/
lemma complex_add_e_norm_sq (a c θ : ℝ) :
    ‖(a : ℂ) + (c : ℂ) * e θ‖ ^ 2 = (a + c) ^ 2 - 4 * a * c * Real.sin (Real.pi * θ) ^ 2 := by
  have he : e θ = ((Real.cos (2 * Real.pi * θ) : ℝ) : ℂ) +
      ((Real.sin (2 * Real.pi * θ) : ℝ) : ℂ) * Complex.I := by
    unfold e
    have harg : (2 : ℂ) * Real.pi * Complex.I * (θ : ℂ) =
        ((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [harg, Complex.exp_mul_I]
    simp [Complex.ofReal_cos, Complex.ofReal_sin]
  rw [he]
  have hre : ((a : ℂ) + (c : ℂ) * (↑(Real.cos (2 * Real.pi * θ)) + ↑(Real.sin (2 * Real.pi * θ)) * Complex.I)).re =
      a + c * Real.cos (2 * Real.pi * θ) := by
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have him : ((a : ℂ) + (c : ℂ) * (↑(Real.cos (2 * Real.pi * θ)) + ↑(Real.sin (2 * Real.pi * θ)) * Complex.I)).im =
      c * Real.sin (2 * Real.pi * θ) := by
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]
  have hcs : Real.cos (2 * Real.pi * θ) ^ 2 + Real.sin (2 * Real.pi * θ) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq _
  have hdouble : Real.cos (2 * Real.pi * θ) = 1 - 2 * Real.sin (Real.pi * θ) ^ 2 := by
    have := Real.cos_two_mul (Real.pi * θ)
    have h2 : 2 * (Real.pi * θ) = 2 * Real.pi * θ := by ring
    rw [h2] at this
    have hsc := Real.sin_sq_add_cos_sq (Real.pi * θ)
    nlinarith
  calc (a + c * Real.cos (2 * Real.pi * θ)) * (a + c * Real.cos (2 * Real.pi * θ)) +
        c * Real.sin (2 * Real.pi * θ) * (c * Real.sin (2 * Real.pi * θ))
      = a ^ 2 + 2 * a * c * Real.cos (2 * Real.pi * θ) +
        c ^ 2 * (Real.cos (2 * Real.pi * θ) ^ 2 + Real.sin (2 * Real.pi * θ) ^ 2) := by ring
    _ = a ^ 2 + 2 * a * c * (1 - 2 * Real.sin (Real.pi * θ) ^ 2) + c ^ 2 * 1 := by rw [hcs, hdouble]
    _ = (a + c) ^ 2 - 4 * a * c * Real.sin (Real.pi * θ) ^ 2 := by ring

/-- Quantitative complex triangle-inequality contraction:
    for `a, c ≥ 0` with `a + c > 0`, `‖a + c e(θ)‖ ≤ (a + c) - (2 a c / (a + c)) sin²(π θ)`. -/
theorem complex_add_e_norm_le {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hpos : 0 < a + c) (θ : ℝ) :
    ‖(a : ℂ) + (c : ℂ) * e θ‖ ≤ (a + c) - (2 * a * c / (a + c)) * Real.sin (Real.pi * θ) ^ 2 := by
  set S := a + c
  set δ := (2 * a * c / S) * Real.sin (Real.pi * θ) ^ 2
  have hSpos : 0 < S := hpos
  have hδ_le : δ ≤ S := by
    have hsin : Real.sin (Real.pi * θ) ^ 2 ≤ 1 := Real.sin_sq_le_one _
    have hac : 2 * a * c ≤ S ^ 2 := by nlinarith [sq_nonneg (a - c)]
    calc δ = (2 * a * c / S) * Real.sin (Real.pi * θ) ^ 2 := rfl
      _ ≤ (2 * a * c / S) * 1 := mul_le_mul_of_nonneg_left hsin (by positivity)
      _ = 2 * a * c / S := mul_one _
      _ ≤ S ^ 2 / S := div_le_div_of_nonneg_right hac hSpos.le
      _ = S := by field_simp [hSpos.ne']
  have hnn : 0 ≤ S - δ := sub_nonneg.mpr hδ_le
  have hsq : ‖(a : ℂ) + (c : ℂ) * e θ‖ ^ 2 ≤ (S - δ) ^ 2 := by
    rw [complex_add_e_norm_sq]
    have h2Sδ : 2 * S * δ = 4 * a * c * Real.sin (Real.pi * θ) ^ 2 := by
      dsimp only [δ]; field_simp [hSpos.ne']; ring
    nlinarith [sq_nonneg δ]
  nlinarith [norm_nonneg ((a : ℂ) + (c : ℂ) * e θ)]

/-! ### 7. Universal All-Base 3-Digit Witness & Average Contraction (Q12312 Thm 3.3) -/

/-- Exact contraction factor for witness block `(0, b-1, 0)` at row 0. -/
theorem witness_0_bm1_0_row0 (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) :
    rowL1 (carryMat b γ 0 * carryMat b γ (b - 1) * carryMat b γ 0) 0 ≤
      1 - (4 * ((b : ℝ) - 1) / ((b : ℝ) ^ 2 * ((b : ℝ) + 1))) *
        Real.sin (Real.pi * (((b : ℝ) - 1) * γ)) ^ 2 := by
  have hbpos : (0 : ℝ) < b := by positivity
  have hb1 : ((b - 1 : ℕ) : ℝ) = (b : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ b)]; simp
  -- Step 1: reduce to row 0 of carryMat 0 * carryMat (b-1) using rowL1_mul_le
  have hstep1 : rowL1 (carryMat b γ 0 * carryMat b γ (b - 1) * carryMat b γ 0) 0 ≤
      rowL1 (carryMat b γ 0 * carryMat b γ (b - 1)) 0 :=
    rowL1_mul_le _ _ 0 (fun j => (carryMat_rowL1_eq_one b hb γ 0 (by omega) j).le)
  -- Step 2: compute carryMat b γ 0 * carryMat b γ (b - 1) explicitly at row 0
  -- Wait: carryMat 0 has row 0 = (1, 0), so (carryMat 0 * carryMat (b-1)) row 0 = carryMat (b-1) row 0!
  -- Ah! For row 0 to contract, we need N_{b-1} * N_0 (which is M_0^T * M_{b-1}^T = (M_{b-1} M_0)^T)!
  -- Let's check: carryMat (b-1) has row 0 = (1/b, ((b-1)/b) e(b γ)).
  -- Then (carryMat (b-1) * carryMat 0) row 0 col 0 = 1/b * 1 + ((b-1)/b) e(bγ) * ((b-1)/b) e(-γ)
  --   = 1/b + ((b-1)^2/b^2) e((b-1)γ) !!
  -- YES! Because N_d = M_d^T, the order reverses: M_0 M_{b-1} M_0 transposed is N_0 N_{b-1} N_0,
  -- wait: N_0 has row 0 = (1, 0), so row 0 of (N_0 * N_{b-1} * N_0) = row 0 of (N_{b-1} * N_0)!!
  have hrow0 : ∀ j : Fin 2,
      (carryMat b γ 0 * carryMat b γ (b - 1) * carryMat b γ 0) 0 j =
      (carryMat b γ (b - 1) * carryMat b γ 0) 0 j := by
    intro j
    rw [Matrix.mul_assoc]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.zero_eta, carryMat]
    have hbne : (b : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp [div_self hbne]
  have hL1_eq : rowL1 (carryMat b γ 0 * carryMat b γ (b - 1) * carryMat b γ 0) 0 =
      rowL1 (carryMat b γ (b - 1) * carryMat b γ 0) 0 := by
    unfold rowL1
    exact Finset.sum_congr rfl (fun j _ => by rw [hrow0 j])
  rw [hL1_eq]
  unfold rowL1
  rw [Fin.sum_univ_two]
  -- Compute entry (0, 0) and entry (0, 1) of carryMat (b-1) * carryMat 0
  have he00 : (carryMat b γ (b - 1) * carryMat b γ 0) 0 0 =
      ((1 / (b : ℝ) : ℝ) : ℂ) +
      ((((b : ℝ) - 1) ^ 2 / (b : ℝ) ^ 2 : ℝ) : ℂ) * e (((b : ℝ) - 1) * γ) := by
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one, carryMat]
    have hbb1 : b - (b - 1) = 1 := by omega
    have hsub0 : b - 1 - 0 = b - 1 := by omega
    rw [hbb1, hsub0]
    have hbne : (b : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have heprod : e ((b : ℝ) * γ) * e (-γ) = e (((b : ℝ) - 1) * γ) := by
      rw [← e_add]; congr 1; ring
    have hb1C : ((b - 1 : ℕ) : ℂ) = (b : ℂ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ b)]; simp
    rw [hb1C]
    calc ((1 : ℕ) : ℂ) / (b : ℂ) * ((b - 0 : ℕ) / (b : ℂ)) +
          ((b : ℂ) - 1) / (b : ℂ) * e ((b : ℝ) * γ) * (((b : ℂ) - 1) / (b : ℂ) * e (-γ))
        = (1 / (b : ℂ)) + (((b : ℂ) - 1) ^ 2 / (b : ℂ) ^ 2) * (e ((b : ℝ) * γ) * e (-γ)) := by
          simp only [Nat.sub_zero, Nat.cast_one]
          field_simp [hbne]
      _ = ((1 / (b : ℝ) : ℝ) : ℂ) +
          ((((b : ℝ) - 1) ^ 2 / (b : ℝ) ^ 2 : ℝ) : ℂ) * e (((b : ℝ) - 1) * γ) := by
          rw [heprod]; push_cast; rfl
  have he01_norm : ‖(carryMat b γ (b - 1) * carryMat b γ 0) 0 1‖ = ((b : ℝ) - 1) / (b : ℝ) ^ 2 := by
    simp only [Matrix.mul_apply, Fin.sum_univ_two, carryMat]
    have hbb1 : b - (b - 1) = 1 := by omega
    rw [hbb1]
    simp only [Nat.cast_zero, zero_div, zero_mul, mul_zero, zero_add, Nat.cast_one]
    rw [norm_mul, norm_mul, norm_mul, norm_div, norm_div, Complex.norm_natCast, Complex.norm_natCast,
      norm_one, norm_e, norm_e, mul_one, mul_one]
    rw [hb1]; ring
  rw [he00, he01_norm]
  set a : ℝ := 1 / (b : ℝ)
  set c : ℝ := ((b : ℝ) - 1) ^ 2 / (b : ℝ) ^ 2
  have ha : 0 ≤ a := by positivity
  have hc : 0 ≤ c := by positivity
  have hpos : 0 < a + c := by
    have : 0 < a := by positivity
    linarith
  have hcontr := complex_add_e_norm_le ha hc hpos (((b : ℝ) - 1) * γ)
  have hsum_one : a + c + ((b : ℝ) - 1) / (b : ℝ) ^ 2 = 1 := by
    dsimp only [a, c]; field_simp [hbpos.ne']; ring
  have hcoeff : 4 * ((b : ℝ) - 1) / ((b : ℝ) ^ 2 * ((b : ℝ) + 1)) ≤ 2 * a * c / (a + c) := by
    dsimp only [a, c]
    have hb2 : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
    have hdenom1 : 0 < (b : ℝ) ^ 2 * ((b : ℝ) + 1) := by positivity
    have hdenom2 : 0 < 1 / (b : ℝ) + ((b : ℝ) - 1) ^ 2 / (b : ℝ) ^ 2 := hpos
    rw [div_le_div_iff₀ hdenom1 hdenom2]
    have hclear : (1 / (b : ℝ) + ((b : ℝ) - 1) ^ 2 / (b : ℝ) ^ 2) =
        ((b : ℝ) ^ 2 - (b : ℝ) + 1) / (b : ℝ) ^ 2 := by field_simp [hbpos.ne']; ring
    rw [hclear]
    have hclear2 : 2 * (1 / (b : ℝ)) * (((b : ℝ) - 1) ^ 2 / (b : ℝ) ^ 2) * ((b : ℝ) ^ 2 * ((b : ℝ) + 1)) =
        2 * ((b : ℝ) - 1) ^ 2 * ((b : ℝ) + 1) / (b : ℝ) := by field_simp [hbpos.ne']
    rw [hclear2]
    have hclear1 : 4 * ((b : ℝ) - 1) * (((b : ℝ) ^ 2 - (b : ℝ) + 1) / (b : ℝ) ^ 2) =
        4 * ((b : ℝ) - 1) * ((b : ℝ) ^ 2 - (b : ℝ) + 1) / (b : ℝ) ^ 2 := by ring
    rw [hclear1]
    rw [div_le_div_iff₀ (by positivity) hbpos]
    have hdiff : 2 * ((b : ℝ) - 1) ^ 2 * ((b : ℝ) + 1) * (b : ℝ) ^ 2 -
        4 * ((b : ℝ) - 1) * ((b : ℝ) ^ 2 - (b : ℝ) + 1) * (b : ℝ) =
        2 * (b : ℝ) * ((b : ℝ) - 1) * ((b : ℝ) - 2) * ((b : ℝ) ^ 2 + 1) := by ring
    have hbm1 : 0 ≤ (b : ℝ) - 1 := by linarith
    have hbm2 : 0 ≤ (b : ℝ) - 2 := by linarith
    have hnn : 0 ≤ 2 * (b : ℝ) * ((b : ℝ) - 1) * ((b : ℝ) - 2) * ((b : ℝ) ^ 2 + 1) := by positivity
    linarith
  have hsin_nn : 0 ≤ Real.sin (Real.pi * (((b : ℝ) - 1) * γ)) ^ 2 := sq_nonneg _
  nlinarith

/-- Exact contraction factor for witness block `(b-1, 0, b-1)` at row 1. -/
theorem witness_bm1_0_bm1_row1 (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) :
    rowL1 (carryMat b γ (b - 1) * carryMat b γ 0 * carryMat b γ (b - 1)) 1 ≤
      1 - (4 * ((b : ℝ) - 1) / ((b : ℝ) ^ 2 * ((b : ℝ) + 1))) *
        Real.sin (Real.pi * (((b : ℝ) - 1) * γ)) ^ 2 := by
  have hbpos : (0 : ℝ) < b := by positivity
  have hb1 : ((b - 1 : ℕ) : ℝ) = (b : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ b)]; simp
  have hb1C : ((b - 1 : ℕ) : ℂ) = (b : ℂ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ b)]; simp
  -- Row 1 of carryMat (b-1) is (0, e((b-1)γ)), so row 1 of (N_{b-1} * N_0 * N_{b-1})
  -- is e((b-1)γ) times row 1 of (N_0 * N_{b-1})!
  have hrow1 : ∀ j : Fin 2,
      (carryMat b γ (b - 1) * carryMat b γ 0 * carryMat b γ (b - 1)) 1 j =
      e (((b - 1 : ℕ) : ℝ) * γ) * (carryMat b γ 0 * carryMat b γ (b - 1)) 1 j := by
    intro j
    rw [Matrix.mul_assoc]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.mk_one, carryMat]
    have hsub : b - 1 - (b - 1) = 0 := by omega
    have hadd : b - 1 + 1 = b := by omega
    rw [hsub, hadd]
    have hbne : (b : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp [div_self hbne]
  have hL1_eq : rowL1 (carryMat b γ (b - 1) * carryMat b γ 0 * carryMat b γ (b - 1)) 1 =
      rowL1 (carryMat b γ 0 * carryMat b γ (b - 1)) 1 := by
    unfold rowL1
    apply Finset.sum_congr rfl
    intro j _
    rw [hrow1 j, norm_mul, norm_e, one_mul]
  rw [hL1_eq]
  unfold rowL1
  rw [Fin.sum_univ_two]
  -- Compute entry (1, 0) and entry (1, 1) of carryMat 0 * carryMat (b-1)
  have he10_norm : ‖(carryMat b γ 0 * carryMat b γ (b - 1)) 1 0‖ = ((b : ℝ) - 1) / (b : ℝ) ^ 2 := by
    simp only [Matrix.mul_apply, Fin.sum_univ_two, carryMat]
    have hbb1 : b - (b - 1) = 1 := by omega
    have hsub0 : b - 1 - 0 = b - 1 := by omega
    have hsub1 : b - 1 - (b - 1) = 0 := by omega
    rw [hbb1, hsub0, hsub1]
    simp only [Nat.cast_zero, zero_div, zero_mul, mul_zero, add_zero, Nat.cast_one]
    rw [norm_mul, norm_mul, norm_div, norm_div, Complex.norm_natCast, Complex.norm_natCast,
      norm_one, norm_e, mul_one]
    rw [hb1]; ring
  have he11_norm : ‖(carryMat b γ 0 * carryMat b γ (b - 1)) 1 1‖ =
      ‖((1 / (b : ℝ) : ℝ) : ℂ) +
        ((((b : ℝ) - 1) ^ 2 / (b : ℝ) ^ 2 : ℝ) : ℂ) * e (-(((b : ℝ) - 1) * γ))‖ := by
    have he11 : (carryMat b γ 0 * carryMat b γ (b - 1)) 1 1 =
        e (2 * (((b : ℝ) - 1) * γ)) *
        (((1 / (b : ℝ) : ℝ) : ℂ) +
         ((((b : ℝ) - 1) ^ 2 / (b : ℝ) ^ 2 : ℝ) : ℂ) * e (-(((b : ℝ) - 1) * γ))) := by
      simp only [Matrix.mul_apply, Fin.sum_univ_two, carryMat]
      have hsub0 : b - 1 - 0 = b - 1 := by omega
      have hadd : b - 1 + 1 = b := by omega
      rw [hsub0, hadd]
      have hbne : (b : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have he1 : e (-γ) * e ((b : ℝ) * γ) =
          e (2 * (((b : ℝ) - 1) * γ)) * e (-(((b : ℝ) - 1) * γ)) := by
        rw [← e_add, ← e_add]; congr 1; ring
      have he2 : e (((b - 1 : ℕ) : ℝ) * γ) * e (((b - 1 : ℕ) : ℝ) * γ) =
          e (2 * (((b : ℝ) - 1) * γ)) := by
        rw [← e_add, hb1]; congr 1; ring
      rw [hb1C]
      calc ((b : ℂ) - 1) / (b : ℂ) * e (-γ) * (((b : ℂ) - 1) / (b : ℂ) * e ((b : ℝ) * γ)) +
            ((0 + 1 : ℕ) : ℂ) / (b : ℂ) * e (((b - 1 : ℕ) : ℝ) * γ) *
              ((b : ℂ) / (b : ℂ) * e (((b - 1 : ℕ) : ℝ) * γ))
          = (((b : ℂ) - 1) ^ 2 / (b : ℂ) ^ 2) * (e (-γ) * e ((b : ℝ) * γ)) +
            (1 / (b : ℂ)) * (e (((b - 1 : ℕ) : ℝ) * γ) * e (((b - 1 : ℕ) : ℝ) * γ)) := by
            simp only [zero_add, Nat.cast_one]
            field_simp [hbne]
        _ = e (2 * (((b : ℝ) - 1) * γ)) *
            (((1 / (b : ℝ) : ℝ) : ℂ) +
             ((((b : ℝ) - 1) ^ 2 / (b : ℝ) ^ 2 : ℝ) : ℂ) * e (-(((b : ℝ) - 1) * γ))) := by
            rw [he1, he2]; push_cast; ring
    rw [he11, norm_mul, norm_e, one_mul]
  rw [he10_norm, he11_norm]
  set a : ℝ := 1 / (b : ℝ)
  set c : ℝ := ((b : ℝ) - 1) ^ 2 / (b : ℝ) ^ 2
  have ha : 0 ≤ a := by positivity
  have hc : 0 ≤ c := by positivity
  have hpos : 0 < a + c := by
    have : 0 < a := by positivity
    linarith
  have hcontr := complex_add_e_norm_le ha hc hpos (-(((b : ℝ) - 1) * γ))
  have hsin_eq : Real.sin (Real.pi * -(((b : ℝ) - 1) * γ)) ^ 2 =
      Real.sin (Real.pi * (((b : ℝ) - 1) * γ)) ^ 2 := by
    rw [mul_neg, Real.sin_neg, neg_sq]
  rw [hsin_eq] at hcontr
  have hsum_one : a + c + ((b : ℝ) - 1) / (b : ℝ) ^ 2 = 1 := by
    dsimp only [a, c]; field_simp [hbpos.ne']; ring
  have hcoeff : 4 * ((b : ℝ) - 1) / ((b : ℝ) ^ 2 * ((b : ℝ) + 1)) ≤ 2 * a * c / (a + c) := by
    dsimp only [a, c]
    have hb2 : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
    have hdenom1 : 0 < (b : ℝ) ^ 2 * ((b : ℝ) + 1) := by positivity
    have hdenom2 : 0 < 1 / (b : ℝ) + ((b : ℝ) - 1) ^ 2 / (b : ℝ) ^ 2 := hpos
    rw [div_le_div_iff₀ hdenom1 hdenom2]
    have hclear : (1 / (b : ℝ) + ((b : ℝ) - 1) ^ 2 / (b : ℝ) ^ 2) =
        ((b : ℝ) ^ 2 - (b : ℝ) + 1) / (b : ℝ) ^ 2 := by field_simp [hbpos.ne']; ring
    rw [hclear]
    have hclear2 : 2 * (1 / (b : ℝ)) * (((b : ℝ) - 1) ^ 2 / (b : ℝ) ^ 2) * ((b : ℝ) ^ 2 * ((b : ℝ) + 1)) =
        2 * ((b : ℝ) - 1) ^ 2 * ((b : ℝ) + 1) / (b : ℝ) := by field_simp [hbpos.ne']
    rw [hclear2]
    have hclear1 : 4 * ((b : ℝ) - 1) * (((b : ℝ) ^ 2 - (b : ℝ) + 1) / (b : ℝ) ^ 2) =
        4 * ((b : ℝ) - 1) * ((b : ℝ) ^ 2 - (b : ℝ) + 1) / (b : ℝ) ^ 2 := by ring
    rw [hclear1]
    rw [div_le_div_iff₀ (by positivity) hbpos]
    have hdiff : 2 * ((b : ℝ) - 1) ^ 2 * ((b : ℝ) + 1) * (b : ℝ) ^ 2 -
        4 * ((b : ℝ) - 1) * ((b : ℝ) ^ 2 - (b : ℝ) + 1) * (b : ℝ) =
        2 * (b : ℝ) * ((b : ℝ) - 1) * ((b : ℝ) - 2) * ((b : ℝ) ^ 2 + 1) := by ring
    have hbm1 : 0 ≤ (b : ℝ) - 1 := by linarith
    have hbm2 : 0 ≤ (b : ℝ) - 2 := by linarith
    have hnn : 0 ≤ 2 * (b : ℝ) * ((b : ℝ) - 1) * ((b : ℝ) - 2) * ((b : ℝ) ^ 2 + 1) := by positivity
    linarith
  have hsin_nn : 0 ≤ Real.sin (Real.pi * (((b : ℝ) - 1) * γ)) ^ 2 := sq_nonneg _
  nlinarith

/-- The explicit Q12312 Thm 3.3 3-digit contraction constant `λ₃(b, γ)`. -/
noncomputable def lambda3 (b : ℕ) (γ : ℝ) : ℝ :=
  1 - (4 * ((b : ℝ) - 1) / ((b : ℝ) ^ 5 * ((b : ℝ) + 1))) *
    Real.sin (Real.pi * (((b : ℝ) - 1) * γ)) ^ 2

lemma lambda3_lt_one (b : ℕ) (hb : 2 ≤ b) (γ : ℝ)
    (hγ : ∀ k : ℤ, ((b : ℝ) - 1) * γ ≠ (k : ℝ)) :
    lambda3 b γ < 1 := by
  unfold lambda3
  have hb2 : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hbm1 : 0 < (b : ℝ) - 1 := by linarith
  have hcoeff : 0 < 4 * ((b : ℝ) - 1) / ((b : ℝ) ^ 5 * ((b : ℝ) + 1)) := by positivity
  have hsin_ne : Real.sin (Real.pi * (((b : ℝ) - 1) * γ)) ≠ 0 := by
    intro h0
    rw [Real.sin_eq_zero_iff] at h0
    rcases h0 with ⟨k, hk⟩
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have heq : ((b : ℝ) - 1) * γ = (k : ℝ) := by
      apply mul_left_cancel₀ hpi
      linarith
    exact hγ k heq
  have hsin_pos : 0 < Real.sin (Real.pi * (((b : ℝ) - 1) * γ)) ^ 2 := sq_pos_of_ne_zero hsin_ne
  nlinarith

lemma lambda3_nonneg (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) : 0 ≤ lambda3 b γ := by
  unfold lambda3
  have hb2 : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hsin : Real.sin (Real.pi * (((b : ℝ) - 1) * γ)) ^ 2 ≤ 1 := Real.sin_sq_le_one _
  have hcoeff : 4 * ((b : ℝ) - 1) / ((b : ℝ) ^ 5 * ((b : ℝ) + 1)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have hb5 : (4 : ℝ) ≤ (b : ℝ) ^ 5 := by
      calc (4 : ℝ) ≤ (2 : ℝ) ^ 5 := by norm_num
        _ ≤ (b : ℝ) ^ 5 := pow_le_pow_left₀ (by norm_num) hb2 5
    nlinarith
  nlinarith [sq_nonneg (Real.sin (Real.pi * (((b : ℝ) - 1) * γ)))]

/-- **Main 3-Digit Contraction Theorem (Q12312 Thm 3.3 / PT-H4-12312A)**:
    For EVERY integer base `b ≥ 2`, `γ ∈ ℝ`, and carry `c ∈ {0, 1}`,
    the average row-ℓ¹ norm over all `b³` 3-digit blocks is at most `λ₃(b, γ)`. -/
theorem three_digit_avg_contraction (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (c : Fin 2) :
    (1 / ((b : ℝ) ^ 3)) *
      ∑ d₀ ∈ Finset.range b, ∑ d₁ ∈ Finset.range b, ∑ d₂ ∈ Finset.range b,
        rowL1 (carryMat b γ d₀ * carryMat b γ d₁ * carryMat b γ d₂) c ≤
    lambda3 b γ := by
  set δ := (4 * ((b : ℝ) - 1) / ((b : ℝ) ^ 2 * ((b : ℝ) + 1))) *
    Real.sin (Real.pi * (((b : ℝ) - 1) * γ)) ^ 2
  have hbpos : (0 : ℝ) < b := by positivity
  -- Helper: if f ≤ 1 everywhere on S and f(w) ≤ 1 - δ at one witness w ∈ S, then ∑_S f ≤ |S| - δ
  have hsum_witness : ∀ (w₀ w₁ w₂ : ℕ), w₀ < b → w₁ < b → w₂ < b →
      rowL1 (carryMat b γ w₀ * carryMat b γ w₁ * carryMat b γ w₂) c ≤ 1 - δ →
      ∑ d₀ ∈ Finset.range b, ∑ d₁ ∈ Finset.range b, ∑ d₂ ∈ Finset.range b,
        rowL1 (carryMat b γ d₀ * carryMat b γ d₁ * carryMat b γ d₂) c ≤ (b : ℝ) ^ 3 - δ := by
    intro w₀ w₁ w₂ hw0 hw1 hw2 hw
    -- Rewrite triple sum as sum over (range b ×ˢ range b ×ˢ range b)
    have hbound : ∑ d₀ ∈ Finset.range b, ∑ d₁ ∈ Finset.range b, ∑ d₂ ∈ Finset.range b,
          rowL1 (carryMat b γ d₀ * carryMat b γ d₁ * carryMat b γ d₂) c ≤
        ∑ d₀ ∈ Finset.range b, ∑ d₁ ∈ Finset.range b, ∑ d₂ ∈ Finset.range b,
          (if d₀ = w₀ ∧ d₁ = w₁ ∧ d₂ = w₂ then (1 - δ) else (1 : ℝ)) := by
      apply Finset.sum_le_sum; intro d₀ hd0
      apply Finset.sum_le_sum; intro d₁ hd1
      apply Finset.sum_le_sum; intro d₂ hd2
      split_ifs with heq
      · rcases heq with ⟨rfl, rfl, rfl⟩; exact hw
      · exact carryMat3_rowL1_le_one b hb γ d₀ d₁ d₂
          (Finset.mem_range.mp hd0) (Finset.mem_range.mp hd1) (Finset.mem_range.mp hd2) c
    have heval : ∑ d₀ ∈ Finset.range b, ∑ d₁ ∈ Finset.range b, ∑ d₂ ∈ Finset.range b,
          (if d₀ = w₀ ∧ d₁ = w₁ ∧ d₂ = w₂ then (1 - δ) else (1 : ℝ)) =
        (b : ℝ) ^ 3 - δ := by
      have hrewrite : ∀ d₀ d₁ d₂ : ℕ,
          (if d₀ = w₀ ∧ d₁ = w₁ ∧ d₂ = w₂ then (1 - δ) else (1 : ℝ)) =
          (1 : ℝ) - (if d₀ = w₀ ∧ d₁ = w₁ ∧ d₂ = w₂ then δ else 0) := by
        intro d₀ d₁ d₂; split_ifs <;> ring
      simp_rw [hrewrite, Finset.sum_sub_distrib]
      have hones : ∑ _d₀ ∈ Finset.range b, ∑ _d₁ ∈ Finset.range b, ∑ _d₂ ∈ Finset.range b, (1 : ℝ) =
          (b : ℝ) ^ 3 := by
        simp [pow_three]
      have hdelta : ∑ d₀ ∈ Finset.range b, ∑ d₁ ∈ Finset.range b, ∑ d₂ ∈ Finset.range b,
          (if d₀ = w₀ ∧ d₁ = w₁ ∧ d₂ = w₂ then δ else 0) = δ := by
        have hstep1 : ∀ d₀ d₁ : ℕ,
            ∑ d₂ ∈ Finset.range b, (if d₀ = w₀ ∧ d₁ = w₁ ∧ d₂ = w₂ then δ else 0) =
            if d₀ = w₀ ∧ d₁ = w₁ then δ else 0 := by
          intro d₀ d₁
          by_cases h01 : d₀ = w₀ ∧ d₁ = w₁
          · rw [if_pos h01]
            have : ∀ d₂, (if d₀ = w₀ ∧ d₁ = w₁ ∧ d₂ = w₂ then δ else 0) =
                (if d₂ = w₂ then δ else 0) := by
              intro d₂; simp [h01]
            simp_rw [this]
            rw [Finset.sum_ite_eq' (Finset.range b) w₂, if_pos (Finset.mem_range.mpr hw2)]
          · rw [if_neg h01]
            have : ∀ d₂, (if d₀ = w₀ ∧ d₁ = w₁ ∧ d₂ = w₂ then δ else 0) = 0 := by
              intro d₂; split_ifs with h; exact absurd ⟨h.1, h.2.1⟩ h01; rfl
            simp [this]
        simp_rw [hstep1]
        have hstep2 : ∀ d₀ : ℕ,
            ∑ d₁ ∈ Finset.range b, (if d₀ = w₀ ∧ d₁ = w₁ then δ else 0) =
            if d₀ = w₀ then δ else 0 := by
          intro d₀
          by_cases h0 : d₀ = w₀
          · rw [if_pos h0]
            have : ∀ d₁, (if d₀ = w₀ ∧ d₁ = w₁ then δ else 0) = (if d₁ = w₁ then δ else 0) := by
              intro d₁; simp [h0]
            simp_rw [this]
            rw [Finset.sum_ite_eq' (Finset.range b) w₁, if_pos (Finset.mem_range.mpr hw1)]
          · rw [if_neg h0]
            have : ∀ d₁, (if d₀ = w₀ ∧ d₁ = w₁ then δ else 0) = 0 := by
              intro d₁; split_ifs with h; exact absurd h.1 h0; rfl
            simp [this]
        simp_rw [hstep2]
        rw [Finset.sum_ite_eq' (Finset.range b) w₀, if_pos (Finset.mem_range.mpr hw0)]
      rw [hones, hdelta]
    linarith
  have htot : ∑ d₀ ∈ Finset.range b, ∑ d₁ ∈ Finset.range b, ∑ d₂ ∈ Finset.range b,
      rowL1 (carryMat b γ d₀ * carryMat b γ d₁ * carryMat b γ d₂) c ≤ (b : ℝ) ^ 3 - δ := by
    fin_cases c
    · exact hsum_witness 0 (b - 1) 0 (by omega) (by omega) (by omega) (witness_0_bm1_0_row0 b hb γ)
    · exact hsum_witness (b - 1) 0 (b - 1) (by omega) (by omega) (by omega) (witness_bm1_0_bm1_row1 b hb γ)
  have hmul := mul_le_mul_of_nonneg_left htot (by positivity : (0 : ℝ) ≤ 1 / (b : ℝ) ^ 3)
  calc (1 / (b : ℝ) ^ 3) * ∑ d₀ ∈ Finset.range b, ∑ d₁ ∈ Finset.range b, ∑ d₂ ∈ Finset.range b,
        rowL1 (carryMat b γ d₀ * carryMat b γ d₁ * carryMat b γ d₂) c
      ≤ (1 / (b : ℝ) ^ 3) * ((b : ℝ) ^ 3 - δ) := hmul
    _ = lambda3 b γ := by
        unfold lambda3
        dsimp only [δ]
        field_simp [hbpos.ne']

/-! ### 8. Iterated `3r`-Digit Average Autocorrelation Contraction -/

/-- 3-step matrix recurrence for `autocorrCarry`. -/
lemma autocorrCarry_add_three_norm_le (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (W h : ℕ) (c : Fin 2) :
    ‖autocorrCarry b γ (W + 3) h c‖ ≤
      ∑ c' : Fin 2,
        ‖(carryMat b γ (h % b) * carryMat b γ ((h / b) % b) * carryMat b γ ((h / b ^ 2) % b)) c c'‖ *
        ‖autocorrCarry b γ W (h / b ^ 3) c'‖ := by
  have h1 := autocorrCarry_succ b hb γ (W + 2) h c
  have h2 : ∀ c₁ : Fin 2, autocorrCarry b γ (W + 2) (h / b) c₁ =
      e (-(γ * (((h / b) % b : ℕ) : ℝ))) *
        ∑ c₂ : Fin 2, carryMat b γ ((h / b) % b) c₁ c₂ * autocorrCarry b γ (W + 1) ((h / b) / b) c₂ :=
    fun c₁ => autocorrCarry_succ b hb γ (W + 1) (h / b) c₁
  have h3 : ∀ c₂ : Fin 2, autocorrCarry b γ (W + 1) ((h / b) / b) c₂ =
      e (-(γ * ((((h / b) / b) % b : ℕ) : ℝ))) *
        ∑ c₃ : Fin 2, carryMat b γ (((h / b) / b) % b) c₂ c₃ *
          autocorrCarry b γ W (((h / b) / b) / b) c₃ :=
    fun c₂ => autocorrCarry_succ b hb γ W ((h / b) / b) c₂
  have hdiv2 : (h / b) / b = h / b ^ 2 := by rw [Nat.div_div_eq_div_mul, sq]
  have hdiv3 : ((h / b) / b) / b = h / b ^ 3 := by
    rw [hdiv2, Nat.div_div_eq_div_mul, ← pow_succ]
  -- Expand 3 steps and pull out unimodular phases
  have hexpand : autocorrCarry b γ (W + 3) h c =
      (e (-(γ * ((h % b : ℕ) : ℝ))) * e (-(γ * (((h / b) % b : ℕ) : ℝ))) *
        e (-(γ * (((h / b ^ 2) % b : ℕ) : ℝ)))) *
      ∑ c₃ : Fin 2,
        (carryMat b γ (h % b) * carryMat b γ ((h / b) % b) * carryMat b γ ((h / b ^ 2) % b)) c c₃ *
        autocorrCarry b γ W (h / b ^ 3) c₃ := by
    rw [h1]
    simp_rw [h2]
    simp_rw [h3]
    rw [hdiv3, hdiv2]
    set A := carryMat b γ (h % b)
    set B := carryMat b γ ((h / b) % b)
    set C := carryMat b γ ((h / b ^ 2) % b)
    have hmul : ∀ c₃ : Fin 2, (A * B * C) c c₃ =
        ∑ c₁ : Fin 2, ∑ c₂ : Fin 2, A c c₁ * B c₁ c₂ * C c₂ c₃ := by
      intro c₃
      simp only [Matrix.mul_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
    simp_rw [hmul, Fin.sum_univ_two]
    ring
  rw [hexpand, norm_mul, norm_mul, norm_mul, norm_e, norm_e, norm_e, one_mul, one_mul, one_mul]
  calc ‖∑ c₃ : Fin 2,
        (carryMat b γ (h % b) * carryMat b γ ((h / b) % b) * carryMat b γ ((h / b ^ 2) % b)) c c₃ *
        autocorrCarry b γ W (h / b ^ 3) c₃‖
      ≤ ∑ c₃ : Fin 2,
        ‖(carryMat b γ (h % b) * carryMat b γ ((h / b) % b) * carryMat b γ ((h / b ^ 2) % b)) c c₃ *
         autocorrCarry b γ W (h / b ^ 3) c₃‖ := norm_sum_le _ _
    _ = ∑ c₃ : Fin 2,
        ‖(carryMat b γ (h % b) * carryMat b γ ((h / b) % b) * carryMat b γ ((h / b ^ 2) % b)) c c₃‖ *
        ‖autocorrCarry b γ W (h / b ^ 3) c₃‖ := by simp_rw [norm_mul]

/-- **Iterated `3r`-Digit Universal Autocorrelation Decay**:
    For every `b ≥ 2`, `γ ∈ ℝ`, `r ≥ 0`, and `c ∈ {0, 1}`,
    `(1 / b^{3r}) ∑_{h < b^{3r}} ‖autocorrCarry b γ (3r) h c‖ ≤ λ₃(b, γ)^r`. -/
theorem autocorr_avg_decay_pow (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (r : ℕ) :
    ∀ c : Fin 2,
      (1 / ((b : ℝ) ^ (3 * r))) *
        ∑ h ∈ Finset.range (b ^ (3 * r)), ‖autocorrCarry b γ (3 * r) h c‖ ≤
      lambda3 b γ ^ r := by
  have hb0 : 0 < b := by omega
  have hbpos : (0 : ℝ) < b := by positivity
  induction r with
  | zero =>
    intro c
    simp only [mul_zero, pow_zero, div_one, one_mul, Finset.range_one, Finset.sum_singleton]
    unfold autocorrCarry
    simp [digitSum, e_zero]
  | succ r ih =>
    intro c
    have h3r : 3 * (r + 1) = 3 * r + 3 := by omega
    rw [h3r]
    -- Split h < b^{3r + 3} into (d₀, d₁, d₂) ∈ [0, b)^3 and h' < b^{3r}
    have hsplit : ∑ h ∈ Finset.range (b ^ (3 * r + 3)), ‖autocorrCarry b γ (3 * r + 3) h c‖ ≤
        ∑ d₀ ∈ Finset.range b, ∑ d₁ ∈ Finset.range b, ∑ d₂ ∈ Finset.range b,
          ∑ h' ∈ Finset.range (b ^ (3 * r)),
            ∑ c' : Fin 2,
              ‖(carryMat b γ d₀ * carryMat b γ d₁ * carryMat b γ d₂) c c'‖ *
              ‖autocorrCarry b γ (3 * r) h' c'‖ := by
      have hbij : ∑ h ∈ Finset.range (b ^ (3 * r + 3)), ‖autocorrCarry b γ (3 * r + 3) h c‖ =
          ∑ d₀ ∈ Finset.range b, ∑ d₁ ∈ Finset.range b, ∑ d₂ ∈ Finset.range b,
            ∑ h' ∈ Finset.range (b ^ (3 * r)),
              ‖autocorrCarry b γ (3 * r + 3) (d₀ + b * (d₁ + b * (d₂ + b * h'))) c‖ := by
        rw [pow_add, pow_three, mul_comm (b ^ (3 * r))]
        rw [← Finset.sum_product', ← Finset.sum_product', ← Finset.sum_product']
        refine Finset.sum_bij (fun h _ => (((h % b, (h / b) % b), (h / b ^ 2) % b), h / b ^ 3))
          ?_ ?_ ?_ ?_
        · intro h hh
          rw [Finset.mem_range] at hh
          simp only [Finset.mem_product, Finset.mem_range]
          refine ⟨⟨⟨Nat.mod_lt h hb0, Nat.mod_lt _ hb0⟩, Nat.mod_lt _ hb0⟩, ?_⟩
          rw [Nat.div_lt_iff_lt_mul (pow_pos hb0 3)]
          calc h < b * (b * b) * b ^ (3 * r) := hh
            _ = b ^ (3 * r) * b ^ 3 := by ring
        · intro h₁ _ h₂ _ heq
          have h0 : h₁ % b = h₂ % b := congrArg (fun x => x.1.1.1) heq
          have h1 : (h₁ / b) % b = (h₂ / b) % b := congrArg (fun x => x.1.1.2) heq
          have h2 : (h₁ / b ^ 2) % b = (h₂ / b ^ 2) % b := congrArg (fun x => x.1.2) heq
          have h3 : h₁ / b ^ 3 = h₂ / b ^ 3 := congrArg (fun x => x.2) heq
          have hdiv2 : ∀ x, (x / b) / b = x / b ^ 2 := fun x => by rw [Nat.div_div_eq_div_mul, sq]
          have hdiv3 : ∀ x, (x / b ^ 2) / b = x / b ^ 3 := fun x => by
            rw [Nat.div_div_eq_div_mul, ← pow_succ]
          have hq2 : h₁ / b ^ 2 = h₂ / b ^ 2 := by
            have e1 := Nat.mod_add_div (h₁ / b ^ 2) b
            have e2 := Nat.mod_add_div (h₂ / b ^ 2) b
            rw [hdiv3] at e1 e2
            rw [← e1, ← e2, h2, h3]
          have hq1 : h₁ / b = h₂ / b := by
            have e1 := Nat.mod_add_div (h₁ / b) b
            have e2 := Nat.mod_add_div (h₂ / b) b
            rw [hdiv2] at e1 e2
            rw [← e1, ← e2, h1, hq2]
          have e1 := Nat.mod_add_div h₁ b
          have e2 := Nat.mod_add_div h₂ b
          rw [← e1, ← e2, h0, hq1]
        · intro p hp
          simp only [Finset.mem_product, Finset.mem_range] at hp
          rcases hp with ⟨⟨⟨hd0, hd1⟩, hd2⟩, hh'⟩
          set val := p.1.1.1 + b * (p.1.1.2 + b * (p.1.2 + b * p.2))
          refine ⟨val, ?_, ?_⟩
          · rw [Finset.mem_range]
            have s1 : p.1.2 + b * p.2 < b * b ^ (3 * r) := by
              calc p.1.2 + b * p.2 < b + b * p.2 := Nat.add_lt_add_right hd2 _
                _ = b * (p.2 + 1) := by ring
                _ ≤ b * b ^ (3 * r) := Nat.mul_le_mul_left b hh'
            have s2 : p.1.1.2 + b * (p.1.2 + b * p.2) < b * (b * b ^ (3 * r)) := by
              calc p.1.1.2 + b * (p.1.2 + b * p.2) < b + b * (p.1.2 + b * p.2) := Nat.add_lt_add_right hd1 _
                _ = b * (p.1.2 + b * p.2 + 1) := by ring
                _ ≤ b * (b * b ^ (3 * r)) := Nat.mul_le_mul_left b s1
            calc val < b + b * (p.1.1.2 + b * (p.1.2 + b * p.2)) := Nat.add_lt_add_right hd0 _
              _ = b * (p.1.1.2 + b * (p.1.2 + b * p.2) + 1) := by ring
              _ ≤ b * (b * (b * b ^ (3 * r))) := Nat.mul_le_mul_left b s2
              _ = b * (b * b) * b ^ (3 * r) := by ring
          · have hv0 : val % b = p.1.1.1 := by
              dsimp only [val]; rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd0]
            have hv1' : val / b = p.1.1.2 + b * (p.1.2 + b * p.2) := by
              dsimp only [val]; rw [Nat.add_mul_div_left _ _ hb0, Nat.div_eq_of_lt hd0, zero_add]
            have hv1 : (val / b) % b = p.1.1.2 := by
              rw [hv1', Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd1]
            have hv2' : val / b ^ 2 = p.1.2 + b * p.2 := by
              rw [sq, ← Nat.div_div_eq_div_mul, hv1', Nat.add_mul_div_left _ _ hb0,
                Nat.div_eq_of_lt hd1, zero_add]
            have hv2 : (val / b ^ 2) % b = p.1.2 := by
              rw [hv2', Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd2]
            have hv3 : val / b ^ 3 = p.2 := by
              rw [pow_succ, ← Nat.div_div_eq_div_mul, hv2', Nat.add_mul_div_left _ _ hb0,
                Nat.div_eq_of_lt hd2, zero_add]
            ext <;> simp [hv0, hv1, hv2, hv3]
        · intro h _
          congr 2
          have hdiv2 : (h / b) / b = h / b ^ 2 := by rw [Nat.div_div_eq_div_mul, sq]
          have hdiv3 : (h / b ^ 2) / b = h / b ^ 3 := by
            rw [Nat.div_div_eq_div_mul, ← pow_succ]
          dsimp only
          have e1 := Nat.mod_add_div h b
          have e2 := Nat.mod_add_div (h / b) b
          have e3 := Nat.mod_add_div (h / b ^ 2) b
          rw [hdiv2] at e2; rw [hdiv3] at e3
          rw [e3, e2, e1]
      rw [hbij]
      apply Finset.sum_le_sum; intro d₀ hd0
      apply Finset.sum_le_sum; intro d₁ hd1
      apply Finset.sum_le_sum; intro d₂ hd2
      apply Finset.sum_le_sum; intro h' _
      have h0 : d₀ < b := Finset.mem_range.mp hd0
      have h1 : d₁ < b := Finset.mem_range.mp hd1
      have h2 : d₂ < b := Finset.mem_range.mp hd2
      set val := d₀ + b * (d₁ + b * (d₂ + b * h'))
      have hv0 : val % b = d₀ := by
        dsimp only [val]; rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0]
      have hv1' : val / b = d₁ + b * (d₂ + b * h') := by
        dsimp only [val]; rw [Nat.add_mul_div_left _ _ hb0, Nat.div_eq_of_lt h0, zero_add]
      have hv1 : (val / b) % b = d₁ := by
        rw [hv1', Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1]
      have hv2' : val / b ^ 2 = d₂ + b * h' := by
        rw [sq, ← Nat.div_div_eq_div_mul, hv1', Nat.add_mul_div_left _ _ hb0,
          Nat.div_eq_of_lt h1, zero_add]
      have hv2 : (val / b ^ 2) % b = d₂ := by
        rw [hv2', Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h2]
      have hv3 : val / b ^ 3 = h' := by
        rw [pow_succ, ← Nat.div_div_eq_div_mul, hv2', Nat.add_mul_div_left _ _ hb0,
          Nat.div_eq_of_lt h2, zero_add]
      have hstep := autocorrCarry_add_three_norm_le b hb γ (3 * r) val c
      rw [hv0, hv1, hv2, hv3] at hstep
      exact hstep
    -- Now apply the inductive hypothesis to ∑_{h'} and three_digit_avg_contraction to ∑_{d₀,d₁,d₂}
    have hpow_split : (1 / ((b : ℝ) ^ (3 * r + 3))) =
        (1 / ((b : ℝ) ^ 3)) * (1 / ((b : ℝ) ^ (3 * r))) := by
      rw [pow_add]; ring
    rw [hpow_split]
    calc (1 / (b : ℝ) ^ 3) * (1 / (b : ℝ) ^ (3 * r)) *
          ∑ h ∈ Finset.range (b ^ (3 * r + 3)), ‖autocorrCarry b γ (3 * r + 3) h c‖
        ≤ (1 / (b : ℝ) ^ 3) * (1 / (b : ℝ) ^ (3 * r)) *
          ∑ d₀ ∈ Finset.range b, ∑ d₁ ∈ Finset.range b, ∑ d₂ ∈ Finset.range b,
            ∑ h' ∈ Finset.range (b ^ (3 * r)),
              ∑ c' : Fin 2,
                ‖(carryMat b γ d₀ * carryMat b γ d₁ * carryMat b γ d₂) c c'‖ *
                ‖autocorrCarry b γ (3 * r) h' c'‖ :=
          mul_le_mul_of_nonneg_left hsplit (by positivity)
      _ = (1 / (b : ℝ) ^ 3) *
          ∑ d₀ ∈ Finset.range b, ∑ d₁ ∈ Finset.range b, ∑ d₂ ∈ Finset.range b,
            ∑ c' : Fin 2,
              ‖(carryMat b γ d₀ * carryMat b γ d₁ * carryMat b γ d₂) c c'‖ *
              ((1 / (b : ℝ) ^ (3 * r)) *
                ∑ h' ∈ Finset.range (b ^ (3 * r)), ‖autocorrCarry b γ (3 * r) h' c'‖) := by
          rw [mul_assoc]
          congr 1
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro d₀ _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro d₁ _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro d₂ _
          rw [Finset.sum_comm, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro c' _
          rw [← Finset.mul_sum]; ring
      _ ≤ (1 / (b : ℝ) ^ 3) *
          ∑ d₀ ∈ Finset.range b, ∑ d₁ ∈ Finset.range b, ∑ d₂ ∈ Finset.range b,
            ∑ c' : Fin 2,
              ‖(carryMat b γ d₀ * carryMat b γ d₁ * carryMat b γ d₂) c c'‖ * (lambda3 b γ ^ r) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply Finset.sum_le_sum; intro d₀ _
          apply Finset.sum_le_sum; intro d₁ _
          apply Finset.sum_le_sum; intro d₂ _
          apply Finset.sum_le_sum; intro c' _
          exact mul_le_mul_of_nonneg_left (ih c') (norm_nonneg _)
      _ = ((1 / (b : ℝ) ^ 3) *
          ∑ d₀ ∈ Finset.range b, ∑ d₁ ∈ Finset.range b, ∑ d₂ ∈ Finset.range b,
            rowL1 (carryMat b γ d₀ * carryMat b γ d₁ * carryMat b γ d₂) c) *
          (lambda3 b γ ^ r) := by
          unfold rowL1
          simp_rw [← Finset.sum_mul]
          ring
      _ ≤ lambda3 b γ * lambda3 b γ ^ r :=
          mul_le_mul_of_nonneg_right (three_digit_avg_contraction b hb γ c)
            (pow_nonneg (lambda3_nonneg b hb γ) r)
      _ = lambda3 b γ ^ (r + 1) := by rw [pow_succ']

/-! ### 9. Q12329 Sec 3.1 `S_eff < 2q` Parseval Edge-Case Repair & Q12312 Window Lemmas -/

/-- **Q12329 Sec 3.1 Repair (`S_eff < 2q` Parseval Edge-Case)**:
    Whenever `S_eff / q ≤ 2` (with `S_eff > 0`, `q > 0`, `K ≥ 1`, `κ ≥ 0`),
    trivial Parseval + `D_M ≤ 1` directly yields the universal bound
    `∑_t |gHat(t)|^2 D_M(...) ≤ 1 ≤ 2^κ * K * (S_eff / q)^{-κ}`. -/
theorem s_eff_edge_case_parseval (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (W M K q : ℕ)
    (hM : 0 < M) (hK : 1 ≤ K) (hq : 0 < q) (φ : ℝ)
    (S_eff κ : ℝ) (hSeff_pos : 0 < S_eff) (hSeff_le : S_eff / (q : ℝ) ≤ 2) (hκ : 0 ≤ κ) :
    ∑ t ∈ Finset.range (b ^ W),
      ‖gHat b γ W t‖ ^ 2 * fejerKernel M ((K * q : ℕ) * (t : ℝ) / (b ^ W : ℝ) - φ) ≤
    (2 : ℝ) ^ κ * (K : ℝ) * (S_eff / (q : ℝ)) ^ (-κ) := by
  have h1 : ∑ t ∈ Finset.range (b ^ W),
      ‖gHat b γ W t‖ ^ 2 * fejerKernel M ((K * q : ℕ) * (t : ℝ) / (b ^ W : ℝ) - φ) ≤ 1 := by
    calc ∑ t ∈ Finset.range (b ^ W),
          ‖gHat b γ W t‖ ^ 2 * fejerKernel M ((K * q : ℕ) * (t : ℝ) / (b ^ W : ℝ) - φ)
        ≤ ∑ t ∈ Finset.range (b ^ W), ‖gHat b γ W t‖ ^ 2 * 1 := by
          apply Finset.sum_le_sum
          intro t _
          exact mul_le_mul_of_nonneg_left (fejerKernel_le_one M hM _) (sq_nonneg _)
      _ = ∑ t ∈ Finset.range (b ^ W), ‖gHat b γ W t‖ ^ 2 := by simp
      _ = 1 := parseval_gHat b hb γ W
  have hqpos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hratio_pos : 0 < S_eff / (q : ℝ) := div_pos hSeff_pos hqpos
  have hpow_ge : 1 ≤ (2 : ℝ) ^ κ * (S_eff / (q : ℝ)) ^ (-κ) := by
    rw [Real.rpow_neg hratio_pos.le, ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos hratio_pos κ)]
    exact Real.rpow_le_rpow hratio_pos.le hSeff_le hκ
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  calc ∑ t ∈ Finset.range (b ^ W),
        ‖gHat b γ W t‖ ^ 2 * fejerKernel M ((K * q : ℕ) * (t : ℝ) / (b ^ W : ℝ) - φ)
      ≤ 1 := h1
    _ ≤ (2 : ℝ) ^ κ * (S_eff / (q : ℝ)) ^ (-κ) := hpow_ge
    _ ≤ (2 : ℝ) ^ κ * (S_eff / (q : ℝ)) ^ (-κ) * (K : ℝ) :=
        le_mul_of_one_le_right (by positivity) hK1
    _ = (2 : ℝ) ^ κ * (K : ℝ) * (S_eff / (q : ℝ)) ^ (-κ) := by ring

/-- Q12312 window-fits-in-`W` lemma: if `b^L ≤ S_eff` and `S_eff ≤ b^W`, then `L ≤ W`. -/
theorem window_fits_in_W (b : ℕ) (hb : 2 ≤ b) (L W S_eff : ℕ)
    (h1 : b ^ L ≤ S_eff) (h2 : S_eff ≤ b ^ W) : L ≤ W := by
  exact (Nat.pow_le_pow_iff_right (by omega : 1 < b)).mp (le_trans h1 h2)

/-- Q12312 block-multiplicity lemma: for step `q` with `b^{j0} ≤ q < b^{j0+1}`,
    every residue block of length `b^{j0+1}` contains at most `b` multiples of `q`
    (in fact `⌊(b^{j0+1} - 1) / q⌋ + 1 ≤ b`). -/
theorem block_multiplicity_le_b (b : ℕ) (hb : 2 ≤ b) (j₀ q : ℕ)
    (hq_lo : b ^ j₀ ≤ q) :
    (b ^ (j₀ + 1) - 1) / q + 1 ≤ b := by
  have hq_pos : 0 < q := lt_of_lt_of_le (pow_pos (by omega) j₀) hq_lo
  have h1 : (b ^ (j₀ + 1) - 1) / q ≤ (b ^ (j₀ + 1) - 1) / b ^ j₀ :=
    Nat.div_le_div_left hq_lo (pow_pos (by omega) j₀)
  have h2 : (b ^ (j₀ + 1) - 1) / b ^ j₀ = b - 1 := by
    have hpow : b ^ (j₀ + 1) = b ^ j₀ * b := by rw [pow_succ]
    have hpos : 0 < b ^ j₀ := pow_pos (by omega) j₀
    have hlt : b ^ (j₀ + 1) - 1 < b ^ j₀ * b := by
      rw [hpow]; have : 0 < b ^ j₀ * b := Nat.mul_pos hpos (by omega); omega
    have hge : b ^ j₀ * (b - 1) ≤ b ^ (j₀ + 1) - 1 := by
      rw [hpow, Nat.mul_sub_left_distrib, mul_one]; omega
    have hdiv_lt : (b ^ (j₀ + 1) - 1) / b ^ j₀ < b := (Nat.div_lt_iff_lt_mul hpos).mpr (by rw [mul_comm]; exact hlt)
    have hdiv_ge : b - 1 ≤ (b ^ (j₀ + 1) - 1) / b ^ j₀ :=
      (Nat.le_div_iff_mul_le hpos).mpr (by rw [mul_comm]; exact hge)
    omega
  rw [h2] at h1
  omega

/-! ### 10. One-More-Step Sharpening: 2-Digit Contraction `λ₂(b, γ) < λ₃(b, γ)` & End-to-End Fejér-Kernel Decay -/

/-- Every 2-digit product `N_{d0} * N_{d1}` has row-ℓ¹ norm ≤ 1. -/
lemma carryMat2_rowL1_le_one (b : ℕ) (hb : 2 ≤ b) (γ : ℝ)
    (d₀ d₁ : ℕ) (h0 : d₀ < b) (h1 : d₁ < b) (c : Fin 2) :
    rowL1 (carryMat b γ d₀ * carryMat b γ d₁) c ≤ 1 := by
  calc rowL1 (carryMat b γ d₀ * carryMat b γ d₁) c
      ≤ rowL1 (carryMat b γ d₀) c :=
        rowL1_mul_le _ _ c (fun j => (carryMat_rowL1_eq_one b hb γ d₁ h1 j).le)
    _ = 1 := carryMat_rowL1_eq_one b hb γ d₀ h0 c

/-- Sharper 2-digit witness `(b-1, 0)` at row 0 (same contraction as 3-digit `(0, b-1, 0)`). -/
theorem witness_bm1_0_row0 (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) :
    rowL1 (carryMat b γ (b - 1) * carryMat b γ 0) 0 ≤
      1 - (4 * ((b : ℝ) - 1) / ((b : ℝ) ^ 2 * ((b : ℝ) + 1))) *
        Real.sin (Real.pi * (((b : ℝ) - 1) * γ)) ^ 2 := by
  have hrow0 : ∀ j : Fin 2,
      (carryMat b γ 0 * carryMat b γ (b - 1) * carryMat b γ 0) 0 j =
      (carryMat b γ (b - 1) * carryMat b γ 0) 0 j := by
    intro j
    rw [Matrix.mul_assoc]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, carryMat]
    have hbne : (b : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp [div_self hbne]
  have hL1_eq : rowL1 (carryMat b γ 0 * carryMat b γ (b - 1) * carryMat b γ 0) 0 =
      rowL1 (carryMat b γ (b - 1) * carryMat b γ 0) 0 := by
    unfold rowL1
    exact Finset.sum_congr rfl (fun j _ => by rw [hrow0 j])
  rw [← hL1_eq]
  exact witness_0_bm1_0_row0 b hb γ

/-- Sharper 2-digit witness `(0, b-1)` at row 1 (same contraction as 3-digit `(b-1, 0, b-1)`). -/
theorem witness_0_bm1_row1 (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) :
    rowL1 (carryMat b γ 0 * carryMat b γ (b - 1)) 1 ≤
      1 - (4 * ((b : ℝ) - 1) / ((b : ℝ) ^ 2 * ((b : ℝ) + 1))) *
        Real.sin (Real.pi * (((b : ℝ) - 1) * γ)) ^ 2 := by
  have hrow1 : ∀ j : Fin 2,
      (carryMat b γ (b - 1) * carryMat b γ 0 * carryMat b γ (b - 1)) 1 j =
      e (((b - 1 : ℕ) : ℝ) * γ) * (carryMat b γ 0 * carryMat b γ (b - 1)) 1 j := by
    intro j
    rw [Matrix.mul_assoc]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, carryMat]
    have hsub : b - 1 - (b - 1) = 0 := by omega
    have hadd : b - 1 + 1 = b := by omega
    rw [hsub, hadd]
    have hbne : (b : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp [div_self hbne]
  have hL1_eq : rowL1 (carryMat b γ (b - 1) * carryMat b γ 0 * carryMat b γ (b - 1)) 1 =
      rowL1 (carryMat b γ 0 * carryMat b γ (b - 1)) 1 := by
    unfold rowL1
    apply Finset.sum_congr rfl
    intro j _
    rw [hrow1 j, norm_mul, norm_e, one_mul]
  rw [← hL1_eq]
  exact witness_bm1_0_bm1_row1 b hb γ

/-- Sharper 2-digit universal contraction constant `λ₂(b, γ) = 1 - 4(b-1)/(b^4(b+1)) sin²(π(b-1)γ)`.
    Improves the contraction gap `1 - λ` over `λ₃(b, γ)` by a factor of `b` and shortens
    the block length from 3 to 2 (overall decay-rate gain `(3/2) * b`). -/
noncomputable def lambda2 (b : ℕ) (γ : ℝ) : ℝ :=
  1 - (4 * ((b : ℝ) - 1) / ((b : ℝ) ^ 4 * ((b : ℝ) + 1))) *
    Real.sin (Real.pi * (((b : ℝ) - 1) * γ)) ^ 2

lemma lambda2_lt_lambda3 (b : ℕ) (hb : 2 ≤ b) (γ : ℝ)
    (hγ : ∀ k : ℤ, ((b : ℝ) - 1) * γ ≠ (k : ℝ)) :
    lambda2 b γ < lambda3 b γ := by
  unfold lambda2 lambda3
  have hb2 : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hbm1 : 0 < (b : ℝ) - 1 := by linarith
  have hsin_ne : Real.sin (Real.pi * (((b : ℝ) - 1) * γ)) ≠ 0 := by
    intro h0
    rw [Real.sin_eq_zero_iff] at h0
    rcases h0 with ⟨k, hk⟩
    have heq : ((b : ℝ) - 1) * γ = (k : ℝ) := by
      apply mul_left_cancel₀ Real.pi_ne_zero
      linarith
    exact hγ k heq
  have hsin_pos : 0 < Real.sin (Real.pi * (((b : ℝ) - 1) * γ)) ^ 2 := sq_pos_of_ne_zero hsin_ne
  have hlt_coeff :
      4 * ((b : ℝ) - 1) / ((b : ℝ) ^ 5 * ((b : ℝ) + 1)) <
      4 * ((b : ℝ) - 1) / ((b : ℝ) ^ 4 * ((b : ℝ) + 1)) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have hprod : 0 < 4 * ((b : ℝ) - 1) * (b : ℝ) ^ 4 * ((b : ℝ) + 1) := by positivity
    have hpow : (b : ℝ) ^ 5 = (b : ℝ) ^ 4 * (b : ℝ) := by ring
    rw [hpow]
    nlinarith
  nlinarith

lemma lambda2_nonneg (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) : 0 ≤ lambda2 b γ := by
  unfold lambda2
  have hb2 : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hsin : Real.sin (Real.pi * (((b : ℝ) - 1) * γ)) ^ 2 ≤ 1 := Real.sin_sq_le_one _
  have hcoeff : 4 * ((b : ℝ) - 1) / ((b : ℝ) ^ 4 * ((b : ℝ) + 1)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have hb4 : (4 : ℝ) ≤ (b : ℝ) ^ 4 := by
      calc (4 : ℝ) ≤ (2 : ℝ) ^ 4 := by norm_num
        _ ≤ (b : ℝ) ^ 4 := pow_le_pow_left₀ (by norm_num) hb2 4
    nlinarith
  nlinarith [sq_nonneg (Real.sin (Real.pi * (((b : ℝ) - 1) * γ)))]

/-- **Sharper 2-Digit Average Contraction Theorem**:
    For every `b ≥ 2`, `γ ∈ ℝ`, and `c ∈ {0, 1}`,
    `(1 / b²) ∑_{d₀, d₁ < b} rowL1 (carryMat d₀ * carryMat d₁) c ≤ λ₂(b, γ)`. -/
theorem two_digit_avg_contraction (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (c : Fin 2) :
    (1 / ((b : ℝ) ^ 2)) *
      ∑ d₀ ∈ Finset.range b, ∑ d₁ ∈ Finset.range b,
        rowL1 (carryMat b γ d₀ * carryMat b γ d₁) c ≤
    lambda2 b γ := by
  set δ := (4 * ((b : ℝ) - 1) / ((b : ℝ) ^ 2 * ((b : ℝ) + 1))) *
    Real.sin (Real.pi * (((b : ℝ) - 1) * γ)) ^ 2
  have hbpos : (0 : ℝ) < b := by positivity
  have hsum_witness : ∀ (w₀ w₁ : ℕ), w₀ < b → w₁ < b →
      rowL1 (carryMat b γ w₀ * carryMat b γ w₁) c ≤ 1 - δ →
      ∑ d₀ ∈ Finset.range b, ∑ d₁ ∈ Finset.range b,
        rowL1 (carryMat b γ d₀ * carryMat b γ d₁) c ≤ (b : ℝ) ^ 2 - δ := by
    intro w₀ w₁ hw0 hw1 hw
    have hbound : ∑ d₀ ∈ Finset.range b, ∑ d₁ ∈ Finset.range b,
          rowL1 (carryMat b γ d₀ * carryMat b γ d₁) c ≤
        ∑ d₀ ∈ Finset.range b, ∑ d₁ ∈ Finset.range b,
          (if d₀ = w₀ ∧ d₁ = w₁ then (1 - δ) else (1 : ℝ)) := by
      apply Finset.sum_le_sum; intro d₀ hd0
      apply Finset.sum_le_sum; intro d₁ hd1
      split_ifs with heq
      · rcases heq with ⟨rfl, rfl⟩; exact hw
      · exact carryMat2_rowL1_le_one b hb γ d₀ d₁
          (Finset.mem_range.mp hd0) (Finset.mem_range.mp hd1) c
    have heval : ∑ d₀ ∈ Finset.range b, ∑ d₁ ∈ Finset.range b,
          (if d₀ = w₀ ∧ d₁ = w₁ then (1 - δ) else (1 : ℝ)) =
        (b : ℝ) ^ 2 - δ := by
      have hrewrite : ∀ d₀ d₁ : ℕ,
          (if d₀ = w₀ ∧ d₁ = w₁ then (1 - δ) else (1 : ℝ)) =
          (1 : ℝ) - (if d₀ = w₀ ∧ d₁ = w₁ then δ else 0) := by
        intro d₀ d₁; split_ifs <;> ring
      simp_rw [hrewrite, Finset.sum_sub_distrib]
      have hones : ∑ _d₀ ∈ Finset.range b, ∑ _d₁ ∈ Finset.range b, (1 : ℝ) = (b : ℝ) ^ 2 := by
        simp [sq]
      have hdelta : ∑ d₀ ∈ Finset.range b, ∑ d₁ ∈ Finset.range b,
          (if d₀ = w₀ ∧ d₁ = w₁ then δ else 0) = δ := by
        have hstep1 : ∀ d₀ : ℕ,
            ∑ d₁ ∈ Finset.range b, (if d₀ = w₀ ∧ d₁ = w₁ then δ else 0) =
            if d₀ = w₀ then δ else 0 := by
          intro d₀
          by_cases h0 : d₀ = w₀
          · simp only [h0, true_and, ↓reduceIte]
            rw [Finset.sum_ite_eq' (Finset.range b) w₁]
            simp [hw1]
          · simp only [h0, false_and, ↓reduceIte, Finset.sum_const_zero]
        simp_rw [hstep1]
        rw [Finset.sum_ite_eq' (Finset.range b) w₀]
        simp [hw0]
      rw [hones, hdelta]
    linarith
  have htot : ∑ d₀ ∈ Finset.range b, ∑ d₁ ∈ Finset.range b,
      rowL1 (carryMat b γ d₀ * carryMat b γ d₁) c ≤ (b : ℝ) ^ 2 - δ := by
    fin_cases c
    · exact hsum_witness (b - 1) 0 (by omega) (by omega) (witness_bm1_0_row0 b hb γ)
    · exact hsum_witness 0 (b - 1) (by omega) (by omega) (witness_0_bm1_row1 b hb γ)
  have hmul := mul_le_mul_of_nonneg_left htot (by positivity : (0 : ℝ) ≤ 1 / (b : ℝ) ^ 2)
  calc (1 / (b : ℝ) ^ 2) * ∑ d₀ ∈ Finset.range b, ∑ d₁ ∈ Finset.range b,
        rowL1 (carryMat b γ d₀ * carryMat b γ d₁) c
      ≤ (1 / (b : ℝ) ^ 2) * ((b : ℝ) ^ 2 - δ) := hmul
    _ = lambda2 b γ := by
        unfold lambda2
        dsimp only [δ]
        field_simp [hbpos.ne']

/-- 2-step matrix recurrence for `autocorrCarry`. -/
lemma autocorrCarry_add_two_norm_le (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (W h : ℕ) (c : Fin 2) :
    ‖autocorrCarry b γ (W + 2) h c‖ ≤
      ∑ c' : Fin 2,
        ‖(carryMat b γ (h % b) * carryMat b γ ((h / b) % b)) c c'‖ *
        ‖autocorrCarry b γ W (h / b ^ 2) c'‖ := by
  have h1 := autocorrCarry_succ b hb γ (W + 1) h c
  have h2 : ∀ c₁ : Fin 2, autocorrCarry b γ (W + 1) (h / b) c₁ =
      e (-(γ * (((h / b) % b : ℕ) : ℝ))) *
        ∑ c₂ : Fin 2, carryMat b γ ((h / b) % b) c₁ c₂ * autocorrCarry b γ W ((h / b) / b) c₂ :=
    fun c₁ => autocorrCarry_succ b hb γ W (h / b) c₁
  have hdiv2 : (h / b) / b = h / b ^ 2 := by rw [Nat.div_div_eq_div_mul, sq]
  have hexpand : autocorrCarry b γ (W + 2) h c =
      (e (-(γ * ((h % b : ℕ) : ℝ))) * e (-(γ * (((h / b) % b : ℕ) : ℝ)))) *
      ∑ c₂ : Fin 2,
        (carryMat b γ (h % b) * carryMat b γ ((h / b) % b)) c c₂ *
        autocorrCarry b γ W (h / b ^ 2) c₂ := by
    rw [h1]
    simp_rw [h2]
    rw [hdiv2]
    set A := carryMat b γ (h % b)
    set B := carryMat b γ ((h / b) % b)
    have hmul : ∀ c₂ : Fin 2, (A * B) c c₂ = ∑ c₁ : Fin 2, A c c₁ * B c₁ c₂ :=
      fun c₂ => Matrix.mul_apply
    simp_rw [hmul, Fin.sum_univ_two]
    ring
  rw [hexpand, norm_mul, norm_mul, norm_e, norm_e, one_mul, one_mul]
  calc ‖∑ c₂ : Fin 2,
        (carryMat b γ (h % b) * carryMat b γ ((h / b) % b)) c c₂ *
        autocorrCarry b γ W (h / b ^ 2) c₂‖
      ≤ ∑ c₂ : Fin 2,
        ‖(carryMat b γ (h % b) * carryMat b γ ((h / b) % b)) c c₂ *
         autocorrCarry b γ W (h / b ^ 2) c₂‖ := norm_sum_le _ _
    _ = ∑ c₂ : Fin 2,
        ‖(carryMat b γ (h % b) * carryMat b γ ((h / b) % b)) c c₂‖ *
        ‖autocorrCarry b γ W (h / b ^ 2) c₂‖ := by simp_rw [norm_mul]

/-- **Sharper Iterated `2r`-Digit Universal Autocorrelation Decay**:
    `(1 / b^{2r}) ∑_{h < b^{2r}} ‖autocorrCarry b γ (2r) h c‖ ≤ λ₂(b, γ)^r`. -/
theorem autocorr_avg_decay_pow2 (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (r : ℕ) :
    ∀ c : Fin 2,
      (1 / ((b : ℝ) ^ (2 * r))) *
        ∑ h ∈ Finset.range (b ^ (2 * r)), ‖autocorrCarry b γ (2 * r) h c‖ ≤
      lambda2 b γ ^ r := by
  have hb0 : 0 < b := by omega
  have hbpos : (0 : ℝ) < b := by positivity
  induction r with
  | zero =>
    intro c
    simp only [mul_zero, pow_zero, div_one, one_mul, Finset.range_one, Finset.sum_singleton]
    unfold autocorrCarry
    simp [digitSum, e_zero]
  | succ r ih =>
    intro c
    have h2r : 2 * (r + 1) = 2 * r + 2 := by omega
    rw [h2r]
    have hsplit : ∑ h ∈ Finset.range (b ^ (2 * r + 2)), ‖autocorrCarry b γ (2 * r + 2) h c‖ ≤
        ∑ d₀ ∈ Finset.range b, ∑ d₁ ∈ Finset.range b,
          ∑ h' ∈ Finset.range (b ^ (2 * r)),
            ∑ c' : Fin 2,
              ‖(carryMat b γ d₀ * carryMat b γ d₁) c c'‖ *
              ‖autocorrCarry b γ (2 * r) h' c'‖ := by
      have hbij : ∑ h ∈ Finset.range (b ^ (2 * r + 2)), ‖autocorrCarry b γ (2 * r + 2) h c‖ =
          ∑ d₀ ∈ Finset.range b, ∑ d₁ ∈ Finset.range b,
            ∑ h' ∈ Finset.range (b ^ (2 * r)),
              ‖autocorrCarry b γ (2 * r + 2) (d₀ + b * (d₁ + b * h')) c‖ := by
        rw [pow_add, sq, mul_comm (b ^ (2 * r))]
        rw [← Finset.sum_product', ← Finset.sum_product']
        refine Finset.sum_bij (fun h _ => ((h % b, (h / b) % b), h / b ^ 2)) ?_ ?_ ?_ ?_
        · intro h hh
          rw [Finset.mem_range] at hh
          simp only [Finset.mem_product, Finset.mem_range]
          refine ⟨⟨Nat.mod_lt h hb0, Nat.mod_lt _ hb0⟩, ?_⟩
          rw [Nat.div_lt_iff_lt_mul (pow_pos hb0 2)]
          calc h < b * b * b ^ (2 * r) := hh
            _ = b ^ (2 * r) * b ^ 2 := by ring
        · intro h₁ _ h₂ _ heq
          have h0 : h₁ % b = h₂ % b := congrArg (fun x => x.1.1) heq
          have h1 : (h₁ / b) % b = (h₂ / b) % b := congrArg (fun x => x.1.2) heq
          have h2 : h₁ / b ^ 2 = h₂ / b ^ 2 := congrArg (fun x => x.2) heq
          have hdiv2 : ∀ x, (x / b) / b = x / b ^ 2 := fun x => by rw [Nat.div_div_eq_div_mul, sq]
          have hq1 : h₁ / b = h₂ / b := by
            have e1 := Nat.mod_add_div (h₁ / b) b
            have e2 := Nat.mod_add_div (h₂ / b) b
            rw [hdiv2] at e1 e2
            rw [← e1, ← e2, h1, h2]
          have e1 := Nat.mod_add_div h₁ b
          have e2 := Nat.mod_add_div h₂ b
          rw [← e1, ← e2, h0, hq1]
        · intro p hp
          simp only [Finset.mem_product, Finset.mem_range] at hp
          rcases hp with ⟨⟨hd0, hd1⟩, hh'⟩
          set val := p.1.1 + b * (p.1.2 + b * p.2)
          refine ⟨val, ?_, ?_⟩
          · rw [Finset.mem_range]
            have s1 : p.1.2 + b * p.2 < b * b ^ (2 * r) := by
              calc p.1.2 + b * p.2 < b + b * p.2 := Nat.add_lt_add_right hd1 _
                _ = b * (p.2 + 1) := by ring
                _ ≤ b * b ^ (2 * r) := Nat.mul_le_mul_left b hh'
            calc val < b + b * (p.1.2 + b * p.2) := Nat.add_lt_add_right hd0 _
              _ = b * (p.1.2 + b * p.2 + 1) := by ring
              _ ≤ b * (b * b ^ (2 * r)) := Nat.mul_le_mul_left b s1
              _ = b * b * b ^ (2 * r) := by ring
          · have hv0 : val % b = p.1.1 := by
              dsimp only [val]; rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd0]
            have hv1' : val / b = p.1.2 + b * p.2 := by
              dsimp only [val]; rw [Nat.add_mul_div_left _ _ hb0, Nat.div_eq_of_lt hd0, zero_add]
            have hv1 : (val / b) % b = p.1.2 := by
              rw [hv1', Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd1]
            have hv2 : val / b ^ 2 = p.2 := by
              rw [sq, ← Nat.div_div_eq_div_mul, hv1', Nat.add_mul_div_left _ _ hb0,
                Nat.div_eq_of_lt hd1, zero_add]
            ext <;> simp [hv0, hv1, hv2]
        · intro h _
          congr 2
          have hdiv2 : (h / b) / b = h / b ^ 2 := by rw [Nat.div_div_eq_div_mul, sq]
          dsimp only
          have e1 := Nat.mod_add_div h b
          have e2 := Nat.mod_add_div (h / b) b
          rw [hdiv2] at e2
          rw [e2, e1]
      rw [hbij]
      apply Finset.sum_le_sum; intro d₀ hd0
      apply Finset.sum_le_sum; intro d₁ hd1
      apply Finset.sum_le_sum; intro h' _
      have h0 : d₀ < b := Finset.mem_range.mp hd0
      have h1 : d₁ < b := Finset.mem_range.mp hd1
      set val := d₀ + b * (d₁ + b * h')
      have hv0 : val % b = d₀ := by
        dsimp only [val]; rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0]
      have hv1' : val / b = d₁ + b * h' := by
        dsimp only [val]; rw [Nat.add_mul_div_left _ _ hb0, Nat.div_eq_of_lt h0, zero_add]
      have hv1 : (val / b) % b = d₁ := by
        rw [hv1', Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1]
      have hv2 : val / b ^ 2 = h' := by
        rw [sq, ← Nat.div_div_eq_div_mul, hv1', Nat.add_mul_div_left _ _ hb0,
          Nat.div_eq_of_lt h1, zero_add]
      have hstep := autocorrCarry_add_two_norm_le b hb γ (2 * r) val c
      rw [hv0, hv1, hv2] at hstep
      exact hstep
    have hpow_split : (1 / ((b : ℝ) ^ (2 * r + 2))) =
        (1 / ((b : ℝ) ^ 2)) * (1 / ((b : ℝ) ^ (2 * r))) := by
      rw [pow_add]; ring
    rw [hpow_split]
    calc (1 / (b : ℝ) ^ 2) * (1 / (b : ℝ) ^ (2 * r)) *
          ∑ h ∈ Finset.range (b ^ (2 * r + 2)), ‖autocorrCarry b γ (2 * r + 2) h c‖
        ≤ (1 / (b : ℝ) ^ 2) * (1 / (b : ℝ) ^ (2 * r)) *
          ∑ d₀ ∈ Finset.range b, ∑ d₁ ∈ Finset.range b,
            ∑ h' ∈ Finset.range (b ^ (2 * r)),
              ∑ c' : Fin 2,
                ‖(carryMat b γ d₀ * carryMat b γ d₁) c c'‖ *
                ‖autocorrCarry b γ (2 * r) h' c'‖ :=
          mul_le_mul_of_nonneg_left hsplit (by positivity)
      _ = (1 / (b : ℝ) ^ 2) *
          ∑ d₀ ∈ Finset.range b, ∑ d₁ ∈ Finset.range b,
            ∑ c' : Fin 2,
              ‖(carryMat b γ d₀ * carryMat b γ d₁) c c'‖ *
              ((1 / (b : ℝ) ^ (2 * r)) *
                ∑ h' ∈ Finset.range (b ^ (2 * r)), ‖autocorrCarry b γ (2 * r) h' c'‖) := by
          rw [mul_assoc]
          congr 1
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro d₀ _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro d₁ _
          rw [Finset.sum_comm, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro c' _
          rw [← Finset.mul_sum]; ring
      _ ≤ (1 / (b : ℝ) ^ 2) *
          ∑ d₀ ∈ Finset.range b, ∑ d₁ ∈ Finset.range b,
            ∑ c' : Fin 2,
              ‖(carryMat b γ d₀ * carryMat b γ d₁) c c'‖ * (lambda2 b γ ^ r) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply Finset.sum_le_sum; intro d₀ _
          apply Finset.sum_le_sum; intro d₁ _
          apply Finset.sum_le_sum; intro c' _
          exact mul_le_mul_of_nonneg_left (ih c') (norm_nonneg _)
      _ = ((1 / (b : ℝ) ^ 2) *
          ∑ d₀ ∈ Finset.range b, ∑ d₁ ∈ Finset.range b,
            rowL1 (carryMat b γ d₀ * carryMat b γ d₁) c) *
          (lambda2 b γ ^ r) := by
          unfold rowL1
          simp_rw [← Finset.sum_mul]
          ring
      _ ≤ lambda2 b γ * lambda2 b γ ^ r :=
          mul_le_mul_of_nonneg_right (two_digit_avg_contraction b hb γ c)
            (pow_nonneg (lambda2_nonneg b hb γ) r)
      _ = lambda2 b γ ^ (r + 1) := by rw [pow_succ']

/-- Double-sum difference-folding inequality:
    for any `f : ℕ → ℝ` with `f h ≥ 0`,
    `∑_{m₁ < M} ∑_{m₂ < M} f(|m₁ - m₂|) ≤ 2 * M * ∑_{h < M} f(h)`. -/
lemma sum_pair_abs_diff_le (M : ℕ) (f : ℕ → ℝ) (hf : ∀ h, 0 ≤ f h) :
    ∑ m₁ ∈ Finset.range M, ∑ m₂ ∈ Finset.range M, f (Int.natAbs ((m₁ : ℤ) - (m₂ : ℤ))) ≤
      2 * (M : ℝ) * ∑ h ∈ Finset.range M, f h := by
  have hinner : ∀ m₁ ∈ Finset.range M,
      ∑ m₂ ∈ Finset.range M, f (Int.natAbs ((m₁ : ℤ) - (m₂ : ℤ))) ≤
      2 * ∑ h ∈ Finset.range M, f h := by
    intro m₁ hm₁
    rw [Finset.mem_range] at hm₁
    have hsplit : ∑ m₂ ∈ Finset.range M, f (Int.natAbs ((m₁ : ℤ) - (m₂ : ℤ))) =
        (∑ m₂ ∈ (Finset.range M).filter (fun m₂ => m₂ ≤ m₁), f (m₁ - m₂)) +
        (∑ m₂ ∈ (Finset.range M).filter (fun m₂ => ¬ m₂ ≤ m₁), f (m₂ - m₁)) := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.range M) (fun m₂ => m₂ ≤ m₁)]
      congr 1
      · apply Finset.sum_congr rfl
        intro m₂ hm₂
        rw [Finset.mem_filter] at hm₂
        congr 1; omega
      · apply Finset.sum_congr rfl
        intro m₂ hm₂
        rw [Finset.mem_filter] at hm₂
        congr 1; omega
    have h1 : ∑ m₂ ∈ (Finset.range M).filter (fun m₂ => m₂ ≤ m₁), f (m₁ - m₂) ≤
        ∑ h ∈ Finset.range M, f h := by
      have hinj : ∀ a ∈ (Finset.range M).filter (fun m₂ => m₂ ≤ m₁),
          ∀ b ∈ (Finset.range M).filter (fun m₂ => m₂ ≤ m₁), m₁ - a = m₁ - b → a = b := by
        intro a ha b hb heq
        rw [Finset.mem_filter] at ha hb; omega
      rw [← Finset.sum_image hinj]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro h hh
        rw [Finset.mem_image] at hh
        rcases hh with ⟨m₂, hm₂, rfl⟩
        rw [Finset.mem_filter, Finset.mem_range] at hm₂
        rw [Finset.mem_range]; omega
      · intro h _ _; exact hf h
    have h2 : ∑ m₂ ∈ (Finset.range M).filter (fun m₂ => ¬ m₂ ≤ m₁), f (m₂ - m₁) ≤
        ∑ h ∈ Finset.range M, f h := by
      have hinj : ∀ a ∈ (Finset.range M).filter (fun m₂ => ¬ m₂ ≤ m₁),
          ∀ b ∈ (Finset.range M).filter (fun m₂ => ¬ m₂ ≤ m₁), a - m₁ = b - m₁ → a = b := by
        intro a ha b hb heq
        rw [Finset.mem_filter] at ha hb; omega
      rw [← Finset.sum_image hinj]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro h hh
        rw [Finset.mem_image] at hh
        rcases hh with ⟨m₂, hm₂, rfl⟩
        rw [Finset.mem_filter, Finset.mem_range] at hm₂
        rw [Finset.mem_range]; omega
      · intro h _ _; exact hf h
    linarith
  calc ∑ m₁ ∈ Finset.range M, ∑ m₂ ∈ Finset.range M, f (Int.natAbs ((m₁ : ℤ) - (m₂ : ℤ)))
      ≤ ∑ _m₁ ∈ Finset.range M, (2 * ∑ h ∈ Finset.range M, f h) :=
        Finset.sum_le_sum hinner
    _ = (M : ℝ) * (2 * ∑ h ∈ Finset.range M, f h) := by simp [nsmul_eq_mul]
    _ = 2 * (M : ℝ) * ∑ h ∈ Finset.range M, f h := by ring

/-- **End-to-End Fejér-Kernel Contraction Theorem (`2r`-digit sharper form)**:
    Combining `fejer_parseval_le`, `sum_pair_abs_diff_le`, and `autocorr_avg_decay_pow2`
    yields the complete, unconditional all-base Fejér-weighted Fourier decay bound:
    `∑_{t < b^{2r}} ‖gHat b γ (2r) t‖^2 * fejerKernel (b^{2r}) (t / b^{2r} - φ) ≤ 2 * λ₂(b, γ)^r`. -/
theorem fejer_kernel_contraction_pow2 (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (r : ℕ) (φ : ℝ) :
    ∑ t ∈ Finset.range (b ^ (2 * r)),
      ‖gHat b γ (2 * r) t‖ ^ 2 *
        fejerKernel (b ^ (2 * r)) ((t : ℝ) / (b ^ (2 * r) : ℝ) - φ) ≤
    2 * lambda2 b γ ^ r := by
  set M := b ^ (2 * r) with hM_def
  have hMpos : 0 < M := pow_pos (by omega) (2 * r)
  have hMposR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hMpos
  have hfp := fejer_parseval_le b hb γ (2 * r) M 1 1 hMpos φ
  simp only [mul_one, Nat.cast_one, one_mul] at hfp
  have hfold := sum_pair_abs_diff_le M (fun h => ‖autocorr b γ (2 * r) h‖) (fun _ => norm_nonneg _)
  have hdecay := autocorr_avg_decay_pow2 b hb γ r 0
  have hMcast : (M : ℝ) = (b : ℝ) ^ (2 * r) := by dsimp only [M]; push_cast; rfl
  calc ∑ t ∈ Finset.range (b ^ (2 * r)),
        ‖gHat b γ (2 * r) t‖ ^ 2 *
          fejerKernel (b ^ (2 * r)) ((t : ℝ) / (b ^ (2 * r) : ℝ) - φ)
      ≤ (1 / (M : ℝ) ^ 2) * ∑ m₁ ∈ Finset.range M, ∑ m₂ ∈ Finset.range M,
          ‖autocorr b γ (2 * r) (Int.natAbs ((m₁ : ℤ) - (m₂ : ℤ)))‖ := hfp
    _ ≤ (1 / (M : ℝ) ^ 2) * (2 * (M : ℝ) * ∑ h ∈ Finset.range M, ‖autocorr b γ (2 * r) h‖) :=
        mul_le_mul_of_nonneg_left hfold (by positivity)
    _ = 2 * ((1 / ((b : ℝ) ^ (2 * r))) *
          ∑ h ∈ Finset.range (b ^ (2 * r)), ‖autocorrCarry b γ (2 * r) h 0‖) := by
        unfold autocorr
        rw [← hMcast]
        field_simp [hMposR.ne']
        rfl
    _ ≤ 2 * lambda2 b γ ^ r := by linarith

#print axioms shifted_parseval_gHat
#print axioms parseval_gHat
#print axioms fejer_parseval_le
#print axioms autocorrCarry_succ
#print axioms carryMat_rowL1_eq_one
#print axioms three_digit_avg_contraction
#print axioms autocorr_avg_decay_pow
#print axioms s_eff_edge_case_parseval
#print axioms two_digit_avg_contraction
#print axioms lambda2_lt_lambda3
#print axioms autocorr_avg_decay_pow2
#print axioms fejer_kernel_contraction_pow2

end Intake.Q12344.CarryAutocorr
