import Mathlib

/-!
# PureDigitCubeClosureV2 — General-Base Uniform Two-Channel Fourier Overlap Decay (R2)
  & Exact Quadratic Band-1 Linearization / Top-Digit Cancellation (R1)

Task Q12275 (`P4-LEAN-CUBEBOX`, continuing Q11762 → Q11843 → Q11894 → Q11941), Paper 4 v7.6.

Proves unconditionally (zero `sorry`, standard axioms `[propext, Classical.choice, Quot.sound]`):
1. **Part I (General Base `b ≥ 2` Uniform Two-Channel Overlap Decay — R2)**:
   - General-base 2-level branching (`two_level_branching_general`): for EVERY `b ≥ 2` and
     EVERY `(b - 1) * γ ∉ ℤ` (sharp!), every `y ∈ ℝ` has at least two distinct `a₁, a₂ < b²`
     with `chainWeight b γ 2 y a_i ≠ 0`; iterating twice gives 4 distinct `r₁, r₂, r₃, r₄ < b⁴`.
   - Exact DFT of `d ↦ φ_b(γ; θ + d/b)²` (`phi_sq_dft_formula` and `phi_sq_dft_norm_sq`):
     `b² ‖F_j(θ)‖² = b² - 2 j (b - j) (1 - cos(2π b (γ - θ)))` for all `1 ≤ j < b`.
   - Algebraic rigidity (`phi_eq_all_digits_forces_phase`): if `b ≥ 3`, `gcd(α, b) = 1`,
     `b(γ - u) ∉ ℤ`, and `φ_b(γ; u + d/b) = φ_b(γ; v + α d / b)` for all `d < b`, then
     `α ≡ ±1 (mod b)` and `u ∓ v` is locked mod `ℤ` (via strict minimum of `j(b - j)` and
     equality in the triangle inequality for `(b - 1) z + z^{-(b-1)}`).
   - **Main R2 Theorem (`two_channel_overlap_decay_uniform`)**: for EVERY `b ≥ 2`, EVERY
     `(b - 1) * γ ∉ ℤ`, and EVERY `V ≥ 1`, there exist `C > 0, c > 0` depending ONLY on `(b, γ, V)`
     (COMPLETELY INDEPENDENT OF `α` and `L`) such that for ALL `α` coprime to `b` with
     `∀ p prime, p ∣ b → ¬(p^(V * v_p(b)) ∣ (α - 1)) ∧ ¬(p^(V * v_p(b)) ∣ (α + 1))`,
     `twoChannelOverlap b γ L α ≤ C * (b ^ L) ^ (-c)` for ALL `L : ℕ`.
   - **Corollaries (`two_channel_overlap_decay_general`, `cyclic_two_channel_corr_decay_general`)**:
     unconditional exponential decay for ALL bases `b ≥ 2`, ALL `(b - 1) * γ ∉ ℤ`, and ALL `α ≥ 2`
     coprime to `b`, uniformly over all shifts `c_shift : ℕ`.
2. **Part II (Quadratic Top-Digit Cancellation & Exact Band-1 Linearity — R1)**:
   - Exact top-digit cancellation (`quad_top_digit_cancellation`): for any quadratic `Q`, any `q ≥ 1`,
     outside the top-digit carry zone all `2^q` cube vertices share the exact same quotient
     `⌊Q(k(a + y + h_ω)) / b^λ⌋`, which cancels identically in `cubeProdZ`.
   - Exact Band-1 linearity in `t` (`quad_band1_exact_linear_in_t`): for `λ ≤ 2 * μ` and
     `y = y₀ + t * b^μ`, Band 0 (`mod b^μ`) is independent of `t` and Band 1 (`[μ, λ)`) is
     100% EXACTLY linear in `t` modulo `b^(λ - μ)` with zero quadratic error.
-/

open Finset BigOperators

namespace H4P.HL.UR.DC.IntMCQD2.Q12275

/-! ### Core Definitions -/

noncomputable def e (t : ℝ) : ℂ :=
  Complex.exp (2 * ↑Real.pi * Complex.I * (t : ℂ))

def sb (b : ℕ) (n : ℤ) : ℕ :=
  (Nat.digits b n.natAbs).sum

noncomputable def conjPow (k : ℕ) (z : ℂ) : ℂ :=
  if Even k then z else starRingEnd ℂ z

def cubeWeight {r : ℕ} (ω : Fin r → Bool) : ℕ :=
  (Finset.univ.filter (fun i : Fin r => ω i = true)).card

noncomputable def cubeProdZ {r : ℕ} (A : ℤ → ℂ) (y : ℤ) (s : Fin r → ℤ) : ℂ :=
  ∏ ω : Fin r → Bool, conjPow (cubeWeight ω) (A (y + ∑ j : Fin r, if ω j then s j else 0))

noncomputable def fourierCoeff (b : ℕ) (γ : ℝ) (L h : ℕ) : ℂ :=
  ((b ^ L : ℂ)⁻¹) * ∑ u ∈ range (b ^ L),
    e (γ * (sb b (u : ℤ) : ℝ) - ((u * h : ℕ) : ℝ) / (b ^ L : ℝ))

noncomputable def phi (b : ℕ) (γ θ : ℝ) : ℝ :=
  ‖((b : ℂ)⁻¹) * ∑ d ∈ range b, e ((d : ℝ) * (γ - θ))‖

noncomputable def twoChannelOverlap (b : ℕ) (γ : ℝ) (L α : ℕ) : ℝ :=
  ∑ h ∈ range (b ^ L), ‖fourierCoeff b γ L h‖ * ‖fourierCoeff b γ L ((α * h) % b ^ L)‖

/-- General-base `b` multi-step Fourier chain weight:
`chainWeight b γ m x R = ∏_{j < m} φ_b(γ; (x + R) / b^(j + 1))`. -/
noncomputable def chainWeight (b : ℕ) (γ : ℝ) (m : ℕ) (x : ℝ) (R : ℕ) : ℝ :=
  ∏ j ∈ range m, phi b γ ((x + (R : ℝ)) / (b ^ (j + 1) : ℝ))

/-! ### Basic Character & Base-`b` Digit Helpers -/

lemma norm_e (t : ℝ) : ‖e t‖ = 1 := by
  unfold e
  have harg : 2 * ↑Real.pi * Complex.I * (t : ℂ) = (((2 * Real.pi * t) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

lemma e_add (x y : ℝ) : e (x + y) = e x * e y := by
  unfold e; rw [← Complex.exp_add]; congr 1; push_cast; ring

lemma e_sub (x y : ℝ) : e (x - y) = e x * starRingEnd ℂ (e y) := by
  unfold e; rw [← Complex.exp_conj, ← Complex.exp_add]; congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring

lemma e_zero : e 0 = 1 := by unfold e; simp

lemma e_int (z : ℤ) : e (z : ℝ) = 1 := by
  unfold e
  have harg : 2 * ↑Real.pi * Complex.I * ((z : ℝ) : ℂ) = (z : ℂ) * (2 * ↑Real.pi * Complex.I) := by
    push_cast; ring
  rw [harg, Complex.exp_int_mul_two_pi_mul_I]

lemma e_eq_one_iff (t : ℝ) : e t = 1 ↔ ∃ n : ℤ, t = (n : ℝ) := by
  constructor
  · intro h
    unfold e at h
    rw [Complex.exp_eq_one_iff] at h
    rcases h with ⟨n, hn⟩
    have hpi : (2 * ↑Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hmul : (2 * ↑Real.pi * Complex.I : ℂ) * (t : ℂ) =
        (2 * ↑Real.pi * Complex.I : ℂ) * (n : ℂ) := by linear_combination hn
    exact ⟨n, by exact_mod_cast mul_left_cancel₀ hpi hmul⟩
  · rintro ⟨n, rfl⟩; exact e_int n

lemma e_pow_nat (t : ℝ) (n : ℕ) : e t ^ n = e ((n : ℝ) * t) := by
  induction n with
  | zero => simp [e_zero]
  | succ n ih => rw [pow_succ, ih, ← e_add]; congr 1; push_cast; ring

lemma e_neg (t : ℝ) : e (-t) = (e t)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← e_add, neg_add_cancel, e_zero])

lemma sb_div_mod (b n : ℕ) (hb : 2 ≤ b) :
    sb b ((n : ℕ) : ℤ) = n % b + sb b ((n / b : ℕ) : ℤ) := by
  unfold sb; simp only [Int.natAbs_natCast]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [Nat.digits_def' (by omega : 1 < b) hn, List.sum_cons]

lemma sb_split_pow (b : ℕ) (hb : 2 ≤ b) :
    ∀ (lam n : ℕ), sb b (n : ℤ) = sb b ((n % b ^ lam : ℕ) : ℤ) + sb b ((n / b ^ lam : ℕ) : ℤ)
  | 0, n => by simp [sb]
  | lam + 1, n => by
    have h1 := sb_div_mod b n hb
    have h2 := sb_split_pow b hb lam (n / b)
    have h3 := sb_div_mod b (n % b ^ (lam + 1)) hb
    have hmod_mod : (n % b ^ (lam + 1)) % b = n % b := by
      rw [pow_succ, mul_comm, Nat.mod_mul_right_mod]
    have hmod_div : (n % b ^ (lam + 1)) / b = (n / b) % b ^ lam := by
      rw [pow_succ', Nat.mod_mul_right_div_self]
    have hdiv_div : (n / b) / b ^ lam = n / b ^ (lam + 1) := by
      rw [Nat.div_div_eq_div_mul, pow_succ']
    rw [h1, h2, h3, hmod_mod, hmod_div, hdiv_div]; omega

lemma phi_nonneg (b : ℕ) (γ θ : ℝ) : 0 ≤ phi b γ θ := norm_nonneg _

lemma phi_le_one (b : ℕ) (hb : 2 ≤ b) (γ θ : ℝ) : phi b γ θ ≤ 1 := by
  unfold phi
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  have hbpos : (0 : ℝ) < (b : ℝ) := by positivity
  rw [inv_mul_le_iff₀ hbpos, mul_one]
  refine (norm_sum_le _ _).trans ?_
  simp [norm_e]

lemma phi_periodic (b : ℕ) (γ θ : ℝ) (k : ℤ) : phi b γ (θ + (k : ℝ)) = phi b γ θ := by
  unfold phi; congr 2; refine Finset.sum_congr rfl fun d _ => ?_
  rw [show (d : ℝ) * (γ - (θ + (k : ℝ))) = (d : ℝ) * (γ - θ) + ((-(k * (d : ℤ)) : ℤ) : ℝ) by
    push_cast; ring, e_add, e_int, mul_one]

/-- Exact characterization of `φ_b(γ; θ) = 1`: holds iff `γ - θ ∈ ℤ`. -/
lemma phi_eq_one_iff (b : ℕ) (hb : 2 ≤ b) (γ θ : ℝ) :
    phi b γ θ = 1 ↔ ∃ n : ℤ, γ - θ = (n : ℝ) := by
  have hbpos : (0 : ℝ) < (b : ℝ) := by positivity
  constructor
  · intro h
    unfold phi at h
    rw [norm_mul, norm_inv, Complex.norm_natCast] at h
    have hnorm : ‖∑ d ∈ range b, e ((d : ℝ) * (γ - θ))‖ = (b : ℝ) := by
      have := congrArg (fun x => (b : ℝ) * x) h
      rw [← mul_assoc, mul_inv_cancel₀ hbpos.ne', one_mul, mul_one] at this
      exact this
    -- Use `‖∑_{d < b} z^d‖^2 = b + 2 ∑_{d₁ < d₂} cos(...)`, or simply `re(1 + z) ≤ 2`!
    -- Even cleaner: `b = ‖(1 + z) + ∑_{d=2}^{b-1} z^d‖ ≤ ‖1 + z‖ + (b - 2)`, so `‖1 + z‖ = 2`, hence `z = 1`!
    set z : ℂ := e (γ - θ)
    have hz_pow : ∀ d : ℕ, e ((d : ℝ) * (γ - θ)) = z ^ d := fun d => (e_pow_nat (γ - θ) d).symm
    have hsum_split : ∑ d ∈ range b, z ^ d = (1 + z) + ∑ d ∈ Ico 2 b, z ^ d := by
      have hsub : range 2 ⊆ range b := range_mono hb
      rw [← Finset.sum_sdiff hsub]
      have hsdiff : range b \ range 2 = Ico 2 b := by
        ext k; simp only [mem_sdiff, mem_range, mem_Ico]; omega
      rw [hsdiff, add_comm, Finset.sum_range_succ, Finset.sum_range_one]
      simp
    have h1z_ge : 2 ≤ ‖1 + z‖ := by
      have htri : ‖∑ d ∈ range b, z ^ d‖ ≤ ‖1 + z‖ + ‖∑ d ∈ Ico 2 b, z ^ d‖ := by
        rw [hsum_split]; exact norm_add_le _ _
      have hrest : ‖∑ d ∈ Ico 2 b, z ^ d‖ ≤ (b - 2 : ℕ) := by
        refine (norm_sum_le _ _).trans ?_
        have hpt : ∀ d ∈ Ico 2 b, ‖z ^ d‖ = 1 := fun d _ => by rw [norm_pow, norm_e, one_pow]
        rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Ico]
      simp_rw [hz_pow] at hnorm
      have hb2 : ((b - 2 : ℕ) : ℝ) = (b : ℝ) - 2 := by rw [Nat.cast_sub hb]; norm_num
      linarith
    -- Since `‖z‖ = 1` and `‖1 + z‖ ≥ 2`, `z.re = 1`, hence `z = 1`!
    have hnorm_sq : ‖1 + z‖ ^ 2 = 2 + 2 * z.re := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      have hz1 : z.re * z.re + z.im * z.im = 1 := by
        have := Complex.normSq_eq_norm_sq z
        rw [Complex.normSq_apply, norm_e, one_pow] at this
        exact this
      simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, zero_add]
      nlinarith
    have hre_le : z.re ≤ 1 := by
      have := Complex.re_le_norm z; rw [norm_e] at this; exact this
    have hre_eq : z.re = 1 := by nlinarith
    have him_eq : z.im = 0 := by
      have hz1 : z.re * z.re + z.im * z.im = 1 := by
        have := Complex.normSq_eq_norm_sq z
        rw [Complex.normSq_apply, norm_e, one_pow] at this
        exact this
      nlinarith
    have hz1 : z = 1 := Complex.ext hre_eq him_eq
    exact (e_eq_one_iff (γ - θ)).1 hz1
  · rintro ⟨n, hn⟩
    unfold phi
    have hterm : ∀ d ∈ range b, e ((d : ℝ) * (γ - θ)) = 1 := by
      intro d _
      rw [hn, show (d : ℝ) * (n : ℝ) = (((d : ℤ) * n : ℤ) : ℝ) by push_cast; ring, e_int]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_range,
      inv_mul_cancel₀ (Nat.cast_ne_zero.2 (by omega)), norm_one]

lemma sum_e_div_eq_zero (N : ℕ) (hN : 1 ≤ N) (k : ℤ) (hk0 : k ≠ 0) (hklt : |k| < (N : ℤ)) :
    ∑ r ∈ range N, e (((k : ℝ) * (r : ℝ)) / (N : ℝ)) = 0 := by
  have hNR : (0 : ℝ) < (N : ℝ) := by positivity
  let ζ : ℂ := e ((k : ℝ) / (N : ℝ))
  have hpow : ∀ r : ℕ, e (((k : ℝ) * (r : ℝ)) / (N : ℝ)) = ζ ^ r := by
    intro r; induction r with
    | zero => simp [e_zero]
    | succ r ih => rw [pow_succ, ← ih, ← e_add]; congr 1; push_cast; ring
  simp_rw [hpow]
  have hζ_pow : ζ ^ N = 1 := by
    rw [← hpow N]
    have harg : ((k : ℝ) * (N : ℝ)) / (N : ℝ) = (k : ℝ) := by field_simp [hNR.ne']
    rw [harg, e_int]
  have hζ_ne1 : ζ ≠ 1 := by
    intro h1
    rcases (e_eq_one_iff _).1 h1 with ⟨n, hn⟩
    have hmulZ : k = n * (N : ℤ) := by
      have hR : (k : ℝ) = (n : ℝ) * (N : ℝ) := by field_simp [hNR.ne'] at hn; linarith
      exact_mod_cast hR
    have habs := abs_lt.1 hklt
    have hn0 : n = 0 := by nlinarith
    subst hn0; omega
  have hgeom : (∑ r ∈ range N, ζ ^ r) * (ζ - 1) = 0 := by
    rw [geom_sum_mul, hζ_pow, sub_self]
  exact (mul_eq_zero.1 hgeom).resolve_right (sub_ne_zero.2 hζ_ne1)

lemma sum_phi_sq_eq_one (b : ℕ) (hb : 2 ≤ b) (γ θ : ℝ) :
    ∑ r ∈ range b, phi b γ (θ + (r : ℝ) / (b : ℝ)) ^ 2 = 1 := by
  have hbR : (0 : ℝ) < (b : ℝ) := by positivity
  have hpt : ∀ r : ℕ, phi b γ (θ + (r : ℝ) / (b : ℝ)) ^ 2 =
      ((b : ℝ) ^ 2)⁻¹ * ((∑ d₁ ∈ range b, ∑ d₂ ∈ range b,
        e (((d₁ : ℝ) - (d₂ : ℝ)) * (γ - θ)) * e ((((d₂ : ℤ) - (d₁ : ℤ) : ℤ) : ℝ) * (r : ℝ) / (b : ℝ))).re) := by
    intro r; unfold phi
    rw [norm_mul, norm_inv, Complex.norm_natCast, mul_pow, inv_pow]
    congr 1
    have hns : ‖∑ d ∈ range b, e ((d : ℝ) * (γ - (θ + (r : ℝ) / (b : ℝ))))‖ ^ 2 =
        ((∑ d ∈ range b, e ((d : ℝ) * (γ - (θ + (r : ℝ) / (b : ℝ))))) *
          starRingEnd ℂ (∑ d ∈ range b, e ((d : ℝ) * (γ - (θ + (r : ℝ) / (b : ℝ)))))).re := by
      rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [hns, map_sum, Finset.sum_mul]
    refine congrArg Complex.re (Finset.sum_congr rfl fun d₁ _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d₂ _ => ?_
    rw [← e_sub, ← e_add]; congr 1; push_cast; ring
  rw [Finset.sum_congr rfl (fun r _ => hpt r), ← Finset.mul_sum, ← Complex.re_sum]
  have hC : ∑ r ∈ range b, ∑ d₁ ∈ range b, ∑ d₂ ∈ range b,
      e (((d₁ : ℝ) - (d₂ : ℝ)) * (γ - θ)) * e ((((d₂ : ℤ) - (d₁ : ℤ) : ℤ) : ℝ) * (r : ℝ) / (b : ℝ)) =
      ((b : ℂ) ^ 2) := by
    rw [Finset.sum_comm]
    have hinner : ∀ d₁ ∈ range b, ∑ r ∈ range b, ∑ d₂ ∈ range b,
        e (((d₁ : ℝ) - (d₂ : ℝ)) * (γ - θ)) * e ((((d₂ : ℤ) - (d₁ : ℤ) : ℤ) : ℝ) * (r : ℝ) / (b : ℝ)) =
        (b : ℂ) := by
      intro d₁ hd₁; rw [Finset.sum_comm]
      have hdiag : ∀ d₂ ∈ range b, ∑ r ∈ range b,
          e (((d₁ : ℝ) - (d₂ : ℝ)) * (γ - θ)) * e ((((d₂ : ℤ) - (d₁ : ℤ) : ℤ) : ℝ) * (r : ℝ) / (b : ℝ)) =
          if d₂ = d₁ then (b : ℂ) else 0 := by
        intro d₂ hd₂; rw [← Finset.mul_sum]
        split_ifs with heq
        · subst heq; simp [e_zero]
        · have hd1_lt := mem_range.1 hd₁; have hd2_lt := mem_range.1 hd₂
          rw [sum_e_div_eq_zero b (by omega) ((d₂ : ℤ) - (d₁ : ℤ)) (by omega) (by rw [abs_lt]; omega), mul_zero]
      rw [Finset.sum_congr rfl hdiag, Finset.sum_ite_eq' (range b) d₁, if_pos hd₁]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, Finset.card_range, sq]
  rw [hC]
  have hre : ((b : ℂ) ^ 2).re = (b : ℝ) ^ 2 := by
    rw [show (b : ℂ) ^ 2 = (((b : ℝ) ^ 2 : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]
  rw [hre, inv_mul_cancel₀ (by positivity)]

/-! ### Part I: General-Base Chain Weight, 2-Level Branching & Exact DFT Rigidity -/

lemma chainWeight_nonneg (b : ℕ) (γ : ℝ) (m : ℕ) (x : ℝ) (R : ℕ) :
    0 ≤ chainWeight b γ m x R :=
  Finset.prod_nonneg fun _ _ => phi_nonneg b γ _

lemma chainWeight_mod (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (m : ℕ) (x : ℝ) (R k : ℕ) :
    chainWeight b γ m x (R + k * b ^ m) = chainWeight b γ m x R := by
  unfold chainWeight
  refine Finset.prod_congr rfl fun j hj => ?_
  have hjlt : j < m := mem_range.1 hj
  have hdiv : b ^ m = b ^ (j + 1) * b ^ (m - (j + 1)) := by rw [← pow_add]; congr 1; omega
  have hbpos : (b : ℝ) ^ (j + 1) ≠ 0 := by positivity
  have harg : (x + ((R + k * b ^ m : ℕ) : ℝ)) / ((b : ℝ) ^ (j + 1)) =
      (x + (R : ℝ)) / ((b : ℝ) ^ (j + 1)) + (((k * b ^ (m - (j + 1)) : ℕ) : ℤ) : ℝ) := by
    rw [hdiv]; push_cast; field_simp [hbpos]; ring
  rw [harg, phi_periodic]

lemma chainWeight_add (b : ℕ) (γ : ℝ) (m₁ m₂ : ℕ) (x : ℝ) (R : ℕ) :
    chainWeight b γ (m₁ + m₂) x R =
      chainWeight b γ m₁ x R *
        chainWeight b γ m₂ ((x + (R : ℝ)) / (b ^ m₁ : ℝ)) 0 := by
  unfold chainWeight
  rw [Finset.prod_range_add]
  refine congrArg (HMul.hMul _) (Finset.prod_congr rfl fun j _ => ?_)
  refine congrArg (phi b γ) ?_
  simp only [Nat.cast_zero, add_zero]
  rw [div_div, ← pow_add, show m₁ + (j + 1) = m₁ + j + 1 by omega]

lemma chainWeight_add_split (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (m₁ m₂ : ℕ) (x : ℝ) (r t : ℕ) :
    chainWeight b γ (m₁ + m₂) x (r + t * b ^ m₁) =
      chainWeight b γ m₁ x r *
        chainWeight b γ m₂ ((x + (r : ℝ)) / (b ^ m₁ : ℝ)) t := by
  rw [chainWeight_add, chainWeight_mod b hb]
  refine congrArg (HMul.hMul _) ?_
  unfold chainWeight
  refine Finset.prod_congr rfl fun j _ => ?_
  refine congrArg (phi b γ) ?_
  have hbm1 : (b : ℝ) ^ m₁ ≠ 0 := by positivity
  have harg : (x + ((r + t * b ^ m₁ : ℕ) : ℝ)) / (b ^ m₁ : ℝ) =
      (x + (r : ℝ)) / (b ^ m₁ : ℝ) + (t : ℝ) := by
    push_cast; field_simp [hbm1]; ring
  simp only [Nat.cast_zero, add_zero, harg]

/-- General-base `b` multi-step Parseval identity:
`∑_{R < b^m} chainWeight b γ m x R ^ 2 = 1`. -/
lemma sum_range_mul_split {α : Type*} [AddCommMonoid α] (M : ℕ) (f : ℕ → α) :
    ∀ k : ℕ, ∑ R ∈ range (M * k), f R = ∑ r ∈ range M, ∑ d ∈ range k, f (r + d * M)
  | 0 => by simp
  | k + 1 => by
    rw [Nat.mul_succ, Finset.sum_range_add, sum_range_mul_split M f k]
    simp_rw [Finset.sum_range_succ, Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun r _ => by rw [add_comm, mul_comm]

lemma sum_chainWeight_sq_eq_one (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (m : ℕ) (x : ℝ) :
    ∑ R ∈ range (b ^ m), chainWeight b γ m x R ^ 2 = 1 := by
  induction m with
  | zero => simp [chainWeight]
  | succ m ih =>
    have hsplit : ∑ R ∈ range (b ^ (m + 1)), chainWeight b γ (m + 1) x R ^ 2 =
        ∑ r ∈ range (b ^ m), ∑ d ∈ range b, chainWeight b γ (m + 1) x (r + d * b ^ m) ^ 2 := by
      rw [pow_succ]; exact sum_range_mul_split (b ^ m) (fun R => chainWeight b γ (m + 1) x R ^ 2) b
    rw [hsplit]
    have hinner : ∀ r ∈ range (b ^ m),
        ∑ d ∈ range b, chainWeight b γ (m + 1) x (r + d * b ^ m) ^ 2 =
          chainWeight b γ m x r ^ 2 := by
      intro r _
      have hterm : ∀ d ∈ range b,
          chainWeight b γ (m + 1) x (r + d * b ^ m) ^ 2 =
            chainWeight b γ m x r ^ 2 *
              phi b γ ((x + (r : ℝ)) / (b ^ (m + 1) : ℝ) + (d : ℝ) / (b : ℝ)) ^ 2 := by
        intro d _
        have hsp := chainWeight_add_split b hb γ m 1 x r d
        rw [hsp, mul_pow]
        refine congrArg (HMul.hMul _) (congrArg (· ^ 2) ?_)
        unfold chainWeight
        rw [Finset.prod_range_one]
        refine congrArg (phi b γ) ?_
        have hbmR : (b : ℝ) ^ m ≠ 0 := by positivity
        have hbR : (b : ℝ) ≠ 0 := by positivity
        rw [pow_one, pow_succ]; field_simp [hbmR, hbR]
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_phi_sq_eq_one b hb, mul_one]
    rw [Finset.sum_congr rfl hinner, ih]

/-- **Theorem I.1 (`two_level_branching_general`)**:
For EVERY base `b ≥ 2`, EVERY `γ` with `(b - 1) * γ ∉ ℤ` (sharp!), and EVERY `y ∈ ℝ`,
there exist distinct `a₁, a₂ ∈ range (b^2)` with `chainWeight b γ 2 y a₁ ≠ 0` and
`chainWeight b γ 2 y a₂ ≠ 0`. -/
theorem two_level_branching_general (b : ℕ) (hb : 2 ≤ b) (γ : ℝ)
    (hγ : ∀ n : ℤ, ((b : ℝ) - 1) * γ ≠ (n : ℝ)) (y : ℝ) :
    ∃ a₁ ∈ range (b ^ 2), ∃ a₂ ∈ range (b ^ 2), a₁ ≠ a₂ ∧
      chainWeight b γ 2 y a₁ ≠ 0 ∧ chainWeight b γ 2 y a₂ ≠ 0 := by
  have hsum := sum_chainWeight_sq_eq_one b hb γ 2 y
  have hex1 : ∃ a₁ ∈ range (b ^ 2), chainWeight b γ 2 y a₁ ≠ 0 := by
    by_contra hall; push_neg at hall
    have h0 : ∑ a ∈ range (b ^ 2), chainWeight b γ 2 y a ^ 2 = 0 :=
      Finset.sum_eq_zero fun a ha => by rw [hall a ha]; ring
    linarith
  rcases hex1 with ⟨a₁, ha₁, hw1⟩
  by_contra hno2; push_neg at hno2
  have hzero : ∀ a ∈ range (b ^ 2), a ≠ a₁ → chainWeight b γ 2 y a = 0 :=
    fun a ha hne => hno2 a₁ ha₁ a ha hne.symm hw1
  have hw1_sq : chainWeight b γ 2 y a₁ ^ 2 = 1 := by
    have hterm : ∑ a ∈ range (b ^ 2), chainWeight b γ 2 y a ^ 2 = chainWeight b γ 2 y a₁ ^ 2 := by
      rw [← Finset.add_sum_erase _ _ ha₁]
      have hrest : ∑ a ∈ (range (b ^ 2)).erase a₁, chainWeight b γ 2 y a ^ 2 = 0 :=
        Finset.sum_eq_zero fun a ha => by
          rw [hzero a (Finset.mem_of_mem_erase ha) (Finset.ne_of_mem_erase ha)]; ring
      linarith
    linarith
  have hw1_eq : chainWeight b γ 2 y a₁ = 1 := by
    have hnn := chainWeight_nonneg b γ 2 y a₁; nlinarith
  have hprod : chainWeight b γ 2 y a₁ =
      phi b γ ((y + (a₁ : ℝ)) / (b : ℝ)) * phi b γ ((y + (a₁ : ℝ)) / ((b : ℝ) ^ 2)) := by
    unfold chainWeight
    rw [Finset.prod_range_succ, Finset.prod_range_one]
    simp only [zero_add, pow_one]
  have h1le := phi_le_one b hb γ ((y + (a₁ : ℝ)) / (b : ℝ))
  have h2le := phi_le_one b hb γ ((y + (a₁ : ℝ)) / ((b : ℝ) ^ 2))
  have h1ge := phi_nonneg b γ ((y + (a₁ : ℝ)) / (b : ℝ))
  have h2ge := phi_nonneg b γ ((y + (a₁ : ℝ)) / ((b : ℝ) ^ 2))
  have h1eq : phi b γ ((y + (a₁ : ℝ)) / (b : ℝ)) = 1 := by nlinarith
  have h2eq : phi b γ ((y + (a₁ : ℝ)) / ((b : ℝ) ^ 2)) = 1 := by nlinarith
  rcases (phi_eq_one_iff b hb _ _).1 h1eq with ⟨n₀, hn₀⟩
  rcases (phi_eq_one_iff b hb _ _).1 h2eq with ⟨n₁, hn₁⟩
  have hbR : (b : ℝ) ≠ 0 := by positivity
  -- `(b - 1) * γ = b * (γ - (y + a₁)/b^2) - (γ - (y + a₁)/b) = b * n₁ - n₀ ∈ ℤ`, contradiction!
  refine hγ ((b : ℤ) * n₁ - n₀) ?_
  push_cast
  have hcomb : ((b : ℝ) - 1) * γ = (b : ℝ) * (γ - (y + (a₁ : ℝ)) / ((b : ℝ) ^ 2)) -
      (γ - (y + (a₁ : ℝ)) / (b : ℝ)) := by field_simp [hbR]; ring
  rw [hcomb, hn₁, hn₀]

/-- Iterating `two_level_branching_general` twice yields 4 pairwise distinct
`r₁, r₂, r₃, r₄ ∈ range (b^4)` with `chainWeight b γ 4 x r_i ≠ 0`. -/
lemma exists_four_nonzero_general (b : ℕ) (hb : 2 ≤ b) (γ : ℝ)
    (hγ : ∀ n : ℤ, ((b : ℝ) - 1) * γ ≠ (n : ℝ)) (x : ℝ) :
    ∃ r₁ ∈ range (b ^ 4), ∃ r₂ ∈ range (b ^ 4), ∃ r₃ ∈ range (b ^ 4), ∃ r₄ ∈ range (b ^ 4),
      r₁ ≠ r₂ ∧ r₁ ≠ r₃ ∧ r₁ ≠ r₄ ∧ r₂ ≠ r₃ ∧ r₂ ≠ r₄ ∧ r₃ ≠ r₄ ∧
      chainWeight b γ 4 x r₁ ≠ 0 ∧ chainWeight b γ 4 x r₂ ≠ 0 ∧
      chainWeight b γ 4 x r₃ ≠ 0 ∧ chainWeight b γ 4 x r₄ ≠ 0 := by
  rcases two_level_branching_general b hb γ hγ x with ⟨a₁, ha₁, a₂, ha₂, ha_ne, hwa1, hwa2⟩
  rcases two_level_branching_general b hb γ hγ ((x + (a₁ : ℝ)) / (b ^ 2 : ℝ)) with
    ⟨b₁, hb₁, b₂, hb₂, hb_ne, hwb1, hwb2⟩
  rcases two_level_branching_general b hb γ hγ ((x + (a₂ : ℝ)) / (b ^ 2 : ℝ)) with
    ⟨c₁, hc₁, c₂, hc₂, hc_ne, hwc1, hwc2⟩
  have ha1_lt := mem_range.1 ha₁; have ha2_lt := mem_range.1 ha₂
  have hb1_lt := mem_range.1 hb₁; have hb2_lt := mem_range.1 hb₂
  have hc1_lt := mem_range.1 hc₁; have hc2_lt := mem_range.1 hc₂
  have hb2_pos : 0 < b ^ 2 := by positivity
  have hb4_eq : b ^ 4 = b ^ 2 * b ^ 2 := by ring
  have hmem : ∀ a c : ℕ, a < b ^ 2 → c < b ^ 2 → a + c * b ^ 2 ∈ range (b ^ 4) := by
    intro a c ha hc; rw [mem_range, hb4_eq]; nlinarith
  have hne_diff : ∀ a c d e : ℕ, a < b ^ 2 → d < b ^ 2 → a ≠ d → a + c * b ^ 2 ≠ d + e * b ^ 2 := by
    intro a c d e ha hd hne heq
    have hmod := congrArg (· % b ^ 2) heq
    rw [add_comm a, mul_comm c, Nat.mul_add_mod, Nat.mod_eq_of_lt ha,
        add_comm d, mul_comm e, Nat.mul_add_mod, Nat.mod_eq_of_lt hd] at hmod
    exact hne hmod
  have hne_same : ∀ a c e : ℕ, c ≠ e → a + c * b ^ 2 ≠ a + e * b ^ 2 := by
    intro a c e hne heq; apply hne
    have h1 : c * b ^ 2 = e * b ^ 2 := by omega
    exact Nat.eq_of_mul_eq_mul_right hb2_pos h1
  refine ⟨a₁ + b₁ * b ^ 2, hmem a₁ b₁ ha1_lt hb1_lt,
          a₁ + b₂ * b ^ 2, hmem a₁ b₂ ha1_lt hb2_lt,
          a₂ + c₁ * b ^ 2, hmem a₂ c₁ ha2_lt hc1_lt,
          a₂ + c₂ * b ^ 2, hmem a₂ c₂ ha2_lt hc2_lt,
          hne_same a₁ b₁ b₂ hb_ne,
          hne_diff a₁ b₁ a₂ c₁ ha1_lt ha2_lt ha_ne,
          hne_diff a₁ b₁ a₂ c₂ ha1_lt ha2_lt ha_ne,
          hne_diff a₁ b₂ a₂ c₁ ha1_lt ha2_lt ha_ne,
          hne_diff a₁ b₂ a₂ c₂ ha1_lt ha2_lt ha_ne,
          hne_same a₂ c₁ c₂ hc_ne, ?_, ?_, ?_, ?_⟩
  · have h := chainWeight_add_split b hb γ 2 2 x a₁ b₁; rw [h]; exact mul_ne_zero hwa1 hwb1
  · have h := chainWeight_add_split b hb γ 2 2 x a₁ b₂; rw [h]; exact mul_ne_zero hwa1 hwb2
  · have h := chainWeight_add_split b hb γ 2 2 x a₂ c₁; rw [h]; exact mul_ne_zero hwa2 hwc1
  · have h := chainWeight_add_split b hb γ 2 2 x a₂ c₂; rw [h]; exact mul_ne_zero hwa2 hwc2

/-- **Theorem I.2 (`phi_sq_dft_formula`)**:
Exact discrete Fourier transform of `d ↦ φ_b(γ; θ + d/b)^2` for ALL `b ≥ 2` and `1 ≤ j < b`:
`∑_{d < b} φ_b(γ; θ + d/b)^2 * e(j d / b) = b⁻¹ * ((b - j) * e(j(γ - θ)) + j * e(-(b - j)(γ - θ)))`. -/
theorem phi_sq_dft_formula (b : ℕ) (hb : 2 ≤ b) (γ θ : ℝ) (j : ℕ) (hj1 : 1 ≤ j) (hjb : j < b) :
    ∑ d ∈ range b, ((phi b γ (θ + (d : ℝ) / (b : ℝ)) ^ 2 : ℝ) : ℂ) * e (((j : ℝ) * (d : ℝ)) / (b : ℝ)) =
      ((b : ℂ)⁻¹) * ((((b - j : ℕ) : ℂ) * e ((j : ℝ) * (γ - θ))) +
        ((j : ℂ) * e (-(((b - j : ℕ) : ℝ)) * (γ - θ)))) := by
  have hbpos : 0 < b := by omega
  have hpt : ∀ d : ℕ, ((phi b γ (θ + (d : ℝ) / (b : ℝ)) ^ 2 : ℝ) : ℂ) =
      ((b : ℂ) ^ 2)⁻¹ * ∑ a₁ ∈ range b, ∑ a₂ ∈ range b,
        e (((a₁ : ℝ) - (a₂ : ℝ)) * (γ - θ)) * e ((((a₂ : ℤ) - (a₁ : ℤ) : ℤ) : ℝ) * (d : ℝ) / (b : ℝ)) := by
    intro d; unfold phi
    rw [norm_mul, norm_inv, Complex.norm_natCast, mul_pow, inv_pow]
    push_cast
    congr 1
    rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a₂ _ => ?_
    rw [← e_sub, ← e_add]; congr 1; push_cast; ring
  simp_rw [hpt, mul_assoc]
  rw [← Finset.mul_sum]
  have hswap :
      ∑ d ∈ range b,
        (∑ a₁ ∈ range b, ∑ a₂ ∈ range b,
          e (((a₁ : ℝ) - (a₂ : ℝ)) * (γ - θ)) * e ((((a₂ : ℤ) - (a₁ : ℤ) : ℤ) : ℝ) * (d : ℝ) / (b : ℝ))) *
          e (((j : ℝ) * (d : ℝ)) / (b : ℝ)) =
      ∑ a₁ ∈ range b, ∑ a₂ ∈ range b,
        e (((a₁ : ℝ) - (a₂ : ℝ)) * (γ - θ)) *
          ∑ d ∈ range b, e ((((a₂ : ℤ) - (a₁ : ℤ) + (j : ℤ) : ℤ) : ℝ) * (d : ℝ) / (b : ℝ)) := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a₂ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [mul_assoc, ← e_add]; congr 2; push_cast; ring
  rw [hswap]
  -- Evaluate the inner `d`-sum: it equals `b` iff `a₁ - a₂ = j` or `a₁ - a₂ = -(b - j)`, else `0`!
  have hinner : ∀ a₁ ∈ range b, ∀ a₂ ∈ range b,
      ∑ d ∈ range b, e ((((a₂ : ℤ) - (a₁ : ℤ) + (j : ℤ) : ℤ) : ℝ) * (d : ℝ) / (b : ℝ)) =
        if (a₁ = a₂ + j ∨ a₂ = a₁ + (b - j)) then (b : ℂ) else 0 := by
    intro a₁ ha₁ a₂ ha₂
    have ha1 := mem_range.1 ha₁; have ha2 := mem_range.1 ha₂
    set k : ℤ := (a₂ : ℤ) - (a₁ : ℤ) + (j : ℤ)
    split_ifs with hor
    · rcases hor with h1 | h2
      · have hk0 : k = 0 := by dsimp only [k]; omega
        rw [hk0]; simp [e_zero]
      · have hkb : k = (b : ℤ) := by dsimp only [k]; omega
        rw [hkb]
        simp only [Int.cast_natCast]
        have hterm : ∀ d ∈ range b, e (((b : ℝ) * (d : ℝ)) / (b : ℝ)) = 1 := by
          intro d _
          have hbR : (b : ℝ) ≠ 0 := by positivity
          rw [mul_div_cancel_left₀ _ hbR, show (d : ℝ) = ((d : ℤ) : ℝ) by push_cast; rfl, e_int]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_range]
    · -- `k ≠ 0` and `k ≠ b`, and `-b < k < 2b`!
      by_cases hkl : k < (b : ℤ)
      · exact sum_e_div_eq_zero b hbpos k (by dsimp only [k]; omega) (by rw [abs_lt]; dsimp only [k]; omega)
      · -- `b < k < 2b`: shift `k` by `-b` so `0 < k - b < b`!
        have hshift : ∀ d : ℕ, e (((k : ℝ) * (d : ℝ)) / (b : ℝ)) =
            e ((((k - (b : ℤ) : ℤ) : ℝ) * (d : ℝ)) / (b : ℝ)) := by
          intro d
          have hbR : (b : ℝ) ≠ 0 := by positivity
          rw [show ((k : ℝ) * (d : ℝ)) / (b : ℝ) =
              (((k - (b : ℤ) : ℤ) : ℝ) * (d : ℝ)) / (b : ℝ) + ((d : ℤ) : ℝ) by
                push_cast; field_simp [hbR]; ring,
            e_add, e_int, mul_one]
        simp_rw [hshift]
        exact sum_e_div_eq_zero b hbpos (k - (b : ℤ)) (by dsimp only [k]; omega)
          (by rw [abs_lt]; dsimp only [k]; omega)
  -- Sum over `a₁, a₂ ∈ range b`.
  have hdouble :
      ∑ a₁ ∈ range b, ∑ a₂ ∈ range b,
        e (((a₁ : ℝ) - (a₂ : ℝ)) * (γ - θ)) *
          ∑ d ∈ range b, e ((((a₂ : ℤ) - (a₁ : ℤ) + (j : ℤ) : ℤ) : ℝ) * (d : ℝ) / (b : ℝ)) =
      (b : ℂ) * ((((b - j : ℕ) : ℂ) * e ((j : ℝ) * (γ - θ))) +
        ((j : ℂ) * e (-(((b - j : ℕ) : ℝ)) * (γ - θ)))) := by
    have hrew : ∀ a₁ ∈ range b,
        ∑ a₂ ∈ range b,
          e (((a₁ : ℝ) - (a₂ : ℝ)) * (γ - θ)) *
            ∑ d ∈ range b, e ((((a₂ : ℤ) - (a₁ : ℤ) + (j : ℤ) : ℤ) : ℝ) * (d : ℝ) / (b : ℝ)) =
        (b : ℂ) * (if j ≤ a₁ then e ((j : ℝ) * (γ - θ)) else e (-(((b - j : ℕ) : ℝ)) * (γ - θ))) := by
      intro a₁ ha₁
      have ha1 := mem_range.1 ha₁
      rw [Finset.sum_congr rfl (fun a₂ ha₂ => by rw [hinner a₁ ha₁ a₂ ha₂])]
      by_cases hja : j ≤ a₁
      · rw [if_pos hja]
        have huniq : ∀ a₂ ∈ range b,
            e (((a₁ : ℝ) - (a₂ : ℝ)) * (γ - θ)) *
              (if a₁ = a₂ + j ∨ a₂ = a₁ + (b - j) then (b : ℂ) else 0) =
            if a₂ = a₁ - j then (b : ℂ) * e ((j : ℝ) * (γ - θ)) else 0 := by
          intro a₂ ha₂; have ha2 := mem_range.1 ha₂
          split_ifs with h1 h2 h2
          · subst h2; rw [mul_comm]; congr 2; rw [Nat.cast_sub hja]; ring
          · omega
          · omega
          · rw [mul_zero]
        rw [Finset.sum_congr rfl huniq, Finset.sum_ite_eq' (range b) (a₁ - j),
          if_pos (mem_range.2 (by omega))]
      · rw [if_neg hja]
        have huniq : ∀ a₂ ∈ range b,
            e (((a₁ : ℝ) - (a₂ : ℝ)) * (γ - θ)) *
              (if a₁ = a₂ + j ∨ a₂ = a₁ + (b - j) then (b : ℂ) else 0) =
            if a₂ = a₁ + (b - j) then (b : ℂ) * e (-(((b - j : ℕ) : ℝ)) * (γ - θ)) else 0 := by
          intro a₂ ha₂; have ha2 := mem_range.1 ha₂
          split_ifs with h1 h2 h2
          · subst h2; rw [mul_comm]; congr 2; push_cast; ring
          · omega
          · omega
          · rw [mul_zero]
        rw [Finset.sum_congr rfl huniq, Finset.sum_ite_eq' (range b) (a₁ + (b - j)),
          if_pos (mem_range.2 (by omega))]
    rw [Finset.sum_congr rfl hrew, ← Finset.mul_sum]
    congr 1
    have hsplit_r : ∑ a₁ ∈ range b,
        (if j ≤ a₁ then e ((j : ℝ) * (γ - θ)) else e (-(((b - j : ℕ) : ℝ)) * (γ - θ))) =
        (∑ a₁ ∈ range b with j ≤ a₁, e ((j : ℝ) * (γ - θ))) +
        (∑ a₁ ∈ range b with ¬(j ≤ a₁), e (-(((b - j : ℕ) : ℝ)) * (γ - θ))) := by
      rw [Finset.sum_ite]
    rw [hsplit_r, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
    have hc1 : ((range b).filter (fun a₁ => j ≤ a₁)).card = b - j := by
      have heq : (range b).filter (fun a₁ => j ≤ a₁) = Ico j b := by
        ext a₁; simp only [mem_filter, mem_range, mem_Ico]; omega
      rw [heq, Nat.card_Ico]
    have hc2 : ((range b).filter (fun a₁ => ¬(j ≤ a₁))).card = j := by
      have heq : (range b).filter (fun a₁ => ¬(j ≤ a₁)) = range j := by
        ext a₁; simp only [mem_filter, mem_range]; omega
      rw [heq, Finset.card_range]
    rw [hc1, hc2]
  rw [hdouble, ← mul_assoc]
  have hbC : (b : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hbpos.ne'
  congr 1
  field_simp [hbC]

/-- Exact squared norm of the `j`-th DFT coefficient of `d ↦ φ_b(γ; θ + d/b)^2`:
`b^2 * ‖F_j(θ)‖^2 = b^2 - 2 j (b - j) * (1 - cos(2π b (γ - θ)))`. -/
lemma phi_sq_dft_norm_sq (b : ℕ) (hb : 2 ≤ b) (γ θ : ℝ) (j : ℕ) (hj1 : 1 ≤ j) (hjb : j < b) :
    (b : ℝ) ^ 2 * ‖∑ d ∈ range b, ((phi b γ (θ + (d : ℝ) / (b : ℝ)) ^ 2 : ℝ) : ℂ) *
        e (((j : ℝ) * (d : ℝ)) / (b : ℝ))‖ ^ 2 =
      (b : ℝ) ^ 2 - 2 * (j : ℝ) * ((b - j : ℕ) : ℝ) * (1 - Real.cos (2 * Real.pi * (b : ℝ) * (γ - θ))) := by
  rw [phi_sq_dft_formula b hb γ θ j hj1 hjb]
  rw [norm_mul, norm_inv, Complex.norm_natCast, mul_pow, inv_pow, ← mul_assoc,
    mul_inv_cancel₀ (by positivity), one_mul]
  set A : ℝ := ((b - j : ℕ) : ℝ)
  set B : ℝ := (j : ℝ)
  set z₁ : ℂ := e ((j : ℝ) * (γ - θ))
  set z₂ : ℂ := e (-(((b - j : ℕ) : ℝ)) * (γ - θ))
  have hns : ‖(A : ℂ) * z₁ + (B : ℂ) * z₂‖ ^ 2 =
      (((A : ℂ) * z₁ + (B : ℂ) * z₂) * starRingEnd ℂ ((A : ℂ) * z₁ + (B : ℂ) * z₂)).re := by
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [show (((b - j : ℕ) : ℂ) * z₁ + (j : ℂ) * z₂) = (A : ℂ) * z₁ + (B : ℂ) * z₂ by
    dsimp only [A, B]; push_cast; rfl, hns]
  have hconj1 : z₁ * starRingEnd ℂ z₁ = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_e]; norm_num
  have hconj2 : z₂ * starRingEnd ℂ z₂ = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_e]; norm_num
  have hcross : z₁ * starRingEnd ℂ z₂ = e ((b : ℝ) * (γ - θ)) := by
    dsimp only [z₁, z₂]; rw [← e_sub]; congr 1
    have hbj : ((b - j : ℕ) : ℝ) = (b : ℝ) - (j : ℝ) := Nat.cast_sub hjb.le
    rw [hbj]; ring
  have hcross' : z₂ * starRingEnd ℂ z₁ = starRingEnd ℂ (e ((b : ℝ) * (γ - θ))) := by
    rw [← hcross, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm]
  have hexp : ((A : ℂ) * z₁ + (B : ℂ) * z₂) * starRingEnd ℂ ((A : ℂ) * z₁ + (B : ℂ) * z₂) =
      ((A : ℂ) ^ 2) + ((B : ℂ) ^ 2) + (A : ℂ) * (B : ℂ) * (e ((b : ℝ) * (γ - θ)) + starRingEnd ℂ (e ((b : ℝ) * (γ - θ)))) := by
    simp only [map_add, map_mul, Complex.conj_ofReal]
    calc ((A : ℂ) * z₁ + (B : ℂ) * z₂) * ((A : ℂ) * starRingEnd ℂ z₁ + (B : ℂ) * starRingEnd ℂ z₂)
        = (A : ℂ) ^ 2 * (z₁ * starRingEnd ℂ z₁) + (B : ℂ) ^ 2 * (z₂ * starRingEnd ℂ z₂) +
          (A : ℂ) * (B : ℂ) * (z₁ * starRingEnd ℂ z₂ + z₂ * starRingEnd ℂ z₁) := by ring
      _ = _ := by rw [hconj1, hconj2, hcross, hcross']; ring
  rw [hexp, Complex.add_conj]
  have hre_e : (e ((b : ℝ) * (γ - θ))).re = Real.cos (2 * Real.pi * (b : ℝ) * (γ - θ)) := by
    unfold e
    have harg : 2 * ↑Real.pi * Complex.I * (((b : ℝ) * (γ - θ) : ℝ) : ℂ) =
        (((2 * Real.pi * (b : ℝ) * (γ - θ)) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [harg, Complex.exp_ofReal_mul_I_re]
  have hcast : ((A : ℂ) ^ 2 + (B : ℂ) ^ 2 + (A : ℂ) * (B : ℂ) * ↑(2 * (e ((b : ℝ) * (γ - θ))).re)) =
      (((A ^ 2 + B ^ 2 + A * B * (2 * (e ((b : ℝ) * (γ - θ))).re)) : ℝ) : ℂ) := by
    push_cast; ring
  rw [hcast, Complex.ofReal_re, hre_e]
  have hAB : A + B = (b : ℝ) := by
    dsimp only [A, B]; rw [Nat.cast_sub hjb.le]; ring
  nlinarith

/-- Triangle-inequality injectivity of `z ↦ (b - 1) z + z^{-(b-1)}` on the unit circle for `b ≥ 3`. -/
lemma unit_circle_map_inj (b : ℕ) (hb : 3 ≤ b) (z w : ℂ) (hz : ‖z‖ = 1) (hw : ‖w‖ = 1)
    (heq : ((b - 1 : ℕ) : ℂ) * z + z⁻¹ ^ (b - 1) = ((b - 1 : ℕ) : ℂ) * w + w⁻¹ ^ (b - 1)) :
    z = w := by
  by_contra hne
  have hz0 : z ≠ 0 := fun h => by rw [h, norm_zero] at hz; norm_num at hz
  have hw0 : w ≠ 0 := fun h => by rw [h, norm_zero] at hw; norm_num at hw
  have hsub : ((b - 1 : ℕ) : ℂ) * (z - w) = w⁻¹ ^ (b - 1) - z⁻¹ ^ (b - 1) := by
    linear_combination heq
  have hfac : w⁻¹ ^ (b - 1) - z⁻¹ ^ (b - 1) =
      (z - w) * ((z * w)⁻¹ ^ (b - 1) * ∑ k ∈ range (b - 1), z ^ k * w ^ (b - 2 - k)) := by
    have hgeom : (z - w) * ∑ k ∈ range (b - 1), z ^ k * w ^ (b - 2 - k) = z ^ (b - 1) - w ^ (b - 1) := by
      have h2 := geom_sum₂_mul z w (b - 1)
      have hrew : ∑ k ∈ range (b - 1), z ^ k * w ^ (b - 2 - k) =
          ∑ k ∈ range (b - 1), z ^ k * w ^ ((b - 1) - 1 - k) := rfl
      rw [hrew, mul_comm]; exact h2
    calc w⁻¹ ^ (b - 1) - z⁻¹ ^ (b - 1)
        = (z * w)⁻¹ ^ (b - 1) * (z ^ (b - 1) - w ^ (b - 1)) := by
            rw [mul_inv, mul_pow, mul_sub, mul_comm (z⁻¹ ^ (b - 1)) (w⁻¹ ^ (b - 1)),
              mul_assoc, ← mul_pow, inv_mul_cancel₀ hz0, one_pow, mul_one,
              mul_comm (w⁻¹ ^ (b - 1)), mul_assoc, ← mul_pow, inv_mul_cancel₀ hw0, one_pow, mul_one]
      _ = (z * w)⁻¹ ^ (b - 1) * ((z - w) * ∑ k ∈ range (b - 1), z ^ k * w ^ (b - 2 - k)) := by
            rw [← hgeom]
      _ = _ := by ring
  rw [hfac] at hsub
  have hcancel : ((b - 1 : ℕ) : ℂ) = (z * w)⁻¹ ^ (b - 1) * ∑ k ∈ range (b - 1), z ^ k * w ^ (b - 2 - k) := by
    have hzw0 : z - w ≠ 0 := sub_ne_zero.2 hne
    exact mul_left_cancel₀ hzw0 (by linear_combination hsub)
  have hnorm_sum : ‖∑ k ∈ range (b - 1), z ^ k * w ^ (b - 2 - k)‖ = ((b - 1 : ℕ) : ℝ) := by
    have hn := congrArg norm hcancel
    rw [Complex.norm_natCast, norm_mul, norm_pow, norm_inv, norm_mul, hz, hw, mul_one, inv_one,
      one_pow, one_mul] at hn
    exact hn.symm
  -- Split off `k = 0` (`w^(b-2)`) and `k = 1` (`z * w^(b-3)`)! Since `b - 1 ≥ 2`, `‖w^(b-2) + z * w^(b-3)‖ = 2`!
  have hb1 : 2 ≤ b - 1 := by omega
  have hsplit : ∑ k ∈ range (b - 1), z ^ k * w ^ (b - 2 - k) =
      (w ^ (b - 2) + z * w ^ (b - 3)) + ∑ k ∈ Ico 2 (b - 1), z ^ k * w ^ (b - 2 - k) := by
    have hsub2 : range 2 ⊆ range (b - 1) := range_mono hb1
    rw [← Finset.sum_sdiff hsub2]
    have hsdiff : range (b - 1) \ range 2 = Ico 2 (b - 1) := by
      ext k; simp only [mem_sdiff, mem_range, mem_Ico]; omega
    rw [hsdiff, add_comm, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [pow_zero, one_mul, Nat.sub_zero, pow_one, show b - 2 - 1 = b - 3 by omega]
  have hpair_ge : 2 ≤ ‖w ^ (b - 2) + z * w ^ (b - 3)‖ := by
    have htri : ‖∑ k ∈ range (b - 1), z ^ k * w ^ (b - 2 - k)‖ ≤
        ‖w ^ (b - 2) + z * w ^ (b - 3)‖ + ‖∑ k ∈ Ico 2 (b - 1), z ^ k * w ^ (b - 2 - k)‖ := by
      rw [hsplit]; exact norm_add_le _ _
    have hrest : ‖∑ k ∈ Ico 2 (b - 1), z ^ k * w ^ (b - 2 - k)‖ ≤ ((b - 1 - 2 : ℕ) : ℝ) := by
      refine (norm_sum_le _ _).trans ?_
      have hpt : ∀ k ∈ Ico 2 (b - 1), ‖z ^ k * w ^ (b - 2 - k)‖ = 1 := fun k _ => by
        rw [norm_mul, norm_pow, norm_pow, hz, hw, one_pow, one_pow, mul_one]
      rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Ico]
    have hcast : ((b - 1 - 2 : ℕ) : ℝ) = ((b - 1 : ℕ) : ℝ) - 2 := by
      rw [Nat.cast_sub hb1]; norm_num
    linarith
  -- Factor `w^(b-2) + z * w^(b-3) = w^(b-3) * (w + z)`, so `‖1 + z * w⁻¹‖ ≥ 2`, hence `z * w⁻¹ = 1`!
  have hzw_norm : 2 ≤ ‖1 + z * w⁻¹‖ := by
    have h1 : w ^ (b - 2) + z * w ^ (b - 3) = w ^ (b - 2) * (1 + z * w⁻¹) := by
      have hpow : w ^ (b - 2) = w ^ (b - 3) * w := by
        rw [← pow_succ]; congr 1; omega
      rw [mul_add, mul_one, hpow, mul_assoc, mul_left_comm w, mul_inv_cancel₀ hw0, mul_one]; ring
    rw [h1, norm_mul, norm_pow, hw, one_pow, one_mul] at hpair_ge
    exact hpair_ge
  set u : ℂ := z * w⁻¹
  have hu1 : ‖u‖ = 1 := by dsimp only [u]; rw [norm_mul, norm_inv, hz, hw, inv_one, mul_one]
  have hnorm_sq : ‖1 + u‖ ^ 2 = 2 + 2 * u.re := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hu_sq : u.re * u.re + u.im * u.im = 1 := by
      have := Complex.normSq_eq_norm_sq u
      rw [Complex.normSq_apply, hu1, one_pow] at this; exact this
    simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, zero_add]
    nlinarith
  have hre_le : u.re ≤ 1 := by have := Complex.re_le_norm u; rw [hu1] at this; exact this
  have hre_eq : u.re = 1 := by nlinarith
  have him_eq : u.im = 0 := by
    have hu_sq : u.re * u.re + u.im * u.im = 1 := by
      have := Complex.normSq_eq_norm_sq u
      rw [Complex.normSq_apply, hu1, one_pow] at this; exact this
    nlinarith
  have hu_eq : u = 1 := Complex.ext hre_eq him_eq
  exact hne (by dsimp only [u] at hu_eq; calc z = z * w⁻¹ * w := by field_simp [hw0]
    _ = 1 * w := by rw [hu_eq]
    _ = w := one_mul w)

/-- **Theorem I.3 (`phi_eq_all_digits_forces_phase`)**:
Algebraic rigidity of `φ_b` under affine digit permutations!
For EVERY `b ≥ 3`, `gcd(α, b) = 1`, and `u, v ∈ ℝ` with `b * (γ - u) ∉ ℤ`:
if `φ_b(γ; u + d/b) = φ_b(γ; v + (α * d)/b)` for ALL `d < b`, then
- EITHER `α % b = 1` AND `u - v ∈ ℤ`,
- OR `α % b = b - 1` AND `u + v - 2γ ∈ ℤ`! -/
theorem phi_eq_all_digits_forces_phase (b : ℕ) (hb : 3 ≤ b) (γ u v : ℝ) (α : ℕ)
    (hcop : Nat.Coprime α b) (hnondeg : ∀ n : ℤ, (b : ℝ) * (γ - u) ≠ (n : ℝ))
    (heq : ∀ d ∈ range b, phi b γ (u + (d : ℝ) / (b : ℝ)) =
      phi b γ (v + ((α * d : ℕ) : ℝ) / (b : ℝ))) :
    (α % b = 1 ∧ ∃ n : ℤ, u - v = (n : ℝ)) ∨
    (α % b = b - 1 ∧ ∃ n : ℤ, u + v - 2 * γ = (n : ℝ)) := by
  have hbpos : 0 < b := by omega
  have hb2 : 2 ≤ b := by omega
  -- Since `Nat.Coprime α b`, find `β < b` with `(α * β) % b = 1`.
  have hsurj : ∀ s ∈ range b, ∃ d ∈ range b, (α * d) % b = s := by
    have := Finset.surjOn_of_injOn_of_card_le (f := fun d => (α * d) % b)
      (s := range b) (t := range b)
      (fun d _ => mem_range.2 (Nat.mod_lt _ hbpos))
      (fun d₁ hd₁ d₂ hd₂ h => by
        have h1 := mem_range.1 hd₁; have h2 := mem_range.1 hd₂
        have hm : d₁ ≡ d₂ [MOD b] := Nat.ModEq.cancel_left_of_coprime hcop.symm h
        rw [Nat.ModEq, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hm; exact hm)
      le_rfl
    intro s hs; exact this hs
  rcases hsurj 1 (mem_range.2 (by omega)) with ⟨β, hβ_mem, hαβ⟩
  have hβ_lt := mem_range.1 hβ_mem
  have hβ1 : 1 ≤ β := by
    by_contra h0; have : β = 0 := by omega
    subst this; simp at hαβ
  -- Key DFT shift identity: for any `j ∈ [1, b)`, letting `k = (j * β) % b`,
  -- `DFT_j(u) = DFT_k(v)`!
  have hdft_eq : ∀ j : ℕ, 1 ≤ j → j < b →
      let k := (j * β) % b
      ∑ d ∈ range b, ((phi b γ (u + (d : ℝ) / (b : ℝ)) ^ 2 : ℝ) : ℂ) * e (((j : ℝ) * (d : ℝ)) / (b : ℝ)) =
      ∑ s ∈ range b, ((phi b γ (v + (s : ℝ) / (b : ℝ)) ^ 2 : ℝ) : ℂ) * e (((k : ℝ) * (s : ℝ)) / (b : ℝ)) := by
    intro j hj1 hjb k
    refine Finset.sum_bij (fun d _ => (α * d) % b)
      (fun d _ => mem_range.2 (Nat.mod_lt _ hbpos))
      (fun d₁ hd₁ d₂ hd₂ h => by
        have h1 := mem_range.1 hd₁; have h2 := mem_range.1 hd₂
        have hm : d₁ ≡ d₂ [MOD b] := Nat.ModEq.cancel_left_of_coprime hcop.symm h
        rw [Nat.ModEq, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hm; exact hm)
      (fun s hs => by rcases hsurj s hs with ⟨d, hd, hdeq⟩; exact ⟨d, hd, hdeq⟩) ?_
    intro d hd
    have hphi_d : phi b γ (u + (d : ℝ) / (b : ℝ)) =
        phi b γ (v + (((α * d) % b : ℕ) : ℝ) / (b : ℝ)) := by
      rw [heq d hd]
      set q := (α * d) / b
      have hdiv : α * d = b * q + (α * d) % b := (Nat.div_add_mod (α * d) b).symm
      have hbR : (b : ℝ) ≠ 0 := by positivity
      have harg : v + ((α * d : ℕ) : ℝ) / (b : ℝ) =
          (v + (((α * d) % b : ℕ) : ℝ) / (b : ℝ)) + ((q : ℤ) : ℝ) := by
        conv_lhs => rw [hdiv]
        push_cast; field_simp [hbR]; ring
      rw [harg, phi_periodic]
    rw [hphi_d]
    congr 1
    -- Show `(j * d) / b - (k * ((α * d) % b)) / b ∈ ℤ`!
    have hαβ_mod : α * β ≡ 1 [MOD b] := by
      rw [Nat.ModEq, Nat.mod_eq_of_lt (by omega : 1 < b)]; exact hαβ
    have hcong : k * ((α * d) % b) ≡ j * d [MOD b] := by
      dsimp only [k]
      calc ((j * β) % b) * ((α * d) % b) ≡ (j * β) * (α * d) [MOD b] :=
            Nat.ModEq.mul (Nat.mod_modEq _ _) (Nat.mod_modEq _ _)
        _ = j * ((α * β) * d) := by ring
        _ ≡ j * (1 * d) [MOD b] := Nat.ModEq.mul_left j (Nat.ModEq.mul_right d hαβ_mod)
        _ = j * d := by ring
    have hdvd : (b : ℤ) ∣ (((j * d : ℕ) : ℤ) - ((k * ((α * d) % b) : ℕ) : ℤ)) := by
      have h1 : ((j * d : ℕ) : ℤ) ≡ ((k * ((α * d) % b) : ℕ) : ℤ) [ZMOD (b : ℤ)] := by
        exact_mod_cast hcong.symm
      exact Int.ModEq.dvd h1.symm
    rcases hdvd with ⟨m, hm⟩
    have hbR : (b : ℝ) ≠ 0 := by positivity
    have harg : ((j : ℝ) * (d : ℝ)) / (b : ℝ) =
        ((k : ℝ) * (((α * d) % b : ℕ) : ℝ)) / (b : ℝ) + (m : ℝ) := by
      have hmR : ((j * d : ℕ) : ℝ) - ((k * ((α * d) % b) : ℕ) : ℝ) = (b : ℝ) * (m : ℝ) := by
        exact_mod_cast hm
      push_cast at hmR
      field_simp [hbR]; linarith
    rw [harg, e_add, e_int, mul_one]
  -- Step 1: Compare `j = 1` (with `k₁ = β`) and `j = α % b` (with `k = 1`) using `phi_sq_dft_norm_sq`!
  set A : ℝ := 1 - Real.cos (2 * Real.pi * (b : ℝ) * (γ - u))
  set B : ℝ := 1 - Real.cos (2 * Real.pi * (b : ℝ) * (γ - v))
  have hA_pos : 0 < A := by
    dsimp only [A]
    have hcos_lt : Real.cos (2 * Real.pi * (b : ℝ) * (γ - u)) < 1 := by
      refine lt_of_le_of_ne (Real.cos_le_one _) fun hcos1 => ?_
      have he1 : e ((b : ℝ) * (γ - u)) = 1 := by
        have hre : (e ((b : ℝ) * (γ - u))).re = 1 := by
          unfold e
          have harg : 2 * ↑Real.pi * Complex.I * (((b : ℝ) * (γ - u) : ℝ) : ℂ) =
              (((2 * Real.pi * (b : ℝ) * (γ - u)) : ℝ) : ℂ) * Complex.I := by push_cast; ring
          rw [harg, Complex.exp_ofReal_mul_I_re]; exact hcos1
        have him : (e ((b : ℝ) * (γ - u))).im = 0 := by
          have hsq := Complex.normSq_eq_norm_sq (e ((b : ℝ) * (γ - u)))
          rw [Complex.normSq_apply, norm_e, one_pow, hre] at hsq; nlinarith
        exact Complex.ext hre him
      rcases (e_eq_one_iff _).1 he1 with ⟨n, hn⟩
      exact hnondeg n hn
    linarith
  have hB_ge : 0 ≤ B := by dsimp only [B]; linarith [Real.cos_le_one (2 * Real.pi * (b : ℝ) * (γ - v))]
  -- Equation at `j = 1`: `(b - 1) * A = β * (b - β) * B`.
  have heq1 : ((b - 1 : ℕ) : ℝ) * A = (β : ℝ) * ((b - β : ℕ) : ℝ) * B := by
    have hd1 := hdft_eq 1 (by omega) (by omega)
    simp only [one_mul, Nat.mod_eq_of_lt hβ_lt] at hd1
    have hn1 := phi_sq_dft_norm_sq b hb2 γ u 1 (by omega) (by omega)
    have hn2 := phi_sq_dft_norm_sq b hb2 γ v β hβ1 hβ_lt
    rw [hd1] at hn1
    have hnorm_eq : (b : ℝ) ^ 2 - 2 * ((1 : ℕ) : ℝ) * ((b - 1 : ℕ) : ℝ) * A =
        (b : ℝ) ^ 2 - 2 * (β : ℝ) * ((b - β : ℕ) : ℝ) * B := by
      dsimp only [A, B]; exact hn1.symm.trans hn2
    norm_num at hnorm_eq; linarith
  -- Equation at `j₀ = α % b`: `j₀ * (b - j₀) * A = (b - 1) * B`.
  set j₀ := α % b
  have hj0_lt : j₀ < b := Nat.mod_lt α hbpos
  have hj0_1 : 1 ≤ j₀ := by
    by_contra h0; have hj00 : j₀ = 0 := by omega
    have hdvd : b ∣ α := Nat.dvd_of_mod_eq_zero hj00
    have h1 := Nat.dvd_gcd hdvd (dvd_refl b)
    rw [hcop.gcd_eq_one] at h1
    have := Nat.le_of_dvd (by omega) h1; omega
  have hj0β : (j₀ * β) % b = 1 := by
    have hαβ_mod : α * β ≡ 1 [MOD b] := by
      rw [Nat.ModEq, Nat.mod_eq_of_lt (by omega : 1 < b)]; exact hαβ
    have h1 : j₀ * β ≡ α * β [MOD b] := Nat.ModEq.mul_right β (Nat.mod_modEq α b)
    have h2 : j₀ * β ≡ 1 [MOD b] := h1.trans hαβ_mod
    rw [Nat.ModEq, Nat.mod_eq_of_lt (by omega : 1 < b)] at h2; exact h2
  have heq2 : (j₀ : ℝ) * ((b - j₀ : ℕ) : ℝ) * A = ((b - 1 : ℕ) : ℝ) * B := by
    have hd2 := hdft_eq j₀ hj0_1 hj0_lt
    dsimp only at hd2; rw [hj0β] at hd2
    have hn1 := phi_sq_dft_norm_sq b hb2 γ u j₀ hj0_1 hj0_lt
    have hn2 := phi_sq_dft_norm_sq b hb2 γ v 1 (by omega) (by omega)
    rw [hd2] at hn1
    have hnorm_eq : (b : ℝ) ^ 2 - 2 * (j₀ : ℝ) * ((b - j₀ : ℕ) : ℝ) * A =
        (b : ℝ) ^ 2 - 2 * ((1 : ℕ) : ℝ) * ((b - 1 : ℕ) : ℝ) * B := by
      dsimp only [A, B]; exact hn1.symm.trans hn2
    norm_num at hnorm_eq; linarith
  -- Quad lower bound: `k * (b - k) ≥ b - 1` for all `1 ≤ k < b`, with equality iff `k = 1 ∨ k = b - 1`!
  have hq_ge : ∀ k : ℕ, 1 ≤ k → k < b → ((b - 1 : ℕ) : ℝ) ≤ (k : ℝ) * ((b - k : ℕ) : ℝ) := by
    intro k hk1 hkb
    have h1 : ((b - k : ℕ) : ℝ) = (b : ℝ) - (k : ℝ) := Nat.cast_sub hkb.le
    have h2 : ((b - 1 : ℕ) : ℝ) = (b : ℝ) - 1 := Nat.cast_sub (by omega)
    rw [h1, h2]
    have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    have hkb1R : (k : ℝ) ≤ (b : ℝ) - 1 := by
      have : (k : ℝ) ≤ ((b - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : k ≤ b - 1)
      linarith
    nlinarith
  have hbm1_pos : (0 : ℝ) < ((b - 1 : ℕ) : ℝ) := by
    have : 0 < b - 1 := by omega
    exact_mod_cast this
  have hAB : A = B := by
    have h1 : ((b - 1 : ℕ) : ℝ) * B ≤ ((b - 1 : ℕ) : ℝ) * A := by
      rw [heq1]; exact mul_le_mul_of_nonneg_right (hq_ge β hβ1 hβ_lt) hB_ge
    have h2 : ((b - 1 : ℕ) : ℝ) * A ≤ ((b - 1 : ℕ) : ℝ) * B := by
      rw [← heq2]; exact mul_le_mul_of_nonneg_right (hq_ge j₀ hj0_1 hj0_lt) hA_pos.le
    nlinarith
  -- Deduce `β = 1 ∨ β = b - 1` (and hence `j₀ = 1 ∨ j₀ = b - 1`).
  have hβ_eq : (β : ℝ) * ((b - β : ℕ) : ℝ) = ((b - 1 : ℕ) : ℝ) := by
    rw [← hAB] at heq1; nlinarith
  have hβ_cases : β = 1 ∨ β = b - 1 := by
    have h1 : ((b - β : ℕ) : ℝ) = (b : ℝ) - (β : ℝ) := Nat.cast_sub hβ_lt.le
    have h2 : ((b - 1 : ℕ) : ℝ) = (b : ℝ) - 1 := Nat.cast_sub (by omega)
    rw [h1, h2] at hβ_eq
    have hfac : ((β : ℝ) - 1) * ((b : ℝ) - 1 - (β : ℝ)) = 0 := by linarith
    rcases mul_eq_zero.1 hfac with h | h
    · left; exact_mod_cast (by linarith : (β : ℝ) = 1)
    · right; have : (β : ℝ) = ((b - 1 : ℕ) : ℝ) := by rw [h2]; linarith
      exact_mod_cast this
  -- Step 2: Apply `unit_circle_map_inj` to `hdft_eq 1`!
  have hd1 := hdft_eq 1 (by omega) (by omega)
  simp only [one_mul, Nat.mod_eq_of_lt hβ_lt] at hd1
  rw [phi_sq_dft_formula b hb2 γ u 1 (by omega) (by omega),
      phi_sq_dft_formula b hb2 γ v β hβ1 hβ_lt] at hd1
  have hbC : ((b : ℂ)⁻¹) ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.2 hbpos.ne')
  have hcore := mul_left_cancel₀ hbC hd1
  rcases hβ_cases with hβ1' | hβbm1
  · left
    have hj0_eq1 : α % b = 1 := by
      have h1 : j₀ * 1 % b = 1 := by rwa [hβ1'] at hj0β
      rw [mul_one, Nat.mod_eq_of_lt hj0_lt] at h1; exact h1
    refine ⟨hj0_eq1, ?_⟩
    rw [hβ1'] at hcore
    simp only [Nat.cast_one, one_mul] at hcore
    have hrew1 : e (-(((b - 1 : ℕ) : ℝ)) * (γ - u)) = (e (γ - u))⁻¹ ^ (b - 1) := by
      rw [← e_neg, e_pow_nat]; congr 1; ring
    have hrew2 : e (-(((b - 1 : ℕ) : ℝ)) * (γ - v)) = (e (γ - v))⁻¹ ^ (b - 1) := by
      rw [← e_neg, e_pow_nat]; congr 1; ring
    rw [hrew1, hrew2] at hcore
    have hzw := unit_circle_map_inj b hb (e (γ - u)) (e (γ - v)) (norm_e _) (norm_e _) hcore
    have he1 : e (v - u) = 1 := by
      rw [show v - u = (γ - u) - (γ - v) by ring, e_sub, hzw, Complex.mul_conj,
        Complex.normSq_eq_norm_sq, norm_e]; norm_num
    rcases (e_eq_one_iff _).1 he1 with ⟨n, hn⟩
    exact ⟨-n, by push_cast; linarith⟩
  · right
    have hj0_eqbm1 : α % b = b - 1 := by
      have h1 : (j₀ * (b - 1)) % b = 1 := by rwa [hβbm1] at hj0β
      have h2 : j₀ * (b - 1) + j₀ = j₀ * b := by
        calc j₀ * (b - 1) + j₀ = j₀ * (b - 1 + 1) := by ring
          _ = j₀ * b := by rw [Nat.sub_add_cancel (by omega : 1 ≤ b)]
      have hmod0 : (j₀ * (b - 1) + j₀) % b = 0 := by rw [h2]; exact Nat.mul_mod_left j₀ b
      have hmod1 : (1 + j₀) % b = 0 := by
        rw [Nat.add_mod, h1, Nat.mod_eq_of_lt hj0_lt] at hmod0; exact hmod0
      by_cases hlt' : 1 + j₀ < b
      · rw [Nat.mod_eq_of_lt hlt'] at hmod1; omega
      · omega
    refine ⟨hj0_eqbm1, ?_⟩
    rw [hβbm1] at hcore
    have hsub_eq : b - (b - 1) = 1 := by omega
    rw [hsub_eq] at hcore
    simp only [Nat.cast_one, one_mul] at hcore
    have hrew1 : e (-(((b - 1 : ℕ) : ℝ)) * (γ - u)) = (e (γ - u))⁻¹ ^ (b - 1) := by
      rw [← e_neg, e_pow_nat]; congr 1; ring
    have hrew2 : e (((b - 1 : ℕ) : ℝ) * (γ - v)) = (e (-(γ - v)))⁻¹ ^ (b - 1) := by
      rw [e_neg, inv_inv, e_pow_nat]
    have hrew3 : e (-(1 : ℝ) * (γ - v)) = e (-(γ - v)) := by congr 1; ring
    rw [hrew1, hrew2, hrew3] at hcore
    have hcore' : ((b - 1 : ℕ) : ℂ) * e (γ - u) + (e (γ - u))⁻¹ ^ (b - 1) =
        ((b - 1 : ℕ) : ℂ) * e (-(γ - v)) + (e (-(γ - v)))⁻¹ ^ (b - 1) := by
      linear_combination hcore
    have hzw := unit_circle_map_inj b hb (e (γ - u)) (e (-(γ - v))) (norm_e _) (norm_e _) hcore'
    have he1 : e (2 * γ - u - v) = 1 := by
      rw [show 2 * γ - u - v = (γ - u) - (-(γ - v)) by ring, e_sub, hzw, Complex.mul_conj,
        Complex.normSq_eq_norm_sq, norm_e]; norm_num
    rcases (e_eq_one_iff _).1 he1 with ⟨n, hn⟩
    exact ⟨-n, by push_cast; linarith⟩

/-- Binary (`b = 2`) analogue of `phi_eq_all_digits_forces_phase`:
if `φ_2(γ; u) = φ_2(γ; v)` then `u - v ∈ ℤ` or `u + v - 2γ ∈ ℤ`. -/
lemma phi_two_eq_forces_phase (γ u v : ℝ) (heq : phi 2 γ u = phi 2 γ v) :
    (∃ n : ℤ, u - v = (n : ℝ)) ∨ (∃ n : ℤ, u + v - 2 * γ = (n : ℝ)) := by
  have hphi2 : ∀ θ : ℝ, phi 2 γ θ = |Real.cos (Real.pi * (γ - θ))| := by
    intro θ; unfold phi
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.cast_zero, zero_mul, e_zero, Nat.cast_one, one_mul]
    have h1 : (1 : ℂ) + e (γ - θ) =
        e ((γ - θ) / 2) * (2 * (Real.cos (Real.pi * (γ - θ)) : ℂ)) := by
      unfold e; rw [Complex.ofReal_cos, Complex.cos]
      have ha : 2 * ↑Real.pi * Complex.I * (((γ - θ) / 2 : ℝ) : ℂ) =
          ((Real.pi * (γ - θ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      have hb : 2 * ↑Real.pi * Complex.I * ((γ - θ : ℝ) : ℂ) =
          2 * (((Real.pi * (γ - θ) : ℝ) : ℂ) * Complex.I) := by push_cast; ring
      rw [ha, hb]
      set z : ℂ := ((Real.pi * (γ - θ) : ℝ) : ℂ) * Complex.I
      have hmul : Complex.exp z * (Complex.exp z + Complex.exp (-z)) = Complex.exp (2 * z) + 1 := by
        rw [mul_add, ← Complex.exp_add, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, two_mul]
      have h2 : (2 : ℂ) * ((Complex.exp z + Complex.exp (-z)) / 2) = Complex.exp z + Complex.exp (-z) := by ring
      have hneg : (-((Real.pi * (γ - θ) : ℝ) : ℂ) * Complex.I) = -z := by dsimp only [z]; ring
      rw [hneg, h2, hmul]; ring
    rw [h1, norm_mul, norm_mul, norm_mul, norm_inv, norm_e, one_mul, Complex.norm_real, Real.norm_eq_abs]
    norm_num; ring
  rw [hphi2, hphi2] at heq
  have hsq : Real.cos (Real.pi * (γ - u)) ^ 2 = Real.cos (Real.pi * (γ - v)) ^ 2 := by
    calc Real.cos (Real.pi * (γ - u)) ^ 2 = |Real.cos (Real.pi * (γ - u))| ^ 2 := (sq_abs _).symm
      _ = |Real.cos (Real.pi * (γ - v))| ^ 2 := by rw [heq]
      _ = Real.cos (Real.pi * (γ - v)) ^ 2 := sq_abs _
  have hcos2 : Real.cos (2 * Real.pi * (γ - u)) = Real.cos (2 * Real.pi * (γ - v)) := by
    have h1 := Real.cos_two_mul (Real.pi * (γ - u))
    have h2 := Real.cos_two_mul (Real.pi * (γ - v))
    have ha1 : 2 * (Real.pi * (γ - u)) = 2 * Real.pi * (γ - u) := by ring
    have ha2 : 2 * (Real.pi * (γ - v)) = 2 * Real.pi * (γ - v) := by ring
    rw [ha1] at h1; rw [ha2] at h2; linarith
  have hsin_prod : Real.sin (Real.pi * (2 * γ - u - v)) * Real.sin (Real.pi * (u - v)) = 0 := by
    have hsub := Real.cos_sub_cos (2 * Real.pi * (γ - u)) (2 * Real.pi * (γ - v))
    rw [hcos2, sub_self] at hsub
    have h1 : (2 * Real.pi * (γ - u) + 2 * Real.pi * (γ - v)) / 2 = Real.pi * (2 * γ - u - v) := by ring
    have h2 : (2 * Real.pi * (γ - u) - 2 * Real.pi * (γ - v)) / 2 = -(Real.pi * (u - v)) := by ring
    rw [h1, h2, Real.sin_neg] at hsub; linarith
  rcases mul_eq_zero.1 hsin_prod with h1 | h2
  · right
    rw [Real.sin_eq_zero_iff] at h1
    rcases h1 with ⟨n, hn⟩
    exact ⟨-n, by push_cast; have := mul_left_cancel₀ Real.pi_ne_zero (by linarith : Real.pi * (2 * γ - u - v) = Real.pi * (n : ℝ)); linarith⟩
  · left
    rw [Real.sin_eq_zero_iff] at h2
    rcases h2 with ⟨n, hn⟩
    exact ⟨n, mul_left_cancel₀ Real.pi_ne_zero (by linarith)⟩

/-! ### Fourier Factorization, Overlap Contraction & Uniform General-Base Decay (R2) -/

lemma fourierCoeff_mod (b : ℕ) (γ : ℝ) (L h k : ℕ) :
    fourierCoeff b γ L (h + k * b ^ L) = fourierCoeff b γ L h := by
  unfold fourierCoeff
  refine congrArg (HMul.hMul _) (Finset.sum_congr rfl fun u hu => ?_)
  by_cases hb0 : b = 0
  · subst hb0
    rcases L with _ | L
    · have hu0 : u = 0 := by simpa using hu
      subst hu0; simp
    · simp at hu
  · have hbL : (b : ℝ) ^ L ≠ 0 := by positivity
    have harg : γ * (sb b (u : ℤ) : ℝ) - ((u * (h + k * b ^ L) : ℕ) : ℝ) / (b ^ L : ℝ) =
        (γ * (sb b (u : ℤ) : ℝ) - ((u * h : ℕ) : ℝ) / (b ^ L : ℝ)) +
          ((-(u * k : ℤ) : ℤ) : ℝ) := by
      push_cast; field_simp [hbL]; ring
    rw [harg, e_add, e_int, mul_one]

lemma fourierCoeff_zero (b : ℕ) (γ : ℝ) (h : ℕ) : fourierCoeff b γ 0 h = 1 := by
  unfold fourierCoeff; simp [sb, e_zero]

lemma norm_fourierCoeff_succ (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (L h : ℕ) :
    ‖fourierCoeff b γ (L + 1) h‖ =
      ‖fourierCoeff b γ L (h % b ^ L)‖ * phi b γ ((h : ℝ) / ((b ^ (L + 1) : ℕ) : ℝ)) := by
  have hbpos : 0 < b := by omega
  have hbR : (b : ℝ) ≠ 0 := by positivity
  have hbLR : ((b ^ L : ℕ) : ℝ) ≠ 0 := by positivity
  have hfac : fourierCoeff b γ (L + 1) h =
      fourierCoeff b γ L h *
        (((b : ℂ)⁻¹) * ∑ d ∈ range b, e ((d : ℝ) * (γ - (h : ℝ) / ((b ^ (L + 1) : ℕ) : ℝ)))) := by
    unfold fourierCoeff
    have hsplit :
        ∑ u ∈ range (b ^ (L + 1)),
          e (γ * (sb b (u : ℤ) : ℝ) - ((u * h : ℕ) : ℝ) / (b ^ (L + 1) : ℝ)) =
        ∑ d ∈ range b, ∑ u₁ ∈ range (b ^ L),
          e (γ * (sb b ((d + u₁ * b : ℕ) : ℤ) : ℝ) -
              (((d + u₁ * b) * h : ℕ) : ℝ) / (b ^ (L + 1) : ℝ)) := by
      rw [show b ^ (L + 1) = b * b ^ L from pow_succ' b L]
      exact sum_range_mul_split b _ (b ^ L)
    have hterm : ∀ d ∈ range b, ∀ u₁ ∈ range (b ^ L),
        e (γ * (sb b ((d + u₁ * b : ℕ) : ℤ) : ℝ) -
            (((d + u₁ * b) * h : ℕ) : ℝ) / (b ^ (L + 1) : ℝ)) =
        e ((d : ℝ) * (γ - (h : ℝ) / ((b ^ (L + 1) : ℕ) : ℝ))) *
          e (γ * (sb b (u₁ : ℤ) : ℝ) - ((u₁ * h : ℕ) : ℝ) / (b ^ L : ℝ)) := by
      intro d hd u₁ _
      have hd_lt := mem_range.1 hd
      have hsb : sb b ((d + u₁ * b : ℕ) : ℤ) = d + sb b (u₁ : ℤ) := by
        rw [sb_div_mod b (d + u₁ * b) hb]
        have hmod : (d + u₁ * b) % b = d := by
          rw [add_comm, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hd_lt]
        have hdiv : (d + u₁ * b) / b = u₁ := by
          rw [add_comm, mul_comm, Nat.mul_add_div hbpos, Nat.div_eq_of_lt hd_lt, add_zero]
        rw [hmod, hdiv]
      rw [hsb, ← e_add]
      congr 1
      have hbL' : (b : ℝ) ^ L ≠ 0 := by positivity
      push_cast; rw [pow_succ']; field_simp [hbR, hbL']; ring
    have hsum :
        ∑ u ∈ range (b ^ (L + 1)),
          e (γ * (sb b (u : ℤ) : ℝ) - ((u * h : ℕ) : ℝ) / (b ^ (L + 1) : ℝ)) =
        (∑ u₁ ∈ range (b ^ L),
          e (γ * (sb b (u₁ : ℤ) : ℝ) - ((u₁ * h : ℕ) : ℝ) / (b ^ L : ℝ))) *
        (∑ d ∈ range b, e ((d : ℝ) * (γ - (h : ℝ) / ((b ^ (L + 1) : ℕ) : ℝ)))) := by
      rw [hsplit]
      have h1 :
          ∑ d ∈ range b, ∑ u₁ ∈ range (b ^ L),
            e (γ * (sb b ((d + u₁ * b : ℕ) : ℤ) : ℝ) -
                (((d + u₁ * b) * h : ℕ) : ℝ) / (b ^ (L + 1) : ℝ)) =
          ∑ d ∈ range b,
            e ((d : ℝ) * (γ - (h : ℝ) / ((b ^ (L + 1) : ℕ) : ℝ))) *
              ∑ u₁ ∈ range (b ^ L),
                e (γ * (sb b (u₁ : ℤ) : ℝ) - ((u₁ * h : ℕ) : ℝ) / (b ^ L : ℝ)) := by
        refine Finset.sum_congr rfl fun d hd => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun u₁ hu₁ => hterm d hd u₁ hu₁
      rw [h1, ← Finset.sum_mul, mul_comm]
    have hcast_eq : ((b : ℂ) ^ (L + 1))⁻¹ = ((b : ℂ) ^ L)⁻¹ * (b : ℂ)⁻¹ := by
      rw [pow_succ, mul_inv]
    rw [hsum, hcast_eq]; ring
  rw [hfac, norm_mul]
  have hmod : fourierCoeff b γ L h = fourierCoeff b γ L (h % b ^ L) := by
    have hdiv : h = h % b ^ L + (h / b ^ L) * b ^ L := by
      have := Nat.div_add_mod h (b ^ L); linarith
    conv_lhs => rw [hdiv]
    exact fourierCoeff_mod b γ L (h % b ^ L) (h / b ^ L)
  rw [hmod]; rfl

lemma norm_fourierCoeff_add_pow (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (L : ℕ) :
    ∀ (m r R : ℕ),
      ‖fourierCoeff b γ (L + m) (r + R * b ^ L)‖ =
        ‖fourierCoeff b γ L (r % b ^ L)‖ * chainWeight b γ m ((r : ℝ) / ((b ^ L : ℕ) : ℝ)) R := by
  intro m
  induction m with
  | zero =>
    intro r R
    simp only [add_zero, chainWeight, range_zero, prod_empty, mul_one]
    rw [fourierCoeff_mod]
    have hdiv : r = r % b ^ L + (r / b ^ L) * b ^ L := by
      have := Nat.div_add_mod r (b ^ L); rw [mul_comm] at this; linarith
    conv_lhs => rw [hdiv]
    rw [fourierCoeff_mod]
  | succ m ih =>
    intro r R
    have hbpos : 0 < b := by omega
    have hbLR : ((b ^ L : ℕ) : ℝ) ≠ 0 := by positivity
    rw [← add_assoc, norm_fourierCoeff_succ b hb]
    have hmod_fc : ‖fourierCoeff b γ (L + m) ((r + R * b ^ L) % b ^ (L + m))‖ =
        ‖fourierCoeff b γ (L + m) (r + R * b ^ L)‖ := by
      have hdiv : r + R * b ^ L = (r + R * b ^ L) % b ^ (L + m) +
          ((r + R * b ^ L) / b ^ (L + m)) * b ^ (L + m) := by
        have := Nat.div_add_mod (r + R * b ^ L) (b ^ (L + m)); rw [mul_comm] at this; linarith
      conv_rhs => rw [hdiv]
      rw [fourierCoeff_mod]
    rw [hmod_fc, ih r R, mul_assoc]
    refine congrArg (HMul.hMul _) ?_
    unfold chainWeight
    rw [Finset.prod_range_succ]
    refine congrArg (HMul.hMul _) (congrArg (phi b γ) ?_)
    have hpow : ((b ^ (L + m + 1) : ℕ) : ℝ) = ((b ^ L : ℕ) : ℝ) * ((b : ℝ) ^ (m + 1)) := by
      rw [show L + m + 1 = L + (m + 1) by omega, pow_add]; push_cast; rfl
    rw [hpow]; push_cast; field_simp [hbLR]

/-- General-base `b` `m`-step two-channel overlap contraction function. -/
noncomputable def overlapContractF (b : ℕ) (γ : ℝ) (m α_m q_m : ℕ) (x y : ℝ) : ℝ :=
  ∑ R ∈ range (b ^ m),
    chainWeight b γ m x R * chainWeight b γ m y ((q_m + α_m * R) % b ^ m)

private lemma continuous_range_sum {X A : Type*} [TopologicalSpace X] [AddCommMonoid A]
    [TopologicalSpace A] [ContinuousAdd A] (n : ℕ) (f : ℕ → X → A)
    (hf : ∀ i, Continuous (f i)) : Continuous (fun x => ∑ i ∈ range n, f i x) := by
  induction n with
  | zero => simp [continuous_const]
  | succ n ih =>
    simp_rw [Finset.sum_range_succ]
    exact ih.add (hf n)

private lemma continuous_range_prod {X A : Type*} [TopologicalSpace X] [CommMonoid A]
    [TopologicalSpace A] [ContinuousMul A] (n : ℕ) (f : ℕ → X → A)
    (hf : ∀ i, Continuous (f i)) : Continuous (fun x => ∏ i ∈ range n, f i x) := by
  induction n with
  | zero => simp [continuous_const]
  | succ n ih =>
    simp_rw [Finset.prod_range_succ]
    exact ih.mul (hf n)

lemma continuous_phi (b : ℕ) (γ : ℝ) : Continuous (phi b γ) := by
  unfold phi
  refine Continuous.norm (continuous_const.mul (continuous_range_sum b _ fun d => ?_))
  unfold e
  refine Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp ?_))
  exact continuous_const.mul (continuous_const.sub continuous_id)

lemma continuous_chainWeight (b : ℕ) (γ : ℝ) (m R : ℕ) :
    Continuous (fun x : ℝ => chainWeight b γ m x R) := by
  unfold chainWeight
  refine continuous_range_prod m _ fun j => ?_
  exact (continuous_phi b γ).comp ((continuous_id.add continuous_const).div_const _)

lemma continuous_overlapContractF (b : ℕ) (γ : ℝ) (m α_m q_m : ℕ) :
    Continuous (fun p : ℝ × ℝ => overlapContractF b γ m α_m q_m p.1 p.2) := by
  unfold overlapContractF
  refine continuous_range_sum (b ^ m) _ fun R => ?_
  exact ((continuous_chainWeight b γ m R).comp continuous_fst).mul
    ((continuous_chainWeight b γ m _).comp continuous_snd)

lemma overlapContractF_eq_one_sub_half_sq (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (m α_m q_m : ℕ)
    (hcop : Nat.Coprime α_m b) (x y : ℝ) :
    overlapContractF b γ m α_m q_m x y =
      1 - (1 / 2 : ℝ) * ∑ R ∈ range (b ^ m),
        (chainWeight b γ m x R - chainWeight b γ m y ((q_m + α_m * R) % b ^ m)) ^ 2 := by
  have hbpos : 0 < b := by omega
  have hbmpos : 0 < b ^ m := pow_pos hbpos m
  have hcopm : Nat.Coprime α_m (b ^ m) := hcop.pow_right m
  have hperm : ∑ R ∈ range (b ^ m), chainWeight b γ m y ((q_m + α_m * R) % b ^ m) ^ 2 = 1 := by
    have hbij : ∑ R ∈ range (b ^ m), chainWeight b γ m y ((q_m + α_m * R) % b ^ m) ^ 2 =
        ∑ S ∈ range (b ^ m), chainWeight b γ m y S ^ 2 := by
      have hinj : ∀ R₁ ∈ range (b ^ m), ∀ R₂ ∈ range (b ^ m),
          (q_m + α_m * R₁) % b ^ m = (q_m + α_m * R₂) % b ^ m → R₁ = R₂ := by
        intro R₁ hR₁ R₂ hR₂ h
        have h1 := mem_range.1 hR₁; have h2 := mem_range.1 hR₂
        have hm1 : q_m + α_m * R₁ ≡ q_m + α_m * R₂ [MOD b ^ m] := h
        have hm2 : α_m * R₁ ≡ α_m * R₂ [MOD b ^ m] := Nat.ModEq.add_left_cancel' q_m hm1
        have hm3 : R₁ ≡ R₂ [MOD b ^ m] := Nat.ModEq.cancel_left_of_coprime hcopm.symm hm2
        rw [Nat.ModEq, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hm3; exact hm3
      have hsurj : ∀ S ∈ range (b ^ m), ∃ R ∈ range (b ^ m), (q_m + α_m * R) % b ^ m = S := by
        have := Finset.surjOn_of_injOn_of_card_le
          (f := fun R => (q_m + α_m * R) % b ^ m) (s := range (b ^ m)) (t := range (b ^ m))
          (fun R _ => mem_range.2 (Nat.mod_lt _ hbmpos)) hinj le_rfl
        intro S hS; exact this hS
      refine Finset.sum_bij (fun R _ => (q_m + α_m * R) % b ^ m)
        (fun R _ => mem_range.2 (Nat.mod_lt _ hbmpos)) hinj
        (fun S hS => by rcases hsurj S hS with ⟨R, hR, hReq⟩; exact ⟨R, hR, hReq⟩)
        (fun _ _ => rfl)
    rw [hbij, sum_chainWeight_sq_eq_one b hb]
  have hx := sum_chainWeight_sq_eq_one b hb γ m x
  have hsq : ∑ R ∈ range (b ^ m),
      (chainWeight b γ m x R - chainWeight b γ m y ((q_m + α_m * R) % b ^ m)) ^ 2 =
      2 - 2 * overlapContractF b γ m α_m q_m x y := by
    have hexp : ∀ R : ℕ,
        (chainWeight b γ m x R - chainWeight b γ m y ((q_m + α_m * R) % b ^ m)) ^ 2 =
        chainWeight b γ m x R ^ 2 + chainWeight b γ m y ((q_m + α_m * R) % b ^ m) ^ 2 -
          2 * (chainWeight b γ m x R * chainWeight b γ m y ((q_m + α_m * R) % b ^ m)) := fun _ => by ring
    simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hx, hperm]; unfold overlapContractF; ring
  linarith

lemma overlapContractF_le_one (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (m α_m q_m : ℕ)
    (hcop : Nat.Coprime α_m b) (x y : ℝ) :
    overlapContractF b γ m α_m q_m x y ≤ 1 := by
  rw [overlapContractF_eq_one_sub_half_sq b hb γ m α_m q_m hcop x y]
  have hnn : 0 ≤ ∑ R ∈ range (b ^ m),
      (chainWeight b γ m x R - chainWeight b γ m y ((q_m + α_m * R) % b ^ m)) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith

/-- One-block contraction inequality: if `overlapContractF b γ m (α % b^m) q_m x y ≤ ρ`
for all `q_m < b^m` and `x, y ∈ [0, 1]`, then
`twoChannelOverlap b γ (L + m) α ≤ ρ * twoChannelOverlap b γ L α`. -/
lemma twoChannelOverlap_add_le_general (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (L m α : ℕ) (ρ : ℝ)
    (hbound : ∀ q_m ∈ range (b ^ m), ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      overlapContractF b γ m (α % b ^ m) q_m x y ≤ ρ) :
    twoChannelOverlap b γ (L + m) α ≤ ρ * twoChannelOverlap b γ L α := by
  have hbpos : 0 < b := by omega
  have hbLpos : 0 < b ^ L := pow_pos hbpos L
  have hbmpos : 0 < b ^ m := pow_pos hbpos m
  unfold twoChannelOverlap
  rw [pow_add, sum_range_mul_split (b ^ L) _ (b ^ m), Finset.mul_sum]
  refine Finset.sum_le_sum fun r hr => ?_
  have hr_lt := mem_range.1 hr
  set s := (α * r) % b ^ L
  set q := (α * r) / b ^ L
  have hs_lt : s < b ^ L := Nat.mod_lt _ hbLpos
  have hαr : α * r = s + q * b ^ L := by
    have hdm := Nat.div_add_mod (α * r) (b ^ L)
    change b ^ L * q + s = α * r at hdm
    rw [mul_comm] at hdm; linarith
  have hterm : ∀ R ∈ range (b ^ m),
      ‖fourierCoeff b γ (L + m) (r + R * b ^ L)‖ *
        ‖fourierCoeff b γ (L + m) ((α * (r + R * b ^ L)) % (b ^ L * b ^ m))‖ =
      (‖fourierCoeff b γ L r‖ * ‖fourierCoeff b γ L s‖) *
        (chainWeight b γ m ((r : ℝ) / ((b ^ L : ℕ) : ℝ)) R *
          chainWeight b γ m ((s : ℝ) / ((b ^ L : ℕ) : ℝ)) ((q % b ^ m + (α % b ^ m) * R) % b ^ m)) := by
    intro R _
    have h1 := norm_fourierCoeff_add_pow b hb γ L m r R
    rw [Nat.mod_eq_of_lt hr_lt] at h1
    have hmod_arg : (α * (r + R * b ^ L)) % (b ^ L * b ^ m) =
        s + ((q + α * R) % b ^ m) * b ^ L := by
      have hlin : α * (r + R * b ^ L) = s + (q + α * R) * b ^ L := by nlinarith
      rw [hlin]
      have hlt2 : s + ((q + α * R) % b ^ m) * b ^ L < b ^ L * b ^ m := by
        have hm := Nat.mod_lt (q + α * R) hbmpos
        calc s + ((q + α * R) % b ^ m) * b ^ L
            < b ^ L + ((q + α * R) % b ^ m) * b ^ L := Nat.add_lt_add_right hs_lt _
          _ = (((q + α * R) % b ^ m) + 1) * b ^ L := by ring
          _ ≤ b ^ m * b ^ L := Nat.mul_le_mul_right _ hm
          _ = b ^ L * b ^ m := mul_comm _ _
      have hdiv_eq : s + (q + α * R) * b ^ L =
          (s + ((q + α * R) % b ^ m) * b ^ L) + ((q + α * R) / b ^ m) * (b ^ L * b ^ m) := by
        have := Nat.div_add_mod (q + α * R) (b ^ m); nlinarith
      rw [hdiv_eq, add_comm, mul_comm ((q + α * R) / b ^ m), Nat.mul_add_mod,
        Nat.mod_eq_of_lt hlt2]
    have h2 : ‖fourierCoeff b γ (L + m) ((α * (r + R * b ^ L)) % (b ^ L * b ^ m))‖ =
        ‖fourierCoeff b γ L s‖ *
          chainWeight b γ m ((s : ℝ) / ((b ^ L : ℕ) : ℝ)) ((q % b ^ m + (α % b ^ m) * R) % b ^ m) := by
      rw [hmod_arg]
      have h2' := norm_fourierCoeff_add_pow b hb γ L m s ((q + α * R) % b ^ m)
      rw [Nat.mod_eq_of_lt hs_lt] at h2'
      rw [h2']
      have hqmod : (q + α * R) % b ^ m = (q % b ^ m + (α % b ^ m) * R) % b ^ m :=
        Nat.ModEq.add (Nat.mod_modEq q (b ^ m)).symm (Nat.ModEq.mul_right R (Nat.mod_modEq α (b ^ m)).symm)
      rw [hqmod]
    rw [h1, h2]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hrx : (r : ℝ) / ((b ^ L : ℕ) : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one (by positivity)).2 (by exact_mod_cast hr_lt.le)⟩
  have hsy : (s : ℝ) / ((b ^ L : ℕ) : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one (by positivity)).2 (by exact_mod_cast hs_lt.le)⟩
  have hle := hbound (q % b ^ m) (mem_range.2 (Nat.mod_lt q hbmpos)) _ hrx _ hsy
  have hnn : 0 ≤ ‖fourierCoeff b γ L r‖ * ‖fourierCoeff b γ L s‖ := by positivity
  calc (‖fourierCoeff b γ L r‖ * ‖fourierCoeff b γ L s‖) *
        overlapContractF b γ m (α % b ^ m) (q % b ^ m) ((r : ℝ) / ((b ^ L : ℕ) : ℝ))
          ((s : ℝ) / ((b ^ L : ℕ) : ℝ))
      ≤ (‖fourierCoeff b γ L r‖ * ‖fourierCoeff b γ L s‖) * ρ := mul_le_mul_of_nonneg_left hle hnn
    _ = ρ * (‖fourierCoeff b γ L r‖ * ‖fourierCoeff b γ L s‖) := mul_comm _ _

lemma twoChannelOverlap_zero (b : ℕ) (γ : ℝ) (α : ℕ) : twoChannelOverlap b γ 0 α = 1 := by
  unfold twoChannelOverlap; simp [fourierCoeff_zero]

lemma twoChannelOverlap_nonneg (b : ℕ) (γ : ℝ) (L α : ℕ) : 0 ≤ twoChannelOverlap b γ L α :=
  Finset.sum_nonneg fun _ _ => by positivity

lemma twoChannelOverlap_antitone (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (α : ℕ) (hcop : Nat.Coprime α b) :
    ∀ L : ℕ, twoChannelOverlap b γ (L + 1) α ≤ twoChannelOverlap b γ L α := by
  intro L
  have h1 := twoChannelOverlap_add_le_general b hb γ L 1 α 1 fun q _ x _ y _ =>
    overlapContractF_le_one b hb γ 1 (α % b ^ 1) q (by
      rw [pow_one]
      have : Nat.gcd (α % b) b = Nat.gcd α b := by rw [← Nat.gcd_rec, Nat.gcd_comm]
      exact Nat.coprime_iff_gcd_eq_one.2 (this.trans hcop.gcd_eq_one)) x y
  linarith

lemma twoChannelOverlap_le_of_le (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (α : ℕ) (hcop : Nat.Coprime α b)
    {L₁ L₂ : ℕ} (h : L₁ ≤ L₂) :
    twoChannelOverlap b γ L₂ α ≤ twoChannelOverlap b γ L₁ α := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact (twoChannelOverlap_antitone b hb γ α hcop _).trans ih

/-- Prime-power (`p`-adic) non-resonance arithmetic lemma:
if `b ≥ 2`, `V ≥ 1`, `∀ p prime, p ∣ b → ¬(p^(V * b.factorization p) ∣ d.natAbs)`,
and `¬(b^4 ∣ Δ.natAbs)`, then `¬((b^(V + 4) : ℤ) ∣ d * Δ)`. -/
lemma not_pow_dvd_mul_of_padic_nonres (b V : ℕ) (hb : 2 ≤ b) (d Δ : ℤ)
    (hd : ∀ p : ℕ, p.Prime → p ∣ b → ¬(p ^ (V * b.factorization p) ∣ d.natAbs))
    (hΔ : ¬(b ^ 4 ∣ Δ.natAbs)) :
    ¬(((b ^ (V + 4) : ℕ) : ℤ) ∣ d * Δ) := by
  intro hdvdZ
  have hdvd : b ^ (V + 4) ∣ d.natAbs * Δ.natAbs := by
    have h1 := Int.natAbs_dvd_natAbs.2 hdvdZ
    simpa only [Int.natAbs_natCast, Int.natAbs_mul] using h1
  have hΔ_ne : Δ.natAbs ≠ 0 := fun h0 => hΔ (by rw [h0]; exact dvd_zero _)
  have hd_ne : d.natAbs ≠ 0 := by
    intro h0
    rcases Nat.exists_prime_and_dvd (by omega : b ≠ 1) with ⟨p, hp, hpb⟩
    exact hd p hp hpb (by rw [h0]; exact dvd_zero _)
  have hb4_ne : b ^ 4 ≠ 0 := by positivity
  have hex_p : ∃ p : ℕ, Δ.natAbs.factorization p < (b ^ 4).factorization p := by
    by_contra hall
    push_neg at hall
    exact hΔ ((Nat.factorization_le_iff_dvd hb4_ne hΔ_ne).1 hall)
  rcases hex_p with ⟨p, hp_lt⟩
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hp_lt
  have hbp_pos : 0 < b.factorization p := by
    by_contra h0; have : b.factorization p = 0 := by omega
    rw [this, mul_zero] at hp_lt; omega
  have hp_mem : p ∈ b.primeFactors := Finsupp.mem_support_iff.2 hbp_pos.ne'
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have hp_dvd : p ∣ b := Nat.dvd_of_mem_primeFactors hp_mem
  have hbm_ne : b ^ (V + 4) ≠ 0 := by positivity
  have hmul_ne : d.natAbs * Δ.natAbs ≠ 0 := mul_ne_zero hd_ne hΔ_ne
  have hfac_le := (Nat.factorization_le_iff_dvd hbm_ne hmul_ne).2 hdvd p
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
      Nat.factorization_mul hd_ne hΔ_ne, Finsupp.add_apply] at hfac_le
  have hd_ge : V * b.factorization p ≤ d.natAbs.factorization p := by
    have : (V + 4) * b.factorization p = V * b.factorization p + 4 * b.factorization p := by ring
    omega
  exact hd p hp_prime hp_dvd ((Nat.pow_dvd_pow p hd_ge).trans (Nat.ordProj_dvd d.natAbs p))

/-- **Theorem I.4 (`overlapContractF_lt_one_general`)**:
Strict contraction `< 1` for EVERY base `b ≥ 2`, EVERY `(b - 1)γ ∉ ℤ`, EVERY `V ≥ 1`,
`m = V + 4`, EVERY `α_m` coprime to `b` satisfying `p`-adic non-resonance at depth `V`,
and EVERY `q_m : ℕ`, `x y : ℝ`. -/
theorem overlapContractF_lt_one_general (b : ℕ) (hb : 2 ≤ b) (γ : ℝ)
    (hγ : ∀ n : ℤ, ((b : ℝ) - 1) * γ ≠ (n : ℝ))
    (V : ℕ) (hV : 1 ≤ V) (α_m q_m : ℕ) (hcop : Nat.Coprime α_m b)
    (hnonres : ∀ p : ℕ, p.Prime → p ∣ b →
      ¬(p ^ (V * b.factorization p) ∣ Int.natAbs ((α_m : ℤ) - 1)) ∧
      ¬(p ^ (V * b.factorization p) ∣ Int.natAbs ((α_m : ℤ) + 1)))
    (x y : ℝ) :
    overlapContractF b γ (V + 4) α_m q_m x y < 1 := by
  set m := V + 4
  have hbpos : 0 < b := by omega
  have hbm1pos : 0 < b ^ (m - 1) := pow_pos hbpos (m - 1)
  have hm_eq : m - 1 + 1 = m := by dsimp only [m]; omega
  refine lt_of_le_of_ne (overlapContractF_le_one b hb γ m α_m q_m hcop x y) fun heq1 => ?_
  have hsum0 : ∑ R ∈ range (b ^ m),
      (chainWeight b γ m x R - chainWeight b γ m y ((q_m + α_m * R) % b ^ m)) ^ 2 = 0 := by
    have := overlapContractF_eq_one_sub_half_sq b hb γ m α_m q_m hcop x y
    linarith
  have hpt : ∀ R ∈ range (b ^ m),
      chainWeight b γ m x R = chainWeight b γ m y ((q_m + α_m * R) % b ^ m) := by
    intro R hR
    have hsq0 : (chainWeight b γ m x R - chainWeight b γ m y ((q_m + α_m * R) % b ^ m)) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 hsum0 R hR
    have hdiff0 : chainWeight b γ m x R - chainWeight b γ m y ((q_m + α_m * R) % b ^ m) = 0 :=
      sq_eq_zero_iff.1 hsq0
    linarith
  -- Step 1: Marginalize over the top digit `d < b` to get `(m - 1)`-level equality!
  have hpt_m1 : ∀ R₀ ∈ range (b ^ (m - 1)),
      chainWeight b γ (m - 1) x R₀ =
        chainWeight b γ (m - 1) y ((q_m + α_m * R₀) % b ^ (m - 1)) := by
    intro R₀ hR₀
    have hR₀_lt := mem_range.1 hR₀
    have hsq_eq : chainWeight b γ (m - 1) x R₀ ^ 2 =
        chainWeight b γ (m - 1) y ((q_m + α_m * R₀) % b ^ (m - 1)) ^ 2 := by
      have hlhs : ∑ d ∈ range b, chainWeight b γ m x (R₀ + d * b ^ (m - 1)) ^ 2 =
          chainWeight b γ (m - 1) x R₀ ^ 2 := by
        have hterm : ∀ d ∈ range b,
            chainWeight b γ m x (R₀ + d * b ^ (m - 1)) ^ 2 =
              chainWeight b γ (m - 1) x R₀ ^ 2 *
                phi b γ ((x + (R₀ : ℝ)) / ((b ^ m : ℕ) : ℝ) + (d : ℝ) / (b : ℝ)) ^ 2 := by
          intro d _
          have hsp := chainWeight_add_split b hb γ (m - 1) 1 x R₀ d
          rw [hm_eq] at hsp
          rw [hsp, mul_pow]
          refine congrArg (HMul.hMul _) (congrArg (· ^ 2) ?_)
          unfold chainWeight; rw [Finset.prod_range_one]
          refine congrArg (phi b γ) ?_
          have h1 : ((b ^ (m - 1) : ℕ) : ℝ) ≠ 0 := by positivity
          have h2 : (b : ℝ) ≠ 0 := by positivity
          have hpm : ((b ^ m : ℕ) : ℝ) = ((b ^ (m - 1) : ℕ) : ℝ) * (b : ℝ) := by
            conv_lhs => rw [← hm_eq]
            rw [pow_succ]; push_cast; rfl
          rw [pow_one, hpm]; push_cast; field_simp [h1, h2]
        rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_phi_sq_eq_one b hb, mul_one]
      have hrhs : ∑ d ∈ range b,
          chainWeight b γ m y ((q_m + α_m * (R₀ + d * b ^ (m - 1))) % b ^ m) ^ 2 =
          chainWeight b γ (m - 1) y ((q_m + α_m * R₀) % b ^ (m - 1)) ^ 2 := by
        set S₀ := (q_m + α_m * R₀) % b ^ (m - 1)
        set Q₀ := (q_m + α_m * R₀) / b ^ (m - 1)
        have hS₀_lt : S₀ < b ^ (m - 1) := Nat.mod_lt _ hbm1pos
        have hmod_d : ∀ d : ℕ,
            (q_m + α_m * (R₀ + d * b ^ (m - 1))) % b ^ m =
              S₀ + ((Q₀ + α_m * d) % b) * b ^ (m - 1) := by
          intro d
          have hlin : q_m + α_m * (R₀ + d * b ^ (m - 1)) =
              S₀ + (Q₀ + α_m * d) * b ^ (m - 1) := by
            have hdm := Nat.div_add_mod (q_m + α_m * R₀) (b ^ (m - 1))
            change b ^ (m - 1) * Q₀ + S₀ = q_m + α_m * R₀ at hdm
            nlinarith
          have hbm_split : b ^ m = b ^ (m - 1) * b := by
            conv_lhs => rw [← hm_eq]
            exact pow_succ b (m - 1)
          rw [hlin, hbm_split]
          have hlt2 : S₀ + ((Q₀ + α_m * d) % b) * b ^ (m - 1) < b ^ (m - 1) * b := by
            have hmd := Nat.mod_lt (Q₀ + α_m * d) hbpos
            calc S₀ + ((Q₀ + α_m * d) % b) * b ^ (m - 1)
                < b ^ (m - 1) + ((Q₀ + α_m * d) % b) * b ^ (m - 1) := Nat.add_lt_add_right hS₀_lt _
              _ = (((Q₀ + α_m * d) % b) + 1) * b ^ (m - 1) := by ring
              _ ≤ b * b ^ (m - 1) := Nat.mul_le_mul_right _ hmd
              _ = b ^ (m - 1) * b := mul_comm _ _
          have hdiv_eq : S₀ + (Q₀ + α_m * d) * b ^ (m - 1) =
              (S₀ + ((Q₀ + α_m * d) % b) * b ^ (m - 1)) +
                ((Q₀ + α_m * d) / b) * (b ^ (m - 1) * b) := by
            have := Nat.div_add_mod (Q₀ + α_m * d) b; nlinarith
          rw [hdiv_eq, add_comm _ (((Q₀ + α_m * d) / b) * (b ^ (m - 1) * b)),
            mul_comm ((Q₀ + α_m * d) / b), Nat.mul_add_mod, Nat.mod_eq_of_lt hlt2]
        simp_rw [hmod_d]
        have hinj : ∀ d₁ ∈ range b, ∀ d₂ ∈ range b,
            (Q₀ + α_m * d₁) % b = (Q₀ + α_m * d₂) % b → d₁ = d₂ := by
          intro d₁ hd₁ d₂ hd₂ h
          have h1 := mem_range.1 hd₁; have h2 := mem_range.1 hd₂
          have hm1 : Q₀ + α_m * d₁ ≡ Q₀ + α_m * d₂ [MOD b] := h
          have hm2 : α_m * d₁ ≡ α_m * d₂ [MOD b] := Nat.ModEq.add_left_cancel' Q₀ hm1
          have hm3 : d₁ ≡ d₂ [MOD b] := Nat.ModEq.cancel_left_of_coprime hcop.symm hm2
          rw [Nat.ModEq, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hm3; exact hm3
        have hsurj : ∀ s ∈ range b, ∃ d ∈ range b, (Q₀ + α_m * d) % b = s := by
          have := Finset.surjOn_of_injOn_of_card_le
            (f := fun d => (Q₀ + α_m * d) % b) (s := range b) (t := range b)
            (fun d _ => mem_range.2 (Nat.mod_lt _ hbpos)) hinj le_rfl
          intro s hs; exact this hs
        have hbij : ∑ d ∈ range b, chainWeight b γ m y (S₀ + ((Q₀ + α_m * d) % b) * b ^ (m - 1)) ^ 2 =
            ∑ s ∈ range b, chainWeight b γ m y (S₀ + s * b ^ (m - 1)) ^ 2 :=
          Finset.sum_bij (fun d _ => (Q₀ + α_m * d) % b)
            (fun d _ => mem_range.2 (Nat.mod_lt _ hbpos)) hinj
            (fun s hs => by rcases hsurj s hs with ⟨d, hd, hdeq⟩; exact ⟨d, hd, hdeq⟩)
            (fun _ _ => rfl)
        rw [hbij]
        have hterm : ∀ s ∈ range b,
            chainWeight b γ m y (S₀ + s * b ^ (m - 1)) ^ 2 =
              chainWeight b γ (m - 1) y S₀ ^ 2 *
                phi b γ ((y + (S₀ : ℝ)) / ((b ^ m : ℕ) : ℝ) + (s : ℝ) / (b : ℝ)) ^ 2 := by
          intro s _
          have hsp := chainWeight_add_split b hb γ (m - 1) 1 y S₀ s
          rw [hm_eq] at hsp
          rw [hsp, mul_pow]
          refine congrArg (HMul.hMul _) (congrArg (· ^ 2) ?_)
          unfold chainWeight; rw [Finset.prod_range_one]
          refine congrArg (phi b γ) ?_
          have h1 : ((b ^ (m - 1) : ℕ) : ℝ) ≠ 0 := by positivity
          have h2 : (b : ℝ) ≠ 0 := by positivity
          have hpm : ((b ^ m : ℕ) : ℝ) = ((b ^ (m - 1) : ℕ) : ℝ) * (b : ℝ) := by
            conv_lhs => rw [← hm_eq]
            rw [pow_succ]; push_cast; rfl
          rw [pow_one, hpm]; push_cast; field_simp [h1, h2]
        rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_phi_sq_eq_one b hb, mul_one]
      have heq_sums : ∑ d ∈ range b, chainWeight b γ m x (R₀ + d * b ^ (m - 1)) ^ 2 =
          ∑ d ∈ range b, chainWeight b γ m y ((q_m + α_m * (R₀ + d * b ^ (m - 1))) % b ^ m) ^ 2 := by
        refine Finset.sum_congr rfl fun d hd => ?_
        have hd_lt := mem_range.1 hd
        have hmem : R₀ + d * b ^ (m - 1) ∈ range (b ^ m) := by
          rw [mem_range, ← hm_eq, pow_succ]
          calc R₀ + d * b ^ (m - 1) < b ^ (m - 1) + d * b ^ (m - 1) := Nat.add_lt_add_right hR₀_lt _
            _ = (d + 1) * b ^ (m - 1) := by ring
            _ ≤ b * b ^ (m - 1) := Nat.mul_le_mul_right _ hd_lt
            _ = b ^ (m - 1) * b := mul_comm _ _
        rw [hpt _ hmem]
      linarith
    have hnn1 := chainWeight_nonneg b γ (m - 1) x R₀
    have hnn2 := chainWeight_nonneg b γ (m - 1) y ((q_m + α_m * R₀) % b ^ (m - 1))
    nlinarith
  -- Step 2: For any `R₀ < b^(m-1)` with `chainWeight (m - 1) x R₀ ≠ 0`, cancel to get top-digit `phi` equality!
  have hphi_eq : ∀ R₀ ∈ range (b ^ (m - 1)), chainWeight b γ (m - 1) x R₀ ≠ 0 →
      ∀ d ∈ range b,
        phi b γ ((x + (R₀ : ℝ)) / ((b ^ m : ℕ) : ℝ) + (d : ℝ) / (b : ℝ)) =
        phi b γ ((y + (q_m : ℝ) + (α_m : ℝ) * (R₀ : ℝ)) / ((b ^ m : ℕ) : ℝ) +
          ((α_m * d : ℕ) : ℝ) / (b : ℝ)) := by
    intro R₀ hR₀ hnz d hd
    have hR₀_lt := mem_range.1 hR₀; have hd_lt := mem_range.1 hd
    have hmem : R₀ + d * b ^ (m - 1) ∈ range (b ^ m) := by
      rw [mem_range, ← hm_eq, pow_succ]
      calc R₀ + d * b ^ (m - 1) < b ^ (m - 1) + d * b ^ (m - 1) := Nat.add_lt_add_right hR₀_lt _
        _ = (d + 1) * b ^ (m - 1) := by ring
        _ ≤ b * b ^ (m - 1) := Nat.mul_le_mul_right _ hd_lt
        _ = b ^ (m - 1) * b := mul_comm _ _
    have htop := hpt (R₀ + d * b ^ (m - 1)) hmem
    have hlhs : chainWeight b γ m x (R₀ + d * b ^ (m - 1)) =
        chainWeight b γ (m - 1) x R₀ *
          phi b γ ((x + (R₀ : ℝ)) / ((b ^ m : ℕ) : ℝ) + (d : ℝ) / (b : ℝ)) := by
      have hsp := chainWeight_add_split b hb γ (m - 1) 1 x R₀ d
      rw [hm_eq] at hsp; rw [hsp]
      refine congrArg (HMul.hMul _) ?_
      unfold chainWeight; rw [Finset.prod_range_one]
      refine congrArg (phi b γ) ?_
      have h1 : ((b ^ (m - 1) : ℕ) : ℝ) ≠ 0 := by positivity
      have h2 : (b : ℝ) ≠ 0 := by positivity
      have hpm : ((b ^ m : ℕ) : ℝ) = ((b ^ (m - 1) : ℕ) : ℝ) * (b : ℝ) := by
        conv_lhs => rw [← hm_eq]
        rw [pow_succ]; push_cast; rfl
      rw [pow_one, hpm]; push_cast; field_simp [h1, h2]
    have hrhs : chainWeight b γ m y ((q_m + α_m * (R₀ + d * b ^ (m - 1))) % b ^ m) =
        chainWeight b γ (m - 1) y ((q_m + α_m * R₀) % b ^ (m - 1)) *
          phi b γ ((y + (q_m : ℝ) + (α_m : ℝ) * (R₀ : ℝ)) / ((b ^ m : ℕ) : ℝ) +
            ((α_m * d : ℕ) : ℝ) / (b : ℝ)) := by
      set N := q_m + α_m * (R₀ + d * b ^ (m - 1))
      have hdivN : N = N % b ^ m + (N / b ^ m) * b ^ m := by
        have := Nat.div_add_mod N (b ^ m); rw [mul_comm] at this; linarith
      have hcw_mod : chainWeight b γ m y (N % b ^ m) = chainWeight b γ m y N := by
        conv_rhs => rw [hdivN]
        exact (chainWeight_mod b hb γ m y (N % b ^ m) (N / b ^ m)).symm
      have hadd := chainWeight_add b γ (m - 1) 1 y N
      rw [hm_eq] at hadd
      rw [hcw_mod, hadd]
      have hcw_m1 : chainWeight b γ (m - 1) y N =
          chainWeight b γ (m - 1) y ((q_m + α_m * R₀) % b ^ (m - 1)) := by
        have hN_split : N = (q_m + α_m * R₀) % b ^ (m - 1) +
            ((q_m + α_m * R₀) / b ^ (m - 1) + α_m * d) * b ^ (m - 1) := by
          have := Nat.div_add_mod (q_m + α_m * R₀) (b ^ (m - 1))
          dsimp only [N]; nlinarith
        rw [hN_split]; exact chainWeight_mod b hb γ (m - 1) y _ _
      rw [hcw_m1]
      refine congrArg (HMul.hMul _) ?_
      unfold chainWeight; rw [Finset.prod_range_one]
      refine congrArg (phi b γ) ?_
      have h1 : ((b ^ (m - 1) : ℕ) : ℝ) ≠ 0 := by positivity
      have h2 : (b : ℝ) ≠ 0 := by positivity
      have hpm : ((b ^ m : ℕ) : ℝ) = ((b ^ (m - 1) : ℕ) : ℝ) * (b : ℝ) := by
        conv_lhs => rw [← hm_eq]
        rw [pow_succ]; push_cast; rfl
      dsimp only [N]; rw [pow_one, hpm]; push_cast; field_simp [h1, h2]; ring
    rw [hlhs, hrhs, ← hpt_m1 R₀ hR₀] at htop
    exact mul_left_cancel₀ hnz htop
  -- Step 3: Lift 4 distinct `r₁, r₂, r₃, r₄ < b^4` to 4 `R₁, R₂, R₃, R₄ < b^(m-1)` with `R_i % b^4 = r_i`!
  rcases exists_four_nonzero_general b hb γ hγ x with
    ⟨r₁, hr₁, r₂, hr₂, r₃, hr₃, r₄, hr₄, h12, h13, h14, h23, h24, h34, hw1, hw2, hw3, hw4⟩
  have hext : ∀ r ∈ range (b ^ 4), chainWeight b γ 4 x r ≠ 0 →
      ∃ R ∈ range (b ^ (m - 1)), R % b ^ 4 = r ∧ chainWeight b γ (m - 1) x R ≠ 0 := by
    intro r hr hwr
    have hr_lt := mem_range.1 hr
    have hsplit_len : 4 + (V - 1) = m - 1 := by dsimp only [m]; omega
    have hsum1 := sum_chainWeight_sq_eq_one b hb γ (V - 1) ((x + (r : ℝ)) / ((b ^ 4 : ℕ) : ℝ))
    have hex_t : ∃ t ∈ range (b ^ (V - 1)),
        chainWeight b γ (V - 1) ((x + (r : ℝ)) / ((b ^ 4 : ℕ) : ℝ)) t ≠ 0 := by
      by_contra hall; push_neg at hall
      have h0 : ∑ t ∈ range (b ^ (V - 1)),
          chainWeight b γ (V - 1) ((x + (r : ℝ)) / ((b ^ 4 : ℕ) : ℝ)) t ^ 2 = 0 :=
        Finset.sum_eq_zero fun t ht => by rw [hall t ht]; ring
      linarith
    rcases hex_t with ⟨t, ht, hwt⟩
    have ht_lt := mem_range.1 ht
    refine ⟨r + t * b ^ 4, ?_, ?_, ?_⟩
    · rw [mem_range, ← hsplit_len, pow_add]
      calc r + t * b ^ 4 < b ^ 4 + t * b ^ 4 := Nat.add_lt_add_right hr_lt _
        _ = (t + 1) * b ^ 4 := by ring
        _ ≤ b ^ (V - 1) * b ^ 4 := Nat.mul_le_mul_right _ ht_lt
        _ = b ^ 4 * b ^ (V - 1) := mul_comm _ _
    · rw [add_comm, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr_lt]
    · rw [← hsplit_len, chainWeight_add_split b hb γ 4 (V - 1) x r t]
      exact mul_ne_zero hwr (by simpa only [Nat.cast_pow] using hwt)
  rcases hext r₁ hr₁ hw1 with ⟨R₁, hR₁, hmR₁, hwR₁⟩
  rcases hext r₂ hr₂ hw2 with ⟨R₂, hR₂, hmR₂, hwR₂⟩
  rcases hext r₃ hr₃ hw3 with ⟨R₃, hR₃, hmR₃, hwR₃⟩
  rcases hext r₄ hr₄ hw4 with ⟨R₄, hR₄, hmR₄, hwR₄⟩
  have hnot_b4 : ∀ a c : ℕ, a % b ^ 4 ≠ c % b ^ 4 → ¬(b ^ 4 ∣ Int.natAbs ((a : ℤ) - (c : ℤ))) := by
    intro a c hne hdvd
    have hdvdZ : ((b ^ 4 : ℕ) : ℤ) ∣ (a : ℤ) - (c : ℤ) := Int.natCast_dvd.2 hdvd
    have hmodZ : (a : ℤ) ≡ (c : ℤ) [ZMOD ((b ^ 4 : ℕ) : ℤ)] :=
      Int.modEq_iff_dvd.2 (dvd_sub_comm.1 hdvdZ)
    have hmodN : a ≡ c [MOD b ^ 4] := by exact_mod_cast hmodZ
    exact hne hmodN
  set u : ℕ → ℝ := fun R => (x + (R : ℝ)) / ((b ^ m : ℕ) : ℝ)
  set v : ℕ → ℝ := fun R => (y + (q_m : ℝ) + (α_m : ℝ) * (R : ℝ)) / ((b ^ m : ℕ) : ℝ)
  have hcontra_same_minus : ∀ a c : ℕ, a % b ^ 4 ≠ c % b ^ 4 →
      (∃ n : ℤ, u a - v a = (n : ℝ)) → (∃ n : ℤ, u c - v c = (n : ℝ)) → False := by
    rintro a c hne ⟨n₁, hn₁⟩ ⟨n₂, hn₂⟩
    have hbmR : ((b ^ m : ℕ) : ℝ) ≠ 0 := by positivity
    have hdiff : ((1 - (α_m : ℝ)) * ((a : ℝ) - (c : ℝ))) / ((b ^ m : ℕ) : ℝ) = ((n₁ - n₂ : ℤ) : ℝ) := by
      have hsub : (u a - v a) - (u c - v c) = ((n₁ - n₂ : ℤ) : ℝ) := by push_cast; linarith
      rw [← hsub]; dsimp only [u, v]; field_simp [hbmR]; ring
    have hmulZ : ((α_m : ℤ) - 1) * ((a : ℤ) - (c : ℤ)) = ((b ^ m : ℕ) : ℤ) * (n₂ - n₁) := by
      have hR : (((α_m : ℤ) - 1) * ((a : ℤ) - (c : ℤ)) : ℝ) = (((b ^ m : ℕ) : ℤ) * (n₂ - n₁) : ℝ) := by
        field_simp [hbmR] at hdiff; push_cast at hdiff ⊢; linarith
      exact_mod_cast hR
    exact not_pow_dvd_mul_of_padic_nonres b V hb ((α_m : ℤ) - 1) ((a : ℤ) - (c : ℤ))
      (fun p hp hpb => (hnonres p hp hpb).1) (hnot_b4 a c hne) ⟨n₂ - n₁, hmulZ⟩
  have hcontra_same_plus : ∀ a c : ℕ, a % b ^ 4 ≠ c % b ^ 4 →
      (∃ n : ℤ, u a + v a - 2 * γ = (n : ℝ)) → (∃ n : ℤ, u c + v c - 2 * γ = (n : ℝ)) → False := by
    rintro a c hne ⟨n₁, hn₁⟩ ⟨n₂, hn₂⟩
    have hbmR : ((b ^ m : ℕ) : ℝ) ≠ 0 := by positivity
    have hdiff : ((1 + (α_m : ℝ)) * ((a : ℝ) - (c : ℝ))) / ((b ^ m : ℕ) : ℝ) = ((n₁ - n₂ : ℤ) : ℝ) := by
      have hsub : (u a + v a - 2 * γ) - (u c + v c - 2 * γ) = ((n₁ - n₂ : ℤ) : ℝ) := by push_cast; linarith
      rw [← hsub]; dsimp only [u, v]; field_simp [hbmR]; ring
    have hmulZ : ((α_m : ℤ) + 1) * ((a : ℤ) - (c : ℤ)) = ((b ^ m : ℕ) : ℤ) * (n₁ - n₂) := by
      have hR : (((α_m : ℤ) + 1) * ((a : ℤ) - (c : ℤ)) : ℝ) = (((b ^ m : ℕ) : ℤ) * (n₁ - n₂) : ℝ) := by
        field_simp [hbmR] at hdiff; push_cast at hdiff ⊢; linarith
      exact_mod_cast hR
    exact not_pow_dvd_mul_of_padic_nonres b V hb ((α_m : ℤ) + 1) ((a : ℤ) - (c : ℤ))
      (fun p hp hpb => (hnonres p hp hpb).2) (hnot_b4 a c hne) ⟨n₁ - n₂, hmulZ⟩
  have hlock : ∀ R₀ ∈ range (b ^ (m - 1)), chainWeight b γ (m - 1) x R₀ ≠ 0 →
      (∀ n : ℤ, (b : ℝ) * (γ - u R₀) ≠ (n : ℝ)) →
      (∃ n : ℤ, u R₀ - v R₀ = (n : ℝ)) ∨ (∃ n : ℤ, u R₀ + v R₀ - 2 * γ = (n : ℝ)) := by
    intro R₀ hR₀ hnz hnd
    by_cases hb2 : b = 2
    · subst hb2
      have h0 := hphi_eq R₀ hR₀ hnz 0 (mem_range.2 (by omega))
      simp only [Nat.cast_zero, mul_zero, zero_div, add_zero] at h0
      exact phi_two_eq_forces_phase γ (u R₀) (v R₀) h0
    · have hb3 : 3 ≤ b := by omega
      have hres := phi_eq_all_digits_forces_phase b hb3 γ (u R₀) (v R₀) α_m hcop hnd
        (hphi_eq R₀ hR₀ hnz)
      rcases hres with ⟨_, h⟩ | ⟨_, h⟩
      · left; exact h
      · right; exact h
  have hat_most_one_deg : ∀ a c : ℕ, a % b ^ 4 ≠ c % b ^ 4 →
      (∃ n : ℤ, (b : ℝ) * (γ - u a) = (n : ℝ)) → (∃ n : ℤ, (b : ℝ) * (γ - u c) = (n : ℝ)) → False := by
    rintro a c hne ⟨n₁, hn₁⟩ ⟨n₂, hn₂⟩
    have hbR : (b : ℝ) ≠ 0 := by positivity
    have hbm1R : ((b ^ (m - 1) : ℕ) : ℝ) ≠ 0 := by positivity
    have hpow : ((b ^ m : ℕ) : ℝ) = (b : ℝ) * ((b ^ (m - 1) : ℕ) : ℝ) := by
      rw [← hm_eq, pow_succ']; push_cast; rfl
    have hdiff : ((c : ℝ) - (a : ℝ)) / ((b ^ (m - 1) : ℕ) : ℝ) = ((n₁ - n₂ : ℤ) : ℝ) := by
      have hsub : (b : ℝ) * (γ - u a) - (b : ℝ) * (γ - u c) = ((n₁ - n₂ : ℤ) : ℝ) := by push_cast; linarith
      rw [← hsub]; dsimp only [u]; rw [hpow]; field_simp [hbR, hbm1R]; ring
    have hmulZ : (c : ℤ) - (a : ℤ) = ((b ^ (m - 1) : ℕ) : ℤ) * (n₁ - n₂) := by
      have hR : ((c : ℤ) - (a : ℤ) : ℝ) = (((b ^ (m - 1) : ℕ) : ℤ) * (n₁ - n₂) : ℝ) := by
        field_simp [hbm1R] at hdiff; push_cast at hdiff ⊢; linarith
      exact_mod_cast hR
    have hdvd_m1 : b ^ (m - 1) ∣ Int.natAbs ((a : ℤ) - (c : ℤ)) := by
      have h1 : ((b ^ (m - 1) : ℕ) : ℤ) ∣ (a : ℤ) - (c : ℤ) := ⟨n₂ - n₁, by linarith⟩
      simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.2 h1
    have h4le : 4 ≤ m - 1 := by dsimp only [m]; omega
    exact hnot_b4 a c hne ((Nat.pow_dvd_pow b h4le).trans hdvd_m1)
  have hpigeon : ∀ a c e : ℕ,
      a % b ^ 4 ≠ c % b ^ 4 → a % b ^ 4 ≠ e % b ^ 4 → c % b ^ 4 ≠ e % b ^ 4 →
      ((∃ n : ℤ, u a - v a = (n : ℝ)) ∨ (∃ n : ℤ, u a + v a - 2 * γ = (n : ℝ))) →
      ((∃ n : ℤ, u c - v c = (n : ℝ)) ∨ (∃ n : ℤ, u c + v c - 2 * γ = (n : ℝ))) →
      ((∃ n : ℤ, u e - v e = (n : ℝ)) ∨ (∃ n : ℤ, u e + v e - 2 * γ = (n : ℝ))) → False := by
    rintro a c e hac hae hce (ha | ha) (hc | hc) (he | he)
    · exact hcontra_same_minus a c hac ha hc
    · exact hcontra_same_minus a c hac ha hc
    · exact hcontra_same_minus a e hae ha he
    · exact hcontra_same_plus c e hce hc he
    · exact hcontra_same_minus c e hce hc he
    · exact hcontra_same_plus a e hae ha he
    · exact hcontra_same_plus a c hac ha hc
    · exact hcontra_same_plus a c hac ha hc
  by_cases hd1 : ∃ n : ℤ, (b : ℝ) * (γ - u R₁) = (n : ℝ)
  · have hnd2 : ∀ n : ℤ, (b : ℝ) * (γ - u R₂) ≠ (n : ℝ) := fun n hn =>
      hat_most_one_deg R₁ R₂ (by rw [hmR₁, hmR₂]; exact h12) hd1 ⟨n, hn⟩
    have hnd3 : ∀ n : ℤ, (b : ℝ) * (γ - u R₃) ≠ (n : ℝ) := fun n hn =>
      hat_most_one_deg R₁ R₃ (by rw [hmR₁, hmR₃]; exact h13) hd1 ⟨n, hn⟩
    have hnd4 : ∀ n : ℤ, (b : ℝ) * (γ - u R₄) ≠ (n : ℝ) := fun n hn =>
      hat_most_one_deg R₁ R₄ (by rw [hmR₁, hmR₄]; exact h14) hd1 ⟨n, hn⟩
    exact hpigeon R₂ R₃ R₄
      (by rw [hmR₂, hmR₃]; exact h23) (by rw [hmR₂, hmR₄]; exact h24) (by rw [hmR₃, hmR₄]; exact h34)
      (hlock R₂ hR₂ hwR₂ hnd2) (hlock R₃ hR₃ hwR₃ hnd3) (hlock R₄ hR₄ hwR₄ hnd4)
  · have hnd1 : ∀ n : ℤ, (b : ℝ) * (γ - u R₁) ≠ (n : ℝ) := fun n hn => hd1 ⟨n, hn⟩
    by_cases hd2 : ∃ n : ℤ, (b : ℝ) * (γ - u R₂) = (n : ℝ)
    · have hnd3 : ∀ n : ℤ, (b : ℝ) * (γ - u R₃) ≠ (n : ℝ) := fun n hn =>
        hat_most_one_deg R₂ R₃ (by rw [hmR₂, hmR₃]; exact h23) hd2 ⟨n, hn⟩
      have hnd4 : ∀ n : ℤ, (b : ℝ) * (γ - u R₄) ≠ (n : ℝ) := fun n hn =>
        hat_most_one_deg R₂ R₄ (by rw [hmR₂, hmR₄]; exact h24) hd2 ⟨n, hn⟩
      exact hpigeon R₁ R₃ R₄
        (by rw [hmR₁, hmR₃]; exact h13) (by rw [hmR₁, hmR₄]; exact h14) (by rw [hmR₃, hmR₄]; exact h34)
        (hlock R₁ hR₁ hwR₁ hnd1) (hlock R₃ hR₃ hwR₃ hnd3) (hlock R₄ hR₄ hwR₄ hnd4)
    · have hnd2 : ∀ n : ℤ, (b : ℝ) * (γ - u R₂) ≠ (n : ℝ) := fun n hn => hd2 ⟨n, hn⟩
      by_cases hd3 : ∃ n : ℤ, (b : ℝ) * (γ - u R₃) = (n : ℝ)
      · have hnd4 : ∀ n : ℤ, (b : ℝ) * (γ - u R₄) ≠ (n : ℝ) := fun n hn =>
          hat_most_one_deg R₃ R₄ (by rw [hmR₃, hmR₄]; exact h34) hd3 ⟨n, hn⟩
        exact hpigeon R₁ R₂ R₄
          (by rw [hmR₁, hmR₂]; exact h12) (by rw [hmR₁, hmR₄]; exact h14) (by rw [hmR₂, hmR₄]; exact h24)
          (hlock R₁ hR₁ hwR₁ hnd1) (hlock R₂ hR₂ hwR₂ hnd2) (hlock R₄ hR₄ hwR₄ hnd4)
      · have hnd3 : ∀ n : ℤ, (b : ℝ) * (γ - u R₃) ≠ (n : ℝ) := fun n hn => hd3 ⟨n, hn⟩
        exact hpigeon R₁ R₂ R₃
          (by rw [hmR₁, hmR₂]; exact h12) (by rw [hmR₁, hmR₃]; exact h13) (by rw [hmR₂, hmR₃]; exact h23)
          (hlock R₁ hR₁ hwR₁ hnd1) (hlock R₂ hR₂ hwR₂ hnd2) (hlock R₃ hR₃ hwR₃ hnd3)

/-- **MAIN R2 THEOREM (`two_channel_overlap_decay_uniform`)**:
General-base `b ≥ 2` UNIFORM exponential decay of the two-channel Fourier overlap!
For EVERY `b ≥ 2`, EVERY `γ` with `(b - 1) * γ ∉ ℤ` (sharp!), and EVERY `V ≥ 1`,
there exist `C > 0` and `c > 0` depending ONLY on `(b, γ, V)` (COMPLETELY INDEPENDENT OF `α` and `L`)
such that for EVERY `α` coprime to `b` satisfying `p`-adic non-resonance at depth `V`:
`∀ p, p.Prime → p ∣ b → ¬(p ^ (V * b.factorization p) ∣ Int.natAbs ((α : ℤ) - 1)) ∧ ¬(p ^ (V * b.factorization p) ∣ Int.natAbs ((α : ℤ) + 1))`,
and EVERY `L : ℕ`,
`twoChannelOverlap b γ L α ≤ C * ((b ^ L : ℕ) : ℝ) ^ (-c)`. -/
theorem two_channel_overlap_decay_uniform (b : ℕ) (hb : 2 ≤ b) (γ : ℝ)
    (hγ : ∀ n : ℤ, ((b : ℝ) - 1) * γ ≠ (n : ℝ)) (V : ℕ) (hV : 1 ≤ V) :
    ∃ C > (0 : ℝ), ∃ c > (0 : ℝ), ∀ α : ℕ, Nat.Coprime α b →
      (∀ p : ℕ, p.Prime → p ∣ b →
        ¬(p ^ (V * b.factorization p) ∣ Int.natAbs ((α : ℤ) - 1)) ∧
        ¬(p ^ (V * b.factorization p) ∣ Int.natAbs ((α : ℤ) + 1))) →
      ∀ L : ℕ, twoChannelOverlap b γ L α ≤ C * ((b ^ L : ℕ) : ℝ) ^ (-c) := by
  set m := V + 4
  have hm_pos : 0 < m := by dsimp only [m]; omega
  have hbpos : 0 < b := by omega
  have hbm_pos : 0 < b ^ m := pow_pos hbpos m
  set K : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
  have hK_compact : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hK_nonempty : K.Nonempty := ⟨(0, 0), ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩⟩
  let valid : ℕ × ℕ → Prop := fun p =>
    Nat.Coprime p.1 b ∧
    ∀ q : ℕ, q.Prime → q ∣ b →
      ¬(q ^ (V * b.factorization q) ∣ Int.natAbs ((p.1 : ℤ) - 1)) ∧
      ¬(q ^ (V * b.factorization q) ∣ Int.natAbs ((p.1 : ℤ) + 1))
  have hex_max : ∀ p : ℕ × ℕ, valid p →
      ∃ M < (1 : ℝ), ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
        overlapContractF b γ m p.1 p.2 x y ≤ M := by
    intro p hp
    rcases hK_compact.exists_isMaxOn hK_nonempty
      (continuous_overlapContractF b γ m p.1 p.2).continuousOn with ⟨⟨x₀, y₀⟩, _, hmax⟩
    refine ⟨overlapContractF b γ m p.1 p.2 x₀ y₀,
      overlapContractF_lt_one_general b hb γ hγ V hV p.1 p.2 hp.1 hp.2 x₀ y₀, ?_⟩
    intro x hx y hy
    exact isMaxOn_iff.1 hmax (x, y) (Set.mk_mem_prod hx hy)
  classical
  set S : Finset (ℕ × ℕ) := (range (b ^ m) ×ˢ range (b ^ m)).filter valid
  have hex_ρ : ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧
      ∀ p ∈ S, ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
        overlapContractF b γ m p.1 p.2 x y ≤ ρ := by
    have hfin : ∀ T : Finset (ℕ × ℕ), (∀ p ∈ T, valid p) →
        ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧
          ∀ p ∈ T, ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
            overlapContractF b γ m p.1 p.2 x y ≤ ρ := by
      intro T
      induction T using Finset.induction_on with
      | empty =>
        intro _
        exact ⟨1 / 2, by norm_num, by norm_num, fun p hp => by simp at hp⟩
      | @insert a T ha ih =>
        intro hval
        rcases ih (fun p hp => hval p (mem_insert_of_mem hp)) with ⟨ρ₁, hρ₁0, hρ₁1, hbd₁⟩
        rcases hex_max a (hval a (mem_insert_self a T)) with ⟨M, hM1, hbdM⟩
        refine ⟨max ρ₁ M, lt_of_lt_of_le hρ₁0 (le_max_left _ _), max_lt hρ₁1 hM1, ?_⟩
        intro p hp x hx y hy
        rcases mem_insert.1 hp with rfl | hpT
        · exact (hbdM x hx y hy).trans (le_max_right _ _)
        · exact (hbd₁ p hpT x hx y hy).trans (le_max_left _ _)
    exact hfin S (fun p hp => (mem_filter.1 hp).2)
  rcases hex_ρ with ⟨ρ, hρ0, hρ1, hρ_bd⟩
  have hlog_b : 0 < Real.log (b : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < b))
  have hlog_ρ : Real.log ρ < 0 := Real.log_neg hρ0 hρ1
  set c : ℝ := -Real.log ρ / ((m : ℝ) * Real.log (b : ℝ))
  have hc_pos : 0 < c := div_pos (neg_pos.2 hlog_ρ) (mul_pos (by positivity) hlog_b)
  refine ⟨ρ⁻¹, inv_pos.2 hρ0, c, hc_pos, ?_⟩
  intro α hcop hnonres L
  have hαm_cop : Nat.Coprime (α % b ^ m) b := by
    have hcop_m : Nat.Coprime (α % b ^ m) (b ^ m) := by
      have hgcd : Nat.gcd (α % b ^ m) (b ^ m) = Nat.gcd α (b ^ m) := by
        rw [← Nat.gcd_rec, Nat.gcd_comm]
      exact Nat.coprime_iff_gcd_eq_one.2 (hgcd.trans (hcop.pow_right m).gcd_eq_one)
    exact hcop_m.coprime_dvd_right (dvd_pow_self b hm_pos.ne')
  have hαm_nonres : ∀ q : ℕ, q.Prime → q ∣ b →
      ¬(q ^ (V * b.factorization q) ∣ Int.natAbs (((α % b ^ m : ℕ) : ℤ) - 1)) ∧
      ¬(q ^ (V * b.factorization q) ∣ Int.natAbs (((α % b ^ m : ℕ) : ℤ) + 1)) := by
    intro q hq hqb
    have hq_dvd_bm : q ^ (V * b.factorization q) ∣ b ^ m := by
      have h1 : q ^ (V * b.factorization q) ∣ b ^ V := by
        rw [pow_mul']; exact pow_dvd_pow_of_dvd (Nat.ordProj_dvd b q) V
      exact h1.trans (Nat.pow_dvd_pow b (by dsimp only [m]; omega))
    have hdiv_α : (α : ℤ) = ((α % b ^ m : ℕ) : ℤ) + ((α / b ^ m : ℕ) : ℤ) * ((b ^ m : ℕ) : ℤ) := by
      have hdm := Nat.div_add_mod α (b ^ m)
      have hZ : ((b ^ m * (α / b ^ m) + α % b ^ m : ℕ) : ℤ) = (α : ℤ) := by exact_mod_cast hdm
      rw [Nat.cast_add, Nat.cast_mul] at hZ; linarith
    have hqZ : ((q ^ (V * b.factorization q) : ℕ) : ℤ) ∣ ((b ^ m : ℕ) : ℤ) := by
      exact_mod_cast hq_dvd_bm
    constructor
    · intro hdvd
      have hdvdZ : ((q ^ (V * b.factorization q) : ℕ) : ℤ) ∣ (((α % b ^ m : ℕ) : ℤ) - 1) :=
        Int.natCast_dvd.2 hdvd
      have hdvd_α : ((q ^ (V * b.factorization q) : ℕ) : ℤ) ∣ ((α : ℤ) - 1) := by
        rw [show (α : ℤ) - 1 = (((α % b ^ m : ℕ) : ℤ) - 1) +
            ((α / b ^ m : ℕ) : ℤ) * ((b ^ m : ℕ) : ℤ) by linarith]
        exact dvd_add hdvdZ (dvd_mul_of_dvd_right hqZ _)
      exact (hnonres q hq hqb).1 (by simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.2 hdvd_α)
    · intro hdvd
      have hdvdZ : ((q ^ (V * b.factorization q) : ℕ) : ℤ) ∣ (((α % b ^ m : ℕ) : ℤ) + 1) :=
        Int.natCast_dvd.2 hdvd
      have hdvd_α : ((q ^ (V * b.factorization q) : ℕ) : ℤ) ∣ ((α : ℤ) + 1) := by
        rw [show (α : ℤ) + 1 = (((α % b ^ m : ℕ) : ℤ) + 1) +
            ((α / b ^ m : ℕ) : ℤ) * ((b ^ m : ℕ) : ℤ) by linarith]
        exact dvd_add hdvdZ (dvd_mul_of_dvd_right hqZ _)
      exact (hnonres q hq hqb).2 (by simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.2 hdvd_α)
  have hstep : ∀ k : ℕ, twoChannelOverlap b γ (k + m) α ≤ ρ * twoChannelOverlap b γ k α := by
    intro k
    refine twoChannelOverlap_add_le_general b hb γ k m α ρ fun q_m hqm x hx y hy => ?_
    have hmemS : (α % b ^ m, q_m) ∈ S := by
      rw [mem_filter]
      exact ⟨Finset.mk_mem_product (mem_range.2 (Nat.mod_lt α hbm_pos)) hqm, ⟨hαm_cop, hαm_nonres⟩⟩
    exact hρ_bd (α % b ^ m, q_m) hmemS x hx y hy
  have hpow_bd : ∀ n : ℕ, twoChannelOverlap b γ (n * m) α ≤ ρ ^ n := by
    intro n; induction n with
    | zero => simp [twoChannelOverlap_zero]
    | succ n ih =>
      rw [Nat.succ_mul, pow_succ']
      exact (hstep (n * m)).trans (mul_le_mul_of_nonneg_left ih hρ0.le)
  have hle_div : twoChannelOverlap b γ L α ≤ ρ ^ (L / m) :=
    (twoChannelOverlap_le_of_le b hb γ α hcop (Nat.div_mul_le_self L m)).trans (hpow_bd (L / m))
  have hdiv_ge : ((L : ℝ) / (m : ℝ)) - 1 ≤ ((L / m : ℕ) : ℝ) := by
    have h1 : L < (L / m + 1) * m := by
      have := Nat.div_add_mod L m; have := Nat.mod_lt L hm_pos; nlinarith
    have h1R : (L : ℝ) < (((L / m : ℕ) : ℝ) + 1) * (m : ℝ) := by exact_mod_cast h1
    have hmR : (0 : ℝ) < (m : ℝ) := by positivity
    rw [sub_le_iff_le_add, div_le_iff₀ hmR]; linarith
  have hrpow : ρ ^ (L / m) ≤ ρ⁻¹ * ((b ^ L : ℕ) : ℝ) ^ (-c) := by
    have h1 : ρ ^ (L / m) = Real.exp (((L / m : ℕ) : ℝ) * Real.log ρ) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hρ0, mul_comm]
    have h2 : ρ⁻¹ * ((b ^ L : ℕ) : ℝ) ^ (-c) =
        Real.exp (((L : ℝ) / (m : ℝ) - 1) * Real.log ρ) := by
      have hbL_pos : (0 : ℝ) < ((b ^ L : ℕ) : ℝ) := by positivity
      rw [Real.rpow_def_of_pos hbL_pos, show ρ⁻¹ = Real.exp (-Real.log ρ) by
        rw [Real.exp_neg, Real.exp_log hρ0], ← Real.exp_add]
      congr 1
      rw [Nat.cast_pow, Real.log_pow]
      dsimp only [c]
      have hmR : (m : ℝ) ≠ 0 := by positivity
      field_simp [hlog_b.ne', hmR]; ring
    rw [h1, h2]
    exact Real.exp_le_exp.2 (by nlinarith)
  exact hle_div.trans hrpow

/-- **Corollary I.5 (`two_channel_overlap_decay_general`)**:
Unconditional exponential decay of `twoChannelOverlap b γ L α` for EVERY base `b ≥ 2`,
EVERY `(b - 1) * γ ∉ ℤ`, and EVERY `α ≥ 2` coprime to `b`! -/
theorem two_channel_overlap_decay_general (b : ℕ) (hb : 2 ≤ b) (γ : ℝ)
    (hγ : ∀ n : ℤ, ((b : ℝ) - 1) * γ ≠ (n : ℝ)) (α : ℕ) (hα : 2 ≤ α) (hcop : Nat.Coprime α b) :
    ∃ C > (0 : ℝ), ∃ c > (0 : ℝ), ∀ L : ℕ, twoChannelOverlap b γ L α ≤ C * ((b ^ L : ℕ) : ℝ) ^ (-c) := by
  set V := α + 2
  rcases two_channel_overlap_decay_uniform b hb γ hγ V (by omega) with ⟨C, hC, c, hc, hbd⟩
  refine ⟨C, hC, c, hc, hbd α hcop ?_⟩
  intro p hp hpb
  have hbp_pos : 1 ≤ b.factorization p := by
    have hmem : p ∈ b.primeFactors := Nat.mem_primeFactors.2 ⟨hp, hpb, by omega⟩
    have hne : b.factorization p ≠ 0 := Finsupp.mem_support_iff.1 hmem
    omega
  have hpow_gt : α + 1 < p ^ (V * b.factorization p) := by
    have hp2 : 2 ≤ p := hp.two_le
    have h1 : V ≤ V * b.factorization p := Nat.le_mul_of_pos_right V (by omega)
    have h2 : V < 2 ^ V := Nat.lt_two_pow_self
    have h3 : 2 ^ V ≤ p ^ (V * b.factorization p) :=
      (Nat.pow_le_pow_left hp2 V).trans (Nat.pow_le_pow_right (by omega) h1)
    omega
  constructor
  · intro hdvd
    have hna : Int.natAbs ((α : ℤ) - 1) = α - 1 := by omega
    rw [hna] at hdvd
    have hle := Nat.le_of_dvd (by omega) hdvd
    omega
  · intro hdvd
    have hna : Int.natAbs ((α : ℤ) + 1) = α + 1 := by omega
    rw [hna] at hdvd
    have hle := Nat.le_of_dvd (by omega) hdvd
    omega

/-- Cyclic two-channel digit-sum correlation on `ℤ / b^L ℤ`, bounded by `twoChannelOverlap`. -/
lemma norm_cyclic_two_channel_corr_le_overlap (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (L α c_shift : ℕ) :
    ‖((b ^ L : ℂ)⁻¹) * ∑ u ∈ range (b ^ L),
        e (γ * ((sb b (u : ℤ) : ℝ) - (sb b (((α * u + c_shift) % b ^ L : ℕ) : ℤ) : ℝ)))‖ ≤
      twoChannelOverlap b γ L α := by
  have hbpos : 0 < b := by omega
  have hbLpos : 0 < b ^ L := pow_pos hbpos L
  have hbLR : (0 : ℝ) < ((b ^ L : ℕ) : ℝ) := by positivity
  have hinv : ∀ v : ℕ, v < b ^ L →
      e (γ * (sb b (v : ℤ) : ℝ)) =
        ∑ h ∈ range (b ^ L), fourierCoeff b γ L h * e (((v * h : ℕ) : ℝ) / ((b ^ L : ℕ) : ℝ)) := by
    intro v hv
    unfold fourierCoeff
    simp_rw [mul_assoc, ← Finset.mul_sum]
    have hswap :
        ∑ h ∈ range (b ^ L),
          (∑ u ∈ range (b ^ L), e (γ * (sb b (u : ℤ) : ℝ) - ((u * h : ℕ) : ℝ) / (b ^ L : ℝ))) *
            e (((v * h : ℕ) : ℝ) / ((b ^ L : ℕ) : ℝ)) =
        ∑ u ∈ range (b ^ L),
          e (γ * (sb b (u : ℤ) : ℝ)) *
            ∑ h ∈ range (b ^ L), e ((((v : ℤ) - (u : ℤ) : ℤ) : ℝ) * (h : ℝ) / ((b ^ L : ℕ) : ℝ)) := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [← e_add, ← e_add]; congr 1; push_cast; ring
    rw [hswap]
    have hdiag : ∀ u ∈ range (b ^ L),
        e (γ * (sb b (u : ℤ) : ℝ)) *
          ∑ h ∈ range (b ^ L), e ((((v : ℤ) - (u : ℤ) : ℤ) : ℝ) * (h : ℝ) / ((b ^ L : ℕ) : ℝ)) =
        if u = v then ((b ^ L : ℕ) : ℂ) * e (γ * (sb b (v : ℤ) : ℝ)) else 0 := by
      intro u hu; have hu_lt := mem_range.1 hu
      split_ifs with heq
      · subst heq; simp [e_zero, mul_comm]
      · rw [sum_e_div_eq_zero (b ^ L) hbLpos ((v : ℤ) - (u : ℤ)) (by omega)
          (by rw [abs_lt]; omega), mul_zero]
    rw [Finset.sum_congr rfl hdiag, Finset.sum_ite_eq' (range (b ^ L)) v, if_pos (mem_range.2 hv)]
    have hbLC : (b : ℂ) ^ L ≠ 0 := pow_ne_zero L (Nat.cast_ne_zero.2 hbpos.ne')
    push_cast; field_simp [hbLC]
  have hmain :
      ((b ^ L : ℂ)⁻¹) * ∑ u ∈ range (b ^ L),
        e (γ * ((sb b (u : ℤ) : ℝ) - (sb b (((α * u + c_shift) % b ^ L : ℕ) : ℤ) : ℝ))) =
      ∑ h ∈ range (b ^ L),
        starRingEnd ℂ (fourierCoeff b γ L h) *
          e (-(((c_shift * h : ℕ) : ℝ) / ((b ^ L : ℕ) : ℝ))) *
          fourierCoeff b γ L ((α * h) % b ^ L) := by
    have hterm : ∀ u ∈ range (b ^ L),
        e (γ * ((sb b (u : ℤ) : ℝ) - (sb b (((α * u + c_shift) % b ^ L : ℕ) : ℤ) : ℝ))) =
        ∑ h ∈ range (b ^ L),
          starRingEnd ℂ (fourierCoeff b γ L h) *
            e (-(((c_shift * h : ℕ) : ℝ) / ((b ^ L : ℕ) : ℝ))) *
            e (γ * (sb b (u : ℤ) : ℝ) - ((u * ((α * h) % b ^ L) : ℕ) : ℝ) / ((b ^ L : ℕ) : ℝ)) := by
      intro u _
      rw [mul_sub, e_sub, hinv ((α * u + c_shift) % b ^ L) (Nat.mod_lt _ hbLpos), map_sum,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [map_mul]
      have hconj_e : starRingEnd ℂ (e ((((α * u + c_shift) % b ^ L) * h : ℕ) / ((b ^ L : ℕ) : ℝ))) =
          e (-(((c_shift * h : ℕ) : ℝ) / ((b ^ L : ℕ) : ℝ))) *
            e (-(((u * ((α * h) % b ^ L) : ℕ) : ℝ) / ((b ^ L : ℕ) : ℝ))) := by
        have h1 : starRingEnd ℂ (e ((((α * u + c_shift) % b ^ L) * h : ℕ) / ((b ^ L : ℕ) : ℝ))) =
            e (-((((α * u + c_shift) % b ^ L) * h : ℕ) / ((b ^ L : ℕ) : ℝ))) := by
          have := e_sub 0 ((((α * u + c_shift) % b ^ L) * h : ℕ) / ((b ^ L : ℕ) : ℝ))
          rw [zero_sub, e_zero, one_mul] at this; exact this.symm
        rw [h1, ← e_add]
        have hcong : ((α * u + c_shift) % b ^ L) * h ≡ c_shift * h + u * ((α * h) % b ^ L) [MOD b ^ L] := by
          calc ((α * u + c_shift) % b ^ L) * h
              ≡ (α * u + c_shift) * h [MOD b ^ L] := Nat.ModEq.mul_right h (Nat.mod_modEq _ _)
            _ = c_shift * h + u * (α * h) := by ring
            _ ≡ c_shift * h + u * ((α * h) % b ^ L) [MOD b ^ L] :=
                Nat.ModEq.add_left _ (Nat.ModEq.mul_left u (Nat.mod_modEq _ _).symm)
        have hdvd : ((b ^ L : ℕ) : ℤ) ∣
            (((c_shift * h + u * ((α * h) % b ^ L) : ℕ) : ℤ) -
              ((((α * u + c_shift) % b ^ L) * h : ℕ) : ℤ)) := by
          have hZ : (((((α * u + c_shift) % b ^ L) * h : ℕ) : ℤ)) ≡
              (((c_shift * h + u * ((α * h) % b ^ L) : ℕ) : ℤ)) [ZMOD ((b ^ L : ℕ) : ℤ)] := by
            exact_mod_cast hcong
          exact Int.ModEq.dvd hZ
        rcases hdvd with ⟨k, hk⟩
        have hkR : (((c_shift * h + u * ((α * h) % b ^ L) : ℕ) : ℝ) -
            ((((α * u + c_shift) % b ^ L) * h : ℕ) : ℝ)) = ((b ^ L : ℕ) : ℝ) * (k : ℝ) := by
          exact_mod_cast hk
        have harg : -((((α * u + c_shift) % b ^ L) * h : ℕ) / ((b ^ L : ℕ) : ℝ)) =
            (-(((c_shift * h : ℕ) : ℝ) / ((b ^ L : ℕ) : ℝ)) +
              -(((u * ((α * h) % b ^ L) : ℕ) : ℝ) / ((b ^ L : ℕ) : ℝ))) + (k : ℝ) := by
          push_cast at hkR ⊢; field_simp [hbLR.ne']; linarith
        rw [harg, e_add, e_int, mul_one]
      rw [hconj_e]
      have hcomb : e (γ * (sb b (u : ℤ) : ℝ)) *
            e (-(((u * ((α * h) % b ^ L) : ℕ) : ℝ) / ((b ^ L : ℕ) : ℝ))) =
          e (γ * (sb b (u : ℤ) : ℝ) - ((u * ((α * h) % b ^ L) : ℕ) : ℝ) / ((b ^ L : ℕ) : ℝ)) := by
        rw [← e_add, ← sub_eq_add_neg]
      calc e (γ * ↑(sb b ↑u)) *
            ((starRingEnd ℂ) (fourierCoeff b γ L h) *
              (e (-(↑(c_shift * h) / ↑(b ^ L))) * e (-(↑(u * (α * h % b ^ L)) / ↑(b ^ L)))))
          = (starRingEnd ℂ) (fourierCoeff b γ L h) * e (-(↑(c_shift * h) / ↑(b ^ L))) *
              (e (γ * ↑(sb b ↑u)) * e (-(↑(u * (α * h % b ^ L)) / ↑(b ^ L)))) := by ring
        _ = _ := by rw [hcomb]
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [← Finset.mul_sum]
    have hfc : fourierCoeff b γ L ((α * h) % b ^ L) =
        ((b ^ L : ℂ)⁻¹) * ∑ u ∈ range (b ^ L),
          e (γ * (sb b (u : ℤ) : ℝ) - ((u * ((α * h) % b ^ L) : ℕ) : ℝ) / ((b ^ L : ℕ) : ℝ)) := by
      unfold fourierCoeff; push_cast; rfl
    rw [hfc]; ring
  rw [hmain]
  refine (norm_sum_le _ _).trans ?_
  unfold twoChannelOverlap
  refine Finset.sum_le_sum fun h _ => ?_
  rw [norm_mul, norm_mul, Complex.norm_conj, norm_e, mul_one]

/-- **Corollary I.6 (`cyclic_two_channel_corr_decay_general`)**:
Unconditional exponential decay of the cyclic two-channel correlation for ALL bases `b ≥ 2`,
ALL `(b - 1) * γ ∉ ℤ`, ALL `α ≥ 2` coprime to `b`, uniformly over ALL shifts `c_shift : ℕ`! -/
theorem cyclic_two_channel_corr_decay_general (b : ℕ) (hb : 2 ≤ b) (γ : ℝ)
    (hγ : ∀ n : ℤ, ((b : ℝ) - 1) * γ ≠ (n : ℝ)) (α : ℕ) (hα : 2 ≤ α) (hcop : Nat.Coprime α b) :
    ∃ C > (0 : ℝ), ∃ c > (0 : ℝ), ∀ L c_shift : ℕ,
      ‖((b ^ L : ℂ)⁻¹) * ∑ u ∈ range (b ^ L),
          e (γ * ((sb b (u : ℤ) : ℝ) - (sb b (((α * u + c_shift) % b ^ L : ℕ) : ℤ) : ℝ)))‖ ≤
        C * ((b ^ L : ℕ) : ℝ) ^ (-c) := by
  rcases two_channel_overlap_decay_general b hb γ hγ α hα hcop with ⟨C, hC, c, hc, hbd⟩
  exact ⟨C, hC, c, hc, fun L c_shift =>
    (norm_cyclic_two_channel_corr_le_overlap b hb γ L α c_shift).trans (hbd L)⟩

/-! ### Part II: Quadratic Top-Digit Cancellation & Exact Band-1 Linearity (R1) -/

/-- For any `q ≥ 1` and any unit-modulus `z : ℂ` (`‖z‖ = 1`), the `q`-cube alternating
product of the constant `z` equals `1`. -/
lemma prod_conjPow_const_eq_one (q : ℕ) (hq : 1 ≤ q) (z : ℂ) (hz : ‖z‖ = 1) :
    ∏ ω : Fin q → Bool, conjPow (cubeWeight ω) z = 1 := by
  have hz_mul : z * starRingEnd ℂ z = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]; norm_num
  let i0 : Fin q := ⟨0, by omega⟩
  let flip0 : (Fin q → Bool) → (Fin q → Bool) := fun ω j => if j = i0 then !(ω j) else ω j
  have hflip_inv : ∀ ω, flip0 (flip0 ω) = ω := by
    intro ω; funext j; dsimp only [flip0]; split_ifs <;> simp
  have hparity : ∀ ω, Even (cubeWeight (flip0 ω)) ↔ ¬Even (cubeWeight ω) := by
    intro ω
    have hcard : cubeWeight (flip0 ω) + (if ω i0 = true then 1 else 0) =
        cubeWeight ω + (if ω i0 = true then 0 else 1) := by
      unfold cubeWeight
      have hsub : ∀ f : Fin q → Bool,
          (Finset.univ.filter (fun i : Fin q => f i = true)).card =
          (if f i0 = true then 1 else 0) +
            ((Finset.univ.erase i0).filter (fun i : Fin q => f i = true)).card := by
        intro f
        conv_lhs => rw [← Finset.insert_erase (Finset.mem_univ i0)]
        rw [Finset.filter_insert]
        split_ifs with hfi
        · rw [Finset.card_insert_of_notMem (by simp), add_comm]
        · rw [zero_add]
      rw [hsub (flip0 ω), hsub ω]
      have herase : (Finset.univ.erase i0).filter (fun i : Fin q => flip0 ω i = true) =
          (Finset.univ.erase i0).filter (fun i : Fin q => ω i = true) := by
        refine Finset.filter_congr fun i hi => ?_
        have hne : i ≠ i0 := Finset.ne_of_mem_erase hi
        simp [flip0, hne]
      rw [herase]
      cases h0 : ω i0 <;> simp [flip0, h0] <;> omega
    cases h0 : ω i0 <;> simp only [h0, Bool.false_eq_true, ↓reduceIte, add_zero] at hcard
    · rw [hcard]; exact Nat.even_add_one
    · have : cubeWeight ω = cubeWeight (flip0 ω) + 1 := by omega
      rw [this, Nat.even_add_one, not_not]
  have hpart : (∏ ω : Fin q → Bool, conjPow (cubeWeight ω) z) =
      (∏ ω ∈ Finset.univ.filter (fun ω : Fin q → Bool => ω i0 = false), conjPow (cubeWeight ω) z) *
      (∏ ω ∈ Finset.univ.filter (fun ω : Fin q → Bool => ω i0 = true), conjPow (cubeWeight ω) z) := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun ω : Fin q → Bool => ω i0 = false)]
    congr 1; refine Finset.prod_congr ?_ fun _ _ => rfl
    ext ω; simp only [mem_filter, mem_univ, true_and, Bool.eq_false_iff, not_not]
  rw [hpart]
  have hbij :
      (∏ ω ∈ Finset.univ.filter (fun ω : Fin q → Bool => ω i0 = true), conjPow (cubeWeight ω) z) =
      (∏ ω ∈ Finset.univ.filter (fun ω : Fin q → Bool => ω i0 = false),
        conjPow (cubeWeight (flip0 ω)) z) := by
    refine Finset.prod_bij (fun ω _ => flip0 ω)
      (fun ω hω => by
        simp only [mem_filter, mem_univ, true_and] at hω ⊢
        simp [flip0, hω])
      (fun ω₁ _ ω₂ _ h => by
        have := congrArg flip0 h; rwa [hflip_inv, hflip_inv] at this)
      (fun ω hω => by
        simp only [mem_filter, mem_univ, true_and] at hω
        exact ⟨flip0 ω, by simp [flip0, hω], hflip_inv ω⟩)
      (fun ω _ => by rw [hflip_inv])
  rw [hbij, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun ω _ => ?_
  unfold conjPow
  by_cases he : Even (cubeWeight ω)
  · rw [if_pos he, if_neg ((hparity ω).not.2 (not_not.2 he)), hz_mul]
  · rw [if_neg he, if_pos ((hparity ω).2 he), mul_comm, hz_mul]

/-- **Theorem II.1 (`quad_top_digit_cancellation`)**:
Exact top-digit cancellation in `cubeProdZ` for ANY `b ≥ 2`, ANY `q ≥ 1`, and ANY function `Q : ℤ → ℕ`:
whenever all `2^q` cube vertices `Q(y + h_ω)` share the same quotient `Q(y + h_ω) / b^lam = Q(y) / b^lam`
(i.e. outside the top-digit carry zone), the high digits above `b^lam` cancel IDENTICALLY in `cubeProdZ`! -/
theorem quad_top_digit_cancellation (b lam q : ℕ) (hb : 2 ≤ b) (hq : 1 ≤ q) (γ : ℝ)
    (Q : ℤ → ℕ) (y : ℤ) (s : Fin q → ℤ)
    (hno_carry : ∀ ω : Fin q → Bool,
      Q (y + ∑ j : Fin q, if ω j then s j else 0) / b ^ lam = Q y / b ^ lam) :
    cubeProdZ (fun n => e (γ * (sb b (Q n : ℤ) : ℝ))) y s =
      cubeProdZ (fun n => e (γ * (sb b ((Q n % b ^ lam : ℕ) : ℤ) : ℝ))) y s := by
  unfold cubeProdZ
  set z_hi : ℂ := e (γ * (sb b ((Q y / b ^ lam : ℕ) : ℤ) : ℝ))
  have hterm : ∀ ω : Fin q → Bool,
      conjPow (cubeWeight ω) (e (γ * (sb b (Q (y + ∑ j : Fin q, if ω j then s j else 0) : ℤ) : ℝ))) =
      conjPow (cubeWeight ω) (e (γ * (sb b ((Q (y + ∑ j : Fin q, if ω j then s j else 0) % b ^ lam : ℕ) : ℤ) : ℝ))) *
        conjPow (cubeWeight ω) z_hi := by
    intro ω
    rw [sb_split_pow b hb lam (Q _), hno_carry ω]
    rw [Nat.cast_add, mul_add, e_add]
    unfold conjPow; split_ifs <;> simp [map_mul, z_hi]
  simp_rw [hterm]
  rw [Finset.prod_mul_distrib, prod_conjPow_const_eq_one q hq z_hi (norm_e _), mul_one]

/-- **Theorem II.2 (`quad_band1_exact_linear_in_t`)**:
EXACT Band-1 (`[μ, lam)`) linearity in `t` for EVERY quadratic polynomial `Q(n) = a₂ n² + a₁ n + a₀`
whenever `μ ≤ lam ≤ 2 * μ`! Because `b^lam ∣ b^(2μ)`, the quadratic `t²` term vanishes IDENTICALLY
modulo `b^lam`, so Band 1 is 100% EXACTLY linear in `t` modulo `b^(lam - μ)` with ZERO error! -/
theorem quad_band1_exact_linear_in_t (b μ lam a₂ a₁ a₀ k y₀ t h : ℕ) (hb : 2 ≤ b)
    (hμ : μ ≤ lam) (h2μ : lam ≤ 2 * μ) :
    let Q := fun n : ℕ => a₂ * n ^ 2 + a₁ * n + a₀
    (Q (k * (y₀ + t * b ^ μ + h)) % b ^ lam) / b ^ μ =
      (Q (k * (y₀ + h)) / b ^ μ + (2 * a₂ * k ^ 2 * (y₀ + h) + a₁ * k) * t) % b ^ (lam - μ) := by
  intro Q
  have hbpos : 0 < b := by omega
  have hbμ_pos : 0 < b ^ μ := pow_pos hbpos μ
  have hblam_eq : b ^ lam = b ^ μ * b ^ (lam - μ) := by
    rw [← pow_add, Nat.add_sub_of_le hμ]
  have hexp : Q (k * (y₀ + t * b ^ μ + h)) =
      Q (k * (y₀ + h)) + (2 * a₂ * k ^ 2 * (y₀ + h) + a₁ * k) * t * b ^ μ +
        a₂ * k ^ 2 * t ^ 2 * b ^ (2 * μ) := by
    dsimp only [Q]
    rw [show b ^ (2 * μ) = b ^ μ * b ^ μ by rw [two_mul, pow_add]]; ring
  have hmod_eq : Q (k * (y₀ + t * b ^ μ + h)) % b ^ lam =
      (Q (k * (y₀ + h)) + (2 * a₂ * k ^ 2 * (y₀ + h) + a₁ * k) * t * b ^ μ) % b ^ lam := by
    rw [hexp]
    have hdvd : b ^ lam ∣ a₂ * k ^ 2 * t ^ 2 * b ^ (2 * μ) :=
      dvd_mul_of_dvd_right (Nat.pow_dvd_pow b h2μ) _
    rcases hdvd with ⟨q, hq⟩
    rw [hq, Nat.add_mul_mod_self_left]
  rw [hmod_eq, hblam_eq, Nat.mod_mul_right_div_self]
  rw [Nat.add_mul_div_right _ _ hbμ_pos]

/-- **Theorem II.3 (`quad_q1_period_t_avg_le_overlap`)**:
Direct unification of Part II (quadratic Band-1 linearity for `q = 1`) with Part I (R2):
for any `b ≥ 2`, `L : ℕ`, `c₁ c₂ α₁ α₂ α : ℕ` with `Nat.Coprime α₁ b` and `α₂ ≡ α * α₁ [MOD b^L]`,
the full-period `t`-average over `t ∈ range (b^L)` of the Band-1 quadratic `q = 1` cube correlation
is bounded by `twoChannelOverlap b γ L α` (hence decays exponentially via `two_channel_overlap_decay_uniform`)! -/
theorem quad_q1_period_t_avg_le_overlap (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (L c₁ c₂ α₁ α₂ α : ℕ)
    (hcop₁ : Nat.Coprime α₁ b) (hrel : α₂ ≡ α * α₁ [MOD b ^ L]) :
    ‖((b ^ L : ℂ)⁻¹) * ∑ t ∈ range (b ^ L),
        e (γ * ((sb b (((c₁ + α₁ * t) % b ^ L : ℕ) : ℤ) : ℝ) -
                (sb b (((c₂ + α₂ * t) % b ^ L : ℕ) : ℤ) : ℝ)))‖ ≤
      twoChannelOverlap b γ L α := by
  have hbpos : 0 < b := by omega
  have hbLpos : 0 < b ^ L := pow_pos hbpos L
  have hcop₁L : Nat.Coprime α₁ (b ^ L) := hcop₁.pow_right L
  have hinj : ∀ t₁ ∈ range (b ^ L), ∀ t₂ ∈ range (b ^ L),
      (c₁ + α₁ * t₁) % b ^ L = (c₁ + α₁ * t₂) % b ^ L → t₁ = t₂ := by
    intro t₁ ht₁ t₂ ht₂ h
    have h1 := mem_range.1 ht₁; have h2 := mem_range.1 ht₂
    have hm1 : c₁ + α₁ * t₁ ≡ c₁ + α₁ * t₂ [MOD b ^ L] := h
    have hm2 : α₁ * t₁ ≡ α₁ * t₂ [MOD b ^ L] := Nat.ModEq.add_left_cancel' c₁ hm1
    have hm3 : t₁ ≡ t₂ [MOD b ^ L] := Nat.ModEq.cancel_left_of_coprime hcop₁L.symm hm2
    rw [Nat.ModEq, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hm3; exact hm3
  have hsurj : ∀ u ∈ range (b ^ L), ∃ t ∈ range (b ^ L), (c₁ + α₁ * t) % b ^ L = u := by
    have := Finset.surjOn_of_injOn_of_card_le
      (f := fun t => (c₁ + α₁ * t) % b ^ L) (s := range (b ^ L)) (t := range (b ^ L))
      (fun t _ => mem_range.2 (Nat.mod_lt _ hbLpos)) hinj le_rfl
    intro u hu; exact this hu
  set c_shift := (c₂ + (b ^ L - (α * c₁) % b ^ L)) % b ^ L
  have hshift_eq : ∀ t : ℕ, (c₂ + α₂ * t) % b ^ L = (α * ((c₁ + α₁ * t) % b ^ L) + c_shift) % b ^ L := by
    intro t
    have h1 : α * ((c₁ + α₁ * t) % b ^ L) + c_shift ≡
        α * (c₁ + α₁ * t) + (c₂ + (b ^ L - (α * c₁) % b ^ L)) [MOD b ^ L] :=
      Nat.ModEq.add (Nat.ModEq.mul_left α (Nat.mod_modEq _ _)) (Nat.mod_modEq _ _)
    have h2 : α * (c₁ + α₁ * t) + (c₂ + (b ^ L - (α * c₁) % b ^ L)) =
        (c₂ + (α * α₁) * t) + (α * c₁ + (b ^ L - (α * c₁) % b ^ L)) := by ring
    have hcancel : α * c₁ + (b ^ L - (α * c₁) % b ^ L) ≡ 0 [MOD b ^ L] := by
      have hlt : (α * c₁) % b ^ L ≤ b ^ L := (Nat.mod_lt _ hbLpos).le
      have hdiv := Nat.div_add_mod (α * c₁) (b ^ L)
      have hsum : α * c₁ + (b ^ L - (α * c₁) % b ^ L) = (α * c₁ / b ^ L + 1) * b ^ L := by
        zify [hlt]; linarith
      rw [Nat.ModEq, hsum, Nat.mul_mod_left, Nat.zero_mod]
    have h3 : (c₂ + (α * α₁) * t) + (α * c₁ + (b ^ L - (α * c₁) % b ^ L)) ≡
        c₂ + (α * α₁) * t [MOD b ^ L] := by
      simpa only [add_zero] using Nat.ModEq.add_left (c₂ + (α * α₁) * t) hcancel
    have h4 : c₂ + α₂ * t ≡ c₂ + (α * α₁) * t [MOD b ^ L] :=
      Nat.ModEq.add_left c₂ (Nat.ModEq.mul_right t hrel)
    exact (h4.trans (h3.symm.trans (by rw [← h2]; exact h1.symm)))
  have hrew :
      ∑ t ∈ range (b ^ L),
        e (γ * ((sb b (((c₁ + α₁ * t) % b ^ L : ℕ) : ℤ) : ℝ) -
                (sb b (((c₂ + α₂ * t) % b ^ L : ℕ) : ℤ) : ℝ))) =
      ∑ u ∈ range (b ^ L),
        e (γ * ((sb b (u : ℤ) : ℝ) - (sb b (((α * u + c_shift) % b ^ L : ℕ) : ℤ) : ℝ))) := by
    refine Finset.sum_bij (fun t _ => (c₁ + α₁ * t) % b ^ L)
      (fun t _ => mem_range.2 (Nat.mod_lt _ hbLpos)) hinj
      (fun u hu => by rcases hsurj u hu with ⟨t, ht, hteq⟩; exact ⟨t, ht, hteq⟩)
      (fun t _ => by rw [hshift_eq t])
  rw [hrew]
  exact norm_cyclic_two_channel_corr_le_overlap b hb γ L α c_shift

end H4P.HL.UR.DC.IntMCQD2.Q12275

#print axioms H4P.HL.UR.DC.IntMCQD2.Q12275.two_level_branching_general
#print axioms H4P.HL.UR.DC.IntMCQD2.Q12275.phi_sq_dft_formula
#print axioms H4P.HL.UR.DC.IntMCQD2.Q12275.phi_eq_all_digits_forces_phase
#print axioms H4P.HL.UR.DC.IntMCQD2.Q12275.overlapContractF_lt_one_general
#print axioms H4P.HL.UR.DC.IntMCQD2.Q12275.two_channel_overlap_decay_uniform
#print axioms H4P.HL.UR.DC.IntMCQD2.Q12275.two_channel_overlap_decay_general
#print axioms H4P.HL.UR.DC.IntMCQD2.Q12275.cyclic_two_channel_corr_decay_general
#print axioms H4P.HL.UR.DC.IntMCQD2.Q12275.quad_top_digit_cancellation
#print axioms H4P.HL.UR.DC.IntMCQD2.Q12275.quad_band1_exact_linear_in_t
#print axioms H4P.HL.UR.DC.IntMCQD2.Q12275.quad_q1_period_t_avg_le_overlap
