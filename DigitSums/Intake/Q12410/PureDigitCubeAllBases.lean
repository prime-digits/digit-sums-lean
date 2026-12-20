import Mathlib

/-!
# PureDigitCubeAllBases — Complete All-Base Closure of R2-A (Including Frequency Shift)
  & Quadratic Band-1 Obstruction + Higher-`q` Collapse (R1-B)

Task Q12410 (`P4-LEAN-CUBEBOX-CONT`, continuing R10945 & Q12275), Paper 4 v7.6 Appendix G.

Proves unconditionally (zero `sorry`, zero `axiom`, zero `native_decide`,
standard axioms `[propext, Classical.choice, Quot.sound]`):
1. **Front 1 (100% Unconditional Closure of R2-A for ALL Bases `b ≥ 2` & Arbitrary Frequency Shift)**:
   - Exact zero dichotomy of `φ_b` (`phi_eq_zero_iff`) and `p`-adic 2-level branching
     (`two_level_branching_padic`), eliminating `Nat.Coprime k b` in favor of `¬(b ∣ k)`
     and eliminating the composite-base split-prime `V < 6` gap.
   - `shifted_two_channel_overlap_scale_shift_all_bases`: universal `C(b, γ), c(b, γ) > 0`
     giving `shiftedTwoChannelOverlap b γ L α shift ≤ C * (b ^ (L - V)) ^ (-c)` for ALL
     bases `b ≥ 2` (prime and composite), ALL `(b - 1) * γ ∉ ℤ`, ALL `α ≥ 2` coprime to `b`,
     ALL `shift : ℕ`, and ALL `L ≥ V := max (maxDivPow b (α - 1)) (maxDivPow b (α + 1))`.
   - `two_channel_overlap_scale_shift_all_bases` & `cyclic_two_channel_corr_scale_shift_all_bases`.
2. **Front 2 (Residual R1-B: Quadratic `q ≥ 2` Band-1 Obstruction + Exact `q = 2, 3` & General-`q` Collapse)**:
   - Exact mirror-parallelogram obstruction (`quad_band1_mirror_obstruction`) showing pointwise
     `M_L^{(2)} = 1` identically for every `b ≥ 2`, `γ : ℝ`, `L ≥ 1`.
   - Exact `h₂`-shift factorization (`quad_band1_q2_shift_factorization`) and unconditional
     all-base decay (`quad_band1_q2_shift_decay_all_bases`) for `q = 2`.
   - Exact `(h₂, h₃)`-shift Parseval identity (`quad_band1_q3_parseval_identity`) and
     unconditional all-base decay (`quad_band1_q3_shift_decay_all_bases`) for `q = 3`.
   - Exact single-offset `L²` Parseval decay (`quad_band1_single_offset_L2_decay`) for ALL `q ≥ 1`.
-/

open Finset BigOperators

namespace Intake.Q12410

/-! ### Core Definitions -/

noncomputable def e (t : ℝ) : ℂ :=
  Complex.exp (2 * ↑Real.pi * Complex.I * (t : ℂ))

def sb (b : ℕ) (n : ℤ) : ℕ :=
  (Nat.digits b n.natAbs).sum

noncomputable def conjPow (k : ℕ) (z : ℂ) : ℂ :=
  if Even k then z else starRingEnd ℂ z

noncomputable def fourierCoeff (b : ℕ) (γ : ℝ) (L h : ℕ) : ℂ :=
  ((b ^ L : ℂ)⁻¹) * ∑ u ∈ range (b ^ L),
    e (γ * (sb b (u : ℤ) : ℝ) - ((u * h : ℕ) : ℝ) / (b ^ L : ℝ))

noncomputable def phi (b : ℕ) (γ θ : ℝ) : ℝ :=
  ‖((b : ℂ)⁻¹) * ∑ d ∈ range b, e ((d : ℝ) * (γ - θ))‖

noncomputable def shiftedTwoChannelOverlap (b : ℕ) (γ : ℝ) (L α shift : ℕ) : ℝ :=
  ∑ h ∈ range (b ^ L),
    ‖fourierCoeff b γ L h‖ * ‖fourierCoeff b γ L ((α * h + shift) % b ^ L)‖

noncomputable def twoChannelOverlap (b : ℕ) (γ : ℝ) (L α : ℕ) : ℝ :=
  shiftedTwoChannelOverlap b γ L α 0

noncomputable def chainWeight (b : ℕ) (γ : ℝ) (m : ℕ) (x : ℝ) (R : ℕ) : ℝ :=
  ∏ j ∈ range m, phi b γ ((x + (R : ℝ)) / (b ^ (j + 1) : ℝ))

/-- Exact largest exponent `j` such that `b ^ j ∣ n` (for `b ≥ 2`, `n ≥ 1`), `0` if `n = 0`. -/
def maxDivPow (b n : ℕ) : ℕ :=
  if h : 2 ≤ b ∧ n ≠ 0 then
    Finset.max' ((range (n + 1)).filter (fun j => b ^ j ∣ n)) ⟨0, mem_filter.2 ⟨mem_range.2 (Nat.zero_lt_succ n), by simp⟩⟩
  else 0

lemma pow_dvd_of_le_maxDivPow (b n : ℕ) (hb : 2 ≤ b) (hn : n ≠ 0) :
    b ^ (maxDivPow b n) ∣ n := by
  unfold maxDivPow
  rw [dif_pos ⟨hb, hn⟩]
  exact (mem_filter.1 (Finset.max'_mem ((range (n + 1)).filter (fun j => b ^ j ∣ n)) _)).2

lemma not_pow_succ_dvd_maxDivPow (b n : ℕ) (hb : 2 ≤ b) (hn : n ≠ 0) :
    ¬(b ^ (maxDivPow b n + 1) ∣ n) := by
  intro hdvd
  have hle_n : maxDivPow b n + 1 ≤ n := by
    have h1 : 2 ^ (maxDivPow b n + 1) ≤ b ^ (maxDivPow b n + 1) := Nat.pow_le_pow_left hb _
    have h2 : maxDivPow b n + 1 < 2 ^ (maxDivPow b n + 1) := Nat.lt_two_pow_self
    have h3 : b ^ (maxDivPow b n + 1) ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd
    omega
  have hmem : maxDivPow b n + 1 ∈ (range (n + 1)).filter (fun j => b ^ j ∣ n) :=
    mem_filter.2 ⟨mem_range.2 (by omega), hdvd⟩
  have hmax : maxDivPow b n + 1 ≤ maxDivPow b n := by
    conv_rhs => unfold maxDivPow
    rw [dif_pos ⟨hb, hn⟩]
    exact Finset.le_max' _ _ hmem
  omega

lemma le_maxDivPow_of_pow_dvd (b n j : ℕ) (hb : 2 ≤ b) (hn : n ≠ 0) (hdvd : b ^ j ∣ n) :
    j ≤ maxDivPow b n := by
  have hle_n : j ≤ n := by
    have h1 : 2 ^ j ≤ b ^ j := Nat.pow_le_pow_left hb j
    have h2 : j < 2 ^ j := Nat.lt_two_pow_self
    have h3 : b ^ j ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd
    omega
  have hmem : j ∈ (range (n + 1)).filter (fun k => b ^ k ∣ n) :=
    mem_filter.2 ⟨mem_range.2 (by omega), hdvd⟩
  unfold maxDivPow
  rw [dif_pos ⟨hb, hn⟩]
  exact Finset.le_max' _ _ hmem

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
    have hnorm_sq : ‖1 + z‖ ^ 2 = 2 + 2 * z.re := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      have hz1 : z.re * z.re + z.im * z.im = 1 := by
        have := Complex.normSq_eq_norm_sq z
        rw [Complex.normSq_apply, norm_e, one_pow] at this; exact this
      simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, zero_add]
      nlinarith
    have hre_le : z.re ≤ 1 := by have := Complex.re_le_norm z; rw [norm_e] at this; exact this
    have hre_eq : z.re = 1 := by nlinarith
    have him_eq : z.im = 0 := by
      have hz1 : z.re * z.re + z.im * z.im = 1 := by
        have := Complex.normSq_eq_norm_sq z
        rw [Complex.normSq_apply, norm_e, one_pow] at this; exact this
      nlinarith
    exact (e_eq_one_iff (γ - θ)).1 (Complex.ext hre_eq him_eq)
  · rintro ⟨n, hn⟩
    unfold phi
    have hterm : ∀ d ∈ range b, e ((d : ℝ) * (γ - θ)) = 1 := by
      intro d _
      rw [hn, show (d : ℝ) * (n : ℝ) = (((d : ℤ) * n : ℤ) : ℝ) by push_cast; ring, e_int]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_range,
      inv_mul_cancel₀ (Nat.cast_ne_zero.2 (by omega)), norm_one]

/-- **KEY NEW LEMMA (Exact Zero Dichotomy of `φ_b`)**:
For every `b ≥ 2` and `γ, θ : ℝ`,
`phi b γ θ = 0 ↔ (∃ n : ℤ, (b : ℝ) * (γ - θ) = (n : ℝ)) ∧ (∀ n : ℤ, γ - θ ≠ (n : ℝ))`. -/
lemma phi_eq_zero_iff (b : ℕ) (hb : 2 ≤ b) (γ θ : ℝ) :
    phi b γ θ = 0 ↔ (∃ n : ℤ, (b : ℝ) * (γ - θ) = (n : ℝ)) ∧ (∀ n : ℤ, γ - θ ≠ (n : ℝ)) := by
  have hbC : ((b : ℂ)⁻¹) ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.2 (by omega))
  set z : ℂ := e (γ - θ)
  have hsum_pow : ∑ d ∈ range b, e ((d : ℝ) * (γ - θ)) = ∑ d ∈ range b, z ^ d :=
    Finset.sum_congr rfl fun d _ => (e_pow_nat (γ - θ) d).symm
  unfold phi
  rw [norm_eq_zero, mul_eq_zero, or_iff_right hbC, hsum_pow]
  by_cases hz1 : z = 1
  · have h1 : ∃ n : ℤ, γ - θ = (n : ℝ) := (e_eq_one_iff _).1 hz1
    have hsum_ne : ∑ d ∈ range b, z ^ d ≠ 0 := by
      rw [hz1]; simp [Nat.cast_ne_zero.2 (by omega : b ≠ 0)]
    constructor
    · intro h; exact absurd h hsum_ne
    · rintro ⟨_, hne⟩; rcases h1 with ⟨n, hn⟩; exact absurd hn (hne n)
  · have hne_int : ∀ n : ℤ, γ - θ ≠ (n : ℝ) := fun n hn => hz1 ((e_eq_one_iff _).2 ⟨n, hn⟩)
    have hgeom : (∑ d ∈ range b, z ^ d) * (z - 1) = z ^ b - 1 := geom_sum_mul z b
    have hzsub : z - 1 ≠ 0 := sub_ne_zero.2 hz1
    constructor
    · intro h0
      rw [h0, zero_mul] at hgeom
      have hzb1 : z ^ b = 1 := sub_eq_zero.1 hgeom.symm
      rw [e_pow_nat] at hzb1
      exact ⟨(e_eq_one_iff _).1 hzb1, hne_int⟩
    · rintro ⟨⟨n, hn⟩, _⟩
      have hzb1 : z ^ b = 1 := by rw [e_pow_nat]; exact (e_eq_one_iff _).2 ⟨n, hn⟩
      rw [hzb1, sub_self] at hgeom
      exact (mul_eq_zero.1 hgeom).resolve_right hzsub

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

/-! ### Chain Weight & `p`-Adic 2-Level Branching -/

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

/-- **KEY NEW THEOREM (`two_level_branching_padic`)**:
For EVERY base `b ≥ 2`, EVERY `(b - 1) * γ ∉ ℤ`, and EVERY `y : ℝ`, there exist
`a₁, a₂ ∈ range (b^2)` with `chainWeight b γ 2 y a₁ ≠ 0`, `chainWeight b γ 2 y a₂ ≠ 0`,
`a₁ ≠ a₂`, AND for EVERY prime `p ∣ b`:
`¬(p ^ (b.factorization p + 1) ∣ Int.natAbs ((a₁ : ℤ) - (a₂ : ℤ)))`! -/
theorem two_level_branching_padic (b : ℕ) (hb : 2 ≤ b) (γ : ℝ)
    (hγ : ∀ n : ℤ, ((b : ℝ) - 1) * γ ≠ (n : ℝ)) (y : ℝ) :
    ∃ a₁ ∈ range (b ^ 2), ∃ a₂ ∈ range (b ^ 2), a₁ ≠ a₂ ∧
      chainWeight b γ 2 y a₁ ≠ 0 ∧ chainWeight b γ 2 y a₂ ≠ 0 ∧
      ∀ p : ℕ, p.Prime → p ∣ b → ¬(p ^ (b.factorization p + 1) ∣ Int.natAbs ((a₁ : ℤ) - (a₂ : ℤ))) := by
  have hbpos : 0 < b := by omega
  have hbR : (b : ℝ) ≠ 0 := by positivity
  have hex_step : ∀ z : ℝ, ∃ d ∈ range b, phi b γ ((z + (d : ℝ)) / (b : ℝ)) ≠ 0 := by
    intro z
    have hsum := sum_phi_sq_eq_one b hb γ (z / (b : ℝ))
    by_contra hall; push Not at hall
    have h0 : ∑ d ∈ range b, phi b γ (z / (b : ℝ) + (d : ℝ) / (b : ℝ)) ^ 2 = 0 :=
      Finset.sum_eq_zero fun d hd => by
        rw [show z / (b : ℝ) + (d : ℝ) / (b : ℝ) = (z + (d : ℝ)) / (b : ℝ) by ring, hall d hd]; ring
    linarith
  have hcw2 : ∀ d₀ d₁ : ℕ,
      chainWeight b γ 2 y (d₀ + d₁ * b) =
        phi b γ ((y + (d₀ : ℝ)) / (b : ℝ)) *
          phi b γ (((y + (d₀ : ℝ)) / (b : ℝ) + (d₁ : ℝ)) / (b : ℝ)) := by
    intro d₀ d₁
    have hsp := chainWeight_add_split b hb γ 1 1 y d₀ d₁
    rw [pow_one] at hsp
    rw [hsp]
    unfold chainWeight
    simp only [Finset.prod_range_one, zero_add, pow_one]
  by_cases hdeg : ∃ n : ℤ, (b : ℝ) * (γ - y / (b : ℝ)) = (n : ℝ)
  · -- Case 2 at level 0: unique `d₀` has `phi = 1`, then level 1 is non-degenerate so `d₁ ∈ {0, 1}` both work!
    rcases hex_step y with ⟨d₀, hd₀_mem, hd₀_nz⟩
    have hd₀_lt := mem_range.1 hd₀_mem
    have hdeg_d0 : ∃ n : ℤ, (b : ℝ) * (γ - (y + (d₀ : ℝ)) / (b : ℝ)) = (n : ℝ) := by
      rcases hdeg with ⟨n, hn⟩
      refine ⟨n - (d₀ : ℤ), ?_⟩
      push_cast; field_simp [hbR] at hn ⊢; linarith
    have hint_d0 : ∃ m : ℤ, γ - (y + (d₀ : ℝ)) / (b : ℝ) = (m : ℝ) := by
      by_contra hno
      push Not at hno
      exact hd₀_nz ((phi_eq_zero_iff b hb γ _).2 ⟨hdeg_d0, hno⟩)
    rcases hint_d0 with ⟨m, hm⟩
    -- At level 1, `b * (γ - ((y + d₀)/b + d₁)/b) = (b - 1) * γ + m - d₁ ∉ ℤ` for ALL `d₁`!
    have hnd_lvl1 : ∀ d₁ : ℕ,
        phi b γ (((y + (d₀ : ℝ)) / (b : ℝ) + (d₁ : ℝ)) / (b : ℝ)) ≠ 0 := by
      intro d₁ hzero
      rcases ((phi_eq_zero_iff b hb γ _).1 hzero).1 with ⟨n, hn⟩
      refine hγ (n - m + (d₁ : ℤ)) ?_
      push_cast
      have hcomb : (b : ℝ) * (γ - ((y + (d₀ : ℝ)) / (b : ℝ) + (d₁ : ℝ)) / (b : ℝ)) =
          ((b : ℝ) - 1) * γ + (γ - (y + (d₀ : ℝ)) / (b : ℝ)) - (d₁ : ℝ) := by
        field_simp [hbR]; ring
      rw [hcomb, hm] at hn; linarith
    refine ⟨d₀ + 0 * b, mem_range.2 (by rw [sq]; nlinarith),
            d₀ + 1 * b, mem_range.2 (by rw [sq]; nlinarith), by omega,
            by rw [hcw2]; exact mul_ne_zero hd₀_nz (hnd_lvl1 0),
            by rw [hcw2]; exact mul_ne_zero hd₀_nz (hnd_lvl1 1), ?_⟩
    intro p hp hpb hdvd
    have habs : Int.natAbs (((d₀ + 0 * b : ℕ) : ℤ) - ((d₀ + 1 * b : ℕ) : ℤ)) = b := by omega
    rw [habs] at hdvd
    have hle := (hp.pow_dvd_iff_le_factorization (by omega : b ≠ 0)).1 hdvd
    omega
  · -- Case 1 at level 0: ALL `d₀ < b` have `phi ≠ 0`! Pick `d₀ = 0` and `d₀ = 1`!
    have hnd_lvl0 : ∀ d₀ : ℕ, phi b γ ((y + (d₀ : ℝ)) / (b : ℝ)) ≠ 0 := by
      intro d₀ hzero
      rcases ((phi_eq_zero_iff b hb γ _).1 hzero).1 with ⟨n, hn⟩
      apply hdeg
      refine ⟨n + (d₀ : ℤ), ?_⟩
      push_cast; field_simp [hbR] at hn ⊢; linarith
    rcases hex_step ((y + (0 : ℝ)) / (b : ℝ)) with ⟨d₁₀, hd₁₀_mem, hd₁₀_nz⟩
    rcases hex_step ((y + (1 : ℝ)) / (b : ℝ)) with ⟨d₁₁, hd₁₁_mem, hd₁₁_nz⟩
    have hd10_lt := mem_range.1 hd₁₀_mem
    have hd11_lt := mem_range.1 hd₁₁_mem
    set a₁ := 0 + d₁₀ * b
    set a₂ := 1 + d₁₁ * b
    have hne : a₁ ≠ a₂ := by
      intro heq
      have hm := congrArg (· % b) heq
      dsimp only [a₁, a₂] at hm
      rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt hbpos, Nat.mod_eq_of_lt (by omega : 1 < b)] at hm
      omega
    refine ⟨a₁, mem_range.2 (by dsimp only [a₁]; rw [sq]; nlinarith),
            a₂, mem_range.2 (by dsimp only [a₂]; rw [sq]; nlinarith), hne,
            by dsimp only [a₁]; rw [hcw2]; exact mul_ne_zero (hnd_lvl0 0) (by simpa using hd₁₀_nz),
            by dsimp only [a₂]; rw [hcw2]; exact mul_ne_zero (hnd_lvl0 1) (by simpa using hd₁₁_nz), ?_⟩
    intro p hp hpb hdvd
    have hp_dvd_abs : p ∣ Int.natAbs ((a₁ : ℤ) - (a₂ : ℤ)) :=
      (dvd_pow_self p (by omega : b.factorization p + 1 ≠ 0)).trans hdvd
    have hp_dvd_Z : (p : ℤ) ∣ (a₁ : ℤ) - (a₂ : ℤ) := Int.natCast_dvd.2 hp_dvd_abs
    have hp_dvd_bZ : (p : ℤ) ∣ (b : ℤ) := Int.natCast_dvd_natCast.2 hpb
    have hdiff : (a₁ : ℤ) - (a₂ : ℤ) = ((d₁₀ : ℤ) - (d₁₁ : ℤ)) * (b : ℤ) - 1 := by
      dsimp only [a₁, a₂]; push_cast; ring
    have hp_dvd_1 : (p : ℤ) ∣ 1 := by
      have h1 : (p : ℤ) ∣ ((d₁₀ : ℤ) - (d₁₁ : ℤ)) * (b : ℤ) := dvd_mul_of_dvd_right hp_dvd_bZ _
      have h2 : (1 : ℤ) = ((d₁₀ : ℤ) - (d₁₁ : ℤ)) * (b : ℤ) - ((a₁ : ℤ) - (a₂ : ℤ)) := by linarith
      rw [h2]; exact dvd_sub h1 hp_dvd_Z
    have hle1 : p ≤ 1 := Nat.le_of_dvd zero_lt_one (Int.natCast_dvd_natCast.1 hp_dvd_1)
    have := hp.two_le; omega

/-- Helper: if `p ^ (2 * k * v + v + 1)` does not divide `|a₁ - a₂| * b^(2*k)` (wait: `p^(v+1) ∤ |a₁-a₂|`)
then shifting by multiples of `b^(2*k + 2)` preserves `p ^ ((2*k + 1)*v + 1) ∤ |R₁ - R₂|`. -/
lemma not_padic_dvd_lift (b : ℕ) (hb : 2 ≤ b) (p k : ℕ) (hp : p.Prime) (hpb : p ∣ b)
    (r a₁ a₂ s₁ s₂ : ℕ)
    (ha : ¬(p ^ (b.factorization p + 1) ∣ Int.natAbs ((a₁ : ℤ) - (a₂ : ℤ)))) :
    ¬(p ^ ((2 * k + 1) * b.factorization p + 1) ∣
      Int.natAbs (((r + a₁ * b ^ (2 * k) + s₁ * b ^ (2 * k + 2) : ℕ) : ℤ) -
                  ((r + a₂ * b ^ (2 * k) + s₂ * b ^ (2 * k + 2) : ℕ) : ℤ))) := by
  intro hdvd
  set v := b.factorization p
  have hb_ne : b ≠ 0 := by omega
  have hv_pos : 1 ≤ v := by
    have hmem : p ∈ b.primeFactors := Nat.mem_primeFactors.2 ⟨hp, hpb, hb_ne⟩
    have hne : v ≠ 0 := Finsupp.mem_support_iff.1 hmem
    omega
  have hp_pow_b : p ^ v ∣ b := Nat.ordProj_dvd b p
  have hdvdZ : ((p ^ ((2 * k + 1) * v + 1) : ℕ) : ℤ) ∣
      ((a₁ : ℤ) - (a₂ : ℤ)) * ((b ^ (2 * k) : ℕ) : ℤ) +
      ((s₁ : ℤ) - (s₂ : ℤ)) * ((b ^ (2 * k + 2) : ℕ) : ℤ) := by
    have h1 := Int.natCast_dvd.2 hdvd
    have hrew : ((r + a₁ * b ^ (2 * k) + s₁ * b ^ (2 * k + 2) : ℕ) : ℤ) -
                ((r + a₂ * b ^ (2 * k) + s₂ * b ^ (2 * k + 2) : ℕ) : ℤ) =
        ((a₁ : ℤ) - (a₂ : ℤ)) * ((b ^ (2 * k) : ℕ) : ℤ) +
        ((s₁ : ℤ) - (s₂ : ℤ)) * ((b ^ (2 * k + 2) : ℕ) : ℤ) := by push_cast; ring
    rwa [hrew] at h1
  have hdvd_hi : ((p ^ ((2 * k + 1) * v + 1) : ℕ) : ℤ) ∣
      ((s₁ : ℤ) - (s₂ : ℤ)) * ((b ^ (2 * k + 2) : ℕ) : ℤ) := by
    have h1 : p ^ ((2 * k + 2) * v) ∣ b ^ (2 * k + 2) := by
      rw [pow_mul']; exact pow_dvd_pow_of_dvd hp_pow_b (2 * k + 2)
    have h2 : p ^ ((2 * k + 1) * v + 1) ∣ p ^ ((2 * k + 2) * v) :=
      Nat.pow_dvd_pow p (by nlinarith)
    exact dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.2 (h2.trans h1)) _
  have hdvd_lo : ((p ^ ((2 * k + 1) * v + 1) : ℕ) : ℤ) ∣
      ((a₁ : ℤ) - (a₂ : ℤ)) * ((b ^ (2 * k) : ℕ) : ℤ) := by
    have hsub := dvd_sub hdvdZ hdvd_hi
    simpa only [add_sub_cancel_right] using hsub
  have hdvd_nat : p ^ ((2 * k + 1) * v + 1) ∣ Int.natAbs ((a₁ : ℤ) - (a₂ : ℤ)) * b ^ (2 * k) := by
    have := Int.natAbs_dvd_natAbs.2 hdvd_lo
    simpa only [Int.natAbs_natCast, Int.natAbs_mul] using this
  have ha_ne : Int.natAbs ((a₁ : ℤ) - (a₂ : ℤ)) ≠ 0 := by
    intro h0; exact ha (by rw [h0]; exact dvd_zero _)
  have hfac := (hp.pow_dvd_iff_le_factorization (mul_ne_zero ha_ne (pow_ne_zero _ hb_ne))).1 hdvd_nat
  rw [Nat.factorization_mul ha_ne (pow_ne_zero _ hb_ne), Finsupp.add_apply,
      Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hfac
  have ha_le : v + 1 ≤ (Int.natAbs ((a₁ : ℤ) - (a₂ : ℤ))).factorization p := by
    dsimp only [v] at hfac ⊢; nlinarith
  exact ha ((hp.pow_dvd_iff_le_factorization ha_ne).2 ha_le)

/-- Iterated `p`-adic 2-level branching: for every `k ≥ 1`, produces a `Finset ℕ` of size `2 ^ k`
inside `range (b ^ (2 * k))` with nonzero `chainWeight` and pairwise `p`-adic separation
`¬(p ^ ((2 * k - 1) * b.factorization p + 1) ∣ Int.natAbs (R₁ - R₂))` for every prime `p ∣ b`! -/
lemma exists_padic_branch_set (b : ℕ) (hb : 2 ≤ b) (γ : ℝ)
    (hγ : ∀ n : ℤ, ((b : ℝ) - 1) * γ ≠ (n : ℝ)) :
    ∀ k : ℕ, 1 ≤ k → ∀ x : ℝ,
      ∃ S : Finset ℕ, S ⊆ range (b ^ (2 * k)) ∧ S.card = 2 ^ k ∧
        (∀ R ∈ S, chainWeight b γ (2 * k) x R ≠ 0) ∧
        (∀ R₁ ∈ S, ∀ R₂ ∈ S, R₁ ≠ R₂ →
          ∀ p : ℕ, p.Prime → p ∣ b →
            ¬(p ^ ((2 * k - 1) * b.factorization p + 1) ∣ Int.natAbs ((R₁ : ℤ) - (R₂ : ℤ)))) := by
  intro k
  induction k with
  | zero => intro h; omega
  | succ k ih =>
    intro _ x
    by_cases hk0 : k = 0
    · subst hk0
      rcases two_level_branching_padic b hb γ hγ x with ⟨a₁, ha₁, a₂, ha₂, hne, hw1, hw2, hpad⟩
      refine ⟨{a₁, a₂}, ?_, Finset.card_pair hne, ?_, ?_⟩
      · intro R hR; simp only [mem_insert, mem_singleton] at hR
        rcases hR with rfl | rfl <;> assumption
      · intro R hR; simp only [mem_insert, mem_singleton] at hR
        rcases hR with rfl | rfl <;> assumption
      · intro R₁ hR₁ R₂ hR₂ hRne p hp hpb
        simp only [mem_insert, mem_singleton] at hR₁ hR₂
        have heq_exp : (2 * 1 - 1) * b.factorization p + 1 = b.factorization p + 1 := by ring
        rw [heq_exp]
        rcases hR₁ with rfl | rfl <;> rcases hR₂ with rfl | rfl
        · exact absurd rfl hRne
        · exact hpad p hp hpb
        · have hcomm : Int.natAbs ((R₁ : ℤ) - (R₂ : ℤ)) = Int.natAbs ((R₂ : ℤ) - (R₁ : ℤ)) := by omega
          rw [hcomm]; exact hpad p hp hpb
        · exact absurd rfl hRne
    · have hk1 : 1 ≤ k := by omega
      rcases ih hk1 x with ⟨S, hS_sub, hS_card, hS_nz, hS_pad⟩
      have hbranch : ∀ r : ℕ, ∃ p : ℕ × ℕ,
          p.1 ∈ range (b ^ 2) ∧ p.2 ∈ range (b ^ 2) ∧ p.1 ≠ p.2 ∧
          chainWeight b γ 2 ((x + (r : ℝ)) / ((b ^ (2 * k) : ℕ) : ℝ)) p.1 ≠ 0 ∧
          chainWeight b γ 2 ((x + (r : ℝ)) / ((b ^ (2 * k) : ℕ) : ℝ)) p.2 ≠ 0 ∧
          (∀ q : ℕ, q.Prime → q ∣ b → ¬(q ^ (b.factorization q + 1) ∣ Int.natAbs ((p.1 : ℤ) - (p.2 : ℤ)))) := by
        intro r
        rcases two_level_branching_padic b hb γ hγ ((x + (r : ℝ)) / ((b ^ (2 * k) : ℕ) : ℝ)) with
          ⟨a₁, ha₁, a₂, ha₂, hne, hw1, hw2, hpad⟩
        exact ⟨(a₁, a₂), ha₁, ha₂, hne, hw1, hw2, hpad⟩
      choose f hf1 hf2 hfne hfw1 hfw2 hfpad using hbranch
      let g : ℕ × Bool → ℕ := fun p => p.1 + (if p.2 then (f p.1).2 else (f p.1).1) * b ^ (2 * k)
      have hbpos : 0 < b := by omega
      have hb2k_pos : 0 < b ^ (2 * k) := pow_pos hbpos (2 * k)
      have hinj : Set.InjOn g (S ×ˢ (Finset.univ : Finset Bool) : Finset (ℕ × Bool)) := by
        intro p₁ hp₁ p₂ hp₂ heq
        rcases Finset.mem_product.1 hp₁ with ⟨hp1S, _⟩
        rcases Finset.mem_product.1 hp₂ with ⟨hp2S, _⟩
        have hr1 := mem_range.1 (hS_sub hp1S)
        have hr2 := mem_range.1 (hS_sub hp2S)
        have hmod := congrArg (· % b ^ (2 * k)) heq
        dsimp only [g] at hmod heq
        rw [add_comm p₁.1, mul_comm _ (b ^ (2 * k)), Nat.mul_add_mod, Nat.mod_eq_of_lt hr1,
            add_comm p₂.1, mul_comm _ (b ^ (2 * k)), Nat.mul_add_mod, Nat.mod_eq_of_lt hr2] at hmod
        have h1 : p₁.1 = p₂.1 := hmod
        have h2 : (if p₁.2 then (f p₁.1).2 else (f p₁.1).1) * b ^ (2 * k) =
                  (if p₂.2 then (f p₂.1).2 else (f p₂.1).1) * b ^ (2 * k) := by omega
        have h3 := Nat.eq_of_mul_eq_mul_right hb2k_pos h2
        rw [h1] at h3
        have hb_eq : p₁.2 = p₂.2 := by
          rcases h1b : p₁.2 with _ | _ <;> rcases h2b : p₂.2 with _ | _
          · rfl
          · simp only [h1b, h2b, Bool.false_eq_true, ↓reduceIte] at h3; exact absurd h3 (hfne p₂.1)
          · simp only [h1b, h2b, Bool.false_eq_true, ↓reduceIte] at h3; exact absurd h3.symm (hfne p₂.1)
          · rfl
        exact Prod.ext h1 hb_eq
      set T : Finset ℕ := (S ×ˢ (Finset.univ : Finset Bool)).image g
      refine ⟨T, ?_, ?_, ?_, ?_⟩
      · intro R hR
        rcases mem_image.1 hR with ⟨⟨r, fl⟩, hmem, rfl⟩
        rcases Finset.mem_product.1 hmem with ⟨hrS, _⟩
        have hr_lt := mem_range.1 (hS_sub hrS)
        set a := if fl then (f r).2 else (f r).1
        have ha_lt : a < b ^ 2 := by
          dsimp only [a]; cases fl <;> simp only [Bool.false_eq_true, ↓reduceIte]
          · exact mem_range.1 (hf1 r)
          · exact mem_range.1 (hf2 r)
        rw [mem_range, show b ^ (2 * (k + 1)) = b ^ (2 * k) * b ^ 2 by ring]
        dsimp only [g]
        calc r + a * b ^ (2 * k) < b ^ (2 * k) + a * b ^ (2 * k) := Nat.add_lt_add_right hr_lt _
          _ = (a + 1) * b ^ (2 * k) := by ring
          _ ≤ b ^ 2 * b ^ (2 * k) := Nat.mul_le_mul_right _ ha_lt
          _ = b ^ (2 * k) * b ^ 2 := mul_comm _ _
      · rw [Finset.card_image_of_injOn hinj, Finset.card_product, hS_card,
            Finset.card_univ, Fintype.card_bool, pow_succ]
      · intro R hR
        rcases mem_image.1 hR with ⟨⟨r, fl⟩, hmem, rfl⟩
        rcases Finset.mem_product.1 hmem with ⟨hrS, _⟩
        set a := if fl then (f r).2 else (f r).1
        have haw : chainWeight b γ 2 ((x + (r : ℝ)) / ((b ^ (2 * k) : ℕ) : ℝ)) a ≠ 0 := by
          dsimp only [a]; cases fl <;> simp only [Bool.false_eq_true, ↓reduceIte]
          · exact hfw1 r
          · exact hfw2 r
        dsimp only [g]
        rw [show 2 * (k + 1) = 2 * k + 2 by omega, chainWeight_add_split b hb γ (2 * k) 2 x r a]
        exact mul_ne_zero (hS_nz r hrS) (by simpa only [Nat.cast_pow] using haw)
      · intro R₁ hR₁ R₂ hR₂ hRne p hp hpb
        rcases mem_image.1 hR₁ with ⟨⟨r₁, fl₁⟩, hm₁, rfl⟩
        rcases mem_image.1 hR₂ with ⟨⟨r₂, fl₂⟩, hm₂, rfl⟩
        rcases Finset.mem_product.1 hm₁ with ⟨hr1S, _⟩
        rcases Finset.mem_product.1 hm₂ with ⟨hr2S, _⟩
        set v := b.factorization p
        have hv_pos : 1 ≤ v := by
          have hmem : p ∈ b.primeFactors := Nat.mem_primeFactors.2 ⟨hp, hpb, by omega⟩
          have hne : v ≠ 0 := Finsupp.mem_support_iff.1 hmem
          omega
        by_cases hreq : r₁ = r₂
        · subst hreq
          have hfl_ne : fl₁ ≠ fl₂ := fun h => hRne (by rw [h])
          have hpad := hfpad r₁ p hp hpb
          have hkey := not_padic_dvd_lift b hb p k hp hpb r₁
            (if fl₁ then (f r₁).2 else (f r₁).1) (if fl₂ then (f r₁).2 else (f r₁).1) 0 0 (by
              rcases h1 : fl₁ with _ | _ <;> rcases h2 : fl₂ with _ | _
              · exact absurd (h1.trans h2.symm) hfl_ne
              · simpa only [Bool.false_eq_true, ↓reduceIte] using hpad
              · simpa only [Bool.false_eq_true, ↓reduceIte,
                  show Int.natAbs (((f r₁).2 : ℤ) - ((f r₁).1 : ℤ)) = Int.natAbs (((f r₁).1 : ℤ) - ((f r₁).2 : ℤ)) by omega] using hpad
              · exact absurd (h1.trans h2.symm) hfl_ne)
          have hrew : (2 * (k + 1) - 1) * v + 1 = (2 * k + 1) * v + 1 := by
            have : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
            rw [this]
          rw [hrew]
          simpa only [zero_mul, add_zero, g] using hkey
        · -- `r₁ ≠ r₂`: `g(r₁, fl₁) - g(r₂, fl₂) ≡ r₁ - r₂ (mod b^(2k))`!
          intro hdvd
          have h1 : p ^ ((2 * k - 1) * v + 1) ∣ p ^ ((2 * (k + 1) - 1) * v + 1) :=
            Nat.pow_dvd_pow p (by have hle : 2 * k - 1 ≤ 2 * (k + 1) - 1 := (by omega)
                                  nlinarith)
          have hdvd_small : p ^ ((2 * k - 1) * v + 1) ∣ Int.natAbs ((g (r₁, fl₁) : ℤ) - (g (r₂, fl₂) : ℤ)) :=
            h1.trans hdvd
          have hdvdZ : ((p ^ ((2 * k - 1) * v + 1) : ℕ) : ℤ) ∣ (g (r₁, fl₁) : ℤ) - (g (r₂, fl₂) : ℤ) :=
            Int.natCast_dvd.2 hdvd_small
          have hp_pow_b : p ^ v ∣ b := Nat.ordProj_dvd b p
          have hhi_dvd : ((p ^ ((2 * k - 1) * v + 1) : ℕ) : ℤ) ∣
              (((if fl₁ then (f r₁).2 else (f r₁).1 : ℕ) : ℤ) -
               ((if fl₂ then (f r₂).2 else (f r₂).1 : ℕ) : ℤ)) * ((b ^ (2 * k) : ℕ) : ℤ) := by
            have ha : p ^ (2 * k * v) ∣ b ^ (2 * k) := by
              rw [pow_mul']; exact pow_dvd_pow_of_dvd hp_pow_b (2 * k)
            have hb' : p ^ ((2 * k - 1) * v + 1) ∣ p ^ (2 * k * v) := by
              refine Nat.pow_dvd_pow p ?_
              have : 2 * k = (2 * k - 1) + 1 := by omega
              nlinarith
            exact dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.2 (hb'.trans ha)) _
          have hr_dvdZ : ((p ^ ((2 * k - 1) * v + 1) : ℕ) : ℤ) ∣ (r₁ : ℤ) - (r₂ : ℤ) := by
            have hrew : (r₁ : ℤ) - (r₂ : ℤ) = ((g (r₁, fl₁) : ℤ) - (g (r₂, fl₂) : ℤ)) -
                (((if fl₁ then (f r₁).2 else (f r₁).1 : ℕ) : ℤ) -
                 ((if fl₂ then (f r₂).2 else (f r₂).1 : ℕ) : ℤ)) * ((b ^ (2 * k) : ℕ) : ℤ) := by
              dsimp only [g]; push_cast; ring
            rw [hrew]; exact dvd_sub hdvdZ hhi_dvd
          exact hS_pad r₁ hr1S r₂ hr2S hreq p hp hpb
            (by simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.2 hr_dvdZ)

/-! ### Exact DFT Rigidity & Binary Phase Locking -/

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
    push_cast; congr 1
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
    simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a₂ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [mul_assoc, ← e_add]; congr 2; push_cast; ring
  rw [hswap]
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
        rw [hkb]; simp only [Int.cast_natCast]
        have hterm : ∀ d ∈ range b, e (((b : ℝ) * (d : ℝ)) / (b : ℝ)) = 1 := by
          intro d _; have hbR : (b : ℝ) ≠ 0 := by positivity
          rw [mul_div_cancel_left₀ _ hbR, show (d : ℝ) = ((d : ℤ) : ℝ) by push_cast; rfl, e_int]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_range]
    · by_cases hkl : k < (b : ℤ)
      · exact sum_e_div_eq_zero b hbpos k (by dsimp only [k]; omega) (by rw [abs_lt]; dsimp only [k]; omega)
      · have hshift : ∀ d : ℕ, e (((k : ℝ) * (d : ℝ)) / (b : ℝ)) =
            e ((((k - (b : ℤ) : ℤ) : ℝ) * (d : ℝ)) / (b : ℝ)) := by
          intro d; have hbR : (b : ℝ) ≠ 0 := by positivity
          rw [show ((k : ℝ) * (d : ℝ)) / (b : ℝ) =
              (((k - (b : ℤ) : ℤ) : ℝ) * (d : ℝ)) / (b : ℝ) + ((d : ℤ) : ℝ) by
                push_cast; field_simp [hbR]; ring, e_add, e_int, mul_one]
        simp_rw [hshift]
        exact sum_e_div_eq_zero b hbpos (k - (b : ℤ)) (by dsimp only [k]; omega)
          (by rw [abs_lt]; dsimp only [k]; omega)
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
      intro a₁ ha₁; have ha1 := mem_range.1 ha₁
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
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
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
  congr 1; field_simp [hbC]

lemma phi_sq_dft_norm_sq (b : ℕ) (hb : 2 ≤ b) (γ θ : ℝ) (j : ℕ) (hj1 : 1 ≤ j) (hjb : j < b) :
    (b : ℝ) ^ 2 * ‖∑ d ∈ range b, ((phi b γ (θ + (d : ℝ) / (b : ℝ)) ^ 2 : ℝ) : ℂ) *
        e (((j : ℝ) * (d : ℝ)) / (b : ℝ))‖ ^ 2 =
      (b : ℝ) ^ 2 - 2 * (j : ℝ) * ((b - j : ℕ) : ℝ) * (1 - Real.cos (2 * Real.pi * (b : ℝ) * (γ - θ))) := by
  rw [phi_sq_dft_formula b hb γ θ j hj1 hjb]
  rw [norm_mul, norm_inv, Complex.norm_natCast, mul_pow, inv_pow, ← mul_assoc,
    mul_inv_cancel₀ (by positivity), one_mul]
  set A : ℝ := ((b - j : ℕ) : ℝ); set B : ℝ := (j : ℝ)
  set z₁ : ℂ := e ((j : ℝ) * (γ - θ)); set z₂ : ℂ := e (-(((b - j : ℕ) : ℝ)) * (γ - θ))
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
    rw [Nat.cast_sub hjb.le]; ring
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
  have hAB : A + B = (b : ℝ) := by dsimp only [A, B]; rw [Nat.cast_sub hjb.le]; ring
  nlinarith

lemma unit_circle_map_inj (b : ℕ) (hb : 3 ≤ b) (z w : ℂ) (hz : ‖z‖ = 1) (hw : ‖w‖ = 1)
    (heq : ((b - 1 : ℕ) : ℂ) * z + z⁻¹ ^ (b - 1) = ((b - 1 : ℕ) : ℂ) * w + w⁻¹ ^ (b - 1)) :
    z = w := by
  by_contra hne
  have hz0 : z ≠ 0 := fun h => by rw [h, norm_zero] at hz; norm_num at hz
  have hw0 : w ≠ 0 := fun h => by rw [h, norm_zero] at hw; norm_num at hw
  have hsub : ((b - 1 : ℕ) : ℂ) * (z - w) = w⁻¹ ^ (b - 1) - z⁻¹ ^ (b - 1) := by linear_combination heq
  have hfac : w⁻¹ ^ (b - 1) - z⁻¹ ^ (b - 1) =
      (z - w) * ((z * w)⁻¹ ^ (b - 1) * ∑ k ∈ range (b - 1), z ^ k * w ^ (b - 2 - k)) := by
    have hgeom : (z - w) * ∑ k ∈ range (b - 1), z ^ k * w ^ (b - 2 - k) = z ^ (b - 1) - w ^ (b - 1) := by
      have h2 := geom_sum₂_mul z w (b - 1); rw [mul_comm]; exact h2
    calc w⁻¹ ^ (b - 1) - z⁻¹ ^ (b - 1)
        = (z * w)⁻¹ ^ (b - 1) * (z ^ (b - 1) - w ^ (b - 1)) := by
            rw [mul_inv, mul_pow, mul_sub, mul_comm (z⁻¹ ^ (b - 1)) (w⁻¹ ^ (b - 1)),
              mul_assoc, ← mul_pow, inv_mul_cancel₀ hz0, one_pow, mul_one,
              mul_comm (w⁻¹ ^ (b - 1)), mul_assoc, ← mul_pow, inv_mul_cancel₀ hw0, one_pow, mul_one]
      _ = (z * w)⁻¹ ^ (b - 1) * ((z - w) * ∑ k ∈ range (b - 1), z ^ k * w ^ (b - 2 - k)) := by rw [← hgeom]
      _ = _ := by ring
  rw [hfac] at hsub
  have hcancel : ((b - 1 : ℕ) : ℂ) = (z * w)⁻¹ ^ (b - 1) * ∑ k ∈ range (b - 1), z ^ k * w ^ (b - 2 - k) :=
    mul_left_cancel₀ (sub_ne_zero.2 hne) (by linear_combination hsub)
  have hnorm_sum : ‖∑ k ∈ range (b - 1), z ^ k * w ^ (b - 2 - k)‖ = ((b - 1 : ℕ) : ℝ) := by
    have hn := congrArg norm hcancel
    rw [Complex.norm_natCast, norm_mul, norm_pow, norm_inv, norm_mul, hz, hw, mul_one, inv_one,
      one_pow, one_mul] at hn; exact hn.symm
  have hb1 : 2 ≤ b - 1 := by omega
  have hsplit : ∑ k ∈ range (b - 1), z ^ k * w ^ (b - 2 - k) =
      (w ^ (b - 2) + z * w ^ (b - 3)) + ∑ k ∈ Ico 2 (b - 1), z ^ k * w ^ (b - 2 - k) := by
    rw [← Finset.sum_sdiff (range_mono hb1)]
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
    have hcast : ((b - 1 - 2 : ℕ) : ℝ) = ((b - 1 : ℕ) : ℝ) - 2 := by rw [Nat.cast_sub hb1]; norm_num
    linarith
  have hzw_norm : 2 ≤ ‖1 + z * w⁻¹‖ := by
    have h1 : w ^ (b - 2) + z * w ^ (b - 3) = w ^ (b - 2) * (1 + z * w⁻¹) := by
      have hpow : w ^ (b - 2) = w ^ (b - 3) * w := by rw [← pow_succ]; congr 1; omega
      rw [mul_add, mul_one, hpow, mul_assoc, mul_left_comm w, mul_inv_cancel₀ hw0, mul_one]; ring
    rw [h1, norm_mul, norm_pow, hw, one_pow, one_mul] at hpair_ge; exact hpair_ge
  set u : ℂ := z * w⁻¹
  have hu1 : ‖u‖ = 1 := by dsimp only [u]; rw [norm_mul, norm_inv, hz, hw, inv_one, mul_one]
  have hnorm_sq : ‖1 + u‖ ^ 2 = 2 + 2 * u.re := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hu_sq : u.re * u.re + u.im * u.im = 1 := by
      have := Complex.normSq_eq_norm_sq u; rw [Complex.normSq_apply, hu1, one_pow] at this; exact this
    simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, zero_add]; nlinarith
  have hre_le : u.re ≤ 1 := by have := Complex.re_le_norm u; rw [hu1] at this; exact this
  have hre_eq : u.re = 1 := by nlinarith
  have him_eq : u.im = 0 := by
    have hu_sq : u.re * u.re + u.im * u.im = 1 := by
      have := Complex.normSq_eq_norm_sq u; rw [Complex.normSq_apply, hu1, one_pow] at this; exact this
    nlinarith
  have hu_eq : u = 1 := Complex.ext hre_eq him_eq
  exact hne (by dsimp only [u] at hu_eq; calc z = z * w⁻¹ * w := by field_simp [hw0]
    _ = 1 * w := by rw [hu_eq]
    _ = w := one_mul w)

theorem phi_eq_all_digits_forces_phase (b : ℕ) (hb : 3 ≤ b) (γ u v : ℝ) (α : ℕ)
    (hcop : Nat.Coprime α b) (hnondeg : ∀ n : ℤ, (b : ℝ) * (γ - u) ≠ (n : ℝ))
    (heq : ∀ d ∈ range b, phi b γ (u + (d : ℝ) / (b : ℝ)) =
      phi b γ (v + ((α * d : ℕ) : ℝ) / (b : ℝ))) :
    (α % b = 1 ∧ ∃ n : ℤ, u - v = (n : ℝ)) ∨
    (α % b = b - 1 ∧ ∃ n : ℤ, u + v - 2 * γ = (n : ℝ)) := by
  have hbpos : 0 < b := by omega
  have hb2 : 2 ≤ b := by omega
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
    by_contra h0
    have hβ0 : β = 0 := by omega
    rw [hβ0, mul_zero, Nat.zero_mod] at hαβ; omega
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
      rw [heq d hd]; set q := (α * d) / b
      have hdiv : α * d = b * q + (α * d) % b := (Nat.div_add_mod (α * d) b).symm
      have hbR : (b : ℝ) ≠ 0 := by positivity
      have harg : v + ((α * d : ℕ) : ℝ) / (b : ℝ) =
          (v + (((α * d) % b : ℕ) : ℝ) / (b : ℝ)) + ((q : ℤ) : ℝ) := by
        conv_lhs => rw [hdiv]
        push_cast; field_simp [hbR]; ring
      rw [harg, phi_periodic]
    rw [hphi_d]; congr 1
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
      have hmR : ((j * d : ℕ) : ℝ) - ((k * ((α * d) % b) : ℕ) : ℝ) = (b : ℝ) * (m : ℝ) := by exact_mod_cast hm
      push_cast at hmR; field_simp [hbR]; linarith
    rw [harg, e_add, e_int, mul_one]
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
      rcases (e_eq_one_iff _).1 he1 with ⟨n, hn⟩; exact hnondeg n hn
    linarith
  have hB_ge : 0 ≤ B := by dsimp only [B]; linarith [Real.cos_le_one (2 * Real.pi * (b : ℝ) * (γ - v))]
  have heq1 : ((b - 1 : ℕ) : ℝ) * A = (β : ℝ) * ((b - β : ℕ) : ℝ) * B := by
    have hd1 := hdft_eq 1 (by omega) (by omega)
    simp only [one_mul, Nat.mod_eq_of_lt hβ_lt] at hd1
    have hn1 := phi_sq_dft_norm_sq b hb2 γ u 1 (by omega) (by omega)
    have hn2 := phi_sq_dft_norm_sq b hb2 γ v β hβ1 hβ_lt
    rw [hd1] at hn1
    have hnorm_eq : (b : ℝ) ^ 2 - 2 * ((1 : ℕ) : ℝ) * ((b - 1 : ℕ) : ℝ) * A =
        (b : ℝ) ^ 2 - 2 * (β : ℝ) * ((b - β : ℕ) : ℝ) * B := by dsimp only [A, B]; exact hn1.symm.trans hn2
    norm_num at hnorm_eq; linarith
  set j₀ := α % b
  have hj0_lt : j₀ < b := Nat.mod_lt α hbpos
  have hj0_1 : 1 ≤ j₀ := by
    by_contra h0; have hj00 : j₀ = 0 := by omega
    have h1 := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero hj00) (dvd_refl b)
    rw [hcop.gcd_eq_one] at h1; have := Nat.le_of_dvd (by omega) h1; omega
  have hj0β : (j₀ * β) % b = 1 := by
    have hαβ_mod : α * β ≡ 1 [MOD b] := by rw [Nat.ModEq, Nat.mod_eq_of_lt (by omega : 1 < b)]; exact hαβ
    have h2 : j₀ * β ≡ 1 [MOD b] := (Nat.ModEq.mul_right β (Nat.mod_modEq α b)).trans hαβ_mod
    rw [Nat.ModEq, Nat.mod_eq_of_lt (by omega : 1 < b)] at h2; exact h2
  have heq2 : (j₀ : ℝ) * ((b - j₀ : ℕ) : ℝ) * A = ((b - 1 : ℕ) : ℝ) * B := by
    have hd2 := hdft_eq j₀ hj0_1 hj0_lt; dsimp only at hd2; rw [hj0β] at hd2
    have hn1 := phi_sq_dft_norm_sq b hb2 γ u j₀ hj0_1 hj0_lt
    have hn2 := phi_sq_dft_norm_sq b hb2 γ v 1 (by omega) (by omega)
    rw [hd2] at hn1
    have hnorm_eq : (b : ℝ) ^ 2 - 2 * (j₀ : ℝ) * ((b - j₀ : ℕ) : ℝ) * A =
        (b : ℝ) ^ 2 - 2 * ((1 : ℕ) : ℝ) * ((b - 1 : ℕ) : ℝ) * B := by dsimp only [A, B]; exact hn1.symm.trans hn2
    norm_num at hnorm_eq; linarith
  have hq_ge : ∀ k : ℕ, 1 ≤ k → k < b → ((b - 1 : ℕ) : ℝ) ≤ (k : ℝ) * ((b - k : ℕ) : ℝ) := by
    intro k hk1 hkb
    rw [Nat.cast_sub hkb.le, Nat.cast_sub (by omega : 1 ≤ b)]
    have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    have hkb1R : (k : ℝ) ≤ (b : ℝ) - 1 := by
      have : (k : ℝ) ≤ ((b - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : k ≤ b - 1)
      rw [Nat.cast_sub (by omega : 1 ≤ b)] at this; norm_num at this; linarith
    norm_num; nlinarith
  have hbm1_pos : (0 : ℝ) < ((b - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < b - 1)
  have hAB : A = B := by
    have h1 : ((b - 1 : ℕ) : ℝ) * B ≤ ((b - 1 : ℕ) : ℝ) * A := by
      rw [heq1]; exact mul_le_mul_of_nonneg_right (hq_ge β hβ1 hβ_lt) hB_ge
    have h2 : ((b - 1 : ℕ) : ℝ) * A ≤ ((b - 1 : ℕ) : ℝ) * B := by
      rw [← heq2]; exact mul_le_mul_of_nonneg_right (hq_ge j₀ hj0_1 hj0_lt) hA_pos.le
    nlinarith
  have hβ_eq : (β : ℝ) * ((b - β : ℕ) : ℝ) = ((b - 1 : ℕ) : ℝ) := by rw [← hAB] at heq1; nlinarith
  have hβ_cases : β = 1 ∨ β = b - 1 := by
    have h1 : ((b - β : ℕ) : ℝ) = (b : ℝ) - (β : ℝ) := Nat.cast_sub hβ_lt.le
    have h2 : ((b - 1 : ℕ) : ℝ) = (b : ℝ) - 1 := Nat.cast_sub (by omega)
    rw [h1, h2] at hβ_eq
    have hfac : ((β : ℝ) - 1) * ((b : ℝ) - 1 - (β : ℝ)) = 0 := by linarith
    rcases mul_eq_zero.1 hfac with h | h
    · left; exact_mod_cast (by linarith : (β : ℝ) = 1)
    · right; have : (β : ℝ) = ((b - 1 : ℕ) : ℝ) := by rw [h2]; linarith
      exact_mod_cast this
  have hd1 := hdft_eq 1 (by omega) (by omega)
  simp only [one_mul, Nat.mod_eq_of_lt hβ_lt] at hd1
  rw [phi_sq_dft_formula b hb2 γ u 1 (by omega) (by omega),
      phi_sq_dft_formula b hb2 γ v β hβ1 hβ_lt] at hd1
  have hcore := mul_left_cancel₀ (inv_ne_zero (Nat.cast_ne_zero.2 hbpos.ne')) hd1
  rcases hβ_cases with hβ1' | hβbm1
  · left
    have hj0_eq1 : α % b = 1 := by
      have h1 : j₀ * 1 % b = 1 := by rwa [hβ1'] at hj0β
      rw [mul_one, Nat.mod_eq_of_lt hj0_lt] at h1; exact h1
    refine ⟨hj0_eq1, ?_⟩
    rw [hβ1'] at hcore; simp only [Nat.cast_one, one_mul] at hcore
    have hrew1 : e (-(((b - 1 : ℕ) : ℝ)) * (γ - u)) = (e (γ - u))⁻¹ ^ (b - 1) := by
      rw [← e_neg, e_pow_nat]; congr 1; ring
    have hrew2 : e (-(((b - 1 : ℕ) : ℝ)) * (γ - v)) = (e (γ - v))⁻¹ ^ (b - 1) := by
      rw [← e_neg, e_pow_nat]; congr 1; ring
    rw [hrew1, hrew2] at hcore
    have hzw := unit_circle_map_inj b hb (e (γ - u)) (e (γ - v)) (norm_e _) (norm_e _) hcore
    have he1 : e (v - u) = 1 := by
      rw [show v - u = (γ - u) - (γ - v) by ring, e_sub, hzw, Complex.mul_conj,
        Complex.normSq_eq_norm_sq, norm_e]; norm_num
    rcases (e_eq_one_iff _).1 he1 with ⟨n, hn⟩; exact ⟨-n, by push_cast; linarith⟩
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
    have hneg1 : e (-1 * (γ - v)) = e (-(γ - v)) := by congr 1; ring
    rw [hrew1, hrew2, hneg1] at hcore
    have hcore' : ((b - 1 : ℕ) : ℂ) * e (γ - u) + (e (γ - u))⁻¹ ^ (b - 1) =
        ((b - 1 : ℕ) : ℂ) * e (-(γ - v)) + (e (-(γ - v)))⁻¹ ^ (b - 1) := by linear_combination hcore
    have hzw := unit_circle_map_inj b hb (e (γ - u)) (e (-(γ - v))) (norm_e _) (norm_e _) hcore'
    have he1 : e (2 * γ - u - v) = 1 := by
      rw [show 2 * γ - u - v = (γ - u) - (-(γ - v)) by ring, e_sub, hzw, Complex.mul_conj,
        Complex.normSq_eq_norm_sq, norm_e]; norm_num
    rcases (e_eq_one_iff _).1 he1 with ⟨n, hn⟩; exact ⟨-n, by push_cast; linarith⟩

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
  · right; rw [Real.sin_eq_zero_iff] at h1; rcases h1 with ⟨n, hn⟩
    exact ⟨-n, by push_cast; have := mul_left_cancel₀ Real.pi_ne_zero (by linarith : Real.pi * (2 * γ - u - v) = Real.pi * (n : ℝ)); linarith⟩
  · left; rw [Real.sin_eq_zero_iff] at h2; rcases h2 with ⟨n, hn⟩
    exact ⟨n, mul_left_cancel₀ Real.pi_ne_zero (by linarith)⟩

/-! ### Fourier Factorization & Shifted Overlap Contraction -/

lemma fourierCoeff_mod (b : ℕ) (γ : ℝ) (L h k : ℕ) :
    fourierCoeff b γ L (h + k * b ^ L) = fourierCoeff b γ L h := by
  unfold fourierCoeff
  refine congrArg (HMul.hMul _) (Finset.sum_congr rfl fun u hu => ?_)
  by_cases hb0 : b = 0
  · subst hb0; rcases L with _ | L
    · have hu0 : u = 0 := by simpa using hu
      subst hu0; simp
    · simp at hu
  · have hbL : (b : ℝ) ^ L ≠ 0 := by positivity
    have harg : γ * (sb b (u : ℤ) : ℝ) - ((u * (h + k * b ^ L) : ℕ) : ℝ) / (b ^ L : ℝ) =
        (γ * (sb b (u : ℤ) : ℝ) - ((u * h : ℕ) : ℝ) / (b ^ L : ℝ)) +
          ((-(u * k : ℤ) : ℤ) : ℝ) := by push_cast; field_simp [hbL]; ring
    rw [harg, e_add, e_int, mul_one]

lemma fourierCoeff_zero (b : ℕ) (γ : ℝ) (h : ℕ) : fourierCoeff b γ 0 h = 1 := by
  unfold fourierCoeff; simp [sb, e_zero]

lemma norm_fourierCoeff_succ (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (L h : ℕ) :
    ‖fourierCoeff b γ (L + 1) h‖ =
      ‖fourierCoeff b γ L (h % b ^ L)‖ * phi b γ ((h : ℝ) / ((b ^ (L + 1) : ℕ) : ℝ)) := by
  have hbpos : 0 < b := by omega
  have hbR : (b : ℝ) ≠ 0 := by positivity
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
      intro d hd u₁ _; have hd_lt := mem_range.1 hd
      have hsb : sb b ((d + u₁ * b : ℕ) : ℤ) = d + sb b (u₁ : ℤ) := by
        rw [sb_div_mod b (d + u₁ * b) hb]
        rw [show (d + u₁ * b) % b = d by rw [add_comm, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hd_lt]]
        rw [show (d + u₁ * b) / b = u₁ by rw [add_comm, mul_comm, Nat.mul_add_div hbpos, Nat.div_eq_of_lt hd_lt, add_zero]]
      rw [hsb, ← e_add]; congr 1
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
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u₁ hu₁ => hterm d hd u₁ hu₁
      rw [h1, ← Finset.sum_mul, mul_comm]
    rw [hsum, show ((b : ℂ) ^ (L + 1))⁻¹ = ((b : ℂ) ^ L)⁻¹ * (b : ℂ)⁻¹ by rw [pow_succ, mul_inv]]; ring
  rw [hfac, norm_mul]
  have hmod : fourierCoeff b γ L h = fourierCoeff b γ L (h % b ^ L) := by
    have hdiv : h = h % b ^ L + (h / b ^ L) * b ^ L := by have := Nat.div_add_mod h (b ^ L); linarith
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
    unfold chainWeight; rw [Finset.prod_range_succ]
    refine congrArg (HMul.hMul _) (congrArg (phi b γ) ?_)
    have hpow : ((b ^ (L + m + 1) : ℕ) : ℝ) = ((b ^ L : ℕ) : ℝ) * ((b : ℝ) ^ (m + 1)) := by
      rw [show L + m + 1 = L + (m + 1) by omega, pow_add]; push_cast; rfl
    rw [hpow]; push_cast; field_simp [hbLR]

noncomputable def overlapContractF (b : ℕ) (γ : ℝ) (m α_m q_m : ℕ) (x y : ℝ) : ℝ :=
  ∑ R ∈ range (b ^ m),
    chainWeight b γ m x R * chainWeight b γ m y ((q_m + α_m * R) % b ^ m)

private lemma continuous_range_sum {X A : Type*} [TopologicalSpace X] [AddCommMonoid A]
    [TopologicalSpace A] [ContinuousAdd A] (n : ℕ) (f : ℕ → X → A)
    (hf : ∀ i, Continuous (f i)) : Continuous (fun x => ∑ i ∈ range n, f i x) := by
  induction n with
  | zero => simp [continuous_const]
  | succ n ih => simp_rw [Finset.sum_range_succ]; exact ih.add (hf n)

private lemma continuous_range_prod {X A : Type*} [TopologicalSpace X] [CommMonoid A]
    [TopologicalSpace A] [ContinuousMul A] (n : ℕ) (f : ℕ → X → A)
    (hf : ∀ i, Continuous (f i)) : Continuous (fun x => ∏ i ∈ range n, f i x) := by
  induction n with
  | zero => simp [continuous_const]
  | succ n ih => simp_rw [Finset.prod_range_succ]; exact ih.mul (hf n)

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
    have hinj : ∀ R₁ ∈ range (b ^ m), ∀ R₂ ∈ range (b ^ m),
        (q_m + α_m * R₁) % b ^ m = (q_m + α_m * R₂) % b ^ m → R₁ = R₂ := by
      intro R₁ hR₁ R₂ hR₂ h
      have h1 := mem_range.1 hR₁; have h2 := mem_range.1 hR₂
      have hm3 : R₁ ≡ R₂ [MOD b ^ m] := Nat.ModEq.cancel_left_of_coprime hcopm.symm
        (Nat.ModEq.add_left_cancel' q_m h)
      rw [Nat.ModEq, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hm3; exact hm3
    have hsurj : ∀ S ∈ range (b ^ m), ∃ R ∈ range (b ^ m), (q_m + α_m * R) % b ^ m = S := by
      have := Finset.surjOn_of_injOn_of_card_le (f := fun R => (q_m + α_m * R) % b ^ m)
        (s := range (b ^ m)) (t := range (b ^ m))
        (fun R _ => mem_range.2 (Nat.mod_lt _ hbmpos)) hinj le_rfl
      intro S hS; exact this hS
    have hbij : ∑ R ∈ range (b ^ m), chainWeight b γ m y ((q_m + α_m * R) % b ^ m) ^ 2 =
        ∑ S ∈ range (b ^ m), chainWeight b γ m y S ^ 2 :=
      Finset.sum_bij (fun R _ => (q_m + α_m * R) % b ^ m)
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
  linarith [Finset.sum_nonneg (s := range (b ^ m)) fun R _ =>
    sq_nonneg (chainWeight b γ m x R - chainWeight b γ m y ((q_m + α_m * R) % b ^ m))]

lemma shiftedTwoChannelOverlap_add_le_general (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (L m α shift : ℕ) (ρ : ℝ)
    (hbound : ∀ q_m ∈ range (b ^ m), ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      overlapContractF b γ m (α % b ^ m) q_m x y ≤ ρ) :
    shiftedTwoChannelOverlap b γ (L + m) α shift ≤ ρ * shiftedTwoChannelOverlap b γ L α shift := by
  have hbpos : 0 < b := by omega
  have hbLpos : 0 < b ^ L := pow_pos hbpos L
  have hbmpos : 0 < b ^ m := pow_pos hbpos m
  unfold shiftedTwoChannelOverlap
  rw [pow_add, sum_range_mul_split (b ^ L) _ (b ^ m), Finset.mul_sum]
  refine Finset.sum_le_sum fun r hr => ?_
  have hr_lt := mem_range.1 hr
  set s := (α * r + shift) % b ^ L
  set q := (α * r + shift) / b ^ L
  have hs_lt : s < b ^ L := Nat.mod_lt _ hbLpos
  have hαr : α * r + shift = s + q * b ^ L := by
    have hdm := Nat.div_add_mod (α * r + shift) (b ^ L)
    change b ^ L * q + s = α * r + shift at hdm
    rw [mul_comm] at hdm; linarith
  have hterm : ∀ R ∈ range (b ^ m),
      ‖fourierCoeff b γ (L + m) (r + R * b ^ L)‖ *
        ‖fourierCoeff b γ (L + m) ((α * (r + R * b ^ L) + shift) % (b ^ L * b ^ m))‖ =
      (‖fourierCoeff b γ L r‖ * ‖fourierCoeff b γ L s‖) *
        (chainWeight b γ m ((r : ℝ) / ((b ^ L : ℕ) : ℝ)) R *
          chainWeight b γ m ((s : ℝ) / ((b ^ L : ℕ) : ℝ)) ((q % b ^ m + (α % b ^ m) * R) % b ^ m)) := by
    intro R _
    have h1 := norm_fourierCoeff_add_pow b hb γ L m r R
    rw [Nat.mod_eq_of_lt hr_lt] at h1
    have hmod_arg : (α * (r + R * b ^ L) + shift) % (b ^ L * b ^ m) =
        s + ((q + α * R) % b ^ m) * b ^ L := by
      have hlin : α * (r + R * b ^ L) + shift = s + (q + α * R) * b ^ L := by nlinarith
      rw [hlin]
      have hlt2 : s + ((q + α * R) % b ^ m) * b ^ L < b ^ L * b ^ m := by
        have hm := Nat.mod_lt (q + α * R) hbmpos
        calc s + ((q + α * R) % b ^ m) * b ^ L < b ^ L + ((q + α * R) % b ^ m) * b ^ L :=
              Nat.add_lt_add_right hs_lt _
          _ = (((q + α * R) % b ^ m) + 1) * b ^ L := by ring
          _ ≤ b ^ m * b ^ L := Nat.mul_le_mul_right _ hm
          _ = b ^ L * b ^ m := mul_comm _ _
      have hdiv_eq : s + (q + α * R) * b ^ L =
          (s + ((q + α * R) % b ^ m) * b ^ L) + ((q + α * R) / b ^ m) * (b ^ L * b ^ m) := by
        have := Nat.div_add_mod (q + α * R) (b ^ m); nlinarith
      rw [hdiv_eq, add_comm, mul_comm ((q + α * R) / b ^ m), Nat.mul_add_mod, Nat.mod_eq_of_lt hlt2]
    have h2 : ‖fourierCoeff b γ (L + m) ((α * (r + R * b ^ L) + shift) % (b ^ L * b ^ m))‖ =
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

lemma shiftedTwoChannelOverlap_zero (b : ℕ) (γ : ℝ) (α shift : ℕ) :
    shiftedTwoChannelOverlap b γ 0 α shift = 1 := by
  unfold shiftedTwoChannelOverlap; simp [fourierCoeff_zero]

lemma shiftedTwoChannelOverlap_antitone (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (α shift : ℕ)
    (hcop : Nat.Coprime α b) :
    ∀ L : ℕ, shiftedTwoChannelOverlap b γ (L + 1) α shift ≤ shiftedTwoChannelOverlap b γ L α shift := by
  intro L
  have h1 := shiftedTwoChannelOverlap_add_le_general b hb γ L 1 α shift 1 fun q _ x _ y _ =>
    overlapContractF_le_one b hb γ 1 (α % b ^ 1) q (by
      rw [pow_one]
      have : Nat.gcd (α % b) b = Nat.gcd α b := by rw [← Nat.gcd_rec, Nat.gcd_comm]
      exact Nat.coprime_iff_gcd_eq_one.2 (this.trans hcop.gcd_eq_one)) x y
  linarith

lemma shiftedTwoChannelOverlap_le_of_le (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (α shift : ℕ)
    (hcop : Nat.Coprime α b) {L₁ L₂ : ℕ} (h : L₁ ≤ L₂) :
    shiftedTwoChannelOverlap b γ L₂ α shift ≤ shiftedTwoChannelOverlap b γ L₁ α shift := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact (shiftedTwoChannelOverlap_antitone b hb γ α shift hcop _).trans ih

lemma shiftedTwoChannelOverlap_mod_shift (b : ℕ) (γ : ℝ) (L α shift : ℕ) :
    shiftedTwoChannelOverlap b γ L α (shift % b ^ L) = shiftedTwoChannelOverlap b γ L α shift := by
  unfold shiftedTwoChannelOverlap
  refine Finset.sum_congr rfl fun h _ => ?_
  have hm : (α * h + shift % b ^ L) % b ^ L = (α * h + shift) % b ^ L :=
    Nat.ModEq.add_left (α * h) (Nat.mod_modEq shift (b ^ L))
  rw [hm]

/-! ### Part II: Weak Composite-Base Contraction (`V < 6` Split-Prime Closure) -/

/-- **KEY NEW THEOREM (`overlapContractF_lt_one_weak`)**:
Closes the composite-base split-prime `V < 6` gap!
For EVERY base `b ≥ 2`, EVERY `(b - 1) * γ ∉ ℤ`, EVERY `V ≥ 1`, `m = V + 4`,
and EVERY `α_m` coprime to `b` satisfying ONLY the weak condition
`¬(b ^ V ∣ Int.natAbs ((α_m : ℤ) - 1)) ∧ ¬(b ^ V ∣ Int.natAbs ((α_m : ℤ) + 1))`
(instead of requiring non-divisibility at EVERY prime `p ∣ b` simultaneously!):
`overlapContractF b γ (V + 4) α_m q_m x y < 1` for ALL `q_m : ℕ` and `x, y : ℝ`! -/
theorem overlapContractF_lt_one_weak (b : ℕ) (hb : 2 ≤ b) (γ : ℝ)
    (hγ : ∀ n : ℤ, ((b : ℝ) - 1) * γ ≠ (n : ℝ))
    (V : ℕ) (hV : 1 ≤ V) (α_m q_m : ℕ) (hcop : Nat.Coprime α_m b)
    (hnonres : ¬(b ^ V ∣ Int.natAbs ((α_m : ℤ) - 1)) ∧ ¬(b ^ V ∣ Int.natAbs ((α_m : ℤ) + 1)))
    (x y : ℝ) :
    overlapContractF b γ (V + 4) α_m q_m x y < 1 := by
  set m := V + 4
  have hbpos : 0 < b := by omega
  have hbm1pos : 0 < b ^ (m - 1) := pow_pos hbpos (m - 1)
  have hm_eq : m - 1 + 1 = m := by dsimp only [m]; omega
  refine lt_of_le_of_ne (overlapContractF_le_one b hb γ m α_m q_m hcop x y) fun heq1 => ?_
  have hsum0 : ∑ R ∈ range (b ^ m),
      (chainWeight b γ m x R - chainWeight b γ m y ((q_m + α_m * R) % b ^ m)) ^ 2 = 0 := by
    have := overlapContractF_eq_one_sub_half_sq b hb γ m α_m q_m hcop x y; linarith
  have hpt : ∀ R ∈ range (b ^ m),
      chainWeight b γ m x R = chainWeight b γ m y ((q_m + α_m * R) % b ^ m) := by
    intro R hR
    have hsq0 : (chainWeight b γ m x R - chainWeight b γ m y ((q_m + α_m * R) % b ^ m)) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 hsum0 R hR
    linarith [sq_eq_zero_iff.1 hsq0]
  -- Marginalize over the top digit `d < b` to get `(m - 1)`-level equality & top-digit `phi` equality.
  have hpt_m1 : ∀ R₀ ∈ range (b ^ (m - 1)),
      chainWeight b γ (m - 1) x R₀ = chainWeight b γ (m - 1) y ((q_m + α_m * R₀) % b ^ (m - 1)) := by
    intro R₀ hR₀; have hR₀_lt := mem_range.1 hR₀
    have hsq_eq : chainWeight b γ (m - 1) x R₀ ^ 2 =
        chainWeight b γ (m - 1) y ((q_m + α_m * R₀) % b ^ (m - 1)) ^ 2 := by
      have hlhs : ∑ d ∈ range b, chainWeight b γ m x (R₀ + d * b ^ (m - 1)) ^ 2 =
          chainWeight b γ (m - 1) x R₀ ^ 2 := by
        have hterm : ∀ d ∈ range b, chainWeight b γ m x (R₀ + d * b ^ (m - 1)) ^ 2 =
            chainWeight b γ (m - 1) x R₀ ^ 2 *
              phi b γ ((x + (R₀ : ℝ)) / ((b ^ m : ℕ) : ℝ) + (d : ℝ) / (b : ℝ)) ^ 2 := by
          intro d _
          have hsp := chainWeight_add_split b hb γ (m - 1) 1 x R₀ d; rw [hm_eq] at hsp; rw [hsp, mul_pow]
          refine congrArg (HMul.hMul _) (congrArg (· ^ 2) ?_)
          unfold chainWeight; rw [Finset.prod_range_one, zero_add, pow_one]; refine congrArg (phi b γ) ?_
          have h1 : ((b ^ (m - 1) : ℕ) : ℝ) ≠ 0 := by positivity
          have h2 : (b : ℝ) ≠ 0 := by positivity
          have hpm : ((b ^ m : ℕ) : ℝ) = ((b ^ (m - 1) : ℕ) : ℝ) * (b : ℝ) := by
            have hnat : b ^ m = b ^ (m - 1) * b := by conv_lhs => rw [← hm_eq]
                                                      exact pow_succ b (m - 1)
            rw [hnat]; push_cast; rfl
          rw [hpm]; push_cast; field_simp [h2]
        rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_phi_sq_eq_one b hb, mul_one]
      have hrhs : ∑ d ∈ range b,
          chainWeight b γ m y ((q_m + α_m * (R₀ + d * b ^ (m - 1))) % b ^ m) ^ 2 =
          chainWeight b γ (m - 1) y ((q_m + α_m * R₀) % b ^ (m - 1)) ^ 2 := by
        set S₀ := (q_m + α_m * R₀) % b ^ (m - 1); set Q₀ := (q_m + α_m * R₀) / b ^ (m - 1)
        have hS₀_lt : S₀ < b ^ (m - 1) := Nat.mod_lt _ hbm1pos
        have hmod_d : ∀ d : ℕ, (q_m + α_m * (R₀ + d * b ^ (m - 1))) % b ^ m =
            S₀ + ((Q₀ + α_m * d) % b) * b ^ (m - 1) := by
          intro d
          have hlin : q_m + α_m * (R₀ + d * b ^ (m - 1)) = S₀ + (Q₀ + α_m * d) * b ^ (m - 1) := by
            have hdm := Nat.div_add_mod (q_m + α_m * R₀) (b ^ (m - 1))
            change b ^ (m - 1) * Q₀ + S₀ = q_m + α_m * R₀ at hdm; nlinarith
          have hbm_split : b ^ m = b ^ (m - 1) * b := by
            conv_lhs => rw [← hm_eq]
            exact pow_succ b (m - 1)
          rw [hlin, hbm_split]
          have hlt2 : S₀ + ((Q₀ + α_m * d) % b) * b ^ (m - 1) < b ^ (m - 1) * b := by
            have hmd := Nat.mod_lt (Q₀ + α_m * d) hbpos
            calc S₀ + ((Q₀ + α_m * d) % b) * b ^ (m - 1) < b ^ (m - 1) + ((Q₀ + α_m * d) % b) * b ^ (m - 1) :=
                  Nat.add_lt_add_right hS₀_lt _
              _ = (((Q₀ + α_m * d) % b) + 1) * b ^ (m - 1) := by ring
              _ ≤ b * b ^ (m - 1) := Nat.mul_le_mul_right _ hmd
              _ = b ^ (m - 1) * b := mul_comm _ _
          have hdiv_eq : S₀ + (Q₀ + α_m * d) * b ^ (m - 1) =
              (S₀ + ((Q₀ + α_m * d) % b) * b ^ (m - 1)) + ((Q₀ + α_m * d) / b) * (b ^ (m - 1) * b) := by
            have := Nat.div_add_mod (Q₀ + α_m * d) b; nlinarith
          rw [hdiv_eq, add_comm _ (((Q₀ + α_m * d) / b) * (b ^ (m - 1) * b)),
            mul_comm ((Q₀ + α_m * d) / b), Nat.mul_add_mod, Nat.mod_eq_of_lt hlt2]
        simp_rw [hmod_d]
        have hinj : ∀ d₁ ∈ range b, ∀ d₂ ∈ range b,
            (Q₀ + α_m * d₁) % b = (Q₀ + α_m * d₂) % b → d₁ = d₂ := by
          intro d₁ hd₁ d₂ hd₂ h; have h1 := mem_range.1 hd₁; have h2 := mem_range.1 hd₂
          have hm3 : d₁ ≡ d₂ [MOD b] := Nat.ModEq.cancel_left_of_coprime hcop.symm
            (Nat.ModEq.add_left_cancel' Q₀ h)
          rw [Nat.ModEq, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hm3; exact hm3
        have hsurj : ∀ s ∈ range b, ∃ d ∈ range b, (Q₀ + α_m * d) % b = s := by
          have := Finset.surjOn_of_injOn_of_card_le (f := fun d => (Q₀ + α_m * d) % b)
            (s := range b) (t := range b) (fun d _ => mem_range.2 (Nat.mod_lt _ hbpos)) hinj le_rfl
          intro s hs; exact this hs
        have hbij : ∑ d ∈ range b, chainWeight b γ m y (S₀ + ((Q₀ + α_m * d) % b) * b ^ (m - 1)) ^ 2 =
            ∑ s ∈ range b, chainWeight b γ m y (S₀ + s * b ^ (m - 1)) ^ 2 :=
          Finset.sum_bij (fun d _ => (Q₀ + α_m * d) % b) (fun d _ => mem_range.2 (Nat.mod_lt _ hbpos)) hinj
            (fun s hs => by rcases hsurj s hs with ⟨d, hd, hdeq⟩; exact ⟨d, hd, hdeq⟩) (fun _ _ => rfl)
        rw [hbij]
        have hterm : ∀ s ∈ range b, chainWeight b γ m y (S₀ + s * b ^ (m - 1)) ^ 2 =
            chainWeight b γ (m - 1) y S₀ ^ 2 *
              phi b γ ((y + (S₀ : ℝ)) / ((b ^ m : ℕ) : ℝ) + (s : ℝ) / (b : ℝ)) ^ 2 := by
          intro s _
          have hsp := chainWeight_add_split b hb γ (m - 1) 1 y S₀ s; rw [hm_eq] at hsp; rw [hsp, mul_pow]
          refine congrArg (HMul.hMul _) (congrArg (· ^ 2) ?_)
          unfold chainWeight; rw [Finset.prod_range_one, zero_add, pow_one]; refine congrArg (phi b γ) ?_
          have h1 : ((b ^ (m - 1) : ℕ) : ℝ) ≠ 0 := by positivity
          have h2 : (b : ℝ) ≠ 0 := by positivity
          have hpm : ((b ^ m : ℕ) : ℝ) = ((b ^ (m - 1) : ℕ) : ℝ) * (b : ℝ) := by
            have hnat : b ^ m = b ^ (m - 1) * b := by conv_lhs => rw [← hm_eq]
                                                      exact pow_succ b (m - 1)
            rw [hnat]; push_cast; rfl
          rw [hpm]; push_cast; field_simp [h2]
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
    nlinarith [chainWeight_nonneg b γ (m - 1) x R₀,
      chainWeight_nonneg b γ (m - 1) y ((q_m + α_m * R₀) % b ^ (m - 1))]
  have hphi_eq : ∀ R₀ ∈ range (b ^ (m - 1)), chainWeight b γ (m - 1) x R₀ ≠ 0 →
      ∀ d ∈ range b,
        phi b γ ((x + (R₀ : ℝ)) / ((b ^ m : ℕ) : ℝ) + (d : ℝ) / (b : ℝ)) =
        phi b γ ((y + (q_m : ℝ) + (α_m : ℝ) * (R₀ : ℝ)) / ((b ^ m : ℕ) : ℝ) +
          ((α_m * d : ℕ) : ℝ) / (b : ℝ)) := by
    intro R₀ hR₀ hnz d hd; have hR₀_lt := mem_range.1 hR₀; have hd_lt := mem_range.1 hd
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
      have hsp := chainWeight_add_split b hb γ (m - 1) 1 x R₀ d; rw [hm_eq] at hsp; rw [hsp]
      refine congrArg (HMul.hMul _) ?_; unfold chainWeight; rw [Finset.prod_range_one, zero_add, pow_one]
      refine congrArg (phi b γ) ?_
      have h1 : ((b ^ (m - 1) : ℕ) : ℝ) ≠ 0 := by positivity
      have h2 : (b : ℝ) ≠ 0 := by positivity
      have hpm : ((b ^ m : ℕ) : ℝ) = ((b ^ (m - 1) : ℕ) : ℝ) * (b : ℝ) := by
        have hnat : b ^ m = b ^ (m - 1) * b := by conv_lhs => rw [← hm_eq]
                                                  exact pow_succ b (m - 1)
        rw [hnat]; push_cast; rfl
      rw [hpm]; push_cast; field_simp [h2]
    have hrhs : chainWeight b γ m y ((q_m + α_m * (R₀ + d * b ^ (m - 1))) % b ^ m) =
        chainWeight b γ (m - 1) y ((q_m + α_m * R₀) % b ^ (m - 1)) *
          phi b γ ((y + (q_m : ℝ) + (α_m : ℝ) * (R₀ : ℝ)) / ((b ^ m : ℕ) : ℝ) +
            ((α_m * d : ℕ) : ℝ) / (b : ℝ)) := by
      set N := q_m + α_m * (R₀ + d * b ^ (m - 1))
      have hdivN : N = N % b ^ m + (N / b ^ m) * b ^ m := by
        have := Nat.div_add_mod N (b ^ m); rw [mul_comm] at this; linarith
      have hcw_mod : chainWeight b γ m y (N % b ^ m) = chainWeight b γ m y N := by
        have h1 := (chainWeight_mod b hb γ m y (N % b ^ m) (N / b ^ m)).symm
        rwa [← hdivN] at h1
      have hadd := chainWeight_add b γ (m - 1) 1 y N; rw [hm_eq] at hadd; rw [hcw_mod, hadd]
      have hcw_m1 : chainWeight b γ (m - 1) y N =
          chainWeight b γ (m - 1) y ((q_m + α_m * R₀) % b ^ (m - 1)) := by
        have hN_split : N = (q_m + α_m * R₀) % b ^ (m - 1) +
            ((q_m + α_m * R₀) / b ^ (m - 1) + α_m * d) * b ^ (m - 1) := by
          have := Nat.div_add_mod (q_m + α_m * R₀) (b ^ (m - 1)); dsimp only [N]; nlinarith
        rw [hN_split]; exact chainWeight_mod b hb γ (m - 1) y _ _
      rw [hcw_m1]; refine congrArg (HMul.hMul _) ?_; unfold chainWeight; rw [Finset.prod_range_one, zero_add, pow_one]
      refine congrArg (phi b γ) ?_
      have h2 : (b : ℝ) ≠ 0 := by positivity
      have hpm : ((b ^ m : ℕ) : ℝ) = ((b ^ (m - 1) : ℕ) : ℝ) * (b : ℝ) := by
        have hnat : b ^ m = b ^ (m - 1) * b := by conv_lhs => rw [← hm_eq]
                                                  exact pow_succ b (m - 1)
        rw [hnat]; push_cast; rfl
      dsimp only [N]; rw [hpm]; push_cast; field_simp [h2]; ring
    rw [hlhs, hrhs, ← hpt_m1 R₀ hR₀] at htop; exact mul_left_cancel₀ hnz htop
  -- Use our `p`-adic 4-element branching set `S4 ⊆ range (b^4)`!
  rcases exists_padic_branch_set b hb γ hγ 2 (by norm_num) x with ⟨S4, hS4_sub, hS4_card, hS4_nz, hS4_pad⟩
  have hS4_list : ∃ r₁ r₂ r₃ r₄ : ℕ,
      r₁ ∈ S4 ∧ r₂ ∈ S4 ∧ r₃ ∈ S4 ∧ r₄ ∈ S4 ∧
      r₁ ≠ r₂ ∧ r₁ ≠ r₃ ∧ r₁ ≠ r₄ ∧ r₂ ≠ r₃ ∧ r₂ ≠ r₄ ∧ r₃ ≠ r₄ := by
    have h4 : S4.card = 4 := by simpa using hS4_card
    rcases Finset.card_eq_succ.1 h4 with ⟨r₁, S3, hr1n, rfl, h3⟩
    rcases Finset.card_eq_succ.1 h3 with ⟨r₂, S2, hr2n, rfl, h2⟩
    rcases Finset.card_eq_succ.1 h2 with ⟨r₃, S1, hr3n, rfl, h1⟩
    rcases Finset.card_eq_one.1 h1 with ⟨r₄, rfl⟩
    have h12 : r₁ ≠ r₂ := fun h => hr1n (by simp [h])
    have h13 : r₁ ≠ r₃ := fun h => hr1n (by simp [h])
    have h14 : r₁ ≠ r₄ := fun h => hr1n (by simp [h])
    have h23 : r₂ ≠ r₃ := fun h => hr2n (by simp [h])
    have h24 : r₂ ≠ r₄ := fun h => hr2n (by simp [h])
    have h34 : r₃ ≠ r₄ := fun h => hr3n (by simp [h])
    exact ⟨r₁, r₂, r₃, r₄, by simp, by simp, by simp, by simp, h12, h13, h14, h23, h24, h34⟩
  rcases hS4_list with ⟨r₁, r₂, r₃, r₄, hr₁, hr₂, hr₃, hr₄, h12, h13, h14, h23, h24, h34⟩
  -- Lift each `r ∈ S4` to `R ∈ range (b^(m-1))` with `R % b^4 = r` and `chainWeight (m-1) x R ≠ 0`.
  have hext : ∀ r ∈ S4, ∃ R ∈ range (b ^ (m - 1)), R % b ^ 4 = r ∧ chainWeight b γ (m - 1) x R ≠ 0 := by
    intro r hr
    have hr_lt := mem_range.1 (hS4_sub hr)
    have hsplit_len : 4 + (V - 1) = m - 1 := by dsimp only [m]; omega
    have hsum1 := sum_chainWeight_sq_eq_one b hb γ (V - 1) ((x + (r : ℝ)) / ((b ^ 4 : ℕ) : ℝ))
    have hex_t : ∃ t ∈ range (b ^ (V - 1)),
        chainWeight b γ (V - 1) ((x + (r : ℝ)) / ((b ^ 4 : ℕ) : ℝ)) t ≠ 0 := by
      by_contra hall; push Not at hall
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
      exact mul_ne_zero (hS4_nz r hr) (by simpa only [Nat.cast_pow] using hwt)
  rcases hext r₁ hr₁ with ⟨R₁, hR₁, hmR₁, hwR₁⟩
  rcases hext r₂ hr₂ with ⟨R₂, hR₂, hmR₂, hwR₂⟩
  rcases hext r₃ hr₃ with ⟨R₃, hR₃, hmR₃, hwR₃⟩
  rcases hext r₄ hr₄ with ⟨R₄, hR₄, hmR₄, hwR₄⟩
  -- Key `p`-adic separation on lifted elements: if `a % b^4, c % b^4 ∈ S4` are distinct,
  -- then for EVERY prime `p ∣ b`, `¬(p^(3*v + 1) ∣ |a - c|)`!
  have hpad_lift : ∀ a c : ℕ, a % b ^ 4 ∈ S4 → c % b ^ 4 ∈ S4 → a % b ^ 4 ≠ c % b ^ 4 →
      ∀ p : ℕ, p.Prime → p ∣ b → ¬(p ^ (3 * b.factorization p + 1) ∣ Int.natAbs ((a : ℤ) - (c : ℤ))) := by
    intro a c ha hc hne p hp hpb hdvd
    set v := b.factorization p
    have hv_pos : 1 ≤ v := by
      have hmem : p ∈ b.primeFactors := Nat.mem_primeFactors.2 ⟨hp, hpb, by omega⟩
      have hne0 : v ≠ 0 := Finsupp.mem_support_iff.1 hmem; omega
    have hdiv_a : (a : ℤ) = ((a % b ^ 4 : ℕ) : ℤ) + ((a / b ^ 4 : ℕ) : ℤ) * ((b ^ 4 : ℕ) : ℤ) := by
      have h := Nat.div_add_mod a (b ^ 4)
      have hZ : ((b ^ 4 * (a / b ^ 4) + a % b ^ 4 : ℕ) : ℤ) = (a : ℤ) := by exact_mod_cast h
      push_cast at hZ ⊢; linarith
    have hdiv_c : (c : ℤ) = ((c % b ^ 4 : ℕ) : ℤ) + ((c / b ^ 4 : ℕ) : ℤ) * ((b ^ 4 : ℕ) : ℤ) := by
      have h := Nat.div_add_mod c (b ^ 4)
      have hZ : ((b ^ 4 * (c / b ^ 4) + c % b ^ 4 : ℕ) : ℤ) = (c : ℤ) := by exact_mod_cast h
      push_cast at hZ ⊢; linarith
    have hhi : ((p ^ (3 * v + 1) : ℕ) : ℤ) ∣
        (((a / b ^ 4 : ℕ) : ℤ) - ((c / b ^ 4 : ℕ) : ℤ)) * ((b ^ 4 : ℕ) : ℤ) := by
      have h1 : p ^ (4 * v) ∣ b ^ 4 := by rw [pow_mul']; exact pow_dvd_pow_of_dvd (Nat.ordProj_dvd b p) 4
      have h2 : p ^ (3 * v + 1) ∣ p ^ (4 * v) := Nat.pow_dvd_pow p (by nlinarith)
      exact dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.2 (h2.trans h1)) _
    have hdvdZ : ((p ^ (3 * v + 1) : ℕ) : ℤ) ∣ ((a % b ^ 4 : ℕ) : ℤ) - ((c % b ^ 4 : ℕ) : ℤ) := by
      have hrew : ((a % b ^ 4 : ℕ) : ℤ) - ((c % b ^ 4 : ℕ) : ℤ) =
          ((a : ℤ) - (c : ℤ)) - (((a / b ^ 4 : ℕ) : ℤ) - ((c / b ^ 4 : ℕ) : ℤ)) * ((b ^ 4 : ℕ) : ℤ) := by
        linarith
      rw [hrew]; exact dvd_sub (Int.natCast_dvd.2 hdvd) hhi
    have hpad := hS4_pad (a % b ^ 4) ha (c % b ^ 4) hc hne p hp hpb
    simpa only [show (2 * 2 - 1) = 3 by norm_num] using hpad
      (by simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.2 hdvdZ)
  -- Prime witness lemma: if `¬(b^V ∣ d.natAbs)`, then there exists a prime `p ∣ b` with `¬(p^(V * v) ∣ d.natAbs)`,
  -- which contradicts `b^(V+4) ∣ d * (a - c)` for ANY `a, c` with `a % b^4 ≠ c % b^4 ∈ S4`!
  have hcontra_dvd : ∀ (d : ℤ), ¬(b ^ V ∣ d.natAbs) →
      ∀ a c : ℕ, a % b ^ 4 ∈ S4 → c % b ^ 4 ∈ S4 → a % b ^ 4 ≠ c % b ^ 4 →
      ¬(((b ^ m : ℕ) : ℤ) ∣ d * ((a : ℤ) - (c : ℤ))) := by
    intro d hd a c ha hc hne hdvdZ
    have hd_ne : d.natAbs ≠ 0 := fun h0 => hd (by rw [h0]; exact dvd_zero _)
    have hbV_ne : b ^ V ≠ 0 := by positivity
    have hex_p : ∃ p : ℕ, d.natAbs.factorization p < (b ^ V).factorization p := by
      by_contra hall; push Not at hall
      exact hd ((Nat.factorization_le_iff_dvd hbV_ne hd_ne).1 hall)
    rcases hex_p with ⟨p, hp_lt⟩
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hp_lt
    have hbp_pos : 0 < b.factorization p := by
      by_contra h0; have : b.factorization p = 0 := by omega
      rw [this, mul_zero] at hp_lt; omega
    have hp_mem : p ∈ b.primeFactors := Finsupp.mem_support_iff.2 hbp_pos.ne'
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hp_dvd : p ∣ b := Nat.dvd_of_mem_primeFactors hp_mem
    have hdvd_nat : b ^ m ∣ d.natAbs * Int.natAbs ((a : ℤ) - (c : ℤ)) := by
      simpa only [Int.natAbs_natCast, Int.natAbs_mul] using Int.natAbs_dvd_natAbs.2 hdvdZ
    have hac_ne : Int.natAbs ((a : ℤ) - (c : ℤ)) ≠ 0 := by
      intro h0; have : a = c := by omega
      exact hne (by rw [this])
    have hfac := (Nat.factorization_le_iff_dvd (by positivity : b ^ m ≠ 0) (mul_ne_zero hd_ne hac_ne)).2 hdvd_nat p
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
        Nat.factorization_mul hd_ne hac_ne, Finsupp.add_apply] at hfac
    have hac_ge : 3 * b.factorization p + 1 ≤ (Int.natAbs ((a : ℤ) - (c : ℤ))).factorization p := by
      dsimp only [m] at hfac; nlinarith
    exact hpad_lift a c ha hc hne p hp_prime hp_dvd
      ((hp_prime.pow_dvd_iff_le_factorization hac_ne).2 hac_ge)
  set u : ℕ → ℝ := fun R => (x + (R : ℝ)) / ((b ^ m : ℕ) : ℝ)
  set v : ℕ → ℝ := fun R => (y + (q_m : ℝ) + (α_m : ℝ) * (R : ℝ)) / ((b ^ m : ℕ) : ℝ)
  have hcontra_same_minus : ∀ a c : ℕ, a % b ^ 4 ∈ S4 → c % b ^ 4 ∈ S4 → a % b ^ 4 ≠ c % b ^ 4 →
      (∃ n : ℤ, u a - v a = (n : ℝ)) → (∃ n : ℤ, u c - v c = (n : ℝ)) → False := by
    rintro a c ha hc hne ⟨n₁, hn₁⟩ ⟨n₂, hn₂⟩
    have hbmR : ((b ^ m : ℕ) : ℝ) ≠ 0 := by positivity
    have hdiff : ((1 - (α_m : ℝ)) * ((a : ℝ) - (c : ℝ))) / ((b ^ m : ℕ) : ℝ) = ((n₁ - n₂ : ℤ) : ℝ) := by
      have hsub : (u a - v a) - (u c - v c) = ((n₁ - n₂ : ℤ) : ℝ) := by push_cast; linarith
      rw [← hsub]; dsimp only [u, v]; field_simp [hbmR]; ring
    have hmulZ : ((α_m : ℤ) - 1) * ((a : ℤ) - (c : ℤ)) = ((b ^ m : ℕ) : ℤ) * (n₂ - n₁) := by
      have hR : (((α_m : ℤ) - 1) * ((a : ℤ) - (c : ℤ)) : ℝ) = (((b ^ m : ℕ) : ℤ) * (n₂ - n₁) : ℝ) := by
        field_simp [hbmR] at hdiff; push_cast at hdiff ⊢; linarith
      exact_mod_cast hR
    exact hcontra_dvd ((α_m : ℤ) - 1) hnonres.1 a c ha hc hne ⟨n₂ - n₁, hmulZ⟩
  have hcontra_same_plus : ∀ a c : ℕ, a % b ^ 4 ∈ S4 → c % b ^ 4 ∈ S4 → a % b ^ 4 ≠ c % b ^ 4 →
      (∃ n : ℤ, u a + v a - 2 * γ = (n : ℝ)) → (∃ n : ℤ, u c + v c - 2 * γ = (n : ℝ)) → False := by
    rintro a c ha hc hne ⟨n₁, hn₁⟩ ⟨n₂, hn₂⟩
    have hbmR : ((b ^ m : ℕ) : ℝ) ≠ 0 := by positivity
    have hdiff : ((1 + (α_m : ℝ)) * ((a : ℝ) - (c : ℝ))) / ((b ^ m : ℕ) : ℝ) = ((n₁ - n₂ : ℤ) : ℝ) := by
      have hsub : (u a + v a - 2 * γ) - (u c + v c - 2 * γ) = ((n₁ - n₂ : ℤ) : ℝ) := by push_cast; linarith
      rw [← hsub]; dsimp only [u, v]; field_simp [hbmR]; ring
    have hmulZ : ((α_m : ℤ) + 1) * ((a : ℤ) - (c : ℤ)) = ((b ^ m : ℕ) : ℤ) * (n₁ - n₂) := by
      have hR : (((α_m : ℤ) + 1) * ((a : ℤ) - (c : ℤ)) : ℝ) = (((b ^ m : ℕ) : ℤ) * (n₁ - n₂) : ℝ) := by
        field_simp [hbmR] at hdiff; push_cast at hdiff ⊢; linarith
      exact_mod_cast hR
    exact hcontra_dvd ((α_m : ℤ) + 1) hnonres.2 a c ha hc hne ⟨n₁ - n₂, hmulZ⟩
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
      rcases phi_eq_all_digits_forces_phase b hb3 γ (u R₀) (v R₀) α_m hcop hnd (hphi_eq R₀ hR₀ hnz) with
        ⟨_, h⟩ | ⟨_, h⟩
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
    have hdvd4 : b ^ 4 ∣ Int.natAbs ((a : ℤ) - (c : ℤ)) :=
      (Nat.pow_dvd_pow b (by dsimp only [m]; omega)).trans hdvd_m1
    have hdvdZ : ((b ^ 4 : ℕ) : ℤ) ∣ (a : ℤ) - (c : ℤ) := Int.natCast_dvd.2 hdvd4
    have hmodN : a ≡ c [MOD b ^ 4] := by
      exact_mod_cast Int.modEq_iff_dvd.2 (dvd_sub_comm.1 hdvdZ)
    exact hne hmodN
  have hpigeon : ∀ a c e : ℕ,
      a % b ^ 4 ∈ S4 → c % b ^ 4 ∈ S4 → e % b ^ 4 ∈ S4 →
      a % b ^ 4 ≠ c % b ^ 4 → a % b ^ 4 ≠ e % b ^ 4 → c % b ^ 4 ≠ e % b ^ 4 →
      ((∃ n : ℤ, u a - v a = (n : ℝ)) ∨ (∃ n : ℤ, u a + v a - 2 * γ = (n : ℝ))) →
      ((∃ n : ℤ, u c - v c = (n : ℝ)) ∨ (∃ n : ℤ, u c + v c - 2 * γ = (n : ℝ))) →
      ((∃ n : ℤ, u e - v e = (n : ℝ)) ∨ (∃ n : ℤ, u e + v e - 2 * γ = (n : ℝ))) → False := by
    rintro a c e haS hcS heS hac hae hce (ha | ha) (hc | hc) (he | he)
    · exact hcontra_same_minus a c haS hcS hac ha hc
    · exact hcontra_same_minus a c haS hcS hac ha hc
    · exact hcontra_same_minus a e haS heS hae ha he
    · exact hcontra_same_plus c e hcS heS hce hc he
    · exact hcontra_same_minus c e hcS heS hce hc he
    · exact hcontra_same_plus a e haS heS hae ha he
    · exact hcontra_same_plus a c haS hcS hac ha hc
    · exact hcontra_same_plus a c haS hcS hac ha hc
  by_cases hd1 : ∃ n : ℤ, (b : ℝ) * (γ - u R₁) = (n : ℝ)
  · exact hpigeon R₂ R₃ R₄ (hmR₂ ▸ hr₂) (hmR₃ ▸ hr₃) (hmR₄ ▸ hr₄)
      (by rw [hmR₂, hmR₃]; exact h23) (by rw [hmR₂, hmR₄]; exact h24) (by rw [hmR₃, hmR₄]; exact h34)
      (hlock R₂ hR₂ hwR₂ fun n hn => hat_most_one_deg R₁ R₂ (by rw [hmR₁, hmR₂]; exact h12) hd1 ⟨n, hn⟩)
      (hlock R₃ hR₃ hwR₃ fun n hn => hat_most_one_deg R₁ R₃ (by rw [hmR₁, hmR₃]; exact h13) hd1 ⟨n, hn⟩)
      (hlock R₄ hR₄ hwR₄ fun n hn => hat_most_one_deg R₁ R₄ (by rw [hmR₁, hmR₄]; exact h14) hd1 ⟨n, hn⟩)
  · by_cases hd2 : ∃ n : ℤ, (b : ℝ) * (γ - u R₂) = (n : ℝ)
    · exact hpigeon R₁ R₃ R₄ (hmR₁ ▸ hr₁) (hmR₃ ▸ hr₃) (hmR₄ ▸ hr₄)
        (by rw [hmR₁, hmR₃]; exact h13) (by rw [hmR₁, hmR₄]; exact h14) (by rw [hmR₃, hmR₄]; exact h34)
        (hlock R₁ hR₁ hwR₁ fun n hn => hd1 ⟨n, hn⟩)
        (hlock R₃ hR₃ hwR₃ fun n hn => hat_most_one_deg R₂ R₃ (by rw [hmR₂, hmR₃]; exact h23) hd2 ⟨n, hn⟩)
        (hlock R₄ hR₄ hwR₄ fun n hn => hat_most_one_deg R₂ R₄ (by rw [hmR₂, hmR₄]; exact h24) hd2 ⟨n, hn⟩)
    · by_cases hd3 : ∃ n : ℤ, (b : ℝ) * (γ - u R₃) = (n : ℝ)
      · exact hpigeon R₁ R₂ R₄ (hmR₁ ▸ hr₁) (hmR₂ ▸ hr₂) (hmR₄ ▸ hr₄)
          (by rw [hmR₁, hmR₂]; exact h12) (by rw [hmR₁, hmR₄]; exact h14) (by rw [hmR₂, hmR₄]; exact h24)
          (hlock R₁ hR₁ hwR₁ fun n hn => hd1 ⟨n, hn⟩)
          (hlock R₂ hR₂ hwR₂ fun n hn => hd2 ⟨n, hn⟩)
          (hlock R₄ hR₄ hwR₄ fun n hn => hat_most_one_deg R₃ R₄ (by rw [hmR₃, hmR₄]; exact h34) hd3 ⟨n, hn⟩)
      · exact hpigeon R₁ R₂ R₃ (hmR₁ ▸ hr₁) (hmR₂ ▸ hr₂) (hmR₃ ▸ hr₃)
          (by rw [hmR₁, hmR₂]; exact h12) (by rw [hmR₁, hmR₃]; exact h13) (by rw [hmR₂, hmR₃]; exact h23)
          (hlock R₁ hR₁ hwR₁ fun n hn => hd1 ⟨n, hn⟩)
          (hlock R₂ hR₂ hwR₂ fun n hn => hd2 ⟨n, hn⟩)
          (hlock R₃ hR₃ hwR₃ fun n hn => hd3 ⟨n, hn⟩)

/-- Uniform shifted two-channel overlap decay under the weak `¬(b^V ∣ α ± 1)` condition! -/
theorem shifted_two_channel_overlap_decay_uniform_weak (b : ℕ) (hb : 2 ≤ b) (γ : ℝ)
    (hγ : ∀ n : ℤ, ((b : ℝ) - 1) * γ ≠ (n : ℝ)) (V : ℕ) (hV : 1 ≤ V) :
    ∃ C > (0 : ℝ), ∃ c > (0 : ℝ), ∀ α : ℕ, Nat.Coprime α b →
      ¬(b ^ V ∣ Int.natAbs ((α : ℤ) - 1)) → ¬(b ^ V ∣ Int.natAbs ((α : ℤ) + 1)) →
      ∀ L shift : ℕ, shiftedTwoChannelOverlap b γ L α shift ≤ C * ((b ^ L : ℕ) : ℝ) ^ (-c) := by
  set m := V + 4
  have hm_pos : 0 < m := by dsimp only [m]; omega
  have hbpos : 0 < b := by omega
  have hbm_pos : 0 < b ^ m := pow_pos hbpos m
  set K : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
  have hK_compact : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hK_nonempty : K.Nonempty := ⟨(0, 0), ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩⟩
  let valid : ℕ × ℕ → Prop := fun p =>
    Nat.Coprime p.1 b ∧ ¬(b ^ V ∣ Int.natAbs ((p.1 : ℤ) - 1)) ∧ ¬(b ^ V ∣ Int.natAbs ((p.1 : ℤ) + 1))
  have hex_max : ∀ p : ℕ × ℕ, valid p →
      ∃ M < (1 : ℝ), ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
        overlapContractF b γ m p.1 p.2 x y ≤ M := by
    intro p hp
    rcases hK_compact.exists_isMaxOn hK_nonempty
      (continuous_overlapContractF b γ m p.1 p.2).continuousOn with ⟨⟨x₀, y₀⟩, _, hmax⟩
    refine ⟨overlapContractF b γ m p.1 p.2 x₀ y₀,
      overlapContractF_lt_one_weak b hb γ hγ V hV p.1 p.2 hp.1 hp.2 x₀ y₀, ?_⟩
    intro x hx y hy; exact isMaxOn_iff.1 hmax (x, y) (Set.mk_mem_prod hx hy)
  classical
  set S : Finset (ℕ × ℕ) := (range (b ^ m) ×ˢ range (b ^ m)).filter valid
  have hex_ρ : ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧
      ∀ p ∈ S, ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
        overlapContractF b γ m p.1 p.2 x y ≤ ρ := by
    have hfin : ∀ T : Finset (ℕ × ℕ), (∀ p ∈ T, valid p) →
        ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧
          ∀ p ∈ T, ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
            overlapContractF b γ m p.1 p.2 x y ≤ ρ := by
      intro T; induction T using Finset.induction_on with
      | empty => intro _; exact ⟨1 / 2, by norm_num, by norm_num, fun p hp => by simp at hp⟩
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
  intro α hcop hnm hnp L shift
  have hαm_cop : Nat.Coprime (α % b ^ m) b := by
    have hcop_m : Nat.Coprime (α % b ^ m) (b ^ m) := by
      have hgcd : Nat.gcd (α % b ^ m) (b ^ m) = Nat.gcd α (b ^ m) := by rw [← Nat.gcd_rec, Nat.gcd_comm]
      exact Nat.coprime_iff_gcd_eq_one.2 (hgcd.trans (hcop.pow_right m).gcd_eq_one)
    exact hcop_m.coprime_dvd_right (dvd_pow_self b hm_pos.ne')
  have hbV_dvd_bm : b ^ V ∣ b ^ m := Nat.pow_dvd_pow b (by dsimp only [m]; omega)
  have hdiv_α : (α : ℤ) = ((α % b ^ m : ℕ) : ℤ) + ((α / b ^ m : ℕ) : ℤ) * ((b ^ m : ℕ) : ℤ) := by
    have hdm := Nat.div_add_mod α (b ^ m)
    have hZ : ((b ^ m * (α / b ^ m) + α % b ^ m : ℕ) : ℤ) = (α : ℤ) := by exact_mod_cast hdm
    rw [Nat.cast_add, Nat.cast_mul] at hZ; linarith
  have hbVZ : ((b ^ V : ℕ) : ℤ) ∣ ((b ^ m : ℕ) : ℤ) := Int.natCast_dvd_natCast.2 hbV_dvd_bm
  have hαm_nm : ¬(b ^ V ∣ Int.natAbs (((α % b ^ m : ℕ) : ℤ) - 1)) := by
    intro hdvd
    have hdvd_α : ((b ^ V : ℕ) : ℤ) ∣ ((α : ℤ) - 1) := by
      rw [show (α : ℤ) - 1 = (((α % b ^ m : ℕ) : ℤ) - 1) + ((α / b ^ m : ℕ) : ℤ) * ((b ^ m : ℕ) : ℤ) by linarith]
      exact dvd_add (Int.natCast_dvd.2 hdvd) (dvd_mul_of_dvd_right hbVZ _)
    exact hnm (by simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.2 hdvd_α)
  have hαm_np : ¬(b ^ V ∣ Int.natAbs (((α % b ^ m : ℕ) : ℤ) + 1)) := by
    intro hdvd
    have hdvd_α : ((b ^ V : ℕ) : ℤ) ∣ ((α : ℤ) + 1) := by
      rw [show (α : ℤ) + 1 = (((α % b ^ m : ℕ) : ℤ) + 1) + ((α / b ^ m : ℕ) : ℤ) * ((b ^ m : ℕ) : ℤ) by linarith]
      exact dvd_add (Int.natCast_dvd.2 hdvd) (dvd_mul_of_dvd_right hbVZ _)
    exact hnp (by simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.2 hdvd_α)
  have hstep : ∀ k : ℕ, shiftedTwoChannelOverlap b γ (k + m) α shift ≤
      ρ * shiftedTwoChannelOverlap b γ k α shift := by
    intro k
    refine shiftedTwoChannelOverlap_add_le_general b hb γ k m α shift ρ fun q_m hqm x hx y hy => ?_
    have hmemS : (α % b ^ m, q_m) ∈ S :=
      mem_filter.2 ⟨Finset.mk_mem_product (mem_range.2 (Nat.mod_lt α hbm_pos)) hqm, ⟨hαm_cop, hαm_nm, hαm_np⟩⟩
    exact hρ_bd (α % b ^ m, q_m) hmemS x hx y hy
  have hpow_bd : ∀ n : ℕ, shiftedTwoChannelOverlap b γ (n * m) α shift ≤ ρ ^ n := by
    intro n; induction n with
    | zero => simp [shiftedTwoChannelOverlap_zero]
    | succ n ih =>
      rw [Nat.succ_mul, pow_succ']
      exact (hstep (n * m)).trans (mul_le_mul_of_nonneg_left ih hρ0.le)
  have hle_div : shiftedTwoChannelOverlap b γ L α shift ≤ ρ ^ (L / m) :=
    (shiftedTwoChannelOverlap_le_of_le b hb γ α shift hcop (Nat.div_mul_le_self L m)).trans (hpow_bd (L / m))
  have hdiv_ge : ((L : ℝ) / (m : ℝ)) - 1 ≤ ((L / m : ℕ) : ℝ) := by
    have h1 : L < (L / m + 1) * m := by
      have := Nat.div_add_mod L m; have := Nat.mod_lt L hm_pos; nlinarith
    have h1R : (L : ℝ) < (((L / m : ℕ) : ℝ) + 1) * (m : ℝ) := by exact_mod_cast h1
    have hmR : (0 : ℝ) < (m : ℝ) := by positivity
    rw [sub_le_iff_le_add, div_le_iff₀ hmR]; linarith
  have hrpow : ρ ^ (L / m) ≤ ρ⁻¹ * ((b ^ L : ℕ) : ℝ) ^ (-c) := by
    have h1 : ρ ^ (L / m) = Real.exp (((L / m : ℕ) : ℝ) * Real.log ρ) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hρ0, mul_comm]
    have h2 : ρ⁻¹ * ((b ^ L : ℕ) : ℝ) ^ (-c) = Real.exp (((L : ℝ) / (m : ℝ) - 1) * Real.log ρ) := by
      have hbL_pos : (0 : ℝ) < ((b ^ L : ℕ) : ℝ) := by positivity
      rw [Real.rpow_def_of_pos hbL_pos, show ρ⁻¹ = Real.exp (-Real.log ρ) by
        rw [Real.exp_neg, Real.exp_log hρ0], ← Real.exp_add]
      congr 1; rw [Nat.cast_pow, Real.log_pow]; dsimp only [c]
      have hmR : (m : ℝ) ≠ 0 := by positivity
      field_simp [hlog_b.ne', hmR]; ring
    rw [h1, h2]; exact Real.exp_le_exp.2 (by nlinarith)
  exact hle_div.trans hrpow

/-! ### Part III: All-`k` (`¬(b ∣ k)`) Scale-Shift Martingale & Universal All-Base R2-A Closure -/

set_option maxHeartbeats 800000 in
lemma overlapContractF_six_eq_one_forces_lock (b : ℕ) (hb : 2 ≤ b) (γ : ℝ)
    (α_m q : ℕ) (hcop : Nat.Coprime α_m b) (x y : ℝ)
    (heq1 : overlapContractF b γ 6 α_m q x y = 1) :
    ∀ R₀ ∈ range (b ^ 5), chainWeight b γ 5 x R₀ ≠ 0 →
      (∀ n : ℤ, (b : ℝ) * (γ - (x + (R₀ : ℝ)) / ((b ^ 6 : ℕ) : ℝ)) ≠ (n : ℝ)) →
      (∃ n : ℤ, (x + (R₀ : ℝ)) / ((b ^ 6 : ℕ) : ℝ) -
        (y + (q : ℝ) + (α_m : ℝ) * (R₀ : ℝ)) / ((b ^ 6 : ℕ) : ℝ) = (n : ℝ)) ∨
      (∃ n : ℤ, (x + (R₀ : ℝ)) / ((b ^ 6 : ℕ) : ℝ) +
        (y + (q : ℝ) + (α_m : ℝ) * (R₀ : ℝ)) / ((b ^ 6 : ℕ) : ℝ) - 2 * γ = (n : ℝ)) := by
  have hbpos : 0 < b := by omega
  have hb5pos : 0 < b ^ 5 := pow_pos hbpos 5
  have hsum0 : ∑ R ∈ range (b ^ 6),
      (chainWeight b γ 6 x R - chainWeight b γ 6 y ((q + α_m * R) % b ^ 6)) ^ 2 = 0 := by
    have := overlapContractF_eq_one_sub_half_sq b hb γ 6 α_m q hcop x y; linarith
  have hpt : ∀ R ∈ range (b ^ 6),
      chainWeight b γ 6 x R = chainWeight b γ 6 y ((q + α_m * R) % b ^ 6) := by
    intro R hR
    have hsq0 : (chainWeight b γ 6 x R - chainWeight b γ 6 y ((q + α_m * R) % b ^ 6)) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 hsum0 R hR
    linarith [sq_eq_zero_iff.1 hsq0]
  intro R₀ hR₀ hnz hnd; have hR₀_lt := mem_range.1 hR₀
  have hpt5 : chainWeight b γ 5 x R₀ = chainWeight b γ 5 y ((q + α_m * R₀) % b ^ 5) := by
    have hsq_eq : chainWeight b γ 5 x R₀ ^ 2 = chainWeight b γ 5 y ((q + α_m * R₀) % b ^ 5) ^ 2 := by
      have hlhs : ∑ d ∈ range b, chainWeight b γ 6 x (R₀ + d * b ^ 5) ^ 2 =
          chainWeight b γ 5 x R₀ ^ 2 := by
        have hterm : ∀ d ∈ range b, chainWeight b γ 6 x (R₀ + d * b ^ 5) ^ 2 =
            chainWeight b γ 5 x R₀ ^ 2 *
              phi b γ ((x + (R₀ : ℝ)) / ((b ^ 6 : ℕ) : ℝ) + (d : ℝ) / (b : ℝ)) ^ 2 := by
          intro d _; rw [chainWeight_add_split b hb γ 5 1 x R₀ d, mul_pow]
          refine congrArg (HMul.hMul _) (congrArg (· ^ 2) ?_)
          unfold chainWeight; rw [Finset.prod_range_one]; refine congrArg (phi b γ) ?_
          have h2 : (b : ℝ) ≠ 0 := by positivity
          rw [pow_one]; push_cast; field_simp [h2]
        rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_phi_sq_eq_one b hb, mul_one]
      have hrhs : ∑ d ∈ range b,
          chainWeight b γ 6 y ((q + α_m * (R₀ + d * b ^ 5)) % b ^ 6) ^ 2 =
          chainWeight b γ 5 y ((q + α_m * R₀) % b ^ 5) ^ 2 := by
        set S₀ := (q + α_m * R₀) % b ^ 5; set Q₀ := (q + α_m * R₀) / b ^ 5
        have hS₀_lt : S₀ < b ^ 5 := Nat.mod_lt _ hb5pos
        have hmod_d : ∀ d : ℕ, (q + α_m * (R₀ + d * b ^ 5)) % b ^ 6 = S₀ + ((Q₀ + α_m * d) % b) * b ^ 5 := by
          intro d
          have hlin : q + α_m * (R₀ + d * b ^ 5) = S₀ + (Q₀ + α_m * d) * b ^ 5 := by
            have hdm := Nat.div_add_mod (q + α_m * R₀) (b ^ 5)
            change b ^ 5 * Q₀ + S₀ = q + α_m * R₀ at hdm; nlinarith
          rw [hlin, show b ^ 6 = b ^ 5 * b from pow_succ b 5]
          have hlt2 : S₀ + ((Q₀ + α_m * d) % b) * b ^ 5 < b ^ 5 * b := by
            have hmd := Nat.mod_lt (Q₀ + α_m * d) hbpos
            calc S₀ + ((Q₀ + α_m * d) % b) * b ^ 5 < b ^ 5 + ((Q₀ + α_m * d) % b) * b ^ 5 :=
                  Nat.add_lt_add_right hS₀_lt _
              _ = (((Q₀ + α_m * d) % b) + 1) * b ^ 5 := by ring
              _ ≤ b * b ^ 5 := Nat.mul_le_mul_right _ hmd
              _ = b ^ 5 * b := mul_comm _ _
          have hdiv_eq : S₀ + (Q₀ + α_m * d) * b ^ 5 =
              (S₀ + ((Q₀ + α_m * d) % b) * b ^ 5) + ((Q₀ + α_m * d) / b) * (b ^ 5 * b) := by
            have := Nat.div_add_mod (Q₀ + α_m * d) b; nlinarith
          rw [hdiv_eq, add_comm _ (((Q₀ + α_m * d) / b) * (b ^ 5 * b)),
            mul_comm ((Q₀ + α_m * d) / b), Nat.mul_add_mod, Nat.mod_eq_of_lt hlt2]
        simp_rw [hmod_d]
        have hinj : ∀ d₁ ∈ range b, ∀ d₂ ∈ range b,
            (Q₀ + α_m * d₁) % b = (Q₀ + α_m * d₂) % b → d₁ = d₂ := by
          intro d₁ hd₁ d₂ hd₂ h; have h1 := mem_range.1 hd₁; have h2 := mem_range.1 hd₂
          have hm3 : d₁ ≡ d₂ [MOD b] := Nat.ModEq.cancel_left_of_coprime hcop.symm
            (Nat.ModEq.add_left_cancel' Q₀ h)
          rw [Nat.ModEq, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hm3; exact hm3
        have hsurj : ∀ s ∈ range b, ∃ d ∈ range b, (Q₀ + α_m * d) % b = s := by
          have := Finset.surjOn_of_injOn_of_card_le (f := fun d => (Q₀ + α_m * d) % b)
            (s := range b) (t := range b) (fun d _ => mem_range.2 (Nat.mod_lt _ hbpos)) hinj le_rfl
          intro s hs; exact this hs
        have hbij : ∑ d ∈ range b, chainWeight b γ 6 y (S₀ + ((Q₀ + α_m * d) % b) * b ^ 5) ^ 2 =
            ∑ s ∈ range b, chainWeight b γ 6 y (S₀ + s * b ^ 5) ^ 2 :=
          Finset.sum_bij (fun d _ => (Q₀ + α_m * d) % b) (fun d _ => mem_range.2 (Nat.mod_lt _ hbpos)) hinj
            (fun s hs => by rcases hsurj s hs with ⟨d, hd, hdeq⟩; exact ⟨d, hd, hdeq⟩) (fun _ _ => rfl)
        rw [hbij]
        have hterm : ∀ s ∈ range b, chainWeight b γ 6 y (S₀ + s * b ^ 5) ^ 2 =
            chainWeight b γ 5 y S₀ ^ 2 *
              phi b γ ((y + (S₀ : ℝ)) / ((b ^ 6 : ℕ) : ℝ) + (s : ℝ) / (b : ℝ)) ^ 2 := by
          intro s _; rw [chainWeight_add_split b hb γ 5 1 y S₀ s, mul_pow]
          refine congrArg (HMul.hMul _) (congrArg (· ^ 2) ?_)
          unfold chainWeight; rw [Finset.prod_range_one, zero_add, pow_one]; refine congrArg (phi b γ) ?_
          have h2 : (b : ℝ) ≠ 0 := by positivity
          have h5 : ((b ^ 5 : ℕ) : ℝ) ≠ 0 := by positivity
          have h6 : ((b ^ 6 : ℕ) : ℝ) = ((b ^ 5 : ℕ) : ℝ) * (b : ℝ) := by rw [pow_succ]; push_cast; rfl
          rw [h6]; push_cast; field_simp [h2]
        rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_phi_sq_eq_one b hb, mul_one]
      have heq_sums : ∑ d ∈ range b, chainWeight b γ 6 x (R₀ + d * b ^ 5) ^ 2 =
          ∑ d ∈ range b, chainWeight b γ 6 y ((q + α_m * (R₀ + d * b ^ 5)) % b ^ 6) ^ 2 := by
        refine Finset.sum_congr rfl fun d hd => ?_; have hd_lt := mem_range.1 hd
        have hmem : R₀ + d * b ^ 5 ∈ range (b ^ 6) := by
          rw [mem_range, pow_succ]
          calc R₀ + d * b ^ 5 < b ^ 5 + d * b ^ 5 := Nat.add_lt_add_right hR₀_lt _
            _ = (d + 1) * b ^ 5 := by ring
            _ ≤ b * b ^ 5 := Nat.mul_le_mul_right _ hd_lt
            _ = b ^ 5 * b := mul_comm _ _
        rw [hpt _ hmem]
      linarith
    nlinarith [chainWeight_nonneg b γ 5 x R₀, chainWeight_nonneg b γ 5 y ((q + α_m * R₀) % b ^ 5)]
  have hphi_eq : ∀ d ∈ range b,
      phi b γ ((x + (R₀ : ℝ)) / ((b ^ 6 : ℕ) : ℝ) + (d : ℝ) / (b : ℝ)) =
      phi b γ ((y + (q : ℝ) + (α_m : ℝ) * (R₀ : ℝ)) / ((b ^ 6 : ℕ) : ℝ) +
        ((α_m * d : ℕ) : ℝ) / (b : ℝ)) := by
    intro d hd; have hd_lt := mem_range.1 hd
    have hmem : R₀ + d * b ^ 5 ∈ range (b ^ 6) := by
      rw [mem_range, pow_succ]
      calc R₀ + d * b ^ 5 < b ^ 5 + d * b ^ 5 := Nat.add_lt_add_right hR₀_lt _
        _ = (d + 1) * b ^ 5 := by ring
        _ ≤ b * b ^ 5 := Nat.mul_le_mul_right _ hd_lt
        _ = b ^ 5 * b := mul_comm _ _
    have htop := hpt (R₀ + d * b ^ 5) hmem
    have hlhs : chainWeight b γ 6 x (R₀ + d * b ^ 5) =
        chainWeight b γ 5 x R₀ *
          phi b γ ((x + (R₀ : ℝ)) / ((b ^ 6 : ℕ) : ℝ) + (d : ℝ) / (b : ℝ)) := by
      rw [chainWeight_add_split b hb γ 5 1 x R₀ d]; refine congrArg (HMul.hMul _) ?_
      unfold chainWeight; rw [Finset.prod_range_one, zero_add, pow_one]; refine congrArg (phi b γ) ?_
      have h2 : (b : ℝ) ≠ 0 := by positivity
      have h5 : ((b ^ 5 : ℕ) : ℝ) ≠ 0 := by positivity
      have h6 : ((b ^ 6 : ℕ) : ℝ) = ((b ^ 5 : ℕ) : ℝ) * (b : ℝ) := by rw [pow_succ]; push_cast; rfl
      rw [h6]; push_cast; field_simp [h2]
    have hrhs : chainWeight b γ 6 y ((q + α_m * (R₀ + d * b ^ 5)) % b ^ 6) =
        chainWeight b γ 5 y ((q + α_m * R₀) % b ^ 5) *
          phi b γ ((y + (q : ℝ) + (α_m : ℝ) * (R₀ : ℝ)) / ((b ^ 6 : ℕ) : ℝ) +
            ((α_m * d : ℕ) : ℝ) / (b : ℝ)) := by
      set N := q + α_m * (R₀ + d * b ^ 5)
      have hdivN : N = N % b ^ 6 + (N / b ^ 6) * b ^ 6 := by
        have := Nat.div_add_mod N (b ^ 6); rw [mul_comm] at this; linarith
      have hcw_mod : chainWeight b γ 6 y (N % b ^ 6) = chainWeight b γ 6 y N := by
        have h1 := (chainWeight_mod b hb γ 6 y (N % b ^ 6) (N / b ^ 6)).symm
        rwa [← hdivN] at h1
      rw [hcw_mod, chainWeight_add b γ 5 1 y N]
      have hcw5 : chainWeight b γ 5 y N = chainWeight b γ 5 y ((q + α_m * R₀) % b ^ 5) := by
        have hN_split : N = (q + α_m * R₀) % b ^ 5 + ((q + α_m * R₀) / b ^ 5 + α_m * d) * b ^ 5 := by
          have := Nat.div_add_mod (q + α_m * R₀) (b ^ 5); dsimp only [N]; nlinarith
        rw [hN_split]; exact chainWeight_mod b hb γ 5 y _ _
      rw [hcw5]; refine congrArg (HMul.hMul _) ?_; unfold chainWeight; rw [Finset.prod_range_one, zero_add, pow_one]
      refine congrArg (phi b γ) ?_
      have h2 : (b : ℝ) ≠ 0 := by positivity
      have h5 : ((b ^ 5 : ℕ) : ℝ) ≠ 0 := by positivity
      have h6 : ((b ^ 6 : ℕ) : ℝ) = ((b ^ 5 : ℕ) : ℝ) * (b : ℝ) := by rw [pow_succ]; push_cast; rfl
      dsimp only [N]; rw [h6]; push_cast; field_simp [h2]; ring
    rw [hlhs, hrhs, ← hpt5] at htop; exact mul_left_cancel₀ hnz htop
  by_cases hb2 : b = 2
  · subst hb2
    have h0 := hphi_eq 0 (mem_range.2 (by omega))
    simp only [Nat.cast_zero, mul_zero, zero_div, add_zero] at h0
    exact phi_two_eq_forces_phase γ _ _ h0
  · have hb3 : 3 ≤ b := by omega
    rcases phi_eq_all_digits_forces_phase b hb3 γ _ _ α_m hcop hnd hphi_eq with ⟨_, h⟩ | ⟨_, h⟩
    · left; exact h
    · right; exact h

lemma exists_three_nonzero_five (b : ℕ) (hb : 2 ≤ b) (γ : ℝ)
    (hγ : ∀ n : ℤ, ((b : ℝ) - 1) * γ ≠ (n : ℝ)) (x : ℝ) :
    ∃ R₁ ∈ range (b ^ 5), ∃ R₂ ∈ range (b ^ 5), ∃ R₃ ∈ range (b ^ 5),
      R₁ ≠ R₂ ∧ R₁ ≠ R₃ ∧ R₂ ≠ R₃ ∧
      chainWeight b γ 5 x R₁ ≠ 0 ∧ chainWeight b γ 5 x R₂ ≠ 0 ∧ chainWeight b γ 5 x R₃ ≠ 0 := by
  rcases exists_padic_branch_set b hb γ hγ 2 (by norm_num) x with ⟨S4, hS4_sub, hS4_card, hS4_nz, _⟩
  have h4 : S4.card = 4 := by simpa using hS4_card
  rcases Finset.card_eq_succ.1 h4 with ⟨r₁, S3, hr1n, rfl, h3⟩
  rcases Finset.card_eq_succ.1 h3 with ⟨r₂, S2, hr2n, rfl, h2⟩
  rcases Finset.card_eq_succ.1 h2 with ⟨r₃, S1, _, rfl, _⟩
  have hext : ∀ r ∈ insert r₁ (insert r₂ (insert r₃ S1)),
      ∃ R ∈ range (b ^ 5), R % b ^ 4 = r ∧ chainWeight b γ 5 x R ≠ 0 := by
    intro r hr; have hr_lt := mem_range.1 (hS4_sub hr)
    have hsum1 := sum_chainWeight_sq_eq_one b hb γ 1 ((x + (r : ℝ)) / ((b ^ 4 : ℕ) : ℝ))
    have hex_t : ∃ t ∈ range b, chainWeight b γ 1 ((x + (r : ℝ)) / ((b ^ 4 : ℕ) : ℝ)) t ≠ 0 := by
      by_contra hall; push Not at hall
      have h0 : ∑ t ∈ range (b ^ 1), chainWeight b γ 1 ((x + (r : ℝ)) / ((b ^ 4 : ℕ) : ℝ)) t ^ 2 = 0 :=
        Finset.sum_eq_zero fun t ht => by rw [pow_one] at ht; rw [hall t ht]; ring
      linarith
    rcases hex_t with ⟨t, ht, hwt⟩; have ht_lt := mem_range.1 ht
    refine ⟨r + t * b ^ 4, ?_, ?_, ?_⟩
    · rw [mem_range, pow_succ]
      calc r + t * b ^ 4 < b ^ 4 + t * b ^ 4 := Nat.add_lt_add_right hr_lt _
        _ = (t + 1) * b ^ 4 := by ring
        _ ≤ b * b ^ 4 := Nat.mul_le_mul_right _ ht_lt
        _ = b ^ 4 * b := mul_comm _ _
    · rw [add_comm, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr_lt]
    · rw [chainWeight_add_split b hb γ 4 1 x r t]
      exact mul_ne_zero (hS4_nz r hr) (by simpa only [Nat.cast_pow] using hwt)
  rcases hext r₁ (by simp) with ⟨R₁, hR₁, hm1, hwR₁⟩
  rcases hext r₂ (by simp) with ⟨R₂, hR₂, hm2, hwR₂⟩
  rcases hext r₃ (by simp) with ⟨R₃, hR₃, hm3, hwR₃⟩
  exact ⟨R₁, hR₁, R₂, hR₂, R₃, hR₃,
    fun h => hr1n (by simp [← hm1, ← hm2, h]),
    fun h => hr1n (by simp [← hm1, ← hm3, h]),
    fun h => hr2n (by simp [← hm2, ← hm3, h]),
    hwR₁, hwR₂, hwR₃⟩

theorem overlapContractF_shift_plus_lt_one (b : ℕ) (hb : 2 ≤ b) (γ : ℝ)
    (hγ : ∀ n : ℤ, ((b : ℝ) - 1) * γ ≠ (n : ℝ)) (q : ℕ) (hq1 : 2 ≤ q) (hq2 : q ≤ b ^ 6 - 2)
    (x y : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    overlapContractF b γ 6 1 q x y < 1 := by
  have hb6_pos : (0 : ℝ) < ((b ^ 6 : ℕ) : ℝ) := by positivity
  refine lt_of_le_of_ne (overlapContractF_le_one b hb γ 6 1 q (Nat.coprime_one_left b) x y) fun heq1 => ?_
  have hlock := overlapContractF_six_eq_one_forces_lock b hb γ 1 q (Nat.coprime_one_left b) x y heq1
  have hno_minus : ∀ R₀ : ℕ, ¬∃ n : ℤ,
      (x + (R₀ : ℝ)) / ((b ^ 6 : ℕ) : ℝ) - (y + (q : ℝ) + (1 : ℕ) * (R₀ : ℝ)) / ((b ^ 6 : ℕ) : ℝ) = (n : ℝ) := by
    rintro R₀ ⟨n, hn⟩
    have hsimp : (x - y - (q : ℝ)) / ((b ^ 6 : ℕ) : ℝ) = (n : ℝ) := by
      have : (x + (R₀ : ℝ)) / ((b ^ 6 : ℕ) : ℝ) - (y + (q : ℝ) + ((1 : ℕ) : ℝ) * (R₀ : ℝ)) / ((b ^ 6 : ℕ) : ℝ) =
          (x - y - (q : ℝ)) / ((b ^ 6 : ℕ) : ℝ) := by push_cast; ring
      linarith
    have hlt0 : x - y - (q : ℝ) < 0 := by
      have hq2R : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
      linarith [hx.2, hy.1]
    have hgt : -((b ^ 6 : ℕ) : ℝ) < x - y - (q : ℝ) := by
      have hb6_ge2 : 2 ≤ b ^ 6 := by have : 2 ^ 6 ≤ b ^ 6 := Nat.pow_le_pow_left hb 6; omega
      have hq2R : (q : ℝ) ≤ ((b ^ 6 : ℕ) : ℝ) - 2 := by
        have : (q : ℝ) ≤ ((b ^ 6 - 2 : ℕ) : ℝ) := by exact_mod_cast hq2
        rw [Nat.cast_sub hb6_ge2, Nat.cast_ofNat] at this; exact this
      linarith [hx.1, hy.2]
    have hnZ1 : n < 0 := by exact_mod_cast (by rw [← hsimp]; exact div_neg_of_neg_of_pos hlt0 hb6_pos : (n : ℝ) < 0)
    have hnZ2 : -1 < n := by exact_mod_cast (by rw [← hsimp, lt_div_iff₀ hb6_pos]; linarith : (-1 : ℝ) < (n : ℝ))
    omega
  have hplus_uniq : ∀ R₁ ∈ range (b ^ 5), ∀ R₂ ∈ range (b ^ 5), R₁ ≠ R₂ →
      (∃ n : ℤ, (x + (R₁ : ℝ)) / ((b ^ 6 : ℕ) : ℝ) + (y + (q : ℝ) + (1 : ℕ) * (R₁ : ℝ)) / ((b ^ 6 : ℕ) : ℝ) - 2 * γ = (n : ℝ)) →
      (∃ n : ℤ, (x + (R₂ : ℝ)) / ((b ^ 6 : ℕ) : ℝ) + (y + (q : ℝ) + (1 : ℕ) * (R₂ : ℝ)) / ((b ^ 6 : ℕ) : ℝ) - 2 * γ = (n : ℝ)) →
      False := by
    rintro R₁ hR₁ R₂ hR₂ hne ⟨n₁, hn₁⟩ ⟨n₂, hn₂⟩
    have h1 := mem_range.1 hR₁; have h2 := mem_range.1 hR₂
    have hdiff : (2 * ((R₁ : ℝ) - (R₂ : ℝ))) / ((b ^ 6 : ℕ) : ℝ) = ((n₁ - n₂ : ℤ) : ℝ) := by
      push_cast at hn₁ hn₂ ⊢; field_simp [hb6_pos.ne'] at hn₁ hn₂ ⊢; linarith
    have hmulZ : 2 * ((R₁ : ℤ) - (R₂ : ℤ)) = ((b ^ 6 : ℕ) : ℤ) * (n₁ - n₂) := by
      exact_mod_cast (by field_simp [hb6_pos.ne'] at hdiff; linarith :
        2 * ((R₁ : ℝ) - (R₂ : ℝ)) = ((b ^ 6 : ℕ) : ℝ) * ((n₁ - n₂ : ℤ) : ℝ))
    have hb6_ge : 2 * ((b ^ 5 : ℕ) : ℤ) ≤ ((b ^ 6 : ℕ) : ℤ) := by
      exact_mod_cast (by rw [show b ^ 6 = b * b ^ 5 from pow_succ' b 5]; exact Nat.mul_le_mul_right _ hb : 2 * b ^ 5 ≤ b ^ 6)
    have hne0 : n₁ - n₂ ≠ 0 := by intro h0; rw [h0, mul_zero] at hmulZ; omega
    have habs : ((b ^ 6 : ℕ) : ℤ) ≤ |2 * ((R₁ : ℤ) - (R₂ : ℤ))| := by
      rw [hmulZ, abs_mul, abs_of_nonneg (by positivity)]; nlinarith [Int.one_le_abs hne0]
    have hlt : |2 * ((R₁ : ℤ) - (R₂ : ℤ))| < 2 * ((b ^ 5 : ℕ) : ℤ) := by rw [abs_lt]; constructor <;> omega
    omega
  have hdeg_uniq : ∀ R₁ ∈ range (b ^ 5), ∀ R₂ ∈ range (b ^ 5), R₁ ≠ R₂ →
      (∃ n : ℤ, (b : ℝ) * (γ - (x + (R₁ : ℝ)) / ((b ^ 6 : ℕ) : ℝ)) = (n : ℝ)) →
      (∃ n : ℤ, (b : ℝ) * (γ - (x + (R₂ : ℝ)) / ((b ^ 6 : ℕ) : ℝ)) = (n : ℝ)) → False := by
    rintro R₁ hR₁ R₂ hR₂ hne ⟨n₁, hn₁⟩ ⟨n₂, hn₂⟩
    have h1 := mem_range.1 hR₁; have h2 := mem_range.1 hR₂
    have hbR : (b : ℝ) ≠ 0 := by positivity
    have hb5R : ((b ^ 5 : ℕ) : ℝ) ≠ 0 := by positivity
    have hpow : ((b ^ 6 : ℕ) : ℝ) = (b : ℝ) * ((b ^ 5 : ℕ) : ℝ) := by rw [pow_succ']; push_cast; rfl
    have hdiff : ((R₂ : ℝ) - (R₁ : ℝ)) / ((b ^ 5 : ℕ) : ℝ) = ((n₁ - n₂ : ℤ) : ℝ) := by
      have hsub : (b : ℝ) * (γ - (x + (R₁ : ℝ)) / ((b ^ 6 : ℕ) : ℝ)) -
          (b : ℝ) * (γ - (x + (R₂ : ℝ)) / ((b ^ 6 : ℕ) : ℝ)) = ((n₁ - n₂ : ℤ) : ℝ) := by rw [hn₁, hn₂]; push_cast; ring
      rw [← hsub, hpow]; field_simp [hbR, hb5R]; ring
    have hmulZ : (R₂ : ℤ) - (R₁ : ℤ) = ((b ^ 5 : ℕ) : ℤ) * (n₁ - n₂) := by
      exact_mod_cast (by field_simp [hb5R] at hdiff; linarith :
        (R₂ : ℝ) - (R₁ : ℝ) = ((b ^ 5 : ℕ) : ℝ) * ((n₁ - n₂ : ℤ) : ℝ))
    have hne0 : n₁ - n₂ ≠ 0 := by intro h0; rw [h0, mul_zero] at hmulZ; omega
    have habs : ((b ^ 5 : ℕ) : ℤ) ≤ |(R₂ : ℤ) - (R₁ : ℤ)| := by
      rw [hmulZ, abs_mul, abs_of_nonneg (by positivity)]; nlinarith [Int.one_le_abs hne0]
    have hlt : |(R₂ : ℤ) - (R₁ : ℤ)| < ((b ^ 5 : ℕ) : ℤ) := by rw [abs_lt]; constructor <;> omega
    omega
  rcases exists_three_nonzero_five b hb γ hγ x with ⟨R₁, hR₁, R₂, hR₂, R₃, hR₃, h12, h13, h23, hw1, hw2, hw3⟩
  have hget_plus : ∀ R ∈ range (b ^ 5), chainWeight b γ 5 x R ≠ 0 →
      (∀ n : ℤ, (b : ℝ) * (γ - (x + (R : ℝ)) / ((b ^ 6 : ℕ) : ℝ)) ≠ (n : ℝ)) →
      ∃ n : ℤ, (x + (R : ℝ)) / ((b ^ 6 : ℕ) : ℝ) + (y + (q : ℝ) + (1 : ℕ) * (R : ℝ)) / ((b ^ 6 : ℕ) : ℝ) - 2 * γ = (n : ℝ) :=
    fun R hR hw hnd => (hlock R hR hw hnd).resolve_left (hno_minus R)
  by_cases hd1 : ∃ n : ℤ, (b : ℝ) * (γ - (x + (R₁ : ℝ)) / ((b ^ 6 : ℕ) : ℝ)) = (n : ℝ)
  · exact hplus_uniq R₂ hR₂ R₃ hR₃ h23
      (hget_plus R₂ hR₂ hw2 fun n hn => hdeg_uniq R₁ hR₁ R₂ hR₂ h12 hd1 ⟨n, hn⟩)
      (hget_plus R₃ hR₃ hw3 fun n hn => hdeg_uniq R₁ hR₁ R₃ hR₃ h13 hd1 ⟨n, hn⟩)
  · by_cases hd2 : ∃ n : ℤ, (b : ℝ) * (γ - (x + (R₂ : ℝ)) / ((b ^ 6 : ℕ) : ℝ)) = (n : ℝ)
    · exact hplus_uniq R₁ hR₁ R₃ hR₃ h13
        (hget_plus R₁ hR₁ hw1 fun n hn => hd1 ⟨n, hn⟩)
        (hget_plus R₃ hR₃ hw3 fun n hn => hdeg_uniq R₂ hR₂ R₃ hR₃ h23 hd2 ⟨n, hn⟩)
    · exact hplus_uniq R₁ hR₁ R₂ hR₂ h12
        (hget_plus R₁ hR₁ hw1 fun n hn => hd1 ⟨n, hn⟩)
        (hget_plus R₂ hR₂ hw2 fun n hn => hd2 ⟨n, hn⟩)

noncomputable def qBad0 (b : ℕ) (γ : ℝ) : ℕ :=
  Int.toNat ⌊(2 * γ - (⌊2 * γ⌋ : ℝ)) * ((b ^ 6 : ℕ) : ℝ)⌋

lemma qBad0_bounds (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) :
    qBad0 b γ < b ^ 6 ∧
    ((qBad0 b γ : ℕ) : ℝ) ≤ (2 * γ - (⌊2 * γ⌋ : ℝ)) * ((b ^ 6 : ℕ) : ℝ) ∧
    (2 * γ - (⌊2 * γ⌋ : ℝ)) * ((b ^ 6 : ℕ) : ℝ) < ((qBad0 b γ : ℕ) : ℝ) + 1 := by
  have hb6_pos : (0 : ℝ) < ((b ^ 6 : ℕ) : ℝ) := by positivity
  have hfrac0 : 0 ≤ 2 * γ - (⌊2 * γ⌋ : ℝ) := sub_nonneg.2 (Int.floor_le _)
  have hfrac1 : 2 * γ - (⌊2 * γ⌋ : ℝ) < 1 := sub_lt_iff_lt_add'.2 (Int.lt_floor_add_one _)
  set t : ℝ := (2 * γ - (⌊2 * γ⌋ : ℝ)) * ((b ^ 6 : ℕ) : ℝ)
  have htlt : t < ((b ^ 6 : ℕ) : ℝ) := by
    calc t = (2 * γ - (⌊2 * γ⌋ : ℝ)) * ((b ^ 6 : ℕ) : ℝ) := rfl
      _ < 1 * ((b ^ 6 : ℕ) : ℝ) := mul_lt_mul_of_pos_right hfrac1 hb6_pos
      _ = ((b ^ 6 : ℕ) : ℝ) := one_mul _
  have hfl0 : (0 : ℤ) ≤ ⌊t⌋ := Int.floor_nonneg.2 (mul_nonneg hfrac0 hb6_pos.le)
  have hcast : ((Int.toNat ⌊t⌋ : ℕ) : ℝ) = (⌊t⌋ : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hfl0
  refine ⟨?_, ?_, ?_⟩
  · have : ((qBad0 b γ : ℕ) : ℝ) < ((b ^ 6 : ℕ) : ℝ) := by
      dsimp only [qBad0]; rw [hcast]; exact (Int.floor_le t).trans_lt htlt
    exact_mod_cast this
  · dsimp only [qBad0]; rw [hcast]; exact Int.floor_le t
  · dsimp only [qBad0]; rw [hcast]; exact Int.lt_floor_add_one t

noncomputable def badSetMinus3 (b : ℕ) (γ : ℝ) : Finset ℕ :=
  {qBad0 b γ, (qBad0 b γ + b ^ 6 - 1) % b ^ 6, (qBad0 b γ + b ^ 6 - 2) % b ^ 6}

theorem overlapContractF_shift_minus_lt_one (b : ℕ) (hb : 2 ≤ b) (γ : ℝ)
    (hγ : ∀ n : ℤ, ((b : ℝ) - 1) * γ ≠ (n : ℝ)) (q : ℕ) (hq : q ∈ range (b ^ 6))
    (hnotbad : q ∉ badSetMinus3 b γ) (x y : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    overlapContractF b γ 6 (b ^ 6 - 1) q x y < 1 := by
  have hb6_ge4 : 4 ≤ b ^ 6 := by have : 2 ^ 6 ≤ b ^ 6 := Nat.pow_le_pow_left hb 6; omega
  have hb6_pos : (0 : ℝ) < ((b ^ 6 : ℕ) : ℝ) := by positivity
  have hcop : Nat.Coprime (b ^ 6 - 1) b := by
    have hcop6 : Nat.Coprime (b ^ 6 - 1) (b ^ 6) := by
      rw [show b ^ 6 = (b ^ 6 - 1) + 1 by omega]; exact Nat.coprime_self_add_right.2 (Nat.coprime_one_right _)
    exact hcop6.coprime_dvd_right (dvd_pow_self b (by norm_num))
  refine lt_of_le_of_ne (overlapContractF_le_one b hb γ 6 (b ^ 6 - 1) q hcop x y) fun heq1 => ?_
  have hlock := overlapContractF_six_eq_one_forces_lock b hb γ (b ^ 6 - 1) q hcop x y heq1
  have hno_plus : ∀ R₀ : ℕ, ¬∃ n : ℤ,
      (x + (R₀ : ℝ)) / ((b ^ 6 : ℕ) : ℝ) +
      (y + (q : ℝ) + ((b ^ 6 - 1 : ℕ) : ℝ) * (R₀ : ℝ)) / ((b ^ 6 : ℕ) : ℝ) - 2 * γ = (n : ℝ) := by
    rintro R₀ ⟨n, hn⟩
    have hbm1 : ((b ^ 6 - 1 : ℕ) : ℝ) = ((b ^ 6 : ℕ) : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ b ^ 6)]; norm_num
    rw [hbm1] at hn
    have hsimp : (x + y + (q : ℝ)) / ((b ^ 6 : ℕ) : ℝ) - 2 * γ = ((n - (R₀ : ℤ) : ℤ) : ℝ) := by
      have hbR : (b : ℝ) ≠ 0 := by positivity
      push_cast at hn ⊢; field_simp [hbR] at hn ⊢; linarith
    set m : ℤ := n - (R₀ : ℤ) + ⌊2 * γ⌋
    set t : ℝ := (2 * γ - (⌊2 * γ⌋ : ℝ)) * ((b ^ 6 : ℕ) : ℝ)
    have hxyq : x + y + (q : ℝ) = t + (m : ℝ) * ((b ^ 6 : ℕ) : ℝ) := by
      have hbR : (b : ℝ) ≠ 0 := by positivity
      dsimp only [m, t]; push_cast at hsimp ⊢; field_simp [hbR] at hsimp; linarith
    rcases qBad0_bounds b hb γ with ⟨hqb_lt, hqb_le, hqb_gt⟩
    have hq_lt := mem_range.1 hq
    have hq_ltR : (q : ℝ) < ((b ^ 6 : ℕ) : ℝ) := by exact_mod_cast hq_lt
    have hm_cases : m = 0 ∨ m = 1 := by
      have hm_gt : (-1 : ℝ) < (m : ℝ) := by
        have : -((b ^ 6 : ℕ) : ℝ) < (m : ℝ) * ((b ^ 6 : ℕ) : ℝ) := by
          have : t < ((b ^ 6 : ℕ) : ℝ) := hqb_gt.trans_le (by exact_mod_cast hqb_lt)
          linarith [hx.1, hy.1]
        nlinarith
      have hm_lt : (m : ℝ) < 2 := by
        have : (m : ℝ) * ((b ^ 6 : ℕ) : ℝ) < 2 * ((b ^ 6 : ℕ) : ℝ) := by
          have : (4 : ℝ) ≤ ((b ^ 6 : ℕ) : ℝ) := by exact_mod_cast hb6_ge4
          have : (0 : ℝ) ≤ t := le_trans (by positivity) hqb_le
          linarith [hx.2, hy.2]
        nlinarith
      have h1 : -1 < m := by exact_mod_cast hm_gt
      have h2 : m < 2 := by exact_mod_cast hm_lt
      omega
    have hq_range : ((qBad0 b γ : ℤ) - 2 : ℤ) ≤ (q : ℤ) - m * ((b ^ 6 : ℕ) : ℤ) ∧
        (q : ℤ) - m * ((b ^ 6 : ℕ) : ℤ) ≤ (qBad0 b γ : ℤ) := by
      constructor
      · exact_mod_cast (by linarith [hx.2, hy.2] : ((qBad0 b γ : ℝ) - 2) ≤ (q : ℝ) - (m : ℝ) * ((b ^ 6 : ℕ) : ℝ))
      · have hltZ : (q : ℤ) - m * ((b ^ 6 : ℕ) : ℤ) < (qBad0 b γ : ℤ) + 1 := by
          exact_mod_cast (by linarith [hx.1, hy.1] : (q : ℝ) - (m : ℝ) * ((b ^ 6 : ℕ) : ℝ) < (qBad0 b γ : ℝ) + 1)
        omega
    apply hnotbad; unfold badSetMinus3; simp only [Finset.mem_insert, Finset.mem_singleton]
    have hval : (q : ℤ) - m * ((b ^ 6 : ℕ) : ℤ) = (qBad0 b γ : ℤ) ∨
        (q : ℤ) - m * ((b ^ 6 : ℕ) : ℤ) = (qBad0 b γ : ℤ) - 1 ∨
        (q : ℤ) - m * ((b ^ 6 : ℕ) : ℤ) = (qBad0 b γ : ℤ) - 2 := by omega
    rcases hm_cases with hm0 | hm1
    · rw [hm0] at hval; simp only [zero_mul, sub_zero] at hval
      rcases hval with h | h | h
      · left; omega
      · right; left
        rw [show qBad0 b γ + b ^ 6 - 1 = q + 1 * b ^ 6 by omega, add_comm, one_mul, Nat.add_mod_left, Nat.mod_eq_of_lt hq_lt]
      · right; right
        rw [show qBad0 b γ + b ^ 6 - 2 = q + 1 * b ^ 6 by omega, add_comm, one_mul, Nat.add_mod_left, Nat.mod_eq_of_lt hq_lt]
    · rw [hm1] at hval; simp only [one_mul] at hval
      rcases hval with h | h | h
      · omega
      · right; left; rw [show qBad0 b γ + b ^ 6 - 1 = q by omega, Nat.mod_eq_of_lt hq_lt]
      · right; right; rw [show qBad0 b γ + b ^ 6 - 2 = q by omega, Nat.mod_eq_of_lt hq_lt]
  have hminus_uniq : ∀ R₁ ∈ range (b ^ 5), ∀ R₂ ∈ range (b ^ 5), R₁ ≠ R₂ →
      (∃ n : ℤ, (x + (R₁ : ℝ)) / ((b ^ 6 : ℕ) : ℝ) - (y + (q : ℝ) + ((b ^ 6 - 1 : ℕ) : ℝ) * (R₁ : ℝ)) / ((b ^ 6 : ℕ) : ℝ) = (n : ℝ)) →
      (∃ n : ℤ, (x + (R₂ : ℝ)) / ((b ^ 6 : ℕ) : ℝ) - (y + (q : ℝ) + ((b ^ 6 - 1 : ℕ) : ℝ) * (R₂ : ℝ)) / ((b ^ 6 : ℕ) : ℝ) = (n : ℝ)) →
      False := by
    rintro R₁ hR₁ R₂ hR₂ hne ⟨n₁, hn₁⟩ ⟨n₂, hn₂⟩
    have h1 := mem_range.1 hR₁; have h2 := mem_range.1 hR₂
    have hbm1 : ((b ^ 6 - 1 : ℕ) : ℝ) = ((b ^ 6 : ℕ) : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ b ^ 6)]; norm_num
    rw [hbm1] at hn₁ hn₂
    have hdiff : (2 * ((R₁ : ℝ) - (R₂ : ℝ))) / ((b ^ 6 : ℕ) : ℝ) = (((n₁ + (R₁ : ℤ)) - (n₂ + (R₂ : ℤ)) : ℤ) : ℝ) := by
      have hbR : (b : ℝ) ≠ 0 := by positivity
      push_cast at hn₁ hn₂ ⊢; field_simp [hbR] at hn₁ hn₂ ⊢; linarith
    set dZ : ℤ := (n₁ + (R₁ : ℤ)) - (n₂ + (R₂ : ℤ))
    have hmulZ : 2 * ((R₁ : ℤ) - (R₂ : ℤ)) = ((b ^ 6 : ℕ) : ℤ) * dZ := by
      exact_mod_cast (by dsimp only [dZ]; field_simp [hb6_pos.ne'] at hdiff; linarith :
        2 * ((R₁ : ℝ) - (R₂ : ℝ)) = ((b ^ 6 : ℕ) : ℝ) * (dZ : ℝ))
    have hb6_ge : 2 * ((b ^ 5 : ℕ) : ℤ) ≤ ((b ^ 6 : ℕ) : ℤ) := by
      exact_mod_cast (by rw [show b ^ 6 = b * b ^ 5 from pow_succ' b 5]; exact Nat.mul_le_mul_right _ hb : 2 * b ^ 5 ≤ b ^ 6)
    have hne0 : dZ ≠ 0 := by intro h0; rw [h0, mul_zero] at hmulZ; omega
    have habs : ((b ^ 6 : ℕ) : ℤ) ≤ |2 * ((R₁ : ℤ) - (R₂ : ℤ))| := by
      rw [hmulZ, abs_mul, abs_of_nonneg (by positivity)]; nlinarith [Int.one_le_abs hne0]
    have hlt : |2 * ((R₁ : ℤ) - (R₂ : ℤ))| < 2 * ((b ^ 5 : ℕ) : ℤ) := by rw [abs_lt]; constructor <;> omega
    omega
  have hdeg_uniq : ∀ R₁ ∈ range (b ^ 5), ∀ R₂ ∈ range (b ^ 5), R₁ ≠ R₂ →
      (∃ n : ℤ, (b : ℝ) * (γ - (x + (R₁ : ℝ)) / ((b ^ 6 : ℕ) : ℝ)) = (n : ℝ)) →
      (∃ n : ℤ, (b : ℝ) * (γ - (x + (R₂ : ℝ)) / ((b ^ 6 : ℕ) : ℝ)) = (n : ℝ)) → False := by
    rintro R₁ hR₁ R₂ hR₂ hne ⟨n₁, hn₁⟩ ⟨n₂, hn₂⟩
    have h1 := mem_range.1 hR₁; have h2 := mem_range.1 hR₂
    have hbR : (b : ℝ) ≠ 0 := by positivity
    have hb5R : ((b ^ 5 : ℕ) : ℝ) ≠ 0 := by positivity
    have hpow : ((b ^ 6 : ℕ) : ℝ) = (b : ℝ) * ((b ^ 5 : ℕ) : ℝ) := by rw [pow_succ']; push_cast; rfl
    have hdiff : ((R₂ : ℝ) - (R₁ : ℝ)) / ((b ^ 5 : ℕ) : ℝ) = ((n₁ - n₂ : ℤ) : ℝ) := by
      have hsub : (b : ℝ) * (γ - (x + (R₁ : ℝ)) / ((b ^ 6 : ℕ) : ℝ)) -
          (b : ℝ) * (γ - (x + (R₂ : ℝ)) / ((b ^ 6 : ℕ) : ℝ)) = ((n₁ - n₂ : ℤ) : ℝ) := by rw [hn₁, hn₂]; push_cast; ring
      rw [← hsub, hpow]; field_simp [hbR, hb5R]; ring
    have hmulZ : (R₂ : ℤ) - (R₁ : ℤ) = ((b ^ 5 : ℕ) : ℤ) * (n₁ - n₂) := by
      exact_mod_cast (by field_simp [hb5R] at hdiff; linarith :
        (R₂ : ℝ) - (R₁ : ℝ) = ((b ^ 5 : ℕ) : ℝ) * ((n₁ - n₂ : ℤ) : ℝ))
    have hne0 : n₁ - n₂ ≠ 0 := by intro h0; rw [h0, mul_zero] at hmulZ; omega
    have habs : ((b ^ 5 : ℕ) : ℤ) ≤ |(R₂ : ℤ) - (R₁ : ℤ)| := by
      rw [hmulZ, abs_mul, abs_of_nonneg (by positivity)]; nlinarith [Int.one_le_abs hne0]
    have hlt : |(R₂ : ℤ) - (R₁ : ℤ)| < ((b ^ 5 : ℕ) : ℤ) := by rw [abs_lt]; constructor <;> omega
    omega
  rcases exists_three_nonzero_five b hb γ hγ x with ⟨R₁, hR₁, R₂, hR₂, R₃, hR₃, h12, h13, h23, hw1, hw2, hw3⟩
  have hget_minus : ∀ R ∈ range (b ^ 5), chainWeight b γ 5 x R ≠ 0 →
      (∀ n : ℤ, (b : ℝ) * (γ - (x + (R : ℝ)) / ((b ^ 6 : ℕ) : ℝ)) ≠ (n : ℝ)) →
      ∃ n : ℤ, (x + (R : ℝ)) / ((b ^ 6 : ℕ) : ℝ) - (y + (q : ℝ) + ((b ^ 6 - 1 : ℕ) : ℝ) * (R : ℝ)) / ((b ^ 6 : ℕ) : ℝ) = (n : ℝ) :=
    fun R hR hw hnd => (hlock R hR hw hnd).resolve_right (hno_plus R)
  by_cases hd1 : ∃ n : ℤ, (b : ℝ) * (γ - (x + (R₁ : ℝ)) / ((b ^ 6 : ℕ) : ℝ)) = (n : ℝ)
  · exact hminus_uniq R₂ hR₂ R₃ hR₃ h23
      (hget_minus R₂ hR₂ hw2 fun n hn => hdeg_uniq R₁ hR₁ R₂ hR₂ h12 hd1 ⟨n, hn⟩)
      (hget_minus R₃ hR₃ hw3 fun n hn => hdeg_uniq R₁ hR₁ R₃ hR₃ h13 hd1 ⟨n, hn⟩)
  · by_cases hd2 : ∃ n : ℤ, (b : ℝ) * (γ - (x + (R₂ : ℝ)) / ((b ^ 6 : ℕ) : ℝ)) = (n : ℝ)
    · exact hminus_uniq R₁ hR₁ R₃ hR₃ h13
        (hget_minus R₁ hR₁ hw1 fun n hn => hd1 ⟨n, hn⟩)
        (hget_minus R₃ hR₃ hw3 fun n hn => hdeg_uniq R₂ hR₂ R₃ hR₃ h23 hd2 ⟨n, hn⟩)
    · exact hminus_uniq R₁ hR₁ R₂ hR₂ h12
        (hget_minus R₁ hR₁ hw1 fun n hn => hd1 ⟨n, hn⟩)
        (hget_minus R₂ hR₂ hw2 fun n hn => hd2 ⟨n, hn⟩)

lemma exists_uniform_shift_rho (b : ℕ) (hb : 2 ≤ b) (γ : ℝ)
    (hγ : ∀ n : ℤ, ((b : ℝ) - 1) * γ ≠ (n : ℝ)) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ρ₀ < 1 ∧
      (∀ q ∈ range (b ^ 6), 2 ≤ q → q ≤ b ^ 6 - 2 →
        ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
          overlapContractF b γ 6 1 q x y ≤ ρ₀) ∧
      (∀ q ∈ range (b ^ 6), q ∉ badSetMinus3 b γ →
        ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
          overlapContractF b γ 6 (b ^ 6 - 1) q x y ≤ ρ₀) := by
  set K : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
  have hK_compact : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hK_nonempty : K.Nonempty := ⟨(0, 0), ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩⟩
  classical
  have hfin_max : ∀ (S : Finset (ℕ × ℕ)),
      (∀ p ∈ S, ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
        overlapContractF b γ 6 p.1 p.2 x y < 1) →
      ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧
        ∀ p ∈ S, ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
          overlapContractF b γ 6 p.1 p.2 x y ≤ ρ := by
    intro S; induction S using Finset.induction_on with
    | empty => intro _; exact ⟨1 / 2, by norm_num, by norm_num, fun p hp => by simp at hp⟩
    | @insert a S ha ih =>
      intro hlt
      rcases ih (fun p hp => hlt p (mem_insert_of_mem hp)) with ⟨ρ₁, hρ₁0, hρ₁1, hbd₁⟩
      rcases hK_compact.exists_isMaxOn hK_nonempty
        (continuous_overlapContractF b γ 6 a.1 a.2).continuousOn with ⟨⟨x₀, y₀⟩, hxy₀, hmax⟩
      have hM1 : overlapContractF b γ 6 a.1 a.2 x₀ y₀ < 1 :=
        hlt a (mem_insert_self a S) x₀ hxy₀.1 y₀ hxy₀.2
      refine ⟨max ρ₁ (overlapContractF b γ 6 a.1 a.2 x₀ y₀),
        lt_of_lt_of_le hρ₁0 (le_max_left _ _), max_lt hρ₁1 hM1, ?_⟩
      intro p hp x hx y hy
      rcases mem_insert.1 hp with rfl | hpS
      · exact (isMaxOn_iff.1 hmax (x, y) (Set.mk_mem_prod hx hy)).trans (le_max_right _ _)
      · exact (hbd₁ p hpS x hx y hy).trans (le_max_left _ _)
  set S_plus : Finset (ℕ × ℕ) :=
    ((range (b ^ 6)).filter (fun q => 2 ≤ q ∧ q ≤ b ^ 6 - 2)).image (fun q => (1, q))
  set S_minus : Finset (ℕ × ℕ) :=
    ((range (b ^ 6)).filter (fun q => q ∉ badSetMinus3 b γ)).image (fun q => (b ^ 6 - 1, q))
  rcases hfin_max (S_plus ∪ S_minus) (by
    intro p hp x hx y hy
    rcases mem_union.1 hp with hp1 | hp2
    · rcases mem_image.1 hp1 with ⟨q, hq, rfl⟩
      rcases mem_filter.1 hq with ⟨_, hq1, hq2⟩
      exact overlapContractF_shift_plus_lt_one b hb γ hγ q hq1 hq2 x y hx hy
    · rcases mem_image.1 hp2 with ⟨q, hq, rfl⟩
      rcases mem_filter.1 hq with ⟨hqr, hqnb⟩
      exact overlapContractF_shift_minus_lt_one b hb γ hγ q hqr hqnb x y hx hy) with ⟨ρ₀, hρ₀0, hρ₀1, hbd⟩
  refine ⟨ρ₀, hρ₀0, hρ₀1, ?_, ?_⟩
  · intro q hqr hq1 hq2 x hx y hy
    exact hbd (1, q) (mem_union_left _ (mem_image.2 ⟨q, mem_filter.2 ⟨hqr, hq1, hq2⟩, rfl⟩)) x hx y hy
  · intro q hqr hqnb x hx y hy
    exact hbd (b ^ 6 - 1, q) (mem_union_right _ (mem_image.2 ⟨q, mem_filter.2 ⟨hqr, hqnb⟩, rfl⟩)) x hx y hy

/-- **KEY NEW THEOREM (`exists_uniform_good_block_mass_not_dvd`)**:
Eliminates `Nat.Coprime k b` completely!
For EVERY `b ≥ 2`, `(b - 1)γ ∉ ℤ`, and EVERY bad set `Bad : Finset ℕ` with `Bad.card ≤ 4`,
there exists `p₀ ∈ (0, 1)` (depending ONLY on `b, γ, Bad`) such that for EVERY `x ∈ [0, 1]`,
EVERY `q : ℕ`, and EVERY `k : ℕ` with `¬(b ∣ k)` (EVEN WHEN `gcd(k, b) > 1`!):
`p₀ ≤ ∑_{R ∈ range (b^6), (q + k * R) % b^6 ∉ Bad} chainWeight b γ 6 x R ^ 2`. -/
theorem exists_uniform_good_block_mass_not_dvd (b : ℕ) (hb : 2 ≤ b) (γ : ℝ)
    (hγ : ∀ n : ℤ, ((b : ℝ) - 1) * γ ≠ (n : ℝ)) (Bad : Finset ℕ) (hBad : Bad.card ≤ 4) :
    ∃ p₀ : ℝ, 0 < p₀ ∧ p₀ < 1 ∧
      ∀ (q k : ℕ), ¬(b ∣ k) → ∀ x ∈ Set.Icc (0 : ℝ) 1,
        p₀ ≤ ∑ R ∈ (range (b ^ 6)).filter (fun R => (q + k * R) % b ^ 6 ∉ Bad),
          chainWeight b γ 6 x R ^ 2 := by
  have hbpos : 0 < b := by omega
  have hb6pos : 0 < b ^ 6 := pow_pos hbpos 6
  have hpos_pt : ∀ (q k₆ : ℕ), ¬(b ∣ k₆) → ∀ x : ℝ,
      0 < ∑ R ∈ (range (b ^ 6)).filter (fun R => (q + k₆ * R) % b ^ 6 ∉ Bad),
        chainWeight b γ 6 x R ^ 2 := by
    intro q k₆ hndvd x
    have hk_ne : k₆ ≠ 0 := fun h0 => hndvd (by rw [h0]; exact dvd_zero b)
    -- Pick a prime `p ∣ b` with `k₆.factorization p < b.factorization p`.
    have hex_p : ∃ p : ℕ, k₆.factorization p < b.factorization p := by
      by_contra hall; push Not at hall
      exact hndvd ((Nat.factorization_le_iff_dvd (by omega : b ≠ 0) hk_ne).1 hall)
    rcases hex_p with ⟨p, hp_lt⟩
    have hbp_pos : 0 < b.factorization p := by omega
    have hp_mem : p ∈ b.primeFactors := Finsupp.mem_support_iff.2 hbp_pos.ne'
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hp_dvd : p ∣ b := Nat.dvd_of_mem_primeFactors hp_mem
    -- Use our 8-element `p`-adic branching set `NZ8 ⊆ range (b^6)`!
    rcases exists_padic_branch_set b hb γ hγ 3 (by norm_num) x with ⟨NZ8, hNZ_sub, hNZ_card, hNZ_nz, hNZ_pad⟩
    have hNZ8 : NZ8.card = 8 := by simpa using hNZ_card
    -- Show `R ↦ (q + k₆ * R) % b^6` is INJECTIVE on `NZ8`!
    set Hit := NZ8.filter (fun R => (q + k₆ * R) % b ^ 6 ∈ Bad)
    have hinj : Set.InjOn (fun R => (q + k₆ * R) % b ^ 6) Hit := by
      intro R₁ hR₁ R₂ hR₂ heq
      by_contra hne
      have h1NZ := (mem_filter.1 hR₁).1
      have h2NZ := (mem_filter.1 hR₂).1
      have hm2 : k₆ * R₁ ≡ k₆ * R₂ [MOD b ^ 6] := Nat.ModEq.add_left_cancel' q heq
      have hdvdZ : ((b ^ 6 : ℕ) : ℤ) ∣ (k₆ : ℤ) * ((R₁ : ℤ) - (R₂ : ℤ)) := by
        have hZ : ((k₆ * R₁ : ℕ) : ℤ) ≡ ((k₆ * R₂ : ℕ) : ℤ) [ZMOD ((b ^ 6 : ℕ) : ℤ)] := by exact_mod_cast hm2
        have h2 := Int.ModEq.dvd hZ.symm
        simpa only [Nat.cast_mul, ← mul_sub] using h2
      have hdvd_nat : b ^ 6 ∣ k₆ * Int.natAbs ((R₁ : ℤ) - (R₂ : ℤ)) := by
        simpa only [Int.natAbs_natCast, Int.natAbs_mul] using Int.natAbs_dvd_natAbs.2 hdvdZ
      have hdiff_ne : Int.natAbs ((R₁ : ℤ) - (R₂ : ℤ)) ≠ 0 := by omega
      have hfac := (Nat.factorization_le_iff_dvd (by positivity : b ^ 6 ≠ 0) (mul_ne_zero hk_ne hdiff_ne)).2 hdvd_nat p
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
          Nat.factorization_mul hk_ne hdiff_ne, Finsupp.add_apply] at hfac
      have hge : 5 * b.factorization p + 1 ≤ (Int.natAbs ((R₁ : ℤ) - (R₂ : ℤ))).factorization p := by omega
      have hpad := hNZ_pad R₁ h1NZ R₂ h2NZ hne p hp_prime hp_dvd
      simpa only [show 2 * 3 - 1 = 5 by norm_num] using hpad ((hp_prime.pow_dvd_iff_le_factorization hdiff_ne).2 hge)
    have hHit_le : Hit.card ≤ Bad.card :=
      Finset.card_le_card_of_injOn (fun R => (q + k₆ * R) % b ^ 6) (fun R hR => (mem_filter.1 hR).2) hinj
    have hdiff_pos : 0 < (NZ8 \ Hit).card := by
      have hNZ8 : NZ8.card = 8 := by rw [hNZ_card]; norm_num
      have hsub : Hit ⊆ NZ8 := filter_subset _ _
      have hadd := Finset.card_sdiff_add_card_eq_card hsub
      omega
    rcases Finset.card_pos.1 hdiff_pos with ⟨R₀, hR₀⟩
    rcases mem_sdiff.1 hR₀ with ⟨hR₀_NZ, hR₀_nHit⟩
    have hR₀_nBad : (q + k₆ * R₀) % b ^ 6 ∉ Bad := fun h => hR₀_nHit (mem_filter.2 ⟨hR₀_NZ, h⟩)
    have hmem_good : R₀ ∈ (range (b ^ 6)).filter (fun R => (q + k₆ * R) % b ^ 6 ∉ Bad) :=
      mem_filter.2 ⟨hNZ_sub hR₀_NZ, hR₀_nBad⟩
    exact lt_of_lt_of_le (sq_pos_of_ne_zero (hNZ_nz R₀ hR₀_NZ))
      (Finset.single_le_sum (fun _ _ => sq_nonneg _) hmem_good)
  have hcont_finset : ∀ (s : Finset ℕ), Continuous (fun x : ℝ => ∑ R ∈ s, chainWeight b γ 6 x R ^ 2) := by
    intro s; induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert a s ha ih =>
      have : (fun x : ℝ => ∑ R ∈ insert a s, chainWeight b γ 6 x R ^ 2) =
          (fun x : ℝ => chainWeight b γ 6 x a ^ 2 + ∑ R ∈ s, chainWeight b γ 6 x R ^ 2) := by
        funext x; exact Finset.sum_insert ha
      rw [this]; exact ((continuous_chainWeight b γ 6 a).pow 2).add ih
  classical
  set Pairs : Finset (ℕ × ℕ) := (range (b ^ 6) ×ˢ range (b ^ 6)).filter (fun p => ¬(b ∣ p.2))
  have hfin_min : ∀ (T : Finset (ℕ × ℕ)), (∀ p ∈ T, ¬(b ∣ p.2)) →
      ∃ p₀ : ℝ, 0 < p₀ ∧ p₀ < 1 ∧
        ∀ p ∈ T, ∀ x ∈ Set.Icc (0 : ℝ) 1,
          p₀ ≤ ∑ R ∈ (range (b ^ 6)).filter (fun R => (p.1 + p.2 * R) % b ^ 6 ∉ Bad),
            chainWeight b γ 6 x R ^ 2 := by
    intro T; induction T using Finset.induction_on with
    | empty => intro _; exact ⟨1 / 2, by norm_num, by norm_num, fun p hp => by simp at hp⟩
    | @insert a T ha ih =>
      intro hndT
      rcases ih (fun p hp => hndT p (mem_insert_of_mem hp)) with ⟨p₁, hp₁0, hp₁1, hbd₁⟩
      rcases isCompact_Icc.exists_isMinOn ⟨0, le_rfl, zero_le_one⟩
        (hcont_finset _).continuousOn with ⟨x₀, _, hmin⟩
      have hpos_a := hpos_pt a.1 a.2 (hndT a (mem_insert_self a T)) x₀
      refine ⟨min p₁ (∑ R ∈ (range (b ^ 6)).filter (fun R => (a.1 + a.2 * R) % b ^ 6 ∉ Bad),
          chainWeight b γ 6 x₀ R ^ 2), lt_min hp₁0 hpos_a, lt_of_le_of_lt (min_le_left _ _) hp₁1, ?_⟩
      intro p hp x hx
      rcases mem_insert.1 hp with rfl | hpT
      · exact (min_le_right _ _).trans (isMinOn_iff.1 hmin x hx)
      · exact (min_le_left _ _).trans (hbd₁ p hpT x hx)
  rcases hfin_min Pairs (fun p hp => (mem_filter.1 hp).2) with ⟨p₀, hp₀0, hp₀1, hbd⟩
  refine ⟨p₀, hp₀0, hp₀1, fun q k hndvd x hx => ?_⟩
  have hk6_ndvd : ¬(b ∣ k % b ^ 6) := by
    intro hdvd
    have h1 : b ∣ b ^ 6 := dvd_pow_self b (by norm_num)
    have hdm := Nat.div_add_mod k (b ^ 6)
    exact hndvd (by rw [← hdm]; exact dvd_add (dvd_mul_of_dvd_left h1 _) hdvd)
  have hmemP : (q % b ^ 6, k % b ^ 6) ∈ Pairs :=
    mem_filter.2 ⟨Finset.mk_mem_product (mem_range.2 (Nat.mod_lt q hb6pos))
      (mem_range.2 (Nat.mod_lt k hb6pos)), hk6_ndvd⟩
  have hfilt_eq : (range (b ^ 6)).filter (fun R => (q + k * R) % b ^ 6 ∉ Bad) =
      (range (b ^ 6)).filter (fun R => (q % b ^ 6 + (k % b ^ 6) * R) % b ^ 6 ∉ Bad) := by
    refine Finset.filter_congr fun R _ => ?_
    have hm : (q + k * R) % b ^ 6 = (q % b ^ 6 + (k % b ^ 6) * R) % b ^ 6 :=
      Nat.ModEq.add (Nat.mod_modEq q (b ^ 6)).symm (Nat.ModEq.mul_right R (Nat.mod_modEq k (b ^ 6)).symm)
    rw [hm]
  rw [hfilt_eq]; exact hbd (q % b ^ 6, k % b ^ 6) hmemP x hx

lemma sum_fourierCoeff_sq_eq_one (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) :
    ∀ L : ℕ, ∑ h ∈ range (b ^ L), ‖fourierCoeff b γ L h‖ ^ 2 = 1
  | 0 => by simp [fourierCoeff_zero]
  | L + 1 => by
    have hsplit : ∑ h ∈ range (b ^ (L + 1)), ‖fourierCoeff b γ (L + 1) h‖ ^ 2 =
        ∑ r ∈ range (b ^ L), ∑ d ∈ range b, ‖fourierCoeff b γ (L + 1) (r + d * b ^ L)‖ ^ 2 := by
      rw [pow_succ]; exact sum_range_mul_split (b ^ L) _ b
    rw [hsplit]
    have hterm : ∀ r ∈ range (b ^ L),
        ∑ d ∈ range b, ‖fourierCoeff b γ (L + 1) (r + d * b ^ L)‖ ^ 2 = ‖fourierCoeff b γ L r‖ ^ 2 := by
      intro r hr; have hr_lt := mem_range.1 hr
      have hinner : ∀ d ∈ range b, ‖fourierCoeff b γ (L + 1) (r + d * b ^ L)‖ ^ 2 =
          ‖fourierCoeff b γ L r‖ ^ 2 * chainWeight b γ 1 ((r : ℝ) / ((b ^ L : ℕ) : ℝ)) d ^ 2 := by
        intro d _; rw [norm_fourierCoeff_add_pow b hb γ L 1 r d, Nat.mod_eq_of_lt hr_lt, mul_pow]
      rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
      have h1 : ∑ d ∈ range b, chainWeight b γ 1 ((r : ℝ) / ((b ^ L : ℕ) : ℝ)) d ^ 2 = 1 := by
        simpa using sum_chainWeight_sq_eq_one b hb γ 1 ((r : ℝ) / ((b ^ L : ℕ) : ℝ))
      rw [h1, mul_one]
    rw [Finset.sum_congr rfl hterm]; exact sum_fourierCoeff_sq_eq_one b hb γ L

/-- Shifted good-block counter for `k * h + shiftV`. -/
noncomputable def goodBlockCountShift (b k shiftV : ℕ) (Bad : Finset ℕ) (T h : ℕ) : ℕ :=
  ∑ t ∈ range T, if ((k * h + shiftV) / b ^ (6 * t)) % b ^ 6 ∉ Bad then 1 else 0

lemma coeff_block_shift_add_mul_pow (b k shiftV L t r R : ℕ) (hb : 0 < b) (ht : 6 * (t + 1) ≤ L) :
    ((k * (r + R * b ^ L) + shiftV) / b ^ (6 * t)) % b ^ 6 = ((k * r + shiftV) / b ^ (6 * t)) % b ^ 6 := by
  have hpow : b ^ L = b ^ (6 * t) * (b ^ 6 * b ^ (L - 6 * (t + 1))) := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  have hlin : k * (r + R * b ^ L) + shiftV =
      (k * r + shiftV) + (k * R * b ^ (L - 6 * (t + 1)) * b ^ 6) * b ^ (6 * t) := by
    rw [hpow]; ring
  rw [hlin, Nat.add_mul_div_right _ _ (pow_pos hb (6 * t))]
  have hmul : k * R * b ^ (L - 6 * (t + 1)) * b ^ 6 = (k * R * b ^ (L - 6 * (t + 1))) * b ^ 6 := rfl
  rw [hmul, Nat.add_mul_mod_self_right]

lemma coeff_block_shift_top (b k shiftV T r R : ℕ) (hb : 0 < b) :
    ((k * (r + R * b ^ (6 * T)) + shiftV) / b ^ (6 * T)) % b ^ 6 =
      (((k * r + shiftV) / b ^ (6 * T)) + k * R) % b ^ 6 := by
  have hlin : k * (r + R * b ^ (6 * T)) + shiftV = (k * r + shiftV) + (k * R) * b ^ (6 * T) := by ring
  rw [hlin, Nat.add_mul_div_right _ _ (pow_pos hb (6 * T))]

lemma goodBlockCountShift_add_mul_pow (b k shiftV : ℕ) (Bad : Finset ℕ) (T L r R : ℕ) (hb : 0 < b)
    (hTL : 6 * T ≤ L) :
    goodBlockCountShift b k shiftV Bad T (r + R * b ^ L) = goodBlockCountShift b k shiftV Bad T r := by
  unfold goodBlockCountShift
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [coeff_block_shift_add_mul_pow b k shiftV L t r R hb (by have := mem_range.1 ht; omega)]

lemma goodBlockCountShift_succ_top (b k shiftV : ℕ) (Bad : Finset ℕ) (T r R : ℕ) (hb : 0 < b) :
    goodBlockCountShift b k shiftV Bad (T + 1) (r + R * b ^ (6 * T)) =
      goodBlockCountShift b k shiftV Bad T r +
        if (((k * r + shiftV) / b ^ (6 * T)) + k * R) % b ^ 6 ∉ Bad then 1 else 0 := by
  unfold goodBlockCountShift
  rw [Finset.sum_range_succ, coeff_block_shift_top b k shiftV T r R hb]
  congr 1; exact goodBlockCountShift_add_mul_pow b k shiftV Bad T (6 * T) r R hb le_rfl

lemma sum_fourierCoeff_sq_half_pow_le_not_dvd (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (Bad : Finset ℕ)
    (p₀ : ℝ) (hp₀ : ∀ (q k : ℕ), ¬(b ∣ k) → ∀ x ∈ Set.Icc (0 : ℝ) 1,
      p₀ ≤ ∑ R ∈ (range (b ^ 6)).filter (fun R => (q + k * R) % b ^ 6 ∉ Bad),
        chainWeight b γ 6 x R ^ 2)
    (k shiftV : ℕ) (hndvd : ¬(b ∣ k)) :
    ∀ T : ℕ, ∑ h ∈ range (b ^ (6 * T)),
      ‖fourierCoeff b γ (6 * T) h‖ ^ 2 * ((1 / 2 : ℝ) ^ (goodBlockCountShift b k shiftV Bad T h)) ≤
      (1 - p₀ / 2) ^ T
  | 0 => by simp [goodBlockCountShift, fourierCoeff_zero]
  | T + 1 => by
    have hbpos : 0 < b := by omega
    have hsplit : ∑ h ∈ range (b ^ (6 * (T + 1))),
        ‖fourierCoeff b γ (6 * (T + 1)) h‖ ^ 2 * ((1 / 2 : ℝ) ^ (goodBlockCountShift b k shiftV Bad (T + 1) h)) =
      ∑ r ∈ range (b ^ (6 * T)), ∑ R ∈ range (b ^ 6),
        ‖fourierCoeff b γ (6 * (T + 1)) (r + R * b ^ (6 * T))‖ ^ 2 *
          ((1 / 2 : ℝ) ^ (goodBlockCountShift b k shiftV Bad (T + 1) (r + R * b ^ (6 * T)))) := by
      rw [show 6 * (T + 1) = 6 * T + 6 by omega, pow_add]
      exact sum_range_mul_split (b ^ (6 * T)) _ (b ^ 6)
    rw [hsplit]
    have hstep : ∀ r ∈ range (b ^ (6 * T)),
        ∑ R ∈ range (b ^ 6),
          ‖fourierCoeff b γ (6 * (T + 1)) (r + R * b ^ (6 * T))‖ ^ 2 *
            ((1 / 2 : ℝ) ^ (goodBlockCountShift b k shiftV Bad (T + 1) (r + R * b ^ (6 * T)))) ≤
          (1 - p₀ / 2) * (‖fourierCoeff b γ (6 * T) r‖ ^ 2 *
            ((1 / 2 : ℝ) ^ (goodBlockCountShift b k shiftV Bad T r))) := by
      intro r hr; have hr_lt := mem_range.1 hr
      set x : ℝ := (r : ℝ) / ((b ^ (6 * T) : ℕ) : ℝ)
      have hx : x ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, by
        rw [div_le_one (by positivity : (0 : ℝ) < ((b ^ (6 * T) : ℕ) : ℝ))]; exact_mod_cast le_of_lt hr_lt⟩
      set q : ℕ := (k * r + shiftV) / b ^ (6 * T)
      have hrew : ∀ R ∈ range (b ^ 6),
          ‖fourierCoeff b γ (6 * (T + 1)) (r + R * b ^ (6 * T))‖ ^ 2 *
            ((1 / 2 : ℝ) ^ (goodBlockCountShift b k shiftV Bad (T + 1) (r + R * b ^ (6 * T)))) =
          (‖fourierCoeff b γ (6 * T) r‖ ^ 2 * ((1 / 2 : ℝ) ^ (goodBlockCountShift b k shiftV Bad T r))) *
            (chainWeight b γ 6 x R ^ 2 * if (q + k * R) % b ^ 6 ∉ Bad then (1 / 2 : ℝ) else 1) := by
        intro R _
        rw [show 6 * (T + 1) = 6 * T + 6 by omega,
          norm_fourierCoeff_add_pow b hb γ (6 * T) 6 r R, Nat.mod_eq_of_lt hr_lt,
          goodBlockCountShift_succ_top b k shiftV Bad T r R hbpos, pow_add, mul_pow]
        split_ifs <;> ring
      rw [Finset.sum_congr rfl hrew, ← Finset.mul_sum, mul_comm (1 - p₀ / 2)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hsum_id : ∑ R ∈ range (b ^ 6),
          chainWeight b γ 6 x R ^ 2 * (if (q + k * R) % b ^ 6 ∉ Bad then (1 / 2 : ℝ) else 1) =
        (∑ R ∈ range (b ^ 6), chainWeight b γ 6 x R ^ 2) -
          (1 / 2 : ℝ) * ∑ R ∈ (range (b ^ 6)).filter (fun R => (q + k * R) % b ^ 6 ∉ Bad),
            chainWeight b γ 6 x R ^ 2 := by
        rw [Finset.mul_sum, Finset.sum_filter, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun R _ => ?_; split_ifs <;> ring
      rw [hsum_id, sum_chainWeight_sq_eq_one b hb γ 6 x]; linarith [hp₀ q k hndvd x hx]
    calc ∑ r ∈ range (b ^ (6 * T)), ∑ R ∈ range (b ^ 6),
          ‖fourierCoeff b γ (6 * (T + 1)) (r + R * b ^ (6 * T))‖ ^ 2 *
            ((1 / 2 : ℝ) ^ (goodBlockCountShift b k shiftV Bad (T + 1) (r + R * b ^ (6 * T))))
        ≤ ∑ r ∈ range (b ^ (6 * T)), (1 - p₀ / 2) *
            (‖fourierCoeff b γ (6 * T) r‖ ^ 2 * ((1 / 2 : ℝ) ^ (goodBlockCountShift b k shiftV Bad T r))) :=
          Finset.sum_le_sum hstep
      _ = (1 - p₀ / 2) * ∑ r ∈ range (b ^ (6 * T)),
            ‖fourierCoeff b γ (6 * T) r‖ ^ 2 * ((1 / 2 : ℝ) ^ (goodBlockCountShift b k shiftV Bad T r)) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (1 - p₀ / 2) * (1 - p₀ / 2) ^ T := by
          have h1mp : 0 ≤ 1 - p₀ / 2 := by
            have := hp₀ 0 k hndvd 0 ⟨le_rfl, zero_le_one⟩
            have hle1 : ∑ R ∈ (range (b ^ 6)).filter (fun R => (0 + k * R) % b ^ 6 ∉ Bad),
                chainWeight b γ 6 0 R ^ 2 ≤ 1 := by
              calc _ ≤ ∑ R ∈ range (b ^ 6), chainWeight b γ 6 0 R ^ 2 :=
                    Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _
                _ = 1 := sum_chainWeight_sq_eq_one b hb γ 6 0
            linarith
          exact mul_le_mul_of_nonneg_left
            (sum_fourierCoeff_sq_half_pow_le_not_dvd b hb γ Bad p₀ hp₀ k shiftV hndvd T) h1mp
      _ = (1 - p₀ / 2) ^ (T + 1) := by rw [pow_succ']

lemma sum_fourierCoeff_sq_half_pow_le_lift_not_dvd (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (Bad : Finset ℕ)
    (p₀ : ℝ) (hp₀ : ∀ (q k : ℕ), ¬(b ∣ k) → ∀ x ∈ Set.Icc (0 : ℝ) 1,
      p₀ ≤ ∑ R ∈ (range (b ^ 6)).filter (fun R => (q + k * R) % b ^ 6 ∉ Bad),
        chainWeight b γ 6 x R ^ 2)
    (k shiftV : ℕ) (hndvd : ¬(b ∣ k)) (T L : ℕ) (hTL : 6 * T ≤ L) :
    ∑ h ∈ range (b ^ L),
      ‖fourierCoeff b γ L h‖ ^ 2 * ((1 / 2 : ℝ) ^ (goodBlockCountShift b k shiftV Bad T h)) ≤
      (1 - p₀ / 2) ^ T := by
  have hbpos : 0 < b := by omega
  set d := L - 6 * T
  have hL : L = 6 * T + d := by omega
  rw [hL]
  have hsplit : ∑ h ∈ range (b ^ (6 * T + d)),
      ‖fourierCoeff b γ (6 * T + d) h‖ ^ 2 * ((1 / 2 : ℝ) ^ (goodBlockCountShift b k shiftV Bad T h)) =
    ∑ r ∈ range (b ^ (6 * T)), ∑ R ∈ range (b ^ d),
      ‖fourierCoeff b γ (6 * T + d) (r + R * b ^ (6 * T))‖ ^ 2 *
        ((1 / 2 : ℝ) ^ (goodBlockCountShift b k shiftV Bad T (r + R * b ^ (6 * T)))) := by
    rw [pow_add]; exact sum_range_mul_split (b ^ (6 * T)) _ (b ^ d)
  rw [hsplit]
  have hterm : ∀ r ∈ range (b ^ (6 * T)),
      ∑ R ∈ range (b ^ d),
        ‖fourierCoeff b γ (6 * T + d) (r + R * b ^ (6 * T))‖ ^ 2 *
          ((1 / 2 : ℝ) ^ (goodBlockCountShift b k shiftV Bad T (r + R * b ^ (6 * T)))) =
      ‖fourierCoeff b γ (6 * T) r‖ ^ 2 * ((1 / 2 : ℝ) ^ (goodBlockCountShift b k shiftV Bad T r)) := by
    intro r hr; have hr_lt := mem_range.1 hr
    have hinner : ∀ R ∈ range (b ^ d),
        ‖fourierCoeff b γ (6 * T + d) (r + R * b ^ (6 * T))‖ ^ 2 *
          ((1 / 2 : ℝ) ^ (goodBlockCountShift b k shiftV Bad T (r + R * b ^ (6 * T)))) =
        (‖fourierCoeff b γ (6 * T) r‖ ^ 2 * ((1 / 2 : ℝ) ^ (goodBlockCountShift b k shiftV Bad T r))) *
          chainWeight b γ d ((r : ℝ) / ((b ^ (6 * T) : ℕ) : ℝ)) R ^ 2 := by
      intro R _
      rw [norm_fourierCoeff_add_pow b hb γ (6 * T) d r R, Nat.mod_eq_of_lt hr_lt,
        goodBlockCountShift_add_mul_pow b k shiftV Bad T (6 * T) r R hbpos le_rfl, mul_pow]; ring
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum, sum_chainWeight_sq_eq_one b hb γ d, mul_one]
  rw [Finset.sum_congr rfl hterm]
  exact sum_fourierCoeff_sq_half_pow_le_not_dvd b hb γ Bad p₀ hp₀ k shiftV hndvd T

/-- Shifted Plus martingale: holds for ANY `shift : ℕ` (with `shiftV = shift / b ^ V`) and ANY `k : ℕ`! -/
lemma martingale_overlap_le_one_plus_shift (b : ℕ) (hb : 2 ≤ b) (γ : ℝ)
    (ρ₀ : ℝ) (hρ₀0 : 0 < ρ₀)
    (hρ_plus : ∀ q ∈ range (b ^ 6), 2 ≤ q → q ≤ b ^ 6 - 2 →
      ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
        overlapContractF b γ 6 1 q x y ≤ ρ₀)
    (V k shift : ℕ) (hV : 6 ≤ V) :
    let α := 1 + k * b ^ V
    let Bad : Finset ℕ := {0, 1, b ^ 6 - 2, b ^ 6 - 1}
    ∀ T : ℕ,
      ∑ h ∈ range (b ^ (V + 6 * T)),
        ‖fourierCoeff b γ (V + 6 * T) h‖ *
          ‖fourierCoeff b γ (V + 6 * T) ((α * h + shift) % b ^ (V + 6 * T))‖ *
          (ρ₀⁻¹) ^ (goodBlockCountShift b k (shift / b ^ V) Bad T h) ≤ 1 := by
  intro α Bad T
  have hbpos : 0 < b := by omega
  have hb6_ge4 : 4 ≤ b ^ 6 := by have : 2 ^ 6 ≤ b ^ 6 := Nat.pow_le_pow_left hb 6; omega
  have hcop_α : Nat.Coprime α b := by
    have hmod : α % b = 1 := by
      dsimp only [α]
      rw [show b ^ V = b * b ^ (V - 1) by rw [← pow_succ']; congr 1; omega]
      rw [show 1 + k * (b * b ^ (V - 1)) = 1 + (k * b ^ (V - 1)) * b by ring,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, hmod]; simp
  induction T with
  | zero =>
    simp only [mul_zero, add_zero, goodBlockCountShift, range_zero, Finset.sum_empty, pow_zero, mul_one]
    calc shiftedTwoChannelOverlap b γ V α shift ≤ shiftedTwoChannelOverlap b γ 0 α shift :=
          shiftedTwoChannelOverlap_le_of_le b hb γ α shift hcop_α (Nat.zero_le V)
      _ = 1 := shiftedTwoChannelOverlap_zero b γ α shift
  | succ T ih =>
    set L := V + 6 * T
    rw [show V + 6 * (T + 1) = L + 6 by dsimp only [L]; omega]
    have hsplit : ∑ h ∈ range (b ^ (L + 6)),
        ‖fourierCoeff b γ (L + 6) h‖ * ‖fourierCoeff b γ (L + 6) ((α * h + shift) % b ^ (L + 6))‖ *
          (ρ₀⁻¹) ^ (goodBlockCountShift b k (shift / b ^ V) Bad (T + 1) h) =
      ∑ r ∈ range (b ^ L), ∑ R ∈ range (b ^ 6),
        ‖fourierCoeff b γ (L + 6) (r + R * b ^ L)‖ *
          ‖fourierCoeff b γ (L + 6) ((α * (r + R * b ^ L) + shift) % b ^ (L + 6))‖ *
          (ρ₀⁻¹) ^ (goodBlockCountShift b k (shift / b ^ V) Bad (T + 1) (r + R * b ^ L)) := by
      rw [pow_add]; exact sum_range_mul_split (b ^ L) _ (b ^ 6)
    rw [hsplit]
    have hstep : ∀ r ∈ range (b ^ L),
        ∑ R ∈ range (b ^ 6),
          ‖fourierCoeff b γ (L + 6) (r + R * b ^ L)‖ *
            ‖fourierCoeff b γ (L + 6) ((α * (r + R * b ^ L) + shift) % b ^ (L + 6))‖ *
            (ρ₀⁻¹) ^ (goodBlockCountShift b k (shift / b ^ V) Bad (T + 1) (r + R * b ^ L)) ≤
        ‖fourierCoeff b γ L r‖ * ‖fourierCoeff b γ L ((α * r + shift) % b ^ L)‖ *
          (ρ₀⁻¹) ^ (goodBlockCountShift b k (shift / b ^ V) Bad T r) := by
      intro r hr; have hr_lt := mem_range.1 hr
      have hbLpos : 0 < b ^ L := pow_pos hbpos L
      have hb6pos : 0 < b ^ 6 := pow_pos hbpos 6
      set s := (α * r + shift) % b ^ L
      set q := ((α * r + shift) / b ^ L) % b ^ 6
      set x : ℝ := (r : ℝ) / ((b ^ L : ℕ) : ℝ)
      set y : ℝ := (s : ℝ) / ((b ^ L : ℕ) : ℝ)
      have hx : x ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, by
        rw [div_le_one (by positivity : (0 : ℝ) < ((b ^ L : ℕ) : ℝ))]; exact_mod_cast le_of_lt hr_lt⟩
      have hy : y ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, by
        rw [div_le_one (by positivity : (0 : ℝ) < ((b ^ L : ℕ) : ℝ))]; exact_mod_cast le_of_lt (Nat.mod_lt _ hbLpos)⟩
      have hmod_α : ∀ R : ℕ,
          (α * (r + R * b ^ L) + shift) % b ^ (L + 6) = s + ((q + 1 * R) % b ^ 6) * b ^ L := by
        intro R
        have hV6 : b ^ (L + V) = b ^ (L + 6) * b ^ (V - 6) := by rw [← pow_add]; congr 1; omega
        have hcong : α * (r + R * b ^ L) + shift ≡ (α * r + shift) + R * b ^ L [MOD b ^ (L + 6)] := by
          have hlin : α * (r + R * b ^ L) + shift =
              ((α * r + shift) + R * b ^ L) + (k * R * b ^ (V - 6)) * b ^ (L + 6) := by
            dsimp only [α]
            have hLV : b ^ V * b ^ L = b ^ (L + V) := by rw [← pow_add, add_comm]
            calc (1 + k * b ^ V) * (r + R * b ^ L) + shift
                = (1 + k * b ^ V) * r + shift + R * b ^ L + k * R * (b ^ V * b ^ L) := by ring
              _ = (1 + k * b ^ V) * r + shift + R * b ^ L + k * R * (b ^ (L + 6) * b ^ (V - 6)) := by rw [hLV, hV6]
              _ = _ := by ring
          rw [Nat.ModEq, hlin, Nat.add_mul_mod_self_right]
        rw [hcong]
        have hdiv : α * r + shift = s + ((α * r + shift) / b ^ L) * b ^ L := by
          have := Nat.div_add_mod (α * r + shift) (b ^ L); dsimp only [s]; rw [mul_comm] at this; linarith
        have hlin2 : (α * r + shift) + R * b ^ L =
            (s + ((q + 1 * R) % b ^ 6) * b ^ L) + (((α * r + shift) / b ^ L + R) / b ^ 6) * b ^ (L + 6) := by
          have hqm : ((α * r + shift) / b ^ L + R) % b ^ 6 = (q + 1 * R) % b ^ 6 := by
            dsimp only [q]; rw [one_mul]; exact Nat.ModEq.add_right R (Nat.mod_modEq _ _).symm
          have hdm := Nat.div_add_mod ((α * r + shift) / b ^ L + R) (b ^ 6); rw [hqm] at hdm
          have hpL6 : b ^ (L + 6) = b ^ L * b ^ 6 := pow_add b L 6
          calc (α * r + shift) + R * b ^ L = s + ((α * r + shift) / b ^ L + R) * b ^ L := by nth_rw 1 [hdiv]; ring
            _ = s + (b ^ 6 * (((α * r + shift) / b ^ L + R) / b ^ 6) + (q + 1 * R) % b ^ 6) * b ^ L := by nth_rw 1 [← hdm]
            _ = (s + ((q + 1 * R) % b ^ 6) * b ^ L) + (((α * r + shift) / b ^ L + R) / b ^ 6) * (b ^ L * b ^ 6) := by ring
            _ = _ := by rw [← hpL6]
        have hlt2 : s + ((q + 1 * R) % b ^ 6) * b ^ L < b ^ (L + 6) := by
          rw [show b ^ (L + 6) = b ^ L * b ^ 6 from pow_add b L 6]
          have hs_lt : s < b ^ L := Nat.mod_lt _ hbLpos
          have hqR_lt : (q + 1 * R) % b ^ 6 < b ^ 6 := Nat.mod_lt _ hb6pos
          calc s + ((q + 1 * R) % b ^ 6) * b ^ L < b ^ L + ((q + 1 * R) % b ^ 6) * b ^ L := Nat.add_lt_add_right hs_lt _
            _ = ((q + 1 * R) % b ^ 6 + 1) * b ^ L := by ring
            _ ≤ b ^ 6 * b ^ L := Nat.mul_le_mul_right _ hqR_lt
            _ = b ^ L * b ^ 6 := mul_comm _ _
        rw [hlin2, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt2]
      have hG_indep : ∀ R : ℕ,
          goodBlockCountShift b k (shift / b ^ V) Bad (T + 1) (r + R * b ^ L) =
            goodBlockCountShift b k (shift / b ^ V) Bad (T + 1) r :=
        fun R => goodBlockCountShift_add_mul_pow b k (shift / b ^ V) Bad (T + 1) L r R hbpos (by dsimp only [L]; omega)
      have hrew : ∑ R ∈ range (b ^ 6),
          ‖fourierCoeff b γ (L + 6) (r + R * b ^ L)‖ *
            ‖fourierCoeff b γ (L + 6) ((α * (r + R * b ^ L) + shift) % b ^ (L + 6))‖ *
            (ρ₀⁻¹) ^ (goodBlockCountShift b k (shift / b ^ V) Bad (T + 1) (r + R * b ^ L)) =
        (‖fourierCoeff b γ L r‖ * ‖fourierCoeff b γ L s‖ *
            (ρ₀⁻¹) ^ (goodBlockCountShift b k (shift / b ^ V) Bad (T + 1) r)) *
          overlapContractF b γ 6 1 q x y := by
        unfold overlapContractF; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun R _ => ?_
        rw [hG_indep R, hmod_α R, norm_fourierCoeff_add_pow b hb γ L 6 r R,
          norm_fourierCoeff_add_pow b hb γ L 6 s ((q + 1 * R) % b ^ 6),
          Nat.mod_eq_of_lt hr_lt, Nat.mod_eq_of_lt (Nat.mod_lt _ hbLpos)]; ring
      rw [hrew]
      have hG_succ : goodBlockCountShift b k (shift / b ^ V) Bad (T + 1) r =
          goodBlockCountShift b k (shift / b ^ V) Bad T r +
            if ((k * r + shift / b ^ V) / b ^ (6 * T)) % b ^ 6 ∉ Bad then 1 else 0 := by
        unfold goodBlockCountShift; rw [Finset.sum_range_succ]
      rw [hG_succ]
      by_cases hgood : ((k * r + shift / b ^ V) / b ^ (6 * T)) % b ^ 6 ∉ Bad
      · rw [if_pos hgood, pow_succ]
        have hq_rel : ∃ ε : ℕ, ε ≤ 1 ∧ q = (((k * r + shift / b ^ V) / b ^ (6 * T)) % b ^ 6 + ε) % b ^ 6 := by
          have hbVpos : 0 < b ^ V := pow_pos hbpos V
          have hb6Tpos : 0 < b ^ (6 * T) := pow_pos hbpos (6 * T)
          have hdiv_αr : (α * r + shift) / b ^ L =
              ((k * r + shift / b ^ V) + (r + shift % b ^ V) / b ^ V) / b ^ (6 * T) := by
            have hLsplit : b ^ L = b ^ V * b ^ (6 * T) := by dsimp only [L]; rw [pow_add]
            rw [hLsplit, ← Nat.div_div_eq_div_mul]
            have hsh := Nat.div_add_mod shift (b ^ V)
            have hlin : α * r + shift = (r + shift % b ^ V) + (k * r + shift / b ^ V) * b ^ V := by
              dsimp only [α]; nlinarith
            rw [hlin, Nat.add_mul_div_right _ _ hbVpos, add_comm]
          set cV := (r + shift % b ^ V) / b ^ V
          have hcV_le : cV ≤ b ^ (6 * T) := by
            dsimp only [cV]
            have hlt1 : r + shift % b ^ V < b ^ L + b ^ V := add_lt_add hr_lt (Nat.mod_lt shift hbVpos)
            have hLsplit : b ^ L = b ^ (6 * T) * b ^ V := by dsimp only [L]; rw [pow_add, mul_comm]
            exact Nat.lt_succ_iff.1 (Nat.div_lt_of_lt_mul (by nlinarith))
          have hkr_split : (k * r + shift / b ^ V) + cV =
              ((k * r + shift / b ^ V) / b ^ (6 * T)) * b ^ (6 * T) +
                ((k * r + shift / b ^ V) % b ^ (6 * T) + cV) := by
            have := Nat.div_add_mod (k * r + shift / b ^ V) (b ^ (6 * T)); linarith
          have hdiv2 : ((k * r + shift / b ^ V) + cV) / b ^ (6 * T) =
              (k * r + shift / b ^ V) / b ^ (6 * T) +
                ((k * r + shift / b ^ V) % b ^ (6 * T) + cV) / b ^ (6 * T) := by
            rw [hkr_split, add_comm, Nat.add_mul_div_right _ _ hb6Tpos, add_comm]
          refine ⟨((k * r + shift / b ^ V) % b ^ (6 * T) + cV) / b ^ (6 * T), ?_, ?_⟩
          · have hmod_lt : (k * r + shift / b ^ V) % b ^ (6 * T) < b ^ (6 * T) := Nat.mod_lt _ hb6Tpos
            exact Nat.lt_succ_iff.1 (Nat.div_lt_of_lt_mul (by omega))
          · dsimp only [q]; rw [hdiv_αr, hdiv2]
            exact Nat.ModEq.add_right _ (Nat.mod_modEq _ _).symm
        rcases hq_rel with ⟨ε, hε, hq_eq⟩
        set qb := ((k * r + shift / b ^ V) / b ^ (6 * T)) % b ^ 6
        have hqb_lt : qb < b ^ 6 := Nat.mod_lt _ hb6pos
        have hqb_nBad : qb ∉ Bad := hgood
        dsimp only [Bad] at hqb_nBad; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hqb_nBad
        rcases hqb_nBad with ⟨h0, h1, hm2, hm1⟩
        have hb6_ge4 : 4 ≤ b ^ 6 := by
          have h26 : 2 ^ 6 ≤ b ^ 6 := Nat.pow_le_pow_left hb 6
          omega
        have hqb_le : qb ≤ b ^ 6 - 3 := by omega
        have hqb2 : 2 ≤ qb := by
          match h : qb with
          | 0 => exact absurd rfl h0
          | 1 => exact absurd rfl h1
          | _ + 2 => omega
        have hq_val : q = qb + ε := by
          have hmod_q : q = (qb + ε) % b ^ 6 := by
            dsimp only [q]; exact hq_eq
          rw [hmod_q, Nat.mod_eq_of_lt (by omega)]
        have hov : overlapContractF b γ 6 1 q x y ≤ ρ₀ :=
          hρ_plus q (mem_range.2 (Nat.mod_lt _ hb6pos)) (by omega) (by omega) x hx y hy
        calc ‖fourierCoeff b γ L r‖ * ‖fourierCoeff b γ L s‖ *
              ((ρ₀⁻¹) ^ (goodBlockCountShift b k (shift / b ^ V) Bad T r) * ρ₀⁻¹) * overlapContractF b γ 6 1 q x y
            ≤ ‖fourierCoeff b γ L r‖ * ‖fourierCoeff b γ L s‖ *
              ((ρ₀⁻¹) ^ (goodBlockCountShift b k (shift / b ^ V) Bad T r) * ρ₀⁻¹) * ρ₀ :=
              mul_le_mul_of_nonneg_left hov (by positivity)
          _ = ‖fourierCoeff b γ L r‖ * ‖fourierCoeff b γ L s‖ *
              (ρ₀⁻¹) ^ (goodBlockCountShift b k (shift / b ^ V) Bad T r) := by field_simp [hρ₀0.ne']
      · rw [if_neg hgood, add_zero]
        have hov := overlapContractF_le_one b hb γ 6 1 q (Nat.coprime_one_left b) x y
        calc ‖fourierCoeff b γ L r‖ * ‖fourierCoeff b γ L s‖ *
              (ρ₀⁻¹) ^ (goodBlockCountShift b k (shift / b ^ V) Bad T r) * overlapContractF b γ 6 1 q x y
            ≤ ‖fourierCoeff b γ L r‖ * ‖fourierCoeff b γ L s‖ *
              (ρ₀⁻¹) ^ (goodBlockCountShift b k (shift / b ^ V) Bad T r) * 1 :=
              mul_le_mul_of_nonneg_left hov (by positivity)
          _ = _ := mul_one _
    exact (Finset.sum_le_sum hstep).trans ih

noncomputable def badSetMinus4 (b : ℕ) (γ : ℝ) : Finset ℕ :=
  {(qBad0 b γ + 1) % b ^ 6, qBad0 b γ, (qBad0 b γ + b ^ 6 - 1) % b ^ 6, (qBad0 b γ + b ^ 6 - 2) % b ^ 6}

lemma card_badSetMinus4_le (b : ℕ) (γ : ℝ) : (badSetMinus4 b γ).card ≤ 4 := by
  unfold badSetMinus4
  have h1 := Finset.card_insert_le ((qBad0 b γ + 1) % b ^ 6) ({qBad0 b γ, (qBad0 b γ + b ^ 6 - 1) % b ^ 6, (qBad0 b γ + b ^ 6 - 2) % b ^ 6} : Finset ℕ)
  have h2 := Finset.card_insert_le (qBad0 b γ) ({(qBad0 b γ + b ^ 6 - 1) % b ^ 6, (qBad0 b γ + b ^ 6 - 2) % b ^ 6} : Finset ℕ)
  have h3 := Finset.card_insert_le ((qBad0 b γ + b ^ 6 - 1) % b ^ 6) ({(qBad0 b γ + b ^ 6 - 2) % b ^ 6} : Finset ℕ)
  have h4 : ({(qBad0 b γ + b ^ 6 - 2) % b ^ 6} : Finset ℕ).card = 1 := Finset.card_singleton _
  omega

/-- Shifted Minus martingale: holds for ANY `shift : ℕ` (with `shiftV = shift / b ^ V`) and ANY `k ≥ 1`! -/
lemma martingale_overlap_le_one_minus_shift (b : ℕ) (hb : 2 ≤ b) (γ : ℝ)
    (ρ₀ : ℝ) (hρ₀0 : 0 < ρ₀)
    (hρ_minus : ∀ q ∈ range (b ^ 6), q ∉ badSetMinus3 b γ →
      ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
        overlapContractF b γ 6 (b ^ 6 - 1) q x y ≤ ρ₀)
    (V k shift : ℕ) (hV : 6 ≤ V) (hk : 1 ≤ k) :
    let α := k * b ^ V - 1
    let Bad := badSetMinus4 b γ
    ∀ T : ℕ,
      ∑ h ∈ range (b ^ (V + 6 * T)),
        ‖fourierCoeff b γ (V + 6 * T) h‖ *
          ‖fourierCoeff b γ (V + 6 * T) ((α * h + shift) % b ^ (V + 6 * T))‖ *
          (ρ₀⁻¹) ^ (goodBlockCountShift b k (shift / b ^ V) Bad T h) ≤ 1 := by
  intro α Bad T
  have hbpos : 0 < b := by omega
  have hb6_ge4 : 4 ≤ b ^ 6 := by have : 2 ^ 6 ≤ b ^ 6 := Nat.pow_le_pow_left hb 6; omega
  have hbV_pos : 1 ≤ k * b ^ V := by have := Nat.one_le_pow V b hbpos; nlinarith
  have hα_succ : α + 1 = k * b ^ V := Nat.sub_add_cancel hbV_pos
  have hcop_α : Nat.Coprime α b := by
    have hdvd : b ∣ k * b ^ V := dvd_mul_of_dvd_right (dvd_pow_self b (by omega)) k
    rw [Nat.coprime_iff_gcd_eq_one]; by_contra hne
    have h1 : 1 < Nat.gcd α b := by have := Nat.gcd_pos_of_pos_right α hbpos; omega
    have hd4 : Nat.gcd α b ∣ 1 := (Nat.dvd_add_right (Nat.gcd_dvd_left α b)).1 (by rw [hα_succ]; exact dvd_trans (Nat.gcd_dvd_right α b) hdvd)
    have := Nat.le_of_dvd zero_lt_one hd4; omega
  have hcop_bm1 : Nat.Coprime (b ^ 6 - 1) b := by
    have hcop6 : Nat.Coprime (b ^ 6 - 1) (b ^ 6) := by
      rw [show b ^ 6 = (b ^ 6 - 1) + 1 by omega]; exact Nat.coprime_self_add_right.2 (Nat.coprime_one_right _)
    exact hcop6.coprime_dvd_right (dvd_pow_self b (by norm_num))
  induction T with
  | zero =>
    simp only [mul_zero, add_zero, goodBlockCountShift, range_zero, Finset.sum_empty, pow_zero, mul_one]
    calc shiftedTwoChannelOverlap b γ V α shift ≤ shiftedTwoChannelOverlap b γ 0 α shift :=
          shiftedTwoChannelOverlap_le_of_le b hb γ α shift hcop_α (Nat.zero_le V)
      _ = 1 := shiftedTwoChannelOverlap_zero b γ α shift
  | succ T ih =>
    set L := V + 6 * T
    rw [show V + 6 * (T + 1) = L + 6 by dsimp only [L]; omega]
    have hsplit : ∑ h ∈ range (b ^ (L + 6)),
        ‖fourierCoeff b γ (L + 6) h‖ * ‖fourierCoeff b γ (L + 6) ((α * h + shift) % b ^ (L + 6))‖ *
          (ρ₀⁻¹) ^ (goodBlockCountShift b k (shift / b ^ V) Bad (T + 1) h) =
      ∑ r ∈ range (b ^ L), ∑ R ∈ range (b ^ 6),
        ‖fourierCoeff b γ (L + 6) (r + R * b ^ L)‖ *
          ‖fourierCoeff b γ (L + 6) ((α * (r + R * b ^ L) + shift) % b ^ (L + 6))‖ *
          (ρ₀⁻¹) ^ (goodBlockCountShift b k (shift / b ^ V) Bad (T + 1) (r + R * b ^ L)) := by
      rw [pow_add]; exact sum_range_mul_split (b ^ L) _ (b ^ 6)
    rw [hsplit]
    have hstep : ∀ r ∈ range (b ^ L),
        ∑ R ∈ range (b ^ 6),
          ‖fourierCoeff b γ (L + 6) (r + R * b ^ L)‖ *
            ‖fourierCoeff b γ (L + 6) ((α * (r + R * b ^ L) + shift) % b ^ (L + 6))‖ *
            (ρ₀⁻¹) ^ (goodBlockCountShift b k (shift / b ^ V) Bad (T + 1) (r + R * b ^ L)) ≤
        ‖fourierCoeff b γ L r‖ * ‖fourierCoeff b γ L ((α * r + shift) % b ^ L)‖ *
          (ρ₀⁻¹) ^ (goodBlockCountShift b k (shift / b ^ V) Bad T r) := by
      intro r hr; have hr_lt := mem_range.1 hr
      have hbLpos : 0 < b ^ L := pow_pos hbpos L
      have hb6pos : 0 < b ^ 6 := pow_pos hbpos 6
      set s := (α * r + shift) % b ^ L
      set q := ((α * r + shift) / b ^ L) % b ^ 6
      set x : ℝ := (r : ℝ) / ((b ^ L : ℕ) : ℝ)
      set y : ℝ := (s : ℝ) / ((b ^ L : ℕ) : ℝ)
      have hx : x ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, by
        rw [div_le_one (by positivity : (0 : ℝ) < ((b ^ L : ℕ) : ℝ))]; exact_mod_cast le_of_lt hr_lt⟩
      have hy : y ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, by
        rw [div_le_one (by positivity : (0 : ℝ) < ((b ^ L : ℕ) : ℝ))]; exact_mod_cast le_of_lt (Nat.mod_lt _ hbLpos)⟩
      have hmod_α : ∀ R : ℕ,
          (α * (r + R * b ^ L) + shift) % b ^ (L + 6) = s + ((q + (b ^ 6 - 1) * R) % b ^ 6) * b ^ L := by
        intro R
        have hV6 : b ^ (L + V) = b ^ (L + 6) * b ^ (V - 6) := by rw [← pow_add]; congr 1; omega
        have hcong : α * (r + R * b ^ L) + shift ≡ (α * r + shift) + (b ^ 6 - 1) * R * b ^ L [MOD b ^ (L + 6)] := by
          have hlin : (α * (r + R * b ^ L) + shift) + R * b ^ (L + 6) =
              ((α * r + shift) + (b ^ 6 - 1) * R * b ^ L) + (k * R * b ^ (V - 6)) * b ^ (L + 6) := by
            have h1 : α * R * b ^ L + R * b ^ L = k * R * (b ^ V * b ^ L) := by
              calc α * R * b ^ L + R * b ^ L = (α + 1) * R * b ^ L := by ring
                _ = k * b ^ V * R * b ^ L := by rw [hα_succ]
                _ = _ := by ring
            have h2 : (b ^ 6 - 1) * R * b ^ L + R * b ^ L = R * b ^ (L + 6) := by
              have hbm : (b ^ 6 - 1) + 1 = b ^ 6 := by omega
              calc (b ^ 6 - 1) * R * b ^ L + R * b ^ L = ((b ^ 6 - 1) + 1) * R * b ^ L := by ring
                _ = b ^ 6 * R * b ^ L := by rw [hbm]
                _ = R * (b ^ L * b ^ 6) := by ring
                _ = R * b ^ (L + 6) := by rw [← pow_add]
            have hLV : b ^ V * b ^ L = b ^ (L + 6) * b ^ (V - 6) := by rw [← pow_add, add_comm V L]; exact hV6
            calc (α * (r + R * b ^ L) + shift) + R * b ^ (L + 6)
                = (α * r + shift) + (α * R * b ^ L + R * b ^ L) + (b ^ 6 - 1) * R * b ^ L := by rw [← h2]; ring
              _ = (α * r + shift) + k * R * (b ^ V * b ^ L) + (b ^ 6 - 1) * R * b ^ L := by rw [h1]
              _ = ((α * r + shift) + (b ^ 6 - 1) * R * b ^ L) + (k * R * b ^ (V - 6)) * b ^ (L + 6) := by rw [hLV]; ring
          have hm := congrArg (· % b ^ (L + 6)) hlin
          rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right] at hm; exact hm
        rw [hcong]
        have hdiv : α * r + shift = s + ((α * r + shift) / b ^ L) * b ^ L := by
          have := Nat.div_add_mod (α * r + shift) (b ^ L); dsimp only [s]; rw [mul_comm] at this; linarith
        have hlin2 : (α * r + shift) + (b ^ 6 - 1) * R * b ^ L =
            (s + ((q + (b ^ 6 - 1) * R) % b ^ 6) * b ^ L) +
              (((α * r + shift) / b ^ L + (b ^ 6 - 1) * R) / b ^ 6) * b ^ (L + 6) := by
          have hqm : ((α * r + shift) / b ^ L + (b ^ 6 - 1) * R) % b ^ 6 = (q + (b ^ 6 - 1) * R) % b ^ 6 := by
            dsimp only [q]; exact Nat.ModEq.add_right _ (Nat.mod_modEq _ _).symm
          have hdm := Nat.div_add_mod ((α * r + shift) / b ^ L + (b ^ 6 - 1) * R) (b ^ 6); rw [hqm] at hdm
          have hpL6 : b ^ (L + 6) = b ^ L * b ^ 6 := pow_add b L 6
          calc (α * r + shift) + (b ^ 6 - 1) * R * b ^ L
              = s + ((α * r + shift) / b ^ L + (b ^ 6 - 1) * R) * b ^ L := by nth_rw 1 [hdiv]; ring
            _ = s + (b ^ 6 * (((α * r + shift) / b ^ L + (b ^ 6 - 1) * R) / b ^ 6) +
                  (q + (b ^ 6 - 1) * R) % b ^ 6) * b ^ L := by nth_rw 1 [← hdm]
            _ = (s + ((q + (b ^ 6 - 1) * R) % b ^ 6) * b ^ L) +
                  (((α * r + shift) / b ^ L + (b ^ 6 - 1) * R) / b ^ 6) * (b ^ L * b ^ 6) := by ring
            _ = _ := by rw [← hpL6]
        have hlt2 : s + ((q + (b ^ 6 - 1) * R) % b ^ 6) * b ^ L < b ^ (L + 6) := by
          rw [show b ^ (L + 6) = b ^ L * b ^ 6 from pow_add b L 6]
          have hs_lt : s < b ^ L := Nat.mod_lt _ hbLpos
          have hqR_lt : (q + (b ^ 6 - 1) * R) % b ^ 6 < b ^ 6 := Nat.mod_lt _ hb6pos
          calc s + ((q + (b ^ 6 - 1) * R) % b ^ 6) * b ^ L < b ^ L + ((q + (b ^ 6 - 1) * R) % b ^ 6) * b ^ L :=
                Nat.add_lt_add_right hs_lt _
            _ = ((q + (b ^ 6 - 1) * R) % b ^ 6 + 1) * b ^ L := by ring
            _ ≤ b ^ 6 * b ^ L := Nat.mul_le_mul_right _ hqR_lt
            _ = b ^ L * b ^ 6 := mul_comm _ _
        rw [hlin2, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt2]
      have hG_indep : ∀ R : ℕ,
          goodBlockCountShift b k (shift / b ^ V) Bad (T + 1) (r + R * b ^ L) =
            goodBlockCountShift b k (shift / b ^ V) Bad (T + 1) r :=
        fun R => goodBlockCountShift_add_mul_pow b k (shift / b ^ V) Bad (T + 1) L r R hbpos (by dsimp only [L]; omega)
      have hrew : ∑ R ∈ range (b ^ 6),
          ‖fourierCoeff b γ (L + 6) (r + R * b ^ L)‖ *
            ‖fourierCoeff b γ (L + 6) ((α * (r + R * b ^ L) + shift) % b ^ (L + 6))‖ *
            (ρ₀⁻¹) ^ (goodBlockCountShift b k (shift / b ^ V) Bad (T + 1) (r + R * b ^ L)) =
        (‖fourierCoeff b γ L r‖ * ‖fourierCoeff b γ L s‖ *
            (ρ₀⁻¹) ^ (goodBlockCountShift b k (shift / b ^ V) Bad (T + 1) r)) *
          overlapContractF b γ 6 (b ^ 6 - 1) q x y := by
        unfold overlapContractF; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun R _ => ?_
        rw [hG_indep R, hmod_α R, norm_fourierCoeff_add_pow b hb γ L 6 r R,
          norm_fourierCoeff_add_pow b hb γ L 6 s ((q + (b ^ 6 - 1) * R) % b ^ 6),
          Nat.mod_eq_of_lt hr_lt, Nat.mod_eq_of_lt (Nat.mod_lt _ hbLpos)]; ring
      rw [hrew]
      have hG_succ : goodBlockCountShift b k (shift / b ^ V) Bad (T + 1) r =
          goodBlockCountShift b k (shift / b ^ V) Bad T r +
            if ((k * r + shift / b ^ V) / b ^ (6 * T)) % b ^ 6 ∉ Bad then 1 else 0 := by
        unfold goodBlockCountShift; rw [Finset.sum_range_succ]
      rw [hG_succ]
      by_cases hgood : ((k * r + shift / b ^ V) / b ^ (6 * T)) % b ^ 6 ∉ Bad
      · rw [if_pos hgood, pow_succ]
        have hqb_rel : ∃ ε : ℕ, ε ≤ 1 ∧ ((k * r + shift / b ^ V) / b ^ (6 * T)) % b ^ 6 = (q + ε) % b ^ 6 := by
          have hbVpos : 0 < b ^ V := pow_pos hbpos V
          have hkr_eq : (k * r + shift / b ^ V) * b ^ V + shift % b ^ V = (α * r + shift) + r := by
            have hsh := Nat.div_add_mod shift (b ^ V)
            calc (k * r + shift / b ^ V) * b ^ V + shift % b ^ V
                = (k * b ^ V) * r + (b ^ V * (shift / b ^ V) + shift % b ^ V) := by ring
              _ = (α + 1) * r + shift := by rw [← hα_succ, hsh]
              _ = (α * r + shift) + r := by ring
          have hdiv_kr : (k * r + shift / b ^ V) / b ^ (6 * T) = ((α * r + shift) + r) / b ^ L := by
            have hLsplit : b ^ L = b ^ V * b ^ (6 * T) := by dsimp only [L]; rw [pow_add]
            rw [hLsplit, ← Nat.div_div_eq_div_mul, ← hkr_eq]
            rw [add_comm ((k * r + shift / b ^ V) * b ^ V) (shift % b ^ V),
              Nat.add_mul_div_right _ _ hbVpos,
              Nat.div_eq_of_lt (Nat.mod_lt shift hbVpos), zero_add]
          have hsplit_ar : (α * r + shift) + r = ((α * r + shift) / b ^ L) * b ^ L + (s + r) := by
            have := Nat.div_add_mod (α * r + shift) (b ^ L); dsimp only [s]; linarith
          have hdiv2 : ((α * r + shift) + r) / b ^ L = (α * r + shift) / b ^ L + (s + r) / b ^ L := by
            rw [hsplit_ar, add_comm, Nat.add_mul_div_right _ _ hbLpos, add_comm]
          refine ⟨(s + r) / b ^ L, ?_, ?_⟩
          · have hs_lt : s < b ^ L := Nat.mod_lt _ hbLpos
            exact Nat.lt_succ_iff.1 (Nat.div_lt_of_lt_mul (by omega))
          · rw [hdiv_kr, hdiv2]; exact Nat.ModEq.add_right _ (Nat.mod_modEq _ _).symm
        rcases hqb_rel with ⟨ε, hε, hqb_eq⟩
        have hq_not_bad3 : q ∉ badSetMinus3 b γ := by
          intro hq3; apply hgood
          rcases qBad0_bounds b hb γ with ⟨hqb0_lt, _, _⟩
          unfold badSetMinus3 at hq3; simp only [Finset.mem_insert, Finset.mem_singleton] at hq3
          dsimp only [Bad]; unfold badSetMinus4; simp only [Finset.mem_insert, Finset.mem_singleton]
          rcases (by omega : ε = 0 ∨ ε = 1) with rfl | rfl
          · rw [add_zero, Nat.mod_eq_of_lt (Nat.mod_lt _ hb6pos)] at hqb_eq; rw [hqb_eq]
            rcases hq3 with h | h | h
            · right; left; exact h
            · right; right; left; exact h
            · right; right; right; exact h
          · rw [hqb_eq]
            rcases hq3 with h | h | h
            · left; rw [h]
            · right; left; rw [h]
              have hm : ((qBad0 b γ + b ^ 6 - 1) % b ^ 6 + 1) % b ^ 6 = (qBad0 b γ + b ^ 6) % b ^ 6 := by
                have h1 := Nat.ModEq.add_right 1 (Nat.mod_modEq (qBad0 b γ + b ^ 6 - 1) (b ^ 6))
                rw [Nat.ModEq] at h1; rw [h1]; congr 1; omega
              rw [hm, Nat.add_mod_right, Nat.mod_eq_of_lt hqb0_lt]
            · right; right; left; rw [h]
              have h1 := Nat.ModEq.add_right 1 (Nat.mod_modEq (qBad0 b γ + b ^ 6 - 2) (b ^ 6))
              rw [Nat.ModEq] at h1; rw [h1]; congr 1; omega
        have hov : overlapContractF b γ 6 (b ^ 6 - 1) q x y ≤ ρ₀ :=
          hρ_minus q (mem_range.2 (Nat.mod_lt _ hb6pos)) hq_not_bad3 x hx y hy
        calc ‖fourierCoeff b γ L r‖ * ‖fourierCoeff b γ L s‖ *
              ((ρ₀⁻¹) ^ (goodBlockCountShift b k (shift / b ^ V) Bad T r) * ρ₀⁻¹) * overlapContractF b γ 6 (b ^ 6 - 1) q x y
            ≤ ‖fourierCoeff b γ L r‖ * ‖fourierCoeff b γ L s‖ *
              ((ρ₀⁻¹) ^ (goodBlockCountShift b k (shift / b ^ V) Bad T r) * ρ₀⁻¹) * ρ₀ :=
              mul_le_mul_of_nonneg_left hov (by positivity)
          _ = ‖fourierCoeff b γ L r‖ * ‖fourierCoeff b γ L s‖ *
              (ρ₀⁻¹) ^ (goodBlockCountShift b k (shift / b ^ V) Bad T r) := by field_simp [hρ₀0.ne']
      · rw [if_neg hgood, add_zero]
        have hov := overlapContractF_le_one b hb γ 6 (b ^ 6 - 1) q hcop_bm1 x y
        calc ‖fourierCoeff b γ L r‖ * ‖fourierCoeff b γ L s‖ *
              (ρ₀⁻¹) ^ (goodBlockCountShift b k (shift / b ^ V) Bad T r) * overlapContractF b γ 6 (b ^ 6 - 1) q x y
            ≤ ‖fourierCoeff b γ L r‖ * ‖fourierCoeff b γ L s‖ *
              (ρ₀⁻¹) ^ (goodBlockCountShift b k (shift / b ^ V) Bad T r) * 1 :=
              mul_le_mul_of_nonneg_left hov (by positivity)
          _ = _ := mul_one _
    exact (Finset.sum_le_sum hstep).trans ih

lemma shifted_overlap_scale_shift_from_martingale_and_mgf (b : ℕ) (hb : 2 ≤ b) (γ : ℝ)
    (ρ₀ p₀ : ℝ) (hρ₀0 : 0 < ρ₀) (hρ₀1 : ρ₀ < 1) (hp₀0 : 0 < p₀) (hp₀1 : p₀ < 1) :
    ∃ C > (0 : ℝ), ∃ c > (0 : ℝ),
      ∀ (V k α shift : ℕ) (Bad : Finset ℕ),
        Nat.Coprime α b →
        (∀ T : ℕ, ∑ h ∈ range (b ^ (V + 6 * T)),
          ‖fourierCoeff b γ (V + 6 * T) h‖ *
            ‖fourierCoeff b γ (V + 6 * T) ((α * h + shift) % b ^ (V + 6 * T))‖ *
            (ρ₀⁻¹) ^ (goodBlockCountShift b k (shift / b ^ V) Bad T h) ≤ 1) →
        (∀ T : ℕ, ∑ h ∈ range (b ^ (V + 6 * T)),
          ‖fourierCoeff b γ (V + 6 * T) h‖ ^ 2 *
            ((1 / 2 : ℝ) ^ (goodBlockCountShift b k (shift / b ^ V) Bad T h)) ≤ (1 - p₀ / 2) ^ T) →
        ∀ L : ℕ, V ≤ L →
          shiftedTwoChannelOverlap b γ L α shift ≤ C * ((b ^ (L - V) : ℕ) : ℝ) ^ (-c) := by
  have hbpos : 0 < b := by omega
  have h1mp_pos : 0 < 1 - p₀ / 2 := by linarith
  have h1mp_lt1 : 1 - p₀ / 2 < 1 := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog1mp_neg : Real.log (1 - p₀ / 2) < 0 := Real.log_neg h1mp_pos h1mp_lt1
  set δ : ℝ := -Real.log (1 - p₀ / 2) / (2 * Real.log 2)
  have hδ_pos : 0 < δ := div_pos (neg_pos.2 hlog1mp_neg) (by positivity)
  have hη1_pos : 0 < ρ₀ ^ δ := Real.rpow_pos_of_pos hρ₀0 δ
  have hη1_lt1 : ρ₀ ^ δ < 1 := Real.rpow_lt_one hρ₀0.le hρ₀1 hδ_pos
  have hη2_pos : 0 < (1 - p₀ / 2) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos h1mp_pos _
  have hη2_lt1 : (1 - p₀ / 2) ^ (1 / 4 : ℝ) < 1 := Real.rpow_lt_one h1mp_pos.le h1mp_lt1 (by norm_num)
  set η : ℝ := max (ρ₀ ^ δ) ((1 - p₀ / 2) ^ (1 / 4 : ℝ))
  have hη_pos : 0 < η := lt_max_of_lt_left hη1_pos
  have hη_lt1 : η < 1 := max_lt hη1_lt1 hη2_lt1
  have hlogb_pos : 0 < Real.log (b : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < b))
  have hlogη_neg : Real.log η < 0 := Real.log_neg hη_pos hη_lt1
  set c : ℝ := -Real.log η / (6 * Real.log (b : ℝ))
  have hc_pos : 0 < c := div_pos (neg_pos.2 hlogη_neg) (by positivity)
  refine ⟨2 / η, div_pos (by norm_num) hη_pos, c, hc_pos, ?_⟩
  intro V k α shift Bad hcop_α hMart hMGF L hVL
  set T := (L - V) / 6
  have hVT_le : V + 6 * T ≤ L := by dsimp only [T]; omega
  have hL_lt : L - V < 6 * (T + 1) := by dsimp only [T]; omega
  have hstepT : shiftedTwoChannelOverlap b γ (V + 6 * T) α shift ≤ 2 * η ^ T := by
    classical
    set N := b ^ (V + 6 * T)
    set G := goodBlockCountShift b k (shift / b ^ V) Bad T
    set A := (range N).filter (fun h => δ * (T : ℝ) ≤ (G h : ℝ))
    set B := (range N).filter (fun h => ¬(δ * (T : ℝ) ≤ (G h : ℝ)))
    have hsplit_AB : shiftedTwoChannelOverlap b γ (V + 6 * T) α shift =
        (∑ h ∈ A, ‖fourierCoeff b γ (V + 6 * T) h‖ * ‖fourierCoeff b γ (V + 6 * T) ((α * h + shift) % N)‖) +
        (∑ h ∈ B, ‖fourierCoeff b γ (V + 6 * T) h‖ * ‖fourierCoeff b γ (V + 6 * T) ((α * h + shift) % N)‖) := by
      unfold shiftedTwoChannelOverlap
      exact (Finset.sum_filter_add_sum_filter_not (range N) _ _).symm
    have hA_le : ∑ h ∈ A, ‖fourierCoeff b γ (V + 6 * T) h‖ * ‖fourierCoeff b γ (V + 6 * T) ((α * h + shift) % N)‖ ≤ η ^ T := by
      have htermA : ∀ h ∈ A,
          ‖fourierCoeff b γ (V + 6 * T) h‖ * ‖fourierCoeff b γ (V + 6 * T) ((α * h + shift) % N)‖ ≤
            (ρ₀ ^ δ) ^ T * (‖fourierCoeff b γ (V + 6 * T) h‖ *
              ‖fourierCoeff b γ (V + 6 * T) ((α * h + shift) % N)‖ * (ρ₀⁻¹) ^ (G h)) := by
        intro h hh
        have hG : δ * (T : ℝ) ≤ (G h : ℝ) := (mem_filter.1 hh).2
        have hpow_le : ρ₀ ^ (G h) ≤ (ρ₀ ^ δ) ^ T := by
          rw [← Real.rpow_natCast ρ₀, ← Real.rpow_natCast (ρ₀ ^ δ), ← Real.rpow_mul hρ₀0.le]
          exact Real.rpow_le_rpow_of_exponent_ge hρ₀0 hρ₀1.le hG
        have h1_le : 1 ≤ (ρ₀ ^ δ) ^ T * (ρ₀⁻¹) ^ (G h) := by
          rw [inv_pow, ← div_eq_mul_inv, one_le_div (pow_pos hρ₀0 _)]; exact hpow_le
        calc ‖fourierCoeff b γ (V + 6 * T) h‖ * ‖fourierCoeff b γ (V + 6 * T) ((α * h + shift) % N)‖
            = (‖fourierCoeff b γ (V + 6 * T) h‖ * ‖fourierCoeff b γ (V + 6 * T) ((α * h + shift) % N)‖) * 1 := (mul_one _).symm
          _ ≤ (‖fourierCoeff b γ (V + 6 * T) h‖ * ‖fourierCoeff b γ (V + 6 * T) ((α * h + shift) % N)‖) *
                ((ρ₀ ^ δ) ^ T * (ρ₀⁻¹) ^ (G h)) := mul_le_mul_of_nonneg_left h1_le (by positivity)
          _ = _ := by ring
      calc ∑ h ∈ A, ‖fourierCoeff b γ (V + 6 * T) h‖ * ‖fourierCoeff b γ (V + 6 * T) ((α * h + shift) % N)‖
          ≤ ∑ h ∈ A, (ρ₀ ^ δ) ^ T * (‖fourierCoeff b γ (V + 6 * T) h‖ *
              ‖fourierCoeff b γ (V + 6 * T) ((α * h + shift) % N)‖ * (ρ₀⁻¹) ^ (G h)) := Finset.sum_le_sum htermA
        _ = (ρ₀ ^ δ) ^ T * ∑ h ∈ A, ‖fourierCoeff b γ (V + 6 * T) h‖ *
              ‖fourierCoeff b γ (V + 6 * T) ((α * h + shift) % N)‖ * (ρ₀⁻¹) ^ (G h) := (Finset.mul_sum _ _ _).symm
        _ ≤ (ρ₀ ^ δ) ^ T * ∑ h ∈ range N, ‖fourierCoeff b γ (V + 6 * T) h‖ *
              ‖fourierCoeff b γ (V + 6 * T) ((α * h + shift) % N)‖ * (ρ₀⁻¹) ^ (G h) :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity) (by positivity)
        _ ≤ (ρ₀ ^ δ) ^ T * 1 := mul_le_mul_of_nonneg_left (hMart T) (by positivity)
        _ = (ρ₀ ^ δ) ^ T := mul_one _
        _ ≤ η ^ T := pow_le_pow_left₀ hη1_pos.le (le_max_left _ _) T
    have hB_le : ∑ h ∈ B, ‖fourierCoeff b γ (V + 6 * T) h‖ * ‖fourierCoeff b γ (V + 6 * T) ((α * h + shift) % N)‖ ≤ η ^ T := by
      have hCS := Finset.sum_mul_sq_le_sq_mul_sq B
        (fun h => ‖fourierCoeff b γ (V + 6 * T) h‖)
        (fun h => ‖fourierCoeff b γ (V + 6 * T) ((α * h + shift) % N)‖)
      have hsum2_le1 : ∑ h ∈ B, ‖fourierCoeff b γ (V + 6 * T) ((α * h + shift) % N)‖ ^ 2 ≤ 1 := by
        have hsub : ∑ h ∈ B, ‖fourierCoeff b γ (V + 6 * T) ((α * h + shift) % N)‖ ^ 2 ≤
            ∑ h ∈ range N, ‖fourierCoeff b γ (V + 6 * T) ((α * h + shift) % N)‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _
        have hcopN : Nat.Coprime α N := hcop_α.pow_right (V + 6 * T)
        have hNpos : 0 < N := pow_pos hbpos (V + 6 * T)
        have hinj : ∀ h₁ ∈ range N, ∀ h₂ ∈ range N, (α * h₁ + shift) % N = (α * h₂ + shift) % N → h₁ = h₂ := by
          intro h₁ hh₁ h₂ hh₂ heq; have h1 := mem_range.1 hh₁; have h2 := mem_range.1 hh₂
          have hm1 : α * h₁ ≡ α * h₂ [MOD N] := Nat.ModEq.add_right_cancel' shift heq
          have hm := Nat.ModEq.cancel_left_of_coprime hcopN.symm hm1
          rw [Nat.ModEq, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hm; exact hm
        have hsurj : ∀ s ∈ range N, ∃ h ∈ range N, (α * h + shift) % N = s := by
          have := Finset.surjOn_of_injOn_of_card_le (f := fun h => (α * h + shift) % N)
            (s := range N) (t := range N) (fun h _ => mem_range.2 (Nat.mod_lt _ hNpos)) hinj le_rfl
          intro s hs; exact this hs
        have hbij : ∑ h ∈ range N, ‖fourierCoeff b γ (V + 6 * T) ((α * h + shift) % N)‖ ^ 2 =
            ∑ s ∈ range N, ‖fourierCoeff b γ (V + 6 * T) s‖ ^ 2 :=
          Finset.sum_bij (fun h _ => (α * h + shift) % N) (fun h _ => mem_range.2 (Nat.mod_lt _ hNpos))
            hinj (fun s hs => by rcases hsurj s hs with ⟨h, hh, heq⟩; exact ⟨h, hh, heq⟩) (fun _ _ => rfl)
        rw [hbij, sum_fourierCoeff_sq_eq_one b hb γ (V + 6 * T)] at hsub; exact hsub
      have hsum1_le : ∑ h ∈ B, ‖fourierCoeff b γ (V + 6 * T) h‖ ^ 2 ≤ ((1 - p₀ / 2) ^ (1 / 2 : ℝ)) ^ T := by
        have h2pow : (2 : ℝ) ^ (δ * (T : ℝ)) = ((1 - p₀ / 2) ^ (-1 / 2 : ℝ)) ^ T := by
          rw [← Real.rpow_natCast ((1 - p₀ / 2) ^ (-1 / 2 : ℝ)), ← Real.rpow_mul h1mp_pos.le]
          rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_def_of_pos h1mp_pos]
          congr 1; dsimp only [δ]; field_simp [hlog2_pos.ne']
        have htermB : ∀ h ∈ B, ‖fourierCoeff b γ (V + 6 * T) h‖ ^ 2 ≤
            (2 : ℝ) ^ (δ * (T : ℝ)) * (‖fourierCoeff b γ (V + 6 * T) h‖ ^ 2 * ((1 / 2 : ℝ) ^ (G h))) := by
          intro h hh
          have hG : (G h : ℝ) < δ * (T : ℝ) := lt_of_not_ge (mem_filter.1 hh).2
          have hpow_le : (1 / 2 : ℝ) ^ (δ * (T : ℝ)) ≤ (1 / 2 : ℝ) ^ (G h) := by
            rw [← Real.rpow_natCast (1 / 2 : ℝ)]
            exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hG.le
          have h1_le : 1 ≤ (2 : ℝ) ^ (δ * (T : ℝ)) * ((1 / 2 : ℝ) ^ (G h)) := by
            have hinv : (2 : ℝ) ^ (δ * (T : ℝ)) * (1 / 2 : ℝ) ^ (δ * (T : ℝ)) = 1 := by
              rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
            calc (1 : ℝ) = (2 : ℝ) ^ (δ * (T : ℝ)) * (1 / 2 : ℝ) ^ (δ * (T : ℝ)) := hinv.symm
              _ ≤ _ := mul_le_mul_of_nonneg_left hpow_le (by positivity)
          calc ‖fourierCoeff b γ (V + 6 * T) h‖ ^ 2 = ‖fourierCoeff b γ (V + 6 * T) h‖ ^ 2 * 1 := (mul_one _).symm
            _ ≤ ‖fourierCoeff b γ (V + 6 * T) h‖ ^ 2 * ((2 : ℝ) ^ (δ * (T : ℝ)) * ((1 / 2 : ℝ) ^ (G h))) :=
                mul_le_mul_of_nonneg_left h1_le (sq_nonneg _)
            _ = _ := by ring
        calc ∑ h ∈ B, ‖fourierCoeff b γ (V + 6 * T) h‖ ^ 2
            ≤ ∑ h ∈ B, (2 : ℝ) ^ (δ * (T : ℝ)) * (‖fourierCoeff b γ (V + 6 * T) h‖ ^ 2 * ((1 / 2 : ℝ) ^ (G h))) :=
              Finset.sum_le_sum htermB
          _ = (2 : ℝ) ^ (δ * (T : ℝ)) * ∑ h ∈ B, ‖fourierCoeff b γ (V + 6 * T) h‖ ^ 2 * ((1 / 2 : ℝ) ^ (G h)) :=
              (Finset.mul_sum _ _ _).symm
          _ ≤ (2 : ℝ) ^ (δ * (T : ℝ)) * ∑ h ∈ range N, ‖fourierCoeff b γ (V + 6 * T) h‖ ^ 2 * ((1 / 2 : ℝ) ^ (G h)) :=
              mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity) (by positivity)
          _ ≤ (2 : ℝ) ^ (δ * (T : ℝ)) * (1 - p₀ / 2) ^ T := mul_le_mul_of_nonneg_left (hMGF T) (by positivity)
          _ = ((1 - p₀ / 2) ^ (-1 / 2 : ℝ) * (1 - p₀ / 2)) ^ T := by rw [h2pow, mul_pow]
          _ = ((1 - p₀ / 2) ^ (1 / 2 : ℝ)) ^ T := by
              congr 1; calc (1 - p₀ / 2) ^ (-1 / 2 : ℝ) * (1 - p₀ / 2)
                  = (1 - p₀ / 2) ^ (-1 / 2 : ℝ) * (1 - p₀ / 2) ^ (1 : ℝ) := by rw [Real.rpow_one]
                _ = (1 - p₀ / 2) ^ (-1 / 2 + 1 : ℝ) := (Real.rpow_add h1mp_pos _ _).symm
                _ = (1 - p₀ / 2) ^ (1 / 2 : ℝ) := by norm_num
      have hsq_le : (∑ h ∈ B, ‖fourierCoeff b γ (V + 6 * T) h‖ *
          ‖fourierCoeff b γ (V + 6 * T) ((α * h + shift) % N)‖) ^ 2 ≤ (η ^ T) ^ 2 := by
        have h12 : ((1 - p₀ / 2) ^ (1 / 2 : ℝ)) ^ T = (((1 - p₀ / 2) ^ (1 / 4 : ℝ)) ^ T) ^ 2 := by
          rw [← pow_mul, mul_comm T 2, pow_mul]; congr 1
          rw [← Real.rpow_natCast ((1 - p₀ / 2) ^ (1 / 4 : ℝ)), ← Real.rpow_mul h1mp_pos.le]; norm_num
        calc (∑ h ∈ B, ‖fourierCoeff b γ (V + 6 * T) h‖ * ‖fourierCoeff b γ (V + 6 * T) ((α * h + shift) % N)‖) ^ 2
            ≤ (∑ h ∈ B, ‖fourierCoeff b γ (V + 6 * T) h‖ ^ 2) *
              (∑ h ∈ B, ‖fourierCoeff b γ (V + 6 * T) ((α * h + shift) % N)‖ ^ 2) := hCS
          _ ≤ ((1 - p₀ / 2) ^ (1 / 2 : ℝ)) ^ T * 1 :=
              mul_le_mul hsum1_le hsum2_le1 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
          _ = (((1 - p₀ / 2) ^ (1 / 4 : ℝ)) ^ T) ^ 2 := by rw [mul_one, h12]
          _ ≤ (η ^ T) ^ 2 := pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ hη2_pos.le (le_max_right _ _) T) 2
      have hnn_B : 0 ≤ ∑ h ∈ B, ‖fourierCoeff b γ (V + 6 * T) h‖ *
          ‖fourierCoeff b γ (V + 6 * T) ((α * h + shift) % N)‖ := Finset.sum_nonneg fun _ _ => by positivity
      nlinarith [pow_pos hη_pos T]
    rw [hsplit_AB]; linarith
  have hmono := shiftedTwoChannelOverlap_le_of_le b hb γ α shift hcop_α hVT_le
  have hconv : 2 * η ^ T ≤ (2 / η) * ((b ^ (L - V) : ℕ) : ℝ) ^ (-c) := by
    have hpow_eq : ((b ^ (L - V) : ℕ) : ℝ) ^ (-c) = η ^ (((L - V : ℕ) : ℝ) / 6) := by
      have hbLV_pos : (0 : ℝ) < ((b ^ (L - V) : ℕ) : ℝ) := by positivity
      rw [Real.rpow_def_of_pos hbLV_pos, Real.rpow_def_of_pos hη_pos]; congr 1
      rw [Nat.cast_pow, Real.log_pow]; dsimp only [c]; field_simp [hlogb_pos.ne']
    rw [hpow_eq]
    have hη_le : η ^ ((T : ℝ) + 1) ≤ η ^ (((L - V : ℕ) : ℝ) / 6) :=
      Real.rpow_le_rpow_of_exponent_ge hη_pos hη_lt1.le (by
        have h1 : ((L - V : ℕ) : ℝ) < 6 * ((T : ℝ) + 1) := by exact_mod_cast hL_lt
        linarith)
    have hηT1 : η ^ ((T : ℝ) + 1) = η ^ T * η := by
      rw [Real.rpow_add hη_pos, Real.rpow_natCast, Real.rpow_one]
    rw [hηT1] at hη_le
    have hdiv : η ^ T ≤ η⁻¹ * η ^ (((L - V : ℕ) : ℝ) / 6) := by
      rw [← div_eq_inv_mul, le_div_iff₀ hη_pos]; linarith
    calc 2 * η ^ T ≤ 2 * (η⁻¹ * η ^ (((L - V : ℕ) : ℝ) / 6)) := mul_le_mul_of_nonneg_left hdiv (by norm_num)
      _ = (2 / η) * η ^ (((L - V : ℕ) : ℝ) / 6) := by ring
  exact (hmono.trans hstepT).trans hconv

/-- **GRAND FRONT 1 THEOREM (`shifted_two_channel_overlap_scale_shift_all_bases`)**:
100% UNCONDITIONAL CLOSURE OF RESIDUAL R2-A FOR EVERY BASE `b ≥ 2` (PRIME AND COMPOSITE),
WITH ARBITRARY FREQUENCY SHIFT `shift : ℕ`!
For EVERY `b ≥ 2` and EVERY `(b - 1) * γ ∉ ℤ`, there exist universal constants `C(b, γ) > 0`
and `c(b, γ) > 0` (COMPLETELY INDEPENDENT of `α`, `V`, `L`, and `shift`) such that for EVERY
`α ≥ 2` with `Nat.Coprime α b`, letting `V := max (maxDivPow b (α - 1)) (maxDivPow b (α + 1))`,
for EVERY `L ≥ V` and EVERY `shift : ℕ`:
`shiftedTwoChannelOverlap b γ L α shift ≤ C * ((b ^ (L - V) : ℕ) : ℝ) ^ (-c)`. -/
theorem shifted_two_channel_overlap_scale_shift_all_bases (b : ℕ) (hb : 2 ≤ b) (γ : ℝ)
    (hγ : ∀ n : ℤ, ((b : ℝ) - 1) * γ ≠ (n : ℝ)) :
    ∃ C > (0 : ℝ), ∃ c > (0 : ℝ),
      ∀ α : ℕ, 2 ≤ α → Nat.Coprime α b →
        let V := max (maxDivPow b (α - 1)) (maxDivPow b (α + 1))
        ∀ L shift : ℕ, V ≤ L →
          shiftedTwoChannelOverlap b γ L α shift ≤ C * ((b ^ (L - V) : ℕ) : ℝ) ^ (-c) := by
  rcases shifted_two_channel_overlap_decay_uniform_weak b hb γ hγ 6 (by norm_num) with ⟨C₀, hC₀, c₀, hc₀, hU⟩
  rcases exists_uniform_shift_rho b hb γ hγ with ⟨ρ₀, hρ₀0, hρ₀1, hρ_plus, hρ_minus⟩
  set BadPlus : Finset ℕ := {0, 1, b ^ 6 - 2, b ^ 6 - 1}
  have hBadPlus_card : BadPlus.card ≤ 4 := by
    dsimp only [BadPlus]
    have h1 := Finset.card_insert_le 0 ({1, b ^ 6 - 2, b ^ 6 - 1} : Finset ℕ)
    have h2 := Finset.card_insert_le 1 ({b ^ 6 - 2, b ^ 6 - 1} : Finset ℕ)
    have h3 := Finset.card_insert_le (b ^ 6 - 2) ({b ^ 6 - 1} : Finset ℕ)
    have h4 : ({b ^ 6 - 1} : Finset ℕ).card = 1 := Finset.card_singleton _
    omega
  rcases exists_uniform_good_block_mass_not_dvd b hb γ hγ BadPlus hBadPlus_card with ⟨p₁, hp₁0, hp₁1, hp₁⟩
  rcases exists_uniform_good_block_mass_not_dvd b hb γ hγ (badSetMinus4 b γ) (card_badSetMinus4_le b γ) with
    ⟨p₂, hp₂0, hp₂1, hp₂⟩
  rcases shifted_overlap_scale_shift_from_martingale_and_mgf b hb γ ρ₀ p₁ hρ₀0 hρ₀1 hp₁0 hp₁1 with
    ⟨C₁, hC₁, c₁, hc₁, hComb1⟩
  rcases shifted_overlap_scale_shift_from_martingale_and_mgf b hb γ ρ₀ p₂ hρ₀0 hρ₀1 hp₂0 hp₂1 with
    ⟨C₂, hC₂, c₂, hc₂, hComb2⟩
  set C := max C₀ (max C₁ C₂)
  set c := min c₀ (min c₁ c₂)
  have hC_pos : 0 < C := lt_max_of_lt_left hC₀
  have hc_pos : 0 < c := lt_min hc₀ (lt_min hc₁ hc₂)
  refine ⟨C, hC_pos, c, hc_pos, fun α hα hcop => ?_⟩
  intro V L shift hVL
  have hbLV_ge1 : (1 : ℝ) ≤ ((b ^ (L - V) : ℕ) : ℝ) := by
    exact_mod_cast Nat.one_le_pow (L - V) b (by omega)
  by_cases hV6 : V < 6
  · have hnm : ¬(b ^ 6 ∣ Int.natAbs ((α : ℤ) - 1)) := by
      intro hdvd
      rw [show Int.natAbs ((α : ℤ) - 1) = α - 1 by omega] at hdvd
      have hle := le_maxDivPow_of_pow_dvd b (α - 1) 6 hb (by omega) hdvd
      have : maxDivPow b (α - 1) ≤ V := le_max_left _ _
      omega
    have hnp : ¬(b ^ 6 ∣ Int.natAbs ((α : ℤ) + 1)) := by
      intro hdvd
      rw [show Int.natAbs ((α : ℤ) + 1) = α + 1 by omega] at hdvd
      have hle := le_maxDivPow_of_pow_dvd b (α + 1) 6 hb (by omega) hdvd
      have : maxDivPow b (α + 1) ≤ V := le_max_right _ _
      omega
    have hbd := hU α hcop hnm hnp L shift
    have hpow_mono : ((b ^ L : ℕ) : ℝ) ^ (-c₀) ≤ ((b ^ (L - V) : ℕ) : ℝ) ^ (-c) := by
      have h1 : ((b ^ L : ℕ) : ℝ) ^ (-c₀) ≤ ((b ^ (L - V) : ℕ) : ℝ) ^ (-c₀) := by
        have hbase : ((b ^ (L - V) : ℕ) : ℝ) ≤ ((b ^ L : ℕ) : ℝ) := by
          exact_mod_cast Nat.pow_le_pow_right (by omega : 0 < b) (Nat.sub_le L V)
        exact Real.rpow_le_rpow_of_nonpos (by positivity) hbase (by linarith)
      have h2 : ((b ^ (L - V) : ℕ) : ℝ) ^ (-c₀) ≤ ((b ^ (L - V) : ℕ) : ℝ) ^ (-c) :=
        Real.rpow_le_rpow_of_exponent_le hbLV_ge1 (by linarith [min_le_left c₀ (min c₁ c₂)])
      exact h1.trans h2
    calc shiftedTwoChannelOverlap b γ L α shift ≤ C₀ * ((b ^ L : ℕ) : ℝ) ^ (-c₀) := hbd
      _ ≤ C * ((b ^ (L - V) : ℕ) : ℝ) ^ (-c) :=
          mul_le_mul (le_max_left C₀ (max C₁ C₂)) hpow_mono (by positivity) hC_pos.le
  · have hV_ge6 : 6 ≤ V := by omega
    rcases max_choice (maxDivPow b (α - 1)) (maxDivPow b (α + 1)) with hV_eq | hV_eq
    · have hV_eq' : V = maxDivPow b (α - 1) := hV_eq
      have hdvd : b ^ V ∣ α - 1 := by
        rw [hV_eq']; exact pow_dvd_of_le_maxDivPow b (α - 1) hb (by omega)
      rcases hdvd with ⟨k, hk⟩
      have hα_eq : α = 1 + k * b ^ V := by rw [mul_comm] at hk; omega
      have hndvd_k : ¬(b ∣ k) := by
        rintro ⟨m, rfl⟩
        have hdvd1 : b ^ (V + 1) ∣ α - 1 := ⟨m, by rw [hk, pow_succ']; ring⟩
        rw [hV_eq'] at hdvd1
        exact not_pow_succ_dvd_maxDivPow b (α - 1) hb (by omega) hdvd1
      have hbd := hComb1 V k (1 + k * b ^ V) shift BadPlus (hα_eq ▸ hcop)
        (martingale_overlap_le_one_plus_shift b hb γ ρ₀ hρ₀0 hρ_plus V k shift hV_ge6)
        (fun T => sum_fourierCoeff_sq_half_pow_le_lift_not_dvd b hb γ BadPlus p₁ hp₁ k (shift / b ^ V)
          hndvd_k T (V + 6 * T) (by omega)) L hVL
      rw [← hα_eq] at hbd
      have hc_le : c ≤ c₁ := (min_le_right c₀ (min c₁ c₂)).trans (min_le_left c₁ c₂)
      have hC_le : C₁ ≤ C := (le_max_left C₁ C₂).trans (le_max_right C₀ _)
      calc shiftedTwoChannelOverlap b γ L α shift ≤ C₁ * ((b ^ (L - V) : ℕ) : ℝ) ^ (-c₁) := hbd
        _ ≤ C * ((b ^ (L - V) : ℕ) : ℝ) ^ (-c) :=
            mul_le_mul hC_le (Real.rpow_le_rpow_of_exponent_le hbLV_ge1 (by linarith))
              (by positivity) hC_pos.le
    · have hV_eq' : V = maxDivPow b (α + 1) := hV_eq
      have hdvd : b ^ V ∣ α + 1 := by
        rw [hV_eq']; exact pow_dvd_of_le_maxDivPow b (α + 1) hb (by omega)
      rcases hdvd with ⟨k, hk⟩
      have hk1 : 1 ≤ k := by
        by_contra h0
        have hk0 : k = 0 := by omega
        rw [hk0, mul_zero] at hk; omega
      have hα_eq : α = k * b ^ V - 1 := by rw [mul_comm] at hk; omega
      have hndvd_k : ¬(b ∣ k) := by
        rintro ⟨m, rfl⟩
        have hdvd1 : b ^ (V + 1) ∣ α + 1 := ⟨m, by rw [hk, pow_succ']; ring⟩
        rw [hV_eq'] at hdvd1
        exact not_pow_succ_dvd_maxDivPow b (α + 1) hb (by omega) hdvd1
      have hbd := hComb2 V k (k * b ^ V - 1) shift (badSetMinus4 b γ) (hα_eq ▸ hcop)
        (martingale_overlap_le_one_minus_shift b hb γ ρ₀ hρ₀0 hρ_minus V k shift hV_ge6 hk1)
        (fun T => sum_fourierCoeff_sq_half_pow_le_lift_not_dvd b hb γ (badSetMinus4 b γ) p₂ hp₂ k (shift / b ^ V)
          hndvd_k T (V + 6 * T) (by omega)) L hVL
      rw [← hα_eq] at hbd
      have hc_le : c ≤ c₂ := (min_le_right c₀ (min c₁ c₂)).trans (min_le_right c₁ c₂)
      have hC_le : C₂ ≤ C := (le_max_right C₁ C₂).trans (le_max_right C₀ _)
      calc shiftedTwoChannelOverlap b γ L α shift ≤ C₂ * ((b ^ (L - V) : ℕ) : ℝ) ^ (-c₂) := hbd
        _ ≤ C * ((b ^ (L - V) : ℕ) : ℝ) ^ (-c) :=
            mul_le_mul hC_le (Real.rpow_le_rpow_of_exponent_le hbLV_ge1 (by linarith))
              (by positivity) hC_pos.le

/-- **Corollary (`two_channel_overlap_scale_shift_all_bases`)**:
Universal `V`-independent scale-shift decay of `twoChannelOverlap b γ L α` for ALL bases `b ≥ 2`
(prime AND composite), ALL `(b - 1) * γ ∉ ℤ`, and ALL `α ≥ 2` with `Nat.Coprime α b`. -/
theorem two_channel_overlap_scale_shift_all_bases (b : ℕ) (hb : 2 ≤ b) (γ : ℝ)
    (hγ : ∀ n : ℤ, ((b : ℝ) - 1) * γ ≠ (n : ℝ)) :
    ∃ C > (0 : ℝ), ∃ c > (0 : ℝ),
      ∀ α : ℕ, 2 ≤ α → Nat.Coprime α b →
        let V := max (maxDivPow b (α - 1)) (maxDivPow b (α + 1))
        ∀ L : ℕ, V ≤ L →
          twoChannelOverlap b γ L α ≤ C * ((b ^ (L - V) : ℕ) : ℝ) ^ (-c) := by
  rcases shifted_two_channel_overlap_scale_shift_all_bases b hb γ hγ with ⟨C, hC, c, hc, hbd⟩
  exact ⟨C, hC, c, hc, fun α hα hcop L hVL => hbd α hα hcop L 0 hVL⟩

/-- Cyclic two-channel digit-sum correlation with arbitrary frequency twist `ξ`:
bounded by `shiftedTwoChannelOverlap b γ L α ξ`! -/
lemma norm_twisted_two_channel_corr_le_shifted_overlap (b : ℕ) (hb : 2 ≤ b) (γ : ℝ)
    (L α c_shift ξ : ℕ) :
    ‖((b ^ L : ℂ)⁻¹) * ∑ u ∈ range (b ^ L),
        e (γ * ((sb b (u : ℤ) : ℝ) - (sb b (((α * u + c_shift) % b ^ L : ℕ) : ℤ) : ℝ)) -
          ((u * ξ : ℕ) : ℝ) / ((b ^ L : ℕ) : ℝ))‖ ≤
      shiftedTwoChannelOverlap b γ L α ξ := by
  have hbpos : 0 < b := by omega
  have hbLpos : 0 < b ^ L := pow_pos hbpos L
  have hbLR : (0 : ℝ) < ((b ^ L : ℕ) : ℝ) := by positivity
  have hinv : ∀ v : ℕ, v < b ^ L →
      e (γ * (sb b (v : ℤ) : ℝ)) =
        ∑ h ∈ range (b ^ L), fourierCoeff b γ L h * e (((v * h : ℕ) : ℝ) / ((b ^ L : ℕ) : ℝ)) := by
    intro v hv; unfold fourierCoeff; simp_rw [mul_assoc, ← Finset.mul_sum]
    have hswap :
        ∑ h ∈ range (b ^ L),
          (∑ u ∈ range (b ^ L), e (γ * (sb b (u : ℤ) : ℝ) - ((u * h : ℕ) : ℝ) / (b ^ L : ℝ))) *
            e (((v * h : ℕ) : ℝ) / ((b ^ L : ℕ) : ℝ)) =
        ∑ u ∈ range (b ^ L), e (γ * (sb b (u : ℤ) : ℝ)) *
          ∑ h ∈ range (b ^ L), e ((((v : ℤ) - (u : ℤ) : ℤ) : ℝ) * (h : ℝ) / ((b ^ L : ℕ) : ℝ)) := by
      simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun h _ => ?_; rw [← e_add, ← e_add]; congr 1; push_cast; ring
    rw [hswap]
    have hdiag : ∀ u ∈ range (b ^ L),
        e (γ * (sb b (u : ℤ) : ℝ)) *
          ∑ h ∈ range (b ^ L), e ((((v : ℤ) - (u : ℤ) : ℤ) : ℝ) * (h : ℝ) / ((b ^ L : ℕ) : ℝ)) =
        if u = v then ((b ^ L : ℕ) : ℂ) * e (γ * (sb b (v : ℤ) : ℝ)) else 0 := by
      intro u hu; have hu_lt := mem_range.1 hu
      split_ifs with heq
      · subst heq; simp [e_zero, mul_comm]
      · rw [sum_e_div_eq_zero (b ^ L) hbLpos ((v : ℤ) - (u : ℤ)) (by omega) (by rw [abs_lt]; omega), mul_zero]
    rw [Finset.sum_congr rfl hdiag, Finset.sum_ite_eq' (range (b ^ L)) v, if_pos (mem_range.2 hv)]
    have hbLC : (b : ℂ) ^ L ≠ 0 := pow_ne_zero L (Nat.cast_ne_zero.2 hbpos.ne')
    push_cast; field_simp [hbLC]
  have hmain :
      ((b ^ L : ℂ)⁻¹) * ∑ u ∈ range (b ^ L),
        e (γ * ((sb b (u : ℤ) : ℝ) - (sb b (((α * u + c_shift) % b ^ L : ℕ) : ℤ) : ℝ)) -
          ((u * ξ : ℕ) : ℝ) / ((b ^ L : ℕ) : ℝ)) =
      ∑ h ∈ range (b ^ L),
        starRingEnd ℂ (fourierCoeff b γ L h) *
          e (-(((c_shift * h : ℕ) : ℝ) / ((b ^ L : ℕ) : ℝ))) *
          fourierCoeff b γ L ((α * h + ξ) % b ^ L) := by
    have hterm : ∀ u ∈ range (b ^ L),
        e (γ * ((sb b (u : ℤ) : ℝ) - (sb b (((α * u + c_shift) % b ^ L : ℕ) : ℤ) : ℝ)) -
          ((u * ξ : ℕ) : ℝ) / ((b ^ L : ℕ) : ℝ)) =
        ∑ h ∈ range (b ^ L),
          starRingEnd ℂ (fourierCoeff b γ L h) *
            e (-(((c_shift * h : ℕ) : ℝ) / ((b ^ L : ℕ) : ℝ))) *
            e (γ * (sb b (u : ℤ) : ℝ) - ((u * ((α * h + ξ) % b ^ L) : ℕ) : ℝ) / ((b ^ L : ℕ) : ℝ)) := by
      intro u _
      have hsplit_e : e (γ * ((sb b (u : ℤ) : ℝ) - (sb b (((α * u + c_shift) % b ^ L : ℕ) : ℤ) : ℝ)) -
            ((u * ξ : ℕ) : ℝ) / ((b ^ L : ℕ) : ℝ)) =
          e (γ * (sb b (u : ℤ) : ℝ) - ((u * ξ : ℕ) : ℝ) / ((b ^ L : ℕ) : ℝ)) *
            starRingEnd ℂ (e (γ * (sb b (((α * u + c_shift) % b ^ L : ℕ) : ℤ) : ℝ))) := by
        rw [← e_sub]; congr 1; ring
      rw [hsplit_e, hinv ((α * u + c_shift) % b ^ L) (Nat.mod_lt _ hbLpos), map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [map_mul]
      have hconj_e : starRingEnd ℂ (e ((((α * u + c_shift) % b ^ L) * h : ℕ) / ((b ^ L : ℕ) : ℝ))) =
          e (-(((c_shift * h : ℕ) : ℝ) / ((b ^ L : ℕ) : ℝ))) *
            e (-(((u * (α * h) : ℕ) : ℝ) / ((b ^ L : ℕ) : ℝ))) := by
        have h1 : starRingEnd ℂ (e ((((α * u + c_shift) % b ^ L) * h : ℕ) / ((b ^ L : ℕ) : ℝ))) =
            e (-((((α * u + c_shift) % b ^ L) * h : ℕ) / ((b ^ L : ℕ) : ℝ))) := by
          have := e_sub 0 ((((α * u + c_shift) % b ^ L) * h : ℕ) / ((b ^ L : ℕ) : ℝ))
          rw [zero_sub, e_zero, one_mul] at this; exact this.symm
        rw [h1, ← e_add]
        have hcong : ((α * u + c_shift) % b ^ L) * h ≡ c_shift * h + u * (α * h) [MOD b ^ L] := by
          calc ((α * u + c_shift) % b ^ L) * h ≡ (α * u + c_shift) * h [MOD b ^ L] :=
                Nat.ModEq.mul_right h (Nat.mod_modEq _ _)
            _ = c_shift * h + u * (α * h) := by ring
        have hdvd : ((b ^ L : ℕ) : ℤ) ∣ (((c_shift * h + u * (α * h) : ℕ) : ℤ) -
            ((((α * u + c_shift) % b ^ L) * h : ℕ) : ℤ)) :=
          Int.ModEq.dvd (by exact_mod_cast hcong)
        rcases hdvd with ⟨k, hk⟩
        have hkR : (((c_shift * h + u * (α * h) : ℕ) : ℝ) -
            ((((α * u + c_shift) % b ^ L) * h : ℕ) : ℝ)) = ((b ^ L : ℕ) : ℝ) * (k : ℝ) := by exact_mod_cast hk
        have harg : -((((α * u + c_shift) % b ^ L) * h : ℕ) / ((b ^ L : ℕ) : ℝ)) =
            (-(((c_shift * h : ℕ) : ℝ) / ((b ^ L : ℕ) : ℝ)) +
              -(((u * (α * h) : ℕ) : ℝ) / ((b ^ L : ℕ) : ℝ))) + (k : ℝ) := by
          push_cast at hkR ⊢; field_simp [hbLR.ne']; linarith
        rw [harg, e_add, e_int, mul_one]
      rw [hconj_e]
      have hcomb : e (γ * (sb b (u : ℤ) : ℝ) - ((u * ξ : ℕ) : ℝ) / ((b ^ L : ℕ) : ℝ)) *
            e (-(((u * (α * h) : ℕ) : ℝ) / ((b ^ L : ℕ) : ℝ))) =
          e (γ * (sb b (u : ℤ) : ℝ) - ((u * ((α * h + ξ) % b ^ L) : ℕ) : ℝ) / ((b ^ L : ℕ) : ℝ)) := by
        rw [← e_add]
        set q_div := (α * h + ξ) / b ^ L
        set r_mod := (α * h + ξ) % b ^ L
        have hdm : b ^ L * q_div + r_mod = α * h + ξ := Nat.div_add_mod (α * h + ξ) (b ^ L)
        have harg : (γ * (sb b (u : ℤ) : ℝ) - ((u * ξ : ℕ) : ℝ) / ((b ^ L : ℕ) : ℝ)) +
              -(((u * (α * h) : ℕ) : ℝ) / ((b ^ L : ℕ) : ℝ)) =
            (γ * (sb b (u : ℤ) : ℝ) - ((u * r_mod : ℕ) : ℝ) / ((b ^ L : ℕ) : ℝ)) +
              ((-(u * q_div : ℤ) : ℤ) : ℝ) := by
          have hR : ((b ^ L : ℕ) : ℝ) * (q_div : ℝ) + (r_mod : ℝ) = (α : ℝ) * (h : ℝ) + (ξ : ℝ) := by
            exact_mod_cast hdm
          push_cast at hR ⊢; field_simp [hbLR.ne']; nlinarith
        rw [harg, e_add, e_int, mul_one]
      calc e (γ * ↑(sb b ↑u) - ↑(u * ξ) / ↑(b ^ L)) *
            ((starRingEnd ℂ) (fourierCoeff b γ L h) *
              (e (-(↑(c_shift * h) / ↑(b ^ L))) * e (-(↑(u * (α * h)) / ↑(b ^ L)))))
          = (starRingEnd ℂ) (fourierCoeff b γ L h) * e (-(↑(c_shift * h) / ↑(b ^ L))) *
              (e (γ * ↑(sb b ↑u) - ↑(u * ξ) / ↑(b ^ L)) * e (-(↑(u * (α * h)) / ↑(b ^ L)))) := by ring
        _ = _ := by rw [hcomb]
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [← Finset.mul_sum]
    have hfc : fourierCoeff b γ L ((α * h + ξ) % b ^ L) =
        ((b ^ L : ℂ)⁻¹) * ∑ u ∈ range (b ^ L),
          e (γ * (sb b (u : ℤ) : ℝ) - ((u * ((α * h + ξ) % b ^ L) : ℕ) : ℝ) / ((b ^ L : ℕ) : ℝ)) := by
      unfold fourierCoeff; push_cast; rfl
    rw [hfc]; ring
  rw [hmain]
  refine (norm_sum_le _ _).trans ?_
  unfold shiftedTwoChannelOverlap
  refine Finset.sum_le_sum fun h _ => ?_
  rw [norm_mul, norm_mul, Complex.norm_conj, norm_e, mul_one]

/-- **Corollary (`cyclic_two_channel_corr_scale_shift_all_bases`)**:
Universal `V`-independent scale-shift decay of the cyclic two-channel correlation for EVERY base
`b ≥ 2` (prime AND composite), EVERY `(b - 1) * γ ∉ ℤ`, EVERY `α ≥ 2` coprime to `b`,
and EVERY shift `c_shift : ℕ` and frequency twist `ξ : ℕ`! -/
theorem cyclic_two_channel_corr_scale_shift_all_bases (b : ℕ) (hb : 2 ≤ b) (γ : ℝ)
    (hγ : ∀ n : ℤ, ((b : ℝ) - 1) * γ ≠ (n : ℝ)) :
    ∃ C > (0 : ℝ), ∃ c > (0 : ℝ),
      ∀ α : ℕ, 2 ≤ α → Nat.Coprime α b →
        let V := max (maxDivPow b (α - 1)) (maxDivPow b (α + 1))
        ∀ L c_shift ξ : ℕ, V ≤ L →
          ‖((b ^ L : ℂ)⁻¹) * ∑ u ∈ range (b ^ L),
              e (γ * ((sb b (u : ℤ) : ℝ) - (sb b (((α * u + c_shift) % b ^ L : ℕ) : ℤ) : ℝ)) -
                ((u * ξ : ℕ) : ℝ) / ((b ^ L : ℕ) : ℝ))‖ ≤
            C * ((b ^ (L - V) : ℕ) : ℝ) ^ (-c) := by
  rcases shifted_two_channel_overlap_scale_shift_all_bases b hb γ hγ with ⟨C, hC, c, hc, hbd⟩
  exact ⟨C, hC, c, hc, fun α hα hcop L c_shift ξ hVL =>
    (norm_twisted_two_channel_corr_le_shifted_overlap b hb γ L α c_shift ξ).trans (hbd α hα hcop L ξ hVL)⟩


/-! ### Part IV: Residual R1-B — Mirror-Parallelogram Obstruction & Signed Higher-`q` Collapse -/

/-- Exact digit-sum complement identity: for all `b ≥ 2`, `L : ℕ`, and `u < b ^ L`,
`sb b (b ^ L - 1 - u) + sb b u = (b - 1) * L`. -/
lemma e_conj (t : ℝ) : starRingEnd ℂ (e t) = e (-t) := by
  have h := e_sub 0 t
  rw [zero_sub, e_zero, one_mul] at h
  exact h.symm

lemma sb_complement_add (b : ℕ) (hb : 2 ≤ b) :
    ∀ (L u : ℕ), u < b ^ L → sb b ((b ^ L - 1 - u : ℕ) : ℤ) + sb b (u : ℤ) = (b - 1) * L := by
  intro L
  induction L with
  | zero =>
    intro u hu
    have hu0 : u = 0 := by simp at hu; exact hu
    subst hu0; simp [sb]
  | succ L ih =>
    intro u hu
    have hbpos : 0 < b := by omega
    have hbLpos : 0 < b ^ L := pow_pos hbpos L
    set d := u % b
    set q := u / b
    have hd_lt : d < b := Nat.mod_lt u hbpos
    have hq_lt : q < b ^ L := by
      rw [pow_succ'] at hu
      exact Nat.div_lt_of_lt_mul hu
    have hu_eq : u = d + b * q := by
      have hdm := Nat.div_add_mod u b
      dsimp only [d, q]; omega
    have hcomp_eq : b ^ (L + 1) - 1 - u = (b - 1 - d) + b * (b ^ L - 1 - q) := by
      have h1 : b ^ (L + 1) = b * b ^ L := pow_succ' b L
      have h2 : 1 ≤ b ^ L := hbLpos
      have h3 : q + 1 ≤ b ^ L := hq_lt
      have h4 : d + 1 ≤ b := hd_lt
      zify [show 1 ≤ b ^ (L + 1) by omega, show u ≤ b ^ (L + 1) - 1 by omega,
            show d ≤ b - 1 by omega, show 1 ≤ b by omega,
            show q ≤ b ^ L - 1 by omega, h2]
      have huZ : (u : ℤ) = (d : ℤ) + (b : ℤ) * (q : ℤ) := by exact_mod_cast hu_eq
      have h1Z : ((b ^ (L + 1) : ℕ) : ℤ) = (b : ℤ) * ((b ^ L : ℕ) : ℤ) := by exact_mod_cast h1
      linarith
    have hsb_u : sb b (u : ℤ) = d + sb b (q : ℤ) := sb_div_mod b u hb
    have hsb_c : sb b ((b ^ (L + 1) - 1 - u : ℕ) : ℤ) =
        (b - 1 - d) + sb b ((b ^ L - 1 - q : ℕ) : ℤ) := by
      rw [sb_div_mod b (b ^ (L + 1) - 1 - u) hb, hcomp_eq,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : b - 1 - d < b),
          Nat.add_mul_div_left _ _ hbpos, Nat.div_eq_of_lt (by omega : b - 1 - d < b), zero_add]
    rw [hsb_c, hsb_u]
    have hih := ih q hq_lt
    have : (b - 1 - d) + sb b ((b ^ L - 1 - q : ℕ) : ℤ) + (d + sb b (q : ℤ)) =
        (b - 1) + (sb b ((b ^ L - 1 - q : ℕ) : ℤ) + sb b (q : ℤ)) := by omega
    rw [this, hih]; ring

/-- Helper: cyclic complement congruence. If `c < b ^ L`, `α ≤ b ^ L`, then for every `t : ℕ`,
`((b ^ L - 1 - c) + (b ^ L - α) * t) % b ^ L = b ^ L - 1 - (c + α * t) % b ^ L`. -/
lemma mod_complement_affine (b L c α t : ℕ) (hb : 2 ≤ b) (hc : c < b ^ L) (hα : α ≤ b ^ L) :
    ((b ^ L - 1 - c) + (b ^ L - α) * t) % b ^ L = b ^ L - 1 - (c + α * t) % b ^ L := by
  have hbL : 0 < b ^ L := pow_pos (by omega) L
  set M := b ^ L
  set u := (c + α * t) % M
  have hu_lt : u < M := Nat.mod_lt _ hbL
  set v := ((M - 1 - c) + (M - α) * t) % M
  have hv_lt : v < M := Nat.mod_lt _ hbL
  have hsum_mod : (u + v) % M = M - 1 := by
    have h1 : u + v ≡ (c + α * t) + ((M - 1 - c) + (M - α) * t) [MOD M] :=
      Nat.ModEq.add (Nat.mod_modEq _ _) (Nat.mod_modEq _ _)
    have h2 : (c + α * t) + ((M - 1 - c) + (M - α) * t) = (M - 1) + M * t := by
      zify [show 1 ≤ M by omega, show c ≤ M - 1 by omega, hα]
      ring
    rw [h2] at h1
    have h3 : ((M - 1) + M * t) % M = M - 1 := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    rw [Nat.ModEq] at h1; exact h1.trans h3
  have hsum_lt : u + v < 2 * M := by omega
  by_cases hlt : u + v < M
  · rw [Nat.mod_eq_of_lt hlt] at hsum_mod; omega
  · have hge : M ≤ u + v := by omega
    have hsub : (u + v) % M = u + v - M := by
      have hdiv : u + v = (u + v - M) + M * 1 := by omega
      conv_lhs => rw [hdiv]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    rw [hsub] at hsum_mod; omega

/-- Cyclic `q = 1` (two-vertex) Band-1 correlation with arbitrary affine vertices. -/
noncomputable def quadBand1Q1 (b : ℕ) (γ : ℝ) (L c₀ c₁ α₀ α₁ : ℕ) : ℂ :=
  ((b ^ L : ℕ) : ℂ)⁻¹ * ∑ t ∈ range (b ^ L),
    e (γ * ((sb b (((c₀ + α₀ * t) % b ^ L : ℕ) : ℤ) : ℝ) -
            (sb b (((c₁ + α₁ * t) % b ^ L : ℕ) : ℤ) : ℝ)))

/-- Cyclic `q = 2` (four-vertex cube) Band-1 correlation. -/
noncomputable def quadBand1Q2 (b : ℕ) (γ : ℝ) (L c₀ c₁ c₂ c₃ α₀ α₁ α₂ α₃ : ℕ) : ℂ :=
  ((b ^ L : ℕ) : ℂ)⁻¹ * ∑ t ∈ range (b ^ L),
    e (γ * ((sb b (((c₀ + α₀ * t) % b ^ L : ℕ) : ℤ) : ℝ) -
            (sb b (((c₁ + α₁ * t) % b ^ L : ℕ) : ℤ) : ℝ) -
            (sb b (((c₂ + α₂ * t) % b ^ L : ℕ) : ℤ) : ℝ) +
            (sb b (((c₃ + α₃ * t) % b ^ L : ℕ) : ℤ) : ℝ)))

/-- **Mirror-Parallelogram Obstruction (R1-B Falsification)**:
For EVERY base `b ≥ 2`, EVERY `γ : ℝ`, EVERY `L ≥ 1`, and EVERY `c₀, c₁ < b ^ L`, `α₀, α₁ ≤ b ^ L`,
the mirror-parallelogram configuration `(c₂, c₃) = (b^L - 1 - c₁, b^L - 1 - c₀)`,
`(α₂, α₃) = (b^L - α₁, b^L - α₀)` gives `quadBand1Q2 = 1` identically!
Hence pointwise-in-`(c, α)` decay of `M_L^{(q)}` is FALSE for all `q ≥ 2`. -/
theorem quad_band1_mirror_obstruction (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (L : ℕ)
    (c₀ c₁ α₀ α₁ : ℕ) (hc₀ : c₀ < b ^ L) (hc₁ : c₁ < b ^ L)
    (hα₀ : α₀ ≤ b ^ L) (hα₁ : α₁ ≤ b ^ L) :
    quadBand1Q2 b γ L c₀ c₁ (b ^ L - 1 - c₁) (b ^ L - 1 - c₀)
      α₀ α₁ (b ^ L - α₁) (b ^ L - α₀) = 1 := by
  unfold quadBand1Q2
  have hbL : 0 < b ^ L := pow_pos (by omega) L
  have hbLC : ((b ^ L : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hbL.ne'
  have hterm : ∀ t ∈ range (b ^ L),
      e (γ * ((sb b (((c₀ + α₀ * t) % b ^ L : ℕ) : ℤ) : ℝ) -
              (sb b (((c₁ + α₁ * t) % b ^ L : ℕ) : ℤ) : ℝ) -
              (sb b ((((b ^ L - 1 - c₁) + (b ^ L - α₁) * t) % b ^ L : ℕ) : ℤ) : ℝ) +
              (sb b ((((b ^ L - 1 - c₀) + (b ^ L - α₀) * t) % b ^ L : ℕ) : ℤ) : ℝ))) = 1 := by
    intro t _
    rw [mod_complement_affine b L c₁ α₁ t hb hc₁ hα₁,
        mod_complement_affine b L c₀ α₀ t hb hc₀ hα₀]
    have h0 := sb_complement_add b hb L ((c₀ + α₀ * t) % b ^ L) (Nat.mod_lt _ hbL)
    have h1 := sb_complement_add b hb L ((c₁ + α₁ * t) % b ^ L) (Nat.mod_lt _ hbL)
    have h0R : (sb b ((b ^ L - 1 - (c₀ + α₀ * t) % b ^ L : ℕ) : ℤ) : ℝ) +
        (sb b (((c₀ + α₀ * t) % b ^ L : ℕ) : ℤ) : ℝ) = ((b - 1 : ℕ) : ℝ) * (L : ℝ) := by
      exact_mod_cast h0
    have h1R : (sb b ((b ^ L - 1 - (c₁ + α₁ * t) % b ^ L : ℕ) : ℤ) : ℝ) +
        (sb b (((c₁ + α₁ * t) % b ^ L : ℕ) : ℤ) : ℝ) = ((b - 1 : ℕ) : ℝ) * (L : ℝ) := by
      exact_mod_cast h1
    have hdiff : (sb b (((c₀ + α₀ * t) % b ^ L : ℕ) : ℤ) : ℝ) -
        (sb b (((c₁ + α₁ * t) % b ^ L : ℕ) : ℤ) : ℝ) -
        (sb b ((b ^ L - 1 - (c₁ + α₁ * t) % b ^ L : ℕ) : ℤ) : ℝ) +
        (sb b ((b ^ L - 1 - (c₀ + α₀ * t) % b ^ L : ℕ) : ℤ) : ℝ) = 0 := by linarith
    have hzero : γ * ((sb b (((c₀ + α₀ * t) % b ^ L : ℕ) : ℤ) : ℝ) -
        (sb b (((c₁ + α₁ * t) % b ^ L : ℕ) : ℤ) : ℝ) -
        (sb b ((b ^ L - 1 - (c₁ + α₁ * t) % b ^ L : ℕ) : ℤ) : ℝ) +
        (sb b ((b ^ L - 1 - (c₀ + α₀ * t) % b ^ L : ℕ) : ℤ) : ℝ)) = 0 := by
      rw [hdiff, mul_zero]
    rw [hzero, e_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      inv_mul_cancel₀ hbLC]

/-- **General-`q` `h_q`-Shift Exact Factorization (ONE MORE STEP)**:
For ANY two periodic face-functions `F₀, F₁ : ℕ → ℂ` on `ℤ / M ℤ` (representing the top and
bottom `(q-1)`-faces of a `q`-cube for ANY `q ≥ 2`), averaging over a shift `r ∈ [0, M)` of
the bottom face factorizes identically into the product of the two `(q-1)`-face averages. -/
theorem quad_band1_general_q_hq_shift_factorization (M : ℕ) (hM : 0 < M) (F₀ F₁ : ℕ → ℂ) :
    ((M : ℂ)⁻¹ * ∑ r ∈ range M, ((M : ℂ)⁻¹ * ∑ t ∈ range M, F₀ t * (starRingEnd ℂ) (F₁ ((t + r) % M)))) =
      ((M : ℂ)⁻¹ * ∑ t ∈ range M, F₀ t) * (starRingEnd ℂ) ((M : ℂ)⁻¹ * ∑ u ∈ range M, F₁ u) := by
  have hinner : ∀ t ∈ range M,
      ∑ r ∈ range M, (starRingEnd ℂ) (F₁ ((t + r) % M)) = ∑ u ∈ range M, (starRingEnd ℂ) (F₁ u) := by
    intro t _
    refine Finset.sum_bij (fun r _ => (t + r) % M) (fun r _ => mem_range.2 (Nat.mod_lt _ hM))
      (fun r₁ hr₁ r₂ hr₂ h => by
        have h1 := mem_range.1 hr₁; have h2 := mem_range.1 hr₂
        have hm : r₁ ≡ r₂ [MOD M] := Nat.ModEq.add_left_cancel' t h
        rw [Nat.ModEq, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hm; exact hm)
      (fun u hu => by
        have hu_lt := mem_range.1 hu
        refine ⟨(u + M - t % M) % M, mem_range.2 (Nat.mod_lt _ hM), ?_⟩
        have ht_lt : t % M < M := Nat.mod_lt t hM
        have h1 : t + (u + M - t % M) % M ≡ t % M + (u + M - t % M) [MOD M] :=
          Nat.ModEq.add (Nat.mod_modEq t M).symm (Nat.mod_modEq _ M)
        have h2 : t % M + (u + M - t % M) = u + M := by omega
        rw [h2] at h1
        have h3 : (u + M) % M = u := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hu_lt]
        rw [Nat.ModEq] at h1; exact h1.trans h3)
      (fun _ _ => rfl)
  calc (M : ℂ)⁻¹ * ∑ r ∈ range M, ((M : ℂ)⁻¹ * ∑ t ∈ range M, F₀ t * (starRingEnd ℂ) (F₁ ((t + r) % M)))
      = (M : ℂ)⁻¹ * ((M : ℂ)⁻¹ * ∑ r ∈ range M, ∑ t ∈ range M, F₀ t * (starRingEnd ℂ) (F₁ ((t + r) % M))) := by
        rw [← Finset.mul_sum]
    _ = (M : ℂ)⁻¹ * ((M : ℂ)⁻¹ * ∑ t ∈ range M, ∑ r ∈ range M, F₀ t * (starRingEnd ℂ) (F₁ ((t + r) % M))) := by
        rw [Finset.sum_comm]
    _ = (M : ℂ)⁻¹ * ((M : ℂ)⁻¹ * ∑ t ∈ range M, F₀ t * ∑ r ∈ range M, (starRingEnd ℂ) (F₁ ((t + r) % M))) := by
        congr 2; exact Finset.sum_congr rfl fun t _ => (Finset.mul_sum _ _ _).symm
    _ = (M : ℂ)⁻¹ * ((M : ℂ)⁻¹ * ∑ t ∈ range M, F₀ t * ∑ u ∈ range M, (starRingEnd ℂ) (F₁ u)) := by
        congr 2; exact Finset.sum_congr rfl fun t ht => by rw [hinner t ht]
    _ = ((M : ℂ)⁻¹ * ∑ t ∈ range M, F₀ t) * ((M : ℂ)⁻¹ * ∑ u ∈ range M, (starRingEnd ℂ) (F₁ u)) := by
        rw [← Finset.sum_mul]; ring
    _ = ((M : ℂ)⁻¹ * ∑ t ∈ range M, F₀ t) * (starRingEnd ℂ) ((M : ℂ)⁻¹ * ∑ u ∈ range M, F₁ u) := by
        congr 1; simp only [map_mul, map_inv₀, map_natCast, map_sum]

/-- **Exact `q = 2` `h₂`-Shift Factorization**:
Averaging `quadBand1Q2` over a cyclic shift `r₂ ∈ [0, b^L)` of the bottom face `(c₂, c₃)` along
`(α₂, α₃)` factorizes identically into `quadBand1Q1(top face) * conj(quadBand1Q1(bottom face))`. -/
theorem quad_band1_q2_shift_factorization (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (L : ℕ)
    (c₀ c₁ c₂ c₃ α₀ α₁ α₂ α₃ : ℕ) :
    ((b ^ L : ℕ) : ℂ)⁻¹ * ∑ r₂ ∈ range (b ^ L),
        quadBand1Q2 b γ L c₀ c₁ (c₂ + α₂ * r₂) (c₃ + α₃ * r₂) α₀ α₁ α₂ α₃ =
      quadBand1Q1 b γ L c₀ c₁ α₀ α₁ * (starRingEnd ℂ) (quadBand1Q1 b γ L c₂ c₃ α₂ α₃) := by
  have hbL : 0 < b ^ L := pow_pos (by omega) L
  let F₀ : ℕ → ℂ := fun t => e (γ * ((sb b (((c₀ + α₀ * t) % b ^ L : ℕ) : ℤ) : ℝ) -
      (sb b (((c₁ + α₁ * t) % b ^ L : ℕ) : ℤ) : ℝ)))
  let F₁ : ℕ → ℂ := fun t => e (γ * ((sb b (((c₂ + α₂ * t) % b ^ L : ℕ) : ℤ) : ℝ) -
      (sb b (((c₃ + α₃ * t) % b ^ L : ℕ) : ℤ) : ℝ)))
  have hgen := quad_band1_general_q_hq_shift_factorization (b ^ L) hbL F₀ F₁
  have hlhs : ∀ r₂ ∈ range (b ^ L),
      quadBand1Q2 b γ L c₀ c₁ (c₂ + α₂ * r₂) (c₃ + α₃ * r₂) α₀ α₁ α₂ α₃ =
        ((b ^ L : ℕ) : ℂ)⁻¹ * ∑ t ∈ range (b ^ L), F₀ t * (starRingEnd ℂ) (F₁ ((t + r₂) % b ^ L)) := by
    intro r₂ _
    unfold quadBand1Q2
    congr 1; refine Finset.sum_congr rfl fun t _ => ?_
    dsimp only [F₀, F₁]
    rw [e_conj, ← e_add]
    have hm2 : (c₂ + α₂ * ((t + r₂) % b ^ L)) % b ^ L = (c₂ + α₂ * r₂ + α₂ * t) % b ^ L := by
      have h1 : c₂ + α₂ * ((t + r₂) % b ^ L) ≡ c₂ + α₂ * (t + r₂) [MOD b ^ L] :=
        Nat.ModEq.add_left c₂ (Nat.ModEq.mul_left α₂ (Nat.mod_modEq (t + r₂) (b ^ L)))
      have h2 : c₂ + α₂ * (t + r₂) = c₂ + α₂ * r₂ + α₂ * t := by ring
      rw [h2] at h1; exact h1
    have hm3 : (c₃ + α₃ * ((t + r₂) % b ^ L)) % b ^ L = (c₃ + α₃ * r₂ + α₃ * t) % b ^ L := by
      have h1 : c₃ + α₃ * ((t + r₂) % b ^ L) ≡ c₃ + α₃ * (t + r₂) [MOD b ^ L] :=
        Nat.ModEq.add_left c₃ (Nat.ModEq.mul_left α₃ (Nat.mod_modEq (t + r₂) (b ^ L)))
      have h2 : c₃ + α₃ * (t + r₂) = c₃ + α₃ * r₂ + α₃ * t := by ring
      rw [h2] at h1; exact h1
    rw [hm2, hm3]; congr 1; ring
  calc ((b ^ L : ℕ) : ℂ)⁻¹ * ∑ r₂ ∈ range (b ^ L),
          quadBand1Q2 b γ L c₀ c₁ (c₂ + α₂ * r₂) (c₃ + α₃ * r₂) α₀ α₁ α₂ α₃
      = ((b ^ L : ℕ) : ℂ)⁻¹ * ∑ r₂ ∈ range (b ^ L),
          (((b ^ L : ℕ) : ℂ)⁻¹ * ∑ t ∈ range (b ^ L), F₀ t * (starRingEnd ℂ) (F₁ ((t + r₂) % b ^ L))) := by
        congr 1; exact Finset.sum_congr rfl hlhs
    _ = (((b ^ L : ℕ) : ℂ)⁻¹ * ∑ t ∈ range (b ^ L), F₀ t) *
          (starRingEnd ℂ) (((b ^ L : ℕ) : ℂ)⁻¹ * ∑ u ∈ range (b ^ L), F₁ u) := hgen
    _ = quadBand1Q1 b γ L c₀ c₁ α₀ α₁ * (starRingEnd ℂ) (quadBand1Q1 b γ L c₂ c₃ α₂ α₃) := rfl

/-- Trivial norm bound `‖quadBand1Q1‖ ≤ 1`. -/
lemma norm_quadBand1Q1_le_one (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (L c₀ c₁ α₀ α₁ : ℕ) :
    ‖quadBand1Q1 b γ L c₀ c₁ α₀ α₁‖ ≤ 1 := by
  unfold quadBand1Q1
  have hbL : (0 : ℝ) < ((b ^ L : ℕ) : ℝ) := by positivity
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  calc ((b ^ L : ℕ) : ℝ)⁻¹ * ‖∑ t ∈ range (b ^ L),
          e (γ * ((sb b (((c₀ + α₀ * t) % b ^ L : ℕ) : ℤ) : ℝ) -
                  (sb b (((c₁ + α₁ * t) % b ^ L : ℕ) : ℤ) : ℝ)))‖
      ≤ ((b ^ L : ℕ) : ℝ)⁻¹ * ∑ t ∈ range (b ^ L),
          ‖e (γ * ((sb b (((c₀ + α₀ * t) % b ^ L : ℕ) : ℤ) : ℝ) -
                   (sb b (((c₁ + α₁ * t) % b ^ L : ℕ) : ℤ) : ℝ)))‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ = ((b ^ L : ℕ) : ℝ)⁻¹ * ((b ^ L : ℕ) : ℝ) := by
        congr 1; simp only [norm_e, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    _ = 1 := inv_mul_cancel₀ hbL.ne'

/-- **All-Base `q = 2` `h₂`-Shift Exponential Decay**:
For EVERY base `b ≥ 2` and `(b - 1) * γ ∉ ℤ`, when `α₀ = 1` and `α₁ ≥ 2` with `gcd(α₁, b) = 1`,
the `h₂`-shift average of `quadBand1Q2` decays exponentially in `L - V(α₁)`! -/
theorem quad_band1_q2_shift_decay_all_bases (b : ℕ) (hb : 2 ≤ b) (γ : ℝ)
    (hγ : ∀ n : ℤ, ((b : ℝ) - 1) * γ ≠ (n : ℝ)) :
    ∃ C > (0 : ℝ), ∃ c > (0 : ℝ),
      ∀ (α₁ : ℕ), 2 ≤ α₁ → Nat.Coprime α₁ b →
        let V := max (maxDivPow b (α₁ - 1)) (maxDivPow b (α₁ + 1))
        ∀ (L c₁ c₂ c₃ α₂ α₃ : ℕ), V ≤ L →
          ‖((b ^ L : ℕ) : ℂ)⁻¹ * ∑ r₂ ∈ range (b ^ L),
              quadBand1Q2 b γ L 0 c₁ (c₂ + α₂ * r₂) (c₃ + α₃ * r₂) 1 α₁ α₂ α₃‖ ≤
            C * ((b ^ (L - V) : ℕ) : ℝ) ^ (-c) := by
  rcases cyclic_two_channel_corr_scale_shift_all_bases b hb γ hγ with ⟨C, hC, c, hc, hbd⟩
  refine ⟨C, hC, c, hc, fun α₁ hα₁ hcop => ?_⟩
  intro V L c₁ c₂ c₃ α₂ α₃ hVL
  rw [quad_band1_q2_shift_factorization b hb γ L 0 c₁ c₂ c₃ 1 α₁ α₂ α₃, norm_mul, starRingEnd_apply, norm_star]
  have h1 : ‖quadBand1Q1 b γ L 0 c₁ 1 α₁‖ ≤ C * ((b ^ (L - V) : ℕ) : ℝ) ^ (-c) := by
    have hsp := hbd α₁ hα₁ hcop L c₁ 0 hVL
    have heq : quadBand1Q1 b γ L 0 c₁ 1 α₁ =
        ((b ^ L : ℂ)⁻¹) * ∑ u ∈ range (b ^ L),
          e (γ * ((sb b (u : ℤ) : ℝ) - (sb b (((α₁ * u + c₁) % b ^ L : ℕ) : ℤ) : ℝ)) -
            ((u * 0 : ℕ) : ℝ) / ((b ^ L : ℕ) : ℝ)) := by
      unfold quadBand1Q1
      have hcast : ((b ^ L : ℕ) : ℂ) = (b : ℂ) ^ L := by push_cast; rfl
      rw [hcast]; congr 1; refine Finset.sum_congr rfl fun u hu => ?_
      have hu_lt := mem_range.1 hu
      rw [zero_add, one_mul, Nat.mod_eq_of_lt hu_lt, mul_zero, Nat.cast_zero, zero_div, sub_zero, add_comm c₁]
    rw [heq]; exact hsp
  have h2 := norm_quadBand1Q1_le_one b hb γ L c₂ c₃ α₂ α₃
  calc ‖quadBand1Q1 b γ L 0 c₁ 1 α₁‖ * ‖quadBand1Q1 b γ L c₂ c₃ α₂ α₃‖
      ≤ (C * ((b ^ (L - V) : ℕ) : ℝ) ^ (-c)) * 1 :=
        mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    _ = C * ((b ^ (L - V) : ℕ) : ℝ) ^ (-c) := mul_one _

/-- Discrete Fourier transform on `ℤ / M ℤ`: `dft M A ξ = M⁻¹ ∑_{t < M} A(t) e(-t ξ / M)`. -/
noncomputable def dft (M : ℕ) (A : ℕ → ℂ) (ξ : ℕ) : ℂ :=
  (M : ℂ)⁻¹ * ∑ t ∈ range M, A t * e (-(((t * ξ : ℕ) : ℝ) / (M : ℝ)))

/-- Discrete Fourier orthogonality: `M⁻¹ ∑_{t < M} e(t * a / M) * e(-t * b / M) = if a = b then 1 else 0`
for `a, b < M`. -/
lemma dft_orthog (M : ℕ) (hM : 0 < M) (a b : ℕ) (ha : a < M) (hb : b < M) :
    (M : ℂ)⁻¹ * ∑ t ∈ range M, e (((t * a : ℕ) : ℝ) / (M : ℝ)) * e (-(((t * b : ℕ) : ℝ) / (M : ℝ))) =
      if a = b then 1 else 0 := by
  have hMC : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have hMR : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  by_cases hab : a = b
  · subst hab; rw [if_pos rfl]
    have h1 : ∀ t ∈ range M,
        e (((t * a : ℕ) : ℝ) / (M : ℝ)) * e (-(((t * a : ℕ) : ℝ) / (M : ℝ))) = 1 := by
      intro t _; rw [← e_add, add_neg_cancel, e_zero]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
        inv_mul_cancel₀ hMC]
  · rw [if_neg hab]
    have hgeom : ∑ t ∈ range M, e (((t * a : ℕ) : ℝ) / (M : ℝ)) * e (-(((t * b : ℕ) : ℝ) / (M : ℝ))) = 0 := by
      set ω : ℂ := e (((a : ℝ) - (b : ℝ)) / (M : ℝ))
      have hterm : ∀ t ∈ range M,
          e (((t * a : ℕ) : ℝ) / (M : ℝ)) * e (-(((t * b : ℕ) : ℝ) / (M : ℝ))) = ω ^ t := by
        intro t _
        rw [← e_add, e_pow_nat]
        congr 1; push_cast; field_simp [hMR]; ring
      rw [Finset.sum_congr rfl hterm]
      have hω_ne : ω ≠ 1 := by
        intro h1
        rcases (e_eq_one_iff _).1 h1 with ⟨n, hn⟩
        have hmul : ((a : ℤ) - (b : ℤ)) = (M : ℤ) * n := by
          exact_mod_cast (by field_simp [hMR] at hn; linarith :
            (a : ℝ) - (b : ℝ) = (M : ℝ) * (n : ℝ))
        have hn0 : n ≠ 0 := by intro h0; rw [h0, mul_zero] at hmul; omega
        have habs : (M : ℤ) ≤ |(a : ℤ) - (b : ℤ)| := by
          rw [hmul, abs_mul, abs_of_nonneg (by positivity)]; nlinarith [Int.one_le_abs hn0]
        have hlt : |(a : ℤ) - (b : ℤ)| < (M : ℤ) := by rw [abs_lt]; constructor <;> omega
        omega
      have hωM : ω ^ M = 1 := by
        rw [e_pow_nat]
        have harg : (M : ℝ) * (((a : ℝ) - (b : ℝ)) / (M : ℝ)) = (((a : ℤ) - (b : ℤ) : ℤ) : ℝ) := by
          push_cast; field_simp [hMR]
        rw [harg]; exact e_int _
      have hsum := geom_sum_mul ω M
      rw [hωM, sub_self] at hsum
      exact (mul_eq_zero.1 hsum).resolve_right (sub_ne_zero.2 hω_ne)
    rw [hgeom, mul_zero]

/-- Parseval identity on `ℤ / M ℤ`: `∑_{ξ < M} ‖dft M A ξ‖ ^ 2 = M⁻¹ ∑_{t < M} ‖A t‖ ^ 2`. -/
lemma dft_parseval (M : ℕ) (hM : 0 < M) (A : ℕ → ℂ) :
    ∑ ξ ∈ range M, ‖dft M A ξ‖ ^ 2 = (M : ℝ)⁻¹ * ∑ t ∈ range M, ‖A t‖ ^ 2 := by
  have hMC : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have hC : ((∑ ξ ∈ range M, ‖dft M A ξ‖ ^ 2 : ℝ) : ℂ) =
      (((M : ℝ)⁻¹ * ∑ t ∈ range M, ‖A t‖ ^ 2 : ℝ) : ℂ) := by
    have hnormsq : ∀ z : ℂ, (‖z‖ : ℂ) ^ 2 = z * (starRingEnd ℂ) z := by
      intro z; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
    push_cast
    simp_rw [hnormsq]
    unfold dft
    have hexp : ∀ ξ ∈ range M,
        ((M : ℂ)⁻¹ * ∑ t ∈ range M, A t * e (-(((t * ξ : ℕ) : ℝ) / (M : ℝ)))) *
          (starRingEnd ℂ) ((M : ℂ)⁻¹ * ∑ s ∈ range M, A s * e (-(((s * ξ : ℕ) : ℝ) / (M : ℝ)))) =
        (M : ℂ)⁻¹ * (M : ℂ)⁻¹ * ∑ t ∈ range M, ∑ s ∈ range M,
          A t * (starRingEnd ℂ) (A s) *
            (e (((s * ξ : ℕ) : ℝ) / (M : ℝ)) * e (-(((t * ξ : ℕ) : ℝ) / (M : ℝ)))) := by
      intro ξ _
      simp only [map_mul, map_inv₀, map_natCast, map_sum, e_conj, neg_neg]
      rw [show (M : ℂ)⁻¹ * (∑ t ∈ range M, A t * e (-(((t * ξ : ℕ) : ℝ) / (M : ℝ)))) *
            ((M : ℂ)⁻¹ * ∑ s ∈ range M, (starRingEnd ℂ) (A s) * e (((s * ξ : ℕ) : ℝ) / (M : ℝ))) =
          (M : ℂ)⁻¹ * (M : ℂ)⁻¹ *
            ((∑ t ∈ range M, A t * e (-(((t * ξ : ℕ) : ℝ) / (M : ℝ)))) *
             (∑ s ∈ range M, (starRingEnd ℂ) (A s) * e (((s * ξ : ℕ) : ℝ) / (M : ℝ)))) by ring]
      congr 1; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by ring
    rw [Finset.sum_congr rfl hexp, ← Finset.mul_sum, Finset.sum_comm]
    have hswap : ∑ t ∈ range M, ∑ ξ ∈ range M, ∑ s ∈ range M,
          A t * (starRingEnd ℂ) (A s) *
            (e (((s * ξ : ℕ) : ℝ) / (M : ℝ)) * e (-(((t * ξ : ℕ) : ℝ) / (M : ℝ)))) =
        ∑ t ∈ range M, ∑ s ∈ range M, A t * (starRingEnd ℂ) (A s) *
          ∑ ξ ∈ range M, e (((ξ * s : ℕ) : ℝ) / (M : ℝ)) * e (-(((ξ * t : ℕ) : ℝ) / (M : ℝ))) := by
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ξ _ => by
        rw [mul_comm s ξ, mul_comm t ξ]
    rw [hswap]
    have hcol : ∀ t ∈ range M,
        (M : ℂ)⁻¹ * ∑ s ∈ range M, A t * (starRingEnd ℂ) (A s) *
          ∑ ξ ∈ range M, e (((ξ * s : ℕ) : ℝ) / (M : ℝ)) * e (-(((ξ * t : ℕ) : ℝ) / (M : ℝ))) =
        A t * (starRingEnd ℂ) (A t) := by
      intro t ht
      rw [Finset.mul_sum]
      have hterm : ∀ s ∈ range M,
          (M : ℂ)⁻¹ * (A t * (starRingEnd ℂ) (A s) *
            ∑ ξ ∈ range M, e (((ξ * s : ℕ) : ℝ) / (M : ℝ)) * e (-(((ξ * t : ℕ) : ℝ) / (M : ℝ)))) =
          if s = t then A t * (starRingEnd ℂ) (A t) else 0 := by
        intro s hs
        rw [show (M : ℂ)⁻¹ * (A t * (starRingEnd ℂ) (A s) *
              ∑ ξ ∈ range M, e (((ξ * s : ℕ) : ℝ) / (M : ℝ)) * e (-(((ξ * t : ℕ) : ℝ) / (M : ℝ)))) =
            A t * (starRingEnd ℂ) (A s) *
              ((M : ℂ)⁻¹ * ∑ ξ ∈ range M, e (((ξ * s : ℕ) : ℝ) / (M : ℝ)) * e (-(((ξ * t : ℕ) : ℝ) / (M : ℝ)))) by ring]
        rw [dft_orthog M hM s t (mem_range.1 hs) (mem_range.1 ht)]
        split_ifs with hst
        · subst hst; ring
        · ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (range M) t, if_pos ht]
    rw [mul_assoc, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl hcol
  exact_mod_cast hC

/-- Discrete Fourier inversion for any function `A : ℕ → ℂ` on `range M`. -/
lemma dft_inversion (M : ℕ) (hM : 0 < M) (A : ℕ → ℂ) (u : ℕ) (hu : u < M) :
    A u = ∑ ξ ∈ range M, dft M A ξ * e (((u * ξ : ℕ) : ℝ) / (M : ℝ)) := by
  unfold dft
  have h1 : ∑ ξ ∈ range M, ((M : ℂ)⁻¹ * ∑ t ∈ range M, A t * e (-(((t * ξ : ℕ) : ℝ) / (M : ℝ)))) *
        e (((u * ξ : ℕ) : ℝ) / (M : ℝ)) =
      ∑ t ∈ range M, A t * ((M : ℂ)⁻¹ * ∑ ξ ∈ range M,
        e (((ξ * u : ℕ) : ℝ) / (M : ℝ)) * e (-(((ξ * t : ℕ) : ℝ) / (M : ℝ)))) := by
    have hre : ∀ ξ ∈ range M,
        ((M : ℂ)⁻¹ * ∑ t ∈ range M, A t * e (-(((t * ξ : ℕ) : ℝ) / (M : ℝ)))) *
          e (((u * ξ : ℕ) : ℝ) / (M : ℝ)) =
        ∑ t ∈ range M, A t * ((M : ℂ)⁻¹ *
          (e (((ξ * u : ℕ) : ℝ) / (M : ℝ)) * e (-(((ξ * t : ℕ) : ℝ) / (M : ℝ))))) := by
      intro ξ _; rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun t _ => by rw [mul_comm u ξ, mul_comm t ξ]; ring
    rw [Finset.sum_congr rfl hre, Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum]
  rw [h1]
  have hterm : ∀ t ∈ range M,
      A t * ((M : ℂ)⁻¹ * ∑ ξ ∈ range M,
        e (((ξ * u : ℕ) : ℝ) / (M : ℝ)) * e (-(((ξ * t : ℕ) : ℝ) / (M : ℝ)))) =
      if t = u then A u else 0 := by
    intro t ht
    rw [dft_orthog M hM u t hu (mem_range.1 ht)]
    by_cases htu : t = u
    · subst htu; simp
    · have hut : u ≠ t := Ne.symm htu
      simp [htu, hut]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (range M) u, if_pos (mem_range.2 hu)]

/-- **Exact `q = 3` `(h₂, h₃)`-Shift Parseval Identity**:
For ANY four functions `A₀₀, A₀₁, A₁₀, A₁₁ : ℕ → ℂ` on `ℤ / M ℤ`,
`M⁻³ ∑_{r₂, r₃, t < M} A₀₀(t) conj(A₀₁((t+r₂)%M)) conj(A₁₀((t+r₃)%M)) A₁₁((t+r₂+r₃)%M)`
equals `∑_{ξ < M} dft(A₀₀)(ξ) conj(dft(A₀₁)(ξ)) conj(dft(A₁₀)(ξ)) dft(A₁₁)(ξ)`! -/
theorem quad_band1_q3_parseval_identity (M : ℕ) (hM : 0 < M)
    (A₀₀ A₀₁ A₁₀ A₁₁ : ℕ → ℂ) :
    ((M : ℂ)⁻¹ * ∑ r₂ ∈ range M, (M : ℂ)⁻¹ * ∑ r₃ ∈ range M, (M : ℂ)⁻¹ * ∑ t ∈ range M,
        A₀₀ t * (starRingEnd ℂ) (A₀₁ ((t + r₂) % M)) *
        (starRingEnd ℂ) (A₁₀ ((t + r₃) % M)) * A₁₁ ((t + r₂ + r₃) % M)) =
      ∑ ξ ∈ range M, dft M A₀₀ ξ * (starRingEnd ℂ) (dft M A₀₁ ξ) *
        (starRingEnd ℂ) (dft M A₁₀ ξ) * dft M A₁₁ ξ := by
  have hMR : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have hstep1 : ∀ r₂ ∈ range M, ∀ r₃ ∈ range M, ∀ t ∈ range M,
      A₀₀ t * (starRingEnd ℂ) (A₀₁ ((t + r₂) % M)) *
      (starRingEnd ℂ) (A₁₀ ((t + r₃) % M)) * A₁₁ ((t + r₂ + r₃) % M) =
      ∑ ξ ∈ range M, dft M A₁₁ ξ *
        (A₀₀ t * e (-(((t * ξ : ℕ) : ℝ) / (M : ℝ)))) *
        ((starRingEnd ℂ) (A₀₁ ((t + r₂) % M)) * e ((((t + r₂) % M * ξ : ℕ) : ℝ) / (M : ℝ))) *
        ((starRingEnd ℂ) (A₁₀ ((t + r₃) % M)) * e ((((t + r₃) % M * ξ : ℕ) : ℝ) / (M : ℝ))) := by
    intro r₂ _ r₃ _ t _
    rw [dft_inversion M hM A₁₁ ((t + r₂ + r₃) % M) (Nat.mod_lt _ hM), Finset.mul_sum]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    have he_eq : e ((((t + r₂ + r₃) % M * ξ : ℕ) : ℝ) / (M : ℝ)) =
        e (-(((t * ξ : ℕ) : ℝ) / (M : ℝ))) *
        e ((((t + r₂) % M * ξ : ℕ) : ℝ) / (M : ℝ)) *
        e ((((t + r₃) % M * ξ : ℕ) : ℝ) / (M : ℝ)) := by
      rw [← e_add, ← e_add]
      have hcong : (t + r₂ + r₃) % M + t ≡ (t + r₂) % M + (t + r₃) % M [MOD M] := by
        have h1 : (t + r₂ + r₃) % M + t ≡ (t + r₂ + r₃) + t [MOD M] :=
          Nat.ModEq.add_right t (Nat.mod_modEq _ M)
        have h2 : (t + r₂) % M + (t + r₃) % M ≡ (t + r₂) + (t + r₃) [MOD M] :=
          Nat.ModEq.add (Nat.mod_modEq _ M) (Nat.mod_modEq _ M)
        have h3 : (t + r₂ + r₃) + t = (t + r₂) + (t + r₃) := by ring
        rw [h3] at h1; exact h1.trans h2.symm
      have hdvd : (M : ℤ) ∣ (((t + r₂ + r₃) % M : ℕ) : ℤ) + (t : ℤ) -
          ((((t + r₂) % M : ℕ) : ℤ) + (((t + r₃) % M : ℕ) : ℤ)) :=
        Int.ModEq.dvd (Int.natCast_modEq_iff.2 hcong.symm)
      rcases hdvd with ⟨k, hk⟩
      have harg : ((((t + r₂ + r₃) % M * ξ : ℕ) : ℝ) / (M : ℝ)) =
          (-(((t * ξ : ℕ) : ℝ) / (M : ℝ)) +
            ((((t + r₂) % M * ξ : ℕ) : ℝ) / (M : ℝ)) +
            ((((t + r₃) % M * ξ : ℕ) : ℝ) / (M : ℝ))) + ((k * (ξ : ℤ) : ℤ) : ℝ) := by
        have hkR : ((((t + r₂ + r₃) % M : ℕ) : ℝ) + (t : ℝ)) -
            ((((t + r₂) % M : ℕ) : ℝ) + (((t + r₃) % M : ℕ) : ℝ)) = (M : ℝ) * (k : ℝ) := by
          exact_mod_cast hk
        push_cast; field_simp [hMR]; nlinarith
      rw [harg, e_add, e_int, mul_one]
    rw [he_eq]; ring
  have hshift_dft : ∀ (A : ℕ → ℂ) (t ξ : ℕ),
      (M : ℂ)⁻¹ * ∑ r ∈ range M,
        (starRingEnd ℂ) (A ((t + r) % M)) * e ((((t + r) % M * ξ : ℕ) : ℝ) / (M : ℝ)) =
      (starRingEnd ℂ) (dft M A ξ) := by
    intro A t ξ
    have hbij : ∑ r ∈ range M,
        (starRingEnd ℂ) (A ((t + r) % M)) * e ((((t + r) % M * ξ : ℕ) : ℝ) / (M : ℝ)) =
        ∑ u ∈ range M, (starRingEnd ℂ) (A u) * e (((u * ξ : ℕ) : ℝ) / (M : ℝ)) := by
      refine Finset.sum_bij (fun r _ => (t + r) % M) (fun r _ => mem_range.2 (Nat.mod_lt _ hM))
        (fun r₁ hr₁ r₂ hr₂ h => by
          have h1 := mem_range.1 hr₁; have h2 := mem_range.1 hr₂
          have hm : r₁ ≡ r₂ [MOD M] := Nat.ModEq.add_left_cancel' t h
          rw [Nat.ModEq, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hm; exact hm)
        (fun u hu => by
          have hu_lt := mem_range.1 hu
          refine ⟨(u + M - t % M) % M, mem_range.2 (Nat.mod_lt _ hM), ?_⟩
          have ht_lt : t % M < M := Nat.mod_lt t hM
          have h1 : t + (u + M - t % M) % M ≡ t % M + (u + M - t % M) [MOD M] :=
            Nat.ModEq.add (Nat.mod_modEq t M).symm (Nat.mod_modEq _ M)
          have h2 : t % M + (u + M - t % M) = u + M := by omega
          rw [h2] at h1
          have h3 : (u + M) % M = u := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hu_lt]
          rw [Nat.ModEq] at h1; exact h1.trans h3)
        (fun _ _ => rfl)
    rw [hbij]; unfold dft
    simp only [map_mul, map_inv₀, map_natCast, map_sum, e_conj, neg_neg]
  calc (M : ℂ)⁻¹ * ∑ r₂ ∈ range M, (M : ℂ)⁻¹ * ∑ r₃ ∈ range M, (M : ℂ)⁻¹ * ∑ t ∈ range M,
          A₀₀ t * (starRingEnd ℂ) (A₀₁ ((t + r₂) % M)) *
          (starRingEnd ℂ) (A₁₀ ((t + r₃) % M)) * A₁₁ ((t + r₂ + r₃) % M)
      = (M : ℂ)⁻¹ * ∑ r₂ ∈ range M, (M : ℂ)⁻¹ * ∑ r₃ ∈ range M, (M : ℂ)⁻¹ * ∑ t ∈ range M,
          ∑ ξ ∈ range M, dft M A₁₁ ξ *
            (A₀₀ t * e (-(((t * ξ : ℕ) : ℝ) / (M : ℝ)))) *
            ((starRingEnd ℂ) (A₀₁ ((t + r₂) % M)) * e ((((t + r₂) % M * ξ : ℕ) : ℝ) / (M : ℝ))) *
            ((starRingEnd ℂ) (A₁₀ ((t + r₃) % M)) * e ((((t + r₃) % M * ξ : ℕ) : ℝ) / (M : ℝ))) := by
        congr 1; refine Finset.sum_congr rfl fun r₂ hr₂ => ?_
        congr 1; refine Finset.sum_congr rfl fun r₃ hr₃ => ?_
        congr 1; exact Finset.sum_congr rfl fun t ht => hstep1 r₂ hr₂ r₃ hr₃ t ht
    _ = ∑ ξ ∈ range M, dft M A₁₁ ξ *
          ((M : ℂ)⁻¹ * ∑ t ∈ range M, (A₀₀ t * e (-(((t * ξ : ℕ) : ℝ) / (M : ℝ)))) *
            ((M : ℂ)⁻¹ * ∑ r₂ ∈ range M,
              (starRingEnd ℂ) (A₀₁ ((t + r₂) % M)) * e ((((t + r₂) % M * ξ : ℕ) : ℝ) / (M : ℝ))) *
            ((M : ℂ)⁻¹ * ∑ r₃ ∈ range M,
              (starRingEnd ℂ) (A₁₀ ((t + r₃) % M)) * e ((((t + r₃) % M * ξ : ℕ) : ℝ) / (M : ℝ)))) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        have hsw1 : ∀ r₃ ∈ range M,
            ∑ r₂ ∈ range M, ∑ t ∈ range M, ∑ ξ ∈ range M,
              (M : ℂ)⁻¹ * ((M : ℂ)⁻¹ * ((M : ℂ)⁻¹ * (dft M A₁₁ ξ *
                (A₀₀ t * e (-(((t * ξ : ℕ) : ℝ) / (M : ℝ)))) *
                ((starRingEnd ℂ) (A₀₁ ((t + r₂) % M)) * e ((((t + r₂) % M * ξ : ℕ) : ℝ) / (M : ℝ))) *
                ((starRingEnd ℂ) (A₁₀ ((t + r₃) % M)) * e ((((t + r₃) % M * ξ : ℕ) : ℝ) / (M : ℝ)))))) =
            ∑ ξ ∈ range M, ∑ t ∈ range M, ∑ r₂ ∈ range M,
              (M : ℂ)⁻¹ * ((M : ℂ)⁻¹ * ((M : ℂ)⁻¹ * (dft M A₁₁ ξ *
                (A₀₀ t * e (-(((t * ξ : ℕ) : ℝ) / (M : ℝ)))) *
                ((starRingEnd ℂ) (A₀₁ ((t + r₂) % M)) * e ((((t + r₂) % M * ξ : ℕ) : ℝ) / (M : ℝ))) *
                ((starRingEnd ℂ) (A₁₀ ((t + r₃) % M)) * e ((((t + r₃) % M * ξ : ℕ) : ℝ) / (M : ℝ)))))) := by
          intro r₃ _
          rw [Finset.sum_comm]
          have h2 : ∑ t ∈ range M, ∑ r₂ ∈ range M, ∑ ξ ∈ range M,
              (M : ℂ)⁻¹ * ((M : ℂ)⁻¹ * ((M : ℂ)⁻¹ * (dft M A₁₁ ξ *
                (A₀₀ t * e (-(((t * ξ : ℕ) : ℝ) / (M : ℝ)))) *
                ((starRingEnd ℂ) (A₀₁ ((t + r₂) % M)) * e ((((t + r₂) % M * ξ : ℕ) : ℝ) / (M : ℝ))) *
                ((starRingEnd ℂ) (A₁₀ ((t + r₃) % M)) * e ((((t + r₃) % M * ξ : ℕ) : ℝ) / (M : ℝ)))))) =
            ∑ t ∈ range M, ∑ ξ ∈ range M, ∑ r₂ ∈ range M,
              (M : ℂ)⁻¹ * ((M : ℂ)⁻¹ * ((M : ℂ)⁻¹ * (dft M A₁₁ ξ *
                (A₀₀ t * e (-(((t * ξ : ℕ) : ℝ) / (M : ℝ)))) *
                ((starRingEnd ℂ) (A₀₁ ((t + r₂) % M)) * e ((((t + r₂) % M * ξ : ℕ) : ℝ) / (M : ℝ))) *
                ((starRingEnd ℂ) (A₁₀ ((t + r₃) % M)) * e ((((t + r₃) % M * ξ : ℕ) : ℝ) / (M : ℝ)))))) :=
            Finset.sum_congr rfl fun t _ => Finset.sum_comm
          rw [h2, Finset.sum_comm]
        rw [Finset.sum_congr rfl hsw1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun ξ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ => ?_
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r₃ _ => Finset.sum_congr rfl fun r₂ _ => by ring
    _ = ∑ ξ ∈ range M, dft M A₀₀ ξ * (starRingEnd ℂ) (dft M A₀₁ ξ) *
          (starRingEnd ℂ) (dft M A₁₀ ξ) * dft M A₁₁ ξ := by
        refine Finset.sum_congr rfl fun ξ _ => ?_
        have hcol : ∀ t ∈ range M,
            (A₀₀ t * e (-(((t * ξ : ℕ) : ℝ) / (M : ℝ)))) *
              ((M : ℂ)⁻¹ * ∑ r₂ ∈ range M,
                (starRingEnd ℂ) (A₀₁ ((t + r₂) % M)) * e ((((t + r₂) % M * ξ : ℕ) : ℝ) / (M : ℝ))) *
              ((M : ℂ)⁻¹ * ∑ r₃ ∈ range M,
                (starRingEnd ℂ) (A₁₀ ((t + r₃) % M)) * e ((((t + r₃) % M * ξ : ℕ) : ℝ) / (M : ℝ))) =
            (A₀₀ t * e (-(((t * ξ : ℕ) : ℝ) / (M : ℝ)))) *
              (starRingEnd ℂ) (dft M A₀₁ ξ) * (starRingEnd ℂ) (dft M A₁₀ ξ) := by
          intro t _; rw [hshift_dft A₀₁ t ξ, hshift_dft A₁₀ t ξ]
        rw [Finset.sum_congr rfl hcol, ← Finset.sum_mul, ← Finset.sum_mul]
        unfold dft; ring

/-- **All-Base `q = 3` `(h₂, h₃)`-Shift Exponential Decay**:
If `A₀₀, A₀₁, A₁₀, A₁₁` are 1-bounded and `A₀₀(t) = e(γ(s_b(t) - s_b((α₁ t + c₁) % b^L)))`,
then the `(h₂, h₃)`-shift average is bounded by `sup_ξ ‖dft A₀₀ ξ‖`, which decays exponentially
in `L - V(α₁)` for ALL bases `b ≥ 2` via `cyclic_two_channel_corr_scale_shift_all_bases`! -/
theorem quad_band1_q3_shift_decay_all_bases (b : ℕ) (hb : 2 ≤ b) (γ : ℝ)
    (hγ : ∀ n : ℤ, ((b : ℝ) - 1) * γ ≠ (n : ℝ)) :
    ∃ C > (0 : ℝ), ∃ c > (0 : ℝ),
      ∀ (α₁ : ℕ), 2 ≤ α₁ → Nat.Coprime α₁ b →
        let V := max (maxDivPow b (α₁ - 1)) (maxDivPow b (α₁ + 1))
        ∀ (L c₁ : ℕ) (A₀₁ A₁₀ A₁₁ : ℕ → ℂ), V ≤ L →
          (∀ t < b ^ L, ‖A₀₁ t‖ ≤ 1) →
          (∀ t < b ^ L, ‖A₁₀ t‖ ≤ 1) →
          (∀ t < b ^ L, ‖A₁₁ t‖ ≤ 1) →
          let A₀₀ : ℕ → ℂ := fun t => e (γ * ((sb b (t : ℤ) : ℝ) -
              (sb b (((α₁ * t + c₁) % b ^ L : ℕ) : ℤ) : ℝ)))
          ‖((b ^ L : ℕ) : ℂ)⁻¹ * ∑ r₂ ∈ range (b ^ L),
            ((b ^ L : ℕ) : ℂ)⁻¹ * ∑ r₃ ∈ range (b ^ L),
            ((b ^ L : ℕ) : ℂ)⁻¹ * ∑ t ∈ range (b ^ L),
              A₀₀ t * (starRingEnd ℂ) (A₀₁ ((t + r₂) % b ^ L)) *
              (starRingEnd ℂ) (A₁₀ ((t + r₃) % b ^ L)) * A₁₁ ((t + r₂ + r₃) % b ^ L)‖ ≤
            C * ((b ^ (L - V) : ℕ) : ℝ) ^ (-c) := by
  rcases cyclic_two_channel_corr_scale_shift_all_bases b hb γ hγ with ⟨C, hC, c, hc, hbd⟩
  refine ⟨C, hC, c, hc, fun α₁ hα₁ hcop => ?_⟩
  intro V L c₁ A₀₁ A₁₀ A₁₁ hVL hA₀₁ hA₁₀ hA₁₁ A₀₀
  have hbL : 0 < b ^ L := pow_pos (by omega) L
  have hbLR : (0 : ℝ) < ((b ^ L : ℕ) : ℝ) := by positivity
  rw [quad_band1_q3_parseval_identity (b ^ L) hbL A₀₀ A₀₁ A₁₀ A₁₁]
  have hsup00 : ∀ ξ ∈ range (b ^ L), ‖dft (b ^ L) A₀₀ ξ‖ ≤ C * ((b ^ (L - V) : ℕ) : ℝ) ^ (-c) := by
    intro ξ _
    have hsp := hbd α₁ hα₁ hcop L c₁ ξ hVL
    have heq : dft (b ^ L) A₀₀ ξ =
        ((b ^ L : ℂ)⁻¹) * ∑ u ∈ range (b ^ L),
          e (γ * ((sb b (u : ℤ) : ℝ) - (sb b (((α₁ * u + c₁) % b ^ L : ℕ) : ℤ) : ℝ)) -
            ((u * ξ : ℕ) : ℝ) / ((b ^ L : ℕ) : ℝ)) := by
      unfold dft
      have hcast : ((b ^ L : ℕ) : ℂ) = (b : ℂ) ^ L := by push_cast; rfl
      rw [hcast]; congr 1; refine Finset.sum_congr rfl fun u _ => ?_
      dsimp only [A₀₀]; rw [← e_add]; exact congrArg e (sub_eq_add_neg _ _).symm
    rw [heq]; exact hsp
  have hsup01 : ∀ ξ ∈ range (b ^ L), ‖dft (b ^ L) A₀₁ ξ‖ ≤ 1 := by
    intro ξ _; unfold dft
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    calc ((b ^ L : ℕ) : ℝ)⁻¹ * ‖∑ t ∈ range (b ^ L), A₀₁ t * e (-(((t * ξ : ℕ) : ℝ) / ((b ^ L : ℕ) : ℝ)))‖
        ≤ ((b ^ L : ℕ) : ℝ)⁻¹ * ∑ t ∈ range (b ^ L), ‖A₀₁ t * e (-(((t * ξ : ℕ) : ℝ) / ((b ^ L : ℕ) : ℝ)))‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ ((b ^ L : ℕ) : ℝ)⁻¹ * ∑ _t ∈ range (b ^ L), (1 : ℝ) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t ht => ?_) (by positivity)
          rw [norm_mul, norm_e, mul_one]; exact hA₀₁ t (mem_range.1 ht)
      _ = 1 := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hbLR.ne']
  have hl2_10 : ∑ ξ ∈ range (b ^ L), ‖dft (b ^ L) A₁₀ ξ‖ ^ 2 ≤ 1 := by
    rw [dft_parseval (b ^ L) hbL A₁₀]
    calc ((b ^ L : ℕ) : ℝ)⁻¹ * ∑ t ∈ range (b ^ L), ‖A₁₀ t‖ ^ 2
        ≤ ((b ^ L : ℕ) : ℝ)⁻¹ * ∑ _t ∈ range (b ^ L), (1 : ℝ) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t ht => ?_) (by positivity)
          have h1 := hA₁₀ t (mem_range.1 ht)
          nlinarith [norm_nonneg (A₁₀ t)]
      _ = 1 := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hbLR.ne']
  have hl2_11 : ∑ ξ ∈ range (b ^ L), ‖dft (b ^ L) A₁₁ ξ‖ ^ 2 ≤ 1 := by
    rw [dft_parseval (b ^ L) hbL A₁₁]
    calc ((b ^ L : ℕ) : ℝ)⁻¹ * ∑ t ∈ range (b ^ L), ‖A₁₁ t‖ ^ 2
        ≤ ((b ^ L : ℕ) : ℝ)⁻¹ * ∑ _t ∈ range (b ^ L), (1 : ℝ) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t ht => ?_) (by positivity)
          have h1 := hA₁₁ t (mem_range.1 ht)
          nlinarith [norm_nonneg (A₁₁ t)]
      _ = 1 := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hbLR.ne']
  have hcs : ∑ ξ ∈ range (b ^ L), ‖dft (b ^ L) A₁₀ ξ‖ * ‖dft (b ^ L) A₁₁ ξ‖ ≤ 1 := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq (range (b ^ L))
      (fun ξ => ‖dft (b ^ L) A₁₀ ξ‖) (fun ξ => ‖dft (b ^ L) A₁₁ ξ‖)
    have h2 : (∑ ξ ∈ range (b ^ L), ‖dft (b ^ L) A₁₀ ξ‖ * ‖dft (b ^ L) A₁₁ ξ‖) ^ 2 ≤ 1 := by
      calc (∑ ξ ∈ range (b ^ L), ‖dft (b ^ L) A₁₀ ξ‖ * ‖dft (b ^ L) A₁₁ ξ‖) ^ 2
          ≤ (∑ ξ ∈ range (b ^ L), ‖dft (b ^ L) A₁₀ ξ‖ ^ 2) *
            (∑ ξ ∈ range (b ^ L), ‖dft (b ^ L) A₁₁ ξ‖ ^ 2) := h1
        _ ≤ 1 * 1 := mul_le_mul hl2_10 hl2_11 (Finset.sum_nonneg fun _ _ => sq_nonneg _) zero_le_one
        _ = 1 := mul_one 1
    have hnn : 0 ≤ ∑ ξ ∈ range (b ^ L), ‖dft (b ^ L) A₁₀ ξ‖ * ‖dft (b ^ L) A₁₁ ξ‖ :=
      Finset.sum_nonneg fun _ _ => by positivity
    nlinarith
  calc ‖∑ ξ ∈ range (b ^ L), dft (b ^ L) A₀₀ ξ * (starRingEnd ℂ) (dft (b ^ L) A₀₁ ξ) *
          (starRingEnd ℂ) (dft (b ^ L) A₁₀ ξ) * dft (b ^ L) A₁₁ ξ‖
      ≤ ∑ ξ ∈ range (b ^ L), ‖dft (b ^ L) A₀₀ ξ * (starRingEnd ℂ) (dft (b ^ L) A₀₁ ξ) *
          (starRingEnd ℂ) (dft (b ^ L) A₁₀ ξ) * dft (b ^ L) A₁₁ ξ‖ := norm_sum_le _ _
    _ ≤ ∑ ξ ∈ range (b ^ L), (C * ((b ^ (L - V) : ℕ) : ℝ) ^ (-c)) *
          (‖dft (b ^ L) A₁₀ ξ‖ * ‖dft (b ^ L) A₁₁ ξ‖) := by
        refine Finset.sum_le_sum fun ξ hξ => ?_
        simp only [norm_mul, starRingEnd_apply, norm_star]
        have h00 := hsup00 ξ hξ
        have h01 := hsup01 ξ hξ
        have hprod : ‖dft (b ^ L) A₀₀ ξ‖ * ‖dft (b ^ L) A₀₁ ξ‖ ≤ C * ((b ^ (L - V) : ℕ) : ℝ) ^ (-c) := by
          calc ‖dft (b ^ L) A₀₀ ξ‖ * ‖dft (b ^ L) A₀₁ ξ‖
              ≤ (C * ((b ^ (L - V) : ℕ) : ℝ) ^ (-c)) * 1 :=
                mul_le_mul h00 h01 (norm_nonneg _) (by positivity)
            _ = C * ((b ^ (L - V) : ℕ) : ℝ) ^ (-c) := mul_one _
        calc ‖dft (b ^ L) A₀₀ ξ‖ * ‖dft (b ^ L) A₀₁ ξ‖ * ‖dft (b ^ L) A₁₀ ξ‖ * ‖dft (b ^ L) A₁₁ ξ‖
            = (‖dft (b ^ L) A₀₀ ξ‖ * ‖dft (b ^ L) A₀₁ ξ‖) * (‖dft (b ^ L) A₁₀ ξ‖ * ‖dft (b ^ L) A₁₁ ξ‖) := by ring
          _ ≤ (C * ((b ^ (L - V) : ℕ) : ℝ) ^ (-c)) * (‖dft (b ^ L) A₁₀ ξ‖ * ‖dft (b ^ L) A₁₁ ξ‖) :=
              mul_le_mul_of_nonneg_right hprod (by positivity)
    _ = (C * ((b ^ (L - V) : ℕ) : ℝ) ^ (-c)) *
          ∑ ξ ∈ range (b ^ L), ‖dft (b ^ L) A₁₀ ξ‖ * ‖dft (b ^ L) A₁₁ ξ‖ := (Finset.mul_sum _ _ _).symm
    _ ≤ (C * ((b ^ (L - V) : ℕ) : ℝ) ^ (-c)) * 1 :=
        mul_le_mul_of_nonneg_left hcs (by positivity)
    _ = C * ((b ^ (L - V) : ℕ) : ℝ) ^ (-c) := mul_one _

/-- **General-`q` Single-Offset `L²` Parseval Decay (ALL `q ≥ 1`)**:
For ANY `b ≥ 2`, `γ : ℝ`, `L : ℕ`, ANY function `A : ℕ → ℂ` (e.g. the product of all other
`2^q - 1` vertices of a `q`-cube), and ANY `α : ℕ` with `gcd(α, b) = 1`:
`b⁻ᴸ ∑_{c < b^L} ‖b⁻ᴸ ∑_{t < b^L} A(t) e(γ s_b((c + α t) % b^L))‖² ≤ ρ² * (b⁻ᴸ ∑_{t < b^L} ‖A t‖²)`
whenever `∀ h < b^L, ‖fourierCoeff b γ L h‖ ≤ ρ`. -/
private lemma dft_shift_fourierCoeff (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (L α h t : ℕ) :
    ((b ^ L : ℕ) : ℂ)⁻¹ * ∑ c ∈ range (b ^ L),
      e (γ * (sb b (((c + α * t) % b ^ L : ℕ) : ℤ) : ℝ)) *
        e (-(((c * h : ℕ) : ℝ) / ((b ^ L : ℕ) : ℝ))) =
    fourierCoeff b γ L h * e (-(((t * ((b ^ L - (α * h) % b ^ L) % b ^ L) : ℕ) : ℝ) / ((b ^ L : ℕ) : ℝ))) := by
  have hbL : 0 < b ^ L := pow_pos (by omega) L
  have hbLR : (0 : ℝ) < ((b ^ L : ℕ) : ℝ) := by positivity
  have hbij : ∑ c ∈ range (b ^ L),
      e (γ * (sb b (((c + α * t) % b ^ L : ℕ) : ℤ) : ℝ)) *
        e (-(((c * h : ℕ) : ℝ) / ((b ^ L : ℕ) : ℝ))) =
      ∑ u ∈ range (b ^ L),
        e (γ * (sb b (u : ℤ) : ℝ)) *
          e (-(((u * h : ℕ) : ℝ) / ((b ^ L : ℕ) : ℝ))) *
          e (-(((t * ((b ^ L - (α * h) % b ^ L) % b ^ L) : ℕ) : ℝ) / ((b ^ L : ℕ) : ℝ))) := by
    refine Finset.sum_bij (fun c _ => (c + α * t) % b ^ L)
      (fun c _ => mem_range.2 (Nat.mod_lt _ hbL))
      (fun c₁ hc₁ c₂ hc₂ hEq => by
        have h1 := mem_range.1 hc₁; have h2 := mem_range.1 hc₂
        have hm : c₁ ≡ c₂ [MOD b ^ L] := Nat.ModEq.add_right_cancel' (α * t) hEq
        rw [Nat.ModEq, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hm; exact hm)
      (fun u hu => by
        have hu_lt := mem_range.1 hu
        refine ⟨(u + b ^ L - (α * t) % b ^ L) % b ^ L, mem_range.2 (Nat.mod_lt _ hbL), ?_⟩
        have hlt : (α * t) % b ^ L < b ^ L := Nat.mod_lt _ hbL
        have h1 : (u + b ^ L - (α * t) % b ^ L) % b ^ L + α * t ≡
            (u + b ^ L - (α * t) % b ^ L) + (α * t) % b ^ L [MOD b ^ L] :=
          Nat.ModEq.add (Nat.mod_modEq _ _) (Nat.mod_modEq _ _).symm
        have h2 : (u + b ^ L - (α * t) % b ^ L) + (α * t) % b ^ L = u + b ^ L := by omega
        rw [h2] at h1
        have h3 : (u + b ^ L) % b ^ L = u := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hu_lt]
        rw [Nat.ModEq] at h1; exact h1.trans h3)
      (fun c _ => by
        rw [mul_assoc]; congr 1; rw [← e_add]
        set u := (c + α * t) % b ^ L
        set w := (b ^ L - (α * h) % b ^ L) % b ^ L
        have hcong : c * h + t * 0 ≡ u * h + t * w [MOD b ^ L] := by
          have h1 : u * h ≡ (c + α * t) * h [MOD b ^ L] :=
            Nat.ModEq.mul_right h (Nat.mod_modEq _ _)
          have h2 : w + α * h ≡ 0 [MOD b ^ L] := by
            have hlt : (α * h) % b ^ L < b ^ L := Nat.mod_lt _ hbL
            have ha : w + (α * h) % b ^ L ≡ (b ^ L - (α * h) % b ^ L) + (α * h) % b ^ L [MOD b ^ L] :=
              Nat.ModEq.add_right _ (Nat.mod_modEq _ _)
            have hb' : (b ^ L - (α * h) % b ^ L) + (α * h) % b ^ L = b ^ L := by omega
            rw [hb'] at ha
            have hc : w + α * h ≡ w + (α * h) % b ^ L [MOD b ^ L] :=
              Nat.ModEq.add_left w (Nat.mod_modEq _ _).symm
            exact (hc.trans ha).trans (Nat.modEq_zero_iff_dvd.2 dvd_rfl)
          have h3 : u * h + t * w ≡ (c + α * t) * h + t * w [MOD b ^ L] :=
            Nat.ModEq.add_right _ h1
          have h4 : (c + α * t) * h + t * w = c * h + t * (w + α * h) := by ring
          rw [h4] at h3
          have h5 : c * h + t * (w + α * h) ≡ c * h + t * 0 [MOD b ^ L] :=
            Nat.ModEq.add_left _ (Nat.ModEq.mul_left t h2)
          exact (h3.trans h5).symm
        have hdvd : ((b ^ L : ℕ) : ℤ) ∣ (((u * h + t * w : ℕ) : ℤ) - ((c * h : ℕ) : ℤ)) := by
          have h0 := Int.ModEq.dvd (Int.natCast_modEq_iff.2 hcong)
          simpa only [mul_zero, add_zero] using h0
        rcases hdvd with ⟨k, hk⟩
        have harg : -(((c * h : ℕ) : ℝ) / ((b ^ L : ℕ) : ℝ)) =
            (-(((u * h : ℕ) : ℝ) / ((b ^ L : ℕ) : ℝ)) +
              -(((t * w : ℕ) : ℝ) / ((b ^ L : ℕ) : ℝ))) + (k : ℝ) := by
          have hkR : ((u * h : ℕ) : ℝ) + ((t * w : ℕ) : ℝ) - ((c * h : ℕ) : ℝ) =
              ((b ^ L : ℕ) : ℝ) * (k : ℝ) := by exact_mod_cast hk
          field_simp [hbLR.ne']; linarith
        rw [harg, e_add, e_int, mul_one])
  rw [hbij, ← Finset.sum_mul, ← mul_assoc]
  have hfc : ((b ^ L : ℕ) : ℂ)⁻¹ * ∑ u ∈ range (b ^ L),
        e (γ * (sb b (u : ℤ) : ℝ)) * e (-(((u * h : ℕ) : ℝ) / ((b ^ L : ℕ) : ℝ))) =
      fourierCoeff b γ L h := by
    unfold fourierCoeff
    have h1 : ((b ^ L : ℕ) : ℂ)⁻¹ = ((b : ℂ) ^ L)⁻¹ := by push_cast; rfl
    rw [h1]
    refine congrArg (((b : ℂ) ^ L)⁻¹ * ·) (Finset.sum_congr rfl fun u _ => ?_)
    rw [← e_add]
    have h2 : ((b ^ L : ℕ) : ℝ) = (b : ℝ) ^ L := by push_cast; rfl
    exact congrArg e (by rw [h2]; ring)
  rw [hfc]

theorem quad_band1_single_offset_L2_parseval (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (L : ℕ)
    (α : ℕ) (hcop : Nat.Coprime α b) (A : ℕ → ℂ) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hf : ∀ h ∈ range (b ^ L), ‖fourierCoeff b γ L h‖ ≤ ρ) :
    ((b ^ L : ℕ) : ℝ)⁻¹ * ∑ c ∈ range (b ^ L),
        ‖((b ^ L : ℕ) : ℂ)⁻¹ * ∑ t ∈ range (b ^ L),
          A t * e (γ * (sb b (((c + α * t) % b ^ L : ℕ) : ℤ) : ℝ))‖ ^ 2 ≤
      ρ ^ 2 * (((b ^ L : ℕ) : ℝ)⁻¹ * ∑ t ∈ range (b ^ L), ‖A t‖ ^ 2) := by
  have hbL : 0 < b ^ L := pow_pos (by omega) L
  have hbLR : (0 : ℝ) < ((b ^ L : ℕ) : ℝ) := by positivity
  have hcopL : Nat.Coprime α (b ^ L) := hcop.pow_right L
  let G : ℕ → ℂ := fun c => ((b ^ L : ℕ) : ℂ)⁻¹ * ∑ t ∈ range (b ^ L),
      A t * e (γ * (sb b (((c + α * t) % b ^ L : ℕ) : ℤ) : ℝ))
  have hdftG : ∀ h ∈ range (b ^ L),
      dft (b ^ L) G h = fourierCoeff b γ L h *
        dft (b ^ L) A ((b ^ L - (α * h) % b ^ L) % b ^ L) := by
    intro h hh
    unfold dft G
    have hswap : ((b ^ L : ℕ) : ℂ)⁻¹ * ∑ c ∈ range (b ^ L),
          (((b ^ L : ℕ) : ℂ)⁻¹ * ∑ t ∈ range (b ^ L),
            A t * e (γ * (sb b (((c + α * t) % b ^ L : ℕ) : ℤ) : ℝ))) *
          e (-(((c * h : ℕ) : ℝ) / ((b ^ L : ℕ) : ℝ))) =
        ((b ^ L : ℕ) : ℂ)⁻¹ * ∑ t ∈ range (b ^ L), A t *
          (((b ^ L : ℕ) : ℂ)⁻¹ * ∑ c ∈ range (b ^ L),
            e (γ * (sb b (((c + α * t) % b ^ L : ℕ) : ℤ) : ℝ)) *
              e (-(((c * h : ℕ) : ℝ) / ((b ^ L : ℕ) : ℝ)))) := by
      have h1 : ∀ c ∈ range (b ^ L),
          (((b ^ L : ℕ) : ℂ)⁻¹ * ∑ t ∈ range (b ^ L),
            A t * e (γ * (sb b (((c + α * t) % b ^ L : ℕ) : ℤ) : ℝ))) *
          e (-(((c * h : ℕ) : ℝ) / ((b ^ L : ℕ) : ℝ))) =
          ((b ^ L : ℕ) : ℂ)⁻¹ * ∑ t ∈ range (b ^ L),
            A t * (e (γ * (sb b (((c + α * t) % b ^ L : ℕ) : ℤ) : ℝ)) *
              e (-(((c * h : ℕ) : ℝ) / ((b ^ L : ℕ) : ℝ)))) := by
        intro c _; rw [mul_assoc, Finset.sum_mul]; congr 1
        exact Finset.sum_congr rfl fun t _ => by ring
      rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, Finset.sum_comm]
      rw [mul_left_comm]; congr 1; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [← Finset.mul_sum, mul_left_comm]
    rw [hswap]
    rw [Finset.sum_congr rfl fun t _ => by rw [dft_shift_fourierCoeff b hb γ L α h t]]
    have hpull : ((b ^ L : ℕ) : ℂ)⁻¹ * ∑ t ∈ range (b ^ L),
          A t * (fourierCoeff b γ L h *
            e (-(((t * ((b ^ L - (α * h) % b ^ L) % b ^ L) : ℕ) : ℝ) / ((b ^ L : ℕ) : ℝ)))) =
        fourierCoeff b γ L h *
          (((b ^ L : ℕ) : ℂ)⁻¹ * ∑ t ∈ range (b ^ L),
            A t * e (-(((t * ((b ^ L - (α * h) % b ^ L) % b ^ L) : ℕ) : ℝ) / ((b ^ L : ℕ) : ℝ)))) := by
      rw [mul_left_comm]; congr 1; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ => by ring
    exact hpull
  have hPG := dft_parseval (b ^ L) hbL G
  have hPA := dft_parseval (b ^ L) hbL A
  rw [← hPG, ← hPA]
  have hbijA : ∑ h ∈ range (b ^ L), ‖dft (b ^ L) A ((b ^ L - (α * h) % b ^ L) % b ^ L)‖ ^ 2 =
      ∑ ξ ∈ range (b ^ L), ‖dft (b ^ L) A ξ‖ ^ 2 := by
    have hinj : ∀ h₁ ∈ range (b ^ L), ∀ h₂ ∈ range (b ^ L),
        (b ^ L - (α * h₁) % b ^ L) % b ^ L = (b ^ L - (α * h₂) % b ^ L) % b ^ L → h₁ = h₂ := by
      intro h₁ hh₁ h₂ hh₂ hEq
      have h1 := mem_range.1 hh₁; have h2 := mem_range.1 hh₂
      have hm1 : (α * h₁) % b ^ L = (α * h₂) % b ^ L := by
        set a1 := (α * h₁) % b ^ L
        set a2 := (α * h₂) % b ^ L
        have ha : a1 < b ^ L := Nat.mod_lt (α * h₁) hbL
        have hb' : a2 < b ^ L := Nat.mod_lt (α * h₂) hbL
        by_cases hz1 : a1 = 0 <;> by_cases hz2 : a2 = 0
        · exact hz1.trans hz2.symm
        · have h2p : 0 < a2 := Nat.pos_of_ne_zero hz2
          rw [hz1, Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (Nat.sub_lt hbL h2p)] at hEq
          omega
        · have h1p : 0 < a1 := Nat.pos_of_ne_zero hz1
          rw [hz2, Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (Nat.sub_lt hbL h1p)] at hEq
          omega
        · have h1p : 0 < a1 := Nat.pos_of_ne_zero hz1
          have h2p : 0 < a2 := Nat.pos_of_ne_zero hz2
          rw [Nat.mod_eq_of_lt (Nat.sub_lt hbL h1p),
              Nat.mod_eq_of_lt (Nat.sub_lt hbL h2p)] at hEq
          omega
      have hm2 : h₁ ≡ h₂ [MOD b ^ L] := Nat.ModEq.cancel_left_of_coprime hcopL.symm hm1
      rw [Nat.ModEq, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hm2; exact hm2
    have hsurj : ∀ ξ ∈ range (b ^ L), ∃ h ∈ range (b ^ L), (b ^ L - (α * h) % b ^ L) % b ^ L = ξ := by
      have := Finset.surjOn_of_injOn_of_card_le (f := fun h => (b ^ L - (α * h) % b ^ L) % b ^ L)
        (s := range (b ^ L)) (t := range (b ^ L))
        (fun h _ => mem_range.2 (Nat.mod_lt _ hbL)) hinj le_rfl
      intro ξ hξ; exact this hξ
    exact Finset.sum_bij (fun h _ => (b ^ L - (α * h) % b ^ L) % b ^ L)
      (fun h _ => mem_range.2 (Nat.mod_lt _ hbL)) hinj
      (fun ξ hξ => by rcases hsurj ξ hξ with ⟨h, hh, hEq⟩; exact ⟨h, hh, hEq⟩)
      (fun _ _ => rfl)
  rw [← hbijA, Finset.mul_sum]
  refine Finset.sum_le_sum fun h hh => ?_
  rw [hdftG h hh, norm_mul, mul_pow]
  have hfh := hf h hh
  have hsq : ‖fourierCoeff b γ L h‖ ^ 2 ≤ ρ ^ 2 := by nlinarith [norm_nonneg (fourierCoeff b γ L h)]
  exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)

end Intake.Q12410

#print axioms Intake.Q12410.shifted_two_channel_overlap_scale_shift_all_bases
#print axioms Intake.Q12410.two_channel_overlap_scale_shift_all_bases
#print axioms Intake.Q12410.cyclic_two_channel_corr_scale_shift_all_bases

#print axioms Intake.Q12410.quad_band1_mirror_obstruction
#print axioms Intake.Q12410.quad_band1_general_q_hq_shift_factorization
#print axioms Intake.Q12410.quad_band1_q2_shift_factorization
#print axioms Intake.Q12410.quad_band1_q2_shift_decay_all_bases
#print axioms Intake.Q12410.quad_band1_q3_parseval_identity
#print axioms Intake.Q12410.quad_band1_q3_shift_decay_all_bases
#print axioms Intake.Q12410.quad_band1_single_offset_L2_parseval
