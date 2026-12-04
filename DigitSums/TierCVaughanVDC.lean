/-
Copyright (c) 2026 Martin. All rights reserved.
Formalization of Task L011 (Tier C shared tools T-VAU, T-FEJ, T-VDC, `BLUEPRINT.md` §3):
1. **T-VAU (Vaughan's Identity)**:
   - `vaughan_identity`: Exact algebraic Dirichlet-convolution identity
     `Λ = Λ_{≤U} + μ_{≤V} * log - (μ_{≤V} * Λ_{≤U}) * ζ - (μ_{>V} * Λ_{>U}) * ζ`.
   - `vaughan_pointwise_gt`: Exact Type I / Type II pointwise decomposition for `n > U`.
2. **T-FEJ (Discrete Fejér Kernel)**:
   - `fejerKernel_nonneg`: Nonnegativity `F_H(θ) ≥ 0`.
   - `fejerKernel_fourier`: Exact Fourier expansion `∑_{|h|<H} (1 - |h|/H) e(h θ)`.
   - `fejerKernel_avg_mod`: Exact average mass `1` over `{a / q : 0 ≤ a < q}` for `1 ≤ H ≤ q`.
3. **T-VDC (van der Corput / Weyl Differencing Inequality)**:
   - `van_der_corput_one_step`: Exact Fejér-weighted Cauchy–Schwarz inequality for any
     `Φ : ℤ → ℂ` supported on `[0, T)`, any `H ≥ 1`, and any shift step `K ≥ 1`:
     `H * ‖∑_{t ∈ [0,T)} Φ t‖^2 ≤ (T + (H - 1) K) * (∑ ‖Φ t‖^2 + 2 ∑_{r=1}^{H-1} (1 - r/H) Re ∑ Φ(t + r K) conj(Φ t))`.
   - `van_der_corput_norm`: Norm-bounded form ready for iterated Weyl differencing.
-/
import Mathlib

set_option autoImplicit false

namespace DigitSums.TierCVaughanVDC

open Finset BigOperators ArithmeticFunction

/-! ## 1. T-VAU: Vaughan's Identity on Dirichlet Convolutions -/

/-- Truncation of an arithmetic function `f` to `n ≤ N`. -/
def truncLe (N : ℕ) (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ where
  toFun n := if n ≤ N then f n else 0
  map_zero' := by simp

/-- Truncation of an arithmetic function `f` to `n > N`. -/
def truncGt (N : ℕ) (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ where
  toFun n := if N < n then f n else 0
  map_zero' := by simp

lemma truncLe_add_truncGt (N : ℕ) (f : ArithmeticFunction ℝ) :
    truncLe N f + truncGt N f = f := by
  ext n
  change (if n ≤ N then f n else 0) + (if N < n then f n else 0) = f n
  by_cases h : n ≤ N
  · have hnot : ¬ (N < n) := by omega
    simp [h, hnot]
  · have hgt : N < n := by omega
    simp [h, hgt]

/-- **T-VAU: Vaughan's Identity** (exact Dirichlet-convolution identity in `ArithmeticFunction ℝ`):
For all cutoff parameters `U V : ℕ`:
`Λ = Λ_{≤U} + μ_{≤V} * log - (μ_{≤V} * Λ_{≤U}) * ζ + (μ_{>V} * Λ_{>U}) * ζ`. -/
theorem vaughan_identity (U V : ℕ) :
    (vonMangoldt : ArithmeticFunction ℝ) =
      truncLe U vonMangoldt +
      truncLe V (moebius : ArithmeticFunction ℝ) * ArithmeticFunction.log -
      (truncLe V (moebius : ArithmeticFunction ℝ) * truncLe U vonMangoldt) * (zeta : ArithmeticFunction ℝ) +
      (truncGt V (moebius : ArithmeticFunction ℝ) * truncGt U vonMangoldt) * (zeta : ArithmeticFunction ℝ) := by
  have hlog : (ArithmeticFunction.log : ArithmeticFunction ℝ) =
      vonMangoldt * (zeta : ArithmeticFunction ℝ) :=
    (vonMangoldt_mul_zeta).symm
  have hμζ : (moebius : ArithmeticFunction ℝ) * (zeta : ArithmeticFunction ℝ) = 1 := by
    ext n
    have hz := congrArg (fun f : ArithmeticFunction ℤ => f n) moebius_mul_coe_zeta
    simp only [ArithmeticFunction.mul_apply, ArithmeticFunction.intCoe_apply, ArithmeticFunction.natCoe_apply,
      ArithmeticFunction.one_apply] at hz ⊢
    exact_mod_cast hz
  have hΛ : vonMangoldt = truncLe U vonMangoldt + truncGt U vonMangoldt :=
    (truncLe_add_truncGt U vonMangoldt).symm
  have hμ : (moebius : ArithmeticFunction ℝ) =
      truncLe V (moebius : ArithmeticFunction ℝ) + truncGt V (moebius : ArithmeticFunction ℝ) :=
    (truncLe_add_truncGt V (moebius : ArithmeticFunction ℝ)).symm
  set μ₁ := truncLe V (moebius : ArithmeticFunction ℝ)
  set μ₂ := truncGt V (moebius : ArithmeticFunction ℝ)
  set Λ₁ := truncLe U vonMangoldt
  set Λ₂ := truncGt U vonMangoldt
  set ζR := (zeta : ArithmeticFunction ℝ)
  have hstep1 : μ₁ * ArithmeticFunction.log = (μ₁ * Λ₁) * ζR + (μ₁ * Λ₂) * ζR := by
    rw [hlog, hΛ, add_mul, mul_add, mul_assoc, mul_assoc]
  have hstep2 : (μ₁ * Λ₂) * ζR + (μ₂ * Λ₂) * ζR = Λ₂ := by
    calc (μ₁ * Λ₂) * ζR + (μ₂ * Λ₂) * ζR
        = ((μ₁ + μ₂) * Λ₂) * ζR := by rw [add_mul, add_mul]
      _ = ((moebius : ArithmeticFunction ℝ) * Λ₂) * ζR := by rw [← hμ]
      _ = ((moebius : ArithmeticFunction ℝ) * ζR) * Λ₂ := by rw [mul_right_comm]
      _ = 1 * Λ₂ := by rw [hμζ]
      _ = Λ₂ := one_mul Λ₂
  calc vonMangoldt
      = Λ₁ + Λ₂ := hΛ
    _ = Λ₁ + ((μ₁ * Λ₂) * ζR + (μ₂ * Λ₂) * ζR) := by rw [hstep2]
    _ = Λ₁ + ((μ₁ * Λ₁) * ζR + (μ₁ * Λ₂) * ζR) - (μ₁ * Λ₁) * ζR + (μ₂ * Λ₂) * ζR := by ring
    _ = Λ₁ + μ₁ * ArithmeticFunction.log - (μ₁ * Λ₁) * ζR + (μ₂ * Λ₂) * ζR := by rw [← hstep1]

/-- **T-VAU: Pointwise Vaughan Decomposition for `n > U`**:
For every `n > U`, `Λ(n)` equals the Type I terms plus the Type II term (the `Λ_{≤U}` term vanishes). -/
theorem vaughan_pointwise_gt {U V n : ℕ} (hn : U < n) :
    vonMangoldt n =
      (truncLe V (moebius : ArithmeticFunction ℝ) * ArithmeticFunction.log) n -
      ((truncLe V (moebius : ArithmeticFunction ℝ) * truncLe U vonMangoldt) * (zeta : ArithmeticFunction ℝ)) n +
      ((truncGt V (moebius : ArithmeticFunction ℝ) * truncGt U vonMangoldt) * (zeta : ArithmeticFunction ℝ)) n := by
  have h := congrArg (fun f : ArithmeticFunction ℝ => f n) (vaughan_identity U V)
  have h0 : truncLe U vonMangoldt n = 0 := by
    change (if n ≤ U then vonMangoldt n else 0) = 0
    simp [show ¬ n ≤ U by omega]
  simpa [h0] using h

/-! ## 2. T-FEJ: Discrete Fejér Kernel -/

/-- Standard additive character `e(x) = exp(2π i x)`. -/
noncomputable def e (x : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (x : ℂ))

lemma e_zero : e 0 = 1 := by simp [e]

lemma e_add (x y : ℝ) : e (x + y) = e x * e y := by
  unfold e
  rw [Complex.ofReal_add, mul_add, Complex.exp_add]

lemma e_neg (x : ℝ) : e (-x) = star (e x) := by
  unfold e
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp [Complex.conj_ofReal, Complex.conj_I, map_ofNat]

lemma e_sub (x y : ℝ) : e (x - y) = e x * star (e y) := by
  rw [sub_eq_add_neg, e_add, e_neg]

lemma e_int (k : ℤ) : e (k : ℝ) = 1 := by
  unfold e
  rw [show (2 * Real.pi * Complex.I * ((k : ℝ) : ℂ)) = (k : ℤ) * (2 * Real.pi * Complex.I) by
    push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I k

lemma e_nat_mul (n : ℕ) (x : ℝ) : e ((n : ℝ) * x) = (e x) ^ n := by
  induction n with
  | zero => simp [e_zero]
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, e_add, ih, pow_succ]

/-- Discrete Fejér kernel `F_H(θ) = (1 / H) * ‖∑_{h < H} e(h θ)‖^2`. -/
noncomputable def fejerKernel (H : ℕ) (θ : ℝ) : ℝ :=
  (1 / (H : ℝ)) * ‖∑ h ∈ Finset.range H, e ((h : ℝ) * θ)‖ ^ 2

/-- **T-FEJ**: Nonnegativity of the Fejér kernel. -/
theorem fejerKernel_nonneg (H : ℕ) (θ : ℝ) : 0 ≤ fejerKernel H θ := by
  unfold fejerKernel
  positivity

/-- Count of pairs `(a, b) ∈ range H × range H` with `(a : ℤ) - (b : ℤ) = h` is `H - h.natAbs`
for `|h| < H`. -/
private lemma card_sub_pairs_range {H : ℕ} {h : ℤ} (hh : h.natAbs < H) :
    ((Finset.range H ×ˢ Finset.range H).filter (fun p => (p.1 : ℤ) - (p.2 : ℤ) = h)).card =
      H - h.natAbs := by
  rcases Int.natAbs_eq h with hpos | hneg
  · -- h = k ≥ 0: pairs are (b + k, b) for b < H - k
    set k := h.natAbs
    have hbij : (Finset.range H ×ˢ Finset.range H).filter (fun p => (p.1 : ℤ) - (p.2 : ℤ) = h) =
        (Finset.range (H - k)).image (fun b => (b + k, b)) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨⟨ha, hb⟩, hsub⟩
        refine ⟨b, by omega, Prod.ext (by omega) rfl⟩
      · rintro ⟨b', hb', hpair⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
        exact ⟨⟨by omega, by omega⟩, by omega⟩
    rw [hbij, Finset.card_image_of_injective _ (fun b₁ b₂ h => (Prod.mk.inj h).2), Finset.card_range]
  · -- h = -k ≤ 0: pairs are (a, a + k) for a < H - k
    set k := h.natAbs
    have hbij : (Finset.range H ×ˢ Finset.range H).filter (fun p => (p.1 : ℤ) - (p.2 : ℤ) = h) =
        (Finset.range (H - k)).image (fun a => (a, a + k)) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨⟨ha, hb⟩, hsub⟩
        refine ⟨a, by omega, Prod.ext rfl (by omega)⟩
      · rintro ⟨a', ha', hpair⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
        exact ⟨⟨by omega, by omega⟩, by omega⟩
    rw [hbij, Finset.card_image_of_injective _ (fun a₁ a₂ h => (Prod.mk.inj h).1), Finset.card_range]

/-- **T-FEJ**: Exact Fourier expansion of the discrete Fejér kernel for `H ≥ 1`:
`F_H(θ) = ∑_{|h| < H} (1 - |h| / H) · e(h θ)`. -/
theorem fejerKernel_fourier {H : ℕ} (hH : 1 ≤ H) (θ : ℝ) :
    ((fejerKernel H θ : ℝ) : ℂ) =
      ∑ h ∈ Finset.Ioo (-(H : ℤ)) (H : ℤ),
        ((1 - (h.natAbs : ℝ) / (H : ℝ) : ℝ) : ℂ) * e ((h : ℝ) * θ) := by
  have hHpos : (H : ℝ) ≠ 0 := by positivity
  have hHposC : (H : ℂ) ≠ 0 := by exact_mod_cast hHpos
  have hnorm_sq : ((‖∑ a ∈ Finset.range H, e ((a : ℝ) * θ)‖ ^ 2 : ℝ) : ℂ) =
      ∑ p ∈ Finset.range H ×ˢ Finset.range H, e ((((p.1 : ℤ) - (p.2 : ℤ) : ℤ) : ℝ) * θ) := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj', ← Complex.star_def, star_sum,
      Finset.sum_mul_sum, Finset.sum_product]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [← e_sub]
    congr 1
    push_cast; ring
  have hgroup : ∑ p ∈ Finset.range H ×ˢ Finset.range H, e ((((p.1 : ℤ) - (p.2 : ℤ) : ℤ) : ℝ) * θ) =
      ∑ h ∈ Finset.Ioo (-(H : ℤ)) (H : ℤ),
        ((H - h.natAbs : ℕ) : ℂ) * e ((h : ℝ) * θ) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : ℕ × ℕ => (p.1 : ℤ) - (p.2 : ℤ))
      (t := Finset.Ioo (-(H : ℤ)) (H : ℤ))]
    · refine Finset.sum_congr rfl fun h hh => ?_
      have habs : h.natAbs < H := by
        simp only [Finset.mem_Ioo] at hh; omega
      have hcongr : ∑ p ∈ (Finset.range H ×ˢ Finset.range H).filter (fun p => (p.1 : ℤ) - (p.2 : ℤ) = h),
          e ((((p.1 : ℤ) - (p.2 : ℤ) : ℤ) : ℝ) * θ) =
          ∑ _p ∈ (Finset.range H ×ˢ Finset.range H).filter (fun p => (p.1 : ℤ) - (p.2 : ℤ) = h),
          e ((h : ℝ) * θ) :=
        Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.1 hp).2]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul, card_sub_pairs_range habs]
    · intro p hp
      simp only [Finset.mem_product, Finset.mem_range] at hp
      simp only [Finset.mem_Ioo]; omega
  unfold fejerKernel
  rw [Complex.ofReal_mul, hnorm_sq, hgroup, Finset.mul_sum]
  refine Finset.sum_congr rfl fun h hh => ?_
  have habs : h.natAbs < H := by simp only [Finset.mem_Ioo] at hh; omega
  rw [← mul_assoc]
  congr 1
  have hsub : ((H - h.natAbs : ℕ) : ℝ) = (H : ℝ) - (h.natAbs : ℝ) := Nat.cast_sub habs.le
  have hreal : (1 / (H : ℝ)) * ((H - h.natAbs : ℕ) : ℝ) = 1 - (h.natAbs : ℝ) / (H : ℝ) := by
    rw [hsub]; field_simp
  exact_mod_cast hreal

/-- Orthogonality of additive characters on `Finset.range q`:
for `q ≥ 1` and `h : ℤ` with `0 < h.natAbs < q`, `∑_{a < q} e(h a / q) = 0`. -/
private lemma sum_e_div_eq_zero {q : ℕ} (hq : 1 ≤ q) {h : ℤ} (h0 : h ≠ 0) (hlt : h.natAbs < q) :
    ∑ a ∈ Finset.range q, e ((h : ℝ) * ((a : ℝ) / (q : ℝ))) = 0 := by
  let z := e ((h : ℝ) / (q : ℝ))
  have hterm : ∀ a ∈ Finset.range q, e ((h : ℝ) * ((a : ℝ) / (q : ℝ))) = z ^ a := by
    intro a _
    dsimp [z]
    rw [← e_nat_mul]
    congr 1; ring
  rw [Finset.sum_congr rfl hterm]
  have hzq : z ^ q = 1 := by
    dsimp [z]
    rw [← e_nat_mul]
    have hqne : (q : ℝ) ≠ 0 := by positivity
    rw [show (q : ℝ) * ((h : ℝ) / (q : ℝ)) = (h : ℝ) by field_simp]
    exact e_int h
  have hz_ne : z ≠ 1 := by
    intro h1
    dsimp [z, e] at h1
    rw [Complex.exp_eq_one_iff] at h1
    obtain ⟨k, hk⟩ := h1
    have hpi : (2 * Real.pi * Complex.I) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hdiv : ((h : ℂ) / (q : ℂ)) = (k : ℂ) := by
      have : ((h : ℂ) / (q : ℂ)) * (2 * Real.pi * Complex.I) =
          (k : ℂ) * (2 * Real.pi * Complex.I) := by
        calc _ = 2 * Real.pi * Complex.I * (((h : ℝ) / (q : ℝ) : ℝ) : ℂ) := by push_cast; ring
          _ = (k : ℂ) * (2 * Real.pi * Complex.I) := hk
      exact mul_right_cancel₀ hpi this
    have hreal : (h : ℝ) / (q : ℝ) = (k : ℝ) := by exact_mod_cast hdiv
    have hqne : (q : ℝ) ≠ 0 := by positivity
    have hmul : (h : ℝ) = (k : ℝ) * (q : ℝ) := by
      rw [← hreal]; field_simp
    have hint : h = k * (q : ℤ) := by exact_mod_cast hmul
    have hdvd : (q : ℤ) ∣ h := ⟨k, by linarith⟩
    have hnatdvd : q ∣ h.natAbs := Int.natCast_dvd.1 hdvd
    have hle : q ≤ h.natAbs := Nat.le_of_dvd (Int.natAbs_pos.2 h0) hnatdvd
    omega
  have hgeom := geom_sum_mul z q
  rw [hzq, sub_self] at hgeom
  exact mul_right_cancel₀ (sub_ne_zero.2 hz_ne) (by simpa using hgeom)

/-- **T-FEJ**: Exact unit mass of the discrete Fejér kernel averaged over `{a / q : 0 ≤ a < q}`
for every `1 ≤ H ≤ q` (composite or prime `q`). -/
theorem fejerKernel_avg_mod {H q : ℕ} (hH : 1 ≤ H) (hHq : H ≤ q) :
    (1 / (q : ℝ)) * ∑ a ∈ Finset.range q, fejerKernel H ((a : ℝ) / (q : ℝ)) = 1 := by
  have hq : 1 ≤ q := le_trans hH hHq
  have hqpos : (q : ℝ) ≠ 0 := by positivity
  suffices hC : ((∑ a ∈ Finset.range q, fejerKernel H ((a : ℝ) / (q : ℝ)) : ℝ) : ℂ) = (q : ℂ) by
    have hR : ∑ a ∈ Finset.range q, fejerKernel H ((a : ℝ) / (q : ℝ)) = (q : ℝ) := by
      exact_mod_cast hC
    rw [hR]; field_simp
  rw [Complex.ofReal_sum]
  simp_rw [fejerKernel_fourier hH]
  rw [Finset.sum_comm]
  have h0_mem : (0 : ℤ) ∈ Finset.Ioo (-(H : ℤ)) (H : ℤ) := by
    simp only [Finset.mem_Ioo]; omega
  rw [Finset.sum_eq_single (0 : ℤ)]
  · simp [e_zero]
  · intro h hh hne
    rw [← Finset.mul_sum]
    have habs : h.natAbs < q := by
      simp only [Finset.mem_Ioo] at hh; omega
    rw [sum_e_div_eq_zero hq hne habs, mul_zero]
  · intro hnot; exact absurd h0_mem hnot

/-! ## 3. T-VDC: van der Corput / Weyl Differencing Inequality -/

/-- **T-VDC (One-step Fejér-weighted van der Corput inequality)**:
For any `T ≥ 1`, `H ≥ 1`, step `K ≥ 1`, and `Φ : ℤ → ℂ` supported on `[0, T)` (i.e. `Φ t = 0`
for `t < 0` or `T ≤ t`):
`H * ‖∑_{t ∈ [0,T)} Φ t‖^2 ≤ (T + (H - 1) K) * (∑_{t ∈ [0,T)} ‖Φ t‖^2 + 2 ∑_{r=1}^{H-1} (1 - r/H) Re ∑_{t ∈ [0,T)} Φ(t + r K) conj(Φ t))`. -/
theorem van_der_corput_one_step {T H K : ℕ} (hH : 1 ≤ H)
    (Φ : ℤ → ℂ) (hsupp : ∀ t : ℤ, (t < 0 ∨ (T : ℤ) ≤ t) → Φ t = 0) :
    (H : ℝ) * ‖∑ t ∈ Finset.Ico (0 : ℤ) (T : ℤ), Φ t‖ ^ 2 ≤
      ((T + (H - 1) * K : ℕ) : ℝ) *
        ((∑ t ∈ Finset.Ico (0 : ℤ) (T : ℤ), ‖Φ t‖ ^ 2) +
          2 * ∑ r ∈ Finset.Ico 1 H,
            (1 - (r : ℝ) / (H : ℝ)) *
              (∑ t ∈ Finset.Ico (0 : ℤ) (T : ℤ), Φ (t + (r * K : ℕ)) * star (Φ t)).re) := by
  let U : Finset ℤ := Finset.Ico (0 : ℤ) ((T + (H - 1) * K : ℕ) : ℤ)
  let I : Finset ℤ := Finset.Ico (0 : ℤ) (T : ℤ)
  have hU_card : U.card = T + (H - 1) * K := by
    dsimp [U]; rw [Int.card_Ico]; omega
  -- For every h < H, summing Φ(u - h*K) over u ∈ U equals ∑_{t ∈ I} Φ t
  have hshift : ∀ h ∈ Finset.range H,
      ∑ u ∈ U, Φ (u - ((h * K : ℕ) : ℤ)) = ∑ t ∈ I, Φ t := by
    intro h hh
    have hh_lt : h < H := Finset.mem_range.1 hh
    have hhk_le : h * K ≤ (H - 1) * K := Nat.mul_le_mul_right K (by omega)
    have hbij : ∑ u ∈ U, Φ (u - ((h * K : ℕ) : ℤ)) =
        ∑ t ∈ U.image (fun u => u - ((h * K : ℕ) : ℤ)), Φ t := by
      rw [Finset.sum_image (fun u₁ _ u₂ _ heq => by omega)]
    rw [hbij]
    symm
    refine Finset.sum_subset_zero_on_sdiff ?_ ?_ (fun _ _ => rfl)
    · intro t ht
      simp only [I, Finset.mem_Ico] at ht
      simp only [Finset.mem_image, U, Finset.mem_Ico]
      exact ⟨t + ((h * K : ℕ) : ℤ), ⟨by omega, by omega⟩, by omega⟩
    · intro t ht
      have hnot : t < 0 ∨ (T : ℤ) ≤ t := by
        have := (Finset.mem_sdiff.1 ht).2
        simp only [I, Finset.mem_Ico, not_and_or, not_le, not_lt] at this
        exact this
      exact hsupp t hnot
  -- Sum over h ∈ range H: H * S = ∑_{u ∈ U} ∑_{h < H} Φ(u - h * K)
  have hHS : (H : ℂ) * ∑ t ∈ I, Φ t = ∑ u ∈ U, ∑ h ∈ Finset.range H, Φ (u - ((h * K : ℕ) : ℤ)) := by
    rw [Finset.sum_comm]
    have : ∑ h ∈ Finset.range H, ∑ u ∈ U, Φ (u - ((h * K : ℕ) : ℤ)) =
        ∑ _h ∈ Finset.range H, ∑ t ∈ I, Φ t :=
      Finset.sum_congr rfl hshift
    rw [this, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  -- Cauchy–Schwarz on u ∈ U
  have hCS : (H : ℝ) ^ 2 * ‖∑ t ∈ I, Φ t‖ ^ 2 ≤
      ((T + (H - 1) * K : ℕ) : ℝ) * ∑ u ∈ U, ‖∑ h ∈ Finset.range H, Φ (u - ((h * K : ℕ) : ℤ))‖ ^ 2 := by
    have hnorm : (H : ℝ) * ‖∑ t ∈ I, Φ t‖ ≤ ∑ u ∈ U, ‖∑ h ∈ Finset.range H, Φ (u - ((h * K : ℕ) : ℤ))‖ := by
      calc (H : ℝ) * ‖∑ t ∈ I, Φ t‖
          = ‖(H : ℂ) * ∑ t ∈ I, Φ t‖ := by rw [norm_mul, Complex.norm_natCast]
        _ = ‖∑ u ∈ U, ∑ h ∈ Finset.range H, Φ (u - ((h * K : ℕ) : ℤ))‖ := by rw [hHS]
        _ ≤ ∑ u ∈ U, ‖∑ h ∈ Finset.range H, Φ (u - ((h * K : ℕ) : ℤ))‖ := norm_sum_le _ _
    have hsq := sq_le_sq' (by
      have h1 : 0 ≤ (H : ℝ) * ‖∑ t ∈ I, Φ t‖ := by positivity
      have h2 : 0 ≤ ∑ u ∈ U, ‖∑ h ∈ Finset.range H, Φ (u - ((h * K : ℕ) : ℤ))‖ :=
        Finset.sum_nonneg fun _ _ => norm_nonneg _
      linarith) hnorm
    rw [mul_pow] at hsq
    calc (H : ℝ) ^ 2 * ‖∑ t ∈ I, Φ t‖ ^ 2
        ≤ (∑ u ∈ U, ‖∑ h ∈ Finset.range H, Φ (u - ((h * K : ℕ) : ℤ))‖) ^ 2 := hsq
      _ ≤ (U.card : ℝ) * ∑ u ∈ U, ‖∑ h ∈ Finset.range H, Φ (u - ((h * K : ℕ) : ℤ))‖ ^ 2 :=
          sq_sum_le_card_mul_sum_sq
      _ = ((T + (H - 1) * K : ℕ) : ℝ) * _ := by rw [hU_card]
  -- Expand ∑_{u ∈ U} ‖∑_{h < H} Φ(u - h K)‖^2
  have hexpand : ∑ u ∈ U, ‖∑ h ∈ Finset.range H, Φ (u - ((h * K : ℕ) : ℤ))‖ ^ 2 =
      (H : ℝ) * ((∑ t ∈ I, ‖Φ t‖ ^ 2) +
        2 * ∑ r ∈ Finset.Ico 1 H,
          (1 - (r : ℝ) / (H : ℝ)) *
            (∑ t ∈ I, Φ (t + (r * K : ℕ)) * star (Φ t)).re) := by
    -- Inner correlation for any h₁, h₂ < H
    have hcorr : ∀ h₁ ∈ Finset.range H, ∀ h₂ ∈ Finset.range H,
        ∑ u ∈ U, Φ (u - ((h₁ * K : ℕ) : ℤ)) * star (Φ (u - ((h₂ * K : ℕ) : ℤ))) =
        ∑ t ∈ I, Φ (t + (((h₂ : ℤ) - (h₁ : ℤ)) * (K : ℤ))) * star (Φ t) := by
      intro h₁ _ h₂ hh₂
      have hh₂_lt : h₂ < H := Finset.mem_range.1 hh₂
      have hhk_le : h₂ * K ≤ (H - 1) * K := Nat.mul_le_mul_right K (by omega)
      have hbij : ∑ u ∈ U, Φ (u - ((h₁ * K : ℕ) : ℤ)) * star (Φ (u - ((h₂ * K : ℕ) : ℤ))) =
          ∑ t ∈ U.image (fun u => u - ((h₂ * K : ℕ) : ℤ)),
            Φ (t + (((h₂ : ℤ) - (h₁ : ℤ)) * (K : ℤ))) * star (Φ t) := by
        rw [Finset.sum_image (fun u₁ _ u₂ _ heq => by omega)]
        refine Finset.sum_congr rfl fun u _ => ?_
        congr 2; push_cast; ring
      rw [hbij]
      symm
      refine Finset.sum_subset_zero_on_sdiff ?_ ?_ (fun _ _ => rfl)
      · intro t ht
        simp only [I, Finset.mem_Ico] at ht
        simp only [Finset.mem_image, U, Finset.mem_Ico]
        exact ⟨t + ((h₂ * K : ℕ) : ℤ), ⟨by omega, by omega⟩, by omega⟩
      · intro t ht
        have hnot : t < 0 ∨ (T : ℤ) ≤ t := by
          have := (Finset.mem_sdiff.1 ht).2
          simp only [I, Finset.mem_Ico, not_and_or, not_le, not_lt] at this
          exact this
        rw [hsupp t hnot, star_zero, mul_zero]
    -- Rewrite LHS as real part of complex double sum
    have hlhs_re : ∑ u ∈ U, ‖∑ h ∈ Finset.range H, Φ (u - ((h * K : ℕ) : ℤ))‖ ^ 2 =
        (∑ p ∈ Finset.range H ×ˢ Finset.range H,
          ∑ u ∈ U, Φ (u - ((p.1 * K : ℕ) : ℤ)) * star (Φ (u - ((p.2 * K : ℕ) : ℤ)))).re := by
      have h1 : ∀ u ∈ U,
          (‖∑ h ∈ Finset.range H, Φ (u - ((h * K : ℕ) : ℤ))‖ ^ 2 : ℝ) =
          (∑ p ∈ Finset.range H ×ˢ Finset.range H,
            Φ (u - ((p.1 * K : ℕ) : ℤ)) * star (Φ (u - ((p.2 * K : ℕ) : ℤ)))).re := by
        intro u _
        have hsqC : ((‖∑ h ∈ Finset.range H, Φ (u - ((h * K : ℕ) : ℤ))‖ ^ 2 : ℝ) : ℂ) =
            ∑ p ∈ Finset.range H ×ˢ Finset.range H,
              Φ (u - ((p.1 * K : ℕ) : ℤ)) * star (Φ (u - ((p.2 * K : ℕ) : ℤ))) := by
          rw [Complex.ofReal_pow, ← Complex.mul_conj', ← Complex.star_def, star_sum,
            Finset.sum_mul_sum, Finset.sum_product]
        have hre := congrArg Complex.re hsqC
        rwa [Complex.ofReal_re] at hre
      rw [Finset.sum_congr rfl h1, ← Complex.re_sum, Finset.sum_comm]
    rw [hlhs_re]
    have hsub_corr : ∑ p ∈ Finset.range H ×ˢ Finset.range H,
        ∑ u ∈ U, Φ (u - ((p.1 * K : ℕ) : ℤ)) * star (Φ (u - ((p.2 * K : ℕ) : ℤ))) =
        ∑ p ∈ Finset.range H ×ˢ Finset.range H,
          ∑ t ∈ I, Φ (t + (((p.2 : ℤ) - (p.1 : ℤ)) * (K : ℤ))) * star (Φ t) :=
      Finset.sum_congr rfl fun p hp =>
        hcorr p.1 (Finset.mem_product.1 hp).1 p.2 (Finset.mem_product.1 hp).2
    rw [hsub_corr]
    -- Group pairs (h₁, h₂) by h = h₂ - h₁ ∈ Ioo (-H) H
    have hgrp : ∑ p ∈ Finset.range H ×ˢ Finset.range H,
        ∑ t ∈ I, Φ (t + (((p.2 : ℤ) - (p.1 : ℤ)) * (K : ℤ))) * star (Φ t) =
        ∑ h ∈ Finset.Ioo (-(H : ℤ)) (H : ℤ),
          ((H - h.natAbs : ℕ) : ℂ) * ∑ t ∈ I, Φ (t + h * (K : ℤ)) * star (Φ t) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : ℕ × ℕ => (p.2 : ℤ) - (p.1 : ℤ))
        (t := Finset.Ioo (-(H : ℤ)) (H : ℤ))]
      · refine Finset.sum_congr rfl fun h hh => ?_
        have habs : h.natAbs < H := by simp only [Finset.mem_Ioo] at hh; omega
        have hcongr : ∑ p ∈ (Finset.range H ×ˢ Finset.range H).filter (fun p => (p.2 : ℤ) - (p.1 : ℤ) = h),
            ∑ t ∈ I, Φ (t + (((p.2 : ℤ) - (p.1 : ℤ)) * (K : ℤ))) * star (Φ t) =
            ∑ _p ∈ (Finset.range H ×ˢ Finset.range H).filter (fun p => (p.2 : ℤ) - (p.1 : ℤ) = h),
            ∑ t ∈ I, Φ (t + h * (K : ℤ)) * star (Φ t) :=
          Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.1 hp).2]
        have hcard_swap : ((Finset.range H ×ˢ Finset.range H).filter (fun p => (p.2 : ℤ) - (p.1 : ℤ) = h)).card =
            H - h.natAbs := by
          have hsw : (Finset.range H ×ˢ Finset.range H).filter (fun p => (p.2 : ℤ) - (p.1 : ℤ) = h) =
              ((Finset.range H ×ˢ Finset.range H).filter (fun p => (p.1 : ℤ) - (p.2 : ℤ) = h)).image Prod.swap := by
            ext ⟨a, b⟩
            simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image, Prod.exists, Prod.swap_prod_mk]
            constructor
            · rintro ⟨⟨ha, hb⟩, heq⟩; exact ⟨b, a, ⟨⟨hb, ha⟩, heq⟩, rfl⟩
            · rintro ⟨b', a', ⟨⟨hb', ha'⟩, heq⟩, hpair⟩
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
              exact ⟨⟨ha', hb'⟩, heq⟩
          rw [hsw, Finset.card_image_of_injective _ Prod.swap_injective, card_sub_pairs_range habs]
        rw [hcongr, Finset.sum_const, nsmul_eq_mul, hcard_swap]
      · intro p hp
        simp only [Finset.mem_product, Finset.mem_range] at hp
        simp only [Finset.mem_Ioo]; omega
    rw [hgrp, Complex.re_sum]
    -- Split Ioo (-H) H into {0}, positive r ∈ Ico 1 H, and negative -r for r ∈ Ico 1 H
    let Pos := (Finset.Ico 1 H).image (fun r : ℕ => (r : ℤ))
    let Neg := (Finset.Ico 1 H).image (fun r : ℕ => -(r : ℤ))
    have hsplit_set : Finset.Ioo (-(H : ℤ)) (H : ℤ) = insert (0 : ℤ) (Pos ∪ Neg) := by
      ext h
      simp only [Finset.mem_Ioo, Finset.mem_insert, Finset.mem_union, Pos, Neg,
        Finset.mem_image, Finset.mem_Ico]
      constructor
      · intro ⟨hlo, hhi⟩
        rcases lt_trichotomy h 0 with hlt | rfl | hgt
        · right; right; exact ⟨h.natAbs, ⟨by omega, by omega⟩, by omega⟩
        · left; rfl
        · right; left; exact ⟨h.natAbs, ⟨by omega, by omega⟩, by omega⟩
      · rintro (rfl | ⟨r, ⟨hr1, hr2⟩, rfl⟩ | ⟨r, ⟨hr1, hr2⟩, rfl⟩) <;> omega
    have h0_not : (0 : ℤ) ∉ Pos ∪ Neg := by
      simp only [Finset.mem_union, Pos, Neg, Finset.mem_image, Finset.mem_Ico, not_or]
      constructor <;> rintro ⟨r, ⟨hr1, _⟩, heq⟩ <;> omega
    have hdisj : Disjoint Pos Neg := by
      rw [Finset.disjoint_left]
      intro h hp hn
      simp only [Pos, Neg, Finset.mem_image, Finset.mem_Ico] at hp hn
      obtain ⟨r₁, ⟨hr₁, _⟩, rfl⟩ := hp
      obtain ⟨r₂, ⟨hr₂, _⟩, heq⟩ := hn
      omega
    rw [hsplit_set, Finset.sum_insert h0_not, Finset.sum_union hdisj]
    -- Term h = 0
    have hzero : (((H - (0 : ℤ).natAbs : ℕ) : ℂ) * ∑ t ∈ I, Φ (t + (0 : ℤ) * (K : ℤ)) * star (Φ t)).re =
        (H : ℝ) * ∑ t ∈ I, ‖Φ t‖ ^ 2 := by
      simp only [Int.natAbs_zero, Nat.sub_zero, zero_mul, add_zero]
      rw [← Complex.ofReal_natCast, Complex.re_ofReal_mul]
      congr 1
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      have h1 := Complex.mul_conj' (Φ t)
      rw [← Complex.star_def] at h1
      have hre := congrArg Complex.re h1
      rw [← Complex.ofReal_pow, Complex.ofReal_re] at hre
      exact hre
    -- Term -r equals conjugate of term +r, so they have the same real part!
    have hneg_re : ∀ r ∈ Finset.Ico 1 H,
        (((H - (-(r : ℤ)).natAbs : ℕ) : ℂ) * ∑ t ∈ I, Φ (t + (-(r : ℤ)) * (K : ℤ)) * star (Φ t)).re =
        (((H - (r : ℕ) : ℕ) : ℂ) * ∑ t ∈ I, Φ (t + ((r * K : ℕ) : ℤ)) * star (Φ t)).re := by
      intro r _
      simp only [Int.natAbs_neg, Int.natAbs_natCast]
      rw [← Complex.ofReal_natCast, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
      congr 1
      have hconj : ∑ t ∈ I, Φ (t + (-(r : ℤ)) * (K : ℤ)) * star (Φ t) =
          star (∑ t ∈ I, Φ (t + ((r * K : ℕ) : ℤ)) * star (Φ t)) := by
        rw [star_sum]
        have hbij : ∑ t ∈ I, Φ (t + (-(r : ℤ)) * (K : ℤ)) * star (Φ t) =
            ∑ s ∈ I.image (fun t => t - ((r * K : ℕ) : ℤ)),
              Φ s * star (Φ (s + ((r * K : ℕ) : ℤ))) := by
          rw [Finset.sum_image (fun t₁ _ t₂ _ heq => by omega)]
          refine Finset.sum_congr rfl fun t _ => ?_
          congr 2 <;> push_cast <;> ring
        rw [hbij]
        have hsymm : ∑ s ∈ I.image (fun t => t - ((r * K : ℕ) : ℤ)),
            Φ s * star (Φ (s + ((r * K : ℕ) : ℤ))) =
            ∑ s ∈ I, Φ s * star (Φ (s + ((r * K : ℕ) : ℤ))) := by
          apply Finset.sum_bij_ne_zero (fun s _ _ => s)
          · intro s _ hne
            by_contra hnot
            simp only [I, Finset.mem_Ico, not_and_or, not_le, not_lt] at hnot
            exact hne (by rw [hsupp s hnot, zero_mul])
          · intro _ _ _ _ _ _ h; exact h
          · intro s _ hne
            refine ⟨s, ?_, hne, rfl⟩
            simp only [Finset.mem_image, I, Finset.mem_Ico]
            have hs2 : 0 ≤ s + ((r * K : ℕ) : ℤ) ∧ s + ((r * K : ℕ) : ℤ) < (T : ℤ) := by
              by_contra hnot
              simp only [not_and_or, not_le, not_lt] at hnot
              exact hne (by rw [hsupp _ hnot, star_zero, mul_zero])
            exact ⟨s + ((r * K : ℕ) : ℤ), hs2, by omega⟩
          · intro _ _ _; rfl
        rw [hsymm]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [star_mul, star_star, mul_comm]
      rw [hconj, Complex.star_def, Complex.conj_re]
    rw [hzero]
    dsimp only [Pos, Neg]
    rw [Finset.sum_image (fun a _ b _ h => by omega),
      Finset.sum_image (fun a _ b _ h => by omega)]
    rw [Finset.sum_congr rfl hneg_re]
    have hpos_eq : ∑ r ∈ Finset.Ico 1 H,
        (((H - (r : ℤ).natAbs : ℕ) : ℂ) * ∑ t ∈ I, Φ (t + (r : ℤ) * (K : ℤ)) * star (Φ t)).re =
        ∑ r ∈ Finset.Ico 1 H,
          ((H - r : ℕ) : ℝ) * (∑ t ∈ I, Φ (t + ((r * K : ℕ) : ℤ)) * star (Φ t)).re := by
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [Int.natAbs_natCast]
      rw [← Complex.ofReal_natCast, Complex.re_ofReal_mul]
      congr 1
    have hneg_eq : ∑ r ∈ Finset.Ico 1 H,
        (((H - r : ℕ) : ℂ) * ∑ t ∈ I, Φ (t + ((r * K : ℕ) : ℤ)) * star (Φ t)).re =
        ∑ r ∈ Finset.Ico 1 H,
          ((H - r : ℕ) : ℝ) * (∑ t ∈ I, Φ (t + ((r * K : ℕ) : ℤ)) * star (Φ t)).re := by
      refine Finset.sum_congr rfl fun r _ => by rw [← Complex.ofReal_natCast, Complex.re_ofReal_mul]
    rw [hpos_eq, hneg_eq]
    have hHne : (H : ℝ) ≠ 0 := by positivity
    have hfac : ∀ r ∈ Finset.Ico 1 H,
        ((H - r : ℕ) : ℝ) = (H : ℝ) * (1 - (r : ℝ) / (H : ℝ)) := by
      intro r hr
      have hrle : r ≤ H := (Finset.mem_Ico.1 hr).2.le
      rw [Nat.cast_sub hrle]; field_simp
    have hsum_eq : ∑ r ∈ Finset.Ico 1 H,
        ((H - r : ℕ) : ℝ) * (∑ t ∈ I, Φ (t + ((r * K : ℕ) : ℤ)) * star (Φ t)).re =
        (H : ℝ) * ∑ r ∈ Finset.Ico 1 H,
          (1 - (r : ℝ) / (H : ℝ)) * (∑ t ∈ I, Φ (t + ((r * K : ℕ) : ℤ)) * star (Φ t)).re := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [hfac r hr, mul_assoc]
    rw [hsum_eq]; ring
  rw [hexpand] at hCS
  have hHpos : (0 : ℝ) < (H : ℝ) := by positivity
  nlinarith

/-- **T-VDC (Norm-bounded van der Corput inequality)**:
Immediate corollary replacing `Re ∑ Φ(t + r K) conj(Φ t)` by `‖∑ Φ(t + r K) conj(Φ t)‖`,
ready for iterated Weyl differencing in D11 §5 and D12 §5. -/
theorem van_der_corput_norm {T H K : ℕ} (hH : 1 ≤ H)
    (Φ : ℤ → ℂ) (hsupp : ∀ t : ℤ, (t < 0 ∨ (T : ℤ) ≤ t) → Φ t = 0) :
    (H : ℝ) * ‖∑ t ∈ Finset.Ico (0 : ℤ) (T : ℤ), Φ t‖ ^ 2 ≤
      ((T + (H - 1) * K : ℕ) : ℝ) *
        ((∑ t ∈ Finset.Ico (0 : ℤ) (T : ℤ), ‖Φ t‖ ^ 2) +
          2 * ∑ r ∈ Finset.Ico 1 H,
            (1 - (r : ℝ) / (H : ℝ)) *
              ‖∑ t ∈ Finset.Ico (0 : ℤ) (T : ℤ), Φ (t + (r * K : ℕ)) * star (Φ t)‖) := by
  refine (van_der_corput_one_step (K := K) hH Φ hsupp).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine Finset.sum_le_sum fun r hr => ?_
  have hrle : (r : ℝ) ≤ (H : ℝ) := by exact_mod_cast (Finset.mem_Ico.1 hr).2.le
  have hHpos : (0 : ℝ) < (H : ℝ) := by positivity
  have hw : 0 ≤ 1 - (r : ℝ) / (H : ℝ) := by
    rw [sub_nonneg, div_le_one hHpos]; exact hrle
  exact mul_le_mul_of_nonneg_left (Complex.re_le_norm _) hw

end DigitSums.TierCVaughanVDC

#print axioms DigitSums.TierCVaughanVDC.vaughan_identity
#print axioms DigitSums.TierCVaughanVDC.vaughan_pointwise_gt
#print axioms DigitSums.TierCVaughanVDC.fejerKernel_nonneg
#print axioms DigitSums.TierCVaughanVDC.fejerKernel_fourier
#print axioms DigitSums.TierCVaughanVDC.fejerKernel_avg_mod
#print axioms DigitSums.TierCVaughanVDC.van_der_corput_one_step
#print axioms DigitSums.TierCVaughanVDC.van_der_corput_norm
