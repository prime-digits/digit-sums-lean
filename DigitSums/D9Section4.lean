/-
Copyright (c) 2026 Martin. All rights reserved.
Formalization of Task L021 (Paper D9 `carries_every_base.tex`, Section 4 `sec:bgr-even` and
`sec:bgr-hybrid`):
- `bgr_even_truncation_bound` (`thm:bgr-even-arcs`): `|D(u) - D_{λ₀}(u)| ≤ 2 (g - 1) μ` for all
  `g ≥ 2`, `1 ≤ u < n < g^(λ₀ + μ)`.
- `bgr_even_char_sum_wg` (`thm:bgr-even-arcs`): exact character-sum identity over `(ℤ/(g-1)ℤ)×`
  giving `((g - 1) / φ(g - 1)) * w_g(n)`.
- `bgr_even_cos_and_integral_lower` (`thm:bgr-even-arcs`): `cos(2π(g-1)β) ≥ 1/2`
  on `|β| ≤ 1/(8g)` and `(1/2) * (2 / (4 π g √L)) * exp(-1/4) ≥ 1 / (8 π g e √L)`.
- `hybrid_interior_valid_all_four` (`thm:basegR-hybrid`, Step 2(2)): every interior digit
  `1 ≤ d ≤ g - 2` admits all four carry transitions `(c_in, c_out) ∈ {0, 1}²` with digits
  `x, y ∈ {0, ..., g - 1}` satisfying `x + y + c_in = d + g * c_out`.
- `hybrid_collar_budget` & `hybrid_prime_count_from_weighted` (`thm:basegR-hybrid`, Steps 2–3):
  collar slack inequality and deduction of the unweighted prime count `g^{L - 2r₀ - m₀ - 3} / (L^{3/2} log g)`.
-/
import Mathlib

set_option autoImplicit false

namespace DigitSums.D9Section4

open Finset Real Complex

/-! ## 1. Subsection `sec:bgr-even` (`thm:bgr-even-arcs`) -/

/-- Base-`g` digit sum `s_g(n) = (Nat.digits g n).sum`. -/
def sg (g n : ℕ) : ℕ := (Nat.digits g n).sum

lemma sg_eq_mod_add_div (g : ℕ) (hg : 2 ≤ g) (n : ℕ) : sg g n = n % g + sg g (n / g) := by
  unfold sg
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · simp
  · rw [Nat.digits_def' (by omega : 1 < g) hpos, List.sum_cons]

/-- Base-`g` digit sum of `x < g^μ` is at most `(g - 1) * μ`. -/
lemma sg_le_of_lt_pow {g : ℕ} (hg : 2 ≤ g) :
    ∀ (μ x : ℕ), x < g ^ μ → sg g x ≤ (g - 1) * μ := by
  intro μ
  induction μ with
  | zero =>
    intro x hx
    have hx0 : x = 0 := by simpa using hx
    subst hx0; simp [sg]
  | succ μ ih =>
    intro x hx
    rw [sg_eq_mod_add_div g hg x]
    have hmod : x % g ≤ g - 1 := by
      have := Nat.mod_lt x (by omega : 0 < g); omega
    have hdiv : x / g < g ^ μ := by
      rw [Nat.div_lt_iff_lt_mul (by omega : 0 < g)]
      simpa [pow_succ] using hx
    have hih := ih (x / g) hdiv
    nlinarith

/-- Base-`g` digit sum splits cleanly across `g^lam`: `sg g (a + g^lam * b) = sg g a + sg g b`
for `a < g^lam`. -/
lemma sg_add_mul_pow {g : ℕ} (hg : 2 ≤ g) :
    ∀ (lam a b : ℕ), a < g ^ lam → sg g (a + g ^ lam * b) = sg g a + sg g b := by
  intro lam
  induction lam with
  | zero =>
    intro a b ha
    have ha0 : a = 0 := by simpa using ha
    subst ha0; simp [sg]
  | succ lam ih =>
    intro a b ha
    rw [sg_eq_mod_add_div g hg (a + g ^ (lam + 1) * b), sg_eq_mod_add_div g hg a]
    have hpow : g ^ (lam + 1) = g * g ^ lam := by rw [pow_succ']
    have hmod : (a + g ^ (lam + 1) * b) % g = a % g := by
      rw [hpow, mul_assoc, Nat.add_mul_mod_self_left]
    have hdiv : (a + g ^ (lam + 1) * b) / g = a / g + g ^ lam * b := by
      rw [hpow, mul_assoc, Nat.add_mul_div_left _ _ (by omega : 0 < g)]
    have ha_div : a / g < g ^ lam := by
      rw [Nat.div_lt_iff_lt_mul (by omega : 0 < g)]
      simpa [pow_succ] using ha
    rw [hmod, hdiv, ih (a / g) b ha_div]
    ring

/-- **Paper: D9 §4.9, proof of Theorem `thm:bgr-even-arcs` (truncation bound)**:
For every `g ≥ 2`, `lam0, μ : ℕ`, `n < g ^ (lam0 + μ)`, and `u < n`:
with `D(u) = s_g(u) - s_g(n - u)` and
`D_{λ₀}(u) = s_g(u mod g^{λ₀}) - s_g((n - u) mod g^{λ₀})`, we have
`|D(u) - D_{λ₀}(u)| ≤ 2 * (g - 1) * μ`. -/
theorem bgr_even_truncation_bound {g lam0 μ n u : ℕ} (hg : 2 ≤ g)
    (hn : n < g ^ (lam0 + μ)) (hu : u < n) :
    let Q := g ^ lam0
    let D : ℤ := (sg g u : ℤ) - (sg g (n - u) : ℤ)
    let Dlam : ℤ := (sg g (u % Q) : ℤ) - (sg g ((n - u) % Q) : ℤ)
    |D - Dlam| ≤ (2 * (g - 1) * μ : ℤ) := by
  intro Q D Dlam
  have hQ_pos : 0 < Q := pow_pos (by omega : 0 < g) lam0
  have hu_split : u = u % Q + Q * (u / Q) := by
    have := Nat.div_add_mod u Q; linarith
  have hnu_split : n - u = (n - u) % Q + Q * ((n - u) / Q) := by
    have := Nat.div_add_mod (n - u) Q; linarith
  have hsu : sg g u = sg g (u % Q) + sg g (u / Q) := by
    conv_lhs => rw [hu_split]
    exact sg_add_mul_pow hg lam0 (u % Q) (u / Q) (Nat.mod_lt u hQ_pos)
  have hsnu : sg g (n - u) = sg g ((n - u) % Q) + sg g ((n - u) / Q) := by
    conv_lhs => rw [hnu_split]
    exact sg_add_mul_pow hg lam0 ((n - u) % Q) ((n - u) / Q) (Nat.mod_lt (n - u) hQ_pos)
  have hu_div : u / Q < g ^ μ := by
    rw [Nat.div_lt_iff_lt_mul hQ_pos]
    calc u < n := hu
      _ < g ^ (lam0 + μ) := hn
      _ = g ^ μ * Q := by dsimp [Q]; rw [pow_add, mul_comm]
  have hnu_div : (n - u) / Q < g ^ μ := by
    rw [Nat.div_lt_iff_lt_mul hQ_pos]
    calc n - u ≤ n := Nat.sub_le n u
      _ < g ^ (lam0 + μ) := hn
      _ = g ^ μ * Q := by dsimp [Q]; rw [pow_add, mul_comm]
  have h1 : sg g (u / Q) ≤ (g - 1) * μ := sg_le_of_lt_pow hg μ (u / Q) hu_div
  have h2 : sg g ((n - u) / Q) ≤ (g - 1) * μ := sg_le_of_lt_pow hg μ ((n - u) / Q) hnu_div
  have hdiff : D - Dlam = (sg g (u / Q) : ℤ) - (sg g ((n - u) / Q) : ℤ) := by
    dsimp [D, Dlam]; rw [hsu, hsnu]; push_cast; ring
  rw [hdiff, abs_le]
  have h1z : (sg g (u / Q) : ℤ) ≤ ((g - 1) * μ : ℕ) := by exact_mod_cast h1
  have h2z : (sg g ((n - u) / Q) : ℤ) ≤ ((g - 1) * μ : ℕ) := by exact_mod_cast h2
  have h01 : (0 : ℤ) ≤ (sg g (u / Q) : ℤ) := Nat.cast_nonneg _
  have h02 : (0 : ℤ) ≤ (sg g ((n - u) / Q) : ℤ) := Nat.cast_nonneg _
  have hcast : (((g - 1) * μ : ℕ) : ℤ) = ((g : ℤ) - 1) * (μ : ℤ) := by
    push_cast [Nat.cast_sub (show 1 ≤ g by omega)]; ring
  rw [hcast] at h1z h2z
  constructor <;> linarith

/-- Standard complex exponential `e(t) = exp(2πi t)`. -/
noncomputable def eC (t : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * t)

/-- Finite geometric orthogonality on `ℤ / mℤ`:
`∑_{k=0}^{m-1} e(k r / m) = m` if `m ∣ r`, and `0` otherwise. -/
lemma sum_eC_mod (m : ℕ) (hm : 1 ≤ m) (r : ℤ) :
    ∑ k ∈ Finset.range m, eC ((k : ℝ) * (r : ℝ) / (m : ℝ)) =
      if (m : ℤ) ∣ r then (m : ℂ) else 0 := by
  set ω : ℂ := eC ((r : ℝ) / (m : ℝ))
  have hpow : ∀ k : ℕ, eC ((k : ℝ) * (r : ℝ) / (m : ℝ)) = ω ^ k := by
    intro k
    unfold ω eC
    rw [← Complex.exp_natCast_mul]
    congr 1; push_cast; ring
  simp_rw [hpow]
  by_cases hdvd : (m : ℤ) ∣ r
  · rw [if_pos hdvd]
    obtain ⟨c, hc⟩ := hdvd
    have hω1 : ω = 1 := by
      unfold ω eC
      have harg : (r : ℝ) / (m : ℝ) = (c : ℝ) := by
        have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
        rw [div_eq_iff hm0]; exact_mod_cast hc.trans (mul_comm _ _)
      rw [harg, Complex.ofReal_intCast]
      have h2pi : 2 * ↑Real.pi * Complex.I * (c : ℂ) = (c : ℂ) * (2 * ↑Real.pi * Complex.I) := by ring
      rw [h2pi, Complex.exp_int_mul_two_pi_mul_I]
    simp [hω1]
  · rw [if_neg hdvd]
    have hωne : ω ≠ 1 := by
      intro h1
      unfold ω eC at h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨c, hc⟩ := h1
      have hre : (r : ℝ) / (m : ℝ) = (c : ℝ) := by
        have hI : (2 * ↑Real.pi * Complex.I : ℂ) ≠ 0 := by
          simp [Real.pi_ne_zero, Complex.I_ne_zero]
        have hmul : (2 * ↑Real.pi * Complex.I : ℂ) * (((r : ℝ) / (m : ℝ) : ℝ) : ℂ) =
            (2 * ↑Real.pi * Complex.I : ℂ) * (c : ℂ) := by
          rw [hc]; ring
        have heq := mul_left_cancel₀ hI hmul
        exact_mod_cast heq
      have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
      have hrc : (r : ℝ) = (m : ℝ) * (c : ℝ) := by
        have := (div_eq_iff hm0).mp hre; linarith
      have hrcZ : r = (m : ℤ) * c := by exact_mod_cast hrc
      exact hdvd ⟨c, hrcZ⟩
    have hgeom := geom_sum_eq hωne m
    rw [hgeom]
    have hωm : ω ^ m = 1 := by
      unfold ω eC
      rw [← Complex.exp_natCast_mul]
      have harg : (m : ℂ) * (2 * ↑Real.pi * Complex.I * ↑((r : ℝ) / (m : ℝ))) =
          (r : ℤ) * (2 * ↑Real.pi * Complex.I) := by
        push_cast
        have : (m : ℂ) * ((r : ℂ) / (m : ℂ)) = (r : ℂ) := by
          have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
          field_simp [hmC]
        calc (m : ℂ) * (2 * ↑Real.pi * Complex.I * ((r : ℂ) / (m : ℂ)))
            = 2 * ↑Real.pi * Complex.I * ((m : ℂ) * ((r : ℂ) / (m : ℂ))) := by ring
          _ = 2 * ↑Real.pi * Complex.I * (r : ℂ) := by rw [this]
          _ = (r : ℂ) * (2 * ↑Real.pi * Complex.I) := by ring
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    rw [hωm, sub_self, zero_div]

/-- Number of reduced residues `a ∈ [0, g - 1)` coprime to `g - 1` with `2 a ≡ n (mod g - 1)`. -/
def wgCount (g n : ℕ) : ℕ :=
  ((Finset.range (g - 1)).filter (fun a => Nat.Coprime a (g - 1) ∧ (2 * a) % (g - 1) = n % (g - 1))).card

/-- **Paper: D9 §4.9, proof of Theorem `thm:bgr-even-arcs` (CRT character-sum identity)**:
`(1 / φ(g - 1)) * ∑_{a < g-1, gcd(a, g-1)=1} ∑_{k=0}^{g-2} e(k (2a - n) / (g - 1)) = ((g - 1) / φ(g - 1)) * w_g(n)`. -/
theorem bgr_even_char_sum_wg {g : ℕ} (hg : 2 ≤ g) (n : ℕ) :
    let m := g - 1
    let units := (Finset.range m).filter (fun a => Nat.Coprime a m)
    ((Nat.totient m : ℂ))⁻¹ *
      ∑ a ∈ units, ∑ k ∈ Finset.range m, eC ((k : ℝ) * (((2 * a : ℤ) - (n : ℤ) : ℤ) : ℝ) / (m : ℝ)) =
      ((m : ℂ) / (Nat.totient m : ℂ)) * (wgCount g n : ℂ) := by
  intro m units
  have hm : 1 ≤ m := by omega
  have hinner : ∀ a ∈ units,
      ∑ k ∈ Finset.range m, eC ((k : ℝ) * (((2 * a : ℤ) - (n : ℤ) : ℤ) : ℝ) / (m : ℝ)) =
        if (2 * a) % m = n % m then (m : ℂ) else 0 := by
    intro a _
    rw [sum_eC_mod m hm ((2 * a : ℤ) - (n : ℤ))]
    have hiff : (m : ℤ) ∣ ((2 * a : ℤ) - (n : ℤ)) ↔ (2 * a) % m = n % m := by
      rw [← Int.modEq_iff_dvd]
      have hmod : (n : ℤ) ≡ (2 * a : ℤ) [ZMOD (m : ℤ)] ↔ n ≡ 2 * a [MOD m] := by
        exact_mod_cast Int.natCast_modEq_iff (a := n) (b := 2 * a) (n := m)
      rw [hmod]
      exact eq_comm
    by_cases h : (m : ℤ) ∣ ((2 * a : ℤ) - (n : ℤ))
    · rw [if_pos h, if_pos (hiff.mp h)]
    · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h'))]
  rw [Finset.sum_congr rfl hinner]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have hfilt : units.filter (fun a => (2 * a) % m = n % m) =
      (Finset.range (g - 1)).filter (fun a => Nat.Coprime a (g - 1) ∧ (2 * a) % (g - 1) = n % (g - 1)) := by
    ext a; simp only [units, m, Finset.mem_filter]; tauto
  rw [hfilt]
  change ((Nat.totient m : ℂ))⁻¹ * ((wgCount g n : ℂ) * (m : ℂ)) =
    ((m : ℂ) / (Nat.totient m : ℂ)) * (wgCount g n : ℂ)
  ring

/-- **Paper: D9 §4.9, proof of Theorem `thm:bgr-even-arcs` (cosine and integral lower bounds)**:
1. For `g ≥ 2` and `|β| ≤ 1 / (8 g)`, `cos(2 π (g - 1) β) ≥ 1 / 2`.
2. For `g ≥ 2` and `L ≥ 1`, `(1 / 2) * (2 / (4 π g √L)) * exp(-1 / 4) ≥ 1 / (8 π g e √L)`. -/
theorem bgr_even_cos_and_integral_lower {g : ℕ} (hg : 2 ≤ g) :
    (∀ β : ℝ, |β| ≤ 1 / (8 * (g : ℝ)) → (1 / 2 : ℝ) ≤ Real.cos (2 * Real.pi * ((g : ℝ) - 1) * β)) ∧
    (∀ L : ℝ, 1 ≤ L →
      1 / (8 * Real.pi * (g : ℝ) * Real.exp 1 * Real.sqrt L) ≤
        (1 / 2 : ℝ) * (2 / (4 * Real.pi * (g : ℝ) * Real.sqrt L)) * Real.exp (-(1 / 4 : ℝ))) := by
  have hgR : (2 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg
  have hg_pos : (0 : ℝ) < (g : ℝ) := by linarith
  have hg1_nn : (0 : ℝ) ≤ (g : ℝ) - 1 := by linarith
  constructor
  · intro β hβ
    have hcoeff_nn : 0 ≤ 2 * Real.pi * ((g : ℝ) - 1) := by positivity
    have habs : |2 * Real.pi * ((g : ℝ) - 1) * β| ≤ Real.pi / 3 := by
      have h1 : |2 * Real.pi * ((g : ℝ) - 1) * β| = 2 * Real.pi * ((g : ℝ) - 1) * |β| := by
        rw [abs_mul, abs_of_nonneg hcoeff_nn]
      rw [h1]
      have h2 : 2 * Real.pi * ((g : ℝ) - 1) * |β| ≤ 2 * Real.pi * ((g : ℝ) - 1) * (1 / (8 * (g : ℝ))) :=
        mul_le_mul_of_nonneg_left hβ hcoeff_nn
      have h3 : 2 * Real.pi * ((g : ℝ) - 1) * (1 / (8 * (g : ℝ))) ≤ Real.pi / 4 := by
        have hlt : ((g : ℝ) - 1) / (g : ℝ) ≤ 1 := by
          rw [div_le_one hg_pos]; linarith
        have heq : 2 * Real.pi * ((g : ℝ) - 1) * (1 / (8 * (g : ℝ))) = (Real.pi / 4) * (((g : ℝ) - 1) / (g : ℝ)) := by
          field_simp [hg_pos.ne']; ring
        rw [heq]
        nlinarith [Real.pi_pos]
      linarith [Real.pi_pos]
    have hcos_eq : Real.cos (2 * Real.pi * ((g : ℝ) - 1) * β) =
        Real.cos |2 * Real.pi * ((g : ℝ) - 1) * β| := (Real.cos_abs _).symm
    rw [hcos_eq]
    calc (1 / 2 : ℝ) = Real.cos (Real.pi / 3) := Real.cos_pi_div_three.symm
      _ ≤ Real.cos |2 * Real.pi * ((g : ℝ) - 1) * β| :=
          Real.antitoneOn_cos ⟨by positivity, by linarith [Real.pi_pos]⟩
            ⟨by positivity, by linarith [Real.pi_pos]⟩ habs
  · intro L hL
    have hsqrt : 0 < Real.sqrt L := Real.sqrt_pos.mpr (by linarith)
    have hexp : Real.exp (-1 : ℝ) ≤ Real.exp (-(1 / 4 : ℝ)) := Real.exp_le_exp.mpr (by norm_num)
    have hpi : 0 < Real.pi := Real.pi_pos
    have hrew1 : 1 / (8 * Real.pi * (g : ℝ) * Real.exp 1 * Real.sqrt L) =
        (1 / (8 * Real.pi * (g : ℝ) * Real.sqrt L)) * Real.exp (-1 : ℝ) := by
      rw [Real.exp_neg]; field_simp [hpi.ne', hg_pos.ne', hsqrt.ne', (Real.exp_pos 1).ne']
    have hrew2 : (1 / 2 : ℝ) * (2 / (4 * Real.pi * (g : ℝ) * Real.sqrt L)) * Real.exp (-(1 / 4 : ℝ)) =
        (2 / (8 * Real.pi * (g : ℝ) * Real.sqrt L)) * Real.exp (-(1 / 4 : ℝ)) := by
      field_simp [hpi.ne', hg_pos.ne', hsqrt.ne']; ring
    rw [hrew1, hrew2]
    have hcoeff : 1 / (8 * Real.pi * (g : ℝ) * Real.sqrt L) ≤
        2 / (8 * Real.pi * (g : ℝ) * Real.sqrt L) := by
      apply div_le_div_of_nonneg_right (by norm_num) (by positivity)
    exact mul_le_mul hcoeff hexp (Real.exp_pos _).le (by positivity)

/-! ## 2. Subsection `sec:bgr-hybrid` (`thm:basegR-hybrid`) -/

/-- **Paper: D9 §4.12, proof of Theorem `thm:basegR-hybrid` (Step 2(2), interior digit absorption)**:
For every base `g ≥ 3`, every interior digit `1 ≤ d ≤ g - 2`, and every carry pair
`(c_in, c_out) ∈ {0, 1}²`, there exist digits `x, y ∈ {0, ..., g - 1}` with
`x + y + c_in = d + g * c_out`. -/
theorem hybrid_interior_valid_all_four {g d c_in c_out : ℕ} (hg : 3 ≤ g)
    (hd1 : 1 ≤ d) (hd2 : d ≤ g - 2) (hc1 : c_in ≤ 1) (hc2 : c_out ≤ 1) :
    ∃ x y : ℕ, x < g ∧ y < g ∧ x + y + c_in = d + g * c_out := by
  interval_cases c_out
  · refine ⟨d - c_in, 0, by omega, by omega, by omega⟩
  · refine ⟨g - 1, d + 1 - c_in, by omega, by omega, by omega⟩

/-- **Paper: D9 §4.12, proof of Theorem `thm:basegR-hybrid` (Step 2 collar budget)**:
If `L ≥ 3 r + m + 3` and `|W| ≤ 2 r + m + 2`, then `(g - 1) * (L - |W|) ≥ (g - 1) * (r + 1)`. -/
theorem hybrid_collar_budget {g L W r m : ℕ} (hL : 3 * r + m + 3 ≤ L) (hW : W ≤ 2 * r + m + 2) :
    (g - 1) * (r + 1) ≤ (g - 1) * (L - W) :=
  Nat.mul_le_mul_left (g - 1) (by omega)

/-- **Paper: D9 §4.12, Theorem `thm:basegR-hybrid` (unweighted prime count from weighted sum)**:
For `g ≥ 2`, `L ≥ 1`, `n ≤ g^L`, and any finite set `S` of primes `< n` with
`∑ p ∈ S, Real.log p ≥ B / √L`, we have `(S.card : ℝ) ≥ B / (L^{3/2} * Real.log g)`. -/
theorem hybrid_prime_count_from_weighted {g L n : ℕ} (hg : 2 ≤ g) (hL : 1 ≤ L) (hn : n ≤ g ^ L)
    (S : Finset ℕ) (hS : ∀ p ∈ S, p < n) {B : ℝ}
    (hsum : B / Real.sqrt (L : ℝ) ≤ ∑ p ∈ S, Real.log (p : ℝ)) :
    B / ((L : ℝ) ^ (3 / 2 : ℝ) * Real.log (g : ℝ)) ≤ (S.card : ℝ) := by
  have hg1 : (1 : ℝ) < (g : ℝ) := by exact_mod_cast (show 1 < g by omega)
  have hlogg : 0 < Real.log (g : ℝ) := Real.log_pos hg1
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hsqrt_pos : 0 < Real.sqrt (L : ℝ) := Real.sqrt_pos.mpr hL_pos
  have hupper : ∑ p ∈ S, Real.log (p : ℝ) ≤ (S.card : ℝ) * ((L : ℝ) * Real.log (g : ℝ)) := by
    calc ∑ p ∈ S, Real.log (p : ℝ)
        ≤ ∑ _p ∈ S, ((L : ℝ) * Real.log (g : ℝ)) := by
          refine Finset.sum_le_sum fun p hp => ?_
          by_cases hp0 : p = 0
          · subst hp0; simp; positivity
          · have hplt : (p : ℝ) ≤ (g : ℝ) ^ L := by
              have : p ≤ g ^ L := le_trans (hS p hp).le hn
              exact_mod_cast this
            calc Real.log (p : ℝ) ≤ Real.log ((g : ℝ) ^ L) :=
                  Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hp0) hplt
              _ = (L : ℝ) * Real.log (g : ℝ) := Real.log_pow (g : ℝ) L
      _ = (S.card : ℝ) * ((L : ℝ) * Real.log (g : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hL32 : (L : ℝ) ^ (3 / 2 : ℝ) = (L : ℝ) * Real.sqrt (L : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hL_pos.le (by norm_num)]
    norm_num
  rw [hL32, div_le_iff₀ (by positivity)]
  have hmul : B ≤ (S.card : ℝ) * ((L : ℝ) * Real.log (g : ℝ)) * Real.sqrt (L : ℝ) := by
    have := (div_le_iff₀ hsqrt_pos).mp (le_trans hsum hupper)
    linarith
  linarith

#print axioms bgr_even_truncation_bound
#print axioms bgr_even_char_sum_wg
#print axioms bgr_even_cos_and_integral_lower
#print axioms hybrid_interior_valid_all_four
#print axioms hybrid_collar_budget
#print axioms hybrid_prime_count_from_weighted

end DigitSums.D9Section4
