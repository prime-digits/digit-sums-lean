import DigitSums.UstarTools

/-!
# Theorem U* (MU26), package U4: Lemma 11* and Lemma 10*

Source: `notes/round4-2026-11-25/lean-ledger/ustar/W0c-L11-MR10-full.tex`, §2
(Lemma 11*, Steps 1–8, Corollary L10*, Remark L11hyp), and
`notes/round4-2026-11-25/lean-ledger/ustar/W0b-L9-P4b-full.tex`, §4.2 (Hypothesis H:L11 and
Lemma 10*). Only `q = 2`.

Main results (no hypotheses beyond the class `𝓕(C, γ)`: `C ≥ 1`, `γ` monotone, `f` unimodular,
`CarryConst C f`, `InF γ 10 f`):
* `lemma11`: (L11*) with constant `18C`; `lemma11_36`: the `36C` form for `μ₂ - μ₁ ≥ 4`.
* `corL10`: Corollary L10* (W0c Cor. 2.2).
* `HypL11`, `hypL11_holds`: W0b's Hypothesis H:L11 (`K₁₁ = 36`) as a `Prop`, and its proof.
* `remark_L11hyp`: Remark L11hyp ((77) and (94) give (a), (b), `μ₂ - μ₁ = 4ρ`).
* `lemma10`: Lemma 10* ((78*)) in W0b's form; `lemma10_lam0`: (78*) at `λ₀ = 2ρ + 2ρ'` under
  `ρ ≥ 2`, `μ ≤ 15ρ + 14` in place of (77) (W0b Remark 4.6).

Proof map (W0c §2): Step 1/3 `gfun_eq`, `ghat_add_of_eq`; Step 2 (96*) `card_exc_le` (both cases,
the edge case `ρ₃ = Λ` by `f_{μ₂} = f` on `[0, 2^{μ₂})`); Step 4 `G1_form`, `fourier_inv`;
Step 5 `cbound` (with `inner_bound`, `minsum_le` = (W.3)); Step 6 `G1_abstract`; Step 7 `G2_bound`;
Step 8 inside `lemma11` (`ρ₃ = ⌊e⌋`, case `e < 1` by (92)).

The condition `λ ≤ (4/5)(μ₂ - μ₀)` is written `5λ ≤ 4(μ₂ - μ₀)` and (94) as
`μ₂ - μ₀ ≤ 3λ ∧ 5λ ≤ 4(μ₂ - μ₀)` (equivalent over `ℕ`). `G_{μ₀,μ₂-μ₀}` is
`ghat (μ₂ - μ₀) (fun u => fmu12 f μ₁ μ₂ (u * 2^μ₀))`.

Status: Lean-checked (kernel); statement fidelity not yet refereed.
-/

namespace DigitSums.UstarLemma11

open Finset Real DigitSums DigitSums.UstarDefs DigitSums.UstarTools ComplexConjugate

/-! ## Auxiliary facts -/

/-- Splitting a range of length `a * b` into `b` blocks of length `a`. -/
theorem sum_range_mul_split {M : Type*} [AddCommMonoid M] (F : ℕ → M) (a b : ℕ) :
    ∑ x ∈ range (a * b), F x = ∑ i ∈ range b, ∑ j ∈ range a, F (a * i + j) := by
  induction b with
  | zero => simp
  | succ b ih => rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ]

/-- Fourier inversion on `ℤ/N` (W0c Lemma 1.1(c)). -/
theorem fourier_inv {N : ℕ} (hN : 0 < N) (φ : ℕ → ℂ) {n : ℕ} (hn : n < N) :
    φ n = ∑ l ∈ range N, ((N : ℂ)⁻¹ * ∑ u ∈ range N, φ u * ee (-((u : ℝ) * l / N))) *
      ee ((n : ℝ) * l / N) := by
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  simp only [mul_sum, sum_mul]
  rw [sum_comm]
  have : ∀ u ∈ range N, ∑ l ∈ range N, (N : ℂ)⁻¹ * (φ u * ee (-((u : ℝ) * l / N))) *
      ee ((n : ℝ) * l / N) = (N : ℂ)⁻¹ * φ u * (if u = n then (N : ℂ) else 0) := by
    intro u hu
    rw [← orth_range hN (mem_range.1 hu) hn, mul_sum]
    refine sum_congr rfl (fun l _ => ?_)
    have : ee (-((u : ℝ) * l / N)) * ee ((n : ℝ) * l / N) =
        ee ((l : ℝ) * (((n : ℤ) - u : ℤ) : ℝ) / N) := by
      rw [← ee_add]; congr 1; push_cast; ring
    rw [← this]; ring
  rw [sum_congr rfl this]
  simp only [mul_ite, mul_zero]
  rw [sum_ite_eq' (range N) n, ite_eq_left (mem_range.2 hn)]
  field_simp

/-- (G) over `0 ≤ u < N`. -/
theorem geom_range_le (N : ℕ) (ξ : ℝ) :
    ‖∑ u ∈ range N, ee ((u : ℝ) * ξ)‖ ≤ minSin N ξ := by
  have hsum : ∑ u ∈ range N, ee ((u : ℝ) * ξ) = ∑ w ∈ range N, ee ξ ^ w := by
    refine sum_congr rfl (fun u _ => ee_mul_nat u ξ)
  rw [hsum]
  have htriv : ‖∑ w ∈ range N, ee ξ ^ w‖ ≤ N := by
    calc ‖∑ w ∈ range N, ee ξ ^ w‖ ≤ ∑ w ∈ range N, ‖ee ξ ^ w‖ := norm_sum_le _ _
      _ = N := by simp [norm_pow, norm_ee]
  unfold minSin
  split_ifs with hs
  · exact htriv
  · refine le_min htriv ?_
    have hne : ee ξ ≠ 1 := by
      intro h
      have := norm_ee_sub_one ξ
      rw [h, sub_self, norm_zero] at this
      exact hs (abs_eq_zero.1 (by linarith))
    have := norm_geom_le (norm_ee ξ) hne N
    rw [norm_ee_sub_one] at this
    calc ‖∑ w ∈ range N, ee ξ ^ w‖ ≤ 2 / (2 * |Real.sin (π * ξ)|) := this
      _ = |Real.sin (π * ξ)|⁻¹ := by field_simp

theorem minSin_add_int (U ξ : ℝ) (j : ℤ) : minSin U (ξ + j) = minSin U ξ := by
  have h : Real.sin (π * (ξ + j)) = (-1) ^ j * Real.sin (π * ξ) := by
    rw [show π * (ξ + j) = π * ξ + j * π by ring, Real.sin_add_int_mul_pi]
  have ha : |Real.sin (π * (ξ + j))| = |Real.sin (π * ξ)| := by
    rw [h, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
  have hz : Real.sin (π * (ξ + j)) = 0 ↔ Real.sin (π * ξ) = 0 := by
    rw [← abs_eq_zero, ha, abs_eq_zero]
  unfold minSin
  simp only [hz, ha]

theorem minSin_one_sub (U ξ : ℝ) : minSin U (1 - ξ) = minSin U ξ := by
  unfold minSin
  rw [show π * (1 - ξ) = π - π * ξ by ring, Real.sin_pi_sub]

/-- Jordan: for `1 ≤ ℓ ≤ M`, `min(N, |sin(πℓ/(2M))|⁻¹) ≤ M/ℓ`. -/
theorem minSin_le_jordan (N : ℝ) {M ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hℓM : ℓ ≤ M) :
    minSin N ((ℓ : ℝ) / (2 * M)) ≤ M / ℓ := by
  have hM : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hl : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  have hlM : (ℓ : ℝ) ≤ M := by exact_mod_cast hℓM
  set y := π * ((ℓ : ℝ) / (2 * M)) with hy
  have hy0 : 0 ≤ y := by positivity
  have hy1 : y ≤ π / 2 := by
    rw [hy]
    have : (ℓ : ℝ) / (2 * M) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    nlinarith [Real.pi_pos]
  have hj := E5_jordan hy0 hy1
  have hsy : 2 * y / π = ℓ / M := by
    rw [hy]; field_simp
  rw [hsy] at hj
  have hpos : 0 < Real.sin y := lt_of_lt_of_le (by positivity) hj
  unfold minSin
  rw [← hy]
  simp only [hpos.ne', ↓reduceIte]
  rw [abs_of_pos hpos]
  refine (min_le_right _ _).trans ?_
  rw [inv_le_comm₀ hpos (by positivity), inv_div]
  exact hj

/-- (W.3): `Σ_{0 ≤ ℓ < P} min(N₁, |sin(πℓ/P)|⁻¹) ≤ P (1 + log P)` for `P = 2M`, `N₁ ≤ M`. -/
theorem minsum_le {N : ℝ} {M : ℕ} (hM : 1 ≤ M) (hN : N ≤ M) (hN0 : 0 ≤ N) :
    ∑ l ∈ range (2 * M), minSin N ((l : ℝ) / ((2 * M : ℕ) : ℝ)) ≤
      ((2 * M : ℕ) : ℝ) * (1 + Real.log ((2 * M : ℕ) : ℝ)) := by
  set h : ℕ → ℝ := fun l => minSin N ((l : ℝ) / ((2 * M : ℕ) : ℝ)) with hh
  have hMR : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hnn : ∀ l, 0 ≤ h l := fun l => minSin_nonneg hN0 _
  have hsplit : 2 * M = (M + 1) + (M - 1) := by omega
  have hrefl : ∀ l ∈ range (M - 1), h ((M + 1) + l) = h (M - 1 - 1 - l + 1) := by
    intro l hl
    have hl' := mem_range.1 hl
    simp only [hh]
    rw [← minSin_one_sub]
    congr 1
    have e : ((M - 1 - 1 - l + 1 : ℕ) : ℝ) = (M : ℝ) - 1 - l := by
      rw [show M - 1 - 1 - l + 1 = M - 1 - l by omega]; push_cast [show l ≤ M - 1 by omega,
        show 1 ≤ M by omega]; ring
    rw [e]; push_cast; field_simp; ring
  have hjord : ∀ l ∈ range M, h (l + 1) ≤ M / ((l : ℝ) + 1) := by
    intro l hl
    have := minSin_le_jordan N (M := M) (ℓ := l + 1) (by omega) (by have := mem_range.1 hl; omega)
    simp only [hh]; push_cast at this ⊢; exact this
  have hharm : ∑ l ∈ range M, (1 : ℝ) / ((l : ℝ) + 1) ≤ 1 + Real.log M := by
    have := harmonic_le_one_add_log M
    have e : ((harmonic M : ℚ) : ℝ) = ∑ l ∈ range M, (1 : ℝ) / ((l : ℝ) + 1) := by
      simp [harmonic]
    rw [e] at this; exact this
  have h0 : h 0 ≤ M := by simp only [hh]; exact (minSin_le _ _).trans hN
  calc ∑ l ∈ range (2 * M), h l
      = ∑ l ∈ range (M + 1), h l + ∑ l ∈ range (M - 1), h ((M + 1) + l) := by
        rw [hsplit, sum_range_add]
    _ = h 0 + ∑ l ∈ range M, h (l + 1) + ∑ l ∈ range (M - 1), h (l + 1) := by
        rw [sum_range_succ', add_comm (∑ l ∈ range M, h (l + 1)) (h 0), sum_congr rfl hrefl,
          sum_range_reflect (fun l => h (l + 1)) (M - 1)]
    _ ≤ h 0 + ∑ l ∈ range M, h (l + 1) + ∑ l ∈ range M, h (l + 1) := by
        gcongr
        · exact fun _ _ _ => hnn _
        · omega
    _ ≤ M + ∑ l ∈ range M, (M : ℝ) / ((l : ℝ) + 1) + ∑ l ∈ range M, (M : ℝ) / ((l : ℝ) + 1) := by
        gcongr with l hl l hl
        · exact hjord l hl
        · exact hjord l hl
    _ = M + 2 * M * ∑ l ∈ range M, (1 : ℝ) / ((l : ℝ) + 1) := by
        rw [mul_sum, add_assoc, ← sum_add_distrib]
        congr 1
        refine sum_congr rfl (fun l _ => ?_)
        have : (0 : ℝ) < (l : ℝ) + 1 := by positivity
        field_simp; ring
    _ ≤ M + 2 * M * (1 + Real.log M) := by gcongr
    _ ≤ ((2 * M : ℕ) : ℝ) * (1 + Real.log ((2 * M : ℕ) : ℝ)) := by
        push_cast
        rw [Real.log_mul (by norm_num) (by positivity)]
        have := Real.log_two_gt_d9
        nlinarith

/-- (W.3) in power form: `Σ_{ℓ < 2^{k+1}} min(N, |sin(πℓ/2^{k+1})|⁻¹) ≤ 2^{k+1}(1 + log 2^{k+1})`
for `0 ≤ N ≤ 2^k`. -/
theorem minsum_pow (k : ℕ) {N : ℝ} (hN0 : 0 ≤ N) (hN : N ≤ 2 ^ k) :
    ∑ l ∈ range (2 ^ (k + 1)), minSin N ((l : ℝ) / (2 : ℝ) ^ (k + 1)) ≤
      (2 : ℝ) ^ (k + 1) * (1 + Real.log ((2 : ℝ) ^ (k + 1))) := by
  have h := minsum_le (M := 2 ^ k) (Nat.one_le_two_pow) (by exact_mod_cast hN) hN0
  have e1 : 2 * 2 ^ k = 2 ^ (k + 1) := by rw [pow_succ]; ring
  have e2 : ((2 * 2 ^ k : ℕ) : ℝ) = (2 : ℝ) ^ (k + 1) := by push_cast; rw [pow_succ]; ring
  rw [e2, e1] at h
  exact h

/-! ## Step 5 of Lemma 11*: the bound for `c_λ` -/

/-- `φ(n) = f(n 2^{μ₀}) e(-n s)`. -/
noncomputable def phi (f : ℕ → ℂ) (μ₀ : ℕ) (s : ℝ) (n : ℕ) : ℂ := f (n * 2 ^ μ₀) * ee (-((n : ℝ) * s))

theorem two_rpow_split (ρ d : ℕ) (g : ℝ) :
    (2 : ℝ) ^ ((ρ : ℝ) + d - g) = 2 ^ ρ * 2 ^ d * (2 : ℝ) ^ (-g) := by
  rw [sub_eq_add_neg, Real.rpow_add (by norm_num), Real.rpow_add (by norm_num),
    Real.rpow_natCast, Real.rpow_natCast]

/-- Step 5 (ii)–(v) of W0c: for `u₀ < 2^d`, `w < 2^ρ`, `ρ ≥ 1`, `λ = d + m` and
`μ₀ ≤ 10(λ + ρ)`, `|Σ_{u₁<2^m} φ(2^d u₁ + u₀ + w 2^λ)| ≤ 2^m · 2^{ρ+d-γ(λ)} (1 + log 2^{m+ρ})`. -/
theorem inner_bound {γ : ℝ → ℝ} (hmono : Monotone γ) {f : ℕ → ℂ} (hF : InF γ 10 f)
    {μ₀ d m ρ lam : ℕ} (hlam : lam = d + m) (hρ : 1 ≤ ρ)
    (h10 : (μ₀ : ℝ) ≤ 10 * ((lam + ρ : ℕ) : ℝ)) (s : ℝ) {u₀ w : ℕ} (hu₀ : u₀ < 2 ^ d)
    (hw : w < 2 ^ ρ) :
    ‖∑ u₁ ∈ range (2 ^ m), phi f μ₀ s (2 ^ d * u₁ + u₀ + w * 2 ^ lam)‖ ≤
      2 ^ m * ((2 : ℝ) ^ ((ρ : ℝ) + d - γ lam) * (1 + Real.log ((2 : ℝ) ^ (m + ρ)))) := by
  have hF' := (inFnorm_iff γ 10 f).2 hF
  obtain ⟨P', hP'⟩ : ∃ P' : ℕ, P' = 2 ^ (lam + ρ) := ⟨_, rfl⟩
  have hP'0 : 0 < P' := by rw [hP']; positivity
  have hP'R : (P' : ℝ) = (2 : ℝ) ^ d * 2 ^ (m + ρ) := by
    rw [hP', hlam]; push_cast; rw [← pow_add]; congr 1; ring
  -- the arguments stay below `P'`
  have hn : ∀ u₁ < 2 ^ m, 2 ^ d * u₁ + u₀ + w * 2 ^ lam < P' := by
    intro u₁ hu₁
    have h1 : 2 ^ d * u₁ + u₀ < 2 ^ lam := by
      have : 2 ^ d * u₁ + u₀ < 2 ^ d * (u₁ + 1) := by rw [mul_add, mul_one]; omega
      calc _ < 2 ^ d * (u₁ + 1) := this
        _ ≤ 2 ^ d * 2 ^ m := Nat.mul_le_mul_left _ hu₁
        _ = 2 ^ lam := by rw [hlam, pow_add]
    calc 2 ^ d * u₁ + u₀ + w * 2 ^ lam < 2 ^ lam + w * 2 ^ lam := by omega
      _ = (w + 1) * 2 ^ lam := by ring
      _ ≤ 2 ^ ρ * 2 ^ lam := Nat.mul_le_mul_right _ hw
      _ = P' := by rw [hP', pow_add, mul_comm]
  obtain ⟨B, hB⟩ : ∃ B : ℕ → ℂ,
      B = fun l : ℕ => (P' : ℂ)⁻¹ * ∑ u ∈ range P', phi f μ₀ s u * ee (-((u : ℝ) * l / P')) :=
    ⟨_, rfl⟩
  -- (ii) Fourier inversion and exchange
  have hinv : ∑ u₁ ∈ range (2 ^ m), phi f μ₀ s (2 ^ d * u₁ + u₀ + w * 2 ^ lam) =
      ∑ l ∈ range P', B l * ∑ u₁ ∈ range (2 ^ m),
        ee (((2 ^ d * u₁ + u₀ + w * 2 ^ lam : ℕ) : ℝ) * l / P') := by
    rw [sum_congr rfl (fun u₁ hu₁ => fourier_inv hP'0 (phi f μ₀ s) (hn u₁ (mem_range.1 hu₁))),
      sum_comm]
    refine sum_congr rfl (fun l _ => ?_)
    rw [hB]; exact (mul_sum _ _ _).symm
  -- (iii) the factor `B`
  have hBb : ∀ l, ‖B l‖ ≤ (2 : ℝ) ^ (-γ lam) := by
    intro l
    have e : B l = ((2 : ℂ) ^ (lam + ρ))⁻¹ * ∑ u ∈ range (2 ^ (lam + ρ)),
        f (u * 2 ^ μ₀) * ee (-((u : ℝ) * (s + l / P'))) := by
      have hc : (P' : ℂ) = (2 : ℂ) ^ (lam + ρ) := by rw [hP']; push_cast; ring
      rw [hB]
      dsimp only
      rw [hc, ← hP']
      refine congrArg (fun z => ((2 : ℂ) ^ (lam + ρ))⁻¹ * z) (sum_congr rfl (fun u _ => ?_))
      simp only [phi]
      rw [mul_assoc, ← ee_add]
      refine congrArg (fun x => f (u * 2 ^ μ₀) * ee x) ?_
      ring
    rw [e]
    refine (hF' μ₀ (lam + ρ) h10 _).trans ?_
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    apply neg_le_neg
    apply hmono
    exact_mod_cast Nat.le_add_right lam ρ
  -- (iv) the factor `A`
  have hAb : ∀ l, ‖∑ u₁ ∈ range (2 ^ m), ee (((2 ^ d * u₁ + u₀ + w * 2 ^ lam : ℕ) : ℝ) * l / P')‖ ≤
      minSin ((2 ^ m : ℕ) : ℝ) ((l : ℝ) / (2 : ℝ) ^ (m + ρ)) := by
    intro l
    have e : ∑ u₁ ∈ range (2 ^ m), ee (((2 ^ d * u₁ + u₀ + w * 2 ^ lam : ℕ) : ℝ) * l / P') =
        ee (((u₀ + w * 2 ^ lam : ℕ) : ℝ) * l / P') *
          ∑ u₁ ∈ range (2 ^ m), ee ((u₁ : ℝ) * ((l : ℝ) / (2 : ℝ) ^ (m + ρ))) := by
      rw [mul_sum]
      refine sum_congr rfl (fun u₁ _ => ?_)
      rw [← ee_add]; congr 1
      rw [hP'R]; push_cast; field_simp; ring
    rw [e, norm_mul, norm_ee, one_mul]
    exact geom_range_le _ _
  -- (v) the sum over `ℓ`
  have hper : ∑ l ∈ range P', minSin ((2 ^ m : ℕ) : ℝ) ((l : ℝ) / (2 : ℝ) ^ (m + ρ)) =
      2 ^ d * ∑ j ∈ range (2 ^ (m + ρ)), minSin ((2 ^ m : ℕ) : ℝ) ((j : ℝ) / (2 : ℝ) ^ (m + ρ)) := by
    have e : P' = 2 ^ (m + ρ) * 2 ^ d := by rw [hP', hlam, ← pow_add]; congr 1; ring
    rw [e, sum_range_mul_split]
    rw [sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => by
      rw [show (((2 ^ (m + ρ) * i + j : ℕ) : ℝ) / (2 : ℝ) ^ (m + ρ)) = (j : ℝ) / (2 : ℝ) ^ (m + ρ) +
        ((i : ℤ) : ℝ) by push_cast; field_simp; ring, minSin_add_int]))]
    rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
  have hms : ∑ j ∈ range (2 ^ (m + ρ)), minSin ((2 ^ m : ℕ) : ℝ) ((j : ℝ) / (2 : ℝ) ^ (m + ρ)) ≤
      (2 : ℝ) ^ (m + ρ) * (1 + Real.log ((2 : ℝ) ^ (m + ρ))) := by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hρ
    have := minsum_pow (m + r) (N := ((2 ^ m : ℕ) : ℝ)) (by positivity)
      (by push_cast; exact pow_le_pow_right₀ (by norm_num) (Nat.le_add_right m r))
    rw [show m + (1 + r) = m + r + 1 by ring]
    exact this
  have hmin0 : ∀ l : ℕ, 0 ≤ minSin ((2 ^ m : ℕ) : ℝ) ((l : ℝ) / (2 : ℝ) ^ (m + ρ)) :=
    fun l => minSin_nonneg (by positivity) _
  rw [hinv]
  calc ‖∑ l ∈ range P', B l * ∑ u₁ ∈ range (2 ^ m),
          ee (((2 ^ d * u₁ + u₀ + w * 2 ^ lam : ℕ) : ℝ) * l / P')‖
      ≤ ∑ l ∈ range P', ‖B l * ∑ u₁ ∈ range (2 ^ m),
          ee (((2 ^ d * u₁ + u₀ + w * 2 ^ lam : ℕ) : ℝ) * l / P')‖ := norm_sum_le _ _
    _ ≤ ∑ l ∈ range P', (2 : ℝ) ^ (-γ lam) *
          minSin ((2 ^ m : ℕ) : ℝ) ((l : ℝ) / (2 : ℝ) ^ (m + ρ)) := by
        refine sum_le_sum (fun l _ => ?_)
        rw [norm_mul]
        exact mul_le_mul (hBb l) (hAb l) (norm_nonneg _) (by positivity)
    _ = (2 : ℝ) ^ (-γ lam) * (2 ^ d *
          ∑ j ∈ range (2 ^ (m + ρ)), minSin ((2 ^ m : ℕ) : ℝ) ((j : ℝ) / (2 : ℝ) ^ (m + ρ))) := by
        rw [← mul_sum, hper]
    _ ≤ (2 : ℝ) ^ (-γ lam) * (2 ^ d * ((2 : ℝ) ^ (m + ρ) * (1 + Real.log ((2 : ℝ) ^ (m + ρ))))) := by
        gcongr
    _ = 2 ^ m * ((2 : ℝ) ^ ((ρ : ℝ) + d - γ lam) * (1 + Real.log ((2 : ℝ) ^ (m + ρ)))) := by
        rw [two_rpow_split, pow_add]; ring

theorem n_lt {d m ρ lam u₀ u₁ w : ℕ} (hlam : lam = d + m) (hu₀ : u₀ < 2 ^ d) (hu₁ : u₁ < 2 ^ m)
    (hw : w < 2 ^ ρ) : 2 ^ d * u₁ + u₀ + w * 2 ^ lam < 2 ^ (lam + ρ) := by
  have h1 : 2 ^ d * u₁ + u₀ < 2 ^ lam := by
    have : 2 ^ d * u₁ + u₀ < 2 ^ d * (u₁ + 1) := by rw [mul_add, mul_one]; omega
    calc _ < 2 ^ d * (u₁ + 1) := this
      _ ≤ 2 ^ d * 2 ^ m := Nat.mul_le_mul_left _ hu₁
      _ = 2 ^ lam := by rw [hlam, pow_add]
  calc 2 ^ d * u₁ + u₀ + w * 2 ^ lam < 2 ^ lam + w * 2 ^ lam := by omega
    _ = (w + 1) * 2 ^ lam := by ring
    _ ≤ 2 ^ ρ * 2 ^ lam := Nat.mul_le_mul_right _ hw
    _ = 2 ^ (lam + ρ) := by rw [pow_add, mul_comm]

/-- `c_λ(w, t')` of W0c Step 4, with `s = t'/2^{μ₂-μ₀}`:
`2^{-λ} Σ_{u<2^λ} f_{κ₃}(u2^{μ₀} + w2^{μ₀+λ}) conj f_{κ₃}(w2^{μ₀+λ}) conj f_{μ₁}(u2^{μ₀}) e(-us)`,
`κ₃ = μ₀ + λ + ρ₃`. -/
noncomputable def cl (f : ℕ → ℂ) (μ₀ μ₁ lam ρ w : ℕ) (s : ℝ) : ℂ :=
  ((2 : ℂ) ^ lam)⁻¹ * ∑ u ∈ range (2 ^ lam),
    f ((u * 2 ^ μ₀ + w * 2 ^ (μ₀ + lam)) % 2 ^ (μ₀ + lam + ρ)) *
      conj (f ((w * 2 ^ (μ₀ + lam)) % 2 ^ (μ₀ + lam + ρ))) *
      conj (f ((u * 2 ^ μ₀) % 2 ^ μ₁)) * ee (-((u : ℝ) * s))

/-- **Step 5 of Lemma 11* ((cbound), change (L3))**: for `w < 2^{ρ₃}`, `ρ₃ ≥ 1`,
`μ₁ = μ₀ + d`, `λ = d + m` (i.e. (a): `λ ≥ μ₁ - μ₀`) and `μ₀ ≤ 10(λ + ρ₃)`:
`|c_λ(w, t')| ≤ 2^{ρ₃ + μ₁ - μ₀ - γ(λ)} (1 + log P)`, `P = 2^{λ + ρ₃ - μ₁ + μ₀}`. -/
theorem cbound {γ : ℝ → ℝ} (hmono : Monotone γ) {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ = 1)
    (hF : InF γ 10 f) {μ₀ μ₁ d m ρ lam : ℕ} (hμ₁ : μ₁ = μ₀ + d) (hlam : lam = d + m)
    (hρ : 1 ≤ ρ) (h10 : (μ₀ : ℝ) ≤ 10 * ((lam + ρ : ℕ) : ℝ)) (s : ℝ) {w : ℕ} (hw : w < 2 ^ ρ) :
    ‖cl f μ₀ μ₁ lam ρ w s‖ ≤ (2 : ℝ) ^ ((ρ : ℝ) + d - γ lam) * (1 + Real.log ((2 : ℝ) ^ (m + ρ))) := by
  set X := (2 : ℝ) ^ ((ρ : ℝ) + d - γ lam) * (1 + Real.log ((2 : ℝ) ^ (m + ρ))) with hX
  set ω : ℂ := conj (f ((w * 2 ^ (μ₀ + lam)) % 2 ^ (μ₀ + lam + ρ))) * ee ((w : ℝ) * 2 ^ lam * s)
    with hω
  have hωn : ‖ω‖ = 1 := by rw [hω, norm_mul, RCLike.norm_conj, hf, norm_ee, one_mul]
  have hterm : ∀ u₁ < 2 ^ m, ∀ u₀ < 2 ^ d,
      f (((2 ^ d * u₁ + u₀) * 2 ^ μ₀ + w * 2 ^ (μ₀ + lam)) % 2 ^ (μ₀ + lam + ρ)) *
        conj (f ((w * 2 ^ (μ₀ + lam)) % 2 ^ (μ₀ + lam + ρ))) *
        conj (f (((2 ^ d * u₁ + u₀) * 2 ^ μ₀) % 2 ^ μ₁)) *
        ee (-(((2 ^ d * u₁ + u₀ : ℕ) : ℝ) * s)) =
      ω * conj (f ((u₀ * 2 ^ μ₀) % 2 ^ μ₁)) * phi f μ₀ s (2 ^ d * u₁ + u₀ + w * 2 ^ lam) := by
    intro u₁ hu₁ u₀ hu₀
    have hlt := n_lt hlam hu₀ hu₁ hw
    have e1 : ((2 ^ d * u₁ + u₀) * 2 ^ μ₀ + w * 2 ^ (μ₀ + lam)) % 2 ^ (μ₀ + lam + ρ) =
        (2 ^ d * u₁ + u₀ + w * 2 ^ lam) * 2 ^ μ₀ := by
      have : (2 ^ d * u₁ + u₀ + w * 2 ^ lam) * 2 ^ μ₀ < 2 ^ (μ₀ + lam + ρ) := by
        rw [show μ₀ + lam + ρ = (lam + ρ) + μ₀ by ring, pow_add]
        exact Nat.mul_lt_mul_of_pos_right hlt (by positivity)
      rw [← Nat.mod_eq_of_lt this, pow_add]; congr 1; ring
    have e2 : ((2 ^ d * u₁ + u₀) * 2 ^ μ₀) % 2 ^ μ₁ = (u₀ * 2 ^ μ₀) % 2 ^ μ₁ := by
      rw [show (2 ^ d * u₁ + u₀) * 2 ^ μ₀ = u₀ * 2 ^ μ₀ + u₁ * 2 ^ μ₁ by rw [hμ₁, pow_add]; ring,
        Nat.add_mul_mod_self_right]
    rw [e1, e2, hω]
    simp only [phi]
    have e3 : ee (-(((2 ^ d * u₁ + u₀ : ℕ) : ℝ) * s)) =
        ee (-(((2 ^ d * u₁ + u₀ + w * 2 ^ lam : ℕ) : ℝ) * s)) * ee ((w : ℝ) * 2 ^ lam * s) := by
      rw [← ee_add]; congr 1; push_cast; ring
    rw [e3]; ring
  have hsplit : cl f μ₀ μ₁ lam ρ w s = ((2 : ℂ) ^ lam)⁻¹ * ∑ u₀ ∈ range (2 ^ d),
      ω * conj (f ((u₀ * 2 ^ μ₀) % 2 ^ μ₁)) *
        ∑ u₁ ∈ range (2 ^ m), phi f μ₀ s (2 ^ d * u₁ + u₀ + w * 2 ^ lam) := by
    unfold cl
    rw [show 2 ^ lam = 2 ^ d * 2 ^ m by rw [hlam, pow_add], sum_range_mul_split]
    rw [← show 2 ^ lam = 2 ^ d * 2 ^ m by rw [hlam, pow_add]]
    congr 1
    rw [sum_congr rfl (fun u₁ hu₁ => sum_congr rfl (fun u₀ hu₀ =>
      hterm u₁ (mem_range.1 hu₁) u₀ (mem_range.1 hu₀))), sum_comm]
    refine sum_congr rfl (fun u₀ _ => ?_)
    rw [mul_sum]
  rw [hsplit, norm_two_pow_inv_mul]
  have hb : ∀ u₀ ∈ range (2 ^ d), ‖ω * conj (f ((u₀ * 2 ^ μ₀) % 2 ^ μ₁)) *
      ∑ u₁ ∈ range (2 ^ m), phi f μ₀ s (2 ^ d * u₁ + u₀ + w * 2 ^ lam)‖ ≤ 2 ^ m * X := by
    intro u₀ hu₀
    rw [norm_mul, norm_mul, hωn, RCLike.norm_conj, hf, one_mul, one_mul]
    exact inner_bound hmono hF hlam hρ h10 s (mem_range.1 hu₀) hw
  calc ((2 : ℝ) ^ lam)⁻¹ * ‖∑ u₀ ∈ range (2 ^ d), ω * conj (f ((u₀ * 2 ^ μ₀) % 2 ^ μ₁)) *
        ∑ u₁ ∈ range (2 ^ m), phi f μ₀ s (2 ^ d * u₁ + u₀ + w * 2 ^ lam)‖
      ≤ ((2 : ℝ) ^ lam)⁻¹ * ∑ u₀ ∈ range (2 ^ d), (2 ^ m * X) := by
        gcongr
        exact (norm_sum_le _ _).trans (sum_le_sum hb)
    _ = X := by
        rw [sum_const, card_range, nsmul_eq_mul, hlam, pow_add]; push_cast
        field_simp

/-! ## Steps 4 and 6 of Lemma 11*: the `G₁` term -/

theorem ee_natCast_mul_div_mod (v l ρ : ℕ) :
    ee (((v % 2 ^ ρ : ℕ) : ℝ) * l / ((2 ^ ρ : ℕ) : ℝ)) = ee ((v : ℝ) * l / (2 : ℝ) ^ ρ) := by
  have hv := Nat.mod_add_div v (2 ^ ρ)
  generalize v % 2 ^ ρ = r at hv ⊢
  generalize v / 2 ^ ρ = q at hv
  subst hv
  have hR : (2 : ℝ) ^ ρ ≠ 0 := by positivity
  have e : ((r + 2 ^ ρ * q : ℕ) : ℝ) * l / (2 : ℝ) ^ ρ =
      (r : ℝ) * l / ((2 ^ ρ : ℕ) : ℝ) + (((q * l : ℕ) : ℤ) : ℝ) := by
    push_cast; field_simp
  rw [e, ee_add, (ee_eq_one_iff _).2 ⟨_, rfl⟩, mul_one]

/-- Cauchy–Schwarz for finite complex sums. -/
theorem norm_sum_mul_sq_le {ι : Type*} (s : Finset ι) (a b : ι → ℂ) :
    ‖∑ i ∈ s, a i * b i‖ ^ 2 ≤ (∑ i ∈ s, ‖a i‖ ^ 2) * ∑ i ∈ s, ‖b i‖ ^ 2 := by
  have h1 : ‖∑ i ∈ s, a i * b i‖ ≤ ∑ i ∈ s, ‖a i‖ * ‖b i‖ :=
    (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl (fun i _ => norm_mul _ _)))
  calc ‖∑ i ∈ s, a i * b i‖ ^ 2 ≤ (∑ i ∈ s, ‖a i‖ * ‖b i‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ _ := sum_mul_sq_le_sq_mul_sq s _ _

/-- **Steps 4 and 6 of Lemma 11*** in abstract form. Let `F_v` be unimodular, and let
`G(t') = 2^{-Λ} Σ_{v<2^Λ} F_v(v) e(-vt'/2^Λ) c_{t'}(v mod 2^ρ)` with `|c_{t'}(w)| ≤ B` for all
`t'` and `w < 2^ρ`. Then `Σ_{0 ≤ k < 2^Λ} |G(k + t)|² ≤ 2^ρ B²`. -/
theorem G1_abstract (Λ ρ : ℕ) {Fv : ℕ → ℂ} (hFv : ∀ v, ‖Fv v‖ = 1) (c : ℝ → ℕ → ℂ) {Bst : ℝ}
    (hc : ∀ t', ∀ w < 2 ^ ρ, ‖c t' w‖ ≤ Bst) (G : ℝ → ℂ)
    (hG : ∀ t', G t' = ((2 : ℂ) ^ Λ)⁻¹ * ∑ v ∈ range (2 ^ Λ),
      Fv v * ee (-((v : ℝ) * t' / 2 ^ Λ)) * c t' (v % 2 ^ ρ)) (t : ℝ) :
    ∑ k ∈ range (2 ^ Λ), ‖G ((k : ℝ) + t)‖ ^ 2 ≤ 2 ^ ρ * Bst ^ 2 := by
  have hR0 : 0 < 2 ^ ρ := by positivity
  have hRc : (((2 ^ ρ : ℕ)) : ℂ) = (2 : ℂ) ^ ρ := by push_cast; ring
  have hRr : (((2 ^ ρ : ℕ)) : ℝ) = (2 : ℝ) ^ ρ := by push_cast; ring
  -- Step 4: `G = Σ_ℓ c̃_ℓ D_ℓ`
  have hdec : ∀ t', G t' = ∑ l ∈ range (2 ^ ρ), ghat ρ (c t') l *
      ghat Λ Fv (t' - (l : ℝ) * 2 ^ Λ / 2 ^ ρ) := by
    intro t'
    rw [hG]
    have hinv : ∀ v ∈ range (2 ^ Λ), Fv v * ee (-((v : ℝ) * t' / 2 ^ Λ)) * c t' (v % 2 ^ ρ) =
        ∑ l ∈ range (2 ^ ρ), ghat ρ (c t') l * (Fv v * ee (-((v : ℝ) *
          (t' - (l : ℝ) * 2 ^ Λ / 2 ^ ρ) / 2 ^ Λ))) := by
      intro v _
      rw [fourier_inv hR0 (c t') (Nat.mod_lt v hR0), mul_sum]
      refine sum_congr rfl (fun l _ => ?_)
      rw [ee_natCast_mul_div_mod]
      unfold ghat
      rw [hRc, hRr]
      have e : ee (-((v : ℝ) * (t' - (l : ℝ) * 2 ^ Λ / 2 ^ ρ) / 2 ^ Λ)) =
          ee (-((v : ℝ) * t' / 2 ^ Λ)) * ee ((v : ℝ) * l / (2 : ℝ) ^ ρ) := by
        rw [← ee_add]; congr 1; field_simp; ring
      rw [e]
      have e2 : ∀ u : ℕ, ee (-((u : ℝ) * l / (2 : ℝ) ^ ρ)) = ee (-((u : ℝ) * (l : ℝ) / 2 ^ ρ)) :=
        fun u => rfl
      ring
    rw [sum_congr rfl hinv, sum_comm, mul_sum]
    refine sum_congr rfl (fun l _ => ?_)
    unfold ghat
    rw [← mul_sum]; ring
  -- `Σ_ℓ |c̃_ℓ|² ≤ B²`
  have hct : ∀ t', ∑ l ∈ range (2 ^ ρ), ‖ghat ρ (c t') l‖ ^ 2 ≤ Bst ^ 2 := by
    intro t'
    have hp := UstarTools.parseval ρ (c t') 0
    simp only [add_zero] at hp
    rw [hp]
    have hb : ∑ u ∈ range (2 ^ ρ), ‖c t' u‖ ^ 2 ≤ ∑ u ∈ range (2 ^ ρ), Bst ^ 2 :=
      sum_le_sum (fun u hu => pow_le_pow_left₀ (norm_nonneg _) (hc t' u (mem_range.1 hu)) 2)
    rw [sum_const, card_range, nsmul_eq_mul] at hb
    have : (0 : ℝ) < 2 ^ ρ := by positivity
    calc ((2 : ℝ) ^ ρ)⁻¹ * ∑ u ∈ range (2 ^ ρ), ‖c t' u‖ ^ 2
        ≤ ((2 : ℝ) ^ ρ)⁻¹ * (((2 ^ ρ : ℕ) : ℝ) * Bst ^ 2) := by gcongr
      _ = Bst ^ 2 := by rw [hRr]; field_simp
  -- Step 6: Cauchy–Schwarz and orthogonality
  calc ∑ k ∈ range (2 ^ Λ), ‖G ((k : ℝ) + t)‖ ^ 2
      ≤ ∑ k ∈ range (2 ^ Λ), Bst ^ 2 * ∑ l ∈ range (2 ^ ρ),
          ‖ghat Λ Fv ((k : ℝ) + (t - (l : ℝ) * 2 ^ Λ / 2 ^ ρ))‖ ^ 2 := by
        refine sum_le_sum (fun k _ => ?_)
        rw [hdec]
        refine (norm_sum_mul_sq_le _ _ _).trans ?_
        simp only [add_sub_assoc]
        exact mul_le_mul_of_nonneg_right (hct _) (sum_nonneg (fun _ _ => by positivity))
    _ = Bst ^ 2 * ∑ l ∈ range (2 ^ ρ), ∑ k ∈ range (2 ^ Λ),
          ‖ghat Λ Fv ((k : ℝ) + (t - (l : ℝ) * 2 ^ Λ / 2 ^ ρ))‖ ^ 2 := by
        rw [← mul_sum, sum_comm]
    _ = 2 ^ ρ * Bst ^ 2 := by
        rw [sum_congr rfl (fun l _ => UstarTools.parseval_unimodular Λ (fun u _ => hFv u) _)]
        simp; ring

/-! ## Steps 1–3 and 7 of Lemma 11*: the decomposition `G = G₁ + G₂` and the `G₂` term -/

section Decomp

variable (f : ℕ → ℂ) (μ₀ μ₁ lam ρ : ℕ)

/-- `g(u) = f_{μ₁,μ₂}(u 2^{μ₀})`, so that `G_{μ₀,μ₂-μ₀} = ĝ_{μ₂-μ₀}` ((91), (93)). -/
noncomputable def gfun (μ₂ : ℕ) (u : ℕ) : ℂ := fmu12 f μ₁ μ₂ ((u : ℤ) * 2 ^ μ₀)

/-- `F_v(v) = f(v 2^{μ₀+λ})`. -/
noncomputable def Fv (v : ℕ) : ℂ := f (v * 2 ^ (μ₀ + lam))

/-- `Φ(u, v) = f(u2^{μ₀} + v2^{μ₀+λ}) conj f(v 2^{μ₀+λ})` at `u = w mod 2^λ`, `v = ⌊w/2^λ⌋`. -/
noncomputable def PhiF (w : ℕ) : ℂ :=
  f ((w % 2 ^ lam) * 2 ^ μ₀ + (w / 2 ^ lam) * 2 ^ (μ₀ + lam)) *
    conj (f ((w / 2 ^ lam) * 2 ^ (μ₀ + lam)))

/-- `Φ₃(u, v)`, the same with `f_{κ₃}`, `κ₃ = μ₀ + λ + ρ₃`. -/
noncomputable def Phi3 (w : ℕ) : ℂ :=
  f (((w % 2 ^ lam) * 2 ^ μ₀ + (w / 2 ^ lam) * 2 ^ (μ₀ + lam)) % 2 ^ (μ₀ + lam + ρ)) *
    conj (f (((w / 2 ^ lam) * 2 ^ (μ₀ + lam)) % 2 ^ (μ₀ + lam + ρ)))

/-- `conj f_{μ₁}(u 2^{μ₀})`. -/
noncomputable def cmu (w : ℕ) : ℂ := conj (f (((w % 2 ^ lam) * 2 ^ μ₀) % 2 ^ μ₁))

/-- The coefficients of `G₁`. -/
noncomputable def a1 (w : ℕ) : ℂ := Fv f μ₀ lam (w / 2 ^ lam) * Phi3 f μ₀ lam ρ w * cmu f μ₀ μ₁ lam w

/-- The coefficients `c'(w)` of `G₂`. -/
noncomputable def a2 (w : ℕ) : ℂ :=
  Fv f μ₀ lam (w / 2 ^ lam) * (PhiF f μ₀ lam w - Phi3 f μ₀ lam ρ w) * cmu f μ₀ μ₁ lam w

end Decomp

theorem conj_mul_self_of_norm {z : ℂ} (hz : ‖z‖ = 1) : z * conj z = 1 := by
  rw [Complex.mul_conj', hz]; simp

theorem w_mul_decomp (w lam μ₀ : ℕ) :
    w * 2 ^ μ₀ = (w % 2 ^ lam) * 2 ^ μ₀ + (w / 2 ^ lam) * 2 ^ (μ₀ + lam) := by
  have := Nat.mod_add_div w (2 ^ lam)
  calc w * 2 ^ μ₀ = (w % 2 ^ lam + 2 ^ lam * (w / 2 ^ lam)) * 2 ^ μ₀ := by rw [this]
    _ = _ := by rw [pow_add]; ring

/-- **Steps 1 and 3** (exact): `g = a₁ + a₂` on `[0, 2^{μ₂-μ₀})`, given `μ₁ ≤ μ₀ + λ` ((a)). -/
theorem gfun_eq {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ = 1) {μ₀ μ₁ μ₂ lam Λ ρ : ℕ}
    (hμ₁ : μ₁ ≤ μ₀ + lam) (hμ₂ : μ₂ = μ₀ + lam + Λ) {w : ℕ} (hw : w < 2 ^ (lam + Λ)) :
    gfun f μ₀ μ₁ μ₂ w = a1 f μ₀ μ₁ lam ρ w + a2 f μ₀ μ₁ lam ρ w := by
  unfold gfun fmu12
  rw [show ((w : ℤ) * 2 ^ μ₀) = ((w * 2 ^ μ₀ : ℕ) : ℤ) by push_cast; ring, fper_natCast,
    fper_natCast]
  have hlt : w * 2 ^ μ₀ < 2 ^ μ₂ := by
    rw [hμ₂, show μ₀ + lam + Λ = (lam + Λ) + μ₀ by ring, pow_add]
    exact Nat.mul_lt_mul_of_pos_right hw (by positivity)
  rw [Nat.mod_eq_of_lt hlt]
  have hmod : (w * 2 ^ μ₀) % 2 ^ μ₁ = ((w % 2 ^ lam) * 2 ^ μ₀) % 2 ^ μ₁ := by
    rw [w_mul_decomp w lam μ₀,
      show (w / 2 ^ lam) * 2 ^ (μ₀ + lam) = ((w / 2 ^ lam) * 2 ^ (μ₀ + lam - μ₁)) * 2 ^ μ₁ by
        rw [mul_assoc, ← pow_add]; congr 2; omega,
      Nat.add_mul_mod_self_right]
  rw [hmod]
  unfold a1 a2 cmu Fv PhiF
  have h1 := conj_mul_self_of_norm (hf ((w / 2 ^ lam) * 2 ^ (μ₀ + lam)))
  rw [w_mul_decomp w lam μ₀]
  linear_combination (-(f ((w % 2 ^ lam) * 2 ^ μ₀ + (w / 2 ^ lam) * 2 ^ (μ₀ + lam)) *
    conj (f (((w % 2 ^ lam) * 2 ^ μ₀) % 2 ^ μ₁)))) * h1

/-- `ĝ` is additive in the coefficients on its range. -/
theorem ghat_add_of_eq {D : ℕ} {g a b : ℕ → ℂ} (h : ∀ w < 2 ^ D, g w = a w + b w) (t : ℝ) :
    ghat D g t = ghat D a t + ghat D b t := by
  unfold ghat
  rw [← mul_add, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl (fun w hw => ?_)
  rw [h w (mem_range.1 hw), add_mul]

/-- **(96*)**, Step 2 of W0c, both cases: the number of `w < 2^{μ₂-μ₀}` with `Φ ≠ Φ₃` is at most
`C 2^{μ₂-μ₀-ρ₃}`, for `ρ₃ ≤ Λ = μ₂ - μ₀ - λ`. The case `ρ₃ = Λ` uses `f_{μ₂} = f` on
`[0, 2^{μ₂})`; the case `ρ₃ < Λ` is the carry property at `(Λ, μ₀ + λ, ρ₃)`. -/
theorem card_exc_le {C : ℝ} (hC : 0 ≤ C) {f : ℕ → ℂ} (hcarry : CarryConst C f)
    {μ₀ lam Λ ρ : ℕ} (hρΛ : ρ ≤ Λ) :
    ((((range (2 ^ (lam + Λ))).filter
      (fun w => PhiF f μ₀ lam w ≠ Phi3 f μ₀ lam ρ w)).card : ℕ) : ℝ) ≤
      C * 2 ^ (lam + Λ - ρ) := by
  set S := (range (2 ^ (lam + Λ))).filter (fun w => PhiF f μ₀ lam w ≠ Phi3 f μ₀ lam ρ w) with hS
  have hbounds : ∀ w ∈ S, w % 2 ^ lam < 2 ^ lam ∧ w / 2 ^ lam < 2 ^ Λ := by
    intro w hw
    have hw' := mem_range.1 (mem_filter.1 hw).1
    refine ⟨Nat.mod_lt _ (by positivity), ?_⟩
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, add_comm]; exact hw'
  rcases lt_or_eq_of_le hρΛ with hlt | heq
  · -- `ρ₃ < Λ`: the carry property
    have hmem : ∀ w ∈ S, w / 2 ^ lam ∈ carrySet f Λ (μ₀ + lam) ρ := by
      intro w hw
      obtain ⟨hu, hv⟩ := hbounds w hw
      have hne := (mem_filter.1 hw).2
      unfold carrySet
      refine mem_filter.2 ⟨mem_range.2 hv, 0, by positivity, (w % 2 ^ lam) * 2 ^ μ₀, ?_, ?_⟩
      · rw [pow_add, mul_comm (2 ^ μ₀)]
        exact Nat.mul_lt_mul_of_pos_right hu (by positivity)
      · unfold PhiF Phi3 at hne
        simp only [add_zero]
        rw [add_comm ((w / 2 ^ lam) * 2 ^ (μ₀ + lam))]
        exact hne
    have hcard : S.card ≤ (range (2 ^ lam) ×ˢ carrySet f Λ (μ₀ + lam) ρ).card := by
      refine card_le_card_of_injOn (fun w => (w % 2 ^ lam, w / 2 ^ lam)) ?_ ?_
      · intro w hw
        exact mem_product.2 ⟨mem_range.2 (hbounds w hw).1, hmem w hw⟩
      · intro w₁ _ w₂ _ h
        simp only [Prod.mk.injEq] at h
        rw [← Nat.mod_add_div w₁ (2 ^ lam), ← Nat.mod_add_div w₂ (2 ^ lam), h.1, h.2]
    rw [card_product, card_range] at hcard
    have hc := hcarry Λ (μ₀ + lam) ρ hlt
    calc (S.card : ℝ) ≤ ((2 ^ lam * (carrySet f Λ (μ₀ + lam) ρ).card : ℕ) : ℝ) := by
          exact_mod_cast hcard
      _ = 2 ^ lam * ((carrySet f Λ (μ₀ + lam) ρ).card : ℝ) := by push_cast; ring
      _ ≤ 2 ^ lam * (C * 2 ^ (Λ - ρ)) := by gcongr; exact hc
      _ = C * 2 ^ (lam + Λ - ρ) := by
          rw [show lam + Λ - ρ = lam + (Λ - ρ) by omega, pow_add]; ring
  · -- `ρ₃ = Λ`: `f_{μ₂} = f` on `[0, 2^{μ₂})`, so the set is empty
    subst heq
    have hempty : S = ∅ := by
      rw [hS, filter_eq_empty_iff]
      intro w hw
      have hw' := mem_range.1 hw
      have h1 : w * 2 ^ μ₀ < 2 ^ (μ₀ + lam + ρ) := by
        rw [show μ₀ + lam + ρ = (lam + ρ) + μ₀ by ring, pow_add]
        exact Nat.mul_lt_mul_of_pos_right hw' (by positivity)
      have h2 : (w / 2 ^ lam) * 2 ^ (μ₀ + lam) ≤ w * 2 ^ μ₀ := by
        rw [w_mul_decomp w lam μ₀]; omega
      unfold PhiF Phi3
      rw [← w_mul_decomp w lam μ₀, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt (lt_of_le_of_lt h2 h1)]
      exact fun h => h rfl
    rw [hempty, card_empty, Nat.cast_zero]
    positivity

/-- **Step 7** (one full period; change (L5)): `Σ_{0 ≤ k < 2^Λ} |G₂(k + t)|² ≤ 4 C 2^{-ρ₃}`. -/
theorem G2_bound {C : ℝ} (hC : 0 ≤ C) {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ = 1) (hcarry : CarryConst C f)
    {μ₀ μ₁ lam Λ ρ : ℕ} (hρΛ : ρ ≤ Λ) (t : ℝ) :
    ∑ k ∈ range (2 ^ Λ), ‖ghat (lam + Λ) (a2 f μ₀ μ₁ lam ρ) ((k : ℝ) + t)‖ ^ 2 ≤
      4 * C * (2 : ℝ) ^ (-(ρ : ℝ)) := by
  set S := (range (2 ^ (lam + Λ))).filter (fun w => PhiF f μ₀ lam w ≠ Phi3 f μ₀ lam ρ w) with hS
  have hsub : ∑ k ∈ range (2 ^ Λ), ‖ghat (lam + Λ) (a2 f μ₀ μ₁ lam ρ) ((k : ℝ) + t)‖ ^ 2 ≤
      ∑ k ∈ range (2 ^ (lam + Λ)), ‖ghat (lam + Λ) (a2 f μ₀ μ₁ lam ρ) ((k : ℝ) + t)‖ ^ 2 :=
    sum_le_sum_of_subset_of_nonneg (range_mono (pow_le_pow_right₀ (by norm_num) (by omega)))
      (fun _ _ _ => by positivity)
  rw [UstarTools.parseval] at hsub
  have ha2 : ∀ w ∈ range (2 ^ (lam + Λ)), ‖a2 f μ₀ μ₁ lam ρ w‖ ^ 2 ≤ if w ∈ S then 4 else 0 := by
    intro w hw'
    unfold a2
    rw [norm_mul, norm_mul, Fv, hf, cmu, RCLike.norm_conj, hf, one_mul, mul_one]
    split_ifs with hw
    · have : ‖PhiF f μ₀ lam w - Phi3 f μ₀ lam ρ w‖ ≤ 2 := by
        refine (norm_sub_le _ _).trans ?_
        unfold PhiF Phi3
        rw [norm_mul, norm_mul, RCLike.norm_conj, RCLike.norm_conj, hf, hf, hf, hf]; norm_num
      nlinarith [norm_nonneg (PhiF f μ₀ lam w - Phi3 f μ₀ lam ρ w)]
    · have : PhiF f μ₀ lam w = Phi3 f μ₀ lam ρ w := by
        by_contra hne; exact hw (mem_filter.2 ⟨hw', hne⟩)
      rw [this, sub_self, norm_zero]; norm_num
  have hsum : ∑ w ∈ range (2 ^ (lam + Λ)), ‖a2 f μ₀ μ₁ lam ρ w‖ ^ 2 ≤ 4 * (S.card : ℝ) := by
    refine (sum_le_sum ha2).trans (le_of_eq ?_)
    rw [sum_ite_mem, inter_eq_right.2 (filter_subset _ _), sum_const, nsmul_eq_mul]; ring
  have hcard := card_exc_le hC hcarry (μ₀ := μ₀) (lam := lam) hρΛ
  rw [← hS] at hcard
  have hpow : (2 : ℝ) ^ (lam + Λ - ρ) = 2 ^ (lam + Λ) * (2 : ℝ) ^ (-(ρ : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, Nat.cast_sub (by omega), sub_eq_add_neg,
      Real.rpow_add (by norm_num)]
  refine hsub.trans ?_
  have hP : (0 : ℝ) < 2 ^ (lam + Λ) := by positivity
  calc ((2 : ℝ) ^ (lam + Λ))⁻¹ * ∑ w ∈ range (2 ^ (lam + Λ)), ‖a2 f μ₀ μ₁ lam ρ w‖ ^ 2
      ≤ ((2 : ℝ) ^ (lam + Λ))⁻¹ * (4 * (C * 2 ^ (lam + Λ - ρ))) := by
        gcongr; exact hsum.trans (by linarith)
    _ = 4 * C * (2 : ℝ) ^ (-(ρ : ℝ)) := by rw [hpow]; field_simp

theorem mod_shift (x v κ ρ : ℕ) :
    (x + v * 2 ^ κ) % 2 ^ (κ + ρ) = (x + (v % 2 ^ ρ) * 2 ^ κ) % 2 ^ (κ + ρ) := by
  conv_lhs => rw [← Nat.mod_add_div v (2 ^ ρ)]
  rw [show x + (v % 2 ^ ρ + 2 ^ ρ * (v / 2 ^ ρ)) * 2 ^ κ =
      (x + (v % 2 ^ ρ) * 2 ^ κ) + (v / 2 ^ ρ) * 2 ^ (κ + ρ) by rw [pow_add]; ring,
    Nat.add_mul_mod_self_right]

/-- **Step 4** (exact): `G₁(t') = 2^{-Λ} Σ_{v<2^Λ} f(v2^{μ₀+λ}) e(-vt'/2^Λ) c_λ(v mod 2^{ρ₃}, t')`. -/
theorem G1_form (f : ℕ → ℂ) (μ₀ μ₁ lam Λ ρ : ℕ) (t' : ℝ) :
    ghat (lam + Λ) (a1 f μ₀ μ₁ lam ρ) t' = ((2 : ℂ) ^ Λ)⁻¹ * ∑ v ∈ range (2 ^ Λ),
      Fv f μ₀ lam v * ee (-((v : ℝ) * t' / 2 ^ Λ)) *
        cl f μ₀ μ₁ lam ρ (v % 2 ^ ρ) (t' / 2 ^ (lam + Λ)) := by
  unfold ghat
  rw [show range (2 ^ (lam + Λ)) = range (2 ^ lam * 2 ^ Λ) by rw [pow_add], sum_range_mul_split]
  have hterm : ∀ v u : ℕ, u < 2 ^ lam →
      a1 f μ₀ μ₁ lam ρ (2 ^ lam * v + u) * ee (-(((2 ^ lam * v + u : ℕ) : ℝ) * t' / 2 ^ (lam + Λ))) =
      Fv f μ₀ lam v * ee (-((v : ℝ) * t' / 2 ^ Λ)) *
        (f ((u * 2 ^ μ₀ + (v % 2 ^ ρ) * 2 ^ (μ₀ + lam)) % 2 ^ (μ₀ + lam + ρ)) *
          conj (f (((v % 2 ^ ρ) * 2 ^ (μ₀ + lam)) % 2 ^ (μ₀ + lam + ρ))) *
          conj (f ((u * 2 ^ μ₀) % 2 ^ μ₁)) * ee (-((u : ℝ) * (t' / 2 ^ (lam + Λ))))) := by
    intro v u hu
    have hdiv : (2 ^ lam * v + u) / 2 ^ lam = v := by
      rw [add_comm, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hu, zero_add]
    have hmod : (2 ^ lam * v + u) % 2 ^ lam = u := by
      rw [add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu]
    unfold a1 Phi3 cmu
    rw [hdiv, hmod, mod_shift, show (v * 2 ^ (μ₀ + lam)) % 2 ^ (μ₀ + lam + ρ) =
      ((v % 2 ^ ρ) * 2 ^ (μ₀ + lam)) % 2 ^ (μ₀ + lam + ρ) by
        simpa using mod_shift 0 v (μ₀ + lam) ρ]
    have he : ee (-(((2 ^ lam * v + u : ℕ) : ℝ) * t' / 2 ^ (lam + Λ))) =
        ee (-((v : ℝ) * t' / 2 ^ Λ)) * ee (-((u : ℝ) * (t' / 2 ^ (lam + Λ)))) := by
      rw [← ee_add]; congr 1; push_cast; rw [pow_add]; field_simp; ring
    rw [he]; ring
  rw [sum_congr rfl (fun v _ => sum_congr rfl (fun u hu => hterm v u (mem_range.1 hu)))]
  unfold cl
  simp only [mul_sum]
  refine sum_congr rfl (fun v _ => sum_congr rfl (fun u _ => ?_))
  rw [pow_add, mul_inv]; ring

/-! ## Step 8: the choice of `ρ₃` and Lemma 11* -/

theorem norm_add_sq_le (a b : ℂ) : ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have h := norm_add_le a b
  nlinarith [norm_nonneg (a + b), norm_nonneg a, norm_nonneg b, sq_nonneg (‖a‖ - ‖b‖)]

/-- **Lemma 11*** (W0c Lemma 2.1 = note Lemma P4c:L11, [MR15, Lemma 11] in uniform form), main
inequality (L11*). Let `C ≥ 1`, `γ` non-decreasing, `f ∈ 𝓕(C, γ)` (unimodular, `CarryConst C f`,
`InF γ 10 f`), `0 ≤ μ₀ ≤ μ₁ ≤ μ₂`, and `λ ∈ ℕ` with (a) `μ₁ - μ₀ ≤ λ ≤ (4/5)(μ₂ - μ₀)` (written
`5λ ≤ 4(μ₂ - μ₀)`, the same condition) and (b) `μ₀ ≤ 10λ`. Then for every real `t`,
`Σ_{0 ≤ k < 2^{μ₂-μ₀-λ}} |G_{μ₀,μ₂-μ₀}(k + t)|² ≤ 18 C L² 2^{-e}`, with
`G_{μ₀,μ₂-μ₀}(t) = 2^{-(μ₂-μ₀)} Σ_{u<2^{μ₂-μ₀}} f_{μ₁,μ₂}(u 2^{μ₀}) e(-ut/2^{μ₂-μ₀})` ((91)),
`L = 1 + log 2^{μ₂-μ₁}` and `e = γ₁(λ, μ₁-μ₀) = (γ(λ) - μ₁ + μ₀)/2` ((79)).
Fully covered, with the note's constant `18C`, including the edge case `ρ₃ = Λ` of (96*). -/
theorem lemma11 {C : ℝ} (hC : 1 ≤ C) {γ : ℝ → ℝ} (hmono : Monotone γ) {f : ℕ → ℂ}
    (hf : ∀ n, ‖f n‖ = 1) (hcarry : CarryConst C f) (hF : InF γ 10 f) {μ₀ μ₁ μ₂ lam : ℕ}
    (h01 : μ₀ ≤ μ₁) (h12 : μ₁ ≤ μ₂) (ha1 : μ₁ - μ₀ ≤ lam) (ha2 : 5 * lam ≤ 4 * (μ₂ - μ₀))
    (hb : μ₀ ≤ 10 * lam) (t : ℝ) :
    ∑ k ∈ range (2 ^ (μ₂ - μ₀ - lam)),
        ‖ghat (μ₂ - μ₀) (fun u => fmu12 f μ₁ μ₂ ((u : ℤ) * 2 ^ μ₀)) ((k : ℝ) + t)‖ ^ 2 ≤
      18 * C * (1 + Real.log ((2 : ℝ) ^ (μ₂ - μ₁))) ^ 2 * (2 : ℝ) ^ (-((γ lam - μ₁ + μ₀) / 2)) := by
  obtain ⟨d, hd⟩ : ∃ d, μ₁ = μ₀ + d := ⟨μ₁ - μ₀, by omega⟩
  obtain ⟨m, hlam⟩ : ∃ m, lam = d + m := ⟨lam - d, by omega⟩
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, μ₂ - μ₀ = lam + Λ := ⟨μ₂ - μ₀ - lam, by omega⟩
  have hμ₂ : μ₂ = μ₀ + lam + Λ := by omega
  have hk : μ₂ - μ₀ - lam = Λ := by omega
  have h21 : μ₂ - μ₁ = m + Λ := by omega
  set L := 1 + Real.log ((2 : ℝ) ^ (μ₂ - μ₁)) with hL
  set e := (γ lam - μ₁ + μ₀) / 2 with he
  have hlog0 : 0 ≤ Real.log ((2 : ℝ) ^ (μ₂ - μ₁)) := Real.log_nonneg (one_le_pow₀ (by norm_num))
  have hL1 : 1 ≤ L := by linarith
  have hC0 : 0 ≤ C := by linarith
  have hg1 : ∀ u, ‖(fun u : ℕ => fmu12 f μ₁ μ₂ ((u : ℤ) * 2 ^ μ₀)) u‖ = 1 :=
    fun u => norm_fmu12 hf _ _ _
  have hbase : 2 ≤ 18 * C * L ^ 2 := by nlinarith
  rw [hk, hΛ]
  by_cases he1 : e < 1
  · -- Case `e < 1`: the trivial bound via (92)
    have h1 : ∑ k ∈ range (2 ^ Λ),
        ‖ghat (lam + Λ) (fun u => fmu12 f μ₁ μ₂ ((u : ℤ) * 2 ^ μ₀)) ((k : ℝ) + t)‖ ^ 2 ≤ 1 := by
      rw [← UstarTools.parseval_unimodular (lam + Λ) (fun u _ => hg1 u) t]
      exact sum_le_sum_of_subset_of_nonneg
        (range_mono (pow_le_pow_right₀ (by norm_num) (by omega))) (fun _ _ _ => by positivity)
    have h2 : (1 : ℝ) ≤ 2 * (2 : ℝ) ^ (-e) := by
      have : (2 : ℝ) ^ (-(1 : ℝ)) ≤ (2 : ℝ) ^ (-e) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      rw [Real.rpow_neg_one] at this; linarith
    calc _ ≤ (1 : ℝ) := h1
      _ ≤ 2 * (2 : ℝ) ^ (-e) := h2
      _ ≤ 18 * C * L ^ 2 * (2 : ℝ) ^ (-e) := by gcongr
  · -- Case `e ≥ 1`: `ρ₃ = ⌊e⌋`
    push Not at he1
    set ρ := ⌊e⌋₊ with hρdef
    have he0 : 0 ≤ e := by linarith
    have hρ1 : 1 ≤ ρ := Nat.le_floor (by exact_mod_cast he1)
    have hρe : (ρ : ℝ) ≤ e := Nat.floor_le he0
    have heρ : e < ρ + 1 := Nat.lt_floor_add_one e
    have hγhalf := gamma_le_half (by norm_num : (0 : ℝ) ≤ 10) hf hF lam
    have hd' : (μ₁ : ℝ) = μ₀ + d := by rw [hd]; push_cast; ring
    have he' : e = (γ lam - d) / 2 := by rw [he, hd']; ring
    -- admissibility (95)
    have h4ρ : 4 * ρ ≤ lam := by
      have : (4 * ρ : ℝ) ≤ lam := by
        have : (d : ℝ) ≥ 0 := by positivity
        rw [he'] at hρe; linarith
      exact_mod_cast this
    have hρΛ : ρ ≤ Λ := by omega
    have h10 : (μ₀ : ℝ) ≤ 10 * ((lam + ρ : ℕ) : ℝ) := by
      have : μ₀ ≤ 10 * (lam + ρ) := by omega
      exact_mod_cast this
    -- the decomposition
    have hsplit : ∀ k : ℕ, ‖ghat (lam + Λ) (fun u => fmu12 f μ₁ μ₂ ((u : ℤ) * 2 ^ μ₀))
        ((k : ℝ) + t)‖ ^ 2 ≤ 2 * ‖ghat (lam + Λ) (a1 f μ₀ μ₁ lam ρ) ((k : ℝ) + t)‖ ^ 2 +
          2 * ‖ghat (lam + Λ) (a2 f μ₀ μ₁ lam ρ) ((k : ℝ) + t)‖ ^ 2 := by
      intro k
      rw [ghat_add_of_eq (g := fun u => fmu12 f μ₁ μ₂ ((u : ℤ) * 2 ^ μ₀))
        (a := a1 f μ₀ μ₁ lam ρ) (b := a2 f μ₀ μ₁ lam ρ)
        (fun w hw => gfun_eq (μ₀ := μ₀) (μ₁ := μ₁) (ρ := ρ) hf (by omega) hμ₂ hw)]
      exact norm_add_sq_le _ _
    set Bst := (2 : ℝ) ^ ((ρ : ℝ) + d - γ lam) * (1 + Real.log ((2 : ℝ) ^ (m + ρ))) with hBst
    have hG1 := G1_abstract Λ ρ (Fv := Fv f μ₀ lam) (fun v => hf _)
      (fun t' w => cl f μ₀ μ₁ lam ρ w (t' / 2 ^ (lam + Λ))) (Bst := Bst)
      (fun t' w hw => cbound hmono hf hF hd hlam hρ1 h10 _ hw)
      (ghat (lam + Λ) (a1 f μ₀ μ₁ lam ρ)) (fun t' => G1_form f μ₀ μ₁ lam Λ ρ t') t
    have hG2 := G2_bound hC0 hf hcarry (μ₀ := μ₀) (μ₁ := μ₁) (lam := lam) hρΛ t
    have hBL : Bst ≤ (2 : ℝ) ^ ((ρ : ℝ) + d - γ lam) * L := by
      rw [hBst, hL]
      gcongr
      · exact one_le_two
      · rw [h21]; omega
    have hB0 : 0 ≤ Bst := by
      rw [hBst]; have : 0 ≤ Real.log ((2 : ℝ) ^ (m + ρ)) := Real.log_nonneg (one_le_pow₀ (by norm_num))
      positivity
    -- exponent bookkeeping
    have hexp1 : (2 : ℝ) ^ ρ * ((2 : ℝ) ^ ((ρ : ℝ) + d - γ lam)) ^ 2 ≤ (2 : ℝ) ^ (-e) := by
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_add (by norm_num)]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      rw [he'] at hρe ⊢; push_cast; linarith
    have hexp2 : (2 : ℝ) ^ (-(ρ : ℝ)) ≤ 2 * (2 : ℝ) ^ (-e) := by
      have : (2 : ℝ) ^ (-(ρ : ℝ)) ≤ (2 : ℝ) ^ (1 + -e) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      rwa [Real.rpow_add (by norm_num), Real.rpow_one] at this
    have hPe : 0 < (2 : ℝ) ^ (-e) := by positivity
    calc ∑ k ∈ range (2 ^ Λ),
          ‖ghat (lam + Λ) (fun u => fmu12 f μ₁ μ₂ ((u : ℤ) * 2 ^ μ₀)) ((k : ℝ) + t)‖ ^ 2
        ≤ ∑ k ∈ range (2 ^ Λ), (2 * ‖ghat (lam + Λ) (a1 f μ₀ μ₁ lam ρ) ((k : ℝ) + t)‖ ^ 2 +
          2 * ‖ghat (lam + Λ) (a2 f μ₀ μ₁ lam ρ) ((k : ℝ) + t)‖ ^ 2) := sum_le_sum (fun k _ => hsplit k)
      _ = 2 * ∑ k ∈ range (2 ^ Λ), ‖ghat (lam + Λ) (a1 f μ₀ μ₁ lam ρ) ((k : ℝ) + t)‖ ^ 2 +
          2 * ∑ k ∈ range (2 ^ Λ), ‖ghat (lam + Λ) (a2 f μ₀ μ₁ lam ρ) ((k : ℝ) + t)‖ ^ 2 := by
        rw [sum_add_distrib, mul_sum, mul_sum]
      _ ≤ 2 * (2 ^ ρ * Bst ^ 2) + 2 * (4 * C * (2 : ℝ) ^ (-(ρ : ℝ))) := by gcongr
      _ ≤ 2 * (2 ^ ρ * ((2 : ℝ) ^ ((ρ : ℝ) + d - γ lam) * L) ^ 2) +
          2 * (4 * C * (2 * (2 : ℝ) ^ (-e))) := by gcongr
      _ = 2 * L ^ 2 * ((2 : ℝ) ^ ρ * ((2 : ℝ) ^ ((ρ : ℝ) + d - γ lam)) ^ 2) +
          16 * C * (2 : ℝ) ^ (-e) := by ring
      _ ≤ 2 * L ^ 2 * (2 : ℝ) ^ (-e) + 16 * C * (2 : ℝ) ^ (-e) := by gcongr
      _ = (2 * L ^ 2 + 16 * C) * (2 : ℝ) ^ (-e) := by ring
      _ ≤ 18 * C * L ^ 2 * (2 : ℝ) ^ (-e) := by
        have hL2 : 1 ≤ L ^ 2 := by nlinarith
        have h1 : 2 * L ^ 2 ≤ 2 * C * L ^ 2 := by nlinarith
        have h2 : 16 * C ≤ 16 * C * L ^ 2 := by nlinarith
        exact mul_le_mul_of_nonneg_right (by linarith) hPe.le

/-- The last claim of Lemma 11*: for `n ≥ 4`, `(1 + log 2^n)² ≤ 2 (log 2^n)²`
(`log 2^n ≥ 4 log 2 > 1 + √2`). -/
theorem L_sq_le {n : ℕ} (hn : 4 ≤ n) :
    (1 + Real.log ((2 : ℝ) ^ n)) ^ 2 ≤ 2 * Real.log ((2 : ℝ) ^ n) ^ 2 := by
  rw [Real.log_pow]
  have h2 := Real.log_two_gt_d9
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hx : (2.77 : ℝ) ≤ n * Real.log 2 := by nlinarith
  nlinarith

/-- **Lemma 11***, the `36C` form: if moreover `μ₂ - μ₁ ≥ 4`, then
`Σ_{0 ≤ k < 2^{μ₂-μ₀-λ}} |G_{μ₀,μ₂-μ₀}(k + t)|² ≤ 36 C (log 2^{μ₂-μ₁})² 2^{-e}`.
Paper: W0c Lemma 2.1, last sentence (note Lemma P4c:L11). Fully covered. -/
theorem lemma11_36 {C : ℝ} (hC : 1 ≤ C) {γ : ℝ → ℝ} (hmono : Monotone γ) {f : ℕ → ℂ}
    (hf : ∀ n, ‖f n‖ = 1) (hcarry : CarryConst C f) (hF : InF γ 10 f) {μ₀ μ₁ μ₂ lam : ℕ}
    (h01 : μ₀ ≤ μ₁) (h12 : μ₁ ≤ μ₂) (h4 : 4 ≤ μ₂ - μ₁) (ha1 : μ₁ - μ₀ ≤ lam)
    (ha2 : 5 * lam ≤ 4 * (μ₂ - μ₀)) (hb : μ₀ ≤ 10 * lam) (t : ℝ) :
    ∑ k ∈ range (2 ^ (μ₂ - μ₀ - lam)),
        ‖ghat (μ₂ - μ₀) (fun u => fmu12 f μ₁ μ₂ ((u : ℤ) * 2 ^ μ₀)) ((k : ℝ) + t)‖ ^ 2 ≤
      36 * C * Real.log ((2 : ℝ) ^ (μ₂ - μ₁)) ^ 2 * (2 : ℝ) ^ (-((γ lam - μ₁ + μ₀) / 2)) := by
  refine (lemma11 hC hmono hf hcarry hF h01 h12 ha1 ha2 hb t).trans ?_
  have hP : 0 < (2 : ℝ) ^ (-((γ lam - μ₁ + μ₀) / 2)) := by positivity
  have := L_sq_le h4
  have hC0 : 0 ≤ C := by linarith
  calc 18 * C * (1 + Real.log ((2 : ℝ) ^ (μ₂ - μ₁))) ^ 2 * (2 : ℝ) ^ (-((γ lam - μ₁ + μ₀) / 2))
      ≤ 18 * C * (2 * Real.log ((2 : ℝ) ^ (μ₂ - μ₁)) ^ 2) *
          (2 : ℝ) ^ (-((γ lam - μ₁ + μ₀) / 2)) := by gcongr
    _ = _ := by ring

/-- **Corollary L10*** (W0c Corollary 2.2 = note Cor. P4c:L10). Under the hypotheses of Lemma 11*,
with `ĝ(h) = G_{μ₀,μ₂-μ₀}(h)` ((93)),
`Σ_{0 ≤ h < 2^{μ₂-μ₀}} Σ_{0 ≤ k < 2^{μ₂-μ₀-λ}} |ĝ(h + k) ĝ(h)|² ≤ 18 C L² 2^{-e}`. Fully covered. -/
theorem corL10 {C : ℝ} (hC : 1 ≤ C) {γ : ℝ → ℝ} (hmono : Monotone γ) {f : ℕ → ℂ}
    (hf : ∀ n, ‖f n‖ = 1) (hcarry : CarryConst C f) (hF : InF γ 10 f) {μ₀ μ₁ μ₂ lam : ℕ}
    (h01 : μ₀ ≤ μ₁) (h12 : μ₁ ≤ μ₂) (ha1 : μ₁ - μ₀ ≤ lam) (ha2 : 5 * lam ≤ 4 * (μ₂ - μ₀))
    (hb : μ₀ ≤ 10 * lam) :
    ∑ h ∈ range (2 ^ (μ₂ - μ₀)), ∑ k ∈ range (2 ^ (μ₂ - μ₀ - lam)),
        ‖ghat (μ₂ - μ₀) (fun u => fmu12 f μ₁ μ₂ ((u : ℤ) * 2 ^ μ₀)) ((h : ℝ) + k) *
          ghat (μ₂ - μ₀) (fun u => fmu12 f μ₁ μ₂ ((u : ℤ) * 2 ^ μ₀)) h‖ ^ 2 ≤
      18 * C * (1 + Real.log ((2 : ℝ) ^ (μ₂ - μ₁))) ^ 2 * (2 : ℝ) ^ (-((γ lam - μ₁ + μ₀) / 2)) := by
  set g := fun u : ℕ => fmu12 f μ₁ μ₂ ((u : ℤ) * 2 ^ μ₀) with hg
  set X := 18 * C * (1 + Real.log ((2 : ℝ) ^ (μ₂ - μ₁))) ^ 2 *
    (2 : ℝ) ^ (-((γ lam - μ₁ + μ₀) / 2)) with hX
  have hpar := UstarTools.parseval_unimodular (μ₂ - μ₀) (g := g) (fun u _ => norm_fmu12 hf _ _ _) 0
  simp only [add_zero] at hpar
  calc ∑ h ∈ range (2 ^ (μ₂ - μ₀)), ∑ k ∈ range (2 ^ (μ₂ - μ₀ - lam)),
        ‖ghat (μ₂ - μ₀) g ((h : ℝ) + k) * ghat (μ₂ - μ₀) g h‖ ^ 2
      = ∑ h ∈ range (2 ^ (μ₂ - μ₀)), ‖ghat (μ₂ - μ₀) g h‖ ^ 2 *
          ∑ k ∈ range (2 ^ (μ₂ - μ₀ - lam)), ‖ghat (μ₂ - μ₀) g ((k : ℝ) + h)‖ ^ 2 := by
        refine sum_congr rfl (fun h _ => ?_)
        rw [mul_sum]
        refine sum_congr rfl (fun k _ => ?_)
        rw [norm_mul, mul_pow, add_comm (h : ℝ)]; ring
    _ ≤ ∑ h ∈ range (2 ^ (μ₂ - μ₀)), ‖ghat (μ₂ - μ₀) g h‖ ^ 2 * X := by
        gcongr with h hh
        exact lemma11 hC hmono hf hcarry hF h01 h12 ha1 ha2 hb h
    _ = X := by rw [← sum_mul, hpar, one_mul]

/-! ## Lemma 11* as used by Part P4b, and Lemma 10* -/

/-- Hypothesis `H:L11` of W0b (§4.2), with `K₁₁ = 36`: for `0 ≤ μ₀ ≤ μ₁ ≤ μ₂`, `μ₂ - μ₁ ≥ 4`,
(a) `μ₁ - μ₀ ≤ λ ≤ (4/5)(μ₂ - μ₀)` and (b) `μ₀ ≤ 10λ`, and every real `t`:
`Σ_{0 ≤ k < 2^{μ₂-μ₀-λ}} |G_{μ₀,μ₂-μ₀}(k + t)|² ≤ 18C(1 + log 2^{μ₂-μ₁})² 2^{-γ₁}
≤ 36 C (log 2^{μ₂-μ₁})² 2^{-γ₁}`, `γ₁ = (γ(λ) - μ₁ + μ₀)/2`. -/
def HypL11 (C : ℝ) (γ : ℝ → ℝ) (f : ℕ → ℂ) : Prop :=
  ∀ μ₀ μ₁ μ₂ lam : ℕ, μ₀ ≤ μ₁ → μ₁ ≤ μ₂ → 4 ≤ μ₂ - μ₁ → μ₁ - μ₀ ≤ lam →
    5 * lam ≤ 4 * (μ₂ - μ₀) → μ₀ ≤ 10 * lam → ∀ t : ℝ,
    ∑ k ∈ range (2 ^ (μ₂ - μ₀ - lam)),
        ‖ghat (μ₂ - μ₀) (fun u => fmu12 f μ₁ μ₂ ((u : ℤ) * 2 ^ μ₀)) ((k : ℝ) + t)‖ ^ 2 ≤
      18 * C * (1 + Real.log ((2 : ℝ) ^ (μ₂ - μ₁))) ^ 2 * (2 : ℝ) ^ (-((γ lam - μ₁ + μ₀) / 2)) ∧
    18 * C * (1 + Real.log ((2 : ℝ) ^ (μ₂ - μ₁))) ^ 2 * (2 : ℝ) ^ (-((γ lam - μ₁ + μ₀) / 2)) ≤
      36 * C * Real.log ((2 : ℝ) ^ (μ₂ - μ₁)) ^ 2 * (2 : ℝ) ^ (-((γ lam - μ₁ + μ₀) / 2))

/-- **Hypothesis H:L11 of W0b holds** for every `f ∈ 𝓕(C, γ)` with `C ≥ 1` and `γ`
non-decreasing: W0b's stated input is discharged. Paper: W0b Hypothesis 4.3 (H:L11), proved in
W0c §2. Fully covered (K₁₁ = 36). -/
theorem hypL11_holds {C : ℝ} (hC : 1 ≤ C) {γ : ℝ → ℝ} (hmono : Monotone γ) {f : ℕ → ℂ}
    (hf : ∀ n, ‖f n‖ = 1) (hcarry : CarryConst C f) (hF : InF γ 10 f) : HypL11 C γ f := by
  intro μ₀ μ₁ μ₂ lam h01 h12 h4 ha1 ha2 hb t
  refine ⟨lemma11 hC hmono hf hcarry hF h01 h12 ha1 ha2 hb t, ?_⟩
  have hP : 0 < (2 : ℝ) ^ (-((γ lam - μ₁ + μ₀) / 2)) := by positivity
  have := L_sq_le h4
  have hC0 : 0 ≤ C := by linarith
  calc 18 * C * (1 + Real.log ((2 : ℝ) ^ (μ₂ - μ₁))) ^ 2 * (2 : ℝ) ^ (-((γ lam - μ₁ + μ₀) / 2))
      ≤ 18 * C * (2 * Real.log ((2 : ℝ) ^ (μ₂ - μ₁)) ^ 2) *
          (2 : ℝ) ^ (-((γ lam - μ₁ + μ₀) / 2)) := by gcongr
    _ = _ := by ring

/-- **Remark L11hyp** (W0c Remark 2.3; W0b proof of Lemma 10*, "Hypotheses of Lemma 11*"):
with `ρ ≥ 1`, `0 ≤ ρ' ≤ ρ`, `μ₂ = μ + 2ρ`, `μ₁ = μ - 2ρ`, `μ₀ = μ₁ - 2ρ'` ((51), (57), (60)) and
(77) with `c = 10` (`3μ ≤ 46ρ`), every `λ` with `(μ₂ - μ₀)/3 ≤ λ ≤ (4/5)(μ₂ - μ₀)` ((94)) satisfies
(a), (b), and `μ₂ - μ₁ = 4ρ ≥ 4`. -/
theorem remark_L11hyp {μ ρ ρ' μ₀ μ₁ μ₂ lam : ℕ} (hρ : 1 ≤ ρ) (hρ' : ρ' ≤ ρ)
    (hμ₂ : μ₂ = μ + 2 * ρ) (hμ₁ : μ₁ + 2 * ρ = μ) (hμ₀ : μ₀ + 2 * ρ' = μ₁)
    (h77 : 3 * μ ≤ 46 * ρ) (h94a : μ₂ - μ₀ ≤ 3 * lam) (h94b : 5 * lam ≤ 4 * (μ₂ - μ₀)) :
    μ₀ ≤ μ₁ ∧ μ₁ ≤ μ₂ ∧ μ₂ - μ₁ = 4 * ρ ∧ 4 ≤ μ₂ - μ₁ ∧ μ₁ - μ₀ ≤ lam ∧
      5 * lam ≤ 4 * (μ₂ - μ₀) ∧ μ₀ ≤ 10 * lam := by
  refine ⟨by omega, by omega, by omega, by omega, by omega, h94b, by omega⟩

/-- **Lemma 10*** (W0b Lemma 4.4 = uniform form of [MR15, Lemma 10], (78*)), with `K₁₁ = 36`.
Under the parts of (S) that it uses (`ρ ≥ 1`, `0 ≤ ρ' ≤ ρ`, `μ₂ = μ + 2ρ`, `μ₁ = μ - 2ρ`,
`μ₀ = μ₁ - 2ρ'`, `P = 2^{μ₂-μ₀}`, `ĝ = G_{μ₀,μ₂-μ₀}`) and (77) with `c = 10`, for every `λ` with
(94) `(μ₂ - μ₀)/3 ≤ λ ≤ (4/5)(μ₂ - μ₀)`:
`Σ_{0 ≤ h < P} Σ_{0 ≤ k < 2^{μ₂-μ₀-λ}} |ĝ(h + k) ĝ(h)|² ≤ 36 C 2^{-γ₁(λ, μ₁-μ₀)} (log 2^{μ₂-μ₁})²`.
Here Lemma 11* is proved (`lemma11`), not assumed. Fully covered. -/
theorem lemma10 {C : ℝ} (hC : 1 ≤ C) {γ : ℝ → ℝ} (hmono : Monotone γ) {f : ℕ → ℂ}
    (hf : ∀ n, ‖f n‖ = 1) (hcarry : CarryConst C f) (hF : InF γ 10 f)
    {μ ρ ρ' μ₀ μ₁ μ₂ lam : ℕ} (hρ : 1 ≤ ρ) (hρ' : ρ' ≤ ρ)
    (hμ₂ : μ₂ = μ + 2 * ρ) (hμ₁ : μ₁ + 2 * ρ = μ) (hμ₀ : μ₀ + 2 * ρ' = μ₁)
    (h77 : 3 * μ ≤ 46 * ρ) (h94a : μ₂ - μ₀ ≤ 3 * lam) (h94b : 5 * lam ≤ 4 * (μ₂ - μ₀)) :
    ∑ h ∈ range (2 ^ (μ₂ - μ₀)), ∑ k ∈ range (2 ^ (μ₂ - μ₀ - lam)),
        ‖ghat (μ₂ - μ₀) (fun u => fmu12 f μ₁ μ₂ ((u : ℤ) * 2 ^ μ₀)) ((h : ℝ) + k) *
          ghat (μ₂ - μ₀) (fun u => fmu12 f μ₁ μ₂ ((u : ℤ) * 2 ^ μ₀)) h‖ ^ 2 ≤
      36 * C * (2 : ℝ) ^ (-((γ lam - μ₁ + μ₀) / 2)) * Real.log ((2 : ℝ) ^ (μ₂ - μ₁)) ^ 2 := by
  obtain ⟨h01, h12, -, h4, ha1, ha2, hb⟩ :=
    remark_L11hyp hρ hρ' hμ₂ hμ₁ hμ₀ h77 h94a h94b
  refine (corL10 hC hmono hf hcarry hF h01 h12 ha1 ha2 hb).trans ?_
  have hP : 0 < (2 : ℝ) ^ (-((γ lam - μ₁ + μ₀) / 2)) := by positivity
  have := L_sq_le h4
  have hC0 : 0 ≤ C := by linarith
  calc 18 * C * (1 + Real.log ((2 : ℝ) ^ (μ₂ - μ₁))) ^ 2 * (2 : ℝ) ^ (-((γ lam - μ₁ + μ₀) / 2))
      ≤ 18 * C * (2 * Real.log ((2 : ℝ) ^ (μ₂ - μ₁)) ^ 2) *
          (2 : ℝ) ^ (-((γ lam - μ₁ + μ₀) / 2)) := by gcongr
    _ = _ := by ring

/-- **(78*) at `λ₀ = 2ρ + 2ρ'` without (77)** (W0b Lemma 4.5 (P4b.2) and Remark 4.6): if
`ρ ≥ 2` and `μ ≤ 15ρ + 14` (from (S2), `ρ = ⌊μ/15⌋`), then `λ₀ = μ₂ - μ₀ - 2ρ` satisfies (a), (b)
and the bound of Lemma 10* holds at `λ = λ₀`, with `2^{μ₂-μ₀-λ₀} = 2^{2ρ}`. Fully covered. -/
theorem lemma10_lam0 {C : ℝ} (hC : 1 ≤ C) {γ : ℝ → ℝ} (hmono : Monotone γ) {f : ℕ → ℂ}
    (hf : ∀ n, ‖f n‖ = 1) (hcarry : CarryConst C f) (hF : InF γ 10 f)
    {μ ρ ρ' μ₀ μ₁ μ₂ : ℕ} (hρ : 2 ≤ ρ) (hρ' : ρ' ≤ ρ)
    (hμ₂ : μ₂ = μ + 2 * ρ) (hμ₁ : μ₁ + 2 * ρ = μ) (hμ₀ : μ₀ + 2 * ρ' = μ₁)
    (hS2 : μ ≤ 15 * ρ + 14) :
    ∑ h ∈ range (2 ^ (μ₂ - μ₀)), ∑ k ∈ range (2 ^ (2 * ρ)),
        ‖ghat (μ₂ - μ₀) (fun u => fmu12 f μ₁ μ₂ ((u : ℤ) * 2 ^ μ₀)) ((h : ℝ) + k) *
          ghat (μ₂ - μ₀) (fun u => fmu12 f μ₁ μ₂ ((u : ℤ) * 2 ^ μ₀)) h‖ ^ 2 ≤
      36 * C * (2 : ℝ) ^ (-((γ ((2 * ρ + 2 * ρ' : ℕ) : ℝ) - μ₁ + μ₀) / 2)) *
        Real.log ((2 : ℝ) ^ (μ₂ - μ₁)) ^ 2 := by
  have h01 : μ₀ ≤ μ₁ := by omega
  have h12 : μ₁ ≤ μ₂ := by omega
  have h4 : 4 ≤ μ₂ - μ₁ := by omega
  have hk : μ₂ - μ₀ - (2 * ρ + 2 * ρ') = 2 * ρ := by omega
  have h := corL10 hC hmono hf hcarry hF (lam := 2 * ρ + 2 * ρ') h01 h12 (by omega) (by omega)
    (by omega)
  rw [hk] at h
  refine h.trans ?_
  have hP : 0 < (2 : ℝ) ^ (-((γ ((2 * ρ + 2 * ρ' : ℕ) : ℝ) - μ₁ + μ₀) / 2)) := by positivity
  have := L_sq_le h4
  have hC0 : 0 ≤ C := by linarith
  calc 18 * C * (1 + Real.log ((2 : ℝ) ^ (μ₂ - μ₁))) ^ 2 *
        (2 : ℝ) ^ (-((γ ((2 * ρ + 2 * ρ' : ℕ) : ℝ) - μ₁ + μ₀) / 2))
      ≤ 18 * C * (2 * Real.log ((2 : ℝ) ^ (μ₂ - μ₁)) ^ 2) *
          (2 : ℝ) ^ (-((γ ((2 * ρ + 2 * ρ' : ℕ) : ℝ) - μ₁ + μ₀) / 2)) := by gcongr
    _ = _ := by ring

#print axioms lemma11
#print axioms lemma11_36
#print axioms corL10
#print axioms hypL11_holds
#print axioms remark_L11hyp
#print axioms lemma10
#print axioms lemma10_lam0
#print axioms cbound
#print axioms card_exc_le
#print axioms G1_abstract
#print axioms G2_bound
#print axioms G1_form
#print axioms gfun_eq
#print axioms minsum_le
#print axioms fourier_inv

end DigitSums.UstarLemma11
