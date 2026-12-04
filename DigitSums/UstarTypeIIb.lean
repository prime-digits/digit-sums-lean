import DigitSums.UstarLemma11
import DigitSums.UstarLemma9
import DigitSums.UstarPrimes
import DigitSums.UstarTypeIIa

/-!
# Theorem U* (MU26), package U8: the type II estimate, part P4b (blueprint W34–W38)

Source: `notes/round4-2026-11-25/lean-ledger/ustar/W0b-L9-P4b-full.tex`, §§4–7 (setting (S),
Lemma E, the expansion (71) (Lemma 5.1, (W.11)), the split (72), Lemma 6.1 (a)–(f) =
[MR15, (73)–(85)] with the changes P4b.1–P4b.6, N1 and M5, and §7 (output to P4c)); the note's
`sections/P4b.tex`; blueprint `BLUEPRINT-USTAR.md` §2.5 and packages W34–W38. Only `q = 2`.

Main results (all without `sorry`/axioms; `f ∈ 𝓕(C, γ)` means `C ≥ 1`, `γ` monotone, `f`
unimodular, `CarryConst C f`, `InF γ 10 f`):
* W34–W35: `S4` (W0b (W.9)), `expansion71` (`S₄ = ` the right side of (71), W0b Lemma 5.1),
  `split72` (`S₄ = S₄' + S₄''`).
* W36: `diag_bound` ((73)+(74): `|S₄'(r,s)| ≤ S₈(r) Σ_h V_s(h)`), `VS_sum` (the `s`-sum of (75)),
  `A_rho_le` (`A_ρ ≤ 6ρ`), `msum_le` (`|h₁r| ≤ 2^{μ₂-1}` via `2Hr ≤ 2^{μ₂}`, change P4b.1).
* W37: `S8_split` (N1), `S8p_le80` ((80), Lemma 10* = `UstarLemma11.lemma10_lam0` applied at
  `λ₀ = 2ρ + 2ρ'`, M5 factor kept), `avg_S8`, `bound84` ((84), `K₈₄ = 3480`, `K84_eq`).
* W38: `S8pp_le` ((82)), `S8ppp_le` + `const83_lt` ((83)), `bound85` ((85)), `P4b_main` (the
  P4b conclusion: average of `|S₄|`), `P4b_output` (×`40·2^{3μ+3ν}`, the terms of (86*)),
  `vaaler_coeffs` (the coefficient clauses from `UstarLemma9.VaalerStrong`).

The only external input is the coefficient family `a`: P4b's theorems take its three properties
(`|a_h| ≤ α`, `|a_h| ≤ 1/(π|h|)`, `Σ|a_h| ≤ 4 + (2/π)log⁺(αH)`) as hypotheses; `vaaler_coeffs`
supplies them from `UstarLemma9.VaalerStrong`. The conjugation symmetry `a_{-h} = conj a_h` is not
used (the diagonal weight is written `|a_{-h₁}||a_{h₁}|`). Lemma 11* is proved upstream.

Status: Lean-checked (kernel); statement fidelity not yet refereed.
-/

namespace DigitSums.UstarTypeIIb

open Finset Real DigitSums DigitSums.UstarDefs DigitSums.UstarTools ComplexConjugate

/-! ## Generic helpers -/

theorem ee_add_intR (x : ℝ) (k : ℤ) : ee (x + k) = ee x := by
  rw [ee_add, (ee_eq_one_iff (k : ℝ)).2 ⟨k, rfl⟩, mul_one]

/-- A `P`-periodic real function on `ℤ` has the same sum over `h + c`, `0 ≤ h < P`, as over
`0 ≤ h < P`. -/
theorem sum_range_shift {F : ℤ → ℝ} {P : ℕ} (hper : ∀ n, F (n + P) = F n) (c : ℤ) :
    ∑ h ∈ range P, F ((h : ℤ) + c) = ∑ h ∈ range P, F h := by
  rw [← sum_Ico_block_int hper c]
  refine sum_nbij' (fun h : ℕ => (h : ℤ) + c) (fun x => (x - c).toNat) ?_ ?_ ?_ ?_ ?_
  · intro a ha; simp only [mem_range, mem_Ico] at ha ⊢; omega
  · intro a ha; simp only [mem_range, mem_Ico] at ha ⊢; omega
  · intro a _; simp
  · intro a ha; simp only [mem_Ico] at ha; omega
  · intro a _; rfl

theorem minSin_neg (U ξ : ℝ) : minSin U (-ξ) = minSin U ξ := by
  unfold minSin
  simp only [show π * -ξ = -(π * ξ) by ring, Real.sin_neg, neg_eq_zero, abs_neg]

/-- `Σ_{1 ≤ j < n} j^{-3} ≤ 29/24` (W0b Lemma 2.4(b) uses `≤ 1.2176`; `29/24 < 1.2084`). -/
theorem cube_aux (n : ℕ) :
    ∑ j ∈ Ico 1 (n + 3), 1 / (j : ℝ) ^ 3 + 1 / (2 * ((n : ℝ) + 2) * ((n : ℝ) + 3)) ≤ 29 / 24 := by
  induction n with
  | zero => norm_num [Finset.sum_Ico_succ_top]
  | succ n ih =>
    rw [show n + 1 + 3 = (n + 3) + 1 by ring, sum_Ico_succ_top (by omega)]
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have key : 1 / (((n + 3 : ℕ) : ℝ)) ^ 3 + 1 / (2 * (((n + 1 : ℕ) : ℝ) + 2) * (((n + 1 : ℕ) : ℝ) + 3))
        ≤ 1 / (2 * ((n : ℝ) + 2) * ((n : ℝ) + 3)) := by
      push_cast
      rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
        (by positivity)]
      nlinarith [sq_nonneg (n : ℝ), mul_nonneg hn (sq_nonneg (n : ℝ))]
    linarith

theorem cube_sum (n : ℕ) : ∑ j ∈ Ico 1 n, 1 / (j : ℝ) ^ 3 ≤ 29 / 24 := by
  have h1 : ∑ j ∈ Ico 1 n, 1 / (j : ℝ) ^ 3 ≤ ∑ j ∈ Ico 1 (n + 3), 1 / (j : ℝ) ^ 3 :=
    sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico_right (by omega)) (fun _ _ _ => by positivity)
  have h2 := cube_aux n
  have h3 : 0 ≤ 1 / (2 * ((n : ℝ) + 2) * ((n : ℝ) + 3)) := by positivity
  linarith

/-! ## The function `g`, its transform `ĝ` and `S₇` -/

section G

variable (f : ℕ → ℂ) (μ₀ μ₁ μ₂ : ℕ)

/-- `g(k) = f_{μ₁,μ₂}(2^{μ₀} k)` for `k ∈ ℤ` ([MR15, (62)], (S5)). -/
noncomputable def gZ (k : ℤ) : ℂ := fmu12 f μ₁ μ₂ (k * 2 ^ μ₀)

/-- `ĝ(t) = P^{-1} Σ_{0≤u<P} g(u) e(-ut/P)`, `P = 2^{μ₂-μ₀}` ((71), (S5)); this is
`G_{μ₀,μ₂-μ₀}(t)` of (91), (93), the transform used in `UstarLemma11`. -/
noncomputable def gh (t : ℝ) : ℂ :=
  ghat (μ₂ - μ₀) (fun u => fmu12 f μ₁ μ₂ ((u : ℤ) * 2 ^ μ₀)) t

/-- `S₇(k) = Σ_{0≤h<P} |ĝ(h + k) ĝ(h)|²` ((74), in the orientation of (78*); `S₇` is even,
`S7_neg`). -/
noncomputable def S7 (k : ℤ) : ℝ :=
  ∑ h ∈ range (2 ^ (μ₂ - μ₀)), ‖gh f μ₀ μ₁ μ₂ ((h : ℝ) + k) * gh f μ₀ μ₁ μ₂ h‖ ^ 2

end G

section GProps

variable {f : ℕ → ℂ} {μ₀ μ₁ μ₂ : ℕ}

theorem gZ_periodic (h02 : μ₀ ≤ μ₂) (h12 : μ₁ ≤ μ₂) (k : ℤ) :
    gZ f μ₀ μ₁ μ₂ (k + 2 ^ (μ₂ - μ₀)) = gZ f μ₀ μ₁ μ₂ k := by
  unfold gZ
  have e : (k + 2 ^ (μ₂ - μ₀)) * (2 : ℤ) ^ μ₀ = k * 2 ^ μ₀ + 1 * 2 ^ μ₂ := by
    rw [add_mul, ← pow_add, Nat.sub_add_cancel h02, one_mul]
  rw [e, fmu12_periodic f h12]

theorem gZ_natCast (u : ℕ) : gZ f μ₀ μ₁ μ₂ (u : ℤ) = fmu12 f μ₁ μ₂ ((u : ℤ) * 2 ^ μ₀) := rfl

theorem norm_gZ (hf : ∀ n, ‖f n‖ = 1) (k : ℤ) : ‖gZ f μ₀ μ₁ μ₂ k‖ = 1 := norm_fmu12 hf _ _ _

theorem gh_add_period (t : ℝ) : gh f μ₀ μ₁ μ₂ (t + 2 ^ (μ₂ - μ₀)) = gh f μ₀ μ₁ μ₂ t := by
  unfold gh ghat
  refine congrArg (HMul.hMul _) (sum_congr rfl (fun u _ => ?_))
  congr 1
  have : -((u : ℝ) * (t + 2 ^ (μ₂ - μ₀)) / 2 ^ (μ₂ - μ₀)) =
      -((u : ℝ) * t / 2 ^ (μ₂ - μ₀)) + ((-(u : ℤ) : ℤ) : ℝ) := by
    push_cast; field_simp; ring
  rw [this, ee_add_intR]

theorem gh_add_int_period (t : ℝ) (j : ℤ) :
    gh f μ₀ μ₁ μ₂ (t + j * 2 ^ (μ₂ - μ₀)) = gh f μ₀ μ₁ μ₂ t := by
  unfold gh ghat
  refine congrArg (HMul.hMul _) (sum_congr rfl (fun u _ => ?_))
  congr 1
  have : -((u : ℝ) * (t + j * 2 ^ (μ₂ - μ₀)) / 2 ^ (μ₂ - μ₀)) =
      -((u : ℝ) * t / 2 ^ (μ₂ - μ₀)) + ((-(u * j : ℤ) : ℤ) : ℝ) := by
    push_cast; field_simp; ring
  rw [this, ee_add_intR]

/-- (81) with a shift: `Σ_{0≤h<P} |ĝ(h + t)|² = 1`. -/
theorem parseval_gh (hf : ∀ n, ‖f n‖ = 1) (t : ℝ) :
    ∑ h ∈ range (2 ^ (μ₂ - μ₀)), ‖gh f μ₀ μ₁ μ₂ ((h : ℝ) + t)‖ ^ 2 = 1 :=
  parseval_unimodular (μ₂ - μ₀) (fun _ _ => norm_fmu12 hf _ _ _) t

theorem parseval_gh0 (hf : ∀ n, ‖f n‖ = 1) :
    ∑ h ∈ range (2 ^ (μ₂ - μ₀)), ‖gh f μ₀ μ₁ μ₂ (h : ℝ)‖ ^ 2 = 1 := by
  have := parseval_gh (μ₀ := μ₀) (μ₁ := μ₁) (μ₂ := μ₂) hf 0
  simpa only [add_zero] using this

theorem S7_nonneg (k : ℤ) : 0 ≤ S7 f μ₀ μ₁ μ₂ k := sum_nonneg (fun _ _ => by positivity)

theorem S7_periodic (k : ℤ) : S7 f μ₀ μ₁ μ₂ (k + (2 ^ (μ₂ - μ₀) : ℕ)) = S7 f μ₀ μ₁ μ₂ k := by
  unfold S7
  refine sum_congr rfl (fun h _ => ?_)
  have : (h : ℝ) + ((k + ((2 ^ (μ₂ - μ₀) : ℕ) : ℤ) : ℤ) : ℝ) = ((h : ℝ) + k) + 2 ^ (μ₂ - μ₀) := by
    push_cast; ring
  rw [this, gh_add_period]

/-- `S₇` is even (W0b Lemma E (E6)). -/
theorem S7_neg (k : ℤ) : S7 f μ₀ μ₁ μ₂ (-k) = S7 f μ₀ μ₁ μ₂ k := by
  set F : ℤ → ℝ := fun n => ‖gh f μ₀ μ₁ μ₂ ((n : ℝ) + ((-k : ℤ) : ℝ)) * gh f μ₀ μ₁ μ₂ n‖ ^ 2 with hF
  have hper : ∀ n, F (n + (2 ^ (μ₂ - μ₀) : ℕ)) = F n := by
    intro n; simp only [hF]
    have e1 : (((n + ((2 ^ (μ₂ - μ₀) : ℕ) : ℤ) : ℤ) : ℝ) + ((-k : ℤ) : ℝ)) =
        ((n : ℝ) + ((-k : ℤ) : ℝ)) + 2 ^ (μ₂ - μ₀) := by push_cast; ring
    have e2 : (((n + ((2 ^ (μ₂ - μ₀) : ℕ) : ℤ) : ℤ) : ℝ)) = (n : ℝ) + 2 ^ (μ₂ - μ₀) := by
      push_cast; ring
    rw [e1, e2, gh_add_period, gh_add_period]
  have h1 : S7 f μ₀ μ₁ μ₂ (-k) = ∑ h ∈ range (2 ^ (μ₂ - μ₀)), F h := by
    unfold S7; refine sum_congr rfl (fun h _ => ?_); simp only [hF]; push_cast; rfl
  rw [h1, ← sum_range_shift hper k]
  unfold S7
  refine sum_congr rfl (fun h _ => ?_)
  simp only [hF]
  have e1 : (((h : ℤ) + k : ℤ) : ℝ) + ((-k : ℤ) : ℝ) = (h : ℝ) := by push_cast; ring
  have e2 : (((h : ℤ) + k : ℤ) : ℝ) = (h : ℝ) + k := by push_cast; ring
  rw [e1, e2, mul_comm]

/-- (E6): `Σ_{0≤k<P} S₇(k) = 1`. -/
theorem S7_sum_range (hf : ∀ n, ‖f n‖ = 1) :
    ∑ k ∈ range (2 ^ (μ₂ - μ₀)), S7 f μ₀ μ₁ μ₂ k = 1 := by
  unfold S7
  rw [sum_comm]
  have : ∀ h ∈ range (2 ^ (μ₂ - μ₀)), ∑ k ∈ range (2 ^ (μ₂ - μ₀)),
      ‖gh f μ₀ μ₁ μ₂ ((h : ℝ) + ((k : ℤ) : ℝ)) * gh f μ₀ μ₁ μ₂ h‖ ^ 2 =
      ‖gh f μ₀ μ₁ μ₂ h‖ ^ 2 := by
    intro h _
    have hp := parseval_gh (μ₀ := μ₀) (μ₁ := μ₁) (μ₂ := μ₂) hf (h : ℝ)
    calc _ = ∑ k ∈ range (2 ^ (μ₂ - μ₀)), ‖gh f μ₀ μ₁ μ₂ ((k : ℝ) + h)‖ ^ 2 *
          ‖gh f μ₀ μ₁ μ₂ h‖ ^ 2 := by
          refine sum_congr rfl (fun k _ => ?_)
          rw [norm_mul, mul_pow, Int.cast_natCast, add_comm (h : ℝ)]
      _ = _ := by rw [← sum_mul, hp, one_mul]
  rw [sum_congr rfl this, parseval_gh0 hf]

/-- `S₇` as a function on `ℕ` is `P`-periodic. -/
theorem S7_nat_periodic (n : ℕ) :
    S7 f μ₀ μ₁ μ₂ (((n + 2 ^ (μ₂ - μ₀) : ℕ) : ℤ)) = S7 f μ₀ μ₁ μ₂ (n : ℤ) := by
  rw [show (((n + 2 ^ (μ₂ - μ₀) : ℕ) : ℤ)) = (n : ℤ) + ((2 ^ (μ₂ - μ₀) : ℕ) : ℤ) by push_cast; ring,
    S7_periodic]

/-- (E6): over a block of exactly `P` consecutive naturals, `S₇` sums to `1`. -/
theorem S7_block (hf : ∀ n, ‖f n‖ = 1) (a : ℕ) :
    ∑ k ∈ Ioc a (a + 2 ^ (μ₂ - μ₀)), S7 f μ₀ μ₁ μ₂ (k : ℤ) = 1 := by
  have e : Ioc a (a + 2 ^ (μ₂ - μ₀)) = Ico (a + 1) (a + 1 + 2 ^ (μ₂ - μ₀)) := by
    ext x; simp only [mem_Ioc, mem_Ico]; omega
  rw [e, sum_Ico_block_nat (F := fun k : ℕ => S7 f μ₀ μ₁ μ₂ (k : ℤ)) (fun n => S7_nat_periodic n)]
  exact S7_sum_range hf

/-- (E6): over at most `P` consecutive naturals, `S₇` sums to at most `1`. -/
theorem S7_Ioc_le (hf : ∀ n, ‖f n‖ = 1) {a b : ℕ} (hab : b ≤ a + 2 ^ (μ₂ - μ₀)) :
    ∑ k ∈ Ioc a b, S7 f μ₀ μ₁ μ₂ (k : ℤ) ≤ 1 := by
  rw [← S7_block (μ₁ := μ₁) hf a]
  exact sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc_right hab) (fun _ _ _ => S7_nonneg _)

end GProps

/-! ## W34: Fourier inversion and the two inner sums `U₀`, `U₁` of the expansion (71) -/

section Expansion

variable {f : ℕ → ℂ} {μ₀ μ₁ μ₂ : ℕ}

theorem gZ_add_mul (h02 : μ₀ ≤ μ₂) (h12 : μ₁ ≤ μ₂) (k j : ℤ) :
    gZ f μ₀ μ₁ μ₂ (k + j * 2 ^ (μ₂ - μ₀)) = gZ f μ₀ μ₁ μ₂ k := by
  unfold gZ
  have e : (k + j * 2 ^ (μ₂ - μ₀)) * (2 : ℤ) ^ μ₀ = k * 2 ^ μ₀ + j * 2 ^ μ₂ := by
    rw [add_mul, mul_assoc, ← pow_add, Nat.sub_add_cancel h02]
  rw [e, fmu12_periodic f h12]

/-- `Σ_{0≤u<P} g(u) e(-ut/P) = P ĝ(t)`. -/
theorem gh_sum (t : ℝ) :
    ∑ u ∈ range (2 ^ (μ₂ - μ₀)), gZ f μ₀ μ₁ μ₂ (u : ℤ) * ee (-((u : ℝ) * t / 2 ^ (μ₂ - μ₀))) =
      (2 : ℂ) ^ (μ₂ - μ₀) * gh f μ₀ μ₁ μ₂ t := by
  unfold gh ghat
  rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ two_ne_zero), one_mul]
  rfl

/-- Fourier inversion mod `P` (W0b Lemma 2.1 with periodicity): `g(v) = Σ_{0≤l<P} ĝ(l) e(lv/P)`
for every `v ∈ ℤ`. -/
theorem gZ_inv (h02 : μ₀ ≤ μ₂) (h12 : μ₁ ≤ μ₂) (v : ℤ) :
    gZ f μ₀ μ₁ μ₂ v =
      ∑ l ∈ range (2 ^ (μ₂ - μ₀)), gh f μ₀ μ₁ μ₂ l * ee ((l : ℝ) * v / 2 ^ (μ₂ - μ₀)) := by
  have hN : 0 < 2 ^ (μ₂ - μ₀) := by positivity
  have hNZ : (0 : ℤ) < 2 ^ (μ₂ - μ₀) := by positivity
  have hn0 : 0 ≤ v % (2 ^ (μ₂ - μ₀) : ℤ) := Int.emod_nonneg _ hNZ.ne'
  have hnlt : (v % (2 ^ (μ₂ - μ₀) : ℤ)).toNat < 2 ^ (μ₂ - μ₀) := by
    have := Int.emod_lt_of_pos v hNZ
    have h2 : ((2 ^ (μ₂ - μ₀) : ℕ) : ℤ) = 2 ^ (μ₂ - μ₀) := by push_cast; rfl
    omega
  have hcast : (((v % (2 ^ (μ₂ - μ₀) : ℤ)).toNat : ℕ) : ℤ) = v % (2 ^ (μ₂ - μ₀) : ℤ) :=
    Int.toNat_of_nonneg hn0
  have hv : v = (((v % (2 ^ (μ₂ - μ₀) : ℤ)).toNat : ℕ) : ℤ) +
      (v / (2 ^ (μ₂ - μ₀) : ℤ)) * 2 ^ (μ₂ - μ₀) := by
    have := Int.emod_add_ediv_mul v (2 ^ (μ₂ - μ₀))
    rw [hcast]; linarith
  have h1 : gZ f μ₀ μ₁ μ₂ v = gZ f μ₀ μ₁ μ₂ (((v % (2 ^ (μ₂ - μ₀) : ℤ)).toNat : ℕ) : ℤ) := by
    conv_lhs => rw [hv]
    exact gZ_add_mul h02 h12 _ _
  rw [h1, UstarLemma11.fourier_inv hN (fun u => gZ f μ₀ μ₁ μ₂ (u : ℤ)) hnlt]
  refine sum_congr rfl (fun l _ => ?_)
  have hg : (((2 ^ (μ₂ - μ₀) : ℕ) : ℂ))⁻¹ * ∑ u ∈ range (2 ^ (μ₂ - μ₀)),
      gZ f μ₀ μ₁ μ₂ (u : ℤ) * ee (-((u : ℝ) * l / ((2 ^ (μ₂ - μ₀) : ℕ) : ℝ))) =
      gh f μ₀ μ₁ μ₂ l := by
    unfold gh ghat
    push_cast
    rfl
  have he : ee ((((v % (2 ^ (μ₂ - μ₀) : ℤ)).toNat : ℕ) : ℝ) * l / ((2 ^ (μ₂ - μ₀) : ℕ) : ℝ)) =
      ee ((l : ℝ) * v / 2 ^ (μ₂ - μ₀)) := by
    have : (l : ℝ) * (v : ℝ) / 2 ^ (μ₂ - μ₀) =
        (((v % (2 ^ (μ₂ - μ₀) : ℤ)).toNat : ℕ) : ℝ) * l / ((2 ^ (μ₂ - μ₀) : ℕ) : ℝ) +
          ((l * (v / (2 ^ (μ₂ - μ₀) : ℤ)) : ℤ) : ℝ) := by
      have hvR : (v : ℝ) = ((((v % (2 ^ (μ₂ - μ₀) : ℤ)).toNat : ℕ) : ℤ) : ℝ) +
          ((v / (2 ^ (μ₂ - μ₀) : ℤ) : ℤ) : ℝ) * 2 ^ (μ₂ - μ₀) := by
        conv_lhs => rw [hv]
        push_cast; ring
      rw [hvR]; push_cast; field_simp
    rw [this, ee_add_intR]
  rw [hg, he]

theorem conj_gZ_inv (h02 : μ₀ ≤ μ₂) (h12 : μ₁ ≤ μ₂) (v : ℤ) :
    conj (gZ f μ₀ μ₁ μ₂ v) =
      ∑ l ∈ range (2 ^ (μ₂ - μ₀)), conj (gh f μ₀ μ₁ μ₂ l) * ee (-((l : ℝ) * v / 2 ^ (μ₂ - μ₀))) := by
  rw [gZ_inv h02 h12 v, map_sum]
  refine sum_congr rfl (fun l _ => ?_)
  rw [map_mul, conj_ee]

/-- `U₀` of W0b Lemma 5.1, in the orientation `k = -h₂`:
`Σ_{0≤u<P} e(-hu/P) g(u) conj g(u + c) = P Σ_{0≤k<P} ĝ(h + k) conj ĝ(k) e(-kc/P)`. -/
theorem U0_eq (h02 : μ₀ ≤ μ₂) (h12 : μ₁ ≤ μ₂) (h c : ℤ) :
    ∑ u ∈ range (2 ^ (μ₂ - μ₀)), ee (-((h : ℝ) * u / 2 ^ (μ₂ - μ₀))) *
        (gZ f μ₀ μ₁ μ₂ (u : ℤ) * conj (gZ f μ₀ μ₁ μ₂ ((u : ℤ) + c))) =
      (2 : ℂ) ^ (μ₂ - μ₀) * ∑ k ∈ range (2 ^ (μ₂ - μ₀)),
        gh f μ₀ μ₁ μ₂ ((h : ℝ) + k) * conj (gh f μ₀ μ₁ μ₂ k) *
          ee (-((k : ℝ) * c / 2 ^ (μ₂ - μ₀))) := by
  simp only [conj_gZ_inv h02 h12, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl (fun k _ => ?_)
  have e : ∀ u ∈ range (2 ^ (μ₂ - μ₀)), ee (-((h : ℝ) * u / 2 ^ (μ₂ - μ₀))) *
      (gZ f μ₀ μ₁ μ₂ (u : ℤ) * (conj (gh f μ₀ μ₁ μ₂ k) *
        ee (-((k : ℝ) * (((u : ℤ) + c : ℤ) : ℝ) / 2 ^ (μ₂ - μ₀))))) =
      (conj (gh f μ₀ μ₁ μ₂ k) * ee (-((k : ℝ) * c / 2 ^ (μ₂ - μ₀)))) *
        (gZ f μ₀ μ₁ μ₂ (u : ℤ) * ee (-((u : ℝ) * ((h : ℝ) + k) / 2 ^ (μ₂ - μ₀)))) := by
    intro u _
    have : ee (-((h : ℝ) * u / 2 ^ (μ₂ - μ₀))) *
        ee (-((k : ℝ) * (((u : ℤ) + c : ℤ) : ℝ) / 2 ^ (μ₂ - μ₀))) =
        ee (-((k : ℝ) * c / 2 ^ (μ₂ - μ₀))) * ee (-((u : ℝ) * ((h : ℝ) + k) / 2 ^ (μ₂ - μ₀))) := by
      rw [← ee_add, ← ee_add]; congr 1; push_cast; ring
    calc _ = conj (gh f μ₀ μ₁ μ₂ k) * gZ f μ₀ μ₁ μ₂ (u : ℤ) *
          (ee (-((h : ℝ) * u / 2 ^ (μ₂ - μ₀))) *
            ee (-((k : ℝ) * (((u : ℤ) + c : ℤ) : ℝ) / 2 ^ (μ₂ - μ₀)))) := by ring
      _ = _ := by rw [this]; ring
  rw [sum_congr rfl e, ← mul_sum, gh_sum]
  ring

/-- `U₁` of W0b Lemma 5.1:
`Σ_{0≤u<P} e(-hu/P) conj g(u) g(u + c) = P Σ_{0≤k<P} conj ĝ(k - h) ĝ(k) e(kc/P)`. -/
theorem U1_eq (h02 : μ₀ ≤ μ₂) (h12 : μ₁ ≤ μ₂) (h c : ℤ) :
    ∑ u ∈ range (2 ^ (μ₂ - μ₀)), ee (-((h : ℝ) * u / 2 ^ (μ₂ - μ₀))) *
        (conj (gZ f μ₀ μ₁ μ₂ (u : ℤ)) * gZ f μ₀ μ₁ μ₂ ((u : ℤ) + c)) =
      (2 : ℂ) ^ (μ₂ - μ₀) * ∑ k ∈ range (2 ^ (μ₂ - μ₀)),
        conj (gh f μ₀ μ₁ μ₂ ((k : ℝ) - h)) * gh f μ₀ μ₁ μ₂ k *
          ee ((k : ℝ) * c / 2 ^ (μ₂ - μ₀)) := by
  simp only [gZ_inv h02 h12 ((_ : ℤ) + c), mul_sum]
  rw [sum_comm]
  refine sum_congr rfl (fun k _ => ?_)
  have e : ∀ u ∈ range (2 ^ (μ₂ - μ₀)), ee (-((h : ℝ) * u / 2 ^ (μ₂ - μ₀))) *
      (conj (gZ f μ₀ μ₁ μ₂ (u : ℤ)) * (gh f μ₀ μ₁ μ₂ k *
        ee ((k : ℝ) * (((u : ℤ) + c : ℤ) : ℝ) / 2 ^ (μ₂ - μ₀)))) =
      (gh f μ₀ μ₁ μ₂ k * ee ((k : ℝ) * c / 2 ^ (μ₂ - μ₀))) *
        conj (gZ f μ₀ μ₁ μ₂ (u : ℤ) * ee (-((u : ℝ) * ((k : ℝ) - h) / 2 ^ (μ₂ - μ₀)))) := by
    intro u _
    have : ee (-((h : ℝ) * u / 2 ^ (μ₂ - μ₀))) *
        ee ((k : ℝ) * (((u : ℤ) + c : ℤ) : ℝ) / 2 ^ (μ₂ - μ₀)) =
        ee ((k : ℝ) * c / 2 ^ (μ₂ - μ₀)) * ee (-(-((u : ℝ) * ((k : ℝ) - h) / 2 ^ (μ₂ - μ₀)))) := by
      rw [← ee_add, ← ee_add]; congr 1; push_cast; ring
    rw [map_mul, conj_ee]
    calc _ = gh f μ₀ μ₁ μ₂ k * conj (gZ f μ₀ μ₁ μ₂ (u : ℤ)) *
          (ee (-((h : ℝ) * u / 2 ^ (μ₂ - μ₀))) *
            ee ((k : ℝ) * (((u : ℤ) + c : ℤ) : ℝ) / 2 ^ (μ₂ - μ₀))) := by ring
      _ = _ := by rw [this]; ring
  rw [sum_congr rfl e, ← mul_sum, ← map_sum, gh_sum, map_mul, map_pow]
  simp only [map_ofNat]
  ring

end Expansion

/-! ## W34–W35: `S₄`, the expansion (71) and the split (72) -/

section S4Def

variable (f : ℕ → ℂ) (μ₀ μ₁ μ₂ : ℕ) (a : ℤ → ℂ) (H : ℕ)

/-- Vaaler's polynomial `A(x) = Σ_{|h|≤H} a_h e(hx)` (W0b Lemma 2.5, (S6)), for an arbitrary
coefficient family `a`. -/
noncomputable def Apoly (x : ℝ) : ℂ := ∑ h ∈ Icc (-(H : ℤ)) H, a h * ee (h * x)

/-- **`S₄(r,s)`** of W0b (W.9) = the note's §P4a:output = [MR15, p. 2614] with the conjugations
written out, for arbitrary finite ranges `Ms ∋ m`, `Ns ∋ n` (in P4a: `m ∈ I₂(M,s)`,
`N/2 < n ≤ N`) and `σ = 2^{μ₁-μ₀} s`:
`Σ_m Σ_n Σ_{0≤u₀<P} Σ_{0≤u₁<P} A(mn/2^{μ₂} - u₀/P) A((mn+mr)/2^{μ₂} - u₁/P)
 g(u₁+σn+σr) conj g(u₁) conj g(u₀+σn) g(u₀)`. -/
noncomputable def S4 (Ms Ns : Finset ℤ) (r s : ℕ) : ℂ :=
  ∑ m ∈ Ms, ∑ n ∈ Ns, ∑ u₀ ∈ range (2 ^ (μ₂ - μ₀)), ∑ u₁ ∈ range (2 ^ (μ₂ - μ₀)),
    Apoly a H ((m : ℝ) * n / 2 ^ μ₂ - (u₀ : ℝ) / 2 ^ (μ₂ - μ₀)) *
    Apoly a H (((m : ℝ) * n + m * r) / 2 ^ μ₂ - (u₁ : ℝ) / 2 ^ (μ₂ - μ₀)) *
    (gZ f μ₀ μ₁ μ₂ ((u₁ : ℤ) + 2 ^ (μ₁ - μ₀) * s * n + 2 ^ (μ₁ - μ₀) * s * r) *
      conj (gZ f μ₀ μ₁ μ₂ (u₁ : ℤ)) *
      conj (gZ f μ₀ μ₁ μ₂ ((u₀ : ℤ) + 2 ^ (μ₁ - μ₀) * s * n)) * gZ f μ₀ μ₁ μ₂ (u₀ : ℤ))

/-- The `ĝ`-coefficient of (71) (with `k = -h₂ mod P`):
`ĝ(h₀+k) conj ĝ(k) conj ĝ(h₃-h₁) ĝ(h₃) e(h₃σr/P)`. -/
noncomputable def Xg (r s : ℕ) (h₀ h₁ : ℤ) (k h₃ : ℕ) : ℂ :=
  gh f μ₀ μ₁ μ₂ ((h₀ : ℝ) + k) * conj (gh f μ₀ μ₁ μ₂ k) *
    conj (gh f μ₀ μ₁ μ₂ ((h₃ : ℝ) - h₁)) * gh f μ₀ μ₁ μ₂ h₃ *
    ee ((h₃ : ℝ) * ((2 : ℝ) ^ (μ₁ - μ₀) * s * r) / 2 ^ (μ₂ - μ₀))

/-- The phase of (71): `((h₀+h₁)mn + h₁mr)/2^{μ₂} + (h₃-k)σn/P`. -/
noncomputable def phase (r s : ℕ) (h₀ h₁ : ℤ) (k h₃ : ℕ) (m n : ℤ) : ℝ :=
  (((h₀ : ℝ) + h₁) * m * n + h₁ * m * r) / 2 ^ μ₂ +
    ((h₃ : ℝ) - k) * ((2 : ℝ) ^ (μ₁ - μ₀) * s) * n / 2 ^ (μ₂ - μ₀)

/-- The double exponential sum over `m, n` in (71). -/
noncomputable def Tm (Ms Ns : Finset ℤ) (r s : ℕ) (h₀ h₁ : ℤ) (k h₃ : ℕ) : ℂ :=
  ∑ m ∈ Ms, ∑ n ∈ Ns, ee (phase μ₀ μ₁ μ₂ r s h₀ h₁ k h₃ m n)

/-- The `(h₀, h₁)`-term of (71). -/
noncomputable def Term (Ms Ns : Finset ℤ) (r s : ℕ) (h₀ h₁ : ℤ) : ℂ :=
  a h₀ * a h₁ * ∑ k ∈ range (2 ^ (μ₂ - μ₀)), ∑ h₃ ∈ range (2 ^ (μ₂ - μ₀)),
    Xg f μ₀ μ₁ μ₂ r s h₀ h₁ k h₃ * Tm μ₀ μ₁ μ₂ Ms Ns r s h₀ h₁ k h₃

/-- The right side of (71): `P² Σ_{|h₀|,|h₁|≤H} (h₀,h₁)-term`. -/
noncomputable def S4exp (Ms Ns : Finset ℤ) (r s : ℕ) : ℂ :=
  ((2 : ℂ) ^ (μ₂ - μ₀)) ^ 2 * ∑ h₀ ∈ Icc (-(H : ℤ)) H, ∑ h₁ ∈ Icc (-(H : ℤ)) H,
    Term f μ₀ μ₁ μ₂ a Ms Ns r s h₀ h₁

/-- (72): the diagonal part `S₄'` (`h₀ + h₁ = 0`). -/
noncomputable def S4d (Ms Ns : Finset ℤ) (r s : ℕ) : ℂ :=
  ((2 : ℂ) ^ (μ₂ - μ₀)) ^ 2 * ∑ h₁ ∈ Icc (-(H : ℤ)) H, Term f μ₀ μ₁ μ₂ a Ms Ns r s (-h₁) h₁

/-- (72): the off-diagonal part `S₄''` (`h₀ + h₁ ≠ 0`). -/
noncomputable def S4o (Ms Ns : Finset ℤ) (r s : ℕ) : ℂ :=
  ((2 : ℂ) ^ (μ₂ - μ₀)) ^ 2 * ∑ h₀ ∈ Icc (-(H : ℤ)) H, ∑ h₁ ∈ Icc (-(H : ℤ)) H,
    if h₀ + h₁ = 0 then 0 else Term f μ₀ μ₁ μ₂ a Ms Ns r s h₀ h₁

end S4Def

section ExpansionProof

variable {f : ℕ → ℂ} {μ₀ μ₁ μ₂ : ℕ} {a : ℤ → ℂ} {H : ℕ}

theorem sum_move4 {ι κ₁ κ₂ κ₃ κ₄ : Type*} (A : Finset ι) (B₁ : Finset κ₁) (B₂ : Finset κ₂)
    (B₃ : Finset κ₃) (B₄ : Finset κ₄) (F : ι → κ₁ → κ₂ → κ₃ → κ₄ → ℂ) :
    ∑ x ∈ A, ∑ y₁ ∈ B₁, ∑ y₂ ∈ B₂, ∑ y₃ ∈ B₃, ∑ y₄ ∈ B₄, F x y₁ y₂ y₃ y₄ =
      ∑ y₁ ∈ B₁, ∑ y₂ ∈ B₂, ∑ y₃ ∈ B₃, ∑ y₄ ∈ B₄, ∑ x ∈ A, F x y₁ y₂ y₃ y₄ := by
  rw [sum_comm]; refine sum_congr rfl (fun y₁ _ => ?_)
  rw [sum_comm]; refine sum_congr rfl (fun y₂ _ => ?_)
  rw [sum_comm]; refine sum_congr rfl (fun y₃ _ => ?_)
  rw [sum_comm]

/-- One Vaaler factor against `g(u) conj g(u+c)`. -/
theorem B0_eq (h02 : μ₀ ≤ μ₂) (h12 : μ₁ ≤ μ₂) (x : ℝ) (c : ℤ) :
    ∑ u ∈ range (2 ^ (μ₂ - μ₀)), Apoly a H (x - (u : ℝ) / 2 ^ (μ₂ - μ₀)) *
        (gZ f μ₀ μ₁ μ₂ (u : ℤ) * conj (gZ f μ₀ μ₁ μ₂ ((u : ℤ) + c))) =
      ∑ h ∈ Icc (-(H : ℤ)) H, a h * ee (h * x) * ((2 : ℂ) ^ (μ₂ - μ₀) *
        ∑ k ∈ range (2 ^ (μ₂ - μ₀)), gh f μ₀ μ₁ μ₂ ((h : ℝ) + k) * conj (gh f μ₀ μ₁ μ₂ k) *
          ee (-((k : ℝ) * c / 2 ^ (μ₂ - μ₀)))) := by
  unfold Apoly
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl (fun h _ => ?_)
  rw [← U0_eq h02 h12 h c, mul_sum]
  refine sum_congr rfl (fun u _ => ?_)
  have : ee ((h : ℝ) * (x - (u : ℝ) / 2 ^ (μ₂ - μ₀))) =
      ee (h * x) * ee (-((h : ℝ) * u / 2 ^ (μ₂ - μ₀))) := by
    rw [← ee_add]; congr 1; ring
  rw [this]; ring

/-- The other Vaaler factor against `conj g(u) g(u+c)`. -/
theorem B1_eq (h02 : μ₀ ≤ μ₂) (h12 : μ₁ ≤ μ₂) (x : ℝ) (c : ℤ) :
    ∑ u ∈ range (2 ^ (μ₂ - μ₀)), Apoly a H (x - (u : ℝ) / 2 ^ (μ₂ - μ₀)) *
        (conj (gZ f μ₀ μ₁ μ₂ (u : ℤ)) * gZ f μ₀ μ₁ μ₂ ((u : ℤ) + c)) =
      ∑ h ∈ Icc (-(H : ℤ)) H, a h * ee (h * x) * ((2 : ℂ) ^ (μ₂ - μ₀) *
        ∑ k ∈ range (2 ^ (μ₂ - μ₀)), conj (gh f μ₀ μ₁ μ₂ ((k : ℝ) - h)) * gh f μ₀ μ₁ μ₂ k *
          ee ((k : ℝ) * c / 2 ^ (μ₂ - μ₀))) := by
  unfold Apoly
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl (fun h _ => ?_)
  rw [← U1_eq h02 h12 h c, mul_sum]
  refine sum_congr rfl (fun u _ => ?_)
  have : ee ((h : ℝ) * (x - (u : ℝ) / 2 ^ (μ₂ - μ₀))) =
      ee (h * x) * ee (-((h : ℝ) * u / 2 ^ (μ₂ - μ₀))) := by
    rw [← ee_add]; congr 1; ring
  rw [this]; ring

/-- The `(m, n)`-summand of `S₄`, expanded. -/
theorem inner_eq (h02 : μ₀ ≤ μ₂) (h12 : μ₁ ≤ μ₂) (r s : ℕ) (m n : ℤ) :
    ∑ u₀ ∈ range (2 ^ (μ₂ - μ₀)), ∑ u₁ ∈ range (2 ^ (μ₂ - μ₀)),
      Apoly a H ((m : ℝ) * n / 2 ^ μ₂ - (u₀ : ℝ) / 2 ^ (μ₂ - μ₀)) *
      Apoly a H (((m : ℝ) * n + m * r) / 2 ^ μ₂ - (u₁ : ℝ) / 2 ^ (μ₂ - μ₀)) *
      (gZ f μ₀ μ₁ μ₂ ((u₁ : ℤ) + 2 ^ (μ₁ - μ₀) * s * n + 2 ^ (μ₁ - μ₀) * s * r) *
        conj (gZ f μ₀ μ₁ μ₂ (u₁ : ℤ)) *
        conj (gZ f μ₀ μ₁ μ₂ ((u₀ : ℤ) + 2 ^ (μ₁ - μ₀) * s * n)) * gZ f μ₀ μ₁ μ₂ (u₀ : ℤ)) =
    ∑ h₀ ∈ Icc (-(H : ℤ)) H, ∑ h₁ ∈ Icc (-(H : ℤ)) H, ∑ k ∈ range (2 ^ (μ₂ - μ₀)),
      ∑ h₃ ∈ range (2 ^ (μ₂ - μ₀)), ((2 : ℂ) ^ (μ₂ - μ₀)) ^ 2 * (a h₀ * a h₁) *
        (Xg f μ₀ μ₁ μ₂ r s h₀ h₁ k h₃ * ee (phase μ₀ μ₁ μ₂ r s h₀ h₁ k h₃ m n)) := by
  have hsplit : ∀ u₀ u₁ : ℕ,
      Apoly a H ((m : ℝ) * n / 2 ^ μ₂ - (u₀ : ℝ) / 2 ^ (μ₂ - μ₀)) *
      Apoly a H (((m : ℝ) * n + m * r) / 2 ^ μ₂ - (u₁ : ℝ) / 2 ^ (μ₂ - μ₀)) *
      (gZ f μ₀ μ₁ μ₂ ((u₁ : ℤ) + 2 ^ (μ₁ - μ₀) * s * n + 2 ^ (μ₁ - μ₀) * s * r) *
        conj (gZ f μ₀ μ₁ μ₂ (u₁ : ℤ)) *
        conj (gZ f μ₀ μ₁ μ₂ ((u₀ : ℤ) + 2 ^ (μ₁ - μ₀) * s * n)) * gZ f μ₀ μ₁ μ₂ (u₀ : ℤ)) =
      (Apoly a H ((m : ℝ) * n / 2 ^ μ₂ - (u₀ : ℝ) / 2 ^ (μ₂ - μ₀)) *
        (gZ f μ₀ μ₁ μ₂ (u₀ : ℤ) * conj (gZ f μ₀ μ₁ μ₂ ((u₀ : ℤ) + (2 ^ (μ₁ - μ₀) * s * n : ℤ))))) *
      (Apoly a H (((m : ℝ) * n + m * r) / 2 ^ μ₂ - (u₁ : ℝ) / 2 ^ (μ₂ - μ₀)) *
        (conj (gZ f μ₀ μ₁ μ₂ (u₁ : ℤ)) * gZ f μ₀ μ₁ μ₂ ((u₁ : ℤ) + (2 ^ (μ₁ - μ₀) * s * n + 2 ^ (μ₁ - μ₀) * s * r : ℤ)))) := by
    intro u₀ u₁
    rw [show (u₁ : ℤ) + (2 ^ (μ₁ - μ₀) * s * n + 2 ^ (μ₁ - μ₀) * s * r) =
      (u₁ : ℤ) + 2 ^ (μ₁ - μ₀) * s * n + 2 ^ (μ₁ - μ₀) * s * r by ring]
    ring
  simp only [hsplit]
  rw [← sum_mul_sum, B0_eq h02 h12, B1_eq h02 h12, sum_mul_sum]
  refine sum_congr rfl (fun h₀ _ => sum_congr rfl (fun h₁ _ => ?_))
  calc _ = ((2 : ℂ) ^ (μ₂ - μ₀)) ^ 2 * (a h₀ * a h₁) *
        (ee ((h₀ : ℝ) * ((m : ℝ) * n / 2 ^ μ₂)) * ee ((h₁ : ℝ) * (((m : ℝ) * n + m * r) / 2 ^ μ₂))) *
        ((∑ k ∈ range (2 ^ (μ₂ - μ₀)), gh f μ₀ μ₁ μ₂ ((h₀ : ℝ) + k) * conj (gh f μ₀ μ₁ μ₂ k) *
          ee (-((k : ℝ) * (2 ^ (μ₁ - μ₀) * s * n : ℤ) / 2 ^ (μ₂ - μ₀)))) *
        (∑ k ∈ range (2 ^ (μ₂ - μ₀)), conj (gh f μ₀ μ₁ μ₂ ((k : ℝ) - h₁)) * gh f μ₀ μ₁ μ₂ k *
          ee ((k : ℝ) * (2 ^ (μ₁ - μ₀) * s * n + 2 ^ (μ₁ - μ₀) * s * r : ℤ) / 2 ^ (μ₂ - μ₀)))) := by ring
    _ = _ := ?_
  rw [sum_mul_sum, mul_sum]
  refine sum_congr rfl (fun k _ => ?_)
  rw [mul_sum]
  refine sum_congr rfl (fun h₃ _ => ?_)
  have hph : ee ((h₀ : ℝ) * ((m : ℝ) * n / 2 ^ μ₂)) * ee ((h₁ : ℝ) * (((m : ℝ) * n + m * r) / 2 ^ μ₂)) *
      (ee (-((k : ℝ) * (2 ^ (μ₁ - μ₀) * s * n : ℤ) / 2 ^ (μ₂ - μ₀))) * ee ((h₃ : ℝ) * (2 ^ (μ₁ - μ₀) * s * n + 2 ^ (μ₁ - μ₀) * s * r : ℤ) / 2 ^ (μ₂ - μ₀))) =
      ee ((h₃ : ℝ) * ((2 : ℝ) ^ (μ₁ - μ₀) * s * r) / 2 ^ (μ₂ - μ₀)) *
        ee (phase μ₀ μ₁ μ₂ r s h₀ h₁ k h₃ m n) := by
    rw [← ee_add, ← ee_add, ← ee_add, ← ee_add]
    congr 1
    unfold phase
    push_cast
    ring
  unfold Xg
  calc _ = (2 : ℂ) ^ (μ₂ - μ₀) * (2 : ℂ) ^ (μ₂ - μ₀) * (a h₀ * a h₁) *
        (gh f μ₀ μ₁ μ₂ ((h₀ : ℝ) + k) * conj (gh f μ₀ μ₁ μ₂ k) *
          (conj (gh f μ₀ μ₁ μ₂ ((h₃ : ℝ) - h₁)) * gh f μ₀ μ₁ μ₂ h₃)) *
        (ee ((h₀ : ℝ) * ((m : ℝ) * n / 2 ^ μ₂)) *
          ee ((h₁ : ℝ) * (((m : ℝ) * n + m * r) / 2 ^ μ₂)) *
          (ee (-((k : ℝ) * (2 ^ (μ₁ - μ₀) * s * n : ℤ) / 2 ^ (μ₂ - μ₀))) * ee ((h₃ : ℝ) * (2 ^ (μ₁ - μ₀) * s * n + 2 ^ (μ₁ - μ₀) * s * r : ℤ) / 2 ^ (μ₂ - μ₀)))) := by ring
    _ = _ := by rw [hph]; ring

/-- **The expansion (71)** (W0b Lemma 5.1, (W.11); [MR15, display after (71)]). For any complex
coefficients `a_h`, any finite ranges of `m, n`, and `μ₀ ≤ μ₂`, `μ₁ ≤ μ₂`:
`S₄(r,s) = P² Σ_{|h₀|≤H} Σ_{|h₁|≤H} a_{h₀} a_{h₁} Σ_{0≤k<P} Σ_{0≤h₃<P}
 ĝ(h₀+k) conj ĝ(k) conj ĝ(h₃-h₁) ĝ(h₃) e(h₃σr/P)
 Σ_m Σ_n e(((h₀+h₁)mn + h₁mr)/2^{μ₂} + (h₃-k)σn/P)`.
This is (W.11) after the substitution `h₂ = -k (mod P)` (a bijection of residues; `ĝ` and
`e(·/P)` are `P`-periodic), which is how the proof of W0b computes `U₀`; here `σ/P` is kept as
`2^{μ₁-μ₀}s/2^{μ₂-μ₀}` (`= s/2^{μ₂-μ₁}`). Fully covered (W0b uses only `μ₀ ≤ μ₁ ≤ μ₂`). -/
theorem expansion71 (h02 : μ₀ ≤ μ₂) (h12 : μ₁ ≤ μ₂) (Ms Ns : Finset ℤ) (r s : ℕ) :
    S4 f μ₀ μ₁ μ₂ a H Ms Ns r s = S4exp f μ₀ μ₁ μ₂ a H Ms Ns r s := by
  unfold S4
  simp only [inner_eq h02 h12]
  have hL : ∀ m ∈ Ms, ∑ n ∈ Ns, ∑ h₀ ∈ Icc (-(H : ℤ)) H, ∑ h₁ ∈ Icc (-(H : ℤ)) H,
      ∑ k ∈ range (2 ^ (μ₂ - μ₀)), ∑ h₃ ∈ range (2 ^ (μ₂ - μ₀)),
        ((2 : ℂ) ^ (μ₂ - μ₀)) ^ 2 * (a h₀ * a h₁) *
          (Xg f μ₀ μ₁ μ₂ r s h₀ h₁ k h₃ * ee (phase μ₀ μ₁ μ₂ r s h₀ h₁ k h₃ m n)) =
      ∑ h₀ ∈ Icc (-(H : ℤ)) H, ∑ h₁ ∈ Icc (-(H : ℤ)) H,
      ∑ k ∈ range (2 ^ (μ₂ - μ₀)), ∑ h₃ ∈ range (2 ^ (μ₂ - μ₀)), ∑ n ∈ Ns,
        ((2 : ℂ) ^ (μ₂ - μ₀)) ^ 2 * (a h₀ * a h₁) *
          (Xg f μ₀ μ₁ μ₂ r s h₀ h₁ k h₃ * ee (phase μ₀ μ₁ μ₂ r s h₀ h₁ k h₃ m n)) :=
    fun m _ => by rw [sum_move4]
  rw [sum_congr rfl hL, sum_move4]
  unfold S4exp Term Tm
  simp only [mul_sum]
  refine sum_congr rfl (fun h₀ _ => sum_congr rfl (fun h₁ _ => sum_congr rfl (fun k _ =>
    sum_congr rfl (fun h₃ _ => sum_congr rfl (fun m _ => sum_congr rfl (fun n _ => ?_))))))
  ring

/-- **The split (72)**: `S₄ = S₄' + S₄''`, the parts of (71) with `h₀ + h₁ = 0` and
`h₀ + h₁ ≠ 0`. Fully covered. -/
theorem split72 (h02 : μ₀ ≤ μ₂) (h12 : μ₁ ≤ μ₂) (Ms Ns : Finset ℤ) (r s : ℕ) :
    S4 f μ₀ μ₁ μ₂ a H Ms Ns r s =
      S4d f μ₀ μ₁ μ₂ a H Ms Ns r s + S4o f μ₀ μ₁ μ₂ a H Ms Ns r s := by
  rw [expansion71 h02 h12]
  unfold S4exp S4d S4o
  rw [← mul_add]
  congr 1
  have hdiag : ∀ h₀ ∈ Icc (-(H : ℤ)) H, ∑ h₁ ∈ Icc (-(H : ℤ)) H,
      Term f μ₀ μ₁ μ₂ a Ms Ns r s h₀ h₁ =
      ∑ h₁ ∈ Icc (-(H : ℤ)) H, (if h₀ + h₁ = 0 then Term f μ₀ μ₁ μ₂ a Ms Ns r s h₀ h₁ else 0) +
      ∑ h₁ ∈ Icc (-(H : ℤ)) H, (if h₀ + h₁ = 0 then 0 else Term f μ₀ μ₁ μ₂ a Ms Ns r s h₀ h₁) := by
    intro h₀ _
    rw [← sum_add_distrib]
    refine sum_congr rfl (fun h₁ _ => ?_)
    split_ifs <;> simp
  rw [sum_congr rfl hdiag, sum_add_distrib]
  congr 1
  rw [sum_comm]
  refine sum_congr rfl (fun h₁ hh₁ => ?_)
  have : ∀ h₀ ∈ Icc (-(H : ℤ)) H, (if h₀ + h₁ = 0 then Term f μ₀ μ₁ μ₂ a Ms Ns r s h₀ h₁ else 0) =
      if h₀ = -h₁ then Term f μ₀ μ₁ μ₂ a Ms Ns r s (-h₁) h₁ else 0 := by
    intro h₀ _
    by_cases h : h₀ = -h₁
    · subst h; simp
    · rw [if_neg (by omega), if_neg h]
  rw [sum_congr rfl this, sum_ite_eq']
  rw [if_pos]
  simp only [mem_Icc] at hh₁ ⊢; omega

end ExpansionProof

/-! ## W36: the diagonal part, (73)–(75) -/

section Diagonal

/-- `W_r(h₁) = min(2^μ, 2^{μ₂}/(r|h₁|))`, `= 2^μ` for `h₁ = 0` (W0b §5, notation). -/
noncomputable def Wr (μ μ₂ r : ℕ) (h₁ : ℤ) : ℝ :=
  if h₁ = 0 then 2 ^ μ else min (2 ^ μ) (2 ^ μ₂ / (r * |(h₁ : ℝ)|))

/-- `V_s(h) = min(2^ν, |sin π h σ/P|⁻¹)`, `σ/P = 2^{μ₁-μ₀}s/2^{μ₂-μ₀}` (`= s/2^{μ₂-μ₁}`). -/
noncomputable def Vs (μ₀ μ₁ μ₂ ν s : ℕ) (h : ℤ) : ℝ :=
  minSin (2 ^ ν) ((h : ℝ) * ((2 : ℝ) ^ (μ₁ - μ₀) * s) / 2 ^ (μ₂ - μ₀))

/-- `Σ_{0≤h<P} V_s(h)`. -/
noncomputable def VS (μ₀ μ₁ μ₂ ν s : ℕ) : ℝ := ∑ h ∈ range (2 ^ (μ₂ - μ₀)), Vs μ₀ μ₁ μ₂ ν s h

/-- `S₈(r) = P² Σ_{|h₁|≤H} |a_{-h₁}| |a_{h₁}| W_r(h₁) S₇(h₁)` (W0b §5; under `a_{-h} = conj a_h`
the weight is `|a_{h₁}|²`, as printed). -/
noncomputable def S8 (f : ℕ → ℂ) (μ μ₀ μ₁ μ₂ : ℕ) (a : ℤ → ℂ) (H r : ℕ) : ℝ :=
  ((2 : ℝ) ^ (μ₂ - μ₀)) ^ 2 * ∑ h₁ ∈ Icc (-(H : ℤ)) H,
    ‖a (-h₁)‖ * ‖a h₁‖ * Wr μ μ₂ r h₁ * S7 f μ₀ μ₁ μ₂ h₁

theorem Wr_nonneg (μ μ₂ r : ℕ) (h₁ : ℤ) : 0 ≤ Wr μ μ₂ r h₁ := by
  unfold Wr; split_ifs
  · positivity
  · exact le_min (by positivity) (by positivity)

theorem Wr_le (μ μ₂ r : ℕ) (h₁ : ℤ) : Wr μ μ₂ r h₁ ≤ 2 ^ μ := by
  unfold Wr; split_ifs
  · exact le_rfl
  · exact min_le_left _ _

theorem Wr_le' {μ μ₂ r : ℕ} {h₁ : ℤ} (h0 : h₁ ≠ 0) : Wr μ μ₂ r h₁ ≤ 2 ^ μ₂ / (r * |(h₁ : ℝ)|) := by
  unfold Wr; rw [if_neg h0]; exact min_le_right _ _

theorem Wr_neg (μ μ₂ r : ℕ) (h₁ : ℤ) : Wr μ μ₂ r (-h₁) = Wr μ μ₂ r h₁ := by
  unfold Wr; simp

theorem Vs_nonneg (μ₀ μ₁ μ₂ ν s : ℕ) (h : ℤ) : 0 ≤ Vs μ₀ μ₁ μ₂ ν s h :=
  minSin_nonneg (by positivity) _

theorem Vs_periodic (μ₀ μ₁ μ₂ ν s : ℕ) (h : ℤ) :
    Vs μ₀ μ₁ μ₂ ν s (h + (2 ^ (μ₂ - μ₀) : ℕ)) = Vs μ₀ μ₁ μ₂ ν s h := by
  unfold Vs
  have e : (((h + ((2 ^ (μ₂ - μ₀) : ℕ) : ℤ) : ℤ) : ℝ)) * ((2 : ℝ) ^ (μ₁ - μ₀) * s) / 2 ^ (μ₂ - μ₀) =
      (h : ℝ) * ((2 : ℝ) ^ (μ₁ - μ₀) * s) / 2 ^ (μ₂ - μ₀) + ((2 ^ (μ₁ - μ₀) * s : ℕ) : ℤ) := by
    push_cast; field_simp
  rw [e, UstarLemma9.minSin_add_int]

theorem Vs_neg (μ₀ μ₁ μ₂ ν s : ℕ) (h : ℤ) : Vs μ₀ μ₁ μ₂ ν s (-h) = Vs μ₀ μ₁ μ₂ ν s h := by
  unfold Vs
  rw [show (((-h : ℤ) : ℝ)) * ((2 : ℝ) ^ (μ₁ - μ₀) * s) / 2 ^ (μ₂ - μ₀) =
    -((h : ℝ) * ((2 : ℝ) ^ (μ₁ - μ₀) * s) / 2 ^ (μ₂ - μ₀)) by push_cast; ring, minSin_neg]

/-- The `m`-sum of (73): for `1 ≤ r`, `|h₁| ≤ H`, `2Hr ≤ 2^{μ₂}` (which (E7) gives, change P4b.1)
and at most `2^μ` consecutive `m`: `|Σ_m e(h₁rm/2^{μ₂})| ≤ W_r(h₁)`. -/
theorem msum_le {μ μ₂ r H : ℕ} (hr : 1 ≤ r) (hHr : 2 * H * r ≤ 2 ^ μ₂) {h₁ : ℤ}
    (hh₁ : |h₁| ≤ H) (m₀ : ℤ) {Mc : ℕ} (hMc : Mc ≤ 2 ^ μ) :
    ‖∑ m ∈ Ico m₀ (m₀ + Mc), ee (m * ((h₁ : ℝ) * r / 2 ^ μ₂))‖ ≤ Wr μ μ₂ r h₁ := by
  have hg := geom_sum_le m₀ Mc ((h₁ : ℝ) * r / 2 ^ μ₂)
  have hMcR : (Mc : ℝ) ≤ 2 ^ μ := by exact_mod_cast hMc
  by_cases h0 : h₁ = 0
  · unfold Wr; rw [if_pos h0]
    exact hg.trans ((minSin_le _ _).trans hMcR)
  unfold Wr; rw [if_neg h0]
  refine le_min (hg.trans ((minSin_le _ _).trans hMcR)) ?_
  set ξ : ℝ := (h₁ : ℝ) * r / 2 ^ μ₂ with hξ
  have hrR : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hP : (0 : ℝ) < 2 ^ μ₂ := by positivity
  have hh1R : (1 : ℝ) ≤ |(h₁ : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs h0
  have habsξ : |ξ| = |(h₁ : ℝ)| * r / 2 ^ μ₂ := by
    rw [hξ, abs_div, abs_mul, abs_of_pos hP, abs_of_nonneg (by positivity : (0 : ℝ) ≤ r)]
  have hξpos : 0 < |ξ| := by rw [habsξ]; positivity
  have hξhalf : |ξ| ≤ 1 / 2 := by
    rw [habsξ, div_le_iff₀ hP]
    have : |(h₁ : ℝ)| ≤ H := by rw [← Int.cast_abs]; exact_mod_cast hh₁
    have h2 : (2 * H * r : ℝ) ≤ 2 ^ μ₂ := by exact_mod_cast hHr
    nlinarith
  have hsin : 2 * |ξ| ≤ |Real.sin (π * ξ)| := by
    have hj := E5_jordan (y := π * |ξ|) (by positivity) (by nlinarith [Real.pi_pos])
    have e : 2 * (π * |ξ|) / π = 2 * |ξ| := by field_simp
    rw [e] at hj
    rcases le_or_gt 0 ξ with hx | hx
    · rw [abs_of_nonneg hx] at hj ⊢; exact hj.trans (le_abs_self _)
    · rw [abs_of_neg hx] at hj ⊢
      rw [show π * ξ = -(π * -ξ) by ring, Real.sin_neg, abs_neg]
      exact hj.trans (le_abs_self _)
  have hsin0 : Real.sin (π * ξ) ≠ 0 := by
    intro h; rw [h, abs_zero] at hsin; linarith
  refine hg.trans ?_
  unfold minSin; rw [if_neg hsin0]
  refine (min_le_right _ _).trans ?_
  have hpos : 0 < |Real.sin (π * ξ)| := by linarith
  rw [inv_le_iff_one_le_mul₀ hpos]
  have : (2 ^ μ₂ / (r * |(h₁ : ℝ)|)) * (2 * |ξ|) = 2 := by
    rw [habsξ]; field_simp
  nlinarith [div_nonneg hP.le (by positivity : (0 : ℝ) ≤ r * |(h₁ : ℝ)|)]

variable {f : ℕ → ℂ} {μ μ₀ μ₁ μ₂ ν : ℕ} {a : ℤ → ℂ} {H : ℕ}

/-- The phase of (71) on the diagonal splits into an `m`-part and an `n`-part. -/
theorem Tm_diag (Ms Ns : Finset ℤ) (r s : ℕ) (h₁ : ℤ) (k h₃ : ℕ) :
    Tm μ₀ μ₁ μ₂ Ms Ns r s (-h₁) h₁ k h₃ =
      (∑ m ∈ Ms, ee (m * ((h₁ : ℝ) * r / 2 ^ μ₂))) *
        ∑ n ∈ Ns, ee (n * ((((h₃ : ℤ) - k : ℤ) : ℝ) * ((2 : ℝ) ^ (μ₁ - μ₀) * s) / 2 ^ (μ₂ - μ₀))) := by
  unfold Tm
  rw [sum_mul_sum]
  refine sum_congr rfl (fun m _ => sum_congr rfl (fun n _ => ?_))
  rw [← ee_add]; congr 1; unfold phase; push_cast; ring

/-- AM–GM form of the Cauchy–Schwarz step (74): for nonnegative `x, y` and a nonnegative
`P`-periodic even `V`, `Σ_k Σ_{h₃} x_k y_{h₃} V(h₃ - k) ≤ ½(Σ x²+Σ y²) Σ_{h<P} V(h)`. -/
theorem amgm_conv {P : ℕ} (x y : ℕ → ℝ) (V : ℤ → ℝ) (hV0 : ∀ h, 0 ≤ V h)
    (hper : ∀ h, V (h + P) = V h) (hneg : ∀ h, V (-h) = V h) :
    ∑ k ∈ range P, ∑ h₃ ∈ range P, x k * y h₃ * V ((h₃ : ℤ) - k) ≤
      (∑ k ∈ range P, x k ^ 2 + ∑ h₃ ∈ range P, y h₃ ^ 2) / 2 * ∑ h ∈ range P, V h := by
  have h1 : ∀ k ∈ range P, ∀ h₃ ∈ range P, x k * y h₃ * V ((h₃ : ℤ) - k) ≤
      (x k ^ 2 * V ((h₃ : ℤ) - k) + y h₃ ^ 2 * V ((h₃ : ℤ) - k)) / 2 := by
    intro k _ h₃ _
    have := hV0 ((h₃ : ℤ) - k)
    nlinarith [sq_nonneg (x k - y h₃)]
  have hA : ∀ k : ℕ, ∑ h₃ ∈ range P, V ((h₃ : ℤ) - k) = ∑ h ∈ range P, V h := by
    intro k
    have := sum_range_shift hper (-(k : ℤ))
    simpa [sub_eq_add_neg] using this
  have hB : ∀ h₃ : ℕ, ∑ k ∈ range P, V ((h₃ : ℤ) - k) = ∑ h ∈ range P, V h := by
    intro h₃
    have := sum_range_shift hper (-(h₃ : ℤ))
    rw [← this]
    refine sum_congr rfl (fun k _ => ?_)
    rw [← hneg]; congr 1; ring
  have e1 : ∑ k ∈ range P, ∑ h₃ ∈ range P, x k ^ 2 * V ((h₃ : ℤ) - k) =
      (∑ k ∈ range P, x k ^ 2) * ∑ h ∈ range P, V h := by
    simp_rw [← mul_sum, hA, ← sum_mul]
  have e2 : ∑ k ∈ range P, ∑ h₃ ∈ range P, y h₃ ^ 2 * V ((h₃ : ℤ) - k) =
      (∑ h₃ ∈ range P, y h₃ ^ 2) * ∑ h ∈ range P, V h := by
    rw [sum_comm]; simp_rw [← mul_sum, hB, ← sum_mul]
  refine (sum_le_sum (fun k hk => sum_le_sum (fun h₃ hh₃ => h1 k hk h₃ hh₃))).trans (le_of_eq ?_)
  simp only [add_div, sum_add_distrib, ← sum_div]
  rw [e1, e2]; ring

/-- **(73)+(74)** (W0b Lemma 6.1(a), in the combined form used in (75)): for `1 ≤ r`,
`2Hr ≤ 2^{μ₂}`, `Ms` a run of at most `2^μ` consecutive integers and `Ns` a run of at most `2^ν`,
`|S₄'(r,s)| ≤ S₈(r) Σ_{0≤h<P} V_s(h)`. The Cauchy–Schwarz step (74) `S₆ ≤ S₇` is replaced by
the AM–GM inequality, which gives the same bound `S₅(r,s) ≤ S₈(r) Σ_h V_s(h)` directly;
`S₅`, `S₆` are not introduced. The weight is `|a_{-h₁}| |a_{h₁}|`, so `a_{-h} = conj a_h` is not
needed. Fully covered. -/
theorem diag_bound (h01 : μ₀ ≤ μ₁) (h12 : μ₁ ≤ μ₂) {r : ℕ} (hr : 1 ≤ r)
    (hHr : 2 * H * r ≤ 2 ^ μ₂) (m₀ n₀ : ℤ) {Mc Nc : ℕ} (hMc : Mc ≤ 2 ^ μ) (hNc : Nc ≤ 2 ^ ν)
    (s : ℕ) :
    ‖S4d f μ₀ μ₁ μ₂ a H (Ico m₀ (m₀ + Mc)) (Ico n₀ (n₀ + Nc)) r s‖ ≤
      S8 f μ μ₀ μ₁ μ₂ a H r * VS μ₀ μ₁ μ₂ ν s := by
  have h02 : μ₀ ≤ μ₂ := h01.trans h12
  set P := 2 ^ (μ₂ - μ₀) with hP
  unfold S4d S8
  rw [norm_mul, norm_pow, Complex.norm_pow, Complex.norm_ofNat, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum (fun h₁ hh₁ => ?_))
  have hh₁' : |h₁| ≤ H := by rw [mem_Icc] at hh₁; exact abs_le.2 hh₁
  unfold Term
  rw [norm_mul, norm_mul]
  have hW := msum_le (μ := μ) hr hHr hh₁' m₀ hMc
  set x : ℕ → ℝ := fun k => ‖gh f μ₀ μ₁ μ₂ (((-h₁ : ℤ) : ℝ) + k)‖ * ‖gh f μ₀ μ₁ μ₂ k‖ with hx
  set y : ℕ → ℝ := fun h₃ => ‖gh f μ₀ μ₁ μ₂ ((h₃ : ℝ) - h₁)‖ * ‖gh f μ₀ μ₁ μ₂ h₃‖ with hy
  have hterm : ∀ k ∈ range P, ∀ h₃ ∈ range P,
      ‖Xg f μ₀ μ₁ μ₂ r s (-h₁) h₁ k h₃ *
        Tm μ₀ μ₁ μ₂ (Ico m₀ (m₀ + Mc)) (Ico n₀ (n₀ + Nc)) r s (-h₁) h₁ k h₃‖ ≤
      Wr μ μ₂ r h₁ * (x k * y h₃ * Vs μ₀ μ₁ μ₂ ν s ((h₃ : ℤ) - k)) := by
    intro k _ h₃ _
    rw [Tm_diag, norm_mul, norm_mul]
    have hX : ‖Xg f μ₀ μ₁ μ₂ r s (-h₁) h₁ k h₃‖ = x k * y h₃ := by
      unfold Xg; simp only [hx, hy, norm_mul, RCLike.norm_conj, norm_ee, mul_one]; ring
    have hN : ‖∑ n ∈ Ico n₀ (n₀ + Nc), ee (n * ((((h₃ : ℤ) - k : ℤ) : ℝ) *
        ((2 : ℝ) ^ (μ₁ - μ₀) * s) / 2 ^ (μ₂ - μ₀)))‖ ≤ Vs μ₀ μ₁ μ₂ ν s ((h₃ : ℤ) - k) :=
      (geom_sum_le n₀ Nc _).trans (UstarLemma9.minSin_mono (by exact_mod_cast hNc) _)
    rw [hX]
    have hx0 : 0 ≤ x k * y h₃ := by positivity
    calc x k * y h₃ * (‖∑ m ∈ Ico m₀ (m₀ + Mc), ee (m * ((h₁ : ℝ) * r / 2 ^ μ₂))‖ *
          ‖∑ n ∈ Ico n₀ (n₀ + Nc), ee (n * ((((h₃ : ℤ) - k : ℤ) : ℝ) *
            ((2 : ℝ) ^ (μ₁ - μ₀) * s) / 2 ^ (μ₂ - μ₀)))‖)
        ≤ x k * y h₃ * (Wr μ μ₂ r h₁ * Vs μ₀ μ₁ μ₂ ν s ((h₃ : ℤ) - k)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hW hN (norm_nonneg _) (Wr_nonneg _ _ _ _)) hx0
      _ = _ := by ring
  have hconv := amgm_conv (P := P) x y (Vs μ₀ μ₁ μ₂ ν s) (Vs_nonneg _ _ _ _ _)
    (Vs_periodic μ₀ μ₁ μ₂ ν s) (Vs_neg _ _ _ _ _)
  have hx2 : ∑ k ∈ range P, x k ^ 2 = S7 f μ₀ μ₁ μ₂ h₁ := by
    rw [← S7_neg]; unfold S7
    refine sum_congr rfl (fun k _ => ?_)
    simp only [hx, norm_mul, mul_pow]; rw [add_comm]
  have hy2 : ∑ h₃ ∈ range P, y h₃ ^ 2 = S7 f μ₀ μ₁ μ₂ h₁ := by
    rw [← S7_neg]; unfold S7
    refine sum_congr rfl (fun k _ => ?_)
    simp only [hy, norm_mul, mul_pow]; push_cast; ring_nf
  rw [hx2, hy2] at hconv
  have hnorm2 : ‖∑ k ∈ range P, ∑ h₃ ∈ range P, Xg f μ₀ μ₁ μ₂ r s (-h₁) h₁ k h₃ *
      Tm μ₀ μ₁ μ₂ (Ico m₀ (m₀ + Mc)) (Ico n₀ (n₀ + Nc)) r s (-h₁) h₁ k h₃‖ ≤
      Wr μ μ₂ r h₁ * (S7 f μ₀ μ₁ μ₂ h₁ * VS μ₀ μ₁ μ₂ ν s) := by
    refine (norm_sum_le _ _).trans ?_
    refine (sum_le_sum (fun k hk => (norm_sum_le _ _).trans
      (sum_le_sum (fun h₃ hh₃ => hterm k hk h₃ hh₃)))).trans ?_
    simp only [← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (Wr_nonneg _ _ _ _)
    unfold VS
    linarith
  calc ‖a (-h₁)‖ * ‖a h₁‖ * ‖∑ k ∈ range P, ∑ h₃ ∈ range P, Xg f μ₀ μ₁ μ₂ r s (-h₁) h₁ k h₃ *
        Tm μ₀ μ₁ μ₂ (Ico m₀ (m₀ + Mc)) (Ico n₀ (n₀ + Nc)) r s (-h₁) h₁ k h₃‖
      ≤ ‖a (-h₁)‖ * ‖a h₁‖ * (Wr μ μ₂ r h₁ * (S7 f μ₀ μ₁ μ₂ h₁ * VS μ₀ μ₁ μ₂ ν s)) := by
        gcongr
    _ = _ := by ring

end Diagonal

/-! ## W36: the `s`-average (75) and `A_ρ ≤ 6ρ` -/

section Average75

theorem pow_split3 {μ₀ μ₁ μ₂ : ℕ} (h01 : μ₀ ≤ μ₁) (h12 : μ₁ ≤ μ₂) :
    2 ^ (μ₂ - μ₀) = 2 ^ (μ₂ - μ₁) * 2 ^ (μ₁ - μ₀) := by
  rw [← pow_add]; congr 1; omega

theorem pow_split3R {μ₀ μ₁ μ₂ : ℕ} (h01 : μ₀ ≤ μ₁) (h12 : μ₁ ≤ μ₂) :
    (2 : ℝ) ^ (μ₂ - μ₀) = 2 ^ (μ₂ - μ₁) * 2 ^ (μ₁ - μ₀) := by
  rw [← pow_add]; congr 1; omega

/-- `Σ_{0≤h<P} V_s(h) = 2^{μ₁-μ₀} Σ_{0≤h<2^{μ₂-μ₁}} min(2^ν, |sin π sh/2^{μ₂-μ₁}|⁻¹)`
(`V_s` is `2^{μ₂-μ₁}`-periodic, W0b proof of (75)). -/
theorem VS_eq {μ₀ μ₁ μ₂ : ℕ} (h01 : μ₀ ≤ μ₁) (h12 : μ₁ ≤ μ₂) (ν s : ℕ) :
    VS μ₀ μ₁ μ₂ ν s = 2 ^ (μ₁ - μ₀) * ∑ j ∈ range (2 ^ (μ₂ - μ₁)),
      minSin (2 ^ ν) ((((s : ℤ) * (j : ℕ) + 0 : ℤ) : ℝ) / ((2 ^ (μ₂ - μ₁) : ℕ) : ℝ)) := by
  have hR := pow_split3R h01 h12
  unfold VS
  rw [pow_split3 h01 h12, UstarLemma11.sum_range_mul_split]
  have hin : ∀ i ∈ range (2 ^ (μ₁ - μ₀)), ∑ j ∈ range (2 ^ (μ₂ - μ₁)),
      Vs μ₀ μ₁ μ₂ ν s (((2 ^ (μ₂ - μ₁) * i + j : ℕ) : ℤ)) = ∑ j ∈ range (2 ^ (μ₂ - μ₁)),
      minSin (2 ^ ν) ((((s : ℤ) * (j : ℕ) + 0 : ℤ) : ℝ) / ((2 ^ (μ₂ - μ₁) : ℕ) : ℝ)) := by
    intro i _
    refine sum_congr rfl (fun j _ => ?_)
    unfold Vs
    have : ((((2 ^ (μ₂ - μ₁) * i + j : ℕ) : ℤ) : ℝ)) * ((2 : ℝ) ^ (μ₁ - μ₀) * s) / 2 ^ (μ₂ - μ₀) =
        (((s : ℤ) * (j : ℕ) + 0 : ℤ) : ℝ) / ((2 ^ (μ₂ - μ₁) : ℕ) : ℝ) + ((i * s : ℕ) : ℤ) := by
      rw [hR]; push_cast; field_simp; ring
    rw [this, UstarLemma9.minSin_add_int]
  rw [sum_congr rfl hin, sum_const, card_range, nsmul_eq_mul]
  push_cast; ring

/-- **The `s`-sum in (75)** (W0b Lemma 6.1(b), via (W.2) = Lemma P1:L5 with `m = 2^{μ₂-μ₁}`,
`U = 2^ν`, `A = S - 1`, `b = 0`, `τ(2^{μ₂-μ₁}) = μ₂-μ₁+1`):
`Σ_{1≤s<S} Σ_{0≤h<P} V_s(h) ≤ (S-1) 2^{μ₁-μ₀} ((μ₂-μ₁+1)2^ν + 2^{μ₂-μ₁}(1 + (μ₂-μ₁) log 2))`. -/
theorem VS_sum {μ₀ μ₁ μ₂ : ℕ} (h01 : μ₀ ≤ μ₁) (h12 : μ₁ ≤ μ₂) (ν S : ℕ) (hS : 1 ≤ S) :
    ∑ s ∈ Ico 1 S, VS μ₀ μ₁ μ₂ ν s ≤ ((S - 1 : ℕ) : ℝ) * 2 ^ (μ₁ - μ₀) *
      (((μ₂ - μ₁ : ℕ) + 1) * 2 ^ ν + 2 ^ (μ₂ - μ₁) * (1 + (μ₂ - μ₁ : ℕ) * Real.log 2)) := by
  simp only [VS_eq h01 h12]
  rw [← mul_sum]
  have hI : Ico 1 S = Icc 1 ⌊((S - 1 : ℕ) : ℝ)⌋₊ := by
    rw [Nat.floor_natCast]; ext x; simp only [mem_Ico, mem_Icc]; omega
  rw [hI]
  have hL := UstarPrimes.L5_one (m := 2 ^ (μ₂ - μ₁)) Nat.one_le_two_pow
    (A := ((S - 1 : ℕ) : ℝ)) (by positivity) (U := 2 ^ ν) (by positivity) (fun _ => 0)
  have e1 : (tau (2 ^ (μ₂ - μ₁)) : ℝ) = ((μ₂ - μ₁ : ℕ) : ℝ) + 1 := by
    rw [tau_two_pow]; push_cast; ring
  have e2 : (((2 ^ (μ₂ - μ₁) : ℕ) : ℝ)) = 2 ^ (μ₂ - μ₁) := by push_cast; ring
  rw [e1, e2, Real.log_pow] at hL
  have hL' : ∑ s ∈ Icc 1 ⌊((S - 1 : ℕ) : ℝ)⌋₊, ∑ j ∈ range (2 ^ (μ₂ - μ₁)),
      minSin (2 ^ ν) ((((s : ℤ) * (j : ℕ) + 0 : ℤ) : ℝ) / ((2 ^ (μ₂ - μ₁) : ℕ) : ℝ)) ≤
      ((S - 1 : ℕ) : ℝ) * ((((μ₂ - μ₁ : ℕ) : ℝ) + 1) * 2 ^ ν +
        2 ^ (μ₂ - μ₁) * (1 + ((μ₂ - μ₁ : ℕ) : ℝ) * Real.log 2)) := by
    refine le_trans (le_of_eq ?_) hL
    refine sum_congr rfl (fun s _ => sum_congr rfl (fun j _ => ?_))
    push_cast; ring_nf
  calc (2 : ℝ) ^ (μ₁ - μ₀) * ∑ s ∈ Icc 1 ⌊((S - 1 : ℕ) : ℝ)⌋₊, ∑ j ∈ range (2 ^ (μ₂ - μ₁)),
        minSin (2 ^ ν) ((((s : ℤ) * (j : ℕ) + 0 : ℤ) : ℝ) / ((2 ^ (μ₂ - μ₁) : ℕ) : ℝ))
      ≤ 2 ^ (μ₁ - μ₀) * (((S - 1 : ℕ) : ℝ) * ((((μ₂ - μ₁ : ℕ) : ℝ) + 1) * 2 ^ ν +
        2 ^ (μ₂ - μ₁) * (1 + ((μ₂ - μ₁ : ℕ) : ℝ) * Real.log 2))) :=
        mul_le_mul_of_nonneg_left hL' (by positivity)
    _ = _ := by ring

/-- **`A_ρ ≤ 6ρ`** (W0b Lemma 6.1(b), (75)), multiplied by `2^ν`: for `ρ ≥ 1` and `ν ≥ 15ρ`,
`A_ρ 2^ν = (4ρ+1)2^ν + 2^{4ρ}(1 + 4ρ log 2) ≤ 6ρ 2^ν`. (W0b: `A_ρ ≤ 4ρ + 1.002`.) -/
theorem A_rho_le {ρ ν : ℕ} (hρ : 1 ≤ ρ) (hν : 15 * ρ ≤ ν) :
    ((4 * ρ : ℕ) + 1 : ℝ) * 2 ^ ν + 2 ^ (4 * ρ) * (1 + (4 * ρ : ℕ) * Real.log 2) ≤
      6 * ρ * 2 ^ ν := by
  have hl := Real.log_two_lt_d9
  have hρR : (1 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have h1 : (1 : ℝ) + (4 * ρ : ℕ) * Real.log 2 ≤ 4 * ρ := by push_cast; nlinarith
  have h2 : 4 * ρ < 2 ^ (11 * ρ) := lt_of_le_of_lt (by omega) (Nat.lt_two_pow_self)
  have h2R : (4 * ρ : ℝ) ≤ 2 ^ (11 * ρ) := by exact_mod_cast h2.le
  have h3 : (2 : ℝ) ^ (4 * ρ) * 2 ^ (11 * ρ) ≤ 2 ^ ν := by
    rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hpos : (0 : ℝ) < 2 ^ (4 * ρ) := by positivity
  have h4 : (2 : ℝ) ^ (4 * ρ) * (1 + (4 * ρ : ℕ) * Real.log 2) ≤ 2 ^ ν :=
    calc _ ≤ (2 : ℝ) ^ (4 * ρ) * (4 * ρ) := mul_le_mul_of_nonneg_left h1 hpos.le
      _ ≤ (2 : ℝ) ^ (4 * ρ) * 2 ^ (11 * ρ) := mul_le_mul_of_nonneg_left h2R hpos.le
      _ ≤ _ := h3
  have hν0 : (0 : ℝ) < 2 ^ ν := by positivity
  have h5 := mul_le_mul_of_nonneg_right hρR hν0.le
  push_cast at h4 ⊢
  nlinarith

end Average75

/-! ## W37–W38: the split of `S₈` (N1), (80)–(83) -/

section S8Split

variable {f : ℕ → ℂ} {μ μ₀ μ₁ μ₂ : ℕ} {a : ℤ → ℂ} {H : ℕ}

/-- The `h₁`-term of `S₈(r)` without the factor `P²`. -/
noncomputable def Fw (f : ℕ → ℂ) (μ μ₀ μ₁ μ₂ : ℕ) (a : ℤ → ℂ) (r : ℕ) (h : ℤ) : ℝ :=
  ‖a (-h)‖ * ‖a h‖ * Wr μ μ₂ r h * S7 f μ₀ μ₁ μ₂ h

/-- `S₈'(r)`: the part of `S₈` with `|h₁| < 2^{2ρ}` (change P4b.3, repair N1). -/
noncomputable def S8p (f : ℕ → ℂ) (μ μ₀ μ₁ μ₂ : ℕ) (a : ℤ → ℂ) (ρ r : ℕ) : ℝ :=
  ((2 : ℝ) ^ (μ₂ - μ₀)) ^ 2 * (Fw f μ μ₀ μ₁ μ₂ a r 0 +
    2 * ∑ k ∈ (Ico 1 (2 ^ (2 * ρ)) : Finset ℕ), Fw f μ μ₀ μ₁ μ₂ a r (k : ℤ))

/-- `S₈''(r)`: the part with `2^{2ρ} ≤ |h₁| ≤ P` (N1: the boundary `|h₁| = 2^{2ρ}` is here). -/
noncomputable def S8pp (f : ℕ → ℂ) (μ μ₀ μ₁ μ₂ : ℕ) (a : ℤ → ℂ) (ρ r : ℕ) : ℝ :=
  ((2 : ℝ) ^ (μ₂ - μ₀)) ^ 2 *
    (2 * ∑ k ∈ (Ico (2 ^ (2 * ρ)) (2 ^ (μ₂ - μ₀) + 1) : Finset ℕ), Fw f μ μ₀ μ₁ μ₂ a r (k : ℤ))

/-- `S₈'''(r)`: the part with `P < |h₁| ≤ H`. -/
noncomputable def S8ppp (f : ℕ → ℂ) (μ μ₀ μ₁ μ₂ : ℕ) (a : ℤ → ℂ) (H r : ℕ) : ℝ :=
  ((2 : ℝ) ^ (μ₂ - μ₀)) ^ 2 *
    (2 * ∑ k ∈ (Ico (2 ^ (μ₂ - μ₀) + 1) (H + 1) : Finset ℕ), Fw f μ μ₀ μ₁ μ₂ a r (k : ℤ))

theorem Fw_neg (r : ℕ) (h : ℤ) : Fw f μ μ₀ μ₁ μ₂ a r (-h) = Fw f μ μ₀ μ₁ μ₂ a r h := by
  unfold Fw; rw [neg_neg, Wr_neg, S7_neg]; ring

theorem Fw_nonneg (r : ℕ) (h : ℤ) : 0 ≤ Fw f μ μ₀ μ₁ μ₂ a r h := by
  unfold Fw
  have := Wr_nonneg μ μ₂ r h
  have := S7_nonneg (f := f) (μ₀ := μ₀) (μ₁ := μ₁) (μ₂ := μ₂) h
  positivity

/-- The split (N1) `S₈ = S₈' + S₈'' + S₈'''`; the three ranges partition `|h₁| ≤ H` since
`2^{2ρ} ≤ P ≤ H`. -/
theorem S8_split (ρ r : ℕ) (hQP : 2 ^ (2 * ρ) ≤ 2 ^ (μ₂ - μ₀)) (hPH : 2 ^ (μ₂ - μ₀) ≤ H) :
    S8 f μ μ₀ μ₁ μ₂ a H r =
      S8p f μ μ₀ μ₁ μ₂ a ρ r + S8pp f μ μ₀ μ₁ μ₂ a ρ r + S8ppp f μ μ₀ μ₁ μ₂ a H r := by
  have hsym : ∑ h₁ ∈ Icc (-(H : ℤ)) H, ‖a (-h₁)‖ * ‖a h₁‖ * Wr μ μ₂ r h₁ * S7 f μ₀ μ₁ μ₂ h₁ =
      Fw f μ μ₀ μ₁ μ₂ a r 0 + 2 * ∑ k ∈ Icc 1 H, Fw f μ μ₀ μ₁ μ₂ a r k := by
    have := UstarLemma9.sum_Icc_symm (Fw f μ μ₀ μ₁ μ₂ a r) H
    have e : ∑ h₁ ∈ Icc (-(H : ℤ)) H, ‖a (-h₁)‖ * ‖a h₁‖ * Wr μ μ₂ r h₁ * S7 f μ₀ μ₁ μ₂ h₁ =
        ∑ h₁ ∈ Icc (-(H : ℤ)) H, Fw f μ μ₀ μ₁ μ₂ a r h₁ := rfl
    rw [e, this, mul_sum]
    congr 1
    refine sum_congr rfl (fun k _ => ?_)
    rw [Fw_neg]; ring
  have hQ1 : 1 ≤ 2 ^ (2 * ρ) := Nat.one_le_two_pow
  have hI : Icc 1 H = Ico 1 (H + 1) := by ext x; simp only [mem_Icc, mem_Ico]; omega
  unfold S8 S8p S8pp S8ppp
  rw [hsym, hI, ← sum_Ico_consecutive _ hQ1 (show 2 ^ (2 * ρ) ≤ H + 1 by omega),
    ← sum_Ico_consecutive _ (show 2 ^ (2 * ρ) ≤ 2 ^ (μ₂ - μ₀) + 1 by omega)
      (show 2 ^ (μ₂ - μ₀) + 1 ≤ H + 1 by omega)]
  ring

/-- `P² |a_{-h}| |a_h| ≤ 1` from `|a_h| ≤ α = 1/P` ((V1)). -/
theorem coef_le_one (ha : ∀ h, ‖a h‖ ≤ ((2 : ℝ) ^ (μ₂ - μ₀))⁻¹) (h : ℤ) :
    ((2 : ℝ) ^ (μ₂ - μ₀)) ^ 2 * (‖a (-h)‖ * ‖a h‖) ≤ 1 := by
  have hP : (0 : ℝ) < 2 ^ (μ₂ - μ₀) := by positivity
  have := mul_le_mul (ha (-h)) (ha h) (norm_nonneg _) (by positivity)
  calc _ ≤ ((2 : ℝ) ^ (μ₂ - μ₀)) ^ 2 * (((2 : ℝ) ^ (μ₂ - μ₀))⁻¹ * ((2 : ℝ) ^ (μ₂ - μ₀))⁻¹) :=
        mul_le_mul_of_nonneg_left this (by positivity)
    _ = 1 := by field_simp

theorem Fw_le_one (ha : ∀ h, ‖a h‖ ≤ ((2 : ℝ) ^ (μ₂ - μ₀))⁻¹) (r : ℕ) (h : ℤ) :
    ((2 : ℝ) ^ (μ₂ - μ₀)) ^ 2 * Fw f μ μ₀ μ₁ μ₂ a r h ≤ 2 ^ μ * S7 f μ₀ μ₁ μ₂ h := by
  unfold Fw
  have h1 := coef_le_one ha h
  have h2 := Wr_le μ μ₂ r h
  have h3 := S7_nonneg (f := f) (μ₀ := μ₀) (μ₁ := μ₁) (μ₂ := μ₂) h
  have h4 := Wr_nonneg μ μ₂ r h
  calc _ = (((2 : ℝ) ^ (μ₂ - μ₀)) ^ 2 * (‖a (-h)‖ * ‖a h‖)) * (Wr μ μ₂ r h * S7 f μ₀ μ₁ μ₂ h) := by
        ring
    _ ≤ 1 * (2 ^ μ * S7 f μ₀ μ₁ μ₂ h) := by gcongr
    _ = _ := one_mul _

/-- **(80), first step, with N1** (W0b Lemma 6.1(d)):
`S₈'(r) ≤ 2^{μ+1} Σ_{0≤k<2^{2ρ}} S₇(k)` (`S₇` even, `P²|a_{h₁}|² ≤ 1`, `W_r ≤ 2^μ`). -/
theorem S8p_le (ha : ∀ h, ‖a h‖ ≤ ((2 : ℝ) ^ (μ₂ - μ₀))⁻¹) (ρ r : ℕ) :
    S8p f μ μ₀ μ₁ μ₂ a ρ r ≤ 2 ^ (μ + 1) * ∑ k ∈ range (2 ^ (2 * ρ)), S7 f μ₀ μ₁ μ₂ k := by
  unfold S8p
  rw [sum_range_eq_add_Ico _ (by positivity)]
  have h0 := Fw_le_one (f := f) (μ := μ) (μ₁ := μ₁) ha r 0
  have hk : ∀ k ∈ (Ico 1 (2 ^ (2 * ρ)) : Finset ℕ),
      ((2 : ℝ) ^ (μ₂ - μ₀)) ^ 2 * Fw f μ μ₀ μ₁ μ₂ a r (k : ℤ) ≤
      2 ^ μ * S7 f μ₀ μ₁ μ₂ (k : ℤ) := fun k _ => Fw_le_one ha r k
  have hs := sum_le_sum hk
  rw [← mul_sum, ← mul_sum] at hs
  have hS0 := S7_nonneg (f := f) (μ₀ := μ₀) (μ₁ := μ₁) (μ₂ := μ₂) 0
  have hS1 : 0 ≤ ∑ k ∈ (Ico 1 (2 ^ (2 * ρ)) : Finset ℕ), S7 f μ₀ μ₁ μ₂ (k : ℤ) :=
    sum_nonneg (fun _ _ => S7_nonneg _)
  simp only [Nat.cast_zero] at hS0 h0 ⊢
  rw [show (2 : ℝ) ^ (μ + 1) = 2 ^ μ * 2 from pow_succ _ _]
  have h2 : (0 : ℝ) ≤ 2 ^ μ := by positivity
  nlinarith [mul_nonneg h2 hS0, mul_nonneg h2 hS1]

end S8Split

/-! ## W38: (82), (83) -/

section S8Tail

variable {f : ℕ → ℂ} {μ μ₀ μ₁ μ₂ : ℕ} {a : ℤ → ℂ} {H : ℕ}

theorem S7_Ico_block (hf : ∀ n, ‖f n‖ = 1) (b : ℕ) :
    ∑ k ∈ Ico b (b + 2 ^ (μ₂ - μ₀)), S7 f μ₀ μ₁ μ₂ (k : ℤ) = 1 := by
  rw [sum_Ico_block_nat (F := fun k : ℕ => S7 f μ₀ μ₁ μ₂ (k : ℤ)) (fun n => S7_nat_periodic n)]
  exact S7_sum_range hf

theorem S7_Ico_le (hf : ∀ n, ‖f n‖ = 1) {b c : ℕ} (hbc : c ≤ b + 2 ^ (μ₂ - μ₀)) :
    ∑ k ∈ Ico b c, S7 f μ₀ μ₁ μ₂ (k : ℤ) ≤ 1 := by
  rw [← S7_Ico_block (μ₁ := μ₁) hf b]
  exact sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico_right hbc) (fun _ _ _ => S7_nonneg _)

theorem abs_natCast_intCast (k : ℕ) : |(((k : ℤ) : ℝ))| = k := by
  rw [Int.cast_natCast]; exact abs_of_nonneg (Nat.cast_nonneg k)

/-- **(82) with N1 and P4b.5** (W0b Lemma 6.1(c)): `S₈''(r) ≤ 2^{μ+1}/r`. Here
`2^{μ₂} = 2^μ 2^{2ρ}` (`μ₂ = μ + 2ρ`), `2^{2ρ} ≥ 1`. -/
theorem S8pp_le (hf : ∀ n, ‖f n‖ = 1) (ha : ∀ h, ‖a h‖ ≤ ((2 : ℝ) ^ (μ₂ - μ₀))⁻¹) {ρ r : ℕ}
    (hr : 1 ≤ r) (hμ₂ : μ₂ = μ + 2 * ρ) :
    S8pp f μ μ₀ μ₁ μ₂ a ρ r ≤ 2 ^ (μ + 1) / r := by
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hQ1 : 1 ≤ 2 ^ (2 * ρ) := Nat.one_le_two_pow
  have hk : ∀ k ∈ (Ico (2 ^ (2 * ρ)) (2 ^ (μ₂ - μ₀) + 1) : Finset ℕ),
      ((2 : ℝ) ^ (μ₂ - μ₀)) ^ 2 * Fw f μ μ₀ μ₁ μ₂ a r (k : ℤ) ≤
        2 ^ μ / r * S7 f μ₀ μ₁ μ₂ (k : ℤ) := by
    intro k hk
    rw [mem_Ico] at hk
    have hk1 : 1 ≤ k := le_trans hQ1 hk.1
    have hkR : ((2 ^ (2 * ρ) : ℕ) : ℝ) ≤ k := by exact_mod_cast hk.1
    have hk0 : (k : ℤ) ≠ 0 := by omega
    have hW := Wr_le' (μ := μ) (μ₂ := μ₂) (r := r) hk0
    rw [abs_natCast_intCast] at hW
    have hW2 : (2 : ℝ) ^ μ₂ / (r * k) ≤ 2 ^ μ / r := by
      rw [div_le_div_iff₀ (by positivity) hrR, hμ₂, pow_add]
      push_cast at hkR
      have : (0 : ℝ) < 2 ^ μ * r := by positivity
      nlinarith
    unfold Fw
    have h1 := coef_le_one ha (k : ℤ)
    have hS := S7_nonneg (f := f) (μ₀ := μ₀) (μ₁ := μ₁) (μ₂ := μ₂) (k : ℤ)
    have hWn := Wr_nonneg μ μ₂ r (k : ℤ)
    calc _ = (((2 : ℝ) ^ (μ₂ - μ₀)) ^ 2 * (‖a (-(k : ℤ))‖ * ‖a (k : ℤ)‖)) *
          (Wr μ μ₂ r (k : ℤ) * S7 f μ₀ μ₁ μ₂ (k : ℤ)) := by ring
      _ ≤ 1 * (2 ^ μ / r * S7 f μ₀ μ₁ μ₂ (k : ℤ)) :=
          mul_le_mul h1 (mul_le_mul_of_nonneg_right (hW.trans hW2) hS) (by positivity) zero_le_one
      _ = _ := one_mul _
  have hs := sum_le_sum hk
  rw [← mul_sum, ← mul_sum] at hs
  have hS1 := S7_Ico_le (μ₀ := μ₀) (μ₁ := μ₁) (μ₂ := μ₂) hf (b := 2 ^ (2 * ρ)) (c := 2 ^ (μ₂ - μ₀) + 1)
    (by omega)
  unfold S8pp
  have hpos : (0 : ℝ) ≤ 2 ^ μ / r := by positivity
  have h3 := hs.trans (mul_le_mul_of_nonneg_left hS1 hpos)
  rw [show (2 : ℝ) ^ (μ + 1) / r = 2 * (2 ^ μ / r) by rw [pow_succ]; ring]
  linarith

/-- The blocks `jP < k ≤ (j+1)P`, `1 ≤ j < n`: `Σ_{P<k≤nP} S₇(k)/k³ ≤ P^{-3} Σ_{1≤j<n} j^{-3}`. -/
theorem S7_cube_blocks (hf : ∀ n, ‖f n‖ = 1) {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Ico (2 ^ (μ₂ - μ₀) + 1) (2 ^ (μ₂ - μ₀) * n + 1), S7 f μ₀ μ₁ μ₂ (k : ℤ) / (k : ℝ) ^ 3 ≤
      (((2 : ℝ) ^ (μ₂ - μ₀)) ^ 3)⁻¹ * ∑ j ∈ Ico 1 n, 1 / (j : ℝ) ^ 3 := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    set P := 2 ^ (μ₂ - μ₀) with hP
    have hP1 : 1 ≤ P := Nat.one_le_two_pow
    rw [← sum_Ico_consecutive _ (show P + 1 ≤ P * n + 1 by nlinarith)
      (show P * n + 1 ≤ P * (n + 1) + 1 by nlinarith), sum_Ico_succ_top hn]
    have hPn : (0 : ℝ) < (P : ℝ) * n := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have : (1 : ℝ) ≤ P := by exact_mod_cast hP1
      positivity
    have hblock : ∑ k ∈ Ico (P * n + 1) (P * (n + 1) + 1), S7 f μ₀ μ₁ μ₂ (k : ℤ) / (k : ℝ) ^ 3 ≤
        (((P : ℝ) * n) ^ 3)⁻¹ := by
      have e : P * (n + 1) + 1 = (P * n + 1) + P := by ring
      rw [e]
      calc _ ≤ ∑ k ∈ Ico (P * n + 1) (P * n + 1 + P), S7 f μ₀ μ₁ μ₂ (k : ℤ) * (((P : ℝ) * n) ^ 3)⁻¹ := by
            refine sum_le_sum (fun k hk => ?_)
            rw [mem_Ico] at hk
            have hkR : (P : ℝ) * n ≤ k := by
              have : P * n ≤ k := by omega
              exact_mod_cast this
            rw [div_eq_mul_inv]
            exact mul_le_mul_of_nonneg_left
              (inv_anti₀ (by positivity) (pow_le_pow_left₀ hPn.le hkR 3)) (S7_nonneg _)
        _ = (((P : ℝ) * n) ^ 3)⁻¹ := by
            rw [← sum_mul, hP, S7_Ico_block (μ₁ := μ₁) hf, one_mul]
    have e2 : (((P : ℝ) * n) ^ 3)⁻¹ = (((2 : ℝ) ^ (μ₂ - μ₀)) ^ 3)⁻¹ * (1 / (n : ℝ) ^ 3) := by
      rw [hP]; push_cast; rw [mul_pow, mul_inv, one_div]
    have ih' : ∑ k ∈ Ico (P + 1) (P * n + 1), S7 f μ₀ μ₁ μ₂ (k : ℤ) / (k : ℝ) ^ 3 ≤
        (((2 : ℝ) ^ (μ₂ - μ₀)) ^ 3)⁻¹ * ∑ j ∈ Ico 1 n, 1 / (j : ℝ) ^ 3 := ih
    calc _ ≤ (((2 : ℝ) ^ (μ₂ - μ₀)) ^ 3)⁻¹ * ∑ j ∈ Ico 1 n, 1 / (j : ℝ) ^ 3 +
          (((P : ℝ) * n) ^ 3)⁻¹ := add_le_add ih' hblock
      _ = _ := by rw [e2]; ring

/-- **(83)** (W0b Lemma 6.1(c)): `S₈'''(r) ≤ (2·(29/24)/π²) 2^{μ₀}/r`, where `29/24 ≥
Σ_{j≥1} j^{-3}` (W0b uses `1.2176`), from `|a_{h₁}| ≤ 1/(π|h₁|)`, `W_r(h₁) ≤ 2^{μ₂}/(r|h₁|)`,
`H = P·2^{2ρ}` and the `P`-blocks of `S₇`. -/
theorem S8ppp_le (hf : ∀ n, ‖f n‖ = 1) (hb : ∀ h : ℤ, h ≠ 0 → ‖a h‖ ≤ 1 / (π * |(h : ℝ)|))
    {ρ r : ℕ} (hr : 1 ≤ r) (h02 : μ₀ ≤ μ₂) (hH : H = 2 ^ (μ₂ - μ₀) * 2 ^ (2 * ρ)) :
    S8ppp f μ μ₀ μ₁ μ₂ a H r ≤ 2 * (29 / 24) / π ^ 2 * (2 ^ μ₀ / r) := by
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hpi := Real.pi_pos
  set c : ℝ := 2 ^ μ₂ / (π ^ 2 * r) with hc
  have hk : ∀ k ∈ (Ico (2 ^ (μ₂ - μ₀) + 1) (H + 1) : Finset ℕ),
      Fw f μ μ₀ μ₁ μ₂ a r (k : ℤ) ≤ c * (S7 f μ₀ μ₁ μ₂ (k : ℤ) / (k : ℝ) ^ 3) := by
    intro k hk
    rw [mem_Ico] at hk
    have hk1 : 1 ≤ k := le_trans (Nat.le_add_left 1 _) hk.1
    have hkR : (0 : ℝ) < k := by exact_mod_cast hk1
    have hk0 : (k : ℤ) ≠ 0 := by omega
    have hW := Wr_le' (μ := μ) (μ₂ := μ₂) (r := r) hk0
    rw [abs_natCast_intCast] at hW
    have ha1 := hb (k : ℤ) hk0
    have ha2 := hb (-(k : ℤ)) (by omega)
    rw [abs_natCast_intCast] at ha1
    rw [show (((-(k : ℤ) : ℤ)) : ℝ) = -((k : ℤ) : ℝ) by push_cast; ring, abs_neg,
      abs_natCast_intCast] at ha2
    unfold Fw
    have hS := S7_nonneg (f := f) (μ₀ := μ₀) (μ₁ := μ₁) (μ₂ := μ₂) (k : ℤ)
    have hWn := Wr_nonneg μ μ₂ r (k : ℤ)
    calc _ ≤ 1 / (π * k) * (1 / (π * k)) * (2 ^ μ₂ / (r * k)) * S7 f μ₀ μ₁ μ₂ (k : ℤ) := by
          gcongr
      _ = _ := by rw [hc]; field_simp
  have hs := sum_le_sum hk
  rw [← mul_sum] at hs
  have hQ : 1 ≤ 2 ^ (2 * ρ) := Nat.one_le_two_pow
  have hblocks := S7_cube_blocks (μ₁ := μ₁) (μ₀ := μ₀) (μ₂ := μ₂) hf hQ
  rw [← hH] at hblocks
  have hcube := cube_sum (2 ^ (2 * ρ))
  have hc0 : 0 ≤ c := by positivity
  have hP : (0 : ℝ) < 2 ^ (μ₂ - μ₀) := by positivity
  unfold S8ppp
  have hμ : (2 : ℝ) ^ μ₂ = 2 ^ μ₀ * 2 ^ (μ₂ - μ₀) := by rw [← pow_add]; congr 1; omega
  calc _ ≤ ((2 : ℝ) ^ (μ₂ - μ₀)) ^ 2 * (2 * (c * ((((2 : ℝ) ^ (μ₂ - μ₀)) ^ 3)⁻¹ * (29 / 24)))) := by
        gcongr
        refine hs.trans (mul_le_mul_of_nonneg_left (hblocks.trans ?_) hc0)
        exact mul_le_mul_of_nonneg_left hcube (by positivity)
    _ = _ := by rw [hc, hμ]; field_simp

/-- `2(29/24)/π² < 1/4` (so (83) gives `S₈''' < 0.25 · 2^{μ₀}/r`). -/
theorem const83_lt : 2 * (29 / 24) / π ^ 2 < 1 / 4 := by
  have h := Real.pi_gt_d2
  have h2 : (9.8 : ℝ) < π ^ 2 := by nlinarith
  rw [div_lt_iff₀ (by positivity)]
  linarith

end S8Tail

/-! ## W37: (80) with Lemma 10*, N1 and M5; the `r`-average -/

section Main80

variable {f : ℕ → ℂ} {μ μ₀ μ₁ μ₂ : ℕ} {a : ℤ → ℂ} {H : ℕ}

/-- `Σ_{0≤k<2^{2ρ}} S₇(k)` is the left side of (78*) at `λ₀` (`2^{μ₂-μ₀-λ₀} = 2^{2ρ}`). -/
theorem sum_S7_eq_L10 (ρ : ℕ) :
    ∑ k ∈ range (2 ^ (2 * ρ)), S7 f μ₀ μ₁ μ₂ k =
      ∑ h ∈ range (2 ^ (μ₂ - μ₀)), ∑ k ∈ range (2 ^ (2 * ρ)),
        ‖ghat (μ₂ - μ₀) (fun u => fmu12 f μ₁ μ₂ ((u : ℤ) * 2 ^ μ₀)) ((h : ℝ) + k) *
          ghat (μ₂ - μ₀) (fun u => fmu12 f μ₁ μ₂ ((u : ℤ) * 2 ^ μ₀)) h‖ ^ 2 := by
  unfold S7 gh
  rw [sum_comm]
  refine sum_congr rfl (fun h _ => sum_congr rfl (fun k _ => ?_))
  rw [Int.cast_natCast]

/-- **(80)** (W0b Lemma 6.1(d), with N1 and M5), under (S) with `ρ ≥ 2` (in place of (77), W0b
Remark 4.6), Lemma 11* being proved (`UstarLemma11.lemma10_lam0`, `K₁₁ = 36`):
`S₈'(r) ≤ 2^{μ+1} K₁₁ C 2^{-γ₁(λ₀, μ₁-μ₀)} (log 2^{μ₂-μ₁})² ≤ 16 K₁₁ C ρ² 2^{μ + (μ₁-μ₀-γ(2ρ))/2}`,
`16·36 = 576`. Fully covered. -/
theorem S8p_le80 {C : ℝ} (hC : 1 ≤ C) {γ : ℝ → ℝ} (hmono : Monotone γ) (hf : ∀ n, ‖f n‖ = 1)
    (hcarry : CarryConst C f) (hF : InF γ 10 f)
    (ha : ∀ h, ‖a h‖ ≤ ((2 : ℝ) ^ (μ₂ - μ₀))⁻¹) {ρ ρ' : ℕ} (hρ : 2 ≤ ρ) (hρ' : ρ' ≤ ρ)
    (hμ₂ : μ₂ = μ + 2 * ρ) (hμ₁ : μ₁ + 2 * ρ = μ) (hμ₀ : μ₀ + 2 * ρ' = μ₁)
    (hS2 : μ ≤ 15 * ρ + 14) (r : ℕ) :
    S8p f μ μ₀ μ₁ μ₂ a ρ r ≤ 2 ^ (μ + 1) * (36 * C *
        (2 : ℝ) ^ (-((γ ((2 * ρ + 2 * ρ' : ℕ) : ℝ) - μ₁ + μ₀) / 2)) *
        Real.log ((2 : ℝ) ^ (μ₂ - μ₁)) ^ 2) ∧
      2 ^ (μ + 1) * (36 * C * (2 : ℝ) ^ (-((γ ((2 * ρ + 2 * ρ' : ℕ) : ℝ) - μ₁ + μ₀) / 2)) *
        Real.log ((2 : ℝ) ^ (μ₂ - μ₁)) ^ 2) ≤
      576 * C * (ρ : ℝ) ^ 2 * 2 ^ μ * (2 : ℝ) ^ (((μ₁ : ℝ) - μ₀ - γ (2 * ρ)) / 2) := by
  have hL10 := UstarLemma11.lemma10_lam0 hC hmono hf hcarry hF hρ hρ' hμ₂ hμ₁ hμ₀ hS2
  rw [← sum_S7_eq_L10] at hL10
  refine ⟨(S8p_le (μ₁ := μ₁) ha ρ r).trans (mul_le_mul_of_nonneg_left hL10 (by positivity)), ?_⟩
  have hg : γ (2 * ρ) ≤ γ ((2 * ρ + 2 * ρ' : ℕ) : ℝ) := hmono (by push_cast; linarith [
    (Nat.cast_nonneg ρ' : (0 : ℝ) ≤ ρ')])
  have hexp : (2 : ℝ) ^ (-((γ ((2 * ρ + 2 * ρ' : ℕ) : ℝ) - μ₁ + μ₀) / 2)) ≤
      (2 : ℝ) ^ (((μ₁ : ℝ) - μ₀ - γ (2 * ρ)) / 2) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hlog : Real.log ((2 : ℝ) ^ (μ₂ - μ₁)) ^ 2 ≤ 8 * (ρ : ℝ) ^ 2 := by
    rw [Real.log_pow, show μ₂ - μ₁ = 4 * ρ by omega]
    have h1 := Real.log_two_lt_d9
    have h2 := Real.log_two_gt_d9
    have hl2 : Real.log 2 ^ 2 ≤ 1 / 2 := by nlinarith
    push_cast
    calc ((4 : ℝ) * ρ * Real.log 2) ^ 2 = 16 * (ρ : ℝ) ^ 2 * Real.log 2 ^ 2 := by ring
      _ ≤ 16 * (ρ : ℝ) ^ 2 * (1 / 2) := by gcongr
      _ = _ := by ring
  have hC0 : 0 ≤ C := by linarith
  have h1 : (0 : ℝ) ≤ (2 : ℝ) ^ (-((γ ((2 * ρ + 2 * ρ' : ℕ) : ℝ) - μ₁ + μ₀) / 2)) := by positivity
  have h2 : (0 : ℝ) ≤ Real.log ((2 : ℝ) ^ (μ₂ - μ₁)) ^ 2 := by positivity
  calc _ ≤ (2 : ℝ) ^ (μ + 1) * (36 * C * (2 : ℝ) ^ (((μ₁ : ℝ) - μ₀ - γ (2 * ρ)) / 2) *
        (8 * (ρ : ℝ) ^ 2)) := by gcongr
    _ = _ := by rw [pow_succ]; ring

/-- `Σ_{1≤r<R} 1/r ≤ 1 + log R` ((E2)). -/
theorem harm_Ico (R : ℕ) (hR : 1 ≤ R) : ∑ r ∈ Ico 1 R, 1 / (r : ℝ) ≤ 1 + Real.log R := by
  have h := E2_harmonic (X := (R : ℝ)) (by exact_mod_cast hR)
  rw [Nat.floor_natCast] at h
  refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)) h
  intro x; simp only [mem_Ico, mem_Icc]; omega

/-- **(82)+(83) averaged, and (d)** (W0b Lemma 6.1(c),(d)): with `R = 2^ρ`,
`(1/R) Σ_{1≤r<R} S₈(r) ≤ 576 C ρ² 2^μ 2^{(μ₁-μ₀-γ(2ρ))/2} + 4ρ 2^μ/2^ρ`. -/
theorem avg_S8 {C : ℝ} (hC : 1 ≤ C) {γ : ℝ → ℝ} (hmono : Monotone γ) (hf : ∀ n, ‖f n‖ = 1)
    (hcarry : CarryConst C f) (hF : InF γ 10 f)
    (ha : ∀ h, ‖a h‖ ≤ ((2 : ℝ) ^ (μ₂ - μ₀))⁻¹)
    (hb : ∀ h : ℤ, h ≠ 0 → ‖a h‖ ≤ 1 / (π * |(h : ℝ)|)) {ρ ρ' : ℕ} (hρ : 2 ≤ ρ) (hρ' : ρ' ≤ ρ)
    (hμ₂ : μ₂ = μ + 2 * ρ) (hμ₁ : μ₁ + 2 * ρ = μ) (hμ₀ : μ₀ + 2 * ρ' = μ₁)
    (hS2 : μ ≤ 15 * ρ + 14) (hH : H = 2 ^ (μ₂ - μ₀) * 2 ^ (2 * ρ)) :
    ((2 : ℝ) ^ ρ)⁻¹ * ∑ r ∈ Ico 1 (2 ^ ρ), S8 f μ μ₀ μ₁ μ₂ a H r ≤
      576 * C * (ρ : ℝ) ^ 2 * 2 ^ μ * (2 : ℝ) ^ (((μ₁ : ℝ) - μ₀ - γ (2 * ρ)) / 2) +
        4 * ρ * 2 ^ μ / 2 ^ ρ := by
  set B := 576 * C * (ρ : ℝ) ^ 2 * 2 ^ μ * (2 : ℝ) ^ (((μ₁ : ℝ) - μ₀ - γ (2 * ρ)) / 2) with hB
  have h02 : μ₀ ≤ μ₂ := by omega
  have hQP : 2 ^ (2 * ρ) ≤ 2 ^ (μ₂ - μ₀) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hPH : 2 ^ (μ₂ - μ₀) ≤ H := by rw [hH]; exact Nat.le_mul_of_pos_right _ (by positivity)
  have hμ0 : (2 : ℝ) ^ μ₀ * 4 ≤ 2 ^ μ := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hc := const83_lt
  have hterm : ∀ r ∈ Ico 1 (2 ^ ρ), S8 f μ μ₀ μ₁ μ₂ a H r ≤ B + (2.0625 * 2 ^ μ) * (1 / (r : ℝ)) := by
    intro r hr
    rw [mem_Ico] at hr
    have hrR : (0 : ℝ) < r := by exact_mod_cast hr.1
    rw [S8_split ρ r hQP hPH]
    have e1 := (S8p_le80 hC hmono hf hcarry hF ha hρ hρ' hμ₂ hμ₁ hμ₀ hS2 r)
    have e2 := S8pp_le (μ₁ := μ₁) hf ha hr.1 hμ₂
    have e3 := S8ppp_le (μ := μ) (μ₁ := μ₁) hf hb (ρ := ρ) hr.1 h02 hH
    have e4 : 2 * (29 / 24) / π ^ 2 * (2 ^ μ₀ / r) ≤ (1 / 4) * (2 ^ μ₀ / r) :=
      mul_le_mul_of_nonneg_right hc.le (by positivity)
    have e5 : (2 : ℝ) ^ (μ + 1) / r + 1 / 4 * (2 ^ μ₀ / r) ≤ 2.0625 * 2 ^ μ * (1 / r) := by
      rw [pow_succ]
      have : (2 : ℝ) ^ μ₀ / r ≤ 2 ^ μ / 4 / r := by
        apply div_le_div_of_nonneg_right _ hrR.le; linarith
      have e : (2 : ℝ) ^ μ * 2 / r + 1 / 4 * (2 ^ μ / 4 / r) = 2.0625 * 2 ^ μ * (1 / r) := by
        field_simp; ring
      nlinarith
    linarith [e1.1, e1.2]
  have hR1 : 1 ≤ 2 ^ ρ := Nat.one_le_two_pow
  have hsum := sum_le_sum hterm
  rw [sum_add_distrib, sum_const, ← mul_sum, Nat.card_Ico, nsmul_eq_mul] at hsum
  have hharm := harm_Ico (2 ^ ρ) hR1
  have hlog : 1 + Real.log ((2 ^ ρ : ℕ) : ℝ) ≤ 1.7 * ρ := by
    push_cast; rw [Real.log_pow]
    have := Real.log_two_lt_d9
    have : (2 : ℝ) ≤ ρ := by exact_mod_cast hρ
    nlinarith
  have hB0 : 0 ≤ B := by rw [hB]; have : (0 : ℝ) ≤ C := by linarith
                         positivity
  have hRpos : (0 : ℝ) < 2 ^ ρ := by positivity
  have hcast : (((2 ^ ρ - 1 : ℕ)) : ℝ) ≤ 2 ^ ρ := by
    have : 2 ^ ρ - 1 ≤ 2 ^ ρ := Nat.sub_le _ _
    exact_mod_cast this
  have hmu : (0 : ℝ) ≤ 2.0625 * 2 ^ μ := by positivity
  calc ((2 : ℝ) ^ ρ)⁻¹ * ∑ r ∈ Ico 1 (2 ^ ρ), S8 f μ μ₀ μ₁ μ₂ a H r
      ≤ ((2 : ℝ) ^ ρ)⁻¹ * (((2 ^ ρ - 1 : ℕ) : ℝ) * B + 2.0625 * 2 ^ μ * (1.7 * ρ)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        refine hsum.trans ?_
        gcongr
        exact hharm.trans hlog
    _ ≤ ((2 : ℝ) ^ ρ)⁻¹ * ((2 : ℝ) ^ ρ * B + 2.0625 * 2 ^ μ * (1.7 * ρ)) := by gcongr
    _ = B + 3.50625 * ρ * 2 ^ μ / 2 ^ ρ := by field_simp; ring
    _ ≤ B + 4 * ρ * 2 ^ μ / 2 ^ ρ := by
        gcongr
        norm_num

end Main80

/-! ## W37: (84) -/

section Main84

variable {f : ℕ → ℂ} {μ ν μ₀ μ₁ μ₂ : ℕ} {a : ℤ → ℂ} {H : ℕ}

/-- The constant of (84): `K₈₄ = 96 K₁₁ + 24 = 3480` with `K₁₁ = 36`. -/
def K84 : ℕ := 96 * 36 + 24

theorem K84_eq : K84 = 3480 := rfl

theorem S8_nonneg (r : ℕ) : 0 ≤ S8 f μ μ₀ μ₁ μ₂ a H r := by
  unfold S8
  refine mul_nonneg (by positivity) (sum_nonneg (fun h _ => ?_))
  exact Fw_nonneg (f := f) (μ := μ) (μ₀ := μ₀) (μ₁ := μ₁) (μ₂ := μ₂) (a := a) r h

theorem VS_nonneg (s : ℕ) : 0 ≤ VS μ₀ μ₁ μ₂ ν s :=
  sum_nonneg (fun _ _ => Vs_nonneg _ _ _ _ _ _)

theorem rpow_split84 (h01 : μ₀ ≤ μ₁) (g : ℝ) :
    (2 : ℝ) ^ ((μ : ℝ) + ν + 3 / 2 * ((μ₁ : ℝ) - μ₀) - g / 2) =
      2 ^ μ * 2 ^ ν * 2 ^ (μ₁ - μ₀) * (2 : ℝ) ^ (((μ₁ : ℝ) - μ₀ - g) / 2) := by
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_natCast (2 : ℝ) (μ₁ - μ₀),
    ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
  congr 1
  push_cast [Nat.cast_sub h01]
  ring

/-- **(84)** (W0b Lemma 6.1(e)), under (S) with `ρ ≥ 2` and `μ ≤ 15ρ + 14` (from
`ρ = ⌊μ/15⌋`), `15ρ ≤ μ ≤ ν`, any `0 ≤ ρ' ≤ ρ`, `H = P·2^{2ρ}`, Vaaler coefficients with
`|a_h| ≤ α = 1/P` and `|a_h| ≤ 1/(π|h|)` (`h ≠ 0`), `m`-ranges of at most `2^μ` consecutive
integers (depending on `s`) and an `n`-range of at most `2^ν`:
`(1/RS) Σ_{1≤r<R} Σ_{1≤s<S} |S₄'(r,s)| ≤ K₈₄ C ρ³ 2^{μ+ν+(3/2)(μ₁-μ₀)-γ(2ρ)/2}`,
`R = 2^ρ`, `S = 2^{2ρ}`, `K₈₄ = 3480`. Lemma 11* is proved (not assumed). Fully covered;
(77) is replaced by `ρ ≥ 2` (W0b Remark 4.6). -/
theorem bound84 {C : ℝ} (hC : 1 ≤ C) {γ : ℝ → ℝ} (hmono : Monotone γ) (hf : ∀ n, ‖f n‖ = 1)
    (hcarry : CarryConst C f) (hF : InF γ 10 f)
    (ha : ∀ h, ‖a h‖ ≤ ((2 : ℝ) ^ (μ₂ - μ₀))⁻¹)
    (hb : ∀ h : ℤ, h ≠ 0 → ‖a h‖ ≤ 1 / (π * |(h : ℝ)|)) {ρ ρ' : ℕ} (hρ : 2 ≤ ρ) (hρ' : ρ' ≤ ρ)
    (hμ₂ : μ₂ = μ + 2 * ρ) (hμ₁ : μ₁ + 2 * ρ = μ) (hμ₀ : μ₀ + 2 * ρ' = μ₁)
    (hS2 : μ ≤ 15 * ρ + 14) (hμρ : 15 * ρ ≤ μ) (hμν : μ ≤ ν)
    (hH : H = 2 ^ (μ₂ - μ₀) * 2 ^ (2 * ρ)) (m₀ : ℕ → ℤ) (Mc : ℕ → ℕ) (hMc : ∀ s, Mc s ≤ 2 ^ μ)
    (n₀ : ℤ) {Nc : ℕ} (hNc : Nc ≤ 2 ^ ν) :
    ((2 : ℝ) ^ ρ * 2 ^ (2 * ρ))⁻¹ * ∑ r ∈ Ico 1 (2 ^ ρ), ∑ s ∈ Ico 1 (2 ^ (2 * ρ)),
        ‖S4d f μ₀ μ₁ μ₂ a H (Ico (m₀ s) (m₀ s + Mc s)) (Ico n₀ (n₀ + Nc)) r s‖ ≤
      (K84 : ℝ) * C * (ρ : ℝ) ^ 3 *
        (2 : ℝ) ^ ((μ : ℝ) + ν + 3 / 2 * ((μ₁ : ℝ) - μ₀) - γ (2 * ρ) / 2) := by
  have h01 : μ₀ ≤ μ₁ := by omega
  have h12 : μ₁ ≤ μ₂ := by omega
  -- the diagonal bound for each `(r, s)`
  have hdiag : ∀ r ∈ Ico 1 (2 ^ ρ), ∀ s ∈ Ico 1 (2 ^ (2 * ρ)),
      ‖S4d f μ₀ μ₁ μ₂ a H (Ico (m₀ s) (m₀ s + Mc s)) (Ico n₀ (n₀ + Nc)) r s‖ ≤
        S8 f μ μ₀ μ₁ μ₂ a H r * VS μ₀ μ₁ μ₂ ν s := by
    intro r hr s _
    rw [mem_Ico] at hr
    have hHr : 2 * H * r ≤ 2 ^ μ₂ := by
      calc 2 * H * r ≤ 2 * H * 2 ^ ρ := Nat.mul_le_mul_left _ hr.2.le
        _ = 2 ^ (1 + (μ₂ - μ₀) + 2 * ρ + ρ) := by rw [hH, pow_add, pow_add, pow_add]; ring
        _ ≤ 2 ^ μ₂ := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact diag_bound h01 h12 hr.1 hHr (m₀ s) n₀ (hMc s) hNc s
  have hsum := sum_le_sum (fun r hr => sum_le_sum (fun s hs => hdiag r hr s hs))
  rw [← sum_mul_sum] at hsum
  -- the two averages
  have hS8 := avg_S8 hC hmono hf hcarry hF ha hb hρ hρ' hμ₂ hμ₁ hμ₀ hS2 hH
  have hVS := VS_sum (ν := ν) h01 h12 (2 ^ (2 * ρ)) Nat.one_le_two_pow
  rw [show μ₂ - μ₁ = 4 * ρ by omega] at hVS
  have hA := A_rho_le (by omega : 1 ≤ ρ) (show 15 * ρ ≤ ν by omega)
  have hS1 : (((2 ^ (2 * ρ) - 1 : ℕ)) : ℝ) ≤ 2 ^ (2 * ρ) := by
    have : 2 ^ (2 * ρ) - 1 ≤ 2 ^ (2 * ρ) := Nat.sub_le _ _
    exact_mod_cast this
  have hVSavg : ((2 : ℝ) ^ (2 * ρ))⁻¹ * ∑ s ∈ Ico 1 (2 ^ (2 * ρ)), VS μ₀ μ₁ μ₂ ν s ≤
      2 ^ (μ₁ - μ₀) * (6 * ρ * 2 ^ ν) := by
    have hpos : (0 : ℝ) < 2 ^ (2 * ρ) := by positivity
    rw [inv_mul_le_iff₀ hpos]
    refine hVS.trans ?_
    have : (0 : ℝ) ≤ 2 ^ (μ₁ - μ₀) := by positivity
    calc _ ≤ ((2 : ℝ) ^ (2 * ρ)) * 2 ^ (μ₁ - μ₀) *
          (((4 * ρ : ℕ) + 1 : ℝ) * 2 ^ ν + 2 ^ (4 * ρ) * (1 + (4 * ρ : ℕ) * Real.log 2)) := by
          gcongr
      _ ≤ ((2 : ℝ) ^ (2 * ρ)) * 2 ^ (μ₁ - μ₀) * (6 * ρ * 2 ^ ν) := by gcongr
      _ = _ := by ring
  -- γ(2ρ) ≤ ρ ((26))
  have hγ : γ (2 * ρ) ≤ ρ := by
    have := gamma_le_half (c := 10) (by norm_num) hf hF (2 * ρ)
    push_cast at this; linarith
  set Eb : ℝ := (2 : ℝ) ^ (((μ₁ : ℝ) - μ₀ - γ (2 * ρ)) / 2) with hEb
  have hRinv : ((2 : ℝ) ^ ρ)⁻¹ ≤ Eb := by
    rw [hEb, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have : (μ₀ : ℝ) ≤ μ₁ := by exact_mod_cast h01
    linarith
  have hS8sum0 : 0 ≤ ∑ r ∈ Ico 1 (2 ^ ρ), S8 f μ μ₀ μ₁ μ₂ a H r :=
    sum_nonneg (fun r _ => S8_nonneg r)
  have hVSsum0 : 0 ≤ ∑ s ∈ Ico 1 (2 ^ (2 * ρ)), VS μ₀ μ₁ μ₂ ν s :=
    sum_nonneg (fun s _ => VS_nonneg s)
  have hρ1 : (1 : ℝ) ≤ ρ := by exact_mod_cast (by omega : 1 ≤ ρ)
  have hC0 : (0 : ℝ) ≤ C := by linarith
  have hEb0 : 0 ≤ Eb := by positivity
  rw [rpow_split84 h01, ← hEb]
  calc ((2 : ℝ) ^ ρ * 2 ^ (2 * ρ))⁻¹ * ∑ r ∈ Ico 1 (2 ^ ρ), ∑ s ∈ Ico 1 (2 ^ (2 * ρ)),
        ‖S4d f μ₀ μ₁ μ₂ a H (Ico (m₀ s) (m₀ s + Mc s)) (Ico n₀ (n₀ + Nc)) r s‖
      ≤ ((2 : ℝ) ^ ρ * 2 ^ (2 * ρ))⁻¹ * ((∑ r ∈ Ico 1 (2 ^ ρ), S8 f μ μ₀ μ₁ μ₂ a H r) *
          ∑ s ∈ Ico 1 (2 ^ (2 * ρ)), VS μ₀ μ₁ μ₂ ν s) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (((2 : ℝ) ^ ρ)⁻¹ * ∑ r ∈ Ico 1 (2 ^ ρ), S8 f μ μ₀ μ₁ μ₂ a H r) *
          (((2 : ℝ) ^ (2 * ρ))⁻¹ * ∑ s ∈ Ico 1 (2 ^ (2 * ρ)), VS μ₀ μ₁ μ₂ ν s) := by
        rw [mul_inv]; ring
    _ ≤ (576 * C * (ρ : ℝ) ^ 2 * 2 ^ μ * Eb + 4 * ρ * 2 ^ μ / 2 ^ ρ) *
          (2 ^ (μ₁ - μ₀) * (6 * ρ * 2 ^ ν)) :=
        mul_le_mul hS8 hVSavg (by positivity) (by positivity)
    _ = 3456 * C * (ρ : ℝ) ^ 3 * (2 ^ μ * 2 ^ ν * 2 ^ (μ₁ - μ₀) * Eb) +
          24 * (ρ : ℝ) ^ 2 * (2 ^ μ * 2 ^ ν * 2 ^ (μ₁ - μ₀) * ((2 : ℝ) ^ ρ)⁻¹) := by
        field_simp; ring
    _ ≤ 3456 * C * (ρ : ℝ) ^ 3 * (2 ^ μ * 2 ^ ν * 2 ^ (μ₁ - μ₀) * Eb) +
          24 * (C * (ρ : ℝ) ^ 3) * (2 ^ μ * 2 ^ ν * 2 ^ (μ₁ - μ₀) * Eb) := by
        have hρ23 : (ρ : ℝ) ^ 2 ≤ C * (ρ : ℝ) ^ 3 := by
          have e1 : (ρ : ℝ) ^ 2 ≤ (ρ : ℝ) ^ 3 := by
            rw [pow_succ (ρ : ℝ) 2]; nlinarith [sq_nonneg (ρ : ℝ)]
          have e2 : (ρ : ℝ) ^ 3 ≤ C * (ρ : ℝ) ^ 3 := le_mul_of_one_le_left (by positivity) hC
          linarith
        gcongr
    _ = _ := by rw [K84]; push_cast; ring

end Main84

/-! ## W38: the off-diagonal part (85) -/

section OffDiag

/-- The `n`-sum of (85): Lemma P1:L4 on each block of `2^{μ₂}` consecutive `n`
(`J = 2^{ν-μ₂}` with truncated subtraction, i.e. `max(1, 2^{ν-μ₂})`). -/
theorem nsum_le (μ ν μ₂ : ℕ) (A : ℤ) (B : ℝ) (n₀ : ℤ) {Nc : ℕ} (hNc : Nc ≤ 2 ^ ν) :
    ∑ n ∈ Ico n₀ (n₀ + Nc), minSin (2 ^ μ) (((A : ℝ) * n + B) / 2 ^ μ₂) ≤
      ((2 ^ (ν - μ₂) : ℕ) : ℝ) *
        ((Int.gcd A ((2 ^ μ₂ : ℕ) : ℤ) : ℝ) * 2 ^ μ + 2 ^ μ₂ * (1 + μ₂ * Real.log 2)) := by
  set F : ℤ → ℝ := fun n => minSin (2 ^ μ) (((A : ℝ) * n + B) / 2 ^ μ₂) with hF
  have hper : ∀ n, F (n + ((2 ^ μ₂ : ℕ) : ℤ)) = F n := by
    intro n; simp only [hF]
    rw [show ((A : ℝ) * ((n + ((2 ^ μ₂ : ℕ) : ℤ) : ℤ) : ℝ) + B) / 2 ^ μ₂ =
        ((A : ℝ) * n + B) / 2 ^ μ₂ + ((A : ℤ) : ℝ) by push_cast; field_simp; ring]
    exact UstarLemma9.minSin_add_int _ _ _
  have hF0 : ∀ n, 0 ≤ F n := fun n => minSin_nonneg (by positivity) _
  obtain ⟨h1, -⟩ := E4_periodic_sum (m := 2 ^ μ₂) Nat.one_le_two_pow hF0 hper n₀ Nc
  have hceil : (⌈(Nc : ℝ) / ((2 ^ μ₂ : ℕ) : ℝ)⌉₊ : ℝ) ≤ ((2 ^ (ν - μ₂) : ℕ) : ℝ) := by
    have : ⌈(Nc : ℝ) / ((2 ^ μ₂ : ℕ) : ℝ)⌉₊ ≤ 2 ^ (ν - μ₂) := by
      rw [Nat.ceil_le, div_le_iff₀ (by positivity)]
      have : Nc ≤ 2 ^ (ν - μ₂) * 2 ^ μ₂ :=
        hNc.trans (by rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega))
      exact_mod_cast this
    exact_mod_cast this
  obtain ⟨hL, hL2⟩ := UstarPrimes.L4_explicit A (m := 2 ^ μ₂) Nat.one_le_two_pow B (2 ^ μ)
  have e : ((2 ^ μ₂ : ℕ) : ℝ) = (2 : ℝ) ^ μ₂ := by push_cast; ring
  have hL' : ∑ n ∈ range (2 ^ μ₂), F n ≤
      (Int.gcd A ((2 ^ μ₂ : ℕ) : ℤ) : ℝ) * 2 ^ μ + 2 ^ μ₂ * (1 + μ₂ * Real.log 2) := by
    have hh := hL.trans hL2
    rw [e, Real.log_pow] at hh
    refine le_trans (le_of_eq ?_) hh
    refine sum_congr rfl (fun n _ => ?_); simp only [hF]; rw [Int.cast_natCast]
  have hS0 : 0 ≤ ∑ n ∈ range (2 ^ μ₂), F n := sum_nonneg (fun n _ => hF0 n)
  calc _ = ∑ n ∈ Ico n₀ (n₀ + Nc), F n := rfl
    _ ≤ _ := h1
    _ ≤ _ := mul_le_mul hceil hL' hS0 (by positivity)

variable {f : ℕ → ℂ} {μ ν μ₀ μ₁ μ₂ : ℕ} {a : ℤ → ℂ} {H : ℕ}

/-- `|Tm| ≤ Σ_n min(2^μ, |sin π((h₀+h₁)n + h₁r)/2^{μ₂}|⁻¹)`, uniformly in `k, h₃` ((G) over `m`). -/
theorem Tm_le (r s : ℕ) (h₀ h₁ : ℤ) (k h₃ : ℕ) (m₀ n₀ : ℤ) {Mc Nc : ℕ} (hMc : Mc ≤ 2 ^ μ) :
    ‖Tm μ₀ μ₁ μ₂ (Ico m₀ (m₀ + Mc)) (Ico n₀ (n₀ + Nc)) r s h₀ h₁ k h₃‖ ≤
      ∑ n ∈ Ico n₀ (n₀ + Nc), minSin (2 ^ μ)
        ((((h₀ + h₁ : ℤ) : ℝ) * n + (h₁ * r : ℝ)) / 2 ^ μ₂) := by
  unfold Tm
  rw [sum_comm]
  refine (norm_sum_le _ _).trans (sum_le_sum (fun n _ => ?_))
  have e : ∑ m ∈ Ico m₀ (m₀ + Mc), ee (phase μ₀ μ₁ μ₂ r s h₀ h₁ k h₃ m n) =
      ee (((h₃ : ℝ) - k) * ((2 : ℝ) ^ (μ₁ - μ₀) * s) * n / 2 ^ (μ₂ - μ₀)) *
        ∑ m ∈ Ico m₀ (m₀ + Mc), ee (m * ((((h₀ + h₁ : ℤ) : ℝ) * n + (h₁ * r : ℝ)) / 2 ^ μ₂)) := by
    rw [mul_sum]; refine sum_congr rfl (fun m _ => ?_)
    rw [← ee_add]; congr 1; unfold phase; push_cast; ring
  rw [e, norm_mul, norm_ee, one_mul]
  exact (geom_sum_le m₀ Mc _).trans (UstarLemma9.minSin_mono (by exact_mod_cast hMc) _)

/-- `Σ_{0≤k<P} |ĝ(t+k)| |ĝ(k)| ≤ 1` (AM–GM and (81)). -/
theorem sum_gh_prod_le (hf : ∀ n, ‖f n‖ = 1) (t : ℝ) :
    ∑ k ∈ range (2 ^ (μ₂ - μ₀)), ‖gh f μ₀ μ₁ μ₂ ((k : ℝ) + t)‖ * ‖gh f μ₀ μ₁ μ₂ k‖ ≤ 1 := by
  have h1 := parseval_gh (μ₀ := μ₀) (μ₁ := μ₁) (μ₂ := μ₂) hf t
  have h2 := parseval_gh0 (μ₀ := μ₀) (μ₁ := μ₁) (μ₂ := μ₂) hf
  calc _ ≤ ∑ k ∈ range (2 ^ (μ₂ - μ₀)),
        (‖gh f μ₀ μ₁ μ₂ ((k : ℝ) + t)‖ ^ 2 + ‖gh f μ₀ μ₁ μ₂ k‖ ^ 2) / 2 :=
        sum_le_sum (fun k _ => by
          nlinarith [sq_nonneg (‖gh f μ₀ μ₁ μ₂ ((k : ℝ) + t)‖ - ‖gh f μ₀ μ₁ μ₂ k‖)])
    _ = 1 := by rw [← sum_div, sum_add_distrib, h1, h2]; norm_num

/-- The coefficient sum: `Σ_{|h|≤H} |a_h| ≤ 4 + (2/π) log⁺(αH)` with `αH = 2^{2ρ}` gives
`(Σ|a_h|)² ≤ 24ρ²` (W0b: `≤ (4.89ρ)² ≤ 24ρ²`). -/
theorem coef_sum_sq {ρ : ℕ} (hρ : 1 ≤ ρ) {S : ℝ} (hS0 : 0 ≤ S)
    (hS : S ≤ 4 + 2 / π * max 0 (Real.log ((2 : ℝ) ^ (2 * ρ)))) : S ^ 2 ≤ 24 * (ρ : ℝ) ^ 2 := by
  have hl := Real.log_two_lt_d9
  have hl0 := Real.log_two_gt_d9
  have hpi := Real.pi_gt_d2
  have hlog : Real.log ((2 : ℝ) ^ (2 * ρ)) = 2 * ρ * Real.log 2 := by
    rw [Real.log_pow]; push_cast; ring
  rw [hlog, max_eq_right (by positivity)] at hS
  have hρR : (1 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have hc : 2 / π * (2 * ρ * Real.log 2) ≤ 0.8831 * ρ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  have h4 : S ≤ 4.8831 * ρ := by linarith
  have : S ^ 2 ≤ (4.8831 * ρ) ^ 2 := pow_le_pow_left₀ hS0 h4 2
  nlinarith

/-- **(85)** (W0b Lemma 6.1(f), with P4b.1), under (S) with `ρ ≥ 1`, `15ρ ≤ μ ≤ ν`, any
`0 ≤ ρ' ≤ ρ`, `H = P·2^{2ρ}`, Vaaler coefficients with `|a_h| ≤ α`... only
`Σ_{|h|≤H}|a_h| ≤ 4 + (2/π) log⁺(αH)` is used, `m`-range of at most `2^μ` and `n`-range of at
most `2^ν` consecutive integers, every `r, s`:
`|S₄''(r,s)| ≤ 48ρ²μ₂ 2^{μ+ν+3(μ₂-μ₀)+2ρ}(2^{-μ₂}+2^{-ν}) ≤ (μ+ν)³ 2^{μ+ν+3(μ₂-μ₀)+2ρ}(2^{-μ₂}+2^{-ν})`.
Fully covered. -/
theorem bound85 (hf : ∀ n, ‖f n‖ = 1)
    (hsum : ∑ h ∈ Icc (-(H : ℤ)) H, ‖a h‖ ≤
      4 + 2 / π * max 0 (Real.log (((2 : ℝ) ^ (μ₂ - μ₀))⁻¹ * H)))
    {ρ ρ' : ℕ} (hρ : 1 ≤ ρ) (_hρ' : ρ' ≤ ρ)
    (hμ₂ : μ₂ = μ + 2 * ρ) (hμ₁ : μ₁ + 2 * ρ = μ) (hμ₀ : μ₀ + 2 * ρ' = μ₁)
    (hμρ : 15 * ρ ≤ μ) (hμν : μ ≤ ν) (hH : H = 2 ^ (μ₂ - μ₀) * 2 ^ (2 * ρ))
    (m₀ n₀ : ℤ) {Mc Nc : ℕ} (hMc : Mc ≤ 2 ^ μ) (hNc : Nc ≤ 2 ^ ν) (r s : ℕ) :
    ‖S4o f μ₀ μ₁ μ₂ a H (Ico m₀ (m₀ + Mc)) (Ico n₀ (n₀ + Nc)) r s‖ ≤
      48 * (ρ : ℝ) ^ 2 * μ₂ * 2 ^ (μ + ν + 3 * (μ₂ - μ₀) + 2 * ρ) *
        (((2 : ℝ) ^ μ₂)⁻¹ + ((2 : ℝ) ^ ν)⁻¹) ∧
      48 * (ρ : ℝ) ^ 2 * μ₂ * 2 ^ (μ + ν + 3 * (μ₂ - μ₀) + 2 * ρ) *
        (((2 : ℝ) ^ μ₂)⁻¹ + ((2 : ℝ) ^ ν)⁻¹) ≤
      ((μ + ν : ℕ) : ℝ) ^ 3 * 2 ^ (μ + ν + 3 * (μ₂ - μ₀) + 2 * ρ) *
        (((2 : ℝ) ^ μ₂)⁻¹ + ((2 : ℝ) ^ ν)⁻¹) := by
  set Zc : ℝ := 2 * μ₂ * H * (2 ^ (μ + ν) * (((2 : ℝ) ^ μ₂)⁻¹ + ((2 : ℝ) ^ ν)⁻¹)) with hZc
  have hHR : (H : ℝ) = 2 ^ (μ₂ - μ₀) * 2 ^ (2 * ρ) := by rw [hH]; push_cast; ring
  -- the `n`-sum bound, uniform in `(h₀, h₁)` with `h₀ + h₁ ≠ 0`
  have hZ : ∀ h₀ ∈ Icc (-(H : ℤ)) H, ∀ h₁ ∈ Icc (-(H : ℤ)) H, h₀ + h₁ ≠ 0 →
      ∑ n ∈ Ico n₀ (n₀ + Nc), minSin (2 ^ μ)
        ((((h₀ + h₁ : ℤ) : ℝ) * n + (h₁ * r : ℝ)) / 2 ^ μ₂) ≤ Zc := by
    intro h₀ hh₀ h₁ hh₁ hne
    rw [mem_Icc] at hh₀ hh₁
    refine (nsum_le μ ν μ₂ (h₀ + h₁) _ n₀ hNc).trans ?_
    have hg : (Int.gcd (h₀ + h₁) ((2 ^ μ₂ : ℕ) : ℤ) : ℝ) ≤ 2 * H := by
      have h1 : Int.gcd (h₀ + h₁) ((2 ^ μ₂ : ℕ) : ℤ) ≤ (h₀ + h₁).natAbs :=
        Nat.le_of_dvd (Int.natAbs_pos.2 hne) (Int.gcd_dvd_natAbs_left _ _)
      have h2 : (h₀ + h₁).natAbs ≤ 2 * H := by omega
      exact_mod_cast h1.trans h2
    have hμ₂4 : (4 : ℝ) ≤ μ₂ := by
      have : 4 ≤ μ₂ := by omega
      exact_mod_cast this
    have hlog : 1 + (μ₂ : ℝ) * Real.log 2 ≤ μ₂ := by
      have := Real.log_two_lt_d9; nlinarith
    have hE5 : (2 : ℝ) ^ μ₂ ≤ H * 2 ^ μ := by
      rw [hHR, ← pow_add, ← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
    have hJ : ((2 ^ (ν - μ₂) : ℕ) : ℝ) * 2 ^ μ ≤
        2 ^ (μ + ν) * (((2 : ℝ) ^ μ₂)⁻¹ + ((2 : ℝ) ^ ν)⁻¹) := by
      push_cast
      rcases le_or_gt μ₂ ν with h | h
      · have : (2 : ℝ) ^ (ν - μ₂) = 2 ^ ν / 2 ^ μ₂ := by
          rw [eq_div_iff (by positivity), ← pow_add, Nat.sub_add_cancel h]
        rw [this, pow_add, mul_add]
        have : (0 : ℝ) ≤ 2 ^ μ * 2 ^ ν * (2 ^ ν)⁻¹ := by positivity
        have e : (2 : ℝ) ^ ν / 2 ^ μ₂ * 2 ^ μ = 2 ^ μ * 2 ^ ν * (2 ^ μ₂)⁻¹ := by
          field_simp
        linarith
      · rw [Nat.sub_eq_zero_of_le h.le, pow_zero, one_mul, pow_add, mul_add]
        have : (0 : ℝ) ≤ 2 ^ μ * 2 ^ ν * (2 ^ μ₂)⁻¹ := by positivity
        have e : (2 : ℝ) ^ μ * 2 ^ ν * (2 ^ ν)⁻¹ = 2 ^ μ := by field_simp
        linarith
    have hJ0 : (0 : ℝ) ≤ ((2 ^ (ν - μ₂) : ℕ) : ℝ) := by positivity
    have hblock : (Int.gcd (h₀ + h₁) ((2 ^ μ₂ : ℕ) : ℤ) : ℝ) * 2 ^ μ +
        2 ^ μ₂ * (1 + μ₂ * Real.log 2) ≤ 2 * μ₂ * H * 2 ^ μ := by
      have hp : (0 : ℝ) < 2 ^ μ := by positivity
      have hH0 : (0 : ℝ) ≤ H := by positivity
      have a1 := mul_le_mul_of_nonneg_right hg hp.le
      have a2 := mul_le_mul hE5 hlog (by positivity) (by positivity)
      have a3 : (H : ℝ) * 2 ^ μ * (2 + μ₂) ≤ H * 2 ^ μ * (2 * μ₂) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      nlinarith
    calc _ ≤ ((2 ^ (ν - μ₂) : ℕ) : ℝ) * (2 * μ₂ * H * 2 ^ μ) :=
          mul_le_mul_of_nonneg_left hblock hJ0
      _ = 2 * μ₂ * H * (((2 ^ (ν - μ₂) : ℕ) : ℝ) * 2 ^ μ) := by ring
      _ ≤ _ := by rw [hZc]; gcongr
  -- the bound for each `(h₀, h₁)`-term
  have hterm : ∀ h₀ ∈ Icc (-(H : ℤ)) H, ∀ h₁ ∈ Icc (-(H : ℤ)) H,
      ‖if h₀ + h₁ = 0 then 0 else Term f μ₀ μ₁ μ₂ a (Ico m₀ (m₀ + Mc)) (Ico n₀ (n₀ + Nc)) r s h₀ h₁‖ ≤
        ‖a h₀‖ * ‖a h₁‖ * Zc := by
    intro h₀ hh₀ h₁ hh₁
    split_ifs with hne
    · rw [norm_zero]; have : 0 ≤ Zc := by rw [hZc]; positivity
      positivity
    have hZ' := hZ h₀ hh₀ h₁ hh₁ hne
    unfold Term
    rw [norm_mul, norm_mul]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine (norm_sum_le _ _).trans ?_
    have hk : ∀ k ∈ range (2 ^ (μ₂ - μ₀)), ‖∑ h₃ ∈ range (2 ^ (μ₂ - μ₀)), Xg f μ₀ μ₁ μ₂ r s h₀ h₁ k h₃ *
        Tm μ₀ μ₁ μ₂ (Ico m₀ (m₀ + Mc)) (Ico n₀ (n₀ + Nc)) r s h₀ h₁ k h₃‖ ≤
        ‖gh f μ₀ μ₁ μ₂ ((k : ℝ) + h₀)‖ * ‖gh f μ₀ μ₁ μ₂ k‖ * Zc := by
      intro k _
      refine (norm_sum_le _ _).trans ?_
      have h3 : ∀ h₃ ∈ range (2 ^ (μ₂ - μ₀)), ‖Xg f μ₀ μ₁ μ₂ r s h₀ h₁ k h₃ *
          Tm μ₀ μ₁ μ₂ (Ico m₀ (m₀ + Mc)) (Ico n₀ (n₀ + Nc)) r s h₀ h₁ k h₃‖ ≤
          ‖gh f μ₀ μ₁ μ₂ ((k : ℝ) + h₀)‖ * ‖gh f μ₀ μ₁ μ₂ k‖ *
            (‖gh f μ₀ μ₁ μ₂ ((h₃ : ℝ) + ((-h₁ : ℤ) : ℝ))‖ * ‖gh f μ₀ μ₁ μ₂ h₃‖) * Zc := by
        intro h₃ _
        rw [norm_mul]
        have hX : ‖Xg f μ₀ μ₁ μ₂ r s h₀ h₁ k h₃‖ = ‖gh f μ₀ μ₁ μ₂ ((k : ℝ) + h₀)‖ *
            ‖gh f μ₀ μ₁ μ₂ k‖ * (‖gh f μ₀ μ₁ μ₂ ((h₃ : ℝ) + ((-h₁ : ℤ) : ℝ))‖ *
              ‖gh f μ₀ μ₁ μ₂ h₃‖) := by
          unfold Xg
          simp only [norm_mul, RCLike.norm_conj, norm_ee, mul_one]
          rw [add_comm (h₀ : ℝ), Int.cast_neg, ← sub_eq_add_neg]; ring
        rw [hX]
        exact mul_le_mul_of_nonneg_left ((Tm_le r s h₀ h₁ k h₃ m₀ n₀ hMc).trans hZ')
          (by positivity)
      refine (sum_le_sum h3).trans ?_
      rw [← sum_mul, ← mul_sum]
      have hy := sum_gh_prod_le (μ₀ := μ₀) (μ₁ := μ₁) (μ₂ := μ₂) hf ((-h₁ : ℤ) : ℝ)
      have hZ0 : 0 ≤ Zc := by rw [hZc]; positivity
      have hx0 : 0 ≤ ‖gh f μ₀ μ₁ μ₂ ((k : ℝ) + h₀)‖ * ‖gh f μ₀ μ₁ μ₂ k‖ := by positivity
      calc _ ≤ ‖gh f μ₀ μ₁ μ₂ ((k : ℝ) + h₀)‖ * ‖gh f μ₀ μ₁ μ₂ k‖ * 1 * Zc := by gcongr
        _ = _ := by ring
    refine (sum_le_sum hk).trans ?_
    rw [← sum_mul]
    have hx := sum_gh_prod_le (μ₀ := μ₀) (μ₁ := μ₁) (μ₂ := μ₂) hf (h₀ : ℝ)
    have hZ0 : 0 ≤ Zc := by rw [hZc]; positivity
    calc _ ≤ 1 * Zc := by gcongr
      _ = Zc := one_mul _
  -- collecting
  have hS0 : 0 ≤ ∑ h ∈ Icc (-(H : ℤ)) H, ‖a h‖ := sum_nonneg (fun _ _ => norm_nonneg _)
  have hαH : ((2 : ℝ) ^ (μ₂ - μ₀))⁻¹ * H = 2 ^ (2 * ρ) := by
    rw [hHR]; field_simp
  rw [hαH] at hsum
  have hcoef := coef_sum_sq hρ hS0 hsum
  have hZ0 : 0 ≤ Zc := by rw [hZc]; positivity
  have hfirst : ‖S4o f μ₀ μ₁ μ₂ a H (Ico m₀ (m₀ + Mc)) (Ico n₀ (n₀ + Nc)) r s‖ ≤
      ((2 : ℝ) ^ (μ₂ - μ₀)) ^ 2 * ((∑ h ∈ Icc (-(H : ℤ)) H, ‖a h‖) ^ 2 * Zc) := by
    unfold S4o
    rw [norm_mul, norm_pow, Complex.norm_pow, Complex.norm_ofNat]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine (norm_sum_le _ _).trans ?_
    refine (sum_le_sum (fun h₀ hh₀ => (norm_sum_le _ _).trans
      (sum_le_sum (fun h₁ hh₁ => hterm h₀ hh₀ h₁ hh₁)))).trans (le_of_eq ?_)
    rw [sq, sum_mul_sum, sum_mul]
    refine sum_congr rfl (fun _ _ => ?_); rw [sum_mul]
  have hpow : ((2 : ℝ) ^ (μ₂ - μ₀)) ^ 2 * (2 * μ₂ * H * (2 ^ (μ + ν))) =
      2 * μ₂ * 2 ^ (μ + ν + 3 * (μ₂ - μ₀) + 2 * ρ) := by
    rw [hHR]; simp only [← pow_mul, ← pow_add]; ring_nf
  have hpos : (0 : ℝ) ≤ (((2 : ℝ) ^ μ₂)⁻¹ + ((2 : ℝ) ^ ν)⁻¹) := by positivity
  refine ⟨hfirst.trans ?_, ?_⟩
  · calc _ ≤ ((2 : ℝ) ^ (μ₂ - μ₀)) ^ 2 * (24 * (ρ : ℝ) ^ 2 * Zc) := by gcongr
      _ = 24 * (ρ : ℝ) ^ 2 * (((2 : ℝ) ^ (μ₂ - μ₀)) ^ 2 * (2 * μ₂ * H * (2 ^ (μ + ν)))) *
          (((2 : ℝ) ^ μ₂)⁻¹ + ((2 : ℝ) ^ ν)⁻¹) := by rw [hZc]; ring
      _ = _ := by rw [hpow]; ring
  · have h30 : (30 * ρ : ℝ) ≤ ((μ + ν : ℕ) : ℝ) := by
      have : 30 * ρ ≤ μ + ν := by omega
      exact_mod_cast this
    have hμ₂le : (μ₂ : ℝ) ≤ ((μ + ν : ℕ) : ℝ) := by
      have : μ₂ ≤ μ + ν := by omega
      exact_mod_cast this
    have hρ0 : (0 : ℝ) ≤ ρ := Nat.cast_nonneg ρ
    have hk : 48 * (ρ : ℝ) ^ 2 * μ₂ ≤ ((μ + ν : ℕ) : ℝ) ^ 3 := by
      have hsq : (30 * ρ : ℝ) ^ 2 ≤ ((μ + ν : ℕ) : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h30 2
      have hμ₂0 : (0 : ℝ) ≤ μ₂ := Nat.cast_nonneg _
      have hMN : (0 : ℝ) ≤ ((μ + ν : ℕ) : ℝ) := Nat.cast_nonneg _
      nlinarith [mul_le_mul hsq hμ₂le hμ₂0 (by positivity)]
    have hP0 : (0 : ℝ) ≤ 2 ^ (μ + ν + 3 * (μ₂ - μ₀) + 2 * ρ) := by positivity
    calc _ = 48 * (ρ : ℝ) ^ 2 * μ₂ * (2 ^ (μ + ν + 3 * (μ₂ - μ₀) + 2 * ρ) *
          (((2 : ℝ) ^ μ₂)⁻¹ + ((2 : ℝ) ^ ν)⁻¹)) := by ring
      _ ≤ ((μ + ν : ℕ) : ℝ) ^ 3 * (2 ^ (μ + ν + 3 * (μ₂ - μ₀) + 2 * ρ) *
          (((2 : ℝ) ^ μ₂)⁻¹ + ((2 : ℝ) ^ ν)⁻¹)) := by gcongr
      _ = _ := by ring

end OffDiag

/-! ## W38: the conclusion of Part P4b, in the form the assembly (86*)–(90*) consumes -/

section Conclusion

variable {f : ℕ → ℂ} {μ ν μ₀ μ₁ μ₂ : ℕ} {a : ℤ → ℂ} {H : ℕ}

/-- **Part P4b, conclusion** ((72) with (84) and (85); W0b §7). Under the standing parameters
(S) of W0b §4.1 — here: `ρ ≥ 2`, `15ρ ≤ μ ≤ 15ρ + 14` (i.e. `ρ = ⌊μ/15⌋`), `μ ≤ ν`, any
`0 ≤ ρ' ≤ ρ` (the note takes `ρ' = max(0, ⌊γ(2ρ)/10⌋)`), `μ₂ = μ + 2ρ`, `μ₁ = μ - 2ρ`,
`μ₀ = μ₁ - 2ρ'`, `P = 2^{μ₂-μ₀}`, `H = P·2^{2ρ}`, `R = 2^ρ`, `S = 2^{2ρ}` — for `f ∈ 𝓕(C, γ)`
(`C ≥ 1`, `γ` non-decreasing), Vaaler coefficients `a_h` with `|a_h| ≤ α = 1/P`,
`|a_h| ≤ 1/(π|h|)` (`h ≠ 0`) and `Σ_{|h|≤H}|a_h| ≤ 4 + (2/π) log⁺(αH)` (the clauses of
`UstarLemma9.VaalerStrong` that P4b uses, see `vaaler_coeffs`), `m`-ranges `I₂(M,s)` of at most
`2^μ` consecutive integers and an `n`-range of at most `2^ν`:
`(1/RS) Σ_{1≤r<R} Σ_{1≤s<S} |S₄(r,s)| ≤ K₈₄ C ρ³ 2^{μ+ν+(3/2)(μ₁-μ₀)-γ(2ρ)/2}
 + (μ+ν)³ 2^{μ+ν+3(μ₂-μ₀)+2ρ}(2^{-μ₂} + 2^{-ν})`, `K₈₄ = 3480`.
Lemma 11* is proved in `UstarLemma11` (not a hypothesis); (77) is replaced by `ρ ≥ 2`
(W0b Remark 4.6; the assembly uses `μ ≥ 690`). Fully covered. -/
theorem P4b_main {C : ℝ} (hC : 1 ≤ C) {γ : ℝ → ℝ} (hmono : Monotone γ) (hf : ∀ n, ‖f n‖ = 1)
    (hcarry : CarryConst C f) (hF : InF γ 10 f)
    (ha : ∀ h, ‖a h‖ ≤ ((2 : ℝ) ^ (μ₂ - μ₀))⁻¹)
    (hb : ∀ h : ℤ, h ≠ 0 → ‖a h‖ ≤ 1 / (π * |(h : ℝ)|))
    (hsum : ∑ h ∈ Icc (-(H : ℤ)) H, ‖a h‖ ≤
      4 + 2 / π * max 0 (Real.log (((2 : ℝ) ^ (μ₂ - μ₀))⁻¹ * H)))
    {ρ ρ' : ℕ} (hρ : 2 ≤ ρ) (hρ' : ρ' ≤ ρ)
    (hμ₂ : μ₂ = μ + 2 * ρ) (hμ₁ : μ₁ + 2 * ρ = μ) (hμ₀ : μ₀ + 2 * ρ' = μ₁)
    (hS2 : μ ≤ 15 * ρ + 14) (hμρ : 15 * ρ ≤ μ) (hμν : μ ≤ ν)
    (hH : H = 2 ^ (μ₂ - μ₀) * 2 ^ (2 * ρ)) (m₀ : ℕ → ℤ) (Mc : ℕ → ℕ) (hMc : ∀ s, Mc s ≤ 2 ^ μ)
    (n₀ : ℤ) {Nc : ℕ} (hNc : Nc ≤ 2 ^ ν) :
    ((2 : ℝ) ^ ρ * 2 ^ (2 * ρ))⁻¹ * ∑ r ∈ Ico 1 (2 ^ ρ), ∑ s ∈ Ico 1 (2 ^ (2 * ρ)),
        ‖S4 f μ₀ μ₁ μ₂ a H (Ico (m₀ s) (m₀ s + Mc s)) (Ico n₀ (n₀ + Nc)) r s‖ ≤
      (K84 : ℝ) * C * (ρ : ℝ) ^ 3 *
          (2 : ℝ) ^ ((μ : ℝ) + ν + 3 / 2 * ((μ₁ : ℝ) - μ₀) - γ (2 * ρ) / 2) +
        ((μ + ν : ℕ) : ℝ) ^ 3 * 2 ^ (μ + ν + 3 * (μ₂ - μ₀) + 2 * ρ) *
          (((2 : ℝ) ^ μ₂)⁻¹ + ((2 : ℝ) ^ ν)⁻¹) := by
  have h02 : μ₀ ≤ μ₂ := by omega
  have h12 : μ₁ ≤ μ₂ := by omega
  set B85 : ℝ := ((μ + ν : ℕ) : ℝ) ^ 3 * 2 ^ (μ + ν + 3 * (μ₂ - μ₀) + 2 * ρ) *
    (((2 : ℝ) ^ μ₂)⁻¹ + ((2 : ℝ) ^ ν)⁻¹) with hB85
  have hd := bound84 hC hmono hf hcarry hF ha hb hρ hρ' hμ₂ hμ₁ hμ₀ hS2 hμρ hμν hH m₀ Mc hMc n₀ hNc
  have hsplit : ∀ r ∈ Ico 1 (2 ^ ρ), ∀ s ∈ Ico 1 (2 ^ (2 * ρ)),
      ‖S4 f μ₀ μ₁ μ₂ a H (Ico (m₀ s) (m₀ s + Mc s)) (Ico n₀ (n₀ + Nc)) r s‖ ≤
        ‖S4d f μ₀ μ₁ μ₂ a H (Ico (m₀ s) (m₀ s + Mc s)) (Ico n₀ (n₀ + Nc)) r s‖ + B85 := by
    intro r _ s _
    rw [split72 h02 h12]
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    obtain ⟨h1, h2⟩ := bound85 hf hsum (by omega : 1 ≤ ρ) hρ' hμ₂ hμ₁ hμ₀ hμρ hμν hH (m₀ s) n₀
      (hMc s) hNc r s
    exact h1.trans h2
  have hsum2 := sum_le_sum (fun r hr => sum_le_sum (fun s hs => hsplit r hr s hs))
  simp only [sum_add_distrib, sum_const, Nat.card_Ico, nsmul_eq_mul] at hsum2
  have hB0 : 0 ≤ B85 := by rw [hB85]; positivity
  have hR : (((2 ^ ρ - 1 : ℕ)) : ℝ) ≤ 2 ^ ρ := by
    have : 2 ^ ρ - 1 ≤ 2 ^ ρ := Nat.sub_le _ _
    exact_mod_cast this
  have hS : (((2 ^ (2 * ρ) - 1 : ℕ)) : ℝ) ≤ 2 ^ (2 * ρ) := by
    have : 2 ^ (2 * ρ) - 1 ≤ 2 ^ (2 * ρ) := Nat.sub_le _ _
    exact_mod_cast this
  have hRS : (((2 ^ ρ - 1 : ℕ)) : ℝ) * ((((2 ^ (2 * ρ) - 1 : ℕ)) : ℝ) * B85) ≤
      (2 ^ ρ * 2 ^ (2 * ρ)) * B85 := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul hR hS (by positivity) (by positivity)) hB0
  have hpos : (0 : ℝ) < 2 ^ ρ * 2 ^ (2 * ρ) := by positivity
  calc ((2 : ℝ) ^ ρ * 2 ^ (2 * ρ))⁻¹ * ∑ r ∈ Ico 1 (2 ^ ρ), ∑ s ∈ Ico 1 (2 ^ (2 * ρ)),
        ‖S4 f μ₀ μ₁ μ₂ a H (Ico (m₀ s) (m₀ s + Mc s)) (Ico n₀ (n₀ + Nc)) r s‖
      ≤ ((2 : ℝ) ^ ρ * 2 ^ (2 * ρ))⁻¹ * (∑ r ∈ Ico 1 (2 ^ ρ), ∑ s ∈ Ico 1 (2 ^ (2 * ρ)),
          ‖S4d f μ₀ μ₁ μ₂ a H (Ico (m₀ s) (m₀ s + Mc s)) (Ico n₀ (n₀ + Nc)) r s‖ +
          (2 ^ ρ * 2 ^ (2 * ρ)) * B85) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        refine hsum2.trans ?_
        have := hRS
        linarith
    _ = ((2 : ℝ) ^ ρ * 2 ^ (2 * ρ))⁻¹ * ∑ r ∈ Ico 1 (2 ^ ρ), ∑ s ∈ Ico 1 (2 ^ (2 * ρ)),
          ‖S4d f μ₀ μ₁ μ₂ a H (Ico (m₀ s) (m₀ s + Mc s)) (Ico n₀ (n₀ + Nc)) r s‖ + B85 := by
        field_simp
    _ ≤ _ := by linarith

/-- **The output of P4b to P4c** (W0b §7, the terms `U₃`, `U₄` of (86*)): multiplying by
`40·2^{3μ+3ν}`, the last term of Proposition 2.A* (`propA`) is at most `40(T₁ + T₂)`,
`T₁ = K₈₄ C ρ³ 2^{4μ+4ν+(3/2)(μ₁-μ₀)-γ(2ρ)/2}`,
`T₂ = (μ+ν)³ 2^{4μ+4ν+3(μ₂-μ₀)+2ρ}(2^{-μ₂}+2^{-ν})`; and `ρ³ ≤ (μ+ν)³/27000`. -/
theorem P4b_output {C : ℝ} (hC : 1 ≤ C) {γ : ℝ → ℝ} (hmono : Monotone γ) (hf : ∀ n, ‖f n‖ = 1)
    (hcarry : CarryConst C f) (hF : InF γ 10 f)
    (ha : ∀ h, ‖a h‖ ≤ ((2 : ℝ) ^ (μ₂ - μ₀))⁻¹)
    (hb : ∀ h : ℤ, h ≠ 0 → ‖a h‖ ≤ 1 / (π * |(h : ℝ)|))
    (hsum : ∑ h ∈ Icc (-(H : ℤ)) H, ‖a h‖ ≤
      4 + 2 / π * max 0 (Real.log (((2 : ℝ) ^ (μ₂ - μ₀))⁻¹ * H)))
    {ρ ρ' : ℕ} (hρ : 2 ≤ ρ) (hρ' : ρ' ≤ ρ)
    (hμ₂ : μ₂ = μ + 2 * ρ) (hμ₁ : μ₁ + 2 * ρ = μ) (hμ₀ : μ₀ + 2 * ρ' = μ₁)
    (hS2 : μ ≤ 15 * ρ + 14) (hμρ : 15 * ρ ≤ μ) (hμν : μ ≤ ν)
    (hH : H = 2 ^ (μ₂ - μ₀) * 2 ^ (2 * ρ)) (m₀ : ℕ → ℤ) (Mc : ℕ → ℕ) (hMc : ∀ s, Mc s ≤ 2 ^ μ)
    (n₀ : ℤ) {Nc : ℕ} (hNc : Nc ≤ 2 ^ ν) :
    40 * 2 ^ (3 * μ + 3 * ν) / ((2 : ℝ) ^ ρ * 2 ^ (2 * ρ)) *
        ∑ r ∈ Ico 1 (2 ^ ρ), ∑ s ∈ Ico 1 (2 ^ (2 * ρ)),
          ‖S4 f μ₀ μ₁ μ₂ a H (Ico (m₀ s) (m₀ s + Mc s)) (Ico n₀ (n₀ + Nc)) r s‖ ≤
      40 * ((K84 : ℝ) * C * (ρ : ℝ) ^ 3 *
          (2 : ℝ) ^ (4 * (μ : ℝ) + 4 * ν + 3 / 2 * ((μ₁ : ℝ) - μ₀) - γ (2 * ρ) / 2) +
        ((μ + ν : ℕ) : ℝ) ^ 3 * 2 ^ (4 * μ + 4 * ν + 3 * (μ₂ - μ₀) + 2 * ρ) *
          (((2 : ℝ) ^ μ₂)⁻¹ + ((2 : ℝ) ^ ν)⁻¹)) ∧
      (ρ : ℝ) ^ 3 ≤ ((μ + ν : ℕ) : ℝ) ^ 3 / 27000 := by
  have hm := P4b_main hC hmono hf hcarry hF ha hb hsum hρ hρ' hμ₂ hμ₁ hμ₀ hS2 hμρ hμν hH m₀ Mc hMc
    n₀ hNc
  refine ⟨?_, ?_⟩
  · have hK : (0 : ℝ) < 40 * 2 ^ (3 * μ + 3 * ν) := by positivity
    have e1 : (2 : ℝ) ^ (4 * (μ : ℝ) + 4 * ν + 3 / 2 * ((μ₁ : ℝ) - μ₀) - γ (2 * ρ) / 2) =
        2 ^ (3 * μ + 3 * ν) * (2 : ℝ) ^ ((μ : ℝ) + ν + 3 / 2 * ((μ₁ : ℝ) - μ₀) - γ (2 * ρ) / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num)]; congr 1; push_cast; ring
    have e2 : (2 : ℝ) ^ (4 * μ + 4 * ν + 3 * (μ₂ - μ₀) + 2 * ρ) =
        2 ^ (3 * μ + 3 * ν) * 2 ^ (μ + ν + 3 * (μ₂ - μ₀) + 2 * ρ) := by
      rw [← pow_add]; congr 1; ring
    rw [e1, e2]
    calc 40 * 2 ^ (3 * μ + 3 * ν) / ((2 : ℝ) ^ ρ * 2 ^ (2 * ρ)) *
          ∑ r ∈ Ico 1 (2 ^ ρ), ∑ s ∈ Ico 1 (2 ^ (2 * ρ)),
            ‖S4 f μ₀ μ₁ μ₂ a H (Ico (m₀ s) (m₀ s + Mc s)) (Ico n₀ (n₀ + Nc)) r s‖
        = 40 * 2 ^ (3 * μ + 3 * ν) * (((2 : ℝ) ^ ρ * 2 ^ (2 * ρ))⁻¹ *
          ∑ r ∈ Ico 1 (2 ^ ρ), ∑ s ∈ Ico 1 (2 ^ (2 * ρ)),
            ‖S4 f μ₀ μ₁ μ₂ a H (Ico (m₀ s) (m₀ s + Mc s)) (Ico n₀ (n₀ + Nc)) r s‖) := by ring
      _ ≤ 40 * 2 ^ (3 * μ + 3 * ν) * ((K84 : ℝ) * C * (ρ : ℝ) ^ 3 *
          (2 : ℝ) ^ ((μ : ℝ) + ν + 3 / 2 * ((μ₁ : ℝ) - μ₀) - γ (2 * ρ) / 2) +
          ((μ + ν : ℕ) : ℝ) ^ 3 * 2 ^ (μ + ν + 3 * (μ₂ - μ₀) + 2 * ρ) *
          (((2 : ℝ) ^ μ₂)⁻¹ + ((2 : ℝ) ^ ν)⁻¹)) := mul_le_mul_of_nonneg_left hm hK.le
      _ = _ := by ring
  · have h30 : (30 * ρ : ℝ) ≤ ((μ + ν : ℕ) : ℝ) := by
      have : 30 * ρ ≤ μ + ν := by omega
      exact_mod_cast this
    have := pow_le_pow_left₀ (by positivity) h30 3
    rw [le_div_iff₀ (by norm_num)]
    nlinarith

/-- The clauses of `UstarLemma9.VaalerStrong` used by Part P4b: for `α = 2^{-D}` (`D ≥ 1`) and
`H ≥ 1` there are coefficients with `|a_h| ≤ α`, `|a_h| ≤ 1/(π|h|)` (`h ≠ 0`) and
`Σ_{|h|≤H}|a_h| ≤ 4 + (2/π) log⁺(αH)`, with `|χ_α - A| ≤ B` as in (V2). -/
theorem vaaler_coeffs (hV : UstarLemma9.VaalerStrong) (D Hc : ℕ) (hD : 1 ≤ D) (hH : 1 ≤ Hc) :
    ∃ a : ℤ → ℂ, (∀ h, ‖a h‖ ≤ ((2 : ℝ) ^ D)⁻¹) ∧
      (∀ h : ℤ, h ≠ 0 → ‖a h‖ ≤ 1 / (π * |(h : ℝ)|)) ∧
      ∑ h ∈ Icc (-(Hc : ℤ)) Hc, ‖a h‖ ≤ 4 + 2 / π * max 0 (Real.log (((2 : ℝ) ^ D)⁻¹ * Hc)) := by
  have hα0 : (0 : ℝ) ≤ ((2 : ℝ) ^ D)⁻¹ := by positivity
  have hα1 : ((2 : ℝ) ^ D)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by norm_num) (by omega))
  obtain ⟨a, b, h0, -, h3, -, -, -, -, -, -, -, hs⟩ := hV _ hα0 hα1 Hc hH
  refine ⟨a, fun h => ?_, fun h hh => (h3 h hh).trans (min_le_right _ _), hs⟩
  by_cases hh : h = 0
  · subst hh; rw [h0, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hα0]
  · exact (h3 h hh).trans (min_le_left _ _)

end Conclusion

#print axioms expansion71
#print axioms split72
#print axioms gZ_inv
#print axioms U0_eq
#print axioms U1_eq
#print axioms diag_bound
#print axioms msum_le
#print axioms amgm_conv
#print axioms VS_sum
#print axioms A_rho_le
#print axioms S8_split
#print axioms S8p_le
#print axioms S8p_le80
#print axioms S8pp_le
#print axioms S8ppp_le
#print axioms S7_cube_blocks
#print axioms const83_lt
#print axioms cube_sum
#print axioms avg_S8
#print axioms bound84
#print axioms K84_eq
#print axioms nsum_le
#print axioms bound85
#print axioms coef_sum_sq
#print axioms P4b_main
#print axioms P4b_output
#print axioms vaaler_coeffs
#print axioms S7_neg
#print axioms S7_sum_range

/-! ## Bridge to Part P4a (`UstarTypeIIa`): its `S₄` and its Vaaler pair -/

section Bridge

open UstarTypeIIa in
/-- Corollary 2.6(c) of W0b in the case P4b uses (`α = 1/P`, `H = P·2^{2ρ}`), from the (V1)
clauses `|a_h| ≤ α` and `|a_h| ≤ 1/(π|h|)` alone: `Σ_{|h|≤H}|a_h| ≤ 4 + (2/π) log⁺(αH)`.
(In fact `≤ α + 2 + (2/π) log(αH)`.) -/
theorem coef_sum_of_bounds {a : ℤ → ℂ} {D ρ : ℕ} (ha : ∀ h, ‖a h‖ ≤ ((2 : ℝ) ^ D)⁻¹)
    (hb : ∀ h : ℤ, h ≠ 0 → ‖a h‖ ≤ 1 / (π * |(h : ℝ)|)) :
    ∑ h ∈ Icc (-((2 ^ D * 2 ^ (2 * ρ) : ℕ) : ℤ)) ((2 ^ D * 2 ^ (2 * ρ) : ℕ) : ℤ), ‖a h‖ ≤
      4 + 2 / π * max 0 (Real.log (((2 : ℝ) ^ D)⁻¹ * ((2 ^ D * 2 ^ (2 * ρ) : ℕ) : ℝ))) := by
  set P := 2 ^ D with hP
  set H := 2 ^ D * 2 ^ (2 * ρ) with hH
  have hP1 : 1 ≤ P := Nat.one_le_two_pow
  have hPH : P ≤ H := Nat.le_mul_of_pos_right _ (by positivity)
  have hPR : (0 : ℝ) < P := by exact_mod_cast hP1
  have hPinv : ((2 : ℝ) ^ D)⁻¹ = (P : ℝ)⁻¹ := by rw [hP]; push_cast; rfl
  have hpi := Real.pi_pos
  rw [UstarLemma9.sum_Icc_symm, show Icc 1 H = Ioc 0 H by ext x; simp; omega,
    ← sum_Ioc_consecutive _ (Nat.zero_le P) hPH]
  have h1 : ∀ k ∈ Ioc 0 P, ‖a (k : ℤ)‖ + ‖a (-(k : ℤ))‖ ≤ 2 * (P : ℝ)⁻¹ := by
    intro k _; rw [← hPinv]; linarith [ha (k : ℤ), ha (-(k : ℤ))]
  have h2 : ∀ k ∈ Ioc P H, ‖a (k : ℤ)‖ + ‖a (-(k : ℤ))‖ ≤ 2 / π * (1 / (k : ℝ)) := by
    intro k hk
    rw [mem_Ioc] at hk
    have hk0 : (k : ℤ) ≠ 0 := by omega
    have e1 := hb (k : ℤ) hk0
    have e2 := hb (-(k : ℤ)) (by omega)
    rw [abs_natCast_intCast] at e1
    rw [show (((-(k : ℤ) : ℤ)) : ℝ) = -((k : ℤ) : ℝ) by push_cast; ring, abs_neg,
      abs_natCast_intCast] at e2
    have : 1 / (π * k) = 1 / π * (1 / (k : ℝ)) := by rw [one_div_mul_one_div]
    rw [this] at e1 e2
    have e4 : 2 / π * (1 / (k : ℝ)) = 2 * (1 / π * (1 / k)) := by ring
    linarith
  have s1 := sum_le_sum h1
  have s2 := sum_le_sum h2
  rw [sum_const, Nat.card_Ioc, nsmul_eq_mul, Nat.sub_zero] at s1
  rw [← mul_sum] at s2
  have hharm := harmonic_Ioc_le_log hP1 hPH
  have hHpos : (0 : ℝ) < H := by exact_mod_cast (hP1.trans hPH)
  have hlog : Real.log ((P : ℝ)⁻¹ * (H : ℝ)) = Real.log H - Real.log P := by
    rw [Real.log_mul (inv_ne_zero hPR.ne') hHpos.ne', Real.log_inv]; ring
  have h0 : ‖a 0‖ ≤ 1 := (ha 0).trans (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num)))
  have e3 : (P : ℝ) * (2 * (P : ℝ)⁻¹) = 2 := by field_simp
  rw [hPinv, hlog]
  have hmax : Real.log H - Real.log P ≤ max 0 (Real.log H - Real.log P) := le_max_right _ _
  have h2pi : 0 ≤ 2 / π := by positivity
  have := mul_le_mul_of_nonneg_left hharm h2pi
  have := mul_le_mul_of_nonneg_left hmax h2pi
  linarith

open UstarTypeIIa in
/-- `I₂(M,s)` of P4a (`IM`) is the run `⌊M/2⌋ < m ≤ ⌊M⌋ - 2^{μ₁}s` of consecutive naturals. -/
theorem IM_eq_Ico {M : ℝ} (μ₁ s : ℕ) :
    IM M μ₁ s = Ico (⌊M / 2⌋₊ + 1) (⌊M / 2⌋₊ + 1 + (IM M μ₁ s).card) := by
  have e : IM M μ₁ s = Ioc ⌊M / 2⌋₊ (⌊M⌋₊ - 2 ^ μ₁ * s) := by
    unfold IM dyad; ext x; simp only [mem_filter, mem_Ioc]; omega
  rw [e, Nat.card_Ioc]; ext x; simp only [mem_Ioc, mem_Ico]; omega

open UstarTypeIIa in
/-- **Bridge**: P4a's `S₄` (`UstarTypeIIa.S4`, over `m ∈ I₂(M,s) ⊆ ℕ`, `n ∈ dyad N`, with
`Avl`, `gg`, `Gt`) is this file's `S4` over the integer runs `[lo M, lo M + #I₂(M,s))` and
`DZ N`, for the same coefficient family. -/
theorem S4_IIa_eq {f : ℕ → ℂ} {μ₀ μ₁ μ₂ : ℕ} {M N : ℝ} (hN : 0 ≤ N) (a : ℤ → ℂ) (H r s : ℕ) :
    UstarTypeIIa.S4 f μ₀ μ₁ μ₂ M N a H r s =
      S4 f μ₀ μ₁ μ₂ a H (Ico (lo M) (lo M + (IM M μ₁ s).card)) (DZ N) r s := by
  unfold UstarTypeIIa.S4 S4
  conv_lhs => rw [IM_eq_Ico μ₁ s]
  rw [sum_Ico_eq_sum_range, show ⌊M / 2⌋₊ + 1 + (IM M μ₁ s).card - (⌊M / 2⌋₊ + 1) =
    (IM M μ₁ s).card by omega, sum_Ico_int_eq_range]
  refine sum_congr rfl (fun i _ => ?_)
  rw [sum_dyad_eq_DZ hN]
  refine sum_congr rfl (fun n hn => ?_)
  have hn0 := mem_DZ_nonneg hn
  have hm : (((⌊M / 2⌋₊ + 1 + i : ℕ)) : ℤ) = lo M + i := by unfold lo; push_cast; ring
  rw [← hm]
  obtain ⟨n', rfl⟩ : ∃ n' : ℕ, n = n' := ⟨n.toNat, (Int.toNat_of_nonneg hn0).symm⟩
  rw [Int.toNat_natCast]
  set m' := ⌊M / 2⌋₊ + 1 + i
  refine sum_congr rfl (fun u₀ _ => sum_congr rfl (fun u₁ _ => ?_))
  have hA : ∀ x, Avl a H x = Apoly a H x := fun _ => rfl
  have hg : ∀ k, gg f μ₀ μ₁ μ₂ k = gZ f μ₀ μ₁ μ₂ k := fun k => by unfold gg gZ; rw [mul_comm]
  have x0 : (((m' * n' : ℕ) : ℝ)) / 2 ^ μ₂ - (u₀ : ℝ) * ((2 : ℝ) ^ (μ₂ - μ₀))⁻¹ =
      ((m' : ℤ) : ℝ) * ((n' : ℤ) : ℝ) / 2 ^ μ₂ - (u₀ : ℝ) / 2 ^ (μ₂ - μ₀) := by push_cast; ring
  have x1 : (((m' * n' + m' * r : ℕ) : ℝ)) / 2 ^ μ₂ - (u₁ : ℝ) * ((2 : ℝ) ^ (μ₂ - μ₀))⁻¹ =
      (((m' : ℤ) : ℝ) * ((n' : ℤ) : ℝ) + ((m' : ℤ) : ℝ) * r) / 2 ^ μ₂ -
        (u₁ : ℝ) / 2 ^ (μ₂ - μ₀) := by push_cast; ring
  rw [x0, x1, hA, hA]
  unfold Gt
  simp only [hg]
  push_cast
  rfl

open UstarTypeIIa in
/-- **Part P4b for P4a's `S₄`** (the form the assembly W42–W43 consumes with `propA`): the
conclusion `P4b_main` for `UstarTypeIIa.S4` with real `0 ≤ M < 2^μ`, `0 ≤ N < 2^ν`, and the
coefficient family `a` of a Vaaler pair `UstarTypeIIa.VPair α H a b` taken as a parameter, using
only the clauses that `UstarTypeIIa.exists_VPair` supplies with it: `a₀ = α` and
`|a_h| ≤ min(α, 1/(π|h|))` for `h ≠ 0` (Corollary 2.6(c) is derived, `coef_sum_of_bounds`).
Here `α = 2^{-(μ₂-μ₀)}`, `H = 2^{μ₂-μ₀}·2^{2ρ}` (`= 2^{μ₂-μ₀+2ρ}`). -/
theorem P4b_main_IIa {f : ℕ → ℂ} {μ ν μ₀ μ₁ μ₂ : ℕ} {a : ℤ → ℂ} {C : ℝ} (hC : 1 ≤ C)
    {γ : ℝ → ℝ} (hmono : Monotone γ) (hf : ∀ n, ‖f n‖ = 1) (hcarry : CarryConst C f)
    (hF : InF γ 10 f) (ha0 : a 0 = (((2 : ℝ) ^ (μ₂ - μ₀))⁻¹ : ℝ))
    (ha : ∀ h : ℤ, h ≠ 0 → ‖a h‖ ≤ min ((2 : ℝ) ^ (μ₂ - μ₀))⁻¹ (1 / (π * |(h : ℝ)|)))
    {ρ ρ' : ℕ} (hρ : 2 ≤ ρ) (hρ' : ρ' ≤ ρ)
    (hμ₂ : μ₂ = μ + 2 * ρ) (hμ₁ : μ₁ + 2 * ρ = μ) (hμ₀ : μ₀ + 2 * ρ' = μ₁)
    (hS2 : μ ≤ 15 * ρ + 14) (hμρ : 15 * ρ ≤ μ) (hμν : μ ≤ ν)
    {M N : ℝ} (hM0 : 0 ≤ M) (hM : M < 2 ^ μ) (hN0 : 0 ≤ N) (hN : N < 2 ^ ν) :
    ((2 : ℝ) ^ ρ * 2 ^ (2 * ρ))⁻¹ * ∑ r ∈ Ico 1 (2 ^ ρ), ∑ s ∈ Ico 1 (2 ^ (2 * ρ)),
        ‖UstarTypeIIa.S4 f μ₀ μ₁ μ₂ M N a (2 ^ (μ₂ - μ₀) * 2 ^ (2 * ρ)) r s‖ ≤
      (K84 : ℝ) * C * (ρ : ℝ) ^ 3 *
          (2 : ℝ) ^ ((μ : ℝ) + ν + 3 / 2 * ((μ₁ : ℝ) - μ₀) - γ (2 * ρ) / 2) +
        ((μ + ν : ℕ) : ℝ) ^ 3 * 2 ^ (μ + ν + 3 * (μ₂ - μ₀) + 2 * ρ) *
          (((2 : ℝ) ^ μ₂)⁻¹ + ((2 : ℝ) ^ ν)⁻¹) := by
  have hα0 : (0 : ℝ) ≤ ((2 : ℝ) ^ (μ₂ - μ₀))⁻¹ := by positivity
  have ha' : ∀ h, ‖a h‖ ≤ ((2 : ℝ) ^ (μ₂ - μ₀))⁻¹ := by
    intro h
    by_cases hh : h = 0
    · subst hh; rw [ha0, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hα0]
    · exact (ha h hh).trans (min_le_left _ _)
  have hb : ∀ h : ℤ, h ≠ 0 → ‖a h‖ ≤ 1 / (π * |(h : ℝ)|) :=
    fun h hh => (ha h hh).trans (min_le_right _ _)
  have hsum := coef_sum_of_bounds (ρ := ρ) ha' hb
  have hcardM : ∀ s, (IM M μ₁ s).card ≤ 2 ^ μ := by
    intro s
    have h1 : (IM M μ₁ s).card ≤ (dyad M).card := card_le_card (filter_subset _ _)
    have h2 : (dyad M).card ≤ ⌊M⌋₊ := by rw [card_dyad_eq hM0]; omega
    have h3 : ⌊M⌋₊ < 2 ^ μ := by
      rw [Nat.floor_lt hM0]; exact_mod_cast hM
    omega
  have hcardN : (dyad N).card ≤ 2 ^ ν := by
    have h2 : (dyad N).card ≤ ⌊N⌋₊ := by rw [card_dyad_eq hN0]; omega
    have h3 : ⌊N⌋₊ < 2 ^ ν := by
      rw [Nat.floor_lt hN0]; exact_mod_cast hN
    omega
  have hmain := P4b_main hC hmono hf hcarry hF ha' hb hsum hρ hρ' hμ₂ hμ₁ hμ₀ hS2 hμρ hμν rfl
    (fun _ => lo M) (fun s => (IM M μ₁ s).card) hcardM (lo N) hcardN
  have e : ∀ r s, UstarTypeIIa.S4 f μ₀ μ₁ μ₂ M N a (2 ^ (μ₂ - μ₀) * 2 ^ (2 * ρ)) r s =
      S4 f μ₀ μ₁ μ₂ a (2 ^ (μ₂ - μ₀) * 2 ^ (2 * ρ)) (Ico (lo M) (lo M + (IM M μ₁ s).card))
        (Ico (lo N) (lo N + (dyad N).card)) r s := fun r s => S4_IIa_eq hN0 a _ r s
  simp only [e]
  exact hmain

end Bridge

#print axioms coef_sum_of_bounds
#print axioms IM_eq_Ico
#print axioms S4_IIa_eq
#print axioms P4b_main_IIa

end DigitSums.UstarTypeIIb
