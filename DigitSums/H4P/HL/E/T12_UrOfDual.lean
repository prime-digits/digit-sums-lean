import DigitSums.H4P.HL2a_UrDual

/-!
# T12 (Duet E seat): Paper 4 Theorem 1.3 — the Gowers bound from the dual-correlation bound

STATUS: **DRAFT** (written, not compiled: `/home/claude/gate/READY` did not exist).

Paper: `H4-final-v7.3.tex`, `thm:ur-uniform`, statement l.102–111, proof l.454–459 (first
paragraph of the joint proof of Theorem 1.3 and Corollary 1.4).

Target: `H4P.SpecHL.ur_uniform` (`H4P/SpecHL.lean`, statements only). Its conclusion has two
clauses for the same `C`: (i) `‖F‖_{U^r(ℤ/Mℤ)}^{2^r} ≤ C (N/M)^{r+1} N^{-c}`;
(ii) `|∑_{n∈I} F(n) D(n)| ≤ C N^{1-c'}` for every `1`-bounded dual function `D` of order `r`.

The paper derives (i) from (ii) (l.459): rescale to `M₀ = 4N` (l.455–458), write the `U^r`
norm as a correlation with a dual function (l.459), and apply (ii) at `M = 4N`. This file
proves that derivation, so Theorem 1.3 reduces to clause (ii) alone (`DualCorr`, node T13b,
OPEN, the heavy part: Lemma `dual-insert` + the Heath-Brown assembly with a dual factor).

Uses (REPORTED proved, Duet A, `HL2a_*`, standard axioms):
* `HL2a.gowersPow_rescale_Fur` (node U2, l.455–458; valid for `M ≥ 2N`);
* `HL2a.gowersPow_dual_identity`, `HL2a.conj_dualFn`, `HL2a.norm_Fur_le` (node U3, l.459).

Deviation from the paper (harmless): the paper normalises by `L = log(2N)`, which makes
`g = F/L` `1`-bounded only for `N ≥ 2` (Duet A's finding 2); here `L = log(2N) + 1`, which works
for every `N ≥ 1`, so no separate small-`N` case is needed. The logarithmic loss `L^{2^r-1}` is
absorbed by halving the saving: `c = c'/2`.

Main results:
* `ur_conclusion_of_dualCorr` : `DualCorr b d γ D₀ r c'` ⟹ the conclusion of
  `SpecHL.ur_uniform` with `c = c'/2`, the same `c'`;
* `ur_uniform_of_dualCorr` : `(∀ data, ∃ c' > 0, DualCorr …) → type_of% @SpecHL.ur_uniform`.
-/

open Finset Polynomial

namespace H4P.HL.E.T12

open H4P.SpecHL H4P.HL2a

/-- **Node T13b (OPEN).** Clause (ii) of `thm:ur-uniform` at fixed `b, d, γ, D₀, r` with saving
`c'` (chosen before `P`, as in `SpecHL.ur_uniform`, reading F15(i)): for every admissible `P`
and weight `f₀` there is `C` such that for all `N ≥ 1`, `I = [a, a') ⊆ [N, 2N)`, `R` of degree
`≤ D₀`, `M ≥ 4N` and `1`-bounded `g` on `ℤ/Mℤ`,
`‖∑_{n∈I} F(n) 𝒟_r g(n)‖ ≤ C N^{1-c'}`. -/
def DualCorr (b d : ℕ) (γ : ℝ) (D₀ r : ℕ) (c' : ℝ) : Prop :=
  ∀ P : ℤ[X], P.natDegree = d → 0 < P.leadingCoeff →
  ∀ f₀ : ℕ → ℝ, IsWeight f₀ → ∃ C : ℝ,
    ∀ N : ℕ, 1 ≤ N → ∀ a a' : ℕ, N ≤ a → a' ≤ 2 * N →
    ∀ R : ℝ[X], R.natDegree ≤ D₀ →
    ∀ (M : ℕ) [NeZero M], 4 * N ≤ M →
      ∀ g : ZMod M → ℂ, (∀ x, ‖g x‖ ≤ 1) →
        ‖∑ n ∈ Ico a a', Fur f₀ b P γ R a a' n * dualFn r M g (n : ZMod M)‖
          ≤ C * (N : ℝ) ^ (1 - c')

/-- `|f₀(n)| ≤ log(2N) + 1` for `1 ≤ n < 2N`, every `N ≥ 1` and each of the five weights. -/
theorem abs_weight_le_log_add_one (f₀ : ℕ → ℝ) (hf : IsWeight f₀) (N n : ℕ) (hN : 1 ≤ N)
    (hn1 : 1 ≤ n) (hn2 : n < 2 * N) : |f₀ n| ≤ Real.log (2 * N) + 1 := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hlog0 : 0 ≤ Real.log (2 * N) := Real.log_nonneg (by linarith)
  have h1 : (1 : ℝ) ≤ Real.log (2 * N) + 1 := by linarith
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · simpa using h1
  · rw [abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    have hle : Real.log (n : ℝ) ≤ Real.log (2 * N) :=
      Real.log_le_log (by exact_mod_cast hn1) (by
        have : (n : ℝ) < 2 * N := by exact_mod_cast hn2
        linarith)
    linarith [ArithmeticFunction.vonMangoldt_le_log (n := n)]
  · dsimp only; split_ifs <;> simp <;> linarith
  · have := ArithmeticFunction.abs_moebius_le_one (n := n)
    have h2 : |((ArithmeticFunction.moebius n : ℤ) : ℝ)| ≤ 1 := by exact_mod_cast this
    exact h2.trans h1
  · have hn0 : n ≠ 0 := by omega
    have h2 : |((ArithmeticFunction.liouville n : ℤ) : ℝ)| ≤ 1 := by
      rw [ArithmeticFunction.liouville_apply hn0]
      simp
    exact h2.trans h1

/-- The logarithmic loss: `(log 2N + 1)^k N^{-c} ≤ K N^{-c/2}` with an explicit `K`. -/
theorem log_pow_mul_rpow_le (N : ℕ) (hN : 1 ≤ N) (k : ℕ) (hk : 1 ≤ k) (c : ℝ) (hc : 0 < c) :
    (Real.log (2 * N) + 1) ^ k * (N : ℝ) ^ (-c)
      ≤ ((2 * (k : ℝ) / c + 1) ^ k * (2 : ℝ) ^ (c / 2)) * (N : ℝ) ^ (-(c / 2)) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hx1 : (1 : ℝ) ≤ 2 * N := by linarith
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hε0 : 0 < c / (2 * k) := by positivity
  have hlog : Real.log (2 * N) ≤ (2 * (N : ℝ)) ^ (c / (2 * k)) / (c / (2 * k)) :=
    Real.log_le_rpow_div (by linarith) hε0
  have hxe : 1 ≤ (2 * (N : ℝ)) ^ (c / (2 * k)) := Real.one_le_rpow hx1 hε0.le
  have hid : (2 * (k : ℝ) / c + 1) * (2 * (N : ℝ)) ^ (c / (2 * k))
      = (2 * (N : ℝ)) ^ (c / (2 * k)) / (c / (2 * k)) + (2 * (N : ℝ)) ^ (c / (2 * k)) := by
    rw [div_div_eq_mul_div]; ring
  have h3 : Real.log (2 * N) + 1 ≤ (2 * (k : ℝ) / c + 1) * (2 * (N : ℝ)) ^ (c / (2 * k)) := by
    rw [hid]; linarith
  have h0 : 0 ≤ Real.log (2 * N) + 1 := by
    have := Real.log_nonneg hx1; linarith
  have h4 : (Real.log (2 * N) + 1) ^ k
      ≤ ((2 * (k : ℝ) / c + 1) * (2 * (N : ℝ)) ^ (c / (2 * k))) ^ k :=
    pow_le_pow_left₀ h0 h3 k
  have hek : c / (2 * k) * (k : ℝ) = c / 2 := by
    have h' : c / (2 * k) * (k : ℝ) = c / 2 * ((k : ℝ) / k) := by ring
    rw [h', div_self hk0.ne', mul_one]
  have h5 : ((2 * (k : ℝ) / c + 1) * (2 * (N : ℝ)) ^ (c / (2 * k))) ^ k
      = (2 * (k : ℝ) / c + 1) ^ k * ((2 : ℝ) ^ (c / 2) * (N : ℝ) ^ (c / 2)) := by
    rw [mul_pow, ← Real.rpow_natCast ((2 * (N : ℝ)) ^ (c / (2 * k))) k,
      ← Real.rpow_mul (by linarith : (0 : ℝ) ≤ 2 * N), hek,
      Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hN0.le]
  have h7 : (N : ℝ) ^ (c / 2) * (N : ℝ) ^ (-c) = (N : ℝ) ^ (-(c / 2)) := by
    rw [← Real.rpow_add hN0]; congr 1; ring
  calc (Real.log (2 * N) + 1) ^ k * (N : ℝ) ^ (-c)
      ≤ ((2 * (k : ℝ) / c + 1) * (2 * (N : ℝ)) ^ (c / (2 * k))) ^ k * (N : ℝ) ^ (-c) :=
        mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg hN0.le _)
    _ = ((2 * (k : ℝ) / c + 1) ^ k * (2 : ℝ) ^ (c / 2)) * ((N : ℝ) ^ (c / 2) * (N : ℝ) ^ (-c)) := by
        rw [h5]; ring
    _ = ((2 * (k : ℝ) / c + 1) ^ k * (2 : ℝ) ^ (c / 2)) * (N : ℝ) ^ (-(c / 2)) := by rw [h7]

/-- `1 ≤ 2^r - 1` for `r ≥ 2`. -/
theorem one_le_two_pow_sub_one (r : ℕ) (hr : 2 ≤ r) : 1 ≤ 2 ^ r - 1 := by
  have : 2 ^ 2 ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hr
  omega

/-- The explicit constant of the Gowers bound. -/
noncomputable def Kur (r : ℕ) (c' C : ℝ) : ℝ :=
  4 ^ (r + 1) * ((2 * ((2 ^ r - 1 : ℕ) : ℝ) / c' + 1) ^ (2 ^ r - 1) * (2 : ℝ) ^ (c' / 2))
    * (max C 0 / 4)

/-- **Node T13a, per data.** Clause (ii) at `M = 4N` (with constant `C`) gives clause (i) with
saving `c'/2` and constant `Kur r c' C`, for every `M ≥ 4N`. -/
theorem gowers_le_of_dual (b : ℕ) (P : ℤ[X]) (γ : ℝ) (D₀ r : ℕ) (hr : 2 ≤ r)
    (f₀ : ℕ → ℝ) (hf : IsWeight f₀) (c' : ℝ) (hc' : 0 < c') (C : ℝ)
    (hC : ∀ N : ℕ, 1 ≤ N → ∀ a a' : ℕ, N ≤ a → a' ≤ 2 * N →
      ∀ R : ℝ[X], R.natDegree ≤ D₀ → ∀ (M : ℕ) [NeZero M], 4 * N ≤ M →
      ∀ g : ZMod M → ℂ, (∀ x, ‖g x‖ ≤ 1) →
        ‖∑ n ∈ Ico a a', Fur f₀ b P γ R a a' n * dualFn r M g (n : ZMod M)‖
          ≤ C * (N : ℝ) ^ (1 - c'))
    (N : ℕ) (hN : 1 ≤ N) (a a' : ℕ) (ha : N ≤ a) (ha' : a' ≤ 2 * N)
    (R : ℝ[X]) (hR : R.natDegree ≤ D₀) (M : ℕ) [NeZero M] (hM : 4 * N ≤ M) :
    gowersPow r M (fun x => Fur f₀ b P γ R a a' x.val)
      ≤ Kur r c' C * ((N : ℝ) / M) ^ (r + 1) * (N : ℝ) ^ (-(c' / 2)) := by
  haveI h4N : NeZero (4 * N) := ⟨by omega⟩
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hM0 : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  have hlog0 : 0 ≤ Real.log (2 * N) := Real.log_nonneg (by linarith)
  have hL0 : 0 < Real.log (2 * N) + 1 := by linarith
  have hk := one_le_two_pow_sub_one r hr
  -- (1) rescaling to `ℤ/4Nℤ` (U2)
  have hres := gowersPow_rescale_Fur r N M hN (by omega) f₀ b P γ R a a' ha ha'
  -- (2) the dual identity at `M₀ = 4N`, `L = log(2N) + 1` (U3)
  have hvan : ∀ n, n ∉ Ico a a' → Fur f₀ b P γ R a a' n = 0 := by
    intro n hn; unfold Fur; rw [if_neg hn]
  have hdual := gowersPow_dual_identity r (4 * N) (Real.log (2 * N) + 1) hL0.ne' a a'
    (by omega) (Fur f₀ b P γ R a a') hvan
  -- the dual function, with the conjugations removed
  have hconj : ∀ n : ZMod (4 * N),
      (starRingEnd ℂ) (dualFn r (4 * N) (fun x => (starRingEnd ℂ)
        (Fur f₀ b P γ R a a' x.val / ((Real.log (2 * N) + 1 : ℝ) : ℂ))) n)
      = dualFn r (4 * N) (fun x => Fur f₀ b P γ R a a' x.val / ((Real.log (2 * N) + 1 : ℝ) : ℂ)) n := by
    intro n
    rw [conj_dualFn]
    simp only [starRingEnd_self_apply]
  -- `g = F / L` is `1`-bounded
  have hg : ∀ x : ZMod (4 * N),
      ‖Fur f₀ b P γ R a a' x.val / ((Real.log (2 * N) + 1 : ℝ) : ℂ)‖ ≤ 1 := by
    intro x
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL0, div_le_one hL0]
    refine (norm_Fur_le f₀ b P γ R a a' x.val).trans ?_
    split_ifs with hI
    · have := mem_Ico.1 hI
      exact abs_weight_le_log_add_one f₀ hf N x.val hN (by omega) (by omega)
    · exact hL0.le
  -- (3) clause (ii) at `M = 4N`
  have hS := hC N hN a a' ha ha' R hR (4 * N) le_rfl
    (fun x => Fur f₀ b P γ R a a' x.val / ((Real.log (2 * N) + 1 : ℝ) : ℂ)) hg
  set S : ℂ := ∑ n ∈ Ico a a', Fur f₀ b P γ R a a' n *
    dualFn r (4 * N) (fun x => Fur f₀ b P γ R a a' x.val / ((Real.log (2 * N) + 1 : ℝ) : ℂ))
      (n : ZMod (4 * N)) with hSdef
  have hsum : (∑ n ∈ Ico a a', Fur f₀ b P γ R a a' n * (starRingEnd ℂ)
      (dualFn r (4 * N) (fun x => (starRingEnd ℂ)
        (Fur f₀ b P γ R a a' x.val / ((Real.log (2 * N) + 1 : ℝ) : ℂ))) (n : ZMod (4 * N)))) = S := by
    rw [hSdef]
    refine sum_congr rfl fun n _ => ?_
    rw [hconj]
  have hSle : ‖S‖ ≤ max C 0 * (N : ℝ) ^ (1 - c') :=
    hS.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hN0.le _))
  -- (4) the real part is at most the norm
  have hre : (((Real.log (2 * N) + 1 : ℝ) : ℂ) ^ (2 ^ r - 1) * ((4 * N : ℕ) : ℂ)⁻¹ * S).re
      ≤ (Real.log (2 * N) + 1) ^ (2 ^ r - 1) * (4 * (N : ℝ))⁻¹ * (max C 0 * (N : ℝ) ^ (1 - c')) := by
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL0,
      norm_inv, Complex.norm_natCast]
    push_cast
    exact mul_le_mul_of_nonneg_left hSle
      (mul_nonneg (pow_nonneg hL0.le _) (inv_nonneg.2 (by positivity)))
  -- (5) assemble
  rw [hres, hdual, hsum]
  have hpos : 0 ≤ ((4 * N : ℝ) / M) ^ (r + 1) := by positivity
  have hlogb := log_pow_mul_rpow_le N hN (2 ^ r - 1) hk c' hc'
  have hNne : (N : ℝ) ≠ 0 := hN0.ne'
  have hMne : (M : ℝ) ≠ 0 := hM0.ne'
  have hsplit : (N : ℝ) ^ (1 - c') = (N : ℝ) * (N : ℝ) ^ (-c') := by
    rw [show (1 - c') = 1 + (-c') by ring, Real.rpow_add hN0, Real.rpow_one]
  calc ((4 * N : ℝ) / M) ^ (r + 1) *
        (((Real.log (2 * N) + 1 : ℝ) : ℂ) ^ (2 ^ r - 1) * ((4 * N : ℕ) : ℂ)⁻¹ * S).re
      ≤ ((4 * N : ℝ) / M) ^ (r + 1) *
        ((Real.log (2 * N) + 1) ^ (2 ^ r - 1) * (4 * (N : ℝ))⁻¹ * (max C 0 * (N : ℝ) ^ (1 - c'))) :=
        mul_le_mul_of_nonneg_left hre hpos
    _ = 4 ^ (r + 1) * ((N : ℝ) / M) ^ (r + 1) * (max C 0 / 4) *
        ((Real.log (2 * N) + 1) ^ (2 ^ r - 1) * (N : ℝ) ^ (-c')) := by
        rw [hsplit]
        field_simp
        ring
    _ ≤ 4 ^ (r + 1) * ((N : ℝ) / M) ^ (r + 1) * (max C 0 / 4) *
        (((2 * ((2 ^ r - 1 : ℕ) : ℝ) / c' + 1) ^ (2 ^ r - 1) * (2 : ℝ) ^ (c' / 2)) *
          (N : ℝ) ^ (-(c' / 2))) := by
        have hmax : 0 ≤ max C 0 / 4 := div_nonneg (le_max_right _ _) (by norm_num)
        exact mul_le_mul_of_nonneg_left hlogb
          (mul_nonneg (mul_nonneg (by positivity) (by positivity)) hmax)
    _ = Kur r c' C * ((N : ℝ) / M) ^ (r + 1) * (N : ℝ) ^ (-(c' / 2)) := by
        unfold Kur; ring

/-- **Node T13a.** Clause (ii) with saving `c'` gives the full conclusion of
`SpecHL.ur_uniform` with `c = c'/2` and the same `c'`. CONDITIONAL on `DualCorr` (node T13b). -/
theorem ur_conclusion_of_dualCorr (b d : ℕ) (γ : ℝ) (D₀ r : ℕ) (hr : 2 ≤ r) (c' : ℝ)
    (hc' : 0 < c') (h : DualCorr b d γ D₀ r c') :
    ∃ c : ℝ, 0 < c ∧ ∃ c' : ℝ, 0 < c' ∧
      ∀ P : ℤ[X], P.natDegree = d → 0 < P.leadingCoeff →
      ∀ f₀ : ℕ → ℝ, IsWeight f₀ → ∃ C : ℝ,
        ∀ N : ℕ, 1 ≤ N → ∀ a a' : ℕ, N ≤ a → a' ≤ 2 * N →
        ∀ R : ℝ[X], R.natDegree ≤ D₀ →
        ∀ (M : ℕ) [NeZero M], 4 * N ≤ M →
          gowersPow r M (fun x => Fur f₀ b P γ R a a' x.val)
              ≤ C * ((N : ℝ) / M) ^ (r + 1) * (N : ℝ) ^ (-c) ∧
          ∀ g : ZMod M → ℂ, (∀ x, ‖g x‖ ≤ 1) →
            ‖∑ n ∈ Ico a a', Fur f₀ b P γ R a a' n * dualFn r M g (n : ZMod M)‖
              ≤ C * (N : ℝ) ^ (1 - c') := by
  refine ⟨c' / 2, by positivity, c', hc', ?_⟩
  intro P hPd hPl f₀ hf
  obtain ⟨C, hC⟩ := h P hPd hPl f₀ hf
  refine ⟨max (Kur r c' C) C, ?_⟩
  intro N hN a a' ha ha' R hR M _ hM
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  refine ⟨?_, ?_⟩
  · refine (gowers_le_of_dual b P γ D₀ r hr f₀ hf c' hc' C hC N hN a a' ha ha' R hR M hM).trans ?_
    have hnn : 0 ≤ ((N : ℝ) / M) ^ (r + 1) * (N : ℝ) ^ (-(c' / 2)) :=
      mul_nonneg (pow_nonneg (div_nonneg hN0.le (Nat.cast_nonneg M)) _)
        (Real.rpow_nonneg hN0.le _)
    have := mul_le_mul_of_nonneg_right (le_max_left (Kur r c' C) C) hnn
    simpa only [mul_assoc] using this
  · intro g hg
    refine (hC N hN a a' ha ha' R hR M hM g hg).trans ?_
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hN0.le _)

/-- **Theorem 1.3 (`SpecHL.ur_uniform`, exact frozen type) from clause (ii).** CONDITIONAL on
node T13b (`DualCorr` for all admissible data, with some `c' > 0`). -/
theorem ur_uniform_of_dualCorr
    (h : ∀ b : ℕ, 2 ≤ b → ∀ d : ℕ, 1 ≤ d → ∀ γ : ℝ, (∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) →
      ∀ D₀ r : ℕ, 2 ≤ r → ∃ c' : ℝ, 0 < c' ∧ DualCorr b d γ D₀ r c') :
    type_of% @H4P.SpecHL.ur_uniform := by
  intro b hb d hd γ hγ D₀ r hr
  obtain ⟨c', hc', hD⟩ := h b hb d hd γ hγ D₀ r hr
  exact ur_conclusion_of_dualCorr b d γ D₀ r hr c' hc' hD

end H4P.HL.E.T12

#print axioms H4P.HL.E.T12.abs_weight_le_log_add_one
#print axioms H4P.HL.E.T12.log_pow_mul_rpow_le
#print axioms H4P.HL.E.T12.gowers_le_of_dual
#print axioms H4P.HL.E.T12.ur_conclusion_of_dualCorr
#print axioms H4P.HL.E.T12.ur_uniform_of_dualCorr
