import Mathlib
import DigitSums.D11Quadrants2

/-!
# D11 (level 1/2 paper), §3 finished: Lemma quadA (R2), (R3), quadC (R2) sharpened

Paper: `papers/D11-level-half/level_half.tex`, §3 (Lemmas `lem:quadA`, `lem:quadC`) and §5
(Lemma `lem:torus_2d`). Work package S1. Builds on `DigitSums.D11Quadrants` and
`DigitSums.D11Quadrants2` (not edited).

Contents:
* Lemma quadA (R2), complete: `cs_fiber` (Cauchy–Schwarz on `Y` with multiplicities),
  `meansq_Y` (geometric series in `Y`), `diff_sq_sum` (the `(u, v)` substitution), `lin_sum_v`,
  `gcd_sum_le` (`Σ_{u ≤ N} gcd(cu, M) ≤ N Σ_{e|M} gcd(c, e)`), `quadA_R2_weyl`, `quadA_R2_count`,
  `quadA_R2_explicit`, `prodEnergy_le` (`Σ_Y r(Y)² ≤ K²(1 + log K)²`), `quadA_R2_final`,
  `quadA_R2_rpow` (the paper's exponents).
* Lemma quadA (R3), assembled: `vmin_quad_sum`, `quadA_R3_weyl` (Möbius on `d̃₂'`, geometric
  series, crossing sum, over all of `𝒟`), `quadA_R3_count`.
* Lemma quadC (R2) from the paper's lower end `M₁' ≥ gX^{10δ}`: `quadC_R2_single`,
  `quadC_R2_single_rpow`.
* Lemma `lem:torus_2d`: the discrete steps (`torus_weyl_linear`, `jump_count`, `fejer_transfer`)
  and eq:torus_2d for a good tuple, `torus_2d_conditional`, conditional on the named hypothesis
  `FejerSmoothing2D` (the 2-D Fejér smoothing of the paper's first paragraph, not proved).

No published theorem is taken as a hypothesis. The only hypothesis that is not a condition of the
paper's statements is `FejerSmoothing2D` in `torus_2d_conditional`.
-/

namespace DigitSums
namespace D11Quadrants3

open Finset
open DigitSums.ErdosTuran DigitSums.D11 DigitSums.D11Quadrants DigitSums.D11Quadrants2

/-! ## Part 0. Tools -/

/-- `‖-θ‖ = ‖θ‖`. -/
lemma dist0_neg (θ : ℝ) : dist0 (-θ) = dist0 θ := by
  unfold dist0
  apply le_antisymm
  · have := round_le (-θ) (-round θ)
    push_cast at this
    rw [show -θ - -(round θ : ℝ) = -(θ - round θ) by ring, abs_neg] at this
    exact this
  · have := round_le θ (-round (-θ))
    push_cast at this
    rw [show θ - -(round (-θ) : ℝ) = -(-θ - round (-θ)) by ring, abs_neg] at this
    exact this

lemma vmin_neg (Y θ : ℝ) : vmin Y (-θ) = vmin Y θ := by
  unfold vmin; rw [dist0_neg]

lemma vmin_zero (Y : ℝ) : vmin Y 0 = Y := by
  unfold vmin; simp [dist0]

/-- **Cauchy–Schwarz on a fibre map with multiplicities** (the step "Cauchy–Schwarz on `Y`
(multiplicity `r(Y)`)" of Lemma quadA (R2)):
`|Σ_{q ∈ S} T(π q)|² ≤ #{(q, q') ∈ S² : π q = π q'} · Σ_{Y ∈ J} |T(Y)|²` whenever `π(S) ⊆ J`.
The first factor is `Σ_Y r(Y)²`. -/
theorem cs_fiber {β : Type*} [DecidableEq β] (S : Finset β) (π : β → ℤ) (J : Finset ℤ)
    (hJ : ∀ q ∈ S, π q ∈ J) (T : ℤ → ℂ) :
    ‖∑ q ∈ S, T (π q)‖ ^ 2 ≤
      (((S ×ˢ S).filter (fun p => π p.1 = π p.2)).card : ℝ) * ∑ Y ∈ J, ‖T Y‖ ^ 2 := by
  set r : ℤ → ℕ := fun Y => (S.filter (fun q => π q = Y)).card
  have h1 : ∑ q ∈ S, T (π q) = ∑ Y ∈ J, (r Y : ℂ) * T Y := by
    rw [← sum_fiberwise_of_maps_to hJ]
    refine sum_congr rfl fun Y _ => ?_
    rw [sum_congr rfl (fun q hq => by rw [(mem_filter.mp hq).2]), sum_const, nsmul_eq_mul]
  have h2 : ‖∑ q ∈ S, T (π q)‖ ≤ ∑ Y ∈ J, (r Y : ℝ) * ‖T Y‖ := by
    rw [h1]
    refine le_trans (norm_sum_le _ _) (le_of_eq (sum_congr rfl fun Y _ => ?_))
    rw [norm_mul, Complex.norm_natCast]
  have h3 : (∑ Y ∈ J, (r Y : ℝ) * ‖T Y‖) ^ 2 ≤
      (∑ Y ∈ J, (r Y : ℝ) ^ 2) * ∑ Y ∈ J, ‖T Y‖ ^ 2 := sum_mul_sq_le_sq_mul_sq _ _ _
  have h4 : ∑ Y ∈ J, (r Y : ℝ) ^ 2 = (((S ×ˢ S).filter (fun p => π p.1 = π p.2)).card : ℝ) := by
    have hmaps : ∀ p ∈ (S ×ˢ S).filter (fun p => π p.1 = π p.2), π p.1 ∈ J := by
      intro p hp
      rw [mem_filter, mem_product] at hp
      exact hJ _ hp.1.1
    rw [card_eq_sum_card_fiberwise hmaps]
    push_cast
    refine sum_congr rfl fun Y _ => ?_
    have : ((S ×ˢ S).filter (fun p => π p.1 = π p.2)).filter (fun p => π p.1 = Y) =
        (S.filter (fun q => π q = Y)) ×ˢ (S.filter (fun q => π q = Y)) := by
      ext p
      simp only [mem_filter, mem_product]
      constructor
      · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩; exact ⟨⟨h1, h4⟩, h2, h3 ▸ h4⟩
      · rintro ⟨⟨h1, h4⟩, h2, h5⟩; exact ⟨⟨⟨h1, h2⟩, h4.trans h5.symm⟩, h4⟩
    rw [this, card_product]; push_cast; ring
  have h0 : 0 ≤ ∑ Y ∈ J, (r Y : ℝ) * ‖T Y‖ := sum_nonneg fun Y _ => by positivity
  calc ‖∑ q ∈ S, T (π q)‖ ^ 2 ≤ (∑ Y ∈ J, (r Y : ℝ) * ‖T Y‖) ^ 2 := by
        gcongr
    _ ≤ _ := by rw [← h4]; exact h3

/-- **Mean square of a quadratic Weyl sum over a `Y`-interval** (the step "geometric-series
summation in `Y`"): `Σ_{Y ∈ [Y₀, Y₀+L)} |Σ_{d ∈ C} e(c d² Y/M)|² ≤ Σ_{d, d' ∈ C} min(L, 1/(2‖c(d²-d'²)/M‖))`. -/
theorem meansq_Y (C : Finset ℤ) (c Y₀ : ℤ) (M L : ℕ) :
    ∑ Y ∈ Ico Y₀ (Y₀ + L), ‖∑ d ∈ C, e (((c * d ^ 2 * Y : ℤ) : ℝ) / M)‖ ^ 2 ≤
      ∑ d ∈ C, ∑ d' ∈ C, vmin L (((c * (d ^ 2 - d' ^ 2) : ℤ) : ℝ) / M) := by
  set T : ℤ → ℂ := fun Y => ∑ d ∈ C, e (((c * d ^ 2 * Y : ℤ) : ℝ) / M)
  have hexp : ∀ Y, ((‖T Y‖ ^ 2 : ℝ) : ℂ) =
      ∑ d ∈ C, ∑ d' ∈ C, e ((Y : ℝ) * (((c * (d ^ 2 - d' ^ 2) : ℤ) : ℝ) / M)) := by
    intro Y
    rw [Complex.ofReal_pow, ← Complex.mul_conj' (T Y)]
    simp only [T, map_sum, sum_mul, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun d _ => sum_congr rfl fun d' _ => ?_
    rw [← e_neg, ← e_add]
    congr 1; push_cast; ring
  have hreal : ∑ Y ∈ Ico Y₀ (Y₀ + L), ‖T Y‖ ^ 2 =
      ‖∑ Y ∈ Ico Y₀ (Y₀ + L), ((‖T Y‖ ^ 2 : ℝ) : ℂ)‖ := by
    rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sum_nonneg fun Y _ => by positivity)]
  show ∑ Y ∈ Ico Y₀ (Y₀ + L), ‖T Y‖ ^ 2 ≤ _
  rw [hreal]
  simp_rw [hexp]
  rw [sum_comm]
  refine le_trans (norm_sum_le _ _) (sum_le_sum fun d _ => ?_)
  rw [sum_comm]
  refine le_trans (norm_sum_le _ _) (sum_le_sum fun d' _ => ?_)
  rw [sum_Ico_int_eq_range]
  push_cast
  exact norm_geom_vmin Y₀ L _


/-- Injective re-indexing of a nonnegative sum into a larger box. -/
lemma sum_le_of_injOn_box {α β : Type*} [DecidableEq β] (P : Finset α) (B : Finset β)
    (φ : α → β) (F : α → ℝ) (G : β → ℝ) (hinj : Set.InjOn φ P) (hmaps : ∀ p ∈ P, φ p ∈ B)
    (hFG : ∀ p ∈ P, F p = G (φ p)) (hG : ∀ x ∈ B, 0 ≤ G x) :
    ∑ p ∈ P, F p ≤ ∑ x ∈ B, G x := by
  rw [sum_congr rfl hFG, ← sum_image hinj]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun x hx _ => hG x hx)
  intro x hx
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
  exact hmaps p hp

/-- **The `(u, v) = (d₁ - d₁', d₁ + d₁')` substitution** of Lemma quadA (R2):
for `C ⊆ [a, a+N)`,
`Σ_{d, d' ∈ C} min(L, 1/(2‖c(d² - d'²)/M‖)) ≤ NL + 2 Σ_{1 ≤ u ≤ N} Σ_{v ∈ [2a, 2a+2N)} min(L, 1/(2‖cuv/M‖))`. -/
theorem diff_sq_sum (a : ℤ) (N : ℕ) (C : Finset ℤ) (hC : C ⊆ Ico a (a + N)) (c : ℤ)
    (M L : ℕ) :
    ∑ d ∈ C, ∑ d' ∈ C, vmin L (((c * (d ^ 2 - d' ^ 2) : ℤ) : ℝ) / M) ≤
      N * L + 2 * ∑ u ∈ Ioc 0 N, ∑ v ∈ Ico (2 * a) (2 * a + 2 * N),
        vmin L (((c * u * v : ℤ) : ℝ) / M) := by
  set I := Ico a (a + N)
  set F : ℤ × ℤ → ℝ := fun p => vmin L (((c * (p.1 ^ 2 - p.2 ^ 2) : ℤ) : ℝ) / M)
  set G : ℕ × ℤ → ℝ := fun x => vmin L (((c * x.1 * x.2 : ℤ) : ℝ) / M)
  set B := Ioc 0 N ×ˢ Ico (2 * a) (2 * a + 2 * N)
  have hF0 : ∀ p, 0 ≤ F p := fun p => vmin_nonneg _ _ (by positivity)
  have hG0 : ∀ x ∈ B, 0 ≤ G x := fun x _ => vmin_nonneg _ _ (by positivity)
  have h1 : ∑ d ∈ C, ∑ d' ∈ C, vmin L (((c * (d ^ 2 - d' ^ 2) : ℤ) : ℝ) / M) ≤
      ∑ p ∈ I ×ˢ I, F p := by
    rw [← sum_product' (f := fun d d' => vmin L (((c * (d ^ 2 - d' ^ 2) : ℤ) : ℝ) / M))]
    exact sum_le_sum_of_subset_of_nonneg (product_subset_product hC hC) (fun p _ _ => hF0 p)
  have hsplit := (sum_filter_add_sum_filter_not (I ×ˢ I) (fun p : ℤ × ℤ => p.1 = p.2) F).symm
  have hsplit2 := (sum_filter_add_sum_filter_not ((I ×ˢ I).filter (fun p : ℤ × ℤ => ¬ p.1 = p.2))
    (fun p : ℤ × ℤ => p.2 < p.1) F).symm
  -- diagonal
  have hdiag : ∑ p ∈ (I ×ˢ I).filter (fun p : ℤ × ℤ => p.1 = p.2), F p ≤ N * L := by
    have hval : ∀ p ∈ (I ×ˢ I).filter (fun p : ℤ × ℤ => p.1 = p.2), F p = L := by
      intro p hp
      rw [mem_filter] at hp
      simp only [F, hp.2, sub_self, mul_zero, Int.cast_zero, zero_div, vmin_zero]
    rw [sum_congr rfl hval, sum_const, nsmul_eq_mul]
    have hcard : ((I ×ˢ I).filter (fun p : ℤ × ℤ => p.1 = p.2)).card ≤ N := by
      have : ((I ×ˢ I).filter (fun p : ℤ × ℤ => p.1 = p.2)).card ≤ I.card := by
        refine card_le_card_of_injOn (fun p => p.1) ?_ ?_
        · intro p hp
          rw [mem_coe, mem_filter, mem_product] at hp; exact hp.1.1
        · intro p hp q hq hpq
          rw [mem_coe, mem_filter] at hp hq
          simp only at hpq
          exact Prod.ext hpq (by rw [← hp.2, ← hq.2, hpq])
      simpa [I] using this
    have : (((I ×ˢ I).filter (fun p : ℤ × ℤ => p.1 = p.2)).card : ℝ) ≤ N := by exact_mod_cast hcard
    exact mul_le_mul_of_nonneg_right this (by positivity)
  -- the two off-diagonal halves
  have hmem : ∀ p ∈ I ×ˢ I, a ≤ p.1 ∧ p.1 < a + N ∧ a ≤ p.2 ∧ p.2 < a + N := by
    intro p hp
    rw [mem_product, mem_Ico, mem_Ico] at hp
    exact ⟨hp.1.1, hp.1.2, hp.2.1, hp.2.2⟩
  have hgt : ∑ p ∈ ((I ×ˢ I).filter (fun p : ℤ × ℤ => ¬ p.1 = p.2)).filter
      (fun p : ℤ × ℤ => p.2 < p.1), F p ≤ ∑ x ∈ B, G x := by
    refine sum_le_of_injOn_box _ B (fun p => ((p.1 - p.2).toNat, p.1 + p.2)) F G ?_ ?_ ?_ hG0
    · intro p hp q hq hpq
      simp only [coe_filter, Set.mem_ofPred_eq] at hp hq
      simp only [Prod.mk.injEq] at hpq
      obtain ⟨h1, h2⟩ := hpq
      have hp' := hp.2; have hq' := hq.2
      apply Prod.ext <;> omega
    · intro p hp
      rw [mem_filter, mem_filter] at hp
      obtain ⟨ha1, ha2, ha3, ha4⟩ := hmem p hp.1.1
      have := hp.2
      simp only [B, mem_product, mem_Ioc, mem_Ico]
      omega
    · intro p hp
      rw [mem_filter, mem_filter] at hp
      have := hp.2
      simp only [F, G]
      congr 2
      rw [Int.toNat_of_nonneg (by omega)]
      push_cast; ring
  have hlt : ∑ p ∈ ((I ×ˢ I).filter (fun p : ℤ × ℤ => ¬ p.1 = p.2)).filter
      (fun p : ℤ × ℤ => ¬ p.2 < p.1), F p ≤ ∑ x ∈ B, G x := by
    refine sum_le_of_injOn_box _ B (fun p => ((p.2 - p.1).toNat, p.1 + p.2)) F G ?_ ?_ ?_ hG0
    · intro p hp q hq hpq
      simp only [coe_filter, Set.mem_ofPred_eq] at hp hq
      simp only [Prod.mk.injEq] at hpq
      obtain ⟨h1, h2⟩ := hpq
      have hp' := hp.2; have hq' := hq.2
      apply Prod.ext <;> omega
    · intro p hp
      rw [mem_filter, mem_filter] at hp
      obtain ⟨ha1, ha2, ha3, ha4⟩ := hmem p hp.1.1
      have := hp.2; have := hp.1.2
      simp only [B, mem_product, mem_Ioc, mem_Ico]
      omega
    · intro p hp
      rw [mem_filter, mem_filter] at hp
      have := hp.2; have := hp.1.2
      simp only [F, G]
      rw [← vmin_neg]
      congr 2
      rw [Int.toNat_of_nonneg (by omega)]
      push_cast; ring
  have hB : ∑ x ∈ B, G x = ∑ u ∈ Ioc 0 N, ∑ v ∈ Ico (2 * a) (2 * a + 2 * N),
      vmin L (((c * u * v : ℤ) : ℝ) / M) := by
    rw [sum_product]
  rw [← hB]
  linarith


/-- **The linear sum in `v`** for fixed `u`: with `G = gcd(b, M)`,
`Σ_{v ∈ [2a, 2a+2N)} min(L, 1/(2‖bv/M‖)) ≤ (2NG/M + 1)(L + M(1 + log M))`. -/
theorem lin_sum_v (a b : ℤ) (N M L : ℕ) (hM : 1 ≤ M) :
    ∑ v ∈ Ico (2 * a) (2 * a + 2 * N), vmin L (((b * v : ℤ) : ℝ) / M) ≤
      (2 * N * (Int.gcd b M : ℝ) / M + 1) * (L + M * (1 + Real.log M)) := by
  obtain ⟨hM1, hcop, hMM, hid⟩ := gcd_reduce b M hM
  have hI : Ico (2 * a) (2 * a + 2 * N) = Ico (2 * a) (2 * a + ((2 * N : ℕ) : ℤ)) := by
    push_cast; rfl
  rw [hI, sum_Ico_int_eq_range]
  simp_rw [hid]
  refine le_trans (sum_vmin_linear _ (2 * a) _ hM1 hcop (2 * N) L (by positivity)) ?_
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hM''1 : (1 : ℝ) ≤ (M / Int.gcd b M : ℕ) := by exact_mod_cast hM1
  have hMMr : ((M / Int.gcd b M : ℕ) : ℝ) * (Int.gcd b M : ℝ) = M := by exact_mod_cast hMM
  have hG0 : (0 : ℝ) < (Int.gcd b M : ℝ) := by
    have : 0 < Int.gcd b M := Int.gcd_pos_of_ne_zero_right _ (by exact_mod_cast (show M ≠ 0 by omega))
    exact_mod_cast this
  have hG1 : (1 : ℝ) ≤ (Int.gcd b M : ℝ) := by
    have : 0 < Int.gcd b M := Int.gcd_pos_of_ne_zero_right _ (by exact_mod_cast (show M ≠ 0 by omega))
    exact_mod_cast this
  have hle : ((M / Int.gcd b M : ℕ) : ℝ) ≤ M := by nlinarith
  have h1 : ((2 * N : ℕ) : ℝ) / ((M / Int.gcd b M : ℕ) : ℝ) = 2 * N * (Int.gcd b M : ℝ) / M := by
    rw [← hMMr]; push_cast; field_simp
  rw [h1]
  have h2 : ((M / Int.gcd b M : ℕ) : ℝ) * (1 + Real.log (M / Int.gcd b M : ℕ)) ≤
      M * (1 + Real.log M) := by
    apply mul_le_mul hle _ (by have := Real.log_nonneg hM''1; linarith) hMr.le
    have := Real.log_le_log (by linarith) hle; linarith
  gcongr

/-- If `e | c u` then `e / gcd(c, e) | u`. -/
lemma dvd_of_dvd_mul_gcd (c : ℤ) (e u : ℕ) (he : 0 < e) (h : (e : ℤ) ∣ c * u) :
    e / Int.gcd c e ∣ u := by
  have hG : 0 < Int.gcd c e := Int.gcd_pos_of_ne_zero_right _ (by exact_mod_cast he.ne')
  have hGz : ((Int.gcd c e : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hG.ne'
  have hc : c = (c / (Int.gcd c e : ℤ)) * (Int.gcd c e : ℤ) :=
    (Int.ediv_mul_cancel (Int.gcd_dvd_left _ _)).symm
  have hee : (e : ℤ) = ((e : ℤ) / (Int.gcd c e : ℤ)) * (Int.gcd c e : ℤ) :=
    (Int.ediv_mul_cancel (Int.gcd_dvd_right _ _)).symm
  have hcop : IsCoprime ((e : ℤ) / (Int.gcd c e : ℤ)) (c / (Int.gcd c e : ℤ)) := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]
    exact Int.gcd_div_gcd_div_gcd hG
  have h2 : ((e : ℤ) / (Int.gcd c e : ℤ)) * (Int.gcd c e : ℤ) ∣
      ((c / (Int.gcd c e : ℤ)) * u) * (Int.gcd c e : ℤ) := by
    rw [← hee, show (c / (Int.gcd c e : ℤ)) * u * (Int.gcd c e : ℤ) =
      (c / (Int.gcd c e : ℤ)) * (Int.gcd c e : ℤ) * u by ring, ← hc]
    exact h
  have h3 := Int.dvd_of_mul_dvd_mul_right hGz h2
  have h4 := hcop.dvd_of_dvd_mul_left h3
  rw [← Int.natCast_div] at h4
  exact Int.natCast_dvd_natCast.mp h4

/-- **The gcd sum** (the pitfall of Lemma quadA (R2) noted in W7a-2: `gcd(2cu, M)` must be summed
over `u`, not bounded by `u·gcd(c, M)`):
`Σ_{1 ≤ u ≤ N} gcd(cu, M) ≤ N Σ_{e | M} gcd(c, e)`. -/
theorem gcd_sum_le (c : ℤ) (M N : ℕ) (hM : 1 ≤ M) :
    ∑ u ∈ Ioc 0 N, (Int.gcd (c * u) M : ℝ) ≤ N * ∑ e ∈ M.divisors, (Int.gcd c e : ℝ) := by
  classical
  have hstep1 : ∀ u ∈ Ioc 0 N, (Int.gcd (c * u) M : ℝ) ≤
      ∑ e ∈ M.divisors, if (e : ℤ) ∣ c * u then (e : ℝ) else 0 := by
    intro u _
    rw [← sum_filter]
    have hmem : Int.gcd (c * u) M ∈ M.divisors.filter (fun e : ℕ => (e : ℤ) ∣ c * u) := by
      rw [mem_filter, Nat.mem_divisors]
      refine ⟨⟨Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right _ _), by omega⟩, Int.gcd_dvd_left _ _⟩
    exact single_le_sum (f := fun e : ℕ => (e : ℝ)) (fun _ _ => by positivity) hmem
  refine le_trans (sum_le_sum hstep1) ?_
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun e he => ?_
  have he0 : 0 < e := Nat.pos_of_mem_divisors he
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have hG : 0 < Int.gcd c e := Int.gcd_pos_of_ne_zero_right _ (by exact_mod_cast he0.ne')
  have hGe : Int.gcd c e ∣ e := Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right _ _)
  set k := e / Int.gcd c e
  have hcard : ((Ioc 0 N).filter (fun u : ℕ => (e : ℤ) ∣ c * u)).card ≤ N / k := by
    rw [← Nat.Ioc_filter_dvd_card_eq_div]
    exact card_le_card (monotone_filter_right _ fun u _ h => dvd_of_dvd_mul_gcd c e u he0 h)
  have hek : e = k * Int.gcd c e := (Nat.div_mul_cancel hGe).symm
  have hnat : ((Ioc 0 N).filter (fun u : ℕ => (e : ℤ) ∣ c * u)).card * e ≤ N * Int.gcd c e := by
    calc ((Ioc 0 N).filter (fun u : ℕ => (e : ℤ) ∣ c * u)).card * e ≤ (N / k) * e :=
          Nat.mul_le_mul_right _ hcard
      _ = (N / k * k) * Int.gcd c e := by rw [hek, ← mul_assoc, ← hek]
      _ ≤ N * Int.gcd c e := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
  exact_mod_cast hnat

/-- `gcd(hA, e) ≤ h` for `e | M` and `gcd(A, M) = 1`; so `Σ_{e | M} gcd(hA, e) ≤ h τ(M)`. -/
theorem sum_gcd_divisors_le (h A : ℤ) (M : ℕ) (hh : 0 < h) (hcop : IsCoprime A (M : ℤ)) :
    ∑ e ∈ M.divisors, (Int.gcd (h * A) e : ℝ) ≤ M.divisors.card * h := by
  have : ∀ e ∈ M.divisors, (Int.gcd (h * A) e : ℝ) ≤ h := by
    intro e he
    have hd : (e : ℤ) ∣ (M : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mem_divisors he)
    have := gcd_mul_coprime_le h A e hh (hcop.of_isCoprime_of_dvd_right hd)
    exact_mod_cast this
  calc ∑ e ∈ M.divisors, (Int.gcd (h * A) e : ℝ) ≤ ∑ _e ∈ M.divisors, (h : ℝ) := sum_le_sum this
    _ = _ := by rw [sum_const, nsmul_eq_mul]


/-- The additive energy of products, `Σ_Y r(Y)² = #{(y₁, y₁', y₂, y₂') : y₁y₁' = y₂y₂'}`, for the
pairs `(d̃₂, d̃₂') ∈ C₂ × C₂` of Lemma quadA (R2). -/
def prodEnergy (C : Finset ℤ) : ℕ :=
  (((C ×ˢ C) ×ˢ (C ×ˢ C)).filter (fun p : (ℤ × ℤ) × (ℤ × ℤ) => p.1.1 * p.1.2 = p.2.1 * p.2.2)).card

/-- **Lemma `lem:quadA`(R2), the Weyl-sum bound**, with explicit constants. Let
`C₁ ⊆ [a₁, a₁+N₁)` (the `d₁`), `C₂ ⊆ [a₂, a₂+N₂)` with `a₂ ≥ 0` (the `d̃₂, d̃₂'`),
`L = 2a₂N₂ + N₂²` (the length of the range of `Y = d̃₂d̃₂'`), `E = Σ_Y r(Y)²` (`prodEnergy`) and
`S_c = Σ_{e | M} gcd(c, e)`. Then
`|Σ_{d₁ ∈ C₁} Σ_{d̃₂, d̃₂' ∈ C₂} e(c d₁² d̃₂ d̃₂'/M)|² ≤ E (N₁L + 2(L + M(1 + log M))(2N₁²S_c/M + N₁))`.
Normalized by `(N₁N₂²)²`, with `E ≍ N₂² r̄` and `L ≤ 3N₂²`, this is
`r̄ (1/N₁ + S_c/M + M log M/(N₁N₂²) + S_c log M/N₂²)`, i.e. the paper's
`(log X)⁴(1/D₁' + 1/D̃₂² + H_ℰA/M₁' + M₁'/(D₁'D̃₂²))` with `S_c ≤ hτ(M)` (`sum_gcd_divisors_le`).
Proof: Cauchy–Schwarz on `Y` (`cs_fiber`), the geometric series in `Y` (`meansq_Y`), the
substitution `(u, v)` (`diff_sq_sum`), the linear sum in `v` (`lin_sum_v`) and the gcd sum over `u`
(`gcd_sum_le`). No Möbius inversion is needed: after Cauchy–Schwarz every sum is extended to a full
interval by positivity, so the coprimality conditions are kept on `C₁, C₂` as arbitrary subsets. -/
theorem quadA_R2_weyl (a₁ : ℤ) (N₁ : ℕ) (C₁ : Finset ℤ) (hC₁ : C₁ ⊆ Ico a₁ (a₁ + N₁))
    (a₂ N₂ : ℕ) (C₂ : Finset ℤ) (hC₂ : C₂ ⊆ Ico (a₂ : ℤ) (a₂ + N₂)) (c : ℤ) (M : ℕ) (hM : 1 ≤ M) :
    ‖∑ d ∈ C₁, ∑ q ∈ C₂ ×ˢ C₂, e (((c * d ^ 2 * (q.1 * q.2) : ℤ) : ℝ) / M)‖ ^ 2 ≤
      (prodEnergy C₂ : ℝ) * (N₁ * (2 * a₂ * N₂ + N₂ ^ 2 : ℕ) +
        2 * ((2 * a₂ * N₂ + N₂ ^ 2 : ℕ) + M * (1 + Real.log M)) *
          (2 * N₁ ^ 2 * (∑ e ∈ M.divisors, (Int.gcd c e : ℝ)) / M + N₁)) := by
  set L : ℕ := 2 * a₂ * N₂ + N₂ ^ 2
  set T : ℤ → ℂ := fun Y => ∑ d ∈ C₁, e (((c * d ^ 2 * Y : ℤ) : ℝ) / M)
  set Sc := ∑ e ∈ M.divisors, (Int.gcd c e : ℝ)
  have hW : ∑ d ∈ C₁, ∑ q ∈ C₂ ×ˢ C₂, e (((c * d ^ 2 * (q.1 * q.2) : ℤ) : ℝ) / M) =
      ∑ q ∈ C₂ ×ˢ C₂, T (q.1 * q.2) := by
    rw [sum_comm]
  have hJ : ∀ q ∈ C₂ ×ˢ C₂, q.1 * q.2 ∈ Ico ((a₂ : ℤ) ^ 2) ((a₂ : ℤ) ^ 2 + L) := by
    intro q hq
    rw [mem_product] at hq
    have h1 := mem_Ico.mp (hC₂ hq.1)
    have h2 := mem_Ico.mp (hC₂ hq.2)
    have ha : (0 : ℤ) ≤ a₂ := by positivity
    rw [mem_Ico]
    simp only [L]; push_cast
    constructor
    · nlinarith
    · nlinarith
  have hcs := cs_fiber (C₂ ×ˢ C₂) (fun q => q.1 * q.2) _ hJ T
  have hE : (((C₂ ×ˢ C₂) ×ˢ (C₂ ×ˢ C₂)).filter
      (fun p : (ℤ × ℤ) × (ℤ × ℤ) => p.1.1 * p.1.2 = p.2.1 * p.2.2)).card = prodEnergy C₂ := rfl
  rw [hE] at hcs
  have hms := meansq_Y C₁ c ((a₂ : ℤ) ^ 2) M L
  have hdiff := diff_sq_sum a₁ N₁ C₁ hC₁ c M L
  have hlog : 0 ≤ Real.log M := Real.log_nonneg (by exact_mod_cast hM)
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hK0 : (0 : ℝ) ≤ (L : ℝ) + M * (1 + Real.log M) := by positivity
  have hu : ∑ u ∈ Ioc 0 N₁, ∑ v ∈ Ico (2 * a₁) (2 * a₁ + 2 * N₁),
      vmin L (((c * u * v : ℤ) : ℝ) / M) ≤
      ((L : ℝ) + M * (1 + Real.log M)) * (2 * N₁ ^ 2 * Sc / M + N₁) := by
    calc ∑ u ∈ Ioc 0 N₁, ∑ v ∈ Ico (2 * a₁) (2 * a₁ + 2 * N₁),
          vmin L (((c * u * v : ℤ) : ℝ) / M)
        ≤ ∑ u ∈ Ioc 0 N₁, (2 * N₁ * (Int.gcd (c * u) M : ℝ) / M + 1) *
            ((L : ℝ) + M * (1 + Real.log M)) :=
          sum_le_sum fun u _ => lin_sum_v a₁ (c * u) N₁ M L hM
      _ = ((L : ℝ) + M * (1 + Real.log M)) *
            (2 * N₁ / M * ∑ u ∈ Ioc 0 N₁, (Int.gcd (c * u) M : ℝ) + N₁) := by
          rw [← sum_mul, mul_comm, sum_add_distrib, mul_sum, sum_const, Nat.card_Ioc]
          congr 2
          · refine sum_congr rfl fun u _ => by ring
          · simp
      _ ≤ ((L : ℝ) + M * (1 + Real.log M)) * (2 * N₁ / M * (N₁ * Sc) + N₁) := by
          gcongr
          exact gcd_sum_le c M N₁ hM
      _ = _ := by ring
  rw [hW]
  refine le_trans hcs (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine le_trans hms (le_trans hdiff ?_)
  linarith


open scoped Classical in
/-- **Lemma `lem:quadA`(R2), the count**, with explicit constants. With `𝒟 = C₁ × C₂ × C₂` as in
`quadA_R2_weyl`, `gcd(A, M) = 1` (`M = M₁'`), `H ≥ 1` (`H = H_ℰ`), `Δ ≥ 0`, `τ = τ(M)`:
`#{(d₁, d̃₂, d̃₂') ∈ 𝒟 : ‖A d₁² d̃₂ d̃₂'/M‖ ≤ Δ} ≤ |𝒟|(2Δ + 8/(H+1)) + 2B(1 + log H)`, with
`B = √(E(N₁L + 2(L + M(1 + log M))(2N₁²Hτ/M + N₁)))`. Erdős–Turán (`et_finset_B`) applied to
`quadA_R2_weyl` with `c = hA`. -/
theorem quadA_R2_count (a₁ : ℤ) (N₁ : ℕ) (C₁ : Finset ℤ) (hC₁ : C₁ ⊆ Ico a₁ (a₁ + N₁))
    (a₂ N₂ : ℕ) (C₂ : Finset ℤ) (hC₂ : C₂ ⊆ Ico (a₂ : ℤ) (a₂ + N₂)) (A : ℤ) (M H : ℕ)
    (hM : 1 ≤ M) (hH : 1 ≤ H) (hcop : IsCoprime A (M : ℤ)) (Δ : ℝ) (hΔ : 0 ≤ Δ) :
    (((C₁ ×ˢ (C₂ ×ˢ C₂)).filter fun p : ℤ × (ℤ × ℤ) =>
        nearInt Δ (((A * p.1 ^ 2 * (p.2.1 * p.2.2) : ℤ) : ℝ) / M)).card : ℝ) ≤
      ((C₁ ×ˢ (C₂ ×ˢ C₂)).card : ℝ) * (2 * Δ + 8 / (H + 1)) +
        2 * Real.sqrt ((prodEnergy C₂ : ℝ) * (N₁ * (2 * a₂ * N₂ + N₂ ^ 2 : ℕ) +
          2 * ((2 * a₂ * N₂ + N₂ ^ 2 : ℕ) + M * (1 + Real.log M)) *
            (2 * N₁ ^ 2 * (H * M.divisors.card) / M + N₁))) * (1 + Real.log H) := by
  refine et_finset_B _ _ Δ hΔ H hH _ (Real.sqrt_nonneg _) ?_
  intro h hh
  have hh1 : 1 ≤ h := (mem_Icc.mp hh).1
  have hhH : (h : ℝ) ≤ H := by exact_mod_cast (mem_Icc.mp hh).2
  have hsum : ∑ p ∈ C₁ ×ˢ (C₂ ×ˢ C₂), e (h * (((A * p.1 ^ 2 * (p.2.1 * p.2.2) : ℤ) : ℝ) / M)) =
      ∑ d ∈ C₁, ∑ q ∈ C₂ ×ˢ C₂, e (((((h : ℤ) * A) * d ^ 2 * (q.1 * q.2) : ℤ) : ℝ) / M) := by
    rw [sum_product]
    refine sum_congr rfl fun d _ => sum_congr rfl fun q _ => ?_
    congr 1; push_cast; ring
  rw [hsum, ← abs_norm]
  apply Real.abs_le_sqrt
  refine le_trans (quadA_R2_weyl a₁ N₁ C₁ hC₁ a₂ N₂ C₂ hC₂ ((h : ℤ) * A) M hM) ?_
  have hSc := sum_gcd_divisors_le (h : ℤ) A M (by exact_mod_cast hh1) hcop
  push_cast at hSc
  have hSc' : ∑ e ∈ M.divisors, (Int.gcd ((h : ℤ) * A) e : ℝ) ≤ H * M.divisors.card := by
    refine le_trans hSc ?_
    rw [mul_comm]; exact mul_le_mul_of_nonneg_right hhH (by positivity)
  have hlog : 0 ≤ Real.log M := Real.log_nonneg (by exact_mod_cast hM)
  gcongr

/-- Real bookkeeping for the explicit form of Lemma quadA (R2). -/
lemma quadA_R2_alg (N₁ N₂ L M H τ ℓ Q E : ℝ) (hN₁ : 0 ≤ N₁) (_hN₂ : 0 ≤ N₂) (_hL0 : 0 ≤ L)
    (hL : L ≤ 3 * N₂ ^ 2) (hM : 0 < M) (hH : 0 ≤ H) (hτ : 0 ≤ τ) (hℓ : 0 ≤ ℓ) (hQ : 0 < Q)
    (hE : 0 ≤ E) (h1 : Q ^ 2 ≤ N₁) (h2 : H * Q ^ 2 ≤ M) (h3 : H * Q ^ 2 ≤ N₂ ^ 2)
    (h4 : M * Q ^ 2 ≤ N₁ * N₂ ^ 2) :
    E * (N₁ * L + 2 * (L + M * ℓ) * (2 * N₁ ^ 2 * (H * τ) / M + N₁)) ≤
      (N₁ * N₂ / Q) ^ 2 * (E * (9 + 12 * τ + 4 * τ * ℓ + 2 * ℓ)) := by
  have hQ2 : 0 < Q ^ 2 := by positivity
  have key : (N₁ * L + 2 * (L + M * ℓ) * (2 * N₁ ^ 2 * (H * τ) / M + N₁)) * Q ^ 2 ≤
      N₁ ^ 2 * N₂ ^ 2 * (9 + 12 * τ + 4 * τ * ℓ + 2 * ℓ) := by
    have e1 : (N₁ * L + 2 * (L + M * ℓ) * (2 * N₁ ^ 2 * (H * τ) / M + N₁)) * Q ^ 2 =
        N₁ * L * Q ^ 2 + 4 * L * N₁ ^ 2 * τ * (H * Q ^ 2 / M) + 2 * L * N₁ * Q ^ 2 +
          4 * N₁ ^ 2 * τ * ℓ * (H * Q ^ 2) + 2 * ℓ * N₁ * (M * Q ^ 2) := by
      field_simp; ring
    rw [e1]
    have t1 : N₁ * L * Q ^ 2 ≤ 3 * N₁ ^ 2 * N₂ ^ 2 := by
      calc N₁ * L * Q ^ 2 ≤ N₁ * (3 * N₂ ^ 2) * N₁ := by gcongr
        _ = _ := by ring
    have hHM : H * Q ^ 2 / M ≤ 1 := by rw [div_le_one hM]; exact h2
    have t2 : 4 * L * N₁ ^ 2 * τ * (H * Q ^ 2 / M) ≤ 12 * τ * N₁ ^ 2 * N₂ ^ 2 := by
      calc 4 * L * N₁ ^ 2 * τ * (H * Q ^ 2 / M) ≤ 4 * (3 * N₂ ^ 2) * N₁ ^ 2 * τ * 1 := by gcongr
        _ = _ := by ring
    have t3 : 2 * L * N₁ * Q ^ 2 ≤ 6 * N₁ ^ 2 * N₂ ^ 2 := by
      calc 2 * L * N₁ * Q ^ 2 ≤ 2 * (3 * N₂ ^ 2) * N₁ * N₁ := by gcongr
        _ = _ := by ring
    have t4 : 4 * N₁ ^ 2 * τ * ℓ * (H * Q ^ 2) ≤ 4 * τ * ℓ * N₁ ^ 2 * N₂ ^ 2 := by
      calc 4 * N₁ ^ 2 * τ * ℓ * (H * Q ^ 2) ≤ 4 * N₁ ^ 2 * τ * ℓ * N₂ ^ 2 := by gcongr
        _ = _ := by ring
    have t5 : 2 * ℓ * N₁ * (M * Q ^ 2) ≤ 2 * ℓ * N₁ ^ 2 * N₂ ^ 2 := by
      calc 2 * ℓ * N₁ * (M * Q ^ 2) ≤ 2 * ℓ * N₁ * (N₁ * N₂ ^ 2) := by gcongr
        _ = _ := by ring
    nlinarith
  have : (N₁ * L + 2 * (L + M * ℓ) * (2 * N₁ ^ 2 * (H * τ) / M + N₁)) ≤
      (N₁ * N₂ / Q) ^ 2 * (9 + 12 * τ + 4 * τ * ℓ + 2 * ℓ) := by
    rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ hQ2]
    calc _ ≤ N₁ ^ 2 * N₂ ^ 2 * (9 + 12 * τ + 4 * τ * ℓ + 2 * ℓ) := key
      _ = _ := by ring
  calc E * (N₁ * L + 2 * (L + M * ℓ) * (2 * N₁ ^ 2 * (H * τ) / M + N₁)) ≤
      E * ((N₁ * N₂ / Q) ^ 2 * (9 + 12 * τ + 4 * τ * ℓ + 2 * ℓ)) :=
        mul_le_mul_of_nonneg_left this hE
    _ = _ := by ring

open scoped Classical in
/-- **Lemma `lem:quadA`(R2), explicit form.** Hypotheses as in `quadA_R2_count`, plus
`a₂ ≤ N₂` (dyadic `d̃₂ ∼ D̃₂`), `Q ≥ 1`, `Q² ≤ N₁` (`D₁' ≥ X^{11δ}`, `Q = X^{5δ}`), `HQ² ≤ M`
(`M₁' ≥ X^{18.001δ}`; only `X^{15δ}` is used), `HQ² ≤ N₂²` (`D̃₂ ≥ X^{23.9995δ}`) and
`MQ² ≤ N₁N₂²` (`M₁' ≤ D₁'D̃₂²X^{-10δ}`). Then the bad count is
`≤ |𝒟|(2Δ + 8/(H+1)) + 2(N₁N₂/Q)√(E(9 + 12τ + 4τℓ + 2ℓ))(1 + log H)`, `ℓ = 1 + log M`,
`τ = τ(M)`, `E = Σ_Y r(Y)²`. With `|𝒟| ≫_g N₁N₂²` and the paper's `E ≪ N₂²(log X)³`
(`prodEnergy_le` gives `E ≤ K²(1 + log K)²`, `K = a₂ + N₂ ≤ 2N₂`) this is the paper's
`|ℰ|/|𝒟| ≪_g X^{-5δ}(log X)^{O_g(1)}`; see `quadA_R2_final`, `quadA_R2_rpow`. -/
theorem quadA_R2_explicit (a₁ : ℤ) (N₁ : ℕ) (C₁ : Finset ℤ) (hC₁ : C₁ ⊆ Ico a₁ (a₁ + N₁))
    (a₂ N₂ : ℕ) (C₂ : Finset ℤ) (hC₂ : C₂ ⊆ Ico (a₂ : ℤ) (a₂ + N₂)) (ha₂ : a₂ ≤ N₂) (A : ℤ)
    (M H : ℕ) (hM : 1 ≤ M) (hH : 1 ≤ H) (hcop : IsCoprime A (M : ℤ)) (Δ Q : ℝ) (hΔ : 0 ≤ Δ)
    (hQ : 1 ≤ Q) (h1 : Q ^ 2 ≤ N₁) (h2 : (H : ℝ) * Q ^ 2 ≤ M) (h3 : (H : ℝ) * Q ^ 2 ≤ N₂ ^ 2)
    (h4 : (M : ℝ) * Q ^ 2 ≤ N₁ * N₂ ^ 2) :
    (((C₁ ×ˢ (C₂ ×ˢ C₂)).filter fun p : ℤ × (ℤ × ℤ) =>
        nearInt Δ (((A * p.1 ^ 2 * (p.2.1 * p.2.2) : ℤ) : ℝ) / M)).card : ℝ) ≤
      ((C₁ ×ˢ (C₂ ×ˢ C₂)).card : ℝ) * (2 * Δ + 8 / (H + 1)) +
        2 * ((N₁ * N₂ / Q) * Real.sqrt ((prodEnergy C₂ : ℝ) * (9 + 12 * M.divisors.card +
          4 * M.divisors.card * (1 + Real.log M) + 2 * (1 + Real.log M)))) * (1 + Real.log H) := by
  refine le_trans (quadA_R2_count a₁ N₁ C₁ hC₁ a₂ N₂ C₂ hC₂ A M H hM hH hcop Δ hΔ) ?_
  have hlog : 0 ≤ Real.log M := Real.log_nonneg (by exact_mod_cast hM)
  have hlogH : 0 ≤ 1 + Real.log H := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ H by exact_mod_cast hH); linarith
  have hL : ((2 * a₂ * N₂ + N₂ ^ 2 : ℕ) : ℝ) ≤ 3 * (N₂ : ℝ) ^ 2 := by
    have : (a₂ : ℝ) ≤ N₂ := by exact_mod_cast ha₂
    push_cast; nlinarith
  have hQ0 : 0 < Q := by linarith
  have halg := quadA_R2_alg N₁ N₂ _ M H M.divisors.card (1 + Real.log M) Q (prodEnergy C₂)
    (by positivity) (by positivity) (by positivity) hL (by exact_mod_cast hM) (by positivity)
    (by positivity) (by positivity) hQ0 (by positivity) h1 h2 h3 h4
  have hsq : Real.sqrt ((prodEnergy C₂ : ℝ) * (N₁ * (2 * a₂ * N₂ + N₂ ^ 2 : ℕ) +
      2 * ((2 * a₂ * N₂ + N₂ ^ 2 : ℕ) + M * (1 + Real.log M)) *
        (2 * N₁ ^ 2 * (H * M.divisors.card) / M + N₁))) ≤
      (N₁ * N₂ / Q) * Real.sqrt ((prodEnergy C₂ : ℝ) * (9 + 12 * M.divisors.card +
        4 * M.divisors.card * (1 + Real.log M) + 2 * (1 + Real.log M))) := by
    rw [← Real.sqrt_sq (show 0 ≤ (N₁ : ℝ) * N₂ / Q by positivity), ← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt halg
  gcongr


/-! ## Part 2. Lemma quadA (R3): assembly -/

/-- The crossing sum for `α(n₁+i)²`, `i < n` (the step of `quadA_R3_inner` after the geometric
series, stated for `vmin` so that it can be summed). -/
theorem vmin_quad_sum (α : ℝ) (hα : 0 < α) (n₁ n N₂ : ℕ) (hn₁ : 1 ≤ n₁) (hθ : 2 * α * n₁ ≤ 1 / 2) :
    ∑ i ∈ range n, vmin N₂ (α * ((n₁ : ℝ) + i) ^ 2) ≤
      (α * (((n₁ : ℝ) + n) ^ 2 - (n₁ : ℝ) ^ 2) + 3) *
        (2 * N₂ + (1 / (2 * α * n₁)) * (1 + Real.log (1 / (2 * (2 * α * n₁))))) := by
  have hn₁r : (1 : ℝ) ≤ n₁ := by exact_mod_cast hn₁
  have hθ0 : 0 < 2 * α * n₁ := by positivity
  rw [show α * (((n₁ : ℝ) + n) ^ 2 - (n₁ : ℝ) ^ 2) = α * ((n₁ : ℝ) + n) ^ 2 - α * (n₁ : ℝ) ^ 2
    by ring]
  apply sum_vmin_separated n (fun i => α * ((n₁ : ℝ) + i) ^ 2) N₂ (2 * α * n₁)
    (α * (n₁ : ℝ) ^ 2) (α * ((n₁ : ℝ) + n) ^ 2) (by positivity) hθ0 hθ
  · intro i _ j _ hij
    rcases lt_or_gt_of_ne hij with h | h
    · have hji : (1 : ℝ) ≤ (j : ℝ) - i := by
        have : i + 1 ≤ j := h
        have : ((i + 1 : ℕ) : ℝ) ≤ j := by exact_mod_cast this
        push_cast at this; linarith
      have e1 : α * ((n₁ : ℝ) + i) ^ 2 - α * ((n₁ : ℝ) + j) ^ 2 =
          -(α * (((j : ℝ) - i) * (2 * n₁ + i + j))) := by ring
      rw [e1, abs_neg, abs_of_nonneg (by positivity)]
      have : (2 * (n₁ : ℝ)) ≤ ((j : ℝ) - i) * (2 * n₁ + i + j) := by
        have h0 : (0 : ℝ) ≤ i := by positivity
        have h0' : (0 : ℝ) ≤ j := by positivity
        nlinarith
      nlinarith
    · have hij' : (1 : ℝ) ≤ (i : ℝ) - j := by
        have : j + 1 ≤ i := h
        have : ((j + 1 : ℕ) : ℝ) ≤ i := by exact_mod_cast this
        push_cast at this; linarith
      have e1 : α * ((n₁ : ℝ) + i) ^ 2 - α * ((n₁ : ℝ) + j) ^ 2 =
          α * (((i : ℝ) - j) * (2 * n₁ + i + j)) := by ring
      rw [e1, abs_of_nonneg (by positivity)]
      have : (2 * (n₁ : ℝ)) ≤ ((i : ℝ) - j) * (2 * n₁ + i + j) := by
        have h0 : (0 : ℝ) ≤ i := by positivity
        have h0' : (0 : ℝ) ≤ j := by positivity
        nlinarith
      nlinarith
  · intro i hi
    have hi' : (i : ℝ) ≤ n := by exact_mod_cast hi.le
    have h0 : (0 : ℝ) ≤ i := by positivity
    constructor
    · apply mul_le_mul_of_nonneg_left _ hα.le; nlinarith
    · apply mul_le_mul_of_nonneg_left _ hα.le; nlinarith
  · apply mul_le_mul_of_nonneg_left _ hα.le
    have : (0 : ℝ) ≤ n := by positivity
    nlinarith

/-- Uniform form of `vmin_quad_sum` for `α ∈ [α₀, α₁]`, `4α₁n₁ ≤ 1`. -/
theorem vmin_quad_sum_unif (α α₀ α₁ : ℝ) (hα₀ : 0 < α₀) (h0 : α₀ ≤ α) (h1 : α ≤ α₁)
    (n₁ n N₂ : ℕ) (hn₁ : 1 ≤ n₁) (hθ : 4 * α₁ * n₁ ≤ 1) :
    ∑ i ∈ range n, vmin N₂ (α * ((n₁ : ℝ) + i) ^ 2) ≤
      (α₁ * (((n₁ : ℝ) + n) ^ 2 - (n₁ : ℝ) ^ 2) + 3) *
        (2 * N₂ + (1 / (2 * α₀ * n₁)) * (1 + Real.log (1 / (4 * α₀ * n₁)))) := by
  have hn₁r : (1 : ℝ) ≤ n₁ := by exact_mod_cast hn₁
  have hα : 0 < α := lt_of_lt_of_le hα₀ h0
  have hθ' : 2 * α * n₁ ≤ 1 / 2 := by nlinarith
  refine le_trans (vmin_quad_sum α hα n₁ n N₂ hn₁ hθ') ?_
  have hS : 0 ≤ ((n₁ : ℝ) + n) ^ 2 - (n₁ : ℝ) ^ 2 := by
    have : (0 : ℝ) ≤ n := by positivity
    nlinarith
  have hlog1 : 0 ≤ Real.log (1 / (2 * (2 * α * n₁))) := by
    apply Real.log_nonneg; rw [le_div_iff₀ (by positivity)]; linarith
  have hlog2 : Real.log (1 / (2 * (2 * α * n₁))) ≤ Real.log (1 / (4 * α₀ * n₁)) := by
    apply Real.log_le_log (by positivity)
    apply one_div_le_one_div_of_le (by positivity); nlinarith
  apply mul_le_mul (by nlinarith) _
    (add_nonneg (by positivity) (mul_nonneg (by positivity) (by linarith)))
    (add_nonneg (mul_nonneg (by linarith) hS) (by norm_num))
  have hinv : 1 / (2 * α * n₁) ≤ 1 / (2 * α₀ * n₁) :=
    one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have : (1 / (2 * α * n₁)) * (1 + Real.log (1 / (2 * (2 * α * n₁)))) ≤
      (1 / (2 * α₀ * n₁)) * (1 + Real.log (1 / (4 * α₀ * n₁))) :=
    mul_le_mul hinv (by linarith) (by linarith) (by positivity)
  linarith

/-- **Lemma `lem:quadA`(R3), the Weyl-sum bound for all of `𝒟`** (assembly of
`quadA_R3_inner`). Let `C₁ ⊆ [n₁, n₁+n)` (any set of `d₁`, `n₁ ≥ 1`), `C₂' ⊆ [a₂, a₂+N₂)` (any set
of `d̃₂`, `a₂ ≥ 1`), and `d̃₂'` running over `C₂ = {d̃₂' ∈ [a₂, a₂+N₂) : gcd(d̃₂', g) = 1}`. Let
`c ≥ 1`, `α₀ = c a₂/M`, `α₁ = c g (a₂+N₂)/M` and assume `4α₁n₁ ≤ 1` (the paper's
`θ₁ ≪ D₁'D̃₂H_ℰA/M₁' ≤ X^{-5δ} < 1/4`). Then
`|Σ_{d₁ ∈ C₁} Σ_{d̃₂ ∈ C₂'} Σ_{d̃₂' ∈ C₂} e(c d₁² d̃₂ d̃₂'/M)|
  ≤ |C₂'| τ(g) (α₁((n₁+n)² - n₁²) + 3)(2N₂ + (2α₀n₁)⁻¹(1 + log(1/(4α₀n₁))))`.
Proof: Möbius over `e | g` in `d̃₂'` (`norm_sum_coprime_le`, `sum_multiples_AP`), the geometric
series in `d̃₂'`, and the crossing sum in `d₁` (`vmin_quad_sum_unif`) with `α = c e d̃₂/M`. -/
theorem quadA_R3_weyl (g : ℕ) (hg : 1 ≤ g) (n₁ n : ℕ) (hn₁ : 1 ≤ n₁) (C₁ : Finset ℤ)
    (hC₁ : C₁ ⊆ Ico (n₁ : ℤ) (n₁ + n)) (a₂ N₂ : ℕ) (ha₂ : 1 ≤ a₂) (C₂' : Finset ℤ)
    (hC₂' : C₂' ⊆ Ico (a₂ : ℤ) (a₂ + N₂)) (c : ℤ) (hc : 1 ≤ c) (M : ℕ) (hM : 1 ≤ M)
    (hθ : 4 * ((c : ℝ) * g * (a₂ + N₂) / M) * n₁ ≤ 1) :
    ‖∑ d ∈ C₁, ∑ y ∈ C₂', ∑ y' ∈ (Ico (a₂ : ℤ) (a₂ + N₂)).filter (fun d => Int.gcd d g = 1),
        e (((c * d ^ 2 * y * y' : ℤ) : ℝ) / M)‖ ≤
      C₂'.card * (g.divisors.card *
        ((((c : ℝ) * g * (a₂ + N₂) / M) * (((n₁ : ℝ) + n) ^ 2 - (n₁ : ℝ) ^ 2) + 3) *
          (2 * N₂ + (1 / (2 * ((c : ℝ) * a₂ / M) * n₁)) *
            (1 + Real.log (1 / (4 * ((c : ℝ) * a₂ / M) * n₁)))))) := by
  set α₀ : ℝ := (c : ℝ) * a₂ / M
  set α₁ : ℝ := (c : ℝ) * g * (a₂ + N₂) / M
  set Bd : ℝ := (α₁ * (((n₁ : ℝ) + n) ^ 2 - (n₁ : ℝ) ^ 2) + 3) *
    (2 * N₂ + (1 / (2 * α₀ * n₁)) * (1 + Real.log (1 / (4 * α₀ * n₁))))
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hcr : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have ha₂r : (1 : ℝ) ≤ a₂ := by exact_mod_cast ha₂
  have hα₀ : 0 < α₀ := div_pos (mul_pos (by linarith) (by linarith)) hMr
  have hg0 : 0 < g := hg
  -- one (y, e) piece
  have hpiece : ∀ y ∈ C₂', ∀ q ∈ g.divisors,
      ∑ d ∈ C₁, vmin N₂ ((d : ℝ) ^ 2 * (((c * y * q : ℤ) : ℝ) / M)) ≤ Bd := by
    intro y hy q hq
    have hy' := mem_Ico.mp (hC₂' hy)
    have hq0 : 0 < q := Nat.pos_of_mem_divisors hq
    have hqg : (q : ℝ) ≤ g := by exact_mod_cast Nat.divisor_le hq
    set α : ℝ := ((c * y * q : ℤ) : ℝ) / M
    have hyr0 : (a₂ : ℝ) ≤ y := by exact_mod_cast hy'.1
    have hyr1 : (y : ℝ) ≤ a₂ + N₂ := by
      have : y < a₂ + N₂ := hy'.2
      have : (y : ℝ) < a₂ + N₂ := by exact_mod_cast this
      linarith
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq0
    have h0 : α₀ ≤ α := by
      simp only [α, α₀]; push_cast
      apply div_le_div_of_nonneg_right _ hMr.le
      have : (c : ℝ) * a₂ ≤ c * y := mul_le_mul_of_nonneg_left hyr0 (by linarith)
      have : (0 : ℝ) ≤ c * y := by nlinarith
      nlinarith
    have h1 : α ≤ α₁ := by
      simp only [α, α₁]; push_cast
      apply div_le_div_of_nonneg_right _ hMr.le
      have hy0 : (0 : ℝ) ≤ y := by linarith
      calc (c : ℝ) * y * q ≤ c * y * g := by gcongr
        _ = c * g * y := by ring
        _ ≤ c * g * (a₂ + N₂) := by gcongr
    have hext : ∑ d ∈ C₁, vmin N₂ ((d : ℝ) ^ 2 * α) ≤
        ∑ d ∈ Ico (n₁ : ℤ) (n₁ + n), vmin N₂ ((d : ℝ) ^ 2 * α) :=
      sum_le_sum_of_subset_of_nonneg hC₁ (fun d _ _ => vmin_nonneg _ _ (by positivity))
    refine le_trans hext ?_
    rw [sum_Ico_int_eq_range]
    have := vmin_quad_sum_unif α α₀ α₁ hα₀ h0 h1 n₁ n N₂ hn₁ hθ
    refine le_trans (le_of_eq (sum_congr rfl fun i _ => ?_)) this
    congr 1; push_cast; ring
  -- inner sum over y' for fixed (d, y)
  have hinner : ∀ d ∈ C₁, ∀ y ∈ C₂',
      ‖∑ y' ∈ (Ico (a₂ : ℤ) (a₂ + N₂)).filter (fun d => Int.gcd d g = 1),
        e (((c * d ^ 2 * y * y' : ℤ) : ℝ) / M)‖ ≤
      ∑ q ∈ g.divisors, vmin N₂ ((d : ℝ) ^ 2 * (((c * y * q : ℤ) : ℝ) / M)) := by
    intro d _ y _
    refine le_trans (norm_sum_coprime_le g hg0 _ _) (sum_le_sum fun q hq => ?_)
    have hq0 : 0 < q := Nat.pos_of_mem_divisors hq
    obtain ⟨lo, m, hm, hAP⟩ := sum_multiples_AP (a₂ : ℤ) N₂ q hq0
    rw [hAP]
    have : ∀ k : ℕ, e (((c * d ^ 2 * y * (q * (lo + k)) : ℤ) : ℝ) / M) =
        e (((lo : ℝ) + k) * ((d : ℝ) ^ 2 * (((c * y * q : ℤ) : ℝ) / M))) := by
      intro k; congr 1; push_cast; ring
    simp_rw [this]
    exact le_trans (norm_geom_vmin lo m _) (vmin_mono _ (by exact_mod_cast hm))
  calc ‖∑ d ∈ C₁, ∑ y ∈ C₂', ∑ y' ∈ (Ico (a₂ : ℤ) (a₂ + N₂)).filter (fun d => Int.gcd d g = 1),
        e (((c * d ^ 2 * y * y' : ℤ) : ℝ) / M)‖
      = ‖∑ y ∈ C₂', ∑ d ∈ C₁, ∑ y' ∈ (Ico (a₂ : ℤ) (a₂ + N₂)).filter
          (fun d => Int.gcd d g = 1), e (((c * d ^ 2 * y * y' : ℤ) : ℝ) / M)‖ := by rw [sum_comm]
    _ ≤ ∑ y ∈ C₂', ∑ d ∈ C₁, ‖∑ y' ∈ (Ico (a₂ : ℤ) (a₂ + N₂)).filter
          (fun d => Int.gcd d g = 1), e (((c * d ^ 2 * y * y' : ℤ) : ℝ) / M)‖ := by
        refine le_trans (norm_sum_le _ _) (sum_le_sum fun y _ => norm_sum_le _ _)
    _ ≤ ∑ y ∈ C₂', ∑ d ∈ C₁, ∑ q ∈ g.divisors,
          vmin N₂ ((d : ℝ) ^ 2 * (((c * y * q : ℤ) : ℝ) / M)) :=
        sum_le_sum fun y hy => sum_le_sum fun d hd => hinner d hd y hy
    _ = ∑ y ∈ C₂', ∑ q ∈ g.divisors, ∑ d ∈ C₁,
          vmin N₂ ((d : ℝ) ^ 2 * (((c * y * q : ℤ) : ℝ) / M)) :=
        sum_congr rfl fun y _ => sum_comm
    _ ≤ ∑ _y ∈ C₂', ∑ _q ∈ g.divisors, Bd :=
        sum_le_sum fun y hy => sum_le_sum fun q hq => hpiece y hy q hq
    _ = _ := by rw [sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]

open scoped Classical in
/-- **Lemma `lem:quadA`(R3), the count** on `𝒟 = C₁ × C₂ × C₂`, `C₂ = {d̃₂ ∈ [a₂, a₂+N₂) :
gcd(d̃₂, g) = 1}`, `C₁ ⊆ [n₁, n₁+n)`, with `1 ≤ A`, `H ≥ 1`, `α₀ = A a₂/M`,
`α₁ = HAg(a₂+N₂)/M`, `4α₁n₁ ≤ 1`:
`#{‖A d₁² d̃₂ d̃₂'/M‖ ≤ Δ} ≤ |𝒟|(2Δ + 8/(H+1)) + 2B(1 + log H)`, with
`B = N₂ τ(g)(α₁((n₁+n)² - n₁²) + 3)(2N₂ + (2α₀n₁)⁻¹(1 + log(1/(4α₀n₁))))`.
Normalized by `|𝒟| ≍_g n N₂²` (`n ≍ n₁ ≍ D₁'`, `N₂ ≍ a₂ ≍ D̃₂`), `B/|𝒟| ≪_g
D₁'D̃₂HA/M + 1/D₁' + (log M)/D̃₂ + M log M/(D₁'²D̃₂²)`, the paper's four terms. The frequency
`α = hAe d̃₂/M` uses only `α ≥ α₀` (`h, e ≥ 1`), so `gcd(A, M) = 1` is not needed here. -/
theorem quadA_R3_count (g : ℕ) (hg : 1 ≤ g) (n₁ n : ℕ) (hn₁ : 1 ≤ n₁) (C₁ : Finset ℤ)
    (hC₁ : C₁ ⊆ Ico (n₁ : ℤ) (n₁ + n)) (a₂ N₂ : ℕ) (ha₂ : 1 ≤ a₂) (A : ℤ) (hA : 1 ≤ A)
    (M H : ℕ) (hM : 1 ≤ M) (hH : 1 ≤ H) (Δ : ℝ) (hΔ : 0 ≤ Δ)
    (hθ : 4 * ((H * A : ℝ) * g * (a₂ + N₂) / M) * n₁ ≤ 1) :
    (((C₁ ×ˢ ((Ico (a₂ : ℤ) (a₂ + N₂)).filter (fun d => Int.gcd d g = 1) ×ˢ
        (Ico (a₂ : ℤ) (a₂ + N₂)).filter (fun d => Int.gcd d g = 1))).filter
          fun p : ℤ × (ℤ × ℤ) => nearInt Δ (((A * p.1 ^ 2 * (p.2.1 * p.2.2) : ℤ) : ℝ) / M)).card : ℝ) ≤
      ((C₁ ×ˢ ((Ico (a₂ : ℤ) (a₂ + N₂)).filter (fun d => Int.gcd d g = 1) ×ˢ
        (Ico (a₂ : ℤ) (a₂ + N₂)).filter (fun d => Int.gcd d g = 1))).card : ℝ) *
          (2 * Δ + 8 / (H + 1)) +
        2 * (N₂ * (g.divisors.card *
          ((((H * A : ℝ)) * g * (a₂ + N₂) / M) * (((n₁ : ℝ) + n) ^ 2 - (n₁ : ℝ) ^ 2) + 3) *
            (2 * N₂ + (1 / (2 * ((A : ℝ) * a₂ / M) * n₁)) *
              (1 + Real.log (1 / (4 * ((A : ℝ) * a₂ / M) * n₁)))))) * (1 + Real.log H) := by
  set C₂ := (Ico (a₂ : ℤ) (a₂ + N₂)).filter (fun d => Int.gcd d g = 1)
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hAr : (1 : ℝ) ≤ A := by exact_mod_cast hA
  have ha₂r : (1 : ℝ) ≤ a₂ := by exact_mod_cast ha₂
  have hn₁r : (1 : ℝ) ≤ n₁ := by exact_mod_cast hn₁
  have hHr : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hS : 0 ≤ ((n₁ : ℝ) + n) ^ 2 - (n₁ : ℝ) ^ 2 := by
    have : (0 : ℝ) ≤ n := by positivity
    nlinarith
  have hlog0 : 0 ≤ Real.log (1 / (4 * ((A : ℝ) * a₂ / M) * n₁)) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ (by positivity), one_mul]
    have : (A : ℝ) * a₂ / M ≤ (H * A : ℝ) * g * (a₂ + N₂) / M := by
      apply div_le_div_of_nonneg_right _ hMr.le
      have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast hg
      have : (A : ℝ) * a₂ ≤ A * (a₂ + N₂) := by
        apply mul_le_mul_of_nonneg_left _ (by linarith); have : (0:ℝ) ≤ N₂ := by positivity
        linarith
      have h2 : (A : ℝ) * (a₂ + N₂) ≤ (H * A) * g * (a₂ + N₂) := by
        have h0 : (0 : ℝ) ≤ A * (a₂ + N₂) := by positivity
        have hHg : (1 : ℝ) ≤ H * g := by nlinarith
        have := mul_le_mul_of_nonneg_right hHg h0
        calc (A : ℝ) * (a₂ + N₂) = 1 * (A * (a₂ + N₂)) := by ring
          _ ≤ H * g * (A * (a₂ + N₂)) := this
          _ = _ := by ring
      linarith
    nlinarith
  refine et_finset_B _ _ Δ hΔ H hH _ (by positivity) ?_
  intro h hh
  have hh1 : 1 ≤ h := (mem_Icc.mp hh).1
  have hhH : (h : ℝ) ≤ H := by exact_mod_cast (mem_Icc.mp hh).2
  have hh1r : (1 : ℝ) ≤ h := by exact_mod_cast hh1
  have hsum : ∑ p ∈ C₁ ×ˢ (C₂ ×ˢ C₂), e (h * (((A * p.1 ^ 2 * (p.2.1 * p.2.2) : ℤ) : ℝ) / M)) =
      ∑ d ∈ C₁, ∑ y ∈ C₂, ∑ y' ∈ C₂, e (((((h : ℤ) * A) * d ^ 2 * y * y' : ℤ) : ℝ) / M) := by
    rw [sum_product]
    refine sum_congr rfl fun d _ => ?_
    rw [sum_product]
    refine sum_congr rfl fun y _ => sum_congr rfl fun y' _ => ?_
    congr 1; push_cast; ring
  rw [hsum]
  have hc : (1 : ℤ) ≤ (h : ℤ) * A := by
    have : (1 : ℤ) ≤ h := by exact_mod_cast hh1
    nlinarith
  have hθ' : 4 * ((((h : ℤ) * A : ℤ) : ℝ) * g * (a₂ + N₂) / M) * n₁ ≤ 1 := by
    refine le_trans ?_ hθ
    push_cast
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply div_le_div_of_nonneg_right _ hMr.le
    have : (0 : ℝ) ≤ g * (a₂ + N₂) := by positivity
    have : (h : ℝ) * A ≤ H * A := mul_le_mul_of_nonneg_right hhH (by linarith)
    nlinarith
  have hC₂' : C₂ ⊆ Ico (a₂ : ℤ) (a₂ + N₂) := filter_subset _ _
  refine le_trans (quadA_R3_weyl g hg n₁ n hn₁ C₁ hC₁ a₂ N₂ ha₂ C₂ hC₂' _ hc M hM hθ') ?_
  have hcard : (C₂.card : ℝ) ≤ N₂ := by
    have : C₂.card ≤ N₂ := le_trans (card_filter_le _ _) (by simp)
    exact_mod_cast this
  push_cast
  have hα0 : (A : ℝ) * a₂ / M ≤ (h : ℝ) * A * a₂ / M := by
    apply div_le_div_of_nonneg_right _ hMr.le
    have : (0 : ℝ) ≤ A * a₂ := by positivity
    nlinarith
  have hα1 : (h : ℝ) * A * g * (a₂ + N₂) / M ≤ (H * A : ℝ) * g * (a₂ + N₂) / M := by
    apply div_le_div_of_nonneg_right _ hMr.le
    have : (0 : ℝ) ≤ g * (a₂ + N₂) := by positivity
    have : (h : ℝ) * A ≤ H * A := mul_le_mul_of_nonneg_right hhH (by linarith)
    nlinarith
  have hpos0 : 0 < (A : ℝ) * a₂ / M := by positivity
  have hinv : 1 / (2 * ((h : ℝ) * A * a₂ / M) * n₁) ≤ 1 / (2 * ((A : ℝ) * a₂ / M) * n₁) :=
    one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have hlogle : Real.log (1 / (4 * ((h : ℝ) * A * a₂ / M) * n₁)) ≤
      Real.log (1 / (4 * ((A : ℝ) * a₂ / M) * n₁)) := by
    apply Real.log_le_log
    · have : 0 < (h : ℝ) * A * a₂ / M := by positivity
      positivity
    · apply one_div_le_one_div_of_le (by positivity); nlinarith
  have hlogh0 : 0 ≤ 1 + Real.log (1 / (4 * ((h : ℝ) * A * a₂ / M) * n₁)) := by
    have hθh : 4 * ((h : ℝ) * A * a₂ / M) * n₁ ≤ 1 := by
      refine le_trans ?_ hθ
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      refine le_trans ?_ hα1
      apply div_le_div_of_nonneg_right _ hMr.le
      have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast hg
      have : (h : ℝ) * A * a₂ ≤ h * A * (a₂ + N₂) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity); have : (0:ℝ) ≤ N₂ := by positivity
        linarith
      have : (0 : ℝ) ≤ h * A * (a₂ + N₂) := by positivity
      nlinarith
    have : 0 ≤ Real.log (1 / (4 * ((h : ℝ) * A * a₂ / M) * n₁)) := by
      apply Real.log_nonneg
      have : 0 < (h : ℝ) * A * a₂ / M := by positivity
      rw [le_div_iff₀ (by positivity)]; linarith
    linarith
  have hB1 : (h : ℝ) * A * g * (a₂ + N₂) / M * (((n₁ : ℝ) + n) ^ 2 - (n₁ : ℝ) ^ 2) + 3 ≤
      (H * A : ℝ) * g * (a₂ + N₂) / M * (((n₁ : ℝ) + n) ^ 2 - (n₁ : ℝ) ^ 2) + 3 := by
    gcongr
  have hB2 : 2 * (N₂ : ℝ) + 1 / (2 * ((h : ℝ) * A * a₂ / M) * n₁) *
        (1 + Real.log (1 / (4 * ((h : ℝ) * A * a₂ / M) * n₁))) ≤
      2 * N₂ + 1 / (2 * ((A : ℝ) * a₂ / M) * n₁) *
        (1 + Real.log (1 / (4 * ((A : ℝ) * a₂ / M) * n₁))) := by
    have := mul_le_mul hinv (by linarith : 1 + Real.log (1 / (4 * ((h : ℝ) * A * a₂ / M) * n₁)) ≤
      1 + Real.log (1 / (4 * ((A : ℝ) * a₂ / M) * n₁))) hlogh0 (by positivity)
    linarith
  have hB1' : 0 ≤ (h : ℝ) * A * g * (a₂ + N₂) / M * (((n₁ : ℝ) + n) ^ 2 - (n₁ : ℝ) ^ 2) + 3 := by
    positivity
  have hB2' : 0 ≤ 2 * (N₂ : ℝ) + 1 / (2 * ((h : ℝ) * A * a₂ / M) * n₁) *
        (1 + Real.log (1 / (4 * ((h : ℝ) * A * a₂ / M) * n₁))) := by
    have : 0 < (h : ℝ) * A * a₂ / M := by positivity
    positivity
  have hprod := mul_le_mul hB1 hB2 hB2' (by linarith)
  have hτ : (0 : ℝ) ≤ g.divisors.card := by positivity
  calc (C₂.card : ℝ) * (g.divisors.card * (((h : ℝ) * A * g * (a₂ + N₂) / M *
        (((n₁ : ℝ) + n) ^ 2 - (n₁ : ℝ) ^ 2) + 3) * (2 * N₂ + 1 / (2 * ((h : ℝ) * A * a₂ / M) * n₁) *
          (1 + Real.log (1 / (4 * ((h : ℝ) * A * a₂ / M) * n₁))))))
      ≤ (N₂ : ℝ) * (g.divisors.card * (((H * A : ℝ) * g * (a₂ + N₂) / M *
        (((n₁ : ℝ) + n) ^ 2 - (n₁ : ℝ) ^ 2) + 3) * (2 * N₂ + 1 / (2 * ((A : ℝ) * a₂ / M) * n₁) *
          (1 + Real.log (1 / (4 * ((A : ℝ) * a₂ / M) * n₁)))))) := by
        apply mul_le_mul hcard (mul_le_mul_of_nonneg_left hprod hτ) (by positivity) (by positivity)
    _ = _ := by ring


/-! ## Part 3. Lemma quadC (R2) from `M₁' ≥ g X^{10δ}` (the paper's range) -/

open scoped Classical in
/-- **Lemma `lem:quadC`(R2) with the paper's lower end `M₁' ≥ gX^{10δ}`** (fixed `d₁`). As in the
paper, only `d̃₂'` is Möbius-inverted; the condition on `d̃₂` is dropped by positivity, so `C₁` is
any subset of `[a, a+N)`. Let `C₂ = {d̃₂' ∈ [a', a'+N) : gcd(d̃₂', g) = 1}`, `a₀ = A d₁²` with
`gcd(a₀, M) = 1`, `H ≤ Q`, `gQ² ≤ M`, `Q ≤ N`, `MQ ≤ N²`. Then
`#{(d̃₂, d̃₂') ∈ C₁ × C₂ : ‖a₀d̃₂d̃₂'/M‖ ≤ Δ} ≤ |C₁ × C₂|(2Δ + 8/(H+1)) + 2τ(g)N²(4 + 2 log M)(1 + log H)/Q`.
Compared with `D11Quadrants2.quadC_R2_coprime` this needs `gQ² ≤ M` instead of `g²Q² ≤ M`, and
has `τ(g)` instead of `τ(g)²`. -/
theorem quadC_R2_single (g : ℕ) (hg : 1 ≤ g) (a₀ a a' : ℤ) (M N H : ℕ) (hM : 1 ≤ M)
    (hN : 1 ≤ N) (hH : 1 ≤ H) (hcop : IsCoprime a₀ (M : ℤ)) (C₁ : Finset ℤ)
    (hC₁ : C₁ ⊆ Ico a (a + N)) (Δ Q : ℝ) (hΔ : 0 ≤ Δ) (hQ1 : 1 ≤ Q) (hHQ : (H : ℝ) ≤ Q)
    (hQM : (g : ℝ) * Q ^ 2 ≤ M) (hQN : Q ≤ N) (hMN : (M : ℝ) * Q ≤ N ^ 2) :
    (((C₁ ×ˢ (Ico a' (a' + N)).filter (fun d => Int.gcd d g = 1)).filter fun p : ℤ × ℤ =>
          nearInt Δ (((a₀ * p.1 * p.2 : ℤ) : ℝ) / M)).card : ℝ) ≤
      ((C₁ ×ˢ (Ico a' (a' + N)).filter (fun d => Int.gcd d g = 1)).card : ℝ) *
          (2 * Δ + 8 / (H + 1)) +
        2 * ((g.divisors.card : ℝ) * ((N : ℝ) ^ 2 * ((4 + 2 * Real.log M) / Q))) *
          (1 + Real.log H) := by
  have hQ0 : 0 < Q := by linarith
  have hg0 : 0 < g := hg
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  set V := (N : ℝ) ^ 2 * ((4 + 2 * Real.log M) / Q) with hV
  have hV0 : 0 ≤ V := by
    have : 0 ≤ Real.log M := Real.log_nonneg hMr
    positivity
  refine et_finset_B _ _ Δ hΔ H hH _ (by positivity) ?_
  intro h hh
  have hh1 : 1 ≤ h := (mem_Icc.mp hh).1
  have hhH : (h : ℝ) ≤ H := by exact_mod_cast (mem_Icc.mp hh).2
  set C₂ := (Ico a' (a' + N)).filter (fun d => Int.gcd d g = 1)
  have hsum : ∑ p ∈ C₁ ×ˢ C₂, e (h * (((a₀ * p.1 * p.2 : ℤ) : ℝ) / M)) =
      ∑ y ∈ C₁, ∑ y' ∈ C₂, e (((((h : ℤ) * a₀) * y * y' : ℤ) : ℝ) / M) := by
    rw [sum_product]
    refine sum_congr rfl fun y _ => sum_congr rfl fun y' _ => ?_
    congr 1; push_cast; ring
  rw [hsum]
  -- inner Möbius + geometric series
  have hinner : ∀ y ∈ C₁, ‖∑ y' ∈ C₂, e (((((h : ℤ) * a₀) * y * y' : ℤ) : ℝ) / M)‖ ≤
      ∑ q ∈ g.divisors, vmin N (((((h : ℤ) * a₀ * q) * y : ℤ) : ℝ) / M) := by
    intro y _
    refine le_trans (norm_sum_coprime_le g hg0 _ _) (sum_le_sum fun q hq => ?_)
    have hq0 : 0 < q := Nat.pos_of_mem_divisors hq
    obtain ⟨lo, m, hm, hAP⟩ := sum_multiples_AP a' N q hq0
    rw [hAP]
    have : ∀ k : ℕ, e (((((h : ℤ) * a₀) * y * (q * (lo + k)) : ℤ) : ℝ) / M) =
        e (((lo : ℝ) + k) * (((((h : ℤ) * a₀ * q) * y : ℤ) : ℝ) / M)) := by
      intro k; congr 1; push_cast; ring
    simp_rw [this]
    exact le_trans (norm_geom_vmin lo m _) (vmin_mono _ (by exact_mod_cast hm))
  -- one Möbius piece, summed over y
  have hpiece : ∀ q ∈ g.divisors,
      ∑ y ∈ C₁, vmin N (((((h : ℤ) * a₀ * q) * y : ℤ) : ℝ) / M) ≤ V := by
    intro q hq
    have hq0 : 0 < q := Nat.pos_of_mem_divisors hq
    have hqg : (q : ℝ) ≤ g := by exact_mod_cast Nat.divisor_le hq
    set c : ℤ := (h : ℤ) * a₀ * q
    have hext : ∑ y ∈ C₁, vmin N (((c * y : ℤ) : ℝ) / M) ≤
        ∑ y ∈ Ico a (a + N), vmin N (((c * y : ℤ) : ℝ) / M) :=
      sum_le_sum_of_subset_of_nonneg hC₁ (fun y _ _ => vmin_nonneg _ _ (by positivity))
    refine le_trans hext ?_
    rw [sum_Ico_int_eq_range]
    obtain ⟨hM1, hcop', hMM, hid⟩ := gcd_reduce c M hM
    simp_rw [hid]
    refine le_trans (sum_vmin_linear _ a _ hM1 hcop' N N (by positivity)) ?_
    have hG1 : (1 : ℝ) ≤ (Int.gcd c M : ℕ) := by
      have : 0 < Int.gcd c M :=
        Int.gcd_pos_of_ne_zero_right _ (by exact_mod_cast (show M ≠ 0 by omega))
      exact_mod_cast this
    have hGH : ((Int.gcd c M : ℕ) : ℝ) ≤ H * g := by
      have hpos : (0 : ℤ) < (h : ℤ) * q := by
        have : (1 : ℤ) ≤ h := by exact_mod_cast hh1
        have : (1 : ℤ) ≤ q := by exact_mod_cast hq0
        positivity
      have hc' : c = ((h : ℤ) * q) * a₀ := by simp only [c]; ring
      have h1 := gcd_mul_coprime_le ((h : ℤ) * q) a₀ M hpos hcop
      rw [← hc'] at h1
      have h2 : ((Int.gcd c M : ℕ) : ℝ) ≤ (h : ℝ) * q := by exact_mod_cast h1
      have h3 : (h : ℝ) * q ≤ H * g := mul_le_mul hhH hqg (by positivity) (by positivity)
      linarith
    have hHM : H * (g : ℝ) * Q ≤ M := by
      have : (H : ℝ) * Q ≤ Q * Q := mul_le_mul_of_nonneg_right hHQ hQ0.le
      have hg' : (0 : ℝ) ≤ g := by positivity
      nlinarith
    exact quadC_alg N M _ _ _ Q hNr (by exact_mod_cast hM1) (by exact_mod_cast hMM) hG1 hGH hQ1
      hHM hQN hMN
  calc ‖∑ y ∈ C₁, ∑ y' ∈ C₂, e (((((h : ℤ) * a₀) * y * y' : ℤ) : ℝ) / M)‖
      ≤ ∑ y ∈ C₁, ‖∑ y' ∈ C₂, e (((((h : ℤ) * a₀) * y * y' : ℤ) : ℝ) / M)‖ := norm_sum_le _ _
    _ ≤ ∑ y ∈ C₁, ∑ q ∈ g.divisors, vmin N (((((h : ℤ) * a₀ * q) * y : ℤ) : ℝ) / M) :=
        sum_le_sum hinner
    _ = ∑ q ∈ g.divisors, ∑ y ∈ C₁, vmin N (((((h : ℤ) * a₀ * q) * y : ℤ) : ℝ) / M) := sum_comm
    _ ≤ ∑ _q ∈ g.divisors, V := sum_le_sum hpiece
    _ = (g.divisors.card : ℝ) * V := by rw [sum_const, nsmul_eq_mul]

open scoped Classical in
/-- **Lemma `lem:quadC`(R2) in the paper's exponents, from `M₁' ≥ gX^{10δ}`.** `X ≥ 1`,
`Q = X^{5δ}` with `H ≤ Q ≤ H + 1`, `Δ = Δ_A = X^{-59δ}`, `M ≥ X^{μ}` with `μ ≥ 10δ + c` and
`g ≤ X^{c}` (so `M₁' ≥ gX^{10δ}` is the case `X^c = g`), `N ≥ X^t` with `t ≥ 5δ`,
`M ≤ X^{2t - 5δ}`. Then the bad count is `≤ X^{-5δ}(10|C₁ × C₂| + 2τ(g)N²(4 + 2 log M)(1 + log H))`. -/
theorem quadC_R2_single_rpow (g : ℕ) (hg : 1 ≤ g) (a₀ a a' : ℤ) (M N H : ℕ) (hM : 1 ≤ M)
    (hN : 1 ≤ N) (hH : 1 ≤ H) (hcop : IsCoprime a₀ (M : ℤ)) (C₁ : Finset ℤ)
    (hC₁ : C₁ ⊆ Ico a (a + N)) {X δ mu c t : ℝ} (hX : 1 ≤ X)
    (hδ : 0 < δ) (hHQ : (H : ℝ) ≤ X ^ (5 * δ)) (hQH : X ^ (5 * δ) ≤ H + 1)
    (hμ : 10 * δ + c ≤ mu) (hXg : (g : ℝ) ≤ X ^ c) (hμM : X ^ mu ≤ M) (ht : 5 * δ ≤ t)
    (htN : X ^ t ≤ N) (hMt : (M : ℝ) ≤ X ^ (2 * t - 5 * δ)) :
    (((C₁ ×ˢ (Ico a' (a' + N)).filter (fun d => Int.gcd d g = 1)).filter fun p : ℤ × ℤ =>
          nearInt (X ^ (-59 * δ)) (((a₀ * p.1 * p.2 : ℤ) : ℝ) / M)).card : ℝ) ≤
      ((C₁ ×ˢ (Ico a' (a' + N)).filter (fun d => Int.gcd d g = 1)).card : ℝ) *
          (10 / X ^ (5 * δ)) +
        2 * ((g.divisors.card : ℝ) * ((N : ℝ) ^ 2 * ((4 + 2 * Real.log M) / X ^ (5 * δ)))) *
          (1 + Real.log H) := by
  have hX0 : 0 < X := by linarith
  set Q := X ^ (5 * δ) with hQ
  have hQ1 : 1 ≤ Q := Real.one_le_rpow hX (by linarith)
  have hQ0 : 0 < Q := by linarith
  have hΔ : X ^ (-59 * δ) ≤ 1 / Q := by
    rw [hQ, one_div, ← Real.rpow_neg hX0.le]
    exact Real.rpow_le_rpow_of_exponent_le hX (by linarith)
  have hQM : (g : ℝ) * Q ^ 2 ≤ M := by
    calc (g : ℝ) * Q ^ 2 ≤ X ^ c * Q ^ 2 := mul_le_mul_of_nonneg_right hXg (by positivity)
      _ = X ^ (10 * δ + c) := by
          rw [hQ, rpow_pow_nat hX0, ← Real.rpow_add hX0]; push_cast; ring_nf
      _ ≤ X ^ mu := Real.rpow_le_rpow_of_exponent_le hX hμ
      _ ≤ M := hμM
  have hQN : Q ≤ N := le_trans (Real.rpow_le_rpow_of_exponent_le hX ht) htN
  have hMN : (M : ℝ) * Q ≤ N ^ 2 := by
    calc (M : ℝ) * Q ≤ X ^ (2 * t - 5 * δ) * Q := mul_le_mul_of_nonneg_right hMt hQ0.le
      _ = (X ^ t) ^ 2 := by
          rw [hQ, rpow_pow_nat hX0, ← Real.rpow_add hX0]; push_cast; ring_nf
      _ ≤ (N : ℝ) ^ 2 := by gcongr
  have key := quadC_R2_single g hg a₀ a a' M N H hM hN hH hcop C₁ hC₁ (X ^ (-59 * δ)) Q
    (by positivity) hQ1 hHQ hQM hQN hMN
  have hft := first_terms_le H hQ0 hΔ hQH
  refine le_trans key ?_
  gcongr


/-! ## Part 4. The multiplicity sum `Σ_Y r(Y)²` -/

/-- `Σ_{n ≤ K} τ(n) ≤ K(1 + log K)`. -/
theorem sum_card_divisors_le (K : ℕ) (hK : 1 ≤ K) :
    ∑ n ∈ Ioc 0 K, (n.divisors.card : ℝ) ≤ K * (1 + Real.log K) := by
  classical
  have h1 : ∀ n ∈ Ioc 0 K, n.divisors = (Ioc 0 K).filter (· ∣ n) := by
    intro n hn
    rw [mem_Ioc] at hn
    ext d
    simp only [Nat.mem_divisors, mem_filter, mem_Ioc]
    constructor
    · rintro ⟨hd, -⟩
      have := Nat.le_of_dvd hn.1 hd
      have : 0 < d := Nat.pos_of_dvd_of_pos hd hn.1
      exact ⟨⟨this, by omega⟩, hd⟩
    · rintro ⟨-, hd⟩; exact ⟨hd, by omega⟩
  have h2 : ∑ n ∈ Ioc 0 K, (n.divisors.card : ℝ) = ∑ d ∈ Ioc 0 K, ((K / d : ℕ) : ℝ) := by
    rw [sum_congr rfl (fun n hn => by rw [h1 n hn])]
    simp_rw [card_filter]
    push_cast
    rw [sum_comm]
    refine sum_congr rfl fun d _ => ?_
    rw [← Nat.Ioc_filter_dvd_card_eq_div, card_filter]; push_cast; rfl
  rw [h2]
  have h3 : ∀ d ∈ Ioc 0 K, ((K / d : ℕ) : ℝ) ≤ K * (1 / d) := by
    intro d _
    rw [mul_one_div]; exact Nat.cast_div_le
  refine le_trans (sum_le_sum h3) ?_
  rw [← mul_sum]
  have hI : Ioc 0 K = Icc 1 K := by ext d; simp only [mem_Ioc, mem_Icc]; omega
  rw [hI]
  exact mul_le_mul_of_nonneg_left (sum_inv_le_one_add_log K hK) (by positivity)

/-- **The multiplicity sum**: for `C ⊆ [a, a+N)` with `a ≥ 1`, `K = a + N`,
`Σ_Y r(Y)² = #{y₁y₁' = y₂y₂'} ≤ (Σ_{n ≤ K} τ(n))² ≤ K²(1 + log K)²`.
Injection `(y₁, y₁', y₂, y₂') ↦ (y₁, y₁', G, y₂/G)`, `G = gcd(y₁, y₂)`, with `y₂/G | y₁'`.
This is the paper's `Σ r(Y)² ≪ D̃₂²(log X)³` (with `(log)²`). -/
theorem prodEnergy_le (a : ℤ) (ha : 1 ≤ a) (N : ℕ) (C : Finset ℤ) (hC : C ⊆ Ico a (a + N)) :
    (prodEnergy C : ℝ) ≤ ((a + N : ℤ) : ℝ) ^ 2 * (1 + Real.log ((a + N : ℤ) : ℝ)) ^ 2 := by
  classical
  set K : ℕ := (a + N).toNat
  have hK : ((K : ℕ) : ℤ) = a + N := Int.toNat_of_nonneg (by omega)
  have hK1 : 1 ≤ K := by omega
  have hpos : ∀ y ∈ C, 1 ≤ y ∧ y < a + N := by
    intro y hy; have := mem_Ico.mp (hC hy); omega
  set T : Finset (Σ _ : ℕ × ℕ, ℕ × ℕ) :=
    (Ioc 0 K ×ˢ Ioc 0 K).sigma (fun p => p.1.divisors ×ˢ p.2.divisors)
  set P := ((C ×ˢ C) ×ˢ (C ×ˢ C)).filter
    (fun p : (ℤ × ℤ) × (ℤ × ℤ) => p.1.1 * p.1.2 = p.2.1 * p.2.2)
  let φ : (ℤ × ℤ) × (ℤ × ℤ) → (Σ _ : ℕ × ℕ, ℕ × ℕ) := fun q =>
    ⟨(q.1.1.toNat, q.1.2.toNat), (Nat.gcd q.1.1.toNat q.2.1.toNat,
      q.2.1.toNat / Nat.gcd q.1.1.toNat q.2.1.toNat)⟩
  have hmemP : ∀ q ∈ P, (1 ≤ q.1.1 ∧ q.1.1 < a + N) ∧ (1 ≤ q.1.2 ∧ q.1.2 < a + N) ∧
      (1 ≤ q.2.1 ∧ q.2.1 < a + N) ∧ (1 ≤ q.2.2 ∧ q.2.2 < a + N) ∧
      q.1.1 * q.1.2 = q.2.1 * q.2.2 := by
    intro q hq
    simp only [P, mem_filter, mem_product] at hq
    exact ⟨hpos _ hq.1.1.1, hpos _ hq.1.1.2, hpos _ hq.1.2.1, hpos _ hq.1.2.2, hq.2⟩
  -- natural-number form of the equation
  have hnat : ∀ q ∈ P, q.1.1.toNat * q.1.2.toNat = q.2.1.toNat * q.2.2.toNat := by
    intro q hq
    obtain ⟨h1, h2, h3, h4, h5⟩ := hmemP q hq
    have : ((q.1.1.toNat * q.1.2.toNat : ℕ) : ℤ) = ((q.2.1.toNat * q.2.2.toNat : ℕ) : ℤ) := by
      push_cast
      rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega),
        Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]
      exact h5
    exact_mod_cast this
  have hcard : P.card ≤ T.card := by
    refine card_le_card_of_injOn φ ?_ ?_
    · intro q hq
      rw [mem_coe] at hq
      obtain ⟨h1, h2, h3, h4, h5⟩ := hmemP q hq
      have hn := hnat q hq
      set m := q.1.1.toNat; set m' := q.1.2.toNat; set k := q.2.1.toNat; set k' := q.2.2.toNat
      have hm0 : 0 < m := by omega
      have hm'0 : 0 < m' := by omega
      have hk0 : 0 < k := by omega
      rw [mem_coe]
      simp only [T, φ, mem_sigma, mem_product, mem_Ioc, Nat.mem_divisors]
      refine ⟨⟨⟨hm0, by omega⟩, hm'0, by omega⟩, ⟨Nat.gcd_dvd_left _ _, by omega⟩, ?_, by omega⟩
      -- k/G ∣ m'
      have hG : 0 < Nat.gcd m k := Nat.gcd_pos_of_pos_left _ hm0
      have hcop := Nat.coprime_div_gcd_div_gcd (m := m) (n := k) hG
      have hm : m = m / Nat.gcd m k * Nat.gcd m k := (Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)).symm
      have hkk : k = k / Nat.gcd m k * Nat.gcd m k :=
        (Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)).symm
      have heq : (m / Nat.gcd m k) * m' = (k / Nat.gcd m k) * k' := by
        have : (m / Nat.gcd m k) * m' * Nat.gcd m k = (k / Nat.gcd m k) * k' * Nat.gcd m k := by
          calc (m / Nat.gcd m k) * m' * Nat.gcd m k = (m / Nat.gcd m k * Nat.gcd m k) * m' := by ring
            _ = m * m' := by rw [← hm]
            _ = k * k' := hn
            _ = (k / Nat.gcd m k * Nat.gcd m k) * k' := by rw [← hkk]
            _ = _ := by ring
        exact Nat.eq_of_mul_eq_mul_right hG this
      have hdvd : k / Nat.gcd m k ∣ (m / Nat.gcd m k) * m' := ⟨k', heq⟩
      exact hcop.symm.dvd_of_dvd_mul_left hdvd
    · intro q hq r hr hqr
      rw [mem_coe] at hq hr
      obtain ⟨q1, q2, q3, q4, q5⟩ := hmemP q hq
      obtain ⟨r1, r2, r3, r4, r5⟩ := hmemP r hr
      simp only [φ, Sigma.mk.injEq, Prod.mk.injEq] at hqr
      obtain ⟨⟨ha1, ha2⟩, hb⟩ := hqr
      have hb' := (Prod.mk.injEq _ _ _ _).mp (eq_of_heq hb)
      obtain ⟨hG, hd⟩ := hb'
      have e1 : q.1.1 = r.1.1 := by omega
      have e2 : q.1.2 = r.1.2 := by omega
      have hk : q.2.1.toNat = r.2.1.toNat := by
        rw [Nat.div_eq_iff_eq_mul_left (Nat.gcd_pos_of_pos_left _ (by omega))
          (Nat.gcd_dvd_right _ _)] at hd
        rw [hd, hG]
        exact Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
      have e3 : q.2.1 = r.2.1 := by omega
      have e4 : q.2.2 = r.2.2 := by
        have : q.2.1 * q.2.2 = q.2.1 * r.2.2 := by rw [← q5, e1, e2, r5, e3]
        exact mul_left_cancel₀ (by omega) this
      exact Prod.ext (Prod.ext e1 e2) (Prod.ext e3 e4)
  have hTn : T.card = (∑ n ∈ Ioc 0 K, n.divisors.card) ^ 2 := by
    show ((Ioc 0 K ×ˢ Ioc 0 K).sigma (fun p => p.1.divisors ×ˢ p.2.divisors)).card = _
    rw [card_sigma, sum_product, sq, sum_mul_sum]
    refine sum_congr rfl fun m _ => sum_congr rfl fun m' _ => ?_
    exact card_product _ _
  have hT : (T.card : ℝ) = (∑ n ∈ Ioc 0 K, (n.divisors.card : ℝ)) ^ 2 := by
    rw [hTn]; push_cast; rfl
  have hD := sum_card_divisors_le K hK1
  have hKr : ((a + N : ℤ) : ℝ) = (K : ℝ) := by rw [← hK, Int.cast_natCast]
  rw [hKr]
  calc (prodEnergy C : ℝ) = P.card := rfl
    _ ≤ T.card := by exact_mod_cast hcard
    _ = (∑ n ∈ Ioc 0 K, (n.divisors.card : ℝ)) ^ 2 := hT
    _ ≤ (K * (1 + Real.log K)) ^ 2 :=
        pow_le_pow_left₀ (sum_nonneg fun n _ => Nat.cast_nonneg _) hD 2
    _ = _ := by ring


/-! ## Part 5. Lemma quadA (R2): final forms -/

open scoped Classical in
/-- **Lemma `lem:quadA`(R2), with the multiplicity sum bounded** (`prodEnergy_le`). Hypotheses of
`quadA_R2_explicit` with `1 ≤ a₂ ≤ N₂`, `K = a₂ + N₂`, `K₀ = 9 + 12τ + 4τℓ + 2ℓ`,
`ℓ = 1 + log M`, `τ = τ(M)`:
`#ℰ ≤ |𝒟|(2Δ + 8/(H+1)) + 2(N₁N₂/Q)·K(1 + log K)·√K₀·(1 + log H)`.
Since `N₁N₂K ≤ 2N₁N₂² ≪_g |𝒟|`, this is `|ℰ|/|𝒟| ≪_g X^{-5δ}(log X)·√(τ(M) log M)·log X`. -/
theorem quadA_R2_final (a₁ : ℤ) (N₁ : ℕ) (C₁ : Finset ℤ) (hC₁ : C₁ ⊆ Ico a₁ (a₁ + N₁))
    (a₂ N₂ : ℕ) (C₂ : Finset ℤ) (hC₂ : C₂ ⊆ Ico (a₂ : ℤ) (a₂ + N₂)) (ha₂1 : 1 ≤ a₂)
    (ha₂ : a₂ ≤ N₂) (A : ℤ) (M H : ℕ) (hM : 1 ≤ M) (hH : 1 ≤ H) (hcop : IsCoprime A (M : ℤ))
    (Δ Q : ℝ) (hΔ : 0 ≤ Δ) (hQ : 1 ≤ Q) (h1 : Q ^ 2 ≤ N₁) (h2 : (H : ℝ) * Q ^ 2 ≤ M)
    (h3 : (H : ℝ) * Q ^ 2 ≤ N₂ ^ 2) (h4 : (M : ℝ) * Q ^ 2 ≤ N₁ * N₂ ^ 2) :
    (((C₁ ×ˢ (C₂ ×ˢ C₂)).filter fun p : ℤ × (ℤ × ℤ) =>
        nearInt Δ (((A * p.1 ^ 2 * (p.2.1 * p.2.2) : ℤ) : ℝ) / M)).card : ℝ) ≤
      ((C₁ ×ˢ (C₂ ×ˢ C₂)).card : ℝ) * (2 * Δ + 8 / (H + 1)) +
        2 * ((N₁ * N₂ / Q) * (((a₂ + N₂ : ℕ) : ℝ) * (1 + Real.log ((a₂ + N₂ : ℕ) : ℝ)) *
          Real.sqrt (9 + 12 * M.divisors.card + 4 * M.divisors.card * (1 + Real.log M) +
            2 * (1 + Real.log M)))) * (1 + Real.log H) := by
  refine le_trans (quadA_R2_explicit a₁ N₁ C₁ hC₁ a₂ N₂ C₂ hC₂ ha₂ A M H hM hH hcop Δ Q hΔ hQ
    h1 h2 h3 h4) ?_
  have hE := prodEnergy_le (a₂ : ℤ) (by exact_mod_cast ha₂1) N₂ C₂ hC₂
  have hcast : ((((a₂ : ℤ) + N₂ : ℤ)) : ℝ) = ((a₂ + N₂ : ℕ) : ℝ) := by push_cast; ring
  rw [hcast] at hE
  have hK1 : (1 : ℝ) ≤ ((a₂ + N₂ : ℕ) : ℝ) := by
    have : 1 ≤ a₂ + N₂ := by omega
    exact_mod_cast this
  have hlogK : 0 ≤ Real.log ((a₂ + N₂ : ℕ) : ℝ) := Real.log_nonneg hK1
  have hlog : 0 ≤ Real.log M := Real.log_nonneg (by exact_mod_cast hM)
  have hlogH : 0 ≤ 1 + Real.log H := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ H by exact_mod_cast hH); linarith
  have hK0 : 0 ≤ 9 + 12 * (M.divisors.card : ℝ) + 4 * M.divisors.card * (1 + Real.log M) +
      2 * (1 + Real.log M) := by positivity
  have hsq : Real.sqrt ((prodEnergy C₂ : ℝ) * (9 + 12 * M.divisors.card +
      4 * M.divisors.card * (1 + Real.log M) + 2 * (1 + Real.log M))) ≤
      ((a₂ + N₂ : ℕ) : ℝ) * (1 + Real.log ((a₂ + N₂ : ℕ) : ℝ)) *
        Real.sqrt (9 + 12 * M.divisors.card + 4 * M.divisors.card * (1 + Real.log M) +
          2 * (1 + Real.log M)) := by
    rw [Real.sqrt_mul (by positivity)]
    apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
    rw [show ((a₂ + N₂ : ℕ) : ℝ) * (1 + Real.log ((a₂ + N₂ : ℕ) : ℝ)) =
      Real.sqrt ((((a₂ + N₂ : ℕ) : ℝ) * (1 + Real.log ((a₂ + N₂ : ℕ) : ℝ))) ^ 2) by
        rw [Real.sqrt_sq (by positivity)]]
    apply Real.sqrt_le_sqrt
    calc (prodEnergy C₂ : ℝ) ≤ ((a₂ + N₂ : ℕ) : ℝ) ^ 2 * (1 + Real.log ((a₂ + N₂ : ℕ) : ℝ)) ^ 2 :=
          hE
      _ = _ := by ring
  have hQ0 : 0 < Q := by linarith
  gcongr

open scoped Classical in
/-- **Lemma `lem:quadA`(R2) in the paper's exponents.** `X ≥ 1`, `δ > 0`, `Q = X^{5δ}` with
`H ≤ Q ≤ H + 1`, `Δ = Δ_A = X^{-59δ}`, `N₁ ≥ X^{10δ}` (paper: `D₁' ≥ X^{11δ}`),
`M₁' = M ≥ X^{15δ}` (paper: `M₁' ≥ X^{18.001δ}`), `N₂ ≥ X^{7.5δ}` (paper:
`D̃₂ ≥ X^{23.9995δ}`), `M X^{10δ} ≤ N₁N₂²` (paper: `M₁' ≤ D₁'D̃₂²X^{-10δ}`), `1 ≤ a₂ ≤ N₂`.
Then `#ℰ ≤ X^{-5δ}(10|𝒟| + 2N₁N₂K(1 + log K)√K₀(1 + log H))`, `K = a₂ + N₂ ≤ 2N₂`,
`K₀ = 9 + 12τ(M) + 4τ(M)(1 + log M) + 2(1 + log M)`. -/
theorem quadA_R2_rpow (a₁ : ℤ) (N₁ : ℕ) (C₁ : Finset ℤ) (hC₁ : C₁ ⊆ Ico a₁ (a₁ + N₁))
    (a₂ N₂ : ℕ) (C₂ : Finset ℤ) (hC₂ : C₂ ⊆ Ico (a₂ : ℤ) (a₂ + N₂)) (ha₂1 : 1 ≤ a₂)
    (ha₂ : a₂ ≤ N₂) (A : ℤ) (M H : ℕ) (hM : 1 ≤ M) (hH : 1 ≤ H) (hcop : IsCoprime A (M : ℤ))
    {X δ : ℝ} (hX : 1 ≤ X) (hδ : 0 < δ) (hHQ : (H : ℝ) ≤ X ^ (5 * δ))
    (hQH : X ^ (5 * δ) ≤ H + 1) (hN₁ : X ^ (10 * δ) ≤ N₁) (hMlo : X ^ (15 * δ) ≤ M)
    (hN₂ : X ^ (7.5 * δ) ≤ N₂) (hMhi : (M : ℝ) * X ^ (10 * δ) ≤ N₁ * N₂ ^ 2) :
    (((C₁ ×ˢ (C₂ ×ˢ C₂)).filter fun p : ℤ × (ℤ × ℤ) =>
        nearInt (X ^ (-59 * δ)) (((A * p.1 ^ 2 * (p.2.1 * p.2.2) : ℤ) : ℝ) / M)).card : ℝ) ≤
      ((C₁ ×ˢ (C₂ ×ˢ C₂)).card : ℝ) * (10 / X ^ (5 * δ)) +
        2 * ((N₁ * N₂ / X ^ (5 * δ)) * (((a₂ + N₂ : ℕ) : ℝ) *
          (1 + Real.log ((a₂ + N₂ : ℕ) : ℝ)) *
          Real.sqrt (9 + 12 * M.divisors.card + 4 * M.divisors.card * (1 + Real.log M) +
            2 * (1 + Real.log M)))) * (1 + Real.log H) := by
  have hX0 : 0 < X := by linarith
  set Q := X ^ (5 * δ) with hQ
  have hQ1 : 1 ≤ Q := Real.one_le_rpow hX (by linarith)
  have hQ0 : 0 < Q := by linarith
  have hQ2 : Q ^ 2 = X ^ (10 * δ) := by
    rw [hQ, rpow_pow_nat hX0]; push_cast; ring_nf
  have hΔ : X ^ (-59 * δ) ≤ 1 / Q := by
    rw [hQ, one_div, ← Real.rpow_neg hX0.le]
    exact Real.rpow_le_rpow_of_exponent_le hX (by linarith)
  have hHQ2 : (H : ℝ) * Q ^ 2 ≤ X ^ (15 * δ) := by
    calc (H : ℝ) * Q ^ 2 ≤ Q * Q ^ 2 := mul_le_mul_of_nonneg_right hHQ (by positivity)
      _ = X ^ (15 * δ) := by
          rw [hQ2, hQ, ← Real.rpow_add hX0]; ring_nf
  have h3 : (H : ℝ) * Q ^ 2 ≤ N₂ ^ 2 := by
    refine le_trans hHQ2 ?_
    calc X ^ (15 * δ) = (X ^ (7.5 * δ)) ^ 2 := by
          rw [rpow_pow_nat hX0]; push_cast; ring_nf
      _ ≤ (N₂ : ℝ) ^ 2 := by gcongr
  have key := quadA_R2_final a₁ N₁ C₁ hC₁ a₂ N₂ C₂ hC₂ ha₂1 ha₂ A M H hM hH hcop
    (X ^ (-59 * δ)) Q (by positivity) hQ1 (by rw [hQ2]; exact hN₁) (le_trans hHQ2 hMlo) h3
    (by rw [hQ2]; exact hMhi)
  have hft := first_terms_le H hQ0 hΔ hQH
  refine le_trans key ?_
  gcongr


/-! ## Part 6. Lemma `lem:torus_2d`: the discrete steps, conditional on the 2-D Fejér smoothing -/

/-- **Weyl sum of a linear orbit on the 2-torus** (the step "`|T⁻¹Σ_t e(h₁x_t + h₂y_t)| ≪ X^{-0.5δ}`
whenever `‖(h₁ξ₁ + h₂ξ₂)/g^{B_top}‖ > Δ_eq`"): for `x_t = (A₁ + ξ₁t)/B`, `y_t = (A₂ + ξ₂t)/B`,
`|Σ_{0 ≤ t < T} e(h₁x_t + h₂y_t)| ≤ 1/(2‖(h₁ξ₁ + h₂ξ₂)/B‖)` when that distance is `≥ Δ > 0`, so the
average is `≤ 1/(2TΔ)`. -/
theorem torus_weyl_linear (T : ℕ) (A₁ A₂ ξ₁ ξ₂ B : ℝ) (h₁ h₂ : ℤ) (Δ : ℝ) (hΔ : 0 < Δ)
    (hgood : Δ ≤ dist0 ((h₁ * ξ₁ + h₂ * ξ₂) / B)) :
    ‖∑ t ∈ Ico (0 : ℤ) T, e (h₁ * ((A₁ + ξ₁ * t) / B) + h₂ * ((A₂ + ξ₂ * t) / B))‖ ≤
      1 / (2 * Δ) := by
  set θ := (h₁ * ξ₁ + h₂ * ξ₂) / B
  have hterm : ∀ t : ℤ, e (h₁ * ((A₁ + ξ₁ * t) / B) + h₂ * ((A₂ + ξ₂ * t) / B)) =
      e ((h₁ * A₁ + h₂ * A₂) / B + t * θ) := by
    intro t
    rcases eq_or_ne B 0 with hB | hB
    · simp [θ, hB]
    · congr 1; simp only [θ]; field_simp; ring
  simp_rw [hterm]
  refine le_trans (norm_geom_Ico 0 T T (by simp) _ θ) ?_
  have hd : dist0 θ ≠ 0 := by linarith
  unfold vmin; rw [if_neg hd]
  refine le_trans (min_le_right _ _) ?_
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

open scoped Classical in
/-- **Measure of the jump neighbourhoods** (the step "the discrete measure of each jump
neighbourhood is bounded by 1D Erdős–Turán at cutoff `H_cut` using the `(h, 0)` and `(0, h)`
frequencies"): if `|Σ_{t ∈ 𝒯} e(h x_t)| ≤ W` for `1 ≤ h ≤ H`, then for any finite set `cs` of jump
points, `#{t ∈ 𝒯 : ∃ c ∈ cs, ‖x_t - c‖ ≤ η} ≤ |cs| (|𝒯|(2η + 8/(H+1)) + 2W(1 + log H))`. -/
theorem jump_count (𝒯 : Finset ℤ) (x : ℤ → ℝ) (cs : Finset ℝ) (η : ℝ) (hη : 0 ≤ η) (H : ℕ)
    (hH : 1 ≤ H) (W : ℝ) (hW0 : 0 ≤ W) (hW : ∀ h ∈ Icc 1 H, ‖∑ t ∈ 𝒯, e (h * x t)‖ ≤ W) :
    ((𝒯.filter fun t => ∃ c ∈ cs, nearInt η (x t - c)).card : ℝ) ≤
      cs.card * (𝒯.card * (2 * η + 8 / (H + 1)) + 2 * W * (1 + Real.log H)) := by
  have hsub : 𝒯.filter (fun t => ∃ c ∈ cs, nearInt η (x t - c)) ⊆
      cs.biUnion (fun c => 𝒯.filter fun t => nearInt η (x t - c)) := by
    intro t ht
    rw [mem_filter] at ht
    obtain ⟨c, hc, hn⟩ := ht.2
    exact mem_biUnion.mpr ⟨c, hc, mem_filter.mpr ⟨ht.1, hn⟩⟩
  have hone : ∀ c ∈ cs, ((𝒯.filter fun t => nearInt η (x t - c)).card : ℝ) ≤
      𝒯.card * (2 * η + 8 / (H + 1)) + 2 * W * (1 + Real.log H) := by
    intro c _
    refine et_finset_B 𝒯 (fun t => x t - c) η hη H hH W hW0 fun h hh => ?_
    have : ∑ t ∈ 𝒯, e (h * (x t - c)) = e (-(h * c)) * ∑ t ∈ 𝒯, e (h * x t) := by
      rw [mul_sum]; refine sum_congr rfl fun t _ => ?_; rw [← e_add]; congr 1; ring
    rw [this, norm_mul, norm_e, one_mul]
    exact hW h hh
  calc ((𝒯.filter fun t => ∃ c ∈ cs, nearInt η (x t - c)).card : ℝ)
      ≤ ((cs.biUnion (fun c => 𝒯.filter fun t => nearInt η (x t - c))).card : ℝ) := by
        exact_mod_cast card_le_card hsub
    _ ≤ ∑ c ∈ cs, ((𝒯.filter fun t => nearInt η (x t - c)).card : ℝ) := by
        exact_mod_cast card_biUnion_le
    _ ≤ ∑ _c ∈ cs, (𝒯.card * (2 * η + 8 / (H + 1)) + 2 * W * (1 + Real.log H)) := sum_le_sum hone
    _ = _ := by rw [sum_const, nsmul_eq_mul]

/-- **Transfer of a smoothing to the orbit average** (the steps "transferring the smoothing error
to `T⁻¹Σ_t`" and "multiplying `Σ|p̂|` by `X^{-0.5δ}`" of `lem:torus_2d`). Let
`P(x, y) = Σ_{h ∈ F} p̂(h) e(h₁x + h₂y)`, `(0,0) ∈ F`. If `|G - P| ≤ η` at the times outside `J`,
`|G - P| ≤ 2` at the times in `J`, `|J ∩ 𝒯| ≤ μ|𝒯|`, and `|Σ_{t ∈ 𝒯} e(h₁x_t + h₂y_t)| ≤ ε|𝒯|` for
every `h ∈ F \ {0}`, then
`|𝒯|⁻¹ Σ_t G(x_t, y_t) - p̂(0,0)| ≤ η + 2μ + ε Σ_{h ∈ F \ {0}} |p̂(h)|`. -/
theorem fejer_transfer (𝒯 : Finset ℤ) (hT : 0 < 𝒯.card) (x y : ℤ → ℝ) (G : ℝ → ℝ → ℂ)
    (F : Finset (ℤ × ℤ)) (hF0 : ((0 : ℤ), (0 : ℤ)) ∈ F) (p : ℤ × ℤ → ℂ) (J : Finset ℤ)
    (η μ ε : ℝ) (hη : 0 ≤ η)
    (hout : ∀ t ∈ 𝒯, t ∉ J → ‖G (x t) (y t) - ∑ h ∈ F, p h * e (h.1 * x t + h.2 * y t)‖ ≤ η)
    (hin : ∀ t ∈ 𝒯, ‖G (x t) (y t) - ∑ h ∈ F, p h * e (h.1 * x t + h.2 * y t)‖ ≤ 2)
    (hJ : ((𝒯.filter (· ∈ J)).card : ℝ) ≤ μ * 𝒯.card)
    (hW : ∀ h ∈ F.erase (0, 0), ‖∑ t ∈ 𝒯, e (h.1 * x t + h.2 * y t)‖ ≤ ε * 𝒯.card) :
    ‖(1 / (𝒯.card : ℂ)) * ∑ t ∈ 𝒯, G (x t) (y t) - p (0, 0)‖ ≤
      η + 2 * μ + ε * ∑ h ∈ F.erase (0, 0), ‖p h‖ := by
  classical
  set n : ℝ := (𝒯.card : ℝ) with hndef
  have hn : 0 < n := by rw [hndef]; exact_mod_cast hT
  set P : ℤ → ℂ := fun t => ∑ h ∈ F, p h * e (h.1 * x t + h.2 * y t)
  -- split the average of P
  have hPsum : ∑ t ∈ 𝒯, P t = (𝒯.card : ℂ) * p (0, 0) +
      ∑ h ∈ F.erase (0, 0), p h * ∑ t ∈ 𝒯, e (h.1 * x t + h.2 * y t) := by
    simp only [P]
    rw [sum_comm, ← add_sum_erase _ _ hF0]
    congr 1
    · simp [e_zero, mul_comm]
    · refine sum_congr rfl fun h _ => ?_; rw [mul_sum]
  have hsmooth : ‖∑ t ∈ 𝒯, (G (x t) (y t) - P t)‖ ≤ n * η + 2 * (μ * n) := by
    refine le_trans (norm_sum_le _ _) ?_
    rw [← sum_filter_add_sum_filter_not 𝒯 (· ∈ J)]
    have h1 : ∑ t ∈ 𝒯.filter (· ∈ J), ‖G (x t) (y t) - P t‖ ≤ 2 * (μ * n) := by
      calc ∑ t ∈ 𝒯.filter (· ∈ J), ‖G (x t) (y t) - P t‖ ≤ ∑ _t ∈ 𝒯.filter (· ∈ J), (2 : ℝ) :=
            sum_le_sum fun t ht => hin t (mem_filter.mp ht).1
        _ = 2 * (𝒯.filter (· ∈ J)).card := by rw [sum_const, nsmul_eq_mul]; ring
        _ ≤ 2 * (μ * n) := by linarith
    have h2 : ∑ t ∈ 𝒯.filter (fun t => ¬ t ∈ J), ‖G (x t) (y t) - P t‖ ≤ n * η := by
      calc ∑ t ∈ 𝒯.filter (fun t => ¬ t ∈ J), ‖G (x t) (y t) - P t‖
          ≤ ∑ _t ∈ 𝒯.filter (fun t => ¬ t ∈ J), η :=
            sum_le_sum fun t ht => hout t (mem_filter.mp ht).1 (mem_filter.mp ht).2
        _ = (𝒯.filter (fun t => ¬ t ∈ J)).card * η := by rw [sum_const, nsmul_eq_mul]
        _ ≤ n * η := by
            apply mul_le_mul_of_nonneg_right _ hη
            rw [hndef]; exact_mod_cast card_filter_le _ _
    linarith
  have hfreq : ‖∑ h ∈ F.erase (0, 0), p h * ∑ t ∈ 𝒯, e (h.1 * x t + h.2 * y t)‖ ≤
      n * (ε * ∑ h ∈ F.erase (0, 0), ‖p h‖) := by
    refine le_trans (norm_sum_le _ _) ?_
    rw [mul_sum, mul_sum]
    refine sum_le_sum fun h hh => ?_
    rw [norm_mul]
    calc ‖p h‖ * ‖∑ t ∈ 𝒯, e (h.1 * x t + h.2 * y t)‖ ≤ ‖p h‖ * (ε * n) :=
          mul_le_mul_of_nonneg_left (hW h hh) (norm_nonneg _)
      _ = n * (ε * ‖p h‖) := by ring
  have hid : (1 / (𝒯.card : ℂ)) * ∑ t ∈ 𝒯, G (x t) (y t) - p (0, 0) =
      (1 / (𝒯.card : ℂ)) * (∑ t ∈ 𝒯, (G (x t) (y t) - P t) +
        ∑ h ∈ F.erase (0, 0), p h * ∑ t ∈ 𝒯, e (h.1 * x t + h.2 * y t)) := by
    rw [sum_sub_distrib, hPsum]
    have : (𝒯.card : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
    field_simp; ring
  rw [hid, norm_mul, norm_div, norm_one, Complex.norm_natCast]
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hn]
  calc ‖∑ t ∈ 𝒯, (G (x t) (y t) - P t) +
        ∑ h ∈ F.erase (0, 0), p h * ∑ t ∈ 𝒯, e (h.1 * x t + h.2 * y t)‖
      ≤ ‖∑ t ∈ 𝒯, (G (x t) (y t) - P t)‖ +
        ‖∑ h ∈ F.erase (0, 0), p h * ∑ t ∈ 𝒯, e (h.1 * x t + h.2 * y t)‖ := norm_add_le _ _
    _ ≤ n * η + 2 * (μ * n) + n * (ε * ∑ h ∈ F.erase (0, 0), ‖p h‖) := add_le_add hsmooth hfreq
    _ = _ := by ring


/-- The frequency box `{(h₁, h₂) : |h₁|, |h₂| ≤ H}`. -/
def fbox (H : ℕ) : Finset (ℤ × ℤ) := Icc (-(H : ℤ)) H ×ˢ Icc (-(H : ℤ)) H

/-- **Hypothesis (not proved here): the 2-D Fejér smoothing of `lem:torus_2d`.** The first
paragraph of the paper's proof of Lemma `lem:torus_2d` (l.419–420): convolving
`G_r(x, y) = F_r^{(1)}(x) \overline{F_r^{(2)}(y)}` with the 2-D Fejér kernel of order
`H_cut = g^{2ρ}` gives a trigonometric polynomial `P_r = Σ_{|h₁|,|h₂| ≤ H_cut} p̂(h) e(h₁x + h₂y)`
with `p̂(0,0) = (∫F^{(1)})(∫\overline{F^{(2)}})`, `Σ_{h ≠ 0} |p̂(h)| ≤ 3g^{2ρ}` (Cauchy–Schwarz and
Parseval), pointwise error `≤ 2` everywhere and `O(g^{-0.5ρ})` outside the `η_sm`-neighbourhood
(`η_sm = g^{-1.5ρ}`) of the `≤ 2^{s+1}g^{ρ+ρ₁}` vertical and horizontal jump lines
`x = c (c ∈ cs₁)`, `y = c (c ∈ cs₂)`. Here `I` is the product of integrals, `S` the bound on
`Σ_{h ≠ 0}|p̂(h)|`, `η` the error away from the jump lines. -/
def FejerSmoothing2D (G : ℝ → ℝ → ℂ) (I : ℂ) (Hc : ℕ) (S η ηsm : ℝ) (cs₁ cs₂ : Finset ℝ) : Prop :=
  ∃ p : ℤ × ℤ → ℂ, p (0, 0) = I ∧ ∑ h ∈ (fbox Hc).erase (0, 0), ‖p h‖ ≤ S ∧
    ∀ x y : ℝ, ‖G x y - ∑ h ∈ fbox Hc, p h * e (h.1 * x + h.2 * y)‖ ≤ 2 ∧
      ((∀ c ∈ cs₁, ¬ nearInt ηsm (x - c)) → (∀ c ∈ cs₂, ¬ nearInt ηsm (y - c)) →
        ‖G x y - ∑ h ∈ fbox Hc, p h * e (h.1 * x + h.2 * y)‖ ≤ η)

open scoped Classical in
/-- **Lemma `lem:torus_2d`, eq:torus_2d, for one good tuple, conditional on `FejerSmoothing2D`.**
Let `x_t = (A₁ + ξ₁t)/B`, `y_t = (A₂ + ξ₂t)/B`, `0 ≤ t < T`, and suppose the tuple is good:
`‖(h₁ξ₁ + h₂ξ₂)/B‖ ≥ Δ` for every `(h₁, h₂) ≠ 0` with `|h₁|, |h₂| ≤ H_cut` (the paper's
`Δ_eq = X^{-9.5δ}`; the bad tuples are counted in the paper by monotone step counts, which are
instances of `D11.card_nearInt_le`). Then
`|T⁻¹Σ_t G(x_t, y_t) - I| ≤ η + 2μ + S/(2TΔ)`, with
`μ = (|cs₁| + |cs₂|)(2η_sm + 8/(H_cut+1) + (1 + log H_cut)/(TΔ))`
(the measure of the jump neighbourhoods, by `jump_count`). With the paper's values
`S = 3X^{0.04δ}`, `TΔ_eq ≥ X^{0.54δ}`, `η = O(g^{-0.5ρ})`, this is eq:torus_2d. -/
theorem torus_2d_conditional (T : ℕ) (hT : 1 ≤ T) (A₁ A₂ ξ₁ ξ₂ B : ℝ) (G : ℝ → ℝ → ℂ) (I : ℂ)
    (Hc : ℕ) (hHc : 1 ≤ Hc) (S η ηsm Δ : ℝ) (hη : 0 ≤ η) (hηsm : 0 ≤ ηsm) (hΔ : 0 < Δ)
    (cs₁ cs₂ : Finset ℝ) (hFej : FejerSmoothing2D G I Hc S η ηsm cs₁ cs₂)
    (hgood : ∀ h ∈ (fbox Hc).erase (0, 0), Δ ≤ dist0 ((h.1 * ξ₁ + h.2 * ξ₂) / B)) :
    ‖(1 / (T : ℂ)) * ∑ t ∈ Ico (0 : ℤ) T, G ((A₁ + ξ₁ * t) / B) ((A₂ + ξ₂ * t) / B) - I‖ ≤
      η + 2 * ((cs₁.card + cs₂.card) * (2 * ηsm + 8 / (Hc + 1) + (1 + Real.log Hc) / (T * Δ))) +
        S / (2 * T * Δ) := by
  obtain ⟨p, hp0, hpS, hpw⟩ := hFej
  set 𝒯 := Ico (0 : ℤ) T
  have hcard : 𝒯.card = T := by simp [𝒯]
  have hTr : (0 : ℝ) < T := by exact_mod_cast hT
  set x : ℤ → ℝ := fun t => (A₁ + ξ₁ * t) / B
  set y : ℤ → ℝ := fun t => (A₂ + ξ₂ * t) / B
  set J := 𝒯.filter (fun t => (∃ c ∈ cs₁, nearInt ηsm (x t - c)) ∨ (∃ c ∈ cs₂, nearInt ηsm (y t - c)))
  have hmem1 : ∀ h ∈ Icc 1 Hc, ((h : ℤ), (0 : ℤ)) ∈ (fbox Hc).erase (0, 0) := by
    intro h hh
    rw [mem_Icc] at hh
    simp only [fbox, mem_erase, ne_eq, Prod.mk.injEq, mem_product, mem_Icc]
    refine ⟨by omega, ⟨by omega, by omega⟩, by omega, by omega⟩
  have hmem2 : ∀ h ∈ Icc 1 Hc, ((0 : ℤ), (h : ℤ)) ∈ (fbox Hc).erase (0, 0) := by
    intro h hh
    rw [mem_Icc] at hh
    simp only [fbox, mem_erase, ne_eq, Prod.mk.injEq, mem_product, mem_Icc]
    refine ⟨by omega, ⟨by omega, by omega⟩, by omega, by omega⟩
  have hW2 : ∀ h ∈ (fbox Hc).erase (0, 0),
      ‖∑ t ∈ 𝒯, e (h.1 * x t + h.2 * y t)‖ ≤ 1 / (2 * Δ) :=
    fun h hh => torus_weyl_linear T A₁ A₂ ξ₁ ξ₂ B h.1 h.2 Δ hΔ (hgood h hh)
  have hWx : ∀ h ∈ Icc 1 Hc, ‖∑ t ∈ 𝒯, e (h * x t)‖ ≤ 1 / (2 * Δ) := by
    intro h hh
    have := hW2 _ (hmem1 h hh)
    simpa using this
  have hWy : ∀ h ∈ Icc 1 Hc, ‖∑ t ∈ 𝒯, e (h * y t)‖ ≤ 1 / (2 * Δ) := by
    intro h hh
    have := hW2 _ (hmem2 h hh)
    simpa using this
  have hJx := jump_count 𝒯 x cs₁ ηsm hηsm Hc hHc _ (by positivity) hWx
  have hJy := jump_count 𝒯 y cs₂ ηsm hηsm Hc hHc _ (by positivity) hWy
  set μ := ((cs₁.card : ℝ) + cs₂.card) * (2 * ηsm + 8 / (Hc + 1) + (1 + Real.log Hc) / (T * Δ))
  have hJ : ((𝒯.filter (· ∈ J)).card : ℝ) ≤ μ * 𝒯.card := by
    have hsub : 𝒯.filter (· ∈ J) ⊆ (𝒯.filter fun t => ∃ c ∈ cs₁, nearInt ηsm (x t - c)) ∪
        (𝒯.filter fun t => ∃ c ∈ cs₂, nearInt ηsm (y t - c)) := by
      intro t ht
      rw [mem_filter] at ht
      have := (mem_filter.mp ht.2).2
      rw [mem_union, mem_filter, mem_filter]
      rcases this with h | h
      · exact Or.inl ⟨ht.1, h⟩
      · exact Or.inr ⟨ht.1, h⟩
    have h1 : ((𝒯.filter (· ∈ J)).card : ℝ) ≤
        ((𝒯.filter fun t => ∃ c ∈ cs₁, nearInt ηsm (x t - c)).card : ℝ) +
          ((𝒯.filter fun t => ∃ c ∈ cs₂, nearInt ηsm (y t - c)).card : ℝ) := by
      exact_mod_cast le_trans (card_le_card hsub) (card_union_le _ _)
    rw [hcard] at hJx hJy ⊢
    have e1 : (cs₁.card : ℝ) * ((T : ℝ) * (2 * ηsm + 8 / (Hc + 1)) +
        2 * (1 / (2 * Δ)) * (1 + Real.log Hc)) +
        (cs₂.card : ℝ) * ((T : ℝ) * (2 * ηsm + 8 / (Hc + 1)) +
        2 * (1 / (2 * Δ)) * (1 + Real.log Hc)) = μ * T := by
      simp only [μ]; field_simp
    linarith
  have hout : ∀ t ∈ 𝒯, t ∉ J →
      ‖G (x t) (y t) - ∑ h ∈ fbox Hc, p h * e (h.1 * x t + h.2 * y t)‖ ≤ η := by
    intro t ht htJ
    have hnot : ¬ ((∃ c ∈ cs₁, nearInt ηsm (x t - c)) ∨ (∃ c ∈ cs₂, nearInt ηsm (y t - c))) := by
      intro h; exact htJ (mem_filter.mpr ⟨ht, h⟩)
    push Not at hnot
    exact (hpw (x t) (y t)).2 hnot.1 hnot.2
  have hin : ∀ t ∈ 𝒯, ‖G (x t) (y t) - ∑ h ∈ fbox Hc, p h * e (h.1 * x t + h.2 * y t)‖ ≤ 2 :=
    fun t _ => (hpw (x t) (y t)).1
  have hF0 : ((0 : ℤ), (0 : ℤ)) ∈ fbox Hc := by simp [fbox]
  have hWε : ∀ h ∈ (fbox Hc).erase (0, 0),
      ‖∑ t ∈ 𝒯, e (h.1 * x t + h.2 * y t)‖ ≤ (1 / (2 * T * Δ)) * 𝒯.card := by
    intro h hh
    rw [hcard]
    refine le_trans (hW2 h hh) (le_of_eq ?_)
    field_simp
  have key := fejer_transfer 𝒯 (by rw [hcard]; exact hT) x y G (fbox Hc) hF0 p J η μ
    (1 / (2 * T * Δ)) hη hout hin hJ hWε
  rw [hcard, hp0] at key
  refine le_trans key ?_
  have : 1 / (2 * T * Δ) * ∑ h ∈ (fbox Hc).erase (0, 0), ‖p h‖ ≤ S / (2 * T * Δ) := by
    rw [one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right hpS (by positivity)
  linarith

end D11Quadrants3
end DigitSums

#print axioms DigitSums.D11Quadrants3.cs_fiber
#print axioms DigitSums.D11Quadrants3.meansq_Y
#print axioms DigitSums.D11Quadrants3.diff_sq_sum
#print axioms DigitSums.D11Quadrants3.lin_sum_v
#print axioms DigitSums.D11Quadrants3.gcd_sum_le
#print axioms DigitSums.D11Quadrants3.sum_gcd_divisors_le
#print axioms DigitSums.D11Quadrants3.quadA_R2_weyl
#print axioms DigitSums.D11Quadrants3.quadA_R2_count
#print axioms DigitSums.D11Quadrants3.quadA_R2_explicit
#print axioms DigitSums.D11Quadrants3.sum_card_divisors_le
#print axioms DigitSums.D11Quadrants3.prodEnergy_le
#print axioms DigitSums.D11Quadrants3.quadA_R2_final
#print axioms DigitSums.D11Quadrants3.quadA_R2_rpow
#print axioms DigitSums.D11Quadrants3.vmin_quad_sum
#print axioms DigitSums.D11Quadrants3.quadA_R3_weyl
#print axioms DigitSums.D11Quadrants3.quadA_R3_count
#print axioms DigitSums.D11Quadrants3.quadC_R2_single
#print axioms DigitSums.D11Quadrants3.quadC_R2_single_rpow
#print axioms DigitSums.D11Quadrants3.torus_weyl_linear
#print axioms DigitSums.D11Quadrants3.jump_count
#print axioms DigitSums.D11Quadrants3.fejer_transfer
#print axioms DigitSums.D11Quadrants3.torus_2d_conditional
