import DigitSums.TheoremRModel

/-!
# Paper III, Section 9 (Theorem R): pattern classes and (eq:fr-Dw)

Paper: `papers/paper-III-every-n/prime_plus_integer_every_n.tex`, Section `sec:fr-collars`,
equation (eq:fr-Dw).

For `u ∈ 𝒞` with `u ≤ n < 2^L` (`c_L = 0`), every position outside the collars `W` is stuck
(Lemma `lem:collars`), so by Lemma 1 (b)
`s(u) - s(n - u) = A(u) + Σ_{j < L, j ∉ W} (2 ε_j(u) - 1)` with
`A(u) = Σ_{j ∈ W stuck} (2 ε_j(u) - 1)` (`D_on_class`); `A(u)`, membership in `𝒞`, and `u ≤ n`
depend only on the digits of `u` at `W` (`A_congr`, `InC_congr`, `le_congr`).

`D_eq_const_add`: on a class, `s(u) - s(n - u) = c + 2 s(u)` with `c` constant on the class.

Also: `psiJ_interval` (the second half of (eq:fr-pnt), `|ψ(J) - |J|| ≤ 2E₀ + L log 2`),
`hasExp_pattern` (a pattern of digits at `|S|` positions below `b` has Fourier norm
`≤ (b + 2)^{|S|}` modulo `2^b`), `P1_weighted` (P1 with a periodic weight: the large frequencies),
`fold_even` (eq:fr-fold, as an average over `α_k = k/(2M)`), `ee_split_O` (eq:fr-O pointwise:
`|e(αD) - e(ακ) e(2αY′)| ≤ 4π|α||O|`), `large_freq_class` (the large frequencies on a class),
`sum_split_J` and `small_freq_class` (the small frequencies on a class, through `moments` on each
`J_τ`), `small_glue` (the small frequencies for one pattern), `ee_center_even`/`model_center` (the
frequencies near `1/2` are those near `0`), and `pattern_count` (the count for one pattern from
estimates at every `α_k = k/(2M)`).
-/

namespace DigitSums

open Finset ArithmeticFunction

open Classical in
/-- `A(u) = Σ_{j ∈ W, j < L, j stuck} (2 ε_j(u) - 1)`. -/
noncomputable def Aw (n L T u : ℕ) : ℤ :=
  ∑ j ∈ (range L).filter (fun j => InW n T j ∧ carry n u j ≠ bit n j), (2 * (bit u j : ℤ) - 1)

open Classical in
/-- **(eq:fr-Dw)**: for `u ∈ 𝒞`, `u ≤ n < 2^L`:
`s(u) - s(n - u) = A(u) + Σ_{j < L, j ∉ W} (2 ε_j(u) - 1)`. -/
theorem D_on_class {n L T u : ℕ} (hn : n < 2 ^ L) (hu : u < 2 ^ L) (hun : u ≤ n)
    (hC : InC n L T u) :
    (s u : ℤ) - s (n - u) =
      Aw n L T u + ∑ j ∈ (range L).filter (fun j => ¬ InW n T j), (2 * (bit u j : ℤ) - 1) := by
  rw [chain_b hu hn hun, Aw]
  rw [← sum_filter_add_sum_filter_not ((range L).filter (fun j => carry n u j ≠ bit n j))
    (fun j => InW n T j)]
  congr 1
  · congr 1; ext j; simp only [mem_filter]; tauto
  · congr 1
    ext j
    simp only [mem_filter, mem_range]
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩
      exact ⟨⟨h1, (lemma_collars hC).1 j h1 h3⟩, h3⟩

/-- Agreeing on `W`: the digits at every position `j < L` of `W`. -/
def AgreeW (n L T u u' : ℕ) : Prop := ∀ j < L, InW n T j → bit u' j = bit u j

/-- Membership in `𝒞` depends only on the digits at `W`. -/
theorem InC_congr {n L T u u' : ℕ} (hT : 1 ≤ T) (hC : InC n L T u) (hag : AgreeW n L T u u') :
    InC n L T u' := by
  intro k hk hkT hrun
  obtain ⟨i, hi1, hi2, hi3⟩ := hC k hk hkT hrun
  refine ⟨i, hi1, hi2, ?_⟩
  have hW : InW n T i := ⟨k, hk, hi1, hi2, fun i' h1 h2 => hrun i' h1 (by omega)⟩
  rw [hag i (by omega) hW]
  exact hi3

/-- `A` depends only on the digits at `W` (on `𝒞`). -/
theorem A_congr {n L T u u' : ℕ} (hC : InC n L T u) (hag : AgreeW n L T u u') :
    Aw n L T u' = Aw n L T u := by
  classical
  have hcar := (lemma_collars hC).2 u' hag
  unfold Aw
  have hset : (range L).filter (fun j => InW n T j ∧ carry n u' j ≠ bit n j) =
      (range L).filter (fun j => InW n T j ∧ carry n u j ≠ bit n j) := by
    ext j
    simp only [mem_filter, mem_range]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, by rwa [← hcar j h1.le]⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, by rwa [hcar j h1.le]⟩
  rw [hset]
  refine sum_congr rfl fun j hj => ?_
  simp only [mem_filter, mem_range] at hj
  rw [hag j hj.1 hj.2.1]

/-- `u ≤ n` depends only on the digits at `W` (on `𝒞`, for `u, u' < 2^L`). -/
theorem le_congr {n L T u u' : ℕ} (hn : n < 2 ^ L) (hu : u < 2 ^ L) (hu' : u' < 2 ^ L)
    (hC : InC n L T u) (hag : AgreeW n L T u u') : u' ≤ n ↔ u ≤ n := by
  rw [chain_a_le_iff hu' hn, chain_a_le_iff hu hn, (lemma_collars hC).2 u' hag L le_rfl]

/-- The second half of (eq:fr-pnt): `|ψ(J) - |J|| ≤ 2 E₀ + L log 2` for `J = (y, x]`, `x ≤ 2^L`
(from the case `k = 1` and the powers of `2`). -/
theorem psiJ_interval {c₃ c₄ C : ℝ} (hPNT : PNT2K c₃ c₄ C) (hC : 0 ≤ C) (hc₃ : 0 < c₃)
    (hc₄ : 0 ≤ c₄) {L y x : ℕ}
    (hq : (2 : ℝ) ^ 1 ≤ Real.exp (c₃ * Real.sqrt (L * Real.log 2 / 2))) (hyx : y ≤ x)
    (hx : x ≤ 2 ^ L) :
    |psiJ y x - ((x : ℝ) - y)| ≤
      2 * (C * 2 ^ L * Real.exp (-(c₄ * Real.sqrt (L * Real.log 2 / 2))) +
        7 * Real.sqrt (2 ^ L)) + L * Real.log 2 := by
  have h1 := pnt_interval hPNT hC hc₃ hc₄ (le_refl 1) hq hyx hx (c := 1) rfl (by norm_num)
  simp only [pow_one, Nat.sub_self, pow_zero, div_one] at h1
  have h2 := sum_even_vonMangoldt_le (L := L) (Ioc y x) (fun u hu => (mem_Ioc.1 hu).2.trans hx)
  have h0 : 0 ≤ ∑ u ∈ (Ioc y x).filter (fun u => u % 2 = 0), ArithmeticFunction.vonMangoldt u :=
    sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
  have hsplit : psiJ y x = ∑ u ∈ (Ioc y x).filter (fun u => u % 2 = 1),
      ArithmeticFunction.vonMangoldt u +
      ∑ u ∈ (Ioc y x).filter (fun u => u % 2 = 0), ArithmeticFunction.vonMangoldt u := by
    rw [psiJ, ← sum_filter_add_sum_filter_not (Ioc y x) (fun u => u % 2 = 1)]
    congr 1
    congr 1; ext u; simp only [mem_filter]; constructor <;> rintro ⟨h, h'⟩ <;> exact ⟨h, by omega⟩
  rw [hsplit]
  rw [abs_le] at h1 ⊢
  constructor <;> linarith [h1.1, h1.2]

/-- **Fourier norms of patterns**: the indicator that the digits of `u` at the positions of `S`
(all `< b`) are prescribed has an expansion modulo `2^b` of norm `≤ (b + 2)^{|S|}`. (The paper bounds
the indicator of the pattern on one collar at once by `L + 2`.) -/
theorem hasExp_pattern {b : ℕ} {S : Finset ℕ} (hS : ∀ j ∈ S, j < b) (β : ℕ → ℕ)
    (hβ : ∀ j, β j ≤ 1) :
    HasExp (2 ^ b) (fun u => ∏ j ∈ S, (if bit u j = β j then (1 : ℂ) else 0))
      (((b : ℝ) + 2) ^ S.card) := by
  have hN : 0 < 2 ^ b := by positivity
  have h1 : ∀ j ∈ S, HasExp (2 ^ b) (fun u => if bit u j = β j then (1 : ℂ) else 0) ((b : ℝ) + 2) := by
    intro j hj
    have hjb : j + 1 ≤ b := hS j hj
    have hbit := (hasExp_bit j).lift_pow hjb
    have hjR : (j : ℝ) + 1 ≤ b := by exact_mod_cast hjb
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (hβ j) with h0 | h1
    · -- `1 - ε_j`
      have := (HasExp.const hN (1 : ℂ)).add (hbit.smul (-1 : ℂ))
      refine (this.congr fun u => ?_).mono ?_
      · rw [h0]
        rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (bit_le_one u j) with hb | hb <;> simp [hb]
      · simp only [norm_one, norm_neg, one_mul]; linarith
    · refine (hbit.congr fun u => ?_).mono (by linarith)
      rw [h1]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (bit_le_one u j) with hb | hb <;> simp [hb]
  have := HasExp.prod hN S _ _ h1
  rwa [prod_const] at this

/-- **P1 with a periodic weight** (the large frequencies of the proof of Theorem R): for `F` with
an expansion of norm `M`, `|Σ_{u ≤ x} Λ(u) F(u) e(γ s(u))| ≤ M K₁ (log x)^4 x^{1 - c₁‖γ‖²}`. -/
theorem P1_weighted {c₁ K₁ : ℝ} (hP1 : P1K c₁ K₁) (hK₁ : 0 ≤ K₁) {N : ℕ} {F : ℕ → ℂ} {M : ℝ}
    (hF : HasExp N F M) (γ : ℝ) {x : ℕ} (hx : 2 ≤ x) :
    ‖∑ u ∈ Icc 1 x, (Λ u : ℂ) * F u * ee (γ * s u)‖ ≤
      M * (K₁ * Real.log x ^ 4 * (x : ℝ) ^ (1 - c₁ * dnorm γ ^ 2)) := by
  obtain ⟨c, hc, hn⟩ := hF
  have hsum : ∑ u ∈ Icc 1 x, (Λ u : ℂ) * F u * ee (γ * s u) =
      ∑ h ∈ range N, c h * ∑ u ∈ Icc 1 x, (Λ u : ℂ) * ee (γ * s u + ((h : ℝ) / N) * u) := by
    simp_rw [hc, mul_sum, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun h _ => sum_congr rfl fun u _ => ?_
    rw [ee_add, show ((h : ℝ) / N) * u = (h : ℝ) * u / N by ring]
    ring
  rw [hsum]
  have hR : 0 ≤ K₁ * Real.log x ^ 4 * (x : ℝ) ^ (1 - c₁ * dnorm γ ^ 2) := by
    have : (0 : ℝ) ≤ Real.log x := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ x))
    positivity
  calc ‖∑ h ∈ range N, c h * ∑ u ∈ Icc 1 x, (Λ u : ℂ) * ee (γ * s u + ((h : ℝ) / N) * u)‖
      ≤ ∑ h ∈ range N, ‖c h‖ * (K₁ * Real.log x ^ 4 * (x : ℝ) ^ (1 - c₁ * dnorm γ ^ 2)) := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun h _ => ?_)
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hP1 γ _ x hx) (norm_nonneg _)
    _ = (∑ h ∈ range N, ‖c h‖) * (K₁ * Real.log x ^ 4 * (x : ℝ) ^ (1 - c₁ * dnorm γ ^ 2)) := by
        rw [sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hn hR

/-- **The fold, discretely** (eq:fr-fold): if `D` is even with `|D| < 2M` on `S`, then
`Σ_{u ∈ S} w(u) [D(u) = 0] = M⁻¹ Σ_{k<M} Σ_{u ∈ S} w(u) e(k D(u)/(2M))`. -/
theorem fold_even {M : ℕ} (hM : 0 < M) (S : Finset ℕ) (w : ℕ → ℝ) (D : ℕ → ℤ)
    (hD : ∀ u ∈ S, Even (D u) ∧ |D u| < 2 * M) :
    ((∑ u ∈ S, if D u = 0 then w u else 0 : ℝ) : ℂ) =
      (1 / M : ℂ) * ∑ k ∈ range M, ∑ u ∈ S, (w u : ℂ) * ee ((k : ℝ) * (D u : ℝ) / (2 * M)) := by
  rw [sum_comm, mul_sum, Complex.ofReal_sum]
  refine sum_congr rfl fun u hu => ?_
  obtain ⟨⟨m, hm⟩, hlt⟩ := hD u hu
  have hm' : D u = 2 * m := by rw [hm]; ring
  have habs : |m - 0| < M := by
    rw [hm', abs_mul, abs_two] at hlt
    rw [sub_zero]; linarith
  have h := ind_eq hM habs
  have hiff : (D u = 0) ↔ (m = 0) := by rw [hm']; omega
  rw [← mul_sum]
  have e1 : ∀ k : ℕ, ee ((k : ℝ) * (D u : ℝ) / (2 * M)) = ee ((k : ℝ) * ((m - 0 : ℤ) : ℝ) / M) := by
    intro k; congr 1; rw [hm']; push_cast; field_simp; ring
  simp_rw [e1]
  rw [← mul_assoc, mul_comm (1 / (M : ℂ)) (w u : ℂ), mul_assoc, ← h]
  by_cases h0 : m = 0
  · rw [if_pos (hiff.2 h0), if_pos h0]; simp
  · rw [if_neg (fun h' => h0 (hiff.1 h')), if_neg h0]; simp

open Classical in
/-- (eq:fr-Dw), second form: on a class, `s(u) - s(n - u) = c + 2 s(u)` with
`c = A(u) - 2 Σ_{j ∈ W} ε_j(u) - (L - |W|)`, constant on the class. -/
theorem D_eq_const_add {n L T u : ℕ} (hn : n < 2 ^ L) (hu : u < 2 ^ L) (hun : u ≤ n)
    (hC : InC n L T u) :
    (s u : ℤ) - s (n - u) = (Aw n L T u -
      2 * ∑ j ∈ (range L).filter (fun j => InW n T j), (bit u j : ℤ) -
      (L - ((range L).filter (fun j => InW n T j)).card : ℤ)) + 2 * s u := by
  rw [D_on_class hn hu hun hC]
  have hs : (s u : ℤ) = ∑ j ∈ range L, (bit u j : ℤ) := by
    rw [s_eq_sum_bit hu]; push_cast; rfl
  have hsplit := sum_filter_add_sum_filter_not (range L) (fun j => InW n T j)
    (fun j => (bit u j : ℤ))
  have hcard := card_filter_add_card_filter_not (s := range L) (fun j => InW n T j)
  rw [card_range] at hcard
  have hnot : ∑ j ∈ (range L).filter (fun j => ¬ InW n T j), (2 * (bit u j : ℤ) - 1) =
      2 * ∑ j ∈ (range L).filter (fun j => ¬ InW n T j), (bit u j : ℤ) -
        ((range L).filter (fun j => ¬ InW n T j)).card := by
    rw [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one]
  rw [hnot, hs, ← hsplit]
  have : (((range L).filter (fun j => ¬ InW n T j)).card : ℤ) =
      L - ((range L).filter (fun j => InW n T j)).card := by
    have : (((range L).filter (fun j => InW n T j)).card : ℤ) +
        ((range L).filter (fun j => ¬ InW n T j)).card = L := by exact_mod_cast hcard
    linarith
  rw [this]
  ring

open Classical in
/-- The constant of `D_eq_const_add` is the same on the class. -/
theorem const_congr {n L T u u' : ℕ} (hC : InC n L T u) (hag : AgreeW n L T u u') :
    ∑ j ∈ (range L).filter (fun j => InW n T j), (bit u' j : ℤ) =
      ∑ j ∈ (range L).filter (fun j => InW n T j), (bit u j : ℤ) := by
  classical
  refine sum_congr rfl fun j hj => ?_
  rw [mem_filter, mem_range] at hj
  rw [hag j hj.1 hj.2]

/-- `|e(y) - 1| ≤ 2π|y|`. -/
theorem norm_ee_sub_one_le' (y : ℝ) : ‖ee y - 1‖ ≤ 2 * Real.pi * |y| := by
  rw [norm_ee_sub_one]
  have := Real.abs_sin_le_abs (x := Real.pi * y)
  rw [abs_mul, abs_of_pos Real.pi_pos] at this
  linarith

/-- **The positions `O`** (eq:fr-O, pointwise): if `D = κ + 2Y + 2σ` with `0 ≤ σ ≤ m`, then
`|e(αD) - e(ακ) e(2αY)| ≤ 4π|α| m`. -/
theorem ee_split_O {α κ Y σ m : ℝ} (hσ0 : 0 ≤ σ) (hσ : σ ≤ m) :
    ‖ee (α * (κ + 2 * Y + 2 * σ)) - ee (α * κ) * ee (2 * α * Y)‖ ≤ 4 * Real.pi * |α| * m := by
  have e1 : ee (α * (κ + 2 * Y + 2 * σ)) = ee (α * κ) * ee (2 * α * Y) * ee (2 * α * σ) := by
    rw [← ee_add, ← ee_add]; congr 1; ring
  rw [e1, show ee (α * κ) * ee (2 * α * Y) * ee (2 * α * σ) - ee (α * κ) * ee (2 * α * Y) =
    ee (α * κ) * ee (2 * α * Y) * (ee (2 * α * σ) - 1) by ring, norm_mul, norm_mul, norm_ee,
    norm_ee, one_mul, one_mul]
  refine (norm_ee_sub_one_le' _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hσ0, abs_two]
  have h1 : Real.pi * |α| * σ ≤ Real.pi * |α| * m :=
    mul_le_mul_of_nonneg_left hσ (mul_nonneg Real.pi_pos.le (abs_nonneg α))
  linarith

/-- **Large frequencies on a class**: if `D(u) = c + 2 s(u)` wherever the weight `F` is nonzero and
`‖2α‖ ≥ 2η`, then `|Σ_{u ≤ x} Λ(u) F(u) e(α D(u))| ≤ M K₁ (log x)^4 x^{1 - 4 c₁ η²}`. -/
theorem large_freq_class {c₁ K₁ : ℝ} (hP1 : P1K c₁ K₁) (hK₁ : 0 ≤ K₁) (hc₁ : 0 ≤ c₁) {N : ℕ}
    {F : ℕ → ℂ} {M : ℝ} (hF : HasExp N F M) {D : ℕ → ℤ} {c : ℤ} {x : ℕ}
    (hD : ∀ u ∈ Icc 1 x, F u ≠ 0 → D u = c + 2 * s u) {α η : ℝ} (hη : 0 ≤ η)
    (hα : 2 * η ≤ dnorm (2 * α)) (hx : 2 ≤ x) :
    ‖∑ u ∈ Icc 1 x, (Λ u : ℂ) * F u * ee (α * D u)‖ ≤
      M * (K₁ * Real.log x ^ 4 * (x : ℝ) ^ (1 - 4 * c₁ * η ^ 2)) := by
  have hsum : ∑ u ∈ Icc 1 x, (Λ u : ℂ) * F u * ee (α * D u) =
      ee (α * c) * ∑ u ∈ Icc 1 x, (Λ u : ℂ) * F u * ee ((2 * α) * s u) := by
    rw [mul_sum]
    refine sum_congr rfl fun u hu => ?_
    by_cases hFu : F u = 0
    · rw [hFu]; ring
    · rw [hD u hu hFu, show ee (α * c) * ((Λ u : ℂ) * F u *
        ee ((2 * α) * s u)) = (Λ u : ℂ) * F u * (ee (α * c) * ee ((2 * α) * s u)) by ring,
        ← ee_add]
      congr 2; push_cast; ring
  rw [hsum, norm_mul, norm_ee, one_mul]
  refine (P1_weighted hP1 hK₁ hF (2 * α) hx).trans ?_
  have hM := hF.nonneg
  have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast (by omega : 1 ≤ x)
  have hlog : 0 ≤ Real.log x := Real.log_nonneg hx1
  apply mul_le_mul_of_nonneg_left _ hM
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.rpow_le_rpow_of_exponent_le hx1
  have : (2 * η) ^ 2 ≤ dnorm (2 * α) ^ 2 := pow_le_pow_left₀ (by positivity) hα 2
  nlinarith

/-- **Splitting `[1, 2^L)` into the intervals `J_τ`** (`τ < 2^{q₀}`, `B = 2^{L - q₀}`). -/
theorem sum_split_J {L q₀ : ℕ} (hq : q₀ ≤ L) {A : Type*} [AddCommMonoid A] (f : ℕ → A) :
    ∑ u ∈ Ioc 0 (2 ^ L - 1), f u =
      ∑ τ ∈ range (2 ^ q₀), ∑ u ∈ Ioc (τ * 2 ^ (L - q₀) - 1) ((τ + 1) * 2 ^ (L - q₀) - 1), f u := by
  set B := 2 ^ (L - q₀) with hBdef
  have hB : 0 < B := by positivity
  have hX : 2 ^ L = B * 2 ^ q₀ := by rw [hBdef, ← pow_add, Nat.sub_add_cancel hq]
  have hmaps : ∀ u ∈ Ioc 0 (2 ^ L - 1), u / B ∈ range (2 ^ q₀) := by
    intro u hu
    rw [mem_Ioc] at hu
    rw [mem_range, Nat.div_lt_iff_lt_mul hB, mul_comm, ← hX]
    have : 1 ≤ 2 ^ L := Nat.one_le_two_pow
    omega
  rw [← sum_fiberwise_of_maps_to hmaps]
  refine sum_congr rfl fun τ hτ => ?_
  rw [mem_range] at hτ
  congr 1
  ext u
  simp only [mem_filter, mem_Ioc]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    have hlo : τ * B ≤ u := by rw [← h3]; exact Nat.div_mul_le_self u B
    have hhi : u < (τ + 1) * B := by
      rw [← h3, mul_comm]; exact Nat.lt_mul_div_succ u hB
    omega
  · rintro ⟨h1, h2⟩
    have hhi : u < (τ + 1) * B := by
      have : 1 ≤ (τ + 1) * B := Nat.one_le_iff_ne_zero.2 (by positivity)
      omega
    have hlo : τ * B ≤ u := by
      rcases Nat.eq_zero_or_pos τ with h | h
      · subst h; simp
      · have : 1 ≤ τ * B := Nat.one_le_iff_ne_zero.2 (by positivity)
        omega
    have hτB : (τ + 1) * B ≤ 2 ^ L := by rw [hX, mul_comm B]; exact Nat.mul_le_mul_right _ hτ
    refine ⟨⟨?_, by omega⟩, Nat.div_eq_of_lt_le hlo hhi⟩
    rcases Nat.eq_zero_or_pos τ with h | h
    · subst h; omega
    · have : 1 ≤ τ * B := Nat.one_le_iff_ne_zero.2 (by positivity)
      omega

/-- On `J_τ` (`⌊u/2^{L-q₀}⌋ = τ`), the digits of `u` at `j ≥ L - q₀` are those of `τ`. -/
theorem bit_of_J {L q₀ τ u j : ℕ} (hu : u / 2 ^ (L - q₀) = τ) (hj : L - q₀ ≤ j) :
    bit u j = bit τ (j - (L - q₀)) := by
  rw [← hu, bit_div_two_pow, Nat.add_sub_cancel' hj]

theorem mem_J_div {L q₀ τ u : ℕ} (hu : u ∈ Ioc (τ * 2 ^ (L - q₀) - 1) ((τ + 1) * 2 ^ (L - q₀) - 1)) :
    u / 2 ^ (L - q₀) = τ := by
  have hB : 0 < 2 ^ (L - q₀) := by positivity
  rw [mem_Ioc] at hu
  have hhi : u < (τ + 1) * 2 ^ (L - q₀) := by
    have : 1 ≤ (τ + 1) * 2 ^ (L - q₀) := Nat.one_le_iff_ne_zero.2 (by positivity)
    omega
  have hlo : τ * 2 ^ (L - q₀) ≤ u := by
    rcases Nat.eq_zero_or_pos τ with h | h
    · subst h; simp
    · have : 1 ≤ τ * 2 ^ (L - q₀) := Nat.one_le_iff_ne_zero.2 (by positivity)
      omega
  exact Nat.div_eq_of_lt_le hlo hhi

open Classical in
/-- **The small frequencies on a class** (the paper's paragraph "Small frequencies", with
Lemma `lem:moments2` on each interval `J_τ`): for the odd `u < 2^L` with prescribed digits on
`W_low ⊆ [1, λ₀)` and on `W_top ⊆ [L - q₀, L)`,
`Σ_u Λ(u) e(θ Y′(u))` is `2^{-|W_low|} cos(πθ)^{|I|} Σ_{τ ∼ ϖ} ψ(J_τ)` up to the errors of
`moments` summed over `τ`, and `L log 2` for the even `u`. -/
theorem small_freq_class {L q₀ lam0 : ℕ} (hq : q₀ ≤ L) (hlam : 1 ≤ lam0) {B : ℝ} (hB : 0 ≤ B)
    (hT : ∀ y x : ℕ, y ≤ x → x ≤ 2 ^ L → ∀ (F : ℕ → ℂ) (M : ℝ), HasExp (2 ^ lam0) F M →
      ‖∑ u ∈ Ioc y x, (Λ u : ℂ) * F u - (psiJ y x : ℂ) * EV lam0 F‖ ≤ M * B)
    {Wlow Wtop I : Finset ℕ} (hWlow : Wlow ⊆ Ico 1 lam0) (hI : I ⊆ Ico 1 lam0)
    (hdisj : Disjoint Wlow I) (hWtop : ∀ j ∈ Wtop, L - q₀ ≤ j) (ϖ : ℕ → ℕ)
    (hϖ : ∀ j, ϖ j ≤ 1) (θ : ℝ) {t : ℝ} (ht : 0 < t) (K : ℕ) :
    ‖∑ u ∈ (Ioc 0 (2 ^ L - 1)).filter (fun u => u % 2 = 1 ∧ (∀ j ∈ Wlow, bit u j = ϖ j) ∧
          (∀ j ∈ Wtop, bit u j = ϖ j)),
        (Λ u : ℂ) * ee (θ * ∑ j ∈ I, ((bit u j : ℝ) - 1 / 2)) -
      ((1 / 2 ^ Wlow.card * Real.cos (Real.pi * θ) ^ I.card *
        ∑ τ ∈ (range (2 ^ q₀)).filter (fun τ => ∀ j ∈ Wtop, bit τ (j - (L - q₀)) = ϖ j),
          psiJ (τ * 2 ^ (L - q₀) - 1) ((τ + 1) * 2 ^ (L - q₀) - 1) : ℝ) : ℂ)‖ ≤
      2 ^ q₀ * (((lam0 : ℝ) + 2) ^ Wlow.card *
          (∑ k ∈ range (2 * K), (2 * Real.pi * |θ| * (I.card * (lam0 + 2))) ^ k / k.factorial) * B +
        ((lam0 : ℝ) + 2) ^ Wlow.card *
          ((2 * Real.pi * |θ| * (I.card * (lam0 + 2))) ^ (2 * K) / (2 * K).factorial) * B) +
      4 * ((2 * Real.pi * |θ| / t) ^ (2 * K) * Real.cosh (t / 2) ^ I.card) *
        ∑ τ ∈ (range (2 ^ q₀)).filter (fun τ => ∀ j ∈ Wtop, bit τ (j - (L - q₀)) = ϖ j),
          psiJ (τ * 2 ^ (L - q₀) - 1) ((τ + 1) * 2 ^ (L - q₀) - 1) +
      L * Real.log 2 := by
  set Bq := 2 ^ (L - q₀) with hBq
  set J : ℕ → Finset ℕ := fun τ => Ioc (τ * Bq - 1) ((τ + 1) * Bq - 1) with hJ
  set top : ℕ → Prop := fun τ => ∀ j ∈ Wtop, bit τ (j - (L - q₀)) = ϖ j with htop
  set Tset := (range (2 ^ q₀)).filter top with hTset
  set p : ℕ → ℕ → ℝ := fun j b => if b = ϖ j then 1 else 0 with hp
  set P : ℕ → ℝ := fun u => ∏ j ∈ Wlow, p j (bit u j) with hP
  set Y : ℕ → ℝ := fun u => ∑ j ∈ I, ((bit u j : ℝ) - 1 / 2) with hY
  set c0 : ℝ := Real.cos (Real.pi * θ) ^ I.card with hc0
  set E12 : ℝ := ((lam0 : ℝ) + 2) ^ Wlow.card *
      (∑ k ∈ range (2 * K), (2 * Real.pi * |θ| * (I.card * (lam0 + 2))) ^ k / k.factorial) * B +
    ((lam0 : ℝ) + 2) ^ Wlow.card *
      ((2 * Real.pi * |θ| * (I.card * (lam0 + 2))) ^ (2 * K) / (2 * K).factorial) * B with hE12
  set E3 : ℝ := (2 * Real.pi * |θ| / t) ^ (2 * K) * Real.cosh (t / 2) ^ I.card with hE3
  have hp0 : ∀ j b, 0 ≤ p j b := fun j b => by rw [hp]; dsimp only; split_ifs <;> norm_num
  have hp1 : ∀ j b, p j b ≤ 1 := fun j b => by rw [hp]; dsimp only; split_ifs <;> norm_num
  have hlow : ∀ u, (∀ j ∈ Wlow, bit u j = ϖ j) → P u = 1 := by
    intro u h
    rw [hP]; dsimp only
    exact prod_eq_one fun j hj => by rw [hp]; dsimp only; rw [if_pos (h j hj)]
  have hlow0 : ∀ u, ¬ (∀ j ∈ Wlow, bit u j = ϖ j) → P u = 0 := by
    intro u h
    push Not at h
    obtain ⟨j, hj, hne⟩ := h
    rw [hP]; dsimp only
    exact prod_eq_zero hj (by rw [hp]; dsimp only; rw [if_neg hne])
  have hMP : HasExp (2 ^ lam0) (fun u => ((P u : ℝ) : ℂ)) (((lam0 : ℝ) + 2) ^ Wlow.card) := by
    have h := hasExp_pattern (b := lam0) (S := Wlow)
      (fun j hj => (mem_Ico.1 (hWlow hj)).2) ϖ hϖ
    refine h.congr fun u => ?_
    rw [hP, Complex.ofReal_prod]
    refine prod_congr rfl fun j _ => ?_
    rw [hp]; dsimp only
    split_ifs <;> simp
  have hEP : EVr lam0 P = 1 / 2 ^ Wlow.card := by
    rw [hP, EVr_prod hlam hWlow]
    rw [prod_congr rfl (fun j _ => show (p j 0 + p j 1) / 2 = (1 / 2 : ℝ) by
      rw [hp]; dsimp only
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (hϖ j) with h | h <;> rw [h] <;> norm_num),
      prod_const, one_div_pow]
  have hXpos : 1 ≤ 2 ^ L := Nat.one_le_two_pow
  have hBq0 : 0 < Bq := by positivity
  have hJmem : ∀ τ, ∀ u ∈ J τ, u / Bq = τ := fun τ u hu => mem_J_div hu
  have hJX : ∀ τ ∈ range (2 ^ q₀), (τ + 1) * Bq - 1 ≤ 2 ^ L := by
    intro τ hτ
    rw [mem_range] at hτ
    have : (τ + 1) * Bq ≤ 2 ^ L := by
      rw [hBq, show 2 ^ L = 2 ^ (L - q₀) * 2 ^ q₀ by rw [← pow_add, Nat.sub_add_cancel hq],
        mul_comm (τ + 1)]
      exact Nat.mul_le_mul_left _ hτ
    omega
  have hJyx : ∀ τ, τ * Bq - 1 ≤ (τ + 1) * Bq - 1 := fun τ => by
    have : τ * Bq ≤ (τ + 1) * Bq := Nat.mul_le_mul_right _ (Nat.le_succ τ)
    omega
  -- the function
  set f : ℕ → ℂ := fun u => (Λ u : ℂ) * ee (θ * Y u) with hf
  set g : ℕ → ℂ := fun u => (Λ u : ℂ) * ((P u : ℂ) * ee (θ * Y u)) with hg
  set ev : ℕ → ℂ := fun u => if u % 2 = 0 then g u else 0 with hev
  -- step 1: split into the `J_τ`
  have hstep1 : ∑ u ∈ (Ioc 0 (2 ^ L - 1)).filter (fun u => u % 2 = 1 ∧ (∀ j ∈ Wlow, bit u j = ϖ j) ∧
      (∀ j ∈ Wtop, bit u j = ϖ j)), f u = ∑ τ ∈ Tset, ∑ u ∈ J τ, (g u - ev u) := by
    rw [sum_filter, sum_split_J hq, hTset, sum_filter]
    refine sum_congr rfl fun τ hτ => ?_
    by_cases htτ : top τ
    · rw [if_pos htτ]
      refine sum_congr rfl fun u hu => ?_
      have hdiv := hJmem τ u hu
      have htopu : ∀ j ∈ Wtop, bit u j = ϖ j := fun j hj => by
        rw [bit_of_J hdiv (hWtop j hj)]; exact htτ j hj
      rw [hev, hg, hf]; dsimp only
      by_cases hodd : u % 2 = 1
      · rw [if_neg (show ¬ (u % 2 = 0) by omega), sub_zero]
        by_cases hl : ∀ j ∈ Wlow, bit u j = ϖ j
        · rw [if_pos ⟨hodd, hl, htopu⟩, hlow u hl]; push_cast; ring
        · rw [if_neg (fun h => hl h.2.1), hlow0 u hl]; push_cast; ring
      · rw [if_neg (fun h => hodd h.1), if_pos (show u % 2 = 0 by omega), sub_self]
    · rw [if_neg htτ]
      refine sum_eq_zero fun u hu => ?_
      have hdiv := hJmem τ u hu
      rw [if_neg]
      rintro ⟨-, -, htopu⟩
      apply htτ
      intro j hj
      rw [← bit_of_J hdiv (hWtop j hj)]; exact htopu j hj
  -- step 2: `moments` on each `J_τ`
  have hmom : ∀ τ ∈ Tset, ‖∑ u ∈ J τ, g u -
      (psiJ (τ * Bq - 1) ((τ + 1) * Bq - 1) : ℂ) * ((EVr lam0 P : ℂ) * (Real.cos (Real.pi * θ) : ℂ) ^ I.card)‖ ≤
      E12 + 4 * psiJ (τ * Bq - 1) ((τ + 1) * Bq - 1) * E3 := by
    intro τ hτ
    have hτr : τ ∈ range (2 ^ q₀) := (mem_filter.1 hτ).1
    have hm := moments hlam (hT _ _ (hJyx τ) (hJX τ hτr)) hB hI hWlow hdisj p hp0 hp1 hMP θ ht K
    exact hm
  -- step 3: assemble
  have hEvτ : ∀ τ, ‖∑ u ∈ J τ, ev u‖ ≤ ∑ u ∈ J τ, (if u % 2 = 0 then Λ u else 0) := by
    intro τ
    refine (norm_sum_le _ _).trans (sum_le_sum fun u _ => ?_)
    rw [hev]; dsimp only
    split_ifs
    · rw [hg]; dsimp only
      rw [norm_mul, norm_mul, norm_ee, mul_one, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg vonMangoldt_nonneg]
      have hP01 : ‖P u‖ ≤ 1 := by
        rw [Real.norm_of_nonneg (prod_nonneg fun j _ => hp0 j _)]
        exact prod_le_one₀ (fun j _ => hp0 j _) (fun j _ => hp1 j _)
      calc Λ u * ‖P u‖ ≤ Λ u * 1 := mul_le_mul_of_nonneg_left hP01 vonMangoldt_nonneg
        _ = Λ u := mul_one _
    · simp
  have hEvsum : ∑ τ ∈ Tset, ∑ u ∈ J τ, (if u % 2 = 0 then Λ u else 0) ≤ L * Real.log 2 := by
    calc ∑ τ ∈ Tset, ∑ u ∈ J τ, (if u % 2 = 0 then Λ u else 0)
        ≤ ∑ τ ∈ range (2 ^ q₀), ∑ u ∈ J τ, (if u % 2 = 0 then Λ u else 0) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun τ _ _ =>
            sum_nonneg fun u _ => by split_ifs; exacts [vonMangoldt_nonneg, le_rfl])
      _ = ∑ u ∈ Ioc 0 (2 ^ L - 1), (if u % 2 = 0 then Λ u else 0) := (sum_split_J hq _).symm
      _ = ∑ u ∈ (Ioc 0 (2 ^ L - 1)).filter (fun u => u % 2 = 0), Λ u := by rw [sum_filter]
      _ ≤ L * Real.log 2 := sum_even_vonMangoldt_le _ (fun u hu => by
          rw [mem_Ioc] at hu; omega)
  rw [hstep1]
  have hcardT : (Tset.card : ℝ) ≤ 2 ^ q₀ := by
    have := card_le_card (filter_subset top (range (2 ^ q₀)))
    rw [card_range] at this
    exact_mod_cast this
  have hE12 : 0 ≤ E12 := by positivity
  set ψτ : ℕ → ℝ := fun τ => psiJ (τ * Bq - 1) ((τ + 1) * Bq - 1) with hψτ
  have hrw : ∑ τ ∈ Tset, ∑ u ∈ J τ, (g u - ev u) -
      ((1 / 2 ^ Wlow.card * c0 * ∑ τ ∈ Tset, ψτ τ : ℝ) : ℂ) =
      ∑ τ ∈ Tset, (∑ u ∈ J τ, g u - (ψτ τ : ℂ) * (((1 / 2 ^ Wlow.card : ℝ) : ℂ) *
        (Real.cos (Real.pi * θ) : ℂ) ^ I.card)) - ∑ τ ∈ Tset, ∑ u ∈ J τ, ev u := by
    simp_rw [sum_sub_distrib]
    rw [hc0]
    push_cast
    rw [mul_sum]
    ring_nf
  rw [hrw]
  refine (norm_sub_le _ _).trans ?_
  have h1 : ‖∑ τ ∈ Tset, (∑ u ∈ J τ, g u - (ψτ τ : ℂ) * (((1 / 2 ^ Wlow.card : ℝ) : ℂ) *
        (Real.cos (Real.pi * θ) : ℂ) ^ I.card))‖ ≤ ∑ τ ∈ Tset, (E12 + 4 * ψτ τ * E3) := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun τ hτ => ?_)
    have := hmom τ hτ
    rw [hEP] at this
    exact this
  have h2 : ‖∑ τ ∈ Tset, ∑ u ∈ J τ, ev u‖ ≤ L * Real.log 2 :=
    (norm_sum_le _ _).trans ((sum_le_sum fun τ _ => hEvτ τ).trans hEvsum)
  have h3 : ∑ τ ∈ Tset, (E12 + 4 * ψτ τ * E3) ≤ 2 ^ q₀ * E12 + 4 * E3 * ∑ τ ∈ Tset, ψτ τ := by
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_sum]
    have : ∑ i ∈ Tset, 4 * ψτ i * E3 = ∑ i ∈ Tset, 4 * E3 * ψτ i :=
      sum_congr rfl fun i _ => by ring
    rw [this]
    have := mul_le_mul_of_nonneg_right hcardT hE12
    linarith
  linarith

/-- **One pattern** (the paper's paragraph "One pattern", with the integral over `α` replaced by the
average over `α_k = k/(2M)`): if at every `k < M` the sum `Σ_{u ∈ S} w(u) e(α_k D(u))` is within
`E` of the model `M_ϖ e(α_k κ) cos(2πα_k)^ℓ` (the paper: within `E_S` at small `α_k`, and both
are small at large `α_k`), with `κ = ℓ - 2j`, then
`Σ_{u ∈ S, D(u) = 0} w(u) ≥ M_ϖ 2^{-ℓ} C(ℓ, j) - E`. -/
theorem pattern_count {M ℓ j : ℕ} (hM : ℓ < M) (hj : j ≤ ℓ) (S : Finset ℕ) (w : ℕ → ℝ)
    (D : ℕ → ℤ) (hD : ∀ u ∈ S, Even (D u) ∧ |D u| < 2 * M) (Mϖ E : ℝ)
    (hE : ∀ k < M, ‖∑ u ∈ S, (w u : ℂ) * ee ((k : ℝ) * (D u : ℝ) / (2 * M)) -
        (Mϖ : ℂ) * (ee ((k : ℝ) * ((ℓ : ℝ) - 2 * j) / (2 * M)) *
          (Real.cos (2 * Real.pi * ((k : ℝ) / (2 * M))) : ℂ) ^ ℓ)‖ ≤ E) :
    Mϖ * (ℓ.choose j / 2 ^ ℓ) - E ≤ ∑ u ∈ S, if D u = 0 then w u else 0 := by
  have hM0 : 0 < M := by omega
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM0
  have hfold := fold_even hM0 S w D hD
  have hmodel := model_fold hM hj
  have hdiff : ((∑ u ∈ S, if D u = 0 then w u else 0 : ℝ) : ℂ) -
      ((Mϖ * (ℓ.choose j / 2 ^ ℓ) : ℝ) : ℂ) =
      (1 / M : ℂ) * ∑ k ∈ range M, (∑ u ∈ S, (w u : ℂ) * ee ((k : ℝ) * (D u : ℝ) / (2 * M)) -
        (Mϖ : ℂ) * (ee ((k : ℝ) * ((ℓ : ℝ) - 2 * j) / (2 * M)) *
          (Real.cos (2 * Real.pi * ((k : ℝ) / (2 * M))) : ℂ) ^ ℓ)) := by
    rw [hfold, sum_sub_distrib, mul_sub, ← mul_sum, mul_left_comm, hmodel]
    push_cast
    ring
  have hnorm : ‖((∑ u ∈ S, if D u = 0 then w u else 0 : ℝ) : ℂ) -
      ((Mϖ * (ℓ.choose j / 2 ^ ℓ) : ℝ) : ℂ)‖ ≤ E := by
    rw [hdiff, norm_mul]
    have h1 : ‖(1 / M : ℂ)‖ = 1 / M := by rw [norm_div, norm_one]; simp
    rw [h1]
    calc 1 / (M : ℝ) * ‖∑ k ∈ range M, (∑ u ∈ S, (w u : ℂ) * ee ((k : ℝ) * (D u : ℝ) / (2 * M)) -
          (Mϖ : ℂ) * (ee ((k : ℝ) * ((ℓ : ℝ) - 2 * j) / (2 * M)) *
            (Real.cos (2 * Real.pi * ((k : ℝ) / (2 * M))) : ℂ) ^ ℓ))‖
        ≤ 1 / (M : ℝ) * ∑ k ∈ range M, E :=
          mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
            (sum_le_sum fun k hk => hE k (mem_range.1 hk))) (by positivity)
      _ = E := by rw [sum_const, card_range, nsmul_eq_mul]; field_simp
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le] at hnorm
  linarith [hnorm.1]

/-- **Centering**: for even `D`, `e(α D) = e((α - 1/2) D)`; and for `κ ≡ ℓ (mod 2)`,
`e(ακ) cos(2πα)^ℓ = e((α - 1/2)κ) cos(2π(α - 1/2))^ℓ`. So the frequencies `α_k > 1/2 - η` are the
small frequencies `α_k - 1/2 ∈ (-η, 0]`. -/
theorem ee_center_even {D : ℤ} (hD : Even D) (α : ℝ) : ee (α * D) = ee ((α - 1 / 2) * D) := by
  obtain ⟨m, rfl⟩ := hD
  rw [show (α - 1 / 2) * ((m + m : ℤ) : ℝ) = α * ((m + m : ℤ) : ℝ) + ((-m : ℤ) : ℝ) by
    push_cast; ring, ee_add, (ee_eq_one_iff _).2 ⟨-m, rfl⟩, mul_one]

theorem model_center {κ : ℤ} {ℓ : ℕ} (hκ : Even (κ - ℓ)) (α : ℝ) :
    ee (α * κ) * (Real.cos (2 * Real.pi * α) : ℂ) ^ ℓ =
      ee ((α - 1 / 2) * κ) * (Real.cos (2 * Real.pi * (α - 1 / 2)) : ℂ) ^ ℓ := by
  have hcos : Real.cos (2 * Real.pi * (α - 1 / 2)) = -Real.cos (2 * Real.pi * α) := by
    rw [show 2 * Real.pi * (α - 1 / 2) = 2 * Real.pi * α - Real.pi by ring, Real.cos_sub_pi]
  obtain ⟨m, hm⟩ := hκ
  have hκ' : κ = ℓ + 2 * m := by omega
  have he : ee ((α - 1 / 2) * κ) = ee (α * κ) * (-1) ^ ℓ := by
    rw [show (α - 1 / 2) * (κ : ℝ) = α * κ + ((-m - ℓ : ℤ) : ℝ) + ((ℓ : ℝ) * (1 / 2)) by
      rw [hκ']; push_cast; ring, ee_add, ee_add, (ee_eq_one_iff _).2 ⟨-m - ℓ, rfl⟩, mul_one,
      ee_mul_nat, ee_half]
  rw [he, hcos, Complex.ofReal_neg, neg_pow]
  have h1 : ((-1 : ℂ) ^ ℓ) * ((-1 : ℂ) ^ ℓ) = 1 := by rw [← mul_pow]; norm_num
  linear_combination (-(ee (α * κ) * (Real.cos (2 * Real.pi * α) : ℂ) ^ ℓ)) * h1

/-- **Small frequencies for one pattern** (the paper's (eq:fr-O) and the following paragraph): if
`D = κ + 2Y + 2σ` with `0 ≤ σ ≤ m` on `S ⊆ S'`, the weight of `S' \ S` is at most `R`, and
`Σ_{u ∈ S'} w(u) e(2αY(u))` is within `E'` of `z`, then
`|Σ_{u ∈ S} w(u) e(αD(u)) - e(ακ) z| ≤ 4π|α| m Σ_S w + R + E'`. -/
theorem small_glue {S S' : Finset ℕ} (hSS : S ⊆ S') (w : ℕ → ℝ) (hw : ∀ u, 0 ≤ w u) {κ m : ℝ}
    {Y σ : ℕ → ℝ} {D : ℕ → ℤ} (hD : ∀ u ∈ S, (D u : ℝ) = κ + 2 * Y u + 2 * σ u)
    (hσ : ∀ u ∈ S, 0 ≤ σ u ∧ σ u ≤ m) (α : ℝ) {z : ℂ} {E' R : ℝ}
    (hfull : ‖∑ u ∈ S', (w u : ℂ) * ee (2 * α * Y u) - z‖ ≤ E')
    (hrest : ∑ u ∈ S' \ S, w u ≤ R) :
    ‖∑ u ∈ S, (w u : ℂ) * ee (α * D u) - ee (α * κ) * z‖ ≤
      4 * Real.pi * |α| * m * ∑ u ∈ S, w u + R + E' := by
  have h1 : ‖∑ u ∈ S, (w u : ℂ) * ee (α * D u) -
      ee (α * κ) * ∑ u ∈ S, (w u : ℂ) * ee (2 * α * Y u)‖ ≤ 4 * Real.pi * |α| * m * ∑ u ∈ S, w u := by
    rw [mul_sum, ← sum_sub_distrib, mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun u hu => ?_)
    rw [show (w u : ℂ) * ee (α * D u) - ee (α * κ) * ((w u : ℂ) * ee (2 * α * Y u)) =
      (w u : ℂ) * (ee (α * D u) - ee (α * κ) * ee (2 * α * Y u)) by ring, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg (hw u), hD u hu]
    have := ee_split_O (α := α) (κ := κ) (Y := Y u) (hσ u hu).1 (hσ u hu).2
    calc w u * ‖ee (α * (κ + 2 * Y u + 2 * σ u)) - ee (α * κ) * ee (2 * α * Y u)‖
        ≤ w u * (4 * Real.pi * |α| * m) := mul_le_mul_of_nonneg_left this (hw u)
      _ = 4 * Real.pi * |α| * m * w u := by ring
  have h2 : ‖∑ u ∈ S, (w u : ℂ) * ee (2 * α * Y u) - z‖ ≤ R + E' := by
    rw [← sum_sdiff hSS] at hfull
    have h3 : ‖∑ u ∈ S' \ S, (w u : ℂ) * ee (2 * α * Y u)‖ ≤ R := by
      refine (norm_sum_le _ _).trans (le_trans (sum_le_sum fun u _ => ?_) hrest)
      rw [norm_mul, norm_ee, mul_one, Complex.norm_real, Real.norm_of_nonneg (hw u)]
    calc ‖∑ u ∈ S, (w u : ℂ) * ee (2 * α * Y u) - z‖
        = ‖(∑ u ∈ S' \ S, (w u : ℂ) * ee (2 * α * Y u) + ∑ u ∈ S, (w u : ℂ) * ee (2 * α * Y u) - z) -
            ∑ u ∈ S' \ S, (w u : ℂ) * ee (2 * α * Y u)‖ := by ring_nf
      _ ≤ E' + R := (norm_sub_le _ _).trans (add_le_add hfull h3)
      _ = R + E' := by ring
  calc ‖∑ u ∈ S, (w u : ℂ) * ee (α * D u) - ee (α * κ) * z‖
      = ‖(∑ u ∈ S, (w u : ℂ) * ee (α * D u) - ee (α * κ) * ∑ u ∈ S, (w u : ℂ) * ee (2 * α * Y u)) +
          ee (α * κ) * (∑ u ∈ S, (w u : ℂ) * ee (2 * α * Y u) - z)‖ := by ring_nf
    _ ≤ 4 * Real.pi * |α| * m * ∑ u ∈ S, w u + 1 * (R + E') := by
        refine (norm_add_le _ _).trans (add_le_add h1 ?_)
        rw [norm_mul, norm_ee]
        exact mul_le_mul_of_nonneg_left h2 zero_le_one
    _ = _ := by ring

/-- **The choice of `μ`** (Section `sec:fr-param`): fewer than `r₀` points miss at least one of
`r₀` pairwise disjoint sets. -/
theorem exists_missed {A : Finset ℕ} {r₀ : ℕ} (hA : A.card < r₀) (Ω : ℕ → Set ℕ)
    (hdisj : ∀ t t', t < r₀ → t' < r₀ → t ≠ t' → Disjoint (Ω t) (Ω t')) :
    ∃ t < r₀, ∀ a ∈ A, a ∉ Ω t := by
  classical
  by_contra h
  push Not at h
  choose f hfA hfΩ using h
  have hinj : Set.InjOn (fun t => if ht : t < r₀ then f t ht else 0) (range r₀ : Set ℕ) := by
    intro t ht t' ht' heq
    simp only [coe_range, Set.mem_Iio] at ht ht'
    simp only [dif_pos ht, dif_pos ht'] at heq
    by_contra hne
    exact Set.disjoint_left.1 (hdisj t t' ht ht' hne) (hfΩ t ht) (heq ▸ hfΩ t' ht')
  have hsub : (range r₀).image (fun t => if ht : t < r₀ then f t ht else 0) ⊆ A := by
    intro a ha
    obtain ⟨t, ht, rfl⟩ := mem_image.1 ha
    rw [mem_range] at ht
    simp only [dif_pos ht]
    exact hfA t ht
  have := card_le_card hsub
  rw [card_image_of_injOn hinj, card_range] at this
  omega

/-- **Every collar lies low or at the top** (Section `sec:fr-param`): if no run start `k ≥ 1`
lies in `(λ₀ - T, L - μ/4)` with `λ₀ = L - μ`, then every position `j` of `W` has `j < λ₀` or
`j ≥ L - q₀` (`μ ≤ 4 q₀`), provided `T ≤ λ₀`. -/
theorem W_low_or_top {n L T μ q₀ : ℕ} (hTl : T ≤ L - μ) (hq : μ ≤ 4 * q₀)
    (hfree : ∀ k, IsRunStart n k → 1 ≤ k → ¬ (L - μ < k + T ∧ 4 * k < 4 * L - μ)) :
    ∀ j, InW n T j → j < L - μ ∨ L - q₀ ≤ j := by
  intro j hj
  obtain ⟨k, hk, hkj, hjk, -⟩ := hj
  rcases Nat.eq_zero_or_pos k with h0 | h0
  · left; subst h0; omega
  · have := hfree k hk h0
    rw [not_and_or] at this
    rcases this with h | h
    · left; omega
    · right; omega

open Classical in
/-- `|W| ≤ r T`: the collars have at most `T` positions each. -/
theorem card_W_le (n L T : ℕ) :
    ((range L).filter (fun j => InW n T j)).card ≤
      ((range L).filter (fun k => IsRunStart n k)).card * T := by
  have key : (range L).filter (fun j => InW n T j) ⊆
      ((range L).filter (fun k => IsRunStart n k)).biUnion (fun k => Ico k (k + T)) := by
    intro j hj
    rw [mem_filter, mem_range] at hj
    obtain ⟨hjL, k, hk, hkj, hjk, -⟩ := hj
    rw [mem_biUnion]
    exact ⟨k, mem_filter.2 ⟨mem_range.2 (by omega), hk⟩, mem_Ico.2 ⟨hkj, hjk⟩⟩
  calc ((range L).filter (fun j => InW n T j)).card
      ≤ (((range L).filter (fun k => IsRunStart n k)).biUnion (fun k => Ico k (k + T))).card :=
        card_le_card key
    _ ≤ ∑ k ∈ (range L).filter (fun k => IsRunStart n k), (Ico k (k + T)).card := card_biUnion_le
    _ = ((range L).filter (fun k => IsRunStart n k)).card * T := by
        rw [sum_congr rfl fun k _ => by rw [Nat.card_Ico, Nat.add_sub_cancel_left], sum_const,
          smul_eq_mul]

open Classical in
/-- **The good `u`** (proof of Theorem R, "Summing over the patterns"): by Lemma `lem:parity` and
(eq:fr-Cc), at least `2^{L-4} - r 2^{L-T}` odd `u ≤ n` in `𝒞` have `s(u) - s(n - u)` even
(stated as `2^L ≤ 16 (#good + r 2^{L-T})`). -/
theorem count_good {n : ℕ} (hn : 2 ≤ n) (hmer : ¬ ∃ k, Odd k ∧ n = 2 ^ k - 1)
    (hpow : ¬ ∃ j, n = 4 ^ j) (T : ℕ) :
    2 ^ n.size ≤ 16 * (((range (n + 1)).filter (fun u => u % 2 = 1 ∧
        Even ((s u : ℤ) - s (n - u)) ∧ InC n n.size T u)).card +
      ((range n.size).filter (fun k => IsRunStart n k)).card * 2 ^ (n.size - T)) := by
  have hpar := lemma_parity_III hn hmer hpow
  have hnL : n < 2 ^ n.size := Nat.lt_size_self n
  have hsplit := card_filter_add_card_filter_not (s := (range (n + 1)).filter
    (fun u => u % 2 = 1 ∧ Even ((s u : ℤ) - s (n - u)))) (fun u => InC n n.size T u)
  have hbad : ((range (n + 1)).filter (fun u => u % 2 = 1 ∧ Even ((s u : ℤ) - s (n - u)))).filter
      (fun u => ¬ InC n n.size T u) ⊆ (range (2 ^ n.size)).filter (fun u => ¬ InC n n.size T u) := by
    intro u hu
    simp only [mem_filter, mem_range] at hu ⊢
    exact ⟨by omega, hu.2⟩
  have hbadc := (card_le_card hbad).trans (card_not_InC_le n n.size T)
  have hgood : ((range (n + 1)).filter (fun u => u % 2 = 1 ∧ Even ((s u : ℤ) - s (n - u)))).filter
      (fun u => InC n n.size T u) = (range (n + 1)).filter (fun u => u % 2 = 1 ∧
        Even ((s u : ℤ) - s (n - u)) ∧ InC n n.size T u) := by
    rw [filter_filter]; congr 1; ext u; tauto
  rw [hgood] at hsplit
  omega

/-- **The prime powers** (end of the proof of Theorem R): the non-prime `u ≤ x` contribute at most
`√x · log₂ x · log x` to `ψ(x)`. -/
theorem sum_nonprime_Icc (x : ℕ) :
    ∑ u ∈ (Icc 1 x).filter (fun u => ¬ u.Prime), Λ u ≤
      Real.sqrt x * Nat.log 2 x * Real.log x := by
  classical
  set A := (Icc 1 x).filter (fun u => ¬ u.Prime) with hA
  set S := A.filter (fun u => Λ u ≠ 0) with hS
  have hsum : ∑ u ∈ A, Λ u = ∑ u ∈ S, Λ u := (sum_filter_ne_zero _).symm
  set φ : ℕ → ℕ × ℕ := fun u => (u.minFac, u.factorization u.minFac) with hφ
  have hpp : ∀ u ∈ S, ∃ p k, p.Prime ∧ 2 ≤ k ∧ p ^ k = u ∧ u ≤ x := by
    intro u hu
    simp only [hS, hA, mem_filter, mem_Icc] at hu
    obtain ⟨⟨⟨-, hux⟩, hnp⟩, hΛ⟩ := hu
    rw [vonMangoldt_ne_zero_iff, isPrimePow_nat_iff] at hΛ
    obtain ⟨p, k, hp, hk, rfl⟩ := hΛ
    refine ⟨p, k, hp, ?_, rfl, hux⟩
    by_contra h
    have : k = 1 := by omega
    subst this
    exact hnp (by simpa using hp)
  have hφu : ∀ u ∈ S, ∀ p k, p.Prime → 2 ≤ k → p ^ k = u → φ u = (p, k) := by
    intro u _ p k hp hk hu
    subst hu
    rw [hφ]; dsimp only
    rw [hp.pow_minFac (by omega), hp.factorization_pow, Finsupp.single_eq_same]
  have hinj : Set.InjOn φ (S : Set ℕ) := by
    intro u hu v hv huv
    obtain ⟨p, k, hp, hk, rfl, -⟩ := hpp u hu
    obtain ⟨q, l, hq, hl, rfl, -⟩ := hpp v hv
    rw [hφu _ hu p k hp hk rfl, hφu _ hv q l hq hl rfl] at huv
    simp only [Prod.mk.injEq] at huv
    rw [huv.1, huv.2]
  have himg : S.image φ ⊆ (Icc 1 (Nat.sqrt x)) ×ˢ (Icc 1 (Nat.log 2 x)) := by
    intro z hz
    obtain ⟨u, hu, rfl⟩ := mem_image.1 hz
    obtain ⟨p, k, hp, hk, hpk, hux⟩ := hpp u hu
    rw [hφu u hu p k hp hk hpk, mem_product, mem_Icc, mem_Icc]
    have hp2 : 2 ≤ p := hp.two_le
    have hpx : p * p ≤ x := by
      calc p * p = p ^ 2 := by ring
        _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk
        _ = u := hpk
        _ ≤ x := hux
    refine ⟨⟨hp.pos, Nat.le_sqrt.2 hpx⟩, by omega, ?_⟩
    apply Nat.le_log_of_pow_le (by norm_num)
    calc 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp2 k
      _ = u := hpk
      _ ≤ x := hux
  have hcard : (S.card : ℝ) ≤ Nat.sqrt x * Nat.log 2 x := by
    have h1 := card_le_card himg
    rw [card_image_of_injOn hinj, card_product, Nat.card_Icc, Nat.card_Icc] at h1
    have : S.card ≤ Nat.sqrt x * Nat.log 2 x := by
      calc S.card ≤ (Nat.sqrt x + 1 - 1) * (Nat.log 2 x + 1 - 1) := h1
        _ = Nat.sqrt x * Nat.log 2 x := by simp
    exact_mod_cast this
  have hterm : ∀ u ∈ S, Λ u ≤ Real.log x := by
    intro u hu
    obtain ⟨p, k, hp, hk, hpk, hux⟩ := hpp u hu
    have hu1 : (1 : ℝ) ≤ u := by
      rw [← hpk]; exact_mod_cast Nat.one_le_pow _ _ hp.pos
    exact vonMangoldt_le_log.trans (Real.log_le_log (by linarith) (by exact_mod_cast hux))
  have hsqrt : (Nat.sqrt x : ℝ) ≤ Real.sqrt x := by
    rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
    exact_mod_cast Nat.sqrt_le' x
  have hlog0 : 0 ≤ Real.log x := by
    rcases Nat.eq_zero_or_pos x with h | h
    · subst h; simp
    · exact Real.log_nonneg (by exact_mod_cast h)
  rw [hsum]
  calc ∑ u ∈ S, Λ u ≤ ∑ u ∈ S, Real.log x := sum_le_sum hterm
    _ = S.card * Real.log x := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (Nat.sqrt x * Nat.log 2 x) * Real.log x := mul_le_mul_of_nonneg_right hcard hlog0
    _ ≤ Real.sqrt x * Nat.log 2 x * Real.log x := by
        apply mul_le_mul_of_nonneg_right _ hlog0
        exact mul_le_mul_of_nonneg_right hsqrt (Nat.cast_nonneg _)

/-- **One pattern, from estimates at small and large `α`**: if `D` is even with `|D| < 2M` on `S`,
`κ = ℓ - 2j`, `ℓ < M`, and
* for `|α| ≤ η`: `|Σ_S w e(αD) - M_ϖ e(ακ) cos(2πα)^ℓ| ≤ E_S`,
* for `η < α < 1/2 - η`: `|Σ_S w e(αD)| ≤ E_L`,
then `Σ_{u ∈ S, D(u) = 0} w(u) ≥ M_ϖ 2^{-ℓ} C(ℓ, j) - (E_S + E_L + M_ϖ e^{-π²η²ℓ})`. -/
theorem pattern_count' {M ℓ j : ℕ} (hM : ℓ < M) (hj : j ≤ ℓ) (S : Finset ℕ) (w : ℕ → ℝ)
    (D : ℕ → ℤ) (hD : ∀ u ∈ S, Even (D u) ∧ |D u| < 2 * M) {Mϖ η ES EL : ℝ} (hMϖ : 0 ≤ Mϖ)
    (hη : 0 ≤ η) (hη1 : 2 * Real.pi * η ≤ 1) (hES : 0 ≤ ES) (hEL : 0 ≤ EL)
    (hsmall : ∀ α : ℝ, |α| ≤ η → ‖∑ u ∈ S, (w u : ℂ) * ee (α * D u) -
        (Mϖ : ℂ) * (ee (α * ((ℓ : ℝ) - 2 * j)) * (Real.cos (2 * Real.pi * α) : ℂ) ^ ℓ)‖ ≤ ES)
    (hlarge : ∀ α : ℝ, η < α → α < 1 / 2 - η → ‖∑ u ∈ S, (w u : ℂ) * ee (α * D u)‖ ≤ EL) :
    Mϖ * (ℓ.choose j / 2 ^ ℓ) - (ES + EL + Mϖ * Real.exp (-(Real.pi ^ 2 * η ^ 2 * ℓ))) ≤
      ∑ u ∈ S, if D u = 0 then w u else 0 := by
  have hM0 : 0 < M := by omega
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM0
  have hτ0 : 0 ≤ Mϖ * Real.exp (-(Real.pi ^ 2 * η ^ 2 * ℓ)) := by positivity
  apply pattern_count hM hj S w D hD
  intro k hk
  set α : ℝ := (k : ℝ) / (2 * M) with hα
  have hα0 : 0 ≤ α := by positivity
  have hα1 : α < 1 / 2 := by
    rw [hα, div_lt_iff₀ (by positivity)]
    have : (k : ℝ) < M := by exact_mod_cast hk
    linarith
  have harg : ∀ u, (k : ℝ) * (D u : ℝ) / (2 * M) = α * D u := fun u => by rw [hα]; ring
  have harg2 : (k : ℝ) * ((ℓ : ℝ) - 2 * j) / (2 * M) = α * ((ℓ : ℝ) - 2 * j) := by rw [hα]; ring
  simp_rw [harg, harg2]
  have hκ : Even (((ℓ : ℤ) - 2 * j) - ℓ) := ⟨-(j : ℤ), by ring⟩
  rcases le_or_gt α η with hs | hs
  · -- small `α`
    exact (hsmall α (by rw [abs_of_nonneg hα0]; exact hs)).trans (by linarith)
  rcases le_or_gt (1 / 2 - η) α with hs' | hs'
  · -- `α` near `1/2`: center
    have hc := hsmall (α - 1 / 2) (by rw [abs_le]; constructor <;> linarith)
    have hsum : ∑ u ∈ S, (w u : ℂ) * ee (α * D u) = ∑ u ∈ S, (w u : ℂ) * ee ((α - 1 / 2) * D u) := by
      refine sum_congr rfl fun u hu => ?_
      rw [ee_center_even (hD u hu).1]
    have hmod := model_center (κ := (ℓ : ℤ) - 2 * j) hκ α
    rw [show (((ℓ : ℤ) - 2 * j : ℤ) : ℝ) = (ℓ : ℝ) - 2 * j by push_cast; ring] at hmod
    rw [hsum, hmod]
    exact hc.trans (by linarith)
  · -- large `α`
    have hL := hlarge α hs hs'
    have htail := cos_tail hη hη1 hs.le hs'.le ℓ
    have hmodel : ‖(Mϖ : ℂ) * (ee (α * ((ℓ : ℝ) - 2 * j)) * (Real.cos (2 * Real.pi * α) : ℂ) ^ ℓ)‖ ≤
        Mϖ * Real.exp (-(Real.pi ^ 2 * η ^ 2 * ℓ)) := by
      rw [norm_mul, norm_mul, norm_ee, one_mul, norm_pow, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg hMϖ, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left htail hMϖ
    calc _ ≤ ‖∑ u ∈ S, (w u : ℂ) * ee (α * D u)‖ + ‖(Mϖ : ℂ) * (ee (α * ((ℓ : ℝ) - 2 * j)) *
          (Real.cos (2 * Real.pi * α) : ℂ) ^ ℓ)‖ := norm_sub_le _ _
      _ ≤ EL + Mϖ * Real.exp (-(Real.pi ^ 2 * η ^ 2 * ℓ)) := add_le_add hL hmodel
      _ ≤ _ := by linarith

/-- **Splitting the digit sum** over a partition `range L = W ∪ I ∪ O`: for `u < 2^L` and
`D = c + 2 s(u)`, `D = (c + 2 Σ_W ε_j(u) + |I|) + 2 Y(u) + 2 σ(u)` with
`Y = Σ_I (ε_j - 1/2)` and `σ = Σ_O ε_j`. -/
theorem D_decomp {L u : ℕ} (hu : u < 2 ^ L) {W I O : Finset ℕ}
    (hcover : W ∪ I ∪ O = range L) (hWI : Disjoint W I) (hWO : Disjoint W O)
    (hIO : Disjoint I O) {c : ℤ} {D : ℤ} (hD : D = c + 2 * s u) :
    (D : ℝ) = ((c : ℝ) + 2 * ∑ j ∈ W, (bit u j : ℝ) + I.card) +
      2 * ∑ j ∈ I, ((bit u j : ℝ) - 1 / 2) + 2 * ∑ j ∈ O, (bit u j : ℝ) := by
  have hs : (s u : ℝ) = ∑ j ∈ range L, (bit u j : ℝ) := by
    rw [s_eq_sum_bit hu]; push_cast; rfl
  rw [← hcover, sum_union (disjoint_union_left.2 ⟨hWO, hIO⟩), sum_union hWI] at hs
  rw [hD]
  push_cast
  rw [hs, sum_sub_distrib, sum_const, nsmul_eq_mul]
  ring

open Classical in
/-- `|A(u)| ≤ |W|`. -/
theorem abs_Aw_le (n L T u : ℕ) :
    |Aw n L T u| ≤ ((range L).filter (fun j => InW n T j)).card := by
  unfold Aw
  calc |∑ j ∈ (range L).filter (fun j => InW n T j ∧ carry n u j ≠ bit n j), (2 * (bit u j : ℤ) - 1)|
      ≤ ∑ j ∈ (range L).filter (fun j => InW n T j ∧ carry n u j ≠ bit n j),
          |2 * (bit u j : ℤ) - 1| := abs_sum_le_sum_abs _ _
    _ = ∑ j ∈ (range L).filter (fun j => InW n T j ∧ carry n u j ≠ bit n j), (1 : ℤ) := by
        refine sum_congr rfl fun j _ => ?_
        rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (bit_le_one u j) with h | h <;> rw [h] <;> norm_num
    _ = ((range L).filter (fun j => InW n T j ∧ carry n u j ≠ bit n j)).card := by simp
    _ ≤ ((range L).filter (fun j => InW n T j)).card := by
        exact_mod_cast card_le_card (fun j hj => by
          simp only [mem_filter] at hj ⊢; exact ⟨hj.1, hj.2.1⟩)

/-- `pattern_count` with an error depending on `k`. -/
theorem pattern_count_k {M ℓ j : ℕ} (hM : ℓ < M) (hj : j ≤ ℓ) (S : Finset ℕ) (w : ℕ → ℝ)
    (D : ℕ → ℤ) (hD : ∀ u ∈ S, Even (D u) ∧ |D u| < 2 * M) (Mϖ : ℝ) (E : ℕ → ℝ)
    (hE : ∀ k < M, ‖∑ u ∈ S, (w u : ℂ) * ee ((k : ℝ) * (D u : ℝ) / (2 * M)) -
        (Mϖ : ℂ) * (ee ((k : ℝ) * ((ℓ : ℝ) - 2 * j) / (2 * M)) *
          (Real.cos (2 * Real.pi * ((k : ℝ) / (2 * M))) : ℂ) ^ ℓ)‖ ≤ E k) :
    Mϖ * (ℓ.choose j / 2 ^ ℓ) - 1 / M * ∑ k ∈ range M, E k ≤
      ∑ u ∈ S, if D u = 0 then w u else 0 := by
  have hM0 : 0 < M := by omega
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM0
  have hfold := fold_even hM0 S w D hD
  have hmodel := model_fold hM hj
  have hdiff : ((∑ u ∈ S, if D u = 0 then w u else 0 : ℝ) : ℂ) -
      ((Mϖ * (ℓ.choose j / 2 ^ ℓ) : ℝ) : ℂ) =
      (1 / M : ℂ) * ∑ k ∈ range M, (∑ u ∈ S, (w u : ℂ) * ee ((k : ℝ) * (D u : ℝ) / (2 * M)) -
        (Mϖ : ℂ) * (ee ((k : ℝ) * ((ℓ : ℝ) - 2 * j) / (2 * M)) *
          (Real.cos (2 * Real.pi * ((k : ℝ) / (2 * M))) : ℂ) ^ ℓ)) := by
    rw [hfold, sum_sub_distrib, mul_sub, ← mul_sum, mul_left_comm, hmodel]
    push_cast
    ring
  have hnorm : ‖((∑ u ∈ S, if D u = 0 then w u else 0 : ℝ) : ℂ) -
      ((Mϖ * (ℓ.choose j / 2 ^ ℓ) : ℝ) : ℂ)‖ ≤ 1 / M * ∑ k ∈ range M, E k := by
    rw [hdiff, norm_mul]
    have h1 : ‖(1 / M : ℂ)‖ = 1 / M := by rw [norm_div, norm_one]; simp
    rw [h1]
    exact mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
      (sum_le_sum fun k hk => hE k (mem_range.1 hk))) (by positivity)
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le] at hnorm
  linarith [hnorm.1]

/-- At most `2ηM + 1` of the `k < M` have `k ≤ 2ηM`, and at most `2ηM + 1` have `k ≥ M - 2ηM`. -/
theorem card_small_k {M : ℕ} {η : ℝ} (hη : 0 ≤ η) :
    (((range M).filter (fun k : ℕ => (k : ℝ) / (2 * M) ≤ η ∨ 1 / 2 - η ≤ (k : ℝ) / (2 * M))).card : ℝ) ≤
      4 * η * M + 2 := by
  classical
  rcases Nat.eq_zero_or_pos M with h0 | hM
  · subst h0; simp
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM
  set a := ⌊2 * η * M⌋₊ with ha
  have ha_le : (a : ℝ) ≤ 2 * η * M := Nat.floor_le (by positivity)
  have hsub1 : (range M).filter (fun k : ℕ => (k : ℝ) / (2 * M) ≤ η) ⊆ range (a + 1) := by
    intro k hk
    rw [mem_filter] at hk
    rw [mem_range, Nat.lt_succ_iff, ha]
    apply Nat.le_floor
    rw [div_le_iff₀ (by positivity)] at hk
    linarith [hk.2]
  have hsub2 : ((range M).filter (fun k : ℕ => 1 / 2 - η ≤ (k : ℝ) / (2 * M))).image
      (fun k : ℕ => M - 1 - k) ⊆ range (a + 1) := by
    intro i hi
    obtain ⟨k, hk, rfl⟩ := mem_image.1 hi
    rw [mem_filter, mem_range] at hk
    rw [mem_range, Nat.lt_succ_iff, ha]
    apply Nat.le_floor
    have h2 := hk.2
    rw [le_div_iff₀ (by positivity)] at h2
    have : ((M - 1 - k : ℕ) : ℝ) ≤ (M : ℝ) - k := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; linarith
    nlinarith
  have hinj : Set.InjOn (fun k : ℕ => M - 1 - k)
      ((range M).filter (fun k : ℕ => 1 / 2 - η ≤ (k : ℝ) / (2 * M)) : Set ℕ) := by
    intro a1 h1 a2 h2 heq
    simp only [coe_filter, mem_range, Set.mem_setOf_eq] at h1 h2
    simp only at heq
    omega
  have hc1 := card_le_card hsub1
  have hc2 := card_le_card hsub2
  rw [card_image_of_injOn hinj] at hc2
  rw [card_range] at hc1 hc2
  rw [filter_or]
  have hu := card_union_le ((range M).filter (fun k : ℕ => (k : ℝ) / (2 * M) ≤ η))
    ((range M).filter (fun k : ℕ => 1 / 2 - η ≤ (k : ℝ) / (2 * M)))
  have : (((range M).filter (fun k : ℕ => (k : ℝ) / (2 * M) ≤ η) ∪
      (range M).filter (fun k : ℕ => 1 / 2 - η ≤ (k : ℝ) / (2 * M))).card : ℝ) ≤ 2 * (a + 1) := by
    have : ((range M).filter (fun k : ℕ => (k : ℝ) / (2 * M) ≤ η) ∪
      (range M).filter (fun k : ℕ => 1 / 2 - η ≤ (k : ℝ) / (2 * M))).card ≤ 2 * (a + 1) := by omega
    exact_mod_cast this
  linarith

/-- **One pattern, with the window factor**: as `pattern_count'`, but the small-frequency error
counts only on the `≤ 4ηM + 2` small `α_k`: the loss is `(4η + 2/M) E_S + E_L + M_ϖ e^{-π²η²ℓ}`. -/
theorem pattern_count'' {M ℓ j : ℕ} (hM : ℓ < M) (hj : j ≤ ℓ) (S : Finset ℕ) (w : ℕ → ℝ)
    (D : ℕ → ℤ) (hD : ∀ u ∈ S, Even (D u) ∧ |D u| < 2 * M) {Mϖ η ES EL : ℝ} (hMϖ : 0 ≤ Mϖ)
    (hη : 0 ≤ η) (hη1 : 2 * Real.pi * η ≤ 1) (hES : 0 ≤ ES) (hEL : 0 ≤ EL)
    (hsmall : ∀ α : ℝ, |α| ≤ η → ‖∑ u ∈ S, (w u : ℂ) * ee (α * D u) -
        (Mϖ : ℂ) * (ee (α * ((ℓ : ℝ) - 2 * j)) * (Real.cos (2 * Real.pi * α) : ℂ) ^ ℓ)‖ ≤ ES)
    (hlarge : ∀ α : ℝ, η < α → α < 1 / 2 - η → ‖∑ u ∈ S, (w u : ℂ) * ee (α * D u)‖ ≤ EL) :
    Mϖ * (ℓ.choose j / 2 ^ ℓ) - ((4 * η + 2 / M) * ES + EL +
        Mϖ * Real.exp (-(Real.pi ^ 2 * η ^ 2 * ℓ))) ≤
      ∑ u ∈ S, if D u = 0 then w u else 0 := by
  classical
  have hM0 : 0 < M := by omega
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM0
  have hτ0 : 0 ≤ Mϖ * Real.exp (-(Real.pi ^ 2 * η ^ 2 * ℓ)) := by positivity
  set small : ℕ → Prop := fun k => (k : ℝ) / (2 * M) ≤ η ∨ 1 / 2 - η ≤ (k : ℝ) / (2 * M) with hsm
  set E : ℕ → ℝ := fun k => if small k then ES else EL + Mϖ * Real.exp (-(Real.pi ^ 2 * η ^ 2 * ℓ))
    with hEdef
  have hbound := pattern_count_k hM hj S w D hD Mϖ E (fun k hk => by
    set α : ℝ := (k : ℝ) / (2 * M) with hα
    have hα0 : 0 ≤ α := by positivity
    have hα1 : α < 1 / 2 := by
      rw [hα, div_lt_iff₀ (by positivity)]
      have : (k : ℝ) < M := by exact_mod_cast hk
      linarith
    have harg : ∀ u, (k : ℝ) * (D u : ℝ) / (2 * M) = α * D u := fun u => by rw [hα]; ring
    have harg2 : (k : ℝ) * ((ℓ : ℝ) - 2 * j) / (2 * M) = α * ((ℓ : ℝ) - 2 * j) := by rw [hα]; ring
    simp_rw [harg, harg2]
    have hκ : Even (((ℓ : ℤ) - 2 * j) - ℓ) := ⟨-(j : ℤ), by ring⟩
    rw [hEdef]; dsimp only
    rcases le_or_gt α η with hs | hs
    · rw [if_pos (Or.inl hs)]
      exact hsmall α (by rw [abs_of_nonneg hα0]; exact hs)
    rcases le_or_gt (1 / 2 - η) α with hs' | hs'
    · rw [if_pos (Or.inr hs')]
      have hc := hsmall (α - 1 / 2) (by rw [abs_le]; constructor <;> linarith)
      have hsum : ∑ u ∈ S, (w u : ℂ) * ee (α * D u) =
          ∑ u ∈ S, (w u : ℂ) * ee ((α - 1 / 2) * D u) := by
        refine sum_congr rfl fun u hu => ?_
        rw [ee_center_even (hD u hu).1]
      have hmod := model_center (κ := (ℓ : ℤ) - 2 * j) hκ α
      rw [show (((ℓ : ℤ) - 2 * j : ℤ) : ℝ) = (ℓ : ℝ) - 2 * j by push_cast; ring] at hmod
      rw [hsum, hmod]
      exact hc
    · rw [if_neg (fun h => h.elim (fun h1 => absurd h1 (not_le.2 hs))
        (fun h2 => absurd h2 (not_le.2 hs')))]
      have hL := hlarge α hs hs'
      have htail := cos_tail hη hη1 hs.le hs'.le ℓ
      have hmodel : ‖(Mϖ : ℂ) * (ee (α * ((ℓ : ℝ) - 2 * j)) *
          (Real.cos (2 * Real.pi * α) : ℂ) ^ ℓ)‖ ≤ Mϖ * Real.exp (-(Real.pi ^ 2 * η ^ 2 * ℓ)) := by
        rw [norm_mul, norm_mul, norm_ee, one_mul, norm_pow, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg hMϖ, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left htail hMϖ
      exact (norm_sub_le _ _).trans (add_le_add hL hmodel))
  -- average the errors
  have hsumE : ∑ k ∈ range M, E k ≤
      (((range M).filter small).card : ℝ) * ES + M * (EL + Mϖ * Real.exp (-(Real.pi ^ 2 * η ^ 2 * ℓ))) := by
    rw [hEdef, sum_ite, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
    have h1 : (((range M).filter (fun k => ¬ small k)).card : ℝ) ≤ M := by
      have := card_le_card (filter_subset (fun k => ¬ small k) (range M))
      rw [card_range] at this; exact_mod_cast this
    nlinarith
  have hcard := card_small_k (M := M) hη
  have havg : 1 / (M : ℝ) * ∑ k ∈ range M, E k ≤
      (4 * η + 2 / M) * ES + EL + Mϖ * Real.exp (-(Real.pi ^ 2 * η ^ 2 * ℓ)) := by
    have h2 : 1 / (M : ℝ) * ((((range M).filter small).card : ℝ) * ES +
        M * (EL + Mϖ * Real.exp (-(Real.pi ^ 2 * η ^ 2 * ℓ)))) ≤
        (4 * η + 2 / M) * ES + EL + Mϖ * Real.exp (-(Real.pi ^ 2 * η ^ 2 * ℓ)) := by
      rw [mul_add, show 1 / (M : ℝ) * (M * (EL + Mϖ * Real.exp (-(Real.pi ^ 2 * η ^ 2 * ℓ)))) =
        EL + Mϖ * Real.exp (-(Real.pi ^ 2 * η ^ 2 * ℓ)) by field_simp]
      have : 1 / (M : ℝ) * ((((range M).filter small).card : ℝ) * ES) ≤ (4 * η + 2 / M) * ES := by
        rw [← mul_assoc]
        apply mul_le_mul_of_nonneg_right _ hES
        rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hMR]
        have : (4 * η + 2 / M) * M = 4 * η * M + 2 := by field_simp
        rw [this]; exact hcard
      linarith
    exact (mul_le_mul_of_nonneg_left hsumE (by positivity)).trans h2
  linarith

end DigitSums

#print axioms DigitSums.D_on_class
#print axioms DigitSums.A_congr
#print axioms DigitSums.InC_congr
#print axioms DigitSums.le_congr
#print axioms DigitSums.psiJ_interval
#print axioms DigitSums.hasExp_pattern
#print axioms DigitSums.P1_weighted
#print axioms DigitSums.fold_even
#print axioms DigitSums.D_eq_const_add
#print axioms DigitSums.ee_split_O
#print axioms DigitSums.large_freq_class
#print axioms DigitSums.sum_split_J

#print axioms DigitSums.small_freq_class
#print axioms DigitSums.pattern_count
#print axioms DigitSums.model_center
#print axioms DigitSums.small_glue
#print axioms DigitSums.exists_missed
#print axioms DigitSums.W_low_or_top
#print axioms DigitSums.card_W_le
#print axioms DigitSums.count_good
#print axioms DigitSums.sum_nonprime_Icc
#print axioms DigitSums.pattern_count'
#print axioms DigitSums.D_decomp
#print axioms DigitSums.abs_Aw_le
#print axioms DigitSums.pattern_count''
