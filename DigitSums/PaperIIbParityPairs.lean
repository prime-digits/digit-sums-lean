import DigitSums.ParityCarries
import DigitSums.FewRunsTransfer
import DigitSums.LemmaAprime

/-!
# Paper IIb, Theorem 5 (`thm:paritypairs`): Goldbach pairs and the parity of the digit sums

Given P1 (Martin–Mauduit–Rivat, `P1K c₁ K₁`), for `L ≥ 1` and `X = 2^L`, all `m ∈ [1, X]` outside
a set of at most `2 K₁² L⁹ X^{1 - 3c₁/8}` of them satisfy
`|r₀₀(m) - r₂(m)/4|`, `|r₁₁(m) - r₂(m)/4|`, `|r₀₁(m) - r₂(m)/2| ≤ X^{1 - c₁/16}`, where `r₂(m)`
is the Goldbach count `∑_{u₁ + u₂ = m} Λ(u₁)Λ(u₂)` and `r₀₀`, `r₁₁`, `r₀₁` are its parts from the
pairs whose digit sums are both even, both odd, and of different parity (Lean names `rG2`, `rG00`,
`rG11`, `rG01`; `r2` is taken in `PowerFree.lean`).

The proof is the paper's: `r₀₀ = (r₂ + 2M₂ + M₁)/4`, `r₁₁ = (r₂ - 2M₂ + M₁)/4`,
`r₀₁ = (r₂ - M₁)/2`, with `M₁`, `M₂` the convolutions of `Λt` with `Λt` and of `Λ` with `Λt`
(`t(u) = (-1)^{s(u)}`); Bessel's inequality for a convolution (`sum_conv_sq_le`), P1 at `γ = 1/2`
for `sup |T|`, and `∑ Λ² ≤ X L` (`sum_vonMangoldt_sq_le`, from Chebyshev's bound in Mathlib, in
place of the paper's `0.73 L X` from P5), then Markov's inequality. That bound needs `L ≥ 18`;
for `1 ≤ L ≤ 17` the theorem is trivial, since the exceptional set has at most
`X ≤ 2K₁²L⁹X^{1-3c₁/8}` elements (`X^{3/8} ≤ 2L⁹`), and only there are `c₁ ≤ 1` and `K₁ ≥ 1` used.
-/

namespace DigitSums

open Finset ArithmeticFunction

/-- `r₂(m) = ∑_{u₁ + u₂ = m, u₁, u₂ ≥ 1} Λ(u₁)Λ(u₂)`. -/
noncomputable def rG2 (m : ℕ) : ℝ := ∑ u ∈ Ioo 0 m, Λ u * Λ (m - u)

/-- The part of `r₂(m)` from the pairs with `s(u₁)` and `s(u₂)` both even. -/
noncomputable def rG00 (m : ℕ) : ℝ :=
  ∑ u ∈ Ioo 0 m, if s u % 2 = 0 ∧ s (m - u) % 2 = 0 then Λ u * Λ (m - u) else 0

/-- The part of `r₂(m)` from the pairs with `s(u₁)` and `s(u₂)` both odd. -/
noncomputable def rG11 (m : ℕ) : ℝ :=
  ∑ u ∈ Ioo 0 m, if s u % 2 = 1 ∧ s (m - u) % 2 = 1 then Λ u * Λ (m - u) else 0

/-- The part of `r₂(m)` from the pairs with `s(u₁)` and `s(u₂)` of different parity. -/
noncomputable def rG01 (m : ℕ) : ℝ :=
  ∑ u ∈ Ioo 0 m, if s u % 2 ≠ s (m - u) % 2 then Λ u * Λ (m - u) else 0

/-- `M₁(m) = ∑ Λ(u₁)t(u₁) Λ(u₂)t(u₂)`. -/
noncomputable def MG1 (m : ℕ) : ℝ := ∑ u ∈ Ioo 0 m, (Λ u * tm u) * (Λ (m - u) * tm (m - u))

/-- `M₂(m) = ∑ Λ(u₁) Λ(u₂)t(u₂)`. -/
noncomputable def MG2 (m : ℕ) : ℝ := ∑ u ∈ Ioo 0 m, Λ u * (Λ (m - u) * tm (m - u))

theorem tm_eq (u : ℕ) : tm u = if s u % 2 = 0 then 1 else -1 := by
  unfold tm
  split_ifs with h
  · exact Even.neg_one_pow (Nat.even_iff.2 h)
  · exact Odd.neg_one_pow (Nat.odd_iff.2 (by omega))

/-- The reflection `u ↦ m - u`: `∑ Λ(u₁)t(u₁)Λ(u₂) = M₂(m)`. -/
theorem M2_symm (m : ℕ) :
    ∑ u ∈ Ioo 0 m, (Λ u * tm u) * Λ (m - u) = MG2 m := by
  unfold MG2
  refine sum_nbij' (fun u => m - u) (fun u => m - u) ?_ ?_ ?_ ?_ ?_
  · intro u hu; simp only [mem_Ioo] at hu ⊢; omega
  · intro u hu; simp only [mem_Ioo] at hu ⊢; omega
  · intro u hu; simp only [mem_Ioo] at hu; omega
  · intro u hu; simp only [mem_Ioo] at hu; omega
  · intro u hu
    simp only [mem_Ioo] at hu
    rw [show m - (m - u) = u by omega]
    ring

/-- `r₀₀ = (r₂ + 2M₂ + M₁)/4`. -/
theorem r00_eq (m : ℕ) : rG00 m = (rG2 m + 2 * MG2 m + MG1 m) / 4 := by
  have h := M2_symm m
  have e : ∀ u ∈ Ioo 0 m, (if s u % 2 = 0 ∧ s (m - u) % 2 = 0 then Λ u * Λ (m - u) else 0) =
      (Λ u * Λ (m - u) + (Λ u * tm u) * Λ (m - u) + Λ u * (Λ (m - u) * tm (m - u)) +
        (Λ u * tm u) * (Λ (m - u) * tm (m - u))) / 4 := by
    intro u _
    rw [tm_eq u, tm_eq (m - u)]
    split_ifs <;> first | ring1 | (exfalso; omega)
  unfold rG00
  rw [sum_congr rfl e, ← sum_div, sum_add_distrib, sum_add_distrib, sum_add_distrib, h]
  unfold rG2 MG1 MG2
  ring

/-- `r₁₁ = (r₂ - 2M₂ + M₁)/4`. -/
theorem r11_eq (m : ℕ) : rG11 m = (rG2 m - 2 * MG2 m + MG1 m) / 4 := by
  have h := M2_symm m
  have e : ∀ u ∈ Ioo 0 m, (if s u % 2 = 1 ∧ s (m - u) % 2 = 1 then Λ u * Λ (m - u) else 0) =
      (Λ u * Λ (m - u) - (Λ u * tm u) * Λ (m - u) - Λ u * (Λ (m - u) * tm (m - u)) +
        (Λ u * tm u) * (Λ (m - u) * tm (m - u))) / 4 := by
    intro u _
    rw [tm_eq u, tm_eq (m - u)]
    split_ifs <;> first | ring1 | (exfalso; omega)
  unfold rG11
  rw [sum_congr rfl e, ← sum_div, sum_add_distrib, sum_sub_distrib, sum_sub_distrib, h]
  unfold rG2 MG1 MG2
  ring

/-- `r₀₁ = (r₂ - M₁)/2`. -/
theorem r01_eq (m : ℕ) : rG01 m = (rG2 m - MG1 m) / 2 := by
  have e : ∀ u ∈ Ioo 0 m, (if s u % 2 ≠ s (m - u) % 2 then Λ u * Λ (m - u) else 0) =
      (Λ u * Λ (m - u) - (Λ u * tm u) * (Λ (m - u) * tm (m - u))) / 2 := by
    intro u _
    rw [tm_eq u, tm_eq (m - u)]
    split_ifs <;> first | ring1 | (exfalso; omega)
  unfold rG01
  rw [sum_congr rfl e, ← sum_div, sum_sub_distrib]
  unfold rG2 MG1
  ring

/-- **Markov's inequality for a convolution**: the number of `n ∈ [1, X]` with
`|∑_{0<u<n} a(u) b(n-u)| > Y`, times `Y²`, is at most `B² ∑_{u ≤ X} a(u)²` when
`a(0) = b(0) = 0` and `|∑_{v ≤ X} b(v) e(θv)| ≤ B` for every `θ`. -/
theorem card_conv_large {X : ℕ} (a b : ℕ → ℝ) (ha0 : a 0 = 0) (hb0 : b 0 = 0) {B Y : ℝ}
    (hY : 0 < Y) (hB : ∀ θ : ℝ, ‖∑ v ∈ range (X + 1), ((b v : ℝ) : ℂ) * ee (θ * v)‖ ≤ B) :
    (((Icc 1 X).filter (fun n => Y < |∑ u ∈ Ioo 0 n, a u * b (n - u)|)).card : ℝ) * Y ^ 2 ≤
      B ^ 2 * ∑ u ∈ range (X + 1), a u ^ 2 := by
  have hconv := sum_conv_sq_le (N := 2 * X + 1) (by omega) (fun u => ((a u : ℝ) : ℂ))
    (fun v => ((b v : ℝ) : ℂ)) B hB
  have hA : ∑ u ∈ range (X + 1), ‖((a u : ℝ) : ℂ)‖ ^ 2 = ∑ u ∈ range (X + 1), a u ^ 2 := by
    apply sum_congr rfl; intro u _; rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [hA] at hconv
  set c : ℕ → ℂ := fun n => ∑ u ∈ range (X + 1), ∑ v ∈ range (X + 1),
    (if u + v = n then ((a u : ℝ) : ℂ) * ((b v : ℝ) : ℂ) else 0) with hc
  set S : ℕ → ℝ := fun n => ∑ u ∈ Ioo 0 n, a u * b (n - u) with hS
  have hSc : ∀ n ∈ Icc 1 X, |S n| = ‖c n‖ := by
    intro n hn
    have hn' := mem_Icc.1 hn
    have hcn : c n = ((S n : ℝ) : ℂ) := by
      simp only [c]
      rw [conv_eq hn'.2]
      have hsub : Ioo 0 n ⊆ range (n + 1) := by
        intro u hu; simp only [mem_Ioo] at hu; simp only [mem_range]; omega
      rw [← sum_subset hsub (fun u hu hu' => by
        simp only [mem_Ioo, not_and, not_lt] at hu'
        simp only [mem_range] at hu
        rcases Nat.eq_zero_or_pos u with rfl | hu0
        · simp [ha0]
        · have : n - u = 0 := by have := hu' hu0; omega
          simp [this, hb0])]
      simp only [S]
      push_cast
      rfl
    rw [hcn, Complex.norm_real, Real.norm_eq_abs]
  set F := (Icc 1 X).filter (fun n => Y < |S n|)
  calc (F.card : ℝ) * Y ^ 2 = ∑ _n ∈ F, Y ^ 2 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ n ∈ F, S n ^ 2 := by
        apply sum_le_sum
        intro n hn
        have h := (mem_filter.1 hn).2
        have : Y ^ 2 ≤ |S n| ^ 2 := by gcongr
        rwa [sq_abs] at this
    _ ≤ ∑ n ∈ Icc 1 X, S n ^ 2 :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)
    _ = ∑ n ∈ Icc 1 X, ‖c n‖ ^ 2 := by
        apply sum_congr rfl; intro n hn; rw [← hSc n hn, sq_abs]
    _ ≤ ∑ n ∈ range (2 * X + 1), ‖c n‖ ^ 2 := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro n hn; simp only [mem_Icc] at hn; simp only [mem_range]; omega
        · intro _ _ _; positivity
    _ ≤ B ^ 2 * ∑ u ∈ range (X + 1), a u ^ 2 := hconv

/-- **(eq:supT)**: P1 at `γ = 1/2` and `x = X = 2^L` gives
`|∑_{u ≤ X} Λ(u) t(u) e(θu)| ≤ K₁ L⁴ X^{1 - c₁/4}`. -/
theorem sup_T_le {c₁ K₁ : ℝ} (hP1 : P1K c₁ K₁) (hK₁ : 0 ≤ K₁) {L : ℕ} (hL : 1 ≤ L) (θ : ℝ) :
    ‖∑ v ∈ range (2 ^ L + 1), ((Λ v * tm v : ℝ) : ℂ) * ee (θ * v)‖ ≤
      K₁ * L ^ 4 * (2 ^ L : ℝ) ^ (1 - c₁ / 4) := by
  have hX2 : 2 ≤ 2 ^ L := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) hL
  have h := hP1 (1 / 2) θ (2 ^ L) hX2
  rw [dnorm_half] at h
  have hsum : ∑ v ∈ range (2 ^ L + 1), ((Λ v * tm v : ℝ) : ℂ) * ee (θ * v) =
      ∑ u ∈ Icc 1 (2 ^ L), (Λ u : ℂ) * ee (1 / 2 * s u + θ * u) := by
    have hsub : Icc 1 (2 ^ L) ⊆ range (2 ^ L + 1) := by
      intro u hu; simp only [mem_Icc] at hu; simp only [mem_range]; omega
    rw [← sum_subset hsub (fun u hu hu' => by
      simp only [mem_Icc, not_and, not_le] at hu'
      simp only [mem_range] at hu
      have : u = 0 := by by_contra h0; have := hu' (by omega); omega
      simp [this])]
    apply sum_congr rfl
    intro u _
    rw [ee_add, show (1 / 2 : ℝ) * s u = (s u : ℝ) / 2 by ring, ee_half_nat, tm_eq]
    split_ifs <;> push_cast <;> ring
  rw [hsum]
  refine h.trans ?_
  have hlog : Real.log ((2 ^ L : ℕ) : ℝ) ≤ L := by
    push_cast
    rw [Real.log_pow]
    have := Real.log_two_lt_d9
    have : (0 : ℝ) ≤ L := Nat.cast_nonneg L
    nlinarith
  have hlog0 : 0 ≤ Real.log ((2 ^ L : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_two_pow)
  have h4 : Real.log ((2 ^ L : ℕ) : ℝ) ^ 4 ≤ (L : ℝ) ^ 4 := pow_le_pow_left₀ hlog0 hlog 4
  have hX : ((2 ^ L : ℕ) : ℝ) ^ (1 - c₁ * (1 / 2) ^ 2) = (2 ^ L : ℝ) ^ (1 - c₁ / 4) := by
    push_cast; congr 1; ring
  rw [hX]
  have : (0 : ℝ) ≤ (2 ^ L : ℝ) ^ (1 - c₁ / 4) := by positivity
  gcongr

/-- `∑_{u ≤ X} Λ(u)² ≤ X L` over `range (X + 1)`, for `L ≥ 18`. -/
theorem sum_range_vonMangoldt_sq_le {L : ℕ} (hL : 18 ≤ L) :
    ∑ u ∈ range (2 ^ L + 1), (Λ u) ^ 2 ≤ 2 ^ L * L := by
  have hsub : Icc 1 (2 ^ L) ⊆ range (2 ^ L + 1) := by
    intro u hu; simp only [mem_Icc] at hu; simp only [mem_range]; omega
  rw [← sum_subset hsub (fun u hu hu' => by
    simp only [mem_Icc, not_and, not_le] at hu'
    simp only [mem_range] at hu
    have : u = 0 := by by_contra h0; have := hu' (by omega); omega
    simp [this])]
  exact sum_vonMangoldt_sq_le hL

/-- **Theorem 5** (`thm:paritypairs`), given P1: for `L ≥ 1` and `X = 2^L`, all `m ∈ [1, X]`
outside a set of at most `2 K₁² L⁹ X^{1 - 3c₁/8}` of them satisfy
`|r₀₀(m) - r₂(m)/4| ≤ X^{1-c₁/16}`, `|r₁₁(m) - r₂(m)/4| ≤ X^{1-c₁/16}` and
`|r₀₁(m) - r₂(m)/2| ≤ X^{1-c₁/16}`. -/
theorem paritypairs {c₁ K₁ : ℝ} (hP1 : P1K c₁ K₁) (hc₁1 : c₁ ≤ 1) (hK₁ : 1 ≤ K₁)
    {L : ℕ} (hL : 1 ≤ L) :
    (((Icc 1 (2 ^ L)).filter (fun m => ¬ (|rG00 m - rG2 m / 4| ≤ (2 ^ L : ℝ) ^ (1 - c₁ / 16) ∧
        |rG11 m - rG2 m / 4| ≤ (2 ^ L : ℝ) ^ (1 - c₁ / 16) ∧
        |rG01 m - rG2 m / 2| ≤ (2 ^ L : ℝ) ^ (1 - c₁ / 16)))).card : ℝ) ≤
      2 * K₁ ^ 2 * L ^ 9 * (2 ^ L : ℝ) ^ (1 - 3 * c₁ / 8) := by
  set XR : ℝ := (2 : ℝ) ^ L with hXR
  have hXpos : 0 < XR := by positivity
  have hX1 : 1 ≤ XR := one_le_pow₀ (by norm_num)
  set Y := XR ^ (1 - c₁ / 16) with hYdef
  have hY : 0 < Y := Real.rpow_pos_of_pos hXpos _
  set F := (Icc 1 (2 ^ L)).filter (fun m => ¬ (|rG00 m - rG2 m / 4| ≤ Y ∧
        |rG11 m - rG2 m / 4| ≤ Y ∧ |rG01 m - rG2 m / 2| ≤ Y))
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  rcases le_or_gt 18 L with h18 | h17
  · -- the main case
    set B := K₁ * L ^ 4 * XR ^ (1 - c₁ / 4) with hBdef
    have hB : ∀ θ : ℝ, ‖∑ v ∈ range (2 ^ L + 1), ((Λ v * tm v : ℝ) : ℂ) * ee (θ * v)‖ ≤ B :=
      sup_T_le hP1 (by linarith) hL
    have hΛ := sum_range_vonMangoldt_sq_le h18
    have hΛt : ∑ u ∈ range (2 ^ L + 1), (Λ u * tm u) ^ 2 = ∑ u ∈ range (2 ^ L + 1), (Λ u) ^ 2 := by
      apply sum_congr rfl; intro u _; rw [mul_pow, tm_sq, mul_one]
    have h1 := card_conv_large (X := 2 ^ L) (fun u => Λ u * tm u) (fun v => Λ v * tm v)
      (by simp) (by simp) hY hB
    have h2 := card_conv_large (X := 2 ^ L) (fun u => Λ u) (fun v => Λ v * tm v)
      (by simp) (by simp) hY hB
    rw [hΛt] at h1
    set F₁ := (Icc 1 (2 ^ L)).filter (fun n => Y < |∑ u ∈ Ioo 0 n, (Λ u * tm u) *
      (Λ (n - u) * tm (n - u))|)
    set F₂ := (Icc 1 (2 ^ L)).filter (fun n => Y < |∑ u ∈ Ioo 0 n, Λ u *
      (Λ (n - u) * tm (n - u))|)
    have hsub : F ⊆ F₁ ∪ F₂ := by
      intro m hm
      rw [mem_filter] at hm
      rw [mem_union]
      by_contra hno
      rw [not_or] at hno
      apply hm.2
      have hm1 : |MG1 m| ≤ Y := by
        by_contra h; exact hno.1 (mem_filter.2 ⟨hm.1, by unfold MG1 at h; linarith⟩)
      have hm2 : |MG2 m| ≤ Y := by
        by_contra h; exact hno.2 (mem_filter.2 ⟨hm.1, by unfold MG2 at h; linarith⟩)
      rw [r00_eq, r11_eq, r01_eq]
      rw [abs_le] at hm1 hm2
      refine ⟨?_, ?_, ?_⟩ <;> rw [abs_le] <;> constructor <;> linarith
    have hcard : (F.card : ℝ) ≤ F₁.card + F₂.card := by
      exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
    -- `B² X L / Y² = K₁² L⁹ X^{1 - 3c₁/8}`
    have hval : B ^ 2 * (XR * L) = K₁ ^ 2 * L ^ 9 * XR ^ (1 - 3 * c₁ / 8) * Y ^ 2 := by
      rw [hBdef, hYdef]
      have e1 : (XR ^ (1 - c₁ / 4)) ^ 2 = XR ^ (2 - c₁ / 2) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]; congr 1; push_cast; ring
      have e2 : (XR ^ (1 - c₁ / 16)) ^ 2 = XR ^ (2 - c₁ / 8) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]; congr 1; push_cast; ring
      have e3 : XR ^ (2 - c₁ / 2) * XR = XR ^ (1 - 3 * c₁ / 8) * XR ^ (2 - c₁ / 8) := by
        rw [← Real.rpow_add hXpos, ← Real.rpow_add_one hXpos.ne']; congr 1; ring
      calc (K₁ * L ^ 4 * XR ^ (1 - c₁ / 4)) ^ 2 * (XR * L) =
          K₁ ^ 2 * L ^ 9 * ((XR ^ (1 - c₁ / 4)) ^ 2 * XR) := by ring
        _ = K₁ ^ 2 * L ^ 9 * (XR ^ (1 - 3 * c₁ / 8) * XR ^ (2 - c₁ / 8)) := by rw [e1, e3]
        _ = _ := by rw [e2]; ring
    have hΛR : ∑ u ∈ range (2 ^ L + 1), (Λ u) ^ 2 ≤ XR * L := by
      rw [hXR]; exact_mod_cast hΛ
    have hB2 : 0 ≤ B ^ 2 := sq_nonneg _
    have k1 : (F₁.card : ℝ) * Y ^ 2 ≤ K₁ ^ 2 * L ^ 9 * XR ^ (1 - 3 * c₁ / 8) * Y ^ 2 := by
      rw [← hval]; exact h1.trans (mul_le_mul_of_nonneg_left hΛR hB2)
    have k2 : (F₂.card : ℝ) * Y ^ 2 ≤ K₁ ^ 2 * L ^ 9 * XR ^ (1 - 3 * c₁ / 8) * Y ^ 2 := by
      rw [← hval]; exact h2.trans (mul_le_mul_of_nonneg_left hΛR hB2)
    have hY2 : 0 < Y ^ 2 := by positivity
    have k1' := le_of_mul_le_mul_right k1 hY2
    have k2' := le_of_mul_le_mul_right k2 hY2
    linarith
  · -- `L ≤ 17`: at most `X` integers, and `X ≤ 2 K₁² L⁹ X^{1 - 3c₁/8}`
    refine le_trans (Nat.cast_le.2 ((card_filter_le _ _).trans
      (le_of_eq (Nat.card_Icc 1 (2 ^ L))))) ?_
    rw [Nat.add_sub_cancel]
    push_cast
    rw [← hXR]
    have hnat : 2 ^ (3 * L) ≤ 256 * L ^ 72 := by interval_cases L <;> norm_num
    have h38 : XR ^ (3 / 8 : ℝ) ≤ 2 * L ^ 9 := by
      have hpow : (XR ^ (3 / 8 : ℝ)) ^ (8 : ℕ) = XR ^ (3 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le, ← Real.rpow_natCast]
        congr 1; push_cast; norm_num
      have hX3 : XR ^ (3 : ℕ) ≤ (2 * (L : ℝ) ^ 9) ^ 8 := by
        have : ((2 ^ (3 * L) : ℕ) : ℝ) ≤ ((256 * L ^ 72 : ℕ) : ℝ) := by exact_mod_cast hnat
        push_cast at this
        calc XR ^ (3 : ℕ) = 2 ^ (3 * L) := by rw [hXR, ← pow_mul, mul_comm]
          _ ≤ 256 * L ^ 72 := this
          _ = (2 * (L : ℝ) ^ 9) ^ 8 := by ring
      rw [← hpow] at hX3
      exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).1 hX3
    have hc38 : XR ^ (3 * c₁ / 8) ≤ XR ^ (3 / 8 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
    have hsplit : XR = XR ^ (1 - 3 * c₁ / 8) * XR ^ (3 * c₁ / 8) := by
      rw [← Real.rpow_add hXpos]; norm_num
    have hK : (1 : ℝ) ≤ K₁ ^ 2 := by nlinarith
    have hA : 0 ≤ XR ^ (1 - 3 * c₁ / 8) := by positivity
    calc XR = XR ^ (1 - 3 * c₁ / 8) * XR ^ (3 * c₁ / 8) := hsplit
      _ ≤ XR ^ (1 - 3 * c₁ / 8) * (2 * L ^ 9) := mul_le_mul_of_nonneg_left (hc38.trans h38) hA
      _ ≤ 2 * K₁ ^ 2 * L ^ 9 * XR ^ (1 - 3 * c₁ / 8) := by
          have : 0 ≤ XR ^ (1 - 3 * c₁ / 8) * (2 * (L : ℝ) ^ 9) := by positivity
          nlinarith

/-- **Theorem 5** from `P1`: there are constants `c₁ ∈ (0, 1)` and `K₁ ≥ 1` (those of P1) such that
the statement of `paritypairs` holds for every `L ≥ 1`. -/
theorem paritypairs_of_P1 (hP1 : P1) : ∃ c₁ K₁ : ℝ, 0 < c₁ ∧ c₁ < 1 ∧ 1 ≤ K₁ ∧ ∀ L : ℕ, 1 ≤ L →
    (((Icc 1 (2 ^ L)).filter (fun m => ¬ (|rG00 m - rG2 m / 4| ≤ (2 ^ L : ℝ) ^ (1 - c₁ / 16) ∧
        |rG11 m - rG2 m / 4| ≤ (2 ^ L : ℝ) ^ (1 - c₁ / 16) ∧
        |rG01 m - rG2 m / 2| ≤ (2 ^ L : ℝ) ^ (1 - c₁ / 16)))).card : ℝ) ≤
      2 * K₁ ^ 2 * L ^ 9 * (2 ^ L : ℝ) ^ (1 - 3 * c₁ / 8) := by
  obtain ⟨c₁, K₁, hc₁, hc₁1, hK₁, hP1K⟩ := hP1
  exact ⟨c₁, K₁, hc₁, hc₁1, hK₁, fun L hL => paritypairs hP1K hc₁1.le hK₁ hL⟩

end DigitSums

#print axioms DigitSums.paritypairs
#print axioms DigitSums.paritypairs_of_P1
