import DigitSums.PaperIClass3
import DigitSums.PaperIBookkeeping
import DigitSums.PaperIAppendixB

/-!
# Paper I, Proposition 6.3 from Lemmas 5.1, 6.1 and 6.2

Paper: `papers/paper-I-three-summands/digit_sums_three_primes.tex`, Proposition `prop:main` and
its proof.

`prop63`: the proposition's inequality
`|Σ* ∏ w_i(u_i) - R₀* ∏ Φ_i(β_i)| ≤ (16 G η + 18 L^{-4}) R₀* + X² L^{-4}`, with the conclusions of
the lemmas as hypotheses:
* the weighted sum `Σ*` over a finite set of solutions with non-negative weights, `R₀* = Σ* 1`;
* Lemma 5.1 (a): `|w_i| = 1`, `|w_i - w̃_i| ≤ ρ_i + V_i`; (b): `Σ_ϑ |c_i(ϑ)| ≤ 2 K Z^{2K}`;
  (e): `|c_i(0) - Φ_i| ≤ ε₀`, `|Φ_i| ≤ 1`; (f): `Σ |c_i|² ≤ 4`; (g): `|c_1(ϑ)| ≤ δ ≤ 4 G η` for
  `ϑ ≠ 0`;
* the expansion `Σ* ∏ w̃_i(u_i) = Σ_ϑ c_1(ϑ_1) c_2(ϑ_2) c_3(ϑ_3) J*(ϑ)` over the grids `T_i ∋ 0`;
* Lemma 6.1 (i): `J*(0) = R₀*` and `|J*| ≤ R₀*`; (ii): `|J*(ϑ)| ≤ B` for far `ϑ`;
* Lemma 6.2: `Σ* ρ_i^N ≤ 2 L^{-4N} R₀* + 12 K Z^{6K} Ξ`, `Σ* V_i^N ≤ 64 K^6 Z^{6K} Ξ` for
  `N = 1, 2, 3`, `Ξ = R₀*/(H + 1) + B`;
* the parameters: `L ≥ 2`, `K ≥ 1`, `Z ≥ 1`, `0 ≤ ε₀ ≤ 1/4`,
  `ε₀ ≤ 2 L^{-4} + 4 K² Z^{2K}/(H + 1)` (the definition of `ε₀`), grid spacing `s > 2ε` with
  non-zero points at least `s` from `0` ((C1), `eq:grid`), and (C3)
  `2200 K^6 Z^{6K} (1/(H + 1) + B/X²) ≤ L^{-4}`.
The proof is the paper's: the telescoping step (`telescope3`) with `ē^N ≤ 2^{N-1}(ρ^N + V^N)` and
Lemma 6.2 gives `9 L^{-4} R₀* + 2100 K^6 Z^{6K} Ξ`; class (1) costs `4 ε₀ R₀*`, class (2)
`(2 K Z^{2K})³ B`, class (3) `16 G η R₀*` (`class3_paper_const`); then (C3).
-/

namespace DigitSums

open Finset

/-- The telescoping step of Proposition 6.3, summed with Lemma 6.2. -/
theorem prop63_telescope {ι : Type*} (U : Finset ι) (lam : ι → ℝ) (hlam : ∀ u ∈ U, 0 ≤ lam u)
    (w wt : Fin 3 → ι → ℂ) (ρ V : Fin 3 → ι → ℝ) (hρ0 : ∀ i u, 0 ≤ ρ i u) (hV0 : ∀ i u, 0 ≤ V i u)
    (hw : ∀ i, ∀ u ∈ U, ‖w i u‖ = 1) (ha : ∀ i, ∀ u ∈ U, ‖w i u - wt i u‖ ≤ ρ i u + V i u)
    {R L Ξ P : ℝ} {K : ℝ} (hR : 0 ≤ R) (hL : 2 ≤ L) (hK : 1 ≤ K) (hP : 0 ≤ P) (hΞ : 0 ≤ Ξ)
    (hρ : ∀ i, ∀ N : ℕ, 1 ≤ N → N ≤ 3 →
      ∑ u ∈ U, lam u * ρ i u ^ N ≤ 2 / L ^ (4 * N) * R + 12 * K * P * Ξ)
    (hV : ∀ i, ∀ N : ℕ, 1 ≤ N → N ≤ 3 → ∑ u ∈ U, lam u * V i u ^ N ≤ 64 * K ^ 6 * P * Ξ) :
    ∑ u ∈ U, lam u * ‖w 0 u * w 1 u * w 2 u - wt 0 u * wt 1 u * wt 2 u‖ ≤
      9 / L ^ 4 * R + 2100 * K ^ 6 * P * Ξ := by
  set e : Fin 3 → ι → ℝ := fun i u => ρ i u + V i u with he
  -- pointwise: the telescoping bound and `ē^N ≤ 2^{N-1}(ρ^N + V^N)`
  have hpt : ∀ u ∈ U, ‖w 0 u * w 1 u * w 2 u - wt 0 u * wt 1 u * wt 2 u‖ ≤
      ∑ i : Fin 3, ((ρ i u + V i u) + 4 * (ρ i u ^ 2 + V i u ^ 2) + 4 * (ρ i u ^ 3 + V i u ^ 3)) := by
    intro u hu
    obtain ⟨h1, h2⟩ := telescope3 (hw 0 u hu) (hw 1 u hu) (hw 2 u hu) (ha 0 u hu) (ha 1 u hu)
      (ha 2 u hu)
    refine (h1.trans h2).trans ?_
    rw [Fin.sum_univ_three]
    have q : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
        (x + y) + 2 * (x + y) ^ 2 + (x + y) ^ 3 ≤ (x + y) + 4 * (x ^ 2 + y ^ 2) + 4 * (x ^ 3 + y ^ 3) := by
      intro x y hx hy
      nlinarith [sq_nonneg (x - y), mul_nonneg hx hy, mul_nonneg (add_nonneg hx hy) (sq_nonneg (x - y))]
    linarith [q _ _ (hρ0 0 u) (hV0 0 u), q _ _ (hρ0 1 u) (hV0 1 u), q _ _ (hρ0 2 u) (hV0 2 u)]
  have hsum : ∑ u ∈ U, lam u * ‖w 0 u * w 1 u * w 2 u - wt 0 u * wt 1 u * wt 2 u‖ ≤
      ∑ i : Fin 3, ((∑ u ∈ U, lam u * ρ i u ^ 1 + ∑ u ∈ U, lam u * V i u ^ 1) +
        4 * (∑ u ∈ U, lam u * ρ i u ^ 2 + ∑ u ∈ U, lam u * V i u ^ 2) +
        4 * (∑ u ∈ U, lam u * ρ i u ^ 3 + ∑ u ∈ U, lam u * V i u ^ 3)) := by
    calc ∑ u ∈ U, lam u * ‖w 0 u * w 1 u * w 2 u - wt 0 u * wt 1 u * wt 2 u‖
        ≤ ∑ u ∈ U, lam u * ∑ i : Fin 3, ((ρ i u + V i u) + 4 * (ρ i u ^ 2 + V i u ^ 2) +
            4 * (ρ i u ^ 3 + V i u ^ 3)) :=
          sum_le_sum fun u hu => mul_le_mul_of_nonneg_left (hpt u hu) (hlam u hu)
      _ = _ := by
          simp only [mul_sum, pow_one]
          rw [sum_comm]
          apply sum_congr rfl; intro i _
          simp only [← sum_add_distrib, mul_sum]
          apply sum_congr rfl; intro u _; ring
  refine hsum.trans ?_
  have hL4 : 0 < L ^ 4 := by positivity
  have hb : ∀ i : Fin 3, (∑ u ∈ U, lam u * ρ i u ^ 1 + ∑ u ∈ U, lam u * V i u ^ 1) +
      4 * (∑ u ∈ U, lam u * ρ i u ^ 2 + ∑ u ∈ U, lam u * V i u ^ 2) +
      4 * (∑ u ∈ U, lam u * ρ i u ^ 3 + ∑ u ∈ U, lam u * V i u ^ 3) ≤
      3 / L ^ 4 * R + 700 * K ^ 6 * P * Ξ := by
    intro i
    have r1 := hρ i 1 le_rfl (by norm_num)
    have r2 := hρ i 2 (by norm_num) (by norm_num)
    have r3 := hρ i 3 (by norm_num) le_rfl
    have v1 := hV i 1 le_rfl (by norm_num)
    have v2 := hV i 2 (by norm_num) (by norm_num)
    have v3 := hV i 3 (by norm_num) le_rfl
    -- `2/L^4 + 8/L^8 + 8/L^12 ≤ 3/L^4` for `L ≥ 2`
    have hL8 : (16 : ℝ) ≤ L ^ 4 := by nlinarith [pow_le_pow_left₀ (by norm_num) hL 4]
    have e8 : 8 / L ^ (4 * 2) ≤ 1 / 2 / L ^ 4 := by
      rw [show 4 * 2 = 4 + 4 by norm_num, pow_add, div_le_div_iff₀ (by positivity) hL4]
      nlinarith
    have e12 : 8 / L ^ (4 * 3) ≤ 1 / 2 / L ^ 4 := by
      rw [show 4 * 3 = 4 + 4 + 4 by norm_num, pow_add, pow_add, div_le_div_iff₀ (by positivity) hL4]
      have : (16 : ℝ) * 16 ≤ L ^ 4 * L ^ 4 := by nlinarith
      nlinarith [mul_le_mul this hL8 (by norm_num) (by positivity)]
    have hK6 : K ≤ K ^ 6 := by
      calc K = K ^ 1 := (pow_one K).symm
        _ ≤ K ^ 6 := pow_le_pow_right₀ hK (by norm_num)
    have hKP : 0 ≤ K * P * Ξ := mul_nonneg (mul_nonneg (by linarith) hP) hΞ
    have hK6P : K * P * Ξ ≤ K ^ 6 * P * Ξ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hK6 hP) hΞ
    have hpos : 0 ≤ 1 / L ^ 4 * R := by positivity
    have hR8 : 4 * (2 / L ^ (4 * 2) * R) ≤ (1 / L ^ 4 * R) / 2 := by
      have h1 := mul_le_mul_of_nonneg_right e8 hR
      have h2 : 4 * (2 / L ^ (4 * 2) * R) = 8 / L ^ (4 * 2) * R := by ring
      have h3 : 1 / 2 / L ^ 4 * R = (1 / L ^ 4 * R) / 2 := by ring
      linarith [hpos]
    have hR12 : 4 * (2 / L ^ (4 * 3) * R) ≤ (1 / L ^ 4 * R) / 2 := by
      have h1 := mul_le_mul_of_nonneg_right e12 hR
      have h2 : 4 * (2 / L ^ (4 * 3) * R) = 8 / L ^ (4 * 3) * R := by ring
      have h3 : 1 / 2 / L ^ 4 * R = (1 / L ^ 4 * R) / 2 := by ring
      linarith
    have hR4 : 2 / L ^ (4 * 1) * R = 2 * (1 / L ^ 4 * R) := by ring
    have hR3 : 3 / L ^ 4 * R = 3 * (1 / L ^ 4 * R) := by ring
    have hx : 0 ≤ K ^ 6 * P * Ξ := le_trans hKP hK6P
    simp only [pow_one] at r1 v1 ⊢
    rw [show 4 * 1 = 4 by norm_num] at hR4
    linarith
  calc ∑ i : Fin 3, ((∑ u ∈ U, lam u * ρ i u ^ 1 + ∑ u ∈ U, lam u * V i u ^ 1) +
        4 * (∑ u ∈ U, lam u * ρ i u ^ 2 + ∑ u ∈ U, lam u * V i u ^ 2) +
        4 * (∑ u ∈ U, lam u * ρ i u ^ 3 + ∑ u ∈ U, lam u * V i u ^ 3))
      ≤ ∑ _i : Fin 3, (3 / L ^ 4 * R + 700 * K ^ 6 * P * Ξ) := sum_le_sum fun i _ => hb i
    _ = 9 / L ^ 4 * R + 2100 * K ^ 6 * P * Ξ := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring

open Classical in
/-- The three classes of frequency triples: `‖Σ_ϑ c₁c₂c₃ J* - R₀* ∏ Φ_i‖ ≤ 4ε₀R₀* + 8K³Z^{6K}B +
16GηR₀*`. -/
theorem prop63_classes (a : Fin 3 → ℤ) (ha : ∀ i, a i ≠ 0) (T : Fin 3 → Finset ℝ)
    (h0T : ∀ i, (0 : ℝ) ∈ T i) {s ε : ℝ} (hsε : 2 * ε < s)
    (hsep : ∀ i, ∀ x ∈ T i, ∀ y ∈ T i, x ≠ y → s ≤ |x - y|)
    (hsep0 : ∀ i, ∀ x ∈ T i, x ≠ 0 → s ≤ |x|)
    (c : Fin 3 → ℝ → ℂ) (J : ℝ × ℝ × ℝ → ℂ) (Φ : Fin 3 → ℂ) {R B G η δ ε₀ C : ℝ}
    (hR : 0 ≤ R) (hB : 0 ≤ B) (hC : 0 ≤ C) (hδ0 : 0 ≤ δ) (hδG : δ ≤ 4 * G * η)
    (hε₀ : 0 ≤ ε₀) (hε₀4 : ε₀ ≤ 1 / 4)
    (hJ0 : J (0, 0, 0) = R) (hJR : ∀ p, ‖J p‖ ≤ R)
    (hJB : ∀ p ∈ T 0 ×ˢ T 1 ×ˢ T 2, p ≠ (0, 0, 0) → ¬ (|(a 1 : ℝ) * p.1 - a 0 * p.2.1| ≤ ε ∧
      |(a 2 : ℝ) * p.1 - a 0 * p.2.2| ≤ ε ∧ |(a 2 : ℝ) * p.2.1 - a 1 * p.2.2| ≤ ε) → ‖J p‖ ≤ B)
    (hb : ∀ i, ∑ x ∈ T i, ‖c i x‖ ≤ C) (he : ∀ i, ‖c i 0 - Φ i‖ ≤ ε₀) (hΦ : ∀ i, ‖Φ i‖ ≤ 1)
    (hf : ∀ i, ∑ x ∈ T i, ‖c i x‖ ^ 2 ≤ 4) (hg : ∀ x ∈ T 0, x ≠ 0 → ‖c 0 x‖ ≤ δ) :
    ‖∑ p ∈ T 0 ×ˢ T 1 ×ˢ T 2, c 0 p.1 * c 1 p.2.1 * c 2 p.2.2 * J p - R * (Φ 0 * Φ 1 * Φ 2)‖ ≤
      4 * ε₀ * R + C ^ 3 * B + 16 * G * η * R := by
  set S := T 0 ×ˢ T 1 ×ˢ T 2 with hS
  set F : ℝ × ℝ × ℝ → ℂ := fun p => c 0 p.1 * c 1 p.2.1 * c 2 p.2.2 * J p with hF
  set close : ℝ × ℝ × ℝ → Prop := fun p => |(a 1 : ℝ) * p.1 - a 0 * p.2.1| ≤ ε ∧
      |(a 2 : ℝ) * p.1 - a 0 * p.2.2| ≤ ε ∧ |(a 2 : ℝ) * p.2.1 - a 1 * p.2.2| ≤ ε with hclose
  have h0S : ((0 : ℝ), (0 : ℝ), (0 : ℝ)) ∈ S := by
    rw [hS, mem_product, mem_product]; exact ⟨h0T 0, h0T 1, h0T 2⟩
  -- split off `ϑ = 0`, then far and class (3)
  have hsplit : ∑ p ∈ S, F p = F (0, 0, 0) + (∑ p ∈ (S.erase (0, 0, 0)).filter close, F p +
      ∑ p ∈ (S.erase (0, 0, 0)).filter (fun p => ¬ close p), F p) := by
    rw [← add_sum_erase _ _ h0S, sum_filter_add_sum_filter_not]
  have hclass3 : (S.erase (0, 0, 0)).filter close =
      S.filter (fun p => p ≠ (0, 0, 0) ∧ close p) := by
    ext p; simp only [mem_filter, mem_erase]; tauto
  -- class (1)
  have h1 : ‖F (0, 0, 0) - R * (Φ 0 * Φ 1 * Φ 2)‖ ≤ 4 * ε₀ * R := by
    rw [hF]; simp only
    rw [hJ0, show c 0 0 * c 1 0 * c 2 0 * (R : ℂ) - R * (Φ 0 * Φ 1 * Φ 2) =
      (R : ℂ) * (c 0 0 * c 1 0 * c 2 0 - Φ 0 * Φ 1 * Φ 2) by ring, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hR]
    have ht := norm_prod_sub_prod_le univ Φ (fun i => c i 0) (fun _ => ε₀) (fun i _ => hΦ i)
      (fun i _ => by rw [norm_sub_rev]; exact he i)
    simp only [Fin.prod_univ_three, prod_const, card_univ, Fintype.card_fin] at ht
    rw [norm_sub_rev] at ht
    have hq : (1 + ε₀) ^ 3 - 1 ≤ 4 * ε₀ := by nlinarith [mul_nonneg hε₀ hε₀]
    calc R * ‖c 0 0 * c 1 0 * c 2 0 - Φ 0 * Φ 1 * Φ 2‖ ≤ R * (4 * ε₀) :=
          mul_le_mul_of_nonneg_left (ht.trans hq) hR
      _ = 4 * ε₀ * R := by ring
  -- class (2)
  have h2 : ‖∑ p ∈ (S.erase (0, 0, 0)).filter (fun p => ¬ close p), F p‖ ≤ C ^ 3 * B := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ p ∈ (S.erase (0, 0, 0)).filter (fun p => ¬ close p), ‖F p‖
        ≤ ∑ p ∈ (S.erase (0, 0, 0)).filter (fun p => ¬ close p),
            ‖c 0 p.1‖ * ‖c 1 p.2.1‖ * ‖c 2 p.2.2‖ * B := by
          apply sum_le_sum; intro p hp
          rw [mem_filter, mem_erase] at hp
          rw [hF]; simp only [norm_mul]
          exact mul_le_mul_of_nonneg_left (hJB p hp.1.2 hp.1.1 hp.2) (by positivity)
      _ ≤ ∑ p ∈ S, ‖c 0 p.1‖ * ‖c 1 p.2.1‖ * ‖c 2 p.2.2‖ * B :=
          sum_le_sum_of_subset_of_nonneg ((filter_subset _ _).trans (erase_subset _ _))
            (fun _ _ _ => by positivity)
      _ = (∑ x ∈ T 0, ‖c 0 x‖) * ((∑ y ∈ T 1, ‖c 1 y‖) * ((∑ z ∈ T 2, ‖c 2 z‖) * B)) := by
          rw [hS, sum_product]
          conv_rhs => rw [sum_mul]
          apply sum_congr rfl; intro x _
          rw [sum_product]
          simp only
          conv_rhs => simp only [sum_mul, mul_sum]
          rw [sum_comm]
          apply sum_congr rfl; intro y _
          apply sum_congr rfl; intro z _
          ring
      _ ≤ C * (C * (C * B)) := by
          have h0 : ∀ i, 0 ≤ ∑ x ∈ T i, ‖c i x‖ := fun i => sum_nonneg fun _ _ => norm_nonneg _
          have i3 : (∑ z ∈ T 2, ‖c 2 z‖) * B ≤ C * B := mul_le_mul_of_nonneg_right (hb 2) hB
          have i2 : (∑ y ∈ T 1, ‖c 1 y‖) * ((∑ z ∈ T 2, ‖c 2 z‖) * B) ≤ C * (C * B) :=
            mul_le_mul (hb 1) i3 (mul_nonneg (h0 2) hB) hC
          exact mul_le_mul (hb 0) i2 (mul_nonneg (h0 1) (mul_nonneg (h0 2) hB)) hC
      _ = C ^ 3 * B := by ring
  -- class (3)
  have h3 : ‖∑ p ∈ (S.erase (0, 0, 0)).filter close, F p‖ ≤ 16 * G * η * R := by
    rw [hclass3, hS]
    exact class3_paper_const a ha T hsε hsep hsep0 c J hδ0 hδG hg (hf 1) (hf 2) hJR
  rw [hsplit, show F (0, 0, 0) + (∑ p ∈ (S.erase (0, 0, 0)).filter close, F p +
      ∑ p ∈ (S.erase (0, 0, 0)).filter (fun p => ¬ close p), F p) - R * (Φ 0 * Φ 1 * Φ 2) =
      (F (0, 0, 0) - R * (Φ 0 * Φ 1 * Φ 2)) +
        (∑ p ∈ (S.erase (0, 0, 0)).filter (fun p => ¬ close p), F p +
          ∑ p ∈ (S.erase (0, 0, 0)).filter close, F p) by ring]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add h1 ((norm_add_le _ _).trans (add_le_add h2 h3))).trans (le_of_eq ?_)
  ring

open Classical in
/-- **Proposition 6.3** of Paper I, from Lemmas 5.1, 6.1 and 6.2 and the parameter conditions. -/
theorem prop63 {ι : Type*} (U : Finset ι) (lam : ι → ℝ) (hlam : ∀ u ∈ U, 0 ≤ lam u)
    (w wt : Fin 3 → ι → ℂ) (ρ V : Fin 3 → ι → ℝ) (hρ0 : ∀ i u, 0 ≤ ρ i u) (hV0 : ∀ i u, 0 ≤ V i u)
    (hw : ∀ i, ∀ u ∈ U, ‖w i u‖ = 1) (ha5 : ∀ i, ∀ u ∈ U, ‖w i u - wt i u‖ ≤ ρ i u + V i u)
    (a : Fin 3 → ℤ) (ha : ∀ i, a i ≠ 0) (T : Fin 3 → Finset ℝ) (h0T : ∀ i, (0 : ℝ) ∈ T i)
    {s ε : ℝ} (hsε : 2 * ε < s)
    (hsep : ∀ i, ∀ x ∈ T i, ∀ y ∈ T i, x ≠ y → s ≤ |x - y|)
    (hsep0 : ∀ i, ∀ x ∈ T i, x ≠ 0 → s ≤ |x|)
    (c : Fin 3 → ℝ → ℂ) (J : ℝ × ℝ × ℝ → ℂ) (Φ : Fin 3 → ℂ)
    {L Z H B X G η δ ε₀ : ℝ} {K : ℕ}
    (hL : 2 ≤ L) (hK : 1 ≤ K) (hZ : 1 ≤ Z) (hH : 0 < H + 1) (hB : 0 ≤ B) (hX : 0 < X)
    (hδ0 : 0 ≤ δ) (hδG : δ ≤ 4 * G * η) (hε₀ : 0 ≤ ε₀) (hε₀4 : ε₀ ≤ 1 / 4)
    (hε₀def : ε₀ ≤ 2 / L ^ 4 + 4 * (K : ℝ) ^ 2 * Z ^ (2 * K) / (H + 1))
    (hexp : ∑ u ∈ U, lam u * (wt 0 u * wt 1 u * wt 2 u) =
      ∑ p ∈ T 0 ×ˢ T 1 ×ˢ T 2, c 0 p.1 * c 1 p.2.1 * c 2 p.2.2 * J p)
    (hJ0 : J (0, 0, 0) = ∑ u ∈ U, lam u) (hJR : ∀ p, ‖J p‖ ≤ ∑ u ∈ U, lam u)
    (hJB : ∀ p ∈ T 0 ×ˢ T 1 ×ˢ T 2, p ≠ (0, 0, 0) → ¬ (|(a 1 : ℝ) * p.1 - a 0 * p.2.1| ≤ ε ∧
      |(a 2 : ℝ) * p.1 - a 0 * p.2.2| ≤ ε ∧ |(a 2 : ℝ) * p.2.1 - a 1 * p.2.2| ≤ ε) → ‖J p‖ ≤ B)
    (hb : ∀ i, ∑ x ∈ T i, ‖c i x‖ ≤ 2 * K * Z ^ (2 * K))
    (he : ∀ i, ‖c i 0 - Φ i‖ ≤ ε₀) (hΦ : ∀ i, ‖Φ i‖ ≤ 1)
    (hf : ∀ i, ∑ x ∈ T i, ‖c i x‖ ^ 2 ≤ 4) (hg : ∀ x ∈ T 0, x ≠ 0 → ‖c 0 x‖ ≤ δ)
    (hρ : ∀ i, ∀ N : ℕ, 1 ≤ N → N ≤ 3 → ∑ u ∈ U, lam u * ρ i u ^ N ≤
      2 / L ^ (4 * N) * (∑ u ∈ U, lam u) +
        12 * K * Z ^ (6 * K) * ((∑ u ∈ U, lam u) / (H + 1) + B))
    (hV : ∀ i, ∀ N : ℕ, 1 ≤ N → N ≤ 3 → ∑ u ∈ U, lam u * V i u ^ N ≤
      64 * (K : ℝ) ^ 6 * Z ^ (6 * K) * ((∑ u ∈ U, lam u) / (H + 1) + B))
    (hC3 : 2200 * (K : ℝ) ^ 6 * Z ^ (6 * K) * (1 / (H + 1) + B / X ^ 2) ≤ 1 / L ^ 4) :
    ‖∑ u ∈ U, lam u * (w 0 u * w 1 u * w 2 u) - (∑ u ∈ U, lam u) * (Φ 0 * Φ 1 * Φ 2)‖ ≤
      (16 * G * η + 18 / L ^ 4) * (∑ u ∈ U, lam u) + X ^ 2 / L ^ 4 := by
  set R := ∑ u ∈ U, lam u with hRdef
  have hR : 0 ≤ R := sum_nonneg hlam
  set P := Z ^ (6 * K) with hPdef
  have hP1 : 1 ≤ P := one_le_pow₀ hZ
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK
  set Ξ := R / (H + 1) + B with hΞ
  have hΞ0 : 0 ≤ Ξ := add_nonneg (div_nonneg hR hH.le) hB
  -- the telescoping step
  have ht := prop63_telescope U lam hlam w wt ρ V hρ0 hV0 hw ha5 hR hL hKr (by linarith) hΞ0
    hρ hV
  have hdiff : ‖∑ u ∈ U, lam u * (w 0 u * w 1 u * w 2 u) - ∑ u ∈ U, lam u * (wt 0 u * wt 1 u * wt 2 u)‖ ≤
      ∑ u ∈ U, lam u * ‖w 0 u * w 1 u * w 2 u - wt 0 u * wt 1 u * wt 2 u‖ := by
    rw [← sum_sub_distrib]
    refine (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun u hu => ?_))
    rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hlam u hu)]
  -- the classes
  have hZ2 : Z ^ (2 * K) ≤ P := pow_le_pow_right₀ hZ (by omega)
  have hC0 : (0 : ℝ) ≤ 2 * K * Z ^ (2 * K) := by positivity
  have hcl := prop63_classes a ha T h0T hsε hsep hsep0 c J Φ hR hB hC0 hδ0 hδG hε₀ hε₀4
    hJ0 hJR hJB hb he hΦ hf hg
  rw [← hexp] at hcl
  -- combine
  have htot : ‖∑ u ∈ U, lam u * (w 0 u * w 1 u * w 2 u) - R * (Φ 0 * Φ 1 * Φ 2)‖ ≤
      9 / L ^ 4 * R + 2100 * (K : ℝ) ^ 6 * P * Ξ + (4 * ε₀ * R + (2 * K * Z ^ (2 * K)) ^ 3 * B +
        16 * G * η * R) := by
    have := norm_add_le (∑ u ∈ U, lam u * (w 0 u * w 1 u * w 2 u) -
      ∑ u ∈ U, lam u * (wt 0 u * wt 1 u * wt 2 u))
      (∑ u ∈ U, lam u * (wt 0 u * wt 1 u * wt 2 u) - R * (Φ 0 * Φ 1 * Φ 2))
    rw [sub_add_sub_cancel] at this
    linarith
  refine htot.trans ?_
  -- the arithmetic of the last display, then (C3)
  have hL4 : 0 < L ^ 4 := by positivity
  have hK2 : (K : ℝ) ^ 2 ≤ K ^ 6 := pow_le_pow_right₀ hKr (by norm_num)
  have hK3 : (K : ℝ) ^ 3 ≤ K ^ 6 := pow_le_pow_right₀ hKr (by norm_num)
  have hZ6 : (Z ^ (2 * K)) ^ 3 = P := by rw [hPdef, ← pow_mul]; ring_nf
  have hcube : (2 * K * Z ^ (2 * K)) ^ 3 * B ≤ 8 * K ^ 6 * P * B := by
    rw [mul_pow, mul_pow, hZ6]
    have : (2 : ℝ) ^ 3 * (K : ℝ) ^ 3 * P * B ≤ 8 * K ^ 6 * P * B := by
      have hPB : 0 ≤ P * B := mul_nonneg (by linarith) hB
      nlinarith [mul_le_mul_of_nonneg_right hK3 hPB]
    linarith
  have hε4 : 4 * ε₀ * R ≤ 8 / L ^ 4 * R + 16 * K ^ 6 * P * (R / (H + 1)) := by
    have h1 : 4 * ε₀ * R ≤ 4 * (2 / L ^ 4 + 4 * (K : ℝ) ^ 2 * Z ^ (2 * K) / (H + 1)) * R :=
      mul_le_mul_of_nonneg_right (by linarith) hR
    have h2 : (K : ℝ) ^ 2 * Z ^ (2 * K) ≤ K ^ 6 * P :=
      mul_le_mul hK2 hZ2 (by positivity) (by positivity)
    have h3 : 4 * (4 * (K : ℝ) ^ 2 * Z ^ (2 * K) / (H + 1)) * R ≤ 16 * K ^ 6 * P * (R / (H + 1)) := by
      rw [show 4 * (4 * (K : ℝ) ^ 2 * Z ^ (2 * K) / (H + 1)) * R =
        16 * ((K : ℝ) ^ 2 * Z ^ (2 * K)) * (R / (H + 1)) by ring]
      exact mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hR hH.le)
    have h4 : 4 * (2 / L ^ 4 + 4 * (K : ℝ) ^ 2 * Z ^ (2 * K) / (H + 1)) * R =
        8 / L ^ 4 * R + 4 * (4 * (K : ℝ) ^ 2 * Z ^ (2 * K) / (H + 1)) * R := by ring
    linarith
  -- (C3)
  have hc3a : 2200 * (K : ℝ) ^ 6 * P * (R / (H + 1)) ≤ R / L ^ 4 := by
    have h1 : 2200 * (K : ℝ) ^ 6 * P * (1 / (H + 1)) ≤ 1 / L ^ 4 := by
      refine le_trans ?_ hC3
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith [div_nonneg hB (by positivity : (0 : ℝ) ≤ X ^ 2)]
    have := mul_le_mul_of_nonneg_right h1 hR
    calc 2200 * (K : ℝ) ^ 6 * P * (R / (H + 1)) = 2200 * (K : ℝ) ^ 6 * P * (1 / (H + 1)) * R := by
          ring
      _ ≤ 1 / L ^ 4 * R := this
      _ = R / L ^ 4 := by ring
  have hc3b : 2200 * (K : ℝ) ^ 6 * P * B ≤ X ^ 2 / L ^ 4 := by
    have h1 : 2200 * (K : ℝ) ^ 6 * P * (B / X ^ 2) ≤ 1 / L ^ 4 := by
      refine le_trans ?_ hC3
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith [div_nonneg (zero_le_one) hH.le]
    have hX2 : 0 < X ^ 2 := by positivity
    have := mul_le_mul_of_nonneg_right h1 hX2.le
    calc 2200 * (K : ℝ) ^ 6 * P * B = 2200 * (K : ℝ) ^ 6 * P * (B / X ^ 2) * X ^ 2 := by
          field_simp
      _ ≤ 1 / L ^ 4 * X ^ 2 := this
      _ = X ^ 2 / L ^ 4 := by ring
  have hKP : 0 ≤ (K : ℝ) ^ 6 * P := by positivity
  have hRH : 0 ≤ R / (H + 1) := div_nonneg hR hH.le
  set A1 := (K : ℝ) ^ 6 * P * (R / (H + 1)) with hA1
  set A2 := (K : ℝ) ^ 6 * P * B with hA2
  set q := R / L ^ 4 with hq
  have hA10 : 0 ≤ A1 := mul_nonneg hKP hRH
  have hA20 : 0 ≤ A2 := mul_nonneg hKP hB
  have d1 : 2100 * (K : ℝ) ^ 6 * P * (R / (H + 1) + B) = 2100 * A1 + 2100 * A2 := by
    rw [hA1, hA2]; ring
  have d2 : 9 / L ^ 4 * R = 9 * q := by rw [hq]; ring
  have d3 : 8 / L ^ 4 * R = 8 * q := by rw [hq]; ring
  have d4 : (16 * G * η + 18 / L ^ 4) * R = 16 * G * η * R + 18 * q := by rw [hq]; ring
  have d5 : 16 * (K : ℝ) ^ 6 * P * (R / (H + 1)) = 16 * A1 := by rw [hA1]; ring
  have d6 : 8 * (K : ℝ) ^ 6 * P * B = 8 * A2 := by rw [hA2]; ring
  have d7 : 2200 * (K : ℝ) ^ 6 * P * (R / (H + 1)) = 2200 * A1 := by rw [hA1]; ring
  have d8 : 2200 * (K : ℝ) ^ 6 * P * B = 2200 * A2 := by rw [hA2]; ring
  rw [d7] at hc3a; rw [d8] at hc3b; rw [d5, d3] at hε4; rw [d6] at hcube
  rw [d1, d2, d4]
  linarith

end DigitSums

#print axioms DigitSums.prop63_telescope
#print axioms DigitSums.prop63_classes
#print axioms DigitSums.prop63
