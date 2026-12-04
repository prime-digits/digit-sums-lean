import DigitSums.LemmaAprime

/-!
# Paper III, Lemma A″: long runs allowed in the highest digits

Paper: `papers/paper-III-every-n/prime_plus_integer_every_n.tex`, Section `sec:top`, Lemma A″.

Let `Q ≥ 10^7`, `0 ≤ n < 2^Q`, `T₀ = ⌊16Q/17⌋`, `R ≥ 14` with no `R + 1` consecutive equal binary
digits of `n` at positions below `T₀` (`NoRun n T₀ R`; the digits at `T₀` and above are arbitrary),
and `‖α - 1/2‖ ≤ 0.04`. Then for all `κ ≤ 10 λ` and real `t`,
`|Σ_{u < 2^λ} f(u 2^κ) e(-u t)| ≤ 2^λ (159/160)^{⌊λ/(3(R+5))⌋ - 2}` (`lemmaApp`; natural
subtraction in the exponent; the paper assumes `λ ≥ 1` and that `n` has exactly `Q` digits, which
the proof does not use).

The proof is the paper's. Case 1 (`3κ + λ ≤ 3T₀`): the block argument of Lemma A′ on the first
`λ₁ = min(λ, T₀ - κ) ≥ λ/3` digits (`Ap_low_gen`, with `boundary_block_gen`); the other factor, if
any, is at most `1`. Case 2 (`3κ + λ > 3T₀`): the window passes position `Q` by
`k = min(λ, κ + λ - Q)`, and of two consecutive factors `|cos π(α - 2^{j+Q'} t)|` one is at most
`cos(0.46π/3) ≤ 0.887 ≤ (159/160)^{19}` (`cos_046`, `pow19`); the exponent count uses
`Q ≥ 10^7`, `κ ≤ 10λ` and `R ≥ 14` (by `omega`).
-/

namespace DigitSums

open Finset

/-- `boundary_block` with the run condition only below position `T`. -/
theorem boundary_block_gen {n T R κ lam i : ℕ} (hrun : NoRun n T R) (hpos : κ + 2 * i + R < T)
    (hi : 2 * i + R < lam) :
    ∃ istar, i ≤ istar ∧ istar + 3 ≤ i + ((R - 1) / 2 + 3) ∧
      (∀ k, i ≤ k → k < istar → ebit (n / 2 ^ κ % 2 ^ lam) k = true ∧
        dbit (n / 2 ^ κ % 2 ^ lam) k = true) ∧
      (ebit (n / 2 ^ κ % 2 ^ lam) istar = false ∨ dbit (n / 2 ^ κ % 2 ^ lam) istar = false) := by
  classical
  set m := n / 2 ^ κ % 2 ^ lam with hm
  obtain ⟨q', hq1, hq2, hq3⟩ := hrun (κ + 2 * i) (by omega)
  have hP : ∃ q, 2 * i ≤ q ∧ q < 2 * i + R ∧ bit m q ≠ bit m (q + 1) := by
    refine ⟨q' - κ, by omega, by omega, ?_⟩
    rw [hm, bit_shift_mod (by omega), bit_shift_mod (by omega), show κ + (q' - κ) = q' by omega,
      show κ + (q' - κ + 1) = q' + 1 by omega]
    exact hq3
  have hspec := Nat.find_spec hP
  have hmin : ∀ q < Nat.find hP, ¬ (2 * i ≤ q ∧ q < 2 * i + R ∧ bit m q ≠ bit m (q + 1)) :=
    fun q hq => Nat.find_min hP hq
  set q0 := Nat.find hP with hq0
  refine ⟨q0 / 2, by omega, by omega, ?_, ?_⟩
  · intro k hk1 hk2
    have h1 := hmin (2 * k) (by omega)
    have h2 := hmin (2 * k + 1) (by omega)
    push Not at h1 h2
    have e1 : bit m (2 * k) = bit m (2 * k + 1) := h1 (by omega) (by omega)
    have e2 : bit m (2 * k + 1) = bit m (2 * k + 1 + 1) := h2 (by omega) (by omega)
    simp only [ebit, dbit, beq_iff_eq]
    exact ⟨e1.symm, e2.symm⟩
  · rcases Nat.mod_two_eq_zero_or_one q0 with h | h
    · left
      have e : 2 * (q0 / 2) = q0 := by omega
      simp only [ebit, beq_eq_false_iff_ne, e]
      exact fun h' => hspec.2.2 h'.symm
    · right
      have e : 2 * (q0 / 2) + 1 = q0 := by omega
      simp only [dbit, beq_eq_false_iff_ne, show 2 * (q0 / 2) + 2 = q0 + 1 by omega, e]
      exact hspec.2.2 ∘ Eq.symm

/-- **The block argument on the first `λ₁` digits** (Case 1 of Lemma A″; `Ap_low` is
`λ₁ = λ`, `T = Q`). -/
theorem Ap_low_gen {Q n R κ lam lam1 T : ℕ} (hR : 1 ≤ R) (hrun : NoRun n T R) (hn : n < 2 ^ Q)
    (hlam : lam ≤ Q - κ) (hl1 : lam1 ≤ lam) (hl1T : κ + lam1 ≤ T) {α : ℝ}
    (hα : dnorm (α - 1 / 2) ≤ 0.04) (t : ℝ) :
    ‖∑ u ∈ range (2 ^ lam), fA (Q - κ) (n / 2 ^ κ) α u * ee (-(u * t))‖ ≤
      2 ^ lam * (159 / 160) ^ ((lam1 / 2 - 1) / ((R - 1) / 2 + 3)) := by
  obtain ⟨B, hB⟩ : ∃ B, B = (R - 1) / 2 + 3 := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = (lam1 / 2 - 1) / B := ⟨_, rfl⟩
  rw [← hB, ← hS]
  set m := n / 2 ^ κ % 2 ^ lam with hm
  have h1 := sum_le_Ssum hlam (div_two_pow_lt (κ := κ) hn) α t
  have hB0 : 0 < B := by omega
  have hSB : S * B ≤ lam1 / 2 - 1 := by rw [hS]; exact Nat.div_mul_le_self _ _
  have hW := Wmass_mono m α (-t) (show 2 * (S * B) ≤ lam by omega)
  rw [← tot_massAt] at hW
  have hbd : ∀ s < S, ∃ istar, s * B ≤ istar ∧ istar + 3 ≤ s * B + B ∧
      (∀ k, s * B ≤ k → k < istar → ebit m k = true ∧ dbit m k = true) ∧
        (ebit m istar = false ∨ dbit m istar = false) := by
    intro s hs
    have hsB : (s + 1) * B ≤ S * B := Nat.mul_le_mul_right B hs
    rw [add_mul, one_mul] at hsB
    have h2B : R + 4 ≤ 2 * B := by omega
    have := boundary_block_gen (n := n) (T := T) (R := R) (κ := κ) (lam := lam) (i := s * B) hrun
      (by omega) (by omega)
    rw [← hB] at this
    exact this
  have hbl := blocks_le (a := acoef α (-t)) (fun k => acoef_nonneg _ _ k)
    (fun k => acoef_le _ _ k) (acoef_good hα) (ebit m) (dbit m) (massAt m α (-t))
    (fun k => ⟨by unfold massAt; positivity, by unfold massAt; positivity⟩)
    (mass_step m α (-t)) B S hbd
  rw [tot_massAt_zero, mul_one] at hbl
  have h2 : (0 : ℝ) < 2 ^ lam := by positivity
  calc ‖∑ u ∈ range (2 ^ lam), fA (Q - κ) (n / 2 ^ κ) α u * ee (-(u * t))‖
      ≤ ‖Ssum m α (-t) lam 0‖ + ‖Ssum m α (-t) lam 1‖ := h1
    _ = 2 ^ lam * ((‖Ssum m α (-t) lam 0‖ + ‖Ssum m α (-t) lam 1‖) / 2 ^ lam) := by
        field_simp
    _ ≤ 2 ^ lam * (159 / 160) ^ S :=
        mul_le_mul_of_nonneg_left (hW.trans hbl) h2.le

/-- Every sum of unimodular terms over `2^L` indices is at most `2^L`. -/
theorem norm_sum_fA_le (Q' N' L : ℕ) (α t : ℝ) :
    ‖∑ u ∈ range (2 ^ L), fA Q' N' α u * ee (-(u * t))‖ ≤ 2 ^ L := by
  refine (norm_sum_le _ _).trans (le_of_eq ?_)
  simp [fA, norm_ee]

theorem cos_046 : Real.cos (Real.pi * (0.46 / 3)) ≤ 0.887 := by
  have hpi1 := Real.pi_gt_d2
  have hpi2 := Real.pi_lt_d2
  set x := Real.pi * (0.46 / 3) with hx
  have hx0 : 0 ≤ x := by positivity
  have hb := Real.cos_bound (show |x| ≤ 1 by rw [abs_of_nonneg hx0]; nlinarith)
  rw [abs_of_nonneg hx0] at hb
  have h1 := (abs_le.1 hb).2
  have hlo : (0.4814 : ℝ) ≤ x := by rw [hx]; nlinarith
  have hhi : x ≤ 0.483 := by rw [hx]; nlinarith
  have h2 : (0.4814 : ℝ) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (by norm_num) hlo 2
  have h4 : x ^ 4 ≤ (0.483 : ℝ) ^ 4 := pow_le_pow_left₀ hx0 hhi 4
  nlinarith

theorem pow19 : (0.887 : ℝ) ≤ (159 / 160) ^ 19 := by norm_num

/-- **Lemma A″** (Paper III). -/
theorem lemmaApp {Q n R : ℕ} (hQ : 10 ^ 7 ≤ Q) (hn : n < 2 ^ Q) (hR : 14 ≤ R)
    (hrun : NoRun n (16 * Q / 17) R) {α : ℝ} (hα : dnorm (α - 1 / 2) ≤ 0.04) (κ lam : ℕ)
    (hκ : κ ≤ 10 * lam) (t : ℝ) :
    ‖∑ u ∈ range (2 ^ lam), fA Q n α (u * 2 ^ κ) * ee (-(u * t))‖ ≤
      2 ^ lam * (159 / 160) ^ (lam / (3 * (R + 5)) - 2) := by
  set T0 := 16 * Q / 17 with hT0
  set Q' := Q - κ with hQ'
  set N' := n / 2 ^ κ with hN'def
  have hc0 : (0 : ℝ) ≤ 159 / 160 := by norm_num
  have hc1 : (159 / 160 : ℝ) ≤ 1 := by norm_num
  have hred : ∑ u ∈ range (2 ^ lam), fA Q n α (u * 2 ^ κ) * ee (-(u * t)) =
      ee (-(α * s (n % 2 ^ κ))) * ∑ u ∈ range (2 ^ lam), fA Q' N' α u * ee (-(u * t)) := by
    rw [mul_sum]; apply sum_congr rfl; intro u _; rw [fA_dilate hn]; ring
  rw [hred, norm_mul, norm_ee, one_mul]
  -- the factorization for `λ > Q'`
  have hfactor : ∀ (hlt : Q' < lam), ∑ u ∈ range (2 ^ lam), fA Q' N' α u * ee (-(u * t)) =
      (∑ u ∈ range (2 ^ Q'), fA Q' N' α u * ee (-(u * t))) *
        ∏ j ∈ range (lam - Q'), (1 + ee (α + 2 ^ j * (-(2 ^ Q' * t)))) := by
    intro hlt
    rw [← sum_ee_digit, show 2 ^ lam = 2 ^ Q' * 2 ^ (lam - Q') by rw [← pow_add]; congr 1; omega,
      sum_range_mul_split, sum_mul]
    simp_rw [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl; intro i hi
    apply sum_congr rfl; intro v _
    have hi' : i < 2 ^ Q' := mem_range.1 hi
    have hf : fA Q' N' α (i + 2 ^ Q' * v) = fA Q' N' α i * ee (α * s v) := by
      unfold fA DQ
      rw [s_add_two_pow_mul hi', RQ_congr (y := i) (by rw [Nat.add_mul_mod_self_left]),
        ← ee_add]
      exact congrArg ee (by push_cast; ring)
    have he : ee (-(((i + 2 ^ Q' * v : ℕ) : ℝ) * t)) * ee (α * s v) =
        ee (-((i : ℝ) * t)) * ee (α * s v + (-(2 ^ Q' * t)) * v) := by
      rw [← ee_add, ← ee_add]; exact congrArg ee (by push_cast; ring)
    rw [hf]
    linear_combination fA Q' N' α i * he
  have hfac : ∀ j, ‖1 + ee (α + 2 ^ j * (-(2 ^ Q' * t)))‖ =
      2 * |Real.cos (Real.pi * (α + 2 ^ j * (-(2 ^ Q' * t))))| := by
    intro j
    have := norm_ee_add_ee 0 (α + 2 ^ j * (-(2 ^ Q' * t)))
    rw [ee_zero, sub_zero] at this
    exact this
  rcases le_or_gt (3 * κ + lam) (3 * T0) with hcase | hcase
  · -- Case 1
    set lam1 := min lam (T0 - κ) with hl1
    have hl1lam : lam1 ≤ lam := min_le_left _ _
    have hl13 : lam / 3 ≤ lam1 := by rw [hl1]; omega
    have hT0Q : T0 ≤ Q := by omega
    have hexp : lam / (3 * (R + 5)) - 2 ≤ (lam1 / 2 - 1) / ((R - 1) / 2 + 3) := by
      have h1 := exp_count (lam := lam1) (by omega : 1 ≤ R)
      have h2 : lam / (3 * (R + 5)) ≤ lam1 / (R + 5) := by
        rw [← Nat.div_div_eq_div_mul]
        exact Nat.div_le_div_right hl13
      omega
    rcases le_or_gt lam Q' with hlam | hlam
    · refine (Ap_low_gen (by omega) hrun hn hlam hl1lam (by omega) hα t).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hc0 hc1 hexp) (by positivity))
    · rw [hfactor hlam, norm_mul, norm_prod]
      have hA := Ap_low_gen (lam := Q') (lam1 := lam1) (by omega) hrun hn le_rfl (by omega)
        (by omega) hα t
      have hP : ∏ j ∈ range (lam - Q'), ‖1 + ee (α + 2 ^ j * (-(2 ^ Q' * t)))‖ ≤
          2 ^ (lam - Q') := by
        calc ∏ j ∈ range (lam - Q'), ‖1 + ee (α + 2 ^ j * (-(2 ^ Q' * t)))‖
            ≤ ∏ _j ∈ range (lam - Q'), (2 : ℝ) := by
              refine prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ => ?_)
              rw [hfac]
              have := Real.abs_cos_le_one (Real.pi * (α + 2 ^ j * (-(2 ^ Q' * t))))
              linarith
          _ = 2 ^ (lam - Q') := by rw [prod_const, card_range]
      calc _ ≤ (2 ^ Q' * (159 / 160) ^ ((lam1 / 2 - 1) / ((R - 1) / 2 + 3))) * 2 ^ (lam - Q') :=
            mul_le_mul hA hP (prod_nonneg (fun _ _ => norm_nonneg _)) (by positivity)
        _ = 2 ^ lam * (159 / 160) ^ ((lam1 / 2 - 1) / ((R - 1) / 2 + 3)) := by
            have hp : (2 : ℝ) ^ lam = 2 ^ Q' * 2 ^ (lam - Q') := by
              rw [← pow_add]; congr 1; omega
            rw [hp]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hc0 hc1 hexp) (by positivity)
  · -- Case 2: the window passes position `Q`
    have hlam : Q' < lam := by omega
    set k := lam - Q' with hk
    rw [hfactor hlam, norm_mul, norm_prod]
    have hA := norm_sum_fA_le Q' N' Q' α t
    set z := dnorm α with hz
    have hz1 : z ≤ 1 / 2 := abs_sub_round _
    have hz046 : 0.46 ≤ z := by
      have h := dnorm_add_le α (1 / 2 - α)
      rw [show α + (1 / 2 - α) = 1 / 2 by ring, dnorm_half,
        show (1 / 2 : ℝ) - α = -(α - 1 / 2) by ring, dnorm_neg] at h
      linarith
    set a : ℕ → ℝ := fun j => |Real.cos (Real.pi * (α + 2 ^ j * (-(2 ^ Q' * t))))| with ha
    rw [prod_congr rfl (fun j _ => hfac j), prod_mul_distrib, prod_const, card_range]
    have hcz : Real.cos (Real.pi * (z / 3)) ≤ (159 / 160) ^ 19 := by
      have hmono : Real.cos (Real.pi * (z / 3)) ≤ Real.cos (Real.pi * (0.46 / 3)) :=
        Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos])
          (by nlinarith [Real.pi_pos])
      linarith [cos_046, pow19]
    have hpair : ∀ j, a j ≤ (159 / 160) ^ 19 ∨ a (j + 1) ≤ (159 / 160) ^ 19 := by
      intro j
      have hp := good_of_pair (a := α) (x := α + 2 ^ j * (-(2 ^ Q' * t)))
        (y := α + 2 ^ (j + 1) * (-(2 ^ Q' * t))) (by rw [pow_succ]; ring)
      rcases hp with h | h
      · left
        exact (abs_cos_le_cos_of_dnorm (by positivity) (by rw [← hz] at h; linarith)).trans hcz
      · right
        exact (abs_cos_le_cos_of_dnorm (by positivity) (by rw [← hz] at h; linarith)).trans hcz
    have hprod := prod_pairs_le a (fun _ => abs_nonneg _) (fun _ => Real.abs_cos_le_one _)
      (by positivity) hpair k
    rw [← pow_mul] at hprod
    have hexp : lam / (3 * (R + 5)) - 2 ≤ 19 * (k / 2) := by
      have h57 : lam / (3 * (R + 5)) ≤ lam / 57 := Nat.div_le_div_left (by omega) (by norm_num)
      omega
    calc ‖∑ u ∈ range (2 ^ Q'), fA Q' N' α u * ee (-(u * t))‖ * (2 ^ k * ∏ j ∈ range k, a j)
        ≤ 2 ^ Q' * (2 ^ k * (159 / 160) ^ (19 * (k / 2))) :=
          mul_le_mul hA (mul_le_mul_of_nonneg_left hprod (by positivity))
            (mul_nonneg (by positivity) (prod_nonneg (fun _ _ => abs_nonneg _))) (by positivity)
      _ = 2 ^ lam * (159 / 160) ^ (19 * (k / 2)) := by
          rw [show lam = Q' + k by omega, pow_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hc0 hc1 hexp) (by positivity)

end DigitSums

#print axioms DigitSums.lemmaApp
