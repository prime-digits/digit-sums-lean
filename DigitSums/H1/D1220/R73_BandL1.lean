import DigitSums.Intake.Q11904.TinyRoughBridge

/-!
# Row 7.3(b): the band `ℓ¹` node `B7LowHeightSplit.Hyp_ModR_BandL1` (unconditional)

For every mod-`r` digit function `F` on `[0, P)`, `P = b^L`, and every `1 ≤ R`, the `ℓ¹` mass of
`F̂` on the frequencies of height `< 2R` is at most `C (log N) R^{2 log(r(5+log b))/log b}`.

Proof (digit combinatorics only, no arithmetic input):

* `‖F̂(h)‖ ≤ Π(h) := ∏_{m<L} ψ_{b,r}(r h / b^{m+1})` (delivery `norm_dft_modR_le`).
* A frequency of height `< 2R` has a witness `j < 2R`, `c ∈ ℤ`, `|j h - c P| < 2R`.
  Group the witnesses dyadically, `J ≤ j < 2J`.
* Fix `J`. Take `K` with `b^K ≥ 8 J²` (top block) and `m₀` with `b^{m₀} ≥ 2⌈4R/J⌉` (bottom block).
  Inside one top block `h / b^{L-K} = k`, all witnessed `h` share the same fraction `c/j`
  (two distinct fractions with denominators `< 2J` are `≥ 1/(4J²)` apart), hence lie in an
  interval of length `< 8R/J`; the bottom `m₀` factors summed over such an interval give
  `≤ M^{m₀}` (`M = r(5 + log b)`, delivery `modR_l1_prod_bound`, any real shift).
* The top `K-1` factors are evaluated at `h/b^{L-K} ∈ [k, k+1)`; replacing it by `k` costs an
  additive `4π / b^{i+1}` in the `i`-th factor (Lipschitz bound for `ψ`), and the resulting
  perturbed product sums over `k < b^K` to `≤ b ∏ (M + 4π b^{-i}) ≤ b e^{8π} M^{K-1}`
  (`gen_prod_bound`, a copy of the delivery's digit induction with general periodic weights).
* Hence the `J`-part is `≤ b e^{8π} M^{m₀+K-1} ≤ b e^{8π} (192 b)^λ R^{2λ}`, `λ = log M / log b`;
  if `m₀ + K > L` the full `ℓ¹` bound `M^L` gives the same. There are `O(log N)` values of `J`.

No `sorry`, no `axiom`, no `native_decide`.
-/

namespace R73Band

open Real Finset
open Intake.Q11904.B7LowHeightModR
open scoped Classical

set_option linter.unusedVariables false

/-! ### Lipschitz bounds -/

lemma norm_e_sub_le (x y : ℝ) : ‖e x - e y‖ ≤ 2 * π * |x - y| := by
  have h1 : e x = e y * e (x - y) := by rw [← e_add]; congr 1; ring
  rw [h1, show e y * e (x - y) - e y = e y * (e (x - y) - 1) by ring, norm_mul, norm_e, one_mul,
    norm_sub_rev, norm_one_sub_e]
  have := Real.abs_sin_le_abs (x := π * (x - y))
  rw [abs_mul, abs_of_pos Real.pi_pos] at this
  linarith

lemma phi_lip (q : ℕ) (x y : ℝ) : |phi q x - phi q y| ≤ 2 * π * q * |x - y| := by
  unfold phi
  refine le_trans (abs_norm_sub_norm_le _ _) ?_
  unfold Phi
  rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_inv, Complex.norm_natCast]
  rcases Nat.eq_zero_or_pos q with hq | hq
  · subst hq; simp
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hs : ‖∑ z ∈ range q, (e ((z : ℝ) * x) - e ((z : ℝ) * y))‖ ≤
      ∑ z ∈ range q, 2 * π * q * |x - y| := by
    refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun z hz => ?_)
    refine le_trans (norm_e_sub_le _ _) ?_
    have hz' : (z : ℝ) ≤ q := by exact_mod_cast (Finset.mem_range.mp hz).le
    rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg z)]
    have h0 : 0 ≤ |x - y| := abs_nonneg _
    have hpi := Real.pi_pos
    have : (z : ℝ) * |x - y| ≤ q * |x - y| := mul_le_mul_of_nonneg_right hz' h0
    nlinarith
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
  calc (q : ℝ)⁻¹ * ‖∑ z ∈ range q, (e ((z : ℝ) * x) - e ((z : ℝ) * y))‖
      ≤ (q : ℝ)⁻¹ * (q * (2 * π * q * |x - y|)) := mul_le_mul_of_nonneg_left hs (by positivity)
    _ = 2 * π * q * |x - y| := by field_simp

lemma psi_lip (b r : ℕ) (x y : ℝ) :
    |psiBR b r x - psiBR b r y| ≤ 2 * π * ((b / r + 1 : ℕ) : ℝ) * |x - y| := by
  unfold psiBR
  refine le_trans (abs_max_sub_max_le_max _ _ _ _) (max_le ?_ (phi_lip _ _ _))
  refine le_trans (phi_lip _ _ _) ?_
  have : ((b / r : ℕ) : ℝ) ≤ ((b / r + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ _
  have h0 : 0 ≤ |x - y| := abs_nonneg _
  have hpi := Real.pi_pos
  have := mul_le_mul_of_nonneg_right this h0
  nlinarith

/-- One top factor, evaluated inside the block `[k, k+1)` instead of at `k`. -/
lemma psi_block_le {b r : ℕ} (hr : 1 ≤ r) (hb : 2 * r < b) (i k : ℕ) {x : ℝ}
    (hx0 : (k : ℝ) ≤ x) (hx1 : x < k + 1) :
    psiBR b r ((r : ℝ) * x / (b : ℝ) ^ (i + 2)) ≤
      psiBR b r ((r : ℝ) * k / (b : ℝ) ^ (i + 2)) + 4 * π / (b : ℝ) ^ (i + 1) := by
  have hbpos : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hrpos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hbi : (0 : ℝ) < (b : ℝ) ^ (i + 2) := by positivity
  have hdiff : |(r : ℝ) * x / (b : ℝ) ^ (i + 2) - (r : ℝ) * k / (b : ℝ) ^ (i + 2)| ≤
      (r : ℝ) / (b : ℝ) ^ (i + 2) := by
    rw [← sub_div, ← mul_sub, abs_div, abs_of_pos hbi, abs_mul, abs_of_pos hrpos,
      abs_of_nonneg (by linarith)]
    apply div_le_div_of_nonneg_right _ hbi.le
    nlinarith
  have hq : ((b / r + 1 : ℕ) : ℝ) * r ≤ 2 * b := by
    have h1 : (b / r) * r ≤ b := Nat.div_mul_le_self b r
    have h2 : (b / r + 1) * r ≤ 2 * b := by nlinarith
    exact_mod_cast h2
  have hlip := psi_lip b r ((r : ℝ) * x / (b : ℝ) ^ (i + 2)) ((r : ℝ) * k / (b : ℝ) ^ (i + 2))
  have hkey : 2 * π * ((b / r + 1 : ℕ) : ℝ) * ((r : ℝ) / (b : ℝ) ^ (i + 2)) ≤
      4 * π / (b : ℝ) ^ (i + 1) := by
    rw [pow_succ, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    have hpi := Real.pi_pos
    have hbi1 : (0 : ℝ) < (b : ℝ) ^ (i + 1) := by positivity
    have : ((b / r + 1 : ℕ) : ℝ) * r * (b : ℝ) ^ (i + 1) ≤ 2 * b * (b : ℝ) ^ (i + 1) :=
      mul_le_mul_of_nonneg_right hq hbi1.le
    nlinarith
  have := le_trans hlip (le_trans (mul_le_mul_of_nonneg_left hdiff (by positivity)) hkey)
  have := (abs_le.mp this).2
  linarith

/-! ### The digit induction with general periodic weights -/

/-- Copy of the delivery's `modR_l1_prod_bound` induction, for any family of nonnegative
`1`-periodic weights with per-digit sums `≤ β m`. -/
theorem gen_prod_bound {b r : ℕ} (hb : 0 < b) (w : ℕ → ℝ → ℝ) (β : ℕ → ℝ)
    (hw0 : ∀ m x, 0 ≤ w m x) (hper : ∀ m x (k : ℤ), w m (x + k) = w m x)
    (hdig : ∀ m s, ∑ d ∈ range b, w m ((r : ℝ) * (s + d) / b) ≤ β m) :
    ∀ (L : ℕ) (t : ℝ), ∑ h ∈ range (b ^ L),
      ∏ m ∈ range L, w m ((r : ℝ) * (t + h) / ((b ^ (m + 1) : ℕ) : ℝ)) ≤ ∏ m ∈ range L, β m := by
  intro L
  induction L with
  | zero => intro t; simp
  | succ L ih =>
    intro t
    have hbLpos : 0 < b ^ L := pow_pos hb L
    have hsplit : ∑ h ∈ Finset.range (b ^ (L + 1)),
        ∏ m ∈ Finset.range (L + 1), w m ((r : ℝ) * (t + (h : ℝ)) / ((b ^ (m + 1) : ℕ) : ℝ)) =
        ∑ k ∈ Finset.range (b ^ L), ∑ d ∈ Finset.range b,
          ∏ m ∈ Finset.range (L + 1),
            w m ((r : ℝ) * (t + ((k + b ^ L * d : ℕ) : ℝ)) / ((b ^ (m + 1) : ℕ) : ℝ)) := by
      rw [pow_succ]
      symm
      rw [← Finset.sum_product']
      refine Finset.sum_bij (fun p _ => p.1 + b ^ L * p.2) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro ⟨k, d⟩ hp
        rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
        rw [Finset.mem_range]; dsimp only; nlinarith
      · intro ⟨k₁, d₁⟩ hp₁ ⟨k₂, d₂⟩ hp₂ heq
        rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp₁ hp₂
        dsimp only at heq
        have hmod : (k₁ + b ^ L * d₁) % b ^ L = (k₂ + b ^ L * d₂) % b ^ L := congrArg (· % b ^ L) heq
        rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
            Nat.mod_eq_of_lt hp₁.1, Nat.mod_eq_of_lt hp₂.1] at hmod
        subst hmod
        have hd : b ^ L * d₁ = b ^ L * d₂ := by omega
        exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left hbLpos hd)
      · intro h hh
        rw [Finset.mem_range] at hh
        refine ⟨(h % b ^ L, h / b ^ L), ?_, ?_⟩
        · rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
          exact ⟨Nat.mod_lt h hbLpos, (Nat.div_lt_iff_lt_mul hbLpos).mpr (by rw [mul_comm]; exact hh)⟩
        · exact Nat.mod_add_div h (b ^ L)
    rw [hsplit]
    have hfactor : ∀ k ∈ Finset.range (b ^ L),
        ∑ d ∈ Finset.range b,
          ∏ m ∈ Finset.range (L + 1),
            w m ((r : ℝ) * (t + ((k + b ^ L * d : ℕ) : ℝ)) / ((b ^ (m + 1) : ℕ) : ℝ)) =
        (∏ m ∈ Finset.range L, w m ((r : ℝ) * (t + (k : ℝ)) / ((b ^ (m + 1) : ℕ) : ℝ))) *
          ∑ d ∈ Finset.range b, w L ((r : ℝ) * ((t + (k : ℝ)) / ((b ^ L : ℕ) : ℝ) + (d : ℝ)) / (b : ℝ)) := by
      intro k _
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.prod_range_succ]
      have hfirst : ∏ m ∈ Finset.range L,
            w m ((r : ℝ) * (t + ((k + b ^ L * d : ℕ) : ℝ)) / ((b ^ (m + 1) : ℕ) : ℝ)) =
          ∏ m ∈ Finset.range L,
            w m ((r : ℝ) * (t + (k : ℝ)) / ((b ^ (m + 1) : ℕ) : ℝ)) := by
        refine Finset.prod_congr rfl fun m hm => ?_
        rw [Finset.mem_range] at hm
        have hpow_div : b ^ L = b ^ (m + 1) * b ^ (L - (m + 1)) := by
          rw [← pow_add]; congr 1; omega
        have hshift : (r : ℝ) * (t + ((k + b ^ L * d : ℕ) : ℝ)) / ((b ^ (m + 1) : ℕ) : ℝ) =
            (r : ℝ) * (t + (k : ℝ)) / ((b ^ (m + 1) : ℕ) : ℝ) +
              (((r * b ^ (L - (m + 1)) * d : ℕ) : ℤ) : ℝ) := by
          have hne : ((b ^ (m + 1) : ℕ) : ℝ) ≠ 0 := by positivity
          have hcast : ((b ^ L : ℕ) : ℝ) = ((b ^ (m + 1) : ℕ) : ℝ) * ((b ^ (L - (m + 1)) : ℕ) : ℝ) := by
            exact_mod_cast hpow_div
          rw [Nat.cast_add, Nat.cast_mul, hcast]
          push_cast
          field_simp [hne]; ring
        rw [hshift, hper]
      have hlast : (r : ℝ) * (t + ((k + b ^ L * d : ℕ) : ℝ)) / ((b ^ (L + 1) : ℕ) : ℝ) =
          (r : ℝ) * ((t + (k : ℝ)) / ((b ^ L : ℕ) : ℝ) + (d : ℝ)) / (b : ℝ) := by
        have hbLne : ((b ^ L : ℕ) : ℝ) ≠ 0 := by positivity
        have hbne : (b : ℝ) ≠ 0 := by positivity
        have hpow : ((b ^ (L + 1) : ℕ) : ℝ) = ((b ^ L : ℕ) : ℝ) * (b : ℝ) := by
          rw [pow_succ, Nat.cast_mul]
        rw [hpow]; push_cast; field_simp [hbLne, hbne]; ring
      rw [hfirst, hlast]
    rw [Finset.sum_congr rfl hfactor]
    have hβL : 0 ≤ β L :=
      le_trans (Finset.sum_nonneg fun d _ => hw0 L _) (hdig L 0)
    calc ∑ k ∈ Finset.range (b ^ L),
          (∏ m ∈ Finset.range L, w m ((r : ℝ) * (t + (k : ℝ)) / ((b ^ (m + 1) : ℕ) : ℝ))) *
            ∑ d ∈ Finset.range b, w L ((r : ℝ) * ((t + (k : ℝ)) / ((b ^ L : ℕ) : ℝ) + (d : ℝ)) / (b : ℝ))
        ≤ ∑ k ∈ Finset.range (b ^ L),
          (∏ m ∈ Finset.range L, w m ((r : ℝ) * (t + (k : ℝ)) / ((b ^ (m + 1) : ℕ) : ℝ))) * β L := by
          refine Finset.sum_le_sum fun k _ => ?_
          exact mul_le_mul_of_nonneg_left (hdig L _)
            (Finset.prod_nonneg fun m _ => hw0 _ _)
      _ = (∑ k ∈ Finset.range (b ^ L),
            ∏ m ∈ Finset.range L, w m ((r : ℝ) * (t + (k : ℝ)) / ((b ^ (m + 1) : ℕ) : ℝ))) * β L := by
          rw [← Finset.sum_mul]
      _ ≤ (∏ m ∈ range L, β m) * β L := mul_le_mul_of_nonneg_right (ih t) hβL
      _ = ∏ m ∈ range (L + 1), β m := by rw [Finset.prod_range_succ]

/-! ### Definitions -/

/-- The product majorant `Π(h) = ∏_{m<L} ψ_{b,r}(r h / b^{m+1})` of `‖F̂(h)‖`. -/
noncomputable def PiB (b r L h : ℕ) : ℝ :=
  ∏ m ∈ range L, psiBR b r ((r : ℝ) * (h : ℝ) / ((b ^ (m + 1) : ℕ) : ℝ))

/-- The bottom `m₀` factors. -/
noncomputable def BotB (b r m₀ h : ℕ) : ℝ :=
  ∏ m ∈ range m₀, psiBR b r ((r : ℝ) * (h : ℝ) / ((b ^ (m + 1) : ℕ) : ℝ))

/-- The perturbed top product at block index `k`. -/
noncomputable def TopE (b r T k : ℕ) : ℝ :=
  ∏ i ∈ range T, (psiBR b r ((r : ℝ) * (k : ℝ) / (b : ℝ) ^ (i + 2)) + 4 * π / (b : ℝ) ^ (i + 1))

/-- Frequencies `h < P` with a witness `J ≤ j < 2J`, `c ∈ ℤ`, `|j h - c P| < 2R`. -/
noncomputable def SJ (P : ℕ) (R : ℝ) (J : ℕ) : Finset ℕ :=
  (range P).filter (fun h => ∃ j : ℕ, J ≤ j ∧ j < 2 * J ∧ ∃ c : ℤ, |(j : ℝ) * h - c * P| < 2 * R)

lemma PiB_nonneg (b r L h : ℕ) : 0 ≤ PiB b r L h :=
  Finset.prod_nonneg fun _ _ => psiBR_nonneg _ _ _

lemma BotB_nonneg (b r m h : ℕ) : 0 ≤ BotB b r m h :=
  Finset.prod_nonneg fun _ _ => psiBR_nonneg _ _ _

lemma TopE_nonneg (b r T k : ℕ) : 0 ≤ TopE b r T k :=
  Finset.prod_nonneg fun _ _ => add_nonneg (psiBR_nonneg _ _ _) (by positivity)

/-! ### Separation inside one top block -/

lemma abs_sub_lt_of_div_eq {h h₀ U : ℕ} (hU : 0 < U) (he : h / U = h₀ / U) :
    |(h : ℝ) - h₀| < U := by
  have e1 := Nat.div_add_mod h U
  have e2 := Nat.div_add_mod h₀ U
  have m1 := Nat.mod_lt h hU
  have m2 := Nat.mod_lt h₀ hU
  rw [he] at e1
  have c1 : (h : ℝ) = (U : ℝ) * ((h₀ / U : ℕ) : ℝ) + ((h % U : ℕ) : ℝ) := by exact_mod_cast e1.symm
  have c2 : (h₀ : ℝ) = (U : ℝ) * ((h₀ / U : ℕ) : ℝ) + ((h₀ % U : ℕ) : ℝ) := by exact_mod_cast e2.symm
  have d1 : ((h % U : ℕ) : ℝ) < U := by exact_mod_cast m1
  have d2 : ((h₀ % U : ℕ) : ℝ) < U := by exact_mod_cast m2
  have z1 : (0 : ℝ) ≤ ((h % U : ℕ) : ℝ) := Nat.cast_nonneg _
  have z2 : (0 : ℝ) ≤ ((h₀ % U : ℕ) : ℝ) := Nat.cast_nonneg _
  rw [abs_sub_lt_iff]; constructor <;> linarith

/-- Two witnessed frequencies of the same `J`-class in the same top block are `< 4R/J` apart. -/
lemma sep {P U J : ℕ} {R : ℝ} (hJ : 1 ≤ J) (hUpos : 0 < U)
    (hP : 4 * (J : ℝ) ^ 2 * U + 8 * J * R ≤ P)
    {h h₀ : ℕ} (hh : h ∈ SJ P R J) (hh₀ : h₀ ∈ SJ P R J) (hU : h / U = h₀ / U) :
    |(h : ℝ) - h₀| * J < 4 * R := by
  obtain ⟨_, j, hj1, hj2, c, hc⟩ := Finset.mem_filter.mp hh
  obtain ⟨_, j₀, hj₀1, hj₀2, c₀, hc₀⟩ := Finset.mem_filter.mp hh₀
  have hdist := abs_sub_lt_of_div_eq hUpos hU
  have hJr : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have hjJ : (J : ℝ) ≤ j := by exact_mod_cast hj1
  have hj₀J : (J : ℝ) ≤ j₀ := by exact_mod_cast hj₀1
  have hj2J : (j : ℝ) ≤ 2 * J := by exact_mod_cast hj2.le
  have hj₀2J : (j₀ : ℝ) ≤ 2 * J := by exact_mod_cast hj₀2.le
  have hjpos : (0 : ℝ) < j := by linarith
  have hj₀pos : (0 : ℝ) < j₀ := by linarith
  set e : ℝ := (j : ℝ) * h - c * P with he
  set e₀ : ℝ := (j₀ : ℝ) * h₀ - c₀ * P with he₀
  have hR : 0 < R := by have := abs_nonneg e; linarith
  set D : ℤ := c * j₀ - c₀ * j with hD
  have hid : (D : ℝ) * P = (j : ℝ) * j₀ * ((h : ℝ) - h₀) - e * j₀ + e₀ * j := by
    rw [hD, he, he₀]; push_cast; ring
  have hX0 : 0 ≤ |(h : ℝ) - h₀| := abs_nonneg _
  have hU0 : (0 : ℝ) ≤ U := Nat.cast_nonneg U
  have hPpos : (0 : ℝ) < P := by
    have : 0 < 8 * (J : ℝ) * R := by positivity
    nlinarith
  -- `D = 0`
  have hD0 : D = 0 := by
    have h1 : |(D : ℝ) * P| ≤ (j : ℝ) * j₀ * |(h : ℝ) - h₀| + |e| * j₀ + |e₀| * j := by
      rw [hid]
      calc |(j : ℝ) * j₀ * ((h : ℝ) - h₀) - e * j₀ + e₀ * j|
          ≤ |(j : ℝ) * j₀ * ((h : ℝ) - h₀)| + |e * j₀| + |e₀ * j| := by
            have := abs_add_le ((j : ℝ) * j₀ * ((h : ℝ) - h₀) - e * j₀) (e₀ * j)
            have := abs_sub ((j : ℝ) * j₀ * ((h : ℝ) - h₀)) (e * j₀)
            linarith
        _ = (j : ℝ) * j₀ * |(h : ℝ) - h₀| + |e| * j₀ + |e₀| * j := by
            rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos hjpos, abs_of_pos hj₀pos]
    have h2 : (j : ℝ) * j₀ * |(h : ℝ) - h₀| ≤ 4 * (J : ℝ) ^ 2 * U := by
      have hjj : (j : ℝ) * j₀ ≤ 4 * (J : ℝ) ^ 2 := by nlinarith
      calc (j : ℝ) * j₀ * |(h : ℝ) - h₀| ≤ 4 * (J : ℝ) ^ 2 * |(h : ℝ) - h₀| :=
            mul_le_mul_of_nonneg_right hjj hX0
        _ ≤ 4 * (J : ℝ) ^ 2 * U := mul_le_mul_of_nonneg_left hdist.le (by positivity)
    have h3 : |e| * j₀ < 2 * R * (2 * J) := by
      calc |e| * j₀ < 2 * R * j₀ := mul_lt_mul_of_pos_right hc hj₀pos
        _ ≤ 2 * R * (2 * J) := mul_le_mul_of_nonneg_left hj₀2J (by positivity)
    have h4 : |e₀| * j ≤ 2 * R * (2 * J) := by
      calc |e₀| * j ≤ 2 * R * j := mul_le_mul_of_nonneg_right hc₀.le hjpos.le
        _ ≤ 2 * R * (2 * J) := mul_le_mul_of_nonneg_left hj2J (by positivity)
    have h5 : |(D : ℝ)| * P < 1 * P := by
      rw [← abs_of_pos hPpos, ← abs_mul, abs_of_pos hPpos]; nlinarith
    have h6 : |(D : ℝ)| < 1 := lt_of_mul_lt_mul_right h5 hPpos.le
    have h7 : |D| < 1 := by exact_mod_cast h6
    exact Int.abs_lt_one_iff.mp h7
  have hid2 : (j : ℝ) * j₀ * ((h : ℝ) - h₀) = e * j₀ - e₀ * j := by
    have : (D : ℝ) = 0 := by exact_mod_cast hD0
    rw [this, zero_mul] at hid; linarith
  have hX : |(h : ℝ) - h₀| * ((j : ℝ) * j₀) < 2 * R * j₀ + 2 * R * j := by
    have : |(j : ℝ) * j₀ * ((h : ℝ) - h₀)| ≤ |e| * j₀ + |e₀| * j := by
      rw [hid2]
      calc |e * j₀ - e₀ * j| ≤ |e * j₀| + |e₀ * j| := abs_sub _ _
        _ = |e| * j₀ + |e₀| * j := by
            rw [abs_mul, abs_mul, abs_of_pos hjpos, abs_of_pos hj₀pos]
    rw [abs_mul, abs_of_pos (mul_pos hjpos hj₀pos), mul_comm] at this
    have a1 : |e| * j₀ < 2 * R * j₀ := mul_lt_mul_of_pos_right hc hj₀pos
    have a2 : |e₀| * j < 2 * R * j := mul_lt_mul_of_pos_right hc₀ hjpos
    linarith
  by_contra hcon
  have hcon : 4 * R ≤ |(h : ℝ) - h₀| * J := not_lt.mp hcon
  have hjj0 : 0 < (j : ℝ) * j₀ := mul_pos hjpos hj₀pos
  have k1 : 4 * R * ((j : ℝ) * j₀) ≤ |(h : ℝ) - h₀| * J * ((j : ℝ) * j₀) :=
    mul_le_mul_of_nonneg_right hcon hjj0.le
  have k2 : |(h : ℝ) - h₀| * ((j : ℝ) * j₀) * J < (2 * R * j₀ + 2 * R * j) * J :=
    mul_lt_mul_of_pos_right hX (by linarith)
  have k3 : (2 * R * j₀ + 2 * R * j) * J ≤ 4 * R * ((j : ℝ) * j₀) := by
    have : (j₀ : ℝ) * J ≤ j₀ * j := mul_le_mul_of_nonneg_left hjJ hj₀pos.le
    have : (j : ℝ) * J ≤ j * j₀ := mul_le_mul_of_nonneg_left hj₀J hjpos.le
    nlinarith
  nlinarith

/-! ### Bottom digits over a short interval -/

lemma bot_sum {b r : ℕ} (hr : 2 ≤ r) (hb : 2 * r < b) {m₀ J : ℕ} {R : ℝ} (hJ : 1 ≤ J) (hR : 0 < R)
    (hm₀ : 2 * Nat.ceil (4 * R / J) ≤ b ^ m₀) (S : Finset ℕ) (h₀ : ℕ)
    (hS : ∀ h ∈ S, |(h : ℝ) - h₀| * J < 4 * R) :
    ∑ h ∈ S, BotB b r m₀ h ≤ ((r : ℝ) * (5 + Real.log b)) ^ m₀ := by
  set W := Nat.ceil (4 * R / J) with hW
  have hJr : (0 : ℝ) < J := by exact_mod_cast hJ
  have hWge : 4 * R / J ≤ (W : ℝ) := Nat.le_ceil _
  have hlt : ∀ h ∈ S, |(h : ℝ) - h₀| < W := by
    intro h hh
    have := hS h hh
    have : |(h : ℝ) - h₀| < 4 * R / J := by rw [lt_div_iff₀ hJr]; linarith
    linarith
  have hlo : ∀ h ∈ S, h₀ ≤ h + W := by
    intro h hh
    have := (abs_lt.mp (hlt h hh)).1
    have : (h₀ : ℝ) < h + W := by linarith
    exact_mod_cast this.le
  have hhi : ∀ h ∈ S, h + W - h₀ < b ^ m₀ := by
    intro h hh
    have := (abs_lt.mp (hlt h hh)).2
    have : (h : ℝ) < h₀ + W := by linarith
    have : h < h₀ + W := by exact_mod_cast this
    have := hlo h hh
    omega
  set t : ℝ := (h₀ : ℝ) - W with ht
  set G : ℕ → ℝ := fun i =>
    ∏ m ∈ range m₀, psiBR b r ((r : ℝ) * (t + (i : ℝ)) / ((b ^ (m + 1) : ℕ) : ℝ)) with hG
  have hinj : Set.InjOn (fun h => h + W - h₀) (S : Set ℕ) := by
    intro x hx y hy hxy
    have := hlo x hx; have := hlo y hy
    simp only at hxy; omega
  have hrew : ∑ h ∈ S, BotB b r m₀ h = ∑ i ∈ S.image (fun h => h + W - h₀), G i := by
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun h hh => ?_
    simp only [hG, BotB]
    refine Finset.prod_congr rfl fun m _ => ?_
    congr 2
    rw [ht, Nat.cast_sub (hlo h hh)]; push_cast; ring
  rw [hrew]
  calc ∑ i ∈ S.image (fun h => h + W - h₀), G i ≤ ∑ i ∈ range (b ^ m₀), G i := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun i _ _ =>
          Finset.prod_nonneg fun _ _ => psiBR_nonneg _ _ _
        intro i hi
        obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hi
        exact Finset.mem_range.mpr (hhi h hh)
    _ ≤ _ := modR_l1_prod_bound hr hb m₀ t

/-! ### Splitting `Π(h)` into bottom digits and (perturbed) top digits -/

lemma pi_le_split {b r : ℕ} (hr : 2 ≤ r) (hb : 2 * r < b) {L m₀ T : ℕ} (hL : m₀ + T + 1 ≤ L)
    (h : ℕ) : PiB b r L h ≤ BotB b r m₀ h * TopE b r T (h / b ^ (L - T - 1)) := by
  set U := b ^ (L - T - 1) with hUdef
  have hb0 : 0 < b := by omega
  have hUpos : 0 < U := pow_pos hb0 _
  set f : ℕ → ℝ := fun m => psiBR b r ((r : ℝ) * (h : ℝ) / ((b ^ (m + 1) : ℕ) : ℝ)) with hf
  have hf0 : ∀ m, 0 ≤ f m := fun m => psiBR_nonneg _ _ _
  have hf1 : ∀ m, f m ≤ 1 := fun m => psiBR_le_one (by omega) (by omega) _
  set A := range m₀
  set B := (range T).image (fun i => L - T + i)
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro m hmA hmB
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hmB
    have := Finset.mem_range.mp hmA
    omega
  have hsub : A ∪ B ⊆ range L := by
    intro m hm
    rcases Finset.mem_union.mp hm with hm | hm
    · exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hm; omega)
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hm
      exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega)
  have step1 : PiB b r L h ≤ ∏ m ∈ A ∪ B, f m := by
    have hs := Finset.prod_sdiff hsub (f := f)
    have hle : ∏ m ∈ range L \ (A ∪ B), f m ≤ 1 :=
      Finset.prod_le_one₀ (fun m _ => hf0 m) (fun m _ => hf1 m)
    have hnn : 0 ≤ ∏ m ∈ A ∪ B, f m := Finset.prod_nonneg fun m _ => hf0 m
    show ∏ m ∈ range L, f m ≤ _
    rw [← hs]
    nlinarith
  rw [Finset.prod_union hdisj] at step1
  have hinj : Set.InjOn (fun i => L - T + i) ((range T : Finset ℕ) : Set ℕ) := by
    intro x _ y _ hxy; simp only at hxy; omega
  have hB : ∏ m ∈ B, f m = ∏ i ∈ range T, f (L - T + i) := Finset.prod_image hinj
  -- the top factors
  set k := h / U
  have hUr : (0 : ℝ) < U := by exact_mod_cast hUpos
  set x : ℝ := (h : ℝ) / U with hx
  have hx0 : (k : ℝ) ≤ x := by rw [hx]; exact Nat.cast_div_le
  have hx1 : x < k + 1 := by
    rw [hx, div_lt_iff₀ hUr]
    have : h < (k + 1) * U := by
      show h < (h / U + 1) * U
      rw [add_mul, one_mul]; exact Nat.lt_div_mul_add hUpos
    exact_mod_cast this
  have htop : ∏ i ∈ range T, f (L - T + i) ≤ TopE b r T k := by
    unfold TopE
    refine Finset.prod_le_prod₀ (fun i _ => hf0 _) fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    have harg : (r : ℝ) * (h : ℝ) / ((b ^ (L - T + i + 1) : ℕ) : ℝ) = (r : ℝ) * x / (b : ℝ) ^ (i + 2) := by
      have hpow : b ^ (L - T + i + 1) = U * b ^ (i + 2) := by
        rw [hUdef, ← pow_add]; congr 1; omega
      rw [hpow, hx]; push_cast
      field_simp
    show psiBR b r ((r : ℝ) * (h : ℝ) / ((b ^ (L - T + i + 1) : ℕ) : ℝ)) ≤ _
    rw [harg]
    exact psi_block_le (by omega) hb i k hx0 hx1
  calc PiB b r L h ≤ (∏ m ∈ A, f m) * ∏ m ∈ B, f m := step1
    _ ≤ BotB b r m₀ h * TopE b r T k := by
        rw [hB]
        exact mul_le_mul_of_nonneg_left htop (Finset.prod_nonneg fun m _ => hf0 m)

/-! ### Summing the perturbed top product -/

/-- Weights for the top-block induction: the lowest digit is dropped (weight `1`). -/
noncomputable def wTop (b r : ℕ) : ℕ → ℝ → ℝ
  | 0, _ => 1
  | i + 1, x => psiBR b r x + 4 * π / (b : ℝ) ^ (i + 1)

/-- Per-digit bounds for `wTop`. -/
noncomputable def βTop (b r : ℕ) : ℕ → ℝ
  | 0 => (b : ℝ)
  | i + 1 => (r : ℝ) * (5 + Real.log b) + 4 * π / (b : ℝ) ^ i

lemma TopE_sum_le {b r : ℕ} (hr : 2 ≤ r) (hb : 2 * r < b) (T : ℕ) :
    ∑ k ∈ range (b ^ (T + 1)), TopE b r T k ≤
      (∏ i ∈ range T, ((r : ℝ) * (5 + Real.log b) + 4 * π / (b : ℝ) ^ i)) * b := by
  have hb0 : 0 < b := by omega
  have hbr : (0 : ℝ) < b := by exact_mod_cast hb0
  have hw0 : ∀ m x, 0 ≤ wTop b r m x := by
    intro m x; cases m with
    | zero => show (0 : ℝ) ≤ 1; norm_num
    | succ i => exact add_nonneg (psiBR_nonneg _ _ _) (by positivity)
  have hper : ∀ m x (k : ℤ), wTop b r m (x + k) = wTop b r m x := by
    intro m x k; cases m with
    | zero => rfl
    | succ i => show psiBR b r (x + k) + _ = psiBR b r x + _; rw [psiBR_add_int]
  have hdig : ∀ m s, ∑ d ∈ range b, wTop b r m ((r : ℝ) * (s + d) / b) ≤ βTop b r m := by
    intro m s; cases m with
    | zero =>
      show ∑ d ∈ range b, (1 : ℝ) ≤ (b : ℝ)
      simp
    | succ i =>
      show ∑ d ∈ range b, (psiBR b r ((r : ℝ) * (s + d) / b) + 4 * π / (b : ℝ) ^ (i + 1)) ≤
        (r : ℝ) * (5 + Real.log b) + 4 * π / (b : ℝ) ^ i
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have h1 := psiBR_one_digit_l1 hr hb s
      have h2 : (b : ℝ) * (4 * π / (b : ℝ) ^ (i + 1)) = 4 * π / (b : ℝ) ^ i := by
        rw [pow_succ]; field_simp
      linarith
  have key := gen_prod_bound hb0 (wTop b r) (βTop b r) hw0 hper hdig (T + 1) 0
  have hl : ∀ k : ℕ, ∏ m ∈ range (T + 1),
      wTop b r m ((r : ℝ) * (0 + (k : ℝ)) / ((b ^ (m + 1) : ℕ) : ℝ)) = TopE b r T k := by
    intro k
    rw [Finset.prod_range_succ']
    show (∏ i ∈ range T, (psiBR b r ((r : ℝ) * (0 + (k : ℝ)) / ((b ^ (i + 1 + 1) : ℕ) : ℝ)) +
      4 * π / (b : ℝ) ^ (i + 1))) * 1 = TopE b r T k
    rw [mul_one]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [zero_add]; push_cast; rfl
  have hr' : ∏ m ∈ range (T + 1), βTop b r m =
      (∏ i ∈ range T, ((r : ℝ) * (5 + Real.log b) + 4 * π / (b : ℝ) ^ i)) * b := by
    rw [Finset.prod_range_succ']; rfl
  rw [Finset.sum_congr rfl (fun k _ => hl k), hr'] at key
  exact key

lemma prod_pert_le {M : ℝ} (hM : 1 ≤ M) {b : ℕ} (hb : 2 ≤ b) (T : ℕ) :
    ∏ i ∈ range T, (M + 4 * π / (b : ℝ) ^ i) ≤ M ^ T * Real.exp (8 * π) := by
  have hbr : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hbpos : (0 : ℝ) < b := by linarith
  have h1 : ∀ i ∈ range T, M + 4 * π / (b : ℝ) ^ i ≤ M * Real.exp (4 * π * (1 / (b : ℝ)) ^ i) := by
    intro i _
    have hc : 0 ≤ 4 * π * (1 / (b : ℝ)) ^ i := by positivity
    have he := Real.add_one_le_exp (4 * π * (1 / (b : ℝ)) ^ i)
    have heq : 4 * π / (b : ℝ) ^ i = 4 * π * (1 / (b : ℝ)) ^ i := by
      rw [one_div_pow]; ring
    rw [heq]
    nlinarith
  calc ∏ i ∈ range T, (M + 4 * π / (b : ℝ) ^ i)
      ≤ ∏ i ∈ range T, M * Real.exp (4 * π * (1 / (b : ℝ)) ^ i) :=
        Finset.prod_le_prod₀ (fun i _ => by positivity) h1
    _ = M ^ T * Real.exp (∑ i ∈ range T, 4 * π * (1 / (b : ℝ)) ^ i) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, Real.exp_sum]
    _ ≤ M ^ T * Real.exp (8 * π) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        apply Real.exp_le_exp.mpr
        rw [← Finset.mul_sum]
        have hq0 : (0 : ℝ) ≤ 1 / (b : ℝ) := by positivity
        have hq1 : 1 / (b : ℝ) < 1 := by rw [div_lt_one hbpos]; linarith
        have hg := geom_sum_Ico_le_of_lt_one (m := 0) (n := T) hq0 hq1
        rw [← Finset.range_eq_Ico, pow_zero] at hg
        have h2 : 1 / (1 - 1 / (b : ℝ)) ≤ 2 := by
          rw [div_le_iff₀ (by linarith)]
          have : 1 / (b : ℝ) ≤ 1 / 2 := by
            rw [div_le_div_iff₀ hbpos (by norm_num)]; linarith
          linarith
        have := Real.pi_pos
        nlinarith

/-! ### One dyadic class `J` -/

lemma M_ge_one {b r : ℕ} (hr : 2 ≤ r) (hb : 2 * r < b) : 1 ≤ (r : ℝ) * (5 + Real.log b) := by
  have : (0 : ℝ) ≤ Real.log b := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ b))
  have : (2 : ℝ) ≤ r := by exact_mod_cast hr
  nlinarith

lemma full_l1 {b r : ℕ} (hr : 2 ≤ r) (hb : 2 * r < b) (L : ℕ) :
    ∑ h ∈ range (b ^ L), PiB b r L h ≤ ((r : ℝ) * (5 + Real.log b)) ^ L := by
  have := modR_l1_prod_bound hr hb L 0
  simp only [zero_add] at this
  exact this

/-- **The `J`-class bound.** -/
theorem perJ {b r : ℕ} (hr : 2 ≤ r) (hb : 2 * r < b) (L J : ℕ) {R : ℝ} (hR : 1 ≤ R) (hJ : 1 ≤ J) :
    ∃ n : ℕ, (b : ℝ) ^ n ≤ 16 * b * (4 * R * J + (J : ℝ) ^ 2) ∧
      ∑ h ∈ SJ (b ^ L) R J, PiB b r L h ≤
        b * Real.exp (8 * π) * ((r : ℝ) * (5 + Real.log b)) ^ n := by
  set M : ℝ := (r : ℝ) * (5 + Real.log b) with hMdef
  have hM1 : 1 ≤ M := M_ge_one hr hb
  have hb1 : 1 < b := by omega
  have hb0 : 0 < b := by omega
  have hbr : (1 : ℝ) ≤ b := by exact_mod_cast hb1.le
  have hJr : (0 : ℝ) < J := by exact_mod_cast hJ
  have hJr1 : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have hR0 : 0 < R := by linarith
  -- bottom block
  set W := Nat.ceil (4 * R / J) with hW
  have hWpos : 0 < W := Nat.ceil_pos.mpr (by positivity)
  set m₀ := Nat.clog b (2 * W) with hm₀def
  have hm₀ : 2 * W ≤ b ^ m₀ := Nat.le_pow_clog hb1 _
  have hm₀pos : 0 < m₀ := Nat.clog_pos hb1 (by omega)
  have hm₀up : b ^ m₀ ≤ b * (2 * W) := by
    have h1 := Nat.pow_pred_clog_lt_self b (x := 2 * W) (by omega)
    rw [← hm₀def] at h1
    have h2 : b ^ m₀ = b * b ^ m₀.pred := by
      rw [← pow_succ', Nat.pred_eq_sub_one, Nat.sub_add_cancel hm₀pos]
    rw [h2]; exact Nat.mul_le_mul_left _ h1.le
  -- top block
  set K := Nat.clog b (8 * J ^ 2) with hKdef
  have hKpos : 0 < K := Nat.clog_pos hb1 (by nlinarith)
  set T := K - 1 with hTdef
  have hKT : K = T + 1 := by omega
  have hKlow : 8 * J ^ 2 ≤ b ^ (T + 1) := by rw [← hKT]; exact Nat.le_pow_clog hb1 _
  have hTup : b ^ T ≤ 8 * J ^ 2 := by
    have := Nat.pow_pred_clog_lt_self b (x := 8 * J ^ 2) (by nlinarith)
    have hp : K.pred = T := by omega
    rw [← hKdef, hp] at this; exact this.le
  refine ⟨m₀ + T, ?_, ?_⟩
  · -- size of the exponent
    have hn : b ^ (m₀ + T) ≤ b * (2 * W) * (8 * J ^ 2) := by
      rw [pow_add]; exact Nat.mul_le_mul hm₀up hTup
    have hnr : (b : ℝ) ^ (m₀ + T) ≤ (b : ℝ) * (2 * W) * (8 * (J : ℝ) ^ 2) := by exact_mod_cast hn
    have hWr : (W : ℝ) ≤ 4 * R / J + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have : (b : ℝ) * (2 * W) * (8 * (J : ℝ) ^ 2) ≤ (b : ℝ) * (2 * (4 * R / J + 1)) * (8 * (J : ℝ) ^ 2) := by
      gcongr
    have heq : (b : ℝ) * (2 * (4 * R / J + 1)) * (8 * (J : ℝ) ^ 2) = 16 * b * (4 * R * J + (J : ℝ) ^ 2) := by
      field_simp; ring
    linarith
  · by_cases hcase : m₀ + T + 1 ≤ L
    · -- main case
      set U := b ^ (L - T - 1) with hUdef
      have hUpos : 0 < U := pow_pos hb0 _
      have hPU : b ^ L = U * b ^ (T + 1) := by
        rw [hUdef, ← pow_add]; congr 1; omega
      have hUge : b ^ m₀ ≤ U := Nat.pow_le_pow_right hb0 (by omega)
      have hPcond : 4 * (J : ℝ) ^ 2 * U + 8 * J * R ≤ ((b ^ L : ℕ) : ℝ) := by
        have h1 : ((b ^ L : ℕ) : ℝ) = (U : ℝ) * ((b ^ (T + 1) : ℕ) : ℝ) := by
          rw [hPU]; push_cast; ring
        have h2 : (8 * (J : ℝ) ^ 2) ≤ ((b ^ (T + 1) : ℕ) : ℝ) := by exact_mod_cast hKlow
        have h3 : (2 * (W : ℝ)) ≤ U := by exact_mod_cast le_trans hm₀ hUge
        have h4 : 4 * R / J ≤ (W : ℝ) := Nat.le_ceil _
        have h5 : 8 * R ≤ 2 * (W : ℝ) * J := by
          rw [div_le_iff₀ hJr] at h4; linarith
        have hU0 : (0 : ℝ) ≤ U := Nat.cast_nonneg _
        rw [h1]
        have h6 : (U : ℝ) * (8 * (J : ℝ) ^ 2) ≤ (U : ℝ) * ((b ^ (T + 1) : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left h2 hU0
        have h7 : 8 * (J : ℝ) * R ≤ 4 * (J : ℝ) ^ 2 * U := by
          have : 8 * R * J ≤ 2 * (W : ℝ) * J * J := by nlinarith
          nlinarith
        nlinarith
      have hmaps : ∀ h ∈ SJ (b ^ L) R J, (fun h => h / U) h ∈ range (b ^ (T + 1)) := by
        intro h hh
        have := Finset.mem_range.mp (Finset.mem_filter.mp hh).1
        rw [Finset.mem_range, Nat.div_lt_iff_lt_mul hUpos]
        rw [hPU] at this; linarith
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      have hfib : ∀ k ∈ range (b ^ (T + 1)),
          ∑ h ∈ SJ (b ^ L) R J with h / U = k, PiB b r L h ≤ TopE b r T k * M ^ m₀ := by
        intro k _
        calc ∑ h ∈ SJ (b ^ L) R J with h / U = k, PiB b r L h
            ≤ ∑ h ∈ SJ (b ^ L) R J with h / U = k, BotB b r m₀ h * TopE b r T k := by
              refine Finset.sum_le_sum fun h hh => ?_
              have hk : h / U = k := (Finset.mem_filter.mp hh).2
              have := pi_le_split hr hb hcase h
              rw [← hUdef, hk] at this
              exact this
          _ = TopE b r T k * ∑ h ∈ SJ (b ^ L) R J with h / U = k, BotB b r m₀ h := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun h _ => mul_comm _ _
          _ ≤ TopE b r T k * M ^ m₀ := by
              refine mul_le_mul_of_nonneg_left ?_ (TopE_nonneg _ _ _ _)
              rcases Finset.eq_empty_or_nonempty (SJ (b ^ L) R J |>.filter (fun h => h / U = k))
                with hemp | ⟨h₀, hh₀⟩
              · rw [hemp, Finset.sum_empty]; positivity
              · refine bot_sum hr hb hJ hR0 hm₀ _ h₀ fun h hh => ?_
                have a := Finset.mem_filter.mp hh
                have a₀ := Finset.mem_filter.mp hh₀
                exact sep hJ hUpos hPcond a.1 a₀.1 (a.2.trans a₀.2.symm)
      calc ∑ k ∈ range (b ^ (T + 1)), ∑ h ∈ SJ (b ^ L) R J with h / U = k, PiB b r L h
          ≤ ∑ k ∈ range (b ^ (T + 1)), TopE b r T k * M ^ m₀ := Finset.sum_le_sum hfib
        _ = (∑ k ∈ range (b ^ (T + 1)), TopE b r T k) * M ^ m₀ := by rw [Finset.sum_mul]
        _ ≤ ((∏ i ∈ range T, (M + 4 * π / (b : ℝ) ^ i)) * b) * M ^ m₀ :=
            mul_le_mul_of_nonneg_right (TopE_sum_le hr hb T) (by positivity)
        _ ≤ ((M ^ T * Real.exp (8 * π)) * b) * M ^ m₀ := by
            gcongr
            exact prod_pert_le hM1 (by omega) T
        _ = b * Real.exp (8 * π) * M ^ (m₀ + T) := by rw [pow_add]; ring
    · -- fallback: the full `ℓ¹` bound
      have hLle : L ≤ m₀ + T := by omega
      have hsub : SJ (b ^ L) R J ⊆ range (b ^ L) := Finset.filter_subset _ _
      have h1 : ∑ h ∈ SJ (b ^ L) R J, PiB b r L h ≤ ∑ h ∈ range (b ^ L), PiB b r L h :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun h _ _ => PiB_nonneg _ _ _ _
      have h2 := full_l1 hr hb L
      have h3 : M ^ L ≤ M ^ (m₀ + T) := pow_le_pow_right₀ hM1 hLle
      have h4 : 1 ≤ (b : ℝ) * Real.exp (8 * π) := by
        have : 1 ≤ Real.exp (8 * π) := Real.one_le_exp (by positivity)
        nlinarith
      have h5 : 0 ≤ M ^ (m₀ + T) := by positivity
      calc _ ≤ M ^ L := h1.trans h2
        _ ≤ M ^ (m₀ + T) := h3
        _ ≤ b * Real.exp (8 * π) * M ^ (m₀ + T) := by nlinarith

/-! ### From `M^n` to `R^{2λ}` -/

lemma pow_le_rpow_of_pow_le {b : ℕ} (hb : 2 ≤ b) {M : ℝ} (hM : 1 ≤ M) (n : ℕ) {X : ℝ}
    (hX : (b : ℝ) ^ n ≤ X) : M ^ n ≤ X ^ (Real.log M / Real.log b) := by
  have hbr : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have hb0 : (0 : ℝ) < b := by linarith
  have hlb : 0 < Real.log b := Real.log_pos hbr
  set lam := Real.log M / Real.log b with hlam
  have hlam0 : 0 ≤ lam := div_nonneg (Real.log_nonneg hM) hlb.le
  have hMb : (b : ℝ) ^ lam = M := by
    have := Real.rpow_logb hb0 hbr.ne' (by linarith : (0 : ℝ) < M)
    rwa [Real.logb] at this
  calc M ^ n = ((b : ℝ) ^ lam) ^ n := by rw [hMb]
    _ = (b : ℝ) ^ (lam * n) := (Real.rpow_mul_natCast hb0.le _ _).symm
    _ = (b : ℝ) ^ ((n : ℝ) * lam) := by rw [mul_comm]
    _ = ((b : ℝ) ^ n) ^ lam := Real.rpow_natCast_mul hb0.le _ _
    _ ≤ X ^ lam := Real.rpow_le_rpow (by positivity) hX hlam0

/-- The `J`-class bound in final form, for `J ≤ 2R`. -/
theorem perJ_final {b r : ℕ} (hr : 2 ≤ r) (hb : 2 * r < b) (L J : ℕ) {R : ℝ} (hR : 1 ≤ R)
    (hJ : 1 ≤ J) (hJR : (J : ℝ) ≤ 2 * R) :
    ∑ h ∈ SJ (b ^ L) R J, PiB b r L h ≤
      b * Real.exp (8 * π) * (192 * (b : ℝ)) ^ (Real.log ((r : ℝ) * (5 + Real.log b)) / Real.log b) *
        R ^ (2 * Real.log ((r : ℝ) * (5 + Real.log b)) / Real.log b) := by
  obtain ⟨n, hn, hsum⟩ := perJ hr hb L J hR hJ
  set M : ℝ := (r : ℝ) * (5 + Real.log b)
  have hM1 : 1 ≤ M := M_ge_one hr hb
  have hb2 : 2 ≤ b := by omega
  have hbr : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hR0 : 0 < R := by linarith
  have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg _
  have hX : (b : ℝ) ^ n ≤ 192 * b * R ^ 2 := by
    have : 16 * (b : ℝ) * (4 * R * J + (J : ℝ) ^ 2) ≤ 192 * b * R ^ 2 := by
      have h1 : 4 * R * J ≤ 8 * R ^ 2 := by nlinarith
      have h2 : (J : ℝ) ^ 2 ≤ 4 * R ^ 2 := by nlinarith
      nlinarith
    linarith
  have hpow := pow_le_rpow_of_pow_le hb2 hM1 n hX
  have hlb : 0 < Real.log b := Real.log_pos (by exact_mod_cast (by omega : 1 < b))
  have hsplit : (192 * (b : ℝ) * R ^ 2) ^ (Real.log M / Real.log b) =
      (192 * (b : ℝ)) ^ (Real.log M / Real.log b) * R ^ (2 * Real.log M / Real.log b) := by
    rw [Real.mul_rpow (by positivity) (by positivity)]
    congr 1
    rw [mul_div_assoc, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast_mul hR0.le]
  rw [hsplit] at hpow
  calc _ ≤ b * Real.exp (8 * π) * M ^ n := hsum
    _ ≤ b * Real.exp (8 * π) * ((192 * (b : ℝ)) ^ (Real.log M / Real.log b) *
          R ^ (2 * Real.log M / Real.log b)) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = _ := by ring

/-! ### Covering the band by the dyadic classes -/

lemma band_cover {P : ℕ} (hP : 0 < P) {R : ℝ} (hR : 1 ≤ R) {h : ℕ}
    (hh : h ∈ B7LowHeightSplit.bandSet P R) :
    ∃ i ∈ range (Nat.log 2 (Nat.floor (2 * R)) + 1), h ∈ SJ P R (2 ^ i) := by
  have hm := Finset.mem_filter.mp hh
  obtain ⟨hhP, _, _, hnot⟩ := hm
  unfold DigitSums.H1.Spec.heightAtLeast at hnot
  push Not at hnot
  obtain ⟨j, hj1, hj⟩ := hnot
  have hPr : (0 : ℝ) < P := by exact_mod_cast hP
  have hd0 : 0 ≤ DigitSums.H1.Spec.dnint ((j : ℝ) * ((h : ℝ) / (P : ℝ))) := abs_nonneg _
  have hjR : (j : ℝ) < 2 * R := by nlinarith
  set c : ℤ := round ((j : ℝ) * ((h : ℝ) / (P : ℝ)))
  have hc : |(j : ℝ) * h - c * P| < 2 * R := by
    have heq : (j : ℝ) * h - c * P = P * ((j : ℝ) * ((h : ℝ) / (P : ℝ)) - c) := by
      field_simp
    rw [heq, abs_mul, abs_of_pos hPr]
    have : DigitSums.H1.Spec.dnint ((j : ℝ) * ((h : ℝ) / (P : ℝ))) =
        |(j : ℝ) * ((h : ℝ) / (P : ℝ)) - c| := rfl
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
    nlinarith
  have hj0 : j ≠ 0 := by omega
  refine ⟨Nat.log 2 j, ?_, ?_⟩
  · rw [Finset.mem_range, Nat.lt_succ_iff]
    apply Nat.log_mono_right
    exact Nat.le_floor hjR.le
  · refine Finset.mem_filter.mpr ⟨hhP, j, Nat.pow_log_le_self 2 hj0, ?_, c, hc⟩
    have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) j
    rw [pow_succ] at this; omega

/-- **Band `ℓ¹` bound with an explicit `J`-count.** -/
theorem band_l1_main {b r : ℕ} (hr : 2 ≤ r) (hb : 2 * r < b) (L : ℕ) {R : ℝ} (hR : 1 ≤ R) :
    ∑ h ∈ B7LowHeightSplit.bandSet (b ^ L) R, PiB b r L h ≤
      ((Nat.log 2 (Nat.floor (2 * R)) + 1 : ℕ) : ℝ) *
        (b * Real.exp (8 * π) * (192 * (b : ℝ)) ^ (Real.log ((r : ℝ) * (5 + Real.log b)) / Real.log b) *
          R ^ (2 * Real.log ((r : ℝ) * (5 + Real.log b)) / Real.log b)) := by
  set I := Nat.log 2 (Nat.floor (2 * R))
  set Cb := b * Real.exp (8 * π) * (192 * (b : ℝ)) ^ (Real.log ((r : ℝ) * (5 + Real.log b)) / Real.log b) *
          R ^ (2 * Real.log ((r : ℝ) * (5 + Real.log b)) / Real.log b)
  have hP : 0 < b ^ L := pow_pos (by omega) _
  set band := B7LowHeightSplit.bandSet (b ^ L) R
  have hfl : 2 ≤ Nat.floor (2 * R) := Nat.le_floor (by push_cast; linarith)
  have hstep1 : ∑ h ∈ band, PiB b r L h ≤
      ∑ h ∈ band, ∑ i ∈ range (I + 1), (if h ∈ SJ (b ^ L) R (2 ^ i) then PiB b r L h else 0) := by
    refine Finset.sum_le_sum fun h hh => ?_
    obtain ⟨i, hi, hmem⟩ := band_cover hP hR hh
    have := Finset.single_le_sum (f := fun i => if h ∈ SJ (b ^ L) R (2 ^ i) then PiB b r L h else 0)
      (fun i _ => by split_ifs <;> [exact PiB_nonneg _ _ _ _; exact le_refl 0]) hi
    simpa [hmem] using this
  rw [Finset.sum_comm] at hstep1
  have hstep2 : ∀ i ∈ range (I + 1),
      ∑ h ∈ band, (if h ∈ SJ (b ^ L) R (2 ^ i) then PiB b r L h else 0) ≤ Cb := by
    intro i hi
    rw [← Finset.sum_filter]
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun h _ _ => PiB_nonneg _ _ _ _)
      (perJ_final hr hb L (2 ^ i) hR (Nat.one_le_two_pow) ?_)
    · intro h hh; exact (Finset.mem_filter.mp hh).2
    · have hi' : i ≤ I := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have h1 : 2 ^ i ≤ 2 ^ I := Nat.pow_le_pow_right (by norm_num) hi'
      have h2 : 2 ^ I ≤ Nat.floor (2 * R) := Nat.pow_log_le_self 2 (by omega)
      have h3 : ((Nat.floor (2 * R) : ℕ) : ℝ) ≤ 2 * R := Nat.floor_le (by linarith)
      have h4 : ((2 ^ i : ℕ) : ℝ) ≤ ((Nat.floor (2 * R) : ℕ) : ℝ) := by exact_mod_cast h1.trans h2
      linarith
  calc ∑ h ∈ band, PiB b r L h ≤ _ := hstep1
    _ ≤ ∑ i ∈ range (I + 1), Cb := Finset.sum_le_sum hstep2
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-! ### The node -/

lemma count_le_log {b N L : ℕ} (hb : 2 ≤ b) (hN : 2 ≤ N) {σ₀ R : ℝ} (hR : 1 ≤ R)
    (hPN : ((b ^ L : ℕ) : ℝ) ≤ (b : ℝ) * (N : ℝ)) (hP1 : 1 ≤ b ^ L)
    (hRP : R ≤ ((b ^ L : ℕ) : ℝ) ^ σ₀) :
    ((Nat.log 2 (Nat.floor (2 * R)) + 1 : ℕ) : ℝ) ≤
      ((2 + max σ₀ 0 * Real.log b / Real.log 2 + max σ₀ 0) / Real.log 2) * Real.log N := by
  set s := max σ₀ 0 with hs
  set I := Nat.log 2 (Nat.floor (2 * R))
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hlN : Real.log 2 ≤ Real.log N := Real.log_le_log (by norm_num) hNr
  have hbr : (1 : ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
  have hlb : 0 ≤ Real.log b := Real.log_nonneg hbr
  have hs0 : 0 ≤ s := le_max_right _ _
  have hPr : (1 : ℝ) ≤ ((b ^ L : ℕ) : ℝ) := by exact_mod_cast hP1
  have hlP0 : 0 ≤ Real.log ((b ^ L : ℕ) : ℝ) := Real.log_nonneg hPr
  have hfl : 2 ≤ Nat.floor (2 * R) := Nat.le_floor (by push_cast; linarith)
  -- `I log 2 ≤ log (2R)`
  have hI : (I : ℝ) * Real.log 2 ≤ Real.log 2 + Real.log R := by
    have h1 : 2 ^ I ≤ Nat.floor (2 * R) := Nat.pow_log_le_self 2 (by omega)
    have h2 : ((2 ^ I : ℕ) : ℝ) ≤ 2 * R :=
      le_trans (by exact_mod_cast h1) (Nat.floor_le (by linarith))
    have h3 : Real.log ((2 : ℝ) ^ I) ≤ Real.log (2 * R) :=
      Real.log_le_log (by positivity) (by exact_mod_cast h2)
    rw [Real.log_pow, Real.log_mul (by norm_num) (by linarith)] at h3
    exact h3
  -- `log R ≤ s (log b + log N)`
  have hR' : Real.log R ≤ s * (Real.log b + Real.log N) := by
    have h1 : Real.log R ≤ σ₀ * Real.log ((b ^ L : ℕ) : ℝ) := by
      rw [← Real.log_rpow (by linarith)]
      exact Real.log_le_log (by linarith) hRP
    have h2 : σ₀ * Real.log ((b ^ L : ℕ) : ℝ) ≤ s * Real.log ((b ^ L : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hlP0
    have h3 : Real.log ((b ^ L : ℕ) : ℝ) ≤ Real.log b + Real.log N := by
      rw [← Real.log_mul (by linarith) (by linarith)]
      exact Real.log_le_log (by linarith) hPN
    have h4 := mul_le_mul_of_nonneg_left h3 hs0
    linarith
  set q := Real.log N / Real.log 2 with hq
  have hq1 : 1 ≤ q := by rw [hq, le_div_iff₀ hl2]; linarith
  have hlNq : Real.log N = q * Real.log 2 := by rw [hq]; field_simp
  set A := s * Real.log b / Real.log 2 with hA
  have hA0 : 0 ≤ A := by positivity
  have hIq : (I : ℝ) ≤ 1 + A + s * q := by
    have : (I : ℝ) * Real.log 2 ≤ (1 + A + s * q) * Real.log 2 := by
      have e1 : (1 + A + s * q) * Real.log 2 = Real.log 2 + s * Real.log b + s * Real.log N := by
        rw [hA, hlNq]; field_simp
      rw [e1]; linarith
    exact le_of_mul_le_mul_right this hl2
  have hgoal : ((2 + A + s) / Real.log 2) * Real.log N = (2 + A + s) * q := by
    rw [hq]; ring
  push_cast
  rw [hgoal]
  nlinarith

/-- **The band `ℓ¹` node holds, for every `σ₀` (unconditional).** -/
theorem hyp_modR_bandL1 (σ₀ : ℝ) : B7LowHeightSplit.Hyp_ModR_BandL1 σ₀ := by
  intro r b hr hb
  have hb2 : 2 ≤ b := by omega
  set Cb0 : ℝ := b * Real.exp (8 * π) *
    (192 * (b : ℝ)) ^ (Real.log ((r : ℝ) * (5 + Real.log b)) / Real.log b) with hCb0
  set C' : ℝ := (2 + max σ₀ 0 * Real.log b / Real.log 2 + max σ₀ 0) / Real.log 2 with hC'
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlb : 0 ≤ Real.log b := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ b))
  have hC'pos : 0 < C' := by
    have : 0 ≤ max σ₀ 0 := le_max_right _ _
    positivity
  have hCb0pos : 0 < Cb0 := by
    have : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
    positivity
  refine ⟨1, C' * Cb0, zero_le_one, mul_pos hC'pos hCb0pos, ?_⟩
  intro N hN L P F hF R hR1 hRP
  obtain ⟨hNP, hPN⟩ := B7LowHeightSplit.P_bounds hb2 hN
  have hP1 : 1 ≤ b ^ L := Nat.one_le_pow _ _ (by omega)
  have hdft : ∀ h, ‖B7LargeBaseWire.dft P F h‖ ≤ PiB b r L h := fun h =>
    norm_dft_modR_le hb2 (by omega) (Intake.Q11904.TinyRough.isModR_of_tree hF) h
  have hcount := count_le_log (σ₀ := σ₀) hb2 hN hR1 hPN hP1 hRP
  have hmain := band_l1_main hr hb L hR1
  have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have hRk : 0 ≤ R ^ (2 * Real.log ((r : ℝ) * (5 + Real.log b)) / Real.log b) :=
    Real.rpow_nonneg (by linarith) _
  calc ∑ h ∈ B7LowHeightSplit.bandSet P R, ‖B7LargeBaseWire.dft P F h‖
      ≤ ∑ h ∈ B7LowHeightSplit.bandSet P R, PiB b r L h := Finset.sum_le_sum fun h _ => hdft h
    _ ≤ ((Nat.log 2 (Nat.floor (2 * R)) + 1 : ℕ) : ℝ) *
          (Cb0 * R ^ (2 * Real.log ((r : ℝ) * (5 + Real.log b)) / Real.log b)) := hmain
    _ ≤ (C' * Real.log (N : ℝ)) *
          (Cb0 * R ^ (2 * Real.log ((r : ℝ) * (5 + Real.log b)) / Real.log b)) :=
        mul_le_mul_of_nonneg_right hcount (by positivity)
    _ = C' * Cb0 * Real.log (N : ℝ) ^ (1 : ℝ) *
          R ^ (2 * Real.log ((r : ℝ) * (5 + Real.log b)) / Real.log b) := by
        rw [Real.rpow_one]; ring

end R73Band

#print axioms R73Band.hyp_modR_bandL1
