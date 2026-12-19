import Mathlib
/-!
# The `S`-free gap and "two different Dirichlet approximations", with the additive twist

v4.3 ll. 922–936 (b = 2).  The one-letter frequencies are
`θ = j / 2^u + Σ_{i ∈ S} c_i / 2^{i+1}` with `|S| ≤ K`, `|c_i| ≤ M` (after Fejér smoothing), where
`j / 2^u` is the additive twist `e(jm/2^{⌊17n/25⌋})` carried by the Lean descent (any `j ∈ ℤ`,
no size bound).  The paper's argument: choose an `S`-free gap `[g, g + Δ)`, truncate `2^s θ` at
`g`, and compare with a Dirichlet approximation `a/v` (`v ≤ V`) of `2^s θ`; then `v ∣ 2^{g−s}`.

The twist is absorbed **iff the gap is chosen above `u`** (`u ≤ g`): then `j/2^u ∈ 2^{−g} ℤ` is part
of the truncated rational, whatever the size of `j`.  This file proves exactly that:

* `exists_free_gap`: `|S| ≤ K` inside `[u, w)` leaves a gap of length `⌊(w − u)/(K + 1)⌋`.
* `truncate_at_gap`: `|θ − a'/2^g| ≤ |S| M / 2^{g+Δ+1}` for some `a' ∈ ℤ`, when `u ≤ g`.
* `denom_dvd_of_close`: two close reduced fractions with the stated sizes have `v ∣ q'`.
* `small_denominator_two_power`: the combination — every small Dirichlet denominator of
  `2^s θ` divides `2^{g−s}`, so the "one denominator small" case has 2-power modulus and the
  major-arc theorem `GapLetter.major_arc` applies.

So the previous worker's claim ("v4.3's argument covers the twist if the S-free gap is chosen
inside `[u, n − 8l]`") is correct; the only requirement is `u ≤ g` and `g + Δ ≤ n − 8l`, which is
possible because `[⌊17n/25⌋, n − 8l)` has length `≍ n` and contains at most `K` mask bits.
-/

namespace GapLetter

open Finset

/-- Pigeonhole: a set of `≤ K` naturals leaves a gap of length `Δ = (w − u)/(K+1)` in `[u, w)`. -/
theorem exists_free_gap (S : Finset ℕ) (K u w : ℕ) (hS : S.card ≤ K) (huw : u ≤ w) :
    ∃ g, u ≤ g ∧ g + (w - u) / (K + 1) ≤ w ∧
      ∀ i ∈ S, ¬ (g ≤ i ∧ i < g + (w - u) / (K + 1)) := by
  set Δ := (w - u) / (K + 1) with hΔ
  by_contra hcon
  push Not at hcon
  -- every block `[u + tΔ, u + (t+1)Δ)`, `t ≤ K`, meets `S`
  have hblk : ∀ t ∈ range (K + 1), ∃ i ∈ S, u + t * Δ ≤ i ∧ i < u + t * Δ + Δ := by
    intro t ht
    have ht' : t + 1 ≤ K + 1 := Finset.mem_range.mp ht
    have hle : (t + 1) * Δ ≤ w - u := by
      calc (t + 1) * Δ ≤ (K + 1) * Δ := Nat.mul_le_mul_right _ ht'
        _ ≤ w - u := by rw [hΔ, mul_comm]; exact Nat.div_mul_le_self _ _
    have hle' : u + t * Δ + Δ ≤ w := by
      have e : t * Δ + Δ = (t + 1) * Δ := by ring
      generalize (t + 1) * Δ = P at hle e
      generalize t * Δ = R at e ⊢
      omega
    obtain ⟨i, hi, h⟩ := hcon (u + t * Δ) (by omega) hle'
    exact ⟨i, hi, h⟩
  rcases Nat.eq_zero_or_pos Δ with h0 | hpos
  · obtain ⟨i, _, h⟩ := hcon u le_rfl (by omega)
    omega
  have hsub : range (K + 1) ⊆ S.image (fun i => (i - u) / Δ) := by
    intro t ht
    obtain ⟨i, hi, h1, h2⟩ := hblk t ht
    refine Finset.mem_image.mpr ⟨i, hi, ?_⟩
    apply Nat.div_eq_of_lt_le
    · generalize t * Δ = R at h1 ⊢; omega
    · rw [add_mul, one_mul]; generalize t * Δ = R at h1 h2 ⊢; omega
  have := Finset.card_le_card hsub
  rw [Finset.card_range] at this
  have := this.trans Finset.card_image_le
  omega

/-- Truncation of `θ = j/2^u + Σ_{i∈S} c_i/2^{i+1}` at a gap `[g, g+Δ)` with `u ≤ g`. -/
theorem truncate_at_gap (S : Finset ℕ) (c : ℕ → ℤ) (M : ℝ) (hM : 0 ≤ M)
    (hc : ∀ i ∈ S, |(c i : ℝ)| ≤ M) (j : ℤ) (u g Δ : ℕ) (hug : u ≤ g)
    (hgap : ∀ i ∈ S, ¬ (g ≤ i ∧ i < g + Δ)) :
    ∃ a' : ℤ, |(j : ℝ) / 2 ^ u + ∑ i ∈ S, (c i : ℝ) / 2 ^ (i + 1) - (a' : ℝ) / 2 ^ g| ≤
      S.card * M / 2 ^ (g + Δ + 1) := by
  refine ⟨j * 2 ^ (g - u) + ∑ i ∈ S.filter (fun i => i < g), c i * 2 ^ (g - (i + 1)), ?_⟩
  rw [← Finset.sum_filter_add_sum_filter_not S (fun i => i < g)]
  have hlow : (j : ℝ) / 2 ^ u + ∑ i ∈ S.filter (fun i => i < g), (c i : ℝ) / 2 ^ (i + 1) =
      ((j * 2 ^ (g - u) + ∑ i ∈ S.filter (fun i => i < g), c i * 2 ^ (g - (i + 1)) : ℤ) : ℝ) /
        2 ^ g := by
    push_cast
    rw [add_div, Finset.sum_div]
    congr 1
    · rw [show (2 : ℝ) ^ g = 2 ^ u * 2 ^ (g - u) by rw [← pow_add]; congr 1; omega]
      field_simp
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i + 1 ≤ g := (Finset.mem_filter.mp hi).2
      rw [show (2 : ℝ) ^ g = 2 ^ (i + 1) * 2 ^ (g - (i + 1)) by rw [← pow_add]; congr 1; omega]
      field_simp
  have e : (j : ℝ) / 2 ^ u + (∑ i ∈ S.filter (fun i => i < g), (c i : ℝ) / 2 ^ (i + 1) +
      ∑ i ∈ S.filter (fun i => ¬ i < g), (c i : ℝ) / 2 ^ (i + 1)) -
      ((j * 2 ^ (g - u) + ∑ i ∈ S.filter (fun i => i < g), c i * 2 ^ (g - (i + 1)) : ℤ) : ℝ) /
        2 ^ g = ∑ i ∈ S.filter (fun i => ¬ i < g), (c i : ℝ) / 2 ^ (i + 1) := by
    rw [← hlow]; ring
  rw [e]
  calc |∑ i ∈ S.filter (fun i => ¬ i < g), (c i : ℝ) / 2 ^ (i + 1)|
      ≤ ∑ i ∈ S.filter (fun i => ¬ i < g), |(c i : ℝ) / 2 ^ (i + 1)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ S.filter (fun i => ¬ i < g), M / 2 ^ (g + Δ + 1) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi1 := (Finset.mem_filter.mp hi)
        have hgi : g + Δ ≤ i := by
          by_contra h; exact hgap i hi1.1 ⟨by omega, by omega⟩
        rw [abs_div, abs_of_pos (show (0 : ℝ) < 2 ^ (i + 1) by positivity)]
        calc |(c i : ℝ)| / 2 ^ (i + 1) ≤ M / 2 ^ (i + 1) :=
              div_le_div_of_nonneg_right (hc i hi1.1) (by positivity)
          _ ≤ M / 2 ^ (g + Δ + 1) :=
              div_le_div_of_nonneg_left hM (by positivity)
                (pow_le_pow_right₀ (by norm_num) (by omega))
    _ = (S.filter (fun i => ¬ i < g)).card * (M / 2 ^ (g + Δ + 1)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ S.card * M / 2 ^ (g + Δ + 1) := by
        rw [mul_div_assoc]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast Finset.card_filter_le _ _

/-- Two close fractions: `|α − a/v| ≤ 1/(vX)`, `|α − a'/q'| ≤ δ`, `2q' ≤ X`, `2vq'δ < 1`,
`(a, v) = 1` force `v ∣ q'`. -/
theorem denom_dvd_of_close {α X δ : ℝ} {a a' : ℤ} {v q' : ℕ} (hv : 0 < v) (hq : 0 < q')
    (hcop : IsCoprime a (v : ℤ)) (h1 : |α - a / v| ≤ 1 / (v * X)) (h2 : |α - a' / q'| ≤ δ)
    (hX : 2 * (q' : ℝ) ≤ X) (hδ : 2 * v * q' * δ < 1) : (v : ℤ) ∣ q' := by
  have hvr : (0 : ℝ) < v := by exact_mod_cast hv
  have hqr : (0 : ℝ) < q' := by exact_mod_cast hq
  have hXp : 0 < X := by linarith
  have hclose : |(a : ℝ) / v - a' / q'| < 1 / (v * q') := by
    have t1 : 1 / (v * X) ≤ 1 / (2 * (v * q')) := by
      apply one_div_le_one_div_of_le (by positivity); nlinarith
    have t2 : δ < 1 / (2 * (v * q')) := by
      rw [lt_div_iff₀ (by positivity)]; linarith
    calc |(a : ℝ) / v - a' / q'| = |(α - a' / q') - (α - a / v)| := by ring_nf
      _ ≤ |α - a' / q'| + |α - a / v| := abs_sub _ _
      _ < 1 / (2 * (v * q')) + 1 / (2 * (v * q')) := by linarith
      _ = 1 / (v * q') := by field_simp; ring
  have hint : |((a * q' - a' * v : ℤ) : ℝ)| < 1 := by
    have e : ((a * q' - a' * v : ℤ) : ℝ) = ((a : ℝ) / v - a' / q') * (v * q') := by
      push_cast; field_simp
    rw [e, abs_mul, abs_of_pos (show (0 : ℝ) < v * q' by positivity)]
    calc |(a : ℝ) / v - a' / q'| * (v * q') < 1 / (v * q') * (v * q') :=
          mul_lt_mul_of_pos_right hclose (by positivity)
      _ = 1 := by field_simp
  have hz : a * q' - a' * v = 0 := by
    have : |(a * q' - a' * v : ℤ)| < 1 := by exact_mod_cast hint
    rw [abs_lt] at this; omega
  have hd : (v : ℤ) ∣ a * q' := ⟨a', by linarith⟩
  exact hcop.symm.dvd_of_dvd_mul_left hd

/-- **Small Dirichlet denominators are powers of 2** (v4.3 ll. 927–936, `b = 2`, with the twist).
If `2^s θ` (`θ = j/2^u + Σ_{i∈S} c_i/2^{i+1}`) has a reduced approximation `a/v` with
`|2^s θ − a/v| ≤ 1/(vX)`, the gap `[g, g+Δ)` of `S` satisfies `u ≤ g`, `s ≤ g`,
`2·2^{g−s} ≤ X` and `v |S| M < 2^Δ`, then `v ∣ 2^{g−s}`. -/
theorem small_denominator_two_power (S : Finset ℕ) (c : ℕ → ℤ) (M : ℝ) (hM : 0 ≤ M)
    (hc : ∀ i ∈ S, |(c i : ℝ)| ≤ M) (j : ℤ) (u g Δ s : ℕ) (hug : u ≤ g) (hsg : s ≤ g)
    (hgap : ∀ i ∈ S, ¬ (g ≤ i ∧ i < g + Δ)) {X : ℝ} {a : ℤ} {v : ℕ} (hv : 0 < v)
    (hcop : IsCoprime a (v : ℤ))
    (happ : |(2 : ℝ) ^ s * ((j : ℝ) / 2 ^ u + ∑ i ∈ S, (c i : ℝ) / 2 ^ (i + 1)) - a / v| ≤
      1 / (v * X))
    (hX : 2 * (2 : ℝ) ^ (g - s) ≤ X) (hΔ : (v : ℝ) * S.card * M < 2 ^ Δ) :
    (v : ℤ) ∣ 2 ^ (g - s) := by
  obtain ⟨a', ha'⟩ := truncate_at_gap S c M hM hc j u g Δ hug hgap
  set θ := (j : ℝ) / 2 ^ u + ∑ i ∈ S, (c i : ℝ) / 2 ^ (i + 1)
  have h2g : (2 : ℝ) ^ g = 2 ^ s * 2 ^ (g - s) := by rw [← pow_add]; congr 1; omega
  have hclose : |(2 : ℝ) ^ s * θ - (a' : ℝ) / ((2 ^ (g - s) : ℕ) : ℝ)| ≤
      2 ^ s * (S.card * M / 2 ^ (g + Δ + 1)) := by
    have e : (2 : ℝ) ^ s * θ - (a' : ℝ) / ((2 ^ (g - s) : ℕ) : ℝ) =
        2 ^ s * (θ - (a' : ℝ) / 2 ^ g) := by
      rw [h2g]; push_cast; field_simp
    rw [e, abs_mul, abs_of_pos (by positivity)]
    exact mul_le_mul_of_nonneg_left ha' (by positivity)
  have := denom_dvd_of_close (α := (2 : ℝ) ^ s * θ) (a' := a') (q' := 2 ^ (g - s)) hv
    (by positivity) hcop happ hclose (by push_cast; exact hX) (by
      push_cast
      have e : 2 * (v : ℝ) * 2 ^ (g - s) * (2 ^ s * (S.card * M / 2 ^ (g + Δ + 1))) =
          (v * S.card * M) / 2 ^ Δ := by
        rw [show (2 : ℝ) ^ (g + Δ + 1) = 2 * (2 ^ s * 2 ^ (g - s)) * 2 ^ Δ by
          rw [← h2g, pow_add, pow_add]; ring]
        field_simp
      rw [e, div_lt_one (by positivity)]; exact hΔ)
  exact_mod_cast this

end GapLetter

#print axioms GapLetter.exists_free_gap
#print axioms GapLetter.small_denominator_two_power
