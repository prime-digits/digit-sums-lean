import DigitSums.SquarefreeFourier

/-!
# Paper IIa, Proposition `prop:chars`: quadratic characters along a shape

Paper: `papers/paper-IIa-elementary/two_summands_elementary.tex`, Proposition `prop:chars`.

For a shape `(ρ₁, ρ₂, e, d, M)` (Section `sec:mod4`: the pairs `a(x) = ρ₁ + 2^e x`,
`b(x) = ρ₂ + 2^e (M - x)` with `x ∈ 𝓑 = {0 ≤ x ≤ M : s(x) - s(M - x) = d}`), an odd prime `q`,
`χ = (·/q)` and `n = ρ₁ + ρ₂ + 2^e M`:
`Σ_{x ∈ 𝓑} χ(a(x)) χ(b(x)) = χ(-1) c_q(n) #𝓑/q + ϑ q max_r |E(q, r)|` with `|ϑ| ≤ 1`, where
`c_q(n)` is `q - 1` if `q ∣ n` and `-1` otherwise and
`E(q, r) = #{x ∈ 𝓑 : x ≡ r (mod q)} - #𝓑/q` (`prop_chars`, with any bound `E₀` for the `|E(q, r)|`,
`0 ≤ r < q`, in place of their maximum; `prop_chars_explicit` with Corollary 6's bound
`2^L (1 - θ₀)^⌊L/W_q⌋`). If `ρ₁ = ρ₂`, `d = 0`, `q ∣ n` and `χ(-1) = -1`, then
`Σ_{x ∈ 𝓑} χ(a(x)) = 0` (`prop_chars_zero`).

The proof follows the paper's, except that the character sum `Σ_{t mod q} χ(t) χ(n - t)` is
evaluated through Mathlib's Jacobi sum `J(χ, χ⁻¹) = -χ(-1)` (for `q ∤ n`, after `t = n u`) instead
of the discriminant of `t² - nt` (`sum_char_conv`). The bound uses `L = L(M)`, as in Section
`sec:level` and in the paper's statement. No condition on the shape is
needed: any `ρ₁, ρ₂, e`, any integer `d` and any `M ≥ 0`.
-/

namespace DigitSums

open Finset

/-- `Σ_{t mod q} χ(t) χ(n - t) = χ(-1) (q - 1)` if `n = 0` and `-χ(-1)` otherwise. -/
theorem sum_char_conv {q : ℕ} [Fact q.Prime] (hq2 : q ≠ 2) (n : ZMod q) :
    ∑ t : ZMod q, quadraticChar (ZMod q) t * quadraticChar (ZMod q) (n - t) =
      quadraticChar (ZMod q) (-1) * (if n = 0 then (q : ℤ) - 1 else -1) := by
  classical
  set χ := quadraticChar (ZMod q)
  have hF : ringChar (ZMod q) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hq2
  by_cases hn : n = 0
  · simp only [hn, ↓reduceIte]
    have h : ∀ t : ZMod q, χ t * χ (0 - t) = if t = 0 then 0 else χ (-1) := by
      intro t
      by_cases ht : t = 0
      · simp only [ht, ↓reduceIte, zero_sub, neg_zero, MulChar.map_zero, mul_zero]
      · simp only [ht, ↓reduceIte]
        rw [zero_sub, show -t = -1 * t by ring, map_mul]
        have := quadraticChar_sq_one ht
        calc χ t * (χ (-1) * χ t) = χ t ^ 2 * χ (-1) := by ring
          _ = χ (-1) := by rw [this, one_mul]
    rw [sum_congr rfl (fun t _ => h t), sum_ite, sum_const_zero, zero_add, sum_const,
      filter_ne' univ (0 : ZMod q), card_erase_of_mem (mem_univ _), card_univ, ZMod.card]
    have hq1 : 1 ≤ q := (Fact.out : q.Prime).one_lt.le
    simp only [nsmul_eq_mul, Nat.cast_sub hq1, Nat.cast_one]
    ring
  · simp only [hn, ↓reduceIte]
    have hJ := jacobiSum_nontrivial_inv (quadraticChar_ne_one hF)
    rw [(quadraticChar_isQuadratic (ZMod q)).inv, jacobiSum] at hJ
    rw [(Fintype.sum_bijective _ (mulLeft_bijective₀ n hn) _ _ fun u => rfl).symm]
    have h : ∀ u : ZMod q, χ (n * u) * χ (n - n * u) = χ u * χ (1 - u) := by
      intro u
      rw [show n - n * u = n * (1 - u) by ring, map_mul, map_mul]
      have := quadraticChar_sq_one hn
      calc χ n * χ u * (χ n * χ (1 - u)) = χ n ^ 2 * (χ u * χ (1 - u)) := by ring
        _ = χ u * χ (1 - u) := by rw [this, one_mul]
    rw [sum_congr rfl (fun u _ => h u), hJ]
    ring

/-- `Σ_{r < q} F(r mod q) = Σ_{t ∈ ℤ/q} F(t)`. -/
theorem sum_range_zmod {q : ℕ} [NeZero q] {β : Type*} [AddCommMonoid β] (F : ZMod q → β) :
    ∑ r ∈ range q, F (r : ZMod q) = ∑ t : ZMod q, F t := by
  refine sum_nbij' (fun r : ℕ => (r : ZMod q)) (fun t => t.val) ?_ ?_ ?_ ?_ ?_
  · intro r _; exact mem_univ _
  · intro t _; exact mem_range.2 (ZMod.val_lt t)
  · intro r hr; exact ZMod.val_cast_of_lt (mem_range.1 hr)
  · intro t _; exact ZMod.natCast_zmod_val t
  · intro r _; rfl

/-- The elements of `𝓑` with `x mod q = r` are those counted in Corollary 6 for the class `r`
(`r < q`). -/
theorem filter_class {q M r : ℕ} (hr : r < q) (d : ℤ) :
    ((range (M + 1)).filter (fun x => (s x : ℤ) - s (M - x) = d)).filter (fun x => x % q = r) =
      (range (M + 1)).filter (fun x => x ≡ r [MOD q] ∧ (s x : ℤ) - s (M - x) = d) := by
  rw [filter_filter]
  apply filter_congr
  intro x _
  rw [Nat.ModEq, Nat.mod_eq_of_lt hr, and_comm]

/-- **Proposition `prop:chars`**, first statement: with `χ = (·/q)` for an odd prime `q`,
`n = ρ₁ + ρ₂ + 2^e M` and any `E₀` with `|E(q, r)| ≤ E₀` for `0 ≤ r < q`,
`|Σ_{x ∈ 𝓑} χ(ρ₁ + 2^e x) χ(ρ₂ + 2^e (M - x)) - χ(-1) c_q(n) #𝓑/q| ≤ q E₀`. -/
theorem prop_chars {q : ℕ} [hqp : Fact q.Prime] (hq2 : q ≠ 2) (ρ₁ ρ₂ e : ℕ) (d : ℤ) (M : ℕ)
    {E₀ : ℝ} (hE : ∀ r < q,
      |(((range (M + 1)).filter (fun x => x ≡ r [MOD q] ∧ (s x : ℤ) - s (M - x) = d)).card : ℝ)
        - (Nd d M : ℝ) / q| ≤ E₀) :
    |(∑ x ∈ (range (M + 1)).filter (fun x => (s x : ℤ) - s (M - x) = d),
        ((legendreSym q (ρ₁ + 2 ^ e * x : ℕ) * legendreSym q (ρ₂ + 2 ^ e * (M - x) : ℕ) : ℤ) : ℝ))
      - (legendreSym q (-1) : ℝ) *
          (if q ∣ ρ₁ + ρ₂ + 2 ^ e * M then (q : ℝ) - 1 else -1) * (Nd d M : ℝ) / q|
      ≤ q * E₀ := by
  classical
  set B := (range (M + 1)).filter (fun x => (s x : ℤ) - s (M - x) = d) with hB
  set χ := quadraticChar (ZMod q)
  set n : ℕ := ρ₁ + ρ₂ + 2 ^ e * M with hn
  have hq0 : 0 < q := hqp.out.pos
  have : NeZero q := ⟨hq0.ne'⟩
  -- the summand depends only on `x mod q`
  set G : ℕ → ℤ := fun r => χ ((ρ₁ : ZMod q) + 2 ^ e * (r : ZMod q)) *
    χ ((n : ZMod q) - ((ρ₁ : ZMod q) + 2 ^ e * (r : ZMod q))) with hG
  have hsum : ∀ x ∈ B, legendreSym q (ρ₁ + 2 ^ e * x : ℕ) * legendreSym q (ρ₂ + 2 ^ e * (M - x) : ℕ)
      = G (x % q) := by
    intro x hx
    have hxM : x ≤ M := by rw [hB, mem_filter, mem_range] at hx; omega
    simp only [legendreSym, hG, ZMod.natCast_mod]
    have hb : ((ρ₂ + 2 ^ e * (M - x) : ℕ) : ZMod q) =
        (n : ZMod q) - ((ρ₁ : ZMod q) + 2 ^ e * (x : ZMod q)) := by
      rw [hn]; push_cast [Nat.cast_sub hxM]; ring
    rw [Int.cast_natCast, Int.cast_natCast, hb]
    push_cast; rfl
  -- group by the class modulo `q`
  have hmaps : ∀ x ∈ B, x % q ∈ range q := fun x _ => mem_range.2 (Nat.mod_lt x hq0)
  have hgroup : ∑ x ∈ B, G (x % q) =
      ∑ r ∈ range q, G r * ((B.filter (fun x => x % q = r)).card : ℤ) := by
    rw [← sum_fiberwise_of_maps_to hmaps]
    apply sum_congr rfl; intro r _
    rw [sum_congr rfl (fun x hx => by rw [(mem_filter.1 hx).2]), sum_const, nsmul_eq_mul, mul_comm]
  -- the complete character sum
  have h2 : (2 : ZMod q) ≠ 0 := by
    intro h
    have : q ∣ 2 := by exact_mod_cast (ZMod.natCast_eq_zero_iff 2 q).1 (by exact_mod_cast h)
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hqp.out Nat.prime_two).1 this)
  have hu : (2 : ZMod q) ^ e ≠ 0 := pow_ne_zero _ h2
  have hfull : ∑ r ∈ range q, G r =
      χ (-1) * (if q ∣ n then (q : ℤ) - 1 else -1) := by
    rw [hG, sum_range_zmod (fun t : ZMod q => χ ((ρ₁ : ZMod q) + 2 ^ e * t) *
      χ ((n : ZMod q) - ((ρ₁ : ZMod q) + 2 ^ e * t)))]
    have hbij : Function.Bijective (fun t : ZMod q => (ρ₁ : ZMod q) + 2 ^ e * t) :=
      (Equiv.addLeft (ρ₁ : ZMod q)).bijective.comp (mulLeft_bijective₀ _ hu)
    rw [Fintype.sum_bijective _ hbij _ (fun t => χ t * χ ((n : ZMod q) - t)) (fun t => rfl),
      sum_char_conv hq2 (n : ZMod q)]
    simp only [ZMod.natCast_eq_zero_iff]
    rfl
  -- assemble
  have hG1 : ∀ r, |(G r : ℝ)| ≤ 1 := by
    intro r
    have h1 : ∀ z : ZMod q, |(χ z : ℝ)| ≤ 1 := by
      intro z
      rcases (quadraticChar_isQuadratic (ZMod q)) z with h | h | h <;> simp [χ, h]
    rw [hG]; push_cast; rw [abs_mul]
    calc |(χ _ : ℝ)| * |(χ _ : ℝ)| ≤ 1 * 1 := mul_le_mul (h1 _) (h1 _) (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hNd : (Nd d M : ℝ) = (B.card : ℝ) := rfl
  set c : ℕ → ℝ := fun r => ((B.filter (fun x => x % q = r)).card : ℝ) with hc
  have hcE : ∀ r ∈ range q, |c r - (Nd d M : ℝ) / q| ≤ E₀ := by
    intro r hr
    rw [hc]; simp only
    rw [hB, filter_class (mem_range.1 hr) d]
    exact hE r (mem_range.1 hr)
  have hlhs : (∑ x ∈ B, ((legendreSym q (ρ₁ + 2 ^ e * x : ℕ) *
      legendreSym q (ρ₂ + 2 ^ e * (M - x) : ℕ) : ℤ) : ℝ)) = ∑ r ∈ range q, (G r : ℝ) * c r := by
    rw [← Int.cast_sum, sum_congr rfl hsum, hgroup]; push_cast; rfl
  have hmain : (legendreSym q (-1) : ℝ) * (if q ∣ n then (q : ℝ) - 1 else -1) * (Nd d M : ℝ) / q =
      ∑ r ∈ range q, (G r : ℝ) * ((Nd d M : ℝ) / q) := by
    rw [← sum_mul, ← Int.cast_sum, hfull]
    simp only [legendreSym, Int.cast_neg, Int.cast_one]
    split_ifs <;> push_cast <;> ring
  rw [hlhs, hmain, ← sum_sub_distrib]
  calc |∑ r ∈ range q, ((G r : ℝ) * c r - (G r : ℝ) * ((Nd d M : ℝ) / q))|
      ≤ ∑ r ∈ range q, |(G r : ℝ) * c r - (G r : ℝ) * ((Nd d M : ℝ) / q)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _r ∈ range q, E₀ := by
        apply sum_le_sum; intro r hr
        rw [← mul_sub, abs_mul]
        calc |(G r : ℝ)| * |c r - (Nd d M : ℝ) / q| ≤ 1 * E₀ :=
              mul_le_mul (hG1 r) (hcE r hr) (abs_nonneg _) zero_le_one
          _ = E₀ := one_mul _
    _ = q * E₀ := by rw [sum_const, card_range, nsmul_eq_mul]

/-- **Proposition `prop:chars`** with Corollary 6's bound: the error is at most
`q 2^L (1 - θ₀)^⌊L/W_q⌋`, `L = L(M)`. -/
theorem prop_chars_explicit {q : ℕ} [hqp : Fact q.Prime] (hq2 : q ≠ 2) (ρ₁ ρ₂ e : ℕ) (d : ℤ)
    (M : ℕ) :
    |(∑ x ∈ (range (M + 1)).filter (fun x => (s x : ℤ) - s (M - x) = d),
        ((legendreSym q (ρ₁ + 2 ^ e * x : ℕ) * legendreSym q (ρ₂ + 2 ^ e * (M - x) : ℕ) : ℤ) : ℝ))
      - (legendreSym q (-1) : ℝ) *
          (if q ∣ ρ₁ + ρ₂ + 2 ^ e * M then (q : ℝ) - 1 else -1) * (Nd d M : ℝ) / q|
      ≤ q * (2 ^ M.size * (1 - θ₀) ^ (M.size / Wq q)) := by
  have hq3 : 3 ≤ q := by have := hqp.out.two_le; omega
  have hodd : q % 2 = 1 := by
    rcases hqp.out.eq_two_or_odd with h | h
    · exact absurd h hq2
    · exact h
  exact prop_chars hq2 ρ₁ ρ₂ e d M (fun r _ => cor_classes M hq3 hodd d r)

/-- **Proposition `prop:chars`**, last statement: if `ρ₁ = ρ₂ = ρ`, `d = 0`, `q ∣ n` and
`χ(-1) = -1`, then `Σ_{x ∈ 𝓑} χ(a(x)) = 0`. (`q` odd is not assumed: for `q = 2`,
`χ(-1) = 1`.) -/
theorem prop_chars_zero {q : ℕ} [Fact q.Prime] (ρ e M : ℕ) (hqn : q ∣ ρ + ρ + 2 ^ e * M)
    (hχ : legendreSym q (-1) = -1) :
    ∑ x ∈ (range (M + 1)).filter (fun x => (s x : ℤ) - s (M - x) = 0),
      legendreSym q (ρ + 2 ^ e * x : ℕ) = 0 := by
  set B := (range (M + 1)).filter (fun x => (s x : ℤ) - s (M - x) = 0) with hB
  have hrefl : ∑ x ∈ B, legendreSym q (ρ + 2 ^ e * x : ℕ) =
      ∑ x ∈ B, legendreSym q (ρ + 2 ^ e * (M - x) : ℕ) := by
    apply sum_nbij' (fun x => M - x) (fun x => M - x)
    · intro x hx
      simp only [hB, mem_filter, mem_range] at hx ⊢
      refine ⟨by omega, ?_⟩
      rw [show M - (M - x) = x by omega]; linarith
    · intro x hx
      simp only [hB, mem_filter, mem_range] at hx ⊢
      refine ⟨by omega, ?_⟩
      rw [show M - (M - x) = x by omega]; linarith
    · intro x hx; simp only [hB, mem_filter, mem_range] at hx; omega
    · intro x hx; simp only [hB, mem_filter, mem_range] at hx; omega
    · intro x hx
      simp only [hB, mem_filter, mem_range] at hx
      rw [show M - (M - x) = x by omega]
  have hneg : ∀ x ∈ B, legendreSym q (ρ + 2 ^ e * (M - x) : ℕ) =
      -legendreSym q (ρ + 2 ^ e * x : ℕ) := by
    intro x hx
    have hxM : x ≤ M := by simp only [hB, mem_filter, mem_range] at hx; omega
    have hc : ((ρ + 2 ^ e * (M - x) : ℕ) : ℤ) % q = (-1 * ((ρ + 2 ^ e * x : ℕ) : ℤ)) % q := by
      rw [Int.emod_eq_emod_iff_emod_sub_eq_zero]
      have : ((ρ + 2 ^ e * (M - x) : ℕ) : ℤ) - (-1 * ((ρ + 2 ^ e * x : ℕ) : ℤ)) =
          ((ρ + ρ + 2 ^ e * M : ℕ) : ℤ) := by push_cast [Nat.cast_sub hxM]; ring
      rw [this]; exact Int.emod_eq_zero_of_dvd (by exact_mod_cast hqn)
    rw [legendreSym.mod, hc, ← legendreSym.mod, legendreSym.mul, hχ]; ring
  have h := hrefl
  rw [sum_congr rfl hneg, sum_neg_distrib] at h
  linarith

end DigitSums

#print axioms DigitSums.prop_chars
#print axioms DigitSums.prop_chars_explicit
#print axioms DigitSums.prop_chars_zero
