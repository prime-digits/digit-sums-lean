import DigitSums.UstarFinal
import DigitSums.FewRunsMoments

/-!
# D5: Theorem M (App. A.2) with Proposition `cor:M`, and Lemma `lem:e2c-moments` of Theorem R⁺

Paper (staged): `notes/round4-2026-11-25/papers-staging/D5-prime-plus-integer/
prime_plus_integer_every_n.tex`.

## Theorem M and Proposition `cor:M` (Appendix `sec:fixed`)

The paper proves Theorem M from the *published* MR15 Theorem 1 by a Baire-category argument
(Proposition `prop:soft`), with ineffective constants. In this project Theorem U* of MU26 is a
Lean theorem (`UstarFinal.thmUstar`), so Propositions B and B′ (`UstarFinal.propB`, `propBp`) are
unconditional, with explicit constants and *better* exponents (`‖2α‖²/20000` and
`1/(88800(R+5))`, against Theorem M's `‖2α‖²/25600` and `1/(133200(R+5))`). The Lean proofs of
Theorem M here go that way: the larger exponent absorbs the extra `(log n)^{4/3}`
(`log_absorb`). The constants `C(α)`, `C(R)` obtained are explicit; the paper's statement is an
existence statement, so this is the paper's Theorem M exactly (with a stronger proof).
Proposition `prop:soft` itself (the category argument) is **not** formalized: no Lean theorem
needs it once Theorem U* is available, and its own inputs (Baire on `ℤ₂^*`, Brun–Titchmarsh)
are not in the project.

* `thmM_i`  — Theorem M (i).
* `thmM_ii` — Theorem M (ii).
* `corM_a_odd`, `corM_a_even`, `corM_b` — Proposition `cor:M` (a) for odd `m`, (a) for even `m`,
  and the first statement of (b), in the `Λ`-weighted form `Σ_{u<n} Λ(u)[…]` with main term
  `ψ(n-1)/m`. The paper states them with `Σ_{p<n} log p` and `θ(n-1)/m`; the two forms differ by
  `ψ - θ` on both sides, which the paper bounds by `1.43√n` (Rosser–Schoenfeld), absorbed into the
  error. That last step is not formalized here. The final statement of (b) (a function
  `R₀(L) → ∞`) is not formalized.

## Lemma `lem:e2c-moments`

* `moments_density` — Lemma `lem:e2c-moments`: Lemma `lem:moments2` (`DigitSums.moments`) with
  the remainder term carrying the density `E P(V)` of the class. Stated, as `moments` is, with
  the raw error terms before the parameters of Theorem R⁺ are inserted.

Theorem R⁺ itself (`thm:e2c-Rplus`) is **not** formalized (see the report B8).
-/

namespace DigitSums.D5Rplus

open Finset Real ArithmeticFunction DigitSums
open scoped Nat

/-! ## An absorption inequality -/

/-- `(log x)^4 x^e ≤ (4/(3δ))^{4/3} (log x)^{8/3} x^{e+δ}` for `x ≥ 1`, `δ > 0`. -/
theorem log_absorb {x δ e : ℝ} (hx : 1 ≤ x) (hδ : 0 < δ) :
    Real.log x ^ 4 * x ^ e ≤
      (4 / (3 * δ)) ^ (4 / 3 : ℝ) * (Real.log x ^ (8 / 3 : ℝ) * x ^ (e + δ)) := by
  have hx0 : 0 < x := by linarith
  set l := Real.log x with hl
  have hl0 : 0 ≤ l := Real.log_nonneg hx
  set ε : ℝ := 3 * δ / 4 with hε
  have hε0 : 0 < ε := by positivity
  have h4 : l ^ 4 = l ^ (8 / 3 : ℝ) * l ^ (4 / 3 : ℝ) := by
    rw [← Real.rpow_add' hl0 (by norm_num), show (8 / 3 : ℝ) + 4 / 3 = ((4 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
  have hlog : l ≤ x ^ ε / ε := Real.log_le_rpow_div hx0.le hε0
  have h43 : l ^ (4 / 3 : ℝ) ≤ (x ^ ε / ε) ^ (4 / 3 : ℝ) :=
    Real.rpow_le_rpow hl0 hlog (by norm_num)
  have hxe : (x ^ ε / ε) ^ (4 / 3 : ℝ) = (4 / (3 * δ)) ^ (4 / 3 : ℝ) * x ^ δ := by
    rw [Real.div_rpow (by positivity) hε0.le, ← Real.rpow_mul hx0.le,
      show ε * (4 / 3) = δ by rw [hε]; ring, div_eq_mul_inv, mul_comm,
      ← Real.inv_rpow hε0.le, show ε⁻¹ = 4 / (3 * δ) by rw [hε]; field_simp]
  have hxed : x ^ (e + δ) = x ^ e * x ^ δ := Real.rpow_add hx0 e δ
  rw [h4, hxed]
  have hA : 0 ≤ l ^ (8 / 3 : ℝ) := Real.rpow_nonneg hl0 _
  have hB : 0 ≤ x ^ e := (Real.rpow_pos_of_pos hx0 e).le
  calc l ^ (8 / 3 : ℝ) * l ^ (4 / 3 : ℝ) * x ^ e
      ≤ l ^ (8 / 3 : ℝ) * ((4 / (3 * δ)) ^ (4 / 3 : ℝ) * x ^ δ) * x ^ e := by
        rw [← hxe]; gcongr
    _ = _ := by ring

/-! ## Theorem M -/

/-- `‖2α‖ > 0` when `2α ∉ ℤ`. -/
theorem dnorm_pos_of_not_int {y : ℝ} (hy : ∀ k : ℤ, y ≠ k) : 0 < dnorm y := by
  unfold dnorm
  rcases (abs_nonneg (y - round y)).lt_or_eq with h | h
  · exact h
  · exfalso; apply hy (round y); have := abs_eq_zero.1 h.symm; linarith

/-- The bound of Proposition B at `x = n - 1`, `ϑ = 0`, `Q = L(n)`, written for `S_n(α)`:
`|S_n(α)| ≤ K_B (log n)^4 n^{1-‖2α‖²/20000}` for `n ≥ 3`. -/
theorem Sn_propB {n : ℕ} (hn3 : 3 ≤ n) (α : ℝ) :
    ‖Sn n α‖ ≤ max (1.02 * (4000 * Real.sqrt 3)) 5 * Real.log n ^ 4 *
      (n : ℝ) ^ (1 - dnorm (2 * α) ^ 2 / 20000) := by
  have hnQ : n < 2 ^ n.size := Nat.lt_size_self n
  have hn3' : (3 : ℝ) ≤ n := by exact_mod_cast hn3
  have hx : (2 : ℝ) ≤ (n : ℝ) - 1 := by linarith
  have hB := propB_explicit UstarFinal.hypUK hx α 0 hnQ
  rw [← Sn_eq_sum (by omega)] at hB
  have hd1 : dnorm (2 * α) ≤ 1 / 2 := abs_sub_round _
  have hd0 : 0 ≤ dnorm (2 * α) := abs_nonneg _
  have he : 0 ≤ 1 - dnorm (2 * α) ^ 2 / 20000 := by nlinarith
  have hC : 0 ≤ max (1.02 * (4000 * Real.sqrt 3)) 5 := le_max_of_le_right (by norm_num)
  exact hB.trans (bound_mono hC (by linarith) (by linarith) he)

/-- **Theorem M (i)** (D5, Appendix `sec:fixed`, statement `thmM` (i)). For every `α` with
`2α ∉ ℤ` there is `C(α)` such that `|S_n(α)| ≤ C(α) (log n)^{8/3} n^{1-‖2α‖²/25600}` for every
`n ≥ 2`. Proved from Proposition B (via Theorem U*, `UstarFinal`), not from `prop:soft`; the
constant is explicit: `C(α) = K_B (4/(3δ))^{4/3}` with `δ = ‖2α‖²(1/20000 - 1/25600)`. -/
theorem thmM_i (α : ℝ) (hα : ∀ k : ℤ, 2 * α ≠ k) :
    ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n →
      ‖Sn n α‖ ≤ C * Real.log n ^ (8 / 3 : ℝ) * (n : ℝ) ^ (1 - dnorm (2 * α) ^ 2 / 25600) := by
  have hd := dnorm_pos_of_not_int hα
  set d := dnorm (2 * α) with hddef
  set δ : ℝ := d ^ 2 * (1 / 20000 - 1 / 25600) with hδ
  have hδ0 : 0 < δ := by rw [hδ]; have : 0 < d ^ 2 := by positivity
                         nlinarith
  set KB := max (1.02 * (4000 * Real.sqrt 3)) 5 with hKB
  have hKB0 : 0 ≤ KB := le_max_of_le_right (by norm_num)
  refine ⟨KB * (4 / (3 * δ)) ^ (4 / 3 : ℝ), fun n hn => ?_⟩
  rcases (show n = 2 ∨ 3 ≤ n by omega) with rfl | hn3
  · rw [Sn_two, norm_zero]
    have : (0 : ℝ) ≤ (4 / (3 * δ)) ^ (4 / 3 : ℝ) := Real.rpow_nonneg (by positivity) _
    have : (0 : ℝ) ≤ Real.log ((2 : ℕ) : ℝ) ^ (8 / 3 : ℝ) :=
      Real.rpow_nonneg (Real.log_nonneg (by norm_num)) _
    positivity
  · have h1 := Sn_propB hn3 α
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have h2 := log_absorb (e := 1 - d ^ 2 / 20000) hn1 hδ0
    have he : 1 - d ^ 2 / 20000 + δ = 1 - d ^ 2 / 25600 := by rw [hδ]; ring
    rw [he] at h2
    calc ‖Sn n α‖ ≤ KB * (Real.log n ^ 4 * (n : ℝ) ^ (1 - d ^ 2 / 20000)) := by
          rw [← mul_assoc]; exact h1
      _ ≤ KB * ((4 / (3 * δ)) ^ (4 / 3 : ℝ) *
            (Real.log n ^ (8 / 3 : ℝ) * (n : ℝ) ^ (1 - d ^ 2 / 25600))) :=
          mul_le_mul_of_nonneg_left h2 hKB0
      _ = _ := by ring

/-- **Theorem M (ii)** (D5, Appendix `sec:fixed`, statement `thmM` (ii)). For every `R ≥ 2` and
`α` with `‖α - 1/2‖ ≤ 0.04` there is `C(α,R)` such that for every `n ≥ 2` with no run longer than
`R` (`NoRun n L(n) R`), `|S_n(α)| ≤ C(α,R) (log n)^{8/3} n^{1-1/(133200(R+5))}`. Proved from
Proposition B′ (via Theorem U*); the constant depends on `R` only:
`C = K (4/(3δ))^{4/3}`, `δ = 1/(266400(R+5))`. -/
theorem thmM_ii (R : ℕ) (_hR : 2 ≤ R) (α : ℝ) (hα : dnorm (α - 1 / 2) ≤ 0.04) :
    ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n → NoRun n n.size R →
      ‖Sn n α‖ ≤ C * Real.log n ^ (8 / 3 : ℝ) * (n : ℝ) ^ (1 - 1 / (133200 * ((R : ℝ) + 5))) := by
  set K := max (max (1.02 * (4000 * Real.sqrt 3)) 5) (1.002 * (4000 * Real.sqrt 3)) with hK
  have hK0 : 0 ≤ K := le_max_of_le_left (le_max_of_le_right (by norm_num))
  have hR5 : (0 : ℝ) < (R : ℝ) + 5 := by positivity
  set δ : ℝ := 1 / (266400 * ((R : ℝ) + 5)) with hδ
  have hδ0 : 0 < δ := by positivity
  refine ⟨K * (4 / (3 * δ)) ^ (4 / 3 : ℝ), fun n hn hrun => ?_⟩
  have h1 := UstarFinal.hypUfam.2 n R hn hrun α hα
  rw [← hK, Real.rpow_zero, mul_one,
    show Real.log n ^ (4 : ℝ) = Real.log n ^ (4 : ℕ) by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]] at h1
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have h2 := log_absorb (e := 1 - 1 / 88800 / ((R : ℝ) + 5)) hn1 hδ0
  have he : 1 - 1 / 88800 / ((R : ℝ) + 5) + δ = 1 - 1 / (133200 * ((R : ℝ) + 5)) := by
    rw [hδ]; field_simp; ring
  rw [he] at h2
  calc ‖Sn n α‖ ≤ K * (Real.log n ^ 4 * (n : ℝ) ^ (1 - 1 / 88800 / ((R : ℝ) + 5))) := by
        rw [← mul_assoc]; exact h1
    _ ≤ K * ((4 / (3 * δ)) ^ (4 / 3 : ℝ) *
          (Real.log n ^ (8 / 3 : ℝ) * (n : ℝ) ^ (1 - 1 / (133200 * ((R : ℝ) + 5))))) :=
        mul_le_mul_of_nonneg_left h2 hK0
    _ = _ := by ring

/-! ## Proposition `cor:M` -/

/-- `D(u) = s(u) - s(n - u)`. -/
def Dn (n u : ℕ) : ℤ := (s u : ℤ) - s (n - u)

/-- `Σ_{u<n} Λ(u) [D(u) ≡ r (mod m)]`. -/
noncomputable def classSum (n m : ℕ) (r : ℤ) : ℝ :=
  ∑ u ∈ range n, Λ u * (if (m : ℤ) ∣ (Dn n u - r) then 1 else 0)

/-- `ψ(n - 1) = Σ_{u<n} Λ(u)`. -/
noncomputable def psiBelow (n : ℕ) : ℝ := ∑ u ∈ range n, Λ u

/-- Detection: `Σ_{u<n} Λ(u)[D(u) ≡ r (m)] = m⁻¹ Σ_{j<m} e(-jr/m) S_n(j/m)`. -/
theorem classSum_eq {m : ℕ} (hm : 0 < m) (n : ℕ) (r : ℤ) :
    (classSum n m r : ℂ) =
      (1 / m : ℂ) * ∑ j ∈ range m, ee (-((j : ℝ) * r / m)) * Sn n ((j : ℝ) / m) := by
  have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hind : ∀ u, ((if (m : ℤ) ∣ (Dn n u - r) then (1 : ℝ) else 0 : ℝ) : ℂ) =
      (1 / m : ℂ) * ∑ j ∈ range m, ee ((j : ℝ) * (((Dn n u - r : ℤ)) : ℝ) / m) := by
    intro u
    rw [sum_ee_div hm]
    split_ifs <;> simp [hmC]
  unfold classSum Sn
  push_cast
  simp_rw [hind]
  rw [mul_sum]
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl (fun j _ => ?_)
  refine sum_congr rfl (fun u _ => ?_)
  have e : ee ((j : ℝ) * (((Dn n u - r : ℤ)) : ℝ) / m) =
      ee (-((j : ℝ) * r / m)) * ee ((j : ℝ) / m * ((s u : ℝ) - s (n - u))) := by
    rw [← ee_add]; congr 1; unfold Dn; push_cast; ring
  rw [e]; ring

/-- `‖a/m‖ ≥ 1/m` when `m ∤ a`. -/
theorem dnorm_ge_inv {m : ℕ} (hm : 0 < m) {a : ℤ} (h : ¬ (m : ℤ) ∣ a) :
    1 / (m : ℝ) ≤ dnorm ((a : ℝ) / m) := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  unfold dnorm
  set k := round ((a : ℝ) / m)
  have hne : a - m * k ≠ 0 := by
    intro h0; apply h; exact ⟨k, by linarith⟩
  have h1 : (1 : ℝ) ≤ |((a - m * k : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hne
  have e : (a : ℝ) / m - k = ((a - m * k : ℤ) : ℝ) / m := by push_cast; field_simp
  rw [e, abs_div, abs_of_pos hmR]
  exact div_le_div_of_nonneg_right h1 hmR.le

/-- Theorem M (i) with the hypothesis `‖2α‖ > 0`. -/
theorem thmM_i' (α : ℝ) (hd : 0 < dnorm (2 * α)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 2 ≤ n →
      ‖Sn n α‖ ≤ C * Real.log n ^ (8 / 3 : ℝ) * (n : ℝ) ^ (1 - dnorm (2 * α) ^ 2 / 25600) := by
  have hα : ∀ k : ℤ, 2 * α ≠ k := by
    intro k hk; rw [hk] at hd; unfold dnorm at hd; simp at hd
  obtain ⟨C, hC⟩ := thmM_i α hα
  refine ⟨|C|, abs_nonneg _, fun n hn => (hC n hn).trans ?_⟩
  have : 0 ≤ Real.log n ^ (8 / 3 : ℝ) * (n : ℝ) ^ (1 - dnorm (2 * α) ^ 2 / 25600) :=
    mul_nonneg (Real.rpow_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))) _)
      (Real.rpow_nonneg (by positivity) _)
  rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_right (le_abs_self C) this

/-- The common estimate behind Proposition `cor:M` (a): a combination
`m⁻¹ Σ_{j<m} c_j S_n(j/m)` with `|c_j| ≤ 2` and `c_j = 0` whenever `m ∣ 2j` is
`O_m(n^{1-1/(25600 m²)} (log n)^{8/3})`. -/
theorem combo_bound {m : ℕ} (hm : 0 < m) (c : ℕ → ℂ) (hc : ∀ j, ‖c j‖ ≤ 2)
    (hc0 : ∀ j < m, (m : ℤ) ∣ 2 * j → c j = 0) :
    ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n →
      ‖(1 / m : ℂ) * ∑ j ∈ range m, c j * Sn n ((j : ℝ) / m)‖ ≤
        C * (n : ℝ) ^ (1 - 1 / (25600 * (m : ℝ) ^ 2)) * Real.log n ^ (8 / 3 : ℝ) := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hex : ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ (¬ (m : ℤ) ∣ 2 * j → ∀ n : ℕ, 2 ≤ n →
      ‖Sn n ((j : ℝ) / m)‖ ≤
        C * Real.log n ^ (8 / 3 : ℝ) * (n : ℝ) ^ (1 - 1 / (25600 * (m : ℝ) ^ 2))) := by
    intro j
    by_cases hj : (m : ℤ) ∣ 2 * j
    · exact ⟨0, le_rfl, fun h => absurd hj h⟩
    · have hd := dnorm_ge_inv hm hj
      have e2 : (((2 * j : ℤ)) : ℝ) / m = 2 * ((j : ℝ) / m) := by push_cast; ring
      rw [e2] at hd
      have hpos : 0 < dnorm (2 * ((j : ℝ) / m)) := lt_of_lt_of_le (by positivity) hd
      obtain ⟨C, hC0, hC⟩ := thmM_i' _ hpos
      refine ⟨C, hC0, fun _ n hn => (hC n hn).trans ?_⟩
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
      have hexp : 1 - dnorm (2 * ((j : ℝ) / m)) ^ 2 / 25600 ≤ 1 - 1 / (25600 * (m : ℝ) ^ 2) := by
        have h1 : (1 / (m : ℝ)) ^ 2 ≤ dnorm (2 * ((j : ℝ) / m)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hd 2
        have : 1 / (25600 * (m : ℝ) ^ 2) = (1 / (m : ℝ)) ^ 2 / 25600 := by field_simp
        rw [this]; linarith
      have := Real.rpow_le_rpow_of_exponent_le hn1 hexp
      have hL : 0 ≤ Real.log n ^ (8 / 3 : ℝ) := Real.rpow_nonneg (Real.log_nonneg hn1) _
      gcongr
  choose Cf hCf0 hCf using hex
  refine ⟨∑ j ∈ range m, 2 * Cf j, fun n hn => ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  set P : ℝ := Real.log n ^ (8 / 3 : ℝ) * (n : ℝ) ^ (1 - 1 / (25600 * (m : ℝ) ^ 2)) with hP
  have hP0 : 0 ≤ P := mul_nonneg (Real.rpow_nonneg (Real.log_nonneg hn1) _)
    (Real.rpow_nonneg (by positivity) _)
  have hterm : ∀ j ∈ range m, ‖c j * Sn n ((j : ℝ) / m)‖ ≤ 2 * Cf j * P := by
    intro j hjm
    rw [norm_mul]
    by_cases hj : (m : ℤ) ∣ 2 * j
    · rw [hc0 j (mem_range.1 hjm) hj, norm_zero, zero_mul]; have := hCf0 j; positivity
    · have h1 := hCf j hj n hn
      rw [hP, ← mul_assoc]
      calc ‖c j‖ * ‖Sn n ((j : ℝ) / m)‖ ≤ 2 * (Cf j * Real.log n ^ (8 / 3 : ℝ) *
            (n : ℝ) ^ (1 - 1 / (25600 * (m : ℝ) ^ 2))) :=
            mul_le_mul (hc j) h1 (norm_nonneg _) (by norm_num)
        _ = _ := by ring
  have hsum : ‖∑ j ∈ range m, c j * Sn n ((j : ℝ) / m)‖ ≤ (∑ j ∈ range m, 2 * Cf j) * P := by
    rw [sum_mul]; exact (norm_sum_le _ _).trans (sum_le_sum hterm)
  have hm1 : ‖(1 / m : ℂ)‖ ≤ 1 := by
    rw [norm_div, norm_one, Complex.norm_natCast]
    exact div_le_one_of_le₀ (by exact_mod_cast hm) hmR.le
  have hS0 : 0 ≤ (∑ j ∈ range m, 2 * Cf j) * P :=
    mul_nonneg (sum_nonneg fun j _ => by have := hCf0 j; positivity) hP0
  rw [norm_mul]
  calc ‖(1 / m : ℂ)‖ * ‖∑ j ∈ range m, c j * Sn n ((j : ℝ) / m)‖
      ≤ 1 * ((∑ j ∈ range m, 2 * Cf j) * P) := mul_le_mul hm1 hsum (norm_nonneg _) zero_le_one
    _ = _ := by rw [hP]; ring

/-- `S_n(0) = ψ(n - 1)`. -/
theorem Sn_zero (n : ℕ) : Sn n 0 = (psiBelow n : ℂ) := by
  unfold Sn psiBelow; push_cast; simp

/-- Split off `j = 0`: `classSum - ψ(n-1)/m = m⁻¹ Σ_{j<m} c_j S_n(j/m)` with `c_0 = 0` and
`c_j = e(-jr/m)` otherwise. -/
theorem classSum_sub {m : ℕ} (hm : 0 < m) (n : ℕ) (r : ℤ) :
    ((classSum n m r - psiBelow n / m : ℝ) : ℂ) =
      (1 / m : ℂ) * ∑ j ∈ range m,
        (if j = 0 then 0 else ee (-((j : ℝ) * r / m))) * Sn n ((j : ℝ) / m) := by
  have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hsplit : ∀ j : ℕ, ee (-((j : ℝ) * r / m)) * Sn n ((j : ℝ) / m) =
      (if j = 0 then 0 else ee (-((j : ℝ) * r / m))) * Sn n ((j : ℝ) / m) +
        (if j = 0 then (psiBelow n : ℂ) else 0) := by
    intro j
    split_ifs with h
    · subst h; simp [Sn_zero]
    · ring
  push_cast
  rw [classSum_eq hm, sum_congr rfl (fun j _ => hsplit j), sum_add_distrib,
    sum_ite_eq' (range m) 0 (fun _ => (psiBelow n : ℂ)), if_pos (mem_range.2 hm)]
  ring

/-- **Proposition `cor:M` (a), odd `m`** (D5, Appendix `sec:fixed`, label `cor:M`), in the
`Λ`-weighted form: for odd `m ≥ 3` and `r ∈ ℤ` there is `C` with
`|Σ_{u<n} Λ(u)[D(u) ≡ r (m)] - ψ(n-1)/m| ≤ C n^{1-1/(25600m²)} (log n)^{8/3}` for all `n ≥ 2`.
(The paper's form with `Σ_{p<n} log p` and `θ(n-1)` differs by `ψ - θ`, not treated here.) -/
theorem corM_a_odd {m : ℕ} (hm3 : 3 ≤ m) (hodd : Odd m) (r : ℤ) :
    ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n →
      |classSum n m r - psiBelow n / m| ≤
        C * (n : ℝ) ^ (1 - 1 / (25600 * (m : ℝ) ^ 2)) * Real.log n ^ (8 / 3 : ℝ) := by
  have hm : 0 < m := by omega
  set c : ℕ → ℂ := fun j => if j = 0 then 0 else ee (-((j : ℝ) * r / m)) with hc
  have hc2 : ∀ j, ‖c j‖ ≤ 2 := by
    intro j; rw [hc]; dsimp only; split_ifs
    · simp
    · rw [norm_ee]; norm_num
  have hc0 : ∀ j < m, (m : ℤ) ∣ 2 * j → c j = 0 := by
    intro j hjm hj
    rw [hc]; dsimp only
    rcases Nat.eq_zero_or_pos j with h0 | hjpos
    · rw [if_pos h0]
    · exfalso
      obtain ⟨t, ht⟩ := hodd
      obtain ⟨k, hk⟩ := hj
      have htz : (m : ℤ) = 2 * t + 1 := by exact_mod_cast ht
      have hq : (j : ℤ) = m * (j - t * k) := by
        rw [htz] at hk ⊢; linear_combination (-(t : ℤ)) * hk
      have hj0 : (0 : ℤ) < j := by exact_mod_cast hjpos
      have hjm' : (j : ℤ) < m := by exact_mod_cast hjm
      have hm0 : (0 : ℤ) < m := by exact_mod_cast hm
      rcases le_or_gt ((j : ℤ) - t * k) 0 with h1 | h1
      · nlinarith
      · nlinarith
  obtain ⟨C, hC⟩ := combo_bound hm c hc2 hc0
  refine ⟨C, fun n hn => ?_⟩
  have e := classSum_sub hm n r
  calc |classSum n m r - psiBelow n / m| = ‖((classSum n m r - psiBelow n / m : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs]
    _ = _ := by rw [e]
    _ ≤ _ := hC n hn

/-- **Proposition `cor:M` (a), even `m`** (D5, label `cor:M`), `Λ`-weighted form: for even
`m ≥ 4` and `r ∈ ℤ`, the sums for the classes `r` and `r + 2` differ by
`O_m(n^{1-1/(25600m²)} (log n)^{8/3})`. -/
theorem corM_a_even {m : ℕ} (hm4 : 4 ≤ m) (_heven : Even m) (r : ℤ) :
    ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n →
      |classSum n m r - classSum n m (r + 2)| ≤
        C * (n : ℝ) ^ (1 - 1 / (25600 * (m : ℝ) ^ 2)) * Real.log n ^ (8 / 3 : ℝ) := by
  have hm : 0 < m := by omega
  have hmR : (m : ℝ) ≠ 0 := by positivity
  set c : ℕ → ℂ := fun j => ee (-((j : ℝ) * r / m)) - ee (-((j : ℝ) * ((r + 2 : ℤ) : ℝ) / m))
    with hc
  have hc2 : ∀ j, ‖c j‖ ≤ 2 := by
    intro j; rw [hc]; dsimp only
    refine (norm_sub_le _ _).trans ?_
    rw [norm_ee, norm_ee]; norm_num
  have hc0 : ∀ j < m, (m : ℤ) ∣ 2 * j → c j = 0 := by
    intro j _ hj
    obtain ⟨k, hk⟩ := hj
    rw [hc]; dsimp only
    have e : -((j : ℝ) * ((r + 2 : ℤ) : ℝ) / m) = -((j : ℝ) * r / m) + ((-k : ℤ) : ℝ) := by
      have hk' : (2 : ℝ) * j = m * k := by exact_mod_cast hk
      push_cast
      field_simp
      linear_combination (-1) * hk'
    rw [e, ee_add, (ee_eq_one_iff _).2 ⟨-k, rfl⟩, mul_one, sub_self]
  obtain ⟨C, hC⟩ := combo_bound hm c hc2 hc0
  refine ⟨C, fun n hn => ?_⟩
  have e : ((classSum n m r - classSum n m (r + 2) : ℝ) : ℂ) =
      (1 / m : ℂ) * ∑ j ∈ range m, c j * Sn n ((j : ℝ) / m) := by
    push_cast
    rw [classSum_eq hm, classSum_eq hm, ← mul_sub, ← sum_sub_distrib]
    congr 1
    refine sum_congr rfl (fun j _ => ?_)
    rw [hc]; push_cast; ring
  calc |classSum n m r - classSum n m (r + 2)| =
        ‖((classSum n m r - classSum n m (r + 2) : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs]
    _ = _ := by rw [e]
    _ ≤ _ := hC n hn

/-- **Proposition `cor:M` (b)**, first statement (D5, label `cor:M`), `Λ`-weighted form: for
`R ≥ 2` there is `C` such that for every `n ≥ 2` with no run longer than `R`,
`|Σ_{u<n} Λ(u)[D(u) even] - ψ(n-1)/2| ≤ C n^{1-1/(133200(R+5))} (log n)^{8/3}`. -/
theorem corM_b (R : ℕ) (hR : 2 ≤ R) :
    ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n → NoRun n n.size R →
      |classSum n 2 0 - psiBelow n / 2| ≤
        C * (n : ℝ) ^ (1 - 1 / (133200 * ((R : ℝ) + 5))) * Real.log n ^ (8 / 3 : ℝ) := by
  have hα : dnorm ((1 : ℝ) / 2 - 1 / 2) ≤ 0.04 := by
    rw [sub_self]; unfold dnorm; norm_num
  obtain ⟨C, hC⟩ := thmM_ii R hR (1 / 2) hα
  refine ⟨|C|, fun n hn hrun => ?_⟩
  have e := classSum_sub (m := 2) (by norm_num) n 0
  simp only [sum_range_succ, sum_range_zero, Nat.cast_ofNat] at e
  norm_num at e
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hP : 0 ≤ Real.log n ^ (8 / 3 : ℝ) * (n : ℝ) ^ (1 - 1 / (133200 * ((R : ℝ) + 5))) :=
    mul_nonneg (Real.rpow_nonneg (Real.log_nonneg hn1) _) (Real.rpow_nonneg (by positivity) _)
  calc |classSum n 2 0 - psiBelow n / 2| = ‖((classSum n 2 0 - psiBelow n / 2 : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs]
    _ = (1 / 2) * ‖Sn n (1 / 2)‖ := by
        push_cast at e ⊢; rw [e, norm_mul]; norm_num
    _ ≤ (1 / 2) * (|C| * Real.log n ^ (8 / 3 : ℝ) *
          (n : ℝ) ^ (1 - 1 / (133200 * ((R : ℝ) + 5)))) := by
        gcongr
        refine (hC n hn hrun).trans ?_
        rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_right (le_abs_self C) hP
    _ ≤ _ := by
        have : 0 ≤ |C| * (Real.log n ^ (8 / 3 : ℝ) *
            (n : ℝ) ^ (1 - 1 / (133200 * ((R : ℝ) + 5)))) := mul_nonneg (abs_nonneg _) hP
        nlinarith

/-! ## Lemma `lem:e2c-moments` -/

/-- Under `V`, `E[P(V) e^{tY′(V)}] = E P(V) · cosh(t/2)^{|I|}` when `P` is a product over positions
disjoint from `I` (independence of the digits). -/
theorem EVr_P_exp_Y {lam0 : ℕ} (hlam : 1 ≤ lam0) {I SP : Finset ℕ} (hI : I ⊆ Ico 1 lam0)
    (hSP : SP ⊆ Ico 1 lam0) (hdisj : Disjoint SP I) (p : ℕ → ℕ → ℝ) (t : ℝ) :
    EVr lam0 (fun u => (∏ j ∈ SP, p j (bit u j)) * Real.exp (t * ∑ j ∈ I, ((bit u j : ℝ) - 1 / 2))) =
      EVr lam0 (fun u => ∏ j ∈ SP, p j (bit u j)) * Real.cosh (t / 2) ^ I.card := by
  classical
  set g : ℕ → ℕ → ℝ := fun j b => if j ∈ SP then p j b else Real.exp (t * ((b : ℝ) - 1 / 2))
    with hg
  have hfun : (fun u => (∏ j ∈ SP, p j (bit u j)) *
      Real.exp (t * ∑ j ∈ I, ((bit u j : ℝ) - 1 / 2))) = fun u => ∏ j ∈ SP ∪ I, g j (bit u j) := by
    funext u
    rw [prod_union hdisj, mul_sum, Real.exp_sum]
    congr 1
    · refine prod_congr rfl fun j hj => ?_
      rw [hg]; dsimp only; rw [if_pos hj]
    · refine prod_congr rfl fun j hj => ?_
      rw [hg]; dsimp only; rw [if_neg (disjoint_right.1 hdisj hj)]
  rw [hfun, EVr_prod hlam (union_subset hSP hI), prod_union hdisj, EVr_prod hlam hSP]
  congr 1
  · refine prod_congr rfl fun j hj => ?_
    rw [hg]; dsimp only; rw [if_pos hj, if_pos hj]
  · rw [← prod_const]
    refine prod_congr rfl fun j hj => ?_
    rw [hg]; dsimp only
    rw [if_neg (disjoint_right.1 hdisj hj), if_neg (disjoint_right.1 hdisj hj), Real.cosh_eq]
    push_cast
    rw [add_comm]
    congr 3 <;> ring

/-- The `2K`-th moment with the class weight: `E[P(V) Y′(V)^{2K}] ≤ 2(2K)! t^{-2K}
cosh(t/2)^{|I|} E P(V)` (the change in Step 3 of Lemma `lem:e2c-moments`). -/
theorem EVr_P_Y_pow {lam0 : ℕ} (hlam : 1 ≤ lam0) {I SP : Finset ℕ} (hI : I ⊆ Ico 1 lam0)
    (hSP : SP ⊆ Ico 1 lam0) (hdisj : Disjoint SP I) (p : ℕ → ℕ → ℝ) (hp0 : ∀ j b, 0 ≤ p j b)
    {t : ℝ} (ht : 0 < t) (K : ℕ) :
    EVr lam0 (fun u => (∏ j ∈ SP, p j (bit u j)) * (∑ j ∈ I, ((bit u j : ℝ) - 1 / 2)) ^ (2 * K)) ≤
      2 * ((2 * K)! / t ^ (2 * K)) * Real.cosh (t / 2) ^ I.card *
        EVr lam0 (fun u => ∏ j ∈ SP, p j (bit u j)) := by
  set P : ℕ → ℝ := fun u => ∏ j ∈ SP, p j (bit u j) with hP
  set Y : ℕ → ℝ := fun u => ∑ j ∈ I, ((bit u j : ℝ) - 1 / 2) with hY
  have hP0 : ∀ u, 0 ≤ P u := fun u => prod_nonneg fun j _ => hp0 j _
  calc EVr lam0 (fun u => P u * Y u ^ (2 * K))
      ≤ EVr lam0 (fun u => (2 * K)! / t ^ (2 * K) *
          (P u * Real.exp (t * Y u) + P u * Real.exp (-t * Y u))) :=
        EVr_mono fun u => by
          have h := pow_le_exp_add (Y u) t ht K
          rw [← mul_add, neg_mul]
          calc P u * Y u ^ (2 * K) ≤ P u * ((2 * K)! / t ^ (2 * K) *
                (Real.exp (t * Y u) + Real.exp (-(t * Y u)))) :=
                mul_le_mul_of_nonneg_left h (hP0 u)
            _ = _ := by ring
    _ = (2 * K)! / t ^ (2 * K) * (EVr lam0 (fun u => P u * Real.exp (t * Y u)) +
          EVr lam0 (fun u => P u * Real.exp (-t * Y u))) := by
        rw [EVr_mul_const, EVr_add]
    _ = _ := by
        rw [hY, hP, EVr_P_exp_Y hlam hI hSP hdisj p t, EVr_P_exp_Y hlam hI hSP hdisj p (-t),
          show -t / 2 = -(t / 2) by ring, Real.cosh_neg]
        ring

/-- **Lemma `lem:e2c-moments`** (D5 §11.8, label `lem:e2c-moments`; Lemma `lem:moments2` with the
density of the class). Hypotheses as in `DigitSums.moments`: the transfer property for the
interval `J = (y, x]` with bound `B`, `Y′ = Σ_{j ∈ I}(ε_j - 1/2)`, `P = Π_{j ∈ S_P} p_j(ε_j)` with
`0 ≤ p_j ≤ 1`, `I, S_P ⊆ [1, λ₀)` disjoint, `P` of Fourier norm `M_P`. Then
`|Σ_J Λ P e(θY′) - ψ(J) E P(V) cos(πθ)^{|I|}|` is at most the two transfer terms of `moments`
plus `4 ψ(J) E P(V) (2π|θ|/t)^{2K} cosh(t/2)^{|I|}`: the remainder term now carries the factor
`E P(V)`, as in the paper. With the paper's parameters (`t² = 8K/ℓ′`, `K ≥ e²π²η₁²ℓ′`,
`K ≥ 3 ln L`) the last term is the paper's `4 L^{-3} ψ(J) E P(V)` and the first two are at most
`3 K Z^{2K} M_P B₃`; that parameter step is the same as for `moments` and is not repeated here.
In the paper `P` may be any `[0,1]`-valued function of the digits outside `I'`; here, as in
`moments`, it is a product of one-digit factors (which covers the pattern indicators used). -/
theorem moments_density {lam0 : ℕ} (hlam : 1 ≤ lam0) {y x : ℕ} {B : ℝ}
    (hT : ∀ (F : ℕ → ℂ) (M : ℝ), HasExp (2 ^ lam0) F M →
      ‖∑ u ∈ Ioc y x, (Λ u : ℂ) * F u - (psiJ y x : ℂ) * EV lam0 F‖ ≤ M * B)
    (hB : 0 ≤ B) {I SP : Finset ℕ} (hI : I ⊆ Ico 1 lam0) (hSP : SP ⊆ Ico 1 lam0)
    (hdisj : Disjoint SP I) (p : ℕ → ℕ → ℝ) (hp0 : ∀ j b, 0 ≤ p j b) (hp1 : ∀ j b, p j b ≤ 1)
    {MP : ℝ} (hMP : HasExp (2 ^ lam0) (fun u => ((∏ j ∈ SP, p j (bit u j) : ℝ) : ℂ)) MP)
    (θ : ℝ) {t : ℝ} (ht : 0 < t) (K : ℕ) :
    ‖∑ u ∈ Ioc y x, (Λ u : ℂ) * (((∏ j ∈ SP, p j (bit u j) : ℝ) : ℂ) *
        ee (θ * ∑ j ∈ I, ((bit u j : ℝ) - 1 / 2))) -
      (psiJ y x : ℂ) * ((EVr lam0 (fun u => ∏ j ∈ SP, p j (bit u j)) : ℂ) *
        (Real.cos (Real.pi * θ) : ℂ) ^ I.card)‖ ≤
      MP * (∑ k ∈ range (2 * K), (2 * Real.pi * |θ| * (I.card * (lam0 + 2))) ^ k / k !) * B +
      MP * ((2 * Real.pi * |θ| * (I.card * (lam0 + 2))) ^ (2 * K) / (2 * K)!) * B +
      4 * psiJ y x * EVr lam0 (fun u => ∏ j ∈ SP, p j (bit u j)) *
        ((2 * Real.pi * |θ| / t) ^ (2 * K) * Real.cosh (t / 2) ^ I.card) := by
  set P : ℕ → ℝ := fun u => ∏ j ∈ SP, p j (bit u j) with hPdef
  set Y : ℕ → ℝ := fun u => ∑ j ∈ I, ((bit u j : ℝ) - 1 / 2) with hYdef
  set A : ℝ := I.card * (lam0 + 2) with hA
  have hN : 0 < 2 ^ lam0 := by positivity
  have hA0 : 0 ≤ A := by positivity
  have hP0 : ∀ u, 0 ≤ P u := fun u => prod_nonneg fun j _ => hp0 j _
  have hP1 : ∀ u, P u ≤ 1 := fun u => prod_le_one₀ (fun j _ => hp0 j _) (fun j _ => hp1 j _)
  have hψ := psiJ_nonneg y x
  have hYexp : HasExp (2 ^ lam0) (fun u => (Y u : ℂ)) A :=
    (hasExp_Y hI).congr fun u => by rw [hYdef]; push_cast; rfl
  -- the Taylor polynomial
  set c : ℕ → ℂ := fun k => (2 * Real.pi * Complex.I) ^ k / (k ! : ℂ) with hc
  have hcn : ∀ k, ‖c k‖ = (2 * Real.pi) ^ k / k ! := by
    intro k
    rw [hc]; dsimp only
    rw [norm_div, norm_pow, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_natCast]
    have : ‖(2 : ℂ)‖ = 2 := by simp
    rw [this, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  set Tf : ℕ → ℂ := fun u => (P u : ℂ) * ∑ k ∈ range (2 * K), c k * ((θ : ℂ) * Y u) ^ k with hTf
  have hTexp : HasExp (2 ^ lam0) Tf
      (MP * ∑ k ∈ range (2 * K), (2 * Real.pi * |θ| * A) ^ k / k !) := by
    have hXi : HasExp (2 ^ lam0) (fun u => (θ : ℂ) * Y u) (|θ| * A) := by
      have := hYexp.smul (θ : ℂ)
      rwa [Complex.norm_real, Real.norm_eq_abs] at this
    have hsum := HasExp.sum hN (range (2 * K)) (fun k u => c k * ((θ : ℂ) * Y u) ^ k)
      (fun k => ‖c k‖ * (|θ| * A) ^ k) (fun k _ => (hXi.pow hN k).smul (c k))
    have := hMP.mul hN hsum
    refine (this.congr fun u => rfl).mono (le_of_eq ?_)
    congr 1
    refine sum_congr rfl fun k _ => ?_
    rw [hcn, show 2 * Real.pi * |θ| * A = (2 * Real.pi) * (|θ| * A) by ring, mul_pow]
    ring
  set Rf : ℕ → ℂ := fun u => (P u : ℂ) * taylorRem (2 * K) (2 * Real.pi * (θ * Y u)) with hRf
  have hsplit : ∀ u, (P u : ℂ) * ee (θ * Y u) = Tf u + Rf u := by
    intro u
    rw [hTf, hRf]; dsimp only
    rw [← mul_add]
    congr 1
    unfold taylorRem ee
    have e1 : ∀ k ∈ range (2 * K), c k * ((θ : ℂ) * Y u) ^ k =
        (Complex.I * ((2 * Real.pi * (θ * Y u) : ℝ) : ℂ)) ^ k / (k ! : ℂ) := by
      intro k _
      rw [hc]; dsimp only; push_cast; ring
    rw [sum_congr rfl e1]
    push_cast
    ring_nf
  -- the decomposition
  have hEVsplit : EV lam0 (fun u => (P u : ℂ) * ee (θ * Y u)) = EV lam0 Tf + EV lam0 Rf := by
    rw [← EV_add]; congr 1; funext u; exact hsplit u
  have hmodel : EV lam0 (fun u => (P u : ℂ) * ee (θ * Y u)) =
      (EVr lam0 P : ℂ) * (Real.cos (Real.pi * θ) : ℂ) ^ I.card := EV_model hlam hI hSP hdisj p θ
  have hsumsplit : ∑ u ∈ Ioc y x, (Λ u : ℂ) * ((P u : ℂ) * ee (θ * Y u)) =
      ∑ u ∈ Ioc y x, (Λ u : ℂ) * Tf u + ∑ u ∈ Ioc y x, (Λ u : ℂ) * Rf u := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun u _ => by rw [hsplit u]; ring
  rw [hsumsplit, ← hmodel, hEVsplit]
  rw [show ∑ u ∈ Ioc y x, (Λ u : ℂ) * Tf u + ∑ u ∈ Ioc y x, (Λ u : ℂ) * Rf u -
      (psiJ y x : ℂ) * (EV lam0 Tf + EV lam0 Rf) =
      (∑ u ∈ Ioc y x, (Λ u : ℂ) * Tf u - (psiJ y x : ℂ) * EV lam0 Tf) +
        ∑ u ∈ Ioc y x, (Λ u : ℂ) * Rf u - (psiJ y x : ℂ) * EV lam0 Rf by ring]
  -- the pieces
  set cK : ℝ := (2 * Real.pi * |θ|) ^ (2 * K) / (2 * K)! with hcK
  have hcK0 : 0 ≤ cK := by positivity
  have hRfu : ∀ u, ‖Rf u‖ ≤ cK * (P u * Y u ^ (2 * K)) := by
    intro u
    rw [hRf]; dsimp only
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hP0 u)]
    have h := taylor_cexp (2 * K) (2 * Real.pi * (θ * Y u))
    have hpow : |2 * Real.pi * (θ * Y u)| ^ (2 * K) = (2 * Real.pi * |θ|) ^ (2 * K) * Y u ^ (2 * K) := by
      rw [show 2 * Real.pi * (θ * Y u) = (2 * Real.pi * θ) * Y u by ring, abs_mul, abs_mul,
        abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi), mul_pow, pow_mul |Y u|, sq_abs,
        ← pow_mul]
    rw [hpow] at h
    calc P u * ‖taylorRem (2 * K) (2 * Real.pi * (θ * Y u))‖
        ≤ P u * ((2 * Real.pi * |θ|) ^ (2 * K) * Y u ^ (2 * K) / (2 * K)!) :=
          mul_le_mul_of_nonneg_left h (hP0 u)
      _ = cK * (P u * Y u ^ (2 * K)) := by rw [hcK]; ring
  -- the moment `Σ_J Λ P Y^{2K}` through the transfer
  have hGexp : HasExp (2 ^ lam0) (fun u => ((P u * Y u ^ (2 * K) : ℝ) : ℂ)) (MP * A ^ (2 * K)) :=
    (hMP.mul hN (hYexp.pow hN (2 * K))).congr fun u => by simp only [hPdef]; push_cast; ring
  have hGT := hT _ _ hGexp
  rw [EV_ofReal] at hGT
  have hGreal : ∑ u ∈ Ioc y x, Λ u * (P u * Y u ^ (2 * K)) ≤
      psiJ y x * EVr lam0 (fun u => P u * Y u ^ (2 * K)) + MP * A ^ (2 * K) * B := by
    have : ∑ u ∈ Ioc y x, (Λ u : ℂ) * ((P u * Y u ^ (2 * K) : ℝ) : ℂ) -
        (psiJ y x : ℂ) * (EVr lam0 (fun u => P u * Y u ^ (2 * K)) : ℂ) =
        ((∑ u ∈ Ioc y x, Λ u * (P u * Y u ^ (2 * K)) -
          psiJ y x * EVr lam0 (fun u => P u * Y u ^ (2 * K)) : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.norm_real, Real.norm_eq_abs] at hGT
    linarith [le_abs_self (∑ u ∈ Ioc y x, Λ u * (P u * Y u ^ (2 * K)) -
      psiJ y x * EVr lam0 (fun u => P u * Y u ^ (2 * K)))]
  have hEY : EVr lam0 (fun u => P u * Y u ^ (2 * K)) ≤
      2 * ((2 * K)! / t ^ (2 * K)) * Real.cosh (t / 2) ^ I.card * EVr lam0 P :=
    EVr_P_Y_pow hlam hI hSP hdisj p hp0 ht K
  have hR1 : ‖∑ u ∈ Ioc y x, (Λ u : ℂ) * Rf u‖ ≤
      cK * (psiJ y x * EVr lam0 (fun u => P u * Y u ^ (2 * K)) + MP * A ^ (2 * K) * B) := by
    calc ‖∑ u ∈ Ioc y x, (Λ u : ℂ) * Rf u‖ ≤ ∑ u ∈ Ioc y x, ‖(Λ u : ℂ) * Rf u‖ := norm_sum_le _ _
      _ ≤ ∑ u ∈ Ioc y x, cK * (Λ u * (P u * Y u ^ (2 * K))) := by
          apply sum_le_sum; intro u _
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg vonMangoldt_nonneg]
          calc Λ u * ‖Rf u‖ ≤ Λ u * (cK * (P u * Y u ^ (2 * K))) :=
                mul_le_mul_of_nonneg_left (hRfu u) vonMangoldt_nonneg
            _ = _ := by ring
      _ = cK * ∑ u ∈ Ioc y x, Λ u * (P u * Y u ^ (2 * K)) := by rw [mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left hGreal hcK0
  have hR2 : ‖(psiJ y x : ℂ) * EV lam0 Rf‖ ≤
      cK * (psiJ y x * EVr lam0 (fun u => P u * Y u ^ (2 * K))) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hψ]
    calc psiJ y x * ‖EV lam0 Rf‖ ≤ psiJ y x * EVr lam0 (fun u => ‖Rf u‖) :=
          mul_le_mul_of_nonneg_left (norm_EV_le _ _) hψ
      _ ≤ psiJ y x * EVr lam0 (fun u => cK * (P u * Y u ^ (2 * K))) :=
          mul_le_mul_of_nonneg_left (EVr_mono hRfu) hψ
      _ = _ := by rw [EVr_mul_const]; ring
  have hT1 := hT Tf _ hTexp
  have hfin : cK * ((2 * K)! / t ^ (2 * K)) = (2 * Real.pi * |θ| / t) ^ (2 * K) := by
    rw [hcK, div_pow]
    have : ((2 * K)! : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    field_simp
  have hfin2 : cK * A ^ (2 * K) = (2 * Real.pi * |θ| * A) ^ (2 * K) / (2 * K)! := by
    rw [hcK, mul_pow]; ring
  calc ‖(∑ u ∈ Ioc y x, (Λ u : ℂ) * Tf u - (psiJ y x : ℂ) * EV lam0 Tf) +
        ∑ u ∈ Ioc y x, (Λ u : ℂ) * Rf u - (psiJ y x : ℂ) * EV lam0 Rf‖
      ≤ ‖∑ u ∈ Ioc y x, (Λ u : ℂ) * Tf u - (psiJ y x : ℂ) * EV lam0 Tf‖ +
          ‖∑ u ∈ Ioc y x, (Λ u : ℂ) * Rf u‖ + ‖(psiJ y x : ℂ) * EV lam0 Rf‖ := by
        refine (norm_sub_le _ _).trans ?_
        gcongr
        exact norm_add_le _ _
    _ ≤ MP * (∑ k ∈ range (2 * K), (2 * Real.pi * |θ| * A) ^ k / k !) * B +
          cK * (psiJ y x * EVr lam0 (fun u => P u * Y u ^ (2 * K)) + MP * A ^ (2 * K) * B) +
          cK * (psiJ y x * EVr lam0 (fun u => P u * Y u ^ (2 * K))) := by
        gcongr
    _ = MP * (∑ k ∈ range (2 * K), (2 * Real.pi * |θ| * A) ^ k / k !) * B +
          MP * (cK * A ^ (2 * K)) * B +
          2 * psiJ y x * (cK * EVr lam0 (fun u => P u * Y u ^ (2 * K))) := by ring
    _ ≤ MP * (∑ k ∈ range (2 * K), (2 * Real.pi * |θ| * A) ^ k / k !) * B +
          MP * (cK * A ^ (2 * K)) * B +
          2 * psiJ y x * (cK * (2 * ((2 * K)! / t ^ (2 * K)) * Real.cosh (t / 2) ^ I.card *
            EVr lam0 P)) := by
        gcongr
    _ = _ := by
        rw [hfin2]
        have : cK * (2 * ((2 * K)! / t ^ (2 * K)) * Real.cosh (t / 2) ^ I.card * EVr lam0 P) =
            2 * ((cK * ((2 * K)! / t ^ (2 * K))) * Real.cosh (t / 2) ^ I.card) * EVr lam0 P := by
          ring
        rw [this, hfin]
        ring


end DigitSums.D5Rplus

#print axioms DigitSums.D5Rplus.log_absorb
#print axioms DigitSums.D5Rplus.thmM_i
#print axioms DigitSums.D5Rplus.thmM_ii
#print axioms DigitSums.D5Rplus.classSum_eq
#print axioms DigitSums.D5Rplus.corM_a_odd
#print axioms DigitSums.D5Rplus.corM_a_even
#print axioms DigitSums.D5Rplus.corM_b
#print axioms DigitSums.D5Rplus.EVr_P_Y_pow
#print axioms DigitSums.D5Rplus.moments_density
