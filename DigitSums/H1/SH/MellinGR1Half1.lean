import DigitSums.H1.SH.MellinGR1L2
import DigitSums.H1.SH.FixedTwistLS

/-!
# Q13277, part 1: `psi_parseval` and the exponents of the `κ/2` chain

`psi_parseval`: Parseval on `(ℤ/sℤ)ˣ`: for `|f| ≤ 1`, `ĉ_ψ = φ(s)⁻¹ ∑_{(n,s)=1} f(n) ψ̄(n)` has
`∑_ψ |ĉ_ψ|² = φ(s)⁻¹ ∑ |f|² ≤ 1`.
`typeII_exponents_half`: the four exponents `1-ρ, 3/4+κ/2, 1-u/2, 1/2+θ+κ/2` of the summed Type II
bound are all `< 1` for `κ < min(1-2θ, 1/2)`; `paper_region_covered`: the paper range
`κ < min (1-2θ) (1/3)` is contained in it (replaces `paper_region_not_covered`).
-/
open Finset Complex
noncomputable section
namespace DigitSums.H1.SH.R1Half

/-- **`psi_parseval`** (Paper 1, `lem:fixed-twist-ls` weight; Q13265 Lemma 2). -/
theorem psi_parseval (s : ℕ) [NeZero s] (f : ZMod s → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1) :
    ∑ ψ : DirichletCharacter ℂ s,
      ‖(1 / (s.totient : ℂ)) * ∑ n ∈ univ.filter (fun n : ZMod s => IsUnit n), f n * (starRingEnd ℂ) (ψ n)‖ ^ 2
      = (1 / (s.totient : ℝ)) * ∑ n ∈ univ.filter (fun n : ZMod s => IsUnit n), ‖f n‖ ^ 2 := by
  have hφ : (0 : ℝ) < s.totient := by exact_mod_cast Nat.totient_pos.2 (Nat.pos_of_ne_zero (NeZero.ne s))
  have key := FixedTwist.orth_sum s (fun a => (starRingEnd ℂ) (f a))
  have e1 : ∀ ψ : DirichletCharacter ℂ s,
      ‖(1 / (s.totient : ℂ)) * ∑ n ∈ univ.filter (fun n : ZMod s => IsUnit n), f n * (starRingEnd ℂ) (ψ n)‖
        = (1 / (s.totient : ℝ)) * ‖∑ a, ψ a * (starRingEnd ℂ) (f a)‖ := by
    intro ψ
    have h1 : ∑ n ∈ univ.filter (fun n : ZMod s => IsUnit n), f n * (starRingEnd ℂ) (ψ n)
        = (starRingEnd ℂ) (∑ a, ψ a * (starRingEnd ℂ) (f a)) := by
      rw [map_sum, ← Finset.sum_filter_add_sum_filter_not univ (fun n : ZMod s => IsUnit n)]
      have h0 : ∑ n ∈ univ.filter (fun n : ZMod s => ¬ IsUnit n), (starRingEnd ℂ) (ψ n * (starRingEnd ℂ) (f n)) = 0 := by
        apply Finset.sum_eq_zero
        intro n hn
        have : ψ n = 0 := MulChar.map_nonunit ψ (Finset.mem_filter.1 hn).2
        simp [this]
      rw [h0, add_zero]
      refine Finset.sum_congr rfl fun n _ => ?_
      simp [mul_comm]
    rw [h1, norm_mul, Complex.norm_conj]
    congr 1
    rw [norm_div, norm_one]
    simp
  simp_rw [e1, mul_pow]
  rw [← Finset.mul_sum, key]
  have : (1 / (s.totient : ℝ)) ^ 2 * ((s.totient : ℝ) * ∑ a ∈ univ.filter (fun a : ZMod s => IsUnit a), ‖(starRingEnd ℂ) (f a)‖ ^ 2)
      = (1 / (s.totient : ℝ)) * ∑ n ∈ univ.filter (fun n : ZMod s => IsUnit n), ‖f n‖ ^ 2 := by
    simp only [Complex.norm_conj]
    field_simp
  exact this

/-- `∑_ψ |ĉ_ψ|² ≤ 1`. -/
theorem psi_parseval_le_one (s : ℕ) [NeZero s] (f : ZMod s → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1) :
    ∑ ψ : DirichletCharacter ℂ s,
      ‖(1 / (s.totient : ℂ)) * ∑ n ∈ univ.filter (fun n : ZMod s => IsUnit n), f n * (starRingEnd ℂ) (ψ n)‖ ^ 2
      ≤ 1 := by
  rw [psi_parseval s f hf]
  have hφ : (0 : ℝ) < s.totient := by exact_mod_cast Nat.totient_pos.2 (Nat.pos_of_ne_zero (NeZero.ne s))
  have hcard : ((univ.filter (fun n : ZMod s => IsUnit n)).card : ℝ) = s.totient := by
    have := ZMod.card_units_eq_totient s
    have h2 : (univ.filter (fun n : ZMod s => IsUnit n)).card = Fintype.card (ZMod s)ˣ := by
      rw [← Finset.card_univ]
      exact (Finset.card_bij (fun (n : ZMod s) hn => (IsUnit.unit (Finset.mem_filter.1 hn).2 : (ZMod s)ˣ))
        (fun _ _ => Finset.mem_univ _) (fun a ha b hb h => by
          have := congrArg (fun u : (ZMod s)ˣ => (u : ZMod s)) h
          simpa using this)
        (fun u _ => ⟨(u : ZMod s), Finset.mem_filter.2 ⟨Finset.mem_univ _, u.isUnit⟩, by simp⟩))
    rw [h2, this]
  calc (1 / (s.totient : ℝ)) * ∑ n ∈ univ.filter (fun n : ZMod s => IsUnit n), ‖f n‖ ^ 2
      ≤ (1 / (s.totient : ℝ)) * ∑ n ∈ univ.filter (fun n : ZMod s => IsUnit n), (1 : ℝ) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ => ?_) (by positivity)
        have := hf n
        nlinarith [norm_nonneg (f n)]
    _ = 1 := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one, hcard]; field_simp

/-- The four exponents of the summed Type II bound are all `< 1` on `κ < min (1-2θ) (1/2)`. -/
theorem typeII_exponents_half {θ κ ρ u : ℝ} (hρ : 0 < ρ) (hu : 0 < u)
    (h : κ < min (1 - 2 * θ) (1 / 2)) :
    ∃ c : ℝ, 0 < c ∧ 1 - ρ ≤ 1 - c ∧ 3 / 4 + κ / 2 ≤ 1 - c ∧ 1 - u / 2 ≤ 1 - c ∧
      1 / 2 + θ + κ / 2 ≤ 1 - c := by
  have h1 : κ < 1 - 2 * θ := lt_of_lt_of_le h (min_le_left _ _)
  have h2 : κ < 1 / 2 := lt_of_lt_of_le h (min_le_right _ _)
  refine ⟨min (min ρ (u / 2)) (min ((1 - 2 * θ - κ) / 2) ((1 / 2 - κ) / 2)), ?_, ?_, ?_, ?_, ?_⟩
  · refine lt_min (lt_min hρ (by linarith)) (lt_min (by linarith) (by linarith))
  · have := (min_le_left _ _).trans (min_le_left ρ (u / 2)) (a := min (min ρ (u / 2)) (min ((1 - 2 * θ - κ) / 2) ((1 / 2 - κ) / 2)))
    linarith
  · have : min (min ρ (u / 2)) (min ((1 - 2 * θ - κ) / 2) ((1 / 2 - κ) / 2)) ≤ (1 / 2 - κ) / 2 :=
      (min_le_right _ _).trans (min_le_right _ _)
    linarith
  · have : min (min ρ (u / 2)) (min ((1 - 2 * θ - κ) / 2) ((1 / 2 - κ) / 2)) ≤ u / 2 :=
      (min_le_left _ _).trans (min_le_right _ _)
    linarith
  · have : min (min ρ (u / 2)) (min ((1 - 2 * θ - κ) / 2) ((1 / 2 - κ) / 2)) ≤ (1 - 2 * θ - κ) / 2 :=
      (min_le_right _ _).trans (min_le_left _ _)
    linarith

/-- **The paper range `κ < min (1-2θ) (1/3)` is covered** by the `κ/2` chain
(this replaces `R1Exponents.paper_region_not_covered`), in particular at `θ = κ = 3/10`. -/
theorem paper_region_covered {θ κ ρ u : ℝ} (hρ : 0 < ρ) (hu : 0 < u)
    (h : κ < min (1 - 2 * θ) (1 / 3)) :
    ∃ c : ℝ, 0 < c ∧ 1 - ρ ≤ 1 - c ∧ 3 / 4 + κ / 2 ≤ 1 - c ∧ 1 - u / 2 ≤ 1 - c ∧
      1 / 2 + θ + κ / 2 ≤ 1 - c := by
  refine typeII_exponents_half hρ hu (lt_min (lt_of_lt_of_le h (min_le_left _ _)) ?_)
  have := lt_of_lt_of_le h (min_le_right _ _)
  linarith

theorem paper_region_covered_example :
    ∃ c : ℝ, 0 < c ∧ 1 / 2 + 3 / 10 + (3 / 10 : ℝ) / 2 ≤ 1 - c := ⟨1 / 100, by norm_num, by norm_num⟩

end DigitSums.H1.SH.R1Half

#print axioms DigitSums.H1.SH.R1Half.psi_parseval
#print axioms DigitSums.H1.SH.R1Half.psi_parseval_le_one
#print axioms DigitSums.H1.SH.R1Half.typeII_exponents_half
#print axioms DigitSums.H1.SH.R1Half.paper_region_covered
