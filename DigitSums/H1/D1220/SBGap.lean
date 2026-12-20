import DigitSums.H1.D1220.SBSpec

/-!
# D1220 / SB seat: the divisor-gap step of `cor:small-base-smooth-middle`(b),(c)

Paper 1 v4.3 l.2517 (part (b): the greedy divisor `d₁(q) ≤ max(1, Y_q P^+(q))`) and l.2520 (part (c):
the divisor-gap identity and `d₁(q') < Y_{q'} (N/q'^2) N^{-ε'}`).

`exists_dvd_between` (proved): if the ordered prime factors of `∏ l` satisfy
`p_m ≤ G ∏_{j<m} p_j` (`G ≥ 1`), then every `Y ∈ [1, ∏ l]` has a divisor `d ∣ ∏ l` with
`Y ≤ d ≤ G Y`. This is the direction of the divisor-gap identity that the proof uses
(numerical check of the full identity: `d1220-scripts/sb_checks.py`, item 1).
-/

namespace D1220.SB

open scoped Classical

/-- The gap condition in multiplicative form, inherited by prefixes. -/
def GapMul (G : ℝ) (l : List ℕ) : Prop :=
  ∀ (l₁ : List ℕ) (p : ℕ) (l₂ : List ℕ), l = l₁ ++ p :: l₂ → (p : ℝ) ≤ G * (l₁.prod : ℝ)

theorem gapMul_of_gapLE {G : ℝ} {l : List ℕ} (hl : ∀ p ∈ l, p.Prime) (h : GapLE G l) :
    GapMul G l := by
  intro l₁ p l₂ hs
  have h1 : (1 : ℝ) ≤ (l₁.prod : ℝ) :=
    one_le_prod_of_prime (fun x hx => hl x (by rw [hs]; simp [hx]))
  have := h l₁ p l₂ hs
  rwa [div_le_iff₀ (by linarith)] at this

theorem gapMul_dropLast {G : ℝ} {l : List ℕ} {p : ℕ} (h : GapMul G (l ++ [p])) : GapMul G l := by
  intro l₁ p' l₂ hs
  exact h l₁ p' (l₂ ++ [p]) (by rw [hs]; simp)

/-- **Proved.** Divisors of a gap-bounded product are `G`-dense. -/
theorem exists_dvd_between {G : ℝ} (hG : 1 ≤ G) :
    ∀ (l : List ℕ), (∀ p ∈ l, 1 ≤ p) → GapMul G l →
      ∀ Y : ℝ, 1 ≤ Y → Y ≤ (l.prod : ℝ) →
        ∃ d : ℕ, d ∣ l.prod ∧ Y ≤ (d : ℝ) ∧ (d : ℝ) ≤ G * Y := by
  intro l
  induction l using List.reverseRecOn with
  | nil =>
    intro _ _ Y hY1 hYp
    simp only [List.prod_nil, Nat.cast_one] at hYp
    refine ⟨1, one_dvd _, by simpa using hYp, ?_⟩
    simp only [Nat.cast_one]; nlinarith
  | append_singleton l p ih =>
    intro hpos hgap Y hY1 hYp
    have hl1 : ∀ x ∈ l, 1 ≤ x := fun x hx => hpos x (by simp [hx])
    have hp1 : 1 ≤ p := hpos p (by simp)
    have hpR : (1 : ℝ) ≤ p := by exact_mod_cast hp1
    have hgl := gapMul_dropLast hgap
    have hpG : (p : ℝ) ≤ G * (l.prod : ℝ) := hgap l p [] (by simp)
    rw [List.prod_append, List.prod_singleton] at hYp ⊢
    rw [Nat.cast_mul] at hYp
    by_cases hYl : Y ≤ (l.prod : ℝ)
    · obtain ⟨d, hd, h1, h2⟩ := ih hl1 hgl Y hY1 hYl
      exact ⟨d, Dvd.dvd.mul_right hd p, h1, h2⟩
    · push Not at hYl
      by_cases hYp' : Y ≤ (p : ℝ)
      · refine ⟨p, Dvd.intro_left _ rfl, hYp', ?_⟩
        calc (p : ℝ) ≤ G * (l.prod : ℝ) := hpG
          _ ≤ G * Y := mul_le_mul_of_nonneg_left hYl.le (by linarith)
      · push Not at hYp'
        have hp0 : (0 : ℝ) < p := by linarith
        have hY1' : 1 ≤ Y / p := by rw [le_div_iff₀ hp0]; linarith
        have hYl' : Y / p ≤ (l.prod : ℝ) := by
          rw [div_le_iff₀ hp0]; linarith
        obtain ⟨d, hd, h1, h2⟩ := ih hl1 hgl (Y / p) hY1' hYl'
        refine ⟨d * p, Nat.mul_dvd_mul_right hd p, ?_, ?_⟩
        · push_cast
          rw [div_le_iff₀ hp0] at h1; linarith
        · push_cast
          have : (d : ℝ) * p ≤ G * (Y / p) * p := mul_le_mul_of_nonneg_right h2 hp0.le
          calc (d : ℝ) * p ≤ G * (Y / p) * p := this
            _ = G * Y := by field_simp

/-- **Proved (l.2520, Type II step of (c); also (b) via `smooth_mem_gf`).** For `q ∈ 𝒬_gf` with
`q' ≠ 1` and every `Y ∈ [1, q']`, there is `d ∣ q'` with `Y ≤ d ≤ Y (N / q'^2) N^{-ε'}`. -/
theorem gf_exists_dvd {N : ℕ} {ε' : ℝ} {b q : ℕ}
    (hgf : GapLE ((N : ℝ) / ((coPart b q : ℕ) : ℝ) ^ 2 * (N : ℝ) ^ (-ε')) (coList b q))
    (hne : coPart b q ≠ 1) (Y : ℝ) (hY1 : 1 ≤ Y) (hYq : Y ≤ (coPart b q : ℝ)) :
    ∃ d : ℕ, d ∣ coPart b q ∧ Y ≤ (d : ℝ) ∧
      (d : ℝ) ≤ ((N : ℝ) / ((coPart b q : ℕ) : ℝ) ^ 2 * (N : ℝ) ^ (-ε')) * Y := by
  set G := (N : ℝ) / ((coPart b q : ℕ) : ℝ) ^ 2 * (N : ℝ) ^ (-ε')
  have hpr : ∀ p ∈ coList b q, p.Prime := fun p hp => (mem_coList hp).1
  have hgm := gapMul_of_gapLE hpr hgf
  -- `G ≥ 1`: the list is nonempty and its first prime is `≤ G`.
  have hG : 1 ≤ G := by
    cases hc : coList b q with
    | nil => exact absurd (by simp [coPart, hc]) hne
    | cons p t =>
      have hp := hgm [] p t (by simp [hc])
      have hpp : (p : ℕ).Prime := hpr p (by simp [hc])
      have : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
      simp at hp; linarith
  exact exists_dvd_between hG (coList b q) (fun p hp => (hpr p hp).one_le) hgm Y hY1 hYq

end D1220.SB

#print axioms D1220.SB.exists_dvd_between
#print axioms D1220.SB.gf_exists_dvd
