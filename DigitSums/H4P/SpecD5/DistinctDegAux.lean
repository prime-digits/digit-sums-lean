import DigitSums.H4P.SpecD5.DistinctDegSpec

/-!
# H4P.SpecD5.DistinctDegAux — elementary tools for the digit reduction of `thm:distinct-deg-uncond`

* `ind_expand`: `1_{s ≡ a (M)} = M⁻¹ ∑_{t<M} e(t (s-a)/M)` (finite Fourier expansion).
* `lp` and its Minkowski inequality for finite sums of nonnegative sequences.
* `Sel X C` is finite.
-/

open Finset Filter Polynomial

namespace H4P.SpecD5.DD

open H4P.SpecHL

/-! ### Finite Fourier expansion of a congruence indicator -/

theorem e_pow (y : ℝ) (t : ℕ) : e (y) ^ t = e ((t : ℝ) * y) := by
  unfold e
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem e_eq_one_iff (y : ℝ) : e y = 1 ↔ ∃ n : ℤ, y = n := by
  unfold e
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have h2 : (2 * Real.pi * Complex.I) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have : ((2 * Real.pi * Complex.I) * (y : ℂ)) = (2 * Real.pi * Complex.I) * (n : ℂ) := by
      rw [hn]; ring
    have := mul_left_cancel₀ h2 this
    exact_mod_cast this
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    rw [hn]; push_cast; ring

theorem ind_expand (s a M : ℕ) (hM : 1 ≤ M) :
    (if s % M = a % M then (1 : ℂ) else 0) =
      (1 / (M : ℂ)) * ∑ t ∈ range M, e ((t : ℝ) * (((s : ℝ) - a) / M)) := by
  have hM0 : (M : ℝ) ≠ 0 := by positivity
  have hMc : (M : ℂ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
  set ζ : ℂ := e (((s : ℝ) - a) / M) with hζ
  have hsum : ∑ t ∈ range M, e ((t : ℝ) * (((s : ℝ) - a) / M)) = ∑ t ∈ range M, ζ ^ t := by
    refine sum_congr rfl fun t _ => ?_
    rw [hζ, e_pow]
  rw [hsum]
  have hζM : ζ ^ M = 1 := by
    rw [hζ, e_pow, e_eq_one_iff]
    refine ⟨(s : ℤ) - a, ?_⟩
    push_cast
    field_simp
  by_cases hc : s % M = a % M
  · rw [if_pos hc]
    have hmod : (M : ℤ) ∣ (s : ℤ) - a := by
      have : Nat.ModEq M a s := hc.symm
      exact Nat.modEq_iff_dvd.mp this
    obtain ⟨k, hk⟩ := hmod
    have hζ1 : ζ = 1 := by
      rw [hζ, e_eq_one_iff]
      refine ⟨k, ?_⟩
      have : ((s : ℝ) - a) = M * k := by exact_mod_cast hk
      rw [this]; field_simp
    rw [hζ1]
    simp
    field_simp
  · rw [if_neg hc]
    have hne : ζ ≠ 1 := by
      intro h1
      rw [hζ, e_eq_one_iff] at h1
      obtain ⟨n, hn⟩ := h1
      have : ((s : ℝ) - a) = M * n := by field_simp at hn; linarith
      have hz : (s : ℤ) - a = M * n := by exact_mod_cast this
      apply hc
      have : (M : ℤ) ∣ (s : ℤ) - a := ⟨n, hz⟩
      have h2 : Nat.ModEq M a s := Nat.modEq_iff_dvd.mpr this
      exact h2.symm
    have hgeom : (∑ t ∈ range M, ζ ^ t) * (ζ - 1) = 0 := by
      rw [geom_sum_mul, hζM]; ring
    have : ∑ t ∈ range M, ζ ^ t = 0 := by
      rcases mul_eq_zero.mp hgeom with h | h
      · exact h
      · exact absurd (sub_eq_zero.mp h) hne
    rw [this]; simp

/-! ### `ℓ^s` norms over a finite set and Minkowski -/

/-- `(∑_{h∈S} |g h|^s)^{1/s}`. -/
noncomputable def lp (S : Finset ℕ) (s : ℝ) (g : ℕ → ℝ) : ℝ := (∑ h ∈ S, |g h| ^ s) ^ (1 / s)

theorem lp_nonneg (S : Finset ℕ) (s : ℝ) (g : ℕ → ℝ) : 0 ≤ lp S s g :=
  Real.rpow_nonneg (sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) _

theorem lp_mono (S : Finset ℕ) {s : ℝ} (hs : 1 ≤ s) {g g' : ℕ → ℝ} (h0 : ∀ h, 0 ≤ g h)
    (hle : ∀ h, g h ≤ g' h) : lp S s g ≤ lp S s g' := by
  unfold lp
  have hs0 : 0 < s := by linarith
  apply Real.rpow_le_rpow (sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)
  · apply sum_le_sum fun h _ => ?_
    rw [abs_of_nonneg (h0 h), abs_of_nonneg (le_trans (h0 h) (hle h))]
    exact Real.rpow_le_rpow (h0 h) (hle h) hs0.le
  · positivity

theorem lp_smul (S : Finset ℕ) {s : ℝ} (hs : 1 ≤ s) {c : ℝ} (hc : 0 ≤ c) (g : ℕ → ℝ) :
    lp S s (fun h => c * g h) = c * lp S s g := by
  unfold lp
  have hs0 : 0 < s := by linarith
  have : ∀ h, |c * g h| ^ s = c ^ s * |g h| ^ s := fun h => by
    rw [abs_mul, abs_of_nonneg hc, Real.mul_rpow hc (abs_nonneg _)]
  simp_rw [this]
  rw [← mul_sum, Real.mul_rpow (Real.rpow_nonneg hc _)
    (sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _), ← Real.rpow_mul hc]
  rw [mul_one_div_cancel hs0.ne', Real.rpow_one]

theorem lp_add (S : Finset ℕ) {s : ℝ} (hs : 1 ≤ s) (f g : ℕ → ℝ) :
    lp S s (fun h => f h + g h) ≤ lp S s f + lp S s g :=
  Real.Lp_add_le S f g hs

theorem lp_zero (S : Finset ℕ) {s : ℝ} (hs : 1 ≤ s) : lp S s (fun _ => 0) = 0 := by
  unfold lp
  have hs0 : 0 < s := by linarith
  rw [show (∑ h ∈ S, |(0 : ℝ)| ^ s) = 0 by simp [Real.zero_rpow hs0.ne']]
  exact Real.zero_rpow (by positivity)

theorem lp_sum_le {ι : Type*} (T : Finset ι) (S : Finset ℕ) {s : ℝ} (hs : 1 ≤ s)
    (f : ι → ℕ → ℝ) (hf : ∀ i h, 0 ≤ f i h) :
    lp S s (fun h => ∑ i ∈ T, f i h) ≤ ∑ i ∈ T, lp S s (f i) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [lp_zero S hs]
  | insert a T ha ih =>
    have : (fun h => ∑ i ∈ insert a T, f i h) = fun h => f a h + ∑ i ∈ T, f i h := by
      funext h; rw [sum_insert ha]
    rw [this, sum_insert ha]
    exact le_trans (lp_add S hs _ _) (add_le_add le_rfl ih)

/-! ### Finiteness of the selector type -/

theorem selector_finite (X C : ℝ) : Set.Finite {σ : ℕ × ℕ × ℕ × ℕ | Six.Selector X C σ} := by
  apply Set.Finite.subset
    (((Set.finite_Iic ⌊Real.log X ^ C⌋₊).prod
      ((Set.finite_Iic ⌊Real.log X ^ C⌋₊).prod
        ((Set.finite_Iic ⌊2 * X⌋₊).prod (Set.finite_Iic ⌊2 * X⌋₊)))))
  rintro ⟨r, a, u, v⟩ ⟨h1, h2, h3, h4, h5, h6⟩
  simp only [Set.mem_prod, Set.mem_Iic]
  exact ⟨Nat.le_floor h2, le_trans h3.le (Nat.le_floor h2), le_trans h5 h6, h6⟩

instance sel_finite (X C : ℝ) : Finite (Six.Sel X C) :=
  (selector_finite X C).to_subtype

end H4P.SpecD5.DD
