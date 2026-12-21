import DigitSums.H1.D1220.B3SubcaseBCore

/-!
# D1220 / (b3): PCF-2 (first step), exact finite Fourier inversion on `ℤ/D`

`dft_orth`: `Σ_{h<D} e(h a / D) = D · 1_{D | a}`.
`dft_inv`: a `D`-periodic `g : ℤ → ℂ` equals `Σ_{h<D} ĝ(h) e(h k / D)` with
`ĝ(h) = D⁻¹ Σ_{t<D} g(t) e(-h t / D)`.
-/

namespace D1220.B3

open scoped BigOperators Classical
open Finset

theorem ep_eq_one_iff (x : ℝ) : ep x = 1 ↔ ∃ k : ℤ, x = k := by
  unfold ep
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have h2 : ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I = (n : ℂ) * (2 * Real.pi * Complex.I) := hn
    have h3 : ((2 * Real.pi * x : ℝ) : ℂ) = (n : ℂ) * (2 * Real.pi) := by
      have hI : Complex.I ≠ 0 := Complex.I_ne_zero
      apply mul_right_cancel₀ hI
      rw [h2]; ring
    have h4 : (2 * Real.pi * x : ℝ) = (n : ℝ) * (2 * Real.pi) := by exact_mod_cast h3
    have hpi := Real.pi_pos
    nlinarith
  · rintro ⟨k, rfl⟩
    refine ⟨k, ?_⟩
    push_cast; ring

theorem dft_orth (D : ℕ) (hD : 0 < D) (a : ℤ) :
    ∑ h ∈ range D, ep ((h : ℝ) * a / D) = if (D : ℤ) ∣ a then (D : ℂ) else 0 := by
  have hDR : (D : ℝ) ≠ 0 := by positivity
  split_ifs with hdvd
  · obtain ⟨q, rfl⟩ := hdvd
    have : ∀ h ∈ range D, ep ((h : ℝ) * ((D : ℤ) * q : ℤ) / D) = 1 := by
      intro h _
      have : (h : ℝ) * (((D : ℤ) * q : ℤ) : ℝ) / D = ((h * q : ℤ) : ℝ) := by
        push_cast; field_simp
      rw [this]; exact ep_int _
    rw [Finset.sum_congr rfl this]; simp
  · set ω := ep ((a : ℝ) / D) with hω
    have hpow : ∀ h : ℕ, ep ((h : ℝ) * a / D) = ω ^ h := by
      intro h
      induction h with
      | zero => simp [ep]
      | succ h ih =>
        rw [pow_succ, ← ih, hω, ← ep_add]; congr 1; push_cast; ring
    have hne : ω ≠ 1 := by
      intro h1
      obtain ⟨k, hk⟩ := (ep_eq_one_iff _).mp h1
      apply hdvd
      refine ⟨k, ?_⟩
      have : (a : ℝ) = (D : ℝ) * k := by field_simp at hk; linarith
      exact_mod_cast this
    have hωD : ω ^ D = 1 := by
      rw [← hpow D]
      have : (D : ℝ) * a / D = ((a : ℤ) : ℝ) := by field_simp
      rw [this]; exact ep_int a
    rw [Finset.sum_congr rfl (fun h _ => hpow h), geom_sum_eq hne, hωD]; simp

/-- DFT coefficient of a `D`-periodic function. -/
noncomputable def dftCoef (D : ℕ) (g : ℕ → ℂ) (h : ℕ) : ℂ :=
  (1 / (D : ℂ)) * ∑ t ∈ range D, g t * ep (-((h : ℝ) * t / D))

theorem periodic_mod (D : ℕ) (g : ℕ → ℂ) (hg : ∀ k, g (k + D) = g k) :
    ∀ k, g k = g (k % D) := by
  intro k
  have : ∀ q r : ℕ, g (r + D * q) = g r := by
    intro q
    induction q with
    | zero => intro r; simp
    | succ q ih => intro r; rw [Nat.mul_succ, ← add_assoc, hg, ih]
  conv_lhs => rw [← Nat.mod_add_div k D]
  exact this _ _

/-- **PCF-2 (inversion).** A `D`-periodic `g` is the trigonometric polynomial with coefficients
`dftCoef`: `g k = Σ_{h<D} ĝ(h) e(h k / D)`. -/
theorem dft_inv (D : ℕ) (hD : 0 < D) (g : ℕ → ℂ) (hg : ∀ k, g (k + D) = g k) (k : ℕ) :
    g k = ∑ h ∈ range D, dftCoef D g h * ep ((h : ℝ) * k / D) := by
  have hDC : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  have hDR : (D : ℝ) ≠ 0 := by positivity
  rw [periodic_mod D g hg k]
  set r := k % D with hr
  have hrD : r < D := Nat.mod_lt _ hD
  -- ep(h k / D) = ep(h r / D)
  have hkq : k = r + D * (k / D) := (Nat.mod_add_div k D).symm
  have hk : ∀ h : ℕ, ep ((h : ℝ) * k / D) = ep ((h : ℝ) * r / D) := by
    intro h
    generalize k / D = q at hkq
    have hk' : (k : ℝ) = r + D * q := by exact_mod_cast hkq
    have : (h : ℝ) * k / D = (h : ℝ) * r / D + ((h * q : ℕ) : ℤ) := by
      rw [hk']; push_cast; field_simp
    rw [this, ep_add, ep_int, mul_one]
  simp only [dftCoef, hk]
  have step : ∀ h : ℕ, (1 / (D : ℂ)) * (∑ t ∈ range D, g t * ep (-((h : ℝ) * t / D))) *
      ep ((h : ℝ) * r / D) =
      (1 / (D : ℂ)) * ∑ t ∈ range D, g t * ep ((h : ℝ) * (((r : ℤ) - t : ℤ) : ℝ) / D) := by
    intro h
    rw [mul_assoc, Finset.sum_mul]
    refine congrArg (fun z => 1 / (D : ℂ) * z) (Finset.sum_congr rfl fun t _ => ?_)
    rw [mul_assoc, ← ep_add]
    have : -((h : ℝ) * t / D) + (h : ℝ) * r / D = (h : ℝ) * (((r : ℤ) - t : ℤ) : ℝ) / D := by
      push_cast; ring
    rw [this]
  rw [Finset.sum_congr rfl (fun h _ => step h), ← Finset.mul_sum, Finset.sum_comm]
  have horth : ∀ t ∈ range D, ∑ h ∈ range D, g t * ep ((h : ℝ) * (((r : ℤ) - t : ℤ) : ℝ) / D) =
      if t = r then g t * D else 0 := by
    intro t ht
    rw [← Finset.mul_sum, dft_orth D hD]
    have ht' : t < D := Finset.mem_range.mp ht
    by_cases e : t = r
    · subst e; simp
    · have : ¬ (D : ℤ) ∣ ((r : ℤ) - t) := by
        intro hdvd
        obtain ⟨c, hc⟩ := hdvd
        have h1 : (r : ℤ) - t < D := by omega
        have h2 : -(D : ℤ) < (r : ℤ) - t := by omega
        have hDpos : (0 : ℤ) < D := by exact_mod_cast hD
        have : c = 0 := by
          rcases lt_trichotomy c 0 with h | h | h
          · nlinarith
          · exact h
          · nlinarith
        subst this
        apply e; omega
      simp [this, e]
  rw [Finset.sum_congr rfl horth, Finset.sum_ite_eq' (range D) r]
  rw [if_pos (Finset.mem_range.mpr hrD)]
  field_simp

end D1220.B3
