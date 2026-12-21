import DigitSums.H1.D1220.B3PCFFejE

/-!
# D1220 / (b3): PCF-3, part F: the near-jump hypotheses of `fej_error` for block-constant and sawtooth sequences
-/

namespace D1220.B3

open scoped BigOperators Classical
open Finset

theorem norm_ep_sub_one_le (y : ℝ) : ‖ep y - 1‖ ≤ 2 * Real.pi * |y| := by
  have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2 * Real.pi * y)
  have e : ep y = Complex.exp (Complex.I * ((2 * Real.pi * y : ℝ) : ℂ)) := by
    unfold ep; rw [mul_comm]
  rw [e]
  refine h.trans ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]

/-- position inside a block of length `Bk`: `d1(m/Bk)·Bk ≤ ρ` and `≤ Bk - ρ` for `ρ = m % Bk`. -/
theorem d1_block (Bk m : ℕ) (hBk : 0 < Bk) :
    d1 ((m : ℝ) / Bk) * Bk ≤ ((m % Bk : ℕ) : ℝ) ∧ d1 ((m : ℝ) / Bk) * Bk ≤ ((Bk - m % Bk : ℕ) : ℝ) := by
  have hB : (0 : ℝ) < Bk := by exact_mod_cast hBk
  have hρ : m % Bk < Bk := Nat.mod_lt _ hBk
  have hm : (m : ℝ) / Bk = ((m / Bk : ℕ) : ℝ) + ((m % Bk : ℕ) : ℝ) / Bk := by
    have := Nat.div_add_mod m Bk
    have h2 : (m : ℝ) = Bk * ((m / Bk : ℕ) : ℝ) + ((m % Bk : ℕ) : ℝ) := by exact_mod_cast this.symm
    field_simp; linarith
  have hd : d1 ((m : ℝ) / Bk) = d1 (((m % Bk : ℕ) : ℝ) / Bk) := by
    rw [hm, show ((m / Bk : ℕ) : ℝ) + ((m % Bk : ℕ) : ℝ) / Bk =
      ((m % Bk : ℕ) : ℝ) / Bk + (((m / Bk : ℕ) : ℤ) : ℝ) by rw [Int.cast_natCast]; ring, d1_add_int]
  rw [hd]
  have h1 := d1_le_abs (((m % Bk : ℕ) : ℝ) / Bk) 0
  have h2 := d1_le_abs (((m % Bk : ℕ) : ℝ) / Bk) 1
  simp only [Int.cast_zero, sub_zero, Int.cast_one] at h1 h2
  have hr0 : (0 : ℝ) ≤ ((m % Bk : ℕ) : ℝ) / Bk := by positivity
  have hr1 : ((m % Bk : ℕ) : ℝ) / Bk < 1 := by
    rw [div_lt_one hB]; exact_mod_cast hρ
  rw [abs_of_nonneg hr0] at h1
  rw [abs_of_neg (by linarith)] at h2
  have hc : ((Bk - m % Bk : ℕ) : ℝ) = Bk - ((m % Bk : ℕ) : ℝ) := by rw [Nat.cast_sub hρ.le]
  constructor
  · calc _ ≤ ((m % Bk : ℕ) : ℝ) / Bk * Bk := mul_le_mul_of_nonneg_right h1 hB.le
      _ = _ := by field_simp
  · rw [hc]
    calc _ ≤ -(((m % Bk : ℕ) : ℝ) / Bk - 1) * Bk := mul_le_mul_of_nonneg_right h2 hB.le
      _ = _ := by field_simp; ring

/-- A block-constant periodic sequence does not change within `δ` of `m` if `m` is `δ P`-far from a block boundary. -/
theorem block_const (Bk P T : ℕ) (hBk : 0 < Bk) (hP : 0 < P) (hT : T = Bk * P) (G : ℕ → ℂ)
    (hG : ∀ q, G (q + P) = G q) (m : ℕ) (δ : ℝ) (hfar : δ * P ≤ d1 ((m : ℝ) / Bk)) :
    ∀ s < T, d1 ((s : ℝ) / T) < δ → G ((m + s) / Bk) = G (m / Bk) := by
  intro s hs hd
  have hB : (0 : ℝ) < Bk := by exact_mod_cast hBk
  have hTpos : 0 < T := by rw [hT]; exact Nat.mul_pos hBk hP
  have hTR : (0 : ℝ) < T := by exact_mod_cast hTpos
  obtain ⟨hb1, hb2⟩ := d1_block Bk m hBk
  have hρ : m % Bk < Bk := Nat.mod_lt _ hBk
  have hTe : (T : ℝ) = Bk * P := by rw [hT]; push_cast; ring
  have hdm : δ * P * Bk ≤ d1 ((m : ℝ) / Bk) * Bk := mul_le_mul_of_nonneg_right hfar hB.le
  rcases d1_cases s T hs with hc | hc
  · rw [hc] at hd
    have hsδ : (s : ℝ) < δ * T := by have := (div_lt_iff₀ hTR).mp hd; linarith
    have : (s : ℝ) < ((Bk - m % Bk : ℕ) : ℝ) := by rw [hTe] at hsδ; nlinarith
    have hlt : s < Bk - m % Bk := by exact_mod_cast this
    have : (m + s) / Bk = m / Bk := by
      have hm : m = Bk * (m / Bk) + m % Bk := (Nat.div_add_mod m Bk).symm
      have h1 : m + s = Bk * (m / Bk) + (m % Bk + s) := by omega
      have hlt' : m % Bk + s < Bk := by omega
      rw [h1, Nat.mul_add_div hBk, Nat.div_eq_of_lt hlt', add_zero]
    rw [this]
  · rw [hc] at hd
    have hsδ : ((T - s : ℕ) : ℝ) < δ * T := by have := (div_lt_iff₀ hTR).mp hd; linarith
    have : ((T - s : ℕ) : ℝ) < ((m % Bk : ℕ) : ℝ) := by rw [hTe] at hsδ; nlinarith
    have hlt : T - s < m % Bk := by exact_mod_cast this
    have : (m + s) / Bk = m / Bk + P := by
      have hm : m = Bk * (m / Bk) + m % Bk := (Nat.div_add_mod m Bk).symm
      have hBP : Bk * (m / Bk + P) = Bk * (m / Bk) + T := by rw [mul_add, ← hT]
      have h1 : m + s = Bk * (m / Bk + P) + (m % Bk - (T - s)) := by omega
      have hlt' : m % Bk - (T - s) < Bk := by omega
      rw [h1, Nat.mul_add_div hBk, Nat.div_eq_of_lt hlt', add_zero]
    rw [this, hG]

/-- Sawtooth: if `m` is `δ`-far from a multiple of `E`, then `‖a(m+s) - a(m)‖ ≤ 2π δ` for `d1(s/E) < δ`. -/
theorem saw_near (E : ℕ) (hE : 0 < E) (w : ℝ) (hw : |w| ≤ 1) (m : ℕ) (δ : ℝ)
    (hfar : δ ≤ d1 ((m : ℝ) / E)) :
    ∀ s < E, d1 ((s : ℝ) / E) < δ → ‖sawSeq E w (m + s) - sawSeq E w m‖ ≤ 2 * Real.pi * δ := by
  intro s hs hd
  have hEr : (0 : ℝ) < E := by exact_mod_cast hE
  obtain ⟨hb1, hb2⟩ := d1_block E m hE
  have hdm : δ * E ≤ d1 ((m : ℝ) / E) * E := mul_le_mul_of_nonneg_right hfar hEr.le
  have hρ : m % E < E := Nat.mod_lt _ hE
  have hm : m = E * (m / E) + m % E := (Nat.div_add_mod m E).symm
  unfold sawSeq
  rcases d1_cases s E hs with hc | hc
  · rw [hc] at hd
    have hsδ : (s : ℝ) < δ * E := by have := (div_lt_iff₀ hEr).mp hd; linarith
    have : (s : ℝ) < ((E - m % E : ℕ) : ℝ) := by nlinarith
    have hlt : s < E - m % E := by exact_mod_cast this
    have hmod : (m + s) % E = m % E + s := by
      have : m + s = E * (m / E) + (m % E + s) := by omega
      rw [this, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt (by omega)
    rw [hmod]
    have e : ep (w * ((m % E + s : ℕ) : ℝ) / E) - ep (w * ((m % E : ℕ) : ℝ) / E) =
        ep (w * ((m % E : ℕ) : ℝ) / E) * (ep (w * (s : ℝ) / E) - 1) := by
      have h1 : ep (w * ((m % E + s : ℕ) : ℝ) / E) =
          ep (w * ((m % E : ℕ) : ℝ) / E) * ep (w * (s : ℝ) / E) := by
        rw [← ep_add]; congr 1; push_cast; ring
      rw [h1]; ring
    rw [e, norm_mul, norm_ep, one_mul]
    refine (norm_ep_sub_one_le _).trans ?_
    have : |w * (s : ℝ) / E| ≤ δ := by
      rw [abs_div, abs_mul, abs_of_pos hEr, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) s), div_le_iff₀ hEr]
      nlinarith [abs_nonneg w, Nat.cast_nonneg (α := ℝ) s]
    nlinarith [Real.pi_pos]
  · rw [hc] at hd
    have hsδ : ((E - s : ℕ) : ℝ) < δ * E := by have := (div_lt_iff₀ hEr).mp hd; linarith
    have : ((E - s : ℕ) : ℝ) < ((m % E : ℕ) : ℝ) := by nlinarith
    have hlt : E - s < m % E := by exact_mod_cast this
    have hmod : (m + s) % E = m % E - (E - s) := by
      have hEq : E * (m / E + 1) = E * (m / E) + E := by ring
      have : m + s = E * (m / E + 1) + (m % E - (E - s)) := by omega
      rw [this, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt (by omega)
    rw [hmod]
    have hcast : ((m % E - (E - s) : ℕ) : ℝ) = ((m % E : ℕ) : ℝ) - ((E - s : ℕ) : ℝ) := by
      rw [Nat.cast_sub hlt.le]
    rw [hcast]
    have e : ep (w * (((m % E : ℕ) : ℝ) - ((E - s : ℕ) : ℝ)) / E) - ep (w * ((m % E : ℕ) : ℝ) / E) =
        ep (w * ((m % E : ℕ) : ℝ) / E) * (ep (-(w * ((E - s : ℕ) : ℝ) / E)) - 1) := by
      have h1 : ep (w * (((m % E : ℕ) : ℝ) - ((E - s : ℕ) : ℝ)) / E) =
          ep (w * ((m % E : ℕ) : ℝ) / E) * ep (-(w * ((E - s : ℕ) : ℝ) / E)) := by
        rw [← ep_add]; congr 1; ring
      rw [h1]; ring
    rw [e, norm_mul, norm_ep, one_mul]
    refine (norm_ep_sub_one_le _).trans ?_
    have : |-(w * ((E - s : ℕ) : ℝ) / E)| ≤ δ := by
      rw [abs_neg, abs_div, abs_mul, abs_of_pos hEr, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (E - s)), div_le_iff₀ hEr]
      nlinarith [abs_nonneg w, Nat.cast_nonneg (α := ℝ) (E - s)]
    nlinarith [Real.pi_pos]

end D1220.B3
