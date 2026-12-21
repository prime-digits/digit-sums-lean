import DigitSums.H1.D1220.B3PCFL3

/-!
# D1220 / (b3): Q13198, L2: the class `{k : u ∣ rz + b^l k, rz + b^l k ≡ a (q)}` is one class mod `u' q`
-/

namespace D1220.B3

open scoped BigOperators Classical
open Finset

/-- **L2 (progression lemma).** If `u = g u'`, `g ∣ b^l`, `(u', b) = 1`, `(u, q) = 1`, `(q, b) = 1`
and `k1` solves `u ∣ rz + b^l k`, `rz + b^l k ≡ a (q)`, then the solutions are exactly
`k ≡ k1 (mod u' q)`. -/
theorem prog_class (b l rz u q a g u' k1 : ℕ) (hu : u = g * u') (hg : g ∣ b ^ l)
    (hg0 : 0 < g) (hu'b : Nat.Coprime u' b) (huq : Nat.Coprime u q) (hqb : Nat.Coprime q b)
    (h1 : u ∣ rz + b ^ l * k1 ∧ (rz + b ^ l * k1) % q = a % q) (k : ℕ) :
    (u ∣ rz + b ^ l * k ∧ (rz + b ^ l * k) % q = a % q) ↔
      (k : ℤ) ≡ (k1 : ℤ) [ZMOD ((u' * q : ℕ) : ℤ)] := by
  have hu'q : Nat.Coprime u' q := by
    subst hu; exact Nat.Coprime.coprime_dvd_left (Dvd.intro_left _ rfl) huq
  have hqBl : Nat.Coprime q (b ^ l) := Nat.Coprime.pow_right _ hqb
  obtain ⟨g2, hg2⟩ := hg
  have hg2cop : Nat.Coprime u' g2 := by
    have : Nat.Coprime u' (b ^ l) := Nat.Coprime.pow_right _ hu'b
    rw [hg2] at this
    exact Nat.Coprime.coprime_dvd_right (Dvd.intro_left _ rfl) this
  have cu'g2 : IsCoprime (u' : ℤ) (g2 : ℤ) := Nat.isCoprime_iff_coprime.2 hg2cop
  have cqb : IsCoprime (q : ℤ) ((b : ℤ) ^ l) := by
    have := Nat.isCoprime_iff_coprime.2 hqBl
    simpa using this
  have cu'q : IsCoprime (u' : ℤ) (q : ℤ) := Nat.isCoprime_iff_coprime.2 hu'q
  have hbl : (b : ℤ) ^ l = (g : ℤ) * g2 := by exact_mod_cast hg2
  rw [Int.modEq_iff_dvd]
  constructor
  · rintro ⟨hk, hkq⟩
    have hdiff : (u : ℤ) ∣ (b : ℤ) ^ l * ((k : ℤ) - k1) := by
      have a1 : (u : ℤ) ∣ ((rz + b ^ l * k : ℕ) : ℤ) := Int.natCast_dvd_natCast.2 hk
      have a2 : (u : ℤ) ∣ ((rz + b ^ l * k1 : ℕ) : ℤ) := Int.natCast_dvd_natCast.2 h1.1
      have := dvd_sub a1 a2
      push_cast at this
      convert this using 1; ring
    have hq1 : (q : ℤ) ∣ (b : ℤ) ^ l * ((k : ℤ) - k1) := by
      have e : (rz + b ^ l * k) % q = (rz + b ^ l * k1) % q := by rw [hkq, h1.2]
      have := (Nat.modEq_iff_dvd.1 e.symm)
      push_cast at this
      convert this using 1; ring
    have hu'd : (u' : ℤ) ∣ (k : ℤ) - k1 := by
      rw [hbl, hu] at hdiff
      push_cast at hdiff
      have h3 : (g : ℤ) * u' ∣ g * (g2 * ((k : ℤ) - k1)) := by convert hdiff using 1; ring
      have h4 := (mul_dvd_mul_iff_left (by exact_mod_cast hg0.ne' : (g : ℤ) ≠ 0)).1 h3
      rw [mul_comm] at h4
      exact cu'g2.dvd_of_dvd_mul_right h4
    have hqd : (q : ℤ) ∣ (k : ℤ) - k1 := cqb.dvd_of_dvd_mul_left hq1
    have := cu'q.mul_dvd hu'd hqd
    have h5 : ((u' * q : ℕ) : ℤ) ∣ (k : ℤ) - k1 := by push_cast; exact this
    have e3 : (k1 : ℤ) - k = -((k : ℤ) - k1) := by ring
    rw [e3]; exact (dvd_neg).2 h5
  · intro hk
    obtain ⟨s, hs⟩ := hk
    push_cast at hs
    have hk' : (k : ℤ) = k1 - u' * q * s := by linarith
    constructor
    · have : (u : ℤ) ∣ ((rz + b ^ l * k : ℕ) : ℤ) := by
        have a2 : (u : ℤ) ∣ ((rz + b ^ l * k1 : ℕ) : ℤ) := Int.natCast_dvd_natCast.2 h1.1
        have e : ((rz + b ^ l * k : ℕ) : ℤ) = ((rz + b ^ l * k1 : ℕ) : ℤ) -
            (u : ℤ) * (g2 * q * s) := by
          push_cast; rw [hk', hu, hbl]; push_cast; ring
        rw [e]; exact dvd_sub a2 (dvd_mul_right _ _)
      exact Int.natCast_dvd_natCast.1 this
    · have : (q : ℤ) ∣ ((rz + b ^ l * k1 : ℕ) : ℤ) - ((rz + b ^ l * k : ℕ) : ℤ) := by
        have e : ((rz + b ^ l * k1 : ℕ) : ℤ) - ((rz + b ^ l * k : ℕ) : ℤ) =
            (q : ℤ) * ((b : ℤ) ^ l * u' * s) := by
          push_cast; rw [hk']; ring
        rw [e]; exact dvd_mul_right _ _
      have e2 : (rz + b ^ l * k) ≡ (rz + b ^ l * k1) [MOD q] := (Nat.modEq_iff_dvd).2 (by
        push_cast at this ⊢; exact this)
      calc (rz + b ^ l * k) % q = (rz + b ^ l * k1) % q := e2
        _ = a % q := h1.2

end D1220.B3
