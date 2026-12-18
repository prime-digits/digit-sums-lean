import DigitSums.H4P.SpecHL

/-!
# HL_WPrimary — blueprint node T7e (separation of rational centres; `W`-primary collapse)

Paper: `notes/duet/inputs-h4-paper/H4-reframed-v3-r10362.tex` (v3), proof of
`lem:parseval-collapse`, lines 363–365:
* line 363: "two distinct rational centers in `𝔐'_{b,D}` are separated by `≫ L^{-2b}`
  `≫ (N')^{-1/2}`. Thus the rapid decay of `K_{N'}(β - α)` forces
  `a₁/q₁ + a/q ≡ a₂/q₂ (mod 1)` (up to `O_w(L^{-A})`)."
* line 365: "Because `(q₁, W) = 1` and `(q₂, W) = 1`, the difference
  `a/q ≡ a₂/q₂ - a₁/q₁ (mod 1)` must have reduced denominator coprime to `W`. This forces
  `q_W ∣ a`, so at most `q_⊥` values of `a mod q` survive."
(`q = q_W q_⊥`, every prime factor of `q_W` divides `W`, `(q_⊥, W) = 1`.)

What is proved (PROVED, complete proofs), all exact (no asymptotics):
* `dvd_of_distZ_lt` : if `‖A/Q‖ < 1/Q` (`‖·‖` = distance to `ℤ`, `distZ`) then `Q ∣ A`.
* `centre_separation` : two rationals `a₁/q₁`, `a₂/q₂` that are distinct mod `1` satisfy
  `‖a₁/q₁ - a₂/q₂‖ ≥ 1/(q₁q₂)` (with `q₁, q₂ ≤ L^b` this is the `≫ L^{-2b}` of line 363).
* `centre_forced` : if `‖a₁/q₁ + a/q - a₂/q₂‖ < 1/(q₁ q q₂)` then
  `a₁/q₁ + a/q ≡ a₂/q₂ (mod 1)` exactly (the precise form of "forces … up to `O(L^{-A})`": once
  the error is below `1/(q₁ q q₂)`, the congruence is exact).
* `wprimary_dvd` : `(q₁,W) = (q₂,W) = 1` and `a/q ≡ a₂/q₂ - a₁/q₁ (mod 1)` imply `q_W ∣ a`.
* `card_multiples` / `card_surviving_le` : at most `q_⊥` residues `a ∈ {0,…,q-1}` survive.

The asymptotic comparison `L^{-2b} ≫ (N')^{-1/2}` (a power of `X` against a power of `log X`)
is not part of this node.
-/

open Finset

namespace H4P.HL

open H4P.SpecHL

/-- If the distance of `A/Q` to the nearest integer is `< 1/Q`, then `Q ∣ A`. -/
theorem dvd_of_distZ_lt (A : ℤ) (Q : ℕ) (hQ : 0 < Q) (h : distZ ((A : ℝ) / Q) < 1 / Q) :
    (Q : ℤ) ∣ A := by
  unfold distZ at h
  set m := round ((A : ℝ) / Q)
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  have h1 : |(A : ℝ) - m * Q| < 1 := by
    have : (A : ℝ) - m * Q = ((A : ℝ) / Q - m) * Q := by field_simp
    rw [this, abs_mul, abs_of_pos hQ']
    calc |(A : ℝ) / Q - m| * Q < 1 / Q * Q := by gcongr
      _ = 1 := by field_simp
  have h2 : |A - m * (Q : ℤ)| < 1 := by
    have : ((|A - m * (Q : ℤ)| : ℤ) : ℝ) < 1 := by push_cast; exact h1
    exact_mod_cast this
  rw [Int.abs_lt_one_iff, sub_eq_zero] at h2
  exact ⟨m, by rw [h2]; ring⟩

/-- **Separation of rational centres** (v3 line 363): if `a₁/q₁ ≢ a₂/q₂ (mod 1)` then
`‖a₁/q₁ - a₂/q₂‖ ≥ 1/(q₁q₂)`. -/
theorem centre_separation (a₁ a₂ : ℤ) (q₁ q₂ : ℕ) (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    (hne : ¬ ∃ k : ℤ, (a₁ : ℝ) / q₁ - (a₂ : ℝ) / q₂ = k) :
    1 / ((q₁ : ℝ) * q₂) ≤ distZ ((a₁ : ℝ) / q₁ - (a₂ : ℝ) / q₂) := by
  by_contra hlt
  push_neg at hlt
  have hq₁' : (q₁ : ℝ) ≠ 0 := by positivity
  have hq₂' : (q₂ : ℝ) ≠ 0 := by positivity
  have heq : (a₁ : ℝ) / q₁ - (a₂ : ℝ) / q₂ = ((a₁ * q₂ - a₂ * q₁ : ℤ) : ℝ) / ((q₁ * q₂ : ℕ) : ℝ) := by
    push_cast; field_simp
  rw [heq] at hlt
  have hd := dvd_of_distZ_lt (a₁ * q₂ - a₂ * q₁) (q₁ * q₂) (by positivity)
    (by push_cast at hlt ⊢; exact hlt)
  obtain ⟨k, hk⟩ := hd
  apply hne
  refine ⟨k, ?_⟩
  rw [heq, hk]; push_cast; field_simp

/-- **The centres are forced** (v3 line 363): if `‖a₁/q₁ + a/q - a₂/q₂‖ < 1/(q₁ q q₂)` then
`a₁/q₁ + a/q - a₂/q₂ ∈ ℤ`. -/
theorem centre_forced (a₁ a a₂ : ℤ) (q₁ q q₂ : ℕ) (hq₁ : 0 < q₁) (hq : 0 < q) (hq₂ : 0 < q₂)
    (h : distZ ((a₁ : ℝ) / q₁ + (a : ℝ) / q - (a₂ : ℝ) / q₂) < 1 / ((q₁ : ℝ) * q * q₂)) :
    ∃ k : ℤ, (a₁ : ℝ) / q₁ + (a : ℝ) / q - (a₂ : ℝ) / q₂ = k := by
  have hq₁' : (q₁ : ℝ) ≠ 0 := by positivity
  have hq' : (q : ℝ) ≠ 0 := by positivity
  have hq₂' : (q₂ : ℝ) ≠ 0 := by positivity
  have heq : (a₁ : ℝ) / q₁ + (a : ℝ) / q - (a₂ : ℝ) / q₂ =
      ((a₁ * q * q₂ + a * q₁ * q₂ - a₂ * q₁ * q : ℤ) : ℝ) / ((q₁ * q * q₂ : ℕ) : ℝ) := by
    rw [eq_div_iff (by positivity)]
    push_cast
    field_simp
  rw [heq] at h
  obtain ⟨k, hk⟩ := dvd_of_distZ_lt (a₁ * q * q₂ + a * q₁ * q₂ - a₂ * q₁ * q) (q₁ * q * q₂)
    (by positivity) (by simp only [Nat.cast_mul] at h ⊢; exact h)
  refine ⟨k, ?_⟩
  rw [heq, hk]
  have : ((q₁ * q * q₂ : ℕ) : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp

/-- **`W`-primary collapse** (v3 line 365). Let `q = q_W q_⊥` where every prime factor of `q_W`
divides `W`, and let `(q₁, W) = (q₂, W) = 1`. If `a/q ≡ a₂/q₂ - a₁/q₁ (mod 1)` then `q_W ∣ a`. -/
theorem wprimary_dvd (W qW qperp q₁ q₂ : ℕ) (a a₁ a₂ : ℤ)
    (hqW : ∀ p : ℕ, p.Prime → p ∣ qW → p ∣ W) (hq₁W : Nat.Coprime q₁ W) (hq₂W : Nat.Coprime q₂ W)
    (hq : 0 < qW * qperp) (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    (hcong : ∃ k : ℤ, (a : ℝ) / ((qW * qperp : ℕ) : ℝ) = (a₂ : ℝ) / q₂ - (a₁ : ℝ) / q₁ + k) :
    (qW : ℤ) ∣ a := by
  obtain ⟨k, hk⟩ := hcong
  set q := qW * qperp with hqdef
  have hq' : (q : ℝ) ≠ 0 := by positivity
  have hq₁' : (q₁ : ℝ) ≠ 0 := by positivity
  have hq₂' : (q₂ : ℝ) ≠ 0 := by positivity
  -- clear denominators: `a q₁ q₂ = q (a₂ q₁ - a₁ q₂ + k q₁ q₂)`
  have hint : a * (q₁ * q₂ : ℕ) = (q : ℤ) * (a₂ * q₁ - a₁ * q₂ + k * q₁ * q₂) := by
    have : (a : ℝ) * ((q₁ * q₂ : ℕ) : ℝ) = (q : ℝ) * (a₂ * q₁ - a₁ * q₂ + k * q₁ * q₂) := by
      field_simp at hk; push_cast; linear_combination hk
    exact_mod_cast this
  have hdvd : (qW : ℤ) ∣ ((q₁ * q₂ : ℕ) : ℤ) * a := by
    rw [mul_comm, hint, hqdef]; push_cast
    exact Dvd.dvd.mul_right (dvd_mul_right _ _) _
  have hcop : Nat.Coprime qW (q₁ * q₂) := by
    refine Nat.coprime_of_dvd fun p hp hpW hpq => ?_
    have hpW' := hqW p hp hpW
    rcases (Nat.Prime.dvd_mul hp).1 hpq with h1 | h1
    · exact hp.one_lt.ne' (Nat.Coprime.eq_one_of_dvd (Nat.Coprime.coprime_dvd_left h1 hq₁W) hpW')
    · exact hp.one_lt.ne' (Nat.Coprime.eq_one_of_dvd (Nat.Coprime.coprime_dvd_left h1 hq₂W) hpW')
  exact (Nat.isCoprime_iff_coprime.2 hcop).dvd_of_dvd_mul_left hdvd

/-- `#{a ∈ {0,…,q_W q_⊥ - 1} : q_W ∣ a} = q_⊥`. -/
theorem card_multiples (qW qperp : ℕ) (hqW : 0 < qW) :
    ((range (qW * qperp)).filter (fun a => qW ∣ a)).card = qperp := by
  have : (range (qW * qperp)).filter (fun a => qW ∣ a) = (range qperp).image (fun j => qW * j) := by
    ext a
    simp only [mem_filter, mem_range, mem_image]
    constructor
    · rintro ⟨h1, j, rfl⟩
      exact ⟨j, by nlinarith, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨by nlinarith, dvd_mul_right _ _⟩
  rw [this, card_image_of_injective _ (fun x y hxy => Nat.eq_of_mul_eq_mul_left hqW hxy),
    card_range]

open scoped Classical in
/-- **At most `q_⊥` values of `a mod q` survive** (v3 line 365): the residues
`a ∈ {0,…,q-1}` for which `a/q ≡ a₂/q₂ - a₁/q₁ (mod 1)` for some `a₁, a₂ ∈ ℤ` and some
`q₁, q₂ ≥ 1` coprime to `W` number at most `q_⊥`. -/
theorem card_surviving_le (W qW qperp : ℕ) (hqW0 : 0 < qW) (hqp : 0 < qperp)
    (hqW : ∀ p : ℕ, p.Prime → p ∣ qW → p ∣ W) :
    ((range (qW * qperp)).filter (fun a : ℕ => ∃ (q₁ q₂ : ℕ) (a₁ a₂ k : ℤ), 0 < q₁ ∧ 0 < q₂ ∧
      Nat.Coprime q₁ W ∧ Nat.Coprime q₂ W ∧
      ((a : ℤ) : ℝ) / ((qW * qperp : ℕ) : ℝ) = (a₂ : ℝ) / q₂ - (a₁ : ℝ) / q₁ + k)).card ≤ qperp := by
  refine le_of_le_of_eq (card_le_card fun a ha => ?_) (card_multiples qW qperp hqW0)
  simp only [mem_filter] at ha ⊢
  obtain ⟨hr, q₁, q₂, a₁, a₂, k, hq₁, hq₂, h1, h2, hk⟩ := ha
  refine ⟨hr, ?_⟩
  have := wprimary_dvd W qW qperp q₁ q₂ a a₁ a₂ hqW h1 h2 (by positivity) hq₁ hq₂ ⟨k, hk⟩
  exact_mod_cast this

end H4P.HL

#print axioms H4P.HL.dvd_of_distZ_lt
#print axioms H4P.HL.centre_separation
#print axioms H4P.HL.centre_forced
#print axioms H4P.HL.wprimary_dvd
#print axioms H4P.HL.card_surviving_le
