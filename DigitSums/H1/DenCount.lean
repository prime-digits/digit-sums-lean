import Mathlib
/-!
# Paper 1 v4.3 `lem:den-count`

Let `q₀ ∣ s^∞` and write `h/s + j/q₀ = h_j/s_j` in lowest terms for `j mod q₀`
(`(h, s) = 1`). Then every prime factor of `s_j` divides `s`, `s_j ≤ s q₀`, and for
`κ ∈ {1/2, 1}` (here: every `κ ∈ [0, 1]`)
`q₀⁻¹ ∑_{j mod q₀} s_j^{-κ} ≤ τ(s) τ(q₀) s^{-κ}`.

Proof (a slight streamlining of the paper's prime-by-prime count, same statement):
* if `s_j = s_{j'} = d` then `q₀/g ∣ j - j'` with `g = (d, q₀)`, so at most `g` residues share `d`;
* `s ∣ lcm(s_j, q₀)` (because `h/s = h_j/s_j - j/q₀` and `(h, s) = 1`), so `g s ≤ s_j q₀`,
  hence `g s_j^{-κ} ≤ q₀ s^{-κ}` for `0 ≤ κ ≤ 1`;
* every `s_j` divides `s q₀`, and `τ(s q₀) ≤ τ(s) τ(q₀)`.
-/

open Finset

namespace DigitSums.H1.DenCount

/-- `h/s + j/q₀` as a rational. -/
def xj (h : ℤ) (s q0 j : ℕ) : ℚ := (h : ℚ) / s + (j : ℚ) / q0

/-- `s_j`: the reduced denominator of `h/s + j/q₀`. -/
def sj (h : ℤ) (s q0 j : ℕ) : ℕ := (xj h s q0 j).den

lemma den_intdiv_dvd (a : ℤ) (n : ℕ) : ((a : ℚ) / n).den ∣ n := by
  have := Rat.den_dvd a n
  rw [Rat.divInt_eq_div] at this
  push_cast at this
  exact_mod_cast this

lemma natdiv_den_dvd (a n : ℕ) : ((a : ℚ) / n).den ∣ n := by
  have := den_intdiv_dvd (a : ℤ) n
  simpa using this

lemma sj_dvd (h : ℤ) (s q0 j : ℕ) : sj h s q0 j ∣ s * q0 :=
  (Rat.add_den_dvd _ _).trans (Nat.mul_dvd_mul (den_intdiv_dvd h s) (natdiv_den_dvd j q0))

lemma sj_pos (h : ℤ) (s q0 j : ℕ) : 0 < sj h s q0 j := Rat.den_pos _

/-- `s_j ≤ s q₀`. -/
theorem sj_le (h : ℤ) (s q0 j : ℕ) (hs : 0 < s) (hq : 0 < q0) : sj h s q0 j ≤ s * q0 :=
  Nat.le_of_dvd (Nat.mul_pos hs hq) (sj_dvd h s q0 j)

/-- Every prime factor of `s_j` divides `s` (when every prime factor of `q₀` does). -/
theorem prime_dvd_s (h : ℤ) (s q0 j : ℕ) (hq0 : ∀ p : ℕ, p.Prime → p ∣ q0 → p ∣ s)
    (p : ℕ) (hp : p.Prime) (hpj : p ∣ sj h s q0 j) : p ∣ s := by
  rcases (Nat.Prime.dvd_mul hp).1 (hpj.trans (sj_dvd h s q0 j)) with h1 | h1
  · exact h1
  · exact hq0 p hp h1

lemma xj_mul_den (h : ℤ) (s q0 j : ℕ) :
    xj h s q0 j * (sj h s q0 j : ℚ) = ((xj h s q0 j).num : ℚ) := Rat.mul_den_eq_num _

/-- `g s ≤ s_j q₀` with `g = (s_j, q₀)`. -/
theorem gcd_mul_s_le (h : ℤ) (s q0 j : ℕ) (hs : 0 < s) (hq : 0 < q0)
    (hcop : IsCoprime h (s : ℤ)) :
    Nat.gcd (sj h s q0 j) q0 * s ≤ sj h s q0 j * q0 := by
  set d := sj h s q0 j with hd
  set g := Nat.gcd d q0 with hg
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_right _ hq
  obtain ⟨e, he⟩ : g ∣ d := Nat.gcd_dvd_left d q0
  obtain ⟨m, hm⟩ : g ∣ q0 := Nat.gcd_dvd_right d q0
  have hmpos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · rw [h0, mul_zero] at hm; omega
    · exact h0
  obtain ⟨z, hz⟩ : ∃ z : ℤ, xj h s q0 j * (d : ℚ) = z := ⟨_, xj_mul_den h s q0 j⟩
  unfold xj at hz
  have hsQ : (s : ℚ) ≠ 0 := by exact_mod_cast hs.ne'
  have hqQ : (q0 : ℚ) ≠ 0 := by exact_mod_cast hq.ne'
  have hz' : (h : ℚ) * q0 * d + j * s * d = z * s * q0 := by
    field_simp at hz; linear_combination hz
  have hq0c : (q0 : ℚ) = g * m := by exact_mod_cast hm
  have hdc : (d : ℚ) = g * e := by exact_mod_cast he
  have hgQ : (g : ℚ) ≠ 0 := by exact_mod_cast hgpos.ne'
  -- `h (d m) = (z m - j e) s`
  have hkey : (h : ℚ) * (d * m) = ((z * m - j * e : ℤ) : ℚ) * s := by
    push_cast
    have h2 : (g : ℚ) * ((h : ℚ) * (d * m)) = g * ((z * m - j * e) * s) := by
      have := hz'; rw [hq0c, hdc] at this; rw [hdc]; linear_combination this
    exact mul_left_cancel₀ hgQ h2
  have hkeyZ : h * ((d * m : ℕ) : ℤ) = (z * m - j * e) * s := by
    have : ((h * ((d * m : ℕ) : ℤ) : ℤ) : ℚ) = (((z * m - j * e) * s : ℤ) : ℚ) := by
      push_cast at hkey ⊢; linarith [hkey]
    exact_mod_cast this
  have hsdvd : (s : ℤ) ∣ h * ((d * m : ℕ) : ℤ) := ⟨z * m - j * e, by rw [hkeyZ]; ring⟩
  have hsdvd' : (s : ℤ) ∣ ((d * m : ℕ) : ℤ) := hcop.symm.dvd_of_dvd_mul_left hsdvd
  have hsdvdN : s ∣ d * m := by exact_mod_cast hsdvd'
  have hdpos : 0 < d := sj_pos h s q0 j
  have hsle : s ≤ d * m := Nat.le_of_dvd (Nat.mul_pos hdpos hmpos) hsdvdN
  calc g * s ≤ g * (d * m) := Nat.mul_le_mul_left _ hsle
    _ = d * (g * m) := by ring
    _ = d * q0 := by rw [← hm]

/-- At most `g = (d, q₀)` residues `j mod q₀` have `s_j = d`. -/
theorem card_fiber_le (h : ℤ) (s q0 : ℕ) (hq : 0 < q0) (d : ℕ) :
    #{j ∈ range q0 | sj h s q0 j = d} ≤ Nat.gcd d q0 := by
  set S := {j ∈ range q0 | sj h s q0 j = d}
  rcases S.eq_empty_or_nonempty with hS | ⟨j0, hj0⟩
  · rw [hS]; simp
  have hj0' := (mem_filter.1 hj0)
  have hdpos : 0 < d := hj0'.2 ▸ sj_pos h s q0 j0
  set g := Nat.gcd d q0 with hg
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_right _ hq
  obtain ⟨e, he⟩ : g ∣ d := Nat.gcd_dvd_left d q0
  obtain ⟨m, hm⟩ : g ∣ q0 := Nat.gcd_dvd_right d q0
  have hmpos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · rw [h0, mul_zero] at hm; omega
    · exact h0
  have hcopme : Nat.Coprime m e := by
    have := Nat.coprime_div_gcd_div_gcd (m := d) (n := q0) hgpos
    rw [← hg] at this
    have h1 : d / g = e := by rw [he]; exact Nat.mul_div_cancel_left e hgpos
    have h2 : q0 / g = m := by rw [hm]; exact Nat.mul_div_cancel_left m hgpos
    rw [h1, h2] at this; exact this.symm
  have hqQ : (q0 : ℚ) ≠ 0 := by exact_mod_cast hq.ne'
  have hgQ : (g : ℚ) ≠ 0 := by exact_mod_cast hgpos.ne'
  -- every `j ∈ S` is `≡ j₀ (mod m)`
  have hmod : ∀ j ∈ S, j % m = j0 % m := by
    intro j hj
    have hj' := mem_filter.1 hj
    obtain ⟨z1, h1⟩ : ∃ z : ℤ, xj h s q0 j * (d : ℚ) = z :=
      ⟨_, hj'.2 ▸ xj_mul_den h s q0 j⟩
    obtain ⟨z0, h0⟩ : ∃ z : ℤ, xj h s q0 j0 * (d : ℚ) = z :=
      ⟨_, hj0'.2 ▸ xj_mul_den h s q0 j0⟩
    unfold xj at h1 h0
    have hdiff : ((j : ℚ) - j0) * d = (z1 - z0) * q0 := by
      have : ((j : ℚ) / q0 - j0 / q0) * d = z1 - z0 := by linear_combination h1 - h0
      field_simp at this; linear_combination this
    have hq0c : (q0 : ℚ) = g * m := by exact_mod_cast hm
    have hdc : (d : ℚ) = g * e := by exact_mod_cast he
    have hdiff2 : ((j : ℚ) - j0) * e = (z1 - z0) * m := by
      rw [hq0c, hdc] at hdiff
      have : (g : ℚ) * (((j : ℚ) - j0) * e) = g * ((z1 - z0) * m) := by linear_combination hdiff
      exact mul_left_cancel₀ hgQ this
    have hZ : ((j : ℤ) - j0) * e = (z1 - z0) * m := by exact_mod_cast hdiff2
    have hdvd : (m : ℤ) ∣ ((j : ℤ) - j0) * e := ⟨z1 - z0, by rw [hZ]; ring⟩
    have hcopZ : IsCoprime (m : ℤ) (e : ℤ) := Nat.isCoprime_iff_coprime.2 hcopme
    have hdvd' : (m : ℤ) ∣ (j : ℤ) - j0 := hcopZ.dvd_of_dvd_mul_right hdvd
    exact (Nat.modEq_iff_dvd.2 hdvd').symm
  calc #S ≤ #(range g) := by
        refine card_le_card_of_injOn (fun j => j / m) ?_ ?_
        · intro j hj
          have hjq : j < q0 := mem_range.1 (mem_filter.1 hj).1
          simp only [coe_range, Set.mem_Iio]
          rw [Nat.div_lt_iff_lt_mul hmpos]
          calc j < q0 := hjq
            _ = g * m := hm
        · intro a ha b hb hab
          have h1 := Nat.div_add_mod a m
          have h2 := Nat.div_add_mod b m
          have ha' := hmod a ha
          have hb' := hmod b hb
          simp only at hab
          rw [← h1, ← h2, hab, ha', hb']
    _ = g := card_range g

/-- `τ(m n) ≤ τ(m) τ(n)`. -/
lemma card_divisors_mul_le (m n : ℕ) :
    #(Nat.divisors (m * n)) ≤ #(Nat.divisors m) * #(Nat.divisors n) := by
  rcases Nat.eq_zero_or_pos m with hm | hm
  · simp [hm]
  rcases Nat.eq_zero_or_pos n with hn | hn
  · simp [hn]
  calc #(Nat.divisors (m * n))
      ≤ #((Nat.divisors m ×ˢ Nat.divisors n).image (fun p => p.1 * p.2)) := by
        apply card_le_card
        intro k hk
        rw [Nat.mem_divisors] at hk
        obtain ⟨k1, k2, h1, h2, rfl⟩ := Nat.dvd_mul.1 hk.1
        refine mem_image.2 ⟨(k1, k2), ?_, rfl⟩
        simp [Nat.mem_divisors, h1, h2, hm.ne', hn.ne']
    _ ≤ #(Nat.divisors m ×ˢ Nat.divisors n) := card_image_le
    _ = _ := card_product _ _

/-- **`lem:den-count`** (Paper 1 v4.3): for `0 ≤ κ ≤ 1` (in particular `κ ∈ {1/2, 1}`),
`q₀⁻¹ ∑_{j < q₀} s_j^{-κ} ≤ τ(s) τ(q₀) s^{-κ}`. Together with `prime_dvd_s` and `sj_le`. -/
theorem den_count (h : ℤ) (s q0 : ℕ) (hs : 0 < s) (hq : 0 < q0)
    (hcop : IsCoprime h (s : ℤ)) (κ : ℝ) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) :
    (1 / (q0 : ℝ)) * ∑ j ∈ range q0, (sj h s q0 j : ℝ) ^ (-κ) ≤
      (#(Nat.divisors s) : ℝ) * #(Nat.divisors q0) * (s : ℝ) ^ (-κ) := by
  have hqR : (0 : ℝ) < q0 := by exact_mod_cast hq
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  set I := (range q0).image (sj h s q0)
  -- term bound
  have hterm : ∀ d ∈ I, (Nat.gcd d q0 : ℝ) * (d : ℝ) ^ (-κ) ≤ q0 * (s : ℝ) ^ (-κ) := by
    intro d hd
    obtain ⟨j, -, rfl⟩ := mem_image.1 hd
    set d := sj h s q0 j
    have hdpos : (0 : ℝ) < d := by exact_mod_cast sj_pos h s q0 j
    have hgs : (Nat.gcd d q0 : ℝ) * s ≤ d * q0 := by exact_mod_cast gcd_mul_s_le h s q0 j hs hq hcop
    have hgq : (Nat.gcd d q0 : ℝ) ≤ q0 := by exact_mod_cast Nat.gcd_le_right d hq
    have hgle : (Nat.gcd d q0 : ℝ) ≤ q0 * (d / s) ^ κ := by
      rcases le_or_gt (s : ℝ) d with hds | hds
      · have : 1 ≤ (d / s : ℝ) ^ κ := Real.one_le_rpow ((one_le_div hsR).2 hds) hκ0
        nlinarith
      · have hx0 : 0 < (d / s : ℝ) := div_pos hdpos hsR
        have hx1 : (d / s : ℝ) ≤ 1 := (div_le_one hsR).2 hds.le
        have hpow : (d / s : ℝ) ≤ (d / s : ℝ) ^ κ := by
          have := Real.rpow_le_rpow_of_exponent_ge hx0 hx1 hκ1
          rwa [Real.rpow_one] at this
        have h1 : (Nat.gcd d q0 : ℝ) ≤ q0 * (d / s) := by
          rw [mul_div_assoc', le_div_iff₀ hsR]; linarith
        calc (Nat.gcd d q0 : ℝ) ≤ q0 * (d / s) := h1
          _ ≤ q0 * (d / s) ^ κ := mul_le_mul_of_nonneg_left hpow hqR.le
    have hdk : 0 < (d : ℝ) ^ (-κ) := Real.rpow_pos_of_pos hdpos _
    calc (Nat.gcd d q0 : ℝ) * (d : ℝ) ^ (-κ) ≤ q0 * (d / s) ^ κ * (d : ℝ) ^ (-κ) :=
          mul_le_mul_of_nonneg_right hgle hdk.le
      _ = q0 * (s : ℝ) ^ (-κ) := by
          rw [Real.div_rpow hdpos.le hsR.le, Real.rpow_neg hdpos.le, Real.rpow_neg hsR.le]
          have : (d : ℝ) ^ κ ≠ 0 := (Real.rpow_pos_of_pos hdpos κ).ne'
          field_simp
  -- image is inside the divisors of `s q₀`
  have hIcard : (#I : ℝ) ≤ (#(Nat.divisors s) : ℝ) * #(Nat.divisors q0) := by
    have h1 : #I ≤ #(Nat.divisors (s * q0)) := by
      apply card_le_card
      intro d hd
      obtain ⟨j, -, rfl⟩ := mem_image.1 hd
      exact Nat.mem_divisors.2 ⟨sj_dvd h s q0 j, (Nat.mul_pos hs hq).ne'⟩
    exact_mod_cast h1.trans (card_divisors_mul_le s q0)
  have hsum : ∑ j ∈ range q0, (sj h s q0 j : ℝ) ^ (-κ) ≤ #I * (q0 * (s : ℝ) ^ (-κ)) := by
    rw [Finset.sum_comp (fun d : ℕ => (d : ℝ) ^ (-κ)) (sj h s q0)]
    calc ∑ d ∈ I, #{j ∈ range q0 | sj h s q0 j = d} • (d : ℝ) ^ (-κ)
        ≤ ∑ d ∈ I, (Nat.gcd d q0 : ℝ) * (d : ℝ) ^ (-κ) := by
          refine sum_le_sum fun d hd => ?_
          rw [nsmul_eq_mul]
          have hdpos : 0 < d := by
            obtain ⟨j, -, rfl⟩ := mem_image.1 hd; exact sj_pos h s q0 j
          apply mul_le_mul_of_nonneg_right _ (Real.rpow_pos_of_pos (by exact_mod_cast hdpos) _).le
          exact_mod_cast card_fiber_le h s q0 hq d
      _ ≤ ∑ _d ∈ I, (q0 * (s : ℝ) ^ (-κ)) := sum_le_sum hterm
      _ = #I * (q0 * (s : ℝ) ^ (-κ)) := by rw [sum_const, nsmul_eq_mul]
  have hsk : 0 ≤ (s : ℝ) ^ (-κ) := (Real.rpow_pos_of_pos hsR _).le
  calc (1 / (q0 : ℝ)) * ∑ j ∈ range q0, (sj h s q0 j : ℝ) ^ (-κ)
      ≤ (1 / (q0 : ℝ)) * (#I * (q0 * (s : ℝ) ^ (-κ))) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = #I * (s : ℝ) ^ (-κ) := by field_simp
    _ ≤ (#(Nat.divisors s) : ℝ) * #(Nat.divisors q0) * (s : ℝ) ^ (-κ) :=
        mul_le_mul_of_nonneg_right hIcard hsk

/-- **`lem:den-count`, all three claims** (Paper 1 v4.3): `q₀ ∣ s^∞` (every prime factor of `q₀`
divides `s`), `(h, s) = 1`. -/
theorem lem_den_count (h : ℤ) (s q0 : ℕ) (hs : 0 < s) (hq : 0 < q0)
    (hq0 : ∀ p : ℕ, p.Prime → p ∣ q0 → p ∣ s) (hcop : IsCoprime h (s : ℤ)) :
    (∀ j p : ℕ, p.Prime → p ∣ sj h s q0 j → p ∣ s) ∧
    (∀ j : ℕ, sj h s q0 j ≤ s * q0) ∧
    (∀ κ : ℝ, (κ = 1 / 2 ∨ κ = 1) →
      (1 / (q0 : ℝ)) * ∑ j ∈ range q0, (sj h s q0 j : ℝ) ^ (-κ) ≤
        (#(Nat.divisors s) : ℝ) * #(Nat.divisors q0) * (s : ℝ) ^ (-κ)) :=
  ⟨fun j p hp hpj => prime_dvd_s h s q0 j hq0 p hp hpj, fun j => sj_le h s q0 j hs hq,
    fun κ hκ => den_count h s q0 hs hq hcop κ (by rcases hκ with rfl | rfl <;> norm_num)
      (by rcases hκ with rfl | rfl <;> norm_num)⟩

end DigitSums.H1.DenCount

#print axioms DigitSums.H1.DenCount.den_count
#print axioms DigitSums.H1.DenCount.lem_den_count
#print axioms DigitSums.H1.DenCount.prime_dvd_s
#print axioms DigitSums.H1.DenCount.sj_le
