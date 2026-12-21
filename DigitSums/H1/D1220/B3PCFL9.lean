import DigitSums.H1.D1220.B3PCFL8

/-!
# D1220 / (b3): Q13198, the `b`-smooth part `s_u = gcd(u, b^u)` of `u`

(i) `g ∣ b^u`, `g ≤ 2^l` implies `g ∣ b^l`.
-/

namespace D1220.B3

open scoped BigOperators Classical
open Finset

theorem dvd_pow_of_le_two_pow (b u l g : ℕ) (hb : 2 ≤ b) (hg : g ∣ b ^ u) (hgl : g ≤ 2 ^ l) :
    g ∣ b ^ l := by
  have hg0 : g ≠ 0 := by
    rintro rfl
    have := pow_pos (show 0 < b by omega) u
    rw [zero_dvd_iff] at hg; omega
  have hb0 : b ≠ 0 := by omega
  rw [← Nat.factorization_le_iff_dvd hg0 (pow_ne_zero _ hb0)]
  intro p
  by_cases hp : p.Prime
  · have h1 : g.factorization p ≤ (b ^ u).factorization p :=
      (Nat.factorization_le_iff_dvd hg0 (pow_ne_zero _ hb0)).2 hg p
    rw [Nat.factorization_pow] at h1 ⊢
    simp only [Finsupp.smul_apply, smul_eq_mul] at h1 ⊢
    by_cases hpb : b.factorization p = 0
    · rw [hpb, mul_zero] at h1 ⊢; omega
    · have hv : g.factorization p ≤ l := by
        have h2 : p ^ g.factorization p ∣ g := Nat.ordProj_dvd g p
        have h3 : p ^ g.factorization p ≤ g := Nat.le_of_dvd (Nat.pos_of_ne_zero hg0) h2
        have h4 : 2 ^ g.factorization p ≤ p ^ g.factorization p :=
          Nat.pow_le_pow_left hp.two_le _
        have h5 : 2 ^ g.factorization p ≤ 2 ^ l := h4.trans (h3.trans hgl)
        exact (Nat.pow_le_pow_iff_right (by norm_num)).1 h5
      calc g.factorization p ≤ l := hv
        _ ≤ l * b.factorization p := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hpb)
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

/-- (ii) The cofactor `u / gcd(u, b^u)` is coprime to `b`. -/
theorem cofactor_coprime (b u : ℕ) (hb : 2 ≤ b) (hu : 0 < u) :
    Nat.Coprime (u / Nat.gcd u (b ^ u)) b := by
  set g := Nat.gcd u (b ^ u) with hgdef
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_left _ hu
  have hgu : g ∣ u := Nat.gcd_dvd_left _ _
  have hgb : g ∣ b ^ u := Nat.gcd_dvd_right _ _
  obtain ⟨u', hu'⟩ := hgu
  have hu'e : u / g = u' := by rw [hu']; exact Nat.mul_div_cancel_left _ hg0
  rw [hu'e]
  refine Nat.coprime_of_dvd fun p hp hpu' hpb => ?_
  have hb0 : b ≠ 0 := by omega
  have hpg : p * g ∣ u := ⟨u' / p, by
    obtain ⟨c, hc⟩ := hpu'
    rw [hu', hc, Nat.mul_div_cancel_left _ hp.pos]; ring⟩
  have hpgb : p * g ∣ b ^ u := by
    have hpg0 : p * g ≠ 0 := (Nat.mul_pos hp.pos hg0).ne'
    rw [← Nat.factorization_le_iff_dvd hpg0 (pow_ne_zero _ hb0)]
    intro r
    have hgr : g.factorization r ≤ (b ^ u).factorization r :=
      (Nat.factorization_le_iff_dvd hg0.ne' (pow_ne_zero _ hb0)).2 hgb r
    rw [Nat.factorization_mul hp.ne_zero hg0.ne', Finsupp.add_apply]
    by_cases hrp : r = p
    · subst hrp
      have h1 : (r * g).factorization r ≤ u.factorization r :=
        (Nat.factorization_le_iff_dvd (Nat.mul_pos hp.pos hg0).ne' hu.ne').2 hpg r
      rw [Nat.factorization_mul hp.ne_zero hg0.ne', Finsupp.add_apply] at h1
      have h2 : u.factorization r < u := by
        have := Nat.ordProj_dvd u r
        have h3 : r ^ u.factorization r ≤ u := Nat.le_of_dvd hu this
        exact (Nat.lt_pow_self hp.one_lt).trans_le h3
      rw [Nat.factorization_pow]
      simp only [Finsupp.smul_apply, smul_eq_mul]
      have h4 : 1 ≤ b.factorization r := (hp.dvd_iff_one_le_factorization hb0).1 hpb
      have : u ≤ u * b.factorization r := Nat.le_mul_of_pos_right _ h4
      omega
    · have h0 : p.factorization r = 0 := by
        rw [hp.factorization, Finsupp.single_apply, if_neg (Ne.symm hrp)]
      rw [h0, zero_add]; exact hgr
  have hdvd : p * g ∣ g := Nat.dvd_gcd hpg hpgb
  have := Nat.le_of_dvd hg0 hdvd
  have h2 := hp.two_le
  nlinarith

end D1220.B3
