import Mathlib
import DigitSums.H1.Defs

open Finset
open scoped BigOperators
noncomputable section
namespace DigitSums.H1

namespace ProgressionProjectionAux

lemma emod_aux (a b : ℤ) : a % b + b * (a / b) = a := by
  rw [Int.emod_def]; ring

lemma e_add (x y : ℝ) : Spec.e (x + y) = Spec.e x * Spec.e y := by
  unfold Spec.e
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma e_intCast (z : ℤ) : Spec.e (z : ℝ) = 1 := by
  unfold Spec.e
  rw [Complex.exp_eq_one_iff]
  exact ⟨z, by push_cast; ring⟩

lemma e_nat_mul (t : ℕ) (x : ℝ) : Spec.e ((t : ℝ) * x) = Spec.e x ^ t := by
  unfold Spec.e
  rw [← Complex.exp_natCast_mul]
  congr 1
  push_cast
  ring

lemma e_eq_one_iff (x : ℝ) : Spec.e x = 1 ↔ ∃ z : ℤ, x = z := by
  unfold Spec.e
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨z, ?_⟩
    have h2 : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have : ((x : ℂ)) = (z : ℂ) := by
      apply mul_right_cancel₀ h2
      rw [← hz]; ring
    exact_mod_cast this
  · rintro ⟨z, rfl⟩
    exact ⟨z, by push_cast; ring⟩

/-- Fourier sum over the progression. -/
lemma inner (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) (w0 : ℤ) (k : ℕ) :
    ∑ y ∈ Finset.range (m * n),
        (if (m : ℤ) ∣ (y : ℤ) - w0 then (1 : ℂ) else 0)
          * Spec.e (-((k : ℝ) * (y : ℝ)) / ((m * n : ℕ) : ℝ))
      = if n ∣ k then (n : ℂ) * Spec.e (-((k : ℝ) * (w0 : ℝ)) / ((m * n : ℕ) : ℝ)) else 0 := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set a : ℕ := (w0 % (m : ℤ)).toNat with ha_def
  have ha : (a : ℤ) = w0 % (m : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast (by omega : m ≠ 0)))
  have ha_lt : a < m := by
    have := Int.emod_lt_of_pos w0 (by exact_mod_cast hm : (0 : ℤ) < m)
    omega
  have hset : (Finset.range (m * n)).filter (fun y : ℕ => (m : ℤ) ∣ (y : ℤ) - w0)
      = (Finset.range n).image (fun t => a + m * t) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hy, hd⟩
      refine ⟨y / m, Nat.div_lt_of_lt_mul hy, ?_⟩
      have h1 : w0 ≡ (y : ℤ) [ZMOD (m : ℤ)] := (Int.modEq_iff_dvd.mpr hd)
      have h2 : w0 % (m : ℤ) = (y : ℤ) % (m : ℤ) := h1
      have h3 : a = y % m := by
        have : (a : ℤ) = ((y % m : ℕ) : ℤ) := by rw [ha, h2]; push_cast; rfl
        exact_mod_cast this
      rw [h3]
      exact Nat.mod_add_div y m
    · rintro ⟨t, ht, rfl⟩
      refine ⟨?_, ?_⟩
      · have : m * t + m ≤ m * n := by
          have : m * (t + 1) ≤ m * n := Nat.mul_le_mul_left m ht
          linarith
        omega
      · refine ⟨(t : ℤ) - w0 / (m : ℤ), ?_⟩
        have := emod_aux w0 (m : ℤ)
        push_cast
        rw [ha]
        linarith
  simp_rw [ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_filter, hset, Finset.sum_image]
  swap
  · intro s _ t _ h
    have : m * s = m * t := by simpa using h
    exact Nat.eq_of_mul_eq_mul_left hm this
  -- rewrite the summand
  have hterm : ∀ t : ℕ, Spec.e (-((k : ℝ) * ((a + m * t : ℕ) : ℝ)) / ((m * n : ℕ) : ℝ))
      = Spec.e (-((k : ℝ) * (a : ℝ)) / ((m * n : ℕ) : ℝ))
        * Spec.e (-((k : ℝ)) / n) ^ t := by
    intro t
    rw [← e_nat_mul, ← e_add]
    congr 1
    push_cast
    field_simp
    ring
  simp_rw [hterm]
  rw [← Finset.mul_sum]
  split_ifs with hk
  · obtain ⟨j, rfl⟩ := hk
    have hz : Spec.e (-((n * j : ℕ) : ℝ) / n) = 1 := by
      have : -((n * j : ℕ) : ℝ) / n = ((-(j : ℤ) : ℤ) : ℝ) := by
        push_cast; field_simp
      rw [this]; exact e_intCast _
    rw [hz]
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    rw [mul_comm]
    congr 1
    -- e(-(k a)/M) = e(-(k w0)/M)
    have hw : (w0 : ℝ) - a = (m : ℝ) * ((w0 / (m : ℤ) : ℤ) : ℝ) := by
      have := emod_aux w0 (m : ℤ)
      have h' : (w0 : ℝ) = (a : ℝ) + (m : ℝ) * ((w0 / (m : ℤ) : ℤ) : ℝ) := by
        have : ((w0 % (m : ℤ) + (m : ℤ) * (w0 / (m : ℤ)) : ℤ) : ℝ) = (w0 : ℝ) := by
          exact_mod_cast this
        rw [← this, ← ha]; push_cast; ring
      linarith
    have : -(((n * j : ℕ) : ℝ) * (a : ℝ)) / ((m * n : ℕ) : ℝ)
        = -(((n * j : ℕ) : ℝ) * (w0 : ℝ)) / ((m * n : ℕ) : ℝ)
          + (((j * (w0 / (m : ℤ)) : ℤ)) : ℝ) := by
      push_cast
      have : (a : ℝ) = w0 - m * ((w0 / (m : ℤ) : ℤ) : ℝ) := by linarith
      rw [this]
      field_simp
      ring
    rw [this, e_add, e_intCast, mul_one]
  · have hne : Spec.e (-((k : ℝ)) / n) ≠ 1 := by
      intro h
      obtain ⟨z, hz⟩ := (e_eq_one_iff _).mp h
      apply hk
      have h1 : -(k : ℝ) = z * n := by
        field_simp at hz; linarith
      have h2 : -(k : ℤ) = z * n := by exact_mod_cast h1
      exact Int.natCast_dvd_natCast.mp ⟨-z, by linarith⟩
    have hpow : Spec.e (-((k : ℝ)) / n) ^ n = 1 := by
      rw [← e_nat_mul]
      have : (n : ℝ) * (-((k : ℝ)) / n) = ((-(k : ℤ) : ℤ) : ℝ) := by
        push_cast; field_simp
      rw [this]; exact e_intCast _
    have := geom_sum_eq hne n
    rw [hpow, sub_self, zero_div] at this
    rw [this, mul_zero]

lemma group (m : ℕ) (hm : 1 ≤ m) (T : ℝ) (u : ℤ) :
    ∑ j ∈ (Finset.range m).filter (fun j : ℕ => T ≤ ((m / Nat.gcd j m : ℕ) : ℝ)),
        Spec.e ((j : ℝ) * (u : ℝ) / (m : ℝ))
      = ∑ r ∈ m.divisors.filter (fun r : ℕ => T ≤ (r : ℝ)), ramanujan r u := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun j : ℕ => m / Nat.gcd j m)
    (t := m.divisors.filter (fun r : ℕ => T ≤ (r : ℝ)))]
  · apply Finset.sum_congr rfl
    intro r hr
    rw [Finset.mem_filter, Nat.mem_divisors] at hr
    obtain ⟨⟨⟨q, hq⟩, -⟩, hTr⟩ := hr
    have hr0 : 0 < r := by
      rcases Nat.eq_zero_or_pos r with h | h
      · subst h; omega
      · exact h
    have hq0 : 0 < q := by
      rcases Nat.eq_zero_or_pos q with h | h
      · subst h; omega
      · exact h
    have hmq : m / q = r := by rw [hq]; exact Nat.mul_div_cancel r hq0
    unfold ramanujan
    symm
    apply Finset.sum_bij (fun k _ => q * k)
    · intro k hk
      rw [Finset.mem_filter, Finset.mem_range] at hk
      have hg : Nat.gcd (q * k) m = q := by
        rw [hq, mul_comm r q, Nat.gcd_mul_left, Nat.Coprime.gcd_eq_one hk.2, mul_one]
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_range]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [hq]; nlinarith [hk.1]
      · rw [hg, hmq]; exact hTr
      · simp only [hg, hmq]
    · intro a _ b _ h
      exact Nat.eq_of_mul_eq_mul_left hq0 h
    · intro j hj
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_range] at hj
      obtain ⟨⟨hjm, _⟩, hjr⟩ := hj
      have hjr' : m / Nat.gcd j m = r := hjr
      have hgm : Nat.gcd j m ∣ m := Nat.gcd_dvd_right j m
      have hgj : Nat.gcd j m ∣ j := Nat.gcd_dvd_left j m
      obtain ⟨g, hg⟩ : ∃ g, Nat.gcd j m = g := ⟨_, rfl⟩
      rw [hg] at hgm hgj hjr'
      have hmg : m = g * r := by rw [← hjr']; exact (Nat.mul_div_cancel' hgm).symm
      have hgq : g = q := by
        apply Nat.eq_of_mul_eq_mul_left hr0
        linarith
      subst hgq
      obtain ⟨k', hk'⟩ := hgj
      refine ⟨k', ?_, hk'.symm⟩
      rw [Finset.mem_filter, Finset.mem_range]
      have hk'r : k' < r := by
        by_contra hcon
        push Not at hcon
        have : g * r ≤ g * k' := Nat.mul_le_mul_left g hcon
        rw [← hk'] at this
        omega
      refine ⟨hk'r, ?_⟩
      have h1 : g * Nat.gcd k' r = g * 1 := by
        rw [← Nat.gcd_mul_left, ← hk', ← hmg, hg, mul_one]
      exact Nat.eq_of_mul_eq_mul_left hq0 h1
    · intro k hk
      have hmr : (m : ℝ) = (r : ℝ) * (q : ℝ) := by rw [hq]; push_cast; ring
      have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast hr0.ne'
      have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq0.ne'
      congr 1
      push_cast
      rw [hmr]
      field_simp
  · intro j hj
    rw [Finset.mem_filter, Finset.mem_range] at hj
    rw [Finset.mem_filter, Nat.mem_divisors]
    exact ⟨⟨Nat.div_dvd_of_dvd (Nat.gcd_dvd_right j m), by omega⟩, by simpa using hj.2⟩

end ProgressionProjectionAux

theorem projHigh_progression (m M : ℕ) (hm : 1 ≤ m) (hM : 1 ≤ M) (hmM : m ∣ M) (w0 : ℤ)
    (T : ℝ) (w : ℤ) :
    Spec.projHigh (fun y => if (m : ℤ) ∣ y - w0 then (1 : ℂ) else 0) M T w
      = (1 / (m : ℂ)) * ∑ r ∈ m.divisors.filter (fun r : ℕ => T ≤ (r : ℝ)), ramanujan r (w - w0) := by
  obtain ⟨n, rfl⟩ := hmM
  have hn : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp at hM
    · exact h
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  unfold Spec.projHigh
  have hin : ∀ k : ℕ,
      ∑ y ∈ Finset.range (m * n),
        (fun y : ℤ => if (m : ℤ) ∣ y - w0 then (1 : ℂ) else 0) (y : ℤ)
          * Spec.e (-((k : ℝ) * (y : ℝ)) / ((m * n : ℕ) : ℝ))
      = if n ∣ k then (n : ℂ) * Spec.e (-((k : ℝ) * (w0 : ℝ)) / ((m * n : ℕ) : ℝ)) else 0 :=
    fun k => ProgressionProjectionAux.inner m n hm hn w0 k
  simp only [hin]
  rw [← ProgressionProjectionAux.group m hm T (w - w0), Finset.mul_sum]
  have hgcd : ∀ j : ℕ, (m * n) / Nat.gcd (n * j) (m * n) = m / Nat.gcd j m := by
    intro j
    rw [mul_comm m n, Nat.gcd_mul_left, Nat.mul_div_mul_left _ _ (by omega : 0 < n)]
  have key : ∀ H : ℕ → ℂ,
      (∀ x ∈ (Finset.range (m * n)).filter
          (fun k : ℕ => T ≤ ((m * n / Nat.gcd k (m * n) : ℕ) : ℝ)), ¬ n ∣ x → H x = 0) →
      ∑ x ∈ (Finset.range (m * n)).filter
          (fun k : ℕ => T ≤ ((m * n / Nat.gcd k (m * n) : ℕ) : ℝ)), H x
        = ∑ j ∈ (Finset.range m).filter (fun j : ℕ => T ≤ ((m / Nat.gcd j m : ℕ) : ℝ)),
            H (n * j) := by
    intro H hH
    have hinj : Set.InjOn (fun j : ℕ => n * j) ↑((Finset.range m).filter
        (fun j : ℕ => T ≤ ((m / Nat.gcd j m : ℕ) : ℝ))) := by
      intro a _ b _ h
      exact Nat.eq_of_mul_eq_mul_left (by omega) h
    refine Eq.trans ?_ (Finset.sum_image (f := H) (g := fun j => n * j) hinj)
    symm
    apply Finset.sum_subset
    · intro x hx
      rw [Finset.mem_image] at hx
      obtain ⟨j, hj, rfl⟩ := hx
      rw [Finset.mem_filter, Finset.mem_range] at hj
      rw [Finset.mem_filter, Finset.mem_range, hgcd j]
      refine ⟨?_, hj.2⟩
      have : n * j < n * m := Nat.mul_lt_mul_of_pos_left hj.1 (by omega)
      rw [mul_comm m n]; exact this
    · intro x hx hnx
      apply hH x hx
      intro hd
      obtain ⟨j, rfl⟩ := hd
      apply hnx
      rw [Finset.mem_filter, Finset.mem_range] at hx
      rw [Finset.mem_image]
      refine ⟨j, ?_, rfl⟩
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨?_, by rw [← hgcd j]; exact hx.2⟩
      have : n * j < n * m := by rw [mul_comm n m]; exact hx.1
      exact Nat.lt_of_mul_lt_mul_left this
  refine (key _ ?_).trans ?_
  · intro x _ hx
    rw [if_neg hx]; simp
  · apply Finset.sum_congr rfl
    intro j _
    rw [if_pos (dvd_mul_right n j)]
    have h1 : Spec.e (-(((n * j : ℕ) : ℝ) * (w0 : ℝ)) / ((m * n : ℕ) : ℝ))
        * Spec.e (((n * j : ℕ) : ℝ) * (w : ℝ) / ((m * n : ℕ) : ℝ))
        = Spec.e ((j : ℝ) * ((w - w0 : ℤ) : ℝ) / (m : ℝ)) := by
      rw [← ProgressionProjectionAux.e_add]
      congr 1
      push_cast
      field_simp
      ring
    calc (1 / ((m * n : ℕ) : ℂ) * ((n : ℂ) * Spec.e (-(((n * j : ℕ) : ℝ) * (w0 : ℝ))
            / ((m * n : ℕ) : ℝ)))) * Spec.e (((n * j : ℕ) : ℝ) * (w : ℝ) / ((m * n : ℕ) : ℝ))
        = 1 / ((m * n : ℕ) : ℂ) * (n : ℂ) * (Spec.e (-(((n * j : ℕ) : ℝ) * (w0 : ℝ))
            / ((m * n : ℕ) : ℝ)) * Spec.e (((n * j : ℕ) : ℝ) * (w : ℝ) / ((m * n : ℕ) : ℝ))) := by
          ring
      _ = 1 / (m : ℂ) * Spec.e ((j : ℝ) * ((w - w0 : ℤ) : ℝ) / (m : ℝ)) := by
          rw [h1]
          congr 1
          push_cast
          field_simp

end DigitSums.H1
