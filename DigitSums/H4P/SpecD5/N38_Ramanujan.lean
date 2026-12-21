import Mathlib
import DigitSums.H4P.SpecD5.N38_Arc

/-! # Ramanujan sum `c_q(1) = μ(q)` (discharges `GaussTrivial` of N3.8), Q13045 round 1 -/

open Finset
open H4P.SpecD5.LMS.Arc

namespace H4P.SpecD5.LMS.Arc

/-- `E n b = e(b/n)`. -/
noncomputable def E (n b : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((b : ℂ) / n))

lemma E_eq (n : ℕ) [NeZero n] (b : ℕ) : E n b = ZMod.stdAddChar (b : ZMod n) := by
  have := ZMod.stdAddChar_coe (N := n) (b : ℤ)
  simp only [Int.cast_natCast] at this
  rw [this]; unfold E; push_cast; ring_nf

/-- `c n = ∑_{b<n, (b,n)=1} e(b/n)`. -/
noncomputable def cR (n : ℕ) : ℂ := ∑ b ∈ (range n).filter (fun b => Nat.Coprime b n), E n b

lemma sum_all (n : ℕ) (hn : 0 < n) :
    ∑ b ∈ range n, E n b = if n = 1 then 1 else 0 := by
  haveI : NeZero n := ⟨hn.ne'⟩
  have h := AddChar.sum_eq_ite (ZMod.stdAddChar (N := n))
  have h1 : ∑ b ∈ range n, E n b = ∑ x : ZMod n, ZMod.stdAddChar x := by
    simp_rw [E_eq]
    refine sum_nbij' (fun b => (b : ZMod n)) (fun x => x.val) ?_ ?_ ?_ ?_ ?_
    · intros; exact mem_univ _
    · intro x _; exact mem_range.mpr (ZMod.val_lt x)
    · intro b hb; exact ZMod.val_natCast_of_lt (mem_range.mp hb)
    · intro x _; exact ZMod.natCast_zmod_val x
    · intros; rfl
  rw [h1, h]
  by_cases h1n : n = 1
  · subst h1n
    have : (ZMod.stdAddChar (N := 1)) = 0 := by
      ext x; simp [Subsingleton.elim x 0]
    simp [this]
  · have : (ZMod.stdAddChar (N := n)) ≠ 0 := by
      intro h0
      have := ZMod.injective_stdAddChar (N := n) (a₁ := 1) (a₂ := 0) (by
        have e0 : (0 : AddChar (ZMod n) ℂ) 1 = 1 := by simp
        rw [h0, e0]; exact (AddChar.map_zero_eq_one _).symm)
      have h10 : (1 : ZMod n) = 0 := this
      exact h1n (by
        have := (ZMod.natCast_eq_zero_iff 1 n).mp (by simpa using h10)
        exact Nat.dvd_one.mp this)
    simp [this, h1n]

lemma gcd_of_fiber (d m b : ℕ) (hd0 : 0 < d) (h : d * m / Nat.gcd b (d * m) = d) :
    Nat.gcd b (d * m) = m := by
  have hgd : Nat.gcd b (d * m) ∣ d * m := Nat.gcd_dvd_right _ _
  have h2 := Nat.div_mul_cancel hgd
  rw [h] at h2
  exact Nat.eq_of_mul_eq_mul_left hd0 h2

lemma fiber_sum (n d : ℕ) (hn : 0 < n) (hd : d ∣ n) :
    ∑ b ∈ (range n).filter (fun b => n / Nat.gcd b n = d), E n b = cR d := by
  obtain ⟨m, rfl⟩ := hd
  have hd0 : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
  have hm0 : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
  unfold cR
  symm
  refine sum_nbij' (fun b => b * m) (fun b => b / m) ?_ ?_ ?_ ?_ ?_
  · intro b hb
    simp only [mem_filter, mem_range] at hb ⊢
    refine ⟨by nlinarith [hb.1], ?_⟩
    have : Nat.gcd (b * m) (d * m) = Nat.gcd b d * m := Nat.gcd_mul_right b m d
    rw [this, hb.2, one_mul]
    exact Nat.mul_div_cancel d hm0
  · intro b hb
    simp only [mem_filter, mem_range] at hb ⊢
    obtain ⟨hb1, hb2⟩ := hb
    have hg := gcd_of_fiber d m b hd0 hb2
    have hmb : m ∣ b := hg ▸ Nat.gcd_dvd_left b (d * m)
    obtain ⟨c, rfl⟩ := hmb
    rw [Nat.mul_div_cancel_left _ hm0]
    refine ⟨by nlinarith [hb1], ?_⟩
    have : Nat.gcd (m * c) (m * d) = m * Nat.gcd c d := Nat.gcd_mul_left m c d
    rw [mul_comm d m] at hg
    rw [hg] at this
    have : m * Nat.gcd c d = m * 1 := by omega
    exact Nat.eq_of_mul_eq_mul_left hm0 this
  · intro b hb; exact Nat.mul_div_cancel _ hm0
  · intro b hb
    simp only [mem_filter, mem_range] at hb
    have hg := gcd_of_fiber d m b hd0 hb.2
    have hmb : m ∣ b := hg ▸ Nat.gcd_dvd_left b (d * m)
    exact Nat.div_mul_cancel hmb
  · intro b hb
    have hm : (m : ℂ) ≠ 0 := by exact_mod_cast hm0.ne'
    unfold E
    push_cast
    rw [mul_div_mul_right _ _ hm]

lemma sum_divisors_cR (n : ℕ) (hn : 0 < n) :
    ∑ d ∈ n.divisors, cR d = ∑ b ∈ range n, E n b := by
  have hmaps : ∀ b ∈ range n, n / Nat.gcd b n ∈ n.divisors := by
    intro b _
    exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _), hn.ne'⟩
  rw [← sum_fiberwise_of_maps_to hmaps]
  exact sum_congr rfl (fun d hd => (fiber_sum n d hn (Nat.dvd_of_mem_divisors hd)).symm)

theorem cR_eq_moebius (n : ℕ) (hn : 0 < n) : cR n = (ArithmeticFunction.moebius n : ℂ) := by
  have h := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (R := ℂ)
    (f := cR) (g := fun n => if n = 1 then (1 : ℂ) else 0)).mp
    (fun n hn => by rw [sum_divisors_cR n hn, sum_all n hn]) n hn
  rw [← h]
  rw [Nat.sum_divisorsAntidiagonal (fun a b => (ArithmeticFunction.moebius a : ℂ) * (if b = 1 then (1:ℂ) else 0))]
  rw [sum_eq_single n]
  · simp [Nat.div_self hn]
  · intro d hd hne
    have : n / d ≠ 1 := by
      intro h1
      have hdn := Nat.dvd_of_mem_divisors hd
      have := Nat.div_mul_cancel hdn
      rw [h1] at this; omega
    simp [this]
  · intro h; exact absurd (Nat.mem_divisors.mpr ⟨dvd_refl n, hn.ne'⟩) h

/-- `GaussTrivial`, proved. -/
theorem gaussTrivial : GaussTrivial := by
  intro q _
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  rw [← cR_eq_moebius q hq]
  unfold tau cR
  have h1 : ∀ b : ZMod q, (1 : DirichletCharacter ℂ q)⁻¹ b * ZMod.stdAddChar b
      = if IsUnit b then ZMod.stdAddChar b else 0 := by
    intro b
    rw [inv_one]
    by_cases hb : IsUnit b
    · simp [MulChar.one_apply hb, hb]
    · simp [MulChar.map_nonunit _ hb, hb]
  simp_rw [h1]
  rw [← sum_filter]
  symm
  refine sum_nbij' (fun b => (b : ZMod q)) (fun x => x.val) ?_ ?_ ?_ ?_ ?_
  · intro b hb
    simp only [mem_filter, mem_range] at hb
    simp only [mem_filter, mem_univ, true_and]
    exact (ZMod.isUnit_iff_coprime b q).mpr hb.2
  · intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx
    simp only [mem_filter, mem_range]
    exact ⟨ZMod.val_lt x, by simpa [ZMod.natCast_zmod_val] using (ZMod.isUnit_iff_coprime x.val q).mp (by simpa [ZMod.natCast_zmod_val] using hx)⟩
  · intro b hb
    simp only [mem_filter, mem_range] at hb
    exact ZMod.val_natCast_of_lt hb.1
  · intro x _; exact ZMod.natCast_zmod_val x
  · intro b _; exact E_eq q b

end H4P.SpecD5.LMS.Arc

#print axioms H4P.SpecD5.LMS.Arc.gaussTrivial
#print axioms H4P.SpecD5.LMS.Arc.cR_eq_moebius
