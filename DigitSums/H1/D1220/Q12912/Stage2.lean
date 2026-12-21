import DigitSums.H1.D1220.Q12912.PeelIterate

open DigitSums.H1.EndBlock DigitSums.H1.StructDecomp
namespace Q12409
open Finset

/-- `p * cubQ + L` (`L` an integer quadratic) is again a `cubQ`. -/
lemma exists_cubQ_smul_add_quad {n : ℕ} (p : ℤ)
    (A3 : Fin n → Fin n → Fin n → ℤ) (A2 : Fin n → Fin n → ℤ) (A1 : Fin n → ℤ) (A0 : ℤ)
    {L : (Fin n → ℤ) → ℤ} (hL : IsQuadZ L) :
    ∃ (B3 : Fin n → Fin n → Fin n → ℤ) (B2 : Fin n → Fin n → ℤ) (B1 : Fin n → ℤ) (B0 : ℤ),
      ∀ z, cubQ B3 B2 B1 B0 z = p * cubQ A3 A2 A1 A0 z + L z := by
  obtain ⟨c0, a, B, h⟩ := hL
  refine ⟨fun i j k => p * A3 i j k, fun i j => p * A2 i j + B i j, fun i => p * A1 i + a i,
    p * A0 + c0, fun z => ?_⟩
  rw [h z]
  simp only [cubQ, mul_add, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
  have e1 : ∀ i j k, p * (A3 i j k * z i * z j * z k) = p * A3 i j k * z i * z j * z k :=
    fun _ _ _ => by ring
  have e2 : ∀ i j, p * (A2 i j * z i * z j) = p * A2 i j * z i * z j := fun _ _ => by ring
  have e3 : ∀ i, p * (A1 i * z i) = p * A1 i * z i := fun _ => by ring
  simp only [e1, e2, e3]
  ring

/-- **Stage-2 reduction.** If `C' ≡ cubQ A3' A2' A1' A0' (mod q)` pointwise on `ℤ^n` and `r = p q`,
then for every integer quadratic `L` the product phase `e(C'/q) e(L/r)` equals `e(Q₂/r)` for an
integer cubic `Q₂ = cubQ B3 B2 B1 B0`: the second peel stage is a re-entry of the bias theorems
at modulus `r` (with `p₂ ∣ q` prime), no new bias theorem. -/
theorem stage2_phase {p q n : ℕ} [NeZero q] [NeZero (p * q)]
    (A3 : Fin n → Fin n → Fin n → ℤ) (A2 : Fin n → Fin n → ℤ) (A1 : Fin n → ℤ) (A0 : ℤ)
    (C' : (Fin n → ℤ) → ℤ)
    (hC : ∀ z, ((C' z : ℤ) : ZMod q) = ((cubQ A3 A2 A1 A0 z : ℤ) : ZMod q))
    {L : (Fin n → ℤ) → ℤ} (hL : IsQuadZ L) :
    ∃ (B3 : Fin n → Fin n → Fin n → ℤ) (B2 : Fin n → Fin n → ℤ) (B1 : Fin n → ℤ) (B0 : ℤ),
      ∀ z, (ZMod.stdAddChar ((C' z : ℤ) : ZMod q) : ℂ) *
          ZMod.stdAddChar ((L z : ℤ) : ZMod (p * q)) =
        ZMod.stdAddChar ((cubQ B3 B2 B1 B0 z : ℤ) : ZMod (p * q)) := by
  obtain ⟨B3, B2, B1, B0, hB⟩ := exists_cubQ_smul_add_quad (p : ℤ) A3 A2 A1 A0 hL
  refine ⟨B3, B2, B1, B0, fun z => ?_⟩
  have hp0 : (p : ℝ) ≠ 0 := by
    intro h0
    have : ((p * q : ℕ) : ℝ) = 0 := by push_cast; rw [h0, zero_mul]
    exact (NeZero.ne (p * q)) (by exact_mod_cast this)
  have hq : (ZMod.stdAddChar ((C' z : ℤ) : ZMod q) : ℂ) =
      ZMod.stdAddChar ((((p : ℤ) * C' z : ℤ)) : ZMod (p * q)) := by
    rw [← ee_intCast_div (p * q), ← ee_intCast_div q]
    have e : (((p : ℤ) * C' z : ℤ) : ℝ) / ((p * q : ℕ) : ℝ) = ((C' z : ℤ) : ℝ) / (q : ℝ) := by
      have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne q)
      push_cast; field_simp
    rw [e]
  rw [hq, ← AddChar.map_add_eq_mul]
  congr 2
  rw [hB z]
  have hdiv : ((p * q : ℕ) : ℤ) ∣ (p : ℤ) * (C' z - cubQ A3 A2 A1 A0 z) := by
    have : (q : ℤ) ∣ C' z - cubQ A3 A2 A1 A0 z := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [hC z]; ring
    push_cast
    obtain ⟨k, hk⟩ := this
    exact ⟨k, by rw [hk]; ring⟩
  have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p * q)).mpr hdiv
  push_cast at this ⊢
  linear_combination this

end Q12409

#print axioms Q12409.stage2_phase
