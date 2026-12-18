import Mathlib
import DigitSums.H1A.VinogradovMinor
/-!
# Column sets of Vaughan's identity on a progression (Q9117 persist round, RESIDUAL 2(e)(i))

For `S = {1 ≤ m ≤ N : m ≡ s (mod Q)}`:
`prog_residue_inv`: if `(a, Q) = 1` there is `r` with `ab ≡ s ↔ b ≡ r (mod Q)` for every `b`.
`prog_col_eq`: then `{b ∈ [1, N] : ab ∈ S} = {b ∈ [1, N/a] : b ≡ r (mod Q)}`.
`prog_col_empty`: if `(s, Q) = 1` and `(a, Q) > 1`, the column is empty.
-/

namespace H1AVinogradov

open Finset

theorem prog_residue_inv (Q s a : ℕ) (hQ : 1 ≤ Q) (hcop : Nat.Coprime a Q) :
    ∃ r : ℕ, ∀ b : ℕ, (a * b) % Q = s % Q ↔ b % Q = r % Q := by
  haveI : NeZero Q := ⟨by omega⟩
  set u := ZMod.unitOfCoprime a hcop
  have hu : (u : ZMod Q) = a := ZMod.coe_unitOfCoprime a hcop
  refine ⟨(((u⁻¹ : (ZMod Q)ˣ) : ZMod Q) * (s : ZMod Q)).val, fun b => ?_⟩
  rw [← ZMod.natCast_eq_natCast_iff', ← ZMod.natCast_eq_natCast_iff', ZMod.natCast_zmod_val]
  push_cast
  constructor
  · intro h; rw [← h, ← hu, ← mul_assoc, Units.inv_mul, one_mul]
  · intro h; rw [h, ← hu, ← mul_assoc, Units.mul_inv, one_mul]

theorem prog_col_eq (N Q s a r : ℕ) (ha : 1 ≤ a)
    (hr : ∀ b : ℕ, (a * b) % Q = s % Q ↔ b % Q = r % Q) :
    (Icc 1 N).filter (fun b => a * b ∈ (Icc 1 N).filter (fun m => m % Q = s % Q)) =
      (Icc 1 (N / a)).filter (fun b => b % Q = r % Q) := by
  ext b
  have hcol := congrArg (fun T => b ∈ T) (col_filter_eq N a ha)
  simp only [mem_filter] at hcol ⊢
  rw [← hr b]
  constructor
  · rintro ⟨hb, hab, hmod⟩; exact ⟨hcol.mp ⟨hb, hab⟩, hmod⟩
  · rintro ⟨hb, hmod⟩
    have := hcol.mpr hb
    exact ⟨this.1, this.2, hmod⟩

theorem prog_col_empty (N Q s a : ℕ) (hs : Nat.Coprime s Q) (ha : ¬ Nat.Coprime a Q) :
    (Icc 1 N).filter (fun b => a * b ∈ (Icc 1 N).filter (fun m => m % Q = s % Q)) = ∅ := by
  ext b
  simp only [mem_filter, Finset.notMem_empty, iff_false, not_and]
  intro _ _ hmod
  apply ha
  -- `d = gcd(a, Q)` divides `ab` and `Q`, hence `s`; so `d ∣ gcd(s, Q) = 1`.
  have hd1 : Nat.gcd a Q ∣ a * b := Dvd.dvd.mul_right (Nat.gcd_dvd_left a Q) b
  have hd2 : Nat.gcd a Q ∣ Q := Nat.gcd_dvd_right a Q
  have hds : Nat.gcd a Q ∣ s := by
    have h1 : Nat.gcd a Q ∣ (a * b) % Q := (Nat.dvd_mod_iff hd2).mpr hd1
    rw [hmod] at h1
    exact (Nat.dvd_mod_iff hd2).mp h1
  have := Nat.dvd_gcd hds hd2
  rw [hs.gcd_eq_one] at this
  exact Nat.eq_one_of_dvd_one this

end H1AVinogradov

#print axioms H1AVinogradov.prog_residue_inv
#print axioms H1AVinogradov.prog_col_eq
#print axioms H1AVinogradov.prog_col_empty
