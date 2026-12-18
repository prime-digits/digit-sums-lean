import Mathlib
import DigitSums.H1.Defs

open Finset
open scoped BigOperators
noncomputable section
namespace DigitSums.H1

namespace LinearFormFibreAux

abbrev C := AddCircle (1 : ℚ)

/-- the point k/a on ℚ/ℤ -/
def u (a : ℕ) (k : ℤ) : C := (((k : ℚ) / a : ℚ) : C)

lemma u_smul (a : ℕ) (ha : 1 ≤ a) (k : ℤ) : (a : ℤ) • u a k = 0 := by
  unfold u
  rw [← AddCircle.coe_zsmul, AddCircle.coe_eq_zero_iff]
  refine ⟨k, ?_⟩
  have : (a : ℚ) ≠ 0 := by exact_mod_cast (by omega : a ≠ 0)
  simp only [zsmul_eq_mul, Int.cast_natCast]
  field_simp

def psi (a : ℕ) (ha : 1 ≤ a) (k : ℤ) : ZMod a →+ C :=
  ZMod.lift a ⟨zmultiplesHom C (u a k), by simpa using u_smul a ha k⟩

lemma psi_coe (a : ℕ) (ha : 1 ≤ a) (k : ℤ) (x : ℤ) :
    psi a ha k (x : ZMod a) = ((((k : ℚ) * x / a : ℚ)) : C) := by
  unfold psi
  rw [ZMod.lift_coe]
  simp only [zmultiplesHom_apply, u]
  rw [← AddCircle.coe_zsmul]
  congr 1
  rw [zsmul_eq_mul]
  ring

lemma addOrderOf_u (a : ℕ) (ha : 1 ≤ a) (k : ℤ) :
    addOrderOf (u a k) = a / Nat.gcd a k.natAbs := by
  have h := AddCircle.gcd_mul_addOrderOf_div_eq (1 : ℚ) k.natAbs (by omega : 0 < a)
  have hpos : 0 < Nat.gcd k.natAbs a := Nat.gcd_pos_of_pos_right _ (by omega)
  have key : addOrderOf (u a k) = addOrderOf
      (((((k.natAbs : ℕ) : ℚ) / (a : ℚ) * 1 : ℚ)) : C) := by
    rcases Int.eq_nat_or_neg k with ⟨m, rfl | rfl⟩
    · unfold u
      congr 2
      simp
    · unfold u
      rw [← addOrderOf_neg, ← AddCircle.coe_neg]
      congr 2
      simp only [Int.natAbs_neg, Int.natAbs_natCast]
      push_cast
      ring
  rw [key, Nat.gcd_comm]
  exact (Nat.div_eq_of_eq_mul_right hpos h.symm).symm

end LinearFormFibreAux

open Classical LinearFormFibreAux in
theorem linear_form_fibre (n : ℕ) (a : Fin n → ℕ) (ha : ∀ j, 1 ≤ a j) (k : Fin n → ℤ) (c : ℚ) :
    ((Fintype.piFinset (fun j => Finset.range (a j))).filter (fun x : Fin n → ℕ =>
        ∃ z : ℤ, ∑ j, (k j : ℚ) * x j / a j = c + z)).card *
      (Finset.univ.lcm (fun j => a j / Nat.gcd (a j) (k j).natAbs)) ≤ ∏ j, a j := by
  classical
  have : ∀ j, NeZero (a j) := fun j => ⟨by have := ha j; omega⟩
  let G := (j : Fin n) → ZMod (a j)
  let φ : G →+ C := ∑ j, (psi (a j) (ha j) (k j)).comp (Pi.evalAddMonoidHom (fun j => ZMod (a j)) j)
  have hφ : ∀ g : G, φ g = ∑ j, psi (a j) (ha j) (k j) (g j) := by
    intro g
    simp [φ] <;> rfl
  let e : (Fin n → ℕ) → G := fun x j => ((x j : ℤ) : ZMod (a j))
  have he : ∀ x, φ (e x) = (((∑ j, (k j : ℚ) * x j / a j : ℚ)) : C) := by
    intro x
    rw [hφ]
    simp only [e]
    simp only [psi_coe]
    push_cast
    exact (map_sum (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℚ)))
      (fun j => (k j : ℚ) * x j / a j) univ).symm
  -- the fibre maps injectively into the fibre of φ over c
  set S := (Fintype.piFinset (fun j => Finset.range (a j))).filter (fun x : Fin n → ℕ =>
        ∃ z : ℤ, ∑ j, (k j : ℚ) * x j / a j = c + z) with hS
  set T : Finset G := Finset.univ.filter (fun g => φ g = (c : C)) with hT
  have hST : S.card ≤ T.card := by
    apply Finset.card_le_card_of_injOn e
    · intro x hx
      simp only [hS, Finset.coe_filter, Set.mem_setOf_eq] at hx
      obtain ⟨-, z, hz⟩ := hx
      simp only [hT, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
      rw [he, hz, AddCircle.coe_add]
      have : ((z : ℚ) : C) = 0 := by
        rw [AddCircle.coe_eq_zero_iff]; exact ⟨z, by simp⟩
      rw [this, add_zero]
    · intro x hx y hy hxy
      simp only [hS, Finset.coe_filter, Set.mem_setOf_eq, Fintype.mem_piFinset,
        Finset.mem_range] at hx hy
      funext j
      have := congrFun hxy j
      simp only [e, Int.cast_natCast] at this
      have h1 := congrArg ZMod.val this
      rwa [ZMod.val_natCast_of_lt (hx.1 j), ZMod.val_natCast_of_lt (hy.1 j)] at h1
  -- fibre counting
  set I := Finset.univ.image φ with hI
  have hcardG : Fintype.card G = ∏ j, a j := by
    simp [G, Fintype.card_pi, ZMod.card]
  have hfib : T.card * I.card ≤ ∏ j, a j := by
    by_cases hc : (c : C) ∈ Set.range φ
    · have hsum := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset G)) (t := I)
        (f := φ) (fun x _ => Finset.mem_image_of_mem _ (Finset.mem_univ _))
      have hconst : ∀ b ∈ I, (Finset.univ.filter (fun g : G => φ g = b)).card = T.card := by
        intro y hy
        simp only [hI, Finset.mem_image] at hy
        obtain ⟨g, -, rfl⟩ := hy
        rw [hT]
        convert (AddMonoidHom.card_fiber_eq_of_mem_range φ hc ⟨g, rfl⟩).symm
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, Finset.card_univ,
        hcardG] at hsum
      rw [hsum, mul_comm]
    · have : T = ∅ := by
        rw [hT, Finset.filter_eq_empty_iff]
        intro g _ hg
        exact hc ⟨g, hg⟩
      simp [this]
  -- lcm divides the size of the image
  have hIcard : I.card = Nat.card φ.range := by
    rw [hI, ← Set.toFinset_range, Set.toFinset_card, ← Nat.card_eq_fintype_card]
    rfl
  have hdiv : Finset.univ.lcm (fun j => a j / Nat.gcd (a j) (k j).natAbs) ∣ I.card := by
    apply Finset.lcm_dvd
    intro j _
    rw [← addOrderOf_u (a j) (ha j) (k j), hIcard]
    have hmem : u (a j) (k j) ∈ φ.range := by
      refine ⟨e (Pi.single j 1), ?_⟩
      rw [he]
      unfold u
      congr 1
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij
        simp [hij]
      · simp
    have := addOrderOf_dvd_natCard (⟨u (a j) (k j), hmem⟩ : φ.range)
    rwa [AddSubgroup.addOrderOf_mk] at this
  have hIpos : 0 < I.card := by
    rw [Finset.card_pos]; exact ⟨φ 0, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have hle := Nat.le_of_dvd hIpos hdiv
  calc S.card * _ ≤ T.card * I.card := Nat.mul_le_mul hST hle
    _ ≤ _ := hfib

end DigitSums.H1
