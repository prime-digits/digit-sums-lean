import Mathlib
import DigitSums.H4.Q13261.Q13261Cert
import DigitSums.H4.Q13261.FKKernel
import DigitSums.H4.Q13261.FKSetup
import DigitSums.H4.Q13261.FKPartI
import DigitSums.H4.Q13261.FKPartIMain
import DigitSums.H4.Q13261.FKVar

/-!
# Q13313 / FKSub: the subdivision of the `H` arcs into `M` subarcs each, and its masses
-/

namespace Q13313

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

section
variable (H M : ℕ) [NeZero H] [NeZero M] (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i ∧ x i < 1)

/-- subarc index inside the arc. -/
noncomputable def tIdx (i : ι) : Fin M :=
  ⟨⌊(M : ℝ) * ((H : ℝ) * x i - (arcIdx H x hx i : ℕ))⌋₊, by
    have hMpos : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
    have h := (arc_bounds (H := H) (x i) (hx i).1)
    have hH : (0 : ℝ) < H := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne H)
    have h1 : (((arcIdx H x hx i : ℕ)) : ℝ) ≤ (H : ℝ) * x i := by
      have := h.1; rw [div_le_iff₀ hH] at this; simpa [arcIdx, mul_comm] using this
    have h2 : (H : ℝ) * x i < (((arcIdx H x hx i : ℕ)) : ℝ) + 1 := by
      have := h.2; rw [lt_div_iff₀ hH] at this; simpa [arcIdx, mul_comm] using this
    rw [Nat.floor_lt (by apply mul_nonneg hMpos.le; linarith)]
    nlinarith⟩

noncomputable def subIdx (i : ι) : Fin H × Fin M := (arcIdx H x hx i, tIdx H M x hx i)

noncomputable def subA (u : Fin H × Fin M) : Finset ι := univ.filter (fun i => subIdx H M x hx i = u)

noncomputable def loArc (u : Fin H × Fin M) : ℝ := (((u.1 : ℕ) : ℝ) + ((u.2 : ℕ) : ℝ) / M) / H

lemma subA_interval (u : Fin H × Fin M) : ∀ i ∈ subA H M x hx u,
    loArc H M u ≤ x i ∧ x i ≤ loArc H M u + 1 / ((M : ℝ) * H) := by
  intro i hi
  have hsub : subIdx H M x hx i = u := (mem_filter.mp hi).2
  have hMpos : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  have hH : (0 : ℝ) < H := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne H)
  have hk : ((u.1 : ℕ)) = ⌊(H : ℝ) * x i⌋₊ := by
    have := congrArg Prod.fst hsub; simp [subIdx, arcIdx] at this; rw [← this]
  have ht : ((u.2 : ℕ)) = ⌊(M : ℝ) * ((H : ℝ) * x i - (u.1 : ℕ))⌋₊ := by
    have := congrArg Prod.snd hsub
    simp only [subIdx, tIdx] at this
    rw [← this]
    simp [arcIdx, hk]
  have h1 : ((u.1 : ℕ) : ℝ) ≤ (H : ℝ) * x i := by
    rw [hk]; exact Nat.floor_le (by have := (hx i).1; positivity)
  have h2 : (H : ℝ) * x i < ((u.1 : ℕ) : ℝ) + 1 := by
    rw [hk]; exact Nat.lt_floor_add_one _
  have h3 : ((u.2 : ℕ) : ℝ) ≤ (M : ℝ) * ((H : ℝ) * x i - (u.1 : ℕ)) := by
    rw [ht]; exact Nat.floor_le (mul_nonneg hMpos.le (by linarith))
  have h4 : (M : ℝ) * ((H : ℝ) * x i - (u.1 : ℕ)) < ((u.2 : ℕ) : ℝ) + 1 := by
    rw [ht]; exact Nat.lt_floor_add_one _
  unfold loArc
  constructor
  · rw [div_le_iff₀ hH]
    have : ((u.2 : ℕ) : ℝ) / M ≤ (H : ℝ) * x i - (u.1 : ℕ) := by
      rw [div_le_iff₀ hMpos]; linarith
    linarith
  · have : (H : ℝ) * x i ≤ ((u.1 : ℕ) : ℝ) + (((u.2 : ℕ) : ℝ) + 1) / M := by
      have : (H : ℝ) * x i - (u.1 : ℕ) ≤ (((u.2 : ℕ) : ℝ) + 1) / M := by
        rw [le_div_iff₀ hMpos]; linarith
      linarith
    have e : (((u.1 : ℕ) : ℝ) + ((u.2 : ℕ) : ℝ) / M) / H + 1 / ((M : ℝ) * H) =
        (((u.1 : ℕ) : ℝ) + (((u.2 : ℕ) : ℝ) + 1) / M) / H := by
      field_simp; ring
    rw [e, le_div_iff₀ hH]; linarith

/-- mass of a subarc. -/
noncomputable def mJ (m : ι → ℝ) (u : Fin H × Fin M) : ℝ := ∑ i ∈ subA H M x hx u, m i

lemma arcMass_eq_sum (m : ι → ℝ) (k : Fin H) :
    arcMass (arcIdx H x hx) m k = ∑ t : Fin M, mJ H M x hx m (k, t) := by
  unfold arcMass mJ
  rw [← Finset.sum_fiberwise_of_maps_to (s := univ.filter (fun i => arcIdx H x hx i = k))
    (t := (univ : Finset (Fin M))) (g := tIdx H M x hx) (fun i _ => mem_univ _)]
  refine sum_congr rfl fun t _ => ?_
  apply sum_congr _ (fun _ _ => rfl)
  ext i
  simp only [subA, mem_filter, mem_univ, true_and, subIdx, Prod.mk.injEq]

lemma mJ_nonneg (m : ι → ℝ) (hm : ∀ i, 0 ≤ m i) (u : Fin H × Fin M) : 0 ≤ mJ H M x hx m u :=
  sum_nonneg fun i _ => hm i

lemma mJ_le_arcMass (m : ι → ℝ) (hm : ∀ i, 0 ≤ m i) (u : Fin H × Fin M) :
    mJ H M x hx m u ≤ arcMass (arcIdx H x hx) m u.1 := by
  rw [arcMass_eq_sum H M x hx m u.1]
  exact single_le_sum (f := fun t => mJ H M x hx m (u.1, t)) (fun t _ => mJ_nonneg H M x hx m hm _)
    (mem_univ u.2)

/-- subdivision Cauchy–Schwarz: `s_2 ≤ M ∑_u μ(J_u)²`. -/
lemma s2_le_sub (m : ι → ℝ) :
    s2 (arcIdx H x hx) m ≤ (M : ℝ) * ∑ u : Fin H × Fin M, (mJ H M x hx m u) ^ 2 := by
  unfold s2
  have := Q13261Cert.subdivision_cauchy_schwarz (H := H) (M := M) (fun k t => mJ H M x hx m (k, t))
  rw [Fintype.sum_prod_type]
  simpa [arcMass_eq_sum H M x hx m] using this

end

end Q13313
