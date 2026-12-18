import Mathlib
import DigitSums.H1A.VinogradovTypeII
/-!
# Partner sum on a residue class (Q9117 persist round, piece (2) of `typeII_prog_block`)

`partner_sum_prog`: for `Bs ⊆ [B, 2B)`, `b ∈ Bs` and `G ≥ 0`,
`Σ_{b' ∈ Bs, b' ≡ b (Q)} G(|b − b'|/Q) ≤ G 0 + 2 Σ_{1 ≤ h ≤ 2B/Q} G h`.
-/

namespace H1AVinogradov

open Finset
open scoped BigOperators

theorem dvd_sub_of_mod_eq {x y Q : ℕ} (h : x % Q = y % Q) (hxy : y ≤ x) : Q ∣ x - y :=
  (Nat.modEq_iff_dvd' hxy).mp h.symm

theorem partner_sum_prog (B Q : ℕ) (hQ : 1 ≤ Q) (Bs : Finset ℕ) (hBs : Bs ⊆ Ico B (2 * B))
    (b : ℕ) (hb : b ∈ Bs) (G : ℕ → ℝ) (hG : ∀ h, 0 ≤ G h) :
    ∑ b' ∈ Bs.filter (fun b' => b' % Q = b % Q), G (((b : ℤ) - b').natAbs / Q) ≤
      G 0 + 2 * ∑ h ∈ Icc 1 (2 * B / Q), G h := by
  set Bs' := Bs.filter (fun b' => b' % Q = b % Q) with hBs'
  have hbB : b ∈ Bs' := mem_filter.mpr ⟨hb, rfl⟩
  have hmem : ∀ b' ∈ Bs', b' ∈ Ico B (2 * B) ∧ b' % Q = b % Q := fun b' h =>
    ⟨hBs (mem_filter.mp h).1, (mem_filter.mp h).2⟩
  have hbI := mem_Ico.mp (hmem b hbB).1
  rw [← sum_filter_add_sum_filter_not Bs' (fun b' => b' = b)]
  have h0 : ∑ b' ∈ Bs'.filter (fun b' => b' = b), G (((b : ℤ) - b').natAbs / Q) = G 0 := by
    rw [filter_eq' Bs' b, if_pos hbB, sum_singleton]; simp
  rw [h0]
  rw [← sum_filter_add_sum_filter_not (Bs'.filter (fun b' => ¬ b' = b)) (fun b' => b < b')]
  have hup : ∑ b' ∈ (Bs'.filter (fun b' => ¬ b' = b)).filter (fun b' => b < b'),
      G (((b : ℤ) - b').natAbs / Q) ≤ ∑ h ∈ Icc 1 (2 * B / Q), G h := by
    calc _ = ∑ h ∈ ((Bs'.filter (fun b' => ¬ b' = b)).filter (fun b' => b < b')).image
            (fun b' => (b' - b) / Q), G h := by
          rw [sum_image]
          · refine sum_congr rfl fun b' hb' => ?_
            have := (mem_filter.mp hb').2; congr 2; omega
          · intro x hx y hy hxy
            have hx1 := (mem_filter.mp hx).2; have hy1 := (mem_filter.mp hy).2
            have hxm := (hmem x (mem_filter.mp (mem_filter.mp hx).1).1).2
            have hym := (hmem y (mem_filter.mp (mem_filter.mp hy).1).1).2
            have dx := Nat.div_mul_cancel (dvd_sub_of_mod_eq hxm hx1.le)
            have dy := Nat.div_mul_cancel (dvd_sub_of_mod_eq hym hy1.le)
            simp only at hxy
            rw [hxy] at dx; omega
      _ ≤ _ := by
          apply sum_le_sum_of_subset_of_nonneg _ (fun h _ _ => hG h)
          intro h hh
          obtain ⟨b', hb', rfl⟩ := mem_image.mp hh
          have h1 := (mem_filter.mp hb').2
          have hm := hmem b' (mem_filter.mp (mem_filter.mp hb').1).1
          have h2 := hm.1; rw [mem_Ico] at h2
          have hd := dvd_sub_of_mod_eq hm.2 h1.le
          refine mem_Icc.mpr ⟨?_, Nat.div_le_div_right (by omega)⟩
          obtain ⟨k, hk⟩ := hd
          rw [hk, Nat.mul_div_cancel_left _ (by omega)]
          rcases Nat.eq_zero_or_pos k with h | h
          · subst h; omega
          · exact h
  have hdn : ∑ b' ∈ (Bs'.filter (fun b' => ¬ b' = b)).filter (fun b' => ¬ b < b'),
      G (((b : ℤ) - b').natAbs / Q) ≤ ∑ h ∈ Icc 1 (2 * B / Q), G h := by
    calc _ = ∑ h ∈ ((Bs'.filter (fun b' => ¬ b' = b)).filter (fun b' => ¬ b < b')).image
            (fun b' => (b - b') / Q), G h := by
          rw [sum_image]
          · refine sum_congr rfl fun b' hb' => ?_
            have := (mem_filter.mp hb').2; congr 2; omega
          · intro x hx y hy hxy
            have hx1 := (mem_filter.mp hx).2; have hy1 := (mem_filter.mp hy).2
            have hx2 := (mem_filter.mp (mem_filter.mp hx).1).2
            have hy2 := (mem_filter.mp (mem_filter.mp hy).1).2
            have hxm := (hmem x (mem_filter.mp (mem_filter.mp hx).1).1).2
            have hym := (hmem y (mem_filter.mp (mem_filter.mp hy).1).1).2
            have dx := Nat.div_mul_cancel (dvd_sub_of_mod_eq hxm.symm (show x ≤ b by omega))
            have dy := Nat.div_mul_cancel (dvd_sub_of_mod_eq hym.symm (show y ≤ b by omega))
            simp only at hxy
            rw [hxy] at dx; omega
      _ ≤ _ := by
          apply sum_le_sum_of_subset_of_nonneg _ (fun h _ _ => hG h)
          intro h hh
          obtain ⟨b', hb', rfl⟩ := mem_image.mp hh
          have h1 := (mem_filter.mp hb').2
          have h3 := (mem_filter.mp (mem_filter.mp hb').1).2
          have hm := hmem b' (mem_filter.mp (mem_filter.mp hb').1).1
          have h2 := hm.1; rw [mem_Ico] at h2
          have hd := dvd_sub_of_mod_eq hm.2.symm (show b' ≤ b by omega)
          refine mem_Icc.mpr ⟨?_, Nat.div_le_div_right (by omega)⟩
          obtain ⟨k, hk⟩ := hd
          rw [hk, Nat.mul_div_cancel_left _ (by omega)]
          rcases Nat.eq_zero_or_pos k with h | h
          · subst h; omega
          · exact h
  linarith

end H1AVinogradov

#print axioms H1AVinogradov.partner_sum_prog
