import Mathlib
import DigitSums.H4.Spec
import DigitSums.H4.Defs

open Finset Pointwise

namespace H4

lemma nfold_succ_eq {E : Finset ℕ} (r : ℕ) : nfold E (r + 1) = nfold E r + E := rfl

lemma nfold_mono_succ (E : Finset ℕ) (h0 : 0 ∈ E) (r : ℕ) : nfold E r ⊆ nfold E (r + 1) := by
  intro y hy
  rw [nfold_succ_eq]
  exact Finset.mem_add.2 ⟨y, hy, 0, h0, by simp⟩

lemma nfold_mono_le (E : Finset ℕ) (h0 : 0 ∈ E) {r d : ℕ} (h : r ≤ d) :
    nfold E r ⊆ nfold E d := by
  induction h with
  | refl => exact Subset.rfl
  | step _ ih => exact ih.trans (nfold_mono_succ E h0 _)

lemma nfold_bound (m : ℕ) (E : Finset ℕ) (hE : ∀ x ∈ E, x < m) (r : ℕ) :
    ∀ s ∈ nfold E r, s + r ≤ r * m := by
  induction r with
  | zero => intro s hs; simp [nfold] at hs; simp [hs]
  | succ r ih =>
    intro s hs
    rw [nfold_succ_eq] at hs
    obtain ⟨y, hy, x, hx, rfl⟩ := Finset.mem_add.1 hs
    have h1 := ih y hy
    have h2 := hE x hx
    nlinarith

lemma mem_nfold_digitSet (m : ℕ) (E : Finset ℕ) (k r : ℕ) :
    ∀ x ∈ nfold (digitSet m E k) r,
      ∃ s : Fin k → ℕ, (∀ i, s i ∈ nfold E r) ∧ x = ∑ i, s i * m ^ (i : ℕ) := by
  induction r with
  | zero =>
    intro x hx
    simp [nfold] at hx
    exact ⟨fun _ => 0, fun i => by simp [nfold], by simp [hx]⟩
  | succ r ih =>
    intro x hx
    rw [nfold_succ_eq] at hx
    obtain ⟨y, hy, z, hz, rfl⟩ := Finset.mem_add.1 hx
    obtain ⟨s, hs, rfl⟩ := ih y hy
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 (by simpa [digitSet] using hz : z ∈ (Fintype.piFinset (fun _ : Fin k => E)).image (fun c => ∑ i : Fin k, c i * m ^ (i : ℕ)))
    have hc' : ∀ i, c i ∈ E := Fintype.mem_piFinset.1 hc
    refine ⟨fun i => s i + c i, fun i => ?_, ?_⟩
    · rw [nfold_succ_eq]; exact Finset.mem_add.2 ⟨s i, hs i, c i, hc' i, rfl⟩
    · simp [add_mul, Finset.sum_add_distrib]

theorem nfold_digitSet_card_le (m d r k : ℕ) (hm : 1 ≤ m) (hd : 1 ≤ d) (E : Finset ℕ)
    (hE : ∀ x ∈ E, x < m) (h0 : 0 ∈ E) (hr : r ≤ d) :
    (nfold (digitSet m E k) r).card ≤ (d * ((nfold E d).image (· % m)).card) ^ k := by
  set S : Finset ℕ := (nfold E d).filter (· < d * m) with hS
  have hSc : S.card ≤ d * ((nfold E d).image (· % m)).card := by
    have : S.card ≤ ((range d) ×ˢ ((nfold E d).image (· % m))).card := by
      apply Finset.card_le_card_of_injOn (fun s => (s / m, s % m))
      · intro s hs
        have hs' := Finset.mem_filter.1 hs
        simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range]
        refine ⟨?_, Finset.mem_image.2 ⟨s, hs'.1, rfl⟩⟩
        exact (Nat.div_lt_iff_lt_mul (by omega)).2 (by simpa [mul_comm] using hs'.2)
      · intro a _ b _ hab
        simp only [Prod.mk.injEq] at hab
        rw [← Nat.div_add_mod a m, ← Nat.div_add_mod b m, hab.1, hab.2]
    simpa [Finset.card_product] using this
  have hsub : nfold (digitSet m E k) r ⊆
      (Fintype.piFinset (fun _ : Fin k => S)).image (fun s => ∑ i : Fin k, s i * m ^ (i : ℕ)) := by
    intro x hx
    obtain ⟨s, hs, rfl⟩ := mem_nfold_digitSet m E k r x hx
    refine Finset.mem_image.2 ⟨s, Fintype.mem_piFinset.2 fun i => ?_, rfl⟩
    have hsd : s i ∈ nfold E d := nfold_mono_le E h0 hr (hs i)
    refine Finset.mem_filter.2 ⟨hsd, ?_⟩
    have hb := nfold_bound m E hE r (s i) (hs i)
    rcases Nat.eq_zero_or_pos r with h | h
    · subst h; simp at hb; simp [hb]; exact ⟨hd, hm⟩
    · have : r * m ≤ d * m := Nat.mul_le_mul_right m hr
      omega
  calc (nfold (digitSet m E k) r).card
      ≤ ((Fintype.piFinset (fun _ : Fin k => S)).image
          (fun s => ∑ i : Fin k, s i * m ^ (i : ℕ))).card := Finset.card_le_card hsub
    _ ≤ (Fintype.piFinset (fun _ : Fin k => S)).card := Finset.card_image_le
    _ = S.card ^ k := by simp [Fintype.card_piFinset]
    _ ≤ _ := Nat.pow_le_pow_left hSc k

end H4
