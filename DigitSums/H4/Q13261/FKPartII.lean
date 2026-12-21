import Mathlib
import DigitSums.H4.Q13261.Q13261Cert
import DigitSums.H4.Q13261.FKKernel
import DigitSums.H4.Q13261.FKFejer
import DigitSums.H4.Q13261.FKSetup
import DigitSums.H4.Q13261.FKPartI
import DigitSums.H4.Q13261.FKPartIMain
import DigitSums.H4.Q13261.FKCheb
import DigitSums.H4.Q13261.FKVar
import DigitSums.H4.Q13261.FKBox
import DigitSums.H4.Q13261.FKSub

/-!
# Q13313 / FKPartII: Theorem (ii), the Fejér–Khintchine anti-concentration (finite atomic measures)

`partII`:  `8 r M E² ≤ I_2`, `16 r ≤ M²`, every arc `[k/H,(k+1)/H)` of mass `≤ E`  ⟹
`(2/5) r! (I_2/(8M))^r ≤ I_{2r}`.
-/

namespace Q13313

open Finset

/-- distinct-tuple lower bound, for an arbitrary finite index type. -/
lemma distinct_tuple_general {U : Type*} [Fintype U] [DecidableEq U] (a : U → ℝ) (amax : ℝ)
    (ha0 : ∀ u, 0 ≤ a u) (hal : ∀ u, a u ≤ amax) (hamax : 0 ≤ amax) (r : ℕ)
    (hr : (r : ℝ) * amax ≤ ∑ u, a u) :
    ((∑ u, a u) - r * amax) ^ r ≤ ∑ f : Fin r ↪ U, ∏ j, a (f j) := by
  set e := Fintype.equivFin U with he
  have key := Q13261Cert.distinct_tuple_prod_lb (N := Fintype.card U) (fun n => a (e.symm n)) amax
    (fun n => ha0 _) (fun n => hal _) hamax r (by
      rw [show (∑ n, a (e.symm n)) = ∑ u, a u from Equiv.sum_comp e.symm a]; exact hr)
  rw [show (∑ n, a (e.symm n)) = ∑ u, a u from Equiv.sum_comp e.symm a] at key
  refine key.trans (le_of_eq ?_)
  exact Fintype.sum_equiv (Equiv.embeddingCongr (Equiv.refl (Fin r)) e.symm) _ _
    (fun f => by simp [Equiv.embeddingCongr_apply])


variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma Imom_nonneg {H : ℕ} (hH : 1 ≤ H) (r : ℕ) (m x : ι → ℝ) : 0 ≤ Imom H r m x := by
  have hHpos : (0 : ℝ) < H := by exact_mod_cast hH
  unfold Imom
  apply mul_nonneg (by positivity)
  apply sum_nonneg
  intro h hh
  apply mul_nonneg _ (by positivity)
  rw [mem_Ioo] at hh
  have : |(h : ℝ)| ≤ H := by
    rw [abs_le]; constructor
    · have : (-(H : ℤ)) < h := hh.1
      have : ((-(H : ℤ) : ℤ) : ℝ) < (h : ℝ) := by exact_mod_cast this
      push_cast at this; linarith
    · exact_mod_cast hh.2.le
  rw [sub_nonneg, div_le_one hHpos]; exact this

/-- **Theorem (ii)** (Fejér–Khintchine anti-concentration, finitely supported measures). -/
theorem partII_eta {H M : ℕ} [NeZero H] [NeZero M] (r : ℕ) (m x : ι → ℝ) (hm : ∀ i, 0 ≤ m i)
    (hx : ∀ i, 0 ≤ x i ∧ x i < 1) (E : ℝ) (hE0 : 0 ≤ E)
    (hE : ∀ k, arcMass (arcIdx H x hx) m k ≤ E) (hM : (16 : ℝ) * r ≤ (M : ℝ) ^ 2)
    (η : ℝ) (hη0 : 0 ≤ η) (hη : η ≤ Imom H 1 m x / (8 * M))
    (hdisp : 8 * (r : ℝ) * M * E ^ 2 ≤ Imom H 1 m x + 8 * M * η) :
    (2 / 5) * (r.factorial : ℝ) * (Imom H 1 m x / (8 * M) - η) ^ r ≤ Imom H r m x := by
  have hH : 1 ≤ H := Nat.pos_of_ne_zero (NeZero.ne H)
  have hHpos : (0 : ℝ) < H := by exact_mod_cast hH
  have hMpos : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  set U := Fin H × Fin M with hU
  set mj : U → ℝ := mJ H M x hx m with hmj
  set τ : ℝ := 1 / (4 * H) with hτ
  set L : ℝ := 1 / ((M : ℝ) * H) with hL
  set W : (Fin r → ι × ι) → ℝ := fun p => ∏ j, (m (p j).1 * m (p j).2) with hW
  set yy : (Fin r → ι × ι) → ℝ := fun p => ∑ j, (x (p j).1 - x (p j).2) with hyy
  have hW0 : ∀ p, 0 ≤ W p := fun p => prod_nonneg fun j _ => mul_nonneg (hm _) (hm _)
  set good : ((Fin r ↪ U) × Equiv.Perm (Fin r)) → (Fin r → ι × ι) → Prop := fun σ p =>
    (∀ j, (p j).1 ∈ subA H M x hx (σ.1 j) ∧ (p j).2 ∈ subA H M x hx (σ.1 (σ.2 j))) ∧ |yy p| ≤ τ
    with hgood
  -- (a) box lower bound for each σ
  have hbox : ∀ σ : (Fin r ↪ U) × Equiv.Perm (Fin r),
      (1 / 2) * ∏ j, (mj (σ.1 j)) ^ 2 ≤ ∑ p, (if good σ p then W p else 0) := by
    intro σ
    have hτpos : 0 < τ := by positivity
    have hL0 : 0 ≤ L := by positivity
    have hrL : (r : ℝ) * L ^ 2 ≤ τ ^ 2 := by
      have e1 : L ^ 2 = 1 / ((M : ℝ) ^ 2 * (H : ℝ) ^ 2) := by rw [hL]; field_simp
      have e2 : τ ^ 2 = 1 / (16 * (H : ℝ) ^ 2) := by rw [hτ]; field_simp; ring
      rw [e1, e2, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right hM (sq_nonneg (H : ℝ))]
    have hcen : ∑ j, (cen (subA H M x hx (σ.1 j)) m x - cen (subA H M x hx (σ.1 (σ.2 j))) m x) = 0 := by
      rw [sum_sub_distrib]
      have := Equiv.sum_comp σ.2 (fun j => cen (subA H M x hx (σ.1 j)) m x)
      linarith
    have h := box_lower r (fun j => subA H M x hx (σ.1 j)) (fun j => subA H M x hx (σ.1 (σ.2 j)))
      m x hm (fun j => loArc H M (σ.1 j)) (fun j => loArc H M (σ.1 (σ.2 j))) L τ hL0 hτpos
      (fun j => subA_interval H M x hx _) (fun j => subA_interval H M x hx _) hcen hrL
    have hprod : ∏ j, ((∑ i ∈ subA H M x hx (σ.1 j), m i) * ∑ k ∈ subA H M x hx (σ.1 (σ.2 j)), m k)
        = ∏ j, (mj (σ.1 j)) ^ 2 := by
      rw [prod_mul_distrib]
      have := Equiv.prod_comp σ.2 (fun j => mj (σ.1 j))
      simp only [hmj, mJ] at this ⊢
      rw [this, ← prod_mul_distrib]
      exact prod_congr rfl fun j _ => (sq _).symm
    rw [hprod] at h
    exact h
  -- (c) pointwise bound
  have huniq : ∀ p σ σ', good σ p → good σ' p → σ = σ' := by
    intro p σ σ' h1 h2
    have hu : ∀ j, σ.1 j = σ'.1 j := by
      intro j
      have a1 := (mem_filter.mp (h1.1 j).1).2
      have a2 := (mem_filter.mp (h2.1 j).1).2
      exact a1.symm.trans a2
    have hu' : σ.1 = σ'.1 := Function.Embedding.ext hu
    have hπ : σ.2 = σ'.2 := by
      ext j
      have a1 := (mem_filter.mp (h1.1 j).2).2
      have a2 := (mem_filter.mp (h2.1 j).2).2
      have : σ.1 (σ.2 j) = σ'.1 (σ'.2 j) := a1.symm.trans a2
      rw [← hu (σ'.2 j)] at this
      exact congrArg Fin.val (σ.1.injective this)
    exact Prod.ext hu' hπ
  have hpt : ∀ p, ∑ σ : (Fin r ↪ U) × Equiv.Perm (Fin r), (if good σ p then W p else 0) ≤
      (5 / 4) * (W p * Phi H (yy p)) := by
    intro p
    by_cases hex : ∃ σ, good σ p
    · obtain ⟨σ0, hσ0⟩ := hex
      rw [sum_eq_single σ0 (fun σ _ hne => by
          rw [if_neg]; intro hg; exact hne (huniq p σ σ0 hg hσ0)) (by simp)]
      rw [if_pos hσ0]
      have := Phi_ge_four_fifths H hH (yy p) (by
        have := hσ0.2; rw [hτ] at this; exact this)
      nlinarith [hW0 p]
    · push_neg at hex
      rw [sum_eq_zero (fun σ _ => by rw [if_neg (hex σ)])]
      exact mul_nonneg (by norm_num) (mul_nonneg (hW0 p) (Phi_nonneg H _))
  have hI : Imom H r m x = ∑ p, W p * Phi H (yy p) := I_expand hH r m x
  have hsum1 : ∑ σ : (Fin r ↪ U) × Equiv.Perm (Fin r), ∑ p, (if good σ p then W p else 0) ≤
      (5 / 4) * Imom H r m x := by
    rw [sum_comm, hI, mul_sum]
    exact sum_le_sum fun p _ => hpt p
  have hsum2 : (1 / 2) * ∑ σ : (Fin r ↪ U) × Equiv.Perm (Fin r), ∏ j, (mj (σ.1 j)) ^ 2 ≤
      ∑ σ : (Fin r ↪ U) × Equiv.Perm (Fin r), ∑ p, (if good σ p then W p else 0) := by
    rw [mul_sum]; exact sum_le_sum fun σ _ => hbox σ
  -- (e) permutations give r!
  have hperm : ∑ σ : (Fin r ↪ U) × Equiv.Perm (Fin r), ∏ j, (mj (σ.1 j)) ^ 2 =
      (r.factorial : ℝ) * ∑ f : Fin r ↪ U, ∏ j, (mj (f j)) ^ 2 := by
    rw [Fintype.sum_prod_type]
    simp only [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    rw [mul_sum]
  -- (g) the gap
  have hs2 := partI (H := H) m x hm hx
  have hS := s2_le_sub H M x hx m
  have hI20 : 0 ≤ Imom H 1 m x := Imom_nonneg hH 1 m x
  set S : ℝ := ∑ u : U, (mj u) ^ 2 with hSdef
  have hSlb : Imom H 1 m x / (4 * M) ≤ S := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hamax : ∀ u : U, (mj u) ^ 2 ≤ E ^ 2 := by
    intro u
    have h1 := mJ_le_arcMass H M x hx m hm u
    have h2 := hE u.1
    have h0 := mJ_nonneg H M x hx m hm u
    exact pow_le_pow_left₀ h0 (h1.trans h2) 2
  have h8 : (r : ℝ) * E ^ 2 ≤ Imom H 1 m x / (8 * M) + η := by
    have e : Imom H 1 m x / (8 * M) + η - (r : ℝ) * E ^ 2 =
        (Imom H 1 m x + 8 * M * η - 8 * (r : ℝ) * M * E ^ 2) / (8 * M) := by field_simp
    have : 0 ≤ Imom H 1 m x / (8 * M) + η - (r : ℝ) * E ^ 2 := by
      rw [e]; exact div_nonneg (by linarith) (by positivity)
    linarith
  have h4 : Imom H 1 m x / (4 * M) = 2 * (Imom H 1 m x / (8 * M)) := by field_simp; ring
  have hgap : Imom H 1 m x / (8 * M) - η ≤ S - r * E ^ 2 := by linarith
  have hnn : 0 ≤ Imom H 1 m x / (8 * M) - η := by linarith
  have hdt := distinct_tuple_general (fun u : U => (mj u) ^ 2) (E ^ 2) (fun u => sq_nonneg _) hamax
    (sq_nonneg E) r (by linarith)
  have hpow : (Imom H 1 m x / (8 * M) - η) ^ r ≤ (S - r * E ^ 2) ^ r := pow_le_pow_left₀ hnn hgap r
  have hfin : (r.factorial : ℝ) * (Imom H 1 m x / (8 * M) - η) ^ r ≤
      ∑ σ : (Fin r ↪ U) × Equiv.Perm (Fin r), ∏ j, (mj (σ.1 j)) ^ 2 := by
    rw [hperm]
    exact mul_le_mul_of_nonneg_left (hpow.trans hdt) (Nat.cast_nonneg _)
  -- conclude
  have hr5 : (2 / 5) * ((r.factorial : ℝ) * (Imom H 1 m x / (8 * M) - η) ^ r) ≤ Imom H r m x := by
    nlinarith [hfin, hsum1, hsum2]
  linarith

/-- **Theorem (ii)** (finitely supported measures), `η = 0`. -/
theorem partII {H M : ℕ} [NeZero H] [NeZero M] (r : ℕ) (m x : ι → ℝ) (hm : ∀ i, 0 ≤ m i)
    (hx : ∀ i, 0 ≤ x i ∧ x i < 1) (E : ℝ) (hE0 : 0 ≤ E)
    (hE : ∀ k, arcMass (arcIdx H x hx) m k ≤ E) (hM : (16 : ℝ) * r ≤ (M : ℝ) ^ 2)
    (hdisp : 8 * (r : ℝ) * M * E ^ 2 ≤ Imom H 1 m x) :
    (2 / 5) * (r.factorial : ℝ) * (Imom H 1 m x / (8 * M)) ^ r ≤ Imom H r m x := by
  have hH : 1 ≤ H := Nat.pos_of_ne_zero (NeZero.ne H)
  have hMpos : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  have := partII_eta (H := H) (M := M) r m x hm hx E hE0 hE hM 0 le_rfl
    (by have := Imom_nonneg hH 1 m x; positivity) (by simpa using hdisp)
  simpa using this

end Q13313
