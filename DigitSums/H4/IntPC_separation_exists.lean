import Mathlib
import DigitSums.H4.IntPairSkeleton

open Finset Polynomial
open scoped Classical

namespace H4.IntP
open H4 H4.Int

lemma claimP_separation_exists_conv (m : ℕ) (E : Finset ℕ) (k r : ℕ) :
    ∀ s : Fin k → ℕ, (∀ i, s i ∈ nfold E r) →
      ∑ i, s i * m ^ (i : ℕ) ∈ nfold (digitSet m E k) r := by
  induction r with
  | zero =>
    intro s hs
    have : ∀ i, s i = 0 := fun i => by simpa [nfold] using hs i
    simp [nfold, this]
  | succ r ih =>
    intro s hs
    have hs' : ∀ i, ∃ y ∈ nfold E r, ∃ c ∈ E, s i = y + c := fun i => by
      have := hs i
      rw [nfold_succ_eq] at this
      obtain ⟨y, hy, c, hc, h⟩ := Finset.mem_add.1 this
      exact ⟨y, hy, c, hc, h.symm⟩
    choose y hy c hc hsum using hs'
    rw [nfold_succ_eq]
    refine Finset.mem_add.2 ⟨∑ i, y i * m ^ (i : ℕ), ih y hy, ∑ i, c i * m ^ (i : ℕ), ?_, ?_⟩
    · exact Finset.mem_image.2 ⟨c, Fintype.mem_piFinset.2 hc, rfl⟩
    · simp [hsum, add_mul, Finset.sum_add_distrib]

lemma claimP_separation_exists_geom (m q : ℕ) (hm : 1 ≤ m) :
    (m - 1) * ∑ i ∈ Finset.range q, m ^ i + 1 = m ^ q := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Finset.sum_range_succ, mul_add, pow_succ]
    nlinarith [ih]

lemma claimP_separation_exists_top (m : ℕ) (hm : 2 ≤ m) (E : Finset ℕ) (hE : ∀ x ∈ E, x < m)
    (r l' q σ : ℕ) (hσ : σ ∈ nfold (digitSet m E (q + l')) r) :
    ∃ σ' ∈ nfold (digitSet m E l') r, σ' * m ^ q ≤ σ ∧ σ ≤ σ' * m ^ q + r * m ^ q := by
  obtain ⟨s, hs, rfl⟩ := mem_nfold_digitSet m E (q + l') r σ hσ
  rw [Fin.sum_univ_add]
  refine ⟨∑ i : Fin l', s (Fin.natAdd q i) * m ^ (i : ℕ), ?_, ?_, ?_⟩
  · exact claimP_separation_exists_conv m E l' r _ (fun i => hs _)
  · rw [Finset.sum_mul]
    have : ∑ i : Fin l', s (Fin.natAdd q i) * m ^ (q + (i : ℕ))
        = ∑ i : Fin l', s (Fin.natAdd q i) * m ^ (i : ℕ) * m ^ q :=
      Finset.sum_congr rfl fun i _ => by rw [pow_add]; ring
    simp only [Fin.coe_natAdd, this]
    omega
  · have hlo : ∑ i : Fin q, s (Fin.castAdd l' i) * m ^ (i : ℕ) ≤ r * m ^ q := by
      have h1 : ∀ i : Fin q, s (Fin.castAdd l' i) * m ^ (i : ℕ) ≤ (r * (m - 1)) * m ^ (i : ℕ) := by
        intro i
        apply Nat.mul_le_mul_right
        have := nfold_bound m E hE r _ (hs (Fin.castAdd l' i))
        have h2 : r * m = r * (m - 1) + r := by
          rw [← Nat.mul_succ]; congr 1; omega
        omega
      calc ∑ i : Fin q, s (Fin.castAdd l' i) * m ^ (i : ℕ)
          ≤ ∑ i : Fin q, (r * (m - 1)) * m ^ (i : ℕ) := Finset.sum_le_sum fun i _ => h1 i
        _ = r * ((m - 1) * ∑ i ∈ Finset.range q, m ^ i) := by
          rw [Fin.sum_univ_eq_sum_range (fun i => (r * (m - 1)) * m ^ i) q, ← Finset.mul_sum]
          ring
        _ ≤ r * m ^ q := by
          apply Nat.mul_le_mul_left
          have := claimP_separation_exists_geom m q (by omega)
          omega
    have : ∑ i : Fin l', s (Fin.natAdd q i) * m ^ (q + (i : ℕ))
        = (∑ i : Fin l', s (Fin.natAdd q i) * m ^ (i : ℕ)) * m ^ q := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by rw [pow_add]; ring
    simp only [Fin.coe_natAdd, Fin.coe_castAdd, this] at *
    omega

lemma claimP_separation_exists_zero_mem (m : ℕ) (E : Finset ℕ) (h0 : 0 ∈ E) (k : ℕ) :
    0 ∈ digitSet m E k :=
  Finset.mem_image.2 ⟨fun _ => 0, Fintype.mem_piFinset.2 fun _ => h0, by simp⟩

theorem claimP_separation_exists_main (d : ℕ) (hd : 3 ≤ d) (m : ℕ) (E : Finset ℕ)
    (hE : HaightOK d m E) :
    ∃ c0 : ℝ, 0 < c0 ∧ ∃ l' : ℕ, ∀ s : ℝ, 0 ≤ s → s ≤ 2 → ∃ a0 : ℝ,
      lam d ≤ a0 ∧ a0 ≤ 2 * lam d ∧ SepOKP d m E a0 c0 l' s := by
  obtain ⟨hm1, hlt, h0, hcov, hcard⟩ := hE
  set C : ℕ := ((nfold E d).image (· % m)).card with hC
  have hC1 : 1 ≤ C := by
    apply Finset.card_pos.2
    refine ⟨0, Finset.mem_image.2 ⟨0, ?_, by simp⟩⟩
    exact nfold_mono_le E h0 (Nat.zero_le d) (by simp [nfold])
  have hm2 : 2 ≤ m := by nlinarith
  have hlampos : 0 < lam d := by
    unfold lam; positivity
  -- the index set
  -- choose l'
  set N0 : ℕ := d * (d + 1) * (lmaxP d + 1).toNat * 2 with hN0
  set K : ℕ := 2 * d * N0 with hK
  set l' : ℕ := K + 1 with hl'
  set Tn : Finset ℕ := nfold (digitSet m E l') d with hTn
  have hTcard : Tn.card ≤ (d * C) ^ l' :=
    nfold_digitSet_card_le m d d l' hm1 (by omega) E hlt h0 le_rfl
  set S : Finset (ℕ × ℕ × ℤ × ℕ × Bool) :=
    Finset.Icc 2 d ×ˢ Finset.range (d + 1) ×ˢ Finset.Icc 0 (lmaxP d) ×ˢ Tn ×ˢ
      (Finset.univ : Finset Bool) with hS
  have hScard : S.card ≤ N0 * Tn.card := by
    rw [hS]
    simp only [Finset.card_product, Nat.card_Icc, Int.card_Icc, Finset.card_range,
      Finset.card_univ, Fintype.card_bool]
    have h1 : d + 1 - 2 ≤ d := by omega
    have h2 : (lmaxP d + 1 - 0).toNat = (lmaxP d + 1).toNat := by simp
    rw [h2, hN0]
    calc (d + 1 - 2) * ((d + 1) * ((lmaxP d + 1).toNat * (Tn.card * 2)))
        ≤ d * ((d + 1) * ((lmaxP d + 1).toNat * (Tn.card * 2))) := Nat.mul_le_mul_right _ h1
      _ = _ := by ring
  have hkey : 2 * d * S.card < m ^ l' := by
    have h1 : 2 * d * S.card ≤ K * Tn.card := by
      calc 2 * d * S.card ≤ 2 * d * (N0 * Tn.card) := Nat.mul_le_mul_left _ hScard
        _ = K * Tn.card := by rw [hK]; ring
    have h2 : K * Tn.card ≤ 10 ^ l' * (d * C) ^ l' := by
      apply Nat.mul_le_mul _ hTcard
      have : K < 10 ^ K := Nat.lt_pow_self (by norm_num)
      exact le_trans this.le (Nat.pow_le_pow_right (by norm_num) (by omega))
    have h3 : 10 ^ l' * (d * C) ^ l' = (10 * d * C) ^ l' := by
      rw [← mul_pow]; ring_nf
    have h4 : (10 * d * C) ^ l' < m ^ l' := Nat.pow_lt_pow_left hcard (by omega)
    omega
  set ρ : ℝ := lam d * d / (m : ℝ) ^ l' with hρ
  have hmpos : (0 : ℝ) < (m : ℝ) ^ l' := by positivity
  have hρpos : 0 < ρ := by
    rw [hρ]; have : (0:ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    positivity
  have hsum : ∑ i ∈ S, 2 * (ρ + ρ) / ((i.1 : ℕ) : ℝ) < lam d := by
    have hle : ∀ i ∈ S, 2 * (ρ + ρ) / ((i.1 : ℕ) : ℝ) ≤ 2 * ρ := by
      intro i hi
      have hr : (2 : ℝ) ≤ ((i.1 : ℕ) : ℝ) := by
        have := (Finset.mem_Icc.1 (Finset.mem_product.1 hi).1).1
        exact_mod_cast this
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    calc ∑ i ∈ S, 2 * (ρ + ρ) / ((i.1 : ℕ) : ℝ) ≤ ∑ i ∈ S, 2 * ρ := Finset.sum_le_sum hle
      _ = (S.card : ℝ) * (2 * ρ) := by simp
      _ < lam d := by
        rw [hρ]
        have hk : ((2 * d * S.card : ℕ) : ℝ) < ((m ^ l' : ℕ) : ℝ) := by exact_mod_cast hkey
        push_cast at hk
        have : (S.card : ℝ) * (2 * (lam d * d / (m : ℝ) ^ l')) =
            lam d * (2 * d * S.card) / (m : ℝ) ^ l' := by
          field_simp
        rw [this, div_lt_iff₀ hmpos]
        nlinarith
  refine ⟨ρ, hρpos, l', fun s hs0 hs2 => ?_⟩
  obtain ⟨a0, ha0, hav⟩ := two_stage_choice S
    (fun i => 2 * lam d * (i.2.2.1 : ℝ) - 0.9 * (i.2.1 : ℝ) - lam d * (i.2.2.2.1 : ℝ) / (m : ℝ) ^ l'
      - (if i.2.2.2.2 then ((d : ℝ) - (i.1 : ℝ) - (i.2.1 : ℝ) + (i.1 : ℝ) * mu d + (d : ℝ) * s) else 0))
    (fun i => ((i.1 : ℕ) : ℝ))
    (fun i hi => by
      have := (Finset.mem_Icc.1 (Finset.mem_product.1 hi).1).1
      have : (2 : ℝ) ≤ ((i.1 : ℕ) : ℝ) := by exact_mod_cast this
      linarith)
    ρ ρ (lam d) hρpos hρpos.le hlampos hsum
  refine ⟨a0, ha0.1, ha0.2, ?_⟩
  clear_value S Tn l' K N0
  intro k hk r j hr hrj l hl0 hl σ hσ
  obtain ⟨q, rfl⟩ : ∃ q, k = q + l' := ⟨k - l', by omega⟩
  obtain ⟨σ', hσ', hlo, hhi⟩ := claimP_separation_exists_top m hm2 E hlt r l' q σ hσ
  have hσT : σ' ∈ Tn := by rw [hTn]; exact nfold_mono_le (digitSet m E l') (claimP_separation_exists_zero_mem m E h0 l') (by omega : r ≤ d) hσ'
  have hr2 : r ∈ Finset.Icc 2 d := Finset.mem_Icc.2 ⟨hr, by omega⟩
  have hj : j ∈ Finset.range (d + 1) := Finset.mem_range.2 (by omega)
  have hlmem : l ∈ Finset.Icc 0 (lmaxP d) := Finset.mem_Icc.2 ⟨hl0, hl⟩
  -- the distance bound
  have hdist : |lam d * (σ' : ℝ) / (m : ℝ) ^ l' - lam d * (σ : ℝ) / (m : ℝ) ^ (q + l')| ≤ ρ := by
    have hM : (0 : ℝ) < (m : ℝ) ^ q := by positivity
    have hlo' : (σ' : ℝ) * (m : ℝ) ^ q ≤ σ := by exact_mod_cast hlo
    have hhi' : (σ : ℝ) ≤ σ' * (m : ℝ) ^ q + r * (m : ℝ) ^ q := by exact_mod_cast hhi
    have hrd : (r : ℝ) ≤ d := by exact_mod_cast (by omega : r ≤ d)
    have e : lam d * (σ' : ℝ) / (m : ℝ) ^ l' - lam d * (σ : ℝ) / (m : ℝ) ^ (q + l')
        = - (lam d * ((σ : ℝ) - σ' * (m : ℝ) ^ q) / ((m : ℝ) ^ q * (m : ℝ) ^ l')) := by
      rw [pow_add]; field_simp; ring
    rw [e, abs_neg, abs_of_nonneg (by
      apply div_nonneg _ (by positivity)
      exact mul_nonneg hlampos.le (by linarith))]
    rw [hρ, div_le_div_iff₀ (by positivity) hmpos]
    have : lam d * ((σ : ℝ) - σ' * (m : ℝ) ^ q) ≤ lam d * (r * (m : ℝ) ^ q) :=
      mul_le_mul_of_nonneg_left (by linarith) hlampos.le
    have h5 : lam d * (r * (m : ℝ) ^ q) ≤ lam d * (d * (m : ℝ) ^ q) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hrd hM.le) hlampos.le
    have hmm : 0 ≤ (m : ℝ) ^ l' := hmpos.le
    calc lam d * ((σ : ℝ) - σ' * (m : ℝ) ^ q) * (m : ℝ) ^ l'
        ≤ lam d * (d * (m : ℝ) ^ q) * (m : ℝ) ^ l' :=
          mul_le_mul_of_nonneg_right (this.trans h5) hmm
      _ = lam d * d * ((m : ℝ) ^ q * (m : ℝ) ^ l') := by ring
  constructor
  · have hmem : ((r, j, l, σ', false) : ℕ × ℕ × ℤ × ℕ × Bool) ∈ S := by
      rw [hS]; simp only [Finset.mem_product]
      exact ⟨hr2, hj, hlmem, hσT, Finset.mem_univ _⟩
    have := hav _ hmem (2 * lam d * (l : ℝ) - 0.9 * (j : ℝ) - lam d * (σ : ℝ) / (m : ℝ) ^ (q + l') - 0)
      (by
        simp only [Bool.false_eq_true, ↓reduceIte]
        have e : 2 * lam d * (l : ℝ) - 0.9 * (j : ℝ) - lam d * (σ : ℝ) / (m : ℝ) ^ (q + l') - 0
            - (2 * lam d * (l : ℝ) - 0.9 * (j : ℝ) - lam d * (σ' : ℝ) / (m : ℝ) ^ l' - 0)
            = lam d * (σ' : ℝ) / (m : ℝ) ^ l' - lam d * (σ : ℝ) / (m : ℝ) ^ (q + l') := by ring
        rw [e]; exact hdist)
    simp only [Bool.false_eq_true, ↓reduceIte] at this
    have e : 2 * lam d * (l : ℝ) - 0.9 * (j : ℝ) - lam d * (σ : ℝ) / (m : ℝ) ^ (q + l') - 0 -
        (r : ℝ) * a0 = 2 * lam d * (l : ℝ) - (r : ℝ) * a0 - 0.9 * (j : ℝ)
          - lam d * (σ : ℝ) / (m : ℝ) ^ (q + l') := by ring
    rw [e] at this
    exact this
  · have hmem : ((r, j, l, σ', true) : ℕ × ℕ × ℤ × ℕ × Bool) ∈ S := by
      rw [hS]; simp only [Finset.mem_product]
      exact ⟨hr2, hj, hlmem, hσT, Finset.mem_univ _⟩
    have := hav _ hmem (2 * lam d * (l : ℝ) - 0.9 * (j : ℝ) - lam d * (σ : ℝ) / (m : ℝ) ^ (q + l')
        - ((d : ℝ) - (r : ℝ) - (j : ℝ) + (r : ℝ) * mu d + (d : ℝ) * s))
      (by
        simp only [↓reduceIte]
        have e : 2 * lam d * (l : ℝ) - 0.9 * (j : ℝ) - lam d * (σ : ℝ) / (m : ℝ) ^ (q + l')
            - ((d : ℝ) - (r : ℝ) - (j : ℝ) + (r : ℝ) * mu d + (d : ℝ) * s)
            - (2 * lam d * (l : ℝ) - 0.9 * (j : ℝ) - lam d * (σ' : ℝ) / (m : ℝ) ^ l'
              - ((d : ℝ) - (r : ℝ) - (j : ℝ) + (r : ℝ) * mu d + (d : ℝ) * s))
            = lam d * (σ' : ℝ) / (m : ℝ) ^ l' - lam d * (σ : ℝ) / (m : ℝ) ^ (q + l') := by ring
        rw [e]; exact hdist)
    simp only [↓reduceIte] at this
    have e : 2 * lam d * (l : ℝ) - 0.9 * (j : ℝ) - lam d * (σ : ℝ) / (m : ℝ) ^ (q + l')
        - ((d : ℝ) - (r : ℝ) - (j : ℝ) + (r : ℝ) * mu d + (d : ℝ) * s) - (r : ℝ) * a0 =
        2 * lam d * (l : ℝ) - (r : ℝ) * a0 - 0.9 * (j : ℝ) - lam d * (σ : ℝ) / (m : ℝ) ^ (q + l')
          - ((d : ℝ) - (r : ℝ) - (j : ℝ) + (r : ℝ) * mu d + (d : ℝ) * s) := by ring
    rw [e] at this
    exact this

theorem claimP_separation_exists_holds : claimP_separation_exists := by
  intro d hd m E hE
  obtain ⟨c0, hc0, l', h⟩ := claimP_separation_exists_main d hd m E hE
  choose! a0 ha using h
  exact ⟨a0, c0, hc0, l', fun s h0 h2 => ha s h0 h2⟩

end H4.IntP
