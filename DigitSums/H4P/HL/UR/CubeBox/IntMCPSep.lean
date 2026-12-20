import DigitSums.H4P.HL.UR.CubeBox.IntMCPModel
import DigitSums.H4.IntPC_separation_exists

/-!
# App. G, pairs: the `S⁺` pair separation (`SepPPlusExists`), PROVED

`claimP_separation_exists_holds` (H4/IntPC_separation_exists.lean) with the index set enlarged by
`j' ∈ [0, d]` (`N₀` times `d + 1`): the second target is `d − r − j' + rμ + ds` for every `j'`,
uniformly in `s ∈ [0, 2]`. The two-stage choice and the digit-truncation bound are unchanged.
-/

open Finset Polynomial
open scoped Classical

namespace H4P.HL.UR.DC.IntMCP

open H4 H4.Int H4.IntP

theorem sepPPlus_main (d : ℕ) (hd : 3 ≤ d) (m : ℕ) (E : Finset ℕ)
    (hE : HaightOK d m E) :
    ∃ c0 : ℝ, 0 < c0 ∧ ∃ l' : ℕ, ∀ s : ℝ, 0 ≤ s → s ≤ 2 → ∃ a0 : ℝ,
      lam d ≤ a0 ∧ a0 ≤ 2 * lam d ∧ SepOKPPlus d m E a0 c0 l' s := by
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
  set N0 : ℕ := d * (d + 1) * (d + 1) * (lmaxP d + 1).toNat * 2 with hN0
  set K : ℕ := 2 * d * N0 with hK
  set l' : ℕ := K + 1 with hl'
  set Tn : Finset ℕ := nfold (digitSet m E l') d with hTn
  have hTcard : Tn.card ≤ (d * C) ^ l' :=
    nfold_digitSet_card_le m d d l' hm1 (by omega) E hlt h0 le_rfl
  set S : Finset (ℕ × ℕ × ℕ × ℤ × ℕ × Bool) :=
    Finset.Icc 2 d ×ˢ Finset.range (d + 1) ×ˢ Finset.range (d + 1) ×ˢ Finset.Icc 0 (lmaxP d) ×ˢ Tn ×ˢ
      (Finset.univ : Finset Bool) with hS
  have hScard : S.card ≤ N0 * Tn.card := by
    rw [hS]
    simp only [Finset.card_product, Nat.card_Icc, Int.card_Icc, Finset.card_range,
      Finset.card_univ, Fintype.card_bool]
    have h1 : d + 1 - 2 ≤ d := by omega
    have h2 : (lmaxP d + 1 - 0).toNat = (lmaxP d + 1).toNat := by simp
    rw [h2, hN0]
    calc (d + 1 - 2) * ((d + 1) * ((d + 1) * ((lmaxP d + 1).toNat * (Tn.card * 2))))
        ≤ d * ((d + 1) * ((d + 1) * ((lmaxP d + 1).toNat * (Tn.card * 2)))) :=
          Nat.mul_le_mul_right _ h1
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
    (fun i => 2 * lam d * (i.2.2.2.1 : ℝ) - 0.9 * (i.2.1 : ℝ)
      - lam d * (i.2.2.2.2.1 : ℝ) / (m : ℝ) ^ l'
      - (if i.2.2.2.2.2 then ((d : ℝ) - (i.1 : ℝ) - (i.2.2.1 : ℝ) + (i.1 : ℝ) * mu d + (d : ℝ) * s)
          else 0))
    (fun i => ((i.1 : ℕ) : ℝ))
    (fun i hi => by
      have := (Finset.mem_Icc.1 (Finset.mem_product.1 hi).1).1
      have : (2 : ℝ) ≤ ((i.1 : ℕ) : ℝ) := by exact_mod_cast this
      linarith)
    ρ ρ (lam d) hρpos hρpos.le hlampos hsum
  refine ⟨a0, ha0.1, ha0.2, ?_⟩
  clear_value S Tn l' K N0
  intro k hk r j j' hr hjj hrj l hl0 hl σ hσ
  obtain ⟨q, rfl⟩ : ∃ q, k = q + l' := ⟨k - l', by omega⟩
  obtain ⟨σ', hσ', hlo, hhi⟩ := claimP_separation_exists_top m hm2 E hlt r l' q σ hσ
  have hσT : σ' ∈ Tn := by rw [hTn]; exact nfold_mono_le (digitSet m E l') (claimP_separation_exists_zero_mem m E h0 l') (by omega : r ≤ d) hσ'
  have hr2 : r ∈ Finset.Icc 2 d := Finset.mem_Icc.2 ⟨hr, by omega⟩
  have hj : j ∈ Finset.range (d + 1) := Finset.mem_range.2 (by omega)
  have hj' : j' ∈ Finset.range (d + 1) := Finset.mem_range.2 (by omega)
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
  · have hmem : ((r, j, j', l, σ', false) : ℕ × ℕ × ℕ × ℤ × ℕ × Bool) ∈ S := by
      rw [hS]; simp only [Finset.mem_product]
      exact ⟨hr2, hj, hj', hlmem, hσT, Finset.mem_univ _⟩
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
  · have hmem : ((r, j, j', l, σ', true) : ℕ × ℕ × ℕ × ℤ × ℕ × Bool) ∈ S := by
      rw [hS]; simp only [Finset.mem_product]
      exact ⟨hr2, hj, hj', hlmem, hσT, Finset.mem_univ _⟩
    have := hav _ hmem (2 * lam d * (l : ℝ) - 0.9 * (j : ℝ) - lam d * (σ : ℝ) / (m : ℝ) ^ (q + l')
        - ((d : ℝ) - (r : ℝ) - (j' : ℝ) + (r : ℝ) * mu d + (d : ℝ) * s))
      (by
        simp only [↓reduceIte]
        have e : 2 * lam d * (l : ℝ) - 0.9 * (j : ℝ) - lam d * (σ : ℝ) / (m : ℝ) ^ (q + l')
            - ((d : ℝ) - (r : ℝ) - (j' : ℝ) + (r : ℝ) * mu d + (d : ℝ) * s)
            - (2 * lam d * (l : ℝ) - 0.9 * (j : ℝ) - lam d * (σ' : ℝ) / (m : ℝ) ^ l'
              - ((d : ℝ) - (r : ℝ) - (j' : ℝ) + (r : ℝ) * mu d + (d : ℝ) * s))
            = lam d * (σ' : ℝ) / (m : ℝ) ^ l' - lam d * (σ : ℝ) / (m : ℝ) ^ (q + l') := by ring
        rw [e]; exact hdist)
    simp only [↓reduceIte] at this
    have e : 2 * lam d * (l : ℝ) - 0.9 * (j : ℝ) - lam d * (σ : ℝ) / (m : ℝ) ^ (q + l')
        - ((d : ℝ) - (r : ℝ) - (j' : ℝ) + (r : ℝ) * mu d + (d : ℝ) * s) - (r : ℝ) * a0 =
        2 * lam d * (l : ℝ) - (r : ℝ) * a0 - 0.9 * (j : ℝ) - lam d * (σ : ℝ) / (m : ℝ) ^ (q + l')
          - ((d : ℝ) - (r : ℝ) - (j' : ℝ) + (r : ℝ) * mu d + (d : ℝ) * s) := by ring
    rw [e] at this
    exact this

theorem sepPPlusExists_holds (d : ℕ) (hd : 3 ≤ d) : SepPPlusExists d := by
  intro m E hE
  obtain ⟨c0, hc0, l', h⟩ := sepPPlus_main d hd m E hE
  choose! a0 ha using h
  exact ⟨a0, c0, hc0, l', fun s h0 h2 => ha s h0 h2⟩

/-- **The pair skeleton with the separation node closed** (`d ≥ 3`). -/
theorem mcPair_of_claims3 (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (γ : ℝ) (q : ℕ) (u : ℝ)
    (hu : 0 < u) (hS : SamplingMCPP b d γ 0 q u) (hH : HighMCPP b d γ 0 q u)
    (hL : LowMCPP b d γ 0 q u) :
    ∃ c : ℝ, 0 < c ∧ ∃ η : ℝ, 0 < η ∧
      ∀ P : ℤ[X], P.natDegree = d → 0 < P.leadingCoeff → MultiCorner.MCPair b P γ q u c η :=
  mcPair_of_claims b hb d hd γ q u hu (sepPPlusExists_holds d hd) hS hH hL

end H4P.HL.UR.DC.IntMCP

#print axioms H4P.HL.UR.DC.IntMCP.sepPPlus_main
#print axioms H4P.HL.UR.DC.IntMCP.sepPPlusExists_holds
#print axioms H4P.HL.UR.DC.IntMCP.mcPair_of_claims3
