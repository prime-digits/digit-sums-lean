import DigitSums.PadicBorrows
import DigitSums.LemmaA1
import DigitSums.LemmaA2
import DigitSums.LemmaAprime
import DigitSums.PaperILemma51

/-!
# Paper III, Lemma `lem:padic` (c): `f_{N,α}` satisfies Lemma A and Lemma A′

Paper: `papers/paper-III-every-n/prime_plus_integer_every_n.tex`, Lemma `lem:padic` (c) and its
proof.

For `N ∈ ℤ₂^*` (`InZ2star`), `f_{N,α}(u) = e(α (2 s(u) - β_N(u)))` (`fNα`) satisfies
* (A1) of Lemma A (`lemma13c_A1`): the count of `ℓ < 2^λ` for which the identity of (A1) fails is
  at most `3 · 2^{λ - ρ}`;
* (A2) of Lemma A (`lemma13c_A2`): `|Σ_{u<2^λ} f_{N,α}(u 2^κ) e(-u t)| ≤
  2^λ (1 - 0.13 ‖2α‖²)^{⌊λ/4⌋ - 1}`;
* if no `R + 1` consecutive digits of `N` are equal and `‖α - 1/2‖ ≤ 0.04`, the bound of Lemma A′
  (`lemma13c_Aprime`): `≤ 2^λ (159/160)^{⌊λ/(R+5)⌋ - 2}`.
The proof is the paper's: choose `Q` with `N_{Q-1} = 1` beyond every argument, put
`n_Q = N mod 2^Q`; by part (a) `f_{N,α}(u) = e(α s(n_Q)) f(u)` for `u ≤ n_Q`, with `f` the
function of Lemma A for `n_Q` and `Q` (`fNα_eq`), and the constant cancels.
-/

namespace DigitSums

open Finset

/-- The digits of `N mod 2^Q` are those of `N`. -/
theorem lowPart_dig (N : ℕ → Bool) : ∀ Q j, j < Q → dig 2 j (lowPart N Q) = (N j).toNat
  | 0, j, h => absurd h (Nat.not_lt_zero _)
  | Q + 1, j, h => by
    rw [lowPart_succ,
      show lowPart N Q + (N Q).toNat * 2 ^ Q = 2 ^ Q * (N Q).toNat + lowPart N Q by ring]
    rcases Nat.lt_or_ge j Q with hj | hj
    · rw [dig_lo (by norm_num) hj]; exact lowPart_dig N Q j hj
    · have : j = Q := by omega
      subst this
      exact dig_top (Bool.toNat_lt _) (lowPart_lt N j)

theorem lowPart_testBit_eq (N : ℕ → Bool) {Q j : ℕ} (h : j < Q) :
    (lowPart N Q).testBit j = N j := by
  have h1 := lowPart_dig N Q j h
  rw [Nat.testBit_eq_decide_div_mod_eq]
  unfold dig at h1
  rw [h1]
  cases N j <;> rfl

/-- `f_A(u) = e(-α s(n)) f_{N,α}(u)` for `u ≤ n = N mod 2^Q`. -/
theorem fNα_eq (N : ℕ → Bool) (Q : ℕ) (α : ℝ) {u : ℕ} (hu : u ≤ lowPart N Q) :
    fA Q (lowPart N Q) α u = ee (-(α * s (lowPart N Q))) * fNα N α u := by
  have hn := lowPart_lt N Q
  have hRQ : RQ Q (lowPart N Q) u = lowPart N Q - u := by
    have h1 := RQ_cast Q (lowPart N Q) u
    have h2 : (((lowPart N Q : ℤ) - u) % 2 ^ Q) = (lowPart N Q : ℤ) - u := by
      apply Int.emod_eq_of_lt (by omega)
      have : ((lowPart N Q : ℕ) : ℤ) < (2 : ℤ) ^ Q := by exact_mod_cast hn
      linarith
    have h3 : ((RQ Q (lowPart N Q) u : ℕ) : ℤ) = ((lowPart N Q - u : ℕ) : ℤ) := by
      rw [h1, h2]; push_cast [hu]; ring
    exact_mod_cast h3
  rw [fA, DQ, hRQ, ← ee_D_eq hn (fun j hj => (lowPart_testBit_eq N hj).symm) hu α]
  exact congrArg ee (by push_cast; ring)

/-- A position `J ≥ m` with `N_J = 1`, so `Q = J + 1` has every argument below `N mod 2^Q`. -/
theorem exists_big_one {N : ℕ → Bool} (hN : InZ2star N) (m : ℕ) : ∃ J, m ≤ J ∧ N J = true := by
  obtain ⟨J, hJ, hmJ⟩ := hN.exists_gt m
  exact ⟨J, hmJ.le, hJ⟩

/-- **Lemma `lem:padic` (c), (A1).** -/
theorem lemma13c_A1 {N : ℕ → Bool} (hN : InZ2star N) (α : ℝ) (κ lam ρ : ℕ) (hρ : ρ < lam) :
    ((range (2 ^ lam)).filter (fun ℓ => ∃ k₁ < 2 ^ κ, ∃ k₂ < 2 ^ κ,
      fNα N α (ℓ * 2 ^ κ + k₁ + k₂) * starRingEnd ℂ (fNα N α (ℓ * 2 ^ κ + k₁)) ≠
        fNα N α ((ℓ * 2 ^ κ + k₁ + k₂) % 2 ^ (κ + ρ)) *
          starRingEnd ℂ (fNα N α ((ℓ * 2 ^ κ + k₁) % 2 ^ (κ + ρ))))).card ≤ 3 * 2 ^ (lam - ρ) := by
  obtain ⟨J, hJ, hNJ⟩ := exists_big_one hN (κ + lam + 1)
  set n := lowPart N (J + 1) with hn
  have hbig : 2 ^ J ≤ n := lowPart_ge N hNJ (Nat.lt_succ_self J)
  have hc : ∀ u ≤ n, fA (J + 1) n α u = ee (-(α * s n)) * fNα N α u :=
    fun u hu => fNα_eq N (J + 1) α hu
  have hpair : ∀ a ≤ n, ∀ b ≤ n, fA (J + 1) n α a * starRingEnd ℂ (fA (J + 1) n α b) =
      fNα N α a * starRingEnd ℂ (fNα N α b) := by
    intro a ha b hb
    rw [hc a ha, hc b hb, map_mul, conj_ee]
    have : ee (-(α * s n)) * fNα N α a * (ee (-(-(α * s n))) * starRingEnd ℂ (fNα N α b)) =
        (ee (-(α * s n)) * ee (-(-(α * s n)))) * (fNα N α a * starRingEnd ℂ (fNα N α b)) := by ring
    rw [this, ← ee_add, show -(α * s n) + -(-(α * s n)) = 0 by ring, ee_zero, one_mul]
  have hle : ∀ ℓ < 2 ^ lam, ∀ k₁ < 2 ^ κ, ∀ k₂ < 2 ^ κ, ℓ * 2 ^ κ + k₁ + k₂ ≤ n := by
    intro ℓ hℓ k₁ hk₁ k₂ hk₂
    have h1 : ℓ * 2 ^ κ + k₁ + k₂ < (ℓ + 2) * 2 ^ κ := by nlinarith
    have h2 : (ℓ + 2) * 2 ^ κ ≤ 2 ^ (κ + lam + 1) := by
      have : ℓ + 2 ≤ 2 ^ (lam + 1) := by
        have h3 : 2 ≤ 2 ^ lam := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ lam := Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [pow_succ]; omega
      calc (ℓ + 2) * 2 ^ κ ≤ 2 ^ (lam + 1) * 2 ^ κ := Nat.mul_le_mul_right _ this
        _ = 2 ^ (κ + lam + 1) := by rw [← pow_add]; congr 1; omega
    have h3 : 2 ^ (κ + lam + 1) ≤ 2 ^ J := Nat.pow_le_pow_right (by norm_num) hJ
    omega
  have hset : (range (2 ^ lam)).filter (fun ℓ => ∃ k₁ < 2 ^ κ, ∃ k₂ < 2 ^ κ,
      fNα N α (ℓ * 2 ^ κ + k₁ + k₂) * starRingEnd ℂ (fNα N α (ℓ * 2 ^ κ + k₁)) ≠
        fNα N α ((ℓ * 2 ^ κ + k₁ + k₂) % 2 ^ (κ + ρ)) *
          starRingEnd ℂ (fNα N α ((ℓ * 2 ^ κ + k₁) % 2 ^ (κ + ρ)))) =
      (range (2 ^ lam)).filter (fun ℓ => ∃ k₁ < 2 ^ κ, ∃ k₂ < 2 ^ κ,
      fA (J + 1) n α (ℓ * 2 ^ κ + k₁ + k₂) * starRingEnd ℂ (fA (J + 1) n α (ℓ * 2 ^ κ + k₁)) ≠
        fA (J + 1) n α ((ℓ * 2 ^ κ + k₁ + k₂) % 2 ^ (κ + ρ)) *
          starRingEnd ℂ (fA (J + 1) n α ((ℓ * 2 ^ κ + k₁) % 2 ^ (κ + ρ)))) := by
    apply filter_congr
    intro ℓ hℓ
    rw [mem_range] at hℓ
    constructor
    · rintro ⟨k₁, hk₁, k₂, hk₂, h⟩
      refine ⟨k₁, hk₁, k₂, hk₂, ?_⟩
      have e1 := hle ℓ hℓ k₁ hk₁ k₂ hk₂
      rw [hpair _ e1 _ (by omega), hpair _ ((Nat.mod_le _ _).trans e1) _
        ((Nat.mod_le _ _).trans (by omega))]
      exact h
    · rintro ⟨k₁, hk₁, k₂, hk₂, h⟩
      refine ⟨k₁, hk₁, k₂, hk₂, ?_⟩
      have e1 := hle ℓ hℓ k₁ hk₁ k₂ hk₂
      rw [hpair _ e1 _ (by omega), hpair _ ((Nat.mod_le _ _).trans e1) _
        ((Nat.mod_le _ _).trans (by omega))] at h
      exact h
  rw [hset]
  exact lemmaA1 (J + 1) n α κ lam ρ hρ

/-- The sums of (A2) and Lemma A′ for `f_{N,α}` and for the function of Lemma A have the same
modulus. -/
theorem norm_sum_fNα_eq {N : ℕ → Bool} (hN : InZ2star N) (α : ℝ) (κ lam : ℕ) (t : ℝ) :
    ∃ J, κ + lam ≤ J ∧ N J = true ∧
      ‖∑ u ∈ range (2 ^ lam), fNα N α (u * 2 ^ κ) * ee (-(u * t))‖ =
        ‖∑ u ∈ range (2 ^ lam), fA (J + 1) (lowPart N (J + 1)) α (u * 2 ^ κ) * ee (-(u * t))‖ := by
  obtain ⟨J, hJ, hNJ⟩ := exists_big_one hN (κ + lam)
  refine ⟨J, hJ, hNJ, ?_⟩
  have hbig : 2 ^ J ≤ lowPart N (J + 1) := lowPart_ge N hNJ (Nat.lt_succ_self J)
  have hsum : ∑ u ∈ range (2 ^ lam), fA (J + 1) (lowPart N (J + 1)) α (u * 2 ^ κ) * ee (-(u * t)) =
      ee (-(α * s (lowPart N (J + 1)))) *
        ∑ u ∈ range (2 ^ lam), fNα N α (u * 2 ^ κ) * ee (-(u * t)) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro u hu
    have hle : u * 2 ^ κ ≤ lowPart N (J + 1) := by
      have h1 : u * 2 ^ κ < 2 ^ lam * 2 ^ κ :=
        Nat.mul_lt_mul_of_pos_right (mem_range.1 hu) (by positivity)
      have h2 : 2 ^ lam * 2 ^ κ ≤ 2 ^ J := by
        rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    rw [fNα_eq N (J + 1) α hle]; ring
  rw [hsum, norm_mul, norm_ee, one_mul]

/-- **Lemma `lem:padic` (c), (A2).** -/
theorem lemma13c_A2 {N : ℕ → Bool} (hN : InZ2star N) (α : ℝ) (κ lam : ℕ) (t : ℝ) :
    ‖∑ u ∈ range (2 ^ lam), fNα N α (u * 2 ^ κ) * ee (-(u * t))‖ ≤
      2 ^ lam * (1 - 0.13 * dnorm (2 * α) ^ 2) ^ (lam / 4 - 1) := by
  obtain ⟨J, -, -, h⟩ := norm_sum_fNα_eq hN α κ lam t
  rw [h]
  exact lemmaA2 (lowPart_lt N (J + 1)) α κ lam t

/-- **Lemma `lem:padic` (c), Lemma A′**: if no `R + 1` consecutive digits of `N` are equal and
`‖α - 1/2‖ ≤ 0.04`. -/
theorem lemma13c_Aprime {N : ℕ → Bool} (hN : InZ2star N) {R : ℕ}
    (hrun : ∀ p, ∃ q, p ≤ q ∧ q < p + R ∧ N q ≠ N (q + 1)) {α : ℝ}
    (hα : dnorm (α - 1 / 2) ≤ 0.04) (κ lam : ℕ) (t : ℝ) :
    ‖∑ u ∈ range (2 ^ lam), fNα N α (u * 2 ^ κ) * ee (-(u * t))‖ ≤
      2 ^ lam * (159 / 160) ^ (lam / (R + 5) - 2) := by
  have hR : 1 ≤ R := by
    obtain ⟨q, hq0, hqR, -⟩ := hrun 0
    omega
  obtain ⟨J, -, -, h⟩ := norm_sum_fNα_eq hN α κ lam t
  rw [h]
  refine lemmaAprime (lowPart_lt N (J + 1)) hR ?_ hα κ lam t
  intro p hp
  obtain ⟨q, hpq, hqR, hne⟩ := hrun p
  refine ⟨q, hpq, hqR, ?_⟩
  have e1 : bit (lowPart N (J + 1)) q = (N q).toNat := lowPart_dig N (J + 1) q (by omega)
  have e2 : bit (lowPart N (J + 1)) (q + 1) = (N (q + 1)).toNat :=
    lowPart_dig N (J + 1) (q + 1) (by omega)
  rw [e1, e2]
  intro h
  apply hne
  revert h
  cases N q <;> cases N (q + 1) <;> simp

end DigitSums

#print axioms DigitSums.lowPart_dig
#print axioms DigitSums.fNα_eq
#print axioms DigitSums.lemma13c_A1
#print axioms DigitSums.lemma13c_A2
#print axioms DigitSums.lemma13c_Aprime
