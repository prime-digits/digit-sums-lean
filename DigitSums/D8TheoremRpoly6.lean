import DigitSums.D8TheoremRpoly5

/-!
# D8 §4: Theorem R^poly, the small frequencies — `S̃_W = I₁ - I₂` (work package D8-R6)

Paper: `notes/round4-2026-11-25/papers-staging/D8-central-without-note/central_without_the_note.tex`
(md5 9f926721…), Section `sec:few`, proof of Theorem `thm:wg14-poly`, paragraph "Small
frequencies, from `Λ̃_W` to `M`": "Write `V' = ∏_{3≤p≤w}(1-1/p)^{-1}`, `W' = W/2` …; then
`S̃ = I₁ - I₂` with `I₁ = 2V' Σ_{m≤N odd} 1_{(m,W')=1} E(m)` and
`I₂ = 2V' Σ_{m≤N odd} 1_{(m,W')=1} χ̃(m) m^{β̃-1} E(m)`", and "`W/φ(W) = 2V'`".

* `Wratio_eq`: `W/φ(W) = 2/V` with `V = Vodd w = ∏_{3≤p≤w}(1-1/p)`, for `w ≥ 2`.
* `coprime_W_odd`, `not_coprime_W_even`: for odd `m`, `(m, W) = 1 ⇔ (m, W') = 1` (`W' = Podd w`);
  for even `m`, `(m, W) ≠ 1`.
* `SwC_siegel_eq`, `SwC_none_eq`: `S̃_W = (2/V)(I₁' - I₂')` and `S̃_W = (2/V) I₁'` with
  `I₁' = Σ_{m<n odd} 1_{(m,W')=1} E(m)`, `I₂' = Σ_{m<n odd} 1_{(m,W')=1} χ̃(m) m^{β̃-1} E(m)`.

Status: Lean-checked (kernel); statement fidelity not yet refereed.
-/

set_option autoImplicit false

namespace DigitSums.D8TheoremRpoly6

open Finset Real DigitSums
open DigitSums.D8TheoremRpoly4 (Dr)
open DigitSums.D8TheoremRpoly5 (SwC)

/-! ## `W/φ(W) = 2/V` -/

lemma primorial_eq_filter (k : ℕ) :
    primorial k = ∏ p ∈ (range (k + 1)).filter Nat.Prime, p := rfl

lemma primeFactors_primorial' (k : ℕ) :
    (primorial k).primeFactors = (range (k + 1)).filter Nat.Prime := by
  rw [primeFactors_primorial]; rfl

/-- `φ(W)/W = ∏_{p ≤ k} (1 - 1/p)` for `W = k#`. -/
theorem totient_div_primorial (k : ℕ) :
    (Nat.totient (primorial k) : ℝ) / primorial k =
      ∏ p ∈ (range (k + 1)).filter Nat.Prime, (1 - 1 / (p : ℝ)) := by
  have h := Nat.totient_mul_prod_primeFactors (primorial k)
  rw [primeFactors_primorial', ← primorial_eq_filter] at h
  have hφ : Nat.totient (primorial k) = ∏ p ∈ (range (k + 1)).filter Nat.Prime, (p - 1) := by
    rw [mul_comm (primorial k)] at h
    exact Nat.eq_of_mul_eq_mul_right (primorial_pos k) h
  have hpos : ∀ p ∈ (range (k + 1)).filter Nat.Prime, (0 : ℝ) < p := fun p hp => by
    exact_mod_cast (mem_filter.1 hp).2.pos
  rw [hφ, primorial_eq_filter, Nat.cast_prod, Nat.cast_prod, ← prod_div_distrib]
  refine prod_congr rfl fun p hp => ?_
  have hp1 : 1 ≤ p := (mem_filter.1 hp).2.one_lt.le
  have := hpos p hp
  rw [Nat.cast_sub hp1, Nat.cast_one]; field_simp

/-- **`W/φ(W) = 2/V`** for `w ≥ 2`, `V = ∏_{3≤p≤w}(1-1/p)` (the paper's `W/φ(W) = 2V'`). -/
theorem Wratio_eq {w : ℝ} (hw : 2 ≤ w) :
    (D8TheoremRpoly.Wof w : ℝ) / (Nat.totient (D8TheoremRpoly.Wof w) : ℝ) =
      2 / D8TheoremRpoly.Vodd w := by
  have hk : 2 ≤ ⌊w⌋₊ := Nat.le_floor (by exact_mod_cast hw)
  have h := totient_div_primorial ⌊w⌋₊
  have hsplit : ∏ p ∈ (range (⌊w⌋₊ + 1)).filter Nat.Prime, (1 - 1 / (p : ℝ)) =
      (1 - 1 / 2) * D8TheoremRpoly.Vodd w := by
    rw [← prod_filter_mul_prod_filter_not ((range (⌊w⌋₊ + 1)).filter Nat.Prime) (fun p => p ≠ 2)]
    have h2 : ((range (⌊w⌋₊ + 1)).filter Nat.Prime).filter (fun p => ¬ p ≠ 2) = {2} := by
      ext p; simp only [mem_filter, mem_range, not_not, mem_singleton]
      constructor
      · rintro ⟨-, h⟩; exact h
      · rintro rfl; exact ⟨⟨by omega, Nat.prime_two⟩, rfl⟩
    rw [h2, prod_singleton, filter_filter, mul_comm]
    unfold D8TheoremRpoly.Vodd
    norm_num
  have hV : 0 < D8TheoremRpoly.Vodd w := by
    unfold D8TheoremRpoly.Vodd
    refine prod_pos fun p hp => ?_
    have := (mem_filter.1 hp).2.1.two_le
    have : (2 : ℝ) ≤ p := by exact_mod_cast this
    rw [sub_pos, div_lt_one (by linarith)]; linarith
  unfold D8TheoremRpoly.Wof
  have hW : (0 : ℝ) < primorial ⌊w⌋₊ := by exact_mod_cast primorial_pos _
  have hφ : (0 : ℝ) < Nat.totient (primorial ⌊w⌋₊) := by
    exact_mod_cast Nat.totient_pos.2 (primorial_pos _)
  rw [hsplit] at h
  rw [div_eq_div_iff hφ.ne' hV.ne']
  rw [div_eq_iff hW.ne'] at h
  nlinarith

theorem Vodd_pos (w : ℝ) : 0 < D8TheoremRpoly.Vodd w := by
  unfold D8TheoremRpoly.Vodd
  refine prod_pos fun p hp => ?_
  have := (mem_filter.1 hp).2.1.two_le
  have : (2 : ℝ) ≤ p := by exact_mod_cast this
  rw [sub_pos, div_lt_one (by linarith)]; linarith

/-! ## Coprimality with `W` and with `W' = Podd w` -/

theorem coprime_W_odd {w : ℝ} {m : ℕ} (hm : m % 2 = 1) :
    Nat.Coprime m (D8TheoremRpoly.Wof w) ↔ Nat.Coprime m (D8TheoremRpoly.Podd w) := by
  unfold D8TheoremRpoly.Wof D8TheoremRpoly.Podd
  rw [primorial_eq_filter, Nat.coprime_prod_right_iff, Nat.coprime_prod_right_iff]
  constructor
  · intro h p hp
    rw [mem_filter] at hp
    exact h p (mem_filter.2 ⟨hp.1, hp.2.1⟩)
  · intro h p hp
    rw [mem_filter] at hp
    by_cases h2 : p = 2
    · subst h2; rw [Nat.coprime_two_right]; exact Nat.odd_iff.2 hm
    · exact h p (mem_filter.2 ⟨hp.1, hp.2, h2⟩)

theorem not_coprime_W_even {w : ℝ} (hw : 2 ≤ w) {m : ℕ} (hm : m % 2 = 0) :
    ¬ Nat.Coprime m (D8TheoremRpoly.Wof w) := by
  unfold D8TheoremRpoly.Wof
  rw [primorial_eq_filter, Nat.coprime_prod_right_iff]
  intro h
  have hk : 2 ≤ ⌊w⌋₊ := Nat.le_floor (by exact_mod_cast hw)
  have := h 2 (mem_filter.2 ⟨mem_range.2 (by omega), Nat.prime_two⟩)
  rw [Nat.coprime_two_right] at this
  have := Nat.odd_iff.1 this; omega

/-! ## `S̃_W = I₁ - I₂` -/

/-- `I₁' = Σ_{m<n odd} 1_{(m,W')=1} E(m)`, `E(m) = e(α D(m))`. -/
noncomputable def I1 (n : ℕ) (w α : ℝ) : ℂ :=
  ∑ m ∈ (range n).filter (fun m => m % 2 = 1),
    (if Nat.Coprime m (D8TheoremRpoly.Podd w) then (1 : ℂ) else 0) * ee (α * Dr n m)

/-- `I₂' = Σ_{m<n odd} 1_{(m,W')=1} χ̃(m) m^{β̃-1} E(m)`. -/
noncomputable def I2 (n : ℕ) (w : ℝ) (q : ℕ) (χ : DirichletCharacter ℂ q) (β α : ℝ) : ℂ :=
  ∑ m ∈ (range n).filter (fun m => m % 2 = 1),
    (if Nat.Coprime m (D8TheoremRpoly.Podd w) then (1 : ℂ) else 0) *
      (χ (m : ZMod q) * (((m : ℝ) ^ (β - 1) : ℝ) : ℂ)) * ee (α * Dr n m)

lemma sum_range_odd_split (n : ℕ) (F : ℕ → ℂ) (hF : ∀ m, m % 2 = 0 → F m = 0) :
    ∑ m ∈ range n, F m = ∑ m ∈ (range n).filter (fun m => m % 2 = 1), F m := by
  rw [sum_filter]
  refine sum_congr rfl fun m _ => ?_
  split_ifs with h
  · rfl
  · exact hF m (by omega)

/-- **`S̃_W = (2/V)(I₁' - I₂')`** (Siegel case), for `w ≥ 2`. -/
theorem SwC_siegel_eq {w : ℝ} (hw : 2 ≤ w) (n : ℕ) (q : ℕ) (χ : DirichletCharacter ℂ q) (β α : ℝ) :
    SwC n (fun m => D8TheoremRpoly.LamTildeSiegel w q χ β m) α =
      ((2 / D8TheoremRpoly.Vodd w : ℝ) : ℂ) * (I1 n w α - I2 n w q χ β α) := by
  unfold SwC I1 I2
  rw [sum_range_odd_split n _ (fun m hm => ?_), ← sum_sub_distrib, mul_sum]
  · refine sum_congr rfl fun m hm => ?_
    have hm1 : m % 2 = 1 := (mem_filter.1 hm).2
    have hpos : (1 : ℤ) ≤ (m : ℤ) := by
      have : 1 ≤ m := by omega
      exact_mod_cast this
    unfold D8TheoremRpoly.LamTildeSiegel
    dsimp only
    rw [if_pos hpos, Int.toNat_natCast]
    have hR := Wratio_eq hw
    have hR' : ((D8TheoremRpoly.Wof w : ℂ) / (Nat.totient (D8TheoremRpoly.Wof w) : ℂ)) =
        ((2 / D8TheoremRpoly.Vodd w : ℝ) : ℂ) := by
      rw [← hR]; push_cast; rfl
    by_cases hc : Nat.Coprime m (D8TheoremRpoly.Podd w)
    · rw [if_pos ((coprime_W_odd hm1).2 hc), if_pos hc]
      push_cast at hR' ⊢
      rw [hR']; ring
    · rw [if_neg (fun h => hc ((coprime_W_odd hm1).1 h)), if_neg hc]
      simp
  · have hm0 : ¬ ((1 : ℤ) ≤ (m : ℤ)) ∨ ¬ Nat.Coprime m (D8TheoremRpoly.Wof w) :=
      Or.inr (not_coprime_W_even hw hm)
    unfold D8TheoremRpoly.LamTildeSiegel
    dsimp only
    rcases hm0 with h | h
    · rw [if_neg h, zero_mul]
    · by_cases hp : (1 : ℤ) ≤ (m : ℤ)
      · rw [if_pos hp, Int.toNat_natCast, if_neg h]; simp
      · rw [if_neg hp, zero_mul]

/-- **`S̃_W = (2/V) I₁'`** (no Siegel zero), for `w ≥ 2`. -/
theorem SwC_none_eq {w : ℝ} (hw : 2 ≤ w) (n : ℕ) (α : ℝ) :
    SwC n (fun m => D8TheoremRpoly.LamTilde0 w m) α =
      ((2 / D8TheoremRpoly.Vodd w : ℝ) : ℂ) * I1 n w α := by
  unfold SwC I1
  rw [sum_range_odd_split n _ (fun m hm => ?_), mul_sum]
  · refine sum_congr rfl fun m hm => ?_
    have hm1 : m % 2 = 1 := (mem_filter.1 hm).2
    have hpos : (1 : ℤ) ≤ (m : ℤ) := by
      have : 1 ≤ m := by omega
      exact_mod_cast this
    unfold D8TheoremRpoly.LamTilde0
    dsimp only
    rw [if_pos hpos, Int.toNat_natCast]
    have hR := Wratio_eq hw
    have hR' : ((D8TheoremRpoly.Wof w : ℂ) / (Nat.totient (D8TheoremRpoly.Wof w) : ℂ)) =
        ((2 / D8TheoremRpoly.Vodd w : ℝ) : ℂ) := by
      rw [← hR]; push_cast; rfl
    by_cases hc : Nat.Coprime m (D8TheoremRpoly.Podd w)
    · rw [if_pos ((coprime_W_odd hm1).2 hc), if_pos hc]
      push_cast at hR' ⊢
      rw [hR']; ring
    · rw [if_neg (fun h => hc ((coprime_W_odd hm1).1 h)), if_neg hc]
      simp
  · unfold D8TheoremRpoly.LamTilde0
    dsimp only
    by_cases hp : (1 : ℤ) ≤ (m : ℤ)
    · rw [if_pos hp, Int.toNat_natCast, if_neg (not_coprime_W_even hw hm)]; simp
    · rw [if_neg hp, zero_mul]

end DigitSums.D8TheoremRpoly6

#print axioms DigitSums.D8TheoremRpoly6.Wratio_eq
#print axioms DigitSums.D8TheoremRpoly6.SwC_siegel_eq
#print axioms DigitSums.D8TheoremRpoly6.SwC_none_eq
