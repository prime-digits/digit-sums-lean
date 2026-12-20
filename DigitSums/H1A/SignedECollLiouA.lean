import Mathlib
import DigitSums.H1A.SignedESamplerTypeII
import DigitSums.H1A.SignedELiouId
/-!
# Combinatorial lemmas for the collected `λ` bound (`SignedECollLiouA`)

The square-divisor expansion `λ = 1_□ ⋆ μ` (`liouR_eq_sq_mu`), on a finite set `S ⊆ [1, N]`:
`Σ_{m ∈ S} λ(m) E(m) = Σ_{s ≤ N} 1_□(s) Σ_{t : st ∈ S} μ(t) E(st)` (`liou_expand`), the sum over
squares as a sum over `d` (`sum_sqR_mul`), the reindexing of rows `a' = D a` (`sum_Icc_dvd`,
`sum_Icc_mul`), the tail `Σ_{d > D} 1/d² ≤ 1/D` (`inv_sq_tail`) and the block moments of a
coefficient supported on multiples of `D` (`block_dvd`).
-/

namespace SignedE

open Finset ArithmeticFunction H1AVaughan DigitSums.H1A.Spec H1ADivisor
open scoped BigOperators

noncomputable section

namespace CollLiou

/-- Rows supported on multiples of `D`: `Σ_{x ≤ N} h(x) = Σ_{a ≤ N/D} h(D a)`. -/
lemma sum_Icc_dvd {M : Type*} [AddCommMonoid M] (N D : ℕ) (hD : 0 < D) (h : ℕ → M)
    (hh : ∀ x, ¬ D ∣ x → h x = 0) :
    ∑ x ∈ Icc 1 N, h x = ∑ a ∈ Icc 1 (N / D), h (D * a) := by
  have e1 : ∑ x ∈ Icc 1 N, h x = ∑ x ∈ (Icc 1 N).filter (fun x => D ∣ x), h x := by
    rw [sum_filter]
    refine sum_congr rfl fun x _ => ?_
    split_ifs with hx
    · rfl
    · exact hh x hx
  have e2 : (Icc 1 N).filter (fun x => D ∣ x) = (Icc 1 (N / D)).image (fun a => D * a) := by
    ext x
    simp only [mem_filter, mem_Icc, mem_image]
    constructor
    · rintro ⟨⟨hx1, hxN⟩, ⟨a, rfl⟩⟩
      refine ⟨a, ⟨?_, ?_⟩, rfl⟩
      · rcases Nat.eq_zero_or_pos a with h0 | h0
        · subst h0; simp at hx1
        · exact h0
      · rw [Nat.le_div_iff_mul_le hD]; rw [mul_comm]; exact hxN
    · rintro ⟨a, ⟨ha1, haN⟩, rfl⟩
      refine ⟨⟨?_, ?_⟩, ⟨a, rfl⟩⟩
      · exact Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
      · rw [Nat.le_div_iff_mul_le hD] at haN; rw [mul_comm]; exact haN
  rw [e1, e2, sum_image]
  intro a _ b _ hab
  exact Nat.eq_of_mul_eq_mul_left hD hab

/-- Rows `D a` beyond `N` vanish: `Σ_{a ≤ N} h(D a) = Σ_{a ≤ N/D} h(D a)`. -/
lemma sum_Icc_mul {M : Type*} [AddCommMonoid M] (N D : ℕ) (hD : 0 < D) (h : ℕ → M)
    (hh : ∀ a, N < D * a → h (D * a) = 0) :
    ∑ a ∈ Icc 1 N, h (D * a) = ∑ a ∈ Icc 1 (N / D), h (D * a) := by
  symm
  refine sum_subset (fun a ha => ?_) (fun a haN ha => ?_)
  · obtain ⟨h1, h2⟩ := mem_Icc.1 ha
    exact mem_Icc.2 ⟨h1, h2.trans (Nat.div_le_self _ _)⟩
  · have h1 := (mem_Icc.1 haN).1
    have h2 : N / D < a := by
      by_contra hc; push Not at hc; exact ha (mem_Icc.2 ⟨h1, hc⟩)
    apply hh
    rw [Nat.div_lt_iff_lt_mul hD] at h2
    rw [mul_comm]; exact h2

/-- A sum weighted by `1_□` is a sum over `d` with `d² ≤ N`. -/
lemma sum_sqR_mul (N : ℕ) (f : ℕ → ℝ) :
    ∑ s ∈ Icc 1 N, sqR s * f s = ∑ d ∈ (Icc 1 N).filter (fun d => d * d ≤ N), f (d * d) := by
  have e1 : ∑ s ∈ Icc 1 N, sqR s * f s = ∑ s ∈ (Icc 1 N).filter (fun s => IsSquare s), f s := by
    rw [sum_filter]
    refine sum_congr rfl fun s hs => ?_
    rw [sqR_apply]
    have hs0 : s ≠ 0 := by have := (mem_Icc.1 hs).1; omega
    by_cases hq : IsSquare s
    · rw [if_pos ⟨hs0, hq⟩, if_pos hq, one_mul]
    · rw [if_neg (fun h => hq h.2), if_neg hq, zero_mul]
  have e2 : (Icc 1 N).filter (fun s => IsSquare s) =
      ((Icc 1 N).filter (fun d => d * d ≤ N)).image (fun d => d * d) := by
    ext s
    simp only [mem_filter, mem_Icc, mem_image]
    constructor
    · rintro ⟨⟨hs1, hsN⟩, ⟨r, rfl⟩⟩
      have hr1 : 1 ≤ r := by
        rcases Nat.eq_zero_or_pos r with h0 | h0
        · subst h0; simp at hs1
        · exact h0
      refine ⟨r, ⟨⟨hr1, ?_⟩, hsN⟩, rfl⟩
      exact le_trans (Nat.le_mul_self r) hsN
    · rintro ⟨d, ⟨⟨hd1, _⟩, hdd⟩, rfl⟩
      exact ⟨⟨Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega)), hdd⟩, ⟨d, rfl⟩⟩
  rw [e1, e2, sum_image]
  intro a _ b _ hab
  exact Nat.mul_self_inj.1 hab

/-- The tail of `Σ 1/d²`: `Σ_{D < d ≤ K} 1/d² ≤ 1/D` for `D ≥ 1`. -/
lemma inv_sq_tail (D : ℕ) (hD : 1 ≤ D) (K : ℕ) :
    ∑ d ∈ Ioc D K, (1 : ℝ) / ((d : ℝ) * d) ≤ 1 / D := by
  rcases le_or_gt K D with hKD | hDK
  · rw [Ioc_eq_empty (by omega)]; simp
  have hDp : (0 : ℝ) < D := by exact_mod_cast hD
  suffices h : ∀ K, D ≤ K → ∑ d ∈ Ioc D K, (1 : ℝ) / ((d : ℝ) * d) ≤ 1 / D - 1 / K by
    have := h K hDK.le
    have : (0 : ℝ) ≤ 1 / K := by positivity
    linarith
  intro K hK
  induction K, hK using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [sum_Ioc_succ_top hk]
    have hk0 : (0 : ℝ) < k := by have : (1 : ℝ) ≤ D := by exact_mod_cast hD
                                 have : (D : ℝ) ≤ k := by exact_mod_cast hk
                                 linarith
    have step : (1 : ℝ) / (((k + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ)) ≤
        1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ) := by
      push_cast
      rw [div_sub_div _ _ hk0.ne' (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith

/-- `1 ≤ H(B)` for `B ≥ 1`. -/
lemma one_le_Hs {B : ℕ} (hB : 1 ≤ B) : (1 : ℝ) ≤ Hs B := by
  unfold Hs
  have := single_le_sum (f := fun k : ℕ => (1 : ℝ) / k) (fun k _ => by positivity)
    (mem_Icc.2 ⟨le_rfl, hB⟩)
  simpa using this

/-- **Square-divisor expansion** of a `λ`-weighted sum (`λ = 1_□ ⋆ μ`). -/
lemma liou_expand (E : ℕ → ℂ) (S : Finset ℕ) (N : ℕ) (hS : ∀ m ∈ S, 1 ≤ m ∧ m ≤ N) :
    ∑ m ∈ S, ((weightLiouville m : ℝ) : ℂ) * E m =
      ∑ s ∈ Icc 1 N, ((sqR s : ℝ) : ℂ) *
        ∑ t ∈ (Icc 1 N).filter (fun t => s * t ∈ S), ((weightMob t : ℝ) : ℂ) * E (s * t) := by
  have e : ∀ m, weightLiouville m =
      (sqR * ((ArithmeticFunction.moebius : ArithmeticFunction ℤ) : ArithmeticFunction ℝ)) m := by
    intro m; rw [← liouR_eq_sq_mu, liouR_apply]
  simp_rw [e]
  rw [conv_sum_eq_bilinear _ _ E S N hS, ← bilinear_factor]
  refine sum_congr rfl fun s _ => sum_congr rfl fun t _ => ?_
  rw [ArithmeticFunction.intCoe_apply]; rfl

/-- **Block moments of a row coefficient supported on multiples of `D`.** -/
lemma block_dvd (N D i : ℕ) (hD : 0 < D) (h g : ℕ → ℝ) (hh0 : ∀ x, 0 ≤ h x)
    (hoff : ∀ x, ¬ D ∣ x → h x = 0) (hg : ∀ a, 1 ≤ a → h (D * a) ≤ g a) :
    ∑ x ∈ (Icc 1 N).filter (fun x => Nat.log 2 x = i), h x ≤
      ∑ a ∈ Icc 1 (2 * 2 ^ i / D), g a := by
  have hsub : (Icc 1 N).filter (fun x => Nat.log 2 x = i) ⊆ Icc 1 (2 * 2 ^ i) := by
    intro x hx
    have h1 := (mem_Icc.1 (mem_filter.1 hx).1).1
    have h2 := mem_Ico.1 (ColumnCS.ColSetting.fib_sub N i hx)
    exact mem_Icc.2 ⟨h1, h2.2.le⟩
  calc ∑ x ∈ (Icc 1 N).filter (fun x => Nat.log 2 x = i), h x
      ≤ ∑ x ∈ Icc 1 (2 * 2 ^ i), h x :=
        sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => hh0 x
    _ = ∑ a ∈ Icc 1 (2 * 2 ^ i / D), h (D * a) := sum_Icc_dvd _ D hD h hoff
    _ ≤ _ := sum_le_sum fun a ha => hg a (mem_Icc.1 ha).1

/-- `⌊B/D⌋ ≤ B/D` in `ℝ`. -/
lemma natdiv_le (B D : ℕ) : ((B / D : ℕ) : ℝ) ≤ (B : ℝ) / D := Nat.cast_div_le

end CollLiou

end

end SignedE

#print axioms SignedE.CollLiou.sum_Icc_dvd
#print axioms SignedE.CollLiou.sum_Icc_mul
#print axioms SignedE.CollLiou.sum_sqR_mul
#print axioms SignedE.CollLiou.inv_sq_tail
#print axioms SignedE.CollLiou.liou_expand
#print axioms SignedE.CollLiou.block_dvd
