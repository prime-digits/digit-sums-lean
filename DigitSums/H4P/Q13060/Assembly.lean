import Mathlib
import DigitSums.H4P.Q13060.Spec
import DigitSums.H4P.Q13060.Counting
import DigitSums.H4P.Q13060.SingSeries

/-! # Q13060 Assembly: logical assembly of `cor:all-d-dig-equiv`.

Proved here (no sorry):
* `not_admissible_one`, `sfrak_eq_zero_of_not_admissible`;
* `inadmissible_forces_p_power`: the structural half of the inadmissible-step argument (`(2)⟹(3)`);
* `excess_of_L2`: `(2) ⟹ (3)` from `c_d`, Markov and the inadmissible-count hypothesis;
* `L2_of_joint`: `(1) ⟹ (2)` (take all `m_j = 1`);
* `all_d_dig_equiv_of_arrows`: the TFAE from the three paper-internal arrows. -/

namespace Q13060
open Finset Filter

theorem Lnorm_one (H : ℕ) (f : ℕ → ℝ) :
    Lnorm 1 H f = (∑ h ∈ Finset.Icc 1 H, |f h|) / H := by
  simp [Lnorm]

theorem Lnorm_nonneg (s : ℝ) (H : ℕ) (f : ℕ → ℝ) : 0 ≤ Lnorm s H f := by
  unfold Lnorm
  apply Real.rpow_nonneg
  apply div_nonneg _ (Nat.cast_nonneg _)
  exact Finset.sum_nonneg fun h _ => Real.rpow_nonneg (abs_nonneg _) _

theorem not_admissible_one {d : ℕ} (hd : 1 ≤ d) : ¬ Admissible d 1 := by
  intro h
  have h2 := h 2 Nat.prime_two
  have : nu d 2 1 = 2 := by
    unfold nu
    have : ((Finset.Icc 1 d).image fun j => ((1 : ℕ) : ZMod 2) ^ j) = {1} := by
      ext z
      simp only [Finset.mem_image, Finset.mem_Icc, Finset.mem_singleton]
      constructor
      · rintro ⟨j, _, rfl⟩; simp
      · rintro rfl; exact ⟨1, ⟨le_refl _, hd⟩, by simp⟩
    rw [this]
    decide
  omega

theorem sfrak_eq_zero_of_not_admissible {d h : ℕ} (hna : ¬ Admissible d h) : Sfrak d h = 0 := by
  obtain ⟨p, hp, _, hnu⟩ := inadmissible_prime_le hna
  have hz : (1 - (nu d p h : ℝ) / p) / (1 - 1 / (p : ℝ)) ^ (d + 1) = 0 := by
    rw [hnu]
    have : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
    simp [this]
  unfold Sfrak
  refine HasProd.tprod_eq ?_
  refine tendsto_const_nhds.congr' ?_
  rw [Filter.EventuallyEq, SummationFilter.unconditional_filter, Filter.eventually_atTop]
  refine ⟨{⟨p, hp⟩}, fun s hs => ?_⟩
  exact (Finset.prod_eq_zero (hs (Finset.mem_singleton_self _)) hz).symm

/-- structural half of the inadmissible-step argument: if `h` is inadmissible and all `d+1`
entries at `x` carry positive weight `Λ`, then some entry is a prime power of a prime `p ≤ d+1`. -/
theorem inadmissible_forces_p_power {d h : ℕ} (hna : ¬ Admissible d h) (x : ℕ)
    (hpos : ∀ j : ℕ, j ≤ d → 0 < ArithmeticFunction.vonMangoldt (x + shift h j)) :
    ∃ p : ℕ, p.Prime ∧ p ≤ d + 1 ∧ ∃ j : ℕ, j ≤ d ∧ ∃ e : ℕ, 1 ≤ e ∧ x + shift h j = p ^ e := by
  obtain ⟨p, hp, hle, hnu⟩ := inadmissible_prime_le hna
  obtain ⟨j, hj, hdvd⟩ := inadmissible_cover hp hnu x
  obtain ⟨e, he, heq⟩ := prime_dvd_of_vonMangoldt_pos hp (hpos j hj) hdvd
  exact ⟨p, hp, hle, j, hj, e, he, heq⟩

open Classical in
/-- **REPAIRED HYPOTHESIS** (see REPORT F1): the number of inadmissible `h ≤ H_X` with
`Z_d(X,h) > 0` is `o(H_X)`.  The printed proof ("Brun–Titchmarsh") covers only the case where the
`p`-power entry is at position `0` or `1` (then the other of `x, x+h` is a prime power in a
short interval); positions `j ≥ 2` need an upper-bound sieve for prime values of `y - h^j`.
Taken as a named hypothesis, NOT an axiom. -/
def InadmissibleCountSmall (d : ℕ) : Prop :=
  Tendsto (fun X : ℝ =>
    (((Finset.Icc 1 (HX d X)).filter fun h => ¬ Admissible d h ∧ 0 < Zd d X h).card : ℝ)
      / (HX d X)) atTop (nhds 0)

open Classical in
/-- `(2) ⟹ (3)`. -/
theorem excess_of_L2 {d : ℕ} (hd : 1 ≤ d) (hinad : InadmissibleCountSmall d)
    (h2 : L2Statement d) : ExcessStatement d := by
  intro ε hε
  have hc : 0 < ε * cd d := mul_pos hε (cd_pos d)
  have hL1 := h2 1 le_rfl
  have hu : Tendsto (fun X : ℝ =>
      Lnorm 1 (HX d X) (fun h => Zd d X h - Sfrak d h) / (ε * cd d) +
        (((Finset.Icc 1 (HX d X)).filter fun h => ¬ Admissible d h ∧ 0 < Zd d X h).card : ℝ)
          / (HX d X)) atTop (nhds 0) := by
    simpa using (hL1.div_const (ε * cd d)).add hinad
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    (fun X => by positivity) (fun X => ?_)
  set H := HX d X with hH
  set A := (Finset.Icc 1 H).filter fun h => (1 + ε) * Sfrak d h < Zd d X h with hA
  set A1 := (Finset.Icc 1 H).filter fun h => ε * cd d < |Zd d X h - Sfrak d h| with hA1
  set A2 := (Finset.Icc 1 H).filter fun h => ¬ Admissible d h ∧ 0 < Zd d X h with hA2
  have hsub : A ⊆ A1 ∪ A2 := by
    intro h hh
    rw [hA, Finset.mem_filter] at hh
    rw [Finset.mem_union]
    by_cases hadm : Admissible d h
    · left
      rw [hA1, Finset.mem_filter]
      refine ⟨hh.1, ?_⟩
      have h2le : 2 ≤ h := by
        by_contra hlt
        have hh1 : 1 ≤ h := (Finset.mem_Icc.mp hh.1).1
        have : h = 1 := by omega
        subst this
        exact not_admissible_one hd hadm
      have hS := sfrak_ge_cd h2le hadm
      have := hh.2
      rw [lt_abs]; left; nlinarith [cd_pos d]
    · right
      rw [hA2, Finset.mem_filter]
      refine ⟨hh.1, hadm, ?_⟩
      have := hh.2
      rw [sfrak_eq_zero_of_not_admissible hadm] at this
      simpa using this
  have hcard : (A.card : ℝ) ≤ A1.card + A2.card := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hmk := markov_count H (fun h => Zd d X h - Sfrak d h) hc
  rw [← hA1] at hmk
  rcases Nat.eq_zero_or_pos H with h0 | hpos
  · have hAe : A = ∅ := by
      rw [hA, h0]; simp
    rw [hAe]
    simp only [Finset.card_empty, Nat.cast_zero, zero_div]
    exact add_nonneg (div_nonneg (Lnorm_nonneg _ _ _) hc.le) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  · have hHR : (0 : ℝ) < H := by exact_mod_cast hpos
    rw [Lnorm_one]
    calc (A.card : ℝ) / H ≤ ((∑ h ∈ Finset.Icc 1 H, |Zd d X h - Sfrak d h|) / (ε * cd d) + A2.card) / H :=
          div_le_div_of_nonneg_right (by linarith) hHR.le
      _ = _ := by field_simp


/-- products over `Fin (d+1)` versus the paper's `g 0 * ∏_{j=1}^d g j`. -/
theorem prod_fin_eq (d : ℕ) (g : ℕ → ℝ) :
    ∏ j : Fin (d + 1), g j.val = g 0 * ∏ j ∈ Finset.Icc 1 d, g j := by
  induction d with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih, Finset.prod_Icc_succ_top (by omega)]
    ring

/-- trivial digit data: base `2`, modulus `1`, polynomial `X`. -/
noncomputable def trivialData (d : ℕ) : DigitData d where
  b := fun _ => 2
  m := fun _ => 1
  P := fun _ => Polynomial.X
  hb := fun _ => le_refl _
  hm := fun _ => ⟨le_refl _, by simp⟩
  hP := fun _ => ⟨by simp, by simp⟩

theorem zdigOn_trivial (d : ℕ) (X : ℝ) (h : ℕ) (a : ∀ j, ZMod ((trivialData d).m j)) :
    ZdigOn (trivialData d) a (Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊) X h = Zd d X h := by
  classical
  unfold ZdigOn Zd Td
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  have hok : DigitOK (trivialData d) a x h := by
    intro j
    exact Subsingleton.elim (α := ZMod 1) _ _
  rw [if_pos hok]
  have := prod_fin_eq d (fun j => ArithmeticFunction.vonMangoldt (x + shift h j))
  simp only [entry]
  rw [this]
  simp only [shift, if_true, add_zero]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  have : j ≠ 0 := by have := (Finset.mem_Icc.mp hj).1; omega
  simp [this]

theorem digWeight_trivial (d : ℕ) : digWeight (trivialData d) = 1 := by
  simp [digWeight, trivialData]

/-- `(1) ⟹ (2)`: take all `m_j = 1`. -/
theorem L2_of_joint {d : ℕ} (h1 : JointHeadlineAt d) : L2Statement d := by
  intro s hs
  have := h1 s hs (trivialData d) (fun _ => 0)
  simpa [zdigOn_trivial, digWeight_trivial] using this

/-- The three paper-internal arrows of `cor:all-d-dig-equiv`, as named hypotheses: they rest on
the character expansion + `thm:joint` ((2)⟹(1)), on `lem:cfh-stable` with the [TZ18] transfer
((3)⟹(4)), and on `lem:six-slot` with [TZ18, Thm 2.5] ((4)⟹(2)).  NOT formalised. -/
structure PaperArrows (d : ℕ) : Prop where
  arrow21 : L2Statement d → JointHeadlineAt d
  arrow34 : ExcessStatement d → PairStatement d
  arrow42 : PairStatement d → L2Statement d

/-- **assembly of `cor:all-d-dig-equiv`** modulo the three arrows and the repaired inadmissible
count. -/
theorem all_d_dig_equiv_of_arrows {d : ℕ} (hd : 1 ≤ d) (hinad : InadmissibleCountSmall d)
    (A : PaperArrows d) :
    List.TFAE [JointHeadlineAt d, L2Statement d, ExcessStatement d, PairStatement d] := by
  tfae_have 1 → 2 := L2_of_joint
  tfae_have 2 → 1 := A.arrow21
  tfae_have 2 → 3 := excess_of_L2 hd hinad
  tfae_have 3 → 4 := A.arrow34
  tfae_have 4 → 2 := A.arrow42
  tfae_finish

end Q13060
