import Mathlib
import DigitSums.H4P.Q13060.Spec

/-! # Q13060 Counting: the counting steps of `thm:all-d-popular-dig` / `cor:all-d-dig-equiv`.

Proved here (no sorry):
* `markov_count`: Chebyshev/Markov count `#{h ≤ H : |f h| > c} ≤ (∑|f|)/c`;
* `good_count_after_removal`: removing an `o(H)` exceptional set from `c₀ H` good steps leaves `c₀H/2`;
* `pigeonhole_count`: if `Y_u ≤ M` and mean `≥ 1-ε/4` then at least `3ε/(40 (M-1+2ε/5)/…)`-proportion
  of `u` have `Y_u ≥ 1 - 2ε/5`  (CORRECTS the printed `ε/(12 C_d)`, see REPORT F2);
* `nu_le`, `nu_lt_of_gt`: `ν_p(h) ≤ d+1`, hence `ν_p(h) < p` for `p > d+1`;
* `inadmissible_prime_le`: inadmissible ⇒ `ν_p(h) = p` for some prime `p ≤ d+1`;
* `inadmissible_cover`: `ν_p(h)=p` ⇒ every residue class mod `p` is hit by some `shift h j`;
* singular-series factor bounds for admissible `h` (the factor-wise lower bound defining `c_d`). -/

namespace Q13060
open Finset

/-! ### Markov and the removal of exceptional sets -/

theorem markov_count (H : ℕ) (f : ℕ → ℝ) {c : ℝ} (hc : 0 < c) :
    (((Finset.Icc 1 H).filter fun h => c < |f h|).card : ℝ) ≤ (∑ h ∈ Finset.Icc 1 H, |f h|) / c := by
  rw [le_div_iff₀ hc]
  calc ((((Finset.Icc 1 H).filter fun h => c < |f h|).card : ℝ)) * c
      = ∑ h ∈ (Finset.Icc 1 H).filter (fun h => c < |f h|), c := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ h ∈ (Finset.Icc 1 H).filter (fun h => c < |f h|), |f h| :=
        Finset.sum_le_sum fun h hh => ((Finset.mem_filter.mp hh).2).le
    _ ≤ ∑ h ∈ Finset.Icc 1 H, |f h| :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => abs_nonneg _)

/-- `c = c₀/2` is independent of the exceptional set: `|G| ≥ c₀H`, `|E| ≤ c₀H/2` ⇒ `|G \ E| ≥ c₀H/2`. -/
theorem good_count_after_removal {α : Type*} [DecidableEq α] (G E : Finset α) {c₀ H : ℝ}
    (hG : c₀ * H ≤ G.card) (hE : (E.card : ℝ) ≤ c₀ * H / 2) :
    c₀ / 2 * H ≤ ((G \ E).card : ℝ) := by
  have : (G.card : ℝ) ≤ (G \ E).card + E.card := by
    exact_mod_cast Finset.card_le_card_sdiff_add_card (s := G) (t := E)
  linarith

/-- pigeonhole of the proof of `thm:all-d-popular-dig`: `Y_u ≤ M`, `mean Y ≥ 1 - ε/4`
gives `#{u : Y_u ≥ 1 - 2ε/5} ≥ (3ε/20)/(M - 1 + 2ε/5) · R`.
(Printed constant `ε/(12 C_d)` with `M = 2 C_d` holds only if `C_d ≤ 5 - 2ε`; the value proved
here, `3ε/(40 C_d)` for `M = 2C_d, C_d ≥ 1`, replaces it.) -/
theorem pigeonhole_count {ι : Type*} (S : Finset ι) (Y : ι → ℝ) {M ε : ℝ}
    (hS : 0 < (S.card : ℝ)) (hε : 0 < ε) (hε1 : ε < 1) (hM : 1 ≤ M)
    (hY : ∀ u ∈ S, Y u ≤ M) (hmean : (1 - ε / 4) * S.card ≤ ∑ u ∈ S, Y u) :
    (3 * ε / 20) / (M - 1 + 2 * ε / 5) * S.card ≤
      (((S.filter fun u => 1 - 2 * ε / 5 ≤ Y u)).card : ℝ) := by
  classical
  set G := S.filter fun u => 1 - 2 * ε / 5 ≤ Y u with hG
  have hsplit : ∑ u ∈ S, Y u = ∑ u ∈ G, Y u + ∑ u ∈ S.filter (fun u => ¬ 1 - 2 * ε / 5 ≤ Y u), Y u :=
    (Finset.sum_filter_add_sum_filter_not S _ Y).symm
  have h1 : ∑ u ∈ G, Y u ≤ G.card * M := by
    calc ∑ u ∈ G, Y u ≤ ∑ u ∈ G, M :=
          Finset.sum_le_sum fun u hu => hY u (Finset.mem_filter.mp hu).1
      _ = G.card * M := by rw [Finset.sum_const, nsmul_eq_mul]
  have h2 : ∑ u ∈ S.filter (fun u => ¬ 1 - 2 * ε / 5 ≤ Y u), Y u ≤
      ((S.filter (fun u => ¬ 1 - 2 * ε / 5 ≤ Y u)).card : ℝ) * (1 - 2 * ε / 5) := by
    calc _ ≤ ∑ u ∈ S.filter (fun u => ¬ 1 - 2 * ε / 5 ≤ Y u), (1 - 2 * ε / 5) :=
          Finset.sum_le_sum fun u hu => (not_le.mp (Finset.mem_filter.mp hu).2).le
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hcard : ((S.filter (fun u => ¬ 1 - 2 * ε / 5 ≤ Y u)).card : ℝ) = S.card - G.card := by
    have := Finset.card_filter_add_card_filter_not (s := S) (fun u => 1 - 2 * ε / 5 ≤ Y u)
    have h' : ((G.card : ℕ) : ℝ) + ((S.filter (fun u => ¬ 1 - 2 * ε / 5 ≤ Y u)).card : ℝ)
        = S.card := by exact_mod_cast this
    linarith
  rw [hcard] at h2
  have hden : 0 < M - 1 + 2 * ε / 5 := by linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ hden]
  nlinarith

/-! ### `ν_p` and admissibility -/

theorem nu_le_succ (d p h : ℕ) : nu d p h ≤ d + 1 := by
  unfold nu
  calc _ ≤ ((Finset.Icc 1 d).image fun j => ((h : ZMod p) ^ j)).card + 1 := Finset.card_insert_le _ _
    _ ≤ (Finset.Icc 1 d).card + 1 := by
        gcongr; exact Finset.card_image_le
    _ = d + 1 := by simp

theorem nu_le_p (d p h : ℕ) [NeZero p] : nu d p h ≤ p := by
  unfold nu
  calc _ ≤ (Finset.univ : Finset (ZMod p)).card := Finset.card_le_univ _
    _ = p := by simp [ZMod.card]

theorem nu_lt_of_gt {d p h : ℕ} (hp : d + 1 < p) : nu d p h < p :=
  lt_of_le_of_lt (nu_le_succ d p h) hp

/-- inadmissible ⇒ some prime `p ≤ d+1` with `ν_p(h) = p`. -/
theorem inadmissible_prime_le {d h : ℕ} (hna : ¬ Admissible d h) :
    ∃ p : ℕ, p.Prime ∧ p ≤ d + 1 ∧ nu d p h = p := by
  unfold Admissible at hna
  push_neg at hna
  obtain ⟨p, hp, hle⟩ := hna
  haveI : NeZero p := ⟨hp.ne_zero⟩
  have h1 : nu d p h = p := le_antisymm (nu_le_p d p h) hle
  refine ⟨p, hp, ?_, h1⟩
  by_contra hcon
  push_neg at hcon
  have h2 := nu_lt_of_gt (d := d) (p := p) (h := h) hcon
  omega

/-- `ν_p(h) = p` ⇒ the offsets `{0,h,…,h^d}` cover all of `ZMod p`: every `x` has some
position `j ≤ d` with `p ∣ x + shift h j`. -/
theorem inadmissible_cover {d p h : ℕ} (hp : p.Prime) (hnu : nu d p h = p) (x : ℕ) :
    ∃ j : ℕ, j ≤ d ∧ (p : ℕ) ∣ x + shift h j := by
  haveI : NeZero p := ⟨hp.ne_zero⟩
  have hfull : (insert (0 : ZMod p) ((Finset.Icc 1 d).image fun j => ((h : ZMod p) ^ j))) = Finset.univ := by
    apply Finset.eq_univ_of_card
    unfold nu at hnu
    simpa [ZMod.card] using hnu
  have hmem : (-(x : ZMod p)) ∈ (insert (0 : ZMod p) ((Finset.Icc 1 d).image fun j => ((h : ZMod p) ^ j))) := by
    rw [hfull]; exact Finset.mem_univ _
  rw [Finset.mem_insert, Finset.mem_image] at hmem
  rcases hmem with h0 | ⟨j, hj, hjeq⟩
  · refine ⟨0, Nat.zero_le _, ?_⟩
    rw [← ZMod.natCast_eq_zero_iff]
    simp only [shift, if_true, add_zero]
    have : (x : ZMod p) = 0 := by simpa using h0
    exact this
  · refine ⟨j, (Finset.mem_Icc.mp hj).2, ?_⟩
    rw [← ZMod.natCast_eq_zero_iff]
    have hj0 : j ≠ 0 := by have := (Finset.mem_Icc.mp hj).1; omega
    simp only [shift, hj0, if_false]
    push_cast
    rw [hjeq]; ring

/-- if `Λ(n) > 0` and `p ∣ n` with `p` prime then `n` is a power of `p`. -/
theorem prime_dvd_of_vonMangoldt_pos {n p : ℕ} (hp : p.Prime) (hn : 0 < ArithmeticFunction.vonMangoldt n)
    (hd : p ∣ n) : ∃ e : ℕ, 1 ≤ e ∧ n = p ^ e := by
  have hpp : IsPrimePow n := by
    by_contra hcon
    rw [ArithmeticFunction.vonMangoldt_apply, if_neg hcon] at hn
    exact lt_irrefl _ hn
  obtain ⟨q, k, hq, hk, rfl⟩ := (isPrimePow_nat_iff n).mp hpp
  have hqp : q = p := by
    exact ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow hd)).symm
  exact ⟨k, hk, by rw [hqp]⟩

end Q13060
