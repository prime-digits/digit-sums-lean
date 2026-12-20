import Mathlib
import DigitSums.H1.P1B1.TermFullTypeICylBlk

/-!
# prop:term-full Step 2, Type I: the radix split of `f 1_{[L,y)}` (Duet E, thread b1cyl, 20 Dec 2026)

For one pair `(u, q)` (`(u, q) = 1`) write the Type I discrepancy functional as
`Φ(G) = ∑_{x < b^m} κ(x) G(x)`, `κ = 1[u ∣ x, x ≡ a (q)] - φ(q)⁻¹ 1[u ∣ x, (x,q) = 1]`
(`typeI_eq_kap`). Then (`interval_kap_bound`), for every interval `[L, y)`,

  `‖Φ(1_{[L,y)} g)‖ ≤ ∑_{c consistent} ‖Φ(g_c)‖ + 2 (b^{j0}/(uq) + 2 + φ(q)⁻¹ (b^{j0}/u + 2))`,

where `g_c = topCyl C b m j0 c` are the sub-cylinders with the top `m - j0` digits fixed: the aligned
blocks `[c b^{j0}, (c+1) b^{j0}) ⊆ [L, y)` give exactly `Φ(g_c)`, the rest of `[L, y)` lies in the
two endpoint intervals `[L, L + b^{j0})`, `[y - b^{j0}, y)`, counted by `card_le_of_modEq`.
The right side does not depend on `[L, y)`: the `c`-sum runs over all consistent `c`.

No `sorry`, no `axiom`, no `native_decide`.
-/

namespace DigitSums.H1.P1B1.TermFullTypeICyl

open Finset
open scoped BigOperators
open DigitSums.H1.EndBlock

/-- The Type I weight `κ(x) = 1[u ∣ x, x ≡ a (q)] - φ(q)⁻¹ 1[u ∣ x, (x, q) = 1]`. -/
noncomputable def kap (u q aq x : ℕ) : ℂ :=
  (if x % u = 0 % u ∧ x % q = aq % q then 1 else 0) -
    ((q.totient : ℂ))⁻¹ * (if x % u = 0 % u ∧ Nat.Coprime x q then 1 else 0)

lemma typeI_eq_kap (N u q aq : ℕ) (G : ℕ → ℂ) :
    ∑ x ∈ (range N).filter (fun x => x % u = 0 % u ∧ x % q = aq % q), G x -
        ((q.totient : ℂ))⁻¹ * ∑ x ∈ (range N).filter (fun x => x % u = 0 % u ∧ Nat.Coprime x q), G x =
      ∑ x ∈ range N, kap u q aq x * G x := by
  rw [sum_filter, sum_filter, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  unfold kap; split_ifs <;> ring

lemma norm_kap_le (u q aq x : ℕ) :
    ‖kap u q aq x‖ ≤ (if x % u = 0 % u ∧ x % q = aq % q then 1 else 0) +
      ((q.totient : ℝ))⁻¹ * (if x % u = 0 % u ∧ Nat.Coprime x q then 1 else 0) := by
  unfold kap
  refine (norm_sub_le _ _).trans (le_of_eq ?_)
  rw [norm_mul, norm_inv]
  split_ifs <;> simp

/-- Counting one congruence class pair in an interval of length `P`. -/
lemma count_interval {N s P u q aq : ℕ} (hu : 1 ≤ u) (hq : 1 ≤ q) (huq : Nat.Coprime u q) :
    (((range N).filter (fun x => x ∈ Ico s (s + P) ∧ (x % u = 0 % u ∧ x % q = aq % q))).card : ℝ)
        ≤ (P : ℝ) / ((u : ℝ) * q) + 2 ∧
      (((range N).filter (fun x => x ∈ Ico s (s + P) ∧ (x % u = 0 % u ∧ Nat.Coprime x q))).card : ℝ)
        ≤ (P : ℝ) / u + 2 := by
  constructor
  · have h := card_le_of_modEq (S := (range N).filter
        (fun x => x ∈ Ico s (s + P) ∧ (x % u = 0 % u ∧ x % q = aq % q))) (s := s) (L := P)
        (M := u * q) (Nat.mul_pos hu hq) (fun x hx => (mem_filter.1 hx).2.1) ?_
    · simpa [Nat.cast_mul] using h
    · intro x hx y hy
      have hx' := (mem_filter.1 hx).2.2
      have hy' := (mem_filter.1 hy).2.2
      have h1 : x ≡ y [MOD u] := hx'.1.trans hy'.1.symm
      have h2 : x ≡ y [MOD q] := hx'.2.trans hy'.2.symm
      exact (Nat.modEq_and_modEq_iff_modEq_mul huq).1 ⟨h1, h2⟩
  · exact card_le_of_modEq (M := u) hu (fun x hx => (mem_filter.1 hx).2.1)
      (fun x hx y hy => ((mem_filter.1 hx).2.2.1).trans ((mem_filter.1 hy).2.2.1).symm)

/-- The weighted count over one interval. -/
lemma sum_interval_le {N s P u q aq : ℕ} (hu : 1 ≤ u) (hq : 1 ≤ q) (huq : Nat.Coprime u q) :
    ∑ x ∈ range N, (if x ∈ Ico s (s + P) then
        ((if x % u = 0 % u ∧ x % q = aq % q then 1 else 0) +
          ((q.totient : ℝ))⁻¹ * (if x % u = 0 % u ∧ Nat.Coprime x q then 1 else 0)) else 0) ≤
      (P : ℝ) / ((u : ℝ) * q) + 2 + ((q.totient : ℝ))⁻¹ * ((P : ℝ) / u + 2) := by
  have hsplit : ∀ x ∈ range N, (if x ∈ Ico s (s + P) then
        ((if x % u = 0 % u ∧ x % q = aq % q then (1 : ℝ) else 0) +
          ((q.totient : ℝ))⁻¹ * (if x % u = 0 % u ∧ Nat.Coprime x q then 1 else 0)) else 0) =
      (if x ∈ Ico s (s + P) ∧ (x % u = 0 % u ∧ x % q = aq % q) then 1 else 0) +
        ((q.totient : ℝ))⁻¹ *
          (if x ∈ Ico s (s + P) ∧ (x % u = 0 % u ∧ Nat.Coprime x q) then 1 else 0) := by
    intro x _; split_ifs <;> simp_all
  rw [sum_congr rfl hsplit, sum_add_distrib, ← mul_sum, sum_boole, sum_boole]
  obtain ⟨h1, h2⟩ := count_interval (N := N) (s := s) (P := P) (aq := aq) hu hq huq
  have hφ : 0 ≤ ((q.totient : ℝ))⁻¹ := by positivity
  gcongr

/-- **The radix split of one interval.** -/
theorem interval_kap_bound (C : TwCyl) {b m j0 : ℕ} (hb : 1 ≤ b) (hj : j0 ≤ m) {u q aq : ℕ}
    (hu : 1 ≤ u) (hq : 1 ≤ q) (huq : Nat.Coprime u q) (L y : ℕ) :
    ‖∑ x ∈ range (b ^ m), (if x ∈ Ico L y then kap u q aq x * C.g b x else 0)‖ ≤
      ∑ c ∈ (range (b ^ (m - j0))).filter (Cons C b j0),
          ‖∑ x ∈ range (b ^ m), kap u q aq x * (topCyl C b m j0 c).g b x‖ +
        2 * ((b ^ j0 : ℕ) / ((u : ℝ) * q) + 2 + ((q.totient : ℝ))⁻¹ * ((b ^ j0 : ℕ) / (u : ℝ) + 2)) := by
  set P := b ^ j0 with hP
  have hPpos : 0 < P := pow_pos (by omega) _
  set F : ℕ → ℂ := fun x => if x ∈ Ico L y then kap u q aq x * C.g b x else 0 with hF
  set Full := (range (b ^ (m - j0))).filter (fun c => L ≤ c * P ∧ (c + 1) * P ≤ y) with hFull
  -- split each term according to whether its block is full
  have hpt : ∀ x ∈ range (b ^ m), F x =
      ∑ c ∈ Full, F x * (if x / P = c then 1 else 0) +
        F x * (if x / P ∈ Full then 0 else 1) := by
    intro x _
    rw [← mul_sum, sum_ite_eq]
    split_ifs <;> ring
  rw [sum_congr rfl hpt, sum_add_distrib, sum_comm]
  -- the full blocks
  have hfull : ∀ c ∈ Full, ∑ x ∈ range (b ^ m), F x * (if x / P = c then 1 else 0) =
      if Cons C b j0 c then ∑ x ∈ range (b ^ m), kap u q aq x * (topCyl C b m j0 c).g b x else 0 := by
    intro c hc
    obtain ⟨hcr, hcL, hcy⟩ := by simpa [hFull] using hc
    have hterm : ∀ x ∈ range (b ^ m), F x * (if x / P = c then 1 else 0) =
        kap u q aq x * (if Cons C b j0 c then (topCyl C b m j0 c).g b x else 0) := by
      intro x hx
      rw [← g_mul_top C hb hj (mem_range.1 hx) hcr, ← hP]
      by_cases hxc : x / P = c
      · have h1 : c * P ≤ x := by rw [← hxc]; exact Nat.div_mul_le_self x P
        have h2 : x < (c + 1) * P := by
          rw [← hxc]
          have := Nat.div_add_mod x P
          have := Nat.mod_lt x hPpos
          nlinarith
        have hxI : x ∈ Ico L y := mem_Ico.2 ⟨by omega, by omega⟩
        simp only [hF, if_pos hxI, if_pos hxc, mul_one]
      · simp only [hF, if_neg hxc, mul_zero]
    rw [sum_congr rfl hterm]
    split_ifs <;> simp
  rw [sum_congr rfl hfull]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · -- full blocks: drop the condition `full`
    refine (norm_sum_le _ _).trans ?_
    calc ∑ c ∈ Full, ‖if Cons C b j0 c then
            ∑ x ∈ range (b ^ m), kap u q aq x * (topCyl C b m j0 c).g b x else 0‖
        ≤ ∑ c ∈ range (b ^ (m - j0)), ‖if Cons C b j0 c then
            ∑ x ∈ range (b ^ m), kap u q aq x * (topCyl C b m j0 c).g b x else 0‖ :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => norm_nonneg _
      _ = _ := by
          rw [sum_filter]
          refine sum_congr rfl fun c _ => ?_
          split_ifs <;> simp
  · -- the rest lies in the two endpoint intervals
    have hrest : ∀ x ∈ range (b ^ m), ‖F x * (if x / P ∈ Full then 0 else 1)‖ ≤
        (if x ∈ Ico L (L + P) then
          ((if x % u = 0 % u ∧ x % q = aq % q then 1 else 0) +
            ((q.totient : ℝ))⁻¹ * (if x % u = 0 % u ∧ Nat.Coprime x q then 1 else 0)) else 0) +
        (if x ∈ Ico (y - P) (y - P + P) then
          ((if x % u = 0 % u ∧ x % q = aq % q then 1 else 0) +
            ((q.totient : ℝ))⁻¹ * (if x % u = 0 % u ∧ Nat.Coprime x q then 1 else 0)) else 0) := by
      intro x hx
      have hK := norm_kap_le u q aq x
      have hK0 : 0 ≤ (if x % u = 0 % u ∧ x % q = aq % q then (1 : ℝ) else 0) +
          ((q.totient : ℝ))⁻¹ * (if x % u = 0 % u ∧ Nat.Coprime x q then 1 else 0) := by
        positivity
      have hnn1 : 0 ≤ (if x ∈ Ico L (L + P) then
          ((if x % u = 0 % u ∧ x % q = aq % q then (1 : ℝ) else 0) +
            ((q.totient : ℝ))⁻¹ * (if x % u = 0 % u ∧ Nat.Coprime x q then 1 else 0)) else 0) := by
        split_ifs <;> first | exact le_refl _ | positivity
      have hnn2 : 0 ≤ (if x ∈ Ico (y - P) (y - P + P) then
          ((if x % u = 0 % u ∧ x % q = aq % q then (1 : ℝ) else 0) +
            ((q.totient : ℝ))⁻¹ * (if x % u = 0 % u ∧ Nat.Coprime x q then 1 else 0)) else 0) := by
        split_ifs <;> first | exact le_refl _ | positivity
      by_cases hxI : x ∈ Ico L y
      swap
      · simp only [hF, if_neg hxI, zero_mul, norm_zero]; linarith
      by_cases hfx : x / P ∈ Full
      · simp only [if_pos hfx, mul_zero, norm_zero]; linarith
      have hFx : ‖F x * (if x / P ∈ Full then 0 else 1)‖ ≤
          (if x % u = 0 % u ∧ x % q = aq % q then 1 else 0) +
            ((q.totient : ℝ))⁻¹ * (if x % u = 0 % u ∧ Nat.Coprime x q then 1 else 0) := by
        simp only [hF, if_pos hxI, if_neg hfx, mul_one, norm_mul]
        calc ‖kap u q aq x‖ * ‖C.g b x‖ ≤ ‖kap u q aq x‖ * 1 :=
              mul_le_mul_of_nonneg_left (norm_g_le C b x) (norm_nonneg _)
          _ ≤ _ := by rw [mul_one]; exact hK
      -- which endpoint interval
      have h1 : x / P * P ≤ x := Nat.div_mul_le_self x P
      have h2 : x < (x / P + 1) * P := by
        have := Nat.div_add_mod x P
        have := Nat.mod_lt x hPpos
        nlinarith
      set c := x / P
      have hcr : c ∈ range (b ^ (m - j0)) := by
        rw [mem_range, Nat.div_lt_iff_lt_mul hPpos, hP, ← pow_add, Nat.sub_add_cancel hj]
        exact mem_range.1 hx
      have hnot : ¬ (L ≤ c * P ∧ (c + 1) * P ≤ y) := by
        intro h; exact hfx (by simp [hFull, hcr, h])
      have hxI' := mem_Ico.1 hxI
      rcases not_and_or.1 hnot with h | h
      · have hin : x ∈ Ico L (L + P) := mem_Ico.2 ⟨hxI'.1, by nlinarith⟩
        rw [if_pos hin]; linarith
      · have hy : y < c * P + P := by
          push Not at h; linarith [h, show (c + 1) * P = c * P + P by ring]
        have hin : x ∈ Ico (y - P) (y - P + P) := mem_Ico.2 ⟨by omega, by omega⟩
        rw [if_pos hin]; linarith
    refine (norm_sum_le _ _).trans ((sum_le_sum hrest).trans ?_)
    rw [sum_add_distrib]
    have e1 := sum_interval_le (N := b ^ m) (s := L) (P := P) (aq := aq) hu hq huq
    have e2 := sum_interval_le (N := b ^ m) (s := y - P) (P := P) (aq := aq) hu hq huq
    linarith

end DigitSums.H1.P1B1.TermFullTypeICyl

#print axioms DigitSums.H1.P1B1.TermFullTypeICyl.interval_kap_bound
