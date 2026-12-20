import Mathlib
import DigitSums.H1.EndBlockLargeSieve
import DigitSums.H1.App1219.TermFullRepaired

/-!
# prop:term-full Step 2 and eq:eb-digital-base: digital savings over reduced denominators
(Duet E, thread p1b1, 20 Dec 2026)

Paper 1 (v4.2 text, l. 1442 and l. 1718): with `U0 = b^{η √n}`, Lemma `lem:base-digits`(iii) bounds
the denominators `u ≤ U0` and Lemma `lem:base-digits`(ii) bounds each dyadic range `U ∈ (U0, Umax]`.

* `lem_baseDigits_iii_of_cyl`: the Q11751 node `Lem_BaseDigits_iii_Repaired` holds for the
  normalized transform `V_g` of every twisted cylinder, with `ν` the size of any family of
  disjoint `l`-blocks inside single segments (from Duet A's `base_digits_iii'`).
* `base_digits_decay_sum_bound_cyl`: hence Q11751's `base_digits_decay_sum_bound_repaired`
  holds on cylinders with no hypothesis.
* `digital_savings_split`: the full split of the weighted sum
  `∑_{u ∈ U} wt(u) ∑*_{a mod u} |V_g(a/u)|` into the part `u ≤ U0` (bounded by `(1-c_b)^ν`)
  and `K` dyadic ranges `[U0 2^k, U0 2^{k+1})` (each bounded by the window bound of (ii)).
  The hypotheses are only the cylinder's geometry (block family, one window per dyadic range)
  and bounds on the weight.

No `sorry`, no `axiom`, no `native_decide`.
-/

namespace DigitSums.H1.P1B1.TermFullDigital

open scoped BigOperators
open Real Finset
open DigitSums.H1.EndBlock

/-! ## Part (iii) for actual cylinders -/

/-- `Lem_BaseDigits_iii_Repaired` for `V_g` of a twisted cylinder `C`: `ν = |S|` for a family `S`
of pairwise disjoint `l`-blocks inside single segments. -/
theorem lem_baseDigits_iii_of_cyl (C : TwCyl) {b m : ℕ} (hb : 2 ≤ b) (hZ : C.Z ⊆ range m)
    (hd : C.Disj) {l : ℕ} (S : Finset ℕ) (hS : ∀ i ∈ S, C.InsideSeg m i l)
    (hSd : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → i + l ≤ j ∨ j + l ≤ i) :
    Q11751.TermFullRepaired.Lem_BaseDigits_iii_Repaired b C.r0 l S.card
      (fun a u => C.V b m ((a : ℝ) / (u : ℝ))) := by
  intro u a hu hub hur hau hl
  have ha : Int.gcd (a : ℤ) u = 1 := by
    rw [Int.gcd_natCast_natCast]; exact hau
  have h := C.base_digits_iii' hb hZ hd hu hub hur ha hl S hS hSd
  have hcast : (((a : ℤ) : ℝ)) = (a : ℝ) := Int.cast_natCast a
  rw [hcast] at h
  simpa [cb] using h

/-- Q11751's digital decay sum bound on cylinders, with no hypothesis left. -/
theorem base_digits_decay_sum_bound_cyl (C : TwCyl) {b m : ℕ} (hb : 2 ≤ b)
    (hZ : C.Z ⊆ range m) (hd : C.Disj) {l : ℕ} (S : Finset ℕ)
    (hS : ∀ i ∈ S, C.InsideSeg m i l)
    (hSd : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → i + l ≤ j ∨ j + l ≤ i) {Uset : Finset ℕ}
    (hU : ∀ u ∈ Uset, 1 < u ∧ Nat.Coprime u b ∧ ¬ (u ∣ C.r0) ∧
      Real.logb b ((u : ℝ) * (C.r0 : ℝ)) + 2 ≤ (l : ℝ)) :
    ∑ u ∈ Uset, ((Q11751.TermFullRepaired.tau 2 u : ℝ) ^ 2 / Real.sqrt (u : ℝ)) *
      ∑ a ∈ (Finset.range u).filter (fun a => Nat.Coprime a u),
        ‖C.V b m ((a : ℝ) / (u : ℝ))‖ ≤
      (1 - 2 * ((b : ℝ) - 1) / (b : ℝ) ^ 4) ^ S.card *
        ∑ u ∈ Uset, (Q11751.TermFullRepaired.tau 2 u : ℝ) ^ 2 * (u.totient : ℝ) /
          Real.sqrt (u : ℝ) :=
  Q11751.TermFullRepaired.base_digits_decay_sum_bound_repaired hU
    (lem_baseDigits_iii_of_cyl C hb hZ hd S hS hSd)

/-! ## The split at `U0` with dyadic ranges above -/

/-- Inner sum over reduced residues. -/
noncomputable def redSum (C : TwCyl) (b m u : ℕ) : ℝ :=
  ∑ a ∈ (range u).filter (fun a => Nat.Coprime a u), ‖C.V b m ((a : ℝ) / (u : ℝ))‖

lemma redSum_nonneg (C : TwCyl) (b m u : ℕ) : 0 ≤ redSum C b m u :=
  sum_nonneg fun _ _ => norm_nonneg _

/-- Small denominators: `∑_{u ∈ U} wt(u) ∑* |V| ≤ (1-c_b)^ν ∑_{u ∈ U} wt(u) φ(u)`. -/
theorem small_part (C : TwCyl) {b m : ℕ} (hb : 2 ≤ b) (hZ : C.Z ⊆ range m) (hd : C.Disj)
    {l : ℕ} (S : Finset ℕ) (hS : ∀ i ∈ S, C.InsideSeg m i l)
    (hSd : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → i + l ≤ j ∨ j + l ≤ i)
    (wt : ℕ → ℝ) (hwt : ∀ u, 0 ≤ wt u) {Uset : Finset ℕ}
    (hU : ∀ u ∈ Uset, 1 < u ∧ Nat.Coprime u b ∧ ¬ (u ∣ C.r0) ∧
      Real.logb b ((u : ℝ) * (C.r0 : ℝ)) + 2 ≤ (l : ℝ)) :
    ∑ u ∈ Uset, wt u * redSum C b m u ≤
      (1 - cb b) ^ S.card * ∑ u ∈ Uset, wt u * (u.totient : ℝ) := by
  rw [mul_sum]
  refine sum_le_sum fun u hu => ?_
  obtain ⟨hu1, hub, hur, hl⟩ := hU u hu
  have hcard : (((range u).filter (fun a => Nat.Coprime a u)).card : ℝ) = (u.totient : ℝ) := by
    have : ((range u).filter (fun a => Nat.Coprime a u)).card = u.totient := by
      rw [Nat.totient_eq_card_coprime]; congr 1; ext a; simp [Nat.coprime_comm]
    exact_mod_cast this
  have hinner : redSum C b m u ≤ (u.totient : ℝ) * (1 - cb b) ^ S.card := by
    unfold redSum
    calc ∑ a ∈ (range u).filter (fun a => Nat.Coprime a u), ‖C.V b m ((a : ℝ) / (u : ℝ))‖
        ≤ ∑ _a ∈ (range u).filter (fun a => Nat.Coprime a u), (1 - cb b) ^ S.card := by
          refine sum_le_sum fun a ha => ?_
          have hau : Nat.Coprime a u := (mem_filter.mp ha).2
          have ha' : Int.gcd (a : ℤ) u = 1 := by rw [Int.gcd_natCast_natCast]; exact hau
          have h := C.base_digits_iii' hb hZ hd hu1 hub hur ha' hl S hS hSd
          rwa [Int.cast_natCast] at h
      _ = (u.totient : ℝ) * (1 - cb b) ^ S.card := by
          rw [sum_const, nsmul_eq_mul, hcard]
  calc wt u * redSum C b m u ≤ wt u * ((u.totient : ℝ) * (1 - cb b) ^ S.card) :=
        mul_le_mul_of_nonneg_left hinner (hwt u)
    _ = (1 - cb b) ^ S.card * (wt u * (u.totient : ℝ)) := by ring

/-- The `k`-th dyadic range `[U0 2^k, U0 2^{k+1})`. -/
noncomputable def dyU (U0 : ℝ) (k : ℕ) : ℝ := U0 * 2 ^ k

/-- One dyadic range: the weighted sum over `U ≤ u < 2U` is at most `w · 8 b^{p'} ∏(3+|J'| log b)`
for any window satisfying the hypotheses of `lem:base-digits`(ii). -/
theorem dyadic_part (C : TwCyl) {b m : ℕ} (hb : 2 ≤ b) (hZ : C.Z ⊆ range m) (hd : C.Disj)
    (wt : ℕ → ℝ) (hwt : ∀ u, 0 ≤ wt u) {U w : ℝ} (hU : 1 ≤ U) (Uset : Finset ℕ)
    (hUb : ∀ u ∈ Uset, Nat.Coprime u b)
    (hw0 : 0 ≤ w) (hw : ∀ u ∈ Uset, U ≤ u → (u : ℝ) < 2 * U → wt u ≤ w)
    {s0 m' : ℕ} (hwin : s0 + m' ≤ m) (hUm : 4 * U ^ 2 ≤ (b : ℝ) ^ m') (bs : List Blk)
    (hbs : C.TCompat b s0 bs) (hlen : totLen bs = m') :
    ∑ u ∈ Uset.filter (fun u : ℕ => U ≤ u ∧ (u : ℝ) < 2 * U), wt u * redSum C b m u ≤
      w * (8 * (b : ℝ) ^ (winZ C.Z s0 m').card * (bs.map (segW b)).prod) := by
  have hii := C.base_digits_ii' hb hZ hd hU hwin hUm bs hbs hlen
  set T := (range ⌈2 * U⌉₊).filter (fun u : ℕ => U ≤ u ∧ (u : ℝ) < 2 * U ∧ Nat.Coprime u b)
  have hsub : Uset.filter (fun u : ℕ => U ≤ u ∧ (u : ℝ) < 2 * U) ⊆ T := by
    intro u hu
    obtain ⟨huU, h1, h2⟩ := mem_filter.mp hu
    refine mem_filter.mpr ⟨?_, h1, h2, hUb u huU⟩
    rw [mem_range]
    have : (u : ℝ) < (⌈2 * U⌉₊ : ℝ) := lt_of_lt_of_le h2 (Nat.le_ceil _)
    exact_mod_cast this
  calc ∑ u ∈ Uset.filter (fun u : ℕ => U ≤ u ∧ (u : ℝ) < 2 * U), wt u * redSum C b m u
      ≤ ∑ u ∈ Uset.filter (fun u : ℕ => U ≤ u ∧ (u : ℝ) < 2 * U), w * redSum C b m u := by
        refine sum_le_sum fun u hu => ?_
        obtain ⟨huU, h1, h2⟩ := mem_filter.mp hu
        exact mul_le_mul_of_nonneg_right (hw u huU h1 h2) (redSum_nonneg C b m u)
    _ = w * ∑ u ∈ Uset.filter (fun u : ℕ => U ≤ u ∧ (u : ℝ) < 2 * U), redSum C b m u := by
        rw [mul_sum]
    _ ≤ w * ∑ u ∈ T, redSum C b m u := by
        refine mul_le_mul_of_nonneg_left ?_ hw0
        exact sum_le_sum_of_subset_of_nonneg hsub fun u _ _ => redSum_nonneg C b m u
    _ ≤ w * (8 * (b : ℝ) ^ (winZ C.Z s0 m').card * (bs.map (segW b)).prod) :=
        mul_le_mul_of_nonneg_left hii hw0

/-- Every `u ∈ [U0, U0 2^K)` lies in some dyadic range `k < K`. -/
lemma exists_dyadic {U0 x : ℝ} (hU0 : 0 < U0) {K : ℕ} (hlo : U0 ≤ x) (hhi : x < U0 * 2 ^ K) :
    ∃ k < K, dyU U0 k ≤ x ∧ x < 2 * dyU U0 k := by
  have hex : ∃ k, x < U0 * 2 ^ (k + 1) := ⟨K, by
    calc x < U0 * 2 ^ K := hhi
      _ ≤ U0 * 2 ^ (K + 1) := by
          apply mul_le_mul_of_nonneg_left _ hU0.le
          exact pow_le_pow_right₀ (by norm_num) (Nat.le_succ K)⟩
  classical
  set k := Nat.find hex with hk
  have hkspec : x < U0 * 2 ^ (k + 1) := Nat.find_spec hex
  have hK1 : 1 ≤ K := by
    rcases Nat.eq_zero_or_pos K with h | h
    · subst h; simp at hhi; linarith
    · exact h
  have hkK : k < K := by
    have : k ≤ K - 1 := Nat.find_min' hex (by
      rw [Nat.sub_add_cancel hK1]; exact hhi)
    omega
  refine ⟨k, hkK, ?_, ?_⟩
  · unfold dyU
    rcases Nat.eq_zero_or_pos k with h0 | hpos
    · rw [h0]; simpa using hlo
    · have hmin := Nat.find_min hex (show k - 1 < k by omega)
      push Not at hmin
      rwa [Nat.sub_add_cancel hpos] at hmin
  · unfold dyU
    calc x < U0 * 2 ^ (k + 1) := hkspec
      _ = 2 * (U0 * 2 ^ k) := by ring

/-- A nonnegative sum over `H` is at most the sum over a cover of `H` by filters. -/
lemma sum_le_sum_cover {H : Finset ℕ} (f : ℕ → ℝ) (hf : ∀ u ∈ H, 0 ≤ f u) (K : ℕ)
    (P : ℕ → ℕ → Prop) [∀ k, DecidablePred (P k)] (hcov : ∀ u ∈ H, ∃ k < K, P k u) :
    ∑ u ∈ H, f u ≤ ∑ k ∈ range K, ∑ u ∈ H.filter (P k), f u := by
  have h1 : ∀ u ∈ H, f u ≤ ∑ k ∈ range K, if P k u then f u else 0 := by
    intro u hu
    obtain ⟨k, hk, hP⟩ := hcov u hu
    have := single_le_sum (f := fun k => if P k u then f u else 0)
      (fun j _ => by split_ifs <;> [exact hf u hu; exact le_refl 0])
      (mem_range.mpr hk)
    simpa [hP] using this
  calc ∑ u ∈ H, f u ≤ ∑ u ∈ H, ∑ k ∈ range K, (if P k u then f u else 0) := sum_le_sum h1
    _ = ∑ k ∈ range K, ∑ u ∈ H, (if P k u then f u else 0) := sum_comm
    _ = ∑ k ∈ range K, ∑ u ∈ H.filter (P k), f u := by
        refine sum_congr rfl fun k _ => ?_; rw [sum_filter]

/-- **Digital savings over reduced denominators** (eq:eb-digital-base and prop:term-full Step 2,
the denominator sum). For a twisted cylinder `C`, a weight `wt ≥ 0` and a set `U` of denominators
`1 < u < U0 2^K` prime to `b` and not dividing `r0`:
`∑_{u∈U} wt(u) ∑*_{a mod u} |V_g(a/u)| ≤ (1-c_b)^ν ∑_{u∈U, u<U0} wt(u) φ(u) + ∑_{k<K} w_k X_k`,
where `ν = |S|` counts disjoint `l`-blocks inside segments with `l ≥ log_b(u r0) + 2` for `u < U0`,
`w_k` bounds `wt` on the `k`-th dyadic range, and `X_k` bounds the window factor
`8 b^{p'} ∏_{J'}(3+|J'| log b)` of a window with `4 U_k^2 ≤ b^{m'}`. -/
theorem digital_savings_split (C : TwCyl) {b m : ℕ} (hb : 2 ≤ b) (hZ : C.Z ⊆ range m)
    (hd : C.Disj) {l : ℕ} (S : Finset ℕ) (hS : ∀ i ∈ S, C.InsideSeg m i l)
    (hSd : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → i + l ≤ j ∨ j + l ≤ i)
    (wt : ℕ → ℝ) (hwt : ∀ u, 0 ≤ wt u) (Uset : Finset ℕ) {U0 : ℝ} (hU0 : 1 ≤ U0) (K : ℕ)
    (hUset : ∀ u ∈ Uset, 1 < u ∧ Nat.Coprime u b ∧ ¬ (u ∣ C.r0))
    (hlow : ∀ u ∈ Uset, (u : ℝ) < U0 → Real.logb b ((u : ℝ) * (C.r0 : ℝ)) + 2 ≤ (l : ℝ))
    (htop : ∀ u ∈ Uset, (u : ℝ) < U0 * 2 ^ K)
    (w X : ℕ → ℝ) (hw0 : ∀ k, 0 ≤ w k)
    (hw : ∀ k < K, ∀ u ∈ Uset, dyU U0 k ≤ u → (u : ℝ) < 2 * dyU U0 k → wt u ≤ w k)
    (hwin : ∀ k < K, ∃ (s0 m' : ℕ) (bs : List Blk), s0 + m' ≤ m ∧
      4 * dyU U0 k ^ 2 ≤ (b : ℝ) ^ m' ∧ C.TCompat b s0 bs ∧ totLen bs = m' ∧
      8 * (b : ℝ) ^ (winZ C.Z s0 m').card * (bs.map (segW b)).prod ≤ X k) :
    ∑ u ∈ Uset, wt u * redSum C b m u ≤
      (1 - cb b) ^ S.card * ∑ u ∈ Uset.filter (fun u : ℕ => (u : ℝ) < U0), wt u * (u.totient : ℝ) +
        ∑ k ∈ range K, w k * X k := by
  rw [← sum_filter_add_sum_filter_not Uset (fun u : ℕ => (u : ℝ) < U0)]
  have hU0pos : 0 < U0 := by linarith
  refine add_le_add ?_ ?_
  · refine small_part C hb hZ hd S hS hSd wt hwt (fun u hu => ?_)
    obtain ⟨huU, hlt⟩ := mem_filter.mp hu
    obtain ⟨h1, h2, h3⟩ := hUset u huU
    exact ⟨h1, h2, h3, hlow u huU hlt⟩
  · set H := Uset.filter (fun u : ℕ => ¬ (u : ℝ) < U0)
    have hcov : ∀ u ∈ H, ∃ k < K, (fun k (u : ℕ) => dyU U0 k ≤ u ∧ (u : ℝ) < 2 * dyU U0 k) k u := by
      intro u hu
      obtain ⟨huU, hge⟩ := mem_filter.mp hu
      push Not at hge
      exact exists_dyadic hU0pos hge (htop u huU)
    refine (sum_le_sum_cover (fun u => wt u * redSum C b m u)
      (fun u _ => mul_nonneg (hwt u) (redSum_nonneg C b m u)) K _ hcov).trans ?_
    refine sum_le_sum fun k hk => ?_
    have hkK := mem_range.mp hk
    obtain ⟨s0, m', bs, hwin', hUm, hbs, hlen, hX⟩ := hwin k hkK
    have hUk : 1 ≤ dyU U0 k := by
      unfold dyU
      calc (1 : ℝ) ≤ U0 * 1 := by linarith
        _ ≤ U0 * 2 ^ k := mul_le_mul_of_nonneg_left (one_le_pow₀ (by norm_num)) hU0pos.le
    have hdy := dyadic_part C hb hZ hd wt hwt hUk H
      (fun u hu => (hUset u (mem_filter.mp hu).1).2.1) (hw0 k)
      (fun u hu h1 h2 => hw k hkK u (mem_filter.mp hu).1 h1 h2) hwin' hUm bs hbs hlen
    exact hdy.trans (mul_le_mul_of_nonneg_left hX (hw0 k))

end DigitSums.H1.P1B1.TermFullDigital

#print axioms DigitSums.H1.P1B1.TermFullDigital.lem_baseDigits_iii_of_cyl
#print axioms DigitSums.H1.P1B1.TermFullDigital.base_digits_decay_sum_bound_cyl
#print axioms DigitSums.H1.P1B1.TermFullDigital.small_part
#print axioms DigitSums.H1.P1B1.TermFullDigital.dyadic_part
#print axioms DigitSums.H1.P1B1.TermFullDigital.digital_savings_split
