import Mathlib
import DigitSums.H1.RedMDefs
import DigitSums.H1.SquareDiscard
import DigitSums.H1.IntervalFourier

/-!
# Discard of moduli with a large square divisor (`prop:both`, ll. 2105–2106)

Source: `/tmp/final/P1.tex`, proof of `prop:both`, ll. 2105–2106: "Discard moduli whose
squarefull part exceeds `N^ε` before any dispersion. Their total cost saves a power by the
trivial divisor bound per integer, since there are `≪ Q N^{-ε/2+o(1)}` by counting multiples
of squarefull numbers."

Formal reading: a modulus is *discarded* (`sqBad D q`) when `d² ∣ q` for some `d > D`.
(A squarefull part `s = i²j³` with `j` squarefree has `(ij)² ∣ s` and `s ≤ (ij)³`; so a
squarefull part `> D³` forces `sqBad D q`, and a kept modulus has squarefull part `≤ D³`.)
* `card_sqBad`: at most `8Q/D` moduli `q ∈ (Q, 2Q]` are discarded (`D, Q ≥ 1`).
* `norm_bothInner_le`: the trivial bound
  `|Σ_{m∼A, y∼B, my∈I, my≡b (q)} c_m d_y e(αmy)| ≤ M_c M_d (2A + 1)((B + 1)/q + 1)` for a unit
  `b` mod `q`, when `|c_m| ≤ M_c` on `m ∼ A` and `|d_y| ≤ M_d` on `y ∼ B`.
* `sqBad_discard`: the total over discarded moduli is
  `≤ (8Q/D) M_c M_d (2A + 1)((B + 1)/Q + 1)`; with `M_c, M_d ≤ N^{o(1)}` (`tauK_le_rpow`),
  `A ≍ N^a`, `B = N/A ≥ Q` this is `≪ N^{1+o(1)}/D`, a power saving for `D = N^ε`.

Rigor: proved in Lean (standard axioms).
-/

open Finset
open scoped BigOperators

noncomputable section

namespace DigitSums.H1.RedM

/-- `q` has a square divisor `d²` with `d > D`. -/
def sqBad (D : ℝ) (q : ℕ) : Prop := ∃ d : ℕ, D < d ∧ d ^ 2 ∣ q

noncomputable instance (D : ℝ) : DecidablePred (sqBad D) := Classical.decPred _

/-- Multiples of `m ≥ 1` in `(a, b]`: `b/m - a/m` of them. -/
lemma card_Ioc_dvd (a b m : ℕ) (hab : a ≤ b) :
    ((Ioc a b).filter (m ∣ ·)).card = b / m - a / m := by
  have hu : (Ioc 0 b).filter (m ∣ ·) = (Ioc 0 a).filter (m ∣ ·) ∪ (Ioc a b).filter (m ∣ ·) := by
    ext n; simp only [mem_filter, mem_union, mem_Ioc]; constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      by_cases h : n ≤ a
      · exact Or.inl ⟨⟨h1, h⟩, h3⟩
      · exact Or.inr ⟨⟨by omega, h2⟩, h3⟩
    · rintro (⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩)
      · exact ⟨⟨h1, by omega⟩, h3⟩
      · exact ⟨⟨by omega, h2⟩, h3⟩
  have hd : Disjoint ((Ioc 0 a).filter (m ∣ ·)) ((Ioc a b).filter (m ∣ ·)) := by
    rw [Finset.disjoint_left]
    intro n h1 h2
    simp only [mem_filter, mem_Ioc] at h1 h2
    omega
  have := Finset.card_union_of_disjoint hd
  rw [← hu, Nat.Ioc_filter_dvd_card_eq_div, Nat.Ioc_filter_dvd_card_eq_div] at this
  omega

/-- Real bound for the multiples of `m` in `(a, b]`, nonzero only if `m ≤ b`. -/
lemma card_Ioc_dvd_le (a b m : ℕ) (hab : a ≤ b) (hm : 0 < m) :
    (((Ioc a b).filter (m ∣ ·)).card : ℝ) ≤ ((b : ℝ) - a) / m + 1 ∧
      (((Ioc a b).filter (m ∣ ·)).card ≠ 0 → m ≤ b) := by
  rw [card_Ioc_dvd a b m hab]
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  refine ⟨?_, fun h => ?_⟩
  · have h1 : a / m ≤ b / m := Nat.div_le_div_right hab
    rw [Nat.cast_sub h1]
    have e1 : ((b / m : ℕ) : ℝ) ≤ (b : ℝ) / m := Nat.cast_div_le
    have e2 : (a : ℝ) / m - 1 < ((a / m : ℕ) : ℝ) := by
      have := Nat.lt_div_mul_add hm (a := a)
      have h3 : (a : ℝ) < ((a / m : ℕ) : ℝ) * m + m := by exact_mod_cast this
      rw [div_sub_one hmr.ne', div_lt_iff₀ hmr]
      linarith
    rw [sub_div]
    linarith
  · by_contra hb
    push_neg at hb
    rw [Nat.div_eq_of_lt hb] at h
    simp at h

/-- **Number of discarded moduli** (`prop:both`, l. 2106): for `Q, D ≥ 1`, at most `8Q/D`
moduli `q ∈ (Q, 2Q]` have `d² ∣ q` with `d > D`.
Rigor: proved in Lean (standard axioms). -/
theorem card_sqBad (Q D : ℝ) (hQ : 1 ≤ Q) (hD : 1 ≤ D) :
    (((Spec.dyadic Q).filter (fun q => sqBad D q)).card : ℝ) ≤ 8 * Q / D := by
  classical
  set a := ⌊Q⌋₊
  set b := ⌊2 * Q⌋₊
  have hab : a ≤ b := Nat.floor_le_floor (by linarith)
  have hb : (b : ℝ) ≤ 2 * Q := Nat.floor_le (by linarith)
  have ha : Q - 1 < (a : ℝ) := Nat.sub_one_lt_floor Q
  set Ds := (Icc 1 b).filter (fun d : ℕ => D < d) with hDs
  have hsub : (Spec.dyadic Q).filter (fun q => sqBad D q)
      ⊆ Ds.biUnion (fun d => (Ioc a b).filter ((d ^ 2) ∣ ·)) := by
    intro q hq
    rw [mem_filter] at hq
    obtain ⟨hqd, d, hdD, hdq⟩ := hq
    have hqd' : q ∈ Ioc a b := hqd
    have hq0 : 0 < q := by rw [mem_Ioc] at hqd'; omega
    have hd0 : 0 < d := by
      rcases Nat.eq_zero_or_pos d with h | h
      · exfalso; rw [h] at hdD; push_cast at hdD; linarith
      · exact h
    have hd2 : d ^ 2 ≤ q := Nat.le_of_dvd hq0 hdq
    have hdd : d ≤ d ^ 2 := by nlinarith
    rw [mem_biUnion]
    refine ⟨d, ?_, ?_⟩
    · rw [hDs, mem_filter, mem_Icc]
      rw [mem_Ioc] at hqd'
      exact ⟨⟨hd0, by omega⟩, hdD⟩
    · rw [mem_filter]; exact ⟨hqd', hdq⟩
  have hterm : ∀ d ∈ Ds, ((((Ioc a b).filter ((d ^ 2) ∣ ·)).card : ℕ) : ℝ)
      ≤ 4 * Q * (1 / (d : ℝ) ^ 2) := by
    intro d hd
    rw [hDs, mem_filter, mem_Icc] at hd
    have hd0 : 0 < d ^ 2 := by have := hd.1.1; positivity
    obtain ⟨h1, h2⟩ := card_Ioc_dvd_le a b (d ^ 2) hab hd0
    have hdr : (0 : ℝ) < (d : ℝ) ^ 2 := by exact_mod_cast hd0
    by_cases h0 : ((Ioc a b).filter ((d ^ 2) ∣ ·)).card = 0
    · rw [h0]; simp only [Nat.cast_zero]; positivity
    · have hdb : ((d ^ 2 : ℕ) : ℝ) ≤ b := by exact_mod_cast h2 h0
      push_cast at h1 hdb
      have hq1 : (b : ℝ) - a ≤ Q + 1 := by linarith
      calc _ ≤ ((b : ℝ) - a) / (d : ℝ) ^ 2 + 1 := h1
        _ ≤ (2 * Q) / (d : ℝ) ^ 2 + (2 * Q) / (d : ℝ) ^ 2 := by
            gcongr
            · linarith
            · rw [le_div_iff₀ hdr]; linarith
        _ = 4 * Q * (1 / (d : ℝ) ^ 2) := by ring
  calc (((Spec.dyadic Q).filter (fun q => sqBad D q)).card : ℝ)
      ≤ ((Ds.biUnion (fun d => (Ioc a b).filter ((d ^ 2) ∣ ·))).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ d ∈ Ds, ((((Ioc a b).filter ((d ^ 2) ∣ ·)).card : ℕ) : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ d ∈ Ds, 4 * Q * (1 / (d : ℝ) ^ 2) := Finset.sum_le_sum hterm
    _ = 4 * Q * ∑ d ∈ Ds, (1 / (d : ℝ) ^ 2) := by rw [Finset.mul_sum]
    _ ≤ 4 * Q * (2 / D) := by
        gcongr
        exact DigitSums.H1.SquareDiscard_aux_tail D hD b
    _ = 8 * Q / D := by ring

/-- For a unit `b` mod `q`, `m y ≡ b ≡ m y' (mod q)` forces `y ≡ y'`. -/
lemma modEq_of_mul (q m y y' b : ℕ) (hb : Nat.Coprime b q) (h1 : m * y ≡ b [MOD q])
    (h2 : m * y' ≡ b [MOD q]) : y ≡ y' [MOD q] := by
  have hcop : Nat.Coprime (m * y) q := by
    have := Nat.ModEq.gcd_eq h1
    rw [Nat.Coprime, this]; exact hb
  have hm : Nat.Coprime m q := Nat.Coprime.coprime_mul_right hcop
  exact Nat.ModEq.cancel_left_of_coprime (c := m) (by rw [Nat.gcd_comm]; exact hm)
    (h1.trans h2.symm)

/-- Number of `y ∼ B` in the class `m y ≡ b (mod q)`: at most `B/q + 2`. -/
lemma card_y_class (B : ℝ) (hB : 0 ≤ B) (q m b : ℕ) (hq : 0 < q) (hb : Nat.Coprime b q) :
    (((Spec.dy B).filter (fun y => m * y ≡ b [MOD q])).card : ℝ) ≤ B / q + 2 := by
  classical
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  by_cases hE : (Spec.dy B).filter (fun y => m * y ≡ b [MOD q]) = ∅
  · rw [hE]; simp only [card_empty, Nat.cast_zero]; positivity
  obtain ⟨y0, hy0⟩ := Finset.nonempty_iff_ne_empty.2 hE
  rw [mem_filter] at hy0
  set lo := ⌊B⌋₊ + 1
  set hi := ⌊2 * B⌋₊
  have hsub : (Spec.dy B).filter (fun y => m * y ≡ b [MOD q])
      ⊆ (Icc lo hi).filter (fun y => y ≡ y0 [MOD q]) := by
    intro y hy
    rw [mem_filter] at hy ⊢
    obtain ⟨hyd, hyc⟩ := hy
    unfold Spec.dy at hyd
    rw [mem_filter, mem_range] at hyd
    refine ⟨mem_Icc.2 ⟨?_, by omega⟩, modEq_of_mul q m y y0 b hb hyc hy0.2⟩
    exact Nat.floor_lt hB |>.2 hyd.2
  have h1 := DigitSums.H1.SquareDiscard_aux_nat lo hi q y0 hq
  have h2 := (Finset.card_le_card hsub).trans h1
  have hhi : ((hi / q : ℕ) : ℝ) ≤ 2 * B / q := by
    refine Nat.cast_div_le.trans ?_
    exact div_le_div_of_nonneg_right (Nat.floor_le (by linarith)) hqr.le
  have hlo : B / q - 1 < ((lo / q : ℕ) : ℝ) := by
    have := Nat.lt_div_mul_add hq (a := lo)
    have h3 : (lo : ℝ) < ((lo / q : ℕ) : ℝ) * q + q := by exact_mod_cast this
    have h4 : B < (lo : ℝ) := by
      have := Nat.lt_floor_add_one B
      simp only [lo]; push_cast; linarith
    rw [div_sub_one hqr.ne', div_lt_iff₀ hqr]
    linarith
  have h5 : ((hi / q + 1 - lo / q : ℕ) : ℝ) ≤ B / q + 2 := by
    by_cases hc : lo / q ≤ hi / q + 1
    · rw [Nat.cast_sub hc]; push_cast
      have : 2 * B / q - B / q = B / q := by ring
      linarith
    · rw [Nat.sub_eq_zero_of_le (by omega)]; simp only [Nat.cast_zero]; positivity
  calc _ ≤ ((hi / q + 1 - lo / q : ℕ) : ℝ) := by exact_mod_cast h2
    _ ≤ B / q + 2 := h5

/-- Cardinality of `Spec.dy A`: at most `A + 1`. -/
lemma card_dy_le (A : ℝ) (hA : 0 ≤ A) : ((Spec.dy A).card : ℝ) ≤ A + 1 := by
  classical
  have hsub : Spec.dy A ⊆ Icc (⌊A⌋₊ + 1) ⌊2 * A⌋₊ := by
    intro x hx
    unfold Spec.dy at hx
    rw [mem_filter, mem_range] at hx
    exact mem_Icc.2 ⟨Nat.floor_lt hA |>.2 hx.2, by omega⟩
  have h1 := Finset.card_le_card hsub
  rw [Nat.card_Icc] at h1
  have h2 : ((⌊2 * A⌋₊ : ℕ) : ℝ) ≤ 2 * A := Nat.floor_le (by linarith)
  have h3 : A - 1 < ((⌊A⌋₊ : ℕ) : ℝ) := Nat.sub_one_lt_floor A
  have h4 : ((Spec.dy A).card : ℝ) ≤ ((⌊2 * A⌋₊ + 1 - (⌊A⌋₊ + 1) : ℕ) : ℝ) := by
    exact_mod_cast h1
  by_cases hc : ⌊A⌋₊ + 1 ≤ ⌊2 * A⌋₊ + 1
  · rw [Nat.cast_sub hc] at h4; push_cast at h4; linarith
  · rw [Nat.sub_eq_zero_of_le (by omega)] at h4; simp at h4; rw [h4]; simp; linarith

/-- **Trivial bound for one modulus** (`prop:both`, l. 2106, "trivial divisor bound per
integer"): for a unit `b` mod `q ≥ 1`, `|c_m| ≤ M_c` on `m ∼ A`, `|d_y| ≤ M_d` on `y ∼ B`,
`|Σ_{m∼A, y∼B, my∈[L,U], my≡b (q)} c_m d_y e(αmy)| ≤ M_c M_d (A + 1)(B/q + 2)`, `B = N/A`.
Rigor: proved in Lean (standard axioms). -/
theorem norm_bothInner_le (A N α : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ N / A) (c d : ℕ → ℂ)
    (Mc Md : ℝ) (hMc : 0 ≤ Mc) (hMd : 0 ≤ Md)
    (hc : ∀ m ∈ Spec.dy A, ‖c m‖ ≤ Mc) (hd : ∀ y ∈ Spec.dy (N / A), ‖d y‖ ≤ Md)
    (q b : ℕ) (hq : 0 < q) (hb : Nat.Coprime b q) (L U : ℝ) :
    ‖bothInner A N α c d q b L U‖ ≤ Mc * Md * ((A + 1) * ((N / A) / q + 2)) := by
  classical
  unfold bothInner
  have hterm : ∀ m ∈ Spec.dy A, ∀ y ∈ Spec.dy (N / A),
      ‖(if L ≤ ((m * y : ℕ) : ℝ) ∧ ((m * y : ℕ) : ℝ) ≤ U ∧ m * y ≡ b [MOD q]
        then c m * d y * Spec.e (α * (m * y : ℕ)) else 0)‖
      ≤ if m * y ≡ b [MOD q] then Mc * Md else 0 := by
    intro m hm y hy
    split_ifs with h1 h2
    · rw [norm_mul, norm_mul, IntervalFourierAux.norm_e, mul_one]
      exact mul_le_mul (hc m hm) (hd y hy) (norm_nonneg _) hMc
    · exact absurd h1.2.2 h2
    · simp only [norm_zero]; positivity
    · simp
  calc _ ≤ ∑ m ∈ Spec.dy A, ‖∑ y ∈ Spec.dy (N / A),
        (if L ≤ ((m * y : ℕ) : ℝ) ∧ ((m * y : ℕ) : ℝ) ≤ U ∧ m * y ≡ b [MOD q]
          then c m * d y * Spec.e (α * (m * y : ℕ)) else 0)‖ := norm_sum_le _ _
    _ ≤ ∑ m ∈ Spec.dy A, ∑ y ∈ Spec.dy (N / A), (if m * y ≡ b [MOD q] then Mc * Md else 0) :=
        Finset.sum_le_sum fun m hm =>
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun y hy => hterm m hm y hy)
    _ = ∑ m ∈ Spec.dy A, Mc * Md *
          (((Spec.dy (N / A)).filter (fun y => m * y ≡ b [MOD q])).card : ℝ) := by
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ _m ∈ Spec.dy A, Mc * Md * ((N / A) / q + 2) :=
        Finset.sum_le_sum fun m _ =>
          mul_le_mul_of_nonneg_left (card_y_class _ hB q m b hq hb) (by positivity)
    _ = ((Spec.dy A).card : ℝ) * (Mc * Md * ((N / A) / q + 2)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (A + 1) * (Mc * Md * ((N / A) / q + 2)) :=
        mul_le_mul_of_nonneg_right (card_dy_le A hA) (by positivity)
    _ = _ := by ring

/-- **Cost of the discarded moduli** (`prop:both`, ll. 2105–2106). For `Q, D ≥ 1`, units
`b_q` mod `q`, `|c_m| ≤ M_c` on `m ∼ A`, `|d_y| ≤ M_d` on `y ∼ B = N/A`, and any intervals:
`Σ_{q ∈ (Q,2Q], d² ∣ q for some d > D} |inner_q| ≤ (8Q/D) M_c M_d (A + 1)(B/Q + 2)`.
Rigor: proved in Lean (standard axioms). -/
theorem sqBad_discard (A N α Q D : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ N / A) (hQ : 1 ≤ Q) (hD : 1 ≤ D)
    (c d : ℕ → ℂ) (Mc Md : ℝ) (hMc : 0 ≤ Mc) (hMd : 0 ≤ Md)
    (hc : ∀ m ∈ Spec.dy A, ‖c m‖ ≤ Mc) (hd : ∀ y ∈ Spec.dy (N / A), ‖d y‖ ≤ Md)
    (b : ℕ → ℕ) (hb : ∀ q, Nat.Coprime (b q) q) (L U : ℕ → ℝ) :
    ∑ q ∈ (Spec.dyadic Q).filter (fun q => sqBad D q),
        ‖bothInner A N α c d q (b q) (L q) (U q)‖
      ≤ 8 * Q / D * (Mc * Md * ((A + 1) * ((N / A) / Q + 2))) := by
  classical
  have hQ0 : (0 : ℝ) < Q := by linarith
  have hq : ∀ q ∈ (Spec.dyadic Q).filter (fun q => sqBad D q),
      ‖bothInner A N α c d q (b q) (L q) (U q)‖ ≤ Mc * Md * ((A + 1) * ((N / A) / Q + 2)) := by
    intro q hq
    rw [mem_filter] at hq
    have hq1 := hq.1
    unfold Spec.dyadic at hq1
    rw [mem_Ioc] at hq1
    have hQq : Q < (q : ℝ) := by
      have := Nat.lt_floor_add_one Q
      have h2 : ((⌊Q⌋₊ + 1 : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1.1
      push_cast at h2; linarith
    have hq0 : 0 < q := by
      have : (0 : ℝ) < q := by linarith
      exact_mod_cast this
    refine (norm_bothInner_le A N α hA hB c d Mc Md hMc hMd hc hd q (b q) hq0 (hb q) _ _).trans ?_
    gcongr
  calc _ ≤ ∑ _q ∈ (Spec.dyadic Q).filter (fun q => sqBad D q),
        Mc * Md * ((A + 1) * ((N / A) / Q + 2)) := Finset.sum_le_sum hq
    _ = (((Spec.dyadic Q).filter (fun q => sqBad D q)).card : ℝ) *
          (Mc * Md * ((A + 1) * ((N / A) / Q + 2))) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (card_sqBad Q D hQ hD) (by positivity)

end DigitSums.H1.RedM
