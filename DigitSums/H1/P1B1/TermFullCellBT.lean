import Mathlib
import DigitSums.H1.P1B1.WfPolylogWire

/-!
# prop:term-full Step 1: `Δ_f` on a cell by Brun–Titchmarsh, and the high-divisor tail
(Duet E, thread b1poly, 20 Dec 2026)

Paper 1 (v4.2, prop:term-full, Step 1): "For `τ_{C₀}(q) > n^{B₀}`, Brun–Titchmarsh [IK, Thm 6.6]
bounds `|Δ_f([0,N);q,a)| ≪ M_z n/φ(q)`, summing to `O(M_f n^{-A'})`."

A cell is `I = {m ∈ (x, x+y] : m ≡ r (mod b^l)}`; `F` is any twist with `‖F‖ ≤ 1` on `I`.

* `vonMangoldt_sum_le`: `∑_{m ∈ J} Λ(m) ≤ log X · #{m ∈ J prime power}` for `J ⊆ [1, X]`.
* `card_proper_primePow_le`: `#{m ≤ X : m = p^k, k ≥ 2} ≤ ⌊√X⌋ log₂ X`.
* `cell_delta_bound`: `‖Δ_Λ(F; I; q, a)‖ ≤ log(x+y) (P_q + φ(q)⁻¹ P_1 + 2 ⌊√(x+y)⌋ log₂(x+y))`
  with `P_q = 2y/(φ(q) φ(b^l) log(y/(q b^l)))`, `P_1 = 2y/(φ(b^l) log(y/b^l))`
  (from the literature input `TermFullStep1.Lit_BrunTitchmarsh_Short`, via `cell_prime_count`).
* `cell_delta_le_K_div_totient`: uniformly for `q ≤ Q` with `Q b^l < y`,
  `‖Δ(q)‖ ≤ K/φ(q)`, `K = log(x+y) (4y/(φ(b^l) log(y/(Q b^l))) + 2 Q ⌊√(x+y)⌋ log₂(x+y))`.
* `termFull_step1_tail`: the moduli with `τ_{C₀}(q) > Θ` contribute at most
  `K Θ⁻¹ (1 + log Q)^{4C₀²}` for a well-factorable `λ` (Q11751 form).

No `sorry`, no `axiom`, no `native_decide`.
-/

namespace DigitSums.H1.P1B1.TermFullCellBT

open Finset
open scoped BigOperators
open DigitSums.H1.P1B1.DivisorMoments

/-- The cell `{m ∈ (x, x+y] : m ≡ r (mod b^l)}`. -/
def cell (x y b l r : ℕ) : Finset ℕ :=
  (Ioc x (x + y)).filter (fun m => m % b ^ l = r % b ^ l)

/-- `∑_{m ∈ J} Λ(m) ≤ log X · #{m ∈ J : m a prime power}` when every `m ∈ J` has `m ≤ X`. -/
theorem vonMangoldt_sum_le (J : Finset ℕ) {X : ℕ} (hJ : ∀ m ∈ J, m ≤ X) :
    ∑ m ∈ J, ArithmeticFunction.vonMangoldt m ≤
      Real.log X * ((J.filter IsPrimePow).card : ℝ) := by
  rw [← sum_filter_of_ne (p := IsPrimePow) (fun m _ h => by
    by_contra hm; exact h (ArithmeticFunction.vonMangoldt_eq_zero_iff.2 hm))]
  calc ∑ m ∈ J.filter IsPrimePow, ArithmeticFunction.vonMangoldt m
      ≤ ∑ m ∈ J.filter IsPrimePow, Real.log X := by
        refine sum_le_sum fun m hm => ?_
        obtain ⟨hmJ, hpp⟩ := mem_filter.mp hm
        have hm1 : 1 ≤ m := hpp.one_lt.le
        exact (ArithmeticFunction.vonMangoldt_le_log).trans
          (Real.log_le_log (by exact_mod_cast hm1) (by exact_mod_cast hJ m hmJ))
    _ = Real.log X * ((J.filter IsPrimePow).card : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_comm]

/-- Proper prime powers up to `X`: at most `⌊√X⌋ log₂ X`. -/
theorem card_proper_primePow_le (J : Finset ℕ) {X : ℕ} (hJ : ∀ m ∈ J, m ≤ X) :
    (J.filter (fun m => IsPrimePow m ∧ ¬ m.Prime)).card ≤ Nat.sqrt X * Nat.log 2 X := by
  have hsub : J.filter (fun m => IsPrimePow m ∧ ¬ m.Prime) ⊆
      ((Icc 1 (Nat.sqrt X)) ×ˢ (Icc 2 (Nat.log 2 X))).image (fun pk => pk.1 ^ pk.2) := by
    intro m hm
    obtain ⟨hmJ, hpp, hnp⟩ := mem_filter.mp hm
    obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff _).1 hpp
    have hk2 : 2 ≤ k := by
      rcases Nat.lt_or_ge k 2 with h | h
      · have : k = 1 := by omega
        subst this; exact absurd (by simpa using hp) hnp
      · exact h
    have hX := hJ _ hmJ
    have hp2 : 2 ≤ p := hp.two_le
    have hpp2 : p * p ≤ X := by
      calc p * p = p ^ 2 := by ring
        _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk2
        _ ≤ X := hX
    have h2k : 2 ^ k ≤ X := (Nat.pow_le_pow_left hp2 k).trans hX
    rw [mem_image]
    refine ⟨(p, k), ?_, rfl⟩
    simp only [mem_product, mem_Icc]
    refine ⟨⟨hp.one_lt.le, Nat.le_sqrt.2 hpp2⟩, hk2, ?_⟩
    exact Nat.le_log_of_pow_le (by norm_num) h2k
  calc (J.filter (fun m => IsPrimePow m ∧ ¬ m.Prime)).card
      ≤ (((Icc 1 (Nat.sqrt X)) ×ˢ (Icc 2 (Nat.log 2 X))).image (fun pk => pk.1 ^ pk.2)).card :=
        card_le_card hsub
    _ ≤ ((Icc 1 (Nat.sqrt X)) ×ˢ (Icc 2 (Nat.log 2 X))).card := card_image_le
    _ = Nat.sqrt X * (Nat.log 2 X - 1) := by simp [card_product]
    _ ≤ Nat.sqrt X * Nat.log 2 X := Nat.mul_le_mul_left _ (Nat.sub_le _ _)

/-- Prime-power count split: primes plus proper prime powers. -/
lemma card_primePow_le (J : Finset ℕ) :
    (J.filter IsPrimePow).card ≤
      (J.filter Nat.Prime).card + (J.filter (fun m => IsPrimePow m ∧ ¬ m.Prime)).card := by
  calc (J.filter IsPrimePow).card
      ≤ (J.filter Nat.Prime ∪ J.filter (fun m => IsPrimePow m ∧ ¬ m.Prime)).card := by
        refine card_le_card fun m hm => ?_
        obtain ⟨hmJ, hpp⟩ := mem_filter.mp hm
        by_cases hp : m.Prime
        · exact mem_union_left _ (mem_filter.2 ⟨hmJ, hp⟩)
        · exact mem_union_right _ (mem_filter.2 ⟨hmJ, hpp, hp⟩)
    _ ≤ _ := card_union_le _ _

/-- `Λ`-mass of a finite set of integers `≤ X`: primes plus `⌊√X⌋ log₂ X`. -/
lemma vonMangoldt_sum_le' (J : Finset ℕ) {X : ℕ} (hJ : ∀ m ∈ J, m ≤ X) :
    ∑ m ∈ J, ArithmeticFunction.vonMangoldt m ≤
      Real.log X * (((J.filter Nat.Prime).card : ℝ) + (Nat.sqrt X * Nat.log 2 X : ℕ)) := by
  rcases Nat.eq_zero_or_pos X with rfl | hX
  · have : ∀ m ∈ J, m = 0 := fun m hm => Nat.le_zero.1 (hJ m hm)
    rw [sum_eq_zero fun m hm => by rw [this m hm]; simp]
    simp
  have hlog : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast hX)
  refine (vonMangoldt_sum_le J hJ).trans (mul_le_mul_of_nonneg_left ?_ hlog)
  have h1 := card_primePow_le J
  have h2 := card_proper_primePow_le J hJ
  have : (J.filter IsPrimePow).card ≤ (J.filter Nat.Prime).card + Nat.sqrt X * Nat.log 2 X := by
    omega
  exact_mod_cast this

/-- **`Δ_f` on a cell, by Brun–Titchmarsh.** -/
theorem cell_delta_bound (hBT : TermFullStep1.Lit_BrunTitchmarsh_Short) {x y b l r q a : ℕ}
    (hb : 2 ≤ b) (hq : 1 ≤ q) (hqb : Nat.Coprime q b) (haq : Nat.Coprime a q)
    (hrb : Nat.Coprime r b) (hy : q * b ^ l < y) (F : ℕ → ℂ)
    (hF : ∀ m ∈ cell x y b l r, ‖F m‖ ≤ 1) :
    ‖Q11751.HighFullRepaired.Delta_Lambda F (cell x y b l r) q a‖ ≤
      Real.log (x + y : ℕ) *
        (2 * (y : ℝ) / ((q.totient : ℝ) * ((b ^ l).totient : ℝ) *
            Real.log ((y : ℝ) / ((q * b ^ l : ℕ) : ℝ))) +
          (q.totient : ℝ)⁻¹ * (2 * (y : ℝ) / ((1 : ℕ).totient * ((b ^ l).totient : ℝ) *
            Real.log ((y : ℝ) / ((1 * b ^ l : ℕ) : ℝ)))) +
          2 * (Nat.sqrt (x + y) * Nat.log 2 (x + y) : ℕ)) := by
  set I := cell x y b l r with hIdef
  set X := x + y
  have hIX : ∀ m ∈ I, m ≤ X := fun m hm => (mem_Ioc.mp (mem_filter.mp hm).1).2
  have hlog : 0 ≤ Real.log (X : ℕ) := Real.log_natCast_nonneg _
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  set PP : ℝ := ((Nat.sqrt X * Nat.log 2 X : ℕ) : ℝ)
  -- the two prime counts
  have hP1 : (((I.filter (fun m => m % q = a % q)).filter Nat.Prime).card : ℝ) ≤
      2 * (y : ℝ) / ((q.totient : ℝ) * ((b ^ l).totient : ℝ) *
        Real.log ((y : ℝ) / ((q * b ^ l : ℕ) : ℝ))) := by
    have h := TermFullStep1.cell_prime_count hBT hb hq hqb haq hrb hy (x := x)
    refine le_trans (le_of_eq ?_) h
    congr 2; ext m; simp only [hIdef, cell, mem_filter]; tauto
  have hP2 : ((I.filter Nat.Prime).card : ℝ) ≤
      2 * (y : ℝ) / ((1 : ℕ).totient * ((b ^ l).totient : ℝ) *
        Real.log ((y : ℝ) / ((1 * b ^ l : ℕ) : ℝ))) := by
    have hy1 : 1 * b ^ l < y := lt_of_le_of_lt (Nat.mul_le_mul_right _ hq) hy
    have h := TermFullStep1.cell_prime_count hBT hb le_rfl (Nat.coprime_one_left b)
      (Nat.coprime_one_right 0) hrb hy1 (x := x)
    refine le_trans (le_of_eq ?_) h
    congr 2; ext m
    simp only [hIdef, cell, mem_filter, Nat.mod_one]; tauto
  -- the two Λ-sums
  have hS1 : ‖∑ m ∈ I.filter (fun m => m % q = a % q),
      (ArithmeticFunction.vonMangoldt m : ℂ) * F m‖ ≤
      Real.log (X : ℕ) * ((((I.filter (fun m => m % q = a % q)).filter Nat.Prime).card : ℝ) + PP) := by
    refine (norm_sum_le _ _).trans ?_
    refine le_trans (sum_le_sum fun m hm => ?_) (vonMangoldt_sum_le' _ fun m hm =>
      hIX m (mem_filter.mp hm).1)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    exact mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg (hF m (mem_filter.mp hm).1)
  have hS2 : ‖∑ m ∈ I.filter (fun m => Nat.Coprime m q),
      (ArithmeticFunction.vonMangoldt m : ℂ) * F m‖ ≤
      Real.log (X : ℕ) * (((I.filter Nat.Prime).card : ℝ) + PP) := by
    refine (norm_sum_le _ _).trans ?_
    refine le_trans ?_ (vonMangoldt_sum_le' I hIX)
    refine le_trans (sum_le_sum fun m hm => ?_)
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ I)
        fun m _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    exact mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg (hF m (mem_filter.mp hm).1)
  -- assemble
  unfold Q11751.HighFullRepaired.Delta_Lambda Q11751.HighFullRepaired.Delta_gen
  have hinv : ‖((q.totient : ℂ))⁻¹‖ = (q.totient : ℝ)⁻¹ := by
    rw [norm_inv, Complex.norm_natCast]
  have hPP : 0 ≤ PP := Nat.cast_nonneg _
  have hφinv1 : (q.totient : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast Nat.totient_pos.mpr hq)
  calc _ ≤ ‖∑ m ∈ I.filter (fun m => m % q = a % q),
          (ArithmeticFunction.vonMangoldt m : ℂ) * F m‖ +
        ‖((q.totient : ℂ))⁻¹ * ∑ m ∈ I.filter (fun m => Nat.Coprime m q),
          (ArithmeticFunction.vonMangoldt m : ℂ) * F m‖ := norm_sub_le _ _
    _ ≤ Real.log (X : ℕ) * ((((I.filter (fun m => m % q = a % q)).filter Nat.Prime).card : ℝ) + PP) +
        (q.totient : ℝ)⁻¹ * (Real.log (X : ℕ) * (((I.filter Nat.Prime).card : ℝ) + PP)) := by
        rw [norm_mul, hinv]
        exact add_le_add hS1 (mul_le_mul_of_nonneg_left hS2 (inv_nonneg.2 hφ.le))
    _ = Real.log (X : ℕ) * ((((I.filter (fun m => m % q = a % q)).filter Nat.Prime).card : ℝ) +
          (q.totient : ℝ)⁻¹ * ((I.filter Nat.Prime).card : ℝ) + (PP + (q.totient : ℝ)⁻¹ * PP)) := by
        ring
    _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ hlog
        have h3 : PP + (q.totient : ℝ)⁻¹ * PP ≤ 2 * PP := by nlinarith
        have h4 := mul_le_mul_of_nonneg_left hP2 (inv_nonneg.2 hφ.le)
        linarith

/-- **Uniform per-modulus bound** `‖Δ(q)‖ ≤ K/φ(q)` for all `q ≤ Q`, `Q b^l < y`. -/
theorem cell_delta_le_K_div_totient (hBT : TermFullStep1.Lit_BrunTitchmarsh_Short)
    {x y b l r a Q : ℕ} (hb : 2 ≤ b) (hrb : Nat.Coprime r b) (hQy : Q * b ^ l < y)
    (F : ℕ → ℂ) (hF : ∀ m ∈ cell x y b l r, ‖F m‖ ≤ 1)
    {q : ℕ} (hq : q ∈ Icc 1 Q) (hqb : Nat.Coprime q b) (haq : Nat.Coprime a q) :
    ‖Q11751.HighFullRepaired.Delta_Lambda F (cell x y b l r) q a‖ ≤
      (Real.log (x + y : ℕ) *
        (4 * (y : ℝ) / (((b ^ l).totient : ℝ) * Real.log ((y : ℝ) / ((Q * b ^ l : ℕ) : ℝ))) +
          2 * Q * (Nat.sqrt (x + y) * Nat.log 2 (x + y) : ℕ))) / q.totient := by
  obtain ⟨hq1, hqQ⟩ := mem_Icc.mp hq
  have hBl : 0 < b ^ l := pow_pos (by omega) l
  have hy : q * b ^ l < y := lt_of_le_of_lt (Nat.mul_le_mul_right _ hqQ) hQy
  have h := cell_delta_bound hBT hb hq1 hqb haq hrb hy F hF
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq1
  have hφQ : (q.totient : ℝ) ≤ Q := by
    exact_mod_cast (Nat.totient_le q).trans hqQ
  have hφb : (0 : ℝ) < (b ^ l).totient := by exact_mod_cast Nat.totient_pos.mpr hBl
  have hlog : 0 ≤ Real.log (x + y : ℕ) := Real.log_natCast_nonneg _
  -- logs: log(y/(Q b^l)) ≤ log(y/(q b^l)) and ≤ log(y/b^l)
  have hQ1 : 1 ≤ Q := hq1.trans hqQ
  have hLpos : 0 < Real.log ((y : ℝ) / ((Q * b ^ l : ℕ) : ℝ)) := by
    apply Real.log_pos
    rw [one_lt_div (by exact_mod_cast Nat.pos_of_ne_zero (by positivity))]
    exact_mod_cast hQy
  have hden : ∀ m : ℕ, 1 ≤ m → m ≤ Q →
      Real.log ((y : ℝ) / ((Q * b ^ l : ℕ) : ℝ)) ≤ Real.log ((y : ℝ) / ((m * b ^ l : ℕ) : ℝ)) := by
    intro m hm1 hmQ
    have hmb : (0 : ℝ) < ((m * b ^ l : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hm1 hBl
    apply Real.log_le_log
    · apply div_pos (by exact_mod_cast (show 0 < y by omega))
      exact_mod_cast Nat.mul_pos hQ1 hBl
    · apply div_le_div_of_nonneg_left (Nat.cast_nonneg _) hmb
      exact_mod_cast Nat.mul_le_mul_right _ hmQ
  set L := Real.log ((y : ℝ) / ((Q * b ^ l : ℕ) : ℝ))
  set PP : ℝ := ((Nat.sqrt (x + y) * Nat.log 2 (x + y) : ℕ) : ℝ)
  have hPP : 0 ≤ PP := Nat.cast_nonneg _
  have ht1 : 2 * (y : ℝ) / ((q.totient : ℝ) * ((b ^ l).totient : ℝ) *
      Real.log ((y : ℝ) / ((q * b ^ l : ℕ) : ℝ))) ≤ 2 * y / ((b ^ l).totient * L) / q.totient := by
    rw [div_div, mul_comm ((b ^ l).totient * L : ℝ), ← mul_assoc]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    exact mul_le_mul_of_nonneg_left (hden q hq1 hqQ) (by positivity)
  have ht2 : (q.totient : ℝ)⁻¹ * (2 * (y : ℝ) / ((1 : ℕ).totient * ((b ^ l).totient : ℝ) *
      Real.log ((y : ℝ) / ((1 * b ^ l : ℕ) : ℝ)))) ≤ 2 * y / ((b ^ l).totient * L) / q.totient := by
    rw [Nat.totient_one, Nat.cast_one, one_mul, inv_mul_eq_div]
    apply div_le_div_of_nonneg_right _ hφ.le
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    exact mul_le_mul_of_nonneg_left (hden 1 le_rfl hQ1) hφb.le
  have ht3 : 2 * PP ≤ 2 * Q * PP / q.totient := by
    rw [le_div_iff₀ hφ]; nlinarith
  refine h.trans (le_of_le_of_eq (mul_le_mul_of_nonneg_left ?_ hlog) (mul_div_assoc _ _ _).symm)
  have : 4 * (y : ℝ) / ((b ^ l).totient * L) = 2 * y / ((b ^ l).totient * L) +
      2 * y / ((b ^ l).totient * L) := by ring
  rw [this, add_div, add_div]
  linarith

/-- **Term-full Step 1 high-divisor tail on a cell.** For a well-factorable `λ` (Q11751 form)
and residues `a_q` coprime to `q`, the moduli `q ≤ Q`, `(q,b) = 1`, with `τ_{C₀}(q) > Θ` contribute
at most `K Θ⁻¹ (1 + log Q)^{4C₀²}`, `K = log(x+y) (4y/(φ(b^l) log(y/(Q b^l))) + 2Q ⌊√(x+y)⌋ log₂(x+y))`. -/
theorem termFull_step1_tail (hBT : TermFullStep1.Lit_BrunTitchmarsh_Short)
    {x y b l r Q : ℕ} (hb : 2 ≤ b) (hrb : Nat.Coprime r b) (hQy : Q * b ^ l < y)
    (F : ℕ → ℂ) (hF : ∀ m ∈ cell x y b l r, ‖F m‖ ≤ 1)
    {lam : ℕ → ℂ} {Q0 : ℝ} {C0 : ℕ} (hQ0 : 1 ≤ Q0)
    (hwf : Q11751.TermFullRepaired.IsWellFactorable lam Q0 C0) (a_q : ℕ → ℕ)
    (ha : ∀ q, Nat.Coprime (a_q q) q) {Θ : ℝ} (hΘ : 0 < Θ) :
    ‖∑ q ∈ ((Icc 1 Q).filter (fun q => Nat.Coprime q b)).filter (fun q => Θ < (T C0 q : ℝ)),
        lam q * Q11751.HighFullRepaired.Delta_Lambda F (cell x y b l r) q (a_q q)‖ ≤
      (Real.log (x + y : ℕ) *
        (4 * (y : ℝ) / (((b ^ l).totient : ℝ) * Real.log ((y : ℝ) / ((Q * b ^ l : ℕ) : ℝ))) +
          2 * Q * (Nat.sqrt (x + y) * Nat.log 2 (x + y) : ℕ))) * Θ⁻¹ *
        (1 + Real.log Q) ^ (4 * C0 ^ 2) := by
  set K := Real.log (x + y : ℕ) *
        (4 * (y : ℝ) / (((b ^ l).totient : ℝ) * Real.log ((y : ℝ) / ((Q * b ^ l : ℕ) : ℝ))) +
          2 * Q * (Nat.sqrt (x + y) * Nat.log 2 (x + y) : ℕ))
  have hBl : 0 < b ^ l := pow_pos (by omega) l
  have hK : 0 ≤ K := by
    have hlog : 0 ≤ Real.log (x + y : ℕ) := Real.log_natCast_nonneg _
    rcases Nat.eq_zero_or_pos Q with hQ0' | hQpos
    · subst hQ0'; simp [K]
    have hL : 0 < Real.log ((y : ℝ) / ((Q * b ^ l : ℕ) : ℝ)) := by
      apply Real.log_pos
      rw [one_lt_div (by exact_mod_cast Nat.mul_pos hQpos hBl)]
      exact_mod_cast hQy
    have hφb : (0 : ℝ) < (b ^ l).totient := by exact_mod_cast Nat.totient_pos.mpr hBl
    positivity
  -- extend Δ by 0 off (q,b) = 1
  set Δ : ℕ → ℂ := fun q => if Nat.Coprime q b then
    Q11751.HighFullRepaired.Delta_Lambda F (cell x y b l r) q (a_q q) else 0
  have hΔ : ∀ q ∈ Icc 1 Q, ‖Δ q‖ ≤ K / q.totient := by
    intro q hq
    simp only [Δ]
    split_ifs with hqb
    · exact cell_delta_le_K_div_totient hBT hb hrb hQy F hF hq hqb (ha q)
    · rw [norm_zero]; positivity
  have h := WfPolylogWire.wf_rankin_tail' hQ0 hwf Q hK hΘ Δ hΔ
  refine le_trans (le_of_eq ?_) h
  congr 1
  rw [filter_filter, sum_filter, sum_filter]
  refine sum_congr rfl fun q _ => ?_
  by_cases hqb : Nat.Coprime q b
  · by_cases hT : Θ < (T C0 q : ℝ) <;> simp [Δ, hqb, hT]
  · simp [Δ, hqb]

end DigitSums.H1.P1B1.TermFullCellBT

#print axioms DigitSums.H1.P1B1.TermFullCellBT.vonMangoldt_sum_le
#print axioms DigitSums.H1.P1B1.TermFullCellBT.card_proper_primePow_le
#print axioms DigitSums.H1.P1B1.TermFullCellBT.cell_delta_bound
#print axioms DigitSums.H1.P1B1.TermFullCellBT.cell_delta_le_K_div_totient
#print axioms DigitSums.H1.P1B1.TermFullCellBT.termFull_step1_tail
