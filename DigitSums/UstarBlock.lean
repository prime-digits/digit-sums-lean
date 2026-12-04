import DigitSums.UstarPrimes
import DigitSums.UstarTypeI
import DigitSums.UstarLemma9
import DigitSums.Vaaler

/-!
# Theorem U* (MU26), package U6: adapters A1–A3 and W14–W20 (Part P5)

Sources: `notes/goldbach-inventions-2026-11-24/paper3-uniform/note/sections/P5.tex` (Lemmas
`P5:L1`, `P5:L2`, `P5:L3`, Corollaries `P5:typeI`, `P5:typeII`, Proposition `P5:block`) and the
full-text expansion `notes/round4-2026-11-25/lean-ledger/ustar/W0c-L11-MR10-full.tex`, §§3–5.
Only `q = 2`.

* A1 `HypHI_of_typeI`: the type I interface `(H_I)` of `UstarPrimes` with `K_I = 15`, from
  `UstarTypeI.prop1`.
* A2 `vaalerCore`: `UstarLemma9.VaalerCore` from `Vaaler.vaalerStrong`.
* A3 `l4Explicit`: `UstarLemma9.L4Explicit` from `UstarPrimes.L4_explicit`.
* W14–W15, Lemma `P5:L1` ([MR10, Lemme 1]); W16 Lemma `P5:L2`; W17–W18 Lemma `P5:L3`;
  W19 the corollaries; W20 Proposition `P5:block`, i.e. `BlockFromInterfaces`.

Status: Lean-checked (kernel); statement fidelity not yet refereed.
-/

namespace DigitSums.UstarBlock

open Finset Real DigitSums DigitSums.UstarDefs DigitSums.UstarTools DigitSums.UstarPrimes
open ArithmeticFunction ComplexConjugate

/-! ## A1. `(H_I)` from Proposition 1* (`UstarTypeI.prop1`) -/

/-- `M ≤ (MN)^{0.3}` and `1 ≤ M` give `M² ≤ N` (`M^{10} ≤ (MN)^3`, so `M^7 ≤ N^3`). -/
theorem sq_le_of_le_rpow {M N : ℝ} (hM : 1 ≤ M) (hMN : M ≤ N) (h : M ≤ (M * N) ^ (0.3 : ℝ)) :
    M ^ 2 ≤ N := by
  have hM0 : 0 < M := by linarith
  have hN0 : 0 < N := by linarith
  have h10 : M ^ 10 ≤ (M * N) ^ 3 := by
    have := pow_le_pow_left₀ hM0.le h 10
    rwa [← Real.rpow_natCast ((M * N) ^ (0.3 : ℝ)), ← Real.rpow_mul (by positivity),
      show (0.3 : ℝ) * ((10 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at this
  by_contra hlt
  push Not at hlt
  have h3 : N ^ 3 < (M ^ 2) ^ 3 := pow_lt_pow_left₀ hlt hN0.le (by norm_num)
  have h7 : M ^ 6 ≤ M ^ 7 := pow_le_pow_right₀ hM (by norm_num)
  have : M ^ 10 ≤ M ^ 3 * N ^ 3 := by rw [← mul_pow]; exact h10
  have : M ^ 10 < M ^ 3 * M ^ 7 := by
    calc M ^ 10 ≤ M ^ 3 * N ^ 3 := this
      _ < M ^ 3 * (M ^ 2) ^ 3 := by gcongr
      _ = M ^ 3 * M ^ 6 := by ring
      _ ≤ M ^ 3 * M ^ 7 := by gcongr
  nlinarith [pow_pos hM0 10, show M ^ 3 * M ^ 7 = M ^ 10 by ring]

/-- **Adapter A1.** The type I interface `(H_I)` (`UstarPrimes.HypHI`, MU26 §`P5:inputs`) holds
with `K_I = 15`. Paper: MU26 Part P3, Proposition 1* (via `UstarTypeI.prop1`, which needs
`M² ≤ N`; this follows from `M ≤ (MN)^{0.3}`). The interval `I_m` is replaced by
`I_m ∩ (0, ∞)` to drop the term `n = 0` that `prop1`'s sum (over `0 ≤ n ≤ MN`) contains and
`(H_I)` (over `n ≥ 1`) does not. Fully covered. -/
theorem HypHI_15 : HypHI 15 := by
  intro C hC γ hγ f hf hc hF M N hM hMN h03 I hIc hIs ϑ
  have hM2 := sq_le_of_le_rpow hM hMN h03
  set I' : ℕ → Set ℝ := fun m => I m ∩ Set.Ioi 0 with hI'
  have hIc' : ∀ m ∈ dyad M, (I' m).OrdConnected := fun m _ =>
    Set.OrdConnected.inter (hIc m) Set.ordConnected_Ioi
  have hIs' : ∀ m ∈ dyad M, I' m ⊆ Set.Icc 0 (M * N) := fun m _ =>
    Set.inter_subset_left.trans (hIs m)
  have h := UstarTypeI.prop1 hC hγ hf hc hF hM hMN hM2 I' hIc' hIs' ϑ
  refine le_trans (le_of_eq ?_) h
  unfold UstarTypeI.SI UstarTypeI.Tm
  refine sum_congr rfl (fun m hm => ?_)
  have hm1 : 1 ≤ m := UstarTypeI.one_le_of_mem_dyad (by linarith) hm
  congr 1
  refine sum_congr ?_ (fun _ _ => rfl)
  ext n
  simp only [mem_filter, mem_Icc, mem_range, hI', Set.mem_inter_iff, Set.mem_Ioi]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨by omega, h3, ?_⟩
    have : 1 ≤ m * n := Nat.one_le_iff_ne_zero.2 (by positivity)
    exact_mod_cast this
  · rintro ⟨h1, h3, h4⟩
    refine ⟨⟨?_, by omega⟩, h3⟩
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0; simp at h4
    · exact h0

/-! ## A2. `VaalerCore` from `Vaaler.vaalerStrong` -/

/-- **Adapter A2.** `UstarLemma9.VaalerCore` (MR15 Lemma 1 in the form (V1)–(V2) of W0b) holds:
it is `Vaaler.vaalerStrong` with `UstarDefs.chi α x = 1_{{x}<α}` (`chi_eq`, `0 ≤ α < 1`) and
`|χ - Re A| ≤ ‖χ - A‖` for real-valued `A`. Fully covered (no hypothesis). -/
theorem vaalerCore : UstarLemma9.VaalerCore := by
  intro α h0 h1 H hH
  obtain ⟨a, b, ha0, hb0, ha, hb, -, hsupp, hx⟩ := Vaaler.vaalerStrong α h0 h1.le H hH
  refine ⟨a, b, ha0, ?_, ha, hb, hsupp, fun x => (hx x).1, fun x => (hx x).2.1, fun x => ?_⟩
  · rw [hb0]; push_cast; rfl
  · obtain ⟨-, -, h3⟩ := hx x
    rw [chi_eq h0 h1]
    refine le_trans ?_ h3
    have := Complex.abs_re_le_norm
      (((if Int.fract x < α then 1 else 0 : ℝ) : ℂ) -
        ∑ h ∈ Icc (-(H : ℤ)) H, a h * ee (h * x))
    rwa [Complex.sub_re, Complex.ofReal_re] at this

/-! ## A3. `L4Explicit` from `UstarPrimes.L4_explicit` -/

/-- **Adapter A3.** `UstarLemma9.L4Explicit` ([MR15, Lemma 4] for an arbitrary block of `m`
consecutive integers) from `UstarPrimes.L4_explicit` (the block `0 ≤ n < m`), by the shift
`n = n₀ + k`, `an + b = ak + (an₀ + b)`. Fully covered. -/
theorem l4Explicit : UstarLemma9.L4Explicit := by
  intro a m hm b U _ n₀
  have h := (UstarPrimes.L4_explicit a hm (a * n₀ + b) U)
  refine le_trans (le_of_eq ?_) (h.1.trans h.2)
  have hI : Ico n₀ (n₀ + m) = (range m).image (fun k : ℕ => n₀ + (k : ℤ)) := by
    ext n; simp only [mem_Ico, mem_image, mem_range]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨(n - n₀).toNat, by omega, by omega⟩
    · rintro ⟨k, hk, rfl⟩; omega
  rw [hI, sum_image (fun i _ j _ h => by simpa using h)]
  refine sum_congr rfl (fun k _ => ?_)
  congr 1; push_cast; ring

/-- Lemma 9* and its uses are now unconditional: `VaalerCore` and `L4Explicit` both hold. -/
theorem lemma9_inputs : UstarLemma9.VaalerCore ∧ UstarLemma9.L4Explicit :=
  ⟨vaalerCore, l4Explicit⟩

/-! ## W14–W15. Lemma `P5:L1` ([MR10, Lemme 1]) -/

section Lemma1

open scoped ArithmeticFunction.zeta ArithmeticFunction.Moebius

/-- Hypothesis `(I_x)` of Lemma `P5:L1`: for every real `1 ≤ M ≤ x^{0.3}` and every choice
`t_m ∈ [x/(2m), x/m]` (`M/2 < m ≤ M`), `Σ_{M/2<m≤M} |Σ_{t_m<n≤x/m} g(mn)| ≤ U`. (The note's
`max_t` is the supremum over the choices; the inner sum depends only on `⌊t_m⌋`.) -/
def HypT1 (g : ℕ → ℂ) (x U : ℝ) : Prop :=
  ∀ M : ℝ, 1 ≤ M → M ≤ x ^ (0.3 : ℝ) → ∀ t : ℕ → ℝ,
    (∀ m ∈ dyad M, x / (2 * m) ≤ t m ∧ t m ≤ x / m) →
    ∑ m ∈ dyad M, ‖∑ n ∈ Ioc ⌊t m⌋₊ ⌊x / m⌋₊, g (m * n)‖ ≤ U

/-- Hypothesis `(II_x)` of Lemma `P5:L1`: for every real `x^{0.3} ≤ M ≤ x^{0.7}` and all complex
`|a_m|, |b_n| ≤ 1`, `|Σ_{M/2<m≤M} Σ_{x/(2m)<n≤x/m} a_m b_n g(mn)| ≤ U`. -/
def HypT2 (g : ℕ → ℂ) (x U : ℝ) : Prop :=
  ∀ M : ℝ, x ^ (0.3 : ℝ) ≤ M → M ≤ x ^ (0.7 : ℝ) → ∀ a b : ℕ → ℂ, (∀ m, ‖a m‖ ≤ 1) →
    (∀ n, ‖b n‖ ≤ 1) → ‖∑ m ∈ dyad M, ∑ n ∈ dyad (x / m), a m * b n * g (m * n)‖ ≤ U

theorem dyad_eq_empty {M : ℝ} (hM : M < 1) : dyad M = ∅ := by
  unfold dyad
  apply Finset.Ioc_eq_empty
  have : ⌊M⌋₊ = 0 := Nat.floor_eq_zero.2 hM
  omega

theorem pos_of_mem_dyad {M : ℝ} (hM : 0 ≤ M) {m : ℕ} (hm : m ∈ dyad M) : (0 : ℝ) < m := by
  have := ((mem_dyad hM m).1 hm).1
  have : (0 : ℝ) ≤ M / 2 := by positivity
  linarith

/-- Two sums agree when every non-zero term lies in both index sets. -/
theorem sum_congr_support {β : Type*} [AddCommMonoid β] {s t : Finset ℕ} (F : ℕ → β)
    (h : ∀ m, F m ≠ 0 → m ∈ s ∧ m ∈ t) : ∑ m ∈ s, F m = ∑ m ∈ t, F m := by
  have h1 : ∑ m ∈ s ∩ t, F m = ∑ m ∈ s, F m :=
    sum_subset inter_subset_left (fun m hm hmn => by
      by_contra hne; exact hmn (mem_inter.2 ⟨hm, (h m hne).2⟩))
  have h2 : ∑ m ∈ s ∩ t, F m = ∑ m ∈ t, F m :=
    sum_subset inter_subset_right (fun m hm hmn => by
      by_contra hne; exact hmn (mem_inter.2 ⟨(h m hne).1, hm⟩))
  rw [← h1, h2]

/-- The dyadic blocks below `B`: `(B/2^k, B] = ⋃_{i<k} (B/2^{i+1}, B/2^i]`. -/
theorem sum_blocks {β : Type*} [AddCommMonoid β] (B : ℝ) (k : ℕ) (F : ℕ → β) :
    ∑ m ∈ Ioc ⌊B / 2 ^ k⌋₊ ⌊B⌋₊, F m = ∑ i ∈ range k, ∑ m ∈ dyad (B / 2 ^ i), F m := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hd : dyad (B / 2 ^ k) = Ioc ⌊B / 2 ^ (k + 1)⌋₊ ⌊B / 2 ^ k⌋₊ := by
      unfold dyad; congr 2; rw [pow_succ]; ring
    have hmono : ⌊B / 2 ^ (k + 1)⌋₊ ≤ ⌊B / 2 ^ k⌋₊ := by
      rcases le_or_gt 0 B with hB | hB
      · apply Nat.floor_le_floor
        rw [pow_succ]; exact div_le_div_of_nonneg_left hB (by positivity) (by
          have : (0 : ℝ) < 2 ^ k := by positivity
          linarith)
      · have h1 : B / 2 ^ (k + 1) < 1 := lt_of_le_of_lt
          (div_nonpos_of_nonpos_of_nonneg hB.le (by positivity)) one_pos
        rw [Nat.floor_eq_zero.2 h1]; exact Nat.zero_le _
    have hmono2 : ⌊B / 2 ^ k⌋₊ ≤ ⌊B⌋₊ := by
      rcases le_or_gt 0 B with hB | hB
      · exact Nat.floor_le_floor (div_le_self hB (one_le_pow₀ (by norm_num)))
      · rw [Nat.floor_eq_zero.2 (show B / 2 ^ k < 1 from lt_of_le_of_lt
            (div_nonpos_of_nonpos_of_nonneg hB.le (by positivity)) one_pos)]; exact Nat.zero_le _
    rw [sum_range_succ, ← ih, hd, ← sum_Ioc_consecutive _ hmono hmono2, add_comm]

/-- A phase choice: `Σ c_m |F_m| = |Σ a_m F_m|` with `|a_m| ≤ c_m ≤ 1`. -/
theorem phase (s : Finset ℕ) (c : ℕ → ℝ) (hc0 : ∀ m, 0 ≤ c m) (hc1 : ∀ m, c m ≤ 1)
    (F : ℕ → ℂ) : ∃ a : ℕ → ℂ, (∀ m, ‖a m‖ ≤ 1) ∧
      ∑ m ∈ s, c m * ‖F m‖ = ‖∑ m ∈ s, a m * F m‖ := by
  refine ⟨fun m => (c m : ℂ) * (if F m = 0 then 0 else conj (F m) / (‖F m‖ : ℂ)), ?_, ?_⟩
  · intro m
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hc0 m)]
    split_ifs with h
    · simp
    · rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs, abs_norm,
        div_self (norm_ne_zero_iff.2 h), mul_one]
      exact hc1 m
  · have hterm : ∀ m ∈ s, (c m : ℂ) * (if F m = 0 then 0 else conj (F m) / (‖F m‖ : ℂ)) * F m =
        ((c m * ‖F m‖ : ℝ) : ℂ) := by
      intro m _
      split_ifs with h
      · simp [h]
      · have hn : (‖F m‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 h
        rw [mul_assoc, div_mul_eq_mul_div, Complex.conj_mul']
        push_cast; field_simp
    rw [sum_congr rfl hterm, ← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sum_nonneg (fun m _ => mul_nonneg (hc0 m) (norm_nonneg _)))]

/-- `Σ_{(m,n) : x/2 < mn ≤ x} F = Σ_{1 ≤ m ≤ x} Σ_{x/(2m) < n ≤ x/m} F`. -/
theorem sum_pairs_eq {x : ℝ} (hx : 0 < x) (F : ℕ × ℕ → ℂ) :
    ∑ p ∈ pairs x, F p = ∑ m ∈ Icc 1 ⌊x⌋₊, ∑ n ∈ dyad (x / m), F (m, n) := by
  classical
  unfold pairs
  rw [sum_filter, sum_product]
  refine sum_congr rfl (fun m hm => ?_)
  rw [← sum_filter]
  refine sum_congr ?_ (fun _ _ => rfl)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (mem_Icc.1 hm).1
  have hm0 : (0 : ℝ) < m := by linarith
  ext n
  rw [mem_filter, mem_Icc, mem_dyad hx.le, mem_dyad (by positivity)]
  push_cast
  have e1 : x / m / 2 < n ↔ x / 2 < m * n := by
    rw [div_div, div_lt_iff₀ (by positivity), div_lt_iff₀ (by norm_num)]; constructor <;> intro h <;> linarith
  have e2 : (n : ℝ) ≤ x / m ↔ m * n ≤ x := by
    rw [le_div_iff₀ hm0, mul_comm]
  rw [e1, e2]
  constructor
  · rintro ⟨-, h1, h2⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    have hn0 : (0 : ℝ) < n := by
      by_contra hc; push Not at hc
      have : (m : ℝ) * n ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hm0.le hc
      linarith
    have hn1 : 1 ≤ n := by exact_mod_cast (show (0 : ℕ) < n by exact_mod_cast hn0)
    refine ⟨⟨hn1, Nat.le_floor (by nlinarith)⟩, h1, h2⟩

/-- Vaughan's identity in the form `Λ = F + G*log - (G*F)*1 + (μ-G)*((Λ-F)*1)`. -/
theorem vaughan_identity' (F G : ArithmeticFunction ℝ) :
    (Λ : ArithmeticFunction ℝ) = F + G * ArithmeticFunction.log - (G * F) * (ζ : ArithmeticFunction ℝ) +
      ((μ : ArithmeticFunction ℝ) - G) * ((Λ - F) * (ζ : ArithmeticFunction ℝ)) := by
  have := vaughan_identity F G
  linear_combination this

theorem zeta_apply_pos {n : ℕ} (hn : n ≠ 0) : ((ζ : ArithmeticFunction ℝ) n) = 1 := by
  rw [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply]; simp [hn]

/-- The split `Σ_{x/2<n≤x} Λ(n) g(n) = S₁ - S₂ + S₃` as three sums over `x/2 < mn ≤ x`. -/
theorem vaughan_pairs (g : ℕ → ℂ) {x u : ℝ} (hux : u ≤ x / 2) :
    ∑ n ∈ dyad x, (Λ n : ℂ) * g n =
      ∑ p ∈ pairs x, ((Gcut u p.1 * Real.log p.2 : ℝ) : ℂ) * g (p.1 * p.2) -
      ∑ p ∈ pairs x, (((Gcut u * Fcut u) p.1 : ℝ) : ℂ) * g (p.1 * p.2) +
      ∑ p ∈ pairs x, ((((μ : ArithmeticFunction ℝ) - Gcut u) p.1 *
        ((Λ - Fcut u) * (ζ : ArithmeticFunction ℝ)) p.2 : ℝ) : ℂ) * g (p.1 * p.2) := by
  have hcoef : ∀ n ∈ dyad x, (Λ n : ℂ) * g n =
      (((Gcut u * ArithmeticFunction.log) n : ℝ) : ℂ) * g n -
        ((((Gcut u * Fcut u) * (ζ : ArithmeticFunction ℝ)) n : ℝ) : ℂ) * g n +
        ((((μ : ArithmeticFunction ℝ) - Gcut u) *
          ((Λ - Fcut u) * (ζ : ArithmeticFunction ℝ))) n : ℝ) * g n := by
    intro n hn
    have h := congrArg (fun A : ArithmeticFunction ℝ => A n) (vaughan_identity' (Fcut u) (Gcut u))
    simp only [add_apply, sub_apply] at h
    have hx1 : 1 ≤ x := by
      have := mem_dyad_bounds hn
      exact (Nat.one_le_floor_iff x).1 (by omega)
    have hF : Fcut u n = 0 := by
      have := ((mem_dyad (by linarith) n).1 hn).1
      rw [Fcut_apply]; split_ifs with hnu
      · exfalso; linarith
      · rfl
    rw [hF, zero_add] at h
    rw [h]; push_cast; ring
  rw [sum_congr rfl hcoef, sum_add_distrib, sum_sub_distrib, sum_dyad_mul, sum_dyad_mul,
    sum_dyad_mul]
  have hz : ∀ p ∈ pairs x, ((ζ : ArithmeticFunction ℝ) p.2) = 1 := by
    intro p hp
    simp only [pairs, mem_filter, mem_product, mem_Icc] at hp
    exact zeta_apply_pos (by omega)
  congr 1
  congr 1
  · refine sum_congr rfl (fun p _ => ?_)
    rw [ArithmeticFunction.log_apply]; push_cast; ring
  · refine sum_congr rfl (fun p hp => ?_)
    rw [hz p hp]; push_cast; ring
  · refine sum_congr rfl (fun p _ => ?_)
    push_cast; ring

/-- `log n = Σ_{1 ≤ j < n} log(1 + 1/j)` (written `log(j+1) - log j`). -/
theorem log_tele (n : ℕ) :
    Real.log n = ∑ j ∈ Ico 1 n, (Real.log ((j : ℝ) + 1) - Real.log j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp
    · rw [sum_Ico_succ_top (by omega), ← ih]; push_cast; ring

/-- The discrete form of `log n = ∫_1^n dt/t` exchanged with the sum over `n` (W0c Step 4). -/
theorem log_exch (G : ℕ → ℂ) (a N X : ℕ) (hNX : N ≤ X) :
    ∑ n ∈ Ioc a N, (Real.log n : ℂ) * G n =
      ∑ j ∈ Ico 1 X, ((Real.log ((j : ℝ) + 1) - Real.log j : ℝ) : ℂ) *
        ∑ n ∈ Ioc (max a j) N, G n := by
  have h1 : ∀ n ∈ Ioc a N, (Real.log n : ℂ) * G n =
      ∑ j ∈ Ico 1 n, ((Real.log ((j : ℝ) + 1) - Real.log j : ℝ) : ℂ) * G n := by
    intro n _; rw [log_tele n, Complex.ofReal_sum, sum_mul]
  rw [sum_congr rfl h1]
  simp_rw [mul_sum]
  refine sum_comm' (fun n j => ?_)
  simp only [mem_Ioc, mem_Ico, max_lt_iff]
  omega

/-- The choice of `t` at the step `j`: `t = max(j, x/(2m))` if `j ≤ x/m`, else `x/m`. -/
noncomputable def tj (x : ℝ) (j m : ℕ) : ℝ :=
  if (j : ℝ) ≤ x / m then max (j : ℝ) (x / (2 * m)) else x / m

theorem tj_mem {x : ℝ} (hx : 0 ≤ x) (j : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    x / (2 * m) ≤ tj x j m ∧ tj x j m ≤ x / m := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have h2 : x / (2 * m) ≤ x / m := div_le_div_of_nonneg_left hx hm0 (by linarith)
  unfold tj; split_ifs with h
  · exact ⟨le_max_right _ _, max_le h h2⟩
  · exact ⟨h2, le_rfl⟩

theorem Ioc_tj {x : ℝ} (hx : 0 ≤ x) (j : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    Ioc (max ⌊x / m / 2⌋₊ j) ⌊x / m⌋₊ = Ioc ⌊tj x j m⌋₊ ⌊x / m⌋₊ := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  unfold tj; split_ifs with h
  · rw [Monotone.map_max Nat.floor_mono, Nat.floor_natCast, max_comm,
      show x / (2 * m) = x / m / 2 by ring]
  · push Not at h
    have : ⌊x / m⌋₊ < j := by
      have := Nat.floor_le (show 0 ≤ x / m by positivity)
      exact_mod_cast (show ((⌊x / m⌋₊ : ℕ) : ℝ) < j by linarith)
    rw [Ioc_eq_empty (by omega), Ioc_self]

theorem Mexp_le_logb {y : ℝ} (hy : 1 ≤ y) : (Mexp y : ℝ) ≤ Real.logb 2 y + 1 := by
  have h := (Mexp_spec hy).1
  have hM := one_le_Mexp y
  have : ((Mexp y - 1 : ℕ) : ℝ) ≤ Real.logb 2 y := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith), Real.rpow_natCast]; exact h
  rw [Nat.cast_sub hM] at this; push_cast at this; linarith

theorem lt_two_pow_Mexp {y : ℝ} (hy : 1 ≤ y) : y / 2 ^ Mexp y < 1 := by
  rw [div_lt_one (by positivity)]; exact (Mexp_spec hy).2

/-- `(I_x)` summed over the `Mexp B` blocks covering `[1, B]`, `B ≤ x^{0.3}`. -/
theorem T1_blocks {g : ℕ → ℂ} {x U : ℝ} (hx : 0 ≤ x) (hU : 0 ≤ U) (hT1 : HypT1 g x U) {B : ℝ}
    (hB1 : 1 ≤ B) (hBx : B ≤ x ^ (0.3 : ℝ)) (t : ℕ → ℝ)
    (ht : ∀ m, 1 ≤ m → x / (2 * m) ≤ t m ∧ t m ≤ x / m) :
    ∑ m ∈ Ioc 0 ⌊B⌋₊, ‖∑ n ∈ Ioc ⌊t m⌋₊ ⌊x / m⌋₊, g (m * n)‖ ≤ Mexp B * U := by
  have h0 : ⌊B / 2 ^ Mexp B⌋₊ = 0 := Nat.floor_eq_zero.2 (lt_two_pow_Mexp hB1)
  rw [← h0, sum_blocks]
  calc _ ≤ ∑ i ∈ range (Mexp B), U := sum_le_sum (fun i _ => by
          rcases lt_or_ge (B / 2 ^ i) 1 with hlt | hge
          · rw [dyad_eq_empty hlt, sum_empty]; exact hU
          · refine hT1 _ hge ((div_le_self (by linarith) (one_le_pow₀ (by norm_num))).trans hBx)
              t (fun m hm => ht m (UstarTypeI.one_le_of_mem_dyad (by positivity) hm)))
    _ = Mexp B * U := by rw [sum_const, card_range, nsmul_eq_mul]

theorem abs_Gcut_le (u : ℝ) (m : ℕ) : |Gcut u m| ≤ if (m : ℝ) ≤ u then 1 else 0 := by
  rw [Gcut_apply]; split_ifs
  · exact_mod_cast abs_moebius_le_one
  · simp

/-- **Bound for `S₁`** (W0c Step 4): `|S₁| ≤ log x · J · U` with `J = Mexp(x^{0.3})`
(`2^{J-1} ≤ x^{0.3} < 2^J`). -/
theorem S1_bound (g : ℕ → ℂ) {x U : ℝ} (hx : 1 ≤ x) (hU : 0 ≤ U) (hT1 : HypT1 g x U) :
    ‖∑ p ∈ pairs x, ((Gcut (x ^ (0.3 : ℝ)) p.1 * Real.log p.2 : ℝ) : ℂ) * g (p.1 * p.2)‖ ≤
      Real.log x * Mexp (x ^ (0.3 : ℝ)) * U := by
  set u := x ^ (0.3 : ℝ) with hu
  have hx0 : 0 < x := by linarith
  have hu1 : 1 ≤ u := Real.one_le_rpow hx (by norm_num)
  have hux : u ≤ x := by
    calc u ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
      _ = x := Real.rpow_one x
  set w : ℕ → ℝ := fun j => Real.log ((j : ℝ) + 1) - Real.log j with hw
  have hw0 : ∀ j ∈ Ico 1 ⌊x⌋₊, 0 ≤ w j := by
    intro j hj
    have : (1 : ℝ) ≤ j := by exact_mod_cast (mem_Ico.1 hj).1
    simp only [hw, sub_nonneg]
    exact Real.log_le_log (by linarith) (by linarith)
  have hwsum : ∑ j ∈ Ico 1 ⌊x⌋₊, w j = Real.log ⌊x⌋₊ := (log_tele _).symm
  set Bj : ℕ → ℕ → ℂ := fun j m => ∑ n ∈ Ioc ⌊tj x j m⌋₊ ⌊x / m⌋₊, g (m * n) with hBj
  -- the inner sum
  have hA : ∀ m, 1 ≤ m → m ≤ ⌊x⌋₊ → ∑ n ∈ dyad (x / m), (Real.log n : ℂ) * g (m * n) =
      ∑ j ∈ Ico 1 ⌊x⌋₊, (w j : ℂ) * Bj j m := by
    intro m hm hmx
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
    have hN : ⌊x / m⌋₊ ≤ ⌊x⌋₊ := Nat.floor_le_floor (div_le_self hx0.le (by exact_mod_cast hm))
    unfold dyad
    rw [log_exch (fun n => g (m * n)) _ _ _ hN]
    refine sum_congr rfl (fun j _ => ?_)
    rw [Ioc_tj hx0.le j hm]
  rw [sum_pairs_eq hx0]
  have step1 : ∀ m ∈ Icc 1 ⌊x⌋₊,
      ‖∑ n ∈ dyad (x / m), (((Gcut u m * Real.log n : ℝ) : ℂ) * g (m * n))‖ ≤
        if (m : ℝ) ≤ u then ∑ j ∈ Ico 1 ⌊x⌋₊, w j * ‖Bj j m‖ else 0 := by
    intro m hm
    obtain ⟨hm1, hmx⟩ := mem_Icc.1 hm
    have e : ∑ n ∈ dyad (x / m), (((Gcut u m * Real.log n : ℝ) : ℂ) * g (m * n)) =
        (Gcut u m : ℂ) * ∑ n ∈ dyad (x / m), (Real.log n : ℂ) * g (m * n) := by
      rw [mul_sum]; refine sum_congr rfl (fun n _ => ?_); push_cast; ring
    rw [e, hA m hm1 hmx, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hG := abs_Gcut_le u m
    have hS : ‖∑ j ∈ Ico 1 ⌊x⌋₊, (w j : ℂ) * Bj j m‖ ≤ ∑ j ∈ Ico 1 ⌊x⌋₊, w j * ‖Bj j m‖ := by
      refine (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl (fun j hj => ?_)))
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw0 j hj)]
    have hS0 : 0 ≤ ∑ j ∈ Ico 1 ⌊x⌋₊, w j * ‖Bj j m‖ :=
      sum_nonneg (fun j hj => mul_nonneg (hw0 j hj) (norm_nonneg _))
    split_ifs at hG ⊢ with h
    · calc _ ≤ 1 * ‖∑ j ∈ Ico 1 ⌊x⌋₊, (w j : ℂ) * Bj j m‖ := by gcongr
        _ ≤ _ := by rw [one_mul]; exact hS
    · have : |Gcut u m| = 0 := le_antisymm hG (abs_nonneg _)
      rw [this, zero_mul]
  refine (norm_sum_le _ _).trans ((sum_le_sum step1).trans ?_)
  have hsupp : ∑ m ∈ Icc 1 ⌊x⌋₊, (if (m : ℝ) ≤ u then ∑ j ∈ Ico 1 ⌊x⌋₊, w j * ‖Bj j m‖ else 0) =
      ∑ m ∈ Ioc 0 ⌊u⌋₊, ∑ j ∈ Ico 1 ⌊x⌋₊, w j * ‖Bj j m‖ := by
    rw [← sum_filter]
    refine sum_congr ?_ (fun _ _ => rfl)
    ext m
    simp only [mem_filter, mem_Icc, mem_Ioc]
    constructor
    · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, Nat.le_floor h2⟩
    · rintro ⟨h1, h2⟩
      have h3 : (m : ℝ) ≤ u := (Nat.le_floor_iff (by linarith)).1 h2
      exact ⟨⟨h1, Nat.le_floor (h3.trans hux)⟩, h3⟩
  rw [hsupp, sum_comm]
  have hinner : ∀ j ∈ Ico 1 ⌊x⌋₊, ∑ m ∈ Ioc 0 ⌊u⌋₊, w j * ‖Bj j m‖ ≤ w j * (Mexp u * U) := by
    intro j hj
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (T1_blocks hx0.le hU hT1 hu1 le_rfl (fun m => tj x j m)
      (fun m hm => tj_mem hx0.le j hm)) (hw0 j hj)
  refine (sum_le_sum hinner).trans ?_
  rw [← sum_mul, hwsum]
  have hl : Real.log ⌊x⌋₊ ≤ Real.log x :=
    Real.log_le_log (by exact_mod_cast Nat.floor_pos.2 hx) (Nat.floor_le hx0.le)
  have : 0 ≤ (Mexp u : ℝ) * U := by positivity
  nlinarith

/-- One half of the exchange identity is a sum of the form `(II_x)` with the variables exchanged. -/
theorem exch_piece {g : ℕ → ℂ} {x U : ℝ} (hT2 : HypT2 g x U) {N0 : ℝ}
    (h1 : x ^ (0.3 : ℝ) ≤ N0) (h2 : N0 ≤ x ^ (0.7 : ℝ)) (α β : ℕ → ℂ)
    (hα : ∀ m, ‖α m‖ ≤ 1) (hβ : ∀ n, ‖β n‖ ≤ 1) :
    ‖∑ n ∈ dyad N0, β n * ∑ m ∈ dyad (x / n), α m * g (m * n)‖ ≤ U := by
  have := hT2 N0 h1 h2 β α hβ hα
  refine le_trans (le_of_eq ?_) this
  congr 1
  refine sum_congr rfl (fun n _ => ?_)
  rw [mul_sum]
  refine sum_congr rfl (fun m _ => ?_)
  rw [mul_comm m n]; ring

theorem norm_ite_le (P : Prop) [Decidable P] (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ‖(if P then z else 0)‖ ≤ 1 := by
  split_ifs
  · exact hz
  · simp

/-- The exchange bound `(P5:exch-bound)`: `≤ 2U` when `x^{0.3} ≤ x/M` and `2x/M ≤ x^{0.7}`. -/
theorem exch_bound {g : ℕ → ℂ} {x U M : ℝ} (hx : 0 < x) (hM : 0 < M) (hT2 : HypT2 g x U)
    (h0 : x ^ (0.3 : ℝ) ≤ x / M) (h1 : 2 * x / M ≤ x ^ (0.7 : ℝ)) (α β : ℕ → ℂ)
    (hα : ∀ m, ‖α m‖ ≤ 1) (hβ : ∀ n, ‖β n‖ ≤ 1) :
    ‖∑ m ∈ dyad M, α m * ∑ n ∈ dyad (x / m), β n * g (m * n)‖ ≤ 2 * U := by
  rw [exch_identity g hx hM α β]
  have hle : x / M ≤ 2 * x / M := by
    rw [mul_div_assoc]; have : 0 ≤ x / M := by positivity
    linarith
  have hα' : ∀ m, ‖(if m ∈ dyad M then α m else 0)‖ ≤ 1 := fun m => norm_ite_le _ _ (hα m)
  refine (norm_add_le _ _).trans ?_
  have e1 := exch_piece hT2 h0 (hle.trans h1) _ β hα' hβ
  have e2 := exch_piece hT2 (h0.trans hle) h1 _ β hα' hβ
  linarith

theorem rpow_le_of_le {x : ℝ} (hx : 1 ≤ x) {a b : ℝ} (h : a ≤ b) : x ^ a ≤ x ^ b :=
  Real.rpow_le_rpow_of_exponent_le hx h

theorem two_le_rpow_tenth {x : ℝ} (hx : (2 : ℝ) ^ (10 : ℕ) ≤ x) : 2 ≤ x ^ (0.1 : ℝ) := by
  have h := Real.rpow_le_rpow (by positivity) hx (show (0 : ℝ) ≤ 0.1 by norm_num)
  rwa [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
    show ((10 : ℕ) : ℝ) * 0.1 = 1 by norm_num, Real.rpow_one] at h

/-- `|(G * F)(m)| ≤ 0.6 log x` and `= 0` for `m > x^{0.6}` (`u = x^{0.3}`). -/
theorem abs_GF_le {x : ℝ} (hx : 1 ≤ x) (m : ℕ) :
    |(Gcut (x ^ (0.3 : ℝ)) * Fcut (x ^ (0.3 : ℝ))) m| ≤
      if (m : ℝ) ≤ x ^ (0.6 : ℝ) then 0.6 * Real.log x else 0 := by
  have hx0 : 0 < x := by linarith
  set u := x ^ (0.3 : ℝ)
  have hu0 : 0 < u := by positivity
  have huu : u * u = x ^ (0.6 : ℝ) := by
    rw [← Real.rpow_add hx0]; norm_num
  rw [ArithmeticFunction.mul_apply]
  split_ifs with h
  · calc |∑ q ∈ m.divisorsAntidiagonal, Gcut u q.1 * Fcut u q.2|
        ≤ ∑ q ∈ m.divisorsAntidiagonal, |Gcut u q.1 * Fcut u q.2| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ q ∈ m.divisorsAntidiagonal, Λ q.2 := sum_le_sum (fun q _ => by
          rw [abs_mul]
          have hG := abs_Gcut_le u q.1
          have hG1 : |Gcut u q.1| ≤ 1 := by split_ifs at hG <;> linarith
          have hF : |Fcut u q.2| ≤ Λ q.2 := by
            rw [Fcut_apply]; split_ifs
            · rw [abs_of_nonneg vonMangoldt_nonneg]
            · simp [vonMangoldt_nonneg]
          calc |Gcut u q.1| * |Fcut u q.2| ≤ 1 * Λ q.2 :=
                mul_le_mul hG1 hF (abs_nonneg _) zero_le_one
            _ = Λ q.2 := one_mul _)
      _ = Real.log m := by
          rw [Nat.sum_divisorsAntidiagonal' (fun _ b => Λ b), vonMangoldt_sum]
      _ ≤ 0.6 * Real.log x := by
          rcases Nat.eq_zero_or_pos m with h0 | h0
          · subst h0; simp; nlinarith [Real.log_nonneg hx]
          · have : Real.log m ≤ Real.log (x ^ (0.6 : ℝ)) :=
              Real.log_le_log (by exact_mod_cast h0) h
            rwa [Real.log_rpow hx0] at this
  · push Not at h
    rw [sum_eq_zero, abs_zero]
    intro q hq
    have hq' := Nat.mem_divisorsAntidiagonal.1 hq
    rw [Gcut_apply, Fcut_apply]
    split_ifs with h1 h2
    · exfalso
      have : (m : ℝ) ≤ u * u := by
        rw [← hq'.1]; push_cast
        exact mul_le_mul h1 h2 (by positivity) hu0.le
      linarith
    · simp
    · simp
    · simp

/-- **Bound for `S₂`** (W0c Step 5): `|S₂| ≤ 0.6 log x · (I + 2I') U` with `I = Mexp(x^{1/2})`,
`I' = Mexp(x^{0.1})`. -/
theorem S2_bound (g : ℕ → ℂ) {x U : ℝ} (hx : (2 : ℝ) ^ (10 : ℕ) ≤ x) (hU : 0 ≤ U)
    (hT1 : HypT1 g x U) (hT2 : HypT2 g x U) :
    ‖∑ p ∈ pairs x, (((Gcut (x ^ (0.3 : ℝ)) * Fcut (x ^ (0.3 : ℝ))) p.1 : ℝ) : ℂ) *
        g (p.1 * p.2)‖ ≤
      0.6 * Real.log x * ((Mexp (x ^ (0.5 : ℝ)) + 2 * Mexp (x ^ (0.1 : ℝ))) * U) := by
  have hx1 : 1 ≤ x := le_trans (by norm_num) hx
  have hx0 : 0 < x := by linarith
  have hL : 0 ≤ Real.log x := Real.log_nonneg hx1
  have radd : ∀ a b : ℝ, x ^ a * x ^ b = x ^ (a + b) := fun a b => (Real.rpow_add hx0 a b).symm
  set u := x ^ (0.3 : ℝ) with hu
  set B := x ^ (0.5 : ℝ) with hB
  set I := Mexp B with hI
  set I' := Mexp (x ^ (0.1 : ℝ)) with hI'
  set B' := (2 : ℝ) ^ I' * B with hB'
  have h2t := two_le_rpow_tenth hx
  have ht1 : 1 ≤ x ^ (0.1 : ℝ) := by linarith
  have hB1 : 1 ≤ B := Real.one_le_rpow hx1 (by norm_num)
  obtain ⟨hI'1, hI'2⟩ := Mexp_spec ht1
  have hI'pos := one_le_Mexp (x ^ (0.1 : ℝ))
  have h2I' : (2 : ℝ) ^ I' ≤ x ^ (0.2 : ℝ) := by
    have : (2 : ℝ) ^ I' = 2 * 2 ^ (I' - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hI'pos]
    rw [this, show (0.2 : ℝ) = 0.1 + 0.1 by norm_num, ← radd]
    exact mul_le_mul h2t hI'1 (by positivity) (by linarith)
  have hB'le : B' ≤ x ^ (0.7 : ℝ) := by
    rw [hB', show (0.7 : ℝ) = 0.2 + 0.5 by norm_num, ← radd]
    exact mul_le_mul_of_nonneg_right h2I' (by positivity)
  have hB'ge : x ^ (0.6 : ℝ) ≤ B' := by
    rw [hB', show (0.6 : ℝ) = 0.1 + 0.5 by norm_num, ← radd]
    exact mul_le_mul_of_nonneg_right hI'2.le (by positivity)
  have hBB' : B ≤ B' := le_trans (by
    rw [hB]; exact rpow_le_of_le hx1 (by norm_num)) hB'ge
  -- the coefficients
  set w : ℕ → ℝ := fun m => ‖∑ n ∈ dyad (x / m), g (m * n)‖ with hw
  set c : ℕ → ℝ := fun m => if 1 ≤ m ∧ (m : ℝ) ≤ x ^ (0.6 : ℝ) then 1 else 0 with hc
  have hc0 : ∀ m, 0 ≤ c m := fun m => by simp only [hc]; split_ifs <;> norm_num
  have hc1 : ∀ m, c m ≤ 1 := fun m => by simp only [hc]; split_ifs <;> norm_num
  rw [sum_pairs_eq hx0]
  have step1 : ∀ m ∈ Icc 1 ⌊x⌋₊,
      ‖∑ n ∈ dyad (x / m), (((Gcut u * Fcut u) m : ℝ) : ℂ) * g (m * n)‖ ≤
        0.6 * Real.log x * (c m * w m) := by
    intro m hm
    rw [← mul_sum, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h := abs_GF_le hx1 m
    have hm1 := (mem_Icc.1 hm).1
    simp only [hc, hw]
    by_cases h1 : (m : ℝ) ≤ x ^ (0.6 : ℝ)
    · rw [if_pos h1] at h; rw [if_pos ⟨hm1, h1⟩, one_mul]
      exact mul_le_mul_of_nonneg_right h (norm_nonneg _)
    · rw [if_neg h1] at h; rw [if_neg (fun h' => h1 h'.2)]
      have : |(Gcut u * Fcut u) m| = 0 := le_antisymm h (abs_nonneg _)
      rw [this]; simp
  refine (norm_sum_le _ _).trans ((sum_le_sum step1).trans ?_)
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  -- re-index on the blocks
  have hI0 : ⌊B / 2 ^ I⌋₊ = 0 := Nat.floor_eq_zero.2 (lt_two_pow_Mexp hB1)
  have hB'B : B' / 2 ^ I' = B := by rw [hB']; field_simp
  have hsupp : ∑ m ∈ Icc 1 ⌊x⌋₊, c m * w m = ∑ m ∈ Ioc ⌊B / 2 ^ I⌋₊ ⌊B'⌋₊, c m * w m := by
    refine sum_congr_support _ (fun m hm => ?_)
    have hcm : c m ≠ 0 := left_ne_zero_of_mul hm
    simp only [hc] at hcm
    split_ifs at hcm with h
    · have h6 : x ^ (0.6 : ℝ) ≤ x := by
        calc x ^ (0.6 : ℝ) ≤ x ^ (1 : ℝ) := rpow_le_of_le hx1 (by norm_num)
          _ = x := Real.rpow_one x
      exact ⟨mem_Icc.2 ⟨h.1, Nat.le_floor (h.2.trans h6)⟩,
        mem_Ioc.2 ⟨by omega, Nat.le_floor (h.2.trans hB'ge)⟩⟩
    · exact absurd rfl hcm
  rw [hsupp, ← sum_Ioc_consecutive _ (by rw [hI0]; exact Nat.zero_le _)
    (Nat.floor_le_floor hBB'), sum_blocks]
  conv_lhs => rw [show ⌊B⌋₊ = ⌊B' / 2 ^ I'⌋₊ by rw [hB'B]]
  rw [sum_blocks]
  -- lower blocks
  have hlow : ∀ i ∈ range I, ∑ m ∈ dyad (B / 2 ^ i), c m * w m ≤ U := by
    intro i _
    set M := B / 2 ^ i
    have hMB : M ≤ B := div_le_self (by linarith) (one_le_pow₀ (by norm_num))
    rcases lt_or_ge M 1 with hM1 | hM1
    · rw [dyad_eq_empty hM1, sum_empty]; exact hU
    rcases le_or_gt M u with hMu | hMu
    · have := hT1 M hM1 hMu (fun m => x / (2 * m)) (fun m hm => by
        have hm0 := pos_of_mem_dyad (by linarith) hm
        exact ⟨le_rfl, div_le_div_of_nonneg_left hx0.le hm0 (by linarith)⟩)
      refine le_trans (sum_le_sum (fun m _ => ?_)) this
      have : w m = ‖∑ n ∈ Ioc ⌊x / (2 * m)⌋₊ ⌊x / m⌋₊, g (m * n)‖ := by
        simp only [hw, dyad]; rw [show x / m / 2 = x / (2 * m) by ring]
      rw [← this]
      calc c m * w m ≤ 1 * w m := mul_le_mul_of_nonneg_right (hc1 m) (norm_nonneg _)
        _ = w m := one_mul _
    · obtain ⟨a, ha, he⟩ := phase (dyad M) c hc0 hc1 (fun m => ∑ n ∈ dyad (x / m), g (m * n))
      simp only [hw]
      rw [he]
      have := hT2 M hMu.le (hMB.trans (rpow_le_of_le hx1 (by norm_num))) a (fun _ => 1) ha
        (fun _ => by simp)
      refine le_trans (le_of_eq ?_) this
      congr 1; refine sum_congr rfl (fun m _ => ?_)
      rw [mul_sum]; refine sum_congr rfl (fun n _ => ?_); ring
  -- upper blocks
  have hup : ∀ i ∈ range I', ∑ m ∈ dyad (B' / 2 ^ i), c m * w m ≤ 2 * U := by
    intro i hi
    set M := B' / 2 ^ i
    have hi' : i + 1 ≤ I' := mem_range.1 hi
    have hMpos : 0 < M := by positivity
    have hMle : M ≤ B' := div_le_self (by positivity) (one_le_pow₀ (by norm_num))
    have hMge : 2 * B ≤ M := by
      have h2i : (2 : ℝ) ^ i * 2 ≤ 2 ^ I' := by
        rw [← pow_succ]; exact pow_le_pow_right₀ (by norm_num) hi'
      rw [le_div_iff₀ (by positivity), hB']
      nlinarith [show (0 : ℝ) < B by positivity]
    obtain ⟨a, ha, he⟩ := phase (dyad M) c hc0 hc1 (fun m => ∑ n ∈ dyad (x / m), g (m * n))
    simp only [hw]
    rw [he]
    have hxB : x = B * B := by rw [hB, radd]; norm_num
    have h0 : x ^ (0.3 : ℝ) ≤ x / M := by
      rw [le_div_iff₀ hMpos]
      calc x ^ (0.3 : ℝ) * M ≤ x ^ (0.3 : ℝ) * x ^ (0.7 : ℝ) :=
            mul_le_mul_of_nonneg_left (hMle.trans hB'le) (by positivity)
        _ = x := by rw [radd]; norm_num
    have h1 : 2 * x / M ≤ x ^ (0.7 : ℝ) := by
      rw [div_le_iff₀ hMpos]
      calc 2 * x = 2 * B * B := by rw [hxB]; ring
        _ ≤ M * B := mul_le_mul_of_nonneg_right hMge (by positivity)
        _ ≤ M * x ^ (0.7 : ℝ) := mul_le_mul_of_nonneg_left (rpow_le_of_le hx1 (by norm_num))
            hMpos.le
        _ = x ^ (0.7 : ℝ) * M := mul_comm _ _
    have := exch_bound hx0 hMpos hT2 h0 h1 a (fun _ => 1) ha (fun _ => by simp)
    refine le_trans (le_of_eq ?_) this
    congr 1; refine sum_congr rfl (fun m _ => ?_)
    congr 1; refine sum_congr rfl (fun n _ => ?_); ring
  calc _ ≤ ∑ i ∈ range I, U + ∑ i ∈ range I', 2 * U :=
        add_le_add (sum_le_sum hlow) (sum_le_sum hup)
    _ = (I + 2 * I') * U := by simp only [sum_const, card_range, nsmul_eq_mul]; ring

theorem beta3_eq (u : ℝ) {n : ℕ} (hn : n ≠ 0) :
    ((Λ - Fcut u) * (ζ : ArithmeticFunction ℝ)) n =
      ∑ q ∈ n.divisorsAntidiagonal, (if (q.1 : ℝ) ≤ u then 0 else Λ q.1) := by
  rw [ArithmeticFunction.mul_apply]
  refine sum_congr rfl (fun q hq => ?_)
  have hq' := Nat.mem_divisorsAntidiagonal.1 hq
  have h2 : q.2 ≠ 0 := by rintro h; rw [h, mul_zero] at hq'; exact hn hq'.1.symm
  rw [zeta_apply_pos h2, mul_one, sub_apply, Fcut_apply]
  split_ifs <;> ring

theorem beta3_nonneg (u : ℝ) (n : ℕ) : 0 ≤ ((Λ - Fcut u) * (ζ : ArithmeticFunction ℝ)) n := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp
  rw [beta3_eq u h.ne']
  exact sum_nonneg (fun q _ => by split_ifs <;> simp [vonMangoldt_nonneg])

theorem beta3_le_log (u : ℝ) (n : ℕ) :
    ((Λ - Fcut u) * (ζ : ArithmeticFunction ℝ)) n ≤ Real.log n := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp
  rw [beta3_eq u h.ne', ← vonMangoldt_sum, ← Nat.sum_divisorsAntidiagonal (fun a _ => Λ a)]
  exact sum_le_sum (fun q _ => by split_ifs <;> simp [vonMangoldt_nonneg])

theorem beta3_small {u : ℝ} {n : ℕ} (hn : (n : ℝ) ≤ u) :
    ((Λ - Fcut u) * (ζ : ArithmeticFunction ℝ)) n = 0 := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp
  rw [beta3_eq u h.ne']
  refine sum_eq_zero (fun q hq => ?_)
  have hq' := Nat.mem_divisorsAntidiagonal.1 hq
  have : q.1 ≤ n := Nat.le_of_dvd h ⟨q.2, hq'.1.symm⟩
  rw [if_pos (le_trans (by exact_mod_cast this) hn)]

/-- **Bound for `S₃`** (W0c Step 6): `|S₃| ≤ log x · 3 I₃ U` with `I₃ = Mexp(x^{0.2})`. -/
theorem S3_bound (g : ℕ → ℂ) {x U : ℝ} (hx : (2 : ℝ) ^ (10 : ℕ) ≤ x) (hU : 0 ≤ U)
    (hT2 : HypT2 g x U) :
    ‖∑ p ∈ pairs x, ((((μ : ArithmeticFunction ℝ) - Gcut (x ^ (0.3 : ℝ))) p.1 *
        ((Λ - Fcut (x ^ (0.3 : ℝ))) * (ζ : ArithmeticFunction ℝ)) p.2 : ℝ) : ℂ) *
        g (p.1 * p.2)‖ ≤
      Real.log x * (3 * Mexp (x ^ (0.2 : ℝ)) * U) := by
  have hx1 : 1 ≤ x := le_trans (by norm_num) hx
  have hx0 : 0 < x := by linarith
  have hLpos : 0 < Real.log x := Real.log_pos (by linarith)
  have radd : ∀ a b : ℝ, x ^ a * x ^ b = x ^ (a + b) := fun a b => (Real.rpow_add hx0 a b).symm
  set u := x ^ (0.3 : ℝ) with hu
  set B := x ^ (0.5 : ℝ) with hB
  set I3 := Mexp (x ^ (0.2 : ℝ)) with hI3
  set B'' := (2 : ℝ) ^ I3 * B with hB''
  have hu1 : 1 ≤ u := Real.one_le_rpow hx1 (by norm_num)
  have ht1 : 1 ≤ x ^ (0.2 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
  obtain ⟨hI1, hI2⟩ := Mexp_spec ht1
  have hIpos := one_le_Mexp (x ^ (0.2 : ℝ))
  rw [← hI3] at hI1 hI2 hIpos
  have h2I : (2 : ℝ) ^ I3 ≤ 2 * x ^ (0.2 : ℝ) := by
    have : (2 : ℝ) ^ I3 = 2 * 2 ^ (I3 - 1) := by rw [← pow_succ', Nat.sub_add_cancel hIpos]
    rw [this]; linarith
  have hxu : x / u = x ^ (0.7 : ℝ) := by
    rw [div_eq_iff (by positivity), radd]; norm_num
  have hB''ge : x ^ (0.7 : ℝ) ≤ B'' := by
    rw [hB'', show (0.7 : ℝ) = 0.2 + 0.5 by norm_num, ← radd]
    exact mul_le_mul_of_nonneg_right hI2.le (by positivity)
  have hB''le : B'' ≤ 2 * x ^ (0.7 : ℝ) := by
    rw [hB'', show (0.7 : ℝ) = 0.2 + 0.5 by norm_num, ← radd, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h2I (by positivity)
  have hBlow : B / 2 ^ I3 < u := by
    rw [div_lt_iff₀ (by positivity), hB, hu, show (0.5 : ℝ) = 0.3 + 0.2 by norm_num, ← radd]
    exact mul_lt_mul_of_pos_left hI2 (by positivity)
  have hBB'' : B ≤ B'' := le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
  have hBx7 : B ≤ x ^ (0.7 : ℝ) := rpow_le_of_le hx1 (by norm_num)
  -- coefficients
  set β3 : ℕ → ℝ := fun n => ((Λ - Fcut u) * (ζ : ArithmeticFunction ℝ)) n with hβ3
  set α3 : ℕ → ℝ := fun m => ((μ : ArithmeticFunction ℝ) - Gcut u) m with hα3
  have hα3 : ∀ m, α3 m = if (m : ℝ) ≤ u then 0 else (μ m : ℝ) := by
    intro m; simp only [hα3, sub_apply, Gcut_apply, ArithmeticFunction.intCoe_apply]
    split_ifs <;> ring
  set b : ℕ → ℂ := fun n => if (n : ℝ) ≤ x then ((β3 n / Real.log x : ℝ) : ℂ) else 0 with hb
  set a : ℕ → ℂ := fun m => if (m : ℝ) ≤ x / u then (α3 m : ℂ) else 0 with ha
  have hbn : ∀ n, ‖b n‖ ≤ 1 := by
    intro n; simp only [hb]; split_ifs with h
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (beta3_nonneg u n)
        hLpos.le), div_le_one hLpos]
      refine (beta3_le_log u n).trans ?_
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · subst h0; simp; exact hLpos.le
      · exact Real.log_le_log (by exact_mod_cast h0) h
    · simp
  have ham : ∀ m, ‖a m‖ ≤ 1 := by
    intro m; simp only [ha]; split_ifs
    · rw [Complex.norm_real, Real.norm_eq_abs, hα3]; split_ifs
      · simp
      · exact_mod_cast abs_moebius_le_one
    · simp
  have hb0 : ∀ n : ℕ, (n : ℝ) < u → b n = 0 := by
    intro n hn; simp only [hb, hβ3]; rw [beta3_small hn.le]; simp
  rw [sum_pairs_eq hx0]
  set Φ : ℕ → ℂ := fun m => a m * ∑ n ∈ dyad (x / m), b n * g (m * n) with hΦ
  have hterm : ∑ m ∈ Icc 1 ⌊x⌋₊, ∑ n ∈ dyad (x / m), (((α3 m * β3 n : ℝ)) : ℂ) * g (m * n) =
      (Real.log x : ℂ) * ∑ m ∈ Icc 1 ⌊x⌋₊, Φ m := by
    rw [mul_sum]
    refine sum_congr rfl (fun m hm => ?_)
    have hm0 : (0 : ℝ) < m := by exact_mod_cast (mem_Icc.1 hm).1
    simp only [hΦ]
    rw [mul_sum, mul_sum]
    refine sum_congr rfl (fun n hn => ?_)
    obtain ⟨hn1, hn2⟩ := (mem_dyad (by positivity) n).1 hn
    have hnx : (n : ℝ) ≤ x := hn2.trans (div_le_self hx0.le (by exact_mod_cast (mem_Icc.1 hm).1))
    have hL0 : (Real.log x : ℂ) ≠ 0 := by exact_mod_cast hLpos.ne'
    simp only [ha, hb, if_pos hnx]
    split_ifs with hmu
    · push_cast; field_simp
    · push Not at hmu
      have : (n : ℝ) < u := by
        calc (n : ℝ) ≤ x / m := hn2
          _ < u := by rw [div_lt_iff₀ hm0]; rw [div_lt_iff₀ (by positivity)] at hmu; linarith
      have hz : β3 n = 0 := beta3_small this.le
      rw [hz]; simp
  rw [show (fun m : ℕ => ∑ n ∈ dyad (x / m), ((((μ : ArithmeticFunction ℝ) - Gcut u) m *
        ((Λ - Fcut u) * (ζ : ArithmeticFunction ℝ)) n : ℝ) : ℂ) * g (m * n)) =
      fun m : ℕ => ∑ n ∈ dyad (x / m), (((α3 m * β3 n : ℝ)) : ℂ) * g (m * n) from rfl, hterm,
    norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hLpos]
  refine mul_le_mul_of_nonneg_left ?_ hLpos.le
  have hsupp : ∑ m ∈ Icc 1 ⌊x⌋₊, Φ m = ∑ m ∈ Ioc ⌊B / 2 ^ I3⌋₊ ⌊B''⌋₊, Φ m := by
    refine sum_congr_support _ (fun m hm => ?_)
    have ham0 : a m ≠ 0 := left_ne_zero_of_mul hm
    simp only [ha] at ham0
    split_ifs at ham0 with h1
    · have h2 : ¬ (m : ℝ) ≤ u := by
        intro h; rw [hα3, if_pos h] at ham0; exact ham0 (by simp)
      push Not at h2
      have hxx : x / u ≤ x := div_le_self hx0.le hu1
      refine ⟨mem_Icc.2 ⟨by exact_mod_cast (show (1 : ℝ) ≤ m by linarith),
        Nat.le_floor (h1.trans hxx)⟩, mem_Ioc.2 ⟨?_, Nat.le_floor (h1.trans (hxu ▸ hB''ge))⟩⟩
      exact (Nat.floor_lt (by positivity)).2 (hBlow.trans h2)
    · exact absurd rfl ham0
  have hBfl : ⌊B / 2 ^ I3⌋₊ ≤ ⌊B⌋₊ :=
    Nat.floor_le_floor (div_le_self (by positivity) (one_le_pow₀ (by norm_num)))
  have hB''B : B'' / 2 ^ I3 = B := by rw [hB'']; field_simp
  rw [hsupp, ← sum_Ioc_consecutive _ hBfl (Nat.floor_le_floor hBB''), sum_blocks]
  conv_lhs => rw [show ⌊B⌋₊ = ⌊B'' / 2 ^ I3⌋₊ by rw [hB''B]]
  rw [sum_blocks]
  refine (norm_add_le _ _).trans ?_
  have hlow : ∀ i ∈ range I3, ‖∑ m ∈ dyad (B / 2 ^ i), Φ m‖ ≤ U := by
    intro i hi
    have hi' : i ≤ I3 - 1 := by have := mem_range.1 hi; omega
    set M := B / 2 ^ i
    have hMge : u ≤ M := by
      rw [le_div_iff₀ (by positivity), hB, hu]
      have : (2 : ℝ) ^ i ≤ x ^ (0.2 : ℝ) := (pow_le_pow_right₀ (by norm_num) hi').trans hI1
      calc x ^ (0.3 : ℝ) * 2 ^ i ≤ x ^ (0.3 : ℝ) * x ^ (0.2 : ℝ) :=
            mul_le_mul_of_nonneg_left this (by positivity)
        _ = x ^ (0.5 : ℝ) := by rw [radd]; norm_num
    have hMle : M ≤ B := div_le_self (by positivity) (one_le_pow₀ (by norm_num))
    have := hT2 M hMge (hMle.trans hBx7) a b ham hbn
    refine le_trans (le_of_eq ?_) this
    congr 1; refine sum_congr rfl (fun m _ => ?_)
    simp only [hΦ]; rw [mul_sum]; refine sum_congr rfl (fun n _ => ?_); ring
  have hup : ∀ i ∈ range I3, ‖∑ m ∈ dyad (B'' / 2 ^ i), Φ m‖ ≤ 2 * U := by
    intro i hi
    set M := B'' / 2 ^ i
    have hi' : i + 1 ≤ I3 := mem_range.1 hi
    have hMpos : 0 < M := by positivity
    have hMle : M ≤ B'' := div_le_self (by positivity) (one_le_pow₀ (by norm_num))
    have hMge : 2 * B ≤ M := by
      have h2i : (2 : ℝ) ^ i * 2 ≤ 2 ^ I3 := by
        rw [← pow_succ]; exact pow_le_pow_right₀ (by norm_num) hi'
      rw [le_div_iff₀ (by positivity), hB'']
      nlinarith [show (0 : ℝ) < B by positivity]
    have hxB : x = B * B := by rw [hB, radd]; norm_num
    have hN1le : 2 * x / M ≤ x ^ (0.7 : ℝ) := by
      rw [div_le_iff₀ hMpos]
      calc 2 * x = 2 * B * B := by rw [hxB]; ring
        _ ≤ M * B := mul_le_mul_of_nonneg_right hMge (by positivity)
        _ ≤ M * x ^ (0.7 : ℝ) := mul_le_mul_of_nonneg_left hBx7 hMpos.le
        _ = x ^ (0.7 : ℝ) * M := mul_comm _ _
    have hN1ge : x ^ (0.3 : ℝ) ≤ 2 * x / M := by
      rw [le_div_iff₀ hMpos]
      calc x ^ (0.3 : ℝ) * M ≤ x ^ (0.3 : ℝ) * (2 * x ^ (0.7 : ℝ)) :=
            mul_le_mul_of_nonneg_left (hMle.trans hB''le) (by positivity)
        _ = 2 * x := by rw [mul_left_comm, radd]; norm_num
    have hle : x / M ≤ 2 * x / M := by
      rw [mul_div_assoc]; have : 0 ≤ x / M := by positivity
      linarith
    simp only [hΦ]
    rw [exch_identity g hx0 hMpos a b]
    have ha' : ∀ m, ‖(if m ∈ dyad M then a m else 0)‖ ≤ 1 := fun m => norm_ite_le _ _ (ham m)
    refine (norm_add_le _ _).trans ?_
    have e2 := exch_piece hT2 hN1ge hN1le _ b ha' hbn
    have e1 : ‖∑ n ∈ dyad (x / M), b n *
        ∑ m ∈ dyad (x / n), (if m ∈ dyad M then a m else 0) * g (m * n)‖ ≤ U := by
      by_cases h0 : x ^ (0.3 : ℝ) ≤ x / M
      · exact exch_piece hT2 h0 (hle.trans hN1le) _ b ha' hbn
      · push Not at h0
        rw [sum_eq_zero (fun n hn => ?_), norm_zero]
        · exact hU
        · have := ((mem_dyad (by positivity) n).1 hn).2
          rw [hb0 n (lt_of_le_of_lt this h0), zero_mul]
    linarith
  calc _ ≤ ∑ i ∈ range I3, U + ∑ i ∈ range I3, 2 * U :=
        add_le_add ((norm_sum_le _ _).trans (sum_le_sum hlow))
          ((norm_sum_le _ _).trans (sum_le_sum hup))
    _ = 3 * I3 * U := by simp only [sum_const, card_range, nsmul_eq_mul]; ring

theorem logb_rpow' {x : ℝ} (hx : 0 < x) (c : ℝ) : Real.logb 2 (x ^ c) = c * Real.logb 2 x :=
  Real.logb_rpow_eq_mul_logb_of_pos hx

theorem Mexp_rpow_le {x : ℝ} (hx : 1 ≤ x) {c : ℝ} (hc : 0 ≤ c) :
    (Mexp (x ^ c) : ℝ) ≤ c * Real.logb 2 x + 1 := by
  have := Mexp_le_logb (Real.one_le_rpow hx hc)
  rwa [logb_rpow' (by linarith)] at this

/-- **Lemma `P5:L1`** ([MR10, Lemme 1] with `q = 2`, `β₁ = 0.3`, `β₂ = 0.7`, explicit).
Paper: MU26 Part P5, Lemma `P5:L1`, (`P5:L1-concl`); W0c Lemma `L:L1`, Steps 1–7.
For `x ≥ 2^{10}`, any `g : ℕ → ℂ` and `U ≥ 0` with `(II_x)` (`HypT2`) and `(I_x)` (`HypT1`):
`|Σ_{x/2<n≤x} Λ(n) g(n)| ≤ (1.32 log₂x + 5.8) (log x) U`. Fully covered (Vaughan's identity
with `u = x^{0.3}`, the discrete form of `log n = ∫ dt/t`, blocks anchored at `u` and `x^{1/2}`,
the exchange identity). -/
theorem lemma1 (g : ℕ → ℂ) {x U : ℝ} (hx : (2 : ℝ) ^ (10 : ℕ) ≤ x) (hU : 0 ≤ U)
    (hT1 : HypT1 g x U) (hT2 : HypT2 g x U) :
    ‖∑ n ∈ dyad x, (Λ n : ℂ) * g n‖ ≤ (1.32 * Real.logb 2 x + 5.8) * Real.log x * U := by
  have hx1 : 1 ≤ x := le_trans (by norm_num) hx
  have hx0 : 0 < x := by linarith
  have hL : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hux : x ^ (0.3 : ℝ) ≤ x / 2 := by
    rw [le_div_iff₀ (by norm_num)]
    have h2 := two_le_rpow_tenth hx
    have h17 : x ^ (0.1 : ℝ) ≤ x ^ (0.7 : ℝ) := rpow_le_of_le hx1 (by norm_num)
    calc x ^ (0.3 : ℝ) * 2 ≤ x ^ (0.3 : ℝ) * x ^ (0.7 : ℝ) :=
          mul_le_mul_of_nonneg_left (h2.trans h17) (by positivity)
      _ = x := by rw [← Real.rpow_add hx0]; norm_num
  rw [vaughan_pairs g hux]
  have h1 := S1_bound g hx1 hU hT1
  have h2 := S2_bound g hx hU hT1 hT2
  have h3 := S3_bound g hx hU hT2
  have hJ := Mexp_rpow_le hx1 (show (0 : ℝ) ≤ 0.3 by norm_num)
  have hI := Mexp_rpow_le hx1 (show (0 : ℝ) ≤ 0.5 by norm_num)
  have hI' := Mexp_rpow_le hx1 (show (0 : ℝ) ≤ 0.1 by norm_num)
  have hI3 := Mexp_rpow_le hx1 (show (0 : ℝ) ≤ 0.2 by norm_num)
  have htot : ‖∑ p ∈ pairs x, ((Gcut (x ^ (0.3 : ℝ)) p.1 * Real.log p.2 : ℝ) : ℂ) * g (p.1 * p.2) -
      ∑ p ∈ pairs x, (((Gcut (x ^ (0.3 : ℝ)) * Fcut (x ^ (0.3 : ℝ))) p.1 : ℝ) : ℂ) * g (p.1 * p.2) +
      ∑ p ∈ pairs x, ((((μ : ArithmeticFunction ℝ) - Gcut (x ^ (0.3 : ℝ))) p.1 *
        ((Λ - Fcut (x ^ (0.3 : ℝ))) * (ζ : ArithmeticFunction ℝ)) p.2 : ℝ) : ℂ) *
          g (p.1 * p.2)‖ ≤ _ := (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
  refine htot.trans ?_
  have hLU : 0 ≤ Real.log x * U := mul_nonneg hL hU
  have e1 : Real.log x * Mexp (x ^ (0.3 : ℝ)) * U ≤ (0.3 * Real.logb 2 x + 1) * (Real.log x * U) := by
    nlinarith
  have e2 : 0.6 * Real.log x * ((Mexp (x ^ (0.5 : ℝ)) + 2 * Mexp (x ^ (0.1 : ℝ))) * U) ≤
      0.6 * ((0.5 * Real.logb 2 x + 1) + 2 * (0.1 * Real.logb 2 x + 1)) * (Real.log x * U) := by
    nlinarith
  have e3 : Real.log x * (3 * Mexp (x ^ (0.2 : ℝ)) * U) ≤
      3 * (0.2 * Real.logb 2 x + 1) * (Real.log x * U) := by nlinarith
  nlinarith

/-- `(1.32 log₂x + 5.8) log x ≤ 2.02 (log x)²` for `x ≥ 2^{75}` (Remark `P5:L1-rem` (1)). -/
theorem lemma1_const {x : ℝ} (hx : (2 : ℝ) ^ (75 : ℕ) ≤ x) :
    (1.32 * Real.logb 2 x + 5.8) * Real.log x ≤ 2.02 * Real.log x ^ 2 := by
  have hl2 := Real.log_two_gt_d9
  have hL : 75 * Real.log 2 ≤ Real.log x := by
    have := Real.log_le_log (by positivity) hx
    rwa [Real.log_pow] at this
  have hLpos : 0 < Real.log x := by linarith
  have hb : 1.32 * Real.logb 2 x ≤ 1.905 * Real.log x := by
    rw [Real.logb, mul_div_assoc', div_le_iff₀ (by linarith)]
    nlinarith
  nlinarith

end Lemma1

/-! ## W16. Lemma `P5:L2` ([MR10, Lemme 2]) -/

section Lemma2

/-- `min(X, |sin πξ|⁻¹)` written as `1/max(1/X, |sin πξ|)` (continuous for `X > 0`). -/
noncomputable def Kx (X ξ : ℝ) : ℝ := (max X⁻¹ |Real.sin (π * ξ)|)⁻¹

theorem Kx_max_pos {X : ℝ} (hX : 0 < X) (ξ : ℝ) : 0 < max X⁻¹ |Real.sin (π * ξ)| :=
  lt_max_of_lt_left (inv_pos.2 hX)

theorem Kx_nonneg {X : ℝ} (hX : 0 < X) (ξ : ℝ) : 0 ≤ Kx X ξ := (inv_pos.2 (Kx_max_pos hX ξ)).le

theorem minSin_eq_Kx {X : ℝ} (hX : 0 < X) (ξ : ℝ) : minSin X ξ = Kx X ξ := by
  unfold minSin Kx
  split_ifs with h
  · rw [h, abs_zero, max_eq_left (inv_nonneg.2 hX.le), inv_inv]
  · have hs : 0 < |Real.sin (π * ξ)| := abs_pos.2 h
    rcases le_total X⁻¹ |Real.sin (π * ξ)| with h1 | h1
    · rw [max_eq_right h1, min_eq_right]
      rw [inv_le_comm₀ hs hX]; exact h1
    · rw [max_eq_left h1, inv_inv, min_eq_left]
      rw [le_inv_comm₀ hX hs]; exact h1

theorem cont_ee : Continuous ee := by unfold ee; fun_prop

theorem Kx_cont {X : ℝ} (hX : 0 < X) : Continuous (Kx X) := by
  unfold Kx
  exact Continuous.inv₀ (continuous_const.max (continuous_abs.comp
    (Real.continuous_sin.comp (continuous_const.mul continuous_id))))
    (fun ξ => (Kx_max_pos hX ξ).ne')

theorem cont_fsum (s : Finset ℤ) (f : ℤ → ℝ → ℂ) (h : ∀ i, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := continuous_multiset_sum _ (fun i _ => h i)

theorem Kx_le {X : ℝ} (hX : 0 < X) (ξ : ℝ) : Kx X ξ ≤ X := by
  unfold Kx
  calc (max X⁻¹ |Real.sin (π * ξ)|)⁻¹ ≤ (X⁻¹)⁻¹ :=
        inv_anti₀ (inv_pos.2 hX) (le_max_left _ _)
    _ = X := inv_inv X

theorem Kx_le_inv_sin {X ξ : ℝ} (hX : 0 < X) (h : 0 < Real.sin (π * ξ)) :
    Kx X ξ ≤ 1 / Real.sin (π * ξ) := by
  unfold Kx
  rw [one_div]
  exact inv_anti₀ h (by rw [abs_of_pos h]; exact le_max_right _ _)

theorem Kx_neg (X ξ : ℝ) : Kx X (-ξ) = Kx X ξ := by
  unfold Kx; rw [mul_neg, Real.sin_neg, abs_neg]

/-- Orthogonality: `∫_{-1/2}^{1/2} e(kξ) dξ = 1_{k=0}` for `k ∈ ℤ`. -/
theorem integral_ee_int (k : ℤ) :
    ∫ ξ in (-1/2 : ℝ)..(1/2), ee (k * ξ) = if k = 0 then 1 else 0 := by
  split_ifs with hk
  · subst hk; simp [ee]; norm_num
  · have hc : (2 * π * Complex.I * k : ℂ) ≠ 0 := by
      have : (k : ℂ) ≠ 0 := by exact_mod_cast hk
      have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      simp [hpi, this, Complex.I_ne_zero]
    have e : ∀ ξ : ℝ, ee (k * ξ) = Complex.exp ((2 * π * Complex.I * k) * ξ) := by
      intro ξ; unfold ee; congr 1; push_cast; ring
    simp_rw [e]
    rw [integral_exp_mul_complex hc]
    have h1 : Complex.exp (2 * π * Complex.I * k * ((1 / 2 : ℝ) : ℂ)) =
        Complex.exp (2 * π * Complex.I * k * ((-1 / 2 : ℝ) : ℂ)) := by
      have : 2 * π * Complex.I * k * ((1 / 2 : ℝ) : ℂ) =
          2 * π * Complex.I * k * ((-1 / 2 : ℝ) : ℂ) + k * (2 * π * Complex.I) := by
        push_cast; ring
      rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [h1, sub_self, zero_div]

/-- **Lemma `P5:L2`**, first part ([MR10, Lemme 2]): for integers `N₀ ≤ N₁ < N₂ ≤ N₃` and complex
`(a_n)`, `|Σ_{N₁<n≤N₂} a_n| ≤ ∫_{-1/2}^{1/2} min(N₂-N₁, |sin πξ|⁻¹) |Σ_{N₀<n≤N₃} a_n e(nξ)| dξ`.
Paper: MU26 Part P5, Lemma `P5:L2`; W0c Lemma `L:L2`. Fully covered (`min(X, |sin|⁻¹)` is `Kx`,
equal to `minSin` by `minSin_eq_Kx`). -/
theorem lemma2 (a : ℤ → ℂ) {N0 N1 N2 N3 : ℤ} (h01 : N0 ≤ N1) (h12 : N1 < N2) (h23 : N2 ≤ N3) :
    ‖∑ n ∈ Ioc N1 N2, a n‖ ≤
      ∫ ξ in (-1/2 : ℝ)..(1/2), Kx ((N2 - N1 : ℤ) : ℝ) ξ * ‖∑ n ∈ Ioc N0 N3, a n * ee (n * ξ)‖ := by
  set X : ℝ := ((N2 - N1 : ℤ) : ℝ) with hXdef
  have hX : 0 < X := by rw [hXdef]; exact_mod_cast (by omega : (0 : ℤ) < N2 - N1)
  set A : ℝ → ℂ := fun ξ => ∑ n ∈ Ioc N0 N3, a n * ee (n * ξ) with hA
  set D : ℝ → ℂ := fun ξ => ∑ n' ∈ Ioc N1 N2, ee (n' * (-ξ)) with hD
  have hAc : Continuous A := by
    rw [hA]; exact cont_fsum _ _ (fun n => continuous_const.mul
      (cont_ee.comp (continuous_const.mul continuous_id)))
  have hDc : Continuous D := by
    rw [hD]; exact cont_fsum _ _ (fun n =>
      cont_ee.comp (continuous_const.mul continuous_neg))
  have key : ∑ n ∈ Ioc N1 N2, a n = ∫ ξ in (-1/2 : ℝ)..(1/2), A ξ * D ξ := by
    have hprod : ∀ ξ : ℝ, A ξ * D ξ =
        ∑ n ∈ Ioc N0 N3, ∑ n' ∈ Ioc N1 N2, a n * ee (((n - n' : ℤ) : ℝ) * ξ) := by
      intro ξ; simp only [hA, hD]; rw [sum_mul]
      refine sum_congr rfl (fun n _ => ?_)
      rw [mul_sum]
      refine sum_congr rfl (fun n' _ => ?_)
      rw [mul_assoc, ← DigitSums.ee_add]; congr 2; push_cast; ring
    have hcont : ∀ n n' : ℤ, Continuous (fun ξ : ℝ => a n * ee (((n - n' : ℤ) : ℝ) * ξ)) :=
      fun n n' => continuous_const.mul (cont_ee.comp (continuous_const.mul continuous_id))
    simp_rw [hprod]
    rw [intervalIntegral.integral_finsetSum (fun n _ =>
      (cont_fsum _ _ (fun n' => hcont n n')).intervalIntegrable _ _)]
    simp_rw [intervalIntegral.integral_finsetSum (fun n' _ => (hcont _ n').intervalIntegrable _ _)]
    simp_rw [intervalIntegral.integral_const_mul, integral_ee_int, mul_ite, mul_one, mul_zero,
      sub_eq_zero]
    rw [sum_comm]
    simp_rw [sum_ite_eq']
    refine (sum_congr rfl (fun n hn => ?_))
    rw [if_pos]
    simp only [mem_Ioc] at hn ⊢; omega
  rw [key]
  refine (intervalIntegral.norm_integral_le_integral_norm (by norm_num)).trans ?_
  refine intervalIntegral.integral_mono_on (by norm_num)
    ((hAc.mul hDc).norm.intervalIntegrable _ _)
    (((Kx_cont hX).mul hAc.norm).intervalIntegrable _ _) (fun ξ _ => ?_)
  rw [norm_mul, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have := geom_sum_le_Ioc h12.le (-ξ)
  rw [minSin_neg, minSin_eq_Kx hX] at this
  exact this

theorem hasDerivAt_G {ξ : ℝ} (h0 : 0 < ξ) (h1 : ξ < 1) :
    HasDerivAt (fun t => Real.log (Real.tan (π * t / 2)) / π) (1 / Real.sin (π * ξ)) ξ := by
  have hpi := Real.pi_pos
  have h := (hasDerivAt_logtan (y := π * ξ) (by positivity) (by nlinarith)).comp ξ
    ((hasDerivAt_id ξ).const_mul π)
  have h2 := h.div_const π
  refine h2.congr_deriv ?_
  simp only [mul_one, id]
  field_simp

/-- **(`P5:L2-int`)**: `∫_{-1/2}^{1/2} min(X, |sin πξ|⁻¹) dξ ≤ (2/π)(1 + log 2X)` for `X ≥ 2/π`.
Paper: MU26 Part P5, Lemma `P5:L2`; W0c Lemma `L:L2`. Fully covered (cut at `1/(πX)`,
`∫ dξ/sin πξ = (1/π) log tan(πξ/2)`, `tan y > y`). -/
theorem integral_Kx_le {X : ℝ} (hX : 2 / π ≤ X) :
    ∫ ξ in (-1/2 : ℝ)..(1/2), Kx X ξ ≤ 2 / π * (1 + Real.log (2 * X)) := by
  have hpi := Real.pi_pos
  have hpi3 := Real.pi_gt_three
  have hX0 : 0 < X := lt_of_lt_of_le (by positivity) hX
  have hKi : ∀ a b : ℝ, IntervalIntegrable (Kx X) MeasureTheory.volume a b :=
    fun a b => (Kx_cont hX0).intervalIntegrable a b
  set c : ℝ := 1 / (π * X) with hc
  have hc0 : 0 < c := by positivity
  have hc2 : c ≤ 1 / 2 := by
    rw [hc, div_le_div_iff₀ (by positivity) (by norm_num)]
    have := mul_le_mul_of_nonneg_left hX hpi.le
    rw [mul_div_cancel₀ _ hpi.ne'] at this; linarith
  -- evenness
  have hsym : ∫ ξ in (-1/2 : ℝ)..0, Kx X ξ = ∫ ξ in (0 : ℝ)..(1/2), Kx X ξ := by
    have := intervalIntegral.integral_comp_neg (a := 0) (b := 1/2) (Kx X)
    simp only [Kx_neg, neg_zero] at this
    rw [this]; norm_num
  rw [← intervalIntegral.integral_add_adjacent_intervals (hKi _ _) (hKi _ _), hsym,
    ← intervalIntegral.integral_add_adjacent_intervals (b := c) (hKi _ _) (hKi _ _)]
  -- [0, c]
  have hA : ∫ ξ in (0 : ℝ)..c, Kx X ξ ≤ 1 / π := by
    calc ∫ ξ in (0 : ℝ)..c, Kx X ξ ≤ ∫ ξ in (0 : ℝ)..c, X :=
          intervalIntegral.integral_mono_on hc0.le (hKi _ _) intervalIntegrable_const
            (fun ξ _ => Kx_le hX0 ξ)
      _ = 1 / π := by rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, hc]; field_simp
  -- [c, 1/2]
  have hsin : ∀ ξ ∈ Set.Icc c (1 / 2), 0 < Real.sin (π * ξ) := by
    intro ξ hξ
    exact Real.sin_pos_of_pos_of_lt_pi (by nlinarith [hξ.1]) (by nlinarith [hξ.2])
  have hint : IntervalIntegrable (fun ξ => 1 / Real.sin (π * ξ)) MeasureTheory.volume c (1 / 2) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hc2]
    exact continuousOn_const.div (by fun_prop) (fun ξ hξ => (hsin ξ hξ).ne')
  have hB : ∫ ξ in c..(1 / 2), Kx X ξ ≤ Real.log (2 * X) / π := by
    calc ∫ ξ in c..(1 / 2), Kx X ξ ≤ ∫ ξ in c..(1 / 2), 1 / Real.sin (π * ξ) :=
          intervalIntegral.integral_mono_on hc2 (hKi _ _) hint
            (fun ξ hξ => Kx_le_inv_sin hX0 (hsin ξ hξ))
      _ = Real.log (Real.tan (π * (1 / 2) / 2)) / π - Real.log (Real.tan (π * c / 2)) / π := by
          refine intervalIntegral.integral_eq_sub_of_hasDerivAt
            (f := fun t => Real.log (Real.tan (π * t / 2)) / π) (fun ξ hξ => ?_) hint
          rw [Set.uIcc_of_le hc2] at hξ
          exact hasDerivAt_G (by linarith [hξ.1]) (by linarith [hξ.2])
      _ ≤ Real.log (2 * X) / π := by
          have e1 : π * (1 / 2) / 2 = π / 4 := by ring
          have e2 : π * c / 2 = 1 / (2 * X) := by rw [hc]; field_simp
          rw [e1, Real.tan_pi_div_four, Real.log_one, zero_div, zero_sub, e2, ← neg_div,
            div_le_div_iff_of_pos_right hpi]
          have hy0 : 0 < 1 / (2 * X) := by positivity
          have hy1 : 1 / (2 * X) < π / 2 := by
            rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
            have := mul_le_mul_of_nonneg_left hX hpi.le
            rw [mul_div_cancel₀ _ hpi.ne'] at this; nlinarith
          have ht := Real.lt_tan hy0 hy1
          have := Real.log_le_log hy0 ht.le
          have e3 : Real.log (1 / (2 * X)) = -Real.log (2 * X) := by rw [one_div, Real.log_inv]
          linarith
  have := add_le_add hA hB
  calc _ = ((∫ ξ in (0 : ℝ)..c, Kx X ξ) + (∫ ξ in c..(1 / 2), Kx X ξ)) * 2 := by ring
    _ ≤ (1 / π + Real.log (2 * X) / π) * 2 := by linarith
    _ = 2 / π * (1 + Real.log (2 * X)) := by ring

end Lemma2

/-! ## W17–W18. Lemma `P5:L3` ([MR10, Lemme 3]) -/

section Lemma3

/-- The pairs `(μ, ν)` of (`P5:pairs`), in the multiplied-out form
`0.26(μ+ν) ≤ μ ≤ 0.74(μ+ν)` (equivalent to `0.26 ≤ μ/(μ+ν) ≤ 0.74` for positive integers), and
`log₂x - 2 ≤ μ + ν ≤ log₂x + 3`. The note has `μ + ν < log₂x + 3`; with the exponent convention
used here (`2^{μ'} ≤ M < 2^{μ'+1}`) the six pairs satisfy only `≤`, so the Lean hypothesis
asks for the (at most one) extra value `μ + ν = log₂x + 3`; the block bound needs only `≤`. -/
def PairOK (x : ℝ) (μ ν : ℕ) : Prop :=
  1 ≤ μ ∧ 1 ≤ ν ∧ 0.26 * ((μ : ℝ) + ν) ≤ μ ∧ (μ : ℝ) ≤ 0.74 * ((μ : ℝ) + ν) ∧
    Real.logb 2 x - 2 ≤ (μ : ℝ) + ν ∧ (μ : ℝ) + ν ≤ Real.logb 2 x + 3

/-- Hypothesis (`P5:L3-hyp`) = [MR10, (7)] for the pairs `PairOK`: for all `|b_n| ≤ 1`,
`Σ_{2^{μ-1}<m≤2^μ} |Σ_{2^{ν-1}<n≤2^ν} b_n g(mn)| ≤ V`. -/
def HypL3 (g : ℕ → ℂ) (x V : ℝ) : Prop :=
  ∀ μ ν : ℕ, PairOK x μ ν → ∀ b : ℕ → ℂ, (∀ n, ‖b n‖ ≤ 1) →
    ∑ m ∈ Ioc (2 ^ (μ - 1)) (2 ^ μ), ‖∑ n ∈ Ioc (2 ^ (ν - 1)) (2 ^ ν), b n * g (m * n)‖ ≤ V

theorem sum_Ioc_nat_int (F : ℕ → ℂ) (A B : ℕ) :
    ∑ n ∈ Ioc A B, F n = ∑ z ∈ Ioc (A : ℤ) (B : ℤ), F z.toNat := by
  have hI : Ioc (A : ℤ) (B : ℤ) = (Ioc A B).image (fun n : ℕ => (n : ℤ)) := by
    ext z; simp only [mem_Ioc, mem_image]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨z.toNat, by omega, by omega⟩
    · rintro ⟨n, hn, rfl⟩; omega
  rw [hI, sum_image (fun i _ j _ h => by exact_mod_cast h)]
  simp

/-- Lemma `P5:L2` for sequences indexed by `ℕ`. -/
theorem lemma2_nat (c : ℕ → ℂ) {N0 N1 N2 N3 : ℕ} (h01 : N0 ≤ N1) (h12 : N1 < N2) (h23 : N2 ≤ N3) :
    ‖∑ n ∈ Ioc N1 N2, c n‖ ≤
      ∫ ξ in (-1/2 : ℝ)..(1/2), Kx ((N2 - N1 : ℕ) : ℝ) ξ * ‖∑ n ∈ Ioc N0 N3, c n * ee (n * ξ)‖ := by
  have h := lemma2 (fun z => c z.toNat) (N0 := N0) (N1 := N1) (N2 := N2) (N3 := N3)
    (by exact_mod_cast h01) (by exact_mod_cast h12) (by exact_mod_cast h23)
  rw [sum_Ioc_nat_int]
  refine h.trans (le_of_eq ?_)
  have e : (((N2 : ℤ) - N1 : ℤ) : ℝ) = ((N2 - N1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub h12.le]; push_cast; ring
  rw [e]
  congr 1; ext ξ; congr 2
  rw [sum_Ioc_nat_int]
  refine sum_congr rfl (fun z hz => ?_)
  have : (0 : ℤ) ≤ z := by have := (mem_Ioc.1 hz).1; omega
  congr 2; rw [show ((z.toNat : ℕ) : ℝ) = (z : ℝ) by exact_mod_cast Int.toNat_of_nonneg this]

theorem Kx_mono {X Y : ℝ} (hX : 0 < X) (hXY : X ≤ Y) (ξ : ℝ) : Kx X ξ ≤ Kx Y ξ := by
  unfold Kx
  exact inv_anti₀ (Kx_max_pos (hX.trans_le hXY) ξ) (max_le_max (inv_anti₀ hX hXY) le_rfl)

theorem cont_norm_sum (s : Finset ℕ) (c : ℕ → ℂ) :
    Continuous (fun ξ : ℝ => ‖∑ n ∈ s, c n * ee (n * ξ)‖) :=
  (continuous_multiset_sum _ (fun n _ =>
    continuous_const.mul (cont_ee.comp (continuous_const.mul continuous_id)))).norm

/-- **Lemma `P5:L3`** ([MR10, Lemme 3] with `q = 2`, `δ̃ = 0.04`, `β₁ = 0.3`, `β₂ = 0.7`).
Paper: MU26 Part P5, Lemma `P5:L3`, (`P5:L3-concl`); W0c Lemma `L:L3`. For `x ≥ 2^{75}`,
`V ≥ 0`, `g` with (`P5:L3-hyp`) for the pairs `PairOK` (see its docstring for the one boundary
value), every real `x^{0.3} ≤ M ≤ x^{0.7}` and `|b_n| ≤ 1`:
`Σ_{M/2<m≤M} |Σ_{x/(2m)<n≤x/m} b_n g(mn)| ≤ (12/π)(1 + log 2x) V`. -/
theorem lemma3 (g : ℕ → ℂ) {x V : ℝ} (hx : (2 : ℝ) ^ (75 : ℕ) ≤ x) (hV : 0 ≤ V)
    (hL3 : HypL3 g x V) {M : ℝ} (hM1 : x ^ (0.3 : ℝ) ≤ M) (hM2 : M ≤ x ^ (0.7 : ℝ))
    (b : ℕ → ℂ) (hb : ∀ n, ‖b n‖ ≤ 1) :
    ∑ m ∈ dyad M, ‖∑ n ∈ dyad (x / m), b n * g (m * n)‖ ≤
      12 / π * (1 + Real.log (2 * x)) * V := by
  have hpi := Real.pi_pos
  have hpi3 := Real.pi_gt_three
  have hx1 : 1 ≤ x := le_trans (one_le_pow₀ (by norm_num)) hx
  have hx0 : 0 < x := by linarith
  set L2 := Real.logb 2 x with hL2
  have hL2ge : 75 ≤ L2 := by
    rw [hL2, Real.le_logb_iff_rpow_le (by norm_num) hx0]
    exact_mod_cast hx
  have h2 : (2 : ℝ) ≤ x ^ (0.3 : ℝ) := by
    have := Real.rpow_le_rpow (by positivity) hx (show (0 : ℝ) ≤ 0.3 by norm_num)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at this
    refine le_trans ?_ this
    calc (2 : ℝ) = 2 ^ (1 : ℝ) := (Real.rpow_one 2).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have hM0 : 0 < M := by linarith
  have hxM : x ^ (0.3 : ℝ) ≤ x / M := by
    rw [le_div_iff₀ hM0]
    calc x ^ (0.3 : ℝ) * M ≤ x ^ (0.3 : ℝ) * x ^ (0.7 : ℝ) :=
          mul_le_mul_of_nonneg_left hM2 (by positivity)
      _ = x := by rw [← Real.rpow_add hx0]; norm_num
  -- the exponents μ₀, ν₀ (2^{μ₀} ≤ M < 2^{μ₀+1})
  set μ₀ := Mexp M - 1 with hμ₀
  set ν₀ := Mexp (x / M) - 1 with hν₀
  have hMe := one_le_Mexp M
  have hNe := one_le_Mexp (x / M)
  obtain ⟨hMa, hMb⟩ := Mexp_spec (show 1 ≤ M by linarith)
  obtain ⟨hNa, hNb⟩ := Mexp_spec (show 1 ≤ x / M by linarith)
  rw [show Mexp M = μ₀ + 1 by omega] at hMb
  rw [show Mexp (x / M) = ν₀ + 1 by omega] at hNb
  rw [← hμ₀] at hMa
  rw [← hν₀] at hNa
  -- logarithmic forms
  set ℓ := Real.logb 2 M with hℓ
  have hl1 : (μ₀ : ℝ) ≤ ℓ := by
    rw [hℓ, Real.le_logb_iff_rpow_le (by norm_num) hM0, Real.rpow_natCast]; exact hMa
  have hl2 : ℓ < μ₀ + 1 := by
    rw [hℓ, Real.logb_lt_iff_lt_rpow (by norm_num) hM0]; exact_mod_cast hMb
  have hlogxM : Real.logb 2 (x / M) = L2 - ℓ := Real.logb_div hx0.ne' hM0.ne'
  have hn1 : (ν₀ : ℝ) ≤ L2 - ℓ := by
    rw [← hlogxM, Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_natCast]
    exact hNa
  have hn2 : L2 - ℓ < ν₀ + 1 := by
    rw [← hlogxM, Real.logb_lt_iff_lt_rpow (by norm_num) (by positivity)]; exact_mod_cast hNb
  have hl3 : 0.3 * L2 ≤ ℓ := by
    have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hM1
    rwa [logb_rpow' hx0] at this
  have hl4 : ℓ ≤ 0.7 * L2 := by
    have := Real.logb_le_logb_of_le (b := 2) (by norm_num) hM0 hM2
    rwa [logb_rpow' hx0] at this
  have hμ1 : 1 ≤ μ₀ := by
    have : (0 : ℝ) < μ₀ := by linarith
    exact_mod_cast this
  have hν1 : 1 ≤ ν₀ := by
    have : (0 : ℝ) < ν₀ := by linarith
    exact_mod_cast this
  -- the six pairs
  have hpair : ∀ j k : ℕ, j ≤ 1 → k ≤ 2 → PairOK x (μ₀ + j) (ν₀ + k) := by
    intro j k hj hk
    have hj' : (j : ℝ) ≤ 1 := by exact_mod_cast hj
    have hk' : (k : ℝ) ≤ 2 := by exact_mod_cast hk
    have hj0 : (0 : ℝ) ≤ j := by positivity
    have hk0 : (0 : ℝ) ≤ k := by positivity
    refine ⟨by omega, by omega, ?_, ?_, ?_, ?_⟩ <;> push_cast <;> linarith
  -- pointwise bound
  set W : ℕ → ℕ → ℝ → ℝ := fun ν m ξ =>
    ‖∑ n ∈ Ioc (2 ^ (ν - 1)) (2 ^ ν), b n * ee (n * ξ) * g (m * n)‖ with hW
  have hbξ : ∀ ξ : ℝ, ∀ n, ‖b n * ee (n * ξ)‖ ≤ 1 := by
    intro ξ n; rw [norm_mul, norm_ee, mul_one]; exact hb n
  have hpow : ∀ k : ℕ, 2 ^ (ν₀ + k + 1 - 1) = 2 ^ (ν₀ + k) := fun k => by congr 1
  have hsplitN : ∀ (m : ℕ) (ξ : ℝ),
      ‖∑ n ∈ Ioc (2 ^ (ν₀ - 1)) (2 ^ (ν₀ + 2)), b n * g (m * n) * ee (n * ξ)‖ ≤
        W ν₀ m ξ + W (ν₀ + 1) m ξ + W (ν₀ + 2) m ξ := by
    intro m ξ
    have e1 : 2 ^ (ν₀ - 1) ≤ 2 ^ ν₀ := Nat.pow_le_pow_right (by norm_num) (by omega)
    have e2 : 2 ^ ν₀ ≤ 2 ^ (ν₀ + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have e3 : 2 ^ (ν₀ + 1) ≤ 2 ^ (ν₀ + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [← sum_Ioc_consecutive _ (e1.trans e2) e3, ← sum_Ioc_consecutive _ e1 e2]
    simp only [hW, show ν₀ + 1 - 1 = ν₀ by omega, show ν₀ + 2 - 1 = ν₀ + 1 by omega]
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_) <;>
      refine le_of_eq (congrArg _ (sum_congr rfl (fun n _ => by ring)))
  have hsubM : dyad M ⊆ Ioc (2 ^ (μ₀ - 1)) (2 ^ (μ₀ + 1)) := by
    intro m hm
    obtain ⟨h1, h2⟩ := (mem_dyad hM0.le m).1 hm
    have e : (2 : ℝ) ^ (μ₀ - 1) = 2 ^ μ₀ / 2 := by
      rw [show μ₀ = μ₀ - 1 + 1 by omega, pow_succ]; field_simp; rw [show μ₀ - 1 + 1 - 1 = μ₀ - 1 by omega]
    rw [mem_Ioc]
    constructor
    · have : (2 : ℝ) ^ (μ₀ - 1) < m := by rw [e]; linarith
      exact_mod_cast this
    · have : (m : ℝ) ≤ 2 ^ (μ₀ + 1) := by linarith
      exact_mod_cast this
  have hpoint : ∀ ξ : ℝ, ∑ m ∈ dyad M, (W ν₀ m ξ + W (ν₀ + 1) m ξ + W (ν₀ + 2) m ξ) ≤ 6 * V := by
    intro ξ
    have hnn : ∀ m, 0 ≤ W ν₀ m ξ + W (ν₀ + 1) m ξ + W (ν₀ + 2) m ξ := fun m => by
      simp only [hW]; positivity
    refine (sum_le_sum_of_subset_of_nonneg hsubM (fun m _ _ => hnn m)).trans ?_
    have e1 : 2 ^ (μ₀ - 1) ≤ 2 ^ μ₀ := Nat.pow_le_pow_right (by norm_num) (by omega)
    have e2 : 2 ^ μ₀ ≤ 2 ^ (μ₀ + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [← sum_Ioc_consecutive _ e1 e2]
    have hblock : ∀ j k : ℕ, j ≤ 1 → k ≤ 2 →
        ∑ m ∈ Ioc (2 ^ (μ₀ + j - 1)) (2 ^ (μ₀ + j)), W (ν₀ + k) m ξ ≤ V := by
      intro j k hj hk
      exact hL3 _ _ (hpair j k hj hk) _ (hbξ ξ)
    have b00 := hblock 0 0 (by norm_num) (by norm_num)
    have b01 := hblock 0 1 (by norm_num) (by norm_num)
    have b02 := hblock 0 2 (by norm_num) (by norm_num)
    have b10 := hblock 1 0 (by norm_num) (by norm_num)
    have b11 := hblock 1 1 (by norm_num) (by norm_num)
    have b12 := hblock 1 2 (by norm_num) (by norm_num)
    simp only [add_zero, show μ₀ + 1 - 1 = μ₀ by omega] at b00 b01 b02 b10 b11 b12
    simp only [sum_add_distrib]
    linarith
  -- per-m Lemma 2
  have hper : ∀ m ∈ dyad M, ‖∑ n ∈ dyad (x / m), b n * g (m * n)‖ ≤
      ∫ ξ in (-1/2 : ℝ)..(1/2), Kx x ξ *
        ‖∑ n ∈ Ioc (2 ^ (ν₀ - 1)) (2 ^ (ν₀ + 2)), b n * g (m * n) * ee (n * ξ)‖ := by
    intro m hm
    obtain ⟨hm1, hm2⟩ := (mem_dyad hM0.le m).1 hm
    have hm0 : (0 : ℝ) < m := by linarith
    have hxm2 : (2 : ℝ) ^ (ν₀ - 1) ≤ x / m / 2 := by
      have e : (2 : ℝ) ^ (ν₀ - 1) = 2 ^ ν₀ / 2 := by
        rw [show ν₀ = ν₀ - 1 + 1 by omega, pow_succ]; field_simp
        rw [show ν₀ - 1 + 1 - 1 = ν₀ - 1 by omega]
      rw [e]
      have : x / M ≤ x / m := div_le_div_of_nonneg_left hx0.le hm0 hm2
      linarith
    have hxm3 : x / m < 2 ^ (ν₀ + 2) := by
      have : x / m < 2 * (x / M) := by
        have e : 2 * (x / M) = x / (M / 2) := by field_simp
        rw [e]; exact div_lt_div_of_pos_left hx0 (by positivity) hm1
      rw [pow_succ]; linarith
    have hone : (1 : ℝ) ≤ x / m / 2 := le_trans (one_le_pow₀ (by norm_num)) hxm2
    have h01 : 2 ^ (ν₀ - 1) ≤ ⌊x / m / 2⌋₊ := Nat.le_floor (by exact_mod_cast hxm2)
    have h12 : ⌊x / m / 2⌋₊ < ⌊x / m⌋₊ := by
      have : ⌊x / m / 2⌋₊ + 1 ≤ ⌊x / m⌋₊ := by
        rw [← Nat.floor_add_one (by positivity)]
        exact Nat.floor_le_floor (by linarith)
      omega
    have h23 : ⌊x / m⌋₊ ≤ 2 ^ (ν₀ + 2) := by
      have := Nat.floor_le_floor (R := ℝ) (show x / m ≤ ((2 ^ (ν₀ + 2) : ℕ) : ℝ) by
        push_cast; linarith)
      rwa [Nat.floor_natCast] at this
    have hL := lemma2_nat (fun n => b n * g (m * n)) h01 h12 h23
    unfold dyad
    refine hL.trans ?_
    have hXpos : (0 : ℝ) < ((⌊x / m⌋₊ - ⌊x / m / 2⌋₊ : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < ⌊x / m⌋₊ - ⌊x / m / 2⌋₊ by omega)
    have hXle : ((⌊x / m⌋₊ - ⌊x / m / 2⌋₊ : ℕ) : ℝ) ≤ x := by
      calc ((⌊x / m⌋₊ - ⌊x / m / 2⌋₊ : ℕ) : ℝ) ≤ (⌊x / m⌋₊ : ℝ) := by
            exact_mod_cast Nat.sub_le _ _
        _ ≤ x / m := Nat.floor_le (by positivity)
        _ ≤ x := div_le_self hx0.le (by
            have := UstarTypeI.one_le_of_mem_dyad hM0.le hm; exact_mod_cast this)
    refine intervalIntegral.integral_mono_on (by norm_num)
      (((Kx_cont hXpos).mul (cont_norm_sum _ _)).intervalIntegrable _ _)
      (((Kx_cont hx0).mul (cont_norm_sum _ _)).intervalIntegrable _ _) (fun ξ _ => ?_)
    exact mul_le_mul_of_nonneg_right (Kx_mono hXpos hXle ξ) (norm_nonneg _)
  -- sum over m, exchange with the integral
  have hcontm : ∀ m, Continuous (fun ξ : ℝ => Kx x ξ *
      ‖∑ n ∈ Ioc (2 ^ (ν₀ - 1)) (2 ^ (ν₀ + 2)), b n * g (m * n) * ee (n * ξ)‖) :=
    fun m => (Kx_cont hx0).mul (cont_norm_sum _ _)
  refine (sum_le_sum hper).trans ?_
  rw [← intervalIntegral.integral_finsetSum (fun m _ => (hcontm m).intervalIntegrable _ _)]
  have hX : 2 / π ≤ x := by
    have : 2 / π ≤ 1 := by rw [div_le_one hpi]; linarith
    linarith
  have hWc : ∀ ν m, Continuous (W ν m) := fun ν m => by
    simp only [hW]
    exact (continuous_multiset_sum _ (fun n _ => (continuous_const.mul
      (cont_ee.comp (continuous_const.mul continuous_id))).mul continuous_const)).norm
  calc ∫ ξ in (-1/2 : ℝ)..(1/2), ∑ m ∈ dyad M, Kx x ξ *
          ‖∑ n ∈ Ioc (2 ^ (ν₀ - 1)) (2 ^ (ν₀ + 2)), b n * g (m * n) * ee (n * ξ)‖
      ≤ ∫ ξ in (-1/2 : ℝ)..(1/2), Kx x ξ * (6 * V) := by
        refine intervalIntegral.integral_mono_on (by norm_num)
          ((continuous_multiset_sum _ (fun m _ => hcontm m)).intervalIntegrable _ _)
          (((Kx_cont hx0).mul continuous_const).intervalIntegrable _ _) (fun ξ _ => ?_)
        rw [← mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (Kx_nonneg hx0 ξ)
        exact (sum_le_sum (fun m _ => hsplitN m ξ)).trans (hpoint ξ)
    _ = (∫ ξ in (-1/2 : ℝ)..(1/2), Kx x ξ) * (6 * V) := intervalIntegral.integral_mul_const _ _
    _ ≤ (2 / π * (1 + Real.log (2 * x))) * (6 * V) :=
        mul_le_mul_of_nonneg_right (integral_Kx_le hX) (by positivity)
    _ = 12 / π * (1 + Real.log (2 * x)) * V := by ring

/-- The "in particular" of Lemma `P5:L3`: `(II_x)` holds with `U = (12/π)(1 + log 2x) V`. -/
theorem HypT2_of_L3 (g : ℕ → ℂ) {x V : ℝ} (hx : (2 : ℝ) ^ (75 : ℕ) ≤ x) (hV : 0 ≤ V)
    (hL3 : HypL3 g x V) : HypT2 g x (12 / π * (1 + Real.log (2 * x)) * V) := by
  intro M hM1 hM2 a b ha hb
  refine le_trans ?_ (lemma3 g hx hV hL3 hM1 hM2 b hb)
  refine (norm_sum_le _ _).trans (sum_le_sum (fun m _ => ?_))
  have e : ∑ n ∈ dyad (x / m), a m * b n * g (m * n) =
      a m * ∑ n ∈ dyad (x / m), b n * g (m * n) := by
    rw [mul_sum]; refine sum_congr rfl (fun n _ => by ring)
  rw [e, norm_mul]
  calc ‖a m‖ * _ ≤ 1 * ‖∑ n ∈ dyad (x / m), b n * g (m * n)‖ :=
        mul_le_mul_of_nonneg_right (ha m) (norm_nonneg _)
    _ = _ := one_mul _

end Lemma3

/-! ## W19. The interface corollaries (`P5:typeI`, `P5:typeII`) -/

section Corollaries

theorem munu_bounds {M N x : ℝ} (hM : 1 ≤ M) (hN : 1 ≤ N) (hMN : M * N = x) :
    Real.logb 2 x < ((Mexp M + Mexp N : ℕ) : ℝ) ∧ ((Mexp M + Mexp N : ℕ) : ℝ) ≤ Real.logb 2 x + 2 := by
  have hx0 : 0 < x := by rw [← hMN]; positivity
  obtain ⟨a1, a2⟩ := Mexp_spec hM
  obtain ⟨b1, b2⟩ := Mexp_spec hN
  have hμ := one_le_Mexp M
  have hν := one_le_Mexp N
  have hlo : (2 : ℝ) ^ (Mexp M + Mexp N - 2) ≤ x := by
    rw [← hMN, show Mexp M + Mexp N - 2 = (Mexp M - 1) + (Mexp N - 1) by omega, pow_add]
    exact mul_le_mul a1 b1 (by positivity) (by linarith)
  have hhi : x < (2 : ℝ) ^ (Mexp M + Mexp N) := by
    rw [← hMN, pow_add]; exact mul_lt_mul'' a2 b2 (by linarith) (by linarith)
  constructor
  · rw [Real.logb_lt_iff_lt_rpow (by norm_num) hx0, Real.rpow_natCast]; exact hhi
  · have := (Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) hx0).2
      (by rw [Real.rpow_natCast]; exact hlo)
    have e : (((Mexp M + Mexp N - 2 : ℕ) : ℝ)) = ((Mexp M + Mexp N : ℕ) : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [e] at this; linarith

/-- `(H_I)` forces `K_I ≥ 0` (apply it with `M = N = 1` and empty intervals). -/
theorem KI_nonneg {KI : ℝ} (hI : HypHI KI) {C : ℝ} (hC : 1 ≤ C) {γ : ℝ → ℝ} (hγ : Monotone γ)
    {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ = 1) (hc : CarryConst C f) (hF : InF γ 10 f) : 0 ≤ KI := by
  have h := hI C hC γ hγ f hf hc hF 1 1 le_rfl le_rfl (by norm_num) (fun _ => ∅)
    (fun _ => Set.ordConnected_empty) (fun _ => Set.empty_subset _) 0
  have hp : 0 < Real.sqrt C * ((Mexp 1 + Mexp 1 : ℕ) : ℝ) ^ 2 *
      (2 : ℝ) ^ (((Mexp 1 + Mexp 1 : ℕ) : ℝ) - γ (((Mexp 1 + Mexp 1 : ℕ) : ℝ) / 3) / 2) := by
    have := one_le_Mexp 1
    have : (0 : ℝ) < ((Mexp 1 + Mexp 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < Mexp 1 + Mexp 1)
    have : 0 < Real.sqrt C := Real.sqrt_pos.2 (by linarith)
    positivity
  by_contra hneg; push Not at hneg
  have : KI * (Real.sqrt C * ((Mexp 1 + Mexp 1 : ℕ) : ℝ) ^ 2 *
      (2 : ℝ) ^ (((Mexp 1 + Mexp 1 : ℕ) : ℝ) - γ (((Mexp 1 + Mexp 1 : ℕ) : ℝ) / 3) / 2)) < 0 :=
    mul_neg_of_neg_of_pos hneg hp
  have h' := le_trans (sum_nonneg (fun _ _ => norm_nonneg _)) h
  nlinarith

theorem filter_eq_Ioc {x M N : ℝ} (hMN : M * N = x) {m : ℕ} (hm : 1 ≤ m) {t : ℝ}
    (ht0 : 0 ≤ t) {S : Set ℝ} (hS : S = Set.Ioc (max 0 (m * t)) x)
    [DecidablePred (fun n : ℕ => ((m * n : ℕ) : ℝ) ∈ S)] :
    (Icc 1 ⌊M * N⌋₊).filter (fun n => ((m * n : ℕ) : ℝ) ∈ S) = Ioc ⌊t⌋₊ ⌊x / m⌋₊ := by
  subst hS
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  ext n
  simp only [mem_filter, mem_Icc, mem_Ioc, Set.mem_Ioc]
  rw [hMN, max_eq_right (by positivity), Nat.floor_lt ht0]
  push_cast
  have hx0 : ∀ hx : (m : ℝ) * n ≤ x, 0 ≤ x := fun hx => le_trans (by positivity) hx
  constructor
  · rintro ⟨⟨-, -⟩, h1, h2⟩
    refine ⟨lt_of_mul_lt_mul_left h1 hm0.le, Nat.le_floor ?_⟩
    rw [le_div_iff₀ hm0, mul_comm]; exact h2
  · rintro ⟨h1, h2⟩
    have hxm : 0 ≤ x / m := by
      by_contra hc; push Not at hc
      rw [Nat.floor_of_nonpos hc.le] at h2
      have : (n : ℝ) ≤ 0 := by exact_mod_cast h2
      linarith
    have h3 : (n : ℝ) ≤ x / m := (Nat.le_floor_iff hxm).1 h2
    have h4 : (m : ℝ) * n ≤ x := by rw [le_div_iff₀ hm0] at h3; linarith
    have hn1 : 1 ≤ n := by
      have : (0 : ℝ) < n := lt_of_le_of_lt ht0 h1
      exact_mod_cast this
    refine ⟨⟨hn1, Nat.le_floor ?_⟩, mul_lt_mul_of_pos_left h1 hm0, h4⟩
    calc (n : ℝ) ≤ m * n := le_mul_of_one_le_left (by positivity) hm1
      _ ≤ x := h4

theorem card_Ioc_floor_le {a b : ℝ} (hb : 0 ≤ b) (hab : b ≤ a) :
    (((Ioc ⌊b⌋₊ ⌊a⌋₊).card : ℕ) : ℝ) ≤ a - b + 1 := by
  rw [Nat.card_Ioc]
  have h1 := Nat.floor_le (hb.trans hab)
  have h2 := Nat.lt_floor_add_one b
  rcases le_total ⌊b⌋₊ ⌊a⌋₊ with h | h
  · rw [Nat.cast_sub h]; linarith
  · rw [Nat.sub_eq_zero_of_le h]; push_cast; linarith

/-- **Corollary `P5:typeI`** (type I input, intervals depending on `m`; repair M2), from `(H_I)`.
Paper: MU26 Part P5, Corollary `P5:typeI`. For `x ≥ 2^{10}` and `g(n) = f(n) e(ϑn)`, `(I_x)` holds
with `U = max(3, 4K_I) C^{1/2} (log₂x + 2)² x 2^{-γ₀(x)/20}`. Fully covered; the trivial branch
uses the cruder `(M/2+1)(x/M+1) ≤ 3x`. -/
theorem typeI_T1 {KI : ℝ} (hI : HypHI KI) {C : ℝ} (hC : 1 ≤ C) {γ : ℝ → ℝ} (hγ : Monotone γ)
    {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ = 1) (hc : CarryConst C f) (hF : InF γ 10 f) (ϑ : ℝ) {x : ℝ}
    (hx : (2 : ℝ) ^ (10 : ℕ) ≤ x) :
    HypT1 (fun k => f k * ee (ϑ * k)) x
      (max 3 (4 * KI) * Real.sqrt C * (Real.logb 2 x + 2) ^ 2 * x * decay0 γ x) := by
  intro M hM1 hMx t ht
  have hx1 : 1 ≤ x := le_trans (one_le_pow₀ (by norm_num)) hx
  have hx0 : 0 < x := by linarith
  have hKI := KI_nonneg hI hC hγ hf hc hF
  have hsC : 1 ≤ Real.sqrt C := by rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hC
  have hL2 : 0 ≤ Real.logb 2 x := Real.logb_nonneg (by norm_num) hx1
  set N := x / M with hN
  have hM0 : 0 < M := by linarith
  have hMN : M * N = x := by rw [hN]; field_simp
  have h3 : x ^ (0.3 : ℝ) ≤ x ^ (0.7 : ℝ) := rpow_le_of_le hx1 (by norm_num)
  have hN7 : x ^ (0.7 : ℝ) ≤ N := by
    rw [hN, le_div_iff₀ hM0]
    calc x ^ (0.7 : ℝ) * M ≤ x ^ (0.7 : ℝ) * x ^ (0.3 : ℝ) :=
          mul_le_mul_of_nonneg_left hMx (by positivity)
      _ = x := by rw [← Real.rpow_add hx0]; norm_num
  have hMN' : M ≤ N := hMx.trans (h3.trans hN7)
  have h03 : M ≤ (M * N) ^ (0.3 : ℝ) := by rw [hMN]; exact hMx
  set I : ℕ → Set ℝ := fun m => Set.Ioc (max 0 (m * t m)) x with hIdef
  have hIc : ∀ m, (I m).OrdConnected := fun m => Set.ordConnected_Ioc
  have hIs : ∀ m, I m ⊆ Set.Icc 0 (M * N) := fun m y hy => by
    rw [hMN]; exact ⟨le_trans (le_max_left _ _) hy.1.le, hy.2⟩
  have hH := hI C hC γ hγ f hf hc hF M N hM1 hMN' h03 I hIc hIs ϑ
  have hH' : ∑ m ∈ dyad M, ‖∑ n ∈ Ioc ⌊t m⌋₊ ⌊x / m⌋₊, (fun k => f k * ee (ϑ * k)) (m * n)‖ ≤
      KI * Real.sqrt C * ((Mexp M + Mexp N : ℕ) : ℝ) ^ 2 *
        (2 : ℝ) ^ (((Mexp M + Mexp N : ℕ) : ℝ) - γ (((Mexp M + Mexp N : ℕ) : ℝ) / 3) / 2) := by
    refine le_trans (le_of_eq ?_) hH
    refine sum_congr rfl (fun m hm => ?_)
    have hm1 := UstarTypeI.one_le_of_mem_dyad hM0.le hm
    have ht0 : 0 ≤ t m := le_trans (by positivity) (ht m hm).1
    have e := filter_eq_Ioc (S := I m) hMN hm1 ht0 rfl
    congr 1
    refine sum_congr ?_ (fun _ _ => rfl)
    convert e.symm
  obtain ⟨hs1, hs2⟩ := munu_bounds hM1 (le_trans hM1 hMN') hMN
  set s : ℝ := ((Mexp M + Mexp N : ℕ) : ℝ) with hs
  set γ0 := γ (2 * (⌊Real.logb 2 x / 60⌋₊ : ℝ)) with hγ0
  have hγI : γ0 ≤ γ (s / 3) := by
    apply hγ
    have := Nat.floor_le (show 0 ≤ Real.logb 2 x / 60 by positivity)
    linarith
  have hdec : decay0 γ x = (2 : ℝ) ^ (-(γ0 / 20)) := rfl
  rw [hdec]
  have hR0 : 0 ≤ (2 : ℝ) ^ (-(γ0 / 20)) := by positivity
  by_cases hg : 0 ≤ γ (s / 3)
  · refine hH'.trans ?_
    have hpow : (2 : ℝ) ^ (s - γ (s / 3) / 2) ≤ 4 * x * (2 : ℝ) ^ (-(γ0 / 20)) := by
      rw [sub_eq_add_neg, Real.rpow_add (by norm_num)]
      have h2s : (2 : ℝ) ^ s ≤ 4 * x := by
        calc (2 : ℝ) ^ s ≤ (2 : ℝ) ^ (Real.logb 2 x + 2) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) hs2
          _ = 4 * x := by
              rw [Real.rpow_add (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hx0]
              norm_num; ring
      have hg2 : (2 : ℝ) ^ (-(γ (s / 3) / 2)) ≤ (2 : ℝ) ^ (-(γ0 / 20)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      exact mul_le_mul h2s hg2 (by positivity) (by positivity)
    have hsq : s ^ 2 ≤ (Real.logb 2 x + 2) ^ 2 := pow_le_pow_left₀ (by positivity) hs2 2
    have hmax : 4 * KI ≤ max 3 (4 * KI) := le_max_right _ _
    calc KI * Real.sqrt C * s ^ 2 * (2 : ℝ) ^ (s - γ (s / 3) / 2)
        ≤ KI * Real.sqrt C * (Real.logb 2 x + 2) ^ 2 * (4 * x * (2 : ℝ) ^ (-(γ0 / 20))) := by
          gcongr
      _ = (4 * KI) * Real.sqrt C * (Real.logb 2 x + 2) ^ 2 * x * (2 : ℝ) ^ (-(γ0 / 20)) := by ring
      _ ≤ _ := by gcongr
  · push Not at hg
    -- trivial bound
    have hγ0neg : γ0 < 0 := lt_of_le_of_lt hγI hg
    have hdec1 : 1 ≤ (2 : ℝ) ^ (-(γ0 / 20)) := Real.one_le_rpow (by norm_num) (by linarith)
    have hinner : ∀ m ∈ dyad M, ‖∑ n ∈ Ioc ⌊t m⌋₊ ⌊x / m⌋₊, (fun k => f k * ee (ϑ * k)) (m * n)‖ ≤
        x / M + 1 := by
      intro m hm
      obtain ⟨hm1, hm2⟩ := (mem_dyad hM0.le m).1 hm
      have hm0 : (0 : ℝ) < m := by linarith
      refine (norm_sum_le _ _).trans ?_
      simp only [norm_mul, hf, norm_ee, mul_one, sum_const, nsmul_eq_mul]
      have ht0 : 0 ≤ t m := le_trans (by positivity) (ht m hm).1
      refine (card_Ioc_floor_le ht0 (ht m hm).2).trans ?_
      have : x / m - t m ≤ x / M := by
        have h1 := (ht m hm).1
        have h2 : x / m - x / (2 * m) = x / (2 * m) := by field_simp; ring
        have h3 : x / (2 * m) ≤ x / M := div_le_div_of_nonneg_left hx0.le hM0 (by linarith)
        linarith
      linarith
    have hcard : ((dyad M).card : ℝ) ≤ M / 2 + 1 := by
      unfold dyad
      have := card_Ioc_floor_le (show 0 ≤ M / 2 by positivity) (by linarith : M / 2 ≤ M)
      linarith
    have hxM : x / M ≤ x := div_le_self hx0.le hM1
    have hMle : M ≤ x := hMx.trans (le_trans h3 (by
      calc x ^ (0.7 : ℝ) ≤ x ^ (1 : ℝ) := rpow_le_of_le hx1 (by norm_num)
        _ = x := Real.rpow_one x))
    calc _ ≤ ∑ m ∈ dyad M, (x / M + 1) := sum_le_sum hinner
      _ = ((dyad M).card : ℝ) * (x / M + 1) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (M / 2 + 1) * (x / M + 1) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = x / 2 + M / 2 + x / M + 1 := by field_simp; ring
      _ ≤ 3 * x := by linarith
      _ ≤ max 3 (4 * KI) * 1 * 1 * x * 1 := by
          have := le_max_left (3 : ℝ) (4 * KI); nlinarith
      _ ≤ max 3 (4 * KI) * Real.sqrt C * (Real.logb 2 x + 2) ^ 2 * x *
            (2 : ℝ) ^ (-(γ0 / 20)) := by
          have h4 : (1 : ℝ) ≤ (Real.logb 2 x + 2) ^ 2 := by nlinarith
          have h5 : 0 ≤ max 3 (4 * KI) := le_trans (by norm_num) (le_max_left _ _)
          gcongr

/-- `(H_II)` forces `K_II ≥ 0` (apply it with `M = N = 1`, `a = b = 0`). -/
theorem KII_nonneg {KII : ℝ} (hII : HypHII KII) {C : ℝ} (hC : 1 ≤ C) {γ : ℝ → ℝ}
    (hγ : Monotone γ) {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ = 1) (hc : CarryConst C f)
    (hF : InF γ 10 f) : 0 ≤ KII := by
  have hM1 : Mexp 1 = 1 := Mexp_unique (by norm_num) (by norm_num) le_rfl
  have h := hII C hC γ hγ f hf hc hF 1 1 le_rfl le_rfl (by rw [hM1]; norm_num) le_rfl
    (by rw [hM1]; norm_num) (fun _ => 0) (fun _ => 0) (fun _ => by simp) (fun _ => by simp) 0
  have hp : 0 < Real.sqrt C * ((Mexp 1 + Mexp 1 : ℕ) : ℝ) ^ (3 / 4 : ℝ) *
      (2 : ℝ) ^ (((Mexp 1 + Mexp 1 : ℕ) : ℝ) - γ (2 * ((Mexp 1 / 15 : ℕ) : ℝ)) / 20) := by
    rw [hM1]
    have : 0 < Real.sqrt C := Real.sqrt_pos.2 (by linarith)
    positivity
  by_contra hneg; push Not at hneg
  have h' := le_trans (norm_nonneg _) h
  nlinarith [mul_neg_of_neg_of_pos hneg hp]

theorem dyad_two_pow {μ : ℕ} (hμ : 1 ≤ μ) : dyad ((2 : ℝ) ^ μ) = Ioc (2 ^ (μ - 1)) (2 ^ μ) := by
  unfold dyad
  have e1 : (2 : ℝ) ^ μ / 2 = ((2 ^ (μ - 1) : ℕ) : ℝ) := by
    push_cast; rw [show μ = μ - 1 + 1 by omega, pow_succ]; field_simp
    rw [show μ - 1 + 1 - 1 = μ - 1 by omega]
  rw [e1, Nat.floor_natCast, show ((2 : ℝ) ^ μ) = ((2 ^ μ : ℕ) : ℝ) by push_cast; rfl,
    Nat.floor_natCast]

theorem Mexp_two_pow (μ : ℕ) : Mexp ((2 : ℝ) ^ μ) = μ + 1 :=
  Mexp_unique (by rw [Nat.add_sub_cancel]) (pow_lt_pow_right₀ (by norm_num) (by omega)) (by omega)

/-- The common numerical step of Corollary `P5:typeII` and Proposition `P5:block`: for a pair
with `0.26(μ+ν) ≤ p` (`p = min(μ,ν)`) and `log₂x - 2 ≤ μ+ν ≤ log₂x + 3`,
`K_II C^{1/2} (μ+ν+2)^{3/4} 2^{μ+ν+2-γ(2⌊(p+1)/15⌋)/20} ≤ 32 K_II C^{1/2} (log₂x+5)^{3/4} x 2^{-γ₀(x)/20}`. -/
theorem typeII_num {KII C : ℝ} (hKII : 0 ≤ KII) (hC : 0 ≤ C) {γ : ℝ → ℝ} (hγ : Monotone γ)
    {x : ℝ} (hx0 : 0 < x) (hL2 : 0 ≤ Real.logb 2 x) {μ ν p : ℕ}
    (hp : 0.26 * ((μ : ℝ) + ν) ≤ p) (h1 : Real.logb 2 x - 2 ≤ (μ : ℝ) + ν)
    (h2 : (μ : ℝ) + ν ≤ Real.logb 2 x + 3) :
    KII * Real.sqrt C * ((μ + 1 + (ν + 1) : ℕ) : ℝ) ^ (3 / 4 : ℝ) *
        (2 : ℝ) ^ (((μ + 1 + (ν + 1) : ℕ) : ℝ) - γ (2 * (((p + 1) / 15 : ℕ) : ℝ)) / 20) ≤
      32 * KII * Real.sqrt C * (Real.logb 2 x + 5) ^ (3 / 4 : ℝ) * x * decay0 γ x := by
  set L2 := Real.logb 2 x
  have hs : ((μ + 1 + (ν + 1) : ℕ) : ℝ) = (μ : ℝ) + ν + 2 := by push_cast; ring
  rw [hs]
  have hpow1 : ((μ : ℝ) + ν + 2) ^ (3 / 4 : ℝ) ≤ (L2 + 5) ^ (3 / 4 : ℝ) :=
    Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
  have hfl : ⌊L2 / 60⌋₊ ≤ (p + 1) / 15 := by
    rw [Nat.le_div_iff_mul_le (by norm_num)]
    have h3 := Nat.floor_le (show 0 ≤ L2 / 60 by positivity)
    have : ((⌊L2 / 60⌋₊ * 15 : ℕ) : ℝ) ≤ ((p + 1 : ℕ) : ℝ) := by
      push_cast; nlinarith
    exact_mod_cast this
  have hγ0 : γ (2 * (⌊L2 / 60⌋₊ : ℝ)) ≤ γ (2 * (((p + 1) / 15 : ℕ) : ℝ)) := by
    apply hγ; have : (⌊L2 / 60⌋₊ : ℝ) ≤ (((p + 1) / 15 : ℕ) : ℝ) := by exact_mod_cast hfl
    linarith
  have hexp : (2 : ℝ) ^ ((μ : ℝ) + ν + 2 - γ (2 * (((p + 1) / 15 : ℕ) : ℝ)) / 20) ≤
      32 * x * decay0 γ x := by
    unfold decay0
    rw [sub_eq_add_neg, Real.rpow_add (by norm_num)]
    have e : (2 : ℝ) ^ ((μ : ℝ) + ν + 2) ≤ 32 * x := by
      calc (2 : ℝ) ^ ((μ : ℝ) + ν + 2) ≤ (2 : ℝ) ^ (L2 + 5) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 32 * x := by
            rw [Real.rpow_add (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hx0]
            norm_num; ring
    have e2 : (2 : ℝ) ^ (-(γ (2 * (((p + 1) / 15 : ℕ) : ℝ)) / 20)) ≤
        (2 : ℝ) ^ (-(γ (2 * (⌊L2 / 60⌋₊ : ℝ)) / 20)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    calc _ ≤ 32 * x * (2 : ℝ) ^ (-(γ (2 * (⌊L2 / 60⌋₊ : ℝ)) / 20)) :=
          mul_le_mul e e2 (by positivity) (by positivity)
      _ = _ := by rw [mul_assoc]
  calc KII * Real.sqrt C * ((μ : ℝ) + ν + 2) ^ (3 / 4 : ℝ) *
        (2 : ℝ) ^ ((μ : ℝ) + ν + 2 - γ (2 * (((p + 1) / 15 : ℕ) : ℝ)) / 20)
      ≤ KII * Real.sqrt C * (L2 + 5) ^ (3 / 4 : ℝ) * (32 * x * decay0 γ x) := by
        have : 0 ≤ KII * Real.sqrt C := by positivity
        gcongr
    _ = _ := by ring

/-- **Corollary `P5:typeII`** in the form Lemma `P5:L3` uses (both orders, index shift), with the
comparison of Proposition `P5:block`: for `g(n) = f(n) e(ϑn)`, `(P5:L3-hyp)` holds with
`V = 32 K_II C^{1/2} (log₂x + 5)^{3/4} x 2^{-γ₀(x)/20}`. Paper: MU26 Part P5, Corollary
`P5:typeII` and the type II paragraph of the proof of Proposition `P5:block`. Fully covered. -/
theorem typeII_L3 {KII : ℝ} (hII : HypHII KII) {C : ℝ} (hC : 1 ≤ C) {γ : ℝ → ℝ}
    (hγ : Monotone γ) {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ = 1) (hc : CarryConst C f)
    (hF : InF γ 10 f) (ϑ : ℝ) {x : ℝ} (hx1 : 1 ≤ x) :
    HypL3 (fun k => f k * ee (ϑ * k)) x
      (32 * KII * Real.sqrt C * (Real.logb 2 x + 5) ^ (3 / 4 : ℝ) * x * decay0 γ x) := by
  intro μ ν hpair b hb
  obtain ⟨hμ1, hν1, hr1, hr2, hs1, hs2⟩ := hpair
  have hx0 : 0 < x := by linarith
  have hL2 : 0 ≤ Real.logb 2 x := Real.logb_nonneg (by norm_num) hx1
  have hKII := KII_nonneg hII hC hγ hf hc hF
  obtain ⟨a, ha, he⟩ := phase (Ioc (2 ^ (μ - 1)) (2 ^ μ)) (fun _ => 1) (fun _ => zero_le_one)
    (fun _ => le_rfl) (fun m => ∑ n ∈ Ioc (2 ^ (ν - 1)) (2 ^ ν), b n * (f (m * n) * ee (ϑ * ((m * n : ℕ) : ℝ))))
  simp only [one_mul] at he
  rw [he]
  have hμR : (1 : ℝ) ≤ μ := by exact_mod_cast hμ1
  have hνR : (1 : ℝ) ≤ ν := by exact_mod_cast hν1
  rcases le_total μ ν with hle | hle
  · have h := hII C hC γ hγ f hf hc hF ((2 : ℝ) ^ μ) ((2 : ℝ) ^ ν) (one_le_pow₀ (by norm_num))
      (pow_le_pow_right₀ (by norm_num) hle)
      (by rw [Mexp_two_pow, Mexp_two_pow]; push_cast; linarith)
      (by rw [Mexp_two_pow, Mexp_two_pow]; omega)
      (by rw [Mexp_two_pow, Mexp_two_pow]; push_cast; linarith) a b ha hb ϑ
    rw [Mexp_two_pow, Mexp_two_pow, dyad_two_pow hμ1, dyad_two_pow hν1] at h
    refine le_trans (le_of_eq ?_) (h.trans (typeII_num hKII (by linarith) hγ hx0 hL2
      (p := μ) (by linarith) hs1 hs2))
    congr 1; refine sum_congr rfl (fun m _ => ?_)
    rw [mul_sum]; refine sum_congr rfl (fun n _ => ?_); ring
  · have h := hII C hC γ hγ f hf hc hF ((2 : ℝ) ^ ν) ((2 : ℝ) ^ μ) (one_le_pow₀ (by norm_num))
      (pow_le_pow_right₀ (by norm_num) hle)
      (by rw [Mexp_two_pow, Mexp_two_pow]; push_cast; linarith)
      (by rw [Mexp_two_pow, Mexp_two_pow]; omega)
      (by rw [Mexp_two_pow, Mexp_two_pow]; push_cast; linarith) b a hb ha ϑ
    rw [Mexp_two_pow, Mexp_two_pow, dyad_two_pow hμ1, dyad_two_pow hν1] at h
    have hnum := typeII_num (C := C) (μ := ν) (ν := μ) (p := ν) hKII (by linarith) hγ hx0 hL2
      (by linarith) (by linarith) (by linarith)
    refine le_trans (le_of_eq ?_) (h.trans hnum)
    rw [sum_comm]
    congr 1; refine sum_congr rfl (fun m _ => ?_)
    rw [mul_sum]; refine sum_congr rfl (fun n _ => ?_)
    rw [mul_comm n m]; ring

theorem HypT1_mono {g : ℕ → ℂ} {x U U' : ℝ} (h : HypT1 g x U) (hU : U ≤ U') : HypT1 g x U' :=
  fun M h1 h2 t ht => (h M h1 h2 t ht).trans hU

theorem HypT2_mono {g : ℕ → ℂ} {x U U' : ℝ} (h : HypT2 g x U) (hU : U ≤ U') : HypT2 g x U' :=
  fun M h1 h2 a b ha hb => (h M h1 h2 a b ha hb).trans hU

end Corollaries

/-! ## W20. Proposition `P5:block` and `BlockFromInterfaces` -/

section Block

/-- The numerical factor of the type II branch: `(12/π)(1 + log 2x) · 32 (log₂x+5)^{3/4} ≤ 65 (log x)²`
for `x ≥ 2^{75}` (the note's `(12/π)·1.0326·32·1.3817·0.3725 ≤ 65`). -/
theorem typeII_factor {x : ℝ} (hx : (2 : ℝ) ^ (75 : ℕ) ≤ x) :
    12 / π * (1 + Real.log (2 * x)) * (32 * (Real.logb 2 x + 5) ^ (3 / 4 : ℝ)) ≤
      65 * Real.log x ^ 2 := by
  have hl2 := Real.log_two_gt_d9
  have hl2' := Real.log_two_lt_d9
  have hpi := Real.pi_gt_d6
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
  set L := Real.log x with hLdef
  have hL : 75 * Real.log 2 ≤ L := by
    have := Real.log_le_log (by positivity) hx
    rwa [Real.log_pow] at this
  have hL0 : 51.986 ≤ L := by nlinarith
  have hL2 : Real.logb 2 x = L / Real.log 2 := rfl
  have hk : 1 + Real.log (2 * x) = 1 + Real.log 2 + L := by
    rw [Real.log_mul (by norm_num) hx0.ne']; ring
  set P : ℝ := 384 / π * (1 + Real.log (2 * x)) with hP
  have hP0 : 0 ≤ P := by rw [hP, hk]; have := Real.pi_pos; positivity
  have hPle : P ≤ 126.2168 * L := by
    rw [hP, hk]
    have h1 : 384 / π ≤ 122.232 := by rw [div_le_iff₀ (by linarith)]; nlinarith
    have h2 : 1 + Real.log 2 + L ≤ 1.0326 * L := by nlinarith
    calc 384 / π * (1 + Real.log 2 + L) ≤ 122.232 * (1.0326 * L) :=
          mul_le_mul h1 h2 (by nlinarith) (by norm_num)
      _ ≤ 126.2168 * L := by nlinarith
  have hlp : 0 < Real.log 2 := by linarith
  have hs0 : 0 ≤ Real.logb 2 x + 5 := by rw [hL2]; positivity
  have hsle : Real.logb 2 x + 5 ≤ 1.5389 * L := by
    rw [hL2, div_add' _ _ _ (by linarith), div_le_iff₀ (by linarith)]; nlinarith
  set y := (Real.logb 2 x + 5) ^ (3 / 4 : ℝ) with hy
  have hy0 : 0 ≤ y := by positivity
  have hy4 : y ^ 4 = (Real.logb 2 x + 5) ^ 3 := by
    rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul hs0]; norm_num
  have eA : 12 / π * (1 + Real.log (2 * x)) * (32 * y) = P * y := by rw [hP]; ring
  rw [eA]
  have hA0 : 0 ≤ P * y := mul_nonneg hP0 hy0
  rw [← pow_le_pow_iff_left₀ hA0 (by positivity) (by norm_num : (4 : ℕ) ≠ 0)]
  rw [mul_pow, hy4]
  calc P ^ 4 * (Real.logb 2 x + 5) ^ 3 ≤ (126.2168 * L) ^ 4 * (1.5389 * L) ^ 3 :=
        mul_le_mul (pow_le_pow_left₀ hP0 hPle 4) (pow_le_pow_left₀ hs0 hsle 3) (by positivity)
          (by positivity)
    _ = (126.2168 ^ 4 * 1.5389 ^ 3) * L ^ 7 := by ring
    _ ≤ (65 ^ 4 * 51.986) * L ^ 7 := by
        apply mul_le_mul_of_nonneg_right _ (by positivity); norm_num
    _ ≤ (65 ^ 4 * L) * L ^ 7 := by
        apply mul_le_mul_of_nonneg_right _ (by positivity); nlinarith
    _ = (65 * L ^ 2) ^ 4 := by ring

/-- The numerical factor of the type I branch: `max(3, 4K_I) (log₂x + 2)² ≤ max(6.6, 8.8K_I) (log x)²`. -/
theorem typeI_factor {x KI : ℝ} (hx : (2 : ℝ) ^ (75 : ℕ) ≤ x) :
    max 3 (4 * KI) * (Real.logb 2 x + 2) ^ 2 ≤ max 6.6 (8.8 * KI) * Real.log x ^ 2 := by
  have hl2 := Real.log_two_gt_d9
  set L := Real.log x with hLdef
  have hL : 75 * Real.log 2 ≤ L := by
    have := Real.log_le_log (by positivity) hx
    rwa [Real.log_pow] at this
  have hL0 : 51.986 ≤ L := by nlinarith
  have hL2 : Real.logb 2 x = L / Real.log 2 := rfl
  have hlp : 0 < Real.log 2 := by linarith
  have h0 : 0 ≤ Real.logb 2 x + 2 := by rw [hL2]; positivity
  have h1 : Real.logb 2 x + 2 ≤ 1.4812 * L := by
    rw [hL2, div_add' _ _ _ (by linarith), div_le_iff₀ (by linarith)]; nlinarith
  have h2 : (Real.logb 2 x + 2) ^ 2 ≤ 2.194 * L ^ 2 := by
    calc (Real.logb 2 x + 2) ^ 2 ≤ (1.4812 * L) ^ 2 := pow_le_pow_left₀ h0 h1 2
      _ ≤ 2.194 * L ^ 2 := by nlinarith
  have hm0 : 0 ≤ max 3 (4 * KI) := le_trans (by norm_num) (le_max_left _ _)
  calc max 3 (4 * KI) * (Real.logb 2 x + 2) ^ 2 ≤ max 3 (4 * KI) * (2.194 * L ^ 2) :=
        mul_le_mul_of_nonneg_left h2 hm0
    _ = (2.194 * max 3 (4 * KI)) * L ^ 2 := by ring
    _ ≤ max 6.6 (8.8 * KI) * L ^ 2 := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        rcases le_total 3 (4 * KI) with h | h
        · rw [max_eq_right h]
          have := le_max_right (6.6 : ℝ) (8.8 * KI); nlinarith
        · rw [max_eq_left h]
          have := le_max_left (6.6 : ℝ) (8.8 * KI); nlinarith

/-- **Proposition `P5:block`** from the interfaces: `(H_I)` and `(H_II)` give the uniform block
bound with `K_blk = 2.02 max(6.6, 8.8K_I, 65K_II)`, i.e. `UstarPrimes.BlockFromInterfaces`.
Paper: MU26 Part P5, Proposition `P5:block` (full text), via Lemma `P5:L1` (`lemma1`,
`lemma1_const`), Lemma `P5:L3` (`HypT2_of_L3`), Corollary `P5:typeI` (`typeI_T1`) and Corollary
`P5:typeII` (`typeII_L3`). Fully covered, for every `K_I`, `K_II`. -/
theorem blockFromInterfaces (KI KII : ℝ) : BlockFromInterfaces KI KII := by
  intro hI hII C hC γ hγ f hf hc hF x hx ϑ
  have hx1 : 1 ≤ x := le_trans (one_le_pow₀ (by norm_num)) hx
  have hx0 : 0 < x := by linarith
  have hx10 : (2 : ℝ) ^ (10 : ℕ) ≤ x := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hx
  have hKI := KI_nonneg hI hC hγ hf hc hF
  have hKII := KII_nonneg hII hC hγ hf hc hF
  have hsC : 0 ≤ Real.sqrt C := Real.sqrt_nonneg C
  have hD : 0 < decay0 γ x := by unfold decay0; positivity
  have hL2 : 0 ≤ Real.logb 2 x := Real.logb_nonneg (by norm_num) hx1
  have hL : 0 ≤ Real.log x := Real.log_nonneg hx1
  set g : ℕ → ℂ := fun k => f k * ee (ϑ * k) with hg
  set UI := max 3 (4 * KI) * Real.sqrt C * (Real.logb 2 x + 2) ^ 2 * x * decay0 γ x with hUI
  set V := 32 * KII * Real.sqrt C * (Real.logb 2 x + 5) ^ (3 / 4 : ℝ) * x * decay0 γ x with hVdef
  set UII := 12 / π * (1 + Real.log (2 * x)) * V with hUII
  have hV : 0 ≤ V := by rw [hVdef]; positivity
  have hpi := Real.pi_pos
  have hlog2x : 0 ≤ 1 + Real.log (2 * x) := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 2 * x by linarith); linarith
  have hUII0 : 0 ≤ UII := by rw [hUII]; positivity
  set U := max UI UII with hU
  have hU0 : 0 ≤ U := le_trans hUII0 (le_max_right _ _)
  have hT1 : HypT1 g x U := HypT1_mono (typeI_T1 hI hC hγ hf hc hF ϑ hx10) (le_max_left _ _)
  have hT2 : HypT2 g x U :=
    HypT2_mono (HypT2_of_L3 g hx hV (typeII_L3 hII hC hγ hf hc hF ϑ hx1)) (le_max_right _ _)
  have hmain := lemma1 g hx10 hU0 hT1 hT2
  have hbs : blockSum f x ϑ = ∑ n ∈ dyad x, (Λ n : ℂ) * g n := by
    unfold blockSum dyad; refine sum_congr rfl (fun n _ => ?_); simp only [hg]; ring
  rw [hbs]
  set Km := max 6.6 (max (8.8 * KI) (65 * KII)) with hKm
  have hUle : U ≤ Km * Real.sqrt C * Real.log x ^ 2 * x * decay0 γ x := by
    apply max_le
    · have h := typeI_factor (KI := KI) hx
      have hle : max 6.6 (8.8 * KI) ≤ Km := max_le (le_max_left _ _)
        ((le_max_left _ _).trans (le_max_right _ _))
      calc UI = (max 3 (4 * KI) * (Real.logb 2 x + 2) ^ 2) * (Real.sqrt C * x * decay0 γ x) := by
            rw [hUI]; ring
        _ ≤ (max 6.6 (8.8 * KI) * Real.log x ^ 2) * (Real.sqrt C * x * decay0 γ x) :=
            mul_le_mul_of_nonneg_right h (by positivity)
        _ ≤ (Km * Real.log x ^ 2) * (Real.sqrt C * x * decay0 γ x) := by gcongr
        _ = _ := by ring
    · have h := typeII_factor hx
      have hle : 65 * KII ≤ Km := (le_max_right _ _).trans (le_max_right _ _)
      calc UII = (12 / π * (1 + Real.log (2 * x)) * (32 * (Real.logb 2 x + 5) ^ (3 / 4 : ℝ))) *
              (KII * Real.sqrt C * x * decay0 γ x) := by rw [hUII, hVdef]; ring
        _ ≤ (65 * Real.log x ^ 2) * (KII * Real.sqrt C * x * decay0 γ x) :=
            mul_le_mul_of_nonneg_right h (by positivity)
        _ = (65 * KII) * Real.log x ^ 2 * (Real.sqrt C * x * decay0 γ x) := by ring
        _ ≤ Km * Real.log x ^ 2 * (Real.sqrt C * x * decay0 γ x) := by gcongr
        _ = _ := by ring
  have hc2 := lemma1_const hx
  calc _ ≤ (1.32 * Real.logb 2 x + 5.8) * Real.log x * U := hmain
    _ ≤ 2.02 * Real.log x ^ 2 * U := mul_le_mul_of_nonneg_right hc2 hU0
    _ ≤ 2.02 * Real.log x ^ 2 * (Km * Real.sqrt C * Real.log x ^ 2 * x * decay0 γ x) :=
        mul_le_mul_of_nonneg_left hUle (by positivity)
    _ = Kblk KI KII * Real.sqrt C * Real.log x ^ 4 * x * decay0 γ x := by
        rw [Kblk, hKm]; ring

/-- **Theorem U\* from `(H_II)` alone**: with `K_I = 15` (`HypHI_15`), `(H_II)` with
`K_II ≤ 14.938` gives `ThmUstar` (`K* = 2 K_blk + 1 ≤ 4000`). Paper: MU26 Theorem U*, Part P5
(§`P5:final` via `UstarPrimes.ThmUstar_of_interfaces`). -/
theorem ThmUstar_of_HypHII {KII : ℝ} (hII : HypHII KII) (hKII : KII ≤ 14.938) : ThmUstar :=
  ThmUstar_of_interfaces (blockFromInterfaces 15 KII) HypHI_15 hII (by norm_num) hKII

/-- Without a bound on `K_II`: `(H_II)` gives Theorem U* with `K* = Kstar 15 K_II`. -/
theorem ThmUstarK_of_HypHII {KII : ℝ} (hII : HypHII KII) : ThmUstarK (Kstar 15 KII) :=
  ThmUstarK_of_block_Kblk (blockFromInterfaces 15 KII HypHI_15 hII)

end Block

end DigitSums.UstarBlock

#print axioms DigitSums.UstarBlock.HypHI_15
#print axioms DigitSums.UstarBlock.vaalerCore
#print axioms DigitSums.UstarBlock.l4Explicit
#print axioms DigitSums.UstarBlock.lemma9_inputs
#print axioms DigitSums.UstarBlock.lemma1
#print axioms DigitSums.UstarBlock.lemma1_const
#print axioms DigitSums.UstarBlock.lemma2
#print axioms DigitSums.UstarBlock.integral_Kx_le
#print axioms DigitSums.UstarBlock.lemma3
#print axioms DigitSums.UstarBlock.HypT2_of_L3
#print axioms DigitSums.UstarBlock.typeI_T1
#print axioms DigitSums.UstarBlock.typeII_L3
#print axioms DigitSums.UstarBlock.typeII_factor
#print axioms DigitSums.UstarBlock.blockFromInterfaces
#print axioms DigitSums.UstarBlock.ThmUstar_of_HypHII
#print axioms DigitSums.UstarBlock.ThmUstarK_of_HypHII
