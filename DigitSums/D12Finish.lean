import Mathlib
import DigitSums.D12Blocks
import DigitSums.D12Criterion

/-!
# D12: finishing pieces (work package W7d)

Paper: `papers/D12-block-functions/block_functions.tex`.

Imports (not edited): `DigitSums.D12Blocks` (namespace `DigitSums.D12`: `dig`, `win`, `Phi`,
`eC`, `prop_bad_*`, the identities of `lem:tr`), `DigitSums.D12Criterion` (namespace
`DigitSums.D12Crit`: `runProd`, `wtC`, `Criterion`, `power_saving_of_not_criterion`).

* Part 1 (Theorem `thm:criterion`, reduction step): `runProd_eq_eC` links the run product of
  D12Crit to the block function `Φ_r` of D12; `split_identity` is the paper's identity
  `f(n) e(-cn/q) = ξ(n₁) F_{w₀}(m)`; `criterion_saving` is the theorem's displayed power saving
  for `Σ_{n<N} e(αΦ_r(n) - cn/q)`, uniformly in `c`.
* Part 2 (converse): `criterion_telescope`, `criterion_periodic` (criterion ⇒ `f` periodic,
  `f(n) = e(βn) e(-ψ(low digits))`, and `f` correlates with itself).
* Part 3 (Proposition `prop:bad`): the exponent arithmetic of the final lines of (a)–(e):
  `bad_a_exponent`, `bad_b_terms`, `bad_c_exponent`, `bad_d_exponent`, `bad_e_exponent`,
  `bad_e_q_lower`. The passage from the explicit counts `prop_bad_*` to those lines is NOT done.
* Part 4 (Lemma `lem:tr`): `lem_tr`, the bound `5 X^{1/2}`.
* Part 5b (Lemma `lem:coupled_c2d`): `c2d_vertex`, `c2d_identity` (the change of variables).
  Lemma `lem:coupled_block` (finite block step) is NOT formalized.

Nothing is taken as a hypothesis (no published theorem is used).
-/

namespace DigitSums
namespace D12Finish

open Finset D12 D12Crit

/-! ## Part 1: the reduction step of Theorem `thm:criterion` -/

section Reduction

variable {g k : ℕ} [NeZero g]

/-- The de Bruijn state `(ε_p(n), …, ε_{p+k-1}(n))` read from the digits of `n`. -/
def st (g k : ℕ) [NeZero g] (n p : ℕ) : Fin k → Fin g :=
  fun t => ⟨dig g n (p + t), Nat.mod_lt _ (NeZero.pos g)⟩

omit [NeZero g] in
theorem dig_zero (m : ℕ) : dig g m 0 = m % g := by simp [dig]

omit [NeZero g] in
theorem dig_succ (m i : ℕ) : dig g m (i + 1) = dig g (m / g) i := by
  simp only [dig, pow_succ', Nat.div_div_eq_div_mul]

theorem dbNext_st (n p : ℕ) (a : Fin g) (ha : (a : ℕ) = dig g n (p + k)) :
    dbNext (st g k n p) a = st g k n (p + 1) := by
  funext t
  apply Fin.ext
  simp only [dbNext, Fin.tail, st]
  by_cases h : (t : ℕ) + 1 < k
  · have : (Fin.succ t) = Fin.castSucc ⟨t + 1, h⟩ := by ext; simp
    rw [this, Fin.snoc_castSucc]
    show dig g n (p + (t + 1)) = dig g n (p + 1 + t)
    congr 1; omega
  · have ht : (t : ℕ) + 1 = k := by omega
    have : (Fin.succ t) = Fin.last k := by ext; simp [ht]
    rw [this, Fin.snoc_last, ha]
    congr 1; omega

theorem blk_st (n p : ℕ) (a : Fin g) (ha : (a : ℕ) = dig g n (p + k)) :
    blk (st g k n p) a = win g (k + 1) n p := by
  funext i
  simp only [blk, win]
  by_cases h : (i : ℕ) < k
  · have : i = Fin.castSucc ⟨i, h⟩ := by ext; simp
    rw [this, Fin.snoc_castSucc]
    simp [st]
  · have hi : (i : ℕ) = k := by omega
    have : i = Fin.last k := by ext; simp [hi]
    rw [this, Fin.snoc_last, ha]
    simp

/-- **The run product is the exponential of a block sum.** If the digits of `n` from position
`p + k` on are those of `m`, then the run product of D12Crit started at the state
`(ε_p(n), …, ε_{p+k-1}(n))` and level `j`, over `T` levels, is
`e(Σ_{i<T} (α φ(window of n at p+i) - γ g^{j+i} ε_i(m)))`. -/
theorem runProd_eq_eC (α γ : ℝ) (φ : (Fin (k + 1) → ℕ) → ℤ) (n : ℕ) :
    ∀ (T j p m : ℕ), (∀ i, dig g n (p + k + i) = dig g m i) →
      runProd dbNext (wtC g α γ φ) T j (st g k n p) m =
        eC (∑ i ∈ range T, (α * φ (win g (k + 1) n (p + i)) -
          γ * (g : ℝ) ^ (j + i) * (dig g m i : ℝ))) := by
  intro T
  induction T with
  | zero => intro j p m _; simp [runProd, eC]
  | succ T ih =>
    intro j p m hm
    have ha : ((low g m : Fin g) : ℕ) = dig g n (p + k) := by
      have := hm 0; simp only [add_zero, dig_zero] at this; simp [low, this]
    have hm' : ∀ i, dig g n (p + 1 + k + i) = dig g (m / g) i := fun i => by
      rw [← dig_succ, ← hm (i + 1)]; congr 1; omega
    have hstep : runProd dbNext (wtC g α γ φ) (T + 1) j (st g k n p) m =
        wtC g α γ φ j (st g k n p) (low g m) *
          runProd dbNext (wtC g α γ φ) T (j + 1) (dbNext (st g k n p) (low g m)) (m / g) := rfl
    have h1 : ∑ i ∈ range T, (α * φ (win g (k + 1) n (p + 1 + i)) -
          γ * (g : ℝ) ^ (j + 1 + i) * (dig g (m / g) i : ℝ)) =
        ∑ i ∈ range T, (α * φ (win g (k + 1) n (p + (i + 1))) -
          γ * (g : ℝ) ^ (j + (i + 1)) * (dig g m (i + 1) : ℝ)) := by
      refine sum_congr rfl (fun i _ => ?_)
      rw [dig_succ, show p + 1 + i = p + (i + 1) by omega, show j + 1 + i = j + (i + 1) by omega]
    have h2 : wtC g α γ φ j (st g k n p) (low g m) =
        eC (α * φ (win g (k + 1) n (p + 0)) - γ * (g : ℝ) ^ (j + 0) * (dig g m 0 : ℝ)) := by
      unfold wtC
      rw [blk_st n p _ ha, ha]
      have e1 : dig g m 0 = dig g n (p + k) := by have := hm 0; simpa using this.symm
      rw [e1]; simp only [add_zero]
    rw [hstep, dbNext_st n p _ ha, ih (j + 1) (p + 1) (m / g) hm', sum_range_succ', eC_add, h1, h2,
      mul_comm]

/-- Digits of a split integer: `ε_{E+i}(n₁ + g^E m) = ε_i(m)` for `n₁ < g^E`. -/
theorem dig_split {n₁ E : ℕ} (h : n₁ < g ^ E) (m i : ℕ) :
    dig g (n₁ + g ^ E * m) (E + i) = dig g m i := by
  have hg1 : 1 ≤ g := NeZero.pos g
  rw [add_comm, mul_comm, dig_add_mul_pow_high hg1 m n₁ h (by omega)]
  unfold dig
  rw [pow_add, ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel _ (Nat.pow_pos hg1)]

/-- Low digits of a split integer: `ε_p(n₁ + g^E m) = ε_p(n₁)` for `p < E`. -/
theorem dig_split_low (n₁ E m : ℕ) {p : ℕ} (hp : p < E) :
    dig g (n₁ + g ^ E * m) p = dig g n₁ p := by
  rw [add_comm, mul_comm]; exact dig_add_mul_pow_low (NeZero.pos g) m n₁ hp

/-- `Σ_{i<T} g^i ε_i(m) = m` for `m < g^T`. -/
theorem sum_digits (T : ℕ) : ∀ m, m < g ^ T → ∑ i ∈ range T, g ^ i * dig g m i = m := by
  induction T with
  | zero => intro m hm; simp at hm; simp [hm]
  | succ T ih =>
    intro m hm
    have hg := NeZero.pos g
    rw [sum_range_succ']
    simp only [dig_succ, pow_succ', mul_assoc, ← mul_sum]
    rw [ih (m / g) (by rw [Nat.div_lt_iff_lt_mul hg]; rw [pow_succ] at hm; linarith),
      dig_zero, pow_zero, one_mul]
    exact Nat.div_add_mod m g

/-- **The reduction identity** (D12 §6, proof of `thm:criterion`, "Reduction"): for
`n = n₁ + S m` with `S = g^{K+k}`, `n₁ < S`, `k = r - 1`,
`e(αΦ_r(n) - c n/q) = ξ(n₁) · F_{w₀}(m)`, where `ξ(n₁) = e(α Σ_{p<K} φ(window of n₁ at p) - c n₁/q)`
depends only on `n₁`, `w₀ = (ε_K(n₁), …, ε_{K+k-1}(n₁))`, and `F_{w₀}(m)` is the run product
(D12Crit `runProd`, truncated at any `T` with `n < g^{K+T}` and `m < g^T`) with the weights
`e(αφ(w_j, ε_j(m)) - γ g^j ε_j(m))`, `γ = cS/q`. -/
theorem split_identity (hg : 2 ≤ g) (α : ℝ) (φ : (Fin (k + 1) → ℕ) → ℤ) (hφ : φ 0 = 0)
    (c : ℤ) (q : ℕ) (K T n₁ m : ℕ) (hn₁ : n₁ < g ^ (K + k))
    (hT : n₁ + g ^ (K + k) * m < g ^ (K + T)) (hmT : m < g ^ T) :
    eC (α * Phi g (k + 1) φ (n₁ + g ^ (K + k) * m) -
        (c : ℝ) * ((n₁ + g ^ (K + k) * m : ℕ) : ℝ) / q) =
      eC (α * ∑ p ∈ range K, φ (win g (k + 1) n₁ p) - (c : ℝ) * (n₁ : ℝ) / q) *
      runProd dbNext (wtC g α ((c : ℝ) * (g : ℝ) ^ (K + k) / q) φ) T 0 (st g k n₁ K) m := by
  set n := n₁ + g ^ (K + k) * m with hn
  have hst : st g k n₁ K = st g k n K := by
    funext t; apply Fin.ext; simp only [st]
    rw [hn, dig_split_low n₁ (K + k) m (by omega)]
  have hdig : ∀ i, dig g n (K + k + i) = dig g m i := fun i => dig_split hn₁ m i
  rw [hst, runProd_eq_eC α _ φ n T 0 K m hdig, ← eC_add]
  have hwin : ∀ p ∈ range K, win g (k + 1) n₁ p = win g (k + 1) n p := by
    intro p hp
    funext i; simp only [win]
    rw [hn, dig_split_low n₁ (K + k) m (by simp at hp; omega)]
  rw [sum_congr rfl (fun p hp => by rw [hwin p hp]), Phi_eq_sum_range φ hφ hg hT, sum_range_add]
  have hsd := sum_digits (g := g) T m hmT
  have hsdR : ∑ i ∈ range T, (g : ℝ) ^ i * (dig g m i : ℝ) = (m : ℝ) := by
    exact_mod_cast hsd
  congr 1
  simp only [sum_sub_distrib, zero_add, ← mul_sum]
  have : ∑ i ∈ range T, (c : ℝ) * (g : ℝ) ^ (K + k) / q * (g : ℝ) ^ i * (dig g m i : ℝ) =
      (c : ℝ) * (g : ℝ) ^ (K + k) / q * (m : ℝ) := by
    rw [← hsdR, mul_sum]; refine sum_congr rfl (fun i _ => by ring)
  rw [this, hn]
  push_cast
  ring

/-- Pigeonhole on `g^i mod q`: for `q ≥ 1` there are `a ≥ 0` and `P ≥ 1` with
`q ∣ g^a (g^P - 1)`. (This replaces the paper's factorisation `q = q_g q'`,
`P = ord_{q'}(g)`: it is all the reduction uses.) -/
theorem exists_dvd_pow_mul (g q : ℕ) (hq : 1 ≤ q) :
    ∃ a P : ℕ, 0 < P ∧ (q : ℤ) ∣ (g : ℤ) ^ a * ((g : ℤ) ^ P - 1) := by
  obtain ⟨x, hx, y, hy, hxy, hf⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := range (q + 1)) (t := range q) (f := fun i => g ^ i % q) (by simp)
    (fun i _ => mem_range.2 (Nat.mod_lt _ (by omega)))
  have key : ∀ x y : ℕ, x < y → g ^ x % q = g ^ y % q →
      ∃ a P : ℕ, 0 < P ∧ (q : ℤ) ∣ (g : ℤ) ^ a * ((g : ℤ) ^ P - 1) := by
    intro x y hlt h
    refine ⟨x, y - x, by omega, ?_⟩
    have := Nat.modEq_iff_dvd.mp (show g ^ x ≡ g ^ y [MOD q] from h)
    rw [mul_sub, mul_one, ← pow_add, show x + (y - x) = y by omega]
    exact_mod_cast this
  rcases lt_or_gt_of_ne hxy with h | h
  · exact key x y h hf
  · exact key y x h hf.symm

theorem norm_eC (x : ℝ) : ‖eC x‖ = 1 := by
  unfold eC
  rw [show 2 * (Real.pi : ℂ) * Complex.I * x = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

theorem eC_sub_int (x : ℝ) (z : ℤ) : eC (x - z) = eC x := by
  rw [sub_eq_add_neg, eC_add]
  have : eC (-(z : ℝ)) = 1 := by
    unfold eC; rw [Complex.exp_eq_one_iff]; exact ⟨-z, by push_cast; ring⟩
  rw [this, mul_one]

/-- Theorem `thm:criterion`, displayed bound, for one frequency `c/q`. -/
theorem saving_fixed_c (hg : 2 ≤ g) (α : ℝ) (φ : (Fin (k + 1) → ℕ) → ℤ) (hφ : φ 0 = 0)
    (hcrit : ¬ Criterion g k α φ) (q : ℕ) (hq : 1 ≤ q) (c : ℤ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ ∃ C : ℝ, ∀ N : ℕ, 1 ≤ N →
      ‖∑ n ∈ range N, eC (α * Phi g (k + 1) φ n - (c : ℝ) * (n : ℝ) / q)‖ ≤
        C * (N : ℝ) ^ (1 - δ) := by
  obtain ⟨a, P, hP, z, hz⟩ := exists_dvd_pow_mul g q hq
  set S := g ^ (a + k) with hS
  set γ : ℝ := (c : ℝ) * (g : ℝ) ^ (a + k) / q with hγdef
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  have hγ : ∃ z' : ℤ, γ * ((g : ℝ) ^ P - 1) = z' := by
    refine ⟨c * g ^ k * z, ?_⟩
    have hzR : (q : ℝ) * z = (g : ℝ) ^ a * ((g : ℝ) ^ P - 1) := by exact_mod_cast hz.symm
    have e : (c : ℝ) * ((g : ℝ) ^ a * (g : ℝ) ^ k) / q * ((g : ℝ) ^ P - 1) =
        c * (g : ℝ) ^ k * ((g : ℝ) ^ a * ((g : ℝ) ^ P - 1)) / q := by ring
    rw [hγdef, pow_add, e, ← hzR]; push_cast
    field_simp
  obtain ⟨δ, hδ0, hδ1, C', hC'⟩ := power_saving_of_not_criterion hg α γ φ hφ hP hγ hcrit
  have hSpos : 0 < S := Nat.pow_pos (NeZero.pos g)
  refine ⟨δ, hδ0, hδ1, (S : ℝ) * max C' 0 + S, fun N hN => ?_⟩
  set F : ℕ → ℂ := fun n => eC (α * Phi g (k + 1) φ n - (c : ℝ) * (n : ℝ) / q) with hF
  have hNpow : (1 : ℝ) ≤ (N : ℝ) ^ (1 - δ) :=
    Real.one_le_rpow (by exact_mod_cast hN) (by linarith)
  set L := N / S with hL
  have hNsplit : N = S * L + N % S := (Nat.div_add_mod N S).symm
  have hLN : L ≤ N := Nat.div_le_self N S
  -- the tail of fewer than `S` terms
  have htail : ‖∑ i ∈ range (N % S), F (S * L + i)‖ ≤ S := by
    refine (norm_sum_le _ _).trans ?_
    simp only [hF, norm_eC, sum_const, card_range, nsmul_eq_mul, mul_one]
    exact_mod_cast (Nat.mod_lt N hSpos).le
  -- the main part, split into the `S` classes
  have hmain : ‖∑ u ∈ range (S * L), F u‖ ≤ (S : ℝ) * (max C' 0 * (N : ℝ) ^ (1 - δ)) := by
    rw [sum_range_mul_split S L F]
    refine (norm_sum_le _ _).trans ?_
    have hcl : ∀ n₁ ∈ range S, ‖∑ m ∈ range L, F (n₁ + S * m)‖ ≤ max C' 0 * (N : ℝ) ^ (1 - δ) := by
      intro n₁ hn₁
      have hn₁' : n₁ < g ^ (a + k) := mem_range.1 hn₁
      have hid : ∀ m ∈ range L, F (n₁ + S * m) =
          eC (α * ∑ p ∈ range a, φ (win g (k + 1) n₁ p) - (c : ℝ) * (n₁ : ℝ) / q) *
          runProd dbNext (wtC g α γ φ) (N + 1) 0 (st g k n₁ a) m := by
        intro m hm
        have hm' : m < L := mem_range.1 hm
        have hlt : n₁ + S * m < N := by
          have : S * m + S ≤ S * L := by
            rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hm'
          omega
        have hNg : N < g ^ N := Nat.lt_pow_self (by omega)
        exact split_identity hg α φ hφ c q a (N + 1) n₁ m hn₁'
          (lt_of_lt_of_le (hlt.trans hNg) (Nat.pow_le_pow_right (by omega) (by omega)))
          (lt_of_lt_of_le (lt_of_lt_of_le hm' (hLN.trans (Nat.lt_pow_self (by omega)).le))
            (Nat.pow_le_pow_right (by omega) (by omega)))
      rw [sum_congr rfl hid, ← mul_sum, norm_mul, norm_eC, one_mul]
      rcases Nat.eq_zero_or_pos L with hL0 | hL0
      · rw [hL0]; simp only [range_zero, sum_empty, norm_zero]
        exact mul_nonneg (le_max_right _ _) (by positivity)
      · have hlog : Nat.log g L + 1 ≤ N + 1 := by
          have := Nat.log_le_self g L; omega
        refine (hC' (st g k n₁ a) (N + 1) L hL0 hlog).trans ?_
        refine mul_le_mul (le_max_left _ _) ?_ (by positivity) (le_max_right _ _)
        exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hLN) (by linarith)
    refine (sum_le_sum hcl).trans ?_
    simp
  have hsplit : ∑ n ∈ range N, F n = ∑ u ∈ range (S * L), F u + ∑ i ∈ range (N % S), F (S * L + i) := by
    conv_lhs => rw [hNsplit]
    rw [sum_range_add]
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  have hS0 : (0 : ℝ) ≤ S := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hNpow hS0, le_max_right C' 0]

/-- **Theorem `thm:criterion`, the displayed power saving** (D12 §6, label `thm:criterion`):
if (eq:criterion) has no solution (`¬ Criterion g k α φ`, with `r = k + 1`, `φ(0) = 0`), then for
every `q ≥ 1` there are `δ ∈ (0, 1/2]` and `C` with
`max_{c ∈ ℤ} |Σ_{n<N} e(αΦ_r(n) - cn/q)| ≤ C N^{1-δ}` for all `N ≥ 1`.
Covers: the reduction step (via `split_identity`) and the transfer-matrix bound (D12Crit
`power_saving_of_not_criterion`), uniformly in `c`. Not covered here: the converse direction
and the final sentence (`α = t/b`, via Proposition `prop:equiv`, external input). -/
theorem criterion_saving (hg : 2 ≤ g) (α : ℝ) (φ : (Fin (k + 1) → ℕ) → ℤ) (hφ : φ 0 = 0)
    (hcrit : ¬ Criterion g k α φ) (q : ℕ) (hq : 1 ≤ q) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ ∃ C : ℝ, ∀ (c : ℤ) (N : ℕ), 1 ≤ N →
      ‖∑ n ∈ range N, eC (α * Phi g (k + 1) φ n - (c : ℝ) * (n : ℝ) / q)‖ ≤
        C * (N : ℝ) ^ (1 - δ) := by
  choose δf hδf0 hδf1 Cf hCf using fun i : ℕ => saving_fixed_c hg α φ hφ hcrit q hq (i : ℤ)
  have hne : (range q).Nonempty := ⟨0, mem_range.2 (by omega)⟩
  set δ := (range q).inf' hne δf with hδ
  have hδle : ∀ i ∈ range q, δ ≤ δf i := fun i hi => inf'_le _ hi
  obtain ⟨i₀, hi₀, hδi₀⟩ := exists_mem_eq_inf' hne δf
  refine ⟨δ, by rw [hδ, hδi₀]; exact hδf0 i₀, by rw [hδ, hδi₀]; exact hδf1 i₀,
    ∑ i ∈ range q, max (Cf i) 0, fun c N hN => ?_⟩
  set i := (c % q).toNat with hi
  have hqZ : (0 : ℤ) < q := by exact_mod_cast hq
  have hi0 : 0 ≤ c % q := Int.emod_nonneg _ hqZ.ne'
  have hiq : i < q := by
    have := Int.emod_lt_of_pos c hqZ; omega
  have hci : c = (i : ℤ) + q * (c / q) := by
    rw [hi, Int.toNat_of_nonneg hi0]; exact (Int.emod_add_mul_ediv c q).symm
  have hterm : ∀ n ∈ range N, eC (α * Phi g (k + 1) φ n - (c : ℝ) * (n : ℝ) / q) =
      eC (α * Phi g (k + 1) φ n - ((i : ℤ) : ℝ) * (n : ℝ) / q) := by
    intro n _
    set t := c / q
    conv_rhs => rw [← eC_sub_int _ (t * n)]
    congr 1
    rw [hci]; push_cast; field_simp; ring
  rw [sum_congr rfl hterm]
  have hNpos : (1 : ℝ) ≤ N := by exact_mod_cast hN
  refine (hCf i N hN).trans ?_
  calc Cf i * (N : ℝ) ^ (1 - δf i) ≤ max (Cf i) 0 * (N : ℝ) ^ (1 - δ) := by
        refine mul_le_mul (le_max_left _ _) ?_ (by positivity) (le_max_right _ _)
        exact Real.rpow_le_rpow_of_exponent_le hNpos (by linarith [hδle i (mem_range.2 hiq)])
    _ ≤ (∑ i ∈ range q, max (Cf i) 0) * (N : ℝ) ^ (1 - δ) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact single_le_sum (f := fun i => max (Cf i) 0) (fun j _ => le_max_right _ _)
          (mem_range.2 hiq)

end Reduction

/-! ## Part 2: the converse of Theorem `thm:criterion` (Example `ex:nonuniform`(3)) -/

section Converse

variable {g k : ℕ} [NeZero g]

omit [NeZero g] in
/-- `g^m - 1 = (g - 1) Σ_{i<m} g^i`, so `β(g^m - 1) ∈ ℤ` when `(g - 1)β ∈ ℤ`. -/
theorem beta_pow_sub_one (β : ℝ) (z₀ : ℤ) (hz₀ : ((g : ℝ) - 1) * β = z₀) (m : ℕ) :
    ∃ z : ℤ, β * ((g : ℝ) ^ m - 1) = z := by
  refine ⟨z₀ * ∑ i ∈ range m, (g : ℤ) ^ i, ?_⟩
  push_cast
  rw [← hz₀, ← geom_sum_mul]; ring

/-- **The telescoped form of (eq:criterion).** If (eq:criterion) holds with `ψ`, `β`, then for
every `n`, `αΦ_r(n) = βn - ψ(ε_0(n), …, ε_{k-1}(n)) + Z` for an integer `Z`. -/
theorem criterion_telescope (hg : 2 ≤ g) (α : ℝ) (φ : (Fin (k + 1) → ℕ) → ℤ) (hφ : φ 0 = 0)
    (ψ : (Fin k → Fin g) → ℝ) (hψ : ψ 0 = 0) (β : ℝ) (z₀ : ℤ) (hz₀ : ((g : ℝ) - 1) * β = z₀)
    (hrel : ∀ (w : Fin k → Fin g) (a : Fin g), ∃ n : ℤ,
      α * φ (blk w a) = ψ (dbNext w a) - ψ w + β * (blk w a 0 : ℝ) + n) (n : ℕ) :
    ∃ Z : ℤ, α * Phi g (k + 1) φ n = β * n - ψ (st g k n 0) + Z := by
  choose zf hzf using hrel
  set M := n + 1
  have hM : n < g ^ M := lt_trans (Nat.lt_succ_self n) (Nat.lt_pow_self (by omega))
  have hdig : ∀ m, ((⟨dig g n (m + k), Nat.mod_lt _ (NeZero.pos g)⟩ : Fin g) : ℕ) =
      dig g n (m + k) := fun m => rfl
  have hstep : ∀ m, α * φ (win g (k + 1) n m) = ψ (st g k n (m + 1)) - ψ (st g k n m) +
      β * (dig g n m : ℝ) + zf (st g k n m) ⟨dig g n (m + k), Nat.mod_lt _ (NeZero.pos g)⟩ := by
    intro m
    have h := hzf (st g k n m) ⟨dig g n (m + k), Nat.mod_lt _ (NeZero.pos g)⟩
    rw [blk_st n m _ (hdig m), dbNext_st n m _ (hdig m)] at h
    rw [h]; simp [win]
  have hend : st g k n M = 0 := by
    funext t; apply Fin.ext; simp only [st]
    rw [dig_eq_zero_of_lt (lt_of_lt_of_le hM (Nat.pow_le_pow_right (NeZero.pos g) (by omega)))]
    rfl
  -- `β Σ ε_m(n) = β n - (integer)`
  obtain ⟨zs, hzs⟩ : ∃ zs : ℤ, β * ∑ m ∈ range M, (dig g n m : ℝ) = β * n - zs := by
    choose zp hzp using fun m => beta_pow_sub_one (g := g) β z₀ hz₀ m
    refine ⟨∑ m ∈ range M, (dig g n m : ℤ) * zp m, ?_⟩
    have hsd : (∑ m ∈ range M, (g : ℝ) ^ m * (dig g n m : ℝ)) = n := by
      exact_mod_cast sum_digits (g := g) M n hM
    rw [← hsd]; push_cast
    rw [mul_sum, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl (fun m _ => ?_)
    rw [← hzp m]; ring
  refine ⟨∑ m ∈ range M, zf (st g k n m) ⟨dig g n (m + k), Nat.mod_lt _ (NeZero.pos g)⟩ - zs, ?_⟩
  rw [Phi_eq_sum_range φ hφ hg hM]
  push_cast
  rw [mul_sum, sum_congr rfl (fun m _ => hstep m), sum_add_distrib, sum_add_distrib,
    sum_range_sub (fun m => ψ (st g k n m)), hend, hψ, ← mul_sum, hzs]
  ring

/-- **Converse of Theorem `thm:criterion`** (D12 §6, proof of `thm:criterion`, first sentence, via
Example `ex:nonuniform`(3)): if (eq:criterion) holds, then `f = e(αΦ_r)` is
`f(n) = e(βn) e(-ψ(ε_0(n), …, ε_{k-1}(n)))`, it is periodic with period `(g - 1) g^k`
(`k = r - 1`), and it correlates with the periodic sequence `f` itself:
`(1/N) Σ_{n<N} f(n) \overline{f(n)} = 1` for every `N ≥ 1`. -/
theorem criterion_periodic (hg : 2 ≤ g) (α : ℝ) (φ : (Fin (k + 1) → ℕ) → ℤ) (hφ : φ 0 = 0)
    (hcrit : Criterion g k α φ) :
    (∃ ψ : (Fin k → Fin g) → ℝ, ∃ β : ℝ, ∀ n : ℕ,
        eC (α * Phi g (k + 1) φ n) = eC (β * n) * eC (-ψ (st g k n 0))) ∧
    (∀ n : ℕ, eC (α * Phi g (k + 1) φ (n + (g - 1) * g ^ k)) = eC (α * Phi g (k + 1) φ n)) ∧
    (∀ N : ℕ, 1 ≤ N → (1 / (N : ℂ)) * ∑ n ∈ range N,
        eC (α * Phi g (k + 1) φ n) * (starRingEnd ℂ) (eC (α * Phi g (k + 1) φ n)) = 1) := by
  obtain ⟨ψ, hψ, β, ⟨z₀, hz₀⟩, hrel⟩ := hcrit
  have hform : ∀ n : ℕ, eC (α * Phi g (k + 1) φ n) = eC (β * n) * eC (-ψ (st g k n 0)) := by
    intro n
    obtain ⟨Z, hZ⟩ := criterion_telescope hg α φ hφ ψ hψ β z₀ hz₀ hrel n
    rw [hZ, ← eC_add, show β * n - ψ (st g k n 0) + Z = (β * n + -ψ (st g k n 0)) - (-Z : ℤ) by
      push_cast; ring, eC_sub_int]
  refine ⟨⟨ψ, β, hform⟩, fun n => ?_, fun N hN => ?_⟩
  · rw [hform, hform]
    have hst : st g k (n + (g - 1) * g ^ k) 0 = st g k n 0 := by
      funext t; apply Fin.ext; simp only [st]
      rw [show n + (g - 1) * g ^ k = (g - 1) * g ^ k + n by ring]
      exact dig_add_mul_pow_low (NeZero.pos g) (g - 1) n (by simp)
    rw [hst]
    congr 1
    have hg1 : ((g - 1 : ℕ) : ℝ) = (g : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    rw [show β * ((n + (g - 1) * g ^ k : ℕ) : ℝ) = β * n - (-(z₀ * g ^ k) : ℤ) by
      push_cast; rw [hg1, ← hz₀]; ring, eC_sub_int]
  · have hone : ∀ n ∈ range N, eC (α * Phi g (k + 1) φ n) *
        (starRingEnd ℂ) (eC (α * Phi g (k + 1) φ n)) = 1 := by
      intro n _
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_eC]; simp
    rw [sum_congr rfl hone, sum_const, card_range, nsmul_eq_mul, mul_one]
    have : (N : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    field_simp

end Converse

/-! ## Part 4: Lemma `lem:tr`, the bound `5 X^{1/2}` -/

section LemTr

theorem chi_concat (A n j : ℕ) (hA : 2 ∣ A) (hn : n < 2 ^ j) :
    chi (A * 2 ^ j + n) = chi (A * 2 ^ j) * chi n := by
  unfold chi; rw [u10_concat A n j hA hn, zpow_add₀ (by norm_num)]

theorem chi_sq (n : ℕ) : chi n * chi n = 1 := by
  unfold chi; rw [← zpow_add₀ (by norm_num), ← two_mul, zpow_mul]; norm_num

theorem norm_chi (n : ℕ) : ‖(chi n : ℂ)‖ = 1 := by
  have h := chi_sq n
  have : |chi n| = 1 := by
    have h2 : |chi n| * |chi n| = 1 := by rw [← abs_mul, h, abs_one]
    nlinarith [abs_nonneg (chi n)]
  rw [Complex.norm_real, Real.norm_eq_abs, this]

/-- `|P_j(θ)| ≤ (√2)^{j+1}` for every `j ≥ 0` (from `golay` for `j ≥ 1`; `P_0 = 1`). -/
theorem norm_Pk_le (j : ℕ) (θ : ℝ) : ‖Pk j θ‖ ≤ Real.sqrt 2 ^ (j + 1) := by
  have hs : (0 : ℝ) ≤ Real.sqrt 2 ^ (j + 1) := by positivity
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · have : Pk 0 θ = 1 := by
      have h0 : u10 0 = 0 := by decide
      simp [Pk, chi, h0, eC]
    rw [this, norm_one, zero_add, pow_one]
    exact Real.one_lt_sqrt_two.le
  · have hg := golay j hj θ
    have hle : ‖Pk j θ‖ ^ 2 ≤ (Real.sqrt 2 ^ (j + 1)) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, ← pow_mul, show (j + 1) * 2 = 2 * (j + 1) by ring,
        pow_mul, Real.sq_sqrt (by norm_num)]
      linarith [Complex.normSq_nonneg (Qk j θ)]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) hs (by norm_num)).1 hle

/-- The block sum: for `A` even, `Σ_{n<2^j} χ(A2^j+n) e(θ(A2^j+n)) = χ(A2^j) e(θA2^j) P_j(θ)`. -/
theorem block_eq (A j : ℕ) (hA : 2 ∣ A) (θ : ℝ) :
    ∑ n ∈ range (2 ^ j), (chi (A * 2 ^ j + n) : ℂ) * eC (θ * ((A * 2 ^ j + n : ℕ) : ℝ)) =
      (chi (A * 2 ^ j) : ℂ) * eC (θ * ((A * 2 ^ j : ℕ) : ℝ)) * Pk j θ := by
  unfold Pk
  rw [mul_sum]
  refine sum_congr rfl (fun n hn => ?_)
  rw [chi_concat A n j hA (mem_range.1 hn)]
  rw [show θ * ((A * 2 ^ j + n : ℕ) : ℝ) = θ * ((A * 2 ^ j : ℕ) : ℝ) + θ * (n : ℝ) by
    push_cast; ring, eC_add]
  push_cast; ring

/-- The dyadic decomposition, by induction on the number of digits: if `2^J ∣ B` and
`X < 2^J`, the sum over `[B, B + X)` is at most `Σ_{j<J} (√2)^{j+1}`. -/
theorem dyadic_bound (θ : ℝ) (J : ℕ) : ∀ B X : ℕ, 2 ^ J ∣ B → X < 2 ^ J →
    ‖∑ n ∈ range X, (chi (B + n) : ℂ) * eC (θ * ((B + n : ℕ) : ℝ))‖ ≤
      ∑ j ∈ range J, Real.sqrt 2 ^ (j + 1) := by
  induction J with
  | zero => intro B X _ hX; simp at hX; simp [hX]
  | succ J ih =>
    intro B X hB hX
    have hB' : 2 ^ J ∣ B := (pow_dvd_pow 2 (Nat.le_succ J)).trans hB
    rw [sum_range_succ]
    rcases lt_or_ge X (2 ^ J) with hXJ | hXJ
    · exact (ih B X hB' hXJ).trans (le_add_of_nonneg_right (by positivity))
    · obtain ⟨X', rfl⟩ : ∃ X', X = 2 ^ J + X' := ⟨X - 2 ^ J, by omega⟩
      have hX' : X' < 2 ^ J := by rw [pow_succ] at hX; omega
      rw [sum_range_add]
      have hA1 : ‖∑ n ∈ range (2 ^ J), (chi (B + n) : ℂ) * eC (θ * ((B + n : ℕ) : ℝ))‖ ≤
          Real.sqrt 2 ^ (J + 1) := by
        obtain ⟨C, hC⟩ := hB
        have hA : 2 ∣ 2 * C := dvd_mul_right 2 C
        have hBe : B = 2 * C * 2 ^ J := by rw [hC, pow_succ]; ring
        rw [hBe, block_eq (2 * C) J hA θ, norm_mul, norm_mul, norm_chi, norm_eC, one_mul, one_mul]
        exact norm_Pk_le J θ
      have hA2 : ‖∑ n ∈ range X', (chi (B + (2 ^ J + n)) : ℂ) *
          eC (θ * ((B + (2 ^ J + n) : ℕ) : ℝ))‖ ≤ ∑ j ∈ range J, Real.sqrt 2 ^ (j + 1) := by
        have := ih (B + 2 ^ J) X' (dvd_add hB' dvd_rfl) hX'
        simpa [add_assoc] using this
      linarith [norm_add_le (∑ n ∈ range (2 ^ J), (chi (B + n) : ℂ) * eC (θ * ((B + n : ℕ) : ℝ)))
        (∑ n ∈ range X', (chi (B + (2 ^ J + n)) : ℂ) * eC (θ * ((B + (2 ^ J + n) : ℕ) : ℝ)))]

/-- **Lemma `lem:tr`** (D12 §9, label `lem:tr`): for every integer `X ≥ 0` and real `θ`,
`|Σ_{n<X} TM(n) r(n) e(θn)| ≤ 5 X^{1/2}`, with `TM(n) r(n) = χ(n) = (-1)^{u_10(n)}`
(D12Blocks `TM_mul_RS`). The second sentence (no correlation with periodic sequences) is not
formalized here. -/
theorem lem_tr (X : ℕ) (θ : ℝ) :
    ‖∑ n ∈ range X, (chi n : ℂ) * eC (θ * (n : ℝ))‖ ≤ 5 * Real.sqrt X := by
  rcases Nat.eq_zero_or_pos X with rfl | hX
  · simp
  set s := Real.sqrt 2 with hs
  have hs2 : s * s = 2 := Real.mul_self_sqrt (by norm_num)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg 2
  have hs14 : 1.4 ≤ s := by nlinarith
  have hs15 : s ≤ 1.4143 := by nlinarith
  -- `Σ_{j<J} s^{j+1} ≤ 3.5 s^J`
  have hgeo : ∀ J : ℕ, ∑ j ∈ range J, s ^ (j + 1) ≤ 3.5 * s ^ J := by
    intro J
    induction J with
    | zero => norm_num
    | succ J ih =>
      rw [sum_range_succ, pow_succ]
      have : 0 ≤ s ^ J := by positivity
      nlinarith
  set J := Nat.log 2 X with hJ
  have hXlt : X < 2 ^ (J + 1) := Nat.lt_pow_succ_log_self (by norm_num) X
  have hXge : 2 ^ J ≤ X := Nat.pow_log_le_self 2 (by omega)
  have h1 := dyadic_bound θ (J + 1) 0 X (dvd_zero _) hXlt
  simp only [zero_add] at h1
  refine h1.trans ((hgeo (J + 1)).trans ?_)
  have hsJ : s ^ J ≤ Real.sqrt X := by
    rw [Real.le_sqrt (by positivity) (by positivity), ← pow_mul, mul_comm, pow_mul, hs,
      Real.sq_sqrt (by norm_num)]
    exact_mod_cast hXge
  have hsqX : 0 ≤ Real.sqrt X := Real.sqrt_nonneg _
  rw [pow_succ]
  nlinarith [mul_le_mul_of_nonneg_left hsJ (show (0 : ℝ) ≤ 3.5 * s by positivity),
    mul_le_mul_of_nonneg_right hs15 hsqX]

end LemTr

/-! ## Part 5b: Lemma `lem:coupled_c2d`, the change of variables -/

section C2D

/-- `⌊2^w {x}⌋ = ⌊2^w x⌋ mod 2^w` for real `x`. -/
theorem floor_fract_mul (w : ℕ) (x : ℝ) :
    ⌊(2 : ℝ) ^ w * Int.fract x⌋ = ⌊(2 : ℝ) ^ w * x⌋ % (2 ^ w : ℤ) := by
  have hp : (0 : ℝ) < 2 ^ w := by positivity
  have hpZ : (0 : ℤ) < 2 ^ w := by positivity
  have e1 : (2 : ℝ) ^ w * Int.fract x = (2 : ℝ) ^ w * x - ((2 ^ w * ⌊x⌋ : ℤ) : ℝ) := by
    rw [Int.fract]; push_cast; ring
  rw [e1, Int.floor_sub_intCast]
  set r := ⌊(2 : ℝ) ^ w * x⌋ - 2 ^ w * ⌊x⌋
  have hr0 : 0 ≤ r := by
    have : ((2 ^ w * ⌊x⌋ : ℤ) : ℝ) ≤ (2 : ℝ) ^ w * x := by
      push_cast; exact mul_le_mul_of_nonneg_left (Int.floor_le x) hp.le
    have := Int.le_floor.2 this; simp only [r]; omega
  have hr1 : r < 2 ^ w := by
    have : (2 : ℝ) ^ w * x < ((2 ^ w * (⌊x⌋ + 1) : ℤ) : ℝ) := by
      push_cast; exact mul_lt_mul_of_pos_left (Int.lt_floor_add_one x) hp
    have := Int.floor_lt.2 this; simp only [r]; linarith
  rw [show ⌊(2 : ℝ) ^ w * x⌋ = r + 2 ^ w * ⌊x⌋ by simp only [r]; ring,
    Int.add_mul_emod_self_left, Int.emod_eq_of_lt hr0 hr1]

/-- **The change of variables in Lemma `lem:coupled_c2d`** (D12 §8, label `lem:coupled_c2d`), at
one vertex `ω` of the cube. Write `z = (y + u)/2^w`, `h_i = (m_i + v_i)/2^w` and
`2^w N* = N₀ + ν`; put `a = ω·m ∈ ℤ`, `b = ω·v ∈ ℝ` (so `z + ω·h = (y + a + u + b)/2^w`),
`c_ω = ⌊u + b⌋` and `d_ω = -⌊ν - u - b⌋`. Then
`⌊2^w{z + ω·h}⌋ = (y + ω·m + c_ω) mod 2^w` and
`⌊2^w{N* - z - ω·h}⌋ = (N₀ - d_ω - y - ω·m) mod 2^w`. -/
theorem c2d_vertex (w : ℕ) (N₀ y a : ℤ) (u b ν : ℝ) :
    ⌊(2 : ℝ) ^ w * Int.fract ((y + a + u + b) / 2 ^ w)⌋ = (y + a + ⌊u + b⌋) % (2 ^ w : ℤ) ∧
    ⌊(2 : ℝ) ^ w * Int.fract ((N₀ + ν) / 2 ^ w - (y + a + u + b) / 2 ^ w)⌋ =
      (N₀ - (-⌊ν - u - b⌋) - y - a) % (2 ^ w : ℤ) := by
  have hp : (2 : ℝ) ^ w ≠ 0 := by positivity
  constructor
  · rw [floor_fract_mul, mul_div_cancel₀ _ hp,
      show (y : ℝ) + a + u + b = (u + b) + ((y + a : ℤ) : ℝ) by push_cast; ring,
      Int.floor_add_intCast]
    congr 1; ring
  · rw [floor_fract_mul, show (2 : ℝ) ^ w * ((N₀ + ν) / 2 ^ w - (y + a + u + b) / 2 ^ w) =
        (ν - u - b) + ((N₀ - y - a : ℤ) : ℝ) by field_simp; push_cast; ring,
      Int.floor_add_intCast]
    congr 1; ring

/-- `f^{(w)}_{N,α}(x) = e(α(s(x mod 2^w) - s((N - x) mod 2^w)))` on `ℤ/2^wℤ` (§8.1). -/
noncomputable def fw (w : ℕ) (N : ℤ) (α : ℝ) (x : ℤ) : ℂ :=
  eC (α * (s2 (x % (2 ^ w : ℤ)).toNat - s2 ((N - x) % (2 ^ w : ℤ)).toNat))

/-- `F^♮(z) = e(α(s(⌊2^w{z}⌋) - s(⌊2^w{N* - z}⌋)))` (Lemma `lem:coupled_c2d`). -/
noncomputable def Fnat (w : ℕ) (Nstar α : ℝ) (z : ℝ) : ℂ :=
  eC (α * (s2 (⌊(2 : ℝ) ^ w * Int.fract z⌋).toNat -
    s2 (⌊(2 : ℝ) ^ w * Int.fract (Nstar - z)⌋).toNat))

/-- **Lemma `lem:coupled_c2d`, the pointwise identity** `F^♮(z + ω·h) = g_ω(y + ω·m)` with
`g_ω(x) = f^{(w)}_{N_ω,α}(x + c_ω)`, `N_ω = N₀ - d_ω + c_ω`, `c_ω = ⌊u + ω·v⌋`,
`d_ω = -⌊ν - u - ω·v⌋` (notation of `c2d_vertex`). Not covered: the averaging and the
Gowers–Cauchy–Schwarz step of the proof. -/
theorem c2d_identity (w : ℕ) (α : ℝ) (N₀ y a : ℤ) (u b ν : ℝ) :
    Fnat w ((N₀ + ν) / 2 ^ w) α ((y + a + u + b) / 2 ^ w) =
      fw w (N₀ - (-⌊ν - u - b⌋) + ⌊u + b⌋) α (y + a + ⌊u + b⌋) := by
  obtain ⟨h1, h2⟩ := c2d_vertex w N₀ y a u b ν
  unfold Fnat fw
  rw [h1, h2]
  congr 4
  ring_nf

end C2D

/-! ## Part 3: Proposition `prop:bad`, the exponent arithmetic

Notation: `G = g ≥ 2`, `x = δL = δ log_g X`, so `X^{cδ} = G^{c x}`. The §4.1 parameters enter only
through `ρ ≤ 0.02x`, `ρ₁ ≤ 0.0005x`, `W ≤ x`, `τ = G^{-⌊0.2x⌋}`, `S ≤ Y₀ = G^{0.005x}`,
`H_co = G^{⌊0.2x⌋}`. Each lemma below is the last line of the corresponding part of the proof of
`prop:bad` (the displayed final proportion) turned into the stated power of `X`. -/

section BadExponents

variable {g : ℕ}

theorem rpow_mono (hg : 2 ≤ g) {a b : ℝ} (h : a ≤ b) : (g : ℝ) ^ a ≤ (g : ℝ) ^ b :=
  Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ g)) h

theorem rpow_mul3 (hg : 2 ≤ g) (a b c : ℝ) :
    (g : ℝ) ^ a * (g : ℝ) ^ b * (g : ℝ) ^ c = (g : ℝ) ^ (a + b + c) := by
  have hG : (0 : ℝ) < g := by exact_mod_cast (by omega : 0 < g)
  rw [Real.rpow_add hG, Real.rpow_add hG]

/-- `τ = G^{-⌊0.2x⌋} ≤ G^{1 - 0.2x}`. -/
theorem tau_le (hg : 2 ≤ g) (x : ℝ) :
    (g : ℝ) ^ (-(⌊0.2 * x⌋ : ℝ)) ≤ (g : ℝ) ^ (1 - 0.2 * x) :=
  rpow_mono hg (by linarith [Int.lt_floor_add_one (0.2 * x)])

/-- The common core: `S τ G^{e} ≤ G^{1 + 0.005x - 0.2x + e'}` when `S ≤ G^{0.005x}`, `e ≤ e'`. -/
theorem core_bound (hg : 2 ≤ g) (x S e e' : ℝ) (_hS0 : 0 ≤ S) (hS : S ≤ (g : ℝ) ^ (0.005 * x))
    (he : e ≤ e') :
    S * (g : ℝ) ^ (-(⌊0.2 * x⌋ : ℝ)) * (g : ℝ) ^ e ≤ (g : ℝ) ^ (0.005 * x + (1 - 0.2 * x) + e') := by
  rw [← rpow_mul3 hg]
  have hG : (0 : ℝ) < g := by exact_mod_cast (by omega : 0 < g)
  exact mul_le_mul (mul_le_mul hS (tau_le hg x) (Real.rpow_nonneg hG.le _)
    (Real.rpow_nonneg hG.le _)) (rpow_mono hg he) (Real.rpow_nonneg hG.le _)
    (mul_nonneg (Real.rpow_nonneg hG.le _) (Real.rpow_nonneg hG.le _))

/-- **`prop:bad`(a), final line** (D12 §4, label `prop:bad`): with `ρ ≤ 0.02x`, `ρ₁ ≤ 0.0005x`,
`S ≤ X^{0.005δ}`, `τ = g^{-⌊0.2δL⌋}`:
`64 g^{r+2} S τ g^{5.25ρ+ρ₁} ≤ 64 g^{r+3} X^{(0.005+0.105+0.0005-0.20)δ} ≤ 64 g^{r+3} X^{-0.089δ}`.
Covered: the exponent arithmetic of the last display of (a). Not covered: the passage from
the explicit count `prop_bad_a` (D12Blocks) to that display. -/
theorem bad_a_exponent (hg : 2 ≤ g) (r ρ ρ₁ : ℕ) (x S : ℝ) (hS0 : 0 ≤ S)
    (hS : S ≤ (g : ℝ) ^ (0.005 * x)) (hρ : (ρ : ℝ) ≤ 0.02 * x) (hρ₁ : (ρ₁ : ℝ) ≤ 0.0005 * x) :
    64 * (g : ℝ) ^ (r + 2) * S * (g : ℝ) ^ (-(⌊0.2 * x⌋ : ℝ)) * (g : ℝ) ^ (5.25 * ρ + ρ₁ : ℝ) ≤
      64 * (g : ℝ) ^ (r + 3) * (g : ℝ) ^ (-0.089 * x) := by
  have hG : (0 : ℝ) < g := by exact_mod_cast (by omega : 0 < g)
  have h := core_bound hg x S (5.25 * ρ + ρ₁) (0.105 * x + 0.0005 * x) hS0 hS (by linarith)
  have h2 : (g : ℝ) ^ (0.005 * x + (1 - 0.2 * x) + (0.105 * x + 0.0005 * x)) ≤
      (g : ℝ) ^ (1 : ℝ) * (g : ℝ) ^ (-0.089 * x) := by
    rw [← Real.rpow_add hG]
    -- the exponent: 0.005 + 0.105 + 0.0005 - 0.20 = -0.0895 ≤ -0.089 (needs `x ≥ 0`)
    by_cases hx : 0 ≤ x
    · exact rpow_mono hg (by linarith)
    · -- for `x < 0` the hypotheses force `ρ ≤ 0.02 x < 0`, impossible
      exact absurd (le_trans (Nat.cast_nonneg ρ) hρ) (by linarith)
  rw [Real.rpow_one] at h2
  calc 64 * (g : ℝ) ^ (r + 2) * S * (g : ℝ) ^ (-(⌊0.2 * x⌋ : ℝ)) * (g : ℝ) ^ (5.25 * ρ + ρ₁ : ℝ)
      = 64 * (g : ℝ) ^ (r + 2) * (S * (g : ℝ) ^ (-(⌊0.2 * x⌋ : ℝ)) *
          (g : ℝ) ^ (5.25 * ρ + ρ₁ : ℝ)) := by ring
    _ ≤ 64 * (g : ℝ) ^ (r + 2) * ((g : ℝ) * (g : ℝ) ^ (-0.089 * x)) :=
        mul_le_mul_of_nonneg_left (h.trans h2) (by positivity)
    _ = 64 * (g : ℝ) ^ (r + 3) * (g : ℝ) ^ (-0.089 * x) := by ring

/-- **`prop:bad`(c), final line**: `τ S g^{3.25ρ+ρ₁+r+2} ≤ g^{r+3} X^{-0.1295δ} ≤ g^{r+3} X^{-0.12δ}`,
and the other term `X^{-9.9δ} ≤ X^{-0.12δ}` (for `x ≥ 0`). -/
theorem bad_c_exponent (hg : 2 ≤ g) (r ρ ρ₁ : ℕ) (x S : ℝ) (hx : 0 ≤ x) (hS0 : 0 ≤ S)
    (hS : S ≤ (g : ℝ) ^ (0.005 * x)) (hρ : (ρ : ℝ) ≤ 0.02 * x) (hρ₁ : (ρ₁ : ℝ) ≤ 0.0005 * x) :
    S * (g : ℝ) ^ (-(⌊0.2 * x⌋ : ℝ)) * (g : ℝ) ^ (3.25 * ρ + ρ₁ : ℝ) * (g : ℝ) ^ (r + 2) ≤
      (g : ℝ) ^ (r + 3) * (g : ℝ) ^ (-0.12 * x) ∧
    (g : ℝ) ^ (-9.9 * x) ≤ (g : ℝ) ^ (-0.12 * x) := by
  have hG : (0 : ℝ) < g := by exact_mod_cast (by omega : 0 < g)
  refine ⟨?_, rpow_mono hg (by linarith)⟩
  have h := core_bound hg x S (3.25 * ρ + ρ₁) (0.065 * x + 0.0005 * x) hS0 hS (by linarith)
  have h2 : (g : ℝ) ^ (0.005 * x + (1 - 0.2 * x) + (0.065 * x + 0.0005 * x)) ≤
      (g : ℝ) ^ (1 : ℝ) * (g : ℝ) ^ (-0.12 * x) := by
    rw [← Real.rpow_add hG]; exact rpow_mono hg (by linarith)
  rw [Real.rpow_one] at h2
  calc S * (g : ℝ) ^ (-(⌊0.2 * x⌋ : ℝ)) * (g : ℝ) ^ (3.25 * ρ + ρ₁ : ℝ) * (g : ℝ) ^ (r + 2)
      ≤ ((g : ℝ) * (g : ℝ) ^ (-0.12 * x)) * (g : ℝ) ^ (r + 2) :=
        mul_le_mul_of_nonneg_right (h.trans h2) (by positivity)
    _ = (g : ℝ) ^ (r + 3) * (g : ℝ) ^ (-0.12 * x) := by ring

/-- **`prop:bad`(d), final line**: with `g^B ≥ X^{19δ}`,
`g^{2ρ}(X^{-19δ} S g^{1.25ρ+ρ₁} + S g^{2ρ-B}) ≤ 2 X^{-18.9δ}` (the factor `g^{r+2}` of the first
term is a constant and is left out on both sides). -/
theorem bad_d_exponent (hg : 2 ≤ g) (ρ ρ₁ : ℕ) (x S B : ℝ) (hx : 0 ≤ x) (_hS0 : 0 ≤ S)
    (hS : S ≤ (g : ℝ) ^ (0.005 * x)) (hρ : (ρ : ℝ) ≤ 0.02 * x) (hρ₁ : (ρ₁ : ℝ) ≤ 0.0005 * x)
    (hB : 19 * x ≤ B) :
    (g : ℝ) ^ (2 * ρ : ℝ) * ((g : ℝ) ^ (-19 * x) * S * (g : ℝ) ^ (1.25 * ρ + ρ₁ : ℝ) +
      S * (g : ℝ) ^ (2 * ρ - B)) ≤ 2 * (g : ℝ) ^ (-18.9 * x) := by
  have hG : (0 : ℝ) < g := by exact_mod_cast (by omega : 0 < g)
  have t1 : (g : ℝ) ^ (2 * ρ : ℝ) * ((g : ℝ) ^ (-19 * x) * S * (g : ℝ) ^ (1.25 * ρ + ρ₁ : ℝ)) ≤
      (g : ℝ) ^ (-18.9 * x) := by
    calc _ ≤ (g : ℝ) ^ (2 * ρ : ℝ) * ((g : ℝ) ^ (-19 * x) * (g : ℝ) ^ (0.005 * x) *
          (g : ℝ) ^ (1.25 * ρ + ρ₁ : ℝ)) := by gcongr
      _ = (g : ℝ) ^ (2 * ρ + (-19 * x + 0.005 * x + (1.25 * ρ + ρ₁)) : ℝ) := by
          rw [rpow_mul3 hg, ← Real.rpow_add hG]
      _ ≤ _ := rpow_mono hg (by linarith)
  have t2 : (g : ℝ) ^ (2 * ρ : ℝ) * (S * (g : ℝ) ^ (2 * ρ - B)) ≤ (g : ℝ) ^ (-18.9 * x) := by
    calc _ ≤ (g : ℝ) ^ (2 * ρ : ℝ) * ((g : ℝ) ^ (0.005 * x) * (g : ℝ) ^ (2 * ρ - B)) := by gcongr
      _ = (g : ℝ) ^ (2 * ρ + 0.005 * x + (2 * ρ - B) : ℝ) := by
          rw [← mul_assoc, rpow_mul3 hg]
      _ ≤ _ := rpow_mono hg (by linarith)
  rw [mul_add]; linarith

/-- **`prop:bad`(e), final line**: with `H_co = G^{⌊0.2x⌋}`, the per-`j` proportion
`H_co (4X^{-19.8δ} + 2X^{-8.2δ}) ≤ 6 X^{-8δ} ≤ 6 X^{-7.7δ}` (for `x ≥ 0`); summing over `j ≤ s`
gives `≪ s X^{-7.7δ}`. Also the intermediate claim `q ≥ X^{8.2δ}`: if `b'_j ≥ 8.5W`,
`W ≥ x - 1`, `h ≤ G^{0.2x}`, `S ≤ G^{0.005x}` and `x ≥ 90`, then `G^{b'_j}/(hS) ≥ G^{8.2x}`. -/
theorem bad_e_exponent (hg : 2 ≤ g) (x : ℝ) (hx : 0 ≤ x) :
    (g : ℝ) ^ (⌊0.2 * x⌋ : ℝ) * (4 * (g : ℝ) ^ (-19.8 * x) + 2 * (g : ℝ) ^ (-8.2 * x)) ≤
      6 * (g : ℝ) ^ (-7.7 * x) := by
  have hG : (0 : ℝ) < g := by exact_mod_cast (by omega : 0 < g)
  have hf : (⌊0.2 * x⌋ : ℝ) ≤ 0.2 * x := Int.floor_le _
  have a1 : (g : ℝ) ^ (⌊0.2 * x⌋ : ℝ) * (g : ℝ) ^ (-19.8 * x) ≤ (g : ℝ) ^ (-7.7 * x) := by
    rw [← Real.rpow_add hG]; exact rpow_mono hg (by linarith)
  have a2 : (g : ℝ) ^ (⌊0.2 * x⌋ : ℝ) * (g : ℝ) ^ (-8.2 * x) ≤ (g : ℝ) ^ (-7.7 * x) := by
    rw [← Real.rpow_add hG]; exact rpow_mono hg (by linarith)
  nlinarith

theorem bad_e_q_lower (hg : 2 ≤ g) (x W bj h S : ℝ) (hx : 90 ≤ x) (hW : x - 1 ≤ W)
    (hb : 8.5 * W ≤ bj) (hh0 : 0 < h) (hh : h ≤ (g : ℝ) ^ (0.2 * x)) (hS0 : 0 < S)
    (hS : S ≤ (g : ℝ) ^ (0.005 * x)) :
    (g : ℝ) ^ (8.2 * x) ≤ (g : ℝ) ^ bj / (h * S) := by
  have hG : (0 : ℝ) < g := by exact_mod_cast (by omega : 0 < g)
  rw [le_div_iff₀ (mul_pos hh0 hS0)]
  calc (g : ℝ) ^ (8.2 * x) * (h * S) ≤ (g : ℝ) ^ (8.2 * x) * ((g : ℝ) ^ (0.2 * x) *
        (g : ℝ) ^ (0.005 * x)) := by gcongr
    _ = (g : ℝ) ^ (8.2 * x + 0.2 * x + 0.005 * x) := by rw [← mul_assoc, rpow_mul3 hg]
    _ ≤ (g : ℝ) ^ bj := rpow_mono hg (by linarith)

/-- **`prop:bad`(b), two of the error terms** (D12 §4, proof of (b)): with `W ≤ x`,
`b₂ ≥ 20x - 1` and `log_g D' ≥ 20x - 1` (both from `log_g D' ≥ 20δL - 1`, §4.1):
`g^{2W - b₂} ≤ g X^{-18δ}` (the paper: `≤ X^{-17δ}`) and `g^W S/D' ≤ g X^{-18δ}` (the paper:
`≤ X^{-18δ}`; the constant `g` is absorbed in `O_g`). -/
theorem bad_b_terms (hg : 2 ≤ g) (x W b₂ lD S : ℝ) (hx : 0 ≤ x) (hW : W ≤ x)
    (hb : 20 * x - 1 ≤ b₂) (hS : S ≤ (g : ℝ) ^ (0.005 * x)) (hD : 20 * x - 1 ≤ lD) :
    (g : ℝ) ^ (2 * W - b₂) ≤ (g : ℝ) * (g : ℝ) ^ (-18 * x) ∧
    (g : ℝ) ^ W * S / (g : ℝ) ^ lD ≤ (g : ℝ) * (g : ℝ) ^ (-18 * x) := by
  have hG : (0 : ℝ) < g := by exact_mod_cast (by omega : 0 < g)
  have e1 : (g : ℝ) * (g : ℝ) ^ (-18 * x) = (g : ℝ) ^ (1 + -18 * x) := by
    rw [Real.rpow_add hG, Real.rpow_one]
  rw [e1]
  constructor
  · exact rpow_mono hg (by linarith)
  · rw [div_le_iff₀ (Real.rpow_pos_of_pos hG _)]
    calc (g : ℝ) ^ W * S ≤ (g : ℝ) ^ W * (g : ℝ) ^ (0.005 * x) := by gcongr
      _ = (g : ℝ) ^ (W + 0.005 * x) := (Real.rpow_add hG _ _).symm
      _ ≤ (g : ℝ) ^ (1 + -18 * x + lD) := rpow_mono hg (by linarith)
      _ = _ := Real.rpow_add hG _ _

end BadExponents

end D12Finish
end DigitSums

#print axioms DigitSums.D12Finish.split_identity
#print axioms DigitSums.D12Finish.criterion_saving
#print axioms DigitSums.D12Finish.criterion_telescope
#print axioms DigitSums.D12Finish.criterion_periodic
#print axioms DigitSums.D12Finish.lem_tr
#print axioms DigitSums.D12Finish.c2d_vertex
#print axioms DigitSums.D12Finish.c2d_identity
#print axioms DigitSums.D12Finish.bad_a_exponent
#print axioms DigitSums.D12Finish.bad_b_terms
#print axioms DigitSums.D12Finish.bad_c_exponent
#print axioms DigitSums.D12Finish.bad_d_exponent
#print axioms DigitSums.D12Finish.bad_e_exponent
#print axioms DigitSums.D12Finish.bad_e_q_lower
