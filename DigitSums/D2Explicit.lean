import Mathlib
import DigitSums.SquarefreeFourier

/-!
# D2, Subsection 4.1 ("An explicit threshold"): the exact, elementary ingredients

Paper: `papers/D2-squarefree/two_summands_elementary.tex`, Subsection `sec:e42-threshold`.

The explicit thresholds of Theorems `thm:e42-threshold` and `thm:e46-threshold` rest on
computations in floating-point or interval arithmetic (Lemmas `lem:window`, `lem:e42-margins`,
`lem:e46-margins`), which are not formalized here. This file formalizes the exact lemmas that
those computations plug into. As in `ClassificationBound.lean`, probabilities are replaced by
counts of `x ∈ {0, …, 2^ℓ - 1}`; `ℓ = L(M)` is `M.size`.

* `e42_parity` (`lem:e42-parity`): `#{x < 2^ℓ : c_ℓ = 0, W ≡ π} ≥ 2^ℓ / 8`, with equality for
  `M = 4`, `π = 1` (`e42_parity_sharp`).
* `e46_ratio` (`lem:e46-ratio`, Lemma R): `4 #{c_ℓ = 0, W ≡ π} ≥ #{c_ℓ = 0, W ≢ π}`, hence
  `#{c_ℓ = 0, W ≡ π} ≥ max(2^ℓ/8, (M + 1)/5)`; the constant `1/4` is attained at `M = 4`.
* `e42_count` (`lem:e42-count`): `γ(ℓ) ≥ 1/√(2(ℓ+1))`, `N^{(d)}(M) ≥ 2^ℓ γ(ℓ)/8`, and the
  Mersenne case.
* `shape_sieve`, `prop_e46_condition` (`prop:e46-condition`) and `lem_e42_shape`
  (`lem:e42-shape`): the sieve step, for admissible values `e_p(ℓ)` (`PairAdmissible`) or one-class
  bounds `Δ_{p^2}(ℓ)` (`ClassAdmissible`), which are hypotheses: their numerical values come from
  the computer-assisted `lem:window`/`lem:e46-margins` and are not formalized.
* `lem_e46_transfer` (`lem:e46-transfer`, Lemma X): `S_M(α, h)` is `2^ℓ` times the `(0,0)` entry of
  the product of the 2×2 carry-transfer matrices `A_{m_j}(α, θ_j)`.
-/

namespace DigitSums
namespace D2Explicit
open Finset

/-! ### Counting tools along the top digits -/

/-- `P M 0 1 v = 0`: no `x < 1` has carry `1` at position `0`. -/
theorem P_zero_one (M v : ℕ) : P M 0 1 v = 0 := by
  simp [P]

/-- Before the block of zeros (`z₀ = 0` or the digit below `z₀` is `1`): for each parity class of
`V_{z₀ - 1}`, at least as many `x` have `c_{z₀} = 0` as have `c_{z₀} = 1`. In terms of `P`:
`P z₀ 1 (1 - w) ≤ P z₀ 0 w`. -/
theorem P_prefix_pair {M z₀ : ℕ} (h : z₀ = 0 ∨ bit M (z₀ - 1) = 1) {w : ℕ} (hw : w < 2) :
    P M z₀ 1 (1 - w) ≤ P M z₀ 0 w := by
  rcases Nat.eq_zero_or_pos z₀ with h0 | h0
  · subst h0; rw [P_zero_one]; omega
  · obtain ⟨k, rfl⟩ : ∃ k, z₀ = k + 1 := ⟨z₀ - 1, by omega⟩
    replace h := h.resolve_left (by omega)
    simp only [Nat.add_sub_cancel] at h
    rw [P_succ_one_of_bit_one h (by omega), P_succ_zero_of_bit_one h,
      show 1 - (1 - w) = w by omega]
    omega

/-- Along a block of zero digits starting at `z₀`, the quantity `4 G(v) - G(1-v)` (with
`G(v) = P (z₀+k) 1 v`) stays at least `2 a(1-v) - a(v)` (with `a(v) = P z₀ 0 v`), provided
`P z₀ 1 v ≤ P z₀ 0 (1 - v)`. -/
theorem zeros_ratio_inv {M z₀ : ℕ}
    (hC0 : P M z₀ 1 0 ≤ P M z₀ 0 1) (hC1 : P M z₀ 1 1 ≤ P M z₀ 0 0) :
    ∀ k, 1 ≤ k → (∀ j, z₀ ≤ j → j < z₀ + k → bit M j = 0) →
      P M (z₀ + k) 1 1 + 2 * P M z₀ 0 1 ≤ 4 * P M (z₀ + k) 1 0 + P M z₀ 0 0 ∧
      P M (z₀ + k) 1 0 + 2 * P M z₀ 0 0 ≤ 4 * P M (z₀ + k) 1 1 + P M z₀ 0 1 := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    intro h
    have h0 := h z₀ le_rfl (by omega)
    have e0 := P_succ_one_of_bit_zero h0 (v := 0) (by omega)
    have e1 := P_succ_one_of_bit_zero h0 (v := 1) (by omega)
    simp only [Nat.sub_zero, Nat.sub_self] at e0 e1
    rw [e0, e1]
    constructor <;> omega
  | succ k hk ih =>
    intro h
    have ih := ih (fun j h1 h2 => h j h1 (by omega))
    have hk0 := h (z₀ + k) (by omega) (by omega)
    have hz := P_zeros_zero (M := M) (a := z₀)
    have e0 := P_succ_one_of_bit_zero hk0 (v := 0) (by omega)
    have e1 := P_succ_one_of_bit_zero hk0 (v := 1) (by omega)
    simp only [Nat.sub_zero, Nat.sub_self] at e0 e1
    rw [hz 1 k (fun j h1 h2 => h j h1 (by omega))] at e0
    rw [hz 0 k (fun j h1 h2 => h j h1 (by omega))] at e1
    rw [show z₀ + (k + 1) = z₀ + k + 1 by ring, e0, e1]
    constructor <;> omega

/-- Along a block of `k ≥ 2` zero digits, a lower bound for `G_k(v) = P (z₀+k) 1 v` that keeps the
carries `1` already present at `z₀`:
`G_k(v) ≥ 2^(k-2) (2 a(u) + a(u+1) + 4 C(u))` with `u = (v + k) % 2`. -/
theorem zeros_lower {M z₀ : ℕ} : ∀ k, 2 ≤ k → (∀ j, z₀ ≤ j → j < z₀ + k → bit M j = 0) →
    ∀ v < 2, 2 ^ (k - 2) * (2 * P M z₀ 0 ((v + k) % 2) + P M z₀ 0 ((v + k + 1) % 2)
      + 4 * P M z₀ 1 ((v + k) % 2)) ≤ P M (z₀ + k) 1 v := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    intro h v hv
    have h0 := h z₀ le_rfl (by omega)
    have h1 := h (z₀ + 1) (by omega) (by omega)
    rw [show z₀ + 2 = z₀ + 1 + 1 by ring, P_succ_one_of_bit_zero h1 hv,
      P_succ_zero_of_bit_zero h0, P_succ_one_of_bit_zero h0 (by omega),
      show (v + 2) % 2 = 1 - (1 - v) by omega, show (v + 2 + 1) % 2 = 1 - v by omega]
    simp only [Nat.sub_self, pow_zero, one_mul]
    omega
  | succ k hk ih =>
    intro h v hv
    have hk1 := h (z₀ + k) (by omega) (by omega)
    have ih := ih (fun j h1 h2 => h j h1 (by omega)) (1 - v) (by omega)
    rw [show z₀ + (k + 1) = z₀ + k + 1 by ring, P_succ_one_of_bit_zero hk1 hv]
    rw [show (1 - v + k) % 2 = (v + (k + 1)) % 2 by omega,
      show (1 - v + k + 1) % 2 = (v + (k + 1) + 1) % 2 by omega] at ih
    rw [show k + 1 - 2 = (k - 2) + 1 by omega, pow_succ]
    nlinarith

/-- Along a block of digits `1`, the invariant `4 F(v) ≥ F(1-v) + G(1-v)` (both `v`), with
`F(v) = P n 0 v` and `G(v) = P n 1 v`, is preserved. -/
theorem ones_ratio_inv {M a : ℕ} : ∀ k, (∀ j, a ≤ j → j < a + k → bit M j = 1) →
    (P M a 0 1 + P M a 1 1 ≤ 4 * P M a 0 0 ∧ P M a 0 0 + P M a 1 0 ≤ 4 * P M a 0 1) →
    (P M (a + k) 0 1 + P M (a + k) 1 1 ≤ 4 * P M (a + k) 0 0 ∧
      P M (a + k) 0 0 + P M (a + k) 1 0 ≤ 4 * P M (a + k) 0 1) := by
  intro k
  induction k with
  | zero => intro _ h; simpa using h
  | succ k ih =>
    intro h hinv
    have ih := ih (fun j h1 h2 => h j h1 (by omega)) hinv
    have hb := h (a + k) (by omega) (by omega)
    rw [← add_assoc, P_succ_zero_of_bit_one hb, P_succ_zero_of_bit_one hb,
      P_succ_one_of_bit_one hb (v := 0) (by omega), P_succ_one_of_bit_one hb (v := 1) (by omega)]
    simp only [Nat.sub_zero, Nat.sub_self]
    constructor <;> omega

/-- **Top-digit bounds** (counting forms of `lem:e42-parity` and `lem:e46-ratio`). If the digit of
`M` at `L - 1` is `1` and some digit below `L - 1` is `0`, then for each parity `v`,
`2^L ≤ 8 P L 0 v`, and `P L 0 v ≤ 4 P L 0 (1 - v)`. -/
theorem P_top_bounds {M L : ℕ} (htop : bit M (L - 1) = 1)
    (hz : ∃ j, j + 2 ≤ L ∧ bit M j = 0) :
    (∀ v < 2, 2 ^ L ≤ 8 * P M L 0 v) ∧
      P M L 0 1 ≤ 4 * P M L 0 0 ∧ P M L 0 0 ≤ 4 * P M L 0 1 := by
  classical
  obtain ⟨j, hjL, hj⟩ := hz
  set z := Nat.findGreatest (fun j => bit M j = 0) (L - 2) with hzdef
  have hz0 : bit M z = 0 := Nat.findGreatest_spec (P := fun j => bit M j = 0) (by omega) hj
  have hzle : z ≤ L - 2 := Nat.findGreatest_le _
  have hones : ∀ i, z < i → i < L → bit M i = 1 := by
    intro i h1 h2
    rcases (by omega : i ≤ L - 2 ∨ i = L - 1) with h3 | h3
    · have := Nat.findGreatest_is_greatest (P := fun j => bit M j = 0) h1 h3
      have := bit_le_one M i
      omega
    · rw [h3]; exact htop
  rcases (by omega : z + 3 ≤ L ∨ z + 2 = L) with hr | hr
  · -- `r ≥ 2`: at least two digits `1` above the top zero
    obtain ⟨k, hk⟩ : ∃ k, L = z + 3 + k := ⟨L - z - 3, by omega⟩
    have h1 := hones (z + 1) (by omega) (by omega)
    have h2 := hones (z + 2) (by omega) (by omega)
    have hblock : ∀ i, z + 3 ≤ i → i < z + 3 + k → bit M i = 1 :=
      fun i hi1 hi2 => hones i (by omega) (by omega)
    -- the state at `z + 3` in terms of the state at `z`
    have F3 : ∀ v < 2, P M (z + 3) 0 v = 4 * P M (z + 1) 0 v + 2 * P M (z + 1) 1 v
        + P M (z + 1) 1 (1 - v) := by
      intro v hv
      rw [show z + 3 = z + 1 + 1 + 1 by ring, P_succ_zero_of_bit_one h2,
        P_succ_one_of_bit_one h1 hv, P_succ_zero_of_bit_one h1]
      ring
    have G3 : ∀ v < 2, P M (z + 3) 1 v = P M (z + 1) 1 v := by
      intro v hv
      rw [show z + 3 = z + 1 + 1 + 1 by ring, P_succ_one_of_bit_one h2 hv,
        P_succ_one_of_bit_one h1 (by omega), show 1 - (1 - v) = v by omega]
    have F1 : ∀ v, P M (z + 1) 0 v = P M z 0 v := fun v => P_succ_zero_of_bit_zero hz0 v
    have G1 : ∀ v < 2, P M (z + 1) 1 v = P M z 0 (1 - v) + 2 * P M z 1 (1 - v) :=
      fun v hv => P_succ_one_of_bit_zero hz0 hv
    have f0 := F3 0 (by omega); have f1 := F3 1 (by omega)
    have g0 := G3 0 (by omega); have g1 := G3 1 (by omega)
    have k0 := G1 0 (by omega); have k1 := G1 1 (by omega)
    rw [F1] at f0 f1
    simp only [Nat.sub_zero, Nat.sub_self] at f0 f1 k0 k1
    have htot := P_total M z
    -- parity bound: `P (z+3) 0 v ≥ 2 · 2^z`, then doubling along the ones
    have hP3 : ∀ v < 2, 2 * 2 ^ z ≤ P M (z + 3) 0 v := by
      intro v hv
      rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;> omega
    refine ⟨?_, ?_⟩
    · intro v hv
      have hiter := P_ones_iter (M := M) (a := z + 3) v k hblock
      rw [← hk] at hiter
      rw [hk, pow_add, pow_add, ← hk]
      have : 2 ^ k * (2 * 2 ^ z) ≤ 2 ^ k * P M (z + 3) 0 v := Nat.mul_le_mul_left _ (hP3 v hv)
      nlinarith
    · have hinv := ones_ratio_inv (M := M) (a := z + 3) k hblock (by
        rw [f0, f1, g0, g1, k0, k1]; constructor <;> omega)
      rw [← hk] at hinv
      constructor <;> omega
  · -- `r = 1`: exactly one digit `1` above the top zero
    have hex : ∃ j, j ≤ z ∧ ∀ i, j ≤ i → i ≤ z → bit M i = 0 :=
      ⟨z, le_rfl, fun i h1 h2 => by rw [show i = z by omega]; exact hz0⟩
    set z₀ := Nat.find hex with hz₀def
    obtain ⟨hz₀le, hzeros⟩ := Nat.find_spec hex
    have hpre : z₀ = 0 ∨ bit M (z₀ - 1) = 1 := by
      rcases Nat.eq_zero_or_pos z₀ with h | h
      · exact Or.inl h
      · right
        have hmin := Nat.find_min hex (show z₀ - 1 < z₀ by omega)
        have := bit_le_one M (z₀ - 1)
        by_contra hne
        apply hmin
        refine ⟨by omega, fun i h1 h2 => ?_⟩
        rcases (by omega : i = z₀ - 1 ∨ z₀ ≤ i) with h3 | h3
        · rw [h3]; omega
        · exact hzeros i h3 h2
    obtain ⟨b, hb⟩ : ∃ b, z + 1 = z₀ + b := ⟨z + 1 - z₀, by omega⟩
    have hb1 : 1 ≤ b := by omega
    have hzb : ∀ i, z₀ ≤ i → i < z₀ + b → bit M i = 0 :=
      fun i h1 h2 => hzeros i h1 (by omega)
    have htop' : bit M (z + 1) = 1 := hones (z + 1) (by omega) (by omega)
    have hfin : ∀ v, P M L 0 v = 2 * P M z₀ 0 v + P M (z₀ + b) 1 v := by
      intro v
      rw [show L = z + 1 + 1 by omega, P_succ_zero_of_bit_one htop', hb,
        P_zeros_zero v b hzb]
    have hC0 := P_prefix_pair hpre (w := 1) (by omega)
    have hC1 := P_prefix_pair hpre (w := 0) (by omega)
    simp only [Nat.sub_self, Nat.sub_zero] at hC0 hC1
    have htot := P_total M z₀
    have hinv := zeros_ratio_inv hC0 hC1 b hb1 hzb
    refine ⟨?_, ?_⟩
    · intro v hv
      rw [hfin v, show L = z₀ + b + 1 by omega]
      rcases (by omega : b = 1 ∨ 2 ≤ b) with rfl | hb2
      · have e := P_succ_one_of_bit_zero (hzb z₀ le_rfl (by omega)) hv
        rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;> simp at e <;>
          rw [pow_succ, pow_succ] <;> omega
      · have hz1 := zeros_lower b hb2 hzb v hv
        obtain ⟨c, rfl⟩ : ∃ c, b = c + 2 := ⟨b - 2, by omega⟩
        simp only [show c + 2 - 2 = c by omega] at hz1
        have hkey : 2 ^ z₀ ≤ 2 * P M z₀ 0 ((v + (c + 2)) % 2)
            + P M z₀ 0 ((v + (c + 2) + 1) % 2) + 4 * P M z₀ 1 ((v + (c + 2)) % 2) := by
          rcases Nat.mod_two_eq_zero_or_one (v + (c + 2)) with h | h
          · rw [h, show (v + (c + 2) + 1) % 2 = 1 by omega]; omega
          · rw [h, show (v + (c + 2) + 1) % 2 = 0 by omega]; omega
        rw [show z₀ + (c + 2) + 1 = z₀ + c + 3 by ring, pow_add, pow_add]
        have := Nat.mul_le_mul_left (2 ^ c) hkey
        nlinarith
    · rw [hfin 0, hfin 1]
      constructor <;> omega

/-! ### `lem:e42-parity` and `lem:e46-ratio` in the paper's terms -/

/-- The count `#{x < 2^ℓ : c_ℓ = 0, W ≡ π (mod 2)}` with `ℓ = L(M)`. -/
def parCount (M π : ℕ) : ℕ :=
  ((range (2 ^ M.size)).filter (fun x => carry M x M.size = 0 ∧ W M x M.size % 2 = π)).card

theorem parCount_eq_P (M π : ℕ) : parCount M π = P M M.size 0 π := by
  rw [P, parCount]
  congr 1
  apply filter_congr
  intro x _
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [V_eq_W h1]; exact h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [← V_eq_W h1]; exact h2⟩

/-- `#{x < 2^ℓ : c_ℓ = 0} = M + 1` (Lemma `lem:chain` (a)). -/
theorem parCount_add (M : ℕ) : parCount M 0 + parCount M 1 = M + 1 := by
  have hML : M < 2 ^ M.size := Nat.lt_size_self M
  have h1 : parCount M 0 + parCount M 1 =
      ((range (2 ^ M.size)).filter (fun x => carry M x M.size = 0)).card := by
    rw [parCount, parCount, ← card_union_of_disjoint]
    · congr 1
      ext x
      simp only [mem_union, mem_filter]
      constructor
      · rintro (⟨h, h', _⟩ | ⟨h, h', _⟩) <;> exact ⟨h, h'⟩
      · rintro ⟨h, h'⟩
        rcases Nat.mod_two_eq_zero_or_one (W M x M.size) with e | e
        · exact Or.inl ⟨h, h', e⟩
        · exact Or.inr ⟨h, h', e⟩
    · rw [disjoint_filter]
      rintro x _ ⟨_, h⟩ ⟨_, h'⟩
      omega
  have h2 : ((range (2 ^ M.size)).filter (fun x => carry M x M.size = 0)) = range (M + 1) := by
    ext x
    simp only [mem_filter, mem_range]
    constructor
    · rintro ⟨hx, hc⟩
      have := (chain_a_le_iff hx hML).2 hc
      omega
    · intro hx
      have hx' : x < 2 ^ M.size := by omega
      exact ⟨hx', (chain_a_le_iff hx' hML).1 (by omega)⟩
  rw [h1, h2, card_range]

/-- **Lemma `lem:e42-parity`** (counted). Let `M ≥ 2` not be of the form `2^k - 1` and
`ℓ = L(M)`. For each `π ∈ {0, 1}`, at least `2^ℓ / 8` of the `x ∈ {0, …, 2^ℓ - 1}` have `c_ℓ = 0`
and `W ≡ π (mod 2)`. (Fully covered; the equality case is `e42_parity_sharp`.) -/
theorem e42_parity {M : ℕ} (hM : 2 ≤ M) (hmer : ¬ IsMersenne M) {π : ℕ} (hπ : π < 2) :
    2 ^ M.size ≤ 8 * parCount M π := by
  rw [parCount_eq_P]
  exact (P_top_bounds (bit_size_sub_one (by omega)) (exists_zero_digit (by omega) hmer)).1 π hπ

/-- The equality case of `lem:e42-parity`: `M = 4`, `π = 1`, where `ℓ = 3` and the count is
`1 = 2^3 / 8`. -/
theorem e42_parity_sharp : Nat.size 4 = 3 ∧ parCount 4 1 = 1 := by
  refine ⟨by decide, ?_⟩
  rw [parCount, show Nat.size 4 = 3 by decide]
  decide

/-- **Lemma `lem:e46-ratio`** (counted). Let `M ≥ 2` not be of the form `2^k - 1`, `ℓ = L(M)`.
For each `π`, `#{c_ℓ = 0, W ≡ π} ≥ (1/4) #{c_ℓ = 0, W ≢ π}`, and hence
`#{c_ℓ = 0, W ≡ π} ≥ max(2^ℓ / 8, (M + 1) / 5)`. (Fully covered; sharpness: `e46_ratio_sharp`.) -/
theorem e46_ratio {M : ℕ} (hM : 2 ≤ M) (hmer : ¬ IsMersenne M) {π : ℕ} (hπ : π < 2) :
    parCount M (1 - π) ≤ 4 * parCount M π ∧
      2 ^ M.size ≤ 8 * parCount M π ∧ M + 1 ≤ 5 * parCount M π := by
  have hb := P_top_bounds (bit_size_sub_one (by omega)) (exists_zero_digit (by omega) hmer)
  have hadd := parCount_add M
  rw [parCount_eq_P, parCount_eq_P] at hadd ⊢
  obtain ⟨h8, r1, r2⟩ := hb
  refine ⟨?_, h8 π hπ, ?_⟩ <;> rcases (by omega : π = 0 ∨ π = 1) with rfl | rfl <;> simp <;> omega

/-- The constant `1/4` of `lem:e46-ratio` is attained at `M = 4`: the two counts are `1` and `4`. -/
theorem e46_ratio_sharp : parCount 4 1 = 1 ∧ parCount 4 0 = 4 := by
  rw [parCount, parCount, show Nat.size 4 = 3 by decide]
  constructor <;> decide

/-! ### `lem:e42-count` -/

/-- `2^ℓ γ(ℓ) = C(ℓ, ⌈ℓ/2⌉)`, the numerator of `γ(ℓ) = a_ℓ = 2^{-ℓ} C(ℓ, ⌈ℓ/2⌉)`. -/
def gammaNum (ℓ : ℕ) : ℕ := ℓ.choose ((ℓ + 1) / 2)

/-- `γ(ℓ) = 2^{-ℓ} C(ℓ, ⌈ℓ/2⌉)`. -/
noncomputable def gammaE (ℓ : ℕ) : ℝ := (gammaNum ℓ : ℝ) / 2 ^ ℓ

theorem gammaNum_eq (ℓ : ℕ) : gammaNum ℓ = ℓ.choose (ℓ / 2) := by
  rw [gammaNum, ← Nat.choose_symm (by omega : (ℓ + 1) / 2 ≤ ℓ),
    show ℓ - (ℓ + 1) / 2 = ℓ / 2 by omega]

/-- One step of the monotonicity of `a_U`: `C(u+1, ⌊(u+1)/2⌋) ≤ 2 C(u, ⌊u/2⌋)`. -/
theorem choose_mid_succ_le (u : ℕ) : (u + 1).choose ((u + 1) / 2) ≤ 2 * u.choose (u / 2) := by
  rcases Nat.eq_zero_or_pos ((u + 1) / 2) with h | h
  · rw [h]; simp; have := Nat.choose_pos (show u / 2 ≤ u by omega); omega
  · obtain ⟨k, hk⟩ : ∃ k, (u + 1) / 2 = k + 1 := ⟨(u + 1) / 2 - 1, by omega⟩
    rw [hk, Nat.choose_succ_succ']
    have h1 := Nat.choose_le_middle k u
    have h2 := Nat.choose_le_middle (k + 1) u
    omega

/-- `a_U` is nonincreasing: `C(ℓ, ⌊ℓ/2⌋) ≤ 2^(ℓ-u) C(u, ⌊u/2⌋)` for `u ≤ ℓ`. -/
theorem choose_mid_mono {u ℓ : ℕ} (h : u ≤ ℓ) :
    ℓ.choose (ℓ / 2) ≤ 2 ^ (ℓ - u) * u.choose (u / 2) := by
  induction ℓ, h using Nat.le_induction with
  | base => simp
  | succ ℓ hℓ ih =>
    rw [show ℓ + 1 - u = (ℓ - u) + 1 by omega, pow_succ]
    have := choose_mid_succ_le ℓ
    nlinarith

/-- `(eq:binom)` in the sharp form used by `lem:e42-count`: `4^ℓ ≤ 2 (ℓ + 1) C(ℓ, ⌊ℓ/2⌋)^2`. -/
theorem four_pow_le_mid_sq (ℓ : ℕ) : 4 ^ ℓ ≤ 2 * (ℓ + 1) * (ℓ.choose (ℓ / 2)) ^ 2 := by
  rcases Nat.even_or_odd ℓ with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · rcases Nat.eq_zero_or_pos t with rfl | ht
    · simp
    · have h := sixteen_pow_le_centralBinom_sq t ht
      rw [show t + t = 2 * t by ring, show 2 * t / 2 = t by omega, ← Nat.centralBinom_eq_two_mul_choose,
        pow_mul, show (4 : ℕ) ^ 2 = 16 by norm_num]
      nlinarith
  · -- `ℓ = 2t + 1`, `C(2t+1, t) = C(2t+2, t+1) / 2`
    have h := sixteen_pow_le_centralBinom_sq (t + 1) (by omega)
    have hC : (t + 1).centralBinom = 2 * (2 * t + 1).choose t := by
      rw [Nat.centralBinom_eq_two_mul_choose, show 2 * (t + 1) = (2 * t + 1) + 1 by ring,
        Nat.choose_succ_succ, Nat.choose_symm_half]
      ring
    rw [hC] at h
    rw [show (2 * t + 1) / 2 = t by omega, show (4 : ℕ) ^ (2 * t + 1) = 16 ^ t * 4 by
      rw [pow_succ, pow_mul]; norm_num]
    rw [pow_succ] at h
    nlinarith

/-- `B(u, d) = C(u, ⌊u/2⌋)` when `u ≡ d (mod 2)` and `d ∈ {-1, 0, 1}`. -/
theorem B_mid {u : ℕ} {d : ℤ} (hd : -1 ≤ d ∧ d ≤ 1) (hpar : (u : ℤ) % 2 = d % 2) :
    B u d = u.choose (u / 2) := by
  rcases (by omega : d = -1 ∨ d = 0 ∨ d = 1) with rfl | rfl | rfl
  · have := B_choose u (u / 2) (by omega)
    rwa [show 2 * ((u / 2 : ℕ) : ℤ) - u = -1 by omega] at this
  · have := B_choose u (u / 2) (by omega)
    rwa [show 2 * ((u / 2 : ℕ) : ℤ) - u = 0 by omega] at this
  · have := B_choose u ((u + 1) / 2) (by omega)
    rw [show 2 * (((u + 1) / 2 : ℕ) : ℤ) - u = 1 by omega] at this
    rw [this, ← Nat.choose_symm (by omega : (u + 1) / 2 ≤ u), show u - (u + 1) / 2 = u / 2 by omega]

/-- The count `E = #{x < 2^ℓ : c_ℓ = 0, U ≡ d}` times `C(ℓ, ⌊ℓ/2⌋)` is at most `2^ℓ N^{(d)}(M)`. -/
theorem gamma_mul_card_le {M L : ℕ} (hM : M < 2 ^ L) {d : ℤ} (hd : -1 ≤ d ∧ d ≤ 1) :
    L.choose (L / 2) *
      ((range (2 ^ L)).filter (fun x => carry M x L = 0 ∧ (U M x L : ℤ) % 2 = d % 2)).card
      ≤ 2 ^ L * Nd d M := by
  rw [Nd_eq_card hM, card_eq_sum_R, card_eq_sum_Q, mul_sum, mul_sum]
  apply sum_le_sum
  intro u hu
  have huL : u ≤ L := by simp at hu; omega
  split_ifs with hpar
  · have hRQ := R_mul_two_pow M L 0 u d (by norm_num)
    rw [B_mid hd hpar] at hRQ
    have hmono := choose_mid_mono huL
    have e : 2 ^ L = 2 ^ (L - u) * 2 ^ u := by rw [← pow_add]; congr 1; omega
    calc L.choose (L / 2) * Q M L 0 u ≤ 2 ^ (L - u) * u.choose (u / 2) * Q M L 0 u :=
          Nat.mul_le_mul_right _ hmono
      _ = 2 ^ (L - u) * (2 ^ u * R M L 0 u d) := by rw [hRQ]; ring
      _ = 2 ^ L * R M L 0 u d := by rw [e]; ring
  · simp

/-- `Nd` for `M = 2^k - 1`: every position is stuck, and `N^{(d)}(M) = B(k, d)`. -/
theorem Nd_mersenne_eq (k : ℕ) (d : ℤ) : Nd d (2 ^ k - 1) = B k d := by
  have hML : 2 ^ k - 1 < 2 ^ k := by have := Nat.one_le_two_pow (n := k); omega
  have hones : ∀ j < k, bit (2 ^ k - 1) j = 1 := fun j hj => bit_two_pow_sub_one hj
  rw [Nd_eq_card hML, card_eq_sum_R]
  have hQ : ∀ u, Q (2 ^ k - 1) k 0 u = if u = k then 2 ^ k else 0 := by
    intro u
    have hall : ∀ x, carry (2 ^ k - 1) x k = 0 ∧ U (2 ^ k - 1) x k = k := by
      intro x
      have hc := carry_eq_zero_of_ones (x := x) hones
      refine ⟨hc k le_rfl, ?_⟩
      rw [U, filter_true_of_mem, card_range]
      intro j hj
      simp only [mem_range] at hj
      rw [hc j hj.le, hones j hj]; omega
    rw [Q]
    split_ifs with h
    · rw [filter_true_of_mem, card_range]
      intro x _; exact ⟨(hall x).1, by rw [(hall x).2, h]⟩
    · rw [card_eq_zero, filter_eq_empty_iff]
      intro x _ hx; exact h (by rw [← hx.2, (hall x).2])
  rw [sum_eq_single k]
  · have := R_mul_two_pow (2 ^ k - 1) k 0 k d (by norm_num)
    rw [hQ, if_pos rfl] at this
    have hp : 0 < 2 ^ k := by positivity
    exact Nat.eq_of_mul_eq_mul_left hp this
  · intro u _ hu
    have := R_mul_two_pow (2 ^ k - 1) k 0 u d (by norm_num)
    rw [hQ, if_neg hu, zero_mul] at this
    have hp : 0 < 2 ^ u := by positivity
    exact (Nat.mul_eq_zero.1 this).resolve_left hp.ne'
  · intro h; simp at h

/-- **Lemma `lem:e42-count`.** Let `d ∈ {-1, 0, 1}`, `M ≥ 1`, `ℓ = L(M)`.
(1) `γ(ℓ) ≥ 1/√(2(ℓ+1))`.
(2) If `M ≥ 2` is not of the form `2^k - 1`, then `N^{(d)}(M) ≥ 2^ℓ γ(ℓ) / 8`.
(3) If `M = 2^k - 1` with `k ≡ d (mod 2)`, then `N^{(d)}(M) = C(k, (k+d)/2) ≥ 2^ℓ γ(ℓ)`
(here with equality, `C(k,(k+d)/2) = C(k, ⌈k/2⌉)`). Fully covered. -/
theorem e42_count {d : ℤ} (hd : -1 ≤ d ∧ d ≤ 1) {M : ℕ} (hM : 1 ≤ M) :
    1 / Real.sqrt (2 * ((M.size : ℝ) + 1)) ≤ gammaE M.size ∧
    (2 ≤ M → ¬ IsMersenne M → (2 : ℝ) ^ M.size * gammaE M.size / 8 ≤ Nd d M) ∧
    (∀ k : ℕ, M = 2 ^ k - 1 → (k : ℤ) ≡ d [ZMOD 2] →
      (Nd d M : ℤ) = (k.choose ((k + d) / 2).toNat : ℤ) ∧
      (2 : ℝ) ^ M.size * gammaE M.size ≤ Nd d M) := by
  set ℓ := M.size with hℓ
  have hML : M < 2 ^ ℓ := Nat.lt_size_self M
  have h2l : (0 : ℝ) < 2 ^ ℓ := by positivity
  have hmul : (2 : ℝ) ^ ℓ * gammaE ℓ = gammaNum ℓ := by
    rw [gammaE]; field_simp
  refine ⟨?_, ?_, ?_⟩
  · -- (1)
    have h4 := four_pow_le_mid_sq ℓ
    rw [← gammaNum_eq] at h4
    have h4' : ((2 : ℝ) ^ ℓ) ^ 2 ≤ 2 * ((ℓ : ℝ) + 1) * (gammaNum ℓ : ℝ) ^ 2 := by
      rw [← pow_mul, mul_comm ℓ 2, pow_mul]; norm_num; exact_mod_cast h4
    have hs : 0 < Real.sqrt (2 * ((ℓ : ℝ) + 1)) := Real.sqrt_pos.2 (by positivity)
    rw [gammaE, div_le_div_iff₀ hs h2l, one_mul]
    have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ 2 * ((ℓ : ℝ) + 1) by positivity)
    have hg : (0 : ℝ) ≤ gammaNum ℓ := by positivity
    by_contra hlt
    push Not at hlt
    have := pow_lt_pow_left₀ hlt (by positivity) two_ne_zero
    rw [mul_pow, hsq] at this
    linarith
  · -- (2)
    intro hM2 hmer
    rw [hmul]
    set E := ((range (2 ^ ℓ)).filter
      (fun x => carry M x ℓ = 0 ∧ (U M x ℓ : ℤ) % 2 = d % 2)).card with hEdef
    have hg := gamma_mul_card_le hML hd
    rw [← hEdef, ← gammaNum_eq] at hg
    obtain ⟨v, hv, hvpar⟩ : ∃ v : ℕ, v < 2 ∧ ((s M : ℤ) + (v : ℤ)) % 2 = d % 2 := by
      by_cases hc : ((s M : ℤ) - d) % 2 = 0
      · exact ⟨0, by omega, by omega⟩
      · exact ⟨1, by omega, by omega⟩
    have hP := e42_parity hM2 hmer hv
    rw [parCount_eq_P, ← hℓ] at hP
    have hsub : P M ℓ 0 v ≤ E := by
      apply card_le_card
      intro x hx
      simp only [mem_filter] at hx ⊢
      obtain ⟨hx, hc, hV⟩ := hx
      refine ⟨hx, hc, ?_⟩
      have hcc := chain_c (x := x) hML
      rw [← V_eq_W hc] at hcc
      unfold Nat.ModEq at hcc
      omega
    have key : gammaNum ℓ * 2 ^ ℓ ≤ 8 * (2 ^ ℓ * Nd d M) := by
      calc gammaNum ℓ * 2 ^ ℓ ≤ gammaNum ℓ * (8 * E) := Nat.mul_le_mul_left _ (by omega)
        _ = 8 * (gammaNum ℓ * E) := by ring
        _ ≤ 8 * (2 ^ ℓ * Nd d M) := Nat.mul_le_mul_left _ hg
    have key' : gammaNum ℓ ≤ 8 * Nd d M := by
      have hp : 0 < 2 ^ ℓ := by positivity
      by_contra hne
      push Not at hne
      have : 8 * Nd d M * 2 ^ ℓ < gammaNum ℓ * 2 ^ ℓ := Nat.mul_lt_mul_of_pos_right hne hp
      nlinarith
    have : (gammaNum ℓ : ℝ) ≤ 8 * Nd d M := by exact_mod_cast key'
    linarith
  · -- (3)
    intro k hk hkd
    have hsz : ℓ = k := by
      rw [hℓ, hk]
      apply le_antisymm
      · exact Nat.size_le.2 (by have := Nat.one_le_two_pow (n := k); omega)
      · rcases Nat.eq_zero_or_pos k with rfl | hk0
        · simp
        · have := Nat.lt_size.2 (show 2 ^ (k - 1) ≤ 2 ^ k - 1 by
            have : 2 ^ k = 2 * 2 ^ (k - 1) := by rw [← pow_succ']; congr 1; omega
            have := Nat.one_le_two_pow (n := k - 1); omega)
          omega
    have hpar : (k : ℤ) % 2 = d % 2 := hkd
    have hNB : Nd d M = B k d := by rw [hk]; exact Nd_mersenne_eq k d
    have hBmid := B_mid (u := k) hd hpar
    refine ⟨?_, ?_⟩
    · rw [hNB]
      have hc := B_choose k ((k + d) / 2).toNat (by omega)
      rw [show 2 * ((((k : ℤ) + d) / 2).toNat : ℤ) - k = d by omega] at hc
      rw [hc]
    · rw [hmul, hNB, hBmid, ← hsz, ← gammaNum_eq]

/-! ### Residue classes of the shape conditions -/

/-- If `q` is odd, the condition `q ∣ ρ + 2^e x` is one residue class of `x` modulo `q`. -/
theorem dvd_shape_a_iff {q : ℕ} (hq : Nat.Coprime (2 ^ e) q) [NeZero q] (ρ : ℕ) :
    ∃ r, ∀ x, q ∣ ρ + 2 ^ e * x ↔ x % q = r % q := by
  set u : ZMod q := ((2 ^ e : ℕ) : ZMod q)⁻¹
  have htu : ((2 ^ e : ℕ) : ZMod q) * u = 1 := ZMod.coe_mul_inv_eq_one _ hq
  refine ⟨(-(ρ : ZMod q) * u).val, fun x => ?_⟩
  rw [← ZMod.natCast_eq_natCast_iff', ZMod.natCast_zmod_val, ← CharP.cast_eq_zero_iff (ZMod q) q]
  push_cast
  push_cast at htu
  constructor
  · intro h; linear_combination u * h - (x : ZMod q) * htu
  · intro h; linear_combination ((2 : ZMod q) ^ e) * h - (ρ : ZMod q) * htu

/-- If `q` is odd, the condition `q ∣ ρ + 2^e (M - x)` (for `x ≤ M`) is one residue class. -/
theorem dvd_shape_b_iff {q : ℕ} (hq : Nat.Coprime (2 ^ e) q) [NeZero q] (ρ M : ℕ) :
    ∃ r, ∀ x ≤ M, q ∣ ρ + 2 ^ e * (M - x) ↔ x % q = r % q := by
  set u : ZMod q := ((2 ^ e : ℕ) : ZMod q)⁻¹
  have htu : ((2 ^ e : ℕ) : ZMod q) * u = 1 := ZMod.coe_mul_inv_eq_one _ hq
  refine ⟨(((ρ : ZMod q) + (2 : ZMod q) ^ e * M) * u).val, fun x hx => ?_⟩
  rw [← ZMod.natCast_eq_natCast_iff', ZMod.natCast_zmod_val, ← CharP.cast_eq_zero_iff (ZMod q) q]
  push_cast [hx]
  push_cast at htu
  constructor
  · intro h; linear_combination -u * h - (x : ZMod q) * htu
  · intro h; linear_combination -((2 : ZMod q) ^ e) * h - ((ρ : ZMod q) + (2 : ZMod q) ^ e * M) * htu

/-- A set of `x ≤ M` on which `x ↦ x / q` is injective (for instance a residue class) has at
most `M / q + 1` elements. -/
theorem card_class_le {q M : ℕ} (hq : 0 < q) (S : Finset ℕ) (hS : ∀ x ∈ S, x ≤ M)
    (hinj : ∀ x ∈ S, ∀ y ∈ S, x / q = y / q → x = y) : S.card ≤ M / q + 1 := by
  have : S.card ≤ (range (M / q + 1)).card := by
    apply card_le_card_of_injOn (fun x => x / q)
    · intro x hx
      simp only [coe_range, Set.mem_Iio]
      exact Nat.lt_succ_of_le (Nat.div_le_div_right (hS x hx))
    · intro x hx y hy h; exact hinj x hx y hy h
  simpa using this

/-- The `x ≤ M` with `q ∣ ρ + 2^e x`, `q` odd: at most `(M + 1)/q + 1` of them. -/
theorem card_dvd_a_le {q : ℕ} (hq0 : 0 < q) (hq : Nat.Coprime (2 ^ e) q) (ρ M : ℕ) :
    (((range (M + 1)).filter (fun x => q ∣ ρ + 2 ^ e * x)).card : ℝ) ≤ ((M : ℝ) + 1) / q + 1 := by
  have : NeZero q := ⟨hq0.ne'⟩
  obtain ⟨r, hr⟩ := dvd_shape_a_iff hq ρ
  have h := card_class_le (M := M) hq0 ((range (M + 1)).filter (fun x => q ∣ ρ + 2 ^ e * x))
    (fun x hx => by simp at hx; omega) (by
      intro x hx y hy hxy
      simp only [mem_filter] at hx hy
      have e1 := (hr x).1 hx.2; have e2 := (hr y).1 hy.2
      rw [← Nat.div_add_mod x q, ← Nat.div_add_mod y q, hxy, e1, e2])
  have h2 : ((M / q : ℕ) : ℝ) ≤ ((M : ℝ) + 1) / q := by
    rw [le_div_iff₀ (by exact_mod_cast hq0)]
    have := Nat.div_mul_le_self M q
    have : ((M / q * q : ℕ) : ℝ) ≤ M := by exact_mod_cast this
    push_cast at this; linarith
  have : (((range (M + 1)).filter (fun x => q ∣ ρ + 2 ^ e * x)).card : ℝ) ≤ ((M / q : ℕ) : ℝ) + 1 := by
    exact_mod_cast h
  linarith

theorem card_dvd_b_le {q : ℕ} (hq0 : 0 < q) (hq : Nat.Coprime (2 ^ e) q) (ρ M : ℕ) :
    (((range (M + 1)).filter (fun x => q ∣ ρ + 2 ^ e * (M - x))).card : ℝ) ≤
      ((M : ℝ) + 1) / q + 1 := by
  have : NeZero q := ⟨hq0.ne'⟩
  obtain ⟨r, hr⟩ := dvd_shape_b_iff hq ρ M
  have h := card_class_le (M := M) hq0 ((range (M + 1)).filter (fun x => q ∣ ρ + 2 ^ e * (M - x)))
    (fun x hx => by simp at hx; omega) (by
      intro x hx y hy hxy
      simp only [mem_filter, mem_range] at hx hy
      have e1 := (hr x (by omega)).1 hx.2; have e2 := (hr y (by omega)).1 hy.2
      rw [← Nat.div_add_mod x q, ← Nat.div_add_mod y q, hxy, e1, e2])
  have h2 : ((M / q : ℕ) : ℝ) ≤ ((M : ℝ) + 1) / q := by
    rw [le_div_iff₀ (by exact_mod_cast hq0)]
    have := Nat.div_mul_le_self M q
    have : ((M / q * q : ℕ) : ℝ) ≤ M := by exact_mod_cast this
    push_cast at this; linarith
  have : (((range (M + 1)).filter (fun x => q ∣ ρ + 2 ^ e * (M - x))).card : ℝ) ≤
      ((M / q : ℕ) : ℝ) + 1 := by exact_mod_cast h
  linarith

/-! ### The sieve step: `lem:e42-shape` and `prop:e46-condition` -/

/-- The odd primes `p ≤ P`. (The paper allows real `P ≥ 3`; only `⌊P⌋` matters.) -/
def oddPrimesLe (P : ℕ) : Finset ℕ := (Icc 3 P).filter Nat.Prime

/-- `σ(P) = ∑_{3 ≤ p ≤ P} p^{-2}`. -/
noncomputable def sigmaLe (P : ℕ) : ℝ := ∑ p ∈ oddPrimesLe P, 1 / (p : ℝ) ^ 2

/-- `σ_>(P) = ∑_{p > P} p^{-2}` (a `tsum`; the series converges, `summable_sigmaGt`). -/
noncomputable def sigmaGt (P : ℕ) : ℝ :=
  ∑' p : ℕ, if p.Prime ∧ P < p then 1 / (p : ℝ) ^ 2 else 0

theorem summable_sigmaGt (P : ℕ) :
    Summable (fun p : ℕ => if p.Prime ∧ P < p then 1 / (p : ℝ) ^ 2 else 0) := by
  refine Summable.of_nonneg_of_le (fun p => by split_ifs <;> positivity) (fun p => ?_)
    (Real.summable_one_div_nat_pow.2 (by norm_num : 1 < 2))
  split_ifs <;> simp

/-- The number `C` of `x ≤ M` with `s(x) - s(M - x) = d` and `x ≡ r_a` or `x ≡ r_b (mod q)`. -/
def classCount (M : ℕ) (d : ℤ) (q ra rb : ℕ) : ℕ :=
  ((range (M + 1)).filter (fun x => (s x : ℤ) - s (M - x) = d ∧
    (x % q = ra % q ∨ x % q = rb % q))).card

/-- An **admissible** value `e_p(ℓ)` (the definition before `prop:e46-condition`): for every `M`
with `L(M) = ℓ`, every `d ∈ {-1, 0, 1}` and all residues `r_a, r_b` modulo `p^2`,
`|C - |{r_a, r_b}| N^{(d)}(M) / p^2| ≤ 2^ℓ e_p(ℓ)`. -/
def PairAdmissible (p ℓ : ℕ) (e : ℝ) : Prop :=
  ∀ M : ℕ, M.size = ℓ → ∀ d : ℤ, -1 ≤ d → d ≤ 1 → ∀ ra rb : ℕ,
    |(classCount M d (p ^ 2) ra rb : ℝ) -
      (if ra % p ^ 2 = rb % p ^ 2 then 1 else 2) * (Nd d M : ℝ) / (p : ℝ) ^ 2| ≤ 2 ^ ℓ * e

/-- The number of pairs of the shape `(ρ₁, ρ₂, e, d, M)` (`a = ρ₁ + 2^e x`,
`b = ρ₂ + 2^e (M - x)`, `0 ≤ x ≤ M`, `s(x) - s(M - x) = d`) with `a` and `b` squarefree. -/
def sqfCount (ρ₁ ρ₂ e : ℕ) (d : ℤ) (M : ℕ) : ℕ :=
  ((range (M + 1)).filter (fun x => (s x : ℤ) - s (M - x) = d ∧
    Squarefree (ρ₁ + 2 ^ e * x) ∧ Squarefree (ρ₂ + 2 ^ e * (M - x)))).card

/-- The shape parameters of Lemma `lem:shapes`: `e ∈ {1, 2}` and `1 ≤ ρ < 2^e`. Every shape of the
table of `lem:shapes` has this form. -/
def ShapeRho (e ρ : ℕ) : Prop := (e = 1 ∨ e = 2) ∧ 1 ≤ ρ ∧ ρ < 2 ^ e

theorem ShapeRho.not_four_dvd {e ρ : ℕ} (h : ShapeRho e ρ) (x : ℕ) : ¬ 4 ∣ ρ + 2 ^ e * x := by
  obtain ⟨he, h1, h2⟩ := h
  rcases he with rfl | rfl <;> norm_num at h2 ⊢ <;> omega

theorem ShapeRho.lt {e ρ M ℓ : ℕ} (h : ShapeRho e ρ) (hM : M < 2 ^ ℓ) {x : ℕ} (hx : x ≤ M) :
    ρ + 2 ^ e * x < 4 * 2 ^ ℓ := by
  obtain ⟨he, h1, h2⟩ := h
  have : x < 2 ^ ℓ := by omega
  rcases he with rfl | rfl <;> norm_num at h2 ⊢ <;> omega

/-- A failing prime of a shape pair is odd and below `√(4 · 2^ℓ)`. -/
theorem bad_prime {e ρ M ℓ x : ℕ} (h : ShapeRho e ρ) (hM : M < 2 ^ ℓ) (hx : x ≤ M)
    (hns : ¬ Squarefree (ρ + 2 ^ e * x)) :
    ∃ p, p.Prime ∧ 3 ≤ p ∧ p ≤ Nat.sqrt (4 * 2 ^ ℓ) ∧ p ^ 2 ∣ ρ + 2 ^ e * x := by
  rw [Nat.squarefree_iff_prime_squarefree] at hns
  push Not at hns
  obtain ⟨p, hp, hdvd⟩ := hns
  have hp' : p.Prime := hp
  have hpos : 0 < ρ + 2 ^ e * x := by have := h.2.1; omega
  have hle := Nat.le_of_dvd hpos hdvd
  have hlt := h.lt hM hx
  refine ⟨p, hp', ?_, Nat.le_sqrt.2 (by omega), by rw [sq]; exact hdvd⟩
  have h2 := hp'.two_le
  by_contra h3
  have : p = 2 := by omega
  subst this
  exact h.not_four_dvd x hdvd

/-- `σ(P) < 1/2`, so `1 - 2σ(P) > 0`. -/
theorem sigmaLe_lt (P : ℕ) : sigmaLe P < 1 / 2 := by
  have key : ∀ N : ℕ, 2 ≤ N → ∑ n ∈ Icc 3 N, 1 / (n : ℝ) ^ 2 ≤ 1 / 2 - 1 / (N : ℝ) := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base => norm_num
    | succ N hN ih =>
      rw [sum_Icc_succ_top (by omega)]
      have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
      have : 1 / ((N + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (N : ℝ) - 1 / ((N + 1 : ℕ) : ℝ) := by
        push_cast
        rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
          (by positivity)]
        nlinarith
      linarith
  have h1 : sigmaLe P ≤ ∑ n ∈ Icc 3 (max P 2), 1 / (n : ℝ) ^ 2 := by
    apply sum_le_sum_of_subset_of_nonneg
    · intro p hp; simp [oddPrimesLe] at hp ⊢; omega
    · intro _ _ _; positivity
  have h2 := key (max P 2) (le_max_right _ _)
  have : (0 : ℝ) < 1 / ((max P 2 : ℕ) : ℝ) := by
    have : (2 : ℝ) ≤ ((max P 2 : ℕ) : ℝ) := by exact_mod_cast le_max_right P 2
    positivity
  linarith

/-- **The sieve step** common to `lem:e42-shape` and `prop:e46-condition`: for a shape with
`e ∈ {1,2}`, `1 ≤ ρ_i < 2^e`, `ℓ = L(M)`, and admissible `e_p(ℓ)` for the odd primes `p ≤ P`,
the number of pairs with `a`, `b` squarefree is at least
`N^{(d)}(M) (1 - 2σ(P)) - (2σ_>(P)(M + 1) + 2^ℓ ∑_{p ≤ P} e_p(ℓ) + 4 · 2^{ℓ/2})`.
(The paper's proof has `8 · 2^{ℓ/2}` here; `4 · 2^{ℓ/2}` follows from `a, b < 4 · 2^ℓ`.) -/
theorem shape_sieve {ρ₁ ρ₂ e M : ℕ} {d : ℤ} (hr₁ : ShapeRho e ρ₁) (hr₂ : ShapeRho e ρ₂)
    (hd : -1 ≤ d ∧ d ≤ 1) (P : ℕ) (ep : ℕ → ℝ)
    (hadm : ∀ p ∈ oddPrimesLe P, PairAdmissible p M.size (ep p)) :
    (Nd d M : ℝ) * (1 - 2 * sigmaLe P) -
      (2 * sigmaGt P * ((M : ℝ) + 1) + 2 ^ M.size * ∑ p ∈ oddPrimesLe P, ep p
        + 4 * Real.sqrt (2 ^ M.size)) ≤ sqfCount ρ₁ ρ₂ e d M := by
  classical
  set ℓ := M.size with hℓ
  have hML : M < 2 ^ ℓ := Nat.lt_size_self M
  set K := Nat.sqrt (4 * 2 ^ ℓ) with hK
  set big := (Icc (max (P + 1) 3) K).filter Nat.Prime with hbig
  set S := (range (M + 1)).filter (fun x => (s x : ℤ) - s (M - x) = d) with hS
  set a : ℕ → ℕ := fun x => ρ₁ + 2 ^ e * x with ha
  set b : ℕ → ℕ := fun x => ρ₂ + 2 ^ e * (M - x) with hb
  have hSN : S.card = Nd d M := rfl
  have hG : (S.filter (fun x => Squarefree (a x) ∧ Squarefree (b x))).card = sqfCount ρ₁ ρ₂ e d M := by
    rw [hS, filter_filter]; rfl
  set Bad := S.filter (fun x => ¬ (Squarefree (a x) ∧ Squarefree (b x))) with hBad
  have hsplit := card_filter_add_card_filter_not (s := S)
    (fun x => Squarefree (a x) ∧ Squarefree (b x))
  rw [hG, hSN] at hsplit
  -- the bad `x` are covered by the classes of the failing primes
  have hcover : Bad ⊆ (oddPrimesLe P).biUnion (fun p => S.filter (fun x => p ^ 2 ∣ a x ∨ p ^ 2 ∣ b x))
      ∪ big.biUnion (fun p => (range (M + 1)).filter (fun x => p ^ 2 ∣ a x) ∪
          (range (M + 1)).filter (fun x => p ^ 2 ∣ b x)) := by
    intro x hx
    simp only [hBad, mem_filter] at hx
    obtain ⟨hxS, hns⟩ := hx
    have hxM : x ≤ M := by simp [hS] at hxS; omega
    have hex : ∃ p, p.Prime ∧ 3 ≤ p ∧ p ≤ K ∧ (p ^ 2 ∣ a x ∨ p ^ 2 ∣ b x) := by
      rcases not_and_or.1 hns with h | h
      · obtain ⟨p, h1, h2, h3, h4⟩ := bad_prime hr₁ hML hxM h
        exact ⟨p, h1, h2, h3, Or.inl h4⟩
      · obtain ⟨p, h1, h2, h3, h4⟩ := bad_prime hr₂ hML (by omega : M - x ≤ M) h
        exact ⟨p, h1, h2, h3, Or.inr h4⟩
    obtain ⟨p, hp, hp3, hpK, hdv⟩ := hex
    rw [mem_union]
    rcases le_or_gt p P with hpP | hpP
    · left
      rw [mem_biUnion]
      exact ⟨p, mem_filter.2 ⟨mem_Icc.2 ⟨hp3, hpP⟩, hp⟩, by simp only [mem_filter]; exact ⟨hxS, hdv⟩⟩
    · right
      rw [mem_biUnion]
      refine ⟨p, mem_filter.2 ⟨mem_Icc.2 ⟨max_le (by omega) hp3, hpK⟩, hp⟩, ?_⟩
      have hxr : x ∈ range (M + 1) := by simp; omega
      rcases hdv with h | h
      · exact mem_union_left _ (mem_filter.2 ⟨hxr, h⟩)
      · exact mem_union_right _ (mem_filter.2 ⟨hxr, h⟩)
  have hBadle := (card_le_card hcover).trans (card_union_le _ _)
  have hB1 := card_biUnion_le (s := oddPrimesLe P)
    (t := fun p => S.filter (fun x => p ^ 2 ∣ a x ∨ p ^ 2 ∣ b x))
  have hB2 := card_biUnion_le (s := big) (t := fun p => (range (M + 1)).filter
    (fun x => p ^ 2 ∣ a x) ∪ (range (M + 1)).filter (fun x => p ^ 2 ∣ b x))
  -- small primes: admissibility
  have hsmall : ∀ p ∈ oddPrimesLe P, ((S.filter (fun x => p ^ 2 ∣ a x ∨ p ^ 2 ∣ b x)).card : ℝ)
      ≤ 2 * (Nd d M : ℝ) / (p : ℝ) ^ 2 + 2 ^ ℓ * ep p := by
    intro p hp
    simp only [oddPrimesLe, mem_filter, mem_Icc] at hp
    have hcop : Nat.Coprime (2 ^ e) (p ^ 2) :=
      Nat.Coprime.pow _ _ ((Nat.coprime_primes Nat.prime_two hp.2).2 (by omega))
    have hq0 : 0 < p ^ 2 := by have := hp.2.pos; positivity
    have : NeZero (p ^ 2) := ⟨hq0.ne'⟩
    obtain ⟨ra, hra⟩ := dvd_shape_a_iff hcop ρ₁
    obtain ⟨rb, hrb⟩ := dvd_shape_b_iff hcop ρ₂ M
    have heq : (S.filter (fun x => p ^ 2 ∣ a x ∨ p ^ 2 ∣ b x)).card = classCount M d (p ^ 2) ra rb := by
      rw [classCount, hS, filter_filter]
      congr 1
      apply filter_congr
      intro x hx
      simp only [mem_range] at hx
      rw [hra x, hrb x (by omega)]
    have h := hadm p (by simp [oddPrimesLe]; exact ⟨hp.1, hp.2⟩) M rfl d hd.1 hd.2 ra rb
    rw [← heq] at h
    have hN : (0 : ℝ) ≤ Nd d M / (p : ℝ) ^ 2 := by positivity
    have hk : (if ra % p ^ 2 = rb % p ^ 2 then (1 : ℝ) else 2) * Nd d M / (p : ℝ) ^ 2
        ≤ 2 * Nd d M / (p : ℝ) ^ 2 := by
      rw [mul_div_assoc, mul_div_assoc]; split_ifs <;> linarith
    have := (abs_le.1 h).2
    linarith
  -- large primes: residue classes in `{0, …, M}`
  have hlarge : ∀ p ∈ big, (((range (M + 1)).filter (fun x => p ^ 2 ∣ a x) ∪
      (range (M + 1)).filter (fun x => p ^ 2 ∣ b x)).card : ℝ)
      ≤ 2 * (((M : ℝ) + 1) / (p : ℝ) ^ 2) + 2 := by
    intro p hp
    simp only [hbig, mem_filter, mem_Icc] at hp
    have hcop : Nat.Coprime (2 ^ e) (p ^ 2) :=
      Nat.Coprime.pow _ _ ((Nat.coprime_primes Nat.prime_two hp.2).2 (by omega))
    have hq0 : 0 < p ^ 2 := by have := hp.2.pos; positivity
    have hA := card_dvd_a_le hq0 hcop ρ₁ M
    have hB := card_dvd_b_le hq0 hcop ρ₂ M
    have hU := card_union_le ((range (M + 1)).filter (fun x => p ^ 2 ∣ a x))
      ((range (M + 1)).filter (fun x => p ^ 2 ∣ b x))
    have hU' : (((range (M + 1)).filter (fun x => p ^ 2 ∣ a x) ∪
      (range (M + 1)).filter (fun x => p ^ 2 ∣ b x)).card : ℝ) ≤
        (((range (M + 1)).filter (fun x => p ^ 2 ∣ a x)).card : ℝ) +
        (((range (M + 1)).filter (fun x => p ^ 2 ∣ b x)).card : ℝ) := by exact_mod_cast hU
    push_cast at hA hB
    linarith
  -- assembling
  have hnat := hBadle.trans (add_le_add hB1 hB2)
  have hreal : (Bad.card : ℝ) ≤
      ∑ p ∈ oddPrimesLe P, ((S.filter (fun x => p ^ 2 ∣ a x ∨ p ^ 2 ∣ b x)).card : ℝ) +
      ∑ p ∈ big, ((((range (M + 1)).filter (fun x => p ^ 2 ∣ a x) ∪
          (range (M + 1)).filter (fun x => p ^ 2 ∣ b x)).card : ℕ) : ℝ) := by
    exact_mod_cast hnat
  have hs1 := sum_le_sum hsmall
  have hs2 := sum_le_sum hlarge
  rw [sum_add_distrib, ← mul_sum] at hs1
  rw [sum_add_distrib, sum_const] at hs2
  have hσ : ∑ p ∈ oddPrimesLe P, 2 * (Nd d M : ℝ) / (p : ℝ) ^ 2 = 2 * Nd d M * sigmaLe P := by
    rw [sigmaLe, mul_sum]; apply sum_congr rfl; intro p _; ring
  have hσ' : ∑ p ∈ big, 2 * (((M : ℝ) + 1) / (p : ℝ) ^ 2) ≤ 2 * ((M : ℝ) + 1) * sigmaGt P := by
    have : ∑ p ∈ big, 2 * (((M : ℝ) + 1) / (p : ℝ) ^ 2) =
        2 * ((M : ℝ) + 1) * ∑ p ∈ big, (if p.Prime ∧ P < p then 1 / (p : ℝ) ^ 2 else 0) := by
      rw [mul_sum]; apply sum_congr rfl; intro p hp
      simp only [hbig, mem_filter, mem_Icc] at hp
      rw [if_pos ⟨hp.2, by omega⟩]; ring
    rw [this]
    have := (summable_sigmaGt P).sum_le_tsum big (fun _ _ => by split_ifs <;> positivity)
    have hM0 : (0 : ℝ) ≤ 2 * ((M : ℝ) + 1) := by positivity
    exact mul_le_mul_of_nonneg_left this hM0
  have hcard : (big.card : ℝ) ≤ 2 * Real.sqrt (2 ^ ℓ) := by
    have h1 : big.card ≤ K := by
      refine (card_filter_le _ _).trans ?_
      rw [Nat.card_Icc]; omega
    have h2 : (K : ℝ) ≤ Real.sqrt ((4 * 2 ^ ℓ : ℕ) : ℝ) := Real.nat_sqrt_le_real_sqrt
    have h3 : Real.sqrt ((4 * 2 ^ ℓ : ℕ) : ℝ) = 2 * Real.sqrt (2 ^ ℓ) := by
      push_cast
      rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have : (big.card : ℝ) ≤ K := by exact_mod_cast h1
    linarith
  have hsplit' : (sqfCount ρ₁ ρ₂ e d M : ℝ) + Bad.card = Nd d M := by exact_mod_cast hsplit
  simp only [nsmul_eq_mul] at hs1 hs2
  nlinarith

theorem sigmaGt_nonneg (P : ℕ) : 0 ≤ sigmaGt P :=
  tsum_nonneg (fun p => by split_ifs <;> positivity)

theorem two_pow_mul_eight_div_sqrt (ℓ : ℕ) :
    (2 : ℝ) ^ ℓ * (8 / Real.sqrt (2 ^ ℓ)) = 8 * Real.sqrt (2 ^ ℓ) := by
  rw [mul_div_assoc', mul_comm, mul_div_assoc, Real.div_sqrt]

/-- `m'(ℓ, P) = min(A/8 - (5/4) σ_>(P), A/5 - 2 σ_>(P)) - ∑_{3 ≤ p ≤ P} e_p(ℓ) - 8 · 2^{-ℓ/2}`,
with `A = γ(ℓ) (1 - 2σ(P))` (the definition before `prop:e46-condition`). -/
noncomputable def mPrime (ℓ P : ℕ) (ep : ℕ → ℝ) : ℝ :=
  min (gammaE ℓ * (1 - 2 * sigmaLe P) / 8 - 5 / 4 * sigmaGt P)
      (gammaE ℓ * (1 - 2 * sigmaLe P) / 5 - 2 * sigmaGt P)
    - ∑ p ∈ oddPrimesLe P, ep p - 8 / Real.sqrt (2 ^ ℓ)

/-- `N^{(d)}(M) ≥ γ(ℓ) #{x < 2^ℓ : c_ℓ = 0, W ≡ π}` for the parity `π` that makes `U ≡ d`
(the step `N^{(d)}(M) ≥ 2^ℓ γ(ℓ) Pr(c_ℓ = 0, U ≡ d)` of the proofs). -/
theorem Nd_ge_gamma_parCount {d : ℤ} (hd : -1 ≤ d ∧ d ≤ 1) (M : ℕ) :
    ∃ π < 2, gammaE M.size * parCount M π ≤ Nd d M := by
  set ℓ := M.size with hℓ
  have hML : M < 2 ^ ℓ := Nat.lt_size_self M
  obtain ⟨v, hv, hvpar⟩ : ∃ v : ℕ, v < 2 ∧ ((s M : ℤ) + (v : ℤ)) % 2 = d % 2 := by
    by_cases hc : ((s M : ℤ) - d) % 2 = 0
    · exact ⟨0, by omega, by omega⟩
    · exact ⟨1, by omega, by omega⟩
  refine ⟨v, hv, ?_⟩
  have hg := gamma_mul_card_le hML hd
  rw [← gammaNum_eq] at hg
  have hsub : parCount M v ≤ ((range (2 ^ ℓ)).filter
      (fun x => carry M x ℓ = 0 ∧ (U M x ℓ : ℤ) % 2 = d % 2)).card := by
    rw [parCount_eq_P, ← hℓ]
    apply card_le_card
    intro x hx
    simp only [P, mem_filter] at hx ⊢
    obtain ⟨hx, hc, hV⟩ := hx
    refine ⟨hx, hc, ?_⟩
    have hcc := chain_c (x := x) hML
    rw [← V_eq_W hc] at hcc
    unfold Nat.ModEq at hcc
    omega
  have h2 : gammaNum ℓ * parCount M v ≤ 2 ^ ℓ * Nd d M :=
    (Nat.mul_le_mul_left _ hsub).trans hg
  have h2' : (gammaNum ℓ : ℝ) * parCount M v ≤ 2 ^ ℓ * Nd d M := by exact_mod_cast h2
  have hX : (0 : ℝ) < 2 ^ ℓ := by positivity
  rw [gammaE, div_mul_eq_mul_div, div_le_iff₀ hX]
  linarith

/-- **Proposition `prop:e46-condition`.** Let `(ρ₁, ρ₂, e, d, M)` be a shape with `e ∈ {1, 2}`,
`1 ≤ ρ_i < 2^e` (this covers every shape of `lem:shapes`), `d ∈ {-1, 0, 1}`, `M ≥ 1` and
`N^{(d)}(M) > 0`; let `ℓ = L(M)`, `P` a natural number, and `e_p(ℓ)` admissible values for the odd
primes `p ≤ P`. Then the number of pairs of the shape with `a`, `b` squarefree is at least
`2^ℓ m'(ℓ, P)`. Fully covered (with `n` not needed: the proof uses only `a, b < 4 · 2^ℓ`). -/
theorem prop_e46_condition {ρ₁ ρ₂ e M : ℕ} {d : ℤ} (hr₁ : ShapeRho e ρ₁) (hr₂ : ShapeRho e ρ₂)
    (hd : -1 ≤ d ∧ d ≤ 1) (hM : 1 ≤ M) (hN : 0 < Nd d M) (P : ℕ) (ep : ℕ → ℝ)
    (hadm : ∀ p ∈ oddPrimesLe P, PairAdmissible p M.size (ep p)) :
    (2 : ℝ) ^ M.size * mPrime M.size P ep ≤ sqfCount ρ₁ ρ₂ e d M := by
  set ℓ := M.size with hℓ
  have hsieve := shape_sieve hr₁ hr₂ hd P ep hadm
  rw [← hℓ] at hsieve
  have hML : M < 2 ^ ℓ := Nat.lt_size_self M
  have hX : (0 : ℝ) < 2 ^ ℓ := by positivity
  have hY : ((M : ℝ) + 1) ≤ 2 ^ ℓ := by exact_mod_cast hML
  have hσ := sigmaLe_lt P
  have hσg := sigmaGt_nonneg P
  have hγ : 0 ≤ gammaE ℓ := by rw [gammaE]; positivity
  set A := gammaE ℓ * (1 - 2 * sigmaLe P) with hA
  have hA0 : 0 ≤ A := mul_nonneg hγ (by linarith)
  have hsq := two_pow_mul_eight_div_sqrt ℓ
  have hs0 : 0 ≤ Real.sqrt (2 ^ ℓ) := Real.sqrt_nonneg _
  set E := ∑ p ∈ oddPrimesLe P, ep p
  set mn := min (A / 8 - 5 / 4 * sigmaGt P) (A / 5 - 2 * sigmaGt P) with hmn
  have hgoal : (2 : ℝ) ^ ℓ * mPrime ℓ P ep = 2 ^ ℓ * mn - 2 ^ ℓ * E - 8 * Real.sqrt (2 ^ ℓ) := by
    rw [mPrime, ← hA, ← hmn, ← hsq]; ring
  rw [hgoal]
  -- it suffices that `N (1 - 2σ) - 2σ_> (M + 1) ≥ 2^ℓ · mn`
  suffices hkey : 2 ^ ℓ * mn ≤ (Nd d M : ℝ) * (1 - 2 * sigmaLe P) - 2 * sigmaGt P * ((M : ℝ) + 1) by
    linarith
  by_cases hmer : IsMersenne M
  · -- `M = 2^k - 1`: `N ≥ 2^ℓ γ(ℓ)` and `M + 1 = 2^ℓ`
    obtain ⟨k, hk⟩ := hmer
    have hMk : M = 2 ^ k - 1 := by omega
    have hkd : (k : ℤ) ≡ d [ZMOD 2] := by
      by_contra hne
      have := Nd_eq_zero_of_mersenne (d := d) hne
      rw [← hMk] at this; omega
    have h3 := ((e42_count hd hM).2.2 k hMk hkd).2
    rw [← hℓ] at h3
    have hsz : ℓ = k := by
      apply le_antisymm
      · exact Nat.size_le.2 (by omega)
      · have h1 : 2 ^ k ≤ 2 ^ ℓ := by omega
        exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).1 h1
    have hYX : ((M : ℝ) + 1) = 2 ^ ℓ := by rw [hsz]; exact_mod_cast hk
    have hmn : mn ≤ A / 5 - 2 * sigmaGt P := min_le_right _ _
    have : (2 : ℝ) ^ ℓ * gammaE ℓ * (1 - 2 * sigmaLe P) ≤ Nd d M * (1 - 2 * sigmaLe P) :=
      mul_le_mul_of_nonneg_right h3 (by linarith)
    rw [hYX]
    have : (2 : ℝ) ^ ℓ * mn ≤ 2 ^ ℓ * (A / 5 - 2 * sigmaGt P) := mul_le_mul_of_nonneg_left hmn hX.le
    nlinarith
  · -- otherwise `N ≥ γ(ℓ) · pc` with `8 pc ≥ 2^ℓ` and `5 pc ≥ M + 1`
    have hM2 : 2 ≤ M := by
      by_contra h
      exact hmer ⟨1, by omega⟩
    obtain ⟨π, hπ, hNπ⟩ := Nd_ge_gamma_parCount hd M
    obtain ⟨_, h8, h5⟩ := e46_ratio hM2 hmer hπ
    rw [← hℓ] at h8
    have h8' : (2 : ℝ) ^ ℓ ≤ 8 * parCount M π := by exact_mod_cast h8
    have h5' : (M : ℝ) + 1 ≤ 5 * parCount M π := by exact_mod_cast h5
    have hNA : A * parCount M π ≤ (Nd d M : ℝ) * (1 - 2 * sigmaLe P) := by
      rw [hA, mul_comm (gammaE ℓ), mul_assoc, mul_comm]
      exact mul_le_mul_of_nonneg_right hNπ (by linarith)
    rcases le_or_gt (8 * ((M : ℝ) + 1)) (5 * 2 ^ ℓ) with hc | hc
    · have : (2 : ℝ) ^ ℓ * mn ≤ 2 ^ ℓ * (A / 8 - 5 / 4 * sigmaGt P) :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) hX.le
      have : A * (2 ^ ℓ / 8) ≤ A * parCount M π := mul_le_mul_of_nonneg_left (by linarith) hA0
      nlinarith
    · have hA5 : A * (((M : ℝ) + 1) / 5) ≤ A * parCount M π :=
        mul_le_mul_of_nonneg_left (by linarith) hA0
      rcases le_or_gt 0 (A / 5 - 2 * sigmaGt P) with ht | ht
      · have : (2 : ℝ) ^ ℓ * mn ≤ 2 ^ ℓ * (A / 8 - 5 / 4 * sigmaGt P) :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) hX.le
        have : (5 * 2 ^ ℓ / 8) * (A / 5 - 2 * sigmaGt P) ≤ ((M : ℝ) + 1) * (A / 5 - 2 * sigmaGt P) :=
          mul_le_mul_of_nonneg_right (by linarith) ht
        nlinarith
      · have : (2 : ℝ) ^ ℓ * mn ≤ 2 ^ ℓ * (A / 5 - 2 * sigmaGt P) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hX.le
        have : (2 : ℝ) ^ ℓ * (A / 5 - 2 * sigmaGt P) ≤ ((M : ℝ) + 1) * (A / 5 - 2 * sigmaGt P) :=
          mul_le_mul_of_nonpos_right hY ht.le
        nlinarith

/-- A **one-class bound** `Δ` (the conclusion of `lem:e42-orbit` (b), with `Δ = Δ_{p^2}(ℓ)`):
for every `M` with `L(M) = ℓ`, every `d ∈ {-1, 0, 1}` and every residue `r` modulo `p^2`,
`|#{x ≤ M : s(x) - s(M-x) = d, x ≡ r} - N^{(d)}(M)/p^2| ≤ 2^ℓ Δ`. -/
def ClassAdmissible (p ℓ : ℕ) (Δ : ℝ) : Prop :=
  ∀ M : ℕ, M.size = ℓ → ∀ d : ℤ, -1 ≤ d → d ≤ 1 → ∀ r : ℕ,
    |(classCount M d (p ^ 2) r r : ℝ) - (Nd d M : ℝ) / (p : ℝ) ^ 2| ≤ 2 ^ ℓ * Δ

/-- Twice a one-class bound is admissible ("twice the bound for one class", before
`prop:e46-condition`). -/
theorem PairAdmissible.of_class {p ℓ : ℕ} {Δ : ℝ} (h : ClassAdmissible p ℓ Δ) :
    PairAdmissible p ℓ (2 * Δ) := by
  intro M hM d hd1 hd2 ra rb
  have ha := h M hM d hd1 hd2 ra
  have hb := h M hM d hd1 hd2 rb
  have hX : (0 : ℝ) ≤ 2 ^ ℓ * Δ := (abs_nonneg _).trans ha
  split_ifs with hab
  · have : classCount M d (p ^ 2) ra rb = classCount M d (p ^ 2) ra ra := by
      rw [classCount, classCount]; congr 1; apply filter_congr; intro x _; rw [hab]
    rw [this, one_mul]; linarith
  · have : classCount M d (p ^ 2) ra rb = classCount M d (p ^ 2) ra ra + classCount M d (p ^ 2) rb rb := by
      rw [classCount, classCount, classCount, ← card_union_of_disjoint]
      · congr 1; ext x; simp only [mem_filter, mem_union, or_self]; tauto
      · rw [disjoint_filter]; intro x _ h1 h2; simp only [or_self] at h1 h2; exact hab (h1.2 ▸ h2.2)
    rw [this]; push_cast
    have := abs_add_le ((classCount M d (p ^ 2) ra ra : ℝ) - Nd d M / (p : ℝ) ^ 2)
      ((classCount M d (p ^ 2) rb rb : ℝ) - Nd d M / (p : ℝ) ^ 2)
    rw [show (classCount M d (p ^ 2) ra ra : ℝ) + classCount M d (p ^ 2) rb rb - 2 * Nd d M / (p : ℝ) ^ 2
      = ((classCount M d (p ^ 2) ra ra : ℝ) - Nd d M / (p : ℝ) ^ 2) +
        ((classCount M d (p ^ 2) rb rb : ℝ) - Nd d M / (p : ℝ) ^ 2) by ring]
    linarith

/-- `m(ℓ, P) = (γ(ℓ)/8)(1 - 2σ(P)) - 2σ_>(P) - 2 ∑_{3 ≤ p ≤ P} Δ_{p^2}(ℓ) - 8 · 2^{-ℓ/2}`. -/
noncomputable def mE42 (ℓ P : ℕ) (Δ : ℕ → ℝ) : ℝ :=
  gammaE ℓ / 8 * (1 - 2 * sigmaLe P) - 2 * sigmaGt P - 2 * ∑ p ∈ oddPrimesLe P, Δ p
    - 8 / Real.sqrt (2 ^ ℓ)

/-- **Lemma `lem:e42-shape`.** For a shape as in `prop_e46_condition` and one-class bounds
`Δ_{p^2}(ℓ)` (as provided by `lem:e42-orbit` (b), whose constants `V_w` come from the
computer-assisted `lem:window`, not formalized: here `Δ` is any family with the one-class
property), the number of pairs of the shape with `a`, `b` squarefree is at least `2^ℓ m(ℓ, P)`,
and at least `2^ℓ (m(ℓ, P) + (7/8) γ(ℓ) (1 - 2σ(P)))` if `M = 2^k - 1`. -/
theorem lem_e42_shape {ρ₁ ρ₂ e M : ℕ} {d : ℤ} (hr₁ : ShapeRho e ρ₁) (hr₂ : ShapeRho e ρ₂)
    (hd : -1 ≤ d ∧ d ≤ 1) (hM : 1 ≤ M) (hN : 0 < Nd d M) (P : ℕ) (Δ : ℕ → ℝ)
    (hadm : ∀ p ∈ oddPrimesLe P, ClassAdmissible p M.size (Δ p)) :
    (2 : ℝ) ^ M.size * mE42 M.size P Δ ≤ sqfCount ρ₁ ρ₂ e d M ∧
    (IsMersenne M → (2 : ℝ) ^ M.size * (mE42 M.size P Δ +
      7 / 8 * gammaE M.size * (1 - 2 * sigmaLe P)) ≤ sqfCount ρ₁ ρ₂ e d M) := by
  set ℓ := M.size with hℓ
  have hsieve := shape_sieve hr₁ hr₂ hd P (fun p => 2 * Δ p)
    (fun p hp => PairAdmissible.of_class (hadm p hp))
  rw [← hℓ, ← mul_sum] at hsieve
  have hML : M < 2 ^ ℓ := Nat.lt_size_self M
  have hX : (0 : ℝ) < 2 ^ ℓ := by positivity
  have hY : ((M : ℝ) + 1) ≤ 2 ^ ℓ := by exact_mod_cast hML
  have hσ := sigmaLe_lt P
  have hσg := sigmaGt_nonneg P
  have hsq := two_pow_mul_eight_div_sqrt ℓ
  have hs0 : 0 ≤ Real.sqrt (2 ^ ℓ) := Real.sqrt_nonneg _
  have hγ : 0 ≤ gammaE ℓ := by rw [gammaE]; positivity
  have hσY : 2 * sigmaGt P * ((M : ℝ) + 1) ≤ 2 * sigmaGt P * 2 ^ ℓ :=
    mul_le_mul_of_nonneg_left hY (by linarith)
  have hgoal : ∀ t : ℝ, (2 : ℝ) ^ ℓ * (mE42 ℓ P Δ + t) =
      2 ^ ℓ * (gammaE ℓ / 8 * (1 - 2 * sigmaLe P) + t) - 2 * sigmaGt P * 2 ^ ℓ
        - 2 ^ ℓ * (2 * ∑ p ∈ oddPrimesLe P, Δ p) - 8 * Real.sqrt (2 ^ ℓ) := by
    intro t; rw [mE42, ← hsq]; ring
  have hcount := e42_count hd hM
  rw [← hℓ] at hcount
  refine ⟨?_, ?_⟩
  · have h0 := hgoal 0
    rw [add_zero] at h0
    rw [add_zero] at h0
    rw [h0]
    have hN8 : (2 : ℝ) ^ ℓ * gammaE ℓ / 8 ≤ Nd d M := by
      by_cases hmer : IsMersenne M
      · obtain ⟨k, hk⟩ := hmer
        have hMk : M = 2 ^ k - 1 := by omega
        have hkd : (k : ℤ) ≡ d [ZMOD 2] := by
          by_contra hne
          have := Nd_eq_zero_of_mersenne (d := d) hne
          rw [← hMk] at this; omega
        have := (hcount.2.2 k hMk hkd).2
        have : 0 ≤ (2 : ℝ) ^ ℓ * gammaE ℓ := by positivity
        linarith
      · exact hcount.2.1 (by by_contra h; exact hmer ⟨1, by omega⟩) hmer
    have : (2 : ℝ) ^ ℓ * gammaE ℓ / 8 * (1 - 2 * sigmaLe P) ≤ Nd d M * (1 - 2 * sigmaLe P) :=
      mul_le_mul_of_nonneg_right hN8 (by linarith)
    nlinarith
  · intro hmer
    rw [hgoal]
    obtain ⟨k, hk⟩ := hmer
    have hMk : M = 2 ^ k - 1 := by omega
    have hkd : (k : ℤ) ≡ d [ZMOD 2] := by
      by_contra hne
      have := Nd_eq_zero_of_mersenne (d := d) hne
      rw [← hMk] at this; omega
    have h3 := (hcount.2.2 k hMk hkd).2
    have : (2 : ℝ) ^ ℓ * gammaE ℓ * (1 - 2 * sigmaLe P) ≤ Nd d M * (1 - 2 * sigmaLe P) :=
      mul_le_mul_of_nonneg_right h3 (by linarith)
    nlinarith

/-! ### Lemma `lem:e46-transfer`: the 2×2 carry-transfer matrices -/

/-- `A_m(α, θ)`: rows indexed by the carry `c`, columns by the next carry `c'`; the row `c = m`
(free) is `(1/2, e(θ)/2)`, the row `c ≠ m` (stuck) has the single entry
`(e(-α) + e(α + θ))/2` in column `c`. -/
noncomputable def Amat (m : ℕ) (α θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  if m = 0 then !![1 / 2, ee θ / 2; 0, (ee (-α) + ee (α + θ)) / 2]
  else !![(ee (-α) + ee (α + θ)) / 2, 0; 1 / 2, ee θ / 2]

/-- The partial sums `u_n(c) = ∑_{x < 2^n, c_n = c} e(α D_n(x) + h x / q)`. -/
noncomputable def uvec (M n : ℕ) (α t : ℝ) (c : ℕ) : ℂ :=
  ∑ x ∈ range (2 ^ n), if carry M x n = c then ee (α * Dst M x n + t * x) else 0

/-- The product `A_{m_0}(α, θ_0) ⋯ A_{m_{n-1}}(α, θ_{n-1})`, `θ_j = 2^j t`. -/
noncomputable def Aprod (M n : ℕ) (α t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((List.range n).map (fun j => Amat (bit M j) α (2 ^ j * t))).prod

theorem uvec_succ (M n : ℕ) (α t : ℝ) (c' : ℕ) :
    uvec M (n + 1) α t c' = ∑ x ∈ range (2 ^ n),
      ((if carry M x (n + 1) = c' then ee (α * Dst M x (n + 1) + t * x) else 0) +
       (if carry M (x + 2 ^ n) (n + 1) = c' then
          ee (α * Dst M (x + 2 ^ n) (n + 1) + t * ((x + 2 ^ n : ℕ) : ℝ)) else 0)) := by
  rw [uvec, pow_succ, mul_two, sum_range_add, ← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  rw [add_comm (2 ^ n) x]

/-- One step of the transfer: `u_{n+1}(c') = 2 ∑_c u_n(c) A_{m_n}(α, θ_n)(c, c')`. -/
theorem uvec_step (M n : ℕ) (α t : ℝ) (c' : Fin 2) :
    uvec M (n + 1) α t c' =
      2 * ∑ c : Fin 2, uvec M n α t c * Amat (bit M n) α (2 ^ n * t) c c' := by
  rw [uvec_succ, Fin.sum_univ_two, uvec, uvec, sum_mul, sum_mul, ← sum_add_distrib, mul_sum]
  apply sum_congr rfl
  intro x hx
  have hx' : x < 2 ^ n := by simpa using hx
  have c0 : carry M x (n + 1) = stepC (bit M n) (carry M x n) 0 := by
    simpa using carry_add_two_pow_mul_succ (M := M) (ε := 0) hx' (by norm_num)
  have c1 : carry M (x + 2 ^ n) (n + 1) = stepC (bit M n) (carry M x n) 1 := by
    simpa using carry_add_two_pow_mul_succ (M := M) (ε := 1) hx' le_rfl
  have d0 : Dst M x (n + 1) = Dst M x n + if carry M x n ≠ bit M n then -1 else 0 := by
    simpa using Dst_add_two_pow_mul_succ (M := M) (ε := 0) hx' (by norm_num)
  have d1 : Dst M (x + 2 ^ n) (n + 1) = Dst M x n + if carry M x n ≠ bit M n then 1 else 0 := by
    have := Dst_add_two_pow_mul_succ (M := M) (ε := 1) hx' le_rfl
    simp only [mul_one] at this; rw [this]; norm_num
  rw [c0, c1, d0, d1]
  have hc := carry_le_one M x n
  have hm := bit_le_one M n
  set D := Dst M x n
  have e1 : ee (α * ((D + 0 : ℤ) : ℝ) + t * ((x + 2 ^ n : ℕ) : ℝ)) =
      ee (α * D + t * x) * ee (2 ^ n * t) := by
    rw [← ee_add]; congr 1; push_cast; ring
  have e0 : ee (α * ((D + 0 : ℤ) : ℝ) + t * (x : ℝ)) = ee (α * D + t * x) := by
    congr 1; push_cast; ring
  have es0 : ee (α * ((D + -1 : ℤ) : ℝ) + t * (x : ℝ)) = ee (α * D + t * x) * ee (-α) := by
    rw [← ee_add]; congr 1; push_cast; ring
  have es1 : ee (α * ((D + 1 : ℤ) : ℝ) + t * ((x + 2 ^ n : ℕ) : ℝ))
      = ee (α * D + t * x) * ee (α + 2 ^ n * t) := by
    rw [← ee_add]; congr 1; push_cast; ring
  rcases (by omega : carry M x n = 0 ∨ carry M x n = 1) with h | h <;>
  rcases (by omega : bit M n = 0 ∨ bit M n = 1) with hb | hb <;>
  fin_cases c' <;>
  simp only [h, hb, stepC, Amat, e0, e1, es0, es1, ne_eq, not_true_eq_false, ite_false, ite_true,
    one_ne_zero, zero_ne_one, OfNat.ofNat_ne_zero, Fin.isValue, Fin.zero_eta, Fin.mk_one,
    Fin.val_zero, Fin.val_one, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons,
    Matrix.head_fin_const, if_true, if_false, not_false_eq_true] <;>
  ring

theorem uvec_eq_Aprod (M : ℕ) (α t : ℝ) : ∀ n (c : Fin 2),
    uvec M n α t c = 2 ^ n * Aprod M n α t 0 c := by
  intro n
  induction n with
  | zero =>
    intro c
    fin_cases c <;> simp [uvec, Aprod, Dst]
  | succ n ih =>
    intro c
    rw [uvec_step, Aprod, List.range_succ, List.map_append, List.prod_append, List.map_singleton,
      List.prod_singleton, Matrix.mul_apply, ← Aprod]
    simp only [ih, pow_succ, mul_sum]
    apply sum_congr rfl
    intro c _
    ring

/-- `S_M(α, h) = ∑_{0 ≤ x ≤ M} e(α (s(x) - s(M - x)) + h x / q)`. -/
noncomputable def SM (M : ℕ) (α : ℝ) (h q : ℤ) : ℂ :=
  ∑ x ∈ range (M + 1), ee (α * ((s x : ℝ) - s (M - x)) + h * x / q)

/-- **Lemma `lem:e46-transfer`** (Lemma X). Let `M ≥ 1` with digits `m_0, …, m_{ℓ-1}`,
`ℓ = L(M)`, `q` an integer, `h` an integer, `α` real, `θ_j = 2^j h / q`. Then
`S_M(α, h) = 2^ℓ (A_{m_0}(α, θ_0) ⋯ A_{m_{ℓ-1}}(α, θ_{ℓ-1}))_{00}`. Fully covered (the hypothesis
`q ≥ 3` odd of the paper is not needed for the identity). -/
theorem lem_e46_transfer (M : ℕ) (α : ℝ) (h q : ℤ) :
    SM M α h q = 2 ^ M.size * Aprod M M.size α ((h : ℝ) / q) 0 0 := by
  set ℓ := M.size
  have hML : M < 2 ^ ℓ := Nat.lt_size_self M
  have := uvec_eq_Aprod M α ((h : ℝ) / q) ℓ 0
  simp only [Fin.val_zero, Nat.cast_zero] at this
  rw [← this, uvec, ← sum_filter]
  have hset : (range (2 ^ ℓ)).filter (fun x => carry M x ℓ = 0) = range (M + 1) := by
    ext x
    simp only [mem_filter, mem_range]
    constructor
    · rintro ⟨hx, hc⟩
      have := (chain_a_le_iff hx hML).2 hc
      omega
    · intro hx
      have hx' : x < 2 ^ ℓ := by omega
      exact ⟨hx', (chain_a_le_iff hx' hML).1 (by omega)⟩
  rw [hset, SM]
  apply sum_congr rfl
  intro x hx
  have hxM : x ≤ M := by simp at hx; omega
  have hxL : x < 2 ^ ℓ := by omega
  have hb := chain_b hxL hML hxM
  rw [← Dst_eq_filter] at hb
  congr 1
  have : ((s x : ℝ) - s (M - x)) = ((Dst M x ℓ : ℤ) : ℝ) := by
    rw [← hb]; push_cast; ring
  rw [this]; ring

end D2Explicit
end DigitSums
#print axioms DigitSums.D2Explicit.e42_parity
#print axioms DigitSums.D2Explicit.e42_parity_sharp
#print axioms DigitSums.D2Explicit.e46_ratio
#print axioms DigitSums.D2Explicit.e46_ratio_sharp
#print axioms DigitSums.D2Explicit.e42_count
#print axioms DigitSums.D2Explicit.shape_sieve
#print axioms DigitSums.D2Explicit.prop_e46_condition
#print axioms DigitSums.D2Explicit.PairAdmissible.of_class
#print axioms DigitSums.D2Explicit.lem_e42_shape
#print axioms DigitSums.D2Explicit.lem_e46_transfer
