import DigitSums.Squarefree

/-!
# Paper IIa, Section 6: cube-free summands, and `k`-free summands for every `k ≥ 3`

Paper: `papers/paper-IIa-elementary/two_summands_elementary.tex`, Section `sec:cubefree`,
Theorem `thm:cubefree` and the first part of Remark `rem:mfree`.

For `k ≥ 2` let `T_k(n)` count the ordered pairs `(a, b)` of `k`-free positive integers with
`a + b = n` and `s(a) = s(b)`, `N_{2^k}(n)` the pairs of positive integers with `a + b = n`,
`2^k ∤ a`, `2^k ∤ b`, `s(a) = s(b)`, and `𝔖_k(n) = ∏_{p > 2} (1 - 2/p^k + [p^k ∣ n]/p^k)`.
Then `T_k(n) = 𝔖_k(n) N_{2^k}(n) + O_k(n/L²)` for `n ≥ 1` (`powfree_ii`). For `k ≥ 3` and
`n ≥ 1`, `N_{2^k}(n) = 0` exactly for `n = 2^j - 1` with `j` odd (`Nk_eq_zero_iff`),
`N_{2^k}(n) ≥ n/(260 √L)` for every other `n ≥ 65` (`Nk_ge`), and `T_k(n) ≥ n/(400 √L)` for
every large `n` outside that family (`powfree_iii`). The case `k = 3` is Theorem 6
(`thm:cubefree`) of the paper (`theorem_cubefree`); the general case is the first part of
Remark `rem:mfree` (`theorem_powfree`), with the constants `260` and `400` the same for every
`k`.

The proof is the one of Section 4 (`Squarefree.lean`) with `k`-th powers in place of squares,
as the paper says: the shapes are now the residues of `a` modulo `2^k` (`NkG_eq_sum`), the
divisor sum `∑_{d odd, d^k ∣ a} μ(d)` detects `k`-free numbers (`nuk_eq_powFree`), one residue
class modulo `lcm(d₁^k, d₂^k)` per shape (`shape_estimate_k`), the finite Euler product
(`euler_pairs_k`), and the tail by the Cauchy–Schwarz inequality, where the sums of
`1/lcm(d₁^k, d₂^k)` are bounded by those for squares. Differences from the paper's proof: the
truncation is `D = L^6` (the paper takes `L²` for cubes) with the cruder tail of
`Squarefree.lean`; `𝔖_k(n) ≥ 91/108` (`Sk_ge`) replaces `𝔖_3(n) > 0.9025`; in (i),
`N_{2^k}(n)` is bounded below through `N_{2^k}(n) ≥ N_4(n)` and Theorem 1 (i) for `n` outside
both families of Theorem 1, and through the shape `(4, 5, 3, 1, 2^{2j-3} - 1)` of Lemma
`lem:brunshape` for `n = 4^j + 1`, `j ≥ 2` (`n = 5` by the pair `(1, 4)`); the paper's computer
check of (i) for `2 ≤ n < 65` is replaced by this argument. Differences in the statements, both
harmless: (i) "exactly when" is proved for `n ≥ 1` (the paper: `n ≥ 2`; `N_8(1) = 0` and
`1 = 2^1 - 1`), and (ii) is stated for `n ≥ 1`, where `n/L²` is defined. Not formalized: the
bound `𝔖_3(n) > 0.9025`, the explicit thresholds `L ≥ 20,684` for (ii) and `L ≥ 8,929` for
(iii) (the constants here are shown to exist, not computed), the computations up to `2^21`,
and the mixed count (`a` squarefree, `b` cube-free) of Remark `rem:mfree`.
-/

namespace DigitSums

open Finset ArithmeticFunction

/-! ### Digits below `2^k` -/

/-- For `ρ < 2^k`, `s(ρ + 2^k x) = s(ρ) + s(x)`. -/
theorem s_add_two_pow_mul : ∀ {k ρ : ℕ}, ρ < 2 ^ k → ∀ x, s (ρ + 2 ^ k * x) = s ρ + s x := by
  intro k
  induction k with
  | zero =>
    intro ρ hρ x
    rw [pow_zero, Nat.lt_one_iff] at hρ
    subst hρ
    simp
  | succ k ih =>
    intro ρ hρ x
    have hρ' : ρ / 2 < 2 ^ k := by rw [pow_succ] at hρ; omega
    have e : ρ + 2 ^ (k + 1) * x = 2 * (ρ / 2 + 2 ^ k * x) + ρ % 2 := by
      rw [pow_succ]; have := Nat.div_add_mod ρ 2; ring_nf; omega
    have eρ : ρ = 2 * (ρ / 2) + ρ % 2 := (Nat.div_add_mod ρ 2).symm
    rcases Nat.mod_two_eq_zero_or_one ρ with h | h
    · rw [e, h, add_zero, s_two_mul, ih hρ', eρ, h, add_zero, s_two_mul]
      congr 2; omega
    · rw [e, h, s_two_mul_add_one, ih hρ', eρ, h, s_two_mul_add_one]
      have : (2 * (ρ / 2) + 1) / 2 = ρ / 2 := by omega
      rw [this]; ring

/-! ### `k`-free numbers and the divisor sum that detects them -/

/-- `a` is `k`-free: `m^k ∣ a` only for `m = 1`. (`PowFree 2` is `Squarefree`, `PowFree 3`
is cube-free.) -/
def PowFree (k a : ℕ) : Prop := ∀ m : ℕ, m ^ k ∣ a → m = 1

instance (k a : ℕ) : Decidable (PowFree k a) :=
  decidable_of_iff (∀ m ∈ range (a + 1), m ^ k ∣ a → m = 1) (by
    constructor
    · intro h m hm
      by_cases hma : m ≤ a
      · exact h m (mem_range.2 (by omega)) hm
      · exfalso
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · have := h 0 (mem_range.2 (by omega)) (by simp); omega
        · rcases Nat.eq_zero_or_pos a with rfl | ha
          · have := h 0 (mem_range.2 (by omega)) (by simp); omega
          · have h1 := Nat.le_of_dvd ha hm
            have h2 : m ≤ m ^ k := Nat.le_self_pow hk.ne' m
            omega
    · intro h m _ hm; exact h m hm)

theorem not_two_pow_dvd_of_powFree {k a : ℕ} (h : PowFree k a) : ¬ 2 ^ k ∣ a := by
  intro h2; have := h 2 h2; omega

/-- The `k`-th root of the largest `k`-th power dividing `a`:
`r = ∏ p^⌊v_p(a)/k⌋`, so that `d^k ∣ a ↔ d ∣ r` (`pow_dvd_iff_dvd_kroot`). -/
noncomputable def kroot (k a : ℕ) : ℕ :=
  (Finsupp.mapRange (fun e => e / k) (Nat.zero_div k) a.factorization).prod (fun p e => p ^ e)

theorem kroot_factorization (k a : ℕ) :
    (kroot k a).factorization =
      Finsupp.mapRange (fun e => e / k) (Nat.zero_div k) a.factorization := by
  unfold kroot
  apply Nat.factorization_prod_pow_eq_self
  intro p hp
  have hp' : p ∈ a.factorization.support :=
    Finsupp.support_mapRange hp
  exact Nat.prime_of_mem_primeFactors hp'

theorem kroot_ne_zero (k a : ℕ) : kroot k a ≠ 0 := by
  unfold kroot
  rw [Finsupp.prod]
  apply prod_ne_zero_iff.2
  intro p hp
  have hp' : p ∈ a.factorization.support := Finsupp.support_mapRange hp
  exact pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp').ne_zero

theorem pow_dvd_iff_dvd_kroot {k a d : ℕ} (hk : 1 ≤ k) (ha : a ≠ 0) :
    d ^ k ∣ a ↔ d ∣ kroot k a := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · constructor
    · intro h; rw [zero_pow (by omega)] at h; exact absurd (Nat.eq_zero_of_zero_dvd h) ha
    · intro h; exact absurd (Nat.eq_zero_of_zero_dvd h) (kroot_ne_zero k a)
  rw [← Nat.factorization_le_iff_dvd (pow_ne_zero k hd.ne') ha,
    ← Nat.factorization_le_iff_dvd hd.ne' (kroot_ne_zero k a), kroot_factorization,
    Nat.factorization_pow]
  constructor
  · intro h p
    have := h p
    simp only [Finsupp.smul_apply, smul_eq_mul, Finsupp.mapRange_apply] at this ⊢
    exact (Nat.le_div_iff_mul_le (by omega)).2 (by linarith)
  · intro h p
    have := h p
    simp only [Finsupp.smul_apply, smul_eq_mul, Finsupp.mapRange_apply] at this ⊢
    have := (Nat.le_div_iff_mul_le (by omega)).1 this
    linarith

/-- `ν_k(a) = ∑_{d ≤ D odd, d^k ∣ a} μ(d)`; with `D ≥ a` this is `[a is k-free]` when
`2^k ∤ a` (`nuk_mono`, `nuk_eq_powFree`). -/
noncomputable def nuk (k D a : ℕ) : ℤ :=
  ∑ d ∈ (range (D + 1)).filter (fun d => d % 2 = 1 ∧ d ^ k ∣ a), (moebius d : ℤ)

theorem le_of_pow_dvd {k a d : ℕ} (hk : 1 ≤ k) (ha : 1 ≤ a) (h : d ^ k ∣ a) : d ≤ a := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · omega
  · exact (Nat.le_self_pow (by omega) d).trans (Nat.le_of_dvd (by omega) h)

/-- For `a ≥ 1` with `2^k ∤ a`, `∑_{d odd, d^k ∣ a} μ(d)` is `1` if `a` is `k`-free and `0`
otherwise. -/
theorem nuk_eq_powFree {k a : ℕ} (hk : 1 ≤ k) (ha : 1 ≤ a) (h2 : ¬ 2 ^ k ∣ a) :
    nuk k a a = if PowFree k a then 1 else 0 := by
  set r := kroot k a
  have hr0 : r ≠ 0 := kroot_ne_zero k a
  have hset : (range (a + 1)).filter (fun d => d % 2 = 1 ∧ d ^ k ∣ a) = r.divisors := by
    ext d
    simp only [mem_filter, mem_range, Nat.mem_divisors]
    rw [← pow_dvd_iff_dvd_kroot hk (by omega)]
    constructor
    · rintro ⟨_, _, hd⟩; exact ⟨hd, hr0⟩
    · rintro ⟨hd, _⟩
      refine ⟨by have := le_of_pow_dvd hk ha hd; omega, ?_, hd⟩
      by_contra hodd
      have h2d : 2 ∣ d := by omega
      exact h2 ((pow_dvd_pow_of_dvd h2d k).trans hd)
  unfold nuk
  rw [hset, sum_divisors_moebius]
  have hiff : PowFree k a ↔ r = 1 := by
    constructor
    · intro h; exact h r ((pow_dvd_iff_dvd_kroot hk (by omega)).2 dvd_rfl)
    · intro h m hm
      rw [pow_dvd_iff_dvd_kroot hk (by omega)] at hm
      rw [show kroot k a = r from rfl, h] at hm
      exact Nat.dvd_one.1 hm
  by_cases h : r = 1
  · rw [ite_eq_left h, ite_eq_left (hiff.2 h)]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (hiff.1 h'))]

theorem nuk_mono {k a D D' : ℕ} (hk : 1 ≤ k) (ha : 1 ≤ a) (hD : a ≤ D) (hD' : a ≤ D') :
    nuk k D a = nuk k D' a := by
  unfold nuk
  congr 1
  ext d
  simp only [mem_filter, mem_range]
  constructor
  · rintro ⟨_, h1, h2⟩; have := le_of_pow_dvd hk ha h2; exact ⟨by omega, h1, h2⟩
  · rintro ⟨_, h1, h2⟩; have := le_of_pow_dvd hk ha h2; exact ⟨by omega, h1, h2⟩

/-! ### The shapes modulo `2^k` -/

/-- `N_{2^k}(n)`: ordered pairs of positive integers `a + b = n` with `2^k ∤ a`, `2^k ∤ b`,
`s(a) = s(b)`. -/
def Nk (k n : ℕ) : ℕ :=
  ((antidiagonal n).filter
    (fun p => 0 < p.1 ∧ 0 < p.2 ∧ ¬ 2 ^ k ∣ p.1 ∧ ¬ 2 ^ k ∣ p.2 ∧ s p.1 = s p.2)).card

/-- `T_k(n)`: ordered pairs of `k`-free positive integers `a + b = n` with `s(a) = s(b)`. -/
def Tk (k n : ℕ) : ℕ :=
  ((antidiagonal n).filter
    (fun p => 0 < p.1 ∧ 0 < p.2 ∧ PowFree k p.1 ∧ PowFree k p.2 ∧ s p.1 = s p.2)).card

section shapesK

variable (G : ℕ → ℕ → Prop) [∀ a b, Decidable (G a b)]

/-- `N_{2^k}(n)` restricted to the pairs with `G a b`. -/
def NkG (k n : ℕ) : ℕ :=
  ((antidiagonal n).filter
    (fun p => (0 < p.1 ∧ 0 < p.2 ∧ ¬ 2 ^ k ∣ p.1 ∧ ¬ 2 ^ k ∣ p.2 ∧ s p.1 = s p.2) ∧
      G p.1 p.2)).card

/-- The residues `ρ = a mod 2^k` that occur: `0 < ρ ≤ n` and `n - ρ ≢ 0 (mod 2^k)`. -/
def Rset (k n : ℕ) : Finset ℕ :=
  (range (2 ^ k)).filter (fun ρ => 0 < ρ ∧ ρ ≤ n ∧ (n - ρ) % 2 ^ k ≠ 0)

/-- The shape of the residue `ρ`: `a = ρ + 2^k x`, `b = r₂ + 2^k (M - x)` with
`r₂ = (n - ρ) mod 2^k`, `M = ⌊(n - ρ)/2^k⌋`, and `s(x) - s(M - x) = s(r₂) - s(ρ)`. -/
def r2 (k n ρ : ℕ) : ℕ := (n - ρ) % 2 ^ k

def Msh (k n ρ : ℕ) : ℕ := (n - ρ) / 2 ^ k

def dsh (k n ρ : ℕ) : ℤ := (s (r2 k n ρ) : ℤ) - s ρ

theorem card_fiber_shape {k n ρ : ℕ} (hρ : ρ ∈ Rset k n) :
    ((antidiagonal n).filter (fun p =>
      ((0 < p.1 ∧ 0 < p.2 ∧ ¬ 2 ^ k ∣ p.1 ∧ ¬ 2 ^ k ∣ p.2 ∧ s p.1 = s p.2) ∧ G p.1 p.2) ∧
        p.1 % 2 ^ k = ρ)).card =
      shapeCount G ρ (r2 k n ρ) (2 ^ k) (dsh k n ρ) (Msh k n ρ) := by
  simp only [Rset, mem_filter, mem_range] at hρ
  obtain ⟨hρq, hρ0, hρn, hr0⟩ := hρ
  set q := 2 ^ k with hqdef
  have hq : 0 < q := by positivity
  set r := r2 k n ρ with hrdef
  set M := Msh k n ρ with hMdef
  have hnr : n - ρ = r + q * M := (Nat.mod_add_div (n - ρ) q).symm
  have hrq : r < q := Nat.mod_lt _ hq
  have hr0' : 0 < r := Nat.pos_of_ne_zero hr0
  have modq : ∀ c x, c < q → (c + q * x) % q = c := fun c x hc => by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]
  have divq : ∀ c x, c < q → (c + q * x) / q = x := fun c x hc => by
    rw [Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt hc, zero_add]
  unfold shapeCount
  apply Finset.card_nbij' (fun p => p.1 / q) (fun x => (ρ + q * x, r + q * (M - x)))
  · rintro ⟨a, b⟩ hp
    simp only [Finset.coe_filter, Set.mem_ofPred_eq,
      Finset.HasAntidiagonal.mem_antidiagonal] at hp ⊢
    obtain ⟨hab, ⟨⟨ha, hb, h2a, h2b, hseq⟩, hG⟩, hmod⟩ := hp
    have ea : a = ρ + q * (a / q) := by rw [← hmod]; exact (Nat.mod_add_div a q).symm
    have h1 : q * (a / q) < q * (M + 1) := by rw [mul_add, mul_one]; omega
    have hle' : a / q ≤ M := Nat.lt_succ_iff.1 (Nat.lt_of_mul_lt_mul_left h1)
    have hle : q * (a / q) ≤ q * M := Nat.mul_le_mul_left q hle'
    have eb : b = r + q * (M - a / q) := by
      rw [Nat.mul_sub]; omega
    refine ⟨Finset.mem_range.2 (by omega), ?_, ?_⟩
    · rw [ea, eb, s_add_two_pow_mul hρq, s_add_two_pow_mul hrq] at hseq
      unfold dsh; rw [← hrdef]; omega
    · rw [← ea, ← eb]; exact hG
  · intro x hx
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq,
      Finset.HasAntidiagonal.mem_antidiagonal] at hx ⊢
    obtain ⟨hx, hd, hG⟩ := hx
    have hxM : x ≤ M := by omega
    refine ⟨?_, ⟨⟨by omega, by omega, ?_, ?_, ?_⟩, hG⟩, modq ρ x hρq⟩
    · rw [Nat.mul_sub]; have : q * x ≤ q * M := Nat.mul_le_mul_left q hxM; omega
    · intro h; have := (Nat.dvd_iff_mod_eq_zero ..).1 h; rw [modq ρ x hρq] at this; omega
    · intro h; have := (Nat.dvd_iff_mod_eq_zero ..).1 h; rw [modq r _ hrq] at this; omega
    · rw [s_add_two_pow_mul hρq, s_add_two_pow_mul hrq]
      unfold dsh at hd; rw [← hrdef] at hd; omega
  · rintro ⟨a, b⟩ hp
    simp only [Finset.coe_filter, Set.mem_ofPred_eq,
      Finset.HasAntidiagonal.mem_antidiagonal] at hp
    obtain ⟨hab, -, hmod⟩ := hp
    have ea : a = ρ + q * (a / q) := by rw [← hmod]; exact (Nat.mod_add_div a q).symm
    have h1 : q * (a / q) < q * (M + 1) := by rw [mul_add, mul_one]; omega
    have hle' : a / q ≤ M := Nat.lt_succ_iff.1 (Nat.lt_of_mul_lt_mul_left h1)
    have hle : q * (a / q) ≤ q * M := Nat.mul_le_mul_left q hle'
    ext
    · simp only; exact ea.symm
    · simp only; rw [Nat.mul_sub]; omega
  · intro x hx
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hx
    simp only
    exact divq ρ x hρq

/-- **The shapes modulo `2^k`**: the pairs counted by `N_{2^k}(n)` with `G a b`, sorted by
`a mod 2^k`. -/
theorem NkG_eq_sum (k n : ℕ) :
    NkG G k n = ∑ ρ ∈ Rset k n, shapeCount G ρ (r2 k n ρ) (2 ^ k) (dsh k n ρ) (Msh k n ρ) := by
  unfold NkG
  rw [card_eq_sum_card_fiberwise (f := fun p => p.1 % 2 ^ k) (t := Rset k n)]
  · apply sum_congr rfl
    intro ρ hρ
    rw [← card_fiber_shape G hρ, filter_filter]
  · rintro ⟨a, b⟩ hp
    simp only [coe_filter, Set.mem_ofPred_eq, Finset.HasAntidiagonal.mem_antidiagonal] at hp
    obtain ⟨hab, ⟨ha, hb, h2a, h2b, -⟩, -⟩ := hp
    have hq : 0 < 2 ^ k := by positivity
    simp only [Finset.mem_coe, Rset, mem_filter, mem_range]
    have hm : a % 2 ^ k ≠ 0 := fun h => h2a (Nat.dvd_of_mod_eq_zero h)
    have hle : a % 2 ^ k ≤ a := Nat.mod_le _ _
    refine ⟨Nat.mod_lt _ hq, Nat.pos_of_ne_zero hm, by omega, ?_⟩
    have e : n - a % 2 ^ k = b + 2 ^ k * (a / 2 ^ k) := by
      have := Nat.mod_add_div a (2 ^ k); omega
    rw [e, Nat.add_mul_mod_self_left]
    exact fun h => h2b (Nat.dvd_of_mod_eq_zero h)

theorem shapeCount_true (ρ₁ ρ₂ q : ℕ) (d : ℤ) (M : ℕ) :
    shapeCount (fun _ _ => True) ρ₁ ρ₂ q d M = Nd d M := by
  unfold shapeCount Nd; simp

theorem Nk_eq_sum (k n : ℕ) :
    Nk k n = ∑ ρ ∈ Rset k n, Nd (dsh k n ρ) (Msh k n ρ) := by
  rw [← sum_congr rfl (fun ρ _ => shapeCount_true ρ (r2 k n ρ) (2 ^ k) (dsh k n ρ) (Msh k n ρ)),
    ← NkG_eq_sum]
  unfold Nk NkG; simp

end shapesK

theorem card_Rset_le (k n : ℕ) : (Rset k n).card ≤ 2 ^ k := by
  unfold Rset; exact (card_filter_le _ _).trans (by simp)

/-- Each shape of `n ≥ 2^(k+1)`: `n = ρ + r₂ + 2^k M`, `M ≥ 1`, `2^{L(M)} ≤ n` and
`L(n) ≤ L(M) + k + 1`. -/
theorem shape_size {k n ρ : ℕ} (hn : 2 ^ (k + 1) ≤ n) (hρ : ρ ∈ Rset k n) :
    n = ρ + r2 k n ρ + 2 ^ k * Msh k n ρ ∧ 1 ≤ Msh k n ρ ∧ 2 ^ (Msh k n ρ).size ≤ n ∧
      n.size ≤ (Msh k n ρ).size + k + 1 := by
  simp only [Rset, mem_filter, mem_range] at hρ
  obtain ⟨hρq, hρ0, hρn, -⟩ := hρ
  set q := 2 ^ k
  have hq : 0 < q := by positivity
  set M := Msh k n ρ
  set r := r2 k n ρ
  have hnr : n - ρ = r + q * M := (Nat.mod_add_div (n - ρ) q).symm
  have hrq : r < q := Nat.mod_lt _ hq
  have h2q : 2 ^ (k + 1) = 2 * q := by rw [pow_succ]; ring
  have hM1 : 1 ≤ M := by
    by_contra h
    have : M = 0 := by omega
    rw [this] at hnr; omega
  refine ⟨by omega, hM1, ?_, ?_⟩
  · have h1 : 2 ^ (M.size - 1) ≤ M := Nat.lt_size.1 (by have := Nat.size_pos.2 hM1; omega)
    have e : 2 ^ M.size = 2 * 2 ^ (M.size - 1) := by
      rw [← pow_succ']; congr 1; have := Nat.size_pos.2 hM1; omega
    have : M ≤ q * M := Nat.le_mul_of_pos_left M hq
    have : 2 ≤ q := by
      have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by
        rcases Nat.eq_zero_or_pos k with h | h
        · subst h; simp [q] at hρq; omega
        · omega)
      simpa using this
    have hqM : q * M ≤ n := by omega
    have h2M : 2 * M ≤ q * M := Nat.mul_le_mul_right M this
    omega
  · rw [Nat.size_le]
    have hM := Nat.lt_size_self M
    rw [pow_add, pow_add, pow_one]
    have h1 : n < q * M + 2 * q := by omega
    have h2 : M + 2 ≤ 2 * 2 ^ M.size := by
      have : 1 ≤ 2 ^ M.size := Nat.one_le_two_pow; omega
    have h3 : q * (M + 2) ≤ q * (2 * 2 ^ M.size) := Nat.mul_le_mul_left q h2
    have e1 : q * (M + 2) = q * M + 2 * q := by ring
    have e2 : q * (2 * 2 ^ M.size) = 2 ^ M.size * 2 ^ k * 2 := by simp only [q]; ring
    omega

/-! ### The pairs with `d₁^k ∣ a`, `d₂^k ∣ b`: one shape -/

/-- The condition `d₁^k ∣ a`, `d₂^k ∣ b`. -/
def Gk (k d₁ d₂ a b : ℕ) : Prop := d₁ ^ k ∣ a ∧ d₂ ^ k ∣ b

instance (k d₁ d₂ a b : ℕ) : Decidable (Gk k d₁ d₂ a b) := by unfold Gk; infer_instance

/-- In one shape, `d₁^k ∣ a(x)` and `d₂^k ∣ b(x)` depend only on `x` mod `lcm(d₁^k, d₂^k)`. -/
theorem Gk_shape_iff {k d₁ d₂ ρ₁ ρ₂ u M n x : ℕ} (hn : n = ρ₁ + ρ₂ + u * M) (hx : x ≤ M) :
    Gk k d₁ d₂ (ρ₁ + u * x) (ρ₂ + u * (M - x)) ↔
      d₁ ^ k ∣ ρ₁ + u * (x % Nat.lcm (d₁ ^ k) (d₂ ^ k)) ∧
        ((d₂ ^ k : ℕ) : ℤ) ∣ (n : ℤ) - ((ρ₁ + u * (x % Nat.lcm (d₁ ^ k) (d₂ ^ k)) : ℕ) : ℤ) := by
  set Q := Nat.lcm (d₁ ^ k) (d₂ ^ k)
  have hxQ := Nat.mod_add_div x Q
  have hAQ : d₁ ^ k ∣ Q := Nat.dvd_lcm_left _ _
  have hBQ : d₂ ^ k ∣ Q := Nat.dvd_lcm_right _ _
  unfold Gk
  have eA : ρ₁ + u * x = (ρ₁ + u * (x % Q)) + u * Q * (x / Q) := by
    conv_lhs => rw [← hxQ]
    ring
  have hxZ : (x : ℤ) = ((x % Q : ℕ) : ℤ) + (Q : ℤ) * ((x / Q : ℕ) : ℤ) := by
    exact_mod_cast hxQ.symm
  have eB : ((ρ₂ + u * (M - x) : ℕ) : ℤ) =
      ((n : ℤ) - ((ρ₁ + u * (x % Q) : ℕ) : ℤ)) - (u * Q * (x / Q) : ℕ) := by
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hx, hn]
    simp only [Nat.cast_add, Nat.cast_mul]
    linear_combination (-(u : ℤ)) * hxZ
  have hdA : d₁ ^ k ∣ u * Q * (x / Q) := Dvd.dvd.mul_right (Dvd.dvd.mul_left hAQ u) _
  have hdB : ((d₂ ^ k : ℕ) : ℤ) ∣ ((u * Q * (x / Q) : ℕ) : ℤ) :=
    Int.natCast_dvd_natCast.2 (Dvd.dvd.mul_right (Dvd.dvd.mul_left hBQ u) _)
  have hB : d₂ ^ k ∣ ρ₂ + u * (M - x) ↔
      ((d₂ ^ k : ℕ) : ℤ) ∣ (n : ℤ) - ((ρ₁ + u * (x % Q) : ℕ) : ℤ) := by
    rw [← Int.natCast_dvd_natCast, eB, dvd_sub_left hdB]
  rw [eA, Nat.dvd_add_left hdA, hB]

theorem shapeCount_Gk_eq_sum {k d₁ d₂ ρ₁ ρ₂ u M n : ℕ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (d : ℤ)
    (hn : n = ρ₁ + ρ₂ + u * M) :
    shapeCount (Gk k d₁ d₂) ρ₁ ρ₂ u d M =
      ∑ r ∈ (range (Nat.lcm (d₁ ^ k) (d₂ ^ k))).filter (fun r => d₁ ^ k ∣ ρ₁ + u * r ∧
          ((d₂ ^ k : ℕ) : ℤ) ∣ (n : ℤ) - ((ρ₁ + u * r : ℕ) : ℤ)),
        ((range (M + 1)).filter (fun x => x ≡ r [MOD Nat.lcm (d₁ ^ k) (d₂ ^ k)] ∧
          (s x : ℤ) - s (M - x) = d)).card := by
  set Q := Nat.lcm (d₁ ^ k) (d₂ ^ k)
  set R := (range Q).filter (fun r => d₁ ^ k ∣ ρ₁ + u * r ∧
    ((d₂ ^ k : ℕ) : ℤ) ∣ (n : ℤ) - ((ρ₁ + u * r : ℕ) : ℤ))
  unfold shapeCount
  have hQ0 : 0 < Q := Nat.lcm_pos (pow_pos hd₁ k) (pow_pos hd₂ k)
  have hfilter : (range (M + 1)).filter
      (fun x => (s x : ℤ) - s (M - x) = d ∧ Gk k d₁ d₂ (ρ₁ + u * x) (ρ₂ + u * (M - x))) =
      (range (M + 1)).filter (fun x => (s x : ℤ) - s (M - x) = d ∧ x % Q ∈ R) := by
    apply filter_congr
    intro x hx
    have hxM : x ≤ M := by simp at hx; omega
    rw [Gk_shape_iff hn hxM]
    simp only [R, mem_filter, mem_range]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, Nat.mod_lt _ hQ0, h2⟩
    · rintro ⟨h1, _, h2⟩; exact ⟨h1, h2⟩
  rw [hfilter, card_eq_sum_card_fiberwise (f := fun x => x % Q) (t := R)]
  · apply sum_congr rfl
    intro r hr
    have hrQ : r < Q := by simp only [R, mem_filter, mem_range] at hr; exact hr.1
    rw [filter_filter]
    congr 1
    apply filter_congr
    intro x _
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩
      exact ⟨by unfold Nat.ModEq; rw [Nat.mod_eq_of_lt hrQ]; exact h3, h1⟩
    · rintro ⟨h1, h2⟩
      have h3 : x % Q = r := by unfold Nat.ModEq at h1; rwa [Nat.mod_eq_of_lt hrQ] at h1
      exact ⟨⟨h2, h3 ▸ hr⟩, h3⟩
  · intro x hx
    simp only [coe_filter, Set.mem_ofPred_eq] at hx
    exact Finset.mem_coe.2 hx.2.2

/-- The density of the pairs with `d₁^k ∣ a`, `d₂^k ∣ b`:
`[gcd(d₁^k, d₂^k) ∣ n] / lcm(d₁^k, d₂^k)`, the paper's `[g^k ∣ n] g^k/(d₁ d₂)^k`. -/
noncomputable def cck (n k d₁ d₂ : ℕ) : ℝ :=
  if Nat.gcd (d₁ ^ k) (d₂ ^ k) ∣ n then 1 / (Nat.lcm (d₁ ^ k) (d₂ ^ k) : ℝ) else 0

theorem lcm_pow_odd {k d₁ d₂ : ℕ} (h₁ : d₁ % 2 = 1) (h₂ : d₂ % 2 = 1) :
    Nat.lcm (d₁ ^ k) (d₂ ^ k) % 2 = 1 := by
  have hdvd : Nat.lcm (d₁ ^ k) (d₂ ^ k) ∣ d₁ ^ k * d₂ ^ k := Nat.lcm_dvd_mul _ _
  by_contra h
  have h2 : 2 ∣ Nat.lcm (d₁ ^ k) (d₂ ^ k) := by omega
  have := h2.trans hdvd
  rcases (Nat.Prime.dvd_mul Nat.prime_two).1 this with h | h <;>
  · have := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h; omega

theorem coprime_two_pow_of_odd {j Q : ℕ} (hQ : Q % 2 = 1) : Nat.Coprime (2 ^ j) Q :=
  Nat.Coprime.pow_left j ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 (by omega))

/-- One shape, exponent `k`: `|#{x : D(x) = d, d₁^k ∣ a(x), d₂^k ∣ b(x)} - ε N^{(d)}(M)/Q| ≤
ε 2^L (1-θ₀)^⌊L/W_Q⌋`, `ε = [gcd(d₁^k, d₂^k) ∣ n]`, `Q = lcm(d₁^k, d₂^k) ≥ 3`, `L = L(M)`. -/
theorem shape_estimate_k {k d₁ d₂ ρ₁ ρ₂ j M n : ℕ} (hd₁ : d₁ % 2 = 1) (hd₂ : d₂ % 2 = 1)
    (hQ : 3 ≤ Nat.lcm (d₁ ^ k) (d₂ ^ k)) (d : ℤ) (hn : n = ρ₁ + ρ₂ + 2 ^ j * M) :
    |(shapeCount (Gk k d₁ d₂) ρ₁ ρ₂ (2 ^ j) d M : ℝ) -
        (if Nat.gcd (d₁ ^ k) (d₂ ^ k) ∣ n then 1 else 0) * (Nd d M : ℝ) /
          Nat.lcm (d₁ ^ k) (d₂ ^ k)| ≤
      (if Nat.gcd (d₁ ^ k) (d₂ ^ k) ∣ n then 1 else 0) *
        (2 ^ M.size * (1 - θ₀) ^ (M.size / Wq (Nat.lcm (d₁ ^ k) (d₂ ^ k)))) := by
  have hpos₁ : 0 < d₁ := by omega
  have hpos₂ : 0 < d₂ := by omega
  rw [shapeCount_Gk_eq_sum hpos₁ hpos₂ d hn]
  have hcard := card_crt_affine (pow_pos hpos₁ k) (pow_pos hpos₂ k) n ρ₁ (2 ^ j)
    (coprime_two_pow_of_odd (lcm_pow_odd hd₁ hd₂))
  by_cases hg : Nat.gcd (d₁ ^ k) (d₂ ^ k) ∣ n
  · rw [ite_eq_left hg] at hcard ⊢
    obtain ⟨r, hr⟩ := card_eq_one.1 hcard
    rw [hr, sum_singleton, one_mul, one_mul]
    exact cor_classes M hQ (lcm_pow_odd hd₁ hd₂) d r
  · rw [ite_eq_right hg] at hcard ⊢
    rw [card_eq_zero.1 hcard, sum_empty]
    simp

/-- **Main part, one pair `(d₁, d₂)`, exponent `k`**: for `n ≥ 2^(k+1)` and odd `d₁, d₂` with
`Q = lcm(d₁^k, d₂^k) ≥ 3`,
`|#{(a, b) : d₁^k ∣ a, d₂^k ∣ b} - c_k(d₁, d₂) N_{2^k}(n)| ≤ 2^k n (1-θ₀)^⌊(L(n)-k-1)/W_Q⌋`. -/
theorem pair_estimate_k {k n d₁ d₂ : ℕ} (hn : 2 ^ (k + 1) ≤ n) (hd₁ : d₁ % 2 = 1)
    (hd₂ : d₂ % 2 = 1) (hQ : 3 ≤ Nat.lcm (d₁ ^ k) (d₂ ^ k)) :
    |(NkG (Gk k d₁ d₂) k n : ℝ) - cck n k d₁ d₂ * Nk k n| ≤
      2 ^ k * n * (1 - θ₀) ^ ((n.size - (k + 1)) / Wq (Nat.lcm (d₁ ^ k) (d₂ ^ k))) := by
  set Q := Nat.lcm (d₁ ^ k) (d₂ ^ k)
  set ε : ℝ := if Nat.gcd (d₁ ^ k) (d₂ ^ k) ∣ n then 1 else 0 with hε
  have hcc : cck n k d₁ d₂ = ε / Q := by
    unfold cck; rw [hε]; split_ifs <;> simp [Q]
  have hε01 : 0 ≤ ε ∧ ε ≤ 1 := by rw [hε]; split_ifs <;> norm_num
  rw [NkG_eq_sum, Nk_eq_sum, hcc]
  push_cast
  rw [mul_sum, ← sum_sub_distrib]
  have hρ0 := one_sub_θ₀_nonneg
  have hρ1 := one_sub_θ₀_le_one
  set E := (n : ℝ) * (1 - θ₀) ^ ((n.size - (k + 1)) / Wq Q)
  have hterm : ∀ ρ ∈ Rset k n,
      |(shapeCount (Gk k d₁ d₂) ρ (r2 k n ρ) (2 ^ k) (dsh k n ρ) (Msh k n ρ) : ℝ) -
        ε / Q * (Nd (dsh k n ρ) (Msh k n ρ) : ℝ)| ≤ E := by
    intro ρ hρ
    obtain ⟨hnM, hM1, hpow, hsz⟩ := shape_size hn hρ
    have hest := shape_estimate_k (ρ₁ := ρ) (ρ₂ := r2 k n ρ) (j := k) (M := Msh k n ρ) hd₁ hd₂
      hQ (dsh k n ρ) hnM
    rw [show ε / (Q : ℝ) * (Nd (dsh k n ρ) (Msh k n ρ) : ℝ) =
      ε * (Nd (dsh k n ρ) (Msh k n ρ) : ℝ) / Q by ring]
    refine hest.trans ?_
    set M := Msh k n ρ
    have hexp : (n.size - (k + 1)) / Wq Q ≤ M.size / Wq Q := Nat.div_le_div_right (by omega)
    have hρpow : (1 - θ₀) ^ (M.size / Wq Q) ≤ (1 - θ₀) ^ ((n.size - (k + 1)) / Wq Q) :=
      pow_le_pow_of_le_one hρ0 hρ1 hexp
    have hpowR : (2 : ℝ) ^ M.size ≤ n := by exact_mod_cast hpow
    calc ε * (2 ^ M.size * (1 - θ₀) ^ (M.size / Wq Q))
        ≤ 1 * E := by
          apply mul_le_mul hε01.2 _ (by positivity) (by norm_num)
          exact mul_le_mul hpowR hρpow (by positivity) (by positivity)
      _ = E := one_mul _
  calc _ ≤ ∑ ρ ∈ Rset k n, |(shapeCount (Gk k d₁ d₂) ρ (r2 k n ρ) (2 ^ k) (dsh k n ρ)
          (Msh k n ρ) : ℝ) - ε / Q * (Nd (dsh k n ρ) (Msh k n ρ) : ℝ)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ρ ∈ Rset k n, E := sum_le_sum hterm
    _ = (Rset k n).card * E := by rw [sum_const, nsmul_eq_mul]
    _ ≤ 2 ^ k * E := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast card_Rset_le k n
    _ = 2 ^ k * n * (1 - θ₀) ^ ((n.size - (k + 1)) / Wq Q) := by ring

/-! ### The sieve identities, exponent `k` -/

/-- The pairs counted by `N_{2^k}(n)`. -/
def Akset (k n : ℕ) : Finset (ℕ × ℕ) :=
  (antidiagonal n).filter
    (fun p => 0 < p.1 ∧ 0 < p.2 ∧ ¬ 2 ^ k ∣ p.1 ∧ ¬ 2 ^ k ∣ p.2 ∧ s p.1 = s p.2)

theorem Nk_eq_card (k n : ℕ) : Nk k n = (Akset k n).card := rfl

theorem NkG_eq_card (G : ℕ → ℕ → Prop) [∀ a b, Decidable (G a b)] (k n : ℕ) :
    NkG G k n = ((Akset k n).filter (fun p => G p.1 p.2)).card := by
  unfold NkG Akset; rw [filter_filter]

theorem mem_Akset {k n : ℕ} {p : ℕ × ℕ} (hp : p ∈ Akset k n) :
    p.1 + p.2 = n ∧ 0 < p.1 ∧ 0 < p.2 ∧ ¬ 2 ^ k ∣ p.1 ∧ ¬ 2 ^ k ∣ p.2 ∧ s p.1 = s p.2 := by
  simp only [Akset, mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hp
  exact ⟨hp.1, hp.2⟩

theorem nuk_eq_sum (k D a : ℕ) :
    nuk k D a = ∑ d ∈ Dodd D, if d ^ k ∣ a then (moebius d : ℤ) else 0 := by
  unfold nuk Dodd
  rw [← sum_filter, filter_filter]

/-- `T_k(n) = ∑_{(a, b)} ν_k(a) ν_k(b)` over the pairs counted by `N_{2^k}(n)`. -/
theorem Tk_eq_sum_nu {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    (Tk k n : ℤ) = ∑ p ∈ Akset k n, nuk k n p.1 * nuk k n p.2 := by
  have h : ∀ p ∈ Akset k n, nuk k n p.1 * nuk k n p.2 =
      if PowFree k p.1 ∧ PowFree k p.2 then 1 else 0 := by
    intro p hp
    obtain ⟨hab, h1, h2, h3, h4, -⟩ := mem_Akset hp
    rw [nuk_mono hk h1 (by omega) le_rfl, nuk_mono hk h2 (by omega) le_rfl,
      nuk_eq_powFree hk h1 h3, nuk_eq_powFree hk h2 h4]
    split_ifs <;> simp_all
  rw [sum_congr rfl h, sum_boole]
  unfold Tk Akset
  rw [filter_filter]
  congr 2
  apply filter_congr
  intro p _
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨⟨h1, h2, not_two_pow_dvd_of_powFree h3, not_two_pow_dvd_of_powFree h4, h5⟩, h3, h4⟩
  · rintro ⟨⟨h1, h2, -, -, h5⟩, h3, h4⟩
    exact ⟨h1, h2, h3, h4, h5⟩

theorem Tk_le_Nk (k n : ℕ) : Tk k n ≤ Nk k n := by
  unfold Tk Nk
  apply card_le_card
  intro p hp
  simp only [mem_filter] at hp ⊢
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hp
  exact ⟨h0, h1, h2, not_two_pow_dvd_of_powFree h3, not_two_pow_dvd_of_powFree h4, h5⟩

/-- `∑ ν₀ ν₀ = ∑_{d₁, d₂ ≤ D odd} μ(d₁) μ(d₂) #{(a, b) : d₁^k ∣ a, d₂^k ∣ b}`. -/
theorem sum_nuk_expand (k D n : ℕ) :
    ∑ p ∈ Akset k n, nuk k D p.1 * nuk k D p.2 =
      ∑ d₁ ∈ Dodd D, ∑ d₂ ∈ Dodd D,
        (moebius d₁ : ℤ) * moebius d₂ * (NkG (Gk k d₁ d₂) k n : ℤ) := by
  simp only [nuk_eq_sum, sum_mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro d₁ _
  rw [sum_comm]
  apply sum_congr rfl
  intro d₂ _
  rw [NkG_eq_card, card_eq_sum_ones, sum_filter]
  push_cast
  rw [mul_sum]
  apply sum_congr rfl
  intro p _
  unfold Gk
  split_ifs <;> simp_all

theorem NkG_one_one (k n : ℕ) : NkG (Gk k 1 1) k n = Nk k n := by
  rw [NkG_eq_card, Nk_eq_card]
  congr 1
  apply filter_true_of_mem
  intro p _
  simp [Gk]

theorem cck_one_one (n k : ℕ) : cck n k 1 1 = 1 := by simp [cck]

/-! ### The sums of `1/lcm(d₁^k, d₂^k)` are at most those for squares -/

theorem lcm_sq_dvd_lcm_pow {k d₁ d₂ : ℕ} (hk : 2 ≤ k) :
    Nat.lcm (d₁ ^ 2) (d₂ ^ 2) ∣ Nat.lcm (d₁ ^ k) (d₂ ^ k) :=
  Nat.lcm_dvd ((pow_dvd_pow d₁ hk).trans (Nat.dvd_lcm_left _ _))
    ((pow_dvd_pow d₂ hk).trans (Nat.dvd_lcm_right _ _))

theorem inv_lcm_pow_le {k d₁ d₂ : ℕ} (hk : 2 ≤ k) (h₁ : 1 ≤ d₁) (h₂ : 1 ≤ d₂) :
    (1 : ℝ) / (Nat.lcm (d₁ ^ k) (d₂ ^ k) : ℝ) ≤ 1 / (Nat.lcm (d₁ ^ 2) (d₂ ^ 2) : ℝ) := by
  have h0 : 0 < Nat.lcm (d₁ ^ 2) (d₂ ^ 2) := Nat.lcm_pos (by positivity) (by positivity)
  have hk0 : 0 < Nat.lcm (d₁ ^ k) (d₂ ^ k) := Nat.lcm_pos (by positivity) (by positivity)
  have hle := Nat.le_of_dvd hk0 (lcm_sq_dvd_lcm_pow (d₁ := d₁) (d₂ := d₂) hk)
  apply one_div_le_one_div_of_le (by exact_mod_cast h0)
  exact_mod_cast hle

/-! ### The constant: a finite Euler product, exponent `k` -/

theorem cck_prime_mul_left {n k p e₁ e₂ : ℕ} (hp : p.Prime) (he₁ : 0 < e₁)
    (hpe₂ : ¬ p ∣ e₂) : cck n k (p * e₁) e₂ = cck n k e₁ e₂ / (p : ℝ) ^ k := by
  have hcop : Nat.Coprime (p ^ k) (e₂ ^ k) :=
    Nat.Coprime.pow k k ((Nat.Prime.coprime_iff_not_dvd hp).2 hpe₂)
  unfold cck
  rw [mul_pow, Nat.Coprime.gcd_mul_left_cancel _ hcop,
    lcm_coprime_mul (pow_pos he₁ k) hcop]
  split_ifs
  · push_cast; field_simp
  · simp

theorem cck_comm (n k d₁ d₂ : ℕ) : cck n k d₁ d₂ = cck n k d₂ d₁ := by
  unfold cck; rw [Nat.gcd_comm, Nat.lcm_comm]

theorem cck_prime_mul_both {n k p e₁ e₂ : ℕ} (hp : p.Prime) (hpe₁ : ¬ p ∣ e₁) :
    cck n k (p * e₁) (p * e₂) = (if p ^ k ∣ n then 1 else 0) / (p : ℝ) ^ k * cck n k e₁ e₂ := by
  have hcop : Nat.Coprime (p ^ k) (Nat.gcd (e₁ ^ k) (e₂ ^ k)) := by
    apply Nat.Coprime.coprime_dvd_right (Nat.gcd_dvd_left _ _)
    exact Nat.Coprime.pow k k ((Nat.Prime.coprime_iff_not_dvd hp).2 hpe₁)
  unfold cck
  rw [mul_pow, mul_pow, Nat.gcd_mul_left, Nat.lcm_mul_left]
  have hiff : p ^ k * Nat.gcd (e₁ ^ k) (e₂ ^ k) ∣ n ↔
      p ^ k ∣ n ∧ Nat.gcd (e₁ ^ k) (e₂ ^ k) ∣ n := by
    constructor
    · intro h
      exact ⟨(dvd_mul_right _ _).trans h, (dvd_mul_left _ _).trans h⟩
    · rintro ⟨h1, h2⟩; exact hcop.mul_dvd_of_dvd_of_dvd h1 h2
  have hp0 : (p : ℝ) ^ k ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
  by_cases h1 : p ^ k ∣ n <;> by_cases h2 : Nat.gcd (e₁ ^ k) (e₂ ^ k) ∣ n
  · simp only [hiff, h1, h2, and_self, ite_true]; push_cast; field_simp
  · simp [hiff, h1, h2]
  · simp [hiff, h1, h2]
  · simp [hiff, h1, h2]

/-- The summand `μ(d₁) μ(d₂) c_k(d₁, d₂)`. -/
noncomputable def Fmuk (n k d₁ d₂ : ℕ) : ℝ := (moebius d₁ : ℝ) * (moebius d₂ : ℝ) * cck n k d₁ d₂

/-- The local factor `1 - 2/p^k + [p^k ∣ n]/p^k`. -/
noncomputable def locfk (n k p : ℕ) : ℝ :=
  1 - 2 / (p : ℝ) ^ k + (if p ^ k ∣ n then 1 else 0) / (p : ℝ) ^ k

/-- **Finite Euler product, exponent `k`**: for a finite set `P` of primes, with `Q = ∏ P`,
`∑_{d₁, d₂ ∣ Q} μ(d₁) μ(d₂) c_k(d₁, d₂) = ∏_{p ∈ P} (1 - 2/p^k + [p^k ∣ n]/p^k)`. -/
theorem euler_pairs_k (n k : ℕ) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    ∑ d₁ ∈ (∏ p ∈ P, p).divisors, ∑ d₂ ∈ (∏ p ∈ P, p).divisors, Fmuk n k d₁ d₂ =
      ∏ p ∈ P, locfk n k p := by
  induction P using Finset.induction_on with
  | empty => simp [Fmuk, cck_one_one]
  | insert p P hpP ih =>
    have hp := hP p (mem_insert_self p P)
    have hP' : ∀ q ∈ P, q.Prime := fun q hq => hP q (mem_insert_of_mem hq)
    have hpQ : ¬ p ∣ ∏ q ∈ P, q := by
      intro h
      obtain ⟨q, hq, hpq⟩ := (hp.prime.dvd_finsetProd_iff _).1 h
      have := (Nat.prime_dvd_prime_iff_eq hp (hP' q hq)).1 hpq
      exact hpP (this ▸ hq)
    rw [prod_insert hpP, prod_insert hpP, ← ih hP']
    rw [sum_divisors_prime_mul hp hpQ]
    simp only [sum_divisors_prime_mul hp hpQ (fun d => Fmuk n k _ d)]
    rw [mul_sum]
    apply sum_congr rfl
    intro e₁ he₁
    rw [mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro e₂ he₂
    have h1 : 0 < e₁ := Nat.pos_of_mem_divisors he₁
    have h2 : 0 < e₂ := Nat.pos_of_mem_divisors he₂
    have hp1 : ¬ p ∣ e₁ := fun h => hpQ (h.trans (Nat.dvd_of_mem_divisors he₁))
    have hp2 : ¬ p ∣ e₂ := fun h => hpQ (h.trans (Nat.dvd_of_mem_divisors he₂))
    unfold Fmuk locfk
    rw [moebius_prime_mul hp hp1, moebius_prime_mul hp hp2,
      cck_prime_mul_left hp h1 hp2, cck_comm n k e₁ (p * e₂),
      cck_prime_mul_left hp h2 hp1, cck_comm n k e₂ e₁, cck_prime_mul_both hp hp1]
    ring

/-- The partial product `∏_{2 < p ≤ z} (1 - 2/p^k + [p^k ∣ n]/p^k)`. -/
noncomputable def Pzk (n k z : ℕ) : ℝ := ∏ p ∈ OP z, locfk n k p

/-- `𝔖_k(n) = ∏_{p > 2} (1 - 2/p^k + [p^k ∣ n]/p^k)`, the limit of the partial products. -/
noncomputable def Sk (n k : ℕ) : ℝ := Filter.limUnder Filter.atTop (fun z => Pzk n k z)

theorem locfk_bounds {n k z p : ℕ} (hk : 2 ≤ k) (hp : p ∈ OP z) :
    0 ≤ locfk n k p ∧ locfk n k p ≤ 1 := by
  simp only [OP, mem_filter, mem_range] at hp
  have h3 : 3 ≤ p := by have := hp.2.1.two_le; have := hp.2.2; omega
  have hpR : (3 : ℝ) ≤ p := by exact_mod_cast h3
  have hpk : (9 : ℝ) ≤ (p : ℝ) ^ k := by
    calc (9 : ℝ) = 3 ^ 2 := by norm_num
      _ ≤ (p : ℝ) ^ 2 := by gcongr
      _ ≤ (p : ℝ) ^ k := pow_le_pow_right₀ (by linarith) hk
  have hpos : (0 : ℝ) < (p : ℝ) ^ k := by positivity
  unfold locfk
  constructor
  · have : 2 / (p : ℝ) ^ k ≤ 2 / 9 := by gcongr
    have : 0 ≤ (if p ^ k ∣ n then (1 : ℝ) else 0) / (p : ℝ) ^ k := by split_ifs <;> positivity
    linarith
  · have : (if p ^ k ∣ n then (1 : ℝ) else 0) / (p : ℝ) ^ k ≤ 1 / (p : ℝ) ^ k := by
      split_ifs
      · exact le_refl _
      · exact div_le_div_of_nonneg_right (by norm_num) hpos.le
    have : 2 / (p : ℝ) ^ k = 2 * (1 / (p : ℝ) ^ k) := by ring
    have : 0 ≤ 1 / (p : ℝ) ^ k := by positivity
    linarith

theorem Pzk_nonneg {n k : ℕ} (hk : 2 ≤ k) (z : ℕ) : 0 ≤ Pzk n k z :=
  prod_nonneg (fun _ hp => (locfk_bounds hk hp).1)

theorem Pzk_le_one {n k : ℕ} (hk : 2 ≤ k) (z : ℕ) : Pzk n k z ≤ 1 :=
  prod_le_one₀ (fun _ hp => (locfk_bounds hk hp).1) (fun _ hp => (locfk_bounds hk hp).2)

theorem Pzk_antitone {n k : ℕ} (hk : 2 ≤ k) : Antitone (Pzk n k) := by
  intro z z' h
  unfold Pzk
  rw [← prod_sdiff (OP_mono h)]
  have h1 : ∏ p ∈ OP z' \ OP z, locfk n k p ≤ 1 :=
    prod_le_one₀ (fun p hp => (locfk_bounds hk (mem_sdiff.1 hp).1).1)
      (fun p hp => (locfk_bounds hk (mem_sdiff.1 hp).1).2)
  have h2 := Pzk_nonneg (n := n) hk z
  unfold Pzk at h2
  nlinarith

theorem Sk_tendsto {n k : ℕ} (hk : 2 ≤ k) :
    Filter.Tendsto (Pzk n k) Filter.atTop (nhds (Sk n k)) := by
  have h := tendsto_atTop_ciInf (Pzk_antitone (n := n) hk)
    ⟨0, by rintro _ ⟨z, rfl⟩; exact Pzk_nonneg hk z⟩
  unfold Sk
  rw [h.limUnder_eq]
  exact h

theorem Sk_nonneg {n k : ℕ} (hk : 2 ≤ k) : 0 ≤ Sk n k :=
  ge_of_tendsto (Sk_tendsto hk) (Filter.Eventually.of_forall (fun z => Pzk_nonneg hk z))

theorem Sk_le_one {n k : ℕ} (hk : 2 ≤ k) : Sk n k ≤ 1 :=
  le_of_tendsto (Sk_tendsto hk) (Filter.Eventually.of_forall (fun z => Pzk_le_one hk z))

theorem abs_Fmuk_le {n k d₁ d₂ : ℕ} (hk : 2 ≤ k) (h₁ : 1 ≤ d₁) (h₂ : 1 ≤ d₂) :
    |Fmuk n k d₁ d₂| ≤ 1 / (Nat.lcm (d₁ ^ 2) (d₂ ^ 2) : ℝ) := by
  refine le_trans ?_ (inv_lcm_pow_le hk h₁ h₂)
  unfold Fmuk cck
  have h1 : |(moebius d₁ : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
  have h2 : |(moebius d₂ : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
  rw [abs_mul, abs_mul]
  have h0 : 0 ≤ (1 : ℝ) / (Nat.lcm (d₁ ^ k) (d₂ ^ k) : ℝ) := by positivity
  split_ifs
  · rw [abs_of_nonneg h0]
    calc |(moebius d₁ : ℝ)| * |(moebius d₂ : ℝ)| * (1 / (Nat.lcm (d₁ ^ k) (d₂ ^ k) : ℝ))
        ≤ 1 * 1 * (1 / (Nat.lcm (d₁ ^ k) (d₂ ^ k) : ℝ)) := by gcongr
      _ = _ := by ring
  · simp only [abs_zero, mul_zero]; positivity

/-- **The constant, exponent `k`**: for every `D ≥ 1`,
`|𝔖_k(n) - ∑_{d₁, d₂ ≤ D odd} μ(d₁) μ(d₂) c_k(d₁, d₂)| ≤ 2 (12 + 4 log D)/(D + 1)`. -/
theorem const_approx_k {k : ℕ} (hk : 2 ≤ k) (n D : ℕ) (hD : 1 ≤ D) :
    |Sk n k - ∑ d₁ ∈ Dodd D, ∑ d₂ ∈ Dodd D, Fmuk n k d₁ d₂| ≤
      2 * ((12 + 4 * Real.log D) / (D + 1)) := by
  set C := ∑ d₁ ∈ Dodd D, ∑ d₂ ∈ Dodd D, Fmuk n k d₁ d₂
  set B := (12 + 4 * Real.log D) / (D + 1)
  have hB0 : 0 ≤ B := by
    have := Real.log_natCast_nonneg D
    positivity
  have key : ∀ z, D ≤ z → |Pzk n k z - C| ≤ 2 * B := by
    intro z hz
    set Q := ∏ p ∈ OP z, p with hQ
    have hprimes : ∀ p ∈ OP z, p.Prime := fun p hp => (mem_filter.1 hp).2.1
    have hQ0 : Q ≠ 0 := prod_ne_zero_iff.2 (fun p hp => (hprimes p hp).ne_zero)
    have hPz : Pzk n k z = ∑ d₁ ∈ Q.divisors, ∑ d₂ ∈ Q.divisors, Fmuk n k d₁ d₂ :=
      (euler_pairs_k n k (OP z) hprimes).symm
    set S := Q.divisors.filter (fun d => d ≤ D)
    have hQodd : ∀ d ∈ Q.divisors, d % 2 = 1 := by
      intro d hd
      by_contra h
      have h2 : 2 ∣ Q := (show 2 ∣ d by omega).trans (Nat.dvd_of_mem_divisors hd)
      obtain ⟨p, hp, h2p⟩ := (Nat.prime_two.prime.dvd_finsetProd_iff _).1 h2
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two (hprimes p hp)).1 h2p
      exact (mem_filter.1 hp).2.2 this.symm
    have hSsub : S ⊆ Dodd D := by
      intro d hd
      simp only [S, mem_filter] at hd
      simp only [Dodd, mem_filter, mem_range]
      exact ⟨by omega, hQodd d hd.1⟩
    have hzero : ∀ d ∈ Dodd D, d ∉ S → moebius d = 0 := by
      intro d hd hdS
      by_contra hμ
      have hsq : Squarefree d := moebius_ne_zero_iff_squarefree.1 hμ
      simp only [Dodd, mem_filter, mem_range] at hd
      apply hdS
      simp only [S, mem_filter, Nat.mem_divisors]
      refine ⟨⟨?_, hQ0⟩, by omega⟩
      rw [← Nat.prod_primeFactors_of_squarefree hsq]
      apply prod_dvd_prod_of_subset
      intro q hq
      have hq' := Nat.mem_primeFactors.1 hq
      simp only [OP, mem_filter, mem_range]
      refine ⟨?_, hq'.1, ?_⟩
      · have := Nat.le_of_dvd (by omega) hq'.2.1; omega
      · rintro rfl; have := hq'.2.1; omega
    have hC : C = ∑ d₁ ∈ S, ∑ d₂ ∈ S, Fmuk n k d₁ d₂ := by
      simp only [C]
      rw [← sum_subset hSsub (fun d₁ hd₁ hd₁S => by
        apply sum_eq_zero; intro d₂ _; simp [Fmuk, hzero d₁ hd₁ hd₁S])]
      apply sum_congr rfl
      intro d₁ _
      rw [← sum_subset hSsub (fun d₂ hd₂ hd₂S => by simp [Fmuk, hzero d₂ hd₂ hd₂S])]
    have hsplit : ∑ d₁ ∈ Q.divisors, ∑ d₂ ∈ Q.divisors, Fmuk n k d₁ d₂ - C =
        ∑ d₁ ∈ S, ∑ d₂ ∈ Q.divisors.filter (fun d => ¬ d ≤ D), Fmuk n k d₁ d₂ +
          ∑ d₁ ∈ Q.divisors.filter (fun d => ¬ d ≤ D), ∑ d₂ ∈ Q.divisors, Fmuk n k d₁ d₂ := by
      have h1 : ∑ d₁ ∈ Q.divisors, ∑ d₂ ∈ Q.divisors, Fmuk n k d₁ d₂ =
          ∑ d₁ ∈ S, ∑ d₂ ∈ Q.divisors, Fmuk n k d₁ d₂ +
            ∑ d₁ ∈ Q.divisors.filter (fun d => ¬ d ≤ D), ∑ d₂ ∈ Q.divisors, Fmuk n k d₁ d₂ :=
        (sum_filter_add_sum_filter_not Q.divisors (fun d => d ≤ D)
          (fun d₁ => ∑ d₂ ∈ Q.divisors, Fmuk n k d₁ d₂)).symm
      have h2 : ∑ d₁ ∈ S, ∑ d₂ ∈ Q.divisors, Fmuk n k d₁ d₂ =
          ∑ d₁ ∈ S, ∑ d₂ ∈ S, Fmuk n k d₁ d₂ +
            ∑ d₁ ∈ S, ∑ d₂ ∈ Q.divisors.filter (fun d => ¬ d ≤ D), Fmuk n k d₁ d₂ := by
        rw [← sum_add_distrib]
        exact sum_congr rfl (fun d₁ _ => (sum_filter_add_sum_filter_not Q.divisors
          (fun d => d ≤ D) (fun d₂ => Fmuk n k d₁ d₂)).symm)
      rw [h1, h2, hC]
      ring
    have hsubI : Q.divisors ⊆ Icc 1 Q := by
      intro d hd
      exact mem_Icc.2 ⟨Nat.pos_of_mem_divisors hd, Nat.divisor_le hd⟩
    have hpos : ∀ d ∈ Q.divisors, 1 ≤ d := fun d hd => Nat.pos_of_mem_divisors hd
    have hT1 : ∑ d₁ ∈ (Icc 1 Q).filter (fun d => D < d), ∑ d₂ ∈ Icc 1 Q,
        (1 : ℝ) / (Nat.lcm (d₁ ^ 2) (d₂ ^ 2) : ℝ) ≤ B := lcm_sum_tail Q D
    have hT2 : ∑ d₁ ∈ Icc 1 Q, ∑ d₂ ∈ (Icc 1 Q).filter (fun d => D < d),
        (1 : ℝ) / (Nat.lcm (d₁ ^ 2) (d₂ ^ 2) : ℝ) ≤ B := by
      rw [sum_comm]
      calc _ = ∑ d₁ ∈ (Icc 1 Q).filter (fun d => D < d), ∑ d₂ ∈ Icc 1 Q,
            (1 : ℝ) / (Nat.lcm (d₁ ^ 2) (d₂ ^ 2) : ℝ) :=
            sum_congr rfl (fun a _ => sum_congr rfl (fun b _ => by rw [Nat.lcm_comm]))
        _ ≤ B := hT1
    have hb1 : |∑ d₁ ∈ S, ∑ d₂ ∈ Q.divisors.filter (fun d => ¬ d ≤ D), Fmuk n k d₁ d₂| ≤ B := by
      calc _ ≤ ∑ d₁ ∈ S, |∑ d₂ ∈ Q.divisors.filter (fun d => ¬ d ≤ D), Fmuk n k d₁ d₂| :=
            abs_sum_le_sum_abs _ _
        _ ≤ ∑ d₁ ∈ S, ∑ d₂ ∈ Q.divisors.filter (fun d => ¬ d ≤ D), |Fmuk n k d₁ d₂| :=
            sum_le_sum (fun d₁ _ => abs_sum_le_sum_abs _ _)
        _ ≤ ∑ d₁ ∈ S, ∑ d₂ ∈ Q.divisors.filter (fun d => ¬ d ≤ D),
              (1 : ℝ) / (Nat.lcm (d₁ ^ 2) (d₂ ^ 2) : ℝ) :=
            sum_le_sum (fun d₁ hd₁ => sum_le_sum (fun d₂ hd₂ => abs_Fmuk_le hk
              (hpos d₁ (mem_filter.1 hd₁).1) (hpos d₂ (mem_filter.1 hd₂).1)))
        _ ≤ ∑ d₁ ∈ S, ∑ d₂ ∈ (Icc 1 Q).filter (fun d => D < d),
              (1 : ℝ) / (Nat.lcm (d₁ ^ 2) (d₂ ^ 2) : ℝ) := by
            apply sum_le_sum
            intro d₁ _
            apply sum_le_sum_of_subset_of_nonneg
            · intro d hd
              simp only [mem_filter] at hd ⊢
              exact ⟨hsubI hd.1, by omega⟩
            · intro _ _ _; positivity
        _ ≤ ∑ d₁ ∈ Icc 1 Q, ∑ d₂ ∈ (Icc 1 Q).filter (fun d => D < d),
              (1 : ℝ) / (Nat.lcm (d₁ ^ 2) (d₂ ^ 2) : ℝ) := by
            apply sum_le_sum_of_subset_of_nonneg
            · intro d hd; exact hsubI (mem_filter.1 hd).1
            · intro _ _ _; exact sum_nonneg (fun _ _ => by positivity)
        _ ≤ B := hT2
    have hb2 :
        |∑ d₁ ∈ Q.divisors.filter (fun d => ¬ d ≤ D), ∑ d₂ ∈ Q.divisors, Fmuk n k d₁ d₂| ≤ B := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      refine le_trans (sum_le_sum (fun d₁ _ => abs_sum_le_sum_abs _ _)) ?_
      refine le_trans (sum_le_sum (fun d₁ hd₁ => sum_le_sum (fun d₂ hd₂ => abs_Fmuk_le hk
        (hpos d₁ (mem_filter.1 hd₁).1) (hpos d₂ hd₂)))) ?_
      refine le_trans ?_ hT1
      refine le_trans (sum_le_sum (fun d₁ _ => sum_le_sum_of_subset_of_nonneg hsubI
        (fun _ _ _ => by positivity))) ?_
      apply sum_le_sum_of_subset_of_nonneg
      · intro d hd
        simp only [mem_filter] at hd ⊢
        exact ⟨hsubI hd.1, by omega⟩
      · intro _ _ _; exact sum_nonneg (fun _ _ => by positivity)
    rw [hPz, hsplit]
    calc _ ≤ |∑ d₁ ∈ S, ∑ d₂ ∈ Q.divisors.filter (fun d => ¬ d ≤ D), Fmuk n k d₁ d₂| +
          |∑ d₁ ∈ Q.divisors.filter (fun d => ¬ d ≤ D), ∑ d₂ ∈ Q.divisors, Fmuk n k d₁ d₂| :=
          abs_add_le _ _
      _ ≤ B + B := add_le_add hb1 hb2
      _ = 2 * B := by ring
  have ht : Filter.Tendsto (fun z => |Pzk n k z - C|) Filter.atTop (nhds |Sk n k - C|) :=
    ((Sk_tendsto hk).sub_const C).abs
  exact le_of_tendsto ht (Filter.eventually_atTop.2 ⟨D, key⟩)

/-! ### The tail, exponent `k` -/

/-- `τ_{k,S}(a) = #{d ∈ S : d^k ∣ a}`. -/
def tauSk (k : ℕ) (S : Finset ℕ) (a : ℕ) : ℕ := (S.filter (fun d => d ^ k ∣ a)).card

theorem nuk_eq_sum_filter (k D a : ℕ) :
    (nuk k D a : ℝ) = ∑ d ∈ (Dodd D).filter (fun d => d ^ k ∣ a), (moebius d : ℝ) := by
  unfold nuk Dodd; rw [filter_filter]; push_cast; rfl

theorem abs_nuk_le {k D n a : ℕ} (h : D ≤ n) : |(nuk k D a : ℝ)| ≤ tauSk k (Dodd n) a := by
  rw [nuk_eq_sum_filter]
  refine (abs_sum_moebius_le _).trans ?_
  unfold tauSk
  exact_mod_cast card_le_card (fun d hd => by
    simp only [mem_filter] at hd ⊢; exact ⟨Dodd_mono h hd.1, hd.2⟩)

theorem abs_nuk_sub_le {k D n a : ℕ} (h : D ≤ n) :
    |(nuk k n a : ℝ) - nuk k D a| ≤ tauSk k ((Dodd n).filter (fun d => D < d)) a := by
  rw [nuk_eq_sum_filter, nuk_eq_sum_filter,
    ← sum_filter_add_sum_filter_not ((Dodd n).filter (fun d => d ^ k ∣ a)) (fun d => d ≤ D)]
  have hlow : ((Dodd n).filter (fun d => d ^ k ∣ a)).filter (fun d => d ≤ D) =
      (Dodd D).filter (fun d => d ^ k ∣ a) := by
    ext d; simp only [Dodd, mem_filter, mem_range]; constructor
    · rintro ⟨⟨⟨_, h1⟩, h2⟩, h3⟩; exact ⟨⟨by omega, h1⟩, h2⟩
    · rintro ⟨⟨h0, h1⟩, h2⟩; exact ⟨⟨⟨by omega, h1⟩, h2⟩, by omega⟩
  rw [hlow, add_sub_cancel_left]
  refine (abs_sum_moebius_le _).trans ?_
  unfold tauSk
  exact_mod_cast le_of_eq (congrArg card (by
    ext d; simp only [mem_filter]; constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, by omega⟩, h2⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, h3⟩, by omega⟩))

theorem abs_nuk_n_le_one {k n a : ℕ} (hk : 1 ≤ k) (ha : 1 ≤ a) (han : a ≤ n)
    (h2 : ¬ 2 ^ k ∣ a) : |(nuk k n a : ℝ)| ≤ 1 := by
  rw [nuk_mono hk ha han le_rfl, nuk_eq_powFree hk ha h2]
  split_ifs <;> simp

/-- `∑_{1 ≤ a ≤ n} τ_{k,S}(a)² ≤ n ∑_{d₁, d₂ ∈ S} 1/lcm(d₁², d₂²)` for `k ≥ 2`. -/
theorem sum_tauSk_sq_le {k : ℕ} (hk : 2 ≤ k) (S : Finset ℕ) (hS : ∀ d ∈ S, 1 ≤ d) (n : ℕ) :
    ∑ a ∈ Icc 1 n, ((tauSk k S a : ℕ) : ℝ) ^ 2 ≤
      n * ∑ d₁ ∈ S, ∑ d₂ ∈ S, (1 : ℝ) / (Nat.lcm (d₁ ^ 2) (d₂ ^ 2) : ℝ) := by
  have hτ : ∀ a, ((tauSk k S a : ℕ) : ℝ) ^ 2 = ∑ d₁ ∈ S, ∑ d₂ ∈ S,
      (if d₁ ^ k ∣ a then (1 : ℝ) else 0) * (if d₂ ^ k ∣ a then (1 : ℝ) else 0) := by
    intro a
    have : ((tauSk k S a : ℕ) : ℝ) = ∑ d ∈ S, (if d ^ k ∣ a then (1 : ℝ) else 0) := by
      unfold tauSk; rw [card_eq_sum_ones, sum_filter]; push_cast; rfl
    rw [this, sq, sum_mul_sum]
  simp only [hτ]
  rw [sum_comm, mul_sum]
  apply sum_le_sum
  intro d₁ hd₁
  rw [sum_comm, mul_sum]
  apply sum_le_sum
  intro d₂ hd₂
  have hcount : ∑ a ∈ Icc 1 n, (if d₁ ^ k ∣ a then (1 : ℝ) else 0) *
      (if d₂ ^ k ∣ a then (1 : ℝ) else 0) =
      (((Icc 1 n).filter (fun a => Nat.lcm (d₁ ^ k) (d₂ ^ k) ∣ a)).card : ℝ) := by
    rw [card_eq_sum_ones, sum_filter]
    push_cast
    apply sum_congr rfl
    intro a _
    by_cases h1 : d₁ ^ k ∣ a <;> by_cases h2 : d₂ ^ k ∣ a <;> simp [h1, h2, Nat.lcm_dvd_iff]
  rw [hcount]
  have hIcc : Icc 1 n = Ioc 0 n := by ext x; simp only [mem_Icc, mem_Ioc]; omega
  rw [hIcc, Nat.Ioc_filter_dvd_card_eq_div]
  refine le_trans Nat.cast_div_le ?_
  rw [← mul_one_div]
  exact mul_le_mul_of_nonneg_left (inv_lcm_pow_le hk (hS d₁ hd₁) (hS d₂ hd₂)) (by positivity)

/-- The sum over the pairs counted by `N_{2^k}(n)` is at most the sum over `0 < a < n`. -/
theorem sum_Akset_le (k n : ℕ) (g : ℕ → ℕ → ℝ) (hg : ∀ a b, 0 ≤ g a b) :
    ∑ p ∈ Akset k n, g p.1 p.2 ≤ ∑ a ∈ Ioo 0 n, g a (n - a) := by
  have h1 : ∑ p ∈ Akset k n, g p.1 p.2 ≤
      ∑ p ∈ (antidiagonal n).filter (fun p => 0 < p.1 ∧ 0 < p.2), g p.1 p.2 := by
    apply sum_le_sum_of_subset_of_nonneg
    · intro p hp
      have := mem_Akset hp
      simp only [mem_filter, Finset.HasAntidiagonal.mem_antidiagonal]
      exact ⟨this.1, this.2.1, this.2.2.1⟩
    · intro _ _ _; exact hg _ _
  refine h1.trans (le_of_eq ?_)
  rw [sum_filter, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b =>
    if 0 < a ∧ 0 < b then g a b else 0)]
  rw [← sum_filter]
  apply sum_congr
  · ext a; simp only [mem_filter, mem_range, mem_Ioo]; omega
  · intro _ _; rfl

/-- **Tail, exponent `k ≥ 2`**: for `1 ≤ D ≤ n`,
`|∑ (ν(a) ν(b) - ν₀(a) ν₀(b))| ≤ (1 + √8) n √((12 + 4 log D)/(D + 1))`. -/
theorem tail_bound_k {k n D : ℕ} (hk : 2 ≤ k) (hDn : D ≤ n) :
    |∑ p ∈ Akset k n, ((nuk k n p.1 : ℝ) * nuk k n p.2 - (nuk k D p.1 : ℝ) * nuk k D p.2)| ≤
      (1 + Real.sqrt 8) * n * Real.sqrt ((12 + 4 * Real.log D) / (D + 1)) := by
  set τ2 : ℕ → ℝ := fun a => (tauSk k (Dodd n) a : ℝ)
  set τG : ℕ → ℝ := fun a => (tauSk k ((Dodd n).filter (fun d => D < d)) a : ℝ)
  set tB := (12 + 4 * Real.log D) / (D + 1)
  have htB : 0 ≤ tB := by have := Real.log_natCast_nonneg D; positivity
  have hτ2 : ∀ a, 0 ≤ τ2 a := fun a => by positivity
  have hτG : ∀ a, 0 ≤ τG a := fun a => by positivity
  have hpt : ∀ p ∈ Akset k n, |(nuk k n p.1 : ℝ) * nuk k n p.2 - (nuk k D p.1 : ℝ) * nuk k D p.2| ≤
      τG p.2 + τG p.1 * τ2 p.2 := by
    intro p hp
    obtain ⟨hab, h1, h2, h3, h4, -⟩ := mem_Akset hp
    have e : (nuk k n p.1 : ℝ) * nuk k n p.2 - (nuk k D p.1 : ℝ) * nuk k D p.2 =
        (nuk k n p.1 : ℝ) * ((nuk k n p.2 : ℝ) - nuk k D p.2) +
          ((nuk k n p.1 : ℝ) - nuk k D p.1) * nuk k D p.2 := by ring
    rw [e]
    have a1 := abs_nuk_n_le_one (n := n) (by omega) h1 (by omega) h3
    have a2 := abs_nuk_sub_le (k := k) (a := p.2) hDn
    have a3 := abs_nuk_sub_le (k := k) (a := p.1) hDn
    have a4 := abs_nuk_le (k := k) (a := p.2) hDn
    calc _ ≤ |(nuk k n p.1 : ℝ) * ((nuk k n p.2 : ℝ) - nuk k D p.2)| +
          |((nuk k n p.1 : ℝ) - nuk k D p.1) * nuk k D p.2| := abs_add_le _ _
      _ = |(nuk k n p.1 : ℝ)| * |(nuk k n p.2 : ℝ) - nuk k D p.2| +
          |(nuk k n p.1 : ℝ) - nuk k D p.1| * |(nuk k D p.2 : ℝ)| := by rw [abs_mul, abs_mul]
      _ ≤ 1 * τG p.2 + τG p.1 * τ2 p.2 := by
          apply add_le_add
          · exact mul_le_mul a1 a2 (abs_nonneg _) (by norm_num)
          · exact mul_le_mul a3 a4 (abs_nonneg _) (hτG p.1)
      _ = τG p.2 + τG p.1 * τ2 p.2 := by ring
  have hDodd1 : ∀ d ∈ Dodd n, 1 ≤ d := fun d hd => (mem_Icc.1 (Dodd_sub_Icc n hd)).1
  have sq2 : ∑ a ∈ Icc 1 n, τ2 a ^ 2 ≤ n * 8 := by
    refine (sum_tauSk_sq_le hk _ hDodd1 n).trans ?_
    gcongr
    refine le_trans (sum_le_sum_of_subset_of_nonneg (Dodd_sub_Icc n)
      (fun _ _ _ => sum_nonneg (fun _ _ => by positivity))) ?_
    refine le_trans (sum_le_sum (fun d₁ _ => sum_le_sum_of_subset_of_nonneg (Dodd_sub_Icc n)
      (fun _ _ _ => by positivity))) ?_
    exact lcm_sum_full n
  have sqG : ∑ a ∈ Icc 1 n, τG a ^ 2 ≤ n * tB := by
    refine (sum_tauSk_sq_le hk _ (fun d hd => hDodd1 d (mem_filter.1 hd).1) n).trans ?_
    gcongr
    refine le_trans (sum_le_sum (fun d₁ _ => sum_le_sum_of_subset_of_nonneg
      ((filter_subset _ _).trans (Dodd_sub_Icc n)) (fun _ _ _ => by positivity))) ?_
    refine le_trans (sum_le_sum_of_subset_of_nonneg (?_ : (Dodd n).filter (fun d => D < d) ⊆
      (Icc 1 n).filter (fun d => D < d)) (fun _ _ _ => sum_nonneg (fun _ _ => by positivity))) ?_
    · intro d hd; simp only [mem_filter] at hd ⊢; exact ⟨Dodd_sub_Icc n hd.1, hd.2⟩
    exact lcm_sum_tail n D
  have hnR : (0 : ℝ) ≤ n := by positivity
  have cs1 : ∑ a ∈ Ioo 0 n, τG a ≤ Real.sqrt (n * tB) * Real.sqrt n := by
    have h := Real.sum_mul_le_sqrt_mul_sqrt (Ioo 0 n) τG (fun _ => (1 : ℝ))
    simp only [mul_one, one_pow, sum_const, Nat.card_Ioo, nsmul_eq_mul, mul_one] at h
    refine h.trans ?_
    gcongr
    · exact (sum_Ioo_le_Icc n _ (fun a => sq_nonneg _)).trans sqG
    · have : n - 0 - 1 ≤ n := by omega
      exact_mod_cast this
  have cs2 : ∑ a ∈ Ioo 0 n, τG a * τ2 (n - a) ≤ Real.sqrt (n * tB) * Real.sqrt (n * 8) := by
    refine (Real.sum_mul_le_sqrt_mul_sqrt (Ioo 0 n) τG (fun a => τ2 (n - a))).trans ?_
    gcongr
    · exact (sum_Ioo_le_Icc n _ (fun a => sq_nonneg _)).trans sqG
    · rw [sum_Ioo_reflect n (fun a => τ2 a ^ 2)]
      exact (sum_Ioo_le_Icc n _ (fun a => sq_nonneg _)).trans sq2
  calc _ ≤ ∑ p ∈ Akset k n, |(nuk k n p.1 : ℝ) * nuk k n p.2 - (nuk k D p.1 : ℝ) * nuk k D p.2| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ Akset k n, (τG p.2 + τG p.1 * τ2 p.2) := sum_le_sum hpt
    _ ≤ ∑ a ∈ Ioo 0 n, (τG (n - a) + τG a * τ2 (n - a)) :=
        sum_Akset_le k n (fun a b => τG b + τG a * τ2 b)
          (fun a b => add_nonneg (hτG b) (mul_nonneg (hτG a) (hτ2 b)))
    _ = ∑ a ∈ Ioo 0 n, τG a + ∑ a ∈ Ioo 0 n, τG a * τ2 (n - a) := by
        rw [sum_add_distrib, sum_Ioo_reflect n τG]
    _ ≤ Real.sqrt (n * tB) * Real.sqrt n + Real.sqrt (n * tB) * Real.sqrt (n * 8) :=
        add_le_add cs1 cs2
    _ = (1 + Real.sqrt 8) * n * Real.sqrt tB := by
        rw [Real.sqrt_mul hnR, Real.sqrt_mul hnR]
        have hs := Real.mul_self_sqrt hnR
        calc Real.sqrt n * Real.sqrt tB * Real.sqrt n +
              Real.sqrt n * Real.sqrt tB * (Real.sqrt n * Real.sqrt 8)
            = (Real.sqrt n * Real.sqrt n) * Real.sqrt tB * (1 + Real.sqrt 8) := by ring
          _ = (1 + Real.sqrt 8) * n * Real.sqrt tB := by rw [hs]; ring

theorem tail_zero_k {k n D : ℕ} (hk : 1 ≤ k) (h : n ≤ D) :
    ∑ p ∈ Akset k n, ((nuk k n p.1 : ℝ) * nuk k n p.2 - (nuk k D p.1 : ℝ) * nuk k D p.2) = 0 := by
  apply sum_eq_zero
  intro p hp
  obtain ⟨hab, h1, h2, -⟩ := mem_Akset hp
  rw [nuk_mono hk h1 (by omega : p.1 ≤ n) (by omega : p.1 ≤ D),
    nuk_mono hk h2 (by omega : p.2 ≤ n) (by omega : p.2 ≤ D)]
  ring

/-! ### Assembly for fixed `n` and `D` -/

theorem lcm_pow_le {k d₁ d₂ D : ℕ} (h₁ : 1 ≤ d₁) (h₂ : 1 ≤ d₂) (hD₁ : d₁ ≤ D) (hD₂ : d₂ ≤ D) :
    Nat.lcm (d₁ ^ k) (d₂ ^ k) ≤ D ^ (2 * k) := by
  calc Nat.lcm (d₁ ^ k) (d₂ ^ k) ≤ d₁ ^ k * d₂ ^ k :=
        Nat.lcm_le_mul (pow_pos (by omega) k) (pow_pos (by omega) k)
    _ ≤ D ^ k * D ^ k := by gcongr
    _ = D ^ (2 * k) := by ring

theorem lcm_pow_ge_three {k d₁ d₂ : ℕ} (hk : 1 ≤ k) (h₁ : d₁ % 2 = 1) (h₂ : d₂ % 2 = 1)
    (h : ¬ (d₁ = 1 ∧ d₂ = 1)) : 3 ≤ Nat.lcm (d₁ ^ k) (d₂ ^ k) := by
  have hpos : 0 < Nat.lcm (d₁ ^ k) (d₂ ^ k) :=
    Nat.lcm_pos (pow_pos (by omega) k) (pow_pos (by omega) k)
  rcases (by omega : d₁ ≠ 1 ∨ d₂ ≠ 1) with h' | h'
  · have : 3 ≤ d₁ := by omega
    have := Nat.le_of_dvd hpos (Nat.dvd_lcm_left (d₁ ^ k) (d₂ ^ k))
    have := Nat.le_self_pow (by omega : k ≠ 0) d₁
    omega
  · have : 3 ≤ d₂ := by omega
    have := Nat.le_of_dvd hpos (Nat.dvd_lcm_right (d₁ ^ k) (d₂ ^ k))
    have := Nat.le_self_pow (by omega : k ≠ 0) d₂
    omega

/-- **(ii) for fixed `n` and `D`, exponent `k ≥ 2`**: the three errors. -/
theorem main_bound_k {k n D : ℕ} (hk : 2 ≤ k) (hn : 2 ^ (k + 1) ≤ n) (hD : 1 ≤ D) :
    |(Tk k n : ℝ) - Sk n k * Nk k n| ≤
      (1 + Real.sqrt 8) * n * Real.sqrt ((12 + 4 * Real.log D) / (D + 1)) +
        ((D : ℝ) + 1) ^ 2 * (2 ^ k * n * (1 - θ₀) ^ ((n.size - (k + 1)) / Wq (D ^ (2 * k)))) +
          2 * ((12 + 4 * Real.log D) / (D + 1)) * Nk k n := by
  set tB := (12 + 4 * Real.log D) / (D + 1)
  set E := 2 ^ k * (n : ℝ) * (1 - θ₀) ^ ((n.size - (k + 1)) / Wq (D ^ (2 * k)))
  have hT : (Tk k n : ℝ) = ∑ p ∈ Akset k n, (nuk k n p.1 : ℝ) * nuk k n p.2 := by
    exact_mod_cast Tk_eq_sum_nu (by omega) n
  have hexp : ∑ p ∈ Akset k n, (nuk k D p.1 : ℝ) * nuk k D p.2 =
      ∑ d₁ ∈ Dodd D, ∑ d₂ ∈ Dodd D,
        (moebius d₁ : ℝ) * moebius d₂ * (NkG (Gk k d₁ d₂) k n : ℝ) := by
    exact_mod_cast sum_nuk_expand k D n
  have htail : |∑ p ∈ Akset k n, ((nuk k n p.1 : ℝ) * nuk k n p.2 -
      (nuk k D p.1 : ℝ) * nuk k D p.2)| ≤ (1 + Real.sqrt 8) * n * Real.sqrt tB := by
    by_cases hDn : D ≤ n
    · exact tail_bound_k hk hDn
    · rw [tail_zero_k (by omega) (by omega), abs_zero]; positivity
  have hρ0 := one_sub_θ₀_nonneg
  have hρ1 := one_sub_θ₀_le_one
  have hE0 : 0 ≤ E := by positivity
  have hpair : ∀ d₁ ∈ Dodd D, ∀ d₂ ∈ Dodd D,
      |(moebius d₁ : ℝ) * moebius d₂ * (NkG (Gk k d₁ d₂) k n : ℝ) - Fmuk n k d₁ d₂ * Nk k n| ≤
        E := by
    intro d₁ hd₁ d₂ hd₂
    simp only [Dodd, mem_filter, mem_range] at hd₁ hd₂
    have e : (moebius d₁ : ℝ) * moebius d₂ * (NkG (Gk k d₁ d₂) k n : ℝ) -
        Fmuk n k d₁ d₂ * Nk k n =
        (moebius d₁ : ℝ) * moebius d₂ * ((NkG (Gk k d₁ d₂) k n : ℝ) - cck n k d₁ d₂ * Nk k n) := by
      unfold Fmuk; ring
    rw [e, abs_mul]
    have hμ : |(moebius d₁ : ℝ) * moebius d₂| ≤ 1 := by
      rw [abs_mul]
      have h1 : |(moebius d₁ : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
      have h2 : |(moebius d₂ : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
      nlinarith [abs_nonneg (moebius d₁ : ℝ), abs_nonneg (moebius d₂ : ℝ)]
    by_cases h11 : d₁ = 1 ∧ d₂ = 1
    · obtain ⟨rfl, rfl⟩ := h11
      rw [NkG_one_one, cck_one_one, one_mul, sub_self, abs_zero, mul_zero]; exact hE0
    · have hQ3 := lcm_pow_ge_three (k := k) (by omega) hd₁.2 hd₂.2 h11
      have hpe := pair_estimate_k hn hd₁.2 hd₂.2 hQ3
      have hW : Wq (Nat.lcm (d₁ ^ k) (d₂ ^ k)) ≤ Wq (D ^ (2 * k)) :=
        Wq_mono (by omega) (lcm_pow_le (by omega) (by omega) (by omega) (by omega))
      have hW0 : 0 < Wq (Nat.lcm (d₁ ^ k) (d₂ ^ k)) := by unfold Wq; omega
      have hexp' : (n.size - (k + 1)) / Wq (D ^ (2 * k)) ≤
          (n.size - (k + 1)) / Wq (Nat.lcm (d₁ ^ k) (d₂ ^ k)) :=
        Nat.div_le_div_left hW hW0
      have hpow := pow_le_pow_of_le_one hρ0 hρ1 hexp'
      calc |(moebius d₁ : ℝ) * moebius d₂| * |(NkG (Gk k d₁ d₂) k n : ℝ) - cck n k d₁ d₂ * Nk k n|
          ≤ 1 * (2 ^ k * n * (1 - θ₀) ^ ((n.size - (k + 1)) /
              Wq (Nat.lcm (d₁ ^ k) (d₂ ^ k)))) :=
            mul_le_mul hμ hpe (abs_nonneg _) (by norm_num)
        _ ≤ E := by rw [one_mul]; simp only [E]; gcongr
  have hmain : |∑ d₁ ∈ Dodd D, ∑ d₂ ∈ Dodd D, (moebius d₁ : ℝ) * moebius d₂ *
      (NkG (Gk k d₁ d₂) k n : ℝ) - (∑ d₁ ∈ Dodd D, ∑ d₂ ∈ Dodd D, Fmuk n k d₁ d₂) * Nk k n| ≤
      ((D : ℝ) + 1) ^ 2 * E := by
    rw [sum_mul]
    simp only [sum_mul]
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    simp only [← sum_sub_distrib]
    refine le_trans (sum_le_sum (fun d₁ _ => abs_sum_le_sum_abs _ _)) ?_
    refine le_trans (sum_le_sum (fun d₁ hd₁ => sum_le_sum (fun d₂ hd₂ => hpair d₁ hd₁ d₂ hd₂))) ?_
    rw [sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, ← mul_assoc]
    have hc : ((Dodd D).card : ℝ) ≤ D + 1 := by exact_mod_cast card_Dodd_le D
    have hc0 : (0 : ℝ) ≤ (Dodd D).card := by positivity
    calc ((Dodd D).card : ℝ) * (Dodd D).card * E ≤ ((D : ℝ) + 1) * (D + 1) * E := by gcongr
      _ = ((D : ℝ) + 1) ^ 2 * E := by ring
  have hconst := const_approx_k hk n D hD
  have hN : (0 : ℝ) ≤ Nk k n := by positivity
  have hdecomp : (Tk k n : ℝ) - Sk n k * Nk k n =
      ∑ p ∈ Akset k n, ((nuk k n p.1 : ℝ) * nuk k n p.2 - (nuk k D p.1 : ℝ) * nuk k D p.2) +
      (∑ d₁ ∈ Dodd D, ∑ d₂ ∈ Dodd D, (moebius d₁ : ℝ) * moebius d₂ *
        (NkG (Gk k d₁ d₂) k n : ℝ) - (∑ d₁ ∈ Dodd D, ∑ d₂ ∈ Dodd D, Fmuk n k d₁ d₂) * Nk k n) +
      ((∑ d₁ ∈ Dodd D, ∑ d₂ ∈ Dodd D, Fmuk n k d₁ d₂) - Sk n k) * Nk k n := by
    rw [hT, sum_sub_distrib, hexp]; ring
  rw [hdecomp]
  have h3 : |((∑ d₁ ∈ Dodd D, ∑ d₂ ∈ Dodd D, Fmuk n k d₁ d₂) - Sk n k) * Nk k n| ≤
      2 * tB * Nk k n := by
    rw [abs_mul, abs_of_nonneg hN, abs_sub_comm]
    exact mul_le_mul_of_nonneg_right hconst hN
  calc _ ≤ |∑ p ∈ Akset k n, ((nuk k n p.1 : ℝ) * nuk k n p.2 - (nuk k D p.1 : ℝ) * nuk k D p.2)| +
        |∑ d₁ ∈ Dodd D, ∑ d₂ ∈ Dodd D, (moebius d₁ : ℝ) * moebius d₂ *
          (NkG (Gk k d₁ d₂) k n : ℝ) - (∑ d₁ ∈ Dodd D, ∑ d₂ ∈ Dodd D, Fmuk n k d₁ d₂) * Nk k n| +
        |((∑ d₁ ∈ Dodd D, ∑ d₂ ∈ Dodd D, Fmuk n k d₁ d₂) - Sk n k) * Nk k n| :=
        abs_add_three _ _ _
    _ ≤ _ := add_le_add (add_le_add htail hmain) h3

/-! ### The asymptotics -/

/-- `W_q` for `q = L^A` is at most `(5A + 3) √L`. -/
theorem Wq_pow_le {L : ℕ} (A : ℕ) (hL : 1 ≤ L) : (Wq (L ^ A) : ℝ) ≤ (5 * A + 3) * Real.sqrt L := by
  have hLR : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hs1 : 1 ≤ Real.sqrt L := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hLR
  have hlog : Real.log L ≤ 2 * Real.sqrt L := by
    have h1 := Real.log_le_sub_one_of_pos (show 0 < Real.sqrt L by linarith)
    rw [Real.log_sqrt (by linarith)] at h1
    linarith
  have hlog2 := Real.log_two_gt_d9
  have hlb : Real.logb 2 L ≤ 3 * Real.sqrt L := by
    unfold Real.logb
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hlb0 : 0 ≤ Real.logb 2 L := Real.logb_nonneg (by norm_num) hLR
  unfold Wq
  have e : Real.logb 2 ((L ^ A : ℕ) : ℝ) = A * Real.logb 2 L := by
    push_cast; rw [Real.logb_pow]
  rw [e]
  have hA : (0 : ℝ) ≤ A := by positivity
  have hc := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 1.5 * (A * Real.logb 2 L) by positivity)
  push_cast
  have : (A : ℝ) * Real.logb 2 L ≤ A * (3 * Real.sqrt L) := by gcongr
  nlinarith

/-- **The residue-class error is eventually small**: for fixed `A`, `B`, `C`, for all large `L`,
`(L^6 + 1)² · C (1 - θ₀)^⌊(L - B)/W⌋ ≤ 1/L²` with `W = W_{L^A}`. -/
theorem resid_small_k (A B : ℕ) {C : ℝ} (hC : 0 ≤ C) : ∃ L0 : ℕ, ∀ L : ℕ, L0 ≤ L →
    ((L : ℝ) ^ 6 + 1) ^ 2 * (C * (1 - θ₀) ^ ((L - B) / Wq (L ^ A))) ≤ 1 / (L : ℝ) ^ 2 := by
  set ρ := 1 - θ₀
  have hρ0 : 0 < ρ := one_sub_θ₀_pos
  have hρ1 : ρ < 1 := one_sub_θ₀_lt_one
  set lam := -Real.log ρ with hlam
  have hlam0 : 0 < lam := by rw [hlam, neg_pos]; exact Real.log_neg hρ0 hρ1
  set c₁ : ℝ := 5 * A + 3 with hc₁
  have hc₁1 : 1 ≤ c₁ := by rw [hc₁]; have : (0 : ℝ) ≤ A := by positivity
                           linarith
  set c := lam / c₁ with hc
  have hc0 : 0 < c := by positivity
  set K := 4 * C * Real.exp ((B + 2) * lam) * (Nat.factorial 30 : ℝ) / c ^ 30
  refine ⟨max (B + 4) (⌈K⌉₊ + 1), fun L hL => ?_⟩
  have hLB : B + 4 ≤ L := le_of_max_le_left hL
  have hLK : K ≤ L := by
    have := le_of_max_le_right hL
    have h2 := Nat.le_ceil K
    have : (⌈K⌉₊ : ℝ) + 1 ≤ L := by exact_mod_cast this
    linarith
  have hLR : (4 : ℝ) ≤ L := by exact_mod_cast (show 4 ≤ L by omega)
  have hLpos : (0 : ℝ) < L := by linarith
  set W := Wq (L ^ A)
  have hW0 : 0 < W := by unfold W Wq; omega
  have hWle : (W : ℝ) ≤ c₁ * Real.sqrt L := Wq_pow_le A (by omega)
  set k := (L - B) / W
  have hs1 : 1 ≤ Real.sqrt L := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by linarith)
  have hsq : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hLpos.le
  have hS0 : 0 < c₁ * Real.sqrt L := by positivity
  -- `k ≥ √L/c₁ - (B + 2)`
  have hk : Real.sqrt L / c₁ - (B + 2) ≤ k := by
    have h1 := Nat.lt_mul_div_succ (L - B) hW0
    have h2 : ((L : ℝ) - B) < W * (k + 1) := by
      have : ((L - B : ℕ) : ℝ) < ((W * (k + 1) : ℕ) : ℝ) := by exact_mod_cast h1
      push_cast [show B ≤ L by omega] at this
      exact this
    have hk0 : (0 : ℝ) ≤ k := by positivity
    have h3 : ((L : ℝ) - B) < c₁ * Real.sqrt L * (k + 1) := by
      have : (0 : ℝ) ≤ k + 1 := by positivity
      nlinarith
    have hBR : (0 : ℝ) ≤ B := by positivity
    have h4 : (L : ℝ) - (B + 2) * (c₁ * Real.sqrt L) ≤ c₁ * Real.sqrt L * k := by
      have : (B : ℝ) ≤ B * (c₁ * Real.sqrt L) := by
        have : 1 ≤ c₁ * Real.sqrt L := by nlinarith
        nlinarith
      nlinarith
    have e : (Real.sqrt L / c₁ - (B + 2)) * (c₁ * Real.sqrt L) =
        (L : ℝ) - (B + 2) * (c₁ * Real.sqrt L) := by
      field_simp; linear_combination hsq
    have h5 : (Real.sqrt L / c₁ - (B + 2)) * (c₁ * Real.sqrt L) ≤ k * (c₁ * Real.sqrt L) := by
      rw [e]; linarith
    exact le_of_mul_le_mul_right h5 hS0
  -- `ρ^k ≤ e^{(B+2)λ} e^{-c√L}`
  have hρk : ρ ^ k ≤ Real.exp ((B + 2) * lam) * Real.exp (-(c * Real.sqrt L)) := by
    rw [← Real.exp_add]
    have : ρ ^ k = Real.exp (k * Real.log ρ) := by
      rw [← Real.exp_log (pow_pos hρ0 k), Real.log_pow]
    rw [this, Real.exp_le_exp]
    have : Real.log ρ = -lam := by rw [hlam]; ring
    rw [this]
    have e2 : c * Real.sqrt L = lam * (Real.sqrt L / c₁) := by rw [hc]; field_simp
    rw [e2]
    nlinarith
  have hexp : Real.exp (-(c * Real.sqrt L)) ≤ (Nat.factorial 30 : ℝ) / (c * Real.sqrt L) ^ 30 := by
    have h := Real.pow_div_factorial_le_exp (c * Real.sqrt L) (by positivity) 30
    have hpos : 0 < (c * Real.sqrt L) ^ 30 := by positivity
    have hf : (0 : ℝ) < Nat.factorial 30 := by exact_mod_cast Nat.factorial_pos 30
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    rw [div_le_iff₀ hf] at h
    rw [div_mul_eq_mul_div, le_div_iff₀ hpos, one_mul]
    linarith
  have hpow30 : (c * Real.sqrt L) ^ 30 = c ^ 30 * (L : ℝ) ^ 15 := by
    rw [mul_pow, show (30 : ℕ) = 2 * 15 by norm_num, pow_mul (Real.sqrt L),
      Real.sq_sqrt hLpos.le]
  rw [hpow30] at hexp
  have hbig : ((L : ℝ) ^ 6 + 1) ^ 2 ≤ 4 * (L : ℝ) ^ 12 := by
    have : (1 : ℝ) ≤ (L : ℝ) ^ 6 := one_le_pow₀ (by linarith)
    nlinarith
  have hρk' : ρ ^ k ≤ Real.exp ((B + 2) * lam) *
      ((Nat.factorial 30 : ℝ) / (c ^ 30 * (L : ℝ) ^ 15)) :=
    hρk.trans (by gcongr)
  have hKL : 4 * C * Real.exp ((B + 2) * lam) * (Nat.factorial 30 : ℝ) / c ^ 30 ≤ L := hLK
  calc ((L : ℝ) ^ 6 + 1) ^ 2 * (C * ρ ^ k)
      ≤ 4 * (L : ℝ) ^ 12 * (C * (Real.exp ((B + 2) * lam) *
          ((Nat.factorial 30 : ℝ) / (c ^ 30 * (L : ℝ) ^ 15)))) := by gcongr
    _ = (4 * C * Real.exp ((B + 2) * lam) * (Nat.factorial 30 : ℝ) / c ^ 30) / (L : ℝ) ^ 3 := by
        field_simp
    _ ≤ L / (L : ℝ) ^ 3 := by gcongr
    _ = 1 / (L : ℝ) ^ 2 := by field_simp

theorem Nk_le (k n : ℕ) : Nk k n ≤ n + 1 := by
  rw [Nk_eq_card]
  calc (Akset k n).card ≤ (antidiagonal n).card := card_le_card (filter_subset _ _)
    _ = n + 1 := Finset.Nat.card_antidiagonal n

theorem abs_Tk_sub_le {k : ℕ} (hk : 2 ≤ k) (n : ℕ) : |(Tk k n : ℝ) - Sk n k * Nk k n| ≤ Nk k n := by
  have h1 : (Tk k n : ℝ) ≤ Nk k n := by exact_mod_cast Tk_le_Nk k n
  have h2 := Sk_nonneg (n := n) hk
  have h3 := Sk_le_one (n := n) hk
  have hN : (0 : ℝ) ≤ Nk k n := by positivity
  have hT : (0 : ℝ) ≤ Tk k n := by positivity
  rw [abs_le]
  constructor <;> nlinarith

/-- **(ii) for `k`-free summands, `k ≥ 2`** (Theorem 6 (ii) for `k = 3`):
`T_k(n) = 𝔖_k(n) N_{2^k}(n) + O_k(n/L²)`, `L = L(n)`. -/
theorem powfree_ii {k : ℕ} (hk : 2 ≤ k) : ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
    |(Tk k n : ℝ) - Sk n k * Nk k n| ≤ C * n / (n.size : ℝ) ^ 2 := by
  obtain ⟨L0, hL0⟩ := resid_small_k (6 * (2 * k)) (k + 1) (C := 2 ^ k) (by positivity)
  set L1 := max (max L0 30) (k + 2)
  refine ⟨9 + 2 * (L1 : ℝ) ^ 2, fun n hn => ?_⟩
  set L := n.size with hLdef
  have hL1 : 1 ≤ L := Nat.size_pos.2 (by omega)
  have hLR : (1 : ℝ) ≤ L := by exact_mod_cast hL1
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hL2 : (0 : ℝ) < (L : ℝ) ^ 2 := by positivity
  have hN : (Nk k n : ℝ) ≤ n + 1 := by exact_mod_cast Nk_le k n
  by_cases hsmall : L < L1
  · have hLL : (L : ℝ) ^ 2 ≤ (L1 : ℝ) ^ 2 := by
      have : (L : ℝ) ≤ L1 := by exact_mod_cast hsmall.le
      gcongr
    refine (abs_Tk_sub_le hk n).trans ?_
    rw [le_div_iff₀ hL2]
    nlinarith
  · push Not at hsmall
    have hL30 : 30 ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hsmall
    have hLL0 : L0 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hsmall
    have hLk : k + 2 ≤ L := le_trans (le_max_right _ _) hsmall
    have hnk : 2 ^ (k + 1) ≤ n := by
      have : 2 ^ (L - 1) ≤ n := Nat.lt_size.1 (by omega)
      have : 2 ^ (k + 1) ≤ 2 ^ (L - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hD : 1 ≤ L ^ 6 := Nat.one_le_pow _ _ (by omega)
    have hmb := main_bound_k hk hnk hD
    have hL30R : (30 : ℝ) ≤ L := by exact_mod_cast hL30
    set tB := (12 + 4 * Real.log ((L ^ 6 : ℕ) : ℝ)) / (((L ^ 6 : ℕ) : ℝ) + 1)
    have hlog : Real.log ((L ^ 6 : ℕ) : ℝ) = 6 * Real.log L := by
      push_cast; rw [Real.log_pow]; norm_num
    have hlogL : Real.log L ≤ L := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < L by linarith); linarith
    have hlog0 : 0 ≤ Real.log L := Real.log_nonneg hLR
    have hL4 : (0 : ℝ) < (L : ℝ) ^ 4 := by positivity
    have htB : tB ≤ 1 / (L : ℝ) ^ 4 := by
      simp only [tB, hlog]
      push_cast
      rw [div_le_div_iff₀ (by positivity) hL4]
      have : 12 + 4 * (6 * Real.log L) ≤ (L : ℝ) ^ 2 := by nlinarith
      have hL6 : (L : ℝ) ^ 6 = (L : ℝ) ^ 2 * (L : ℝ) ^ 4 := by ring
      nlinarith
    have htB0 : 0 ≤ tB := by
      simp only [tB, hlog]; push_cast; positivity
    have hsqrt : Real.sqrt tB ≤ 1 / (L : ℝ) ^ 2 := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      calc tB ≤ 1 / (L : ℝ) ^ 4 := htB
        _ = (1 / (L : ℝ) ^ 2) ^ 2 := by ring
    have hs8 : Real.sqrt 8 ≤ 3 := by
      rw [Real.sqrt_le_iff]; norm_num
    have hres := hL0 L hLL0
    have hres' : (((L ^ 6 : ℕ) : ℝ) + 1) ^ 2 *
        (2 ^ k * n * (1 - θ₀) ^ ((n.size - (k + 1)) / Wq ((L ^ 6) ^ (2 * k)))) ≤
          n * (1 / (L : ℝ) ^ 2) := by
      push_cast
      rw [← hLdef, ← pow_mul]
      calc ((L : ℝ) ^ 6 + 1) ^ 2 * (2 ^ k * n * (1 - θ₀) ^ ((L - (k + 1)) / Wq (L ^ (6 * (2 * k)))))
          = n * (((L : ℝ) ^ 6 + 1) ^ 2 *
              (2 ^ k * (1 - θ₀) ^ ((L - (k + 1)) / Wq (L ^ (6 * (2 * k)))))) := by ring
        _ ≤ n * (1 / (L : ℝ) ^ 2) := by gcongr
    have hL42 : 1 / (L : ℝ) ^ 4 ≤ 1 / (L : ℝ) ^ 2 := by
      apply div_le_div_of_nonneg_left (by norm_num) hL2
      exact pow_le_pow_right₀ hLR (by norm_num)
    have hNn : (Nk k n : ℝ) ≤ 2 * n := by linarith
    have hN0 : (0 : ℝ) ≤ Nk k n := by positivity
    have hn0 : (0 : ℝ) ≤ n := by positivity
    have hinv0 : (0 : ℝ) ≤ 1 / (L : ℝ) ^ 2 := by positivity
    have e1 : (1 + Real.sqrt 8) * n * Real.sqrt tB ≤ 4 * (n * (1 / (L : ℝ) ^ 2)) := by
      have : (1 + Real.sqrt 8) ≤ 4 := by linarith
      calc (1 + Real.sqrt 8) * n * Real.sqrt tB ≤ 4 * n * (1 / (L : ℝ) ^ 2) := by
            gcongr
        _ = 4 * (n * (1 / (L : ℝ) ^ 2)) := by ring
    have e3 : 2 * tB * Nk k n ≤ 4 * (n * (1 / (L : ℝ) ^ 2)) := by
      calc 2 * tB * Nk k n ≤ 2 * (1 / (L : ℝ) ^ 2) * (2 * n) := by
            gcongr; exact htB.trans hL42
        _ = 4 * (n * (1 / (L : ℝ) ^ 2)) := by ring
    have hfinal : |(Tk k n : ℝ) - Sk n k * Nk k n| ≤ 9 * (n * (1 / (L : ℝ) ^ 2)) := by
      refine hmb.trans ?_
      linarith
    refine hfinal.trans ?_
    rw [mul_one_div, mul_div_assoc]
    have : (0 : ℝ) ≤ 2 * (L1 : ℝ) ^ 2 * (n / (L : ℝ) ^ 2) := by positivity
    nlinarith

/-! ### Part (i): `N_{2^k}(n)` for `k ≥ 3` -/

theorem N4_le_Nk {k : ℕ} (hk : 2 ≤ k) (n : ℕ) : N4 n ≤ Nk k n := by
  unfold N4 Nk
  apply card_le_card
  intro p hp
  simp only [mem_filter] at hp ⊢
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hp
  have h4k : 4 ∣ 2 ^ k := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num]; exact pow_dvd_pow 2 hk
  exact ⟨h0, h1, h2, fun h => h3 (h4k.trans h), fun h => h4 (h4k.trans h), h5⟩

theorem Nk_eq_zero_of_mersenne {k n j : ℕ} (hj : Odd j) (hn : n = 2 ^ j - 1) : Nk k n = 0 := by
  unfold Nk
  rw [card_eq_zero, filter_eq_empty_iff]
  rintro ⟨a, b⟩ hp ⟨-, -, -, -, h⟩
  simp only [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  exact s_ne_of_add_eq_two_pow_sub_one hj (hp.trans hn) h

theorem s_four : s 4 = 1 := by
  rw [show (4 : ℕ) = 2 * 2 by norm_num, s_two_mul, show (2 : ℕ) = 2 * 1 by norm_num, s_two_mul,
    s_one]

theorem s_five : s 5 = 2 := by
  rw [show (5 : ℕ) = 2 * 2 + 1 by norm_num, s_two_mul_add_one, show (2 : ℕ) = 2 * 1 by norm_num,
    s_two_mul, s_one]

/-- The shape of Lemma `lem:brunshape` for `n = 4^j + 1`, `j ≥ 2`: `a = 4 + 8x`,
`b = 5 + 8(M - x)`, `M = 2^{2j-3} - 1`, `s(x) - s(M - x) = 1`; these pairs have `8 ∤ a`,
`8 ∤ b`, so `N^{(1)}(M) ≤ N_{2^k}(4^j + 1)` for `k ≥ 3`. -/
theorem Nd_le_Nk_four_pow {k j : ℕ} (hk : 3 ≤ k) (hj : 2 ≤ j) :
    Nd 1 (2 ^ (2 * j - 3) - 1) ≤ Nk k (4 ^ j + 1) := by
  set M := 2 ^ (2 * j - 3) - 1
  have hn : 4 ^ j + 1 = 9 + 8 * M := by
    have h1 : 4 ^ j = 8 * 2 ^ (2 * j - 3) := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, show (8 : ℕ) = 2 ^ 3 by norm_num,
        ← pow_add]
      congr 1; omega
    have h2 : 1 ≤ 2 ^ (2 * j - 3) := Nat.one_le_two_pow
    simp only [M]; omega
  have h8k : 8 ∣ 2 ^ k := by
    rw [show (8 : ℕ) = 2 ^ 3 by norm_num]; exact pow_dvd_pow 2 hk
  have h2k : 2 ∣ 2 ^ k := dvd_pow_self 2 (by omega)
  unfold Nd Nk
  apply card_le_card_of_injOn (fun x => (4 + 8 * x, 5 + 8 * (M - x)))
  · intro x hx
    simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hx
    obtain ⟨hxM, hd⟩ := hx
    simp only [coe_filter, Set.mem_ofPred_eq, Finset.HasAntidiagonal.mem_antidiagonal]
    refine ⟨by rw [hn]; omega, by omega, by omega, ?_, ?_, ?_⟩
    · intro h
      obtain ⟨c, hc⟩ := h8k.trans h
      omega
    · intro h
      obtain ⟨c, hc⟩ := h2k.trans h
      omega
    · rw [show (8 : ℕ) = 2 ^ 3 by norm_num, s_add_two_pow_mul (by norm_num),
        s_add_two_pow_mul (by norm_num), s_four, s_five]
      omega
  · intro x _ y _ h
    simp only [Prod.mk.injEq] at h
    omega

theorem two_pow_sub_one_inj {a b : ℕ} (h : 2 ^ a - 1 = 2 ^ b - 1) : a = b := by
  have ha : 1 ≤ 2 ^ a := Nat.one_le_two_pow
  have hb : 1 ≤ 2 ^ b := Nat.one_le_two_pow
  exact Nat.pow_right_injective le_rfl (show 2 ^ a = 2 ^ b by omega)

theorem Nd_four_pow_ne_zero {j : ℕ} (hj : 2 ≤ j) : Nd 1 (2 ^ (2 * j - 3) - 1) ≠ 0 := by
  rw [Ne, Nd_eq_zero_iff (by norm_num)]
  rintro ⟨k', hk', hpar⟩
  have := two_pow_sub_one_inj hk'
  apply hpar
  rw [← this]
  have : (((2 * j - 3 : ℕ)) : ℤ) = 2 * ((j : ℤ) - 2) + 1 := by
    push_cast [show 3 ≤ 2 * j by omega]; ring
  rw [this, Int.ModEq]
  omega

/-- **(i), exactly when** (Theorem 6 (i) for `k = 3`): for `k ≥ 3` and every `n ≥ 1`,
`N_{2^k}(n) = 0` if and only if `n = 2^j - 1` with `j` odd. -/
theorem Nk_eq_zero_iff {k n : ℕ} (hk : 3 ≤ k) (hn : 1 ≤ n) :
    Nk k n = 0 ↔ ∃ j, Odd j ∧ n = 2 ^ j - 1 := by
  constructor
  · intro h
    by_contra hfam
    by_cases h4 : ∃ j, 1 ≤ j ∧ n = 4 ^ j + 1
    · obtain ⟨j, hj, rfl⟩ := h4
      rcases (by omega : j = 1 ∨ 2 ≤ j) with rfl | hj2
      · -- `n = 5 = 1 + 4`
        have hmem : ((1, 4) : ℕ × ℕ) ∈ (antidiagonal (4 ^ 1 + 1)).filter (fun p => 0 < p.1 ∧
            0 < p.2 ∧ ¬ 2 ^ k ∣ p.1 ∧ ¬ 2 ^ k ∣ p.2 ∧ s p.1 = s p.2) := by
          simp only [mem_filter, Finset.HasAntidiagonal.mem_antidiagonal]
          have h8 : 8 ≤ 2 ^ k := by
            calc 8 = 2 ^ 3 := by norm_num
              _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
          refine ⟨by norm_num, by norm_num, by norm_num, ?_, ?_, by rw [s_one, s_four]⟩
          · intro h'; have := Nat.le_of_dvd (by norm_num) h'; omega
          · intro h'; have := Nat.le_of_dvd (by norm_num) h'; omega
        unfold Nk at h
        rw [card_eq_zero] at h
        rw [h] at hmem
        exact absurd hmem (Finset.notMem_empty _)
      · have := Nd_le_Nk_four_pow hk hj2
        exact Nd_four_pow_ne_zero hj2 (by omega)
    · have hN4 : N4 n ≠ 0 := by
        rw [Ne, N4_eq_zero_iff hn]
        rintro (h1 | h1)
        · exact hfam h1
        · exact h4 h1
      have := N4_le_Nk (by omega : 2 ≤ k) n
      omega
  · rintro ⟨j, hj, hn⟩
    exact Nk_eq_zero_of_mersenne hj hn

/-- **(i), the lower bound** (Theorem 6 (i) for `k = 3`): for `k ≥ 3` and `n ≥ 65` not of the
form `2^j - 1` with `j` odd, `N_{2^k}(n) ≥ n/(260 √L)`, `L = L(n)`. -/
theorem Nk_ge {k n : ℕ} (hk : 3 ≤ k) (hn : 65 ≤ n) (hfam : ¬ ∃ j, Odd j ∧ n = 2 ^ j - 1) :
    (n : ℝ) / (260 * Real.sqrt (n.size : ℝ)) ≤ Nk k n := by
  have hL : 1 ≤ n.size := Nat.size_pos.2 (by omega)
  have hs : 0 < Real.sqrt (n.size : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hL)
  have hnR : (65 : ℝ) ≤ n := by exact_mod_cast hn
  by_cases h4 : ∃ j, 1 ≤ j ∧ n = 4 ^ j + 1
  · obtain ⟨j, hj, rfl⟩ := h4
    have hj3 : 3 ≤ j := by
      by_contra h
      interval_cases j <;> norm_num at hn
    set M := 2 ^ (2 * j - 3) - 1
    have hM1 : 1 ≤ M := by
      have : 2 ^ 1 ≤ 2 ^ (2 * j - 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
      simp only [M]; omega
    have hMn : 4 ^ j + 1 = 9 + 8 * M := by
      have h1 : 4 ^ j = 8 * 2 ^ (2 * j - 3) := by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, show (8 : ℕ) = 2 ^ 3 by norm_num,
          ← pow_add]
        congr 1; omega
      have h2 : 1 ≤ 2 ^ (2 * j - 3) := Nat.one_le_two_pow
      simp only [M]; omega
    have hnotmer : ¬ ∃ k' : ℕ, M = 2 ^ k' - 1 ∧ ¬ (k' : ℤ) ≡ 1 [ZMOD 2] := by
      intro h; exact Nd_four_pow_ne_zero (by omega) ((Nd_eq_zero_iff (by norm_num) M).2 h)
    have hNd := Nd_ge' (d := 1) (by norm_num) hM1 hnotmer
    have hle := Nd_le_Nk_four_pow hk (by omega : 2 ≤ j)
    have hsz : M.size ≤ (4 ^ j + 1).size := Nat.size_le_size (by omega)
    have hsM : 0 < Real.sqrt (M.size : ℝ) := Real.sqrt_pos.2 (by
      have := Nat.size_pos.2 hM1; exact_mod_cast this)
    have hsqle : Real.sqrt (M.size : ℝ) ≤ Real.sqrt ((4 ^ j + 1).size : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast hsz)
    have hMR : ((M : ℝ) + 1) = ((4 ^ j + 1 : ℕ) : ℝ) / 8 - 1 / 8 := by
      have : ((4 ^ j + 1 : ℕ) : ℝ) = 9 + 8 * (M : ℝ) := by exact_mod_cast hMn
      rw [this]; ring
    have hleR : (Nd 1 M : ℝ) ≤ Nk k (4 ^ j + 1) := by exact_mod_cast hle
    refine le_trans ?_ (hNd.trans hleR)
    rw [hMR]
    set N : ℝ := ((4 ^ j + 1 : ℕ) : ℝ)
    set sL := Real.sqrt ((4 ^ j + 1).size : ℝ)
    calc N / (260 * sL) ≤ (N / 8 - 1 / 8) / (32 * sL) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
      _ ≤ (N / 8 - 1 / 8) / (32 * Real.sqrt (M.size : ℝ)) := by
          apply div_le_div_of_nonneg_left (by nlinarith) (by positivity)
          linarith
  · have hfam' : ¬ ((∃ k, Odd k ∧ n = 2 ^ k - 1) ∨ (∃ j, 1 ≤ j ∧ n = 4 ^ j + 1)) := by
      rintro (h | h)
      · exact hfam h
      · exact h4 h
    have hN4 := N4_ge (by omega) hfam'
    have hle : (N4 n : ℝ) ≤ Nk k n := by exact_mod_cast N4_le_Nk (by omega : 2 ≤ k) n
    refine le_trans ?_ (hN4.trans hle)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith

/-! ### A lower bound for `𝔖_k(n)` and part (iii) -/

/-- `𝔖_k(n) ≥ 91/108 > 0.84` for `k ≥ 3`. (The paper states `𝔖_3(n) > 0.9025`.) -/
theorem Sk_ge {n k : ℕ} (hk : 3 ≤ k) : 91 / 108 ≤ Sk n k := by
  apply ge_of_tendsto (Sk_tendsto (by omega))
  refine Filter.Eventually.of_forall (fun z => ?_)
  unfold Pzk
  have hx0 : ∀ p ∈ OP z, 0 ≤ 2 / (p : ℝ) ^ k := fun p _ => by positivity
  have hp3 : ∀ p ∈ OP z, (3 : ℝ) ≤ p := by
    intro p hp
    simp only [OP, mem_filter, mem_range] at hp
    have := hp.2.1.two_le; have := hp.2.2
    exact_mod_cast (show 3 ≤ p by omega)
  have hxle : ∀ p ∈ OP z, 2 / (p : ℝ) ^ k ≤ 2 / 3 * (1 / (p : ℝ) ^ 2) := by
    intro p hp
    have h3 := hp3 p hp
    have hpk : 3 * (p : ℝ) ^ 2 ≤ (p : ℝ) ^ k := by
      calc 3 * (p : ℝ) ^ 2 ≤ (p : ℝ) * (p : ℝ) ^ 2 := by gcongr
        _ = (p : ℝ) ^ 3 := by ring
        _ ≤ (p : ℝ) ^ k := pow_le_pow_right₀ (by linarith) hk
    rw [div_le_iff₀ (by positivity)]
    have : (0 : ℝ) < (p : ℝ) ^ 2 := by positivity
    calc (2 : ℝ) = 2 / 3 * (1 / (p : ℝ) ^ 2) * (3 * (p : ℝ) ^ 2) := by field_simp
      _ ≤ 2 / 3 * (1 / (p : ℝ) ^ 2) * (p : ℝ) ^ k := by gcongr
  have hx1 : ∀ p ∈ OP z, 2 / (p : ℝ) ^ k ≤ 1 := by
    intro p hp
    refine (hxle p hp).trans ?_
    have h3 := hp3 p hp
    have : 1 / (p : ℝ) ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith
    linarith
  have hprod := prod_one_sub_ge (OP z) (fun p => 2 / (p : ℝ) ^ k) hx0 hx1
  have hle : ∏ p ∈ OP z, (1 - 2 / (p : ℝ) ^ k) ≤ ∏ p ∈ OP z, locfk n k p := by
    apply prod_le_prod₀
    · intro p hp; linarith [hx1 p hp]
    · intro p _
      unfold locfk
      have : 0 ≤ (if p ^ k ∣ n then (1 : ℝ) else 0) / (p : ℝ) ^ k := by split_ifs <;> positivity
      linarith
  have hsum : ∑ p ∈ OP z, 2 / (p : ℝ) ^ k ≤ 2 / 3 * (1 / 9 + 1 / 8) := by
    calc ∑ p ∈ OP z, 2 / (p : ℝ) ^ k ≤ ∑ p ∈ OP z, 2 / 3 * (1 / (p : ℝ) ^ 2) := sum_le_sum hxle
      _ = 2 / 3 * ∑ p ∈ OP z, (1 : ℝ) / (p : ℝ) ^ 2 := by rw [mul_sum]
      _ ≤ 2 / 3 * (1 / 9 + 1 / 8) := by gcongr; exact sum_OP_inv_sq z
  have : (91 : ℝ) / 108 = 1 - 2 / 3 * (1 / 9 + 1 / 8) := by norm_num
  linarith

/-- **(iii) for `k`-free summands, `k ≥ 3`** (Theorem 6 (iii) for `k = 3`): there is `n₀` such
that `T_k(n) ≥ n/(400 √L)` for every `n ≥ n₀` that is not of the form `2^j - 1` with `j` odd. -/
theorem powfree_iii {k : ℕ} (hk : 3 ≤ k) : ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ¬ (∃ j, Odd j ∧ n = 2 ^ j - 1) → (n : ℝ) / (400 * Real.sqrt (n.size : ℝ)) ≤ Tk k n := by
  obtain ⟨C, hC⟩ := powfree_ii (by omega : 2 ≤ k)
  set δ : ℝ := 91 / 108 / 260 - 1 / 400 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; norm_num
  set K := ⌈max C 0 / δ⌉₊ with hKdef
  have hKge : max C 0 / δ ≤ (K : ℝ) := Nat.le_ceil _
  refine ⟨max 65 (2 ^ K), fun n hn hfam => ?_⟩
  have hn65 : 65 ≤ n := le_of_max_le_left hn
  have hnK : 2 ^ K ≤ n := le_of_max_le_right hn
  set L := n.size
  have hLK : K < L := Nat.lt_size.2 hnK
  have hL1 : 1 ≤ L := by omega
  have hLR : (1 : ℝ) ≤ L := by exact_mod_cast hL1
  have hsL : 0 < Real.sqrt (L : ℝ) := Real.sqrt_pos.2 (by linarith)
  have hsq : Real.sqrt (L : ℝ) * Real.sqrt L = L := Real.mul_self_sqrt (by linarith)
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hN := Nk_ge hk hn65 hfam
  have hS := Sk_ge (n := n) hk
  have hT := hC n (by omega)
  have hCL : max C 0 / δ ≤ L := by
    have : ((K : ℕ) : ℝ) + 1 ≤ L := by exact_mod_cast hLK
    linarith
  have hC' : C * n / (L : ℝ) ^ 2 ≤ δ * (n / Real.sqrt L) := by
    have h1 : C ≤ max C 0 := le_max_left _ _
    have h2 : max C 0 ≤ δ * L := by rwa [div_le_iff₀ hδ0, mul_comm] at hCL
    have hLsq : (L : ℝ) ^ 2 = L * (Real.sqrt L * Real.sqrt L) := by rw [hsq]; ring
    rw [div_le_iff₀ (by positivity), hLsq]
    have hmax0 : 0 ≤ max C 0 := le_max_right _ _
    calc C * n ≤ max C 0 * n := by gcongr
      _ ≤ δ * L * n := by gcongr
      _ ≤ δ * L * n * Real.sqrt L := by
          have : 0 ≤ δ * L * n := by positivity
          have hs1 : 1 ≤ Real.sqrt (L : ℝ) := by
            rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hLR
          nlinarith
      _ = δ * (n / Real.sqrt L) * (L * (Real.sqrt L * Real.sqrt L)) := by
          field_simp
  have h1 : 91 / 108 * ((n : ℝ) / (260 * Real.sqrt L)) ≤ Sk n k * Nk k n := by
    have hN0 : (0 : ℝ) ≤ Nk k n := by positivity
    calc 91 / 108 * ((n : ℝ) / (260 * Real.sqrt L)) ≤ Sk n k * ((n : ℝ) / (260 * Real.sqrt L)) := by
          gcongr
      _ ≤ Sk n k * Nk k n := by gcongr
  have h2 : Sk n k * Nk k n - C * n / (L : ℝ) ^ 2 ≤ Tk k n := by
    have := (abs_le.1 hT).1
    linarith
  have e : (n : ℝ) / (400 * Real.sqrt L) =
      91 / 108 * ((n : ℝ) / (260 * Real.sqrt L)) - δ * (n / Real.sqrt L) := by
    rw [hδ]; field_simp; ring
  rw [e]
  linarith

/-- **Theorem 6** (`thm:cubefree`) as stated in the paper, with `N_8 = N_{2^3}`, `T_3`, `𝔖_3`:
(i) for `n ≥ 1` (the paper: `n ≥ 2`), `N_8(n) = 0` if and only if `n = 2^j - 1` with `j` odd, and
`N_8(n) ≥ n/(260 √L)` for every other `n ≥ 65`; (ii) `T_3(n) = 𝔖_3(n) N_8(n) + O(n/L²)` with an
absolute constant; (iii) there is `n₀` with `T_3(n) ≥ n/(400 √L)` for every `n ≥ n₀` that is not
of the form `2^j - 1` with `j` odd. Here `L = L(n)`. -/
theorem theorem_cubefree :
    (∀ n : ℕ, 1 ≤ n → (Nk 3 n = 0 ↔ ∃ j, Odd j ∧ n = 2 ^ j - 1)) ∧
    (∀ n : ℕ, 65 ≤ n → ¬ (∃ j, Odd j ∧ n = 2 ^ j - 1) →
      (n : ℝ) / (260 * Real.sqrt (n.size : ℝ)) ≤ Nk 3 n) ∧
    (∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → |(Tk 3 n : ℝ) - Sk n 3 * Nk 3 n| ≤ C * n / (n.size : ℝ) ^ 2) ∧
    (∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ¬ (∃ j, Odd j ∧ n = 2 ^ j - 1) →
      (n : ℝ) / (400 * Real.sqrt (n.size : ℝ)) ≤ Tk 3 n) :=
  ⟨fun _ hn => Nk_eq_zero_iff le_rfl hn, fun _ hn h => Nk_ge le_rfl hn h,
    powfree_ii (by norm_num), powfree_iii le_rfl⟩

/-- **Remark `rem:mfree`, first part** (sketched in the paper), for every `k ≥ 3`: the same three
statements for `k`-free summands, with `N_{2^k}`, `T_k`, `𝔖_k`; the implied constant in (ii) and
the threshold in (iii) depend on `k`. -/
theorem theorem_powfree {k : ℕ} (hk : 3 ≤ k) :
    (∀ n : ℕ, 1 ≤ n → (Nk k n = 0 ↔ ∃ j, Odd j ∧ n = 2 ^ j - 1)) ∧
    (∀ n : ℕ, 65 ≤ n → ¬ (∃ j, Odd j ∧ n = 2 ^ j - 1) →
      (n : ℝ) / (260 * Real.sqrt (n.size : ℝ)) ≤ Nk k n) ∧
    (∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → |(Tk k n : ℝ) - Sk n k * Nk k n| ≤ C * n / (n.size : ℝ) ^ 2) ∧
    (∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ¬ (∃ j, Odd j ∧ n = 2 ^ j - 1) →
      (n : ℝ) / (400 * Real.sqrt (n.size : ℝ)) ≤ Tk k n) :=
  ⟨fun _ hn => Nk_eq_zero_iff hk hn, fun _ hn h => Nk_ge hk hn h,
    powfree_ii (by omega), powfree_iii hk⟩

end DigitSums

#print axioms DigitSums.theorem_cubefree
#print axioms DigitSums.theorem_powfree
