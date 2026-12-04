import Mathlib

/-!
# D12: block-additive functions, exceptional-moduli counts, the cube cancellation

Paper: `papers/D12-block-functions/block_functions.tex`.

Work package W1e (round 4 Lean ledger). Everything is stated for an arbitrary base `g ≥ 2`
(composite bases included); nothing is taken as a hypothesis.

* §1: `dig`, `win`, `Phi` (block-additive `Φ_r`), `Phi_eq_sum_range`, and the concatenation
  (guard) lemma `Phi_concat`: `Φ_r(A g^j + u) = Φ_r(A g^j) + Φ_r(u)` if `g^{r-1} ∣ A`, `u < g^j`.
* §3, Lemma `lem:overlap`: `cube_cancel` (additive form: the alternating cube sums of `Φ_r(Z_ε)`
  and of `Φ_r(Y_ε)` agree) and `cube_cancel_exp` (the identity (eq:cube) for every real `α`,
  with `F(x) = e(αΦ_r(⌊g^w{x}⌋))`).
* §4, Lemma `lem:count`: `count_linear`, in full.
* §4, Proposition `prop:bad`: explicit finite counts `prop_bad_a` … `prop_bad_e` (the bounds
  displayed in the paper's proof before the parameters of §4.1 are inserted), with the
  denominator bound `qOf_mul_ge` (`q ≥ Q/(|m|S)`) and `prime_pow_factorization_ge`
  (`p^{v_p(g)t} ≥ 2^t`). The final conversion into powers of `X` is NOT formalized.
* §8.5, Lemma `lem:tr`: `u10_eq` (`u_10 = s_2 - u_11`), `TM_mul_RS` (`TM·r = (-1)^{u_10}`),
  the recursion `u10_two_pow_add` / `chi_two_pow_add`, the splitting `u10_concat`, the
  recursion `PQ_succ` and the Golay identity `golay` (`|P_k|² + |Q_k|² = 2^{k+1}`). The final
  `5X^{1/2}` bound is NOT formalized.
-/

namespace DigitSums
namespace D12

open Finset

/-! ## Section 1: block-additive functions -/

/-- The base-`g` digit `ε_m(n)`. -/
def dig (g n m : ℕ) : ℕ := n / g ^ m % g

/-- The digit window `(ε_m(n), …, ε_{m+r-1}(n))`. -/
def win (g r n m : ℕ) : Fin r → ℕ := fun i => dig g n (m + i)

/-- **Block-additive function** (D12 §1.1): `Φ_r(n) = ∑_{m ≥ 0} φ(ε_m(n), …, ε_{m+r-1}(n))`.
`φ` is given on all of `ℕ^r` (only its values on digit tuples matter); the sum is over
`m ≤ n`, which is all blocks when `φ(0, …, 0) = 0` (`Phi_eq_sum_range`). -/
def Phi (g r : ℕ) (φ : (Fin r → ℕ) → ℤ) (n : ℕ) : ℤ := ∑ m ∈ range (n + 1), φ (win g r n m)

theorem dig_eq_zero_of_lt {g n p : ℕ} (h : n < g ^ p) : dig g n p = 0 := by
  simp [dig, Nat.div_eq_of_lt h]

theorem win_eq_zero_of_lt {g r n m : ℕ} (hg : 1 ≤ g) (h : n < g ^ m) : win g r n m = 0 := by
  funext i
  exact dig_eq_zero_of_lt (lt_of_lt_of_le h (Nat.pow_le_pow_right hg (by omega)))

theorem sum_range_win_eq {g r : ℕ} (φ : (Fin r → ℕ) → ℤ) (hφ : φ 0 = 0) (hg : 1 ≤ g)
    {n N₁ N₂ : ℕ} (h : n < g ^ N₁) (h12 : N₁ ≤ N₂) :
    ∑ m ∈ range N₁, φ (win g r n m) = ∑ m ∈ range N₂, φ (win g r n m) := by
  refine sum_subset (range_subset_range.2 h12) (fun m hm hm' => ?_)
  rw [mem_range, not_lt] at hm'
  rw [win_eq_zero_of_lt hg (lt_of_lt_of_le h (Nat.pow_le_pow_right hg hm')), hφ]

/-- `Φ_r(n) = ∑_{m < N} φ(window m)` for every `N` with `n < g^N`. -/
theorem Phi_eq_sum_range {g r : ℕ} (φ : (Fin r → ℕ) → ℤ) (hφ : φ 0 = 0) (hg : 2 ≤ g)
    {n N : ℕ} (h : n < g ^ N) : Phi g r φ n = ∑ m ∈ range N, φ (win g r n m) := by
  unfold Phi
  have h1 : n < g ^ (n + 1) := Nat.lt_pow_self (n := n + 1) (by omega) |>.trans_le' (by omega)
  rw [sum_range_win_eq φ hφ (by omega) h1 (le_max_left (n + 1) N),
    sum_range_win_eq φ hφ (by omega) h (le_max_right (n + 1) N)]

/-- Low digits: for `p < e`, `ε_p(c g^e + u) = ε_p(u)`. -/
theorem dig_add_mul_pow_low {g : ℕ} (hg : 1 ≤ g) (c u : ℕ) {p e : ℕ} (hp : p < e) :
    dig g (c * g ^ e + u) p = dig g u p := by
  unfold dig
  obtain ⟨k, rfl⟩ : ∃ k, e = p + (k + 1) := ⟨e - p - 1, by omega⟩
  have hgp : 0 < g ^ p := Nat.pow_pos (by omega)
  rw [show c * g ^ (p + (k + 1)) + u = g ^ p * (c * g ^ (k + 1)) + u by ring,
    Nat.mul_add_div hgp, Nat.add_mod, pow_succ]
  simp [← mul_assoc, Nat.mul_mod_left]

/-- High digits: for `u < g^j ≤ g^p`, `ε_p(A g^j + u) = ε_p(A g^j)`. -/
theorem dig_add_mul_pow_high {g : ℕ} (hg : 1 ≤ g) (A u : ℕ) {j p : ℕ} (hu : u < g ^ j)
    (hp : j ≤ p) : dig g (A * g ^ j + u) p = dig g (A * g ^ j) p := by
  unfold dig
  obtain ⟨k, rfl⟩ : ∃ k, p = j + k := ⟨p - j, by omega⟩
  have hgj : 0 < g ^ j := Nat.pow_pos (by omega)
  rw [pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, mul_comm A,
    Nat.mul_add_div hgj, Nat.div_eq_of_lt hu, add_zero, Nat.mul_div_cancel_left _ hgj]

/-- **Guard / concatenation lemma** (used in `lem:tr` and in §8): if `g^{r-1} ∣ A` and
`u < g^j`, then `Φ_r(A g^j + u) = Φ_r(A g^j) + Φ_r(u)`, for every base `g ≥ 2`. -/
theorem Phi_concat {g r : ℕ} (φ : (Fin r → ℕ) → ℤ) (hφ : φ 0 = 0) (hg : 2 ≤ g) (A u j : ℕ)
    (hA : g ^ (r - 1) ∣ A) (hu : u < g ^ j) :
    Phi g r φ (A * g ^ j + u) = Phi g r φ (A * g ^ j) + Phi g r φ u := by
  set N := A * g ^ j + u + j + 1
  have hN1 : A * g ^ j + u < g ^ N := lt_of_lt_of_le (by omega) (Nat.lt_pow_self (n := N) (by omega)).le
  have hN2 : A * g ^ j < g ^ N := lt_of_le_of_lt (by omega) hN1
  have hN3 : u < g ^ N := lt_of_le_of_lt (by omega) hN1
  rw [Phi_eq_sum_range φ hφ hg hN1, Phi_eq_sum_range φ hφ hg hN2, Phi_eq_sum_range φ hφ hg hN3,
    ← sum_add_distrib]
  refine sum_congr rfl (fun m _ => ?_)
  obtain ⟨c, rfl⟩ := hA
  rcases lt_or_ge m j with hm | hm
  · -- low block: reads digits below `j + r - 1`
    have h1 : win g r (g ^ (r - 1) * c * g ^ j + u) m = win g r u m := by
      funext i
      simp only [win]
      rw [show g ^ (r - 1) * c * g ^ j = c * g ^ (j + (r - 1)) by ring]
      exact dig_add_mul_pow_low (by omega) c u (by omega)
    have h2 : win g r (g ^ (r - 1) * c * g ^ j) m = 0 := by
      funext i
      simp only [win]
      rw [show g ^ (r - 1) * c * g ^ j = c * g ^ (j + (r - 1)) + 0 by ring,
        dig_add_mul_pow_low (by omega) c 0 (by omega)]
      simp [dig]
    rw [h1, h2, hφ, zero_add]
  · have h1 : win g r (g ^ (r - 1) * c * g ^ j + u) m = win g r (g ^ (r - 1) * c * g ^ j) m := by
      funext i
      exact dig_add_mul_pow_high (by omega) _ u hu (by omega)
    have h2 : win g r u m = 0 := by
      funext i
      exact dig_eq_zero_of_lt (lt_of_lt_of_le hu (Nat.pow_le_pow_right (by omega) (by omega)))
    rw [h1, h2, hφ, add_zero]

/-! ## Lemma `lem:count` (Counting in a linear sequence) -/

/-- Integers in a real interval `[x, x + L]` (`L ≥ 0`): at most `L + 1`. -/
theorem card_int_in_real_interval (x L : ℝ) (hL : 0 ≤ L) :
    ((Icc ⌈x⌉ ⌊x + L⌋ : Finset ℤ).card : ℝ) ≤ L + 1 := by
  rw [Int.card_Icc]
  rcases le_or_gt (⌈x⌉ : ℤ) (⌊x + L⌋ + 1) with h | h
  · have : ((⌊x + L⌋ + 1 - ⌈x⌉).toNat : ℝ) = ((⌊x + L⌋ + 1 - ⌈x⌉ : ℤ) : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
    rw [this]; push_cast
    have h1 := Int.floor_le (x + L); have h2 := Int.le_ceil x
    linarith
  · rw [Int.toNat_of_nonpos (by omega)]; simp; linarith

/-- Integers in `[A, A + len)` in one residue class mod `q > 0`: at most `len / q + 1`. -/
theorem card_Ico_modEq_le (A : ℤ) (len : ℕ) (q : ℤ) (hq : 0 < q) (v : ℤ) :
    ((({x ∈ Ico A (A + len) | x ≡ v [ZMOD q]}) : Finset ℤ).card : ℝ) ≤ (len : ℝ) / q + 1 := by
  have hc := Int.Ico_filter_modEq_card A (A + len) hq v
  set M := max (⌈((A + len : ℤ) - v) / (q : ℚ)⌉ - ⌈(A - v) / (q : ℚ)⌉) 0 with hM
  have key : ((M : ℤ) : ℚ) ≤ (len : ℚ) / q + 1 := by
    rcases le_total (⌈((A + len : ℤ) - v) / (q : ℚ)⌉ - ⌈(A - v) / (q : ℚ)⌉) 0 with h | h
    · rw [hM, max_eq_right h]; simp; positivity
    · rw [hM, max_eq_left h]; push_cast
      have h1 := Int.ceil_lt_add_one (((A : ℚ) + len - v) / q)
      have h2 := Int.le_ceil (((A : ℚ) - v) / q)
      have : ((A : ℚ) + len - v) / q - (A - v) / q = len / q := by ring
      linarith
  have e : ((({x ∈ Ico A (A + len) | x ≡ v [ZMOD q]}) : Finset ℤ).card : ℝ) = (((M : ℤ) : ℚ) : ℝ) := by
    rw [Rat.cast_intCast, ← hc]; simp
  rw [e]
  have := (Rat.cast_le (K := ℝ)).2 key
  simpa using this

/-- `q := Q / gcd(mS, Q)` in Lemma `lem:count`. -/
def qOf (m : ℤ) (S Q : ℕ) : ℤ := (Q : ℤ) / (Int.gcd (m * S) Q : ℤ)

theorem gcd_pos_mSQ (m : ℤ) (S Q : ℕ) (hQ : 1 ≤ Q) : 0 < Int.gcd (m * S) Q :=
  Int.gcd_pos_of_ne_zero_right _ (by exact_mod_cast (by omega : Q ≠ 0))

theorem qOf_mul_gcd (m : ℤ) (S Q : ℕ) : qOf m S Q * (Int.gcd (m * S) Q : ℤ) = Q :=
  Int.ediv_mul_cancel (Int.gcd_dvd_right ..)

theorem qOf_pos (m : ℤ) (S Q : ℕ) (hQ : 1 ≤ Q) : 0 < qOf m S Q := by
  have h1 := qOf_mul_gcd m S Q
  have h2 : (0 : ℤ) < Int.gcd (m * S) Q := by exact_mod_cast gcd_pos_mSQ m S Q hQ
  have h3 : (0 : ℤ) < Q := by exact_mod_cast hQ
  by_contra h
  push Not at h
  nlinarith

/-- `q ≤ Q`. -/
theorem qOf_le (m : ℤ) (S Q : ℕ) (hQ : 1 ≤ Q) : qOf m S Q ≤ Q := by
  have h1 := qOf_mul_gcd m S Q
  have h2 : (1 : ℤ) ≤ Int.gcd (m * S) Q := by exact_mod_cast gcd_pos_mSQ m S Q hQ
  have := qOf_pos m S Q hQ
  nlinarith

/-- The denominator bound used in every count of Proposition `prop:bad`:
`q · |m| S ≥ Q`, i.e. `q ≥ Q / (|m| S)` (valid in every base: only `Q ∈ ℤ_{>0}` is used). -/
theorem qOf_mul_ge (m : ℤ) (S Q : ℕ) (hQ : 1 ≤ Q) (hm : m ≠ 0) (hS : 1 ≤ S) :
    (Q : ℤ) ≤ qOf m S Q * (|m| * S) := by
  have h1 := qOf_mul_gcd m S Q
  have hG : (Int.gcd (m * S) Q : ℤ) ≤ |m| * S := by
    have hd : (Int.gcd (m * S) Q : ℤ) ∣ m * S := Int.gcd_dvd_left ..
    have hne : m * S ≠ 0 := mul_ne_zero hm (by exact_mod_cast (by omega : S ≠ 0))
    have := Int.le_of_dvd (abs_pos.2 hne) ((dvd_abs _ _).2 hd)
    simpa [abs_mul] using this
  have := qOf_pos m S Q hQ
  nlinarith

open Classical in
/-- **Lemma `lem:count`** (Counting in a linear sequence).
Paper: D12 §4, Lemma `lem:count`.

Let `m ∈ ℤ`, `S, Q ≥ 1`, `I' = [A, A + len) ∩ ℤ`, and let `E ⊂ ℝ/ℤ` be the union of the
`J = #I` closed intervals `[a_i, a_i + ℓ_i]` (mod 1), of total length `μ = ∑ ℓ_i`. With
`q = Q / gcd(mS, Q)`:
`#{d' ∈ I' : mSd'/Q mod 1 ∈ E} ≤ (|I'|/q + 1)(qμ + J)`.
Fully covered (the hypotheses `m ≠ 0`, `S ≥ 1` of the paper are not even needed). -/
theorem count_linear (m : ℤ) (S Q : ℕ) (hQ : 1 ≤ Q) (A : ℤ) (len : ℕ)
    {ι : Type*} (I : Finset ι) (a ℓ : ι → ℝ) (hℓ : ∀ i ∈ I, 0 ≤ ℓ i) :
    (({d' ∈ Ico A (A + len) | ∃ i ∈ I, ∃ k : ℤ, a i ≤ (m * S * d' : ℝ) / Q + k ∧
        (m * S * d' : ℝ) / Q + k ≤ a i + ℓ i} : Finset ℤ).card : ℝ)
      ≤ ((len : ℝ) / qOf m S Q + 1) * (qOf m S Q * ∑ i ∈ I, ℓ i + I.card) := by
  set q := qOf m S Q with hqdef
  set G : ℕ := Int.gcd (m * S) Q with hG
  have hGpos : (0 : ℤ) < G := by exact_mod_cast gcd_pos_mSQ m S Q hQ
  have hqpos : 0 < q := qOf_pos m S Q hQ
  set c : ℤ := m * S / G with hc
  have hcG : c * G = m * S := Int.ediv_mul_cancel (Int.gcd_dvd_left ..)
  have hqG : q * G = Q := qOf_mul_gcd m S Q
  have hcop : Int.gcd q c = 1 := by
    rw [Int.gcd_comm]
    exact Int.gcd_div_gcd_div_gcd (gcd_pos_mSQ m S Q hQ)
  -- the real identity `mSd'/Q = cd'/q`
  have hreal : ∀ d' : ℤ, (m * S * d' : ℝ) / Q = (c * d' : ℝ) / q := by
    intro d'
    have e1 : (m * S : ℝ) = c * G := by exact_mod_cast hcG.symm
    have e2 : (Q : ℝ) = q * G := by exact_mod_cast hqG.symm
    have hG0 : (G : ℝ) ≠ 0 := by exact_mod_cast hGpos.ne'
    rw [e1, e2]; field_simp
  -- one residue class of `c d'` mod `q`
  have hclass : ∀ N : ℤ, (({d' ∈ Ico A (A + len) | c * d' ≡ N [ZMOD q]} : Finset ℤ).card : ℝ)
      ≤ (len : ℝ) / q + 1 := by
    intro N
    by_cases hne : ({d' ∈ Ico A (A + len) | c * d' ≡ N [ZMOD q]} : Finset ℤ).Nonempty
    · obtain ⟨v, hv⟩ := hne
      rw [mem_filter] at hv
      refine le_trans ?_ (card_Ico_modEq_le A len q hqpos v)
      refine Nat.cast_le.2 (card_le_card ?_)
      intro x hx
      rw [mem_filter] at hx ⊢
      refine ⟨hx.1, ?_⟩
      have h := Int.ModEq.cancel_left_div_gcd hqpos (hx.2.trans hv.2.symm)
      rwa [hcop, Nat.cast_one, Int.ediv_one] at h
    · rw [not_nonempty_iff_eq_empty] at hne
      rw [hne]; simp; positivity
  -- one interval
  have hone : ∀ i ∈ I, (({d' ∈ Ico A (A + len) | ∃ k : ℤ, a i ≤ (m * S * d' : ℝ) / Q + k ∧
        (m * S * d' : ℝ) / Q + k ≤ a i + ℓ i} : Finset ℤ).card : ℝ)
        ≤ ((len : ℝ) / q + 1) * (q * ℓ i + 1) := by
    intro i hi
    have hsub : ({d' ∈ Ico A (A + len) | ∃ k : ℤ, a i ≤ (m * S * d' : ℝ) / Q + k ∧
        (m * S * d' : ℝ) / Q + k ≤ a i + ℓ i} : Finset ℤ) ⊆
        (Icc ⌈q * a i⌉ ⌊q * a i + q * ℓ i⌋).biUnion
          (fun N => ({d' ∈ Ico A (A + len) | c * d' ≡ N [ZMOD q]} : Finset ℤ)) := by
      intro d' hd
      rw [mem_filter] at hd
      obtain ⟨hdI, k, hk1, hk2⟩ := hd
      rw [hreal] at hk1 hk2
      have hq' : (0 : ℝ) < q := by exact_mod_cast hqpos
      have eN : ((c * d' + q * k : ℤ) : ℝ) = q * ((c * d' : ℝ) / q + k) := by
        push_cast; field_simp
      rw [mem_biUnion]
      refine ⟨c * d' + q * k, ?_, ?_⟩
      · rw [mem_Icc]; constructor
        · rw [Int.ceil_le, eN]; exact mul_le_mul_of_nonneg_left hk1 hq'.le
        · rw [Int.le_floor, eN, ← mul_add]; exact mul_le_mul_of_nonneg_left hk2 hq'.le
      · rw [mem_filter]; refine ⟨hdI, ?_⟩
        exact (Int.modEq_iff_dvd.2 ⟨k, by ring⟩)
    have hq' : (0 : ℝ) ≤ q := by exact_mod_cast hqpos.le
    calc _ ≤ (((Icc ⌈q * a i⌉ ⌊q * a i + q * ℓ i⌋).biUnion
          (fun N => ({d' ∈ Ico A (A + len) | c * d' ≡ N [ZMOD q]} : Finset ℤ))).card : ℝ) := by
            exact_mod_cast card_le_card hsub
      _ ≤ ∑ N ∈ Icc ⌈q * a i⌉ ⌊q * a i + q * ℓ i⌋,
            (({d' ∈ Ico A (A + len) | c * d' ≡ N [ZMOD q]} : Finset ℤ).card : ℝ) := by
            exact_mod_cast card_biUnion_le
      _ ≤ ∑ N ∈ Icc ⌈q * a i⌉ ⌊q * a i + q * ℓ i⌋, ((len : ℝ) / q + 1) :=
            sum_le_sum (fun N _ => hclass N)
      _ = ((Icc ⌈q * a i⌉ ⌊q * a i + q * ℓ i⌋).card : ℝ) * ((len : ℝ) / q + 1) := by
            rw [sum_const, nsmul_eq_mul]
      _ ≤ (q * ℓ i + 1) * ((len : ℝ) / q + 1) := by
            gcongr
            exact card_int_in_real_interval _ _ (mul_nonneg hq' (hℓ i hi))
      _ = _ := by ring
  have hsub : ({d' ∈ Ico A (A + len) | ∃ i ∈ I, ∃ k : ℤ, a i ≤ (m * S * d' : ℝ) / Q + k ∧
        (m * S * d' : ℝ) / Q + k ≤ a i + ℓ i} : Finset ℤ) ⊆
      I.biUnion (fun i => ({d' ∈ Ico A (A + len) | ∃ k : ℤ, a i ≤ (m * S * d' : ℝ) / Q + k ∧
        (m * S * d' : ℝ) / Q + k ≤ a i + ℓ i} : Finset ℤ)) := by
    intro d' hd
    rw [mem_filter] at hd
    obtain ⟨hdI, i, hi, hk⟩ := hd
    exact mem_biUnion.2 ⟨i, hi, mem_filter.2 ⟨hdI, hk⟩⟩
  calc _ ≤ ((I.biUnion (fun i => ({d' ∈ Ico A (A + len) | ∃ k : ℤ,
        a i ≤ (m * S * d' : ℝ) / Q + k ∧ (m * S * d' : ℝ) / Q + k ≤ a i + ℓ i} :
          Finset ℤ))).card : ℝ) := by exact_mod_cast card_le_card hsub
    _ ≤ ∑ i ∈ I, (({d' ∈ Ico A (A + len) | ∃ k : ℤ, a i ≤ (m * S * d' : ℝ) / Q + k ∧
        (m * S * d' : ℝ) / Q + k ≤ a i + ℓ i} : Finset ℤ).card : ℝ) := by
          exact_mod_cast card_biUnion_le
    _ ≤ ∑ i ∈ I, ((len : ℝ) / q + 1) * (q * ℓ i + 1) := sum_le_sum hone
    _ = _ := by rw [← mul_sum, sum_add_distrib, ← mul_sum]; simp

/-! ## Section 3, Lemma `lem:overlap` (cube cancellation with `(r-1)`-digit overlaps)

Cube vertices `ε ∈ {0,1}^{s+1}` are encoded as subsets `ε ⊆ Fin (s+1)`; `|ε|` is the
cardinality and switching `ε_j` from `0` to `1` is `ε ↦ insert j ε` (`j ∉ ε`). -/

/-- If `a(ε ∪ {j}) = a(ε)` for all `ε ∌ j`, the alternating cube sum of `a` vanishes. -/
theorem alt_sum_eq_zero {n : ℕ} (j : Fin n) (a : Finset (Fin n) → ℤ)
    (h : ∀ ε, j ∉ ε → a (insert j ε) = a ε) :
    ∑ ε ∈ (univ : Finset (Fin n)).powerset, (-1 : ℤ) ^ ε.card * a ε = 0 := by
  have hu : (univ : Finset (Fin n)) = insert j (univ.erase j) := (insert_erase (mem_univ j)).symm
  have hj : j ∉ univ.erase j := by simp
  rw [hu, sum_powerset_insert hj, ← sum_add_distrib]
  refine sum_eq_zero (fun t ht => ?_)
  have hjt : j ∉ t := fun hjt => hj (mem_powerset.1 ht hjt)
  rw [card_insert_of_notMem hjt, h t hjt, pow_succ]; ring

/-- The positions preserved by direction `j` in `lem:overlap`: `[0, 9W)` for `j = 0`,
`[B_top, ∞)` for `j = 1`, `[b'_j, b_j)` for `2 ≤ j ≤ s`. -/
def Pres {s : ℕ} (W Btop : ℕ) (b b' : ℕ → ℕ) (j : Fin (s + 1)) (p : ℕ) : Prop :=
  if j.val = 0 then p < 9 * W else if j.val = 1 then Btop ≤ p else b' j ≤ p ∧ p < b j

theorem pres_ge2 {s : ℕ} (W Btop : ℕ) (b b' : ℕ → ℕ) (j : Fin (s + 1)) (h : 2 ≤ j.val) (p : ℕ) :
    Pres W Btop b b' j p ↔ b' j ≤ p ∧ p < b j := by
  unfold Pres
  split_ifs <;> omega

/-- Digits of `Y = ⌊Z / g^c⌋ mod g^w`: `ε_p(Y) = ε_{c+p}(Z)` for `p < w`, and `0` for `p ≥ w`. -/
theorem dig_window {g : ℕ} (hg : 2 ≤ g) (Z c w p : ℕ) :
    dig g (Z / g ^ c % g ^ w) p = if p < w then dig g Z (c + p) else 0 := by
  split_ifs with hp
  · unfold dig
    obtain ⟨k, rfl⟩ : ∃ k, w = p + (k + 1) := ⟨w - p - 1, by omega⟩
    rw [pow_add, Nat.mod_mul_right_div_self, Nat.div_div_eq_div_mul, ← pow_add,
      Nat.mod_mod_of_dvd _ (dvd_pow_self g (by omega))]
  · exact dig_eq_zero_of_lt (lt_of_lt_of_le (Nat.mod_lt _ (Nat.pow_pos (by omega)))
      (Nat.pow_le_pow_right (by omega) (by omega)))

/-- **Lemma `lem:overlap`** (Cube cancellation with `(r-1)`-digit overlaps), additive form.
Paper: D12 §3, Lemma `lem:overlap`.

Let `s ≥ 2`, `r ≥ 1`, `B_top > b_2`, `b'_j + (r-1) < b_j` (`2 ≤ j ≤ s`), and
(i) `b'_s ≤ 9W - (r-1)`, (ii) `b_j ≥ b'_{j-1} + (r-1)` (`3 ≤ j ≤ s`). Let `Z_ε ∈ ℕ`
(`ε ⊆ {0, …, s}`) be such that switching on direction `j` preserves the digits in the positions
`Pres j`. With `w = B_top - b_2 + 2(r-1)`, `B = B_top + r - 1` and
`Y_ε = ⌊Z_ε / g^{B-w}⌋ mod g^w` (the integer formed by the digits of `Z_ε` in `[B-w, B)`;
note `B - w = b_2 - r + 1`):
`∑_ε (-1)^{|ε|} Φ_r(Z_ε) = ∑_ε (-1)^{|ε|} Φ_r(Y_ε)`.
Since `∏_ε 𝒞^{|ε|} e(αΦ(Z_ε)) = e(α ∑_ε (-1)^{|ε|} Φ(Z_ε))` and
`⌊g^w {Z/g^B}⌋ = Y` (`floor_window`), this gives (eq:cube) for every real `α`
(`cube_cancel_exp`). The paper's hypothesis `b_2 > b_3 > … > b_s` is not needed.
Valid for every base `g ≥ 2`. -/
theorem cube_cancel {g r s W Btop : ℕ} (b b' : ℕ → ℕ) (φ : (Fin r → ℕ) → ℤ) (hφ : φ 0 = 0)
    (hg : 2 ≤ g) (hr : 1 ≤ r) (htop : b 2 < Btop)
    (hb' : ∀ j, 2 ≤ j → j ≤ s → b' j + (r - 1) < b j)
    (hs : 2 ≤ s)
    (hi : b' s + (r - 1) ≤ 9 * W)
    (hii : ∀ j, 3 ≤ j → j ≤ s → b' (j - 1) + (r - 1) ≤ b j)
    (Z : Finset (Fin (s + 1)) → ℕ)
    (hZ : ∀ (j : Fin (s + 1)) (ε : Finset (Fin (s + 1))), j ∉ ε → ∀ p,
      Pres W Btop b b' j p → dig g (Z (insert j ε)) p = dig g (Z ε) p) :
    ∑ ε ∈ (univ : Finset (Fin (s + 1))).powerset, (-1 : ℤ) ^ ε.card * Phi g r φ (Z ε)
      = ∑ ε ∈ (univ : Finset (Fin (s + 1))).powerset, (-1 : ℤ) ^ ε.card *
          Phi g r φ (Z ε / g ^ (b 2 + 1 - r) % g ^ (Btop - b 2 + 2 * (r - 1))) := by
  set c := b 2 + 1 - r with hc
  set w := Btop - b 2 + 2 * (r - 1) with hw
  have hb2 : r ≤ b 2 + 1 := by have := hb' 2 le_rfl hs; omega
  have hcw : c + (w + 1 - r) = Btop := by omega
  -- the alternating block sums
  set Ablk : ℕ → ℤ := fun m => ∑ ε ∈ (univ : Finset (Fin (s + 1))).powerset,
    (-1 : ℤ) ^ ε.card * φ (win g r (Z ε) m) with hAblk
  have frozen : ∀ m (j : Fin (s + 1)), (∀ i < r, Pres W Btop b b' j (m + i)) → Ablk m = 0 := by
    intro m j hj
    exact alt_sum_eq_zero j _ (fun ε hε => by
      congr 1; funext i; exact hZ j ε hε (m + i) (hj i i.2))
  have dir1 : ∀ m, Btop ≤ m → Ablk m = 0 := by
    intro m hm
    refine frozen m ⟨1, by omega⟩ (fun i _ => ?_)
    simp only [Pres]; simp; omega
  -- coverage of `[0, b_2 - r]` by the directions `0, 2, …, s`
  have cover : ∀ k j m, s - j = k → 2 ≤ j → j ≤ s → m + r ≤ b j → Ablk m = 0 := by
    intro k
    induction k with
    | zero =>
      intro j m hk hj2 hjs hm
      have hjs' : j = s := by omega
      subst hjs'
      by_cases hb : b' j ≤ m
      · refine frozen m ⟨j, by omega⟩ (fun i hi => ?_)
        exact (pres_ge2 W Btop b b' ⟨j, by omega⟩ (by simp; omega) _).2 ⟨by simp; omega, by simp; omega⟩
      · refine frozen m ⟨0, by omega⟩ (fun i hi' => ?_)
        simp only [Pres]; simp; omega
    | succ k ih =>
      intro j m hk hj2 hjs hm
      by_cases hb : b' j ≤ m
      · refine frozen m ⟨j, by omega⟩ (fun i hi => ?_)
        exact (pres_ge2 W Btop b b' ⟨j, by omega⟩ (by simp; omega) _).2 ⟨by simp; omega, by simp; omega⟩
      · have := hii (j + 1) (by omega) (by omega)
        simp only [Nat.add_sub_cancel] at this
        exact ih (j + 1) m (by omega) (by omega) (by omega) (by omega)
  have low : ∀ m, m < c → Ablk m = 0 := fun m hm =>
    cover (s - 2) 2 m rfl le_rfl hs (by omega)
  -- the `Z` side
  set N := Btop + ∑ ε ∈ (univ : Finset (Fin (s + 1))).powerset, Z ε + 1 with hN
  have hZN : ∀ ε ∈ (univ : Finset (Fin (s + 1))).powerset, Z ε < g ^ N := by
    intro ε hε
    have h1 : Z ε ≤ ∑ ε ∈ (univ : Finset (Fin (s + 1))).powerset, Z ε :=
      single_le_sum (f := Z) (fun _ _ => Nat.zero_le _) hε
    exact lt_of_lt_of_le (by omega) (Nat.lt_pow_self (n := N) (by omega)).le
  have hLHS : ∑ ε ∈ (univ : Finset (Fin (s + 1))).powerset, (-1 : ℤ) ^ ε.card * Phi g r φ (Z ε)
      = ∑ m ∈ Ico c Btop, Ablk m := by
    rw [sum_congr rfl (fun ε hε => by rw [Phi_eq_sum_range φ hφ hg (hZN ε hε), mul_sum])]
    rw [sum_comm]
    symm
    refine sum_subset (fun m hm => ?_) (fun m hm hm' => ?_)
    · rw [mem_Ico] at hm; rw [mem_range]; omega
    · rw [mem_Ico] at hm'
      rcases lt_or_ge m c with h | h
      · exact low m h
      · exact dir1 m (by omega)
  -- the `Y` side
  set Y : Finset (Fin (s + 1)) → ℕ := fun ε => Z ε / g ^ c % g ^ w with hY
  have hYw : ∀ ε, Y ε < g ^ w := fun ε => Nat.mod_lt _ (Nat.pow_pos (by omega))
  set Ablk' : ℕ → ℤ := fun m => ∑ ε ∈ (univ : Finset (Fin (s + 1))).powerset,
    (-1 : ℤ) ^ ε.card * φ (win g r (Y ε) m) with hAblk'
  have hRHS : ∑ ε ∈ (univ : Finset (Fin (s + 1))).powerset, (-1 : ℤ) ^ ε.card * Phi g r φ (Y ε)
      = ∑ m ∈ range w, Ablk' m := by
    rw [sum_congr rfl (fun ε _ => by rw [Phi_eq_sum_range φ hφ hg (hYw ε), mul_sum])]
    rw [sum_comm]
  have high' : ∀ m, w + 1 - r ≤ m → Ablk' m = 0 := by
    intro m hm
    refine alt_sum_eq_zero ⟨1, by omega⟩ _ (fun ε hε => ?_)
    congr 1; funext i
    simp only [win, Y]
    rw [dig_window hg, dig_window hg]
    split_ifs with h
    · refine hZ ⟨1, by omega⟩ ε hε _ ?_
      simp only [Pres]; simp; omega
    · rfl
  have lowY : ∀ m, m < w + 1 - r → Ablk' m = Ablk (c + m) := by
    intro m hm
    refine sum_congr rfl (fun ε _ => ?_)
    congr 2; funext i
    simp only [win, Y]
    have hmi : m + (i : ℕ) < w := by omega
    simp only [dig_window hg, hmi, ↓reduceIte, add_assoc]
  show _ = ∑ ε ∈ (univ : Finset (Fin (s + 1))).powerset, (-1 : ℤ) ^ ε.card * Phi g r φ (Y ε)
  rw [hLHS, hRHS, sum_Ico_eq_sum_range, show Btop - c = w + 1 - r by omega]
  symm
  rw [← sum_range_add_sum_Ico _ (show w + 1 - r ≤ w by omega)]
  rw [sum_eq_zero (s := Ico (w + 1 - r) w) (fun m hm => high' m (mem_Ico.1 hm).1), add_zero]
  exact sum_congr rfl (fun m hm => lowY m (mem_range.1 hm))

/-- `e(x) = exp(2πix)`. -/
noncomputable def eC (x : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * x)

/-- `𝒞^{|ε|} z`: complex conjugation applied `|ε|` times. -/
noncomputable def conjPow {n : ℕ} (ε : Finset (Fin n)) (z : ℂ) : ℂ :=
  if ε.card % 2 = 0 then z else (starRingEnd ℂ) z

theorem conjPow_eC {n : ℕ} (ε : Finset (Fin n)) (x : ℝ) :
    conjPow ε (eC x) = eC ((-1 : ℝ) ^ ε.card * x) := by
  unfold conjPow eC
  split_ifs with h
  · rw [Even.neg_one_pow (Nat.even_iff.2 h)]; simp
  · rw [Odd.neg_one_pow (Nat.odd_iff.2 (by omega)), ← Complex.exp_conj]
    congr 1
    simp [Complex.conj_ofReal]
    left; exact Complex.conj_ofReal 2

/-- `∏_ε 𝒞^{|ε|} e(α f(ε)) = e(α ∑_ε (-1)^{|ε|} f(ε))`. -/
theorem prod_conjPow_eC {n : ℕ} (f : Finset (Fin n) → ℤ) (α : ℝ) :
    ∏ ε ∈ (univ : Finset (Fin n)).powerset, conjPow ε (eC (α * f ε))
      = eC (α * ∑ ε ∈ (univ : Finset (Fin n)).powerset, (-1 : ℤ) ^ ε.card * f ε) := by
  rw [prod_congr rfl (fun ε _ => conjPow_eC ε _)]
  unfold eC
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [mul_sum, mul_sum]
  refine sum_congr rfl (fun ε _ => by ring)

/-- `⌊g^w {Z/g^B}⌋ = ⌊Z/g^{B-w}⌋ mod g^w` for `w ≤ B`: the window function `F` of
`lem:overlap` evaluated at `Z/g^B` reads `Φ_r(Y)`. -/
theorem floor_window {g : ℕ} (hg : 2 ≤ g) (Z B w : ℕ) (hw : w ≤ B) :
    ⌊(g : ℝ) ^ w * Int.fract ((Z : ℝ) / (g : ℝ) ^ B)⌋ = ((Z / g ^ (B - w) % g ^ w : ℕ) : ℤ) := by
  have hfr : Int.fract ((Z : ℝ) / (g : ℝ) ^ B) = ((Z % g ^ B : ℕ) : ℝ) / (g : ℝ) ^ B := by
    have := Int.fract_div_natCast_eq_div_natCast_mod (k := ℝ) (m := Z) (n := g ^ B)
    push_cast at this; exact this
  have hsplit : (g : ℝ) ^ B = (g : ℝ) ^ (B - w) * (g : ℝ) ^ w := by
    rw [← pow_add, Nat.sub_add_cancel hw]
  have hg0 : (0 : ℝ) < g := by exact_mod_cast (by omega : 0 < g)
  rw [hfr]
  have e : (g : ℝ) ^ w * (((Z % g ^ B : ℕ) : ℝ) / (g : ℝ) ^ B)
      = ((Z % g ^ B : ℕ) : ℝ) / ((g ^ (B - w) : ℕ) : ℝ) := by
    rw [hsplit]; push_cast; field_simp
  rw [e, Int.floor_div_natCast, Int.floor_natCast, ← Int.natCast_div]
  congr 1
  rw [show g ^ B = g ^ (B - w) * g ^ w by rw [← pow_add, Nat.sub_add_cancel hw],
    Nat.mod_mul_right_div_self]

/-- **Lemma `lem:overlap`, identity (eq:cube)**: under the hypotheses of `cube_cancel`, for every
real `α`, `∏_ε 𝒞^{|ε|} e(αΦ_r(Z_ε)) = ∏_ε 𝒞^{|ε|} F(Z_ε/g^B)` with
`F(x) = e(αΦ_r(⌊g^w {x}⌋))`, `w = B_top - b_2 + 2(r-1)`, `B = B_top + r - 1`. -/
theorem cube_cancel_exp {g r s W Btop : ℕ} (b b' : ℕ → ℕ) (φ : (Fin r → ℕ) → ℤ) (hφ : φ 0 = 0)
    (hg : 2 ≤ g) (hr : 1 ≤ r) (htop : b 2 < Btop)
    (hb' : ∀ j, 2 ≤ j → j ≤ s → b' j + (r - 1) < b j)
    (hs : 2 ≤ s)
    (hi : b' s + (r - 1) ≤ 9 * W)
    (hii : ∀ j, 3 ≤ j → j ≤ s → b' (j - 1) + (r - 1) ≤ b j)
    (Z : Finset (Fin (s + 1)) → ℕ)
    (hZ : ∀ (j : Fin (s + 1)) (ε : Finset (Fin (s + 1))), j ∉ ε → ∀ p,
      Pres W Btop b b' j p → dig g (Z (insert j ε)) p = dig g (Z ε) p) (α : ℝ) :
    ∏ ε ∈ (univ : Finset (Fin (s + 1))).powerset, conjPow ε (eC (α * Phi g r φ (Z ε)))
      = ∏ ε ∈ (univ : Finset (Fin (s + 1))).powerset, conjPow ε (eC (α * Phi g r φ
          (⌊(g : ℝ) ^ (Btop - b 2 + 2 * (r - 1)) *
            Int.fract ((Z ε : ℝ) / (g : ℝ) ^ (Btop + r - 1))⌋).toNat)) := by
  have hb2 : r ≤ b 2 + 1 := by have := hb' 2 le_rfl hs; omega
  have hw : Btop - b 2 + 2 * (r - 1) ≤ Btop + r - 1 := by omega
  have hBw : Btop + r - 1 - (Btop - b 2 + 2 * (r - 1)) = b 2 + 1 - r := by omega
  simp only [floor_window hg _ _ _ hw, Int.toNat_natCast, hBw]
  rw [prod_conjPow_eC, prod_conjPow_eC,
    cube_cancel b b' φ hφ hg hr htop hb' hs hi hii Z hZ]

/-! ## Proposition `prop:bad` (Exceptional moduli): the explicit counts

Throughout, `I' = [A, A + len) ∩ ℤ`, `d = S d'`, `Q = g^B` etc. are arbitrary; nothing about the
base `g ≥ 2` beyond `g^B ∈ ℤ_{>0}` is used, so composite bases are included. -/

/-- `‖x‖ ≤ τ` (distance to the nearest integer). -/
def nz (x τ : ℝ) : Prop := ∃ k : ℤ, |x - k| ≤ τ

theorem nz_mul {x ε : ℝ} (h : nz x ε) (n : ℤ) : nz (n * x) (|n| * ε) := by
  obtain ⟨k, hk⟩ := h
  refine ⟨n * k, ?_⟩
  push_cast
  rw [← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left hk (abs_nonneg _)

theorem nz_mono {x ε ε' : ℝ} (h : nz x ε) (h' : ε ≤ ε') : nz x ε' := by
  obtain ⟨k, hk⟩ := h; exact ⟨k, hk.trans h'⟩

open Classical in
/-- Lemma `lem:count` with `E = [-τ, τ]` (`J = 1`, `μ = 2τ`), combined with `q ≥ Q/(|m|S)` and
`q ≤ Q`: `#{d' ∈ I' : ‖mSd'/Q‖ ≤ τ} ≤ 2τ|I'| + |I'|·|m|S/Q + 2τQ + 1`.
This is the count used in parts (c), (d), (e) of `prop:bad`. -/
theorem count_nz (m : ℤ) (hm : m ≠ 0) (S Q : ℕ) (hS : 1 ≤ S) (hQ : 1 ≤ Q) (A : ℤ) (len : ℕ)
    (τ : ℝ) (hτ : 0 ≤ τ) :
    (({d' ∈ Ico A (A + len) | nz ((m * S * d' : ℝ) / Q) τ} : Finset ℤ).card : ℝ)
      ≤ 2 * τ * len + len * (|m| * S) / Q + 2 * τ * Q + 1 := by
  have hc := count_linear m S Q hQ A len (univ : Finset Unit) (fun _ => -τ) (fun _ => 2 * τ)
    (fun _ _ => by linarith)
  have hsub : ({d' ∈ Ico A (A + len) | nz ((m * S * d' : ℝ) / Q) τ} : Finset ℤ) ⊆
      {d' ∈ Ico A (A + len) | ∃ i ∈ (univ : Finset Unit), ∃ k : ℤ,
        (fun _ => -τ) i ≤ (m * S * d' : ℝ) / Q + k ∧
        (m * S * d' : ℝ) / Q + k ≤ (fun _ => -τ) i + (fun _ => 2 * τ) i} := by
    intro d' hd
    rw [mem_filter] at hd ⊢
    obtain ⟨hI, k, hk⟩ := hd
    refine ⟨hI, (), mem_univ _, -k, ?_, ?_⟩ <;>
    · push_cast; have := abs_le.1 hk; linarith
  have h1 := le_trans (Nat.cast_le.2 (card_le_card hsub)) hc
  simp only [sum_const, card_univ, Fintype.card_unit, one_smul, Nat.cast_one] at h1
  have hq := qOf_pos m S Q hQ
  have hqQ := qOf_le m S Q hQ
  have hge := qOf_mul_ge m S Q hQ hm hS
  set q := qOf m S Q
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hqQR : (q : ℝ) ≤ Q := by exact_mod_cast hqQ
  have hgeR : (Q : ℝ) ≤ q * (|m| * S) := by exact_mod_cast hge
  have hQR : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hlen : (0 : ℝ) ≤ len := Nat.cast_nonneg _
  have e1 : ((len : ℝ) / q + 1) * (q * (2 * τ) + 1)
      = 2 * τ * len + len / q + 2 * τ * q + 1 := by field_simp; ring
  have e2 : (len : ℝ) / q ≤ len * (|m| * S) / Q := by
    rw [div_le_div_iff₀ hqR hQR]; nlinarith
  have e3 : 2 * τ * (q : ℝ) ≤ 2 * τ * Q := by nlinarith
  linarith

/-- The set `{h : 1 ≤ |h| ≤ H}`; it has `2H` elements. -/
def hset (H : ℕ) : Finset ℤ := (Icc (-(H : ℤ)) H).erase 0

theorem card_hset (H : ℕ) : (hset H).card = 2 * H := by
  unfold hset
  rw [card_erase_of_mem (by simp), Int.card_Icc]
  omega

theorem mem_hset {H : ℕ} {h : ℤ} : h ∈ hset H ↔ h ≠ 0 ∧ |h| ≤ H := by
  unfold hset; rw [mem_erase, mem_Icc, abs_le]

/-- Union bound: `#{d' : ∃ x ∈ T, P x d'} ≤ ∑_{x ∈ T} #{d' : P x d'}`. -/
theorem card_filter_exists_le {α : Type*} (T : Finset α) (U : Finset ℤ) (P : α → ℤ → Prop)
    [DecidablePred (fun d' => ∃ x ∈ T, P x d')] [∀ x, DecidablePred (P x)] :
    (({d' ∈ U | ∃ x ∈ T, P x d'} : Finset ℤ).card : ℝ) ≤
      ∑ x ∈ T, (({d' ∈ U | P x d'} : Finset ℤ).card : ℝ) := by
  have hsub : ({d' ∈ U | ∃ x ∈ T, P x d'} : Finset ℤ) ⊆ T.biUnion (fun x => {d' ∈ U | P x d'}) := by
    intro d' hd; rw [mem_filter] at hd
    obtain ⟨hU, x, hx, hP⟩ := hd
    exact mem_biUnion.2 ⟨x, hx, mem_filter.2 ⟨hU, hP⟩⟩
  classical
  exact_mod_cast (card_le_card hsub).trans card_biUnion_le

/-- Union bound, subset form: if every `d' ∈ F` satisfies `d' ∈ U ∧ P x d'` for some `x ∈ T`,
then `#F ≤ ∑_{x ∈ T} #{d' ∈ U : P x d'}`. -/
theorem card_le_sum_of_forall {α : Type*} (F U : Finset ℤ) (T : Finset α) (P : α → ℤ → Prop)
    [∀ x, DecidablePred (P x)] (h : ∀ d' ∈ F, ∃ x ∈ T, d' ∈ U ∧ P x d') :
    (F.card : ℝ) ≤ ∑ x ∈ T, (({d' ∈ U | P x d'} : Finset ℤ).card : ℝ) := by
  have hsub : F ⊆ T.biUnion (fun x => {d' ∈ U | P x d'}) := by
    intro d' hd
    obtain ⟨x, hx, hU, hP⟩ := h d' hd
    exact mem_biUnion.2 ⟨x, hx, mem_filter.2 ⟨hU, hP⟩⟩
  classical
  exact_mod_cast (card_le_card hsub).trans card_biUnion_le

open Classical in
/-- Union of near-zero counts over a family of multipliers `m x`, `x ∈ T`, all nonzero with
`|m x| ≤ Mx`. -/
theorem count_nz_union {α : Type*} (T : Finset α) (mf : α → ℤ) (Mx : ℝ)
    (hmf : ∀ x ∈ T, mf x ≠ 0 ∧ (|mf x| : ℝ) ≤ Mx) (S Q : ℕ) (hS : 1 ≤ S) (hQ : 1 ≤ Q)
    (A : ℤ) (len : ℕ) (τ : ℝ) (hτ : 0 ≤ τ) :
    (({d' ∈ Ico A (A + len) | ∃ x ∈ T, nz ((mf x * S * d' : ℝ) / Q) τ} : Finset ℤ).card : ℝ)
      ≤ T.card * (2 * τ * len + len * (Mx * S) / Q + 2 * τ * Q + 1) := by
  refine (card_filter_exists_le T _ _).trans ?_
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum (fun x hx => (count_nz _ (hmf x hx).1 S Q hS hQ A len τ hτ).trans ?_)
  have hQR : (0 : ℝ) < Q := by exact_mod_cast hQ
  have : (len : ℝ) * (|(mf x : ℝ)| * S) / Q ≤ len * (Mx * S) / Q := by
    gcongr
    exact_mod_cast (hmf x hx).2
  push_cast at this ⊢
  linarith

open Classical in
/-- **Proposition `prop:bad` (c)**, explicit form. Paper: D12 §4, Proposition `prop:bad`(c).
The number of `d' ∈ I'` with `d = Sd'` `0`-bad, i.e. `‖h g^{9W} d / g^B‖ ≤ τ` for some
`1 ≤ |h| ≤ H` (`H = H_cut`), is at most `2H(2τ|I'| + |I'| H g^{9W} S / g^B + 2τ g^B + 1)`.
Covered: the explicit count, every `g ≥ 2`. Not covered: the conversion into the power
`X^{-0.12δ}` with the parameters of §4.1 (checked by hand in the report). -/
theorem prop_bad_c (g B W H S : ℕ) (hg : 2 ≤ g) (hS : 1 ≤ S) (A : ℤ) (len : ℕ)
    (τ : ℝ) (hτ : 0 ≤ τ) :
    (({d' ∈ Ico A (A + len) | ∃ h ∈ hset H,
        nz (((h * (g : ℤ) ^ (9 * W) : ℤ) : ℝ) * S * d' / (g ^ B : ℕ)) τ} : Finset ℤ).card : ℝ)
      ≤ 2 * H * (2 * τ * len + len * ((H * g ^ (9 * W)) * S) / (g ^ B : ℕ)
          + 2 * τ * (g ^ B : ℕ) + 1) := by
  have hgp : (0 : ℝ) < g := by exact_mod_cast (by omega : 0 < g)
  have := count_nz_union (hset H) (fun h => h * (g : ℤ) ^ (9 * W)) (H * g ^ (9 * W))
    (fun h hh => by
      rw [mem_hset] at hh
      refine ⟨mul_ne_zero hh.1 (pow_ne_zero _ (by exact_mod_cast (by omega : g ≠ 0))), ?_⟩
      push_cast
      rw [abs_mul, abs_pow, abs_of_pos hgp]
      gcongr
      exact_mod_cast hh.2)
    S (g ^ B) hS (Nat.one_le_pow _ _ (by omega)) A len τ hτ
  rw [card_hset] at this
  refine this.trans (le_of_eq ?_)
  push_cast; ring

open Classical in
/-- **Proposition `prop:bad` (d)**, explicit form. Paper: D12 §4, Proposition `prop:bad`(d).
Equidistribution-bad (`‖hd/g^B‖ ≤ τ'` for some `1 ≤ |h| ≤ H`, with `τ' = X^{-19δ}`):
at most `2H(2τ'|I'| + |I'| H S/g^B + 2τ' g^B + 1)` values of `d' ∈ I'`. -/
theorem prop_bad_d (g B H S : ℕ) (hg : 2 ≤ g) (hS : 1 ≤ S) (A : ℤ) (len : ℕ)
    (τ : ℝ) (hτ : 0 ≤ τ) :
    (({d' ∈ Ico A (A + len) | ∃ h ∈ hset H,
        nz ((h : ℝ) * S * d' / (g ^ B : ℕ)) τ} : Finset ℤ).card : ℝ)
      ≤ 2 * H * (2 * τ * len + len * (H * S) / (g ^ B : ℕ) + 2 * τ * (g ^ B : ℕ) + 1) := by
  have := count_nz_union (hset H) (fun h => h) H
    (fun h hh => by rw [mem_hset] at hh; exact ⟨hh.1, by exact_mod_cast hh.2⟩)
    S (g ^ B) hS (Nat.one_le_pow _ _ (by omega)) A len τ hτ
  rw [card_hset] at this
  refine this.trans (le_of_eq ?_)
  push_cast; ring

open Classical in
/-- **Proposition `prop:bad` (e)**, explicit form. Paper: D12 §4, Proposition `prop:bad`(e).
Carry-bad (`‖hd/g^{b'_j}‖ ≤ τ'` for some `1 ≤ h ≤ H_co` and `2 ≤ j ≤ s`, `τ' = X^{-19.8δ}`):
at most `∑_{j=2}^{s} H_co(2τ'|I'| + |I'| H_co S / g^{b'_j} + 2τ' g^{b'_j} + 1)` values. -/
theorem prop_bad_e (g Hco S s : ℕ) (b' : ℕ → ℕ) (hg : 2 ≤ g) (hS : 1 ≤ S) (A : ℤ) (len : ℕ)
    (τ : ℝ) (hτ : 0 ≤ τ) :
    (({d' ∈ Ico A (A + len) | ∃ j ∈ Icc 2 s, ∃ h ∈ Icc (1 : ℤ) Hco,
        nz ((h : ℝ) * S * d' / (g ^ b' j : ℕ)) τ} : Finset ℤ).card : ℝ)
      ≤ ∑ j ∈ Icc 2 s, (Hco : ℝ) * (2 * τ * len + len * (Hco * S) / (g ^ b' j : ℕ)
          + 2 * τ * (g ^ b' j : ℕ) + 1) := by
  refine (card_filter_exists_le (Icc 2 s) (Ico A (A + len)) (fun j d' => ∃ h ∈ Icc (1 : ℤ) Hco,
    nz ((h : ℝ) * S * d' / (g ^ b' j : ℕ)) τ)).trans (sum_le_sum (fun j _ => ?_))
  have := count_nz_union (Icc (1 : ℤ) Hco) (fun h => h) Hco
    (fun h hh => by
      rw [mem_Icc] at hh
      refine ⟨by omega, ?_⟩
      rw [abs_of_pos (show (0 : ℝ) < h by exact_mod_cast (by omega : (0:ℤ) < h))]; exact_mod_cast hh.2)
    S (g ^ b' j) hS (Nat.one_le_pow _ _ (by omega)) A len τ hτ
  rw [Int.card_Icc, show ((Hco : ℤ) + 1 - 1).toNat = Hco by omega] at this
  refine this.trans (le_of_eq ?_)
  push_cast; ring

open Classical in
/-- The two-scale count in the proof of `prop:bad`(a): for an integer `P ≥ 1`,
`#{d' ∈ I' : ‖u‖ ≤ τ, ‖P u‖ ≤ η}` (`u = mSd'/Q`) is at most
`|I'| μ + |I'| J |m| S / Q + Q μ + J`, with `J = 2Pτ + 2η + 1` and `μ = 2ηJ/P`.
(The set of such `u` mod 1 lies in `J` intervals `[(n - η)/P, (n + η)/P]`, `|n| ≤ Pτ + η`;
then Lemma `lem:count` with `q ≥ Q/(|m|S)`, `q ≤ Q`.) -/
theorem count_two_scale (m : ℤ) (hm : m ≠ 0) (S Q : ℕ) (hS : 1 ≤ S) (hQ : 1 ≤ Q) (A : ℤ)
    (len : ℕ) (P : ℕ) (hP : 1 ≤ P) (τ η : ℝ) (hτ : 0 ≤ τ) (hη : 0 ≤ η) :
    (({d' ∈ Ico A (A + len) | nz ((m * S * d' : ℝ) / Q) τ ∧
        nz (P * ((m * S * d' : ℝ) / Q)) η} : Finset ℤ).card : ℝ)
      ≤ len * (2 * η * (2 * P * τ + 2 * η + 1) / P)
        + len * (2 * P * τ + 2 * η + 1) * (|m| * S) / Q
        + Q * (2 * η * (2 * P * τ + 2 * η + 1) / P) + (2 * P * τ + 2 * η + 1) := by
  have hPR : (1 : ℝ) ≤ P := by exact_mod_cast hP
  have hP0 : (0 : ℝ) < P := by linarith
  set N0 : ℤ := ⌊(P : ℝ) * τ + η⌋ with hN0
  have hN0nn : 0 ≤ N0 := Int.floor_nonneg.2 (by positivity)
  let I : Finset ℤ := Icc (-N0) N0
  have hc := count_linear m S Q hQ A len I (fun n => ((n : ℝ) - η) / P) (fun _ => 2 * η / P)
    (fun _ _ => by positivity)
  have hsub : ({d' ∈ Ico A (A + len) | nz ((m * S * d' : ℝ) / Q) τ ∧
        nz (P * ((m * S * d' : ℝ) / Q)) η} : Finset ℤ) ⊆
      {d' ∈ Ico A (A + len) | ∃ i ∈ I, ∃ k : ℤ,
        (fun n : ℤ => ((n : ℝ) - η) / P) i ≤ (m * S * d' : ℝ) / Q + k ∧
        (m * S * d' : ℝ) / Q + k ≤ (fun n : ℤ => ((n : ℝ) - η) / P) i + (fun _ => 2 * η / P) i} := by
    intro d' hd
    rw [mem_filter] at hd ⊢
    obtain ⟨hI, ⟨k1, hk1⟩, ⟨k2, hk2⟩⟩ := hd
    set x : ℝ := (m * S * d' : ℝ) / Q
    refine ⟨hI, k2 - P * k1, ?_, -k1, ?_, ?_⟩
    · have h1 := abs_le.1 hk1; have h2 := abs_le.1 hk2
      simp only [I, mem_Icc]
      constructor
      · rw [hN0, neg_le, Int.le_floor]; push_cast; nlinarith
      · rw [hN0, Int.le_floor]; push_cast; nlinarith
    · have h2 := abs_le.1 hk2
      push_cast
      rw [div_le_iff₀ hP0]; nlinarith
    · have h2 := abs_le.1 hk2
      push_cast
      rw [← add_div, le_div_iff₀ hP0]; nlinarith
  have h1 := le_trans (Nat.cast_le.2 (card_le_card hsub)) hc
  simp only [sum_const, nsmul_eq_mul] at h1
  have hcard : ((I.card : ℕ) : ℝ) ≤ 2 * P * τ + 2 * η + 1 := by
    simp only [I, Int.card_Icc]
    have : ((N0 + 1 - -N0).toNat : ℝ) = ((2 * N0 + 1 : ℤ) : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]; ring_nf
    rw [this]; push_cast
    have := Int.floor_le ((P : ℝ) * τ + η)
    rw [← hN0] at this; linarith
  have hq := qOf_pos m S Q hQ
  have hqQ := qOf_le m S Q hQ
  have hge := qOf_mul_ge m S Q hQ hm hS
  set q := qOf m S Q
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hqQR : (q : ℝ) ≤ Q := by exact_mod_cast hqQ
  have hgeR : (Q : ℝ) ≤ q * (|m| * S) := by exact_mod_cast hge
  have hQR : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hlen : (0 : ℝ) ≤ len := Nat.cast_nonneg _
  set c : ℝ := ((I.card : ℕ) : ℝ)
  set J : ℝ := 2 * P * τ + 2 * η + 1
  have hc0 : 0 ≤ c := Nat.cast_nonneg _
  have e1 : ((len : ℝ) / q + 1) * (q * (c * (2 * η / P)) + c)
      = len * (2 * η * c / P) + len * c / q + q * (2 * η * c / P) + c := by field_simp; ring
  have hinv : (1 : ℝ) / q ≤ (|m| * S) / Q := by
    rw [div_le_div_iff₀ hqR hQR]; linarith
  have e2 : (len : ℝ) * c / q ≤ len * J * (|m| * S) / Q := by
    have : (len : ℝ) * c / q = len * c * (1 / q) := by ring
    rw [this, mul_div_assoc]
    have hmS : 0 ≤ (|m| * S : ℝ) / Q := by positivity
    calc (len : ℝ) * c * (1 / q) ≤ len * J * (1 / q) := by gcongr
      _ ≤ len * J * ((|m| * S) / Q) := by
          have : 0 ≤ (len : ℝ) * J := mul_nonneg hlen (by linarith)
          exact mul_le_mul_of_nonneg_left hinv this
  have e3 : (len : ℝ) * (2 * η * c / P) ≤ len * (2 * η * J / P) := by gcongr
  have e4 : (q : ℝ) * (2 * η * c / P) ≤ Q * (2 * η * J / P) := by
    have : 0 ≤ 2 * η * c / P := by positivity
    calc (q : ℝ) * (2 * η * c / P) ≤ Q * (2 * η * c / P) := by gcongr
      _ ≤ Q * (2 * η * J / P) := by gcongr
  rw [e1] at h1
  linarith

open Classical in
/-- **Proposition `prop:bad` (a)**, explicit form, for one `j`.
Paper: D12 §4, Proposition `prop:bad`(a). With `e = B - b_j ≥ 0`, `η = H/g^W`
(`H = H_cut = g^{2ρ}` in the paper, so `η = g^{2ρ - W}`): the number of `d' ∈ I'` such that `d = Sd'`
is `j`-bad (some `K ∈ [1, g^W]` with `‖Kd/g^{b_j}‖ ≤ g^{-W}` and `1 ≤ |h| ≤ H` with
`‖hKd/g^B‖ ≤ τ`) is at most
`2H g^W (|I'|μ + |I'| J g^W H S / g^B + g^B μ + J)`, `J = 2g^eτ + 2η + 1`, `μ = 2ηJ/g^e`.
Covered: the explicit count for every `g ≥ 2`. Not covered: the conversion to
`≪ X^{-0.089δ}|I'|` (checked by hand in the report). -/
theorem prop_bad_a (g B bj W H S : ℕ) (hg : 2 ≤ g) (hS : 1 ≤ S) (hB : bj ≤ B) (A : ℤ)
    (len : ℕ) (τ : ℝ) (hτ : 0 ≤ τ) :
    (({d' ∈ Ico A (A + len) | ∃ K ∈ Icc (1 : ℤ) (g ^ W),
        nz ((K : ℝ) * S * d' / (g ^ bj : ℕ)) (1 / (g ^ W : ℕ)) ∧
        ∃ h ∈ hset H, nz (((h * K : ℤ) : ℝ) * S * d' / (g ^ B : ℕ)) τ} : Finset ℤ).card : ℝ)
      ≤ 2 * H * (g ^ W : ℕ) *
        (len * (2 * (H / (g ^ W : ℕ)) * (2 * (g ^ (B - bj) : ℕ) * τ + 2 * (H / (g ^ W : ℕ)) + 1)
            / (g ^ (B - bj) : ℕ))
        + len * (2 * (g ^ (B - bj) : ℕ) * τ + 2 * (H / (g ^ W : ℕ)) + 1)
            * (((g ^ W : ℕ) * H) * S) / (g ^ B : ℕ)
        + (g ^ B : ℕ) * (2 * (H / (g ^ W : ℕ)) * (2 * (g ^ (B - bj) : ℕ) * τ
            + 2 * (H / (g ^ W : ℕ)) + 1) / (g ^ (B - bj) : ℕ))
        + (2 * (g ^ (B - bj) : ℕ) * τ + 2 * (H / (g ^ W : ℕ)) + 1)) := by
  set P : ℕ := g ^ (B - bj)
  set η : ℝ := H / (g ^ W : ℕ)
  have hgW : (0 : ℝ) < (g ^ W : ℕ) := by exact_mod_cast Nat.pow_pos (by omega)
  have hη : 0 ≤ η := by positivity
  have hP : 1 ≤ P := Nat.one_le_pow _ _ (by omega)
  have hQ : 1 ≤ g ^ B := Nat.one_le_pow _ _ (by omega)
  have hPQ : ((g ^ B : ℕ) : ℝ) = (P : ℝ) * (g ^ bj : ℕ) := by
    simp only [P]; push_cast; rw [← pow_add, Nat.sub_add_cancel hB]
  have hbj : (0 : ℝ) < (g ^ bj : ℕ) := by exact_mod_cast Nat.pow_pos (by omega)
  -- reduce to pairs
  have hsub : ({d' ∈ Ico A (A + len) | ∃ K ∈ Icc (1 : ℤ) (g ^ W),
        nz ((K : ℝ) * S * d' / (g ^ bj : ℕ)) (1 / (g ^ W : ℕ)) ∧
        ∃ h ∈ hset H, nz (((h * K : ℤ) : ℝ) * S * d' / (g ^ B : ℕ)) τ} : Finset ℤ) ⊆
      {d' ∈ Ico A (A + len) | ∃ x ∈ Icc (1 : ℤ) (g ^ W) ×ˢ hset H,
        nz (((x.2 * x.1 : ℤ) : ℝ) * S * d' / (g ^ B : ℕ)) τ ∧
        nz (P * (((x.2 * x.1 : ℤ) : ℝ) * S * d' / (g ^ B : ℕ))) η} := by
    intro d' hd
    rw [mem_filter] at hd ⊢
    obtain ⟨hI, K, hK, hK1, h, hh, hh1⟩ := hd
    refine ⟨hI, (K, h), mem_product.2 ⟨hK, hh⟩, hh1, ?_⟩
    have e : (P : ℝ) * (((h * K : ℤ) : ℝ) * S * d' / (g ^ B : ℕ))
        = h * ((K : ℝ) * S * d' / (g ^ bj : ℕ)) := by
      rw [hPQ]; push_cast; field_simp
    simp only
    rw [e]
    refine nz_mono (nz_mul hK1 h) ?_
    rw [mem_hset] at hh
    have : ((|h| : ℤ) : ℝ) ≤ H := by exact_mod_cast hh.2
    calc ((|h| : ℤ) : ℝ) * (1 / (g ^ W : ℕ)) ≤ H * (1 / (g ^ W : ℕ)) := by gcongr
      _ = η := by simp [η, div_eq_mul_inv]
  refine (Nat.cast_le.2 (card_le_card hsub)).trans ((card_filter_exists_le _ _ _).trans ?_)
  have hcardT : (((Icc (1 : ℤ) (g ^ W) ×ˢ hset H).card : ℕ) : ℝ) = 2 * H * (g ^ W : ℕ) := by
    rw [card_product, card_hset, Int.card_Icc]
    rw [add_sub_cancel_right, ← Nat.cast_pow, Int.toNat_natCast]
    push_cast; ring
  rw [← hcardT, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum (fun x hx => ?_)
  rw [mem_product, mem_Icc, mem_hset] at hx
  have hm : x.2 * x.1 ≠ 0 := mul_ne_zero hx.2.1 (by omega)
  refine (count_two_scale (x.2 * x.1) hm S (g ^ B) hS hQ A len P hP τ η hτ hη).trans ?_
  have habs : (|((x.2 * x.1 : ℤ) : ℝ)|) ≤ (g ^ W : ℕ) * H := by
    rw [← Int.cast_abs, abs_mul, abs_of_pos (show (0 : ℤ) < x.1 by omega)]
    have h2 : |(x.2 : ℝ)| ≤ H := by rw [← Int.cast_abs]; exact_mod_cast hx.2.2
    have h1 : (x.1 : ℝ) ≤ (g ^ W : ℕ) := by exact_mod_cast hx.1.2
    have h1' : (0 : ℝ) ≤ x.1 := by exact_mod_cast (show (0 : ℤ) ≤ x.1 by omega)
    push_cast
    calc |(x.2 : ℝ)| * x.1 ≤ H * (g : ℝ) ^ W := by
          push_cast at h1 ⊢; exact mul_le_mul h2 h1 h1' (Nat.cast_nonneg _)
      _ = (g : ℝ) ^ W * H := by ring
  have hJ : 0 ≤ (2 * (P : ℝ) * τ + 2 * η + 1) := by positivity
  have : (len : ℝ) * (2 * P * τ + 2 * η + 1) * (|((x.2 * x.1 : ℤ) : ℝ)| * S) / (g ^ B : ℕ)
      ≤ len * (2 * P * τ + 2 * η + 1) * (((g ^ W : ℕ) * H) * S) / (g ^ B : ℕ) := by
    gcongr
  push_cast at this ⊢
  linarith

open Classical in
/-- The direct count in the proof of `prop:bad`(b), for fixed `K` and `p`: if every `d' ∈ I'`
has `D' < Sd' ≤ 2D'`, `Δ < D'` and `Δ ≤ M`, then
`#{d' ∈ I' : ∃ n ∈ ℤ, |KSd' - nM| ≤ Δ} ≤ (2KD'/M + 1)(2Δ/(KS) + 1)`
(`n ≥ 1` and `n ≤ 2KD'/M + 1`; for each `n` the `d'` lie in an interval of length `2Δ/(KS)`). -/
theorem count_near_multiple (K S : ℕ) (hK : 1 ≤ K) (hS : 1 ≤ S) (M Δ D' : ℝ) (hM : 0 < M)
    (hΔ0 : 0 ≤ Δ) (hΔD : Δ < D') (hΔM : Δ ≤ M) (U : Finset ℤ)
    (hU : ∀ d' ∈ U, D' < S * d' ∧ (S * d' : ℝ) ≤ 2 * D') :
    (({d' ∈ U | ∃ n : ℤ, |(K * S * d' : ℝ) - n * M| ≤ Δ} : Finset ℤ).card : ℝ)
      ≤ (2 * K * D' / M + 1) * (2 * Δ / (K * S) + 1) := by
  have hKR : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hSR : (1 : ℝ) ≤ S := by exact_mod_cast hS
  have hKS : (0 : ℝ) < K * S := by positivity
  set L := 2 * K * D' / M
  have hD' : 0 < D' := lt_of_le_of_lt hΔ0 hΔD
  have hL : 0 ≤ L := by positivity
  let fib : ℤ → Finset ℤ := fun n =>
    Icc ⌈(n * M - Δ) / (K * S)⌉ ⌊(n * M - Δ) / (K * S) + 2 * Δ / (K * S)⌋
  have hsub : ({d' ∈ U | ∃ n : ℤ, |(K * S * d' : ℝ) - n * M| ≤ Δ} : Finset ℤ) ⊆
      (Icc ⌈(1 : ℝ)⌉ ⌊(1 : ℝ) + L⌋).biUnion fib := by
    intro d' hd
    rw [mem_filter] at hd
    obtain ⟨hdU, n, hn⟩ := hd
    obtain ⟨h1, h2⟩ := hU d' hdU
    have hn' := abs_le.1 hn
    have hKSd : (S * d' : ℝ) ≤ K * S * d' := by
      have : (0 : ℝ) ≤ S * d' := by linarith
      nlinarith
    rw [mem_biUnion]
    refine ⟨n, ?_, ?_⟩
    · rw [mem_Icc]; constructor
      · rw [Int.ceil_le]
        have : (0 : ℝ) < n * M := by linarith
        have : (0 : ℝ) < n := by
          by_contra hc; push Not at hc; nlinarith
        have : (0 : ℤ) < n := by exact_mod_cast this
        have : (1 : ℝ) ≤ n := by exact_mod_cast this
        linarith
      · rw [Int.le_floor]
        have hnM : (n : ℝ) * M ≤ 2 * K * D' + M := by
          have : (K * S * d' : ℝ) ≤ 2 * K * D' := by
            have := mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ K)
            linarith
          linarith
        have : (n : ℝ) ≤ L + 1 := by
          rw [show L + 1 = (2 * K * D' + M) / M by simp only [L]; rw [add_div, div_self hM.ne']]
          rw [le_div_iff₀ hM]; linarith
        linarith
    · simp only [fib, mem_Icc]; constructor
      · rw [Int.ceil_le, div_le_iff₀ hKS]; linarith
      · rw [Int.le_floor, ← add_div, le_div_iff₀ hKS]; linarith
  calc _ ≤ (((Icc ⌈(1 : ℝ)⌉ ⌊(1 : ℝ) + L⌋).biUnion fib).card : ℝ) := by
        exact_mod_cast card_le_card hsub
    _ ≤ ∑ n ∈ Icc ⌈(1 : ℝ)⌉ ⌊(1 : ℝ) + L⌋, ((fib n).card : ℝ) := by
        exact_mod_cast card_biUnion_le
    _ ≤ ∑ n ∈ Icc ⌈(1 : ℝ)⌉ ⌊(1 : ℝ) + L⌋, (2 * Δ / (K * S) + 1) :=
        sum_le_sum (fun n _ => card_int_in_real_interval _ _ (by positivity))
    _ = ((Icc ⌈(1 : ℝ)⌉ ⌊(1 : ℝ) + L⌋).card : ℝ) * (2 * Δ / (K * S) + 1) := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ (L + 1) * (2 * Δ / (K * S) + 1) := by
        gcongr
        exact card_int_in_real_interval _ _ hL

open Classical in
/-- **Proposition `prop:bad` (b)**, explicit form. Paper: D12 §4, Proposition `prop:bad`(b).
With `Δ = g^{b_2}/g^W` (`= g^{b_2 - W}`) and `M_p = p^{e_p t} g^{b_2}` (`e_p = v_p(g)`), if every
`d' ∈ I'` has `D' < Sd' ≤ 2D'` and `Δ < D'`, the number of `d' ∈ I'` with `d = Sd'` `2`-bad
(some `K ∈ [1, g^W]`, prime `p ∣ g`, `n ∈ ℤ` with `|Kd - nM_p| ≤ Δ`) is at most
`∑_{p ∣ g} ∑_{K=1}^{g^W} (2KD'/M_p + 1)(2Δ/(KS) + 1)`, which is the paper's displayed bound
summed over `K` and `p`. Covered for every `g ≥ 2` (composite included). Not covered: the final
evaluation of the `K`-sum (harmonic sum) and the conversion to `8ω(g)2^{-t} + O(X^{-0.9δ})`;
the key inequality `p^{e_p t} ≥ 2^t` is `prime_pow_factorization_ge`. -/
theorem prop_bad_b (g W b2 t S : ℕ) (hg : 2 ≤ g) (hS : 1 ≤ S) (D' : ℝ) (U : Finset ℤ)
    (hU : ∀ d' ∈ U, D' < S * d' ∧ (S * d' : ℝ) ≤ 2 * D')
    (hΔD : (g : ℝ) ^ b2 / (g : ℝ) ^ W < D') :
    (({d' ∈ U | ∃ p ∈ g.primeFactors, ∃ K ∈ Icc 1 (g ^ W), ∃ n : ℤ,
        |(K * (S * d') : ℝ) - n * ((p : ℝ) ^ (g.factorization p * t) * (g : ℝ) ^ b2)|
          ≤ (g : ℝ) ^ b2 / (g : ℝ) ^ W} : Finset ℤ).card : ℝ)
      ≤ ∑ p ∈ g.primeFactors, ∑ K ∈ Icc 1 (g ^ W),
          (2 * K * D' / ((p : ℝ) ^ (g.factorization p * t) * (g : ℝ) ^ b2) + 1)
            * (2 * ((g : ℝ) ^ b2 / (g : ℝ) ^ W) / (K * S) + 1) := by
  have hgR : (1 : ℝ) ≤ g := by exact_mod_cast (by omega : 1 ≤ g)
  refine (card_le_sum_of_forall _ U g.primeFactors (fun p d' => ∃ K ∈ Icc 1 (g ^ W), ∃ n : ℤ,
        |(K * (S * d') : ℝ) - n * ((p : ℝ) ^ (g.factorization p * t) * (g : ℝ) ^ b2)|
          ≤ (g : ℝ) ^ b2 / (g : ℝ) ^ W) (fun d' hd => by
      simp only [Finset.mem_filter] at hd; obtain ⟨hU, p, hp, hP⟩ := hd; exact ⟨p, hp, hU, hP⟩)).trans
    (sum_le_sum (fun p hp => ?_))
  refine (card_le_sum_of_forall _ U (Icc 1 (g ^ W)) (fun K d' => ∃ n : ℤ,
        |(K * (S * d') : ℝ) - n * ((p : ℝ) ^ (g.factorization p * t) * (g : ℝ) ^ b2)|
          ≤ (g : ℝ) ^ b2 / (g : ℝ) ^ W) (fun d' hd => by
      simp only [Finset.mem_filter] at hd; obtain ⟨hU, K, hK, hP⟩ := hd; exact ⟨K, hK, hU, hP⟩)).trans
    (sum_le_sum (fun K hK => ?_))
  rw [mem_Icc] at hK
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le
  have hpow : (1 : ℝ) ≤ (p : ℝ) ^ (g.factorization p * t) := one_le_pow₀ hp1
  have hgb : (1 : ℝ) ≤ (g : ℝ) ^ b2 := one_le_pow₀ hgR
  have hgW : (1 : ℝ) ≤ (g : ℝ) ^ W := one_le_pow₀ hgR
  have hM : (0 : ℝ) < (p : ℝ) ^ (g.factorization p * t) * (g : ℝ) ^ b2 := by positivity
  have hΔM : (g : ℝ) ^ b2 / (g : ℝ) ^ W ≤ (p : ℝ) ^ (g.factorization p * t) * (g : ℝ) ^ b2 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have := count_near_multiple K S hK.1 hS _ _ D' hM (by positivity) hΔD hΔM U hU
  refine le_trans (le_of_eq ?_) this
  congr 3
  ext d'
  constructor <;> rintro ⟨n, hn⟩ <;> exact ⟨n, by convert hn using 3; ring⟩

/-- `p^{v_p(g) t} ≥ 2^t` for a prime `p ∣ g` (used in `prop:bad`(b)). -/
theorem prime_pow_factorization_ge (g t p : ℕ) (hp : p ∈ g.primeFactors) :
    2 ^ t ≤ p ^ (g.factorization p * t) := by
  have hpp := Nat.prime_of_mem_primeFactors hp
  have h1 : 1 ≤ g.factorization p := by
    have := (Nat.mem_primeFactors.1 hp)
    exact (hpp.dvd_iff_one_le_factorization this.2.2).1 this.2.1
  calc 2 ^ t ≤ p ^ t := Nat.pow_le_pow_left hpp.two_le t
    _ ≤ p ^ (g.factorization p * t) :=
        Nat.pow_le_pow_right hpp.pos (Nat.le_mul_of_pos_left t h1)

/-! ## §8.5, Lemma `lem:tr`: Thue–Morse times Rudin–Shapiro

`s_2 = Φ` with `g = 2, r = 1, φ(x_0) = x_0`; `u_11 = Φ` with `g = r = 2, φ(x_0, x_1) = x_0 x_1`;
`u_10 = Φ` with `g = r = 2, φ(x_0, x_1) = x_0(1 - x_1)`. -/

/-- Binary digit sum `s_2`. -/
def s2 (n : ℕ) : ℤ := Phi 2 1 (fun x => (x 0 : ℤ)) n
/-- `u_11(n)`: number of (overlapping) blocks `11`; `r(n) = (-1)^{u_11(n)}`. -/
def u11 (n : ℕ) : ℤ := Phi 2 2 (fun x => (x 0 : ℤ) * x 1) n
/-- `u_10(n) = ∑_m ε_m(n)(1 - ε_{m+1}(n))`. -/
def u10 (n : ℕ) : ℤ := Phi 2 2 (fun x => (x 0 : ℤ) * (1 - x 1)) n

/-- **`u_10 = s_2 - u_11`** for every `n` (D12 §8.5). -/
theorem u10_eq (n : ℕ) : u10 n = s2 n - u11 n := by
  unfold u10 s2 u11 Phi
  rw [← sum_sub_distrib]
  refine sum_congr rfl (fun m _ => ?_)
  simp [win]; ring

/-- **`TM(n) r(n) = (-1)^{u_10(n)}`** for every `n`, with `TM(n) = (-1)^{s_2(n)}`,
`r(n) = (-1)^{u_11(n)}` (D12 §8.5). -/
theorem TM_mul_RS (n : ℕ) :
    (-1 : ℝ) ^ (s2 n) * (-1 : ℝ) ^ (u11 n) = (-1 : ℝ) ^ (u10 n) := by
  rw [← zpow_add₀ (by norm_num), u10_eq,
    show s2 n + u11 n = (s2 n - u11 n) + 2 * u11 n by ring, zpow_add₀ (by norm_num),
    zpow_mul]
  norm_num

theorem dig2_two_pow_add_low {k u i : ℕ} (hi : i < k) : dig 2 (2 ^ k + u) i = dig 2 u i := by
  have := dig_add_mul_pow_low (g := 2) (by norm_num) 1 u hi
  simpa using this

theorem dig2_two_pow_add_k {k u : ℕ} (hu : u < 2 ^ k) : dig 2 (2 ^ k + u) k = 1 := by
  unfold dig
  rw [show 2 ^ k + u = 2 ^ k * 1 + u by ring, Nat.mul_add_div (by positivity),
    Nat.div_eq_of_lt hu]

theorem dig2_two_pow_add_succ {k u : ℕ} (hu : u < 2 ^ k) : dig 2 (2 ^ k + u) (k + 1) = 0 :=
  dig_eq_zero_of_lt (by rw [pow_succ]; omega)

/-- **The recursion in the proof of `lem:tr`**: for `k ≥ 1` and `0 ≤ u < 2^k`,
`u_10(2^k + u) = u_10(u) + 1 - ε_{k-1}(u)`. -/
theorem u10_two_pow_add {k u : ℕ} (hk : 1 ≤ k) (hu : u < 2 ^ k) :
    u10 (2 ^ k + u) = u10 u + 1 - dig 2 u (k - 1) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hφ : (fun x : Fin 2 → ℕ => (x 0 : ℤ) * (1 - x 1)) 0 = 0 := by simp
  have h1 : 2 ^ (j + 1) + u < 2 ^ (j + 3) := by
    have e : (2 : ℕ) ^ (j + 3) = 4 * 2 ^ (j + 1) := by ring
    omega
  have h2 : u < 2 ^ (j + 3) := lt_of_lt_of_le hu (Nat.pow_le_pow_right (by norm_num) (by omega))
  unfold u10
  rw [Phi_eq_sum_range _ hφ le_rfl h1, Phi_eq_sum_range _ hφ le_rfl h2]
  simp only [sum_range_succ, show j + 1 - 1 = j by omega]
  have hlow : ∑ m ∈ range j, (fun x : Fin 2 → ℕ => (x 0 : ℤ) * (1 - x 1)) (win 2 2 (2 ^ (j + 1) + u) m)
      = ∑ m ∈ range j, (fun x : Fin 2 → ℕ => (x 0 : ℤ) * (1 - x 1)) (win 2 2 u m) := by
    refine sum_congr rfl (fun m hm => ?_)
    rw [mem_range] at hm
    have : win 2 2 (2 ^ (j + 1) + u) m = win 2 2 u m := by
      funext i
      exact dig2_two_pow_add_low (by omega)
    rw [this]
  rw [hlow]
  have huj1 : dig 2 u (j + 1) = 0 := dig_eq_zero_of_lt hu
  have huj2 : dig 2 u (j + 1 + 1) = 0 := dig_eq_zero_of_lt (lt_of_lt_of_le hu
    (Nat.pow_le_pow_right (by norm_num) (by omega)))
  have huj3 : dig 2 u (j + 2 + 1) = 0 := dig_eq_zero_of_lt (lt_of_lt_of_le hu
    (Nat.pow_le_pow_right (by norm_num) (by omega)))
  have hA := dig2_two_pow_add_low (k := j + 1) (u := u) (show j < j + 1 by omega)
  have hB := dig2_two_pow_add_k hu
  have hC := dig2_two_pow_add_succ hu
  have hD : dig 2 (2 ^ (j + 1) + u) (j + 2 + 1) = 0 :=
    dig_eq_zero_of_lt (by have e : (2 : ℕ) ^ (j + 2 + 1) = 4 * 2 ^ (j + 1) := by ring
                          omega)
  simp only [win, Fin.val_zero, Fin.val_one, add_zero]
  rw [hA, hB, show j + 1 + 1 = j + 2 by ring] at *
  rw [show j + 2 = j + 1 + 1 by ring, hC, huj1, huj2, show j + 1 + 1 + 1 = j + 2 + 1 by ring, hD,
    huj3]
  push_cast; ring

/-- Consequence: with `χ = TM · r = (-1)^{u_10}`, `χ(2^k + u) = -(-1)^{ε_{k-1}(u)} χ(u)`
for `k ≥ 1`, `u < 2^k` (the sign recursion in the proof of `lem:tr`). -/
theorem chi_two_pow_add {k u : ℕ} (hk : 1 ≤ k) (hu : u < 2 ^ k) :
    (-1 : ℝ) ^ (u10 (2 ^ k + u)) = -((-1 : ℝ) ^ (dig 2 u (k - 1))) * (-1 : ℝ) ^ (u10 u) := by
  rw [u10_two_pow_add hk hu]
  have hd : dig 2 u (k - 1) = 0 ∨ dig 2 u (k - 1) = 1 := by
    have : dig 2 u (k - 1) < 2 := Nat.mod_lt _ (by norm_num)
    omega
  rcases hd with h | h <;> rw [h] <;> simp [zpow_add₀]

/-- The splitting step in the proof of `lem:tr`: for `A` even and `u < 2^j`,
`u_10(A 2^j + u) = u_10(A 2^j) + u_10(u)` (instance of `Phi_concat`). -/
theorem u10_concat (A u j : ℕ) (hA : 2 ∣ A) (hu : u < 2 ^ j) :
    u10 (A * 2 ^ j + u) = u10 (A * 2 ^ j) + u10 u :=
  Phi_concat _ (by simp) le_rfl A u j (by simpa using hA) hu

/-- `χ = TM · r = (-1)^{u_10}` as a real sign. -/
noncomputable def chi (u : ℕ) : ℝ := (-1 : ℝ) ^ (u10 u)

/-- `P_k(θ) = ∑_{u < 2^k} χ(u) e(θu)` (proof of `lem:tr`). -/
noncomputable def Pk (k : ℕ) (θ : ℝ) : ℂ := ∑ u ∈ range (2 ^ k), (chi u : ℂ) * eC (θ * u)
/-- `Q_k(θ) = ∑_{u < 2^k} (-1)^{ε_{k-1}(u)} χ(u) e(θu)` (proof of `lem:tr`). -/
noncomputable def Qk (k : ℕ) (θ : ℝ) : ℂ :=
  ∑ u ∈ range (2 ^ k), (((-1 : ℝ) ^ (dig 2 u (k - 1)) * chi u : ℝ) : ℂ) * eC (θ * u)

theorem eC_add (x y : ℝ) : eC (x + y) = eC x * eC y := by
  unfold eC; rw [← Complex.exp_add]; congr 1; push_cast; ring

theorem normSq_eC (x : ℝ) : Complex.normSq (eC x) = 1 := by
  unfold eC
  rw [Complex.normSq_eq_norm_sq, show 2 * (Real.pi : ℂ) * Complex.I * x = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  norm_num

/-- The recursion `P_{k+1} = P_k - e(2^kθ) Q_k`, `Q_{k+1} = P_k + e(2^kθ) Q_k` (`k ≥ 1`). -/
theorem PQ_succ {k : ℕ} (hk : 1 ≤ k) (θ : ℝ) :
    Pk (k + 1) θ = Pk k θ - eC (2 ^ k * θ) * Qk k θ ∧
    Qk (k + 1) θ = Pk k θ + eC (2 ^ k * θ) * Qk k θ := by
  have hsplit : ∀ F : ℕ → ℂ, ∑ u ∈ range (2 ^ (k + 1)), F u
      = ∑ u ∈ range (2 ^ k), F u + ∑ u ∈ range (2 ^ k), F (2 ^ k + u) := by
    intro F; rw [pow_succ, mul_two, sum_range_add]
  have hchi : ∀ u ∈ range (2 ^ k), chi (2 ^ k + u) = -((-1 : ℝ) ^ (dig 2 u (k - 1))) * chi u := by
    intro u hu; exact chi_two_pow_add hk (mem_range.1 hu)
  have he : ∀ u : ℕ, eC (θ * ((2 ^ k + u : ℕ) : ℝ)) = eC (2 ^ k * θ) * eC (θ * u) := by
    intro u; rw [← eC_add]; congr 1; push_cast; ring
  have hlowdig : ∀ u ∈ range (2 ^ k), dig 2 u k = 0 := fun u hu =>
    dig_eq_zero_of_lt (mem_range.1 hu)
  have hhighdig : ∀ u ∈ range (2 ^ k), dig 2 (2 ^ k + u) k = 1 := fun u hu =>
    dig2_two_pow_add_k (mem_range.1 hu)
  constructor
  · unfold Pk Qk
    rw [hsplit, sub_eq_add_neg, mul_sum, ← sum_neg_distrib]
    congr 1
    refine sum_congr rfl (fun u hu => ?_)
    rw [hchi u hu, he]; push_cast; ring
  · unfold Pk Qk
    rw [hsplit, mul_sum, show k + 1 - 1 = k by omega]
    congr 1
    · refine sum_congr rfl (fun u hu => ?_)
      rw [hlowdig u hu]; simp
    · refine sum_congr rfl (fun u hu => ?_)
      rw [hhighdig u hu, hchi u hu, he]; push_cast; ring

/-- **Golay complementary-pair identity** (proof of `lem:tr`):
`|P_k(θ)|² + |Q_k(θ)|² = 2^{k+1}` for every `k ≥ 1` and real `θ`. -/
theorem golay (k : ℕ) (hk : 1 ≤ k) (θ : ℝ) :
    Complex.normSq (Pk k θ) + Complex.normSq (Qk k θ) = 2 ^ (k + 1) := by
  induction k, hk using Nat.le_induction with
  | base =>
    have h0 : u10 0 = 0 := by decide
    have h1 : u10 1 = 1 := by decide
    have hd0 : dig 2 0 0 = 0 := by decide
    have hd1 : dig 2 1 0 = 1 := by decide
    simp only [Pk, Qk, chi, pow_one, show (2 : ℕ) = 1 + 1 from rfl, sum_range_succ, range_one,
      sum_singleton, h0, h1, hd0, hd1, Nat.sub_self]
    have e0 : eC (θ * ((0 : ℕ) : ℝ)) = 1 := by simp [eC]
    rw [e0]
    set z := eC (θ * ((1 : ℕ) : ℝ))
    have hz := normSq_eC (θ * ((1 : ℕ) : ℝ))
    norm_num
    rw [Complex.normSq_add, Complex.normSq_add]
    simp only [Complex.normSq_neg, Complex.normSq_one, map_neg]
    rw [hz]
    simp; ring
  | succ k hk ih =>
    obtain ⟨hP, hQ⟩ := PQ_succ hk θ
    rw [hP, hQ, sub_eq_add_neg, Complex.normSq_add, Complex.normSq_add, Complex.normSq_neg,
      Complex.normSq_mul, normSq_eC, one_mul, pow_succ]
    simp only [map_neg, mul_neg, Complex.neg_re]
    linarith

end D12
end DigitSums

#print axioms DigitSums.D12.Phi_eq_sum_range
#print axioms DigitSums.D12.Phi_concat
#print axioms DigitSums.D12.count_linear
#print axioms DigitSums.D12.qOf_mul_ge
#print axioms DigitSums.D12.count_nz
#print axioms DigitSums.D12.count_two_scale
#print axioms DigitSums.D12.count_near_multiple
#print axioms DigitSums.D12.prop_bad_a
#print axioms DigitSums.D12.prop_bad_b
#print axioms DigitSums.D12.prop_bad_c
#print axioms DigitSums.D12.prop_bad_d
#print axioms DigitSums.D12.prop_bad_e
#print axioms DigitSums.D12.prime_pow_factorization_ge
#print axioms DigitSums.D12.cube_cancel
#print axioms DigitSums.D12.cube_cancel_exp
#print axioms DigitSums.D12.floor_window
#print axioms DigitSums.D12.u10_eq
#print axioms DigitSums.D12.TM_mul_RS
#print axioms DigitSums.D12.u10_two_pow_add
#print axioms DigitSums.D12.chi_two_pow_add
#print axioms DigitSums.D12.u10_concat
#print axioms DigitSums.D12.PQ_succ
#print axioms DigitSums.D12.golay
