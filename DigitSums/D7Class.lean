import Mathlib
import DigitSums.D7Tuples
import DigitSums.PublishedInputs

/-!
# D7: the modulus `W'` (Lemma `lem:e38-wprime`) and Theorem `thm:gapclass`

Paper: `papers/D7-small-gaps/small_gaps.tex`.

* §3, Lemma `lem:e38-wprime` (F1)–(F4): the facts about `W' = lcm(2^M, W)` used in the proof of
  Theorem `claim:polymath`. `W'` is `DigitSums.D7Tuples.Wp M x`, `w` is `D7Tuples.wOf x`.
* §6, Theorem `thm:gapclass`: deduced from Maynard's theorem on dense clusters of primes in
  subsets [May16, Theorem 3.1] (stated below as the named `Prop`s `May16Thm31` and
  `May16Thm31Consecutive`, quoted from arXiv:1405.2593, the copy in `sources/ideas-run2/`) and
  from the paper's verification of [May16, Hypothesis 1] for the set
  `A = {t ≥ 1 : s(t) ≡ ρ - c (mod m)}` (named `Prop` `Sec6Hyp1`, the paper's own claims, proved
  there from P1, Bombieri–Vinogradov, Siegel–Walfisz and an elementary Gelfond-type estimate;
  not formalized here).
-/

namespace DigitSums
namespace D7Class

open Finset D7Tuples

/-! ## Lemma `lem:e38-wprime` -/

/-- `φ(n)/n = ∏_{p | n} (p - 1) / ∏_{p | n} p` (Euler's product), for `n ≠ 0`. -/
theorem totient_div_eq (n : ℕ) (hn : n ≠ 0) :
    (Nat.totient n : ℝ) / n =
      ((∏ p ∈ n.primeFactors, (p - 1) : ℕ) : ℝ) / ((∏ p ∈ n.primeFactors, p : ℕ) : ℝ) := by
  have h := Nat.totient_mul_prod_primeFactors n
  have hP : ((∏ p ∈ n.primeFactors, p : ℕ) : ℝ) ≠ 0 := by
    have : 0 < ∏ p ∈ n.primeFactors, p := prod_pos (fun p hp => Nat.pos_of_mem_primeFactors hp)
    exact_mod_cast this.ne'
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  rw [div_eq_div_iff hn' hP]
  have := congrArg (fun t : ℕ => (t : ℝ)) h
  simp only [Nat.cast_mul] at this
  linarith

/-- Paper: D7 §3, Lemma \ref{lem:e38-wprime} (label `lem:e38-wprime`). (F1), first part. For `M ≥ 1`: a prime divides `W'` iff it divides `W` iff it is at most `w`. -/
theorem F1_prime_dvd {M q : ℕ} {x : ℝ} (hw : 2 ≤ wOf x) (hq : q.Prime) :
    (q ∣ Wp M x ↔ q ∣ primorial (wOf x)) ∧ (q ∣ primorial (wOf x) ↔ q ≤ wOf x) := by
  have h2 : q ∣ primorial (wOf x) ↔ q ≤ wOf x := by
    constructor
    · intro h
      have : q ∈ (primorial (wOf x)).primeFactors :=
        Nat.mem_primeFactors.2 ⟨hq, h, primorial_ne_zero _⟩
      rw [primeFactors_primorial] at this
      exact (Nat.mem_primesLE.1 this).1
    · intro h
      rw [primorial_eq_prod_primesLE]
      exact Finset.dvd_prod_of_mem _ (Nat.mem_primesLE.2 ⟨h, hq⟩)
  refine ⟨⟨fun h => ?_, fun h => dvd_trans h (Nat.dvd_lcm_right _ _)⟩, h2⟩
  rcases prime_dvd_Wp hq h with rfl | h'
  · exact h2.2 hw
  · exact h2.2 h'

theorem Wp_ne_zero (M : ℕ) (x : ℝ) : Wp M x ≠ 0 :=
  Nat.lcm_ne_zero (pow_ne_zero _ two_ne_zero) (primorial_ne_zero _)

/-- Paper: D7 §3, Lemma \ref{lem:e38-wprime} (label `lem:e38-wprime`). (F1): `W'` and `W` have the same prime factors (for `w ≥ 2`; `M ≥ 1` is not needed). -/
theorem F1_primeFactors {M : ℕ} {x : ℝ} (hw : 2 ≤ wOf x) :
    (Wp M x).primeFactors = (primorial (wOf x)).primeFactors := by
  ext q
  simp only [Nat.mem_primeFactors]
  constructor
  · rintro ⟨hq, h, -⟩
    exact ⟨hq, ((F1_prime_dvd (M := M) hw hq).1).1 h, primorial_ne_zero _⟩
  · rintro ⟨hq, h, -⟩
    exact ⟨hq, ((F1_prime_dvd (M := M) hw hq).1).2 h, Wp_ne_zero M x⟩

/-- Paper: D7 §3, Lemma \ref{lem:e38-wprime} (label `lem:e38-wprime`). (F1): `φ(W')/W' = φ(W)/W`. -/
theorem F1_totient {M : ℕ} {x : ℝ} (hw : 2 ≤ wOf x) :
    (Nat.totient (Wp M x) : ℝ) / Wp M x =
      (Nat.totient (primorial (wOf x)) : ℝ) / primorial (wOf x) := by
  rw [totient_div_eq _ (Wp_ne_zero M x), totient_div_eq _ (primorial_ne_zero _),
    F1_primeFactors (M := M) hw]

/-- Paper: D7 §3, Lemma \ref{lem:e38-wprime} (label `lem:e38-wprime`). (F1): with `B = (φ(W)/W) log x`, `B W'/φ(W') = log x`. -/
theorem F1_B {M : ℕ} {x : ℝ} (hw : 2 ≤ wOf x) :
    (Nat.totient (primorial (wOf x)) : ℝ) / primorial (wOf x) * Real.log x *
        (Wp M x : ℝ) / (Nat.totient (Wp M x) : ℝ) = Real.log x := by
  rw [← F1_totient (M := M) hw]
  have h1 : (Wp M x : ℝ) ≠ 0 := by exact_mod_cast Wp_ne_zero M x
  have h2 : (Nat.totient (Wp M x) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.2 (Nat.pos_of_ne_zero (Wp_ne_zero M x))).ne'
  field_simp

/-- Paper: D7 §3, Lemma \ref{lem:e38-wprime} (label `lem:e38-wprime`). (F1), "`W' = 2^{M-1} W`": for `M ≥ 1` and `w ≥ 2`, `lcm(2^M, W) = 2^{M-1} W`. -/
theorem Wp_eq {M : ℕ} {x : ℝ} (hM : 1 ≤ M) (hw : 2 ≤ wOf x) :
    Wp M x = 2 ^ (M - 1) * primorial (wOf x) := by
  have h2 : 2 ∣ primorial (wOf x) := (F1_prime_dvd (M := M) hw Nat.prime_two).2.2 hw
  obtain ⟨O, hO⟩ := h2
  have hsq := squarefree_primorial (wOf x)
  have hOodd : ¬ 2 ∣ O := by
    rintro ⟨u, rfl⟩
    have : 2 * 2 ∣ primorial (wOf x) := ⟨u, by rw [hO]; ring⟩
    exact absurd (hsq 2 this) (by decide)
  have hcop : Nat.Coprime (2 ^ (M - 1)) O :=
    Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 hOodd)
  have hM' : 2 ^ M = 2 * 2 ^ (M - 1) := by
    rw [← pow_succ']; congr 1; omega
  unfold Wp
  rw [hO, hM', Nat.lcm_mul_left, hcop.lcm_eq_mul]
  ring

/-- Paper: D7 §3, Lemma \ref{lem:e38-wprime} (label `lem:e38-wprime`). (F2), first part, with explicit constants: `W' ≤ 2^M (log log x)^{log 4}` once
`log log x ≥ 1`. (So `W' ≪ (log log x)^{O(1)}` for fixed `M`.) -/
theorem F2_size (M : ℕ) {x : ℝ} (hx : 1 ≤ Real.log (Real.log x)) :
    (Wp M x : ℝ) ≤ 2 ^ M * Real.log (Real.log x) ^ Real.log 4 := by
  have hll : 0 < Real.log (Real.log x) := by linarith
  have h1 : Wp M x ≤ 2 ^ M * 4 ^ wOf x :=
    (Nat.le_of_dvd (Nat.pos_of_ne_zero (mul_ne_zero (by positivity) (primorial_ne_zero _)))
      (Nat.lcm_dvd_mul _ _)).trans
      (Nat.mul_le_mul_left _ (primorial_le_four_pow _))
  have h2 : ((4 : ℝ) ^ wOf x) ≤ Real.log (Real.log x) ^ Real.log 4 := by
    have hw : (wOf x : ℝ) ≤ Real.log (Real.log (Real.log x)) :=
      Nat.floor_le (Real.log_nonneg hx)
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num), Real.rpow_def_of_pos hll]
    apply Real.exp_le_exp.2
    rw [mul_comm (Real.log 4)]
    exact mul_le_mul_of_nonneg_right hw (Real.log_nonneg (by norm_num))
  calc (Wp M x : ℝ) ≤ ((2 ^ M * 4 ^ wOf x : ℕ) : ℝ) := by exact_mod_cast h1
    _ = 2 ^ M * (4 : ℝ) ^ wOf x := by push_cast; ring
    _ ≤ 2 ^ M * Real.log (Real.log x) ^ Real.log 4 :=
        mul_le_mul_of_nonneg_left h2 (by positivity)

/-- Paper: D7 §3, Lemma \ref{lem:e38-wprime} (label `lem:e38-wprime`). (F2), second part: for a fixed finite tuple `H`, `|h_i - h_j| < w` for all `h_i, h_j ∈ H`
once `x` is large. -/
theorem F2_width (H : List ℕ) : ∃ X : ℝ, ∀ x : ℝ, X ≤ x →
    ∀ h ∈ H, ∀ h' ∈ H, ((h : ℤ) - h').natAbs < wOf x := by
  obtain ⟨X, hX⟩ := large_w (H.sum + 1)
  refine ⟨X, fun x hx h hh h' hh' => ?_⟩
  have h1 : h ≤ H.sum := List.le_sum_of_mem hh
  have h2 : h' ≤ H.sum := List.le_sum_of_mem hh'
  have := hX x hx
  omega

/-- Paper: D7 §3, Lemma \ref{lem:e38-wprime} (label `lem:e38-wprime`). (F3). Let `b'` be an `H`-admissible class modulo `W'` (`(b' + h, W') = 1` for `h ∈ H`), and
let `x` be so large that `|h_i - h_j| < w` (F2). If `n ≡ b' (mod W')`, `d ∣ n + h_i` and
`d' ∣ n + h_j` with `h_i ≠ h_j`, then `(d, d') = 1`, `(d, W') = 1` and `(n + h_i, W') = 1`. -/
theorem F3 {M : ℕ} {x : ℝ} {H : List ℕ} {b n hi hj d d' : ℕ}
    (hb : ∀ h ∈ H, Nat.Coprime (b + h) (Wp M x)) (hn : n ≡ b [MOD Wp M x])
    (hi_mem : hi ∈ H) (hij : hi ≠ hj) (hw : ((hi : ℤ) - hj).natAbs < wOf x)
    (hd : d ∣ n + hi) (hd' : d' ∣ n + hj) :
    Nat.Coprime d d' ∧ Nat.Coprime d (Wp M x) ∧ Nat.Coprime (n + hi) (Wp M x) := by
  have h3 : Nat.Coprime (n + hi) (Wp M x) := by
    have : n + hi ≡ b + hi [MOD Wp M x] := Nat.ModEq.add_right hi hn
    unfold Nat.Coprime
    rw [Nat.ModEq.gcd_eq this]
    exact hb hi hi_mem
  refine ⟨?_, Nat.Coprime.coprime_dvd_left hd h3, h3⟩
  apply Nat.coprime_of_dvd
  intro q hq hqd hqd'
  have h1 : q ∣ n + hi := hqd.trans hd
  have h2 : q ∣ n + hj := hqd'.trans hd'
  have hdiff : (q : ℤ) ∣ ((hi : ℤ) - hj) := by
    have := dvd_sub (Int.natCast_dvd_natCast.2 h1) (Int.natCast_dvd_natCast.2 h2)
    simpa using this
  have hne : ((hi : ℤ) - hj) ≠ 0 := by omega
  have hle : q ≤ ((hi : ℤ) - hj).natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.2 hne) (Int.natCast_dvd.1 hdiff)
  have hqW : q ∣ Wp M x := dvd_Wp hq (by omega)
  exact Nat.Prime.not_coprime_iff_dvd.2 ⟨q, hq, h1, hqW⟩ h3

/-- Paper: D7 §3, Lemma \ref{lem:e38-wprime} (label `lem:e38-wprime`). (F4), the Chinese remainder theorem part: if the moduli `W', e_1, …, e_r` (the list `ms`,
with residues `cs`) are pairwise coprime, the congruences define one residue class modulo
their product. -/
theorem F4_crt : ∀ (l : List (ℕ × ℕ)), (l.map Prod.fst).Pairwise Nat.Coprime →
    ∃ c : ℕ, ∀ n : ℕ, (∀ p ∈ l, n ≡ p.2 [MOD p.1]) ↔ n ≡ c [MOD (l.map Prod.fst).prod]
  | [], _ => ⟨0, fun n => by simp [Nat.modEq_one]⟩
  | (m, r) :: l, hl => by
    simp only [List.map_cons, List.pairwise_cons] at hl
    obtain ⟨c, hc⟩ := F4_crt l hl.2
    have hcop : Nat.Coprime m (l.map Prod.fst).prod :=
      Nat.coprime_list_prod_right_iff.2 hl.1
    let z := Nat.chineseRemainder hcop r c
    refine ⟨z, fun n => ?_⟩
    simp only [List.mem_cons, forall_eq_or_imp, List.map_cons, List.prod_cons]
    rw [hc, ← Nat.modEq_and_modEq_iff_modEq_mul hcop]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1.trans z.2.1.symm, h2.trans z.2.2.symm⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1.trans z.2.1, h2.trans z.2.2⟩

/-- Count of `n < N` with `n ≡ c (mod Q)`: within `1` of `N/Q`. -/
theorem count_modEq_near (N Q c : ℕ) (hQ : 0 < Q) :
    |((N.count (· ≡ c [MOD Q]) : ℕ) : ℝ) - (N : ℝ) / Q| ≤ 1 := by
  rw [Nat.count_modEq_card _ hQ]
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hdm : (N : ℝ) = Q * (N / Q : ℕ) + (N % Q : ℕ) := by
    exact_mod_cast (Nat.div_add_mod N Q).symm
  have hlt : ((N % Q : ℕ) : ℝ) < Q := by exact_mod_cast Nat.mod_lt N hQ
  have h0 : (0 : ℝ) ≤ (N % Q : ℕ) := by positivity
  have hfrac : (N : ℝ) / Q = (N / Q : ℕ) + ((N % Q : ℕ) : ℝ) / Q := by
    rw [hdm]; field_simp
  have hf0 : 0 ≤ ((N % Q : ℕ) : ℝ) / Q := by positivity
  have hf1 : ((N % Q : ℕ) : ℝ) / Q < 1 := (div_lt_one hQ').2 hlt
  rw [abs_le]
  split_ifs <;> push_cast <;> constructor <;> linarith

/-- Paper: D7 §3, Lemma \ref{lem:e38-wprime} (label `lem:e38-wprime`). (F4), the counting part: a residue class modulo `Q ≥ 1` has `x/Q + O(1)` elements in
`[x, 2x]`; precisely, the error is at most `3`. -/
theorem F4_count (x Q c : ℕ) (hQ : 0 < Q) :
    |(((Icc x (2 * x)).filter (· ≡ c [MOD Q])).card : ℝ) - (x : ℝ) / Q| ≤ 3 := by
  have hsplit : ((Icc x (2 * x)).filter (· ≡ c [MOD Q])).card =
      (2 * x + 1).count (· ≡ c [MOD Q]) - x.count (· ≡ c [MOD Q]) := by
    rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
    have hsub : (range x).filter (· ≡ c [MOD Q]) ⊆ (range (2 * x + 1)).filter (· ≡ c [MOD Q]) :=
      Finset.filter_subset_filter _ (Finset.range_subset_range.2 (by omega))
    rw [← Finset.card_sdiff_of_subset hsub]
    congr 1
    ext n
    simp only [mem_filter, mem_Icc, mem_sdiff, mem_range]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨by omega, h3⟩, fun h => by omega⟩
    · rintro ⟨⟨h1, h3⟩, h2⟩; exact ⟨⟨by by_contra h; exact h2 ⟨by omega, h3⟩, by omega⟩, h3⟩
  have hmono : x.count (· ≡ c [MOD Q]) ≤ (2 * x + 1).count (· ≡ c [MOD Q]) :=
    Nat.count_monotone _ (by omega)
  rw [hsplit, Nat.cast_sub hmono]
  have a1 := count_modEq_near (2 * x + 1) Q c hQ
  have a2 := count_modEq_near x Q c hQ
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  have h1Q : (1 : ℝ) / Q ≤ 1 := (div_le_one hQ').2 (by exact_mod_cast hQ)
  have e : ((2 * x + 1 : ℕ) : ℝ) / Q = 2 * ((x : ℝ) / Q) + 1 / Q := by push_cast; ring
  rw [e] at a1
  rw [abs_le] at a1 a2 ⊢
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, (by positivity : (0:ℝ) ≤ 1 / Q)]

/-! ## Maynard's theorem on dense clusters of primes in subsets [May16, Theorem 3.1] -/

section May16

open Classical in
/-- `A(x) = {n ∈ A : x ≤ n < 2x}` ([May16, (2.1)]). -/
noncomputable def Ax (A : Set ℕ) (x : ℕ) : Finset ℕ := (Ico x (2 * x)).filter (· ∈ A)

/-- `A(x; q, a) = {n ∈ A(x) : n ≡ a (mod q)}`. -/
noncomputable def Axq (A : Set ℕ) (x q a : ℕ) : Finset ℕ := (Ax A x).filter (· ≡ a [MOD q])

/-- A linear function `L(n) = l₁ n + l₂`, coded as the pair `(l₁, l₂)`. -/
def evalL (L : ℕ × ℕ) (n : ℕ) : ℕ := L.1 * n + L.2

open Classical in
/-- `#P_{L,A}(x) = #(L(A(x)) ∩ P)`. -/
noncomputable def PLA (P A : Set ℕ) (L : ℕ × ℕ) (x : ℕ) : ℕ :=
  (((Ax A x).image (evalL L)).filter (· ∈ P)).card

open Classical in
/-- `#P_{L,A}(x; q, a) = #(L(A(x; q, a)) ∩ P)`. -/
noncomputable def PLAq (P A : Set ℕ) (L : ℕ × ℕ) (x q a : ℕ) : ℕ :=
  (((Axq A x q a).image (evalL L)).filter (· ∈ P)).card

/-- `φ_L(q) = φ(|l₁| q)/φ(|l₁|)`. -/
noncomputable def phiL (L : ℕ × ℕ) (q : ℕ) : ℝ :=
  (Nat.totient (L.1 * q) : ℝ) / Nat.totient L.1

/-- An admissible set of linear functions: for every prime `p` there is `n` with
`p ∤ ∏_i L_i(n)`. (Natural `n` suffice, since the condition depends on `n mod p` only.) -/
def AdmissibleForms (L : Finset (ℕ × ℕ)) : Prop :=
  ∀ p : ℕ, p.Prime → ∃ n : ℕ, ¬ p ∣ ∏ l ∈ L, evalL l n

/-- **[May16, Hypothesis 1]** `(A, L, P, B, x, θ)`, with the implied constants of `≪` all equal
to `Kc` (source, §2): with `k = #L`,
(1) `∑_{q ≤ x^θ} max_a |#A(x;q,a) − #A(x)/q| ≪ #A(x)/(log x)^{100k²}`;
(2) for every `L ∈ L`, `∑_{q ≤ x^θ, (q,B)=1} max_{(L(a),q)=1} |#P_{L,A}(x;q,a) − #P_{L,A}(x)/φ_L(q)|
    ≪ #P_{L,A}(x)/(log x)^{100k²}`;
(3) for every `q < x^θ`: `#A(x;q,a) ≪ #A(x)/q`.
The maxima are encoded by a majorant `e q` of all the terms with the given `q`. -/
def Hyp1 (A P : Set ℕ) (L : Finset (ℕ × ℕ)) (B : ℕ) (θ Kc : ℝ) (x : ℕ) : Prop :=
  (∃ e : ℕ → ℝ, (∀ q ∈ Icc 1 ⌊(x : ℝ) ^ θ⌋₊, ∀ a < q,
      |((Axq A x q a).card : ℝ) - ((Ax A x).card : ℝ) / q| ≤ e q) ∧
    ∑ q ∈ Icc 1 ⌊(x : ℝ) ^ θ⌋₊, e q ≤
      Kc * (Ax A x).card / Real.log x ^ (100 * L.card ^ 2)) ∧
  (∀ l ∈ L, ∃ e : ℕ → ℝ, (∀ q ∈ Icc 1 ⌊(x : ℝ) ^ θ⌋₊, Nat.Coprime q B → ∀ a < q,
      Nat.Coprime (evalL l a) q →
        |(PLAq P A l x q a : ℝ) - (PLA P A l x : ℝ) / phiL l q| ≤ e q) ∧
    ∑ q ∈ (Icc 1 ⌊(x : ℝ) ^ θ⌋₊).filter (fun q => Nat.Coprime q B), e q ≤
      Kc * PLA P A l x / Real.log x ^ (100 * L.card ^ 2)) ∧
  (∀ q a : ℕ, 1 ≤ q → (q : ℝ) < (x : ℝ) ^ θ →
      ((Axq A x q a).card : ℝ) ≤ Kc * (Ax A x).card / q)

/-- The density condition of [May16, Theorem 3.1]:
`(1/k) (φ(B)/B) ∑_{L ∈ L} (φ(a_L)/a_L) #P_{L,A}(x) ≥ δ #A(x)/log x`. -/
def Density (A P : Set ℕ) (L : Finset (ℕ × ℕ)) (B : ℕ) (δ : ℝ) (x : ℕ) : Prop :=
  δ * (Ax A x).card / Real.log x ≤
    1 / L.card * ((Nat.totient B : ℝ) / B) *
      ∑ l ∈ L, (Nat.totient l.1 : ℝ) / l.1 * PLA P A l x

/-- The primes counted: `{L_1(n), …, L_k(n)} ∩ P`. -/
noncomputable def primeValues (P : Set ℕ) (L : Finset (ℕ × ℕ)) (n : ℕ) : Finset ℕ := by
  classical exact (L.image (fun l => evalL l n)).filter (· ∈ P)

/-- A finite set of primes containing every prime between two of its elements: the primes of
`S` are consecutive primes. -/
def ConsecRun (S : Finset ℕ) : Prop :=
  (∀ q ∈ S, q.Prime) ∧ ∀ q : ℕ, q.Prime → ∀ u ∈ S, ∀ v ∈ S, u ≤ q → q ≤ v → q ∈ S

/-- **Maynard, Dense clusters of primes in subsets, Compos. Math. 152 (2016), Theorem 3.1**
(arXiv:1405.2593, §3; text checked against `sources/ideas-run2/arxiv-1405.2593.pdf`):

"Let `α > 0` and `0 < θ < 1`. Let `A` be a set of integers, `P` a set of primes,
`L = {L_1, …, L_k}` an admissible set of `k` linear functions, and `B, x` integers. Let the
coefficients `L_i(n) = a_i n + b_i ∈ L` satisfy `1 ≤ a_i, b_i ≤ x^α` for all `1 ≤ i ≤ k`, and let
`k ≤ (log x)^α` and `1 ≤ B ≤ x^α`. There is a constant `C` depending only on `α` and `θ` such that
the following holds. If `k ≥ C` and `(A, L, P, B, x, θ)` satisfy Hypothesis 1, and if
`δ > (log k)^{-1}` is such that `(1/k) (φ(B)/B) ∑_{L∈L} (φ(a_i)/a_i) #P_{L,A}(x) ≥ δ #A(x)/log x`,
then `#{n ∈ A(x) : #({L_1(n), …, L_k(n)} ∩ P) ≥ C^{-1} δ log k} ≫ #A(x)/((log x)^k exp(Ck))`."

Form stated here (a consequence of the source, used by D7 §6 with `α = 1`):
* `α = 1`, as in D7 ("the exponent called `α` there equal to `1`"); `C` depends only on `θ`;
  `C ≥ 1` (enlarging `C` only weakens the conclusion).
* The data `A ⊆ ℕ`, `P`, `L`, `B`, `δ` and the constant `Kc` of Hypothesis 1 are fixed and `x`
  is large: there is `X₀` (allowed to depend on all the data) such that for every integer
  `x ≥ X₀` the conclusion holds whenever Hypothesis 1 and the density condition hold at `x`
  (with constant `Kc`) and `A(x) ≠ ∅`. For fixed data the size conditions `a_i, b_i, B ≤ x`,
  `k ≤ log x` hold for large `x`, so they are absorbed into `X₀`.
* The lower bound for the count is replaced by "at least one `n`", which follows because the
  bound is a positive multiple of `#A(x) ≥ 1`. -/
def May16Thm31 : Prop :=
  ∀ θ : ℝ, 0 < θ → θ < 1 → ∃ C : ℝ, 1 ≤ C ∧
    ∀ (A P : Set ℕ) (L : Finset (ℕ × ℕ)) (B : ℕ) (δ Kc : ℝ),
      (∀ p ∈ P, p.Prime) → AdmissibleForms L → (∀ l ∈ L, 1 ≤ l.1 ∧ 1 ≤ l.2) → 1 ≤ B →
      C ≤ L.card → 1 / Real.log L.card < δ →
      ∃ X₀ : ℕ, ∀ x : ℕ, X₀ ≤ x → Hyp1 A P L B θ Kc x → Density A P L B δ x →
        (Ax A x).Nonempty →
        ∃ n ∈ Ax A x, C⁻¹ * δ * Real.log L.card ≤ ((primeValues P L n).card : ℝ)

/-- **[May16, Theorem 3.1], last clause** (same source, same reductions as `May16Thm31`):
"Moreover, if `P = ℙ`, `k ≤ (log x)^{1/5}` and all `L ∈ L` have the form `an + b_i` with
`|b_i| ≤ (log x)^{k-2}` and `a ≪ 1`, then the primes counted above can be restricted to be
consecutive, at the cost of replacing `exp(Ck)` with `exp(Ck^5)` in the bound."
Here `P` is the set of all primes and all forms have a common leading coefficient; for fixed
forms `k ≤ (log x)^{1/5}` and `b_i ≤ (log x)^{k-2}` (when `k ≥ 3`; the theorem is used with
`k` large) hold for large `x` and are absorbed into `X₀`. "Restricted to be consecutive" is read
in its weakest form: among the `L_i(n)` there are at least `C^{-1} δ log k` primes forming a run
of consecutive primes (`ConsecRun`). -/
def May16Thm31Consecutive : Prop :=
  ∀ θ : ℝ, 0 < θ → θ < 1 → ∃ C : ℝ, 1 ≤ C ∧
    ∀ (A : Set ℕ) (L : Finset (ℕ × ℕ)) (B : ℕ) (δ Kc : ℝ),
      AdmissibleForms L → (∀ l ∈ L, 1 ≤ l.1 ∧ 1 ≤ l.2) → (∃ a : ℕ, ∀ l ∈ L, l.1 = a) →
      1 ≤ B → C ≤ L.card → 3 ≤ L.card → 1 / Real.log L.card < δ →
      ∃ X₀ : ℕ, ∀ x : ℕ, X₀ ≤ x → Hyp1 A {p | p.Prime} L B θ Kc x →
        Density A {p | p.Prime} L B δ x → (Ax A x).Nonempty →
        ∃ n ∈ Ax A x, ∃ S ⊆ L.image (fun l => evalL l n), ConsecRun S ∧
          C⁻¹ * δ * Real.log L.card ≤ (S.card : ℝ)

end May16

/-! ## D7 §6: the verification of Hypothesis 1 (the paper's own claims, taken as a hypothesis) -/

/-- `A = {t ≥ 1 : s(t) ≡ r (mod m)}`. -/
def Aclass (m : ℕ) (r : ℤ) : Set ℕ := {t | 1 ≤ t ∧ (s t : ℤ) ≡ r [ZMOD m]}

/-- The forms `L_h(t) = 2^M t + h`, `h ∈ Hs`. -/
def formsOf (M : ℕ) (Hs : Finset ℕ) : Finset (ℕ × ℕ) := Hs.image (fun h => (2 ^ M, h))

/-- **D7 §6, conditions (1)–(3) and density** (the paper's own claims in the proof of
Theorem `thm:gapclass`, "Conditions (1) and (3)", "Condition (2)", "Density"): for `m ≥ 2` there
is a level `θ ∈ (0, 1)` (the paper: any `θ < min(c₁/m², 1 − λ_m)`) such that for every `M ≥ 1`,
every class `r`, and every nonempty set `Hs` of odd constant terms below `2^M`, the set
`A = {t ≥ 1 : s(t) ≡ r (mod m)}`, the forms `2^M t + h` (`h ∈ Hs`), the set of all primes and
`B = 1` satisfy [May16, Hypothesis 1] at level `θ` for all large `x` (with some constant), the
density condition with `δ = 1/2`, and `A(x) ≠ ∅`.

The paper proves (1) and (3) by an elementary Gelfond-type exponential-sum estimate, (2) from
P1 (`DigitSums.MMR19ThmA 2`), the Bombieri–Vinogradov theorem and the Siegel–Walfisz theorem
by summation by parts, and the density from the same inputs with `q = 1`. None of this is
formalized here: it is the hypothesis. -/
def Sec6Hyp1 (m : ℕ) : Prop :=
  ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ ∀ (M : ℕ) (r : ℤ) (Hs : Finset ℕ), 1 ≤ M → Hs.Nonempty →
    (∀ h ∈ Hs, h % 2 = 1 ∧ h < 2 ^ M) →
    ∃ Kc : ℝ, ∃ X₁ : ℕ, ∀ x : ℕ, X₁ ≤ x →
      Hyp1 (Aclass m r) {p | p.Prime} (formsOf M Hs) 1 θ Kc x ∧
      Density (Aclass m r) {p | p.Prime} (formsOf M Hs) 1 (1 / 2) x ∧
      (Ax (Aclass m r) x).Nonempty

/-! ## D7 §6: the combinatorial part of the proof of `thm:gapclass` -/

theorem bsum_le : ∀ k n : ℕ, bsum k n ≤ k
  | 0, _ => le_rfl
  | k + 1, n => by
    have := bsum_le k (n / 2)
    have : n % 2 < 2 := Nat.mod_lt _ (by norm_num)
    simp only [bsum]; omega

theorem s_le_of_lt {M n : ℕ} (h : n < 2 ^ M) : s n ≤ M := by
  rw [s_eq_bsum M n h]; exact bsum_le M n

/-- Chebyshev's lower bound in the form `2^M ≤ M π(2^M)` (`M ≥ 3`), from Mathlib's
`ψ(n) ≤ π(n) log n` and `2^n ≤ lcm(1, …, n)` (`n ≥ 7`). -/
theorem two_pow_le_mul_primeCounting {M : ℕ} (hM : 3 ≤ M) :
    2 ^ M ≤ M * Nat.primeCounting (2 ^ M) := by
  have h7 : 7 ≤ 2 ^ M := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hM)
  have h1 := Chebyshev.psi_le_primeCounting_mul_log (2 ^ M)
  rw [Chebyshev.psi_eq_log_lcmUpto] at h1
  have h2 : ((2 ^ (2 ^ M) : ℕ) : ℝ) ≤ (Nat.lcmUpto (2 ^ M) : ℝ) := by
    exact_mod_cast Chebyshev.two_pow_le_lcmUpto h7
  have h3 : Real.log ((2 ^ (2 ^ M) : ℕ) : ℝ) ≤ Real.log (Nat.lcmUpto (2 ^ M) : ℝ) :=
    Real.log_le_log (by positivity) h2
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have e1 : Real.log ((2 ^ (2 ^ M) : ℕ) : ℝ) = ((2 ^ M : ℕ) : ℝ) * Real.log 2 := by
    rw [Nat.cast_pow, Real.log_pow]; norm_num
  have e2 : Real.log ((2 ^ M : ℕ) : ℝ) = (M : ℝ) * Real.log 2 := by
    rw [Nat.cast_pow, Real.log_pow]; norm_num
  rw [e1] at h3
  rw [e2] at h1
  have : ((2 ^ M : ℕ) : ℝ) * Real.log 2 ≤
      ((M * Nat.primeCounting (2 ^ M) : ℕ) : ℝ) * Real.log 2 := by
    rw [Nat.cast_mul]; nlinarith
  exact_mod_cast le_of_mul_le_mul_right this hl2

/-- `(2L + 8)(2L + 10) ≤ 256 · 2^L`. -/
theorem quad_le_pow : ∀ L : ℕ, (2 * L + 8) * (2 * L + 10) ≤ 256 * 2 ^ L
  | 0 => by norm_num
  | L + 1 => by
    have := quad_le_pow L
    rw [pow_succ]; nlinarith

/-- Paper: D7 §6, proof of Theorem \ref{thm:gapclass}: "there are an integer `M` with `2^M ≪ k (log k)^2`, an integer `c` and primes
`k < h_1 < ⋯ < h_k < 2^M` with `s(h_i) = c` for all `i`." Here with `2^M ≤ 1024 k²` (a weaker
bound, which suffices for `H(K, m) = exp(C_m K)`). -/
theorem exists_primes_common_s (k : ℕ) (hk : 1 ≤ k) :
    ∃ M c : ℕ, ∃ Hs : Finset ℕ, 8 ≤ M ∧ 2 ^ M ≤ 1024 * k ^ 2 ∧ Hs.card = k ∧
      ∀ h ∈ Hs, h.Prime ∧ k < h ∧ h < 2 ^ M ∧ s h = c := by
  classical
  set L := Nat.log 2 k + 1 with hL
  set M := 2 * L + 8 with hMdef
  have hkL : k < 2 ^ L := Nat.lt_pow_succ_log_self (by norm_num) k
  have hLk : 2 ^ L ≤ 2 * k := by
    rw [hL, pow_succ, mul_comm]
    exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))
  have h2M : 2 ^ M = 256 * (2 ^ L * 2 ^ L) := by
    rw [hMdef, pow_add, ← pow_add, two_mul]; ring
  have hbound : 2 ^ M ≤ 1024 * k ^ 2 := by
    rw [h2M]; nlinarith
  -- the primes in `(k, 2^M)`
  set T := (Ioo k (2 ^ M)).filter Nat.Prime with hT
  have hcheb := two_pow_le_mul_primeCounting (M := M) (by omega)
  -- `π(2^M) ≤ #T + (k + 1)`
  have hpi : Nat.primeCounting (2 ^ M) ≤ T.card + (k + 1) := by
    rw [← Nat.primesLE_card_eq_primeCounting]
    have hsub : Nat.primesLE (2 ^ M) ⊆ T ∪ range (k + 1) := by
      intro q hq
      rw [Nat.mem_primesLE] at hq
      obtain ⟨hq1, hq2⟩ := hq
      have hne : q ≠ 2 ^ M := by
        rintro rfl
        have h2 : 2 ∣ 2 ^ M := dvd_pow_self 2 (by omega)
        have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq2).1 h2
        have : 2 ^ 8 ≤ 2 ^ M := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      rcases Nat.lt_or_ge k q with h | h
      · exact mem_union_left _ (by rw [hT, mem_filter, mem_Ioo]; exact ⟨⟨h, by omega⟩, hq2⟩)
      · exact mem_union_right _ (mem_range.2 (by omega))
    refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
    simp
  have hq := quad_le_pow L
  have hMpos : 0 < M := by omega
  have hA : M * ((M + 2) * k) < M * Nat.primeCounting (2 ^ M) := by
    have e : 2 ^ M = 256 * 2 ^ L * 2 ^ L := by rw [h2M]; ring
    have : M * (M + 2) * k < 2 ^ M := by
      rw [e]
      calc M * (M + 2) * k ≤ 256 * 2 ^ L * k := Nat.mul_le_mul_right _ (by rw [hMdef]; exact hq)
        _ < 256 * 2 ^ L * 2 ^ L := Nat.mul_lt_mul_of_pos_left hkL (by positivity)
    calc M * ((M + 2) * k) = M * (M + 2) * k := by ring
      _ < 2 ^ M := this
      _ ≤ M * Nat.primeCounting (2 ^ M) := hcheb
  have hB := Nat.lt_of_mul_lt_mul_left hA
  have hcard : (range (M + 1)).card * (k - 1) < T.card := by
    rw [card_range]
    have : (M + 1) * (k - 1) + k + 1 ≤ (M + 2) * k := by
      cases k with
      | zero => omega
      | succ j => simp only [Nat.add_sub_cancel]; nlinarith
    omega
  have hmaps : ∀ h ∈ T, s h ∈ range (M + 1) := by
    intro h hh
    rw [hT, mem_filter, mem_Ioo] at hh
    exact mem_range.2 (Nat.lt_succ_of_le (s_le_of_lt hh.1.2))
  obtain ⟨c, -, hc⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to hmaps hcard
  obtain ⟨Hs, hHs, hHscard⟩ := Finset.exists_subset_card_eq (show k ≤ (T.filter (fun h => s h = c)).card by omega)
  refine ⟨M, c, Hs, by omega, hbound, hHscard, fun h hh => ?_⟩
  have := hHs hh
  rw [mem_filter, hT, mem_filter, mem_Ioo] at this
  exact ⟨this.1.2, this.1.1.1, this.1.1.2, this.2⟩

theorem prod_formsOf (M n : ℕ) (Hs : Finset ℕ) :
    ∏ l ∈ formsOf M Hs, evalL l n = ∏ h ∈ Hs, (2 ^ M * n + h) := by
  unfold formsOf
  rw [prod_image (fun a _ b _ hab => (Prod.mk.inj hab).2)]
  rfl

/-- Paper: D7 §6, proof of Theorem \ref{thm:gapclass}: "The forms `L_i(t) = 2^M t + h_i` are admissible: their product is odd, at `t = 0` it
is prime to every odd `p ≤ k`, and `k` forms with leading coefficient `2^M` cannot cover all
classes modulo a prime `p > k`." (For primes `h_i > k ≥ 2`.) -/
theorem admissible_formsOf {M k : ℕ} {Hs : Finset ℕ} (hk : 2 ≤ k) (hcard : Hs.card = k)
    (hH : ∀ h ∈ Hs, h.Prime ∧ k < h) : AdmissibleForms (formsOf M Hs) := by
  intro p hp
  simp only [prod_formsOf]
  rcases le_or_gt p k with hpk | hpk
  · refine ⟨0, fun hd => ?_⟩
    obtain ⟨h, hh, hd⟩ := Prime.exists_mem_finset_dvd hp.prime hd
    simp only [mul_zero, zero_add] at hd
    have := (Nat.prime_dvd_prime_iff_eq hp (hH h hh).1).1 hd
    have := (hH h hh).2
    omega
  · by_contra hcon
    push Not at hcon
    have hbad : ∀ n ∈ range p, ∃ h ∈ Hs, p ∣ 2 ^ M * n + h := fun n _ =>
      Prime.exists_mem_finset_dvd hp.prime (hcon n)
    choose! g hg hgd using hbad
    have hcop : Nat.Coprime p (2 ^ M) := by
      apply Nat.Coprime.pow_right
      exact Nat.coprime_two_right.2 (hp.odd_of_ne_two (by omega))
    have hinj : Set.InjOn g (range p) := by
      intro a ha b hb hab
      have ha' := mem_range.1 ha
      have hb' := mem_range.1 hb
      have h1 := hgd a ha
      have h2 := hgd b hb
      rw [hab] at h1
      have : 2 ^ M * a ≡ 2 ^ M * b [MOD p] :=
        Nat.ModEq.add_right_cancel' (g b)
          ((Nat.modEq_zero_iff_dvd.2 h1).trans (Nat.modEq_zero_iff_dvd.2 h2).symm)
      have := Nat.ModEq.cancel_left_of_coprime hcop this
      exact Nat.ModEq.eq_of_lt_of_lt this ha' hb'
    have := Finset.card_le_card_of_injOn g (fun a ha => hg a ha) hinj
    rw [card_range, hcard] at this
    omega

/-- A run of consecutive primes with at least `K` elements contains one with exactly `K`. -/
theorem ConsecRun.shrink (K : ℕ) : ∀ (n : ℕ) (S : Finset ℕ), S.card = K + n → ConsecRun S →
    ∃ S' ⊆ S, ConsecRun S' ∧ S'.card = K
  | 0, S, hS, hR => ⟨S, subset_rfl, hR, by simpa using hS⟩
  | n + 1, S, hS, hR => by
    have hne : S.Nonempty := card_pos.1 (by omega)
    set mx := S.max' hne
    have hR' : ConsecRun (S.erase mx) := by
      refine ⟨fun q hq => hR.1 q (mem_of_mem_erase hq), fun q hq u hu v hv huq hqv => ?_⟩
      have hqS := hR.2 q hq u (mem_of_mem_erase hu) v (mem_of_mem_erase hv) huq hqv
      have hvle : v ≤ mx := S.le_max' v (mem_of_mem_erase hv)
      have hvne : v ≠ mx := ne_of_mem_erase hv
      exact mem_erase.2 ⟨by omega, hqS⟩
    have hc : (S.erase mx).card = K + n := by
      rw [card_erase_of_mem (S.max'_mem hne)]; omega
    obtain ⟨S', h1, h2, h3⟩ := ConsecRun.shrink K n (S.erase mx) hc hR'
    exact ⟨S', h1.trans (erase_subset _ _), h2, h3⟩

theorem exp_nine_ge : (4096 : ℝ) ≤ Real.exp 9 := by
  have h := Real.exp_one_gt_d9
  have e : Real.exp 9 = Real.exp 1 ^ 9 := by rw [← Real.exp_natCast_mul]; norm_num
  rw [e]
  calc (4096 : ℝ) ≤ (2.7 : ℝ) ^ 9 := by norm_num
    _ ≤ Real.exp 1 ^ 9 := pow_le_pow_left₀ (by norm_num) (by linarith) 9

/-- **Theorem `thm:gapclass`** (D7 §1.1; proof in §6). Paper: D7 §1.1, Theorem
\ref{thm:gapclass} (label `thm:gapclass`): "Let `m ≥ 2`, `ρ ∈ ℤ` and `K ≥ 2`. There is a constant
`C_m`, depending only on `m`, such that there are infinitely many runs of `K` consecutive primes
`p_1 < ⋯ < p_K` with `p_K − p_1 ≤ exp(C_m K)` and `s(p_1) = ⋯ = s(p_K) ≡ ρ (mod m)`."

Here: a run of `K` consecutive primes is a set `S` of `K` primes containing every prime between
two of its elements (`ConsecRun`); "infinitely many" is "beyond every `N`".

Covered (Lean-checked): the whole deduction in D7 §6 from [May16, Theorem 3.1] (hypothesis
`May16Thm31Consecutive`, its last clause, with `α = 1`) and from the paper's verification of
[May16, Hypothesis 1] and of the density condition (hypothesis `Sec6Hyp1 m`): the choice
`k = ⌈exp(2CK)⌉`; the existence of `k` primes `k < h_1 < ⋯ < h_k < 2^M` with a common digit sum
and `2^M ≤ 1024 k²` (Chebyshev's bound from Mathlib and the pigeonhole principle); the
admissibility of the forms `2^M t + h_i`; the absence of carries; `δ = 1/2 > (log k)^{-1}`;
`C^{-1} δ log k ≥ K`; and `2^M ≤ exp(C_m K)` with `C_m = 4C + 5`.
Not covered: `Sec6Hyp1` (conditions (1)–(3) and density, which the paper proves from P1 =
`MMR19ThmA 2`, Bombieri–Vinogradov, Siegel–Walfisz and a Gelfond-type estimate), and [May16]. -/
theorem thm_gapclass (hMay : May16Thm31Consecutive) (m : ℕ) (hSec : Sec6Hyp1 m) :
    ∃ Cm : ℝ, ∀ ρ : ℤ, ∀ K : ℕ, 2 ≤ K → ∀ N : ℕ, ∃ S : Finset ℕ, S.card = K ∧ ConsecRun S ∧
      (∀ q ∈ S, N ≤ q) ∧ (∀ q ∈ S, ∀ q' ∈ S, (q' : ℝ) - q ≤ Real.exp (Cm * K)) ∧
      ∃ d : ℕ, (d : ℤ) ≡ ρ [ZMOD m] ∧ ∀ q ∈ S, s q = d := by
  classical
  obtain ⟨θ, hθ0, hθ1, hS⟩ := hSec
  obtain ⟨C, hC1, hC⟩ := hMay θ hθ0 hθ1
  refine ⟨4 * C + 5, fun ρ K hK N => ?_⟩
  have hKr : (2 : ℝ) ≤ K := by exact_mod_cast hK
  set k := ⌈Real.exp (2 * C * K)⌉₊ with hkdef
  have hkexp : Real.exp (2 * C * K) ≤ k := Nat.le_ceil _
  have hk_le : (k : ℝ) ≤ Real.exp (2 * C * K) + 1 :=
    (Nat.ceil_lt_add_one (Real.exp_pos _).le).le
  have h2CK : 4 ≤ 2 * C * K := by nlinarith
  have hexp1 : 2 * C * K + 1 ≤ Real.exp (2 * C * K) := by
    have := Real.add_one_le_exp (2 * C * K); linarith
  have hk5 : 5 ≤ k := by
    have : (5 : ℝ) ≤ k := by linarith
    exact_mod_cast this
  obtain ⟨M, c, Hs, hM8, hMb, hcard, hH⟩ := exists_primes_common_s k (by omega)
  have hHodd : ∀ h ∈ Hs, h % 2 = 1 ∧ h < 2 ^ M := by
    intro h hh
    obtain ⟨hp, hkh, hh2, -⟩ := hH h hh
    exact ⟨Nat.odd_iff.1 (hp.odd_of_ne_two (by omega)), hh2⟩
  have hne : Hs.Nonempty := card_pos.1 (by omega)
  obtain ⟨Kc, X₁, hX₁⟩ := hS M (ρ - c) Hs (by omega) hne hHodd
  have hLcard : (formsOf M Hs).card = k := by
    unfold formsOf
    rw [card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2)]
    exact hcard
  have hadm := admissible_formsOf (M := M) (by omega) hcard
    (fun h hh => ⟨(hH h hh).1, (hH h hh).2.1⟩)
  have hcoef : ∀ l ∈ formsOf M Hs, 1 ≤ l.1 ∧ 1 ≤ l.2 := by
    intro l hl
    unfold formsOf at hl
    obtain ⟨h, hh, rfl⟩ := mem_image.1 hl
    exact ⟨Nat.one_le_two_pow, by have := (hH h hh).2.1; omega⟩
  have hlead : ∃ a : ℕ, ∀ l ∈ formsOf M Hs, l.1 = a := by
    refine ⟨2 ^ M, fun l hl => ?_⟩
    unfold formsOf at hl
    obtain ⟨h, hh, rfl⟩ := mem_image.1 hl
    rfl
  have hCk : C ≤ ((formsOf M Hs).card : ℝ) := by rw [hLcard]; nlinarith
  have hlogk : 2 * C * K ≤ Real.log k := by
    have := Real.log_le_log (Real.exp_pos _) hkexp
    rwa [Real.log_exp] at this
  have hδ : 1 / Real.log ((formsOf M Hs).card : ℝ) < 1 / 2 := by
    rw [hLcard]
    exact one_div_lt_one_div_of_lt (by norm_num) (by linarith)
  obtain ⟨X₀, hX₀⟩ := hC (Aclass m (ρ - c)) (formsOf M Hs) 1 (1 / 2) Kc hadm hcoef hlead le_rfl
    hCk (by rw [hLcard]; omega) hδ
  set x := max (max X₀ X₁) (N + 1) with hx
  obtain ⟨hh1, hh2, hh3⟩ := hX₁ x (by omega)
  obtain ⟨n, hn, S, hSsub, hSrun, hScard⟩ := hX₀ x (by omega) hh1 hh2 hh3
  -- at least `K` primes
  have hKS : (K : ℝ) ≤ S.card := by
    rw [hLcard] at hScard
    have hCpos : 0 < C := by linarith
    have : (K : ℝ) = C⁻¹ * (1 / 2) * (2 * C * K) := by field_simp
    rw [this]
    refine le_trans ?_ hScard
    exact mul_le_mul_of_nonneg_left hlogk (by positivity)
  have hKS' : K ≤ S.card := by exact_mod_cast hKS
  obtain ⟨S', hS'sub, hS'run, hS'card⟩ := ConsecRun.shrink K (S.card - K) S (by omega) hSrun
  have hmemq : ∀ q ∈ S', ∃ h ∈ Hs, q = 2 ^ M * n + h := by
    intro q hq
    obtain ⟨l, hl, rfl⟩ := mem_image.1 (hSsub (hS'sub hq))
    unfold formsOf at hl
    obtain ⟨h, hh, rfl⟩ := mem_image.1 hl
    exact ⟨h, hh, rfl⟩
  rw [Ax, mem_filter, mem_Ico] at hn
  obtain ⟨⟨hxn, -⟩, -, hsn⟩ := hn
  refine ⟨S', hS'card, hS'run, ?_, ?_, s n + c, ?_, ?_⟩
  · intro q hq
    obtain ⟨h, -, rfl⟩ := hmemq q hq
    have : n ≤ 2 ^ M * n := Nat.le_mul_of_pos_left n (by positivity)
    omega
  · intro q hq q' hq'
    obtain ⟨h, hh, rfl⟩ := hmemq q hq
    obtain ⟨h', hh', rfl⟩ := hmemq q' hq'
    have hlt : h' < 2 ^ M := (hH h' hh').2.2.1
    have h1 : ((2 ^ M * n + h' : ℕ) : ℝ) - ((2 ^ M * n + h : ℕ) : ℝ) ≤ (2 ^ M : ℕ) := by
      push_cast
      have : (h' : ℝ) < 2 ^ M := by exact_mod_cast hlt
      have : (0 : ℝ) ≤ h := by positivity
      linarith
    refine h1.trans ?_
    have h2 : ((2 ^ M : ℕ) : ℝ) ≤ 1024 * (k : ℝ) ^ 2 := by exact_mod_cast hMb
    have hE1 : 1 ≤ Real.exp (2 * C * K) := Real.one_le_exp (by positivity)
    have h3 : (k : ℝ) ≤ 2 * Real.exp (2 * C * K) := by linarith
    have h4 : 1024 * (k : ℝ) ^ 2 ≤ 4096 * Real.exp (4 * C * K) := by
      have : Real.exp (4 * C * K) = Real.exp (2 * C * K) ^ 2 := by
        rw [← Real.exp_natCast_mul]; ring_nf
      rw [this]
      have hk0 : (0 : ℝ) ≤ k := by positivity
      nlinarith
    have h5 : 4096 * Real.exp (4 * C * K) ≤ Real.exp ((4 * C + 5) * K) := by
      calc 4096 * Real.exp (4 * C * K) ≤ Real.exp 9 * Real.exp (4 * C * K) :=
            mul_le_mul_of_nonneg_right exp_nine_ge (Real.exp_pos _).le
        _ = Real.exp (9 + 4 * C * K) := by rw [Real.exp_add]
        _ ≤ Real.exp ((4 * C + 5) * K) := Real.exp_le_exp.2 (by nlinarith)
    linarith
  · have := Int.ModEq.add_right (c : ℤ) hsn
    rw [sub_add_cancel] at this
    push_cast
    exact this
  · intro q hq
    obtain ⟨h, hh, rfl⟩ := hmemq q hq
    rw [s_pow_mul_add M n h (hH h hh).2.2.1, (hH h hh).2.2.2]

end D7Class
end DigitSums

#print axioms DigitSums.D7Class.F1_prime_dvd
#print axioms DigitSums.D7Class.F1_primeFactors
#print axioms DigitSums.D7Class.F1_totient
#print axioms DigitSums.D7Class.F1_B
#print axioms DigitSums.D7Class.Wp_eq
#print axioms DigitSums.D7Class.F2_size
#print axioms DigitSums.D7Class.F2_width
#print axioms DigitSums.D7Class.F3
#print axioms DigitSums.D7Class.F4_crt
#print axioms DigitSums.D7Class.F4_count
#print axioms DigitSums.D7Class.two_pow_le_mul_primeCounting
#print axioms DigitSums.D7Class.exists_primes_common_s
#print axioms DigitSums.D7Class.admissible_formsOf
#print axioms DigitSums.D7Class.thm_gapclass
