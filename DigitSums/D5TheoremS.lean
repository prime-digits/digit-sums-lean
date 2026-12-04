import DigitSums.D5SmallFreq
import DigitSums.D5TheoremJ

/-!
# D5, Section 9: Proposition F_q and Theorem S (a prime and a squarefree number) (package B6)

Paper: `papers/D5-prime-plus-integer/prime_plus_integer_every_n.tex` (staged copy in
`notes/round4-2026-11-25/papers-staging/D5-prime-plus-integer/`), Section `sec:sqfreesummand`
("A prime and a squarefree number"): Proposition F_q (environment `propFq`) and Theorem S
(environment `thmE`).

Part 1 (Proposition F_q, from P2 and Siegel–Walfisz):
* `wq q r u = Λ(u) 1[u ≡ r (mod q)]`, `Snq`, `NIq`, `psiq`: the weighted sums of F_q.
* `minor_arc_q`: P2 for the frequencies `δ + h/q` (the reduced-denominator argument of the proof).
* `transfer_q`: the weight `Λ(u)1[u ≡ r]` has the transfer property with constant `B₁L²`.
* `F2q_of`, `F3q_of`: the analogues of (F2), (F3) for this weight.
* `PropFqMain`, `propFq_main`: the error bound of Proposition F_q (pointwise and integrated).
* `PropFqSW`, `propFqSW_of_SW`: the clause `ψ_q(n) = ψ(n-1)/φ(q) + O(n e^{-c√L})`.
* `propFq_of_published`: both, from `VinogradovDavenport` and `SiegelWalfisz` only.

Part 2 (Theorem S): only partly formalized.
* `TheoremS`: the printed statement (a definition; **not proved here**).
* `musq_eq_one_iff`, `squarefree_sieve`: `μ²(m) = 1 ↔ m squarefree`; `μ²(m) = Σ_{d odd, d²∣m} μ(d)`
  for `4 ∤ m`.
* `norm_Snq_propB`, `norm_Snq_propBp`: Propositions B, B′ for `S_{n,q}` (uniform in the rotation).
* `norm_Snq_middle`, `norm_Snq_half`, `norm_Snq_outer`: the large frequencies with `K₂ = 300` and
  runs `≤ L/(1.3·10⁶ ln L) - 5`: `|S_{n,q}(α)| ≤ K_B n L^{-6}` for `η ≤ |α| ≤ 1/2`.
Not formalized: the assembly of the proof of Theorem S (the Möbius expansion into the classes
`u ≡ r_d (mod q_d)`, the truncation at `D₀ = L²`, the `d` with `(d, n) > 1`, the singular series
`Σ μ(d)/φ(q_d) ≥ c_n(0.7479 - O(L^{-2}))`, and the final count).

All parameters (`μ`, `λ₀`, `η`, `K`, `Z`, `Φ_n`, …) are those of `DigitSums.D5TheoremG`.

Status: Lean-checked (kernel); statement fidelity not yet refereed.
-/

namespace DigitSums.D5TheoremS

open Finset Real ArithmeticFunction DigitSums Chebyshev
open DigitSums.D5SmallFreq (P2C B1v Hn)

/-! ## Part 1: Proposition F_q -/

/-- The weight `Λ(u) 1[u ≡ r (mod q)]`. -/
noncomputable def wq (q r u : ℕ) : ℝ := if u % q = r % q then Λ u else 0

theorem wq_nonneg (q r u : ℕ) : 0 ≤ wq q r u := by
  unfold wq; split_ifs
  · exact vonMangoldt_nonneg
  · exact le_rfl

theorem wq_le (q r u : ℕ) : wq q r u ≤ Λ u := by
  unfold wq; split_ifs
  · exact le_rfl
  · exact vonMangoldt_nonneg

/-- The indicator of `u ≡ r (mod q)` as an average of additive characters. -/
theorem ind_eq_avg {q : ℕ} (hq : 0 < q) (r u : ℕ) :
    ((if u % q = r % q then 1 else 0 : ℝ) : ℂ) =
      (1 / q : ℂ) * ∑ h ∈ range q, ee ((h : ℝ) * (((u : ℤ) - r : ℤ) : ℝ) / q) := by
  rw [sum_ee_div hq]
  have hiff : ((q : ℤ) ∣ ((u : ℤ) - r)) ↔ u % q = r % q := by
    rw [← Nat.modEq_iff_dvd]; exact eq_comm
  by_cases h : u % q = r % q
  · simp only [h, hiff.2 h, ↓reduceIte]; push_cast
    rw [one_div_mul_cancel (by exact_mod_cast hq.ne')]
  · have h2 : ¬ ((q : ℤ) ∣ ((u : ℤ) - r)) := fun h' => h (hiff.1 h')
    simp [h, h2]

/-- **P2 at `δ + h/q`** (proof of Proposition F_q): for `δ = d/2^λ`, `d ≠ 0`,
`|d| 2^{μ/4} ≤ 2^λ`, and `q ≤ 4L⁴` whose `2`-part is at most `4`, the reduced denominator `q*` of
`δ + h/q` satisfies `2^{μ/4}/4 ≤ q* ≤ 2^λ q`, and P2 gives
`|Σ_{u ≤ n-1} Λ(u) e((δ + h/q)u)| ≤ 3C₂L⁶X2^{-μ/8}` (`μ ≥ 3`, `L ≥ 2`). -/
theorem minor_arc_h {C₂ : ℝ} (hP2 : P2C C₂) (hC : 0 ≤ C₂) {L lam μ n q : ℕ} {d : ℤ} (h : ℤ)
    (hd0 : d ≠ 0) (hdq : (|d| : ℝ) * 2 ^ ((μ : ℝ) / 4) ≤ 2 ^ lam) (hlam : lam + μ ≤ L)
    (hn : n ≤ 2 ^ L) (hP : (2 : ℝ) ^ ((μ : ℝ) / 8) ≤ ((2 : ℝ) ^ L) ^ ((1 : ℝ) / 5))
    (hμ : 3 ≤ μ) (hL : 2 ≤ L) (hq1 : 1 ≤ q) (hqL : (q : ℝ) ≤ 4 * (L : ℝ) ^ 4)
    (hq2 : ∃ e m : ℕ, e ≤ 2 ∧ Odd m ∧ q = 2 ^ e * m) :
    ‖∑ u ∈ Icc 1 (n - 1), (Λ u : ℂ) * ee (((d : ℝ) / 2 ^ lam + (h : ℝ) / q) * u)‖ ≤
      B1v C₂ L μ * (L : ℝ) ^ 2 := by
  set w : ℝ := (2 : ℝ) ^ ((μ : ℝ) / 8) with hw
  set X : ℝ := (2 : ℝ) ^ L with hX
  have hw0 : 0 < w := by positivity
  have hX0 : 0 < X := by positivity
  have hB : B1v C₂ L μ * (L : ℝ) ^ 2 = 3 * C₂ * (L : ℝ) ^ 6 * (X / w) := by
    rw [B1v, hX, hw, neg_div, Real.rpow_neg (by norm_num)]; ring
  have hB0 : 0 ≤ B1v C₂ L μ * (L : ℝ) ^ 2 := by rw [hB]; positivity
  rcases lt_or_ge (n - 1) 2 with hsmall | hbig
  · rw [D5SmallFreq.sum_Lambda_small hsmall]; simpa using hB0
  -- the rational frequency and its reduced form
  obtain ⟨t, m, hm, hdm⟩ := Nat.exists_eq_two_pow_mul_odd (Int.natAbs_ne_zero.2 hd0)
  obtain ⟨e, m', he2, hm', hqe⟩ := hq2
  have hm1 : 1 ≤ m := hm.pos
  have hdabs : |(d : ℝ)| = 2 ^ t * m := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, hdm]; push_cast; ring
  have h2t : (2 : ℝ) ^ t ≤ |(d : ℝ)| := by
    rw [hdabs]; have : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    nlinarith [pow_pos (two_pos (α := ℝ)) t]
  have hw2 : w ^ 2 = (2 : ℝ) ^ ((μ : ℝ) / 4) := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; push_cast; ring
  have htl : t ≤ lam := by
    have h1w : 1 ≤ w ^ 2 := by rw [hw2]; exact Real.one_le_rpow (by norm_num) (by positivity)
    have : (2 : ℝ) ^ t ≤ 2 ^ lam := by nlinarith [abs_nonneg (d : ℝ)]
    exact (pow_le_pow_iff_right₀ (by norm_num)).1 this
  have h2lt : w ^ 2 * 2 ^ t ≤ 2 ^ lam := by
    rw [hw2]; calc 2 ^ ((μ : ℝ) / 4) * (2 : ℝ) ^ t ≤ 2 ^ ((μ : ℝ) / 4) * |(d : ℝ)| := by gcongr
      _ ≤ _ := by linarith
  set β : ℚ := ((d * q + h * 2 ^ lam : ℤ) : ℚ) / ((2 ^ lam * q : ℕ) : ℚ) with hβ
  set a : ℤ := β.num with ha
  set Q : ℕ := β.den with hQ
  have hQ1 : 1 ≤ Q := β.den_pos
  have hcop : IsCoprime a (Q : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    have := β.reduced
    rw [Int.gcd, Int.natAbs_natCast]; exact this
  have hβR : ((a : ℝ) / Q) = (d : ℝ) / 2 ^ lam + (h : ℝ) / q := by
    have e1 : ((a : ℝ) / Q) = ((β : ℚ) : ℝ) := by
      rw [ha, hQ]; exact_mod_cast (congrArg (fun z : ℚ => (z : ℝ)) (Rat.num_div_den β))
    rw [e1, hβ]; push_cast
    have : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
    field_simp
  -- `Q ∣ 2^λ q` and `2^{λ-t} ∣ 4 Q`
  have hQdvd : Q ∣ 2 ^ lam * q := by
    have := Rat.den_dvd (d * q + h * 2 ^ lam) ((2 ^ lam * q : ℕ) : ℤ)
    rw [hQ, hβ]
    have e2 : ((d * q + h * 2 ^ lam : ℤ) : ℚ) / ((2 ^ lam * q : ℕ) : ℚ) =
        Rat.divInt (d * q + h * 2 ^ lam) ((2 ^ lam * q : ℕ) : ℤ) := by
      rw [Rat.divInt_eq_div]; push_cast; rfl
    rw [e2]; exact_mod_cast this
  have hQle : (Q : ℝ) ≤ 2 ^ lam * q := by
    have := Nat.le_of_dvd (by positivity) hQdvd; exact_mod_cast this
  have hQlow : w ^ 2 ≤ 4 * Q := by
    have hmul : β * Q = a := by rw [ha, hQ]; exact Rat.mul_den_eq_num β
    have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
    have hZ : (d * q + h * 2 ^ lam) * (Q : ℤ) = a * (2 ^ lam * q) := by
      have : ((d * q + h * 2 ^ lam : ℤ) : ℚ) * Q = (a : ℚ) * ((2 ^ lam * q : ℕ) : ℚ) := by
        rw [← hmul, hβ]; field_simp
      exact_mod_cast this
    have hdv : ((2 ^ lam : ℕ) : ℤ) ∣ d * q * Q := by
      refine ⟨a * q - h * Q, ?_⟩; push_cast; linear_combination hZ
    have hdvN : 2 ^ lam ∣ (2 ^ t * m) * (2 ^ e * m') * Q := by
      have := Int.natAbs_dvd_natAbs.2 hdv
      rw [Int.natAbs_mul, Int.natAbs_mul, hdm, Int.natAbs_natCast, Int.natAbs_natCast,
        Int.natAbs_natCast, hqe] at this
      exact this
    have hsplit : 2 ^ lam = 2 ^ t * 2 ^ (lam - t) := by rw [← pow_add]; congr 1; omega
    rw [hsplit, show (2 ^ t * m) * (2 ^ e * m') * Q = 2 ^ t * ((m * m') * (2 ^ e * Q)) by ring]
      at hdvN
    have h1 := Nat.dvd_of_mul_dvd_mul_left (by positivity) hdvN
    have hco : Nat.Coprime (2 ^ (lam - t)) (m * m') :=
      (Nat.coprime_two_left.2 (hm.mul hm')).pow_left _
    have h2 := hco.dvd_of_dvd_mul_left h1
    have h3 : 2 ^ (lam - t) ≤ 2 ^ e * Q := Nat.le_of_dvd (by positivity) h2
    have h4 : 2 ^ e * Q ≤ 4 * Q := by
      have : 2 ^ e ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) he2
      nlinarith
    have h5 : ((2 ^ (lam - t) : ℕ) : ℝ) ≤ 4 * Q := by exact_mod_cast h3.trans h4
    have h6 : (2 : ℝ) ^ lam = 2 ^ t * 2 ^ (lam - t) := by exact_mod_cast hsplit
    push_cast at h5
    have : w ^ 2 * 2 ^ t ≤ 2 ^ t * 2 ^ (lam - t) := by rw [← h6]; exact h2lt
    have ht0 : (0 : ℝ) < 2 ^ t := by positivity
    nlinarith
  -- apply P2
  set N : ℝ := ((n - 1 : ℕ) : ℝ) with hN
  have hN2 : (2 : ℝ) ≤ N := by rw [hN]; exact_mod_cast hbig
  have hNX : N ≤ X := by
    rw [hN, hX]; have : ((n - 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
    exact this.trans (by exact_mod_cast hn)
  have hP2' := hP2 ((a : ℝ) / Q) a Q hQ1 hcop (by simp) N hN2
  rw [hN, Nat.floor_natCast, hβR] at hP2'
  refine hP2'.trans ?_
  rw [← hN, hB]
  have hlogN : Real.log N ≤ L := by
    have h1 : Real.log N ≤ Real.log X := Real.log_le_log (by linarith) hNX
    rw [hX, Real.log_pow] at h1
    have : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
    nlinarith [Nat.cast_nonneg (α := ℝ) L]
  have hlog0 : 0 ≤ Real.log N := Real.log_nonneg (by linarith)
  have hLr : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hQ0 : (0 : ℝ) < Q := by exact_mod_cast hQ1
  have t1 : N / Real.sqrt Q ≤ 2 * (X / w) := by
    have hsq : w / 2 ≤ Real.sqrt Q := by
      rw [Real.le_sqrt (by positivity) hQ0.le]; nlinarith
    calc N / Real.sqrt Q ≤ X / (w / 2) := div_le_div₀ hX0.le hNX (by positivity) hsq
      _ = 2 * (X / w) := by field_simp
  have t2 : N ^ (4 / 5 : ℝ) ≤ X / w := by
    rw [le_div_iff₀ hw0]
    calc N ^ (4 / 5 : ℝ) * w ≤ X ^ (4 / 5 : ℝ) * X ^ ((1 : ℝ) / 5) := by
          gcongr
      _ = X := by rw [← Real.rpow_add hX0]; norm_num
  have t3 : Real.sqrt N * Real.sqrt Q ≤ (L : ℝ) ^ 2 * (X / w) := by
    rw [← Real.sqrt_mul (by linarith), Real.sqrt_le_left (by positivity), mul_pow, div_pow,
      hw2]
    have h4 : 4 * (2 : ℝ) ^ ((μ : ℝ) / 4) ≤ 2 ^ μ := by
      have e1 : (2 : ℝ) ^ μ = 2 ^ ((μ : ℝ) / 4) * 2 ^ ((3 * μ : ℝ) / 4) := by
        rw [← Real.rpow_add (by norm_num), ← Real.rpow_natCast]; congr 1; ring
      have e2 : (4 : ℝ) ≤ 2 ^ ((3 * μ : ℝ) / 4) := by
        have : (2 : ℝ) ≤ (3 * μ : ℝ) / 4 := by
          have : (3 : ℝ) ≤ μ := by exact_mod_cast hμ
          linarith
        calc (4 : ℝ) = 2 ^ (2 : ℝ) := by norm_num
          _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) this
      have hp : (0 : ℝ) ≤ 2 ^ ((μ : ℝ) / 4) := by positivity
      have := mul_le_mul_of_nonneg_left e2 hp
      rw [e1]; linarith
    have h5 : (2 : ℝ) ^ lam * 2 ^ μ ≤ X := by
      have h6 : (2 : ℝ) ^ (lam + μ) ≤ 2 ^ L := pow_le_pow_right₀ (by norm_num) hlam
      rw [pow_add] at h6; rw [hX]; exact h6
    have hqL' : (q : ℝ) ≤ 4 * (L : ℝ) ^ 4 := hqL
    have hp0 : (0 : ℝ) < 2 ^ ((μ : ℝ) / 4) := by positivity
    rw [← mul_div_assoc, le_div_iff₀ hp0]
    calc N * Q * 2 ^ ((μ : ℝ) / 4) ≤ X * (2 ^ lam * (4 * (L : ℝ) ^ 4)) * 2 ^ ((μ : ℝ) / 4) := by
          gcongr; exact hQle.trans (by gcongr)
      _ = (L : ℝ) ^ 4 * X * (2 ^ lam * (4 * 2 ^ ((μ : ℝ) / 4))) := by ring
      _ ≤ (L : ℝ) ^ 4 * X * (2 ^ lam * 2 ^ μ) := by gcongr
      _ ≤ (L : ℝ) ^ 4 * X * X := by gcongr
      _ = ((L : ℝ) ^ 2) ^ 2 * X ^ 2 := by ring
  have hL4 : Real.log N ^ 4 ≤ (L : ℝ) ^ 4 := pow_le_pow_left₀ hlog0 hlogN 4
  have hXw : 0 ≤ X / w := by positivity
  calc C₂ * Real.log N ^ 4 * (N / Real.sqrt Q + N ^ (4 / 5 : ℝ) + Real.sqrt N * Real.sqrt Q)
      ≤ C₂ * (L : ℝ) ^ 4 * (2 * (X / w) + X / w + (L : ℝ) ^ 2 * (X / w)) := by
        have : 0 ≤ N / Real.sqrt Q + N ^ (4 / 5 : ℝ) + Real.sqrt N * Real.sqrt Q := by positivity
        gcongr
    _ ≤ 3 * C₂ * (L : ℝ) ^ 6 * (X / w) := by
        have h22 : (2 : ℝ) * 2 ≤ (L : ℝ) * L := mul_le_mul hLr hLr (by norm_num) (by linarith)
        have : (3 : ℝ) ≤ 2 * (L : ℝ) ^ 2 := by rw [sq]; linarith
        have h6 : C₂ * (L : ℝ) ^ 4 * (2 * (X / w) + X / w + (L : ℝ) ^ 2 * (X / w)) =
          C₂ * (L : ℝ) ^ 4 * (X / w) * (3 + (L : ℝ) ^ 2) := by ring
        rw [h6, show 3 * C₂ * (L : ℝ) ^ 6 * (X / w) = C₂ * (L : ℝ) ^ 4 * (X / w) * (3 * (L : ℝ) ^ 2)
          by ring]
        gcongr; linarith

/-- `Λ(u)1[u ≡ r] e(δu)` summed: an average over `h` of the sums of `minor_arc_h`. -/
theorem sum_wq_eq {q : ℕ} (hq : 0 < q) (r n : ℕ) (δ : ℝ) :
    ∑ u ∈ Icc 1 (n - 1), (wq q r u : ℂ) * ee (δ * u) =
      (1 / q : ℂ) * ∑ h ∈ range q, ee (-((h : ℝ) * r / q)) *
        ∑ u ∈ Icc 1 (n - 1), (Λ u : ℂ) * ee ((δ + (h : ℝ) / q) * u) := by
  have hw : ∀ u, (wq q r u : ℂ) = (Λ u : ℂ) * ((if u % q = r % q then 1 else 0 : ℝ) : ℂ) := by
    intro u; unfold wq; split_ifs <;> simp
  simp_rw [hw, ind_eq_avg hq, mul_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun h _ => sum_congr rfl fun u _ => ?_
  have : ee ((h : ℝ) * (((u : ℤ) - r : ℤ) : ℝ) / q) * ee (δ * u) =
      ee (-((h : ℝ) * r / q)) * ee ((δ + (h : ℝ) / q) * u) := by
    rw [← ee_add, ← ee_add]; congr 1; push_cast; ring
  calc (Λ u : ℂ) * ((1 / q : ℂ) * ee ((h : ℝ) * (((u : ℤ) - r : ℤ) : ℝ) / q)) * ee (δ * u)
      = (1 / q : ℂ) * ((Λ u : ℂ) * (ee ((h : ℝ) * (((u : ℤ) - r : ℤ) : ℝ) / q) * ee (δ * u))) := by
        ring
    _ = _ := by rw [this]; ring

/-- **Minor arcs for the weight `Λ(u)1[u ≡ r (mod q)]`** (proof of Proposition F_q). -/
theorem minor_arc_q {C₂ : ℝ} (hP2 : P2C C₂) (hC : 0 ≤ C₂) {L lam μ n q : ℕ} {d : ℤ} (r : ℕ)
    (hd0 : d ≠ 0) (hdq : (|d| : ℝ) * 2 ^ ((μ : ℝ) / 4) ≤ 2 ^ lam) (hlam : lam + μ ≤ L)
    (hn : n ≤ 2 ^ L) (hP : (2 : ℝ) ^ ((μ : ℝ) / 8) ≤ ((2 : ℝ) ^ L) ^ ((1 : ℝ) / 5))
    (hμ : 3 ≤ μ) (hL : 2 ≤ L) (hq1 : 1 ≤ q) (hqL : (q : ℝ) ≤ 4 * (L : ℝ) ^ 4)
    (hq2 : ∃ e m : ℕ, e ≤ 2 ∧ Odd m ∧ q = 2 ^ e * m) :
    ‖∑ u ∈ Icc 1 (n - 1), (wq q r u : ℂ) * ee ((d : ℝ) * u / 2 ^ lam)‖ ≤
      B1v C₂ L μ * (L : ℝ) ^ 2 := by
  have hq0 : 0 < q := by omega
  have e : ∀ u : ℕ, ee ((d : ℝ) * u / 2 ^ lam) = ee (((d : ℝ) / 2 ^ lam) * u) := fun u => by
    congr 1; ring
  simp_rw [e]
  rw [sum_wq_eq hq0]
  set B := B1v C₂ L μ * (L : ℝ) ^ 2
  have hB : ∀ h ∈ range q, ‖ee (-((h : ℝ) * r / q)) *
      ∑ u ∈ Icc 1 (n - 1), (Λ u : ℂ) * ee ((((d : ℝ) / 2 ^ lam) + (h : ℝ) / q) * u)‖ ≤ B := by
    intro h _
    rw [norm_mul, norm_ee, one_mul]
    have := minor_arc_h hP2 hC (h : ℤ) hd0 hdq hlam hn hP hμ hL hq1 hqL hq2
    rw [Int.cast_natCast] at this
    exact this
  rw [norm_mul]
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq0
  have h1 : ‖(1 / q : ℂ)‖ = 1 / q := by
    rw [norm_div, norm_one, Complex.norm_natCast]
  rw [h1]
  calc 1 / (q : ℝ) * ‖∑ h ∈ range q, _‖ ≤ 1 / (q : ℝ) * ∑ h ∈ range q, B := by
        gcongr; exact (norm_sum_le _ _).trans (sum_le_sum hB)
    _ = B := by rw [sum_const, card_range, nsmul_eq_mul]; field_simp

/-- `ω_n[e(k·(u, v)/2^λ)]` for a general weight `ω`. -/
theorem Om_ph_gen (ω : ℕ → ℝ) (lam n : ℕ) (k : ℤ × ℤ) :
    D5SmallFreq.Om ω n (D5SmallFreq.ph lam k) = ee ((k.2 : ℝ) * n / 2 ^ lam) *
      ∑ u ∈ Icc 1 (n - 1), (ω u : ℂ) * ee ((((k.1 - k.2 : ℤ)) : ℝ) * u / 2 ^ lam) := by
  unfold D5SmallFreq.Om D5SmallFreq.ph
  rw [mul_sum]
  refine sum_congr rfl fun u hu => ?_
  rw [mem_Icc] at hu
  rw [Nat.cast_sub (by omega), mul_left_comm, ← ee_add]
  congr 2
  push_cast; ring

/-- **Transfer property of `Λ(u)1[u ≡ r (mod q)]`** (proof of Proposition F_q): constant
`B₁L² = 3C₂L⁶X2^{-μ/8}`, for the numerators `R` with `2R·2^{μ/4} ≤ 2^λ`, `q ≤ 4L⁴` with
`2`-part at most `4`, `μ ≥ 3`, `L ≥ 2`, `λ + μ ≤ L`, `P ≤ X^{1/5}`. -/
theorem transfer_q {C₂ : ℝ} (hP2 : P2C C₂) (hC : 0 ≤ C₂) {L lam μ R n q : ℕ} (r : ℕ)
    (hμ : 3 ≤ μ) (hR : (2 * R : ℝ) * 2 ^ ((μ : ℝ) / 4) ≤ 2 ^ lam) (hlam : lam + μ ≤ L)
    (hn : n ≤ 2 ^ L) (hP : (2 : ℝ) ^ ((μ : ℝ) / 8) ≤ ((2 : ℝ) ^ L) ^ ((1 : ℝ) / 5))
    (hL : 2 ≤ L) (hq1 : 1 ≤ q) (hqL : (q : ℝ) ≤ 4 * (L : ℝ) ^ 4)
    (hq2 : ∃ e m : ℕ, e ≤ 2 ∧ Odd m ∧ q = 2 ^ e * m) :
    D5SmallFreq.Transfer lam R n (wq q r) (B1v C₂ L μ * (L : ℝ) ^ 2) := by
  intro F M ⟨S, c, hS, hF, hM⟩
  have hFe : F = fun u v => ∑ k ∈ S, c k * D5SmallFreq.ph lam k u v := by
    funext u v; exact hF u v
  have hB0 : 0 ≤ B1v C₂ L μ * (L : ℝ) ^ 2 := by unfold B1v; positivity
  have h1μ : (1 : ℝ) < 2 ^ ((μ : ℝ) / 4) :=
    Real.one_lt_rpow (by norm_num) (by
      have : (3 : ℝ) ≤ μ := by exact_mod_cast hμ
      linarith)
  have hk : ∀ k ∈ S, ‖D5SmallFreq.Dl lam (wq q r) n (D5SmallFreq.ph lam k)‖ ≤
      B1v C₂ L μ * (L : ℝ) ^ 2 := by
    intro k hkS
    unfold D5SmallFreq.Dl
    rw [Om_ph_gen, D5SmallFreq.En_ph]
    by_cases h : k.1 = k.2
    · rw [h, sub_self]
      simp only [Int.cast_zero, zero_mul, zero_div, ee_zero, mul_one, dvd_zero, if_true]
      unfold D5SmallFreq.Sig
      push_cast
      rw [sub_eq_zero.2 (by ring), norm_zero]; exact hB0
    · have hd0 : k.1 - k.2 ≠ 0 := sub_ne_zero.2 h
      have hkR := hS k hkS
      have hdR : (|((k.1 - k.2 : ℤ) : ℝ)|) ≤ 2 * R := by
        rw [← Int.cast_abs]
        have : |k.1 - k.2| ≤ 2 * (R : ℤ) := by
          have := abs_sub k.1 k.2; linarith [hkR.1, hkR.2]
        exact_mod_cast this
      have hq : (|((k.1 - k.2 : ℤ) : ℝ)|) * 2 ^ ((μ : ℝ) / 4) ≤ 2 ^ lam :=
        (mul_le_mul_of_nonneg_right hdR (by positivity)).trans hR
      have hnd : ¬ ((2 ^ lam : ℕ) : ℤ) ∣ (k.1 - k.2) := by
        intro hdv
        have h1 : (1 : ℝ) ≤ |((k.1 - k.2 : ℤ) : ℝ)| := by
          rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hd0
        have h2 : ((2 ^ lam : ℕ) : ℤ) ≤ |k.1 - k.2| :=
          Int.le_of_dvd (abs_pos.2 hd0) ((dvd_abs _ _).2 hdv)
        have h3 : (2 : ℝ) ^ lam ≤ |((k.1 - k.2 : ℤ) : ℝ)| := by
          rw [← Int.cast_abs]; exact_mod_cast h2
        nlinarith
      rw [if_neg hnd, mul_zero, mul_zero, sub_zero, norm_mul, norm_ee, one_mul]
      exact minor_arc_q hP2 hC r hd0 hq hlam hn hP hμ hL hq1 hqL hq2
  rw [hFe, D5SmallFreq.Dl_sum]
  simp_rw [D5SmallFreq.Dl_smul]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ k ∈ S, ‖c k * D5SmallFreq.Dl lam (wq q r) n (D5SmallFreq.ph lam k)‖
      ≤ ∑ k ∈ S, ‖c k‖ * (B1v C₂ L μ * (L : ℝ) ^ 2) := by
        refine sum_le_sum fun k hkS => ?_
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hk k hkS) (norm_nonneg _)
    _ = (B1v C₂ L μ * (L : ℝ) ^ 2) * ∑ k ∈ S, ‖c k‖ := by rw [← sum_mul, mul_comm]
    _ ≤ (B1v C₂ L μ * (L : ℝ) ^ 2) * M := mul_le_mul_of_nonneg_left hM hB0

/-! ### The sums of Proposition F_q -/

open DigitSums.D5TheoremG

/-- `S_{n,q}(γ) = Σ_{u ≤ n-1, u ≡ r (mod q)} Λ(u) e(γ D(u))`, `D(u) = s(u) - s(n-u)`. -/
noncomputable def Snq (q r n : ℕ) (γ : ℝ) : ℂ :=
  ∑ u ∈ Ioo 0 n, (wq q r u : ℂ) * ee (γ * ((s u : ℝ) - s (n - u)))

/-- The same with `s_I` in place of `s` (the analogue of `𝒩_I`). -/
noncomputable def NIq (L q r n : ℕ) (γ : ℝ) : ℂ :=
  ∑ u ∈ Ioo 0 n, (wq q r u : ℂ) * ee (γ * ((sI L u : ℝ) - sI L (n - u)))

/-- `ψ_q(n) = S_{n,q}(0) = Σ_{u ≤ n-1, u ≡ r (mod q)} Λ(u)`. -/
noncomputable def psiq (q r n : ℕ) : ℝ := ∑ u ∈ Ioo 0 n, wq q r u

theorem psiq_nonneg (q r n : ℕ) : 0 ≤ psiq q r n := sum_nonneg fun u _ => wq_nonneg q r u

theorem Snq_zero (q r n : ℕ) : Snq q r n 0 = (psiq q r n : ℂ) := by
  unfold Snq psiq; push_cast; simp

/-- **(F2) for the weight `Λ(u)1[u ≡ r]`** (proved pointwise in `u`, as the paper says):
`|S_{n,q}(γ) - 𝒩_{I,q}(γ)| ≤ 8πημ ψ_q(n)` for `|γ| ≤ η`, `n ≤ X`, `2μ ≤ L`. -/
theorem F2q_of {K₂ : ℝ} {L : ℕ} (hL : 2 * mu L ≤ L) (q r : ℕ) {γ : ℝ} (hγ : |γ| ≤ eta K₂ L)
    {n : ℕ} (hn : n ≤ 2 ^ L) :
    ‖Snq q r n γ - NIq L q r n γ‖ ≤ 8 * π * eta K₂ L * mu L * psiq q r n := by
  set η := eta K₂ L
  set μ := mu L
  have hη : 0 ≤ η := (abs_nonneg _).trans hγ
  unfold Snq NIq psiq
  rw [← sum_sub_distrib, mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun u hu => ?_)
  rw [mem_Ioo] at hu
  have hu2 : u < 2 ^ L := by omega
  have hv2 : n - u < 2 ^ L := by omega
  obtain ⟨a1, a2⟩ := D5SmallFreq.s_sub_sI hu2 hL
  obtain ⟨b1, b2⟩ := D5SmallFreq.s_sub_sI hv2 hL
  rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (wq_nonneg q r u)]
  have hdiff : ‖ee (γ * ((s u : ℝ) - s (n - u))) -
      ee (γ * ((sI L u : ℝ) - sI L (n - u)))‖ ≤ 8 * π * η * μ := by
    set A : ℝ := (s u : ℝ) - sI L u
    set B : ℝ := (s (n - u) : ℝ) - sI L (n - u)
    have hA0 : 0 ≤ A := by
      have : (sI L u : ℝ) ≤ s u := by exact_mod_cast a1
      simp only [A]; linarith
    have hB0 : 0 ≤ B := by
      have : (sI L (n - u) : ℝ) ≤ s (n - u) := by exact_mod_cast b1
      simp only [B]; linarith
    have hA1 : A ≤ 2 * μ := by
      simp only [A]; rw [← Nat.cast_sub a1]; exact_mod_cast a2
    have hB1 : B ≤ 2 * μ := by
      simp only [B]; rw [← Nat.cast_sub b1]; exact_mod_cast b2
    have e : ee (γ * ((s u : ℝ) - s (n - u))) =
        ee (γ * ((sI L u : ℝ) - sI L (n - u))) * ee (γ * (A - B)) := by
      rw [← ee_add]; congr 1; simp only [A, B]; ring
    rw [e, show ∀ z w : ℂ, z * w - z = z * (w - 1) from fun z w => by ring, norm_mul, norm_ee,
      one_mul]
    refine (norm_ee_sub_one_le' _).trans ?_
    rw [abs_mul]
    have hAB : |A - B| ≤ 2 * μ := abs_le.2 ⟨by linarith, by linarith⟩
    have : |γ| * |A - B| ≤ η * (2 * μ) := mul_le_mul hγ hAB (abs_nonneg _) hη
    have hμ0 : (0 : ℝ) ≤ μ := Nat.cast_nonneg _
    calc 2 * π * (|γ| * |A - B|) ≤ 2 * π * (η * (2 * μ)) := by gcongr
      _ ≤ 8 * π * η * μ := by nlinarith [Real.pi_pos, mul_nonneg hη hμ0]
  calc wq q r u * ‖_‖ ≤ wq q r u * (8 * π * η * μ) :=
        mul_le_mul_of_nonneg_left hdiff (wq_nonneg q r u)
    _ = _ := by ring

theorem NIq_link (L q r n : ℕ) (γ : ℝ) :
    NIq L q r n γ = D5SmallFreq.Om (wq q r) n
      (fun u v => ee (D5SmallFreq.Xi (mu L) (lam0 L) γ (-γ) u v)) := by
  unfold NIq D5SmallFreq.Om
  rw [D5SmallFreq.Ioo_eq_Icc]
  refine sum_congr rfl fun u _ => ?_
  dsimp only
  rw [D5SmallFreq.Xi_neg, D5SmallFreq.sI_link, D5SmallFreq.sI_link]

theorem psiq_link (q r n : ℕ) : psiq q r n = D5SmallFreq.Sig (wq q r) n := by
  unfold psiq D5SmallFreq.Sig; rw [D5SmallFreq.Ioo_eq_Icc]

/-- **(F3) for the weight `Λ(u)1[u ≡ r]`** (Proposition 8 of IIb, `D5SmallFreq.prop_moments`,
applied to this weight, with the transfer constant `B₁L²` of `transfer_q`): for `|γ| ≤ η`,
`n ≤ X`, `|𝒩_{I,q}(γ) - ψ_q(n)Φ_n(γ)| ≤ (4L⁻³ + 12K²Z^{2K}2^{-μ/4})ψ_q(n) + 12K²Z^{2K}B₁L²`,
under the conditions of `D5SmallFreq.F3_of` and `μ ≥ 3`, `q ≤ 4L⁴` with `2`-part at most `4`. -/
theorem F3q_of {C₂ K₂ : ℝ} {L : ℕ} (hP2 : P2C C₂) (hC : 0 ≤ C₂)
    (hμ3 : 3 ≤ mu L) (hμL : 2 * mu L < L)
    (hR : (2 * ((Kpar K₂ L * Hn L * 2 ^ (lam0 L - mu L) : ℕ) : ℝ)) *
      2 ^ ((mu L : ℝ) / 4) ≤ 2 ^ lam0 L)
    (hP : (2 : ℝ) ^ ((mu L : ℝ) / 8) ≤ ((2 : ℝ) ^ L) ^ ((1 : ℝ) / 5))
    (hK : 1 ≤ Kpar K₂ L)
    (hM1 : 4 * π ^ 2 * Real.exp 1 ^ 2 * (ell L : ℕ) * eta K₂ L ^ 2 ≤
      Kpar K₂ L ∧ 3 * Real.log L ≤ Kpar K₂ L)
    (hM2 : 1 ≤ Zpar K₂ L ∧ 3 / 2 ≤ astar L) {q : ℕ} (r : ℕ) (hq1 : 1 ≤ q)
    (hqL : (q : ℝ) ≤ 4 * (L : ℝ) ^ 4) (hq2 : ∃ e m : ℕ, e ≤ 2 ∧ Odd m ∧ q = 2 ^ e * m)
    {γ : ℝ} (hγ : |γ| ≤ eta K₂ L) {n : ℕ} (hn : n ≤ 2 ^ L) :
    ‖NIq L q r n γ - (psiq q r n : ℂ) * Phi L n γ‖ ≤
      (4 * ((L : ℝ) ^ 3)⁻¹ + 12 * (Kpar K₂ L : ℝ) ^ 2 * Zpar K₂ L ^ (2 * Kpar K₂ L) *
          (2 : ℝ) ^ (-(mu L : ℝ) / 4)) * psiq q r n +
        12 * (Kpar K₂ L : ℝ) ^ 2 * Zpar K₂ L ^ (2 * Kpar K₂ L) * (B1 C₂ L * (L : ℝ) ^ 2) := by
  have hL2 : 2 ≤ L := by omega
  have hL : 1 ≤ L := by omega
  have hlam : lam0 L + mu L ≤ L := by unfold lam0; omega
  have hml : mu L < lam0 L := by unfold lam0; omega
  have hT := transfer_q hP2 hC r hμ3 hR hlam hn hP hL2 hq1 hqL hq2
  have hM1' : 4 * π ^ 2 * Real.exp 1 ^ 2 * ((lam0 L - mu L : ℕ) : ℝ) *
      eta K₂ L ^ 2 ≤ Kpar K₂ L ∧ 3 * Real.log L ≤ Kpar K₂ L := by
    rw [D5SmallFreq.ell_link]; exact hM1
  have hM2' : 1 ≤ D5SmallFreq.Zp (Hn L) (lam0 L) (mu L) (eta K₂ L) ∧
      3 / 2 ≤ D5SmallFreq.astar (Hn L) := by
    rw [D5SmallFreq.Zp_link, D5SmallFreq.astar_link]; exact hM2
  have h2 : |-γ| ≤ eta K₂ L := by rw [abs_neg]; exact hγ
  have := D5SmallFreq.prop_moments (wq_nonneg q r) hT hml hK hL hM1' hM2'
    (D5SmallFreq.M3_of L) hγ h2
  rw [D5SmallFreq.Zp_link] at this
  rw [NIq_link, D5SmallFreq.Phi_link, ← D5SmallFreq.En_Xi_link, psiq_link]
  refine this.trans (le_of_eq ?_)
  rw [div_eq_mul_inv, D5SmallFreq.B1_link]

/-! ### The conditions on `L` (copied from `D5SmallFreq.propF_at_L`, whose proof derives them) -/

open DigitSums.D5SmallFreq in
set_option maxHeartbeats 4000000 in
/-- The conditions on `L` used by `F3q_of`, under the explicit "large `L`" hypotheses of
`D5SmallFreq.propF_at_L` (the proof is that of `propF_at_L`, stopped before (E1), (E4)). -/
theorem conds_at_L {C₂ K₂ : ℝ} {L : ℕ} (hC : 0 ≤ C₂) (hK2 : 0 < K₂)
    (ht2 : 2 ≤ Real.log L)
    (htA : 1 / (2 * π ^ 2 * K₂ ^ 2) ≤ Real.log L)
    (htB : 4 * (cK K₂ + 1) / 0.34 ≤ Real.log L ^ 2)
    (htC : (Cq K₂ + 1) / 0.08 ≤ Real.log L)
    (hL1 : 20 * Real.log L ^ 3 ≤ L)
    (hL2 : 16 * K₂ ^ 2 * Real.log L ≤ L)
    (hL3 : 6 * π * Real.log L ^ 3 ≤ L)
    (hL5 : 3600 * C₂ + 1800 ≤ L) :
    3 ≤ D5TheoremG.mu L ∧ 2 * D5TheoremG.mu L < L ∧
    (2 * ((D5TheoremG.Kpar K₂ L * Hn L * 2 ^ (D5TheoremG.lam0 L - D5TheoremG.mu L) : ℕ) : ℝ)) *
      2 ^ ((D5TheoremG.mu L : ℝ) / 4) ≤ 2 ^ D5TheoremG.lam0 L ∧
    (2 : ℝ) ^ ((D5TheoremG.mu L : ℝ) / 8) ≤ ((2 : ℝ) ^ L) ^ ((1 : ℝ) / 5) ∧
    1 ≤ D5TheoremG.Kpar K₂ L ∧
    (4 * π ^ 2 * Real.exp 1 ^ 2 * (D5TheoremG.ell L : ℕ) * D5TheoremG.eta K₂ L ^ 2 ≤
      D5TheoremG.Kpar K₂ L ∧ 3 * Real.log L ≤ D5TheoremG.Kpar K₂ L) ∧
    (1 ≤ D5TheoremG.Zpar K₂ L ∧ 3 / 2 ≤ D5TheoremG.astar L) := by
  set t := Real.log L with htdef
  set μ := D5TheoremG.mu L with hμdef
  set η := D5TheoremG.eta K₂ L with hηdef
  set K := D5TheoremG.Kpar K₂ L with hKdef
  set Z := D5TheoremG.Zpar K₂ L with hZdef
  set ℓ := D5TheoremG.ell L with hℓdef
  obtain ⟨hl2a, hl2b⟩ := log_two_bounds
  have hpi3 := Real.pi_gt_three
  have hpi4 := Real.pi_lt_d2
  have ht1 : 1 ≤ t := by linarith
  have ht0 : 0 ≤ t := by linarith
  have hLr : (1800 : ℝ) ≤ L := by linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 3600) hC]
  have hL0 : (0 : ℝ) < L := by linarith
  have ht3 : (8 : ℝ) ≤ t ^ 3 := by nlinarith
  obtain ⟨hμ1, hμ2⟩ := mu_bounds ht1
  have hμ8 : (8 : ℝ) ≤ μ := by linarith
  have h4μ : 4 * μ ≤ L := by
    have : (4 * μ : ℝ) ≤ L := by linarith
    exact_mod_cast this
  have hμ1' : 1 ≤ μ := by
    have : (1 : ℝ) ≤ μ := by linarith
    exact_mod_cast this
  have h2μ : 2 * μ < L := by omega
  -- `ℓ`
  have hℓR : (ℓ : ℝ) = L - 2 * μ := by
    rw [hℓdef, D5TheoremG.ell, Nat.cast_sub (by omega)]; push_cast; ring
  have hℓ1 : (L : ℝ) / 2 ≤ ℓ := by rw [hℓR]; linarith
  have hℓ2 : (ℓ : ℝ) ≤ L := by rw [hℓR]; have : (0 : ℝ) ≤ μ := Nat.cast_nonneg _; linarith
  have hℓpos : (0 : ℝ) < ℓ := by linarith
  have hℓnat : 1 ≤ ℓ := by
    have : (1 : ℝ) ≤ ℓ := by linarith
    exact_mod_cast this
  -- `η`
  have hη0 : 0 ≤ η := by rw [hηdef, D5TheoremG.eta]; positivity
  have hη2 : η ^ 2 = K₂ ^ 2 * (t / L) := by
    rw [hηdef, D5TheoremG.eta, mul_pow, Real.sq_sqrt (by positivity)]
  have hηq : η ≤ 1 / 4 := by
    have : η ^ 2 ≤ (1 / 4) ^ 2 := by
      rw [hη2, mul_div_assoc', div_le_iff₀ hL0]; nlinarith
    nlinarith
  have hηlow : 1 / (2 * π * Real.sqrt ℓ) ≤ η := by
    have ha0 : 0 ≤ 1 / (2 * π * Real.sqrt ℓ) := by positivity
    rw [← pow_le_pow_iff_left₀ ha0 hη0 (two_ne_zero), hη2, div_pow, mul_pow, mul_pow,
      Real.sq_sqrt hℓpos.le, one_pow, div_le_iff₀ (by positivity)]
    have h1 : 1 ≤ 2 * π ^ 2 * K₂ ^ 2 * t := by
      rw [div_le_iff₀ (by positivity)] at htA; linarith
    have : K₂ ^ 2 * (t / L) * (2 ^ 2 * π ^ 2 * ℓ) =
        2 * π ^ 2 * K₂ ^ 2 * t * (2 * (ℓ : ℝ) / L) := by
      field_simp
    rw [this]
    have h2 : (1 : ℝ) ≤ 2 * (ℓ : ℝ) / L := by rw [le_div_iff₀ hL0]; linarith
    nlinarith
  -- `K`
  obtain ⟨hK1, hK2'⟩ := Kpar_bounds (K₂ := K₂) ht0
  rw [← hKdef] at hK1 hK2'
  have hcK := cK_pos K₂
  have hKlow : cK K₂ * t ≤ K := by unfold cK; exact hK1
  have hKc : (K : ℝ) ≤ (cK K₂ + 1) * t := by
    have e : (cK K₂ + 1) * t = (4 * π ^ 2 * Real.exp 1 ^ 2 * K₂ ^ 2 + 3) * t + t := by
      unfold cK; ring
    linarith
  have h3t : 3 * t ≤ cK K₂ * t := mul_le_mul_of_nonneg_right hcK ht0
  have hK1R : (1 : ℝ) ≤ K := by linarith
  have hKnat : 1 ≤ K := by exact_mod_cast hK1R
  -- (M1)
  have hM1 : 4 * π ^ 2 * Real.exp 1 ^ 2 * (ℓ : ℕ) * η ^ 2 ≤ K ∧ 3 * t ≤ K := by
    constructor
    · have : (ℓ : ℝ) * η ^ 2 ≤ K₂ ^ 2 * t := by
        rw [hη2]
        calc (ℓ : ℝ) * (K₂ ^ 2 * (t / L)) ≤ L * (K₂ ^ 2 * (t / L)) := by gcongr
          _ = K₂ ^ 2 * t := by field_simp
      have he : 0 < Real.exp 1 := Real.exp_pos 1
      calc 4 * π ^ 2 * Real.exp 1 ^ 2 * (ℓ : ℝ) * η ^ 2 =
          4 * π ^ 2 * Real.exp 1 ^ 2 * ((ℓ : ℝ) * η ^ 2) := by ring
        _ ≤ 4 * π ^ 2 * Real.exp 1 ^ 2 * (K₂ ^ 2 * t) := by gcongr
        _ ≤ cK K₂ * t := by
            unfold cK
            have e : (4 * π ^ 2 * Real.exp 1 ^ 2 * K₂ ^ 2 + 3) * t =
                4 * π ^ 2 * Real.exp 1 ^ 2 * (K₂ ^ 2 * t) + 3 * t := by ring
            linarith
        _ ≤ K := hKlow
    · linarith
  -- `H`, `a*`
  obtain ⟨hH1, hH2, hH3⟩ := Hpar_bounds L
  rw [← hμdef] at hH1 hH2 hH3
  have hlogH : 1.38 ≤ Real.log (D5TheoremG.Hpar L) := by nlinarith
  have hast : 3 / 2 ≤ D5TheoremG.astar L := by
    unfold D5TheoremG.astar
    rw [div_mul_eq_mul_div, le_div_iff₀ Real.pi_pos]; nlinarith
  have hastU : D5TheoremG.astar L ≤ 6 * t ^ 3 := by
    unfold D5TheoremG.astar
    have h1 : 2 / π ≤ 1 := by rw [div_le_one Real.pi_pos]; linarith
    have h2 : 0 ≤ 1 + Real.log (D5TheoremG.Hpar L) := by linarith
    calc 2 / π * (1 + Real.log (D5TheoremG.Hpar L)) ≤ 1 * (1 + Real.log (D5TheoremG.Hpar L)) := by
          gcongr
      _ ≤ 6 * t ^ 3 := by nlinarith
  -- `Z`
  have hZdef' : Z = 4 * π * ℓ * η * D5TheoremG.astar L := rfl
  have hZ1 : 1 ≤ Z := by
    have hlη : 1 ≤ (6 * π * ℓ * η) ^ 2 := by
      have : (6 * π * ℓ * η) ^ 2 = 36 * π ^ 2 * ((ℓ : ℝ) ^ 2 * η ^ 2) := by ring
      rw [this, hη2]
      have h1 : 1 ≤ 2 * π ^ 2 * K₂ ^ 2 * t := by
        rw [div_le_iff₀ (by positivity)] at htA; linarith
      have h3 : (ℓ : ℝ) ^ 2 * (K₂ ^ 2 * (t / L)) ≥ L / 4 * (K₂ ^ 2 * t) := by
        have : (ℓ : ℝ) ^ 2 ≥ (L / 2) ^ 2 := by nlinarith
        calc (ℓ : ℝ) ^ 2 * (K₂ ^ 2 * (t / L)) ≥ (L / 2) ^ 2 * (K₂ ^ 2 * (t / L)) := by gcongr
          _ = L / 4 * (K₂ ^ 2 * t) := by field_simp; ring
      nlinarith
    have hpos : 0 ≤ 6 * π * ℓ * η := by positivity
    have h6 : 1 ≤ 6 * π * ℓ * η := by nlinarith
    rw [hZdef']
    calc (1 : ℝ) ≤ 6 * π * ℓ * η := h6
      _ = 4 * π * ℓ * η * (3 / 2) := by ring
      _ ≤ 4 * π * ℓ * η * D5TheoremG.astar L := by gcongr
  have hZU : Z ≤ (L : ℝ) ^ 2 := by
    rw [hZdef']
    calc 4 * π * ℓ * η * D5TheoremG.astar L ≤ 4 * π * L * (1 / 4) * (6 * t ^ 3) := by gcongr
      _ = 6 * π * t ^ 3 * L := by ring
      _ ≤ L * L := by gcongr
      _ = (L : ℝ) ^ 2 := by ring
  have hZ0 : 0 < Z := by linarith
  have hlogZ : Real.log Z ≤ 2 * t := by
    have := Real.log_le_log hZ0 hZU
    rwa [Real.log_pow] at this
  have hlogZ0 : 0 ≤ Real.log Z := Real.log_nonneg hZ1
  -- the key quantity `Q = K² Z^{2K} L⁵ 2^{-μ/8} ≤ 1/L`
  have hK0 : (0 : ℝ) < K := by linarith
  have hQ : (K : ℝ) ^ 2 * Z ^ (2 * K) * (L : ℝ) ^ 5 * (2 : ℝ) ^ (-(μ : ℝ) / 8) ≤ 1 / L := by
    have hKe : (K : ℝ) ^ 2 = Real.exp (2 * Real.log K) := by
      rw [show 2 * Real.log K = Real.log ((K : ℝ) ^ 2) by rw [Real.log_pow]; push_cast; ring,
        Real.exp_log (by positivity)]
    have hZe : Z ^ (2 * K) = Real.exp (2 * K * Real.log Z) := by
      rw [show 2 * (K : ℝ) * Real.log Z = Real.log (Z ^ (2 * K)) by rw [Real.log_pow]; push_cast; ring,
        Real.exp_log (by positivity)]
    have hLe : (L : ℝ) ^ 5 = Real.exp (5 * t) := by
      rw [show 5 * t = Real.log ((L : ℝ) ^ 5) by rw [Real.log_pow]; push_cast; ring,
        Real.exp_log (by positivity)]
    have h2e : (2 : ℝ) ^ (-(μ : ℝ) / 8) = Real.exp (-((μ : ℝ) / 8 * Real.log 2)) := by
      rw [Real.rpow_def_of_pos (by norm_num)]; congr 1; ring
    rw [hKe, hZe, hLe, h2e, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    have hlogK : Real.log K ≤ K := by linarith [Real.log_le_sub_one_of_pos hK0]
    have hKZ : (K : ℝ) * Real.log Z ≤ (cK K₂ + 1) * t * (2 * t) :=
      mul_le_mul hKc hlogZ hlogZ0 (by positivity)
    have hμl : t ^ 3 / 8 * 0.69 ≤ (μ : ℝ) / 8 * Real.log 2 := by
      have := mul_le_mul hμ1 hl2a.le (by norm_num) (Nat.cast_nonneg _)
      linarith
    have htt : t ≤ t ^ 2 := by nlinarith
    have hC1 : (Cq K₂ + 1) ≤ 0.08 * t := by
      rw [div_le_iff₀ (by norm_num)] at htC; linarith
    have hS : 2 * Real.log K + 2 * K * Real.log Z + 5 * t + -((μ : ℝ) / 8 * Real.log 2) ≤ -t := by
      have h1 : (Cq K₂ + 1) * t ^ 2 ≤ 0.08 * t * t ^ 2 := by
        have : (0 : ℝ) ≤ t ^ 2 := by positivity
        nlinarith
      unfold Cq at h1
      nlinarith
    calc Real.exp (2 * Real.log K + 2 * K * Real.log Z + 5 * t + -((μ : ℝ) / 8 * Real.log 2))
        ≤ Real.exp (-t) := Real.exp_le_exp.2 hS
      _ = 1 / L := by rw [Real.exp_neg, htdef, Real.exp_log hL0, one_div]
  have hQ0 : 0 ≤ (K : ℝ) ^ 2 * Z ^ (2 * K) := by positivity
  -- the frequency condition (from (E0): `16K < 2^{μ/2}`) and `P ≤ X^{1/5}`
  have hrp : ∀ a b : ℝ, (2 : ℝ) ^ (a + b) = 2 ^ a * 2 ^ b := fun a b => Real.rpow_add (by norm_num) a b
  have hR : (2 * ((K * Hn L * 2 ^ (D5TheoremG.lam0 L - μ) : ℕ) : ℝ)) * 2 ^ ((μ : ℝ) / 4) ≤
      2 ^ D5TheoremG.lam0 L := by
    have hlam : D5TheoremG.lam0 L = (D5TheoremG.lam0 L - μ) + μ := by
      unfold D5TheoremG.lam0; omega
    have h4K : 4 * (K : ℝ) ≤ 2 ^ ((μ : ℝ) / 2) := by
      have he : (2 : ℝ) ^ ((μ : ℝ) / 2) = Real.exp ((μ : ℝ) / 2 * Real.log 2) := by
        rw [Real.rpow_def_of_pos (by norm_num)]; ring_nf
      rw [he]
      have := Real.add_one_le_exp ((μ : ℝ) / 2 * Real.log 2)
      have h1 : 4 * (cK K₂ + 1) ≤ 0.34 * t ^ 2 := by
        rw [div_le_iff₀ (by norm_num)] at htB; linarith
      have h2 : 4 * (cK K₂ + 1) * t ≤ 0.34 * t ^ 3 := by nlinarith
      nlinarith
    have hμμ : (2 : ℝ) ^ ((μ : ℝ) / 4) * 2 ^ ((μ : ℝ) / 4) * 2 ^ ((μ : ℝ) / 2) = 2 ^ μ := by
      rw [← hrp, ← hrp, ← Real.rpow_natCast]; congr 1; ring
    push_cast
    rw [Hn_cast]
    conv_rhs => rw [hlam, pow_add]
    have hp0 : (0 : ℝ) ≤ 2 ^ (D5TheoremG.lam0 L - μ) := by positivity
    have hq0 : (0 : ℝ) ≤ 2 ^ ((μ : ℝ) / 4) := by positivity
    calc 2 * ((K : ℝ) * D5TheoremG.Hpar L * 2 ^ (D5TheoremG.lam0 L - μ)) * 2 ^ ((μ : ℝ) / 4)
        ≤ 2 * ((K : ℝ) * (2 * 2 ^ ((μ : ℝ) / 4)) * 2 ^ (D5TheoremG.lam0 L - μ)) *
            2 ^ ((μ : ℝ) / 4) := by gcongr
      _ = 2 ^ (D5TheoremG.lam0 L - μ) * ((4 * K) * (2 ^ ((μ : ℝ) / 4) * 2 ^ ((μ : ℝ) / 4))) := by
          ring
      _ ≤ 2 ^ (D5TheoremG.lam0 L - μ) * (2 ^ ((μ : ℝ) / 2) * (2 ^ ((μ : ℝ) / 4) *
            2 ^ ((μ : ℝ) / 4))) := by gcongr
      _ = 2 ^ (D5TheoremG.lam0 L - μ) * 2 ^ μ := by rw [← hμμ]; ring
  have hP : (2 : ℝ) ^ ((μ : ℝ) / 8) ≤ ((2 : ℝ) ^ L) ^ ((1 : ℝ) / 5) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have : (μ : ℝ) ≤ L := by linarith
    linarith
  have hμ3 : 3 ≤ μ := by
    have : (3 : ℝ) ≤ μ := by linarith
    exact_mod_cast this
  exact ⟨hμ3, h2μ, hR, hP, hKnat, hM1, hZ1, hast⟩

/-! ### Proposition F_q: the error bound -/

/-- The bound of Proposition F_q for one `L`, `q`, `r`, `n`:
`∫_{-η}^{η} |E_{n,q}(γ)| dγ ≤ [16πη²μ + 2η(4L⁻³ + 12K²Z^{2K}2^{-μ/4})]ψ_q(n)
  + 72C₂ηK²Z^{2K}L⁶X2^{-μ/8}`, where `E_{n,q} = S_{n,q} - ψ_q(n)Φ_n` and `X = 2^L`. -/
def FqBound (C₂ K₂ : ℝ) (L q r n : ℕ) : Prop :=
  ∫ γ in (-eta K₂ L)..(eta K₂ L), ‖Snq q r n γ - (psiq q r n : ℂ) * Phi L n γ‖ ≤
    (16 * π * eta K₂ L ^ 2 * mu L + 2 * eta K₂ L * (4 * ((L : ℝ) ^ 3)⁻¹ +
      12 * (Kpar K₂ L : ℝ) ^ 2 * Zpar K₂ L ^ (2 * Kpar K₂ L) * (2 : ℝ) ^ (-(mu L : ℝ) / 4))) *
        psiq q r n +
    72 * C₂ * eta K₂ L * (Kpar K₂ L : ℝ) ^ 2 * Zpar K₂ L ^ (2 * Kpar K₂ L) * (L : ℝ) ^ 6 *
      2 ^ L * (2 : ℝ) ^ (-(mu L : ℝ) / 8)

/-- **Proposition F_q** (D5 §9, environment `propFq`), the error bound: for fixed `K₂ > 0` there is
`L₁'` such that for `L ≥ L₁'`, every `q ≤ 4L⁴` of the form `d²` or `4d²` with `d` odd, every `r`
with `(r, q) = 1` and every `n` with `L(n) = L`, `FqBound` holds. (The asymptotic clause for
`ψ_q(n)` is `PropFqSW`.) -/
def PropFqMain (C₂ K₂ : ℝ) : Prop :=
  ∃ L₁ : ℕ, ∀ L : ℕ, L₁ ≤ L → ∀ q r : ℕ, (q : ℝ) ≤ 4 * (L : ℝ) ^ 4 →
    (∃ d : ℕ, Odd d ∧ (q = d ^ 2 ∨ q = 4 * d ^ 2)) → Nat.Coprime r q →
    ∀ n : ℕ, n.size = L → FqBound C₂ K₂ L q r n

theorem continuous_Snq (q r n : ℕ) : Continuous fun γ => Snq q r n γ := by
  unfold Snq
  exact continuous_finsetSum _ fun u _ => continuous_const.mul (continuous_ee_mul _)

/-- The pointwise form: `|E_{n,q}(γ)| ≤ 8πημψ_q + (4L⁻³ + 12K²Z^{2K}2^{-μ/4})ψ_q + 12K²Z^{2K}B₁L²`
for `|γ| ≤ η`, `n ≤ X`, under the conditions of `F3q_of`. Its integral over `[-η, η]` is
`FqBound` (`fqBound_of`). -/
theorem Eq_pointwise {C₂ K₂ : ℝ} {L : ℕ} (hP2 : P2C C₂) (hC : 0 ≤ C₂)
    (hμ3 : 3 ≤ mu L) (hμL : 2 * mu L < L)
    (hR : (2 * ((Kpar K₂ L * Hn L * 2 ^ (lam0 L - mu L) : ℕ) : ℝ)) *
      2 ^ ((mu L : ℝ) / 4) ≤ 2 ^ lam0 L)
    (hP : (2 : ℝ) ^ ((mu L : ℝ) / 8) ≤ ((2 : ℝ) ^ L) ^ ((1 : ℝ) / 5))
    (hK : 1 ≤ Kpar K₂ L)
    (hM1 : 4 * π ^ 2 * Real.exp 1 ^ 2 * (ell L : ℕ) * eta K₂ L ^ 2 ≤
      Kpar K₂ L ∧ 3 * Real.log L ≤ Kpar K₂ L)
    (hM2 : 1 ≤ Zpar K₂ L ∧ 3 / 2 ≤ astar L) {q : ℕ} (r : ℕ) (hq1 : 1 ≤ q)
    (hqL : (q : ℝ) ≤ 4 * (L : ℝ) ^ 4) (hq2 : ∃ e m : ℕ, e ≤ 2 ∧ Odd m ∧ q = 2 ^ e * m)
    {γ : ℝ} (hγ : |γ| ≤ eta K₂ L) {n : ℕ} (hn : n ≤ 2 ^ L) :
    ‖Snq q r n γ - (psiq q r n : ℂ) * Phi L n γ‖ ≤
      8 * π * eta K₂ L * mu L * psiq q r n +
      ((4 * ((L : ℝ) ^ 3)⁻¹ + 12 * (Kpar K₂ L : ℝ) ^ 2 * Zpar K₂ L ^ (2 * Kpar K₂ L) *
          (2 : ℝ) ^ (-(mu L : ℝ) / 4)) * psiq q r n +
        12 * (Kpar K₂ L : ℝ) ^ 2 * Zpar K₂ L ^ (2 * Kpar K₂ L) * (B1 C₂ L * (L : ℝ) ^ 2)) := by
  calc ‖Snq q r n γ - (psiq q r n : ℂ) * Phi L n γ‖
      = ‖(Snq q r n γ - NIq L q r n γ) + (NIq L q r n γ - (psiq q r n : ℂ) * Phi L n γ)‖ := by
        ring_nf
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add (F2q_of hμL.le q r hγ hn)
        (F3q_of hP2 hC hμ3 hμL hR hP hK hM1 hM2 r hq1 hqL hq2 hγ hn))

/-- `FqBound` for one `L`, under the conditions of `F3q_of` (`K₂ ≥ 0`). -/
theorem fqBound_of {C₂ K₂ : ℝ} {L : ℕ} (hP2 : P2C C₂) (hC : 0 ≤ C₂) (hK2 : 0 ≤ K₂)
    (hμ3 : 3 ≤ mu L) (hμL : 2 * mu L < L)
    (hR : (2 * ((Kpar K₂ L * Hn L * 2 ^ (lam0 L - mu L) : ℕ) : ℝ)) *
      2 ^ ((mu L : ℝ) / 4) ≤ 2 ^ lam0 L)
    (hP : (2 : ℝ) ^ ((mu L : ℝ) / 8) ≤ ((2 : ℝ) ^ L) ^ ((1 : ℝ) / 5))
    (hK : 1 ≤ Kpar K₂ L)
    (hM1 : 4 * π ^ 2 * Real.exp 1 ^ 2 * (ell L : ℕ) * eta K₂ L ^ 2 ≤
      Kpar K₂ L ∧ 3 * Real.log L ≤ Kpar K₂ L)
    (hM2 : 1 ≤ Zpar K₂ L ∧ 3 / 2 ≤ astar L) {q : ℕ} (r : ℕ) (hq1 : 1 ≤ q)
    (hqL : (q : ℝ) ≤ 4 * (L : ℝ) ^ 4) (hq2 : ∃ e m : ℕ, e ≤ 2 ∧ Odd m ∧ q = 2 ^ e * m)
    {n : ℕ} (hn : n ≤ 2 ^ L) : FqBound C₂ K₂ L q r n := by
  set η := eta K₂ L
  have hη0 : 0 ≤ η := by simp only [η, eta]; positivity
  set c := 8 * π * η * mu L * psiq q r n +
      ((4 * ((L : ℝ) ^ 3)⁻¹ + 12 * (Kpar K₂ L : ℝ) ^ 2 * Zpar K₂ L ^ (2 * Kpar K₂ L) *
          (2 : ℝ) ^ (-(mu L : ℝ) / 4)) * psiq q r n +
        12 * (Kpar K₂ L : ℝ) ^ 2 * Zpar K₂ L ^ (2 * Kpar K₂ L) * (B1 C₂ L * (L : ℝ) ^ 2))
  have hcont : Continuous fun γ => ‖Snq q r n γ - (psiq q r n : ℂ) * Phi L n γ‖ :=
    ((continuous_Snq q r n).sub (continuous_const.mul (continuous_Phi L n))).norm
  have hmono := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume)
    (by linarith : -η ≤ η) (hcont.intervalIntegrable (-η) η) intervalIntegrable_const
    (fun γ hγ => Eq_pointwise hP2 hC hμ3 hμL hR hP hK hM1 hM2 r hq1 hqL hq2
      (abs_le.mpr hγ) hn : ∀ γ ∈ Set.Icc (-η) η, _ ≤ c)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
  unfold FqBound
  refine hmono.trans (le_of_eq ?_)
  simp only [B1]
  ring

theorem hq2_of {q : ℕ} (h : ∃ d : ℕ, Odd d ∧ (q = d ^ 2 ∨ q = 4 * d ^ 2)) :
    1 ≤ q ∧ ∃ e m : ℕ, e ≤ 2 ∧ Odd m ∧ q = 2 ^ e * m := by
  obtain ⟨d, hd, h | h⟩ := h
  · refine ⟨?_, 0, d ^ 2, by norm_num, hd.pow, by rw [h]; ring⟩
    rw [h]; exact Nat.one_le_pow _ _ hd.pos
  · refine ⟨?_, 2, d ^ 2, le_rfl, hd.pow, by rw [h]; ring⟩
    rw [h]; have := Nat.one_le_pow 2 d hd.pos; omega

/-- **Proposition F_q** (error bound), from P2 alone: for every `K₂ > 0`, `PropFqMain C₂ K₂`.
The conditions on `L` are those of Proposition F (`conds_at_L`); `(r, q) = 1` is not used. -/
theorem propFqMain_of_P2 {C₂ : ℝ} (hP2 : P2C C₂) (hC : 0 ≤ C₂) {K₂ : ℝ} (hK2 : 0 < K₂) :
    PropFqMain C₂ K₂ := by
  have hK2' : 0 < K₂ ^ 2 := by positivity
  have ev := (D5SmallFreq.ev_log_ge 2).and ((D5SmallFreq.ev_log_ge (1 / (2 * π ^ 2 * K₂ ^ 2))).and
    ((D5SmallFreq.ev_log_ge (max 1 (4 * (D5SmallFreq.cK K₂ + 1) / 0.34))).and
    ((D5SmallFreq.ev_log_ge ((D5SmallFreq.Cq K₂ + 1) / 0.08)).and
    ((D5SmallFreq.ev_log_le 3 (s := 1) one_pos (by norm_num : (0 : ℝ) < 1 / 20)).and
    ((D5SmallFreq.ev_log_le 1 (s := 1) one_pos (by positivity : (0 : ℝ) < 1 / (16 * K₂ ^ 2))).and
    ((D5SmallFreq.ev_log_le 3 (s := 1) one_pos (by positivity : (0 : ℝ) < 1 / (6 * π))).and
    (tendsto_natCast_atTop_atTop.eventually_ge_atTop (3600 * C₂ + 1800))))))))
  obtain ⟨L₁, hL₁⟩ := Filter.eventually_atTop.1 ev
  refine ⟨L₁, fun L hL q r hqL hq _ n hn => ?_⟩
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e9⟩ := hL₁ L hL
  rw [Real.rpow_one] at e5 e6 e7
  have c := conds_at_L hC hK2 e1 e2 ?_ e4 ?_ ?_ ?_ e9
  · obtain ⟨hμ3, h2μ, hR, hP, hK, hM1, hM2⟩ := c
    obtain ⟨hq1, hq2⟩ := hq2_of hq
    exact fqBound_of hP2 hC hK2.le hμ3 h2μ hR hP hK hM1 hM2 r hq1 hqL hq2
      (by rw [← hn]; exact (Nat.lt_size_self n).le)
  · have h1 := le_max_left 1 (4 * (D5SmallFreq.cK K₂ + 1) / 0.34)
    have h2 := le_max_right 1 (4 * (D5SmallFreq.cK K₂ + 1) / 0.34)
    nlinarith
  · rw [mul_comm, ← le_div_iff₀ (by norm_num), div_eq_mul_inv]; linarith [e5]
  · rw [pow_one] at e6
    have h := mul_le_mul_of_nonneg_left e6 (by positivity : (0 : ℝ) ≤ 16 * K₂ ^ 2)
    rw [← mul_assoc, mul_one_div_cancel (by positivity), one_mul] at h
    exact h
  · have h := mul_le_mul_of_nonneg_left e7 (by positivity : (0 : ℝ) ≤ 6 * π)
    rw [← mul_assoc, mul_one_div_cancel (by positivity), one_mul] at h
    exact h

/-! ### Proposition F_q: the asymptotic for `ψ_q(n)` (Siegel–Walfisz) -/

/-- The last clause of Proposition F_q: `ψ_q(n) = ψ(n-1)/φ(q) + O(n e^{-c√L})` with an absolute
`c > 0`, uniformly in `q ≤ 4L⁴` of the form `d²`, `4d²` (`d` odd) and `(r, q) = 1`, for `L = L(n)`
large. -/
def PropFqSW : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ K : ℝ, ∃ L₁ : ℕ, ∀ n : ℕ, L₁ ≤ n.size → ∀ q r : ℕ,
    (q : ℝ) ≤ 4 * (n.size : ℝ) ^ 4 → (∃ d : ℕ, Odd d ∧ (q = d ^ 2 ∨ q = 4 * d ^ 2)) →
    Nat.Coprime r q →
      |psiq q r n - ψ ((n : ℝ) - 1) / (Nat.totient q : ℝ)| ≤
        K * n * Real.exp (-(c * Real.sqrt n.size))

theorem psiq_eq_psiQA (q r n : ℕ) :
    psiq q r n = PublishedInputs.psiQA ((n : ℝ) - 1) q r := by
  unfold psiq PublishedInputs.psiQA wq
  rw [D5TheoremG.floor_sub_one, ← sum_filter]
  congr 1

theorem psi_eq_psiQA_one (x : ℝ) : ψ x = PublishedInputs.psiQA x 1 0 := by
  unfold PublishedInputs.psiQA Chebyshev.psi
  congr 1; ext u; simp [Nat.mod_one]

/-- **Proposition F_q, last clause**, from Siegel–Walfisz (`PublishedInputs.SiegelWalfisz`,
Davenport Ch. 22), applied with `N = 5` to the modulus `q` and to the modulus `1`. -/
theorem propFqSW_of_SW (hSW : PublishedInputs.SiegelWalfisz) : PropFqSW := by
  obtain ⟨C, hC, hN⟩ := hSW
  obtain ⟨K, hK⟩ := hN 5 (by norm_num)
  refine ⟨C / 2, by positivity, 2 * max K 0, 4096, fun n hL q r hqL hq hcop => ?_⟩
  set L := n.size with hLdef
  have hLr : (4096 : ℝ) ≤ L := by exact_mod_cast hL
  have hpow : 2 ^ (L - 1) ≤ n := D5TheoremG.two_pow_pred_le_size (by omega)
  have hpowr : (2 : ℝ) ^ (L - 1) ≤ n := by exact_mod_cast hpow
  set x : ℝ := (n : ℝ) - 1 with hx
  have h22 : (2 : ℝ) ^ (L - 1) = 2 * 2 ^ (L - 2) := by rw [← pow_succ']; congr 1; omega
  have h4 : (4 : ℝ) ≤ 2 ^ (L - 2) := by
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (L - 2) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hxlow : (2 : ℝ) ^ (L - 2) ≤ x := by rw [hx]; linarith
  have hx2 : 2 ≤ x := by linarith
  have hxn : x ≤ n := by rw [hx]; linarith
  have hlogx : (L : ℝ) / 4 ≤ Real.log x := by
    have := Real.log_le_log (by positivity) hxlow
    rw [Real.log_pow] at this
    have hc : ((L - 2 : ℕ) : ℝ) = (L : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
    rw [hc] at this
    have := Real.log_two_gt_d9
    nlinarith
  obtain ⟨hq1, -⟩ := hq2_of hq
  have hqlog : (q : ℝ) ≤ Real.log x ^ (5 : ℝ) := by
    rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have h1 : ((L : ℝ) / 4) ^ 5 ≤ Real.log x ^ 5 := pow_le_pow_left₀ (by positivity) hlogx 5
    have h2 : 4 * (L : ℝ) ^ 4 ≤ ((L : ℝ) / 4) ^ 5 := by
      have : ((L : ℝ) / 4) ^ 5 = (L : ℝ) ^ 4 * (L / 1024) := by ring
      rw [this]
      have : (4 : ℝ) ≤ L / 1024 := by rw [le_div_iff₀ (by norm_num)]; linarith
      nlinarith [pow_pos (by linarith : (0 : ℝ) < L) 4]
    linarith
  have hlog1 : (1 : ℝ) ≤ Real.log x ^ (5 : ℝ) :=
    Real.one_le_rpow (by linarith) (by norm_num)
  have hA := hK x hx2 q hq1 hqlog r (Nat.Coprime.symm hcop |>.symm)
  have hB := hK x hx2 1 le_rfl (by exact_mod_cast hlog1) 0 (Nat.coprime_zero_left 1 |>.mpr rfl)
  rw [← psiq_eq_psiQA] at hA
  rw [← psi_eq_psiQA_one, Nat.totient_one, Nat.cast_one, div_one] at hB
  have hexp : Real.exp (-(C * Real.sqrt (Real.log x))) ≤ Real.exp (-(C / 2 * Real.sqrt L)) := by
    rw [Real.exp_le_exp, neg_le_neg_iff]
    have : Real.sqrt L / 2 ≤ Real.sqrt (Real.log x) := by
      rw [show Real.sqrt L / 2 = Real.sqrt (L / 4) by
        rw [Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt 4 = 2 by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]]
      exact Real.sqrt_le_sqrt hlogx
    nlinarith
  have hφ : (1 : ℝ) ≤ Nat.totient q := by exact_mod_cast Nat.totient_pos.2 (by omega)
  set E := Real.exp (-(C / 2 * Real.sqrt L))
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have hK' : K ≤ max K 0 := le_max_left _ _
  have hK0 : 0 ≤ max K 0 := le_max_right _ _
  have hx0 : 0 ≤ x := by linarith
  have bA : K * x * Real.exp (-(C * Real.sqrt (Real.log x))) ≤ max K 0 * n * E := by
    calc K * x * Real.exp (-(C * Real.sqrt (Real.log x)))
        ≤ max K 0 * x * Real.exp (-(C * Real.sqrt (Real.log x))) := by gcongr
      _ ≤ max K 0 * n * E := by gcongr
  have key : psiq q r n - ψ x / Nat.totient q =
      (psiq q r n - x / Nat.totient q) + (x - ψ x) / Nat.totient q := by ring
  rw [key]
  refine (abs_add_le _ _).trans ?_
  rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < Nat.totient q), abs_sub_comm x]
  have hdiv : |ψ x - x| / (Nat.totient q : ℝ) ≤ |ψ x - x| :=
    div_le_self (abs_nonneg _) hφ
  linarith

/-! ## Part 2: Theorem S -/

/-- **Theorem S** (D5 §9, environment `thmE`, "a prime and a squarefree number"), with
`L = L(n) = Nat.size n`: there is `L₀` such that for every `n` with `L ≥ L₀` whose runs all have
length at most `L/(1.3·10⁶ ln L) - 5`,
`Σ_{p ≤ n prime, μ²(n-p) = 1, s(p) = s(n-p)} log p ≥ n/(20√L)`; in particular `n = p + b` with `p`
prime, `b ≥ 1` squarefree and `s(p) = s(b)`, for at least `n/(14 L^{3/2})` primes `p`.
(`μ²(m) = 1` is written `Squarefree m`; `musq_eq_one_iff` proves they agree.) -/
def TheoremS : Prop :=
  ∃ L₀ : ℕ, ∀ n : ℕ, L₀ ≤ n.size →
    D5TheoremJ.RunsAtMost n ((n.size : ℝ) / (1.3e6 * Real.log n.size) - 5) →
    (n : ℝ) / (20 * Real.sqrt n.size) ≤
        ∑ p ∈ (range (n + 1)).filter (fun p => p.Prime ∧ Squarefree (n - p) ∧ s p = s (n - p)),
          Real.log p ∧
      (∃ p b : ℕ, p.Prime ∧ 1 ≤ b ∧ Squarefree b ∧ p + b = n ∧ s p = s b) ∧
      (n : ℝ) / (14 * (n.size : ℝ) ^ ((3 : ℝ) / 2)) ≤
        (((range (n + 1)).filter (fun p => p.Prime ∧ Squarefree (n - p) ∧
          s p = s (n - p))).card : ℝ)

theorem musq_eq_one_iff (m : ℕ) : (moebius m : ℤ) ^ 2 = 1 ↔ Squarefree m := by
  constructor
  · intro h
    by_contra hs
    rw [moebius_eq_zero_of_not_squarefree hs] at h
    simp at h
  · intro h
    rw [moebius_apply_of_squarefree h]
    rw [← pow_mul, mul_comm, pow_mul]; simp

/-! ### The squarefree sieve identity (proof of Theorem S, first display) -/

/-- For `m ≥ 1` with `4 ∤ m`: `μ²(m) = Σ_{d odd, d² ∣ m} μ(d)`. This is the identity behind
`μ²(n-u) = ε_n(u) Σ_{d odd, d² ∣ n-u} μ(d)` (for odd `u`, `n - u` is odd when `n` is even, and
`n - u ≢ 0 (mod 4)` is the condition `ε_n(u) = 1` when `n` is odd). Taken from Paper IIa's
formalization (`DigitSums.nu0_eq_squarefree`). -/
theorem squarefree_sieve {m : ℕ} (hm : 1 ≤ m) (h4 : ¬ 4 ∣ m) :
    (if Squarefree m then (1 : ℤ) else 0) =
      ∑ d ∈ (range (m + 1)).filter (fun d => d % 2 = 1 ∧ d ^ 2 ∣ m), (moebius d : ℤ) :=
  (nu0_eq_squarefree hm h4).symm

/-! ### Large frequencies: Propositions B and B′ for `S_{n,q}` -/

/-- `T_n(α, ϑ) = Σ_{u ≤ n-1} Λ(u) e(α D(u) + ϑu)`. -/
noncomputable def Tsum (n : ℕ) (α ϑ : ℝ) : ℂ :=
  ∑ u ∈ Icc 1 (n - 1), (Λ u : ℂ) * ee (α * ((s u : ℝ) - s (n - u)) + ϑ * u)

/-- `S_{n,q}(α)` is an average of the rotated sums `T_n(α, h/q)` with unimodular coefficients. -/
theorem Snq_eq_avg {q : ℕ} (hq : 0 < q) (r n : ℕ) (α : ℝ) :
    Snq q r n α = (1 / q : ℂ) * ∑ h ∈ range q, ee (-((h : ℝ) * r / q)) *
      Tsum n α ((h : ℝ) / q) := by
  have hw : ∀ u, (wq q r u : ℂ) = (Λ u : ℂ) * ((if u % q = r % q then 1 else 0 : ℝ) : ℂ) := by
    intro u; unfold wq; split_ifs <;> simp
  unfold Snq Tsum
  rw [D5SmallFreq.Ioo_eq_Icc]
  simp_rw [hw, ind_eq_avg hq, mul_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun h _ => sum_congr rfl fun u _ => ?_
  have : ee ((h : ℝ) * (((u : ℤ) - r : ℤ) : ℝ) / q) * ee (α * ((s u : ℝ) - s (n - u))) =
      ee (-((h : ℝ) * r / q)) * ee (α * ((s u : ℝ) - s (n - u)) + (h : ℝ) / q * u) := by
    rw [← ee_add, ← ee_add]; congr 1; push_cast; ring
  calc (Λ u : ℂ) * ((1 / q : ℂ) * ee ((h : ℝ) * (((u : ℤ) - r : ℤ) : ℝ) / q)) *
        ee (α * ((s u : ℝ) - s (n - u)))
      = (1 / q : ℂ) * ((Λ u : ℂ) * (ee ((h : ℝ) * (((u : ℤ) - r : ℤ) : ℝ) / q) *
          ee (α * ((s u : ℝ) - s (n - u))))) := by ring
    _ = _ := by rw [this]; ring

/-- If every rotated sum is at most `B`, so is `S_{n,q}(α)`. -/
theorem norm_Snq_le_of {q : ℕ} (hq : 0 < q) (r n : ℕ) (α : ℝ) {B : ℝ}
    (hB : ∀ ϑ : ℝ, ‖Tsum n α ϑ‖ ≤ B) : ‖Snq q r n α‖ ≤ B := by
  rw [Snq_eq_avg hq, norm_mul]
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have h1 : ‖(1 / q : ℂ)‖ = 1 / q := by
    rw [norm_div, norm_one, Complex.norm_natCast]
  rw [h1]
  calc 1 / (q : ℝ) * ‖∑ h ∈ range q, _‖ ≤ 1 / (q : ℝ) * ∑ h ∈ range q, B := by
        gcongr
        refine (norm_sum_le _ _).trans (sum_le_sum fun h _ => ?_)
        rw [norm_mul, norm_ee, one_mul]; exact hB _
    _ = B := by rw [sum_const, card_range, nsmul_eq_mul]; field_simp

theorem Tsum_eq_sum {n : ℕ} (hn : 1 ≤ n) (α ϑ : ℝ) :
    Tsum n α ϑ = ∑ u ∈ Icc 1 ⌊(n : ℝ) - 1⌋₊,
      (Λ u : ℂ) * ee (α * ((s u : ℝ) - s (RQ n.size n u)) + ϑ * u) := by
  rw [D5TheoremG.floor_sub_one, Tsum]
  have hnQ : n < 2 ^ n.size := Nat.lt_size_self n
  refine sum_congr rfl (fun u hu => ?_)
  rw [mem_Icc] at hu
  rw [RQ_of_le hnQ (by omega)]

/-- **Proposition B for `S_{n,q}`** (proof of Theorem S, "Large frequencies"; B is uniform in
the rotation `ϑ = h/q`): `|S_{n,q}(α)| ≤ K_B (log x)^4 x^{1 - ‖2α‖²/20000}`, `x = n - 1 ≥ 2`. -/
theorem norm_Snq_propB {q : ℕ} (hq : 0 < q) (r : ℕ) {n : ℕ} (hn : 3 ≤ n) (α : ℝ) :
    ‖Snq q r n α‖ ≤ KB * Real.log ((n : ℝ) - 1) ^ 4 *
      ((n : ℝ) - 1) ^ (1 - dnorm (2 * α) ^ 2 / 20000) := by
  have hnr : (3 : ℝ) ≤ n := by exact_mod_cast hn
  refine norm_Snq_le_of hq r n α fun ϑ => ?_
  rw [Tsum_eq_sum (by omega)]
  exact UstarFinal.propB (by linarith) α ϑ (Nat.lt_size_self n)

/-- **Proposition B′ for `S_{n,q}`** (proof of Theorem S, `0.46 ≤ |α| ≤ 1/2`): for `n` with no
`R + 1` equal consecutive digits below `L(n)`, `R ≥ 1`, `‖α - 1/2‖ ≤ 0.04`,
`|S_{n,q}(α)| ≤ K_B′ (log x)^4 x^{1 - 1/(88800(R+5))}`, `x = n - 1`. -/
theorem norm_Snq_propBp {q : ℕ} (hq : 0 < q) (r : ℕ) {n R : ℕ} (hn : 3 ≤ n) (hR : 1 ≤ R)
    (hrun : NoRun n n.size R) {α : ℝ} (hα : dnorm (α - 1 / 2) ≤ 0.04) :
    ‖Snq q r n α‖ ≤ 1.002 * (4000 * Real.sqrt 3) * Real.log ((n : ℝ) - 1) ^ 4 *
      ((n : ℝ) - 1) ^ (1 - 1 / (88800 * ((R : ℝ) + 5))) := by
  have hnr : (3 : ℝ) ≤ n := by exact_mod_cast hn
  refine norm_Snq_le_of hq r n α fun ϑ => ?_
  rw [Tsum_eq_sum (by omega)]
  exact UstarFinal.propBp (Nat.lt_size_self n) hR hrun (by linarith) ϑ hα


/-! ### Large frequencies with `K₂ = 300` and the run bound `L/(1.3·10⁶ ln L) - 5`

The proofs are those of `D5TheoremG.norm_Sn_middle` and `D5TheoremJ.norm_Sn_half`, with the
numbers of Theorem S: they check the paper's savings `L^{-300² ln 2/5000} ≤ L^{-12}` (here only
`L^{-10}` is used) and `L^{-1.3·10⁶ ln 2/88800} ≤ L^{-10}`, giving `|S_{n,q}(α)| ≤ K_B n L^{-6}`. -/

theorem eta_sq300 (L : ℕ) : eta 300 L ^ 2 = 300 ^ 2 * (Real.log L / L) := by
  unfold eta; rw [mul_pow, Real.sq_sqrt (by positivity)]

/-- **Middle range** (`η ≤ |α| ≤ 1/2 - η`, `K₂ = 300`): `|S_{n,q}(α)| ≤ K_B n L^{-6}`. -/
theorem norm_Snq_middle {q : ℕ} (hq : 0 < q) (r : ℕ) {n : ℕ} (hL : 200 ≤ n.size) {α : ℝ}
    (h1 : eta 300 n.size ≤ |α|) (h2 : |α| ≤ 1 / 2 - eta 300 n.size) :
    ‖Snq q r n α‖ ≤ KB * n / (n.size : ℝ) ^ 6 := by
  set L := n.size with hLdef
  have hpow : 2 ^ (L - 1) ≤ n := two_pow_pred_le_size (by omega)
  have hnlt : n < 2 ^ L := Nat.lt_size_self n
  have hLr : (200 : ℝ) ≤ L := by exact_mod_cast hL
  have hpowr : (2 : ℝ) ^ (L - 1) ≤ n := by exact_mod_cast hpow
  have hnltr : (n : ℝ) < 2 ^ L := by exact_mod_cast hnlt
  have h22 : (2 : ℝ) ^ (L - 1) = 2 * 2 ^ (L - 2) := by
    rw [← pow_succ']; congr 1; omega
  have h2ge : (1 : ℝ) ≤ 2 ^ (L - 2) := one_le_pow₀ (by norm_num)
  have h2ge' : (4 : ℝ) ≤ 2 ^ (L - 2) := by
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (L - 2) := pow_le_pow_right₀ (by norm_num) (by omega)
  set x : ℝ := (n : ℝ) - 1 with hxdef
  have hxlow : (2 : ℝ) ^ (L - 2) ≤ x := by rw [hxdef]; linarith
  have hx2 : 2 ≤ x := by linarith
  have hxpos : 0 < x := by linarith
  have hxn : x ≤ n := by rw [hxdef]; linarith
  -- Proposition B
  have hn3 : 3 ≤ n := by
    have : (3 : ℝ) ≤ n := by linarith
    exact_mod_cast this
  have hB := norm_Snq_propB hq r hn3 α
  -- logarithms
  have hlog2 := Real.log_two_gt_d9
  have hlog2' := Real.log_two_lt_d9
  have hlogx_up : Real.log x ≤ L := by
    have : Real.log x ≤ Real.log ((2 : ℝ) ^ L) := Real.log_le_log hxpos (by linarith)
    rw [Real.log_pow] at this
    nlinarith
  have hlogx_low : ((L : ℝ) - 2) * Real.log 2 ≤ Real.log x := by
    have := Real.log_le_log (by positivity) hxlow
    rw [Real.log_pow] at this
    have hc : ((L - 2 : ℕ) : ℝ) = (L : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
    rw [hc] at this; exact this
  have hlogx0 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hlogL0 : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
  -- the exponent
  set η := eta 300 L
  have hd := two_eta_le_dnorm h1 h2
  have hη0 : 0 ≤ η := by simp only [η, eta]; positivity
  have hd2 : 4 * η ^ 2 ≤ dnorm (2 * α) ^ 2 := by nlinarith
  have hexp : 1 - dnorm (2 * α) ^ 2 / 20000 ≤ 1 + (-(η ^ 2 / 5000)) := by linarith
  have hrp : x ^ (1 - dnorm (2 * α) ^ 2 / 20000) ≤ x * x ^ (-(η ^ 2 / 5000)) := by
    calc x ^ (1 - dnorm (2 * α) ^ 2 / 20000) ≤ x ^ (1 + (-(η ^ 2 / 5000))) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) hexp
      _ = x * x ^ (-(η ^ 2 / 5000)) := by rw [Real.rpow_add hxpos, Real.rpow_one]
  have hkey : 10 * Real.log L ≤ η ^ 2 / 5000 * Real.log x := by
    have hq : 10 * (L : ℝ) ≤ 18 * ((L : ℝ) - 2) * Real.log 2 := by nlinarith
    rw [eta_sq300]
    have hLpos : (0 : ℝ) < L := by linarith
    have : 300 ^ 2 * (Real.log L / L) / 5000 * Real.log x =
        Real.log L * (18 * Real.log x) / L := by field_simp; ring
    rw [this, le_div_iff₀ hLpos]
    nlinarith [mul_le_mul_of_nonneg_left hlogx_low hlogL0, mul_le_mul_of_nonneg_left hq hlogL0]
  have hsave : x ^ (-(η ^ 2 / 5000)) ≤ ((L : ℝ) ^ 10)⁻¹ := by
    rw [Real.rpow_def_of_pos hxpos]
    have hL6 : ((L : ℝ) ^ 10)⁻¹ = Real.exp (-(10 * Real.log L)) := by
      rw [Real.exp_neg, show 10 * Real.log L = Real.log ((L : ℝ) ^ 10) by
        rw [Real.log_pow]; push_cast; ring, Real.exp_log (by positivity)]
    rw [hL6, Real.exp_le_exp]
    linarith
  have hL6pos : (0 : ℝ) < (L : ℝ) ^ 10 := by positivity
  calc ‖Snq q r n α‖ ≤ KB * Real.log x ^ 4 * x ^ (1 - dnorm (2 * α) ^ 2 / 20000) := hB
    _ ≤ KB * (L : ℝ) ^ 4 * (n * ((L : ℝ) ^ 10)⁻¹) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hlogx0 hlogx_up 4) KB_pos.le) _ (Real.rpow_nonneg hxpos.le _)
          (by have := KB_pos; positivity)
        calc x ^ (1 - dnorm (2 * α) ^ 2 / 20000) ≤ x * x ^ (-(η ^ 2 / 5000)) := hrp
          _ ≤ n * ((L : ℝ) ^ 10)⁻¹ :=
            mul_le_mul hxn hsave (Real.rpow_nonneg hxpos.le _) (Nat.cast_nonneg n)
    _ = KB * n / (L : ℝ) ^ 6 := by field_simp

/-- **Near `±1/2`** (`0.46 ≤ |α| ≤ 1/2`, runs `≤ R` with `R + 5 ≤ L/(1.3·10⁶ ln L)`):
`|S_{n,q}(α)| ≤ K_B n L^{-6}`. -/
theorem norm_Snq_half {q : ℕ} (hq : 0 < q) (r : ℕ) {n R : ℕ} (hL : 1200 ≤ n.size) (hR : 1 ≤ R)
    (hrun : NoRun n n.size R)
    (hRL : ((R : ℝ) + 5) * (1.3e6 * Real.log n.size) ≤ n.size) {α : ℝ}
    (h1 : 0.46 ≤ |α|) (h2 : |α| ≤ 1 / 2) :
    ‖Snq q r n α‖ ≤ KB * n / (n.size : ℝ) ^ 6 := by
  set L := n.size with hLdef
  have hpow : 2 ^ (L - 1) ≤ n := two_pow_pred_le_size (by omega)
  have hnlt : n < 2 ^ L := Nat.lt_size_self n
  have hLr : (1200 : ℝ) ≤ L := by exact_mod_cast hL
  have hpowr : (2 : ℝ) ^ (L - 1) ≤ n := by exact_mod_cast hpow
  have hnltr : (n : ℝ) < 2 ^ L := by exact_mod_cast hnlt
  have h22 : (2 : ℝ) ^ (L - 1) = 2 * 2 ^ (L - 2) := by
    rw [← pow_succ']; congr 1; omega
  have h2ge' : (4 : ℝ) ≤ 2 ^ (L - 2) := by
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (L - 2) := pow_le_pow_right₀ (by norm_num) (by omega)
  set x : ℝ := (n : ℝ) - 1 with hxdef
  have hxlow : (2 : ℝ) ^ (L - 2) ≤ x := by rw [hxdef]; linarith
  have hx2 : 2 ≤ x := by linarith
  have hxpos : 0 < x := by linarith
  have hxn : x ≤ n := by rw [hxdef]; linarith
  -- Proposition B′
  have hn3 : 3 ≤ n := by
    have : (3 : ℝ) ≤ n := by linarith
    exact_mod_cast this
  have hB := norm_Snq_propBp hq r hn3 hR hrun (D5TheoremJ.dnorm_near_half h1 h2)
  have hlog2 := Real.log_two_gt_d9
  have hlog2' := Real.log_two_lt_d9
  have hlogx_up : Real.log x ≤ L := by
    have : Real.log x ≤ Real.log ((2 : ℝ) ^ L) := Real.log_le_log hxpos (by linarith)
    rw [Real.log_pow] at this
    nlinarith
  have hlogx_low : ((L : ℝ) - 2) * Real.log 2 ≤ Real.log x := by
    have := Real.log_le_log (by positivity) hxlow
    rw [Real.log_pow] at this
    have hc : ((L - 2 : ℕ) : ℝ) = (L : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
    rw [hc] at this; exact this
  have hlogx0 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hlogL0 : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
  -- the exponent
  set c : ℝ := 1 / (88800 * ((R : ℝ) + 5)) with hc
  have hR5 : (0 : ℝ) < (R : ℝ) + 5 := by positivity
  have hkey : 10 * Real.log L ≤ c * Real.log x := by
    -- `c ≥ 1.3·10⁶ ln L / (88800 L)` and `ln x ≥ (L - 2) ln 2`
    have hc' : 1.3e6 * Real.log L / (88800 * L) ≤ c := by
      rw [hc, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hq : 10 * (88800 * (L : ℝ)) ≤ 1.3e6 * (((L : ℝ) - 2) * Real.log 2) := by nlinarith
    have hLpos : (0 : ℝ) < L := by linarith
    calc 10 * Real.log L = Real.log L * (10 * (88800 * L)) / (88800 * L) := by field_simp
      _ ≤ Real.log L * (1.3e6 * (((L : ℝ) - 2) * Real.log 2)) / (88800 * L) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_left hq hlogL0
      _ = 1.3e6 * Real.log L / (88800 * L) * (((L : ℝ) - 2) * Real.log 2) := by ring
      _ ≤ c * Real.log x := by
          apply mul_le_mul hc' hlogx_low (by nlinarith) (by positivity)
  have hrp : x ^ (1 - c) = x * x ^ (-c) := by
    rw [sub_eq_add_neg, Real.rpow_add hxpos, Real.rpow_one]
  have hsave : x ^ (-c) ≤ ((L : ℝ) ^ 10)⁻¹ := by
    rw [Real.rpow_def_of_pos hxpos]
    have hL6 : ((L : ℝ) ^ 10)⁻¹ = Real.exp (-(10 * Real.log L)) := by
      rw [Real.exp_neg, show 10 * Real.log L = Real.log ((L : ℝ) ^ 10) by
        rw [Real.log_pow]; push_cast; ring, Real.exp_log (by positivity)]
    rw [hL6, Real.exp_le_exp]
    linarith
  have hL6pos : (0 : ℝ) < (L : ℝ) ^ 10 := by positivity
  have hKB0 := KB_pos
  have hKp : 0 ≤ 1.002 * (4000 * Real.sqrt 3) := by positivity
  calc ‖Snq q r n α‖ ≤ 1.002 * (4000 * Real.sqrt 3) * Real.log x ^ 4 * x ^ (1 - c) := hB
    _ ≤ KB * (L : ℝ) ^ 4 * (n * ((L : ℝ) ^ 10)⁻¹) := by
        apply mul_le_mul (mul_le_mul D5TheoremJ.KBp_le_KB
          (pow_le_pow_left₀ hlogx0 hlogx_up 4) (by positivity) hKB0.le) _
          (Real.rpow_nonneg hxpos.le _) (by positivity)
        rw [hrp]
        exact mul_le_mul hxn hsave (Real.rpow_nonneg hxpos.le _) (Nat.cast_nonneg n)
    _ = KB * n / (L : ℝ) ^ 6 := by field_simp

/-- **Large frequencies** (proof of Theorem S): for `η ≤ |α| ≤ 1/2` (`K₂ = 300`, `η ≤ 0.04`),
`|S_{n,q}(α)| ≤ K_B n L^{-6}`, for every `q ≥ 1` and `r`, under the run hypothesis. This is the
paper's `|S_{n,q_d}(α)| ≤ (K_B + K_B′) n L^{-6}` (here with `K_B′ ≤ K_B`). -/
theorem norm_Snq_outer {q : ℕ} (hq : 0 < q) (r : ℕ) {n R : ℕ} (hL : 1200 ≤ n.size) (hR : 1 ≤ R)
    (hrun : NoRun n n.size R) (hRL : ((R : ℝ) + 5) * (1.3e6 * Real.log n.size) ≤ n.size)
    (hη : eta 300 n.size ≤ 0.04) {α : ℝ} (h1 : eta 300 n.size ≤ |α|) (h2 : |α| ≤ 1 / 2) :
    ‖Snq q r n α‖ ≤ KB * n / (n.size : ℝ) ^ 6 := by
  rcases le_total |α| 0.46 with h | h
  · exact norm_Snq_middle hq r (by omega) h1 (by linarith)
  · exact norm_Snq_half hq r hL hR hrun hRL h h2

/-! ### Proposition F_q from the published inputs only -/

/-- **Proposition F_q, end to end**: from Vinogradov's estimate (`PublishedInputs.VinogradovDavenport`,
Davenport Ch. 25) and Siegel–Walfisz (`PublishedInputs.SiegelWalfisz`, Davenport Ch. 22) alone:
there is a constant `C₂ ≥ 0` (that of P2) such that the error bound of F_q holds for every
`K₂ > 0`, together with the asymptotic for `ψ_q(n)`. -/
theorem propFq_of_published (hV : PublishedInputs.VinogradovDavenport)
    (hSW : PublishedInputs.SiegelWalfisz) :
    ∃ C₂ : ℝ, 0 ≤ C₂ ∧ (∀ K₂ : ℝ, 0 < K₂ → PropFqMain C₂ K₂) ∧ PropFqSW := by
  obtain ⟨C₂, hC, hP, -⟩ := D5SmallFreq.propF_of_Vinogradov hV
  exact ⟨C₂, hC, fun K₂ hK2 => propFqMain_of_P2 hP hC hK2, propFqSW_of_SW hSW⟩

end DigitSums.D5TheoremS

#print axioms DigitSums.D5TheoremS.minor_arc_q
#print axioms DigitSums.D5TheoremS.transfer_q
#print axioms DigitSums.D5TheoremS.F2q_of
#print axioms DigitSums.D5TheoremS.F3q_of
#print axioms DigitSums.D5TheoremS.fqBound_of
#print axioms DigitSums.D5TheoremS.propFqMain_of_P2
#print axioms DigitSums.D5TheoremS.propFqSW_of_SW
#print axioms DigitSums.D5TheoremS.musq_eq_one_iff
#print axioms DigitSums.D5TheoremS.squarefree_sieve
#print axioms DigitSums.D5TheoremS.norm_Snq_propB
#print axioms DigitSums.D5TheoremS.norm_Snq_propBp
#print axioms DigitSums.D5TheoremS.norm_Snq_outer
#print axioms DigitSums.D5TheoremS.propFq_of_published
