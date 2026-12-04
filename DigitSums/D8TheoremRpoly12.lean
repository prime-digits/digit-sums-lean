import DigitSums.D8TheoremRpoly11

/-!
# D8 §4: Theorem R^poly — the asymptotics and the assembly (work package D8-R10)

Paper: `notes/round4-2026-11-25/papers-staging/D8-central-without-note/central_without_the_note.tex`,
Section `sec:few`, proof of Theorem `thm:wg14-poly`: "Since `r ≤ L^{1/4}+1`, … the following hold
for `L ≥ L₀(A)`: …"

Part A: an explicit "polylog times a smaller power" lemma (`master`).

Status: Lean-checked (kernel); statement fidelity not yet refereed.
-/

set_option autoImplicit false

namespace DigitSums.D8TheoremRpoly12

open Finset Real

/-! ## Part A: `C (1 + log x)² x^b ≤ c x^a` for large `x` -/

/-- **Polylog against a power**: for `0 ≤ b < a` and `c > 0` there is `X₀ ≥ 1` with
`C (1 + log x)² x^b ≤ c x^a` for all `x ≥ X₀`. -/
theorem master {a b : ℝ} (hb : 0 ≤ b) (hab : b < a) (C : ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ X₀ : ℝ, 1 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x → C * (1 + Real.log x) ^ 2 * x ^ b ≤ c * x ^ a := by
  set ε := (a - b) / 4 with hε
  have hε0 : 0 < ε := by rw [hε]; linarith
  set M := |C| * (1 + 1 / ε) ^ 2 / c with hM
  have hM0 : 0 ≤ M := by positivity
  refine ⟨max 1 (M ^ (1 / (2 * ε))), le_max_left _ _, fun x hx => ?_⟩
  have hx1 : 1 ≤ x := le_trans (le_max_left _ _) hx
  have hx0 : 0 < x := by linarith
  have hlog0 : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hlog := Real.log_le_rpow_div hx0.le hε0
  have hxe : 1 ≤ x ^ ε := Real.one_le_rpow hx1 hε0.le
  have h1 : 1 + Real.log x ≤ x ^ ε * (1 + 1 / ε) := by
    have : x ^ ε / ε = x ^ ε * (1 / ε) := by ring
    nlinarith
  have h2 : (1 + Real.log x) ^ 2 ≤ x ^ (2 * ε) * (1 + 1 / ε) ^ 2 := by
    have := pow_le_pow_left₀ (by linarith) h1 2
    rw [mul_pow, ← Real.rpow_natCast (x ^ ε), ← Real.rpow_mul hx0.le] at this
    simpa [mul_comm] using this
  have h3 : M ≤ x ^ (2 * ε) := by
    have hX : M ^ (1 / (2 * ε)) ≤ x := le_trans (le_max_right _ _) hx
    have := Real.rpow_le_rpow (Real.rpow_nonneg hM0 _) hX (by positivity : (0 : ℝ) ≤ 2 * ε)
    rwa [← Real.rpow_mul hM0, one_div_mul_cancel (by positivity), Real.rpow_one] at this
  have hxa : x ^ a = x ^ (2 * ε) * (x ^ (2 * ε) * x ^ b) := by
    rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]; congr 1; rw [hε]; ring
  have hxb0 : 0 ≤ x ^ b := by positivity
  have hx2 : 0 ≤ x ^ (2 * ε) := by positivity
  calc C * (1 + Real.log x) ^ 2 * x ^ b ≤ |C| * (1 + Real.log x) ^ 2 * x ^ b := by
        gcongr; exact le_abs_self C
    _ ≤ |C| * (x ^ (2 * ε) * (1 + 1 / ε) ^ 2) * x ^ b := by gcongr
    _ = (M * c) * (x ^ (2 * ε) * x ^ b) := by rw [hM]; field_simp
    _ ≤ (x ^ (2 * ε) * c) * (x ^ (2 * ε) * x ^ b) := by gcongr
    _ = c * x ^ a := by rw [hxa]; ring

/-! ## Part B: the pieces of the error, each against `2^L L^{-A-1}` -/

lemma rpow_neg_eq_exp {x : ℝ} (hx : 0 < x) (y : ℝ) : x ^ (-y) = Real.exp (-(y * Real.log x)) := by
  rw [Real.rpow_def_of_pos hx]; ring_nf

/-- **Piece 1** (the first term of `E1`, P6's saving against the Wiener norm). -/
theorem piece1 {A c₂ C₆ δ ℓ : ℝ} {L n T K : ℕ} (hL1 : 1 ≤ L) (hn : n < 2 ^ L) (hδ : |δ| ≤ 1)
    (hK1 : 1 ≤ K) (hC₆ : 1 ≤ C₆)
    (hΦ : 1 / 4 * Real.log 2 + 2 * (T + 1) * Real.log L + Real.log (2 * K) +
      2 * K * Real.log (40 * (L : ℝ) ^ 2) + Real.log C₆ + (A + 1) * Real.log L ≤ ℓ ^ c₂) :
    2 ^ ((1 : ℝ) / 4) * ((n - 1 : ℕ) : ℝ) *
        (((L : ℝ) ^ 2) ^ (T + 1) * (2 * K * (1 + 2 * Real.pi * |δ| * (3 * L ^ 2 + 3 * L)) ^ (2 * K))) *
        (C₆ * Real.exp (-(ℓ ^ c₂))) ≤ 2 ^ L * (L : ℝ) ^ (-A - 1) := by
  have hx1 : (1 : ℝ) ≤ L := by exact_mod_cast hL1
  have hx0 : (0 : ℝ) < L := by linarith
  set x : ℝ := (L : ℝ) with hxdef
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK1
  have hn1 : ((n - 1 : ℕ) : ℝ) ≤ 2 ^ L := by
    have : n - 1 ≤ 2 ^ L := by omega
    exact_mod_cast this
  -- each factor is at most the exponential of its logarithm
  have f1 : (2 : ℝ) ^ ((1 : ℝ) / 4) = Real.exp (1 / 4 * Real.log 2) := by
    rw [Real.rpow_def_of_pos (by norm_num)]; ring_nf
  have f2 : (x ^ 2) ^ (T + 1) = Real.exp (2 * (T + 1) * Real.log x) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by positivity), Real.log_pow]; push_cast; ring_nf
  have f3 : (2 * K : ℝ) = Real.exp (Real.log (2 * K)) := (Real.exp_log (by positivity)).symm
  have hbase : 1 + 2 * Real.pi * |δ| * (3 * x ^ 2 + 3 * x) ≤ 40 * x ^ 2 := by
    have hpi := Real.pi_lt_d2
    have h3 : 3 * x ^ 2 + 3 * x ≤ 6 * x ^ 2 := by nlinarith
    have : 2 * Real.pi * |δ| * (3 * x ^ 2 + 3 * x) ≤ 2 * 3.15 * 1 * (6 * x ^ 2) := by
      gcongr
    nlinarith
  have f4 : (1 + 2 * Real.pi * |δ| * (3 * x ^ 2 + 3 * x)) ^ (2 * K) ≤
      Real.exp (2 * K * Real.log (40 * x ^ 2)) := by
    calc (1 + 2 * Real.pi * |δ| * (3 * x ^ 2 + 3 * x)) ^ (2 * K) ≤ (40 * x ^ 2) ^ (2 * K) :=
          pow_le_pow_left₀ (by positivity) hbase _
      _ = Real.exp (2 * K * Real.log (40 * x ^ 2)) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by positivity)]; push_cast; ring_nf
  have f5 : C₆ = Real.exp (Real.log C₆) := (Real.exp_log (by linarith)).symm
  set S := 1 / 4 * Real.log 2 + 2 * (T + 1) * Real.log x + Real.log (2 * K) +
    2 * K * Real.log (40 * x ^ 2) + Real.log C₆
  have hprod : 2 ^ ((1 : ℝ) / 4) * ((x ^ 2) ^ (T + 1) *
      (2 * K * (1 + 2 * Real.pi * |δ| * (3 * x ^ 2 + 3 * x)) ^ (2 * K))) * C₆ ≤ Real.exp S := by
    rw [f1, f2, f3, f5]
    calc Real.exp (1 / 4 * Real.log 2) * (Real.exp (2 * (T + 1) * Real.log x) *
          (Real.exp (Real.log (2 * K)) * (1 + 2 * Real.pi * |δ| * (3 * x ^ 2 + 3 * x)) ^ (2 * K))) *
          Real.exp (Real.log C₆)
        ≤ Real.exp (1 / 4 * Real.log 2) * (Real.exp (2 * (T + 1) * Real.log x) *
          (Real.exp (Real.log (2 * K)) * Real.exp (2 * K * Real.log (40 * x ^ 2)))) *
          Real.exp (Real.log C₆) := by gcongr
      _ = Real.exp S := by simp only [S, ← Real.exp_add]; ring_nf
  have hexp : Real.exp S * Real.exp (-(ℓ ^ c₂)) ≤ x ^ (-A - 1) := by
    rw [← Real.exp_add, show -A - 1 = -(A + 1) by ring, rpow_neg_eq_exp hx0]
    apply Real.exp_le_exp.2
    have : S + (A + 1) * Real.log x ≤ ℓ ^ c₂ := hΦ
    linarith
  calc 2 ^ ((1 : ℝ) / 4) * ((n - 1 : ℕ) : ℝ) * ((x ^ 2) ^ (T + 1) *
        (2 * K * (1 + 2 * Real.pi * |δ| * (3 * x ^ 2 + 3 * x)) ^ (2 * K))) *
        (C₆ * Real.exp (-(ℓ ^ c₂)))
      = ((n - 1 : ℕ) : ℝ) * ((2 ^ ((1 : ℝ) / 4) * ((x ^ 2) ^ (T + 1) *
        (2 * K * (1 + 2 * Real.pi * |δ| * (3 * x ^ 2 + 3 * x)) ^ (2 * K))) * C₆) *
        Real.exp (-(ℓ ^ c₂))) := by ring
    _ ≤ 2 ^ L * (Real.exp S * Real.exp (-(ℓ ^ c₂))) := by
        gcongr
    _ ≤ 2 ^ L * x ^ (-A - 1) := by gcongr

lemma rpow_nat_le_exp {x : ℝ} (hx : 0 < x) (k : ℝ) : x ^ k = Real.exp (k * Real.log x) := by
  rw [Real.rpow_def_of_pos hx]; ring_nf

/-- **Piece 2** (the second term of `E1`: the Taylor remainder after Cauchy–Schwarz). -/
theorem piece2 {A δ R : ℝ} {L n K : ℕ} (hL4 : 4 ≤ L) (hn : n < 2 ^ L) (hR0 : 0 ≤ R)
    (hR : R ≤ 2 * L) (hX : 4 * Real.pi ^ 2 * Real.exp 1 * δ ^ 2 * L / K ≤ 1 / 2)
    (hK : (A + 4) * Real.log L ≤ K * Real.log 2) :
    (Real.sqrt (0.73 * n * L) * Real.sqrt (2 * (n + 1)) + 2 * R * (2 * (n + 1))) *
      (4 * Real.pi ^ 2 * Real.exp 1 * δ ^ 2 * L / K) ^ K ≤ 2 ^ L * (L : ℝ) ^ (-A - 1) := by
  have hx4 : (4 : ℝ) ≤ L := by exact_mod_cast hL4
  have hx0 : (0 : ℝ) < L := by linarith
  set x : ℝ := (L : ℝ) with hxdef
  have hn' : (n : ℝ) + 1 ≤ 2 ^ L := by
    have : n + 1 ≤ 2 ^ L := hn
    exact_mod_cast this
  have hn0 : (0 : ℝ) ≤ n := by positivity
  have h2L : (0 : ℝ) < 2 ^ L := by positivity
  -- the bracket is at most `10 x 2^L`
  have hsq : Real.sqrt (0.73 * n * x) * Real.sqrt (2 * (n + 1)) ≤ 2 * x * 2 ^ L := by
    rw [← Real.sqrt_mul (by positivity)]
    rw [Real.sqrt_le_left (by positivity)]
    have : 0.73 * n * x * (2 * (n + 1)) ≤ 1.46 * x * (2 ^ L) ^ 2 := by
      have h1 : (n : ℝ) ≤ 2 ^ L := by linarith
      have : (n : ℝ) * (n + 1) ≤ (2 ^ L) ^ 2 := by nlinarith
      nlinarith
    nlinarith [sq_nonneg ((2 : ℝ) ^ L)]
  have hbr : Real.sqrt (0.73 * n * x) * Real.sqrt (2 * (n + 1)) + 2 * R * (2 * (n + 1)) ≤
      10 * x * 2 ^ L := by
    have : 2 * R * (2 * (n + 1)) ≤ 8 * x * 2 ^ L := by nlinarith
    linarith
  -- `X^K ≤ x^{-(A+4)}`
  set X := 4 * Real.pi ^ 2 * Real.exp 1 * δ ^ 2 * x / K
  have hX0 : 0 ≤ X := by positivity
  have hXK : X ^ K ≤ x ^ (-(A + 4)) := by
    calc X ^ K ≤ (1 / 2 : ℝ) ^ K := pow_le_pow_left₀ hX0 hX K
      _ = Real.exp (-(K * Real.log 2)) := by
          rw [one_div, inv_pow, ← Real.exp_log (show (0 : ℝ) < 2 ^ K by positivity),
            ← Real.exp_neg, Real.log_pow]
      _ ≤ Real.exp (-((A + 4) * Real.log x)) := Real.exp_le_exp.2 (by linarith)
      _ = x ^ (-(A + 4)) := by rw [rpow_nat_le_exp hx0]; ring_nf
  have hx3 : x * x ^ (-(A + 4)) * 10 ≤ x ^ (-A - 1) := by
    have e : x * x ^ (-(A + 4)) = x ^ (-A - 1) * x ^ (-2 : ℝ) := by
      rw [show x * x ^ (-(A + 4)) = x ^ (1 : ℝ) * x ^ (-(A + 4)) by rw [Real.rpow_one],
        ← Real.rpow_add hx0, ← Real.rpow_add hx0]; ring_nf
    rw [e]
    have : x ^ (-2 : ℝ) * 10 ≤ 1 := by
      rw [Real.rpow_neg hx0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [inv_mul_eq_div, div_le_one (by positivity)]; nlinarith
    have hp : 0 ≤ x ^ (-A - 1) := by positivity
    nlinarith
  calc (Real.sqrt (0.73 * n * x) * Real.sqrt (2 * (n + 1)) + 2 * R * (2 * (n + 1))) * X ^ K
      ≤ (10 * x * 2 ^ L) * x ^ (-(A + 4)) := by
        gcongr
    _ = 2 ^ L * (x * x ^ (-(A + 4)) * 10) := by ring
    _ ≤ 2 ^ L * x ^ (-A - 1) := by gcongr

lemma cos_pi_div_five_le : Real.cos (Real.pi / 5) ≤ 0.82 := by
  rw [Real.cos_pi_div_five]
  have : Real.sqrt 5 ≤ 2.28 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  linarith

lemma rho_pow_le (E : ℕ) : Real.cos (Real.pi / 5) ^ E ≤ Real.exp (-(0.18 * E)) := by
  have h34 := DigitSums.D8TheoremRpoly8.three_quarters_le_cos
  have hρ0 : 0 < Real.cos (Real.pi / 5) := by linarith
  have hlog : Real.log (Real.cos (Real.pi / 5)) ≤ -0.18 := by
    have := Real.log_le_sub_one_of_pos hρ0
    linarith [cos_pi_div_five_le]
  rw [← Real.exp_log (pow_pos hρ0 E), Real.log_pow]
  apply Real.exp_le_exp.2
  have : (0 : ℝ) ≤ E := by positivity
  nlinarith

lemma DeltaDec_le_Gen (n L kstar B : ℕ) :
    DigitSums.D8TheoremRpoly8.DeltaDec n L kstar B ≤
      DigitSums.D8TheoremRpoly9.DeltaGen n L kstar B B := by
  unfold DigitSums.D8TheoremRpoly8.DeltaDec DigitSums.D8TheoremRpoly9.DeltaGen
  have h34 := DigitSums.D8TheoremRpoly8.three_quarters_le_cos
  have h1 := DigitSums.D8TheoremRpoly8.cos_pi_div_five_le_one
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by linarith) h1
    (Nat.sub_le_sub_right (Nat.div_le_div_right (Nat.sub_le _ _)) _)) (by positivity))

/-- **The error `E2`** (I₁, I₂ and the main-term shift) against `3 · 2^L L^{-A-1}`. -/
theorem pieceE2 {A C₇ s w : ℝ} {n L kstar B : ℕ} (hA : 0 ≤ A) (hL4 : 4 ≤ L) (hn : n < 2 ^ L)
    (hC₇ : 0 ≤ C₇) (hL6 : 6 * C₇ ≤ L) (hs : s = (A + 2) * Real.log L + 10)
    (hV : 0 < D8TheoremRpoly.Vodd w) (hR : 2 / D8TheoremRpoly.Vodd w ≤ 2 * L) (hw : 1 ≤ w)
    (hks : 2 * kstar ≤ L) {Eb : ℝ}
    (hE : Eb ≤ (((kstar - 1 - B) / B - DigitSums.D8TheoremRpoly7.Tb n L : ℕ) : ℝ))
    (h5a : Real.log 12 + (A + 2) * Real.log L + (s + 1) * Real.log w ≤ L / 2 * Real.log 2)
    (h5b : Real.log 8 + (A + 3) * Real.log L + (s + 1) * Real.log w +
      DigitSums.D8TheoremRpoly7.Tb n L * Real.log 2 - 0.18 * Eb ≤ 0) :
    DigitSums.D8TheoremRpoly11.E2 C₇ s w n L kstar B ≤ 3 * (2 ^ L * (L : ℝ) ^ (-A - 1)) := by
  have hx4 : (4 : ℝ) ≤ L := by exact_mod_cast hL4
  have hx0 : (0 : ℝ) < L := by linarith
  set x : ℝ := (L : ℝ) with hxdef
  set V := D8TheoremRpoly.Vodd w
  set R := 2 / V with hRdef
  have hR0 : 0 < R := by positivity
  set T := DigitSums.D8TheoremRpoly7.Tb n L
  set ρ := Real.cos (Real.pi / 5)
  have hρ0 : 0 ≤ ρ := by linarith [DigitSums.D8TheoremRpoly8.three_quarters_le_cos]
  set E := (kstar - 1 - B) / B - T
  set Δg := DigitSums.D8TheoremRpoly9.DeltaGen n L kstar B B
  set Δd := DigitSums.D8TheoremRpoly8.DeltaDec n L kstar B
  have hΔd : Δd ≤ Δg := DeltaDec_le_Gen n L kstar B
  have hΔd0 : 0 ≤ Δd := DigitSums.D8TheoremRpoly8.DeltaDec_nonneg _ _ _ _
  have hw0 : 0 < w := by linarith
  have hws : w ^ s = Real.exp (s * Real.log w) := by rw [Real.rpow_def_of_pos hw0]; ring_nf
  have hs1 : 0 ≤ s := by rw [hs]; have := Real.log_nonneg (show (1 : ℝ) ≤ x by linarith); positivity
  have hws1 : 1 ≤ w ^ s := Real.one_le_rpow hw hs1
  set W1 := Real.exp ((s + 1) * Real.log w)
  have hW1 : w ^ s * w = W1 := by
    rw [hws, show W1 = Real.exp (s * Real.log w + Real.log w) by simp only [W1]; ring_nf,
      Real.exp_add, Real.exp_log hw0]
  have hn' : (n : ℝ) ≤ 2 ^ L := by exact_mod_cast hn.le
  have h2L : (2 : ℝ) ^ L = 2 ^ (x / 2) * 2 ^ (x / 2) := by
    rw [← Real.rpow_add (by norm_num), add_halves, Real.rpow_natCast]
  have h2half : (0 : ℝ) < 2 ^ (x / 2) := by positivity
  have hxA : x ^ (-A - 1) = Real.exp (-((A + 1) * Real.log x)) := by
    rw [Real.rpow_def_of_pos hx0]; ring_nf
  -- piece 4: `6 C₇ e^{-s} n ≤ 2^L x^{-A-1}`
  have hp4 : 6 * C₇ * Real.exp (-s) * n ≤ 2 ^ L * x ^ (-A - 1) := by
    have he : Real.exp (-s) ≤ Real.exp (-((A + 2) * Real.log x)) := by
      apply Real.exp_le_exp.2; rw [hs]; linarith
    have hxA2 : Real.exp (-((A + 2) * Real.log x)) = x ^ (-A - 1) / x := by
      rw [hxA, eq_div_iff hx0.ne', ← Real.exp_log hx0, ← Real.exp_add, Real.exp_log hx0]
      congr 1; ring
    have hpos : 0 ≤ x ^ (-A - 1) := by positivity
    calc 6 * C₇ * Real.exp (-s) * n ≤ 6 * C₇ * (x ^ (-A - 1) / x) * 2 ^ L := by
          rw [← hxA2]; gcongr
      _ = (6 * C₇ / x) * (2 ^ L * x ^ (-A - 1)) := by ring
      _ ≤ 1 * (2 ^ L * x ^ (-A - 1)) := by
          gcongr; rw [div_le_one hx0]; exact hL6
      _ = _ := one_mul _
  -- piece 5a
  have hk2 : (2 : ℝ) ^ kstar ≤ 2 ^ (x / 2) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
      have : (2 * kstar : ℝ) ≤ x := by rw [hxdef]; exact_mod_cast hks
      linarith)
  have hp5a : R * W1 * (4 + 2 * 2 ^ kstar) ≤ 2 ^ L * x ^ (-A - 1) := by
    have hexp : 12 * x * W1 ≤ x ^ (-A - 1) * 2 ^ (x / 2) := by
      have h1 : 12 * x ^ (A + 2) * W1 ≤ 2 ^ (x / 2) := by
        rw [show (12 : ℝ) = Real.exp (Real.log 12) by rw [Real.exp_log (by norm_num)],
          rpow_nat_le_exp hx0, show W1 = Real.exp ((s + 1) * Real.log w) from rfl,
          rpow_nat_le_exp (by norm_num : (0 : ℝ) < 2), ← Real.exp_add, ← Real.exp_add]
        apply Real.exp_le_exp.2; linarith
      have h2 : x ^ (A + 2) = x * (x ^ (-A - 1))⁻¹ := by
        rw [← Real.rpow_neg hx0.le, show -(-A - 1) = A + 1 by ring, show A + 2 = 1 + (A + 1) by ring,
          Real.rpow_add hx0, Real.rpow_one]
      rw [h2] at h1
      have hp : 0 < x ^ (-A - 1) := by positivity
      have : 12 * x * W1 = x ^ (-A - 1) * (12 * (x * (x ^ (-A - 1))⁻¹) * W1) := by
        field_simp
      rw [this]; gcongr
    have hb : 4 + 2 * (2 : ℝ) ^ kstar ≤ 6 * 2 ^ (x / 2) := by
      have : (1 : ℝ) ≤ 2 ^ (x / 2) := Real.one_le_rpow (by norm_num) (by linarith)
      linarith
    calc R * W1 * (4 + 2 * 2 ^ kstar) ≤ (2 * x) * W1 * (6 * 2 ^ (x / 2)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hR (by positivity)) hb (by positivity)
            (by positivity)
      _ = (12 * x * W1) * 2 ^ (x / 2) := by ring
      _ ≤ (x ^ (-A - 1) * 2 ^ (x / 2)) * 2 ^ (x / 2) := by gcongr
      _ = 2 ^ L * x ^ (-A - 1) := by rw [h2L]; ring
  -- piece 5b
  have hp5b : R * W1 * (2 * (2 * x * 2 ^ L * 2 ^ T * ρ ^ E)) ≤ 2 ^ L * x ^ (-A - 1) := by
    have hρE : ρ ^ E ≤ Real.exp (-(0.18 * Eb)) :=
      (rho_pow_le E).trans (Real.exp_le_exp.2 (by linarith))
    have h1 : 8 * x ^ 2 * W1 * 2 ^ T * Real.exp (-(0.18 * Eb)) ≤ x ^ (-A - 1) := by
      rw [show (8 : ℝ) = Real.exp (Real.log 8) by rw [Real.exp_log (by norm_num)],
        show x ^ 2 = Real.exp (2 * Real.log x) by
          rw [← Real.rpow_natCast, rpow_nat_le_exp hx0]; push_cast; ring_nf,
        show W1 = Real.exp ((s + 1) * Real.log w) from rfl,
        show (2 : ℝ) ^ T = Real.exp (T * Real.log 2) by
          rw [← Real.rpow_natCast, rpow_nat_le_exp (by norm_num)],
        hxA, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.2; linarith
    calc R * W1 * (2 * (2 * x * 2 ^ L * 2 ^ T * ρ ^ E))
        ≤ (2 * x) * W1 * (2 * (2 * x * 2 ^ L * 2 ^ T * Real.exp (-(0.18 * Eb)))) := by
          gcongr
      _ = 2 ^ L * (8 * x ^ 2 * W1 * 2 ^ T * Real.exp (-(0.18 * Eb))) := by ring
      _ ≤ 2 ^ L * x ^ (-A - 1) := by gcongr
  -- assemble
  have hΔg : Δg = 2 ^ kstar + 2 * x * 2 ^ L * 2 ^ T * ρ ^ E := rfl
  have hmain : 2 / V * (2 * (n * (C₇ * Real.exp (-s) * V) + 2 * w ^ s) + w ^ s * Δd +
      w ^ s * (w * Δg)) = 4 * C₇ * Real.exp (-s) * n + R * (4 * w ^ s + w ^ s * Δd + W1 * Δg) := by
    rw [← hW1, hRdef]; field_simp; ring
  unfold DigitSums.D8TheoremRpoly11.E2
  rw [hmain]
  have hΔg0 : 0 ≤ Δg := DigitSums.D8TheoremRpoly9.DeltaGen_nonneg _ _ _ _ _
  have hwW : w ^ s ≤ W1 := by rw [← hW1]; nlinarith
  have hbr : R * (4 * w ^ s + w ^ s * Δd + W1 * Δg) ≤
      R * W1 * (4 + 2 * 2 ^ kstar) + R * W1 * (2 * (2 * x * 2 ^ L * 2 ^ T * ρ ^ E)) := by
    have : 4 * w ^ s + w ^ s * Δd + W1 * Δg ≤ W1 * (4 + 2 * Δg) := by nlinarith
    calc R * (4 * w ^ s + w ^ s * Δd + W1 * Δg) ≤ R * (W1 * (4 + 2 * Δg)) := by gcongr
      _ = _ := by rw [hΔg]; ring
  have : 4 * C₇ * Real.exp (-s) * n + 2 * C₇ * Real.exp (-s) * n =
      6 * C₇ * Real.exp (-s) * n := by ring
  linarith

end DigitSums.D8TheoremRpoly12

#print axioms DigitSums.D8TheoremRpoly12.master
#print axioms DigitSums.D8TheoremRpoly12.piece1
#print axioms DigitSums.D8TheoremRpoly12.piece2
#print axioms DigitSums.D8TheoremRpoly12.pieceE2
