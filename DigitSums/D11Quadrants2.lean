import Mathlib
import DigitSums.D11Quadrants

/-!
# D11 (level 1/2 paper), §3 continued: Möbius removal, `eq:E_all`, exponent links

Paper: `papers/D11-level-half/level_half.tex`, §3 (Lemmas `lem:quadA`–`lem:quadC`,
Proposition `prop:k2_universal`). Work package W7a, second part. Continues
`DigitSums.D11Quadrants` (not edited).

Contents:
* Möbius removal of `gcd(·, g) = 1` (the paper's "Möbius inversion on `gcd(Y, g) = 1`
  (`Σ_{e|g} μ(e)`, `O_g(1)` terms)"): `sum_coprime_moebius`, `sum_multiples_AP`,
  `norm_sum_coprime_le`.
* Lemma quadB (R2) with `gcd(d, g) = 1`: `quadB_R2_coprime`.
* Lemma quadC (R2) with `gcd(d̃₂ d̃₂', g) = 1`: `quadC_weyl_bound2`, `quadC_R2_coprime`.
* `eq:E_all` union bound: `E_all_union`, `E_all_union_rpow`.
* Exponent links (rpow) to D11Params: `k2_quadB_explicit`, `k2_quadC_explicit`,
  `quadB_R2_rpow`, `quadC_R2_rpow`.
* Lemma quadA (R3): the crossing sum `sum_vmin_separated` and the Weyl bound for fixed
  `(h'', d̃₂)`, `quadA_R3_inner`.

Not covered: Lemma quadA (R2) (Cauchy–Schwarz on `Y = d̃₂d̃₂'` and the `(u, v)` differencing);
the assembly of `quadA_R3_inner` with Erdős–Turán over all `(d₁, d̃₂, d̃₂')` and with the Möbius
removal (both are routine given `et_finset_B` and `norm_sum_coprime_le`, but not written);
Lemma `lem:torus_2d` (2-D Fejér smoothing).

No published theorem is taken as a hypothesis.
-/

namespace DigitSums
namespace D11Quadrants2

open Finset
open DigitSums.ErdosTuran DigitSums.D11 DigitSums.D11Quadrants
open ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

/-! ## Part 1. Möbius inversion over `e | g` and multiples in an interval -/

lemma sum_moebius_divisors (n : ℕ) : ∑ d ∈ n.divisors, (μ d : ℤ) = if n = 1 then 1 else 0 := by
  rw [← coe_mul_zeta_apply, moebius_mul_coe_zeta, ArithmeticFunction.one_apply]

lemma mem_divisors_gcd (d : ℤ) (g : ℕ) (hg : 0 < g) (e : ℕ) :
    e ∈ (Int.gcd d g).divisors ↔ e ∈ g.divisors ∧ (e : ℤ) ∣ d := by
  have hg0 : Int.gcd d g ≠ 0 := (Int.gcd_pos_of_ne_zero_right _ (by exact_mod_cast hg.ne')).ne'
  rw [Nat.mem_divisors, Nat.mem_divisors]
  constructor
  · rintro ⟨h1, -⟩
    refine ⟨⟨?_, hg.ne'⟩, ?_⟩
    · exact Int.natCast_dvd_natCast.mp ((Int.natCast_dvd_natCast.mpr h1).trans (Int.gcd_dvd_right _ _))
    · exact (Int.natCast_dvd_natCast.mpr h1).trans (Int.gcd_dvd_left _ _)
  · rintro ⟨⟨h1, -⟩, h2⟩
    have := Int.dvd_gcd h2 (Int.natCast_dvd_natCast.mpr h1)
    exact ⟨Int.natCast_dvd_natCast.mp (by exact_mod_cast this), hg0⟩

/-- `1_{gcd(d, g) = 1} = Σ_{e | g, e | d} μ(e)`. -/
lemma coprime_indicator (d : ℤ) (g : ℕ) (hg : 0 < g) :
    (if Int.gcd d g = 1 then (1 : ℂ) else 0) =
      ∑ e ∈ g.divisors, if (e : ℤ) ∣ d then ((μ e : ℤ) : ℂ) else 0 := by
  rw [← sum_filter]
  have hf : g.divisors.filter (fun e : ℕ => (e : ℤ) ∣ d) = (Int.gcd d g).divisors := by
    ext e; rw [mem_filter, mem_divisors_gcd d g hg]
  rw [hf]
  have := congrArg (fun z : ℤ => (z : ℂ)) (sum_moebius_divisors (Int.gcd d g))
  push_cast at this
  rw [this]

/-- **Möbius removal**: `Σ_{d ∈ I, gcd(d, g) = 1} f(d) = Σ_{e | g} μ(e) Σ_{d ∈ I, e | d} f(d)`. -/
theorem sum_coprime_moebius (g : ℕ) (hg : 0 < g) (I : Finset ℤ) (f : ℤ → ℂ) :
    ∑ d ∈ I.filter (fun d => Int.gcd d g = 1), f d =
      ∑ e ∈ g.divisors, ((μ e : ℤ) : ℂ) * ∑ d ∈ I.filter (fun d => (e : ℤ) ∣ d), f d := by
  rw [sum_filter]
  have : ∀ d ∈ I, (if Int.gcd d g = 1 then f d else 0) =
      ∑ e ∈ g.divisors, (if (e : ℤ) ∣ d then ((μ e : ℤ) : ℂ) else 0) * f d := by
    intro d _
    rw [← sum_mul, ← coprime_indicator d g hg]
    split_ifs <;> simp
  rw [sum_congr rfl this, sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [mul_sum, sum_filter]
  refine sum_congr rfl fun d _ => ?_
  split_ifs <;> simp

/-- **Multiples of `e` in `[a, a+N)`** form an arithmetic progression `e(lo + k)`, `k < n`, with
`n ≤ N`. -/
theorem sum_multiples_AP (a : ℤ) (N e : ℕ) (he : 0 < e) :
    ∃ (lo : ℤ) (n : ℕ), n ≤ N ∧ ∀ f : ℤ → ℂ,
      ∑ d ∈ (Ico a (a + N)).filter (fun d => (e : ℤ) ∣ d), f d =
        ∑ k ∈ range n, f (e * (lo + k)) := by
  have hez : (0 : ℤ) < e := by exact_mod_cast he
  set lo : ℤ := -((-a) / e)
  set hi : ℤ := (a + N - 1) / e + 1
  have hlo : ∀ q : ℤ, lo ≤ q ↔ a ≤ e * q := by
    intro q
    simp only [lo]
    rw [neg_le, Int.le_ediv_iff_mul_le hez]
    constructor <;> intro h <;> linarith
  have hhi : ∀ q : ℤ, q < hi ↔ e * q < a + N := by
    intro q
    simp only [hi]
    rw [Int.lt_add_one_iff, Int.le_ediv_iff_mul_le hez]
    constructor <;> intro h <;> linarith
  have hbij : ∀ f : ℤ → ℂ, ∑ d ∈ (Ico a (a + N)).filter (fun d => (e : ℤ) ∣ d), f d =
      ∑ q ∈ Ico lo hi, f (e * q) := by
    intro f
    refine sum_nbij' (fun d => d / e) (fun q => e * q) ?_ ?_ ?_ ?_ ?_
    · intro d hd
      rw [mem_filter, mem_Ico] at hd
      obtain ⟨⟨h1, h2⟩, h3⟩ := hd
      have hd' : e * (d / e) = d := Int.mul_ediv_cancel' h3
      rw [mem_Ico, hlo, hhi, hd']; exact ⟨h1, h2⟩
    · intro q hq
      rw [mem_Ico, hlo, hhi] at hq
      rw [mem_filter, mem_Ico]; exact ⟨hq, dvd_mul_right _ _⟩
    · intro d hd
      rw [mem_filter] at hd
      exact Int.mul_ediv_cancel' hd.2
    · intro q _
      exact Int.mul_ediv_cancel_left q hez.ne'
    · intro d hd
      rw [mem_filter] at hd
      rw [Int.mul_ediv_cancel' hd.2]
  have hcard : (Ico lo hi).card ≤ N := by
    have : (Ico lo hi).card = ((Ico a (a + N)).filter (fun d => (e : ℤ) ∣ d)).card := by
      refine card_nbij' (fun q => e * q) (fun d => d / e) ?_ ?_ ?_ ?_
      · intro q hq
        rw [mem_coe, mem_Ico, hlo, hhi] at hq
        rw [mem_coe, mem_filter, mem_Ico]; exact ⟨hq, dvd_mul_right _ _⟩
      · intro d hd
        rw [mem_coe, mem_filter, mem_Ico] at hd
        obtain ⟨⟨h1, h2⟩, h3⟩ := hd
        have hd' : e * (d / e) = d := Int.mul_ediv_cancel' h3
        rw [mem_coe, mem_Ico, hlo, hhi, hd']; exact ⟨h1, h2⟩
      · intro q _; exact Int.mul_ediv_cancel_left q hez.ne'
      · intro d hd
        rw [mem_coe, mem_filter] at hd
        exact Int.mul_ediv_cancel' hd.2
    rw [this]
    refine le_trans (card_filter_le _ _) ?_
    rw [Int.card_Ico]; omega
  refine ⟨lo, (hi - lo).toNat, ?_, fun f => ?_⟩
  · rw [Int.card_Ico] at hcard; exact hcard
  · rw [hbij f]
    rcases le_or_gt hi lo with hle | hlt
    · rw [Ico_eq_empty_of_le hle, sum_empty, show (hi - lo).toNat = 0 by omega, range_zero,
        sum_empty]
    · have : hi = lo + ((hi - lo).toNat : ℕ) := by omega
      rw [this, sum_Ico_int_eq_range, ← this]

/-- Norm form of the Möbius removal: `|Σ_{d ∈ I, gcd(d,g)=1} f(d)| ≤ Σ_{e | g} |Σ_{d ∈ I, e|d} f(d)|`
(using `|μ| ≤ 1`). -/
theorem norm_sum_coprime_le (g : ℕ) (hg : 0 < g) (I : Finset ℤ) (f : ℤ → ℂ) :
    ‖∑ d ∈ I.filter (fun d => Int.gcd d g = 1), f d‖ ≤
      ∑ e ∈ g.divisors, ‖∑ d ∈ I.filter (fun d => (e : ℤ) ∣ d), f d‖ := by
  rw [sum_coprime_moebius g hg I f]
  refine le_trans (norm_sum_le _ _) (sum_le_sum fun e _ => ?_)
  rw [norm_mul]
  have : ‖((μ e : ℤ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast]; exact_mod_cast abs_moebius_le_one
  calc ‖((μ e : ℤ) : ℂ)‖ * _ ≤ 1 * _ := mul_le_mul_of_nonneg_right this (norm_nonneg _)
    _ = _ := one_mul _

/-! ## Part 2. Erdős–Turán with an absolute Weyl bound; Lemma quadB (R2) with `gcd(d, g) = 1` -/

open scoped Classical in
/-- Erdős–Turán on a finite set with an absolute bound `B` on the Weyl sums:
`#{a ∈ 𝒟 : ‖x_a‖ ≤ Δ} ≤ |𝒟|(2Δ + 8/(H+1)) + 2B(1 + log H)`. -/
theorem et_finset_B {α : Type*} (𝒟 : Finset α) (x : α → ℝ) (Δ : ℝ) (hΔ : 0 ≤ Δ) (H : ℕ)
    (hH : 1 ≤ H) (B : ℝ) (hB : 0 ≤ B) (hW : ∀ h ∈ Icc 1 H, ‖∑ a ∈ 𝒟, e (h * x a)‖ ≤ B) :
    ((𝒟.filter fun a => nearInt Δ (x a)).card : ℝ) ≤
      𝒟.card * (2 * Δ + 8 / (H + 1)) + 2 * B * (1 + Real.log H) := by
  have h := et_nearInt_count (fun a : 𝒟 => x a.1) Δ hΔ H
  rw [Fintype.card_coe] at h
  have hc : (univ.filter fun a : 𝒟 => nearInt Δ (x a.1)).card =
      (𝒟.filter fun a => nearInt Δ (x a)).card := by
    rw [card_filter, card_filter]
    exact Finset.sum_coe_sort 𝒟 (fun a => if nearInt Δ (x a) then 1 else 0)
  rw [hc] at h
  have h2 : ∑ h ∈ Icc 1 H, ‖∑ n : 𝒟, e (h * x n.1)‖ / h ≤ ∑ h ∈ Icc 1 H, B / (h : ℝ) := by
    refine sum_le_sum fun h hh => ?_
    have hp : (0 : ℝ) < h := by rw [mem_Icc] at hh; exact_mod_cast hh.1
    rw [Finset.sum_coe_sort 𝒟 (fun a => e (h * x a))]
    exact div_le_div_of_nonneg_right (hW h hh) hp.le
  have h3 := sum_const_div_le H hH B hB
  have : (𝒟.card : ℝ) * (2 * Δ + 8 / (H + 1)) = 2 * Δ * 𝒟.card + 8 * 𝒟.card / (H + 1) := by ring
  rw [this]; linarith

/-- The real-number bookkeeping behind Lemma quadB (R2): with `M = M''G`, `G ≤ 2H'`,
`4H'Q² ≤ M`, `4H'Q² ≤ N`, `Q² ≤ N`, `MQ² ≤ N²`, `n ≤ N`, `t ≤ 2N`:
`2(t/M'' + 1)(n + M''(1 + log M'')) ≤ (2√(2 + log M) N/Q)²`. -/
lemma weyl_alg (N n t M M'' G H' Q : ℝ) (hN : 1 ≤ N) (hn : n ≤ N) (hn0 : 0 ≤ n) (ht : t ≤ 2 * N)
    (ht0 : 0 ≤ t) (hM'' : 1 ≤ M'') (hMM : M'' * G = M) (hG1 : 1 ≤ G) (hGH : G ≤ 2 * H')
    (hQ1 : 1 ≤ Q) (h4M : 4 * H' * Q ^ 2 ≤ M) (h4N : 4 * H' * Q ^ 2 ≤ N) (hQN : Q ^ 2 ≤ N)
    (hMN : M * Q ^ 2 ≤ N ^ 2) :
    2 * (t / M'' + 1) * (n + M'' * (1 + Real.log M'')) ≤
      (2 * Real.sqrt (2 + Real.log M) / Q * N) ^ 2 := by
  have hQ0 : 0 < Q := by linarith
  have hM1 : 1 ≤ M := by nlinarith
  have hH'0 : 0 ≤ H' := by linarith
  have hM''M : M'' ≤ M := by nlinarith
  have hlM : 0 ≤ Real.log M := Real.log_nonneg hM1
  have hlog : Real.log M'' ≤ Real.log M := Real.log_le_log (by linarith) hM''M
  have hlog0 : 0 ≤ Real.log M'' := Real.log_nonneg hM''
  set L := 1 + Real.log M
  have hL0 : 0 ≤ L := by simp only [L]; linarith
  have hinv : 1 / M'' ≤ 2 * H' / M := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
  have A1 : t / M'' ≤ 4 * N * H' / M := by
    calc t / M'' = t * (1 / M'') := by ring
      _ ≤ (2 * N) * (2 * H' / M) := mul_le_mul ht hinv (by positivity) (by positivity)
      _ = 4 * N * H' / M := by ring
  have A2 : n + M'' * (1 + Real.log M'') ≤ N + M * L := by
    have : M'' * (1 + Real.log M'') ≤ M * L :=
      mul_le_mul hM''M (by linarith) (by linarith) (by linarith)
    linarith
  have hB : 2 * (t / M'' + 1) * (n + M'' * (1 + Real.log M'')) ≤ 2 * (4 * N * H' / M + 1) * (N + M * L) := by
    have := mul_le_mul (show t / M'' + 1 ≤ 4 * N * H' / M + 1 by linarith) A2 (by positivity)
      (by positivity)
    calc 2 * (t / M'' + 1) * (n + M'' * (1 + Real.log M''))
        = 2 * ((t / M'' + 1) * (n + M'' * (1 + Real.log M''))) := by ring
      _ ≤ 2 * ((4 * N * H' / M + 1) * (N + M * L)) := by linarith
      _ = _ := by ring
  have t1 : 4 * N ^ 2 * H' / M ≤ N ^ 2 / Q ^ 2 := by
    rw [div_le_div_iff₀ (by linarith) (by positivity)]
    calc 4 * N ^ 2 * H' * Q ^ 2 = N ^ 2 * (4 * H' * Q ^ 2) := by ring
      _ ≤ N ^ 2 * M := mul_le_mul_of_nonneg_left h4M (by positivity)
  have t2 : 4 * N * H' * L ≤ N ^ 2 * L / Q ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    calc 4 * N * H' * L * Q ^ 2 = (N * L) * (4 * H' * Q ^ 2) := by ring
      _ ≤ (N * L) * N := mul_le_mul_of_nonneg_left h4N (by positivity)
      _ = N ^ 2 * L := by ring
  have t3 : N ≤ N ^ 2 / Q ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    calc N * Q ^ 2 ≤ N * N := mul_le_mul_of_nonneg_left hQN (by positivity)
      _ = N ^ 2 := by ring
  have t4 : M * L ≤ N ^ 2 * L / Q ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    calc M * L * Q ^ 2 = L * (M * Q ^ 2) := by ring
      _ ≤ L * N ^ 2 := mul_le_mul_of_nonneg_left hMN hL0
      _ = N ^ 2 * L := by ring
  have hexp : 2 * (4 * N * H' / M + 1) * (N + M * L) =
      2 * (4 * N ^ 2 * H' / M + 4 * N * H' * L + N + M * L) := by
    field_simp; ring
  have hs : Real.sqrt (2 + Real.log M) ^ 2 = 2 + Real.log M := Real.sq_sqrt (by linarith)
  have hsq : (2 * Real.sqrt (2 + Real.log M) / Q * N) ^ 2 = 4 * (2 + Real.log M) * N ^ 2 / Q ^ 2 := by
    rw [div_mul_eq_mul_div, div_pow, mul_pow, mul_pow, hs]; ring
  have e2 : 4 * (2 + Real.log M) * N ^ 2 / Q ^ 2 =
      2 * (N ^ 2 / Q ^ 2 + N ^ 2 * L / Q ^ 2 + N ^ 2 / Q ^ 2 + N ^ 2 * L / Q ^ 2) := by
    simp only [L]; field_simp; ring
  rw [hsq, e2]
  calc _ ≤ 2 * (4 * N * H' / M + 1) * (N + M * L) := hB
    _ = _ := hexp
    _ ≤ _ := by linarith

/-- One Möbius piece of Lemma quadB (R2): for `c = hA e²·`, a full progression of length
`n ≤ N`, `|Σ_{k<n} e(c(lo+k)²/M)| ≤ 2√(2 + log M) N/Q`, provided `gcd(2c, M) ≤ 2H'` and the
`Q`-conditions. -/
lemma quadB_piece (c lo : ℤ) (M n N : ℕ) (hM : 1 ≤ M) (hN : 1 ≤ N) (hn : n ≤ N) (H' Q : ℝ)
    (hG : ((Int.gcd (2 * c) M : ℕ) : ℝ) ≤ 2 * H') (hQ1 : 1 ≤ Q) (h4M : 4 * H' * Q ^ 2 ≤ M)
    (h4N : 4 * H' * Q ^ 2 ≤ N) (hQN : Q ^ 2 ≤ N) (hMN : (M : ℝ) * Q ^ 2 ≤ N ^ 2) :
    ‖∑ k ∈ range n, e (((c * (lo + k) ^ 2 : ℤ) : ℝ) / M)‖ ≤
      2 * Real.sqrt (2 + Real.log M) / Q * N := by
  have hQ0 : 0 < Q := by linarith
  have hWN : 0 ≤ 2 * Real.sqrt (2 + Real.log M) / Q * N := by positivity
  rcases Nat.eq_zero_or_pos n with rfl | hn1
  · simp [hWN]
  have hwb := quadB_weyl_bound c lo M hM n hn1
  obtain ⟨hM1, -, hMM, -⟩ := gcd_reduce (2 * c) M hM
  have hG1 : (1 : ℝ) ≤ (Int.gcd (2 * c) M : ℕ) := by
    have : 0 < Int.gcd (2 * c) M :=
      Int.gcd_pos_of_ne_zero_right _ (by exact_mod_cast (show M ≠ 0 by omega))
    exact_mod_cast this
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hnr : (n : ℝ) ≤ N := by exact_mod_cast hn
  have ht : ((2 * n - 1 : ℕ) : ℝ) ≤ 2 * N := by
    have : 2 * n - 1 ≤ 2 * N := by omega
    exact_mod_cast this
  have hal := weyl_alg N n ((2 * n - 1 : ℕ) : ℝ) M (M / Int.gcd (2 * c) M : ℕ)
    (Int.gcd (2 * c) M : ℕ) H' Q hNr hnr (by positivity) ht (by positivity)
    (by exact_mod_cast hM1) (by exact_mod_cast hMM) hG1 hG hQ1 h4M h4N hQN hMN
  have hsq := le_trans hwb hal
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) hWN (by norm_num : (2 : ℕ) ≠ 0)).mp hsq

open scoped Classical in
/-- **Lemma `lem:quadB`(R2) with the condition `gcd(d, g) = 1`** (the set `𝒟_B` of the paper),
with explicit constants. Let `𝒟 = {d ∈ [a, a+N) : gcd(d, g) = 1}`, `gcd(A, M) = 1`
(`M = M₁'`), `Q = X^{5δ}` with `H ≤ Q` (`H = H_ℰ`; with `Q ≤ H+1`, `Δ = Δ_B ≤ 1/Q` the first term is
`≤ 10|𝒟|/Q`), `4g²Q³ ≤ M`, `4g²Q³ ≤ N`, `MQ² ≤ N²`. Then
`#{d ∈ 𝒟 : ‖A d²/M‖ ≤ Δ} ≤ |𝒟|(2Δ + 8/(H+1)) + N · 4τ(g)√(2 + log M)(1 + log H)/Q`,
`τ(g)` the number of divisors of `g`. Since `|𝒟| ≫_g N`, this is the paper's
`|ℰ_A^B|/|𝒟_B| ≪_g X^{-5δ}(log X)²`. Proof: Möbius over `e | g` (`norm_sum_coprime_le`), each
piece a full quadratic sum `Σ_k e(hAe²(lo+k)²/M)` (`sum_multiples_AP`), Weyl differencing via
`vdc_step` (`quadB_weyl_bound`), and `gcd(2hAe², M) ≤ 2Hg²`. -/
theorem quadB_R2_coprime (g : ℕ) (hg : 1 ≤ g) (A a : ℤ) (M N H : ℕ) (hM : 1 ≤ M) (hN : 1 ≤ N)
    (hH : 1 ≤ H) (hcop : IsCoprime A (M : ℤ)) (Δ Q : ℝ) (hΔ : 0 ≤ Δ) (hQ1 : 1 ≤ Q)
    (hHQ : (H : ℝ) ≤ Q) (hQM : 4 * (g : ℝ) ^ 2 * Q ^ 3 ≤ M)
    (hQN : 4 * (g : ℝ) ^ 2 * Q ^ 3 ≤ N) (hMN : (M : ℝ) * Q ^ 2 ≤ N ^ 2) :
    ((((Ico a (a + N)).filter fun d => Int.gcd d g = 1).filter fun d =>
        nearInt Δ (((A * d ^ 2 : ℤ) : ℝ) / M)).card : ℝ) ≤
      (((Ico a (a + N)).filter fun d => Int.gcd d g = 1).card : ℝ) * (2 * Δ + 8 / (H + 1)) +
        N * (4 * g.divisors.card * Real.sqrt (2 + Real.log M) * (1 + Real.log H) / Q) := by
  have hQ0 : 0 < Q := by linarith
  have hg0 : 0 < g := hg
  have hgr : (1 : ℝ) ≤ g := by exact_mod_cast hg
  set W := 2 * Real.sqrt (2 + Real.log M) / Q * N with hW
  have hW0 : 0 ≤ W := by positivity
  have key := et_finset_B ((Ico a (a + N)).filter fun d => Int.gcd d g = 1)
    (fun d => ((A * d ^ 2 : ℤ) : ℝ) / M) Δ hΔ H hH (g.divisors.card * W) (by positivity) (by
      intro h hh
      have hh1 : 1 ≤ h := (mem_Icc.mp hh).1
      have hhH : (h : ℝ) ≤ H := by exact_mod_cast (mem_Icc.mp hh).2
      have hsum : ∀ d : ℤ, e (h * (((A * d ^ 2 : ℤ) : ℝ) / M)) =
          e (((((h : ℤ) * A) * d ^ 2 : ℤ) : ℝ) / M) := by
        intro d; congr 1; push_cast; ring
      rw [sum_congr rfl (fun d _ => hsum d)]
      refine le_trans (norm_sum_coprime_le g hg0 _ _) ?_
      refine le_trans (sum_le_sum (g := fun _ => W) fun q hq => ?_)
        (by rw [sum_const, nsmul_eq_mul])
      have he0 : 0 < q := Nat.pos_of_mem_divisors hq
      have heg : q ≤ g := Nat.divisor_le hq
      obtain ⟨lo, n, hn, hAP⟩ := sum_multiples_AP a N q he0
      rw [hAP]
      have hk : ∀ k : ℕ, e (((((h : ℤ) * A) * ((q : ℤ) * (lo + k)) ^ 2 : ℤ) : ℝ) / M) =
          e (((((h : ℤ) * (q : ℤ) ^ 2 * A) * (lo + k) ^ 2 : ℤ) : ℝ) / M) := by
        intro k; congr 1; push_cast; ring
      rw [sum_congr rfl (fun k _ => hk k)]
      have hG : ((Int.gcd (2 * ((h : ℤ) * (q : ℤ) ^ 2 * A)) M : ℕ) : ℝ) ≤ 2 * (H * (g : ℝ) ^ 2) := by
        have hpos : (0 : ℤ) < 2 * ((h : ℤ) * (q : ℤ) ^ 2) := by
          have : (1 : ℤ) ≤ h := by exact_mod_cast hh1
          have : (1 : ℤ) ≤ q := by exact_mod_cast he0
          positivity
        have h1 := gcd_mul_coprime_le (2 * ((h : ℤ) * (q : ℤ) ^ 2)) A M hpos hcop
        rw [show 2 * ((h : ℤ) * (q : ℤ) ^ 2) * A = 2 * ((h : ℤ) * (q : ℤ) ^ 2 * A) by ring] at h1
        have h2 : ((Int.gcd (2 * ((h : ℤ) * (q : ℤ) ^ 2 * A)) M : ℕ) : ℝ) ≤ 2 * ((h : ℝ) * (q : ℝ) ^ 2) := by
          exact_mod_cast h1
        have her : (q : ℝ) ≤ g := by exact_mod_cast heg
        have h3 : (h : ℝ) * (q : ℝ) ^ 2 ≤ H * (g : ℝ) ^ 2 :=
          mul_le_mul hhH (by gcongr) (by positivity) (by positivity)
        linarith
      have hH'Q : 4 * (H * (g : ℝ) ^ 2) * Q ^ 2 ≤ 4 * (g : ℝ) ^ 2 * Q ^ 3 := by
        have : (H : ℝ) * Q ^ 2 ≤ Q * Q ^ 2 := mul_le_mul_of_nonneg_right hHQ (by positivity)
        have e1 : 4 * (H * (g : ℝ) ^ 2) * Q ^ 2 = 4 * (g : ℝ) ^ 2 * (H * Q ^ 2) := by ring
        have e2 : 4 * (g : ℝ) ^ 2 * Q ^ 3 = 4 * (g : ℝ) ^ 2 * (Q * Q ^ 2) := by ring
        rw [e1, e2]; gcongr
      have hQ2N : Q ^ 2 ≤ (N : ℝ) := by
        have : Q ^ 2 ≤ 4 * (g : ℝ) ^ 2 * Q ^ 3 := by
          have h1 : Q ^ 2 ≤ Q ^ 3 := by
            calc Q ^ 2 = Q ^ 2 * 1 := by ring
              _ ≤ Q ^ 2 * Q := mul_le_mul_of_nonneg_left hQ1 (by positivity)
              _ = Q ^ 3 := by ring
          have h2 : Q ^ 3 ≤ 4 * (g : ℝ) ^ 2 * Q ^ 3 := by
            have : (1 : ℝ) ≤ 4 * (g : ℝ) ^ 2 := by nlinarith
            nlinarith [show (0 : ℝ) ≤ Q ^ 3 by positivity]
          linarith
        linarith
      exact quadB_piece _ lo M n N hM hN hn _ Q hG hQ1 (by linarith) (by linarith) hQ2N hMN)
  refine le_trans key ?_
  have : 2 * ((g.divisors.card : ℝ) * W) * (1 + Real.log H) =
      N * (4 * g.divisors.card * Real.sqrt (2 + Real.log M) * (1 + Real.log H) / Q) := by
    rw [hW]; field_simp; ring
  linarith

/-! ## Part 3. Lemma quadC (R2) with `gcd(d̃₂ d̃₂', g) = 1` -/

/-- Weyl-sum bound of Lemma quadC (R2) for two progressions of lengths `n₁, n₂ ≤ N`:
`|Σ_{i<n₁} Σ_{j<n₂} e(c(lo₁+i)(lo₂+j)/M)| ≤ (N/M'' + 1)(N + M''(1 + log M''))`,
`M'' = M/gcd(c, M)`. -/
theorem quadC_weyl_bound2 (c lo₁ lo₂ : ℤ) (M : ℕ) (hM : 1 ≤ M) (n₁ n₂ N : ℕ) (h₁ : n₁ ≤ N)
    (h₂ : n₂ ≤ N) :
    ‖∑ i ∈ range n₁, ∑ j ∈ range n₂, e (((c * (lo₁ + i) * (lo₂ + j) : ℤ) : ℝ) / M)‖ ≤
      ((N : ℝ) / (M / Int.gcd c M : ℕ) + 1) *
        (N + (M / Int.gcd c M : ℕ) * (1 + Real.log (M / Int.gcd c M : ℕ))) := by
  obtain ⟨hM1, hcop, -, hid⟩ := gcd_reduce c M hM
  have hM''0 : (0 : ℝ) < (M / Int.gcd c M : ℕ) := by exact_mod_cast hM1
  have hlog0 : 0 ≤ Real.log (M / Int.gcd c M : ℕ) := Real.log_nonneg (by exact_mod_cast hM1)
  calc ‖∑ i ∈ range n₁, ∑ j ∈ range n₂, e (((c * (lo₁ + i) * (lo₂ + j) : ℤ) : ℝ) / M)‖
      ≤ ∑ i ∈ range n₁, ‖∑ j ∈ range n₂, e (((c * (lo₁ + i) * (lo₂ + j) : ℤ) : ℝ) / M)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ i ∈ range n₁, vmin N ((((c / (Int.gcd c M : ℤ)) * (lo₁ + i) : ℤ) : ℝ) /
          ((M / Int.gcd c M : ℕ) : ℝ)) := by
        refine sum_le_sum fun i _ => ?_
        rw [← hid]
        have : ∀ j : ℕ, e (((c * (lo₁ + i) * (lo₂ + j) : ℤ) : ℝ) / M) =
            e (((lo₂ : ℝ) + j) * (((c * (lo₁ + i) : ℤ) : ℝ) / M)) := by
          intro j; congr 1; push_cast; ring
        simp_rw [this]
        exact le_trans (norm_geom_vmin lo₂ n₂ _) (vmin_mono _ (by exact_mod_cast h₂))
    _ ≤ ((n₁ : ℝ) / (M / Int.gcd c M : ℕ) + 1) *
          (N + (M / Int.gcd c M : ℕ) * (1 + Real.log (M / Int.gcd c M : ℕ))) :=
        sum_vmin_linear _ lo₁ _ hM1 hcop n₁ N (by positivity)
    _ ≤ _ := by
        gcongr

/-- Real bookkeeping for Lemma quadC (R2): with `M = M''G`, `G ≤ H'`, `H'Q ≤ M`, `Q ≤ N`,
`MQ ≤ N²`: `(N/M'' + 1)(N + M''(1 + log M'')) ≤ N²(4 + 2 log M)/Q`. -/
lemma quadC_alg (N M M'' G H' Q : ℝ) (hN : 1 ≤ N) (hM'' : 1 ≤ M'') (hMM : M'' * G = M)
    (hG1 : 1 ≤ G) (hGH : G ≤ H') (hQ1 : 1 ≤ Q) (hHM : H' * Q ≤ M) (hQN : Q ≤ N)
    (hMN : M * Q ≤ N ^ 2) :
    (N / M'' + 1) * (N + M'' * (1 + Real.log M'')) ≤ N ^ 2 * ((4 + 2 * Real.log M) / Q) := by
  have hQ0 : 0 < Q := by linarith
  have hM1 : 1 ≤ M := by nlinarith
  have hM''M : M'' ≤ M := by nlinarith
  have hlM : 0 ≤ Real.log M := Real.log_nonneg hM1
  have hlog : Real.log M'' ≤ Real.log M := Real.log_le_log (by linarith) hM''M
  have hlog0 : 0 ≤ Real.log M'' := Real.log_nonneg hM''
  have hinv : 1 / M'' ≤ 1 / Q := by
    rw [div_le_div_iff₀ (by linarith) hQ0]; nlinarith
  have e1 : (N / M'' + 1) * (N + M'' * (1 + Real.log M'')) =
      N ^ 2 * (1 / M'') + N * (1 + Real.log M'') + N + M'' * (1 + Real.log M'') := by
    field_simp; ring
  have e2 : N ^ 2 * ((4 + 2 * Real.log M) / Q) = N ^ 2 * (1 / Q) + N ^ 2 * (1 + Real.log M) / Q +
      N ^ 2 / Q + N ^ 2 * (1 + Real.log M) / Q := by field_simp; ring
  rw [e1, e2]
  have t1 : N ^ 2 * (1 / M'') ≤ N ^ 2 * (1 / Q) := mul_le_mul_of_nonneg_left hinv (by positivity)
  have t2 : N * (1 + Real.log M'') ≤ N ^ 2 * (1 + Real.log M) / Q := by
    rw [le_div_iff₀ hQ0]
    calc N * (1 + Real.log M'') * Q ≤ N * (1 + Real.log M) * N := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by linarith)) hQN
            (by linarith) (by positivity)
      _ = N ^ 2 * (1 + Real.log M) := by ring
  have t3 : N ≤ N ^ 2 / Q := by
    rw [le_div_iff₀ hQ0]; nlinarith
  have t4 : M'' * (1 + Real.log M'') ≤ N ^ 2 * (1 + Real.log M) / Q := by
    rw [le_div_iff₀ hQ0]
    calc M'' * (1 + Real.log M'') * Q ≤ M * (1 + Real.log M) * Q := by
          apply mul_le_mul_of_nonneg_right _ hQ0.le
          exact mul_le_mul hM''M (by linarith) (by linarith) (by linarith)
      _ = (1 + Real.log M) * (M * Q) := by ring
      _ ≤ (1 + Real.log M) * N ^ 2 := mul_le_mul_of_nonneg_left hMN (by linarith)
      _ = N ^ 2 * (1 + Real.log M) := by ring
  linarith

/-- Double Möbius removal: `|Σ_{y ∈ I₁, y' ∈ I₂, both prime to g} f(y, y')| ≤
Σ_{q₁, q₂ | g} |Σ_{q₁ | y} Σ_{q₂ | y'} f(y, y')|`. -/
theorem norm_double_coprime_le (g : ℕ) (hg : 0 < g) (I₁ I₂ : Finset ℤ) (f : ℤ → ℤ → ℂ) :
    ‖∑ y ∈ I₁.filter (fun d => Int.gcd d g = 1), ∑ y' ∈ I₂.filter (fun d => Int.gcd d g = 1),
        f y y'‖ ≤
      ∑ q₁ ∈ g.divisors, ∑ q₂ ∈ g.divisors,
        ‖∑ y ∈ I₁.filter (fun d => (q₁ : ℤ) ∣ d), ∑ y' ∈ I₂.filter (fun d => (q₂ : ℤ) ∣ d),
          f y y'‖ := by
  have h1 : ∑ y ∈ I₁.filter (fun d => Int.gcd d g = 1), ∑ y' ∈ I₂.filter (fun d => Int.gcd d g = 1),
      f y y' = ∑ q₂ ∈ g.divisors, ((μ q₂ : ℤ) : ℂ) * ∑ q₁ ∈ g.divisors, ((μ q₁ : ℤ) : ℂ) *
        ∑ y ∈ I₁.filter (fun d => (q₁ : ℤ) ∣ d), ∑ y' ∈ I₂.filter (fun d => (q₂ : ℤ) ∣ d),
          f y y' := by
    simp_rw [sum_coprime_moebius g hg I₂ (f _)]
    rw [sum_comm]
    refine sum_congr rfl fun q₂ _ => ?_
    rw [← mul_sum, sum_coprime_moebius g hg I₁]
  have hμ : ∀ q, ‖((μ q : ℤ) : ℂ)‖ ≤ 1 := fun q => by
    rw [Complex.norm_intCast]; exact_mod_cast abs_moebius_le_one
  rw [h1]
  refine le_trans ?_ (le_of_eq sum_comm)
  refine le_trans (norm_sum_le _ _) (sum_le_sum fun q₂ _ => ?_)
  rw [norm_mul]
  refine le_trans (mul_le_of_le_one_left (norm_nonneg _) (hμ q₂)) ?_
  refine le_trans (norm_sum_le _ _) (sum_le_sum fun q₁ _ => ?_)
  rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hμ q₁)

open scoped Classical in
/-- **Lemma `lem:quadC`(R2) with the conditions `gcd(d̃₂, g) = gcd(d̃₂', g) = 1`** (the set `𝒟`
of the paper, for a fixed `d₁`), with explicit constants. Let `C₁ = {d̃₂ ∈ [a, a+N) : gcd(d̃₂,g)=1}`,
`C₂ = {d̃₂' ∈ [a', a'+N) : gcd(d̃₂',g)=1}`, `a₀ = A d₁²` with `gcd(a₀, M) = 1` (`M = M₁'`), and
`Q = X^{5δ}` with `H ≤ Q` (`H = H_ℰ`), `g²Q² ≤ M` (`M₁' ≥ g X^{10δ}`), `Q ≤ N`
(`D̃₂ ≥ X^{38.9995δ}`), `MQ ≤ N²` (`M₁' ≤ D̃₂²X^{-5δ}`). Then
`#{(d̃₂, d̃₂') ∈ C₁ × C₂ : ‖a₀ d̃₂ d̃₂'/M‖ ≤ Δ} ≤ |C₁ × C₂|(2Δ + 8/(H+1)) + 2τ(g)² N²(4 + 2 log M)(1 + log H)/Q`.
Since `|C₁ × C₂| ≫_g N²` this is the paper's `≪_g X^{-5δ}(log X)²` for `Δ = Δ_A ≤ 1/Q`,
`Q ≤ H + 1`. Proof: double Möbius (`norm_double_coprime_le`), progressions (`sum_multiples_AP`),
`quadC_weyl_bound2` with `c = hq₁q₂a₀`, `gcd(c, M) ≤ hq₁q₂ ≤ Hg²`, and `quadC_alg`. -/
theorem quadC_R2_coprime (g : ℕ) (hg : 1 ≤ g) (a₀ a a' : ℤ) (M N H : ℕ) (hM : 1 ≤ M)
    (hN : 1 ≤ N) (hH : 1 ≤ H) (hcop : IsCoprime a₀ (M : ℤ)) (Δ Q : ℝ) (hΔ : 0 ≤ Δ)
    (hQ1 : 1 ≤ Q) (hHQ : (H : ℝ) ≤ Q) (hQM : (g : ℝ) ^ 2 * Q ^ 2 ≤ M) (hQN : Q ≤ N)
    (hMN : (M : ℝ) * Q ≤ N ^ 2) :
    ((((Ico a (a + N)).filter (fun d => Int.gcd d g = 1) ×ˢ
        (Ico a' (a' + N)).filter (fun d => Int.gcd d g = 1)).filter fun p : ℤ × ℤ =>
          nearInt Δ (((a₀ * p.1 * p.2 : ℤ) : ℝ) / M)).card : ℝ) ≤
      (((Ico a (a + N)).filter (fun d => Int.gcd d g = 1) ×ˢ
        (Ico a' (a' + N)).filter (fun d => Int.gcd d g = 1)).card : ℝ) * (2 * Δ + 8 / (H + 1)) +
        2 * ((g.divisors.card : ℝ) ^ 2 * ((N : ℝ) ^ 2 * ((4 + 2 * Real.log M) / Q))) *
          (1 + Real.log H) := by
  have hQ0 : 0 < Q := by linarith
  have hg0 : 0 < g := hg
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  set V := (N : ℝ) ^ 2 * ((4 + 2 * Real.log M) / Q) with hV
  have hV0 : 0 ≤ V := by
    have : 0 ≤ Real.log M := Real.log_nonneg hMr
    positivity
  refine et_finset_B _ _ Δ hΔ H hH _ (by positivity) ?_
  intro h hh
  have hh1 : 1 ≤ h := (mem_Icc.mp hh).1
  have hhH : (h : ℝ) ≤ H := by exact_mod_cast (mem_Icc.mp hh).2
  set f : ℤ → ℤ → ℂ := fun y y' => e (((((h : ℤ) * a₀) * y * y' : ℤ) : ℝ) / M) with hf
  have hsum : ∑ p ∈ (Ico a (a + N)).filter (fun d => Int.gcd d g = 1) ×ˢ
      (Ico a' (a' + N)).filter (fun d => Int.gcd d g = 1), e (h * (((a₀ * p.1 * p.2 : ℤ) : ℝ) / M)) =
      ∑ y ∈ (Ico a (a + N)).filter (fun d => Int.gcd d g = 1),
        ∑ y' ∈ (Ico a' (a' + N)).filter (fun d => Int.gcd d g = 1), f y y' := by
    rw [sum_product]
    refine sum_congr rfl fun y _ => sum_congr rfl fun y' _ => ?_
    simp only [hf]; congr 1; push_cast; ring
  rw [hsum]
  refine le_trans (norm_double_coprime_le g hg0 _ _ f) ?_
  have hpiece : ∀ q₁ ∈ g.divisors, ∀ q₂ ∈ g.divisors,
      ‖∑ y ∈ (Ico a (a + N)).filter (fun d => (q₁ : ℤ) ∣ d),
        ∑ y' ∈ (Ico a' (a' + N)).filter (fun d => (q₂ : ℤ) ∣ d), f y y'‖ ≤ V := by
    intro q₁ hq₁ q₂ hq₂
    have hq₁0 : 0 < q₁ := Nat.pos_of_mem_divisors hq₁
    have hq₂0 : 0 < q₂ := Nat.pos_of_mem_divisors hq₂
    have hq₁g : (q₁ : ℝ) ≤ g := by exact_mod_cast Nat.divisor_le hq₁
    have hq₂g : (q₂ : ℝ) ≤ g := by exact_mod_cast Nat.divisor_le hq₂
    obtain ⟨lo₁, n₁, hn₁, hAP₁⟩ := sum_multiples_AP a N q₁ hq₁0
    obtain ⟨lo₂, n₂, hn₂, hAP₂⟩ := sum_multiples_AP a' N q₂ hq₂0
    rw [sum_congr rfl (fun y _ => hAP₂ (f y))]
    rw [hAP₁ (fun y => ∑ k ∈ range n₂, f y (q₂ * (lo₂ + k)))]
    set c : ℤ := (h : ℤ) * q₁ * q₂ * a₀
    have hterm : ∀ i j : ℕ, f (q₁ * (lo₁ + i)) (q₂ * (lo₂ + j)) =
        e (((c * (lo₁ + i) * (lo₂ + j) : ℤ) : ℝ) / M) := by
      intro i j; simp only [hf, c]; congr 1; push_cast; ring
    simp_rw [hterm]
    refine le_trans (quadC_weyl_bound2 c lo₁ lo₂ M hM n₁ n₂ N hn₁ hn₂) ?_
    obtain ⟨hM1, -, hMM, -⟩ := gcd_reduce c M hM
    have hG1 : (1 : ℝ) ≤ (Int.gcd c M : ℕ) := by
      have : 0 < Int.gcd c M :=
        Int.gcd_pos_of_ne_zero_right _ (by exact_mod_cast (show M ≠ 0 by omega))
      exact_mod_cast this
    have hGH : ((Int.gcd c M : ℕ) : ℝ) ≤ H * (g : ℝ) ^ 2 := by
      have hpos : (0 : ℤ) < (h : ℤ) * q₁ * q₂ := by
        have : (1 : ℤ) ≤ h := by exact_mod_cast hh1
        have : (1 : ℤ) ≤ q₁ := by exact_mod_cast hq₁0
        have : (1 : ℤ) ≤ q₂ := by exact_mod_cast hq₂0
        positivity
      have h1 := gcd_mul_coprime_le ((h : ℤ) * q₁ * q₂) a₀ M hpos hcop
      have h2 : ((Int.gcd c M : ℕ) : ℝ) ≤ (h : ℝ) * q₁ * q₂ := by exact_mod_cast h1
      have h3 : (h : ℝ) * q₁ * q₂ ≤ H * (g : ℝ) ^ 2 := by
        have : (q₁ : ℝ) * q₂ ≤ (g : ℝ) ^ 2 := by
          rw [sq]; exact mul_le_mul hq₁g hq₂g (by positivity) (by positivity)
        calc (h : ℝ) * q₁ * q₂ = h * (q₁ * q₂) := by ring
          _ ≤ H * (g : ℝ) ^ 2 := mul_le_mul hhH this (by positivity) (by positivity)
      linarith
    have hHM : H * (g : ℝ) ^ 2 * Q ≤ M := by
      have : (H : ℝ) * Q ≤ Q * Q := mul_le_mul_of_nonneg_right hHQ hQ0.le
      nlinarith [sq_nonneg (g : ℝ)]
    exact quadC_alg N M _ _ _ Q hNr (by exact_mod_cast hM1) (by exact_mod_cast hMM) hG1 hGH hQ1
      hHM hQN hMN
  calc ∑ q₁ ∈ g.divisors, ∑ q₂ ∈ g.divisors, _ ≤ ∑ _q₁ ∈ g.divisors, ∑ _q₂ ∈ g.divisors, V :=
        sum_le_sum fun q₁ hq₁ => sum_le_sum fun q₂ hq₂ => hpiece q₁ hq₁ q₂ hq₂
    _ = (g.divisors.card : ℝ) ^ 2 * V := by
        rw [sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]; ring

/-! ## Part 4. The union bound `eq:E_all` -/

/-- **`eq:E_all`, the union bound** (l.296: "a union bound over the `O(L^{ω(g)}X^{3.00δ})`
choices of `(j, S, m', h')`"): if each of the sets `ℰ_i ⊆ 𝒟`, `i ∈ I`, has `|ℰ_i| ≤ ε|𝒟|`, then
`|⋃ ℰ_i| ≤ |I| ε |𝒟|`. -/
theorem E_all_union {ι α : Type*} [DecidableEq α] (I : Finset ι) (𝒟 : Finset α)
    (E : ι → Finset α) (ε : ℝ) (hE : ∀ i ∈ I, ((E i).card : ℝ) ≤ ε * 𝒟.card) :
    ((I.biUnion E).card : ℝ) ≤ I.card * ε * 𝒟.card := by
  calc ((I.biUnion E).card : ℝ) ≤ ∑ i ∈ I, ((E i).card : ℝ) := by exact_mod_cast card_biUnion_le
    _ ≤ ∑ _i ∈ I, ε * 𝒟.card := sum_le_sum hE
    _ = I.card * ε * 𝒟.card := by rw [sum_const, nsmul_eq_mul]; ring

/-- **`eq:E_all` with the exponents** (combined with `D11Params.E_all_exponent`): if the number of
choices is `≤ X^{3δ + c₁}` (the paper: `L^{ω(g)}X^{3.00δ}`) and each exceptional set has density
`≤ X^{-5δ + c₂}` (the paper: `X^{-5δ}(log X)³`, from Lemmas quadA–quadC (R2)–(R4)), with
`c₁ + c₂ ≤ 0.009δ` (log factors), then `|ℰ_all| ≤ X^{-1.99δ}|𝒟|`. -/
theorem E_all_union_rpow {ι α : Type*} [DecidableEq α] (I : Finset ι) (𝒟 : Finset α)
    (E : ι → Finset α) {X δ c₁ c₂ : ℝ} (hX : 1 ≤ X) (hδ : 0 < δ) (hc : c₁ + c₂ ≤ 0.009 * δ)
    (hI : (I.card : ℝ) ≤ X ^ (3 * δ + c₁))
    (hE : ∀ i ∈ I, ((E i).card : ℝ) ≤ X ^ (-5 * δ + c₂) * 𝒟.card) :
    ((I.biUnion E).card : ℝ) ≤ X ^ (-1.99 * δ) * 𝒟.card := by
  have hX0 : 0 < X := by linarith
  refine le_trans (E_all_union I 𝒟 E _ hE) ?_
  have hexp := D11Params.E_all_exponent hδ hc
  have h1 : (I.card : ℝ) * X ^ (-5 * δ + c₂) ≤ X ^ (-1.99 * δ) := by
    calc (I.card : ℝ) * X ^ (-5 * δ + c₂) ≤ X ^ (3 * δ + c₁) * X ^ (-5 * δ + c₂) :=
          mul_le_mul_of_nonneg_right hI (by positivity)
      _ = X ^ (3 * δ - 5 * δ + (c₁ + c₂)) := by rw [← Real.rpow_add hX0]; ring_nf
      _ ≤ X ^ (-1.99 * δ) := Real.rpow_le_rpow_of_exponent_le hX hexp
  exact mul_le_mul_of_nonneg_right h1 (by positivity)

/-! ## Part 5. Exponent links (rpow) -/

open scoped Classical in
/-- Generic form of the first bullet of `prop:k2_universal` with exponents: if
`w + 0.0001δ ≤ e_L + e_Δ`, `L ≥ X^{e_L}`, `Δ = X^{e_Δ}`, `γ ≥ X^{-w}`, `1/(H+1) ≤ γ`,
`1 + log H ≤ X^{0.0001δ}`, and `‖hξ‖ > Δ` for `1 ≤ h ≤ H`, then the count is `≤ 11γL`. -/
theorem k2_explicit_generic (L : ℕ) (ξ β γ : ℝ) (H : ℕ) (hH : 1 ≤ H) {X δ w eL eΔ : ℝ}
    (hX : 1 ≤ X) (hm : w + 0.0001 * δ ≤ eL + eΔ) (hγw : X ^ (-w) ≤ γ) (hL : X ^ eL ≤ L)
    (hlog : 1 + Real.log H ≤ X ^ (0.0001 * δ)) (hHγ : 1 ≤ γ * (H + 1))
    (hgood : ∀ h ∈ Icc 1 H, X ^ eΔ < |(h : ℝ) * ξ - round ((h : ℝ) * ξ)|) :
    ((univ.filter fun t : Fin L => nearInt γ ((t : ℝ) * ξ + β)).card : ℝ) ≤ 11 * γ * L := by
  have hX0 : 0 < X := by linarith
  have hγ0 : 0 < γ := lt_of_lt_of_le (Real.rpow_pos_of_pos hX0 _) hγw
  refine k2_ET_bullet_final L ξ β γ _ hγ0.le H hH (Real.rpow_pos_of_pos hX0 _) hgood hHγ ?_
  have hΔ0 : 0 < X ^ eΔ := Real.rpow_pos_of_pos hX0 _
  calc 1 + Real.log H ≤ X ^ (0.0001 * δ) := hlog
    _ ≤ X ^ (-w + (eL + eΔ)) := Real.rpow_le_rpow_of_exponent_le hX (by linarith)
    _ = X ^ (-w) * (X ^ eL * X ^ eΔ) := by rw [Real.rpow_add hX0, Real.rpow_add hX0]
    _ ≤ γ * (L * X ^ eΔ) := by
        apply mul_le_mul hγw _ (by positivity) hγ0.le
        exact mul_le_mul_of_nonneg_right hL hΔ0.le
    _ = γ * L * X ^ eΔ := by ring

open scoped Classical in
/-- **`prop:k2_universal`, first bullet, Quadrant B**, combined with `D11Params.k2_ET_margins`
(`L_ℓ^{new} = K/D₁^{new} ≥ X^{k - (a₁+a₂)}`, `Δ_B = X^{-36δ}`): the count is `≤ 11 γ₀ L`. -/
theorem k2_quadB_explicit (L : ℕ) (ξ β γ : ℝ) (H : ℕ) (hH : 1 ≤ H)
    {X δ m k a₁ a₂ b w : ℝ} (hX : 1 ≤ X) (hbox : D11Params.Box δ m k)
    (ha₁ : a₁ ≤ D11Params.eD1 δ m) (hb : b ≤ 0.0005 * δ) (hw : w ≤ δ)
    (hB : (a₂ < 24 * δ ∧ 24 * δ ≤ a₁ + a₂) ∨ (a₁ < 11 * δ ∧ 24 * δ ≤ a₁ + a₂ ∧ a₁ + a₂ < 50 * δ))
    (hγw : X ^ (-w) ≤ γ) (hL : X ^ (k - (a₁ + a₂)) ≤ L)
    (hlog : 1 + Real.log H ≤ X ^ (0.0001 * δ)) (hHγ : 1 ≤ γ * (H + 1))
    (hgood : ∀ h ∈ Icc 1 H, X ^ (-36 * δ) < |(h : ℝ) * ξ - round ((h : ℝ) * ξ)|) :
    ((univ.filter fun t : Fin L => nearInt γ ((t : ℝ) * ξ + β)).card : ℝ) ≤ 11 * γ * L := by
  have := (D11Params.k2_ET_margins hbox ha₁ hb hw).2.1 hB
  exact k2_explicit_generic L ξ β γ H hH hX (by linarith) hγw hL hlog hHγ hgood

open scoped Classical in
/-- **`prop:k2_universal`, first bullet, Quadrant C**, combined with `D11Params.k2_ET_margins`
(`L_ℓ ≥ X^{k - a₁ - b}`, `Δ_A = X^{-59δ}`): the count is `≤ 11 γ₀ L`. -/
theorem k2_quadC_explicit (L : ℕ) (ξ β γ : ℝ) (H : ℕ) (hH : 1 ≤ H)
    {X δ m k a₁ b w : ℝ} (hX : 1 ≤ X) (hbox : D11Params.Box δ m k)
    (ha₁ : a₁ ≤ D11Params.eD1 δ m) (hb : b ≤ 0.0005 * δ) (hw : w ≤ δ) (hC : a₁ < 11 * δ)
    (hγw : X ^ (-w) ≤ γ) (hL : X ^ (k - a₁ - b) ≤ L)
    (hlog : 1 + Real.log H ≤ X ^ (0.0001 * δ)) (hHγ : 1 ≤ γ * (H + 1))
    (hgood : ∀ h ∈ Icc 1 H, X ^ (-59 * δ) < |(h : ℝ) * ξ - round ((h : ℝ) * ξ)|) :
    ((univ.filter fun t : Fin L => nearInt γ ((t : ℝ) * ξ + β)).card : ℝ) ≤ 11 * γ * L := by
  have := (D11Params.k2_ET_margins (a₂ := 0) hbox ha₁ hb hw).2.2 hC
  exact k2_explicit_generic L ξ β γ H hH hX (by linarith) hγw hL hlog hHγ hgood

lemma rpow_pow_nat {X : ℝ} (hX : 0 < X) (a : ℝ) (n : ℕ) : (X ^ a) ^ n = X ^ (a * n) :=
  (Real.rpow_mul_natCast hX.le a n).symm

lemma first_terms_le {Δ Q : ℝ} (H : ℕ) (hQ0 : 0 < Q) (hΔ : Δ ≤ 1 / Q) (hQH : Q ≤ H + 1) :
    2 * Δ + 8 / ((H : ℝ) + 1) ≤ 10 / Q := by
  have h8 : 8 / ((H : ℝ) + 1) ≤ 8 / Q := div_le_div_of_nonneg_left (by norm_num) hQ0 hQH
  have : 10 / Q = 2 * (1 / Q) + 8 / Q := by field_simp; ring
  rw [this]; linarith

open scoped Classical in
/-- **Lemma `lem:quadB`(R2), with `gcd(d, g) = 1`, in the paper's exponents.** Let `X ≥ 1`,
`δ > 0`, `Q = X^{5δ}` with `H ≤ Q ≤ H + 1`, `Δ = Δ_B = X^{-36δ}`, `M₁' = M ≥ X^{μ}` with
`μ ≥ 18.001δ` and `M ≤ X^{2n - 10δ}`, `N ≥ X^{n}` with `n ≥ 24δ` (`D₁^{new} ≥ X^{24δ}`), and the
"large X" condition `4g² ≤ X^{3.001δ}`. Then
`#{d ∈ 𝒟_B : ‖A d²/M‖ ≤ X^{-36δ}} ≤ X^{-5δ}(10|𝒟_B| + 4τ(g)√(2 + log M)(1 + log H) N)`. -/
theorem quadB_R2_rpow (g : ℕ) (hg : 1 ≤ g) (A a : ℤ) (M N H : ℕ) (hM : 1 ≤ M) (hN : 1 ≤ N)
    (hH : 1 ≤ H) (hcop : IsCoprime A (M : ℤ)) {X δ mu n : ℝ} (hX : 1 ≤ X) (hδ : 0 < δ)
    (hHQ : (H : ℝ) ≤ X ^ (5 * δ)) (hQH : X ^ (5 * δ) ≤ H + 1) (hμ : 18.001 * δ ≤ mu)
    (hμM : X ^ mu ≤ M) (hn : 24 * δ ≤ n) (hnN : X ^ n ≤ N) (hMn : (M : ℝ) ≤ X ^ (2 * n - 10 * δ))
    (hXg : 4 * (g : ℝ) ^ 2 ≤ X ^ (3.001 * δ)) :
    ((((Ico a (a + N)).filter fun d => Int.gcd d g = 1).filter fun d =>
        nearInt (X ^ (-36 * δ)) (((A * d ^ 2 : ℤ) : ℝ) / M)).card : ℝ) ≤
      (((Ico a (a + N)).filter fun d => Int.gcd d g = 1).card : ℝ) * (10 / X ^ (5 * δ)) +
        N * (4 * g.divisors.card * Real.sqrt (2 + Real.log M) * (1 + Real.log H) / X ^ (5 * δ)) := by
  have hX0 : 0 < X := by linarith
  set Q := X ^ (5 * δ) with hQ
  have hQ1 : 1 ≤ Q := Real.one_le_rpow hX (by linarith)
  have hQ0 : 0 < Q := by linarith
  have hΔ : X ^ (-36 * δ) ≤ 1 / Q := by
    rw [hQ, one_div, ← Real.rpow_neg hX0.le]
    exact Real.rpow_le_rpow_of_exponent_le hX (by linarith)
  have hQ3 : 4 * (g : ℝ) ^ 2 * Q ^ 3 ≤ X ^ (18.001 * δ) := by
    rw [hQ, rpow_pow_nat hX0]
    calc 4 * (g : ℝ) ^ 2 * X ^ (5 * δ * ((3 : ℕ) : ℝ)) ≤ X ^ (3.001 * δ) * X ^ (5 * δ * ((3 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right hXg (by positivity)
      _ = X ^ (18.001 * δ) := by rw [← Real.rpow_add hX0]; push_cast; ring_nf
  have hQM : 4 * (g : ℝ) ^ 2 * Q ^ 3 ≤ M :=
    le_trans hQ3 (le_trans (Real.rpow_le_rpow_of_exponent_le hX hμ) hμM)
  have hQN : 4 * (g : ℝ) ^ 2 * Q ^ 3 ≤ N :=
    le_trans hQ3 (le_trans (Real.rpow_le_rpow_of_exponent_le hX (by linarith)) hnN)
  have hMN : (M : ℝ) * Q ^ 2 ≤ N ^ 2 := by
    calc (M : ℝ) * Q ^ 2 ≤ X ^ (2 * n - 10 * δ) * Q ^ 2 := mul_le_mul_of_nonneg_right hMn (by positivity)
      _ = (X ^ n) ^ 2 := by
          rw [hQ, rpow_pow_nat hX0, rpow_pow_nat hX0, ← Real.rpow_add hX0]; push_cast; ring_nf
      _ ≤ (N : ℝ) ^ 2 := by gcongr
  have key := quadB_R2_coprime g hg A a M N H hM hN hH hcop (X ^ (-36 * δ)) Q (by positivity) hQ1 hHQ hQM hQN hMN
  have hft := first_terms_le H hQ0 hΔ hQH
  refine le_trans key ?_
  gcongr

open scoped Classical in
/-- **Lemma `lem:quadC`(R2), with `gcd(d̃₂ d̃₂', g) = 1`, in the paper's exponents** (fixed `d₁`).
Let `X ≥ 1`, `Q = X^{5δ}` with `H ≤ Q ≤ H + 1`, `Δ = Δ_A = X^{-59δ}`, `M = M₁' ≥ X^{μ}` with
`μ ≥ 10δ + c` and `g² ≤ X^{c}` (the paper: `M₁' ≥ gX^{10δ}`; we need `g²` because both
variables are Möbius-inverted), `N ≥ X^t` with `t ≥ 5δ` (`D̃₂ ≥ X^{38.9995δ}`), `M ≤ X^{2t-5δ}`.
Then the bad count is `≤ X^{-5δ}(10|C₁ × C₂| + 2τ(g)²N²(4 + 2 log M)(1 + log H))`. -/
theorem quadC_R2_rpow (g : ℕ) (hg : 1 ≤ g) (a₀ a a' : ℤ) (M N H : ℕ) (hM : 1 ≤ M)
    (hN : 1 ≤ N) (hH : 1 ≤ H) (hcop : IsCoprime a₀ (M : ℤ)) {X δ mu c t : ℝ} (hX : 1 ≤ X)
    (hδ : 0 < δ) (hHQ : (H : ℝ) ≤ X ^ (5 * δ)) (hQH : X ^ (5 * δ) ≤ H + 1)
    (hμ : 10 * δ + c ≤ mu) (hXg : (g : ℝ) ^ 2 ≤ X ^ c) (hμM : X ^ mu ≤ M) (ht : 5 * δ ≤ t)
    (htN : X ^ t ≤ N) (hMt : (M : ℝ) ≤ X ^ (2 * t - 5 * δ)) :
    ((((Ico a (a + N)).filter (fun d => Int.gcd d g = 1) ×ˢ
        (Ico a' (a' + N)).filter (fun d => Int.gcd d g = 1)).filter fun p : ℤ × ℤ =>
          nearInt (X ^ (-59 * δ)) (((a₀ * p.1 * p.2 : ℤ) : ℝ) / M)).card : ℝ) ≤
      (((Ico a (a + N)).filter (fun d => Int.gcd d g = 1) ×ˢ
        (Ico a' (a' + N)).filter (fun d => Int.gcd d g = 1)).card : ℝ) * (10 / X ^ (5 * δ)) +
        2 * ((g.divisors.card : ℝ) ^ 2 * ((N : ℝ) ^ 2 * ((4 + 2 * Real.log M) / X ^ (5 * δ)))) *
          (1 + Real.log H) := by
  have hX0 : 0 < X := by linarith
  set Q := X ^ (5 * δ) with hQ
  have hQ1 : 1 ≤ Q := Real.one_le_rpow hX (by linarith)
  have hQ0 : 0 < Q := by linarith
  have hΔ : X ^ (-59 * δ) ≤ 1 / Q := by
    rw [hQ, one_div, ← Real.rpow_neg hX0.le]
    exact Real.rpow_le_rpow_of_exponent_le hX (by linarith)
  have hQM : (g : ℝ) ^ 2 * Q ^ 2 ≤ M := by
    calc (g : ℝ) ^ 2 * Q ^ 2 ≤ X ^ c * Q ^ 2 := mul_le_mul_of_nonneg_right hXg (by positivity)
      _ = X ^ (10 * δ + c) := by
          rw [hQ, rpow_pow_nat hX0, ← Real.rpow_add hX0]; push_cast; ring_nf
      _ ≤ X ^ mu := Real.rpow_le_rpow_of_exponent_le hX hμ
      _ ≤ M := hμM
  have hQN : Q ≤ N := le_trans (Real.rpow_le_rpow_of_exponent_le hX ht) htN
  have hMN : (M : ℝ) * Q ≤ N ^ 2 := by
    calc (M : ℝ) * Q ≤ X ^ (2 * t - 5 * δ) * Q := mul_le_mul_of_nonneg_right hMt hQ0.le
      _ = (X ^ t) ^ 2 := by
          rw [hQ, rpow_pow_nat hX0, ← Real.rpow_add hX0]; push_cast; ring_nf
      _ ≤ (N : ℝ) ^ 2 := by gcongr
  have key := quadC_R2_coprime g hg a₀ a a' M N H hM hN hH hcop (X ^ (-59 * δ)) Q (by positivity) hQ1 hHQ hQM
    hQN hMN
  have hft := first_terms_le H hQ0 hΔ hQH
  refine le_trans key ?_
  gcongr

/-! ## Part 6. Lemma quadA (R3): the crossing sum -/

/-- The majorant used in the crossing sum: `F(0) = Y`, `F(k) = 1/(2kθ)` for `k ≥ 1`. -/
noncomputable def Fcross (Y θ : ℝ) (k : ℕ) : ℝ := if k = 0 then Y else 1 / (2 * k * θ)

lemma vmin_le_Fcross (Y θ x : ℝ) (hθ : 0 < θ) (hY : 0 ≤ Y) :
    vmin Y x ≤ Fcross Y θ ⌊dist0 x / θ⌋₊ := by
  unfold Fcross
  split_ifs with hk
  · exact vmin_le Y x
  · have hk1 : 1 ≤ ⌊dist0 x / θ⌋₊ := Nat.one_le_iff_ne_zero.mpr hk
    have hkle : (⌊dist0 x / θ⌋₊ : ℝ) ≤ dist0 x / θ := Nat.floor_le (by
      have := dist0_nonneg x; positivity)
    have hkθ : (⌊dist0 x / θ⌋₊ : ℝ) * θ ≤ dist0 x := by rwa [le_div_iff₀ hθ] at hkle
    have hk1r : (1 : ℝ) ≤ ⌊dist0 x / θ⌋₊ := by exact_mod_cast hk1
    have hpos : 0 < (⌊dist0 x / θ⌋₊ : ℝ) * θ := by positivity
    have hd0 : dist0 x ≠ 0 := by linarith
    unfold vmin; rw [if_neg hd0]
    refine le_trans (min_le_right _ _) ?_
    rw [div_le_div_iff₀ (by linarith) (by positivity)]
    nlinarith

/-- **Crossing sum** (the step "counting `≤ 3(D₁')²α + 1` integer crossings" of Lemma quadA (R3)):
if `n` reals `f(0), …, f(n-1)` lie in `[A₀, A₁]` and are pairwise at distance `≥ θ`
(`0 < θ ≤ 1/2`), then
`Σ_i min(Y, 1/(2‖f(i)‖)) ≤ (A₁ - A₀ + 3)(2Y + θ⁻¹(1 + log(1/(2θ))))`.
Proof: `i ↦ (round f(i), sign, ⌊‖f(i)‖/θ⌋)` is injective. -/
theorem sum_vmin_separated (n : ℕ) (f : ℕ → ℝ) (Y θ A₀ A₁ : ℝ) (hY : 0 ≤ Y) (hθ : 0 < θ)
    (hθ2 : θ ≤ 1 / 2) (hsep : ∀ i < n, ∀ j < n, i ≠ j → θ ≤ |f i - f j|)
    (hrange : ∀ i < n, A₀ ≤ f i ∧ f i ≤ A₁) (hA : A₀ ≤ A₁) :
    ∑ i ∈ range n, vmin Y (f i) ≤
      (A₁ - A₀ + 3) * (2 * Y + (1 / θ) * (1 + Real.log (1 / (2 * θ)))) := by
  classical
  set K : ℕ := ⌊1 / (2 * θ)⌋₊
  have hK1 : 1 ≤ K := by
    apply Nat.le_floor; push_cast
    rw [le_div_iff₀ (by positivity)]; linarith
  set m₀ : ℤ := ⌊A₀⌋ with hm₀
  set m₁ : ℤ := ⌈A₁⌉ with hm₁
  let φ : ℕ → ℤ × Bool × ℕ := fun i =>
    (round (f i), decide (0 ≤ f i - round (f i)), ⌊dist0 (f i) / θ⌋₊)
  -- the image lies in a box
  have hbox : (range n).image φ ⊆ Icc m₀ m₁ ×ˢ (univ ×ˢ range (K + 1)) := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    have hi' := mem_range.mp hi
    obtain ⟨h1, h2⟩ := hrange i hi'
    simp only [φ, mem_product, mem_Icc, mem_univ, true_and, mem_range]
    have hr := abs_sub_round (f i)
    rw [abs_le] at hr
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · have : (m₀ : ℝ) ≤ A₀ := Int.floor_le _
      have : (m₀ : ℝ) - 1 < round (f i) := by linarith
      have : m₀ - 1 < round (f i) := by exact_mod_cast this
      omega
    · have : A₁ ≤ (m₁ : ℝ) := Int.le_ceil _
      have : (round (f i) : ℝ) < m₁ + 1 := by linarith
      have : round (f i) < m₁ + 1 := by exact_mod_cast this
      omega
    · apply Nat.lt_succ_of_le
      apply Nat.floor_le_floor
      have : dist0 (f i) ≤ 1 / 2 := abs_sub_round _
      rw [div_le_div_iff₀ hθ (by positivity)]; nlinarith
  -- injectivity
  have hinj : ∀ i ∈ range n, ∀ j ∈ range n, φ i = φ j → i = j := by
    intro i hi j hj hij
    by_contra hne
    have hs := hsep i (mem_range.mp hi) j (mem_range.mp hj) hne
    simp only [φ, Prod.mk.injEq] at hij
    obtain ⟨hm, hsg, hk⟩ := hij
    set xi := f i - round (f i)
    set xj := f j - round (f j)
    have hdiff : f i - f j = xi - xj := by simp only [xi, xj]; rw [hm]; ring
    have hdi : dist0 (f i) = |xi| := rfl
    have hdj : dist0 (f j) = |xj| := rfl
    -- same floor bucket ⇒ |(|xi| - |xj|)| < θ
    have hb : |(|xi| - |xj|)| < θ := by
      have hdi0 : 0 ≤ dist0 (f i) / θ := by have := dist0_nonneg (f i); positivity
      have hdj0 : 0 ≤ dist0 (f j) / θ := by have := dist0_nonneg (f j); positivity
      have a1 := Nat.floor_le hdi0
      have a2 := Nat.lt_floor_add_one (dist0 (f i) / θ)
      have b1 := Nat.floor_le hdj0
      have b2 := Nat.lt_floor_add_one (dist0 (f j) / θ)
      rw [hk] at a1 a2
      set k : ℕ := ⌊dist0 (f j) / θ⌋₊
      rw [le_div_iff₀ hθ, hdi] at a1
      rw [div_lt_iff₀ hθ, hdi] at a2
      rw [le_div_iff₀ hθ, hdj] at b1
      rw [div_lt_iff₀ hθ, hdj] at b2
      rw [abs_lt]; constructor <;> nlinarith
    have hsame : |xi - xj| < θ := by
      by_cases h0 : 0 ≤ xi
      · have h0' : 0 ≤ xj := by
          have := hsg; simp only [decide_eq_decide] at this; exact this.mp h0
        rw [abs_of_nonneg h0, abs_of_nonneg h0'] at hb; exact hb
      · have h0' : ¬ 0 ≤ xj := by
          have := hsg; simp only [decide_eq_decide] at this; exact fun h => h0 (this.mpr h)
        push Not at h0 h0'
        rw [abs_of_neg h0, abs_of_neg h0'] at hb
        rw [abs_lt] at hb ⊢; constructor <;> linarith
    rw [hdiff] at hs; linarith
  -- main estimate
  set F : ℤ × Bool × ℕ → ℝ := fun x => Fcross Y θ x.2.2
  have hF0 : ∀ x, 0 ≤ F x := by
    intro x; simp only [F, Fcross]; split_ifs
    · exact hY
    · positivity
  calc ∑ i ∈ range n, vmin Y (f i) ≤ ∑ i ∈ range n, F (φ i) :=
        sum_le_sum fun i _ => vmin_le_Fcross Y θ (f i) hθ hY
    _ = ∑ x ∈ (range n).image φ, F x := (sum_image hinj).symm
    _ ≤ ∑ x ∈ Icc m₀ m₁ ×ˢ (univ ×ˢ range (K + 1)), F x :=
        sum_le_sum_of_subset_of_nonneg hbox (fun x _ _ => hF0 x)
    _ = (Icc m₀ m₁).card * (2 * ∑ k ∈ range (K + 1), Fcross Y θ k) := by
        rw [sum_product]
        have hc : ∀ x : ℤ, ∑ y ∈ (univ : Finset Bool) ×ˢ range (K + 1), F (x, y) =
            2 * ∑ k ∈ range (K + 1), Fcross Y θ k := by
          intro x; rw [sum_product]; simp only [F]
          rw [sum_const, card_univ, Fintype.card_bool, nsmul_eq_mul]; push_cast; ring
        rw [sum_congr rfl (fun x _ => hc x), sum_const, nsmul_eq_mul]
    _ ≤ (A₁ - A₀ + 3) * (2 * Y + (1 / θ) * (1 + Real.log (1 / (2 * θ)))) := by
        have hcard : ((Icc m₀ m₁).card : ℝ) ≤ A₁ - A₀ + 3 := by
          rw [Int.card_Icc]
          have e1 : (A₀ : ℝ) - 1 < m₀ := Int.sub_one_lt_floor _
          have e2 : (m₁ : ℝ) < A₁ + 1 := Int.ceil_lt_add_one _
          have hle : m₀ ≤ m₁ + 1 := by
            have : (m₀ : ℝ) ≤ m₁ := le_trans (Int.floor_le _) (le_trans hA (Int.le_ceil _))
            have : m₀ ≤ m₁ := by exact_mod_cast this
            omega
          have : ((m₁ + 1 - m₀).toNat : ℝ) = (m₁ : ℝ) + 1 - m₀ := by
            rw [show ((m₁ + 1 - m₀).toNat : ℝ) = (((m₁ + 1 - m₀).toNat : ℤ) : ℝ) by rfl,
              Int.toNat_of_nonneg (by omega)]; push_cast; ring
          rw [this]; linarith
        have hsum : ∑ k ∈ range (K + 1), Fcross Y θ k ≤
            Y + (1 / (2 * θ)) * (1 + Real.log (1 / (2 * θ))) := by
          rw [sum_range_succ', show Fcross Y θ 0 = Y by simp [Fcross]]
          have : ∑ k ∈ range K, Fcross Y θ (k + 1) = (1 / (2 * θ)) * ∑ k ∈ Icc 1 K, (1 : ℝ) / k := by
            rw [mul_sum]
            refine sum_nbij' (fun k => k + 1) (fun k => k - 1) ?_ ?_ ?_ ?_ ?_
            · intro k hk; rw [mem_range] at hk; rw [mem_Icc]; omega
            · intro k hk; rw [mem_Icc] at hk; rw [mem_range]; omega
            · intro k _; simp
            · intro k hk; rw [mem_Icc] at hk; show k - 1 + 1 = k; omega
            · intro k _
              simp only [Fcross, Nat.add_one_ne_zero, if_false]
              push_cast; field_simp
          rw [this]
          have h1 := sum_inv_le_one_add_log K hK1
          have h2 : Real.log K ≤ Real.log (1 / (2 * θ)) :=
            Real.log_le_log (by exact_mod_cast hK1) (Nat.floor_le (by positivity))
          have : (1 / (2 * θ)) * ∑ k ∈ Icc 1 K, (1 : ℝ) / k ≤ (1 / (2 * θ)) * (1 + Real.log (1 / (2 * θ))) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          linarith
        have hS0 : 0 ≤ 2 * ∑ k ∈ range (K + 1), Fcross Y θ k := by
          have := sum_nonneg (fun k (_ : k ∈ range (K + 1)) => hF0 ((0 : ℤ), true, k))
          simp only [F] at this; linarith
        calc ((Icc m₀ m₁).card : ℝ) * (2 * ∑ k ∈ range (K + 1), Fcross Y θ k)
            ≤ (A₁ - A₀ + 3) * (2 * ∑ k ∈ range (K + 1), Fcross Y θ k) :=
              mul_le_mul_of_nonneg_right hcard hS0
          _ ≤ (A₁ - A₀ + 3) * (2 * (Y + (1 / (2 * θ)) * (1 + Real.log (1 / (2 * θ))))) := by
              apply mul_le_mul_of_nonneg_left _ (by linarith); linarith
          _ = _ := by field_simp

/-- **Lemma `lem:quadA`(R3), the Weyl sum for fixed `d̃₂ = y` and `h''`** (full interval in
`d̃₂'`): with `α = c y/M > 0` (`c = h''A`), `d₁ = n₁ + i` (`i < n`, `n₁ ≥ 1`) and
`θ = 2αn₁ ≤ 1/2` (the paper: step `θ₁ ≍ D₁'α ≤ X^{-5δ} < 1/4`),
`|Σ_{i<n} Σ_{j<N₂} e(c(n₁+i)² y (n₂+j)/M)| ≤ (α((n₁+n)² - n₁²) + 3)(2N₂ + θ⁻¹(1 + log(1/(2θ))))`.
Divided by `nN₂ ≍ D₁'D̃₂` this is
`≪ αD₁' + 1/D₁' + 1/D̃₂ + (1/(αD₁'²D̃₂)) log`, i.e. the paper's
`(log X)(1/D₁' + 1/D̃₂ + D₁'D̃₂H_ℰA/M₁' + M₁'/(D₁'²D̃₂²))` with `α ≍ H_ℰ A D̃₂/M₁'`.
Proof: geometric series in `j`, then `sum_vmin_separated` (`(n₁+i)²α` are `θ`-separated). -/
theorem quadA_R3_inner (c y n₂ : ℤ) (M n₁ n N₂ : ℕ) (hM : 1 ≤ M) (hn₁ : 1 ≤ n₁)
    (hα : 0 < ((c * y : ℤ) : ℝ) / M) (hθ : 2 * (((c * y : ℤ) : ℝ) / M) * n₁ ≤ 1 / 2) :
    ‖∑ i ∈ range n, ∑ j ∈ range N₂, e (((c * ((n₁ : ℤ) + i) ^ 2 * y * (n₂ + j) : ℤ) : ℝ) / M)‖ ≤
      ((((c * y : ℤ) : ℝ) / M) * (((n₁ : ℝ) + n) ^ 2 - (n₁ : ℝ) ^ 2) + 3) *
        (2 * N₂ + (1 / (2 * (((c * y : ℤ) : ℝ) / M) * n₁)) *
          (1 + Real.log (1 / (2 * (2 * (((c * y : ℤ) : ℝ) / M) * n₁))))) := by
  set α := ((c * y : ℤ) : ℝ) / M with hαdef
  have hn₁r : (1 : ℝ) ≤ n₁ := by exact_mod_cast hn₁
  have hθ0 : 0 < 2 * α * n₁ := by positivity
  calc ‖∑ i ∈ range n, ∑ j ∈ range N₂, e (((c * ((n₁ : ℤ) + i) ^ 2 * y * (n₂ + j) : ℤ) : ℝ) / M)‖
      ≤ ∑ i ∈ range n, ‖∑ j ∈ range N₂,
          e (((c * ((n₁ : ℤ) + i) ^ 2 * y * (n₂ + j) : ℤ) : ℝ) / M)‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ range n, vmin N₂ (α * ((n₁ : ℝ) + i) ^ 2) := by
        refine sum_le_sum fun i _ => ?_
        have : ∀ j : ℕ, e (((c * ((n₁ : ℤ) + i) ^ 2 * y * (n₂ + j) : ℤ) : ℝ) / M) =
            e (((n₂ : ℝ) + j) * (α * ((n₁ : ℝ) + i) ^ 2)) := by
          intro j; congr 1; simp only [hαdef]; push_cast; field_simp
        simp_rw [this]
        exact norm_geom_vmin n₂ N₂ _
    _ ≤ _ := by
        rw [show α * (((n₁ : ℝ) + n) ^ 2 - (n₁ : ℝ) ^ 2) = α * ((n₁ : ℝ) + n) ^ 2 - α * (n₁ : ℝ) ^ 2
          by ring]
        apply sum_vmin_separated n (fun i => α * ((n₁ : ℝ) + i) ^ 2) N₂ (2 * α * n₁)
          (α * (n₁ : ℝ) ^ 2) (α * ((n₁ : ℝ) + n) ^ 2) (by positivity) hθ0 hθ
        · intro i hi j hj hij
          rcases lt_or_gt_of_ne hij with h | h
          · have hji : (1 : ℝ) ≤ (j : ℝ) - i := by
              have : i + 1 ≤ j := h
              have : ((i + 1 : ℕ) : ℝ) ≤ j := by exact_mod_cast this
              push_cast at this; linarith
            have e1 : α * ((n₁ : ℝ) + i) ^ 2 - α * ((n₁ : ℝ) + j) ^ 2 =
                -(α * (((j : ℝ) - i) * (2 * n₁ + i + j))) := by ring
            rw [e1, abs_neg, abs_of_nonneg (by positivity)]
            have : (2 * (n₁ : ℝ)) ≤ ((j : ℝ) - i) * (2 * n₁ + i + j) := by
              have h0 : (0 : ℝ) ≤ i := by positivity
              have h0' : (0 : ℝ) ≤ j := by positivity
              nlinarith
            nlinarith
          · have hij' : (1 : ℝ) ≤ (i : ℝ) - j := by
              have : j + 1 ≤ i := h
              have : ((j + 1 : ℕ) : ℝ) ≤ i := by exact_mod_cast this
              push_cast at this; linarith
            have e1 : α * ((n₁ : ℝ) + i) ^ 2 - α * ((n₁ : ℝ) + j) ^ 2 =
                α * (((i : ℝ) - j) * (2 * n₁ + i + j)) := by ring
            rw [e1, abs_of_nonneg (by positivity)]
            have : (2 * (n₁ : ℝ)) ≤ ((i : ℝ) - j) * (2 * n₁ + i + j) := by
              have h0 : (0 : ℝ) ≤ i := by positivity
              have h0' : (0 : ℝ) ≤ j := by positivity
              nlinarith
            nlinarith
        · intro i hi
          have hi' : (i : ℝ) ≤ n := by exact_mod_cast hi.le
          have h0 : (0 : ℝ) ≤ i := by positivity
          constructor
          · apply mul_le_mul_of_nonneg_left _ hα.le; nlinarith
          · apply mul_le_mul_of_nonneg_left _ hα.le; nlinarith
        · apply mul_le_mul_of_nonneg_left _ hα.le
          have : (0 : ℝ) ≤ n := by positivity
          nlinarith

end D11Quadrants2
end DigitSums

#print axioms DigitSums.D11Quadrants2.sum_coprime_moebius
#print axioms DigitSums.D11Quadrants2.sum_multiples_AP
#print axioms DigitSums.D11Quadrants2.norm_sum_coprime_le
#print axioms DigitSums.D11Quadrants2.norm_double_coprime_le
#print axioms DigitSums.D11Quadrants2.et_finset_B
#print axioms DigitSums.D11Quadrants2.weyl_alg
#print axioms DigitSums.D11Quadrants2.quadB_piece
#print axioms DigitSums.D11Quadrants2.quadB_R2_coprime
#print axioms DigitSums.D11Quadrants2.quadC_weyl_bound2
#print axioms DigitSums.D11Quadrants2.quadC_alg
#print axioms DigitSums.D11Quadrants2.quadC_R2_coprime
#print axioms DigitSums.D11Quadrants2.E_all_union
#print axioms DigitSums.D11Quadrants2.E_all_union_rpow
#print axioms DigitSums.D11Quadrants2.k2_explicit_generic
#print axioms DigitSums.D11Quadrants2.k2_quadB_explicit
#print axioms DigitSums.D11Quadrants2.k2_quadC_explicit
#print axioms DigitSums.D11Quadrants2.quadB_R2_rpow
#print axioms DigitSums.D11Quadrants2.quadC_R2_rpow
#print axioms DigitSums.D11Quadrants2.sum_vmin_separated
#print axioms DigitSums.D11Quadrants2.quadA_R3_inner
