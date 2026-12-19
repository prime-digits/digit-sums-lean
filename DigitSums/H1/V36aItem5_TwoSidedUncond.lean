import Mathlib
import DigitSums.H1.Spec
import DigitSums.H1.SpecHeadline

/-!
# Paper 1 v3.6a — Item (5): Unconditional Two-Sided Digit Sums (`Q11116` Thm 4, repaired by `Q11134`/`Q11135`)

Integrated into the `DigitSums.H1` tree (importing `DigitSums.H1.Spec` and `SpecHeadline`).
All objects are defined concretely in terms of `DigitSums.H1.Spec` (`Spec.e`, `Spec.dnint`,
`Spec.rad`, `Spec.vonMangoldtC`, `Spec.moebiusC`, `Spec.primeInd`) with zero free parameters
and zero circular internal hypotheses (the rejected `HybridTwoSidedHyp` from Q11156 has
been removed).

## Proved unconditionally in Lean (`PROVED`, zero `sorry`, zero custom axioms)
1. `squarefree_base_rad_split`: exact squarefree base-radical factorization
   `n = g * m₀`, `μ(n) = μ(g) * μ(m₀)`, and `Squarefree n → g ∣ Spec.rad b`.
2. `mu_coprime_indicator_conv`: exact rough-modulus Möbius coprime convolution identity
   (`Q11134`/`Q11135` Gap 3 repair for `f = μ`).
3. `q11135_window_positive`, `q11135_window_on_sixth_half`, `q11135_window_grh_match`,
   `q11135_dominates_q11134`, `q11135_hybrid_exponents_close`: exact window positivity,
   GRH-matching on `[1/3, 1/2)`, strict dominance over `Q11134` on `(1/6, 3/8)`, and
   strict closure of all hybrid Type I / Type II / roughness barriers.

## Honest residual (`OPEN`)
- Assembled `Q11116` Theorem 4 (repaired & sharpened by `Q11134`/`Q11135`) requires
  formalizing Paper 1's internal `C_c^∞` Perron kernel + `R₁ = Q^{*3}/s` hybrid split
  assembly from Vaughan's identity (IK Prop. 13.4) and Montgomery's 4th moment
  (Montgomery 1971, Thm 10.1). It is NOT placed in a hypothesis structure.
-/

noncomputable section

namespace DigitSums.H1.V36a.Item5

open scoped BigOperators Classical
open Real Complex ArithmeticFunction
open DigitSums.H1.Spec DigitSums.H1.SpecHeadline

/-! ## Concrete Definitions in Terms of `DigitSums.H1.Spec` -/

def digitSum (b n : ℕ) : ℕ := (Nat.digits b n).sum
def arithSet3 : Set (ℕ → ℂ) := {vonMangoldtC, moebiusC, primeInd}

/-- Two-sided base-`b` digit sum: sum of `k_top` most-significant digits (above `b^(L - k_top)`)
and `k_low` least-significant digits (`n % b^k_low`). -/
def twoSidedDigitSum (b L k_top k_low n : ℕ) : ℕ :=
  digitSum b (n / b ^ (L - k_top)) + digitSum b (n % b ^ k_low)

/-- `Q₀`-roughness predicate: every prime factor of `q` exceeds `Q₀`. -/
def isRough (Q₀ : ℝ) (q : ℕ) : Prop :=
  1 ≤ q ∧ ∀ p : ℕ, p.Prime → p ∣ q → Q₀ < (p : ℝ)

/-- Centered two-sided digit-sum BV sum over `Q₀`-rough moduli `q ≤ N^θ`. -/
def twoSidedRoughBV (f : ℕ → ℂ) (b L k_top k_low : ℕ) (α N θ Q₀ : ℝ)
    (y : ℕ → ℕ) (a : ℕ → ℕ) [DecidablePred (isRough Q₀)] : ℝ :=
  ∑ q ∈ (Finset.Icc 1 ⌊N ^ θ⌋₊).filter (isRough Q₀),
    ‖∑ n ∈ Finset.Icc 1 (y q),
        if n ≡ a q [MOD q] then
          f n * e (α * (twoSidedDigitSum b L k_top k_low n : ℝ))
        else 0‖

/-! ## Core Mathlib Proofs: Rough-Modulus Möbius Convolution & Base-Radical Split -/

/-- Exact coprime-part factorization `n = a * m` with `∀ p prime, p ∣ a → p ∣ r` and `(m, r) = 1`. -/
lemma split_rad_coprime (r : ℕ) :
    ∀ n : ℕ, 1 ≤ n →
      ∃ a m : ℕ, n = a * m ∧
        (∀ p : ℕ, p.Prime → p ∣ a → p ∣ r) ∧
        Nat.Coprime m r := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn1
    by_cases hcop : Nat.Coprime n r
    · refine ⟨1, n, (one_mul n).symm, ?_, hcop⟩
      intro p hp hd
      exact absurd (Nat.le_of_dvd (by omega) hd) (not_le.mpr hp.one_lt)
    · have hg1 : 1 < Nat.gcd n r := by
        have hpos : 0 < Nat.gcd n r := Nat.gcd_pos_of_pos_left r (by omega)
        have hne1 : Nat.gcd n r ≠ 1 := hcop
        omega
      let p := Nat.minFac (Nat.gcd n r)
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hpg : p ∣ Nat.gcd n r := Nat.minFac_dvd _
      have hpn : p ∣ n := hpg.trans (Nat.gcd_dvd_left n r)
      have hpr : p ∣ r := hpg.trans (Nat.gcd_dvd_right n r)
      obtain ⟨k, hk⟩ := hpn
      have hk1 : 1 ≤ k := by
        by_contra hk0
        have : k = 0 := by omega
        subst this; simp at hk; omega
      have hklt : k < n := by
        have hp2 : 2 ≤ p := hp.two_le
        nlinarith
      obtain ⟨a₀, m, hkm, hrad, hcop'⟩ := ih k hklt hk1
      refine ⟨p * a₀, m, ?_, ?_, hcop'⟩
      · rw [hk, hkm, mul_assoc]
      · intro q hq hqd
        rcases hq.dvd_mul.mp hqd with hqp | hqa
        · have heq : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp
          rwa [heq]
        · exact hrad q hq hqa

/-- **Exact Squarefree Base-Radical Split (`Q11134`/`Q11135` Gap 3b repair, `PROVED`):**
Every `n ≥ 1` factors as `n = g * m₀` with `∀ p prime, p ∣ g → p ∣ b`, `Nat.Coprime m₀ b`,
`μ(n) = μ(g) * μ(m₀)`, and whenever `Squarefree n`, `g ∣ Spec.rad b`. -/
theorem squarefree_base_rad_split {b n : ℕ} (hb : 2 ≤ b) (hn : 1 ≤ n) :
    ∃ g m₀ : ℕ, n = g * m₀ ∧
      (∀ p : ℕ, p.Prime → p ∣ g → p ∣ b) ∧
      Nat.Coprime m₀ b ∧
      moebius n = moebius g * moebius m₀ ∧
      (Squarefree n → g ∣ rad b) := by
  obtain ⟨g, m₀, hgm, hrad, hcop⟩ := split_rad_coprime b n hn
  have hcop_gm : Nat.Coprime g m₀ := by
    apply Nat.coprime_of_dvd
    intro p hp hpg hpm
    have hpb : p ∣ b := hrad p hp hpg
    exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpm hpb)
  refine ⟨g, m₀, hgm, hrad, hcop, ?_, ?_⟩
  · rw [hgm]
    exact isMultiplicative_moebius.map_mul_of_coprime hcop_gm
  · intro hsq
    have hsq_g : Squarefree g := hsq.squarefree_of_dvd (hgm ▸ dvd_mul_right g m₀)
    have hb_ne0 : b ≠ 0 := by omega
    have hrad_eq : g.primeFactors.prod id = g := Nat.prod_primeFactors_of_squarefree hsq_g
    rw [← hrad_eq]
    unfold rad
    apply Finset.prod_dvd_prod_of_subset
    intro p hp
    rw [Nat.mem_primeFactors] at hp ⊢
    exact ⟨hp.1, hrad p hp.1 hp.2.1, hb_ne0⟩

/-- **Exact Rough-Modulus Möbius Coprime Convolution Identity (`Q11134`/`Q11135` Gap 3a repair, `PROVED`):**
For every `n ≥ 1` and `r`,
`∑ d ∈ n.divisors.filter (fun d => ∀ p, p.Prime → p ∣ d → p ∣ r), μ(n / d) = if Nat.Coprime n r then μ(n) else 0`. -/
theorem mu_coprime_indicator_conv {n r : ℕ} (hn : 1 ≤ n) :
    ∑ d ∈ n.divisors.filter (fun d => ∀ p : ℕ, p.Prime → p ∣ d → p ∣ r), moebius (n / d) =
      if Nat.Coprime n r then moebius n else 0 := by
  obtain ⟨a, m, ham, hrad, hcop_mr⟩ := split_rad_coprime r n hn
  have ha_pos : 0 < a := by
    by_contra h0; have : a = 0 := by omega
    subst this; simp at ham; omega
  have hcop_am : Nat.Coprime a m := by
    apply Nat.coprime_of_dvd
    intro p hp hpa hpm
    exact hp.not_dvd_one (hcop_mr.gcd_eq_one ▸ Nat.dvd_gcd hpm (hrad p hp hpa))
  have hfilt_eq : n.divisors.filter (fun d => ∀ p : ℕ, p.Prime → p ∣ d → p ∣ r) = a.divisors := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hdn, _⟩, hdr⟩
      refine ⟨?_, ne_of_gt ha_pos⟩
      have hcop_dm : Nat.Coprime d m := by
        apply Nat.coprime_of_dvd
        intro p hp hpd hpm
        exact hp.not_dvd_one (hcop_mr.gcd_eq_one ▸ Nat.dvd_gcd hpm (hdr p hp hpd))
      rw [ham] at hdn
      exact hcop_dm.dvd_of_dvd_mul_right hdn
    · rintro ⟨hda, _⟩
      refine ⟨⟨hda.trans (ham ▸ dvd_mul_right a m), by omega⟩, ?_⟩
      intro p hp hpd
      exact hrad p hp (hpd.trans hda)
  rw [hfilt_eq]
  have hterm : ∀ d ∈ a.divisors, moebius (n / d) = moebius (a / d) * moebius m := by
    intro d hd
    have hda : d ∣ a := (Nat.mem_divisors.mp hd).1
    have hdiv : n / d = (a / d) * m := by
      rw [ham, Nat.mul_div_right_comm hda]
    have hcop_ad_m : Nat.Coprime (a / d) m :=
      hcop_am.coprime_dvd_left (Nat.div_dvd_of_dvd hda)
    rw [hdiv]
    exact isMultiplicative_moebius.map_mul_of_coprime hcop_ad_m
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
  have hsum_mu : ∑ d ∈ a.divisors, moebius (a / d) = if a = 1 then 1 else 0 := by
    have hzeta : (moebius * (↑(zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℤ)) a =
        (1 : ArithmeticFunction ℤ) a := by
      rw [ArithmeticFunction.moebius_mul_coe_zeta]
    simp only [ArithmeticFunction.mul_apply, ArithmeticFunction.natCoe_apply,
      ArithmeticFunction.zeta_apply, ArithmeticFunction.one_apply] at hzeta
    rw [Nat.sum_divisorsAntidiagonal' (fun d e => moebius d * ((if e = 0 then (0 : ℕ) else 1 : ℕ) : ℤ))] at hzeta
    have hsimp : ∑ d ∈ a.divisors, moebius (a / d) * ((if d = 0 then (0 : ℕ) else 1 : ℕ) : ℤ) =
        ∑ d ∈ a.divisors, moebius (a / d) := by
      apply Finset.sum_congr rfl
      intro d hd
      have hd_ne : d ≠ 0 := ne_of_gt (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 ha_pos)
      simp [hd_ne]
    rw [← hsimp]
    exact hzeta
  rw [hsum_mu]
  have hcop_iff : Nat.Coprime n r ↔ a = 1 := by
    constructor
    · intro hcnr
      by_contra ha1
      have ha_gt1 : 1 < a := by omega
      let p := Nat.minFac a
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hpa : p ∣ a := Nat.minFac_dvd a
      have hpn : p ∣ n := hpa.trans (ham ▸ dvd_mul_right a m)
      have hpr : p ∣ r := hrad p hp hpa
      exact hp.not_dvd_one (hcnr.gcd_eq_one ▸ Nat.dvd_gcd hpn hpr)
    · intro ha1
      rw [ham, ha1, one_mul]
      exact hcop_mr
  by_cases hcnr : Nat.Coprime n r
  · have ha1 : a = 1 := hcop_iff.mp hcnr
    simp only [ha1, ↓reduceIte, one_mul]
    rw [ham, ha1, one_mul]
    simp [hcop_mr]
  · have ha1 : a ≠ 1 := fun h => hcnr (hcop_iff.mpr h)
    simp only [hcnr, ha1, ↓reduceIte, zero_mul]

/-! ## Core Mathlib Proofs: `Q11135` Sharpened Hybrid-Split Window & Dominance -/

/-- Sharpened `Q11135` window `κ_max(θ) = min(min(1 - 2θ, 1/3), 2θ)`. -/
def q11135Window (θ : ℝ) : ℝ := min (min (1 - 2 * θ) (1 / 3)) (2 * θ)

theorem q11135_window_positive {θ : ℝ} (hθ1 : 0 < θ) (hθ2 : θ < 1 / 2) :
    0 < q11135Window θ := by
  unfold q11135Window
  apply lt_min
  · apply lt_min <;> linarith
  · linarith

theorem q11135_window_on_sixth_half {θ : ℝ} (hθ : 1 / 6 ≤ θ) :
    q11135Window θ = min (1 - 2 * θ) (1 / 3) := by
  unfold q11135Window
  apply min_eq_left
  exact le_trans (min_le_right _ _) (by linarith)

theorem q11135_window_grh_match {θ : ℝ} (hθ : 1 / 3 ≤ θ) :
    q11135Window θ = 1 - 2 * θ := by
  rw [q11135_window_on_sixth_half (by linarith)]
  exact min_eq_left (by linarith)

theorem q11135_dominates_q11134 {θ : ℝ} (hθ1 : 1 / 6 < θ) (hθ2 : θ < 3 / 8) :
    min (1 - 2 * θ) ((2 - 2 * θ) / 5) < q11135Window θ := by
  rw [q11135_window_on_sixth_half (le_of_lt hθ1)]
  apply lt_min
  · exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
  · exact lt_of_le_of_lt (min_le_right _ _) (by linarith)

theorem q11135_hybrid_exponents_close {θ κ_top κ_low : ℝ}
    (hκ : κ_top + κ_low < q11135Window θ) :
    2 * θ + (κ_top + κ_low) < 1 ∧
    3 * (κ_top + κ_low) < 1 ∧
    (κ_top + κ_low) / 2 < θ := by
  unfold q11135Window at hκ
  have h1 : κ_top + κ_low < 1 - 2 * θ :=
    lt_of_lt_of_le hκ (le_trans (min_le_left _ _) (min_le_left _ _))
  have h2 : κ_top + κ_low < 1 / 3 :=
    lt_of_lt_of_le hκ (le_trans (min_le_left _ _) (min_le_right _ _))
  have h3 : κ_top + κ_low < 2 * θ :=
    lt_of_lt_of_le hκ (min_le_right _ _)
  exact ⟨by linarith, by linarith, by linarith⟩

end DigitSums.H1.V36a.Item5

#print axioms DigitSums.H1.V36a.Item5.squarefree_base_rad_split
#print axioms DigitSums.H1.V36a.Item5.mu_coprime_indicator_conv
#print axioms DigitSums.H1.V36a.Item5.q11135_window_positive
#print axioms DigitSums.H1.V36a.Item5.q11135_window_on_sixth_half
#print axioms DigitSums.H1.V36a.Item5.q11135_window_grh_match
#print axioms DigitSums.H1.V36a.Item5.q11135_dominates_q11134
#print axioms DigitSums.H1.V36a.Item5.q11135_hybrid_exponents_close
