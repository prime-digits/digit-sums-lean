import Mathlib
import DigitSums.H1.RedMB11
import DigitSums.H1.RedMZeroMode
import DigitSums.H1.RedMComplete
import DigitSums.H1.RedMSmallCond
import DigitSums.H1.RedMDivSum

/-!
# B-16: the zero-mode assembly of `prop:both` (Paper1-v3.0.tex, ll. 2220-2255)

Rigor: everything below is proved in Lean from the hypothesis `WeilKloosterman` (taken as an
explicit hypothesis `hW`, never an axiom). No `sorry`, no new axioms.

## Contents
1. `zeroMode_corr`, `zeroMode_norm` (ll. 2236-2240, eq:sx-zero-mode): the zero mode
   `S_X(0, z, n)` is the additive correlation `Σ_s f(s) conj f(s + z b⁻¹)` of the inverse-image
   weight `f`, hence `‖S‖ = ‖q⁻¹ Σ_h ψ(−h x₀) |V_h|²‖`.
2. `zeroMode_sample` (l. 2241): averaging over unit multipliers and Cauchy on `h`:
   `Σ_b Σ_z ‖S‖² ≤ (Σ_z gcd(z, q)) · q⁻¹ Σ_h ‖V_h‖⁴`; `sum_gcd_lifts_le`: `Σ_{0<|z|≤Z} gcd ≤ 2Zτ(q)`.
3. `Vh_weil` (ll. 2243-2246, conductors `d > A` and `N^κ ≤ d ≤ A`): completion + Weil,
   `‖V_h‖ ≤ τ(M) τ(d) (len/√d + 2√d (1 + log d))`, `d = q/(h, q)`, after inclusion-exclusion over
   `l | M` for the coprimality condition. `Vh_nohit` (ll. 2247-2250, `d < N^κ`): inclusion-exclusion
   over `l | M` and geometric sums, `‖V_h‖ ≤ τ(M)(d²/(2E) + len/(T+1) + 1)` when no
   `l ≤ T` has `‖γ l d‖ < E`.
4. `fourth_by_cond`, `fourth_medium`, `fourth_large`, `fourth_all`, `fourth_small`: the fourth
   moment `Σ_h ‖V_h‖⁴` split by conductor.
5. `bad_pairs_card` (lem:rec via `small_conductor_hits`): the pairs `(p, n)` with a hit
   `‖α k p n‖ ≤ a^10/A`, `k ≤ a⁵`, number at most `a⁵ T₀ X/a^10`.
6. `zeroMode_00` (lift `(0,0)`): `‖S(0,0)‖ ≤ μ|X|`; `zeroMode_lifts_all`, `zeroMode_lifts_split`,
   `zeroMode_avg`, `b16_zeroMode_X`, `b16_zeroMode_Y`: the averaged second moment over the
   lifts `≠ 0` (ll. 2241-2254).
7. `zeroMode_gcd_reduce` (l. 2241, the `b_*` reduction at `j = 0`), `four_loci` (l. 2222, zero
   lifts separated before Cauchy), `zero_lift_arith` (ll. 2224-2228, `(gH)^{-2} ≤ (Q²/N)²`,
   `1/(gH) ≤ Q²/N`).

## Explicit losses (every `N^{o(1)}` of the paper)
`τ(M)`, `τ(q)` (divisor counts, hypotheses `τM`, `τq`), `ℓ ≥ log q` (via the factor `3 + 2ℓ`),
the inverse-image multiplicity `μ`, the multiplicity `T₀` of `p|n|`, the hit threshold
`E = a^10/A`, `T`, `D₀`, the `a⁵` from the hit count, and the factor `2Z₀τ(q)` from the gcd sum
over lifts.

## Differences from the paper (all deliberate, each a strengthening or an explicit choice)
* The smooth cutoff `ψ(x/A)` is replaced by its indicator majorant: `ψ = 1` on the vertex box
  (B-8/B-11 use `ψ` only as a weight `0 ≤ ψ ≤ 1`). A genuinely smooth `ψ` would need partial
  summation, not done here.
* The vertex set is the coprime box `{x ∈ [M₁, M₂] : (x, M) = 1}` with `q | M`; this covers the
  `X` side (`M = q₁`) and the `Y` side after the `b_*` reduction (modulus `q₂/b_*`, `M = q₂`:
  the paper's "additional unit conditions outside `q`").
* Small conductors: the `d`-periodic Kloosterman weight is Fourier expanded, which costs `d²/(2E)`
  in place of `d/(2E)`; harmless for `d < N^κ`.
* At `z = 0` (and `n = 0`) the bound `√d + A/√d` of the Weil step suffices; no Ramanujan sum.
* The sampling is over unit multipliers with uniform weight; the marginal domination (B-6) and
  the final `≺`-normalizations/parameter choice are left to B-17.
-/

open Finset
open scoped BigOperators ComplexConjugate

noncomputable section

namespace DigitSums.H1.RedM

set_option linter.unusedSectionVars false

namespace B16

open CompleteAux

/-! ### 1. The zero mode as a correlation (eq:sx-zero-mode) -/

/-- `ψ_q(k) = e(k/q)` for an integer `k`. -/
lemma psi_intCast (q : ℕ) [NeZero q] (k : ℤ) : psi q (k : ZMod q) = Spec.e ((k : ℝ) / q) := by
  simp only [psi, ZMod.stdAddChar_coe]
  unfold Spec.e
  congr 1
  push_cast
  ring

/-- The residue weight `f(r) = Σ_{x ∈ X, x̄ = r} F(x)` on `ZMod q`. -/
def zw (q : ℕ) [NeZero q] (X : Finset ℤ) (F : ℤ → ℂ) (r : ZMod q) : ℂ :=
  ∑ x ∈ X, if ((x : ZMod q))⁻¹ = r then F x else 0

/-- `V_h = Σ_{x ∈ X} F(x) e_q(h x̄)` (l. 2238). -/
def Vh (q : ℕ) [NeZero q] (X : Finset ℤ) (F : ℤ → ℂ) (h : ZMod q) : ℂ :=
  ∑ x ∈ X, F x * psi q (h * ((x : ZMod q))⁻¹)

variable {q : ℕ} [NeZero q]

lemma fhat_zw (X : Finset ℤ) (F : ℤ → ℂ) (h : ZMod q) : fhat (zw q X F) h = Vh q X F h := by
  classical
  unfold fhat zw Vh
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun x _ => ?_
  simp [ite_mul]

/-- The zero mode `S(0, z, ·)` with a unit multiplier `b` and pair weight `F(x) \overline{F(x')}`
is the correlation `Σ_s f(s) \overline{f(s + x₀)}`, `x₀ = z b̄` (l. 2236). -/
theorem zeroMode_corr (X : Finset ℤ) (F : ℤ → ℂ) (b : (ZMod q)ˣ) (z : ℤ) :
    SXg q X (fun x x' => F x * conj (F x')) (b : ZMod q) z 0
      = ∑ s, zw q X F s * conj (zw q X F (s + (z : ZMod q) * ((b⁻¹ : (ZMod q)ˣ) : ZMod q))) := by
  classical
  set x0 : ZMod q := (z : ZMod q) * ((b⁻¹ : (ZMod q)ˣ) : ZMod q) with hx0
  unfold SXg zw
  have hR : ∀ s : ZMod q, (∑ x ∈ X, if ((x : ZMod q))⁻¹ = s then F x else 0) *
      conj (∑ x' ∈ X, if ((x' : ZMod q))⁻¹ = s + x0 then F x' else 0)
      = ∑ x ∈ X, ∑ x' ∈ X, (if ((x : ZMod q))⁻¹ = s then F x else 0) *
          conj (if ((x' : ZMod q))⁻¹ = s + x0 then F x' else 0) := by
    intro s
    rw [map_sum (starRingEnd ℂ), Finset.sum_mul_sum]
  conv_rhs => rw [Finset.sum_congr rfl (fun s _ => hR s), Finset.sum_comm]
  refine sum_congr rfl fun x _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine sum_congr rfl fun x' _ => ?_
  rw [Finset.sum_eq_single (((x : ZMod q))⁻¹)]
  · simp only [if_true]
    have hiff : (z : ZMod q) = (b : ZMod q) * (((x' : ZMod q))⁻¹ - ((x : ZMod q))⁻¹) ↔
        ((x' : ZMod q))⁻¹ = ((x : ZMod q))⁻¹ + x0 := by
      rw [← unit_eq_iff b, hx0]
      constructor
      · intro h; rw [← h]; ring
      · intro h; rw [h]; ring
    by_cases hc : ((x' : ZMod q))⁻¹ = ((x : ZMod q))⁻¹ + x0
    · rw [if_pos (hiff.mpr hc), if_pos hc]
      simp
    · rw [if_neg (fun h => hc (hiff.mp h)), if_neg hc]
      simp
  · intro s _ hs
    rw [if_neg (fun h => hs h.symm)]
    simp
  · simp

/-- **The additive expansion** (`eq:sx-zero-mode`, l. 2236–2240), norm form:
`|S(0, z, ·)| = |q⁻¹ Σ_{h mod q} e_q(-h x₀) |V_h|²|` with `x₀ = z b̄`. -/
theorem zeroMode_norm (X : Finset ℤ) (F : ℤ → ℂ) (b : (ZMod q)ˣ) (z : ℤ) :
    ‖SXg q X (fun x x' => F x * conj (F x')) (b : ZMod q) z 0‖
      = ‖(q : ℂ)⁻¹ * ∑ h, psi q (-(h * ((z : ZMod q) * ((b⁻¹ : (ZMod q)ˣ) : ZMod q)))) *
          ((‖Vh q X F h‖ ^ 2 : ℝ) : ℂ)‖ := by
  rw [zeroMode_corr]
  set x0 : ZMod q := (z : ZMod q) * ((b⁻¹ : (ZMod q)ˣ) : ZMod q)
  have hc := correlation_eq (zw q X F) x0
  simp_rw [fhat_zw] at hc
  rw [← hc]
  have : ∑ s, zw q X F s * conj (zw q X F (s + x0))
      = conj (∑ s, zw q X F (s + x0) * conj (zw q X F s)) := by
    rw [map_sum]
    refine sum_congr rfl fun s _ => ?_
    rw [map_mul, Complex.conj_conj, mul_comm]
  rw [this, Complex.norm_conj]

/-! ### 2. Sampling over the unit multipliers and the lifts -/

/-- For `G ≥ 0`: `Σ_{b unit} G(z b̄) ≤ (z, q) Σ_r G(r)` ("the distribution of `x₀` is dominated by
uniform measure on all residues times `(z, q)`", l. 2243). -/
lemma sum_units_le (G : ZMod q → ℝ) (hG : ∀ r, 0 ≤ G r) (z : ZMod q) :
    ∑ b : (ZMod q)ˣ, G (z * ((b⁻¹ : (ZMod q)ˣ) : ZMod q)) ≤ (Nat.gcd z.val q : ℝ) * ∑ r, G r := by
  classical
  have h1 : ∑ b : (ZMod q)ˣ, G (z * ((b⁻¹ : (ZMod q)ˣ) : ZMod q))
      = ∑ b : (ZMod q)ˣ, G ((b : ZMod q) * z) := by
    refine Fintype.sum_equiv (Equiv.inv _) _ _ (fun b => ?_)
    simp [mul_comm]
  have h2 : ∑ b : (ZMod q)ˣ, G ((b : ZMod q) * z) ≤ ∑ u : ZMod q, G (u * z) := by
    have hm : ∑ b : (ZMod q)ˣ, G ((b : ZMod q) * z)
        = ∑ u ∈ (univ : Finset (ZMod q)ˣ).map ⟨Units.val, Units.val_injective⟩, G (u * z) := by
      rw [Finset.sum_map]; rfl
    rw [hm]
    exact Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => hG _)
  have h3 : ∑ u : ZMod q, G (u * z)
      = ∑ r : ZMod q, ((univ.filter (fun u : ZMod q => u * z = r)).card : ℝ) * G r := by
    rw [← Finset.sum_fiberwise univ (fun u : ZMod q => u * z) (fun u => G (u * z))]
    refine sum_congr rfl fun r _ => ?_
    rw [Finset.sum_congr rfl (fun u hu => by rw [(mem_filter.1 hu).2]), sum_const, nsmul_eq_mul]
  rw [h1]
  refine h2.trans (h3 ▸ ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_right ?_ (hG r)
  exact_mod_cast card_solutions_le z r

/-- **Sampling the zero mode** (l. 2242–2244, "Exactly the same sampling and Parseval estimate").
For a vertex set `X`, a weight `F`, and any set `Z` of lifts,
`Σ_{b unit} Σ_{z ∈ Z} |S(0, z, ·)|² ≤ (Σ_{z ∈ Z} (z, q)) · q⁻¹ Σ_{h mod q} |V_h|⁴`. -/
theorem zeroMode_sample (X : Finset ℤ) (F : ℤ → ℂ) (Z : Finset ℤ) :
    ∑ b : (ZMod q)ˣ, ∑ z ∈ Z, ‖SXg q X (fun x x' => F x * conj (F x')) (b : ZMod q) z 0‖ ^ 2
      ≤ (∑ z ∈ Z, (Nat.gcd (z : ZMod q).val q : ℝ)) * ((q : ℝ)⁻¹ * ∑ h, ‖Vh q X F h‖ ^ 4) := by
  classical
  set G : ZMod q → ℝ := fun x0 => ‖(q : ℂ)⁻¹ * ∑ h, psi q (-(h * x0)) *
      ((‖Vh q X F h‖ ^ 2 : ℝ) : ℂ)‖ ^ 2 with hG
  have hGsum : ∑ r, G r = (q : ℝ)⁻¹ * ∑ h, ‖Vh q X F h‖ ^ 4 := by
    have := mean_square_partial (zw q X F) univ
    simp_rw [fhat_zw] at this
    exact this
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_le_sum fun z _ => ?_
  have e : ∀ b : (ZMod q)ˣ, ‖SXg q X (fun x x' => F x * conj (F x')) (b : ZMod q) z 0‖ ^ 2
      = G ((z : ZMod q) * ((b⁻¹ : (ZMod q)ˣ) : ZMod q)) := by
    intro b; rw [zeroMode_norm]
  simp_rw [e]
  rw [← hGsum]
  exact sum_units_le G (fun r => by positivity) _

/-- `Σ_{z ∈ Z} (z, q) ≤ 2 Z₀ τ(q)` for nonzero lifts `|z| ≤ Z₀`
("Its mean over nonzero lifts loses only divisor factors", l. 2243). -/
lemma sum_gcd_lifts_le (Z : Finset ℤ) (Z0 : ℕ) (hZ : ∀ z ∈ Z, z ≠ 0 ∧ |z| ≤ Z0) :
    ∑ z ∈ Z, (Nat.gcd (z : ZMod q).val q : ℝ) ≤ 2 * Z0 * q.divisors.card := by
  classical
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hg : ∀ z : ℤ, (Nat.gcd (z : ZMod q).val q : ℝ) = (Nat.gcd z.natAbs q : ℝ) := by
    intro z; rw [gcd_val_intCast]; rfl
  simp_rw [hg]
  have hbase : ∑ h ∈ Ioc 0 Z0, (Nat.gcd h q : ℝ) ≤ Z0 * q.divisors.card := by
    exact_mod_cast sum_gcd_le q Z0 hq
  have hpart : ∀ P : ℤ → Prop, [DecidablePred P] → (∀ z ∈ Z, P z → ∀ z' ∈ Z, P z' →
      z.natAbs = z'.natAbs → z = z') →
      ∑ z ∈ Z.filter P, (Nat.gcd z.natAbs q : ℝ) ≤ Z0 * q.divisors.card := by
    intro P _ hP
    refine le_trans ?_ hbase
    refine sum_inj_le (Z.filter P) Int.natAbs Z0 ?_ ?_ (fun h => (Nat.gcd h q : ℝ))
      (fun _ => by positivity)
    · intro z hz z' hz' he
      simp only [coe_filter, Set.mem_ofPred_eq] at hz hz'
      exact hP z hz.1 hz.2 z' hz'.1 hz'.2 he
    · intro z hz
      obtain ⟨hz0, hzb⟩ := hZ z (mem_filter.1 hz).1
      simp only [mem_Ioc]
      refine ⟨Int.natAbs_pos.mpr hz0, ?_⟩
      have : (z.natAbs : ℤ) ≤ Z0 := by rw [Int.natCast_natAbs]; exact_mod_cast hzb
      exact_mod_cast this
  rw [← Finset.sum_filter_add_sum_filter_not Z (fun z : ℤ => 0 < z)]
  have h1 := hpart (fun z : ℤ => 0 < z) (by
    intro z _ hz z' _ hz' he; omega)
  have h2 := hpart (fun z : ℤ => ¬ 0 < z) (by
    intro z _ hz z' _ hz' he; omega)
  linarith


/-! ### 3. Completion with Weil, coprimality to a multiple of the modulus -/

open ArithmeticFunction in
/-- Möbius detection of coprimality: `1_{(x, M) = 1} = Σ_{l ∣ M, l ∣ x} μ(l)`. -/
lemma coprime_moebius (x M : ℕ) (hM : M ≠ 0) :
    (if Nat.Coprime x M then (1 : ℂ) else 0)
      = ∑ l ∈ M.divisors.filter (· ∣ x), ((ArithmeticFunction.moebius l : ℤ) : ℂ) := by
  have hdiv : M.divisors.filter (· ∣ x) = (Nat.gcd x M).divisors := by
    ext l
    simp only [mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff, ne_eq]
    have : Nat.gcd x M ≠ 0 := Nat.gcd_ne_zero_right hM
    tauto
  rw [hdiv]
  have h1 : ∑ l ∈ (Nat.gcd x M).divisors, ((ArithmeticFunction.moebius l : ℤ) : ℂ)
      = (((ArithmeticFunction.moebius * (ArithmeticFunction.zeta : ArithmeticFunction ℤ))
          (Nat.gcd x M) : ℤ) : ℂ) := by
    rw [coe_mul_zeta_apply]; push_cast; rfl
  rw [h1, moebius_mul_coe_zeta, ArithmeticFunction.one_apply]
  by_cases h : Nat.gcd x M = 1
  · have hc : Nat.Coprime x M := h
    simp [hc, h]
  · have hc : ¬ Nat.Coprime x M := h
    simp [hc, h]

/-- Multiples of `l` in `[M₁, M₂]` are `l t`, `t ∈ [⌈M₁/l⌉, ⌊M₂/l⌋]`. -/
lemma filter_dvd_Icc (l M1 M2 : ℕ) (hl : 0 < l) :
    (Icc M1 M2).filter (l ∣ ·) =
      (Icc ((M1 + l - 1) / l) (M2 / l)).map ⟨(l * ·), fun a b h => by
        simpa [Nat.mul_left_cancel_iff hl] using h⟩ := by
  ext x
  simp only [mem_filter, mem_Icc, mem_map, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨⟨h1, h2⟩, t, rfl⟩
    refine ⟨t, ⟨?_, ?_⟩, rfl⟩
    · rw [Nat.div_le_iff_le_mul_add_pred hl]; omega
    · rw [Nat.le_div_iff_mul_le hl]; rw [mul_comm]; exact h2
  · rintro ⟨t, ⟨h1, h2⟩, rfl⟩
    rw [Nat.div_le_iff_le_mul_add_pred hl] at h1
    rw [Nat.le_div_iff_mul_le hl] at h2
    have hc : t * l = l * t := mul_comm _ _
    change (M1 ≤ l * t ∧ l * t ≤ M2) ∧ l ∣ l * t
    exact ⟨⟨by omega, by omega⟩, dvd_mul_right l t⟩

lemma card_Icc_div_le (l M1 M2 : ℕ) (hl : 0 < l) :
    M2 / l + 1 - (M1 + l - 1) / l ≤ M2 + 1 - M1 := by
  have h := filter_dvd_Icc l M1 M2 hl
  have h2 := congrArg Finset.card h
  rw [card_map, Nat.card_Icc] at h2
  rw [← h2, ← Nat.card_Icc M1 M2]
  exact card_filter_le _ _

/-- `klWeight d h x = e_d(h x̄)` for `x` coprime to `d`. -/
lemma klWeight_psi (d : ℕ) [NeZero d] (h : ℤ) (x : ℕ) (hx : Nat.Coprime x d) :
    klWeight d h x = psi d ((h : ZMod d) * ((x : ZMod d))⁻¹) := by
  unfold klWeight
  rw [if_pos hx]
  have e : (h : ZMod d) * ((x : ZMod d))⁻¹ = (((h * (((x : ZMod d)⁻¹).val : ℤ)) : ℤ) : ZMod d) := by
    push_cast; rw [ZMod.natCast_zmod_val]
  rw [e, psi_intCast]

/-- Multiplying the variable by a unit `l` mod `d` multiplies the numerator by `l̄`. -/
lemma klWeight_mul (d : ℕ) [NeZero d] (h : ℤ) (l t : ℕ) (hl : Nat.Coprime l d) :
    klWeight d h (l * t) = klWeight d (h * (((l : ZMod d)⁻¹).val : ℤ)) t := by
  by_cases ht : Nat.Coprime t d
  · have hlt : Nat.Coprime (l * t) d := Nat.Coprime.mul_left hl ht
    rw [klWeight_psi d h _ hlt, klWeight_psi d _ t ht]
    congr 1
    have hinv : ((((l * t : ℕ)) : ZMod d))⁻¹ = ((l : ZMod d))⁻¹ * ((t : ZMod d))⁻¹ := by
      apply ZMod.inv_eq_of_mul_eq_one
      push_cast
      calc (l : ZMod d) * t * ((l : ZMod d)⁻¹ * (t : ZMod d)⁻¹)
          = ((l : ZMod d) * (l : ZMod d)⁻¹) * ((t : ZMod d) * (t : ZMod d)⁻¹) := by ring
        _ = 1 := by rw [ZMod.coe_mul_inv_eq_one l hl, ZMod.coe_mul_inv_eq_one t ht, one_mul]
    rw [hinv]
    push_cast
    rw [ZMod.natCast_zmod_val]
    ring
  · have hlt : ¬ Nat.Coprime (l * t) d := fun h' => ht (Nat.Coprime.coprime_dvd_left
      (dvd_mul_left t l) h')
    unfold klWeight
    rw [if_neg ht, if_neg hlt]

/-- Reduction of the character to the conductor: `e_{gd}((g h') x̄) = e_d(h' x̄)`. -/
lemma psi_cond (g d : ℕ) (hg : 0 < g) [NeZero d] [NeZero (g * d)] (h' : ℕ) (x : ℤ)
    (hx : IsUnit (x : ZMod (g * d))) :
    psi (g * d) (((g * h' : ℕ) : ZMod (g * d)) * ((x : ZMod (g * d)))⁻¹)
      = psi d ((h' : ZMod d) * ((x : ZMod d))⁻¹) := by
  rw [Nat.cast_mul, mul_assoc, psi_gmul g d hg, map_mul, map_natCast, cast_inv_of_unit g d x hx]

/-- The conductor `d = q/(h, q)` of a frequency `h mod q`. -/
def cond (q : ℕ) (h : ZMod q) : ℕ := q / Nat.gcd h.val q

lemma cond_facts (h : ZMod q) :
    0 < Nat.gcd h.val q ∧ q = Nat.gcd h.val q * cond q h ∧
      h.val = Nat.gcd h.val q * (h.val / Nat.gcd h.val q) ∧
      Nat.Coprime (h.val / Nat.gcd h.val q) (cond q h) ∧ 0 < cond q h ∧ cond q h ∣ q := by
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hg : 0 < Nat.gcd h.val q := Nat.gcd_pos_of_pos_right _ hq
  have hqe : q = Nat.gcd h.val q * cond q h := (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm
  refine ⟨hg, hqe, (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm,
    Nat.coprime_div_gcd_div_gcd hg, ?_, ⟨_, by rw [mul_comm]; exact hqe⟩⟩
  rcases Nat.eq_zero_or_pos (cond q h) with h0 | h0
  · rw [h0, mul_zero] at hqe; omega
  · exact h0

/-- `e_q(h x̄) = e_d(h' x̄)` with `d` the conductor of `h`, `h' = h/(h, q)`. -/
lemma psi_eq_cond (h : ZMod q) (x : ℤ) (hx : IsUnit (x : ZMod q)) (d : ℕ) [NeZero d]
    (hd : d = cond q h) :
    psi q (h * ((x : ZMod q))⁻¹)
      = psi d (((h.val / Nat.gcd h.val q : ℕ) : ZMod d) * ((x : ZMod d))⁻¹) := by
  obtain ⟨hg, hqe, hhv, -, -, -⟩ := cond_facts h
  have hh : h = ((Nat.gcd h.val q * (h.val / Nat.gcd h.val q) : ℕ) : ZMod q) := by
    rw [← hhv, ZMod.natCast_zmod_val]
  have key : ∀ (g d' h' : ℕ) [NeZero d'], q = g * d' → 0 < g →
      psi q (((g * h' : ℕ) : ZMod q) * ((x : ZMod q))⁻¹)
        = psi d' ((h' : ZMod d') * ((x : ZMod d'))⁻¹) := by
    intro g d' h' _ hq hg0
    subst hq
    exact psi_cond g d' hg0 h' x hx
  conv_lhs => rw [hh]
  exact key _ d _ (by rw [hd]; exact hqe) hg

/-- The coprime box `{x ∈ [M₁, M₂] : (x, M) = 1}`, as integers. -/
def cbox (M M1 M2 : ℕ) : Finset ℤ :=
  ((Icc M1 M2).filter (fun x => Nat.Coprime x M)).map Nat.castEmbedding

lemma mem_cbox (M M1 M2 : ℕ) (x : ℤ) (hx : x ∈ cbox M M1 M2) :
    ∃ n : ℕ, x = n ∧ M1 ≤ n ∧ n ≤ M2 ∧ Nat.Coprime n M := by
  simp only [cbox, mem_map, mem_filter, mem_Icc, Nat.castEmbedding_apply] at hx
  obtain ⟨n, ⟨⟨h1, h2⟩, h3⟩, rfl⟩ := hx
  exact ⟨n, rfl, h1, h2, h3⟩

lemma cbox_unit (M M1 M2 : ℕ) (hqM : q ∣ M) (x : ℤ) (hx : x ∈ cbox M M1 M2) :
    IsUnit (x : ZMod q) := by
  obtain ⟨n, rfl, -, -, hn⟩ := mem_cbox M M1 M2 x hx
  rw [Int.cast_natCast, ZMod.isUnit_iff_coprime]
  exact Nat.Coprime.coprime_dvd_right hqM hn

lemma card_cbox_le (M M1 M2 : ℕ) : ((cbox M M1 M2).card : ℝ) ≤ ((M2 + 1 - M1 : ℕ) : ℝ) := by
  unfold cbox
  rw [card_map, ← Nat.card_Icc M1 M2]
  exact_mod_cast card_filter_le _ _

/-- The phase `e(γ x)` of `S_X` (`γ = α p n`), the weight of `V_h` on the coprime box. -/
def ephase (γ : ℝ) (x : ℤ) : ℂ := Spec.e (γ * x)

/-- `V_h` on the coprime box, expanded by Möbius over `l ∣ M` and reduced to the conductor. -/
lemma Vh_cbox_expand (M M1 M2 : ℕ) (hM : 0 < M) (hqM : q ∣ M) (γ : ℝ) (h : ZMod q) :
    Vh q (cbox M M1 M2) (ephase γ) h
      = ∑ l ∈ M.divisors, ((ArithmeticFunction.moebius l : ℤ) : ℂ) *
          ∑ x ∈ (Icc M1 M2).filter (l ∣ ·),
            klWeight (cond q h) ((h.val / Nat.gcd h.val q : ℕ) : ℤ) x * Spec.e (γ * x) := by
  classical
  obtain ⟨-, -, -, hcop, hd, hdq⟩ := cond_facts h
  haveI : NeZero (cond q h) := ⟨hd.ne'⟩
  set d := cond q h
  set h' := h.val / Nat.gcd h.val q
  have hterm : ∀ x ∈ (Icc M1 M2).filter (fun x => Nat.Coprime x M),
      ephase γ (x : ℤ) * psi q (h * (((x : ℤ) : ZMod q))⁻¹)
        = klWeight d (h' : ℤ) x * Spec.e (γ * x) := by
    intro x hx
    have hxM := (mem_filter.1 hx).2
    have hxq : IsUnit (((x : ℤ) : ZMod q)) := by
      rw [Int.cast_natCast, ZMod.isUnit_iff_coprime]
      exact Nat.Coprime.coprime_dvd_right hqM hxM
    have hxd : Nat.Coprime x d := Nat.Coprime.coprime_dvd_right (hdq.trans hqM) hxM
    rw [psi_eq_cond h _ hxq d rfl, klWeight_psi d _ x hxd, Int.cast_natCast]
    unfold ephase
    push_cast
    ring
  unfold Vh cbox
  rw [sum_map]
  simp only [Nat.castEmbedding_apply]
  rw [sum_congr rfl hterm]
  -- Möbius
  have hmob : ∀ x ∈ Icc M1 M2, (if Nat.Coprime x M then klWeight d (h' : ℤ) x * Spec.e (γ * x) else 0)
      = ∑ l ∈ M.divisors, ((ArithmeticFunction.moebius l : ℤ) : ℂ) *
          (if l ∣ x then klWeight d (h' : ℤ) x * Spec.e (γ * x) else 0) := by
    intro x _
    have := coprime_moebius x M hM.ne'
    rw [show (if Nat.Coprime x M then klWeight d (h' : ℤ) x * Spec.e (γ * x) else 0)
        = (if Nat.Coprime x M then (1 : ℂ) else 0) * (klWeight d (h' : ℤ) x * Spec.e (γ * x)) by
          split_ifs <;> simp, this, sum_filter, sum_mul]
    refine sum_congr rfl fun l _ => ?_
    split_ifs <;> simp
  rw [Finset.sum_filter, Finset.sum_congr rfl hmob, Finset.sum_comm]
  refine sum_congr rfl fun l _ => ?_
  rw [Finset.sum_filter, Finset.mul_sum]


/-- The `l`-th Möbius piece `W_l = Σ_{x ∈ [M₁,M₂], l ∣ x} e_d(h' x̄) e(γx)`. -/
def Wl (d : ℕ) (h' : ℤ) (γ : ℝ) (M1 M2 l : ℕ) : ℂ :=
  ∑ x ∈ (Icc M1 M2).filter (l ∣ ·), klWeight d h' x * Spec.e (γ * x)

lemma norm_klWeight_le (d : ℕ) (h : ℤ) (x : ℕ) : ‖klWeight d h x‖ ≤ 1 := by
  unfold klWeight; split_ifs
  · rw [norm_e]
  · simp

/-- Counting multiples: `#{x ∈ [M₁, M₂] : l ∣ x} ≤ (M₂ + 1 − M₁)/l + 1`. -/
lemma card_filter_dvd_le (l M1 M2 : ℕ) (hl : 0 < l) :
    (((Icc M1 M2).filter (l ∣ ·)).card : ℝ) ≤ ((M2 + 1 - M1 : ℕ) : ℝ) / l + 1 := by
  rw [filter_dvd_Icc l M1 M2 hl, card_map, Nat.card_Icc]
  set T1 := (M1 + l - 1) / l
  set T2 := M2 / l
  have h1 : M1 + l - 1 < T1 * l + l := Nat.lt_div_mul_add hl
  have h2 : T2 * l ≤ M2 := Nat.div_mul_le_self M2 l
  have key : (T2 + 1 - T1) * l ≤ (M2 + 1 - M1) + l := by
    rcases Nat.lt_or_ge T2 T1 with h | h
    · rw [show T2 + 1 - T1 = 0 by omega, zero_mul]; omega
    · rw [show T2 + 1 - T1 = (T2 - T1) + 1 by omega, add_mul, one_mul, Nat.sub_mul]
      omega
  have hlR : (0 : ℝ) < l := by exact_mod_cast hl
  rw [div_add_one hlR.ne', le_div_iff₀ hlR]
  exact_mod_cast key

lemma norm_Wl_triv (d : ℕ) (h' : ℤ) (γ : ℝ) (M1 M2 l : ℕ) (hl : 0 < l) :
    ‖Wl d h' γ M1 M2 l‖ ≤ ((M2 + 1 - M1 : ℕ) : ℝ) / l + 1 := by
  refine (norm_sum_le _ _).trans ?_
  refine le_trans ?_ (card_filter_dvd_le l M1 M2 hl)
  calc _ ≤ ∑ x ∈ (Icc M1 M2).filter (l ∣ ·), (1 : ℝ) := by
        refine sum_le_sum fun x _ => ?_
        rw [norm_mul, norm_e, mul_one]; exact norm_klWeight_le _ _ _
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_one]

/-- **Completion of one Möbius piece** (l. 2246: "each completion costing `≺ √d(1 + A/(l'd))`"),
from `WeilKloosterman` via `incomplete_kloosterman`. -/
lemma norm_Wl_weil (hW : WeilKloosterman) (d : ℕ) [NeZero d] (h' : ℕ) (hh' : Nat.Coprime h' d)
    (γ : ℝ) (M1 M2 l : ℕ) (hl : 0 < l) :
    ‖Wl d (h' : ℤ) γ M1 M2 l‖ ≤ ((Nat.divisors d).card : ℝ) *
      (((M2 + 1 - M1 : ℕ) : ℝ) / Real.sqrt d + 2 * Real.sqrt d * (1 + Real.log d)) := by
  have hd : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
  have hB0 : 0 ≤ ((Nat.divisors d).card : ℝ) *
      (((M2 + 1 - M1 : ℕ) : ℝ) / Real.sqrt d + 2 * Real.sqrt d * (1 + Real.log d)) := by
    have : 0 ≤ Real.log d := Real.log_nonneg (by exact_mod_cast hd)
    positivity
  by_cases hld : Nat.Coprime l d
  · unfold Wl
    rw [filter_dvd_Icc l M1 M2 hl, sum_map]
    obtain ⟨lb, hlbdef⟩ : ∃ lb : ℕ, lb = ((l : ZMod d)⁻¹).val := ⟨_, rfl⟩
    have hlb : Nat.Coprime lb d := by
      rw [← ZMod.isUnit_iff_coprime, hlbdef, ZMod.natCast_zmod_val]
      exact IsUnit.of_mul_eq_one_right _ (ZMod.coe_mul_inv_eq_one l hld)
    have hrw : ∀ t ∈ Icc ((M1 + l - 1) / l) (M2 / l),
        klWeight d (h' : ℤ) (l * t) * Spec.e (γ * ((l * t : ℕ) : ℝ))
          = klWeight d ((h' * lb : ℕ) : ℤ) t * Spec.e ((γ * l) * t) := by
      intro t _
      rw [klWeight_mul d _ l t hld, ← hlbdef]
      push_cast
      congr 2; ring
    refine (le_of_eq (congrArg norm (Finset.sum_congr rfl hrw))).trans ?_
    have hg : Int.gcd ((h' * lb : ℕ) : ℤ) d = 1 := by
      rw [Int.gcd_natCast_natCast]; exact Nat.Coprime.mul_left hh' hlb
    refine (incomplete_kloosterman hW d hd _ hg (γ * l) _ _).trans ?_
    have hc : ((M2 / l + 1 - (M1 + l - 1) / l : ℕ) : ℝ) ≤ ((M2 + 1 - M1 : ℕ) : ℝ) := by
      exact_mod_cast card_Icc_div_le l M1 M2 hl
    refine mul_le_mul_of_nonneg_left (add_le_add_left ?_ _) (by positivity)
    exact div_le_div_of_nonneg_right hc (Real.sqrt_nonneg _)
  · have h0 : Wl d (h' : ℤ) γ M1 M2 l = 0 := by
      unfold Wl
      refine sum_eq_zero fun x hx => ?_
      have hlx := (mem_filter.1 hx).2
      have hxd : ¬ Nat.Coprime x d := fun h => hld (Nat.Coprime.coprime_dvd_left hlx h)
      unfold klWeight; rw [if_neg hxd, zero_mul]
    rw [h0, norm_zero]; exact hB0

lemma dnint_natMul_le (d : ℕ) (y : ℝ) : Spec.dnint (d * y) ≤ d * Spec.dnint y := by
  refine (RecurrenceLinearAux.dnint_le_abs_sub (d * y) (d * round y)).trans (le_of_eq ?_)
  unfold Spec.dnint
  push_cast
  rw [← mul_sub, abs_mul, Nat.abs_cast]

/-- **Small conductors, no hit** (l. 2252: "Geometric summation … gives `≺ A N^{-9κ}` unless
`‖α p n l' d‖ < N^{10κ}/A`"): if `‖γ l d‖ ≥ E > 0` then `|W_l| ≤ d²/(2E)`. (Expanding the
`d`-periodic weight in additive characters instead of splitting into classes costs one extra
factor `d < N^κ`.) -/
lemma norm_Wl_geom (d : ℕ) [NeZero d] (h' : ℤ) (γ : ℝ) (M1 M2 l : ℕ) (hl : 0 < l) (E : ℝ)
    (hE : 0 < E) (hgood : E ≤ Spec.dnint (γ * (l * d))) :
    ‖Wl d h' γ M1 M2 l‖ ≤ (d : ℝ) ^ 2 / (2 * E) := by
  have hd : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  set c : ℕ → ℂ := fun k => (1 / (d : ℂ)) * ∑ y ∈ Finset.range d,
    klWeight d h' y * Spec.e (-((k : ℝ) * y / d)) with hc
  have hcoef : ∀ k, ‖c k‖ ≤ 1 := by
    intro k
    simp only [hc, norm_mul]
    have hnd : ‖(1 / (d : ℂ))‖ = 1 / (d : ℝ) := by simp [norm_div]
    rw [hnd]
    have : ‖∑ y ∈ Finset.range d, klWeight d h' y * Spec.e (-((k : ℝ) * y / d))‖ ≤ d := by
      refine (norm_sum_le _ _).trans ?_
      calc _ ≤ ∑ y ∈ Finset.range d, (1 : ℝ) := by
            refine sum_le_sum fun y _ => ?_
            rw [norm_mul, norm_e, mul_one]; exact norm_klWeight_le _ _ _
        _ = d := by simp
    calc 1 / (d : ℝ) * _ ≤ 1 / (d : ℝ) * d := by gcongr
      _ = 1 := by field_simp
  have hexp : Wl d h' γ M1 M2 l
      = ∑ k ∈ Finset.range d, c k * ∑ t ∈ Icc ((M1 + l - 1) / l) (M2 / l),
          Spec.e (t * (l * (γ + k / d))) := by
    unfold Wl
    rw [filter_dvd_Icc l M1 M2 hl, sum_map]
    have : ∀ t ∈ Icc ((M1 + l - 1) / l) (M2 / l),
        klWeight d h' (l * t) * Spec.e (γ * ((l * t : ℕ) : ℝ))
          = ∑ k ∈ Finset.range d, c k * Spec.e (t * (l * (γ + k / d))) := by
      intro t _
      rw [periodic_expand d hd (klWeight d h') (klWeight_mod d h') (l * t), Finset.sum_mul]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [mul_assoc, ← e_add]
      congr 2; push_cast; ring
    refine (Finset.sum_congr rfl this).trans ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Finset.mul_sum]
  have hfar : ∀ k : ℕ, E / d ≤ Spec.dnint (l * (γ + k / d)) := by
    intro k
    have h1 : Spec.dnint (d * (l * (γ + k / d))) = Spec.dnint (γ * (l * d)) := by
      have : (d : ℝ) * (l * (γ + k / d)) = γ * (l * d) + ((l * k : ℕ) : ℤ) := by
        push_cast; field_simp
      rw [this, CompleteAux.dnint_add_int]
    have h2 := dnint_natMul_le d (l * (γ + k / d))
    rw [div_le_iff₀ hdR]
    linarith
  rw [hexp]
  calc _ ≤ ∑ k ∈ Finset.range d, ‖c k‖ *
        ‖∑ t ∈ Icc ((M1 + l - 1) / l) (M2 / l), Spec.e (t * (l * (γ + k / d)))‖ := by
        refine (norm_sum_le _ _).trans (le_of_eq ?_)
        exact Finset.sum_congr rfl (fun k _ => norm_mul _ _)
    _ ≤ ∑ k ∈ Finset.range d, 1 * ((d : ℝ) / (2 * E)) := by
        refine sum_le_sum fun k _ => ?_
        refine mul_le_mul (hcoef k) ?_ (norm_nonneg _) zero_le_one
        refine (geom_cap _ _ _).trans ?_
        have hpos : 0 < Spec.dnint (l * (γ + k / d)) := lt_of_lt_of_le (by positivity) (hfar k)
        refine (capInv_le_inv _ _ hpos).trans ?_
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have := hfar k
        rw [div_le_iff₀ hdR] at this
        linarith
    _ = (d : ℝ) ^ 2 / (2 * E) := by
        rw [sum_const, card_range, nsmul_eq_mul]; ring

/-- `|V_h| ≤ Σ_{l ∣ M} |W_l|` on the coprime box. -/
lemma norm_Vh_le_sum_Wl (M M1 M2 : ℕ) (hM : 0 < M) (hqM : q ∣ M) (γ : ℝ) (h : ZMod q) :
    ‖Vh q (cbox M M1 M2) (ephase γ) h‖ ≤ ∑ l ∈ M.divisors,
      ‖Wl (cond q h) ((h.val / Nat.gcd h.val q : ℕ) : ℤ) γ M1 M2 l‖ := by
  rw [Vh_cbox_expand M M1 M2 hM hqM γ h]
  refine (norm_sum_le _ _).trans (sum_le_sum fun l _ => ?_)
  rw [norm_mul]
  have hmu : ‖((ArithmeticFunction.moebius l : ℤ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast]
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  calc _ ≤ 1 * ‖Wl (cond q h) ((h.val / Nat.gcd h.val q : ℕ) : ℤ) γ M1 M2 l‖ :=
        mul_le_mul_of_nonneg_right hmu (norm_nonneg _)
    _ = _ := one_mul _

/-- **Completion plus Weil** (B-14 extended, ll. 2231, 2246–2248): on the coprime box
`{x ∈ [M₁, M₂] : (x, M) = 1}` with `q ∣ M`, for every frequency `h` of conductor `d`,
`|V_h| ≤ τ(M) τ(d) ((M₂ + 1 − M₁)/√d + 2√d(1 + log d))`.
The factor `τ(M)` is the inclusion–exclusion over `l' ∣ M` (the unit conditions at primes outside
`d`). -/
theorem Vh_weil (hW : WeilKloosterman) (M M1 M2 : ℕ) (hM : 0 < M) (hqM : q ∣ M) (γ : ℝ)
    (h : ZMod q) :
    ‖Vh q (cbox M M1 M2) (ephase γ) h‖ ≤ (M.divisors.card : ℝ) *
      (((cond q h).divisors.card : ℝ) * (((M2 + 1 - M1 : ℕ) : ℝ) / Real.sqrt (cond q h)
        + 2 * Real.sqrt (cond q h) * (1 + Real.log (cond q h)))) := by
  obtain ⟨-, -, -, hcop, hd, -⟩ := cond_facts h
  haveI : NeZero (cond q h) := ⟨hd.ne'⟩
  refine (norm_Vh_le_sum_Wl M M1 M2 hM hqM γ h).trans ?_
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun l hl => ?_
  exact norm_Wl_weil hW _ _ hcop γ M1 M2 l (Nat.pos_of_mem_divisors hl)

/-- **Small conductors, no hit** (l. 2252, with the cut `l' ≤ T` of l. 2251): if
`‖γ l d‖ ≥ E` for every `l ∣ M` with `l ≤ T`, then
`|V_h| ≤ τ(M) (d²/(2E) + (M₂ + 1 − M₁)/(T + 1) + 1)`. The large `l` are counted trivially
("Those `l' > N^{4κ}` cost `≺ A N^{-4κ}` per numerator by counting multiples"). -/
theorem Vh_nohit (M M1 M2 : ℕ) (hM : 0 < M) (hqM : q ∣ M) (γ : ℝ) (h : ZMod q) (T : ℕ)
    (E : ℝ) (hE : 0 < E)
    (hgood : ∀ l ∈ M.divisors, l ≤ T → E ≤ Spec.dnint (γ * (l * cond q h))) :
    ‖Vh q (cbox M M1 M2) (ephase γ) h‖ ≤ (M.divisors.card : ℝ) *
      ((cond q h : ℝ) ^ 2 / (2 * E) + ((M2 + 1 - M1 : ℕ) : ℝ) / (T + 1) + 1) := by
  obtain ⟨-, -, -, -, hd, -⟩ := cond_facts h
  haveI : NeZero (cond q h) := ⟨hd.ne'⟩
  refine (norm_Vh_le_sum_Wl M M1 M2 hM hqM γ h).trans ?_
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun l hl => ?_
  have hl0 := Nat.pos_of_mem_divisors hl
  have hlen : (0 : ℝ) ≤ ((M2 + 1 - M1 : ℕ) : ℝ) := by positivity
  rcases Nat.lt_or_ge T l with hTl | hTl
  · refine (norm_Wl_triv _ _ γ M1 M2 l hl0).trans ?_
    have : ((M2 + 1 - M1 : ℕ) : ℝ) / l ≤ ((M2 + 1 - M1 : ℕ) : ℝ) / (T + 1) := by
      apply div_le_div_of_nonneg_left hlen (by positivity)
      exact_mod_cast hTl
    have : (0 : ℝ) ≤ (cond q h : ℝ) ^ 2 / (2 * E) := by positivity
    linarith
  · refine (norm_Wl_geom _ _ γ M1 M2 l hl0 E hE (hgood l hl hTl)).trans ?_
    have : (0 : ℝ) ≤ ((M2 + 1 - M1 : ℕ) : ℝ) / (T + 1) := by positivity
    linarith

/-- Trivial bound `|V_h| ≤ |X| ≤ M₂ + 1 − M₁` on the coprime box. -/
lemma Vh_triv (M M1 M2 : ℕ) (γ : ℝ) (h : ZMod q) :
    ‖Vh q (cbox M M1 M2) (ephase γ) h‖ ≤ ((M2 + 1 - M1 : ℕ) : ℝ) := by
  refine (norm_sum_le _ _).trans ?_
  refine le_trans ?_ (card_cbox_le M M1 M2)
  calc _ ≤ ∑ x ∈ cbox M M1 M2, (1 : ℝ) := by
        refine sum_le_sum fun x _ => ?_
        rw [norm_mul, ephase, norm_e, one_mul]
        exact le_of_eq (by simp [psi])
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_one]


/-! ### 4. Fourth moments by conductor -/

/-- At most `d` frequencies `h mod q` have conductor `d`. -/
lemma card_cond_le (d : ℕ) : (univ.filter (fun h : ZMod q => cond q h = d)).card ≤ d := by
  classical
  calc (univ.filter (fun h : ZMod q => cond q h = d)).card ≤ (range d).card := by
        apply Finset.card_le_card_of_injOn (fun h : ZMod q => h.val / Nat.gcd h.val q)
        · intro h hh
          simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hh
          simp only [coe_range, Set.mem_Iio]
          obtain ⟨-, hqe, hhv, -, -, -⟩ := cond_facts h
          have hlt : h.val < q := ZMod.val_lt h
          have : Nat.gcd h.val q * (h.val / Nat.gcd h.val q) < Nat.gcd h.val q * d := by
            rw [← hhv, ← hh, ← hqe]; exact hlt
          exact Nat.lt_of_mul_lt_mul_left this
        · intro h1 hh1 h2 hh2 he
          simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hh1 hh2
          obtain ⟨-, hq1, hv1, -, hd1, -⟩ := cond_facts h1
          obtain ⟨-, hq2, hv2, -, -, -⟩ := cond_facts h2
          have hgg : Nat.gcd h1.val q = Nat.gcd h2.val q := by
            have e1 : Nat.gcd h1.val q * d = Nat.gcd h2.val q * d := by
              calc Nat.gcd h1.val q * d = Nat.gcd h1.val q * cond q h1 := by rw [hh1]
                _ = q := hq1.symm
                _ = Nat.gcd h2.val q * cond q h2 := hq2
                _ = Nat.gcd h2.val q * d := by rw [hh2]
            rw [hh1] at hd1
            exact Nat.eq_of_mul_eq_mul_right hd1 e1
          apply ZMod.val_injective
          simp only at he
          rw [hv1, hv2, he, hgg]
    _ = d := card_range d

/-- **Fourth moment by conductor.** If `|V(h)| ≤ B(d)` for every `h` of conductor `d` with
`P d`, then `Σ_{h : P(cond h)} |V(h)|⁴ ≤ Σ_{d ∣ q, P d} d B(d)⁴` ("There are at most `d`
numerators per conductor", l. 2248). -/
theorem fourth_by_cond (V : ZMod q → ℂ) (P : ℕ → Prop) [DecidablePred P] (B : ℕ → ℝ)
    (hB0 : ∀ d, 0 ≤ B d) (hB : ∀ h, P (cond q h) → ‖V h‖ ≤ B (cond q h)) :
    ∑ h ∈ univ.filter (fun h : ZMod q => P (cond q h)), ‖V h‖ ^ 4
      ≤ ∑ d ∈ q.divisors.filter P, (d : ℝ) * B d ^ 4 := by
  classical
  have hq : q ≠ 0 := NeZero.ne q
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun h : ZMod q => cond q h)
    (t := q.divisors.filter P)]
  · refine sum_le_sum fun d _ => ?_
    set S := (univ.filter (fun h : ZMod q => P (cond q h))).filter (fun h => cond q h = d)
    have h1 : ∀ h ∈ S, ‖V h‖ ^ 4 ≤ B d ^ 4 := by
      intro h hh
      simp only [S, mem_filter, mem_univ, true_and] at hh
      have := hB h hh.1
      rw [hh.2] at this
      exact pow_le_pow_left₀ (norm_nonneg _) this 4
    have hcard : (S.card : ℝ) ≤ d := by
      have hsub : S ⊆ univ.filter (fun h : ZMod q => cond q h = d) := by
        intro h hh
        simp only [S, mem_filter, mem_univ, true_and] at hh ⊢
        exact hh.2
      exact_mod_cast (card_le_card hsub).trans (card_cond_le d)
    calc ∑ h ∈ S, ‖V h‖ ^ 4 ≤ ∑ h ∈ S, B d ^ 4 := sum_le_sum h1
      _ = S.card * B d ^ 4 := by rw [sum_const, nsmul_eq_mul]
      _ ≤ d * B d ^ 4 := mul_le_mul_of_nonneg_right hcard (by have := hB0 d; positivity)
  · intro h hh
    simp only [mem_filter, mem_univ, true_and] at hh
    obtain ⟨-, -, -, -, -, hdq⟩ := cond_facts h
    exact mem_filter.2 ⟨Nat.mem_divisors.2 ⟨hdq, hq⟩, hh⟩

/-- Parseval for `V_h`: `Σ_h |V_h|² = q Σ_r |f(r)|²`, and `Σ_r |f(r)|² ≤ μ |X|` when `|F| ≤ 1`
and at most `μ` vertices share a class `x̄ = r` ("Parseval gives `Σ_h |V_h|² ≺ QA`", l. 2245). -/
lemma sum_sq_Vh_le (X : Finset ℤ) (F : ℤ → ℂ) (hF : ∀ x, ‖F x‖ ≤ 1) (μ : ℕ)
    (hμ : ∀ r : ZMod q, (X.filter (fun x : ℤ => ((x : ZMod q))⁻¹ = r)).card ≤ μ) :
    ∑ h, ‖Vh q X F h‖ ^ 2 ≤ (q : ℝ) * (μ * X.card) := by
  classical
  have hp := parseval (zw q X F)
  simp_rw [fhat_zw] at hp
  rw [hp]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hn : ∀ r : ZMod q, ‖zw q X F r‖ ≤ (X.filter (fun x : ℤ => ((x : ZMod q))⁻¹ = r)).card := by
    intro r
    unfold zw
    rw [← sum_filter]
    refine (norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ x ∈ X.filter (fun x : ℤ => ((x : ZMod q))⁻¹ = r), (1 : ℝ) :=
          sum_le_sum fun x _ => hF x
      _ = _ := by rw [sum_const, nsmul_eq_mul, mul_one]
  have hcount : ∑ r : ZMod q, ((X.filter (fun x : ℤ => ((x : ZMod q))⁻¹ = r)).card : ℝ)
      = X.card := by
    exact_mod_cast (card_eq_sum_card_fiberwise (f := fun x : ℤ => ((x : ZMod q))⁻¹)
      (t := univ) (fun _ _ => mem_univ _)).symm
  calc ∑ r, ‖zw q X F r‖ ^ 2
      ≤ ∑ r : ZMod q, (μ : ℝ) * (X.filter (fun x : ℤ => ((x : ZMod q))⁻¹ = r)).card := by
        refine sum_le_sum fun r _ => ?_
        have h1 := hn r
        have h2 : ((X.filter (fun x : ℤ => ((x : ZMod q))⁻¹ = r)).card : ℝ) ≤ μ := by
          exact_mod_cast hμ r
        rw [sq]
        exact mul_le_mul (h1.trans h2) h1 (norm_nonneg _) (by positivity)
    _ = μ * X.card := by rw [← mul_sum, hcount]

/-- On a coprime box of length `M₂ + 1 − M₁ ≤ q` each class `x̄ = r` holds at most one vertex. -/
lemma cbox_mult_one (M M1 M2 : ℕ) (hqM : q ∣ M) (hlen : M2 + 1 - M1 ≤ q) (r : ZMod q) :
    ((cbox M M1 M2).filter (fun x : ℤ => ((x : ZMod q))⁻¹ = r)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro x hx x' hx'
  simp only [mem_filter] at hx hx'
  have hux := cbox_unit M M1 M2 hqM x hx.1
  have hux' := cbox_unit M M1 M2 hqM x' hx'.1
  obtain ⟨n, rfl, hn1, hn2, -⟩ := mem_cbox M M1 M2 x hx.1
  obtain ⟨n', rfl, hn1', hn2', -⟩ := mem_cbox M M1 M2 x' hx'.1
  have heq : ((n : ℤ) : ZMod q) = ((n' : ℤ) : ZMod q) := by
    have h := hx.2.trans hx'.2.symm
    have e1 := ZMod.mul_inv_of_unit _ hux
    have e2 := ZMod.mul_inv_of_unit _ hux'
    calc ((n : ℤ) : ZMod q) = ((n : ℤ) : ZMod q) * ((((n' : ℤ) : ZMod q))⁻¹ * ((n' : ℤ) : ZMod q)) := by
          rw [mul_comm (((n' : ℤ) : ZMod q))⁻¹, e2, mul_one]
      _ = (((n : ℤ) : ZMod q) * (((n : ℤ) : ZMod q))⁻¹) * ((n' : ℤ) : ZMod q) := by rw [← h]; ring
      _ = _ := by rw [e1, one_mul]
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at heq
  obtain ⟨k, hk⟩ := heq
  have hq : (0 : ℤ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hb : |(n' : ℤ) - n| < q := by rw [abs_lt]; constructor <;> omega
  rw [hk, abs_mul, abs_of_pos hq] at hb
  have hk0 : k = 0 := by
    by_contra hk0
    have : (1 : ℤ) ≤ |k| := Int.one_le_abs hk0
    nlinarith
  rw [hk0, mul_zero, sub_eq_zero] at hk
  rw [hk]


/-! ### 5. The three conductor ranges, with every loss explicit -/

/-- `τ(cond h) ≤ τ(q)`, `cond h ≤ q`. -/
lemma cond_le (h : ZMod q) : cond q h ≤ q ∧ (cond q h).divisors.card ≤ q.divisors.card := by
  obtain ⟨-, -, -, -, -, hdq⟩ := cond_facts h
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  exact ⟨Nat.le_of_dvd hq hdq, card_le_card (Nat.divisors_subset_of_dvd hq.ne' hdq)⟩

/-- **Weil bound, uniform form.** With `τ(M) ≤ τ_M`, `τ(q) ≤ τ_q`, `log q ≤ ℓ` and
`K = τ_M τ_q (3 + 2ℓ)`: `|V_h| ≤ K max(len/√d, √d)` for `h` of conductor `d`
(l. 2248: "`|V_h| ≺ √d + A/√d`"; the `≺` is `K`). -/
theorem Vh_weil_max (hW : WeilKloosterman) (M M1 M2 : ℕ) (hM : 0 < M) (hqM : q ∣ M) (γ : ℝ)
    (τM τq ℓ : ℝ) (hτM : (M.divisors.card : ℝ) ≤ τM) (hτq : (q.divisors.card : ℝ) ≤ τq)
    (hℓ : Real.log q ≤ ℓ) (h : ZMod q) :
    ‖Vh q (cbox M M1 M2) (ephase γ) h‖ ≤ τM * τq * (3 + 2 * ℓ) *
      max (((M2 + 1 - M1 : ℕ) : ℝ) / Real.sqrt (cond q h)) (Real.sqrt (cond q h)) := by
  obtain ⟨hdq, hτd⟩ := cond_le h
  obtain ⟨-, -, -, -, hd0, -⟩ := cond_facts h
  set d := cond q h
  set len : ℝ := ((M2 + 1 - M1 : ℕ) : ℝ)
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd0
  have hlogd : 0 ≤ Real.log d := Real.log_nonneg hdR
  have hlogdq : Real.log d ≤ ℓ := (Real.log_le_log (by linarith) (by exact_mod_cast hdq)).trans hℓ
  have hτd' : ((d.divisors.card : ℕ) : ℝ) ≤ τq := (by exact_mod_cast hτd : ((d.divisors.card : ℕ) : ℝ) ≤ q.divisors.card).trans hτq
  have hlen : 0 ≤ len := by positivity
  set m := max (len / Real.sqrt d) (Real.sqrt d)
  have hm1 : len / Real.sqrt d ≤ m := le_max_left _ _
  have hm2 : Real.sqrt d ≤ m := le_max_right _ _
  have hinner : len / Real.sqrt d + 2 * Real.sqrt d * (1 + Real.log d) ≤ (3 + 2 * ℓ) * m := by
    have : 2 * Real.sqrt d * (1 + Real.log d) ≤ 2 * m * (1 + ℓ) := by
      have h1 : 0 ≤ Real.sqrt d := Real.sqrt_nonneg _
      gcongr
    nlinarith
  have hτM0 : 0 ≤ τM := le_trans (by positivity) hτM
  have hτq0 : 0 ≤ τq := le_trans (by positivity) hτq
  refine (Vh_weil hW M M1 M2 hM hqM γ h).trans ?_
  have hpos : 0 ≤ len / Real.sqrt d + 2 * Real.sqrt d * (1 + Real.log d) := by positivity
  calc (M.divisors.card : ℝ) * ((d.divisors.card : ℝ) *
          (len / Real.sqrt d + 2 * Real.sqrt d * (1 + Real.log d)))
      ≤ τM * (τq * ((3 + 2 * ℓ) * m)) := by
        gcongr
    _ = _ := by ring

/-- **Conductors `D₀ ≤ d ≤ len`** (l. 2248, "Conductors `N^κ ≤ d ≤ A`": "the mean square costs
`≺ Σ_{d∣q, d ≥ N^κ} 1/d ≺ N^{-κ}`"): `Σ_{h : D₀ ≤ cond h ≤ len} |V_h|⁴ ≤ τ(q) K⁴ len⁴ / D₀`. -/
theorem fourth_medium (hW : WeilKloosterman) (M M1 M2 : ℕ) (hM : 0 < M) (hqM : q ∣ M) (γ : ℝ)
    (τM τq ℓ : ℝ) (hτM : (M.divisors.card : ℝ) ≤ τM) (hτq : (q.divisors.card : ℝ) ≤ τq)
    (hℓ : Real.log q ≤ ℓ) (hℓ0 : 0 ≤ ℓ) (D0 : ℕ) (hD0 : 1 ≤ D0) :
    ∑ h ∈ univ.filter (fun h : ZMod q => D0 ≤ cond q h ∧ cond q h ≤ M2 + 1 - M1),
        ‖Vh q (cbox M M1 M2) (ephase γ) h‖ ^ 4
      ≤ (q.divisors.card : ℝ) * (τM * τq * (3 + 2 * ℓ)) ^ 4 *
          ((M2 + 1 - M1 : ℕ) : ℝ) ^ 4 / D0 := by
  classical
  set K := τM * τq * (3 + 2 * ℓ)
  set len : ℝ := ((M2 + 1 - M1 : ℕ) : ℝ)
  have hτM0 : 0 ≤ τM := le_trans (by positivity) hτM
  have hτq0 : 0 ≤ τq := le_trans (by positivity) hτq
  have hK0 : 0 ≤ K := by positivity
  have hlen : 0 ≤ len := by positivity
  have hmain := fourth_by_cond (Vh q (cbox M M1 M2) (ephase γ))
    (fun d => D0 ≤ d ∧ d ≤ M2 + 1 - M1) (fun d => K * (len / Real.sqrt d))
    (fun d => by positivity) (by
      intro h hP
      refine (Vh_weil_max hW M M1 M2 hM hqM γ τM τq ℓ hτM hτq hℓ h).trans ?_
      refine mul_le_mul_of_nonneg_left (le_of_eq (max_eq_left ?_)) hK0
      obtain ⟨-, -, -, -, hd0, -⟩ := cond_facts h
      have hdR : (0 : ℝ) < cond q h := by exact_mod_cast hd0
      have hdl : ((cond q h : ℕ) : ℝ) ≤ ((M2 + 1 - M1 : ℕ) : ℝ) := Nat.cast_le.mpr hP.2
      rw [le_div_iff₀ (Real.sqrt_pos.mpr hdR), Real.mul_self_sqrt hdR.le]
      exact hdl)
  refine hmain.trans ?_
  have hD0R : (1 : ℝ) ≤ D0 := by exact_mod_cast hD0
  have hterm : ∀ d ∈ q.divisors.filter (fun d => D0 ≤ d ∧ d ≤ M2 + 1 - M1),
      (d : ℝ) * (K * (len / Real.sqrt d)) ^ 4 ≤ K ^ 4 * len ^ 4 / D0 := by
    intro d hd
    have hd' := (mem_filter.1 hd).2
    have hdD : (D0 : ℝ) ≤ d := by exact_mod_cast hd'.1
    have hdR : (0 : ℝ) < d := by linarith
    have hs : Real.sqrt d ^ 4 = (d : ℝ) ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt hdR.le]
    rw [mul_pow, div_pow, hs]
    rw [show (d : ℝ) * (K ^ 4 * (len ^ 4 / (d : ℝ) ^ 2)) = K ^ 4 * len ^ 4 / d by
      field_simp]
    exact div_le_div_of_nonneg_left (by positivity) (by linarith) hdD
  calc _ ≤ ∑ d ∈ q.divisors.filter (fun d => D0 ≤ d ∧ d ≤ M2 + 1 - M1), K ^ 4 * len ^ 4 / D0 :=
        sum_le_sum hterm
    _ ≤ ∑ d ∈ q.divisors, K ^ 4 * len ^ 4 / D0 :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
    _ = _ := by rw [sum_const, nsmul_eq_mul]; ring

/-- **Conductors `d > len`** (l. 2245, "Conductors `d > A`": "Parseval gives `Σ_h |V_h|² ≺ QA`
and completion … gives `|V_h| ≺ √Q`"): with at most `μ` vertices per class,
`Σ_{h : cond h > len} |V_h|⁴ ≤ K² q · q μ len`. -/
theorem fourth_large (hW : WeilKloosterman) (M M1 M2 : ℕ) (hM : 0 < M) (hqM : q ∣ M) (γ : ℝ)
    (τM τq ℓ : ℝ) (hτM : (M.divisors.card : ℝ) ≤ τM) (hτq : (q.divisors.card : ℝ) ≤ τq)
    (hℓ : Real.log q ≤ ℓ) (hℓ0 : 0 ≤ ℓ) (μ : ℕ)
    (hμ : ∀ r : ZMod q, ((cbox M M1 M2).filter (fun x : ℤ => ((x : ZMod q))⁻¹ = r)).card ≤ μ) :
    ∑ h ∈ univ.filter (fun h : ZMod q => M2 + 1 - M1 < cond q h),
        ‖Vh q (cbox M M1 M2) (ephase γ) h‖ ^ 4
      ≤ (τM * τq * (3 + 2 * ℓ)) ^ 2 * q * (q * (μ * ((M2 + 1 - M1 : ℕ) : ℝ))) := by
  classical
  set K := τM * τq * (3 + 2 * ℓ)
  set len : ℝ := ((M2 + 1 - M1 : ℕ) : ℝ)
  have hτM0 : 0 ≤ τM := le_trans (by positivity) hτM
  have hτq0 : 0 ≤ τq := le_trans (by positivity) hτq
  have hK0 : 0 ≤ K := by positivity
  have hpt : ∀ h ∈ univ.filter (fun h : ZMod q => M2 + 1 - M1 < cond q h),
      ‖Vh q (cbox M M1 M2) (ephase γ) h‖ ^ 4
        ≤ (K ^ 2 * q) * ‖Vh q (cbox M M1 M2) (ephase γ) h‖ ^ 2 := by
    intro h hh
    have hlt := (mem_filter.1 hh).2
    obtain ⟨hdq, -⟩ := cond_le h
    obtain ⟨-, -, -, -, hd0, -⟩ := cond_facts h
    have hdR : (0 : ℝ) < cond q h := by exact_mod_cast hd0
    have hld : ((M2 + 1 - M1 : ℕ) : ℝ) < ((cond q h : ℕ) : ℝ) := Nat.cast_lt.mpr hlt
    have hmax : max (len / Real.sqrt (cond q h)) (Real.sqrt (cond q h)) = Real.sqrt (cond q h) := by
      refine max_eq_right ?_
      rw [div_le_iff₀ (Real.sqrt_pos.mpr hdR), Real.mul_self_sqrt hdR.le]
      exact hld.le
    have hV := Vh_weil_max hW M M1 M2 hM hqM γ τM τq ℓ hτM hτq hℓ h
    rw [hmax] at hV
    have hV2 : ‖Vh q (cbox M M1 M2) (ephase γ) h‖ ^ 2 ≤ K ^ 2 * q := by
      calc _ ≤ (K * Real.sqrt (cond q h)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hV 2
        _ = K ^ 2 * cond q h := by rw [mul_pow, Real.sq_sqrt hdR.le]
        _ ≤ K ^ 2 * q := by gcongr
    calc _ = ‖Vh q (cbox M M1 M2) (ephase γ) h‖ ^ 2 * ‖Vh q (cbox M M1 M2) (ephase γ) h‖ ^ 2 := by
          ring
      _ ≤ (K ^ 2 * q) * ‖Vh q (cbox M M1 M2) (ephase γ) h‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hV2 (by positivity)
  have hpars := sum_sq_Vh_le (q := q) (cbox M M1 M2) (ephase γ)
    (fun x => by rw [ephase, norm_e]) μ hμ
  have hcard : ((cbox M M1 M2).card : ℝ) ≤ len := card_cbox_le M M1 M2
  calc _ ≤ ∑ h ∈ univ.filter (fun h : ZMod q => M2 + 1 - M1 < cond q h),
          (K ^ 2 * q) * ‖Vh q (cbox M M1 M2) (ephase γ) h‖ ^ 2 := sum_le_sum hpt
    _ ≤ ∑ h, (K ^ 2 * q) * ‖Vh q (cbox M M1 M2) (ephase γ) h‖ ^ 2 :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity)
    _ = (K ^ 2 * q) * ∑ h, ‖Vh q (cbox M M1 M2) (ephase γ) h‖ ^ 2 := by rw [mul_sum]
    _ ≤ (K ^ 2 * q) * (q * (μ * len)) := by
        refine mul_le_mul_of_nonneg_left (hpars.trans ?_) (by positivity)
        gcongr
    _ = _ := by ring

/-- **All conductors** (used at `z = 0`, l. 2226–2228: "Conductors `d > A` contribute
`≺ Q²/A³` … each conductor `1 ≤ d ≤ A` … contributing `≺ 1`"):
`Σ_h |V_h|⁴ ≤ τ(q) K⁴ len⁴ + K² q · q μ len`. -/
theorem fourth_all (hW : WeilKloosterman) (M M1 M2 : ℕ) (hM : 0 < M) (hqM : q ∣ M) (γ : ℝ)
    (τM τq ℓ : ℝ) (hτM : (M.divisors.card : ℝ) ≤ τM) (hτq : (q.divisors.card : ℝ) ≤ τq)
    (hℓ : Real.log q ≤ ℓ) (hℓ0 : 0 ≤ ℓ) (μ : ℕ)
    (hμ : ∀ r : ZMod q, ((cbox M M1 M2).filter (fun x : ℤ => ((x : ZMod q))⁻¹ = r)).card ≤ μ) :
    ∑ h, ‖Vh q (cbox M M1 M2) (ephase γ) h‖ ^ 4
      ≤ (q.divisors.card : ℝ) * (τM * τq * (3 + 2 * ℓ)) ^ 4 * ((M2 + 1 - M1 : ℕ) : ℝ) ^ 4
        + (τM * τq * (3 + 2 * ℓ)) ^ 2 * q * (q * (μ * ((M2 + 1 - M1 : ℕ) : ℝ))) := by
  classical
  have h1 := fourth_medium hW M M1 M2 hM hqM γ τM τq ℓ hτM hτq hℓ hℓ0 1 le_rfl
  have h2 := fourth_large hW M M1 M2 hM hqM γ τM τq ℓ hτM hτq hℓ hℓ0 μ hμ
  rw [Nat.cast_one, div_one] at h1
  rw [← sum_filter_add_sum_filter_not univ (fun h : ZMod q => M2 + 1 - M1 < cond q h)]
  have hsplit : univ.filter (fun h : ZMod q => ¬ (M2 + 1 - M1 < cond q h))
      = univ.filter (fun h : ZMod q => 1 ≤ cond q h ∧ cond q h ≤ M2 + 1 - M1) := by
    ext h
    simp only [mem_filter, mem_univ, true_and, not_lt]
    obtain ⟨-, -, -, -, hd0, -⟩ := cond_facts h
    exact ⟨fun hh => ⟨hd0, hh⟩, fun hh => hh.2⟩
  rw [hsplit]
  linarith

/-- **Small conductors** (ll. 2250–2254): if for every conductor `d < D₀` and every `l ∣ M` with
`l ≤ T` one has `‖γ l d‖ ≥ E > 0`, then
`Σ_{h : cond h < D₀} |V_h|⁴ ≤ D₀² (τ_M (D₀²/(2E) + len/(T + 1) + 1))⁴`; in any case
`Σ_{h : cond h < D₀} |V_h|⁴ ≤ D₀² len⁴` (the trivial bound, used at the hits). -/
theorem fourth_small (M M1 M2 : ℕ) (hM : 0 < M) (hqM : q ∣ M) (γ : ℝ) (τM : ℝ)
    (hτM : (M.divisors.card : ℝ) ≤ τM) (D0 T : ℕ) (E : ℝ) (hE : 0 < E) :
    (∑ h ∈ univ.filter (fun h : ZMod q => cond q h < D0), ‖Vh q (cbox M M1 M2) (ephase γ) h‖ ^ 4
      ≤ (D0 : ℝ) ^ 2 * ((M2 + 1 - M1 : ℕ) : ℝ) ^ 4) ∧
    ((∀ d : ℕ, 1 ≤ d → d < D0 → ∀ l ∈ M.divisors, l ≤ T → E ≤ Spec.dnint (γ * (l * d))) →
      ∑ h ∈ univ.filter (fun h : ZMod q => cond q h < D0), ‖Vh q (cbox M M1 M2) (ephase γ) h‖ ^ 4
        ≤ (D0 : ℝ) ^ 2 * (τM * ((D0 : ℝ) ^ 2 / (2 * E) + ((M2 + 1 - M1 : ℕ) : ℝ) / (T + 1) + 1)) ^ 4) := by
  classical
  have hτM0 : 0 ≤ τM := le_trans (by positivity) hτM
  have hsumd : ∀ B : ℝ, 0 ≤ B → ∑ d ∈ q.divisors.filter (fun d => d < D0), (d : ℝ) * B
      ≤ (D0 : ℝ) ^ 2 * B := by
    intro B hB
    calc _ ≤ ∑ d ∈ q.divisors.filter (fun d => d < D0), (D0 : ℝ) * B := by
          refine sum_le_sum fun d hd => ?_
          have : (d : ℝ) ≤ D0 := by exact_mod_cast (mem_filter.1 hd).2.le
          exact mul_le_mul_of_nonneg_right this hB
      _ ≤ ∑ d ∈ range D0, (D0 : ℝ) * B := by
          refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
          intro d hd; exact mem_range.2 (mem_filter.1 hd).2
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; ring
  constructor
  · have h := fourth_by_cond (Vh q (cbox M M1 M2) (ephase γ)) (fun d => d < D0)
      (fun _ => ((M2 + 1 - M1 : ℕ) : ℝ)) (fun _ => by positivity)
      (fun h _ => Vh_triv M M1 M2 γ h)
    exact h.trans (hsumd _ (by positivity))
  · intro hgood
    set B := τM * ((D0 : ℝ) ^ 2 / (2 * E) + ((M2 + 1 - M1 : ℕ) : ℝ) / (T + 1) + 1)
    have hB0 : 0 ≤ B := by positivity
    have h := fourth_by_cond (Vh q (cbox M M1 M2) (ephase γ)) (fun d => d < D0)
      (fun _ => B) (fun _ => hB0) (by
        intro h hlt
        obtain ⟨-, -, -, -, hd0, -⟩ := cond_facts h
        refine (Vh_nohit M M1 M2 hM hqM γ h T E hE
          (fun l hl hlT => hgood (cond q h) hd0 hlt l hl hlT)).trans ?_
        have hdD : ((cond q h : ℕ) : ℝ) ^ 2 ≤ (D0 : ℝ) ^ 2 := by
          have : ((cond q h : ℕ) : ℝ) ≤ D0 := by exact_mod_cast hlt.le
          gcongr
        have : (cond q h : ℝ) ^ 2 / (2 * E) ≤ (D0 : ℝ) ^ 2 / (2 * E) := by gcongr
        calc _ ≤ (M.divisors.card : ℝ) * ((D0 : ℝ) ^ 2 / (2 * E)
              + ((M2 + 1 - M1 : ℕ) : ℝ) / (T + 1) + 1) := by gcongr
          _ ≤ B := mul_le_mul_of_nonneg_right hτM (by positivity))
    exact h.trans (hsumd _ (by positivity))


/-! ### 6. Few hits at small conductors, averaged over the outer lifts -/

open Classical in
/-- **Hits** (ll. 2252–2253: "group `p|n| ≪ PW = B` with divisor multiplicity. For each
`l'd ≤ N^{5κ}` a fraction `≥ N^{-10κ}` of hits would give, by Lemma `lem:rec`, … impossible").
With `a = N^κ` (so `h_N(α) ≥ N^σ ≥ a^{32}` once `32κ ≤ σ`): for a set `S` of pairs `(p, n)`,
`p ≥ 1`, `n ≠ 0`, `p|n| ≤ X`, each value `m = p|n|` taken by at most `T₀` pairs (the divisor
multiplicity), the pairs having a hit `‖α k p n‖ ≤ a^{10}/A` for some `1 ≤ k ≤ a⁵` (the text's
`k = l'd`, union over `l', d`) number at most `a⁵ T₀ X/a^{10}`. -/
theorem bad_pairs_card : ∃ A0 : ℝ, ∀ (N α A X a : ℝ), 2 ≤ N → A0 ≤ a →
    Spec.heightAtLeast N α (a ^ 32) → a ^ 100 ≤ A → a ^ 100 ≤ X → N ≤ a * (A * X) →
    ∀ (S : Finset (ℕ × ℤ)) (T0 : ℕ),
      (∀ pn ∈ S, ((pn.1 * pn.2.natAbs : ℕ) : ℝ) ≤ X) →
      (∀ m : ℕ, (S.filter (fun pn => pn.1 * pn.2.natAbs = m)).card ≤ T0) →
      ((S.filter (fun pn => ∃ k : ℕ, 1 ≤ k ∧ (k : ℝ) ≤ a ^ 5 ∧
          Spec.dnint (α * k * ((pn.1 : ℝ) * pn.2)) ≤ a ^ 10 / A)).card : ℝ)
        ≤ a ^ 5 * T0 * (X / a ^ 10) := by
  classical
  obtain ⟨A0, hA0⟩ := small_conductor_hits
  refine ⟨max A0 1, ?_⟩
  intro N α A X a hN ha hH hA hX hAX S T0 hSX hT0
  have ha1 : 1 ≤ a := le_trans (le_max_right _ _) ha
  have ha0 : 0 < a := by linarith
  set K := ⌊a ^ 5⌋₊
  set Sk : ℕ → Finset (ℕ × ℤ) := fun k =>
    S.filter (fun pn => Spec.dnint (α * k * ((pn.1 : ℝ) * pn.2)) ≤ a ^ 10 / A)
  have hsub : S.filter (fun pn => ∃ k : ℕ, 1 ≤ k ∧ (k : ℝ) ≤ a ^ 5 ∧
      Spec.dnint (α * k * ((pn.1 : ℝ) * pn.2)) ≤ a ^ 10 / A) ⊆ (Icc 1 K).biUnion Sk := by
    intro pn hpn
    obtain ⟨hpS, k, hk1, hka, hkd⟩ := mem_filter.1 hpn
    rw [mem_biUnion]
    refine ⟨k, mem_Icc.2 ⟨hk1, Nat.le_floor hka⟩, mem_filter.2 ⟨hpS, hkd⟩⟩
  have hm : ∀ (c : ℝ) (pn : ℕ × ℤ), Spec.dnint (c * (pn.1 : ℝ) * pn.2) = Spec.dnint
      (c * ((pn.1 * pn.2.natAbs : ℕ) : ℝ)) := by
    intro c pn
    rcases le_or_gt 0 pn.2 with h | h
    · have : ((pn.2.natAbs : ℕ) : ℝ) = (pn.2 : ℝ) := by
        rw [Nat.cast_natAbs, Int.cast_abs, abs_of_nonneg (by exact_mod_cast h)]
      push_cast; rw [this]; ring_nf
    · have : ((pn.2.natAbs : ℕ) : ℝ) = -(pn.2 : ℝ) := by
        rw [Nat.cast_natAbs, Int.cast_abs, abs_of_neg (by exact_mod_cast h)]
      push_cast; rw [this, ← CompleteAux.dnint_neg]; ring_nf
  have hcardk : ∀ k ∈ Icc 1 K, ((Sk k).card : ℝ) ≤ T0 * (X / a ^ 10) := by
    intro k hk
    obtain ⟨hk1, hkK⟩ := mem_Icc.1 hk
    have hka : (k : ℝ) ≤ a ^ 5 := le_trans (by exact_mod_cast hkK) (Nat.floor_le (by positivity))
    set f : ℕ × ℤ → ℕ := fun pn => pn.1 * pn.2.natAbs
    have h1 : (Sk k).card ≤ T0 * ((Sk k).image f).card := by
      refine card_le_mul_card_image _ _ (fun m _ => ?_)
      refine le_trans (card_le_card ?_) (hT0 m)
      intro pn hpn
      simp only [Sk, mem_filter] at hpn ⊢
      exact ⟨hpn.1.1, hpn.2⟩
    set Simg : Finset ℤ := ((Sk k).image f).image (fun m : ℕ => (m : ℤ))
    have hcimg : Simg.card = ((Sk k).image f).card :=
      card_image_of_injective _ Nat.cast_injective
    have h2 := hA0 N α A X a k hN (le_trans (le_max_left _ _) ha) hH hA hX hAX hk1 hka Simg
      (by
        intro m hmS
        obtain ⟨m', hm', rfl⟩ := mem_image.1 hmS
        obtain ⟨pn, hpn, rfl⟩ := mem_image.1 hm'
        simp only [Sk, mem_filter] at hpn
        refine ⟨by positivity, by exact_mod_cast hSX pn hpn.1, ?_⟩
        have := hpn.2
        rw [show α * (k : ℝ) * ((pn.1 : ℝ) * pn.2) = (α * k) * (pn.1 : ℝ) * pn.2 by ring,
          hm (α * k) pn] at this
        rw [Int.cast_natCast]
        exact this)
    rw [hcimg] at h2
    calc ((Sk k).card : ℝ) ≤ T0 * (((Sk k).image f).card : ℝ) := by exact_mod_cast h1
      _ ≤ T0 * (X / a ^ 10) := mul_le_mul_of_nonneg_left h2.le (by positivity)
  calc _ ≤ (((Icc 1 K).biUnion Sk).card : ℝ) := by exact_mod_cast card_le_card hsub
    _ ≤ ∑ k ∈ Icc 1 K, ((Sk k).card : ℝ) := by exact_mod_cast card_biUnion_le
    _ ≤ ∑ k ∈ Icc 1 K, (T0 : ℝ) * (X / a ^ 10) := sum_le_sum hcardk
    _ = K * (T0 * (X / a ^ 10)) := by rw [sum_const, Nat.card_Icc, nsmul_eq_mul]; simp
    _ ≤ a ^ 5 * (T0 * (X / a ^ 10)) := by
        refine mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) ?_
        have : 0 ≤ X := le_trans (by positivity) hX
        positivity
    _ = _ := by ring


/-! ### 7. Assembly of the zero mode -/

lemma SXg_congr (X : Finset ℤ) (c c' : ℤ → ℤ → ℂ) (hc : ∀ x ∈ X, ∀ x' ∈ X, c x x' = c' x x')
    (β : ZMod q) (z j : ℤ) : SXg q X c β z j = SXg q X c' β z j := by
  unfold SXg
  refine sum_congr rfl fun x hx => sum_congr rfl fun x' hx' => ?_
  rw [hc x hx x' hx']

/-- The pair weight of `S_X` (`RedMB11.b11cX`, l. 2194) is `F(x) \overline{F(x')}` with
`F = e(αpn ·)`, once the cutoff `ψ` is `1` on the vertices. -/
lemma b11cX_ephase (ψ : ℤ → ℝ) (α : ℝ) (p n x x' : ℤ) (hx : ψ x = 1) (hx' : ψ x' = 1) :
    b11cX ψ α p n x x' = ephase (α * p * n) x * conj (ephase (α * p * n) x') := by
  unfold b11cX ephase
  rw [hx, hx', b11_e_conj, ← CompleteAux.e_add]
  push_cast
  rw [one_mul, one_mul]
  congr 1; ring

/-- The pair weight of `S_Y` (`RedMB11.b11cY`, l. 2196, "the linear phase reversed") is
`F(y) \overline{F(y')}` with `F = e(−αvz ·)`. -/
lemma b11cY_ephase (ψ : ℤ → ℝ) (α : ℝ) (v z y y' : ℤ) (hy : ψ y = 1) (hy' : ψ y' = 1) :
    b11cY ψ α v z y y' = ephase (-(α * v * z)) y * conj (ephase (-(α * v * z)) y') := by
  unfold b11cY ephase
  rw [hy, hy', b11_e_conj, ← CompleteAux.e_add]
  push_cast
  rw [one_mul, one_mul]
  congr 1; ring

/-- `Σ_r |f(r)|² ≤ μ |X|` (no Parseval). -/
lemma sum_sq_zw_le (X : Finset ℤ) (F : ℤ → ℂ) (hF : ∀ x, ‖F x‖ ≤ 1) (μ : ℕ)
    (hμ : ∀ r : ZMod q, (X.filter (fun x : ℤ => ((x : ZMod q))⁻¹ = r)).card ≤ μ) :
    ∑ r, ‖zw q X F r‖ ^ 2 ≤ μ * X.card := by
  have h := sum_sq_Vh_le X F hF μ hμ
  have hp := parseval (zw q X F)
  simp_rw [fhat_zw] at hp
  rw [hp] at h
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  exact le_of_mul_le_mul_left h hq

/-- **The lift `(z, n) = (0, 0)`** (l. 2224: "the trivial bounds `|S_X|, |S_Y| ≺ A`"):
`|S(0, 0, ·)| ≤ μ |X|`. -/
theorem zeroMode_00 (X : Finset ℤ) (F : ℤ → ℂ) (hF : ∀ x, ‖F x‖ ≤ 1) (μ : ℕ)
    (hμ : ∀ r : ZMod q, (X.filter (fun x : ℤ => ((x : ZMod q))⁻¹ = r)).card ≤ μ)
    (b : (ZMod q)ˣ) :
    ‖SXg q X (fun x x' => F x * conj (F x')) (b : ZMod q) 0 0‖ ≤ μ * X.card := by
  rw [zeroMode_corr]
  simp only [Int.cast_zero, zero_mul, add_zero]
  refine (norm_sum_le _ _).trans ((le_of_eq ?_).trans (sum_sq_zw_le X F hF μ hμ))
  refine sum_congr rfl fun r _ => ?_
  rw [norm_mul, Complex.norm_conj, sq]

/-- **One modulus, all conductors** (the lift `z = 0`, `n ≠ 0`, ll. 2226–2228, on the side whose
lift is `n`): for nonzero lifts `|n| ≤ N₀` and any phase `γ`,
`Σ_{b unit} Σ_n |S(0, n, ·)|² ≤ 2N₀τ_q · q⁻¹ (τ_q K⁴ len⁴ + K² q · q μ len)`.
Normalized by `q · 2N₀ · (A²/Q)²`, this is the text's `E_{n≠0} R_Y(0, n, 0)² ≺ 1`. -/
theorem zeroMode_lifts_all (hW : WeilKloosterman) (M M1 M2 : ℕ) (hM : 0 < M) (hqM : q ∣ M)
    (γ : ℝ) (τM τq ℓ : ℝ) (hτM : (M.divisors.card : ℝ) ≤ τM)
    (hτq : (q.divisors.card : ℝ) ≤ τq) (hℓ : Real.log q ≤ ℓ) (hℓ0 : 0 ≤ ℓ) (μ : ℕ)
    (hμ : ∀ r : ZMod q, ((cbox M M1 M2).filter (fun x : ℤ => ((x : ZMod q))⁻¹ = r)).card ≤ μ)
    (Nl : Finset ℤ) (N0 : ℕ) (hN : ∀ n ∈ Nl, n ≠ 0 ∧ |n| ≤ N0) :
    ∑ b : (ZMod q)ˣ, ∑ n ∈ Nl,
        ‖SXg q (cbox M M1 M2) (fun x x' => ephase γ x * conj (ephase γ x')) (b : ZMod q) n 0‖ ^ 2
      ≤ 2 * N0 * τq * ((q : ℝ)⁻¹ *
          (τq * (τM * τq * (3 + 2 * ℓ)) ^ 4 * ((M2 + 1 - M1 : ℕ) : ℝ) ^ 4
            + (τM * τq * (3 + 2 * ℓ)) ^ 2 * q * (q * (μ * ((M2 + 1 - M1 : ℕ) : ℝ))))) := by
  have hτM0 : 0 ≤ τM := le_trans (by positivity) hτM
  have hτq0 : 0 ≤ τq := le_trans (by positivity) hτq
  refine (zeroMode_sample _ _ Nl).trans ?_
  have hg := sum_gcd_lifts_le (q := q) Nl N0 hN
  have hall := fourth_all hW M M1 M2 hM hqM γ τM τq ℓ hτM hτq hℓ hℓ0 μ hμ
  have hall' : ∑ h, ‖Vh q (cbox M M1 M2) (ephase γ) h‖ ^ 4
      ≤ τq * (τM * τq * (3 + 2 * ℓ)) ^ 4 * ((M2 + 1 - M1 : ℕ) : ℝ) ^ 4
        + (τM * τq * (3 + 2 * ℓ)) ^ 2 * q * (q * (μ * ((M2 + 1 - M1 : ℕ) : ℝ))) := by
    refine hall.trans ?_
    gcongr
  have hq0 : (0 : ℝ) ≤ (q : ℝ)⁻¹ := by positivity
  calc _ ≤ (2 * N0 * τq) * ((q : ℝ)⁻¹ * ∑ h, ‖Vh q (cbox M M1 M2) (ephase γ) h‖ ^ 4) := by
        refine mul_le_mul_of_nonneg_right (hg.trans ?_) (by positivity)
        gcongr
    _ ≤ _ := by gcongr

/-- **One modulus, nonzero lifts, conductors split** (ll. 2241–2254): for nonzero lifts
`|z| ≤ Z₀`, `D₀ ≥ 1`,
`Σ_{b unit} Σ_z |S(0, z, ·)|² ≤ 2Z₀τ_q · q⁻¹ (Σ_{h : cond h < D₀} |V_h|⁴ + τ_q K⁴ len⁴/D₀
+ K² q · q μ len)`: the small conductors are left as a sum (bounded by `fourth_small`), the
conductors `D₀ ≤ d ≤ len` by `fourth_medium` and `d > len` by `fourth_large`. -/
theorem zeroMode_lifts_split (hW : WeilKloosterman) (M M1 M2 : ℕ) (hM : 0 < M) (hqM : q ∣ M)
    (γ : ℝ) (τM τq ℓ : ℝ) (hτM : (M.divisors.card : ℝ) ≤ τM)
    (hτq : (q.divisors.card : ℝ) ≤ τq) (hℓ : Real.log q ≤ ℓ) (hℓ0 : 0 ≤ ℓ) (μ : ℕ)
    (hμ : ∀ r : ZMod q, ((cbox M M1 M2).filter (fun x : ℤ => ((x : ZMod q))⁻¹ = r)).card ≤ μ)
    (Zl : Finset ℤ) (Z0 : ℕ) (hZ : ∀ z ∈ Zl, z ≠ 0 ∧ |z| ≤ Z0) (D0 : ℕ) (hD0 : 1 ≤ D0) :
    ∑ b : (ZMod q)ˣ, ∑ z ∈ Zl,
        ‖SXg q (cbox M M1 M2) (fun x x' => ephase γ x * conj (ephase γ x')) (b : ZMod q) z 0‖ ^ 2
      ≤ 2 * Z0 * τq * ((q : ℝ)⁻¹ *
          (∑ h ∈ univ.filter (fun h : ZMod q => cond q h < D0),
              ‖Vh q (cbox M M1 M2) (ephase γ) h‖ ^ 4
            + τq * (τM * τq * (3 + 2 * ℓ)) ^ 4 * ((M2 + 1 - M1 : ℕ) : ℝ) ^ 4 / D0
            + (τM * τq * (3 + 2 * ℓ)) ^ 2 * q * (q * (μ * ((M2 + 1 - M1 : ℕ) : ℝ))))) := by
  classical
  have hτM0 : 0 ≤ τM := le_trans (by positivity) hτM
  have hτq0 : 0 ≤ τq := le_trans (by positivity) hτq
  refine (zeroMode_sample _ _ Zl).trans ?_
  have hg := sum_gcd_lifts_le (q := q) Zl Z0 hZ
  set V := fun h => ‖Vh q (cbox M M1 M2) (ephase γ) h‖ ^ 4 with hV
  have hmed := fourth_medium hW M M1 M2 hM hqM γ τM τq ℓ hτM hτq hℓ hℓ0 D0 hD0
  have hlarge := fourth_large hW M M1 M2 hM hqM γ τM τq ℓ hτM hτq hℓ hℓ0 μ hμ
  have hsplit : ∑ h, V h ≤ ∑ h ∈ univ.filter (fun h : ZMod q => cond q h < D0), V h
      + ∑ h ∈ univ.filter (fun h : ZMod q => D0 ≤ cond q h ∧ cond q h ≤ M2 + 1 - M1), V h
      + ∑ h ∈ univ.filter (fun h : ZMod q => M2 + 1 - M1 < cond q h), V h := by
    rw [← sum_filter_add_sum_filter_not univ (fun h : ZMod q => cond q h < D0), add_assoc]
    refine add_le_add le_rfl ?_
    rw [← sum_filter_add_sum_filter_not (univ.filter (fun h : ZMod q => ¬ cond q h < D0))
      (fun h : ZMod q => cond q h ≤ M2 + 1 - M1)]
    refine add_le_add (le_of_eq ?_) ?_
    · rw [filter_filter]
      congr 1; ext h; simp only [mem_filter, mem_univ, true_and, not_lt]
    · refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
      intro h hh; simp only [mem_filter, mem_univ, true_and, not_le] at hh ⊢; exact hh.2
  have hmed' : ∑ h ∈ univ.filter (fun h : ZMod q => D0 ≤ cond q h ∧ cond q h ≤ M2 + 1 - M1), V h
      ≤ τq * (τM * τq * (3 + 2 * ℓ)) ^ 4 * ((M2 + 1 - M1 : ℕ) : ℝ) ^ 4 / D0 := by
    refine hmed.trans ?_
    gcongr
  have hq0 : (0 : ℝ) ≤ (q : ℝ)⁻¹ := by positivity
  calc _ ≤ (2 * Z0 * τq) * ((q : ℝ)⁻¹ * ∑ h, V h) := by
        refine mul_le_mul_of_nonneg_right (hg.trans ?_) (by positivity)
        gcongr
    _ ≤ _ := by
        gcongr
        linarith


open Classical in
/-- The outer pairs `(p, n)` with a hit `‖γ(p, n) k‖ < E` for some `1 ≤ k ≤ T D₀`
(`k = l'd`, `l' ≤ T`, `d < D₀`; l. 2252). -/
def badPairs (S : Finset (ℕ × ℤ)) (γf : ℕ → ℤ → ℝ) (T D0 : ℕ) (E : ℝ) : Finset (ℕ × ℤ) :=
  S.filter (fun pn => ∃ k : ℕ, 1 ≤ k ∧ k ≤ T * D0 ∧ Spec.dnint (γf pn.1 pn.2 * k) < E)

/-- **The zero mode on nonzero lifts, averaged over the outer variables** (ll. 2241–2254, one
side). Outer pairs `(p, n) ∈ P × N` (on the `X` side: `p` and the `Y`-lift `n`), modulus
`q_p` (`= q₁ = gp`), vertices the coprime box `{x ∈ [M₁, M₂] : (x, M_p) = 1}`, `q_p ∣ M_p`, phase
`γ(p, n)` (on the `X` side `αpn`), unit multipliers `b` (the uniform measure that marginal
domination, B-6, reduces to), inner nonzero lifts `|z| ≤ Z₀`. With `τ(M_p) ≤ τ_M`,
`τ(q_p) ≤ τ_q`, `log q_p ≤ ℓ`, `q_lo ≤ q_p ≤ q_hi`, at most `μ` vertices per class,
`K = τ_M τ_q (3 + 2ℓ)`, `len = M₂ + 1 − M₁` and `B_nh = τ_M (D₀²/(2E) + len/(T + 1) + 1)`:

`Σ_{p,n} Σ_b Σ_z |S(0, z, n)|² ≤ (2Z₀τ_q/q_lo) (|P × N| (D₀² B_nh⁴ + τ_q K⁴ len⁴/D₀
   + K² q_hi² μ len) + #bad · D₀² len⁴)`,

`bad` = `badPairs`. The three terms are the three conductor ranges of the text:
`d < N^κ` (`D₀ = N^κ`, no hit), `N^κ ≤ d ≤ A`, `d > A`; the last term is the hits. -/
theorem zeroMode_avg (hW : WeilKloosterman) (P : Finset ℕ) (Nl : Finset ℤ) (qf Mf : ℕ → ℕ)
    [hqf : ∀ p, NeZero (qf p)] (hMf : ∀ p ∈ P, 0 < Mf p ∧ qf p ∣ Mf p) (γf : ℕ → ℤ → ℝ)
    (M1 M2 : ℕ) (τM τq ℓ qlo qhi : ℝ) (hqlo : 0 < qlo) (hℓ0 : 0 ≤ ℓ) (hτM0 : 0 ≤ τM)
    (hτq0 : 0 ≤ τq) (hb : ∀ p ∈ P, ((Mf p).divisors.card : ℝ) ≤ τM ∧ ((qf p).divisors.card : ℝ) ≤ τq ∧
      Real.log (qf p) ≤ ℓ ∧ qlo ≤ qf p ∧ (qf p : ℝ) ≤ qhi)
    (μ : ℕ) (hμ : ∀ p ∈ P, ∀ r : ZMod (qf p),
      ((cbox (Mf p) M1 M2).filter (fun x : ℤ => ((x : ZMod (qf p)))⁻¹ = r)).card ≤ μ)
    (Zl : Finset ℤ) (Z0 : ℕ) (hZ : ∀ z ∈ Zl, z ≠ 0 ∧ |z| ≤ Z0) (D0 T : ℕ) (hD0 : 1 ≤ D0)
    (E : ℝ) (hE : 0 < E) :
    ∑ p ∈ P, ∑ n ∈ Nl, ∑ b : (ZMod (qf p))ˣ, ∑ z ∈ Zl,
        ‖SXg (qf p) (cbox (Mf p) M1 M2)
          (fun x x' => ephase (γf p n) x * conj (ephase (γf p n) x')) (b : ZMod (qf p)) z 0‖ ^ 2
      ≤ 2 * Z0 * τq / qlo *
        (((P ×ˢ Nl).card : ℝ) *
            ((D0 : ℝ) ^ 2 * (τM * ((D0 : ℝ) ^ 2 / (2 * E) + ((M2 + 1 - M1 : ℕ) : ℝ) / (T + 1) + 1)) ^ 4
              + τq * (τM * τq * (3 + 2 * ℓ)) ^ 4 * ((M2 + 1 - M1 : ℕ) : ℝ) ^ 4 / D0
              + (τM * τq * (3 + 2 * ℓ)) ^ 2 * qhi * (qhi * (μ * ((M2 + 1 - M1 : ℕ) : ℝ))))
          + ((badPairs (P ×ˢ Nl) γf T D0 E).card : ℝ) *
              ((D0 : ℝ) ^ 2 * ((M2 + 1 - M1 : ℕ) : ℝ) ^ 4)) := by
  classical
  set len : ℝ := ((M2 + 1 - M1 : ℕ) : ℝ)
  set K := τM * τq * (3 + 2 * ℓ)
  set Bnh := τM * ((D0 : ℝ) ^ 2 / (2 * E) + len / (T + 1) + 1)
  set G := (D0 : ℝ) ^ 2 * Bnh ^ 4 + τq * K ^ 4 * len ^ 4 / D0 + K ^ 2 * qhi * (qhi * (μ * len))
  set C := 2 * Z0 * τq / qlo
  have hlen : 0 ≤ len := by positivity
  have hK0 : 0 ≤ K := by positivity
  have hC0 : 0 ≤ C := by positivity
  have hBnh0 : 0 ≤ Bnh := by positivity
  rw [← Finset.sum_product' (f := fun p n => ∑ b : (ZMod (qf p))ˣ, ∑ z ∈ Zl,
        ‖SXg (qf p) (cbox (Mf p) M1 M2)
          (fun x x' => ephase (γf p n) x * conj (ephase (γf p n) x')) (b : ZMod (qf p)) z 0‖ ^ 2)]
  have hterm : ∀ pn ∈ P ×ˢ Nl, (∑ b : (ZMod (qf pn.1))ˣ, ∑ z ∈ Zl,
        ‖SXg (qf pn.1) (cbox (Mf pn.1) M1 M2)
          (fun x x' => ephase (γf pn.1 pn.2) x * conj (ephase (γf pn.1 pn.2) x'))
            (b : ZMod (qf pn.1)) z 0‖ ^ 2)
      ≤ C * G + C * (if pn ∈ badPairs (P ×ˢ Nl) γf T D0 E then (D0 : ℝ) ^ 2 * len ^ 4 else 0) := by
    intro pn hpn
    obtain ⟨hp, -⟩ := mem_product.1 hpn
    obtain ⟨hτM, hτq, hℓ, hlo, hhi⟩ := hb pn.1 hp
    obtain ⟨hM, hqM⟩ := hMf pn.1 hp
    set q := qf pn.1
    have hq0 : (0 : ℝ) < q := lt_of_lt_of_le hqlo hlo
    have hsplit := zeroMode_lifts_split hW (Mf pn.1) M1 M2 hM hqM (γf pn.1 pn.2) τM τq ℓ hτM hτq hℓ
      hℓ0 μ (hμ pn.1 hp) Zl Z0 hZ D0 hD0
    have hsmall := fourth_small (q := q) (Mf pn.1) M1 M2 hM hqM (γf pn.1 pn.2) τM hτM D0 T E hE
    set Sm := ∑ h ∈ univ.filter (fun h : ZMod q => cond q h < D0),
      ‖Vh q (cbox (Mf pn.1) M1 M2) (ephase (γf pn.1 pn.2)) h‖ ^ 4
    have hSm : Sm ≤ (D0 : ℝ) ^ 2 * Bnh ^ 4
        + (if pn ∈ badPairs (P ×ˢ Nl) γf T D0 E then (D0 : ℝ) ^ 2 * len ^ 4 else 0) := by
      by_cases hbad : pn ∈ badPairs (P ×ˢ Nl) γf T D0 E
      · rw [if_pos hbad]
        have := hsmall.1
        have : 0 ≤ (D0 : ℝ) ^ 2 * Bnh ^ 4 := by positivity
        linarith
      · rw [if_neg hbad, add_zero]
        refine hsmall.2 ?_
        intro d hd1 hdD l hl hlT
        by_contra hlt
        push Not at hlt
        apply hbad
        refine mem_filter.2 ⟨hpn, l * d, ?_, ?_, ?_⟩
        · exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (Nat.pos_of_mem_divisors hl).ne'
            (by omega))
        · exact Nat.mul_le_mul hlT hdD.le
        · push_cast; exact hlt
    have hq_inv : (q : ℝ)⁻¹ ≤ qlo⁻¹ := inv_anti₀ hqlo hlo
    have hLg : K ^ 2 * q * (q * (μ * len)) ≤ K ^ 2 * qhi * (qhi * (μ * len)) := by
      have : (q : ℝ) ≤ qhi := hhi
      have h1 : K ^ 2 * q ≤ K ^ 2 * qhi := mul_le_mul_of_nonneg_left this (sq_nonneg K)
      have h2 : (q : ℝ) * (μ * len) ≤ qhi * (μ * len) := mul_le_mul_of_nonneg_right this (by positivity)
      exact mul_le_mul h1 h2 (by positivity) (le_trans (by positivity) h1)
    have hin : Sm + τq * K ^ 4 * len ^ 4 / D0 + K ^ 2 * q * (q * (μ * len))
        ≤ G + (if pn ∈ badPairs (P ×ˢ Nl) γf T D0 E then (D0 : ℝ) ^ 2 * len ^ 4 else 0) := by
      simp only [G]; linarith
    have hin0 : 0 ≤ Sm + τq * K ^ 4 * len ^ 4 / D0 + K ^ 2 * q * (q * (μ * len)) := by
      positivity
    refine hsplit.trans ?_
    calc 2 * Z0 * τq * ((q : ℝ)⁻¹ * (Sm + τq * K ^ 4 * len ^ 4 / D0 + K ^ 2 * q * (q * (μ * len))))
        ≤ 2 * Z0 * τq * (qlo⁻¹ *
            (G + (if pn ∈ badPairs (P ×ˢ Nl) γf T D0 E then (D0 : ℝ) ^ 2 * len ^ 4 else 0))) := by
          gcongr
      _ = _ := by simp only [C]; ring
  refine (sum_le_sum hterm).trans (le_of_eq ?_)
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, sum_ite, sum_const_zero, add_zero,
    sum_const, nsmul_eq_mul]
  have hfil : (P ×ˢ Nl).filter (fun pn => pn ∈ badPairs (P ×ˢ Nl) γf T D0 E)
      = badPairs (P ×ˢ Nl) γf T D0 E := by
    ext pn; simp only [mem_filter, badPairs]; tauto
  rw [hfil]
  simp only [C, G, Bnh, K, len]
  ring

open Classical in
/-- The bad pairs are hits in the sense of `bad_pairs_card` when `|γ(p,n) k| ≡ ±αk pn`,
`E = a^{10}/A`, `T D₀ ≤ a⁵`. -/
lemma badPairs_sub (S : Finset (ℕ × ℤ)) (γf : ℕ → ℤ → ℝ) (α A a : ℝ) (T D0 : ℕ)
    (hTD : ((T * D0 : ℕ) : ℝ) ≤ a ^ 5)
    (hγ : ∀ (p : ℕ) (n : ℤ) (k : ℕ), Spec.dnint (γf p n * k) = Spec.dnint (α * k * ((p : ℝ) * n))) :
    badPairs S γf T D0 (a ^ 10 / A) ⊆ S.filter (fun pn => ∃ k : ℕ, 1 ≤ k ∧ (k : ℝ) ≤ a ^ 5 ∧
          Spec.dnint (α * k * ((pn.1 : ℝ) * pn.2)) ≤ a ^ 10 / A) := by
  classical
  intro pn hpn
  obtain ⟨hS, k, hk1, hkT, hkd⟩ := mem_filter.1 hpn
  refine mem_filter.2 ⟨hS, k, hk1, le_trans (by exact_mod_cast hkT) hTD, ?_⟩
  rw [← hγ]; exact hkd.le

/-- **B-16, the `X` side on `z ≠ 0, n ≠ 0`** (ll. 2241–2254): `zeroMode_avg` for the mode sums
`S_X(0, z, n) = SXg q₁ X (b11cX ψ α p n) b z 0` of `RedMB11` (cutoff `ψ = 1` on the coprime box),
with the hits counted by `bad_pairs_card` (`lem:rec`): for `a = N^κ ≥ A₀`, `h_N(α) ≥ a^{32}`,
`A, X_r ≥ a^{100}`, `N ≤ a A X_r`, `p|n| ≤ X_r`, multiplicity `≤ T₀`, `T D₀ ≤ a⁵`, `E = a^{10}/A`:

`Σ_{p,n} Σ_b Σ_z |S_X(0, z, n)|² ≤ (2Z₀τ_q/q_lo) (|P × N| (D₀² B_nh⁴ + τ_q K⁴ len⁴/D₀
   + K² q_hi² μ len) + a⁵ T₀ (X_r/a^{10}) D₀² len⁴)`.

Normalized by `|P × N| · q · 2Z₀ · (A²/Q)²` (`R_X = (Q/A²)|S_X|`) with `len ≍ A`, `q ≍ Q`,
`|P × N| ≍ X_r ≍ B`: `E R_X² ≺ D₀² B_nh⁴/A⁴ + 1/D₀ + Q²/A³ + T₀ a^{-5} D₀²`, which with
`D₀ = a = N^κ`, `T = a⁴`, `E = a^{10}/A` is `≺ N^{-κ} + Q²/A³`: the text's power saving. -/
theorem b16_zeroMode_X (hW : WeilKloosterman) : ∃ A0 : ℝ, ∀ (N α A Xr a : ℝ), 2 ≤ N → A0 ≤ a →
    Spec.heightAtLeast N α (a ^ 32) → a ^ 100 ≤ A → a ^ 100 ≤ Xr → N ≤ a * (A * Xr) →
    ∀ (P : Finset ℕ) (Nl : Finset ℤ) (qf Mf : ℕ → ℕ) [∀ p, NeZero (qf p)],
    (∀ p ∈ P, 0 < Mf p ∧ qf p ∣ Mf p) →
    ∀ (M1 M2 : ℕ) (ψ : ℤ → ℝ), (∀ p ∈ P, ∀ x ∈ cbox (Mf p) M1 M2, ψ x = 1) →
    ∀ (τM τq ℓ qlo qhi : ℝ), 0 < qlo → 0 ≤ ℓ → 0 ≤ τM → 0 ≤ τq →
    (∀ p ∈ P, ((Mf p).divisors.card : ℝ) ≤ τM ∧ ((qf p).divisors.card : ℝ) ≤ τq ∧
      Real.log (qf p) ≤ ℓ ∧ qlo ≤ qf p ∧ (qf p : ℝ) ≤ qhi) →
    ∀ (μ : ℕ), (∀ p ∈ P, ∀ r : ZMod (qf p),
      ((cbox (Mf p) M1 M2).filter (fun x : ℤ => ((x : ZMod (qf p)))⁻¹ = r)).card ≤ μ) →
    ∀ (Zl : Finset ℤ) (Z0 : ℕ), (∀ z ∈ Zl, z ≠ 0 ∧ |z| ≤ Z0) →
    ∀ (T0 : ℕ), (∀ pn ∈ P ×ˢ Nl, ((pn.1 * pn.2.natAbs : ℕ) : ℝ) ≤ Xr) →
      (∀ m : ℕ, ((P ×ˢ Nl).filter (fun pn => pn.1 * pn.2.natAbs = m)).card ≤ T0) →
    ∀ (D0 T : ℕ), 1 ≤ D0 → ((T * D0 : ℕ) : ℝ) ≤ a ^ 5 →
    ∑ p ∈ P, ∑ n ∈ Nl, ∑ b : (ZMod (qf p))ˣ, ∑ z ∈ Zl,
        ‖SXg (qf p) (cbox (Mf p) M1 M2) (b11cX ψ α p n) (b : ZMod (qf p)) z 0‖ ^ 2
      ≤ 2 * Z0 * τq / qlo *
        (((P ×ˢ Nl).card : ℝ) *
            ((D0 : ℝ) ^ 2 * (τM * ((D0 : ℝ) ^ 2 / (2 * (a ^ 10 / A))
                + ((M2 + 1 - M1 : ℕ) : ℝ) / (T + 1) + 1)) ^ 4
              + τq * (τM * τq * (3 + 2 * ℓ)) ^ 4 * ((M2 + 1 - M1 : ℕ) : ℝ) ^ 4 / D0
              + (τM * τq * (3 + 2 * ℓ)) ^ 2 * qhi * (qhi * (μ * ((M2 + 1 - M1 : ℕ) : ℝ))))
          + a ^ 5 * T0 * (Xr / a ^ 10) * ((D0 : ℝ) ^ 2 * ((M2 + 1 - M1 : ℕ) : ℝ) ^ 4)) := by
  obtain ⟨A0, hA0⟩ := bad_pairs_card
  refine ⟨max A0 1, ?_⟩
  intro N α A Xr a hN ha hH hA hX hAX P Nl qf Mf _ hMf M1 M2 ψ hψ τM τq ℓ qlo qhi hqlo hℓ0 hτM0
    hτq0 hb μ hμ
    Zl Z0 hZ T0 hPX hT0 D0 T hD0 hTD
  have ha1 : 1 ≤ a := le_trans (le_max_right _ _) ha
  have hA0' : 0 < A := lt_of_lt_of_le (by positivity) hA
  have hE : 0 < a ^ 10 / A := by positivity
  set γf : ℕ → ℤ → ℝ := fun p n => α * p * n
  have hbr : ∀ p ∈ P, ∀ n : ℤ, ∀ b : (ZMod (qf p))ˣ, ∀ z : ℤ,
      SXg (qf p) (cbox (Mf p) M1 M2) (b11cX ψ α p n) (b : ZMod (qf p)) z 0
        = SXg (qf p) (cbox (Mf p) M1 M2)
            (fun x x' => ephase (γf p n) x * conj (ephase (γf p n) x')) (b : ZMod (qf p)) z 0 := by
    intro p hp n b z
    refine SXg_congr _ _ _ (fun x hx x' hx' => ?_) _ _ _
    rw [b11cX_ephase ψ α p n x x' (hψ p hp x hx) (hψ p hp x' hx')]
    simp only [γf]; push_cast; ring_nf
  have hmain := zeroMode_avg hW P Nl qf Mf hMf γf M1 M2 τM τq ℓ qlo qhi hqlo hℓ0 hτM0 hτq0 hb μ hμ
    Zl Z0 hZ
    D0 T hD0 (a ^ 10 / A) hE
  have hbad : ((badPairs (P ×ˢ Nl) γf T D0 (a ^ 10 / A)).card : ℝ) ≤ a ^ 5 * T0 * (Xr / a ^ 10) := by
    refine le_trans ?_ (hA0 N α A Xr a hN (le_trans (le_max_left _ _) ha) hH hA hX hAX
      (P ×ˢ Nl) T0 hPX hT0)
    exact_mod_cast card_le_card (badPairs_sub (P ×ˢ Nl) γf α A a T D0 hTD
      (fun p n k => by simp only [γf]; ring_nf))
  have hLHS : ∑ p ∈ P, ∑ n ∈ Nl, ∑ b : (ZMod (qf p))ˣ, ∑ z ∈ Zl,
        ‖SXg (qf p) (cbox (Mf p) M1 M2) (b11cX ψ α p n) (b : ZMod (qf p)) z 0‖ ^ 2
      = ∑ p ∈ P, ∑ n ∈ Nl, ∑ b : (ZMod (qf p))ˣ, ∑ z ∈ Zl,
        ‖SXg (qf p) (cbox (Mf p) M1 M2)
          (fun x x' => ephase (γf p n) x * conj (ephase (γf p n) x')) (b : ZMod (qf p)) z 0‖ ^ 2 := by
    refine sum_congr rfl fun p hp => sum_congr rfl fun n _ => sum_congr rfl fun b _ =>
      sum_congr rfl fun z _ => ?_
    rw [hbr p hp n b z]
  rw [hLHS]
  refine hmain.trans ?_
  have hC0 : 0 ≤ 2 * Z0 * τq / qlo := by positivity
  gcongr


/-- **B-16, the `Y` side on `z ≠ 0, n ≠ 0`, unit multiplier** (ll. 2241, 2250–2254: "The same
proof uses `v, z` on the other side"): `zeroMode_avg` for `S_Y(0, n, z) = SXg q₂ Y (b11cY ψ α v z) b n 0`
(phase `−αvz`, outer pairs `(v, z)`, inner lifts `n`), hits counted by `bad_pairs_card`. A
multiplier with gcd `b_* > 1` is first reduced by `zeroMode_gcd_reduce` to this case at
modulus `q₂/b_*` (the vertices stay coprime to `M_v = q₂`). Same bound as `b16_zeroMode_X`. -/
theorem b16_zeroMode_Y (hW : WeilKloosterman) : ∃ A0 : ℝ, ∀ (N α A Xr a : ℝ), 2 ≤ N → A0 ≤ a →
    Spec.heightAtLeast N α (a ^ 32) → a ^ 100 ≤ A → a ^ 100 ≤ Xr → N ≤ a * (A * Xr) →
    ∀ (P : Finset ℕ) (Nl : Finset ℤ) (qf Mf : ℕ → ℕ) [∀ p, NeZero (qf p)],
    (∀ p ∈ P, 0 < Mf p ∧ qf p ∣ Mf p) →
    ∀ (M1 M2 : ℕ) (ψ : ℤ → ℝ), (∀ p ∈ P, ∀ x ∈ cbox (Mf p) M1 M2, ψ x = 1) →
    ∀ (τM τq ℓ qlo qhi : ℝ), 0 < qlo → 0 ≤ ℓ → 0 ≤ τM → 0 ≤ τq →
    (∀ p ∈ P, ((Mf p).divisors.card : ℝ) ≤ τM ∧ ((qf p).divisors.card : ℝ) ≤ τq ∧
      Real.log (qf p) ≤ ℓ ∧ qlo ≤ qf p ∧ (qf p : ℝ) ≤ qhi) →
    ∀ (μ : ℕ), (∀ p ∈ P, ∀ r : ZMod (qf p),
      ((cbox (Mf p) M1 M2).filter (fun x : ℤ => ((x : ZMod (qf p)))⁻¹ = r)).card ≤ μ) →
    ∀ (Zl : Finset ℤ) (Z0 : ℕ), (∀ z ∈ Zl, z ≠ 0 ∧ |z| ≤ Z0) →
    ∀ (T0 : ℕ), (∀ pn ∈ P ×ˢ Nl, ((pn.1 * pn.2.natAbs : ℕ) : ℝ) ≤ Xr) →
      (∀ m : ℕ, ((P ×ˢ Nl).filter (fun pn => pn.1 * pn.2.natAbs = m)).card ≤ T0) →
    ∀ (D0 T : ℕ), 1 ≤ D0 → ((T * D0 : ℕ) : ℝ) ≤ a ^ 5 →
    ∑ p ∈ P, ∑ n ∈ Nl, ∑ b : (ZMod (qf p))ˣ, ∑ z ∈ Zl,
        ‖SXg (qf p) (cbox (Mf p) M1 M2) (b11cY ψ α p n) (b : ZMod (qf p)) z 0‖ ^ 2
      ≤ 2 * Z0 * τq / qlo *
        (((P ×ˢ Nl).card : ℝ) *
            ((D0 : ℝ) ^ 2 * (τM * ((D0 : ℝ) ^ 2 / (2 * (a ^ 10 / A))
                + ((M2 + 1 - M1 : ℕ) : ℝ) / (T + 1) + 1)) ^ 4
              + τq * (τM * τq * (3 + 2 * ℓ)) ^ 4 * ((M2 + 1 - M1 : ℕ) : ℝ) ^ 4 / D0
              + (τM * τq * (3 + 2 * ℓ)) ^ 2 * qhi * (qhi * (μ * ((M2 + 1 - M1 : ℕ) : ℝ))))
          + a ^ 5 * T0 * (Xr / a ^ 10) * ((D0 : ℝ) ^ 2 * ((M2 + 1 - M1 : ℕ) : ℝ) ^ 4)) := by
  obtain ⟨A0, hA0⟩ := bad_pairs_card
  refine ⟨max A0 1, ?_⟩
  intro N α A Xr a hN ha hH hA hX hAX P Nl qf Mf _ hMf M1 M2 ψ hψ τM τq ℓ qlo qhi hqlo hℓ0 hτM0
    hτq0 hb μ hμ Zl Z0 hZ T0 hPX hT0 D0 T hD0 hTD
  have ha1 : 1 ≤ a := le_trans (le_max_right _ _) ha
  have hA0' : 0 < A := lt_of_lt_of_le (by positivity) hA
  have hE : 0 < a ^ 10 / A := by positivity
  set γf : ℕ → ℤ → ℝ := fun p n => -(α * p * n)
  have hbr : ∀ p ∈ P, ∀ n : ℤ, ∀ b : (ZMod (qf p))ˣ, ∀ z : ℤ,
      SXg (qf p) (cbox (Mf p) M1 M2) (b11cY ψ α p n) (b : ZMod (qf p)) z 0
        = SXg (qf p) (cbox (Mf p) M1 M2)
            (fun x x' => ephase (γf p n) x * conj (ephase (γf p n) x')) (b : ZMod (qf p)) z 0 := by
    intro p hp n b z
    refine SXg_congr _ _ _ (fun x hx x' hx' => ?_) _ _ _
    rw [b11cY_ephase ψ α p n x x' (hψ p hp x hx) (hψ p hp x' hx')]
    simp only [γf, Int.cast_natCast]
  have hmain := zeroMode_avg hW P Nl qf Mf hMf γf M1 M2 τM τq ℓ qlo qhi hqlo hℓ0 hτM0 hτq0 hb μ hμ
    Zl Z0 hZ D0 T hD0 (a ^ 10 / A) hE
  have hbad : ((badPairs (P ×ˢ Nl) γf T D0 (a ^ 10 / A)).card : ℝ) ≤ a ^ 5 * T0 * (Xr / a ^ 10) := by
    refine le_trans ?_ (hA0 N α A Xr a hN (le_trans (le_max_left _ _) ha) hH hA hX hAX
      (P ×ˢ Nl) T0 hPX hT0)
    exact_mod_cast card_le_card (badPairs_sub (P ×ˢ Nl) γf α A a T D0 hTD
      (fun p n k => by
        simp only [γf]
        rw [show -(α * (p : ℝ) * n) * k = -(α * k * ((p : ℝ) * n)) by ring, CompleteAux.dnint_neg]))
  have hLHS : ∑ p ∈ P, ∑ n ∈ Nl, ∑ b : (ZMod (qf p))ˣ, ∑ z ∈ Zl,
        ‖SXg (qf p) (cbox (Mf p) M1 M2) (b11cY ψ α p n) (b : ZMod (qf p)) z 0‖ ^ 2
      = ∑ p ∈ P, ∑ n ∈ Nl, ∑ b : (ZMod (qf p))ˣ, ∑ z ∈ Zl,
        ‖SXg (qf p) (cbox (Mf p) M1 M2)
          (fun x x' => ephase (γf p n) x * conj (ephase (γf p n) x')) (b : ZMod (qf p)) z 0‖ ^ 2 := by
    refine sum_congr rfl fun p hp => sum_congr rfl fun n _ => sum_congr rfl fun b _ =>
      sum_congr rfl fun z _ => ?_
    rw [hbr p hp n b z]
  rw [hLHS]
  refine hmain.trans ?_
  have hC0 : 0 ≤ 2 * Z0 * τq / qlo := by positivity
  gcongr

/-- **The gcd-`b_*` reduction at the zero mode** (l. 2241: "For the other side reduce the
possible small multiplier gcd as in the nonzero-mode argument. In doing so take `q = q₂/b_*` and
`n/b_*` for the lift"): for `q = g q'`, the multipliers `β` with `(β, q) = g` contribute at most
the unit-multiplier sums at modulus `q'` with lifts `n/g`, `g ∣ n`. The vertices are unchanged
(still the units mod `q`; the "additional unit conditions outside `q'`" are carried by the coprime
box with `M = q`). -/
theorem zeroMode_gcd_reduce (g q' : ℕ) (hg : 0 < g) [NeZero q'] [NeZero (g * q')] (Y : Finset ℤ)
    (hY : ∀ y ∈ Y, IsUnit (y : ZMod (g * q'))) (c : ℤ → ℤ → ℂ) (Nl : Finset ℤ) :
    ∑ β ∈ univ.filter (fun β : ZMod (g * q') => Nat.gcd β.val (g * q') = g),
        ∑ n ∈ Nl, ‖SXg (g * q') Y c β n 0‖ ^ 2
      ≤ ∑ u : (ZMod q')ˣ, ∑ n ∈ Nl.filter (fun n : ℤ => (g : ℤ) ∣ n),
          ‖SXg q' Y c (u : ZMod q') (n / g) 0‖ ^ 2 := by
  classical
  refine sum_gcd_class_le g q' hg _ (fun b' => ∑ n ∈ Nl.filter (fun n : ℤ => (g : ℤ) ∣ n),
    ‖SXg q' Y c b' (n / g) 0‖ ^ 2) (fun _ => sum_nonneg fun _ _ => sq_nonneg _) ?_
  intro b' _
  rw [sum_filter]
  refine sum_congr rfl fun n _ => ?_
  rw [SXg_gcd_reduce g q' hg Y hY c b' n 0]
  split_ifs <;> simp

/-- **The four lifts loci** (l. 2222: "We separate the zero lifts `z = 0` and `n = 0` *before*
applying Cauchy–Schwarz"): for weights `w ≥ 0` and bounds `|F_X| ≤ B_X` at `z = 0`,
`|F_Y| ≤ B_Y` at `n = 0`,
`Σ w |F_X||F_Y| ≤ B_X B_Y Σ_{(0,0)} w + B_X Σ_{z=0,n≠0} w|F_Y| + B_Y Σ_{z≠0,n=0} w|F_X|
   + (Σ_{z≠0,n≠0} w F_X²)^{1/2} (Σ_{z≠0,n≠0} w F_Y²)^{1/2}`. -/
theorem four_loci {ι : Type*} (s : Finset ι) (w FX FY : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (zf nf : ι → ℤ) (BX BY : ℝ) (hBX : ∀ i ∈ s, zf i = 0 → |FX i| ≤ BX)
    (hBY : ∀ i ∈ s, nf i = 0 → |FY i| ≤ BY) :
    ∑ i ∈ s, w i * |FX i| * |FY i|
      ≤ BX * BY * ∑ i ∈ s.filter (fun i => zf i = 0 ∧ nf i = 0), w i
        + BX * ∑ i ∈ s.filter (fun i => zf i = 0 ∧ nf i ≠ 0), w i * |FY i|
        + BY * ∑ i ∈ s.filter (fun i => zf i ≠ 0 ∧ nf i = 0), w i * |FX i|
        + Real.sqrt (∑ i ∈ s.filter (fun i => zf i ≠ 0 ∧ nf i ≠ 0), w i * FX i ^ 2) *
          Real.sqrt (∑ i ∈ s.filter (fun i => zf i ≠ 0 ∧ nf i ≠ 0), w i * FY i ^ 2) := by
  classical
  set f := fun i => w i * |FX i| * |FY i|
  have hsplit : ∑ i ∈ s, f i = ∑ i ∈ s.filter (fun i => zf i = 0 ∧ nf i = 0), f i
      + ∑ i ∈ s.filter (fun i => zf i = 0 ∧ nf i ≠ 0), f i
      + ∑ i ∈ s.filter (fun i => zf i ≠ 0 ∧ nf i = 0), f i
      + ∑ i ∈ s.filter (fun i => zf i ≠ 0 ∧ nf i ≠ 0), f i := by
    rw [← sum_filter_add_sum_filter_not s (fun i => zf i = 0),
      ← sum_filter_add_sum_filter_not (s.filter (fun i => zf i = 0)) (fun i => nf i = 0),
      ← sum_filter_add_sum_filter_not (s.filter (fun i => ¬ zf i = 0)) (fun i => nf i = 0)]
    simp only [filter_filter]
    ring
  rw [hsplit]
  have hB0X : ∀ i ∈ s, zf i = 0 → 0 ≤ BX := fun i hi h => (abs_nonneg _).trans (hBX i hi h)
  have h1 : ∑ i ∈ s.filter (fun i => zf i = 0 ∧ nf i = 0), f i
      ≤ BX * BY * ∑ i ∈ s.filter (fun i => zf i = 0 ∧ nf i = 0), w i := by
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    obtain ⟨his, hz, hn⟩ := by simpa only [mem_filter] using hi
    have a1 := hBX i his hz
    have a2 := hBY i his hn
    have := hw i his
    simp only [f]
    calc w i * |FX i| * |FY i| ≤ w i * BX * BY :=
          mul_le_mul (mul_le_mul_of_nonneg_left a1 this) a2 (abs_nonneg _)
            (mul_nonneg this ((abs_nonneg _).trans a1))
      _ = _ := by ring
  have h2 : ∑ i ∈ s.filter (fun i => zf i = 0 ∧ nf i ≠ 0), f i
      ≤ BX * ∑ i ∈ s.filter (fun i => zf i = 0 ∧ nf i ≠ 0), w i * |FY i| := by
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    obtain ⟨his, hz, -⟩ := by simpa only [mem_filter] using hi
    have a1 := hBX i his hz
    have := hw i his
    simp only [f]
    calc w i * |FX i| * |FY i| ≤ w i * BX * |FY i| := by gcongr
      _ = _ := by ring
  have h3 : ∑ i ∈ s.filter (fun i => zf i ≠ 0 ∧ nf i = 0), f i
      ≤ BY * ∑ i ∈ s.filter (fun i => zf i ≠ 0 ∧ nf i = 0), w i * |FX i| := by
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    obtain ⟨his, -, hn⟩ := by simpa only [mem_filter] using hi
    have a2 := hBY i his hn
    have := hw i his
    simp only [f]
    calc w i * |FX i| * |FY i| ≤ w i * |FX i| * BY := by gcongr
      _ = _ := by ring
  have h4 : ∑ i ∈ s.filter (fun i => zf i ≠ 0 ∧ nf i ≠ 0), f i
      ≤ Real.sqrt (∑ i ∈ s.filter (fun i => zf i ≠ 0 ∧ nf i ≠ 0), w i * FX i ^ 2) *
          Real.sqrt (∑ i ∈ s.filter (fun i => zf i ≠ 0 ∧ nf i ≠ 0), w i * FY i ^ 2) := by
    set s4 := s.filter (fun i => zf i ≠ 0 ∧ nf i ≠ 0)
    have hw4 : ∀ i ∈ s4, 0 ≤ w i := fun i hi => hw i (mem_filter.1 hi).1
    have hc := b3_cauchy s4 w FX FY hw4
    have h0 : 0 ≤ ∑ i ∈ s4, f i := sum_nonneg fun i hi => by
      have := hw4 i hi; simp only [f]; positivity
    have hX0 : 0 ≤ ∑ i ∈ s4, w i * FX i ^ 2 := sum_nonneg fun i hi => by
      have := hw4 i hi; positivity
    have hY0 : 0 ≤ ∑ i ∈ s4, w i * FY i ^ 2 := sum_nonneg fun i hi => by
      have := hw4 i hi; positivity
    rw [← Real.sqrt_mul hX0]
    exact (Real.le_sqrt h0 (mul_nonneg hX0 hY0)).2 hc
  linarith

/-- **The normalizations of the zero lifts** (ll. 2224–2228): with `H = N/Q²`, `L = A/(gH)`,
`g ≥ 1`, `W = Q/L`: `(L²/A⁴) A² = (gH)^{-2} ≤ (Q²/N)² = N^{4θ−2}` (the lift `(0,0)`), and
`(L²/A⁴) · A · W · (A²/Q) = L/A = 1/(gH) ≤ Q²/N = N^{2θ−1}` (the lift `z = 0, n ≠ 0`: `A` the trivial
bound for `S_X`, `W · A²/Q` turning `Σ_n |S_Y|` into `E_n R_Y`). -/
theorem zero_lift_arith (A N Q g H L W : ℝ) (hA : 0 < A) (hN : 0 < N) (hQ : 0 < Q) (hg : 1 ≤ g)
    (hH : H = N / Q ^ 2) (hL : L = A / (g * H)) (hW : W = Q / L) :
    L ^ 2 / A ^ 4 * A ^ 2 = (g * H)⁻¹ ^ 2 ∧ (g * H)⁻¹ ^ 2 ≤ (Q ^ 2 / N) ^ 2 ∧
      L ^ 2 / A ^ 4 * A * (W * (A ^ 2 / Q)) = (g * H)⁻¹ ∧ (g * H)⁻¹ ≤ Q ^ 2 / N := by
  have hHp : 0 < H := by rw [hH]; positivity
  have hg0 : 0 < g := by linarith
  have hLp : 0 < L := by rw [hL]; positivity
  have hle : (g * H)⁻¹ ≤ Q ^ 2 / N := by
    rw [hH, inv_le_comm₀ (by positivity) (by positivity), inv_div]
    calc N / Q ^ 2 = 1 * (N / Q ^ 2) := (one_mul _).symm
      _ ≤ g * (N / Q ^ 2) := by gcongr
  refine ⟨?_, ?_, ?_, hle⟩
  · rw [hL]; field_simp
  · exact pow_le_pow_left₀ (by positivity) hle 2
  · rw [hW, hL]; field_simp

#print axioms zeroMode_corr
#print axioms zeroMode_norm
#print axioms zeroMode_sample
#print axioms sum_gcd_lifts_le
#print axioms Vh_weil
#print axioms Vh_nohit
#print axioms fourth_by_cond
#print axioms fourth_medium
#print axioms fourth_large
#print axioms fourth_all
#print axioms fourth_small
#print axioms bad_pairs_card
#print axioms zeroMode_00
#print axioms zeroMode_lifts_all
#print axioms zeroMode_lifts_split
#print axioms zeroMode_avg
#print axioms b16_zeroMode_X
#print axioms b16_zeroMode_Y
#print axioms zeroMode_gcd_reduce
#print axioms four_loci
#print axioms zero_lift_arith

end B16

end DigitSums.H1.RedM
