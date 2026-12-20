import Mathlib
import DigitSums.H1.P1B1.TermFullAddExp

/-!
# prop:term-full Step 2: Gauss sums of `χ*` inside `𝒫_{1<q*≤Q1}(Λ_I f)` (Duet E, thread b1blk, 20 Dec 2026)

Paper 1 (v4.2, prop:term-full Step 2): "expanding `1_{(v,q♭)=1}` plus Gauss sums of `χ*` in
`𝒫_{1<q*≤Q1}(Λ_I f)` produces reduced denominators `1 < w ≤ 4QA`". The character part of a Type I box
is `∑_v G(uv) χ*(v)` with `χ*` primitive mod `N = q*`. Here:

* `char_mul_gaussSum`: `χ(n) τ(χ⁻¹) = ∑_{c mod N} χ⁻¹(c) e(nc/N)` (Mathlib's
  `gaussSum_mulShift_of_isPrimitive` for `χ⁻¹`);
* `norm_char_sum_le`: `‖∑_{v∈S} F(v) χ(v)‖ ≤ N^{-1/2} ∑_{c ∈ (ℤ/N)^×} ‖∑_{v∈S} F(v) e(c v/N)‖`
  (`|τ(χ⁻¹)| = √N`, Mathlib's `norm_gaussSum_stdAddChar`);
* `sum_mul_dvd_expand`: `∑_{v<X} H(uv) = u⁻¹ ∑_{j<u} ∑_{m<uX} H(m) e(jm/u)` (`1_{u|m}` additively);
* `typeI_add_expand` (one frequency) and `typeI_char_gauss`: `‖∑_{v<X} G(uv) χ(v)‖ ≤ N^{-1/2} u⁻¹ ∑_{c unit} ∑_{j<u} ‖∑_{m<uX} G(m) e(m (jN+c)/(uN))‖`;
* `gauss_den_dvd`: for `(c, N) = 1` the reduced denominator `uN / gcd(jN + c, uN)` of these
  frequencies is a multiple of `N = q*`, so it is `> 1` and divides `u q*` (`≤ A Q1`).
* `coprime_sum_moebius`: `∑_{v∈S, (v,r)=1} F(v) = ∑_{e | r} μ(e) ∑_{v∈S, e|v} F(v)` (the
  `1_{(v,q♭)=1}` expansion).

No `sorry`, no `axiom`, no `native_decide`.
-/

namespace DigitSums.H1.P1B1.TermFullGauss

open Finset
open scoped BigOperators
open DigitSums.H1.EndBlock DigitSums.H1.P1B1.TermFullAddExp

variable {N : ℕ} [NeZero N]

/-- Gauss-sum expansion of a primitive character. -/
theorem char_mul_gaussSum {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive) (n : ℕ) :
    χ (n : ZMod N) * gaussSum χ⁻¹ ZMod.stdAddChar =
      ∑ c : ZMod N, χ⁻¹ c * ZMod.stdAddChar ((n : ZMod N) * c) := by
  have h := gaussSum_mulShift_of_isPrimitive ZMod.stdAddChar hχ.inv (n : ZMod N)
  rw [inv_inv] at h
  rw [← h, gaussSum]
  rfl

lemma stdAddChar_natCast_mul (n : ℕ) (c : ZMod N) :
    ZMod.stdAddChar ((n : ZMod N) * c) = ee (((n * c.val : ℕ) : ℝ) / N) := by
  have : (n : ZMod N) * c = ((n * c.val : ℕ) : ZMod N) := by
    push_cast; rw [ZMod.natCast_zmod_val]
  rw [this, ZMod.stdAddChar_apply, ZMod.toCircle_natCast]
  unfold ee
  congr 1
  push_cast
  ring

/-- **Multiplicative to additive characters.** -/
theorem norm_char_sum_le {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive) (S : Finset ℕ)
    (F : ℕ → ℂ) [DecidablePred (fun c : ZMod N => IsUnit c)] :
    ‖∑ v ∈ S, F v * χ (v : ZMod N)‖ ≤
      (Real.sqrt N)⁻¹ * ∑ c ∈ (univ : Finset (ZMod N)).filter (fun c => IsUnit c),
        ‖∑ v ∈ S, F v * ee (((v * c.val : ℕ) : ℝ) / N)‖ := by
  have hN : (0 : ℝ) < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N))
  have hτ : ‖gaussSum χ⁻¹ ZMod.stdAddChar‖ = Real.sqrt N :=
    DirichletCharacter.norm_gaussSum_stdAddChar hχ.inv
  have hexp : (∑ v ∈ S, F v * χ (v : ZMod N)) * gaussSum χ⁻¹ ZMod.stdAddChar =
      ∑ c : ZMod N, χ⁻¹ c * ∑ v ∈ S, F v * ee (((v * c.val : ℕ) : ℝ) / N) := by
    rw [sum_mul]
    simp_rw [mul_assoc, char_mul_gaussSum hχ, mul_sum, stdAddChar_natCast_mul]
    rw [sum_comm]
    refine sum_congr rfl fun c _ => sum_congr rfl fun v _ => by ring
  have hle : ‖∑ c : ZMod N, χ⁻¹ c * ∑ v ∈ S, F v * ee (((v * c.val : ℕ) : ℝ) / N)‖ ≤
      ∑ c ∈ (univ : Finset (ZMod N)).filter (fun c => IsUnit c),
        ‖∑ v ∈ S, F v * ee (((v * c.val : ℕ) : ℝ) / N)‖ := by
    refine (norm_sum_le _ _).trans ?_
    rw [← sum_filter_add_sum_filter_not univ (fun c : ZMod N => IsUnit c)]
    have h0 : ∑ c ∈ (univ : Finset (ZMod N)).filter (fun c => ¬ IsUnit c),
        ‖χ⁻¹ c * ∑ v ∈ S, F v * ee (((v * c.val : ℕ) : ℝ) / N)‖ = 0 := by
      refine sum_eq_zero fun c hc => ?_
      rw [MulChar.map_nonunit _ (mem_filter.1 hc).2, zero_mul, norm_zero]
    rw [h0, add_zero]
    refine sum_le_sum fun c _ => ?_
    rw [norm_mul]
    calc ‖χ⁻¹ c‖ * _ ≤ 1 * _ := mul_le_mul_of_nonneg_right (DirichletCharacter.norm_le_one _ _)
          (norm_nonneg _)
      _ = _ := one_mul _
  have key : ‖∑ v ∈ S, F v * χ (v : ZMod N)‖ * Real.sqrt N ≤
      ∑ c ∈ (univ : Finset (ZMod N)).filter (fun c => IsUnit c),
        ‖∑ v ∈ S, F v * ee (((v * c.val : ℕ) : ℝ) / N)‖ := by
    rw [← hτ, ← norm_mul, hexp]; exact hle
  rw [inv_mul_eq_div, le_div_iff₀ hN]
  exact key

/-- `∑_{v<X} H(uv) = u⁻¹ ∑_{j<u} ∑_{m<uX} H(m) e(jm/u)`. -/
theorem sum_mul_dvd_expand {u : ℕ} (hu : 1 ≤ u) (X : ℕ) (H : ℕ → ℂ) :
    ∑ v ∈ range X, H (u * v) =
      (1 / (u : ℂ)) * ∑ j ∈ range u, ∑ m ∈ range (u * X), H m * ee ((j : ℝ) / u * m) := by
  have hu' : 0 < u := by omega
  have hre : ∑ v ∈ range X, H (u * v) =
      ∑ m ∈ (range (u * X)).filter (fun m => m % u = 0 % u), H m := by
    refine Finset.sum_nbij' (fun v => u * v) (fun m => m / u) ?_ ?_ ?_ ?_ ?_
    · intro v hv
      refine mem_filter.2 ⟨mem_range.2 (Nat.mul_lt_mul_of_pos_left (mem_range.1 hv) hu'), ?_⟩
      rw [Nat.mul_mod_right, Nat.zero_mod]
    · intro m hm
      exact mem_range.2 ((Nat.div_lt_iff_lt_mul hu').2 (by rw [mul_comm]; exact mem_range.1 (mem_filter.1 hm).1))
    · intro v _; exact Nat.mul_div_cancel_left v hu'
    · intro m hm
      have h2 := (mem_filter.1 hm).2
      rw [Nat.zero_mod] at h2
      exact Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h2)
    · intro v _; rfl
  rw [hre, sum_filter]
  have hpt : ∀ m, (if m % u = 0 % u then H m else 0) =
      (1 / (u : ℂ)) * ∑ j ∈ range u, H m * ee ((j : ℝ) / u * m) := by
    intro m
    have h1 : (if m % u = 0 % u then H m else 0) = (if m % u = 0 % u then (1 : ℂ) else 0) * H m := by
      split_ifs <;> simp
    rw [h1, orth_ee hu m 0, mul_assoc, sum_mul]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    simp only [Nat.cast_zero, sub_zero]
    ring
  rw [sum_congr rfl fun m _ => hpt m, ← mul_sum, sum_comm]

/-- One additive frequency `c/N` of a Type I box, after `1_{u|m}` is expanded. -/
theorem typeI_add_expand {u : ℕ} (hu : 1 ≤ u) (X : ℕ) (G : ℕ → ℂ) (N c : ℕ) (hN : N ≠ 0) :
    ‖∑ v ∈ range X, G (u * v) * ee (((v * c : ℕ) : ℝ) / N)‖ ≤
      (1 / (u : ℝ)) * ∑ j ∈ range u,
        ‖∑ m ∈ range (u * X), G m * ee ((m : ℝ) * (((j * N + c : ℕ) : ℝ) / (u * N)))‖ := by
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast hN
  have hu0 : (u : ℝ) ≠ 0 := by exact_mod_cast (show u ≠ 0 by omega)
  have h := sum_mul_dvd_expand hu X (fun m => G m * ee ((m : ℝ) * c / (u * N)))
  have hlhs : ∑ v ∈ range X, G (u * v) * ee (((v * c : ℕ) : ℝ) / N) =
      ∑ v ∈ range X, G (u * v) * ee (((u * v : ℕ) : ℝ) * c / (u * N)) := by
    refine sum_congr rfl fun v _ => ?_
    have e : ((v * c : ℕ) : ℝ) / N = ((u * v : ℕ) : ℝ) * c / (u * N) := by
      push_cast; field_simp
    rw [e]
  rw [hlhs, h, norm_mul, norm_div, norm_one, Complex.norm_natCast]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun j _ => ?_))
  refine congrArg norm (sum_congr rfl fun m _ => ?_)
  show G m * ee ((m : ℝ) * c / (u * N)) * ee ((j : ℝ) / u * m) = _
  rw [mul_assoc, ← ee_add]
  have e : (m : ℝ) * c / (u * N) + (j : ℝ) / u * m =
      (m : ℝ) * (((j * N + c : ℕ) : ℝ) / (u * N)) := by
    push_cast; field_simp; ring
  rw [e]

/-- **The character part of a Type I box through Gauss sums.** For `χ` primitive mod `N`:
`‖∑_{v<X} G(uv) χ(v)‖ ≤ N^{-1/2} u⁻¹ ∑_{c unit mod N} ∑_{j<u} ‖∑_{m<uX} G(m) e(m (jN + c)/(uN))‖`. -/
theorem typeI_char_gauss {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive) {u : ℕ} (hu : 1 ≤ u)
    (X : ℕ) (G : ℕ → ℂ) [DecidablePred (fun c : ZMod N => IsUnit c)] :
    ‖∑ v ∈ range X, G (u * v) * χ (v : ZMod N)‖ ≤
      (Real.sqrt N)⁻¹ * ((1 / (u : ℝ)) *
        ∑ c ∈ (univ : Finset (ZMod N)).filter (fun c => IsUnit c), ∑ j ∈ range u,
          ‖∑ m ∈ range (u * X), G m * ee ((m : ℝ) * (((j * N + c.val : ℕ) : ℝ) / (u * N)))‖) := by
  refine (norm_char_sum_le hχ (range X) (fun v => G (u * v))).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (Real.sqrt_nonneg _))
  rw [mul_sum]
  exact sum_le_sum fun c _ => typeI_add_expand hu X G N c.val (NeZero.ne N)

/-- The reduced denominator of `(jN + c)/(uN)`, `(c, N) = 1`, is a multiple of `N`. -/
theorem gauss_den_dvd {N u : ℕ} (j c : ℕ) (hc : Nat.Coprime c N) :
    N ∣ (u * N) / Nat.gcd (j * N + c) (u * N) := by
  set g := Nat.gcd (j * N + c) (u * N)
  have hgN : Nat.Coprime g N := by
    have h1 : Nat.Coprime (j * N + c) N := by
      rw [show j * N + c = c + j * N by ring]
      exact (Nat.coprime_add_mul_right_left c N j).2 hc
    exact Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_left _ _) h1
  have hgu : g ∣ u := (hgN.dvd_of_dvd_mul_right (Nat.gcd_dvd_right _ _))
  obtain ⟨k, hk⟩ := hgu
  rcases Nat.eq_zero_or_pos g with hg0 | hgpos
  · rw [hg0, Nat.div_zero]; exact dvd_zero N
  · refine ⟨k, ?_⟩
    rw [hk, show g * k * N = g * (k * N) by ring, Nat.mul_div_cancel_left _ hgpos]
    ring

/-- `1_{(v,r)=1}` by Möbius: `∑_{v∈S,(v,r)=1} F(v) = ∑_{e|r} μ(e) ∑_{v∈S, e|v} F(v)`. -/
theorem coprime_sum_moebius {r : ℕ} (hr : r ≠ 0) (S : Finset ℕ) (F : ℕ → ℂ) :
    ∑ v ∈ S.filter (fun v => Nat.Coprime v r), F v =
      ∑ e ∈ r.divisors, (ArithmeticFunction.moebius e : ℂ) *
        ∑ v ∈ S.filter (fun v => e ∣ v), F v := by
  have key : ∀ v, ∑ e ∈ r.divisors, (if e ∣ v then (ArithmeticFunction.moebius e : ℂ) else 0) =
      if Nat.Coprime v r then 1 else 0 := by
    intro v
    rw [← sum_filter]
    have hset : r.divisors.filter (fun e => e ∣ v) = (Nat.gcd v r).divisors := by
      ext e
      simp only [mem_filter, Nat.mem_divisors]
      constructor
      · rintro ⟨⟨her, _⟩, hev⟩
        exact ⟨Nat.dvd_gcd hev her, Nat.gcd_ne_zero_right hr⟩
      · rintro ⟨he, _⟩
        exact ⟨⟨he.trans (Nat.gcd_dvd_right _ _), hr⟩, he.trans (Nat.gcd_dvd_left _ _)⟩
    rw [hset]
    have h := congrArg (fun f : ArithmeticFunction ℤ => f (Nat.gcd v r))
      ArithmeticFunction.moebius_mul_coe_zeta
    simp only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
    have h' : ∑ e ∈ (Nat.gcd v r).divisors, (ArithmeticFunction.moebius e : ℂ) =
        ((if Nat.gcd v r = 1 then 1 else 0 : ℤ) : ℂ) := by
      rw [← h]; push_cast; rfl
    rw [h']
    unfold Nat.Coprime
    split_ifs <;> simp
  have hv : ∀ v, (if Nat.Coprime v r then F v else 0) =
      ∑ e ∈ r.divisors, (ArithmeticFunction.moebius e : ℂ) * (if e ∣ v then F v else 0) := by
    intro v
    have : ∀ e, (ArithmeticFunction.moebius e : ℂ) * (if e ∣ v then F v else 0) =
        (if e ∣ v then (ArithmeticFunction.moebius e : ℂ) else 0) * F v := fun e => by
      split_ifs <;> simp
    simp_rw [this]
    rw [← sum_mul, key v]
    split_ifs <;> simp
  rw [sum_filter, sum_congr rfl (fun v _ => hv v), sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [sum_filter, mul_sum]

end DigitSums.H1.P1B1.TermFullGauss

#print axioms DigitSums.H1.P1B1.TermFullGauss.char_mul_gaussSum
#print axioms DigitSums.H1.P1B1.TermFullGauss.norm_char_sum_le
#print axioms DigitSums.H1.P1B1.TermFullGauss.sum_mul_dvd_expand
#print axioms DigitSums.H1.P1B1.TermFullGauss.typeI_add_expand
#print axioms DigitSums.H1.P1B1.TermFullGauss.typeI_char_gauss
#print axioms DigitSums.H1.P1B1.TermFullGauss.gauss_den_dvd
#print axioms DigitSums.H1.P1B1.TermFullGauss.coprime_sum_moebius
