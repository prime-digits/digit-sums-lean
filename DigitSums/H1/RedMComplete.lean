import Mathlib
import DigitSums.H1.RedMDefs
import DigitSums.H1.IntervalFourier
import DigitSums.H1.RecurrenceLinear

/-!
# Completion of incomplete Kloosterman sums from Weil's bound

Source: `/tmp/final/P1.tex`, proof of `prop:both`, zero Fourier mode, ll. 2188–2189:
"completion on modulus `d` with the unit inverse coefficient gives `|V_h| ≺ √Q` by the classical
Kloosterman bound. … each completion costing `≺ √d (1 + A/(l'd))`", and l. 2192: "Completion
gives `|V_h| ≺ √d + A/√d`".

`incomplete_kloosterman`: from `WeilKloosterman`, for `d ≥ 1`, `(h, d) = 1`, any real `β` and
any integer interval `[M₁, M₂]`,
`|Σ_{M₁ ≤ x ≤ M₂, (x,d)=1} e(h x̄/d) e(βx)| ≤ τ(d) ((M₂ + 1 - M₁)/√d + 2√d (1 + log d))`.
This is the text's `≺ √d (1 + A/d)` with explicit constants.

Proof: expand the `d`-periodic function `1_{(x,d)=1} e(h x̄/d)` in additive characters; its
`k`-th coefficient is `d⁻¹ S(-k, h; d)`, of size `≤ τ(d)/√d` by Weil (`(k, h, d) = 1`); sum the
geometric series `Σ_x e((β + k/d)x)` and use the spacing of `β + k/d` (`sum_cap_le`).

Rigor: proved in Lean from hypothesis `WeilKloosterman`.
-/

open Finset
open scoped BigOperators

noncomputable section

namespace DigitSums.H1.RedM

namespace CompleteAux

lemma e_add (x y : ℝ) : Spec.e (x + y) = Spec.e x * Spec.e y :=
  IntervalFourier_aux_e_add x y

lemma norm_e (y : ℝ) : ‖Spec.e y‖ = 1 := IntervalFourierAux.norm_e y

lemma dnint_add_int (x : ℝ) (n : ℤ) : Spec.dnint (x + n) = Spec.dnint x := by
  apply le_antisymm
  · refine (RecurrenceLinearAux.dnint_le_abs_sub _ (round x + n)).trans (le_of_eq ?_)
    unfold Spec.dnint; congr 1; push_cast; ring
  · refine (RecurrenceLinearAux.dnint_le_abs_sub _ (round (x + n) - n)).trans (le_of_eq ?_)
    unfold Spec.dnint; congr 1; push_cast; ring

lemma dnint_neg (x : ℝ) : Spec.dnint (-x) = Spec.dnint x := by
  unfold Spec.dnint
  apply le_antisymm
  · have h := round_le (-x) (-(round x))
    refine h.trans (le_of_eq ?_)
    push_cast
    rw [show -x - -(round x : ℝ) = -(x - round x) by ring, abs_neg]
  · have h := round_le x (-(round (-x)))
    refine h.trans (le_of_eq ?_)
    push_cast
    rw [show x - -(round (-x) : ℝ) = -(-x - round (-x)) by ring, abs_neg]

/-- `capInv X y = X` if `y = 0`, else `min X (1/(2y))`: the bound for a geometric sum of length
`X` with ratio at distance `y` from the integers. -/
def capInv (X y : ℝ) : ℝ := if y = 0 then X else min X (1 / (2 * y))

lemma capInv_le_X (X y : ℝ) : capInv X y ≤ X := by
  unfold capInv; split_ifs
  · exact le_rfl
  · exact min_le_left _ _

lemma capInv_nonneg (X y : ℝ) (hX : 0 ≤ X) (hy : 0 ≤ y) : 0 ≤ capInv X y := by
  unfold capInv; split_ifs
  · exact hX
  · exact le_min hX (by positivity)

lemma capInv_le_inv (X y : ℝ) (hy : 0 < y) : capInv X y ≤ 1 / (2 * y) := by
  unfold capInv; rw [if_neg hy.ne']; exact min_le_right _ _

/-- Geometric sum over `[M₁, M₂]`. -/
lemma geom_cap (M1 M2 : ℕ) (γ : ℝ) :
    ‖∑ x ∈ Finset.Icc M1 M2, Spec.e (x * γ)‖ ≤ capInv ((M2 + 1 - M1 : ℕ) : ℝ) (Spec.dnint γ) := by
  have htriv : ‖∑ x ∈ Finset.Icc M1 M2, Spec.e (x * γ)‖ ≤ ((M2 + 1 - M1 : ℕ) : ℝ) := by
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    simp [norm_e, Nat.card_Icc]
  unfold capInv
  split_ifs with h0
  · exact htriv
  · refine le_min htriv ?_
    have hI : Finset.Icc M1 M2 = Finset.Ico M1 (M2 + 1) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
    rw [hI]
    exact IntervalFourierAux.geom_dnint M1 (M2 + 1) γ h0

/-- **Spacing sum.** For `d ≥ 1`, real `β` and `X ≥ 0`:
`Σ_{0 ≤ k < d} capInv X ‖β + k/d‖ ≤ X + 2d(1 + log d)`. -/
lemma sum_cap_le (d : ℕ) (hd : 1 ≤ d) (β X : ℝ) (_hX : 0 ≤ X) :
    ∑ k ∈ Finset.range d, capInv X (Spec.dnint (β + k / d))
      ≤ X + 2 * d * (1 + Real.log d) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hdZ : (0 : ℤ) < d := by exact_mod_cast hd
  set t := β * d with ht
  set r := round t with hr
  set k0z : ℤ := (-r) % d with hk0z
  have hk0z0 : 0 ≤ k0z := Int.emod_nonneg _ hdZ.ne'
  have hk0zd : k0z < d := Int.emod_lt_of_pos _ hdZ
  obtain ⟨k0, hk0cast⟩ : ∃ k0 : ℕ, (k0 : ℤ) = k0z := ⟨k0z.toNat, Int.toNat_of_nonneg hk0z0⟩
  have hk0d : k0 < d := by omega
  -- ‖γ_{k0}‖ ≤ 1/(2d)
  have hγ0 : Spec.dnint (β + k0 / d) ≤ 1 / (2 * d) := by
    have hdecomp : k0z = -r - d * ((-r) / d) := by
      rw [hk0z]; have := Int.emod_add_mul_ediv (-r) d; linarith
    have hval : β + (k0 : ℝ) / d = (t - r) / d + ((-((-r) / d) : ℤ) : ℝ) := by
      have : (k0 : ℝ) = (k0z : ℝ) := by exact_mod_cast hk0cast
      rw [this, hdecomp, ht]; push_cast; field_simp; ring
    rw [hval, dnint_add_int]
    refine (RecurrenceLinearAux.dnint_le_abs_sub _ 0).trans ?_
    rw [Int.cast_zero, sub_zero, abs_div, abs_of_pos hdR]
    have := abs_sub_round t
    rw [div_le_div_iff₀ hdR (by positivity)]
    nlinarith
  -- for k ≠ k0, with j = (k + d - k0) % d:
  have hfar : ∀ k ∈ Finset.range d, k ≠ k0 →
      capInv X (Spec.dnint (β + k / d))
        ≤ (d : ℝ) / (min ((k + d - k0) % d) (d - (k + d - k0) % d) : ℕ) := by
    intro k hk hne
    rw [Finset.mem_range] at hk
    set j := (k + d - k0) % d with hj
    have hj1 : 1 ≤ j := by
      rw [hj]
      by_contra h0
      push_neg at h0
      have h0' : (k + d - k0) % d = 0 := by omega
      have := Nat.mod_add_div (k + d - k0) d
      rw [h0'] at this
      -- k + d - k0 = d * m with 0 < k + d - k0 < 2d, so m = 1, k = k0
      have hm : (k + d - k0) / d = 0 ∨ (k + d - k0) / d = 1 := by
        have h1 : (k + d - k0) / d < 2 := by
          rw [Nat.div_lt_iff_lt_mul (by omega)]; omega
        exact Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp h1)
      rcases hm with hm | hm <;> rw [hm] at this <;> omega
    have hjd : j < d := Nat.mod_lt _ (by omega)
    have hmin1 : 1 ≤ min j (d - j) := le_min hj1 (by omega)
    have hminR : (1 : ℝ) ≤ ((min j (d - j) : ℕ) : ℝ) := by exact_mod_cast hmin1
    -- (k - k0)/d = j/d + integer
    set m := (k + d - k0) / d with hmdef
    have hkj : ((k : ℝ) - k0) / d = (j : ℝ) / d + (((m : ℤ) - 1 : ℤ) : ℝ) := by
      have h1 := Nat.mod_add_div (k + d - k0) d
      have h2 : ((k + d - k0 : ℕ) : ℝ) = (k : ℝ) + d - k0 := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      have h3 : ((k + d - k0 : ℕ) : ℝ) = (j : ℝ) + d * (m : ℝ) := by
        rw [hj, hmdef]; exact_mod_cast h1.symm
      push_cast
      field_simp
      linarith
    have hlb : ((min j (d - j) : ℕ) : ℝ) / d ≤ Spec.dnint (((k : ℝ) - k0) / d) := by
      rw [hkj, dnint_add_int, ← dnint_neg]
      exact IntervalFourierAux.dnint_lb d j hj1 hjd
    have htri : Spec.dnint (((k : ℝ) - k0) / d)
        ≤ Spec.dnint (β + k / d) + Spec.dnint (β + k0 / d) := by
      have := RecurrenceLinearAux.dnint_sub_le (β + k / d) (β + k0 / d)
      rwa [show β + (k : ℝ) / d - (β + k0 / d) = ((k : ℝ) - k0) / d by ring] at this
    have hpos : ((min j (d - j) : ℕ) : ℝ) / (2 * d) ≤ Spec.dnint (β + k / d) := by
      have : ((min j (d - j) : ℕ) : ℝ) / d - 1 / (2 * d)
          ≥ ((min j (d - j) : ℕ) : ℝ) / (2 * d) := by
        have e : ((min j (d - j) : ℕ) : ℝ) / d - 1 / (2 * d) - ((min j (d - j) : ℕ) : ℝ) / (2 * d)
            = (((min j (d - j) : ℕ) : ℝ) - 1) / (2 * d) := by field_simp; ring
        have : 0 ≤ (((min j (d - j) : ℕ) : ℝ) - 1) / (2 * d) :=
          div_nonneg (by linarith) (by positivity)
        linarith
      linarith
    have hpos' : 0 < Spec.dnint (β + k / d) := lt_of_lt_of_le (by positivity) hpos
    refine (capInv_le_inv X _ hpos').trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    rw [div_le_iff₀ (by positivity)] at hpos
    nlinarith
  -- split off k0 and reindex the rest by j
  rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hk0d)]
  have hrest : ∑ k ∈ (Finset.range d).erase k0, capInv X (Spec.dnint (β + k / d))
      ≤ ∑ j ∈ Finset.Ico 1 d, (d : ℝ) / (min j (d - j) : ℕ) := by
    refine le_trans (Finset.sum_le_sum (fun k hk => hfar k (Finset.mem_of_mem_erase hk)
      (Finset.ne_of_mem_erase hk))) (le_of_eq ?_)
    refine Finset.sum_nbij' (fun k => (k + d - k0) % d) (fun j => (j + k0) % d) ?_ ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_erase, Finset.mem_range] at hk
      simp only [Finset.mem_Ico]
      refine ⟨?_, Nat.mod_lt _ (by omega)⟩
      by_contra h0
      push_neg at h0
      have h0' : (k + d - k0) % d = 0 := by omega
      have := Nat.mod_add_div (k + d - k0) d
      rw [h0'] at this
      have hm : (k + d - k0) / d = 0 ∨ (k + d - k0) / d = 1 := by
        have h1 : (k + d - k0) / d < 2 := by
          rw [Nat.div_lt_iff_lt_mul (by omega)]; omega
        exact Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp h1)
      rcases hm with hm | hm <;> rw [hm] at this <;> omega
    · intro j hj
      simp only [Finset.mem_Ico] at hj
      simp only [Finset.mem_erase, Finset.mem_range]
      refine ⟨?_, Nat.mod_lt _ (by omega)⟩
      intro h
      have := Nat.mod_add_div (j + k0) d
      rw [h] at this
      have hm : (j + k0) / d = 0 ∨ (j + k0) / d = 1 := by
        have : (j + k0) / d < 2 := by rw [Nat.div_lt_iff_lt_mul (by omega)]; omega
        exact Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp this)
      rcases hm with hm | hm <;> rw [hm] at this <;> omega
    · intro k hk
      simp only [Finset.mem_erase, Finset.mem_range] at hk
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.sub_add_cancel (by omega),
        Nat.add_mod, Nat.mod_self, add_zero, Nat.mod_mod, Nat.mod_eq_of_lt hk.2]
    · intro j hj
      simp only [Finset.mem_Ico] at hj
      have hjd : j < d := hj.2
      rcases Nat.lt_or_ge (j + k0) d with h | h
      · rw [Nat.mod_eq_of_lt h]
        rw [show j + k0 + d - k0 = j + d by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hjd]
      · have e1 : (j + k0) % d = j + k0 - d := by
          rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
        rw [e1, show j + k0 - d + d - k0 = j by omega, Nat.mod_eq_of_lt hjd]
    · intro k hk; rfl
  have hharm : ∑ j ∈ Finset.Ico 1 d, (d : ℝ) / (min j (d - j) : ℕ) ≤ 2 * d * (1 + Real.log d) := by
    rcases Nat.lt_or_ge d 2 with h2 | h2
    · have : d = 1 := by omega
      subst this; simp
    · have h := IntervalFourierAux.sum_min_le d h2
      have e : ∑ j ∈ Finset.Ico 1 d, (d : ℝ) / (min j (d - j) : ℕ)
          = 2 * d * ∑ j ∈ Finset.Ico 1 d, 1 / (2 * (min j (d - j) : ℕ) : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        by_cases hz : ((min j (d - j) : ℕ) : ℝ) = 0
        · rw [hz]; simp
        · field_simp
      rw [e]
      exact mul_le_mul_of_nonneg_left h (by positivity)
  have hk0X := capInv_le_X X (Spec.dnint (β + k0 / d))
  linarith

/-- Fourier expansion of a `d`-periodic function on `ℕ`. -/
lemma periodic_expand (d : ℕ) (hd : 1 ≤ d) (g : ℕ → ℂ) (hg : ∀ x, g x = g (x % d)) (x : ℕ) :
    g x = ∑ k ∈ Finset.range d,
      ((1 / (d : ℂ)) * ∑ y ∈ Finset.range d, g y * Spec.e (-((k : ℝ) * y / d)))
        * Spec.e ((k : ℝ) * x / d) := by
  have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have step : ∀ k ∈ Finset.range d,
      ((1 / (d : ℂ)) * ∑ y ∈ Finset.range d, g y * Spec.e (-((k : ℝ) * y / d)))
        * Spec.e ((k : ℝ) * x / d)
      = (1 / (d : ℂ)) * ∑ y ∈ Finset.range d, g y * Spec.e ((k : ℝ) * ((x : ℤ) - (y : ℤ) : ℤ) / d) := by
    intro k _
    rw [mul_assoc, Finset.sum_mul]
    refine congrArg ((1 / (d : ℂ)) * ·) (Finset.sum_congr rfl (fun y _ => ?_))
    rw [mul_assoc, ← e_add]
    congr 2; push_cast; ring
  rw [Finset.sum_congr rfl step, ← Finset.mul_sum, Finset.sum_comm]
  simp_rw [← Finset.mul_sum, IntervalFourier_aux_sum d hd]
  have huniq : ∀ y ∈ Finset.range d, ((d : ℤ) ∣ (x : ℤ) - (y : ℤ) ↔ y = x % d) := by
    intro y hy
    rw [Finset.mem_range] at hy
    constructor
    · intro h
      have h1 : (y : ℤ) ≡ x [ZMOD d] := (Int.modEq_iff_dvd).mpr h
      have h2 : y ≡ x [MOD d] := Int.natCast_modEq_iff.mp h1
      rw [Nat.ModEq, Nat.mod_eq_of_lt hy] at h2
      exact h2
    · intro h
      rw [h]
      have : (x % d : ℕ) ≡ x [MOD d] := Nat.mod_modEq x d
      have h1 : ((x % d : ℕ) : ℤ) ≡ x [ZMOD d] := Int.natCast_modEq_iff.mpr this
      exact (Int.modEq_iff_dvd).mp h1
  rw [Finset.sum_congr rfl (fun y hy => by
    rw [show (if (d : ℤ) ∣ (x : ℤ) - (y : ℤ) then (d : ℂ) else 0)
        = (if y = x % d then (d : ℂ) else 0) from by
      by_cases h : y = x % d
      · rw [if_pos ((huniq y hy).mpr h), if_pos h]
      · rw [if_neg (fun h' => h ((huniq y hy).mp h')), if_neg h]])]
  simp only [mul_ite, mul_zero]
  rw [Finset.sum_ite_eq' (Finset.range d) (x % d) (fun y => g y * (d : ℂ)),
    if_pos (Finset.mem_range.mpr (Nat.mod_lt _ (by omega)))]
  rw [← hg x]; field_simp

end CompleteAux

open CompleteAux

/-- The `d`-periodic weight `1_{(x,d)=1} e(h x̄/d)`. -/
def klWeight (d : ℕ) (h : ℤ) (x : ℕ) : ℂ :=
  if Nat.Coprime x d then Spec.e (((h * (((x : ZMod d)⁻¹).val : ℤ) : ℤ) : ℝ) / d) else 0

lemma klWeight_mod (d : ℕ) (h : ℤ) (x : ℕ) : klWeight d h x = klWeight d h (x % d) := by
  unfold klWeight
  have hc : Nat.Coprime x d ↔ Nat.Coprime (x % d) d := by
    rw [Nat.Coprime, Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec]
  have hz : ((x % d : ℕ) : ZMod d) = (x : ZMod d) := ZMod.natCast_mod x d
  simp only [hc, hz]

/-- The Fourier coefficient of `klWeight` is a Kloosterman sum. -/
lemma klWeight_coeff (d : ℕ) (h : ℤ) (k : ℕ) :
    ∑ y ∈ Finset.range d, klWeight d h y * Spec.e (-((k : ℝ) * y / d))
      = kloosterman (-(k : ℤ)) h d := by
  unfold kloosterman klWeight
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range d) (fun y => Nat.Coprime y d)]
  have h0 : ∑ y ∈ (Finset.range d).filter (fun y => ¬ Nat.Coprime y d),
      (if Nat.Coprime y d then Spec.e (((h * (((y : ZMod d)⁻¹).val : ℤ) : ℤ) : ℝ) / d) else 0)
        * Spec.e (-((k : ℝ) * y / d)) = 0 := by
    apply Finset.sum_eq_zero; intro y hy
    simp only [Finset.mem_filter] at hy
    simp [hy.2]
  rw [h0, add_zero]
  refine Finset.sum_congr rfl (fun y hy => ?_)
  simp only [Finset.mem_filter] at hy
  rw [if_pos hy.2, ← e_add]
  congr 1; push_cast; ring

/-- **Incomplete Kloosterman sums** (`prop:both`, ll. 2188–2192). Assume `WeilKloosterman`.
For `d ≥ 1`, `(h, d) = 1`, real `β` and `M₁ ≤ M₂ + 1`:
`|Σ_{M₁≤x≤M₂, (x,d)=1} e(h x̄/d) e(βx)| ≤ τ(d) ((M₂+1-M₁)/√d + 2√d(1 + log d))`.

Rigor: proved in Lean from hypothesis `WeilKloosterman`. -/
theorem incomplete_kloosterman (hW : WeilKloosterman) (d : ℕ) (hd : 1 ≤ d) (h : ℤ)
    (hh : Int.gcd h d = 1) (β : ℝ) (M1 M2 : ℕ) :
    ‖∑ x ∈ Finset.Icc M1 M2, klWeight d h x * Spec.e (β * x)‖
      ≤ ((Nat.divisors d).card : ℝ) *
        (((M2 + 1 - M1 : ℕ) : ℝ) / Real.sqrt d + 2 * Real.sqrt d * (1 + Real.log d)) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hsq : 0 < Real.sqrt d := Real.sqrt_pos.mpr hdR
  set X : ℝ := ((M2 + 1 - M1 : ℕ) : ℝ) with hX
  set τ : ℝ := ((Nat.divisors d).card : ℝ) with hτ
  set c : ℕ → ℂ := fun k => (1 / (d : ℂ)) * ∑ y ∈ Finset.range d,
    klWeight d h y * Spec.e (-((k : ℝ) * y / d)) with hc
  -- coefficient bound
  have hcoef : ∀ k, ‖c k‖ ≤ τ / Real.sqrt d := by
    intro k
    simp only [hc, klWeight_coeff, norm_mul]
    have hW' := hW (-(k : ℤ)) h d hd
    have hg : Nat.gcd (Int.gcd (-(k : ℤ)) h) d = 1 := by
      have h1 : Int.gcd (-(k : ℤ)) h ∣ h.natAbs := by
        simpa using Int.natAbs_dvd_natAbs.mpr (Int.gcd_dvd_right (-(k : ℤ)) h)
      have h2 : Nat.Coprime h.natAbs d := by
        rw [Nat.Coprime]; rw [Int.gcd] at hh; simpa using hh
      exact Nat.Coprime.coprime_dvd_left h1 h2
    rw [hg] at hW'
    simp only [Nat.cast_one, Real.sqrt_one, mul_one] at hW'
    have hnd : ‖(1 / (d : ℂ))‖ = 1 / (d : ℝ) := by simp [norm_div]
    rw [hnd]
    calc 1 / (d : ℝ) * ‖kloosterman (-(k : ℤ)) h d‖ ≤ 1 / (d : ℝ) * (τ * Real.sqrt d) := by
          gcongr
      _ = τ / Real.sqrt d := by
          rw [show (1 / (d : ℝ)) * (τ * Real.sqrt d) = τ * Real.sqrt d / (Real.sqrt d * Real.sqrt d)
            by rw [Real.mul_self_sqrt hdR.le]; ring]
          field_simp
  -- expand and bound
  have hexp : ∑ x ∈ Finset.Icc M1 M2, klWeight d h x * Spec.e (β * x)
      = ∑ k ∈ Finset.range d, c k * ∑ x ∈ Finset.Icc M1 M2, Spec.e (x * (β + k / d)) := by
    have : ∀ x ∈ Finset.Icc M1 M2, klWeight d h x * Spec.e (β * x)
        = ∑ k ∈ Finset.range d, c k * Spec.e (x * (β + k / d)) := by
      intro x _
      rw [periodic_expand d hd (klWeight d h) (klWeight_mod d h) x, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [mul_assoc, ← e_add]
      congr 2; ring
    rw [Finset.sum_congr rfl this, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Finset.mul_sum]
  rw [hexp]
  calc ‖∑ k ∈ Finset.range d, c k * ∑ x ∈ Finset.Icc M1 M2, Spec.e (x * (β + k / d))‖
      ≤ ∑ k ∈ Finset.range d, ‖c k‖ * ‖∑ x ∈ Finset.Icc M1 M2, Spec.e (x * (β + k / d))‖ := by
        refine (norm_sum_le _ _).trans (le_of_eq ?_)
        refine Finset.sum_congr rfl (fun k _ => norm_mul _ _)
    _ ≤ ∑ k ∈ Finset.range d, (τ / Real.sqrt d) * capInv X (Spec.dnint (β + k / d)) := by
        refine Finset.sum_le_sum (fun k _ => ?_)
        exact mul_le_mul (hcoef k) (geom_cap M1 M2 _) (norm_nonneg _) (by positivity)
    _ = (τ / Real.sqrt d) * ∑ k ∈ Finset.range d, capInv X (Spec.dnint (β + k / d)) := by
        rw [Finset.mul_sum]
    _ ≤ (τ / Real.sqrt d) * (X + 2 * d * (1 + Real.log d)) := by
        gcongr
        exact sum_cap_le d hd β X (by positivity)
    _ = τ * (X / Real.sqrt d + 2 * Real.sqrt d * (1 + Real.log d)) := by
        set L := 1 + Real.log d
        rw [show 2 * (d : ℝ) * L = 2 * (Real.sqrt d * Real.sqrt d) * L
          by rw [Real.mul_self_sqrt hdR.le]]
        field_simp

end DigitSums.H1.RedM
