import Mathlib
import DigitSums.H1.RedMB4
import DigitSums.H1.RedMZeroLift
import DigitSums.H1.RedMDivSum

/-!
# B-12c: the gcd-`b_*` reduction, (B4) assembled, and the Cauchy step in (B3)

Source: `notes/duet/inputs-final-papers/v3.0/Paper1-v3.0.tex`, proof of `prop:both`:
* l. 2210: "If the multiplier has gcd `b_* ≺ 1` with the modulus (possible on the `Y` side),
  restrict to each such gcd, divide the congruence, lift and phase by `b_*`, and work with
  modulus `q₂/b_*`, lift `n/b_*` and unit multiplier `w b_{q₂}/b_*`. The original nonunit
  exclusions on the vertices are fixed independent of the multiplier, and the number of lifts
  is `≺ 1`. This proves the nonzero lift part on both sides."
* l. 2212: the zero lift ("Thus (B4) indeed includes the zero lift").
* ll. 2214–2218: "Cauchy in (B3) now gives the cost `≺ L³W²/(A²Q) = LQ/A² ≤ Q³/(AN)`".

Contents.
* `SXg`: the mode sum of (B4) with an arbitrary multiplier `β ∈ ZMod q` (for a unit it is the
  `RedMB4.SX` sum, `SXg_unit`).
* `SXg_gcd_reduce` (l. 2210): for `q = g q'`, `S_q(g b', n, j) = S_{q'}(b', n/g, j)` if `g ∣ n`
  and `0` otherwise: an exact identity, with the vertices kept as the units mod `q`.
* `sum_gcd_class_le`: the residues `β` with `(β, q) = g` inject into the units mod `q'`.
* `b4_class`, `b4_class_explicit`: (B4) for one gcd class, nonzero lifts by
  `RedMB4.b4_nonzero` (with `reach_card_le` for the multiplicity) at modulus `q'`, zero lifts by
  `RedMZeroLift.zero_lift_mean_square` (rescaled to coefficients `≤ μ`), and the divisor sums
  `RedMDivSum.pair_gcd_sum`, `RedMZeroLift.sum_j_inv_cond_le` (both signs of `j`).
* `b4_assembled` (main (B4) theorem): the sum over all residues `β mod q` whose gcd with `q`
  lies in a given set `G` of divisors. `b4_units`: the `X` side (`G = {1}`), in terms of
  `RedMB4.SX`.
* `b3_cauchy`, `b3_cauchy_fibres`, `b3_cost`, `b3_from_b4` (main (B3) theorem): Cauchy in (B3)
  and the arithmetic `(L²/A⁴) · C W·WL·A²/Q = C LQ/A² ≤ C Q³/(AN)` for `H = N/Q²`,
  `L = A/(gH)`, `W = Q/L`, `g ≥ 1`.

Interface remarks (for B-6 / B-11 / B-17).
* The multiplier sums run over ALL residues `β` of the admissible gcd classes: marginal
  domination (B-6) must be applied to the function of `w mod q₂` restricted to
  `(w b_{q₂}, q₂) ∈ G`. The restriction is needed: the per-class bound carries `μ_g²`, the
  multiplicity of the vertices in a class mod `q/g`, which is `≍ (A g/q + 1)²`, so summing all
  divisors `g ∣ q` would lose. The text supplies it: the nonunit part of `w` lies in the two-part
  of `g v` (l. 2148), which is `≺ 1` after the squarefull discard (l. 2140), so `G` = divisors of the
  two-part of `q₂`, `|G| ≺ 1`, `μ_g ≺ 1`.
* No lift multiplicity is lost: `β ↦ β/g` is injective (`sum_gcd_class_le`).
* Normalization: with `|Y|, H ≍ A`, `μ_g, T, τ ≺ 1`, `Z₀ ≍ W`, `J₀ ≍ N^ε L`, `WL = Q`, `Z₀₀ ≤ 1`
  (`|n| ≪ W < q`) and `A ≤ q`, `L ≤ q`, the bound of `b4_assembled` divided by `q · WL` is
  `≺ A²/Q`, which is (B4). This last asymptotic step is not formalized here (it needs B-17's
  parameter choice).

Rigor: proved in Lean (standard axioms).
-/

open Finset
open scoped BigOperators ComplexConjugate

noncomputable section

namespace DigitSums.H1.RedM

set_option linter.unusedSectionVars false

/-- The mode sum of (B4) with an arbitrary multiplier `β ∈ ZMod q` (`prop:both`, ll. 2194–2198):
`S_q(β, n, j) = Σ_{y, y' ∈ Y, β(ȳ' - ȳ) ≡ n (q)} c(y, y') e(j β ȳ / q)`. On the `Y` side
`β = w b_{q₂}` need not be a unit. -/
def SXg (q : ℕ) [NeZero q] (Y : Finset ℤ) (c : ℤ → ℤ → ℂ) (β : ZMod q) (n j : ℤ) : ℂ :=
  ∑ y ∈ Y, ∑ y' ∈ Y, if (n : ZMod q) = β * (((y' : ZMod q))⁻¹ - ((y : ZMod q))⁻¹) then
    c y y' * psi q ((j : ZMod q) * β * ((y : ZMod q))⁻¹) else 0

lemma SXg_unit (q : ℕ) [NeZero q] (Y : Finset ℤ) (c : ℤ → ℤ → ℂ) (b : (ZMod q)ˣ) (n j : ℤ) :
    SXg q Y c (b : ZMod q) n j = SX Y c b n j := rfl

lemma psi_gmul (g q' : ℕ) (hg : 0 < g) [NeZero q'] [NeZero (g * q')] (a : ZMod (g * q')) :
    psi (g * q') ((g : ZMod (g * q')) * a)
      = psi q' (ZMod.castHom (Dvd.intro_left g rfl) (ZMod q') a) := by
  rw [← ZMod.natCast_zmod_val a]
  rw [map_natCast]
  have e1 : (g : ZMod (g * q')) * (a.val : ZMod (g * q')) = (((g * a.val : ℕ) : ℤ) : ZMod (g * q')) := by
    push_cast; ring
  have e2 : ((a.val : ℕ) : ZMod q') = (((a.val : ℕ) : ℤ) : ZMod q') := by push_cast; rfl
  rw [e1, e2]
  simp only [psi, ZMod.stdAddChar_coe]
  congr 1
  have hg' : (g : ℂ) ≠ 0 := by exact_mod_cast hg.ne'
  have hq' : (q' : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne q')
  push_cast
  field_simp

lemma cast_inv_of_unit (g q' : ℕ) [NeZero q'] [NeZero (g * q')] (y : ℤ)
    (hy : IsUnit (y : ZMod (g * q'))) :
    ZMod.castHom (Dvd.intro_left g rfl) (ZMod q') ((y : ZMod (g * q')))⁻¹ = ((y : ZMod q'))⁻¹ := by
  have h := ZMod.mul_inv_of_unit _ hy
  have h2 := congrArg (ZMod.castHom (Dvd.intro_left g rfl : q' ∣ g * q') (ZMod q')) h
  rw [map_mul, map_intCast, map_one] at h2
  exact (ZMod.inv_eq_of_mul_eq_one _ _ _ h2).symm

/-- Dividing the congruence by `g` (`prop:both`, l. 2210). -/
lemma cond_reduce (g q' : ℕ) (hg : 0 < g) [NeZero q'] [NeZero (g * q')] (b' : ZMod q') (n : ℤ)
    (D : ZMod (g * q')) :
    (n : ZMod (g * q')) = (g : ZMod (g * q')) * (b'.val : ZMod (g * q')) * D ↔
      ((g : ℤ) ∣ n ∧ ((n / g : ℤ) : ZMod q') = b' * ZMod.castHom (Dvd.intro_left g rfl) (ZMod q') D) := by
  have hD : D = ((D.val : ℕ) : ZMod (g * q')) := (ZMod.natCast_zmod_val D).symm
  have hb : b' = ((b'.val : ℕ) : ZMod q') := (ZMod.natCast_zmod_val b').symm
  have hcD : ZMod.castHom (Dvd.intro_left g rfl : q' ∣ g * q') (ZMod q') D = ((D.val : ℕ) : ZMod q') := by
    conv_lhs => rw [hD]
    rw [map_natCast]
  rw [hcD]
  conv_lhs => rw [hD]
  conv_rhs => rw [hb]
  have hg0 : (g : ℤ) ≠ 0 := by exact_mod_cast hg.ne'
  constructor
  · intro h
    have h1 : ((n - g * b'.val * D.val : ℤ) : ZMod (g * q')) = 0 := by
      push_cast; rw [h]; ring
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h1
    push_cast at h1
    have hgn : (g : ℤ) ∣ n := by
      have : (g : ℤ) ∣ n - g * b'.val * D.val := (Dvd.intro _ rfl).trans h1
      have h3 : (g : ℤ) ∣ g * (b'.val : ℤ) * D.val := by
        rw [mul_assoc]; exact Dvd.intro _ rfl
      have := dvd_add this h3
      simpa using this
    refine ⟨hgn, ?_⟩
    obtain ⟨k, hk⟩ := hgn
    rw [hk, Int.mul_ediv_cancel_left _ hg0]
    rw [← sub_eq_zero]
    have h4 : ((k - b'.val * D.val : ℤ) : ZMod q') = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      rw [hk] at h1
      have e : (g : ℤ) * k - g * b'.val * D.val = (g : ℤ) * (k - b'.val * D.val) := by ring
      rw [e] at h1
      exact (mul_dvd_mul_iff_left hg0).mp h1
    push_cast at h4
    linear_combination h4
  · rintro ⟨⟨k, hk⟩, h⟩
    rw [hk, Int.mul_ediv_cancel_left _ hg0] at h
    have h4 : ((k - b'.val * D.val : ℤ) : ZMod q') = 0 := by
      push_cast; rw [h]; ring
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h4
    have h5 : ((g * q' : ℕ) : ℤ) ∣ (g : ℤ) * (k - b'.val * D.val) := by
      push_cast; exact mul_dvd_mul_left _ h4
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at h5
    rw [hk]
    push_cast at h5 ⊢
    linear_combination h5

/-- **The gcd-`b_*` reduction, one modulus** (`prop:both`, l. 2210). If the multiplier is
`β = g b'` with `q = g q'`, then the congruence, the lift and the phase may be divided by `g`:
`S_{q}(g b', n, j) = S_{q'}(b', n/g, j)` if `g ∣ n`, and `0` otherwise. The vertices stay the
units mod `q` (the original exclusions), which are units mod `q'`. -/
theorem SXg_gcd_reduce (g q' : ℕ) (hg : 0 < g) [NeZero q'] [NeZero (g * q')] (Y : Finset ℤ)
    (hY : ∀ y ∈ Y, IsUnit (y : ZMod (g * q'))) (c : ℤ → ℤ → ℂ) (b' : ZMod q') (n j : ℤ) :
    SXg (g * q') Y c ((g : ZMod (g * q')) * (b'.val : ZMod (g * q'))) n j =
      if (g : ℤ) ∣ n then SXg q' Y c b' (n / g) j else 0 := by
  set π := ZMod.castHom (Dvd.intro_left g rfl : q' ∣ g * q') (ZMod q') with hπ
  have hpb : π (b'.val : ZMod (g * q')) = b' := by
    rw [map_natCast]; simp
  have term : ∀ y ∈ Y, ∀ y' ∈ Y,
      (if (n : ZMod (g * q')) = (g : ZMod (g * q')) * (b'.val : ZMod (g * q')) *
          (((y' : ZMod (g * q')))⁻¹ - ((y : ZMod (g * q')))⁻¹) then
        c y y' * psi (g * q') ((j : ZMod (g * q')) *
          ((g : ZMod (g * q')) * (b'.val : ZMod (g * q'))) * ((y : ZMod (g * q')))⁻¹) else 0)
      = if (g : ℤ) ∣ n then
          (if ((n / g : ℤ) : ZMod q') = b' * (((y' : ZMod q'))⁻¹ - ((y : ZMod q'))⁻¹) then
            c y y' * psi q' ((j : ZMod q') * b' * ((y : ZMod q'))⁻¹) else 0) else 0 := by
    intro y hy y' hy'
    have hcond := cond_reduce g q' hg b' n (((y' : ZMod (g * q')))⁻¹ - ((y : ZMod (g * q')))⁻¹)
    rw [map_sub, cast_inv_of_unit g q' y' (hY y' hy'), cast_inv_of_unit g q' y (hY y hy)] at hcond
    have hph : psi (g * q') ((j : ZMod (g * q')) *
          ((g : ZMod (g * q')) * (b'.val : ZMod (g * q'))) * ((y : ZMod (g * q')))⁻¹)
        = psi q' ((j : ZMod q') * b' * ((y : ZMod q'))⁻¹) := by
      have e : (j : ZMod (g * q')) * ((g : ZMod (g * q')) * (b'.val : ZMod (g * q'))) *
          ((y : ZMod (g * q')))⁻¹ = (g : ZMod (g * q')) *
          ((j : ZMod (g * q')) * (b'.val : ZMod (g * q')) * ((y : ZMod (g * q')))⁻¹) := by ring
      rw [e, psi_gmul g q' hg, ← hπ, map_mul π, map_mul π, map_intCast, hpb,
        cast_inv_of_unit g q' y (hY y hy)]
    rw [hph]
    by_cases hc : (n : ZMod (g * q')) = (g : ZMod (g * q')) * (b'.val : ZMod (g * q')) *
          (((y' : ZMod (g * q')))⁻¹ - ((y : ZMod (g * q')))⁻¹)
    · rw [if_pos hc, if_pos (hcond.mp hc).1, if_pos (hcond.mp hc).2]
    · rw [if_neg hc]
      split_ifs with h1 h2
      · exact absurd (hcond.mpr ⟨h1, h2⟩) hc
      · rfl
      · rfl
  unfold SXg
  rw [Finset.sum_congr rfl (fun y hy => Finset.sum_congr rfl (fun y' hy' => term y hy y' hy'))]
  split_ifs with h
  · rfl
  · simp

/-- A residue `β mod gq'` with `(β, gq') = g` is `g b'` with `b'` a unit mod `q'`. -/
lemma gcd_class_repr (g q' : ℕ) (hg : 0 < g) [NeZero q'] [NeZero (g * q')] (β : ZMod (g * q'))
    (hβ : Nat.gcd β.val (g * q') = g) :
    IsUnit (((β.val / g : ℕ)) : ZMod q') ∧
      β = (g : ZMod (g * q')) * (((((β.val / g : ℕ)) : ZMod q').val : ℕ) : ZMod (g * q')) ∧
      (((β.val / g : ℕ)) : ZMod q').val = β.val / g := by
  have hgd : g ∣ β.val := by
    have := Nat.gcd_dvd_left β.val (g * q'); rwa [hβ] at this
  obtain ⟨k, hk⟩ := hgd
  have hkd : β.val / g = k := by rw [hk, Nat.mul_div_cancel_left _ hg]
  rw [hkd]
  have hlt : k < q' := by
    have := ZMod.val_lt β
    rw [hk] at this
    exact Nat.lt_of_mul_lt_mul_left this
  have hval : ((k : ZMod q')).val = k := ZMod.val_natCast_of_lt hlt
  refine ⟨?_, ?_, hval⟩
  · rw [ZMod.isUnit_iff_coprime]
    have h := hβ
    rw [hk, Nat.gcd_mul_left] at h
    have : Nat.gcd k q' = 1 := by
      have h' : g * Nat.gcd k q' = g * 1 := by rw [h, mul_one]
      exact Nat.eq_of_mul_eq_mul_left hg h'
    exact this
  · rw [hval, ← Nat.cast_mul, ← hk, ZMod.natCast_zmod_val]

/-- **Regrouping the multipliers by their gcd** (`prop:both`, l. 2210: "restrict to each such
gcd"). The residues `β mod q = gq'` with `(β, q) = g` inject into the units mod `q'` by
`β = g b' ↦ b'`; so for `F (g b') = F' b' ≥ 0`, `Σ_{(β,q)=g} F β ≤ Σ_{b' unit mod q'} F' b'`. -/
theorem sum_gcd_class_le (g q' : ℕ) (hg : 0 < g) [NeZero q'] [NeZero (g * q')]
    (F : ZMod (g * q') → ℝ) (F' : ZMod q' → ℝ) (hF' : ∀ b, 0 ≤ F' b)
    (hFF : ∀ b' : ZMod q', IsUnit b' → F ((g : ZMod (g * q')) * (b'.val : ZMod (g * q'))) = F' b') :
    ∑ β ∈ univ.filter (fun β : ZMod (g * q') => Nat.gcd β.val (g * q') = g), F β
      ≤ ∑ u : (ZMod q')ˣ, F' u := by
  classical
  set S := univ.filter (fun β : ZMod (g * q') => Nat.gcd β.val (g * q') = g) with hS
  set φ : ZMod (g * q') → ZMod q' := fun β => (((β.val / g : ℕ)) : ZMod q') with hφ
  have hmem : ∀ β ∈ S, Nat.gcd β.val (g * q') = g := fun β hβ => (mem_filter.1 hβ).2
  have h1 : ∑ β ∈ S, F β = ∑ β ∈ S, F' (φ β) := by
    refine Finset.sum_congr rfl (fun β hβ => ?_)
    obtain ⟨hu, hrep, _⟩ := gcd_class_repr g q' hg β (hmem β hβ)
    conv_lhs => rw [hrep]
    exact hFF _ hu
  have hinj : Set.InjOn φ S := by
    intro β1 h1 β2 h2 he
    obtain ⟨_, r1, v1⟩ := gcd_class_repr g q' hg β1 (hmem β1 h1)
    obtain ⟨_, r2, v2⟩ := gcd_class_repr g q' hg β2 (hmem β2 h2)
    simp only [hφ] at he
    rw [r1, r2, he]
  rw [h1, ← Finset.sum_image hinj]
  have hm : ∑ u : (ZMod q')ˣ, F' u
      = ∑ b ∈ (univ : Finset (ZMod q')ˣ).map ⟨Units.val, Units.val_injective⟩, F' b := by
    rw [Finset.sum_map]; rfl
  rw [hm]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun b _ _ => hF' b)
  intro b hb
  obtain ⟨β, hβ, rfl⟩ := mem_image.1 hb
  obtain ⟨hu, _, _⟩ := gcd_class_repr g q' hg β (hmem β hβ)
  rw [mem_map]
  exact ⟨hu.unit, mem_univ _, rfl⟩

/-! ### The zero lift with coefficients bounded by the multiplicity -/

/-- `zero_lift_mean_square` with `|a| ≤ μ` in place of `|a| ≤ 1`. -/
lemma zero_lift_mean_square_mu (q : ℕ) [NeZero q] (X : Finset ℤ) (lo : ℤ) (H : ℕ)
    (hX : ∀ x ∈ X, lo ≤ x ∧ x ≤ lo + H) (hU : ∀ x ∈ X, IsUnit (x : ZMod q)) (a : ℤ → ℂ)
    (μ : ℝ) (hμ0 : 0 ≤ μ) (ha : ∀ x, ‖a x‖ ≤ μ) (j : ℤ) :
    ∑ b : ZMod q, ‖zeroLiftSum q X a j b‖ ^ 2
      ≤ μ ^ 2 * ((q : ℝ) * (X.card * ((H : ℝ) / (q / Int.gcd j q : ℕ) + 2))) := by
  rcases hμ0.lt_or_eq with hμ | hμ
  · set a' : ℤ → ℂ := fun x => a x / (μ : ℂ) with ha'
    have hμc : (μ : ℂ) ≠ 0 := by exact_mod_cast hμ.ne'
    have hb : ∀ x, ‖a' x‖ ≤ 1 := by
      intro x
      simp only [ha', norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hμ]
      rw [div_le_one hμ]; exact ha x
    have hT : ∀ b, zeroLiftSum q X a j b = (μ : ℂ) * zeroLiftSum q X a' j b := by
      intro b
      unfold zeroLiftSum
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      simp only [ha']
      field_simp
    have h := zero_lift_mean_square q X lo H hX hU a' hb j
    calc ∑ b : ZMod q, ‖zeroLiftSum q X a j b‖ ^ 2
        = μ ^ 2 * ∑ b : ZMod q, ‖zeroLiftSum q X a' j b‖ ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun b _ => ?_)
          rw [hT, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hμ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)
  · have h0 : ∀ x, a x = 0 := fun x => norm_le_zero_iff.mp (hμ ▸ ha x)
    have : ∀ b, zeroLiftSum q X a j b = 0 := by
      intro b; unfold zeroLiftSum; simp [h0]
    simp only [this, norm_zero]
    rw [← hμ]
    simp

/-- The zero-lift coefficient `a_y = Σ_{y' ≡ y} c(y, y')` (`prop:both`, l. 2212: "`x' - x` is a
multiple of `q'` with `≺ 1` choices"). -/
def zeroCoef (q : ℕ) (Y : Finset ℤ) (c : ℤ → ℤ → ℂ) (y : ℤ) : ℂ :=
  ∑ y' ∈ Y, if ((y' : ZMod q))⁻¹ = ((y : ZMod q))⁻¹ then c y y' else 0

lemma norm_zeroCoef_le (q : ℕ) (Y : Finset ℤ) (c : ℤ → ℤ → ℂ) (hc : ∀ y y', ‖c y y'‖ ≤ 1)
    (μ : ℕ) (hμ : ∀ r : ZMod q, (Y.filter (fun y : ℤ => ((y : ZMod q))⁻¹ = r)).card ≤ μ)
    (y : ℤ) : ‖zeroCoef q Y c y‖ ≤ μ := by
  classical
  unfold zeroCoef
  calc _ ≤ ∑ y' ∈ Y, (if ((y' : ZMod q))⁻¹ = ((y : ZMod q))⁻¹ then (1 : ℝ) else 0) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y' _ => ?_)
        split_ifs
        · exact hc y y'
        · simp
    _ = ((Y.filter (fun y' : ℤ => ((y' : ZMod q))⁻¹ = ((y : ZMod q))⁻¹)).card : ℝ) := by
        rw [Finset.sum_boole]
    _ ≤ μ := by exact_mod_cast hμ _

/-- At the zero lift the mode sum with a unit multiplier is the single sum `T_b` of
`RedMZeroLift`, with coefficients `zeroCoef` independent of the multiplier (l. 2212). -/
lemma SXg_zero_lift (q : ℕ) [NeZero q] (Y : Finset ℤ) (c : ℤ → ℤ → ℂ) (b : (ZMod q)ˣ) (n j : ℤ)
    (hn : (n : ZMod q) = 0) :
    SXg q Y c (b : ZMod q) n j = zeroLiftSum q Y (zeroCoef q Y c) j (b : ZMod q) := by
  classical
  unfold SXg zeroLiftSum zeroCoef
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl (fun y' _ => ?_)
  have hiff : (n : ZMod q) = (b : ZMod q) * (((y' : ZMod q))⁻¹ - ((y : ZMod q))⁻¹) ↔
      ((y' : ZMod q))⁻¹ = ((y : ZMod q))⁻¹ := by
    rw [hn]
    constructor
    · intro h
      have h2 := congrArg (fun t => ((b⁻¹ : (ZMod q)ˣ) : ZMod q) * t) h
      simp only [mul_zero, ← mul_assoc, Units.inv_mul, one_mul] at h2
      exact (sub_eq_zero.mp h2.symm)
    · intro h; rw [h, sub_self, mul_zero]
  by_cases h : ((y' : ZMod q))⁻¹ = ((y : ZMod q))⁻¹
  · rw [if_pos (hiff.mpr h), if_pos h]
    congr 1; congr 1; ring
  · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h, zero_mul]

/-! ### The reduced lift set -/

/-- The nonzero lifts after division by `g`: `Z' = {n/g : n ∈ Z, g ∣ n, gq' ∤ n}`. -/
def redLifts (g q' : ℕ) (Z : Finset ℤ) : Finset ℤ :=
  (Z.filter (fun n => (g : ℤ) ∣ n ∧ ¬ ((g * q' : ℕ) : ℤ) ∣ n)).image (fun n => n / g)

lemma redLifts_spec (g q' : ℕ) (hg : 0 < g) (Z : Finset ℤ) (z : ℤ) (hz : z ∈ redLifts g q' Z) :
    (g : ℤ) * z ∈ Z ∧ ¬ (q' : ℤ) ∣ z := by
  obtain ⟨n, hn, rfl⟩ := mem_image.1 hz
  obtain ⟨hnZ, ⟨k, hk⟩, hnq⟩ := mem_filter.1 hn
  have hg0 : (g : ℤ) ≠ 0 := by exact_mod_cast hg.ne'
  rw [hk, Int.mul_ediv_cancel_left _ hg0]
  refine ⟨hk ▸ hnZ, fun hq => hnq ?_⟩
  rw [hk]; push_cast; exact mul_dvd_mul_left _ hq

lemma redLifts_abs (g q' : ℕ) (hg : 0 < g) (Z : Finset ℤ) (Z0 : ℕ) (hZ : ∀ n ∈ Z, |n| ≤ Z0)
    (z : ℤ) (hz : z ∈ redLifts g q' Z) : |z| ≤ ((Z0 / g : ℕ) : ℤ) := by
  have h := hZ _ (redLifts_spec g q' hg Z z hz).1
  rw [abs_mul, Nat.abs_cast] at h
  rw [Int.abs_eq_natAbs] at h ⊢
  have h2 : g * z.natAbs ≤ Z0 := by exact_mod_cast h
  have h3 : z.natAbs ≤ Z0 / g := (Nat.le_div_iff_mul_le hg).2 (by rw [mul_comm]; exact h2)
  exact_mod_cast h3

lemma redLifts_fiber (g q' : ℕ) (hg : 0 < g) (Z J : Finset ℤ) (T : ℕ)
    (hT : ∀ m : ℤ, ((Z ×ˢ J).filter (fun p => p.2 * p.1 = m)).card ≤ T) (m : ℤ) :
    (((redLifts g q' Z) ×ˢ J).filter (fun p => p.2 * p.1 = m)).card ≤ T := by
  classical
  have hg0 : (g : ℤ) ≠ 0 := by exact_mod_cast hg.ne'
  refine le_trans (Finset.card_le_card_of_injOn (fun p : ℤ × ℤ => ((g : ℤ) * p.1, p.2))
    (t := (Z ×ˢ J).filter (fun p => p.2 * p.1 = (g : ℤ) * m)) ?_ ?_) (hT _)
  · intro p hp
    simp only [coe_filter, mem_product, Set.mem_setOf_eq] at hp
    simp only [coe_filter, mem_product, Set.mem_setOf_eq]
    refine ⟨⟨(redLifts_spec g q' hg Z p.1 hp.1.1).1, hp.1.2⟩, ?_⟩
    rw [← hp.2]; ring
  · intro p1 _ p2 _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (mul_left_cancel₀ hg0 h.1) h.2

lemma reduced_count_le (g q' J0 Z0 : ℕ) (hg : 0 < g) :
    2 * (J0 * (Z0 / g)) / q' ≤ 2 * (J0 * Z0) / (g * q') := by
  rw [← Nat.div_div_eq_div_mul]
  apply Nat.div_le_div_right
  apply (Nat.le_div_iff_mul_le hg).2
  calc 2 * (J0 * (Z0 / g)) * g = 2 * J0 * (g * (Z0 / g)) := by ring
    _ ≤ 2 * J0 * Z0 := Nat.mul_le_mul_left _ (Nat.mul_div_le Z0 g)
    _ = 2 * (J0 * Z0) := by ring

/-! ### (B4) for one gcd class -/

/-- **(B4), assembled for one gcd class of multipliers** (`prop:both`, ll. 2201–2212).

Modulus `q = g q'`; vertices `Y ⊆ [lo, lo + H]`, units mod `q` (the original exclusions);
weights `|c| ≤ 1`; at most `μ` vertices per class mod `q'`; lifts `n ∈ Z` with `|n| ≤ Z₀`
(zero included); frequencies `j ∈ J` with `|j| ≤ J₀`; at most `T` factorizations `m = j n`
in `Z × J` of any `m` (the divisor multiplicity). Then, summing over ALL residues `β` with
`(β, q) = g` (marginal domination enlarges the multiplier `w b_{q₂}` to all residues),

`Σ_{(β,q)=g} Σ_{n∈Z} Σ_{j∈J} |S_q(β,n,j)|²
   ≤ q' · T(2J₀Z₀/q + 1) · μ² · Σ_{y,y'∈Y, y≢y' (q')} (y - y', q')
     + #{n ∈ Z : q ∣ n} · μ² · q' · Σ_{j∈J} |Y| (H (j,q')/q' + 2)`.

The first term is the nonzero-lift part (B-12a, `b4_nonzero` at modulus `q'`, lift `n/g`,
unit multiplier `β/g`), the second the zero-lift part (B-12b, `zero_lift_mean_square`). -/
theorem b4_class (g q' : ℕ) (hg : 0 < g) [NeZero q'] [NeZero (g * q')] (Y : Finset ℤ) (lo : ℤ)
    (H : ℕ) (hYI : ∀ y ∈ Y, lo ≤ y ∧ y ≤ lo + H) (hY : ∀ y ∈ Y, IsUnit (y : ZMod (g * q')))
    (c : ℤ → ℤ → ℂ) (hc : ∀ y y', ‖c y y'‖ ≤ 1) (μ : ℕ)
    (hμ : ∀ r : ZMod q', (Y.filter (fun y : ℤ => ((y : ZMod q'))⁻¹ = r)).card ≤ μ)
    (Z J : Finset ℤ) (Z0 J0 T : ℕ) (hZ : ∀ n ∈ Z, |n| ≤ Z0) (hJ : ∀ j ∈ J, |j| ≤ J0)
    (hT : ∀ m : ℤ, ((Z ×ˢ J).filter (fun p => p.2 * p.1 = m)).card ≤ T) :
    ∑ β ∈ univ.filter (fun β : ZMod (g * q') => Nat.gcd β.val (g * q') = g),
        ∑ n ∈ Z, ∑ j ∈ J, ‖SXg (g * q') Y c β n j‖ ^ 2
      ≤ (q' : ℝ) * ((T * (2 * (J0 * Z0) / (g * q') + 1) : ℕ) : ℝ) * (μ : ℝ) ^ 2 *
          ∑ y ∈ Y, ∑ y' ∈ Y, (if (y : ZMod q') = y' then (0 : ℝ) else
            (Nat.gcd ((y : ZMod q') - y').val q' : ℝ))
        + ((Z.filter (fun n => ((g * q' : ℕ) : ℤ) ∣ n)).card : ℝ) *
          ((μ : ℝ) ^ 2 * ((q' : ℝ) * ∑ j ∈ J,
            (Y.card * ((H : ℝ) / (q' / Int.gcd j q' : ℕ) + 2)))) := by
  classical
  have hg0 : (g : ℤ) ≠ 0 := by exact_mod_cast hg.ne'
  have hYq' : ∀ y ∈ Y, IsUnit (y : ZMod q') := by
    intro y hy
    have := (hY y hy).map (ZMod.castHom (Dvd.intro_left g rfl : q' ∣ g * q') (ZMod q'))
    rwa [map_intCast] at this
  -- Step A: regroup the multipliers of the class as units mod `q'`.
  set F' : ZMod q' → ℝ := fun b' => ∑ n ∈ Z,
    if (g : ℤ) ∣ n then ∑ j ∈ J, ‖SXg q' Y c b' (n / g) j‖ ^ 2 else 0 with hF'
  have stepA := sum_gcd_class_le g q' hg
    (fun β => ∑ n ∈ Z, ∑ j ∈ J, ‖SXg (g * q') Y c β n j‖ ^ 2) F'
    (fun b => Finset.sum_nonneg fun n _ => by
      split_ifs
      · exact Finset.sum_nonneg fun _ _ => sq_nonneg _
      · exact le_refl _)
    (fun b' _ => by
      simp only [hF']
      refine Finset.sum_congr rfl (fun n _ => ?_)
      simp_rw [SXg_gcd_reduce g q' hg Y hY c b' n]
      split_ifs
      · rfl
      · simp)
  refine stepA.trans ?_
  -- Step B: split the lifts into nonzero and zero lifts mod `q'`.
  have hsplit : ∀ u : (ZMod q')ˣ, F' u
      = (∑ z ∈ redLifts g q' Z, ∑ j ∈ J, ‖SX Y c u z j‖ ^ 2)
        + ∑ n ∈ Z.filter (fun n => (g : ℤ) ∣ n ∧ ((g * q' : ℕ) : ℤ) ∣ n),
            ∑ j ∈ J, ‖SXg q' Y c (u : ZMod q') (n / g) j‖ ^ 2 := by
    intro u
    simp only [hF']
    rw [← Finset.sum_filter]
    rw [← Finset.sum_filter_add_sum_filter_not _ (fun n => ((g * q' : ℕ) : ℤ) ∣ n)]
    rw [Finset.filter_filter, Finset.filter_filter, add_comm]
    congr 1
    rw [redLifts, Finset.sum_image]
    · rfl
    · intro n1 h1 n2 h2 he
      obtain ⟨_, ⟨k1, hk1⟩, _⟩ := mem_filter.1 h1
      obtain ⟨_, ⟨k2, hk2⟩, _⟩ := mem_filter.1 h2
      simp only at he
      rw [hk1, hk2, Int.mul_ediv_cancel_left _ hg0, Int.mul_ediv_cancel_left _ hg0] at he
      rw [hk1, hk2, he]
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib]
  refine add_le_add ?_ ?_
  · -- nonzero lifts: `b4_nonzero` at modulus `q'`
    have hZ0 : ∀ z ∈ redLifts g q' Z, (z : ZMod q') ≠ 0 := by
      intro z hz h
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h
      exact (redLifts_spec g q' hg Z z hz).2 h
    have hM : ∀ D t : ZMod q', D ≠ 0 → (((reach (redLifts g q' Z) J D t).card : ℕ) : ℝ)
        ≤ ((T * (2 * (J0 * Z0) / (g * q') + 1) : ℕ) : ℝ) := by
      intro D t _
      have h := reach_card_le (redLifts g q' Z) J (Z0 / g) J0
        (redLifts_abs g q' hg Z Z0 hZ) hJ T (redLifts_fiber g q' hg Z J T hT) D t
      have h2 := reduced_count_le g q' J0 Z0 hg
      exact_mod_cast h.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right h2 1))
    exact b4_nonzero Y hYq' c hc μ hμ (redLifts g q' Z) J hZ0 _ (Nat.cast_nonneg _) hM
  · -- zero lifts: `zero_lift_mean_square` at modulus `q'`
    have hzero : ∀ n ∈ Z.filter (fun n => (g : ℤ) ∣ n ∧ ((g * q' : ℕ) : ℤ) ∣ n),
        ((n / g : ℤ) : ZMod q') = 0 := by
      intro n hn
      obtain ⟨_, ⟨k, hk⟩, hq⟩ := mem_filter.1 hn
      rw [hk, Int.mul_ediv_cancel_left _ hg0, ZMod.intCast_zmod_eq_zero_iff_dvd]
      rw [hk] at hq; push_cast at hq
      exact (mul_dvd_mul_iff_left hg0).mp hq
    have hunits : ∀ (f : ZMod q' → ℝ), (∀ b, 0 ≤ f b) →
        ∑ u : (ZMod q')ˣ, f u ≤ ∑ b : ZMod q', f b := by
      intro f hf
      have hm : ∑ u : (ZMod q')ˣ, f u
          = ∑ b ∈ (univ : Finset (ZMod q')ˣ).map ⟨Units.val, Units.val_injective⟩, f b := by
        rw [Finset.sum_map]; rfl
      rw [hm]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun b _ _ => hf b)
    have hj : ∀ j : ℤ, ∑ b : ZMod q', ‖zeroLiftSum q' Y (zeroCoef q' Y c) j b‖ ^ 2
        ≤ (μ : ℝ) ^ 2 * ((q' : ℝ) * (Y.card * ((H : ℝ) / (q' / Int.gcd j q' : ℕ) + 2))) :=
      fun j => zero_lift_mean_square_mu q' Y lo H hYI hYq' _ μ (Nat.cast_nonneg _)
        (norm_zeroCoef_le q' Y c hc μ hμ) j
    calc ∑ u : (ZMod q')ˣ, ∑ n ∈ Z.filter (fun n => (g : ℤ) ∣ n ∧ ((g * q' : ℕ) : ℤ) ∣ n),
            ∑ j ∈ J, ‖SXg q' Y c (u : ZMod q') (n / g) j‖ ^ 2
        = ∑ n ∈ Z.filter (fun n => (g : ℤ) ∣ n ∧ ((g * q' : ℕ) : ℤ) ∣ n), ∑ j ∈ J,
            ∑ u : (ZMod q')ˣ, ‖zeroLiftSum q' Y (zeroCoef q' Y c) j (u : ZMod q')‖ ^ 2 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun n hn => ?_)
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun u _ => ?_))
          rw [SXg_zero_lift q' Y c u _ j (hzero n hn)]
      _ ≤ ∑ n ∈ Z.filter (fun n => (g : ℤ) ∣ n ∧ ((g * q' : ℕ) : ℤ) ∣ n), ∑ j ∈ J,
            (μ : ℝ) ^ 2 * ((q' : ℝ) * (Y.card * ((H : ℝ) / (q' / Int.gcd j q' : ℕ) + 2))) := by
          refine Finset.sum_le_sum fun n _ => Finset.sum_le_sum fun j _ => ?_
          exact (hunits (fun b => ‖zeroLiftSum q' Y (zeroCoef q' Y c) j b‖ ^ 2)
            (fun _ => sq_nonneg _)).trans (hj j)
      _ = ((Z.filter (fun n => (g : ℤ) ∣ n ∧ ((g * q' : ℕ) : ℤ) ∣ n)).card : ℝ) *
            ((μ : ℝ) ^ 2 * ((q' : ℝ) * ∑ j ∈ J,
              (Y.card * ((H : ℝ) / (q' / Int.gcd j q' : ℕ) + 2)))) := by
          rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ (by
            refine mul_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _)
              (Finset.sum_nonneg fun j _ => by positivity)))
          exact_mod_cast Finset.card_le_card (fun n hn => by
            simp only [mem_filter] at hn ⊢; exact ⟨hn.1, hn.2.2⟩)

/-- The average over `0 < |j| ≤ J₀` of the zero-lift bound (`prop:both`, l. 2212):
`Σ_{j∈J} (H (j,q)/q + 2) ≤ 2 (H J₀ τ(q)/q + 2 J₀)` for `J ⊆ [-J₀, J₀] ∖ {0}`. -/
lemma sum_j_sym_le (q H J0 : ℕ) (hq : 0 < q) (J : Finset ℤ) (hJ : ∀ j ∈ J, j ≠ 0 ∧ |j| ≤ J0) :
    ∑ j ∈ J, ((H : ℝ) / (q / Int.gcd j q : ℕ) + 2)
      ≤ 2 * ((H : ℝ) * J0 * q.divisors.card / q + 2 * J0) := by
  classical
  set f : ℤ → ℝ := fun j => (H : ℝ) / (q / Int.gcd j q : ℕ) + 2 with hf
  have hf0 : ∀ j, 0 ≤ f j := fun j => by simp only [hf]; positivity
  set Jp : Finset ℤ := (Ioc 0 J0).image (fun k : ℕ => (k : ℤ)) with hJp
  set Jn : Finset ℤ := (Ioc 0 J0).image (fun k : ℕ => -(k : ℤ)) with hJn
  have hsub : J ⊆ Jp ∪ Jn := by
    intro j hj
    obtain ⟨hj0, hjJ⟩ := hJ j hj
    rw [mem_union]
    rcases lt_or_gt_of_ne hj0 with hneg | hpos
    · right
      refine mem_image.2 ⟨j.natAbs, ?_, ?_⟩
      · rw [mem_Ioc]; constructor
        · exact Int.natAbs_pos.2 hj0
        · have : (j.natAbs : ℤ) ≤ J0 := by rw [← Int.abs_eq_natAbs]; exact hjJ
          exact_mod_cast this
      · rw [Int.natCast_natAbs, abs_of_neg hneg, neg_neg]
    · left
      refine mem_image.2 ⟨j.natAbs, ?_, ?_⟩
      · rw [mem_Ioc]; constructor
        · exact Int.natAbs_pos.2 hj0
        · have : (j.natAbs : ℤ) ≤ J0 := by rw [← Int.abs_eq_natAbs]; exact hjJ
          exact_mod_cast this
      · rw [Int.natCast_natAbs, abs_of_pos hpos]
  have hbase := sum_j_inv_cond_le q H J0 hq
  have hp : ∑ j ∈ Jp, f j = ∑ k ∈ Ioc 0 J0, ((H : ℝ) / (q / Int.gcd (k : ℤ) q : ℕ) + 2) := by
    rw [hJp, Finset.sum_image (fun a _ b _ h => by exact_mod_cast h)]
  have hn : ∑ j ∈ Jn, f j = ∑ k ∈ Ioc 0 J0, ((H : ℝ) / (q / Int.gcd (k : ℤ) q : ℕ) + 2) := by
    rw [hJn, Finset.sum_image (fun a _ b _ h => by simpa using h)]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    simp only [hf, Int.neg_gcd]
  calc ∑ j ∈ J, f j ≤ ∑ j ∈ Jp ∪ Jn, f j :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => hf0 j)
    _ ≤ ∑ j ∈ Jp, f j + ∑ j ∈ Jn, f j := by
        rw [← Finset.sum_union_inter]
        linarith [Finset.sum_nonneg (fun j (_ : j ∈ Jp ∩ Jn) => hf0 j)]
    _ ≤ _ := by rw [hp, hn]; linarith

/-- **(B4) for one gcd class, with the divisor sums evaluated** (`prop:both`, ll. 2201–2212):
`pair_gcd_sum` gives `Σ_{y≢y'} (y - y', q') ≤ 2 |Y| H τ(q')`, and `sum_j_inv_cond_le` (both
signs of `j`) gives `Σ_{0<|j|≤J₀} (H (j,q')/q' + 2) ≤ 2 (H J₀ τ(q')/q' + 2J₀)`. So, with
`M = T(2J₀Z₀/q + 1)` and `Z₀₀ = #{n ∈ Z : q ∣ n}`,

`Σ_{(β,q)=g} Σ_{n∈Z} Σ_{j∈J} |S_q(β,n,j)|²
   ≤ q' μ² |Y| (2 M H τ(q') + Z₀₀ · 2 (H J₀ τ(q')/q' + 2J₀))`. -/
theorem b4_class_explicit (g q' : ℕ) (hg : 0 < g) [NeZero q'] [NeZero (g * q')] (Y : Finset ℤ)
    (lo : ℤ) (H : ℕ) (hYI : ∀ y ∈ Y, lo ≤ y ∧ y ≤ lo + H)
    (hY : ∀ y ∈ Y, IsUnit (y : ZMod (g * q'))) (c : ℤ → ℤ → ℂ) (hc : ∀ y y', ‖c y y'‖ ≤ 1)
    (μ : ℕ) (hμ : ∀ r : ZMod q', (Y.filter (fun y : ℤ => ((y : ZMod q'))⁻¹ = r)).card ≤ μ)
    (Z J : Finset ℤ) (Z0 J0 T : ℕ) (hZ : ∀ n ∈ Z, |n| ≤ Z0)
    (hJ : ∀ j ∈ J, j ≠ 0 ∧ |j| ≤ J0)
    (hT : ∀ m : ℤ, ((Z ×ˢ J).filter (fun p => p.2 * p.1 = m)).card ≤ T) :
    ∑ β ∈ univ.filter (fun β : ZMod (g * q') => Nat.gcd β.val (g * q') = g),
        ∑ n ∈ Z, ∑ j ∈ J, ‖SXg (g * q') Y c β n j‖ ^ 2
      ≤ (q' : ℝ) * (μ : ℝ) ^ 2 * Y.card *
          (2 * ((T * (2 * (J0 * Z0) / (g * q') + 1) : ℕ) : ℝ) * H * q'.divisors.card
            + ((Z.filter (fun n => ((g * q' : ℕ) : ℤ) ∣ n)).card : ℝ) *
              (2 * ((H : ℝ) * J0 * q'.divisors.card / q' + 2 * J0))) := by
  have hq' : 0 < q' := Nat.pos_of_ne_zero (NeZero.ne q')
  have h1 := b4_class g q' hg Y lo H hYI hY c hc μ hμ Z J Z0 J0 T hZ (fun j hj => (hJ j hj).2) hT
  have hP := pair_gcd_sum q' Y lo H hYI
  have hj := sum_j_sym_le q' H J0 hq' J hJ
  refine h1.trans ?_
  set M : ℝ := ((T * (2 * (J0 * Z0) / (g * q') + 1) : ℕ) : ℝ)
  set Z00 : ℝ := ((Z.filter (fun n => ((g * q' : ℕ) : ℤ) ∣ n)).card : ℝ)
  have hM : 0 ≤ M := Nat.cast_nonneg _
  have hZ00 : 0 ≤ Z00 := Nat.cast_nonneg _
  have hsj : ∑ j ∈ J, ((Y.card : ℝ) * ((H : ℝ) / (q' / Int.gcd j q' : ℕ) + 2))
      = (Y.card : ℝ) * ∑ j ∈ J, ((H : ℝ) / (q' / Int.gcd j q' : ℕ) + 2) := by
    rw [Finset.mul_sum]
  rw [hsj]
  have e1 : (q' : ℝ) * M * (μ : ℝ) ^ 2 * ∑ y ∈ Y, ∑ y' ∈ Y, (if (y : ZMod q') = y' then (0 : ℝ) else
            (Nat.gcd ((y : ZMod q') - y').val q' : ℝ))
      ≤ (q' : ℝ) * M * (μ : ℝ) ^ 2 * (2 * Y.card * H * q'.divisors.card) :=
    mul_le_mul_of_nonneg_left hP (by positivity)
  have e2 : Z00 * ((μ : ℝ) ^ 2 * ((q' : ℝ) * ((Y.card : ℝ) *
        ∑ j ∈ J, ((H : ℝ) / (q' / Int.gcd j q' : ℕ) + 2))))
      ≤ Z00 * ((μ : ℝ) ^ 2 * ((q' : ℝ) * ((Y.card : ℝ) *
        (2 * ((H : ℝ) * J0 * q'.divisors.card / q' + 2 * J0))))) := by
    gcongr
  calc _ ≤ (q' : ℝ) * M * (μ : ℝ) ^ 2 * (2 * Y.card * H * q'.divisors.card)
        + Z00 * ((μ : ℝ) ^ 2 * ((q' : ℝ) * ((Y.card : ℝ) *
          (2 * ((H : ℝ) * J0 * q'.divisors.card / q' + 2 * J0))))) := add_le_add e1 e2
    _ = _ := by ring

/-- **(B4) assembled, any multiplier gcd** (`prop:both`, ll. 2201–2212, with the gcd-`b_*`
reduction of l. 2210). For a modulus `q`, a set `G` of divisors of `q` (the admissible values
of `b_* = (β, q)`; on the `X` side `G = {1}`, on the `Y` side the divisors of the two-part of
`q₂`, `≺ 1` of them), vertices `Y ⊆ [lo, lo + H]` that are units mod `q`, `|c| ≤ 1`, at most
`μ g` vertices per class mod `q/g`, lifts `|n| ≤ Z₀` (zero included), frequencies
`0 < |j| ≤ J₀`, and at most `T` factorizations `m = j n` in `Z × J`:

`Σ_{β mod q, (β,q) ∈ G} Σ_{n∈Z} Σ_{j∈J} |S_q(β,n,j)|²
   ≤ Σ_{g∈G} (q/g) μ_g² |Y| (2 M H τ(q/g) + Z₀₀ · 2 (H J₀ τ(q/g)/(q/g) + 2J₀))`,

`M = T(2J₀Z₀/q + 1)`, `Z₀₀ = #{n ∈ Z : q ∣ n}`. With `|Y|, H ≍ A`, `μ_g, T, τ ≺ 1`,
`J₀Z₀ ≍ N^ε q`, `Z₀₀ ≤ 1`, `J₀ ≍ N^ε L` and `A ≤ q`, the right side is `≺ q A² + q A L
≺ q A²`; dividing by `q` (the uniform measure on `β`) and by `WL = Q` gives (B4):
`≺ A²/Q`. -/
theorem b4_assembled (q : ℕ) [NeZero q] (G : Finset ℕ) (hG : ∀ g ∈ G, g ∣ q) (Y : Finset ℤ)
    (lo : ℤ) (H : ℕ) (hYI : ∀ y ∈ Y, lo ≤ y ∧ y ≤ lo + H) (hY : ∀ y ∈ Y, IsUnit (y : ZMod q))
    (c : ℤ → ℤ → ℂ) (hc : ∀ y y', ‖c y y'‖ ≤ 1) (μ : ℕ → ℕ)
    (hμ : ∀ g ∈ G, ∀ r : ZMod (q / g),
      (Y.filter (fun y : ℤ => ((y : ZMod (q / g)))⁻¹ = r)).card ≤ μ g)
    (Z J : Finset ℤ) (Z0 J0 T : ℕ) (hZ : ∀ n ∈ Z, |n| ≤ Z0)
    (hJ : ∀ j ∈ J, j ≠ 0 ∧ |j| ≤ J0)
    (hT : ∀ m : ℤ, ((Z ×ˢ J).filter (fun p => p.2 * p.1 = m)).card ≤ T) :
    ∑ β ∈ univ.filter (fun β : ZMod q => Nat.gcd β.val q ∈ G),
        ∑ n ∈ Z, ∑ j ∈ J, ‖SXg q Y c β n j‖ ^ 2
      ≤ ∑ g ∈ G, ((q / g : ℕ) : ℝ) * (μ g : ℝ) ^ 2 * Y.card *
          (2 * ((T * (2 * (J0 * Z0) / q + 1) : ℕ) : ℝ) * H * (q / g).divisors.card
            + ((Z.filter (fun n => (q : ℤ) ∣ n)).card : ℝ) *
              (2 * ((H : ℝ) * J0 * (q / g).divisors.card / (q / g : ℕ) + 2 * J0))) := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun β : ZMod q => Nat.gcd β.val q) (t := G)
    (fun β hβ => (mem_filter.1 hβ).2)]
  refine Finset.sum_le_sum (fun g hgG => ?_)
  have hfil : (univ.filter (fun β : ZMod q => Nat.gcd β.val q ∈ G)).filter
      (fun β => Nat.gcd β.val q = g) = univ.filter (fun β : ZMod q => Nat.gcd β.val q = g) := by
    ext β; simp only [mem_filter, mem_univ, true_and]
    constructor
    · exact fun h => h.2
    · intro h; exact ⟨h ▸ hgG, h⟩
  rw [hfil]
  have hq0 : q ≠ 0 := NeZero.ne q
  obtain ⟨q', hq'⟩ := hG g hgG
  have hgpos : 0 < g := Nat.pos_of_ne_zero (by rintro rfl; simp at hq'; exact hq0 hq')
  have hq'0 : q' ≠ 0 := by rintro rfl; simp at hq'; exact hq0 hq'
  have : NeZero q' := ⟨hq'0⟩
  have hdiv : q / g = q' := by rw [hq', Nat.mul_div_cancel_left _ hgpos]
  have hμg := hμ g hgG
  rw [hdiv] at hμg
  rw [hdiv]
  subst hq'
  exact b4_class_explicit g q' hgpos Y lo H hYI hY c hc (μ g) hμg Z J Z0 J0 T hZ hJ hT

/-- **(B4) on the `X` side** (unit multiplier `u b_{q₁}`, `G = {1}`): the sum over the units `b`
mod `q` of the `RedMB4` mode sums `S_X(b, z, j)`, zero lift included, is at most
`q μ² |Y| (2 M H τ(q) + Z₀₀ · 2 (H J₀ τ(q)/q + 2J₀))`. -/
theorem b4_units (q : ℕ) [NeZero q] (Y : Finset ℤ) (lo : ℤ) (H : ℕ)
    (hYI : ∀ y ∈ Y, lo ≤ y ∧ y ≤ lo + H) (hY : ∀ y ∈ Y, IsUnit (y : ZMod q))
    (c : ℤ → ℤ → ℂ) (hc : ∀ y y', ‖c y y'‖ ≤ 1) (μ : ℕ)
    (hμ : ∀ r : ZMod q, (Y.filter (fun y : ℤ => ((y : ZMod q))⁻¹ = r)).card ≤ μ)
    (Z J : Finset ℤ) (Z0 J0 T : ℕ) (hZ : ∀ n ∈ Z, |n| ≤ Z0)
    (hJ : ∀ j ∈ J, j ≠ 0 ∧ |j| ≤ J0)
    (hT : ∀ m : ℤ, ((Z ×ˢ J).filter (fun p => p.2 * p.1 = m)).card ≤ T) :
    ∑ b : (ZMod q)ˣ, ∑ z ∈ Z, ∑ j ∈ J, ‖SX Y c b z j‖ ^ 2
      ≤ (q : ℝ) * (μ : ℝ) ^ 2 * Y.card *
          (2 * ((T * (2 * (J0 * Z0) / q + 1) : ℕ) : ℝ) * H * q.divisors.card
            + ((Z.filter (fun n => (q : ℤ) ∣ n)).card : ℝ) *
              (2 * ((H : ℝ) * J0 * q.divisors.card / q + 2 * J0))) := by
  classical
  have h := b4_assembled q {1} (fun g hg => by rw [mem_singleton.1 hg]; exact one_dvd q)
    Y lo H hYI hY c hc (fun _ => μ)
    (fun g hg => by
      obtain rfl := mem_singleton.1 hg
      rw [Nat.div_one]; exact hμ) Z J Z0 J0 T hZ hJ hT
  simp only [sum_singleton, Nat.div_one] at h
  refine le_trans ?_ h
  have hm : ∑ b : (ZMod q)ˣ, ∑ z ∈ Z, ∑ j ∈ J, ‖SX Y c b z j‖ ^ 2
      = ∑ β ∈ (univ : Finset (ZMod q)ˣ).map ⟨Units.val, Units.val_injective⟩,
          ∑ z ∈ Z, ∑ j ∈ J, ‖SXg q Y c β z j‖ ^ 2 := by
    rw [Finset.sum_map]; rfl
  rw [hm]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_
    (fun _ _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  intro β hβ
  obtain ⟨u, _, rfl⟩ := mem_map.1 hβ
  simp only [mem_filter, mem_univ, true_and, mem_singleton]
  exact ZMod.val_coe_unit_coprime u

/-! ### The Cauchy step in (B3) -/

/-- **Cauchy in (B3)** (`prop:both`, l. 2214): for nonnegative weights `w` (the expectation over
`p, v`, shifts, and the counting over `z, n, j`),
`(Σ w |S_X| |S_Y|)² ≤ (Σ w |S_X|²)(Σ w |S_Y|²)`. -/
theorem b3_cauchy {ι : Type*} (s : Finset ι) (w FX FY : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) :
    (∑ i ∈ s, w i * |FX i| * |FY i|) ^ 2
      ≤ (∑ i ∈ s, w i * FX i ^ 2) * ∑ i ∈ s, w i * FY i ^ 2 := by
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s
    (fun i hi => mul_nonneg (hw i hi) (sq_nonneg _))
    (fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)) (fun i _ => le_of_eq ?_)
  rw [← sq_abs (FX i), ← sq_abs (FY i)]; ring

/-- Fibrewise bounds add up: `Σ_s w F² ≤ Σ_{a ∈ π(s)} B(a)`. -/
lemma fibre_total_le {ι α : Type*} [DecidableEq α] (s : Finset ι) (w F : ι → ℝ) (π : ι → α)
    (B : α → ℝ) (h : ∀ a ∈ s.image π, ∑ i ∈ s.filter (fun i => π i = a), w i * F i ^ 2 ≤ B a) :
    ∑ i ∈ s, w i * F i ^ 2 ≤ ∑ a ∈ s.image π, B a := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := π) (t := s.image π)
    (fun i hi => mem_image_of_mem π hi)]
  exact Finset.sum_le_sum h

/-- Fibrewise form of the two second moments (`prop:both`, ll. 2201, 2210: (B4) holds "for each
fixed `p, n`" on the `X` side and symmetrically for each fixed `v, z` on the `Y` side): if each
fibre of `πX` has `Σ w |S_X|² ≤ B_X(a)` and each fibre of `πY` has `Σ w |S_Y|² ≤ B_Y(a)`, then
`(Σ w |S_X| |S_Y|)² ≤ (Σ_a B_X(a)) (Σ_a B_Y(a))`. -/
theorem b3_cauchy_fibres {ι αX αY : Type*} [DecidableEq αX] [DecidableEq αY] (s : Finset ι)
    (w FX FY : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) (πX : ι → αX) (πY : ι → αY)
    (BX : αX → ℝ) (BY : αY → ℝ)
    (hX : ∀ a ∈ s.image πX, ∑ i ∈ s.filter (fun i => πX i = a), w i * FX i ^ 2 ≤ BX a)
    (hY : ∀ a ∈ s.image πY, ∑ i ∈ s.filter (fun i => πY i = a), w i * FY i ^ 2 ≤ BY a) :
    (∑ i ∈ s, w i * |FX i| * |FY i|) ^ 2
      ≤ (∑ a ∈ s.image πX, BX a) * ∑ a ∈ s.image πY, BY a := by
  have hX' : ∑ i ∈ s, w i * FX i ^ 2 ≤ ∑ a ∈ s.image πX, BX a := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := πX) (t := s.image πX)
      (fun i hi => mem_image_of_mem πX hi)]
    exact Finset.sum_le_sum hX
  have hY' : ∑ i ∈ s, w i * FY i ^ 2 ≤ ∑ a ∈ s.image πY, BY a := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := πY) (t := s.image πY)
      (fun i hi => mem_image_of_mem πY hi)]
    exact Finset.sum_le_sum hY
  have h0X : 0 ≤ ∑ i ∈ s, w i * FX i ^ 2 :=
    Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)
  have h0Y : 0 ≤ ∑ i ∈ s, w i * FY i ^ 2 :=
    Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)
  exact (b3_cauchy s w FX FY hw).trans (mul_le_mul hX' hY' h0Y (h0X.trans hX'))

/-- **The cost of (B3)** (`prop:both`, ll. 2214–2218): with `H = N/Q²`, `L = A/(gH)` (`g ≥ 1`)
and `W = Q/L`, the normalized (B4) bound `K = C · W · WL · A²/Q` on both second moments gives
`(L²/A⁴) K = C L³W²/(A²Q) = C LQ/A² ≤ C Q³/(AN)`. -/
theorem b3_cost (A N Q g C H L W : ℝ) (hA : 0 < A) (hN : 0 < N) (hQ : 0 < Q) (hg : 1 ≤ g)
    (hC : 0 ≤ C) (hH : H = N / Q ^ 2) (hL : L = A / (g * H)) (hW : W = Q / L) :
    L ^ 2 / A ^ 4 * (C * W * (W * L) * (A ^ 2 / Q)) = C * (L ^ 3 * W ^ 2 / (A ^ 2 * Q)) ∧
      L ^ 3 * W ^ 2 / (A ^ 2 * Q) = L * Q / A ^ 2 ∧
      C * (L * Q / A ^ 2) ≤ C * (Q ^ 3 / (A * N)) := by
  have hHp : 0 < H := by rw [hH]; positivity
  have hLp : 0 < L := by rw [hL]; have : 0 < g := by linarith
                         positivity
  refine ⟨?_, ?_, ?_⟩
  · field_simp
  · rw [hW]; field_simp
  · apply mul_le_mul_of_nonneg_left _ hC
    have hL' : L ≤ A * Q ^ 2 / N := by
      have e : A / (g * (N / Q ^ 2)) = (A * Q ^ 2 / N) / g := by field_simp
      rw [hL, hH, e]; exact div_le_self (by positivity) hg
    calc L * Q / A ^ 2 ≤ (A * Q ^ 2 / N) * Q / A ^ 2 := by gcongr
      _ = Q ^ 3 / (A * N) := by field_simp

/-- **(B3) from (B4)** (`prop:both`, ll. 2214–2218: "Cauchy in (B3) now gives the cost
`≺ L³W²/(A²Q) = LQ/A² ≤ Q³/(AN)`"). Let `w ≥ 0` be the weights of (B3) (expectation over
`p, v`, shifts; counting over `z, n, j`), and suppose the fibrewise (B4) bounds `B_X` (fibres
`(p, n)`) and `B_Y` (fibres `(v, z)`) add up to at most `K = C · W · WL · A²/Q` on each side.
With `H = N/Q²`, `L = A/(gH)`, `g ≥ 1`, `W = Q/L`:
`(L²/A⁴) Σ w |S_X| |S_Y| ≤ C · LQ/A² ≤ C · Q³/(AN)`. -/
theorem b3_from_b4 {ι αX αY : Type*} [DecidableEq αX] [DecidableEq αY] (s : Finset ι)
    (w FX FY : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) (πX : ι → αX) (πY : ι → αY)
    (BX : αX → ℝ) (BY : αY → ℝ)
    (hX : ∀ a ∈ s.image πX, ∑ i ∈ s.filter (fun i => πX i = a), w i * FX i ^ 2 ≤ BX a)
    (hY : ∀ a ∈ s.image πY, ∑ i ∈ s.filter (fun i => πY i = a), w i * FY i ^ 2 ≤ BY a)
    (A N Q g C H L W : ℝ) (hA : 0 < A) (hN : 0 < N) (hQ : 0 < Q) (hg : 1 ≤ g) (hC : 0 ≤ C)
    (hH : H = N / Q ^ 2) (hL : L = A / (g * H)) (hW : W = Q / L)
    (hKX : ∑ a ∈ s.image πX, BX a ≤ C * W * (W * L) * (A ^ 2 / Q))
    (hKY : ∑ a ∈ s.image πY, BY a ≤ C * W * (W * L) * (A ^ 2 / Q)) :
    L ^ 2 / A ^ 4 * ∑ i ∈ s, w i * |FX i| * |FY i| ≤ C * (L * Q / A ^ 2) ∧
      C * (L * Q / A ^ 2) ≤ C * (Q ^ 3 / (A * N)) := by
  obtain ⟨e1, e2, e3⟩ := b3_cost A N Q g C H L W hA hN hQ hg hC hH hL hW
  refine ⟨?_, e3⟩
  have hHp : 0 < H := by rw [hH]; positivity
  have hLp : 0 < L := by
    rw [hL]; have : 0 < g := by linarith
    positivity
  have hWp : 0 < W := by rw [hW]; positivity
  set K := C * W * (W * L) * (A ^ 2 / Q) with hK
  have hK0 : 0 ≤ K := by positivity
  set S := ∑ i ∈ s, w i * |FX i| * |FY i| with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i hi =>
    mul_nonneg (mul_nonneg (hw i hi) (abs_nonneg _)) (abs_nonneg _)
  have hX' := fibre_total_le s w FX πX BX hX
  have hY' := fibre_total_le s w FY πY BY hY
  have h0X : 0 ≤ ∑ i ∈ s, w i * FX i ^ 2 :=
    Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)
  have h0Y : 0 ≤ ∑ i ∈ s, w i * FY i ^ 2 :=
    Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)
  have hSK : S ^ 2 ≤ K ^ 2 := by
    rw [sq K]
    exact (b3_cauchy s w FX FY hw).trans
      (mul_le_mul (hX'.trans hKX) (hY'.trans hKY) h0Y hK0)
  have hSK' : S ≤ K := by nlinarith
  calc L ^ 2 / A ^ 4 * S ≤ L ^ 2 / A ^ 4 * K := mul_le_mul_of_nonneg_left hSK' (by positivity)
    _ = C * (L * Q / A ^ 2) := by rw [hK, e1, e2]

/-! ### Axioms -/

#print axioms SXg_gcd_reduce
#print axioms b4_assembled
#print axioms b4_units
#print axioms b3_from_b4

end DigitSums.H1.RedM
