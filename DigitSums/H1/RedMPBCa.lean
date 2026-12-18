import Mathlib
import DigitSums.H1.RedMPropBoth
import DigitSums.H1.RedMB16

/-!
# B-17 core, part A: generic glue lemmas (class multiplicities, factor counts, gcd classes,
zero lifts, the per-side marginal domination)

Everything here is explicit (no asymptotics). Rigor: proved in Lean (standard axioms).
-/

open Finset
open scoped BigOperators ComplexConjugate

noncomputable section

namespace DigitSums.H1.RedM

namespace B17C

open B17 B16

set_option linter.unusedSectionVars false

instance neZero_max_one (n : ℕ) : NeZero (max n 1) := ⟨by omega⟩

/-! ### Class multiplicities -/

lemma unit_inv_inj {m : ℕ} (a b : ZMod m) (ha : IsUnit a) (hb : IsUnit b) (h : a⁻¹ = b⁻¹) :
    a = b := by
  have h1 : a * a⁻¹ = 1 := ZMod.mul_inv_of_unit a ha
  have h2 : b⁻¹ * b = 1 := ZMod.inv_mul_of_unit b hb
  calc a = a * (b⁻¹ * b) := by rw [h2, mul_one]
    _ = (a * a⁻¹) * b := by rw [h, mul_assoc]
    _ = b := by rw [h1, one_mul]

/-- At most `2H/m + 1` vertices of an interval of length `H` have a given inverse modulo `m`. -/
lemma class_mult (m : ℕ) [NeZero m] (Y : Finset ℤ) (lo : ℤ) (H : ℕ)
    (hYI : ∀ y ∈ Y, lo ≤ y ∧ y ≤ lo + H) (hU : ∀ y ∈ Y, IsUnit (y : ZMod m)) (r : ZMod m) :
    (Y.filter (fun y : ℤ => ((y : ZMod m))⁻¹ = r)).card ≤ 2 * H / m + 1 := by
  classical
  by_cases hne : (Y.filter (fun y : ℤ => ((y : ZMod m))⁻¹ = r)).Nonempty
  · obtain ⟨y0, hy0⟩ := hne
    obtain ⟨hy0Y, hy0r⟩ := mem_filter.1 hy0
    refine le_trans (card_le_card ?_) (b8_card_class m Y lo H hYI y0 hy0Y)
    intro y hy
    obtain ⟨hyY, hyr⟩ := mem_filter.1 hy
    refine mem_filter.2 ⟨hyY, ?_⟩
    exact unit_inv_inj _ _ (hU y0 hy0Y) (hU y hyY) (hy0r.trans hyr.symm)
  · rw [not_nonempty_iff_eq_empty.1 hne]; simp

/-- Real form: `≤ 2H/m + 1`. -/
lemma class_mult_real (m : ℕ) [NeZero m] (Y : Finset ℤ) (lo : ℤ) (H : ℕ)
    (hYI : ∀ y ∈ Y, lo ≤ y ∧ y ≤ lo + H) (hU : ∀ y ∈ Y, IsUnit (y : ZMod m)) (r : ZMod m) :
    ((Y.filter (fun y : ℤ => ((y : ZMod m))⁻¹ = r)).card : ℝ) ≤ 2 * H / m + 1 := by
  have h := class_mult m Y lo H hYI hU r
  have hm : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have h2 : (((2 * H / m : ℕ)) : ℝ) ≤ 2 * H / m := by
    rw [le_div_iff₀ hm]
    have := Nat.div_mul_le_self (2 * H) m
    exact_mod_cast this
  calc _ ≤ (((2 * H / m + 1 : ℕ)) : ℝ) := by exact_mod_cast h
    _ = ((2 * H / m : ℕ) : ℝ) + 1 := by push_cast; ring
    _ ≤ _ := by linarith

/-! ### Factor counts -/

/-- Nonzero integer factorizations `m = j z`: at most `2 τ(|m|)`. -/
lemma factor_count (Z J : Finset ℤ) (hZ : ∀ z ∈ Z, z ≠ 0) (hJ : ∀ j ∈ J, j ≠ 0) (m : ℤ) :
    ((Z ×ˢ J).filter (fun p => p.2 * p.1 = m)).card ≤ 2 * m.natAbs.divisors.card := by
  classical
  by_cases hm : m = 0
  · have : (Z ×ˢ J).filter (fun p => p.2 * p.1 = m) = ∅ := by
      ext p
      simp only [mem_filter, mem_product, Finset.notMem_empty, iff_false, not_and]
      rintro ⟨hz, hj⟩ h
      rw [hm] at h
      rcases mul_eq_zero.1 h with h | h
      · exact hJ _ hj h
      · exact hZ _ hz h
    rw [this]; simp
  · have hcard := card_le_card_of_injOn (s := (Z ×ˢ J).filter (fun p => p.2 * p.1 = m))
      (t := m.natAbs.divisors ×ˢ (univ : Finset Bool))
      (fun p => (p.1.natAbs, decide (0 < p.1))) ?_ ?_
    · rw [card_product, card_univ, Fintype.card_bool] at hcard
      linarith
    · intro p hp
      simp only [coe_filter, mem_product, Set.mem_setOf_eq] at hp
      simp only [coe_product, coe_univ, Set.mem_prod, mem_coe, Set.mem_univ, and_true,
        Nat.mem_divisors]
      refine ⟨?_, Int.natAbs_ne_zero.2 hm⟩
      rw [← hp.2, Int.natAbs_mul]
      exact Dvd.intro_left _ rfl
    · intro p hp p' hp' h
      simp only [coe_filter, mem_product, Set.mem_setOf_eq] at hp hp'
      simp only [Prod.mk.injEq] at h
      have h1 : p.1 = p'.1 := by
        have hp1 := hZ _ hp.1.1
        have hp1' := hZ _ hp'.1.1
        rcases Int.natAbs_eq_natAbs_iff.1 h.1 with e | e
        · exact e
        · exfalso
          have hd := h.2
          rcases lt_or_gt_of_ne hp1 with hl | hl
          · have : ¬ (0 < p.1) := by omega
            have h3 : 0 < p'.1 := by omega
            simp [this, h3] at hd
          · have h3 : ¬ (0 < p'.1) := by omega
            simp [hl, h3] at hd
      have h2 : p.2 = p'.2 := by
        have e1 := hp.2
        have e2 := hp'.2
        rw [h1] at e1
        have hne := hZ _ hp'.1.1
        exact mul_right_cancel₀ hne (e1.trans e2.symm)
      exact Prod.ext h1 h2

/-- The multiplicity `T` of `b4_assembled`, from a divisor bound on `[1, J₀ Z₀]`. -/
lemma factor_count_le (Z J : Finset ℤ) (Z0 J0 T : ℕ) (hZ : ∀ z ∈ Z, z ≠ 0 ∧ |z| ≤ Z0)
    (hJ : ∀ j ∈ J, j ≠ 0 ∧ |j| ≤ J0)
    (hτ : ∀ n : ℕ, 1 ≤ n → n ≤ J0 * Z0 → 2 * n.divisors.card ≤ T) (m : ℤ) :
    ((Z ×ˢ J).filter (fun p => p.2 * p.1 = m)).card ≤ T := by
  classical
  by_cases hne : ((Z ×ˢ J).filter (fun p => p.2 * p.1 = m)).Nonempty
  · obtain ⟨p, hp⟩ := hne
    obtain ⟨hpZJ, hpm⟩ := mem_filter.1 hp
    obtain ⟨hpZ, hpJ⟩ := mem_product.1 hpZJ
    have hz := hZ _ hpZ
    have hj := hJ _ hpJ
    have hm1 : 1 ≤ m.natAbs := by
      rw [← hpm, Int.natAbs_mul]
      exact Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (Int.natAbs_ne_zero.2 hj.1)
        (Int.natAbs_ne_zero.2 hz.1))
    have hm2 : m.natAbs ≤ J0 * Z0 := by
      rw [← hpm, Int.natAbs_mul]
      have a1 : p.2.natAbs ≤ J0 := by
        have := hj.2; rw [Int.abs_eq_natAbs] at this; exact_mod_cast this
      have a2 : p.1.natAbs ≤ Z0 := by
        have := hz.2; rw [Int.abs_eq_natAbs] at this; exact_mod_cast this
      exact Nat.mul_le_mul a1 a2
    exact (factor_count Z J (fun z h => (hZ z h).1) (fun j h => (hJ j h).1) m).trans
      (hτ _ hm1 hm2)
  · rw [not_nonempty_iff_eq_empty.1 hne]; simp

/-- Pairs `(p, n)` with `p |n| = m`: at most `2 τ(m)`. -/
lemma pair_count_le (Pset : Finset ℕ) (Nl : Finset ℤ) (X0 T0 : ℕ)
    (hP : ∀ p ∈ Pset, 0 < p) (hN : ∀ n ∈ Nl, n ≠ 0)
    (hX : ∀ p ∈ Pset, ∀ n ∈ Nl, p * n.natAbs ≤ X0)
    (hτ : ∀ n : ℕ, 1 ≤ n → n ≤ X0 → 2 * n.divisors.card ≤ T0) (m : ℕ) :
    ((Pset ×ˢ Nl).filter (fun pn => pn.1 * pn.2.natAbs = m)).card ≤ T0 := by
  classical
  by_cases hne : ((Pset ×ˢ Nl).filter (fun pn => pn.1 * pn.2.natAbs = m)).Nonempty
  · obtain ⟨p0, hp0⟩ := hne
    obtain ⟨hp0PN, hp0m⟩ := mem_filter.1 hp0
    obtain ⟨hp0P, hp0N⟩ := mem_product.1 hp0PN
    have hm1 : 1 ≤ m := by
      rw [← hp0m]
      exact Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (hP _ hp0P).ne'
        (Int.natAbs_ne_zero.2 (hN _ hp0N)))
    have hm2 : m ≤ X0 := hp0m ▸ hX _ hp0P _ hp0N
    refine le_trans ?_ (hτ m hm1 hm2)
    have hcard := card_le_card_of_injOn (s := (Pset ×ˢ Nl).filter (fun pn => pn.1 * pn.2.natAbs = m))
      (t := m.divisors ×ˢ (univ : Finset Bool))
      (fun pn => (pn.1, decide (0 < pn.2))) ?_ ?_
    · rw [card_product, card_univ, Fintype.card_bool] at hcard
      linarith
    · intro pn hpn
      simp only [coe_filter, mem_product, Set.mem_setOf_eq] at hpn
      simp only [coe_product, coe_univ, Set.mem_prod, mem_coe, Set.mem_univ, and_true,
        Nat.mem_divisors]
      exact ⟨Dvd.intro _ hpn.2, by omega⟩
    · intro pn hpn pn' hpn' h
      simp only [coe_filter, mem_product, Set.mem_setOf_eq] at hpn hpn'
      simp only [Prod.mk.injEq] at h
      have hp0' : 0 < pn'.1 := hP _ hpn'.1.1
      have habs : pn.2.natAbs = pn'.2.natAbs := by
        have e := hpn.2.trans hpn'.2.symm
        rw [h.1] at e
        exact Nat.eq_of_mul_eq_mul_left hp0' e
      have hn1 := hN _ hpn.1.2
      have hn2 := hN _ hpn'.1.2
      have h2 : pn.2 = pn'.2 := by
        rcases Int.natAbs_eq_natAbs_iff.1 habs with e | e
        · exact e
        · exfalso
          have hd := h.2
          rcases lt_or_gt_of_ne hn1 with hl | hl
          · have : ¬ (0 < pn.2) := by omega
            have h3 : 0 < pn'.2 := by omega
            simp [this, h3] at hd
          · have h3 : ¬ (0 < pn'.2) := by omega
            simp [hl, h3] at hd
      exact Prod.ext h.1 h2
  · rw [not_nonempty_iff_eq_empty.1 hne]; simp

/-! ### The vertex sets -/

lemma unitsZ_dy_eq_cbox (A : ℝ) (hA : 0 ≤ A) (q : ℕ) :
    unitsZ (Spec.dy A) q = cbox q (⌊A⌋₊ + 1) ⌊2 * A⌋₊ := by
  ext x
  simp only [unitsZ, cbox, mem_image, mem_map, mem_filter, mem_Icc, Spec.dy, mem_range,
    Nat.castEmbedding_apply]
  constructor
  · rintro ⟨n, ⟨⟨h1, h2⟩, h3⟩, rfl⟩
    refine ⟨n, ⟨⟨?_, by omega⟩, h3⟩, rfl⟩
    exact Nat.floor_lt hA |>.2 h2
  · rintro ⟨n, ⟨⟨h1, h2⟩, h3⟩, rfl⟩
    refine ⟨n, ⟨⟨by omega, ?_⟩, h3⟩, rfl⟩
    exact (Nat.floor_lt hA).1 h1

lemma unitsZ_unit (X : Finset ℕ) (q : ℕ) (y : ℤ) (hy : y ∈ unitsZ X q) : IsUnit (y : ZMod q) :=
  unitsZ_isUnit X q y hy

lemma unitsZ_interval (A : ℝ) (hA : 0 ≤ A) (q : ℕ) (y : ℤ) (hy : y ∈ unitsZ (Spec.dy A) q) :
    ((⌊A⌋₊ + 1 : ℕ) : ℤ) ≤ y ∧ y ≤ ((⌊A⌋₊ + 1 : ℕ) : ℤ) + ((⌊2 * A⌋₊ - (⌊A⌋₊ + 1) : ℕ) : ℤ) := by
  rw [unitsZ_dy_eq_cbox A hA q] at hy
  obtain ⟨n, rfl, h1, h2, -⟩ := mem_cbox q _ _ y hy
  constructor
  · exact_mod_cast h1
  · have : n ≤ (⌊A⌋₊ + 1) + (⌊2 * A⌋₊ - (⌊A⌋₊ + 1)) := by omega
    exact_mod_cast this

/-! ### Gcd classes of multipliers -/

/-- The admissible multiplier gcds: powers of two dividing `q`. -/
def twoG (q : ℕ) : Finset ℕ := q.divisors.filter (fun d => 2 ^ Nat.log 2 d = d)

lemma twoG_dvd (q d : ℕ) (h : d ∈ twoG q) : d ∣ q := (Nat.mem_divisors.1 (mem_filter.1 h).1).1

lemma twoG_pow (q d : ℕ) (h : d ∈ twoG q) : ∃ e : ℕ, 2 ^ e = d := ⟨_, (mem_filter.1 h).2⟩

lemma twoG_pos (q d : ℕ) (h : d ∈ twoG q) : 0 < d := by
  obtain ⟨e, rfl⟩ := twoG_pow q d h; positivity

lemma mem_twoG (q e : ℕ) (hq : q ≠ 0) (h : 2 ^ e ∣ q) : 2 ^ e ∈ twoG q := by
  refine mem_filter.2 ⟨Nat.mem_divisors.2 ⟨h, hq⟩, ?_⟩
  rw [Nat.log_pow (by norm_num)]

lemma twoG_card (q : ℕ) : (twoG q).card ≤ q.divisors.card := card_filter_le _ _

/-- The class reduction for every frequency in `J` (`prop:both`, l. 2210 / l. 2241). -/
theorem sum_class_reduce (q e q' : ℕ) [NeZero q] [NeZero q'] (he : 0 < e) (hq : q = e * q')
    (Y : Finset ℤ) (hY : ∀ y ∈ Y, IsUnit (y : ZMod q)) (c : ℤ → ℤ → ℂ) (Nl J : Finset ℤ) :
    ∑ β ∈ univ.filter (fun β : ZMod q => Nat.gcd β.val q = e),
        ∑ n ∈ Nl, ∑ j ∈ J, ‖SXg q Y c β n j‖ ^ 2
      ≤ ∑ u : (ZMod q')ˣ, ∑ n ∈ Nl.filter (fun n : ℤ => (e : ℤ) ∣ n),
          ∑ j ∈ J, ‖SXg q' Y c (u : ZMod q') (n / e) j‖ ^ 2 := by
  classical
  subst hq
  refine sum_gcd_class_le e q' he _ (fun b' => ∑ n ∈ Nl.filter (fun n : ℤ => (e : ℤ) ∣ n),
    ∑ j ∈ J, ‖SXg q' Y c b' (n / e) j‖ ^ 2)
    (fun _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) ?_
  intro b' _
  rw [sum_filter]
  refine sum_congr rfl fun n _ => ?_
  simp_rw [SXg_gcd_reduce e q' he Y hY c b' n]
  split_ifs <;> simp

/-- The zero lift with unit multipliers, all nonzero frequencies (B-12b + `sum_j_sym_le`). -/
theorem zero_lift_units (q : ℕ) [NeZero q] (Y : Finset ℤ) (lo : ℤ) (H : ℕ)
    (hYI : ∀ y ∈ Y, lo ≤ y ∧ y ≤ lo + H) (hY : ∀ y ∈ Y, IsUnit (y : ZMod q))
    (c : ℤ → ℤ → ℂ) (hc : ∀ y y', ‖c y y'‖ ≤ 1) (μ : ℕ)
    (hμ : ∀ r : ZMod q, (Y.filter (fun y : ℤ => ((y : ZMod q))⁻¹ = r)).card ≤ μ)
    (J : Finset ℤ) (J0 : ℕ) (hJ : ∀ j ∈ J, j ≠ 0 ∧ |j| ≤ J0) :
    ∑ u : (ZMod q)ˣ, ∑ j ∈ J, ‖SXg q Y c (u : ZMod q) 0 j‖ ^ 2
      ≤ (μ : ℝ) ^ 2 * q * Y.card * (2 * ((H : ℝ) * J0 * q.divisors.card / q + 2 * J0)) := by
  classical
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hunits : ∀ (f : ZMod q → ℝ), (∀ b, 0 ≤ f b) →
      ∑ u : (ZMod q)ˣ, f u ≤ ∑ b : ZMod q, f b := by
    intro f hf
    have hm : ∑ u : (ZMod q)ˣ, f u
        = ∑ b ∈ (univ : Finset (ZMod q)ˣ).map ⟨Units.val, Units.val_injective⟩, f b := by
      rw [Finset.sum_map]; rfl
    rw [hm]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun b _ _ => hf b)
  have hj : ∀ j : ℤ, ∑ b : ZMod q, ‖zeroLiftSum q Y (zeroCoef q Y c) j b‖ ^ 2
      ≤ (μ : ℝ) ^ 2 * ((q : ℝ) * (Y.card * ((H : ℝ) / (q / Int.gcd j q : ℕ) + 2))) :=
    fun j => zero_lift_mean_square_mu q Y lo H hYI hY _ μ (Nat.cast_nonneg _)
      (norm_zeroCoef_le q Y c hc μ hμ) j
  have hsj := sum_j_sym_le q H J0 hq J hJ
  calc ∑ u : (ZMod q)ˣ, ∑ j ∈ J, ‖SXg q Y c (u : ZMod q) 0 j‖ ^ 2
      = ∑ j ∈ J, ∑ u : (ZMod q)ˣ, ‖zeroLiftSum q Y (zeroCoef q Y c) j (u : ZMod q)‖ ^ 2 := by
        rw [Finset.sum_comm]
        refine sum_congr rfl fun j _ => sum_congr rfl fun u _ => ?_
        rw [SXg_zero_lift q Y c u 0 j (by simp)]
    _ ≤ ∑ j ∈ J, (μ : ℝ) ^ 2 * ((q : ℝ) * (Y.card * ((H : ℝ) / (q / Int.gcd j q : ℕ) + 2))) :=
        sum_le_sum fun j _ => (hunits _ (fun _ => sq_nonneg _)).trans (hj j)
    _ = (μ : ℝ) ^ 2 * q * Y.card * ∑ j ∈ J, ((H : ℝ) / (q / Int.gcd j q : ℕ) + 2) := by
        rw [mul_sum]; refine sum_congr rfl fun j _ => by ring
    _ ≤ _ := by gcongr


/-- Splitting the multipliers by their gcd. -/
lemma sum_gcdG_split (q : ℕ) [NeZero q] (G : Finset ℕ) (F : ZMod q → ℝ) :
    ∑ β ∈ univ.filter (fun β : ZMod q => Nat.gcd β.val q ∈ G), F β
      = ∑ e ∈ G, ∑ β ∈ univ.filter (fun β : ZMod q => Nat.gcd β.val q = e), F β := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun β : ZMod q => Nat.gcd β.val q) (t := G)
    (fun β hβ => (mem_filter.1 hβ).2)]
  refine sum_congr rfl fun e he => ?_
  congr 1
  ext β; simp only [mem_filter, mem_univ, true_and]
  constructor
  · exact fun h => h.2
  · intro h; exact ⟨h ▸ he, h⟩

lemma units_of_dvd (q e q' : ℕ) (hq : q = e * q') (Y : Finset ℤ)
    (hY : ∀ y ∈ Y, IsUnit (y : ZMod q)) : ∀ y ∈ Y, IsUnit (y : ZMod q') := by
  intro y hy
  have := (hY y hy).map (ZMod.castHom (Dvd.intro_left e hq.symm : q' ∣ q) (ZMod q'))
  rwa [map_intCast] at this

/-- **(B4) on one side, any admissible gcd class, all lifts `|z| ≤ W₀` (zero included) and
all frequencies `0 < |j| ≤ J₀`**: `b4_assembled` on the nonzero lifts, `zero_lift_units` after the
class reduction on the zero lift. -/
theorem jne0_class (q : ℕ) [NeZero q] (G : Finset ℕ) (hG : ∀ e ∈ G, e ∣ q)
    (hGpos : ∀ e ∈ G, 0 < e) (Y : Finset ℤ)
    (lo : ℤ) (H : ℕ) (hYI : ∀ y ∈ Y, lo ≤ y ∧ y ≤ lo + H) (hY : ∀ y ∈ Y, IsUnit (y : ZMod q))
    (c : ℤ → ℤ → ℂ) (hc : ∀ y y', ‖c y y'‖ ≤ 1) (μ : ℕ)
    (hμ : ∀ e ∈ G, ∀ q' : ℕ, q = e * q' → ∀ r : ZMod q',
      (Y.filter (fun y : ℤ => ((y : ZMod q'))⁻¹ = r)).card ≤ μ)
    (W0 J0 T : ℕ) (hWq : W0 < q)
    (hτT : ∀ n : ℕ, 1 ≤ n → n ≤ J0 * W0 → 2 * n.divisors.card ≤ T) (τ0 : ℝ)
    (hτ0 : ∀ e ∈ G, ((q / e).divisors.card : ℝ) ≤ τ0) :
    ∑ β ∈ univ.filter (fun β : ZMod q => Nat.gcd β.val q ∈ G),
        ∑ z ∈ Icc (-(W0 : ℤ)) W0, ∑ j ∈ (Icc (-(J0 : ℤ)) J0).filter (fun j => j ≠ 0),
          ‖SXg q Y c β z j‖ ^ 2
      ≤ G.card * (μ : ℝ) ^ 2 * Y.card * (2 * q * ((T * (2 * (J0 * W0) / q + 1) : ℕ) : ℝ) * H * τ0
          + 2 * H * J0 * τ0 + 4 * q * J0) := by
  classical
  have hq0 : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  set Jn := (Icc (-(J0 : ℤ)) J0).filter (fun j => j ≠ 0) with hJn
  set Zn := (Icc (-(W0 : ℤ)) W0).filter (fun z => z ≠ 0) with hZn
  have hJ : ∀ j ∈ Jn, j ≠ 0 ∧ |j| ≤ J0 := by
    intro j hj; obtain ⟨h1, h2⟩ := mem_filter.1 hj
    exact ⟨h2, abs_le.2 (mem_Icc.1 h1)⟩
  have hZ : ∀ z ∈ Zn, z ≠ 0 ∧ |z| ≤ W0 := by
    intro z hz; obtain ⟨h1, h2⟩ := mem_filter.1 hz
    exact ⟨h2, abs_le.2 (mem_Icc.1 h1)⟩
  have hsplitZ : ∀ β : ZMod q, ∑ z ∈ Icc (-(W0 : ℤ)) W0, ∑ j ∈ Jn, ‖SXg q Y c β z j‖ ^ 2
      = ∑ j ∈ Jn, ‖SXg q Y c β 0 j‖ ^ 2 + ∑ z ∈ Zn, ∑ j ∈ Jn, ‖SXg q Y c β z j‖ ^ 2 := by
    intro β
    rw [← sum_filter_add_sum_filter_not (Icc (-(W0 : ℤ)) W0) (fun z => z = 0)]
    congr 1
    have : (Icc (-(W0 : ℤ)) W0).filter (fun z => z = 0) = {0} := by
      ext z; simp only [mem_filter, mem_Icc, mem_singleton]
      constructor
      · exact fun h => h.2
      · intro h; subst h; exact ⟨⟨by omega, by omega⟩, rfl⟩
    rw [this, sum_singleton]
  simp_rw [hsplitZ]
  rw [sum_add_distrib]
  -- nonzero lifts
  have hμ' : ∀ e ∈ G, ∀ r : ZMod (q / e),
      (Y.filter (fun y : ℤ => ((y : ZMod (q / e)))⁻¹ = r)).card ≤ (fun _ => μ) e := by
    intro e he r
    exact hμ e he (q / e) (Nat.mul_div_cancel' (hG e he)).symm r
  have hT : ∀ m : ℤ, ((Zn ×ˢ Jn).filter (fun p => p.2 * p.1 = m)).card ≤ T :=
    factor_count_le Zn Jn W0 J0 T hZ hJ hτT
  have hnz := b4_assembled q G hG Y lo H hYI hY c hc (fun _ => μ) hμ' Zn Jn W0 J0 T
    (fun n hn => (hZ n hn).2) hJ hT
  have hZ00 : Zn.filter (fun n => (q : ℤ) ∣ n) = ∅ := by
    ext n
    simp only [mem_filter, Finset.notMem_empty, iff_false, not_and]
    intro hn hdvd
    obtain ⟨hn0, hnW⟩ := hZ n hn
    obtain ⟨k, hk⟩ := hdvd
    have hk0 : k ≠ 0 := by rintro rfl; simp at hk; exact hn0 hk
    have : (q : ℤ) ≤ |n| := by
      rw [hk, abs_mul, abs_of_pos (by exact_mod_cast hq0 : (0 : ℤ) < q)]
      have : 1 ≤ |k| := Int.one_le_abs hk0
      nlinarith
    have : (q : ℤ) ≤ W0 := this.trans hnW
    omega
  simp only [hZ00, card_empty, Nat.cast_zero, zero_mul, add_zero] at hnz
  have hnz' : ∑ β ∈ univ.filter (fun β : ZMod q => Nat.gcd β.val q ∈ G),
        ∑ z ∈ Zn, ∑ j ∈ Jn, ‖SXg q Y c β z j‖ ^ 2
      ≤ G.card * (μ : ℝ) ^ 2 * Y.card *
          (2 * q * ((T * (2 * (J0 * W0) / q + 1) : ℕ) : ℝ) * H * τ0) := by
    refine hnz.trans ?_
    rw [show (G.card : ℝ) * (μ : ℝ) ^ 2 * Y.card *
          (2 * q * ((T * (2 * (J0 * W0) / q + 1) : ℕ) : ℝ) * H * τ0)
        = ∑ _e ∈ G, (q : ℝ) * (μ : ℝ) ^ 2 * Y.card *
          (2 * ((T * (2 * (J0 * W0) / q + 1) : ℕ) : ℝ) * H * τ0) by
      rw [sum_const, nsmul_eq_mul]; ring]
    refine sum_le_sum fun e he => ?_
    have hqe : ((q / e : ℕ) : ℝ) ≤ q := by exact_mod_cast Nat.div_le_self q e
    have hτ := hτ0 e he
    calc ((q / e : ℕ) : ℝ) * ((fun _ => μ) e : ℝ) ^ 2 * Y.card *
          (2 * ((T * (2 * (J0 * W0) / q + 1) : ℕ) : ℝ) * H * (q / e).divisors.card)
        ≤ (q : ℝ) * (μ : ℝ) ^ 2 * Y.card *
          (2 * ((T * (2 * (J0 * W0) / q + 1) : ℕ) : ℝ) * H * (q / e).divisors.card) := by
          gcongr
      _ ≤ _ := by gcongr
  -- the zero lift
  have hzero : ∑ β ∈ univ.filter (fun β : ZMod q => Nat.gcd β.val q ∈ G),
        ∑ j ∈ Jn, ‖SXg q Y c β 0 j‖ ^ 2
      ≤ G.card * (μ : ℝ) ^ 2 * Y.card * (2 * H * J0 * τ0 + 4 * q * J0) := by
    rw [sum_gcdG_split]
    rw [show (G.card : ℝ) * (μ : ℝ) ^ 2 * Y.card * (2 * H * J0 * τ0 + 4 * q * J0)
        = ∑ _e ∈ G, (μ : ℝ) ^ 2 * Y.card * (2 * H * J0 * τ0 + 4 * q * J0) by
      rw [sum_const, nsmul_eq_mul]; ring]
    refine sum_le_sum fun e he => ?_
    have hdiv := hG e he
    have he0 := hGpos e he
    have hq' : q = e * (q / e) := (Nat.mul_div_cancel' hdiv).symm
    have hq'0 : q / e ≠ 0 := by
      intro h; rw [h, mul_zero] at hq'; exact (NeZero.ne q) hq'
    have : NeZero (q / e) := ⟨hq'0⟩
    have h1 := sum_class_reduce q e (q / e) he0 hq' Y hY c {0} Jn
    simp only [sum_singleton] at h1
    have hfil : ({0} : Finset ℤ).filter (fun n : ℤ => (e : ℤ) ∣ n) = {0} := by
      ext n; simp only [mem_filter, mem_singleton]
      constructor
      · exact fun h => h.1
      · intro h; subst h; exact ⟨rfl, dvd_zero _⟩
    rw [hfil] at h1
    simp only [sum_singleton, EuclideanDomain.zero_div] at h1
    have h2 := zero_lift_units (q / e) Y lo H hYI (units_of_dvd q e (q / e) hq' Y hY) c hc μ
      (hμ e he (q / e) hq') Jn J0 hJ
    refine h1.trans (h2.trans ?_)
    have hqe : ((q / e : ℕ) : ℝ) ≤ q := by exact_mod_cast Nat.div_le_self q e
    have hqe0 : (0 : ℝ) < ((q / e : ℕ) : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hq'0
    have hτ := hτ0 e he
    generalize ((q / e : ℕ) : ℝ) = x at hqe hqe0 ⊢
    generalize (((q / e).divisors.card : ℕ) : ℝ) = t at hτ ⊢
    have e1 : (μ : ℝ) ^ 2 * x * Y.card * (2 * ((H : ℝ) * J0 * t / x + 2 * J0))
        = (μ : ℝ) ^ 2 * Y.card * (2 * (H * J0 * t / x * x) + 4 * x * J0) := by ring
    rw [e1, div_mul_cancel₀ _ hqe0.ne']
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
    have h3 : 2 * ((H : ℝ) * J0 * t) ≤ 2 * H * J0 * τ0 := by
      have := mul_le_mul_of_nonneg_left hτ
        (mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg H)) (Nat.cast_nonneg J0))
      linarith
    have h4 : 4 * x * (J0 : ℝ) ≤ 4 * q * J0 := by
      have := mul_le_mul_of_nonneg_left hqe
        (mul_nonneg zero_le_four (Nat.cast_nonneg J0) : (0 : ℝ) ≤ 4 * J0)
      linarith
    linarith
  calc _ ≤ G.card * (μ : ℝ) ^ 2 * Y.card * (2 * H * J0 * τ0 + 4 * q * J0)
        + G.card * (μ : ℝ) ^ 2 * Y.card *
          (2 * q * ((T * (2 * (J0 * W0) / q + 1) : ℕ) : ℝ) * H * τ0) := add_le_add hzero hnz'
    _ = _ := by ring


/-! ### The lift `0` with a gcd class: the trivial bound `μ |Y|` -/

lemma sxg_zero_unit_le (q : ℕ) [NeZero q] (Y : Finset ℤ) (c : ℤ → ℤ → ℂ)
    (hc : ∀ y y', ‖c y y'‖ ≤ 1) (μ : ℕ)
    (hμ : ∀ r : ZMod q, (Y.filter (fun y : ℤ => ((y : ZMod q))⁻¹ = r)).card ≤ μ)
    (b : ZMod q) (hb : IsUnit b) (j : ℤ) :
    ‖SXg q Y c b 0 j‖ ≤ μ * Y.card := by
  classical
  unfold SXg
  calc _ ≤ ∑ y ∈ Y, ∑ y' ∈ Y, ‖if ((0 : ℤ) : ZMod q) = b * (((y' : ZMod q))⁻¹ - ((y : ZMod q))⁻¹)
          then c y y' * psi q ((j : ZMod q) * b * ((y : ZMod q))⁻¹) else 0‖ :=
        (norm_sum_le _ _).trans (sum_le_sum fun y _ => norm_sum_le _ _)
    _ ≤ ∑ y ∈ Y, ∑ y' ∈ Y, (if ((y' : ZMod q))⁻¹ = ((y : ZMod q))⁻¹ then (1 : ℝ) else 0) := by
        refine sum_le_sum fun y _ => sum_le_sum fun y' _ => ?_
        by_cases h : ((0 : ℤ) : ZMod q) = b * (((y' : ZMod q))⁻¹ - ((y : ZMod q))⁻¹)
        · rw [if_pos h]
          have h' : ((y' : ZMod q))⁻¹ = ((y : ZMod q))⁻¹ := by
            rw [Int.cast_zero, eq_comm, hb.mul_right_eq_zero, sub_eq_zero] at h
            exact h
          rw [if_pos h', norm_mul, AddChar.norm_apply, mul_one]
          exact hc y y'
        · rw [if_neg h, norm_zero]; split_ifs <;> norm_num
    _ = ∑ y ∈ Y, ((Y.filter (fun y' : ℤ => ((y' : ZMod q))⁻¹ = ((y : ZMod q))⁻¹)).card : ℝ) := by
        refine sum_congr rfl fun y _ => ?_
        rw [sum_boole]
    _ ≤ ∑ _y ∈ Y, (μ : ℝ) := sum_le_sum fun y _ => by exact_mod_cast hμ _
    _ = μ * Y.card := by rw [sum_const, nsmul_eq_mul]; ring

lemma sxg_zero_class_aux (q e q' : ℕ) [NeZero q] [NeZero q'] (he : 0 < e) (hq : q = e * q')
    (Y : Finset ℤ) (hY : ∀ y ∈ Y, IsUnit (y : ZMod q)) (c : ℤ → ℤ → ℂ)
    (hc : ∀ y y', ‖c y y'‖ ≤ 1) (μ : ℕ)
    (hμ : ∀ r : ZMod q', (Y.filter (fun y : ℤ => ((y : ZMod q'))⁻¹ = r)).card ≤ μ)
    (β : ZMod q) (hβ : Nat.gcd β.val q = e) (j : ℤ) :
    ‖SXg q Y c β 0 j‖ ≤ μ * Y.card := by
  subst hq
  obtain ⟨hu, hrep, -⟩ := gcd_class_repr e q' he β hβ
  rw [hrep, SXg_gcd_reduce e q' he Y hY c _ 0 j]
  simp only [dvd_zero, if_true, EuclideanDomain.zero_div]
  exact sxg_zero_unit_le q' Y c hc μ hμ _ hu j

/-- **`|S(β, 0, j)| ≤ μ|Y|`** for a multiplier in an admissible gcd class (the trivial bounds
`B_X`, `B_Y` of `four_loci`, l. 2224). -/
theorem sxg_zero_class_le (q : ℕ) [NeZero q] (G : Finset ℕ) (hG : ∀ e ∈ G, e ∣ q)
    (hGpos : ∀ e ∈ G, 0 < e) (Y : Finset ℤ) (hY : ∀ y ∈ Y, IsUnit (y : ZMod q))
    (c : ℤ → ℤ → ℂ) (hc : ∀ y y', ‖c y y'‖ ≤ 1) (μ : ℕ)
    (hμ : ∀ e ∈ G, ∀ q' : ℕ, q = e * q' → ∀ r : ZMod q',
      (Y.filter (fun y : ℤ => ((y : ZMod q'))⁻¹ = r)).card ≤ μ)
    (β : ZMod q) (hβ : Nat.gcd β.val q ∈ G) (j : ℤ) :
    ‖SXg q Y c β 0 j‖ ≤ μ * Y.card := by
  set e := Nat.gcd β.val q
  have hq' : q = e * (q / e) := (Nat.mul_div_cancel' (hG e hβ)).symm
  have hq'0 : q / e ≠ 0 := by
    intro h; rw [h, mul_zero] at hq'; exact (NeZero.ne q) hq'
  have : NeZero (q / e) := ⟨hq'0⟩
  exact sxg_zero_class_aux q e (q / e) (hGpos e hβ) hq' Y hY c hc μ (hμ e hβ (q / e) hq') β rfl j

/-! ### Reindexing the reduced lifts -/

/-- The lifts `n/e` of the multiples `n ∈ Nl` of `e`. -/
def redL (e : ℕ) (Nl : Finset ℤ) : Finset ℤ :=
  (Nl.filter (fun n : ℤ => (e : ℤ) ∣ n)).image (fun n => n / e)

lemma sum_redL (e : ℕ) (he : 0 < e) (Nl : Finset ℤ) (f : ℤ → ℝ) :
    ∑ n ∈ Nl.filter (fun n : ℤ => (e : ℤ) ∣ n), f (n / e) = ∑ n' ∈ redL e Nl, f n' := by
  classical
  unfold redL
  rw [sum_image]
  intro n1 h1 n2 h2 h
  obtain ⟨-, k1, hk1⟩ := mem_filter.1 h1
  obtain ⟨-, k2, hk2⟩ := mem_filter.1 h2
  have he0 : (e : ℤ) ≠ 0 := by exact_mod_cast he.ne'
  simp only at h
  rw [hk1, hk2, Int.mul_ediv_cancel_left _ he0, Int.mul_ediv_cancel_left _ he0] at h
  rw [hk1, hk2, h]

lemma redL_prop (e : ℕ) (he : 0 < e) (Nl : Finset ℤ) (N0 : ℕ) (hN : ∀ n ∈ Nl, n ≠ 0 ∧ |n| ≤ N0) :
    ∀ n' ∈ redL e Nl, n' ≠ 0 ∧ |n'| ≤ N0 := by
  intro n' hn'
  obtain ⟨n, hn, rfl⟩ := mem_image.1 hn'
  obtain ⟨hnN, k, hk⟩ := mem_filter.1 hn
  have he0 : (e : ℤ) ≠ 0 := by exact_mod_cast he.ne'
  obtain ⟨hn0, hnb⟩ := hN n hnN
  rw [hk, Int.mul_ediv_cancel_left _ he0]
  rw [hk] at hn0 hnb
  refine ⟨fun h => hn0 (by rw [h, mul_zero]), ?_⟩
  rw [abs_mul] at hnb
  have : 1 ≤ |(e : ℤ)| := by rw [Nat.abs_cast]; exact_mod_cast he
  nlinarith [abs_nonneg k]

/-! ### The zero mode at an outer zero lift, through the gcd classes -/

/-- **`z = 0`, `n ≠ 0` (one side), all conductors** (ll. 2226–2228), summed over the admissible
gcd classes of the multiplier: `zeroMode_lifts_all` at each reduced modulus `q/e`. -/
theorem z0_class (hW : WeilKloosterman) (q : ℕ) [NeZero q] (G : Finset ℕ)
    (hG : ∀ e ∈ G, e ∣ q) (hGpos : ∀ e ∈ G, 0 < e) (M M1 M2 : ℕ) (hM : 0 < M) (hqM : q ∣ M)
    (γ : ℝ) (τM τq ℓ qlo : ℝ) (hqlo : 0 < qlo) (hℓ0 : 0 ≤ ℓ)
    (hτM : (M.divisors.card : ℝ) ≤ τM)
    (hb : ∀ e ∈ G, ((q / e).divisors.card : ℝ) ≤ τq ∧ Real.log ((q / e : ℕ) : ℝ) ≤ ℓ ∧
      qlo ≤ ((q / e : ℕ) : ℝ))
    (μ : ℕ) (hμ : ∀ e ∈ G, ∀ q' : ℕ, q = e * q' → ∀ r : ZMod q',
      ((cbox M M1 M2).filter (fun y : ℤ => ((y : ZMod q'))⁻¹ = r)).card ≤ μ)
    (Nl : Finset ℤ) (N0 : ℕ) (hN : ∀ n ∈ Nl, n ≠ 0 ∧ |n| ≤ N0) :
    ∑ β ∈ univ.filter (fun β : ZMod q => Nat.gcd β.val q ∈ G), ∑ n ∈ Nl,
        ‖SXg q (cbox M M1 M2) (fun x x' => ephase γ x * conj (ephase γ x')) β n 0‖ ^ 2
      ≤ G.card * (2 * N0 * τq * (τq * (τM * τq * (3 + 2 * ℓ)) ^ 4 * ((M2 + 1 - M1 : ℕ) : ℝ) ^ 4
          / qlo + (τM * τq * (3 + 2 * ℓ)) ^ 2 * q * (μ * ((M2 + 1 - M1 : ℕ) : ℝ)))) := by
  classical
  have hY : ∀ y ∈ cbox M M1 M2, IsUnit (y : ZMod q) := fun y hy => cbox_unit M M1 M2 hqM y hy
  rw [sum_gcdG_split]
  rw [show (G.card : ℝ) * (2 * N0 * τq * (τq * (τM * τq * (3 + 2 * ℓ)) ^ 4 *
      ((M2 + 1 - M1 : ℕ) : ℝ) ^ 4 / qlo + (τM * τq * (3 + 2 * ℓ)) ^ 2 * q *
        (μ * ((M2 + 1 - M1 : ℕ) : ℝ))))
      = ∑ _e ∈ G, (2 * N0 * τq * (τq * (τM * τq * (3 + 2 * ℓ)) ^ 4 *
      ((M2 + 1 - M1 : ℕ) : ℝ) ^ 4 / qlo + (τM * τq * (3 + 2 * ℓ)) ^ 2 * q *
        (μ * ((M2 + 1 - M1 : ℕ) : ℝ)))) by rw [sum_const, nsmul_eq_mul]]
  refine sum_le_sum fun e he => ?_
  have hdiv := hG e he
  have he0 := hGpos e he
  have hq' : q = e * (q / e) := (Nat.mul_div_cancel' hdiv).symm
  have hq'0 : q / e ≠ 0 := by
    intro h; rw [h, mul_zero] at hq'; exact (NeZero.ne q) hq'
  have : NeZero (q / e) := ⟨hq'0⟩
  obtain ⟨hτq, hℓ, hlo⟩ := hb e he
  have hτq0 : 0 ≤ τq := le_trans (Nat.cast_nonneg _) hτq
  have hτM0 : 0 ≤ τM := le_trans (Nat.cast_nonneg _) hτM
  have h1 := sum_class_reduce q e (q / e) he0 hq' (cbox M M1 M2) hY
    (fun x x' => ephase γ x * conj (ephase γ x')) Nl {0}
  simp only [sum_singleton] at h1
  have h2 : ∀ u : (ZMod (q / e))ˣ, ∑ n ∈ Nl.filter (fun n : ℤ => (e : ℤ) ∣ n),
      ‖SXg (q / e) (cbox M M1 M2) (fun x x' => ephase γ x * conj (ephase γ x'))
        (u : ZMod (q / e)) (n / e) 0‖ ^ 2
      = ∑ n' ∈ redL e Nl, ‖SXg (q / e) (cbox M M1 M2) (fun x x' => ephase γ x * conj (ephase γ x'))
        (u : ZMod (q / e)) n' 0‖ ^ 2 := fun u =>
    sum_redL e he0 Nl (fun n' => ‖SXg (q / e) (cbox M M1 M2)
      (fun x x' => ephase γ x * conj (ephase γ x')) (u : ZMod (q / e)) n' 0‖ ^ 2)
  refine h1.trans ?_
  rw [sum_congr rfl (fun u _ => h2 u)]
  have hqM' : q / e ∣ M := (Nat.div_dvd_of_dvd hdiv).trans hqM
  have h3 := zeroMode_lifts_all (q := q / e) hW M M1 M2 hM hqM' γ τM τq ℓ hτM hτq hℓ hℓ0 μ
    (hμ e he (q / e) hq') (redL e Nl) N0 (redL_prop e he0 Nl N0 hN)
  refine h3.trans ?_
  have hqe : ((q / e : ℕ) : ℝ) ≤ q := by exact_mod_cast Nat.div_le_self q e
  have hqe0 : (0 : ℝ) < ((q / e : ℕ) : ℝ) := hqlo.trans_le hlo
  generalize ((q / e : ℕ) : ℝ) = x at hqe hqe0 hlo ⊢
  set K := τM * τq * (3 + 2 * ℓ)
  set len := ((M2 + 1 - M1 : ℕ) : ℝ)
  have hlen : 0 ≤ len := Nat.cast_nonneg _
  have hK : 0 ≤ K := by positivity
  have e1 : x⁻¹ * (τq * K ^ 4 * len ^ 4 + K ^ 2 * x * (x * (μ * len)))
      = τq * K ^ 4 * len ^ 4 / x + K ^ 2 * x * (μ * len) := by
    field_simp
  rw [e1]
  have hA : 0 ≤ τq * K ^ 4 * len ^ 4 := by positivity
  have h4 : τq * K ^ 4 * len ^ 4 / x ≤ τq * K ^ 4 * len ^ 4 / qlo :=
    div_le_div_of_nonneg_left hA hqlo hlo
  have h5 : K ^ 2 * x * (μ * len) ≤ K ^ 2 * q * (μ * len) := by
    have : 0 ≤ μ * len := by positivity
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hqe (sq_nonneg K)) this
    linarith
  have h6 : 0 ≤ 2 * (N0 : ℝ) * τq := by positivity
  exact mul_le_mul_of_nonneg_left (add_le_add h4 h5) h6


/-! ### Marginal domination on one side -/

/-- **One side of the averaged second moments** (B-6 applied to a fibre function): the sample
average of `w (C/s) S(key, β)` is at most `(C/L)(C_md/Q)` times the uniform sum over the keys and
the admissible residues. -/
theorem side_md (Ω : Finset ShiftIdx) (w : ShiftIdx → ℝ) (hw : ∀ ω ∈ Ω, 0 ≤ w ω)
    (key : ShiftIdx → ℕ) (Ks : Finset ℕ) (hkey : ∀ ω ∈ Ω, key ω ∈ Ks) (qk : ℕ → ℕ) [∀ k, NeZero (qk k)]
    (βZ : ShiftIdx → ℤ) (s : ShiftIdx → ℝ) (L C Cmd Q : ℝ) (hL : 0 < L) (hC : 0 ≤ C)
    (hs : ∀ ω ∈ Ω, L ≤ s ω) (hQ : 0 < Q) (hqQ : ∀ k ∈ Ks, Q ≤ qk k) (hCmd : 0 ≤ Cmd)
    (hmd : ∀ k ∈ Ks, ∀ F : ZMod (qk k) → ℝ, (∀ r, 0 ≤ F r) →
      ∑ ω ∈ Ω.filter (fun ω => key ω = k), w ω * F (βZ ω) ≤ Cmd / qk k * ∑ r, F r)
    (Gk : (k : ℕ) → Finset (ZMod (qk k)))
    (hG : ∀ ω ∈ Ω, ((βZ ω : ZMod (qk (key ω)))) ∈ Gk (key ω))
    (S : (k : ℕ) → ZMod (qk k) → ℝ) (hS : ∀ k r, 0 ≤ S k r) :
    ∑ ω ∈ Ω, w ω * (C / s ω) * S (key ω) (βZ ω)
      ≤ C / L * (Cmd / Q) * ∑ k ∈ Ks, ∑ r ∈ Gk k, S k r := by
  classical
  have h1 : ∑ ω ∈ Ω, w ω * (C / s ω) * S (key ω) (βZ ω)
      ≤ ∑ ω ∈ Ω, C / L * (w ω * S (key ω) (βZ ω)) := by
    refine sum_le_sum fun ω hω => ?_
    have hs0 : 0 < s ω := hL.trans_le (hs ω hω)
    have : C / s ω ≤ C / L := div_le_div_of_nonneg_left hC hL (hs ω hω)
    have hwS : 0 ≤ w ω * S (key ω) (βZ ω) := mul_nonneg (hw ω hω) (hS _ _)
    calc w ω * (C / s ω) * S (key ω) (βZ ω) = C / s ω * (w ω * S (key ω) (βZ ω)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right this hwS
  refine h1.trans ?_
  rw [← mul_sum, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hC hL.le)
  rw [← Finset.sum_fiberwise_of_maps_to (g := key) (t := Ks) hkey, mul_sum]
  refine sum_le_sum fun k hk => ?_
  set F : ZMod (qk k) → ℝ := fun r => if r ∈ Gk k then S k r else 0 with hF
  have hF0 : ∀ r, 0 ≤ F r := fun r => by simp only [hF]; split_ifs <;> simp [hS]
  have h2 : ∑ ω ∈ Ω.filter (fun ω => key ω = k), w ω * S (key ω) (βZ ω)
      = ∑ ω ∈ Ω.filter (fun ω => key ω = k), w ω * F (βZ ω) := by
    refine sum_congr rfl fun ω hω => ?_
    obtain ⟨hωΩ, hωk⟩ := mem_filter.1 hω
    have hmem := hG ω hωΩ
    rw [hωk] at hmem
    simp only [hF, if_pos hmem]
    rw [hωk]
  rw [h2]
  refine (hmd k hk F hF0).trans ?_
  have hsum : ∑ r, F r = ∑ r ∈ Gk k, S k r := by
    simp only [hF]; rw [← sum_filter]; congr 1; ext r; simp
  rw [hsum]
  have hq0 : 0 < (qk k : ℝ) := hQ.trans_le (hqQ k hk)
  have hS0 : 0 ≤ ∑ r ∈ Gk k, S k r := sum_nonneg fun r _ => hS k r
  have : Cmd / qk k ≤ Cmd / Q := div_le_div_of_nonneg_left hCmd hQ (hqQ k hk)
  exact mul_le_mul_of_nonneg_right this hS0

/-! ### The class reduction for the averaged zero mode (B-16 on both sides) -/

/-- Reduction of the admissible multiplier classes to unit multipliers at the reduced moduli
`max (q_k/e) 1 = q_k/e`, regrouped by the class `e ∈ E` (so that `b16_zeroMode_X/Y` applies for each
`e` with `q_f(k) = q_k/e`). -/
theorem b16_class_reduce (Ks : Finset ℕ) (qk : ℕ → ℕ) [∀ k, NeZero (qk k)] (Yk : ℕ → Finset ℤ)
    (hY : ∀ k ∈ Ks, ∀ y ∈ Yk k, IsUnit (y : ZMod (qk k))) (cw : ℕ → ℤ → ℤ → ℤ → ℂ)
    (O Zl : Finset ℤ) (E : Finset ℕ) (hE : ∀ k ∈ Ks, twoG (qk k) ⊆ E) :
    ∑ k ∈ Ks, ∑ r ∈ univ.filter (fun r : ZMod (qk k) => Nat.gcd r.val (qk k) ∈ twoG (qk k)),
        ∑ o ∈ O, ∑ l ∈ Zl, ‖SXg (qk k) (Yk k) (cw k o) r l 0‖ ^ 2
      ≤ ∑ e ∈ E, ∑ k ∈ Ks.filter (fun k => e ∣ qk k), ∑ o ∈ O,
          ∑ u : (ZMod (max (qk k / e) 1))ˣ, ∑ l ∈ redL e Zl,
            ‖SXg (max (qk k / e) 1) (Yk k) (cw k o) (u : ZMod (max (qk k / e) 1)) l 0‖ ^ 2 := by
  classical
  set R : ℕ → ℕ → ℝ := fun e k => ∑ o ∈ O,
      ∑ u : (ZMod (max (qk k / e) 1))ˣ, ∑ l ∈ redL e Zl,
        ‖SXg (max (qk k / e) 1) (Yk k) (cw k o) (u : ZMod (max (qk k / e) 1)) l 0‖ ^ 2 with hR
  have hR0 : ∀ e k, 0 ≤ R e k := fun e k =>
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have hRHS : ∑ e ∈ E, ∑ k ∈ Ks.filter (fun k => e ∣ qk k), R e k
      = ∑ k ∈ Ks, ∑ e ∈ E.filter (fun e => e ∣ qk k), R e k := by
    simp_rw [sum_filter]
    exact sum_comm
  rw [hRHS]
  refine sum_le_sum fun k hk => ?_
  have hq0 : 0 < qk k := Nat.pos_of_ne_zero (NeZero.ne _)
  -- reorder and split into classes
  rw [sum_comm]
  have hstep : ∀ o ∈ O, ∑ r ∈ univ.filter (fun r : ZMod (qk k) => Nat.gcd r.val (qk k) ∈ twoG (qk k)),
      ∑ l ∈ Zl, ‖SXg (qk k) (Yk k) (cw k o) r l 0‖ ^ 2
      ≤ ∑ e ∈ twoG (qk k), ∑ u : (ZMod (max (qk k / e) 1))ˣ, ∑ l ∈ redL e Zl,
          ‖SXg (max (qk k / e) 1) (Yk k) (cw k o) (u : ZMod (max (qk k / e) 1)) l 0‖ ^ 2 := by
    intro o _
    rw [sum_gcdG_split]
    refine sum_le_sum fun e he => ?_
    have he0 := twoG_pos _ e he
    have hdiv := twoG_dvd _ e he
    have hq' : qk k = e * max (qk k / e) 1 := by
      have h1 : 1 ≤ qk k / e := (Nat.le_div_iff_mul_le he0).2 (by
        rw [one_mul]; exact Nat.le_of_dvd hq0 hdiv)
      rw [max_eq_left h1, Nat.mul_div_cancel' hdiv]
    have h := sum_class_reduce (qk k) e (max (qk k / e) 1) he0 hq' (Yk k) (hY k hk) (cw k o) Zl {0}
    simp only [sum_singleton] at h
    refine h.trans (le_of_eq ?_)
    refine sum_congr rfl fun u _ => ?_
    exact sum_redL e he0 Zl (fun l => ‖SXg (max (qk k / e) 1) (Yk k) (cw k o)
      (u : ZMod (max (qk k / e) 1)) l 0‖ ^ 2)
  refine (sum_le_sum hstep).trans ?_
  rw [sum_comm]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun e _ _ => hR0 e k)
  intro e he
  exact mem_filter.2 ⟨hE k hk he, twoG_dvd _ e he⟩

end B17C

end DigitSums.H1.RedM
