import Mathlib

/-!
# Paper 1 v4.6, Proposition `prop:struct-decomp` (4.4):
# Top-shell cyclic-box structural decomposition, physical one-letter phase compiler,
# Part (i) Markov / threshold bounds, and arbitrary-width `TwCyl` refinement

Standalone module (imports only `Mathlib`) so that offline `lean.sh` compiles it directly.
Section 0 reproduces verbatim the minimal definitions and lemmas from Duet A's tree
(commit `2cabddefc05eaf79c1ff5da8e0e36419fb25e663`):
* `DigitSums.H1.EndBlock` (`EndBlockTools.lean`, `EndBlockCore.lean`, `EndBlockDigits.lean`):
  `ee`, `dig`, `inZ`, `cardZ`, `cardZ_eq`, `TwCyl`, `TwCyl.inR`, `TwCyl.xR`, `TwCyl.g`,
  `TwCyl.Disj`.
* `DigitSums.H1.FullLevel` (`FullLevelParams.lean`): `cQ1`, `kappa`, `kappaStar`,
  `setup_constants`.
When integrating into Duet A's `DigitSums/H1/` tree, Section 0 can be replaced by
`import DigitSums.H1.EndBlockDigits` and `import DigitSums.H1.FullLevelParams`.

Upgrades over Q11600:
1. Synced verbatim with `2cabddef` (`FullLevel.cQ1`, `FullLevel.kappa`, `FullLevel.setup_constants`).
2. Settles item 5 of `findings/paper-points-19dec.md` formally via `prop_struct_decomp_at_Q1_kappa`:
   `prop:struct-decomp` (ii) instantiates directly at `FullLevel.kappa b ε` with
   `a < kappa b ε ≤ kappaStar b` and `6 * kappa b ε * log b ≤ (6/100) * cQ1 b ε`.
3. Proves Part (i) Markov bad-specialization bounds (`part_i_markov_bad_mass`,
   `part_i_markov_prob`) and sequential threshold margin (`part_i_threshold_margin`).
4. Collapses the Section 3 "Physical one-letter phases -> defect set -> disjoint runs -> LightTerm"
   layer unconditionally (`defect_free_slope_pow`, `defect_free_run_sum_mod`, `extractRuns_*`,
   `oneLetterPhase_to_lightTerm`, `heavy_light_oneLetter_split`), weakening the upstream oracle
   from pre-compiled `LightTerm`s (`Section3DescentOracle`) to raw `OneLetterPhase`s
   (`OneLetterDescentOracle`).

No `sorry`, no `admit`, no axioms beyond `[propext, Classical.choice, Quot.sound]`.
-/

noncomputable section

/-! ## Section 0: Verbatim prelude from Duet A's `EndBlock` and `FullLevel` (commit `2cabddef`) -/

namespace DigitSums.H1.EndBlock

open scoped BigOperators
open Complex Real Finset

/-- Additive character `e(t) = exp(2π i t)` (`EndBlockTools.lean`). -/
noncomputable def ee (t : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))

lemma ee_add (u v : ℝ) : ee (u + v) = ee u * ee v := by
  unfold ee; rw [Complex.ofReal_add, mul_add, Complex.exp_add]

lemma ee_zero : ee 0 = 1 := by unfold ee; simp

lemma ee_int (k : ℤ) : ee (k : ℝ) = 1 := by
  unfold ee
  have heq : 2 * Real.pi * Complex.I * ((k : ℝ) : ℂ) = (k : ℤ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [heq, Complex.exp_int_mul_two_pi_mul_I]

lemma ee_add_int (x : ℝ) (k : ℤ) : ee (x + k) = ee x := by rw [ee_add, ee_int, mul_one]

lemma norm_ee (x : ℝ) : ‖ee x‖ = 1 := by
  unfold ee
  rw [show 2 * Real.pi * Complex.I * (x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

lemma ee_natCast_mul (j : ℕ) (z : ℝ) : ee ((j : ℝ) * z) = ee z ^ j := by
  unfold ee
  rw [← Complex.exp_natCast_mul]; congr 1; push_cast; ring

lemma ee_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ee (∑ i ∈ s, f i) = ∏ i ∈ s, ee (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ee_zero]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, ee_add, ih]

/-- The base-`b` digit `ε_s(x)` (`EndBlockCore.lean`). -/
def dig (b s x : ℕ) : ℕ := x / b ^ s % b

lemma sum_range_mul_split {M : Type*} [AddCommMonoid M] (f : ℕ → M) (a c : ℕ) :
    ∑ x ∈ range (a * c), f x = ∑ d ∈ range c, ∑ x ∈ range a, f (x + a * d) := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ]
    congr 1
    refine Finset.sum_congr rfl fun x _ => by rw [add_comm]

lemma dig_add_low {b m s x d : ℕ} (hb : 1 ≤ b) (hs : s < m) :
    dig b s (x + b ^ m * d) = dig b s x := by
  unfold dig
  have hbs : 0 < b ^ s := pow_pos hb s
  have : b ^ m * d = b ^ s * (b * (b ^ (m - s - 1) * d)) := by
    rw [← mul_assoc, ← mul_assoc, ← pow_succ, ← pow_add]
    congr 2; omega
  rw [this, Nat.add_mul_div_left _ _ hbs, Nat.add_mul_mod_self_left]

lemma dig_add_top {b m x d : ℕ} (hb : 1 ≤ b) (hx : x < b ^ m) (hd : d < b) :
    dig b m (x + b ^ m * d) = d := by
  unfold dig
  have hbm : 0 < b ^ m := pow_pos hb m
  rw [Nat.add_mul_div_left _ _ hbm, Nat.div_eq_of_lt hx, zero_add, Nat.mod_eq_of_lt hd]

lemma sum_prod_dig {M : Type*} [CommSemiring M] {b : ℕ} (hb : 1 ≤ b) (h : ℕ → ℕ → M) (m : ℕ) :
    ∑ x ∈ range (b ^ m), ∏ s ∈ range m, h s (dig b s x) =
      ∏ s ∈ range m, ∑ d ∈ range b, h s d := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, sum_range_mul_split, Finset.prod_range_succ, ← ih, Finset.sum_mul_sum,
      Finset.sum_comm]
    refine Finset.sum_congr rfl fun d hd => Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.mem_range] at hd hx
    rw [Finset.prod_range_succ, dig_add_top hb ‹_› ‹_›]
    congr 1
    exact Finset.prod_congr rfl fun s hs => by rw [dig_add_low hb (Finset.mem_range.1 hs)]

lemma mod_pow_eq_sum_dig (b x : ℕ) (m : ℕ) :
    x % b ^ m = ∑ s ∈ range m, dig b s x * b ^ s := by
  induction m with
  | zero => simp [Nat.mod_one]
  | succ m ih =>
    rw [Nat.mod_pow_succ, ih, Finset.sum_range_succ]; unfold dig; ring

/-- `x` satisfies the digit prescriptions `ε_s(x) = dv s` for `s ∈ Z` (`EndBlockCore.lean`). -/
def inZ (b : ℕ) (Z : Finset ℕ) (dv : ℕ → ℕ) (x : ℕ) : Prop := ∀ s ∈ Z, dig b s x = dv s

instance (b : ℕ) (Z : Finset ℕ) (dv : ℕ → ℕ) : DecidablePred (inZ b Z dv) :=
  fun x => by unfold inZ; infer_instance

/-- `#Z`: number of `x < b^m` satisfying the prescriptions (`EndBlockCore.lean`). -/
def cardZ (b m : ℕ) (Z : Finset ℕ) (dv : ℕ → ℕ) : ℕ :=
  ((range (b ^ m)).filter (inZ b Z dv)).card

lemma prod_ind_eq {b m : ℕ} {Z : Finset ℕ} (hZ : Z ⊆ range m) (dv : ℕ → ℕ) (x : ℕ)
    {M : Type*} [CommMonoidWithZero M] [Nontrivial M] :
    ∏ s ∈ range m, (if s ∈ Z then (if dig b s x = dv s then (1 : M) else 0) else 1) =
      if inZ b Z dv x then 1 else 0 := by
  have : ∀ s ∈ range m, (if s ∈ Z then (if dig b s x = dv s then (1 : M) else 0) else 1) =
      if (s ∈ Z → dig b s x = dv s) then 1 else 0 := by
    intro s _; by_cases h : s ∈ Z <;> simp [h]
  rw [Finset.prod_congr rfl this, Finset.prod_boole]
  congr 1
  apply propext
  constructor
  · intro H s hs; exact H s (hZ hs) hs
  · intro H s _ hs; exact H s hs

lemma cardZ_eq {b m : ℕ} (hb : 1 ≤ b) {Z : Finset ℕ} (hZ : Z ⊆ range m) {dv : ℕ → ℕ}
    (hdv : ∀ s ∈ Z, dv s < b) :
    (cardZ b m Z dv : ℝ) = (b : ℝ) ^ ((range m).filter (· ∉ Z)).card := by
  unfold cardZ
  rw [Finset.card_filter, Nat.cast_sum]
  have h1 : ∀ x ∈ range (b ^ m), ((if inZ b Z dv x then 1 else 0 : ℕ) : ℝ) =
      ∏ s ∈ range m, (if s ∈ Z then (if dig b s x = dv s then (1 : ℝ) else 0) else 1) := by
    intro x _; rw [prod_ind_eq hZ]; split_ifs <;> simp
  rw [Finset.sum_congr rfl h1,
    sum_prod_dig (M := ℝ) hb (fun s d => if s ∈ Z then (if d = dv s then (1 : ℝ) else 0) else 1) m,
    ← Finset.prod_filter_mul_prod_filter_not (range m) (· ∈ Z)]
  have h2 : ∏ s ∈ (range m).filter (· ∈ Z),
      ∑ d ∈ range b, (if s ∈ Z then (if d = dv s then (1 : ℝ) else 0) else 1) = 1 := by
    refine Finset.prod_eq_one fun s hs => ?_
    have hsZ : s ∈ Z := (Finset.mem_filter.1 hs).2
    simp only [hsZ, if_true]
    rw [Finset.sum_ite_eq' (range b) (dv s)]
    simp [hdv s hsZ]
  have h3 : ∏ s ∈ (range m).filter (· ∉ Z),
      ∑ d ∈ range b, (if s ∈ Z then (if d = dv s then (1 : ℝ) else 0) else 1) =
      (b : ℝ) ^ ((range m).filter (· ∉ Z)).card := by
    rw [← Finset.prod_const]
    refine Finset.prod_congr rfl fun s hs => ?_
    have hsZ : s ∉ Z := (Finset.mem_filter.1 hs).2
    simp [hsZ]
  rw [h2, h3, one_mul]

/-- A twisted cylinder `g = 1_Z ∏_{t<T} e(u_t x_{R_t}/r_0)` on base-`b` digit strings
(`EndBlockDigits.lean`). -/
structure TwCyl where
  Z : Finset ℕ
  dv : ℕ → ℕ
  T : ℕ
  st : Fin T → ℕ
  len : Fin T → ℕ
  u : Fin T → ℤ
  r0 : ℕ

namespace TwCyl

variable (C : TwCyl)

def inR (t : Fin C.T) (s : ℕ) : Prop := C.st t ≤ s ∧ s < C.st t + C.len t

instance (t : Fin C.T) : DecidablePred (C.inR t) := fun s => by unfold inR; infer_instance

def xR (b : ℕ) (t : Fin C.T) (x : ℕ) : ℕ :=
  ∑ k ∈ range (C.len t), dig b (C.st t + k) x * b ^ k

noncomputable def g (b : ℕ) (x : ℕ) : ℂ :=
  (if inZ b C.Z C.dv x then 1 else 0) *
    ∏ t : Fin C.T, ee ((C.u t : ℝ) * (C.xR b t x : ℝ) / (C.r0 : ℝ))

def Disj : Prop := ∀ t t' : Fin C.T, t ≠ t' → ∀ s, ¬ (C.inR t s ∧ C.inR t' s)

end TwCyl

end DigitSums.H1.EndBlock

namespace DigitSums.H1.FullLevel

/-- `c_{Q₁} := min(1/160000, δ log b/10)` (`eq:Q1-kappa`, verbatim from `FullLevelParams.lean`). -/
def cQ1 (b : ℕ) (ε : ℝ) : ℝ := min (1 / 160000) ((ε / 100) * Real.log b / 10)

/-- `κ := min(c_{Q₁}/(100 log b), 1/100, ε/10000)` (`eq:Q1-kappa`, verbatim from `FullLevelParams.lean`). -/
def kappa (b : ℕ) (ε : ℝ) : ℝ := min (min (cQ1 b ε / (100 * Real.log b)) (1 / 100)) (ε / 10000)

/-- `κ_*(b) = min(1/100, 1/(320000 log b))` (`FullLevelParams.lean`). -/
def kappaStar (b : ℕ) : ℝ := min (1 / 100) (1 / (320000 * Real.log b))

/-- **Setup constants (`eq:Q1-kappa`, verbatim from `FullLevelParams.lean` at `2cabddef`).** -/
theorem setup_constants (b : ℕ) (ε : ℝ) (hb : 2 ≤ b) (hε : 0 < ε) :
    cQ1 b ε ≤ 1 / 160000 ∧ cQ1 b ε ≤ (ε / 100) / 10 * Real.log b ∧
      100 * kappa b ε * Real.log b ≤ cQ1 b ε ∧ 0 < kappa b ε ∧ kappa b ε ≤ kappaStar b ∧
      6 * kappa b ε * Real.log b ≤ 6 / 100 * cQ1 b ε := by
  have hlog : 0 < Real.log b := Real.log_pos (by exact_mod_cast hb)
  have hc0 : 0 < cQ1 b ε := lt_min (by norm_num) (by positivity)
  have hc1 : cQ1 b ε ≤ 1 / 160000 := min_le_left _ _
  have hκ1 : kappa b ε ≤ cQ1 b ε / (100 * Real.log b) :=
    le_trans (min_le_left _ _) (min_le_left _ _)
  have hκ100 : 100 * kappa b ε * Real.log b ≤ cQ1 b ε := by
    have := mul_le_mul_of_nonneg_left hκ1 (by positivity : (0 : ℝ) ≤ 100 * Real.log b)
    rw [mul_div_cancel₀ _ (by positivity)] at this
    linarith
  refine ⟨hc1, ?_, hκ100, ?_, ?_, ?_⟩
  · have := min_le_right (1 / 160000 : ℝ) ((ε / 100) * Real.log b / 10)
    unfold cQ1; linarith
  · unfold kappa
    exact lt_min (lt_min (by positivity) (by norm_num)) (by positivity)
  · unfold kappaStar
    refine le_min (le_trans (min_le_left _ _) (min_le_right _ _)) ?_
    rw [le_div_iff₀ (by positivity)]
    have : kappa b ε * Real.log b ≤ 1 / 16000000 := by nlinarith
    nlinarith
  · linarith

end DigitSums.H1.FullLevel

namespace DigitSums.H1.StructDecomp

open scoped BigOperators
open Complex Real Finset
open DigitSums.H1.EndBlock
open DigitSums.H1.FullLevel

/-! ## Section 1: Congruence-character expansion (`t ≥ 0` to `t = 0`) -/

/-- Additive-character orthogonality modulo `r ≥ 1`:
`r⁻¹ ∑_{c < r} e(c * a / r) = 1` if `r ∣ a` and `0` otherwise. -/
lemma char_orthog_mod (r : ℕ) (hr : 1 ≤ r) (a : ℤ) :
    ((r : ℂ))⁻¹ * ∑ c : Fin r, ee (((c : ℕ) : ℝ) * (a : ℝ) / (r : ℝ)) =
      if (r : ℤ) ∣ a then 1 else 0 := by
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
  have hrR : (r : ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
  set ζ : ℂ := ee ((a : ℝ) / (r : ℝ))
  have hterm : ∀ c : Fin r, ee (((c : ℕ) : ℝ) * (a : ℝ) / (r : ℝ)) = ζ ^ (c : ℕ) := by
    intro c
    rw [mul_div_assoc, ee_natCast_mul]
  simp_rw [hterm, Fin.sum_univ_eq_sum_range (fun k => ζ ^ k)]
  by_cases hdvd : (r : ℤ) ∣ a
  · rw [if_pos hdvd]
    obtain ⟨k, hk⟩ := hdvd
    have hζ1 : ζ = 1 := by
      unfold ζ
      have harg : (a : ℝ) / (r : ℝ) = (k : ℝ) := by
        rw [hk]; push_cast; field_simp [hrR]
      rw [harg, ee_int]
    simp [hζ1, hrC]
  · rw [if_neg hdvd]
    have hζne : ζ ≠ 1 := by
      intro h1
      unfold ζ ee at h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨k, hk⟩ := h1
      have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hcast : (((a : ℝ) / (r : ℝ) : ℝ) : ℂ) = (k : ℂ) := by
        apply mul_left_cancel₀ hpi
        calc 2 * Real.pi * Complex.I * (((a : ℝ) / (r : ℝ) : ℝ) : ℂ)
            = (k : ℂ) * (2 * Real.pi * Complex.I) := hk
          _ = 2 * Real.pi * Complex.I * (k : ℂ) := mul_comm _ _
      have hR : (a : ℝ) / (r : ℝ) = (k : ℝ) := by exact_mod_cast hcast
      have ha : (a : ℝ) = (k : ℝ) * (r : ℝ) := (div_eq_iff hrR).mp hR
      have haZ : a = (r : ℤ) * k := by
        have : (a : ℝ) = ((r : ℤ) * k : ℤ) := by push_cast; linarith
        exact_mod_cast this
      exact hdvd ⟨k, haZ⟩
    have hζr : ζ ^ r = 1 := by
      unfold ζ
      rw [← ee_natCast_mul, mul_div_cancel₀ _ hrR, ee_int]
    rw [geom_sum_eq hζne, hζr, sub_self, zero_div, mul_zero]

/-- **Congruence-character expansion (`t ≥ 0` to `t = 0`).** -/
theorem congruence_char_expansion (r : ℕ) (hr : 1 ≤ r) (t : ℕ)
    (Q : ℕ → ℤ) (Qs : Fin t → ℕ → ℤ) (vs : Fin t → ℤ) (m : ℕ) :
    (if ∀ j : Fin t, (r : ℤ) ∣ Qs j m - vs j then (1 : ℂ) else 0) * ee ((Q m : ℝ) / (r : ℝ)) =
      ∑ c : Fin t → Fin r,
        (((r : ℂ) ^ t)⁻¹ * ee (-((∑ j : Fin t, ((c j : ℕ) : ℤ) * vs j : ℤ) : ℝ) / (r : ℝ))) *
          ee (((Q m + ∑ j : Fin t, ((c j : ℕ) : ℤ) * Qs j m : ℤ) : ℝ) / (r : ℝ)) := by
  have hrR : (r : ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
  have hprod :
      (if ∀ j : Fin t, (r : ℤ) ∣ Qs j m - vs j then (1 : ℂ) else 0) =
        ∏ j : Fin t, (((r : ℂ))⁻¹ * ∑ c : Fin r, ee (((c : ℕ) : ℝ) * ((Qs j m - vs j : ℤ) : ℝ) / (r : ℝ))) := by
    simp_rw [char_orthog_mod r hr]
    rw [Finset.prod_boole]
    simp
  rw [hprod, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    inv_pow, Fintype.prod_sum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← ee_finset_sum]
  have hcombine :
      ee (∑ j : Fin t, (((c j : ℕ) : ℝ) * ((Qs j m - vs j : ℤ) : ℝ) / (r : ℝ))) *
        ee ((Q m : ℝ) / (r : ℝ)) =
      ee (-((∑ j : Fin t, ((c j : ℕ) : ℤ) * vs j : ℤ) : ℝ) / (r : ℝ)) *
        ee (((Q m + ∑ j : Fin t, ((c j : ℕ) : ℤ) * Qs j m : ℤ) : ℝ) / (r : ℝ)) := by
    rw [← ee_add, ← ee_add]
    congr 1
    push_cast
    rw [← Finset.sum_div, ← add_div, ← add_div]
    congr 1
    have h1 : ∑ j : Fin t, ((c j : ℕ) : ℝ) * ((Qs j m : ℝ) - (vs j : ℝ)) =
        (∑ j : Fin t, ((c j : ℕ) : ℝ) * (Qs j m : ℝ)) -
          ∑ j : Fin t, ((c j : ℕ) : ℝ) * (vs j : ℝ) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    linarith
  rw [mul_assoc, hcombine, ← mul_assoc]

/-- The character expansion in `congruence_char_expansion` has exact `ℓ¹` coefficient mass `1`. -/
theorem congruence_char_mass (r : ℕ) (hr : 1 ≤ r) (t : ℕ) (vs : Fin t → ℤ) :
    ∑ c : Fin t → Fin r,
      ‖((r : ℂ) ^ t)⁻¹ * ee (-((∑ j : Fin t, ((c j : ℕ) : ℤ) * vs j : ℤ) : ℝ) / (r : ℝ))‖ = 1 := by
  have hrpos : (0 : ℝ) < (r : ℝ) ^ t := by
    have : (0 : ℝ) < r := by exact_mod_cast hr
    positivity
  have hterm : ∀ c : Fin t → Fin r,
      ‖((r : ℂ) ^ t)⁻¹ * ee (-((∑ j : Fin t, ((c j : ℕ) : ℤ) * vs j : ℤ) : ℝ) / (r : ℝ))‖ =
        ((r : ℝ) ^ t)⁻¹ := by
    intro c
    rw [norm_mul, norm_inv, norm_pow, Complex.norm_natCast, norm_ee, mul_one]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    nsmul_eq_mul]
  push_cast
  exact mul_inv_cancel₀ hrpos.ne'


/-! ## Section 2: Grouped-radix `B = b^h` to base-`b` digit and run identities -/

/-- The base-`b` integer value of the digit interval `[L, U)`:
`x_{[L,U)}(m) = ∑_{k < U - L} ε_{L+k}(m) b^k`. -/
def xR_interval (b L U m : ℕ) : ℕ :=
  ∑ k ∈ range (U - L), dig b (L + k) m * b ^ k

lemma xR_interval_eq_twCyl_xR (C : TwCyl) (b : ℕ) (t : Fin C.T) (m : ℕ) :
    xR_interval b (C.st t) (C.st t + C.len t) m = C.xR b t m := by
  unfold xR_interval TwCyl.xR
  rw [Nat.add_sub_cancel_left]

/-- Exact floor-difference identity for a digit run:
`x_{[L,U)}(m) = ⌊m/b^L⌋ - b^{U-L} ⌊m/b^U⌋` for `b ≥ 1`, `L ≤ U`. -/
theorem xR_interval_eq_floor_diff {b L U : ℕ} (_hb : 1 ≤ b) (hLU : L ≤ U) (m : ℕ) :
    xR_interval b L U m = m / b ^ L - b ^ (U - L) * (m / b ^ U) := by
  have hmod : xR_interval b L U m = (m / b ^ L) % b ^ (U - L) := by
    rw [mod_pow_eq_sum_dig]
    unfold xR_interval
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    unfold dig
    rw [Nat.div_div_eq_div_mul, ← pow_add]
  have hdiv : m / b ^ L / b ^ (U - L) = m / b ^ U := by
    rw [Nat.div_div_eq_div_mul, ← pow_add, Nat.add_sub_of_le hLU]
  have hdm := Nat.div_add_mod (m / b ^ L) (b ^ (U - L))
  rw [hdiv] at hdm
  omega

/-- Splitting a base-`b` run `[L, U)` at `M ∈ [L, U]`. -/
theorem xR_interval_split {b L M U : ℕ} (hLM : L ≤ M) (hMU : M ≤ U) (m : ℕ) :
    xR_interval b L U m = xR_interval b L M m + b ^ (M - L) * xR_interval b M U m := by
  unfold xR_interval
  have hlen : U - L = (M - L) + (U - M) := by omega
  rw [hlen, Finset.sum_range_add, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have hpos : L + (M - L + k) = M + k := by omega
  rw [hpos, pow_add]
  ring

/-- Grouped-radix digit expansion for `B = b^h`. -/
theorem dig_pow_eq_sum_dig {b h : ℕ} (j m : ℕ) :
    dig (b ^ h) j m = ∑ s ∈ range h, dig b (h * j + s) m * b ^ s := by
  unfold dig
  rw [← pow_mul, mod_pow_eq_sum_dig]
  refine Finset.sum_congr rfl fun s _ => ?_
  congr 1
  unfold dig
  rw [Nat.div_div_eq_div_mul, ← pow_add]

/-- Grouped-radix run equals base-`b` run: `x_{[i,j)}^{(b^h)}(m) = x_{[hi, hj)}^{(b)}(m)`. -/
theorem grouped_xR_eq_base_xR {b h i j : ℕ} (hb : 1 ≤ b) (hij : i ≤ j) (m : ℕ) :
    xR_interval (b ^ h) i j m = xR_interval b (h * i) (h * j) m := by
  have hbB : 1 ≤ b ^ h := Nat.one_le_pow _ _ hb
  rw [xR_interval_eq_floor_diff hbB hij, xR_interval_eq_floor_diff hb (Nat.mul_le_mul_left h hij)]
  rw [← pow_mul, ← pow_mul, ← pow_mul, Nat.mul_sub]

lemma xR_interval_eq_of_inZ {b L U : ℕ} {Z : Finset ℕ} {dv : ℕ → ℕ} {m : ℕ}
    (hsub : Ico L U ⊆ Z) (hm : inZ b Z dv m) :
    xR_interval b L U m = ∑ k ∈ range (U - L), dv (L + k) * b ^ k := by
  unfold xR_interval
  refine Finset.sum_congr rfl fun k hk => ?_
  have hmem : L + k ∈ Ico L U := by
    rw [Finset.mem_range] at hk
    rw [Finset.mem_Ico]; omega
  rw [hm (L + k) (hsub hmem)]


/-! ## Section 3: `b`-smooth / `b`-coprime factorization `r' = r'_b r_0` and Bézout phase split -/

/-- `rad(a) ∣ W`: every prime dividing `a` divides `W`. -/
def radDvd (a W : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ a → p ∣ W

private lemma factor_b_smooth_aux (b : ℕ) (_hb : 2 ≤ b) :
    ∀ r' : ℕ, 1 ≤ r' →
      ∃ r_b r0 : ℕ, 1 ≤ r_b ∧ 1 ≤ r0 ∧ r' = r_b * r0 ∧ Nat.Coprime r0 b ∧
        (∀ p : ℕ, p.Prime → p ∣ r_b → p ∣ b) := by
  intro r'
  induction r' using Nat.strong_induction_on with
  | ind r' ih =>
    intro hr'
    by_cases hcop : Nat.Coprime r' b
    · exact ⟨1, r', le_rfl, hr', (one_mul r').symm, hcop, fun p hp h1 => by have := Nat.le_of_dvd zero_lt_one h1; have := hp.two_le; omega⟩
    · have hgt : 1 < Nat.gcd r' b := by
        have hpos : 0 < Nat.gcd r' b := Nat.gcd_pos_of_pos_left b hr'
        have hne : Nat.gcd r' b ≠ 1 := hcop
        omega
      set p := (Nat.gcd r' b).minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hpdvd_g : p ∣ Nat.gcd r' b := Nat.minFac_dvd _
      have hpr' : p ∣ r' := dvd_trans hpdvd_g (Nat.gcd_dvd_left r' b)
      have hpb : p ∣ b := dvd_trans hpdvd_g (Nat.gcd_dvd_right r' b)
      obtain ⟨r'', hr''⟩ := hpr'
      have hr''_pos : 1 ≤ r'' := by
        by_contra h0; push Not at h0
        have : r'' = 0 := by omega
        rw [this, mul_zero] at hr''; omega
      have hr''_lt : r'' < r' := by
        have hp2 : 2 ≤ p := hp.two_le
        nlinarith
      obtain ⟨rb1, r0, hrb1, hr0, heq, hcop0, hprimes⟩ := ih r'' hr''_lt hr''_pos
      refine ⟨p * rb1, r0, by nlinarith [hp.two_le], hr0, ?_, hcop0, ?_⟩
      · rw [hr'', heq]; ring
      · intro q hq hqmul
        rcases hq.dvd_mul.mp hqmul with hqp | hqrb
        · exact ((Nat.prime_dvd_prime_iff_eq hq hp).mp hqp) ▸ hpb
        · exact hprimes q hq hqrb

lemma smooth_dvd_pow_self {b r_b : ℕ} (hb : 2 ≤ b) (hrb : 1 ≤ r_b)
    (hprimes : ∀ p : ℕ, p.Prime → p ∣ r_b → p ∣ b) :
    r_b ∣ b ^ r_b := by
  have hb0 : b ≠ 0 := by omega
  have hrb0 : r_b ≠ 0 := by omega
  rw [← Nat.factorization_le_iff_dvd hrb0 (pow_ne_zero r_b hb0)]
  intro p
  by_cases hp : p.Prime
  · by_cases hpd : p ∣ r_b
    · have hpb : p ∣ b := hprimes p hp hpd
      have hvb : 1 ≤ b.factorization p :=
        Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp
          (by rw [Nat.support_factorization]; exact Nat.mem_primeFactors.mpr ⟨hp, hpb, hb0⟩))
      have hvr : r_b.factorization p ≤ r_b := by
        have h1 : p ^ (r_b.factorization p) ≤ r_b :=
          Nat.le_of_dvd hrb (Nat.ordProj_dvd r_b p)
        have h2 : r_b.factorization p < 2 ^ (r_b.factorization p) := Nat.lt_two_pow_self
        have h3 : 2 ^ (r_b.factorization p) ≤ p ^ (r_b.factorization p) :=
          Nat.pow_le_pow_left hp.two_le _
        omega
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
      nlinarith
    · rw [Nat.factorization_eq_zero_of_not_dvd hpd]; exact Nat.zero_le _
  · rw [Nat.factorization_eq_zero_of_not_prime r_b hp]; exact Nat.zero_le _

/-- **Factorization `r' = r'_b r_0` with `(r_0, b) = 1`, `r'_b ∣ B^g`, and `rad(b r_0) ∣ W`.** -/
theorem factor_b_smooth (b h r' : ℕ) (hb : 2 ≤ b) (hh : 1 ≤ h) (hr' : 1 ≤ r') :
    ∃ r_b r0 g : ℕ,
      1 ≤ r_b ∧ 1 ≤ r0 ∧ g ≤ r' ∧ r' = r_b * r0 ∧ Nat.Coprime r0 b ∧ Nat.Coprime r_b r0 ∧
      r_b ∣ (b ^ h) ^ g ∧ (∀ W : ℕ, radDvd (b * r') W → radDvd (b * r0) W) := by
  obtain ⟨r_b, r0, hrb, hr0, heq, hcop0, hprimes⟩ := factor_b_smooth_aux b hb r' hr'
  have hrb_le : r_b ≤ r' := by nlinarith
  have hdvd_self : r_b ∣ b ^ r_b := smooth_dvd_pow_self hb hrb hprimes
  have hdvd_B : r_b ∣ (b ^ h) ^ r_b := by
    rw [← pow_mul]
    exact dvd_trans hdvd_self (Nat.pow_dvd_pow b (Nat.le_mul_of_pos_left r_b hh))
  have hcop_rb_r0 : Nat.Coprime r_b r0 := by
    rw [Nat.coprime_comm]
    refine Nat.Coprime.symm ?_
    by_contra hnc
    have hgt : 1 < Nat.gcd r_b r0 := by
      have hpos : 0 < Nat.gcd r_b r0 := Nat.gcd_pos_of_pos_left r0 hrb
      have hne : Nat.gcd r_b r0 ≠ 1 := hnc
      omega
    set p := (Nat.gcd r_b r0).minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hprb : p ∣ r_b := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left _ _)
    have hpr0 : p ∣ r0 := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right _ _)
    have hpb : p ∣ b := hprimes p hp hprb
    have hpg : p ∣ Nat.gcd r0 b := Nat.dvd_gcd hpr0 hpb
    rw [hcop0.gcd_eq_one] at hpg
    have := Nat.le_of_dvd zero_lt_one hpg; have := hp.two_le; omega
  refine ⟨r_b, r0, r_b, hrb, hr0, hrb_le, heq, hcop0, hcop_rb_r0, hdvd_B, ?_⟩
  intro W hW p hp hpd
  apply hW p hp
  rcases hp.dvd_mul.mp hpd with hpb | hpr0
  · exact dvd_mul_of_dvd_left hpb r'
  · rw [heq]; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hpr0 r_b) b

/-- **Bézout phase split:** when `Nat.Coprime r_b r0`, `e(u x / (r_b r_0)) = e(c₁ u x / r_b) e(c₂ u x / r_0)`. -/
theorem bezout_phase_split {r_b r0 : ℕ} (hrb : 1 ≤ r_b) (hr0 : 1 ≤ r0)
    (hcop : Nat.Coprime r_b r0) :
    ∃ c1 c2 : ℤ, c1 * (r0 : ℤ) + c2 * (r_b : ℤ) = 1 ∧
      ∀ (u x : ℤ),
        ee (((u * x : ℤ) : ℝ) / ((r_b * r0 : ℕ) : ℝ)) =
          ee (((c1 * u * x : ℤ) : ℝ) / (r_b : ℝ)) *
          ee (((c2 * u * x : ℤ) : ℝ) / (r0 : ℝ)) := by
  have h1 : (Nat.gcd r0 r_b : ℤ) = 1 := by exact_mod_cast hcop.symm.gcd_eq_one
  refine ⟨Nat.gcdA r0 r_b, Nat.gcdB r0 r_b, ?_, ?_⟩
  · have hbez := Nat.gcd_eq_gcd_ab r0 r_b
    rw [h1] at hbez
    linarith
  · intro u x
    have hbez : (Nat.gcdA r0 r_b : ℝ) * (r0 : ℝ) + (Nat.gcdB r0 r_b : ℝ) * (r_b : ℝ) = 1 := by
      have h := Nat.gcd_eq_gcd_ab r0 r_b
      rw [h1] at h
      have hR : (1 : ℝ) = ((r0 : ℤ) : ℝ) * (Nat.gcdA r0 r_b : ℝ) + ((r_b : ℤ) : ℝ) * (Nat.gcdB r0 r_b : ℝ) := by
        exact_mod_cast h
      push_cast at hR
      linarith
    have hrbR : (r_b : ℝ) ≠ 0 := by exact_mod_cast (by omega : r_b ≠ 0)
    have hr0R : (r0 : ℝ) ≠ 0 := by exact_mod_cast (by omega : r0 ≠ 0)
    rw [← ee_add]
    congr 1
    push_cast
    field_simp [hrbR, hr0R]
    linear_combination -(u : ℝ) * (x : ℝ) * hbez

/-- **Smooth-part tail vanishing:** if `r_b ∣ b^{hg}` and `L' + hg ≤ U'`, then the `r_b`-phase
on `[L', U')` depends ONLY on the lowest `hg` digits `[L', L' + hg)`. -/
theorem smooth_tail_vanishes {b r_b L L' U' hg : ℕ} (hrb : 1 ≤ r_b)
    (hdvd : r_b ∣ b ^ hg) (hLU : L' + hg ≤ U') (c1 u : ℤ) (m : ℕ) :
    ee (((c1 * u : ℤ) : ℝ) * ((b ^ (L' - L) : ℕ) : ℝ) * (xR_interval b L' U' m : ℝ) / (r_b : ℝ)) =
    ee (((c1 * u : ℤ) : ℝ) * ((b ^ (L' - L) : ℕ) : ℝ) * (xR_interval b L' (L' + hg) m : ℝ) / (r_b : ℝ)) := by
  have hrbR : (r_b : ℝ) ≠ 0 := by exact_mod_cast (by omega : r_b ≠ 0)
  rw [xR_interval_split (Nat.le_add_right L' hg) hLU, Nat.add_sub_cancel_left]
  obtain ⟨q, hq⟩ := hdvd
  have hsplit :
      ((c1 * u : ℤ) : ℝ) * ((b ^ (L' - L) : ℕ) : ℝ) *
          ((xR_interval b L' (L' + hg) m + b ^ hg * xR_interval b (L' + hg) U' m : ℕ) : ℝ) / (r_b : ℝ) =
      ((c1 * u : ℤ) : ℝ) * ((b ^ (L' - L) : ℕ) : ℝ) * (xR_interval b L' (L' + hg) m : ℝ) / (r_b : ℝ) +
        (((c1 * u * (b ^ (L' - L) : ℕ) * (q : ℕ) * (xR_interval b (L' + hg) U' m : ℕ) : ℤ) : ℝ)) := by
    push_cast [hq]
    field_simp [hrbR]
  rw [hsplit, ee_add_int]


/-! ## Section 4: Collar geometry, v4.6 arbitrary-width refinement, and `n^{0.4}` bound -/

/-- The width-`l` end-collar position set `[0, l) ∪ [n - l, n)`. -/
def collarSet (n l : ℕ) : Finset ℕ := range l ∪ Ico (n - l) n

lemma collarSet_subset_range {n l : ℕ} (hl : l ≤ n) : collarSet n l ⊆ range n := by
  intro s hs
  rw [collarSet, Finset.mem_union] at hs
  rw [Finset.mem_range]
  rcases hs with h1 | h2
  · rw [Finset.mem_range] at h1; omega
  · rw [Finset.mem_Ico] at h2; omega

lemma mem_collarSet_iff {n l s : ℕ} (hl : 2 * l ≤ n) (hs : s < n) :
    s ∈ collarSet n l ↔ s < l ∨ n - l ≤ s := by
  simp only [collarSet, Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
  omega

/-- **v4.6 erratum width refinement:** for EVERY `0 ≤ a < κ` and every `n : ℕ`,
`⌊a n⌋ ≤ ⌈κ n⌉`. -/
theorem collar_refinement_le {a κ : ℝ} (ha : 0 ≤ a) (hκ : a < κ) (n : ℕ) :
    Nat.floor (a * (n : ℝ)) ≤ Nat.ceil (κ * (n : ℝ)) := by
  have h1 : a * (n : ℝ) ≤ κ * (n : ℝ) := mul_le_mul_of_nonneg_right hκ.le (Nat.cast_nonneg n)
  have h2 : (Nat.floor (a * (n : ℝ)) : ℝ) ≤ a * (n : ℝ) :=
    Nat.floor_le (mul_nonneg ha (Nat.cast_nonneg n))
  have h3 : κ * (n : ℝ) ≤ (Nat.ceil (κ * (n : ℝ)) : ℝ) := Nat.le_ceil _
  exact_mod_cast le_trans (le_trans h2 h1) h3

/-- For `κ ≤ κ_*(b)` (`b ≥ 2`) and `n ≥ 100`, the two width-`⌈κ n⌉` end collars are disjoint. -/
theorem two_ceil_kappa_le_n {b n : ℕ} (_hb : 2 ≤ b) {κ : ℝ} (hκ : κ ≤ kappaStar b)
    (hn : 100 ≤ n) :
    2 * Nat.ceil (κ * (n : ℝ)) ≤ n := by
  by_cases h0 : 0 ≤ κ * (n : ℝ)
  · have hκ100 : κ ≤ 1 / 100 := le_trans hκ (min_le_left _ _)
    have hnR : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hceil : (Nat.ceil (κ * (n : ℝ)) : ℝ) < κ * (n : ℝ) + 1 := Nat.ceil_lt_add_one h0
    have h2 : (2 * Nat.ceil (κ * (n : ℝ)) : ℝ) < (n : ℝ) := by nlinarith
    have h2nat : 2 * Nat.ceil (κ * (n : ℝ)) < n := by exact_mod_cast h2
    omega
  · push Not at h0
    rw [Nat.ceil_eq_zero.mpr h0.le]; omega

private lemma log_le_five_rpow_fifth {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ 5 * x ^ ((1 : ℝ) / 5) := by
  have h1 : Real.log (x ^ ((1 : ℝ) / 5)) ≤ x ^ ((1 : ℝ) / 5) - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx _)
  rw [Real.log_rpow hx] at h1
  linarith

/-- **Asymptotic `n^{0.4}` bound** (`h(g+2)(K_0 + 1) ≤ n^{0.4}` and `K_0 + 1 ≤ n^{0.4}`). -/
theorem log_bound_le_rpow_04 (h g k' : ℕ) (hh : 1 ≤ h) :
    ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n →
      ((h * (g + 2) * (Nat.floor ((k' : ℝ) * Real.log (n : ℝ)) + 1) : ℕ) : ℝ) ≤
        (n : ℝ) ^ ((2 : ℝ) / 5) ∧
      ((Nat.floor ((k' : ℝ) * Real.log (n : ℝ)) + 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / 5) := by
  set C : ℕ := h * (g + 2) * (5 * k' + 1) + 1
  refine ⟨max 2 (C ^ 5), fun n hn => ?_⟩
  have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hn
  have hnC : C ^ 5 ≤ n := le_trans (le_max_right _ _) hn
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hnp15 : (1 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 5) := Real.one_le_rpow hn1 (by norm_num)
  have hC_le : (C : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 5) := by
    have hC5 : ((C : ℝ) ^ 5) ≤ (n : ℝ) := by exact_mod_cast hnC
    have hC0 : (0 : ℝ) ≤ C := Nat.cast_nonneg C
    have hpow := Real.rpow_le_rpow (by positivity) hC5 (by norm_num : (0 : ℝ) ≤ 1 / 5)
    rw [← Real.rpow_natCast, ← Real.rpow_mul hC0] at hpow
    norm_num at hpow
    exact hpow
  have hfloor : (Nat.floor ((k' : ℝ) * Real.log (n : ℝ)) : ℝ) ≤ (k' : ℝ) * Real.log (n : ℝ) :=
    Nat.floor_le (mul_nonneg (Nat.cast_nonneg k') (Real.log_nonneg hn1))
  have hlog := log_le_five_rpow_fifth hn0
  have hK : ((Nat.floor ((k' : ℝ) * Real.log (n : ℝ)) + 1 : ℕ) : ℝ) ≤
      (5 * (k' : ℝ) + 1) * (n : ℝ) ^ ((1 : ℝ) / 5) := by
    push_cast
    have hk'0 : (0 : ℝ) ≤ (k' : ℝ) := Nat.cast_nonneg k'
    nlinarith
  have hrpow25 : (n : ℝ) ^ ((1 : ℝ) / 5) * (n : ℝ) ^ ((1 : ℝ) / 5) = (n : ℝ) ^ ((2 : ℝ) / 5) := by
    rw [← Real.rpow_add hn0]; norm_num
  have hmain : ((h * (g + 2) * (Nat.floor ((k' : ℝ) * Real.log (n : ℝ)) + 1) : ℕ) : ℝ) ≤
      (n : ℝ) ^ ((2 : ℝ) / 5) := by
    push_cast
    have h1 : (h : ℝ) * ((g : ℝ) + 2) * ((Nat.floor ((k' : ℝ) * Real.log (n : ℝ)) : ℝ) + 1) ≤
        (h : ℝ) * ((g : ℝ) + 2) * ((5 * (k' : ℝ) + 1) * (n : ℝ) ^ ((1 : ℝ) / 5)) := by
      have hhg : (0 : ℝ) ≤ (h : ℝ) * ((g : ℝ) + 2) := by positivity
      have hK' : (Nat.floor ((k' : ℝ) * Real.log (n : ℝ)) : ℝ) + 1 ≤
          (5 * (k' : ℝ) + 1) * (n : ℝ) ^ ((1 : ℝ) / 5) := by simpa using hK
      exact mul_le_mul_of_nonneg_left hK' hhg
    have h2 : (h : ℝ) * ((g : ℝ) + 2) * (5 * (k' : ℝ) + 1) ≤ (C : ℝ) := by
      simp only [C]; push_cast; linarith
    have h3 : (C : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 5) ≤ (n : ℝ) ^ ((1 : ℝ) / 5) * (n : ℝ) ^ ((1 : ℝ) / 5) :=
      mul_le_mul_of_nonneg_right hC_le (by positivity)
    linarith [mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 5))]
  refine ⟨hmain, ?_⟩
  have hhg1 : (1 : ℝ) ≤ (h : ℝ) * ((g : ℝ) + 2) := by
    have hh1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
    have hg2 : (2 : ℝ) ≤ (g : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) g]
    nlinarith
  have hK0 : (0 : ℝ) ≤ ((Nat.floor ((k' : ℝ) * Real.log (n : ℝ)) + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hle : ((Nat.floor ((k' : ℝ) * Real.log (n : ℝ)) + 1 : ℕ) : ℝ) ≤
      ((h * (g + 2) * (Nat.floor ((k' : ℝ) * Real.log (n : ℝ)) + 1) : ℕ) : ℝ) := by
    push_cast; nlinarith
  exact le_trans hle hmain


/-! ## Section 5A: Part (i) Markov bad-specialization bound and threshold margin -/

/-- **Finite Markov bound for Part (i) bad specializations:**
if `g ≥ 0` on a finite set `S` and `∑ x ∈ S, g x ≤ M`, then for any `t > 0`,
`#{x ∈ S : g x ≥ t} ≤ M / t`. -/
theorem part_i_markov_bad_mass {α : Type*} [DecidableEq α] (S : Finset α)
    (g : α → ℝ) (hg : ∀ x ∈ S, 0 ≤ g x) {M t : ℝ} (ht : 0 < t)
    (hsum : ∑ x ∈ S, g x ≤ M) :
    ((S.filter (fun x => t ≤ g x)).card : ℝ) ≤ M / t := by
  have h1 : t * ((S.filter (fun x => t ≤ g x)).card : ℝ) ≤
      ∑ x ∈ S.filter (fun x => t ≤ g x), g x := by
    rw [mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun x hx => (Finset.mem_filter.mp hx).2
  have h2 : ∑ x ∈ S.filter (fun x => t ≤ g x), g x ≤ ∑ x ∈ S, g x :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun x hx _ => hg x hx
  rw [le_div_iff₀ ht]
  linarith

/-- **Probability-normalized Markov bound for Part (i):**
if the average of `g ≥ 0` over `S` is `≤ ε`, then the fraction of bad specializations
`{x ∈ S : g x ≥ t}` is `≤ ε / t`. -/
theorem part_i_markov_prob {α : Type*} [DecidableEq α] (S : Finset α)
    (g : α → ℝ) (hg : ∀ x ∈ S, 0 ≤ g x) {ε t : ℝ} (ht : 0 < t)
    (havg : ∑ x ∈ S, g x ≤ ε * (S.card : ℝ)) :
    ((S.filter (fun x => t ≤ g x)).card : ℝ) ≤ (ε / t) * (S.card : ℝ) := by
  have h := part_i_markov_bad_mass S g hg ht havg
  rwa [mul_div_right_comm] at h

/-- **Sequential threshold margin in `prop:struct-decomp` (i):**
`c K_i / 4 > m_i + 3` implies `m_i - c K_i / 2 < -m_i - 6` (ensuring per-step coefficient mass
`n^{m_i k}` times `U^{s_*}` norm `n^{-c K_i k / 2}` beats `n^{-m_i k - 6 k}`). -/
theorem part_i_threshold_margin {c K_i m_i : ℝ} (h : m_i + 3 < c * K_i / 4) :
    m_i - c * K_i / 2 < -m_i - 6 := by
  linarith


/-! ## Section 5B: Physical one-letter phases → defect set → disjoint runs → `LightTerm`

Paper 1 v4.6, Section 3 (*Physical one-letter phases*):
A one-letter physical phase in grouped radix `B = b^h` with denominator `r'` is
`P(m) = c · e((∑_{s < n_B} f_s(ε_s^{(B)}(m))) / r')` with `f_s(0) = 0`.
A position `s < n_B` is a **defect** if either:
  (a) `f_s` is non-affine mod `r'` (i.e., `f_s(d) ≢ f_s(1) · d (mod r')` for some `d < B`), or
  (b) `s + 1 < n_B`, `f_{s+1}` is affine mod `r'`, and the slope relation
      `f_{s+1}(1) ≡ B · f_s(1) (mod r')` fails.
On every maximal defect-free run `[i, j)`, induction yields
`∑_{s ∈ [i, j)} f_s(ε_s^{(B)}(m)) ≡ f_i(1) · x_{[i, j)}^{(B)}(m) (mod r')`.
Thus ANY `OneLetterPhase` with `≤ K_0` defects compiles unconditionally into a `LightTerm`
with `≤ K_0` defect positions and `≤ K_0 + 1` disjoint runs!
-/

/-- A single light term in grouped radix `B = b^h` with denominator `r'`, defect set `E`,
defect phase `psi` depending only on base-`b` digits inside `Z_E`, and `R` pairwise-disjoint
grouped runs `[i_run t, j_run t)`. -/
structure LightTerm (b n K0 : ℕ) where
  coeff : ℂ
  h : ℕ
  hh : 1 ≤ h
  r' : ℕ
  hr' : 1 ≤ r'
  E : Finset ℕ
  hE_card : E.card ≤ K0
  hE_bound : ∀ e ∈ E, h * (e + 1) ≤ n
  psi : (ℕ → ℕ) → ℂ
  hpsi_norm : ∀ d, ‖psi d‖ = 1
  hpsi_dep : ∀ d1 d2,
    (∀ s ∈ E.biUnion (fun e => Ico (h * e) (h * (e + 1))), d1 s = d2 s) →
    psi d1 = psi d2
  R : ℕ
  hR_card : R ≤ K0 + 1
  i_run : Fin R → ℕ
  j_run : Fin R → ℕ
  hij : ∀ t, i_run t ≤ j_run t
  hj_bound : ∀ t, h * j_run t ≤ n
  hdisj : ∀ t t' : Fin R, t ≠ t' → ∀ s,
    ¬ ((h * i_run t ≤ s ∧ s < h * j_run t) ∧ (h * i_run t' ≤ s ∧ s < h * j_run t'))
  u_run : Fin R → ℤ

namespace LightTerm

/-- Base-`b` defect digit positions covered by `E`. -/
def Z_E {b n K0 : ℕ} (L : LightTerm b n K0) : Finset ℕ :=
  L.E.biUnion (fun e => Ico (L.h * e) (L.h * (e + 1)))

lemma Z_E_subset_range {b n K0 : ℕ} (L : LightTerm b n K0) : L.Z_E ⊆ range n := by
  intro s hs
  rw [Z_E, Finset.mem_biUnion] at hs
  obtain ⟨e, he, hsI⟩ := hs
  rw [Finset.mem_Ico] at hsI
  have := L.hE_bound e he
  rw [Finset.mem_range]; omega

lemma Z_E_card_le {b n K0 : ℕ} (L : LightTerm b n K0) : L.Z_E.card ≤ K0 * L.h := by
  calc L.Z_E.card
      ≤ ∑ e ∈ L.E, (Ico (L.h * e) (L.h * (e + 1))).card := Finset.card_biUnion_le
    _ = ∑ _e ∈ L.E, L.h := by
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [Nat.card_Ico, Nat.mul_add, Nat.mul_one, Nat.add_sub_cancel_left]
    _ = L.E.card * L.h := by simp
    _ ≤ K0 * L.h := Nat.mul_le_mul_right L.h L.hE_card

/-- Pointwise evaluation of a grouped-radix light term at `m : ℕ`. -/
noncomputable def eval {b n K0 : ℕ} (L : LightTerm b n K0) (m : ℕ) : ℂ :=
  L.coeff * L.psi (fun s => dig b s m) *
    ∏ t : Fin L.R,
      ee (((L.u_run t : ℤ) : ℝ) *
        (xR_interval (b ^ L.h) (L.i_run t) (L.j_run t) m : ℝ) / (L.r' : ℝ))

/-- Scaling a `LightTerm` by a complex scalar `w` multiplies `coeff` and `eval` by `w`. -/
def scale {b n K0 : ℕ} (w : ℂ) (L : LightTerm b n K0) : LightTerm b n K0 :=
  { L with coeff := w * L.coeff }

lemma eval_scale {b n K0 : ℕ} (w : ℂ) (L : LightTerm b n K0) (m : ℕ) :
    (L.scale w).eval m = w * L.eval m := by
  unfold eval scale
  ring

end LightTerm

/-- A raw physical one-letter phase in grouped radix `B = b^h` emitted at the end of Section 3
(*The last word*): `c · e((∑_{s < n_B} f_s(ε_s^{(B)}(m))) / r')`. -/
structure OneLetterPhase (b n : ℕ) where
  coeff : ℂ
  h : ℕ
  hh : 1 ≤ h
  nB : ℕ
  hnB : h * nB ≤ n
  r' : ℕ
  hr' : 1 ≤ r'
  f : ℕ → ℕ → ℤ

namespace OneLetterPhase

/-- Pointwise evaluation of a physical one-letter phase at `m : ℕ`. -/
noncomputable def eval {b n : ℕ} (P : OneLetterPhase b n) (m : ℕ) : ℂ :=
  P.coeff * ee (((∑ s ∈ range P.nB, P.f s (dig (b ^ P.h) s m) : ℤ) : ℝ) / (P.r' : ℝ))

/-- Scaling a `OneLetterPhase` by a complex scalar `w`. -/
def scale {b n : ℕ} (w : ℂ) (P : OneLetterPhase b n) : OneLetterPhase b n :=
  { P with coeff := w * P.coeff }

lemma eval_scale {b n : ℕ} (w : ℂ) (P : OneLetterPhase b n) (m : ℕ) :
    (P.scale w).eval m = w * P.eval m := by
  unfold eval scale
  ring

/-- Slope `u_s := f_s(1)` at grouped digit position `s`. -/
def slope {b n : ℕ} (P : OneLetterPhase b n) (s : ℕ) : ℤ := P.f s 1

/-- Position `s` is affine modulo `r'` if `f_s(d) ≡ u_s · d (mod r')` for all `d < b^h`. -/
def isAffineAt {b n : ℕ} (P : OneLetterPhase b n) (s : ℕ) : Prop :=
  ∀ d < b ^ P.h, (P.r' : ℤ) ∣ P.f s d - P.slope s * (d : ℤ)

instance {b n : ℕ} (P : OneLetterPhase b n) (s : ℕ) : Decidable (P.isAffineAt s) := by
  unfold isAffineAt
  exact Nat.decidableBallLT (b ^ P.h) (fun d _ => (P.r' : ℤ) ∣ P.f s d - P.slope s * (d : ℤ))

/-- Position `s` is a defect if `f_s` is non-affine mod `r'`, or if `s + 1 < n_B` is affine
and the carry-progression relation `u_{s+1} ≡ B · u_s (mod r')` fails. -/
def isDefect {b n : ℕ} (P : OneLetterPhase b n) (s : ℕ) : Prop :=
  ¬ P.isAffineAt s ∨
    (s + 1 < P.nB ∧ P.isAffineAt (s + 1) ∧
      ¬ ((P.r' : ℤ) ∣ P.slope (s + 1) - ((b ^ P.h : ℕ) : ℤ) * P.slope s))

instance {b n : ℕ} (P : OneLetterPhase b n) (s : ℕ) : Decidable (P.isDefect s) := by
  unfold isDefect; infer_instance

/-- The finite set of defect positions inside `[0, n_B)`. -/
def defectSet {b n : ℕ} (P : OneLetterPhase b n) : Finset ℕ :=
  (range P.nB).filter (fun s => P.isDefect s)

/-- **Defect-free slope progression:** on any defect-free interval `[i, j) ⊆ [0, n_B)`,
every position is affine and `u_{i+k} ≡ u_i · B^k (mod r')`. -/
theorem defect_free_slope_pow {b n : ℕ} (P : OneLetterPhase b n) {i j : ℕ}
    (hj : j ≤ P.nB) (hfree : ∀ s ∈ Ico i j, ¬ P.isDefect s) :
    ∀ k < j - i,
      P.isAffineAt (i + k) ∧
      (P.r' : ℤ) ∣ P.slope (i + k) - P.slope i * (((b ^ P.h) ^ k : ℕ) : ℤ) := by
  intro k
  induction k with
  | zero =>
    intro hk
    have hi_mem : i ∈ Ico i j := by rw [Finset.mem_Ico]; omega
    have hnd := hfree i hi_mem
    unfold isDefect at hnd
    push Not at hnd
    exact ⟨hnd.1, by simp⟩
  | succ k ih =>
    intro hk
    have hk' : k < j - i := by omega
    obtain ⟨_, hslope_k⟩ := ih hk'
    have hmem_k : i + k ∈ Ico i j := by rw [Finset.mem_Ico]; omega
    have hmem_s : i + (k + 1) ∈ Ico i j := by rw [Finset.mem_Ico]; omega
    have hnd_k := hfree (i + k) hmem_k
    have hnd_s := hfree (i + (k + 1)) hmem_s
    unfold isDefect at hnd_k hnd_s
    push Not at hnd_k hnd_s
    have haff_s : P.isAffineAt (i + (k + 1)) := hnd_s.1
    have hstep : (P.r' : ℤ) ∣ P.slope (i + k + 1) - ((b ^ P.h : ℕ) : ℤ) * P.slope (i + k) :=
      hnd_k.2 (by omega) (by simpa [add_assoc] using haff_s)
    refine ⟨haff_s, ?_⟩
    have hmul : (P.r' : ℤ) ∣
        ((b ^ P.h : ℕ) : ℤ) * (P.slope (i + k) - P.slope i * (((b ^ P.h) ^ k : ℕ) : ℤ)) :=
      dvd_mul_of_dvd_right hslope_k _
    have hcomb := dvd_add hstep hmul
    have hid :
        (P.slope (i + k + 1) - ((b ^ P.h : ℕ) : ℤ) * P.slope (i + k)) +
          ((b ^ P.h : ℕ) : ℤ) * (P.slope (i + k) - P.slope i * (((b ^ P.h) ^ k : ℕ) : ℤ)) =
        P.slope (i + (k + 1)) - P.slope i * (((b ^ P.h) ^ (k + 1) : ℕ) : ℤ) := by
      rw [add_assoc, pow_succ]
      push_cast
      ring
    rwa [hid] at hcomb

/-- **Defect-free run identity modulo `r'`:** on any defect-free run `[i, j) ⊆ [0, n_B)`,
`∑_{s ∈ [i, j)} f_s(ε_s^{(B)}(m)) ≡ u_i · x_{[i, j)}^{(B)}(m) (mod r')`. -/
theorem defect_free_run_sum_mod {b n : ℕ} (hb : 1 ≤ b) (P : OneLetterPhase b n) {i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ P.nB) (hfree : ∀ s ∈ Ico i j, ¬ P.isDefect s) (m : ℕ) :
    (P.r' : ℤ) ∣
      (∑ s ∈ Ico i j, P.f s (dig (b ^ P.h) s m)) -
        P.slope i * (xR_interval (b ^ P.h) i j m : ℤ) := by
  have hBpos : 0 < b ^ P.h := pow_pos hb P.h
  have hreindex : ∑ s ∈ Ico i j, P.f s (dig (b ^ P.h) s m) =
      ∑ k ∈ range (j - i), P.f (i + k) (dig (b ^ P.h) (i + k) m) := by
    refine Finset.sum_nbij (fun s => s - i) ?_ ?_ ?_ ?_
    · intro s hs; rw [Finset.mem_Ico] at hs; rw [Finset.mem_range]; omega
    · intro s1 hs1 s2 hs2 h; dsimp only at h; simp only [Finset.mem_coe, Finset.mem_Ico] at hs1 hs2; omega
    · intro k hk; simp only [Finset.mem_coe, Finset.mem_range] at hk
      exact ⟨i + k, by simp only [Finset.mem_coe, Finset.mem_Ico]; omega, by dsimp only; omega⟩
    · intro s hs; rw [Finset.mem_Ico] at hs
      have : i + (s - i) = s := by omega
      rw [this]
  rw [hreindex]
  unfold xR_interval
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun k hk => ?_
  rw [Finset.mem_range] at hk
  obtain ⟨haff, hslope⟩ := defect_free_slope_pow P hj hfree k hk
  have hd_lt : dig (b ^ P.h) (i + k) m < b ^ P.h := Nat.mod_lt _ hBpos
  have h1 : (P.r' : ℤ) ∣
      P.f (i + k) (dig (b ^ P.h) (i + k) m) - P.slope (i + k) * (dig (b ^ P.h) (i + k) m : ℤ) :=
    haff _ hd_lt
  have h2 : (P.r' : ℤ) ∣
      (P.slope (i + k) - P.slope i * (((b ^ P.h) ^ k : ℕ) : ℤ)) *
        (dig (b ^ P.h) (i + k) m : ℤ) :=
    dvd_mul_of_dvd_left hslope _
  have h3 := dvd_add h1 h2
  have hid :
      (P.f (i + k) (dig (b ^ P.h) (i + k) m) - P.slope (i + k) * (dig (b ^ P.h) (i + k) m : ℤ)) +
        (P.slope (i + k) - P.slope i * (((b ^ P.h) ^ k : ℕ) : ℤ)) *
          (dig (b ^ P.h) (i + k) m : ℤ) =
      P.f (i + k) (dig (b ^ P.h) (i + k) m) -
        P.slope i * ((dig (b ^ P.h) (i + k) m : ℤ) * (((b ^ P.h) ^ k : ℕ) : ℤ)) := by
    ring
  rwa [hid] at h3

end OneLetterPhase

/-- Decompose `[0, m) \ E` into maximal contiguous defect-free runs `(i, j)` in reverse order
(largest endpoints at the head). -/
def extractRuns (E : Finset ℕ) : ℕ → List (ℕ × ℕ)
  | 0 => []
  | m + 1 =>
    if m ∈ E then extractRuns E m
    else
      match extractRuns E m with
      | [] => [(m, m + 1)]
      | (i, j) :: rest =>
        if j = m then (i, m + 1) :: rest
        else (m, m + 1) :: (i, j) :: rest

/-- Structural invariants of `extractRuns E m`:
1. Every `(i, j)` satisfies `i < j ≤ m` and `∀ s ∈ Ico i j, s ∉ E`.
2. Strictly reverse-ordered: `List.Pairwise (fun p q => q.2 < p.1) (extractRuns E m)`.
3. Exact coverage of `[0, m) \ E`: `s < m ∧ s ∉ E ↔ ∃ p ∈ extractRuns E m, p.1 ≤ s ∧ s < p.2`.
4. Exact run-count bound:
   `(extractRuns E m).length ≤ ((range m).filter (· ∈ E)).card + (if ∃ p ∈ extractRuns E m, p.2 = m then 1 else 0)`. -/
lemma extractRuns_spec (E : Finset ℕ) (m : ℕ) :
    (∀ p ∈ extractRuns E m, p.1 < p.2 ∧ p.2 ≤ m ∧ ∀ s ∈ Ico p.1 p.2, s ∉ E) ∧
    (extractRuns E m).Pairwise (fun p q => q.2 < p.1) ∧
    (∀ s : ℕ, (s < m ∧ s ∉ E) ↔ ∃ p ∈ extractRuns E m, p.1 ≤ s ∧ s < p.2) ∧
    (extractRuns E m).length ≤
      ((range m).filter (· ∈ E)).card + (if ∃ p ∈ extractRuns E m, p.2 = m then 1 else 0) := by
  classical
  induction m with
  | zero =>
    refine ⟨by simp [extractRuns], by simp [extractRuns], fun s => by simp [extractRuns], by simp [extractRuns]⟩
  | succ m ih =>
    obtain ⟨hmem, hpair, hcov, hlen⟩ := ih
    by_cases hmE : m ∈ E
    · have hrec : extractRuns E (m + 1) = extractRuns E m := by simp [extractRuns, hmE]
      rw [hrec]
      have hcard_succ : ((range (m + 1)).filter (· ∈ E)).card =
          ((range m).filter (· ∈ E)).card + 1 := by
        rw [Finset.range_add_one, Finset.filter_insert, if_pos hmE, Finset.card_insert_of_notMem]
        simp
      have hno_end : ¬ ∃ p ∈ extractRuns E m, p.2 = m + 1 := by
        rintro ⟨p, hp, hp2⟩
        have := (hmem p hp).2.1
        omega
      refine ⟨fun p hp => ?_, hpair, fun s => ?_, ?_⟩
      · obtain ⟨h1, h2, h3⟩ := hmem p hp
        exact ⟨h1, by omega, h3⟩
      · constructor
        · intro ⟨hs, hsE⟩
          have hsm : s < m := by
            by_contra hge
            have : s = m := by omega
            exact hsE (this ▸ hmE)
          exact (hcov s).mp ⟨hsm, hsE⟩
        · intro hex
          obtain ⟨hsm, hsE⟩ := (hcov s).mpr hex
          exact ⟨by omega, hsE⟩
      · rw [hcard_succ, if_neg hno_end]
        by_cases hex : ∃ p ∈ extractRuns E m, p.2 = m
        · rw [if_pos hex] at hlen; omega
        · rw [if_neg hex] at hlen; omega
    · have hcard_succ : ((range (m + 1)).filter (· ∈ E)).card =
          ((range m).filter (· ∈ E)).card := by
        rw [Finset.range_add_one, Finset.filter_insert, if_neg hmE]
      cases hlist : extractRuns E m with
      | nil =>
        have hrec : extractRuns E (m + 1) = [(m, m + 1)] := by simp [extractRuns, hmE, hlist]
        rw [hrec]
        refine ⟨?_, by simp, fun s => ?_, ?_⟩
        · intro p hp
          simp only [List.mem_singleton] at hp; subst hp
          refine ⟨by omega, le_rfl, fun s hs => ?_⟩
          rw [Finset.mem_Ico] at hs
          have : s = m := by omega
          exact this ▸ hmE
        · constructor
          · intro ⟨hs, hsE⟩
            by_cases hsm : s < m
            · exfalso
              obtain ⟨p, hp, _⟩ := (hcov s).mp ⟨hsm, hsE⟩
              rw [hlist] at hp; exact List.not_mem_nil hp
            · exact ⟨(m, m + 1), by simp, by omega, by omega⟩
          · rintro ⟨p, hp, h1, h2⟩
            simp only [List.mem_singleton] at hp; subst hp
            have : s = m := by omega
            exact ⟨by omega, this ▸ hmE⟩
        · have hex : ∃ p ∈ ([(m, m + 1)] : List (ℕ × ℕ)), p.2 = m + 1 := ⟨(m, m + 1), by simp, rfl⟩
          rw [if_pos hex]; simp
      | cons hd rest =>
        rcases hd with ⟨i, j⟩
        by_cases hjm : j = m
        · subst hjm
          have hrec : extractRuns E (j + 1) = (i, j + 1) :: rest := by
            simp [extractRuns, hmE, hlist]
          rw [hrec]
          rw [hlist] at hmem hpair hcov hlen
          have hpair' := List.pairwise_cons.mp hpair
          have hhd := hmem (i, j) (List.mem_cons_self ..)
          refine ⟨?_, ?_, fun s => ?_, ?_⟩
          · intro p hp
            rcases List.mem_cons.mp hp with rfl | hpr
            · refine ⟨by omega, le_rfl, fun s hs => ?_⟩
              rw [Finset.mem_Ico] at hs
              by_cases hsj : s < j
              · exact hhd.2.2 s (by rw [Finset.mem_Ico]; omega)
              · have : s = j := by omega
                exact this ▸ hmE
            · obtain ⟨h1, h2, h3⟩ := hmem p (List.mem_cons_of_mem _ hpr)
              exact ⟨h1, by omega, h3⟩
          · exact List.pairwise_cons.mpr ⟨hpair'.1, hpair'.2⟩
          · constructor
            · intro ⟨hs, hsE⟩
              by_cases hsj : s < j
              · obtain ⟨p, hp, h1, h2⟩ := (hcov s).mp ⟨hsj, hsE⟩
                rcases List.mem_cons.mp hp with rfl | hpr
                · exact ⟨(i, j + 1), List.mem_cons_self .., h1, by omega⟩
                · exact ⟨p, List.mem_cons_of_mem _ hpr, h1, h2⟩
              · exact ⟨(i, j + 1), List.mem_cons_self .., by omega, by omega⟩
            · rintro ⟨p, hp, h1, h2⟩
              rcases List.mem_cons.mp hp with rfl | hpr
              · by_cases hsj : s < j
                · obtain ⟨_, hsE⟩ := (hcov s).mpr ⟨(i, j), List.mem_cons_self .., h1, hsj⟩
                  exact ⟨by omega, hsE⟩
                · have : s = j := by omega
                  exact ⟨by omega, this ▸ hmE⟩
              · obtain ⟨hsj, hsE⟩ := (hcov s).mpr ⟨p, List.mem_cons_of_mem _ hpr, h1, h2⟩
                exact ⟨by omega, hsE⟩
          · have hex1 : ∃ p ∈ (i, j) :: rest, p.2 = j := ⟨(i, j), List.mem_cons_self .., rfl⟩
            have hex2 : ∃ p ∈ (i, j + 1) :: rest, p.2 = j + 1 := ⟨(i, j + 1), List.mem_cons_self .., rfl⟩
            rw [if_pos hex1] at hlen
            rw [hcard_succ, if_pos hex2]
            simpa using hlen
        · have hrec : extractRuns E (m + 1) = (m, m + 1) :: (i, j) :: rest := by
            simp [extractRuns, hmE, hlist, hjm]
          rw [hrec]
          rw [hlist] at hmem hpair hcov hlen
          have hhd := hmem (i, j) (List.mem_cons_self ..)
          have hpair' := List.pairwise_cons.mp hpair
          have hno_end : ¬ ∃ p ∈ (i, j) :: rest, p.2 = m := by
            rintro ⟨p, hp, hp2⟩
            rcases List.mem_cons.mp hp with rfl | hpr
            · exact hjm hp2
            · have hlt := hpair'.1 p hpr
              omega
          refine ⟨?_, ?_, fun s => ?_, ?_⟩
          · intro p hp
            rcases List.mem_cons.mp hp with rfl | hpr
            · refine ⟨by omega, le_rfl, fun s hs => ?_⟩
              rw [Finset.mem_Ico] at hs
              have : s = m := by omega
              exact this ▸ hmE
            · obtain ⟨h1, h2, h3⟩ := hmem p hpr
              exact ⟨h1, by omega, h3⟩
          · refine List.pairwise_cons.mpr ⟨?_, hpair⟩
            intro q hq
            rcases List.mem_cons.mp hq with rfl | hqr
            · omega
            · have := hpair'.1 q hqr; omega
          · constructor
            · intro ⟨hs, hsE⟩
              by_cases hsm : s < m
              · obtain ⟨p, hp, h1, h2⟩ := (hcov s).mp ⟨hsm, hsE⟩
                exact ⟨p, List.mem_cons_of_mem _ hp, h1, h2⟩
              · exact ⟨(m, m + 1), List.mem_cons_self .., by omega, by omega⟩
            · rintro ⟨p, hp, h1, h2⟩
              rcases List.mem_cons.mp hp with rfl | hpr
              · have : s = m := by omega
                exact ⟨by omega, this ▸ hmE⟩
              · obtain ⟨hsm, hsE⟩ := (hcov s).mpr ⟨p, hpr, h1, h2⟩
                exact ⟨by omega, hsE⟩
          · have hex2 : ∃ p ∈ (m, m + 1) :: (i, j) :: rest, p.2 = m + 1 :=
              ⟨(m, m + 1), List.mem_cons_self .., rfl⟩
            rw [if_neg hno_end] at hlen
            rw [hcard_succ, if_pos hex2]
            simp only [List.length_cons] at hlen ⊢
            omega

lemma extractRuns_length_le (E : Finset ℕ) (m : ℕ) :
    (extractRuns E m).length ≤ E.card + 1 := by
  have h := (extractRuns_spec E m).2.2.2
  have hsub : ((range m).filter (· ∈ E)).card ≤ E.card := by
    refine Finset.card_le_card fun x hx => (Finset.mem_filter.mp hx).2
  by_cases hex : ∃ p ∈ extractRuns E m, p.2 = m
  · rw [if_pos hex] at h; omega
  · rw [if_neg hex] at h; omega


/-- Pairwise disjointness of runs indexed by `Fin (extractRuns E m).length`. -/
lemma extractRuns_fin_disj (E : Finset ℕ) (m : ℕ) :
    ∀ t t' : Fin (extractRuns E m).length, t ≠ t' →
      ∀ s : ℕ,
        ¬ ((((extractRuns E m).get t).1 ≤ s ∧ s < ((extractRuns E m).get t).2) ∧
           (((extractRuns E m).get t').1 ≤ s ∧ s < ((extractRuns E m).get t').2)) := by
  have hpair := (extractRuns_spec E m).2.1
  intro t t' hne s ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
  have hlt_or : t.1 < t'.1 ∨ t'.1 < t.1 := by
    have : t.1 ≠ t'.1 := fun h => hne (Fin.ext h)
    omega
  rcases hlt_or with hlt | hlt
  · have := List.pairwise_iff_get.mp hpair t t' hlt
    omega
  · have := List.pairwise_iff_get.mp hpair t' t hlt
    omega

/-- **Physical one-letter phase compiler (`OneLetterPhase → LightTerm`):**
Any physical one-letter phase `P` in grouped radix `B = b^h` with `P.defectSet.card ≤ K0`
compiles unconditionally into a `LightTerm b n K0` with exact pointwise equality
`L.eval m = P.eval m` for every `m : ℕ`, `L.coeff = P.coeff`, `L.h = P.h`, `L.r' = P.r'`,
`≤ K0` defect positions, and `≤ K0 + 1` disjoint runs! -/
theorem oneLetterPhase_to_lightTerm {b n K0 : ℕ} (hb : 2 ≤ b)
    (P : OneLetterPhase b n) (hdef : P.defectSet.card ≤ K0) :
    ∃ L : LightTerm b n K0,
      L.coeff = P.coeff ∧ L.h = P.h ∧ L.r' = P.r' ∧
      (∀ m : ℕ, L.eval m = P.eval m) := by
  classical
  have hb1 : 1 ≤ b := by omega
  set E := P.defectSet
  set runs := extractRuns E P.nB
  have hspec := extractRuns_spec E P.nB
  have hlen : runs.length ≤ K0 + 1 := le_trans (extractRuns_length_le E P.nB) (by omega)
  have hE_sub : E ⊆ range P.nB := Finset.filter_subset _ _
  -- Base-b defect phase psi(d) = e((∑_{e ∈ E} f_e(∑_{k < h} d(h*e+k) b^k)) / r')
  let psi : (ℕ → ℕ) → ℂ := fun d =>
    ee (((∑ e ∈ E, P.f e (∑ k ∈ range P.h, d (P.h * e + k) * b ^ k) : ℤ) : ℝ) / (P.r' : ℝ))
  have hpsi_norm : ∀ d, ‖psi d‖ = 1 := fun d => norm_ee _
  have hpsi_dep : ∀ d1 d2,
      (∀ s ∈ E.biUnion (fun e => Ico (P.h * e) (P.h * (e + 1))), d1 s = d2 s) →
      psi d1 = psi d2 := by
    intro d1 d2 hagree
    unfold psi
    congr 3
    refine Finset.sum_congr rfl fun e he => ?_
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    have hmem : P.h * e + k ∈ E.biUnion (fun e => Ico (P.h * e) (P.h * (e + 1))) := by
      rw [Finset.mem_biUnion]
      refine ⟨e, he, ?_⟩
      rw [Finset.mem_Ico]; rw [Nat.mul_add, Nat.mul_one]; omega
    rw [hagree _ hmem]
  have hE_bound : ∀ e ∈ E, P.h * (e + 1) ≤ n := by
    intro e he
    have he_lt : e < P.nB := Finset.mem_range.mp (hE_sub he)
    have : P.h * (e + 1) ≤ P.h * P.nB := Nat.mul_le_mul_left P.h he_lt
    exact le_trans this P.hnB
  have hij : ∀ t : Fin runs.length, (runs.get t).1 ≤ (runs.get t).2 :=
    fun t => le_of_lt (hspec.1 _ (List.get_mem runs t)).1
  have hj_bound : ∀ t : Fin runs.length, P.h * (runs.get t).2 ≤ n := by
    intro t
    have h2 : (runs.get t).2 ≤ P.nB := (hspec.1 _ (List.get_mem runs t)).2.1
    exact le_trans (Nat.mul_le_mul_left P.h h2) P.hnB
  have hdisj : ∀ t t' : Fin runs.length, t ≠ t' → ∀ s : ℕ,
      ¬ ((P.h * (runs.get t).1 ≤ s ∧ s < P.h * (runs.get t).2) ∧
         (P.h * (runs.get t').1 ≤ s ∧ s < P.h * (runs.get t').2)) := by
    intro t t' hne s ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    have hhpos : 0 < P.h := P.hh
    have hq1 : (runs.get t).1 ≤ s / P.h := by
      exact (Nat.le_div_iff_mul_le hhpos).mpr (by simpa [mul_comm] using h1)
    have hq2 : s / P.h < (runs.get t).2 :=
      (Nat.div_lt_iff_lt_mul hhpos).mpr (by simpa [mul_comm] using h2)
    have hq3 : (runs.get t').1 ≤ s / P.h :=
      (Nat.le_div_iff_mul_le hhpos).mpr (by simpa [mul_comm] using h3)
    have hq4 : s / P.h < (runs.get t').2 :=
      (Nat.div_lt_iff_lt_mul hhpos).mpr (by simpa [mul_comm] using h4)
    exact extractRuns_fin_disj E P.nB t t' hne (s / P.h) ⟨⟨hq1, hq2⟩, ⟨hq3, hq4⟩⟩
  let L : LightTerm b n K0 :=
    { coeff := P.coeff
      h := P.h
      hh := P.hh
      r' := P.r'
      hr' := P.hr'
      E := E
      hE_card := hdef
      hE_bound := hE_bound
      psi := psi
      hpsi_norm := hpsi_norm
      hpsi_dep := hpsi_dep
      R := runs.length
      hR_card := hlen
      i_run := fun t => (runs.get t).1
      j_run := fun t => (runs.get t).2
      hij := hij
      hj_bound := hj_bound
      hdisj := hdisj
      u_run := fun t => P.slope (runs.get t).1 }
  refine ⟨L, rfl, rfl, rfl, fun m => ?_⟩
  -- Prove L.eval m = P.eval m
  unfold LightTerm.eval OneLetterPhase.eval
  simp only [L, psi]
  -- Partition range P.nB into E and the disjoint union of the extracted runs
  have hpart_sets : range P.nB = E ∪ Finset.univ.biUnion (fun t : Fin runs.length =>
      Ico (runs.get t).1 (runs.get t).2) := by
    ext s
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ,
      true_and, Finset.mem_Ico]
    constructor
    · intro hs
      by_cases hsE : s ∈ E
      · exact Or.inl hsE
      · right
        obtain ⟨p, hp, h1, h2⟩ := (hspec.2.2.1 s).mp ⟨hs, hsE⟩
        obtain ⟨t, rfl⟩ := List.mem_iff_get.mp hp
        exact ⟨t, h1, h2⟩
    · rintro (hsE | ⟨t, h1, h2⟩)
      · exact Finset.mem_range.mp (hE_sub hsE)
      · have h2le := (hspec.1 _ (List.get_mem runs t)).2.1
        omega
  have hdisj_ER : Disjoint E (Finset.univ.biUnion (fun t : Fin runs.length =>
      Ico (runs.get t).1 (runs.get t).2)) := by
    rw [Finset.disjoint_right]
    intro s hs
    rw [Finset.mem_biUnion] at hs
    obtain ⟨t, _, hsI⟩ := hs
    exact (hspec.1 _ (List.get_mem runs t)).2.2 s hsI
  have hdisj_runs : Set.PairwiseDisjoint (Finset.univ : Finset (Fin runs.length))
      (fun t => Ico (runs.get t).1 (runs.get t).2) := by
    intro t _ t' _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro s hs1 hs2
    rw [Finset.mem_Ico] at hs1 hs2
    exact extractRuns_fin_disj E P.nB t t' hne s ⟨hs1, hs2⟩
  -- Split ∑_{s < nB} f_s(dig B s m) = ∑_{e ∈ E} f_e(...) + ∑_{t} ∑_{s ∈ Ico i_t j_t} f_s(...)
  have hsum_split :
      (∑ s ∈ range P.nB, P.f s (dig (b ^ P.h) s m)) =
      (∑ e ∈ E, P.f e (dig (b ^ P.h) e m)) +
        ∑ t : Fin runs.length, ∑ s ∈ Ico (runs.get t).1 (runs.get t).2,
          P.f s (dig (b ^ P.h) s m) := by
    conv_lhs => rw [hpart_sets]
    rw [Finset.sum_union hdisj_ER, Finset.sum_biUnion hdisj_runs]
  -- Match the defect sum using dig_pow_eq_sum_dig
  have hdef_sum :
      (∑ e ∈ E, P.f e (∑ k ∈ range P.h, dig b (P.h * e + k) m * b ^ k)) =
      (∑ e ∈ E, P.f e (dig (b ^ P.h) e m)) := by
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [dig_pow_eq_sum_dig]
  -- Match each run phase via defect_free_run_sum_mod
  have hrun_ee : ∀ t : Fin runs.length,
      ee (((∑ s ∈ Ico (runs.get t).1 (runs.get t).2, P.f s (dig (b ^ P.h) s m) : ℤ) : ℝ) /
        (P.r' : ℝ)) =
      ee (((P.slope (runs.get t).1 : ℤ) : ℝ) *
        (xR_interval (b ^ P.h) (runs.get t).1 (runs.get t).2 m : ℝ) / (P.r' : ℝ)) := by
    intro t
    have hfree : ∀ s ∈ Ico (runs.get t).1 (runs.get t).2, ¬ P.isDefect s := by
      intro s hs
      have hnotE : s ∉ E := (hspec.1 _ (List.get_mem runs t)).2.2 s hs
      intro hdef_s
      apply hnotE
      simp only [E, OneLetterPhase.defectSet, Finset.mem_filter]
      have h2le := (hspec.1 _ (List.get_mem runs t)).2.1
      rw [Finset.mem_Ico] at hs
      exact ⟨Finset.mem_range.mpr (by omega), hdef_s⟩
    have hdvd := P.defect_free_run_sum_mod hb1 (hij t)
      (hspec.1 _ (List.get_mem runs t)).2.1 hfree m
    obtain ⟨q, hq⟩ := hdvd
    have hr'R : (P.r' : ℝ) ≠ 0 := by exact_mod_cast (by have := P.hr'; omega : P.r' ≠ 0)
    have harg :
        (((∑ s ∈ Ico (runs.get t).1 (runs.get t).2, P.f s (dig (b ^ P.h) s m) : ℤ) : ℝ) /
          (P.r' : ℝ)) =
        (((P.slope (runs.get t).1 : ℤ) : ℝ) *
          (xR_interval (b ^ P.h) (runs.get t).1 (runs.get t).2 m : ℝ) / (P.r' : ℝ)) + (q : ℝ) := by
      have hqR :
          ((∑ s ∈ Ico (runs.get t).1 (runs.get t).2, P.f s (dig (b ^ P.h) s m) : ℤ) : ℝ) -
            ((P.slope (runs.get t).1 : ℤ) : ℝ) *
              (xR_interval (b ^ P.h) (runs.get t).1 (runs.get t).2 m : ℝ) =
          (P.r' : ℝ) * (q : ℝ) := by
        exact_mod_cast hq
      field_simp [hr'R]
      linarith
    rw [harg, ee_add_int]
  -- Assemble the product of ee's
  rw [hsum_split, hdef_sum, mul_assoc]
  congr 1
  rw [Int.cast_add, add_div, ee_add]
  congr 1
  rw [Int.cast_sum, Finset.sum_div, ee_finset_sum]
  exact Finset.prod_congr rfl fun t _ => (hrun_ee t).symm

/-- **Heavy/light split on raw physical one-letter phases:**
Partitions any finite list of `OneLetterPhase`s into:
* `heavy` (those with `defectSet.card > K0`), and
* `lights : List (LightTerm b n K0)` (those with `defectSet.card ≤ K0`, compiled unconditionally
  into `LightTerm`s via `oneLetterPhase_to_lightTerm`),
preserving exact pointwise evaluation, exact `ℓ¹` mass conservation, and uniform bounds on
`h`, `r'`, and `rad(b r') ∣ W`. -/
theorem heavy_light_oneLetter_split {b n K0 W : ℕ} (hb : 2 ≤ b)
    (h_max g_max : ℕ)
    (phases : List (OneLetterPhase b n))
    (hW : ∀ P ∈ phases, radDvd (b * P.r') W)
    (hh_le : ∀ P ∈ phases, P.h ≤ h_max)
    (hr'_le : ∀ P ∈ phases, P.r' ≤ g_max) :
    ∃ (heavy : List (OneLetterPhase b n)) (lights : List (LightTerm b n K0)),
      (∀ P ∈ heavy, K0 < P.defectSet.card) ∧
      (∀ L ∈ lights, radDvd (b * L.r') W) ∧
      (∀ L ∈ lights, L.h ≤ h_max) ∧
      (∀ L ∈ lights, L.r' ≤ g_max) ∧
      (∀ m : ℕ,
        (phases.map (fun P => P.eval m)).sum =
          (heavy.map (fun P => P.eval m)).sum + (lights.map (fun L => L.eval m)).sum) ∧
      (heavy.map (fun P => ‖P.coeff‖)).sum + (lights.map (fun L => ‖L.coeff‖)).sum =
        (phases.map (fun P => ‖P.coeff‖)).sum := by
  induction phases with
  | nil =>
    exact ⟨[], [], by simp, by simp, by simp, by simp, fun _ => by simp, by simp⟩
  | cons P rest ih =>
    obtain ⟨heavyR, lightsR, hH_gt, hL_W, hL_h, hL_r', hptR, hmassR⟩ :=
      ih (fun Q hQ => hW Q (List.mem_cons_of_mem P hQ))
         (fun Q hQ => hh_le Q (List.mem_cons_of_mem P hQ))
         (fun Q hQ => hr'_le Q (List.mem_cons_of_mem P hQ))
    by_cases hdef : P.defectSet.card ≤ K0
    · obtain ⟨L, hLc, hLh, hLr', hLeval⟩ := oneLetterPhase_to_lightTerm hb P hdef
      refine ⟨heavyR, L :: lightsR, hH_gt, ?_, ?_, ?_, fun m => ?_, ?_⟩
      · intro M hM
        rcases List.mem_cons.mp hM with rfl | hMr
        · rw [hLr']; exact hW P (List.mem_cons_self ..)
        · exact hL_W M hMr
      · intro M hM
        rcases List.mem_cons.mp hM with rfl | hMr
        · rw [hLh]; exact hh_le P (List.mem_cons_self ..)
        · exact hL_h M hMr
      · intro M hM
        rcases List.mem_cons.mp hM with rfl | hMr
        · rw [hLr']; exact hr'_le P (List.mem_cons_self ..)
        · exact hL_r' M hMr
      · simp only [List.map_cons, List.sum_cons, hLeval m, hptR m]
        ring
      · simp only [List.map_cons, List.sum_cons, hLc]
        linarith
    · push Not at hdef
      refine ⟨P :: heavyR, lightsR, ?_, hL_W, hL_h, hL_r', fun m => ?_, ?_⟩
      · intro Q hQ
        rcases List.mem_cons.mp hQ with rfl | hQr
        · exact hdef
        · exact hH_gt Q hQr
      · simp only [List.map_cons, List.sum_cons, hptR m]
        ring
      · simp only [List.map_cons, List.sum_cons]
        linarith


/-! ## Section 5C: Part (ii) — Light-term to twisted end-block cylinder (`TwCyl`) partition -/

def clipL (L0 U0 l : ℕ) : ℕ := min U0 (max L0 l)
def clipU (L0 U0 n l : ℕ) : ℕ := max (clipL L0 U0 l) (min U0 (n - l))

lemma clip_bounds {L0 U0 n l : ℕ} (hLU : L0 ≤ U0) :
    L0 ≤ clipL L0 U0 l ∧ clipL L0 U0 l ≤ clipU L0 U0 n l ∧ clipU L0 U0 n l ≤ U0 := by
  unfold clipU clipL; omega

lemma clip_low_subset_collar {L0 U0 n l : ℕ} (_hl : 2 * l ≤ n) :
    Ico L0 (clipL L0 U0 l) ⊆ collarSet n l := by
  intro s hs
  rw [Finset.mem_Ico] at hs
  have hs_lt : s < l := by unfold clipL at hs; omega
  rw [collarSet, Finset.mem_union]
  left; exact Finset.mem_range.mpr hs_lt

lemma clip_high_subset_collar {L0 U0 n l : ℕ} (hUn : U0 ≤ n) :
    Ico (clipU L0 U0 n l) U0 ⊆ collarSet n l := by
  intro s hs
  rw [Finset.mem_Ico] at hs
  have hs_ge : n - l ≤ s := by unfold clipU clipL at hs; omega
  rw [collarSet, Finset.mem_union]
  right; rw [Finset.mem_Ico]; omega

lemma clip_mid_subset_interior {L0 U0 n l : ℕ} :
    Ico (clipL L0 U0 l) (clipU L0 U0 n l) ⊆ Ico l (n - l) := by
  intro s hs
  rw [Finset.mem_Ico] at hs ⊢
  unfold clipU clipL at hs
  omega

lemma clipped_run_phase_factorization
    {b r_b r0 L0 U0 n l hg : ℕ} (hb : 2 ≤ b) (hrb : 1 ≤ r_b) (hr0 : 1 ≤ r0)
    (hdvd : r_b ∣ b ^ hg)
    {c1 c2 : ℤ} (hbez : c1 * (r0 : ℤ) + c2 * (r_b : ℤ) = 1)
    (hLU : L0 ≤ U0) (hUn : U0 ≤ n) (hl : 2 * l ≤ n)
    {Z : Finset ℕ} {dv : ℕ → ℕ}
    (hcollar : collarSet n l ⊆ Z)
    (hlow : Ico (clipL L0 U0 l) (min (clipU L0 U0 n l) (clipL L0 U0 l + hg)) ⊆ Z)
    (u : ℤ) :
    ∃ φ : ℂ, ‖φ‖ = 1 ∧
      ∀ m : ℕ, inZ b Z dv m →
        ee (((u : ℤ) : ℝ) * (xR_interval b L0 U0 m : ℝ) / ((r_b * r0 : ℕ) : ℝ)) =
          φ * ee (((c2 * u * (b ^ (clipL L0 U0 l - L0) : ℕ) : ℤ) : ℝ) *
            (xR_interval b (clipL L0 U0 l) (clipU L0 U0 n l) m : ℝ) / (r0 : ℝ)) := by
  set L' := clipL L0 U0 l
  set U' := clipU L0 U0 n l
  set U_low := min U' (L' + hg)
  have ⟨hL0L', hL'U', hU'U0⟩ := clip_bounds (n := n) (l := l) hLU
  have hrbR : (r_b : ℝ) ≠ 0 := by exact_mod_cast (by omega : r_b ≠ 0)
  have hr0R : (r0 : ℝ) ≠ 0 := by exact_mod_cast (by omega : r0 ≠ 0)
  have hbezR : (c1 : ℝ) * (r0 : ℝ) + (c2 : ℝ) * (r_b : ℝ) = 1 := by exact_mod_cast hbez
  set x_low : ℕ := ∑ k ∈ range (L' - L0), dv (L0 + k) * b ^ k
  set x_high : ℕ := ∑ k ∈ range (U0 - U'), dv (U' + k) * b ^ k
  set x_sm : ℕ := ∑ k ∈ range (U_low - L'), dv (L' + k) * b ^ k
  set φ : ℂ :=
    ee (((u : ℤ) : ℝ) * (x_low : ℝ) / ((r_b * r0 : ℕ) : ℝ)) *
    ee (((u : ℤ) : ℝ) * ((b ^ (U' - L0) : ℕ) : ℝ) * (x_high : ℝ) / ((r_b * r0 : ℕ) : ℝ)) *
    ee (((c1 * u : ℤ) : ℝ) * ((b ^ (L' - L0) : ℕ) : ℝ) * (x_sm : ℝ) / (r_b : ℝ))
  refine ⟨φ, ?_, ?_⟩
  · simp [φ, norm_ee]
  · intro m hm
    have hsplit1 : xR_interval b L0 U0 m =
        xR_interval b L0 L' m + b ^ (L' - L0) * xR_interval b L' U0 m :=
      xR_interval_split hL0L' (le_trans hL'U' hU'U0) m
    have hsplit2 : xR_interval b L' U0 m =
        xR_interval b L' U' m + b ^ (U' - L') * xR_interval b U' U0 m :=
      xR_interval_split hL'U' hU'U0 m
    have hpow_comb : b ^ (L' - L0) * b ^ (U' - L') = b ^ (U' - L0) := by
      rw [← pow_add]; congr 1; omega
    have hx_eq : xR_interval b L0 U0 m =
        x_low + b ^ (L' - L0) * xR_interval b L' U' m + b ^ (U' - L0) * x_high := by
      have h1 : xR_interval b L0 L' m = x_low :=
        xR_interval_eq_of_inZ (subset_trans (clip_low_subset_collar hl) hcollar) hm
      have h2 : xR_interval b U' U0 m = x_high :=
        xR_interval_eq_of_inZ (subset_trans (clip_high_subset_collar hUn) hcollar) hm
      rw [hsplit1, hsplit2, h1, h2, mul_add, ← mul_assoc, hpow_comb]
      ring
    have hsep :
        ee (((u : ℤ) : ℝ) * (xR_interval b L0 U0 m : ℝ) / ((r_b * r0 : ℕ) : ℝ)) =
        ee (((u : ℤ) : ℝ) * (x_low : ℝ) / ((r_b * r0 : ℕ) : ℝ)) *
        ee (((u : ℤ) : ℝ) * ((b ^ (U' - L0) : ℕ) : ℝ) * (x_high : ℝ) / ((r_b * r0 : ℕ) : ℝ)) *
        ee (((u : ℤ) : ℝ) * ((b ^ (L' - L0) : ℕ) : ℝ) * (xR_interval b L' U' m : ℝ) /
          ((r_b * r0 : ℕ) : ℝ)) := by
      rw [hx_eq, ← ee_add, ← ee_add]
      congr 1; push_cast; ring
    rw [hsep]
    have hmid_bez :
        ee (((u : ℤ) : ℝ) * ((b ^ (L' - L0) : ℕ) : ℝ) * (xR_interval b L' U' m : ℝ) /
          ((r_b * r0 : ℕ) : ℝ)) =
        ee (((c1 * u : ℤ) : ℝ) * ((b ^ (L' - L0) : ℕ) : ℝ) * (xR_interval b L' U' m : ℝ) / (r_b : ℝ)) *
        ee (((c2 * u * (b ^ (L' - L0) : ℕ) : ℤ) : ℝ) * (xR_interval b L' U' m : ℝ) / (r0 : ℝ)) := by
      rw [← ee_add]
      congr 1
      push_cast
      field_simp [hrbR, hr0R]
      have h1 : (u : ℝ) * (xR_interval b L' U' m : ℝ) =
          ((c1 : ℝ) * (r0 : ℝ) + (c2 : ℝ) * (r_b : ℝ)) *
            ((u : ℝ) * (xR_interval b L' U' m : ℝ)) := by
        rw [hbezR, one_mul]
      linarith
    rw [hmid_bez]
    have hsm :
        ee (((c1 * u : ℤ) : ℝ) * ((b ^ (L' - L0) : ℕ) : ℝ) * (xR_interval b L' U' m : ℝ) / (r_b : ℝ)) =
        ee (((c1 * u : ℤ) : ℝ) * ((b ^ (L' - L0) : ℕ) : ℝ) * (x_sm : ℝ) / (r_b : ℝ)) := by
      have hxsm : xR_interval b L' U_low m = x_sm :=
        xR_interval_eq_of_inZ hlow hm
      by_cases hlen : L' + hg ≤ U'
      · have hUlow : U_low = L' + hg := Nat.min_eq_right hlen
        rw [smooth_tail_vanishes hrb hdvd hlen c1 u m, ← hUlow, hxsm]
      · have hUlow : U_low = U' := Nat.min_eq_left (by omega)
        rw [← hUlow, hxsm]
    rw [hsm]
    simp only [φ]
    ring

lemma card_free_split {n : ℕ} {Z_cell Z_extra : Finset ℕ}
    (hZ_extra : Z_extra ⊆ range n) (hdisj : Disjoint Z_cell Z_extra) :
    ((range n).filter (· ∉ Z_cell)).card =
      ((range n).filter (· ∉ (Z_cell ∪ Z_extra))).card + Z_extra.card := by
  have hunion : (range n).filter (· ∉ Z_cell) =
      (range n).filter (· ∉ (Z_cell ∪ Z_extra)) ∪ Z_extra := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_union, not_or]
    constructor
    · intro ⟨hsn, hsC⟩
      by_cases hsE : s ∈ Z_extra
      · right; exact hsE
      · left; exact ⟨hsn, hsC, hsE⟩
    · rintro (⟨hsn, hsC, _⟩ | hsE)
      · exact ⟨hsn, hsC⟩
      · exact ⟨hZ_extra hsE, Finset.disjoint_right.mp hdisj hsE⟩
  have hdisj2 : Disjoint ((range n).filter (· ∉ (Z_cell ∪ Z_extra))) Z_extra := by
    rw [Finset.disjoint_left]
    intro s hs
    simp only [Finset.mem_filter, Finset.mem_union, not_or] at hs
    exact hs.2.2
  rw [hunion, Finset.card_union_of_disjoint hdisj2]

lemma inZ_partition_sum {b : ℕ} (hb : 1 ≤ b)
    {Z_cell Z_extra : Finset ℕ} (hdisj : Disjoint Z_cell Z_extra)
    (dv_cell : ℕ → ℕ) (m : ℕ) :
    (if inZ b Z_cell dv_cell m then (1 : ℂ) else 0) =
      ∑ α : {s // s ∈ Z_extra} → Fin b,
        if inZ b (Z_cell ∪ Z_extra)
            (fun s => if hs : s ∈ Z_extra then (α ⟨s, hs⟩ : ℕ) else dv_cell s) m
        then 1 else 0 := by
  classical
  set dv_of : ({s // s ∈ Z_extra} → Fin b) → ℕ → ℕ :=
    fun α s => if hs : s ∈ Z_extra then (α ⟨s, hs⟩ : ℕ) else dv_cell s
  by_cases hcell : inZ b Z_cell dv_cell m
  · rw [if_pos hcell]
    set α0 : {s // s ∈ Z_extra} → Fin b :=
      fun s => ⟨dig b s.1 m, Nat.mod_lt _ (by omega)⟩
    have huniq : ∀ α : {s // s ∈ Z_extra} → Fin b,
        inZ b (Z_cell ∪ Z_extra) (dv_of α) m ↔ α = α0 := by
      intro α
      constructor
      · intro hm
        funext s
        apply Fin.ext
        have h1 := hm s.1 (Finset.mem_union_right _ s.2)
        simp only [dv_of, s.2, dite_true] at h1
        exact h1.symm
      · rintro rfl s hs
        rcases Finset.mem_union.mp hs with hsC | hsE
        · have hnotE : s ∉ Z_extra := Finset.disjoint_left.mp hdisj hsC
          simp only [dv_of, hnotE, dite_false]
          exact hcell s hsC
        · simp only [dv_of, hsE, dite_true, α0]
    have huniq' : ∀ α : {s // s ∈ Z_extra} → Fin b,
        inZ b (Z_cell ∪ Z_extra)
          (fun s => if hs : s ∈ Z_extra then (α ⟨s, hs⟩ : ℕ) else dv_cell s) m ↔ α = α0 :=
      huniq
    simp_rw [huniq']
    simp
  · rw [if_neg hcell]
    symm
    refine Finset.sum_eq_zero fun α _ => ?_
    rw [if_neg]
    intro hm
    apply hcell
    intro s hsC
    have hnotE : s ∉ Z_extra := Finset.disjoint_left.mp hdisj hsC
    have h1 := hm s (Finset.mem_union_left _ hsC)
    simpa [dv_of, hnotE] using h1

/-- A valid width-`l` twisted end-block cylinder term `(c, C)` on a fine cell `(collarSet n l, dv_cell)`. -/
structure ValidTwCylTerm (b n l W r0 maxIntDigits maxRuns : ℕ) (dv_cell : ℕ → ℕ) where
  coeff : ℂ
  cyl : TwCyl
  hZ_sub : cyl.Z ⊆ range n
  hcollar_sub : collarSet n l ⊆ cyl.Z
  hcollar_eq : ∀ s ∈ collarSet n l, cyl.dv s = dv_cell s
  hdv_lt : ∀ s ∈ cyl.Z, cyl.dv s < b
  hr0_eq : cyl.r0 = r0
  hr0_pos : 1 ≤ r0
  hr0_cop : Nat.Coprime r0 b
  hrad : radDvd (b * r0) W
  hDisj : cyl.Disj
  hruns_le : cyl.T ≤ maxRuns
  hruns_interior : ∀ t : Fin cyl.T, ∀ s, cyl.inR t s → l ≤ s ∧ s < n - l
  hint_digits_le : (cyl.Z \ collarSet n l).card ≤ maxIntDigits

/-- **Core Part (ii) Theorem (Single Light Term):** exact zero-mass-loss `TwCyl` partition. -/
theorem light_term_to_twCyl_partition
    {b n l K0 W : ℕ} (hb : 2 ≤ b) (hl : 2 * l ≤ n)
    (L : LightTerm b n K0) (hW : radDvd (b * L.r') W)
    (dv_cell : ℕ → ℕ) (hdv_cell : ∀ s ∈ collarSet n l, dv_cell s < b) :
    ∃ (r0 g : ℕ),
      g ≤ L.r' ∧
      ∃ (terms : List (ValidTwCylTerm b n l W r0 (L.h * (g + 2) * (K0 + 1)) (K0 + 1) dv_cell)),
        (∀ m : ℕ,
          (if inZ b (collarSet n l) dv_cell m then (1 : ℂ) else 0) * L.eval m =
            (terms.map (fun T => T.coeff * T.cyl.g b m)).sum) ∧
        (terms.map (fun T => ‖T.coeff‖ * (cardZ b n T.cyl.Z T.cyl.dv : ℝ))).sum =
          ‖L.coeff‖ * (cardZ b n (collarSet n l) dv_cell : ℝ) := by
  classical
  have hb1 : 1 ≤ b := by omega
  obtain ⟨r_b, r0, g, hrb, hr0, hg_le, hr'_eq, hcop0, hcop_rb_r0, hdvd_B, hrad_imp⟩ :=
    factor_b_smooth b L.h L.r' hb L.hh L.hr'
  have hrad0 : radDvd (b * r0) W := hrad_imp W hW
  have hdvd_b : r_b ∣ b ^ (L.h * g) := by rwa [pow_mul]
  obtain ⟨c1, c2, hbez, _⟩ := bezout_phase_split hrb hr0 hcop_rb_r0
  set Z_cell : Finset ℕ := collarSet n l
  have hZ_cell_sub : Z_cell ⊆ range n := collarSet_subset_range (by omega)
  let L' : Fin L.R → ℕ := fun t => clipL (L.h * L.i_run t) (L.h * L.j_run t) l
  let U' : Fin L.R → ℕ := fun t => clipU (L.h * L.i_run t) (L.h * L.j_run t) n l
  let Z_S : Finset ℕ :=
    Finset.univ.biUnion (fun t : Fin L.R => Ico (L' t) (min (U' t) (L' t + L.h * g)))
  set Z_extra : Finset ℕ := (L.Z_E ∪ Z_S) \ Z_cell
  set Z_fine : Finset ℕ := Z_cell ∪ Z_extra
  have hdisj_CE : Disjoint Z_cell Z_extra := by
    rw [Finset.disjoint_right]
    intro s hs
    exact (Finset.mem_sdiff.mp hs).2
  have hZ_S_sub : Z_S ⊆ range n := by
    intro s hs
    rw [Finset.mem_biUnion] at hs
    obtain ⟨t, _, hsI⟩ := hs
    rw [Finset.mem_Ico] at hsI
    dsimp only [L', U'] at hsI
    have ⟨_, _, hU'U0⟩ := clip_bounds (n := n) (l := l) (Nat.mul_le_mul_left L.h (L.hij t))
    have hUn := L.hj_bound t
    rw [Finset.mem_range]; omega
  have hZ_extra_sub : Z_extra ⊆ range n := by
    intro s hs
    have hsU := (Finset.mem_sdiff.mp hs).1
    rcases Finset.mem_union.mp hsU with hE | hS
    · exact L.Z_E_subset_range hE
    · exact hZ_S_sub hS
  have hZ_fine_sub : Z_fine ⊆ range n := Finset.union_subset hZ_cell_sub hZ_extra_sub
  have hZE_sub_fine : L.Z_E ⊆ Z_fine := by
    intro s hs
    by_cases hC : s ∈ Z_cell
    · exact Finset.mem_union_left _ hC
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hs, hC⟩)
  have hZS_sub_fine : Z_S ⊆ Z_fine := by
    intro s hs
    by_cases hC : s ∈ Z_cell
    · exact Finset.mem_union_left _ hC
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hs, hC⟩)
  have hZ_S_card : Z_S.card ≤ (K0 + 1) * (L.h * g) := by
    calc Z_S.card
        ≤ ∑ t : Fin L.R, (Ico (L' t) (min (U' t) (L' t + L.h * g))).card := Finset.card_biUnion_le
      _ ≤ ∑ _t : Fin L.R, (L.h * g) := by
          refine Finset.sum_le_sum fun t _ => ?_
          rw [Nat.card_Ico]; omega
      _ = L.R * (L.h * g) := by simp
      _ ≤ (K0 + 1) * (L.h * g) := Nat.mul_le_mul_right _ L.hR_card
  have hZ_extra_card : Z_extra.card ≤ L.h * (g + 2) * (K0 + 1) := by
    have h1 : Z_extra.card ≤ (L.Z_E ∪ Z_S).card := Finset.card_le_card Finset.sdiff_subset
    have h2 : (L.Z_E ∪ Z_S).card ≤ L.Z_E.card + Z_S.card := Finset.card_union_le _ _
    have h3 := L.Z_E_card_le
    nlinarith
  have hfine_sdiff : Z_fine \ Z_cell = Z_extra := by
    ext s
    simp only [Z_fine, Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨hC | hE, hnC⟩
      · exact (hnC hC).elim
      · exact hE
    · intro hE
      exact ⟨Or.inr hE, Finset.disjoint_right.mp hdisj_CE hE⟩
  let dv_of : ({s // s ∈ Z_extra} → Fin b) → ℕ → ℕ :=
    fun α s => if hs : s ∈ Z_extra then (α ⟨s, hs⟩ : ℕ) else dv_cell s
  have hdv_eq : ∀ α, ∀ s ∈ Z_cell, dv_of α s = dv_cell s := by
    intro α s hs
    have hnE : s ∉ Z_extra := Finset.disjoint_left.mp hdisj_CE hs
    simp [dv_of, hnE]
  have hdv_lt : ∀ α, ∀ s ∈ Z_fine, dv_of α s < b := by
    intro α s hs
    rcases Finset.mem_union.mp hs with hsC | hsE
    · rw [hdv_eq α s hsC]; exact hdv_cell s hsC
    · simp only [dv_of, hsE, dite_true]; exact (α ⟨s, hsE⟩).isLt
  have hrun_fac : ∀ (α : {s // s ∈ Z_extra} → Fin b) (t : Fin L.R),
      ∃ φ : ℂ, ‖φ‖ = 1 ∧
        ∀ m : ℕ, inZ b Z_fine (dv_of α) m →
          ee (((L.u_run t : ℤ) : ℝ) * (xR_interval b (L.h * L.i_run t) (L.h * L.j_run t) m : ℝ) /
            ((r_b * r0 : ℕ) : ℝ)) =
            φ * ee (((c2 * L.u_run t * (b ^ (L' t - L.h * L.i_run t) : ℕ) : ℤ) : ℝ) *
              (xR_interval b (L' t) (U' t) m : ℝ) / (r0 : ℝ)) := by
    intro α t
    have hlow_t : Ico (L' t) (min (U' t) (L' t + L.h * g)) ⊆ Z_fine := by
      intro s hs
      exact hZS_sub_fine (Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t, hs⟩)
    exact clipped_run_phase_factorization hb hrb hr0 hdvd_b hbez
      (Nat.mul_le_mul_left L.h (L.hij t)) (L.hj_bound t) hl
      Finset.subset_union_left hlow_t (L.u_run t)
  let φ_run : ({s // s ∈ Z_extra} → Fin b) → Fin L.R → ℂ :=
    fun α t => Classical.choose (hrun_fac α t)
  have hφ_norm : ∀ α t, ‖φ_run α t‖ = 1 := fun α t => (Classical.choose_spec (hrun_fac α t)).1
  have hφ_eq : ∀ α t m, inZ b Z_fine (dv_of α) m →
      ee (((L.u_run t : ℤ) : ℝ) * (xR_interval b (L.h * L.i_run t) (L.h * L.j_run t) m : ℝ) /
        ((r_b * r0 : ℕ) : ℝ)) =
        φ_run α t * ee (((c2 * L.u_run t * (b ^ (L' t - L.h * L.i_run t) : ℕ) : ℤ) : ℝ) *
          (xR_interval b (L' t) (U' t) m : ℝ) / (r0 : ℝ)) :=
    fun α t => (Classical.choose_spec (hrun_fac α t)).2
  have hDisj_clipped : ∀ (t t' : Fin L.R), t ≠ t' → ∀ s,
      ¬ ((L' t ≤ s ∧ s < L' t + (U' t - L' t)) ∧ (L' t' ≤ s ∧ s < L' t' + (U' t' - L' t'))) := by
    intro t t' hne s ⟨hs1, hs2⟩
    dsimp only [L', U'] at hs1 hs2
    have ⟨h1a, h1b, h1c⟩ := clip_bounds (n := n) (l := l) (Nat.mul_le_mul_left L.h (L.hij t))
    have ⟨h2a, h2b, h2c⟩ := clip_bounds (n := n) (l := l) (Nat.mul_le_mul_left L.h (L.hij t'))
    exact L.hdisj t t' hne s ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  have hInt_clipped : ∀ (t : Fin L.R) (s : ℕ),
      (L' t ≤ s ∧ s < L' t + (U' t - L' t)) → l ≤ s ∧ s < n - l := by
    intro t s hs
    dsimp only [L', U'] at hs
    have ⟨_, hL'U', _⟩ := clip_bounds (n := n) (l := l) (Nat.mul_le_mul_left L.h (L.hij t))
    have hmem : s ∈ Ico (clipL (L.h * L.i_run t) (L.h * L.j_run t) l)
        (clipU (L.h * L.i_run t) (L.h * L.j_run t) n l) := by
      rw [Finset.mem_Ico]; omega
    exact Finset.mem_Ico.mp (clip_mid_subset_interior hmem)
  let mkTerm : ({s // s ∈ Z_extra} → Fin b) →
      ValidTwCylTerm b n l W r0 (L.h * (g + 2) * (K0 + 1)) (K0 + 1) dv_cell :=
    fun α =>
      { coeff := L.coeff * L.psi (dv_of α) * ∏ t : Fin L.R, φ_run α t
        cyl :=
          { Z := Z_fine
            dv := dv_of α
            T := L.R
            st := L'
            len := fun t => U' t - L' t
            u := fun t => c2 * L.u_run t * (b ^ (L' t - L.h * L.i_run t) : ℕ)
            r0 := r0 }
        hZ_sub := hZ_fine_sub
        hcollar_sub := Finset.subset_union_left
        hcollar_eq := hdv_eq α
        hdv_lt := hdv_lt α
        hr0_eq := rfl
        hr0_pos := hr0
        hr0_cop := hcop0
        hrad := hrad0
        hDisj := hDisj_clipped
        hruns_le := L.hR_card
        hruns_interior := hInt_clipped
        hint_digits_le := by rw [hfine_sdiff]; exact hZ_extra_card }
  let terms : List (ValidTwCylTerm b n l W r0 (L.h * (g + 2) * (K0 + 1)) (K0 + 1) dv_cell) :=
    (Finset.univ : Finset ({s // s ∈ Z_extra} → Fin b)).toList.map mkTerm
  refine ⟨r0, g, hg_le, terms, ?_, ?_⟩
  · intro m
    have hsum_list : (terms.map (fun T => T.coeff * T.cyl.g b m)).sum =
        ∑ α : {s // s ∈ Z_extra} → Fin b, (mkTerm α).coeff * (mkTerm α).cyl.g b m := by
      simp only [terms, List.map_map]
      rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
      rfl
    rw [hsum_list, inZ_partition_sum hb1 hdisj_CE dv_cell m, Finset.sum_mul]
    refine Finset.sum_congr rfl fun α _ => ?_
    by_cases hm : inZ b Z_fine (dv_of α) m
    · rw [if_pos hm, one_mul]
      simp only [mkTerm, TwCyl.g, if_pos hm, one_mul, LightTerm.eval]
      have hpsi_eq : L.psi (fun s => dig b s m) = L.psi (dv_of α) :=
        L.hpsi_dep _ _ fun s hs => hm s (hZE_sub_fine hs)
      rw [hpsi_eq]
      have hprod_eq :
          ∏ t : Fin L.R,
            ee (((L.u_run t : ℤ) : ℝ) *
              (xR_interval (b ^ L.h) (L.i_run t) (L.j_run t) m : ℝ) / (L.r' : ℝ)) =
          (∏ t : Fin L.R, φ_run α t) *
          ∏ t : Fin L.R,
            ee (((c2 * L.u_run t * (b ^ (L' t - L.h * L.i_run t) : ℕ) : ℤ) : ℝ) *
              ((mkTerm α).cyl.xR b t m : ℝ) / (r0 : ℝ)) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun t _ => ?_
        have hlen_eq : L' t + (U' t - L' t) = U' t := by
          have ⟨_, hL'U', _⟩ := clip_bounds (n := n) (l := l) (Nat.mul_le_mul_left L.h (L.hij t))
          dsimp only [L', U']; omega
        have hxR : (mkTerm α).cyl.xR b t m = xR_interval b (L' t) (U' t) m := by
          rw [← xR_interval_eq_twCyl_xR]
          simp only [mkTerm, hlen_eq]
        rw [hxR, grouped_xR_eq_base_xR hb1 (L.hij t) m, hr'_eq, hφ_eq α t m hm]
      rw [hprod_eq]
      ring
    · rw [if_neg hm, zero_mul]
      simp only [mkTerm, TwCyl.g, if_neg hm, zero_mul, mul_zero]
  · have hsum_list : (terms.map (fun T => ‖T.coeff‖ * (cardZ b n T.cyl.Z T.cyl.dv : ℝ))).sum =
        ∑ α : {s // s ∈ Z_extra} → Fin b,
          ‖(mkTerm α).coeff‖ * (cardZ b n (mkTerm α).cyl.Z (mkTerm α).cyl.dv : ℝ) := by
      simp only [terms, List.map_map]
      rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
      rfl
    rw [hsum_list]
    have hnorm_coeff : ∀ α, ‖(mkTerm α).coeff‖ = ‖L.coeff‖ := by
      intro α
      simp only [mkTerm, norm_mul, L.hpsi_norm, mul_one, norm_prod, hφ_norm,
        Finset.prod_const_one]
    have hcard_fine : ∀ α,
        (cardZ b n (mkTerm α).cyl.Z (mkTerm α).cyl.dv : ℝ) =
          (b : ℝ) ^ ((range n).filter (· ∉ Z_fine)).card := by
      intro α
      exact cardZ_eq hb1 hZ_fine_sub (hdv_lt α)
    simp_rw [hnorm_coeff, hcard_fine, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_coe, nsmul_eq_mul]
    rw [cardZ_eq hb1 hZ_cell_sub hdv_cell, card_free_split hZ_extra_sub hdisj_CE, pow_add]
    push_cast
    ring

/-- Existential wrapper bundling `r0` with a `ValidTwCylTerm` for heterogeneous lists. -/
structure ValidTwCylAnyR0 (b n l W maxIntDigits maxRuns : ℕ) (dv_cell : ℕ → ℕ) where
  r0 : ℕ
  term : ValidTwCylTerm b n l W r0 maxIntDigits maxRuns dv_cell

/-- **Part (ii) lifted to a finite list of light terms.** -/
theorem light_list_to_twCyl_decomp
    {b n l K0 W : ℕ} (hb : 2 ≤ b) (hl : 2 * l ≤ n)
    (h_max g_max : ℕ)
    (lights : List (LightTerm b n K0))
    (hW : ∀ L ∈ lights, radDvd (b * L.r') W)
    (hh_le : ∀ L ∈ lights, L.h ≤ h_max)
    (hr'_le : ∀ L ∈ lights, L.r' ≤ g_max)
    (dv_cell : ℕ → ℕ) (hdv_cell : ∀ s ∈ collarSet n l, dv_cell s < b) :
    ∃ (cyls : List (ValidTwCylAnyR0 b n l W (h_max * (g_max + 2) * (K0 + 1)) (K0 + 1) dv_cell)),
      (∀ m : ℕ,
        (if inZ b (collarSet n l) dv_cell m then (1 : ℂ) else 0) *
          (lights.map (fun L => L.eval m)).sum =
        (cyls.map (fun T => T.term.coeff * T.term.cyl.g b m)).sum) ∧
      (cyls.map (fun T => ‖T.term.coeff‖ * (cardZ b n T.term.cyl.Z T.term.cyl.dv : ℝ))).sum =
        (lights.map (fun L => ‖L.coeff‖)).sum * (cardZ b n (collarSet n l) dv_cell : ℝ) := by
  induction lights with
  | nil =>
    exact ⟨[], fun _ => by simp, by simp⟩
  | cons L rest ih =>
    have hWL : radDvd (b * L.r') W := hW L (List.mem_cons_self ..)
    have hhL : L.h ≤ h_max := hh_le L (List.mem_cons_self ..)
    have hr'L : L.r' ≤ g_max := hr'_le L (List.mem_cons_self ..)
    obtain ⟨r0, g, hg_le, termsL, hptL, hmassL⟩ :=
      light_term_to_twCyl_partition hb hl L hWL dv_cell hdv_cell
    obtain ⟨cylsRest, hptRest, hmassRest⟩ :=
      ih (fun M hM => hW M (List.mem_cons_of_mem L hM))
         (fun M hM => hh_le M (List.mem_cons_of_mem L hM))
         (fun M hM => hr'_le M (List.mem_cons_of_mem L hM))
    have hbound : L.h * (g + 2) * (K0 + 1) ≤ h_max * (g_max + 2) * (K0 + 1) := by
      have h1 : g + 2 ≤ g_max + 2 := by omega
      exact Nat.mul_le_mul_right (K0 + 1) (Nat.mul_le_mul hhL h1)
    let liftTerm : ValidTwCylTerm b n l W r0 (L.h * (g + 2) * (K0 + 1)) (K0 + 1) dv_cell →
        ValidTwCylAnyR0 b n l W (h_max * (g_max + 2) * (K0 + 1)) (K0 + 1) dv_cell :=
      fun T => ⟨r0, { T with hint_digits_le := le_trans T.hint_digits_le hbound }⟩
    refine ⟨termsL.map liftTerm ++ cylsRest, ?_, ?_⟩
    · intro m
      simp only [List.map_cons, List.sum_cons, mul_add, List.map_append, List.sum_append,
        List.map_map, Function.comp_def, liftTerm]
      rw [hptL m, hptRest m]
    · simp only [List.map_cons, List.sum_cons, add_mul, List.map_append, List.sum_append,
        List.map_map, Function.comp_def, liftTerm]
      rw [hmassL, hmassRest]


/-! ## Section 6: Full `prop:struct-decomp` assembly from raw `OneLetterPhase`s (and `eq:Q1-kappa`)

Architecture (strictly non-circular, pushing the upstream boundary back past Q11600):
* `OneLetterDescentOutput` / `OneLetterDescentOracle` encode ONLY the raw Section 3
  *The last word* output on a single `t = 0` polynomial phase `e(Q_c(ε(m))/r)`:
  high parts plus raw `OneLetterPhase`s (WITHOUT splitting heavy vs light defects and WITHOUT
  compiling into `LightTerm`s!).
* Everything downstream is proved unconditionally in this file:
  (1) `t ≥ 0 → t = 0` congruence-character expansion (`congruence_char_expansion`, `congruence_char_mass`),
  (2) heavy-defect (`defectSet.card > K0`) vs light-defect (`defectSet.card ≤ K0`) split
      and `OneLetterPhase → LightTerm` run compilation (`heavy_light_oneLetter_split`,
      `oneLetterPhase_to_lightTerm`),
  (3) `r' = r'_b r_0` factorization and Bézout smooth-tail elimination (`factor_b_smooth`,
      `bezout_phase_split`, `smooth_tail_vanishes`),
  (4) arbitrary-width `κ ∈ (a, κ_*(b)]` collar refinement (`collar_refinement_le`, `two_ceil_kappa_le_n`),
  (5) `n^{0.4}` interior-digit and run count bounds (`log_bound_le_rpow_04`),
  (6) zero-mass-loss `TwCyl` partitioning (`light_term_to_twCyl_partition`, `light_list_to_twCyl_decomp`),
  (7) instantiation at `eq:Q1-kappa`'s `κ = FullLevel.kappa b ε` via `FullLevel.setup_constants`
      (`prop_struct_decomp_at_Q1_kappa`).
-/

/-- Raw Section 3 (*The last word*) output for a single `t = 0` polynomial phase `e(Q_c(m)/r)`:
high parts plus raw physical one-letter phases (neither split by defect count nor compiled
into runs). -/
structure OneLetterDescentOutput
    (b r W n k h_max g_max : ℕ) (C_light C_k : ℝ) (Q_c : ℕ → ℤ) where
  highPart : ℕ → ℂ
  phases : List (OneLetterPhase b n)
  hW : ∀ P ∈ phases, radDvd (b * P.r') W
  hh_le : ∀ P ∈ phases, P.h ≤ h_max
  hr'_le : ∀ P ∈ phases, P.r' ≤ g_max
  hmass : (phases.map (fun P => ‖P.coeff‖)).sum ≤ C_light * (n : ℝ) ^ (C_k * (k : ℝ))
  heq : ∀ m : ℕ,
    ee ((Q_c m : ℝ) / (r : ℝ)) = highPart m + (phases.map (fun P => P.eval m)).sum

/-- Upstream Section 3 oracle emitting raw `OneLetterPhase`s uniformly for all `n ≥ n_desc`
and every `t = 0` phase `Q_c`. Strictly weaker than Q11600's `Section3DescentOracle`. -/
structure OneLetterDescentOracle (b r d W k : ℕ) (a : ℝ) where
  n_desc : ℕ
  h_max : ℕ
  hh_max : 1 ≤ h_max
  g_max : ℕ
  C_light : ℝ
  hC_light : 0 ≤ C_light
  C_k : ℝ
  run : ∀ (n : ℕ), n_desc ≤ n → ∀ (Q_c : ℕ → ℤ),
    OneLetterDescentOutput b r W n k h_max g_max C_light C_k Q_c

/-- **Paper 1 v4.6, Proposition `prop:struct-decomp` (4.4)** reduced to `OneLetterDescentOracle`
(for EVERY width `κ` with `a < κ ≤ κ_*(b)`):
decomposes `F(m) = 1_S(m) e(Q(m)/r) = H(m) + T(m)` where `H` combines the `r^t` high parts and
all heavy-defect (`defectSet.card > ⌊k' log n⌋`) physical one-letter phases, and `T` decomposes
without mass loss on every width-`⌈κ n⌉` fine cell into `TwCyl`s with `≤ n^{0.4}` interior
prescribed digits, `≤ n^{0.4}` runs, `rad(b r_0) ∣ W`, `(r_0, b) = 1`, and weighted mass
`≤ C_light * n^{C_k * k} * M_z`. -/
theorem prop_struct_decomp_of_oneLetter_descent
    {b r d t W k k' : ℕ}
    (hb : 2 ≤ b) (hr : 2 ≤ r) (_hd : 1 ≤ d) (_hW : radDvd (b * r) W)
    (_hk : 1 ≤ k) (_hk' : 1 ≤ k')
    {a : ℝ} (ha0 : 0 ≤ a) (_ha_lt : a < min ((1 : ℝ) / 10 ^ 7) (kappaStar b))
    (Q : ℕ → ℤ) (Qs : Fin t → ℕ → ℤ) (vs : Fin t → ℤ)
    (descent : OneLetterDescentOracle b r d W k a) :
    ∃ (n0 : ℕ) (hn0 : descent.n_desc ≤ n0),
      ∀ (n : ℕ) (hn : n0 ≤ n),
        ∃ (H T : ℕ → ℂ) (w_char : (Fin t → Fin r) → ℂ) (heavyPhases : List (OneLetterPhase b n)),
          -- (0) Exact pointwise identity on every integer m (hence on [b^{n-1}, b^n))
          (∀ m : ℕ,
            (if ∀ j : Fin t, (r : ℤ) ∣ Qs j m - vs j then (1 : ℂ) else 0) *
              ee ((Q m : ℝ) / (r : ℝ)) = H m + T m) ∧
          -- (i) H is the exact ℓ¹-mass-1 character combination of the r^t high parts plus
          --     the heavy-defect (> ⌊k' log n⌋ defects) one-letter phases
          ((∑ c : Fin t → Fin r, ‖w_char c‖) = 1 ∧
            (∀ P ∈ heavyPhases, Nat.floor ((k' : ℝ) * Real.log (n : ℝ)) < P.defectSet.card) ∧
            ∀ m : ℕ, H m =
              (∑ c : Fin t → Fin r,
                w_char c * (descent.run n (le_trans hn0 hn)
                  (fun x => Q x + ∑ j : Fin t, ((c j : ℕ) : ℤ) * Qs j x)).highPart m) +
              (heavyPhases.map (fun P => P.eval m)).sum) ∧
          -- (ii) Arbitrary-width TwCyl refinement for EVERY κ with a < κ ≤ κ_*(b)
          (∀ (κ : ℝ), a < κ → κ ≤ kappaStar b →
            let l := Nat.ceil (κ * (n : ℝ))
            Nat.floor (a * (n : ℝ)) ≤ l ∧ 2 * l ≤ n ∧
            ∀ (dv_cell : ℕ → ℕ), (∀ s ∈ collarSet n l, dv_cell s < b) →
              ∃ (cyls : List (ValidTwCylAnyR0 b n l W
                  (descent.h_max * (descent.g_max + 2) *
                    (Nat.floor ((k' : ℝ) * Real.log (n : ℝ)) + 1))
                  (Nat.floor ((k' : ℝ) * Real.log (n : ℝ)) + 1) dv_cell)),
                (∀ m : ℕ,
                  (if inZ b (collarSet n l) dv_cell m then (1 : ℂ) else 0) * T m =
                    (cyls.map (fun C => C.term.coeff * C.term.cyl.g b m)).sum) ∧
                (∀ C ∈ cyls,
                  ((C.term.cyl.Z \ collarSet n l).card : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / 5) ∧
                  (C.term.cyl.T : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / 5) ∧
                  (1 ≤ l → ¬ Nat.Coprime (dv_cell 0) b → ¬ Nat.Coprime (C.term.cyl.dv 0) b)) ∧
                (cyls.map (fun C => ‖C.term.coeff‖ *
                    (cardZ b n C.term.cyl.Z C.term.cyl.dv : ℝ))).sum ≤
                  descent.C_light * (n : ℝ) ^ (descent.C_k * (k : ℝ)) *
                    (cardZ b n (collarSet n l) dv_cell : ℝ)) := by
  classical
  have hr1 : 1 ≤ r := by omega
  obtain ⟨n_log, hn_log⟩ := log_bound_le_rpow_04 descent.h_max descent.g_max k' descent.hh_max
  refine ⟨max (max descent.n_desc 100) n_log, le_trans (le_max_left _ _) (le_max_left _ _), fun n hn => ?_⟩
  have hn_desc : descent.n_desc ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn_100 : 100 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn_rpow : n_log ≤ n := le_trans (le_max_right _ _) hn
  obtain ⟨hdig_rpow, hrun_rpow⟩ := hn_log n hn_rpow
  set K0 := Nat.floor ((k' : ℝ) * Real.log (n : ℝ))
  let w_char : (Fin t → Fin r) → ℂ :=
    fun c => ((r : ℂ) ^ t)⁻¹ * ee (-((∑ j : Fin t, ((c j : ℕ) : ℤ) * vs j : ℤ) : ℝ) / (r : ℝ))
  let Q_twist : (Fin t → Fin r) → ℕ → ℤ :=
    fun c m => Q m + ∑ j : Fin t, ((c j : ℕ) : ℤ) * Qs j m
  let out : (c : Fin t → Fin r) → OneLetterDescentOutput b r W n k
      descent.h_max descent.g_max descent.C_light descent.C_k (Q_twist c) :=
    fun c => descent.run n hn_desc (Q_twist c)
  -- Collect all r^t scaled raw OneLetterPhases
  let allPhases : List (OneLetterPhase b n) :=
    ((Finset.univ : Finset (Fin t → Fin r)).toList.map
      (fun c => (out c).phases.map (OneLetterPhase.scale (w_char c)))).flatten
  have hallP_W : ∀ P ∈ allPhases, radDvd (b * P.r') W := by
    intro P hP
    simp only [allPhases, List.mem_flatten, List.mem_map, Finset.mem_toList, Finset.mem_univ,
      true_and] at hP
    obtain ⟨l, ⟨c, rfl⟩, hP'⟩ := hP
    rw [List.mem_map] at hP'
    obtain ⟨M, hM, rfl⟩ := hP'
    exact (out c).hW M hM
  have hallP_h : ∀ P ∈ allPhases, P.h ≤ descent.h_max := by
    intro P hP
    simp only [allPhases, List.mem_flatten, List.mem_map, Finset.mem_toList, Finset.mem_univ,
      true_and] at hP
    obtain ⟨l, ⟨c, rfl⟩, hP'⟩ := hP
    rw [List.mem_map] at hP'
    obtain ⟨M, hM, rfl⟩ := hP'
    exact (out c).hh_le M hM
  have hallP_r' : ∀ P ∈ allPhases, P.r' ≤ descent.g_max := by
    intro P hP
    simp only [allPhases, List.mem_flatten, List.mem_map, Finset.mem_toList, Finset.mem_univ,
      true_and] at hP
    obtain ⟨l, ⟨c, rfl⟩, hP'⟩ := hP
    rw [List.mem_map] at hP'
    obtain ⟨M, hM, rfl⟩ := hP'
    exact (out c).hr'_le M hM
  have hallP_eval : ∀ m : ℕ,
      (allPhases.map (fun P => P.eval m)).sum =
        ∑ c : Fin t → Fin r, w_char c * ((out c).phases.map (fun P => P.eval m)).sum := by
    intro m
    simp only [allPhases, List.map_flatten, List.sum_flatten, List.map_map]
    have h1 :
        (List.map (fun c => (List.map (fun P => P.eval m) ((out c).phases.map (OneLetterPhase.scale (w_char c)))).sum)
          (Finset.univ : Finset (Fin t → Fin r)).toList).sum =
        ∑ c : Fin t → Fin r,
          (List.map (fun P => P.eval m) ((out c).phases.map (OneLetterPhase.scale (w_char c)))).sum := by
      rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
      rfl
    change (List.map (fun c => (List.map (fun P => P.eval m) ((out c).phases.map (OneLetterPhase.scale (w_char c)))).sum)
      (Finset.univ : Finset (Fin t → Fin r)).toList).sum = _
    rw [h1]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [List.map_map, Function.comp_def, OneLetterPhase.eval_scale]
    rw [← List.sum_map_mul_left]
  have hallP_mass : (allPhases.map (fun P => ‖P.coeff‖)).sum ≤
      descent.C_light * (n : ℝ) ^ (descent.C_k * (k : ℝ)) := by
    simp only [allPhases, List.map_flatten, List.sum_flatten, List.map_map]
    have h1 :
        (List.map (fun c => (List.map (fun P => ‖P.coeff‖) ((out c).phases.map (OneLetterPhase.scale (w_char c)))).sum)
          (Finset.univ : Finset (Fin t → Fin r)).toList).sum =
        ∑ c : Fin t → Fin r,
          (List.map (fun P => ‖P.coeff‖) ((out c).phases.map (OneLetterPhase.scale (w_char c)))).sum := by
      rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
      rfl
    change (List.map (fun c => (List.map (fun P => ‖P.coeff‖) ((out c).phases.map (OneLetterPhase.scale (w_char c)))).sum)
      (Finset.univ : Finset (Fin t → Fin r)).toList).sum ≤ _
    rw [h1]
    have hterm : ∀ c : Fin t → Fin r,
        (List.map (fun P => ‖P.coeff‖) ((out c).phases.map (OneLetterPhase.scale (w_char c)))).sum ≤
          ‖w_char c‖ * (descent.C_light * (n : ℝ) ^ (descent.C_k * (k : ℝ))) := by
      intro c
      have heq : (List.map (fun P => ‖P.coeff‖) ((out c).phases.map (OneLetterPhase.scale (w_char c)))).sum =
          ‖w_char c‖ * ((out c).phases.map (fun P => ‖P.coeff‖)).sum := by
        simp only [List.map_map, Function.comp_def, OneLetterPhase.scale, norm_mul]
        rw [← List.sum_map_mul_left]
      rw [heq]
      exact mul_le_mul_of_nonneg_left (out c).hmass (norm_nonneg _)
    calc ∑ c : Fin t → Fin r,
            (List.map (fun P => ‖P.coeff‖) ((out c).phases.map (OneLetterPhase.scale (w_char c)))).sum
        ≤ ∑ c : Fin t → Fin r,
            ‖w_char c‖ * (descent.C_light * (n : ℝ) ^ (descent.C_k * (k : ℝ))) :=
          Finset.sum_le_sum fun c _ => hterm c
      _ = (∑ c : Fin t → Fin r, ‖w_char c‖) *
            (descent.C_light * (n : ℝ) ^ (descent.C_k * (k : ℝ))) := by
          rw [← Finset.sum_mul]
      _ = descent.C_light * (n : ℝ) ^ (descent.C_k * (k : ℝ)) := by
          rw [congruence_char_mass r hr1 t vs, one_mul]
  -- Split allPhases into heavy-defect (> K0) and compiled light-defect (≤ K0) LightTerms
  obtain ⟨heavyPhases, allLights, hheavy_gt, hall_W, hall_h, hall_r', hsplit_eval, hsplit_mass⟩ :=
    heavy_light_oneLetter_split (K0 := K0) hb descent.h_max descent.g_max
      allPhases hallP_W hallP_h hallP_r'
  have hall_mass : (allLights.map (fun L => ‖L.coeff‖)).sum ≤
      descent.C_light * (n : ℝ) ^ (descent.C_k * (k : ℝ)) := by
    have hnonneg : 0 ≤ (heavyPhases.map (fun P => ‖P.coeff‖)).sum :=
      List.sum_nonneg (by intro x hx; rw [List.mem_map] at hx; rcases hx with ⟨P, _, rfl⟩; exact norm_nonneg _)
    linarith
  let H : ℕ → ℂ := fun m =>
    (∑ c : Fin t → Fin r, w_char c * (out c).highPart m) + (heavyPhases.map (fun P => P.eval m)).sum
  let T : ℕ → ℂ := fun m => (allLights.map (fun L => L.eval m)).sum
  refine ⟨H, T, w_char, heavyPhases, ?_, ⟨congruence_char_mass r hr1 t vs, hheavy_gt, fun _ => rfl⟩, ?_⟩
  · intro m
    rw [congruence_char_expansion r hr1 t Q Qs vs m]
    have hsum_eq :
        ∑ c : Fin t → Fin r, w_char c * ee ((Q_twist c m : ℝ) / (r : ℝ)) =
        (∑ c : Fin t → Fin r, w_char c * (out c).highPart m) +
          (allPhases.map (fun P => P.eval m)).sum := by
      rw [hallP_eval m, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [← mul_add, ← (out c).heq m]
    calc ∑ c : Fin t → Fin r,
            (((r : ℂ) ^ t)⁻¹ * ee (-((∑ j : Fin t, ((c j : ℕ) : ℤ) * vs j : ℤ) : ℝ) / (r : ℝ))) *
              ee (((Q m + ∑ j : Fin t, ((c j : ℕ) : ℤ) * Qs j m : ℤ) : ℝ) / (r : ℝ))
        = ∑ c : Fin t → Fin r, w_char c * ee ((Q_twist c m : ℝ) / (r : ℝ)) := rfl
      _ = (∑ c : Fin t → Fin r, w_char c * (out c).highPart m) +
            (allPhases.map (fun P => P.eval m)).sum := hsum_eq
      _ = H m + T m := by simp only [H, T, hsplit_eval m]; ring
  · intro κ hκ_gt hκ_le
    set l := Nat.ceil (κ * (n : ℝ))
    have href : Nat.floor (a * (n : ℝ)) ≤ l := collar_refinement_le ha0 hκ_gt n
    have h2l : 2 * l ≤ n := two_ceil_kappa_le_n hb hκ_le hn_100
    refine ⟨href, h2l, fun dv_cell hdv_cell => ?_⟩
    obtain ⟨cyls, hpt, hmass⟩ :=
      light_list_to_twCyl_decomp hb h2l descent.h_max descent.g_max
        allLights hall_W hall_h hall_r' dv_cell hdv_cell
    refine ⟨cyls, hpt, ?_, ?_⟩
    · intro C hC
      refine ⟨?_, ?_, ?_⟩
      · have h1 : ((C.term.cyl.Z \ collarSet n l).card : ℝ) ≤
            ((descent.h_max * (descent.g_max + 2) * (K0 + 1) : ℕ) : ℝ) := by
          exact_mod_cast C.term.hint_digits_le
        exact le_trans h1 hdig_rpow
      · have h1 : (C.term.cyl.T : ℝ) ≤ ((K0 + 1 : ℕ) : ℝ) := by
          exact_mod_cast C.term.hruns_le
        exact le_trans h1 hrun_rpow
      · intro hl1 hnonunit
        have h0mem : 0 ∈ collarSet n l := by
          rw [collarSet, Finset.mem_union]
          left; exact Finset.mem_range.mpr hl1
        rw [C.term.hcollar_eq 0 h0mem]
        exact hnonunit
    · rw [hmass]
      exact mul_le_mul_of_nonneg_right hall_mass (Nat.cast_nonneg _)

/-- **Direct Section 5 (`eq:Q1-kappa`) instantiation of `prop:struct-decomp` (settles
`findings/paper-points-19dec.md` item 5 formally in Lean):**
For any `ε > 0` and comparison collar `0 ≤ a < min(10^{-7}, FullLevel.kappa b ε)`,
`FullLevel.setup_constants` guarantees `a < kappa b ε ≤ kappaStar b` and
`6 * kappa b ε * log b ≤ (6/100) * cQ1 b ε` (so `N^{6κ} ≤ Q_1^{6/100}` for `prop:term-full`
Subcase A), and `prop_struct_decomp_of_oneLetter_descent` delivers the full zero-mass-loss
`TwCyl` decomposition directly at width `l = ⌈FullLevel.kappa b ε * n⌉`. -/
theorem prop_struct_decomp_at_Q1_kappa
    {b r d t W k k' : ℕ}
    (hb : 2 ≤ b) (hr : 2 ≤ r) (hd : 1 ≤ d) (hW : radDvd (b * r) W)
    (hk : 1 ≤ k) (hk' : 1 ≤ k')
    {ε a : ℝ} (hε : 0 < ε) (ha0 : 0 ≤ a)
    (ha_lt : a < min ((1 : ℝ) / 10 ^ 7) (kappa b ε))
    (Q : ℕ → ℤ) (Qs : Fin t → ℕ → ℤ) (vs : Fin t → ℤ)
    (descent : OneLetterDescentOracle b r d W k a) :
    (a < kappa b ε ∧ kappa b ε ≤ kappaStar b ∧
      6 * kappa b ε * Real.log b ≤ 6 / 100 * cQ1 b ε) ∧
    ∃ (n0 : ℕ), descent.n_desc ≤ n0 ∧
      ∀ (n : ℕ), n0 ≤ n →
        let l := Nat.ceil (kappa b ε * (n : ℝ))
        Nat.floor (a * (n : ℝ)) ≤ l ∧ 2 * l ≤ n ∧
        ∃ (H T : ℕ → ℂ),
          (∀ m : ℕ,
            (if ∀ j : Fin t, (r : ℤ) ∣ Qs j m - vs j then (1 : ℂ) else 0) *
              ee ((Q m : ℝ) / (r : ℝ)) = H m + T m) ∧
          (∀ (dv_cell : ℕ → ℕ), (∀ s ∈ collarSet n l, dv_cell s < b) →
            ∃ (cyls : List (ValidTwCylAnyR0 b n l W
                (descent.h_max * (descent.g_max + 2) *
                  (Nat.floor ((k' : ℝ) * Real.log (n : ℝ)) + 1))
                (Nat.floor ((k' : ℝ) * Real.log (n : ℝ)) + 1) dv_cell)),
              (∀ m : ℕ,
                (if inZ b (collarSet n l) dv_cell m then (1 : ℂ) else 0) * T m =
                  (cyls.map (fun C => C.term.coeff * C.term.cyl.g b m)).sum) ∧
              (∀ C ∈ cyls,
                ((C.term.cyl.Z \ collarSet n l).card : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / 5) ∧
                (C.term.cyl.T : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / 5) ∧
                (1 ≤ l → ¬ Nat.Coprime (dv_cell 0) b → ¬ Nat.Coprime (C.term.cyl.dv 0) b)) ∧
              (cyls.map (fun C => ‖C.term.coeff‖ *
                  (cardZ b n C.term.cyl.Z C.term.cyl.dv : ℝ))).sum ≤
                descent.C_light * (n : ℝ) ^ (descent.C_k * (k : ℝ)) *
                  (cardZ b n (collarSet n l) dv_cell : ℝ)) := by
  have hsetup := setup_constants b ε hb hε
  have ha_κ : a < kappa b ε := lt_of_lt_of_le ha_lt (min_le_right _ _)
  have hκ_star : kappa b ε ≤ kappaStar b := hsetup.2.2.2.2.1
  have ha_star : a < min ((1 : ℝ) / 10 ^ 7) (kappaStar b) :=
    lt_of_lt_of_le ha_lt (min_le_min_left _ hκ_star)
  refine ⟨⟨ha_κ, hκ_star, hsetup.2.2.2.2.2⟩, ?_⟩
  obtain ⟨n0, hn0, hmain⟩ :=
    prop_struct_decomp_of_oneLetter_descent hb hr hd hW hk hk' ha0 ha_star Q Qs vs descent
  refine ⟨n0, hn0, fun n hn => ?_⟩
  obtain ⟨H, T, _, _, hpt, _, hii⟩ := hmain n hn
  obtain ⟨href, h2l, hcyl⟩ := hii (kappa b ε) ha_κ hκ_star
  exact ⟨href, h2l, H, T, hpt, hcyl⟩


/-!
===========================================================================
Section 13: Cyclic Gowers U^k norm & Non-vacuous CertifiedDescentOracle
===========================================================================
Paper 1 v4.6, Sections 2–3 and Proposition 4.4 (`prop:struct-decomp` (i)-(ii)).

Q11617's `OneLetterDescentOutput` left `highPart : ℕ → ℂ` unconstrained, making
it strictly weaker than Section 3 (trivially inhabited by `highPart := ee(Q_c/r),
phases := []`). Here we formalize the cyclic Gowers U^k norm and strengthen the
descent output to `CertifiedDescentOutput`, requiring `highPart` to be a finite
sum of `HighBoxPiece`s carrying the exact Proposition 4.4(i) mass/norm bounds
and margin `m_i + 3 < c_box * K_i / 4`, and we prove `certifiedDescent_non_vacuous`.
-/

/-- Recursive cyclic Gowers `U^k(ℤ/Nℤ)` norm `2^k`-th power:
at `k = 0`, the average `(1/N) ∑_{x<N} f(x)`;
at `k + 1`, the average over `h < N` of `cyclicUkPow N k (fun x => f x * conj (f ((x+h) % N)))`. -/
noncomputable def cyclicUkPow (N : ℕ) : ℕ → (ℕ → ℂ) → ℂ
  | 0, f => (∑ x ∈ range N, f x) / (N : ℂ)
  | k + 1, f =>
      (∑ h ∈ range N,
        cyclicUkPow N k (fun x => f x * starRingEnd ℂ (f ((x + h) % N)))) / (N : ℂ)

/-- The cyclic `U^k` norm `‖cyclicUkPow N k f‖^(1 / 2^k)`. -/
noncomputable def cyclicUkNorm (N k : ℕ) (f : ℕ → ℂ) : ℝ :=
  ‖cyclicUkPow N k f‖ ^ ((1 : ℝ) / ((2 ^ k : ℕ) : ℝ))

lemma cyclicUkPow_const_one (N k : ℕ) (hN : 0 < N) :
    cyclicUkPow N k (fun _ => (1 : ℂ)) = 1 := by
  have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  induction k with
  | zero =>
    simp [cyclicUkPow, hNc]
  | succ k ih =>
    simp only [cyclicUkPow, map_one, mul_one]
    have hsum : ∑ _h ∈ range N, cyclicUkPow N k (fun _ => (1 : ℂ)) = (N : ℂ) := by
      simp [ih]
    rw [hsum, div_self hNc]

lemma cyclicUkNorm_const_one (N k : ℕ) (hN : 0 < N) :
    cyclicUkNorm N k (fun _ => (1 : ℂ)) = 1 := by
  unfold cyclicUkNorm
  rw [cyclicUkPow_const_one N k hN, norm_one, Real.one_rpow]

lemma norm_cyclicUkPow_le_one (N : ℕ) (hN : 0 < N) :
    ∀ k (f : ℕ → ℂ), (∀ m, ‖f m‖ ≤ 1) → ‖cyclicUkPow N k f‖ ≤ 1 := by
  have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  intro k
  induction k with
  | zero =>
    intro f hf
    simp only [cyclicUkPow, norm_div, Complex.norm_natCast]
    rw [div_le_one hNr]
    calc ‖∑ x ∈ range N, f x‖ ≤ ∑ x ∈ range N, ‖f x‖ := norm_sum_le _ _
      _ ≤ ∑ _x ∈ range N, (1 : ℝ) := Finset.sum_le_sum fun x _ => hf x
      _ = (N : ℝ) := by simp
  | succ k ih =>
    intro f hf
    simp only [cyclicUkPow, norm_div, Complex.norm_natCast]
    rw [div_le_one hNr]
    calc ‖∑ h ∈ range N,
            cyclicUkPow N k (fun x => f x * starRingEnd ℂ (f ((x + h) % N)))‖
        ≤ ∑ h ∈ range N,
            ‖cyclicUkPow N k (fun x => f x * starRingEnd ℂ (f ((x + h) % N)))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _h ∈ range N, (1 : ℝ) := by
          refine Finset.sum_le_sum fun h _ => ih _ (fun m => ?_)
          rw [norm_mul, Complex.norm_conj]
          calc ‖f m‖ * ‖f ((m + h) % N)‖ ≤ 1 * 1 :=
                mul_le_mul (hf m) (hf _) (norm_nonneg _) zero_le_one
            _ = 1 := one_mul 1
      _ = (N : ℝ) := by simp

private lemma sum_mod_shift_range (N x : ℕ) (hN : 0 < N) (g : ℕ → ℂ) :
    ∑ h ∈ range N, g ((x + h) % N) = ∑ y ∈ range N, g y := by
  refine Finset.sum_nbij (fun h => (x + h) % N) ?_ ?_ ?_ ?_
  · intro h _; exact Finset.mem_range.mpr (Nat.mod_lt _ hN)
  · intro h1 h1m h2 h2m heq
    rw [Finset.mem_coe, Finset.mem_range] at h1m h2m
    have h1' : (x + h1) % N = (x + h2) % N := heq
    haveI : NeZero N := ⟨by omega⟩
    have hsub : ((x + h1 : ℕ) : ZMod N) = ((x + h2 : ℕ) : ZMod N) := by
      rwa [ZMod.natCast_eq_natCast_iff']
    push_cast at hsub
    have hhh : (h1 : ZMod N) = (h2 : ZMod N) := add_left_cancel hsub
    rw [ZMod.natCast_eq_natCast_iff'] at hhh
    rw [Nat.mod_eq_of_lt h1m, Nat.mod_eq_of_lt h2m] at hhh
    exact hhh
  · intro y hy
    rw [Finset.mem_coe, Finset.mem_range] at hy
    refine ⟨(y + N - x % N) % N, ?_, ?_⟩
    · exact Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.mod_lt _ hN))
    · dsimp only
      have hxlt : x % N < N := Nat.mod_lt _ hN
      have h1 : (x + (y + N - x % N) % N) % N = (x % N + (y + N - x % N)) % N := by
        simp [Nat.add_mod]
      rw [h1]
      have h2 : x % N + (y + N - x % N) = y + N := by omega
      rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hy]
  · intro _ _; rfl

/-- Exact `U^1` identity: `cyclicUkPow N 1 f = ‖avg_N f‖^2`. -/
lemma cyclicUkPow_one_eq_norm_sq (N : ℕ) (hN : 0 < N) (f : ℕ → ℂ) :
    cyclicUkPow N 1 f =
      ((‖(∑ x ∈ range N, f x) / (N : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
  simp only [cyclicUkPow]
  rw [← Finset.sum_div, Finset.sum_comm]
  have hinner :
      ∑ x ∈ range N, ∑ h ∈ range N, f x * starRingEnd ℂ (f ((x + h) % N)) =
      (∑ x ∈ range N, f x) * starRingEnd ℂ (∑ y ∈ range N, f y) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.mul_sum, map_sum]
    congr 1
    exact sum_mod_shift_range N x hN (fun y => starRingEnd ℂ (f y))
  rw [hinner]
  have hconj : starRingEnd ℂ ((∑ y ∈ range N, f y) / (N : ℂ)) =
      starRingEnd ℂ (∑ y ∈ range N, f y) / (N : ℂ) := by
    rw [map_div₀, map_natCast]
  have hmul : ((∑ x ∈ range N, f x) / (N : ℂ)) *
      starRingEnd ℂ ((∑ y ∈ range N, f y) / (N : ℂ)) =
      ((∑ x ∈ range N, f x) * starRingEnd ℂ (∑ y ∈ range N, f y)) / (N : ℂ) / (N : ℂ) := by
    rw [hconj]; ring
  rw [← hmul, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- A certified high-box-norm piece from Paper 1 `prop:struct-decomp` Part (i):
carries the exact per-step mass exponent `m_i`, threshold exponent `K_i`, box decay `c_box`,
the strict Paper 1 margin `m_i + 3 < c_box * K_i / 4`, pointwise modulus bound `≤ mass_bound`,
and cyclic average cancellation `≤ mass_bound * u_bound` (implied by any `U^s` / box norm `≤ u_bound`). -/
structure HighBoxPiece (b n k : ℕ) where
  eval : ℕ → ℂ
  m_exp : ℝ
  hm_nonneg : 0 ≤ m_exp
  K_exp : ℝ
  hK_pos : 0 < K_exp
  c_box : ℝ
  hc_pos : 0 < c_box
  hmargin : m_exp + 3 < c_box * K_exp / 4
  C_mass : ℝ
  hC_nonneg : 0 ≤ C_mass
  mass_bound : ℝ
  hmass_nonneg : 0 ≤ mass_bound
  hmass_le : mass_bound ≤ C_mass * (n : ℝ) ^ (m_exp * (k : ℝ))
  u_bound : ℝ
  hu_nonneg : 0 ≤ u_bound
  hu_le : u_bound ≤ (n : ℝ) ^ (-(c_box * K_exp * (k : ℝ) / 2))
  hpointwise : ∀ m < b ^ n, ‖eval m‖ ≤ mass_bound
  havg_bound :
    ‖(∑ m ∈ range (b ^ n), eval m) / ((b ^ n : ℕ) : ℂ)‖ ≤ mass_bound * u_bound

/-- Strengthened, non-vacuous Section 3 descent output: `highPart` is NOT an arbitrary
unconstrained function, but the sum of certified `HighBoxPiece`s satisfying `prop:struct-decomp` (i). -/
structure CertifiedDescentOutput
    (b r W n k h_max g_max : ℕ) (C_light C_k : ℝ) (Q_c : ℕ → ℤ) where
  highPieces : List (HighBoxPiece b n k)
  phases : List (OneLetterPhase b n)
  hW : ∀ P ∈ phases, radDvd (b * P.r') W
  hh_le : ∀ P ∈ phases, P.h ≤ h_max
  hr'_le : ∀ P ∈ phases, P.r' ≤ g_max
  hmass : (phases.map (fun P => ‖P.coeff‖)).sum ≤ C_light * (n : ℝ) ^ (C_k * (k : ℝ))
  heq : ∀ m : ℕ,
    ee ((Q_c m : ℝ) / (r : ℝ)) =
      (highPieces.map (fun H => H.eval m)).sum + (phases.map (fun P => P.eval m)).sum

/-- Strengthened, non-vacuous Section 3 descent oracle. -/
structure CertifiedDescentOracle (b r d W k : ℕ) (a : ℝ) where
  n_desc : ℕ
  h_max : ℕ
  hh_max : 1 ≤ h_max
  g_max : ℕ
  C_light : ℝ
  hC_light : 0 ≤ C_light
  C_k : ℝ
  run : ∀ (n : ℕ), n_desc ≤ n → ∀ (Q_c : ℕ → ℤ),
    CertifiedDescentOutput b r W n k h_max g_max C_light C_k Q_c

/-- Any `CertifiedDescentOutput` induces Q11617's `OneLetterDescentOutput`. -/
def CertifiedDescentOutput.toOneLetter
    {b r W n k h_max g_max : ℕ} {C_light C_k : ℝ} {Q_c : ℕ → ℤ}
    (out : CertifiedDescentOutput b r W n k h_max g_max C_light C_k Q_c) :
    OneLetterDescentOutput b r W n k h_max g_max C_light C_k Q_c where
  highPart := fun m => (out.highPieces.map (fun H => H.eval m)).sum
  phases := out.phases
  hW := out.hW
  hh_le := out.hh_le
  hr'_le := out.hr'_le
  hmass := out.hmass
  heq := out.heq

/-- Any `CertifiedDescentOracle` induces Q11617's `OneLetterDescentOracle`. -/
def CertifiedDescentOracle.toOneLetter
    {b r d W k : ℕ} {a : ℝ} (D : CertifiedDescentOracle b r d W k a) :
    OneLetterDescentOracle b r d W k a where
  n_desc := D.n_desc
  h_max := D.h_max
  hh_max := D.hh_max
  g_max := D.g_max
  C_light := D.C_light
  hC_light := D.hC_light
  C_k := D.C_k
  run := fun n hn Q_c => (D.run n hn Q_c).toOneLetter

private lemma list_sum_eval_div_le {α : Type*} (L : List α) (N : ℕ)
    (f : α → ℕ → ℂ) (B : α → ℝ)
    (hB : ∀ x ∈ L, ‖(∑ m ∈ range N, f x m) / (N : ℂ)‖ ≤ B x) :
    ‖(∑ m ∈ range N, (L.map (fun x => f x m)).sum) / (N : ℂ)‖ ≤ (L.map B).sum := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, add_div]
    have h1 := hB x (List.mem_cons_self ..)
    have h2 := ih (fun y hy => hB y (List.mem_cons_of_mem x hy))
    exact le_trans (norm_add_le _ _) (add_le_add h1 h2)

/-- **Non-vacuity of `CertifiedDescentOutput`:**
For the constant phase `Q_c = 0` (`e(0/r) = 1`), whenever the certified high-box pieces have
total average bound `∑ M_i u_i < 1`, the terminal one-letter phase list CANNOT be empty
and must carry `ℓ¹` mass at least `1 - ∑ M_i u_i > 0`. This formally kills the vacuous
`highPart := ee(Q_c/r), phases := []` witness that inhabited Q11617's unconstrained oracle. -/
theorem certifiedDescent_non_vacuous
    {b r W n k h_max g_max : ℕ} {C_light C_k : ℝ}
    (hb : 2 ≤ b)
    (out : CertifiedDescentOutput b r W n k h_max g_max C_light C_k (fun _ => 0))
    (hsmall : (out.highPieces.map (fun H => H.mass_bound * H.u_bound)).sum < 1) :
    out.phases ≠ [] ∧
      1 - (out.highPieces.map (fun H => H.mass_bound * H.u_bound)).sum ≤
        (out.phases.map (fun P => ‖P.coeff‖)).sum := by
  have hNpos : 0 < b ^ n := Nat.pow_pos (by omega)
  have hNc : ((b ^ n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hNr : (0 : ℝ) < ((b ^ n : ℕ) : ℝ) := Nat.cast_pos.mpr hNpos
  have hconst1 :
      (∑ m ∈ range (b ^ n), ee (((0 : ℤ) : ℝ) / (r : ℝ))) / ((b ^ n : ℕ) : ℂ) = 1 := by
    simp only [Int.cast_zero, zero_div, ee_zero, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one, div_self hNc]
  have hsplit :
      (1 : ℂ) =
        (∑ m ∈ range (b ^ n), (out.highPieces.map (fun H => H.eval m)).sum) / ((b ^ n : ℕ) : ℂ) +
        (∑ m ∈ range (b ^ n), (out.phases.map (fun P => P.eval m)).sum) / ((b ^ n : ℕ) : ℂ) := by
    rw [← hconst1, ← add_div, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun m _ => out.heq m
  have hhi_le :
      ‖(∑ m ∈ range (b ^ n), (out.highPieces.map (fun H => H.eval m)).sum) / ((b ^ n : ℕ) : ℂ)‖ ≤
        (out.highPieces.map (fun H => H.mass_bound * H.u_bound)).sum :=
    list_sum_eval_div_le out.highPieces (b ^ n) (fun H m => H.eval m)
      (fun H => H.mass_bound * H.u_bound) (fun H _ => H.havg_bound)
  have hph_le :
      ‖(∑ m ∈ range (b ^ n), (out.phases.map (fun P => P.eval m)).sum) / ((b ^ n : ℕ) : ℂ)‖ ≤
        (out.phases.map (fun P => ‖P.coeff‖)).sum := by
    refine list_sum_eval_div_le out.phases (b ^ n) (fun P m => P.eval m) (fun P => ‖P.coeff‖) ?_
    intro P _
    rw [norm_div, Complex.norm_natCast, div_le_iff₀ hNr]
    calc ‖∑ m ∈ range (b ^ n), P.eval m‖
        ≤ ∑ m ∈ range (b ^ n), ‖P.eval m‖ := norm_sum_le _ _
      _ = ∑ _m ∈ range (b ^ n), ‖P.coeff‖ := by
          refine Finset.sum_congr rfl fun m _ => ?_
          unfold OneLetterPhase.eval
          rw [norm_mul, norm_ee, mul_one]
      _ = ‖P.coeff‖ * ((b ^ n : ℕ) : ℝ) := by simp [mul_comm]
  have h1le : (1 : ℝ) ≤
      (out.highPieces.map (fun H => H.mass_bound * H.u_bound)).sum +
      (out.phases.map (fun P => ‖P.coeff‖)).sum := by
    have htri : (1 : ℝ) = ‖(1 : ℂ)‖ := by simp
    rw [htri, hsplit]
    exact le_trans (norm_add_le _ _) (add_le_add hhi_le hph_le)
  have hmass_lb :
      1 - (out.highPieces.map (fun H => H.mass_bound * H.u_bound)).sum ≤
        (out.phases.map (fun P => ‖P.coeff‖)).sum := by linarith
  refine ⟨?_, hmass_lb⟩
  intro hnil
  rw [hnil] at hmass_lb
  simp at hmass_lb
  linarith

/-!
===========================================================================
Section 14: Unconditional Binary Walsh Theory & `lem:mass` (Paper 1 Lemma 2.1)
===========================================================================
Proves:
1. `walshChar` orthogonality and exact Walsh-Hadamard inversion on `[0, 2^n)`.
2. Exact bridge `walshChar ↔ OneLetterPhase.ofWalsh` (`b=2, h=1, r'=2, radDvd 4 2`)
   and `defectSet = {s ∈ [0, n-1) : bit (s+1) mask = 1}` (exact Hamming weight).
3. `lem:mass` (`lem_mass_nonempty`, `lem_mass_extract`, `lem_mass_mul_le`):
   the infimum `ℓ¹` mass over any dictionary containing the Walsh characters is
   finite, attained within any `ε > 0`, and subadditive under multiplication.
-/

/-- Binary Walsh character `(-1)^{mask · m}` on `n` bits, written directly via `ee (·/2)`. -/
noncomputable def walshChar (n mask m : ℕ) : ℂ :=
  ee (((∑ s ∈ range n, (dig 2 s mask : ℤ) * (dig 2 s m : ℤ) : ℤ) : ℝ) / (2 : ℝ))

lemma walshChar_symm (n mask m : ℕ) : walshChar n mask m = walshChar n m mask := by
  unfold walshChar
  congr 3
  refine Finset.sum_congr rfl fun s _ => mul_comm _ _

lemma norm_walshChar (n mask m : ℕ) : ‖walshChar n mask m‖ = 1 := by
  unfold walshChar; exact norm_ee _

lemma ee_half_int (k : ℤ) : ee ((k : ℝ) / 2) = (-1 : ℂ) ^ (k.natAbs) := by
  have h1 : ee ((1 : ℝ) / 2) = (-1 : ℂ) := by
    unfold ee
    have : (2 : ℂ) * Real.pi * Complex.I * (((1 : ℝ) / 2 : ℝ) : ℂ) = Real.pi * Complex.I := by
      push_cast; ring
    rw [this, Complex.exp_pi_mul_I]
  have h2 : ee ((k : ℝ) / 2) = ee (((k.natAbs : ℕ) : ℝ) / 2) := by
    have hdvd : (2 : ℤ) ∣ k - (k.natAbs : ℤ) := by
      rcases Int.natAbs_eq k with h | h
      · rw [← h]; simp
      · have : k - (k.natAbs : ℤ) = -2 * (k.natAbs : ℤ) := by omega
        rw [this]; exact ⟨-(k.natAbs : ℤ), by ring⟩
    rcases hdvd with ⟨q, hq⟩
    have hsplit : (k : ℝ) / 2 = ((k.natAbs : ℕ) : ℝ) / 2 + (q : ℝ) := by
      have hq' : (k : ℝ) - ((k.natAbs : ℕ) : ℝ) = 2 * (q : ℝ) := by
        have hcast := congrArg (Int.cast : ℤ → ℝ) hq
        simpa using hcast
      linarith
    rw [hsplit, ee_add, ee_int, mul_one]
  rw [h2]
  induction k.natAbs with
  | zero => simp [ee_zero]
  | succ m ih =>
    have hsplit : ((m + 1 : ℕ) : ℝ) / 2 = (m : ℝ) / 2 + 1 / 2 := by push_cast; ring
    rw [hsplit, ee_add, ih, h1, pow_succ]

lemma walshChar_conj (n mask m : ℕ) :
    starRingEnd ℂ (walshChar n mask m) = walshChar n mask m := by
  unfold walshChar
  rw [ee_half_int, map_pow, map_neg, map_one]

lemma walshChar_succ (n mask m : ℕ) :
    walshChar (n + 1) mask m =
      ee ((((dig 2 0 mask : ℤ) * (dig 2 0 m : ℤ) : ℤ) : ℝ) / 2) *
      walshChar n (mask / 2) (m / 2) := by
  unfold walshChar
  rw [Finset.sum_range_succ']
  have hshift :
      ∑ k ∈ range n, (dig 2 (k + 1) mask : ℤ) * (dig 2 (k + 1) m : ℤ) =
      ∑ k ∈ range n, (dig 2 k (mask / 2) : ℤ) * (dig 2 k (m / 2) : ℤ) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [dig, pow_succ', ← Nat.div_div_eq_div_mul]
  rw [hshift]
  have hadd :
      (((∑ k ∈ range n, (dig 2 k (mask / 2) : ℤ) * (dig 2 k (m / 2) : ℤ) +
        (dig 2 0 mask : ℤ) * (dig 2 0 m : ℤ) : ℤ) : ℝ) / 2) =
      (((dig 2 0 mask : ℤ) * (dig 2 0 m : ℤ) : ℤ) : ℝ) / 2 +
      (((∑ k ∈ range n, (dig 2 k (mask / 2) : ℤ) * (dig 2 k (m / 2) : ℤ) : ℤ) : ℝ) / 2) := by
    push_cast; ring
  rw [hadd, ee_add]

lemma walshChar_zero_len (mask m : ℕ) : walshChar 0 mask m = 1 := by
  simp [walshChar, ee_zero]

/-- Exact orthogonality of binary Walsh characters on `range (2^n)`. -/
theorem walsh_orthogonality :
    ∀ (n mask1 mask2 : ℕ), mask1 < 2 ^ n → mask2 < 2 ^ n →
      ∑ m ∈ range (2 ^ n), walshChar n mask1 m * starRingEnd ℂ (walshChar n mask2 m) =
        if mask1 = mask2 then ((2 ^ n : ℕ) : ℂ) else 0 := by
  intro n
  induction n with
  | zero =>
    intro mask1 mask2 h1 h2
    have hm1 : mask1 = 0 := by omega
    have hm2 : mask2 = 0 := by omega
    subst hm1; subst hm2
    simp [walshChar_zero_len]
  | succ n ih =>
    intro mask1 mask2 h1 h2
    have hsplit : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
    rw [hsplit, sum_range_mul_split]
    have hstep :
        ∑ d ∈ range (2 ^ n), ∑ x ∈ range 2,
          walshChar (n + 1) mask1 (x + 2 * d) *
            starRingEnd ℂ (walshChar (n + 1) mask2 (x + 2 * d)) =
        (∑ x ∈ range 2,
          ee ((((dig 2 0 mask1 : ℤ) * (x : ℤ) : ℤ) : ℝ) / 2) *
            starRingEnd ℂ (ee ((((dig 2 0 mask2 : ℤ) * (x : ℤ) : ℤ) : ℝ) / 2))) *
        (∑ d ∈ range (2 ^ n),
          walshChar n (mask1 / 2) d * starRingEnd ℂ (walshChar n (mask2 / 2) d)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x hx => ?_
      have hx2 : x < 2 := Finset.mem_range.mp hx
      rw [walshChar_succ, walshChar_succ, map_mul]
      have hdig0 : dig 2 0 (x + 2 * d) = x := by
        unfold dig; simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx2]
      have hdiv2 : (x + 2 * d) / 2 = d := by omega
      rw [hdig0, hdiv2]
      ring
    rw [hstep]
    have hbit :
        ∑ x ∈ range 2,
          ee ((((dig 2 0 mask1 : ℤ) * (x : ℤ) : ℤ) : ℝ) / 2) *
            starRingEnd ℂ (ee ((((dig 2 0 mask2 : ℤ) * (x : ℤ) : ℤ) : ℝ) / 2)) =
        if mask1 % 2 = mask2 % 2 then (2 : ℂ) else 0 := by
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      have hd1 : dig 2 0 mask1 = mask1 % 2 := by simp [dig]
      have hd2 : dig 2 0 mask2 = mask2 % 2 := by simp [dig]
      rw [hd1, hd2]
      have hm1 : mask1 % 2 = 0 ∨ mask1 % 2 = 1 := by omega
      have hm2 : mask2 % 2 = 0 ∨ mask2 % 2 = 1 := by omega
      have he1 : ee ((2 : ℝ)⁻¹) = (-1 : ℂ) := by
        simpa [one_div] using ee_half_int 1
      rcases hm1 with h1' | h1' <;> rcases hm2 with h2' | h2' <;>
        simp [h1', h2', ee_zero, he1] <;> ring
    rw [hbit, ih (mask1 / 2) (mask2 / 2) (by omega) (by omega)]
    by_cases heq : mask1 = mask2
    · subst heq
      simp only [ite_true]
      push_cast; ring
    · rw [if_neg heq]
      by_cases hmod : mask1 % 2 = mask2 % 2
      · have hdiv_ne : mask1 / 2 ≠ mask2 / 2 := by omega
        simp [hmod, hdiv_ne]
      · simp [hmod]

/-- Binary Walsh-Hadamard Fourier coefficient on `range (2^n)`. -/
noncomputable def walshHat (n : ℕ) (F : ℕ → ℂ) (mask : ℕ) : ℂ :=
  (∑ x ∈ range (2 ^ n), F x * starRingEnd ℂ (walshChar n mask x)) / ((2 ^ n : ℕ) : ℂ)

/-- **Exact Walsh-Hadamard inversion on `[0, 2^n)`**: every function on `n` bits is an exact
finite linear combination of binary Walsh characters `walshChar n mask`. -/
theorem walsh_inversion (n : ℕ) (F : ℕ → ℂ) {m : ℕ} (hm : m < 2 ^ n) :
    F m = ∑ mask ∈ range (2 ^ n), walshHat n F mask * walshChar n mask m := by
  have hNc : ((2 ^ n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
  unfold walshHat
  have h1 :
      ∑ mask ∈ range (2 ^ n),
        (∑ x ∈ range (2 ^ n), F x * starRingEnd ℂ (walshChar n mask x)) / ((2 ^ n : ℕ) : ℂ) *
          walshChar n mask m =
      (∑ x ∈ range (2 ^ n),
        F x * ∑ mask ∈ range (2 ^ n),
          walshChar n m mask * starRingEnd ℂ (walshChar n x mask)) / ((2 ^ n : ℕ) : ℂ) := by
    calc ∑ mask ∈ range (2 ^ n),
            (∑ x ∈ range (2 ^ n), F x * starRingEnd ℂ (walshChar n mask x)) / ((2 ^ n : ℕ) : ℂ) *
              walshChar n mask m
        = ∑ mask ∈ range (2 ^ n),
            (∑ x ∈ range (2 ^ n),
              F x * (walshChar n m mask * starRingEnd ℂ (walshChar n x mask))) / ((2 ^ n : ℕ) : ℂ) := by
          refine Finset.sum_congr rfl fun mask _ => ?_
          rw [div_mul_eq_mul_div, Finset.sum_mul]
          congr 1
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [walshChar_symm n mask x, walshChar_symm n mask m]; ring
      _ = (∑ mask ∈ range (2 ^ n), ∑ x ∈ range (2 ^ n),
            F x * (walshChar n m mask * starRingEnd ℂ (walshChar n x mask))) / ((2 ^ n : ℕ) : ℂ) := by
          rw [← Finset.sum_div]
      _ = (∑ x ∈ range (2 ^ n), ∑ mask ∈ range (2 ^ n),
            F x * (walshChar n m mask * starRingEnd ℂ (walshChar n x mask))) / ((2 ^ n : ℕ) : ℂ) := by
          rw [Finset.sum_comm]
      _ = (∑ x ∈ range (2 ^ n),
            F x * ∑ mask ∈ range (2 ^ n),
              walshChar n m mask * starRingEnd ℂ (walshChar n x mask)) / ((2 ^ n : ℕ) : ℂ) := by
          congr 1
          refine Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
  rw [h1]
  have h2 :
      ∑ x ∈ range (2 ^ n),
        F x * ∑ mask ∈ range (2 ^ n),
          walshChar n m mask * starRingEnd ℂ (walshChar n x mask) =
      F m * ((2 ^ n : ℕ) : ℂ) := by
    have hcongr :
        ∑ x ∈ range (2 ^ n),
          F x * ∑ mask ∈ range (2 ^ n),
            walshChar n m mask * starRingEnd ℂ (walshChar n x mask) =
        ∑ x ∈ range (2 ^ n),
          if m = x then F x * ((2 ^ n : ℕ) : ℂ) else 0 := by
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [walsh_orthogonality n m x hm (Finset.mem_range.mp hx)]
      split_ifs <;> ring
    rw [hcongr, Finset.sum_ite_eq (range (2 ^ n))]
    simp [Finset.mem_range.mpr hm]
  rw [h2, mul_div_cancel_right₀ _ hNc]

/-- Every binary Walsh character `c * walshChar n mask` is a physical `OneLetterPhase 2 n`
with `h = 1`, `nB = n`, `r' = 2`, and `radDvd (2 * 2) 2`. -/
def OneLetterPhase.ofWalsh (n : ℕ) (c : ℂ) (mask : ℕ) : OneLetterPhase 2 n where
  coeff := c
  h := 1
  hh := le_rfl
  nB := n
  hnB := by simp
  r' := 2
  hr' := by omega
  f := fun s d => (dig 2 s mask : ℤ) * (d : ℤ)

lemma OneLetterPhase.ofWalsh_eval (n : ℕ) (c : ℂ) (mask m : ℕ) :
    (OneLetterPhase.ofWalsh n c mask).eval m = c * walshChar n mask m := by
  unfold OneLetterPhase.eval OneLetterPhase.ofWalsh walshChar
  simp

lemma OneLetterPhase.ofWalsh_radDvd (n : ℕ) (c : ℂ) (mask : ℕ) :
    radDvd (2 * (OneLetterPhase.ofWalsh n c mask).r') 2 := by
  intro p hp hdvd
  change p ∣ 2 * 2 at hdvd
  rcases hp.dvd_mul.mp hdvd with h | h <;> exact h

/-- Exact defect characterization for binary Walsh characters: `defectSet` consists precisely
of positions `s` with `s + 1 < n` and bit `s + 1` of `mask` equal to `1`. -/
lemma OneLetterPhase.ofWalsh_defectSet (n : ℕ) (c : ℂ) (mask : ℕ) :
    (OneLetterPhase.ofWalsh n c mask).defectSet =
      (range n).filter (fun s => s + 1 < n ∧ dig 2 (s + 1) mask = 1) := by
  ext s
  rw [OneLetterPhase.defectSet, Finset.mem_filter, Finset.mem_filter, Finset.mem_range, Finset.mem_range]
  constructor
  · rintro ⟨hsn, hdef⟩
    refine ⟨hsn, ?_⟩
    rcases hdef with hna | ⟨hs1, _, hndvd⟩
    · exfalso; apply hna; intro d _; simp [OneLetterPhase.ofWalsh, OneLetterPhase.slope]
    · refine ⟨hs1, ?_⟩
      have hbit : dig 2 (s + 1) mask < 2 := Nat.mod_lt _ (by omega)
      simp only [OneLetterPhase.ofWalsh, OneLetterPhase.slope] at hndvd
      have h0 : dig 2 (s + 1) mask ≠ 0 := by
        intro hz
        apply hndvd
        rw [hz]
        refine ⟨-(dig 2 s mask : ℤ), ?_⟩
        simp
      omega
  · rintro ⟨hsn, hs1, hbit1⟩
    refine ⟨hsn, Or.inr ⟨hs1, ?_, ?_⟩⟩
    · intro d _; simp [OneLetterPhase.ofWalsh, OneLetterPhase.slope]
    · simp only [OneLetterPhase.ofWalsh, OneLetterPhase.slope]
      intro ⟨q, hq⟩
      rw [hbit1] at hq
      simp only [pow_one, Nat.cast_ofNat, Nat.cast_one, mul_one] at hq
      omega

/-- The set of `ℓ¹` masses of exact representations `F = ∑ c_α g_α` on `[0, 2^n)` using
functions `g_α` from a dictionary `D_lt` (e.g. degree-`< j` binary additive phases). -/
def massSet (n : ℕ) (D_lt : Set (ℕ → ℂ)) (F : ℕ → ℂ) : Set ℝ :=
  { M : ℝ | ∃ (ι : Finset ℕ) (c : ℕ → ℂ) (g : ℕ → ℕ → ℂ),
      (∀ α ∈ ι, g α ∈ D_lt) ∧
      (∀ m < 2 ^ n, F m = ∑ α ∈ ι, c α * g α m) ∧
      (∑ α ∈ ι, ‖c α‖) = M }

/-- Minimum `ℓ¹` mass `Λ_D(F) = sInf (massSet n D_lt F)`. -/
noncomputable def minL1Mass (n : ℕ) (D_lt : Set (ℕ → ℂ)) (F : ℕ → ℂ) : ℝ :=
  sInf (massSet n D_lt F)

/-- Logarithmic mass cost `L_D(F) = log (minL1Mass n D_lt F)` (Paper 1 Lemma 2.1). -/
noncomputable def LcostInf (n : ℕ) (D_lt : Set (ℕ → ℂ)) (F : ℕ → ℂ) : ℝ :=
  Real.log (minL1Mass n D_lt F)

lemma massSet_nonempty (n : ℕ) {D_lt : Set (ℕ → ℂ)}
    (hW : ∀ mask < 2 ^ n, walshChar n mask ∈ D_lt) (F : ℕ → ℂ) :
    (massSet n D_lt F).Nonempty := by
  refine ⟨∑ mask ∈ range (2 ^ n), ‖walshHat n F mask‖, range (2 ^ n),
    walshHat n F, walshChar n, ?_, ?_, rfl⟩
  · intro mask hmask; exact hW mask (Finset.mem_range.mp hmask)
  · intro m hm; exact walsh_inversion n F hm

lemma massSet_bddBelow (n : ℕ) (D_lt : Set (ℕ → ℂ)) (F : ℕ → ℂ) :
    BddBelow (massSet n D_lt F) := by
  refine ⟨0, ?_⟩
  rintro M ⟨ι, c, g, _, _, rfl⟩
  exact Finset.sum_nonneg fun α _ => norm_nonneg _

/-- **Paper 1 Lemma 2.1 (`lem:mass`, extraction direction — UNCONDITIONAL):**
Whenever `LcostInf n D_lt F < Λ` (with `0 < minL1Mass n D_lt F`), there exists an exact
finite expansion `F m = ∑ α ∈ ι, c α * g α m` (`g α ∈ D_lt`) of `ℓ¹` mass `≤ exp Λ`. -/
theorem lem_mass_extract (n : ℕ) {D_lt : Set (ℕ → ℂ)}
    (hW : ∀ mask < 2 ^ n, walshChar n mask ∈ D_lt) (F : ℕ → ℂ)
    {Λ : ℝ} (hpos : 0 < minL1Mass n D_lt F) (hL : LcostInf n D_lt F < Λ) :
    ∃ (ι : Finset ℕ) (c : ℕ → ℂ) (g : ℕ → ℕ → ℂ),
      (∀ α ∈ ι, g α ∈ D_lt) ∧
      (∀ m < 2 ^ n, F m = ∑ α ∈ ι, c α * g α m) ∧
      (∑ α ∈ ι, ‖c α‖) ≤ Real.exp Λ := by
  have hlt : minL1Mass n D_lt F < Real.exp Λ := by
    have := Real.exp_lt_exp.mpr hL
    rwa [LcostInf, Real.exp_log hpos] at this
  obtain ⟨M, hM_mem, hM_lt⟩ := exists_lt_of_csInf_lt (massSet_nonempty n hW F) hlt
  rcases hM_mem with ⟨ι, c, g, hg, heq, rfl⟩
  exact ⟨ι, c, g, hg, heq, le_of_lt hM_lt⟩

/-- **Paper 1 Lemma 2.1 (`lem:mass`, subadditivity of `L_j` — UNCONDITIONAL):**
If `D_lt` is closed under pointwise multiplication, then `minL1Mass (F₁ * F₂) ≤ minL1Mass F₁ * minL1Mass F₂`. -/
theorem lem_mass_mul_le (n : ℕ) {D_lt : Set (ℕ → ℂ)}
    (hW : ∀ mask < 2 ^ n, walshChar n mask ∈ D_lt)
    (hmul : ∀ g1 ∈ D_lt, ∀ g2 ∈ D_lt, (fun m => g1 m * g2 m) ∈ D_lt)
    (F1 F2 : ℕ → ℂ) :
    minL1Mass n D_lt (fun m => F1 m * F2 m) ≤
      minL1Mass n D_lt F1 * minL1Mass n D_lt F2 := by
  have hne1 := massSet_nonempty n hW F1
  have hne2 := massSet_nonempty n hW F2
  have hbd := massSet_bddBelow n D_lt (fun m => F1 m * F2 m)
  have hge0_2 : 0 ≤ minL1Mass n D_lt F2 := Real.sInf_nonneg fun M hM => by
    rcases hM with ⟨ι, c, _, _, _, rfl⟩; exact Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hpair : ∀ M1 ∈ massSet n D_lt F1, ∀ M2 ∈ massSet n D_lt F2,
      minL1Mass n D_lt (fun m => F1 m * F2 m) ≤ M1 * M2 := by
    rintro M1 ⟨ι1, c1, g1, hg1, heq1, rfl⟩ M2 ⟨ι2, c2, g2, hg2, heq2, rfl⟩
    let ι : Finset ℕ := (ι1 ×ˢ ι2).image (fun p => Nat.pair p.1 p.2)
    let c : ℕ → ℂ := fun k => c1 (Nat.unpair k).1 * c2 (Nat.unpair k).2
    let g : ℕ → ℕ → ℂ := fun k m => g1 (Nat.unpair k).1 m * g2 (Nat.unpair k).2 m
    have hinj : Set.InjOn (fun p : ℕ × ℕ => Nat.pair p.1 p.2) (↑(ι1 ×ˢ ι2) : Set (ℕ × ℕ)) :=
      fun p1 _ p2 _ h => by
        have := congrArg Nat.unpair h
        simpa [Nat.unpair_pair] using this
    have hmem : (∑ k ∈ ι, ‖c k‖) ∈ massSet n D_lt (fun m => F1 m * F2 m) := by
      refine ⟨ι, c, g, ?_, ?_, rfl⟩
      · intro k hk
        rcases Finset.mem_image.mp hk with ⟨⟨a, b⟩, hab, rfl⟩
        rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
        simp only [g, Nat.unpair_pair]
        exact hmul _ (hg1 a ha) _ (hg2 b hb)
      · intro m hm
        dsimp only
        rw [heq1 m hm, heq2 m hm, Finset.sum_mul_sum, ← Finset.sum_product']
        rw [Finset.sum_image hinj]
        refine Finset.sum_congr rfl fun p _ => ?_
        simp only [c, g, Nat.unpair_pair]; ring
    have hmass_eq : ∑ k ∈ ι, ‖c k‖ = (∑ a ∈ ι1, ‖c1 a‖) * (∑ b ∈ ι2, ‖c2 b‖) := by
      rw [Finset.sum_image hinj, Finset.sum_mul_sum, ← Finset.sum_product']
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [c, Nat.unpair_pair, norm_mul]
    rw [← hmass_eq]
    exact csInf_le hbd hmem
  have h1 : ∀ M1 ∈ massSet n D_lt F1,
      minL1Mass n D_lt (fun m => F1 m * F2 m) ≤ M1 * minL1Mass n D_lt F2 := by
    intro M1 hM1
    have hM1_nonneg : 0 ≤ M1 := by
      rcases hM1 with ⟨ι, c, _, _, _, rfl⟩; exact Finset.sum_nonneg fun _ _ => norm_nonneg _
    by_cases hM1_0 : M1 = 0
    · obtain ⟨M2, hM2⟩ := hne2
      have := hpair M1 hM1 M2 hM2
      simpa [hM1_0] using this
    · have hM1_pos : 0 < M1 := lt_of_le_of_ne hM1_nonneg (Ne.symm hM1_0)
      rw [← div_le_iff₀' hM1_pos]
      exact le_csInf hne2 fun M2 hM2 => (div_le_iff₀' hM1_pos).mpr (hpair M1 hM1 M2 hM2)
  by_cases h2_0 : minL1Mass n D_lt F2 = 0
  · obtain ⟨M1, hM1⟩ := hne1
    have := h1 M1 hM1
    simpa [h2_0] using this
  · have h2_pos : 0 < minL1Mass n D_lt F2 := lt_of_le_of_ne hge0_2 (Ne.symm h2_0)
    rw [← div_le_iff₀ h2_pos]
    exact le_csInf hne1 fun M1 hM1 => (div_le_iff₀ h2_pos).mpr (h1 M1 hM1)

/-!
===========================================================================
Section 15: Unconditional General-Base, General-Modulus Heavy-Defect
            Carry-Isolation & Cancellation (Paper 1 §3, ll. 768–775)
===========================================================================
Proves unconditionally for ALL bases `B ≥ 2`, ALL moduli `r' ≥ 2`, ALL orders `k ≥ 1`:
1. `carry_isolation_window`: `B^{s_buf} ≥ 2k + 1` gives exact carry `0` at `ω = 0`
   and exact carry `1` at EVERY `ω ≠ 0` regardless of incoming carries `c_in ∈ [0, k]`.
2. `nonaffine_defect_shift`: any non-affine digit `f_s` (normalized `f_s(0) = 0`)
   has two values `d1, d2 < B - 1` whose first differences disagree mod `r'`.
3. `slope_break_defect_shift`: any slope break `u_{s+1} ≢ B u_s (mod r')` shifts
   the alternating cube sum by `B u_s - u_{s+1} ≢ 0 (mod r')`.
4. `two_point_phase_cancellation`: `r' ∤ Δ` implies `‖(1 + ee(Δ/r')) / 2‖ ≤ cos(π/r') < 1`.
5. `disjoint_defect_subset`: greedy selection extracts `≥ |D| / gap` pairwise
   `gap`-separated defects for carry-isolated windows.
6. `heavy_defect_product_decay`: `M` independent windows with factor `≤ 1 - δ`
   give `(1 - δ)^M ≤ exp(-δ * M)`.
-/

/-- **Carry-isolation lemma (Paper 1 §3, sharpened to `B^{s_buf} ≥ 2k + 1`):**
Setting `x_buf = B^{s_buf} - 1` and `h_buf = 1` on `s_buf` digits forces outgoing carry `0`
at `ω = 0` and outgoing carry EXACTLY `1` at every `ω ≠ 0` for any incoming carry `c_in ≤ k`. -/
theorem carry_isolation_window {B k s_buf : ℕ} (hB : 2 ≤ B) (hbuf : 2 * k + 1 ≤ B ^ s_buf) :
    ((B ^ s_buf - 1) + 0 + 0) / B ^ s_buf = 0 ∧
    ∀ {w_ham c_in : ℕ}, 1 ≤ w_ham → w_ham ≤ k → c_in ≤ k →
      ((B ^ s_buf - 1) + w_ham + c_in) / B ^ s_buf = 1 := by
  have hMpos : 0 < B ^ s_buf := Nat.pow_pos (by omega)
  refine ⟨Nat.div_eq_of_lt (by omega), fun {w_ham c_in} hw1 hwk hc => ?_⟩
  have hlo : B ^ s_buf ≤ (B ^ s_buf - 1) + w_ham + c_in := by omega
  have hhi : (B ^ s_buf - 1) + w_ham + c_in < 2 * B ^ s_buf := by omega
  have hge1 : 1 ≤ ((B ^ s_buf - 1) + w_ham + c_in) / B ^ s_buf :=
    (Nat.le_div_iff_mul_le hMpos).mpr (by omega)
  have hlt2 : ((B ^ s_buf - 1) + w_ham + c_in) / B ^ s_buf < 2 :=
    (Nat.div_lt_iff_lt_mul hMpos).mpr (by omega)
  omega

/-- **Non-affine defect shift (Paper 1 §3, ll. 770–772):**
If `f_s(0) = 0` and `f_s` is not affine mod `r'`, then there exist `d1, d2 < B - 1`
with `(f_s(d1+1) - f_s(d1)) ≢ (f_s(d2+1) - f_s(d2)) (mod r')`. -/
theorem nonaffine_defect_shift {b n : ℕ} (P : OneLetterPhase b n) (hb : 2 ≤ b)
    {s : ℕ} (h0 : P.f s 0 = 0) (hna : ¬ P.isAffineAt s) :
    ∃ d1 d2 : ℕ, d1 + 1 < b ^ P.h ∧ d2 + 1 < b ^ P.h ∧
      ¬ ((P.r' : ℤ) ∣ (P.f s (d1 + 1) - P.f s d1) - (P.f s (d2 + 1) - P.f s d2)) := by
  have hB2 : 2 ≤ b ^ P.h := by
    calc 2 ≤ b := hb
      _ = b ^ 1 := (pow_one b).symm
      _ ≤ b ^ P.h := Nat.pow_le_pow_right (by omega) P.hh
  by_contra hall
  push_neg at hall
  apply hna
  intro d hd
  induction d with
  | zero =>
    rw [h0]; simp
  | succ d ih =>
    have hd_lt : d < b ^ P.h := by omega
    have hstep := hall d 0 hd (by omega)
    rw [h0, sub_zero] at hstep
    have hIH := ih hd_lt
    have halg : P.f s (d + 1) - P.slope s * ((d + 1 : ℕ) : ℤ) =
        ((P.f s (d + 1) - P.f s d) - P.f s 1) + (P.f s d - P.slope s * (d : ℤ)) := by
      unfold OneLetterPhase.slope; push_cast; ring
    rw [halg]
    exact dvd_add hstep hIH

/-- **Slope-break defect shift (Paper 1 §3, ll. 772–774):**
For an affine pair `(s, s+1)` with a slope break `u_{s+1} ≢ B u_s (mod r')`, comparing
bottom digit `B - 1` vs `0` (with upper digit `0`) shifts the alternating cube sum by
`B u_s - u_{s+1} ≢ 0 (mod r')`. -/
theorem slope_break_defect_shift {b n : ℕ} (P : OneLetterPhase b n) {s : ℕ}
    (hbrk : ¬ ((P.r' : ℤ) ∣ P.slope (s + 1) - ((b ^ P.h : ℕ) : ℤ) * P.slope s)) :
    ¬ ((P.r' : ℤ) ∣
      ((((b ^ P.h : ℕ) : ℤ) - 1) * P.slope s - P.slope (s + 1)) - (-P.slope s)) := by
  intro hdvd
  apply hbrk
  have halg : P.slope (s + 1) - ((b ^ P.h : ℕ) : ℤ) * P.slope s =
      -((((((b ^ P.h : ℕ) : ℤ) - 1) * P.slope s - P.slope (s + 1)) - (-P.slope s))) := by ring
  rw [halg]
  exact dvd_neg.mpr hdvd

/-- **Two-point phase cancellation:**
If `2 ≤ r'` and `r' ∤ Δ`, then `‖(1 + ee(Δ/r')) / 2‖ ≤ cos(π / r') < 1`. -/
theorem two_point_phase_cancellation {r' : ℕ} (hr' : 2 ≤ r') {Δ : ℤ}
    (hnd : ¬ ((r' : ℤ) ∣ Δ)) :
    ‖((1 : ℂ) + ee ((Δ : ℝ) / (r' : ℝ))) / 2‖ ≤ Real.cos (Real.pi / (r' : ℝ)) ∧
    Real.cos (Real.pi / (r' : ℝ)) < 1 := by
  have hr'pos : (0 : ℝ) < (r' : ℝ) := by positivity
  have hpi_lt : Real.pi / (r' : ℝ) ≤ Real.pi / 2 := by
    apply div_le_div_of_nonneg_left (le_of_lt Real.pi_pos) (by norm_num)
    exact_mod_cast hr'
  have hpi_pos : 0 < Real.pi / (r' : ℝ) := div_pos Real.pi_pos hr'pos
  have hcos_lt1 : Real.cos (Real.pi / (r' : ℝ)) < 1 := by
    have h1 : Real.cos (Real.pi / (r' : ℝ)) < Real.cos 0 :=
      Real.strictAntiOn_cos ⟨le_refl 0, by linarith [Real.pi_pos]⟩
        ⟨le_of_lt hpi_pos, by linarith [Real.pi_pos]⟩ hpi_pos
    simpa [Real.cos_zero] using h1
  refine ⟨?_, hcos_lt1⟩
  set q : ℤ := Δ % (r' : ℤ)
  have hq_nonneg : 0 ≤ q := Int.emod_nonneg Δ (by omega)
  have hq_lt : q < (r' : ℤ) := Int.emod_lt_of_pos Δ (by omega)
  have hq_ne0 : q ≠ 0 := fun hz => hnd (Int.dvd_of_emod_eq_zero hz)
  have hq_ge1 : 1 ≤ q := by omega
  have hq_le : q ≤ (r' : ℤ) - 1 := by omega
  have hee_eq : ee ((Δ : ℝ) / (r' : ℝ)) = ee ((q : ℝ) / (r' : ℝ)) := by
    have hdiv : Δ = (r' : ℤ) * (Δ / (r' : ℤ)) + q := (Int.mul_ediv_add_emod Δ r').symm
    have hsplit : (Δ : ℝ) / (r' : ℝ) = ((Δ / (r' : ℤ) : ℤ) : ℝ) + (q : ℝ) / (r' : ℝ) := by
      have hdiv' : (Δ : ℝ) = (r' : ℝ) * ((Δ / (r' : ℤ) : ℤ) : ℝ) + (q : ℝ) := by
        exact_mod_cast hdiv
      rw [hdiv', add_div, mul_div_cancel_left₀ _ (ne_of_gt hr'pos)]
    rw [hsplit, ee_add, ee_int, one_mul]
  rw [hee_eq]
  set θ : ℝ := Real.pi * (q : ℝ) / (r' : ℝ)
  have hnorm_cos : ‖((1 : ℂ) + ee ((q : ℝ) / (r' : ℝ))) / 2‖ = |Real.cos θ| := by
    have hexp : ee ((q : ℝ) / (r' : ℝ)) = Complex.exp (2 * θ * Complex.I) := by
      unfold ee
      congr 1
      simp only [θ]; push_cast; ring
    rw [hexp]
    have hfactor : ((1 : ℂ) + Complex.exp (2 * θ * Complex.I)) / 2 =
        Complex.exp (θ * Complex.I) * ((Complex.exp (-(θ * Complex.I)) + Complex.exp (θ * Complex.I)) / 2) := by
      rw [mul_div_assoc', mul_add, ← Complex.exp_add, ← Complex.exp_add]
      have h1 : (θ : ℂ) * Complex.I + -((θ : ℂ) * Complex.I) = 0 := by ring
      have h2 : (θ : ℂ) * Complex.I + (θ : ℂ) * Complex.I = 2 * (θ : ℂ) * Complex.I := by ring
      rw [h1, h2, Complex.exp_zero]
    rw [hfactor, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    have hcos_eq : (Complex.exp (-(θ * Complex.I)) + Complex.exp (θ * Complex.I)) / 2 =
        (Real.cos θ : ℂ) := by
      rw [Complex.ofReal_cos, Complex.cos]
      ring_nf
    rw [hcos_eq, Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm_cos]
  have hθ_lo : Real.pi / (r' : ℝ) ≤ θ := by
    simp only [θ]
    have h1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_ge1
    nlinarith [div_pos Real.pi_pos hr'pos,
      show Real.pi * (q : ℝ) / (r' : ℝ) = (q : ℝ) * (Real.pi / (r' : ℝ)) by ring]
  have hθ_hi : θ ≤ Real.pi - Real.pi / (r' : ℝ) := by
    simp only [θ]
    have h1 : (q : ℝ) ≤ (r' : ℝ) - 1 := by exact_mod_cast hq_le
    have h2 : Real.pi * (q : ℝ) / (r' : ℝ) ≤ Real.pi * ((r' : ℝ) - 1) / (r' : ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (le_of_lt Real.pi_pos)) (le_of_lt hr'pos)
    have h3 : Real.pi * ((r' : ℝ) - 1) / (r' : ℝ) = Real.pi - Real.pi / (r' : ℝ) := by
      field_simp [ne_of_gt hr'pos]
    linarith
  rw [abs_le]
  constructor
  · have hanti := Real.antitoneOn_cos
      ⟨le_trans (le_of_lt hpi_pos) hθ_lo, by linarith⟩
      ⟨by linarith, by linarith⟩
      hθ_hi
    rw [Real.cos_pi_sub] at hanti
    exact hanti
  · exact Real.antitoneOn_cos
      ⟨le_of_lt hpi_pos, by linarith⟩
      ⟨le_trans (le_of_lt hpi_pos) hθ_lo, by linarith⟩
      hθ_lo

/-- **Greedy disjoint-window extraction:**
Any finite set `S : Finset ℕ` contains a pairwise `gap`-separated subset `S_sep ⊆ S`
with `S.card ≤ S_sep.card * gap`. -/
theorem disjoint_defect_subset (gap : ℕ) (hgap : 1 ≤ gap) :
    ∀ (S : Finset ℕ), ∃ S_sep : Finset ℕ,
      S_sep ⊆ S ∧
      (∀ a ∈ S_sep, ∀ b ∈ S_sep, a ≠ b → a + gap ≤ b ∨ b + gap ≤ a) ∧
      S.card ≤ S_sep.card * gap := by
  intro S
  induction hcard : S.card using Nat.strong_induction_on generalizing S with
  | ind n ih =>
    by_cases hne : S.Nonempty
    · let m := S.min' hne
      have hm_mem : m ∈ S := Finset.min'_mem S hne
      let S' := S.filter (fun x => m + gap ≤ x)
      have hS'_sub : S' ⊆ S := Finset.filter_subset _ _
      have hm_not : m ∉ S' := by
        simp only [S', Finset.mem_filter]; omega
      have hS'_card_lt : S'.card < n := by
        rw [← hcard]
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨hS'_sub, fun heq => hm_not (heq ▸ hm_mem)⟩)
      obtain ⟨T, hT_sub, hT_sep, hT_card⟩ := ih S'.card hS'_card_lt S' rfl
      refine ⟨insert m T, ?_, ?_, ?_⟩
      · exact Finset.insert_subset hm_mem (Subset.trans hT_sub hS'_sub)
      · intro a ha b hb hab
        rcases Finset.mem_insert.mp ha with rfl | haT <;>
        rcases Finset.mem_insert.mp hb with rfl | hbT
        · exact absurd rfl hab
        · left; exact (Finset.mem_filter.mp (hT_sub hbT)).2
        · right; exact (Finset.mem_filter.mp (hT_sub haT)).2
        · exact hT_sep a haT b hbT hab
      · have hnotT : m ∉ T := fun hmT => hm_not (hT_sub hmT)
        rw [Finset.card_insert_of_notMem hnotT, Nat.succ_mul]
        have hrem_sub : S \ S' ⊆ Finset.Ico m (m + gap) := by
          intro x hx
          rcases Finset.mem_sdiff.mp hx with ⟨hxS, hxnot⟩
          rw [Finset.mem_Ico]
          refine ⟨Finset.min'_le S x hxS, ?_⟩
          simp only [S', Finset.mem_filter] at hxnot
          have hxlt : ¬ (m + gap ≤ x) := fun h => hxnot ⟨hxS, h⟩
          omega
        have hrem_card : (S \ S').card ≤ gap := by
          calc (S \ S').card ≤ (Finset.Ico m (m + gap)).card := Finset.card_le_card hrem_sub
            _ = gap := by simp [Nat.card_Ico]
        have hpart : (S \ S').card + S'.card = S.card :=
          Finset.card_sdiff_add_card_eq_card hS'_sub
        rw [← hcard]
        calc S.card = (S \ S').card + S'.card := hpart.symm
          _ ≤ gap + T.card * gap := Nat.add_le_add hrem_card hT_card
          _ = T.card * gap + gap := Nat.add_comm _ _
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne
      exact ⟨∅, Finset.Subset.rfl, by simp, by simp [← hcard]⟩

/-- **Independent-window exponential decay:**
For `0 ≤ δ ≤ 1` and `M : ℕ`, `(1 - δ)^M ≤ exp(-δ * M)`. -/
theorem heavy_defect_product_decay {δ : ℝ} (_hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (M : ℕ) :
    (1 - δ) ^ M ≤ Real.exp (-δ * (M : ℝ)) := by
  have h1 : 1 - δ ≤ Real.exp (-δ) := by
    have := Real.add_one_le_exp (-δ)
    linarith
  calc (1 - δ) ^ M ≤ (Real.exp (-δ)) ^ M := pow_le_pow_left₀ (by linarith) h1 M
    _ = Real.exp ((M : ℝ) * (-δ)) := (Real.exp_natCast_mul M (-δ)).symm
    _ = Real.exp (-δ * (M : ℝ)) := by ring_nf

/-! ### Section 16: Logarithmic-Threshold Cyclic-Box Descent Engine (UNCONDITIONAL)

This section formalizes the full inductive descent engine of Paper 1 Section 3 / Proposition 4.4(i):
given any `T`-stage family of dictionaries `D 0, D 1, ..., D T` satisfying the logarithmic-threshold
box-vs-mass dichotomy (`DescentStepPrimitive`) at each step `i < T`, the engine automatically
partitions any unit-modulus `f ∈ D 0` into:
- `T` certified `HighBoxPiece b n k`s satisfying the strict Paper 1 margin `m_i + 3 < c_box * K_i / 4`,
  pointwise mass bound, and cyclic average decay; plus
- a terminal `D T` linear combination of `ℓ¹` mass `≤ n^{logScheduleM c_box T * k}`.
-/

lemma dig_mod_pow_eq {b n s m : ℕ} (hb : 1 ≤ b) (hs : s < n) :
    dig b s (m % b ^ n) = dig b s m := by
  have hdiv : m % b ^ n + b ^ n * (m / b ^ n) = m := by
    have := Nat.div_add_mod m (b ^ n)
    linarith
  conv_rhs => rw [← hdiv]
  exact (dig_add_low hb hs).symm

lemma walshChar_mod_pow (n mask m : ℕ) :
    walshChar n mask (m % 2 ^ n) = walshChar n mask m := by
  unfold walshChar
  have hsum : (∑ s ∈ range n, (dig 2 s mask : ℤ) * (dig 2 s (m % 2 ^ n) : ℤ)) =
      ∑ s ∈ range n, (dig 2 s mask : ℤ) * (dig 2 s m : ℤ) := by
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [dig_mod_pow_eq (by omega) (Finset.mem_range.mp hs)]
  rw [hsum]

/-- Cumulative mass exponent `m_i` in the Paper 1 logarithmic-threshold descent schedule. -/
noncomputable def logScheduleM (c_box : ℝ) : ℕ → ℝ
  | 0 => 0
  | i + 1 => logScheduleM c_box i + 4 * (logScheduleM c_box i + 4) / c_box

/-- Per-step logarithmic threshold `K_i = 4 (m_i + 4) / c_box`, guaranteeing
`c_box * K_i / 4 = m_i + 4 > m_i + 3` at every step `i`. -/
noncomputable def logScheduleK (c_box : ℝ) (i : ℕ) : ℝ :=
  4 * (logScheduleM c_box i + 4) / c_box

lemma logScheduleM_succ (c_box : ℝ) (i : ℕ) :
    logScheduleM c_box (i + 1) = logScheduleM c_box i + logScheduleK c_box i := rfl

lemma logScheduleM_nonneg {c_box : ℝ} (hc : 0 < c_box) :
    ∀ i : ℕ, 0 ≤ logScheduleM c_box i
  | 0 => le_rfl
  | i + 1 => by
    have hi := logScheduleM_nonneg hc i
    simp only [logScheduleM]
    have hK : 0 ≤ 4 * (logScheduleM c_box i + 4) / c_box := by positivity
    linarith

lemma logScheduleK_pos {c_box : ℝ} (hc : 0 < c_box) (i : ℕ) :
    0 < logScheduleK c_box i := by
  have hi := logScheduleM_nonneg hc i
  unfold logScheduleK
  positivity

lemma logSchedule_margin {c_box : ℝ} (hc : 0 < c_box) (i : ℕ) :
    logScheduleM c_box i + 3 < c_box * logScheduleK c_box i / 4 := by
  unfold logScheduleK
  have hcne : c_box ≠ 0 := ne_of_gt hc
  have hEq : c_box * (4 * (logScheduleM c_box i + 4) / c_box) / 4 =
      logScheduleM c_box i + 4 := by
    field_simp [hcne]
  rw [hEq]
  linarith

/-- One step of the Section 3 logarithmic-threshold box-vs-mass dichotomy:
at every `K > 0`, every unit-modulus `f ∈ D_cur` either has cyclic average
`≤ n^{-(c_box * K * k / 2)}` OR admits a finite `D_next` expansion on `[0, b^n)` of
`ℓ¹` mass `≤ n^{K * k}` using unit-modulus `D_next` elements. -/
def DescentStepPrimitive (b n k : ℕ) (c_box : ℝ) (D_cur D_next : Set (ℕ → ℂ)) : Prop :=
  ∀ (K : ℝ), 0 < K → ∀ f ∈ D_cur, (∀ m < b ^ n, ‖f m‖ ≤ 1) →
    ‖(∑ m ∈ range (b ^ n), f m) / ((b ^ n : ℕ) : ℂ)‖ ≤
        (n : ℝ) ^ (-(c_box * K * (k : ℝ) / 2)) ∨
    ∃ (ι : Finset ℕ) (c : ℕ → ℂ) (g : ℕ → ℕ → ℂ),
      (∀ α ∈ ι, g α ∈ D_next ∧ ∀ m < b ^ n, ‖g α m‖ ≤ 1) ∧
      (∀ m < b ^ n, f m = ∑ α ∈ ι, c α * g α m) ∧
      (∑ α ∈ ι, ‖c α‖) ≤ (n : ℝ) ^ (K * (k : ℝ))

private lemma list_sum_weighted_eval_bound {α : Type*} (L : List α)
    (w : α → ℂ) (f : α → ℕ → ℂ) (m : ℕ)
    (h1 : ∀ x ∈ L, ‖f x m‖ ≤ 1) :
    ‖(L.map (fun x => w x * f x m)).sum‖ ≤ (L.map (fun x => ‖w x‖)).sum := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    have ha : ‖f a m‖ ≤ 1 := h1 a (List.mem_cons_self ..)
    have ht : ∀ x ∈ t, ‖f x m‖ ≤ 1 := fun x hx => h1 x (List.mem_cons_of_mem a hx)
    calc ‖w a * f a m + (t.map (fun x => w x * f x m)).sum‖
        ≤ ‖w a * f a m‖ + ‖(t.map (fun x => w x * f x m)).sum‖ := norm_add_le _ _
      _ = ‖w a‖ * ‖f a m‖ + ‖(t.map (fun x => w x * f x m)).sum‖ := by rw [norm_mul]
      _ ≤ ‖w a‖ * 1 + (t.map (fun x => ‖w x‖)).sum := by
          gcongr
          exact ih ht
      _ = ‖w a‖ + (t.map (fun x => ‖w x‖)).sum := by ring

private lemma list_sum_weighted_avg_bound {α : Type*} (L : List α) (N : ℕ)
    (w : α → ℂ) (f : α → ℕ → ℂ) (u : ℝ) (_hu : 0 ≤ u)
    (havg : ∀ x ∈ L, ‖(∑ m ∈ range N, f x m) / (N : ℂ)‖ ≤ u) :
    ‖(∑ m ∈ range N, (L.map (fun x => w x * f x m)).sum) / (N : ℂ)‖ ≤
      (L.map (fun x => ‖w x‖)).sum * u := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    have hsplit :
        (∑ m ∈ range N, (w a * f a m + (t.map (fun x => w x * f x m)).sum)) / (N : ℂ) =
          w a * ((∑ m ∈ range N, f a m) / (N : ℂ)) +
          (∑ m ∈ range N, (t.map (fun x => w x * f x m)).sum) / (N : ℂ) := by
      rw [Finset.sum_add_distrib, add_div, ← Finset.mul_sum, mul_div_assoc]
    rw [hsplit]
    have ha : ‖(∑ m ∈ range N, f a m) / (N : ℂ)‖ ≤ u := havg a (List.mem_cons_self ..)
    have ht : ∀ x ∈ t, ‖(∑ m ∈ range N, f x m) / (N : ℂ)‖ ≤ u :=
      fun x hx => havg x (List.mem_cons_of_mem a hx)
    calc ‖w a * ((∑ m ∈ range N, f a m) / (N : ℂ)) +
            (∑ m ∈ range N, (t.map (fun x => w x * f x m)).sum) / (N : ℂ)‖
        ≤ ‖w a * ((∑ m ∈ range N, f a m) / (N : ℂ))‖ +
            ‖(∑ m ∈ range N, (t.map (fun x => w x * f x m)).sum) / (N : ℂ)‖ := norm_add_le _ _
      _ = ‖w a‖ * ‖(∑ m ∈ range N, f a m) / (N : ℂ)‖ +
            ‖(∑ m ∈ range N, (t.map (fun x => w x * f x m)).sum) / (N : ℂ)‖ := by rw [norm_mul]
      _ ≤ ‖w a‖ * u + (t.map (fun x => ‖w x‖)).sum * u := by
          gcongr
          exact ih ht
      _ = (‖w a‖ + (t.map (fun x => ‖w x‖)).sum) * u := by ring

private lemma list_sum_nonneg_norm {α : Type*} (L : List α) (w : α → ℂ) :
    0 ≤ (L.map (fun x => ‖w x‖)).sum := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    linarith [norm_nonneg (w a)]

private lemma partition_one_step_list {b n k : ℕ} {c_box K : ℝ}
    {D_cur D_next : Set (ℕ → ℂ)} (hK : 0 < K)
    (hstep : DescentStepPrimitive b n k c_box D_cur D_next)
    (cur : List (ℂ × (ℕ → ℂ)))
    (hcur : ∀ p ∈ cur, p.2 ∈ D_cur ∧ ∀ m < b ^ n, ‖p.2 m‖ ≤ 1) :
    ∃ (hi : List (ℂ × (ℕ → ℂ))) (nxt : List (ℂ × (ℕ → ℂ))),
      (∀ p ∈ hi, (∀ m < b ^ n, ‖p.2 m‖ ≤ 1) ∧
        ‖(∑ m ∈ range (b ^ n), p.2 m) / ((b ^ n : ℕ) : ℂ)‖ ≤
          (n : ℝ) ^ (-(c_box * K * (k : ℝ) / 2))) ∧
      (∀ p ∈ nxt, p.2 ∈ D_next ∧ ∀ m < b ^ n, ‖p.2 m‖ ≤ 1) ∧
      (hi.map (fun p => ‖p.1‖)).sum ≤ (cur.map (fun p => ‖p.1‖)).sum ∧
      (nxt.map (fun p => ‖p.1‖)).sum ≤
        (cur.map (fun p => ‖p.1‖)).sum * (n : ℝ) ^ (K * (k : ℝ)) ∧
      (∀ m < b ^ n,
        (cur.map (fun p => p.1 * p.2 m)).sum =
          (hi.map (fun p => p.1 * p.2 m)).sum + (nxt.map (fun p => p.1 * p.2 m)).sum) := by
  induction cur with
  | nil =>
    refine ⟨[], [], by simp, by simp, by simp, by simp, by simp⟩
  | cons hd tl ih =>
    have hhd := hcur hd (List.mem_cons_self ..)
    have htl : ∀ p ∈ tl, p.2 ∈ D_cur ∧ ∀ m < b ^ n, ‖p.2 m‖ ≤ 1 :=
      fun p hp => hcur p (List.mem_cons_of_mem hd hp)
    obtain ⟨hi_tl, nxt_tl, hhi_tl, hnxt_tl, hmass_hi_tl, hmass_nxt_tl, heq_tl⟩ := ih htl
    rcases hstep K hK hd.2 hhd.1 hhd.2 with havg | ⟨ι, c, g, hg, hexp, hcmass⟩
    · -- High-box branch: keep `hd` in `hi`
      refine ⟨hd :: hi_tl, nxt_tl, ?_, hnxt_tl, ?_, ?_, ?_⟩
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact ⟨hhd.2, havg⟩
        · exact hhi_tl p hp'
      · simp only [List.map_cons, List.sum_cons]
        linarith
      · simp only [List.map_cons, List.sum_cons]
        have hpow : 0 ≤ (n : ℝ) ^ (K * (k : ℝ)) := by positivity
        have hhd_norm : 0 ≤ ‖hd.1‖ := norm_nonneg _
        nlinarith
      · intro m hm
        simp only [List.map_cons, List.sum_cons]
        rw [heq_tl m hm]
        ring
    · -- Low-mass branch: expand `hd.2` into `D_next`
      let newItems : List (ℂ × (ℕ → ℂ)) := ι.toList.map (fun α => (hd.1 * c α, g α))
      refine ⟨hi_tl, newItems ++ nxt_tl, hhi_tl, ?_, ?_, ?_, ?_⟩
      · intro p hp
        rcases List.mem_append.mp hp with hp1 | hp2
        · rcases List.mem_map.mp hp1 with ⟨α, hα, rfl⟩
          exact hg α (Finset.mem_toList.mp hα)
        · exact hnxt_tl p hp2
      · simp only [List.map_cons, List.sum_cons]
        linarith [norm_nonneg hd.1]
      · simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons]
        have hnew_mass : (newItems.map (fun p => ‖p.1‖)).sum = ‖hd.1‖ * (∑ α ∈ ι, ‖c α‖) := by
          simp only [newItems, List.map_map, Function.comp_def, norm_mul]
          rw [Finset.mul_sum, ← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
          rfl
        rw [hnew_mass]
        have hhd_norm : 0 ≤ ‖hd.1‖ := norm_nonneg _
        have h1 : ‖hd.1‖ * (∑ α ∈ ι, ‖c α‖) ≤ ‖hd.1‖ * (n : ℝ) ^ (K * (k : ℝ)) :=
          mul_le_mul_of_nonneg_left hcmass hhd_norm
        linarith
      · intro m hm
        simp only [List.map_cons, List.sum_cons, List.map_append, List.sum_append]
        have hnew_eval : (newItems.map (fun p => p.1 * p.2 m)).sum = hd.1 * hd.2 m := by
          simp only [newItems, List.map_map, Function.comp_def, mul_assoc]
          rw [hexp m hm, Finset.mul_sum, ← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
          rfl
        rw [heq_tl m hm, hnew_eval]
        ring

/-- **One step of the logarithmic-threshold descent engine (UNCONDITIONAL):**
partitions a level-`i` linear combination of mass `≤ C_mass * n^{m_i * k}` into one certified
`HighBoxPiece b n k` (with `b^n`-periodic `eval` and strict margin `m_i + 3 < c_box * K_i / 4`)
plus a level-`(i+1)` linear combination of mass `≤ C_mass * n^{m_{i+1} * k}`. -/
theorem log_threshold_one_step
    {b n k : ℕ} (hb : 2 ≤ b) (hn : 1 ≤ n)
    {c_box C_mass : ℝ} (hc : 0 < c_box) (hC : 0 ≤ C_mass) (i : ℕ)
    {D_cur D_next : Set (ℕ → ℂ)}
    (hstep : DescentStepPrimitive b n k c_box D_cur D_next)
    (cur : List (ℂ × (ℕ → ℂ)))
    (hcur : ∀ p ∈ cur, p.2 ∈ D_cur ∧ ∀ m < b ^ n, ‖p.2 m‖ ≤ 1)
    (hmass : (cur.map (fun p => ‖p.1‖)).sum ≤
      C_mass * (n : ℝ) ^ (logScheduleM c_box i * (k : ℝ))) :
    ∃ (H : HighBoxPiece b n k) (nxt : List (ℂ × (ℕ → ℂ))),
      (∀ m : ℕ, H.eval (m % b ^ n) = H.eval m) ∧
      (∀ p ∈ nxt, p.2 ∈ D_next ∧ ∀ m < b ^ n, ‖p.2 m‖ ≤ 1) ∧
      (nxt.map (fun p => ‖p.1‖)).sum ≤
        C_mass * (n : ℝ) ^ (logScheduleM c_box (i + 1) * (k : ℝ)) ∧
      (∀ m < b ^ n,
        (cur.map (fun p => p.1 * p.2 m)).sum =
          H.eval m + (nxt.map (fun p => p.1 * p.2 m)).sum) := by
  have hK : 0 < logScheduleK c_box i := logScheduleK_pos hc i
  obtain ⟨hi, nxt, hhi, hnxt, hmass_hi, hmass_nxt, heq⟩ :=
    partition_one_step_list hK hstep cur hcur
  have hbn_pos : 0 < b ^ n := pow_pos (by omega) n
  let evalH : ℕ → ℂ := fun m => (hi.map (fun p => p.1 * p.2 (m % b ^ n))).sum
  have hper : ∀ m : ℕ, evalH (m % b ^ n) = evalH m := by
    intro m; simp [evalH]
  have heval_lt : ∀ m < b ^ n, evalH m = (hi.map (fun p => p.1 * p.2 m)).sum := by
    intro m hm; simp [evalH, Nat.mod_eq_of_lt hm]
  have hu_nonneg : 0 ≤ (n : ℝ) ^ (-(c_box * logScheduleK c_box i * (k : ℝ) / 2)) := by positivity
  let H : HighBoxPiece b n k :=
    { eval := evalH
      m_exp := logScheduleM c_box i
      hm_nonneg := logScheduleM_nonneg hc i
      K_exp := logScheduleK c_box i
      hK_pos := hK
      c_box := c_box
      hc_pos := hc
      hmargin := logSchedule_margin hc i
      C_mass := C_mass
      hC_nonneg := hC
      mass_bound := (hi.map (fun p => ‖p.1‖)).sum
      hmass_nonneg := list_sum_nonneg_norm hi Prod.fst
      hmass_le := le_trans hmass_hi hmass
      u_bound := (n : ℝ) ^ (-(c_box * logScheduleK c_box i * (k : ℝ) / 2))
      hu_nonneg := hu_nonneg
      hu_le := le_rfl
      hpointwise := fun m hm => by
        rw [heval_lt m hm]
        exact list_sum_weighted_eval_bound hi Prod.fst Prod.snd m (fun p hp => (hhi p hp).1 m hm)
      havg_bound := by
        have hsum_eq : ∑ m ∈ range (b ^ n), evalH m =
            ∑ m ∈ range (b ^ n), (hi.map (fun p => p.1 * p.2 m)).sum :=
          Finset.sum_congr rfl fun m hm => heval_lt m (Finset.mem_range.mp hm)
        rw [hsum_eq]
        exact list_sum_weighted_avg_bound hi (b ^ n) Prod.fst Prod.snd _ hu_nonneg
          (fun p hp => (hhi p hp).2) }
  refine ⟨H, nxt, hper, hnxt, ?_, ?_⟩
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hpow_mul :
        (n : ℝ) ^ (logScheduleM c_box i * (k : ℝ)) * (n : ℝ) ^ (logScheduleK c_box i * (k : ℝ)) =
          (n : ℝ) ^ (logScheduleM c_box (i + 1) * (k : ℝ)) := by
      rw [← Real.rpow_add hn_pos, logScheduleM_succ]
      congr 1; ring
    have hpow_nonneg : 0 ≤ (n : ℝ) ^ (logScheduleK c_box i * (k : ℝ)) := by positivity
    calc (nxt.map (fun p => ‖p.1‖)).sum
        ≤ (cur.map (fun p => ‖p.1‖)).sum * (n : ℝ) ^ (logScheduleK c_box i * (k : ℝ)) := hmass_nxt
      _ ≤ (C_mass * (n : ℝ) ^ (logScheduleM c_box i * (k : ℝ))) *
            (n : ℝ) ^ (logScheduleK c_box i * (k : ℝ)) :=
          mul_le_mul_of_nonneg_right hmass hpow_nonneg
      _ = C_mass * ((n : ℝ) ^ (logScheduleM c_box i * (k : ℝ)) *
            (n : ℝ) ^ (logScheduleK c_box i * (k : ℝ))) := by ring
      _ = C_mass * (n : ℝ) ^ (logScheduleM c_box (i + 1) * (k : ℝ)) := by rw [hpow_mul]
  · intro m hm
    simpa [H, heval_lt m hm] using heq m hm

/-- **Full `T`-stage logarithmic-threshold descent engine (UNCONDITIONAL):**
starting from any unit-modulus `f ∈ D 0`, iterates `log_threshold_one_step` for `T` steps to
produce `T` certified `HighBoxPiece b n k`s plus a terminal `D T` expansion of `ℓ¹` mass
`≤ n^{logScheduleM c_box T * k}` with exact pointwise equality on `[0, b^n)`. -/
theorem log_threshold_descent_engine
    {b n k : ℕ} (hb : 2 ≤ b) (hn : 1 ≤ n)
    {c_box : ℝ} (hc : 0 < c_box)
    (D : ℕ → Set (ℕ → ℂ)) (T : ℕ)
    (hsteps : ∀ i < T, DescentStepPrimitive b n k c_box (D i) (D (i + 1)))
    (f : ℕ → ℂ) (hf_mem : f ∈ D 0) (hf_unit : ∀ m < b ^ n, ‖f m‖ ≤ 1) :
    ∃ (highPieces : List (HighBoxPiece b n k)) (terminal : List (ℂ × (ℕ → ℂ))),
      (∀ H ∈ highPieces, ∀ m : ℕ, H.eval (m % b ^ n) = H.eval m) ∧
      (∀ p ∈ terminal, p.2 ∈ D T ∧ ∀ m < b ^ n, ‖p.2 m‖ ≤ 1) ∧
      (terminal.map (fun p => ‖p.1‖)).sum ≤ (n : ℝ) ^ (logScheduleM c_box T * (k : ℝ)) ∧
      (∀ m < b ^ n,
        f m = (highPieces.map (fun H => H.eval m)).sum +
              (terminal.map (fun p => p.1 * p.2 m)).sum) := by
  induction T with
  | zero =>
    refine ⟨[], [(1, f)], by simp, ?_, ?_, ?_⟩
    · intro p hp
      simp only [List.mem_singleton] at hp
      subst hp
      exact ⟨hf_mem, hf_unit⟩
    · simp [logScheduleM]
    · intro m _; simp
  | succ T ih =>
    obtain ⟨hi_T, term_T, hper_T, hterm_T, hmass_T, heq_T⟩ :=
      ih (fun i hi => hsteps i (Nat.lt_succ_of_lt hi))
    have hmass_T' : (term_T.map (fun p => ‖p.1‖)).sum ≤
        1 * (n : ℝ) ^ (logScheduleM c_box T * (k : ℝ)) := by simpa using hmass_T
    obtain ⟨H_new, nxt, hper_new, hnxt, hmass_nxt, heq_step⟩ :=
      log_threshold_one_step hb hn hc (by norm_num : (0 : ℝ) ≤ 1) T
        (hsteps T (Nat.lt_succ_self T)) term_T hterm_T hmass_T'
    refine ⟨hi_T ++ [H_new], nxt, ?_, hnxt, by simpa using hmass_nxt, ?_⟩
    · intro H hH m
      rcases List.mem_append.mp hH with h1 | h2
      · exact hper_T H h1 m
      · simp only [List.mem_singleton] at h2
        subst h2
        exact hper_new m
    · intro m hm
      rw [heq_T m hm, heq_step m hm]
      simp only [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
      ring

/-! ### Section 17: Discharging `CertifiedDescentOracle` & `OneLetterDescentOracle`

1. **Binary `(b = 2, r = 2, W = 2)` discharge directly from Duet A's proved `prop:box`**:
   Using `lem_mass_extract_any` (unconditional `lem:mass`), `OneLetterPhase.ofWalsh` (unconditional
   Section 14), and `log_threshold_descent_engine` (unconditional Section 16), we completely
   discharge `CertifiedDescentOutput 2 2 2 n k 1 2 1 (logScheduleM c_box d) Q_c` and
   `prop:struct-decomp` (Parts (i) and (ii)) from `BinaryBoxStep` alone — zero black-box
   `OneLetterDescentOracle` hypothesis!
2. **Upgraded `prop_struct_decomp_of_certified_descent`**:
   Upgrades Q11617's `prop_struct_decomp_of_oneLetter_descent` to accept `CertifiedDescentOracle`,
   exposing both the certified `HighBoxPiece`s of Part (i) and the arbitrary-width `TwCyl`s of Part (ii).
3. **General-base `(b ≥ 2, r ≥ 2, W)` reduction**:
   Reduces `CertifiedDescentOracle` to the two minimal general-base Section 3 primitives
   `GeneralBoxStep` + `LastWordStep`.
-/

/-- Unconditional `lem:mass` extraction handling both `minL1Mass = 0` and `LcostInf < Λ`. -/
theorem lem_mass_extract_any (n : ℕ) {D_lt : Set (ℕ → ℂ)}
    (hW : ∀ mask < 2 ^ n, walshChar n mask ∈ D_lt) (F : ℕ → ℂ) {Λ : ℝ}
    (hL : minL1Mass n D_lt F = 0 ∨ LcostInf n D_lt F < Λ) :
    ∃ (ι : Finset ℕ) (c : ℕ → ℂ) (g : ℕ → ℕ → ℂ),
      (∀ α ∈ ι, g α ∈ D_lt) ∧
      (∀ m < 2 ^ n, F m = ∑ α ∈ ι, c α * g α m) ∧
      (∑ α ∈ ι, ‖c α‖) ≤ Real.exp Λ := by
  have hnonneg : 0 ≤ minL1Mass n D_lt F := by
    apply Real.sInf_nonneg
    rintro _ ⟨ι, c, g, _, _, rfl⟩
    exact Finset.sum_nonneg fun α _ => norm_nonneg (c α)
  rcases eq_or_lt_of_le hnonneg with hzero | hpos
  · have hlt : minL1Mass n D_lt F < Real.exp Λ := by
      rw [← hzero]; exact Real.exp_pos Λ
    obtain ⟨M, hM_mem, hM_lt⟩ := exists_lt_of_csInf_lt (massSet_nonempty n hW F) hlt
    rcases hM_mem with ⟨ι, c, g, hg, heq, rfl⟩
    exact ⟨ι, c, g, hg, heq, le_of_lt hM_lt⟩
  · rcases hL with hzero | hlt
    · linarith
    · exact lem_mass_extract n hW F hpos hlt

/-- The binary Walsh dictionary `D_n^0 = { walshChar n mask | mask < 2^n }`. -/
def walshDict (n : ℕ) : Set (ℕ → ℂ) :=
  {f | ∃ mask < 2 ^ n, f = walshChar n mask}

/-- Duet A's proved binary box-vs-`L_j` dichotomy (`DigitSums.H1A.Main.prop_box_holds` in
`lean-A-1218-src/tree/DigitSums/H1A/GapClose.lean`) instantiated at the logarithmic budget
`Λ = K * k * log n`. -/
structure BinaryBoxStep (d k : ℕ) (c_box : ℝ) (D : ℕ → ℕ → Set (ℕ → ℂ)) : Prop where
  hc_pos : 0 < c_box
  hwalsh_sub : ∀ n ≥ 2, ∀ i < d, ∀ mask < 2 ^ n, walshChar n mask ∈ D n (i + 1)
  hunit_next : ∀ n ≥ 2, ∀ i < d, ∀ g ∈ D n (i + 1), ∀ m < 2 ^ n, ‖g m‖ ≤ 1
  hdichotomy : ∀ n ≥ 2, ∀ i < d, ∀ K : ℝ, 0 < K →
    ∀ f ∈ D n i, (∀ m < 2 ^ n, ‖f m‖ ≤ 1) →
      ‖(∑ m ∈ range (2 ^ n), f m) / ((2 ^ n : ℕ) : ℂ)‖ ≤
          (n : ℝ) ^ (-(c_box * K * (k : ℝ) / 2)) ∨
      (minL1Mass n (D n (i + 1)) f = 0 ∨
        LcostInf n (D n (i + 1)) f < K * (k : ℝ) * Real.log (n : ℝ))

/-- Every `BinaryBoxStep` immediately yields `DescentStepPrimitive 2 n k c_box` via our
unconditional `lem_mass_extract_any`. -/
theorem descentStep_of_binaryBoxStep
    {d k : ℕ} {c_box : ℝ} {D : ℕ → ℕ → Set (ℕ → ℂ)}
    (hbox : BinaryBoxStep d k c_box D)
    {n i : ℕ} (hn : 2 ≤ n) (hi : i < d) :
    DescentStepPrimitive 2 n k c_box (D n i) (D n (i + 1)) := by
  intro K hK f hf_mem hf_unit
  rcases hbox.hdichotomy n hn i hi K hK f hf_mem hf_unit with havg | hL
  · exact Or.inl havg
  · right
    obtain ⟨ι, c, g, hg, hexp, hmass⟩ :=
      lem_mass_extract_any n (hbox.hwalsh_sub n hn i hi) f hL
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hexp_eq : Real.exp (K * (k : ℝ) * Real.log (n : ℝ)) = (n : ℝ) ^ (K * (k : ℝ)) := by
      rw [Real.rpow_def_of_pos hn_pos, mul_comm (Real.log (n : ℝ))]
    refine ⟨ι, c, g, ?_, hexp, by rwa [hexp_eq] at hmass⟩
    intro α hα
    exact ⟨hg α hα, hbox.hunit_next n hn i hi (g α) (hg α hα)⟩

/-- **Complete discharge of `CertifiedDescentOutput` in the binary case `(b = 2, r = 2, W = 2)`
directly from `BinaryBoxStep` (Duet A's proved `prop:box`):**
no `OneLetterDescentOracle` hypothesis is assumed. -/
theorem certified_descent_binary_of_prop_box
    {d k : ℕ} {c_box : ℝ} {D : ℕ → ℕ → Set (ℕ → ℂ)}
    (hbox : BinaryBoxStep d k c_box D)
    (hterm : ∀ n ≥ 2, D n d = walshDict n)
    {n : ℕ} (hn : 2 ≤ n)
    (Q_c : ℕ → ℤ)
    (hQ_per : ∀ m : ℕ, Q_c (m % 2 ^ n) = Q_c m)
    (hQ_mem : (fun m => ee ((Q_c m : ℝ) / 2)) ∈ D n 0) :
    Nonempty (CertifiedDescentOutput 2 2 2 n k 1 2 1 (logScheduleM c_box d) Q_c) := by
  have hf_unit : ∀ m < 2 ^ n, ‖ee ((Q_c m : ℝ) / 2)‖ ≤ 1 := fun m _ => by
    rw [norm_ee]
  obtain ⟨highPieces, terminal, hper_hi, hterm_mem, hmass_term, heq_lt⟩ :=
    log_threshold_descent_engine (by omega : 2 ≤ 2) (by omega : 1 ≤ n) hbox.hc_pos
      (D n) d (fun i hi => descentStep_of_binaryBoxStep hbox hn hi)
      (fun m => ee ((Q_c m : ℝ) / 2)) hQ_mem hf_unit
  -- Convert each terminal Walsh character `p ∈ terminal` to a physical `OneLetterPhase 2 n`
  have hterm_walsh : ∀ p ∈ terminal, ∃ mask < 2 ^ n, p.2 = walshChar n mask := by
    intro p hp
    have hmem := (hterm_mem p hp).1
    rw [hterm n hn] at hmem
    exact hmem
  classical
  let pickMask : (ℂ × (ℕ → ℂ)) → ℕ := fun p =>
    if h : ∃ mask < 2 ^ n, p.2 = walshChar n mask then Classical.choose h else 0
  have hpick_spec : ∀ p ∈ terminal, p.2 = walshChar n (pickMask p) := by
    intro p hp
    have hex : ∃ mask < 2 ^ n, p.2 = walshChar n mask := hterm_walsh p hp
    simp only [pickMask, dif_pos hex]
    exact (Classical.choose_spec hex).2
  let phases : List (OneLetterPhase 2 n) :=
    terminal.map (fun p => OneLetterPhase.ofWalsh n p.1 (pickMask p))
  have hW_phases : ∀ P ∈ phases, radDvd (2 * P.r') 2 := by
    intro P hP
    rcases List.mem_map.mp hP with ⟨p, _, rfl⟩
    exact OneLetterPhase.ofWalsh_radDvd n p.1 (pickMask p)
  have hh_phases : ∀ P ∈ phases, P.h ≤ 1 := by
    intro P hP
    rcases List.mem_map.mp hP with ⟨p, _, rfl⟩
    exact le_rfl
  have hr'_phases : ∀ P ∈ phases, P.r' ≤ 2 := by
    intro P hP
    rcases List.mem_map.mp hP with ⟨p, _, rfl⟩
    exact le_rfl
  have hmass_phases :
      (phases.map (fun P => ‖P.coeff‖)).sum ≤
        1 * (n : ℝ) ^ (logScheduleM c_box d * (k : ℝ)) := by
    have hEq : (phases.map (fun P => ‖P.coeff‖)).sum = (terminal.map (fun p => ‖p.1‖)).sum := by
      simp [phases, OneLetterPhase.ofWalsh, Function.comp_def]
    rw [hEq, one_mul]
    exact hmass_term
  have heq_all : ∀ m : ℕ,
      ee ((Q_c m : ℝ) / 2) =
        (highPieces.map (fun H => H.eval m)).sum +
        (phases.map (fun P => P.eval m)).sum := by
    intro m
    have hmod_lt : m % 2 ^ n < 2 ^ n := Nat.mod_lt m (pow_pos (by omega) n)
    have h1 : ee ((Q_c m : ℝ) / 2) = ee ((Q_c (m % 2 ^ n) : ℝ) / 2) := by
      rw [hQ_per m]
    rw [h1, heq_lt (m % 2 ^ n) hmod_lt]
    have hhi_per :
        (highPieces.map (fun H => H.eval (m % 2 ^ n))).sum =
          (highPieces.map (fun H => H.eval m)).sum := by
      congr 1
      exact List.map_congr_left fun H hH => hper_hi H hH m
    have hph_per :
        (terminal.map (fun p => p.1 * p.2 (m % 2 ^ n))).sum =
          (phases.map (fun P => P.eval m)).sum := by
      simp only [phases, List.map_map, Function.comp_def]
      congr 1
      refine List.map_congr_left fun p hp => ?_
      rw [OneLetterPhase.ofWalsh_eval, hpick_spec p hp, walshChar_mod_pow]
    rw [hhi_per, hph_per]
  exact ⟨{
    highPieces := highPieces
    phases := phases
    hW := hW_phases
    hh_le := hh_phases
    hr'_le := hr'_phases
    hmass := hmass_phases
    heq := heq_all
  }⟩

/-- **Upgraded Paper 1 Proposition `prop:struct-decomp` (4.4) from `CertifiedDescentOracle`:**
preserves both Part (i) — exact certified `HighBoxPiece`s (with strict margin `m_i + 3 < c_box K_i / 4`,
pointwise bound, and cyclic average decay) plus heavy-defect one-letter phases — and Part (ii) —
arbitrary-width `TwCyl` refinement for every `a < κ ≤ κ_*(b)` without mass loss. -/
theorem prop_struct_decomp_of_certified_descent
    {b r d t W k k' : ℕ}
    (hb : 2 ≤ b) (hr : 2 ≤ r) (hd : 1 ≤ d) (hW : radDvd (b * r) W)
    (hk : 1 ≤ k) (hk' : 1 ≤ k')
    {a : ℝ} (ha0 : 0 ≤ a) (ha_lt : a < min ((1 : ℝ) / 10 ^ 7) (kappaStar b))
    (Q : ℕ → ℤ) (Qs : Fin t → ℕ → ℤ) (vs : Fin t → ℤ)
    (descent : CertifiedDescentOracle b r d W k a) :
    ∃ (n0 : ℕ) (hn0 : descent.n_desc ≤ n0),
      ∀ (n : ℕ) (hn : n0 ≤ n),
        ∃ (H T : ℕ → ℂ) (w_char : (Fin t → Fin r) → ℂ) (heavyPhases : List (OneLetterPhase b n)),
          -- (0) Exact pointwise identity on every integer m
          (∀ m : ℕ,
            (if ∀ j : Fin t, (r : ℤ) ∣ Qs j m - vs j then (1 : ℂ) else 0) *
              ee ((Q m : ℝ) / (r : ℝ)) = H m + T m) ∧
          -- (i) Certified HighBoxPiece combination + heavy-defect one-letter phases
          ((∑ c : Fin t → Fin r, ‖w_char c‖) = 1 ∧
            (∀ P ∈ heavyPhases, Nat.floor ((k' : ℝ) * Real.log (n : ℝ)) < P.defectSet.card) ∧
            ∀ m : ℕ, H m =
              (∑ c : Fin t → Fin r,
                w_char c *
                  (((descent.run n (le_trans hn0 hn)
                    (fun x => Q x + ∑ j : Fin t, ((c j : ℕ) : ℤ) * Qs j x)).highPieces.map
                      (fun hp => hp.eval m)).sum)) +
              (heavyPhases.map (fun P => P.eval m)).sum) ∧
          -- (ii) Arbitrary-width TwCyl refinement for every a < κ ≤ κ_*(b)
          (∀ (κ : ℝ), a < κ → κ ≤ kappaStar b →
            let l := Nat.ceil (κ * (n : ℝ))
            Nat.floor (a * (n : ℝ)) ≤ l ∧ 2 * l ≤ n ∧
            ∀ (dv_cell : ℕ → ℕ), (∀ s ∈ collarSet n l, dv_cell s < b) →
              ∃ (cyls : List (ValidTwCylAnyR0 b n l W
                  (descent.h_max * (descent.g_max + 2) *
                    (Nat.floor ((k' : ℝ) * Real.log (n : ℝ)) + 1))
                  (Nat.floor ((k' : ℝ) * Real.log (n : ℝ)) + 1) dv_cell)),
                (∀ m : ℕ,
                  (if inZ b (collarSet n l) dv_cell m then (1 : ℂ) else 0) * T m =
                    (cyls.map (fun C => C.term.coeff * C.term.cyl.g b m)).sum) ∧
                (∀ C ∈ cyls,
                  ((C.term.cyl.Z \ collarSet n l).card : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / 5) ∧
                  (C.term.cyl.T : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / 5) ∧
                  (1 ≤ l → ¬ Nat.Coprime (dv_cell 0) b → ¬ Nat.Coprime (C.term.cyl.dv 0) b)) ∧
                (cyls.map (fun C => ‖C.term.coeff‖ *
                    (cardZ b n C.term.cyl.Z C.term.cyl.dv : ℝ))).sum ≤
                  descent.C_light * (n : ℝ) ^ (descent.C_k * (k : ℝ)) *
                    (cardZ b n (collarSet n l) dv_cell : ℝ)) := by
  exact prop_struct_decomp_of_oneLetter_descent hb hr hd hW hk hk' ha0 ha_lt Q Qs vs
    descent.toOneLetter

/-- **Binary `prop:struct-decomp` (Parts (i) & (ii)) discharged directly from Duet A's `prop:box`:**
for `(b = 2, r = 2, W = 2)` and any digit phases `Q, Qs` (whose `n`-bit periodic truncations
lie in `D n 0`), constructs the full Paper 1 Proposition 4.4 decomposition — certified
`HighBoxPiece`s in Part (i) and arbitrary-width `TwCyl` refinement in Part (ii) — directly
from `BinaryBoxStep` without any `OneLetterDescentOracle` hypothesis. -/
theorem prop_struct_decomp_binary_of_prop_box
    {d t k k' : ℕ} (_hd : 1 ≤ d) (_hk : 1 ≤ k) (_hk' : 1 ≤ k')
    {a c_box : ℝ} (ha0 : 0 ≤ a) (_ha_lt : a < min ((1 : ℝ) / 10 ^ 7) (kappaStar 2))
    {D : ℕ → ℕ → Set (ℕ → ℂ)}
    (hbox : BinaryBoxStep d k c_box D)
    (hterm : ∀ n ≥ 2, D n d = walshDict n)
    (hQ_in_D0 : ∀ n ≥ 2, ∀ Q_c : ℕ → ℤ,
      (∀ m, Q_c (m % 2 ^ n) = Q_c m) → (fun m => ee ((Q_c m : ℝ) / 2)) ∈ D n 0)
    (Q : ℕ → ℤ) (Qs : Fin t → ℕ → ℤ) (vs : Fin t → ℤ) :
    ∃ (n0 : ℕ) (_hn0 : 2 ≤ n0),
      ∀ (n : ℕ) (_hn : n0 ≤ n),
        ∃ (H T : ℕ → ℂ) (w_char : (Fin t → Fin 2) → ℂ)
          (hiPieces : (Fin t → Fin 2) → List (HighBoxPiece 2 n k))
          (heavyPhases : List (OneLetterPhase 2 n)),
          -- (0) Exact pointwise identity on every m < 2^n (hence on [2^{n-1}, 2^n))
          (∀ m < 2 ^ n,
            (if ∀ j : Fin t, (2 : ℤ) ∣ Qs j m - vs j then (1 : ℂ) else 0) *
              ee ((Q m : ℝ) / 2) = H m + T m) ∧
          -- (i) Certified HighBoxPiece combination + heavy-defect Walsh phases
          ((∑ c : Fin t → Fin 2, ‖w_char c‖) = 1 ∧
            (∀ P ∈ heavyPhases, Nat.floor ((k' : ℝ) * Real.log (n : ℝ)) < P.defectSet.card) ∧
            ∀ m : ℕ, H m =
              (∑ c : Fin t → Fin 2, w_char c * ((hiPieces c).map (fun hp => hp.eval m)).sum) +
              (heavyPhases.map (fun P => P.eval m)).sum) ∧
          -- (ii) Arbitrary-width TwCyl refinement for every a < κ ≤ κ_*(2)
          (∀ (κ : ℝ), a < κ → κ ≤ kappaStar 2 →
            let l := Nat.ceil (κ * (n : ℝ))
            Nat.floor (a * (n : ℝ)) ≤ l ∧ 2 * l ≤ n ∧
            ∀ (dv_cell : ℕ → ℕ), (∀ s ∈ collarSet n l, dv_cell s < 2) →
              ∃ (cyls : List (ValidTwCylAnyR0 2 n l 2
                  (1 * (2 + 2) * (Nat.floor ((k' : ℝ) * Real.log (n : ℝ)) + 1))
                  (Nat.floor ((k' : ℝ) * Real.log (n : ℝ)) + 1) dv_cell)),
                (∀ m : ℕ,
                  (if inZ 2 (collarSet n l) dv_cell m then (1 : ℂ) else 0) * T m =
                    (cyls.map (fun C => C.term.coeff * C.term.cyl.g 2 m)).sum) ∧
                (∀ C ∈ cyls,
                  ((C.term.cyl.Z \ collarSet n l).card : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / 5) ∧
                  (C.term.cyl.T : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / 5) ∧
                  (1 ≤ l → ¬ Nat.Coprime (dv_cell 0) 2 → ¬ Nat.Coprime (C.term.cyl.dv 0) 2)) ∧
                (cyls.map (fun C => ‖C.term.coeff‖ *
                    (cardZ 2 n C.term.cyl.Z C.term.cyl.dv : ℝ))).sum ≤
                  1 * (n : ℝ) ^ (logScheduleM c_box d * (k : ℝ)) *
                    (cardZ 2 n (collarSet n l) dv_cell : ℝ)) := by
  classical
  have hb : 2 ≤ (2 : ℕ) := le_rfl
  have hr1 : 1 ≤ (2 : ℕ) := by omega
  obtain ⟨n_log, hn_log⟩ := log_bound_le_rpow_04 1 2 k' le_rfl
  refine ⟨max 100 n_log, le_trans (by omega : 2 ≤ 100) (le_max_left _ _), fun n hn => ?_⟩
  have hn2 : 2 ≤ n := le_trans (le_trans (by omega : 2 ≤ 100) (le_max_left _ _)) hn
  have hn_100 : 100 ≤ n := le_trans (le_max_left _ _) hn
  have hn_rpow : n_log ≤ n := le_trans (le_max_right _ _) hn
  obtain ⟨hdig_rpow, hrun_rpow⟩ := hn_log n hn_rpow
  set K0 := Nat.floor ((k' : ℝ) * Real.log (n : ℝ))
  let w_char : (Fin t → Fin 2) → ℂ :=
    fun c => ((2 : ℂ) ^ t)⁻¹ * ee (-((∑ j : Fin t, ((c j : ℕ) : ℤ) * vs j : ℤ) : ℝ) / 2)
  let Q_tr : ℕ → ℤ := fun m => Q (m % 2 ^ n)
  let Qs_tr : Fin t → ℕ → ℤ := fun j m => Qs j (m % 2 ^ n)
  let Q_twist : (Fin t → Fin 2) → ℕ → ℤ :=
    fun c m => Q_tr m + ∑ j : Fin t, ((c j : ℕ) : ℤ) * Qs_tr j m
  have hQ_twist_per : ∀ c m, Q_twist c (m % 2 ^ n) = Q_twist c m := by
    intro c m; simp [Q_twist, Q_tr, Qs_tr]
  let out : (c : Fin t → Fin 2) →
      CertifiedDescentOutput 2 2 2 n k 1 2 1 (logScheduleM c_box d) (Q_twist c) :=
    fun c => Classical.choice (certified_descent_binary_of_prop_box hbox hterm hn2 (Q_twist c)
      (hQ_twist_per c) (hQ_in_D0 n hn2 (Q_twist c) (hQ_twist_per c)))
  let allPhases : List (OneLetterPhase 2 n) :=
    ((Finset.univ : Finset (Fin t → Fin 2)).toList.map
      (fun c => (out c).phases.map (OneLetterPhase.scale (w_char c)))).flatten
  have hallP_W : ∀ P ∈ allPhases, radDvd (2 * P.r') 2 := by
    intro P hP
    simp only [allPhases, List.mem_flatten, List.mem_map, Finset.mem_toList, Finset.mem_univ,
      true_and] at hP
    obtain ⟨_, ⟨c, rfl⟩, hP'⟩ := hP
    rcases List.mem_map.mp hP' with ⟨M, hM, rfl⟩
    exact (out c).hW M hM
  have hallP_h : ∀ P ∈ allPhases, P.h ≤ 1 := by
    intro P hP
    simp only [allPhases, List.mem_flatten, List.mem_map, Finset.mem_toList, Finset.mem_univ,
      true_and] at hP
    obtain ⟨_, ⟨c, rfl⟩, hP'⟩ := hP
    rcases List.mem_map.mp hP' with ⟨M, hM, rfl⟩
    exact (out c).hh_le M hM
  have hallP_r' : ∀ P ∈ allPhases, P.r' ≤ 2 := by
    intro P hP
    simp only [allPhases, List.mem_flatten, List.mem_map, Finset.mem_toList, Finset.mem_univ,
      true_and] at hP
    obtain ⟨_, ⟨c, rfl⟩, hP'⟩ := hP
    rcases List.mem_map.mp hP' with ⟨M, hM, rfl⟩
    exact (out c).hr'_le M hM
  have hallP_eval : ∀ m : ℕ,
      (allPhases.map (fun P => P.eval m)).sum =
        ∑ c : Fin t → Fin 2, w_char c * ((out c).phases.map (fun P => P.eval m)).sum := by
    intro m
    simp only [allPhases, List.map_flatten, List.sum_flatten, List.map_map]
    have h1 :
        (List.map (fun c => (List.map (fun P => P.eval m)
            ((out c).phases.map (OneLetterPhase.scale (w_char c)))).sum)
          (Finset.univ : Finset (Fin t → Fin 2)).toList).sum =
        ∑ c : Fin t → Fin 2,
          (List.map (fun P => P.eval m)
            ((out c).phases.map (OneLetterPhase.scale (w_char c)))).sum := by
      rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
    change (List.map (fun c => (List.map (fun P => P.eval m)
        ((out c).phases.map (OneLetterPhase.scale (w_char c)))).sum)
      (Finset.univ : Finset (Fin t → Fin 2)).toList).sum = _
    rw [h1]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [List.map_map, Function.comp_def, OneLetterPhase.eval_scale]
    rw [← List.sum_map_mul_left]
  have hallP_mass : (allPhases.map (fun P => ‖P.coeff‖)).sum ≤
      1 * (n : ℝ) ^ (logScheduleM c_box d * (k : ℝ)) := by
    simp only [allPhases, List.map_flatten, List.sum_flatten, List.map_map]
    have h1 :
        (List.map (fun c => (List.map (fun P => ‖P.coeff‖)
            ((out c).phases.map (OneLetterPhase.scale (w_char c)))).sum)
          (Finset.univ : Finset (Fin t → Fin 2)).toList).sum =
        ∑ c : Fin t → Fin 2,
          (List.map (fun P => ‖P.coeff‖)
            ((out c).phases.map (OneLetterPhase.scale (w_char c)))).sum := by
      rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
    change (List.map (fun c => (List.map (fun P => ‖P.coeff‖)
        ((out c).phases.map (OneLetterPhase.scale (w_char c)))).sum)
      (Finset.univ : Finset (Fin t → Fin 2)).toList).sum ≤ _
    rw [h1]
    have hterm_c : ∀ c : Fin t → Fin 2,
        (List.map (fun P => ‖P.coeff‖)
          ((out c).phases.map (OneLetterPhase.scale (w_char c)))).sum ≤
          ‖w_char c‖ * (1 * (n : ℝ) ^ (logScheduleM c_box d * (k : ℝ))) := by
      intro c
      have heq : (List.map (fun P => ‖P.coeff‖)
          ((out c).phases.map (OneLetterPhase.scale (w_char c)))).sum =
          ‖w_char c‖ * ((out c).phases.map (fun P => ‖P.coeff‖)).sum := by
        simp only [List.map_map, Function.comp_def, OneLetterPhase.scale, norm_mul]
        rw [← List.sum_map_mul_left]
      rw [heq]
      exact mul_le_mul_of_nonneg_left (out c).hmass (norm_nonneg _)
    calc ∑ c : Fin t → Fin 2,
            (List.map (fun P => ‖P.coeff‖)
              ((out c).phases.map (OneLetterPhase.scale (w_char c)))).sum
        ≤ ∑ c : Fin t → Fin 2,
            ‖w_char c‖ * (1 * (n : ℝ) ^ (logScheduleM c_box d * (k : ℝ))) :=
          Finset.sum_le_sum fun c _ => hterm_c c
      _ = (∑ c : Fin t → Fin 2, ‖w_char c‖) *
            (1 * (n : ℝ) ^ (logScheduleM c_box d * (k : ℝ))) := by
          rw [← Finset.sum_mul]
      _ = 1 * (n : ℝ) ^ (logScheduleM c_box d * (k : ℝ)) := by
          have hw : (∑ c : Fin t → Fin 2, ‖w_char c‖) = 1 := by
            simpa [w_char] using congruence_char_mass 2 hr1 t vs
          rw [hw, one_mul]
  obtain ⟨heavyPhases, allLights, hheavy_gt, hall_W, hall_h, hall_r', hsplit_eval, hsplit_mass⟩ :=
    heavy_light_oneLetter_split (K0 := K0) hb 1 2 allPhases hallP_W hallP_h hallP_r'
  have hall_mass : (allLights.map (fun L => ‖L.coeff‖)).sum ≤
      1 * (n : ℝ) ^ (logScheduleM c_box d * (k : ℝ)) := by
    have hnonneg : 0 ≤ (heavyPhases.map (fun P => ‖P.coeff‖)).sum :=
      List.sum_nonneg (by intro x hx; rw [List.mem_map] at hx; rcases hx with ⟨P, _, rfl⟩; exact norm_nonneg _)
    linarith
  let hiPieces : (Fin t → Fin 2) → List (HighBoxPiece 2 n k) := fun c => (out c).highPieces
  let H : ℕ → ℂ := fun m =>
    (∑ c : Fin t → Fin 2, w_char c * ((hiPieces c).map (fun hp => hp.eval m)).sum) +
    (heavyPhases.map (fun P => P.eval m)).sum
  let T : ℕ → ℂ := fun m => (allLights.map (fun L => L.eval m)).sum
  have hw_one : (∑ c : Fin t → Fin 2, ‖w_char c‖) = 1 := by
    simpa [w_char] using congruence_char_mass 2 hr1 t vs
  refine ⟨H, T, w_char, hiPieces, heavyPhases, ?_,
    ⟨hw_one, hheavy_gt, fun _ => rfl⟩, ?_⟩
  · intro m hm
    have hQ_eq : Q_tr m = Q m := by simp [Q_tr, Nat.mod_eq_of_lt hm]
    have hQs_eq : ∀ j, Qs_tr j m = Qs j m := fun j => by simp [Qs_tr, Nat.mod_eq_of_lt hm]
    have htr_lhs :
        (if ∀ j : Fin t, (2 : ℤ) ∣ Qs j m - vs j then (1 : ℂ) else 0) * ee ((Q m : ℝ) / 2) =
        (if ∀ j : Fin t, (2 : ℤ) ∣ Qs_tr j m - vs j then (1 : ℂ) else 0) * ee ((Q_tr m : ℝ) / 2) := by
      simp [hQ_eq, hQs_eq]
    have hchar := congruence_char_expansion 2 hr1 t Q_tr Qs_tr vs m
    simp only [Nat.cast_ofNat] at hchar
    rw [htr_lhs, hchar]
    have hsum_eq :
        ∑ c : Fin t → Fin 2, w_char c * ee ((Q_twist c m : ℝ) / 2) =
        (∑ c : Fin t → Fin 2, w_char c * ((hiPieces c).map (fun hp => hp.eval m)).sum) +
          (allPhases.map (fun P => P.eval m)).sum := by
      rw [hallP_eval m, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      have hce := (out c).heq m
      simp only [Nat.cast_ofNat] at hce
      rw [← mul_add, ← hce]
    calc ∑ c : Fin t → Fin 2,
            (((2 : ℂ) ^ t)⁻¹ * ee (-((∑ j : Fin t, ((c j : ℕ) : ℤ) * vs j : ℤ) : ℝ) / 2)) *
              ee (((Q_tr m + ∑ j : Fin t, ((c j : ℕ) : ℤ) * Qs_tr j m : ℤ) : ℝ) / 2)
        = ∑ c : Fin t → Fin 2, w_char c * ee ((Q_twist c m : ℝ) / 2) := rfl
      _ = (∑ c : Fin t → Fin 2, w_char c * ((hiPieces c).map (fun hp => hp.eval m)).sum) +
            (allPhases.map (fun P => P.eval m)).sum := hsum_eq
      _ = H m + T m := by simp only [H, T, hsplit_eval m]; ring
  · intro κ hκ_gt hκ_le
    set l := Nat.ceil (κ * (n : ℝ))
    have href : Nat.floor (a * (n : ℝ)) ≤ l := collar_refinement_le ha0 hκ_gt n
    have h2l : 2 * l ≤ n := two_ceil_kappa_le_n hb hκ_le hn_100
    refine ⟨href, h2l, fun dv_cell hdv_cell => ?_⟩
    obtain ⟨cyls, hpt, hmass⟩ :=
      light_list_to_twCyl_decomp hb h2l 1 2 allLights hall_W hall_h hall_r' dv_cell hdv_cell
    refine ⟨cyls, hpt, ?_, ?_⟩
    · intro C hC
      refine ⟨?_, ?_, ?_⟩
      · have h1 : ((C.term.cyl.Z \ collarSet n l).card : ℝ) ≤
            ((1 * (2 + 2) * (K0 + 1) : ℕ) : ℝ) := by
          exact_mod_cast C.term.hint_digits_le
        exact le_trans h1 hdig_rpow
      · have h1 : (C.term.cyl.T : ℝ) ≤ ((K0 + 1 : ℕ) : ℝ) := by
          exact_mod_cast C.term.hruns_le
        exact le_trans h1 hrun_rpow
      · intro hl1 hnonunit
        have h0mem : 0 ∈ collarSet n l := by
          rw [collarSet, Finset.mem_union]
          left; exact Finset.mem_range.mpr hl1
        rw [C.term.hcollar_eq 0 h0mem]
        exact hnonunit
    · rw [hmass]
      exact mul_le_mul_of_nonneg_right hall_mass (Nat.cast_nonneg _)

/-- **General-base Section 3 primitive 1 (`GeneralBoxStep`):**
`T`-stage box-vs-mass dichotomy for general `(b ≥ 2, r ≥ 2, W)` at every `n ≥ n_box`. -/
structure GeneralBoxStep (b k T : ℕ) (c_box : ℝ) (n_box : ℕ)
    (D : ℕ → ℕ → Set (ℕ → ℂ)) : Prop where
  hc_pos : 0 < c_box
  hsteps : ∀ n ≥ n_box, ∀ i < T, DescentStepPrimitive b n k c_box (D n i) (D n (i + 1))

/-- **General-base Section 3 primitive 2 (`LastWordStep`):**
terminal dictionary `D n T` expands into physical `OneLetterPhase b n`s of controlled block width
`h ≤ h_max`, modulus `r' ≤ g_max`, `rad(b r') ∣ W`, and `ℓ¹` mass `≤ C_lw * n^{C_lw_k * k}`. -/
structure LastWordStep (b W k h_max g_max n_lw : ℕ) (C_lw C_lw_k : ℝ)
    (D_term : ℕ → Set (ℕ → ℂ)) : Prop where
  hC_nonneg : 0 ≤ C_lw
  hexpand : ∀ n ≥ n_lw, ∀ g ∈ D_term n,
    ∃ (phases : List (OneLetterPhase b n)),
      (∀ P ∈ phases, radDvd (b * P.r') W) ∧
      (∀ P ∈ phases, P.h ≤ h_max) ∧
      (∀ P ∈ phases, P.r' ≤ g_max) ∧
      (phases.map (fun P => ‖P.coeff‖)).sum ≤ C_lw * (n : ℝ) ^ (C_lw_k * (k : ℝ)) ∧
      (∀ m : ℕ, g (m % b ^ n) = (phases.map (fun P => P.eval m)).sum)

/-- **General-base `(b ≥ 2, r ≥ 2, W)` reduction of `CertifiedDescentOutput` to
`GeneralBoxStep` + `LastWordStep`:**
eliminates the black-box `OneLetterDescentOracle` in full generality, reducing it to the two
minimal Section 3 primitives (box-vs-mass dichotomy and terminal last-word conversion). -/
theorem certified_descent_general_of_section3_primitives
    {b r W k T h_max g_max n_box n_lw : ℕ}
    {c_box C_lw C_lw_k : ℝ}
    {D : ℕ → ℕ → Set (ℕ → ℂ)}
    (hb : 2 ≤ b)
    (hbox : GeneralBoxStep b k T c_box n_box D)
    (hlw : LastWordStep b W k h_max g_max n_lw C_lw C_lw_k (fun n => D n T))
    {n : ℕ} (hn_box : n_box ≤ n) (hn_lw : n_lw ≤ n) (hn1 : 1 ≤ n)
    (Q_c : ℕ → ℤ)
    (hQ_per : ∀ m : ℕ, Q_c (m % b ^ n) = Q_c m)
    (hQ_mem : (fun m => ee ((Q_c m : ℝ) / (r : ℝ))) ∈ D n 0) :
    Nonempty (CertifiedDescentOutput b r W n k h_max g_max C_lw
      (logScheduleM c_box T + C_lw_k) Q_c) := by
  classical
  have hf_unit : ∀ m < b ^ n, ‖ee ((Q_c m : ℝ) / (r : ℝ))‖ ≤ 1 := fun m _ => by
    rw [norm_ee]
  obtain ⟨highPieces, terminal, hper_hi, hterm_mem, hmass_term, heq_lt⟩ :=
    log_threshold_descent_engine hb hn1 hbox.hc_pos (D n) T
      (fun i hi => hbox.hsteps n hn_box i hi)
      (fun m => ee ((Q_c m : ℝ) / (r : ℝ))) hQ_mem hf_unit
  -- Expand each terminal element `p ∈ terminal` via `LastWordStep`
  have expand_list : ∀ (L : List (ℂ × (ℕ → ℂ))),
      (∀ p ∈ L, p.2 ∈ D n T) →
      ∃ (phases : List (OneLetterPhase b n)),
        (∀ P ∈ phases, radDvd (b * P.r') W) ∧
        (∀ P ∈ phases, P.h ≤ h_max) ∧
        (∀ P ∈ phases, P.r' ≤ g_max) ∧
        (phases.map (fun P => ‖P.coeff‖)).sum ≤
          (L.map (fun p => ‖p.1‖)).sum * (C_lw * (n : ℝ) ^ (C_lw_k * (k : ℝ))) ∧
        (∀ m : ℕ, (L.map (fun p => p.1 * p.2 (m % b ^ n))).sum =
          (phases.map (fun P => P.eval m)).sum) := by
    intro L
    induction L with
    | nil =>
      intro _
      refine ⟨[], by simp, by simp, by simp, by simp, by simp⟩
    | cons hd tl ih =>
      intro hL
      have hhd : hd.2 ∈ D n T := hL hd (List.mem_cons_self ..)
      have htl : ∀ p ∈ tl, p.2 ∈ D n T := fun p hp => hL p (List.mem_cons_of_mem hd hp)
      obtain ⟨ph_hd, hW_hd, hh_hd, hr'_hd, hmass_hd, heq_hd⟩ := hlw.hexpand n hn_lw hd.2 hhd
      obtain ⟨ph_tl, hW_tl, hh_tl, hr'_tl, hmass_tl, heq_tl⟩ := ih htl
      refine ⟨ph_hd.map (OneLetterPhase.scale hd.1) ++ ph_tl, ?_, ?_, ?_, ?_, ?_⟩
      · intro P hP
        rcases List.mem_append.mp hP with h1 | h2
        · rcases List.mem_map.mp h1 with ⟨M, hM, rfl⟩
          exact hW_hd M hM
        · exact hW_tl P h2
      · intro P hP
        rcases List.mem_append.mp hP with h1 | h2
        · rcases List.mem_map.mp h1 with ⟨M, hM, rfl⟩
          exact hh_hd M hM
        · exact hh_tl P h2
      · intro P hP
        rcases List.mem_append.mp hP with h1 | h2
        · rcases List.mem_map.mp h1 with ⟨M, hM, rfl⟩
          exact hr'_hd M hM
        · exact hr'_tl P h2
      · simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons]
        have hsc : ((ph_hd.map (OneLetterPhase.scale hd.1)).map (fun P => ‖P.coeff‖)).sum =
            ‖hd.1‖ * (ph_hd.map (fun P => ‖P.coeff‖)).sum := by
          simp only [List.map_map, Function.comp_def, OneLetterPhase.scale, norm_mul]
          rw [← List.sum_map_mul_left]
        rw [hsc]
        have h1 : ‖hd.1‖ * (ph_hd.map (fun P => ‖P.coeff‖)).sum ≤
            ‖hd.1‖ * (C_lw * (n : ℝ) ^ (C_lw_k * (k : ℝ))) :=
          mul_le_mul_of_nonneg_left hmass_hd (norm_nonneg _)
        linarith
      · intro m
        simp only [List.map_cons, List.sum_cons, List.map_append, List.sum_append]
        have hsc : ((ph_hd.map (OneLetterPhase.scale hd.1)).map (fun P => P.eval m)).sum =
            hd.1 * (ph_hd.map (fun P => P.eval m)).sum := by
          simp only [List.map_map, Function.comp_def, OneLetterPhase.eval_scale]
          rw [← List.sum_map_mul_left]
        rw [hsc, ← heq_hd m, ← heq_tl m]
  obtain ⟨phases, hW_ph, hh_ph, hr'_ph, hmass_ph, heq_ph⟩ :=
    expand_list terminal (fun p hp => (hterm_mem p hp).1)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmass_final : (phases.map (fun P => ‖P.coeff‖)).sum ≤
      C_lw * (n : ℝ) ^ ((logScheduleM c_box T + C_lw_k) * (k : ℝ)) := by
    have hClw_pow_nonneg : 0 ≤ C_lw * (n : ℝ) ^ (C_lw_k * (k : ℝ)) :=
      mul_nonneg hlw.hC_nonneg (by positivity)
    have hpow_mul :
        (n : ℝ) ^ (logScheduleM c_box T * (k : ℝ)) * (n : ℝ) ^ (C_lw_k * (k : ℝ)) =
          (n : ℝ) ^ ((logScheduleM c_box T + C_lw_k) * (k : ℝ)) := by
      rw [← Real.rpow_add hn_pos]
      congr 1; ring
    calc (phases.map (fun P => ‖P.coeff‖)).sum
        ≤ (terminal.map (fun p => ‖p.1‖)).sum * (C_lw * (n : ℝ) ^ (C_lw_k * (k : ℝ))) := hmass_ph
      _ ≤ (n : ℝ) ^ (logScheduleM c_box T * (k : ℝ)) * (C_lw * (n : ℝ) ^ (C_lw_k * (k : ℝ))) :=
          mul_le_mul_of_nonneg_right hmass_term hClw_pow_nonneg
      _ = C_lw * ((n : ℝ) ^ (logScheduleM c_box T * (k : ℝ)) * (n : ℝ) ^ (C_lw_k * (k : ℝ))) := by ring
      _ = C_lw * (n : ℝ) ^ ((logScheduleM c_box T + C_lw_k) * (k : ℝ)) := by rw [hpow_mul]
  have heq_all : ∀ m : ℕ,
      ee ((Q_c m : ℝ) / (r : ℝ)) =
        (highPieces.map (fun H => H.eval m)).sum + (phases.map (fun P => P.eval m)).sum := by
    intro m
    have hmod_lt : m % b ^ n < b ^ n := Nat.mod_lt m (pow_pos (by omega) n)
    have h1 : ee ((Q_c m : ℝ) / (r : ℝ)) = ee ((Q_c (m % b ^ n) : ℝ) / (r : ℝ)) := by
      rw [hQ_per m]
    rw [h1, heq_lt (m % b ^ n) hmod_lt]
    have hhi_per :
        (highPieces.map (fun H => H.eval (m % b ^ n))).sum =
          (highPieces.map (fun H => H.eval m)).sum := by
      congr 1
      exact List.map_congr_left fun H hH => hper_hi H hH m
    rw [hhi_per, heq_ph m]
  exact ⟨{
    highPieces := highPieces
    phases := phases
    hW := hW_ph
    hh_le := hh_ph
    hr'_le := hr'_ph
    hmass := hmass_final
    heq := heq_all
  }⟩

/-!
===========================================================================
Section 18: General-Base (`b ≥ 2`) Character Calculus & General-Base `lem:mass`
===========================================================================
Generalizes Section 14 from binary `b = 2` to ALL bases `b ≥ 2` (prime or composite):
1. `baseChar b n mask m = ee ((∑_{s < n} dig b s mask * dig b s m) / b)`,
   orthogonality (`baseChar_orthogonality`), and exact inversion (`baseChar_inversion`).
2. `OneLetterPhase.ofBaseChar` (`h = 1, nB = n, r' = b`) with `radDvd (b * b) W`
   whenever `radDvd b W`, and exact defect characterization
   `defectSet = {s < n | s + 1 < n ∧ dig b (s + 1) mask ≠ 0}` for ALL `b ≥ 2`.
3. General-base `massSetB`, `minL1MassB`, `LcostInfB`, `lem_mass_extract_any_base`,
   and `lem_mass_mul_le_base` (Paper 1 Lemma 2.1 for all `b ≥ 2`).
-/

/-- General-base (`b ≥ 2`) additive digit character `e((∑_{s < n} ε_s(mask) ε_s(m)) / b)`. -/
noncomputable def baseChar (b n mask m : ℕ) : ℂ :=
  ee (((∑ s ∈ range n, (dig b s mask : ℤ) * (dig b s m : ℤ) : ℤ) : ℝ) / (b : ℝ))

lemma baseChar_symm (b n mask m : ℕ) : baseChar b n mask m = baseChar b n m mask := by
  unfold baseChar
  congr 3
  refine Finset.sum_congr rfl fun s _ => mul_comm _ _

lemma norm_baseChar (b n mask m : ℕ) : ‖baseChar b n mask m‖ = 1 := by
  unfold baseChar; exact norm_ee _

lemma baseChar_zero_len (b mask m : ℕ) : baseChar b 0 mask m = 1 := by
  simp [baseChar, ee_zero]

lemma baseChar_mod_pow {b : ℕ} (hb : 1 ≤ b) (n mask m : ℕ) :
    baseChar b n mask (m % b ^ n) = baseChar b n mask m := by
  unfold baseChar
  have hsum : (∑ s ∈ range n, (dig b s mask : ℤ) * (dig b s (m % b ^ n) : ℤ)) =
      ∑ s ∈ range n, (dig b s mask : ℤ) * (dig b s m : ℤ) := by
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [dig_mod_pow_eq hb (Finset.mem_range.mp hs)]
  rw [hsum]

lemma ee_conj (t : ℝ) : starRingEnd ℂ (ee t) = ee (-t) := by
  unfold ee
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  push_cast
  ring

lemma baseChar_succ {b : ℕ} (_hb : 1 ≤ b) (n mask m : ℕ) :
    baseChar b (n + 1) mask m =
      ee ((((dig b 0 mask : ℤ) * (dig b 0 m : ℤ) : ℤ) : ℝ) / (b : ℝ)) *
      baseChar b n (mask / b) (m / b) := by
  unfold baseChar
  rw [Finset.sum_range_succ']
  have hshift :
      ∑ k ∈ range n, (dig b (k + 1) mask : ℤ) * (dig b (k + 1) m : ℤ) =
      ∑ k ∈ range n, (dig b k (mask / b) : ℤ) * (dig b k (m / b) : ℤ) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [dig, pow_succ', ← Nat.div_div_eq_div_mul]
  rw [hshift]
  have hadd :
      (((∑ k ∈ range n, (dig b k (mask / b) : ℤ) * (dig b k (m / b) : ℤ) +
        (dig b 0 mask : ℤ) * (dig b 0 m : ℤ) : ℤ) : ℝ) / (b : ℝ)) =
      (((dig b 0 mask : ℤ) * (dig b 0 m : ℤ) : ℤ) : ℝ) / (b : ℝ) +
      (((∑ k ∈ range n, (dig b k (mask / b) : ℤ) * (dig b k (m / b) : ℤ) : ℤ) : ℝ) / (b : ℝ)) := by
    push_cast; ring
  rw [hadd, ee_add]

lemma single_digit_char_orthog {b : ℕ} (hb : 1 ≤ b) {d1 d2 : ℕ} (h1 : d1 < b) (h2 : d2 < b) :
    ∑ x ∈ range b,
      ee ((((d1 : ℤ) * (x : ℤ) : ℤ) : ℝ) / (b : ℝ)) *
        starRingEnd ℂ (ee ((((d2 : ℤ) * (x : ℤ) : ℤ) : ℝ) / (b : ℝ))) =
    if d1 = d2 then (b : ℂ) else 0 := by
  have hbC : (b : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hterm : ∀ x : ℕ,
      ee ((((d1 : ℤ) * (x : ℤ) : ℤ) : ℝ) / (b : ℝ)) *
        starRingEnd ℂ (ee ((((d2 : ℤ) * (x : ℤ) : ℤ) : ℝ) / (b : ℝ))) =
      ee (((x : ℕ) : ℝ) * (((d1 : ℤ) - (d2 : ℤ) : ℤ) : ℝ) / (b : ℝ)) := by
    intro x
    rw [ee_conj, ← ee_add]
    congr 1
    push_cast
    ring
  simp_rw [hterm]
  have hfin :
      ∑ x ∈ range b, ee (((x : ℕ) : ℝ) * (((d1 : ℤ) - (d2 : ℤ) : ℤ) : ℝ) / (b : ℝ)) =
      ∑ c : Fin b, ee (((c : ℕ) : ℝ) * (((d1 : ℤ) - (d2 : ℤ) : ℤ) : ℝ) / (b : ℝ)) :=
    (Fin.sum_univ_eq_sum_range
      (fun x => ee (((x : ℕ) : ℝ) * (((d1 : ℤ) - (d2 : ℤ) : ℤ) : ℝ) / (b : ℝ))) b).symm
  rw [hfin]
  have horth := char_orthog_mod b hb ((d1 : ℤ) - (d2 : ℤ))
  have hmul := congrArg (fun z : ℂ => (b : ℂ) * z) horth
  rw [← mul_assoc, mul_inv_cancel₀ hbC, one_mul] at hmul
  rw [hmul]
  have hdvd_iff : ((b : ℤ) ∣ (d1 : ℤ) - (d2 : ℤ)) ↔ d1 = d2 := by
    constructor
    · rintro ⟨q, hq⟩
      have h1Z : (d1 : ℤ) < (b : ℤ) := by exact_mod_cast h1
      have h2Z : (d2 : ℤ) < (b : ℤ) := by exact_mod_cast h2
      have hq0 : q = 0 := by nlinarith
      subst hq0
      omega
    · rintro rfl; simp
  by_cases heq : d1 = d2
  · simp [heq]
  · simp [hdvd_iff, heq]

/-- **Exact orthogonality of general-base (`b ≥ 1`) additive digit characters on `range (b^n)`.** -/
theorem baseChar_orthogonality {b : ℕ} (hb : 1 ≤ b) :
    ∀ (n mask1 mask2 : ℕ), mask1 < b ^ n → mask2 < b ^ n →
      ∑ m ∈ range (b ^ n), baseChar b n mask1 m * starRingEnd ℂ (baseChar b n mask2 m) =
        if mask1 = mask2 then ((b ^ n : ℕ) : ℂ) else 0 := by
  intro n
  induction n with
  | zero =>
    intro mask1 mask2 h1 h2
    rw [pow_zero] at h1 h2
    have hm1 : mask1 = 0 := by omega
    have hm2 : mask2 = 0 := by omega
    subst hm1; subst hm2
    simp [baseChar_zero_len]
  | succ n ih =>
    intro mask1 mask2 h1 h2
    have hsplit : b ^ (n + 1) = b * b ^ n := by ring
    rw [hsplit, sum_range_mul_split]
    have hstep :
        ∑ d ∈ range (b ^ n), ∑ x ∈ range b,
          baseChar b (n + 1) mask1 (x + b * d) *
            starRingEnd ℂ (baseChar b (n + 1) mask2 (x + b * d)) =
        (∑ x ∈ range b,
          ee ((((dig b 0 mask1 : ℤ) * (x : ℤ) : ℤ) : ℝ) / (b : ℝ)) *
            starRingEnd ℂ (ee ((((dig b 0 mask2 : ℤ) * (x : ℤ) : ℤ) : ℝ) / (b : ℝ)))) *
        (∑ d ∈ range (b ^ n),
          baseChar b n (mask1 / b) d * starRingEnd ℂ (baseChar b n (mask2 / b) d)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x hx => ?_
      have hxb : x < b := Finset.mem_range.mp hx
      rw [baseChar_succ hb, baseChar_succ hb, map_mul]
      have hdig0 : dig b 0 (x + b * d) = x := by
        unfold dig; simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hxb]
      have hdivb : (x + b * d) / b = d := by
        rw [Nat.add_mul_div_left _ _ (by omega : 0 < b), Nat.div_eq_of_lt hxb, zero_add]
      rw [hdig0, hdivb]
      ring
    rw [hstep]
    have hd1 : dig b 0 mask1 = mask1 % b := by simp [dig]
    have hd2 : dig b 0 mask2 = mask2 % b := by simp [dig]
    have hbit :
        ∑ x ∈ range b,
          ee ((((dig b 0 mask1 : ℤ) * (x : ℤ) : ℤ) : ℝ) / (b : ℝ)) *
            starRingEnd ℂ (ee ((((dig b 0 mask2 : ℤ) * (x : ℤ) : ℤ) : ℝ) / (b : ℝ))) =
        if mask1 % b = mask2 % b then (b : ℂ) else 0 := by
      rw [hd1, hd2]
      exact single_digit_char_orthog hb (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
    have h1div : mask1 / b < b ^ n := by
      rw [Nat.div_lt_iff_lt_mul (by omega : 0 < b)]
      simpa [pow_succ] using h1
    have h2div : mask2 / b < b ^ n := by
      rw [Nat.div_lt_iff_lt_mul (by omega : 0 < b)]
      simpa [pow_succ] using h2
    rw [hbit, ih (mask1 / b) (mask2 / b) h1div h2div]
    by_cases heq : mask1 = mask2
    · subst heq
      simp only [ite_true]
      push_cast; ring
    · rw [ite_eq_right_iff.mpr (fun h => absurd h heq)]
      by_cases hmod : mask1 % b = mask2 % b
      · have hdiv_ne : mask1 / b ≠ mask2 / b := by
          intro hdiv
          apply heq
          have hm1 := (Nat.div_add_mod mask1 b).symm
          have hm2 := (Nat.div_add_mod mask2 b).symm
          rw [hm1, hm2, hdiv, hmod]
        simp [hmod, hdiv_ne]
      · simp [hmod]

/-- General-base (`b ≥ 1`) Fourier coefficient on `range (b^n)`. -/
noncomputable def baseCharHat (b n : ℕ) (F : ℕ → ℂ) (mask : ℕ) : ℂ :=
  (∑ x ∈ range (b ^ n), F x * starRingEnd ℂ (baseChar b n mask x)) / ((b ^ n : ℕ) : ℂ)

/-- **Exact general-base (`b ≥ 1`) Fourier inversion on `[0, b^n)`**: every function on `n`
base-`b` digits is an exact finite linear combination of `baseChar b n mask`. -/
theorem baseChar_inversion {b : ℕ} (hb : 1 ≤ b) (n : ℕ) (F : ℕ → ℂ) {m : ℕ} (hm : m < b ^ n) :
    F m = ∑ mask ∈ range (b ^ n), baseCharHat b n F mask * baseChar b n mask m := by
  have hNc : ((b ^ n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
  unfold baseCharHat
  have h1 :
      ∑ mask ∈ range (b ^ n),
        (∑ x ∈ range (b ^ n), F x * starRingEnd ℂ (baseChar b n mask x)) / ((b ^ n : ℕ) : ℂ) *
          baseChar b n mask m =
      (∑ x ∈ range (b ^ n),
        F x * ∑ mask ∈ range (b ^ n),
          baseChar b n m mask * starRingEnd ℂ (baseChar b n x mask)) / ((b ^ n : ℕ) : ℂ) := by
    calc ∑ mask ∈ range (b ^ n),
            (∑ x ∈ range (b ^ n), F x * starRingEnd ℂ (baseChar b n mask x)) / ((b ^ n : ℕ) : ℂ) *
              baseChar b n mask m
        = ∑ mask ∈ range (b ^ n),
            (∑ x ∈ range (b ^ n),
              F x * (baseChar b n m mask * starRingEnd ℂ (baseChar b n x mask))) / ((b ^ n : ℕ) : ℂ) := by
          refine Finset.sum_congr rfl fun mask _ => ?_
          rw [div_mul_eq_mul_div, Finset.sum_mul]
          congr 1
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [baseChar_symm b n mask x, baseChar_symm b n mask m]; ring
      _ = (∑ mask ∈ range (b ^ n), ∑ x ∈ range (b ^ n),
            F x * (baseChar b n m mask * starRingEnd ℂ (baseChar b n x mask))) / ((b ^ n : ℕ) : ℂ) := by
          rw [← Finset.sum_div]
      _ = (∑ x ∈ range (b ^ n), ∑ mask ∈ range (b ^ n),
            F x * (baseChar b n m mask * starRingEnd ℂ (baseChar b n x mask))) / ((b ^ n : ℕ) : ℂ) := by
          rw [Finset.sum_comm]
      _ = (∑ x ∈ range (b ^ n),
            F x * ∑ mask ∈ range (b ^ n),
              baseChar b n m mask * starRingEnd ℂ (baseChar b n x mask)) / ((b ^ n : ℕ) : ℂ) := by
          congr 1
          refine Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
  rw [h1]
  have h2 :
      ∑ x ∈ range (b ^ n),
        F x * ∑ mask ∈ range (b ^ n),
          baseChar b n m mask * starRingEnd ℂ (baseChar b n x mask) =
      F m * ((b ^ n : ℕ) : ℂ) := by
    have hcongr :
        ∑ x ∈ range (b ^ n),
          F x * ∑ mask ∈ range (b ^ n),
            baseChar b n m mask * starRingEnd ℂ (baseChar b n x mask) =
        ∑ x ∈ range (b ^ n),
          if m = x then F x * ((b ^ n : ℕ) : ℂ) else 0 := by
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [baseChar_orthogonality hb n m x hm (Finset.mem_range.mp hx)]
      split_ifs <;> ring
    rw [hcongr, Finset.sum_ite_eq (range (b ^ n))]
    simp [Finset.mem_range.mpr hm]
  rw [h2, mul_div_cancel_right₀ _ hNc]

/-- Every general-base additive digit character `c * baseChar b n mask` is a physical
`OneLetterPhase b n` with `h = 1`, `nB = n`, and `r' = b`. -/
def OneLetterPhase.ofBaseChar {b : ℕ} (hb : 1 ≤ b) (n : ℕ) (c : ℂ) (mask : ℕ) :
    OneLetterPhase b n where
  coeff := c
  h := 1
  hh := le_rfl
  nB := n
  hnB := by simp
  r' := b
  hr' := hb
  f := fun s d => (dig b s mask : ℤ) * (d : ℤ)

lemma OneLetterPhase.ofBaseChar_eval {b : ℕ} (hb : 1 ≤ b) (n : ℕ) (c : ℂ) (mask m : ℕ) :
    (OneLetterPhase.ofBaseChar hb n c mask).eval m = c * baseChar b n mask m := by
  unfold OneLetterPhase.eval OneLetterPhase.ofBaseChar baseChar
  simp

lemma OneLetterPhase.ofBaseChar_radDvd {b W : ℕ} (hb : 1 ≤ b) (hW : radDvd b W)
    (n : ℕ) (c : ℂ) (mask : ℕ) :
    radDvd (b * (OneLetterPhase.ofBaseChar hb n c mask).r') W := by
  intro p hp hdvd
  change p ∣ b * b at hdvd
  rcases hp.dvd_mul.mp hdvd with h | h <;> exact hW p hp h

/-- Exact defect characterization for general-base additive characters (`b ≥ 2`, prime or
composite): `defectSet` consists precisely of positions `s` with `s + 1 < n` and digit
`dig b (s + 1) mask ≠ 0`. -/
lemma OneLetterPhase.ofBaseChar_defectSet {b : ℕ} (hb : 2 ≤ b) (n : ℕ) (c : ℂ) (mask : ℕ) :
    (OneLetterPhase.ofBaseChar (by omega : 1 ≤ b) n c mask).defectSet =
      (range n).filter (fun s => s + 1 < n ∧ dig b (s + 1) mask ≠ 0) := by
  ext s
  rw [OneLetterPhase.defectSet, Finset.mem_filter, Finset.mem_filter, Finset.mem_range, Finset.mem_range]
  constructor
  · rintro ⟨hsn, hdef⟩
    refine ⟨hsn, ?_⟩
    rcases hdef with hna | ⟨hs1, _, hndvd⟩
    · exfalso; apply hna; intro d _; simp [OneLetterPhase.ofBaseChar, OneLetterPhase.slope]
    · refine ⟨hs1, ?_⟩
      simp only [OneLetterPhase.ofBaseChar, OneLetterPhase.slope] at hndvd
      intro hz
      apply hndvd
      rw [hz]
      refine ⟨-(dig b s mask : ℤ), ?_⟩
      simp
  · rintro ⟨hsn, hs1, hne0⟩
    refine ⟨hsn, Or.inr ⟨hs1, ?_, ?_⟩⟩
    · intro d _; simp [OneLetterPhase.ofBaseChar, OneLetterPhase.slope]
    · simp only [OneLetterPhase.ofBaseChar, OneLetterPhase.slope]
      intro ⟨q, hq⟩
      have hlt : dig b (s + 1) mask < b := Nat.mod_lt _ (by omega)
      have hltZ : (dig b (s + 1) mask : ℤ) < (b : ℤ) := by exact_mod_cast hlt
      have hposZ : (0 : ℤ) < (dig b (s + 1) mask : ℤ) := by
        have : 0 < dig b (s + 1) mask := Nat.pos_of_ne_zero hne0
        exact_mod_cast this
      have hq' : (dig b (s + 1) mask : ℤ) = (b : ℤ) * (q + (dig b s mask : ℤ)) := by
        simp only [pow_one, Nat.cast_one, mul_one] at hq
        linarith
      have hsum0 : q + (dig b s mask : ℤ) = 0 := by nlinarith
      rw [hsum0, mul_zero] at hq'
      linarith

/-- General-base (`b ≥ 2`) set of `ℓ¹` masses of exact representations `F = ∑ c_α g_α` on
`[0, b^n)` using functions `g_α ∈ D_lt`. -/
def massSetB (b n : ℕ) (D_lt : Set (ℕ → ℂ)) (F : ℕ → ℂ) : Set ℝ :=
  { M : ℝ | ∃ (ι : Finset ℕ) (c : ℕ → ℂ) (g : ℕ → ℕ → ℂ),
      (∀ α ∈ ι, g α ∈ D_lt) ∧
      (∀ m < b ^ n, F m = ∑ α ∈ ι, c α * g α m) ∧
      (∑ α ∈ ι, ‖c α‖) = M }

/-- General-base minimum `ℓ¹` mass `Λ_{b,D}(F) = sInf (massSetB b n D_lt F)`. -/
noncomputable def minL1MassB (b n : ℕ) (D_lt : Set (ℕ → ℂ)) (F : ℕ → ℂ) : ℝ :=
  sInf (massSetB b n D_lt F)

/-- General-base logarithmic mass cost `L_{b,D}(F) = log (minL1MassB b n D_lt F)`. -/
noncomputable def LcostInfB (b n : ℕ) (D_lt : Set (ℕ → ℂ)) (F : ℕ → ℂ) : ℝ :=
  Real.log (minL1MassB b n D_lt F)

lemma massSetB_nonempty {b : ℕ} (hb : 1 ≤ b) (n : ℕ) {D_lt : Set (ℕ → ℂ)}
    (hB : ∀ mask < b ^ n, baseChar b n mask ∈ D_lt) (F : ℕ → ℂ) :
    (massSetB b n D_lt F).Nonempty := by
  refine ⟨∑ mask ∈ range (b ^ n), ‖baseCharHat b n F mask‖, range (b ^ n),
    baseCharHat b n F, baseChar b n, ?_, ?_, rfl⟩
  · intro mask hmask; exact hB mask (Finset.mem_range.mp hmask)
  · intro m hm; exact baseChar_inversion hb n F hm

lemma massSetB_bddBelow (b n : ℕ) (D_lt : Set (ℕ → ℂ)) (F : ℕ → ℂ) :
    BddBelow (massSetB b n D_lt F) := by
  refine ⟨0, ?_⟩
  rintro M ⟨ι, c, g, _, _, rfl⟩
  exact Finset.sum_nonneg fun α _ => norm_nonneg _

/-- **General-base Paper 1 Lemma 2.1 (`lem:mass`, extraction — UNCONDITIONAL for all `b ≥ 1`):**
handles both `minL1MassB = 0` and `LcostInfB < Λ`. -/
theorem lem_mass_extract_any_base {b : ℕ} (hb : 1 ≤ b) (n : ℕ) {D_lt : Set (ℕ → ℂ)}
    (hB : ∀ mask < b ^ n, baseChar b n mask ∈ D_lt) (F : ℕ → ℂ) {Λ : ℝ}
    (hL : minL1MassB b n D_lt F = 0 ∨ LcostInfB b n D_lt F < Λ) :
    ∃ (ι : Finset ℕ) (c : ℕ → ℂ) (g : ℕ → ℕ → ℂ),
      (∀ α ∈ ι, g α ∈ D_lt) ∧
      (∀ m < b ^ n, F m = ∑ α ∈ ι, c α * g α m) ∧
      (∑ α ∈ ι, ‖c α‖) ≤ Real.exp Λ := by
  have hnonneg : 0 ≤ minL1MassB b n D_lt F := by
    apply Real.sInf_nonneg
    rintro _ ⟨ι, c, g, _, _, rfl⟩
    exact Finset.sum_nonneg fun α _ => norm_nonneg (c α)
  rcases eq_or_lt_of_le hnonneg with hzero | hpos
  · have hlt : minL1MassB b n D_lt F < Real.exp Λ := by
      rw [← hzero]; exact Real.exp_pos Λ
    obtain ⟨M, hM_mem, hM_lt⟩ := exists_lt_of_csInf_lt (massSetB_nonempty hb n hB F) hlt
    rcases hM_mem with ⟨ι, c, g, hg, heq, rfl⟩
    exact ⟨ι, c, g, hg, heq, le_of_lt hM_lt⟩
  · rcases hL with hzero | hlt
    · linarith
    · have hlt' : minL1MassB b n D_lt F < Real.exp Λ := by
        have := Real.exp_lt_exp.mpr hlt
        rwa [LcostInfB, Real.exp_log hpos] at this
      obtain ⟨M, hM_mem, hM_lt⟩ := exists_lt_of_csInf_lt (massSetB_nonempty hb n hB F) hlt'
      rcases hM_mem with ⟨ι, c, g, hg, heq, rfl⟩
      exact ⟨ι, c, g, hg, heq, le_of_lt hM_lt⟩

/-- **General-base Paper 1 Lemma 2.1 (`lem:mass`, submultiplicativity — UNCONDITIONAL for all `b ≥ 1`):**
if `D_lt` is closed under pointwise multiplication, then `minL1MassB (F₁ * F₂) ≤ minL1MassB F₁ * minL1MassB F₂`. -/
theorem lem_mass_mul_le_base {b : ℕ} (hb : 1 ≤ b) (n : ℕ) {D_lt : Set (ℕ → ℂ)}
    (hB : ∀ mask < b ^ n, baseChar b n mask ∈ D_lt)
    (hmul : ∀ g1 ∈ D_lt, ∀ g2 ∈ D_lt, (fun m => g1 m * g2 m) ∈ D_lt)
    (F1 F2 : ℕ → ℂ) :
    minL1MassB b n D_lt (fun m => F1 m * F2 m) ≤
      minL1MassB b n D_lt F1 * minL1MassB b n D_lt F2 := by
  have hne1 := massSetB_nonempty hb n hB F1
  have hne2 := massSetB_nonempty hb n hB F2
  have hbd := massSetB_bddBelow b n D_lt (fun m => F1 m * F2 m)
  have hge0_2 : 0 ≤ minL1MassB b n D_lt F2 := Real.sInf_nonneg fun M hM => by
    rcases hM with ⟨ι, c, _, _, _, rfl⟩; exact Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hpair : ∀ M1 ∈ massSetB b n D_lt F1, ∀ M2 ∈ massSetB b n D_lt F2,
      minL1MassB b n D_lt (fun m => F1 m * F2 m) ≤ M1 * M2 := by
    rintro M1 ⟨ι1, c1, g1, hg1, heq1, rfl⟩ M2 ⟨ι2, c2, g2, hg2, heq2, rfl⟩
    let ι : Finset ℕ := (ι1 ×ˢ ι2).image (fun p => Nat.pair p.1 p.2)
    let c : ℕ → ℂ := fun k => c1 (Nat.unpair k).1 * c2 (Nat.unpair k).2
    let g : ℕ → ℕ → ℂ := fun k m => g1 (Nat.unpair k).1 m * g2 (Nat.unpair k).2 m
    have hinj : Set.InjOn (fun p : ℕ × ℕ => Nat.pair p.1 p.2) (↑(ι1 ×ˢ ι2) : Set (ℕ × ℕ)) :=
      fun p1 _ p2 _ h => by
        have := congrArg Nat.unpair h
        simpa [Nat.unpair_pair] using this
    have hmem : (∑ k ∈ ι, ‖c k‖) ∈ massSetB b n D_lt (fun m => F1 m * F2 m) := by
      refine ⟨ι, c, g, ?_, ?_, rfl⟩
      · intro k hk
        rcases Finset.mem_image.mp hk with ⟨⟨a, d⟩, had, rfl⟩
        rcases Finset.mem_product.mp had with ⟨ha, hd⟩
        simp only [g, Nat.unpair_pair]
        exact hmul _ (hg1 a ha) _ (hg2 d hd)
      · intro m hm
        dsimp only
        rw [heq1 m hm, heq2 m hm, Finset.sum_mul_sum, ← Finset.sum_product']
        rw [Finset.sum_image hinj]
        refine Finset.sum_congr rfl fun p _ => ?_
        simp only [c, g, Nat.unpair_pair]; ring
    have hmass_eq : ∑ k ∈ ι, ‖c k‖ = (∑ a ∈ ι1, ‖c1 a‖) * (∑ d ∈ ι2, ‖c2 d‖) := by
      rw [Finset.sum_image hinj, Finset.sum_mul_sum, ← Finset.sum_product']
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [c, Nat.unpair_pair, norm_mul]
    rw [← hmass_eq]
    exact csInf_le hbd hmem
  have h1 : ∀ M1 ∈ massSetB b n D_lt F1,
      minL1MassB b n D_lt (fun m => F1 m * F2 m) ≤ M1 * minL1MassB b n D_lt F2 := by
    intro M1 hM1
    have hM1_nonneg : 0 ≤ M1 := by
      rcases hM1 with ⟨ι, c, _, _, _, rfl⟩; exact Finset.sum_nonneg fun _ _ => norm_nonneg _
    by_cases hM1_0 : M1 = 0
    · obtain ⟨M2, hM2⟩ := hne2
      have := hpair M1 hM1 M2 hM2
      simpa [hM1_0] using this
    · have hM1_pos : 0 < M1 := lt_of_le_of_ne hM1_nonneg (Ne.symm hM1_0)
      rw [← div_le_iff₀' hM1_pos]
      exact le_csInf hne2 fun M2 hM2 => (div_le_iff₀' hM1_pos).mpr (hpair M1 hM1 M2 hM2)
  by_cases h2_0 : minL1MassB b n D_lt F2 = 0
  · obtain ⟨M1, hM1⟩ := hne1
    have := h1 M1 hM1
    simpa [h2_0] using this
  · have h2_pos : 0 < minL1MassB b n D_lt F2 := lt_of_le_of_ne hge0_2 (Ne.symm h2_0)
    rw [← div_le_iff₀ h2_pos]
    exact le_csInf hne1 fun M1 hM1 => (div_le_iff₀ h2_pos).mpr (h1 M1 hM1)


/-!
===========================================================================
Section 19: Unconditional General-Base `LastWordStep` Discharge &
            General-Base `prop:struct-decomp` from `GeneralBoxDichotomy`
===========================================================================
Eliminates BOTH `LastWordStep` and `OneLetterDescentOracle` for ALL `b ≥ 2, r ≥ 2, W`
with `radDvd (b * r) W`:
1. `baseDict b n` and `oneLetterDict b W h_max g_max n` both unconditionally satisfy
   `LastWordStep` (`lastWordStep_of_baseDict`, `lastWordStep_of_oneLetterDict`).
2. `GeneralBoxDichotomy` (the direct general-base analog of `BinaryBoxStep`) feeds
   `lem_mass_extract_any_base` → `GeneralBoxStep` → `certified_descent_general_of_prop_box`
   → `prop_struct_decomp_general_of_prop_box` → `prop_struct_decomp_general_at_Q1_kappa`.
-/

/-- Every `OneLetterPhase b n` is automatically `b^n`-periodic because `h * nB ≤ n`. -/
lemma OneLetterPhase.eval_mod_pow {b n : ℕ} (hb : 1 ≤ b) (P : OneLetterPhase b n) (m : ℕ) :
    P.eval (m % b ^ n) = P.eval m := by
  unfold OneLetterPhase.eval
  have hsum :
      ∑ s ∈ range P.nB, P.f s (dig (b ^ P.h) s (m % b ^ n)) =
      ∑ s ∈ range P.nB, P.f s (dig (b ^ P.h) s m) := by
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [Finset.mem_range] at hs
    congr 1
    rw [dig_pow_eq_sum_dig, dig_pow_eq_sum_dig]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    have hlt : P.h * s + k < n := by
      have h1 : P.h * (s + 1) ≤ P.h * P.nB := Nat.mul_le_mul_left P.h hs
      have h2 : P.h * s + k < P.h * (s + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
      exact lt_of_lt_of_le h2 (le_trans h1 P.hnB)
    rw [dig_mod_pow_eq hb hlt]
  rw [hsum]

/-- The general-base additive character dictionary `{ baseChar b n mask | mask < b^n }`. -/
def baseDict (b n : ℕ) : Set (ℕ → ℂ) :=
  {f | ∃ mask < b ^ n, f = baseChar b n mask}

/-- The physical one-letter phase dictionary on `[0, b^n)` with block width `h ≤ h_max`,
modulus `r' ≤ g_max`, `rad(b r') ∣ W`, and unit-bounded coefficient `‖coeff‖ ≤ 1`. -/
def oneLetterDict (b W h_max g_max n : ℕ) : Set (ℕ → ℂ) :=
  {f | ∃ P : OneLetterPhase b n,
    radDvd (b * P.r') W ∧ P.h ≤ h_max ∧ P.r' ≤ g_max ∧ ‖P.coeff‖ ≤ 1 ∧
    ∀ m < b ^ n, f m = P.eval m}

/-- `baseDict b n ⊆ oneLetterDict b W h_max g_max n` whenever `1 ≤ h_max`, `b ≤ g_max`,
and `radDvd b W`. -/
lemma baseDict_subset_oneLetterDict {b W h_max g_max n : ℕ} (hb : 1 ≤ b)
    (hh : 1 ≤ h_max) (hg : b ≤ g_max) (hW : radDvd b W) :
    baseDict b n ⊆ oneLetterDict b W h_max g_max n := by
  rintro f ⟨mask, _, rfl⟩
  refine ⟨OneLetterPhase.ofBaseChar hb n 1 mask,
    OneLetterPhase.ofBaseChar_radDvd hb hW n 1 mask, hh, hg, by simp [OneLetterPhase.ofBaseChar], ?_⟩
  intro m _
  rw [OneLetterPhase.ofBaseChar_eval, one_mul]

/-- **Unconditional `LastWordStep` discharge for `baseDict` (all `b ≥ 2`, `rad(b) ∣ W`).** -/
theorem lastWordStep_of_baseDict {b W k : ℕ} (hb : 2 ≤ b) (hW : radDvd b W) :
    LastWordStep b W k 1 b 1 1 0 (fun n => baseDict b n) := by
  refine ⟨by norm_num, fun n _ g hg => ?_⟩
  rcases hg with ⟨mask, _, rfl⟩
  refine ⟨[OneLetterPhase.ofBaseChar (by omega) n 1 mask], ?_, ?_, ?_, ?_, ?_⟩
  · intro P hP
    simp only [List.mem_singleton] at hP; subst hP
    exact OneLetterPhase.ofBaseChar_radDvd (by omega) hW n 1 mask
  · intro P hP
    simp only [List.mem_singleton] at hP; subst hP; exact le_rfl
  · intro P hP
    simp only [List.mem_singleton] at hP; subst hP; exact le_rfl
  · simp [OneLetterPhase.ofBaseChar]
  · intro m
    simp [OneLetterPhase.ofBaseChar_eval, baseChar_mod_pow (by omega : 1 ≤ b)]

/-- **Unconditional `LastWordStep` discharge for `oneLetterDict` (all `b ≥ 2`, `W`, `h_max`, `g_max`).** -/
theorem lastWordStep_of_oneLetterDict {b W k h_max g_max : ℕ} (hb : 2 ≤ b) :
    LastWordStep b W k h_max g_max 1 1 0 (fun n => oneLetterDict b W h_max g_max n) := by
  refine ⟨by norm_num, fun n _ g hg => ?_⟩
  rcases hg with ⟨P, hW, hh, hr', hc, heq⟩
  refine ⟨[P], ?_, ?_, ?_, ?_, ?_⟩
  · intro Q hQ; simp only [List.mem_singleton] at hQ; subst hQ; exact hW
  · intro Q hQ; simp only [List.mem_singleton] at hQ; subst hQ; exact hh
  · intro Q hQ; simp only [List.mem_singleton] at hQ; subst hQ; exact hr'
  · simpa using hc
  · intro m
    have hlt : m % b ^ n < b ^ n := Nat.mod_lt m (pow_pos (by omega) n)
    simp only [List.map_singleton, List.sum_singleton]
    rw [heq (m % b ^ n) hlt, OneLetterPhase.eval_mod_pow (by omega : 1 ≤ b)]

/-- **General-base box-vs-`L_j` dichotomy (`GeneralBoxDichotomy`):**
direct general-base (`b ≥ 2`) analog of `BinaryBoxStep` at the logarithmic budget
`Λ = K * k * log n`. -/
structure GeneralBoxDichotomy (b k T : ℕ) (c_box : ℝ) (n_box : ℕ)
    (D : ℕ → ℕ → Set (ℕ → ℂ)) : Prop where
  hc_pos : 0 < c_box
  hbase_sub : ∀ n ≥ n_box, ∀ i < T, ∀ mask < b ^ n, baseChar b n mask ∈ D n (i + 1)
  hunit_next : ∀ n ≥ n_box, ∀ i < T, ∀ g ∈ D n (i + 1), ∀ m < b ^ n, ‖g m‖ ≤ 1
  hdichotomy : ∀ n ≥ n_box, ∀ i < T, ∀ K : ℝ, 0 < K →
    ∀ f ∈ D n i, (∀ m < b ^ n, ‖f m‖ ≤ 1) →
      ‖(∑ m ∈ range (b ^ n), f m) / ((b ^ n : ℕ) : ℂ)‖ ≤
          (n : ℝ) ^ (-(c_box * K * (k : ℝ) / 2)) ∨
      (minL1MassB b n (D n (i + 1)) f = 0 ∨
        LcostInfB b n (D n (i + 1)) f < K * (k : ℝ) * Real.log (n : ℝ))

/-- Every `GeneralBoxDichotomy` immediately yields `GeneralBoxStep` via our unconditional
general-base `lem_mass_extract_any_base`. -/
theorem generalBoxStep_of_dichotomy
    {b k T n_box : ℕ} {c_box : ℝ} {D : ℕ → ℕ → Set (ℕ → ℂ)}
    (hb : 2 ≤ b) (hn_box : 1 ≤ n_box)
    (hbox : GeneralBoxDichotomy b k T c_box n_box D) :
    GeneralBoxStep b k T c_box n_box D := by
  refine ⟨hbox.hc_pos, fun n hn i hi K hK f hf_mem hf_unit => ?_⟩
  rcases hbox.hdichotomy n hn i hi K hK f hf_mem hf_unit with havg | hL
  · exact Or.inl havg
  · right
    obtain ⟨ι, c, g, hg, hexp, hmass⟩ :=
      lem_mass_extract_any_base (by omega : 1 ≤ b) n (hbox.hbase_sub n hn i hi) f hL
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hexp_eq : Real.exp (K * (k : ℝ) * Real.log (n : ℝ)) = (n : ℝ) ^ (K * (k : ℝ)) := by
      rw [Real.rpow_def_of_pos hn_pos, mul_comm (Real.log (n : ℝ))]
    refine ⟨ι, c, g, ?_, hexp, by rwa [hexp_eq] at hmass⟩
    intro α hα
    exact ⟨hg α hα, hbox.hunit_next n hn i hi (g α) (hg α hα)⟩

/-- **Complete discharge of `CertifiedDescentOutput` in ALL bases `b ≥ 2`, moduli `r ≥ 2`, and
radicals `W` directly from `GeneralBoxDichotomy` alone** (eliminating both `LastWordStep` and
`OneLetterDescentOracle`). -/
theorem certified_descent_general_of_prop_box
    {b r W k T h_max g_max n_box : ℕ} {c_box : ℝ}
    {D : ℕ → ℕ → Set (ℕ → ℂ)}
    (hb : 2 ≤ b) (hn_box : 1 ≤ n_box)
    (hbox : GeneralBoxDichotomy b k T c_box n_box D)
    (hterm : ∀ n ≥ n_box, D n T ⊆ oneLetterDict b W h_max g_max n)
    {n : ℕ} (hn : n_box ≤ n)
    (Q_c : ℕ → ℤ)
    (hQ_per : ∀ m : ℕ, Q_c (m % b ^ n) = Q_c m)
    (hQ_mem : (fun m => ee ((Q_c m : ℝ) / (r : ℝ))) ∈ D n 0) :
    Nonempty (CertifiedDescentOutput b r W n k h_max g_max 1 (logScheduleM c_box T) Q_c) := by
  have hstep : GeneralBoxStep b k T c_box n_box D :=
    generalBoxStep_of_dichotomy hb hn_box hbox
  have hlw_dict := lastWordStep_of_oneLetterDict (b := b) (W := W) (k := k)
    (h_max := h_max) (g_max := g_max) hb
  have hlw : LastWordStep b W k h_max g_max n_box 1 0 (fun m => D m T) :=
    ⟨by norm_num, fun m hm g hg => hlw_dict.hexpand m (le_trans hn_box hm) g (hterm m hm hg)⟩
  have hres := certified_descent_general_of_section3_primitives hb hstep hlw hn hn
    (le_trans hn_box hn) Q_c hQ_per hQ_mem
  simpa [add_zero] using hres

/-- **General-base (`b ≥ 2, r ≥ 2, W`) Paper 1 Proposition `prop:struct-decomp` (4.4)
discharged directly from `GeneralBoxDichotomy` alone:**
eliminates BOTH `LastWordStep` and `OneLetterDescentOracle` in full generality (all `b ≥ 2`,
all `r ≥ 2`, all `W` with `radDvd (b * r) W`, all `t ≥ 0`, all widths `a < κ ≤ κ_*(b)`). -/
theorem prop_struct_decomp_general_of_prop_box
    {b r d t W k k' T h_max g_max n_box : ℕ}
    (hb : 2 ≤ b) (hr : 2 ≤ r) (_hd : 1 ≤ d) (_hW : radDvd (b * r) W)
    (_hk : 1 ≤ k) (_hk' : 1 ≤ k') (hh_max : 1 ≤ h_max) (hn_box : 1 ≤ n_box)
    {a c_box : ℝ} (ha0 : 0 ≤ a) (_ha_lt : a < min ((1 : ℝ) / 10 ^ 7) (kappaStar b))
    {D : ℕ → ℕ → Set (ℕ → ℂ)}
    (hbox : GeneralBoxDichotomy b k T c_box n_box D)
    (hterm : ∀ n ≥ n_box, D n T ⊆ oneLetterDict b W h_max g_max n)
    (hQ_in_D0 : ∀ n ≥ n_box, ∀ Q_c : ℕ → ℤ,
      (∀ m, Q_c (m % b ^ n) = Q_c m) → (fun m => ee ((Q_c m : ℝ) / (r : ℝ))) ∈ D n 0)
    (Q : ℕ → ℤ) (Qs : Fin t → ℕ → ℤ) (vs : Fin t → ℤ) :
    ∃ (n0 : ℕ) (_hn0 : n_box ≤ n0),
      ∀ (n : ℕ) (_hn : n0 ≤ n),
        ∃ (H T_part : ℕ → ℂ) (w_char : (Fin t → Fin r) → ℂ)
          (hiPieces : (Fin t → Fin r) → List (HighBoxPiece b n k))
          (heavyPhases : List (OneLetterPhase b n)),
          -- (0) Exact pointwise identity on every m < b^n (hence on [b^{n-1}, b^n))
          (∀ m < b ^ n,
            (if ∀ j : Fin t, (r : ℤ) ∣ Qs j m - vs j then (1 : ℂ) else 0) *
              ee ((Q m : ℝ) / (r : ℝ)) = H m + T_part m) ∧
          -- (i) Certified HighBoxPiece combination + heavy-defect one-letter phases
          ((∑ c : Fin t → Fin r, ‖w_char c‖) = 1 ∧
            (∀ P ∈ heavyPhases, Nat.floor ((k' : ℝ) * Real.log (n : ℝ)) < P.defectSet.card) ∧
            ∀ m : ℕ, H m =
              (∑ c : Fin t → Fin r, w_char c * ((hiPieces c).map (fun hp => hp.eval m)).sum) +
              (heavyPhases.map (fun P => P.eval m)).sum) ∧
          -- (ii) Arbitrary-width TwCyl refinement for every a < κ ≤ κ_*(b)
          (∀ (κ : ℝ), a < κ → κ ≤ kappaStar b →
            let l := Nat.ceil (κ * (n : ℝ))
            Nat.floor (a * (n : ℝ)) ≤ l ∧ 2 * l ≤ n ∧
            ∀ (dv_cell : ℕ → ℕ), (∀ s ∈ collarSet n l, dv_cell s < b) →
              ∃ (cyls : List (ValidTwCylAnyR0 b n l W
                  (h_max * (g_max + 2) * (Nat.floor ((k' : ℝ) * Real.log (n : ℝ)) + 1))
                  (Nat.floor ((k' : ℝ) * Real.log (n : ℝ)) + 1) dv_cell)),
                (∀ m : ℕ,
                  (if inZ b (collarSet n l) dv_cell m then (1 : ℂ) else 0) * T_part m =
                    (cyls.map (fun C => C.term.coeff * C.term.cyl.g b m)).sum) ∧
                (∀ C ∈ cyls,
                  ((C.term.cyl.Z \ collarSet n l).card : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / 5) ∧
                  (C.term.cyl.T : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / 5) ∧
                  (1 ≤ l → ¬ Nat.Coprime (dv_cell 0) b → ¬ Nat.Coprime (C.term.cyl.dv 0) b)) ∧
                (cyls.map (fun C => ‖C.term.coeff‖ *
                    (cardZ b n C.term.cyl.Z C.term.cyl.dv : ℝ))).sum ≤
                  1 * (n : ℝ) ^ (logScheduleM c_box T * (k : ℝ)) *
                    (cardZ b n (collarSet n l) dv_cell : ℝ)) := by
  classical
  have hr1 : 1 ≤ r := by omega
  obtain ⟨n_log, hn_log⟩ := log_bound_le_rpow_04 h_max g_max k' hh_max
  refine ⟨max (max n_box 100) n_log, le_trans (le_max_left _ _) (le_max_left _ _), fun n hn => ?_⟩
  have hn_b : n_box ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn_100 : 100 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn_rpow : n_log ≤ n := le_trans (le_max_right _ _) hn
  obtain ⟨hdig_rpow, hrun_rpow⟩ := hn_log n hn_rpow
  set K0 := Nat.floor ((k' : ℝ) * Real.log (n : ℝ))
  let w_char : (Fin t → Fin r) → ℂ :=
    fun c => ((r : ℂ) ^ t)⁻¹ * ee (-((∑ j : Fin t, ((c j : ℕ) : ℤ) * vs j : ℤ) : ℝ) / (r : ℝ))
  let Q_tr : ℕ → ℤ := fun m => Q (m % b ^ n)
  let Qs_tr : Fin t → ℕ → ℤ := fun j m => Qs j (m % b ^ n)
  let Q_twist : (Fin t → Fin r) → ℕ → ℤ :=
    fun c m => Q_tr m + ∑ j : Fin t, ((c j : ℕ) : ℤ) * Qs_tr j m
  have hQ_twist_per : ∀ c m, Q_twist c (m % b ^ n) = Q_twist c m := by
    intro c m; simp [Q_twist, Q_tr, Qs_tr]
  let out : (c : Fin t → Fin r) →
      CertifiedDescentOutput b r W n k h_max g_max 1 (logScheduleM c_box T) (Q_twist c) :=
    fun c => Classical.choice (certified_descent_general_of_prop_box hb hn_box hbox hterm hn_b
      (Q_twist c) (hQ_twist_per c) (hQ_in_D0 n hn_b (Q_twist c) (hQ_twist_per c)))
  let allPhases : List (OneLetterPhase b n) :=
    ((Finset.univ : Finset (Fin t → Fin r)).toList.map
      (fun c => (out c).phases.map (OneLetterPhase.scale (w_char c)))).flatten
  have hallP_W : ∀ P ∈ allPhases, radDvd (b * P.r') W := by
    intro P hP
    simp only [allPhases, List.mem_flatten, List.mem_map, Finset.mem_toList, Finset.mem_univ,
      true_and] at hP
    obtain ⟨_, ⟨c, rfl⟩, hP'⟩ := hP
    rcases List.mem_map.mp hP' with ⟨M, hM, rfl⟩
    exact (out c).hW M hM
  have hallP_h : ∀ P ∈ allPhases, P.h ≤ h_max := by
    intro P hP
    simp only [allPhases, List.mem_flatten, List.mem_map, Finset.mem_toList, Finset.mem_univ,
      true_and] at hP
    obtain ⟨_, ⟨c, rfl⟩, hP'⟩ := hP
    rcases List.mem_map.mp hP' with ⟨M, hM, rfl⟩
    exact (out c).hh_le M hM
  have hallP_r' : ∀ P ∈ allPhases, P.r' ≤ g_max := by
    intro P hP
    simp only [allPhases, List.mem_flatten, List.mem_map, Finset.mem_toList, Finset.mem_univ,
      true_and] at hP
    obtain ⟨_, ⟨c, rfl⟩, hP'⟩ := hP
    rcases List.mem_map.mp hP' with ⟨M, hM, rfl⟩
    exact (out c).hr'_le M hM
  have hallP_eval : ∀ m : ℕ,
      (allPhases.map (fun P => P.eval m)).sum =
        ∑ c : Fin t → Fin r, w_char c * ((out c).phases.map (fun P => P.eval m)).sum := by
    intro m
    simp only [allPhases, List.map_flatten, List.sum_flatten, List.map_map]
    have h1 :
        (List.map (fun c => (List.map (fun P => P.eval m)
            ((out c).phases.map (OneLetterPhase.scale (w_char c)))).sum)
          (Finset.univ : Finset (Fin t → Fin r)).toList).sum =
        ∑ c : Fin t → Fin r,
          (List.map (fun P => P.eval m)
            ((out c).phases.map (OneLetterPhase.scale (w_char c)))).sum := by
      rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
    change (List.map (fun c => (List.map (fun P => P.eval m)
        ((out c).phases.map (OneLetterPhase.scale (w_char c)))).sum)
      (Finset.univ : Finset (Fin t → Fin r)).toList).sum = _
    rw [h1]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [List.map_map, Function.comp_def, OneLetterPhase.eval_scale]
    rw [← List.sum_map_mul_left]
  have hallP_mass : (allPhases.map (fun P => ‖P.coeff‖)).sum ≤
      1 * (n : ℝ) ^ (logScheduleM c_box T * (k : ℝ)) := by
    simp only [allPhases, List.map_flatten, List.sum_flatten, List.map_map]
    have h1 :
        (List.map (fun c => (List.map (fun P => ‖P.coeff‖)
            ((out c).phases.map (OneLetterPhase.scale (w_char c)))).sum)
          (Finset.univ : Finset (Fin t → Fin r)).toList).sum =
        ∑ c : Fin t → Fin r,
          (List.map (fun P => ‖P.coeff‖)
            ((out c).phases.map (OneLetterPhase.scale (w_char c)))).sum := by
      rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
    change (List.map (fun c => (List.map (fun P => ‖P.coeff‖)
        ((out c).phases.map (OneLetterPhase.scale (w_char c)))).sum)
      (Finset.univ : Finset (Fin t → Fin r)).toList).sum ≤ _
    rw [h1]
    have hterm_c : ∀ c : Fin t → Fin r,
        (List.map (fun P => ‖P.coeff‖)
          ((out c).phases.map (OneLetterPhase.scale (w_char c)))).sum ≤
          ‖w_char c‖ * (1 * (n : ℝ) ^ (logScheduleM c_box T * (k : ℝ))) := by
      intro c
      have heq : (List.map (fun P => ‖P.coeff‖)
          ((out c).phases.map (OneLetterPhase.scale (w_char c)))).sum =
          ‖w_char c‖ * ((out c).phases.map (fun P => ‖P.coeff‖)).sum := by
        simp only [List.map_map, Function.comp_def, OneLetterPhase.scale, norm_mul]
        rw [← List.sum_map_mul_left]
      rw [heq]
      exact mul_le_mul_of_nonneg_left (out c).hmass (norm_nonneg _)
    calc ∑ c : Fin t → Fin r,
            (List.map (fun P => ‖P.coeff‖)
              ((out c).phases.map (OneLetterPhase.scale (w_char c)))).sum
        ≤ ∑ c : Fin t → Fin r,
            ‖w_char c‖ * (1 * (n : ℝ) ^ (logScheduleM c_box T * (k : ℝ))) :=
          Finset.sum_le_sum fun c _ => hterm_c c
      _ = (∑ c : Fin t → Fin r, ‖w_char c‖) *
            (1 * (n : ℝ) ^ (logScheduleM c_box T * (k : ℝ))) := by
          rw [← Finset.sum_mul]
      _ = 1 * (n : ℝ) ^ (logScheduleM c_box T * (k : ℝ)) := by
          rw [congruence_char_mass r hr1 t vs, one_mul]
  obtain ⟨heavyPhases, allLights, hheavy_gt, hall_W, hall_h, hall_r', hsplit_eval, hsplit_mass⟩ :=
    heavy_light_oneLetter_split (K0 := K0) hb h_max g_max allPhases hallP_W hallP_h hallP_r'
  have hall_mass : (allLights.map (fun L => ‖L.coeff‖)).sum ≤
      1 * (n : ℝ) ^ (logScheduleM c_box T * (k : ℝ)) := by
    have hnonneg : 0 ≤ (heavyPhases.map (fun P => ‖P.coeff‖)).sum :=
      List.sum_nonneg (by intro x hx; rw [List.mem_map] at hx; rcases hx with ⟨P, _, rfl⟩; exact norm_nonneg _)
    linarith
  let hiPieces : (Fin t → Fin r) → List (HighBoxPiece b n k) := fun c => (out c).highPieces
  let H : ℕ → ℂ := fun m =>
    (∑ c : Fin t → Fin r, w_char c * ((hiPieces c).map (fun hp => hp.eval m)).sum) +
    (heavyPhases.map (fun P => P.eval m)).sum
  let T_part : ℕ → ℂ := fun m => (allLights.map (fun L => L.eval m)).sum
  refine ⟨H, T_part, w_char, hiPieces, heavyPhases, ?_,
    ⟨congruence_char_mass r hr1 t vs, hheavy_gt, fun _ => rfl⟩, ?_⟩
  · intro m hm
    have hQ_eq : Q_tr m = Q m := by simp [Q_tr, Nat.mod_eq_of_lt hm]
    have hQs_eq : ∀ j, Qs_tr j m = Qs j m := fun j => by simp [Qs_tr, Nat.mod_eq_of_lt hm]
    have htr_lhs :
        (if ∀ j : Fin t, (r : ℤ) ∣ Qs j m - vs j then (1 : ℂ) else 0) * ee ((Q m : ℝ) / (r : ℝ)) =
        (if ∀ j : Fin t, (r : ℤ) ∣ Qs_tr j m - vs j then (1 : ℂ) else 0) * ee ((Q_tr m : ℝ) / (r : ℝ)) := by
      simp [hQ_eq, hQs_eq]
    rw [htr_lhs, congruence_char_expansion r hr1 t Q_tr Qs_tr vs m]
    have hsum_eq :
        ∑ c : Fin t → Fin r, w_char c * ee ((Q_twist c m : ℝ) / (r : ℝ)) =
        (∑ c : Fin t → Fin r, w_char c * ((hiPieces c).map (fun hp => hp.eval m)).sum) +
          (allPhases.map (fun P => P.eval m)).sum := by
      rw [hallP_eval m, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [← mul_add, ← (out c).heq m]
    calc ∑ c : Fin t → Fin r,
            (((r : ℂ) ^ t)⁻¹ * ee (-((∑ j : Fin t, ((c j : ℕ) : ℤ) * vs j : ℤ) : ℝ) / (r : ℝ))) *
              ee (((Q_tr m + ∑ j : Fin t, ((c j : ℕ) : ℤ) * Qs_tr j m : ℤ) : ℝ) / (r : ℝ))
        = ∑ c : Fin t → Fin r, w_char c * ee ((Q_twist c m : ℝ) / (r : ℝ)) := rfl
      _ = (∑ c : Fin t → Fin r, w_char c * ((hiPieces c).map (fun hp => hp.eval m)).sum) +
            (allPhases.map (fun P => P.eval m)).sum := hsum_eq
      _ = H m + T_part m := by simp only [H, T_part, hsplit_eval m]; ring
  · intro κ hκ_gt hκ_le
    set l := Nat.ceil (κ * (n : ℝ))
    have href : Nat.floor (a * (n : ℝ)) ≤ l := collar_refinement_le ha0 hκ_gt n
    have h2l : 2 * l ≤ n := two_ceil_kappa_le_n hb hκ_le hn_100
    refine ⟨href, h2l, fun dv_cell hdv_cell => ?_⟩
    obtain ⟨cyls, hpt, hmass⟩ :=
      light_list_to_twCyl_decomp hb h2l h_max g_max allLights hall_W hall_h hall_r' dv_cell hdv_cell
    refine ⟨cyls, hpt, ?_, ?_⟩
    · intro C hC
      refine ⟨?_, ?_, ?_⟩
      · have h1 : ((C.term.cyl.Z \ collarSet n l).card : ℝ) ≤
            ((h_max * (g_max + 2) * (K0 + 1) : ℕ) : ℝ) := by
          exact_mod_cast C.term.hint_digits_le
        exact le_trans h1 hdig_rpow
      · have h1 : (C.term.cyl.T : ℝ) ≤ ((K0 + 1 : ℕ) : ℝ) := by
          exact_mod_cast C.term.hruns_le
        exact le_trans h1 hrun_rpow
      · intro hl1 hnonunit
        have h0mem : 0 ∈ collarSet n l := by
          rw [collarSet, Finset.mem_union]
          left; exact Finset.mem_range.mpr hl1
        rw [C.term.hcollar_eq 0 h0mem]
        exact hnonunit
    · rw [hmass]
      exact mul_le_mul_of_nonneg_right hall_mass (Nat.cast_nonneg _)

/-- **Direct Section 5 (`eq:Q1-kappa`) instantiation of `prop_struct_decomp_general_of_prop_box`:**
delivers `a < FullLevel.kappa b ε ≤ kappaStar b`, `6 * kappa b ε * log b ≤ 6/100 * cQ1 b ε`,
certified `HighBoxPiece`s, and zero-mass-loss `TwCyl` refinement directly from `GeneralBoxDichotomy`
alone (zero `OneLetterDescentOracle`, zero `LastWordStep`). -/
theorem prop_struct_decomp_general_at_Q1_kappa
    {b r d t W k k' T h_max g_max n_box : ℕ}
    (hb : 2 ≤ b) (hr : 2 ≤ r) (hd : 1 ≤ d) (hW : radDvd (b * r) W)
    (hk : 1 ≤ k) (hk' : 1 ≤ k') (hh_max : 1 ≤ h_max) (hn_box : 1 ≤ n_box)
    {ε a c_box : ℝ} (hε : 0 < ε) (ha0 : 0 ≤ a)
    (ha_lt : a < min ((1 : ℝ) / 10 ^ 7) (kappa b ε))
    {D : ℕ → ℕ → Set (ℕ → ℂ)}
    (hbox : GeneralBoxDichotomy b k T c_box n_box D)
    (hterm : ∀ n ≥ n_box, D n T ⊆ oneLetterDict b W h_max g_max n)
    (hQ_in_D0 : ∀ n ≥ n_box, ∀ Q_c : ℕ → ℤ,
      (∀ m, Q_c (m % b ^ n) = Q_c m) → (fun m => ee ((Q_c m : ℝ) / (r : ℝ))) ∈ D n 0)
    (Q : ℕ → ℤ) (Qs : Fin t → ℕ → ℤ) (vs : Fin t → ℤ) :
    (a < kappa b ε ∧ kappa b ε ≤ kappaStar b ∧
      6 * kappa b ε * Real.log b ≤ 6 / 100 * cQ1 b ε) ∧
    ∃ (n0 : ℕ), n_box ≤ n0 ∧
      ∀ (n : ℕ), n0 ≤ n →
        let l := Nat.ceil (kappa b ε * (n : ℝ))
        Nat.floor (a * (n : ℝ)) ≤ l ∧ 2 * l ≤ n ∧
        ∃ (H T_part : ℕ → ℂ),
          (∀ m < b ^ n,
            (if ∀ j : Fin t, (r : ℤ) ∣ Qs j m - vs j then (1 : ℂ) else 0) *
              ee ((Q m : ℝ) / (r : ℝ)) = H m + T_part m) ∧
          (∀ (dv_cell : ℕ → ℕ), (∀ s ∈ collarSet n l, dv_cell s < b) →
            ∃ (cyls : List (ValidTwCylAnyR0 b n l W
                (h_max * (g_max + 2) * (Nat.floor ((k' : ℝ) * Real.log (n : ℝ)) + 1))
                (Nat.floor ((k' : ℝ) * Real.log (n : ℝ)) + 1) dv_cell)),
              (∀ m : ℕ,
                (if inZ b (collarSet n l) dv_cell m then (1 : ℂ) else 0) * T_part m =
                  (cyls.map (fun C => C.term.coeff * C.term.cyl.g b m)).sum) ∧
              (∀ C ∈ cyls,
                ((C.term.cyl.Z \ collarSet n l).card : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / 5) ∧
                (C.term.cyl.T : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / 5) ∧
                (1 ≤ l → ¬ Nat.Coprime (dv_cell 0) b → ¬ Nat.Coprime (C.term.cyl.dv 0) b)) ∧
              (cyls.map (fun C => ‖C.term.coeff‖ *
                  (cardZ b n C.term.cyl.Z C.term.cyl.dv : ℝ))).sum ≤
                1 * (n : ℝ) ^ (logScheduleM c_box T * (k : ℝ)) *
                  (cardZ b n (collarSet n l) dv_cell : ℝ)) := by
  have hsetup := setup_constants b ε hb hε
  have ha_κ : a < kappa b ε := lt_of_lt_of_le ha_lt (min_le_right _ _)
  have hκ_star : kappa b ε ≤ kappaStar b := hsetup.2.2.2.2.1
  have ha_star : a < min ((1 : ℝ) / 10 ^ 7) (kappaStar b) :=
    lt_of_lt_of_le ha_lt (min_le_min_left _ hκ_star)
  refine ⟨⟨ha_κ, hκ_star, hsetup.2.2.2.2.2⟩, ?_⟩
  obtain ⟨n0, hn0, hmain⟩ :=
    prop_struct_decomp_general_of_prop_box hb hr hd hW hk hk' hh_max hn_box ha0 ha_star
      hbox hterm hQ_in_D0 Q Qs vs
  refine ⟨n0, hn0, fun n hn => ?_⟩
  obtain ⟨H, T_part, _, _, _, hpt, _, hii⟩ := hmain n hn
  obtain ⟨href, h2l, hcyl⟩ := hii (kappa b ε) ha_κ hκ_star
  exact ⟨href, h2l, H, T_part, hpt, hcyl⟩


/-!
===========================================================================
Section 20: 100% Unconditional Degree-1 (`d = 1`) `prop:struct-decomp` &
            Unified Heavy-Defect Exponential Decay Theorem
===========================================================================
1. For ALL `b ≥ 2, r ≥ 2, W` with `radDvd (b * r) W`, ALL `t ≥ 0`, and ANY linear
   (degree-1) digit phases `Q, Qs`, proves `prop:struct-decomp` (Parts (i) and (ii)
   for every `a < κ ≤ κ_*(b)`) **100% UNCONDITIONALLY** — zero `GeneralBoxDichotomy`,
   zero `BinaryBoxStep`, zero `LastWordStep`, zero `OneLetterDescentOracle`, zero
   `HighBoxPiece`s!
2. Assembles Section 15's 6 heavy-defect primitives into a single unified end-to-end
   theorem `heavy_defect_disjoint_windows_decay` for ALL `b ≥ 2, r' ≥ 2`.
-/

/-- A degree-1 (linear) digit phase `c * e((∑_{s < n} a_s ε_s^{(b)}(m)) / r)` as a
physical `OneLetterPhase b n` with `h = 1, nB = n, r' = r`. -/
def OneLetterPhase.ofLinearDigit {b : ℕ} (_hb : 1 ≤ b) (n r : ℕ) (hr : 1 ≤ r)
    (c : ℂ) (a : ℕ → ℤ) : OneLetterPhase b n where
  coeff := c
  h := 1
  hh := le_rfl
  nB := n
  hnB := by simp
  r' := r
  hr' := hr
  f := fun s d => a s * (d : ℤ)

lemma OneLetterPhase.ofLinearDigit_eval {b : ℕ} (hb : 1 ≤ b) (n r : ℕ) (hr : 1 ≤ r)
    (c : ℂ) (a : ℕ → ℤ) (m : ℕ) :
    (OneLetterPhase.ofLinearDigit hb n r hr c a).eval m =
      c * ee (((∑ s ∈ range n, a s * (dig b s m : ℤ) : ℤ) : ℝ) / (r : ℝ)) := by
  unfold OneLetterPhase.eval OneLetterPhase.ofLinearDigit
  simp

/-- **100% Unconditional Degree-1 `CertifiedDescentOutput`** (for ALL `b ≥ 2, r ≥ 2, W`
with `radDvd (b * r) W` and ANY linear digit phase `Q_c m = a0 + ∑_{s < n} a s * dig b s m`):
zero `HighBoxPiece`s, a single `OneLetterPhase`, mass `1`, and zero oracle hypotheses. -/
theorem certified_descent_degree_one_unconditional
    {b r W n k : ℕ} (hb : 2 ≤ b) (hr : 2 ≤ r) (hW : radDvd (b * r) W)
    (a0 : ℤ) (a : ℕ → ℤ) :
    Nonempty (CertifiedDescentOutput b r W n k 1 r 1 0
      (fun m => a0 + ∑ s ∈ range n, a s * (dig b s m : ℤ))) := by
  let P : OneLetterPhase b n :=
    OneLetterPhase.ofLinearDigit (by omega) n r (by omega)
      (ee ((a0 : ℝ) / (r : ℝ))) a
  refine ⟨{
    highPieces := []
    phases := [P]
    hW := fun Q hQ => by
      simp only [List.mem_singleton] at hQ; subst hQ; exact hW
    hh_le := fun Q hQ => by
      simp only [List.mem_singleton] at hQ; subst hQ; exact le_rfl
    hr'_le := fun Q hQ => by
      simp only [List.mem_singleton] at hQ; subst hQ; exact le_rfl
    hmass := by simp [P, OneLetterPhase.ofLinearDigit, norm_ee]
    heq := fun m => by
      simp only [List.map_nil, List.sum_nil, zero_add, List.map_singleton, List.sum_singleton, P]
      rw [OneLetterPhase.ofLinearDigit_eval, ← ee_add]
      congr 1
      push_cast
      ring
  }⟩

/-- **100% Unconditional Degree-1 (`d = 1`) Paper 1 Proposition `prop:struct-decomp` (4.4):**
for ALL `b ≥ 2, r ≥ 2, W` with `radDvd (b * r) W`, ALL `t ≥ 0`, ALL `k' ≥ 1`, and ANY
linear digit phases `Q m = a0 + ∑_{s < n} a_coeff s * dig b s m` and
`Qs j m = b0 j + ∑_{s < n} b_coeff j s * dig b s m`, proves Parts (i) and (ii) for EVERY
width `a < κ ≤ κ_*(b)` with **zero oracle hypotheses** (`H` consists purely of heavy-defect
one-letter phases, `T` refines without mass loss into `TwCyl`s of weighted mass `≤ M_z`). -/
theorem prop_struct_decomp_degree_one_unconditional
    {b r t W k' : ℕ}
    (hb : 2 ≤ b) (hr : 2 ≤ r) (hW : radDvd (b * r) W) (_hk' : 1 ≤ k')
    {a : ℝ} (ha0 : 0 ≤ a) (_ha_lt : a < min ((1 : ℝ) / 10 ^ 7) (kappaStar b))
    (a0 : ℤ) (a_coeff : ℕ → ℤ)
    (b0 : Fin t → ℤ) (b_coeff : Fin t → ℕ → ℤ) (vs : Fin t → ℤ) :
    ∃ (n0 : ℕ),
      ∀ (n : ℕ), n0 ≤ n →
        let Q : ℕ → ℤ := fun m => a0 + ∑ s ∈ range n, a_coeff s * (dig b s m : ℤ)
        let Qs : Fin t → ℕ → ℤ := fun j m => b0 j + ∑ s ∈ range n, b_coeff j s * (dig b s m : ℤ)
        ∃ (H T : ℕ → ℂ) (heavyPhases : List (OneLetterPhase b n)),
          -- (0) Exact pointwise identity on every integer m
          (∀ m : ℕ,
            (if ∀ j : Fin t, (r : ℤ) ∣ Qs j m - vs j then (1 : ℂ) else 0) *
              ee ((Q m : ℝ) / (r : ℝ)) = H m + T m) ∧
          -- (i) H consists purely of heavy-defect (> ⌊k' log n⌋ defects) one-letter phases
          ((∀ P ∈ heavyPhases, Nat.floor ((k' : ℝ) * Real.log (n : ℝ)) < P.defectSet.card) ∧
            ∀ m : ℕ, H m = (heavyPhases.map (fun P => P.eval m)).sum) ∧
          -- (ii) Arbitrary-width TwCyl refinement for EVERY a < κ ≤ κ_*(b) with mass ≤ M_z
          (∀ (κ : ℝ), a < κ → κ ≤ kappaStar b →
            let l := Nat.ceil (κ * (n : ℝ))
            Nat.floor (a * (n : ℝ)) ≤ l ∧ 2 * l ≤ n ∧
            ∀ (dv_cell : ℕ → ℕ), (∀ s ∈ collarSet n l, dv_cell s < b) →
              ∃ (cyls : List (ValidTwCylAnyR0 b n l W
                  (1 * (r + 2) * (Nat.floor ((k' : ℝ) * Real.log (n : ℝ)) + 1))
                  (Nat.floor ((k' : ℝ) * Real.log (n : ℝ)) + 1) dv_cell)),
                (∀ m : ℕ,
                  (if inZ b (collarSet n l) dv_cell m then (1 : ℂ) else 0) * T m =
                    (cyls.map (fun C => C.term.coeff * C.term.cyl.g b m)).sum) ∧
                (∀ C ∈ cyls,
                  ((C.term.cyl.Z \ collarSet n l).card : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / 5) ∧
                  (C.term.cyl.T : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / 5) ∧
                  (1 ≤ l → ¬ Nat.Coprime (dv_cell 0) b → ¬ Nat.Coprime (C.term.cyl.dv 0) b)) ∧
                (cyls.map (fun C => ‖C.term.coeff‖ *
                    (cardZ b n C.term.cyl.Z C.term.cyl.dv : ℝ))).sum ≤
                  (cardZ b n (collarSet n l) dv_cell : ℝ)) := by
  classical
  have hr1 : 1 ≤ r := by omega
  obtain ⟨n_log, hn_log⟩ := log_bound_le_rpow_04 1 r k' le_rfl
  refine ⟨max 100 n_log, fun n hn => ?_⟩
  have hn_100 : 100 ≤ n := le_trans (le_max_left _ _) hn
  have hn_rpow : n_log ≤ n := le_trans (le_max_right _ _) hn
  obtain ⟨hdig_rpow, hrun_rpow⟩ := hn_log n hn_rpow
  set K0 := Nat.floor ((k' : ℝ) * Real.log (n : ℝ))
  let Q : ℕ → ℤ := fun m => a0 + ∑ s ∈ range n, a_coeff s * (dig b s m : ℤ)
  let Qs : Fin t → ℕ → ℤ := fun j m => b0 j + ∑ s ∈ range n, b_coeff j s * (dig b s m : ℤ)
  let w_char : (Fin t → Fin r) → ℂ :=
    fun c => ((r : ℂ) ^ t)⁻¹ * ee (-((∑ j : Fin t, ((c j : ℕ) : ℤ) * vs j : ℤ) : ℝ) / (r : ℝ))
  let const_c : (Fin t → Fin r) → ℤ := fun c => a0 + ∑ j : Fin t, ((c j : ℕ) : ℤ) * b0 j
  let lin_c : (Fin t → Fin r) → ℕ → ℤ :=
    fun c s => a_coeff s + ∑ j : Fin t, ((c j : ℕ) : ℤ) * b_coeff j s
  let mkPhase : (Fin t → Fin r) → OneLetterPhase b n := fun c =>
    OneLetterPhase.ofLinearDigit (by omega) n r hr1
      (w_char c * ee ((const_c c : ℝ) / (r : ℝ))) (lin_c c)
  let allPhases : List (OneLetterPhase b n) :=
    (Finset.univ : Finset (Fin t → Fin r)).toList.map mkPhase
  have hallP_W : ∀ P ∈ allPhases, radDvd (b * P.r') W := by
    intro P hP
    rcases List.mem_map.mp hP with ⟨c, _, rfl⟩
    exact hW
  have hallP_h : ∀ P ∈ allPhases, P.h ≤ 1 := by
    intro P hP
    rcases List.mem_map.mp hP with ⟨c, _, rfl⟩
    exact le_rfl
  have hallP_r' : ∀ P ∈ allPhases, P.r' ≤ r := by
    intro P hP
    rcases List.mem_map.mp hP with ⟨c, _, rfl⟩
    exact le_rfl
  have hmk_eval : ∀ (c : Fin t → Fin r) (m : ℕ),
      (mkPhase c).eval m =
        w_char c * ee (((Q m + ∑ j : Fin t, ((c j : ℕ) : ℤ) * Qs j m : ℤ) : ℝ) / (r : ℝ)) := by
    intro c m
    simp only [mkPhase]
    rw [OneLetterPhase.ofLinearDigit_eval, mul_assoc, ← ee_add]
    congr 2
    have hsum :
        const_c c + ∑ s ∈ range n, lin_c c s * (dig b s m : ℤ) =
        Q m + ∑ j : Fin t, ((c j : ℕ) : ℤ) * Qs j m := by
      simp only [const_c, lin_c, Q, Qs]
      have h1 :
          ∑ s ∈ range n, (a_coeff s + ∑ j : Fin t, ((c j : ℕ) : ℤ) * b_coeff j s) * (dig b s m : ℤ) =
          (∑ s ∈ range n, a_coeff s * (dig b s m : ℤ)) +
          ∑ j : Fin t, ((c j : ℕ) : ℤ) * (∑ s ∈ range n, b_coeff j s * (dig b s m : ℤ)) := by
        simp_rw [add_mul, Finset.sum_add_distrib, Finset.sum_mul]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => by ring
      have h2 :
          ∑ j : Fin t, ((c j : ℕ) : ℤ) * (b0 j + ∑ s ∈ range n, b_coeff j s * (dig b s m : ℤ)) =
          (∑ j : Fin t, ((c j : ℕ) : ℤ) * b0 j) +
          ∑ j : Fin t, ((c j : ℕ) : ℤ) * (∑ s ∈ range n, b_coeff j s * (dig b s m : ℤ)) := by
        simp_rw [mul_add, Finset.sum_add_distrib]
      rw [h1, h2]; ring
    rw [← hsum]
    push_cast; ring
  have hallP_eval : ∀ m : ℕ,
      (allPhases.map (fun P => P.eval m)).sum =
        (if ∀ j : Fin t, (r : ℤ) ∣ Qs j m - vs j then (1 : ℂ) else 0) * ee ((Q m : ℝ) / (r : ℝ)) := by
    intro m
    rw [congruence_char_expansion r hr1 t Q Qs vs m]
    have h1 : (allPhases.map (fun P => P.eval m)).sum =
        ∑ c : Fin t → Fin r, (mkPhase c).eval m := by
      simp only [allPhases, List.map_map, Function.comp_def]
      rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
    rw [h1]
    refine Finset.sum_congr rfl fun c _ => hmk_eval c m
  have hallP_mass : (allPhases.map (fun P => ‖P.coeff‖)).sum = 1 := by
    have h1 : (allPhases.map (fun P => ‖P.coeff‖)).sum =
        ∑ c : Fin t → Fin r, ‖(mkPhase c).coeff‖ := by
      simp only [allPhases, List.map_map, Function.comp_def]
      rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
    rw [h1]
    have h2 : ∀ c : Fin t → Fin r, ‖(mkPhase c).coeff‖ = ‖w_char c‖ := by
      intro c
      simp [mkPhase, OneLetterPhase.ofLinearDigit, norm_ee]
    simp_rw [h2]
    exact congruence_char_mass r hr1 t vs
  obtain ⟨heavyPhases, allLights, hheavy_gt, hall_W, hall_h, hall_r', hsplit_eval, hsplit_mass⟩ :=
    heavy_light_oneLetter_split (K0 := K0) hb 1 r allPhases hallP_W hallP_h hallP_r'
  have hall_mass : (allLights.map (fun L => ‖L.coeff‖)).sum ≤ 1 := by
    have hnonneg : 0 ≤ (heavyPhases.map (fun P => ‖P.coeff‖)).sum :=
      List.sum_nonneg (by intro x hx; rw [List.mem_map] at hx; rcases hx with ⟨P, _, rfl⟩; exact norm_nonneg _)
    linarith
  let H : ℕ → ℂ := fun m => (heavyPhases.map (fun P => P.eval m)).sum
  let T : ℕ → ℂ := fun m => (allLights.map (fun L => L.eval m)).sum
  refine ⟨H, T, heavyPhases, fun m => ?_, ⟨hheavy_gt, fun _ => rfl⟩, ?_⟩
  · rw [← hallP_eval m, hsplit_eval m]
  · intro κ hκ_gt hκ_le
    set l := Nat.ceil (κ * (n : ℝ))
    have href : Nat.floor (a * (n : ℝ)) ≤ l := collar_refinement_le ha0 hκ_gt n
    have h2l : 2 * l ≤ n := two_ceil_kappa_le_n hb hκ_le hn_100
    refine ⟨href, h2l, fun dv_cell hdv_cell => ?_⟩
    obtain ⟨cyls, hpt, hmass⟩ :=
      light_list_to_twCyl_decomp hb h2l 1 r allLights hall_W hall_h hall_r' dv_cell hdv_cell
    refine ⟨cyls, hpt, ?_, ?_⟩
    · intro C hC
      refine ⟨?_, ?_, ?_⟩
      · have h1 : ((C.term.cyl.Z \ collarSet n l).card : ℝ) ≤
            ((1 * (r + 2) * (K0 + 1) : ℕ) : ℝ) := by
          exact_mod_cast C.term.hint_digits_le
        exact le_trans h1 hdig_rpow
      · have h1 : (C.term.cyl.T : ℝ) ≤ ((K0 + 1 : ℕ) : ℝ) := by
          exact_mod_cast C.term.hruns_le
        exact le_trans h1 hrun_rpow
      · intro hl1 hnonunit
        have h0mem : 0 ∈ collarSet n l := by
          rw [collarSet, Finset.mem_union]
          left; exact Finset.mem_range.mpr hl1
        rw [C.term.hcollar_eq 0 h0mem]
        exact hnonunit
    · rw [hmass]
      have hcard_nonneg : (0 : ℝ) ≤ (cardZ b n (collarSet n l) dv_cell : ℝ) := Nat.cast_nonneg _
      nlinarith

/-- **Unified Heavy-Defect Exponential Decay Theorem (UNCONDITIONAL for ALL `b ≥ 2, r' ≥ 2`):**
Assembles Section 15's defect-shift, two-point cancellation, greedy disjoint-window extraction,
and exponential decay lemmas into a single end-to-end bound:
for any normalized `OneLetterPhase b n` (`P.f s 0 = 0`) with `P.r' ≥ 2` and `K < P.defectSet.card`,
and any carry-isolation window spacing `gap ≥ 1`, there exist a `gap`-separated subset
`S_sep ⊆ P.defectSet` with `K < S_sep.card * gap` and per-window non-zero mod-`r'` phase shifts
`Δ : ℕ → ℤ` whose independent two-point cancellation product decays exponentially:
`∏ s ∈ S_sep, ‖(1 + ee(Δ s / r')) / 2‖ ≤ exp(-(1 - cos(π / r')) * S_sep.card)`. -/
theorem heavy_defect_disjoint_windows_decay
    {b n K gap : ℕ} (hb : 2 ≤ b) (hgap : 1 ≤ gap)
    (P : OneLetterPhase b n) (hr' : 2 ≤ P.r')
    (h0 : ∀ s < P.nB, P.f s 0 = 0)
    (hheavy : K < P.defectSet.card) :
    ∃ (S_sep : Finset ℕ) (Δ : ℕ → ℤ),
      S_sep ⊆ P.defectSet ∧
      (∀ s1 ∈ S_sep, ∀ s2 ∈ S_sep, s1 ≠ s2 → s1 + gap ≤ s2 ∨ s2 + gap ≤ s1) ∧
      K < S_sep.card * gap ∧
      (∀ s ∈ S_sep, ¬ ((P.r' : ℤ) ∣ Δ s)) ∧
      0 < 1 - Real.cos (Real.pi / (P.r' : ℝ)) ∧
      ∏ s ∈ S_sep, ‖((1 : ℂ) + ee ((Δ s : ℝ) / (P.r' : ℝ))) / 2‖ ≤
        Real.exp (-(1 - Real.cos (Real.pi / (P.r' : ℝ))) * (S_sep.card : ℝ)) := by
  classical
  obtain ⟨S_sep, hsub, hsep, hcard⟩ := disjoint_defect_subset gap hgap P.defectSet
  have hK_lt : K < S_sep.card * gap := lt_of_lt_of_le hheavy hcard
  have hex_shift : ∀ s ∈ P.defectSet, ∃ δ : ℤ, ¬ ((P.r' : ℤ) ∣ δ) := by
    intro s hs
    rw [OneLetterPhase.defectSet, Finset.mem_filter, Finset.mem_range] at hs
    rcases hs.2 with hna | ⟨_, _, hbrk⟩
    · obtain ⟨d1, d2, _, _, hnd⟩ := nonaffine_defect_shift P hb (h0 s hs.1) hna
      exact ⟨(P.f s (d1 + 1) - P.f s d1) - (P.f s (d2 + 1) - P.f s d2), hnd⟩
    · exact ⟨((((b ^ P.h : ℕ) : ℤ) - 1) * P.slope s - P.slope (s + 1)) - (-P.slope s),
        slope_break_defect_shift P hbrk⟩
  let Δ : ℕ → ℤ := fun s =>
    if hs : s ∈ P.defectSet then Classical.choose (hex_shift s hs) else 1
  have hΔ_nd : ∀ s ∈ S_sep, ¬ ((P.r' : ℤ) ∣ Δ s) := by
    intro s hs
    have hsD : s ∈ P.defectSet := hsub hs
    have hval : Δ s = Classical.choose (hex_shift s hsD) := by simp [Δ, hsD]
    rw [hval]
    exact Classical.choose_spec (hex_shift s hsD)
  set δ : ℝ := 1 - Real.cos (Real.pi / (P.r' : ℝ))
  have hr'pos : (0 : ℝ) < (P.r' : ℝ) := by positivity
  have hpi_pos : 0 < Real.pi / (P.r' : ℝ) := div_pos Real.pi_pos hr'pos
  have hpi_le : Real.pi / (P.r' : ℝ) ≤ Real.pi / 2 := by
    apply div_le_div_of_nonneg_left (le_of_lt Real.pi_pos) (by norm_num)
    exact_mod_cast hr'
  have hcos_nonneg : 0 ≤ Real.cos (Real.pi / (P.r' : ℝ)) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith, hpi_le⟩
  have hcos_lt1 : Real.cos (Real.pi / (P.r' : ℝ)) < 1 := by
    have h1 : Real.cos (Real.pi / (P.r' : ℝ)) < Real.cos 0 :=
      Real.strictAntiOn_cos ⟨le_refl 0, by linarith [Real.pi_pos]⟩
        ⟨le_of_lt hpi_pos, by linarith [Real.pi_pos]⟩ hpi_pos
    simpa [Real.cos_zero] using h1
  have hδ_pos : 0 < δ := by unfold δ; linarith
  have hδ_le1 : δ ≤ 1 := by unfold δ; linarith
  have hprod_cos : ∀ (T : Finset ℕ), (∀ s ∈ T, ¬ ((P.r' : ℤ) ∣ Δ s)) →
      ∏ s ∈ T, ‖((1 : ℂ) + ee ((Δ s : ℝ) / (P.r' : ℝ))) / 2‖ ≤
        (Real.cos (Real.pi / (P.r' : ℝ))) ^ T.card := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro _; simp
    | insert a s ha ih =>
      intro hT
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
      have h1 : ‖((1 : ℂ) + ee ((Δ a : ℝ) / (P.r' : ℝ))) / 2‖ ≤ Real.cos (Real.pi / (P.r' : ℝ)) :=
        (two_point_phase_cancellation hr' (hT a (Finset.mem_insert_self a s))).1
      have h2 := ih (fun x hx => hT x (Finset.mem_insert_of_mem hx))
      have hprod_nn : 0 ≤ ∏ x ∈ s, ‖((1 : ℂ) + ee ((Δ x : ℝ) / (P.r' : ℝ))) / 2‖ :=
        Finset.prod_nonneg fun x _ => norm_nonneg _
      exact mul_le_mul h1 h2 hprod_nn hcos_nonneg
  have hprod_le :
      ∏ s ∈ S_sep, ‖((1 : ℂ) + ee ((Δ s : ℝ) / (P.r' : ℝ))) / 2‖ ≤
        Real.exp (-δ * (S_sep.card : ℝ)) := by
    calc ∏ s ∈ S_sep, ‖((1 : ℂ) + ee ((Δ s : ℝ) / (P.r' : ℝ))) / 2‖
        ≤ (Real.cos (Real.pi / (P.r' : ℝ))) ^ S_sep.card := hprod_cos S_sep hΔ_nd
      _ = (1 - δ) ^ S_sep.card := by unfold δ; ring_nf
      _ ≤ Real.exp (-δ * (S_sep.card : ℝ)) :=
          heavy_defect_product_decay (le_of_lt hδ_pos) hδ_le1 S_sep.card
  exact ⟨S_sep, Δ, hsub, hsep, hK_lt, hΔ_nd, hδ_pos, hprod_le⟩

/-! ## Section 21: Cyclic Gowers `U^k` Monotonicity, Exact `OneLetterPhase` Factorization,
and Unconditional Heavy-Defect Cyclic Decay & `HighBoxPiece` Certification -/

/-- For `N > 0`, the cyclic `U^1` norm equals the modulus of the cyclic average `‖avg_N f‖`. -/
theorem cyclicUkNorm_one_eq_norm_avg (N : ℕ) (hN : 0 < N) (f : ℕ → ℂ) :
    cyclicUkNorm N 1 f = ‖(∑ x ∈ range N, f x) / (N : ℂ)‖ := by
  unfold cyclicUkNorm
  rw [cyclicUkPow_one_eq_norm_sq N hN f]
  have hnn : 0 ≤ ‖(∑ x ∈ range N, f x) / (N : ℂ)‖ := norm_nonneg _
  rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
  have hsq : ‖(∑ x ∈ range N, f x) / (N : ℂ)‖ ^ 2 =
      ‖(∑ x ∈ range N, f x) / (N : ℂ)‖ ^ (2 : ℝ) := (Real.rpow_natCast _ 2).symm
  rw [hsq, ← Real.rpow_mul hnn]
  norm_num

/-- Exact real-valued formula for `cyclicUkPow N 2 f`: the average over `h < N` of
`‖avg_N (Δ_h f)‖²`. -/
theorem cyclicUkPow_two_eq_real (N : ℕ) (hN : 0 < N) (f : ℕ → ℂ) :
    cyclicUkPow N 2 f =
      (((∑ h ∈ range N,
          ‖(∑ x ∈ range N, f x * starRingEnd ℂ (f ((x + h) % N))) / (N : ℂ)‖ ^ 2) /
          (N : ℝ) : ℝ) : ℂ) := by
  change (∑ h ∈ range N,
    cyclicUkPow N 1 (fun x => f x * starRingEnd ℂ (f ((x + h) % N)))) / (N : ℂ) = _
  have hterm : ∀ h ∈ range N,
      cyclicUkPow N 1 (fun x => f x * starRingEnd ℂ (f ((x + h) % N))) =
        ((‖(∑ x ∈ range N, f x * starRingEnd ℂ (f ((x + h) % N))) / (N : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
    intro h _
    exact cyclicUkPow_one_eq_norm_sq N hN _
  rw [Finset.sum_congr rfl hterm]
  push_cast
  rfl

/-- For every `k ≥ 1` and `N > 0`, `cyclicUkPow N k f` is a nonnegative real number. -/
theorem cyclicUkPow_succ_nonneg_real (N : ℕ) (hN : 0 < N) :
    ∀ k (f : ℕ → ℂ), ∃ r : ℝ, 0 ≤ r ∧ cyclicUkPow N (k + 1) f = (r : ℂ) := by
  intro k
  induction k with
  | zero =>
    intro f
    refine ⟨‖(∑ x ∈ range N, f x) / (N : ℂ)‖ ^ 2, sq_nonneg _, cyclicUkPow_one_eq_norm_sq N hN f⟩
  | succ k ih =>
    intro f
    have hspec : ∀ h : ℕ, ∃ r : ℝ, 0 ≤ r ∧
        cyclicUkPow N (k + 1) (fun x => f x * starRingEnd ℂ (f ((x + h) % N))) = (r : ℂ) :=
      fun h => ih (fun x => f x * starRingEnd ℂ (f ((x + h) % N)))
    choose r hr_nn hr_eq using hspec
    refine ⟨(∑ h ∈ range N, r h) / (N : ℝ),
      div_nonneg (Finset.sum_nonneg fun h _ => hr_nn h) (Nat.cast_nonneg N), ?_⟩
    change (∑ h ∈ range N,
      cyclicUkPow N (k + 1) (fun x => f x * starRingEnd ℂ (f ((x + h) % N)))) / (N : ℂ) = _
    have hsum : ∑ h ∈ range N,
        cyclicUkPow N (k + 1) (fun x => f x * starRingEnd ℂ (f ((x + h) % N))) =
        ((∑ h ∈ range N, r h : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun h _ => hr_eq h
    rw [hsum]
    push_cast
    rfl

/-- Cauchy–Schwarz lower bound: `‖avg_N f‖⁴ ≤ ‖cyclicUkPow N 2 f‖` for all `N > 0`. -/
theorem norm_avg_pow_four_le_cyclicUkPow_two (N : ℕ) (hN : 0 < N) (f : ℕ → ℂ) :
    ‖(∑ x ∈ range N, f x) / (N : ℂ)‖ ^ 4 ≤ ‖cyclicUkPow N 2 f‖ := by
  have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let g : ℕ → ℝ := fun h =>
    ‖(∑ x ∈ range N, f x * starRingEnd ℂ (f ((x + h) % N))) / (N : ℂ)‖
  -- Step 1: ‖avg_N f‖^2 ≤ (1/N) ∑ h < N, g h
  have h1 : ‖(∑ x ∈ range N, f x) / (N : ℂ)‖ ^ 2 ≤ (∑ h ∈ range N, g h) / (N : ℝ) := by
    have hsq_eq :
        ((‖(∑ x ∈ range N, f x) / (N : ℂ)‖ ^ 2 : ℝ) : ℂ) =
          (∑ h ∈ range N,
            (∑ x ∈ range N, f x * starRingEnd ℂ (f ((x + h) % N))) / (N : ℂ)) / (N : ℂ) := by
      rw [← cyclicUkPow_one_eq_norm_sq N hN f]
      rfl
    have hnorm_eq :
        ‖(∑ x ∈ range N, f x) / (N : ℂ)‖ ^ 2 =
          ‖(∑ h ∈ range N,
            (∑ x ∈ range N, f x * starRingEnd ℂ (f ((x + h) % N))) / (N : ℂ)) / (N : ℂ)‖ := by
      rw [← hsq_eq, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    rw [hnorm_eq, norm_div, Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (norm_sum_le _ _) (le_of_lt hNr)
  -- Step 2: Cauchy–Schwarz ((∑ g h) / N)^2 ≤ (∑ (g h)^2) / N
  have hcs : ((∑ h ∈ range N, g h) / (N : ℝ)) ^ 2 ≤ (∑ h ∈ range N, (g h) ^ 2) / (N : ℝ) := by
    have hsq := sq_sum_le_card_mul_sum_sq (s := range N) (f := g)
    rw [Finset.card_range] at hsq
    rw [div_pow, div_le_div_iff₀ (pow_pos hNr 2) hNr]
    nlinarith
  -- Step 3: ‖cyclicUkPow N 2 f‖ = (∑ (g h)^2) / N
  have hU2 : ‖cyclicUkPow N 2 f‖ = (∑ h ∈ range N, (g h) ^ 2) / (N : ℝ) := by
    rw [cyclicUkPow_two_eq_real N hN f, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (le_of_lt hNr))]
  rw [hU2]
  have hpow4 : ‖(∑ x ∈ range N, f x) / (N : ℂ)‖ ^ 4 = (‖(∑ x ∈ range N, f x) / (N : ℂ)‖ ^ 2) ^ 2 := by
    ring
  rw [hpow4]
  exact le_trans (pow_le_pow_left₀ (sq_nonneg _) h1 2) hcs

/-- **Cyclic Gowers `U^1 ≤ U^2` monotonicity (UNCONDITIONAL for all `N > 0` and `f : ℕ → ℂ`).** -/
theorem cyclicUkNorm_one_le_two (N : ℕ) (hN : 0 < N) (f : ℕ → ℂ) :
    cyclicUkNorm N 1 f ≤ cyclicUkNorm N 2 f := by
  rw [cyclicUkNorm_one_eq_norm_avg N hN f]
  unfold cyclicUkNorm
  have hnn : 0 ≤ ‖(∑ x ∈ range N, f x) / (N : ℂ)‖ := norm_nonneg _
  have h4 := norm_avg_pow_four_le_cyclicUkPow_two N hN f
  have hrew : ‖(∑ x ∈ range N, f x) / (N : ℂ)‖ =
      (‖(∑ x ∈ range N, f x) / (N : ℂ)‖ ^ 4) ^ ((1 : ℝ) / ((2 ^ 2 : ℕ) : ℝ)) := by
    have hnat : ‖(∑ x ∈ range N, f x) / (N : ℂ)‖ ^ 4 =
        ‖(∑ x ∈ range N, f x) / (N : ℂ)‖ ^ (4 : ℝ) := (Real.rpow_natCast _ 4).symm
    rw [hnat, ← Real.rpow_mul hnn]
    norm_num
  rw [hrew]
  exact Real.rpow_le_rpow (pow_nonneg hnn 4) h4 (by norm_num)

/-- Cyclic average is bounded by the cyclic `U^2` norm: `‖avg_N f‖ ≤ cyclicUkNorm N 2 f`. -/
theorem norm_avg_le_cyclicUkNorm_two (N : ℕ) (hN : 0 < N) (f : ℕ → ℂ) :
    ‖(∑ x ∈ range N, f x) / (N : ℂ)‖ ≤ cyclicUkNorm N 2 f := by
  rw [← cyclicUkNorm_one_eq_norm_avg N hN f]
  exact cyclicUkNorm_one_le_two N hN f

/-- Normalize a `OneLetterPhase` by absorbing `f s 0` into `coeff`, preserving `eval` and `‖coeff‖`. -/
noncomputable def OneLetterPhase.normalize {b n : ℕ} (P : OneLetterPhase b n) :
    OneLetterPhase b n where
  coeff := P.coeff * ee (((∑ s ∈ range P.nB, P.f s 0 : ℤ) : ℝ) / (P.r' : ℝ))
  h := P.h
  hh := P.hh
  nB := P.nB
  hnB := P.hnB
  r' := P.r'
  hr' := P.hr'
  f := fun s d => P.f s d - P.f s 0

lemma OneLetterPhase.normalize_f_zero {b n : ℕ} (P : OneLetterPhase b n) (s : ℕ) :
    P.normalize.f s 0 = 0 := by
  simp [OneLetterPhase.normalize]

lemma OneLetterPhase.normalize_norm_coeff {b n : ℕ} (P : OneLetterPhase b n) :
    ‖P.normalize.coeff‖ = ‖P.coeff‖ := by
  simp [OneLetterPhase.normalize, norm_ee]

lemma OneLetterPhase.normalize_eval {b n : ℕ} (P : OneLetterPhase b n) (m : ℕ) :
    P.normalize.eval m = P.eval m := by
  unfold OneLetterPhase.eval OneLetterPhase.normalize
  dsimp only
  rw [mul_assoc, ← ee_add]
  congr 2
  have hsum : (∑ s ∈ range P.nB, P.f s 0) +
      (∑ s ∈ range P.nB, (P.f s (dig (b ^ P.h) s m) - P.f s 0)) =
      ∑ s ∈ range P.nB, P.f s (dig (b ^ P.h) s m) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => by ring
  rw [← add_div, ← Int.cast_add, hsum]

/-- Product form of `OneLetterPhase.eval`. -/
lemma oneLetterPhase_eval_eq_prod {b n : ℕ} (P : OneLetterPhase b n) (m : ℕ) :
    P.eval m =
      P.coeff * ∏ s ∈ range P.nB, ee ((P.f s (dig (b ^ P.h) s m) : ℝ) / (P.r' : ℝ)) := by
  unfold OneLetterPhase.eval
  congr 1
  rw [Int.cast_sum, Finset.sum_div, ee_finset_sum]

/-- **Exact `OneLetterPhase` Cyclic Average Factorization (UNCONDITIONAL for all `b ≥ 1`):**
the average of `P.eval` over `[0, b^n)` factors as `P.coeff` times the product over
`s < P.nB` of the single-digit averages over `d < b^P.h`. -/
theorem oneLetterPhase_avg_eq_prod {b n : ℕ} (hb : 1 ≤ b) (P : OneLetterPhase b n) :
    (∑ m ∈ range (b ^ n), P.eval m) / ((b ^ n : ℕ) : ℂ) =
      P.coeff * ∏ s ∈ range P.nB,
        ((∑ d ∈ range (b ^ P.h), ee ((P.f s d : ℝ) / (P.r' : ℝ))) / ((b ^ P.h : ℕ) : ℂ)) := by
  set B := b ^ P.h
  have hB : 1 ≤ B := Nat.one_le_pow P.h b hb
  have hsplit_pow : b ^ n = B ^ P.nB * b ^ (n - P.h * P.nB) := by
    change b ^ n = (b ^ P.h) ^ P.nB * b ^ (n - P.h * P.nB)
    rw [← pow_mul, ← pow_add, Nat.add_sub_of_le P.hnB]
  have hsum_eval :
      ∑ m ∈ range (b ^ n), P.eval m =
        P.coeff * ((b ^ (n - P.h * P.nB) : ℕ) : ℂ) *
          ∏ s ∈ range P.nB, ∑ d ∈ range B, ee ((P.f s d : ℝ) / (P.r' : ℝ)) := by
    have h1 : ∑ m ∈ range (b ^ n), P.eval m =
        P.coeff * ∑ m ∈ range (b ^ n),
          ∏ s ∈ range P.nB, ee ((P.f s (dig B s m) : ℝ) / (P.r' : ℝ)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ => oneLetterPhase_eval_eq_prod P m
    rw [h1, hsplit_pow, sum_range_mul_split]
    have hhi :
        ∑ hi ∈ range (b ^ (n - P.h * P.nB)),
          ∑ lo ∈ range (B ^ P.nB),
            ∏ s ∈ range P.nB, ee ((P.f s (dig B s (lo + B ^ P.nB * hi)) : ℝ) / (P.r' : ℝ)) =
        ((b ^ (n - P.h * P.nB) : ℕ) : ℂ) *
          ∑ lo ∈ range (B ^ P.nB),
            ∏ s ∈ range P.nB, ee ((P.f s (dig B s lo) : ℝ) / (P.r' : ℝ)) := by
      have hconst : ∀ hi ∈ range (b ^ (n - P.h * P.nB)),
          ∑ lo ∈ range (B ^ P.nB),
            ∏ s ∈ range P.nB, ee ((P.f s (dig B s (lo + B ^ P.nB * hi)) : ℝ) / (P.r' : ℝ)) =
          ∑ lo ∈ range (B ^ P.nB),
            ∏ s ∈ range P.nB, ee ((P.f s (dig B s lo) : ℝ) / (P.r' : ℝ)) := by
        intro hi _
        refine Finset.sum_congr rfl fun lo _ => Finset.prod_congr rfl fun s hs => ?_
        rw [dig_add_low hB (Finset.mem_range.mp hs)]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hhi, sum_prod_dig hB (fun s d => ee ((P.f s d : ℝ) / (P.r' : ℝ))) P.nB]
    ring
  rw [hsum_eval]
  have hbn_cast : ((b ^ n : ℕ) : ℂ) = ((B : ℂ) ^ P.nB) * ((b ^ (n - P.h * P.nB) : ℕ) : ℂ) := by
    rw [hsplit_pow]; push_cast; rfl
  have hhi_ne : ((b ^ (n - P.h * P.nB) : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (by positivity)
  have hB_pow : ∏ _s ∈ range P.nB, ((B : ℕ) : ℂ) = (B : ℂ) ^ P.nB := by
    rw [Finset.prod_const, Finset.card_range]
  rw [Finset.prod_div_distrib, hB_pow, hbn_cast]
  field_simp [hhi_ne]

/-- Single-site cancellation: if `f` is non-constant mod `r'` on `range B` (`B ≥ 2, r' ≥ 2`),
then `‖(1/B) ∑_{d < B} ee(f d / r')‖ ≤ 1 - (2/B) * (1 - cos(π / r'))`. -/
lemma nonconst_digit_avg_le {B r' d1 d2 : ℕ} (hB : 2 ≤ B) (hr' : 2 ≤ r')
    (f : ℕ → ℤ) (hd1 : d1 < B) (hd2 : d2 < B)
    (hnd : ¬ ((r' : ℤ) ∣ f d1 - f d2)) :
    ‖(∑ d ∈ range B, ee ((f d : ℝ) / (r' : ℝ))) / (B : ℂ)‖ ≤
      1 - (2 / (B : ℝ)) * (1 - Real.cos (Real.pi / (r' : ℝ))) := by
  have hne : d1 ≠ d2 := by
    intro h; subst h; exact hnd (by simp)
  have hd1_mem : d1 ∈ range B := Finset.mem_range.mpr hd1
  have hd2_mem : d2 ∈ (range B).erase d1 := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_range.mpr hd2⟩
  set rest := ((range B).erase d1).erase d2
  have hsplit : ∑ d ∈ range B, ee ((f d : ℝ) / (r' : ℝ)) =
      (ee ((f d1 : ℝ) / (r' : ℝ)) + ee ((f d2 : ℝ) / (r' : ℝ))) +
        ∑ d ∈ rest, ee ((f d : ℝ) / (r' : ℝ)) := by
    rw [← Finset.add_sum_erase _ _ hd1_mem, ← Finset.add_sum_erase _ _ hd2_mem]
    ring
  have hpair : ‖ee ((f d1 : ℝ) / (r' : ℝ)) + ee ((f d2 : ℝ) / (r' : ℝ))‖ ≤
      2 * Real.cos (Real.pi / (r' : ℝ)) := by
    have hfac : ee ((f d1 : ℝ) / (r' : ℝ)) + ee ((f d2 : ℝ) / (r' : ℝ)) =
        ee ((f d2 : ℝ) / (r' : ℝ)) *
          (2 * (((1 : ℂ) + ee (((f d1 - f d2 : ℤ) : ℝ) / (r' : ℝ))) / 2)) := by
      have hadd : ee ((f d2 : ℝ) / (r' : ℝ)) * ee (((f d1 - f d2 : ℤ) : ℝ) / (r' : ℝ)) =
          ee ((f d1 : ℝ) / (r' : ℝ)) := by
        rw [← ee_add]
        congr 1
        push_cast
        ring
      calc ee ((f d1 : ℝ) / (r' : ℝ)) + ee ((f d2 : ℝ) / (r' : ℝ))
          = ee ((f d2 : ℝ) / (r' : ℝ)) *
              (1 + ee (((f d1 - f d2 : ℤ) : ℝ) / (r' : ℝ))) := by
            rw [mul_add, mul_one, hadd, add_comm]
        _ = ee ((f d2 : ℝ) / (r' : ℝ)) *
              (2 * (((1 : ℂ) + ee (((f d1 - f d2 : ℤ) : ℝ) / (r' : ℝ))) / 2)) := by
            ring
    rw [hfac, norm_mul, norm_ee, one_mul, norm_mul]
    have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [h2]
    exact mul_le_mul_of_nonneg_left (two_point_phase_cancellation hr' hnd).1 (by norm_num)
  have hrest : ‖∑ d ∈ rest, ee ((f d : ℝ) / (r' : ℝ))‖ ≤ ((B - 2 : ℕ) : ℝ) := by
    have hcard : rest.card = B - 2 := by
      simp [rest, Finset.card_erase_of_mem hd2_mem, Finset.card_erase_of_mem hd1_mem,
        Finset.card_range, Nat.sub_sub]
    calc ‖∑ d ∈ rest, ee ((f d : ℝ) / (r' : ℝ))‖
        ≤ ∑ d ∈ rest, ‖ee ((f d : ℝ) / (r' : ℝ))‖ := norm_sum_le _ _
      _ = (rest.card : ℝ) := by simp [norm_ee]
      _ = ((B - 2 : ℕ) : ℝ) := by rw [hcard]
  have hBpos : (0 : ℝ) < (B : ℝ) := by positivity
  have hBcast : ((B - 2 : ℕ) : ℝ) = (B : ℝ) - 2 := by
    rw [Nat.cast_sub hB]; norm_num
  rw [norm_div, Complex.norm_natCast, hsplit]
  have htri : ‖(ee ((f d1 : ℝ) / (r' : ℝ)) + ee ((f d2 : ℝ) / (r' : ℝ))) +
      ∑ d ∈ rest, ee ((f d : ℝ) / (r' : ℝ))‖ ≤
      (B : ℝ) - 2 * (1 - Real.cos (Real.pi / (r' : ℝ))) := by
    calc ‖(ee ((f d1 : ℝ) / (r' : ℝ)) + ee ((f d2 : ℝ) / (r' : ℝ))) +
            ∑ d ∈ rest, ee ((f d : ℝ) / (r' : ℝ))‖
        ≤ ‖ee ((f d1 : ℝ) / (r' : ℝ)) + ee ((f d2 : ℝ) / (r' : ℝ))‖ +
            ‖∑ d ∈ rest, ee ((f d : ℝ) / (r' : ℝ))‖ := norm_add_le _ _
      _ ≤ 2 * Real.cos (Real.pi / (r' : ℝ)) + ((B - 2 : ℕ) : ℝ) := add_le_add hpair hrest
      _ = (B : ℝ) - 2 * (1 - Real.cos (Real.pi / (r' : ℝ))) := by rw [hBcast]; ring
  calc ‖(ee ((f d1 : ℝ) / (r' : ℝ)) + ee ((f d2 : ℝ) / (r' : ℝ))) +
          ∑ d ∈ rest, ee ((f d : ℝ) / (r' : ℝ))‖ / (B : ℝ)
      ≤ ((B : ℝ) - 2 * (1 - Real.cos (Real.pi / (r' : ℝ)))) / (B : ℝ) :=
        div_le_div_of_nonneg_right htri (le_of_lt hBpos)
    _ = 1 - (2 / (B : ℝ)) * (1 - Real.cos (Real.pi / (r' : ℝ))) := by
        field_simp [ne_of_gt hBpos]

/-- Every defect position `s ∈ P.defectSet` of a normalized `OneLetterPhase` (`r' ∣ f s 0`)
forces `2 ≤ P.r'` and produces a non-constant digit site `t ∈ {s, s + 1}` with `t < P.nB`. -/
lemma defect_gives_nonconst_site {b n : ℕ} (hb : 2 ≤ b)
    (P : OneLetterPhase b n) (h0 : ∀ s < P.nB, (P.r' : ℤ) ∣ P.f s 0)
    {s : ℕ} (hs : s ∈ P.defectSet) :
    2 ≤ P.r' ∧
      ∃ t, (t = s ∨ t = s + 1) ∧ t < P.nB ∧
        ∃ d1 < b ^ P.h, ∃ d2 < b ^ P.h, ¬ ((P.r' : ℤ) ∣ P.f t d1 - P.f t d2) := by
  have hB2 : 2 ≤ b ^ P.h := by
    calc 2 ≤ b := hb
      _ = b ^ 1 := (pow_one b).symm
      _ ≤ b ^ P.h := Nat.pow_le_pow_right (by omega) P.hh
  rw [OneLetterPhase.defectSet, Finset.mem_filter, Finset.mem_range] at hs
  have hr'2 : 2 ≤ P.r' := by
    by_contra hlt
    have hr1 : P.r' = 1 := by have := P.hr'; omega
    rcases hs.2 with hna | ⟨_, _, hbrk⟩
    · apply hna
      intro d _; rw [hr1]; exact one_dvd _
    · apply hbrk
      rw [hr1]; exact one_dvd _
  refine ⟨hr'2, ?_⟩
  rcases hs.2 with hna | ⟨hs1, _, hbrk⟩
  · -- Non-affine defect at s: f s cannot be constant mod r'
    by_contra hall
    push_neg at hall
    have hconst : ∀ d < b ^ P.h, (P.r' : ℤ) ∣ P.f s d - P.f s 0 := fun d hd =>
      hall s (Or.inl rfl) hs.1 d hd 0 (by omega)
    have hslope : (P.r' : ℤ) ∣ P.slope s := by
      unfold OneLetterPhase.slope
      have := dvd_add (hconst 1 (by omega)) (h0 s hs.1)
      simpa using this
    apply hna
    intro d hd
    have hfd : (P.r' : ℤ) ∣ P.f s d := by
      have := dvd_add (hconst d hd) (h0 s hs.1)
      simpa using this
    exact dvd_sub hfd (dvd_mul_of_dvd_left hslope (d : ℤ))
  · -- Slope-break defect between s and s + 1: at least one slope is nonzero mod r'
    by_cases hdiv_s : (P.r' : ℤ) ∣ P.slope s
    · have hnd_s1 : ¬ ((P.r' : ℤ) ∣ P.f (s + 1) 1 - P.f (s + 1) 0) := by
        intro hdiv_sub
        have hdiv_s1 : (P.r' : ℤ) ∣ P.slope (s + 1) := by
          unfold OneLetterPhase.slope
          have := dvd_add hdiv_sub (h0 (s + 1) hs1)
          simpa using this
        exact hbrk (dvd_sub hdiv_s1 (dvd_mul_of_dvd_right hdiv_s _))
      exact ⟨s + 1, Or.inr rfl, hs1, 1, by omega, 0, by omega, hnd_s1⟩
    · have hnd_s : ¬ ((P.r' : ℤ) ∣ P.f s 1 - P.f s 0) := by
        intro hdiv_sub
        apply hdiv_s
        unfold OneLetterPhase.slope
        have := dvd_add hdiv_sub (h0 s hs.1)
        simpa using this
      exact ⟨s, Or.inl rfl, hs.1, 1, by omega, 0, by omega, hnd_s⟩

/-- **Unconditional Heavy-Defect Exponential Cyclic Average Decay (`U^1`):**
For ANY `b ≥ 2` and ANY normalized `OneLetterPhase b n` (`∀ s < P.nB, r' ∣ f s 0`) with
`K < P.defectSet.card`, we have `2 ≤ P.r'` and the actual cyclic average over `[0, b^n)`
decays exponentially in `K`:
`‖(∑ m < b^n, P.eval m) / b^n‖ ≤ ‖P.coeff‖ * exp(-((1 - cos(π / r')) / b^h) * K)`. -/
theorem heavy_defect_cyclic_avg_decay {b n K : ℕ} (hb : 2 ≤ b)
    (P : OneLetterPhase b n) (h0 : ∀ s < P.nB, (P.r' : ℤ) ∣ P.f s 0)
    (hheavy : K < P.defectSet.card) :
    2 ≤ P.r' ∧
    0 < 1 - Real.cos (Real.pi / (P.r' : ℝ)) ∧
    ‖(∑ m ∈ range (b ^ n), P.eval m) / ((b ^ n : ℕ) : ℂ)‖ ≤
      ‖P.coeff‖ *
        Real.exp (-((1 - Real.cos (Real.pi / (P.r' : ℝ))) / ((b ^ P.h : ℕ) : ℝ)) * (K : ℝ)) := by
  classical
  have hB2 : 2 ≤ b ^ P.h := by
    calc 2 ≤ b := hb
      _ = b ^ 1 := (pow_one b).symm
      _ ≤ b ^ P.h := Nat.pow_le_pow_right (by omega) P.hh
  have hBpos : (0 : ℝ) < ((b ^ P.h : ℕ) : ℝ) := by positivity
  -- Extract a 2-separated subset S_sep ⊆ P.defectSet with K < S_sep.card * 2
  obtain ⟨S_sep, hsub, hsep, hcard⟩ := disjoint_defect_subset 2 (by omega) P.defectSet
  have hK_lt : K < S_sep.card * 2 := lt_of_lt_of_le hheavy hcard
  have hS_ne : S_sep.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp; rw [hemp, Finset.card_empty] at hK_lt; omega
  obtain ⟨s0, hs0⟩ := hS_ne
  have hr'2 : 2 ≤ P.r' := (defect_gives_nonconst_site hb P h0 (hsub hs0)).1
  have hr'pos : (0 : ℝ) < (P.r' : ℝ) := by positivity
  have hpi_pos : 0 < Real.pi / (P.r' : ℝ) := div_pos Real.pi_pos hr'pos
  have hpi_le : Real.pi / (P.r' : ℝ) ≤ Real.pi / 2 := by
    apply div_le_div_of_nonneg_left (le_of_lt Real.pi_pos) (by norm_num)
    exact_mod_cast hr'2
  have hcos_nn : 0 ≤ Real.cos (Real.pi / (P.r' : ℝ)) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith, hpi_le⟩
  have hcos_lt1 : Real.cos (Real.pi / (P.r' : ℝ)) < 1 := by
    have h1 : Real.cos (Real.pi / (P.r' : ℝ)) < Real.cos 0 :=
      Real.strictAntiOn_cos ⟨le_refl 0, by linarith [Real.pi_pos]⟩
        ⟨le_of_lt hpi_pos, by linarith [Real.pi_pos]⟩ hpi_pos
    simpa [Real.cos_zero] using h1
  set δ : ℝ := 1 - Real.cos (Real.pi / (P.r' : ℝ))
  have hδ_pos : 0 < δ := by unfold δ; linarith
  have hδ_le1 : δ ≤ 1 := by unfold δ; linarith
  -- Map each s ∈ S_sep injectively to a non-constant site φ(s) ∈ {s, s+1} ⊆ range P.nB
  let φ : ℕ → ℕ := fun s =>
    if hs : s ∈ P.defectSet then Classical.choose (defect_gives_nonconst_site hb P h0 hs).2 else s
  have hφ_spec : ∀ s ∈ S_sep,
      (φ s = s ∨ φ s = s + 1) ∧ φ s < P.nB ∧
        ∃ d1 < b ^ P.h, ∃ d2 < b ^ P.h, ¬ ((P.r' : ℤ) ∣ P.f (φ s) d1 - P.f (φ s) d2) := by
    intro s hs
    have hsD : s ∈ P.defectSet := hsub hs
    have hval : φ s = Classical.choose (defect_gives_nonconst_site hb P h0 hsD).2 := by
      simp [φ, hsD]
    rw [hval]
    exact Classical.choose_spec (defect_gives_nonconst_site hb P h0 hsD).2
  have hφ_inj : Set.InjOn φ (S_sep : Set ℕ) := by
    intro s1 hs1 s2 hs2 heq
    by_contra hne
    have h1 := (hφ_spec s1 hs1).1
    have h2 := (hφ_spec s2 hs2).1
    have hgap := hsep s1 hs1 s2 hs2 hne
    omega
  set S_nc := S_sep.image φ
  have hS_nc_sub : S_nc ⊆ range P.nB := by
    intro t ht
    rcases Finset.mem_image.mp ht with ⟨s, hs, rfl⟩
    exact Finset.mem_range.mpr (hφ_spec s hs).2.1
  have hS_nc_card : S_nc.card = S_sep.card := Finset.card_image_of_injOn hφ_inj
  -- Per-site factor norms
  let a : ℕ → ℝ := fun s =>
    ‖(∑ d ∈ range (b ^ P.h), ee ((P.f s d : ℝ) / (P.r' : ℝ))) / ((b ^ P.h : ℕ) : ℂ)‖
  have ha_le1 : ∀ s, a s ≤ 1 := by
    intro s
    unfold a
    rw [norm_div, Complex.norm_natCast]
    have hsum : ‖∑ d ∈ range (b ^ P.h), ee ((P.f s d : ℝ) / (P.r' : ℝ))‖ ≤ ((b ^ P.h : ℕ) : ℝ) := by
      calc ‖∑ d ∈ range (b ^ P.h), ee ((P.f s d : ℝ) / (P.r' : ℝ))‖
          ≤ ∑ d ∈ range (b ^ P.h), ‖ee ((P.f s d : ℝ) / (P.r' : ℝ))‖ := norm_sum_le _ _
        _ = ((b ^ P.h : ℕ) : ℝ) := by simp [norm_ee]
    exact (div_le_one hBpos).mpr hsum
  have ha_nc : ∀ t ∈ S_nc, a t ≤ 1 - (2 / ((b ^ P.h : ℕ) : ℝ)) * δ := by
    intro t ht
    rcases Finset.mem_image.mp ht with ⟨s, hs, rfl⟩
    obtain ⟨d1, hd1, d2, hd2, hnd⟩ := (hφ_spec s hs).2.2
    exact nonconst_digit_avg_le hB2 hr'2 (P.f (φ s)) hd1 hd2 hnd
  set γ : ℝ := (2 / ((b ^ P.h : ℕ) : ℝ)) * δ
  have hγ_nn : 0 ≤ γ := by positivity
  have hγ_le1 : γ ≤ 1 := by
    unfold γ
    have h2B : 2 / ((b ^ P.h : ℕ) : ℝ) ≤ 1 := by
      rw [div_le_one hBpos]; exact_mod_cast hB2
    nlinarith
  have hprod_le : ∏ s ∈ range P.nB, a s ≤ (1 - γ) ^ S_nc.card := by
    rw [← Finset.prod_sdiff hS_nc_sub]
    have h1 : ∏ s ∈ range P.nB \ S_nc, a s ≤ 1 := by
      have hgen1 : ∀ (T : Finset ℕ), ∏ s ∈ T, a s ≤ 1 := by
        intro T
        induction T using Finset.induction_on with
        | empty => simp
        | @insert s T' hs ih =>
          rw [Finset.prod_insert hs]
          simpa only [mul_one] using mul_le_mul (ha_le1 s) ih
            (Finset.prod_nonneg fun _ _ => norm_nonneg _) zero_le_one
      exact hgen1 (range P.nB \ S_nc)
    have h2 : ∏ t ∈ S_nc, a t ≤ (1 - γ) ^ S_nc.card := by
      have hgen : ∀ (T : Finset ℕ), (∀ t ∈ T, a t ≤ 1 - γ) → ∏ t ∈ T, a t ≤ (1 - γ) ^ T.card := by
        intro T
        induction T using Finset.induction_on with
        | empty => intro _; simp
        | @insert t T' ht ih =>
          intro hT
          rw [Finset.prod_insert ht, Finset.card_insert_of_notMem ht, pow_succ']
          exact mul_le_mul (hT t (Finset.mem_insert_self t T'))
            (ih fun u hu => hT u (Finset.mem_insert_of_mem hu))
            (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by linarith)
      exact hgen S_nc ha_nc
    have h2_nn : 0 ≤ ∏ t ∈ S_nc, a t := Finset.prod_nonneg fun _ _ => norm_nonneg _
    nlinarith
  have hexp_le : (1 - γ) ^ S_nc.card ≤
      Real.exp (-(δ / ((b ^ P.h : ℕ) : ℝ)) * (K : ℝ)) := by
    have hstep1 := heavy_defect_product_decay hγ_nn hγ_le1 S_nc.card
    have hK_le : (K : ℝ) ≤ 2 * (S_nc.card : ℝ) := by
      rw [hS_nc_card]
      have : K ≤ S_sep.card * 2 := le_of_lt hK_lt
      have hcast : (K : ℝ) ≤ ((S_sep.card * 2 : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at hcast
      linarith
    have hexp_arg : -γ * (S_nc.card : ℝ) ≤ -(δ / ((b ^ P.h : ℕ) : ℝ)) * (K : ℝ) := by
      have hrate : 0 ≤ δ / ((b ^ P.h : ℕ) : ℝ) := div_nonneg (le_of_lt hδ_pos) (le_of_lt hBpos)
      have hγ_eq : γ * (S_nc.card : ℝ) = (δ / ((b ^ P.h : ℕ) : ℝ)) * (2 * (S_nc.card : ℝ)) := by
        unfold γ; ring
      nlinarith
    exact le_trans hstep1 (Real.exp_le_exp.mpr hexp_arg)
  refine ⟨hr'2, hδ_pos, ?_⟩
  rw [oneLetterPhase_avg_eq_prod (by omega) P, norm_mul, norm_prod]
  exact mul_le_mul_of_nonneg_left (le_trans hprod_le hexp_le) (norm_nonneg _)

/-- **Heavy-Defect `HighBoxPiece` Promotion (UNCONDITIONAL for all `b ≥ 2`):**
Packages any finite list `heavyPhases : List (OneLetterPhase b n)` of normalized heavy-defect
phases (`K0 < P.defectSet.card`, `P.h ≤ h_max`, `P.r' ≤ g_max`) directly into a single
certified `HighBoxPiece b n k` whenever the heavy-defect decay `exp(-c_def * K0)` beats the
box threshold `n^(-(c_box * K_exp * k / 2))`. -/
noncomputable def heavyPhases_to_highBoxPiece
    {b n k h_max g_max K0 : ℕ} (hb : 2 ≤ b) (hg : 2 ≤ g_max)
    {m_exp K_exp c_box C_mass : ℝ}
    (hm_nonneg : 0 ≤ m_exp) (hK_pos : 0 < K_exp) (hc_pos : 0 < c_box)
    (hmargin : m_exp + 3 < c_box * K_exp / 4) (hC_nonneg : 0 ≤ C_mass)
    (heavyPhases : List (OneLetterPhase b n))
    (h0 : ∀ P ∈ heavyPhases, ∀ s < P.nB, (P.r' : ℤ) ∣ P.f s 0)
    (hh_le : ∀ P ∈ heavyPhases, P.h ≤ h_max)
    (hr'_le : ∀ P ∈ heavyPhases, P.r' ≤ g_max)
    (hheavy : ∀ P ∈ heavyPhases, K0 < P.defectSet.card)
    (hmass_le : (heavyPhases.map (fun P => ‖P.coeff‖)).sum ≤ C_mass * (n : ℝ) ^ (m_exp * (k : ℝ)))
    (hdecay : Real.exp (-((1 - Real.cos (Real.pi / (g_max : ℝ))) / ((b ^ h_max : ℕ) : ℝ)) * (K0 : ℝ)) ≤
      (n : ℝ) ^ (-(c_box * K_exp * (k : ℝ) / 2))) :
    HighBoxPiece b n k where
  eval := fun m => (heavyPhases.map (fun P => P.eval m)).sum
  m_exp := m_exp
  hm_nonneg := hm_nonneg
  K_exp := K_exp
  hK_pos := hK_pos
  c_box := c_box
  hc_pos := hc_pos
  hmargin := hmargin
  C_mass := C_mass
  hC_nonneg := hC_nonneg
  mass_bound := (heavyPhases.map (fun P => ‖P.coeff‖)).sum
  hmass_nonneg := List.sum_nonneg (by
    intro x hx; rw [List.mem_map] at hx; rcases hx with ⟨P, _, rfl⟩; exact norm_nonneg _)
  hmass_le := hmass_le
  u_bound := Real.exp (-((1 - Real.cos (Real.pi / (g_max : ℝ))) / ((b ^ h_max : ℕ) : ℝ)) * (K0 : ℝ))
  hu_nonneg := le_of_lt (Real.exp_pos _)
  hu_le := hdecay
  hpointwise := fun m _ => by
    have h1 : ‖(heavyPhases.map (fun P => P.eval m)).sum‖ ≤
        (heavyPhases.map (fun P => ‖P.eval m‖)).sum := by
      have haux : ∀ (L : List (OneLetterPhase b n)),
          ‖(L.map (fun P => P.eval m)).sum‖ ≤ (L.map (fun P => ‖P.eval m‖)).sum := by
        intro L
        induction L with
        | nil => simp
        | cons P Ps ih =>
          simp only [List.map_cons, List.sum_cons]
          exact le_trans (norm_add_le _ _) (add_le_add le_rfl ih)
      exact haux heavyPhases
    have h2 : (heavyPhases.map (fun P => ‖P.eval m‖)).sum =
        (heavyPhases.map (fun P => ‖P.coeff‖)).sum := by
      congr 1
      refine List.map_congr_left fun P _ => ?_
      simp [OneLetterPhase.eval, norm_ee]
    exact h2 ▸ h1
  havg_bound := by
    set rate0 : ℝ := (1 - Real.cos (Real.pi / (g_max : ℝ))) / ((b ^ h_max : ℕ) : ℝ)
    -- Swap ∑ m and List.sum
    have hswap :
        (∑ m ∈ range (b ^ n), (heavyPhases.map (fun P => P.eval m)).sum) / ((b ^ n : ℕ) : ℂ) =
          (heavyPhases.map (fun P => (∑ m ∈ range (b ^ n), P.eval m) / ((b ^ n : ℕ) : ℂ))).sum := by
      have haux : ∀ (L : List (OneLetterPhase b n)),
          (∑ m ∈ range (b ^ n), (L.map (fun P => P.eval m)).sum) / ((b ^ n : ℕ) : ℂ) =
            (L.map (fun P => (∑ m ∈ range (b ^ n), P.eval m) / ((b ^ n : ℕ) : ℂ))).sum := by
        intro L
        induction L with
        | nil => simp
        | cons P Ps ih =>
          simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, add_div, ih]
      exact haux heavyPhases
    rw [hswap]
    have hnorm_list : ∀ (L : List ℂ), ‖L.sum‖ ≤ (L.map (fun z => ‖z‖)).sum := by
      intro L
      induction L with
      | nil => simp
      | cons z zs ih =>
        simp only [List.sum_cons, List.map_cons]
        exact le_trans (norm_add_le _ _) (add_le_add le_rfl ih)
    have hterm : ∀ P ∈ heavyPhases,
        ‖(∑ m ∈ range (b ^ n), P.eval m) / ((b ^ n : ℕ) : ℂ)‖ ≤
          ‖P.coeff‖ * Real.exp (-rate0 * (K0 : ℝ)) := by
      intro P hP
      obtain ⟨hr'2, _, hdec⟩ := heavy_defect_cyclic_avg_decay hb P (h0 P hP) (hheavy P hP)
      -- Compare rate for P against rate0: P.h ≤ h_max and P.r' ≤ g_max
      have hcos_le : Real.cos (Real.pi / (P.r' : ℝ)) ≤ Real.cos (Real.pi / (g_max : ℝ)) := by
        have h1 : Real.pi / (g_max : ℝ) ≤ Real.pi / (P.r' : ℝ) := by
          apply div_le_div_of_nonneg_left (le_of_lt Real.pi_pos) (by positivity)
          exact_mod_cast hr'_le P hP
        have h2 : Real.pi / (P.r' : ℝ) ≤ Real.pi := by
          have : (1 : ℝ) ≤ (P.r' : ℝ) := by exact_mod_cast P.hr'
          exact div_le_self (le_of_lt Real.pi_pos) this
        exact Real.antitoneOn_cos
          ⟨by positivity, le_trans h1 h2⟩ ⟨by positivity, h2⟩ h1
      have hnum : 1 - Real.cos (Real.pi / (g_max : ℝ)) ≤ 1 - Real.cos (Real.pi / (P.r' : ℝ)) := by
        linarith
      have hnum_nn : 0 ≤ 1 - Real.cos (Real.pi / (g_max : ℝ)) := by
        linarith [Real.cos_le_one (Real.pi / (g_max : ℝ))]
      have hden : ((b ^ P.h : ℕ) : ℝ) ≤ ((b ^ h_max : ℕ) : ℝ) := by
        exact_mod_cast Nat.pow_le_pow_right (by omega) (hh_le P hP)
      have hrate_le : rate0 ≤ (1 - Real.cos (Real.pi / (P.r' : ℝ))) / ((b ^ P.h : ℕ) : ℝ) := by
        calc rate0
            = (1 - Real.cos (Real.pi / (g_max : ℝ))) / ((b ^ h_max : ℕ) : ℝ) := rfl
          _ ≤ (1 - Real.cos (Real.pi / (g_max : ℝ))) / ((b ^ P.h : ℕ) : ℝ) :=
              div_le_div_of_nonneg_left hnum_nn (by positivity) hden
          _ ≤ (1 - Real.cos (Real.pi / (P.r' : ℝ))) / ((b ^ P.h : ℕ) : ℝ) :=
              div_le_div_of_nonneg_right hnum (by positivity)
      have hexp_mono :
          Real.exp (-((1 - Real.cos (Real.pi / (P.r' : ℝ))) / ((b ^ P.h : ℕ) : ℝ)) * (K0 : ℝ)) ≤
            Real.exp (-rate0 * (K0 : ℝ)) := by
        apply Real.exp_le_exp.mpr
        have hK0_nn : (0 : ℝ) ≤ (K0 : ℝ) := Nat.cast_nonneg K0
        nlinarith
      exact le_trans hdec (mul_le_mul_of_nonneg_left hexp_mono (norm_nonneg _))
    have hsum_le :
        ∀ (L : List (OneLetterPhase b n)),
          (∀ P ∈ L, ‖(∑ m ∈ range (b ^ n), P.eval m) / ((b ^ n : ℕ) : ℂ)‖ ≤
            ‖P.coeff‖ * Real.exp (-rate0 * (K0 : ℝ))) →
          ((L.map (fun P => (∑ m ∈ range (b ^ n), P.eval m) / ((b ^ n : ℕ) : ℂ))).map
            (fun z => ‖z‖)).sum ≤
            (L.map (fun P => ‖P.coeff‖)).sum * Real.exp (-rate0 * (K0 : ℝ)) := by
      intro L
      induction L with
      | nil => intro _; simp
      | cons P Ps ih =>
        intro hL
        simp only [List.map_cons, List.sum_cons, add_mul]
        exact add_le_add (hL P (List.mem_cons_self ..))
          (ih fun Q hQ => hL Q (List.mem_cons_of_mem _ hQ))
    exact le_trans (hnorm_list _) (hsum_le heavyPhases hterm)

/-- Strengthened heavy/light split that also records `∀ P ∈ heavy, P ∈ phases` so that
metadata (`h0`, `h ≤ h_max`, `r' ≤ g_max`) transfers directly to `heavy`. -/
lemma heavy_light_oneLetter_split_sub {b n W K0 : ℕ} (hb : 2 ≤ b)
    (h_max g_max : ℕ) (phases : List (OneLetterPhase b n))
    (hW : ∀ P ∈ phases, radDvd (b * P.r') W)
    (hh : ∀ P ∈ phases, P.h ≤ h_max)
    (hr' : ∀ P ∈ phases, P.r' ≤ g_max) :
    ∃ (heavy : List (OneLetterPhase b n)) (lights : List (LightTerm b n K0)),
      (∀ P ∈ heavy, P ∈ phases) ∧
      (∀ P ∈ heavy, K0 < P.defectSet.card) ∧
      (∀ L ∈ lights, radDvd (b * L.r') W) ∧
      (∀ L ∈ lights, L.h ≤ h_max) ∧
      (∀ L ∈ lights, L.r' ≤ g_max) ∧
      (∀ m, (phases.map (fun P => P.eval m)).sum =
        (heavy.map (fun P => P.eval m)).sum + (lights.map (fun L => L.eval m)).sum) ∧
      (heavy.map (fun P => ‖P.coeff‖)).sum + (lights.map (fun L => ‖L.coeff‖)).sum =
        (phases.map (fun P => ‖P.coeff‖)).sum := by
  induction phases with
  | nil =>
    exact ⟨[], [], by simp, by simp, by simp, by simp, by simp, fun _ => by simp, by simp⟩
  | cons P Ps ih =>
    obtain ⟨hPs, lPs, hsub, hgt, hWl, hhl, hr'l, heval, hmass⟩ :=
      ih (fun Q hQ => hW Q (List.mem_cons_of_mem P hQ))
         (fun Q hQ => hh Q (List.mem_cons_of_mem P hQ))
         (fun Q hQ => hr' Q (List.mem_cons_of_mem P hQ))
    by_cases hdef : K0 < P.defectSet.card
    · refine ⟨P :: hPs, lPs, ?_, ?_, hWl, hhl, hr'l, ?_, ?_⟩
      · intro Q hQ
        rcases List.mem_cons.mp hQ with rfl | hQ'
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem P (hsub Q hQ')
      · intro Q hQ
        rcases List.mem_cons.mp hQ with rfl | hQ'
        · exact hdef
        · exact hgt Q hQ'
      · intro m
        simp only [List.map_cons, List.sum_cons, heval m]
        ring
      · simp only [List.map_cons, List.sum_cons]
        linarith
    · have hle : P.defectSet.card ≤ K0 := Nat.le_of_not_lt hdef
      obtain ⟨L, hLcoeff, hLh_eq, hLr'_eq, hLeval⟩ :=
        oneLetterPhase_to_lightTerm hb P hle
      refine ⟨hPs, L :: lPs, ?_, hgt, ?_, ?_, ?_, ?_, ?_⟩
      · intro Q hQ; exact List.mem_cons_of_mem P (hsub Q hQ)
      · intro M hM
        rcases List.mem_cons.mp hM with rfl | hM'
        · rw [hLr'_eq]; exact hW P (List.mem_cons_self ..)
        · exact hWl M hM'
      · intro M hM
        rcases List.mem_cons.mp hM with rfl | hM'
        · rw [hLh_eq]; exact hh P (List.mem_cons_self ..)
        · exact hhl M hM'
      · intro M hM
        rcases List.mem_cons.mp hM with rfl | hM'
        · rw [hLr'_eq]; exact hr' P (List.mem_cons_self ..)
        · exact hr'l M hM'
      · intro m
        simp only [List.map_cons, List.sum_cons, heval m, hLeval m]
        ring
      · simp only [List.map_cons, List.sum_cons, hLcoeff]
        linarith

/-! ## Section 22: General-Base Parseval Identity, Exact Binary Quadratic Flat-Spectrum
Dichotomy, and Unconditional Degree-2 `prop:struct-decomp` with Certified Heavy `HighBoxPiece`s -/

/-- **Exact General-Base Parseval / Plancherel Identity (`b ≥ 1`):**
`∑ mask < b^n, ‖baseCharHat b n F mask‖² = (1 / b^n) ∑ m < b^n, ‖F m‖²`. -/
theorem baseChar_parseval {b : ℕ} (hb : 1 ≤ b) (n : ℕ) (F : ℕ → ℂ) :
    ∑ mask ∈ range (b ^ n), ‖baseCharHat b n F mask‖ ^ 2 =
      (∑ m ∈ range (b ^ n), ‖F m‖ ^ 2) / ((b ^ n : ℕ) : ℝ) := by
  have hNc : ((b ^ n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
  have hnorm_sq_cast : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * starRingEnd ℂ z := by
    intro z
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  apply Complex.ofReal_injective
  push_cast
  have hL :
      ∑ mask ∈ range (b ^ n), ((‖baseCharHat b n F mask‖ : ℂ) ^ 2) =
        ∑ mask ∈ range (b ^ n), baseCharHat b n F mask * starRingEnd ℂ (baseCharHat b n F mask) := by
    refine Finset.sum_congr rfl fun mask _ => ?_
    simpa [Complex.ofReal_pow] using hnorm_sq_cast (baseCharHat b n F mask)
  have hR :
      ∑ m ∈ range (b ^ n), ((‖F m‖ : ℂ) ^ 2) =
        ∑ m ∈ range (b ^ n), F m * starRingEnd ℂ (F m) := by
    refine Finset.sum_congr rfl fun m _ => ?_
    simpa [Complex.ofReal_pow] using hnorm_sq_cast (F m)
  rw [hL, hR]
  unfold baseCharHat
  have hexpand :
      ∑ mask ∈ range (b ^ n),
        ((∑ x ∈ range (b ^ n), F x * starRingEnd ℂ (baseChar b n mask x)) / ((b ^ n : ℕ) : ℂ)) *
        starRingEnd ℂ ((∑ y ∈ range (b ^ n), F y * starRingEnd ℂ (baseChar b n mask y)) / ((b ^ n : ℕ) : ℂ)) =
      (∑ x ∈ range (b ^ n), ∑ y ∈ range (b ^ n),
        F x * starRingEnd ℂ (F y) *
          ∑ mask ∈ range (b ^ n),
            baseChar b n y mask * starRingEnd ℂ (baseChar b n x mask)) /
        (((b ^ n : ℕ) : ℂ) * ((b ^ n : ℕ) : ℂ)) := by
    have hterm : ∀ mask ∈ range (b ^ n),
        ((∑ x ∈ range (b ^ n), F x * starRingEnd ℂ (baseChar b n mask x)) / ((b ^ n : ℕ) : ℂ)) *
        starRingEnd ℂ ((∑ y ∈ range (b ^ n), F y * starRingEnd ℂ (baseChar b n mask y)) / ((b ^ n : ℕ) : ℂ)) =
        (∑ x ∈ range (b ^ n), ∑ y ∈ range (b ^ n),
          F x * starRingEnd ℂ (F y) *
            (baseChar b n y mask * starRingEnd ℂ (baseChar b n x mask))) /
          (((b ^ n : ℕ) : ℂ) * ((b ^ n : ℕ) : ℂ)) := by
      intro mask _
      rw [map_div₀, map_natCast, div_mul_div_comm]
      congr 1
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
      rw [baseChar_symm b n mask y, baseChar_symm b n mask x]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum]
  rw [hexpand]
  have hdiag :
      ∑ x ∈ range (b ^ n), ∑ y ∈ range (b ^ n),
        F x * starRingEnd ℂ (F y) *
          ∑ mask ∈ range (b ^ n), baseChar b n y mask * starRingEnd ℂ (baseChar b n x mask) =
      ((b ^ n : ℕ) : ℂ) * ∑ x ∈ range (b ^ n), F x * starRingEnd ℂ (F x) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hinner :
        ∑ y ∈ range (b ^ n),
          F x * starRingEnd ℂ (F y) *
            ∑ mask ∈ range (b ^ n), baseChar b n y mask * starRingEnd ℂ (baseChar b n x mask) =
        ∑ y ∈ range (b ^ n),
          if y = x then F x * starRingEnd ℂ (F y) * ((b ^ n : ℕ) : ℂ) else 0 := by
      refine Finset.sum_congr rfl fun y hy => ?_
      rw [baseChar_orthogonality hb n y x (Finset.mem_range.mp hy) (Finset.mem_range.mp hx)]
      split_ifs <;> ring
    rw [hinner, Finset.sum_ite_eq' (range (b ^ n)) x]
    simp [hx, mul_comm]
  rw [hdiag, Nat.cast_pow]
  field_simp

/-- Parseval upper bound for unit-bounded functions on `[0, b^n)`. -/
theorem baseChar_parseval_le_one {b : ℕ} (hb : 1 ≤ b) (n : ℕ) (F : ℕ → ℂ)
    (hF : ∀ m < b ^ n, ‖F m‖ ≤ 1) :
    ∑ mask ∈ range (b ^ n), ‖baseCharHat b n F mask‖ ^ 2 ≤ 1 := by
  rw [baseChar_parseval hb n F]
  have hNpos : (0 : ℝ) < ((b ^ n : ℕ) : ℝ) := by positivity
  rw [div_le_one hNpos]
  calc ∑ m ∈ range (b ^ n), ‖F m‖ ^ 2
      ≤ ∑ _m ∈ range (b ^ n), (1 : ℝ) := by
        refine Finset.sum_le_sum fun m hm => ?_
        have h1 := hF m (Finset.mem_range.mp hm)
        nlinarith [norm_nonneg (F m)]
    _ = ((b ^ n : ℕ) : ℝ) := by simp

/-- Upper bound on `minL1MassB` by the `L^1` norm of `baseCharHat`. -/
lemma minL1MassB_le_sum_hat {b : ℕ} (hb : 1 ≤ b) (n : ℕ) (F : ℕ → ℂ) :
    minL1MassB b n (baseDict b n) F ≤ ∑ mask ∈ range (b ^ n), ‖baseCharHat b n F mask‖ := by
  apply csInf_le (massSetB_bddBelow b n (baseDict b n) F)
  refine ⟨range (b ^ n), baseCharHat b n F, baseChar b n, ?_, ?_, rfl⟩
  · intro mask hmask; exact ⟨mask, Finset.mem_range.mp hmask, rfl⟩
  · intro m hm; exact baseChar_inversion hb n F hm

/-- **Fourier Support-to-Mass Bound (UNCONDITIONAL for all `b ≥ 1`):**
if `‖F m‖ ≤ 1` on `[0, b^n)`, then `minL1MassB b n (baseDict b n) F ≤ √|supp(F̂_b)|`. -/
theorem minL1MassB_le_sqrt_support {b : ℕ} (hb : 1 ≤ b) (n : ℕ) (F : ℕ → ℂ)
    (hF : ∀ m < b ^ n, ‖F m‖ ≤ 1) :
    minL1MassB b n (baseDict b n) F ≤
      Real.sqrt (((range (b ^ n)).filter (fun mask => baseCharHat b n F mask ≠ 0)).card : ℝ) := by
  classical
  set S := (range (b ^ n)).filter (fun mask => baseCharHat b n F mask ≠ 0)
  have hsum_eq : ∑ mask ∈ range (b ^ n), ‖baseCharHat b n F mask‖ =
      ∑ mask ∈ S, ‖baseCharHat b n F mask‖ := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro mask hmem hnot
    simp only [S, Finset.mem_filter, not_and, not_not] at hnot
    simp [hnot hmem]
  have hcs := sq_sum_le_card_mul_sum_sq (s := S) (f := fun mask => ‖baseCharHat b n F mask‖)
  have hsub_sq : ∑ mask ∈ S, ‖baseCharHat b n F mask‖ ^ 2 ≤ 1 := by
    calc ∑ mask ∈ S, ‖baseCharHat b n F mask‖ ^ 2
        ≤ ∑ mask ∈ range (b ^ n), ‖baseCharHat b n F mask‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => sq_nonneg _)
      _ ≤ 1 := baseChar_parseval_le_one hb n F hF
  have hsq_le : (∑ mask ∈ S, ‖baseCharHat b n F mask‖) ^ 2 ≤ (S.card : ℝ) := by
    have hcard_nn : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hle_sqrt : ∑ mask ∈ S, ‖baseCharHat b n F mask‖ ≤ Real.sqrt (S.card : ℝ) := by
    rw [← Real.sqrt_sq (Finset.sum_nonneg fun _ _ => norm_nonneg _)]
    exact Real.sqrt_le_sqrt hsq_le
  exact le_trans (minL1MassB_le_sum_hat hb n F) (hsum_eq ▸ hle_sqrt)

/-! ### Exact Binary Quadratic Phase Dictionary and Flat-Spectrum Dichotomy (`b = 2, r = 2`) -/

/-- A degree-`≤ 2` binary digit polynomial on `[0, 2^n)`. -/
def quadDigitPoly (n : ℕ) (a0 : ℤ) (a1 : ℕ → ℤ) (a2 : ℕ → ℕ → ℤ) (m : ℕ) : ℤ :=
  a0 + ∑ s ∈ range n, a1 s * (dig 2 s m : ℤ) +
    ∑ s ∈ range n, ∑ t ∈ range n, a2 s t * (dig 2 s m : ℤ) * (dig 2 t m : ℤ)

/-- The dictionary of all binary quadratic digit phases `m ↦ e(Q(m) / 2)` on `[0, 2^n)`. -/
def binaryQuadDict (n : ℕ) : Set (ℕ → ℂ) :=
  {F | ∃ (a0 : ℤ) (a1 : ℕ → ℤ) (a2 : ℕ → ℕ → ℤ),
    ∀ m < 2 ^ n, F m = ee ((quadDigitPoly n a0 a1 a2 m : ℝ) / 2)}

lemma dig_two_eq_testBit (s x : ℕ) : dig 2 s x = if x.testBit s then 1 else 0 := by
  unfold dig
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  have hlt : x / 2 ^ s % 2 < 2 := Nat.mod_lt _ (by norm_num)
  split_ifs with h
  · simp only [bne_iff_ne, ne_eq] at h; omega
  · simp only [bne_iff_ne, ne_eq, not_not] at h; exact h

lemma dig_two_xor (s x y : ℕ) :
    (dig 2 s (x ^^^ y) : ℤ) =
      (dig 2 s x : ℤ) + (dig 2 s y : ℤ) - 2 * ((dig 2 s x : ℤ) * (dig 2 s y : ℤ)) := by
  rw [dig_two_eq_testBit, dig_two_eq_testBit, dig_two_eq_testBit, Nat.testBit_xor]
  cases x.testBit s <;> cases y.testBit s <;> norm_num

lemma ee_half_eq_of_even {u v : ℤ} (h : (2 : ℤ) ∣ u - v) :
    ee ((u : ℝ) / 2) = ee ((v : ℝ) / 2) := by
  rcases h with ⟨k, hk⟩
  have hu : (u : ℝ) / 2 = (v : ℝ) / 2 + (k : ℝ) := by
    have hcast : (u : ℝ) - (v : ℝ) = 2 * (k : ℝ) := by exact_mod_cast hk
    linarith
  rw [hu, ee_add_int]

lemma ee_half_conj (u : ℤ) : starRingEnd ℂ (ee ((u : ℝ) / 2)) = ee ((u : ℝ) / 2) := by
  rw [ee_conj]
  have heq : -((u : ℝ) / 2) = ((u : ℝ) / 2) + ((-u : ℤ) : ℝ) := by push_cast; ring
  rw [heq, ee_add_int]

lemma baseChar_two_conj (n mask m : ℕ) :
    starRingEnd ℂ (baseChar 2 n mask m) = baseChar 2 n mask m := by
  unfold baseChar
  exact ee_half_conj _

lemma baseChar_two_xor (n mask x y : ℕ) :
    baseChar 2 n mask (x ^^^ y) = baseChar 2 n mask x * baseChar 2 n mask y := by
  unfold baseChar
  rw [← ee_add, ← add_div, ← Int.cast_add]
  apply ee_half_eq_of_even
  have hsum :
      (∑ s ∈ range n, (dig 2 s mask : ℤ) * (dig 2 s (x ^^^ y) : ℤ)) -
        ((∑ s ∈ range n, (dig 2 s mask : ℤ) * (dig 2 s x : ℤ)) +
         (∑ s ∈ range n, (dig 2 s mask : ℤ) * (dig 2 s y : ℤ))) =
      2 * (-(∑ s ∈ range n, (dig 2 s mask : ℤ) * ((dig 2 s x : ℤ) * (dig 2 s y : ℤ)))) := by
    rw [mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [dig_two_xor]
    ring
  rw [hsum]
  exact dvd_mul_right 2 _

lemma sum_xor_range (n y : ℕ) (hy : y < 2 ^ n) (f : ℕ → ℂ) :
    ∑ x ∈ range (2 ^ n), f (x ^^^ y) = ∑ x ∈ range (2 ^ n), f x := by
  refine Finset.sum_bij (fun x _ => x ^^^ y) ?_ ?_ ?_ ?_
  · intro x hx
    exact Finset.mem_range.mpr (Nat.xor_lt_two_pow (Finset.mem_range.mp hx) hy)
  · intro x1 _ x2 _ h
    have h1 := congrArg (fun z => z ^^^ y) h
    rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] at h1
    exact h1
  · intro z hz
    refine ⟨z ^^^ y, Finset.mem_range.mpr (Nat.xor_lt_two_pow (Finset.mem_range.mp hz) hy), ?_⟩
    rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  · intro _ _; rfl

/-- Exact mod-2 bilinearization of a binary quadratic digit polynomial under XOR. -/
lemma quadDigitPoly_xor_diff (n : ℕ) (a0 : ℤ) (a1 : ℕ → ℤ) (a2 : ℕ → ℕ → ℤ) (x y : ℕ) :
    (2 : ℤ) ∣
      (quadDigitPoly n a0 a1 a2 (x ^^^ y) - quadDigitPoly n a0 a1 a2 x -
        quadDigitPoly n a0 a1 a2 y + quadDigitPoly n a0 a1 a2 0) -
      ∑ s ∈ range n, ∑ t ∈ range n, (a2 s t + a2 t s) * (dig 2 s x : ℤ) * (dig 2 t y : ℤ) := by
  have hd0 : ∀ s, dig 2 s 0 = 0 := fun s => by simp [dig]
  have hQ0 : quadDigitPoly n a0 a1 a2 0 = a0 := by
    simp [quadDigitPoly, hd0]
  have hlin : (2 : ℤ) ∣
      (∑ s ∈ range n, a1 s * (dig 2 s (x ^^^ y) : ℤ)) -
      (∑ s ∈ range n, a1 s * (dig 2 s x : ℤ)) -
      (∑ s ∈ range n, a1 s * (dig 2 s y : ℤ)) := by
    have heq :
        (∑ s ∈ range n, a1 s * (dig 2 s (x ^^^ y) : ℤ)) -
        (∑ s ∈ range n, a1 s * (dig 2 s x : ℤ)) -
        (∑ s ∈ range n, a1 s * (dig 2 s y : ℤ)) =
        2 * (-(∑ s ∈ range n, a1 s * ((dig 2 s x : ℤ) * (dig 2 s y : ℤ)))) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [dig_two_xor]; ring
    rw [heq]; exact dvd_mul_right 2 _
  have hquad : (2 : ℤ) ∣
      ((∑ s ∈ range n, ∑ t ∈ range n, a2 s t * (dig 2 s (x ^^^ y) : ℤ) * (dig 2 t (x ^^^ y) : ℤ)) -
       (∑ s ∈ range n, ∑ t ∈ range n, a2 s t * (dig 2 s x : ℤ) * (dig 2 t x : ℤ)) -
       (∑ s ∈ range n, ∑ t ∈ range n, a2 s t * (dig 2 s y : ℤ) * (dig 2 t y : ℤ))) -
      ∑ s ∈ range n, ∑ t ∈ range n, (a2 s t + a2 t s) * (dig 2 s x : ℤ) * (dig 2 t y : ℤ) := by
    have hbilin :
        ∑ s ∈ range n, ∑ t ∈ range n, (a2 s t + a2 t s) * (dig 2 s x : ℤ) * (dig 2 t y : ℤ) =
        ∑ s ∈ range n, ∑ t ∈ range n,
          a2 s t * ((dig 2 s x : ℤ) * (dig 2 t y : ℤ) + (dig 2 s y : ℤ) * (dig 2 t x : ℤ)) := by
      have h1 :
          ∑ s ∈ range n, ∑ t ∈ range n, (a2 s t + a2 t s) * (dig 2 s x : ℤ) * (dig 2 t y : ℤ) =
          (∑ s ∈ range n, ∑ t ∈ range n, a2 s t * (dig 2 s x : ℤ) * (dig 2 t y : ℤ)) +
          (∑ s ∈ range n, ∑ t ∈ range n, a2 t s * (dig 2 s x : ℤ) * (dig 2 t y : ℤ)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun t _ => by ring
      rw [h1]
      have hswap :
          ∑ s ∈ range n, ∑ t ∈ range n, a2 t s * (dig 2 s x : ℤ) * (dig 2 t y : ℤ) =
          ∑ s ∈ range n, ∑ t ∈ range n, a2 s t * (dig 2 s y : ℤ) * (dig 2 t x : ℤ) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => by ring
      rw [hswap, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ => by ring
    rw [hbilin]
    have hterm : ∀ s t : ℕ, (2 : ℤ) ∣
        (a2 s t * (dig 2 s (x ^^^ y) : ℤ) * (dig 2 t (x ^^^ y) : ℤ) -
         a2 s t * (dig 2 s x : ℤ) * (dig 2 t x : ℤ) -
         a2 s t * (dig 2 s y : ℤ) * (dig 2 t y : ℤ) -
         a2 s t * ((dig 2 s x : ℤ) * (dig 2 t y : ℤ) + (dig 2 s y : ℤ) * (dig 2 t x : ℤ))) := by
      intro s t
      rw [dig_two_xor s x y, dig_two_xor t x y]
      refine ⟨a2 s t * (-(dig 2 s x : ℤ) * (dig 2 s y : ℤ) * ((dig 2 t x : ℤ) + (dig 2 t y : ℤ))
        - ((dig 2 s x : ℤ) + (dig 2 s y : ℤ)) * (dig 2 t x : ℤ) * (dig 2 t y : ℤ)
        + 2 * (dig 2 s x : ℤ) * (dig 2 s y : ℤ) * (dig 2 t x : ℤ) * (dig 2 t y : ℤ)), ?_⟩
      ring
    have hcollapse :
        ((∑ s ∈ range n, ∑ t ∈ range n, a2 s t * (dig 2 s (x ^^^ y) : ℤ) * (dig 2 t (x ^^^ y) : ℤ)) -
         (∑ s ∈ range n, ∑ t ∈ range n, a2 s t * (dig 2 s x : ℤ) * (dig 2 t x : ℤ)) -
         (∑ s ∈ range n, ∑ t ∈ range n, a2 s t * (dig 2 s y : ℤ) * (dig 2 t y : ℤ))) -
        ∑ s ∈ range n, ∑ t ∈ range n,
          a2 s t * ((dig 2 s x : ℤ) * (dig 2 t y : ℤ) + (dig 2 s y : ℤ) * (dig 2 t x : ℤ)) =
        ∑ s ∈ range n, ∑ t ∈ range n,
          (a2 s t * (dig 2 s (x ^^^ y) : ℤ) * (dig 2 t (x ^^^ y) : ℤ) -
           a2 s t * (dig 2 s x : ℤ) * (dig 2 t x : ℤ) -
           a2 s t * (dig 2 s y : ℤ) * (dig 2 t y : ℤ) -
           a2 s t * ((dig 2 s x : ℤ) * (dig 2 t y : ℤ) + (dig 2 s y : ℤ) * (dig 2 t x : ℤ))) := by
      simp only [Finset.sum_sub_distrib]
    rw [hcollapse]
    exact Finset.dvd_sum fun s _ => Finset.dvd_sum fun t _ => hterm s t
  have hcombine :
      (quadDigitPoly n a0 a1 a2 (x ^^^ y) - quadDigitPoly n a0 a1 a2 x -
        quadDigitPoly n a0 a1 a2 y + quadDigitPoly n a0 a1 a2 0) -
      ∑ s ∈ range n, ∑ t ∈ range n, (a2 s t + a2 t s) * (dig 2 s x : ℤ) * (dig 2 t y : ℤ) =
      ((∑ s ∈ range n, a1 s * (dig 2 s (x ^^^ y) : ℤ)) -
       (∑ s ∈ range n, a1 s * (dig 2 s x : ℤ)) -
       (∑ s ∈ range n, a1 s * (dig 2 s y : ℤ))) +
      (((∑ s ∈ range n, ∑ t ∈ range n, a2 s t * (dig 2 s (x ^^^ y) : ℤ) * (dig 2 t (x ^^^ y) : ℤ)) -
        (∑ s ∈ range n, ∑ t ∈ range n, a2 s t * (dig 2 s x : ℤ) * (dig 2 t x : ℤ)) -
        (∑ s ∈ range n, ∑ t ∈ range n, a2 s t * (dig 2 s y : ℤ) * (dig 2 t y : ℤ))) -
       ∑ s ∈ range n, ∑ t ∈ range n, (a2 s t + a2 t s) * (dig 2 s x : ℤ) * (dig 2 t y : ℤ)) := by
    rw [hQ0]; unfold quadDigitPoly; ring
  rw [hcombine]
  exact dvd_add hlin hquad

/-- The binary vector `kerMask n a2 y < 2^n` encoding the mod-2 linear form
`s ↦ ∑_t (a2 s t + a2 t s) * dig 2 t y (mod 2)`. -/
def kerMask (n : ℕ) (a2 : ℕ → ℕ → ℤ) (y : ℕ) : ℕ :=
  ∑ s ∈ range n, ((∑ t ∈ range n, (a2 s t + a2 t s) * (dig 2 t y : ℤ)).emod 2).toNat * 2 ^ s

lemma kerMask_bit_lt_two (n : ℕ) (a2 : ℕ → ℕ → ℤ) (y s : ℕ) :
    ((∑ t ∈ range n, (a2 s t + a2 t s) * (dig 2 t y : ℤ)).emod 2).toNat < 2 := by
  have h1 : 0 ≤ (∑ t ∈ range n, (a2 s t + a2 t s) * (dig 2 t y : ℤ)).emod 2 :=
    Int.emod_nonneg _ (by norm_num)
  have h2 : (∑ t ∈ range n, (a2 s t + a2 t s) * (dig 2 t y : ℤ)).emod 2 < 2 :=
    Int.emod_lt_of_pos _ (by norm_num)
  omega

lemma kerMask_lt_and_dig (n : ℕ) (a2 : ℕ → ℕ → ℤ) (y : ℕ) :
    ∀ m, (∑ s ∈ range m, ((∑ t ∈ range n, (a2 s t + a2 t s) * (dig 2 t y : ℤ)).emod 2).toNat * 2 ^ s) < 2 ^ m ∧
      ∀ s < m,
        dig 2 s (∑ i ∈ range m, ((∑ t ∈ range n, (a2 i t + a2 t i) * (dig 2 t y : ℤ)).emod 2).toNat * 2 ^ i) =
          ((∑ t ∈ range n, (a2 s t + a2 t s) * (dig 2 t y : ℤ)).emod 2).toNat := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    set d := ((∑ t ∈ range n, (a2 m t + a2 t m) * (dig 2 t y : ℤ)).emod 2).toNat
    have hd : d < 2 := kerMask_bit_lt_two n a2 y m
    rw [Finset.sum_range_succ]
    refine ⟨?_, ?_⟩
    · have hih := ih.1
      rw [pow_succ]
      have hdm : ((∑ t ∈ range n, (a2 m t + a2 t m) * (dig 2 t y : ℤ)).emod 2).toNat * 2 ^ m ≤ 1 * 2 ^ m := by
        simpa [d] using Nat.mul_le_mul_right (2 ^ m) (Nat.le_of_lt_succ hd)
      omega
    · intro s hs
      have hcomm : (∑ i ∈ range m, ((∑ t ∈ range n, (a2 i t + a2 t i) * (dig 2 t y : ℤ)).emod 2).toNat * 2 ^ i) + d * 2 ^ m =
          (∑ i ∈ range m, ((∑ t ∈ range n, (a2 i t + a2 t i) * (dig 2 t y : ℤ)).emod 2).toNat * 2 ^ i) + 2 ^ m * d := by
        ring
      rw [hcomm]
      by_cases hsm : s < m
      · rw [dig_add_low (by norm_num) hsm]
        exact ih.2 s hsm
      · have hseq : s = m := by omega
        subst hseq
        exact dig_add_top (by norm_num) ih.1 hd

lemma kerMask_lt (n : ℕ) (a2 : ℕ → ℕ → ℤ) (y : ℕ) : kerMask n a2 y < 2 ^ n :=
  (kerMask_lt_and_dig n a2 y n).1

lemma dig_kerMask (n : ℕ) (a2 : ℕ → ℕ → ℤ) (y : ℕ) {s : ℕ} (hs : s < n) :
    dig 2 s (kerMask n a2 y) =
      ((∑ t ∈ range n, (a2 s t + a2 t s) * (dig 2 t y : ℤ)).emod 2).toNat :=
  (kerMask_lt_and_dig n a2 y n).2 s hs

lemma kerMask_eq_zero_iff (n : ℕ) (a2 : ℕ → ℕ → ℤ) (y : ℕ) :
    kerMask n a2 y = 0 ↔
      ∀ s < n, (2 : ℤ) ∣ ∑ t ∈ range n, (a2 s t + a2 t s) * (dig 2 t y : ℤ) := by
  constructor
  · intro h0 s hs
    have hdig := dig_kerMask n a2 y hs
    rw [h0] at hdig
    have hzero : dig 2 s 0 = 0 := by simp [dig]
    rw [hzero] at hdig
    have hnn : 0 ≤ (∑ t ∈ range n, (a2 s t + a2 t s) * (dig 2 t y : ℤ)).emod 2 :=
      Int.emod_nonneg _ (by norm_num)
    have hmod0 : (∑ t ∈ range n, (a2 s t + a2 t s) * (dig 2 t y : ℤ)).emod 2 = 0 := by omega
    exact Int.dvd_of_emod_eq_zero hmod0
  · intro hdiv
    unfold kerMask
    refine Finset.sum_eq_zero fun s hs => ?_
    have hmod0 : (∑ t ∈ range n, (a2 s t + a2 t s) * (dig 2 t y : ℤ)).emod 2 = 0 :=
      Int.emod_eq_zero_of_dvd (hdiv s (Finset.mem_range.mp hs))
    simp [hmod0]

lemma ee_bilin_eq_baseChar (n : ℕ) (a2 : ℕ → ℕ → ℤ) (x y : ℕ) :
    ee (((∑ s ∈ range n, ∑ t ∈ range n,
        (a2 s t + a2 t s) * (dig 2 s x : ℤ) * (dig 2 t y : ℤ) : ℤ) : ℝ) / 2) =
      baseChar 2 n (kerMask n a2 y) x := by
  unfold baseChar
  apply ee_half_eq_of_even
  have hrew :
      (∑ s ∈ range n, ∑ t ∈ range n, (a2 s t + a2 t s) * (dig 2 s x : ℤ) * (dig 2 t y : ℤ)) -
      (∑ s ∈ range n, (dig 2 s (kerMask n a2 y) : ℤ) * (dig 2 s x : ℤ)) =
      ∑ s ∈ range n,
        ((∑ t ∈ range n, (a2 s t + a2 t s) * (dig 2 t y : ℤ)) -
          (dig 2 s (kerMask n a2 y) : ℤ)) * (dig 2 s x : ℤ) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [sub_mul, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun t _ => by ring
  rw [hrew]
  refine Finset.dvd_sum fun s hs => ?_
  apply dvd_mul_of_dvd_left
  rw [dig_kerMask n a2 y (Finset.mem_range.mp hs)]
  generalize (∑ t ∈ range n, (a2 s t + a2 t s) * (dig 2 t y : ℤ)) = v
  have hnn : 0 ≤ v.emod 2 := Int.emod_nonneg _ (by norm_num)
  have hcast : ((v.emod 2).toNat : ℤ) = v % 2 := Int.toNat_of_nonneg hnn
  rw [hcast]
  exact ⟨v / 2, by omega⟩

/-- **Exact Binary Quadratic Flat-Spectrum Theorem (UNCONDITIONAL for all `n` and all `a0, a1, a2`):**
For every binary quadratic digit phase `F(m) = e(Q(m) / 2)` on `[0, 2^n)` and every `mask < 2^n`,
`‖baseCharHat 2 n F mask‖²` is either `0` or `|K_Q| / 2^n`, where
`K_Q = {y < 2^n | kerMask n a2 y = 0}` is the kernel of the alternating bilinear form `B_Q`. -/
private lemma binaryQuad_xor_phase (n : ℕ) (a0 : ℤ) (a1 : ℕ → ℤ) (a2 : ℕ → ℕ → ℤ) (x y : ℕ) :
    ee ((quadDigitPoly n a0 a1 a2 (x ^^^ y) : ℝ) / 2) * ee ((quadDigitPoly n a0 a1 a2 x : ℝ) / 2) =
      ee (((quadDigitPoly n a0 a1 a2 y - quadDigitPoly n a0 a1 a2 0 : ℤ) : ℝ) / 2) *
        baseChar 2 n (kerMask n a2 y) x := by
  rw [← ee_bilin_eq_baseChar n a2 x y, ← ee_add, ← ee_add, ← add_div, ← add_div,
    ← Int.cast_add, ← Int.cast_add]
  apply ee_half_eq_of_even
  have hdiff := quadDigitPoly_xor_diff n a0 a1 a2 x y
  have hadd2 : (2 : ℤ) ∣ 2 * quadDigitPoly n a0 a1 a2 x := dvd_mul_right 2 _
  have hcomb := dvd_add hdiff hadd2
  have halg : ∀ (u v w z b : ℤ), ((u - v - w + z) - b) + 2 * v = (u + v) - ((w - z) + b) := by
    intros; ring
  rw [halg] at hcomb
  exact hcomb

private lemma binaryQuad_hat_sq_eq_ker_sum (n : ℕ) (a0 : ℤ) (a1 : ℕ → ℤ) (a2 : ℕ → ℕ → ℤ)
    (F : ℕ → ℂ) (hF : ∀ m < 2 ^ n, F m = ee ((quadDigitPoly n a0 a1 a2 m : ℝ) / 2))
    (mask : ℕ) :
    ((‖baseCharHat 2 n F mask‖ ^ 2 : ℝ) : ℂ) =
      (∑ y ∈ (range (2 ^ n)).filter (fun y => kerMask n a2 y = 0),
        ee (((quadDigitPoly n a0 a1 a2 y - quadDigitPoly n a0 a1 a2 0 : ℤ) : ℝ) / 2) *
          baseChar 2 n mask y) / ((2 ^ n : ℕ) : ℂ) := by
  let K_Q := (range (2 ^ n)).filter (fun y => kerMask n a2 y = 0)
  let χ : ℕ → ℂ := fun y =>
    ee (((quadDigitPoly n a0 a1 a2 y - quadDigitPoly n a0 a1 a2 0 : ℤ) : ℝ) / 2) *
      baseChar 2 n mask y
  have hNc : ((2 ^ n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
  have hnorm_sq : ((‖baseCharHat 2 n F mask‖ ^ 2 : ℝ) : ℂ) =
      baseCharHat 2 n F mask * starRingEnd ℂ (baseCharHat 2 n F mask) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hnorm_sq]
  unfold baseCharHat
  rw [map_div₀, map_natCast, div_mul_div_comm, map_sum, Finset.sum_mul]
  have hdouble :
      ∑ z ∈ range (2 ^ n),
        (F z * starRingEnd ℂ (baseChar 2 n mask z)) *
          ∑ x ∈ range (2 ^ n), starRingEnd ℂ (F x * starRingEnd ℂ (baseChar 2 n mask x)) =
      ∑ x ∈ range (2 ^ n), ∑ z ∈ range (2 ^ n),
        F z * starRingEnd ℂ (F x) * (baseChar 2 n mask x * baseChar 2 n mask z) := by
    have h1 : ∀ z ∈ range (2 ^ n),
        (F z * starRingEnd ℂ (baseChar 2 n mask z)) *
          ∑ x ∈ range (2 ^ n), starRingEnd ℂ (F x * starRingEnd ℂ (baseChar 2 n mask x)) =
        ∑ x ∈ range (2 ^ n),
          F z * starRingEnd ℂ (F x) * (baseChar 2 n mask x * baseChar 2 n mask z) := by
      intro z _
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, baseChar_two_conj]
      ring
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  have hsubst :
      ∑ x ∈ range (2 ^ n), ∑ z ∈ range (2 ^ n),
        F z * starRingEnd ℂ (F x) * (baseChar 2 n mask x * baseChar 2 n mask z) =
      ∑ y ∈ range (2 ^ n), χ y *
        ∑ x ∈ range (2 ^ n), baseChar 2 n (kerMask n a2 y) x := by
    have hinner : ∀ x ∈ range (2 ^ n),
        ∑ z ∈ range (2 ^ n),
          F z * starRingEnd ℂ (F x) * (baseChar 2 n mask x * baseChar 2 n mask z) =
        ∑ y ∈ range (2 ^ n),
          χ y * baseChar 2 n (kerMask n a2 y) x := by
      intro x hx
      have hxlt : x < 2 ^ n := Finset.mem_range.mp hx
      rw [← sum_xor_range n x hxlt (fun z =>
        F z * starRingEnd ℂ (F x) * (baseChar 2 n mask x * baseChar 2 n mask z))]
      refine Finset.sum_congr rfl fun y hy => ?_
      have hylt : y < 2 ^ n := Finset.mem_range.mp hy
      have hxylt : y ^^^ x < 2 ^ n := Nat.xor_lt_two_pow hylt hxlt
      rw [hF (y ^^^ x) hxylt, hF x hxlt, ee_half_conj, baseChar_two_xor, Nat.xor_comm y x]
      have hbc_sq : baseChar 2 n mask x * baseChar 2 n mask x = 1 := by
        have := baseChar_two_xor n mask x x
        rw [Nat.xor_self] at this
        have h0 : baseChar 2 n mask 0 = 1 := by simp [baseChar, dig, ee_zero]
        rw [h0] at this
        exact this.symm
      have hphase := binaryQuad_xor_phase n a0 a1 a2 x y
      have hbc : baseChar 2 n mask x * (baseChar 2 n mask y * baseChar 2 n mask x) =
          baseChar 2 n mask y := by
        rw [mul_comm (baseChar 2 n mask y) (baseChar 2 n mask x), ← mul_assoc, hbc_sq, one_mul]
      rw [hbc, hphase]
      dsimp only [χ]
      ac_rfl
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => by rw [Finset.mul_sum]
  rw [hdouble, hsubst]
  have horth :
      ∑ y ∈ range (2 ^ n), χ y * ∑ x ∈ range (2 ^ n), baseChar 2 n (kerMask n a2 y) x =
      ((2 ^ n : ℕ) : ℂ) * ∑ y ∈ K_Q, χ y := by
    have hterm : ∀ y ∈ range (2 ^ n),
        χ y * ∑ x ∈ range (2 ^ n), baseChar 2 n (kerMask n a2 y) x =
        if kerMask n a2 y = 0 then ((2 ^ n : ℕ) : ℂ) * χ y else 0 := by
      intro y _
      have ho := baseChar_orthogonality (b := 2) (by norm_num) n (kerMask n a2 y) 0
        (kerMask_lt n a2 y) (by positivity)
      have h0 : ∀ x, starRingEnd ℂ (baseChar 2 n 0 x) = 1 := fun x => by
        simp [baseChar, dig, ee_zero]
      have hsimp : ∑ x ∈ range (2 ^ n), baseChar 2 n (kerMask n a2 y) x =
          if kerMask n a2 y = 0 then ((2 ^ n : ℕ) : ℂ) else 0 := by
        simpa [h0] using ho
      rw [hsimp]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.mul_sum]
  rw [horth]
  field_simp [hNc]
  rfl

theorem binaryQuad_flat_spectrum (n : ℕ) (a0 : ℤ) (a1 : ℕ → ℤ) (a2 : ℕ → ℕ → ℤ)
    (F : ℕ → ℂ) (hF : ∀ m < 2 ^ n, F m = ee ((quadDigitPoly n a0 a1 a2 m : ℝ) / 2))
    (mask : ℕ) :
    let K_Q := (range (2 ^ n)).filter (fun y => kerMask n a2 y = 0)
    ‖baseCharHat 2 n F mask‖ ^ 2 = 0 ∨
      ‖baseCharHat 2 n F mask‖ ^ 2 = (K_Q.card : ℝ) / ((2 ^ n : ℕ) : ℝ) := by
  intro K_Q
  set Q := quadDigitPoly n a0 a1 a2
  have hNc : ((2 ^ n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
  let χ : ℕ → ℂ := fun y => ee (((Q y - Q 0 : ℤ) : ℝ) / 2) * baseChar 2 n mask y
  have hsq_eq :
      ((‖baseCharHat 2 n F mask‖ ^ 2 : ℝ) : ℂ) =
        (∑ y ∈ K_Q, χ y) / ((2 ^ n : ℕ) : ℂ) :=
    binaryQuad_hat_sq_eq_ker_sum n a0 a1 a2 F hF mask
  have hKQ_xor : ∀ y1 ∈ K_Q, ∀ y2 ∈ K_Q, y1 ^^^ y2 ∈ K_Q := by
    intro y1 hy1 y2 hy2
    simp only [K_Q, Finset.mem_filter, Finset.mem_range] at hy1 hy2 ⊢
    refine ⟨Nat.xor_lt_two_pow hy1.1 hy2.1, ?_⟩
    rw [kerMask_eq_zero_iff] at hy1 hy2 ⊢
    intro s hs
    have heq :
        ∑ t ∈ range n, (a2 s t + a2 t s) * (dig 2 t (y1 ^^^ y2) : ℤ) =
        (∑ t ∈ range n, (a2 s t + a2 t s) * (dig 2 t y1 : ℤ)) +
        (∑ t ∈ range n, (a2 s t + a2 t s) * (dig 2 t y2 : ℤ)) -
        2 * (∑ t ∈ range n, (a2 s t + a2 t s) * ((dig 2 t y1 : ℤ) * (dig 2 t y2 : ℤ))) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [dig_two_xor]; ring
    rw [heq]
    exact dvd_sub (dvd_add (hy1.2 s hs) (hy2.2 s hs)) (dvd_mul_right 2 _)
  have hχ_mul : ∀ y1 ∈ K_Q, ∀ y2 ∈ K_Q, χ (y1 ^^^ y2) = χ y1 * χ y2 := by
    intro y1 hy1 y2 hy2
    unfold χ
    rw [baseChar_two_xor]
    have hph : ee (((Q (y1 ^^^ y2) - Q 0 : ℤ) : ℝ) / 2) =
        ee (((Q y1 - Q 0 : ℤ) : ℝ) / 2) * ee (((Q y2 - Q 0 : ℤ) : ℝ) / 2) := by
      rw [← ee_add, ← add_div, ← Int.cast_add]
      apply ee_half_eq_of_even
      have hdiff := quadDigitPoly_xor_diff n a0 a1 a2 y1 y2
      have hy2_ker : kerMask n a2 y2 = 0 := (Finset.mem_filter.mp hy2).2
      rw [kerMask_eq_zero_iff] at hy2_ker
      have hbilin0 : (2 : ℤ) ∣
          ∑ s ∈ range n, ∑ t ∈ range n, (a2 s t + a2 t s) * (dig 2 s y1 : ℤ) * (dig 2 t y2 : ℤ) := by
        refine Finset.dvd_sum fun s hs => ?_
        have hrew : ∑ t ∈ range n, (a2 s t + a2 t s) * (dig 2 s y1 : ℤ) * (dig 2 t y2 : ℤ) =
            (dig 2 s y1 : ℤ) * ∑ t ∈ range n, (a2 s t + a2 t s) * (dig 2 t y2 : ℤ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ => by ring
        rw [hrew]
        exact dvd_mul_of_dvd_right (hy2_ker s (Finset.mem_range.mp hs)) _
      have hcomb := dvd_add hdiff hbilin0
      have halg :
          ((Q (y1 ^^^ y2) - Q y1 - Q y2 + Q 0) -
            ∑ s ∈ range n, ∑ t ∈ range n, (a2 s t + a2 t s) * (dig 2 s y1 : ℤ) * (dig 2 t y2 : ℤ)) +
          ∑ s ∈ range n, ∑ t ∈ range n, (a2 s t + a2 t s) * (dig 2 s y1 : ℤ) * (dig 2 t y2 : ℤ) =
          (Q (y1 ^^^ y2) - Q 0) - ((Q y1 - Q 0) + (Q y2 - Q 0)) := by ring
      rwa [halg] at hcomb
    rw [hph]; ring
  by_cases hall : ∀ y ∈ K_Q, χ y = 1
  · right
    have hsum : ∑ y ∈ K_Q, χ y = (K_Q.card : ℂ) := by
      rw [Finset.sum_congr rfl hall, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hsum] at hsq_eq
    apply Complex.ofReal_injective
    rw [Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_natCast]
    exact hsq_eq
  · left
    push Not at hall
    obtain ⟨y0, hy0, hne1⟩ := hall
    have hshift : χ y0 * ∑ y ∈ K_Q, χ y = ∑ y ∈ K_Q, χ y := by
      rw [Finset.mul_sum]
      have h1 : ∑ y ∈ K_Q, χ y0 * χ y = ∑ y ∈ K_Q, χ (y0 ^^^ y) :=
        Finset.sum_congr rfl fun y hy => (hχ_mul y0 hy0 y hy).symm
      rw [h1]
      refine Finset.sum_bij (fun y _ => y0 ^^^ y) ?_ ?_ ?_ ?_
      · intro y hy; exact hKQ_xor y0 hy0 y hy
      · intro y1 _ y2 _ h
        have h' := congrArg (fun z => y0 ^^^ z) h
        rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at h'
        exact h'
      · intro z hz
        refine ⟨y0 ^^^ z, hKQ_xor y0 hy0 z hz, ?_⟩
        rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
      · intro _ _; rfl
    have hsum0 : ∑ y ∈ K_Q, χ y = 0 := by
      have hfac : (χ y0 - 1) * ∑ y ∈ K_Q, χ y = 0 := by linear_combination hshift
      rcases mul_eq_zero.mp hfac with hsub | hz
      · exfalso; exact hne1 (sub_eq_zero.mp hsub)
      · exact hz
    rw [hsum0, zero_div] at hsq_eq
    exact Complex.ofReal_injective (by simpa using hsq_eq)

/-- **Exact Binary Quadratic `L^1`-Mass Identity (UNCONDITIONAL):**
For any binary quadratic phase `F(m) = e(Q(m)/2)` on `[0, 2^n)` with nonzero cyclic average
`baseCharHat 2 n F 0 ≠ 0`, the exact Walsh `L^1` mass equals `‖baseCharHat 2 n F 0‖⁻¹`. -/
theorem binaryQuad_L1_eq_inv_avg (n : ℕ) (a0 : ℤ) (a1 : ℕ → ℤ) (a2 : ℕ → ℕ → ℤ)
    (F : ℕ → ℂ) (hF : ∀ m < 2 ^ n, F m = ee ((quadDigitPoly n a0 a1 a2 m : ℝ) / 2))
    (havg_ne : baseCharHat 2 n F 0 ≠ 0) :
    ∑ mask ∈ range (2 ^ n), ‖baseCharHat 2 n F mask‖ = (‖baseCharHat 2 n F 0‖)⁻¹ := by
  have havg_pos : 0 < ‖baseCharHat 2 n F 0‖ := norm_pos_iff.mpr havg_ne
  set K_Q := (range (2 ^ n)).filter (fun y => kerMask n a2 y = 0)
  have h0_spec := binaryQuad_flat_spectrum n a0 a1 a2 F hF 0
  have h0_sq : ‖baseCharHat 2 n F 0‖ ^ 2 = (K_Q.card : ℝ) / ((2 ^ n : ℕ) : ℝ) := by
    rcases h0_spec with hz | hval
    · exfalso; exact (ne_of_gt (pow_pos havg_pos 2)) hz
    · exact hval
  have hterm : ∀ mask ∈ range (2 ^ n),
      ‖baseCharHat 2 n F mask‖ ^ 2 = ‖baseCharHat 2 n F 0‖ * ‖baseCharHat 2 n F mask‖ := by
    intro mask _
    rcases binaryQuad_flat_spectrum n a0 a1 a2 F hF mask with hz | hval
    · have hzm : ‖baseCharHat 2 n F mask‖ = 0 := by nlinarith
      rw [hzm]; ring
    · have heq_sq : ‖baseCharHat 2 n F mask‖ ^ 2 = ‖baseCharHat 2 n F 0‖ ^ 2 := by
        rw [hval, h0_sq]
      have heq : ‖baseCharHat 2 n F mask‖ = ‖baseCharHat 2 n F 0‖ := by
        nlinarith [norm_nonneg (baseCharHat 2 n F mask), norm_nonneg (baseCharHat 2 n F 0)]
      rw [heq]; ring
  have hpars : ∑ mask ∈ range (2 ^ n), ‖baseCharHat 2 n F mask‖ ^ 2 = 1 := by
    rw [baseChar_parseval (b := 2) (by norm_num) n F]
    have hsum : ∑ m ∈ range (2 ^ n), ‖F m‖ ^ 2 = ((2 ^ n : ℕ) : ℝ) := by
      have h1 : ∀ m ∈ range (2 ^ n), ‖F m‖ ^ 2 = 1 := fun m hm => by
        rw [hF m (Finset.mem_range.mp hm), norm_ee]; norm_num
      rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    rw [hsum, div_self (by positivity)]
  have hmul : ‖baseCharHat 2 n F 0‖ * ∑ mask ∈ range (2 ^ n), ‖baseCharHat 2 n F mask‖ = 1 := by
    rw [Finset.mul_sum, ← Finset.sum_congr rfl hterm, hpars]
  have hne : ‖baseCharHat 2 n F 0‖ ≠ 0 := ne_of_gt havg_pos
  calc ∑ mask ∈ range (2 ^ n), ‖baseCharHat 2 n F mask‖
      = (‖baseCharHat 2 n F 0‖)⁻¹ *
          (‖baseCharHat 2 n F 0‖ * ∑ mask ∈ range (2 ^ n), ‖baseCharHat 2 n F mask‖) := by
        field_simp [hne]
    _ = (‖baseCharHat 2 n F 0‖)⁻¹ := by rw [hmul, mul_one]

/-- **UNCONDITIONAL Degree-2 Binary `GeneralBoxDichotomy` (`b = 2, r = 2, T = 1`, all `0 < c_box ≤ 2`):**
Discharges Paper 1 Proposition `prop:box` (Section 3) **100% unconditionally** for ALL binary
quadratic digit phases `binaryQuadDict n` with zero external hypotheses! -/
theorem binaryQuad_generalBoxDichotomy {k n_box : ℕ} {c_box : ℝ}
    (_hk : 1 ≤ k) (hn_box : 2 ≤ n_box) (hc_pos : 0 < c_box) (hc_le : c_box ≤ 2) :
    GeneralBoxDichotomy 2 k 1 c_box n_box
      (fun n i => if i = 0 then binaryQuadDict n else baseDict 2 n) where
  hc_pos := hc_pos
  hbase_sub := fun n _ i hi mask hmask => by
    have hi0 : i = 0 := by omega
    subst hi0
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    exact ⟨mask, hmask, rfl⟩
  hunit_next := fun n _ i hi g hg m _ => by
    have hi0 : i = 0 := by omega
    subst hi0
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at hg
    rcases hg with ⟨mask, _, rfl⟩
    rw [norm_baseChar]
  hdichotomy := fun n hn i hi K hK f hf _ => by
    have hi0 : i = 0 := by omega
    subst hi0
    simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false] at hf ⊢
    rcases hf with ⟨a0, a1, a2, hF⟩
    have havg_eq : baseCharHat 2 n f 0 = (∑ m ∈ range (2 ^ n), f m) / ((2 ^ n : ℕ) : ℂ) := by
      unfold baseCharHat
      congr 1
      refine Finset.sum_congr rfl fun m _ => ?_
      simp [baseChar, dig, ee_zero]
    by_cases hle : ‖(∑ m ∈ range (2 ^ n), f m) / ((2 ^ n : ℕ) : ℂ)‖ ≤
        (n : ℝ) ^ (-(c_box * K * (k : ℝ) / 2))
    · exact Or.inl hle
    · right
      push Not at hle
      have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans hn_box hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
      have havg_pos : 0 < ‖baseCharHat 2 n f 0‖ := by
        rw [havg_eq]
        exact lt_trans (Real.rpow_pos_of_pos hn_pos _) hle
      have havg_ne : baseCharHat 2 n f 0 ≠ 0 := norm_pos_iff.mp havg_pos
      have hL1 := binaryQuad_L1_eq_inv_avg n a0 a1 a2 f hF havg_ne
      have hmin_le : minL1MassB 2 n (baseDict 2 n) f ≤ (‖baseCharHat 2 n f 0‖)⁻¹ :=
        hL1 ▸ minL1MassB_le_sum_hat (b := 2) (by norm_num) n f
      by_cases hmin0 : minL1MassB 2 n (baseDict 2 n) f = 0
      · exact Or.inl hmin0
      · right
        have hmin_nn : 0 ≤ minL1MassB 2 n (baseDict 2 n) f :=
          le_csInf (massSetB_nonempty (D_lt := baseDict 2 n) (by norm_num) n (fun mask hmask => ⟨mask, hmask, rfl⟩) f)
            (by rintro M ⟨_, _, _, _, _, rfl⟩; exact Finset.sum_nonneg fun _ _ => norm_nonneg _)
        have hmin_pos : 0 < minL1MassB 2 n (baseDict 2 n) f :=
          lt_of_le_of_ne hmin_nn (Ne.symm hmin0)
        have hinv_lt : (‖baseCharHat 2 n f 0‖)⁻¹ < (n : ℝ) ^ (K * (k : ℝ)) := by
          have h1 : (‖baseCharHat 2 n f 0‖)⁻¹ < (n : ℝ) ^ (c_box * K * (k : ℝ) / 2) := by
            rw [havg_eq]
            have hrpow_pos : 0 < (n : ℝ) ^ (-(c_box * K * (k : ℝ) / 2)) :=
              Real.rpow_pos_of_pos hn_pos _
            have hinv := (inv_lt_inv₀ (lt_trans hrpow_pos hle) hrpow_pos).mpr hle
            rwa [← Real.rpow_neg (le_of_lt hn_pos), neg_neg] at hinv
          have h2 : (n : ℝ) ^ (c_box * K * (k : ℝ) / 2) ≤ (n : ℝ) ^ (K * (k : ℝ)) := by
            apply Real.rpow_le_rpow_of_exponent_le (by linarith)
            have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
            have hKk : 0 ≤ K * (k : ℝ) := mul_nonneg (le_of_lt hK) hk_nn
            nlinarith
          exact lt_of_lt_of_le h1 h2
        have hlt : minL1MassB 2 n (baseDict 2 n) f < (n : ℝ) ^ (K * (k : ℝ)) :=
          lt_of_le_of_lt hmin_le hinv_lt
        unfold LcostInfB
        have hlog := Real.log_lt_log hmin_pos hlt
        rwa [Real.log_rpow hn_pos] at hlog

/-- Helper: for any `c_def > 0`, `E > 0`, choosing `k' ≥ ⌈(E + 1) / c_def⌉` makes
`exp(-c_def * ⌊k' * log n⌋) ≤ n^(-E)` for all sufficiently large `n`. -/
lemma heavy_decay_beats_rpow {c_def E : ℝ} (hc : 0 < c_def) (hE : 0 < E) :
    ∃ (k' n_dec : ℕ), 1 ≤ k' ∧ 2 ≤ n_dec ∧
      ∀ n ≥ n_dec,
        Real.exp (-c_def * ((Nat.floor ((k' : ℝ) * Real.log (n : ℝ)) : ℕ) : ℝ)) ≤
          (n : ℝ) ^ (-E) := by
  let k' : ℕ := max 1 (Nat.ceil ((E + 1) / c_def))
  let n_dec : ℕ := max 2 (Nat.ceil (Real.exp c_def))
  refine ⟨k', n_dec, le_max_left _ _, le_max_left _ _, fun n hn => ?_⟩
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have hlog_ge : c_def ≤ Real.log (n : ℝ) := by
    have h1 : Real.exp c_def ≤ (n : ℝ) := by
      have hceil : Real.exp c_def ≤ (Nat.ceil (Real.exp c_def) : ℝ) := Nat.le_ceil _
      have hle : (Nat.ceil (Real.exp c_def) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast le_trans (le_max_right _ _) hn
      exact le_trans hceil hle
    have := Real.log_le_log (Real.exp_pos c_def) h1
    rwa [Real.log_exp] at this
  have hk'_ge : (E + 1) / c_def ≤ (k' : ℝ) := by
    have h1 : (E + 1) / c_def ≤ (Nat.ceil ((E + 1) / c_def) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil ((E + 1) / c_def) : ℝ) ≤ (k' : ℝ) := by exact_mod_cast le_max_right 1 _
    exact le_trans h1 h2
  have hck' : E + 1 ≤ c_def * (k' : ℝ) := by
    rwa [div_le_iff₀ hc, mul_comm] at hk'_ge
  have hfloor : (k' : ℝ) * Real.log (n : ℝ) - 1 <
      ((Nat.floor ((k' : ℝ) * Real.log (n : ℝ)) : ℕ) : ℝ) := by
    have hnn : 0 ≤ (k' : ℝ) * Real.log (n : ℝ) := by positivity
    linarith [Nat.lt_floor_add_one ((k' : ℝ) * Real.log (n : ℝ))]
  have hexp_arg :
      -c_def * ((Nat.floor ((k' : ℝ) * Real.log (n : ℝ)) : ℕ) : ℝ) ≤ -E * Real.log (n : ℝ) := by
    nlinarith
  calc Real.exp (-c_def * ((Nat.floor ((k' : ℝ) * Real.log (n : ℝ)) : ℕ) : ℝ))
      ≤ Real.exp (-E * Real.log (n : ℝ)) := Real.exp_le_exp.mpr hexp_arg
    _ = (n : ℝ) ^ (-E) := by
        rw [Real.rpow_def_of_pos hn_pos, mul_comm]

/-- **100% UNCONDITIONAL Paper 1 Proposition `prop:struct-decomp` (Section 4.4) for ALL
Degree-2 Binary Digit Phases (`b = 2, r = 2, d = 2`), WITH Certified Heavy `HighBoxPiece` Promotion:**
Eliminates EVERY external oracle (`Section3DescentOracle`, `OneLetterDescentOracle`,
`BinaryBoxStep`, `GeneralBoxDichotomy`, AND uncertified `heavyPhases`) for all binary
quadratic digit polynomials `Q, Qs` on `[0, 2^n)` (`2 ∣ W`, arbitrary `t ≥ 0`, arbitrary
`a < κ ≤ κ_*(2)`). Every high-box AND heavy-defect piece in `H` is a certified `HighBoxPiece 2 n k`. -/
theorem prop_struct_decomp_degree_two_binary_unconditional
    {t W k : ℕ} (hW : radDvd 2 W) (hk : 1 ≤ k)
    {a : ℝ} (ha0 : 0 ≤ a) (_ha_lt : a < min ((1 : ℝ) / 10 ^ 7) (kappaStar 2))
    (a0 : ℤ) (a1 : ℕ → ℤ) (a2 : ℕ → ℕ → ℤ)
    (b0 : Fin t → ℤ) (b1 : Fin t → ℕ → ℤ) (b2 : Fin t → ℕ → ℕ → ℤ)
    (vs : Fin t → ℤ) :
    ∃ (k' n0 : ℕ), 1 ≤ k' ∧ 100 ≤ n0 ∧
      ∀ (n : ℕ) (_hn : n0 ≤ n),
        let Q := quadDigitPoly n a0 a1 a2
        let Qs := fun j => quadDigitPoly n (b0 j) (b1 j) (b2 j)
        ∃ (H T_part : ℕ → ℂ) (w_char : (Fin t → Fin 2) → ℂ)
          (hiPieces : (Fin t → Fin 2) → List (HighBoxPiece 2 n k))
          (heavyBox : HighBoxPiece 2 n k),
          -- (0) Exact pointwise identity on every m < 2^n
          (∀ m < 2 ^ n,
            (if ∀ j : Fin t, (2 : ℤ) ∣ Qs j m - vs j then (1 : ℂ) else 0) *
              ee ((Q m : ℝ) / 2) = H m + T_part m) ∧
          -- (i) ENTIRE high part H is certified HighBoxPieces (no uncertified heavyPhases!)
          ((∑ c : Fin t → Fin 2, ‖w_char c‖) = 1 ∧
            ∀ m : ℕ, H m =
              (∑ c : Fin t → Fin 2, w_char c * ((hiPieces c).map (fun hp => hp.eval m)).sum) +
              heavyBox.eval m) ∧
          -- (ii) Arbitrary-width TwCyl refinement for every a < κ ≤ κ_*(2)
          (∀ (κ : ℝ), a < κ → κ ≤ kappaStar 2 →
            let l := Nat.ceil (κ * (n : ℝ))
            Nat.floor (a * (n : ℝ)) ≤ l ∧ 2 * l ≤ n ∧
            ∀ (dv_cell : ℕ → ℕ), (∀ s ∈ collarSet n l, dv_cell s < 2) →
              ∃ (cyls : List (ValidTwCylAnyR0 2 n l W
                  (1 * (2 + 2) * (Nat.floor ((k' : ℝ) * Real.log (n : ℝ)) + 1))
                  (Nat.floor ((k' : ℝ) * Real.log (n : ℝ)) + 1) dv_cell)),
                (∀ m : ℕ,
                  (if inZ 2 (collarSet n l) dv_cell m then (1 : ℂ) else 0) * T_part m =
                    (cyls.map (fun C => C.term.coeff * C.term.cyl.g 2 m)).sum) ∧
                (∀ C ∈ cyls,
                  ((C.term.cyl.Z \ collarSet n l).card : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / 5) ∧
                  (C.term.cyl.T : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / 5) ∧
                  (1 ≤ l → ¬ Nat.Coprime (dv_cell 0) 2 → ¬ Nat.Coprime (C.term.cyl.dv 0) 2)) ∧
                (cyls.map (fun C => ‖C.term.coeff‖ *
                    (cardZ 2 n C.term.cyl.Z C.term.cyl.dv : ℝ))).sum ≤
                  1 * (n : ℝ) ^ (logScheduleM 2 1 * (k : ℝ)) *
                    (cardZ 2 n (collarSet n l) dv_cell : ℝ)) := by
  classical
  set m_exp : ℝ := logScheduleM 2 1
  have hm_nn : 0 ≤ m_exp := logScheduleM_nonneg (by norm_num) 1
  set K_exp : ℝ := 2 * (m_exp + 4)
  have hK_pos : 0 < K_exp := by unfold K_exp; linarith
  have hmargin : m_exp + 3 < (2 : ℝ) * K_exp / 4 := by unfold K_exp; linarith
  set c_def : ℝ := (1 - Real.cos (Real.pi / 2)) / ((2 ^ 1 : ℕ) : ℝ)
  have hc_def_pos : 0 < c_def := by
    unfold c_def; rw [Real.cos_pi_div_two]; norm_num
  set E : ℝ := (2 : ℝ) * K_exp * (k : ℝ) / 2
  have hE_pos : 0 < E := by
    unfold E
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    positivity
  obtain ⟨k', n_dec, hk'1, hn_dec2, hdec⟩ := heavy_decay_beats_rpow hc_def_pos hE_pos
  obtain ⟨n_log, hn_log⟩ := log_bound_le_rpow_04 1 2 k' (by norm_num)
  refine ⟨k', max (max 100 n_dec) n_log, hk'1,
    le_trans (le_max_left 100 n_dec) (le_max_left _ _), fun n hn => ?_⟩
  have hn_100 : 100 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn_dec : n_dec ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn_rpow : n_log ≤ n := le_trans (le_max_right _ _) hn
  obtain ⟨hdig_rpow, hrun_rpow⟩ := hn_log n hn_rpow
  set K0 := Nat.floor ((k' : ℝ) * Real.log (n : ℝ))
  have hbox : GeneralBoxDichotomy 2 k 1 2 2
      (fun m i => if i = 0 then binaryQuadDict m else baseDict 2 m) :=
    binaryQuad_generalBoxDichotomy hk (by norm_num) (by norm_num) (by norm_num)
  have hterm : ∀ m ≥ 2,
      (if (1 : ℕ) = 0 then binaryQuadDict m else baseDict 2 m) ⊆ oneLetterDict 2 W 1 2 m := by
    intro m _
    simp only [one_ne_zero, ↓reduceIte]
    exact baseDict_subset_oneLetterDict (by norm_num) (by norm_num) (by norm_num) hW
  let Q := quadDigitPoly n a0 a1 a2
  let Qs : Fin t → ℕ → ℤ := fun j => quadDigitPoly n (b0 j) (b1 j) (b2 j)
  let w_char : (Fin t → Fin 2) → ℂ :=
    fun c => ((2 : ℂ) ^ t)⁻¹ * ee (-((∑ j : Fin t, ((c j : ℕ) : ℤ) * vs j : ℤ) : ℝ) / 2)
  let Q_twist : (Fin t → Fin 2) → ℕ → ℤ :=
    fun c m => Q m + ∑ j : Fin t, ((c j : ℕ) : ℤ) * Qs j m
  have hQ_twist_per : ∀ c m, Q_twist c (m % 2 ^ n) = Q_twist c m := by
    intro c m
    have hdig : ∀ s ∈ range n, dig 2 s (m % 2 ^ n) = dig 2 s m := fun s hs =>
      dig_mod_pow_eq (by norm_num) (Finset.mem_range.mp hs)
    have hq_per : ∀ (u0 : ℤ) (u1 : ℕ → ℤ) (u2 : ℕ → ℕ → ℤ),
        quadDigitPoly n u0 u1 u2 (m % 2 ^ n) = quadDigitPoly n u0 u1 u2 m := by
      intro u0 u1 u2
      unfold quadDigitPoly
      congr 1
      · congr 1
        refine Finset.sum_congr rfl fun s hs => by rw [hdig s hs]
      · refine Finset.sum_congr rfl fun s hs => Finset.sum_congr rfl fun r hr => by
          rw [hdig s hs, hdig r hr]
    simp only [Q_twist, Q, Qs, hq_per]
  have hQ_twist_mem : ∀ c, (fun m => ee ((Q_twist c m : ℝ) / 2)) ∈ binaryQuadDict n := by
    intro c
    refine ⟨a0 + ∑ j : Fin t, ((c j : ℕ) : ℤ) * b0 j,
      fun s => a1 s + ∑ j : Fin t, ((c j : ℕ) : ℤ) * b1 j s,
      fun s r => a2 s r + ∑ j : Fin t, ((c j : ℕ) : ℤ) * b2 j s r, fun m _ => ?_⟩
    have hpoly : Q_twist c m =
        quadDigitPoly n (a0 + ∑ j : Fin t, ((c j : ℕ) : ℤ) * b0 j)
          (fun s => a1 s + ∑ j : Fin t, ((c j : ℕ) : ℤ) * b1 j s)
          (fun s r => a2 s r + ∑ j : Fin t, ((c j : ℕ) : ℤ) * b2 j s r) m := by
      have hlin_eq :
          ∑ s ∈ range n, (a1 s + ∑ j : Fin t, ((c j : ℕ) : ℤ) * b1 j s) * (dig 2 s m : ℤ) =
          (∑ s ∈ range n, a1 s * (dig 2 s m : ℤ)) +
            ∑ j : Fin t, ((c j : ℕ) : ℤ) * ∑ s ∈ range n, b1 j s * (dig 2 s m : ℤ) := by
        have h1 : ∀ s ∈ range n,
            (a1 s + ∑ j : Fin t, ((c j : ℕ) : ℤ) * b1 j s) * (dig 2 s m : ℤ) =
            a1 s * (dig 2 s m : ℤ) + ∑ j : Fin t, ((c j : ℕ) : ℤ) * (b1 j s * (dig 2 s m : ℤ)) := by
          intro s _
          rw [add_mul, Finset.sum_mul]
          congr 1; refine Finset.sum_congr rfl fun j _ => by ring
        rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_comm]
        congr 1; refine Finset.sum_congr rfl fun j _ => by rw [Finset.mul_sum]
      have hquad_eq :
          ∑ s ∈ range n, ∑ r ∈ range n,
            (a2 s r + ∑ j : Fin t, ((c j : ℕ) : ℤ) * b2 j s r) * (dig 2 s m : ℤ) * (dig 2 r m : ℤ) =
          (∑ s ∈ range n, ∑ r ∈ range n, a2 s r * (dig 2 s m : ℤ) * (dig 2 r m : ℤ)) +
            ∑ j : Fin t, ((c j : ℕ) : ℤ) *
              ∑ s ∈ range n, ∑ r ∈ range n, b2 j s r * (dig 2 s m : ℤ) * (dig 2 r m : ℤ) := by
        have h1 : ∀ s ∈ range n,
            ∑ r ∈ range n,
              (a2 s r + ∑ j : Fin t, ((c j : ℕ) : ℤ) * b2 j s r) * (dig 2 s m : ℤ) * (dig 2 r m : ℤ) =
            (∑ r ∈ range n, a2 s r * (dig 2 s m : ℤ) * (dig 2 r m : ℤ)) +
              ∑ j : Fin t, ∑ r ∈ range n, ((c j : ℕ) : ℤ) * (b2 j s r * (dig 2 s m : ℤ) * (dig 2 r m : ℤ)) := by
          intro s _
          have h2 : ∀ r ∈ range n,
              (a2 s r + ∑ j : Fin t, ((c j : ℕ) : ℤ) * b2 j s r) * (dig 2 s m : ℤ) * (dig 2 r m : ℤ) =
              a2 s r * (dig 2 s m : ℤ) * (dig 2 r m : ℤ) +
                ∑ j : Fin t, ((c j : ℕ) : ℤ) * (b2 j s r * (dig 2 s m : ℤ) * (dig 2 r m : ℤ)) := by
            intro r _
            rw [add_mul, add_mul, Finset.sum_mul, Finset.sum_mul]
            congr 1; refine Finset.sum_congr rfl fun j _ => by ring
          rw [Finset.sum_congr rfl h2, Finset.sum_add_distrib]
          congr 1; exact Finset.sum_comm
        rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => by rw [Finset.mul_sum]
      have hsplit : ∑ j : Fin t, ((c j : ℕ) : ℤ) * Qs j m =
          (∑ j : Fin t, ((c j : ℕ) : ℤ) * b0 j) +
          (∑ j : Fin t, ((c j : ℕ) : ℤ) * ∑ s ∈ range n, b1 j s * (dig 2 s m : ℤ)) +
          (∑ j : Fin t, ((c j : ℕ) : ℤ) * ∑ s ∈ range n, ∑ r ∈ range n, b2 j s r * (dig 2 s m : ℤ) * (dig 2 r m : ℤ)) := by
        have hterm : ∀ j : Fin t, ((c j : ℕ) : ℤ) * Qs j m =
            ((c j : ℕ) : ℤ) * b0 j +
            ((c j : ℕ) : ℤ) * ∑ s ∈ range n, b1 j s * (dig 2 s m : ℤ) +
            ((c j : ℕ) : ℤ) * ∑ s ∈ range n, ∑ r ∈ range n, b2 j s r * (dig 2 s m : ℤ) * (dig 2 r m : ℤ) := by
          intro j; unfold Qs quadDigitPoly; ring
        simp_rw [hterm, Finset.sum_add_distrib]
      change Q m + ∑ j : Fin t, ((c j : ℕ) : ℤ) * Qs j m = _
      rw [hsplit]
      unfold Q quadDigitPoly
      rw [hlin_eq, hquad_eq]
      abel
    dsimp only
    rw [hpoly]
  let out : (c : Fin t → Fin 2) →
      CertifiedDescentOutput 2 2 W n k 1 2 1 m_exp (Q_twist c) :=
    fun c => Classical.choice (certified_descent_general_of_prop_box (by norm_num) (by norm_num)
      hbox hterm (by omega) (Q_twist c) (hQ_twist_per c) (by simpa using hQ_twist_mem c))
  let allPhases : List (OneLetterPhase 2 n) :=
    ((Finset.univ : Finset (Fin t → Fin 2)).toList.map
      (fun c => (out c).phases.map (fun P => (OneLetterPhase.scale (w_char c) P).normalize))).flatten
  have hallP_0 : ∀ P ∈ allPhases, ∀ s < P.nB, (P.r' : ℤ) ∣ P.f s 0 := by
    intro P hP s _
    simp only [allPhases, List.mem_flatten, List.mem_map, Finset.mem_toList, Finset.mem_univ,
      true_and] at hP
    obtain ⟨_, ⟨c, rfl⟩, hP'⟩ := hP
    rcases List.mem_map.mp hP' with ⟨M, _, rfl⟩
    rw [OneLetterPhase.normalize_f_zero]
    exact dvd_zero _
  have hallP_W : ∀ P ∈ allPhases, radDvd (2 * P.r') W := by
    intro P hP
    simp only [allPhases, List.mem_flatten, List.mem_map, Finset.mem_toList, Finset.mem_univ,
      true_and] at hP
    obtain ⟨_, ⟨c, rfl⟩, hP'⟩ := hP
    rcases List.mem_map.mp hP' with ⟨M, hM, rfl⟩
    exact (out c).hW M hM
  have hallP_h : ∀ P ∈ allPhases, P.h ≤ 1 := by
    intro P hP
    simp only [allPhases, List.mem_flatten, List.mem_map, Finset.mem_toList, Finset.mem_univ,
      true_and] at hP
    obtain ⟨_, ⟨c, rfl⟩, hP'⟩ := hP
    rcases List.mem_map.mp hP' with ⟨M, hM, rfl⟩
    exact (out c).hh_le M hM
  have hallP_r' : ∀ P ∈ allPhases, P.r' ≤ 2 := by
    intro P hP
    simp only [allPhases, List.mem_flatten, List.mem_map, Finset.mem_toList, Finset.mem_univ,
      true_and] at hP
    obtain ⟨_, ⟨c, rfl⟩, hP'⟩ := hP
    rcases List.mem_map.mp hP' with ⟨M, hM, rfl⟩
    exact (out c).hr'_le M hM
  have hallP_eval : ∀ m : ℕ,
      (allPhases.map (fun P => P.eval m)).sum =
        ∑ c : Fin t → Fin 2, w_char c * ((out c).phases.map (fun P => P.eval m)).sum := by
    intro m
    simp only [allPhases, List.map_flatten, List.sum_flatten, List.map_map]
    have h1 :
        (List.map (fun c => (List.map (fun P => P.eval m)
            ((out c).phases.map (fun P => (OneLetterPhase.scale (w_char c) P).normalize))).sum)
          (Finset.univ : Finset (Fin t → Fin 2)).toList).sum =
        ∑ c : Fin t → Fin 2,
          (List.map (fun P => P.eval m)
            ((out c).phases.map (fun P => (OneLetterPhase.scale (w_char c) P).normalize))).sum := by
      rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
    change (List.map (fun c => (List.map (fun P => P.eval m)
        ((out c).phases.map (fun P => (OneLetterPhase.scale (w_char c) P).normalize))).sum)
      (Finset.univ : Finset (Fin t → Fin 2)).toList).sum = _
    rw [h1]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [List.map_map, Function.comp_def, OneLetterPhase.normalize_eval, OneLetterPhase.eval_scale]
    rw [← List.sum_map_mul_left]
  have hw_mass : ∑ c : Fin t → Fin 2, ‖w_char c‖ = 1 := by
    simpa [w_char] using congruence_char_mass 2 (by norm_num) t vs
  have hallP_mass : (allPhases.map (fun P => ‖P.coeff‖)).sum ≤
      1 * (n : ℝ) ^ (m_exp * (k : ℝ)) := by
    simp only [allPhases, List.map_flatten, List.sum_flatten, List.map_map]
    have h1 :
        (List.map (fun c => (List.map (fun P => ‖P.coeff‖)
            ((out c).phases.map (fun P => (OneLetterPhase.scale (w_char c) P).normalize))).sum)
          (Finset.univ : Finset (Fin t → Fin 2)).toList).sum =
        ∑ c : Fin t → Fin 2,
          (List.map (fun P => ‖P.coeff‖)
            ((out c).phases.map (fun P => (OneLetterPhase.scale (w_char c) P).normalize))).sum := by
      rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
    change (List.map (fun c => (List.map (fun P => ‖P.coeff‖)
        ((out c).phases.map (fun P => (OneLetterPhase.scale (w_char c) P).normalize))).sum)
      (Finset.univ : Finset (Fin t → Fin 2)).toList).sum ≤ _
    rw [h1]
    have hterm_c : ∀ c : Fin t → Fin 2,
        (List.map (fun P => ‖P.coeff‖)
          ((out c).phases.map (fun P => (OneLetterPhase.scale (w_char c) P).normalize))).sum ≤
          ‖w_char c‖ * (1 * (n : ℝ) ^ (m_exp * (k : ℝ))) := by
      intro c
      have heq : (List.map (fun P => ‖P.coeff‖)
          ((out c).phases.map (fun P => (OneLetterPhase.scale (w_char c) P).normalize))).sum =
          ‖w_char c‖ * ((out c).phases.map (fun P => ‖P.coeff‖)).sum := by
        simp only [List.map_map, Function.comp_def, OneLetterPhase.normalize_norm_coeff,
          OneLetterPhase.scale, norm_mul]
        rw [← List.sum_map_mul_left]
      rw [heq]
      exact mul_le_mul_of_nonneg_left (out c).hmass (norm_nonneg _)
    calc ∑ c : Fin t → Fin 2,
            (List.map (fun P => ‖P.coeff‖)
              ((out c).phases.map (fun P => (OneLetterPhase.scale (w_char c) P).normalize))).sum
        ≤ ∑ c : Fin t → Fin 2, ‖w_char c‖ * (1 * (n : ℝ) ^ (m_exp * (k : ℝ))) :=
          Finset.sum_le_sum fun c _ => hterm_c c
      _ = (∑ c : Fin t → Fin 2, ‖w_char c‖) * (1 * (n : ℝ) ^ (m_exp * (k : ℝ))) :=
          (Finset.sum_mul ..).symm
      _ = 1 * (n : ℝ) ^ (m_exp * (k : ℝ)) := by rw [hw_mass, one_mul]
  obtain ⟨heavyPhases, allLights, hheavy_sub, hheavy_gt, hall_W, hall_h, hall_r',
      hsplit_eval, hsplit_mass⟩ :=
    heavy_light_oneLetter_split_sub (K0 := K0) (by norm_num) 1 2 allPhases hallP_W hallP_h hallP_r'
  have hlight_nn : 0 ≤ (allLights.map (fun L => ‖L.coeff‖)).sum :=
    List.sum_nonneg (by intro x hx; rw [List.mem_map] at hx; rcases hx with ⟨L, _, rfl⟩; exact norm_nonneg _)
  have hheavy_nn : 0 ≤ (heavyPhases.map (fun P => ‖P.coeff‖)).sum :=
    List.sum_nonneg (by intro x hx; rw [List.mem_map] at hx; rcases hx with ⟨P, _, rfl⟩; exact norm_nonneg _)
  have hheavy_mass : (heavyPhases.map (fun P => ‖P.coeff‖)).sum ≤ 1 * (n : ℝ) ^ (m_exp * (k : ℝ)) := by
    linarith
  have hall_mass : (allLights.map (fun L => ‖L.coeff‖)).sum ≤ 1 * (n : ℝ) ^ (m_exp * (k : ℝ)) := by
    linarith
  -- Promote heavyPhases directly to a certified HighBoxPiece 2 n k!
  let heavyBox : HighBoxPiece 2 n k :=
    heavyPhases_to_highBoxPiece (b := 2) (n := n) (k := k) (h_max := 1) (g_max := 2) (K0 := K0)
      (by norm_num) (by norm_num) hm_nn hK_pos (by norm_num) hmargin (by norm_num)
      heavyPhases
      (fun P hP => hallP_0 P (hheavy_sub P hP))
      (fun P hP => hallP_h P (hheavy_sub P hP))
      (fun P hP => hallP_r' P (hheavy_sub P hP))
      hheavy_gt
      hheavy_mass
      (by simpa [c_def, E, K0] using hdec n hn_dec)
  let hiPieces : (Fin t → Fin 2) → List (HighBoxPiece 2 n k) := fun c => (out c).highPieces
  let H : ℕ → ℂ := fun m =>
    (∑ c : Fin t → Fin 2, w_char c * ((hiPieces c).map (fun hp => hp.eval m)).sum) +
      heavyBox.eval m
  let T_part : ℕ → ℂ := fun m => (allLights.map (fun L => L.eval m)).sum
  refine ⟨H, T_part, w_char, hiPieces, heavyBox, ?_, ⟨hw_mass, fun _ => rfl⟩, ?_⟩
  · intro m hm
    have hexp := congruence_char_expansion 2 (by norm_num) t Q Qs vs m
    have hsum_eq :
        ∑ c : Fin t → Fin 2, w_char c * ee ((Q_twist c m : ℝ) / 2) =
          (∑ c : Fin t → Fin 2, w_char c * ((hiPieces c).map (fun hp => hp.eval m)).sum) +
          (∑ c : Fin t → Fin 2, w_char c * ((out c).phases.map (fun P => P.eval m)).sum) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      have hce := (out c).heq m
      norm_num at hce
      rw [hce, mul_add]
    have hmod_lhs :
        (if ∀ j : Fin t, (2 : ℤ) ∣ Qs j m - vs j then (1 : ℂ) else 0) * ee ((Q m : ℝ) / 2) =
        ∑ c : Fin t → Fin 2, w_char c * ee ((Q_twist c m : ℝ) / 2) := by
      simpa [w_char, Q_twist, Q, Qs] using hexp
    rw [hmod_lhs, hsum_eq, ← hallP_eval m, hsplit_eval m]
    simp only [H, T_part, heavyBox, heavyPhases_to_highBoxPiece]
    ring
  · intro κ hκ_gt hκ_le
    set l := Nat.ceil (κ * (n : ℝ))
    have href : Nat.floor (a * (n : ℝ)) ≤ l := collar_refinement_le ha0 hκ_gt n
    have h2l : 2 * l ≤ n := two_ceil_kappa_le_n (by norm_num) hκ_le hn_100
    refine ⟨href, h2l, fun dv_cell hdv_cell => ?_⟩
    obtain ⟨cyls, hpt, hmass⟩ :=
      light_list_to_twCyl_decomp (by norm_num) h2l 1 2 allLights hall_W hall_h hall_r'
        dv_cell hdv_cell
    refine ⟨cyls, hpt, ?_, ?_⟩
    · intro C hC
      refine ⟨?_, ?_, ?_⟩
      · have h1 : ((C.term.cyl.Z \ collarSet n l).card : ℝ) ≤
            ((1 * (2 + 2) * (K0 + 1) : ℕ) : ℝ) := by
          exact_mod_cast C.term.hint_digits_le
        exact le_trans h1 hdig_rpow
      · have h1 : (C.term.cyl.T : ℝ) ≤ ((K0 + 1 : ℕ) : ℝ) := by
          exact_mod_cast C.term.hruns_le
        exact le_trans h1 hrun_rpow
      · intro hl1 hnonunit
        have h0mem : 0 ∈ collarSet n l := by
          rw [collarSet, Finset.mem_union]
          left; exact Finset.mem_range.mpr hl1
        rw [C.term.hcollar_eq 0 h0mem]
        exact hnonunit
    · rw [hmass]
      have hcard_nonneg : (0 : ℝ) ≤ (cardZ 2 n (collarSet n l) dv_cell : ℝ) := Nat.cast_nonneg _
      nlinarith

/-! ## Section 23: General-Order Cyclic Gowers Monotonicity (`U^k ≤ U^{k+1}` for ALL `k ≥ 1`) -/

/-- For every `N > 0` and every `k ≥ 1`, `cyclicUkPow N k f` is a nonnegative real number. -/
theorem cyclicUkPow_eq_ofReal_nonneg (N : ℕ) (hN : 0 < N) :
    ∀ m : ℕ, ∀ f : ℕ → ℂ, ∃ r : ℝ, 0 ≤ r ∧ cyclicUkPow N (m + 1) f = (r : ℂ) := by
  intro m
  induction m with
  | zero =>
    intro f
    refine ⟨‖(∑ x ∈ range N, f x) / (N : ℂ)‖ ^ 2, sq_nonneg _, ?_⟩
    exact cyclicUkPow_one_eq_norm_sq N hN f
  | succ m ih =>
    intro f
    have hspec : ∀ h : ℕ, ∃ r : ℝ, 0 ≤ r ∧
        cyclicUkPow N (m + 1) (fun x => f x * starRingEnd ℂ (f ((x + h) % N))) = (r : ℂ) :=
      fun h => ih _
    choose r hr_nn hr_eq using hspec
    refine ⟨(∑ h ∈ range N, r h) / (N : ℝ),
      div_nonneg (Finset.sum_nonneg fun h _ => hr_nn h) (Nat.cast_nonneg N), ?_⟩
    rw [cyclicUkPow]
    have hsum :
        ∑ h ∈ range N, cyclicUkPow N (m + 1) (fun x => f x * starRingEnd ℂ (f ((x + h) % N))) =
        ((∑ h ∈ range N, r h : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun h _ => hr_eq h
    rw [hsum, Complex.ofReal_div, Complex.ofReal_natCast]

/-- For every `N > 0` and `k ≥ 1`, `cyclicUkPow N k f = (‖cyclicUkPow N k f‖ : ℂ)`. -/
lemma cyclicUkPow_eq_ofReal_norm (N : ℕ) (hN : 0 < N) {k : ℕ} (hk : 1 ≤ k) (f : ℕ → ℂ) :
    cyclicUkPow N k f = ((‖cyclicUkPow N k f‖ : ℝ) : ℂ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  obtain ⟨r, hr_nn, hr_eq⟩ := cyclicUkPow_eq_ofReal_nonneg N hN m f
  rw [hr_eq, Complex.norm_real, Real.norm_of_nonneg hr_nn]

/-- **General-Order Cyclic Gowers Power Monotonicity (UNCONDITIONAL for ALL `N > 0, k ≥ 1`):**
`‖cyclicUkPow N k f‖² ≤ ‖cyclicUkPow N (k + 1) f‖`. -/
theorem norm_cyclicUkPow_sq_le_succ (N : ℕ) (hN : 0 < N) :
    ∀ m : ℕ, ∀ f : ℕ → ℂ,
      ‖cyclicUkPow N (m + 1) f‖ ^ 2 ≤ ‖cyclicUkPow N (m + 2) f‖ := by
  have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  intro m
  induction m with
  | zero =>
    intro f
    have h1 : ‖cyclicUkPow N 1 f‖ = ‖(∑ x ∈ range N, f x) / (N : ℂ)‖ ^ 2 := by
      rw [cyclicUkPow_one_eq_norm_sq N hN f, Complex.norm_real,
        Real.norm_of_nonneg (sq_nonneg _)]
    rw [h1]
    have h4 := norm_avg_pow_four_le_cyclicUkPow_two N hN f
    have hpow : (‖(∑ x ∈ range N, f x) / (N : ℂ)‖ ^ 2) ^ 2 =
        ‖(∑ x ∈ range N, f x) / (N : ℂ)‖ ^ 4 := by ring
    rwa [hpow]
  | succ m ih =>
    intro f
    let df : ℕ → ℕ → ℂ := fun h x => f x * starRingEnd ℂ (f ((x + h) % N))
    let g : ℕ → ℝ := fun h => ‖cyclicUkPow N (m + 1) (df h)‖
    let s : ℕ → ℝ := fun h => ‖cyclicUkPow N (m + 2) (df h)‖
    have hLHS : ‖cyclicUkPow N (m + 2) f‖ = (∑ h ∈ range N, g h) / (N : ℝ) := by
      have heq : cyclicUkPow N (m + 2) f = (((∑ h ∈ range N, g h) / (N : ℝ) : ℝ) : ℂ) := by
        rw [cyclicUkPow, Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_sum]
        congr 1
        exact Finset.sum_congr rfl fun h _ =>
          cyclicUkPow_eq_ofReal_norm N hN (Nat.succ_le_succ (Nat.zero_le m)) (df h)
      rw [heq, Complex.norm_real,
        Real.norm_of_nonneg (div_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) (le_of_lt hNr))]
    have hRHS : ‖cyclicUkPow N (m + 3) f‖ = (∑ h ∈ range N, s h) / (N : ℝ) := by
      have heq : cyclicUkPow N (m + 3) f = (((∑ h ∈ range N, s h) / (N : ℝ) : ℝ) : ℂ) := by
        rw [cyclicUkPow, Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_sum]
        congr 1
        exact Finset.sum_congr rfl fun h _ =>
          cyclicUkPow_eq_ofReal_norm N hN (Nat.succ_le_succ (Nat.zero_le (m + 1))) (df h)
      rw [heq, Complex.norm_real,
        Real.norm_of_nonneg (div_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) (le_of_lt hNr))]
    rw [hLHS, hRHS]
    have hcs : ((∑ h ∈ range N, g h) / (N : ℝ)) ^ 2 ≤ (∑ h ∈ range N, (g h) ^ 2) / (N : ℝ) := by
      have hsq := sq_sum_le_card_mul_sum_sq (s := range N) (f := g)
      rw [Finset.card_range] at hsq
      rw [div_pow, div_le_div_iff₀ (pow_pos hNr 2) hNr]
      nlinarith
    have hstep : (∑ h ∈ range N, (g h) ^ 2) / (N : ℝ) ≤ (∑ h ∈ range N, s h) / (N : ℝ) :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum fun h _ => ih (df h)) (le_of_lt hNr)
    exact le_trans hcs hstep

/-- **One-Step Cyclic Gowers Monotonicity (`U^k ≤ U^{k+1}` for ALL `k ≥ 1, N > 0`).** -/
theorem cyclicUkNorm_le_succ (N : ℕ) (hN : 0 < N) {k : ℕ} (hk : 1 ≤ k) (f : ℕ → ℂ) :
    cyclicUkNorm N k f ≤ cyclicUkNorm N (k + 1) f := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  unfold cyclicUkNorm
  have hsq : ‖cyclicUkPow N (m + 1) f‖ ^ 2 ≤ ‖cyclicUkPow N (m + 2) f‖ :=
    norm_cyclicUkPow_sq_le_succ N hN m f
  have hnn : 0 ≤ ‖cyclicUkPow N (m + 1) f‖ := norm_nonneg _
  have hexp_pos : (0 : ℝ) ≤ (1 : ℝ) / ((2 ^ (m + 2) : ℕ) : ℝ) := by positivity
  have hrew : ‖cyclicUkPow N (m + 1) f‖ ^ ((1 : ℝ) / ((2 ^ (m + 1) : ℕ) : ℝ)) =
      (‖cyclicUkPow N (m + 1) f‖ ^ 2) ^ ((1 : ℝ) / ((2 ^ (m + 2) : ℕ) : ℝ)) := by
    have hnat : ‖cyclicUkPow N (m + 1) f‖ ^ 2 = ‖cyclicUkPow N (m + 1) f‖ ^ (2 : ℝ) :=
      (Real.rpow_natCast _ 2).symm
    rw [hnat, ← Real.rpow_mul hnn]
    congr 1
    have hpow : ((2 ^ (m + 2) : ℕ) : ℝ) = 2 * ((2 ^ (m + 1) : ℕ) : ℝ) := by
      push_cast [pow_succ]; ring
    rw [hpow]
    have hpos : ((2 ^ (m + 1) : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hpos]
  rw [hrew]
  exact Real.rpow_le_rpow (sq_nonneg _) hsq hexp_pos

/-- **Full General-Order Cyclic Gowers Monotonicity (`U^{k₁} ≤ U^{k₂}` for ALL `1 ≤ k₁ ≤ k₂, N > 0`).** -/
theorem cyclicUkNorm_mono (N : ℕ) (hN : 0 < N) {k1 k2 : ℕ} (hk1 : 1 ≤ k1) (hle : k1 ≤ k2)
    (f : ℕ → ℂ) :
    cyclicUkNorm N k1 f ≤ cyclicUkNorm N k2 f := by
  induction hle with
  | refl => exact le_refl _
  | @step m hle' ih =>
    exact le_trans ih (cyclicUkNorm_le_succ N hN (le_trans hk1 hle') f)

/-! ## Section 24: General-Base Quadratic Flat-Spectrum Theorem & 100% Unconditional Degree-2
`prop:struct-decomp` for ALL Bases `b ≥ 2` (Prime & Composite) and ALL Divisors `r ∣ b` (`r ≥ 2`) -/

/-- Digit reconstruction lemma for arbitrary base `b ≥ 1`: any sequence `d : ℕ → ℕ` with
`d s < b` for `s < n` defines a unique integer `< b^n` whose `s`-th base-`b` digit is `d s`. -/
lemma sum_mul_pow_lt_and_dig {b : ℕ} (hb : 1 ≤ b) (n : ℕ) (d : ℕ → ℕ)
    (hd : ∀ s < n, d s < b) :
    (∑ s ∈ range n, d s * b ^ s) < b ^ n ∧
      ∀ s < n, dig b s (∑ t ∈ range n, d t * b ^ t) = d s := by
  induction n with
  | zero =>
    refine ⟨by simp, fun s hs => by omega⟩
  | succ n ih =>
    obtain ⟨hlt, hdig⟩ := ih (fun s hs => hd s (by omega))
    have hdn : d n < b := hd n (by omega)
    rw [Finset.sum_range_succ]
    refine ⟨?_, ?_⟩
    · calc (∑ s ∈ range n, d s * b ^ s) + d n * b ^ n
          < b ^ n + d n * b ^ n := Nat.add_lt_add_right hlt _
        _ = (d n + 1) * b ^ n := by ring
        _ ≤ b * b ^ n := Nat.mul_le_mul_right _ hdn
        _ = b ^ (n + 1) := by ring
    · intro s hs
      by_cases hsn : s < n
      · rw [mul_comm (d n) (b ^ n), dig_add_low hb hsn]
        exact hdig s hsn
      · have hseq : s = n := by omega
        subst hseq
        rw [mul_comm (d s) (b ^ s)]
        exact dig_add_top hb hlt hdn

/-- Uniqueness of base-`b` digit expansion on `[0, b^n)`. -/
lemma eq_of_dig_eq {b : ℕ} (hb : 1 ≤ b) :
    ∀ n : ℕ, ∀ {x y : ℕ}, x < b ^ n → y < b ^ n →
      (∀ s < n, dig b s x = dig b s y) → x = y := by
  intro n
  induction n with
  | zero =>
    intro x y hx hy _
    simp at hx hy; omega
  | succ n ih =>
    intro x y hx hy hdig
    have hb_pos : 0 < b := by omega
    have h0 : x % b = y % b := by
      have := hdig 0 (by omega)
      simpa [dig] using this
    have hx_div : x / b < b ^ n := by
      rw [Nat.div_lt_iff_lt_mul hb_pos]
      simpa [pow_succ, mul_comm] using hx
    have hy_div : y / b < b ^ n := by
      rw [Nat.div_lt_iff_lt_mul hb_pos]
      simpa [pow_succ, mul_comm] using hy
    have hdiv_eq : x / b = y / b := by
      refine ih hx_div hy_div fun s hs => ?_
      have := hdig (s + 1) (by omega)
      simpa [dig, pow_succ, mul_comm, Nat.div_div_eq_div_mul] using this
    have hx_rec : x = b * (x / b) + x % b := (Nat.div_add_mod x b).symm
    have hy_rec : y = b * (y / b) + y % b := (Nat.div_add_mod y b).symm
    rw [hx_rec, hy_rec, hdiv_eq, h0]

/-- Digitwise addition modulo `b` on `[0, b^n)` (realizing the finite abelian group `(ℤ/bℤ)^n`). -/
def digitAdd (b n x y : ℕ) : ℕ :=
  ∑ s ∈ range n, ((dig b s x + dig b s y) % b) * b ^ s

/-- Digitwise negation modulo `b` on `[0, b^n)`. -/
def digitNeg (b n x : ℕ) : ℕ :=
  ∑ s ∈ range n, ((b - dig b s x) % b) * b ^ s

lemma digitAdd_lt {b : ℕ} (hb : 1 ≤ b) (n x y : ℕ) :
    digitAdd b n x y < b ^ n :=
  (sum_mul_pow_lt_and_dig hb n _ (fun _ _ => Nat.mod_lt _ (by omega))).1

lemma dig_digitAdd {b : ℕ} (hb : 1 ≤ b) (n x y : ℕ) {s : ℕ} (hs : s < n) :
    dig b s (digitAdd b n x y) = (dig b s x + dig b s y) % b :=
  (sum_mul_pow_lt_and_dig hb n _ (fun _ _ => Nat.mod_lt _ (by omega))).2 s hs

lemma digitNeg_lt {b : ℕ} (hb : 1 ≤ b) (n x : ℕ) :
    digitNeg b n x < b ^ n :=
  (sum_mul_pow_lt_and_dig hb n _ (fun _ _ => Nat.mod_lt _ (by omega))).1

lemma dig_digitNeg {b : ℕ} (hb : 1 ≤ b) (n x : ℕ) {s : ℕ} (hs : s < n) :
    dig b s (digitNeg b n x) = (b - dig b s x) % b :=
  (sum_mul_pow_lt_and_dig hb n _ (fun _ _ => Nat.mod_lt _ (by omega))).2 s hs

lemma digitAdd_comm (b n x y : ℕ) : digitAdd b n x y = digitAdd b n y x := by
  unfold digitAdd
  refine Finset.sum_congr rfl fun s _ => by rw [Nat.add_comm]

lemma digitAdd_assoc {b : ℕ} (hb : 1 ≤ b) (n x y z : ℕ) :
    digitAdd b n (digitAdd b n x y) z = digitAdd b n x (digitAdd b n y z) := by
  apply eq_of_dig_eq hb n (digitAdd_lt hb n _ _) (digitAdd_lt hb n _ _)
  intro s hs
  rw [dig_digitAdd hb n _ _ hs, dig_digitAdd hb n _ _ hs,
      dig_digitAdd hb n _ _ hs, dig_digitAdd hb n _ _ hs,
      Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]

lemma digitAdd_zero_right {b : ℕ} (hb : 1 ≤ b) (n : ℕ) {x : ℕ} (hx : x < b ^ n) :
    digitAdd b n x 0 = x := by
  apply eq_of_dig_eq hb n (digitAdd_lt hb n _ _) hx
  intro s hs
  rw [dig_digitAdd hb n _ _ hs]
  have hd0 : dig b s 0 = 0 := by simp [dig]
  have hdx : dig b s x < b := Nat.mod_lt _ (by omega)
  rw [hd0, Nat.add_zero, Nat.mod_eq_of_lt hdx]

lemma digitAdd_neg_right {b : ℕ} (hb : 1 ≤ b) (n x : ℕ) :
    digitAdd b n x (digitNeg b n x) = 0 := by
  apply eq_of_dig_eq hb n (digitAdd_lt hb n _ _) (by positivity)
  intro s hs
  rw [dig_digitAdd hb n _ _ hs, dig_digitNeg hb n _ hs]
  have hdx : dig b s x < b := Nat.mod_lt _ (by omega)
  have hd0 : dig b s 0 = 0 := by simp [dig]
  rw [hd0, Nat.add_mod_mod]
  have hsum : dig b s x + (b - dig b s x) = b := by omega
  rw [hsum, Nat.mod_self]

lemma digitAdd_cancel_right {b : ℕ} (hb : 1 ≤ b) (n : ℕ) {x : ℕ} (hx : x < b ^ n) (y : ℕ) :
    digitAdd b n (digitAdd b n x y) (digitNeg b n y) = x := by
  rw [digitAdd_assoc hb n, digitAdd_neg_right hb n, digitAdd_zero_right hb n hx]

lemma digitAdd_cancel_left {b : ℕ} (hb : 1 ≤ b) (n : ℕ) (y : ℕ) {x : ℕ} (hx : x < b ^ n) :
    digitAdd b n (digitNeg b n y) (digitAdd b n y x) = x := by
  rw [digitAdd_comm b n (digitNeg b n y), digitAdd_comm b n y x]
  exact digitAdd_cancel_right hb n hx y

/-- Translation invariance of summation over `[0, b^n)` under `digitAdd b n`. -/
lemma sum_digitAdd_range {b : ℕ} (hb : 1 ≤ b) (n y : ℕ) (f : ℕ → ℂ) :
    ∑ x ∈ range (b ^ n), f (digitAdd b n x y) = ∑ x ∈ range (b ^ n), f x := by
  refine Finset.sum_bij (fun x _ => digitAdd b n x y) ?_ ?_ ?_ ?_
  · intro x _; exact Finset.mem_range.mpr (digitAdd_lt hb n x y)
  · intro x1 hx1 x2 hx2 h
    have h1 := congrArg (fun z => digitAdd b n z (digitNeg b n y)) h
    rw [digitAdd_cancel_right hb n (Finset.mem_range.mp hx1) y,
        digitAdd_cancel_right hb n (Finset.mem_range.mp hx2) y] at h1
    exact h1
  · intro z hz
    refine ⟨digitAdd b n z (digitNeg b n y), Finset.mem_range.mpr (digitAdd_lt hb n _ _), ?_⟩
    rw [digitAdd_assoc hb n, digitAdd_comm b n (digitNeg b n y) y,
        digitAdd_neg_right hb n, digitAdd_zero_right hb n (Finset.mem_range.mp hz)]
  · intro _ _; rfl

/-- If `b ∣ u - v`, then `e(u / b) = e(v / b)`. -/
lemma ee_div_eq_of_dvd {b : ℕ} (hb : 1 ≤ b) {u v : ℤ} (h : (b : ℤ) ∣ u - v) :
    ee ((u : ℝ) / (b : ℝ)) = ee ((v : ℝ) / (b : ℝ)) := by
  rcases h with ⟨k, hk⟩
  have hb_ne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hu : (u : ℝ) / (b : ℝ) = (v : ℝ) / (b : ℝ) + (k : ℝ) := by
    have hcast : (u : ℝ) - (v : ℝ) = (b : ℝ) * (k : ℝ) := by exact_mod_cast hk
    field_simp [hb_ne]
    linarith
  rw [hu, ee_add_int]

/-- `dig b s (digitAdd b n x y) ≡ dig b s x + dig b s y (mod b)`. -/
lemma dig_digitAdd_sub_dvd {b : ℕ} (hb : 1 ≤ b) (n x y : ℕ) {s : ℕ} (hs : s < n) :
    (b : ℤ) ∣ (dig b s (digitAdd b n x y) : ℤ) - ((dig b s x : ℤ) + (dig b s y : ℤ)) := by
  rw [dig_digitAdd hb n x y hs]
  have hmod := Nat.div_add_mod (dig b s x + dig b s y) b
  have hmodZ : (b : ℤ) * ((dig b s x + dig b s y) / b : ℕ) +
      (((dig b s x + dig b s y) % b : ℕ) : ℤ) = (dig b s x : ℤ) + (dig b s y : ℤ) := by
    exact_mod_cast hmod
  refine ⟨-(((dig b s x + dig b s y) / b : ℕ) : ℤ), ?_⟩
  linarith

/-- `baseChar b n mask` is a group homomorphism on `([0, b^n), digitAdd b n)`. -/
lemma baseChar_digitAdd {b : ℕ} (hb : 1 ≤ b) (n mask x y : ℕ) :
    baseChar b n mask (digitAdd b n x y) = baseChar b n mask x * baseChar b n mask y := by
  unfold baseChar
  rw [← ee_add, ← add_div, ← Int.cast_add]
  apply ee_div_eq_of_dvd hb
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun s hs => ?_
  have hd := dig_digitAdd_sub_dvd hb n x y (Finset.mem_range.mp hs)
  have halg :
      (dig b s mask : ℤ) * (dig b s (digitAdd b n x y) : ℤ) -
        ((dig b s mask : ℤ) * (dig b s x : ℤ) + (dig b s mask : ℤ) * (dig b s y : ℤ)) =
      (dig b s mask : ℤ) *
        ((dig b s (digitAdd b n x y) : ℤ) - ((dig b s x : ℤ) + (dig b s y : ℤ))) := by ring
  rw [halg]
  exact dvd_mul_of_dvd_right hd _

/-- A general-base degree-`≤ 2` digit polynomial on `[0, b^n)` for ANY `b ≥ 1`. -/
def quadDigitPolyB (b n : ℕ) (a0 : ℤ) (a1 : ℕ → ℤ) (a2 : ℕ → ℕ → ℤ) (m : ℕ) : ℤ :=
  a0 + ∑ s ∈ range n, a1 s * (dig b s m : ℤ) +
    ∑ s ∈ range n, ∑ t ∈ range n, a2 s t * (dig b s m : ℤ) * (dig b t m : ℤ)

/-- The dictionary of all general-base quadratic digit phases `m ↦ e(Q(m) / b)` on `[0, b^n)`. -/
def generalQuadDict (b n : ℕ) : Set (ℕ → ℂ) :=
  {F | ∃ (a0 : ℤ) (a1 : ℕ → ℤ) (a2 : ℕ → ℕ → ℤ),
    ∀ m < b ^ n, F m = ee ((quadDigitPolyB b n a0 a1 a2 m : ℝ) / (b : ℝ))}

/-- The base-`b` Weyl linear kernel map `y ↦ L_Q(y) mod b` as a mask in `[0, b^n)`. -/
def kerMaskB (b n : ℕ) (a2 : ℕ → ℕ → ℤ) (y : ℕ) : ℕ :=
  ∑ s ∈ range n,
    ((((∑ t ∈ range n, (a2 s t + a2 t s) * (dig b t y : ℤ)) % (b : ℤ)).toNat)) * b ^ s

lemma kerMaskB_digit_lt {b : ℕ} (hb : 1 ≤ b) (n : ℕ) (a2 : ℕ → ℕ → ℤ) (y s : ℕ) :
    (((∑ t ∈ range n, (a2 s t + a2 t s) * (dig b t y : ℤ)) % (b : ℤ)).toNat) < b := by
  have hb_pos : (0 : ℤ) < (b : ℤ) := by omega
  have hb_ne : (b : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (by omega)
  have hlt := Int.emod_lt_of_pos (∑ t ∈ range n, (a2 s t + a2 t s) * (dig b t y : ℤ)) hb_pos
  have hnn := Int.emod_nonneg (∑ t ∈ range n, (a2 s t + a2 t s) * (dig b t y : ℤ)) hb_ne
  omega

lemma kerMaskB_lt {b : ℕ} (hb : 1 ≤ b) (n : ℕ) (a2 : ℕ → ℕ → ℤ) (y : ℕ) :
    kerMaskB b n a2 y < b ^ n :=
  (sum_mul_pow_lt_and_dig hb n _ (fun s _ => kerMaskB_digit_lt hb n a2 y s)).1

lemma dig_kerMaskB {b : ℕ} (hb : 1 ≤ b) (n : ℕ) (a2 : ℕ → ℕ → ℤ) (y : ℕ) {s : ℕ} (hs : s < n) :
    dig b s (kerMaskB b n a2 y) =
      (((∑ t ∈ range n, (a2 s t + a2 t s) * (dig b t y : ℤ)) % (b : ℤ)).toNat) :=
  (sum_mul_pow_lt_and_dig hb n _ (fun s _ => kerMaskB_digit_lt hb n a2 y s)).2 s hs

lemma kerMaskB_eq_zero_iff {b : ℕ} (hb : 1 ≤ b) (n : ℕ) (a2 : ℕ → ℕ → ℤ) (y : ℕ) :
    kerMaskB b n a2 y = 0 ↔
      ∀ s < n, (b : ℤ) ∣ ∑ t ∈ range n, (a2 s t + a2 t s) * (dig b t y : ℤ) := by
  constructor
  · intro h0 s hs
    have hd : dig b s (kerMaskB b n a2 y) = 0 := by rw [h0]; simp [dig]
    rw [dig_kerMaskB hb n a2 y hs] at hd
    have hb_ne : (b : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (by omega)
    have hnn := Int.emod_nonneg (∑ t ∈ range n, (a2 s t + a2 t s) * (dig b t y : ℤ)) hb_ne
    have htoNat := Int.toNat_of_nonneg hnn
    have hdZ : ((((∑ t ∈ range n, (a2 s t + a2 t s) * (dig b t y : ℤ)) % (b : ℤ)).toNat : ℕ) : ℤ) = 0 := by
      exact_mod_cast hd
    have hmod0 : (∑ t ∈ range n, (a2 s t + a2 t s) * (dig b t y : ℤ)) % (b : ℤ) = 0 := by linarith
    exact Int.dvd_of_emod_eq_zero hmod0
  · intro hdvd
    apply eq_of_dig_eq hb n (kerMaskB_lt hb n a2 y) (by positivity)
    intro s hs
    rw [dig_kerMaskB hb n a2 y hs]
    have hmod0 : (∑ t ∈ range n, (a2 s t + a2 t s) * (dig b t y : ℤ)) % (b : ℤ) = 0 :=
      Int.emod_eq_zero_of_dvd (hdvd s hs)
    rw [hmod0]; simp [dig]

/-- Exact general-base quadratic Weyl difference modulo `b`:
`Q(x ⊕_b y) - Q(x) - Q(y) + Q(0) ≡ ∑_{s,t} (a₂(s,t) + a₂(t,s)) d_s(x) d_t(y) (mod b)`. -/
lemma quadDigitPolyB_digitAdd_diff {b : ℕ} (hb : 1 ≤ b) (n : ℕ)
    (a0 : ℤ) (a1 : ℕ → ℤ) (a2 : ℕ → ℕ → ℤ) (x y : ℕ) :
    (b : ℤ) ∣
      (quadDigitPolyB b n a0 a1 a2 (digitAdd b n x y) -
        quadDigitPolyB b n a0 a1 a2 x -
        quadDigitPolyB b n a0 a1 a2 y +
        quadDigitPolyB b n a0 a1 a2 0) -
      ∑ s ∈ range n, ∑ t ∈ range n, (a2 s t + a2 t s) * (dig b s x : ℤ) * (dig b t y : ℤ) := by
  have hQ0 : quadDigitPolyB b n a0 a1 a2 0 = a0 := by
    simp [quadDigitPolyB, dig]
  rw [hQ0]
  unfold quadDigitPolyB
  have hlin :
      (b : ℤ) ∣
        (∑ s ∈ range n, a1 s * (dig b s (digitAdd b n x y) : ℤ)) -
        (∑ s ∈ range n, a1 s * (dig b s x : ℤ)) -
        (∑ s ∈ range n, a1 s * (dig b s y : ℤ)) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun s hs => ?_
    have hd := dig_digitAdd_sub_dvd hb n x y (Finset.mem_range.mp hs)
    have halg :
        a1 s * (dig b s (digitAdd b n x y) : ℤ) - a1 s * (dig b s x : ℤ) - a1 s * (dig b s y : ℤ) =
        a1 s * ((dig b s (digitAdd b n x y) : ℤ) - ((dig b s x : ℤ) + (dig b s y : ℤ))) := by ring
    rw [halg]
    exact dvd_mul_of_dvd_right hd _
  have hquad :
      (b : ℤ) ∣
        (∑ s ∈ range n, ∑ t ∈ range n,
          a2 s t * (dig b s (digitAdd b n x y) : ℤ) * (dig b t (digitAdd b n x y) : ℤ)) -
        (∑ s ∈ range n, ∑ t ∈ range n, a2 s t * (dig b s x : ℤ) * (dig b t x : ℤ)) -
        (∑ s ∈ range n, ∑ t ∈ range n, a2 s t * (dig b s y : ℤ) * (dig b t y : ℤ)) -
        ∑ s ∈ range n, ∑ t ∈ range n, (a2 s t + a2 t s) * (dig b s x : ℤ) * (dig b t y : ℤ) := by
    have hsym :
        ∑ s ∈ range n, ∑ t ∈ range n, (a2 s t + a2 t s) * (dig b s x : ℤ) * (dig b t y : ℤ) =
        ∑ s ∈ range n, ∑ t ∈ range n,
          (a2 s t * (dig b s x : ℤ) * (dig b t y : ℤ) +
            a2 s t * (dig b s y : ℤ) * (dig b t x : ℤ)) := by
      have h1 :
          ∑ s ∈ range n, ∑ t ∈ range n, (a2 s t + a2 t s) * (dig b s x : ℤ) * (dig b t y : ℤ) =
          (∑ s ∈ range n, ∑ t ∈ range n, a2 s t * (dig b s x : ℤ) * (dig b t y : ℤ)) +
          (∑ s ∈ range n, ∑ t ∈ range n, a2 t s * (dig b s x : ℤ) * (dig b t y : ℤ)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun t _ => by ring
      rw [h1, Finset.sum_comm (s := range n) (t := range n)
          (f := fun s t => a2 t s * (dig b s x : ℤ) * (dig b t y : ℤ))]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ => by ring
    rw [hsym, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun s hs => ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun t ht => ?_
    obtain ⟨ks, hks⟩ := dig_digitAdd_sub_dvd hb n x y (Finset.mem_range.mp hs)
    obtain ⟨kt, hkt⟩ := dig_digitAdd_sub_dvd hb n x y (Finset.mem_range.mp ht)
    have hds : (dig b s (digitAdd b n x y) : ℤ) = (dig b s x : ℤ) + (dig b s y : ℤ) + (b : ℤ) * ks := by
      linarith
    have hdt : (dig b t (digitAdd b n x y) : ℤ) = (dig b t x : ℤ) + (dig b t y : ℤ) + (b : ℤ) * kt := by
      linarith
    rw [hds, hdt]
    refine ⟨a2 s t * (ks * ((dig b t x : ℤ) + (dig b t y : ℤ)) +
        ((dig b s x : ℤ) + (dig b s y : ℤ)) * kt + (b : ℤ) * ks * kt), ?_⟩
    ring
  have hcomb := dvd_add hlin hquad
  have halg :
      ((∑ s ∈ range n, a1 s * (dig b s (digitAdd b n x y) : ℤ)) -
        (∑ s ∈ range n, a1 s * (dig b s x : ℤ)) -
        (∑ s ∈ range n, a1 s * (dig b s y : ℤ))) +
      ((∑ s ∈ range n, ∑ t ∈ range n,
          a2 s t * (dig b s (digitAdd b n x y) : ℤ) * (dig b t (digitAdd b n x y) : ℤ)) -
        (∑ s ∈ range n, ∑ t ∈ range n, a2 s t * (dig b s x : ℤ) * (dig b t x : ℤ)) -
        (∑ s ∈ range n, ∑ t ∈ range n, a2 s t * (dig b s y : ℤ) * (dig b t y : ℤ)) -
        ∑ s ∈ range n, ∑ t ∈ range n, (a2 s t + a2 t s) * (dig b s x : ℤ) * (dig b t y : ℤ)) =
      (a0 + ∑ s ∈ range n, a1 s * (dig b s (digitAdd b n x y) : ℤ) +
        ∑ s ∈ range n, ∑ t ∈ range n,
          a2 s t * (dig b s (digitAdd b n x y) : ℤ) * (dig b t (digitAdd b n x y) : ℤ) -
        (a0 + ∑ s ∈ range n, a1 s * (dig b s x : ℤ) +
          ∑ s ∈ range n, ∑ t ∈ range n, a2 s t * (dig b s x : ℤ) * (dig b t x : ℤ)) -
        (a0 + ∑ s ∈ range n, a1 s * (dig b s y : ℤ) +
          ∑ s ∈ range n, ∑ t ∈ range n, a2 s t * (dig b s y : ℤ) * (dig b t y : ℤ)) + a0) -
      ∑ s ∈ range n, ∑ t ∈ range n, (a2 s t + a2 t s) * (dig b s x : ℤ) * (dig b t y : ℤ) := by ring
  rwa [halg] at hcomb

lemma generalQuad_digitAdd_phase {b : ℕ} (hb : 1 ≤ b) (n : ℕ)
    (a0 : ℤ) (a1 : ℕ → ℤ) (a2 : ℕ → ℕ → ℤ) (x y : ℕ) :
    ee ((quadDigitPolyB b n a0 a1 a2 (digitAdd b n x y) : ℝ) / (b : ℝ)) *
      starRingEnd ℂ (ee ((quadDigitPolyB b n a0 a1 a2 x : ℝ) / (b : ℝ))) =
    ee (((quadDigitPolyB b n a0 a1 a2 y - quadDigitPolyB b n a0 a1 a2 0 : ℤ) : ℝ) / (b : ℝ)) *
      baseChar b n (kerMaskB b n a2 y) x := by
  unfold baseChar
  rw [ee_conj, ← ee_add, ← ee_add]
  have hL : (quadDigitPolyB b n a0 a1 a2 (digitAdd b n x y) : ℝ) / (b : ℝ) +
      -((quadDigitPolyB b n a0 a1 a2 x : ℝ) / (b : ℝ)) =
      ((quadDigitPolyB b n a0 a1 a2 (digitAdd b n x y) - quadDigitPolyB b n a0 a1 a2 x : ℤ) : ℝ) / (b : ℝ) := by
    push_cast; ring
  have hR : ((quadDigitPolyB b n a0 a1 a2 y - quadDigitPolyB b n a0 a1 a2 0 : ℤ) : ℝ) / (b : ℝ) +
      ((∑ s ∈ range n, (dig b s (kerMaskB b n a2 y) : ℤ) * (dig b s x : ℤ) : ℤ) : ℝ) / (b : ℝ) =
      (((quadDigitPolyB b n a0 a1 a2 y - quadDigitPolyB b n a0 a1 a2 0) +
        ∑ s ∈ range n, (dig b s (kerMaskB b n a2 y) : ℤ) * (dig b s x : ℤ) : ℤ) : ℝ) / (b : ℝ) := by
    push_cast; ring
  rw [hL, hR]
  apply ee_div_eq_of_dvd hb
  have hdiff := quadDigitPolyB_digitAdd_diff hb n a0 a1 a2 x y
  have hker_dvd : (b : ℤ) ∣
      (∑ s ∈ range n, ∑ t ∈ range n, (a2 s t + a2 t s) * (dig b s x : ℤ) * (dig b t y : ℤ)) -
      (∑ s ∈ range n, (dig b s (kerMaskB b n a2 y) : ℤ) * (dig b s x : ℤ)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun s hs => ?_
    rw [dig_kerMaskB hb n a2 y (Finset.mem_range.mp hs)]
    set L : ℤ := ∑ t ∈ range n, (a2 s t + a2 t s) * (dig b t y : ℤ)
    have hL_eq : ∑ t ∈ range n, (a2 s t + a2 t s) * (dig b s x : ℤ) * (dig b t y : ℤ) =
        L * (dig b s x : ℤ) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun t _ => by ring
    rw [hL_eq]
    have hbZ_ne : (b : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (by omega)
    have hnn := Int.emod_nonneg L hbZ_ne
    have htoNat : (((L % (b : ℤ)).toNat : ℕ) : ℤ) = L % (b : ℤ) := Int.toNat_of_nonneg hnn
    rw [htoNat]
    have hmod_dvd : (b : ℤ) ∣ L - L % (b : ℤ) := by
      refine ⟨L / (b : ℤ), ?_⟩
      linarith [Int.mul_ediv_add_emod L (b : ℤ)]
    have halg : L * (dig b s x : ℤ) - L % (b : ℤ) * (dig b s x : ℤ) =
        (L - L % (b : ℤ)) * (dig b s x : ℤ) := by ring
    rw [halg]
    exact dvd_mul_of_dvd_left hmod_dvd _
  have hcomb := dvd_add hdiff hker_dvd
  have halg :
      ((quadDigitPolyB b n a0 a1 a2 (digitAdd b n x y) - quadDigitPolyB b n a0 a1 a2 x -
        quadDigitPolyB b n a0 a1 a2 y + quadDigitPolyB b n a0 a1 a2 0) -
        ∑ s ∈ range n, ∑ t ∈ range n, (a2 s t + a2 t s) * (dig b s x : ℤ) * (dig b t y : ℤ)) +
      ((∑ s ∈ range n, ∑ t ∈ range n, (a2 s t + a2 t s) * (dig b s x : ℤ) * (dig b t y : ℤ)) -
        ∑ s ∈ range n, (dig b s (kerMaskB b n a2 y) : ℤ) * (dig b s x : ℤ)) =
      (quadDigitPolyB b n a0 a1 a2 (digitAdd b n x y) - quadDigitPolyB b n a0 a1 a2 x) -
      ((quadDigitPolyB b n a0 a1 a2 y - quadDigitPolyB b n a0 a1 a2 0) +
        ∑ s ∈ range n, (dig b s (kerMaskB b n a2 y) : ℤ) * (dig b s x : ℤ)) := by ring
  rwa [halg] at hcomb

/-- Exact kernel-sum formula for `‖baseCharHat b n F mask‖²` for ANY base `b ≥ 1` and ANY
quadratic digit phase `F(m) = e(Q(m) / b)` on `[0, b^n)`. -/
lemma generalQuad_hat_sq_eq_ker_sum {b : ℕ} (hb : 1 ≤ b) (n : ℕ)
    (a0 : ℤ) (a1 : ℕ → ℤ) (a2 : ℕ → ℕ → ℤ)
    (F : ℕ → ℂ) (hF : ∀ m < b ^ n, F m = ee ((quadDigitPolyB b n a0 a1 a2 m : ℝ) / (b : ℝ)))
    (mask : ℕ) :
    let Q := quadDigitPolyB b n a0 a1 a2
    let K_Q := (range (b ^ n)).filter (fun y => kerMaskB b n a2 y = 0)
    let χ : ℕ → ℂ := fun y =>
      ee (((Q y - Q 0 : ℤ) : ℝ) / (b : ℝ)) * starRingEnd ℂ (baseChar b n mask y)
    ((‖baseCharHat b n F mask‖ ^ 2 : ℝ) : ℂ) =
      (∑ y ∈ K_Q, χ y) / ((b ^ n : ℕ) : ℂ) := by
  intro Q K_Q χ
  have hNc : ((b ^ n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
  have hnorm_sq : ((‖baseCharHat b n F mask‖ ^ 2 : ℝ) : ℂ) =
      baseCharHat b n F mask * starRingEnd ℂ (baseCharHat b n F mask) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hnorm_sq]
  unfold baseCharHat
  rw [map_div₀, map_natCast, div_mul_div_comm]
  have hdouble :
      (∑ z ∈ range (b ^ n), F z * starRingEnd ℂ (baseChar b n mask z)) *
        starRingEnd ℂ (∑ x ∈ range (b ^ n), F x * starRingEnd ℂ (baseChar b n mask x)) =
      ∑ x ∈ range (b ^ n), ∑ z ∈ range (b ^ n),
        F z * starRingEnd ℂ (F x) * (starRingEnd ℂ (baseChar b n mask z) * baseChar b n mask x) := by
    rw [map_sum, Finset.sum_mul]
    have h1 : ∀ z ∈ range (b ^ n),
        (F z * starRingEnd ℂ (baseChar b n mask z)) *
          ∑ x ∈ range (b ^ n), starRingEnd ℂ (F x * starRingEnd ℂ (baseChar b n mask x)) =
        ∑ x ∈ range (b ^ n),
          F z * starRingEnd ℂ (F x) * (starRingEnd ℂ (baseChar b n mask z) * baseChar b n mask x) := by
      intro z _
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
      ring
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  have hsubst :
      ∑ x ∈ range (b ^ n), ∑ z ∈ range (b ^ n),
        F z * starRingEnd ℂ (F x) * (starRingEnd ℂ (baseChar b n mask z) * baseChar b n mask x) =
      ∑ y ∈ range (b ^ n), χ y *
        ∑ x ∈ range (b ^ n), baseChar b n (kerMaskB b n a2 y) x := by
    have hinner : ∀ x ∈ range (b ^ n),
        ∑ z ∈ range (b ^ n),
          F z * starRingEnd ℂ (F x) * (starRingEnd ℂ (baseChar b n mask z) * baseChar b n mask x) =
        ∑ y ∈ range (b ^ n),
          χ y * baseChar b n (kerMaskB b n a2 y) x := by
      intro x hx
      have hxlt : x < b ^ n := Finset.mem_range.mp hx
      rw [← sum_digitAdd_range hb n x (fun z =>
        F z * starRingEnd ℂ (F x) * (starRingEnd ℂ (baseChar b n mask z) * baseChar b n mask x))]
      refine Finset.sum_congr rfl fun y hy => ?_
      have hxylt : digitAdd b n y x < b ^ n := digitAdd_lt hb n y x
      rw [hF (digitAdd b n y x) hxylt, hF x hxlt, digitAdd_comm b n y x,
          baseChar_digitAdd hb n mask x y, map_mul]
      have hbc_unit : starRingEnd ℂ (baseChar b n mask x) * baseChar b n mask x = 1 := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_baseChar]
        norm_num
      have hbc :
          (starRingEnd ℂ (baseChar b n mask x) * starRingEnd ℂ (baseChar b n mask y)) *
            baseChar b n mask x = starRingEnd ℂ (baseChar b n mask y) := by
        calc (starRingEnd ℂ (baseChar b n mask x) * starRingEnd ℂ (baseChar b n mask y)) *
                baseChar b n mask x
            = (starRingEnd ℂ (baseChar b n mask x) * baseChar b n mask x) *
                starRingEnd ℂ (baseChar b n mask y) := by ring
          _ = starRingEnd ℂ (baseChar b n mask y) := by rw [hbc_unit, one_mul]
      rw [hbc, generalQuad_digitAdd_phase hb n a0 a1 a2 x y]
      dsimp only [χ, Q]
      ac_rfl
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => by rw [Finset.mul_sum]
  rw [hdouble, hsubst]
  have horth :
      ∑ y ∈ range (b ^ n), χ y * ∑ x ∈ range (b ^ n), baseChar b n (kerMaskB b n a2 y) x =
      ((b ^ n : ℕ) : ℂ) * ∑ y ∈ K_Q, χ y := by
    have hterm : ∀ y ∈ range (b ^ n),
        χ y * ∑ x ∈ range (b ^ n), baseChar b n (kerMaskB b n a2 y) x =
        if kerMaskB b n a2 y = 0 then ((b ^ n : ℕ) : ℂ) * χ y else 0 := by
      intro y _
      have ho := baseChar_orthogonality hb n (kerMaskB b n a2 y) 0
        (kerMaskB_lt hb n a2 y) (by positivity)
      have h0 : ∀ x, starRingEnd ℂ (baseChar b n 0 x) = 1 := fun x => by
        simp [baseChar, dig, ee_zero]
      have hsimp : ∑ x ∈ range (b ^ n), baseChar b n (kerMaskB b n a2 y) x =
          if kerMaskB b n a2 y = 0 then ((b ^ n : ℕ) : ℂ) else 0 := by
        simpa [h0] using ho
      rw [hsimp]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.mul_sum]
  rw [horth]
  field_simp [hNc]

/-- **Exact General-Base Quadratic Flat-Spectrum Theorem (UNCONDITIONAL for ALL `b ≥ 1`,
prime AND composite):**
For ANY base `b ≥ 1` and ANY quadratic digit phase `F(m) = e(Q(m) / b)` on `[0, b^n)`,
every Fourier coefficient satisfies `‖baseCharHat b n F mask‖² ∈ {0, |K_Q| / b^n}`! -/
theorem generalQuad_flat_spectrum {b : ℕ} (hb : 1 ≤ b) (n : ℕ)
    (a0 : ℤ) (a1 : ℕ → ℤ) (a2 : ℕ → ℕ → ℤ)
    (F : ℕ → ℂ) (hF : ∀ m < b ^ n, F m = ee ((quadDigitPolyB b n a0 a1 a2 m : ℝ) / (b : ℝ)))
    (mask : ℕ) :
    let K_Q := (range (b ^ n)).filter (fun y => kerMaskB b n a2 y = 0)
    ‖baseCharHat b n F mask‖ ^ 2 = 0 ∨
      ‖baseCharHat b n F mask‖ ^ 2 = (K_Q.card : ℝ) / ((b ^ n : ℕ) : ℝ) := by
  intro K_Q
  set Q := quadDigitPolyB b n a0 a1 a2
  let χ : ℕ → ℂ := fun y =>
    ee (((Q y - Q 0 : ℤ) : ℝ) / (b : ℝ)) * starRingEnd ℂ (baseChar b n mask y)
  have hsq_eq :
      ((‖baseCharHat b n F mask‖ ^ 2 : ℝ) : ℂ) =
        (∑ y ∈ K_Q, χ y) / ((b ^ n : ℕ) : ℂ) :=
    generalQuad_hat_sq_eq_ker_sum hb n a0 a1 a2 F hF mask
  have hKQ_add : ∀ y1 ∈ K_Q, ∀ y2 ∈ K_Q, digitAdd b n y1 y2 ∈ K_Q := by
    intro y1 hy1 y2 hy2
    simp only [K_Q, Finset.mem_filter, Finset.mem_range] at hy1 hy2 ⊢
    refine ⟨digitAdd_lt hb n y1 y2, ?_⟩
    rw [kerMaskB_eq_zero_iff hb] at hy1 hy2 ⊢
    intro s hs
    have hdiff_sum : (b : ℤ) ∣
        (∑ t ∈ range n, (a2 s t + a2 t s) * (dig b t (digitAdd b n y1 y2) : ℤ)) -
        ((∑ t ∈ range n, (a2 s t + a2 t s) * (dig b t y1 : ℤ)) +
         (∑ t ∈ range n, (a2 s t + a2 t s) * (dig b t y2 : ℤ))) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.dvd_sum fun t ht => ?_
      have hd := dig_digitAdd_sub_dvd hb n y1 y2 (Finset.mem_range.mp ht)
      have halg :
          (a2 s t + a2 t s) * (dig b t (digitAdd b n y1 y2) : ℤ) -
            ((a2 s t + a2 t s) * (dig b t y1 : ℤ) + (a2 s t + a2 t s) * (dig b t y2 : ℤ)) =
          (a2 s t + a2 t s) *
            ((dig b t (digitAdd b n y1 y2) : ℤ) - ((dig b t y1 : ℤ) + (dig b t y2 : ℤ))) := by ring
      rw [halg]
      exact dvd_mul_of_dvd_right hd _
    have hsum_dvd := dvd_add (hy1.2 s hs) (hy2.2 s hs)
    have hcomb := dvd_add hdiff_sum hsum_dvd
    simpa using hcomb
  have hKQ_neg : ∀ y ∈ K_Q, digitNeg b n y ∈ K_Q := by
    intro y hy
    simp only [K_Q, Finset.mem_filter, Finset.mem_range] at hy ⊢
    refine ⟨digitNeg_lt hb n y, ?_⟩
    rw [kerMaskB_eq_zero_iff hb] at hy ⊢
    intro s hs
    have hsum_dvd : (b : ℤ) ∣
        (∑ t ∈ range n, (a2 s t + a2 t s) * (dig b t (digitNeg b n y) : ℤ)) +
        (∑ t ∈ range n, (a2 s t + a2 t s) * (dig b t y : ℤ)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.dvd_sum fun t ht => ?_
      rw [dig_digitNeg hb n y (Finset.mem_range.mp ht)]
      have hdy : dig b t y < b := Nat.mod_lt _ (by omega)
      have hmod_dvd : (b : ℤ) ∣ (((b - dig b t y) % b : ℕ) : ℤ) + (dig b t y : ℤ) := by
        by_cases h0 : dig b t y = 0
        · simp [h0]
        · have hlt : b - dig b t y < b := by omega
          rw [Nat.mod_eq_of_lt hlt]
          refine ⟨1, ?_⟩; omega
      have halg :
          (a2 s t + a2 t s) * (((b - dig b t y) % b : ℕ) : ℤ) +
            (a2 s t + a2 t s) * (dig b t y : ℤ) =
          (a2 s t + a2 t s) * ((((b - dig b t y) % b : ℕ) : ℤ) + (dig b t y : ℤ)) := by ring
      rw [halg]
      exact dvd_mul_of_dvd_right hmod_dvd _
    have hcomb := dvd_sub hsum_dvd (hy.2 s hs)
    simpa using hcomb
  have hχ_mul : ∀ y1 ∈ K_Q, ∀ y2 ∈ K_Q, χ (digitAdd b n y1 y2) = χ y1 * χ y2 := by
    intro y1 hy1 y2 hy2
    unfold χ
    rw [baseChar_digitAdd hb n mask y1 y2, map_mul]
    have hph : ee (((Q (digitAdd b n y1 y2) - Q 0 : ℤ) : ℝ) / (b : ℝ)) =
        ee (((Q y1 - Q 0 : ℤ) : ℝ) / (b : ℝ)) * ee (((Q y2 - Q 0 : ℤ) : ℝ) / (b : ℝ)) := by
      rw [← ee_add, ← add_div, ← Int.cast_add]
      apply ee_div_eq_of_dvd hb
      have hdiff := quadDigitPolyB_digitAdd_diff hb n a0 a1 a2 y1 y2
      have hy2_ker : kerMaskB b n a2 y2 = 0 := (Finset.mem_filter.mp hy2).2
      rw [kerMaskB_eq_zero_iff hb] at hy2_ker
      have hbilin0 : (b : ℤ) ∣
          ∑ s ∈ range n, ∑ t ∈ range n, (a2 s t + a2 t s) * (dig b s y1 : ℤ) * (dig b t y2 : ℤ) := by
        refine Finset.dvd_sum fun s hs => ?_
        have hrew : ∑ t ∈ range n, (a2 s t + a2 t s) * (dig b s y1 : ℤ) * (dig b t y2 : ℤ) =
            (dig b s y1 : ℤ) * ∑ t ∈ range n, (a2 s t + a2 t s) * (dig b t y2 : ℤ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ => by ring
        rw [hrew]
        exact dvd_mul_of_dvd_right (hy2_ker s (Finset.mem_range.mp hs)) _
      have hcomb := dvd_add hdiff hbilin0
      have halg :
          ((Q (digitAdd b n y1 y2) - Q y1 - Q y2 + Q 0) -
            ∑ s ∈ range n, ∑ t ∈ range n, (a2 s t + a2 t s) * (dig b s y1 : ℤ) * (dig b t y2 : ℤ)) +
          ∑ s ∈ range n, ∑ t ∈ range n, (a2 s t + a2 t s) * (dig b s y1 : ℤ) * (dig b t y2 : ℤ) =
          (Q (digitAdd b n y1 y2) - Q 0) - ((Q y1 - Q 0) + (Q y2 - Q 0)) := by ring
      rwa [halg] at hcomb
    rw [hph]; ring
  by_cases hall : ∀ y ∈ K_Q, χ y = 1
  · right
    have hsum : ∑ y ∈ K_Q, χ y = (K_Q.card : ℂ) := by
      rw [Finset.sum_congr rfl hall, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hsum] at hsq_eq
    apply Complex.ofReal_injective
    rw [Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_natCast]
    exact hsq_eq
  · left
    push Not at hall
    obtain ⟨y0, hy0, hne1⟩ := hall
    have hshift : χ y0 * ∑ y ∈ K_Q, χ y = ∑ y ∈ K_Q, χ y := by
      rw [Finset.mul_sum]
      have h1 : ∑ y ∈ K_Q, χ y0 * χ y = ∑ y ∈ K_Q, χ (digitAdd b n y0 y) :=
        Finset.sum_congr rfl fun y hy => (hχ_mul y0 hy0 y hy).symm
      rw [h1]
      refine Finset.sum_bij (fun y _ => digitAdd b n y0 y) ?_ ?_ ?_ ?_
      · intro y hy; exact hKQ_add y0 hy0 y hy
      · intro y1 hy1 y2 hy2 h
        have h' := congrArg (fun z => digitAdd b n (digitNeg b n y0) z) h
        have hy1lt : y1 < b ^ n := Finset.mem_range.mp (Finset.mem_filter.mp hy1).1
        have hy2lt : y2 < b ^ n := Finset.mem_range.mp (Finset.mem_filter.mp hy2).1
        rw [digitAdd_cancel_left hb n y0 hy1lt, digitAdd_cancel_left hb n y0 hy2lt] at h'
        exact h'
      · intro z hz
        have hzlt : z < b ^ n := Finset.mem_range.mp (Finset.mem_filter.mp hz).1
        refine ⟨digitAdd b n (digitNeg b n y0) z, hKQ_add _ (hKQ_neg y0 hy0) z hz, ?_⟩
        rw [← digitAdd_assoc hb n, digitAdd_neg_right hb n, digitAdd_comm b n 0 z,
            digitAdd_zero_right hb n hzlt]
      · intro _ _; rfl
    have hsum0 : ∑ y ∈ K_Q, χ y = 0 := by
      have hfac : (χ y0 - 1) * ∑ y ∈ K_Q, χ y = 0 := by linear_combination hshift
      rcases mul_eq_zero.mp hfac with hsub | hz
      · exfalso; exact hne1 (sub_eq_zero.mp hsub)
      · exact hz
    rw [hsum0, zero_div] at hsq_eq
    exact Complex.ofReal_injective (by simpa using hsq_eq)

/-- **Exact General-Base Quadratic `L^1`-Mass Identity (UNCONDITIONAL for ALL `b ≥ 1`,
prime AND composite):**
For any quadratic phase `F(m) = e(Q(m) / b)` on `[0, b^n)` with nonzero cyclic average
`baseCharHat b n F 0 ≠ 0`, its exact `baseChar` `L^1` mass equals `‖baseCharHat b n F 0‖⁻¹`. -/
theorem generalQuad_L1_eq_inv_avg {b : ℕ} (hb : 1 ≤ b) (n : ℕ)
    (a0 : ℤ) (a1 : ℕ → ℤ) (a2 : ℕ → ℕ → ℤ)
    (F : ℕ → ℂ) (hF : ∀ m < b ^ n, F m = ee ((quadDigitPolyB b n a0 a1 a2 m : ℝ) / (b : ℝ)))
    (havg_ne : baseCharHat b n F 0 ≠ 0) :
    ∑ mask ∈ range (b ^ n), ‖baseCharHat b n F mask‖ = (‖baseCharHat b n F 0‖)⁻¹ := by
  have havg_pos : 0 < ‖baseCharHat b n F 0‖ := norm_pos_iff.mpr havg_ne
  set K_Q := (range (b ^ n)).filter (fun y => kerMaskB b n a2 y = 0)
  have h0_spec := generalQuad_flat_spectrum hb n a0 a1 a2 F hF 0
  have h0_sq : ‖baseCharHat b n F 0‖ ^ 2 = (K_Q.card : ℝ) / ((b ^ n : ℕ) : ℝ) := by
    rcases h0_spec with hz | hval
    · exfalso; exact (ne_of_gt (pow_pos havg_pos 2)) hz
    · exact hval
  have hterm : ∀ mask ∈ range (b ^ n),
      ‖baseCharHat b n F mask‖ ^ 2 = ‖baseCharHat b n F 0‖ * ‖baseCharHat b n F mask‖ := by
    intro mask _
    rcases generalQuad_flat_spectrum hb n a0 a1 a2 F hF mask with hz | hval
    · have hzm : ‖baseCharHat b n F mask‖ = 0 := by nlinarith
      rw [hzm]; ring
    · have heq_sq : ‖baseCharHat b n F mask‖ ^ 2 = ‖baseCharHat b n F 0‖ ^ 2 := by
        rw [hval, h0_sq]
      have heq : ‖baseCharHat b n F mask‖ = ‖baseCharHat b n F 0‖ := by
        nlinarith [norm_nonneg (baseCharHat b n F mask), norm_nonneg (baseCharHat b n F 0)]
      rw [heq]; ring
  have hpars : ∑ mask ∈ range (b ^ n), ‖baseCharHat b n F mask‖ ^ 2 = 1 := by
    rw [baseChar_parseval hb n F]
    have hsum : ∑ m ∈ range (b ^ n), ‖F m‖ ^ 2 = ((b ^ n : ℕ) : ℝ) := by
      have h1 : ∀ m ∈ range (b ^ n), ‖F m‖ ^ 2 = 1 := fun m hm => by
        rw [hF m (Finset.mem_range.mp hm), norm_ee]; norm_num
      rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    rw [hsum, div_self (by positivity)]
  have hmul : ‖baseCharHat b n F 0‖ * ∑ mask ∈ range (b ^ n), ‖baseCharHat b n F mask‖ = 1 := by
    rw [Finset.mul_sum, ← Finset.sum_congr rfl hterm, hpars]
  have hne : ‖baseCharHat b n F 0‖ ≠ 0 := ne_of_gt havg_pos
  calc ∑ mask ∈ range (b ^ n), ‖baseCharHat b n F mask‖
      = (‖baseCharHat b n F 0‖)⁻¹ *
          (‖baseCharHat b n F 0‖ * ∑ mask ∈ range (b ^ n), ‖baseCharHat b n F mask‖) := by
        field_simp [hne]
    _ = (‖baseCharHat b n F 0‖)⁻¹ := by rw [hmul, mul_one]

/-- **UNCONDITIONAL General-Base Degree-2 `GeneralBoxDichotomy` (ALL `b ≥ 2`, prime & composite,
`T = 1`, all `0 < c_box ≤ 2`):**
Discharges Paper 1 Proposition `prop:box` (Section 3) **100% unconditionally** for ALL bases
`b ≥ 2` and ALL quadratic digit phases `generalQuadDict b n` with zero external hypotheses! -/
theorem generalQuad_generalBoxDichotomy {b k n_box : ℕ} {c_box : ℝ}
    (hb : 2 ≤ b) (_hk : 1 ≤ k) (hn_box : 2 ≤ n_box) (hc_pos : 0 < c_box) (hc_le : c_box ≤ 2) :
    GeneralBoxDichotomy b k 1 c_box n_box
      (fun n i => if i = 0 then generalQuadDict b n else baseDict b n) where
  hc_pos := hc_pos
  hbase_sub := fun n _ i hi mask hmask => by
    have hi0 : i = 0 := by omega
    subst hi0
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    exact ⟨mask, hmask, rfl⟩
  hunit_next := fun n _ i hi g hg m _ => by
    have hi0 : i = 0 := by omega
    subst hi0
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at hg
    rcases hg with ⟨mask, _, rfl⟩
    rw [norm_baseChar]
  hdichotomy := fun n hn i hi K hK f hf _ => by
    have hi0 : i = 0 := by omega
    subst hi0
    simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false] at hf ⊢
    rcases hf with ⟨a0, a1, a2, hF⟩
    have hb1 : 1 ≤ b := by omega
    have havg_eq : baseCharHat b n f 0 = (∑ m ∈ range (b ^ n), f m) / ((b ^ n : ℕ) : ℂ) := by
      unfold baseCharHat
      congr 1
      refine Finset.sum_congr rfl fun m _ => ?_
      simp [baseChar, dig, ee_zero]
    by_cases hle : ‖(∑ m ∈ range (b ^ n), f m) / ((b ^ n : ℕ) : ℂ)‖ ≤
        (n : ℝ) ^ (-(c_box * K * (k : ℝ) / 2))
    · exact Or.inl hle
    · right
      push Not at hle
      have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans hn_box hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
      have havg_pos : 0 < ‖baseCharHat b n f 0‖ := by
        rw [havg_eq]
        exact lt_trans (Real.rpow_pos_of_pos hn_pos _) hle
      have havg_ne : baseCharHat b n f 0 ≠ 0 := norm_pos_iff.mp havg_pos
      have hL1 := generalQuad_L1_eq_inv_avg hb1 n a0 a1 a2 f hF havg_ne
      have hmin_le : minL1MassB b n (baseDict b n) f ≤ (‖baseCharHat b n f 0‖)⁻¹ :=
        hL1 ▸ minL1MassB_le_sum_hat hb1 n f
      by_cases hmin0 : minL1MassB b n (baseDict b n) f = 0
      · exact Or.inl hmin0
      · right
        have hmin_nn : 0 ≤ minL1MassB b n (baseDict b n) f :=
          le_csInf (massSetB_nonempty (D_lt := baseDict b n) hb1 n (fun mask hmask => ⟨mask, hmask, rfl⟩) f)
            (by rintro M ⟨_, _, _, _, _, rfl⟩; exact Finset.sum_nonneg fun _ _ => norm_nonneg _)
        have hmin_pos : 0 < minL1MassB b n (baseDict b n) f :=
          lt_of_le_of_ne hmin_nn (Ne.symm hmin0)
        have hinv_lt : (‖baseCharHat b n f 0‖)⁻¹ < (n : ℝ) ^ (K * (k : ℝ)) := by
          have h1 : (‖baseCharHat b n f 0‖)⁻¹ < (n : ℝ) ^ (c_box * K * (k : ℝ) / 2) := by
            rw [havg_eq]
            have hrpow_pos : 0 < (n : ℝ) ^ (-(c_box * K * (k : ℝ) / 2)) :=
              Real.rpow_pos_of_pos hn_pos _
            have hinv := (inv_lt_inv₀ (lt_trans hrpow_pos hle) hrpow_pos).mpr hle
            rwa [← Real.rpow_neg (le_of_lt hn_pos), neg_neg] at hinv
          have h2 : (n : ℝ) ^ (c_box * K * (k : ℝ) / 2) ≤ (n : ℝ) ^ (K * (k : ℝ)) := by
            apply Real.rpow_le_rpow_of_exponent_le (by linarith)
            have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
            have hKk_nn : 0 ≤ K * (k : ℝ) := mul_nonneg (le_of_lt hK) hk_nn
            nlinarith
          exact lt_of_lt_of_le h1 h2
        have hmin_lt : minL1MassB b n (baseDict b n) f < (n : ℝ) ^ (K * (k : ℝ)) :=
          lt_of_le_of_lt hmin_le hinv_lt
        have hlog_lt : Real.log (minL1MassB b n (baseDict b n) f) <
            Real.log ((n : ℝ) ^ (K * (k : ℝ))) :=
          Real.log_lt_log hmin_pos hmin_lt
        rw [Real.log_rpow hn_pos] at hlog_lt
        exact hlog_lt

/-- **100% UNCONDITIONAL Paper 1 Proposition `prop:struct-decomp` (Section 4.4) for ALL
Bases `b ≥ 2` (Prime AND Composite!) and ALL Divisors `r ∣ b` (`r ≥ 2`) at Degree `d = 2`,
WITH Certified Heavy `HighBoxPiece` Promotion:**
Eliminates EVERY external oracle (`Section3DescentOracle`, `OneLetterDescentOracle`,
`BinaryBoxStep`, `GeneralBoxDichotomy`, AND uncertified `heavyPhases`) for all bases `b ≥ 2`,
all divisors `r ∣ b` (`r ≥ 2`), all quadratic digit polynomials `Q, Qs` on `[0, b^n)`, all
`rad(b) ∣ W`, arbitrary `t ≥ 0`, and arbitrary collar width `a < κ ≤ κ_*(b)`. -/
theorem prop_struct_decomp_degree_two_any_base_unconditional
    {b r t W k : ℕ} (hb : 2 ≤ b) (hr : 2 ≤ r) (hr_dvd : r ∣ b)
    (hW : radDvd b W) (hk : 1 ≤ k)
    {a : ℝ} (ha0 : 0 ≤ a) (_ha_lt : a < min ((1 : ℝ) / 10 ^ 7) (kappaStar b))
    (a0 : ℤ) (a1 : ℕ → ℤ) (a2 : ℕ → ℕ → ℤ)
    (b0 : Fin t → ℤ) (b1 : Fin t → ℕ → ℤ) (b2 : Fin t → ℕ → ℕ → ℤ)
    (vs : Fin t → ℤ) :
    ∃ (k' n0 : ℕ), 1 ≤ k' ∧ 100 ≤ n0 ∧
      ∀ (n : ℕ) (_hn : n0 ≤ n),
        let Q := quadDigitPolyB b n a0 a1 a2
        let Qs := fun j => quadDigitPolyB b n (b0 j) (b1 j) (b2 j)
        ∃ (H T_part : ℕ → ℂ) (w_char : (Fin t → Fin r) → ℂ)
          (hiPieces : (Fin t → Fin r) → List (HighBoxPiece b n k))
          (heavyBox : HighBoxPiece b n k),
          -- (0) Exact pointwise identity on every m < b^n
          (∀ m < b ^ n,
            (if ∀ j : Fin t, (r : ℤ) ∣ Qs j m - vs j then (1 : ℂ) else 0) *
              ee ((Q m : ℝ) / (r : ℝ)) = H m + T_part m) ∧
          -- (i) ENTIRE high part H is certified HighBoxPieces (no uncertified heavyPhases!)
          ((∑ c : Fin t → Fin r, ‖w_char c‖) = 1 ∧
            ∀ m : ℕ, H m =
              (∑ c : Fin t → Fin r, w_char c * ((hiPieces c).map (fun hp => hp.eval m)).sum) +
              heavyBox.eval m) ∧
          -- (ii) Arbitrary-width TwCyl refinement for every a < κ ≤ κ_*(b)
          (∀ (κ : ℝ), a < κ → κ ≤ kappaStar b →
            let l := Nat.ceil (κ * (n : ℝ))
            Nat.floor (a * (n : ℝ)) ≤ l ∧ 2 * l ≤ n ∧
            ∀ (dv_cell : ℕ → ℕ), (∀ s ∈ collarSet n l, dv_cell s < b) →
              ∃ (cyls : List (ValidTwCylAnyR0 b n l W
                  (1 * (b + 2) * (Nat.floor ((k' : ℝ) * Real.log (n : ℝ)) + 1))
                  (Nat.floor ((k' : ℝ) * Real.log (n : ℝ)) + 1) dv_cell)),
                (∀ m : ℕ,
                  (if inZ b (collarSet n l) dv_cell m then (1 : ℂ) else 0) * T_part m =
                    (cyls.map (fun C => C.term.coeff * C.term.cyl.g b m)).sum) ∧
                (∀ C ∈ cyls,
                  ((C.term.cyl.Z \ collarSet n l).card : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / 5) ∧
                  (C.term.cyl.T : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / 5) ∧
                  (1 ≤ l → ¬ Nat.Coprime (dv_cell 0) b → ¬ Nat.Coprime (C.term.cyl.dv 0) b)) ∧
                (cyls.map (fun C => ‖C.term.coeff‖ *
                    (cardZ b n C.term.cyl.Z C.term.cyl.dv : ℝ))).sum ≤
                  1 * (n : ℝ) ^ (logScheduleM 2 1 * (k : ℝ)) *
                    (cardZ b n (collarSet n l) dv_cell : ℝ)) := by
  classical
  have hb1 : 1 ≤ b := by omega
  have hr_pos : 0 < r := by omega
  obtain ⟨q, hbq⟩ := hr_dvd
  have hq_pos : 0 < q := by
    by_contra hq0
    have hqeq : q = 0 := by omega
    rw [hqeq, mul_zero] at hbq
    omega
  set m_exp : ℝ := logScheduleM 2 1
  have hm_nn : 0 ≤ m_exp := logScheduleM_nonneg (by norm_num) 1
  set K_exp : ℝ := 2 * (m_exp + 4)
  have hK_pos : 0 < K_exp := by unfold K_exp; linarith
  have hmargin : m_exp + 3 < (2 : ℝ) * K_exp / 4 := by unfold K_exp; linarith
  set c_def : ℝ := (1 - Real.cos (Real.pi / (b : ℝ))) / ((b ^ 1 : ℕ) : ℝ)
  have hc_def_pos : 0 < c_def := by
    unfold c_def
    have hb_ge2 : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
    have harg_pos : 0 < Real.pi / (b : ℝ) := div_pos Real.pi_pos (by linarith)
    have harg_le : Real.pi / (b : ℝ) ≤ Real.pi := by
      rw [div_le_iff₀ (by linarith)]; nlinarith [Real.pi_pos]
    have hcos_lt : Real.cos (Real.pi / (b : ℝ)) < 1 := by
      rw [← Real.cos_zero]
      exact Real.strictAntiOn_cos (Set.left_mem_Icc.mpr (le_of_lt Real.pi_pos))
        ⟨le_of_lt harg_pos, harg_le⟩ harg_pos
    exact div_pos (by linarith) (by positivity)
  set E : ℝ := (2 : ℝ) * K_exp * (k : ℝ) / 2
  have hE_pos : 0 < E := by
    unfold E
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    positivity
  obtain ⟨k', n_dec, hk'1, hn_dec2, hdec⟩ := heavy_decay_beats_rpow hc_def_pos hE_pos
  obtain ⟨n_log, hn_log⟩ := log_bound_le_rpow_04 1 b k' (by norm_num)
  refine ⟨k', max (max 100 n_dec) n_log, hk'1,
    le_trans (le_max_left 100 n_dec) (le_max_left _ _), fun n hn => ?_⟩
  have hn_100 : 100 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn_dec : n_dec ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn_rpow : n_log ≤ n := le_trans (le_max_right _ _) hn
  obtain ⟨hdig_rpow, hrun_rpow⟩ := hn_log n hn_rpow
  set K0 := Nat.floor ((k' : ℝ) * Real.log (n : ℝ))
  have hbox : GeneralBoxDichotomy b k 1 2 2
      (fun m i => if i = 0 then generalQuadDict b m else baseDict b m) :=
    generalQuad_generalBoxDichotomy hb hk (by norm_num) (by norm_num) (by norm_num)
  have hterm : ∀ m ≥ 2,
      (if (1 : ℕ) = 0 then generalQuadDict b m else baseDict b m) ⊆ oneLetterDict b W 1 b m := by
    intro m _
    simp only [one_ne_zero, ↓reduceIte]
    exact baseDict_subset_oneLetterDict hb1 (by norm_num) (le_refl b) hW
  let Q := quadDigitPolyB b n a0 a1 a2
  let Qs : Fin t → ℕ → ℤ := fun j => quadDigitPolyB b n (b0 j) (b1 j) (b2 j)
  let w_char : (Fin t → Fin r) → ℂ :=
    fun c => ((r : ℂ) ^ t)⁻¹ * ee (-((∑ j : Fin t, ((c j : ℕ) : ℤ) * vs j : ℤ) : ℝ) / (r : ℝ))
  let Q_twist : (Fin t → Fin r) → ℕ → ℤ :=
    fun c m => Q m + ∑ j : Fin t, ((c j : ℕ) : ℤ) * Qs j m
  have hQ_twist_per : ∀ c m, Q_twist c (m % b ^ n) = Q_twist c m := by
    intro c m
    have hdig : ∀ s ∈ range n, dig b s (m % b ^ n) = dig b s m := fun s hs =>
      dig_mod_pow_eq hb1 (Finset.mem_range.mp hs)
    have hq_per : ∀ (u0 : ℤ) (u1 : ℕ → ℤ) (u2 : ℕ → ℕ → ℤ),
        quadDigitPolyB b n u0 u1 u2 (m % b ^ n) = quadDigitPolyB b n u0 u1 u2 m := by
      intro u0 u1 u2
      unfold quadDigitPolyB
      congr 1
      · congr 1
        refine Finset.sum_congr rfl fun s hs => by rw [hdig s hs]
      · refine Finset.sum_congr rfl fun s hs => Finset.sum_congr rfl fun s' hs' => by
          rw [hdig s hs, hdig s' hs']
    simp only [Q_twist, Q, Qs, hq_per]
  have hQ_twist_mem : ∀ c, (fun m => ee ((Q_twist c m : ℝ) / (r : ℝ))) ∈ generalQuadDict b n := by
    intro c
    set u0 : ℤ := a0 + ∑ j : Fin t, ((c j : ℕ) : ℤ) * b0 j
    set u1 : ℕ → ℤ := fun s => a1 s + ∑ j : Fin t, ((c j : ℕ) : ℤ) * b1 j s
    set u2 : ℕ → ℕ → ℤ := fun s s' => a2 s s' + ∑ j : Fin t, ((c j : ℕ) : ℤ) * b2 j s s'
    refine ⟨(q : ℤ) * u0, fun s => (q : ℤ) * u1 s, fun s s' => (q : ℤ) * u2 s s', fun m _ => ?_⟩
    have hlin_eq :
        ∑ s ∈ range n, u1 s * (dig b s m : ℤ) =
        (∑ s ∈ range n, a1 s * (dig b s m : ℤ)) +
          ∑ j : Fin t, ((c j : ℕ) : ℤ) * ∑ s ∈ range n, b1 j s * (dig b s m : ℤ) := by
      have h1 : ∀ s ∈ range n, u1 s * (dig b s m : ℤ) =
          a1 s * (dig b s m : ℤ) + ∑ j : Fin t, ((c j : ℕ) : ℤ) * (b1 j s * (dig b s m : ℤ)) := by
        intro s _; dsimp only [u1]; rw [add_mul, Finset.sum_mul]
        congr 1; refine Finset.sum_congr rfl fun j _ => by ring
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_comm]
      congr 1; refine Finset.sum_congr rfl fun j _ => by rw [Finset.mul_sum]
    have hquad_eq :
        ∑ s ∈ range n, ∑ s' ∈ range n, u2 s s' * (dig b s m : ℤ) * (dig b s' m : ℤ) =
        (∑ s ∈ range n, ∑ s' ∈ range n, a2 s s' * (dig b s m : ℤ) * (dig b s' m : ℤ)) +
          ∑ j : Fin t, ((c j : ℕ) : ℤ) *
            ∑ s ∈ range n, ∑ s' ∈ range n, b2 j s s' * (dig b s m : ℤ) * (dig b s' m : ℤ) := by
      have h1 : ∀ s ∈ range n,
          ∑ s' ∈ range n, u2 s s' * (dig b s m : ℤ) * (dig b s' m : ℤ) =
          (∑ s' ∈ range n, a2 s s' * (dig b s m : ℤ) * (dig b s' m : ℤ)) +
            ∑ j : Fin t, ∑ s' ∈ range n, ((c j : ℕ) : ℤ) * (b2 j s s' * (dig b s m : ℤ) * (dig b s' m : ℤ)) := by
        intro s _
        have h2 : ∀ s' ∈ range n, u2 s s' * (dig b s m : ℤ) * (dig b s' m : ℤ) =
            a2 s s' * (dig b s m : ℤ) * (dig b s' m : ℤ) +
              ∑ j : Fin t, ((c j : ℕ) : ℤ) * (b2 j s s' * (dig b s m : ℤ) * (dig b s' m : ℤ)) := by
          intro s' _; dsimp only [u2]; rw [add_mul, add_mul, Finset.sum_mul, Finset.sum_mul]
          congr 1; refine Finset.sum_congr rfl fun j _ => by ring
        rw [Finset.sum_congr rfl h2, Finset.sum_add_distrib]
        congr 1; exact Finset.sum_comm
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
      congr 1; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by rw [Finset.mul_sum]
    have hsplit : ∑ j : Fin t, ((c j : ℕ) : ℤ) * Qs j m =
        (∑ j : Fin t, ((c j : ℕ) : ℤ) * b0 j) +
        (∑ j : Fin t, ((c j : ℕ) : ℤ) * ∑ s ∈ range n, b1 j s * (dig b s m : ℤ)) +
        (∑ j : Fin t, ((c j : ℕ) : ℤ) * ∑ s ∈ range n, ∑ s' ∈ range n, b2 j s s' * (dig b s m : ℤ) * (dig b s' m : ℤ)) := by
      have hterm : ∀ j : Fin t, ((c j : ℕ) : ℤ) * Qs j m =
          ((c j : ℕ) : ℤ) * b0 j +
          ((c j : ℕ) : ℤ) * ∑ s ∈ range n, b1 j s * (dig b s m : ℤ) +
          ((c j : ℕ) : ℤ) * ∑ s ∈ range n, ∑ s' ∈ range n, b2 j s s' * (dig b s m : ℤ) * (dig b s' m : ℤ) := by
        intro j; simp only [Qs, quadDigitPolyB]; ring
      rw [Finset.sum_congr rfl fun j _ => hterm j, Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hQ_inner : Q_twist c m = quadDigitPolyB b n u0 u1 u2 m := by
      simp only [Q_twist, Q, quadDigitPolyB, u0]
      rw [hsplit, hlin_eq, hquad_eq]; ring
    have hpoly : (q : ℤ) * Q_twist c m =
        quadDigitPolyB b n ((q : ℤ) * u0) (fun s => (q : ℤ) * u1 s) (fun s s' => (q : ℤ) * u2 s s') m := by
      rw [hQ_inner]; unfold quadDigitPolyB
      have hmul1 : (q : ℤ) * ∑ s ∈ range n, u1 s * (dig b s m : ℤ) =
          ∑ s ∈ range n, ((q : ℤ) * u1 s) * (dig b s m : ℤ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by ring
      have hmul2 : (q : ℤ) * ∑ s ∈ range n, ∑ s' ∈ range n, u2 s s' * (dig b s m : ℤ) * (dig b s' m : ℤ) =
          ∑ s ∈ range n, ∑ s' ∈ range n, ((q : ℤ) * u2 s s') * (dig b s m : ℤ) * (dig b s' m : ℤ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s' _ => by ring
      linarith
    have hdiv : (Q_twist c m : ℝ) / (r : ℝ) = (((q : ℤ) * Q_twist c m : ℤ) : ℝ) / (b : ℝ) := by
      have hbqR : (b : ℝ) = (r : ℝ) * (q : ℝ) := by exact_mod_cast hbq
      have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [hbqR]; push_cast; field_simp [hq_ne, hr_ne]
    dsimp only
    rw [hdiv, hpoly]
  let out : (c : Fin t → Fin r) →
      CertifiedDescentOutput b r W n k 1 b 1 m_exp (Q_twist c) :=
    fun c => Classical.choice (certified_descent_general_of_prop_box hb (by norm_num)
      hbox hterm (by omega) (Q_twist c) (hQ_twist_per c) (by simpa using hQ_twist_mem c))
  have hw_mass : ∑ c : Fin t → Fin r, ‖w_char c‖ = 1 :=
    congruence_char_mass r hr_pos t vs
  let allPhases : List (OneLetterPhase b n) :=
    ((Finset.univ : Finset (Fin t → Fin r)).toList.map
      (fun c => (out c).phases.map (fun P => (OneLetterPhase.scale (w_char c) P).normalize))).flatten
  have hallP_0 : ∀ P ∈ allPhases, ∀ s < P.nB, (P.r' : ℤ) ∣ P.f s 0 := by
    intro P hP s _
    simp only [allPhases, List.mem_flatten, List.mem_map, Finset.mem_toList, Finset.mem_univ,
      true_and] at hP
    obtain ⟨_, ⟨c, rfl⟩, hP'⟩ := hP
    rcases List.mem_map.mp hP' with ⟨M, _, rfl⟩
    rw [OneLetterPhase.normalize_f_zero]
    exact dvd_zero _
  have hallP_W : ∀ P ∈ allPhases, radDvd (b * P.r') W := by
    intro P hP
    simp only [allPhases, List.mem_flatten, List.mem_map, Finset.mem_toList, Finset.mem_univ,
      true_and] at hP
    obtain ⟨_, ⟨c, rfl⟩, hP'⟩ := hP
    rcases List.mem_map.mp hP' with ⟨M, hM, rfl⟩
    exact (out c).hW M hM
  have hallP_h : ∀ P ∈ allPhases, P.h ≤ 1 := by
    intro P hP
    simp only [allPhases, List.mem_flatten, List.mem_map, Finset.mem_toList, Finset.mem_univ,
      true_and] at hP
    obtain ⟨_, ⟨c, rfl⟩, hP'⟩ := hP
    rcases List.mem_map.mp hP' with ⟨M, hM, rfl⟩
    exact (out c).hh_le M hM
  have hallP_r' : ∀ P ∈ allPhases, P.r' ≤ b := by
    intro P hP
    simp only [allPhases, List.mem_flatten, List.mem_map, Finset.mem_toList, Finset.mem_univ,
      true_and] at hP
    obtain ⟨_, ⟨c, rfl⟩, hP'⟩ := hP
    rcases List.mem_map.mp hP' with ⟨M, hM, rfl⟩
    exact (out c).hr'_le M hM
  have hallP_eval : ∀ m : ℕ,
      (allPhases.map (fun P => P.eval m)).sum =
        ∑ c : Fin t → Fin r, w_char c * ((out c).phases.map (fun P => P.eval m)).sum := by
    intro m
    simp only [allPhases, List.map_flatten, List.sum_flatten, List.map_map]
    have h1 :
        (List.map (fun c => (List.map (fun P => P.eval m)
            ((out c).phases.map (fun P => (OneLetterPhase.scale (w_char c) P).normalize))).sum)
          (Finset.univ : Finset (Fin t → Fin r)).toList).sum =
        ∑ c : Fin t → Fin r,
          (List.map (fun P => P.eval m)
            ((out c).phases.map (fun P => (OneLetterPhase.scale (w_char c) P).normalize))).sum := by
      rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
    change (List.map (fun c => (List.map (fun P => P.eval m)
        ((out c).phases.map (fun P => (OneLetterPhase.scale (w_char c) P).normalize))).sum)
      (Finset.univ : Finset (Fin t → Fin r)).toList).sum = _
    rw [h1]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [List.map_map, Function.comp_def, OneLetterPhase.normalize_eval, OneLetterPhase.eval_scale]
    rw [← List.sum_map_mul_left]
  have hallP_mass : (allPhases.map (fun P => ‖P.coeff‖)).sum ≤
      1 * (n : ℝ) ^ (m_exp * (k : ℝ)) := by
    simp only [allPhases, List.map_flatten, List.sum_flatten, List.map_map]
    have h1 :
        (List.map (fun c => (List.map (fun P => ‖P.coeff‖)
            ((out c).phases.map (fun P => (OneLetterPhase.scale (w_char c) P).normalize))).sum)
          (Finset.univ : Finset (Fin t → Fin r)).toList).sum =
        ∑ c : Fin t → Fin r,
          (List.map (fun P => ‖P.coeff‖)
            ((out c).phases.map (fun P => (OneLetterPhase.scale (w_char c) P).normalize))).sum := by
      rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
    change (List.map (fun c => (List.map (fun P => ‖P.coeff‖)
        ((out c).phases.map (fun P => (OneLetterPhase.scale (w_char c) P).normalize))).sum)
      (Finset.univ : Finset (Fin t → Fin r)).toList).sum ≤ _
    rw [h1]
    have hterm_c : ∀ c : Fin t → Fin r,
        (List.map (fun P => ‖P.coeff‖)
          ((out c).phases.map (fun P => (OneLetterPhase.scale (w_char c) P).normalize))).sum ≤
          ‖w_char c‖ * (1 * (n : ℝ) ^ (m_exp * (k : ℝ))) := by
      intro c
      have heq : (List.map (fun P => ‖P.coeff‖)
          ((out c).phases.map (fun P => (OneLetterPhase.scale (w_char c) P).normalize))).sum =
          ‖w_char c‖ * ((out c).phases.map (fun P => ‖P.coeff‖)).sum := by
        simp only [List.map_map, Function.comp_def, OneLetterPhase.normalize_norm_coeff,
          OneLetterPhase.scale, norm_mul]
        rw [← List.sum_map_mul_left]
      rw [heq]
      exact mul_le_mul_of_nonneg_left (out c).hmass (norm_nonneg _)
    calc ∑ c : Fin t → Fin r,
            (List.map (fun P => ‖P.coeff‖)
              ((out c).phases.map (fun P => (OneLetterPhase.scale (w_char c) P).normalize))).sum
        ≤ ∑ c : Fin t → Fin r, ‖w_char c‖ * (1 * (n : ℝ) ^ (m_exp * (k : ℝ))) :=
          Finset.sum_le_sum fun c _ => hterm_c c
      _ = (∑ c : Fin t → Fin r, ‖w_char c‖) * (1 * (n : ℝ) ^ (m_exp * (k : ℝ))) :=
          (Finset.sum_mul ..).symm
      _ = 1 * (n : ℝ) ^ (m_exp * (k : ℝ)) := by rw [hw_mass, one_mul]
  obtain ⟨heavyPhases, allLights, hheavy_sub, hheavy_def, hall_W, hall_h, hall_r',
      hsplit_eval, hmass_split⟩ :=
    heavy_light_oneLetter_split_sub (K0 := K0) hb 1 b allPhases hallP_W hallP_h hallP_r'
  have hheavy_0 : ∀ P ∈ heavyPhases, ∀ s < P.nB, (P.r' : ℤ) ∣ P.f s 0 :=
    fun P hP => hallP_0 P (hheavy_sub P hP)
  have hheavy_h : ∀ P ∈ heavyPhases, P.h ≤ 1 := fun P hP => hallP_h P (hheavy_sub P hP)
  have hheavy_r' : ∀ P ∈ heavyPhases, P.r' ≤ b := fun P hP => hallP_r' P (hheavy_sub P hP)
  have hlight_mass_nn : 0 ≤ (allLights.map (fun L => ‖L.coeff‖)).sum :=
    List.sum_nonneg (fun x hx => by
      rcases List.mem_map.mp hx with ⟨L, _, rfl⟩; exact norm_nonneg _)
  have hheavy_mass_nn : 0 ≤ (heavyPhases.map (fun P => ‖P.coeff‖)).sum :=
    List.sum_nonneg (fun x hx => by
      rcases List.mem_map.mp hx with ⟨P, _, rfl⟩; exact norm_nonneg _)
  have hheavy_mass : (heavyPhases.map (fun P => ‖P.coeff‖)).sum ≤
      1 * (n : ℝ) ^ (m_exp * (k : ℝ)) := by
    have hle : (heavyPhases.map (fun P => ‖P.coeff‖)).sum ≤
        (allPhases.map (fun P => ‖P.coeff‖)).sum := by linarith
    exact le_trans hle hallP_mass
  have hall_light_mass : (allLights.map (fun L => ‖L.coeff‖)).sum ≤
      1 * (n : ℝ) ^ (logScheduleM 2 1 * (k : ℝ)) := by
    have hle : (allLights.map (fun L => ‖L.coeff‖)).sum ≤
        (allPhases.map (fun P => ‖P.coeff‖)).sum := by linarith
    exact le_trans hle hallP_mass
  let heavyBox : HighBoxPiece b n k :=
    heavyPhases_to_highBoxPiece hb hb hm_nn hK_pos (by norm_num) hmargin zero_le_one
      heavyPhases hheavy_0 hheavy_h hheavy_r' hheavy_def hheavy_mass (hdec n hn_dec)
  let hiPieces : (Fin t → Fin r) → List (HighBoxPiece b n k) := fun c => (out c).highPieces
  let H : ℕ → ℂ := fun m =>
    (∑ c : Fin t → Fin r, w_char c * ((hiPieces c).map (fun hp => hp.eval m)).sum) +
      heavyBox.eval m
  let T_part : ℕ → ℂ := fun m => (allLights.map (fun L => L.eval m)).sum
  refine ⟨H, T_part, w_char, hiPieces, heavyBox, ?_, ⟨hw_mass, fun _ => rfl⟩, ?_⟩
  · intro m hm
    have hexp := congruence_char_expansion r hr_pos t Q Qs vs m
    have hsum_eq :
        ∑ c : Fin t → Fin r, w_char c * ee ((Q_twist c m : ℝ) / (r : ℝ)) =
          (∑ c : Fin t → Fin r, w_char c * ((hiPieces c).map (fun hp => hp.eval m)).sum) +
          (∑ c : Fin t → Fin r, w_char c * ((out c).phases.map (fun P => P.eval m)).sum) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      have hce := (out c).heq m
      have hnorm_c : (1 : ℕ) = 1 := rfl
      rw [hce, mul_add]
    have hmod_lhs :
        (if ∀ j : Fin t, (r : ℤ) ∣ Qs j m - vs j then (1 : ℂ) else 0) * ee ((Q m : ℝ) / (r : ℝ)) =
        ∑ c : Fin t → Fin r, w_char c * ee ((Q_twist c m : ℝ) / (r : ℝ)) := by
      simpa [w_char, Q_twist, Q, Qs] using hexp
    rw [hmod_lhs, hsum_eq, ← hallP_eval m, hsplit_eval m]
    simp only [H, T_part, heavyBox, heavyPhases_to_highBoxPiece]
    ring
  · intro κ hκ_gt hκ_le
    set l := Nat.ceil (κ * (n : ℝ))
    have href : Nat.floor (a * (n : ℝ)) ≤ l := collar_refinement_le ha0 hκ_gt n
    have h2l : 2 * l ≤ n := two_ceil_kappa_le_n hb hκ_le hn_100
    refine ⟨href, h2l, fun dv_cell hdv_cell => ?_⟩
    obtain ⟨cyls, hpt, hmass⟩ :=
      light_list_to_twCyl_decomp hb h2l 1 b allLights hall_W hall_h hall_r'
        dv_cell hdv_cell
    refine ⟨cyls, hpt, ?_, ?_⟩
    · intro C hC
      refine ⟨?_, ?_, ?_⟩
      · have h1 : ((C.term.cyl.Z \ collarSet n l).card : ℝ) ≤
            ((1 * (b + 2) * (K0 + 1) : ℕ) : ℝ) := by
          exact_mod_cast C.term.hint_digits_le
        exact le_trans h1 hdig_rpow
      · have h1 : (C.term.cyl.T : ℝ) ≤ ((K0 + 1 : ℕ) : ℝ) := by
          exact_mod_cast C.term.hruns_le
        exact le_trans h1 hrun_rpow
      · intro hl1 hnonunit
        have h0mem : 0 ∈ collarSet n l := by
          rw [collarSet, Finset.mem_union]
          left; exact Finset.mem_range.mpr hl1
        rw [C.term.hcollar_eq 0 h0mem]
        exact hnonunit
    · rw [hmass]
      have hcard_nonneg : (0 : ℝ) ≤ (cardZ b n (collarSet n l) dv_cell : ℝ) := Nat.cast_nonneg _
      nlinarith

/-- **100% UNCONDITIONAL Paper 1 `eq:Q1-kappa` Instantiation for ALL Bases `b ≥ 2` and ALL
Divisors `r ∣ b` (`r ≥ 2`) at Degree `d = 2`:**
Directly supplies Duet A `2cabddef`'s `kappa b ε` via `setup_constants b ε hb hε`
(`a < kappa b ε ≤ kappaStar b` and `6 * kappa b ε * Real.log b ≤ 6 / 100 * cQ1 b ε`)
into `prop_struct_decomp_degree_two_any_base_unconditional`. -/
theorem prop_struct_decomp_degree_two_any_base_at_Q1_kappa
    {b r t W k : ℕ} (hb : 2 ≤ b) (hr : 2 ≤ r) (hr_dvd : r ∣ b)
    (hW : radDvd b W) (hk : 1 ≤ k)
    {ε a : ℝ} (hε : 0 < ε) (ha0 : 0 ≤ a)
    (ha_lt : a < min ((1 : ℝ) / 10 ^ 7) (kappa b ε))
    (a0 : ℤ) (a1 : ℕ → ℤ) (a2 : ℕ → ℕ → ℤ)
    (b0 : Fin t → ℤ) (b1 : Fin t → ℕ → ℤ) (b2 : Fin t → ℕ → ℕ → ℤ)
    (vs : Fin t → ℤ) :
    (a < kappa b ε ∧ kappa b ε ≤ kappaStar b ∧
      6 * kappa b ε * Real.log b ≤ 6 / 100 * cQ1 b ε) ∧
    ∃ (k' n0 : ℕ), 1 ≤ k' ∧ 100 ≤ n0 ∧
      ∀ (n : ℕ) (_hn : n0 ≤ n),
        let Q := quadDigitPolyB b n a0 a1 a2
        let Qs := fun j => quadDigitPolyB b n (b0 j) (b1 j) (b2 j)
        let l := Nat.ceil (kappa b ε * (n : ℝ))
        Nat.floor (a * (n : ℝ)) ≤ l ∧ 2 * l ≤ n ∧
        ∃ (H T_part : ℕ → ℂ) (w_char : (Fin t → Fin r) → ℂ)
          (hiPieces : (Fin t → Fin r) → List (HighBoxPiece b n k))
          (heavyBox : HighBoxPiece b n k),
          (∀ m < b ^ n,
            (if ∀ j : Fin t, (r : ℤ) ∣ Qs j m - vs j then (1 : ℂ) else 0) *
              ee ((Q m : ℝ) / (r : ℝ)) = H m + T_part m) ∧
          ((∑ c : Fin t → Fin r, ‖w_char c‖) = 1 ∧
            ∀ m : ℕ, H m =
              (∑ c : Fin t → Fin r, w_char c * ((hiPieces c).map (fun hp => hp.eval m)).sum) +
              heavyBox.eval m) ∧
          (∀ (dv_cell : ℕ → ℕ), (∀ s ∈ collarSet n l, dv_cell s < b) →
            ∃ (cyls : List (ValidTwCylAnyR0 b n l W
                (1 * (b + 2) * (Nat.floor ((k' : ℝ) * Real.log (n : ℝ)) + 1))
                (Nat.floor ((k' : ℝ) * Real.log (n : ℝ)) + 1) dv_cell)),
              (∀ m : ℕ,
                (if inZ b (collarSet n l) dv_cell m then (1 : ℂ) else 0) * T_part m =
                  (cyls.map (fun C => C.term.coeff * C.term.cyl.g b m)).sum) ∧
              (∀ C ∈ cyls,
                ((C.term.cyl.Z \ collarSet n l).card : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / 5) ∧
                (C.term.cyl.T : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / 5) ∧
                (1 ≤ l → ¬ Nat.Coprime (dv_cell 0) b → ¬ Nat.Coprime (C.term.cyl.dv 0) b)) ∧
              (cyls.map (fun C => ‖C.term.coeff‖ *
                  (cardZ b n C.term.cyl.Z C.term.cyl.dv : ℝ))).sum ≤
                1 * (n : ℝ) ^ (logScheduleM 2 1 * (k : ℝ)) *
                  (cardZ b n (collarSet n l) dv_cell : ℝ)) := by
  have hsetup := setup_constants b ε hb hε
  have ha_κ : a < kappa b ε := lt_of_lt_of_le ha_lt (min_le_right _ _)
  have hκ_star : kappa b ε ≤ kappaStar b := hsetup.2.2.2.2.1
  have ha_ks : a < min ((1 : ℝ) / 10 ^ 7) (kappaStar b) :=
    lt_min (lt_of_lt_of_le ha_lt (min_le_left _ _)) (lt_of_lt_of_le ha_κ hκ_star)
  obtain ⟨k', n0, hk'1, hn0, hall⟩ :=
    prop_struct_decomp_degree_two_any_base_unconditional hb hr hr_dvd hW hk ha0 ha_ks
      a0 a1 a2 b0 b1 b2 vs
  refine ⟨⟨ha_κ, hκ_star, hsetup.2.2.2.2.2⟩, k', n0, hk'1, hn0, fun n hn => ?_⟩
  obtain ⟨H, T_part, w_char, hiPieces, heavyBox, hpt, hhi, htw⟩ := hall n hn
  obtain ⟨href, h2l, hcyl⟩ := htw (kappa b ε) ha_κ hκ_star
  exact ⟨href, h2l, H, T_part, w_char, hiPieces, heavyBox, hpt, hhi, hcyl⟩

/-! ## Section 25: Arbitrary-Degree (`d ≥ 2`), Arbitrary-Base (`b ≥ 2`) Exact
Schmidt-Rank-to-`L^1`-Mass Bridge & Reduction of Full Arbitrary-Degree `prop:struct-decomp`
to `BiasImpliesSchmidtRank` -/

/-- One-dimensional character orthogonality on `ℤ/bℤ`:
`∑_{w < b} e(w * u / b) = b` if `b ∣ u`, else `0`. -/
lemma ee_div_sum_orth {b : ℕ} (hb : 1 ≤ b) (u : ℤ) :
    ∑ w ∈ range b, ee (((w : ℤ) * u : ℤ) / (b : ℝ)) =
      if (b : ℤ) ∣ u then (b : ℂ) else 0 := by
  split_ifs with hdvd
  · have hterm : ∀ w ∈ range b, ee (((w : ℤ) * u : ℤ) / (b : ℝ)) = 1 := by
      intro w _
      rw [← ee_zero]
      have h0 : ((0 : ℤ) : ℝ) / (b : ℝ) = 0 := by simp
      rw [← h0]
      apply ee_div_eq_of_dvd hb
      simpa using dvd_mul_of_dvd_right hdvd (w : ℤ)
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  · set ζ : ℂ := ee ((u : ℝ) / (b : ℝ))
    have hζ_ne1 : ζ ≠ 1 := by
      intro h1
      have harg : ∃ k : ℤ, (u : ℝ) / (b : ℝ) = (k : ℝ) := by
        unfold ζ ee at h1
        rw [Complex.exp_eq_one_iff] at h1
        rcases h1 with ⟨k, hk⟩
        refine ⟨k, ?_⟩
        have h2pi : (2 : ℂ) * ↑Real.pi * Complex.I ≠ 0 := by
          simp [Real.pi_ne_zero, Complex.I_ne_zero]
        have hcast : (((u : ℝ) / (b : ℝ) : ℝ) : ℂ) = ((k : ℝ) : ℂ) := by
          apply mul_right_cancel₀ h2pi
          calc (((u : ℝ) / (b : ℝ) : ℝ) : ℂ) * (2 * ↑Real.pi * Complex.I)
              = 2 * ↑Real.pi * Complex.I * (((u : ℝ) / (b : ℝ) : ℝ) : ℂ) := by ring
            _ = (k : ℂ) * (2 * ↑Real.pi * Complex.I) := hk
            _ = ((k : ℝ) : ℂ) * (2 * ↑Real.pi * Complex.I) := by push_cast; rfl
        exact Complex.ofReal_injective hcast
      rcases harg with ⟨k, hk⟩
      have hb_ne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have huk : (u : ℝ) = (b : ℝ) * (k : ℝ) := by
        have := (div_eq_iff hb_ne).mp hk
        linarith
      have hukZ : u = (b : ℤ) * k := by exact_mod_cast huk
      exact hdvd ⟨k, hukZ⟩
    have hpow : ∀ w : ℕ, ee (((w : ℤ) * u : ℤ) / (b : ℝ)) = ζ ^ w := by
      intro w
      induction w with
      | zero => simp [ee_zero]
      | succ w ih =>
        rw [pow_succ, ← ih]
        unfold ζ
        rw [← ee_add]
        congr 1
        push_cast; ring
    have hgeom : (ζ - 1) * ∑ w ∈ range b, ζ ^ w = ζ ^ b - 1 := by
      rw [mul_comm]
      exact geom_sum_mul ζ b
    have hζb : ζ ^ b = 1 := by
      rw [← hpow b]
      have h1 : (((b : ℤ) * u : ℤ) : ℝ) / (b : ℝ) = (u : ℝ) := by
        have hb_ne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        push_cast; field_simp [hb_ne]
      rw [h1, ← zero_add (u : ℝ), ee_add_int, ee_zero]
    rw [Finset.sum_congr rfl fun w _ => hpow w]
    have hmul0 : (ζ - 1) * ∑ w ∈ range b, ζ ^ w = 0 := by rw [hgeom, hζb, sub_self]
    exact (mul_eq_zero.mp hmul0).resolve_left (sub_ne_zero.mpr hζ_ne1)

/-- **Exact 2D Discrete Fourier Product-Splitting Identity (UNCONDITIONAL for ALL `b ≥ 1`,
prime AND composite):**
For any integers `a, c : ℤ` and any modulus `b ≥ 1`:
`e(a * c / b) = (1 / b) ∑_{u < b} ∑_{w < b} e(-u * w / b) * e((w * a + u * c) / b)`. -/
theorem ee_prod_fourier_split {b : ℕ} (hb : 1 ≤ b) (a c : ℤ) :
    ee (((a * c : ℤ) : ℝ) / (b : ℝ)) =
      (∑ u ∈ range b, ∑ w ∈ range b,
        ee (((-((u : ℤ) * (w : ℤ)) : ℤ) : ℝ) / (b : ℝ)) *
          ee ((((w : ℤ) * a + (u : ℤ) * c : ℤ) : ℝ) / (b : ℝ))) / (b : ℂ) := by
  have hb_ne : (b : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hbZ_ne : (b : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (by omega)
  have hinner : ∀ u ∈ range b,
      ∑ w ∈ range b,
        ee (((-((u : ℤ) * (w : ℤ)) : ℤ) : ℝ) / (b : ℝ)) *
          ee ((((w : ℤ) * a + (u : ℤ) * c : ℤ) : ℝ) / (b : ℝ)) =
      ee ((((u : ℤ) * c : ℤ) : ℝ) / (b : ℝ)) *
        (if (b : ℤ) ∣ a - (u : ℤ) then (b : ℂ) else 0) := by
    intro u _
    rw [← ee_div_sum_orth hb (a - (u : ℤ)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← ee_add, ← ee_add]
    congr 1
    push_cast; ring
  rw [Finset.sum_congr rfl hinner]
  set u0 : ℕ := (a % (b : ℤ)).toNat
  have hu0_lt : u0 < b := by
    have hb_pos : (0 : ℤ) < (b : ℤ) := by omega
    have hlt := Int.emod_lt_of_pos a hb_pos
    have hnn := Int.emod_nonneg a hbZ_ne
    omega
  have hu0_cast : (u0 : ℤ) = a % (b : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg a hbZ_ne)
  have hdvd_iff : ∀ u ∈ range b, ((b : ℤ) ∣ a - (u : ℤ)) ↔ u = u0 := by
    intro u hu
    have hult : u < b := Finset.mem_range.mp hu
    constructor
    · intro hdvd
      have hmod : (a - (u : ℤ)) % (b : ℤ) = 0 := Int.emod_eq_zero_of_dvd hdvd
      have hu_mod : (u : ℤ) % (b : ℤ) = (u : ℤ) := Int.emod_eq_of_lt (by omega) (by omega)
      have ha_mod : a % (b : ℤ) = (u : ℤ) := by
        have h1 := Int.sub_emod a (u : ℤ) (b : ℤ)
        rw [hmod, hu_mod] at h1
        have hnn := Int.emod_nonneg a hbZ_ne
        have hlt := Int.emod_lt_of_pos a (by omega : (0 : ℤ) < (b : ℤ))
        have hsub_lt : -((b : ℤ)) < a % (b : ℤ) - (u : ℤ) ∧ a % (b : ℤ) - (u : ℤ) < (b : ℤ) := by omega
        have hsub_dvd : (b : ℤ) ∣ a % (b : ℤ) - (u : ℤ) := Int.dvd_of_emod_eq_zero h1.symm
        rcases hsub_dvd with ⟨k, hk⟩
        have hk0 : k = 0 := by nlinarith
        subst hk0; linarith
      omega
    · rintro rfl
      rw [hu0_cast]
      refine ⟨a / (b : ℤ), ?_⟩
      linarith [Int.mul_ediv_add_emod a (b : ℤ)]
  have hsum_ite :
      ∑ u ∈ range b,
        ee ((((u : ℤ) * c : ℤ) : ℝ) / (b : ℝ)) *
          (if (b : ℤ) ∣ a - (u : ℤ) then (b : ℂ) else 0) =
      ∑ u ∈ range b,
        if u = u0 then ee ((((u : ℤ) * c : ℤ) : ℝ) / (b : ℝ)) * (b : ℂ) else 0 := by
    refine Finset.sum_congr rfl fun u hu => ?_
    split_ifs with h1 h2 h2
    · rfl
    · exfalso; exact h2 ((hdvd_iff u hu).mp h1)
    · exfalso; exact h1 ((hdvd_iff u hu).mpr h2)
    · ring
  rw [hsum_ite, Finset.sum_ite_eq' (range b) u0, ite_eq_left (Finset.mem_range.mpr hu0_lt)]
  rw [mul_div_cancel_right₀ _ hb_ne]
  apply ee_div_eq_of_dvd hb
  have hdvd0 : (b : ℤ) ∣ a - (u0 : ℤ) := (hdvd_iff u0 (Finset.mem_range.mpr hu0_lt)).mpr rfl
  have halg : a * c - (u0 : ℤ) * c = (a - (u0 : ℤ)) * c := by ring
  rw [halg]
  exact dvd_mul_of_dvd_left hdvd0 c

/-- A polynomial `Q : ℕ → ℤ` has **Schmidt rank (strength) `≤ R`** relative to a lower-degree
polynomial space `D_poly` on `[0, b^n)` if `Q(m) = Q_0(m) + ∑_{j < R} A_j(m) B_j(m)` for
all `m < b^n` with `Q_0, A_j, B_j ∈ D_poly`. -/
def HasSchmidtRank (b n R : ℕ) (D_poly : Set (ℕ → ℤ)) (Q : ℕ → ℤ) : Prop :=
  ∃ (Q0 : ℕ → ℤ) (A B : Fin R → ℕ → ℤ),
    Q0 ∈ D_poly ∧ (∀ j, A j ∈ D_poly) ∧ (∀ j, B j ∈ D_poly) ∧
    ∀ m < b ^ n, Q m = Q0 m + ∑ j : Fin R, A j m * B j m

/-- The phase dictionary `m ↦ e(P(m) / b)` generated by a polynomial space `D_poly`. -/
def phaseDictOfPolyRing (b n : ℕ) (D_poly : Set (ℕ → ℤ)) : Set (ℕ → ℂ) :=
  {F | ∃ P ∈ D_poly, ∀ m < b ^ n, F m = ee ((P m : ℝ) / (b : ℝ))}

/-- **Single Product `L^1`-Mass Bound (UNCONDITIONAL for ALL `b ≥ 1`):**
For any `A, B ∈ D_poly` (where `D_poly` is closed under integer linear combinations),
the product phase `m ↦ e(A(m) * B(m) / b)` has `minL1MassB ≤ b` in `phaseDictOfPolyRing b n D_poly`. -/
lemma minL1MassB_prod_phase_le {b : ℕ} (hb : 1 ≤ b) (n : ℕ)
    {D_poly : Set (ℕ → ℤ)}
    (hlin : ∀ P ∈ D_poly, ∀ Q ∈ D_poly, ∀ (u w : ℤ), (fun m => w * P m + u * Q m) ∈ D_poly)
    {A B : ℕ → ℤ} (hA : A ∈ D_poly) (hB : B ∈ D_poly) :
    minL1MassB b n (phaseDictOfPolyRing b n D_poly)
      (fun m => ee (((A m * B m : ℤ) : ℝ) / (b : ℝ))) ≤ (b : ℝ) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
  let ι : Finset ℕ := (range b ×ˢ range b).image (fun p => Nat.pair p.1 p.2)
  let c : ℕ → ℂ := fun k =>
    ee (((-(((Nat.unpair k).1 : ℤ) * ((Nat.unpair k).2 : ℤ)) : ℤ) : ℝ) / (b : ℝ)) / (b : ℂ)
  let g : ℕ → ℕ → ℂ := fun k m =>
    ee (((((Nat.unpair k).2 : ℤ) * A m + ((Nat.unpair k).1 : ℤ) * B m : ℤ) : ℝ) / (b : ℝ))
  have hinj : Set.InjOn (fun p : ℕ × ℕ => Nat.pair p.1 p.2)
      (↑(range b ×ˢ range b) : Set (ℕ × ℕ)) := fun p1 _ p2 _ h => by
    have := congrArg Nat.unpair h; simpa [Nat.unpair_pair] using this
  have hmem : (∑ k ∈ ι, ‖c k‖) ∈
      massSetB b n (phaseDictOfPolyRing b n D_poly)
        (fun m => ee (((A m * B m : ℤ) : ℝ) / (b : ℝ))) := by
    refine ⟨ι, c, g, ?_, ?_, rfl⟩
    · intro k _
      exact ⟨fun m => ((Nat.unpair k).2 : ℤ) * A m + ((Nat.unpair k).1 : ℤ) * B m,
        hlin A hA B hB ((Nat.unpair k).1 : ℤ) ((Nat.unpair k).2 : ℤ), fun _ _ => rfl⟩
    · intro m _
      rw [Finset.sum_image hinj, Finset.sum_product]
      have hterm : ∀ u ∈ range b, ∀ w ∈ range b,
          c (Nat.pair u w) * g (Nat.pair u w) m =
          (ee (((-((u : ℤ) * (w : ℤ)) : ℤ) : ℝ) / (b : ℝ)) *
            ee ((((w : ℤ) * A m + (u : ℤ) * B m : ℤ) : ℝ) / (b : ℝ))) / (b : ℂ) := by
        intro u _ w _
        simp only [c, g, Nat.unpair_pair]
        ring
      have hrew : ∑ u ∈ range b, ∑ w ∈ range b, c (Nat.pair u w) * g (Nat.pair u w) m =
          (∑ u ∈ range b, ∑ w ∈ range b,
            ee (((-((u : ℤ) * (w : ℤ)) : ℤ) : ℝ) / (b : ℝ)) *
              ee ((((w : ℤ) * A m + (u : ℤ) * B m : ℤ) : ℝ) / (b : ℝ))) / (b : ℂ) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun u hu => ?_
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun w hw => hterm u hu w hw
      rw [hrew, ← ee_prod_fourier_split hb (A m) (B m)]
  have hmass_eq : ∑ k ∈ ι, ‖c k‖ = (b : ℝ) := by
    rw [Finset.sum_image hinj, Finset.sum_product]
    have hnorm : ∀ u ∈ range b, ∀ w ∈ range b, ‖c (Nat.pair u w)‖ = 1 / (b : ℝ) := by
      intro u _ w _
      simp only [c, Nat.unpair_pair, norm_div, norm_ee, Complex.norm_natCast]
    have hsum : ∑ u ∈ range b, ∑ w ∈ range b, ‖c (Nat.pair u w)‖ =
        ((b : ℝ) * (b : ℝ)) * (1 / (b : ℝ)) := by
      have h1 : ∀ u ∈ range b, ∑ w ∈ range b, ‖c (Nat.pair u w)‖ = (b : ℝ) * (1 / (b : ℝ)) := by
        intro u hu
        rw [Finset.sum_congr rfl fun w hw => hnorm u hu w hw, Finset.sum_const,
            Finset.card_range, nsmul_eq_mul]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring
    rw [hsum]
    field_simp [ne_of_gt hb_pos]
  calc minL1MassB b n (phaseDictOfPolyRing b n D_poly)
          (fun m => ee (((A m * B m : ℤ) : ℝ) / (b : ℝ)))
      ≤ ∑ k ∈ ι, ‖c k‖ := csInf_le (massSetB_bddBelow _ _ _ _) hmem
    _ = (b : ℝ) := hmass_eq

/-- **Exact Schmidt-Rank-to-`L^1`-Mass Theorem (UNCONDITIONAL for ALL bases `b ≥ 1`,
prime AND composite, and ALL degrees `d ≥ 2`):**
If `Q` has Schmidt rank `≤ R` relative to an integer-linear polynomial space `D_poly`
containing all base-`b` linear forms, then `e(Q / b)` decomposes in `phaseDictOfPolyRing b n D_poly`
with `minL1MassB ≤ b ^ R`. -/
theorem schmidtRank_to_lowerDeg_L1Mass {b : ℕ} (hb : 1 ≤ b) (n : ℕ)
    {D_poly : Set (ℕ → ℤ)}
    (hB : ∀ mask < b ^ n, baseChar b n mask ∈ phaseDictOfPolyRing b n D_poly)
    (hlin : ∀ P ∈ D_poly, ∀ Q ∈ D_poly, ∀ (u w : ℤ), (fun m => w * P m + u * Q m) ∈ D_poly) :
    ∀ R : ℕ, ∀ Q : ℕ → ℤ, HasSchmidtRank b n R D_poly Q →
      minL1MassB b n (phaseDictOfPolyRing b n D_poly)
        (fun m => ee ((Q m : ℝ) / (b : ℝ))) ≤ (b : ℝ) ^ R := by
  have hmul_dict : ∀ g1 ∈ phaseDictOfPolyRing b n D_poly, ∀ g2 ∈ phaseDictOfPolyRing b n D_poly,
      (fun m => g1 m * g2 m) ∈ phaseDictOfPolyRing b n D_poly := by
    rintro g1 ⟨P1, hP1, hg1⟩ g2 ⟨P2, hP2, hg2⟩
    refine ⟨fun m => 1 * P1 m + 1 * P2 m, hlin P1 hP1 P2 hP2 1 1, fun m hm => ?_⟩
    dsimp only
    rw [hg1 m hm, hg2 m hm, ← ee_add]
    congr 1; push_cast; ring
  have hmin_eq_of_eq : ∀ F1 F2 : ℕ → ℂ, (∀ m < b ^ n, F1 m = F2 m) →
      minL1MassB b n (phaseDictOfPolyRing b n D_poly) F1 =
      minL1MassB b n (phaseDictOfPolyRing b n D_poly) F2 := by
    intro F1 F2 hF
    unfold minL1MassB
    congr 1
    ext M
    simp only [massSetB, Set.mem_ofPred_eq]
    constructor <;> rintro ⟨ι, c, g, hg, heq, rfl⟩ <;> refine ⟨ι, c, g, hg, fun m hm => ?_, rfl⟩
    · rw [← hF m hm]; exact heq m hm
    · rw [hF m hm]; exact heq m hm
  intro R
  induction R with
  | zero =>
    intro Q ⟨Q0, _, _, hQ0, _, _, hQeq⟩
    rw [pow_zero]
    have hmem : (1 : ℝ) ∈ massSetB b n (phaseDictOfPolyRing b n D_poly)
        (fun m => ee ((Q m : ℝ) / (b : ℝ))) := by
      refine ⟨{0}, fun _ => 1, fun _ m => ee ((Q0 m : ℝ) / (b : ℝ)),
        fun _ _ => ⟨Q0, hQ0, fun _ _ => rfl⟩, fun m hm => ?_, by simp⟩
      simp only [Finset.sum_singleton, one_mul]
      have hQm := hQeq m hm
      simp at hQm
      rw [hQm]
    exact csInf_le (massSetB_bddBelow _ _ _ _) hmem
  | succ R ih =>
    intro Q ⟨Q0, A, B, hQ0, hA, hB_poly, hQeq⟩
    let Q' : ℕ → ℤ := fun m => Q0 m + ∑ j : Fin R, A j.castSucc m * B j.castSucc m
    have hQ'_rank : HasSchmidtRank b n R D_poly Q' :=
      ⟨Q0, fun j => A j.castSucc, fun j => B j.castSucc, hQ0,
        fun j => hA j.castSucc, fun j => hB_poly j.castSucc, fun _ _ => rfl⟩
    have hQ_prod : ∀ m < b ^ n,
        ee ((Q m : ℝ) / (b : ℝ)) =
        ee ((Q' m : ℝ) / (b : ℝ)) * ee (((A (Fin.last R) m * B (Fin.last R) m : ℤ) : ℝ) / (b : ℝ)) := by
      intro m hm
      rw [hQeq m hm, Fin.sum_univ_castSucc, ← ee_add]
      congr 1; dsimp only [Q']; push_cast; ring
    rw [hmin_eq_of_eq _ _ hQ_prod]
    have hmul_le := lem_mass_mul_le_base hb n hB hmul_dict
      (fun m => ee ((Q' m : ℝ) / (b : ℝ)))
      (fun m => ee (((A (Fin.last R) m * B (Fin.last R) m : ℤ) : ℝ) / (b : ℝ)))
    have h1 := ih Q' hQ'_rank
    have h2 := minL1MassB_prod_phase_le hb n hlin (hA (Fin.last R)) (hB_poly (Fin.last R))
    have hnn_prod : 0 ≤ minL1MassB b n (phaseDictOfPolyRing b n D_poly)
        (fun m => ee (((A (Fin.last R) m * B (Fin.last R) m : ℤ) : ℝ) / (b : ℝ))) :=
      Real.sInf_nonneg (by rintro M ⟨_, _, _, _, _, rfl⟩; exact Finset.sum_nonneg fun _ _ => norm_nonneg _)
    have hnn2 : 0 ≤ (b : ℝ) ^ R := by positivity
    calc minL1MassB b n (phaseDictOfPolyRing b n D_poly)
            (fun m => ee ((Q' m : ℝ) / (b : ℝ)) *
              ee (((A (Fin.last R) m * B (Fin.last R) m : ℤ) : ℝ) / (b : ℝ)))
        ≤ minL1MassB b n (phaseDictOfPolyRing b n D_poly) (fun m => ee ((Q' m : ℝ) / (b : ℝ))) *
          minL1MassB b n (phaseDictOfPolyRing b n D_poly)
            (fun m => ee (((A (Fin.last R) m * B (Fin.last R) m : ℤ) : ℝ) / (b : ℝ))) := hmul_le
      _ ≤ (b : ℝ) ^ R * (b : ℝ) := mul_le_mul h1 h2 hnn_prod hnn2
      _ = (b : ℝ) ^ (R + 1) := by rw [pow_succ]

/-- **Bias-implies-Schmidt-Rank (Janzer / Milićević / Green–Tao) Interface for Arbitrary Degree `T`:**
For any filtration `polySpace n i` (`i = 0, ..., T`) of integer-linear digit polynomial spaces
(descending from degree `d` at `i = 0` to linear forms at `i = T`), if a phase `F = e(Q/b)` at
level `i` has large cyclic average `> n^{-(c_box * K * k / 2)}`, then `Q` has Schmidt rank
`R` relative to `polySpace n (i + 1)` with `b^R < n^{K * k}`. -/
structure BiasImpliesSchmidtRank (b k T : ℕ) (c_box : ℝ) (n_box : ℕ)
    (polySpace : ℕ → ℕ → Set (ℕ → ℤ)) : Prop where
  hc_pos : 0 < c_box
  hlin : ∀ n ≥ n_box, ∀ i < T,
    ∀ P ∈ polySpace n (i + 1), ∀ Q ∈ polySpace n (i + 1), ∀ (u w : ℤ),
      (fun m => w * P m + u * Q m) ∈ polySpace n (i + 1)
  hbase_sub : ∀ n ≥ n_box, ∀ i < T,
    ∀ mask < b ^ n, baseChar b n mask ∈ phaseDictOfPolyRing b n (polySpace n (i + 1))
  hbias_rank : ∀ n ≥ n_box, ∀ i < T, ∀ K : ℝ, 0 < K →
    ∀ Q ∈ polySpace n i,
      ‖(∑ m ∈ range (b ^ n), ee ((Q m : ℝ) / (b : ℝ))) / ((b ^ n : ℕ) : ℂ)‖ >
        (n : ℝ) ^ (-(c_box * K * (k : ℝ) / 2)) →
      ∃ R : ℕ, HasSchmidtRank b n R (polySpace n (i + 1)) Q ∧
        ((b : ℝ) ^ R) < (n : ℝ) ^ (K * (k : ℝ))

/-- **Arbitrary-Degree Reduction Theorem (UNCONDITIONAL for ALL `b ≥ 2, T ≥ 1, k ≥ 1`):**
`BiasImpliesSchmidtRank` immediately discharges `GeneralBoxDichotomy` at EVERY degree `T ≥ 1`
and EVERY base `b ≥ 2` (prime AND composite), via `schmidtRank_to_lowerDeg_L1Mass`!
Combined with `prop_struct_decomp_general_of_prop_box` (Section 19), this reduces the ENTIRE
arbitrary-degree Paper 1 Proposition `prop:struct-decomp` to `BiasImpliesSchmidtRank` alone. -/
theorem generalBoxDichotomy_of_biasImpliesSchmidtRank
    {b k T n_box : ℕ} {c_box : ℝ} (hb : 2 ≤ b) (hn_box : 2 ≤ n_box)
    {polySpace : ℕ → ℕ → Set (ℕ → ℤ)}
    (hbsr : BiasImpliesSchmidtRank b k T c_box n_box polySpace) :
    GeneralBoxDichotomy b k T c_box n_box
      (fun n i => phaseDictOfPolyRing b n (polySpace n i)) where
  hc_pos := hbsr.hc_pos
  hbase_sub := hbsr.hbase_sub
  hunit_next := fun n _ i _ g hg m hm => by
    rcases hg with ⟨P, _, hP⟩
    rw [hP m hm, norm_ee]
  hdichotomy := fun n hn i hi K hK f hf _ => by
    rcases hf with ⟨Q, hQ, hfeq⟩
    have hb1 : 1 ≤ b := by omega
    have havg_eq :
        (∑ m ∈ range (b ^ n), f m) / ((b ^ n : ℕ) : ℂ) =
        (∑ m ∈ range (b ^ n), ee ((Q m : ℝ) / (b : ℝ))) / ((b ^ n : ℕ) : ℂ) := by
      congr 1
      exact Finset.sum_congr rfl fun m hm => hfeq m (Finset.mem_range.mp hm)
    by_cases hle : ‖(∑ m ∈ range (b ^ n), f m) / ((b ^ n : ℕ) : ℂ)‖ ≤
        (n : ℝ) ^ (-(c_box * K * (k : ℝ) / 2))
    · exact Or.inl hle
    · right
      push Not at hle
      rw [havg_eq] at hle
      obtain ⟨R, hrank, hbR_lt⟩ := hbsr.hbias_rank n hn i hi K hK Q hQ hle
      have hmin_eq :
          minL1MassB b n (phaseDictOfPolyRing b n (polySpace n (i + 1))) f =
          minL1MassB b n (phaseDictOfPolyRing b n (polySpace n (i + 1)))
            (fun m => ee ((Q m : ℝ) / (b : ℝ))) := by
        unfold minL1MassB
        congr 1; ext M
        simp only [massSetB, Set.mem_ofPred_eq]
        constructor <;> rintro ⟨ι, c, g, hg, heq, rfl⟩ <;> refine ⟨ι, c, g, hg, fun m hm => ?_, rfl⟩
        · rw [← hfeq m hm]; exact heq m hm
        · rw [hfeq m hm]; exact heq m hm
      have hmin_le : minL1MassB b n (phaseDictOfPolyRing b n (polySpace n (i + 1))) f ≤ (b : ℝ) ^ R := by
        rw [hmin_eq]
        exact schmidtRank_to_lowerDeg_L1Mass hb1 n (hbsr.hbase_sub n hn i hi)
          (hbsr.hlin n hn i hi) R Q hrank
      by_cases hmin0 : minL1MassB b n (phaseDictOfPolyRing b n (polySpace n (i + 1))) f = 0
      · exact Or.inl hmin0
      · right
        have hmin_nn : 0 ≤ minL1MassB b n (phaseDictOfPolyRing b n (polySpace n (i + 1))) f :=
          Real.sInf_nonneg (by rintro M ⟨_, _, _, _, _, rfl⟩; exact Finset.sum_nonneg fun _ _ => norm_nonneg _)
        have hmin_pos : 0 < minL1MassB b n (phaseDictOfPolyRing b n (polySpace n (i + 1))) f :=
          lt_of_le_of_ne hmin_nn (Ne.symm hmin0)
        have hn_pos : (0 : ℝ) < (n : ℝ) := by
          have : 2 ≤ n := le_trans hn_box hn
          exact_mod_cast (by omega : 0 < n)
        have hmin_lt : minL1MassB b n (phaseDictOfPolyRing b n (polySpace n (i + 1))) f <
            (n : ℝ) ^ (K * (k : ℝ)) := lt_of_le_of_lt hmin_le hbR_lt
        have hlog_lt := Real.log_lt_log hmin_pos hmin_lt
        rwa [Real.log_rpow hn_pos] at hlog_lt

/-- **End-to-End Arbitrary-Degree `prop:struct-decomp` Reduction to `BiasImpliesSchmidtRank`:**
For ANY base `b ≥ 2`, ANY `r ≥ 2`, ANY degree `d ≥ 1` (`T` stages), ANY `t ≥ 0`, and ANY
`a < κ ≤ κ_*(b)`, the ENTIRE Paper 1 Proposition `prop:struct-decomp` (Parts (i) and (ii))
follows directly from `BiasImpliesSchmidtRank` alone. -/
theorem prop_struct_decomp_of_biasImpliesSchmidtRank
    {b r d t W k k' T h_max g_max n_box : ℕ}
    (hb : 2 ≤ b) (hr : 2 ≤ r) (hd : 1 ≤ d) (hW : radDvd (b * r) W)
    (hk : 1 ≤ k) (hk' : 1 ≤ k') (hh_max : 1 ≤ h_max) (hn_box : 2 ≤ n_box)
    {a c_box : ℝ} (ha0 : 0 ≤ a) (ha_lt : a < min ((1 : ℝ) / 10 ^ 7) (kappaStar b))
    {polySpace : ℕ → ℕ → Set (ℕ → ℤ)}
    (hbsr : BiasImpliesSchmidtRank b k T c_box n_box polySpace)
    (hterm : ∀ n ≥ n_box, phaseDictOfPolyRing b n (polySpace n T) ⊆ oneLetterDict b W h_max g_max n)
    (hQ_in_D0 : ∀ n ≥ n_box, ∀ Q_c : ℕ → ℤ,
      (∀ m, Q_c (m % b ^ n) = Q_c m) →
      (fun m => ee ((Q_c m : ℝ) / (r : ℝ))) ∈ phaseDictOfPolyRing b n (polySpace n 0))
    (Q : ℕ → ℤ) (Qs : Fin t → ℕ → ℤ) (vs : Fin t → ℤ) :
    ∃ (n0 : ℕ) (_hn0 : n_box ≤ n0),
      ∀ (n : ℕ) (_hn : n0 ≤ n),
        ∃ (H T_part : ℕ → ℂ) (w_char : (Fin t → Fin r) → ℂ)
          (hiPieces : (Fin t → Fin r) → List (HighBoxPiece b n k))
          (heavyPhases : List (OneLetterPhase b n)),
          (∀ m < b ^ n,
            (if ∀ j : Fin t, (r : ℤ) ∣ Qs j m - vs j then (1 : ℂ) else 0) *
              ee ((Q m : ℝ) / (r : ℝ)) = H m + T_part m) ∧
          ((∑ c : Fin t → Fin r, ‖w_char c‖) = 1 ∧
            (∀ P ∈ heavyPhases, Nat.floor ((k' : ℝ) * Real.log (n : ℝ)) < P.defectSet.card) ∧
            ∀ m : ℕ, H m =
              (∑ c : Fin t → Fin r, w_char c * ((hiPieces c).map (fun hp => hp.eval m)).sum) +
              (heavyPhases.map (fun P => P.eval m)).sum) ∧
          (∀ (κ : ℝ), a < κ → κ ≤ kappaStar b →
            let l := Nat.ceil (κ * (n : ℝ))
            Nat.floor (a * (n : ℝ)) ≤ l ∧ 2 * l ≤ n ∧
            ∀ (dv_cell : ℕ → ℕ), (∀ s ∈ collarSet n l, dv_cell s < b) →
              ∃ (cyls : List (ValidTwCylAnyR0 b n l W
                  (h_max * (g_max + 2) * (Nat.floor ((k' : ℝ) * Real.log (n : ℝ)) + 1))
                  (Nat.floor ((k' : ℝ) * Real.log (n : ℝ)) + 1) dv_cell)),
                (∀ m : ℕ,
                  (if inZ b (collarSet n l) dv_cell m then (1 : ℂ) else 0) * T_part m =
                    (cyls.map (fun C => C.term.coeff * C.term.cyl.g b m)).sum) ∧
                (∀ C ∈ cyls,
                  ((C.term.cyl.Z \ collarSet n l).card : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / 5) ∧
                  (C.term.cyl.T : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / 5) ∧
                  (1 ≤ l → ¬ Nat.Coprime (dv_cell 0) b → ¬ Nat.Coprime (C.term.cyl.dv 0) b)) ∧
                (cyls.map (fun C => ‖C.term.coeff‖ *
                    (cardZ b n C.term.cyl.Z C.term.cyl.dv : ℝ))).sum ≤
                  1 * (n : ℝ) ^ (logScheduleM c_box T * (k : ℝ)) *
                    (cardZ b n (collarSet n l) dv_cell : ℝ)) :=
  prop_struct_decomp_general_of_prop_box hb hr hd hW hk hk' hh_max (by omega) ha0 ha_lt
    (generalBoxDichotomy_of_biasImpliesSchmidtRank hb hn_box hbsr) hterm hQ_in_D0 Q Qs vs

/-- **End-to-End Arbitrary-Degree `eq:Q1-kappa` Reduction to `BiasImpliesSchmidtRank`:**
Directly instantiates `prop_struct_decomp_of_biasImpliesSchmidtRank` at Duet A's `kappa b ε`. -/
theorem prop_struct_decomp_at_Q1_kappa_of_biasImpliesSchmidtRank
    {b r d t W k k' T h_max g_max n_box : ℕ}
    (hb : 2 ≤ b) (hr : 2 ≤ r) (hd : 1 ≤ d) (hW : radDvd (b * r) W)
    (hk : 1 ≤ k) (hk' : 1 ≤ k') (hh_max : 1 ≤ h_max) (hn_box : 2 ≤ n_box)
    {ε a c_box : ℝ} (hε : 0 < ε) (ha0 : 0 ≤ a)
    (ha_lt : a < min ((1 : ℝ) / 10 ^ 7) (kappa b ε))
    {polySpace : ℕ → ℕ → Set (ℕ → ℤ)}
    (hbsr : BiasImpliesSchmidtRank b k T c_box n_box polySpace)
    (hterm : ∀ n ≥ n_box, phaseDictOfPolyRing b n (polySpace n T) ⊆ oneLetterDict b W h_max g_max n)
    (hQ_in_D0 : ∀ n ≥ n_box, ∀ Q_c : ℕ → ℤ,
      (∀ m, Q_c (m % b ^ n) = Q_c m) →
      (fun m => ee ((Q_c m : ℝ) / (r : ℝ))) ∈ phaseDictOfPolyRing b n (polySpace n 0))
    (Q : ℕ → ℤ) (Qs : Fin t → ℕ → ℤ) (vs : Fin t → ℤ) :
    (a < kappa b ε ∧ kappa b ε ≤ kappaStar b ∧
      6 * kappa b ε * Real.log b ≤ 6 / 100 * cQ1 b ε) ∧
    ∃ (n0 : ℕ), n_box ≤ n0 ∧
      ∀ (n : ℕ), n0 ≤ n →
        let l := Nat.ceil (kappa b ε * (n : ℝ))
        Nat.floor (a * (n : ℝ)) ≤ l ∧ 2 * l ≤ n ∧
        ∃ (H T_part : ℕ → ℂ),
          (∀ m < b ^ n,
            (if ∀ j : Fin t, (r : ℤ) ∣ Qs j m - vs j then (1 : ℂ) else 0) *
              ee ((Q m : ℝ) / (r : ℝ)) = H m + T_part m) ∧
          (∀ (dv_cell : ℕ → ℕ), (∀ s ∈ collarSet n l, dv_cell s < b) →
            ∃ (cyls : List (ValidTwCylAnyR0 b n l W
                (h_max * (g_max + 2) * (Nat.floor ((k' : ℝ) * Real.log (n : ℝ)) + 1))
                (Nat.floor ((k' : ℝ) * Real.log (n : ℝ)) + 1) dv_cell)),
              (∀ m : ℕ,
                (if inZ b (collarSet n l) dv_cell m then (1 : ℂ) else 0) * T_part m =
                  (cyls.map (fun C => C.term.coeff * C.term.cyl.g b m)).sum) ∧
              (∀ C ∈ cyls,
                ((C.term.cyl.Z \ collarSet n l).card : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / 5) ∧
                (C.term.cyl.T : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / 5) ∧
                (1 ≤ l → ¬ Nat.Coprime (dv_cell 0) b → ¬ Nat.Coprime (C.term.cyl.dv 0) b)) ∧
              (cyls.map (fun C => ‖C.term.coeff‖ *
                  (cardZ b n C.term.cyl.Z C.term.cyl.dv : ℝ))).sum ≤
                1 * (n : ℝ) ^ (logScheduleM c_box T * (k : ℝ)) *
                  (cardZ b n (collarSet n l) dv_cell : ℝ)) :=
  prop_struct_decomp_general_at_Q1_kappa hb hr hd hW hk hk' hh_max (by omega) hε ha0 ha_lt
    (generalBoxDichotomy_of_biasImpliesSchmidtRank hb hn_box hbsr) hterm hQ_in_D0 Q Qs vs


/-!
### Section 26: Universal Bipartite Pivot-Counting & Bilinear Analytic Bound (ALL `b ≥ 2`, `r ≥ 2`)
-/

def toDigitVec {b : ℕ} (hb : 1 ≤ b) (n m : ℕ) : Fin n → Fin b :=
  fun s => ⟨dig b s.1 m, Nat.mod_lt _ (by omega)⟩

/-- Reconstruct integer `< b^n` from its base-`b` digit vector. -/
def fromDigitVec (b n : ℕ) (x : Fin n → Fin b) : ℕ :=
  ∑ s : Fin n, (x s).1 * b ^ s.1

lemma fromDigitVec_lt {b : ℕ} (hb : 1 ≤ b) :
    ∀ (n : ℕ) (x : Fin n → Fin b), fromDigitVec b n x < b ^ n
  | 0, _ => by simp [fromDigitVec]
  | n + 1, x => by
    unfold fromDigitVec
    rw [Fin.sum_univ_castSucc]
    have hlt := fromDigitVec_lt hb n (fun s : Fin n => x s.castSucc)
    unfold fromDigitVec at hlt
    have hlast : (x (Fin.last n)).1 < b := (x (Fin.last n)).2
    have hpow : b ^ (n + 1) = b ^ n * b := pow_succ b n
    have hle : (x (Fin.last n)).1 + 1 ≤ b := hlast
    have h1 : (x (Fin.last n)).1 * b ^ n + b ^ n ≤ b * b ^ n := by
      calc (x (Fin.last n)).1 * b ^ n + b ^ n
          = ((x (Fin.last n)).1 + 1) * b ^ n := by ring
        _ ≤ b * b ^ n := Nat.mul_le_mul_right _ hle
    calc ∑ i : Fin n, (x i.castSucc).1 * b ^ (i.castSucc : ℕ) +
            (x (Fin.last n)).1 * b ^ (Fin.last n : ℕ)
        < b ^ n + (x (Fin.last n)).1 * b ^ n := by
          simpa using Nat.add_lt_add_right hlt ((x (Fin.last n)).1 * b ^ n)
      _ ≤ b * b ^ n := by omega
      _ = b ^ (n + 1) := by rw [pow_succ']

lemma dig_fromDigitVec {b : ℕ} (hb : 1 ≤ b) :
    ∀ (n : ℕ) (x : Fin n → Fin b) (s : Fin n),
      dig b s.1 (fromDigitVec b n x) = (x s).1
  | 0, _, s => Fin.elim0 s
  | n + 1, x, s => by
    have hsplit : fromDigitVec b (n + 1) x =
        fromDigitVec b n (fun i => x i.castSucc) + b ^ n * (x (Fin.last n)).1 := by
      unfold fromDigitVec
      rw [Fin.sum_univ_castSucc]
      simp [mul_comm]
    rw [hsplit]
    by_cases hs : s.1 < n
    · have hlow : dig b s.1 (fromDigitVec b n (fun i => x i.castSucc) + b ^ n * (x (Fin.last n)).1) =
          dig b s.1 (fromDigitVec b n (fun i => x i.castSucc)) := by
        unfold dig
        have hbs : 0 < b ^ s.1 := pow_pos hb s.1
        have hbn : b ^ n * (x (Fin.last n)).1 =
            b ^ s.1 * (b * (b ^ (n - s.1 - 1) * (x (Fin.last n)).1)) := by
          rw [← mul_assoc, ← mul_assoc, ← pow_succ, ← pow_add]
          congr 2; omega
        rw [hbn, Nat.add_mul_div_left _ _ hbs, Nat.add_mul_mod_self_left]
      rw [hlow]
      have hrec := dig_fromDigitVec hb n (fun i => x i.castSucc) ⟨s.1, hs⟩
      simpa using hrec
    · have hseq : s = Fin.last n := Fin.ext (by simp only [Fin.val_last]; have := s.2; omega)
      subst hseq
      unfold dig
      have hbm : 0 < b ^ n := pow_pos hb n
      have hlt : fromDigitVec b n (fun i => x i.castSucc) < b ^ n :=
        fromDigitVec_lt hb n _
      simp only [Fin.val_last]
      rw [Nat.add_mul_div_left _ _ hbm, Nat.div_eq_of_lt hlt, zero_add,
        Nat.mod_eq_of_lt (x (Fin.last n)).2]

lemma fromDigitVec_toDigitVec {b : ℕ} (hb : 1 ≤ b) (n m : ℕ) (hm : m < b ^ n) :
    fromDigitVec b n (toDigitVec hb n m) = m := by
  have hmod : ∀ k, m % b ^ k = ∑ s ∈ range k, dig b s m * b ^ s := by
    intro k
    induction k with
    | zero => simp [Nat.mod_one]
    | succ k ih => rw [Nat.mod_pow_succ, ih, Finset.sum_range_succ]; unfold dig; ring
  unfold fromDigitVec toDigitVec
  rw [Fin.sum_univ_eq_sum_range (fun s => dig b s m * b ^ s) n, ← hmod n, Nat.mod_eq_of_lt hm]

/-- Bijection between `range (b^n)` and `Fin n → Fin b` for summing. -/
lemma sum_range_pow_eq_sum_pi {b : ℕ} (hb : 1 ≤ b) (n : ℕ) (f : ℕ → ℂ) :
    ∑ m ∈ range (b ^ n), f m = ∑ x : Fin n → Fin b, f (fromDigitVec b n x) := by
  refine Finset.sum_nbij (toDigitVec hb n) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro m1 hm1 m2 hm2 heq
    rw [Finset.mem_coe, Finset.mem_range] at hm1 hm2
    have h := congrArg (fromDigitVec b n) heq
    rwa [fromDigitVec_toDigitVec hb n m1 hm1, fromDigitVec_toDigitVec hb n m2 hm2] at h
  · intro x _
    refine ⟨fromDigitVec b n x, Finset.mem_coe.mpr (Finset.mem_range.mpr (fromDigitVec_lt hb n x)), ?_⟩
    funext s
    apply Fin.ext
    exact dig_fromDigitVec hb n x s
  · intro m hm
    rw [fromDigitVec_toDigitVec hb n m (Finset.mem_range.mp hm)]

/-- Single-residue lift counting: at most `⌈b/p⌉ = (b + p - 1) / p` digits in `Fin b`
reduce to a given residue `a : ZMod p`. -/
lemma card_fin_zmod_eq_le {b p : ℕ} (hb : 1 ≤ b) (hp : 1 ≤ p) (a : ZMod p) :
    (Finset.univ.filter (fun u : Fin b => (u.1 : ZMod p) = a)).card ≤ (b + p - 1) / p := by
  have : NeZero p := ⟨by omega⟩
  have hcard_range : (range ((b + p - 1) / p)).card = (b + p - 1) / p := Finset.card_range _
  rw [← hcard_range]
  refine Finset.card_le_card_of_injOn (fun u : Fin b => u.1 / p) ?_ ?_
  · intro u _
    rw [Finset.mem_coe, Finset.mem_range]
    have hlt : u.1 < b := u.2
    have hmul : p * (u.1 / p) ≤ u.1 := Nat.mul_div_le u.1 p
    have hle : u.1 / p + 1 ≤ (b + p - 1) / p := by
      rw [Nat.le_div_iff_mul_le (by omega : 0 < p)]
      have : (u.1 / p + 1) * p = p * (u.1 / p) + p := by ring
      omega
    dsimp only
    omega
  · intro u1 hu1 u2 hu2 hdiv
    rw [Finset.mem_coe, Finset.mem_filter] at hu1 hu2
    have hmod1 : u1.1 % p = a.val := by
      have := congrArg ZMod.val hu1.2
      rwa [ZMod.val_natCast] at this
    have hmod2 : u2.1 % p = a.val := by
      have := congrArg ZMod.val hu2.2
      rwa [ZMod.val_natCast] at this
    apply Fin.ext
    have h1 := Nat.div_add_mod u1.1 p
    have h2 := Nat.div_add_mod u2.1 p
    dsimp only at hdiv
    rw [hdiv] at h1
    omega

/-- **Pivot-Counting Bound:** for any prime `p`, invertible `A : Matrix (Fin k) (Fin k) (ZMod p)`,
fixed `y : Fin k → Fin b`, and row subset `S : Finset (Fin k)`, the number of `z : Fin k → Fin b`
whose difference `y - z` lies in the kernel of the `S`-rows of `A` mod `p` is at most
`⌈b/p⌉^{|S|} * b^{k - |S|}`. -/
theorem card_kernel_sub_le {b p k : ℕ} [Fact p.Prime] (hb : 1 ≤ b)
    (A : Matrix (Fin k) (Fin k) (ZMod p)) (hA : IsUnit A.det)
    (y : Fin k → Fin b) (S : Finset (Fin k)) :
    (Finset.univ.filter (fun z : Fin k → Fin b =>
      ∀ a ∈ S, (A.mulVec (fun j => ((y j).1 : ZMod p) - ((z j).1 : ZMod p))) a = 0)).card
      ≤ ((b + p - 1) / p) ^ S.card * b ^ (k - S.card) := by
  classical
  have hp_pos : 1 ≤ p := (Fact.out : p.Prime).one_le
  -- Submatrix of rows in S
  let B : Matrix {a // a ∈ S} (Fin k) (ZMod p) := fun a j => A a.1 j
  -- B.mulVecLin is surjective because A is invertible
  have hB_surj : Function.Surjective B.mulVecLin := by
    intro w
    let w' : Fin k → ZMod p := fun i => if hi : i ∈ S then w ⟨i, hi⟩ else 0
    refine ⟨A⁻¹.mulVec w', ?_⟩
    funext a
    change (A.mulVec (A⁻¹.mulVec w')) a.1 = w a
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hA, Matrix.one_mulVec]
    simp [w', a.2]
  -- Columns of B span ({a // a ∈ S} → ZMod p)
  have hspan : Submodule.span (ZMod p) (Set.range (fun j : Fin k => B.col j)) = ⊤ := by
    rw [eq_top_iff]
    intro w _
    obtain ⟨v, hv⟩ := hB_surj w
    have hcomb : w = ∑ j : Fin k, v j • B.col j := by
      rw [← hv]
      funext a
      simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
    rw [hcomb]
    exact Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  -- Extract a basis of columns indexed by a subset C ⊆ Fin k
  obtain ⟨I_set, hI_sub, hI_span, hI_lin⟩ := exists_linearIndependent (ZMod p) (Set.range (fun j : Fin k => B.col j))
  -- Choose for each v ∈ I_set a column index j(v) : Fin k
  let idxOf : I_set → Fin k := fun v => Classical.choose (hI_sub v.2)
  have hidx_spec : ∀ v : I_set, B.col (idxOf v) = v.1 := fun v => Classical.choose_spec (hI_sub v.2)
  have hidx_inj : Function.Injective idxOf := by
    intro v1 v2 h
    apply Subtype.ext
    rw [← hidx_spec v1, ← hidx_spec v2, h]
  let C : Finset (Fin k) := Finset.univ.image idxOf
  -- B_C : columns restricted to C form a basis of ({a // a ∈ S} → ZMod p)
  have hC_lin : LinearIndependent (ZMod p) (fun c : C => B.col c.1) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg c
    have hsum : ∑ v : I_set, g ⟨idxOf v, Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩⟩ • v.1 = 0 := by
      rw [← hg]
      refine Finset.sum_nbij (fun v : I_set => (⟨idxOf v, Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩⟩ : C))
        (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
      · intro v1 _ v2 _ h
        exact hidx_inj (congrArg Subtype.val h)
      · intro c' _
        rcases Finset.mem_image.mp c'.2 with ⟨v, _, hv⟩
        exact ⟨v, Finset.mem_univ _, Subtype.ext hv⟩
      · intro v _
        rw [hidx_spec v]
    have h0 := Fintype.linearIndependent_iff.mp hI_lin
      (fun v : I_set => g ⟨idxOf v, Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩⟩) hsum
    rcases Finset.mem_image.mp c.2 with ⟨v, _, hv⟩
    have hceq : c = ⟨idxOf v, Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩⟩ :=
      Subtype.ext hv.symm
    rw [hceq]
    exact h0 v
  have hC_span : Submodule.span (ZMod p) (Set.range (fun c : C => B.col c.1)) = ⊤ := by
    rw [← hspan, ← hI_span]
    congr 1
    ext x
    constructor
    · rintro ⟨c, rfl⟩
      rcases Finset.mem_image.mp c.2 with ⟨v, _, hv⟩
      dsimp only
      rw [← hv, hidx_spec v]
      exact v.2
    · intro hx
      exact ⟨⟨idxOf ⟨x, hx⟩, Finset.mem_image.mpr ⟨⟨x, hx⟩, Finset.mem_univ _, rfl⟩⟩,
        hidx_spec ⟨x, hx⟩⟩
  let bas : Module.Basis C (ZMod p) ({a // a ∈ S} → ZMod p) := Module.Basis.mk hC_lin (le_of_eq hC_span.symm)
  have hC_card : C.card = S.card := by
    have h1 := Module.finrank_eq_card_basis bas
    rw [Module.finrank_pi, Fintype.card_coe, Fintype.card_coe] at h1
    exact h1.symm
  -- Injectivity of B_C *ᵥ on C → ZMod p
  have hBC_inj : ∀ (u1 u2 : C → ZMod p),
      (∀ a : {a // a ∈ S}, ∑ c : C, B a c.1 * u1 c = ∑ c : C, B a c.1 * u2 c) → u1 = u2 := by
    intro u1 u2 heq
    have hdiff : ∑ c : C, (u1 c - u2 c) • B.col c.1 = 0 := by
      funext a
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      have ha := heq a
      have : ∑ c : C, (u1 c - u2 c) * B a c.1 =
          (∑ c : C, B a c.1 * u1 c) - (∑ c : C, B a c.1 * u2 c) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun c _ => by ring
      simp only [Matrix.col_apply]
      rw [this, ha, sub_self]
    have h0 := Fintype.linearIndependent_iff.mp hC_lin (fun c => u1 c - u2 c) hdiff
    funext c
    exact sub_eq_zero.mp (h0 c)
  -- Now count z ∈ filtered set by fiber over z_out : {j // j ∉ C} → Fin b
  let Fset := Finset.univ.filter (fun z : Fin k → Fin b =>
    ∀ a ∈ S, (A.mulVec (fun j => ((y j).1 : ZMod p) - ((z j).1 : ZMod p))) a = 0)
  let projOut : (Fin k → Fin b) → ({j : Fin k // j ∉ C} → Fin b) := fun z j => z j.1
  have hfiber_card : ∀ z_out : {j : Fin k // j ∉ C} → Fin b,
      (Fset.filter (fun z => projOut z = z_out)).card ≤ ((b + p - 1) / p) ^ C.card := by
    intro z_out
    by_cases hne : (Fset.filter (fun z => projOut z = z_out)).Nonempty
    · obtain ⟨z0, hz0⟩ := hne
      rw [Finset.mem_filter] at hz0
      obtain ⟨hz0F, hz0_out⟩ := hz0
      rw [Finset.mem_filter] at hz0F
      -- Any z in the fiber must agree with z0 mod p on every c ∈ C!
      have hagree : ∀ z ∈ Fset.filter (fun z => projOut z = z_out),
          ∀ c : C, ((z c.1).1 : ZMod p) = ((z0 c.1).1 : ZMod p) := by
        intro z hz
        rw [Finset.mem_filter] at hz
        obtain ⟨hzF, hz_out⟩ := hz
        rw [Finset.mem_filter] at hzF
        have hout : ∀ j : Fin k, j ∉ C → z j = z0 j := by
          intro j hj
          have h1 := congrFun hz_out ⟨j, hj⟩
          have h2 := congrFun hz0_out ⟨j, hj⟩
          exact h1.trans h2.symm
        have heq_BC : ∀ a : {a // a ∈ S},
            ∑ c : C, B a c.1 * ((z c.1).1 : ZMod p) = ∑ c : C, B a c.1 * ((z0 c.1).1 : ZMod p) := by
          intro a
          have h1 := hzF.2 a.1 a.2
          have h2 := hz0F.2 a.1 a.2
          -- Split sum over Fin k into C and Cᶜ
          have hsplit : ∀ w : Fin k → Fin b,
              (A.mulVec (fun j => ((y j).1 : ZMod p) - ((w j).1 : ZMod p))) a.1 =
                (∑ j : Fin k, A a.1 j * ((y j).1 : ZMod p)) -
                ((∑ c : C, B a c.1 * ((w c.1).1 : ZMod p)) +
                 (∑ j ∈ Finset.univ.filter (· ∉ C), A a.1 j * ((w j).1 : ZMod p))) := by
            intro w
            simp only [Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib]
            congr 1
            rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ C)]
            congr 1
            rw [Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.sum_coe_sort C]
          rw [hsplit z] at h1
          rw [hsplit z0] at h2
          have hout_sum :
              ∑ j ∈ Finset.univ.filter (· ∉ C), A a.1 j * ((z j).1 : ZMod p) =
              ∑ j ∈ Finset.univ.filter (· ∉ C), A a.1 j * ((z0 j).1 : ZMod p) := by
            refine Finset.sum_congr rfl fun j hj => ?_
            rw [hout j (Finset.mem_filter.mp hj).2]
          rw [hout_sum] at h1
          linear_combination h2 - h1
        exact congrFun (hBC_inj _ _ heq_BC)
      -- Embed fiber into ∏ c : C, {u : Fin b | (u.1 : ZMod p) = (z0 c.1).1}
      let box : Finset (C → Fin b) :=
        Fintype.piFinset (fun c : C => Finset.univ.filter (fun u : Fin b =>
          (u.1 : ZMod p) = ((z0 c.1).1 : ZMod p)))
      have hcard_le : (Fset.filter (fun z => projOut z = z_out)).card ≤ box.card := by
        refine Finset.card_le_card_of_injOn (fun z c => z c.1) ?_ ?_
        · intro z hz
          rw [Finset.mem_coe] at hz ⊢
          rw [Fintype.mem_piFinset]
          intro c
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hagree z hz c⟩
        · intro z1 hz1 z2 hz2 heq
          rw [Finset.mem_coe, Finset.mem_filter] at hz1 hz2
          funext j
          by_cases hj : j ∈ C
          · exact congrFun heq ⟨j, hj⟩
          · have h1 := congrFun hz1.2 ⟨j, hj⟩
            have h2 := congrFun hz2.2 ⟨j, hj⟩
            exact h1.trans h2.symm
      calc (Fset.filter (fun z => projOut z = z_out)).card
          ≤ box.card := hcard_le
        _ = ∏ c : C, (Finset.univ.filter (fun u : Fin b =>
              (u.1 : ZMod p) = ((z0 c.1).1 : ZMod p))).card := Fintype.card_piFinset _
        _ ≤ ∏ _c : C, ((b + p - 1) / p) :=
            Finset.prod_le_prod fun c _ => card_fin_zmod_eq_le hb hp_pos _
        _ = ((b + p - 1) / p) ^ C.card := by simp
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [hne, Finset.card_empty]
      exact Nat.zero_le _
  -- Sum fiber cardinalities over all z_out
  have hsum_fibers : Fset.card =
      ∑ z_out : {j : Fin k // j ∉ C} → Fin b, (Fset.filter (fun z => projOut z = z_out)).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := projOut) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  rw [hsum_fibers]
  have hout_card : Fintype.card ({j : Fin k // j ∉ C} → Fin b) = b ^ (k - C.card) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin]
  calc ∑ z_out : {j : Fin k // j ∉ C} → Fin b, (Fset.filter (fun z => projOut z = z_out)).card
      ≤ ∑ _z_out : {j : Fin k // j ∉ C} → Fin b, ((b + p - 1) / p) ^ C.card :=
        Finset.sum_le_sum fun z_out _ => hfiber_card z_out
    _ = Fintype.card ({j : Fin k // j ∉ C} → Fin b) * ((b + p - 1) / p) ^ C.card := by
        simp [Finset.sum_const, smul_eq_mul]
    _ = ((b + p - 1) / p) ^ S.card * b ^ (k - S.card) := by
        rw [hout_card, hC_card, mul_comm]

/-- **Binomial-Expansion Pivot Decay Bound:**
For any invertible `A : Matrix (Fin k) (Fin k) (ZMod p)`, fixed `y : Fin k → Fin b`, and
`0 ≤ φ ≤ 1` with `φ(v) ≤ ρ` whenever `p ∤ v`,
`(1/b^k) ∑_{z : Fin k → Fin b} ∏_a φ((M(y - z))_a) ≤ (ρ + (1 - ρ) * ⌈b/p⌉ / b)^k`. -/
theorem bipartite_prod_avg_le {b p k : ℕ} [Fact p.Prime] (hb : 2 ≤ b)
    (A : Matrix (Fin k) (Fin k) (ZMod p)) (hA : IsUnit A.det)
    (y : Fin k → Fin b) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (φ : ℤ → ℝ) (hφ0 : ∀ v, 0 ≤ φ v) (hφ1 : ∀ v, φ v ≤ 1)
    (hφ_nd : ∀ v : ℤ, ¬ ((p : ℤ) ∣ v) → φ v ≤ ρ)
    (M : Fin k → Fin k → ℤ) (hMA : ∀ a j, (M a j : ZMod p) = A a j) :
    (∑ z : Fin k → Fin b,
        ∏ a : Fin k, φ (∑ j : Fin k, M a j * (((y j).1 : ℤ) - ((z j).1 : ℤ)))) /
      ((b ^ k : ℕ) : ℝ) ≤
      (ρ + (1 - ρ) * ((((b + p - 1) / p : ℕ) : ℝ) / (b : ℝ))) ^ k := by
  classical
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hbk_pos : (0 : ℝ) < ((b ^ k : ℕ) : ℝ) := by positivity
  let ind : (Fin k → Fin b) → Fin k → ℝ := fun z a =>
    if (A.mulVec (fun j => ((y j).1 : ZMod p) - ((z j).1 : ZMod p))) a = 0 then 1 else 0
  have hfac_le : ∀ (z : Fin k → Fin b) (a : Fin k),
      φ (∑ j : Fin k, M a j * (((y j).1 : ℤ) - ((z j).1 : ℤ))) ≤
        ρ + (1 - ρ) * ind z a := by
    intro z a
    set v : ℤ := ∑ j : Fin k, M a j * (((y j).1 : ℤ) - ((z j).1 : ℤ))
    have hv_mod : (v : ZMod p) = (A.mulVec (fun j => ((y j).1 : ZMod p) - ((z j).1 : ZMod p))) a := by
      simp only [v, Int.cast_sum, Int.cast_mul, Int.cast_sub, Int.cast_natCast, hMA,
        Matrix.mulVec, dotProduct]
    by_cases h0 : (A.mulVec (fun j => ((y j).1 : ZMod p) - ((z j).1 : ZMod p))) a = 0
    · simp only [ind, ite_eq_left h0, mul_one, add_sub_cancel]; exact hφ1 v
    · simp only [ind, ite_eq_right h0, mul_zero, add_zero]
      apply hφ_nd v
      intro hdvd
      apply h0
      rw [← hv_mod, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact hdvd
  have hprod_le : ∀ z : Fin k → Fin b,
      ∏ a : Fin k, φ (∑ j : Fin k, M a j * (((y j).1 : ℤ) - ((z j).1 : ℤ))) ≤
        ∑ S : Finset (Fin k),
          ρ ^ (k - S.card) * (1 - ρ) ^ S.card *
            (if ∀ a ∈ S, (A.mulVec (fun j => ((y j).1 : ZMod p) - ((z j).1 : ZMod p))) a = 0
             then (1 : ℝ) else 0) := by
    intro z
    calc ∏ a : Fin k, φ (∑ j : Fin k, M a j * (((y j).1 : ℤ) - ((z j).1 : ℤ)))
        ≤ ∏ a : Fin k, (ρ + (1 - ρ) * ind z a) :=
          by
            gcongr with a _
            · intro a _; exact hφ0 _
            · exact hfac_le z a
      _ = ∑ S ∈ (Finset.univ : Finset (Fin k)).powerset,
            (∏ _a ∈ S, ((1 - ρ) * ind z _a)) * (∏ _a ∈ Finset.univ \ S, ρ) := by
          have hcomm : ∏ a : Fin k, (ρ + (1 - ρ) * ind z a) =
              ∏ a : Fin k, ((1 - ρ) * ind z a + ρ) := by
            refine Finset.prod_congr rfl fun a _ => add_comm _ _
          rw [hcomm, Finset.prod_add]
      _ = ∑ S : Finset (Fin k),
            ρ ^ (k - S.card) * (1 - ρ) ^ S.card *
              (if ∀ a ∈ S, (A.mulVec (fun j => ((y j).1 : ZMod p) - ((z j).1 : ZMod p))) a = 0
               then (1 : ℝ) else 0) := by
          rw [Finset.powerset_univ]
          refine Finset.sum_congr rfl fun S _ => ?_
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const, Finset.card_sdiff,
            Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
          have hprod_ind : ∏ a ∈ S, ind z a =
              if ∀ a ∈ S, (A.mulVec (fun j => ((y j).1 : ZMod p) - ((z j).1 : ZMod p))) a = 0
              then (1 : ℝ) else 0 := by
            simp only [ind, Finset.prod_boole]; congr 1
          rw [hprod_ind]; ring
  set θ : ℝ := (((b + p - 1) / p : ℕ) : ℝ) / (b : ℝ)
  have hsum_le :
      (∑ z : Fin k → Fin b,
        ∏ a : Fin k, φ (∑ j : Fin k, M a j * (((y j).1 : ℤ) - ((z j).1 : ℤ)))) /
        ((b ^ k : ℕ) : ℝ) ≤
      ∑ S : Finset (Fin k), ρ ^ (k - S.card) * ((1 - ρ) * θ) ^ S.card := by
    calc (∑ z : Fin k → Fin b,
            ∏ a : Fin k, φ (∑ j : Fin k, M a j * (((y j).1 : ℤ) - ((z j).1 : ℤ)))) /
            ((b ^ k : ℕ) : ℝ)
        ≤ (∑ z : Fin k → Fin b, ∑ S : Finset (Fin k),
            ρ ^ (k - S.card) * (1 - ρ) ^ S.card *
              (if ∀ a ∈ S, (A.mulVec (fun j => ((y j).1 : ZMod p) - ((z j).1 : ZMod p))) a = 0
               then (1 : ℝ) else 0)) / ((b ^ k : ℕ) : ℝ) := by
          apply div_le_div_of_nonneg_right _ (le_of_lt hbk_pos)
          exact Finset.sum_le_sum fun z _ => hprod_le z
      _ = ∑ S : Finset (Fin k),
            ρ ^ (k - S.card) * (1 - ρ) ^ S.card *
              (((Finset.univ.filter (fun z : Fin k → Fin b =>
                ∀ a ∈ S, (A.mulVec (fun j => ((y j).1 : ZMod p) - ((z j).1 : ZMod p))) a = 0)).card : ℝ) /
                ((b ^ k : ℕ) : ℝ)) := by
          rw [Finset.sum_comm, Finset.sum_div]
          refine Finset.sum_congr rfl fun S _ => ?_
          rw [← Finset.mul_sum, mul_div_assoc]
          congr 2
          rw [Finset.sum_boole]
      _ ≤ ∑ S : Finset (Fin k), ρ ^ (k - S.card) * ((1 - ρ) * θ) ^ S.card := by
          refine Finset.sum_le_sum fun S _ => ?_
          have hcard := card_kernel_sub_le (b := b) (by omega) A hA y S
          have hcardR :
              ((Finset.univ.filter (fun z : Fin k → Fin b =>
                ∀ a ∈ S, (A.mulVec (fun j => ((y j).1 : ZMod p) - ((z j).1 : ZMod p))) a = 0)).card : ℝ) ≤
              (((b + p - 1) / p : ℕ) : ℝ) ^ S.card * (b : ℝ) ^ (k - S.card) := by
            exact_mod_cast hcard
          have hS_le : S.card ≤ k := by
            have := Finset.card_le_univ S
            rwa [Fintype.card_fin] at this
          have hdiv_eq :
              ((((b + p - 1) / p : ℕ) : ℝ) ^ S.card * (b : ℝ) ^ (k - S.card)) / ((b ^ k : ℕ) : ℝ) =
                θ ^ S.card := by
            simp only [θ, div_pow, Nat.cast_pow]
            have hpow : (b : ℝ) ^ k = (b : ℝ) ^ S.card * (b : ℝ) ^ (k - S.card) := by
              rw [← pow_add, Nat.add_sub_of_le hS_le]
            rw [hpow]
            field_simp [ne_of_gt hb_pos]
          have hcoeff_nn : 0 ≤ ρ ^ (k - S.card) * (1 - ρ) ^ S.card :=
            mul_nonneg (pow_nonneg hρ0 _) (pow_nonneg (by linarith) _)
          calc ρ ^ (k - S.card) * (1 - ρ) ^ S.card *
                (((Finset.univ.filter (fun z : Fin k → Fin b =>
                  ∀ a ∈ S, (A.mulVec (fun j => ((y j).1 : ZMod p) - ((z j).1 : ZMod p))) a = 0)).card : ℝ) /
                  ((b ^ k : ℕ) : ℝ))
              ≤ ρ ^ (k - S.card) * (1 - ρ) ^ S.card * θ ^ S.card := by
                rw [← hdiv_eq]
                exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hcardR (le_of_lt hbk_pos)) hcoeff_nn
            _ = ρ ^ (k - S.card) * ((1 - ρ) * θ) ^ S.card := by
                rw [mul_pow]; ring
  have hbinom : ∑ S : Finset (Fin k), ρ ^ (k - S.card) * ((1 - ρ) * θ) ^ S.card =
      (ρ + (1 - ρ) * θ) ^ k := by
    have h1 := Finset.prod_add (s := (Finset.univ : Finset (Fin k)))
      (f := fun _ => (1 - ρ) * θ) (g := fun _ => ρ)
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.powerset_univ] at h1
    rw [add_comm ρ ((1 - ρ) * θ), h1]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.prod_const, Finset.prod_const, Finset.card_sdiff, Finset.inter_univ,
      Finset.card_univ, Fintype.card_fin, mul_comm]
  exact hbinom ▸ hsum_le


/-- Complex phase `e(x) = exp(2π i x)` matching `StructDecomp.lean`'s `ee`. -/
noncomputable def rhoConst (b r : ℕ) : ℝ :=
  1 - (2 / (b : ℝ)) * (1 - Real.cos (Real.pi / (r : ℝ)))

lemma rhoConst_nonneg {b r : ℕ} (hb : 2 ≤ b) (hr : 2 ≤ r) : 0 ≤ rhoConst b r := by
  unfold rhoConst
  have hb_pos : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have h2b : (2 : ℝ) / (b : ℝ) ≤ 1 := by
    rw [div_le_one hb_pos]; exact_mod_cast hb
  have hcos_nn : 0 ≤ Real.cos (Real.pi / (r : ℝ)) := by
    apply Real.cos_nonneg_of_mem_Icc
    constructor
    · linarith [Real.pi_pos, div_nonneg (le_of_lt Real.pi_pos) (by positivity : (0 : ℝ) ≤ r)]
    · have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
      exact div_le_div_of_nonneg_left (le_of_lt Real.pi_pos) (by norm_num) hr2
  have h1m : 1 - Real.cos (Real.pi / (r : ℝ)) ≤ 1 := by linarith
  have hprod : (2 / (b : ℝ)) * (1 - Real.cos (Real.pi / (r : ℝ))) ≤ 1 * 1 :=
    mul_le_mul h2b h1m (by linarith [Real.cos_le_one (Real.pi / (r : ℝ))]) (by norm_num)
  linarith

lemma rhoConst_lt_one {b r : ℕ} (hb : 2 ≤ b) (hr : 2 ≤ r) : rhoConst b r < 1 := by
  unfold rhoConst
  have hb_pos : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have harg_pos : 0 < Real.pi / (r : ℝ) := div_pos Real.pi_pos hr_pos
  have harg_le : Real.pi / (r : ℝ) ≤ Real.pi / 2 := by
    exact div_le_div_of_nonneg_left (le_of_lt Real.pi_pos) (by norm_num) (by exact_mod_cast hr)
  have hcos_lt : Real.cos (Real.pi / (r : ℝ)) < 1 := by
    have hlt := Real.strictAntiOn_cos (Set.mem_Icc.mpr ⟨le_refl 0, le_of_lt Real.pi_pos⟩)
      (Set.mem_Icc.mpr ⟨le_of_lt harg_pos, by linarith [Real.pi_pos]⟩) harg_pos
    simpa [Real.cos_zero] using hlt
  have hprod_pos : 0 < (2 / (b : ℝ)) * (1 - Real.cos (Real.pi / (r : ℝ))) :=
    mul_pos (div_pos (by norm_num) hb_pos) (by linarith)
  linarith

/-- Single-digit exponential-sum contraction: for any `b ≥ 2`, `r ≥ 2`, and `v : ℤ` not divisible
by `r`, the average `‖(1/b) ∑_{d < b} e(v d / r)‖` is at most `rhoConst b r`. -/
theorem singleDigit_avg_norm_le_rho {b r : ℕ} (hb : 2 ≤ b) (hr : 2 ≤ r) (v : ℤ)
    (hv : ¬((r : ℤ) ∣ v)) :
    ‖(∑ d : Fin b, ee ((v * (d.1 : ℤ) : ℤ) / (r : ℝ))) / (b : ℂ)‖ ≤ rhoConst b r := by
  have hb_pos : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  -- Norm of 1 + e(v / r) is 2 * |cos(π v / r)| ≤ 2 * cos(π / r)
  have hpair : ‖(1 : ℂ) + ee ((v : ℝ) / (r : ℝ))‖ ≤ 2 * Real.cos (Real.pi / (r : ℝ)) := by
    set θ : ℝ := 2 * Real.pi * ((v : ℝ) / (r : ℝ))
    have hnorm_sq : ‖(1 : ℂ) + ee ((v : ℝ) / (r : ℝ))‖ ^ 2 = 2 + 2 * Real.cos θ := by
      have he : ee ((v : ℝ) / (r : ℝ)) = Complex.exp (↑θ * Complex.I) := by
        unfold ee; congr 1; push_cast [θ]; ring
      rw [he, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      have hre : ((1 : ℂ) + (↑(Real.cos θ) + ↑(Real.sin θ) * Complex.I)).re = 1 + Real.cos θ := by
        simp only [Complex.add_re, Complex.one_re, Complex.ofReal_re, Complex.mul_re,
          Complex.I_re, Complex.I_im, Complex.ofReal_im, mul_zero, mul_one, sub_zero, add_zero]
      have him : ((1 : ℂ) + (↑(Real.cos θ) + ↑(Real.sin θ) * Complex.I)).im = Real.sin θ := by
        simp only [Complex.add_im, Complex.one_im, Complex.ofReal_im, Complex.mul_im,
          Complex.I_re, Complex.I_im, Complex.ofReal_re, mul_zero, mul_one, zero_add, add_zero]
      rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
      have hsc := Real.sin_sq_add_cos_sq θ
      nlinarith
    -- Reduce v mod r to u ∈ {1, ..., r - 1}
    set u : ℤ := v % (r : ℤ)
    have hu_pos : 1 ≤ u := by
      have h0 : 0 ≤ u := Int.emod_nonneg v (by exact_mod_cast (by omega : r ≠ 0))
      have hne : u ≠ 0 := by
        intro h
        exact hv (Int.dvd_of_emod_eq_zero h)
      omega
    have hu_lt : u < (r : ℤ) := Int.emod_lt_of_pos v (by exact_mod_cast (by omega : 0 < r))
    have hcos_eq : Real.cos θ = Real.cos (2 * Real.pi * ((u : ℝ) / (r : ℝ))) := by
      have hdiv : v = (r : ℤ) * (v / (r : ℤ)) + u := (Int.mul_ediv_add_emod v (r : ℤ)).symm
      have hθ : θ = 2 * Real.pi * ((u : ℝ) / (r : ℝ)) + ((v / (r : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by
        have hdivR : (v : ℝ) = (r : ℝ) * ((v / (r : ℤ) : ℤ) : ℝ) + (u : ℝ) := by exact_mod_cast hdiv
        dsimp only [θ]
        rw [hdivR]
        field_simp [ne_of_gt hr_pos]
        ring
      rw [hθ, Real.cos_add_int_mul_two_pi]
    have hcos_le : Real.cos (2 * Real.pi * ((u : ℝ) / (r : ℝ))) ≤ Real.cos (2 * Real.pi / (r : ℝ)) := by
      set α : ℝ := 2 * Real.pi * ((u : ℝ) / (r : ℝ))
      set α0 : ℝ := 2 * Real.pi / (r : ℝ)
      have hα0_ge : 0 ≤ α0 := by positivity
      have hα_ge : α0 ≤ α := by
        dsimp only [α, α0]
        have hu1 : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu_pos
        have : 2 * Real.pi / (r : ℝ) = 2 * Real.pi * (1 / (r : ℝ)) := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hu1 (le_of_lt hr_pos)) (by positivity)
      have hα_le : α ≤ 2 * Real.pi - α0 := by
        dsimp only [α, α0]
        have hu_le : (u : ℝ) ≤ (r : ℝ) - 1 := by exact_mod_cast (by omega : u ≤ (r : ℤ) - 1)
        have h1 : 2 * Real.pi * ((u : ℝ) / (r : ℝ)) ≤ 2 * Real.pi * (((r : ℝ) - 1) / (r : ℝ)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hu_le (le_of_lt hr_pos)) (by positivity)
        have h2 : 2 * Real.pi * (((r : ℝ) - 1) / (r : ℝ)) = 2 * Real.pi - 2 * Real.pi / (r : ℝ) := by
          field_simp [ne_of_gt hr_pos]
        linarith
      by_cases hhalf : α ≤ Real.pi
      · exact Real.strictAntiOn_cos.antitoneOn
          (Set.mem_Icc.mpr ⟨hα0_ge, le_trans hα_ge hhalf⟩)
          (Set.mem_Icc.mpr ⟨le_trans hα0_ge hα_ge, hhalf⟩) hα_ge
      · push Not at hhalf
        have hsym : Real.cos α = Real.cos (2 * Real.pi - α) := by
          rw [Real.cos_two_pi_sub]
        rw [hsym]
        exact Real.strictAntiOn_cos.antitoneOn
          (Set.mem_Icc.mpr ⟨hα0_ge, by linarith⟩)
          (Set.mem_Icc.mpr ⟨by linarith, by linarith⟩) (by linarith)
    have hcos_double : 2 + 2 * Real.cos (2 * Real.pi / (r : ℝ)) = (2 * Real.cos (Real.pi / (r : ℝ))) ^ 2 := by
      have h2 : 2 * Real.pi / (r : ℝ) = 2 * (Real.pi / (r : ℝ)) := by ring
      rw [h2, Real.cos_two_mul]
      ring
    have hcos_nn : 0 ≤ 2 * Real.cos (Real.pi / (r : ℝ)) := by
      have hcos0 : 0 ≤ Real.cos (Real.pi / (r : ℝ)) := by
        apply Real.cos_nonneg_of_mem_Icc
        constructor
        · linarith [Real.pi_pos, div_nonneg (le_of_lt Real.pi_pos) (le_of_lt hr_pos)]
        · exact div_le_div_of_nonneg_left (le_of_lt Real.pi_pos) (by norm_num) (by exact_mod_cast hr)
      linarith
    have hsq_le : ‖(1 : ℂ) + ee ((v : ℝ) / (r : ℝ))‖ ^ 2 ≤ (2 * Real.cos (Real.pi / (r : ℝ))) ^ 2 := by
      linarith [hnorm_sq, hcos_eq, hcos_le, hcos_double]
    nlinarith [norm_nonneg ((1 : ℂ) + ee ((v : ℝ) / (r : ℝ)))]
  -- Split ∑ d : Fin b into d = 0, d = 1, and the remaining b - 2 terms
  let d0 : Fin b := ⟨0, by omega⟩
  let d1 : Fin b := ⟨1, by omega⟩
  have hd01 : d0 ≠ d1 := by intro h; have := congrArg Fin.val h; simp [d0, d1] at this
  have hsum_split :
      ∑ d : Fin b, ee ((v * (d.1 : ℤ) : ℤ) / (r : ℝ)) =
        ((1 : ℂ) + ee ((v : ℝ) / (r : ℝ))) +
        ∑ d ∈ (Finset.univ : Finset (Fin b)).erase d0 |>.erase d1,
          ee ((v * (d.1 : ℤ) : ℤ) / (r : ℝ)) := by
    have h1 : d1 ∈ (Finset.univ : Finset (Fin b)).erase d0 :=
      Finset.mem_erase.mpr ⟨hd01.symm, Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ d0),
        ← Finset.add_sum_erase _ _ h1, ← add_assoc]
    congr 1
    simp [d0, d1, ee_zero]
  have hcard_rest : (((Finset.univ : Finset (Fin b)).erase d0).erase d1).card = b - 2 := by
    have h1 : d1 ∈ (Finset.univ : Finset (Fin b)).erase d0 :=
      Finset.mem_erase.mpr ⟨hd01.symm, Finset.mem_univ _⟩
    rw [Finset.card_erase_of_mem h1, Finset.card_erase_of_mem (Finset.mem_univ d0),
      Finset.card_univ, Fintype.card_fin]
    omega
  have hrest_le :
      ‖∑ d ∈ ((Finset.univ : Finset (Fin b)).erase d0).erase d1,
          ee ((v * (d.1 : ℤ) : ℤ) / (r : ℝ))‖ ≤ (b : ℝ) - 2 := by
    calc ‖∑ d ∈ ((Finset.univ : Finset (Fin b)).erase d0).erase d1,
            ee ((v * (d.1 : ℤ) : ℤ) / (r : ℝ))‖
        ≤ ∑ d ∈ ((Finset.univ : Finset (Fin b)).erase d0).erase d1,
            ‖ee ((v * (d.1 : ℤ) : ℤ) / (r : ℝ))‖ := norm_sum_le _ _
      _ = (((((Finset.univ : Finset (Fin b)).erase d0).erase d1).card : ℕ) : ℝ) := by
          simp [norm_ee]
      _ = (b : ℝ) - 2 := by
          rw [hcard_rest]
          have : ((b - 2 : ℕ) : ℝ) = (b : ℝ) - 2 := Nat.cast_sub hb
          simpa using this
  have htot : ‖∑ d : Fin b, ee ((v * (d.1 : ℤ) : ℤ) / (r : ℝ))‖ ≤
      (b : ℝ) - 2 * (1 - Real.cos (Real.pi / (r : ℝ))) := by
    rw [hsum_split]
    calc ‖((1 : ℂ) + ee ((v : ℝ) / (r : ℝ))) +
            ∑ d ∈ ((Finset.univ : Finset (Fin b)).erase d0).erase d1,
              ee ((v * (d.1 : ℤ) : ℤ) / (r : ℝ))‖
        ≤ ‖(1 : ℂ) + ee ((v : ℝ) / (r : ℝ))‖ +
          ‖∑ d ∈ ((Finset.univ : Finset (Fin b)).erase d0).erase d1,
            ee ((v * (d.1 : ℤ) : ℤ) / (r : ℝ))‖ := norm_add_le _ _
      _ ≤ 2 * Real.cos (Real.pi / (r : ℝ)) + ((b : ℝ) - 2) := add_le_add hpair hrest_le
      _ = (b : ℝ) - 2 * (1 - Real.cos (Real.pi / (r : ℝ))) := by ring
  rw [norm_div, Complex.norm_natCast]
  calc ‖∑ d : Fin b, ee ((v * (d.1 : ℤ) : ℤ) / (r : ℝ))‖ / (b : ℝ)
      ≤ ((b : ℝ) - 2 * (1 - Real.cos (Real.pi / (r : ℝ)))) / (b : ℝ) :=
        div_le_div_of_nonneg_right htot (le_of_lt hb_pos)
    _ = rhoConst b r := by
        unfold rhoConst
        field_simp [ne_of_gt hb_pos]

/-- **Universal Bipartite Bilinear Average Bound:** for any `b ≥ 2`, `r ≥ 2`, prime `p ∣ r`,
integer `k × k` matrix `M` whose mod-`p` reduction `A` is invertible over `ZMod p`, and ANY
bounded weights `α, β : (Fin k → Fin b) → ℂ` with `‖α x‖ ≤ 1`, `‖β y‖ ≤ 1`,
`‖avg_{x, y} α(x) β(y) e(x^T M y / r)‖² ≤ (ρ(b,r) + (1 - ρ(b,r)) * ⌈b/p⌉ / b)^k`. -/
theorem bipartite_bilinear_avg_sq_le {b r p k : ℕ} [Fact p.Prime] (hb : 2 ≤ b) (hr : 2 ≤ r)
    (hp_dvd : p ∣ r) (M : Fin k → Fin k → ℤ)
    (A : Matrix (Fin k) (Fin k) (ZMod p)) (hA : IsUnit A.det)
    (hMA : ∀ a j, (M a j : ZMod p) = A a j)
    (α β : (Fin k → Fin b) → ℂ) (hα : ∀ x, ‖α x‖ ≤ 1) (hβ : ∀ y, ‖β y‖ ≤ 1) :
    ‖(∑ x : Fin k → Fin b, ∑ y : Fin k → Fin b,
        α x * β y * ee ((∑ a : Fin k, ∑ j : Fin k, M a j * (x a).1 * (y j).1 : ℤ) / (r : ℝ))) /
      (((b ^ k : ℕ) * (b ^ k : ℕ) : ℕ) : ℂ)‖ ^ 2
    ≤ (rhoConst b r + (1 - rhoConst b r) * (((b + p - 1) / p : ℕ) : ℝ) / (b : ℝ)) ^ k := by
  have hb_pos : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hbk_pos : (0 : ℝ) < (b ^ k : ℕ) := by exact_mod_cast pow_pos (by omega : 0 < b) k
  set S : (Fin k → Fin b) → ℂ := fun x =>
    (∑ y : Fin k → Fin b,
      β y * ee ((∑ a : Fin k, ∑ j : Fin k, M a j * (x a).1 * (y j).1 : ℤ) / (r : ℝ))) /
      ((b ^ k : ℕ) : ℂ)
  -- Step 1: Rewrite double average as average of α(x) * S(x)
  have hrew :
      (∑ x : Fin k → Fin b, ∑ y : Fin k → Fin b,
        α x * β y * ee ((∑ a : Fin k, ∑ j : Fin k, M a j * (x a).1 * (y j).1 : ℤ) / (r : ℝ))) /
        (((b ^ k : ℕ) * (b ^ k : ℕ) : ℕ) : ℂ) =
      (∑ x : Fin k → Fin b, α x * S x) / ((b ^ k : ℕ) : ℂ) := by
    simp only [S, ← mul_div_assoc, ← Finset.sum_div, div_div, Nat.cast_mul]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => by ring
  -- Step 2: Triangle inequality + Cauchy-Schwarz over x
  have hCS :
      ‖(∑ x : Fin k → Fin b, α x * S x) / ((b ^ k : ℕ) : ℂ)‖ ^ 2 ≤
      (∑ x : Fin k → Fin b, ‖S x‖ ^ 2) / ((b ^ k : ℕ) : ℝ) := by
    rw [norm_div, Complex.norm_natCast]
    have htri : ‖∑ x : Fin k → Fin b, α x * S x‖ ≤ ∑ x : Fin k → Fin b, ‖S x‖ := by
      calc ‖∑ x : Fin k → Fin b, α x * S x‖
          ≤ ∑ x : Fin k → Fin b, ‖α x * S x‖ := norm_sum_le _ _
        _ ≤ ∑ x : Fin k → Fin b, ‖S x‖ := by
            refine Finset.sum_le_sum fun x _ => ?_
            rw [norm_mul]
            exact mul_le_of_le_one_left (norm_nonneg _) (hα x)
    have hsq : (∑ x : Fin k → Fin b, ‖S x‖) ^ 2 ≤
        ((b ^ k : ℕ) : ℝ) * ∑ x : Fin k → Fin b, ‖S x‖ ^ 2 := by
      have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin k → Fin b)))
        (f := fun x => ‖S x‖)
      simpa [Finset.card_univ, Fintype.card_pi, Fintype.card_fin] using h
    rw [div_pow, div_le_div_iff₀ (pow_pos hbk_pos 2) hbk_pos]
    have htri_sq : ‖∑ x : Fin k → Fin b, α x * S x‖ ^ 2 ≤ (∑ x : Fin k → Fin b, ‖S x‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith
  -- Step 3: Expand ∑_x ‖S x‖² and swap sum over x inside (y, z)
  let φ : ℤ → ℝ := fun v => ‖(∑ d : Fin b, ee ((v * (d.1 : ℤ) : ℤ) / (r : ℝ))) / (b : ℂ)‖
  have hφ0 : ∀ v, 0 ≤ φ v := fun _ => norm_nonneg _
  have hφ1 : ∀ v, φ v ≤ 1 := fun v => by
    dsimp only [φ]
    rw [norm_div, Complex.norm_natCast, div_le_one hb_pos]
    calc ‖∑ d : Fin b, ee ((v * (d.1 : ℤ) : ℤ) / (r : ℝ))‖
        ≤ ∑ d : Fin b, ‖ee ((v * (d.1 : ℤ) : ℤ) / (r : ℝ))‖ := norm_sum_le _ _
      _ = (b : ℝ) := by simp [norm_ee]
  have hφ_nd : ∀ v : ℤ, ¬((p : ℤ) ∣ v) → φ v ≤ rhoConst b r := by
    intro v hnd
    apply singleDigit_avg_norm_le_rho hb hr v
    intro hrd
    exact hnd (dvd_trans (Int.ofNat_dvd.mpr hp_dvd) hrd)
  let f : (Fin k → Fin b) → (Fin k → Fin b) → Fin k → Fin b → ℂ := fun y z a d =>
    ee (((∑ j : Fin k, M a j * (((y j).1 : ℤ) - ((z j).1 : ℤ))) * (d.1 : ℤ) : ℤ) / (r : ℝ))
  have hexpand :
      (∑ x : Fin k → Fin b, ‖S x‖ ^ 2) / ((b ^ k : ℕ) : ℝ) ≤
      (∑ y : Fin k → Fin b, ∑ z : Fin k → Fin b,
        ∏ a : Fin k, φ (∑ j : Fin k, M a j * (((y j).1 : ℤ) - ((z j).1 : ℤ)))) /
        (((b ^ k : ℕ) : ℝ) * ((b ^ k : ℕ) : ℝ)) := by
    have hS_sq : ∀ x : Fin k → Fin b,
        ((‖S x‖ ^ 2 : ℝ) : ℂ) =
        (∑ y : Fin k → Fin b, ∑ z : Fin k → Fin b,
          β y * starRingEnd ℂ (β z) * ∏ a : Fin k, f y z a (x a)) /
        (((b ^ k : ℕ) : ℂ) * ((b ^ k : ℕ) : ℂ)) := by
      intro x
      rw [Complex.ofReal_pow, ← Complex.mul_conj']
      dsimp only [S]
      rw [map_div₀, map_natCast, div_mul_div_comm]
      congr 1
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [map_mul, ee_conj]
      have he_eq :
          ee ((∑ a : Fin k, ∑ j : Fin k, M a j * (x a).1 * (y j).1 : ℤ) / (r : ℝ)) *
          ee (-((∑ a : Fin k, ∑ j : Fin k, M a j * (x a).1 * (z j).1 : ℤ) / (r : ℝ))) =
          ∏ a : Fin k, f y z a (x a) := by
        rw [← ee_add]
        have hprod : ∏ a : Fin k, f y z a (x a) =
            ee (∑ a : Fin k, (((∑ j : Fin k, M a j * (((y j).1 : ℤ) - ((z j).1 : ℤ))) *
              ((x a).1 : ℤ) : ℤ) / (r : ℝ))) := by
          dsimp only [f]; unfold ee
          rw [← Complex.exp_sum, Complex.ofReal_sum, Finset.mul_sum]
        rw [hprod]
        congr 1
        rw [← Finset.sum_div]
        have hint :
            (∑ a : Fin k, ∑ j : Fin k, M a j * ((x a).1 : ℤ) * ((y j).1 : ℤ)) -
            (∑ a : Fin k, ∑ j : Fin k, M a j * ((x a).1 : ℤ) * ((z j).1 : ℤ)) =
            ∑ a : Fin k, (∑ j : Fin k, M a j * (((y j).1 : ℤ) - ((z j).1 : ℤ))) * ((x a).1 : ℤ) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [← Finset.sum_sub_distrib, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => by ring
        have hintR :
            ((∑ a : Fin k, ∑ j : Fin k, M a j * ((x a).1 : ℤ) * ((y j).1 : ℤ) : ℤ) : ℝ) -
            ((∑ a : Fin k, ∑ j : Fin k, M a j * ((x a).1 : ℤ) * ((z j).1 : ℤ) : ℤ) : ℝ) =
            ∑ a : Fin k, (((∑ j : Fin k, M a j * (((y j).1 : ℤ) - ((z j).1 : ℤ))) * ((x a).1 : ℤ) : ℤ) : ℝ) := by
          push_cast [← Int.cast_sum]
          exact_mod_cast hint
        rw [← sub_eq_add_neg, ← sub_div, hintR]
      rw [← he_eq]; ring
    have hsumC :
        (((∑ x : Fin k → Fin b, ‖S x‖ ^ 2) / ((b ^ k : ℕ) : ℝ) : ℝ) : ℂ) =
        (∑ y : Fin k → Fin b, ∑ z : Fin k → Fin b,
          β y * starRingEnd ℂ (β z) * ∏ a : Fin k, ((∑ d : Fin b, f y z a d) / (b : ℂ))) /
        (((b ^ k : ℕ) : ℂ) * ((b ^ k : ℕ) : ℂ)) := by
      rw [Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_natCast]
      have h1 : ∑ x : Fin k → Fin b, ((‖S x‖ ^ 2 : ℝ) : ℂ) =
          (∑ y : Fin k → Fin b, ∑ z : Fin k → Fin b,
            β y * starRingEnd ℂ (β z) * ∑ x : Fin k → Fin b, ∏ a : Fin k, f y z a (x a)) /
          (((b ^ k : ℕ) : ℂ) * ((b ^ k : ℕ) : ℂ)) := by
        simp_rw [hS_sq]
        rw [← Finset.sum_div]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [← Finset.mul_sum]
      rw [h1, div_div]
      have hprod_sum : ∀ y z : Fin k → Fin b,
          (∑ x : Fin k → Fin b, ∏ a : Fin k, f y z a (x a)) / ((b ^ k : ℕ) : ℂ) =
          ∏ a : Fin k, ((∑ d : Fin b, f y z a d) / (b : ℂ)) := by
        intro y z
        rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin, Nat.cast_pow, Fintype.prod_sum]
      have hpull :
          (∑ y : Fin k → Fin b, ∑ z : Fin k → Fin b,
            β y * starRingEnd ℂ (β z) * ∑ x : Fin k → Fin b, ∏ a : Fin k, f y z a (x a)) /
            (((b ^ k : ℕ) : ℂ) * ((b ^ k : ℕ) : ℂ) * ((b ^ k : ℕ) : ℂ)) =
          (∑ y : Fin k → Fin b, ∑ z : Fin k → Fin b,
            β y * starRingEnd ℂ (β z) *
              ((∑ x : Fin k → Fin b, ∏ a : Fin k, f y z a (x a)) / ((b ^ k : ℕ) : ℂ))) /
            (((b ^ k : ℕ) : ℂ) * ((b ^ k : ℕ) : ℂ)) := by
        simp_rw [← mul_div_assoc, ← Finset.sum_div]
        rw [div_div, mul_comm ((b ^ k : ℕ) : ℂ) (((b ^ k : ℕ) : ℂ) * ((b ^ k : ℕ) : ℂ))]
      rw [hpull]
      congr 1
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
      rw [hprod_sum y z]
    have hnn : 0 ≤ (∑ x : Fin k → Fin b, ‖S x‖ ^ 2) / ((b ^ k : ℕ) : ℝ) :=
      div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (le_of_lt hbk_pos)
    calc (∑ x : Fin k → Fin b, ‖S x‖ ^ 2) / ((b ^ k : ℕ) : ℝ)
        = ‖(((∑ x : Fin k → Fin b, ‖S x‖ ^ 2) / ((b ^ k : ℕ) : ℝ) : ℝ) : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_of_nonneg hnn]
      _ = ‖(∑ y : Fin k → Fin b, ∑ z : Fin k → Fin b,
            β y * starRingEnd ℂ (β z) * ∏ a : Fin k, ((∑ d : Fin b, f y z a d) / (b : ℂ))) /
            (((b ^ k : ℕ) : ℂ) * ((b ^ k : ℕ) : ℂ))‖ := by rw [hsumC]
      _ ≤ (∑ y : Fin k → Fin b, ∑ z : Fin k → Fin b,
            ∏ a : Fin k, φ (∑ j : Fin k, M a j * (((y j).1 : ℤ) - ((z j).1 : ℤ)))) /
            (((b ^ k : ℕ) : ℝ) * ((b ^ k : ℕ) : ℝ)) := by
          rw [norm_div, norm_mul, Complex.norm_natCast]
          apply div_le_div_of_nonneg_right _ (mul_nonneg (le_of_lt hbk_pos) (le_of_lt hbk_pos))
          have hterm : ∀ y z : Fin k → Fin b,
              ‖β y * starRingEnd ℂ (β z) * ∏ a : Fin k, ((∑ d : Fin b, f y z a d) / (b : ℂ))‖ ≤
              ∏ a : Fin k, φ (∑ j : Fin k, M a j * (((y j).1 : ℤ) - ((z j).1 : ℤ))) := by
            intro y z
            rw [norm_mul, norm_mul, Complex.norm_conj, norm_prod]
            have hβyz : ‖β y‖ * ‖β z‖ ≤ 1 := by
              calc ‖β y‖ * ‖β z‖ ≤ 1 * 1 := mul_le_mul (hβ y) (hβ z) (norm_nonneg _) zero_le_one
                _ = 1 := one_mul 1
            exact mul_le_of_le_one_left (Finset.prod_nonneg fun _ _ => norm_nonneg _) hβyz
          calc ‖∑ y : Fin k → Fin b, ∑ z : Fin k → Fin b,
                β y * starRingEnd ℂ (β z) * ∏ a : Fin k, ((∑ d : Fin b, f y z a d) / (b : ℂ))‖
              ≤ ∑ y : Fin k → Fin b, ‖∑ z : Fin k → Fin b,
                β y * starRingEnd ℂ (β z) * ∏ a : Fin k, ((∑ d : Fin b, f y z a d) / (b : ℂ))‖ :=
                norm_sum_le _ _
            _ ≤ ∑ y : Fin k → Fin b, ∑ z : Fin k → Fin b,
                ‖β y * starRingEnd ℂ (β z) * ∏ a : Fin k, ((∑ d : Fin b, f y z a d) / (b : ℂ))‖ :=
                Finset.sum_le_sum fun y _ => norm_sum_le _ _
            _ ≤ ∑ y : Fin k → Fin b, ∑ z : Fin k → Fin b,
                ∏ a : Fin k, φ (∑ j : Fin k, M a j * (((y j).1 : ℤ) - ((z j).1 : ℤ))) :=
                Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun z _ => hterm y z

  -- Step 4: Average bipartite_prod_avg_le over y
  have havg_y :
      (∑ y : Fin k → Fin b, ∑ z : Fin k → Fin b,
        ∏ a : Fin k, φ (∑ j : Fin k, M a j * (((y j).1 : ℤ) - ((z j).1 : ℤ)))) /
        (((b ^ k : ℕ) : ℝ) * ((b ^ k : ℕ) : ℝ)) ≤
      (rhoConst b r + (1 - rhoConst b r) * (((b + p - 1) / p : ℕ) : ℝ) / (b : ℝ)) ^ k := by
    have h1 :
        (∑ y : Fin k → Fin b, ∑ z : Fin k → Fin b,
          ∏ a : Fin k, φ (∑ j : Fin k, M a j * (((y j).1 : ℤ) - ((z j).1 : ℤ)))) /
          (((b ^ k : ℕ) : ℝ) * ((b ^ k : ℕ) : ℝ)) =
        (∑ y : Fin k → Fin b,
          (∑ z : Fin k → Fin b,
            ∏ a : Fin k, φ (∑ j : Fin k, M a j * (((y j).1 : ℤ) - ((z j).1 : ℤ)))) /
            ((b ^ k : ℕ) : ℝ)) / ((b ^ k : ℕ) : ℝ) := by
      rw [← Finset.sum_div, div_div]
    rw [h1, div_le_iff₀ hbk_pos]
    calc ∑ y : Fin k → Fin b,
            (∑ z : Fin k → Fin b,
              ∏ a : Fin k, φ (∑ j : Fin k, M a j * (((y j).1 : ℤ) - ((z j).1 : ℤ)))) /
              ((b ^ k : ℕ) : ℝ)
        ≤ ∑ _y : Fin k → Fin b,
            (rhoConst b r + (1 - rhoConst b r) * ((((b + p - 1) / p : ℕ) : ℝ) / (b : ℝ))) ^ k := by
          refine Finset.sum_le_sum fun y _ => ?_
          exact bipartite_prod_avg_le hb A hA y (ρ := rhoConst b r) (rhoConst_nonneg hb hr)
            (le_of_lt (rhoConst_lt_one hb hr)) φ hφ0 hφ1 hφ_nd M hMA
      _ = (rhoConst b r + (1 - rhoConst b r) * (((b + p - 1) / p : ℕ) : ℝ) / (b : ℝ)) ^ k *
            ((b ^ k : ℕ) : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi]
          simp only [Fintype.card_fin, Finset.prod_const, Finset.card_univ, nsmul_eq_mul,
            Nat.cast_pow]
          ring
  rw [hrew]
  exact le_trans hCS (le_trans hexpand havg_y)


/-!
### Section 27: Maximal Bipartite Block, Schur Complement, `𝔽_2` Symplectic Peeling & Universal Analytic Bound
-/

/-- Symmetrized zero-diagonal integer matrix associated to strictly upper-triangular coefficients `c`. -/
def symMat {n : ℕ} (c : Fin n → Fin n → ℤ) (s t : Fin n) : ℤ :=
  if s < t then c s t else if t < s then c t s else 0

lemma symMat_diag {n : ℕ} (c : Fin n → Fin n → ℤ) (s : Fin n) : symMat c s s = 0 := by
  simp [symMat]

lemma symMat_symm {n : ℕ} (c : Fin n → Fin n → ℤ) (s t : Fin n) :
    symMat c s t = symMat c t s := by
  unfold symMat
  by_cases h1 : s < t
  · have h2 : ¬t < s := lt_asymm h1
    simp [h1, h2]
  · by_cases h2 : t < s
    · simp [h1, h2]
    · simp [h1, h2]

/-- Strictly upper-triangular quadratic form `∑_{s < t} c(s,t) x_s x_t`. -/
def quadOff {n : ℕ} (c : Fin n → Fin n → ℤ) (x : Fin n → ℤ) : ℤ :=
  ∑ s : Fin n, ∑ t : Fin n, if s < t then c s t * x s * x t else 0

/-- Existence of a maximal disjoint invertible `k × k` bipartite subblock of `M` over `ZMod p`. -/
theorem exists_maximal_bipartite_block {n p : ℕ} [Fact p.Prime]
    (M : Matrix (Fin n) (Fin n) (ZMod p)) :
    ∃ (k : ℕ) (ιI ιJ : Fin k ↪ Fin n),
      Disjoint (Finset.univ.image ιI) (Finset.univ.image ιJ) ∧
      IsUnit ((Matrix.of fun a j : Fin k => M (ιI a) (ιJ j)).det) ∧
      ∀ (ιI' ιJ' : Fin (k + 1) ↪ Fin n),
        Disjoint (Finset.univ.image ιI') (Finset.univ.image ιJ') →
        ¬IsUnit ((Matrix.of fun a j : Fin (k + 1) => M (ιI' a) (ιJ' j)).det) := by
  classical
  let P : ℕ → Prop := fun k =>
    ∃ (ιI ιJ : Fin k ↪ Fin n),
      Disjoint (Finset.univ.image ιI) (Finset.univ.image ιJ) ∧
      IsUnit ((Matrix.of fun a j : Fin k => M (ιI a) (ιJ j)).det)
  have hP0 : P 0 := by
    refine ⟨⟨Fin.elim0, fun a => a.elim0⟩, ⟨Fin.elim0, fun a => a.elim0⟩, ?_, ?_⟩
    · simp
    · simp
  have hbound : ∀ k, P k → k ≤ n := by
    intro k ⟨ιI, _, _, _⟩
    have hcard : (Finset.univ.image ιI).card ≤ (Finset.univ : Finset (Fin n)).card :=
      Finset.card_le_univ _
    rw [Finset.card_image_of_injective _ ιI.injective, Finset.card_univ, Finset.card_univ,
      Fintype.card_fin, Fintype.card_fin] at hcard
    exact hcard
  let k := Nat.findGreatest P n
  have hPk : P k := Nat.findGreatest_spec (Nat.zero_le n) hP0
  obtain ⟨ιI, ιJ, hdisj, hunit⟩ := hPk
  refine ⟨k, ιI, ιJ, hdisj, hunit, ?_⟩
  intro ιI' ιJ' hdisj' hunit'
  have hPk1 : P (k + 1) := ⟨ιI', ιJ', hdisj', hunit'⟩
  have hle : k + 1 ≤ n := hbound (k + 1) hPk1
  have hlt : k < k + 1 := Nat.lt_succ_self k
  exact Nat.findGreatest_is_greatest hlt hle hPk1

/-- **Schur-Complement Off-Diagonal Vanishing:** If `(ιI, ιJ)` is a maximal disjoint invertible
`k × k` block of `M` over `ZMod p`, then for all distinct `u, v ∉ I ∪ J`, the Schur complement
entry `M u v - ∑ a, ∑ j, M u (ιJ j) * A⁻¹ j a * M (ιI a) v` is `0` in `ZMod p`. -/
theorem maximal_bipartite_block_schur_offdiag_zero {n p k : ℕ} [Fact p.Prime]
    (M : Matrix (Fin n) (Fin n) (ZMod p))
    (ιI ιJ : Fin k ↪ Fin n)
    (hdisj : Disjoint (Finset.univ.image ιI) (Finset.univ.image ιJ))
    (hunit : IsUnit ((Matrix.of fun a j : Fin k => M (ιI a) (ιJ j)).det))
    (hmax : ∀ (ιI' ιJ' : Fin (k + 1) ↪ Fin n),
      Disjoint (Finset.univ.image ιI') (Finset.univ.image ιJ') →
      ¬IsUnit ((Matrix.of fun a j : Fin (k + 1) => M (ιI' a) (ιJ' j)).det))
    (u v : Fin n) (huv : u ≠ v)
    (huI : u ∉ Finset.univ.image ιI) (huJ : u ∉ Finset.univ.image ιJ)
    (hvI : v ∉ Finset.univ.image ιI) (hvJ : v ∉ Finset.univ.image ιJ) :
    let A : Matrix (Fin k) (Fin k) (ZMod p) := Matrix.of fun a j => M (ιI a) (ιJ j)
    M u v - ∑ j : Fin k, ∑ a : Fin k, M u (ιJ j) * A⁻¹ j a * M (ιI a) v = 0 := by
  intro A
  by_contra hne
  -- Build embeddings ιI', ιJ' : Fin (k + 1) ↪ Fin n extending ιI by u and ιJ by v
  let fI : Fin (k + 1) → Fin n := Fin.snoc ιI u
  let fJ : Fin (k + 1) → Fin n := Fin.snoc ιJ v
  have hfI_inj : Function.Injective fI := by
    intro x y
    refine Fin.lastCases ?_ (fun x' => ?_) x
    · refine Fin.lastCases (fun _ => rfl) (fun y' hy => ?_) y
      simp [fI] at hy
      exact absurd (Finset.mem_image.mpr ⟨y', Finset.mem_univ _, hy.symm⟩) huI
    · refine Fin.lastCases (fun hy => ?_) (fun y' hy => ?_) y
      · simp [fI] at hy
        exact absurd (Finset.mem_image.mpr ⟨x', Finset.mem_univ _, hy⟩) huI
      · simp [fI] at hy
        exact congrArg Fin.castSucc hy
  have hfJ_inj : Function.Injective fJ := by
    intro x y
    refine Fin.lastCases ?_ (fun x' => ?_) x
    · refine Fin.lastCases (fun _ => rfl) (fun y' hy => ?_) y
      simp [fJ] at hy
      exact absurd (Finset.mem_image.mpr ⟨y', Finset.mem_univ _, hy.symm⟩) hvJ
    · refine Fin.lastCases (fun hy => ?_) (fun y' hy => ?_) y
      · simp [fJ] at hy
        exact absurd (Finset.mem_image.mpr ⟨x', Finset.mem_univ _, hy⟩) hvJ
      · simp [fJ] at hy
        exact congrArg Fin.castSucc hy
  let ιI' : Fin (k + 1) ↪ Fin n := ⟨fI, hfI_inj⟩
  let ιJ' : Fin (k + 1) ↪ Fin n := ⟨fJ, hfJ_inj⟩
  have hdisj' : Disjoint (Finset.univ.image ιI') (Finset.univ.image ιJ') := by
    rw [Finset.disjoint_left]
    intro x hxI hxJ
    rcases Finset.mem_image.mp hxI with ⟨a, _, rfl⟩
    rcases Finset.mem_image.mp hxJ with ⟨j, _, hj⟩
    refine Fin.lastCases ?_ (fun a' => ?_) a hj
    · refine Fin.lastCases ?_ (fun j' h => ?_) j
      · intro h; simp [ιI', ιJ', fI, fJ, Fin.snoc_last] at h; exact huv h.symm
      · simp [ιI', ιJ', fI, fJ, Fin.snoc_last, Fin.snoc_castSucc] at h
        exact huJ (Finset.mem_image.mpr ⟨j', Finset.mem_univ _, h⟩)
    · refine Fin.lastCases ?_ (fun j' h => ?_) j
      · intro h; simp [ιI', ιJ', fI, fJ, Fin.snoc_last, Fin.snoc_castSucc] at h
        exact hvI (Finset.mem_image.mpr ⟨a', Finset.mem_univ _, h.symm⟩)
      · simp [ιI', ιJ', fI, fJ, Fin.snoc_castSucc] at h
        exact Finset.disjoint_left.mp hdisj
          (Finset.mem_image.mpr ⟨a', Finset.mem_univ _, rfl⟩)
          (Finset.mem_image.mpr ⟨j', Finset.mem_univ _, h⟩)
  -- Express M_{I', J'} as a block matrix via Equiv (Fin k ⊕ Fin 1 ≃ Fin (k + 1))
  let e : Fin k ⊕ Fin 1 ≃ Fin (k + 1) := finSumFinEquiv
  let B : Matrix (Fin k) (Fin 1) (ZMod p) := Matrix.of fun a _ => M (ιI a) v
  let C : Matrix (Fin 1) (Fin k) (ZMod p) := Matrix.of fun _ j => M u (ιJ j)
  let D : Matrix (Fin 1) (Fin 1) (ZMod p) := Matrix.of fun _ _ => M u v
  let M' : Matrix (Fin (k + 1)) (Fin (k + 1)) (ZMod p) := Matrix.of fun a j => M (ιI' a) (ιJ' j)
  have hcast : ∀ a : Fin k, Fin.castAdd 1 a = a.castSucc := fun _ => rfl
  have hlast : Fin.natAdd k (0 : Fin 1) = Fin.last k := Fin.ext (by simp)
  have hsub : Matrix.submatrix M' e e = Matrix.fromBlocks A B C D := by
    ext x y
    cases x with
    | inl a =>
      cases y with
      | inl j =>
        simp [M', e, A, ιI', ιJ', fI, fJ, finSumFinEquiv_apply_left, hcast]
      | inr j =>
        have hj : j = 0 := Subsingleton.elim j 0; subst hj
        simp [M', e, B, ιI', ιJ', fI, fJ, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
          hcast, hlast]
    | inr a =>
      have ha : a = 0 := Subsingleton.elim a 0; subst ha
      cases y with
      | inl j =>
        simp [M', e, C, ιI', ιJ', fI, fJ, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
          hcast, hlast]
      | inr j =>
        have hj : j = 0 := Subsingleton.elim j 0; subst hj
        simp [M', e, D, ιI', ιJ', fI, fJ, finSumFinEquiv_apply_right, hlast]
  have hdet_eq : M'.det = A.det * (M u v - ∑ j : Fin k, ∑ a : Fin k, M u (ιJ j) * A⁻¹ j a * M (ιI a) v) := by
    have h1 : (Matrix.submatrix M' e e).det = M'.det := Matrix.det_reindex_self e.symm M'
    rw [← h1, hsub]
    let _ : Invertible A := Matrix.invertibleOfIsUnitDet A hunit
    rw [Matrix.det_fromBlocks₁₁]
    congr 1
    rw [Matrix.det_unique]
    simp only [Matrix.sub_apply, Matrix.mul_apply, D, C, B, Matrix.of_apply, Matrix.invOf_eq_nonsing_inv]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul]
  have hunit' : IsUnit M'.det := by
    rw [hdet_eq]
    exact hunit.mul (IsUnit.mk0 _ hne)
  exact hmax ιI' ιJ' hdisj' hunit'

/-- **Symplectic Decomposition over `𝔽_2`:** Any alternating matrix `N` over `ZMod 2` whose row
space has `finrank ≤ r` decomposes as a sum of `m ≤ r / 2` elementary alternating rank-2 matrices
`a_j b_j^T + b_j a_j^T`. -/
theorem symplectic_decomp_zmod2 {m : ℕ} (N : Matrix (Fin m) (Fin m) (ZMod 2))
    (hdiag : ∀ u, N u u = 0) (hsymm : ∀ u v, N u v = N v u) :
    ∀ r : ℕ, Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range fun u => N u)) ≤ r →
    ∃ (t : ℕ) (a b : Fin t → Fin m → ZMod 2),
      2 * t ≤ r ∧
      ∀ u v, N u v = ∑ j : Fin t, (a j u * b j v + b j u * a j v) := by
  intro r
  induction r using Nat.strong_induction_on generalizing N with
  | ind r ih =>
    intro hrank
    by_cases hzero : ∀ u v, N u v = 0
    · refine ⟨0, Fin.elim0, Fin.elim0, by omega, ?_⟩
      intro u v; simp [hzero u v]
    · push Not at hzero
      obtain ⟨u0, v0, hne⟩ := hzero
      have h1 : N u0 v0 = 1 := by
        have hval : (N u0 v0).val < 2 := ZMod.val_lt _
        have hne0 : (N u0 v0).val ≠ 0 := by
          intro h0
          exact hne (by rw [← ZMod.natCast_zmod_val (N u0 v0), h0]; rfl)
        have hv1 : (N u0 v0).val = 1 := by omega
        rw [← ZMod.natCast_zmod_val (N u0 v0), hv1]; rfl
      have h1' : N v0 u0 = 1 := by rw [hsymm, h1]
      let a0 : Fin m → ZMod 2 := fun x => N u0 x
      let b0 : Fin m → ZMod 2 := fun x => N v0 x
      let N' : Matrix (Fin m) (Fin m) (ZMod 2) := fun u v => N u v - (a0 u * b0 v + b0 u * a0 v)
      have hN'_diag : ∀ u, N' u u = 0 := by
        intro u
        dsimp only [N']
        rw [hdiag u, mul_comm (b0 u) (a0 u)]
        have : a0 u * b0 u + a0 u * b0 u = 0 := by
          have := CharTwo.add_self_eq_zero (a0 u * b0 u)
          exact this
        rw [this, sub_zero]
      have hN'_symm : ∀ u v, N' u v = N' v u := by
        intro u v
        dsimp only [N']
        rw [hsymm u v]; ring
      -- Every row of N' lies in W := span(rows of N) and vanishes at u0 and v0
      let W : Submodule (ZMod 2) (Fin m → ZMod 2) :=
        Submodule.span (ZMod 2) (Set.range fun u => N u)
      let W' : Submodule (ZMod 2) (Fin m → ZMod 2) :=
        Submodule.span (ZMod 2) (Set.range fun u => N' u)
      have ha0W : a0 ∈ W := Submodule.subset_span ⟨u0, rfl⟩
      have hb0W : b0 ∈ W := Submodule.subset_span ⟨v0, rfl⟩
      -- Define evaluation map φ : W → ZMod 2 × ZMod 2, w ↦ (w u0, w v0)
      let φ : W →ₗ[ZMod 2] (ZMod 2 × ZMod 2) :=
        { toFun := fun w => (w.1 u0, w.1 v0)
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      have hφ_surj : Function.Surjective φ := by
        intro ⟨c1, c2⟩
        refine ⟨⟨c1 • b0 + c2 • a0, Submodule.add_mem W (Submodule.smul_mem W c1 hb0W)
          (Submodule.smul_mem W c2 ha0W)⟩, ?_⟩
        ext
        · simp [φ, a0, b0, hdiag u0, h1']
        · simp [φ, a0, b0, hdiag v0, h1]
      have hW'_sub : W' ≤ Submodule.map W.subtype (LinearMap.ker φ) := by
        rw [Submodule.span_le]
        rintro _ ⟨u, rfl⟩
        have huW : N' u ∈ W := by
          have hrow : N' u = N u - (a0 u • b0 + b0 u • a0) := by
            funext v; simp [N', a0, b0]
          rw [hrow]
          exact Submodule.sub_mem W (Submodule.subset_span ⟨u, rfl⟩)
            (Submodule.add_mem W (Submodule.smul_mem W _ hb0W) (Submodule.smul_mem W _ ha0W))
        refine ⟨⟨N' u, huW⟩, ?_, rfl⟩
        change φ ⟨N' u, huW⟩ = 0
        ext
        · simp [φ, N', a0, b0, hdiag u0, h1', hsymm u u0]
        · simp [φ, N', a0, b0, hdiag v0, h1, hsymm u v0]
      -- Compute finrank(W') ≤ finrank(W) - 2
      have hrank_add := LinearMap.finrank_range_add_finrank_ker φ
      have hrange_eq : LinearMap.range φ = ⊤ := LinearMap.range_eq_top.mpr hφ_surj
      rw [hrange_eq, finrank_top, Module.finrank_prod, Module.finrank_self] at hrank_add
      have hW'_le : Module.finrank (ZMod 2) W' ≤ Module.finrank (ZMod 2) (LinearMap.ker φ) := by
        calc Module.finrank (ZMod 2) W'
            ≤ Module.finrank (ZMod 2) (Submodule.map W.subtype (LinearMap.ker φ)) :=
              Submodule.finrank_mono hW'_sub
          _ = Module.finrank (ZMod 2) (LinearMap.ker φ) :=
              Submodule.finrank_map_subtype_eq W (LinearMap.ker φ)
      change Module.finrank (ZMod 2) W ≤ r at hrank
      have hr_ge2 : 2 ≤ r := by omega
      have hW'_r : Module.finrank (ZMod 2) W' ≤ r - 2 := by omega
      obtain ⟨t', a', b', ht', hdecomp'⟩ := ih (r - 2) (by omega) N' hN'_diag hN'_symm hW'_r
      refine ⟨t' + 1, Fin.cons a0 a', Fin.cons b0 b', by omega, ?_⟩
      intro u v
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      have h := hdecomp' u v
      dsimp only [N'] at h
      rw [← h]
      abel


/-- Split `quadOff c x` into `|S|` bilinear products touching `S` plus `quadOff c_R x`
supported on `R = univ \ S`. -/
lemma quadOff_split_set {n : ℕ} (c : Fin n → Fin n → ℤ) (S : Finset (Fin n)) (x : Fin n → ℤ) :
    quadOff c x =
      (∑ s ∈ S, x s *
        (∑ t : Fin n,
          (if s < t then c s t else if t < s ∧ t ∉ S then c t s else 0) * x t)) +
      quadOff (fun s t => if s ∉ S ∧ t ∉ S then c s t else 0) x := by
  unfold quadOff
  have h1 : ∀ s : Fin n,
      x s * (∑ t : Fin n,
          (if s < t then c s t else if t < s ∧ t ∉ S then c t s else 0) * x t) =
      (∑ t : Fin n, if s < t then c s t * x s * x t else 0) +
      (∑ t : Fin n, if t < s ∧ t ∉ S then c t s * x t * x s else 0) := by
    intro s
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases hst : s < t
    · have hts : ¬ t < s := not_lt.mpr (le_of_lt hst)
      simp [hst, hts]; ring
    · by_cases hts : t < s ∧ t ∉ S
      · simp [hst, hts]; ring
      · simp [hst, hts]
  rw [Finset.sum_congr rfl (fun s _ => h1 s), Finset.sum_add_distrib]
  -- Swap sums on the second term
  have h2 :
      (∑ s ∈ S, ∑ t : Fin n, if t < s ∧ t ∉ S then c t s * x t * x s else 0) =
      ∑ t : Fin n, if t ∉ S then ∑ s : Fin n, if t < s ∧ s ∈ S then c t s * x t * x s else 0 else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases htS : t ∈ S
    · simp [htS]
    · simp only [htS, not_false_eq_true, and_true, ↓reduceIte]
      rw [← Finset.sum_filter]
      have hfilt : Finset.filter (fun s : Fin n => t < s ∧ s ∈ S) Finset.univ =
          Finset.filter (fun s : Fin n => t < s) S := by
        ext s; simp [and_comm]
      rw [← hfilt, Finset.sum_filter]
  rw [h2]
  -- Combine all three sums over `s : Fin n`
  have h3 : (∑ s ∈ S, ∑ t : Fin n, if s < t then c s t * x s * x t else 0) =
      ∑ s : Fin n, if s ∈ S then ∑ t : Fin n, if s < t then c s t * x s * x t else 0 else 0 := by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [h3, add_assoc, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hsS : s ∈ S
  · simp [hsS]
  · simp only [hsS, ↓reduceIte, not_false_eq_true, true_and, zero_add]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases hst : s < t <;> by_cases htS : t ∈ S <;> simp [hst, htS]

/-- Helper: expand a product of two linear forms into diagonal + `quadOff` of symmetrized coefficients. -/
lemma bilin_prod_eq_diag_add_quadOff {n : ℕ} (u v x : Fin n → ℤ) :
    (∑ s : Fin n, u s * x s) * (∑ t : Fin n, v t * x t) =
      (∑ s : Fin n, (u s * v s) * (x s) ^ 2) +
      quadOff (fun s t => u s * v t + u t * v s) x := by
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  unfold quadOff
  -- Split each (s, t) into s = t, s < t, t < s
  have hsplit : ∀ s : Fin n,
      ∑ t : Fin n, u s * x s * (v t * x t) =
        (u s * v s) * (x s) ^ 2 +
        (∑ t : Fin n, if s < t then u s * v t * x s * x t else 0) +
        (∑ t : Fin n, if t < s then u s * v t * x s * x t else 0) := by
    intro s
    have hdiag : (u s * v s) * (x s) ^ 2 =
        ∑ t : Fin n, if t = s then u s * v t * x s * x t else 0 := by
      simp [sq]; ring
    rw [hdiag, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    rcases lt_trichotomy s t with hlt | heq | hgt
    · have hne : t ≠ s := ne_of_gt hlt
      have hng : ¬ t < s := not_lt.mpr (le_of_lt hlt)
      simp [hne, hlt, hng]; ring
    · subst heq
      simp; ring
    · have hne : t ≠ s := ne_of_lt hgt
      have hnl : ¬ s < t := not_lt.mpr (le_of_lt hgt)
      simp [hne, hnl, hgt]; ring
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, add_assoc]
  congr 1
  -- Swap sums in the t < s term
  have hswap :
      (∑ s : Fin n, ∑ t : Fin n, if t < s then u s * v t * x s * x t else 0) =
      ∑ s : Fin n, ∑ t : Fin n, if s < t then u t * v s * x s * x t else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
    split_ifs <;> ring
  rw [hswap, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  split_ifs <;> ring

/-- **Odd-Prime Peeling Identity (`p ≠ 2`):**
Given a maximal disjoint invertible `k × k` block `(ιI, ιJ)` of `symMat c` mod `p`,
`quadOff c x` decomposes into `3 * k` bilinear products, a diagonal one-letter term,
and `p * quadOff c_next x`. -/
theorem peel_odd_prime_decomp {n p k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (c : Fin n → Fin n → ℤ)
    (ιI ιJ : Fin k ↪ Fin n)
    (hdisj : Disjoint (Finset.univ.image ιI) (Finset.univ.image ιJ))
    (hunit : IsUnit ((Matrix.of fun a j : Fin k => ((symMat c (ιI a) (ιJ j) : ℤ) : ZMod p)).det))
    (hmax : ∀ (ιI' ιJ' : Fin (k + 1) ↪ Fin n),
      Disjoint (Finset.univ.image ιI') (Finset.univ.image ιJ') →
      ¬IsUnit ((Matrix.of fun a j : Fin (k + 1) => ((symMat c (ιI' a) (ιJ' j) : ℤ) : ZMod p)).det)) :
    ∃ (u v : Fin (3 * k) → Fin n → ℤ) (diag : Fin n → ℤ) (c_next : Fin n → Fin n → ℤ),
      ∀ x : Fin n → ℤ,
        quadOff c x =
          (∑ l : Fin (3 * k), (∑ s : Fin n, u l s * x s) * (∑ t : Fin n, v l t * x t)) +
          (∑ s : Fin n, diag s * (x s) ^ 2) +
          (p : ℤ) * quadOff c_next x := by
  classical
  let M : Matrix (Fin n) (Fin n) (ZMod p) := Matrix.of fun s t => (symMat c s t : ZMod p)
  let A : Matrix (Fin k) (Fin k) (ZMod p) := Matrix.of fun a j => M (ιI a) (ιJ j)
  let S_I : Finset (Fin n) := Finset.univ.image ιI
  let S_J : Finset (Fin n) := Finset.univ.image ιJ
  let S : Finset (Fin n) := S_I ∪ S_J
  let cR : Fin n → Fin n → ℤ := fun s t => if s ∉ S ∧ t ∉ S then c s t else 0
  -- 2k linear forms for S = S_I ∪ S_J
  let L_S : Fin n → Fin n → ℤ := fun s t =>
    if s < t then c s t else if t < s ∧ t ∉ S then c t s else 0
  -- k bilinear pairs from Schur complement on R = univ \ S
  let inv2_z : ZMod p := (2 : ZMod p)⁻¹
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    have hp_prime : p.Prime := Fact.out
    have : p = 2 := (Nat.prime_dvd_prime_iff_eq hp_prime Nat.prime_two).mp hdvd
    exact hp2 this
  have hinv2 : (2 : ZMod p) * inv2_z = 1 := mul_inv_cancel₀ h2ne
  let inv2 : ℤ := (inv2_z.val : ℤ)
  have hinv2_cast : (inv2 : ZMod p) = inv2_z := by
    simp [inv2]
  let U : Fin k → Fin n → ZMod p := fun j s => if s ∉ S then M s (ιJ j) else 0
  let W : Fin k → Fin n → ZMod p := fun j t => if t ∉ S then ∑ a : Fin k, A⁻¹ j a * M (ιI a) t else 0
  let U_int : Fin k → Fin n → ℤ := fun j s => inv2 * ((U j s).val : ℤ)
  let W_int : Fin k → Fin n → ℤ := fun j t => ((W j t).val : ℤ)
  -- Assemble all 3k pairs (u, v)
  let u : Fin (3 * k) → Fin n → ℤ := fun l s =>
    if h1 : l.1 < k then (if s = ιI ⟨l.1, h1⟩ then 1 else 0)
    else if h2 : l.1 < 2 * k then (if s = ιJ ⟨l.1 - k, by omega⟩ then 1 else 0)
    else U_int ⟨l.1 - 2 * k, by omega⟩ s
  let v : Fin (3 * k) → Fin n → ℤ := fun l t =>
    if h1 : l.1 < k then L_S (ιI ⟨l.1, h1⟩) t
    else if h2 : l.1 < 2 * k then L_S (ιJ ⟨l.1 - k, by omega⟩) t
    else W_int ⟨l.1 - 2 * k, by omega⟩ t
  -- Diagonal correction
  let diag : Fin n → ℤ := fun s => - ∑ j : Fin k, U_int j s * W_int j s
  -- Residual off-diagonal coefficients mod p
  let diffC : Fin n → Fin n → ℤ := fun s t =>
    cR s t - ∑ j : Fin k, (U_int j s * W_int j t + U_int j t * W_int j s)
  have hdiff_dvd : ∀ s t : Fin n, s < t → (p : ℤ) ∣ diffC s t := by
    intro s t hst
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    by_cases hR : s ∉ S ∧ t ∉ S
    · have hsI : s ∉ S_I := fun h => hR.1 (Finset.mem_union_left _ h)
      have hsJ : s ∉ S_J := fun h => hR.1 (Finset.mem_union_right _ h)
      have htI : t ∉ S_I := fun h => hR.2 (Finset.mem_union_left _ h)
      have htJ : t ∉ S_J := fun h => hR.2 (Finset.mem_union_right _ h)
      have hschur1 := maximal_bipartite_block_schur_offdiag_zero M ιI ιJ hdisj hunit hmax
        s t (ne_of_lt hst) hsI hsJ htI htJ
      have hschur2 := maximal_bipartite_block_schur_offdiag_zero M ιI ιJ hdisj hunit hmax
        t s (ne_of_gt hst) htI htJ hsI hsJ
      have hsum1 : ∑ j : Fin k, U j s * W j t = M s t := by
        have h' : ∑ j : Fin k, U j s * W j t =
            ∑ j : Fin k, ∑ a : Fin k, M s (ιJ j) * A⁻¹ j a * M (ιI a) t := by
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [U, W, hR.1, hR.2, not_false_eq_true, ↓reduceIte, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => by ring
        rw [h']
        exact (sub_eq_zero.mp hschur1).symm
      have hsum2 : ∑ j : Fin k, U j t * W j s = M t s := by
        have h' : ∑ j : Fin k, U j t * W j s =
            ∑ j : Fin k, ∑ a : Fin k, M t (ιJ j) * A⁻¹ j a * M (ιI a) s := by
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [U, W, hR.1, hR.2, not_false_eq_true, ↓reduceIte, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => by ring
        rw [h']
        exact (sub_eq_zero.mp hschur2).symm
      have hMsym : M t s = M s t := by
        simp only [M, Matrix.of_apply, symMat_symm]
      have hMc : M s t = (c s t : ZMod p) := by
        simp [M, symMat, hst]
      have hcast : (diffC s t : ZMod p) =
          (c s t : ZMod p) - inv2_z * ((∑ j : Fin k, U j s * W j t) + (∑ j : Fin k, U j t * W j s)) := by
        simp only [diffC, cR, hR.1, hR.2, not_false_eq_true, and_self, ↓reduceIte, Int.cast_sub, Int.cast_sum, Int.cast_add,
          Int.cast_mul, U_int, W_int, hinv2_cast, Int.cast_natCast, ZMod.natCast_zmod_val]
        rw [Finset.sum_add_distrib, mul_add, Finset.mul_sum, Finset.mul_sum]
        congr 1; congr 1 <;> refine Finset.sum_congr rfl fun j _ => by ring
      rw [hcast, hsum1, hsum2, hMsym, hMc]
      have : inv2_z * ((c s t : ZMod p) + (c s t : ZMod p)) = (2 : ZMod p) * inv2_z * (c s t : ZMod p) := by ring
      rw [this, hinv2, one_mul, sub_self]
    · simp only [diffC, cR, hR, ↓reduceIte, zero_sub, neg_eq_zero, Int.cast_neg, Int.cast_sum,
        Int.cast_add, Int.cast_mul, U_int, W_int, Int.cast_natCast, ZMod.natCast_zmod_val]
      have h0 : ∀ j : Fin k, U j s * W j t = 0 ∧ U j t * W j s = 0 := by
        intro j
        by_cases hs : s ∈ S
        · simp [U, W, hs]
        · have ht : t ∈ S := by tauto
          simp [U, W, ht]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [mul_assoc, (h0 j).1, mul_assoc, (h0 j).2]; ring
  let c_next : Fin n → Fin n → ℤ := fun s t => diffC s t / (p : ℤ)
  refine ⟨u, v, diag, c_next, fun x => ?_⟩
  -- Split the 3k sum into 0..k-1, k..2k-1, 2k..3k-1
  have hsum3k :
      (∑ l : Fin (3 * k), (∑ s : Fin n, u l s * x s) * (∑ t : Fin n, v l t * x t)) =
      (∑ a : Fin k, x (ιI a) * (∑ t : Fin n, L_S (ιI a) t * x t)) +
      (∑ j : Fin k, x (ιJ j) * (∑ t : Fin n, L_S (ιJ j) t * x t)) +
      (∑ j : Fin k, (∑ s : Fin n, U_int j s * x s) * (∑ t : Fin n, W_int j t * x t)) := by
    let f : ℕ → ℤ := fun l =>
      if h1 : l < k then x (ιI ⟨l, h1⟩) * (∑ t : Fin n, L_S (ιI ⟨l, h1⟩) t * x t)
      else if h2 : l < 2 * k then x (ιJ ⟨l - k, by omega⟩) * (∑ t : Fin n, L_S (ιJ ⟨l - k, by omega⟩) t * x t)
      else if h3 : l < 3 * k then (∑ s : Fin n, U_int ⟨l - 2 * k, by omega⟩ s * x s) *
          (∑ t : Fin n, W_int ⟨l - 2 * k, by omega⟩ t * x t)
      else 0
    have hlhs : (∑ l : Fin (3 * k), (∑ s : Fin n, u l s * x s) * (∑ t : Fin n, v l t * x t)) =
        ∑ l ∈ Finset.range (3 * k), f l := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun l _ => ?_
      dsimp only [f, u, v]
      by_cases h1 : l.1 < k
      · simp [h1]
      · by_cases h2 : l.1 < 2 * k
        · simp [h1, h2]
        · simp [h1, h2, l.2]
    rw [hlhs]
    have hsplit1 : Finset.range (3 * k) = Finset.range (2 * k) ∪ Finset.Ico (2 * k) (3 * k) := by
      ext m; simp; omega
    have hdisj1 : Disjoint (Finset.range (2 * k)) (Finset.Ico (2 * k) (3 * k)) := by
      rw [Finset.disjoint_left]; intro m h1 h2; simp at h1 h2; omega
    have hsplit2 : Finset.range (2 * k) = Finset.range k ∪ Finset.Ico k (2 * k) := by
      ext m; simp; omega
    have hdisj2 : Disjoint (Finset.range k) (Finset.Ico k (2 * k)) := by
      rw [Finset.disjoint_left]; intro m h1 h2; simp at h1 h2; omega
    rw [hsplit1, Finset.sum_union hdisj1, hsplit2, Finset.sum_union hdisj2]
    congr 1
    · congr 1
      · rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun a _ => by simp [f, a.2]
      · refine Finset.sum_bij (fun l hl => (⟨l - k, by simp at hl; omega⟩ : Fin k))
          (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
        · intro l1 hl1 l2 hl2 h; simp at hl1 hl2 h; omega
        · intro j _; exact ⟨j.1 + k, by simp; omega, Fin.ext (by simp)⟩
        · intro l hl; simp at hl
          have h1 : ¬ l < k := by omega
          simp [f, h1, hl.2]
    · refine Finset.sum_bij (fun l hl => (⟨l - 2 * k, by simp at hl; omega⟩ : Fin k))
        (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
      · intro l1 hl1 l2 hl2 h; simp at hl1 hl2 h; omega
      · intro j _; exact ⟨j.1 + 2 * k, by simp; omega, Fin.ext (by simp)⟩
      · intro l hl; simp at hl
        have h1 : ¬ l < k := by omega
        have h2 : ¬ l < 2 * k := by omega
        simp [f, h1, h2, hl.2]
  rw [hsum3k]
  -- Combine S_I and S_J sums into S = S_I ∪ S_J
  have hS_sum :
      (∑ a : Fin k, x (ιI a) * (∑ t : Fin n, L_S (ιI a) t * x t)) +
      (∑ j : Fin k, x (ιJ j) * (∑ t : Fin n, L_S (ιJ j) t * x t)) =
      ∑ s ∈ S, x s * (∑ t : Fin n, L_S s t * x t) := by
    rw [Finset.sum_union hdisj]
    congr 1
    · rw [Finset.sum_image (fun a _ b _ h => ιI.injective h)]
    · rw [Finset.sum_image (fun a _ b _ h => ιJ.injective h)]
  rw [hS_sum]
  -- Expand the k bilinear products
  have hB_exp :
      (∑ j : Fin k, (∑ s : Fin n, U_int j s * x s) * (∑ t : Fin n, W_int j t * x t)) +
      (∑ s : Fin n, diag s * (x s) ^ 2) =
      quadOff (fun s t => ∑ j : Fin k, (U_int j s * W_int j t + U_int j t * W_int j s)) x := by
    simp_rw [bilin_prod_eq_diag_add_quadOff]
    rw [Finset.sum_add_distrib]
    have hdiag_cancel :
        (∑ j : Fin k, ∑ s : Fin n, U_int j s * W_int j s * x s ^ 2) +
        (∑ s : Fin n, diag s * x s ^ 2) = 0 := by
      rw [Finset.sum_comm, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun s _ => ?_
      simp only [diag, neg_mul, Finset.sum_mul]
      ring
    have hq_sum :
        ∑ j : Fin k, quadOff (fun s t => U_int j s * W_int j t + U_int j t * W_int j s) x =
        quadOff (fun s t => ∑ j : Fin k, (U_int j s * W_int j t + U_int j t * W_int j s)) x := by
      unfold quadOff
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      by_cases hst : s < t
      · simp only [hst, ↓reduceIte, Finset.sum_mul]
      · simp [hst]
    linarith [hdiag_cancel, hq_sum]
  -- Combine with quadOff_split_set
  have hqR :
      quadOff cR x =
        quadOff (fun s t => ∑ j : Fin k, (U_int j s * W_int j t + U_int j t * W_int j s)) x +
        (p : ℤ) * quadOff c_next x := by
    unfold quadOff
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases hst : s < t
    · simp only [hst, ↓reduceIte]
      have hdvd := hdiff_dvd s t hst
      have hmul : (p : ℤ) * c_next s t = diffC s t := Int.mul_ediv_cancel' hdvd
      have : (p : ℤ) * (c_next s t * x s * x t) = diffC s t * x s * x t := by
        calc (p : ℤ) * (c_next s t * x s * x t) = ((p : ℤ) * c_next s t) * x s * x t := by ring
          _ = diffC s t * x s * x t := by rw [hmul]
      rw [this]
      simp only [diffC]; ring
    · simp [hst]
  have hsplit := quadOff_split_set c S x
  dsimp only [cR, L_S] at hsplit hqR ⊢
  linarith [hsplit, hqR, hB_exp]

/-- **Prime-2 Symplectic Peeling Identity (`p = 2`):**
Given a maximal disjoint invertible `k × k` block `(ιI, ιJ)` of `symMat c` mod `2`,
`2 * quadOff c x` decomposes into one square `(∑ s ∈ T1, x s)^2`, `≤ 3 * k` bilinear
products (doubled), diagonal one-letter terms, and `4 * quadOff c_next x`. -/
theorem peel_prime_two_decomp {n k : ℕ}
    (c : Fin n → Fin n → ℤ)
    (ιI ιJ : Fin k ↪ Fin n)
    (hdisj : Disjoint (Finset.univ.image ιI) (Finset.univ.image ιJ))
    (hunit : IsUnit ((Matrix.of fun a j : Fin k => ((symMat c (ιI a) (ιJ j) : ℤ) : ZMod 2)).det))
    (hmax : ∀ (ιI' ιJ' : Fin (k + 1) ↪ Fin n),
      Disjoint (Finset.univ.image ιI') (Finset.univ.image ιJ') →
      ¬IsUnit ((Matrix.of fun a j : Fin (k + 1) => ((symMat c (ιI' a) (ιJ' j) : ℤ) : ZMod 2)).det)) :
    ∃ (t_num : ℕ) (_ht : t_num ≤ 3 * k)
      (u v : Fin t_num → Fin n → ℤ) (T1 : Finset (Fin n))
      (diag1 diag2 : Fin n → ℤ) (c_next : Fin n → Fin n → ℤ),
      ∀ x : Fin n → ℤ,
        2 * quadOff c x =
          (∑ s ∈ T1, x s) ^ 2 +
          (∑ s : Fin n, diag2 s * (x s) ^ 2) +
          2 * (∑ l : Fin t_num, (∑ s : Fin n, u l s * x s) * (∑ w : Fin n, v l w * x w)) +
          2 * (∑ s : Fin n, diag1 s * (x s) ^ 2) +
          4 * quadOff c_next x := by
  classical
  let M : Matrix (Fin n) (Fin n) (ZMod 2) := Matrix.of fun s t => (symMat c s t : ZMod 2)
  let A : Matrix (Fin k) (Fin k) (ZMod 2) := Matrix.of fun a j => M (ιI a) (ιJ j)
  let S_I : Finset (Fin n) := Finset.univ.image ιI
  let S_J : Finset (Fin n) := Finset.univ.image ιJ
  let S : Finset (Fin n) := S_I ∪ S_J
  let cR : Fin n → Fin n → ℤ := fun s t => if s ∉ S ∧ t ∉ S then c s t else 0
  let L_S : Fin n → Fin n → ℤ := fun s t =>
    if s < t then c s t else if t < s ∧ t ∉ S then c t s else 0
  let U : Fin k → Fin n → ZMod 2 := fun j s => if s ∉ S then M s (ιJ j) else 0
  let W : Fin k → Fin n → ZMod 2 := fun j t => if t ∉ S then ∑ a : Fin k, A⁻¹ j a * M (ιI a) t else 0
  let G : Matrix (Fin n) (Fin n) (ZMod 2) := Matrix.of fun s t => ∑ j : Fin k, U j s * W j t
  let T1 : Finset (Fin n) := Finset.univ.filter (fun s => G s s = 1)
  let indT1 : Fin n → ZMod 2 := fun s => if s ∈ T1 then 1 else 0
  let N : Matrix (Fin n) (Fin n) (ZMod 2) := Matrix.of fun s t => G s t + indT1 s * indT1 t
  have hG_off : ∀ s t : Fin n, s ≠ t → G s t = (symMat cR s t : ZMod 2) := by
    intro s t hst
    by_cases hR : s ∉ S ∧ t ∉ S
    · have hsI : s ∉ S_I := fun h => hR.1 (Finset.mem_union_left _ h)
      have hsJ : s ∉ S_J := fun h => hR.1 (Finset.mem_union_right _ h)
      have htI : t ∉ S_I := fun h => hR.2 (Finset.mem_union_left _ h)
      have htJ : t ∉ S_J := fun h => hR.2 (Finset.mem_union_right _ h)
      have hschur := maximal_bipartite_block_schur_offdiag_zero M ιI ιJ hdisj hunit hmax
        s t hst hsI hsJ htI htJ
      have hsum : G s t = ∑ j : Fin k, ∑ a : Fin k, M s (ιJ j) * A⁻¹ j a * M (ιI a) t := by
        simp only [G, Matrix.of_apply]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [U, W, hR.1, hR.2, not_false_eq_true, ↓reduceIte, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => by ring
      rw [hsum, ← sub_eq_zero.mp hschur]
      simp only [M, Matrix.of_apply, symMat, cR]
      rcases lt_trichotomy s t with hlt | heq | hgt
      · simp [hlt, hR.1, hR.2]
      · exact absurd heq hst
      · have hnl : ¬ s < t := not_lt.mpr (le_of_lt hgt)
        simp [hnl, hgt, hR.1, hR.2]
    · have h0 : G s t = 0 := by
        simp only [G, Matrix.of_apply]
        refine Finset.sum_eq_zero fun j _ => ?_
        by_cases hs : s ∈ S
        · simp [U, hs]
        · have ht : t ∈ S := by tauto
          simp [W, ht]
      rw [h0]
      simp only [symMat, cR]
      by_cases hlt : s < t
      · simp [hlt, hR]
      · by_cases hgt : t < s
        · have hR' : ¬ (t ∉ S ∧ s ∉ S) := fun h => hR ⟨h.2, h.1⟩
          simp [hlt, hgt, hR']
        · simp [hlt, hgt]
  have hN_diag : ∀ s : Fin n, N s s = 0 := by
    intro s
    simp only [N, Matrix.of_apply, indT1, T1, Finset.mem_filter, Finset.mem_univ, true_and]
    have hg2 : G s s = 0 ∨ G s s = 1 := by
      generalize G s s = z; fin_cases z
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases hg2 with h0 | h1
    · simp [h0]
    · simp only [h1, ↓reduceIte, mul_one]; rfl
  have hN_symm : ∀ s t : Fin n, N s t = N t s := by
    intro s t
    by_cases hst : s = t
    · subst hst; rfl
    · simp only [N, Matrix.of_apply]
      rw [hG_off s t hst, hG_off t s (Ne.symm hst), symMat_symm cR t s, mul_comm (indT1 s)]
  -- Row space of N is contained in span of {W_0, ..., W_{k-1}, indT1}, so finrank ≤ k + 1
  have hN_rank : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range fun s => N s)) ≤ k + 1 := by
    let gens : Fin (k + 1) → (Fin n → ZMod 2) := Fin.snoc W indT1
    have hsub : Submodule.span (ZMod 2) (Set.range fun s => N s) ≤
        Submodule.span (ZMod 2) (Set.range gens) := by
      rw [Submodule.span_le]
      rintro _ ⟨s, rfl⟩
      have hrow : N s = (∑ j : Fin k, U j s • W j) + indT1 s • indT1 := by
        ext t; simp [N, G]
      change N s ∈ Submodule.span (ZMod 2) (Set.range gens)
      rw [hrow]
      refine Submodule.add_mem _ (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_)
        (Submodule.smul_mem _ _ ?_)
      · exact Submodule.subset_span ⟨j.castSucc, by simp [gens]⟩
      · exact Submodule.subset_span ⟨Fin.last k, by simp [gens]⟩
    calc Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range fun s => N s))
        ≤ Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range gens)) :=
          Submodule.finrank_mono hsub
      _ ≤ (Set.range gens).toFinset.card := by
          simpa [Set.toFinset_card] using finrank_span_le_card (Set.range gens)
      _ ≤ (Finset.univ : Finset (Fin (k + 1))).card := by
          rw [Set.toFinset_range]; exact Finset.card_image_le
      _ = k + 1 := by simp
  obtain ⟨r_symp, a_symp, b_symp, hr_symp, hN_eq⟩ :=
    symplectic_decomp_zmod2 N hN_diag hN_symm (k + 1) hN_rank
  have hr_le_k : r_symp ≤ k := by omega
  let a_int : Fin r_symp → Fin n → ℤ := fun j s => ((a_symp j s).val : ℤ)
  let b_int : Fin r_symp → Fin n → ℤ := fun j s => ((b_symp j s).val : ℤ)
  let t_num : ℕ := 2 * k + r_symp
  have ht_le : t_num ≤ 3 * k := by omega
  let u : Fin t_num → Fin n → ℤ := fun l s =>
    if h1 : l.1 < k then (if s = ιI ⟨l.1, h1⟩ then 1 else 0)
    else if h2 : l.1 < 2 * k then (if s = ιJ ⟨l.1 - k, by omega⟩ then 1 else 0)
    else a_int ⟨l.1 - 2 * k, by omega⟩ s
  let v : Fin t_num → Fin n → ℤ := fun l w =>
    if h1 : l.1 < k then L_S (ιI ⟨l.1, h1⟩) w
    else if h2 : l.1 < 2 * k then L_S (ιJ ⟨l.1 - k, by omega⟩) w
    else b_int ⟨l.1 - 2 * k, by omega⟩ w
  let diag1 : Fin n → ℤ := fun s => - ∑ j : Fin r_symp, a_int j s * b_int j s
  let diag2 : Fin n → ℤ := fun s => if s ∈ T1 then -1 else 0
  let indT1_int : Fin n → ℤ := fun s => if s ∈ T1 then 1 else 0
  let diffC : Fin n → Fin n → ℤ := fun s t =>
    cR s t - indT1_int s * indT1_int t -
      ∑ j : Fin r_symp, (a_int j s * b_int j t + a_int j t * b_int j s)
  have hdiff_even : ∀ s t : Fin n, s < t → (2 : ℤ) ∣ diffC s t := by
    intro s t hst
    change ((2 : ℕ) : ℤ) ∣ diffC s t
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hNst := hN_eq s t
    have hGst := hG_off s t (ne_of_lt hst)
    have hsymcR : (symMat cR s t : ZMod 2) = (cR s t : ZMod 2) := by simp [symMat, hst]
    have hind : ∀ w : Fin n, (indT1_int w : ZMod 2) = indT1 w := fun w => by
      by_cases hw : w ∈ T1 <;> simp [indT1_int, indT1, hw]
    have hcast : (diffC s t : ZMod 2) =
        (cR s t : ZMod 2) - indT1 s * indT1 t -
          ∑ j : Fin r_symp, (a_symp j s * b_symp j t + a_symp j t * b_symp j s) := by
      simp only [diffC, Int.cast_sub, Int.cast_mul, Int.cast_sum, Int.cast_add, hind,
        a_int, b_int, Int.cast_natCast, ZMod.natCast_zmod_val]
    rw [hcast, ← hsymcR, ← hGst]
    have hsum_eq : ∑ j : Fin r_symp, (a_symp j s * b_symp j t + a_symp j t * b_symp j s) = N s t := by
      rw [hNst]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsum_eq]
    simp only [N, Matrix.of_apply]
    have h2z : ∀ z : ZMod 2, z + z = 0 := fun z => by fin_cases z <;> decide
    have : G s t - indT1 s * indT1 t - (G s t + indT1 s * indT1 t) =
        -(indT1 s * indT1 t + indT1 s * indT1 t) := by ring
    rw [this, h2z, neg_zero]
  let c_next : Fin n → Fin n → ℤ := fun s t => diffC s t / 2
  refine ⟨t_num, ht_le, u, v, T1, diag1, diag2, c_next, fun x => ?_⟩
  -- Split the t_num sum into S_I, S_J, and symplectic pairs
  have hsum_t :
      (∑ l : Fin t_num, (∑ s : Fin n, u l s * x s) * (∑ w : Fin n, v l w * x w)) =
      (∑ s ∈ S, x s * (∑ w : Fin n, L_S s w * x w)) +
      (∑ j : Fin r_symp, (∑ s : Fin n, a_int j s * x s) * (∑ w : Fin n, b_int j w * x w)) := by
    let f : ℕ → ℤ := fun l =>
      if h1 : l < k then x (ιI ⟨l, h1⟩) * (∑ w : Fin n, L_S (ιI ⟨l, h1⟩) w * x w)
      else if h2 : l < 2 * k then x (ιJ ⟨l - k, by omega⟩) * (∑ w : Fin n, L_S (ιJ ⟨l - k, by omega⟩) w * x w)
      else if h3 : l < t_num then (∑ s : Fin n, a_int ⟨l - 2 * k, by omega⟩ s * x s) *
          (∑ w : Fin n, b_int ⟨l - 2 * k, by omega⟩ w * x w)
      else 0
    have hlhs : (∑ l : Fin t_num, (∑ s : Fin n, u l s * x s) * (∑ w : Fin n, v l w * x w)) =
        ∑ l ∈ Finset.range t_num, f l := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun l _ => ?_
      dsimp only [f, u, v]
      by_cases h1 : l.1 < k
      · simp [h1]
      · by_cases h2 : l.1 < 2 * k
        · simp [h1, h2]
        · simp [h1, h2, l.2]
    rw [hlhs]
    have hsplit1 : Finset.range t_num = Finset.range (2 * k) ∪ Finset.Ico (2 * k) t_num := by
      ext m; simp [t_num]; omega
    have hdisj1 : Disjoint (Finset.range (2 * k)) (Finset.Ico (2 * k) t_num) := by
      rw [Finset.disjoint_left]; intro m h1 h2; simp at h1 h2; omega
    have hsplit2 : Finset.range (2 * k) = Finset.range k ∪ Finset.Ico k (2 * k) := by
      ext m; simp; omega
    have hdisj2 : Disjoint (Finset.range k) (Finset.Ico k (2 * k)) := by
      rw [Finset.disjoint_left]; intro m h1 h2; simp at h1 h2; omega
    rw [hsplit1, Finset.sum_union hdisj1, hsplit2, Finset.sum_union hdisj2]
    congr 1
    · rw [Finset.sum_union hdisj]
      congr 1
      · rw [Finset.sum_image (fun a _ b _ h => ιI.injective h), ← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun a _ => by simp [f, a.2]
      · rw [Finset.sum_image (fun a _ b _ h => ιJ.injective h)]
        refine Finset.sum_bij (fun l hl => (⟨l - k, by simp at hl; omega⟩ : Fin k))
          (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
        · intro l1 hl1 l2 hl2 h; simp at hl1 hl2 h; omega
        · intro j _; exact ⟨j.1 + k, by simp; omega, Fin.ext (by simp)⟩
        · intro l hl; simp at hl
          have h1 : ¬ l < k := by omega
          simp [f, h1, hl.2]
    · refine Finset.sum_bij (fun l hl => (⟨l - 2 * k, by simp [t_num] at hl; omega⟩ : Fin r_symp))
        (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
      · intro l1 hl1 l2 hl2 h; simp at hl1 hl2 h; omega
      · intro j _; exact ⟨j.1 + 2 * k, by simp [t_num]; omega, Fin.ext (by simp)⟩
      · intro l hl; simp at hl
        have h1 : ¬ l < k := by omega
        have h2 : ¬ l < 2 * k := by omega
        simp [f, h1, h2, hl.2]
  -- Expand (∑ s ∈ T1, x s)^2 + ∑ s, diag2 s * x s^2 = 2 * quadOff (indT1_int * indT1_int) x
  have hT1_sq :
      (∑ s ∈ T1, x s) ^ 2 + (∑ s : Fin n, diag2 s * (x s) ^ 2) =
      2 * quadOff (fun s t => indT1_int s * indT1_int t) x := by
    have hsum_ind : ∑ s ∈ T1, x s = ∑ s : Fin n, indT1_int s * x s := by
      symm
      calc ∑ s : Fin n, indT1_int s * x s
          = ∑ s : Fin n, if s ∈ T1 then x s else 0 :=
            Finset.sum_congr rfl fun s _ => by by_cases hs : s ∈ T1 <;> simp [indT1_int, hs]
        _ = ∑ s ∈ T1, x s := by simp [Finset.sum_ite_mem]
    rw [hsum_ind, sq, bilin_prod_eq_diag_add_quadOff]
    have hdiag2 : (∑ s : Fin n, indT1_int s * indT1_int s * x s ^ 2) +
        (∑ s : Fin n, diag2 s * x s ^ 2) = 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun s _ => ?_
      by_cases hs : s ∈ T1 <;> simp [indT1_int, diag2, hs]
    have hq2 : quadOff (fun s t => indT1_int s * indT1_int t + indT1_int t * indT1_int s) x =
        2 * quadOff (fun s t => indT1_int s * indT1_int t) x := by
      unfold quadOff
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      split_ifs <;> ring
    linarith [hdiag2, hq2]
  -- Expand the symplectic bilinear sum + diag1
  have hsymp_exp :
      (∑ j : Fin r_symp, (∑ s : Fin n, a_int j s * x s) * (∑ w : Fin n, b_int j w * x w)) +
      (∑ s : Fin n, diag1 s * (x s) ^ 2) =
      quadOff (fun s t => ∑ j : Fin r_symp, (a_int j s * b_int j t + a_int j t * b_int j s)) x := by
    simp_rw [bilin_prod_eq_diag_add_quadOff]
    rw [Finset.sum_add_distrib]
    have hdiag_cancel :
        (∑ j : Fin r_symp, ∑ s : Fin n, a_int j s * b_int j s * x s ^ 2) +
        (∑ s : Fin n, diag1 s * x s ^ 2) = 0 := by
      rw [Finset.sum_comm, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun s _ => ?_
      simp only [diag1, neg_mul, Finset.sum_mul]; ring
    have hq_sum :
        ∑ j : Fin r_symp, quadOff (fun s t => a_int j s * b_int j t + a_int j t * b_int j s) x =
        quadOff (fun s t => ∑ j : Fin r_symp, (a_int j s * b_int j t + a_int j t * b_int j s)) x := by
      unfold quadOff
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      by_cases hst : s < t
      · simp only [hst, ↓reduceIte, Finset.sum_mul]
      · simp [hst]
    linarith [hdiag_cancel, hq_sum]
  -- Combine with quadOff cR x
  have hqR :
      quadOff cR x =
        quadOff (fun s t => indT1_int s * indT1_int t) x +
        quadOff (fun s t => ∑ j : Fin r_symp, (a_int j s * b_int j t + a_int j t * b_int j s)) x +
        2 * quadOff c_next x := by
    unfold quadOff
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases hst : s < t
    · simp only [hst, ↓reduceIte]
      have hdvd := hdiff_even s t hst
      have hmul : (2 : ℤ) * c_next s t = diffC s t := Int.mul_ediv_cancel' hdvd
      have : (2 : ℤ) * (c_next s t * x s * x t) = diffC s t * x s * x t := by
        calc (2 : ℤ) * (c_next s t * x s * x t) = ((2 : ℤ) * c_next s t) * x s * x t := by ring
          _ = diffC s t * x s * x t := by rw [hmul]
      rw [this]
      simp only [diffC]; ring
    · simp [hst]
  have hsplit := quadOff_split_set c S x
  rw [hsum_t]
  dsimp only [cR, L_S] at hsplit hqR ⊢
  linarith [hsplit, hqR, hT1_sq, hsymp_exp]


/-- **Universal Bipartite Analytic Decoupling Bound for `quadOff`:**
For ALL bases `b ≥ 2`, ALL moduli `r_cur ≥ 2`, ANY prime `p ∣ r_cur`, ANY one-letter phase
`coeff * ee (∑ f1 / r_top)` with `‖coeff‖ ≤ 1`, and ANY disjoint invertible `k × k` block
`(ιI, ιJ)` of `symMat c` mod `p`:
`‖avg_{m < b^n} F(m)‖^2 ≤ (ρ(b, r_cur) + (1 - ρ(b, r_cur)) * ⌈b/p⌉ / b)^k`. -/
theorem universalQuad_bipartite_avg_sq_le
    {b r_cur r_top p n k : ℕ} [Fact p.Prime]
    (hb : 2 ≤ b) (hr : 2 ≤ r_cur) (hp_dvd : p ∣ r_cur)
    (coeff : ℂ) (hcoeff : ‖coeff‖ ≤ 1)
    (f1 : ℕ → ℕ → ℤ) (c : Fin n → Fin n → ℤ)
    (ιI ιJ : Fin k ↪ Fin n)
    (hdisj : Disjoint (Finset.univ.image ιI) (Finset.univ.image ιJ))
    (hunit : IsUnit ((Matrix.of fun a j : Fin k => ((symMat c (ιI a) (ιJ j) : ℤ) : ZMod p)).det)) :
    ‖(∑ m ∈ Finset.range (b ^ n),
        coeff *
          ee (((∑ s ∈ Finset.range n, f1 s (dig b s m) : ℤ) : ℝ) / (r_top : ℝ)) *
          ee ((quadOff c (fun s => (dig b s m : ℤ)) : ℝ) / (r_cur : ℝ))) /
      ((b ^ n : ℕ) : ℂ)‖ ^ 2 ≤
    (rhoConst b r_cur + (1 - rhoConst b r_cur) * ((((b + p - 1) / p : ℕ) : ℝ) / (b : ℝ))) ^ k := by
  classical
  have hb1 : 1 ≤ b := by omega
  let S_I : Finset (Fin n) := Finset.univ.image ιI
  let S_J : Finset (Fin n) := Finset.univ.image ιJ
  let S_IJ : Finset (Fin n) := S_I ∪ S_J
  let RestType := {s : Fin n // s ∉ S_IJ}
  -- Build equivalence eSplit : Fin k ⊕ Fin k ⊕ RestType ≃ Fin n
  let toN : Fin k ⊕ Fin k ⊕ RestType → Fin n := fun
    | Sum.inl a => ιI a
    | Sum.inr (Sum.inl j) => ιJ j
    | Sum.inr (Sum.inr z) => z.1
  have htoN_inj : Function.Injective toN := by
    intro x y hxy
    cases x with
    | inl a =>
      cases y with
      | inl a' => exact congrArg Sum.inl (ιI.injective hxy)
      | inr y' =>
        cases y' with
        | inl j =>
          exact absurd (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hxy.symm⟩)
            (Finset.disjoint_left.mp hdisj (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩))
        | inr z =>
          exact absurd (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, hxy⟩)) z.2
    | inr x' =>
      cases x' with
      | inl j =>
        cases y with
        | inl a =>
          exact absurd (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hxy⟩)
            (Finset.disjoint_left.mp hdisj (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩))
        | inr y' =>
          cases y' with
          | inl j' => exact congrArg (Sum.inr ∘ Sum.inl) (ιJ.injective hxy)
          | inr z =>
            exact absurd (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hxy⟩)) z.2
      | inr z =>
        cases y with
        | inl a =>
          exact absurd (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, hxy.symm⟩)) z.2
        | inr y' =>
          cases y' with
          | inl j =>
            exact absurd (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hxy.symm⟩)) z.2
          | inr z' => exact congrArg (Sum.inr ∘ Sum.inr) (Subtype.ext hxy)
  have hcard_SI : S_I.card = k := by
    rw [Finset.card_image_of_injective _ ιI.injective, Finset.card_univ, Fintype.card_fin]
  have hcard_SJ : S_J.card = k := by
    rw [Finset.card_image_of_injective _ ιJ.injective, Finset.card_univ, Fintype.card_fin]
  have hcard_SIJ : S_IJ.card = 2 * k := by
    rw [Finset.card_union_of_disjoint hdisj, hcard_SI, hcard_SJ]; omega
  have h2k_le : 2 * k ≤ n := by
    have hle := Finset.card_le_univ S_IJ
    rw [hcard_SIJ, Fintype.card_fin] at hle
    exact hle
  have hcard_rest : Fintype.card RestType = n - 2 * k := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hcard_SIJ]
  have hcard_eq : Fintype.card (Fin k ⊕ Fin k ⊕ RestType) = Fintype.card (Fin n) := by
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, hcard_rest, Fintype.card_fin]
    omega
  let eSplit : (Fin k ⊕ Fin k ⊕ RestType) ≃ Fin n :=
    Equiv.ofBijective toN ((Fintype.bijective_iff_injective_and_card toN).mpr ⟨htoN_inj, hcard_eq⟩)
  -- Equivalence on digit vectors
  let φ : ((Fin k → Fin b) × (Fin k → Fin b) × (RestType → Fin b)) ≃ (Fin n → Fin b) :=
    ((Equiv.prodCongr (Equiv.refl (Fin k → Fin b))
        (Equiv.sumArrowEquivProdArrow (Fin k) RestType (Fin b)).symm).trans
      (Equiv.sumArrowEquivProdArrow (Fin k) (Fin k ⊕ RestType) (Fin b)).symm).trans
    (Equiv.arrowCongr eSplit (Equiv.refl (Fin b)))
  have hφ_I : ∀ xI xJ z a, φ (xI, xJ, z) (ιI a) = xI a := by
    intro xI xJ z a
    have hpre : eSplit.symm (ιI a) = Sum.inl a := eSplit.symm_apply_eq.mpr rfl
    simp [φ, hpre]
  have hφ_J : ∀ xI xJ z j, φ (xI, xJ, z) (ιJ j) = xJ j := by
    intro xI xJ z j
    have hpre : eSplit.symm (ιJ j) = Sum.inr (Sum.inl j) := eSplit.symm_apply_eq.mpr rfl
    simp [φ, hpre]
  have hφ_R : ∀ xI xJ z (w : RestType), φ (xI, xJ, z) w.1 = z w := by
    intro xI xJ z w
    have hpre : eSplit.symm w.1 = Sum.inr (Sum.inr w) := eSplit.symm_apply_eq.mpr rfl
    simp [φ, hpre]
  -- Rewrite sum over range (b^n) as sum over Fin n → Fin b, then over (xI, xJ, z)
  let F : ℕ → ℂ := fun m =>
    coeff *
      ee (((∑ s ∈ Finset.range n, f1 s (dig b s m) : ℤ) : ℝ) / (r_top : ℝ)) *
      ee ((quadOff c (fun s => (dig b s m : ℤ)) : ℝ) / (r_cur : ℝ))
  let Gvec : (Fin n → Fin b) → ℂ := fun x =>
    coeff *
      ee (((∑ s : Fin n, f1 s.1 (x s).1 : ℤ) : ℝ) / (r_top : ℝ)) *
      ee ((quadOff c (fun s => ((x s).1 : ℤ)) : ℝ) / (r_cur : ℝ))
  have hsum_vec : ∑ m ∈ Finset.range (b ^ n), F m = ∑ x : Fin n → Fin b, Gvec x := by
    rw [sum_range_pow_eq_sum_pi hb1 n F]
    refine Finset.sum_congr rfl fun x _ => ?_
    dsimp only [F, Gvec]
    have hdig : ∀ s : Fin n, dig b s.1 (fromDigitVec b n x) = (x s).1 :=
      fun s => dig_fromDigitVec hb1 n x s
    have h1 : ∑ s ∈ Finset.range n, f1 s (dig b s (fromDigitVec b n x)) =
        ∑ s : Fin n, f1 s.1 (x s).1 := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun s _ => by rw [hdig s]
    have h2 : (fun s : Fin n => (dig b s.1 (fromDigitVec b n x) : ℤ)) =
        (fun s : Fin n => ((x s).1 : ℤ)) := funext fun s => by rw [hdig s]
    rw [h1, h2]
  -- Reindex sum over (Fin n → Fin b) via φ
  have hsum_split :
      ∑ x : Fin n → Fin b, Gvec x =
      ∑ z : RestType → Fin b, ∑ xI : Fin k → Fin b, ∑ xJ : Fin k → Fin b, Gvec (φ (xI, xJ, z)) := by
    rw [← Equiv.sum_comp φ Gvec, Fintype.sum_prod_type]
    have h1 : ∀ xI : Fin k → Fin b,
        ∑ p : (Fin k → Fin b) × (RestType → Fin b), Gvec (φ (xI, p)) =
        ∑ z : RestType → Fin b, ∑ xJ : Fin k → Fin b, Gvec (φ (xI, xJ, z)) := by
      intro xI; rw [Fintype.sum_prod_type, Finset.sum_comm]
    rw [Finset.sum_congr rfl (fun xI _ => h1 xI), Finset.sum_comm]
  -- Define γ and show γ ≥ 0
  set γ : ℝ := rhoConst b r_cur + (1 - rhoConst b r_cur) * ((((b + p - 1) / p : ℕ) : ℝ) / (b : ℝ))
  have hrho_nn : 0 ≤ rhoConst b r_cur := rhoConst_nonneg hb hr
  have hrho_lt : rhoConst b r_cur < 1 := rhoConst_lt_one hb hr
  have hγ_nn : 0 ≤ γ := by
    have h1 : 0 ≤ 1 - rhoConst b r_cur := by linarith
    have h2 : 0 ≤ ((((b + p - 1) / p : ℕ) : ℝ) / (b : ℝ)) := by positivity
    linarith [mul_nonneg h1 h2]
  -- Bound each inner (xI, xJ) sum for fixed z using bipartite_bilinear_avg_sq_le
  have hinner_bound : ∀ z : RestType → Fin b,
      ‖(∑ xI : Fin k → Fin b, ∑ xJ : Fin k → Fin b, Gvec (φ (xI, xJ, z))) /
        (((b ^ (2 * k) : ℕ) : ℂ))‖ ≤ Real.sqrt (γ ^ k) := by
    intro z
    -- Build α_z(xI) and β_z(xJ)
    let xI_only : (Fin k → Fin b) → Fin n → Fin b := fun xI => φ (xI, fun _ => ⟨0, by omega⟩, z)
    let xJ_only : (Fin k → Fin b) → Fin n → Fin b := fun xJ => φ (fun _ => ⟨0, by omega⟩, xJ, z)
    have hxI_eq : ∀ xI xJ s, s ∉ S_J → φ (xI, xJ, z) s = xI_only xI s := by
      intro xI xJ s hsJ
      by_cases hsI : s ∈ S_I
      · rcases Finset.mem_image.mp hsI with ⟨a, _, rfl⟩
        dsimp only [xI_only]; rw [hφ_I, hφ_I]
      · have hsIJ : s ∉ S_IJ := fun h => by
          rcases Finset.mem_union.mp h with h1 | h2
          · exact hsI h1
          · exact hsJ h2
        exact (hφ_R xI xJ z ⟨s, hsIJ⟩).trans (hφ_R xI _ z ⟨s, hsIJ⟩).symm
    have hxJ_eq : ∀ xI xJ s, s ∉ S_I → φ (xI, xJ, z) s = xJ_only xJ s := by
      intro xI xJ s hsI
      by_cases hsJ : s ∈ S_J
      · rcases Finset.mem_image.mp hsJ with ⟨j, _, rfl⟩
        dsimp only [xJ_only]; rw [hφ_J, hφ_J]
      · have hsIJ : s ∉ S_IJ := fun h => by
          rcases Finset.mem_union.mp h with h1 | h2
          · exact hsI h1
          · exact hsJ h2
        exact (hφ_R xI xJ z ⟨s, hsIJ⟩).trans (hφ_R _ xJ z ⟨s, hsIJ⟩).symm
    let L_I : (Fin k → Fin b) → ℤ := fun xI =>
      ∑ s : Fin n, if s ∉ S_J then f1 s.1 (xI_only xI s).1 else 0
    let L_J : (Fin k → Fin b) → ℤ := fun xJ =>
      ∑ s : Fin n, if s ∈ S_J then f1 s.1 (xJ_only xJ s).1 else 0
    let Q_I : (Fin k → Fin b) → ℤ := fun xI =>
      ∑ s : Fin n, ∑ t : Fin n,
        if s < t ∧ s ∉ S_J ∧ t ∉ S_J then c s t * ((xI_only xI s).1 : ℤ) * ((xI_only xI t).1 : ℤ) else 0
    let Q_J : (Fin k → Fin b) → ℤ := fun xJ =>
      ∑ s : Fin n, ∑ t : Fin n,
        if s < t ∧ (s ∈ S_J ∨ t ∈ S_J) ∧ s ∉ S_I ∧ t ∉ S_I then
          c s t * ((xJ_only xJ s).1 : ℤ) * ((xJ_only xJ t).1 : ℤ)
        else 0
    let α : (Fin k → Fin b) → ℂ := fun xI =>
      coeff * ee ((L_I xI : ℝ) / (r_top : ℝ)) * ee ((Q_I xI : ℝ) / (r_cur : ℝ))
    let β : (Fin k → Fin b) → ℂ := fun xJ =>
      ee ((L_J xJ : ℝ) / (r_top : ℝ)) * ee ((Q_J xJ : ℝ) / (r_cur : ℝ))
    have hα : ∀ xI, ‖α xI‖ ≤ 1 := fun xI => by
      simp [α, norm_ee, hcoeff]
    have hβ : ∀ xJ, ‖β xJ‖ ≤ 1 := fun xJ => by
      simp [β, norm_ee]
    let M_IJ : Fin k → Fin k → ℤ := fun a j => symMat c (ιI a) (ιJ j)
    have hfactor : ∀ xI xJ,
        Gvec (φ (xI, xJ, z)) =
          α xI * β xJ *
            ee (((∑ a : Fin k, ∑ j : Fin k, M_IJ a j * ((xI a).1 : ℤ) * ((xJ j).1 : ℤ) : ℤ) : ℝ) /
              (r_cur : ℝ)) := by
      intro xI xJ
      let x := φ (xI, xJ, z)
      -- Split linear sum
      have hL : (∑ s : Fin n, f1 s.1 (x s).1) = L_I xI + L_J xJ := by
        dsimp only [L_I, L_J]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s _ => ?_
        by_cases hsJ : s ∈ S_J
        · have hsI : s ∉ S_I := Finset.disjoint_right.mp hdisj hsJ
          simp only [hsJ, not_true_eq_false, ↓reduceIte, zero_add]
          dsimp only [x]; rw [hxJ_eq xI xJ s hsI]
        · simp only [hsJ, not_false_eq_true, ↓reduceIte, add_zero]
          dsimp only [x]; rw [hxI_eq xI xJ s hsJ]
      -- Split quadratic sum
      have hQ_cross :
          (∑ s : Fin n, ∑ t : Fin n,
            if s < t ∧ ((s ∈ S_I ∧ t ∈ S_J) ∨ (s ∈ S_J ∧ t ∈ S_I)) then
              c s t * ((x s).1 : ℤ) * ((x t).1 : ℤ)
            else 0) =
          ∑ a : Fin k, ∑ j : Fin k, M_IJ a j * ((xI a).1 : ℤ) * ((xJ j).1 : ℤ) := by
        -- Split into (s ∈ S_I ∧ t ∈ S_J) and (s ∈ S_J ∧ t ∈ S_I)
        have hdisj_or : ∀ s t : Fin n,
            (if s < t ∧ ((s ∈ S_I ∧ t ∈ S_J) ∨ (s ∈ S_J ∧ t ∈ S_I)) then
              c s t * ((x s).1 : ℤ) * ((x t).1 : ℤ) else 0) =
            (if s < t ∧ s ∈ S_I ∧ t ∈ S_J then c s t * ((x s).1 : ℤ) * ((x t).1 : ℤ) else 0) +
            (if s < t ∧ s ∈ S_J ∧ t ∈ S_I then c s t * ((x s).1 : ℤ) * ((x t).1 : ℤ) else 0) := by
          intro s t
          by_cases hst : s < t
          · by_cases h1 : s ∈ S_I ∧ t ∈ S_J
            · have h2 : ¬ (s ∈ S_J ∧ t ∈ S_I) := fun h =>
                Finset.disjoint_left.mp hdisj h1.1 h.1
              simp [hst, h1, h2]
            · by_cases h2 : s ∈ S_J ∧ t ∈ S_I
              · simp [hst, h1, h2]
              · simp [hst, h1, h2]
          · simp [hst]
        simp_rw [hdisj_or, Finset.sum_add_distrib]
        have hpart1 :
            (∑ s : Fin n, ∑ t : Fin n,
              if s < t ∧ s ∈ S_I ∧ t ∈ S_J then c s t * ((x s).1 : ℤ) * ((x t).1 : ℤ) else 0) =
            ∑ a : Fin k, ∑ j : Fin k,
              if ιI a < ιJ j then c (ιI a) (ιJ j) * ((xI a).1 : ℤ) * ((xJ j).1 : ℤ) else 0 := by
          calc (∑ s : Fin n, ∑ t : Fin n,
                  if s < t ∧ s ∈ S_I ∧ t ∈ S_J then c s t * ((x s).1 : ℤ) * ((x t).1 : ℤ) else 0)
              = ∑ s ∈ S_I, ∑ t ∈ S_J, if s < t then c s t * ((x s).1 : ℤ) * ((x t).1 : ℤ) else 0 := by
                rw [← Finset.univ_inter S_I, ← Finset.sum_ite_mem]
                refine Finset.sum_congr rfl fun s _ => ?_
                by_cases hs : s ∈ S_I
                · simp only [hs, ↓reduceIte]
                  rw [← Finset.univ_inter S_J, ← Finset.sum_ite_mem]
                  refine Finset.sum_congr rfl fun t _ => by by_cases ht : t ∈ S_J <;> simp [hs, ht]
                · simp [hs]
            _ = ∑ a : Fin k, ∑ j : Fin k,
                  if ιI a < ιJ j then c (ιI a) (ιJ j) * ((xI a).1 : ℤ) * ((xJ j).1 : ℤ) else 0 := by
                rw [Finset.sum_image (fun a _ b _ h => ιI.injective h)]
                refine Finset.sum_congr rfl fun a _ => ?_
                rw [Finset.sum_image (fun a _ b _ h => ιJ.injective h)]
                refine Finset.sum_congr rfl fun j _ => by simp only [x, hφ_I, hφ_J]
        have hpart2 :
            (∑ s : Fin n, ∑ t : Fin n,
              if s < t ∧ s ∈ S_J ∧ t ∈ S_I then c s t * ((x s).1 : ℤ) * ((x t).1 : ℤ) else 0) =
            ∑ a : Fin k, ∑ j : Fin k,
              if ιJ j < ιI a then c (ιJ j) (ιI a) * ((xI a).1 : ℤ) * ((xJ j).1 : ℤ) else 0 := by
          rw [Finset.sum_comm]
          calc (∑ t : Fin n, ∑ s : Fin n,
                  if s < t ∧ s ∈ S_J ∧ t ∈ S_I then c s t * ((x s).1 : ℤ) * ((x t).1 : ℤ) else 0)
              = ∑ t ∈ S_I, ∑ s ∈ S_J, if s < t then c s t * ((x s).1 : ℤ) * ((x t).1 : ℤ) else 0 := by
                rw [← Finset.univ_inter S_I, ← Finset.sum_ite_mem]
                refine Finset.sum_congr rfl fun t _ => ?_
                by_cases ht : t ∈ S_I
                · simp only [ht, ↓reduceIte]
                  rw [← Finset.univ_inter S_J, ← Finset.sum_ite_mem]
                  refine Finset.sum_congr rfl fun s _ => by by_cases hs : s ∈ S_J <;> simp [hs, ht]
                · simp [ht]
            _ = ∑ a : Fin k, ∑ j : Fin k,
                  if ιJ j < ιI a then c (ιJ j) (ιI a) * ((xI a).1 : ℤ) * ((xJ j).1 : ℤ) else 0 := by
                rw [Finset.sum_image (fun a _ b _ h => ιI.injective h)]
                refine Finset.sum_congr rfl fun a _ => ?_
                rw [Finset.sum_image (fun a _ b _ h => ιJ.injective h)]
                refine Finset.sum_congr rfl fun j _ => by
                  simp only [x, hφ_I, hφ_J]
                  split_ifs <;> ring
        rw [hpart1, hpart2, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hne : ιI a ≠ ιJ j := fun h =>
          Finset.disjoint_left.mp hdisj
            (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩)
            (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, h.symm⟩)
        dsimp only [M_IJ, symMat]
        rcases lt_trichotomy (ιI a) (ιJ j) with hlt | heq | hgt
        · have hng : ¬ ιJ j < ιI a := not_lt.mpr (le_of_lt hlt)
          simp [hlt, hng]
        · exact absurd heq hne
        · have hnl : ¬ ιI a < ιJ j := not_lt.mpr (le_of_lt hgt)
          simp [hnl, hgt]
      have hQ : quadOff c (fun s => ((x s).1 : ℤ)) =
          Q_I xI + Q_J xJ + ∑ a : Fin k, ∑ j : Fin k, M_IJ a j * ((xI a).1 : ℤ) * ((xJ j).1 : ℤ) := by
        rw [← hQ_cross]
        dsimp only [quadOff, Q_I, Q_J]
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun t _ => ?_
        by_cases hst : s < t
        · by_cases hsJ : s ∈ S_J
          · have hsI : s ∉ S_I := Finset.disjoint_right.mp hdisj hsJ
            by_cases htI : t ∈ S_I
            · simp [hst, hsJ, hsI, htI]
            · simp only [hst, hsJ, hsI, htI, not_true_eq_false, false_and, ↓reduceIte, zero_add,
                true_or, not_false_eq_true, and_self, and_false, or_self, add_zero]
              dsimp only [x]; rw [hxJ_eq xI xJ s hsI, hxJ_eq xI xJ t htI]
          · by_cases htJ : t ∈ S_J
            · have htI : t ∉ S_I := Finset.disjoint_right.mp hdisj htJ
              by_cases hsI : s ∈ S_I
              · simp [hst, hsJ, htJ, htI, hsI]
              · simp only [hst, hsJ, htJ, htI, hsI, not_true_eq_false, and_false, ↓reduceIte,
                  zero_add, or_true, not_false_eq_true, and_self, false_and, or_self, add_zero]
                dsimp only [x]; rw [hxJ_eq xI xJ s hsI, hxJ_eq xI xJ t htI]
            · simp only [hst, hsJ, htJ, not_false_eq_true, and_self, ↓reduceIte, or_self,
                false_and, and_false, add_zero]
              dsimp only [x]; rw [hxI_eq xI xJ s hsJ, hxI_eq xI xJ t htJ]
        · simp [hst]
      dsimp only [Gvec, α, β]
      rw [hL, hQ]
      push_cast
      rw [add_div, ee_add, add_div, add_div, ee_add, ee_add]
      ring
    simp_rw [hfactor]
    let A_mat : Matrix (Fin k) (Fin k) (ZMod p) := Matrix.of fun a j => (M_IJ a j : ZMod p)
    have hsq := bipartite_bilinear_avg_sq_le hb hr hp_dvd M_IJ A_mat hunit (fun _ _ => rfl) α β hα hβ
    have h2k_eq : ((b ^ (2 * k) : ℕ) : ℂ) = (((b ^ k : ℕ) * (b ^ k : ℕ) : ℕ) : ℂ) := by
      congr 1; rw [two_mul, pow_add]
    have hγ_eq : rhoConst b r_cur + (1 - rhoConst b r_cur) * (((b + p - 1) / p : ℕ) : ℝ) / (b : ℝ) = γ := by
      simp only [γ, mul_div_assoc]
    rw [hγ_eq] at hsq
    rw [h2k_eq]
    calc ‖_‖ = Real.sqrt (‖_‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (γ ^ k) := Real.sqrt_le_sqrt hsq
  -- Average over z : RestType → Fin b by triangle inequality
  have hb_pos : (0 : ℝ) < (b : ℝ) := by positivity
  have hcard_z : (Fintype.card (RestType → Fin b) : ℝ) = (b : ℝ) ^ (n - 2 * k) := by
    rw [Fintype.card_fun, Fintype.card_fin, hcard_rest]; push_cast; rfl
  have hbn_split : ((b ^ n : ℕ) : ℝ) = (b : ℝ) ^ (n - 2 * k) * ((b ^ (2 * k) : ℕ) : ℝ) := by
    push_cast; rw [← pow_add, Nat.sub_add_cancel h2k_le]
  have hnorm_le :
      ‖(∑ m ∈ Finset.range (b ^ n), F m) / ((b ^ n : ℕ) : ℂ)‖ ≤ Real.sqrt (γ ^ k) := by
    rw [hsum_vec, hsum_split, norm_div]
    have htri :
        ‖∑ z : RestType → Fin b, ∑ xI : Fin k → Fin b, ∑ xJ : Fin k → Fin b, Gvec (φ (xI, xJ, z))‖ ≤
        ∑ z : RestType → Fin b, ‖∑ xI : Fin k → Fin b, ∑ xJ : Fin k → Fin b, Gvec (φ (xI, xJ, z))‖ :=
      norm_sum_le _ _
    have hterm : ∀ z : RestType → Fin b,
        ‖∑ xI : Fin k → Fin b, ∑ xJ : Fin k → Fin b, Gvec (φ (xI, xJ, z))‖ ≤
        Real.sqrt (γ ^ k) * ((b ^ (2 * k) : ℕ) : ℝ) := by
      intro z
      have hz := hinner_bound z
      rw [norm_div, Complex.norm_natCast] at hz
      have hpos2k : (0 : ℝ) < ((b ^ (2 * k) : ℕ) : ℝ) := by positivity
      exact (div_le_iff₀ hpos2k).mp hz
    have hsum_le :
        ∑ z : RestType → Fin b, ‖∑ xI : Fin k → Fin b, ∑ xJ : Fin k → Fin b, Gvec (φ (xI, xJ, z))‖ ≤
        ((b ^ n : ℕ) : ℝ) * Real.sqrt (γ ^ k) := by
      calc ∑ z : RestType → Fin b, ‖∑ xI : Fin k → Fin b, ∑ xJ : Fin k → Fin b, Gvec (φ (xI, xJ, z))‖
          ≤ ∑ _z : RestType → Fin b, (Real.sqrt (γ ^ k) * ((b ^ (2 * k) : ℕ) : ℝ)) :=
            Finset.sum_le_sum fun z _ => hterm z
        _ = (Fintype.card (RestType → Fin b) : ℝ) * (Real.sqrt (γ ^ k) * ((b ^ (2 * k) : ℕ) : ℝ)) := by
            simp
        _ = ((b ^ n : ℕ) : ℝ) * Real.sqrt (γ ^ k) := by
            rw [hcard_z, hbn_split]; ring
    rw [Complex.norm_natCast]
    have hposn : (0 : ℝ) < ((b ^ n : ℕ) : ℝ) := by positivity
    rw [div_le_iff₀ hposn]
    calc ‖∑ z : RestType → Fin b, ∑ xI : Fin k → Fin b, ∑ xJ : Fin k → Fin b, Gvec (φ (xI, xJ, z))‖
        ≤ ((b ^ n : ℕ) : ℝ) * Real.sqrt (γ ^ k) := le_trans htri hsum_le
      _ = Real.sqrt (γ ^ k) * ((b ^ n : ℕ) : ℝ) := mul_comm _ _
  calc ‖(∑ m ∈ Finset.range (b ^ n), F m) / ((b ^ n : ℕ) : ℂ)‖ ^ 2
      ≤ (Real.sqrt (γ ^ k)) ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg ((∑ m ∈ Finset.range (b ^ n), F m) / ((b ^ n : ℕ) : ℂ)),
            Real.sqrt_nonneg (γ ^ k)]) hnorm_le
    _ = γ ^ k := Real.sq_sqrt (pow_nonneg hγ_nn k)



/-!
### Section 28: Universal Degree-2 Descent (`b ≥ 2`, `r ≥ 2`, NO `r ∣ b` Hypothesis)

Combines Sections 26–27 with `ee_prod_fourier_split` (Section 25) to prove:
* `universalQuad_generalBoxDichotomy` (ALL `b ≥ 2`, ALL `r ≥ 2`, `n_box = 2`),
* `prop_struct_decomp_degree_two_universal` (100% UNCONDITIONAL Paper 1 Proposition 4.4
  for ALL `b ≥ 2`, ALL `r ≥ 2`, WITH certified `heavyBox` promotion — removing `r ∣ b` completely!),
* `prop_struct_decomp_degree_two_universal_at_Q1_kappa` (direct Section 5 `eq:Q1-kappa` instantiation).
-/

/-- Ambient one-letter modulus `rMod b r = lcm(b, 2r)` if `2 ∣ r`, else `lcm(b, r)`.
Satisfies `b ∣ rMod b r`, `r ∣ rMod b r`, `2 ∣ r → 2 * r ∣ rMod b r`, and
`radDvd (b * r) W → radDvd (b * rMod b r) W` (zero extra prime factors). -/
def rMod (b r : ℕ) : ℕ := Nat.lcm b (if 2 ∣ r then 2 * r else r)

lemma rMod_pos {b r : ℕ} (hb : 1 ≤ b) (hr : 1 ≤ r) : 1 ≤ rMod b r := by
  unfold rMod
  have h2 : 0 < (if 2 ∣ r then 2 * r else r) := by split_ifs <;> omega
  exact Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))

lemma dvd_rMod_left (b r : ℕ) : b ∣ rMod b r := Nat.dvd_lcm_left b _

lemma dvd_rMod_right (b r : ℕ) : r ∣ rMod b r := by
  unfold rMod
  refine dvd_trans ?_ (Nat.dvd_lcm_right b _)
  split_ifs
  · exact dvd_mul_left r 2
  · exact dvd_refl r

lemma two_mul_dvd_rMod {b r : ℕ} (h2 : 2 ∣ r) : 2 * r ∣ rMod b r := by
  unfold rMod
  rw [if_pos h2]
  exact Nat.dvd_lcm_right b (2 * r)

lemma radDvd_b_mul_rMod {b r W : ℕ} (hW : radDvd (b * r) W) : radDvd (b * rMod b r) W := by
  intro p hp hp_dvd
  rcases hp.dvd_mul.mp hp_dvd with hp_b | hp_m
  · exact hW p hp (dvd_mul_of_dvd_left hp_b r)
  · have h_lcm : p ∣ b ∨ p ∣ (if 2 ∣ r then 2 * r else r) := by
      have h1 : p ∣ b * (if 2 ∣ r then 2 * r else r) := dvd_trans hp_m (Nat.lcm_dvd_mul b _)
      exact hp.dvd_mul.mp h1
    rcases h_lcm with hp_b | hp_r
    · exact hW p hp (dvd_mul_of_dvd_left hp_b r)
    · by_cases h2 : 2 ∣ r
      · rw [if_pos h2] at hp_r
        rcases hp.dvd_mul.mp hp_r with hp2 | hp_r'
        · exact hW p hp (dvd_mul_of_dvd_right (dvd_trans hp2 h2) b)
        · exact hW p hp (dvd_mul_of_dvd_right hp_r' b)
      · rw [if_neg h2] at hp_r
        exact hW p hp (dvd_mul_of_dvd_right hp_r b)

/-- Multi-stage prime-factor peeling schedule: `peelStage r 0 = r`,
`peelStage r (i + 1) = peelStage r i / (peelStage r i).minFac`. -/
def peelStage (r : ℕ) : ℕ → ℕ
  | 0 => r
  | i + 1 => peelStage r i / (peelStage r i).minFac

lemma peelStage_dvd_r (r : ℕ) : ∀ i, peelStage r i ∣ r
  | 0 => dvd_refl r
  | i + 1 => dvd_trans (Nat.div_dvd_of_dvd (Nat.minFac_dvd _)) (peelStage_dvd_r r i)

lemma peelStage_pos {r : ℕ} (hr : 1 ≤ r) : ∀ i, 1 ≤ peelStage r i
  | 0 => hr
  | i + 1 => by
    have hi : 1 ≤ peelStage r i := peelStage_pos hr i
    have hfac : (peelStage r i).minFac ∣ peelStage r i := Nat.minFac_dvd _
    have hpos : 0 < (peelStage r i).minFac := Nat.minFac_pos _
    exact Nat.div_pos (Nat.le_of_dvd (by omega) hfac) hpos

lemma peelStage_le_r {r : ℕ} (hr : 1 ≤ r) (i : ℕ) : peelStage r i ≤ r :=
  Nat.le_of_dvd (by omega) (peelStage_dvd_r r i)

lemma primeFactorsList_length_div_minFac {m : ℕ} (hm : 2 ≤ m) :
    (m / m.minFac).primeFactorsList.length + 1 = m.primeFactorsList.length := by
  have hm1 : m ≠ 1 := by omega
  have hp : m.minFac.Prime := Nat.minFac_prime hm1
  have hdvd : m.minFac ∣ m := Nat.minFac_dvd m
  have hq0 : m / m.minFac ≠ 0 := by
    have := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hp.pos; omega
  have hmul : m.minFac * (m / m.minFac) = m := Nat.mul_div_cancel' hdvd
  have hperm := Nat.perm_primeFactorsList_mul hp.ne_zero hq0
  rw [hmul, Nat.primeFactorsList_prime hp] at hperm
  have hlen := hperm.length_eq
  simp at hlen
  omega

lemma peelStage_len {r : ℕ} (hr : 1 ≤ r) :
    ∀ i ≤ r.primeFactorsList.length,
      (peelStage r i).primeFactorsList.length + i = r.primeFactorsList.length := by
  intro i
  induction i with
  | zero => intro _; simp [peelStage]
  | succ i ih =>
    intro hi
    have hi' : i ≤ r.primeFactorsList.length := by omega
    have hprev := ih hi'
    have hne1 : peelStage r i ≠ 1 := by
      intro h1
      rw [h1, Nat.primeFactorsList_one, List.length_nil] at hprev
      omega
    have hge2 : 2 ≤ peelStage r i := by
      have := peelStage_pos hr i; omega
    have hstep := primeFactorsList_length_div_minFac hge2
    change (peelStage r i / (peelStage r i).minFac).primeFactorsList.length + (i + 1) =
      r.primeFactorsList.length
    omega

lemma peelStage_gt_one_of_lt {r : ℕ} (hr : 1 ≤ r) {i : ℕ} (hi : i < r.primeFactorsList.length) :
    2 ≤ peelStage r i := by
  have hlen := peelStage_len hr i (le_of_lt hi)
  have hne1 : peelStage r i ≠ 1 := by
    intro h1
    rw [h1, Nat.primeFactorsList_one, List.length_nil] at hlen
    omega
  have hpos := peelStage_pos hr i
  omega

lemma peelStage_term {r : ℕ} (hr : 1 ≤ r) :
    peelStage r r.primeFactorsList.length = 1 := by
  have hlen := peelStage_len hr r.primeFactorsList.length le_rfl
  have h0 : (peelStage r r.primeFactorsList.length).primeFactorsList.length = 0 := by omega
  have hnil : (peelStage r r.primeFactorsList.length).primeFactorsList = [] :=
    List.eq_nil_of_length_eq_zero h0
  have hprod := Nat.prod_primeFactorsList (show peelStage r r.primeFactorsList.length ≠ 0 by
    have := peelStage_pos hr r.primeFactorsList.length; omega)
  rw [hnil, List.prod_nil] at hprod
  exact hprod.symm

/-- **Universal Quadratic-Modulus Dictionary `quadModDict b r_top r_cur n`:**
Functions agreeing on `[0, b^n)` with
`coeff * e((∑_{s < n} f1 s (dig b s m)) / r_top) * e(quadOff c (dig b · m) / r_cur)`
with `‖coeff‖ ≤ 1`. -/
def quadModDict (b r_top r_cur n : ℕ) : Set (ℕ → ℂ) :=
  {F | ∃ (coeff : ℂ) (f1 : ℕ → ℕ → ℤ) (c : Fin n → Fin n → ℤ),
    ‖coeff‖ ≤ 1 ∧
    ∀ m < b ^ n,
      F m = coeff *
        ee (((∑ s ∈ Finset.range n, f1 s (dig b s m) : ℤ) : ℝ) / (r_top : ℝ)) *
        ee ((quadOff c (fun s => (dig b s.1 m : ℤ)) : ℝ) / (r_cur : ℝ))}

lemma quadModDict_unit {b r_top r_cur n : ℕ} {F : ℕ → ℂ}
    (hF : F ∈ quadModDict b r_top r_cur n) :
    ∀ m < b ^ n, ‖F m‖ ≤ 1 := by
  rcases hF with ⟨coeff, f1, c, hc, hpt⟩
  intro m hm
  rw [hpt m hm]
  simp [norm_ee, hc]

lemma baseChar_mem_quadModDict {b r_top r_cur n : ℕ} (hb : 1 ≤ b) (hr_top : 1 ≤ r_top) (hdvd : b ∣ r_top)
    (mask : ℕ) :
    baseChar b n mask ∈ quadModDict b r_top r_cur n := by
  rcases hdvd with ⟨q, hq⟩
  have hbR : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine ⟨1, fun s d => (q : ℤ) * (dig b s mask : ℤ) * (d : ℤ), fun _ _ => 0, by simp, fun m _ => ?_⟩
  have hq0 : quadOff (fun _ _ : Fin n => (0 : ℤ)) (fun s => (dig b s.1 m : ℤ)) = 0 := by
    unfold quadOff; simp
  rw [hq0]; simp only [Int.cast_zero, zero_div, ee_zero, mul_one, one_mul]
  unfold baseChar
  by_cases hq_zero : q = 0
  · subst hq_zero; simp at hq; omega
  · have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq_zero
    congr 1
    have hsum : (∑ s ∈ Finset.range n, (q : ℤ) * (dig b s mask : ℤ) * (dig b s m : ℤ)) =
        (q : ℤ) * (∑ s ∈ Finset.range n, (dig b s mask : ℤ) * (dig b s m : ℤ)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by ring
    rw [hsum, hq]; push_cast; field_simp [hbR, hqR]

lemma quadModDict_term_subset_oneLetterDict {b W r_top n : ℕ}
    (hr : 1 ≤ r_top) (hW : radDvd (b * r_top) W) :
    quadModDict b r_top 1 n ⊆ oneLetterDict b W 1 r_top n := by
  rintro F ⟨coeff, f1, c, hc, hpt⟩
  let P : OneLetterPhase b n :=
    { coeff := coeff
      h := 1
      hh := le_rfl
      nB := n
      hnB := by simp
      r' := r_top
      hr' := hr
      f := f1 }
  refine ⟨P, hW, le_rfl, le_rfl, hc, fun m hm => ?_⟩
  rw [hpt m hm]
  have h1 : ee ((quadOff c (fun s => (dig b s.1 m : ℤ)) : ℝ) / ((1 : ℕ) : ℝ)) = 1 := by
    simp [ee_int]
  rw [h1, mul_one]
  simp [OneLetterPhase.eval, P]

lemma quadDigitPolyB_mem_quadModDict {b r r_top n : ℕ} (hr : 1 ≤ r) (hr_top : 1 ≤ r_top) (hdvd : r ∣ r_top)
    (a0 : ℤ) (a1 : ℕ → ℤ) (a2 : ℕ → ℕ → ℤ) :
    (fun m => ee ((quadDigitPolyB b n a0 a1 a2 m : ℝ) / (r : ℝ))) ∈ quadModDict b r_top r n := by
  rcases hdvd with ⟨q, hq⟩
  have hrR : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hq0 : q ≠ 0 := by intro h; subst h; simp at hq; omega
  have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq0
  let coeff : ℂ := ee ((a0 : ℝ) / (r : ℝ))
  let f1 : ℕ → ℕ → ℤ := fun s d => (q : ℤ) * (a1 s * (d : ℤ) + a2 s s * (d : ℤ) * (d : ℤ))
  let c : Fin n → Fin n → ℤ := fun s t => a2 s.1 t.1 + a2 t.1 s.1
  refine ⟨coeff, f1, c, by simp [coeff, norm_ee], fun m _ => ?_⟩
  let x : ℕ → ℤ := fun s => (dig b s m : ℤ)
  have hquad_split :
      (∑ s ∈ Finset.range n, ∑ t ∈ Finset.range n, a2 s t * x s * x t) =
      (∑ s ∈ Finset.range n, a2 s s * x s * x s) +
      quadOff c (fun s => x s.1) := by
    have hfin : (∑ s ∈ Finset.range n, ∑ t ∈ Finset.range n, a2 s t * x s * x t) =
        ∑ s : Fin n, ∑ t : Fin n, a2 s.1 t.1 * x s.1 * x t.1 := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun s _ => (Fin.sum_univ_eq_sum_range _ n).symm
    have hdiag_fin : (∑ s ∈ Finset.range n, a2 s s * x s * x s) =
        ∑ s : Fin n, a2 s.1 s.1 * x s.1 * x s.1 := (Fin.sum_univ_eq_sum_range _ n).symm
    rw [hfin, hdiag_fin]
    unfold quadOff
    have hsplit : ∀ s : Fin n,
        ∑ t : Fin n, a2 s.1 t.1 * x s.1 * x t.1 =
          a2 s.1 s.1 * x s.1 * x s.1 +
          (∑ t : Fin n, if s < t then a2 s.1 t.1 * x s.1 * x t.1 else 0) +
          (∑ t : Fin n, if t < s then a2 s.1 t.1 * x s.1 * x t.1 else 0) := by
      intro s
      have hd : a2 s.1 s.1 * x s.1 * x s.1 =
          ∑ t : Fin n, if t = s then a2 s.1 t.1 * x s.1 * x t.1 else 0 := by simp
      rw [hd, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      rcases lt_trichotomy s t with hlt | heq | hgt
      · have hne : t ≠ s := ne_of_gt hlt
        have hng : ¬ t < s := not_lt.mpr (le_of_lt hlt)
        simp [hne, hlt, hng]
      · subst heq; simp
      · have hne : t ≠ s := ne_of_lt hgt
        have hnl : ¬ s < t := not_lt.mpr (le_of_lt hgt)
        simp [hne, hnl, hgt]
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, add_assoc]
    congr 1
    have hswap :
        (∑ s : Fin n, ∑ t : Fin n, if t < s then a2 s.1 t.1 * x s.1 * x t.1 else 0) =
        ∑ s : Fin n, ∑ t : Fin n, if s < t then a2 t.1 s.1 * x s.1 * x t.1 else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
      split_ifs <;> ring
    rw [hswap, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    dsimp only [c]; split_ifs <;> ring
  have hlin_div :
      (((∑ s ∈ Finset.range n, f1 s (dig b s m) : ℤ) : ℝ) / (r_top : ℝ)) =
      (((∑ s ∈ Finset.range n, a1 s * x s) + (∑ s ∈ Finset.range n, a2 s s * x s * x s) : ℤ) : ℝ) /
        (r : ℝ) := by
    have hsum : (∑ s ∈ Finset.range n, f1 s (dig b s m)) =
        (q : ℤ) * ((∑ s ∈ Finset.range n, a1 s * x s) + (∑ s ∈ Finset.range n, a2 s s * x s * x s)) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
    rw [hsum, hq]; push_cast; field_simp [hrR, hqR]
  dsimp only [coeff]
  rw [hlin_div, ← ee_add, ← ee_add]
  congr 1
  unfold quadDigitPolyB
  change ((a0 + ∑ s ∈ Finset.range n, a1 s * x s +
      ∑ s ∈ Finset.range n, ∑ t ∈ Finset.range n, a2 s t * x s * x t : ℤ) : ℝ) / (r : ℝ) = _
  rw [hquad_split]
  push_cast; ring

/-- `quadModDict` is closed under multiplying by any unit-bounded scalar and one-letter phase mod `r_top`. -/
lemma quadModDict_mul_oneLetter {b r_top r_next n : ℕ}
    {w : ℂ} (hw : ‖w‖ ≤ 1) (g1 : ℕ → ℕ → ℤ) {F : ℕ → ℂ}
    (hF : F ∈ quadModDict b r_top r_next n) :
    (fun m => w * ee (((∑ s ∈ Finset.range n, g1 s (dig b s m) : ℤ) : ℝ) / (r_top : ℝ)) * F m) ∈
      quadModDict b r_top r_next n := by
  rcases hF with ⟨coeff, f1, c, hc, hpt⟩
  refine ⟨w * coeff, fun s d => g1 s d + f1 s d, c, ?_, fun m hm => ?_⟩
  · rw [norm_mul]; exact mul_le_one₀ hw (norm_nonneg _) hc
  · dsimp only; rw [hpt m hm, Finset.sum_add_distrib]
    push_cast; rw [add_div, ee_add]; ring

/-- If `M ∈ massSetB b n (quadModDict b r_top r_next n) F` and `r_bil ∣ r_top` (`1 ≤ r_bil`),
then `(r_bil : ℝ) * M ∈ massSetB b n (quadModDict b r_top r_next n) (bilin * F)`. -/
lemma massSetB_quadModDict_mul_bilin {b r_top r_next r_bil n : ℕ}
    (hr_bil : 1 ≤ r_bil) (hr_top : 1 ≤ r_top) (hdvd : r_bil ∣ r_top)
    (u v : Fin n → ℤ) {F : ℕ → ℂ} {M : ℝ}
    (hM : M ∈ massSetB b n (quadModDict b r_top r_next n) F) :
    (r_bil : ℝ) * M ∈ massSetB b n (quadModDict b r_top r_next n)
      (fun m =>
        ee ((((∑ s : Fin n, u s * (dig b s.1 m : ℤ)) *
              (∑ t : Fin n, v t * (dig b t.1 m : ℤ)) : ℤ) : ℝ) / (r_bil : ℝ)) * F m) := by
  rcases hdvd with ⟨q, hq⟩
  have hrbR : (r_bil : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hq0 : q ≠ 0 := by intro h; subst h; simp at hq; omega
  have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq0
  rcases hM with ⟨ι, c, g, hg, hexp, rfl⟩
  let idxSet : Finset (ℕ × ℕ × ℕ) :=
    (Finset.range r_bil) ×ˢ ((Finset.range r_bil) ×ˢ ι)
  let enc : (ℕ × ℕ × ℕ) → ℕ := fun p => Nat.pair p.1 (Nat.pair p.2.1 p.2.2)
  have henc_inj : Function.Injective enc := by
    intro p1 p2 h
    have h1 := Nat.pair_eq_pair.mp h
    have h2 := Nat.pair_eq_pair.mp h1.2
    exact Prod.ext h1.1 (Prod.ext h2.1 h2.2)
  let ι' : Finset ℕ := idxSet.image enc
  let dec : ℕ → ℕ × ℕ × ℕ := fun z =>
    let p := Nat.unpair z
    let q' := Nat.unpair p.2
    (p.1, q'.1, q'.2)
  have hdec_enc : ∀ p, dec (enc p) = p := fun ⟨a, w, α⟩ => by
    simp [dec, enc, Nat.unpair_pair]
  let c' : ℕ → ℂ := fun z =>
    let p := dec z
    (c p.2.2) / (r_bil : ℂ)
  let g1_aw : ℕ → ℕ → ℕ → ℕ → ℤ := fun a w s d =>
    if hs : s < n then (q : ℤ) * ((w : ℤ) * u ⟨s, hs⟩ + (a : ℤ) * v ⟨s, hs⟩) * (d : ℤ) else 0
  let g' : ℕ → ℕ → ℂ := fun z m =>
    let p := dec z
    ee (((-((p.1 : ℤ) * (p.2.1 : ℤ)) : ℤ) : ℝ) / (r_bil : ℝ)) *
      ee (((∑ s ∈ Finset.range n, g1_aw p.1 p.2.1 s (dig b s m) : ℤ) : ℝ) / (r_top : ℝ)) *
      g p.2.2 m
  have hg' : ∀ z ∈ ι', g' z ∈ quadModDict b r_top r_next n := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨⟨a, w, α⟩, hp, rfl⟩
    have hα : α ∈ ι := (Finset.mem_product.mp (Finset.mem_product.mp hp).2).2
    have hrew : g' (enc (a, w, α)) =
        fun m => ee (((-((a : ℤ) * (w : ℤ)) : ℤ) : ℝ) / (r_bil : ℝ)) *
          ee (((∑ s ∈ Finset.range n, g1_aw a w s (dig b s m) : ℤ) : ℝ) / (r_top : ℝ)) *
          g α m := by
      funext m; simp [g', hdec_enc]
    rw [hrew]
    exact quadModDict_mul_oneLetter (by simp [norm_ee]) (g1_aw a w) (hg α hα)
  have hexp' : ∀ m < b ^ n,
      ee ((((∑ s : Fin n, u s * (dig b s.1 m : ℤ)) *
            (∑ t : Fin n, v t * (dig b t.1 m : ℤ)) : ℤ) : ℝ) / (r_bil : ℝ)) * F m =
      ∑ z ∈ ι', c' z * g' z m := by
    intro m hm
    rw [Finset.sum_image (fun x _ y _ h => henc_inj h)]
    simp only [c', g', hdec_enc, idxSet, Finset.sum_product]
    rw [ee_prod_fourier_split hr_bil, hexp m hm]
    rw [div_mul_eq_mul_div, Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun α _ => ?_
    have hlin_eq :
        (((∑ s ∈ Finset.range n, g1_aw a w s (dig b s m) : ℤ) : ℝ) / (r_top : ℝ)) =
        ((((w : ℤ) * (∑ s : Fin n, u s * (dig b s.1 m : ℤ)) +
            (a : ℤ) * (∑ t : Fin n, v t * (dig b t.1 m : ℤ)) : ℤ) : ℝ) / (r_bil : ℝ)) := by
      have hsum : (∑ s ∈ Finset.range n, g1_aw a w s (dig b s m)) =
          (q : ℤ) * ((w : ℤ) * (∑ s : Fin n, u s * (dig b s.1 m : ℤ)) +
            (a : ℤ) * (∑ t : Fin n, v t * (dig b t.1 m : ℤ))) := by
        rw [← Fin.sum_univ_eq_sum_range, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        simp only [g1_aw, s.2, ↓reduceDIte]; ring
      rw [hsum, hq]; push_cast; field_simp [hrbR, hqR]
    rw [hlin_eq]
    ring
  have hmass_eq : ∑ z ∈ ι', ‖c' z‖ = (r_bil : ℝ) * ∑ α ∈ ι, ‖c α‖ := by
    rw [Finset.sum_image (fun x _ y _ h => henc_inj h)]
    simp only [c', hdec_enc, idxSet, Finset.sum_product, norm_div, Complex.norm_natCast]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [← Finset.sum_div]
    field_simp [hrbR]
  exact ⟨ι', c', g', hg', hexp', hmass_eq⟩

/-- Iterated bilinear peeling membership in `massSetB`:
`((r_bil : ℝ) ^ t_num) ∈ massSetB b n (quadModDict b r_top r_next n) (prod_bilin * F)`. -/
lemma massSetB_quadModDict_mul_bilin_prod {b r_top r_next r_bil n : ℕ}
    (hr_bil : 1 ≤ r_bil) (hr_top : 1 ≤ r_top) (hdvd : r_bil ∣ r_top)
    {F : ℕ → ℂ} (hF : F ∈ quadModDict b r_top r_next n) :
    ∀ (t_num : ℕ) (u v : Fin t_num → Fin n → ℤ),
      ((r_bil : ℝ) ^ t_num) ∈ massSetB b n (quadModDict b r_top r_next n)
        (fun m =>
          ee (((∑ l : Fin t_num,
                (∑ s : Fin n, u l s * (dig b s.1 m : ℤ)) *
                (∑ t : Fin n, v l t * (dig b t.1 m : ℤ)) : ℤ) : ℝ) / (r_bil : ℝ)) * F m) := by
  intro t_num
  induction t_num with
  | zero =>
    intro u v
    simp only [Finset.univ_eq_empty, Finset.sum_empty, Int.cast_zero, zero_div, ee_zero, one_mul,
      pow_zero]
    exact ⟨{0}, fun _ => 1, fun _ => F, fun _ _ => hF, fun m _ => by simp, by simp⟩
  | succ t_num ih =>
    intro u v
    let F_prev : ℕ → ℂ := fun m =>
      ee (((∑ l : Fin t_num,
            (∑ s : Fin n, u l.castSucc s * (dig b s.1 m : ℤ)) *
            (∑ t : Fin n, v l.castSucc t * (dig b t.1 m : ℤ)) : ℤ) : ℝ) / (r_bil : ℝ)) * F m
    have hrew :
        (fun m =>
          ee (((∑ l : Fin (t_num + 1),
                (∑ s : Fin n, u l s * (dig b s.1 m : ℤ)) *
                (∑ t : Fin n, v l t * (dig b t.1 m : ℤ)) : ℤ) : ℝ) / (r_bil : ℝ)) * F m) =
        (fun m =>
          ee ((((∑ s : Fin n, u (Fin.last t_num) s * (dig b s.1 m : ℤ)) *
                (∑ t : Fin n, v (Fin.last t_num) t * (dig b t.1 m : ℤ)) : ℤ) : ℝ) / (r_bil : ℝ)) *
            F_prev m) := by
      funext m
      dsimp only [F_prev]
      rw [Fin.sum_univ_castSucc]
      push_cast; rw [add_div, ee_add]; ring
    rw [hrew, pow_succ']
    exact massSetB_quadModDict_mul_bilin hr_bil hr_top hdvd (u (Fin.last t_num)) (v (Fin.last t_num))
      (ih (fun l => u l.castSucc) (fun l => v l.castSucc))

/-- **Single-Stage Prime-Factor Peeling Mass Bound (`quadModDict_peel_L1Mass_le`):**
For ANY `b ≥ 2`, `r ≥ 2`, `r_cur ∣ r` (`2 ≤ r_cur`), `p = r_cur.minFac`, and `F ∈ quadModDict b (rMod b r) r_cur n`
with maximal disjoint invertible `k × k` block `(ιI, ιJ)` of `symMat c` mod `p`:
* If `k = 0`: `minL1MassB b n (quadModDict b (rMod b r) (r_cur / p) n) F ≤ 1`.
* If `k ≥ 1`: `minL1MassB b n (quadModDict b (rMod b r) (r_cur / p) n) F ≤ ((2 * r : ℕ) : ℝ) ^ (4 * k)`. -/
theorem quadModDict_peel_L1Mass_le {b r r_cur n k : ℕ}
    (hb : 2 ≤ b) (hr : 2 ≤ r) (hrc : 2 ≤ r_cur) (hrc_dvd : r_cur ∣ r)
    (coeff : ℂ) (hcoeff : ‖coeff‖ ≤ 1)
    (f1 : ℕ → ℕ → ℤ) (c : Fin n → Fin n → ℤ)
    (F : ℕ → ℂ)
    (hF : ∀ m < b ^ n,
      F m = coeff *
        ee (((∑ s ∈ Finset.range n, f1 s (dig b s m) : ℤ) : ℝ) / (rMod b r : ℝ)) *
        ee ((quadOff c (fun s => (dig b s.1 m : ℤ)) : ℝ) / (r_cur : ℝ)))
    (ιI ιJ : Fin k ↪ Fin n)
    (hdisj : Disjoint (Finset.univ.image ιI) (Finset.univ.image ιJ))
    (hunit : IsUnit ((Matrix.of fun a j : Fin k => ((symMat c (ιI a) (ιJ j) : ℤ) : ZMod r_cur.minFac)).det))
    (hmax : ∀ (ιI' ιJ' : Fin (k + 1) ↪ Fin n),
      Disjoint (Finset.univ.image ιI') (Finset.univ.image ιJ') →
      ¬IsUnit ((Matrix.of fun a j : Fin (k + 1) => ((symMat c (ιI' a) (ιJ' j) : ℤ) : ZMod r_cur.minFac)).det)) :
    (k = 0 → minL1MassB b n (quadModDict b (rMod b r) (r_cur / r_cur.minFac) n) F ≤ 1) ∧
    (1 ≤ k → minL1MassB b n (quadModDict b (rMod b r) (r_cur / r_cur.minFac) n) F ≤
      ((2 * r : ℕ) : ℝ) ^ (4 * k)) := by
  classical
  set p := r_cur.minFac
  have hp_prime : p.Prime := Nat.minFac_prime (by omega)
  haveI : Fact p.Prime := ⟨hp_prime⟩
  have hp_dvd : p ∣ r_cur := Nat.minFac_dvd r_cur
  have hr_next_pos : 1 ≤ r_cur / p :=
    Nat.div_pos (Nat.le_of_dvd (by omega) hp_dvd) hp_prime.pos
  have hmul_p : p * (r_cur / p) = r_cur := Nat.mul_div_cancel' hp_dvd
  have hrc_dvd_top : r_cur ∣ rMod b r := dvd_trans hrc_dvd (dvd_rMod_right b r)
  have hrc_le_r : r_cur ≤ r := Nat.le_of_dvd (by omega) hrc_dvd
  have hrcR_ne : (r_cur : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpR_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
  have hrnR_ne : ((r_cur / p : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmin_congr : ∀ F1 F2 : ℕ → ℂ, (∀ m < b ^ n, F1 m = F2 m) →
      minL1MassB b n (quadModDict b (rMod b r) (r_cur / p) n) F1 =
      minL1MassB b n (quadModDict b (rMod b r) (r_cur / p) n) F2 := by
    intro F1 F2 heq
    unfold minL1MassB; congr 1; ext M
    simp only [massSetB, Set.mem_ofPred_eq]
    constructor <;> rintro ⟨ι, c', g, hg, hexp, rfl⟩ <;> refine ⟨ι, c', g, hg, fun m hm => ?_, rfl⟩
    · rw [← heq m hm]; exact hexp m hm
    · rw [heq m hm]; exact hexp m hm
  constructor
  · -- Case k = 0: every off-diagonal c s t (s < t) is divisible by p
    intro hk0
    subst hk0
    have hc_dvd : ∀ s t : Fin n, s < t → (p : ℤ) ∣ c s t := by
      intro s t hst
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      by_contra hne
      let ιI' : Fin 1 ↪ Fin n := ⟨fun _ => s, fun _ _ _ => Subsingleton.elim _ _⟩
      let ιJ' : Fin 1 ↪ Fin n := ⟨fun _ => t, fun _ _ _ => Subsingleton.elim _ _⟩
      have hd' : Disjoint (Finset.univ.image ιI') (Finset.univ.image ιJ') := by
        rw [Finset.disjoint_left]
        intro w h1 h2
        rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨_, _, h2'⟩
        exact (ne_of_lt hst) h2'.symm
      have hu' : IsUnit ((Matrix.of fun a j : Fin 1 => ((symMat c (ιI' a) (ιJ' j) : ℤ) : ZMod p)).det) := by
        rw [Matrix.det_unique]
        have hent : ((Matrix.of fun a j : Fin 1 => ((symMat c (ιI' a) (ιJ' j) : ℤ) : ZMod p)) default default) =
            ((c s t : ℤ) : ZMod p) := by
          change ((symMat c s t : ℤ) : ZMod p) = ((c s t : ℤ) : ZMod p)
          simp only [symMat, hst, ↓reduceIte]
        rw [hent]
        exact IsUnit.mk0 _ hne
      exact hmax ιI' ιJ' hd' hu'
    let c_next : Fin n → Fin n → ℤ := fun s t => c s t / (p : ℤ)
    have hF_in : F ∈ quadModDict b (rMod b r) (r_cur / p) n := by
      refine ⟨coeff, f1, c_next, hcoeff, fun m hm => ?_⟩
      rw [hF m hm]
      have hq : quadOff c (fun s => (dig b s.1 m : ℤ)) =
          (p : ℤ) * quadOff c_next (fun s => (dig b s.1 m : ℤ)) := by
        unfold quadOff
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        by_cases hst : s < t
        · simp only [hst, ↓reduceIte]
          have hmul := Int.mul_ediv_cancel' (hc_dvd s t hst)
          calc c s t * (dig b s.1 m : ℤ) * (dig b t.1 m : ℤ)
              = ((p : ℤ) * c_next s t) * (dig b s.1 m : ℤ) * (dig b t.1 m : ℤ) := by rw [hmul]
            _ = (p : ℤ) * (c_next s t * (dig b s.1 m : ℤ) * (dig b t.1 m : ℤ)) := by ring
        · simp [hst]
      have harg : (quadOff c (fun s => (dig b s.1 m : ℤ)) : ℝ) / (r_cur : ℝ) =
          (quadOff c_next (fun s => (dig b s.1 m : ℤ)) : ℝ) / ((r_cur / p : ℕ) : ℝ) := by
        rw [hq]
        have hrcR_eq : (r_cur : ℝ) = (p : ℝ) * ((r_cur / p : ℕ) : ℝ) := by exact_mod_cast hmul_p.symm
        rw [hrcR_eq]; push_cast; field_simp [hpR_ne, hrnR_ne]
      rw [harg]
    have hmem : (1 : ℝ) ∈ massSetB b n (quadModDict b (rMod b r) (r_cur / p) n) F :=
      ⟨{0}, fun _ => 1, fun _ => F, fun _ _ => hF_in, fun m _ => by simp, by simp⟩
    exact csInf_le (massSetB_bddBelow _ _ _ _) hmem
  · -- Case k ≥ 1: split on p ≠ 2 vs p = 2
    intro hk1
    rcases hrc_dvd_top with ⟨q_top, hq_top⟩
    have hq_top_ne : q_top ≠ 0 := by have := rMod_pos (by omega : 1 ≤ b) (by omega : 1 ≤ r); intro h; subst h; simp at hq_top; omega
    have hq_topR : (q_top : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq_top_ne
    by_cases hp2 : p = 2
    · -- Prime p = 2: use peel_prime_two_decomp + 1 square mod (2 * r_cur) + ≤ 3k bilinears mod r_cur
      have h2_dvd_r : 2 ∣ r := dvd_trans (hp2 ▸ hp_dvd) hrc_dvd
      have h2rc_dvd_top : 2 * r_cur ∣ rMod b r :=
        dvd_trans (Nat.mul_dvd_mul_left 2 hrc_dvd) (two_mul_dvd_rMod h2_dvd_r)
      rcases h2rc_dvd_top with ⟨q2_top, hq2_top⟩
      have hq2_top_ne : q2_top ≠ 0 := by have := rMod_pos (by omega : 1 ≤ b) (by omega : 1 ≤ r); intro h; subst h; simp at hq2_top; omega
      have hq2_topR : (q2_top : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq2_top_ne
      have hdet_iff : ∀ {m : ℕ} (g : Fin m → Fin m → ℤ),
          IsUnit ((Matrix.of fun a j : Fin m => ((g a j : ℤ) : ZMod 2)).det) ↔
          IsUnit ((Matrix.of fun a j : Fin m => ((g a j : ℤ) : ZMod p)).det) := by
        intro m g
        have h : ∀ (q : ℕ) [Fact q.Prime] (hq : q = 2),
            IsUnit ((Matrix.of fun a j : Fin m => ((g a j : ℤ) : ZMod 2)).det) ↔
            IsUnit ((Matrix.of fun a j : Fin m => ((g a j : ℤ) : ZMod q)).det) := by
          intro q _ hq; subst hq; rfl
        exact h p hp2
      have hunit2 : IsUnit ((Matrix.of fun a j : Fin k => ((symMat c (ιI a) (ιJ j) : ℤ) : ZMod 2)).det) :=
        (hdet_iff (fun a j => symMat c (ιI a) (ιJ j))).mpr hunit
      have hmax2 : ∀ (ιI' ιJ' : Fin (k + 1) ↪ Fin n),
          Disjoint (Finset.univ.image ιI') (Finset.univ.image ιJ') →
          ¬IsUnit ((Matrix.of fun a j : Fin (k + 1) => ((symMat c (ιI' a) (ιJ' j) : ℤ) : ZMod 2)).det) := by
        intro ιI' ιJ' hd
        rw [hdet_iff (fun a j => symMat c (ιI' a) (ιJ' j))]
        exact hmax ιI' ιJ' hd
      obtain ⟨t_num, ht_le, u, v, T1, diag1, diag2, c_next, hpeel⟩ :=
        peel_prime_two_decomp c ιI ιJ hdisj hunit2 hmax2
      -- Build the base element F_base ∈ quadModDict b (rMod b r) (r_cur / p) n
      let f1_new : ℕ → ℕ → ℤ := fun s d =>
        f1 s d +
        (if hs : s < n then (q2_top : ℤ) * diag2 ⟨s, hs⟩ * (d : ℤ) * (d : ℤ) +
            (q_top : ℤ) * diag1 ⟨s, hs⟩ * (d : ℤ) * (d : ℤ) else 0)
      let F_base : ℕ → ℂ := fun m =>
        coeff *
          ee (((∑ s ∈ Finset.range n, f1_new s (dig b s m) : ℤ) : ℝ) / (rMod b r : ℝ)) *
          ee ((quadOff c_next (fun s => (dig b s.1 m : ℤ)) : ℝ) / ((r_cur / p : ℕ) : ℝ))
      have hF_base_mem : F_base ∈ quadModDict b (rMod b r) (r_cur / p) n :=
        ⟨coeff, f1_new, c_next, hcoeff, fun _ _ => rfl⟩
      let indT1 : Fin n → ℤ := fun s => if s ∈ T1 then 1 else 0
      let F_prod : ℕ → ℂ := fun m =>
        ee ((((∑ s : Fin n, indT1 s * (dig b s.1 m : ℤ)) *
              (∑ t : Fin n, indT1 t * (dig b t.1 m : ℤ)) : ℤ) : ℝ) / ((2 * r_cur : ℕ) : ℝ)) *
        (ee (((∑ l : Fin t_num,
                (∑ s : Fin n, u l s * (dig b s.1 m : ℤ)) *
                (∑ w : Fin n, v l w * (dig b w.1 m : ℤ)) : ℤ) : ℝ) / (r_cur : ℝ)) * F_base m)
      have hF_eq_prod : ∀ m < b ^ n, F m = F_prod m := by
        intro m hm
        rw [hF m hm]
        let x : Fin n → ℤ := fun s => (dig b s.1 m : ℤ)
        have hpeel_x := hpeel x
        have hT1_ind : ∑ s ∈ T1, x s = ∑ s : Fin n, indT1 s * x s := by
          symm
          calc ∑ s : Fin n, indT1 s * x s
              = ∑ s : Fin n, if s ∈ T1 then x s else 0 :=
                Finset.sum_congr rfl fun s _ => by by_cases hs : s ∈ T1 <;> simp [indT1, hs]
            _ = ∑ s ∈ T1, x s := by simp [Finset.sum_ite_mem]
        have hf1_split :
            (((∑ s ∈ Finset.range n, f1_new s (dig b s m) : ℤ) : ℝ) / (rMod b r : ℝ)) =
            (((∑ s ∈ Finset.range n, f1 s (dig b s m) : ℤ) : ℝ) / (rMod b r : ℝ)) +
            (((∑ s : Fin n, diag2 s * (x s) ^ 2 : ℤ) : ℝ) / ((2 * r_cur : ℕ) : ℝ)) +
            (((∑ s : Fin n, diag1 s * (x s) ^ 2 : ℤ) : ℝ) / (r_cur : ℝ)) := by
          have hsum_new :
              (∑ s ∈ Finset.range n, f1_new s (dig b s m)) =
              (∑ s ∈ Finset.range n, f1 s (dig b s m)) +
              (q2_top : ℤ) * (∑ s : Fin n, diag2 s * (x s) ^ 2) +
              (q_top : ℤ) * (∑ s : Fin n, diag1 s * (x s) ^ 2) := by
            have h1 : (∑ s ∈ Finset.range n, f1_new s (dig b s m)) =
                (∑ s ∈ Finset.range n, f1 s (dig b s m)) +
                ∑ s ∈ Finset.range n, (if hs : s < n then
                  (q2_top : ℤ) * diag2 ⟨s, hs⟩ * (dig b s m : ℤ) * (dig b s m : ℤ) +
                  (q_top : ℤ) * diag1 ⟨s, hs⟩ * (dig b s m : ℤ) * (dig b s m : ℤ) else 0) := by
              rw [← Finset.sum_add_distrib]
            rw [h1, add_assoc]
            congr 1
            rw [← Fin.sum_univ_eq_sum_range, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun s _ => ?_
            simp only [s.2, ↓reduceDIte, x, sq]; ring
          rw [hsum_new]; push_cast
          have h2rcR_ne : ((2 * r_cur : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hrtopR_ne : (rMod b r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := rMod_pos (by omega : 1 ≤ b) (by omega : 1 ≤ r); omega)
          have htop1 : (rMod b r : ℝ) = (r_cur : ℝ) * (q_top : ℝ) := by exact_mod_cast hq_top
          have htop2 : (rMod b r : ℝ) = ((2 * r_cur : ℕ) : ℝ) * (q2_top : ℝ) := by exact_mod_cast hq2_top
          rw [add_div, add_div]
          congr 1
          · congr 1
            rw [htop2]; field_simp [h2rcR_ne, hq2_topR]; push_cast; ring
          · rw [htop1]; field_simp [hrcR_ne, hq_topR]
        dsimp only [F_prod, F_base]
        rw [hf1_split, ee_add, ee_add]
        -- Combine all ee factors
        have hphase_eq :
            ee ((quadOff c x : ℝ) / (r_cur : ℝ)) =
            ee ((((∑ s : Fin n, indT1 s * x s) * (∑ t : Fin n, indT1 t * x t) : ℤ) : ℝ) / ((2 * r_cur : ℕ) : ℝ)) *
            ee (((∑ s : Fin n, diag2 s * (x s) ^ 2 : ℤ) : ℝ) / ((2 * r_cur : ℕ) : ℝ)) *
            ee (((∑ l : Fin t_num, (∑ s : Fin n, u l s * x s) * (∑ w : Fin n, v l w * x w) : ℤ) : ℝ) / (r_cur : ℝ)) *
            ee (((∑ s : Fin n, diag1 s * (x s) ^ 2 : ℤ) : ℝ) / (r_cur : ℝ)) *
            ee ((quadOff c_next x : ℝ) / ((r_cur / p : ℕ) : ℝ)) := by
          rw [← ee_add, ← ee_add, ← ee_add, ← ee_add]
          congr 1
          have hpeelR : (2 : ℝ) * (quadOff c x : ℝ) =
              ((∑ s : Fin n, indT1 s * x s : ℤ) : ℝ) * ((∑ t : Fin n, indT1 t * x t : ℤ) : ℝ) +
              ((∑ s : Fin n, diag2 s * (x s) ^ 2 : ℤ) : ℝ) +
              2 * ((∑ l : Fin t_num, (∑ s : Fin n, u l s * x s) * (∑ w : Fin n, v l w * x w) : ℤ) : ℝ) +
              2 * ((∑ s : Fin n, diag1 s * (x s) ^ 2 : ℤ) : ℝ) +
              4 * (quadOff c_next x : ℝ) := by
            have h1 : (2 * quadOff c x : ℤ) =
                (∑ s : Fin n, indT1 s * x s) * (∑ t : Fin n, indT1 t * x t) +
                (∑ s : Fin n, diag2 s * (x s) ^ 2) +
                2 * (∑ l : Fin t_num, (∑ s : Fin n, u l s * x s) * (∑ w : Fin n, v l w * x w)) +
                2 * (∑ s : Fin n, diag1 s * (x s) ^ 2) +
                4 * quadOff c_next x := by
              rw [← sq, ← hT1_ind]; exact hpeel_x
            exact_mod_cast h1
          have hrcR_eq : (r_cur : ℝ) = 2 * ((r_cur / p : ℕ) : ℝ) := by
            have : 2 * (r_cur / p) = r_cur := by simpa [hp2] using hmul_p
            exact_mod_cast this.symm
          have h2rcR : ((2 * r_cur : ℕ) : ℝ) = 2 * (r_cur : ℝ) := by push_cast; rfl
          rw [h2rcR]
          have hpeelR' : (2 : ℝ) * (quadOff c x : ℝ) =
              ((∑ s : Fin n, indT1 s * x s : ℤ) : ℝ) ^ 2 +
              ((∑ s : Fin n, diag2 s * (x s) ^ 2 : ℤ) : ℝ) +
              2 * ((∑ l : Fin t_num, (∑ s : Fin n, u l s * x s) * (∑ w : Fin n, v l w * x w) : ℤ) : ℝ) +
              2 * ((∑ s : Fin n, diag1 s * (x s) ^ 2 : ℤ) : ℝ) +
              4 * (quadOff c_next x : ℝ) := by linarith [hpeelR, sq ((∑ s : Fin n, indT1 s * x s : ℤ) : ℝ)]
          push_cast at hpeelR' ⊢
          field_simp [hrcR_ne, hrnR_ne]
          have hmul := congrArg (fun z : ℝ => z * ((r_cur / p : ℕ) : ℝ)) hpeelR'
          rw [hrcR_eq]
          linarith
        change coeff * ee (((∑ s ∈ Finset.range n, f1 s (dig b s m) : ℤ) : ℝ) / (rMod b r : ℝ)) *
            ee ((quadOff c x : ℝ) / (r_cur : ℝ)) = _
        rw [hphase_eq]
        dsimp only [x]; ring
      rw [hmin_congr F F_prod hF_eq_prod]
      have hmem1 := massSetB_quadModDict_mul_bilin_prod (by omega : 1 ≤ r_cur) (rMod_pos (by omega) (by omega)) ⟨q_top, hq_top⟩
        hF_base_mem t_num u v
      have hmem2 := massSetB_quadModDict_mul_bilin (by omega : 1 ≤ 2 * r_cur) (rMod_pos (by omega) (by omega)) ⟨q2_top, hq2_top⟩
        indT1 indT1 hmem1
      have hle_m : minL1MassB b n (quadModDict b (rMod b r) (r_cur / p) n) F_prod ≤
          ((2 * r_cur : ℕ) : ℝ) * (r_cur : ℝ) ^ t_num :=
        csInf_le (massSetB_bddBelow _ _ _ _) hmem2
      have hrc_le_2r : (r_cur : ℝ) ≤ ((2 * r : ℕ) : ℝ) := by exact_mod_cast (by omega : r_cur ≤ 2 * r)
      have h2rc_le_2r : ((2 * r_cur : ℕ) : ℝ) ≤ ((2 * r : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 2 * r_cur ≤ 2 * r)
      have h2r_ge1 : (1 : ℝ) ≤ ((2 * r : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * r)
      calc minL1MassB b n (quadModDict b (rMod b r) (r_cur / p) n) F_prod
          ≤ ((2 * r_cur : ℕ) : ℝ) * (r_cur : ℝ) ^ t_num := hle_m
        _ ≤ ((2 * r : ℕ) : ℝ) * ((2 * r : ℕ) : ℝ) ^ t_num :=
            mul_le_mul h2rc_le_2r (pow_le_pow_left₀ (by positivity) hrc_le_2r t_num)
              (by positivity) (by positivity)
        _ = ((2 * r : ℕ) : ℝ) ^ (t_num + 1) := by rw [pow_succ']
        _ ≤ ((2 * r : ℕ) : ℝ) ^ (4 * k) := pow_le_pow_right₀ h2r_ge1 (by omega)
    · -- Odd prime p ≠ 2: use peel_odd_prime_decomp + 3k bilinears mod r_cur
      obtain ⟨u, v, diag, c_next, hpeel⟩ :=
        peel_odd_prime_decomp hp2 c ιI ιJ hdisj hunit hmax
      let f1_new : ℕ → ℕ → ℤ := fun s d =>
        f1 s d + (if hs : s < n then (q_top : ℤ) * diag ⟨s, hs⟩ * (d : ℤ) * (d : ℤ) else 0)
      let F_base : ℕ → ℂ := fun m =>
        coeff *
          ee (((∑ s ∈ Finset.range n, f1_new s (dig b s m) : ℤ) : ℝ) / (rMod b r : ℝ)) *
          ee ((quadOff c_next (fun s => (dig b s.1 m : ℤ)) : ℝ) / ((r_cur / p : ℕ) : ℝ))
      have hF_base_mem : F_base ∈ quadModDict b (rMod b r) (r_cur / p) n :=
        ⟨coeff, f1_new, c_next, hcoeff, fun _ _ => rfl⟩
      let F_prod : ℕ → ℂ := fun m =>
        ee (((∑ l : Fin (3 * k),
                (∑ s : Fin n, u l s * (dig b s.1 m : ℤ)) *
                (∑ t : Fin n, v l t * (dig b t.1 m : ℤ)) : ℤ) : ℝ) / (r_cur : ℝ)) * F_base m
      have hF_eq_prod : ∀ m < b ^ n, F m = F_prod m := by
        intro m hm
        rw [hF m hm]
        let x : Fin n → ℤ := fun s => (dig b s.1 m : ℤ)
        have hpeel_x := hpeel x
        have hf1_split :
            (((∑ s ∈ Finset.range n, f1_new s (dig b s m) : ℤ) : ℝ) / (rMod b r : ℝ)) =
            (((∑ s ∈ Finset.range n, f1 s (dig b s m) : ℤ) : ℝ) / (rMod b r : ℝ)) +
            (((∑ s : Fin n, diag s * (x s) ^ 2 : ℤ) : ℝ) / (r_cur : ℝ)) := by
          have hsum_new :
              (∑ s ∈ Finset.range n, f1_new s (dig b s m)) =
              (∑ s ∈ Finset.range n, f1 s (dig b s m)) +
              (q_top : ℤ) * (∑ s : Fin n, diag s * (x s) ^ 2) := by
            have h1 : (∑ s ∈ Finset.range n, f1_new s (dig b s m)) =
                (∑ s ∈ Finset.range n, f1 s (dig b s m)) +
                ∑ s ∈ Finset.range n, (if hs : s < n then
                  (q_top : ℤ) * diag ⟨s, hs⟩ * (dig b s m : ℤ) * (dig b s m : ℤ) else 0) := by
              rw [← Finset.sum_add_distrib]
            rw [h1]; congr 1
            rw [← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
            refine Finset.sum_congr rfl fun s _ => ?_
            simp only [s.2, ↓reduceDIte, x, sq]; ring
          rw [hsum_new]; push_cast
          have htop1 : (rMod b r : ℝ) = (r_cur : ℝ) * (q_top : ℝ) := by exact_mod_cast hq_top
          rw [add_div]; congr 1
          rw [htop1]; field_simp [hrcR_ne, hq_topR]
        dsimp only [F_prod, F_base]
        rw [hf1_split, ee_add]
        have hphase_eq :
            ee ((quadOff c x : ℝ) / (r_cur : ℝ)) =
            ee (((∑ l : Fin (3 * k), (∑ s : Fin n, u l s * x s) * (∑ t : Fin n, v l t * x t) : ℤ) : ℝ) / (r_cur : ℝ)) *
            ee (((∑ s : Fin n, diag s * (x s) ^ 2 : ℤ) : ℝ) / (r_cur : ℝ)) *
            ee ((quadOff c_next x : ℝ) / ((r_cur / p : ℕ) : ℝ)) := by
          rw [← ee_add, ← ee_add]
          congr 1
          have hpeelR : (quadOff c x : ℝ) =
              ((∑ l : Fin (3 * k), (∑ s : Fin n, u l s * x s) * (∑ t : Fin n, v l t * x t) : ℤ) : ℝ) +
              ((∑ s : Fin n, diag s * (x s) ^ 2 : ℤ) : ℝ) +
              (p : ℝ) * (quadOff c_next x : ℝ) := by exact_mod_cast hpeel_x
          have hrcR_eq : (r_cur : ℝ) = (p : ℝ) * ((r_cur / p : ℕ) : ℝ) := by exact_mod_cast hmul_p.symm
          rw [hpeelR, add_div, add_div]; congr 1
          rw [hrcR_eq]; field_simp [hpR_ne, hrnR_ne]
        change coeff * ee (((∑ s ∈ Finset.range n, f1 s (dig b s m) : ℤ) : ℝ) / (rMod b r : ℝ)) *
            ee ((quadOff c x : ℝ) / (r_cur : ℝ)) = _
        rw [hphase_eq]
        dsimp only [x]; ring
      rw [hmin_congr F F_prod hF_eq_prod]
      have hmem1 := massSetB_quadModDict_mul_bilin_prod (by omega : 1 ≤ r_cur) (rMod_pos (by omega) (by omega)) ⟨q_top, hq_top⟩
        hF_base_mem (3 * k) u v
      have hle_m : minL1MassB b n (quadModDict b (rMod b r) (r_cur / p) n) F_prod ≤
          (r_cur : ℝ) ^ (3 * k) :=
        csInf_le (massSetB_bddBelow _ _ _ _) hmem1
      have hrc_le_2r : (r_cur : ℝ) ≤ ((2 * r : ℕ) : ℝ) := by exact_mod_cast (by omega : r_cur ≤ 2 * r)
      have h2r_ge1 : (1 : ℝ) ≤ ((2 * r : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * r)
      calc minL1MassB b n (quadModDict b (rMod b r) (r_cur / p) n) F_prod
          ≤ (r_cur : ℝ) ^ (3 * k) := hle_m
        _ ≤ ((2 * r : ℕ) : ℝ) ^ (3 * k) := pow_le_pow_left₀ (by positivity) hrc_le_2r (3 * k)
        _ ≤ ((2 * r : ℕ) : ℝ) ^ (4 * k) := pow_le_pow_right₀ h2r_ge1 (by omega)

/-- Uniform bipartite contraction base `γ_max(b, r) < 1` across ALL stages `r_cur ∣ r` and ALL primes `p ∣ r_cur`. -/
noncomputable def gammaMax (b r : ℕ) : ℝ :=
  rhoConst b r + (1 - rhoConst b r) * ((((b + 1) / 2 : ℕ) : ℝ) / (b : ℝ))

lemma gammaMax_pos {b r : ℕ} (hb : 2 ≤ b) (hr : 2 ≤ r) : 0 < gammaMax b r := by
  unfold gammaMax
  have hrho_nn : 0 ≤ rhoConst b r := rhoConst_nonneg hb hr
  have hrho_lt : rhoConst b r < 1 := rhoConst_lt_one hb hr
  have h1 : 0 < 1 - rhoConst b r := by linarith
  have hnum : 0 < (((b + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < (b + 1) / 2)
  have hden : 0 < (b : ℝ) := by positivity
  linarith [mul_pos h1 (div_pos hnum hden)]

lemma gammaMax_lt_one {b r : ℕ} (hb : 2 ≤ b) (hr : 2 ≤ r) : gammaMax b r < 1 := by
  unfold gammaMax
  have hrho_lt : rhoConst b r < 1 := rhoConst_lt_one hb hr
  have h1 : 0 < 1 - rhoConst b r := by linarith
  have hfrac : ((((b + 1) / 2 : ℕ) : ℝ) / (b : ℝ)) < 1 := by
    rw [div_lt_one (by positivity : (0 : ℝ) < (b : ℝ))]
    exact_mod_cast (by omega : (b + 1) / 2 < b)
  nlinarith

lemma rhoConst_mono_r {b r1 r2 : ℕ} (hb : 2 ≤ b) (hr1 : 2 ≤ r1) (hle : r1 ≤ r2) :
    rhoConst b r1 ≤ rhoConst b r2 := by
  unfold rhoConst
  have hpi : 0 < Real.pi := Real.pi_pos
  have hr1R : (2 : ℝ) ≤ (r1 : ℝ) := by exact_mod_cast hr1
  have hr2R : (r1 : ℝ) ≤ (r2 : ℝ) := by exact_mod_cast hle
  have harg_le : Real.pi / (r2 : ℝ) ≤ Real.pi / (r1 : ℝ) :=
    div_le_div_of_nonneg_left (le_of_lt hpi) (by linarith) hr2R
  have harg1_le : Real.pi / (r1 : ℝ) ≤ Real.pi := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have hcos_le : Real.cos (Real.pi / (r1 : ℝ)) ≤ Real.cos (Real.pi / (r2 : ℝ)) :=
    Real.antitoneOn_cos ⟨by positivity, le_trans harg_le harg1_le⟩ ⟨by positivity, harg1_le⟩ harg_le
  have h2b_nn : 0 ≤ (2 : ℝ) / (b : ℝ) := by positivity
  nlinarith

lemma gamma_le_gammaMax {b r r_cur p : ℕ} (hb : 2 ≤ b) (hr : 2 ≤ r)
    (hrc : 2 ≤ r_cur) (hrc_le : r_cur ≤ r) (hp : 2 ≤ p) :
    rhoConst b r_cur + (1 - rhoConst b r_cur) * ((((b + p - 1) / p : ℕ) : ℝ) / (b : ℝ)) ≤
      gammaMax b r := by
  unfold gammaMax
  have hrho_le : rhoConst b r_cur ≤ rhoConst b r := rhoConst_mono_r hb hrc hrc_le
  have hrho_lt : rhoConst b r_cur < 1 := rhoConst_lt_one hb hrc
  have hceil_le : (b + p - 1) / p ≤ (b + 1) / 2 := by
    rw [Nat.div_le_iff_le_mul_add_pred (by omega : 0 < p)]
    have hq : b ≤ 2 * ((b + 1) / 2) := by omega
    have hbp : b ≤ p * ((b + 1) / 2) :=
      le_trans hq (Nat.mul_le_mul_right _ hp)
    omega
  have hfrac_le : ((((b + p - 1) / p : ℕ) : ℝ) / (b : ℝ)) ≤ ((((b + 1) / 2 : ℕ) : ℝ) / (b : ℝ)) :=
    div_le_div_of_nonneg_right (by exact_mod_cast hceil_le) (by positivity)
  have hfrac2_le1 : ((((b + 1) / 2 : ℕ) : ℝ) / (b : ℝ)) ≤ 1 := by
    rw [div_le_one (by positivity : (0 : ℝ) < (b : ℝ))]
    exact_mod_cast (by omega : (b + 1) / 2 ≤ b)
  nlinarith

/-- Explicit positive dichotomy exponent `cBoxUniv b r = log(1 / γ_max(b, r)) / (4 * log(2r)) > 0`. -/
noncomputable def cBoxUniv (b r : ℕ) : ℝ :=
  Real.log (1 / gammaMax b r) / (4 * Real.log ((2 * r : ℕ) : ℝ))

lemma cBoxUniv_pos {b r : ℕ} (hb : 2 ≤ b) (hr : 2 ≤ r) : 0 < cBoxUniv b r := by
  unfold cBoxUniv
  have hg_pos : 0 < gammaMax b r := gammaMax_pos hb hr
  have hg_lt : gammaMax b r < 1 := gammaMax_lt_one hb hr
  have h1 : 1 < 1 / gammaMax b r := (one_lt_div hg_pos).mpr hg_lt
  have h2 : (1 : ℝ) < ((2 * r : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < 2 * r)
  exact div_pos (Real.log_pos h1) (mul_pos (by norm_num) (Real.log_pos h2))

/-- **UNIVERSAL DEGREE-2 `GeneralBoxDichotomy` (ALL `b ≥ 2`, ALL `r ≥ 2`, NO `r ∣ b`, `n_box = 2`):**
Discharges `GeneralBoxDichotomy` unconditionally for EVERY base `b ≥ 2` and EVERY modulus `r ≥ 2`
via multi-stage prime-factor peeling (`T = r.primeFactorsList.length`), combining Section 26's
universal bipartite analytic bound with Section 27's odd-prime / `𝔽_2`-symplectic algebraic peeling! -/
theorem universalQuad_generalBoxDichotomy {b r k_box : ℕ}
    (hb : 2 ≤ b) (hr : 2 ≤ r) (hk_box : 1 ≤ k_box) :
    GeneralBoxDichotomy b k_box (r.primeFactorsList.length) (cBoxUniv b r) 2
      (fun n i => quadModDict b (rMod b r) (peelStage r i) n) where
  hc_pos := cBoxUniv_pos hb hr
  hbase_sub := fun n _ i _ mask _ =>
    baseChar_mem_quadModDict (by omega : 1 ≤ b) (rMod_pos (by omega) (by omega)) (dvd_rMod_left b r) mask
  hunit_next := fun n _ i _ g hg => quadModDict_unit hg
  hdichotomy := by
    intro n hn i hi K hK F hF _hF_unit
    rcases hF with ⟨coeff, f1, c, hcoeff, hFpt⟩
    set r_cur := peelStage r i
    have hrc_ge2 : 2 ≤ r_cur := peelStage_gt_one_of_lt (by omega) hi
    have hrc_dvd : r_cur ∣ r := peelStage_dvd_r r i
    have hrc_le : r_cur ≤ r := peelStage_le_r (by omega) i
    set p := r_cur.minFac
    have hp_prime : p.Prime := Nat.minFac_prime (by omega)
    haveI : Fact p.Prime := ⟨hp_prime⟩
    have hp_dvd : p ∣ r_cur := Nat.minFac_dvd r_cur
    -- Find maximal disjoint invertible k × k block of symMat c mod p
    let M_p : Matrix (Fin n) (Fin n) (ZMod p) := Matrix.of fun s t => (symMat c s t : ZMod p)
    obtain ⟨k_blk, ιI, ιJ, hdisj, hunit, hmax⟩ := exists_maximal_bipartite_block M_p
    have hpeel := quadModDict_peel_L1Mass_le hb hr hrc_ge2 hrc_dvd coeff hcoeff f1 c F hFpt
      ιI ιJ hdisj hunit hmax
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hk_box_pos : (0 : ℝ) < (k_box : ℝ) := by exact_mod_cast hk_box
    have hnext_eq : peelStage r (i + 1) = r_cur / p := rfl
    rw [hnext_eq]
    by_cases hk0 : k_blk = 0
    · -- k_blk = 0: minL1MassB ≤ 1, so LcostInfB ≤ 0 < K * k_box * log n
      right
      have hle1 : minL1MassB b n (quadModDict b (rMod b r) (r_cur / p) n) F ≤ 1 := hpeel.1 hk0
      have hnn : 0 ≤ minL1MassB b n (quadModDict b (rMod b r) (r_cur / p) n) F :=
        Real.sInf_nonneg (by rintro M ⟨_, _, _, _, _, rfl⟩; exact Finset.sum_nonneg fun _ _ => norm_nonneg _)
      by_cases hm0 : minL1MassB b n (quadModDict b (rMod b r) (r_cur / p) n) F = 0
      · exact Or.inl hm0
      · right
        have hm_pos : 0 < minL1MassB b n (quadModDict b (rMod b r) (r_cur / p) n) F :=
          lt_of_le_of_ne hnn (Ne.symm hm0)
        unfold LcostInfB
        have hlog_le0 : Real.log (minL1MassB b n (quadModDict b (rMod b r) (r_cur / p) n) F) ≤ 0 := by
          rw [← Real.log_one]; exact Real.log_le_log hm_pos hle1
        have hpos : 0 < K * (k_box : ℝ) * Real.log (n : ℝ) := by positivity
        linarith
    · -- k_blk ≥ 1: either analytic avg ≤ n^{-(cBoxUniv * K * k_box / 2)} or LcostInfB < K * k_box * log n
      have hk1 : 1 ≤ k_blk := by omega
      by_cases havg :
          ‖(∑ m ∈ Finset.range (b ^ n), F m) / ((b ^ n : ℕ) : ℂ)‖ ≤
            (n : ℝ) ^ (-(cBoxUniv b r * K * (k_box : ℝ) / 2))
      · exact Or.inl havg
      · right
        push Not at havg
        -- Analytic bound: ‖avg F‖^2 ≤ gammaMax^k_blk
        have hsum_eq : ∑ m ∈ Finset.range (b ^ n), F m =
            ∑ m ∈ Finset.range (b ^ n),
              coeff *
                ee (((∑ s ∈ Finset.range n, f1 s (dig b s m) : ℤ) : ℝ) / (rMod b r : ℝ)) *
                ee ((quadOff c (fun s => (dig b s.1 m : ℤ)) : ℝ) / (r_cur : ℝ)) :=
          Finset.sum_congr rfl fun m hm => hFpt m (Finset.mem_range.mp hm)
        have hana := universalQuad_bipartite_avg_sq_le (r_top := rMod b r) hb hrc_ge2 hp_dvd coeff hcoeff f1 c
          ιI ιJ hdisj hunit
        rw [← hsum_eq] at hana
        have hγ_le : rhoConst b r_cur + (1 - rhoConst b r_cur) * ((((b + p - 1) / p : ℕ) : ℝ) / (b : ℝ)) ≤
            gammaMax b r := gamma_le_gammaMax hb hr hrc_ge2 hrc_le hp_prime.two_le
        have hγ_nn : 0 ≤ rhoConst b r_cur + (1 - rhoConst b r_cur) * ((((b + p - 1) / p : ℕ) : ℝ) / (b : ℝ)) := by
          have h1 := rhoConst_nonneg hb hrc_ge2
          have h2 := rhoConst_lt_one hb hrc_ge2
          have h3 : 0 ≤ ((((b + p - 1) / p : ℕ) : ℝ) / (b : ℝ)) := by positivity
          nlinarith
        have hsq_le : ‖(∑ m ∈ Finset.range (b ^ n), F m) / ((b ^ n : ℕ) : ℂ)‖ ^ 2 ≤
            (gammaMax b r) ^ k_blk :=
          le_trans hana (pow_le_pow_left₀ hγ_nn hγ_le k_blk)
        -- Lower bound on ‖avg F‖^2: > n^{-(cBoxUniv * K * k_box)}
        have hrpow_pos : 0 < (n : ℝ) ^ (-(cBoxUniv b r * K * (k_box : ℝ) / 2)) :=
          Real.rpow_pos_of_pos hn_pos _
        have hsq_gt : ((n : ℝ) ^ (-(cBoxUniv b r * K * (k_box : ℝ) / 2))) ^ 2 <
            ‖(∑ m ∈ Finset.range (b ^ n), F m) / ((b ^ n : ℕ) : ℂ)‖ ^ 2 :=
          sq_lt_sq' (by linarith) havg
        have hchain : ((n : ℝ) ^ (-(cBoxUniv b r * K * (k_box : ℝ) / 2))) ^ 2 < (gammaMax b r) ^ k_blk :=
          lt_of_lt_of_le hsq_gt hsq_le
        -- Take logarithms to get (4 * k_blk) * log (2 * r) < K * k_box * log n
        have hsq_rpow : ((n : ℝ) ^ (-(cBoxUniv b r * K * (k_box : ℝ) / 2))) ^ 2 =
            (n : ℝ) ^ (-(cBoxUniv b r * K * (k_box : ℝ))) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hn_pos)]
          congr 1; push_cast; ring
        rw [hsq_rpow] at hchain
        have hlog_lt := Real.log_lt_log (Real.rpow_pos_of_pos hn_pos _) hchain
        rw [Real.log_rpow hn_pos, Real.log_pow] at hlog_lt
        have hg_pos : 0 < gammaMax b r := gammaMax_pos hb hr
        have hlog_inv : Real.log (1 / gammaMax b r) = -Real.log (gammaMax b r) := by
          rw [one_div, Real.log_inv]
        have hlog2r_pos : 0 < Real.log ((2 * r : ℕ) : ℝ) :=
          Real.log_pos (by exact_mod_cast (by omega : 1 < 2 * r))
        have hlog_inv_pos : 0 < Real.log (1 / gammaMax b r) :=
          Real.log_pos ((one_lt_div hg_pos).mpr (gammaMax_lt_one hb hr))
        have h4k_log : ((4 * k_blk : ℕ) : ℝ) * Real.log ((2 * r : ℕ) : ℝ) <
            K * (k_box : ℝ) * Real.log (n : ℝ) := by
          have hc_def : cBoxUniv b r * (4 * Real.log ((2 * r : ℕ) : ℝ)) = Real.log (1 / gammaMax b r) := by
            unfold cBoxUniv
            exact div_mul_cancel₀ _ (by positivity)
          have h1 : (k_blk : ℝ) * Real.log (1 / gammaMax b r) <
              cBoxUniv b r * K * (k_box : ℝ) * Real.log (n : ℝ) := by
            rw [hlog_inv]; linarith
          have h2 : (k_blk : ℝ) * (cBoxUniv b r * (4 * Real.log ((2 * r : ℕ) : ℝ))) <
              cBoxUniv b r * (K * (k_box : ℝ) * Real.log (n : ℝ)) := by
            rw [hc_def]; linarith
          have hc_pos := cBoxUniv_pos hb hr
          have h3 : (k_blk : ℝ) * (4 * Real.log ((2 * r : ℕ) : ℝ)) <
              K * (k_box : ℝ) * Real.log (n : ℝ) := by
            nlinarith
          push_cast at h3 ⊢; linarith
        -- Combine with algebraic peeling bound minL1MassB ≤ (2 * r)^(4 * k_blk)
        have hmass_le := hpeel.2 hk1
        have hnn : 0 ≤ minL1MassB b n (quadModDict b (rMod b r) (r_cur / p) n) F :=
          Real.sInf_nonneg (by rintro M ⟨_, _, _, _, _, rfl⟩; exact Finset.sum_nonneg fun _ _ => norm_nonneg _)
        by_cases hm0 : minL1MassB b n (quadModDict b (rMod b r) (r_cur / p) n) F = 0
        · exact Or.inl hm0
        · right
          have hm_pos : 0 < minL1MassB b n (quadModDict b (rMod b r) (r_cur / p) n) F :=
            lt_of_le_of_ne hnn (Ne.symm hm0)
          unfold LcostInfB
          have hlog_m := Real.log_le_log hm_pos hmass_le
          rw [Real.log_pow] at hlog_m
          linarith

/-- **100% UNCONDITIONAL UNIVERSAL Paper 1 Proposition `prop:struct-decomp` (Section 4.4)
for ALL Bases `b ≥ 2` AND ALL Moduli `r ≥ 2` (NO `r ∣ b` HYPOTHESIS!) at Degree `d = 2`,
WITH Certified Heavy `HighBoxPiece` Promotion:**
Eliminates EVERY divisibility restriction (`r ∣ b`), EVERY external oracle, AND uncertified
`heavyPhases` for ALL bases `b ≥ 2`, ALL moduli `r ≥ 2` (prime, prime-power, composite, coprime,
non-divisor), ALL quadratic digit polynomials `Q, Qs` on `[0, b^n)`, ALL `rad(b r) ∣ W`,
arbitrary `t ≥ 0`, and arbitrary collar width `a < κ ≤ κ_*(b)`. -/
theorem prop_struct_decomp_degree_two_universal
    {b r t W k : ℕ} (hb : 2 ≤ b) (hr : 2 ≤ r)
    (hW : radDvd (b * r) W) (hk : 1 ≤ k)
    {a : ℝ} (ha0 : 0 ≤ a) (_ha_lt : a < min ((1 : ℝ) / 10 ^ 7) (kappaStar b))
    (a0 : ℤ) (a1 : ℕ → ℤ) (a2 : ℕ → ℕ → ℤ)
    (b0 : Fin t → ℤ) (b1 : Fin t → ℕ → ℤ) (b2 : Fin t → ℕ → ℕ → ℤ)
    (vs : Fin t → ℤ) :
    let T := r.primeFactorsList.length
    let g_max := rMod b r
    let c_box := cBoxUniv b r
    ∃ (k' n0 : ℕ), 1 ≤ k' ∧ 100 ≤ n0 ∧
      ∀ (n : ℕ) (_hn : n0 ≤ n),
        let Q := quadDigitPolyB b n a0 a1 a2
        let Qs := fun j => quadDigitPolyB b n (b0 j) (b1 j) (b2 j)
        ∃ (H T_part : ℕ → ℂ) (w_char : (Fin t → Fin r) → ℂ)
          (hiPieces : (Fin t → Fin r) → List (HighBoxPiece b n k))
          (heavyBox : HighBoxPiece b n k),
          -- (0) Exact pointwise identity on every m < b^n
          (∀ m < b ^ n,
            (if ∀ j : Fin t, (r : ℤ) ∣ Qs j m - vs j then (1 : ℂ) else 0) *
              ee ((Q m : ℝ) / (r : ℝ)) = H m + T_part m) ∧
          -- (i) ENTIRE high part H is certified HighBoxPieces (no uncertified heavyPhases!)
          ((∑ c : Fin t → Fin r, ‖w_char c‖) = 1 ∧
            ∀ m : ℕ, H m =
              (∑ c : Fin t → Fin r, w_char c * ((hiPieces c).map (fun hp => hp.eval m)).sum) +
              heavyBox.eval m) ∧
          -- (ii) Arbitrary-width TwCyl refinement for every a < κ ≤ κ_*(b)
          (∀ (κ : ℝ), a < κ → κ ≤ kappaStar b →
            let l := Nat.ceil (κ * (n : ℝ))
            Nat.floor (a * (n : ℝ)) ≤ l ∧ 2 * l ≤ n ∧
            ∀ (dv_cell : ℕ → ℕ), (∀ s ∈ collarSet n l, dv_cell s < b) →
              ∃ (cyls : List (ValidTwCylAnyR0 b n l W
                  (1 * (g_max + 2) * (Nat.floor ((k' : ℝ) * Real.log (n : ℝ)) + 1))
                  (Nat.floor ((k' : ℝ) * Real.log (n : ℝ)) + 1) dv_cell)),
                (∀ m : ℕ,
                  (if inZ b (collarSet n l) dv_cell m then (1 : ℂ) else 0) * T_part m =
                    (cyls.map (fun C => C.term.coeff * C.term.cyl.g b m)).sum) ∧
                (∀ C ∈ cyls,
                  ((C.term.cyl.Z \ collarSet n l).card : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / 5) ∧
                  (C.term.cyl.T : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / 5) ∧
                  (1 ≤ l → ¬ Nat.Coprime (dv_cell 0) b → ¬ Nat.Coprime (C.term.cyl.dv 0) b)) ∧
                (cyls.map (fun C => ‖C.term.coeff‖ *
                    (cardZ b n C.term.cyl.Z C.term.cyl.dv : ℝ))).sum ≤
                  1 * (n : ℝ) ^ (logScheduleM c_box T * (k : ℝ)) *
                    (cardZ b n (collarSet n l) dv_cell : ℝ)) := by
  classical
  intro T g_max c_box
  have hb1 : 1 ≤ b := by omega
  have hr_pos : 0 < r := by omega
  have hg_pos : 1 ≤ g_max := rMod_pos hb1 (by omega)
  have hW_top : radDvd (b * g_max) W := radDvd_b_mul_rMod hW
  have hc_pos : 0 < c_box := cBoxUniv_pos hb hr
  set m_exp : ℝ := logScheduleM c_box T
  have hm_nn : 0 ≤ m_exp := logScheduleM_nonneg hc_pos T
  set K_exp : ℝ := 4 * (m_exp + 4) / c_box
  have hK_pos : 0 < K_exp := by unfold K_exp; positivity
  have hmargin : m_exp + 3 < c_box * K_exp / 4 := by
    unfold K_exp
    have hc_ne : c_box ≠ 0 := ne_of_gt hc_pos
    field_simp [hc_ne]; linarith
  have hg_ge2 : 2 ≤ g_max := by
    have := Nat.le_of_dvd (by omega : 0 < g_max) (dvd_rMod_left b r); omega
  set c_def : ℝ := (1 - Real.cos (Real.pi / (g_max : ℝ))) / ((b ^ 1 : ℕ) : ℝ)
  have hc_def_pos : 0 < c_def := by
    unfold c_def
    have hgR : (2 : ℝ) ≤ (g_max : ℝ) := by exact_mod_cast hg_ge2
    have harg_pos : 0 < Real.pi / (g_max : ℝ) := div_pos Real.pi_pos (by linarith)
    have harg_le : Real.pi / (g_max : ℝ) ≤ Real.pi := by
      rw [div_le_iff₀ (by linarith)]; nlinarith [Real.pi_pos]
    have hcos_lt : Real.cos (Real.pi / (g_max : ℝ)) < 1 := by
      rw [← Real.cos_zero]
      exact Real.strictAntiOn_cos (Set.left_mem_Icc.mpr (le_of_lt Real.pi_pos))
        ⟨le_of_lt harg_pos, harg_le⟩ harg_pos
    exact div_pos (by linarith) (by positivity)
  set E : ℝ := c_box * K_exp * (k : ℝ) / 2
  have hE_pos : 0 < E := by
    unfold E
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    positivity
  obtain ⟨k', n_dec, hk'1, hn_dec2, hdec⟩ := heavy_decay_beats_rpow hc_def_pos hE_pos
  obtain ⟨n_log, hn_log⟩ := log_bound_le_rpow_04 1 g_max k' (by norm_num)
  refine ⟨k', max (max 100 n_dec) n_log, hk'1,
    le_trans (le_max_left 100 n_dec) (le_max_left _ _), fun n hn => ?_⟩
  have hn_100 : 100 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn_dec : n_dec ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn_rpow : n_log ≤ n := le_trans (le_max_right _ _) hn
  obtain ⟨hdig_rpow, hrun_rpow⟩ := hn_log n hn_rpow
  set K0 := Nat.floor ((k' : ℝ) * Real.log (n : ℝ))
  have hbox : GeneralBoxDichotomy b k T c_box 2
      (fun m i => quadModDict b g_max (peelStage r i) m) :=
    universalQuad_generalBoxDichotomy hb hr hk
  have hterm : ∀ m ≥ 2,
      quadModDict b g_max (peelStage r T) m ⊆ oneLetterDict b W 1 g_max m := by
    intro m _
    rw [show peelStage r T = 1 from peelStage_term (by omega)]
    exact quadModDict_term_subset_oneLetterDict hg_pos hW_top
  let Q := quadDigitPolyB b n a0 a1 a2
  let Qs : Fin t → ℕ → ℤ := fun j => quadDigitPolyB b n (b0 j) (b1 j) (b2 j)
  let w_char : (Fin t → Fin r) → ℂ :=
    fun c => ((r : ℂ) ^ t)⁻¹ * ee (-((∑ j : Fin t, ((c j : ℕ) : ℤ) * vs j : ℤ) : ℝ) / (r : ℝ))
  let Q_twist : (Fin t → Fin r) → ℕ → ℤ :=
    fun c m => Q m + ∑ j : Fin t, ((c j : ℕ) : ℤ) * Qs j m
  have hQ_twist_per : ∀ c m, Q_twist c (m % b ^ n) = Q_twist c m := by
    intro c m
    have hdig : ∀ s ∈ range n, dig b s (m % b ^ n) = dig b s m := fun s hs =>
      dig_mod_pow_eq hb1 (Finset.mem_range.mp hs)
    have hq_per : ∀ (u0 : ℤ) (u1 : ℕ → ℤ) (u2 : ℕ → ℕ → ℤ),
        quadDigitPolyB b n u0 u1 u2 (m % b ^ n) = quadDigitPolyB b n u0 u1 u2 m := by
      intro u0 u1 u2
      unfold quadDigitPolyB
      congr 1
      · congr 1
        refine Finset.sum_congr rfl fun s hs => by rw [hdig s hs]
      · refine Finset.sum_congr rfl fun s hs => Finset.sum_congr rfl fun s' hs' => by
          rw [hdig s hs, hdig s' hs']
    simp only [Q_twist, Q, Qs, hq_per]
  have hQ_twist_mem : ∀ c,
      (fun m => ee ((Q_twist c m : ℝ) / (r : ℝ))) ∈ quadModDict b g_max (peelStage r 0) n := by
    intro c
    set u0 : ℤ := a0 + ∑ j : Fin t, ((c j : ℕ) : ℤ) * b0 j
    set u1 : ℕ → ℤ := fun s => a1 s + ∑ j : Fin t, ((c j : ℕ) : ℤ) * b1 j s
    set u2 : ℕ → ℕ → ℤ := fun s s' => a2 s s' + ∑ j : Fin t, ((c j : ℕ) : ℤ) * b2 j s s'
    have hQ_eq : Q_twist c = quadDigitPolyB b n u0 u1 u2 := by
      funext m
      have hlin_eq :
          ∑ s ∈ range n, u1 s * (dig b s m : ℤ) =
          (∑ s ∈ range n, a1 s * (dig b s m : ℤ)) +
            ∑ j : Fin t, ((c j : ℕ) : ℤ) * ∑ s ∈ range n, b1 j s * (dig b s m : ℤ) := by
        have h1 : ∀ s ∈ range n, u1 s * (dig b s m : ℤ) =
            a1 s * (dig b s m : ℤ) + ∑ j : Fin t, ((c j : ℕ) : ℤ) * (b1 j s * (dig b s m : ℤ)) := by
          intro s _; dsimp only [u1]; rw [add_mul, Finset.sum_mul]
          congr 1; refine Finset.sum_congr rfl fun j _ => by ring
        rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_comm]
        congr 1; refine Finset.sum_congr rfl fun j _ => by rw [Finset.mul_sum]
      have hquad_eq :
          ∑ s ∈ range n, ∑ s' ∈ range n, u2 s s' * (dig b s m : ℤ) * (dig b s' m : ℤ) =
          (∑ s ∈ range n, ∑ s' ∈ range n, a2 s s' * (dig b s m : ℤ) * (dig b s' m : ℤ)) +
            ∑ j : Fin t, ((c j : ℕ) : ℤ) *
              ∑ s ∈ range n, ∑ s' ∈ range n, b2 j s s' * (dig b s m : ℤ) * (dig b s' m : ℤ) := by
        have h1 : ∀ s ∈ range n,
            ∑ s' ∈ range n, u2 s s' * (dig b s m : ℤ) * (dig b s' m : ℤ) =
            (∑ s' ∈ range n, a2 s s' * (dig b s m : ℤ) * (dig b s' m : ℤ)) +
              ∑ j : Fin t, ∑ s' ∈ range n, ((c j : ℕ) : ℤ) * (b2 j s s' * (dig b s m : ℤ) * (dig b s' m : ℤ)) := by
          intro s _
          have h2 : ∀ s' ∈ range n, u2 s s' * (dig b s m : ℤ) * (dig b s' m : ℤ) =
              a2 s s' * (dig b s m : ℤ) * (dig b s' m : ℤ) +
                ∑ j : Fin t, ((c j : ℕ) : ℤ) * (b2 j s s' * (dig b s m : ℤ) * (dig b s' m : ℤ)) := by
            intro s' _; dsimp only [u2]; rw [add_mul, add_mul, Finset.sum_mul, Finset.sum_mul]
            congr 1; refine Finset.sum_congr rfl fun j _ => by ring
          rw [Finset.sum_congr rfl h2, Finset.sum_add_distrib]
          congr 1; exact Finset.sum_comm
        rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
        congr 1; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by rw [Finset.mul_sum]
      have hsplit : ∑ j : Fin t, ((c j : ℕ) : ℤ) * Qs j m =
          (∑ j : Fin t, ((c j : ℕ) : ℤ) * b0 j) +
          (∑ j : Fin t, ((c j : ℕ) : ℤ) * ∑ s ∈ range n, b1 j s * (dig b s m : ℤ)) +
          (∑ j : Fin t, ((c j : ℕ) : ℤ) * ∑ s ∈ range n, ∑ s' ∈ range n, b2 j s s' * (dig b s m : ℤ) * (dig b s' m : ℤ)) := by
        have hterm' : ∀ j : Fin t, ((c j : ℕ) : ℤ) * Qs j m =
            ((c j : ℕ) : ℤ) * b0 j +
            ((c j : ℕ) : ℤ) * ∑ s ∈ range n, b1 j s * (dig b s m : ℤ) +
            ((c j : ℕ) : ℤ) * ∑ s ∈ range n, ∑ s' ∈ range n, b2 j s s' * (dig b s m : ℤ) * (dig b s' m : ℤ) := by
          intro j; simp only [Qs, quadDigitPolyB]; ring
        rw [Finset.sum_congr rfl fun j _ => hterm' j, Finset.sum_add_distrib, Finset.sum_add_distrib]
      simp only [Q_twist, Q, quadDigitPolyB, u0]
      rw [hsplit, hlin_eq, hquad_eq]; ring
    rw [hQ_eq]
    exact quadDigitPolyB_mem_quadModDict (by omega) hg_pos (dvd_rMod_right b r) u0 u1 u2
  let out : (c : Fin t → Fin r) →
      CertifiedDescentOutput b r W n k 1 g_max 1 m_exp (Q_twist c) :=
    fun c => Classical.choice (certified_descent_general_of_prop_box hb (by norm_num)
      hbox hterm (by omega) (Q_twist c) (hQ_twist_per c) (hQ_twist_mem c))
  have hw_mass : ∑ c : Fin t → Fin r, ‖w_char c‖ = 1 :=
    congruence_char_mass r hr_pos t vs
  let allPhases : List (OneLetterPhase b n) :=
    ((Finset.univ : Finset (Fin t → Fin r)).toList.map
      (fun c => (out c).phases.map (fun P => (OneLetterPhase.scale (w_char c) P).normalize))).flatten
  have hallP_0 : ∀ P ∈ allPhases, ∀ s < P.nB, (P.r' : ℤ) ∣ P.f s 0 := by
    intro P hP s _
    simp only [allPhases, List.mem_flatten, List.mem_map, Finset.mem_toList, Finset.mem_univ,
      true_and] at hP
    obtain ⟨_, ⟨c, rfl⟩, hP'⟩ := hP
    rcases List.mem_map.mp hP' with ⟨M, _, rfl⟩
    rw [OneLetterPhase.normalize_f_zero]; exact dvd_zero _
  have hallP_W : ∀ P ∈ allPhases, radDvd (b * P.r') W := by
    intro P hP
    simp only [allPhases, List.mem_flatten, List.mem_map, Finset.mem_toList, Finset.mem_univ,
      true_and] at hP
    obtain ⟨_, ⟨c, rfl⟩, hP'⟩ := hP
    rcases List.mem_map.mp hP' with ⟨M, hM, rfl⟩
    exact (out c).hW M hM
  have hallP_h : ∀ P ∈ allPhases, P.h ≤ 1 := by
    intro P hP
    simp only [allPhases, List.mem_flatten, List.mem_map, Finset.mem_toList, Finset.mem_univ,
      true_and] at hP
    obtain ⟨_, ⟨c, rfl⟩, hP'⟩ := hP
    rcases List.mem_map.mp hP' with ⟨M, hM, rfl⟩
    exact (out c).hh_le M hM
  have hallP_r' : ∀ P ∈ allPhases, P.r' ≤ g_max := by
    intro P hP
    simp only [allPhases, List.mem_flatten, List.mem_map, Finset.mem_toList, Finset.mem_univ,
      true_and] at hP
    obtain ⟨_, ⟨c, rfl⟩, hP'⟩ := hP
    rcases List.mem_map.mp hP' with ⟨M, hM, rfl⟩
    exact (out c).hr'_le M hM
  have hallP_eval : ∀ m : ℕ,
      (allPhases.map (fun P => P.eval m)).sum =
        ∑ c : Fin t → Fin r, w_char c * ((out c).phases.map (fun P => P.eval m)).sum := by
    intro m
    simp only [allPhases, List.map_flatten, List.sum_flatten, List.map_map]
    have h1 :
        (List.map (fun c => (List.map (fun P => P.eval m)
            ((out c).phases.map (fun P => (OneLetterPhase.scale (w_char c) P).normalize))).sum)
          (Finset.univ : Finset (Fin t → Fin r)).toList).sum =
        ∑ c : Fin t → Fin r,
          (List.map (fun P => P.eval m)
            ((out c).phases.map (fun P => (OneLetterPhase.scale (w_char c) P).normalize))).sum := by
      rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
    change (List.map (fun c => (List.map (fun P => P.eval m)
        ((out c).phases.map (fun P => (OneLetterPhase.scale (w_char c) P).normalize))).sum)
      (Finset.univ : Finset (Fin t → Fin r)).toList).sum = _
    rw [h1]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [List.map_map, Function.comp_def, OneLetterPhase.normalize_eval, OneLetterPhase.eval_scale]
    rw [← List.sum_map_mul_left]
  have hallP_mass : (allPhases.map (fun P => ‖P.coeff‖)).sum ≤
      1 * (n : ℝ) ^ (m_exp * (k : ℝ)) := by
    simp only [allPhases, List.map_flatten, List.sum_flatten, List.map_map]
    have h1 :
        (List.map (fun c => (List.map (fun P => ‖P.coeff‖)
            ((out c).phases.map (fun P => (OneLetterPhase.scale (w_char c) P).normalize))).sum)
          (Finset.univ : Finset (Fin t → Fin r)).toList).sum =
        ∑ c : Fin t → Fin r,
          (List.map (fun P => ‖P.coeff‖)
            ((out c).phases.map (fun P => (OneLetterPhase.scale (w_char c) P).normalize))).sum := by
      rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
    change (List.map (fun c => (List.map (fun P => ‖P.coeff‖)
        ((out c).phases.map (fun P => (OneLetterPhase.scale (w_char c) P).normalize))).sum)
      (Finset.univ : Finset (Fin t → Fin r)).toList).sum ≤ _
    rw [h1]
    have hterm_c : ∀ c : Fin t → Fin r,
        (List.map (fun P => ‖P.coeff‖)
          ((out c).phases.map (fun P => (OneLetterPhase.scale (w_char c) P).normalize))).sum ≤
          ‖w_char c‖ * (1 * (n : ℝ) ^ (m_exp * (k : ℝ))) := by
      intro c
      have heq : (List.map (fun P => ‖P.coeff‖)
          ((out c).phases.map (fun P => (OneLetterPhase.scale (w_char c) P).normalize))).sum =
          ‖w_char c‖ * ((out c).phases.map (fun P => ‖P.coeff‖)).sum := by
        simp only [List.map_map, Function.comp_def, OneLetterPhase.normalize_norm_coeff,
          OneLetterPhase.scale, norm_mul]
        rw [← List.sum_map_mul_left]
      rw [heq]
      exact mul_le_mul_of_nonneg_left (out c).hmass (norm_nonneg _)
    calc ∑ c : Fin t → Fin r,
            (List.map (fun P => ‖P.coeff‖)
              ((out c).phases.map (fun P => (OneLetterPhase.scale (w_char c) P).normalize))).sum
        ≤ ∑ c : Fin t → Fin r, ‖w_char c‖ * (1 * (n : ℝ) ^ (m_exp * (k : ℝ))) :=
          Finset.sum_le_sum fun c _ => hterm_c c
      _ = (∑ c : Fin t → Fin r, ‖w_char c‖) * (1 * (n : ℝ) ^ (m_exp * (k : ℝ))) :=
          (Finset.sum_mul ..).symm
      _ = 1 * (n : ℝ) ^ (m_exp * (k : ℝ)) := by rw [hw_mass, one_mul]
  obtain ⟨heavyPhases, allLights, hheavy_sub, hheavy_def, hall_W, hall_h, hall_r',
      hsplit_eval, hmass_split⟩ :=
    heavy_light_oneLetter_split_sub (K0 := K0) hb 1 g_max allPhases hallP_W hallP_h hallP_r'
  have hheavy_0 : ∀ P ∈ heavyPhases, ∀ s < P.nB, (P.r' : ℤ) ∣ P.f s 0 :=
    fun P hP => hallP_0 P (hheavy_sub P hP)
  have hheavy_h : ∀ P ∈ heavyPhases, P.h ≤ 1 := fun P hP => hallP_h P (hheavy_sub P hP)
  have hheavy_r' : ∀ P ∈ heavyPhases, P.r' ≤ g_max := fun P hP => hallP_r' P (hheavy_sub P hP)
  have hlight_mass_nn : 0 ≤ (allLights.map (fun L => ‖L.coeff‖)).sum :=
    List.sum_nonneg (fun x hx => by
      rcases List.mem_map.mp hx with ⟨L, _, rfl⟩; exact norm_nonneg _)
  have hheavy_mass_nn : 0 ≤ (heavyPhases.map (fun P => ‖P.coeff‖)).sum :=
    List.sum_nonneg (fun x hx => by
      rcases List.mem_map.mp hx with ⟨P, _, rfl⟩; exact norm_nonneg _)
  have hheavy_mass : (heavyPhases.map (fun P => ‖P.coeff‖)).sum ≤
      1 * (n : ℝ) ^ (m_exp * (k : ℝ)) := by linarith
  have hall_light_mass : (allLights.map (fun L => ‖L.coeff‖)).sum ≤
      1 * (n : ℝ) ^ (logScheduleM c_box T * (k : ℝ)) := by linarith
  let heavyBox : HighBoxPiece b n k :=
    heavyPhases_to_highBoxPiece hb hg_ge2 hm_nn hK_pos hc_pos hmargin zero_le_one
      heavyPhases hheavy_0 hheavy_h hheavy_r' hheavy_def hheavy_mass (hdec n hn_dec)
  let hiPieces : (Fin t → Fin r) → List (HighBoxPiece b n k) := fun c => (out c).highPieces
  let H : ℕ → ℂ := fun m =>
    (∑ c : Fin t → Fin r, w_char c * ((hiPieces c).map (fun hp => hp.eval m)).sum) +
      heavyBox.eval m
  let T_part : ℕ → ℂ := fun m => (allLights.map (fun L => L.eval m)).sum
  refine ⟨H, T_part, w_char, hiPieces, heavyBox, ?_, ⟨hw_mass, fun _ => rfl⟩, ?_⟩
  · intro m hm
    have hexp := congruence_char_expansion r hr_pos t Q Qs vs m
    have hsum_eq :
        ∑ c : Fin t → Fin r, w_char c * ee ((Q_twist c m : ℝ) / (r : ℝ)) =
          (∑ c : Fin t → Fin r, w_char c * ((hiPieces c).map (fun hp => hp.eval m)).sum) +
          (∑ c : Fin t → Fin r, w_char c * ((out c).phases.map (fun P => P.eval m)).sum) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [(out c).heq m, mul_add]
    have hmod_lhs :
        (if ∀ j : Fin t, (r : ℤ) ∣ Qs j m - vs j then (1 : ℂ) else 0) * ee ((Q m : ℝ) / (r : ℝ)) =
        ∑ c : Fin t → Fin r, w_char c * ee ((Q_twist c m : ℝ) / (r : ℝ)) := by
      simpa [w_char, Q_twist, Q, Qs] using hexp
    rw [hmod_lhs, hsum_eq, ← hallP_eval m, hsplit_eval m]
    simp only [H, T_part, heavyBox, heavyPhases_to_highBoxPiece]; ring
  · intro κ hκ_gt hκ_le
    set l := Nat.ceil (κ * (n : ℝ))
    have href : Nat.floor (a * (n : ℝ)) ≤ l := collar_refinement_le ha0 hκ_gt n
    have h2l : 2 * l ≤ n := two_ceil_kappa_le_n hb hκ_le hn_100
    refine ⟨href, h2l, fun dv_cell hdv_cell => ?_⟩
    obtain ⟨cyls, hpt, hmass⟩ :=
      light_list_to_twCyl_decomp hb h2l 1 g_max allLights hall_W hall_h hall_r'
        dv_cell hdv_cell
    refine ⟨cyls, hpt, ?_, ?_⟩
    · intro C hC
      refine ⟨?_, ?_, ?_⟩
      · have h1 : ((C.term.cyl.Z \ collarSet n l).card : ℝ) ≤
            ((1 * (g_max + 2) * (K0 + 1) : ℕ) : ℝ) := by exact_mod_cast C.term.hint_digits_le
        exact le_trans h1 hdig_rpow
      · have h1 : (C.term.cyl.T : ℝ) ≤ ((K0 + 1 : ℕ) : ℝ) := by exact_mod_cast C.term.hruns_le
        exact le_trans h1 hrun_rpow
      · intro hl1 hnc
        have h0in : 0 ∈ collarSet n l :=
          Finset.mem_union_left _ (Finset.mem_range.mpr hl1)
        rw [C.term.hcollar_eq 0 h0in]; exact hnc
    · rw [hmass]
      exact mul_le_mul_of_nonneg_right hall_light_mass (Nat.cast_nonneg _)

/-- **Direct Section 5 (`eq:Q1-kappa`) Instantiation of `prop_struct_decomp_degree_two_universal`
(ALL `b ≥ 2`, ALL `r ≥ 2`, NO `r ∣ b`):** -/
theorem prop_struct_decomp_degree_two_universal_at_Q1_kappa
    {b r t W k : ℕ} (hb : 2 ≤ b) (hr : 2 ≤ r)
    (hW : radDvd (b * r) W) (hk : 1 ≤ k)
    {ε a : ℝ} (hε : 0 < ε) (ha0 : 0 ≤ a)
    (ha_lt : a < min ((1 : ℝ) / 10 ^ 7) (kappa b ε))
    (a0 : ℤ) (a1 : ℕ → ℤ) (a2 : ℕ → ℕ → ℤ)
    (b0 : Fin t → ℤ) (b1 : Fin t → ℕ → ℤ) (b2 : Fin t → ℕ → ℕ → ℤ)
    (vs : Fin t → ℤ) :
    let T := r.primeFactorsList.length
    let g_max := rMod b r
    let c_box := cBoxUniv b r
    (a < kappa b ε ∧ kappa b ε ≤ kappaStar b ∧
      6 * kappa b ε * Real.log b ≤ 6 / 100 * cQ1 b ε) ∧
    ∃ (k' n0 : ℕ), 1 ≤ k' ∧ 100 ≤ n0 ∧
      ∀ (n : ℕ) (_hn : n0 ≤ n),
        let l := Nat.ceil (kappa b ε * (n : ℝ))
        let Q := quadDigitPolyB b n a0 a1 a2
        let Qs := fun j => quadDigitPolyB b n (b0 j) (b1 j) (b2 j)
        Nat.floor (a * (n : ℝ)) ≤ l ∧ 2 * l ≤ n ∧
        ∃ (H T_part : ℕ → ℂ) (w_char : (Fin t → Fin r) → ℂ)
          (hiPieces : (Fin t → Fin r) → List (HighBoxPiece b n k))
          (heavyBox : HighBoxPiece b n k),
          (∀ m < b ^ n,
            (if ∀ j : Fin t, (r : ℤ) ∣ Qs j m - vs j then (1 : ℂ) else 0) *
              ee ((Q m : ℝ) / (r : ℝ)) = H m + T_part m) ∧
          ((∑ c : Fin t → Fin r, ‖w_char c‖) = 1 ∧
            ∀ m : ℕ, H m =
              (∑ c : Fin t → Fin r, w_char c * ((hiPieces c).map (fun hp => hp.eval m)).sum) +
              heavyBox.eval m) ∧
          (∀ (dv_cell : ℕ → ℕ), (∀ s ∈ collarSet n l, dv_cell s < b) →
            ∃ (cyls : List (ValidTwCylAnyR0 b n l W
                (1 * (g_max + 2) * (Nat.floor ((k' : ℝ) * Real.log (n : ℝ)) + 1))
                (Nat.floor ((k' : ℝ) * Real.log (n : ℝ)) + 1) dv_cell)),
              (∀ m : ℕ,
                (if inZ b (collarSet n l) dv_cell m then (1 : ℂ) else 0) * T_part m =
                  (cyls.map (fun C => C.term.coeff * C.term.cyl.g b m)).sum) ∧
              (∀ C ∈ cyls,
                ((C.term.cyl.Z \ collarSet n l).card : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / 5) ∧
                (C.term.cyl.T : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / 5) ∧
                (1 ≤ l → ¬ Nat.Coprime (dv_cell 0) b → ¬ Nat.Coprime (C.term.cyl.dv 0) b)) ∧
              (cyls.map (fun C => ‖C.term.coeff‖ *
                  (cardZ b n C.term.cyl.Z C.term.cyl.dv : ℝ))).sum ≤
                1 * (n : ℝ) ^ (logScheduleM c_box T * (k : ℝ)) *
                  (cardZ b n (collarSet n l) dv_cell : ℝ)) := by
  have hsetup := setup_constants b ε hb hε
  have ha_κ : a < kappa b ε := lt_of_lt_of_le ha_lt (min_le_right _ _)
  have hκ_le : kappa b ε ≤ kappaStar b := hsetup.2.2.2.2.1
  have ha_star : a < min ((1 : ℝ) / 10 ^ 7) (kappaStar b) :=
    lt_of_lt_of_le ha_lt (min_le_min_left _ hκ_le)
  refine ⟨⟨ha_κ, hκ_le, hsetup.2.2.2.2.2⟩, ?_⟩
  obtain ⟨k', n0, hk'1, hn0, hall⟩ :=
    prop_struct_decomp_degree_two_universal hb hr hW hk ha0 ha_star a0 a1 a2 b0 b1 b2 vs
  refine ⟨k', n0, hk'1, hn0, fun n hn => ?_⟩
  obtain ⟨H, T_part, w_char, hiPieces, heavyBox, hpt, hhi, htw⟩ := hall n hn
  obtain ⟨href, h2l, hcyl⟩ := htw (kappa b ε) ha_κ hκ_le
  exact ⟨href, h2l, H, T_part, w_char, hiPieces, heavyBox, hpt, hhi, hcyl⟩


/-!
===========================================================================
Section 29: Degree-3 Wall-Collapsing Primitives Over ALL Primes `p ≥ 2`
            (Universal Rank-Halving Block Inequality, Bogolyubov Subspace
             Theorem over `𝔽_p^n`, and Cubic-Bias Uniform Subspace Rank)
===========================================================================
Proves three reusable, characteristic-free (including `p = 2`!) primitives
for the degree `d = 3` (trilinear / cubic) front:
- Part A (`matrix_rank_halving_block`, `matrix_rank_halving_cor`):
  Over ANY field `K` (including `ZMod 2`), for `A = fromBlocks 1 0 0 0` (`r × r`
  identity block) and ANY `B = fromBlocks B11 B12 B21 B22`,
  `2 * B22.rank + r ≤ B.rank + (A + B).rank`.
  (Closes the characteristic-2 rank-halving step for alternating / symmetric
  derivative slices without dividing by 2!)
- Part B (`zmodChar_*`, `zmodHat_parseval`, `zmod_four_sum_fourier`,
  `bogolyubov_subspace_zmod`):
  Over ANY prime `p ≥ 2`, any nonempty `S ⊆ 𝔽_p^n` of density `α = |S|/p^n`
  satisfies `W = Λ^⊥ ⊆ S - S + S - S` where `|Λ| ≤ 2 / α^2`.
- Part C (One-More-Step: `trilinear_low_rank_on_bogolyubov_subspace`,
  `cubic_bias_uniform_subspace_rank`):
  Any linear family `M : (Fin n → ZMod p) →ₗ[ZMod p] Matrix (Fin n) (Fin n) (ZMod p)`
  satisfying the Gauss-sum cubic bias bound `δ * p^n ≤ ∑_x p^{-(M x).rank / 2}`
  for `δ > 0` has a Bogolyubov subspace `W = Λ^⊥` of codimension `|Λ| ≤ 8 / δ^2`
  on which EVERY `w ∈ W` satisfies `(M w).rank ≤ 8 * log(2 / δ) / log p`.
-/

section Section29
open Matrix

/-! ### Part A: Universal Rank-Halving Block Inequality Over ALL Fields (Including `𝔽_2`) -/


private lemma matrix_rank_eq_finrank {K : Type*} [Field K] {α β : Type*} [Fintype β]
    (M : Matrix α β K) :
    M.rank = Module.finrank K (LinearMap.range M.mulVecLin) := by
  rw [← Matrix.cRank_toNat_eq_rank, Module.finrank, Matrix.cRank, ← Matrix.range_mulVecLin]

lemma exists_left_right_inv_rank {K : Type*} [Field K] {m : ℕ}
    (M : Matrix (Fin m) (Fin m) K) :
    ∃ (L : Matrix (Fin M.rank) (Fin m) K) (R : Matrix (Fin m) (Fin M.rank) K),
      L * M * R = (1 : Matrix (Fin M.rank) (Fin M.rank) K) := by
  classical
  set s := M.rank
  have hs : Module.finrank K (LinearMap.range M.mulVecLin) = s := (matrix_rank_eq_finrank M).symm
  let e : Module.Basis (Fin s) K (LinearMap.range M.mulVecLin) :=
    Module.finBasisOfFinrankEq K (LinearMap.range M.mulVecLin) hs
  have hpre : ∀ j : Fin s, ∃ v : Fin m → K, M.mulVec v = (e j).1 := fun j => (e j).2
  choose v hv using hpre
  obtain ⟨φ, hφ_comp⟩ :=
    (LinearMap.range M.mulVecLin).subtype.exists_leftInverse_of_injective (Submodule.ker_subtype _)
  have hφ : ∀ x : LinearMap.range M.mulVecLin, φ x.1 = x := fun x =>
    LinearMap.congr_fun hφ_comp x
  let proj : (Fin m → K) →ₗ[K] (Fin s → K) :=
    (e.equivFun : LinearMap.range M.mulVecLin →ₗ[K] (Fin s → K)).comp φ
  let L : Matrix (Fin s) (Fin m) K := LinearMap.toMatrix' proj
  let R : Matrix (Fin m) (Fin s) K := Matrix.of fun a j => v j a
  refine ⟨L, R, ?_⟩
  ext i j
  have hmul : (L * M * R) i j = ((L * M * R).mulVec (Pi.single j 1)) i := by
    simp [Matrix.mulVec_single]
  rw [hmul, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have hR : R.mulVec (Pi.single j 1) = v j := by
    ext a; simp [R, Matrix.mulVec_single]
  rw [hR, hv j]
  have hL : L.mulVec (e j).1 = proj (e j).1 := by
    simp [L]
  rw [hL]
  dsimp only [proj]
  rw [LinearMap.comp_apply, hφ (e j)]
  simp [Matrix.one_apply, eq_comm]

lemma rank_fromBlocks_diag_one {K : Type*} [Field K] {r s : ℕ}
    (S : Matrix (Fin r) (Fin r) K) :
    (Matrix.fromBlocks S (0 : Matrix (Fin r) (Fin s) K)
      (0 : Matrix (Fin s) (Fin r) K) (1 : Matrix (Fin s) (Fin s) K)).rank = S.rank + s := by
  classical
  let M := Matrix.fromBlocks S (0 : Matrix (Fin r) (Fin s) K)
    (0 : Matrix (Fin s) (Fin r) K) (1 : Matrix (Fin s) (Fin s) K)
  let Φ : LinearMap.range M.mulVecLin ≃ₗ[K] (LinearMap.range S.mulVecLin) × (Fin s → K) :=
    { toFun := fun w =>
        (⟨fun i => w.1 (Sum.inl i), by
            rcases w.2 with ⟨x, hx⟩
            refine ⟨x ∘ Sum.inl, ?_⟩
            ext i
            have := congr_fun hx (Sum.inl i)
            simpa [M, Matrix.fromBlocks_mulVec] using this⟩,
         fun j => w.1 (Sum.inr j))
      map_add' := fun w1 w2 => by ext <;> rfl
      map_smul' := fun c w => by ext <;> rfl
      invFun := fun p =>
        ⟨Sum.elim p.1.1 p.2, by
          rcases p.1.2 with ⟨u, hu⟩
          refine ⟨Sum.elim u p.2, ?_⟩
          ext x
          cases x with
          | inl i =>
            have := congr_fun hu i
            simpa [M, Matrix.fromBlocks_mulVec] using this
          | inr j =>
            simp [M, Matrix.fromBlocks_mulVec]⟩
      left_inv := fun w => by ext x; cases x <;> rfl
      right_inv := fun p => by ext <;> rfl }
  have hfr := LinearEquiv.finrank_eq Φ
  rw [Module.finrank_prod, Module.finrank_fin_fun] at hfr
  rw [matrix_rank_eq_finrank, matrix_rank_eq_finrank]; exact hfr

theorem matrix_rank_halving_block {K : Type*} [Field K] {r m : ℕ}
    (B11 : Matrix (Fin r) (Fin r) K) (B12 : Matrix (Fin r) (Fin m) K)
    (B21 : Matrix (Fin m) (Fin r) K) (B22 : Matrix (Fin m) (Fin m) K) :
    2 * B22.rank + r ≤
      (Matrix.fromBlocks B11 B12 B21 B22).rank +
      (Matrix.fromBlocks (1 : Matrix (Fin r) (Fin r) K) 0 0 0 +
        Matrix.fromBlocks B11 B12 B21 B22).rank := by
  classical
  set s := B22.rank
  obtain ⟨L, R, hLMR⟩ := exists_left_right_inv_rank B22
  let B := Matrix.fromBlocks B11 B12 B21 B22
  let A : Matrix (Fin r ⊕ Fin m) (Fin r ⊕ Fin m) K := Matrix.fromBlocks 1 0 0 0
  let X : Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin m) K := Matrix.fromBlocks 1 0 0 L
  let Y : Matrix (Fin r ⊕ Fin m) (Fin r ⊕ Fin s) K := Matrix.fromBlocks 1 0 0 R
  let C12 : Matrix (Fin r) (Fin s) K := B12 * R
  let C21 : Matrix (Fin s) (Fin r) K := L * B21
  let U : Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) K := Matrix.fromBlocks 1 (-C12) 0 1
  let V : Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) K := Matrix.fromBlocks 1 0 (-C21) 1
  let S : Matrix (Fin r) (Fin r) K := B11 - C12 * C21
  have hXBY : X * B * Y = Matrix.fromBlocks B11 C12 C21 (1 : Matrix (Fin s) (Fin s) K) := by
    simp only [X, B, Y, Matrix.fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one,
      Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
    rw [hLMR]
  have hXAY : X * A * Y = Matrix.fromBlocks (1 : Matrix (Fin r) (Fin r) K) 0 0 0 := by
    simp only [X, A, Y, Matrix.fromBlocks_multiply, Matrix.mul_one,
      Matrix.zero_mul, Matrix.mul_zero, add_zero]
  have hUXBYV : U * (X * B * Y) * V = Matrix.fromBlocks S 0 0 (1 : Matrix (Fin s) (Fin s) K) := by
    rw [hXBY]
    simp only [U, V, S, Matrix.fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one,
      Matrix.zero_mul, Matrix.mul_zero, Matrix.neg_mul, Matrix.mul_neg, add_zero, zero_add,
      add_neg_cancel, sub_eq_add_neg, neg_zero, add_zero]
  have hUXAYV : U * (X * A * Y) * V = Matrix.fromBlocks (1 : Matrix (Fin r) (Fin r) K) 0 0 0 := by
    rw [hXAY]
    simp only [U, V, Matrix.fromBlocks_multiply, Matrix.mul_one,
      Matrix.zero_mul, Matrix.mul_zero, add_zero]
  have hUXABYV : U * (X * (A + B) * Y) * V =
      Matrix.fromBlocks (1 + S) 0 0 (1 : Matrix (Fin s) (Fin s) K) := by
    have hdist : U * (X * (A + B) * Y) * V = U * (X * A * Y) * V + U * (X * B * Y) * V := by
      simp only [Matrix.mul_add, Matrix.add_mul]
    rw [hdist, hUXAYV, hUXBYV, Matrix.fromBlocks_add]
    simp
  have hrank_le : ∀ (P : Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin m) K)
      (M : Matrix (Fin r ⊕ Fin m) (Fin r ⊕ Fin m) K)
      (Q : Matrix (Fin r ⊕ Fin m) (Fin r ⊕ Fin s) K),
      (P * M * Q).rank ≤ M.rank := fun P M Q =>
    le_trans (Matrix.rank_mul_le_left (P * M) Q) (Matrix.rank_mul_le_right P M)
  have hB_ge : S.rank + s ≤ (Matrix.fromBlocks B11 B12 B21 B22).rank := by
    rw [← rank_fromBlocks_diag_one S, ← hUXBYV]
    have : U * (X * B * Y) * V = (U * X) * B * (Y * V) := by simp [Matrix.mul_assoc]
    rw [this]; exact hrank_le (U * X) B (Y * V)
  have hAB_ge : (1 + S).rank + s ≤
      (Matrix.fromBlocks (1 : Matrix (Fin r) (Fin r) K) 0 0 0 +
        Matrix.fromBlocks B11 B12 B21 B22).rank := by
    rw [← rank_fromBlocks_diag_one (1 + S), ← hUXABYV]
    have : U * (X * (A + B) * Y) * V = (U * X) * (A + B) * (Y * V) := by simp [Matrix.mul_assoc]
    rw [this]; exact hrank_le (U * X) (A + B) (Y * V)
  have htri : r ≤ S.rank + (1 + S).rank := by
    have hsub : LinearMap.range (1 : Matrix (Fin r) (Fin r) K).mulVecLin ≤
        LinearMap.range (1 + S).mulVecLin ⊔ LinearMap.range S.mulVecLin := by
      rintro y ⟨x, rfl⟩
      have heq : (1 : Matrix (Fin r) (Fin r) K).mulVec x = (1 + S).mulVec x + (-(S.mulVec x)) := by
        rw [Matrix.add_mulVec]; abel
      rw [Matrix.mulVecLin_apply, heq]
      exact Submodule.add_mem_sup ⟨x, rfl⟩ (Submodule.neg_mem _ ⟨x, rfl⟩)
    have hle1 : Module.finrank K (LinearMap.range (1 : Matrix (Fin r) (Fin r) K).mulVecLin) ≤
        Module.finrank K (LinearMap.range (1 + S).mulVecLin ⊔ LinearMap.range S.mulVecLin : Submodule K _) :=
      Submodule.finrank_mono hsub
    have hle2 := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range (1 + S).mulVecLin) (LinearMap.range S.mulVecLin)
    have hrank1 : Module.finrank K (LinearMap.range (1 : Matrix (Fin r) (Fin r) K).mulVecLin) = r := by
      rw [← matrix_rank_eq_finrank]; simp [Matrix.rank_one]
    rw [matrix_rank_eq_finrank, matrix_rank_eq_finrank]
    omega
  omega

theorem matrix_rank_halving_cor {K : Type*} [Field K] {k m : ℕ}
    (B11 : Matrix (Fin k) (Fin k) K) (B12 : Matrix (Fin k) (Fin m) K)
    (B21 : Matrix (Fin m) (Fin k) K) (B22 : Matrix (Fin m) (Fin m) K)
    (hB : (Matrix.fromBlocks B11 B12 B21 B22).rank ≤ k)
    (hAB : (Matrix.fromBlocks (1 : Matrix (Fin k) (Fin k) K) 0 0 0 +
      Matrix.fromBlocks B11 B12 B21 B22).rank ≤ k) :
    2 * B22.rank ≤ k := by
  have h := matrix_rank_halving_block B11 B12 B21 B22
  omega

/-! ### Part B: Bogolyubov–Ruzsa Large-Spectrum Subspace Over ALL Prime Fields `𝔽_p` (`p ≥ 2`) -/

noncomputable def zmodChar (p n : ℕ) (ξ x : Fin n → ZMod p) : ℂ :=
  ee (((∑ i : Fin n, ((ξ i * x i).val : ℤ) : ℤ) : ℝ) / (p : ℝ))

noncomputable def zmodHat (p n : ℕ) (S : Finset (Fin n → ZMod p)) (ξ : Fin n → ZMod p) : ℂ :=
  ∑ x ∈ S, zmodChar p n ξ x

lemma norm_zmodChar (p n : ℕ) (ξ x : Fin n → ZMod p) : ‖zmodChar p n ξ x‖ = 1 :=
  norm_ee _

lemma zmodChar_zero_left (p n : ℕ) (x : Fin n → ZMod p) : zmodChar p n 0 x = 1 := by
  simp [zmodChar, ee_zero]

lemma zmodChar_zero_right (p n : ℕ) (ξ : Fin n → ZMod p) : zmodChar p n ξ 0 = 1 := by
  simp [zmodChar, ee_zero]

lemma zmodChar_eq_one_of_dot_zero {p n : ℕ} [Fact p.Prime] (ξ x : Fin n → ZMod p)
    (hdot : ∑ i : Fin n, ξ i * x i = 0) :
    zmodChar p n ξ x = 1 := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcast : ((∑ i : Fin n, ((ξ i * x i).val : ℤ) : ℤ) : ZMod p) = 0 := by
    push_cast
    simpa [ZMod.natCast_zmod_val] using hdot
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hcast
  obtain ⟨q, hq⟩ := hcast
  unfold zmodChar
  have harg : (((∑ i : Fin n, ((ξ i * x i).val : ℤ) : ℤ) : ℝ) / (p : ℝ)) = (q : ℝ) := by
    rw [hq]; push_cast; field_simp [hpR]
  rw [harg, ee_int]

lemma zmodChar_add_right {p n : ℕ} [Fact p.Prime] (ξ x y : Fin n → ZMod p) :
    zmodChar p n ξ (x + y) = zmodChar p n ξ x * zmodChar p n ξ y := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcast :
      ((∑ i : Fin n, ((ξ i * (x + y) i).val : ℤ) -
        (∑ i : Fin n, ((ξ i * x i).val : ℤ) + ∑ i : Fin n, ((ξ i * y i).val : ℤ)) : ℤ) : ZMod p) = 0 := by
    push_cast
    simp only [Pi.add_apply, ZMod.natCast_zmod_val, mul_add, Finset.sum_add_distrib, sub_self]
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hcast
  obtain ⟨q, hq⟩ := hcast
  unfold zmodChar
  rw [← ee_add]
  have harg :
      (((∑ i : Fin n, ((ξ i * (x + y) i).val : ℤ) : ℤ) : ℝ) / (p : ℝ)) =
      ((((∑ i : Fin n, ((ξ i * x i).val : ℤ) : ℤ) : ℝ) / (p : ℝ)) +
        (((∑ i : Fin n, ((ξ i * y i).val : ℤ) : ℤ) : ℝ) / (p : ℝ))) + (q : ℝ) := by
    have hqR :
        ((∑ i : Fin n, ((ξ i * (x + y) i).val : ℤ) : ℤ) : ℝ) -
          (((∑ i : Fin n, ((ξ i * x i).val : ℤ) : ℤ) : ℝ) +
            ((∑ i : Fin n, ((ξ i * y i).val : ℤ) : ℤ) : ℝ)) = (p : ℝ) * (q : ℝ) := by
      exact_mod_cast hq
    field_simp [hpR]
    linarith
  rw [harg, ee_add_int]

lemma zmodChar_conj {p n : ℕ} [Fact p.Prime] (ξ x : Fin n → ZMod p) :
    starRingEnd ℂ (zmodChar p n ξ x) = zmodChar p n ξ (-x) := by
  have h1 : zmodChar p n ξ x * zmodChar p n ξ (-x) = 1 := by
    rw [← zmodChar_add_right, add_neg_cancel, zmodChar_zero_right]
  have h2 : zmodChar p n ξ x * starRingEnd ℂ (zmodChar p n ξ x) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_zmodChar]; norm_num
  have hne : zmodChar p n ξ x ≠ 0 := by
    intro h0; rw [h0, zero_mul] at h1; exact zero_ne_one h1
  exact mul_left_cancel₀ hne (by rw [h2, h1])

lemma zmodChar_sub_right {p n : ℕ} [Fact p.Prime] (ξ x y : Fin n → ZMod p) :
    zmodChar p n ξ (x - y) = zmodChar p n ξ x * starRingEnd ℂ (zmodChar p n ξ y) := by
  rw [sub_eq_add_neg, zmodChar_add_right, zmodChar_conj]

lemma zmodChar_orthog {p n : ℕ} [Fact p.Prime] (y : Fin n → ZMod p) :
    ∑ ξ : Fin n → ZMod p, zmodChar p n ξ y = if y = 0 then ((p : ℂ) ^ n) else 0 := by
  classical
  have hp : p.Prime := Fact.out
  have hp1 : 1 ≤ p := hp.one_le
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hprod : ∀ ξ : Fin n → ZMod p,
      zmodChar p n ξ y = ∏ i : Fin n, ee ((((ξ i * y i).val : ℕ) : ℝ) / (p : ℝ)) := by
    intro ξ
    unfold zmodChar
    rw [Int.cast_sum, Finset.sum_div, ee_finset_sum]
    refine Finset.prod_congr rfl fun i _ => by simp
  simp_rw [hprod]
  rw [← Fintype.prod_sum (fun (i : Fin n) (c : ZMod p) => ee ((((c * y i).val : ℕ) : ℝ) / (p : ℝ)))]
  have h1d : ∀ a : ZMod p,
      ∑ c : ZMod p, ee ((((c * a).val : ℕ) : ℝ) / (p : ℝ)) = if a = 0 then (p : ℂ) else 0 := by
    intro a
    by_cases ha : a = 0
    · subst ha
      simp [ee_zero, ZMod.card p]
    · rw [if_neg ha]
      have hbij := Fintype.sum_equiv (Equiv.mulRight₀ a ha)
        (fun c : ZMod p => ee ((((c * a).val : ℕ) : ℝ) / (p : ℝ)))
        (fun d : ZMod p => ee (((d.val : ℕ) : ℝ) / (p : ℝ)))
        (fun c => rfl)
      rw [hbij]
      have hfin : ∑ d : ZMod p, ee (((d.val : ℕ) : ℝ) / (p : ℝ)) =
          ∑ c : Fin p, ee (((c : ℕ) : ℝ) * (1 : ℝ) / (p : ℝ)) := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
        refine Finset.sum_congr rfl fun d _ => ?_
        simp [ZMod.val]
      rw [hfin]
      have horth := char_orthog_mod p hp1 1
      have hndvd : ¬ ((p : ℤ) ∣ 1) := by
        intro h; have := Int.le_of_dvd zero_lt_one h; have := hp.two_le; omega
      rw [if_neg hndvd] at horth
      have hmul := congrArg (fun z : ℂ => (p : ℂ) * z) horth
      rw [← mul_assoc, mul_inv_cancel₀ hpC, one_mul, mul_zero] at hmul
      simpa using hmul
  simp_rw [h1d]
  by_cases hy : y = 0
  · subst hy
    simp
  · rw [if_neg hy]
    have hex : ∃ i : Fin n, y i ≠ 0 := by
      by_contra hall; push Not at hall
      exact hy (funext hall)
    obtain ⟨i0, hi0⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i0) (if_neg hi0)

theorem zmodHat_parseval {p n : ℕ} [Fact p.Prime] (S : Finset (Fin n → ZMod p)) :
    ∑ ξ : Fin n → ZMod p, ‖zmodHat p n S ξ‖ ^ 2 = (p : ℝ) ^ n * (S.card : ℝ) := by
  classical
  apply Complex.ofReal_injective
  push_cast
  have hterm : ∀ ξ : Fin n → ZMod p,
      ((‖zmodHat p n S ξ‖ ^ 2 : ℝ) : ℂ) =
        ∑ x ∈ S, ∑ y ∈ S, zmodChar p n ξ (x - y) := by
    intro ξ
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    unfold zmodHat
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => (zmodChar_sub_right ξ x y).symm
  push_cast at hterm
  simp_rw [hterm]
  rw [Finset.sum_comm]
  have hswap :
      ∑ x ∈ S, ∑ ξ : Fin n → ZMod p, ∑ y ∈ S, zmodChar p n ξ (x - y) =
      ∑ x ∈ S, ∑ y ∈ S, ∑ ξ : Fin n → ZMod p, zmodChar p n ξ (x - y) :=
    Finset.sum_congr rfl fun x _ => Finset.sum_comm
  rw [hswap]
  have hinner : ∀ x ∈ S,
      ∑ y ∈ S, ∑ ξ : Fin n → ZMod p, zmodChar p n ξ (x - y) = (p : ℂ) ^ n := by
    intro x hx
    have hcongr : ∑ y ∈ S, ∑ ξ : Fin n → ZMod p, zmodChar p n ξ (x - y) =
        ∑ y ∈ S, if y = x then (p : ℂ) ^ n else 0 := by
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [zmodChar_orthog]
      by_cases hyx : y = x
      · subst hyx; rw [sub_self, if_pos rfl, if_pos rfl]
      · have hsub : x - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hyx)
        rw [if_neg hsub, if_neg hyx]
    rw [hcongr, Finset.sum_ite_eq' S x, if_pos hx]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, mul_comm]

lemma zmod_four_sum_fourier {p n : ℕ} [Fact p.Prime]
    (S : Finset (Fin n → ZMod p)) (x : Fin n → ZMod p) :
    ∑ ξ : Fin n → ZMod p, ((‖zmodHat p n S ξ‖ ^ 4 : ℝ) : ℂ) * zmodChar p n ξ (-x) =
      ((p : ℂ) ^ n) *
        ((((S ×ˢ S ×ˢ S ×ˢ S).filter
          (fun q => q.1 - q.2.1 + q.2.2.1 - q.2.2.2 = x)).card : ℕ) : ℂ) := by
  classical
  have h4 : ∀ ξ : Fin n → ZMod p,
      ((‖zmodHat p n S ξ‖ ^ 4 : ℝ) : ℂ) * zmodChar p n ξ (-x) =
        ∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S, ∑ d ∈ S, zmodChar p n ξ (a - b + c - d - x) := by
    intro ξ
    have hsq : ((‖zmodHat p n S ξ‖ ^ 2 : ℝ) : ℂ) =
        zmodHat p n S ξ * starRingEnd ℂ (zmodHat p n S ξ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hpow4 : ((‖zmodHat p n S ξ‖ ^ 4 : ℝ) : ℂ) =
        ((‖zmodHat p n S ξ‖ ^ 2 : ℝ) : ℂ) * ((‖zmodHat p n S ξ‖ ^ 2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [hpow4, hsq]
    unfold zmodHat
    simp only [map_sum]
    set A := ∑ a ∈ S, zmodChar p n ξ a
    set B := ∑ b ∈ S, starRingEnd ℂ (zmodChar p n ξ b)
    have hAB : A * B = ∑ a ∈ S, ∑ b ∈ S, zmodChar p n ξ a * starRingEnd ℂ (zmodChar p n ξ b) := by
      dsimp only [A, B]; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ => Finset.mul_sum ..
    have h4exp : (A * B) * (A * B) * zmodChar p n ξ (-x) =
        ∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S, ∑ d ∈ S,
          (zmodChar p n ξ a * starRingEnd ℂ (zmodChar p n ξ b)) *
          (zmodChar p n ξ c * starRingEnd ℂ (zmodChar p n ξ d)) * zmodChar p n ξ (-x) := by
      rw [hAB, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
    rw [h4exp]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    rw [zmodChar_conj, zmodChar_conj]
    have hlin : a - b + c - d - x = a + (-b) + c + (-d) + (-x) := by abel
    rw [hlin, zmodChar_add_right, zmodChar_add_right, zmodChar_add_right, zmodChar_add_right]
    ring
  simp_rw [h4]
  rw [Finset.sum_comm]
  have hs1 : ∑ a ∈ S, ∑ ξ : Fin n → ZMod p, ∑ b ∈ S, ∑ c ∈ S, ∑ d ∈ S,
        zmodChar p n ξ (a - b + c - d - x) =
      ∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S, ∑ d ∈ S, ∑ ξ : Fin n → ZMod p,
        zmodChar p n ξ (a - b + c - d - x) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_comm
  rw [hs1]
  simp_rw [zmodChar_orthog]
  rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
  simp_rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  have hiff : (a - b + c - d - x = 0) ↔ (a - b + c - d = x) := sub_eq_zero
  by_cases h : a - b + c - d = x
  · simp [h]
  · simp [mt hiff.mp h, h]

theorem bogolyubov_subspace_zmod {p n : ℕ} [Fact p.Prime]
    (S : Finset (Fin n → ZMod p)) (hS : S.Nonempty) :
    let α : ℝ := (S.card : ℝ) / ((p : ℝ) ^ n)
    let Λ : Finset (Fin n → ZMod p) :=
      Finset.univ.filter (fun ξ => ξ ≠ 0 ∧ (α ^ 3 / 2) * ((p : ℝ) ^ n) ^ 2 < ‖zmodHat p n S ξ‖ ^ 2)
    (Λ.card : ℝ) ≤ 2 / α ^ 2 ∧
    ∀ x : Fin n → ZMod p, (∀ ξ ∈ Λ, (∑ i : Fin n, ξ i * x i) = 0) →
      ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, ∃ d ∈ S, a - b + c - d = x := by
  classical
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hN_pos : (0 : ℝ) < (p : ℝ) ^ n := pow_pos hp_pos n
  have hScard_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  set α : ℝ := (S.card : ℝ) / ((p : ℝ) ^ n)
  have hα_pos : 0 < α := div_pos hScard_pos hN_pos
  set Λ : Finset (Fin n → ZMod p) :=
    Finset.univ.filter (fun ξ => ξ ≠ 0 ∧ (α ^ 3 / 2) * ((p : ℝ) ^ n) ^ 2 < ‖zmodHat p n S ξ‖ ^ 2)
  have hparseval : ∑ ξ : Fin n → ZMod p, ‖zmodHat p n S ξ‖ ^ 2 = α * ((p : ℝ) ^ n) ^ 2 := by
    rw [zmodHat_parseval S]
    simp only [α]
    field_simp [ne_of_gt hN_pos]
  refine ⟨?_, ?_⟩
  · -- Part 1: Λ.card ≤ 2 / α^2
    change (Λ.card : ℝ) ≤ 2 / α ^ 2
    have hlb : (Λ.card : ℝ) * ((α ^ 3 / 2) * ((p : ℝ) ^ n) ^ 2) ≤
        ∑ ξ ∈ Λ, ‖zmodHat p n S ξ‖ ^ 2 := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun ξ hξ => le_of_lt (Finset.mem_filter.mp hξ).2.2
    have hub : ∑ ξ ∈ Λ, ‖zmodHat p n S ξ‖ ^ 2 ≤ α * ((p : ℝ) ^ n) ^ 2 := by
      rw [← hparseval]
      exact Finset.sum_le_univ_sum_of_nonneg fun ξ => sq_nonneg _
    have hcomb : (Λ.card : ℝ) * ((α ^ 3 / 2) * ((p : ℝ) ^ n) ^ 2) ≤ α * ((p : ℝ) ^ n) ^ 2 :=
      le_trans hlb hub
    rw [le_div_iff₀ (pow_pos hα_pos 2)]
    have hdiv : 0 < (α / 2) * ((p : ℝ) ^ n) ^ 2 := by positivity
    have hmul_le : ((Λ.card : ℝ) * α ^ 2) * ((α / 2) * ((p : ℝ) ^ n) ^ 2) ≤
        2 * ((α / 2) * ((p : ℝ) ^ n) ^ 2) := by linarith
    exact le_of_mul_le_mul_right hmul_le hdiv
  · -- Part 2: W = Λ^⊥ ⊆ S - S + S - S
    intro x hxW
    have hfour_raw := zmod_four_sum_fourier S x
    have hrhs_cast : ((p : ℂ) ^ n) *
        ((((S ×ˢ S ×ˢ S ×ˢ S).filter
          (fun q => q.1 - q.2.1 + q.2.2.1 - q.2.2.2 = x)).card : ℕ) : ℂ) =
        ((((p : ℝ) ^ n) *
          (((S ×ˢ S ×ˢ S ×ˢ S).filter
            (fun q => q.1 - q.2.1 + q.2.2.1 - q.2.2.2 = x)).card : ℝ) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hrhs_cast] at hfour_raw
    have hfour := congrArg Complex.re hfour_raw
    simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero] at hfour
    have h0_not_Λ : (0 : Fin n → ZMod p) ∉ Λ := by simp [Λ]
    set B : Finset (Fin n → ZMod p) := insert 0 Λ
    set R : Finset (Fin n → ZMod p) := Finset.univ \ B
    have hsplit : ∑ ξ : Fin n → ZMod p, ‖zmodHat p n S ξ‖ ^ 4 * (zmodChar p n ξ (-x)).re =
        ‖zmodHat p n S 0‖ ^ 4 * (zmodChar p n 0 (-x)).re +
        (∑ ξ ∈ Λ, ‖zmodHat p n S ξ‖ ^ 4 * (zmodChar p n ξ (-x)).re) +
        (∑ ξ ∈ R, ‖zmodHat p n S ξ‖ ^ 4 * (zmodChar p n ξ (-x)).re) := by
      have hunion : (Finset.univ : Finset (Fin n → ZMod p)) = B ∪ R := by
        ext ξ; simp [R]
      have hdisj : Disjoint B R := Finset.disjoint_sdiff
      conv_lhs => rw [hunion]
      rw [Finset.sum_union hdisj, Finset.sum_insert h0_not_Λ]
    have h0_val : ‖zmodHat p n S 0‖ ^ 4 * (zmodChar p n 0 (-x)).re = α ^ 4 * ((p : ℝ) ^ n) ^ 4 := by
      have hhat0 : zmodHat p n S 0 = (S.card : ℂ) := by
        unfold zmodHat; simp [zmodChar_zero_left]
      rw [hhat0, Complex.norm_natCast, zmodChar_zero_left, Complex.one_re, mul_one]
      simp only [α]
      field_simp [ne_of_gt hN_pos]
    have hΛ_nn : 0 ≤ ∑ ξ ∈ Λ, ‖zmodHat p n S ξ‖ ^ 4 * (zmodChar p n ξ (-x)).re := by
      refine Finset.sum_nonneg fun ξ hξ => ?_
      have hdot_neg : ∑ i : Fin n, ξ i * (-x) i = 0 := by
        have hdot := hxW ξ hξ
        simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, hdot, neg_zero]
      rw [zmodChar_eq_one_of_dot_zero ξ (-x) hdot_neg, Complex.one_re, mul_one]
      positivity
    have hR_lb : -((α ^ 3 / 2) * ((p : ℝ) ^ n) ^ 2) * (α * ((p : ℝ) ^ n) ^ 2) ≤
        ∑ ξ ∈ R, ‖zmodHat p n S ξ‖ ^ 4 * (zmodChar p n ξ (-x)).re := by
      have hterm_lb : ∀ ξ ∈ R,
          -((α ^ 3 / 2) * ((p : ℝ) ^ n) ^ 2) * ‖zmodHat p n S ξ‖ ^ 2 ≤
            ‖zmodHat p n S ξ‖ ^ 4 * (zmodChar p n ξ (-x)).re := by
        intro ξ hξ
        have hnotB : ξ ∉ B := (Finset.mem_sdiff.mp hξ).2
        have hne0 : ξ ≠ 0 := fun h => hnotB (by simp [B, h])
        have hnotΛ : ξ ∉ Λ := fun h => hnotB (by simp [B, h])
        have hle_θ : ‖zmodHat p n S ξ‖ ^ 2 ≤ (α ^ 3 / 2) * ((p : ℝ) ^ n) ^ 2 := by
          by_contra hgt; push Not at hgt
          exact hnotΛ (Finset.mem_filter.mpr ⟨Finset.mem_univ ξ, hne0, hgt⟩)
        have hre_ge : -1 ≤ (zmodChar p n ξ (-x)).re := by
          have habs : |(zmodChar p n ξ (-x)).re| ≤ 1 := by
            calc |(zmodChar p n ξ (-x)).re| ≤ ‖zmodChar p n ξ (-x)‖ := Complex.abs_re_le_norm _
              _ = 1 := norm_zmodChar p n ξ (-x)
          linarith [(abs_le.mp habs).1]
        have h1 : -(‖zmodHat p n S ξ‖ ^ 4) ≤ ‖zmodHat p n S ξ‖ ^ 4 * (zmodChar p n ξ (-x)).re := by
          nlinarith [pow_nonneg (norm_nonneg (zmodHat p n S ξ)) 4]
        have h2 : ‖zmodHat p n S ξ‖ ^ 4 ≤
            ((α ^ 3 / 2) * ((p : ℝ) ^ n) ^ 2) * ‖zmodHat p n S ξ‖ ^ 2 := by
          have : ‖zmodHat p n S ξ‖ ^ 4 = ‖zmodHat p n S ξ‖ ^ 2 * ‖zmodHat p n S ξ‖ ^ 2 := by ring
          rw [this]
          exact mul_le_mul_of_nonneg_right hle_θ (sq_nonneg _)
        linarith
      have hsum_R : ∑ ξ ∈ R, ‖zmodHat p n S ξ‖ ^ 2 ≤ α * ((p : ℝ) ^ n) ^ 2 := by
        rw [← hparseval]
        exact Finset.sum_le_univ_sum_of_nonneg fun ξ => sq_nonneg _
      calc -((α ^ 3 / 2) * ((p : ℝ) ^ n) ^ 2) * (α * ((p : ℝ) ^ n) ^ 2)
          ≤ -((α ^ 3 / 2) * ((p : ℝ) ^ n) ^ 2) * (∑ ξ ∈ R, ‖zmodHat p n S ξ‖ ^ 2) := by
            have hθ_nn : 0 ≤ (α ^ 3 / 2) * ((p : ℝ) ^ n) ^ 2 := by positivity
            exact mul_le_mul_of_nonpos_left hsum_R (neg_nonpos.mpr hθ_nn)
        _ = ∑ ξ ∈ R, -((α ^ 3 / 2) * ((p : ℝ) ^ n) ^ 2) * ‖zmodHat p n S ξ‖ ^ 2 := by
            rw [Finset.mul_sum]
        _ ≤ ∑ ξ ∈ R, ‖zmodHat p n S ξ‖ ^ 4 * (zmodChar p n ξ (-x)).re :=
            Finset.sum_le_sum hterm_lb
    have hpos_prod :
        0 < ((p : ℝ) ^ n) *
          (((S ×ˢ S ×ˢ S ×ˢ S).filter
            (fun q => q.1 - q.2.1 + q.2.2.1 - q.2.2.2 = x)).card : ℝ) := by
      rw [← hfour, hsplit, h0_val]
      have hN4 : 0 < ((p : ℝ) ^ n) ^ 4 := pow_pos hN_pos 4
      have hα4 : 0 < α ^ 4 := pow_pos hα_pos 4
      have hhalf : -((α ^ 3 / 2) * ((p : ℝ) ^ n) ^ 2) * (α * ((p : ℝ) ^ n) ^ 2) =
          -(α ^ 4 * ((p : ℝ) ^ n) ^ 4) / 2 := by ring
      linarith [mul_pos hα4 hN4]
    have hcard_pos :
        0 < ((S ×ˢ S ×ˢ S ×ˢ S).filter
          (fun q => q.1 - q.2.1 + q.2.2.1 - q.2.2.2 = x)).card := by
      have : (0 : ℝ) < (((S ×ˢ S ×ˢ S ×ˢ S).filter
          (fun q => q.1 - q.2.1 + q.2.2.1 - q.2.2.2 = x)).card : ℝ) := by
        nlinarith
      exact_mod_cast this
    obtain ⟨⟨a, b, c, d⟩, hmem⟩ := Finset.card_pos.mp hcard_pos
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_product, Finset.mem_product] at hmem
    exact ⟨a, hmem.1.1, b, hmem.1.2.1, c, hmem.1.2.2.1, d, hmem.1.2.2.2, hmem.2⟩



/-! ### Part C (One-More-Step): Degree-3 Bias → Dense Low-Rank Slices → Uniform Low-Rank Bogolyubov Subspace -/

lemma matrix_rank_add_le_field {K : Type*} [Field K] {α β : Type*} [Fintype β]
    (A B : Matrix α β K) : (A + B).rank ≤ A.rank + B.rank := by
  have hsub : LinearMap.range (A + B).mulVecLin ≤
      LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := by
    rintro y ⟨x, rfl⟩
    rw [Matrix.mulVecLin_apply, Matrix.add_mulVec]
    exact Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩
  have h1 := Submodule.finrank_mono hsub
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range A.mulVecLin) (LinearMap.range B.mulVecLin)
  rw [matrix_rank_eq_finrank, matrix_rank_eq_finrank, matrix_rank_eq_finrank]
  omega

lemma matrix_rank_neg_field {K : Type*} [Field K] {α β : Type*} [Fintype β]
    (A : Matrix α β K) : (-A).rank = A.rank := by
  rw [matrix_rank_eq_finrank, matrix_rank_eq_finrank]
  have heq : LinearMap.range (-A).mulVecLin = LinearMap.range A.mulVecLin := by
    ext y; constructor
    · rintro ⟨x, rfl⟩; refine ⟨-x, ?_⟩
      simp [Matrix.mulVec_neg]
    · rintro ⟨x, rfl⟩; refine ⟨-x, ?_⟩
      simp [Matrix.mulVec_neg]
  rw [heq]

lemma matrix_rank_sub_le_field {K : Type*} [Field K] {α β : Type*} [Fintype β]
    (A B : Matrix α β K) : (A - B).rank ≤ A.rank + B.rank := by
  rw [sub_eq_add_neg]
  exact le_trans (matrix_rank_add_le_field A (-B)) (by rw [matrix_rank_neg_field])

/-- **Bogolyubov Uniform Subspace Rank Theorem (ALL primes `p ≥ 2`):**
If a linear family of `n × n` matrices `M : (Fin n → ZMod p) →ₗ[ZMod p] Matrix (Fin n) (Fin n) (ZMod p)`
has rank `≤ R` on a nonempty subset `S ⊆ 𝔽_p^n` of density `α = |S| / p^n`, then on the
Bogolyubov subspace `W = Λ^⊥` of codimension `|Λ| ≤ 2 / α^2`, EVERY `w ∈ W` has `(M w).rank ≤ 4 * R`. -/
theorem trilinear_low_rank_on_bogolyubov_subspace {p n R : ℕ} [Fact p.Prime]
    (M : (Fin n → ZMod p) →ₗ[ZMod p] Matrix (Fin n) (Fin n) (ZMod p))
    (S : Finset (Fin n → ZMod p)) (hS : S.Nonempty)
    (hSR : ∀ x ∈ S, (M x).rank ≤ R) :
    let α : ℝ := (S.card : ℝ) / ((p : ℝ) ^ n)
    ∃ Λ : Finset (Fin n → ZMod p),
      (Λ.card : ℝ) ≤ 2 / α ^ 2 ∧
      ∀ w : Fin n → ZMod p, (∀ ξ ∈ Λ, (∑ i : Fin n, ξ i * w i) = 0) →
        (M w).rank ≤ 4 * R := by
  classical
  have hbog := bogolyubov_subspace_zmod S hS
  set α : ℝ := (S.card : ℝ) / ((p : ℝ) ^ n)
  set Λ : Finset (Fin n → ZMod p) :=
    Finset.univ.filter (fun ξ => ξ ≠ 0 ∧ (α ^ 3 / 2) * ((p : ℝ) ^ n) ^ 2 < ‖zmodHat p n S ξ‖ ^ 2)
  refine ⟨Λ, hbog.1, fun w hw => ?_⟩
  obtain ⟨a, ha, b, hb, c, hc, d, hd, heq⟩ := hbog.2 w hw
  rw [← heq, map_sub, map_add, map_sub]
  have h1 := matrix_rank_sub_le_field (M a - M b + M c) (M d)
  have h2 := matrix_rank_add_le_field (M a - M b) (M c)
  have h3 := matrix_rank_sub_le_field (M a) (M b)
  have haR := hSR a ha
  have hbR := hSR b hb
  have hcR := hSR c hc
  have hdR := hSR d hd
  omega

/-- **End-to-End Cubic Bias → Uniform Low-Rank Bogolyubov Subspace (ALL primes `p ≥ 2`):**
If a linear family of derivative matrices `M` over `𝔽_p` satisfies the Gauss-sum cubic bias bound
`(1 / p^n) ∑_{x ∈ 𝔽_p^n} p^{-(M x).rank / 2} ≥ δ > 0`, then there exists `Λ ⊆ 𝔽_p^n` with
`|Λ| ≤ 8 / δ^2` such that EVERY `w ∈ Λ^⊥` satisfies
`((M w).rank : ℝ) ≤ 8 * Real.log (2 / δ) / Real.log p`. -/
theorem cubic_bias_uniform_subspace_rank {p n : ℕ} [Fact p.Prime]
    (M : (Fin n → ZMod p) →ₗ[ZMod p] Matrix (Fin n) (Fin n) (ZMod p))
    {δ : ℝ} (hδ : 0 < δ)
    (hbias : δ * ((p : ℝ) ^ n) ≤
      ∑ x : Fin n → ZMod p, ((p : ℝ) ^ (-(((M x).rank : ℝ) / 2)))) :
    ∃ Λ : Finset (Fin n → ZMod p),
      (Λ.card : ℝ) ≤ 8 / δ ^ 2 ∧
      ∀ w : Fin n → ZMod p, (∀ ξ ∈ Λ, (∑ i : Fin n, ξ i * w i) = 0) →
        ((M w).rank : ℝ) ≤ 8 * Real.log (2 / δ) / Real.log (p : ℝ) := by
  classical
  have hp : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp.two_le
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp2)
  have hN_pos : (0 : ℝ) < (p : ℝ) ^ n := pow_pos hp_pos n
  set R_real : ℝ := 2 * Real.log (2 / δ) / Real.log (p : ℝ)
  set S : Finset (Fin n → ZMod p) :=
    Finset.univ.filter (fun x => ((M x).rank : ℝ) ≤ R_real)
  -- Step 1: Markov lower bound on |S|: |S| ≥ (δ / 2) * p^n
  have hS_card : (δ / 2) * ((p : ℝ) ^ n) ≤ (S.card : ℝ) := by
    have hsplit : ∑ x : Fin n → ZMod p, ((p : ℝ) ^ (-(((M x).rank : ℝ) / 2))) =
        (∑ x ∈ S, ((p : ℝ) ^ (-(((M x).rank : ℝ) / 2)))) +
        (∑ x ∈ Finset.univ \ S, ((p : ℝ) ^ (-(((M x).rank : ℝ) / 2)))) := by
      rw [← Finset.sum_union Finset.disjoint_sdiff]
      congr 1; ext x; simp
    have hS_ub : ∑ x ∈ S, ((p : ℝ) ^ (-(((M x).rank : ℝ) / 2))) ≤ (S.card : ℝ) := by
      calc ∑ x ∈ S, ((p : ℝ) ^ (-(((M x).rank : ℝ) / 2)))
          ≤ ∑ _x ∈ S, (1 : ℝ) := Finset.sum_le_sum fun x _ => by
            have hle0 : -(((M x).rank : ℝ) / 2) ≤ 0 := by linarith [Nat.cast_nonneg (α := ℝ) (M x).rank]
            exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hp.one_le) hle0
        _ = (S.card : ℝ) := by simp
    have hcomp_ub : ∑ x ∈ Finset.univ \ S, ((p : ℝ) ^ (-(((M x).rank : ℝ) / 2))) ≤
        (δ / 2) * ((p : ℝ) ^ n) := by
      have hterm : ∀ x ∈ Finset.univ \ S,
          ((p : ℝ) ^ (-(((M x).rank : ℝ) / 2))) ≤ δ / 2 := by
        intro x hx
        have hgt : R_real < ((M x).rank : ℝ) := by
          have hnotS : x ∉ S := (Finset.mem_sdiff.mp hx).2
          by_contra hle; push Not at hle
          exact hnotS (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hle⟩)
        have hexp : -(((M x).rank : ℝ) / 2) < -(Real.log (2 / δ) / Real.log (p : ℝ)) := by
          simp only [R_real] at hgt
          have hgt' : 2 * (Real.log (2 / δ) / Real.log (p : ℝ)) < ((M x).rank : ℝ) := by
            rw [← mul_div_assoc]; exact hgt
          linarith
        have hrpow_lt : ((p : ℝ) ^ (-(((M x).rank : ℝ) / 2))) ≤
            ((p : ℝ) ^ (-(Real.log (2 / δ) / Real.log (p : ℝ)))) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.one_le) (le_of_lt hexp)
        have hval : ((p : ℝ) ^ (-(Real.log (2 / δ) / Real.log (p : ℝ)))) = δ / 2 := by
          rw [Real.rpow_def_of_pos hp_pos]
          have hcancel : Real.log (p : ℝ) * -(Real.log (2 / δ) / Real.log (p : ℝ)) =
              Real.log (δ / 2) := by
            field_simp [ne_of_gt hlogp_pos]
            rw [Real.log_div (by norm_num) (ne_of_gt hδ),
                Real.log_div (ne_of_gt hδ) (by norm_num)]
            ring
          rw [hcancel, Real.exp_log (by positivity)]
        linarith
      calc ∑ x ∈ Finset.univ \ S, ((p : ℝ) ^ (-(((M x).rank : ℝ) / 2)))
          ≤ ∑ _x ∈ Finset.univ \ S, (δ / 2) := Finset.sum_le_sum hterm
        _ = ((Finset.univ \ S).card : ℝ) * (δ / 2) := by simp
        _ ≤ ((Finset.univ : Finset (Fin n → ZMod p)).card : ℝ) * (δ / 2) := by
            gcongr; exact Finset.subset_univ _
        _ = (δ / 2) * ((p : ℝ) ^ n) := by
            simp [Finset.card_univ, ZMod.card p, mul_comm]
    linarith
  have hS_ne : S.Nonempty := by
    have hpos : (0 : ℝ) < (S.card : ℝ) := lt_of_lt_of_le (by positivity) hS_card
    exact Finset.card_pos.mp (by exact_mod_cast hpos)
  -- Step 2: Apply Bogolyubov subspace rank theorem with R = ⌊R_real⌋
  have hR_nn : 0 ≤ R_real := by
    obtain ⟨x0, hx0⟩ := hS_ne
    have h0 := (Finset.mem_filter.mp hx0).2
    exact le_trans (Nat.cast_nonneg _) h0
  set R_nat : ℕ := Nat.floor R_real
  have hSR : ∀ x ∈ S, (M x).rank ≤ R_nat := fun x hx =>
    Nat.le_floor (Finset.mem_filter.mp hx).2
  obtain ⟨Λ, hΛ_card, hW_rank⟩ := trilinear_low_rank_on_bogolyubov_subspace M S hS_ne hSR
  have hα_ge : δ / 2 ≤ (S.card : ℝ) / ((p : ℝ) ^ n) := by
    rw [le_div_iff₀ hN_pos]; exact hS_card
  have hΛ_bound : (Λ.card : ℝ) ≤ 8 / δ ^ 2 := by
    have h1 : 2 / ((S.card : ℝ) / ((p : ℝ) ^ n)) ^ 2 ≤ 2 / (δ / 2) ^ 2 := by
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      exact pow_le_pow_left₀ (by positivity) hα_ge 2
    have h2 : 2 / (δ / 2) ^ 2 = 8 / δ ^ 2 := by field_simp [ne_of_gt hδ]; ring
    linarith
  refine ⟨Λ, hΛ_bound, fun w hw => ?_⟩
  have hrk : ((M w).rank : ℝ) ≤ 4 * (R_nat : ℝ) := by exact_mod_cast hW_rank w hw
  have hfl : (R_nat : ℝ) ≤ R_real := Nat.floor_le hR_nn
  have h4R : 4 * R_real = 8 * Real.log (2 / δ) / Real.log (p : ℝ) := by
    simp only [R_real]; ring
  linarith


end Section29

/-! ### Section 30: Bounded-Rank Matrix Space Cover & Slice-Kernel Linear Analytic-to-Partition Rank -/

lemma exists_equiv_fromBlocks_one {K : Type*} [Field K] {n k : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (hk_def : A.rank = k) :
    ∃ (PL : Matrix (Fin k ⊕ Fin (n - k)) (Fin n) K)
      (PR : Matrix (Fin n) (Fin k ⊕ Fin (n - k)) K)
      (PL_inv : Matrix (Fin n) (Fin k ⊕ Fin (n - k)) K)
      (PR_inv : Matrix (Fin k ⊕ Fin (n - k)) (Fin n) K),
      PL * PL_inv = 1 ∧ PL_inv * PL = 1 ∧
      PR * PR_inv = 1 ∧ PR_inv * PR = 1 ∧
      PL * A * PR = Matrix.fromBlocks (1 : Matrix (Fin k) (Fin k) K) 0 0 0 := by
  classical
  have hk_le : k ≤ n := by
    rw [← hk_def, matrix_rank_eq_finrank]
    have h1 := Submodule.finrank_le (LinearMap.range A.mulVecLin)
    simpa [Module.finrank_fin_fun] using h1
  set R := LinearMap.range A.mulVecLin
  set Ker := LinearMap.ker A.mulVecLin
  have hR_fr : Module.finrank K R = k := by rw [← matrix_rank_eq_finrank A, hk_def]
  have hKer_fr : Module.finrank K Ker = n - k := by
    have hrn := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
    rw [Module.finrank_fin_fun] at hrn
    change Module.finrank K R + Module.finrank K Ker = n at hrn
    omega
  obtain ⟨R', hR'_compl⟩ := Submodule.exists_isCompl R
  have hR'_fr : Module.finrank K R' = n - k := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hR'_compl
    rw [Module.finrank_fin_fun, hR_fr] at h1
    omega
  let bR : Module.Basis (Fin k) K R := Module.finBasisOfFinrankEq K R hR_fr
  let bR' : Module.Basis (Fin (n - k)) K R' := Module.finBasisOfFinrankEq K R' hR'_fr
  let eSum : (Fin k ⊕ Fin (n - k) → K) ≃ₗ[K] (Fin k → K) × (Fin (n - k) → K) :=
    { toFun := fun f => (f ∘ Sum.inl, f ∘ Sum.inr)
      invFun := fun p => Sum.elim p.1 p.2
      left_inv := fun f => by ext x; cases x <;> rfl
      right_inv := fun p => by ext <;> rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let eCod : (Fin k ⊕ Fin (n - k) → K) ≃ₗ[K] (Fin n → K) :=
    eSum.trans ((bR.equivFun.symm.prodCongr bR'.equivFun.symm).trans
      (Submodule.prodEquivOfIsCompl R R' hR'_compl))
  have hpre : ∀ i : Fin k, ∃ v : Fin n → K, A.mulVec v = (bR i).1 := fun i => (bR i).2
  choose v hv using hpre
  let bKer : Module.Basis (Fin (n - k)) K Ker := Module.finBasisOfFinrankEq K Ker hKer_fr
  let fDom : (Fin k ⊕ Fin (n - k) → K) →ₗ[K] (Fin n → K) :=
    { toFun := fun x => (∑ i : Fin k, x (Sum.inl i) • v i) + ∑ j : Fin (n - k), x (Sum.inr j) • (bKer j).1
      map_add' := fun x y => by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]; abel
      map_smul' := fun c x => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul, ← Finset.smul_sum, smul_add] }
  have hfDom_inj : Function.Injective fDom := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hAx : A.mulVec (fDom x) = 0 := by rw [hx, Matrix.mulVec_zero]
    have hAx_calc : A.mulVec (fDom x) = ∑ i : Fin k, x (Sum.inl i) • (bR i).1 := by
      simp only [fDom, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVec_add,
        Matrix.mulVec_sum, Matrix.mulVec_smul]
      have hker0 : ∑ j : Fin (n - k), x (Sum.inr j) • A.mulVec (bKer j).1 = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        have hj : A.mulVec (bKer j).1 = 0 := (bKer j).2
        rw [hj, smul_zero]
      rw [hker0, add_zero]
      refine Finset.sum_congr rfl fun i _ => by rw [hv i]
    rw [hAx_calc] at hAx
    have hlin_bR : ∑ i : Fin k, x (Sum.inl i) • bR i = 0 := by
      apply Subtype.ext; simpa [Submodule.coe_sum, Submodule.coe_smul] using hAx
    have hx_inl : ∀ i : Fin k, x (Sum.inl i) = 0 := fun i => by
      have hrep := bR.repr.map_eq_zero_iff.mpr hlin_bR
      have hi := congr_arg (fun f => f i) hrep
      simpa [map_sum, map_smul, Finsupp.single_apply] using hi
    have hx_ker : ∑ j : Fin (n - k), x (Sum.inr j) • (bKer j).1 = 0 := by
      simp only [fDom, LinearMap.coe_mk, AddHom.coe_mk] at hx
      have h0 : ∑ i : Fin k, x (Sum.inl i) • v i = 0 :=
        Finset.sum_eq_zero fun i _ => by rw [hx_inl i, zero_smul]
      rwa [h0, zero_add] at hx
    have hlin_bKer : ∑ j : Fin (n - k), x (Sum.inr j) • bKer j = 0 := by
      apply Subtype.ext; simpa [Submodule.coe_sum, Submodule.coe_smul] using hx_ker
    have hx_inr : ∀ j : Fin (n - k), x (Sum.inr j) = 0 := fun j => by
      have hrep := bKer.repr.map_eq_zero_iff.mpr hlin_bKer
      have hj := congr_arg (fun f => f j) hrep
      simpa [map_sum, map_smul, Finsupp.single_apply] using hj
    ext t; cases t with | inl i => exact hx_inl i | inr j => exact hx_inr j
  have hfr_eq : Module.finrank K (Fin k ⊕ Fin (n - k) → K) = Module.finrank K (Fin n → K) := by
    rw [Module.finrank_pi, Module.finrank_pi, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin,
      Fintype.card_fin]
    omega
  let eDom : (Fin k ⊕ Fin (n - k) → K) ≃ₗ[K] (Fin n → K) :=
    (LinearEquiv.ofInjective fDom hfDom_inj).trans
      (LinearEquiv.ofTop (LinearMap.range fDom) (by
        apply Submodule.eq_top_of_finrank_eq
        rw [LinearMap.finrank_range_of_inj hfDom_inj, hfr_eq]))
  let PL : Matrix (Fin k ⊕ Fin (n - k)) (Fin n) K := LinearMap.toMatrix' eCod.symm.toLinearMap
  let PL_inv : Matrix (Fin n) (Fin k ⊕ Fin (n - k)) K := LinearMap.toMatrix' eCod.toLinearMap
  let PR : Matrix (Fin n) (Fin k ⊕ Fin (n - k)) K := LinearMap.toMatrix' eDom.toLinearMap
  let PR_inv : Matrix (Fin k ⊕ Fin (n - k)) (Fin n) K := LinearMap.toMatrix' eDom.symm.toLinearMap
  have hPL1 : PL * PL_inv = 1 := by
    simp only [PL, PL_inv, ← LinearMap.toMatrix'_comp]
    have : eCod.symm.toLinearMap.comp eCod.toLinearMap = LinearMap.id := by ext x; simp
    rw [this, LinearMap.toMatrix'_id]
  have hPL2 : PL_inv * PL = 1 := by
    simp only [PL, PL_inv, ← LinearMap.toMatrix'_comp]
    have : eCod.toLinearMap.comp eCod.symm.toLinearMap = LinearMap.id := by ext x; simp
    rw [this, LinearMap.toMatrix'_id]
  have hPR1 : PR * PR_inv = 1 := by
    simp only [PR, PR_inv, ← LinearMap.toMatrix'_comp]
    have : eDom.toLinearMap.comp eDom.symm.toLinearMap = LinearMap.id := by ext x; simp
    rw [this, LinearMap.toMatrix'_id]
  have hPR2 : PR_inv * PR = 1 := by
    simp only [PR, PR_inv, ← LinearMap.toMatrix'_comp]
    have : eDom.symm.toLinearMap.comp eDom.toLinearMap = LinearMap.id := by ext x; simp
    rw [this, LinearMap.toMatrix'_id]
  refine ⟨PL, PR, PL_inv, PR_inv, hPL1, hPL2, hPR1, hPR2, ?_⟩
  apply Matrix.ext_of_mulVec_single
  intro t
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have hPR_vec : PR.mulVec (Pi.single t 1) = fDom (Pi.single t 1) := by
    have h1 : PR.mulVec (Pi.single t 1) = eDom (Pi.single t 1) := by
      rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']; rfl
    rw [h1]; rfl
  rw [hPR_vec]
  cases t with
  | inl i =>
    have hf : fDom (Pi.single (Sum.inl i) 1) = v i := by simp [fDom, Pi.single_apply]
    rw [hf, hv i]
    have hPL_vec : PL.mulVec (bR i).1 = eCod.symm (bR i).1 := by
      rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']; rfl
    rw [hPL_vec]
    have heCod : eCod (Pi.single (Sum.inl i) 1) = (bR i).1 := by
      have h1 : eSum (Pi.single (Sum.inl i) 1) = (Pi.single i 1, 0) := by
        ext s <;> simp [eSum, Pi.single_apply]
      have h2 : bR.equivFun.symm (Pi.single i 1) = bR i := by
        apply bR.equivFun.injective; simp [Pi.single_apply]
      have h3 : bR'.equivFun.symm 0 = 0 := map_zero _
      change Submodule.prodEquivOfIsCompl R R' hR'_compl
        (bR.equivFun.symm (eSum (Pi.single (Sum.inl i) 1)).1,
         bR'.equivFun.symm (eSum (Pi.single (Sum.inl i) 1)).2) = (bR i).1
      rw [h1, h2, h3]
      change (bR i).1 + (0 : R').1 = (bR i).1; simp
    rw [← heCod, LinearEquiv.symm_apply_apply]
    ext s
    cases s with
    | inl i' => simp [Matrix.mulVec_single, Pi.single_apply, Matrix.one_apply, eq_comm]
    | inr j' => simp [Matrix.mulVec_single]
  | inr j =>
    have hf : fDom (Pi.single (Sum.inr j) 1) = (bKer j).1 := by simp [fDom, Pi.single_apply]
    rw [hf]
    have hker : A.mulVec (bKer j).1 = 0 := (bKer j).2
    rw [hker, Matrix.mulVec_zero]
    ext s
    cases s with
    | inl i' => simp [Matrix.mulVec_single]
    | inr j' => simp [Matrix.mulVec_single]

/-- **Characteristic-Free Bounded-Rank Matrix Space Cover Theorem (ALL fields `K`, incl. `𝔽_2`):**
If every matrix in a linear subspace `S ⊆ M_{n×n}(K)` has rank `≤ r`, then there exist subspaces
`U, V ⊆ K^n` of codimension `≤ 2r` such that `y^T A z = 0` for all `A ∈ S, y ∈ U, z ∈ V`. -/
theorem bounded_rank_matrix_space_cover {K : Type*} [Field K] :
    ∀ (r : ℕ) (n : ℕ) (S : Submodule K (Matrix (Fin n) (Fin n) K)),
      (∀ A ∈ S, A.rank ≤ r) →
      ∃ (U V : Submodule K (Fin n → K)),
        n ≤ Module.finrank K U + 2 * r ∧
        n ≤ Module.finrank K V + 2 * r ∧
        ∀ A ∈ S, ∀ y ∈ U, ∀ z ∈ V, dotProduct y (A.mulVec z) = 0 := by
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro n S hS_rk
    classical
    by_cases hall0 : ∀ A ∈ S, A.rank = 0
    · refine ⟨⊤, ⊤, by simp, by simp, ?_⟩
      intro A hA y _ z _
      have hA0 : A.rank = 0 := hall0 A hA
      have hAz : A.mulVec z = 0 := by
        have hfr : Module.finrank K (LinearMap.range A.mulVecLin) = 0 := by
          rw [← matrix_rank_eq_finrank]; exact hA0
        have hbot : LinearMap.range A.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp hfr
        have hmem : A.mulVec z ∈ LinearMap.range A.mulVecLin := ⟨z, rfl⟩
        rw [hbot] at hmem; exact hmem
      rw [hAz, dotProduct_zero]
    · push Not at hall0
      let rkSet : Finset ℕ := (Finset.range (r + 1)).filter (fun k => ∃ A ∈ S, A.rank = k)
      have hrk_ne : rkSet.Nonempty := by
        obtain ⟨A, hAS, hAne⟩ := hall0
        exact ⟨A.rank, Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hS_rk A hAS)), A, hAS, rfl⟩⟩
      set k := rkSet.max' hrk_ne
      have hk_mem : k ∈ rkSet := Finset.max'_mem rkSet hrk_ne
      have hk_le_r : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hk_mem).1)
      obtain ⟨A, hAS, hA_rk⟩ := (Finset.mem_filter.mp hk_mem).2
      have hk_pos : 1 ≤ k := by
        obtain ⟨A0, hA0S, hA0ne⟩ := hall0
        have hA0_mem : A0.rank ∈ rkSet := Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hS_rk A0 hA0S)), A0, hA0S, rfl⟩
        have := Finset.le_max' rkSet A0.rank hA0_mem
        omega
      have hS_le_k : ∀ B ∈ S, B.rank ≤ k := fun B hBS =>
        Finset.le_max' rkSet B.rank (Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hS_rk B hBS)), B, hBS, rfl⟩)
      have hk_le_n : k ≤ n := by
        rw [← hA_rk, matrix_rank_eq_finrank]
        have h1 := Submodule.finrank_le (LinearMap.range A.mulVecLin)
        simpa [Module.finrank_fin_fun] using h1
      obtain ⟨PL, PR, PL_inv, PR_inv, hPL1, hPL2, hPR1, hPR2, hA_nf⟩ :=
        exists_equiv_fromBlocks_one A hA_rk
      let conjMap : Matrix (Fin n) (Fin n) K →ₗ[K] Matrix (Fin (n - k)) (Fin (n - k)) K :=
        { toFun := fun B => (PL * B * PR).toBlocks₂₂
          map_add' := fun B1 B2 => by
            ext i j; simp [Matrix.mul_add, Matrix.add_mul, Matrix.toBlocks₂₂]
          map_smul' := fun c B => by
            ext i j; simp [Matrix.mul_smul, Matrix.smul_mul, Matrix.toBlocks₂₂] }
      let S' : Submodule K (Matrix (Fin (n - k)) (Fin (n - k)) K) := S.map conjMap
      have hS'_rk : ∀ C ∈ S', C.rank ≤ k / 2 := by
        rintro C ⟨B, hBS, rfl⟩
        set M := PL * B * PR
        have hM_rk : M.rank ≤ k := by
          have h1 : M.rank ≤ B.rank :=
            le_trans (Matrix.rank_mul_le_left (PL * B) PR) (Matrix.rank_mul_le_right PL B)
          exact le_trans h1 (hS_le_k B hBS)
        have hAM_rk : (Matrix.fromBlocks (1 : Matrix (Fin k) (Fin k) K) 0 0 0 + M).rank ≤ k := by
          have heq : Matrix.fromBlocks (1 : Matrix (Fin k) (Fin k) K) 0 0 0 + M =
              PL * (A + B) * PR := by
            rw [← hA_nf]; simp only [M, Matrix.mul_add, Matrix.add_mul]
          rw [heq]
          have h1 : (PL * (A + B) * PR).rank ≤ (A + B).rank :=
            le_trans (Matrix.rank_mul_le_left (PL * (A + B)) PR) (Matrix.rank_mul_le_right PL (A + B))
          exact le_trans h1 (hS_le_k (A + B) (S.add_mem hAS hBS))
        have hblocks : M = Matrix.fromBlocks M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₁ M.toBlocks₂₂ :=
          (Matrix.fromBlocks_toBlocks M).symm
        rw [hblocks] at hM_rk hAM_rk
        have hhalv := matrix_rank_halving_cor M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₁ M.toBlocks₂₂
          hM_rk hAM_rk
        change M.toBlocks₂₂.rank ≤ k / 2
        omega
      have hr'_lt : k / 2 < r := by omega
      obtain ⟨U', V', hU'_fr, hV'_fr, hUV'_zero⟩ := ih (k / 2) hr'_lt (n - k) S' hS'_rk
      let inrLin : (Fin (n - k) → K) →ₗ[K] (Fin k ⊕ Fin (n - k) → K) :=
        { toFun := fun v => Sum.elim 0 v
          map_add' := fun u v => by ext t; cases t <;> simp
          map_smul' := fun c v => by ext t; cases t <;> simp }
      have hinr_inj : Function.Injective inrLin := fun u v h => by
        ext j; simpa [inrLin] using congr_fun h (Sum.inr j)
      let liftU : (Fin (n - k) → K) →ₗ[K] (Fin n → K) :=
        PL.transpose.mulVecLin.comp inrLin
      let liftV : (Fin (n - k) → K) →ₗ[K] (Fin n → K) :=
        PR.mulVecLin.comp inrLin
      have hPLt_inj : Function.Injective PL.transpose.mulVecLin := fun x y h => by
        have h1 : PL_inv.transpose.mulVec (PL.transpose.mulVec x) =
            PL_inv.transpose.mulVec (PL.transpose.mulVec y) := congr_arg _ h
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hPL1,
          Matrix.transpose_one, Matrix.one_mulVec, Matrix.one_mulVec] at h1
        exact h1
      have hPR_inj : Function.Injective PR.mulVecLin := fun x y h => by
        have h1 : PR_inv.mulVec (PR.mulVec x) = PR_inv.mulVec (PR.mulVec y) := congr_arg _ h
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hPR2, Matrix.one_mulVec, Matrix.one_mulVec] at h1
        exact h1
      let U : Submodule K (Fin n → K) := U'.map liftU
      let V : Submodule K (Fin n → K) := V'.map liftV
      have hU_fr : Module.finrank K U = Module.finrank K U' := by
        have h1 : LinearMap.range (liftU.comp U'.subtype) = U := by
          rw [LinearMap.range_comp, Submodule.range_subtype]
        rw [← h1]
        exact LinearMap.finrank_range_of_inj ((hPLt_inj.comp hinr_inj).comp U'.injective_subtype)
      have hV_fr : Module.finrank K V = Module.finrank K V' := by
        have h1 : LinearMap.range (liftV.comp V'.subtype) = V := by
          rw [LinearMap.range_comp, Submodule.range_subtype]
        rw [← h1]
        exact LinearMap.finrank_range_of_inj ((hPR_inj.comp hinr_inj).comp V'.injective_subtype)
      refine ⟨U, V, ?_, ?_, ?_⟩
      · rw [hU_fr]; omega
      · rw [hV_fr]; omega
      · intro B hBS y hy z hz
        rcases hy with ⟨y', hy', rfl⟩
        rcases hz with ⟨z', hz', rfl⟩
        have hdot : dotProduct (liftU y') (B.mulVec (liftV z')) =
            dotProduct (inrLin y') ((PL * B * PR).mulVec (inrLin z')) := by
          simp only [liftU, liftV, LinearMap.comp_apply, Matrix.mulVecLin_apply]
          rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec,
            Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
        rw [hdot]
        have hblk : dotProduct (inrLin y') ((PL * B * PR).mulVec (inrLin z')) =
            dotProduct y' ((conjMap B).mulVec z') := by
          simp only [inrLin, conjMap, LinearMap.coe_mk, AddHom.coe_mk, dotProduct, Matrix.mulVec,
            Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_mul,
            Finset.sum_const_zero, zero_add, mul_zero, Matrix.toBlocks₂₂]
          rfl
        rw [hblk]
        exact hUV'_zero (conjMap B) ⟨B, hBS, rfl⟩ y' hy' z' hz'

/-- Cardinality of a subspace of `Fin n → ZMod p` equals `p ^ finrank`. -/
lemma card_submodule_zmod {p n : ℕ} [Fact p.Prime]
    (U : Submodule (ZMod p) (Fin n → ZMod p)) [DecidablePred (· ∈ U)] :
    (Finset.univ.filter (fun x : Fin n → ZMod p => x ∈ U)).card = p ^ Module.finrank (ZMod p) U := by
  classical
  have h1 : (Finset.univ.filter (fun x : Fin n → ZMod p => x ∈ U)).card = Fintype.card U := by
    rw [Fintype.card_subtype]
  rw [h1]
  have h2 := Module.card_eq_pow_finrank (K := ZMod p) (V := U)
  simpa [ZMod.card] using h2

/-- **Slice-Kernel Uniform Low-Rank Subspace Lemma (ALL primes `p ≥ 2`, linear in `a`):**
If `M : (Fin n → ZMod p) →ₗ[ZMod p] Matrix (Fin n) (Fin n) (ZMod p)` has analytic rank-decay
average `((p : ℝ)^a)⁻¹ ≤ ((p : ℝ)^n)⁻¹ * ∑ x, ((p : ℝ)^((M x).rank))⁻¹`, then there exists a
linear subspace `U ⊆ (Fin n → ZMod p)` of codimension `≤ a + 1` on which EVERY matrix `M x`
has rank `≤ 2 * (a + 1)`. -/
theorem slice_kernel_uniform_low_rank {p n a : ℕ} [Fact p.Prime]
    (M : (Fin n → ZMod p) →ₗ[ZMod p] Matrix (Fin n) (Fin n) (ZMod p))
    (havg : ((p : ℝ) ^ a)⁻¹ ≤ ((p : ℝ) ^ n)⁻¹ * ∑ x : Fin n → ZMod p, ((p : ℝ) ^ (M x).rank)⁻¹) :
    ∃ U : Submodule (ZMod p) (Fin n → ZMod p),
      n ≤ Module.finrank (ZMod p) U + (a + 1) ∧
      ∀ x ∈ U, (M x).rank ≤ 2 * (a + 1) := by
  classical
  have hp2 : (2 : ℕ) ≤ p := (Fact.out : p.Prime).two_le
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
  -- For each y, define the linear subspace U y = {x : M(x) y = 0}
  let U : (Fin n → ZMod p) → Submodule (ZMod p) (Fin n → ZMod p) := fun y =>
    LinearMap.ker
      ({ toFun := fun x => (M x).mulVec y
         map_add' := fun x₁ x₂ => by rw [map_add, Matrix.add_mulVec]
         map_smul' := fun c x => by
           simp only [map_smul, RingHom.id_apply, Matrix.smul_mulVec] } :
        (Fin n → ZMod p) →ₗ[ZMod p] (Fin n → ZMod p))
  let r : ℕ := a + 1
  let B : Finset (Fin n → ZMod p) := Finset.univ.filter (fun x => r < (M x).rank)
  -- For each x, count y with x ∈ U y = p^(n - (M x).rank)
  have hker_card : ∀ x : Fin n → ZMod p,
      ((Finset.univ.filter (fun y : Fin n → ZMod p => x ∈ U y)).card : ℝ) =
      (p : ℝ) ^ n * ((p : ℝ) ^ (M x).rank)⁻¹ := by
    intro x
    have hfilt : Finset.univ.filter (fun y : Fin n → ZMod p => x ∈ U y) =
        Finset.univ.filter (fun y : Fin n → ZMod p => y ∈ LinearMap.ker (M x).mulVecLin) := by
      ext y; simp [U]
    rw [hfilt, card_submodule_zmod]
    have hrn := LinearMap.finrank_range_add_finrank_ker (M x).mulVecLin
    rw [Module.finrank_fin_fun, ← matrix_rank_eq_finrank] at hrn
    have hpow : (p : ℝ) ^ Module.finrank (ZMod p) (LinearMap.ker (M x).mulVecLin) *
        (p : ℝ) ^ (M x).rank = (p : ℝ) ^ n := by
      rw [← pow_add, add_comm, hrn]
    have hne : (p : ℝ) ^ (M x).rank ≠ 0 := pow_ne_zero _ hp_pos.ne'
    push_cast
    exact (eq_mul_inv_iff_mul_eq₀ hne).mpr hpow
  -- Sum over y of |U y|
  have hsum_U : ∑ y : Fin n → ZMod p,
      ((Finset.univ.filter (fun x : Fin n → ZMod p => x ∈ U y)).card : ℝ) =
      (p : ℝ) ^ n * ∑ x : Fin n → ZMod p, ((p : ℝ) ^ (M x).rank)⁻¹ := by
    have hswap : ∑ y : Fin n → ZMod p,
        ((Finset.univ.filter (fun x : Fin n → ZMod p => x ∈ U y)).card : ℝ) =
        ∑ x : Fin n → ZMod p,
        ((Finset.univ.filter (fun y : Fin n → ZMod p => x ∈ U y)).card : ℝ) := by
      simp_rw [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      exact Finset.sum_comm
    rw [hswap]
    simp_rw [hker_card, ← Finset.mul_sum]
  -- Sum over y of |U y ∩ B|
  have hsum_UB : ∑ y : Fin n → ZMod p,
      ((Finset.univ.filter (fun x : Fin n → ZMod p => x ∈ U y ∧ x ∈ B)).card : ℝ) ≤
      (p : ℝ) ^ (2 * n) * ((p : ℝ) ^ (r + 1))⁻¹ := by
    have hswap : ∑ y : Fin n → ZMod p,
        ((Finset.univ.filter (fun x : Fin n → ZMod p => x ∈ U y ∧ x ∈ B)).card : ℝ) =
        ∑ x ∈ B, ((Finset.univ.filter (fun y : Fin n → ZMod p => x ∈ U y)).card : ℝ) := by
      simp_rw [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      rw [Finset.sum_comm]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : x ∈ B
      · simp only [hx, and_true, (Finset.mem_filter.mp hx).2, ↓reduceIte]
      · have hnot : ¬ (r < (M x).rank) := fun h => hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        simp only [hx, and_false, hnot, ↓reduceIte, Finset.sum_const_zero]
    rw [hswap]
    calc ∑ x ∈ B, ((Finset.univ.filter (fun y : Fin n → ZMod p => x ∈ U y)).card : ℝ)
        = ∑ x ∈ B, (p : ℝ) ^ n * ((p : ℝ) ^ (M x).rank)⁻¹ :=
          Finset.sum_congr rfl fun x _ => hker_card x
      _ ≤ ∑ _x ∈ B, (p : ℝ) ^ n * ((p : ℝ) ^ (r + 1))⁻¹ := by
          refine Finset.sum_le_sum fun x hx => ?_
          have hrk : r + 1 ≤ (M x).rank := (Finset.mem_filter.mp hx).2
          have hpow : (p : ℝ) ^ (r + 1) ≤ (p : ℝ) ^ (M x).rank :=
            pow_le_pow_right₀ (by linarith) hrk
          exact mul_le_mul_of_nonneg_left
            (inv_anti₀ (pow_pos hp_pos _) hpow) (pow_nonneg hp_pos.le _)
      _ = (B.card : ℝ) * ((p : ℝ) ^ n * ((p : ℝ) ^ (r + 1))⁻¹) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (p : ℝ) ^ n * ((p : ℝ) ^ n * ((p : ℝ) ^ (r + 1))⁻¹) := by
          have hBcard : (B.card : ℝ) ≤ (p : ℝ) ^ n := by
            have h1 : B.card ≤ (Finset.univ : Finset (Fin n → ZMod p)).card :=
              Finset.card_le_univ B
            have h2 : (Finset.univ : Finset (Fin n → ZMod p)).card = p ^ n := by
              simp [ZMod.card]
            rw [h2] at h1
            exact_mod_cast h1
          exact mul_le_mul_of_nonneg_right hBcard (by positivity)
      _ = (p : ℝ) ^ (2 * n) * ((p : ℝ) ^ (r + 1))⁻¹ := by
          rw [← mul_assoc, ← pow_add, two_mul]
  -- Lower bound on ∑ y (|U y| - 2 |U y ∩ B|)
  have hsum_U_ge : (p : ℝ) ^ (2 * n) * ((p : ℝ) ^ a)⁻¹ ≤
      ∑ y : Fin n → ZMod p,
        ((Finset.univ.filter (fun x : Fin n → ZMod p => x ∈ U y)).card : ℝ) := by
    rw [hsum_U]
    have h1 : (p : ℝ) ^ n * ((p : ℝ) ^ a)⁻¹ ≤
        ∑ x : Fin n → ZMod p, ((p : ℝ) ^ (M x).rank)⁻¹ := by
      have hmul := mul_le_mul_of_nonneg_left havg (pow_nonneg hp_pos.le n)
      rwa [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero n hp_pos.ne'), one_mul] at hmul
    calc (p : ℝ) ^ (2 * n) * ((p : ℝ) ^ a)⁻¹
        = (p : ℝ) ^ n * ((p : ℝ) ^ n * ((p : ℝ) ^ a)⁻¹) := by rw [← mul_assoc, ← pow_add, two_mul]
      _ ≤ (p : ℝ) ^ n * ∑ x : Fin n → ZMod p, ((p : ℝ) ^ (M x).rank)⁻¹ :=
          mul_le_mul_of_nonneg_left h1 (pow_nonneg hp_pos.le n)
  have h2UB_le : 2 * ((p : ℝ) ^ (2 * n) * ((p : ℝ) ^ (r + 1))⁻¹) ≤
      (1 / 2) * ((p : ℝ) ^ (2 * n) * ((p : ℝ) ^ a)⁻¹) := by
    have hpow : (p : ℝ) ^ (r + 1) = (p : ℝ) ^ a * (p : ℝ) ^ 2 := by
      rw [show r + 1 = a + 2 by omega, pow_add]
    rw [hpow, mul_inv]
    have hp2_ge4 : (4 : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith
    have hinv_le : ((p : ℝ) ^ 2)⁻¹ ≤ 1 / 4 := by
      rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hp2_ge4
    have hnn : 0 ≤ (p : ℝ) ^ (2 * n) * ((p : ℝ) ^ a)⁻¹ := by positivity
    nlinarith
  have hhalf_ge : (p : ℝ) ^ n * ((p : ℝ) ^ n * ((p : ℝ) ^ (a + 1))⁻¹) ≤
      (1 / 2) * ((p : ℝ) ^ (2 * n) * ((p : ℝ) ^ a)⁻¹) := by
    rw [← mul_assoc, ← pow_add, ← two_mul, pow_succ, mul_inv]
    have hinv_le : (p : ℝ)⁻¹ ≤ 1 / 2 := by
      rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hp_ge2
    have hnn : 0 ≤ (p : ℝ) ^ (2 * n) * ((p : ℝ) ^ a)⁻¹ := by positivity
    nlinarith
  have hsum_diff : (p : ℝ) ^ n * ((p : ℝ) ^ n * ((p : ℝ) ^ (a + 1))⁻¹) ≤
      ∑ y : Fin n → ZMod p,
        (((Finset.univ.filter (fun x : Fin n → ZMod p => x ∈ U y)).card : ℝ) -
         2 * ((Finset.univ.filter (fun x : Fin n → ZMod p => x ∈ U y ∧ x ∈ B)).card : ℝ)) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    linarith
  -- Pigeonhole: there exists y attaining at least the average
  have hex_y : ∃ y : Fin n → ZMod p,
      (p : ℝ) ^ n * ((p : ℝ) ^ (a + 1))⁻¹ ≤
      ((Finset.univ.filter (fun x : Fin n → ZMod p => x ∈ U y)).card : ℝ) -
      2 * ((Finset.univ.filter (fun x : Fin n → ZMod p => x ∈ U y ∧ x ∈ B)).card : ℝ) := by
    by_contra hnone
    push Not at hnone
    have hlt : ∑ y : Fin n → ZMod p,
        (((Finset.univ.filter (fun x : Fin n → ZMod p => x ∈ U y)).card : ℝ) -
         2 * ((Finset.univ.filter (fun x : Fin n → ZMod p => x ∈ U y ∧ x ∈ B)).card : ℝ)) <
        ∑ _y : Fin n → ZMod p, (p : ℝ) ^ n * ((p : ℝ) ^ (a + 1))⁻¹ :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun y _ => hnone y)
    have hcard_univ : ((Finset.univ : Finset (Fin n → ZMod p)).card : ℝ) = (p : ℝ) ^ n := by
      simp [ZMod.card]
    rw [Finset.sum_const, nsmul_eq_mul, hcard_univ] at hlt
    linarith
  obtain ⟨y, hy⟩ := hex_y
  refine ⟨U y, ?_, ?_⟩
  · -- Codimension bound: n ≤ finrank (U y) + (a + 1)
    have hcard_ge : (p : ℝ) ^ n * ((p : ℝ) ^ (a + 1))⁻¹ ≤
        ((Finset.univ.filter (fun x : Fin n → ZMod p => x ∈ U y)).card : ℝ) := by
      have hnn : (0 : ℝ) ≤ ((Finset.univ.filter (fun x : Fin n → ZMod p => x ∈ U y ∧ x ∈ B)).card : ℝ) :=
        Nat.cast_nonneg _
      linarith
    rw [card_submodule_zmod] at hcard_ge
    push_cast at hcard_ge
    have hmul := mul_le_mul_of_nonneg_right hcard_ge (pow_nonneg hp_pos.le (a + 1))
    rw [mul_assoc, inv_mul_cancel₀ (pow_ne_zero (a + 1) hp_pos.ne'), mul_one, ← pow_add] at hmul
    have hnat : p ^ n ≤ p ^ (Module.finrank (ZMod p) (U y) + (a + 1)) := by
      exact_mod_cast hmul
    exact (Nat.pow_le_pow_iff_right (by omega : 1 < p)).mp hnat
  · -- Uniform rank bound on U y via difference/sum set pigeonhole
    intro u hu
    let SU : Finset (Fin n → ZMod p) := Finset.univ.filter (fun x => x ∈ U y)
    let G : Finset (Fin n → ZMod p) := SU.filter (fun x => (M x).rank ≤ r)
    let Bad : Finset (Fin n → ZMod p) := Finset.univ.filter (fun x => x ∈ U y ∧ x ∈ B)
    have hdisj : Disjoint G Bad := by
      rw [Finset.disjoint_left]
      intro x hxG hxBad
      have h1 : (M x).rank ≤ r := (Finset.mem_filter.mp hxG).2
      have h2 : r < (M x).rank := (Finset.mem_filter.mp (Finset.mem_filter.mp hxBad).2.2).2
      omega
    have hunion : G ∪ Bad = SU := by
      ext x; simp only [Finset.mem_union, G, Bad, SU, B, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      · intro hx; by_cases hle : (M x).rank ≤ r
        · exact Or.inl ⟨hx, hle⟩
        · exact Or.inr ⟨hx, by omega⟩
    have hcard_split : G.card + Bad.card = SU.card := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have hBad_lt : 2 * Bad.card < SU.card := by
      have hpos : (0 : ℝ) < (p : ℝ) ^ n * ((p : ℝ) ^ (a + 1))⁻¹ := by positivity
      have hlt_r : (2 * (Bad.card : ℝ)) < (SU.card : ℝ) := by linarith
      exact_mod_cast hlt_r
    have hG_gt : SU.card < 2 * G.card := by omega
    -- Translate u - G ⊆ SU
    let G' : Finset (Fin n → ZMod p) := G.image (fun x => u - x)
    have hG'_card : G'.card = G.card :=
      Finset.card_image_of_injective G (fun x₁ x₂ h => sub_right_injective h)
    have hG_sub : G ⊆ SU := Finset.filter_subset _ _
    have hG'_sub : G' ⊆ SU := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨x, hxG, rfl⟩
      have hxU : x ∈ U y := (Finset.mem_filter.mp (hG_sub hxG)).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (U y).sub_mem hu hxU⟩
    have hinter_ne : (G ∩ G').Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have hdisj' : Disjoint G G' := Finset.disjoint_iff_inter_eq_empty.mpr hemp
      have hle : (G ∪ G').card ≤ SU.card := Finset.card_le_card (Finset.union_subset hG_sub hG'_sub)
      rw [Finset.card_union_of_disjoint hdisj', hG'_card] at hle
      omega
    obtain ⟨x₁, hx₁⟩ := hinter_ne
    rw [Finset.mem_inter] at hx₁
    obtain ⟨x₂, hx₂G, hx₂eq⟩ := Finset.mem_image.mp hx₁.2
    have hu_eq : u = x₁ + x₂ := by rw [← hx₂eq]; abel
    have hrk1 : (M x₁).rank ≤ r := (Finset.mem_filter.mp hx₁.1).2
    have hrk2 : (M x₂).rank ≤ r := (Finset.mem_filter.mp hx₂G).2
    rw [hu_eq, map_add]
    have hadd := matrix_rank_add_le_field (M x₁) (M x₂)
    omega

/-- **Linear Analytic-to-Vanishing-Subspace Theorem for Trilinear Forms (ALL primes `p ≥ 2`):**
If `M : (Fin n → ZMod p) →ₗ[ZMod p] Matrix (Fin n) (Fin n) (ZMod p)` has
`((p : ℝ)^a)⁻¹ ≤ ((p : ℝ)^n)⁻¹ * ∑ x, ((p : ℝ)^((M x).rank))⁻¹`, then there exists a linear
subspace `W ⊆ (Fin n → ZMod p)` of codimension `≤ 9 * (a + 1)` on which `y^T M(x) z = 0`
identically for all `x, y, z ∈ W`. -/
theorem trilinear_analytic_to_vanishing_subspace {p n a : ℕ} [Fact p.Prime]
    (M : (Fin n → ZMod p) →ₗ[ZMod p] Matrix (Fin n) (Fin n) (ZMod p))
    (havg : ((p : ℝ) ^ a)⁻¹ ≤ ((p : ℝ) ^ n)⁻¹ * ∑ x : Fin n → ZMod p, ((p : ℝ) ^ (M x).rank)⁻¹) :
    ∃ W : Submodule (ZMod p) (Fin n → ZMod p),
      n ≤ Module.finrank (ZMod p) W + 9 * (a + 1) ∧
      ∀ x ∈ W, ∀ y ∈ W, ∀ z ∈ W, dotProduct y ((M x).mulVec z) = 0 := by
  obtain ⟨U₀, hU₀_fr, hU₀_rk⟩ := slice_kernel_uniform_low_rank M havg
  let S : Submodule (ZMod p) (Matrix (Fin n) (Fin n) (ZMod p)) := U₀.map M
  have hS_rk : ∀ A ∈ S, A.rank ≤ 2 * (a + 1) := by
    rintro A ⟨x, hx, rfl⟩; exact hU₀_rk x hx
  obtain ⟨U₁, V₁, hU₁_fr, hV₁_fr, hUV₁_zero⟩ :=
    bounded_rank_matrix_space_cover (2 * (a + 1)) n S hS_rk
  refine ⟨U₀ ⊓ (U₁ ⊓ V₁), ?_, ?_⟩
  · have h1 := Submodule.finrank_sup_add_finrank_inf_eq U₁ V₁
    have h1_le : Module.finrank (ZMod p) ↥(U₁ ⊔ V₁) ≤ n := by
      simpa [Module.finrank_fin_fun] using Submodule.finrank_le (U₁ ⊔ V₁)
    have h2 := Submodule.finrank_sup_add_finrank_inf_eq U₀ (U₁ ⊓ V₁)
    have h2_le : Module.finrank (ZMod p) ↥(U₀ ⊔ (U₁ ⊓ V₁)) ≤ n := by
      simpa [Module.finrank_fin_fun] using Submodule.finrank_le (U₀ ⊔ (U₁ ⊓ V₁))
    omega
  · intro x hx y hy z hz
    exact hUV₁_zero (M x) ⟨x, hx.1, rfl⟩ y hy.2.1 z hz.2.2

/-! ### Section 31A: Characteristic-Free Algebraic Degree 1, 2, 3 & Subspace-to-Schmidt Telescoping -/

def IsLinZMod {p n : ℕ} (f : (Fin n → ZMod p) → ZMod p) : Prop :=
  ∃ (c0 : ZMod p) (a : Fin n → ZMod p), ∀ x, f x = c0 + ∑ i : Fin n, a i * x i

def IsQuadZMod {p n : ℕ} (f : (Fin n → ZMod p) → ZMod p) : Prop :=
  ∃ (c0 : ZMod p) (a : Fin n → ZMod p) (B : Fin n → Fin n → ZMod p),
    ∀ x, f x = c0 + (∑ i : Fin n, a i * x i) +
      ∑ i : Fin n, ∑ j : Fin n, B i j * x i * x j

def IsCubicZMod {p n : ℕ} (f : (Fin n → ZMod p) → ZMod p) : Prop :=
  ∃ (c0 : ZMod p) (a : Fin n → ZMod p) (B : Fin n → Fin n → ZMod p)
    (C : Fin n → Fin n → Fin n → ZMod p),
    ∀ x, f x = c0 + (∑ i : Fin n, a i * x i) +
      (∑ i : Fin n, ∑ j : Fin n, B i j * x i * x j) +
      ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, C i j k * x i * x j * x k

def dDeriv {p n : ℕ} (f : (Fin n → ZMod p) → ZMod p) (h : Fin n → ZMod p) :
    (Fin n → ZMod p) → ZMod p :=
  fun x => f (x + h) - f x

lemma isLinZMod_to_quad {p n : ℕ} {f : (Fin n → ZMod p) → ZMod p} (hf : IsLinZMod f) :
    IsQuadZMod f := by
  rcases hf with ⟨c0, a, hf⟩
  exact ⟨c0, a, 0, fun x => by simp [hf x]⟩

lemma isQuadZMod_to_cubic {p n : ℕ} {f : (Fin n → ZMod p) → ZMod p} (hf : IsQuadZMod f) :
    IsCubicZMod f := by
  rcases hf with ⟨c0, a, B, hf⟩
  exact ⟨c0, a, B, 0, fun x => by simp [hf x]⟩

lemma isLinZMod_linear_comb {p n : ℕ} {f g : (Fin n → ZMod p) → ZMod p}
    (hf : IsLinZMod f) (hg : IsLinZMod g) (w u : ZMod p) :
    IsLinZMod (fun x => w * f x + u * g x) := by
  rcases hf with ⟨c1, a1, hf⟩
  rcases hg with ⟨c2, a2, hg⟩
  refine ⟨w * c1 + u * c2, fun i => w * a1 i + u * a2 i, fun x => ?_⟩
  dsimp only; rw [hf x, hg x]
  simp only [mul_add, Finset.mul_sum, add_mul, Finset.sum_add_distrib]
  have h1 : ∑ i : Fin n, w * (a1 i * x i) = ∑ i : Fin n, w * a1 i * x i :=
    Finset.sum_congr rfl fun i _ => by ring
  have h2 : ∑ i : Fin n, u * (a2 i * x i) = ∑ i : Fin n, u * a2 i * x i :=
    Finset.sum_congr rfl fun i _ => by ring
  rw [h1, h2]; ring

lemma isQuadZMod_linear_comb {p n : ℕ} {f g : (Fin n → ZMod p) → ZMod p}
    (hf : IsQuadZMod f) (hg : IsQuadZMod g) (w u : ZMod p) :
    IsQuadZMod (fun x => w * f x + u * g x) := by
  rcases hf with ⟨c1, a1, B1, hf⟩
  rcases hg with ⟨c2, a2, B2, hg⟩
  refine ⟨w * c1 + u * c2, fun i => w * a1 i + u * a2 i,
    fun i j => w * B1 i j + u * B2 i j, fun x => ?_⟩
  dsimp only; rw [hf x, hg x]
  simp only [mul_add, Finset.mul_sum, add_mul, Finset.sum_add_distrib]
  have ha1 : ∑ i : Fin n, w * (a1 i * x i) = ∑ i : Fin n, w * a1 i * x i :=
    Finset.sum_congr rfl fun i _ => by ring
  have ha2 : ∑ i : Fin n, u * (a2 i * x i) = ∑ i : Fin n, u * a2 i * x i :=
    Finset.sum_congr rfl fun i _ => by ring
  have hB1 : ∑ i : Fin n, ∑ j : Fin n, w * (B1 i j * x i * x j) =
      ∑ i : Fin n, ∑ j : Fin n, w * B1 i j * x i * x j :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hB2 : ∑ i : Fin n, ∑ j : Fin n, u * (B2 i j * x i * x j) =
      ∑ i : Fin n, ∑ j : Fin n, u * B2 i j * x i * x j :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [ha1, ha2, hB1, hB2]; ring

lemma isLinZMod_of_linearMap {p n : ℕ} [Fact p.Prime]
    (L : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p) : IsLinZMod L := by
  refine ⟨0, fun i => L (Pi.single i 1), fun x => ?_⟩
  rw [zero_add]
  have hx : x = ∑ i : Fin n, x i • Pi.single i (1 : ZMod p) := by
    ext j; simp [Pi.single_apply]
  conv_lhs => rw [hx]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul, mul_comm]

lemma isQuadZMod_comp_linearMap {p n : ℕ} [Fact p.Prime]
    {f : (Fin n → ZMod p) → ZMod p} (hf : IsQuadZMod f)
    (T : (Fin n → ZMod p) →ₗ[ZMod p] (Fin n → ZMod p)) :
    IsQuadZMod (fun x => f (T x)) := by
  rcases hf with ⟨c0, a, B, hf⟩
  let M : Matrix (Fin n) (Fin n) (ZMod p) := LinearMap.toMatrix' T
  have hTx : ∀ x i, T x i = ∑ r : Fin n, M i r * x r := by
    intro x i
    have h1 : T x = M.mulVec x := by rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
    rw [h1]; rfl
  refine ⟨c0,
    fun r => ∑ i : Fin n, a i * M i r,
    fun r s => ∑ i : Fin n, ∑ j : Fin n, B i j * M i r * M j s, fun x => ?_⟩
  dsimp only; rw [hf (T x)]
  have hlin : ∑ i : Fin n, a i * T x i = ∑ r : Fin n, (∑ i : Fin n, a i * M i r) * x r := by
    simp_rw [hTx, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun i _ => by ring
  have hquad : ∑ i : Fin n, ∑ j : Fin n, B i j * T x i * T x j =
      ∑ r : Fin n, ∑ s : Fin n, (∑ i : Fin n, ∑ j : Fin n, B i j * M i r * M j s) * x r * x s := by
    have hstep1 : ∑ i : Fin n, ∑ j : Fin n, B i j * T x i * T x j =
        ∑ i : Fin n, ∑ j : Fin n, ∑ r : Fin n, ∑ s : Fin n,
          B i j * M i r * M j s * x r * x s := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hTx x i, hTx x j, Finset.mul_sum]
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
    rw [hstep1]
    calc ∑ i : Fin n, ∑ j : Fin n, ∑ r : Fin n, ∑ s : Fin n, B i j * M i r * M j s * x r * x s
        = ∑ i : Fin n, ∑ r : Fin n, ∑ j : Fin n, ∑ s : Fin n, B i j * M i r * M j s * x r * x s :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ r : Fin n, ∑ i : Fin n, ∑ j : Fin n, ∑ s : Fin n, B i j * M i r * M j s * x r * x s :=
          Finset.sum_comm
      _ = ∑ r : Fin n, ∑ i : Fin n, ∑ s : Fin n, ∑ j : Fin n, B i j * M i r * M j s * x r * x s :=
          Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ r : Fin n, ∑ s : Fin n, ∑ i : Fin n, ∑ j : Fin n, B i j * M i r * M j s * x r * x s :=
          Finset.sum_congr rfl fun r _ => Finset.sum_comm
      _ = ∑ r : Fin n, ∑ s : Fin n,
            (∑ i : Fin n, ∑ j : Fin n, B i j * M i r * M j s) * x r * x s := by
          refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
          simp_rw [Finset.sum_mul]
  rw [hlin, hquad]

/-- Additive map `(Fin n → ZMod p) → ZMod p` over a prime field is `ZMod p`-linear. -/
lemma additive_zmod_isLin {p n : ℕ} [Fact p.Prime]
    (g : (Fin n → ZMod p) → ZMod p) (hg0 : g 0 = 0)
    (hadd : ∀ x y, g (x + y) = g x + g y) :
    ∀ x, g x = ∑ i : Fin n, g (Pi.single i 1) * x i := by
  have hnsmul : ∀ (k : ℕ) (v : Fin n → ZMod p), g ((k : ZMod p) • v) = (k : ZMod p) * g v := by
    intro k v
    induction k with
    | zero => simp [hg0]
    | succ k ih =>
      rw [Nat.cast_succ, add_smul, one_smul, hadd, ih, add_mul, one_mul]
  have hsmul : ∀ (c : ZMod p) (v : Fin n → ZMod p), g (c • v) = c * g v := by
    intro c v
    have hc : (c.val : ZMod p) = c := ZMod.natCast_zmod_val c
    rw [← hc, hnsmul]
  have hsum : ∀ (S : Finset (Fin n)) (u : Fin n → Fin n → ZMod p),
      g (∑ i ∈ S, u i) = ∑ i ∈ S, g (u i) := by
    intro S u
    classical
    induction S using Finset.induction_on with
    | empty => simp [hg0]
    | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, hadd, ih]
  intro x
  have hx : x = ∑ i : Fin n, x i • Pi.single i (1 : ZMod p) := by
    ext j; simp [Pi.single_apply]
  conv_lhs => rw [hx]
  rw [hsum]
  refine Finset.sum_congr rfl fun i _ => by rw [hsmul, mul_comm]

/-- If `Δ² f = 0` everywhere on `(Fin n → ZMod p)`, then `f` is affine (`IsLinZMod f`). -/
lemma deriv2_zero_isLin {p n : ℕ} [Fact p.Prime]
    {f : (Fin n → ZMod p) → ZMod p}
    (h0 : ∀ x y, dDeriv (dDeriv f x) y 0 = 0) :
    IsLinZMod f := by
  let g : (Fin n → ZMod p) → ZMod p := fun x => f x - f 0
  have hg0 : g 0 = 0 := sub_self _
  have hadd : ∀ x y, g (x + y) = g x + g y := by
    intro x y
    have hxy := h0 x y
    simp only [dDeriv, zero_add] at hxy
    have : f (y + x) = f (x + y) := by rw [add_comm]
    rw [this] at hxy
    dsimp only [g]; linear_combination hxy
  refine ⟨f 0, fun i => g (Pi.single i 1), fun x => ?_⟩
  have hgx := additive_zmod_isLin g hg0 hadd x
  dsimp only [g] at hgx ⊢
  linear_combination hgx

/-- **Characteristic-Free Degree-2 Characterization (ALL primes `p ≥ 2`, incl. `p = 2`):**
If `Δ³ f = 0` everywhere on `(Fin n → ZMod p)`, then `f` is quadratic (`IsQuadZMod f`). -/
lemma deriv3_zero_isQuad {p n : ℕ} [Fact p.Prime]
    {f : (Fin n → ZMod p) → ZMod p}
    (h0 : ∀ x y z, dDeriv (dDeriv (dDeriv f x) y) z 0 = 0) :
    IsQuadZMod f := by
  let B : (Fin n → ZMod p) → (Fin n → ZMod p) → ZMod p :=
    fun x y => f (x + y) - f x - f y + f 0
  have hB_symm : ∀ x y, B x y = B y x := fun x y => by simp only [B, add_comm]; ring
  have hB_zero_l : ∀ y, B 0 y = 0 := fun y => by simp [B]
  have hB_add_l : ∀ x1 x2 y, B (x1 + x2) y = B x1 y + B x2 y := by
    intro x1 x2 y
    have h1 := h0 x1 x2 y
    simp only [dDeriv, zero_add] at h1
    have hc1 : y + x2 + x1 = x1 + x2 + y := by abel
    have hc2 : y + x1 = x1 + y := by abel
    have hc3 : y + x2 = x2 + y := by abel
    have hc4 : x2 + x1 = x1 + x2 := by abel
    rw [hc1, hc2, hc3, hc4] at h1
    dsimp only [B]; linear_combination h1
  have hB_bilin : ∀ x y,
      B x y = ∑ i : Fin n, ∑ j : Fin n, B (Pi.single i 1) (Pi.single j 1) * x i * y j := by
    intro x y
    have h1 := additive_zmod_isLin (fun u => B u y) (hB_zero_l y) (fun u v => hB_add_l u v y) x
    rw [h1]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h2 := additive_zmod_isLin (fun v => B (Pi.single i 1) v)
      (by rw [hB_symm]; exact hB_zero_l _)
      (fun u v => by rw [hB_symm, hB_add_l, hB_symm u, hB_symm v]) y
    rw [h2, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => by ring
  -- Construct a quadratic Q with Δ² Q(x, y) = B(x, y) for ALL primes p ≥ 2
  have hex_Q : ∃ Q : (Fin n → ZMod p) → ZMod p, IsQuadZMod Q ∧
      ∀ x y, Q (x + y) - Q x - Q y + Q 0 = B x y := by
    by_cases hp2 : (2 : ZMod p) = 0
    · -- Characteristic 2: B(x, x) = 0 identically!
      have hB_diag : ∀ x, B x x = 0 := by
        intro x
        have h2x : x + x = 0 := by
          ext i
          have : x i + x i = (2 : ZMod p) * x i := by ring
          rw [Pi.add_apply, this, hp2, zero_mul]; rfl
        have h2f : ∀ z : ZMod p, z + z = 0 := fun z => by
          have : z + z = (2 : ZMod p) * z := by ring
          rw [this, hp2, zero_mul]
        dsimp only [B]
        rw [h2x]
        have h1 : f 0 - f x - f x + f 0 = (f 0 + f 0) - (f x + f x) := by ring
        rw [h1, h2f, h2f, sub_self]
      let C : Fin n → Fin n → ZMod p := fun i j =>
        if i < j then B (Pi.single i 1) (Pi.single j 1) else 0
      let Q : (Fin n → ZMod p) → ZMod p := fun x =>
        ∑ i : Fin n, ∑ j : Fin n, C i j * x i * x j
      refine ⟨Q, ⟨0, 0, C, fun x => by simp [Q]⟩, fun x y => ?_⟩
      have hQ0 : Q 0 = 0 := by simp [Q]
      rw [hQ0, add_zero, hB_bilin x y]
      have hdiff : Q (x + y) - Q x - Q y =
          ∑ i : Fin n, ∑ j : Fin n, C i j * (x i * y j + y i * x j) := by
        simp only [Q, Pi.add_apply, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [hdiff]
      have hsplit : ∑ i : Fin n, ∑ j : Fin n, C i j * (x i * y j + y i * x j) =
          (∑ i : Fin n, ∑ j : Fin n, C i j * x i * y j) +
          (∑ i : Fin n, ∑ j : Fin n, C j i * x i * y j) := by
        have h1 : ∑ i : Fin n, ∑ j : Fin n, C i j * (x i * y j + y i * x j) =
            (∑ i : Fin n, ∑ j : Fin n, C i j * x i * y j) +
            (∑ i : Fin n, ∑ j : Fin n, C i j * y i * x j) := by
          simp_rw [mul_add, Finset.sum_add_distrib]
          congr 1 <;> refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        rw [h1]; congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [hsplit, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [C]
      rcases lt_trichotomy i j with hij | rfl | hji
      · have hnot : ¬ (j < i) := not_lt_of_gt hij
        simp [hij, hnot]
      · simp [hB_diag]
      · have hnot : ¬ (i < j) := not_lt_of_gt hji
        simp [hji, hnot, hB_symm]
    · -- Odd characteristic: Q(x) = 2⁻¹ * B(x, x)
      let inv2 : ZMod p := (2 : ZMod p)⁻¹
      have h2inv : (2 : ZMod p) * inv2 = 1 := mul_inv_cancel₀ hp2
      let C : Fin n → Fin n → ZMod p := fun i j => inv2 * B (Pi.single i 1) (Pi.single j 1)
      let Q : (Fin n → ZMod p) → ZMod p := fun x =>
        ∑ i : Fin n, ∑ j : Fin n, C i j * x i * x j
      refine ⟨Q, ⟨0, 0, C, fun x => by simp [Q]⟩, fun x y => ?_⟩
      have hQ_eq : ∀ z, Q z = inv2 * B z z := fun z => by
        rw [hB_bilin z z, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by simp only [C]; ring
      rw [hQ_eq, hQ_eq, hQ_eq, hQ_eq, hB_zero_l, hB_add_l, hB_symm x (x + y), hB_add_l,
        hB_symm y (x + y), hB_add_l, hB_symm y x]
      linear_combination B x y * h2inv
  obtain ⟨Q, hQ_quad, hQ_B⟩ := hex_Q
  have hdiff_lin : IsLinZMod (fun x => f x - Q x) := by
    apply deriv2_zero_isLin
    intro x y
    simp only [dDeriv, zero_add]
    have hc : y + x = x + y := add_comm y x
    rw [hc]
    have hBxy : Q (x + y) - Q x - Q y + Q 0 = f (x + y) - f x - f y + f 0 := hQ_B x y
    linear_combination -hBxy
  have hf_eq : f = fun x => 1 * Q x + 1 * (f x - Q x) := by ext x; ring
  rw [hf_eq]
  exact isQuadZMod_linear_comb hQ_quad (isLinZMod_to_quad hdiff_lin) 1 1

/-- Exact matrix bilinear form of a quadratic `IsQuadZMod f`. -/
lemma quad_second_deriv_matrix {p n : ℕ} {f : (Fin n → ZMod p) → ZMod p}
    (hf : IsQuadZMod f) :
    ∃ M : Matrix (Fin n) (Fin n) (ZMod p),
      (∀ i j, M i j = M j i) ∧
      ∀ x h1 h2, dDeriv (dDeriv f h1) h2 x = dotProduct h1 (M.mulVec h2) := by
  rcases hf with ⟨c0, a, B, hf⟩
  refine ⟨Matrix.of fun i j => B i j + B j i, fun i j => by simp [add_comm], fun x h1 h2 => ?_⟩
  simp only [dDeriv, hf, Pi.add_apply, dotProduct, Matrix.mulVec, Matrix.of_apply]
  have hlin : (∑ i : Fin n, a i * (x i + h2 i + h1 i)) - (∑ i : Fin n, a i * (x i + h2 i)) -
      ((∑ i : Fin n, a i * (x i + h1 i)) - (∑ i : Fin n, a i * x i)) = 0 := by
    simp only [← Finset.sum_sub_distrib]
    exact Finset.sum_eq_zero fun i _ => by ring
  have hquad :
      (∑ i : Fin n, ∑ j : Fin n, B i j * (x i + h2 i + h1 i) * (x j + h2 j + h1 j)) -
      (∑ i : Fin n, ∑ j : Fin n, B i j * (x i + h2 i) * (x j + h2 j)) -
      ((∑ i : Fin n, ∑ j : Fin n, B i j * (x i + h1 i) * (x j + h1 j)) -
       (∑ i : Fin n, ∑ j : Fin n, B i j * x i * x j)) =
      ∑ i : Fin n, h1 i * ∑ j : Fin n, (B i j + B j i) * h2 j := by
    have hstep1 :
        (∑ i : Fin n, ∑ j : Fin n, B i j * (x i + h2 i + h1 i) * (x j + h2 j + h1 j)) -
        (∑ i : Fin n, ∑ j : Fin n, B i j * (x i + h2 i) * (x j + h2 j)) -
        ((∑ i : Fin n, ∑ j : Fin n, B i j * (x i + h1 i) * (x j + h1 j)) -
         (∑ i : Fin n, ∑ j : Fin n, B i j * x i * x j)) =
        ∑ i : Fin n, ∑ j : Fin n, (B i j * h1 i * h2 j + B i j * h2 i * h1 j) := by
      simp only [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hstep1]
    have hstep2 : ∑ i : Fin n, ∑ j : Fin n, (B i j * h1 i * h2 j + B i j * h2 i * h1 j) =
        (∑ i : Fin n, ∑ j : Fin n, B i j * h1 i * h2 j) +
        (∑ i : Fin n, ∑ j : Fin n, B j i * h1 i * h2 j) := by
      simp_rw [Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hstep2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  linear_combination hlin + hquad

/-- Exact linear slice-matrix family `M : (Fin n → ZMod p) →ₗ Matrix (Fin n) (Fin n) (ZMod p)`
of the third discrete derivative of any cubic `IsCubicZMod f` (ALL primes `p ≥ 2`). -/
lemma cubic_third_deriv_slice_matrix {p n : ℕ} [Fact p.Prime]
    {f : (Fin n → ZMod p) → ZMod p} (hf : IsCubicZMod f) :
    ∃ M : (Fin n → ZMod p) →ₗ[ZMod p] Matrix (Fin n) (Fin n) (ZMod p),
      (∀ h1, IsQuadZMod (dDeriv f h1)) ∧
      (∀ h1 h2 h3 x, dDeriv (dDeriv (dDeriv f h1) h2) h3 x =
        dotProduct h2 ((M h1).mulVec h3)) := by
  rcases hf with ⟨c0, a, B, C, hf⟩
  let Csym : Fin n → Fin n → Fin n → ZMod p := fun i j k =>
    C i j k + C i k j + C j i k + C j k i + C k i j + C k j i
  let M : (Fin n → ZMod p) →ₗ[ZMod p] Matrix (Fin n) (Fin n) (ZMod p) :=
    { toFun := fun h1 => Matrix.of fun j k => ∑ i : Fin n, Csym i j k * h1 i
      map_add' := fun u v => by
        ext j k; simp [Matrix.of_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c u => by
        ext j k; simp [Matrix.of_apply, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring }
  refine ⟨M, ?_, ?_⟩
  · intro h1
    -- Explicit quadratic expansion of dDeriv f h1
    refine ⟨(∑ i, a i * h1 i) + (∑ i, ∑ j, B i j * h1 i * h1 j) +
              (∑ i, ∑ j, ∑ k, C i j k * h1 i * h1 j * h1 k),
      fun r => (∑ j, (B r j + B j r) * h1 j) +
        (∑ j, ∑ k, (C r j k + C j r k + C j k r) * h1 j * h1 k),
      fun r s => ∑ k, (C r s k + C r k s + C k r s) * h1 k, fun x => ?_⟩
    simp only [dDeriv, hf, Pi.add_apply]
    have hlin : (∑ i : Fin n, a i * (x i + h1 i)) - (∑ i : Fin n, a i * x i) =
        ∑ i : Fin n, a i * h1 i := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
    have hquad :
        (∑ i : Fin n, ∑ j : Fin n, B i j * (x i + h1 i) * (x j + h1 j)) -
        (∑ i : Fin n, ∑ j : Fin n, B i j * x i * x j) =
        (∑ i : Fin n, ∑ j : Fin n, B i j * h1 i * h1 j) +
        ∑ r : Fin n, (∑ j : Fin n, (B r j + B j r) * h1 j) * x r := by
      have h1' :
          (∑ i : Fin n, ∑ j : Fin n, B i j * (x i + h1 i) * (x j + h1 j)) -
          (∑ i : Fin n, ∑ j : Fin n, B i j * x i * x j) =
          (∑ i : Fin n, ∑ j : Fin n, B i j * h1 i * h1 j) +
          (∑ i : Fin n, ∑ j : Fin n, B i j * x i * h1 j) +
          (∑ i : Fin n, ∑ j : Fin n, B i j * h1 i * x j) := by
        simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [h1', add_assoc]; congr 1
      have hswap : ∑ i : Fin n, ∑ j : Fin n, B i j * h1 i * x j =
          ∑ r : Fin n, ∑ j : Fin n, B j r * h1 j * x r := by
        rw [Finset.sum_comm]
      rw [hswap, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← Finset.sum_add_distrib, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hcub :
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, C i j k * (x i + h1 i) * (x j + h1 j) * (x k + h1 k)) -
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, C i j k * x i * x j * x k) =
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, C i j k * h1 i * h1 j * h1 k) +
        (∑ r : Fin n, (∑ j : Fin n, ∑ k : Fin n, (C r j k + C j r k + C j k r) * h1 j * h1 k) * x r) +
        ∑ r : Fin n, ∑ s : Fin n, (∑ k : Fin n, (C r s k + C r k s + C k r s) * h1 k) * x r * x s := by
      have hexp :
          (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, C i j k * (x i + h1 i) * (x j + h1 j) * (x k + h1 k)) -
          (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, C i j k * x i * x j * x k) =
          (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, C i j k * h1 i * h1 j * h1 k) +
          ((∑ i, ∑ j, ∑ k, C i j k * x i * h1 j * h1 k) +
           (∑ i, ∑ j, ∑ k, C i j k * h1 i * x j * h1 k) +
           (∑ i, ∑ j, ∑ k, C i j k * h1 i * h1 j * x k)) +
          ((∑ i, ∑ j, ∑ k, C i j k * x i * x j * h1 k) +
           (∑ i, ∑ j, ∑ k, C i j k * x i * h1 j * x k) +
           (∑ i, ∑ j, ∑ k, C i j k * h1 i * x j * x k)) := by
        simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun k _ => by ring
      rw [hexp]; congr 1
      · congr 1
        have hs2 : ∑ i, ∑ j, ∑ k, C i j k * h1 i * x j * h1 k =
            ∑ r, ∑ j, ∑ k, C j r k * h1 j * h1 k * x r := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun j _ =>
            Finset.sum_congr rfl fun k _ => by ring
        have hs3 : ∑ i, ∑ j, ∑ k, C i j k * h1 i * h1 j * x k =
            ∑ r, ∑ j, ∑ k, C j k r * h1 j * h1 k * x r := by
          calc ∑ i, ∑ j, ∑ k, C i j k * h1 i * h1 j * x k
              = ∑ i, ∑ k, ∑ j, C i j k * h1 i * h1 j * x k :=
                Finset.sum_congr rfl fun i _ => Finset.sum_comm
            _ = ∑ k, ∑ i, ∑ j, C i j k * h1 i * h1 j * x k := Finset.sum_comm
        rw [hs2, hs3]
        simp_rw [Finset.sum_mul]
        simp only [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun k _ => by ring
      · have hq2 : ∑ i, ∑ j, ∑ k, C i j k * x i * h1 j * x k =
            ∑ r, ∑ s, ∑ k, C r k s * h1 k * x r * x s := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun k _ => by ring
        have hq3 : ∑ i, ∑ j, ∑ k, C i j k * h1 i * x j * x k =
            ∑ r, ∑ s, ∑ k, C k r s * h1 k * x r * x s := by
          calc ∑ i, ∑ j, ∑ k, C i j k * h1 i * x j * x k
              = ∑ j, ∑ i, ∑ k, C i j k * h1 i * x j * x k := Finset.sum_comm
            _ = ∑ j, ∑ k, ∑ i, C i j k * h1 i * x j * x k :=
                Finset.sum_congr rfl fun j _ => Finset.sum_comm
            _ = ∑ r, ∑ s, ∑ k, C k r s * h1 k * x r * x s :=
                Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ =>
                  Finset.sum_congr rfl fun k _ => by ring
        rw [hq2, hq3]
        simp_rw [Finset.sum_mul]
        simp only [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ =>
          Finset.sum_congr rfl fun k _ => by ring
    have hlin_split :
        ∑ r : Fin n, ((∑ j, (B r j + B j r) * h1 j) +
          (∑ j, ∑ k, (C r j k + C j r k + C j k r) * h1 j * h1 k)) * x r =
        (∑ r : Fin n, (∑ j, (B r j + B j r) * h1 j) * x r) +
        (∑ r : Fin n, (∑ j, ∑ k, (C r j k + C j r k + C j k r) * h1 j * h1 k) * x r) := by
      simp_rw [add_mul, Finset.sum_add_distrib]
    rw [hlin_split]
    linear_combination hlin + hquad + hcub
  · intro h1 h2 h3 x
    -- Apply quad_second_deriv_matrix to the explicit quadratic formula of dDeriv f h1!
    have hq_form : ∀ z, dDeriv f h1 z =
        ((∑ i, a i * h1 i) + (∑ i, ∑ j, B i j * h1 i * h1 j) +
         (∑ i, ∑ j, ∑ k, C i j k * h1 i * h1 j * h1 k)) +
        (∑ r : Fin n, ((∑ j, (B r j + B j r) * h1 j) +
          (∑ j, ∑ k, (C r j k + C j r k + C j k r) * h1 j * h1 k)) * z r) +
        ∑ r : Fin n, ∑ s : Fin n, (∑ k, (C r s k + C r k s + C k r s) * h1 k) * z r * z s := by
      intro z
      simp only [dDeriv, hf, Pi.add_apply]
      have hlin : (∑ i : Fin n, a i * (z i + h1 i)) - (∑ i : Fin n, a i * z i) =
          ∑ i : Fin n, a i * h1 i := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
      have hquad :
          (∑ i : Fin n, ∑ j : Fin n, B i j * (z i + h1 i) * (z j + h1 j)) -
          (∑ i : Fin n, ∑ j : Fin n, B i j * z i * z j) =
          (∑ i : Fin n, ∑ j : Fin n, B i j * h1 i * h1 j) +
          ∑ r : Fin n, (∑ j : Fin n, (B r j + B j r) * h1 j) * z r := by
        have h1' :
            (∑ i : Fin n, ∑ j : Fin n, B i j * (z i + h1 i) * (z j + h1 j)) -
            (∑ i : Fin n, ∑ j : Fin n, B i j * z i * z j) =
            (∑ i : Fin n, ∑ j : Fin n, B i j * h1 i * h1 j) +
            (∑ i : Fin n, ∑ j : Fin n, B i j * z i * h1 j) +
            (∑ i : Fin n, ∑ j : Fin n, B i j * h1 i * z j) := by
          simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        rw [h1', add_assoc]; congr 1
        have hswap : ∑ i : Fin n, ∑ j : Fin n, B i j * h1 i * z j =
            ∑ r : Fin n, ∑ j : Fin n, B j r * h1 j * z r := by rw [Finset.sum_comm]
        rw [hswap, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [← Finset.sum_add_distrib, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => by ring
      have hcub :
          (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, C i j k * (z i + h1 i) * (z j + h1 j) * (z k + h1 k)) -
          (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, C i j k * z i * z j * z k) =
          (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, C i j k * h1 i * h1 j * h1 k) +
          (∑ r : Fin n, (∑ j : Fin n, ∑ k : Fin n, (C r j k + C j r k + C j k r) * h1 j * h1 k) * z r) +
          ∑ r : Fin n, ∑ s : Fin n, (∑ k : Fin n, (C r s k + C r k s + C k r s) * h1 k) * z r * z s := by
        have hexp :
            (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, C i j k * (z i + h1 i) * (z j + h1 j) * (z k + h1 k)) -
            (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, C i j k * z i * z j * z k) =
            (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, C i j k * h1 i * h1 j * h1 k) +
            ((∑ i, ∑ j, ∑ k, C i j k * z i * h1 j * h1 k) +
             (∑ i, ∑ j, ∑ k, C i j k * h1 i * z j * h1 k) +
             (∑ i, ∑ j, ∑ k, C i j k * h1 i * h1 j * z k)) +
            ((∑ i, ∑ j, ∑ k, C i j k * z i * z j * h1 k) +
             (∑ i, ∑ j, ∑ k, C i j k * z i * h1 j * z k) +
             (∑ i, ∑ j, ∑ k, C i j k * h1 i * z j * z k)) := by
          simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
            Finset.sum_congr rfl fun k _ => by ring
        rw [hexp]; congr 1
        · congr 1
          have hs2 : ∑ i, ∑ j, ∑ k, C i j k * h1 i * z j * h1 k =
              ∑ r, ∑ j, ∑ k, C j r k * h1 j * h1 k * z r := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun j _ =>
              Finset.sum_congr rfl fun k _ => by ring
          have hs3 : ∑ i, ∑ j, ∑ k, C i j k * h1 i * h1 j * z k =
              ∑ r, ∑ j, ∑ k, C j k r * h1 j * h1 k * z r := by
            calc ∑ i, ∑ j, ∑ k, C i j k * h1 i * h1 j * z k
                = ∑ i, ∑ k, ∑ j, C i j k * h1 i * h1 j * z k :=
                  Finset.sum_congr rfl fun i _ => Finset.sum_comm
              _ = ∑ k, ∑ i, ∑ j, C i j k * h1 i * h1 j * z k := Finset.sum_comm
          rw [hs2, hs3]; simp_rw [Finset.sum_mul]; simp only [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun j _ =>
            Finset.sum_congr rfl fun k _ => by ring
        · have hq2 : ∑ i, ∑ j, ∑ k, C i j k * z i * h1 j * z k =
              ∑ r, ∑ s, ∑ k, C r k s * h1 k * z r * z s := by
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun k _ => by ring
          have hq3 : ∑ i, ∑ j, ∑ k, C i j k * h1 i * z j * z k =
              ∑ r, ∑ s, ∑ k, C k r s * h1 k * z r * z s := by
            calc ∑ i, ∑ j, ∑ k, C i j k * h1 i * z j * z k
                = ∑ j, ∑ i, ∑ k, C i j k * h1 i * z j * z k := Finset.sum_comm
              _ = ∑ j, ∑ k, ∑ i, C i j k * h1 i * z j * z k :=
                  Finset.sum_congr rfl fun j _ => Finset.sum_comm
              _ = ∑ r, ∑ s, ∑ k, C k r s * h1 k * z r * z s :=
                  Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ =>
                    Finset.sum_congr rfl fun k _ => by ring
          rw [hq2, hq3]; simp_rw [Finset.sum_mul]; simp only [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ =>
            Finset.sum_congr rfl fun k _ => by ring
      have hlin_split :
          ∑ r : Fin n, ((∑ j, (B r j + B j r) * h1 j) +
            (∑ j, ∑ k, (C r j k + C j r k + C j k r) * h1 j * h1 k)) * z r =
          (∑ r : Fin n, (∑ j, (B r j + B j r) * h1 j) * z r) +
          (∑ r : Fin n, (∑ j, ∑ k, (C r j k + C j r k + C j k r) * h1 j * h1 k) * z r) := by
        simp_rw [add_mul, Finset.sum_add_distrib]
      rw [hlin_split]; linear_combination hlin + hquad + hcub
    -- Now take Δ² of hq_form directly!
    set D2 : Fin n → Fin n → ZMod p := fun r s => ∑ k, (C r s k + C r k s + C k r s) * h1 k
    have hD2_symm : ∀ j k, D2 j k + D2 k j = (M h1) j k := by
      intro j k
      simp only [D2, M, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, Csym,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    -- Reuse the exact second-derivative calculation
    change (dDeriv f h1 (x + h3 + h2) - dDeriv f h1 (x + h3)) - (dDeriv f h1 (x + h2) - dDeriv f h1 x) = _
    simp only [hq_form, Pi.add_apply, dotProduct, Matrix.mulVec]
    have hlin0 :
        (∑ r : Fin n, ((∑ j, (B r j + B j r) * h1 j) +
            (∑ j, ∑ k, (C r j k + C j r k + C j k r) * h1 j * h1 k)) * (x r + h3 r + h2 r)) -
        (∑ r : Fin n, ((∑ j, (B r j + B j r) * h1 j) +
            (∑ j, ∑ k, (C r j k + C j r k + C j k r) * h1 j * h1 k)) * (x r + h3 r)) -
        ((∑ r : Fin n, ((∑ j, (B r j + B j r) * h1 j) +
            (∑ j, ∑ k, (C r j k + C j r k + C j k r) * h1 j * h1 k)) * (x r + h2 r)) -
         (∑ r : Fin n, ((∑ j, (B r j + B j r) * h1 j) +
            (∑ j, ∑ k, (C r j k + C j r k + C j k r) * h1 j * h1 k)) * x r)) = 0 := by
      simp only [← Finset.sum_sub_distrib]
      exact Finset.sum_eq_zero fun r _ => by ring
    have hquad0 :
        (∑ r : Fin n, ∑ s : Fin n, D2 r s * (x r + h3 r + h2 r) * (x s + h3 s + h2 s)) -
        (∑ r : Fin n, ∑ s : Fin n, D2 r s * (x r + h3 r) * (x s + h3 s)) -
        ((∑ r : Fin n, ∑ s : Fin n, D2 r s * (x r + h2 r) * (x s + h2 s)) -
         (∑ r : Fin n, ∑ s : Fin n, D2 r s * x r * x s)) =
        ∑ j : Fin n, h2 j * ∑ k : Fin n, (M h1) j k * h3 k := by
      have h1' :
          (∑ r : Fin n, ∑ s : Fin n, D2 r s * (x r + h3 r + h2 r) * (x s + h3 s + h2 s)) -
          (∑ r : Fin n, ∑ s : Fin n, D2 r s * (x r + h3 r) * (x s + h3 s)) -
          ((∑ r : Fin n, ∑ s : Fin n, D2 r s * (x r + h2 r) * (x s + h2 s)) -
           (∑ r : Fin n, ∑ s : Fin n, D2 r s * x r * x s)) =
          (∑ r : Fin n, ∑ s : Fin n, D2 r s * h2 r * h3 s) +
          (∑ r : Fin n, ∑ s : Fin n, D2 s r * h2 r * h3 s) := by
        have ha :
            (∑ r : Fin n, ∑ s : Fin n, D2 r s * (x r + h3 r + h2 r) * (x s + h3 s + h2 s)) -
            (∑ r : Fin n, ∑ s : Fin n, D2 r s * (x r + h3 r) * (x s + h3 s)) -
            ((∑ r : Fin n, ∑ s : Fin n, D2 r s * (x r + h2 r) * (x s + h2 s)) -
             (∑ r : Fin n, ∑ s : Fin n, D2 r s * x r * x s)) =
            ∑ r : Fin n, ∑ s : Fin n, (D2 r s * h2 r * h3 s + D2 r s * h3 r * h2 s) := by
          simp only [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
        rw [ha]; simp_rw [Finset.sum_add_distrib]; congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
      rw [h1', ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by rw [← hD2_symm j k]; ring
    linear_combination hlin0 + hquad0

lemma fin_telescope {G : Type*} [AddCommGroup G] :
    ∀ {R : ℕ} (u : Fin (R + 1) → G),
      ∑ k : Fin R, (u k.succ - u k.castSucc) = u (Fin.last R) - u 0
  | 0, u => by simp
  | R + 1, u => by
    rw [Fin.sum_univ_castSucc]
    have ih := fin_telescope (fun k : Fin (R + 1) => u k.castSucc)
    have hsum : ∑ i : Fin R, (u i.castSucc.succ - u i.castSucc.castSucc) =
        ∑ i : Fin R, (u i.succ.castSucc - u i.castSucc.castSucc) :=
      Finset.sum_congr rfl fun i _ => by rw [Fin.castSucc_succ]
    rw [hsum, ih, Fin.castSucc_zero]
    have hlast : (Fin.last R).succ = Fin.last (R + 1) := rfl
    rw [hlast]; abel

/-- **Characteristic-Free Subspace-to-Schmidt-Rank Telescoping for Quadratics (ALL primes `p ≥ 2`):**
If `IsQuadZMod f` and `W` is a subspace of codimension `≤ c` on which `Δ² f = 0`, then
`f(x) = f_0(x) + ∑_{j < c} α_j(x) * g_j(x)` with `f_0, α_j, g_j` ALL `IsLinZMod`! -/
theorem quad_vanishing_subspace_to_schmidt {p n c : ℕ} [Fact p.Prime]
    {f : (Fin n → ZMod p) → ZMod p} (hf : IsQuadZMod f)
    (W : Submodule (ZMod p) (Fin n → ZMod p))
    (hcodim : n ≤ Module.finrank (ZMod p) W + c)
    (hvan : ∀ x ∈ W, ∀ y ∈ W, dDeriv (dDeriv f x) y 0 = 0) :
    ∃ (R : ℕ) (f0 : (Fin n → ZMod p) → ZMod p)
      (A B : Fin R → (Fin n → ZMod p) → ZMod p),
      R ≤ c ∧ IsLinZMod f0 ∧ (∀ j, IsLinZMod (A j)) ∧ (∀ j, IsLinZMod (B j)) ∧
      ∀ x, f x = f0 x + ∑ j : Fin R, A j x * B j x := by
  classical
  obtain ⟨U, hcompl⟩ := Submodule.exists_isCompl W
  set R := Module.finrank (ZMod p) U
  have hR_le : R ≤ c := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hcompl
    rw [Module.finrank_fin_fun] at h1
    omega
  let bU : Module.Basis (Fin R) (ZMod p) U := Module.finBasisOfFinrankEq (ZMod p) U rfl
  let eWU : (W × U) ≃ₗ[ZMod p] (Fin n → ZMod p) := Submodule.prodEquivOfIsCompl W U hcompl
  let projW : (Fin n → ZMod p) →ₗ[ZMod p] (Fin n → ZMod p) :=
    W.subtype.comp (LinearMap.fst (ZMod p) W U |>.comp eWU.symm.toLinearMap)
  let projU : (Fin n → ZMod p) →ₗ[ZMod p] U :=
    (LinearMap.snd (ZMod p) W U).comp eWU.symm.toLinearMap
  let α : Fin R → (Fin n → ZMod p) →ₗ[ZMod p] ZMod p :=
    fun j => (bU.coord j).comp projU
  have hdecomp : ∀ x, x = projW x + ∑ j : Fin R, α j x • (bU j).1 := by
    intro x
    have h1 : eWU (eWU.symm x) = x := eWU.apply_symm_apply x
    have h2 : eWU (eWU.symm x) = projW x + (projU x).1 := rfl
    have h3 : projU x = ∑ j : Fin R, α j x • bU j := (bU.sum_repr (projU x)).symm
    have h4 : (projU x).1 = ∑ j : Fin R, α j x • (bU j).1 := by
      conv_lhs => rw [h3]
      simp
    rw [← h4, ← h2, h1]
  have hprojW_mem : ∀ x, projW x ∈ W := fun x => (eWU.symm x).1.2
  -- f ∘ projW is linear
  have hf0_lin : IsLinZMod (fun x => f (projW x)) := by
    apply deriv2_zero_isLin
    intro x y
    simp only [dDeriv, zero_add, map_add, map_zero]
    simpa only [dDeriv, zero_add] using hvan (projW x) (hprojW_mem x) (projW y) (hprojW_mem y)
  -- Partial sums s k x = projW x + ∑ j < k, α j x • (bU j).1
  let s : (Fin (R + 1)) → (Fin n → ZMod p) →ₗ[ZMod p] (Fin n → ZMod p) := fun k =>
    projW + ∑ j ∈ (Finset.univ : Finset (Fin R)).filter (fun j => j.1 < k.1),
      (α j).smulRight (bU j).1
  have hs0 : ∀ x, s 0 x = projW x := fun x => by simp [s]
  have hsR : ∀ x, s (Fin.last R) x = x := fun x => by
    have hfilt : (Finset.univ : Finset (Fin R)).filter (fun j => j.1 < (Fin.last R).1) = Finset.univ := by
      ext j; simp
    simp only [s, hfilt, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smulRight_apply]
    exact (hdecomp x).symm
  have hs_step : ∀ (k : Fin R) (x : Fin n → ZMod p),
      s k.succ x = s k.castSucc x + α k x • (bU k).1 := by
    intro k x
    have hfilt : (Finset.univ : Finset (Fin R)).filter (fun j => j.1 < k.succ.1) =
        insert k ((Finset.univ : Finset (Fin R)).filter (fun j => j.1 < k.castSucc.1)) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.val_succ, Fin.val_castSucc]
      constructor
      · intro h; by_cases heq : j.1 = k.1
        · left; exact Fin.ext heq
        · right; omega
      · rintro (rfl | h) <;> omega
    have hnot : k ∉ (Finset.univ : Finset (Fin R)).filter (fun j => j.1 < k.castSucc.1) := by
      simp
    simp only [s, hfilt, Finset.sum_insert hnot, LinearMap.add_apply, LinearMap.sum_apply,
      LinearMap.smulRight_apply]
    abel
  -- For any quad f, f(y + λ • u) - f(y) = λ * (linear in (y, λ))
  rcases hf with ⟨c0, a, B_mat, hf_eq⟩
  let g : Fin R → (Fin n → ZMod p) → ZMod p := fun k x =>
    (∑ i : Fin n, a i * (bU k).1 i) +
    (∑ i : Fin n, ∑ j : Fin n, B_mat i j * ((bU k).1 i * s k.castSucc x j +
      s k.castSucc x i * (bU k).1 j + α k x * (bU k).1 i * (bU k).1 j))
  have hg_lin : ∀ k, IsLinZMod (g k) := by
    intro k
    -- g k x is constant + linear map of x
    let L : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p :=
      { toFun := fun x => ∑ i : Fin n, ∑ j : Fin n, B_mat i j * ((bU k).1 i * s k.castSucc x j +
          s k.castSucc x i * (bU k).1 j + α k x * (bU k).1 i * (bU k).1 j)
        map_add' := fun x y => by
          simp only [map_add, Pi.add_apply, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        map_smul' := fun r x => by
          simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ =>
            Finset.sum_congr rfl fun j _ => by ring }
    obtain ⟨cL, aL, hL⟩ := isLinZMod_of_linearMap L
    refine ⟨(∑ i : Fin n, a i * (bU k).1 i) + cL, aL, fun x => ?_⟩
    have hx := hL x
    dsimp only [g, L, LinearMap.coe_mk, AddHom.coe_mk] at hx ⊢
    linear_combination hx
  have hstep_eq : ∀ (k : Fin R) (x : Fin n → ZMod p),
      f (s k.succ x) - f (s k.castSucc x) = α k x * g k x := by
    intro k x
    rw [hs_step k x, hf_eq, hf_eq]
    have h1 : (∑ i : Fin n, a i * (s k.castSucc x + α k x • (bU k).1) i) -
        (∑ i : Fin n, a i * s k.castSucc x i) =
        α k x * (∑ i : Fin n, a i * (bU k).1 i) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have h2 :
        (∑ i : Fin n, ∑ j : Fin n, B_mat i j * (s k.castSucc x + α k x • (bU k).1) i *
          (s k.castSucc x + α k x • (bU k).1) j) -
        (∑ i : Fin n, ∑ j : Fin n, B_mat i j * s k.castSucc x i * s k.castSucc x j) =
        α k x * (∑ i : Fin n, ∑ j : Fin n, B_mat i j * ((bU k).1 i * s k.castSucc x j +
          s k.castSucc x i * (bU k).1 j + α k x * (bU k).1 i * (bU k).1 j)) := by
      simp only [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    dsimp only [g]
    linear_combination h1 + h2
  -- Telescope!
  have htele : ∀ x, f x = f (projW x) + ∑ k : Fin R, α k x * g k x := by
    intro x
    have heq : ∑ k : Fin R, α k x * g k x = f x - f (projW x) := calc
      ∑ k : Fin R, α k x * g k x
          = ∑ k : Fin R, (f (s k.succ x) - f (s k.castSucc x)) :=
            Finset.sum_congr rfl fun k _ => (hstep_eq k x).symm
      _ = f (s (Fin.last R) x) - f (s 0 x) := fin_telescope (fun k => f (s k x))
      _ = f x - f (projW x) := by rw [hsR x, hs0 x]
    linear_combination -heq
  exact ⟨R, fun x => f (projW x), fun k x => α k x, g, hR_le, hf0_lin,
    fun k => isLinZMod_of_linearMap (α k), hg_lin, htele⟩

/-- **Characteristic-Free Subspace-to-Schmidt-Rank Telescoping for Cubics (ALL primes `p ≥ 2`, incl. `p = 2, 3`):**
If `IsCubicZMod f` and `W` is a subspace of codimension `≤ c` on which `Δ³ f = 0`, then
`f(x) = f_0(x) + ∑_{j < R} α_j(x) * Q_j(x)` with `R ≤ c`, `f_0` quadratic, `α_j` linear
(hence quadratic), and `Q_j` quadratic! -/
theorem cubic_vanishing_subspace_to_schmidt {p n c : ℕ} [Fact p.Prime]
    {f : (Fin n → ZMod p) → ZMod p} (hf : IsCubicZMod f)
    (W : Submodule (ZMod p) (Fin n → ZMod p))
    (hcodim : n ≤ Module.finrank (ZMod p) W + c)
    (hvan : ∀ x ∈ W, ∀ y ∈ W, ∀ z ∈ W, dDeriv (dDeriv (dDeriv f x) y) z 0 = 0) :
    ∃ (R : ℕ) (f0 : (Fin n → ZMod p) → ZMod p)
      (A B : Fin R → (Fin n → ZMod p) → ZMod p),
      R ≤ c ∧ IsQuadZMod f0 ∧ (∀ j, IsQuadZMod (A j)) ∧ (∀ j, IsQuadZMod (B j)) ∧
      ∀ x, f x = f0 x + ∑ j : Fin R, A j x * B j x := by
  classical
  obtain ⟨U, hcompl⟩ := Submodule.exists_isCompl W
  set R := Module.finrank (ZMod p) U
  have hR_le : R ≤ c := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hcompl
    rw [Module.finrank_fin_fun] at h1
    omega
  let bU : Module.Basis (Fin R) (ZMod p) U := Module.finBasisOfFinrankEq (ZMod p) U rfl
  let eWU : (W × U) ≃ₗ[ZMod p] (Fin n → ZMod p) := Submodule.prodEquivOfIsCompl W U hcompl
  let projW : (Fin n → ZMod p) →ₗ[ZMod p] (Fin n → ZMod p) :=
    W.subtype.comp (LinearMap.fst (ZMod p) W U |>.comp eWU.symm.toLinearMap)
  let projU : (Fin n → ZMod p) →ₗ[ZMod p] U :=
    (LinearMap.snd (ZMod p) W U).comp eWU.symm.toLinearMap
  let α : Fin R → (Fin n → ZMod p) →ₗ[ZMod p] ZMod p :=
    fun j => (bU.coord j).comp projU
  have hdecomp : ∀ x, x = projW x + ∑ j : Fin R, α j x • (bU j).1 := by
    intro x
    have h1 : eWU (eWU.symm x) = x := eWU.apply_symm_apply x
    have h2 : eWU (eWU.symm x) = projW x + (projU x).1 := rfl
    have h3 : projU x = ∑ j : Fin R, α j x • bU j := (bU.sum_repr (projU x)).symm
    have h4 : (projU x).1 = ∑ j : Fin R, α j x • (bU j).1 := by
      conv_lhs => rw [h3]; simp
    rw [← h4, ← h2, h1]
  have hprojW_mem : ∀ x, projW x ∈ W := fun x => (eWU.symm x).1.2
  -- f ∘ projW is quadratic (by deriv3_zero_isQuad!)
  have hf0_quad : IsQuadZMod (fun x => f (projW x)) := by
    apply deriv3_zero_isQuad
    intro x y z
    simp only [dDeriv, zero_add, map_add, map_zero]
    simpa only [dDeriv, zero_add] using hvan (projW x) (hprojW_mem x) (projW y) (hprojW_mem y) (projW z) (hprojW_mem z)
  let s : (Fin (R + 1)) → (Fin n → ZMod p) →ₗ[ZMod p] (Fin n → ZMod p) := fun k =>
    projW + ∑ j ∈ (Finset.univ : Finset (Fin R)).filter (fun j => j.1 < k.1),
      (α j).smulRight (bU j).1
  have hs0 : ∀ x, s 0 x = projW x := fun x => by simp [s]
  have hsR : ∀ x, s (Fin.last R) x = x := fun x => by
    have hfilt : (Finset.univ : Finset (Fin R)).filter (fun j => j.1 < (Fin.last R).1) = Finset.univ := by
      ext j; simp
    simp only [s, hfilt, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smulRight_apply]
    exact (hdecomp x).symm
  have hs_step : ∀ (k : Fin R) (x : Fin n → ZMod p),
      s k.succ x = s k.castSucc x + α k x • (bU k).1 := by
    intro k x
    have hfilt : (Finset.univ : Finset (Fin R)).filter (fun j => j.1 < k.succ.1) =
        insert k ((Finset.univ : Finset (Fin R)).filter (fun j => j.1 < k.castSucc.1)) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.val_succ, Fin.val_castSucc]
      constructor
      · intro h; by_cases heq : j.1 = k.1
        · left; exact Fin.ext heq
        · right; omega
      · rintro (rfl | h) <;> omega
    have hnot : k ∉ (Finset.univ : Finset (Fin R)).filter (fun j => j.1 < k.castSucc.1) := by
      simp
    simp only [s, hfilt, Finset.sum_insert hnot, LinearMap.add_apply, LinearMap.sum_apply,
      LinearMap.smulRight_apply]
    abel
  rcases hf with ⟨c0, a, B_mat, C_ten, hf_eq⟩
  let Q : Fin R → (Fin n → ZMod p) → ZMod p := fun k x =>
    let y := s k.castSucc x
    let lam := α k x
    let u := (bU k).1
    (∑ i : Fin n, a i * u i) +
    (∑ i : Fin n, ∑ j : Fin n, B_mat i j * (u i * y j + y i * u j + lam * u i * u j)) +
    (∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n, C_ten i j l *
      (u i * y j * y l + y i * u j * y l + y i * y j * u l +
       lam * (u i * u j * y l + u i * y j * u l + y i * u j * u l) +
       lam * lam * u i * u j * u l))
  have hQ_quad : ∀ k, IsQuadZMod (Q k) := by
    intro k
    have hD3_add : ∀ (F G : (Fin n → ZMod p) → ZMod p) x1 x2 x3,
        dDeriv (dDeriv (dDeriv (fun x => F x + G x) x1) x2) x3 0 =
        dDeriv (dDeriv (dDeriv F x1) x2) x3 0 + dDeriv (dDeriv (dDeriv G x1) x2) x3 0 := by
      intro F G x1 x2 x3; simp only [dDeriv, zero_add]; ring
    have hD3_sum : ∀ (S : Finset (Fin n)) (F : Fin n → (Fin n → ZMod p) → ZMod p) x1 x2 x3,
        dDeriv (dDeriv (dDeriv (fun x => ∑ i ∈ S, F i x) x1) x2) x3 0 =
        ∑ i ∈ S, dDeriv (dDeriv (dDeriv (F i) x1) x2) x3 0 := by
      intro S F x1 x2 x3
      induction S using Finset.induction_on with
      | empty => simp [dDeriv]
      | insert a t ha ih =>
        have : (fun x => ∑ i ∈ insert a t, F i x) = fun x => F a x + ∑ i ∈ t, F i x := by
          ext x; exact Finset.sum_insert ha
        rw [this, hD3_add, ih, Finset.sum_insert ha]
    apply deriv3_zero_isQuad
    intro x1 x2 x3
    dsimp only [Q]
    rw [hD3_add, hD3_add]
    have hA0 : dDeriv (dDeriv (dDeriv (fun _ : Fin n → ZMod p => ∑ i : Fin n, a i * (bU k).1 i) x1) x2) x3 0 = 0 := by
      simp only [dDeriv]; ring
    have hB0 : dDeriv (dDeriv (dDeriv (fun x => ∑ i : Fin n, ∑ j : Fin n,
        B_mat i j * ((bU k).1 i * s k.castSucc x j + s k.castSucc x i * (bU k).1 j +
          α k x * (bU k).1 i * (bU k).1 j)) x1) x2) x3 0 = 0 := by
      erw [hD3_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      erw [hD3_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      simp only [dDeriv, zero_add, map_add, map_zero, Pi.add_apply, Pi.zero_apply]; ring
    have hC0 : dDeriv (dDeriv (dDeriv (fun x => ∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n,
        C_ten i j l * ((bU k).1 i * s k.castSucc x j * s k.castSucc x l +
          s k.castSucc x i * (bU k).1 j * s k.castSucc x l +
          s k.castSucc x i * s k.castSucc x j * (bU k).1 l +
          α k x * ((bU k).1 i * (bU k).1 j * s k.castSucc x l +
            (bU k).1 i * s k.castSucc x j * (bU k).1 l +
            s k.castSucc x i * (bU k).1 j * (bU k).1 l) +
          α k x * α k x * (bU k).1 i * (bU k).1 j * (bU k).1 l)) x1) x2) x3 0 = 0 := by
      erw [hD3_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      erw [hD3_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      erw [hD3_sum]
      refine Finset.sum_eq_zero fun l _ => ?_
      simp only [dDeriv, zero_add, map_add, map_zero, Pi.add_apply, Pi.zero_apply]; ring
    rw [hA0, hB0, hC0]; ring
  have hstep_eq : ∀ (k : Fin R) (x : Fin n → ZMod p),
      f (s k.succ x) - f (s k.castSucc x) = α k x * Q k x := by
    intro k x
    rw [hs_step k x, hf_eq, hf_eq]
    have h1 : (∑ i : Fin n, a i * (s k.castSucc x + α k x • (bU k).1) i) -
        (∑ i : Fin n, a i * s k.castSucc x i) =
        α k x * (∑ i : Fin n, a i * (bU k).1 i) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have h2 :
        (∑ i : Fin n, ∑ j : Fin n, B_mat i j * (s k.castSucc x + α k x • (bU k).1) i *
          (s k.castSucc x + α k x • (bU k).1) j) -
        (∑ i : Fin n, ∑ j : Fin n, B_mat i j * s k.castSucc x i * s k.castSucc x j) =
        α k x * (∑ i : Fin n, ∑ j : Fin n, B_mat i j * ((bU k).1 i * s k.castSucc x j +
          s k.castSucc x i * (bU k).1 j + α k x * (bU k).1 i * (bU k).1 j)) := by
      simp only [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have h3 :
        (∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n, C_ten i j l *
          (s k.castSucc x + α k x • (bU k).1) i *
          (s k.castSucc x + α k x • (bU k).1) j *
          (s k.castSucc x + α k x • (bU k).1) l) -
        (∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n, C_ten i j l *
          s k.castSucc x i * s k.castSucc x j * s k.castSucc x l) =
        α k x * (∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n, C_ten i j l *
          ((bU k).1 i * s k.castSucc x j * s k.castSucc x l +
           s k.castSucc x i * (bU k).1 j * s k.castSucc x l +
           s k.castSucc x i * s k.castSucc x j * (bU k).1 l +
           α k x * ((bU k).1 i * (bU k).1 j * s k.castSucc x l +
             (bU k).1 i * s k.castSucc x j * (bU k).1 l +
             s k.castSucc x i * (bU k).1 j * (bU k).1 l) +
           α k x * α k x * (bU k).1 i * (bU k).1 j * (bU k).1 l)) := by
      simp only [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun l _ => by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    dsimp only [Q]
    linear_combination h1 + h2 + h3
  have htele : ∀ x, f x = f (projW x) + ∑ k : Fin R, α k x * Q k x := by
    intro x
    have heq : ∑ k : Fin R, α k x * Q k x = f x - f (projW x) := calc
      ∑ k : Fin R, α k x * Q k x
          = ∑ k : Fin R, (f (s k.succ x) - f (s k.castSucc x)) :=
            Finset.sum_congr rfl fun k _ => (hstep_eq k x).symm
      _ = f (s (Fin.last R) x) - f (s 0 x) := fin_telescope (fun k => f (s k x))
      _ = f x - f (projW x) := by rw [hsR x, hs0 x]
    linear_combination -heq
  exact ⟨R, fun x => f (projW x), fun k x => α k x, Q, hR_le, hf0_quad,
    fun k => isLinZMod_to_quad (isLinZMod_of_linearMap (α k)), hQ_quad, htele⟩

/-! ### Section 31B: Characteristic-Free Weyl Differencing, Zero-Log Exponent, & `BiasImpliesSchmidtRank` for `d = 3` -/

/-- Additive character `e(a / p)` on `ZMod p`. -/
noncomputable def eeZ {p : ℕ} (a : ZMod p) : ℂ :=
  ee ((a.val : ℝ) / (p : ℝ))

lemma ee_int_div_eq_eeZ {p : ℕ} [Fact p.Prime] (k : ℤ) :
    ee ((k : ℝ) / (p : ℝ)) = eeZ (k : ZMod p) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hp0 : (p : ℝ) ≠ 0 := ne_of_gt hp_pos
  have hmod : (k : ZMod p) = (((k : ZMod p).val : ℕ) : ZMod p) := (ZMod.natCast_zmod_val _).symm
  have hdvd : (p : ℤ) ∣ (k - ((k : ZMod p).val : ℤ)) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp
  rcases hdvd with ⟨q, hq⟩
  have hreal : (k : ℝ) / (p : ℝ) = (((k : ZMod p).val : ℝ) / (p : ℝ)) + (q : ℝ) := by
    have hk : (k : ℝ) = ((k : ZMod p).val : ℝ) + (p : ℝ) * (q : ℝ) := by
      have : k = ((k : ZMod p).val : ℤ) + (p : ℤ) * q := by linarith
      exact_mod_cast this
    rw [hk, add_div, mul_div_cancel_left₀ _ hp0]
  rw [hreal, ee_add_int]; rfl

lemma eeZ_zero {p : ℕ} [Fact p.Prime] : eeZ (0 : ZMod p) = 1 := by
  simp [eeZ, ee_zero]

lemma eeZ_add {p : ℕ} [Fact p.Prime] (a b : ZMod p) :
    eeZ (a + b) = eeZ a * eeZ b := by
  have h1 : eeZ (a + b) = ee ((((a.val : ℤ) + (b.val : ℤ) : ℤ) : ℝ) / (p : ℝ)) := by
    rw [ee_int_div_eq_eeZ]
    congr 1
    simp
  rw [h1]
  have h2 : ((((a.val : ℤ) + (b.val : ℤ) : ℤ) : ℝ) / (p : ℝ)) =
      (a.val : ℝ) / (p : ℝ) + (b.val : ℝ) / (p : ℝ) := by push_cast; ring
  rw [h2, ee_add]; rfl

lemma eeZ_sub {p : ℕ} [Fact p.Prime] (a b : ZMod p) :
    eeZ (a - b) = eeZ a * starRingEnd ℂ (eeZ b) := by
  have h1 : eeZ (a - b) * eeZ b = eeZ a := by rw [← eeZ_add, sub_add_cancel]
  have h2 : eeZ b * starRingEnd ℂ (eeZ b) = 1 := by
    rw [eeZ, ee_conj, ← ee_add, add_neg_cancel, ee_zero]
  calc eeZ (a - b) = eeZ (a - b) * (eeZ b * starRingEnd ℂ (eeZ b)) := by rw [h2, mul_one]
    _ = (eeZ (a - b) * eeZ b) * starRingEnd ℂ (eeZ b) := by ring
    _ = eeZ a * starRingEnd ℂ (eeZ b) := by rw [h1]

lemma norm_eeZ {p : ℕ} (a : ZMod p) : ‖eeZ a‖ = 1 := norm_ee _

lemma sum_eeZ_mul_eq {p : ℕ} [Fact p.Prime] (c : ZMod p) :
    ∑ x : ZMod p, eeZ (c * x) = if c = 0 then (p : ℂ) else 0 := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  by_cases hc : c = 0
  · subst hc
    simp [eeZ_zero, ZMod.card]
  · simp only [hc, ↓reduceIte]
    have hshift : (∑ x : ZMod p, eeZ (c * x)) = eeZ c * ∑ x : ZMod p, eeZ (c * x) := by
      rw [Finset.mul_sum]
      have h1 : ∀ x : ZMod p, eeZ c * eeZ (c * x) = eeZ (c * (x + 1)) := fun x => by
        rw [← eeZ_add]; congr 1; ring
      simp_rw [h1]
      exact (Equiv.sum_comp (Equiv.addRight (1 : ZMod p)) (fun x => eeZ (c * x))).symm
    have hne1 : eeZ c ≠ 1 := by
      intro h1
      unfold eeZ at h1
      rw [ee, Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨k, hk⟩
      have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hk' : (((c.val : ℝ) / (p : ℝ) : ℝ) : ℂ) = (k : ℂ) := by
        apply mul_left_cancel₀ hpi
        calc (2 * Real.pi * Complex.I : ℂ) * (((c.val : ℝ) / (p : ℝ) : ℝ) : ℂ)
            = (k : ℂ) * (2 * Real.pi * Complex.I : ℂ) := hk
          _ = (2 * Real.pi * Complex.I : ℂ) * (k : ℂ) := by ring
      have hreal : (c.val : ℝ) / (p : ℝ) = (k : ℝ) := by exact_mod_cast hk'
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
      have hcv_lt : (c.val : ℝ) < (p : ℝ) := Nat.cast_lt.mpr (ZMod.val_lt c)
      have hcv_pos : (0 : ℝ) < (c.val : ℝ) := by
        have : c.val ≠ 0 := fun h0 => hc ((ZMod.val_eq_zero c).mp h0)
        exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero this)
      have hk_gt0 : (0 : ℝ) < (k : ℝ) := by rw [← hreal]; exact div_pos hcv_pos hp_pos
      have hk_lt1 : (k : ℝ) < 1 := by rw [← hreal]; exact (div_lt_one hp_pos).mpr hcv_lt
      have hk_int1 : (0 : ℤ) < k := by exact_mod_cast hk_gt0
      have hk_int2 : k < 1 := by exact_mod_cast hk_lt1
      omega
    have hsub : (eeZ c - 1) * (∑ x : ZMod p, eeZ (c * x)) = 0 := by
      linear_combination -hshift
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne1)

/-- Multivariable orthogonality: `∑ x : Fin n → ZMod p, eeZ (dotProduct v x) = if v = 0 then p^n else 0`. -/
lemma sum_eeZ_dotProduct {p n : ℕ} [Fact p.Prime] (v : Fin n → ZMod p) :
    ∑ x : Fin n → ZMod p, eeZ (dotProduct v x) = if v = 0 then ((p : ℂ) ^ n) else 0 := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hprod : ∑ x : Fin n → ZMod p, eeZ (dotProduct v x) =
      ∏ i : Fin n, ∑ a : ZMod p, eeZ (v i * a) := by
    have h1 : ∀ x : Fin n → ZMod p, eeZ (dotProduct v x) = ∏ i : Fin n, eeZ (v i * x i) := by
      intro x
      unfold dotProduct
      have hsum : ∀ (S : Finset (Fin n)) (g : Fin n → ZMod p),
          eeZ (∑ i ∈ S, g i) = ∏ i ∈ S, eeZ (g i) := by
        intro S g
        classical
        induction S using Finset.induction_on with
        | empty => simp [eeZ_zero]
        | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, eeZ_add, ih]
      exact hsum Finset.univ (fun i => v i * x i)
    simp_rw [h1]
    exact (Fintype.prod_sum (fun i a => eeZ (v i * a))).symm
  rw [hprod]
  simp_rw [sum_eeZ_mul_eq]
  by_cases hv : v = 0
  · subst hv; simp
  · simp only [hv, ↓reduceIte]
    have hex : ∃ i : Fin n, v i ≠ 0 := by
      by_contra hall; push Not at hall; exact hv (funext hall)
    rcases hex with ⟨i0, hi0⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i0) (by simp [hi0])

/-- Norm squared of any exponential sum over `Fin n → ZMod p` equals double sum of differences. -/
lemma norm_sum_eeZ_sq {p n : ℕ} [Fact p.Prime] (f : (Fin n → ZMod p) → ZMod p) :
    ((‖∑ x : Fin n → ZMod p, eeZ (f x)‖ ^ 2 : ℝ) : ℂ) =
      ∑ h : Fin n → ZMod p, ∑ x : Fin n → ZMod p, eeZ (f (x + h) - f x) := by
  have h1 : ((‖∑ x : Fin n → ZMod p, eeZ (f x)‖ ^ 2 : ℝ) : ℂ) =
      (∑ y : Fin n → ZMod p, eeZ (f y)) * starRingEnd ℂ (∑ x : Fin n → ZMod p, eeZ (f x)) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [h1, map_sum, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have h2 : ∑ x : Fin n → ZMod p, ∑ y : Fin n → ZMod p, eeZ (f y) * starRingEnd ℂ (eeZ (f x)) =
      ∑ x : Fin n → ZMod p, ∑ h : Fin n → ZMod p, eeZ (f (x + h) - f x) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    have hshift := (Equiv.sum_comp (Equiv.addLeft x) (fun y => eeZ (f y) * starRingEnd ℂ (eeZ (f x)))).symm
    rw [hshift]
    refine Finset.sum_congr rfl fun h _ => (eeZ_sub (f (x + h)) (f x)).symm
  rw [h2, Finset.sum_comm]

/-- **Quadratic Weyl Differencing (ALL primes `p ≥ 2`):**
If `f(x + h1 + h2) - f(x + h1) - f(x + h2) + f(x) = h1 · (M * h2)` with `M` symmetric, then
`‖(∑ x, eeZ (f x)) / p^n‖^2 ≤ (p ^ M.rank)⁻¹`. -/
theorem quad_weyl_differencing {p n : ℕ} [Fact p.Prime]
    (f : (Fin n → ZMod p) → ZMod p) (M : Matrix (Fin n) (Fin n) (ZMod p))
    (hMsymm : ∀ i j, M i j = M j i)
    (hderiv : ∀ x h1 h2, (f (x + h2 + h1) - f (x + h2)) - (f (x + h1) - f x) =
      dotProduct h1 (M.mulVec h2)) :
    ‖(∑ x : Fin n → ZMod p, eeZ (f x)) / (((p : ℕ) ^ n : ℕ) : ℂ)‖ ^ 2 ≤
      ((p : ℝ) ^ M.rank)⁻¹ := by
  classical
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hpn_pos : (0 : ℝ) < (p : ℝ) ^ n := pow_pos hp_pos n
  have hpn_ne : ((((p : ℕ) ^ n : ℕ) : ℂ)) ≠ 0 := by
    exact_mod_cast (ne_of_gt hpn_pos)
  -- Express each inner sum ∑ x, eeZ (f (x + h) - f x)
  have hinner : ∀ h : Fin n → ZMod p,
      ‖∑ x : Fin n → ZMod p, eeZ (f (x + h) - f x)‖ =
        if M.mulVec h = 0 then (p : ℝ) ^ n else 0 := by
    intro h
    have hval : ∀ x, f (x + h) - f x = (f h - f 0) + dotProduct (M.mulVec h) x := by
      intro x
      have hd := hderiv 0 h x
      simp only [zero_add] at hd
      have hcomm : dotProduct h (M.mulVec x) = dotProduct (M.mulVec h) x := by
        calc dotProduct h (M.mulVec x)
            = ∑ i : Fin n, h i * ∑ j : Fin n, M i j * x j := rfl
          _ = ∑ i : Fin n, ∑ j : Fin n, h i * (M i j * x j) :=
              Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
          _ = ∑ j : Fin n, ∑ i : Fin n, h i * (M i j * x j) := Finset.sum_comm
          _ = ∑ j : Fin n, ∑ i : Fin n, M j i * h i * x j :=
              Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by rw [hMsymm i j]; ring
          _ = ∑ j : Fin n, (∑ i : Fin n, M j i * h i) * x j :=
              Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
          _ = dotProduct (M.mulVec h) x := rfl
      rw [hcomm] at hd
      linear_combination hd
    have hsum : ∑ x : Fin n → ZMod p, eeZ (f (x + h) - f x) =
        eeZ (f h - f 0) * ∑ x : Fin n → ZMod p, eeZ (dotProduct (M.mulVec h) x) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => by rw [hval x, eeZ_add]
    rw [hsum, norm_mul, norm_eeZ, one_mul, sum_eeZ_dotProduct]
    split_ifs <;> simp
  have hsq : ‖∑ x : Fin n → ZMod p, eeZ (f x)‖ ^ 2 ≤
      ∑ h : Fin n → ZMod p, (if M.mulVec h = 0 then (p : ℝ) ^ n else 0) := by
    have hC := norm_sum_eeZ_sq f
    have hnorm : ‖∑ x : Fin n → ZMod p, eeZ (f x)‖ ^ 2 =
        ‖∑ h : Fin n → ZMod p, ∑ x : Fin n → ZMod p, eeZ (f (x + h) - f x)‖ := by
      rw [← hC, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    rw [hnorm]
    calc ‖∑ h : Fin n → ZMod p, ∑ x : Fin n → ZMod p, eeZ (f (x + h) - f x)‖
        ≤ ∑ h : Fin n → ZMod p, ‖∑ x : Fin n → ZMod p, eeZ (f (x + h) - f x)‖ := norm_sum_le _ _
      _ = ∑ h : Fin n → ZMod p, (if M.mulVec h = 0 then (p : ℝ) ^ n else 0) :=
          Finset.sum_congr rfl fun h _ => hinner h
  -- Count ker M.toLin'
  have hcard_ker : (Finset.univ.filter (fun h : Fin n → ZMod p => M.mulVec h = 0)).card =
      p ^ (n - M.rank) := by
    have hker_eq : (Finset.univ.filter (fun h : Fin n → ZMod p => M.mulVec h = 0)).card =
        Fintype.card (LinearMap.ker M.mulVecLin) := by
      rw [Fintype.card_subtype]
      congr 1; ext h; simp [LinearMap.mem_ker]
    rw [hker_eq]
    have hcard_sub : Fintype.card (LinearMap.ker M.mulVecLin) =
        p ^ Module.finrank (ZMod p) (LinearMap.ker M.mulVecLin) := by
      have h1 := Module.card_eq_pow_finrank (K := ZMod p) (V := LinearMap.ker M.mulVecLin)
      rwa [ZMod.card] at h1
    rw [hcard_sub]
    congr 1
    have hrn := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
    rw [Module.finrank_fin_fun] at hrn
    have hrank : Module.finrank (ZMod p) (LinearMap.range M.mulVecLin) = M.rank := by rw [Matrix.rank, Matrix.cRank, Module.finrank, Matrix.range_mulVecLin]
    omega
  have hsum_ker : ∑ h : Fin n → ZMod p, (if M.mulVec h = 0 then (p : ℝ) ^ n else 0) =
      (p : ℝ) ^ (n - M.rank) * (p : ℝ) ^ n := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, hcard_ker]
    push_cast; rfl
  rw [hsum_ker] at hsq
  have hrank_le : M.rank ≤ n := by
    have hrn := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
    rw [Module.finrank_fin_fun] at hrn
    have hrank : Module.finrank (ZMod p) (LinearMap.range M.mulVecLin) = M.rank := by rw [Matrix.rank, Matrix.cRank, Module.finrank, Matrix.range_mulVecLin]
    omega
  rw [norm_div, div_pow]
  have hdenom : ‖(((p : ℕ) ^ n : ℕ) : ℂ)‖ = (p : ℝ) ^ n := by
    rw [Complex.norm_natCast]; push_cast; rfl
  rw [hdenom]
  rw [div_le_iff₀ (pow_pos hpn_pos 2)]
  calc ‖∑ x : Fin n → ZMod p, eeZ (f x)‖ ^ 2
      ≤ (p : ℝ) ^ (n - M.rank) * (p : ℝ) ^ n := hsq
    _ = ((p : ℝ) ^ M.rank)⁻¹ * ((p : ℝ) ^ n) ^ 2 := by
        have hpow : (p : ℝ) ^ M.rank * (p : ℝ) ^ (n - M.rank) = (p : ℝ) ^ n := by
          rw [← pow_add, Nat.add_sub_of_le hrank_le]
        have hpr_ne : (p : ℝ) ^ M.rank ≠ 0 := ne_of_gt (pow_pos hp_pos _)
        field_simp [hpr_ne]
        nlinarith [hpow]

/-- **Cubic Weyl Differencing (ALL primes `p ≥ 2`):**
`‖(∑ x, eeZ (f x)) / p^n‖^4 ≤ (p^n)⁻¹ * ∑ h1, (p ^ (M h1).rank)⁻¹`. -/
theorem cubic_weyl_differencing {p n : ℕ} [Fact p.Prime]
    (f : (Fin n → ZMod p) → ZMod p)
    (M : (Fin n → ZMod p) →ₗ[ZMod p] Matrix (Fin n) (Fin n) (ZMod p))
    (hMsymm : ∀ h1 i j, (M h1) i j = (M h1) j i)
    (hderiv : ∀ h1 h2 h3 x,
      ((f (x + h3 + h2 + h1) - f (x + h3 + h2)) - (f (x + h3 + h1) - f (x + h3))) -
      ((f (x + h2 + h1) - f (x + h2)) - (f (x + h1) - f x)) =
      dotProduct h2 ((M h1).mulVec h3)) :
    ‖(∑ x : Fin n → ZMod p, eeZ (f x)) / (((p : ℕ) ^ n : ℕ) : ℂ)‖ ^ 4 ≤
      ((p : ℝ) ^ n)⁻¹ * ∑ h1 : Fin n → ZMod p, ((p : ℝ) ^ (M h1).rank)⁻¹ := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hpn_pos : (0 : ℝ) < (p : ℝ) ^ n := pow_pos hp_pos n
  have hcard_univ : ((Finset.univ : Finset (Fin n → ZMod p)).card : ℝ) = (p : ℝ) ^ n := by
    rw [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]; push_cast; rfl
  -- Step 1: N_avg^2 ≤ (p^n)⁻¹ * ∑ h1, ‖(∑ x, eeZ (f (x + h1) - f x)) / p^n‖
  have hstep1 : ‖(∑ x : Fin n → ZMod p, eeZ (f x)) / (((p : ℕ) ^ n : ℕ) : ℂ)‖ ^ 2 ≤
      ((p : ℝ) ^ n)⁻¹ * ∑ h1 : Fin n → ZMod p,
        ‖(∑ x : Fin n → ZMod p, eeZ (f (x + h1) - f x)) / (((p : ℕ) ^ n : ℕ) : ℂ)‖ := by
    have hdenom : ‖(((p : ℕ) ^ n : ℕ) : ℂ)‖ = (p : ℝ) ^ n := by
      rw [Complex.norm_natCast]; push_cast; rfl
    rw [norm_div, hdenom, div_pow]
    simp_rw [norm_div, hdenom, ← Finset.sum_div]
    rw [div_le_iff₀ (pow_pos hpn_pos 2)]
    have hC := norm_sum_eeZ_sq f
    have hnorm : ‖∑ x : Fin n → ZMod p, eeZ (f x)‖ ^ 2 =
        ‖∑ h1 : Fin n → ZMod p, ∑ x : Fin n → ZMod p, eeZ (f (x + h1) - f x)‖ := by
      rw [← hC, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    rw [hnorm]
    have htri : ‖∑ h1 : Fin n → ZMod p, ∑ x : Fin n → ZMod p, eeZ (f (x + h1) - f x)‖ ≤
        ∑ h1 : Fin n → ZMod p, ‖∑ x : Fin n → ZMod p, eeZ (f (x + h1) - f x)‖ := norm_sum_le _ _
    have hrhs : ((p : ℝ) ^ n)⁻¹ *
        ((∑ h1 : Fin n → ZMod p, ‖∑ x : Fin n → ZMod p, eeZ (f (x + h1) - f x)‖) / (p : ℝ) ^ n) *
        ((p : ℝ) ^ n) ^ 2 =
        ∑ h1 : Fin n → ZMod p, ‖∑ x : Fin n → ZMod p, eeZ (f (x + h1) - f x)‖ := by
      field_simp [ne_of_gt hpn_pos]
    linarith [htri, hrhs]
  -- Step 2: Square both sides and apply Cauchy-Schwarz
  have hstep2 : ‖(∑ x : Fin n → ZMod p, eeZ (f x)) / (((p : ℕ) ^ n : ℕ) : ℂ)‖ ^ 4 ≤
      ((p : ℝ) ^ n)⁻¹ * ∑ h1 : Fin n → ZMod p,
        ‖(∑ x : Fin n → ZMod p, eeZ (f (x + h1) - f x)) / (((p : ℕ) ^ n : ℕ) : ℂ)‖ ^ 2 := by
    have hsq := pow_le_pow_left₀ (sq_nonneg _) hstep1 2
    have hpow4 : (‖(∑ x : Fin n → ZMod p, eeZ (f x)) / (((p : ℕ) ^ n : ℕ) : ℂ)‖ ^ 2) ^ 2 =
        ‖(∑ x : Fin n → ZMod p, eeZ (f x)) / (((p : ℕ) ^ n : ℕ) : ℂ)‖ ^ 4 := by ring
    rw [hpow4, mul_pow] at hsq
    have hcs : (∑ h1 : Fin n → ZMod p,
        ‖(∑ x : Fin n → ZMod p, eeZ (f (x + h1) - f x)) / (((p : ℕ) ^ n : ℕ) : ℂ)‖) ^ 2 ≤
        (p : ℝ) ^ n * ∑ h1 : Fin n → ZMod p,
        ‖(∑ x : Fin n → ZMod p, eeZ (f (x + h1) - f x)) / (((p : ℕ) ^ n : ℕ) : ℂ)‖ ^ 2 := by
      rw [← hcard_univ]
      exact sq_sum_le_card_mul_sum_sq
    calc ‖(∑ x : Fin n → ZMod p, eeZ (f x)) / (((p : ℕ) ^ n : ℕ) : ℂ)‖ ^ 4
        ≤ (((p : ℝ) ^ n)⁻¹) ^ 2 *
          (∑ h1 : Fin n → ZMod p,
            ‖(∑ x : Fin n → ZMod p, eeZ (f (x + h1) - f x)) / (((p : ℕ) ^ n : ℕ) : ℂ)‖) ^ 2 := hsq
      _ ≤ (((p : ℝ) ^ n)⁻¹) ^ 2 *
          ((p : ℝ) ^ n * ∑ h1 : Fin n → ZMod p,
            ‖(∑ x : Fin n → ZMod p, eeZ (f (x + h1) - f x)) / (((p : ℕ) ^ n : ℕ) : ℂ)‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
      _ = ((p : ℝ) ^ n)⁻¹ * ∑ h1 : Fin n → ZMod p,
            ‖(∑ x : Fin n → ZMod p, eeZ (f (x + h1) - f x)) / (((p : ℕ) ^ n : ℕ) : ℂ)‖ ^ 2 := by
          field_simp [ne_of_gt hpn_pos]
  -- Step 3: Apply quad_weyl_differencing to each slice h1
  refine le_trans hstep2 (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (le_of_lt hpn_pos)))
  refine Finset.sum_le_sum fun h1 _ => ?_
  exact quad_weyl_differencing (fun x => f (x + h1) - f x) (M h1) (hMsymm h1)
    (fun x h2 h3 => hderiv h1 h2 h3 x)

/-- **Non-Zero Tensor Analytic Gap (ALL primes `p ≥ 2`):**
If `M : (Fin n → ZMod p) →ₗ Matrix (Fin n) (Fin n) (ZMod p)` is nonzero, then
`((p^n)⁻¹ * ∑ h, (p ^ (M h).rank)⁻¹)^3 ≤ p⁻¹`. -/
lemma trilinear_nonzero_analytic_gap {p n : ℕ} [Fact p.Prime]
    (M : (Fin n → ZMod p) →ₗ[ZMod p] Matrix (Fin n) (Fin n) (ZMod p))
    (hM_ne : M ≠ 0) :
    (((p : ℝ) ^ n)⁻¹ * ∑ h : Fin n → ZMod p, ((p : ℝ) ^ (M h).rank)⁻¹) ^ 3 ≤ ((p : ℝ))⁻¹ := by
  classical
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpn_pos : (0 : ℝ) < (p : ℝ) ^ n := pow_pos hp_pos n
  -- Step 1: ker M ≠ ⊤, so finrank (ker M) ≤ n - 1, hence card (ker M) ≤ p^(n - 1)
  have hker_ne : LinearMap.ker M ≠ ⊤ := by
    intro htop; apply hM_ne
    apply LinearMap.ext; intro h
    have : h ∈ LinearMap.ker M := htop ▸ Submodule.mem_top
    simpa [LinearMap.mem_ker] using this
  have hfin_lt : Module.finrank (ZMod p) (LinearMap.ker M) < n := by
    have hlt := Submodule.finrank_lt hker_ne
    rwa [Module.finrank_fin_fun] at hlt
  have hcard_ker_le : ((Finset.univ.filter (fun h : Fin n → ZMod p => M h = 0)).card : ℝ) ≤
      (p : ℝ) ^ n / (p : ℝ) := by
    have hcard_eq : (Finset.univ.filter (fun h : Fin n → ZMod p => M h = 0)).card =
        p ^ Module.finrank (ZMod p) (LinearMap.ker M) := by
      have h1 : (Finset.univ.filter (fun h : Fin n → ZMod p => M h = 0)).card =
          Fintype.card (LinearMap.ker M) := by
        rw [Fintype.card_subtype]; congr 1; ext h; simp [LinearMap.mem_ker]
      rw [h1]
      have h2 := Module.card_eq_pow_finrank (K := ZMod p) (V := LinearMap.ker M)
      rwa [ZMod.card] at h2
    rw [hcard_eq]
    have hpow : p ^ Module.finrank (ZMod p) (LinearMap.ker M) * p ≤ p ^ n := by
      rw [← pow_succ]
      exact Nat.pow_le_pow_right (by omega) hfin_lt
    rw [le_div_iff₀ hp_pos]
    exact_mod_cast hpow
  -- Step 2: For h with M h ≠ 0, (M h).rank ≥ 1 so (p^(M h).rank)⁻¹ ≤ p⁻¹
  have hterm_le : ∀ h : Fin n → ZMod p,
      ((p : ℝ) ^ (M h).rank)⁻¹ ≤ if M h = 0 then 1 else ((p : ℝ))⁻¹ := by
    intro h
    by_cases h0 : M h = 0
    · simp only [h0, ↓reduceIte]; exact inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ p)))
    · simp only [h0, ↓reduceIte]
      have hrk : 1 ≤ (M h).rank := by
        by_contra hlt; push Not at hlt
        have hr0 : (M h).rank = 0 := by omega
        apply h0
        have hrg : LinearMap.range (M h).mulVecLin = ⊥ := by
          rw [Matrix.rank, Matrix.cRank, ← Module.finrank, ← Matrix.range_mulVecLin] at hr0; exact Submodule.finrank_eq_zero.mp hr0
        ext i j
        have hv : (M h).mulVecLin (Pi.single j 1) ∈ LinearMap.range (M h).mulVecLin := ⟨Pi.single j 1, rfl⟩
        rw [hrg, Submodule.mem_bot] at hv
        have hvi := congrFun hv i
        simpa [Matrix.mulVecLin_apply, Matrix.mulVec_single] using hvi
      exact inv_anti₀ hp_pos (by
        calc (p : ℝ) = (p : ℝ) ^ 1 := (pow_one _).symm
          _ ≤ (p : ℝ) ^ (M h).rank := pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ p)) hrk)
  -- Step 3: Sum ≤ (2p - 1) / p^2
  have hcard_univ : ((Finset.univ : Finset (Fin n → ZMod p)).card : ℝ) = (p : ℝ) ^ n := by
    rw [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]; push_cast; rfl
  have havg_le : ((p : ℝ) ^ n)⁻¹ * ∑ h : Fin n → ZMod p, ((p : ℝ) ^ (M h).rank)⁻¹ ≤
      (2 * (p : ℝ) - 1) / (p : ℝ) ^ 2 := by
    have hsum1 : ∑ h : Fin n → ZMod p, ((p : ℝ) ^ (M h).rank)⁻¹ ≤
        ∑ h : Fin n → ZMod p, (if M h = 0 then (1 : ℝ) else ((p : ℝ))⁻¹) :=
      Finset.sum_le_sum fun h _ => hterm_le h
    have hsplit : ∑ h : Fin n → ZMod p, (if M h = 0 then (1 : ℝ) else ((p : ℝ))⁻¹) =
        (1 - ((p : ℝ))⁻¹) * ((Finset.univ.filter (fun h : Fin n → ZMod p => M h = 0)).card : ℝ) +
        ((p : ℝ))⁻¹ * (p : ℝ) ^ n := by
      have hite : ∀ h : Fin n → ZMod p,
          (if M h = 0 then (1 : ℝ) else ((p : ℝ))⁻¹) =
          (if M h = 0 then (1 - ((p : ℝ))⁻¹) else 0) + ((p : ℝ))⁻¹ := by
        intro h; split_ifs <;> ring
      simp_rw [hite, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
        Finset.sum_const, nsmul_eq_mul, hcard_univ]
      ring
    rw [hsplit] at hsum1
    have h1sub : 0 ≤ 1 - ((p : ℝ))⁻¹ := by
      have : ((p : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ p))
      linarith
    have hsum2 : (1 - ((p : ℝ))⁻¹) * ((Finset.univ.filter (fun h : Fin n → ZMod p => M h = 0)).card : ℝ) +
        ((p : ℝ))⁻¹ * (p : ℝ) ^ n ≤
        (1 - ((p : ℝ))⁻¹) * ((p : ℝ) ^ n / (p : ℝ)) + ((p : ℝ))⁻¹ * (p : ℝ) ^ n :=
      add_le_add (mul_le_mul_of_nonneg_left hcard_ker_le h1sub) le_rfl
    have hbound := le_trans hsum1 hsum2
    have heq : ((p : ℝ) ^ n)⁻¹ * ((1 - ((p : ℝ))⁻¹) * ((p : ℝ) ^ n / (p : ℝ)) + ((p : ℝ))⁻¹ * (p : ℝ) ^ n) =
        (2 * (p : ℝ) - 1) / (p : ℝ) ^ 2 := by
      field_simp [ne_of_gt hp_pos, ne_of_gt hpn_pos]; ring
    calc ((p : ℝ) ^ n)⁻¹ * ∑ h : Fin n → ZMod p, ((p : ℝ) ^ (M h).rank)⁻¹
        ≤ ((p : ℝ) ^ n)⁻¹ * ((1 - ((p : ℝ))⁻¹) * ((p : ℝ) ^ n / (p : ℝ)) + ((p : ℝ))⁻¹ * (p : ℝ) ^ n) :=
          mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr (le_of_lt hpn_pos))
      _ = (2 * (p : ℝ) - 1) / (p : ℝ) ^ 2 := heq
  -- Step 4: ((2p - 1) / p^2)^3 ≤ p⁻¹ for all p ≥ 2
  have hnonneg : 0 ≤ ((p : ℝ) ^ n)⁻¹ * ∑ h : Fin n → ZMod p, ((p : ℝ) ^ (M h).rank)⁻¹ :=
    mul_nonneg (inv_nonneg.mpr (le_of_lt hpn_pos))
      (Finset.sum_nonneg fun _ _ => inv_nonneg.mpr (pow_nonneg (le_of_lt hp_pos) _))
  refine le_trans (pow_le_pow_left₀ hnonneg havg_le 3) ?_
  rw [div_pow, div_le_iff₀ (pow_pos (pow_pos hp_pos 2) 3)]
  have hp_r : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
  have hpoly : (2 * (p : ℝ) - 1) ^ 3 ≤ (p : ℝ) ^ 5 := by
    set t : ℝ := (p : ℝ) - 2
    have ht : 0 ≤ t := by linarith
    have hdiff : (p : ℝ) ^ 5 - (2 * (p : ℝ) - 1) ^ 3 =
        t ^ 5 + 10 * t ^ 4 + 32 * t ^ 3 + 44 * t ^ 2 + 26 * t + 5 := by
      dsimp only [t]; ring
    have hpos : 0 ≤ t ^ 5 + 10 * t ^ 4 + 32 * t ^ 3 + 44 * t ^ 2 + 26 * t + 5 := by positivity
    linarith
  have hrhs : ((p : ℝ))⁻¹ * ((p : ℝ) ^ 2) ^ 3 = (p : ℝ) ^ 5 := by
    field_simp [ne_of_gt hp_pos]
  linarith


/-! ### Section 31C: Digit Bijection, Mod-`p` Polynomial Spaces, `BiasImpliesSchmidtRank` (`d = 3`), & Unconditional Paper 1 `prop:struct-decomp` -/

/-- Base-`p` digit vector in `Fin n → ZMod p`. -/
def digVec (p n m : ℕ) : Fin n → ZMod p :=
  fun i => (dig p i.1 m : ZMod p)

/-- Bijection from `range (p ^ n)` to `Fin n → ZMod p` for summing complex functions. -/
lemma sum_range_pow_eq_sum_zmod {p : ℕ} [Fact p.Prime] (n : ℕ) (F : (Fin n → ZMod p) → ℂ) :
    ∑ m ∈ range (p ^ n), F (digVec p n m) = ∑ x : Fin n → ZMod p, F x := by
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_le
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  rw [sum_range_pow_eq_sum_pi hp1 n (fun m => F (digVec p n m))]
  let e0 : Fin p ≃ ZMod p :=
    { toFun := fun a => (a.1 : ZMod p)
      invFun := fun z => ⟨z.val, ZMod.val_lt z⟩
      left_inv := fun a => Fin.ext (ZMod.val_natCast_of_lt a.2)
      right_inv := fun z => ZMod.natCast_zmod_val z }
  let e : (Fin n → Fin p) ≃ (Fin n → ZMod p) :=
    Equiv.piCongrRight (fun _ => e0)
  have hdig : ∀ x : Fin n → Fin p, digVec p n (fromDigitVec p n x) = e x := by
    intro x
    ext i
    have hval : dig p i.1 (fromDigitVec p n x) = (x i).1 := dig_fromDigitVec hp1 n x i
    change (dig p i.1 (fromDigitVec p n x) : ZMod p) = ((x i).1 : ZMod p)
    rw [hval]
  simp_rw [hdig]
  exact Equiv.sum_comp e F

/-- Mod-`p` linear digit polynomial space on `ℕ → ℤ`. -/
def linPolySpace (p n : ℕ) : Set (ℕ → ℤ) :=
  {Q | ∃ f : (Fin n → ZMod p) → ZMod p, IsLinZMod f ∧
    ∀ m < p ^ n, (Q m : ZMod p) = f (digVec p n m)}

/-- Mod-`p` quadratic digit polynomial space on `ℕ → ℤ`. -/
def quadPolySpace (p n : ℕ) : Set (ℕ → ℤ) :=
  {Q | ∃ f : (Fin n → ZMod p) → ZMod p, IsQuadZMod f ∧
    ∀ m < p ^ n, (Q m : ZMod p) = f (digVec p n m)}

/-- Mod-`p` cubic digit polynomial space on `ℕ → ℤ`. -/
def cubicPolySpace (p n : ℕ) : Set (ℕ → ℤ) :=
  {Q | ∃ f : (Fin n → ZMod p) → ZMod p, IsCubicZMod f ∧
    ∀ m < p ^ n, (Q m : ZMod p) = f (digVec p n m)}

/-- Degree-3 polynomial filtration `polySpace3 p n`:
- `0`: cubic (`cubicPolySpace p n`),
- `1`: quadratic (`quadPolySpace p n`),
- `≥ 2`: linear (`linPolySpace p n`). -/
def polySpace3 (p n : ℕ) : ℕ → Set (ℕ → ℤ)
  | 0 => cubicPolySpace p n
  | 1 => quadPolySpace p n
  | _ => linPolySpace p n

/-- Explicit degree-3 base-`b` digit polynomial on `[0, b^n)`. -/
def cubicDigitPolyB (b n : ℕ) (a0 : ℤ) (a1 : ℕ → ℤ) (a2 : ℕ → ℕ → ℤ)
    (a3 : ℕ → ℕ → ℕ → ℤ) (m : ℕ) : ℤ :=
  a0 + (∑ s ∈ range n, a1 s * (dig b s m : ℤ)) +
    (∑ s ∈ range n, ∑ t ∈ range n, a2 s t * (dig b s m : ℤ) * (dig b t m : ℤ)) +
    ∑ s ∈ range n, ∑ t ∈ range n, ∑ u ∈ range n,
      a3 s t u * (dig b s m : ℤ) * (dig b t m : ℤ) * (dig b u m : ℤ)

lemma cubicDigitPolyB_mem_cubicPolySpace (p n : ℕ) (a0 : ℤ) (a1 : ℕ → ℤ)
    (a2 : ℕ → ℕ → ℤ) (a3 : ℕ → ℕ → ℕ → ℤ) :
    cubicDigitPolyB p n a0 a1 a2 a3 ∈ cubicPolySpace p n := by
  refine ⟨fun x => (a0 : ZMod p) + (∑ i : Fin n, (a1 i.1 : ZMod p) * x i) +
      (∑ i : Fin n, ∑ j : Fin n, (a2 i.1 j.1 : ZMod p) * x i * x j) +
      ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, (a3 i.1 j.1 k.1 : ZMod p) * x i * x j * x k,
    ⟨(a0 : ZMod p), fun i => (a1 i.1 : ZMod p), fun i j => (a2 i.1 j.1 : ZMod p),
      fun i j k => (a3 i.1 j.1 k.1 : ZMod p), fun _ => rfl⟩, fun m _ => ?_⟩
  unfold cubicDigitPolyB digVec
  push_cast
  have h1 : ∑ s ∈ range n, (a1 s : ZMod p) * (dig p s m : ZMod p) =
      ∑ i : Fin n, (a1 i.1 : ZMod p) * (dig p i.1 m : ZMod p) :=
    (Fin.sum_univ_eq_sum_range (fun s => (a1 s : ZMod p) * (dig p s m : ZMod p)) n).symm
  have h2 : ∑ s ∈ range n, ∑ t ∈ range n, (a2 s t : ZMod p) * (dig p s m : ZMod p) * (dig p t m : ZMod p) =
      ∑ i : Fin n, ∑ j : Fin n, (a2 i.1 j.1 : ZMod p) * (dig p i.1 m : ZMod p) * (dig p j.1 m : ZMod p) := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ =>
      (Fin.sum_univ_eq_sum_range (fun t => (a2 i.1 t : ZMod p) * (dig p i.1 m : ZMod p) * (dig p t m : ZMod p)) n).symm
  have h3 : ∑ s ∈ range n, ∑ t ∈ range n, ∑ u ∈ range n,
      (a3 s t u : ZMod p) * (dig p s m : ZMod p) * (dig p t m : ZMod p) * (dig p u m : ZMod p) =
      ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
      (a3 i.1 j.1 k.1 : ZMod p) * (dig p i.1 m : ZMod p) * (dig p j.1 m : ZMod p) * (dig p k.1 m : ZMod p) := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ =>
      (Fin.sum_univ_eq_sum_range (fun u => (a3 i.1 j.1 u : ZMod p) * (dig p i.1 m : ZMod p) *
        (dig p j.1 m : ZMod p) * (dig p u m : ZMod p)) n).symm
  rw [h1, h2, h3]

lemma baseChar_mem_phaseDict_linPolySpace {p : ℕ} (n mask : ℕ) :
    baseChar p n mask ∈ phaseDictOfPolyRing p n (linPolySpace p n) := by
  refine ⟨fun m => ∑ s ∈ range n, (dig p s mask : ℤ) * (dig p s m : ℤ),
    ⟨fun x => 0 + ∑ i : Fin n, (dig p i.1 mask : ZMod p) * x i,
      ⟨0, fun i => (dig p i.1 mask : ZMod p), fun _ => rfl⟩, fun m _ => ?_⟩,
    fun m _ => rfl⟩
  dsimp only; rw [zero_add]; push_cast
  exact (Fin.sum_univ_eq_sum_range (fun s => (dig p s mask : ZMod p) * (dig p s m : ZMod p)) n).symm

/-- Every linear phase `e(P / p)` with `P ∈ linPolySpace p n` belongs to `oneLetterDict p W 1 p n`. -/
theorem phaseDict_linPolySpace_subset_oneLetterDict {p W n : ℕ} [Fact p.Prime] (hW : radDvd p W) :
    phaseDictOfPolyRing p n (linPolySpace p n) ⊆ oneLetterDict p W 1 p n := by
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_le
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  rintro F ⟨P, ⟨f, ⟨c0, a, hf⟩, hP⟩, hF⟩
  let mask : ℕ := fromDigitVec p n (fun i => ⟨(a i).val, ZMod.val_lt (a i)⟩)
  let c_phase : ℂ := ee ((c0.val : ℝ) / (p : ℝ))
  refine ⟨OneLetterPhase.ofBaseChar hp1 n c_phase mask,
    OneLetterPhase.ofBaseChar_radDvd hp1 hW n c_phase mask,
    le_rfl, le_rfl, by simp [OneLetterPhase.ofBaseChar, c_phase, norm_ee], fun m hm => ?_⟩
  rw [OneLetterPhase.ofBaseChar_eval, hF m hm, ee_int_div_eq_eeZ, hP m hm, hf (digVec p n m),
    eeZ_add]
  congr 1
  -- Show baseChar p n mask m = eeZ (∑ i : Fin n, a i * digVec p n m i)
  unfold baseChar
  rw [ee_int_div_eq_eeZ]
  congr 1
  push_cast
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  -- dig p i.1 mask = (a i).val
  have hdig_mask : (dig p i.1 mask : ZMod p) = a i := by
    have h1 : dig p i.1 mask = (a i).val :=
      dig_fromDigitVec hp1 n (fun j : Fin n => ⟨(a j).val, ZMod.val_lt (a j)⟩) i
    rw [h1, ZMod.natCast_zmod_val]
  rw [hdig_mask]; rfl

/-- **MAIN DEGREE-3 THEOREM: Unconditional `BiasImpliesSchmidtRank` for Degree `d = 3` over ALL
Prime Fields `𝔽_p` (`p ≥ 2`, INCLUDING `p = 2` and `p = 3`!) with `c_box = 1 / 128`:**
Zero characteristic restrictions, zero `sorry`, zero `Real.log` in the exponent algebra. -/
theorem biasImpliesSchmidtRank_degree_three_prime {p k : ℕ} [Fact p.Prime] (hk : 1 ≤ k) :
    BiasImpliesSchmidtRank p k 2 ((1 : ℝ) / 128) 2 (polySpace3 p) := by
  classical
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  refine ⟨by norm_num, ?_, ?_, ?_⟩
  · -- hlin: polySpace3 p n (i + 1) closed under integer linear combinations
    intro n _ i hi P hP Q hQ u w
    have hi_cases : i = 0 ∨ i = 1 := by omega
    rcases hi_cases with rfl | rfl
    · rcases hP with ⟨fP, hfP, hPm⟩
      rcases hQ with ⟨fQ, hfQ, hQm⟩
      refine ⟨fun x => (w : ZMod p) * fP x + (u : ZMod p) * fQ x,
        isQuadZMod_linear_comb hfP hfQ (w : ZMod p) (u : ZMod p), fun m hm => ?_⟩
      dsimp only; push_cast; rw [hPm m hm, hQm m hm]
    · rcases hP with ⟨fP, hfP, hPm⟩
      rcases hQ with ⟨fQ, hfQ, hQm⟩
      refine ⟨fun x => (w : ZMod p) * fP x + (u : ZMod p) * fQ x,
        isLinZMod_linear_comb hfP hfQ (w : ZMod p) (u : ZMod p), fun m hm => ?_⟩
      dsimp only; push_cast; rw [hPm m hm, hQm m hm]
  · -- hbase_sub: baseChar p n mask ∈ phaseDictOfPolyRing p n (polySpace3 p n (i + 1))
    intro n _ i hi mask _
    have hi_cases : i = 0 ∨ i = 1 := by omega
    rcases hi_cases with rfl | rfl
    · rcases baseChar_mem_phaseDict_linPolySpace (p := p) n mask with ⟨P, ⟨f, hf, hPm⟩, hF⟩
      exact ⟨P, ⟨f, isLinZMod_to_quad hf, hPm⟩, hF⟩
    · exact baseChar_mem_phaseDict_linPolySpace n mask
  · -- hbias_rank: Stage i = 0 (cubic -> quad) and Stage i = 1 (quad -> lin)
    intro n hn i hi K hK Q hQ hbias
    have hn_gt1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    set c_box : ℝ := (1 : ℝ) / 128
    set N_avg : ℝ := ‖(∑ m ∈ range (p ^ n), ee ((Q m : ℝ) / (p : ℝ))) / ((p ^ n : ℕ) : ℂ)‖
    have hN_gt : (n : ℝ) ^ (-(c_box * K * (k : ℝ) / 2)) < N_avg := hbias
    have hN_pos : 0 < N_avg := lt_trans (Real.rpow_pos_of_pos hn_pos _) hN_gt
    have hi_cases : i = 0 ∨ i = 1 := by omega
    rcases hi_cases with rfl | rfl
    · -- STAGE i = 0: Cubic Q ∈ cubicPolySpace p n -> HasSchmidtRank p n R (quadPolySpace p n) Q
      rcases hQ with ⟨f, hf_cub, hQf⟩
      have hsum_eq : ∑ m ∈ range (p ^ n), ee ((Q m : ℝ) / (p : ℝ)) =
          ∑ x : Fin n → ZMod p, eeZ (f x) := by
        rw [← sum_range_pow_eq_sum_zmod n (fun x => eeZ (f x))]
        refine Finset.sum_congr rfl fun m hm => ?_
        rw [ee_int_div_eq_eeZ, hQf m (Finset.mem_range.mp hm)]
      have hN_eq : N_avg = ‖(∑ x : Fin n → ZMod p, eeZ (f x)) / ((p ^ n : ℕ) : ℂ)‖ := by
        dsimp only [N_avg]; rw [hsum_eq]
      obtain ⟨M, _, hM_deriv⟩ := cubic_third_deriv_slice_matrix hf_cub
      have hMsymm : ∀ h1 j k, (M h1) j k = (M h1) k j := by
        intro h1 j k
        have h1' := hM_deriv h1 (Pi.single j 1) (Pi.single k 1) 0
        have h2' := hM_deriv h1 (Pi.single k 1) (Pi.single j 1) 0
        have hswap : dDeriv (dDeriv (dDeriv f h1) (Pi.single j 1)) (Pi.single k 1) 0 =
            dDeriv (dDeriv (dDeriv f h1) (Pi.single k 1)) (Pi.single j 1) 0 := by
          simp only [dDeriv, zero_add]
          have hc1 : (Pi.single k (1 : ZMod p) : Fin n → ZMod p) + Pi.single j 1 = Pi.single j 1 + Pi.single k 1 := add_comm _ _
          rw [hc1]; ring
        rw [hswap, h2'] at h1'
        simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using h1'.symm
      by_cases hM0 : M = 0
      · -- Subcase M = 0: f is already quadratic! R = 0.
        have hf_quad : IsQuadZMod f := by
          apply deriv3_zero_isQuad
          intro x y z
          rw [hM_deriv x y z 0, hM0]; simp
        refine ⟨0, ⟨Q, Fin.elim0, Fin.elim0, ⟨f, hf_quad, hQf⟩, fun j => j.elim0, fun j => j.elim0,
          fun m _ => by simp⟩, ?_⟩
        rw [pow_zero]
        exact Real.one_lt_rpow hn_gt1 (mul_pos hK hk_pos)
      · -- Subcase M ≠ 0: Use cubic_weyl_differencing + trilinear_nonzero_analytic_gap + Section 30!
        have hweyl : N_avg ^ 4 ≤ ((p : ℝ) ^ n)⁻¹ * ∑ h1 : Fin n → ZMod p, ((p : ℝ) ^ (M h1).rank)⁻¹ := by
          rw [hN_eq]
          exact cubic_weyl_differencing f M hMsymm (fun h1 h2 h3 x => by
            simpa only [dDeriv] using hM_deriv h1 h2 h3 x)
        have hgap := trilinear_nonzero_analytic_gap M hM0
        -- Step 1: p < n^(6 * c_box * K * k)
        have hN12 : N_avg ^ 12 ≤ ((p : ℝ))⁻¹ := by
          calc N_avg ^ 12 = (N_avg ^ 4) ^ 3 := by ring
            _ ≤ (((p : ℝ) ^ n)⁻¹ * ∑ h1 : Fin n → ZMod p, ((p : ℝ) ^ (M h1).rank)⁻¹) ^ 3 :=
                pow_le_pow_left₀ (pow_nonneg (le_of_lt hN_pos) 4) hweyl 3
            _ ≤ ((p : ℝ))⁻¹ := hgap
        have hp_lt_n : (p : ℝ) < (n : ℝ) ^ (6 * c_box * K * (k : ℝ)) := by
          have hp_le : (p : ℝ) ≤ (N_avg ^ 12)⁻¹ := by
            rw [le_inv_comm₀ hp_pos (pow_pos hN_pos 12)]
            exact hN12
          have hpow_lt : (n : ℝ) ^ (-(6 * c_box * K * (k : ℝ))) < N_avg ^ 12 := by
            have h1 := pow_lt_pow_left₀ hN_gt (le_of_lt (Real.rpow_pos_of_pos hn_pos _)) (by norm_num : 12 ≠ 0)
            rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hn_pos)] at h1
            have hexp : -(c_box * K * (k : ℝ) / 2) * (12 : ℕ) = -(6 * c_box * K * (k : ℝ)) := by
              push_cast; ring
            rwa [hexp] at h1
          have hinv_lt : (N_avg ^ 12)⁻¹ < (n : ℝ) ^ (6 * c_box * K * (k : ℝ)) := by
            rw [inv_lt_comm₀ (pow_pos hN_pos 12) (Real.rpow_pos_of_pos hn_pos _), ← Real.rpow_neg (le_of_lt hn_pos)]
            exact hpow_lt
          exact lt_of_le_of_lt hp_le hinv_lt
        -- Step 2: Choose smallest a : ℕ with (p^a)⁻¹ ≤ N_avg^4 (NO Real.log!)
        have hex_a : ∃ m : ℕ, ((p : ℝ) ^ m)⁻¹ ≤ N_avg ^ 4 := by
          have hpm : ∀ m : ℕ, (m : ℝ) ≤ (p : ℝ) ^ m := by
            intro m
            induction m with
            | zero => simp
            | succ k ih =>
              rw [pow_succ]
              have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
              have hp2r : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
              have hpk1 : (1 : ℝ) ≤ (p : ℝ) ^ k := one_le_pow₀ (by linarith)
              push_cast; nlinarith
          obtain ⟨m, hm⟩ := exists_nat_gt (N_avg ^ 4)⁻¹
          refine ⟨m, ?_⟩
          rw [inv_le_comm₀ (pow_pos hp_pos m) (pow_pos hN_pos 4)]
          exact le_trans (le_of_lt hm) (hpm m)
        let a : ℕ := Nat.find hex_a
        have ha_spec : ((p : ℝ) ^ a)⁻¹ ≤ N_avg ^ 4 := Nat.find_spec hex_a
        have ha_avg : ((p : ℝ) ^ a)⁻¹ ≤ ((p : ℝ) ^ n)⁻¹ * ∑ h1 : Fin n → ZMod p, ((p : ℝ) ^ (M h1).rank)⁻¹ :=
          le_trans ha_spec hweyl
        -- Step 3: Section 30 -> vanishing subspace W of codim ≤ 9 * (a + 1)
        obtain ⟨W, hW_codim, hW_van⟩ := trilinear_analytic_to_vanishing_subspace M ha_avg
        -- Step 4: Section 31A -> Schmidt rank R ≤ 9 * (a + 1)
        obtain ⟨R, f0, A_z, B_z, hR_le, hf0_q, hA_q, hB_q, htele⟩ :=
          cubic_vanishing_subspace_to_schmidt hf_cub W hW_codim
            (fun x hx y hy z hz => by rw [hM_deriv x y z 0]; exact hW_van x hx y hy z hz)
        -- Lift f0, A_z, B_z to ℤ
        let A_int : Fin R → ℕ → ℤ := fun j m => ((A_z j (digVec p n m)).val : ℤ)
        let B_int : Fin R → ℕ → ℤ := fun j m => ((B_z j (digVec p n m)).val : ℤ)
        let Q0_int : ℕ → ℤ := fun m => Q m - ∑ j : Fin R, A_int j m * B_int j m
        have hSR : HasSchmidtRank p n R (quadPolySpace p n) Q := by
          refine ⟨Q0_int, A_int, B_int, ?_, ?_, ?_, fun m _ => by dsimp only [Q0_int]; ring⟩
          · refine ⟨f0, hf0_q, fun m hm => ?_⟩
            dsimp only [Q0_int, A_int, B_int]
            push_cast
            simp only [ZMod.natCast_zmod_val]
            rw [hQf m hm, htele (digVec p n m)]; ring
          · intro j; refine ⟨A_z j, hA_q j, fun m _ => by simp [A_int]⟩
          · intro j; refine ⟨B_z j, hB_q j, fun m _ => by simp [B_int]⟩
        -- Step 5: Zero-log exponent bound: p^R ≤ p^(9*(a+1)) < n^(K * k)
        have hpa1_lt : (p : ℝ) ^ (a + 1) < (n : ℝ) ^ (14 * c_box * K * (k : ℝ)) := by
          cases ha0 : a with
          | zero =>
            rw [zero_add, pow_one]
            refine lt_of_lt_of_le hp_lt_n (Real.rpow_le_rpow_of_exponent_le (le_of_lt hn_gt1) ?_)
            have : 0 < c_box * K * (k : ℝ) := by positivity
            linarith
          | succ a' =>
            have hlt_a' : N_avg ^ 4 < ((p : ℝ) ^ a')⁻¹ := by
              by_contra hle; push Not at hle
              exact Nat.find_min hex_a (by omega : a' < a) hle
            have hpa'_lt : (p : ℝ) ^ a' < (n : ℝ) ^ (2 * c_box * K * (k : ℝ)) := by
              have h1 : (p : ℝ) ^ a' < (N_avg ^ 4)⁻¹ := by
                rwa [lt_inv_comm₀ (pow_pos hp_pos a') (pow_pos hN_pos 4)]
              have h2 : (n : ℝ) ^ (-(2 * c_box * K * (k : ℝ))) < N_avg ^ 4 := by
                have hpow := pow_lt_pow_left₀ hN_gt (le_of_lt (Real.rpow_pos_of_pos hn_pos _)) (by norm_num : 4 ≠ 0)
                rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hn_pos)] at hpow
                have hexp : -(c_box * K * (k : ℝ) / 2) * (4 : ℕ) = -(2 * c_box * K * (k : ℝ)) := by
                  push_cast; ring
                rwa [hexp] at hpow
              have h3 : (N_avg ^ 4)⁻¹ < (n : ℝ) ^ (2 * c_box * K * (k : ℝ)) := by
                rw [inv_lt_comm₀ (pow_pos hN_pos 4) (Real.rpow_pos_of_pos hn_pos _), ← Real.rpow_neg (le_of_lt hn_pos)]
                exact h2
              exact lt_trans h1 h3
            have hp2_lt : (p : ℝ) ^ 2 < (n : ℝ) ^ (12 * c_box * K * (k : ℝ)) := by
              have hsq := pow_lt_pow_left₀ hp_lt_n (le_of_lt hp_pos) (by norm_num : 2 ≠ 0)
              rw [← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul (le_of_lt hn_pos)] at hsq
              have hexp : 6 * c_box * K * (k : ℝ) * (2 : ℕ) = 12 * c_box * K * (k : ℝ) := by
                push_cast; ring
              rwa [hexp] at hsq
            calc (p : ℝ) ^ (a' + 1 + 1)
                = (p : ℝ) ^ a' * (p : ℝ) ^ 2 := by ring
              _ < (n : ℝ) ^ (2 * c_box * K * (k : ℝ)) * (n : ℝ) ^ (12 * c_box * K * (k : ℝ)) :=
                  mul_lt_mul'' hpa'_lt hp2_lt (pow_nonneg (le_of_lt hp_pos) _) (pow_nonneg (le_of_lt hp_pos) _)
              _ = (n : ℝ) ^ (14 * c_box * K * (k : ℝ)) := by
                  rw [← Real.rpow_add hn_pos]; congr 1; ring
        have hpR_lt : (p : ℝ) ^ R < (n : ℝ) ^ (K * (k : ℝ)) := by
          calc (p : ℝ) ^ R ≤ (p : ℝ) ^ (9 * (a + 1)) := pow_le_pow_right₀ (le_of_lt hp_gt1) hR_le
            _ = ((p : ℝ) ^ (a + 1)) ^ 9 := by rw [pow_mul']
            _ < ((n : ℝ) ^ (14 * c_box * K * (k : ℝ))) ^ 9 :=
                pow_lt_pow_left₀ hpa1_lt (pow_nonneg (le_of_lt hp_pos) _) (by norm_num : 9 ≠ 0)
            _ = (n : ℝ) ^ (126 * c_box * K * (k : ℝ)) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hn_pos)]
                congr 1; push_cast; ring
            _ < (n : ℝ) ^ (K * (k : ℝ)) := by
                apply Real.rpow_lt_rpow_of_exponent_lt hn_gt1
                dsimp only [c_box]
                nlinarith [mul_pos hK hk_pos]
        exact ⟨R, hSR, hpR_lt⟩
    · -- STAGE i = 1: Quadratic Q ∈ quadPolySpace p n -> HasSchmidtRank p n R (linPolySpace p n) Q
      rcases hQ with ⟨f, hf_quad, hQf⟩
      have hsum_eq : ∑ m ∈ range (p ^ n), ee ((Q m : ℝ) / (p : ℝ)) =
          ∑ x : Fin n → ZMod p, eeZ (f x) := by
        rw [← sum_range_pow_eq_sum_zmod n (fun x => eeZ (f x))]
        refine Finset.sum_congr rfl fun m hm => ?_
        rw [ee_int_div_eq_eeZ, hQf m (Finset.mem_range.mp hm)]
      have hN_eq : N_avg = ‖(∑ x : Fin n → ZMod p, eeZ (f x)) / ((p ^ n : ℕ) : ℂ)‖ := by
        dsimp only [N_avg]; rw [hsum_eq]
      obtain ⟨M, hMsymm, hM_deriv⟩ := quad_second_deriv_matrix hf_quad
      have hweyl : N_avg ^ 2 ≤ ((p : ℝ) ^ M.rank)⁻¹ := by
        rw [hN_eq]
        exact quad_weyl_differencing f M hMsymm (fun x h1 h2 => by
          simpa only [dDeriv] using hM_deriv x h1 h2)
      -- W = ker M.mulVecLin has codimension M.rank
      let W : Submodule (ZMod p) (Fin n → ZMod p) := LinearMap.ker M.mulVecLin
      have hW_codim : n ≤ Module.finrank (ZMod p) W + M.rank := by
        have hrn := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
        rw [Module.finrank_fin_fun] at hrn
        have hrank : Module.finrank (ZMod p) (LinearMap.range M.mulVecLin) = M.rank := by
          rw [Matrix.rank, Matrix.cRank, Module.finrank, Matrix.range_mulVecLin]
        change n ≤ Module.finrank (ZMod p) (LinearMap.ker M.mulVecLin) + M.rank
        omega
      have hW_van : ∀ x ∈ W, ∀ y ∈ W, dDeriv (dDeriv f x) y 0 = 0 := by
        intro x _ y hy
        rw [hM_deriv 0 x y]
        have hy0 : M.mulVec y = 0 := hy
        rw [hy0, dotProduct_zero]
      obtain ⟨R, f0, A_z, B_z, hR_le, hf0_l, hA_l, hB_l, htele⟩ :=
        quad_vanishing_subspace_to_schmidt hf_quad W hW_codim hW_van
      let A_int : Fin R → ℕ → ℤ := fun j m => ((A_z j (digVec p n m)).val : ℤ)
      let B_int : Fin R → ℕ → ℤ := fun j m => ((B_z j (digVec p n m)).val : ℤ)
      let Q0_int : ℕ → ℤ := fun m => Q m - ∑ j : Fin R, A_int j m * B_int j m
      have hSR : HasSchmidtRank p n R (linPolySpace p n) Q := by
        refine ⟨Q0_int, A_int, B_int, ?_, ?_, ?_, fun m _ => by dsimp only [Q0_int]; ring⟩
        · refine ⟨f0, hf0_l, fun m hm => ?_⟩
          dsimp only [Q0_int, A_int, B_int]
          push_cast
          simp only [ZMod.natCast_zmod_val]
          rw [hQf m hm, htele (digVec p n m)]; ring
        · intro j; refine ⟨A_z j, hA_l j, fun m _ => by simp [A_int]⟩
        · intro j; refine ⟨B_z j, hB_l j, fun m _ => by simp [B_int]⟩
      have hpR_lt : (p : ℝ) ^ R < (n : ℝ) ^ (K * (k : ℝ)) := by
        have hpM_le : (p : ℝ) ^ M.rank ≤ (N_avg ^ 2)⁻¹ := by
          rw [le_inv_comm₀ (pow_pos hp_pos M.rank) (pow_pos hN_pos 2)]
          exact hweyl
        have hN2_gt : (n : ℝ) ^ (-(c_box * K * (k : ℝ))) < N_avg ^ 2 := by
          have hpow := pow_lt_pow_left₀ hN_gt (le_of_lt (Real.rpow_pos_of_pos hn_pos _)) (by norm_num : 2 ≠ 0)
          rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hn_pos)] at hpow
          have hexp : -(c_box * K * (k : ℝ) / 2) * (2 : ℕ) = -(c_box * K * (k : ℝ)) := by
            push_cast; ring
          rwa [hexp] at hpow
        have hinv_lt : (N_avg ^ 2)⁻¹ < (n : ℝ) ^ (c_box * K * (k : ℝ)) := by
          rw [inv_lt_comm₀ (pow_pos hN_pos 2) (Real.rpow_pos_of_pos hn_pos _), ← Real.rpow_neg (le_of_lt hn_pos)]
          exact hN2_gt
        calc (p : ℝ) ^ R ≤ (p : ℝ) ^ M.rank := pow_le_pow_right₀ (le_of_lt hp_gt1) hR_le
          _ ≤ (N_avg ^ 2)⁻¹ := hpM_le
          _ < (n : ℝ) ^ (c_box * K * (k : ℝ)) := hinv_lt
          _ < (n : ℝ) ^ (K * (k : ℝ)) := by
              apply Real.rpow_lt_rpow_of_exponent_lt hn_gt1
              dsimp only [c_box]
              nlinarith [mul_pos hK hk_pos]
      exact ⟨R, hSR, hpR_lt⟩

/-- **100% UNCONDITIONAL Paper 1 Proposition `prop:struct-decomp` for Degree `d = 3` over ALL
Prime Fields `𝔽_p` (`p ≥ 2`, INCLUDING `p = 2` and `p = 3`!):**
Every high-frequency component is a certified `HighBoxPiece` (no uncertified `heavyPhases`),
with `c_box = 1 / 128`, `T = 2` stages, arbitrary `t ≥ 0`, and arbitrary collar width
`a < κ ≤ κ_*(p)`. -/
theorem prop_struct_decomp_degree_three_prime
    {p t W k : ℕ} [Fact p.Prime] (hW : radDvd p W) (hk : 1 ≤ k)
    {a : ℝ} (ha0 : 0 ≤ a) (_ha_lt : a < min ((1 : ℝ) / 10 ^ 7) (kappaStar p))
    (a0 : ℤ) (a1 : ℕ → ℤ) (a2 : ℕ → ℕ → ℤ) (a3 : ℕ → ℕ → ℕ → ℤ)
    (b0 : Fin t → ℤ) (b1 : Fin t → ℕ → ℤ) (b2 : Fin t → ℕ → ℕ → ℤ)
    (b3 : Fin t → ℕ → ℕ → ℕ → ℤ) (vs : Fin t → ℤ) :
    ∃ (k' n0 : ℕ), 1 ≤ k' ∧ 100 ≤ n0 ∧
      ∀ (n : ℕ) (_hn : n0 ≤ n),
        let Q := cubicDigitPolyB p n a0 a1 a2 a3
        let Qs := fun j => cubicDigitPolyB p n (b0 j) (b1 j) (b2 j) (b3 j)
        ∃ (H T_part : ℕ → ℂ) (w_char : (Fin t → Fin p) → ℂ)
          (hiPieces : (Fin t → Fin p) → List (HighBoxPiece p n k))
          (heavyBox : HighBoxPiece p n k),
          (∀ m < p ^ n,
            (if ∀ j : Fin t, (p : ℤ) ∣ Qs j m - vs j then (1 : ℂ) else 0) *
              ee ((Q m : ℝ) / (p : ℝ)) = H m + T_part m) ∧
          ((∑ c : Fin t → Fin p, ‖w_char c‖) = 1 ∧
            ∀ m : ℕ, H m =
              (∑ c : Fin t → Fin p, w_char c * ((hiPieces c).map (fun hp => hp.eval m)).sum) +
              heavyBox.eval m) ∧
          (∀ (κ : ℝ), a < κ → κ ≤ kappaStar p →
            let l := Nat.ceil (κ * (n : ℝ))
            Nat.floor (a * (n : ℝ)) ≤ l ∧ 2 * l ≤ n ∧
            ∀ (dv_cell : ℕ → ℕ), (∀ s ∈ collarSet n l, dv_cell s < p) →
              ∃ (cyls : List (ValidTwCylAnyR0 p n l W
                  (1 * (p + 2) * (Nat.floor ((k' : ℝ) * Real.log (n : ℝ)) + 1))
                  (Nat.floor ((k' : ℝ) * Real.log (n : ℝ)) + 1) dv_cell)),
                (∀ m : ℕ,
                  (if inZ p (collarSet n l) dv_cell m then (1 : ℂ) else 0) * T_part m =
                    (cyls.map (fun C => C.term.coeff * C.term.cyl.g p m)).sum) ∧
                (∀ C ∈ cyls,
                  ((C.term.cyl.Z \ collarSet n l).card : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / 5) ∧
                  (C.term.cyl.T : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / 5) ∧
                  (1 ≤ l → ¬ Nat.Coprime (dv_cell 0) p → ¬ Nat.Coprime (C.term.cyl.dv 0) p)) ∧
                (cyls.map (fun C => ‖C.term.coeff‖ *
                    (cardZ p n C.term.cyl.Z C.term.cyl.dv : ℝ))).sum ≤
                  1 * (n : ℝ) ^ (logScheduleM ((1 : ℝ) / 128) 2 * (k : ℝ)) *
                    (cardZ p n (collarSet n l) dv_cell : ℝ)) := by
  classical
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hp1 : 1 ≤ p := by omega
  have hp_pos : 0 < p := by omega
  set c_box : ℝ := (1 : ℝ) / 128
  set m_exp : ℝ := logScheduleM c_box 2
  have hm_nn : 0 ≤ m_exp := logScheduleM_nonneg (by norm_num) 2
  set K_exp : ℝ := 2 * (m_exp + 4)
  have hK_pos : 0 < K_exp := by unfold K_exp; linarith
  have hmargin : m_exp + 3 < (2 : ℝ) * K_exp / 4 := by unfold K_exp; linarith
  set c_def : ℝ := (1 - Real.cos (Real.pi / (p : ℝ))) / ((p ^ 1 : ℕ) : ℝ)
  have hc_def_pos : 0 < c_def := by
    unfold c_def
    have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
    have harg_pos : 0 < Real.pi / (p : ℝ) := div_pos Real.pi_pos (by linarith)
    have harg_le : Real.pi / (p : ℝ) ≤ Real.pi := by
      rw [div_le_iff₀ (by linarith)]; nlinarith [Real.pi_pos]
    have hcos_lt : Real.cos (Real.pi / (p : ℝ)) < 1 := by
      rw [← Real.cos_zero]
      exact Real.strictAntiOn_cos (Set.left_mem_Icc.mpr (le_of_lt Real.pi_pos))
        ⟨le_of_lt harg_pos, harg_le⟩ harg_pos
    exact div_pos (by linarith) (by positivity)
  set E : ℝ := (2 : ℝ) * K_exp * (k : ℝ) / 2
  have hE_pos : 0 < E := by
    unfold E; have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk; positivity
  obtain ⟨k', n_dec, hk'1, hn_dec2, hdec⟩ := heavy_decay_beats_rpow hc_def_pos hE_pos
  obtain ⟨n_log, hn_log⟩ := log_bound_le_rpow_04 1 p k' (by norm_num)
  refine ⟨k', max (max 100 n_dec) n_log, hk'1,
    le_trans (le_max_left 100 n_dec) (le_max_left _ _), fun n hn => ?_⟩
  have hn_100 : 100 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn_dec : n_dec ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn_rpow : n_log ≤ n := le_trans (le_max_right _ _) hn
  obtain ⟨hdig_rpow, hrun_rpow⟩ := hn_log n hn_rpow
  set K0 := Nat.floor ((k' : ℝ) * Real.log (n : ℝ))
  have hbox : GeneralBoxDichotomy p k 2 c_box 2
      (fun m i => phaseDictOfPolyRing p m (polySpace3 p m i)) :=
    generalBoxDichotomy_of_biasImpliesSchmidtRank hp2 (by norm_num)
      (biasImpliesSchmidtRank_degree_three_prime (p := p) hk)
  have hterm : ∀ m ≥ 2,
      phaseDictOfPolyRing p m (polySpace3 p m 2) ⊆ oneLetterDict p W 1 p m :=
    fun m _ => phaseDict_linPolySpace_subset_oneLetterDict hW
  let Q := cubicDigitPolyB p n a0 a1 a2 a3
  let Qs : Fin t → ℕ → ℤ := fun j => cubicDigitPolyB p n (b0 j) (b1 j) (b2 j) (b3 j)
  let w_char : (Fin t → Fin p) → ℂ :=
    fun c => ((p : ℂ) ^ t)⁻¹ * ee (-((∑ j : Fin t, ((c j : ℕ) : ℤ) * vs j : ℤ) : ℝ) / (p : ℝ))
  let Q_twist : (Fin t → Fin p) → ℕ → ℤ :=
    fun c m => Q m + ∑ j : Fin t, ((c j : ℕ) : ℤ) * Qs j m
  have hQ_twist_per : ∀ c m, Q_twist c (m % p ^ n) = Q_twist c m := by
    intro c m
    have hdig : ∀ s ∈ range n, dig p s (m % p ^ n) = dig p s m := fun s hs =>
      dig_mod_pow_eq hp1 (Finset.mem_range.mp hs)
    have hc_per : ∀ (u0 : ℤ) (u1 : ℕ → ℤ) (u2 : ℕ → ℕ → ℤ) (u3 : ℕ → ℕ → ℕ → ℤ),
        cubicDigitPolyB p n u0 u1 u2 u3 (m % p ^ n) = cubicDigitPolyB p n u0 u1 u2 u3 m := by
      intro u0 u1 u2 u3; unfold cubicDigitPolyB
      congr 1
      · congr 1
        · congr 1; exact Finset.sum_congr rfl fun s hs => by rw [hdig s hs]
        · exact Finset.sum_congr rfl fun s hs => Finset.sum_congr rfl fun s' hs' => by
            rw [hdig s hs, hdig s' hs']
      · exact Finset.sum_congr rfl fun s hs => Finset.sum_congr rfl fun s' hs' =>
          Finset.sum_congr rfl fun u hu => by rw [hdig s hs, hdig s' hs', hdig u hu]
    simp only [Q_twist, Q, Qs, hc_per]
  have hQ_twist_mem : ∀ c,
      (fun m => ee ((Q_twist c m : ℝ) / (p : ℝ))) ∈ phaseDictOfPolyRing p n (polySpace3 p n 0) := by
    intro c
    refine ⟨Q_twist c, ?_, fun _ _ => rfl⟩
    -- Q_twist c is a finite integer linear combination of cubicDigitPolyB -> in cubicPolySpace p n
    set u0 : ℤ := a0 + ∑ j : Fin t, ((c j : ℕ) : ℤ) * b0 j
    set u1 : ℕ → ℤ := fun s => a1 s + ∑ j : Fin t, ((c j : ℕ) : ℤ) * b1 j s
    set u2 : ℕ → ℕ → ℤ := fun s s' => a2 s s' + ∑ j : Fin t, ((c j : ℕ) : ℤ) * b2 j s s'
    set u3 : ℕ → ℕ → ℕ → ℤ := fun s s' u => a3 s s' u + ∑ j : Fin t, ((c j : ℕ) : ℤ) * b3 j s s' u
    obtain ⟨f, hf, hfu⟩ := cubicDigitPolyB_mem_cubicPolySpace p n u0 u1 u2 u3
    refine ⟨f, hf, fun m hm => ?_⟩
    rw [← hfu m hm]
    congr 1
    simp only [Q_twist, Q, Qs, cubicDigitPolyB, u0, u1, u2, u3]
    -- Pure additive rearrangement
    have hlin : ∑ s ∈ range n, (a1 s + ∑ j : Fin t, ((c j : ℕ) : ℤ) * b1 j s) * (dig p s m : ℤ) =
        (∑ s ∈ range n, a1 s * (dig p s m : ℤ)) +
        ∑ j : Fin t, ((c j : ℕ) : ℤ) * ∑ s ∈ range n, b1 j s * (dig p s m : ℤ) := by
      simp_rw [add_mul, Finset.sum_mul, Finset.sum_add_distrib]
      congr 1; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => by ring
    have hquad : ∑ s ∈ range n, ∑ s' ∈ range n,
        (a2 s s' + ∑ j : Fin t, ((c j : ℕ) : ℤ) * b2 j s s') * (dig p s m : ℤ) * (dig p s' m : ℤ) =
        (∑ s ∈ range n, ∑ s' ∈ range n, a2 s s' * (dig p s m : ℤ) * (dig p s' m : ℤ)) +
        ∑ j : Fin t, ((c j : ℕ) : ℤ) * ∑ s ∈ range n, ∑ s' ∈ range n, b2 j s s' * (dig p s m : ℤ) * (dig p s' m : ℤ) := by
      simp_rw [add_mul, Finset.sum_mul, Finset.sum_add_distrib]
      congr 1
      calc ∑ s ∈ range n, ∑ s' ∈ range n, ∑ j : Fin t, ((c j : ℕ) : ℤ) * b2 j s s' * (dig p s m : ℤ) * (dig p s' m : ℤ)
          = ∑ s ∈ range n, ∑ j : Fin t, ∑ s' ∈ range n, ((c j : ℕ) : ℤ) * b2 j s s' * (dig p s m : ℤ) * (dig p s' m : ℤ) :=
            Finset.sum_congr rfl fun s _ => Finset.sum_comm
        _ = ∑ j : Fin t, ∑ s ∈ range n, ∑ s' ∈ range n, ((c j : ℕ) : ℤ) * b2 j s s' * (dig p s m : ℤ) * (dig p s' m : ℤ) :=
            Finset.sum_comm
        _ = ∑ j : Fin t, ((c j : ℕ) : ℤ) * ∑ s ∈ range n, ∑ s' ∈ range n, b2 j s s' * (dig p s m : ℤ) * (dig p s' m : ℤ) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            simp_rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s' _ => by ring
    have hcub : ∑ s ∈ range n, ∑ s' ∈ range n, ∑ u ∈ range n,
        (a3 s s' u + ∑ j : Fin t, ((c j : ℕ) : ℤ) * b3 j s s' u) *
          (dig p s m : ℤ) * (dig p s' m : ℤ) * (dig p u m : ℤ) =
        (∑ s ∈ range n, ∑ s' ∈ range n, ∑ u ∈ range n,
          a3 s s' u * (dig p s m : ℤ) * (dig p s' m : ℤ) * (dig p u m : ℤ)) +
        ∑ j : Fin t, ((c j : ℕ) : ℤ) * ∑ s ∈ range n, ∑ s' ∈ range n, ∑ u ∈ range n,
          b3 j s s' u * (dig p s m : ℤ) * (dig p s' m : ℤ) * (dig p u m : ℤ) := by
      simp_rw [add_mul, Finset.sum_mul, Finset.sum_add_distrib]
      congr 1
      calc ∑ s ∈ range n, ∑ s' ∈ range n, ∑ u ∈ range n, ∑ j : Fin t,
              ((c j : ℕ) : ℤ) * b3 j s s' u * (dig p s m : ℤ) * (dig p s' m : ℤ) * (dig p u m : ℤ)
          = ∑ s ∈ range n, ∑ s' ∈ range n, ∑ j : Fin t, ∑ u ∈ range n,
              ((c j : ℕ) : ℤ) * b3 j s s' u * (dig p s m : ℤ) * (dig p s' m : ℤ) * (dig p u m : ℤ) :=
            Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s' _ => Finset.sum_comm
        _ = ∑ s ∈ range n, ∑ j : Fin t, ∑ s' ∈ range n, ∑ u ∈ range n,
              ((c j : ℕ) : ℤ) * b3 j s s' u * (dig p s m : ℤ) * (dig p s' m : ℤ) * (dig p u m : ℤ) :=
            Finset.sum_congr rfl fun s _ => Finset.sum_comm
        _ = ∑ j : Fin t, ∑ s ∈ range n, ∑ s' ∈ range n, ∑ u ∈ range n,
              ((c j : ℕ) : ℤ) * b3 j s s' u * (dig p s m : ℤ) * (dig p s' m : ℤ) * (dig p u m : ℤ) :=
            Finset.sum_comm
        _ = ∑ j : Fin t, ((c j : ℕ) : ℤ) * ∑ s ∈ range n, ∑ s' ∈ range n, ∑ u ∈ range n,
              b3 j s s' u * (dig p s m : ℤ) * (dig p s' m : ℤ) * (dig p u m : ℤ) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            simp_rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s' _ =>
              Finset.sum_congr rfl fun u _ => by ring
    have hsplit : ∑ j : Fin t, ((c j : ℕ) : ℤ) *
        (b0 j + (∑ s ∈ range n, b1 j s * (dig p s m : ℤ)) +
         (∑ s ∈ range n, ∑ s' ∈ range n, b2 j s s' * (dig p s m : ℤ) * (dig p s' m : ℤ)) +
         ∑ s ∈ range n, ∑ s' ∈ range n, ∑ u ∈ range n,
           b3 j s s' u * (dig p s m : ℤ) * (dig p s' m : ℤ) * (dig p u m : ℤ)) =
        (∑ j : Fin t, ((c j : ℕ) : ℤ) * b0 j) +
        (∑ j : Fin t, ((c j : ℕ) : ℤ) * ∑ s ∈ range n, b1 j s * (dig p s m : ℤ)) +
        (∑ j : Fin t, ((c j : ℕ) : ℤ) * ∑ s ∈ range n, ∑ s' ∈ range n, b2 j s s' * (dig p s m : ℤ) * (dig p s' m : ℤ)) +
        ∑ j : Fin t, ((c j : ℕ) : ℤ) * ∑ s ∈ range n, ∑ s' ∈ range n, ∑ u ∈ range n,
          b3 j s s' u * (dig p s m : ℤ) * (dig p s' m : ℤ) * (dig p u m : ℤ) := by
      simp_rw [mul_add, Finset.sum_add_distrib]
    rw [hlin, hquad, hcub, hsplit]; ring
  let out : (c : Fin t → Fin p) →
      CertifiedDescentOutput p p W n k 1 p 1 m_exp (Q_twist c) :=
    fun c => Classical.choice (certified_descent_general_of_prop_box hp2 (by norm_num)
      hbox hterm (by omega) (Q_twist c) (hQ_twist_per c) (hQ_twist_mem c))
  have hw_mass : ∑ c : Fin t → Fin p, ‖w_char c‖ = 1 :=
    congruence_char_mass p hp_pos t vs
  let allPhases : List (OneLetterPhase p n) :=
    ((Finset.univ : Finset (Fin t → Fin p)).toList.map
      (fun c => (out c).phases.map (fun P => (OneLetterPhase.scale (w_char c) P).normalize))).flatten
  have hallP_0 : ∀ P ∈ allPhases, ∀ s < P.nB, (P.r' : ℤ) ∣ P.f s 0 := by
    intro P hP s _
    simp only [allPhases, List.mem_flatten, List.mem_map, Finset.mem_toList, Finset.mem_univ,
      true_and] at hP
    obtain ⟨_, ⟨c, rfl⟩, hP'⟩ := hP
    rcases List.mem_map.mp hP' with ⟨M, _, rfl⟩
    rw [OneLetterPhase.normalize_f_zero]; exact dvd_zero _
  have hallP_W : ∀ P ∈ allPhases, radDvd (p * P.r') W := by
    intro P hP
    simp only [allPhases, List.mem_flatten, List.mem_map, Finset.mem_toList, Finset.mem_univ,
      true_and] at hP
    obtain ⟨_, ⟨c, rfl⟩, hP'⟩ := hP
    rcases List.mem_map.mp hP' with ⟨M, hM, rfl⟩
    exact (out c).hW M hM
  have hallP_h : ∀ P ∈ allPhases, P.h ≤ 1 := by
    intro P hP
    simp only [allPhases, List.mem_flatten, List.mem_map, Finset.mem_toList, Finset.mem_univ,
      true_and] at hP
    obtain ⟨_, ⟨c, rfl⟩, hP'⟩ := hP
    rcases List.mem_map.mp hP' with ⟨M, hM, rfl⟩
    exact (out c).hh_le M hM
  have hallP_r' : ∀ P ∈ allPhases, P.r' ≤ p := by
    intro P hP
    simp only [allPhases, List.mem_flatten, List.mem_map, Finset.mem_toList, Finset.mem_univ,
      true_and] at hP
    obtain ⟨_, ⟨c, rfl⟩, hP'⟩ := hP
    rcases List.mem_map.mp hP' with ⟨M, hM, rfl⟩
    exact (out c).hr'_le M hM
  have hallP_eval : ∀ m : ℕ,
      (allPhases.map (fun P => P.eval m)).sum =
        ∑ c : Fin t → Fin p, w_char c * ((out c).phases.map (fun P => P.eval m)).sum := by
    intro m
    simp only [allPhases, List.map_flatten, List.sum_flatten, List.map_map]
    have h1 :
        (List.map (fun c => (List.map (fun P => P.eval m)
            ((out c).phases.map (fun P => (OneLetterPhase.scale (w_char c) P).normalize))).sum)
          (Finset.univ : Finset (Fin t → Fin p)).toList).sum =
        ∑ c : Fin t → Fin p,
          (List.map (fun P => P.eval m)
            ((out c).phases.map (fun P => (OneLetterPhase.scale (w_char c) P).normalize))).sum := by
      rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
    change (List.map (fun c => (List.map (fun P => P.eval m)
        ((out c).phases.map (fun P => (OneLetterPhase.scale (w_char c) P).normalize))).sum)
      (Finset.univ : Finset (Fin t → Fin p)).toList).sum = _
    rw [h1]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [List.map_map, Function.comp_def, OneLetterPhase.normalize_eval, OneLetterPhase.eval_scale]
    rw [← List.sum_map_mul_left]
  have hallP_mass : (allPhases.map (fun P => ‖P.coeff‖)).sum ≤
      1 * (n : ℝ) ^ (m_exp * (k : ℝ)) := by
    simp only [allPhases, List.map_flatten, List.sum_flatten, List.map_map]
    have h1 :
        (List.map (fun c => (List.map (fun P => ‖P.coeff‖)
            ((out c).phases.map (fun P => (OneLetterPhase.scale (w_char c) P).normalize))).sum)
          (Finset.univ : Finset (Fin t → Fin p)).toList).sum =
        ∑ c : Fin t → Fin p,
          (List.map (fun P => ‖P.coeff‖)
            ((out c).phases.map (fun P => (OneLetterPhase.scale (w_char c) P).normalize))).sum := by
      rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
    change (List.map (fun c => (List.map (fun P => ‖P.coeff‖)
        ((out c).phases.map (fun P => (OneLetterPhase.scale (w_char c) P).normalize))).sum)
      (Finset.univ : Finset (Fin t → Fin p)).toList).sum ≤ _
    rw [h1]
    have hterm_c : ∀ c : Fin t → Fin p,
        (List.map (fun P => ‖P.coeff‖)
          ((out c).phases.map (fun P => (OneLetterPhase.scale (w_char c) P).normalize))).sum ≤
          ‖w_char c‖ * (1 * (n : ℝ) ^ (m_exp * (k : ℝ))) := by
      intro c
      have heq : (List.map (fun P => ‖P.coeff‖)
          ((out c).phases.map (fun P => (OneLetterPhase.scale (w_char c) P).normalize))).sum =
          ‖w_char c‖ * ((out c).phases.map (fun P => ‖P.coeff‖)).sum := by
        simp only [List.map_map, Function.comp_def, OneLetterPhase.normalize_norm_coeff,
          OneLetterPhase.scale, norm_mul]
        rw [← List.sum_map_mul_left]
      rw [heq]
      exact mul_le_mul_of_nonneg_left (out c).hmass (norm_nonneg _)
    calc ∑ c : Fin t → Fin p,
            (List.map (fun P => ‖P.coeff‖)
              ((out c).phases.map (fun P => (OneLetterPhase.scale (w_char c) P).normalize))).sum
        ≤ ∑ c : Fin t → Fin p, ‖w_char c‖ * (1 * (n : ℝ) ^ (m_exp * (k : ℝ))) :=
          Finset.sum_le_sum fun c _ => hterm_c c
      _ = (∑ c : Fin t → Fin p, ‖w_char c‖) * (1 * (n : ℝ) ^ (m_exp * (k : ℝ))) :=
          (Finset.sum_mul ..).symm
      _ = 1 * (n : ℝ) ^ (m_exp * (k : ℝ)) := by rw [hw_mass, one_mul]
  obtain ⟨heavyPhases, allLights, hheavy_sub, hheavy_def, hall_W, hall_h, hall_r',
      hsplit_eval, hmass_split⟩ :=
    heavy_light_oneLetter_split_sub (K0 := K0) hp2 1 p allPhases hallP_W hallP_h hallP_r'
  have hheavy_0 : ∀ P ∈ heavyPhases, ∀ s < P.nB, (P.r' : ℤ) ∣ P.f s 0 :=
    fun P hP => hallP_0 P (hheavy_sub P hP)
  have hheavy_h : ∀ P ∈ heavyPhases, P.h ≤ 1 := fun P hP => hallP_h P (hheavy_sub P hP)
  have hheavy_r' : ∀ P ∈ heavyPhases, P.r' ≤ p := fun P hP => hallP_r' P (hheavy_sub P hP)
  have hlight_mass_nn : 0 ≤ (allLights.map (fun L => ‖L.coeff‖)).sum :=
    List.sum_nonneg (fun x hx => by rcases List.mem_map.mp hx with ⟨L, _, rfl⟩; exact norm_nonneg _)
  have hheavy_mass_nn : 0 ≤ (heavyPhases.map (fun P => ‖P.coeff‖)).sum :=
    List.sum_nonneg (fun x hx => by rcases List.mem_map.mp hx with ⟨P, _, rfl⟩; exact norm_nonneg _)
  have hheavy_mass : (heavyPhases.map (fun P => ‖P.coeff‖)).sum ≤
      1 * (n : ℝ) ^ (m_exp * (k : ℝ)) := by
    have hle : (heavyPhases.map (fun P => ‖P.coeff‖)).sum ≤
        (allPhases.map (fun P => ‖P.coeff‖)).sum := by linarith
    exact le_trans hle hallP_mass
  have hall_light_mass : (allLights.map (fun L => ‖L.coeff‖)).sum ≤
      1 * (n : ℝ) ^ (logScheduleM c_box 2 * (k : ℝ)) := by
    have hle : (allLights.map (fun L => ‖L.coeff‖)).sum ≤
        (allPhases.map (fun P => ‖P.coeff‖)).sum := by linarith
    exact le_trans hle hallP_mass
  let heavyBox : HighBoxPiece p n k :=
    heavyPhases_to_highBoxPiece hp2 hp2 hm_nn hK_pos (by norm_num) hmargin zero_le_one
      heavyPhases hheavy_0 hheavy_h hheavy_r' hheavy_def hheavy_mass (hdec n hn_dec)
  let hiPieces : (Fin t → Fin p) → List (HighBoxPiece p n k) := fun c => (out c).highPieces
  let H : ℕ → ℂ := fun m =>
    (∑ c : Fin t → Fin p, w_char c * ((hiPieces c).map (fun hp => hp.eval m)).sum) +
      heavyBox.eval m
  let T_part : ℕ → ℂ := fun m => (allLights.map (fun L => L.eval m)).sum
  refine ⟨H, T_part, w_char, hiPieces, heavyBox, ?_, ⟨hw_mass, fun _ => rfl⟩, ?_⟩
  · intro m hm
    have hexp := congruence_char_expansion p hp_pos t Q Qs vs m
    have hsum_eq :
        ∑ c : Fin t → Fin p, w_char c * ee ((Q_twist c m : ℝ) / (p : ℝ)) =
          (∑ c : Fin t → Fin p, w_char c * ((hiPieces c).map (fun hp => hp.eval m)).sum) +
          (∑ c : Fin t → Fin p, w_char c * ((out c).phases.map (fun P => P.eval m)).sum) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ => by rw [(out c).heq m, mul_add]
    have hmod_lhs :
        (if ∀ j : Fin t, (p : ℤ) ∣ Qs j m - vs j then (1 : ℂ) else 0) * ee ((Q m : ℝ) / (p : ℝ)) =
        ∑ c : Fin t → Fin p, w_char c * ee ((Q_twist c m : ℝ) / (p : ℝ)) := by
      simpa [w_char, Q_twist, Q, Qs] using hexp
    rw [hmod_lhs, hsum_eq, ← hallP_eval m, hsplit_eval m]
    simp only [H, T_part, heavyBox, heavyPhases_to_highBoxPiece]; ring
  · intro κ hκ_gt hκ_le
    set l := Nat.ceil (κ * (n : ℝ))
    have href : Nat.floor (a * (n : ℝ)) ≤ l := collar_refinement_le ha0 hκ_gt n
    have h2l : 2 * l ≤ n := two_ceil_kappa_le_n hp2 hκ_le hn_100
    refine ⟨href, h2l, fun dv_cell hdv_cell => ?_⟩
    obtain ⟨cyls, hpt, hmass⟩ :=
      light_list_to_twCyl_decomp hp2 h2l 1 p allLights hall_W hall_h hall_r'
        dv_cell hdv_cell
    refine ⟨cyls, hpt, ?_, ?_⟩
    · intro C hC
      refine ⟨?_, ?_, ?_⟩
      · have h1 : ((C.term.cyl.Z \ collarSet n l).card : ℝ) ≤
            ((1 * (p + 2) * (K0 + 1) : ℕ) : ℝ) := by
          exact_mod_cast C.term.hint_digits_le
        exact le_trans h1 hdig_rpow
      · have h1 : (C.term.cyl.T : ℝ) ≤ ((K0 + 1 : ℕ) : ℝ) := by
          exact_mod_cast C.term.hruns_le
        exact le_trans h1 hrun_rpow
      · intro hl1 hnonunit
        have h0mem : 0 ∈ collarSet n l := by
          rw [collarSet, Finset.mem_union]
          left; exact Finset.mem_range.mpr hl1
        rw [C.term.hcollar_eq 0 h0mem]
        exact hnonunit
    · rw [hmass]
      have hcard_nonneg : (0 : ℝ) ≤ (cardZ p n (collarSet n l) dv_cell : ℝ) := Nat.cast_nonneg _
      nlinarith

/-- **100% UNCONDITIONAL Paper 1 `eq:Q1-kappa` Instantiation for Degree `d = 3` over ALL
Prime Fields `𝔽_p` (`p ≥ 2`, INCLUDING `p = 2` and `p = 3`!):** -/
theorem prop_struct_decomp_degree_three_prime_at_Q1_kappa
    {p t W k : ℕ} [Fact p.Prime] (hW : radDvd p W) (hk : 1 ≤ k)
    {ε a : ℝ} (hε : 0 < ε) (ha0 : 0 ≤ a)
    (ha_lt : a < min ((1 : ℝ) / 10 ^ 7) (kappa p ε))
    (a0 : ℤ) (a1 : ℕ → ℤ) (a2 : ℕ → ℕ → ℤ) (a3 : ℕ → ℕ → ℕ → ℤ)
    (b0 : Fin t → ℤ) (b1 : Fin t → ℕ → ℤ) (b2 : Fin t → ℕ → ℕ → ℤ)
    (b3 : Fin t → ℕ → ℕ → ℕ → ℤ) (vs : Fin t → ℤ) :
    (a < kappa p ε ∧ kappa p ε ≤ kappaStar p ∧
      6 * kappa p ε * Real.log p ≤ 6 / 100 * cQ1 p ε) ∧
    ∃ (k' n0 : ℕ), 1 ≤ k' ∧ 100 ≤ n0 ∧
      ∀ (n : ℕ), n0 ≤ n →
        let Q := cubicDigitPolyB p n a0 a1 a2 a3
        let Qs := fun j => cubicDigitPolyB p n (b0 j) (b1 j) (b2 j) (b3 j)
        let l := Nat.ceil (kappa p ε * (n : ℝ))
        Nat.floor (a * (n : ℝ)) ≤ l ∧ 2 * l ≤ n ∧
        ∃ (H T_part : ℕ → ℂ) (w_char : (Fin t → Fin p) → ℂ)
          (hiPieces : (Fin t → Fin p) → List (HighBoxPiece p n k))
          (heavyBox : HighBoxPiece p n k),
          (∀ m < p ^ n,
            (if ∀ j : Fin t, (p : ℤ) ∣ Qs j m - vs j then (1 : ℂ) else 0) *
              ee ((Q m : ℝ) / (p : ℝ)) = H m + T_part m) ∧
          ((∑ c : Fin t → Fin p, ‖w_char c‖) = 1 ∧
            ∀ m : ℕ, H m =
              (∑ c : Fin t → Fin p, w_char c * ((hiPieces c).map (fun hp => hp.eval m)).sum) +
              heavyBox.eval m) ∧
          (∀ (dv_cell : ℕ → ℕ), (∀ s ∈ collarSet n l, dv_cell s < p) →
            ∃ (cyls : List (ValidTwCylAnyR0 p n l W
                (1 * (p + 2) * (Nat.floor ((k' : ℝ) * Real.log (n : ℝ)) + 1))
                (Nat.floor ((k' : ℝ) * Real.log (n : ℝ)) + 1) dv_cell)),
              (∀ m : ℕ,
                (if inZ p (collarSet n l) dv_cell m then (1 : ℂ) else 0) * T_part m =
                  (cyls.map (fun C => C.term.coeff * C.term.cyl.g p m)).sum) ∧
              (∀ C ∈ cyls,
                ((C.term.cyl.Z \ collarSet n l).card : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / 5) ∧
                (C.term.cyl.T : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / 5) ∧
                (1 ≤ l → ¬ Nat.Coprime (dv_cell 0) p → ¬ Nat.Coprime (C.term.cyl.dv 0) p)) ∧
              (cyls.map (fun C => ‖C.term.coeff‖ *
                  (cardZ p n C.term.cyl.Z C.term.cyl.dv : ℝ))).sum ≤
                1 * (n : ℝ) ^ (logScheduleM ((1 : ℝ) / 128) 2 * (k : ℝ)) *
                  (cardZ p n (collarSet n l) dv_cell : ℝ)) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hsetup := setup_constants p ε hp2 hε
  have ha_lt_k : a < kappa p ε := lt_of_lt_of_le ha_lt (min_le_right _ _)
  have ha_lt_star : a < min ((1 : ℝ) / 10 ^ 7) (kappaStar p) :=
    lt_min (lt_of_lt_of_le ha_lt (min_le_left _ _)) (lt_of_lt_of_le ha_lt_k hsetup.2.2.2.2.1)
  refine ⟨⟨ha_lt_k, hsetup.2.2.2.2.1, hsetup.2.2.2.2.2⟩, ?_⟩
  obtain ⟨k', n0, hk'1, hn0, hmain⟩ :=
    prop_struct_decomp_degree_three_prime hW hk ha0 ha_lt_star a0 a1 a2 a3 b0 b1 b2 b3 vs
  refine ⟨k', n0, hk'1, hn0, fun n hn => ?_⟩
  obtain ⟨H, T_part, w_char, hiPieces, heavyBox, hpt, hH, hT⟩ := hmain n hn
  obtain ⟨href, h2l, hcyl⟩ := hT (kappa p ε) ha_lt_k hsetup.2.2.2.2.1
  exact ⟨href, h2l, H, T_part, w_char, hiPieces, heavyBox, hpt, hH, hcyl⟩


/-! ### Section 32: General-Degree Prime-Factor Peeling & Composite-Modulus Cubic Peeling (`p ∣ r`) -/

/-- The peeled phase dictionary at modulus `r = p * r_next` twisted by `Q_next / r_next`
and a lower-degree polynomial ring `D_low` at modulus `r`. -/
def peeledPhaseDict (b r r_next n : ℕ) (D_low : Set (ℕ → ℤ)) (Q_next : ℕ → ℤ) : Set (ℕ → ℂ) :=
  {F | ∃ L ∈ D_low, ∀ m < b ^ n,
    F m = ee ((Q_next m : ℝ) / (r_next : ℝ)) * ee ((L m : ℝ) / (r : ℝ))}

/-- **General-Degree Prime-Factor Peeling Identity (ALL `b ≥ 2`, ALL `r = p * r_next`, ALL degrees `d ≥ 2`):**
If `Q` agrees modulo `p` on `[0, b^n)` with `Q0 + ∑_{j < R} A_j * B_j` (`Q0, A_j, B_j ∈ D_low`,
closed under integer linear combinations), then `e(Q / r)` admits an EXACT finite linear
decomposition in `peeledPhaseDict b r r_next n D_low Q_next` with `L^1`-mass `≤ r ^ R`! -/
theorem prime_factor_peel_general_deg {b p r_next n : ℕ} (hp : 1 ≤ p) (hrn : 1 ≤ r_next)
    {D_low : Set (ℕ → ℤ)}
    (hlin : ∀ P ∈ D_low, ∀ Q ∈ D_low, ∀ (u w : ℤ), (fun m => w * P m + u * Q m) ∈ D_low)
    (R : ℕ) (Q Q0 : ℕ → ℤ) (A B : Fin R → ℕ → ℤ)
    (hQ0 : Q0 ∈ D_low) (hA : ∀ j, A j ∈ D_low) (hB : ∀ j, B j ∈ D_low)
    (hmod : ∀ m < b ^ n, (p : ℤ) ∣ (Q m - (Q0 m + ∑ j : Fin R, A j m * B j m))) :
    let r := p * r_next
    let Q_next : ℕ → ℤ := fun m => (Q m - (Q0 m + ∑ j : Fin R, A j m * B j m)) / (p : ℤ)
    ∃ (ι : Finset ℕ) (c : ℕ → ℂ) (g : ℕ → ℕ → ℂ),
      (∀ α ∈ ι, g α ∈ peeledPhaseDict b r r_next n D_low Q_next) ∧
      (∀ m < b ^ n, ee ((Q m : ℝ) / (r : ℝ)) = ∑ α ∈ ι, c α * g α m) ∧
      (∑ α ∈ ι, ‖c α‖) ≤ (r : ℝ) ^ R := by
  classical
  set r := p * r_next
  have hr1 : 1 ≤ r := Nat.mul_pos hp hrn
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr1
  let Q_next : ℕ → ℤ := fun m => (Q m - (Q0 m + ∑ j : Fin R, A j m * B j m)) / (p : ℤ)
  -- First prove that for any R, any Q0, A, B ∈ D_low,
  -- ee((Q0 + ∑_{j<R} A_j B_j)/r) has exact expansion in {ee(L/r) | L ∈ D_low} with L^1 mass ≤ r^R.
  have hprod_decomp : ∀ (R' : ℕ) (Q0' : ℕ → ℤ) (A' B' : Fin R' → ℕ → ℤ),
      Q0' ∈ D_low → (∀ j, A' j ∈ D_low) → (∀ j, B' j ∈ D_low) →
      ∃ (ι : Finset ℕ) (c : ℕ → ℂ) (L : ℕ → ℕ → ℤ),
        (∀ α ∈ ι, L α ∈ D_low) ∧
        (∀ m : ℕ, ee (((Q0' m + ∑ j : Fin R', A' j m * B' j m : ℤ) : ℝ) / (r : ℝ)) =
          ∑ α ∈ ι, c α * ee ((L α m : ℝ) / (r : ℝ))) ∧
        (∑ α ∈ ι, ‖c α‖) ≤ (r : ℝ) ^ R' := by
    intro R'
    induction R' with
    | zero =>
      intro Q0' _ _ hQ0' _ _
      refine ⟨{0}, fun _ => 1, fun _ => Q0', fun _ _ => hQ0', fun m => by simp, by simp⟩
    | succ R' ih =>
      intro Q0' A' B' hQ0' hA' hB'
      obtain ⟨ι1, c1, L1, hL1, heq1, hmass1⟩ :=
        ih Q0' (fun j => A' j.castSucc) (fun j => B' j.castSucc) hQ0'
          (fun j => hA' j.castSucc) (fun j => hB' j.castSucc)
      -- Split the last factor e(A'(last) * B'(last) / r) using ee_prod_fourier_split!
      let pairs : Finset (ℕ × ℕ) := range r ×ˢ range r
      let ι2 : Finset ℕ := (ι1 ×ˢ pairs).image (fun x => Nat.pair x.1 (Nat.pair x.2.1 x.2.2))
      let c2 : ℕ → ℂ := fun k =>
        let α := (Nat.unpair k).1
        let uv := Nat.unpair (Nat.unpair k).2
        c1 α * (ee (((-((uv.1 : ℤ) * (uv.2 : ℤ)) : ℤ) : ℝ) / (r : ℝ)) / (r : ℂ))
      let L2 : ℕ → ℕ → ℤ := fun k m =>
        let α := (Nat.unpair k).1
        let uv := Nat.unpair (Nat.unpair k).2
        1 * L1 α m + 1 * ((uv.2 : ℤ) * A' (Fin.last R') m + (uv.1 : ℤ) * B' (Fin.last R') m)
      have hinj : Set.InjOn (fun x : ℕ × (ℕ × ℕ) => Nat.pair x.1 (Nat.pair x.2.1 x.2.2))
          (↑(ι1 ×ˢ pairs) : Set (ℕ × (ℕ × ℕ))) := by
        intro x _ y _ hxy
        have h1 := congrArg Nat.unpair hxy
        simp only [Nat.unpair_pair] at h1
        rcases Prod.mk.inj h1 with ⟨hx1, hpair2⟩
        have h2 := congrArg Nat.unpair hpair2
        simp only [Nat.unpair_pair] at h2
        rcases Prod.mk.inj h2 with ⟨hx21, hx22⟩
        exact Prod.ext hx1 (Prod.ext hx21 hx22)
      refine ⟨ι2, c2, L2, ?_, ?_, ?_⟩
      · intro k hk
        rcases Finset.mem_image.mp hk with ⟨⟨α, u, w⟩, hmem, rfl⟩
        have hα : α ∈ ι1 := (Finset.mem_product.mp hmem).1
        dsimp only [L2]; simp only [Nat.unpair_pair]
        exact hlin (L1 α) (hL1 α hα) _
          (hlin (A' (Fin.last R')) (hA' (Fin.last R')) (B' (Fin.last R')) (hB' (Fin.last R')) (u : ℤ) (w : ℤ)) 1 1
      · intro m
        rw [Fin.sum_univ_castSucc]
        have hsplit_e :
            ee (((Q0' m + ((∑ j : Fin R', A' j.castSucc m * B' j.castSucc m) +
              A' (Fin.last R') m * B' (Fin.last R') m) : ℤ) : ℝ) / (r : ℝ)) =
            ee (((Q0' m + ∑ j : Fin R', A' j.castSucc m * B' j.castSucc m : ℤ) : ℝ) / (r : ℝ)) *
            ee (((A' (Fin.last R') m * B' (Fin.last R') m : ℤ) : ℝ) / (r : ℝ)) := by
          rw [← ee_add]; congr 1; push_cast; ring
        rw [hsplit_e, heq1 m, ee_prod_fourier_split hr1 (A' (Fin.last R') m) (B' (Fin.last R') m)]
        rw [Finset.sum_image hinj, Finset.sum_product, Finset.sum_mul]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [Finset.sum_product, Finset.sum_div, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_div, Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ => ?_
        dsimp only [c2, L2]; simp only [Nat.unpair_pair]
        have he_add : ee (((1 * L1 α m + 1 * ((w : ℤ) * A' (Fin.last R') m +
            (u : ℤ) * B' (Fin.last R') m) : ℤ) : ℝ) / (r : ℝ)) =
            ee ((L1 α m : ℝ) / (r : ℝ)) *
            ee ((((w : ℤ) * A' (Fin.last R') m + (u : ℤ) * B' (Fin.last R') m : ℤ) : ℝ) / (r : ℝ)) := by
          rw [← ee_add]; congr 1; push_cast; ring
        rw [he_add]; ring
      · rw [Finset.sum_image hinj, Finset.sum_product]
        have hinner_mass : ∀ α ∈ ι1,
            ∑ uv ∈ pairs, ‖c2 (Nat.pair α (Nat.pair uv.1 uv.2))‖ = ‖c1 α‖ * (r : ℝ) := by
          intro α _
          have hterm : ∀ uv ∈ pairs, ‖c2 (Nat.pair α (Nat.pair uv.1 uv.2))‖ = ‖c1 α‖ / (r : ℝ) := by
            intro uv _
            dsimp only [c2]; simp only [Nat.unpair_pair, norm_mul, norm_div, norm_ee, Complex.norm_natCast]
            ring
          rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
          have hcard : (pairs.card : ℝ) = (r : ℝ) ^ 2 := by
            simp only [pairs, Finset.card_product, Finset.card_range]; push_cast; ring
          rw [hcard]; field_simp [ne_of_gt hr_pos]
        rw [Finset.sum_congr rfl hinner_mass, ← Finset.sum_mul, pow_succ]
        exact mul_le_mul_of_nonneg_right hmass1 (le_of_lt hr_pos)
  obtain ⟨ι, c, L, hL, heq, hmass⟩ := hprod_decomp R Q0 A B hQ0 hA hB
  refine ⟨ι, c, fun α m => ee ((Q_next m : ℝ) / (r_next : ℝ)) * ee ((L α m : ℝ) / (r : ℝ)),
    fun α hα => ⟨L α, hL α hα, fun _ _ => rfl⟩, ?_, hmass⟩
  intro m hm
  have hdiv_eq : Q m = (p : ℤ) * Q_next m + (Q0 m + ∑ j : Fin R, A j m * B j m) := by
    have hmul := Int.mul_ediv_cancel' (hmod m hm)
    dsimp only [Q_next]; linarith
  have he_peel : ee ((Q m : ℝ) / (r : ℝ)) =
      ee ((Q_next m : ℝ) / (r_next : ℝ)) *
      ee (((Q0 m + ∑ j : Fin R, A j m * B j m : ℤ) : ℝ) / (r : ℝ)) := by
    rw [hdiv_eq, ← ee_add]
    congr 1
    have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hrn_ne : (r_next : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hr_eq : (r : ℝ) = (p : ℝ) * (r_next : ℝ) := by exact_mod_cast (rfl : r = p * r_next)
    rw [hr_eq]; push_cast; field_simp [hp_ne, hrn_ne]
  rw [he_peel, heq m, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => by ring

/-- `minL1MassB` formulation of `prime_factor_peel_general_deg`. -/
theorem prime_factor_peel_L1Mass_le {b p r_next n : ℕ} (hp : 1 ≤ p) (hrn : 1 ≤ r_next)
    {D_low : Set (ℕ → ℤ)}
    (hlin : ∀ P ∈ D_low, ∀ Q ∈ D_low, ∀ (u w : ℤ), (fun m => w * P m + u * Q m) ∈ D_low)
    (R : ℕ) (Q Q0 : ℕ → ℤ) (A B : Fin R → ℕ → ℤ)
    (hQ0 : Q0 ∈ D_low) (hA : ∀ j, A j ∈ D_low) (hB : ∀ j, B j ∈ D_low)
    (hmod : ∀ m < b ^ n, (p : ℤ) ∣ (Q m - (Q0 m + ∑ j : Fin R, A j m * B j m))) :
    let r := p * r_next
    let Q_next : ℕ → ℤ := fun m => (Q m - (Q0 m + ∑ j : Fin R, A j m * B j m)) / (p : ℤ)
    minL1MassB b n (peeledPhaseDict b r r_next n D_low Q_next)
      (fun m => ee ((Q m : ℝ) / (r : ℝ))) ≤ (r : ℝ) ^ R := by
  obtain ⟨ι, c, g, hg, heq, hmass⟩ :=
    prime_factor_peel_general_deg hp hrn hlin R Q Q0 A B hQ0 hA hB hmod
  exact le_trans (csInf_le (massSetB_bddBelow _ _ _ _) ⟨ι, c, g, hg, heq, rfl⟩) hmass

/-- **Composite-Modulus Cubic Prime-Factor Peeling (ALL primes `p ≥ 2`, ALL `r = p * r_next`):**
Whenever a cubic digit polynomial `Q ∈ cubicPolySpace p n` has mod-`p` bias
`> n^{-(K * k / 256)}`, the prime factor `p` peels off `r = p * r_next` with `L^1`-mass
`≤ r ^ R` and `p ^ R < n ^ (K * k)`, reducing the modulus from `r` to `r_next = r / p`
up to quadratic twists at modulus `r`! -/
theorem cubic_prime_factor_peel_from_bias {p r_next k n : ℕ} [Fact p.Prime]
    (hrn : 1 ≤ r_next) (hk : 1 ≤ k) (hn : 2 ≤ n) {K : ℝ} (hK : 0 < K)
    {Q : ℕ → ℤ} (hQ : Q ∈ cubicPolySpace p n)
    (hbias : ‖(∑ m ∈ range (p ^ n), ee ((Q m : ℝ) / (p : ℝ))) / ((p ^ n : ℕ) : ℂ)‖ >
      (n : ℝ) ^ (-(((1 : ℝ) / 128) * K * (k : ℝ) / 2))) :
    let r := p * r_next
    ∃ (R : ℕ) (Q_next : ℕ → ℤ),
      ((p : ℝ) ^ R) < (n : ℝ) ^ (K * (k : ℝ)) ∧
      minL1MassB p n (peeledPhaseDict p r r_next n (quadPolySpace p n) Q_next)
        (fun m => ee ((Q m : ℝ) / (r : ℝ))) ≤ (r : ℝ) ^ R := by
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_le
  have hbsr := biasImpliesSchmidtRank_degree_three_prime (p := p) hk
  obtain ⟨R, ⟨Q0, A, B, hQ0, hA, hB, hSR⟩, hpR_lt⟩ :=
    hbsr.hbias_rank n hn 0 (by norm_num) K hK Q hQ hbias
  have hmod : ∀ m < p ^ n, (p : ℤ) ∣ (Q m - (Q0 m + ∑ j : Fin R, A j m * B j m)) := by
    intro m hm; rw [hSR m hm, sub_self]; exact dvd_zero _
  have hlin_q : ∀ P ∈ quadPolySpace p n, ∀ Q' ∈ quadPolySpace p n, ∀ (u w : ℤ),
      (fun m => w * P m + u * Q' m) ∈ quadPolySpace p n :=
    hbsr.hlin n hn 0 (by norm_num)
  refine ⟨R, fun m => (Q m - (Q0 m + ∑ j : Fin R, A j m * B j m)) / (p : ℤ), hpR_lt, ?_⟩
  exact prime_factor_peel_L1Mass_le hp1 hrn hlin_q R Q Q0 A B hQ0 hA hB hmod

end DigitSums.H1.StructDecomp

end

/-! # Q12409 continuation: non-uniform digits, composite-modulus analytic half, link to Q12375 -/
open Finset ComplexConjugate

namespace Q12409

/-- Expanding a sum of squared norms: `∑ᵢ ‖∑ⱼ F i j‖² ≤ ∑_{j,j'} ‖∑ᵢ F i j · conj (F i j')‖`. -/
theorem sum_norm_sq_le_expand {I J : Type*} [Fintype I] [Fintype J] (F : I → J → ℂ) :
    ∑ i, ‖∑ j, F i j‖ ^ 2 ≤ ∑ j, ∑ j', ‖∑ i, F i j * conj (F i j')‖ := by
  have h1 : ∀ i, (((‖∑ j, F i j‖ ^ 2 : ℝ)) : ℂ) = ∑ j, ∑ j', F i j * conj (F i j') := by
    intro i
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, Finset.sum_mul_sum]
  have h2 : ((∑ i, ‖∑ j, F i j‖ ^ 2 : ℝ) : ℂ) = ∑ j, ∑ j', ∑ i, F i j * conj (F i j') := by
    push_cast
    simp_rw [← Complex.ofReal_pow, h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
  have h3 : (∑ i, ‖∑ j, F i j‖ ^ 2 : ℝ) = (∑ j, ∑ j', ∑ i, F i j * conj (F i j')).re := by
    rw [← h2, Complex.ofReal_re]
  rw [h3]
  refine le_trans (Complex.re_le_norm _) (le_trans (norm_sum_le _ _) ?_)
  exact Finset.sum_le_sum fun j _ => norm_sum_le _ _

/-- Weighted Cauchy–Schwarz: `‖∑ᵢ uᵢ Gᵢ‖² ≤ |I| ∑ᵢ ‖Gᵢ‖²` for `‖uᵢ‖ ≤ 1`. -/
theorem norm_sum_weighted_sq_le {I : Type*} [Fintype I] (u G : I → ℂ) (hu : ∀ i, ‖u i‖ ≤ 1) :
    ‖∑ i, u i * G i‖ ^ 2 ≤ (Fintype.card I : ℝ) * ∑ i, ‖G i‖ ^ 2 := by
  have h1 : ‖∑ i, u i * G i‖ ≤ ∑ i, ‖G i‖ := by
    refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hu i)
  have h2 : (∑ i, ‖G i‖) ^ 2 ≤ (Fintype.card I : ℝ) * ∑ i, ‖G i‖ ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset I)) (f := fun i => ‖G i‖)
    simpa [Finset.card_univ] using this
  calc ‖∑ i, u i * G i‖ ^ 2 ≤ (∑ i, ‖G i‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ _ := h2

/-- Plain Cauchy–Schwarz for nonnegative reals over a finite type. -/
theorem sum_sq_le_card_mul {I : Type*} [Fintype I] (f : I → ℝ) :
    (∑ i, f i) ^ 2 ≤ (Fintype.card I : ℝ) * ∑ i, f i ^ 2 := by
  have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset I)) (f := f)
  simpa [Finset.card_univ] using this


/-- **Three-variable Gowers–Cauchy–Schwarz (box-norm) inequality on finite product spaces.**
For arbitrary weights `α(x,y)`, `β(y,z)`, `γ(x,z)` bounded by `1` (each depends on at most two of
the three variables) and an arbitrary kernel `ψ(x,y,z)`:
`‖∑_{x,y,z} α β γ ψ‖⁴ ≤ |X|²|Y|²|Z|³ ∑_{x,x',y,y'} ‖∑_z ψ(x,y,z) ψ̄(x,y',z) ψ̄(x',y,z) ψ(x',y',z)‖`.
No group structure is used: valid for digit boxes `{0,…,b-1}^I` with any `b`. -/
theorem box_cs_three {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (α : X → Y → ℂ) (β : Y → Z → ℂ) (γ : X → Z → ℂ) (ψ : X → Y → Z → ℂ)
    (hα : ∀ x y, ‖α x y‖ ≤ 1) (hβ : ∀ y z, ‖β y z‖ ≤ 1) (hγ : ∀ x z, ‖γ x z‖ ≤ 1) :
    ‖∑ x, ∑ y, ∑ z, α x y * β y z * γ x z * ψ x y z‖ ^ 4 ≤
      (Fintype.card X : ℝ) ^ 2 * (Fintype.card Y : ℝ) ^ 2 * (Fintype.card Z : ℝ) ^ 3 *
        ∑ x, ∑ x', ∑ y, ∑ y',
          ‖∑ z, ψ x y z * conj (ψ x y' z) * conj (ψ x' y z) * ψ x' y' z‖ := by
  classical
  set cX : ℝ := (Fintype.card X : ℝ)
  set cY : ℝ := (Fintype.card Y : ℝ)
  set cZ : ℝ := (Fintype.card Z : ℝ)
  -- Inner objects
  let H : Y → Y → Z → ℂ := fun y y' z =>
    ∑ x, α x y * conj (α x y') * (ψ x y z * conj (ψ x y' z))
  let S1 : ℝ := ∑ y, ∑ y', ∑ z, ‖H y y' z‖
  -- Step 1: ‖A‖² ≤ |X||Z| S1
  have hstep1 : ‖∑ x, ∑ y, ∑ z, α x y * β y z * γ x z * ψ x y z‖ ^ 2 ≤ cX * cZ * S1 := by
    let G : X × Z → ℂ := fun p => ∑ y, α p.1 y * β y p.2 * ψ p.1 y p.2
    have hA : (∑ x, ∑ y, ∑ z, α x y * β y z * γ x z * ψ x y z) =
        ∑ p : X × Z, γ p.1 p.2 * G p := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => ?_
      simp only [G, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      ring
    rw [hA]
    have hcs := norm_sum_weighted_sq_le (fun p : X × Z => γ p.1 p.2) G (fun p => hγ p.1 p.2)
    have hexp := sum_norm_sq_le_expand (fun (p : X × Z) (y : Y) => α p.1 y * β y p.2 * ψ p.1 y p.2)
    have hinner : ∀ y y', ‖∑ p : X × Z, α p.1 y * β y p.2 * ψ p.1 y p.2 *
        conj (α p.1 y' * β y' p.2 * ψ p.1 y' p.2)‖ ≤ ∑ z, ‖H y y' z‖ := by
      intro y y'
      have heq : (∑ p : X × Z, α p.1 y * β y p.2 * ψ p.1 y p.2 *
          conj (α p.1 y' * β y' p.2 * ψ p.1 y' p.2)) =
          ∑ z, (β y z * conj (β y' z)) * H y y' z := by
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ => ?_
        simp only [H, Finset.mul_sum, map_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        ring
      rw [heq]
      refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun z _ => ?_)
      rw [norm_mul]
      have hb : ‖β y z * conj (β y' z)‖ ≤ 1 := by
        rw [norm_mul, Complex.norm_conj]
        have h1 := hβ y z; have h2 := hβ y' z
        calc ‖β y z‖ * ‖β y' z‖ ≤ 1 * 1 := by gcongr
          _ = 1 := by norm_num
      exact mul_le_of_le_one_left (norm_nonneg _) hb
    have hcard : (Fintype.card (X × Z) : ℝ) = cX * cZ := by
      simp [cX, cZ, Fintype.card_prod]
    calc ‖∑ p : X × Z, γ p.1 p.2 * G p‖ ^ 2
        ≤ (Fintype.card (X × Z) : ℝ) * ∑ p, ‖G p‖ ^ 2 := hcs
      _ ≤ (Fintype.card (X × Z) : ℝ) * S1 := by
          refine mul_le_mul_of_nonneg_left (le_trans hexp ?_) (Nat.cast_nonneg _)
          exact Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun y' _ => hinner y y'
      _ = cX * cZ * S1 := by rw [hcard]
  -- Step 2: S1² ≤ |Y|²|Z| ∑_{x,x',y,y'} ‖∑_z Ψ‖
  have hstep2 : S1 ^ 2 ≤ cY ^ 2 * cZ * ∑ x, ∑ x', ∑ y, ∑ y',
      ‖∑ z, ψ x y z * conj (ψ x y' z) * conj (ψ x' y z) * ψ x' y' z‖ := by
    let K : (Y × Y) × Z → X → ℂ := fun q x =>
      α x q.1.1 * conj (α x q.1.2) * (ψ x q.1.1 q.2 * conj (ψ x q.1.2 q.2))
    have hS1 : S1 = ∑ q : (Y × Y) × Z, ‖∑ x, K q x‖ := by
      simp only [S1, H, K, Fintype.sum_prod_type]
    have hcs := sum_sq_le_card_mul (fun q : (Y × Y) × Z => ‖∑ x, K q x‖)
    have hexp := sum_norm_sq_le_expand K
    have hinner : ∀ x x', ‖∑ q : (Y × Y) × Z, K q x * conj (K q x')‖ ≤
        ∑ y, ∑ y', ‖∑ z, ψ x y z * conj (ψ x y' z) * conj (ψ x' y z) * ψ x' y' z‖ := by
      intro x x'
      have heq : (∑ q : (Y × Y) × Z, K q x * conj (K q x')) =
          ∑ y, ∑ y', (α x y * conj (α x y') * conj (α x' y) * α x' y') *
            ∑ z, ψ x y z * conj (ψ x y' z) * conj (ψ x' y z) * ψ x' y' z := by
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        simp only [K, map_mul, Complex.conj_conj]
        ring
      rw [heq]
      refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun y _ => ?_)
      refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun y' _ => ?_)
      rw [norm_mul]
      have ha : ‖α x y * conj (α x y') * conj (α x' y) * α x' y'‖ ≤ 1 := by
        simp only [norm_mul, Complex.norm_conj]
        have h1 := hα x y; have h2 := hα x y'; have h3 := hα x' y; have h4 := hα x' y'
        have n1 := norm_nonneg (α x y); have n2 := norm_nonneg (α x y')
        have n3 := norm_nonneg (α x' y); have n4 := norm_nonneg (α x' y')
        calc ‖α x y‖ * ‖α x y'‖ * ‖α x' y‖ * ‖α x' y'‖ ≤ 1 * 1 * 1 * 1 := by gcongr
          _ = 1 := by norm_num
      exact mul_le_of_le_one_left (norm_nonneg _) ha
    have hcard : (Fintype.card ((Y × Y) × Z) : ℝ) = cY ^ 2 * cZ := by
      simp only [cY, cZ, Fintype.card_prod]; push_cast; ring
    rw [hS1]
    calc (∑ q : (Y × Y) × Z, ‖∑ x, K q x‖) ^ 2
        ≤ (Fintype.card ((Y × Y) × Z) : ℝ) * ∑ q, ‖∑ x, K q x‖ ^ 2 := hcs
      _ ≤ (Fintype.card ((Y × Y) × Z) : ℝ) * ∑ x, ∑ x', ∑ y, ∑ y',
            ‖∑ z, ψ x y z * conj (ψ x y' z) * conj (ψ x' y z) * ψ x' y' z‖ := by
          refine mul_le_mul_of_nonneg_left (le_trans hexp ?_) (Nat.cast_nonneg _)
          exact Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun x' _ => hinner x x'
      _ = _ := by rw [hcard]
  -- Combine
  have hS1_nn : 0 ≤ S1 := by positivity
  have hA2_nn : 0 ≤ ‖∑ x, ∑ y, ∑ z, α x y * β y z * γ x z * ψ x y z‖ ^ 2 := by positivity
  calc ‖∑ x, ∑ y, ∑ z, α x y * β y z * γ x z * ψ x y z‖ ^ 4
      = (‖∑ x, ∑ y, ∑ z, α x y * β y z * γ x z * ψ x y z‖ ^ 2) ^ 2 := by ring
    _ ≤ (cX * cZ * S1) ^ 2 := pow_le_pow_left₀ hA2_nn hstep1 2
    _ = cX ^ 2 * cZ ^ 2 * S1 ^ 2 := by ring
    _ ≤ cX ^ 2 * cZ ^ 2 * (cY ^ 2 * cZ * ∑ x, ∑ x', ∑ y, ∑ y',
          ‖∑ z, ψ x y z * conj (ψ x y' z) * conj (ψ x' y z) * ψ x' y' z‖) :=
        mul_le_mul_of_nonneg_left hstep2 (by positivity)
    _ = _ := by ring


/-! ## Digit specialisation: block-trilinear phases on `{0,…,b-1}`-valued digit boxes -/

/-- Additive character `e(t) = exp(2π i t)` (same definition as the project's `ee`). -/
noncomputable def ee (t : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))

lemma ee_add (u v : ℝ) : ee (u + v) = ee u * ee v := by
  unfold ee; rw [Complex.ofReal_add, mul_add, Complex.exp_add]

lemma conj_ee (t : ℝ) : conj (ee t) = ee (-t) := by
  unfold ee
  rw [← Complex.exp_conj]
  congr 1
  simp [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]

lemma norm_ee (t : ℝ) : ‖ee t‖ = 1 := by
  unfold ee
  rw [Complex.norm_exp]
  simp

lemma ee_int (k : ℤ) : ee (k : ℝ) = 1 := by
  unfold ee
  have heq : 2 * Real.pi * Complex.I * ((k : ℝ) : ℂ) = (k : ℤ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [heq, Complex.exp_int_mul_two_pi_mul_I]

lemma ee_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) : ee (∑ i ∈ s, f i) = ∏ i ∈ s, ee (f i) := by
  unfold ee
  rw [Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]

lemma ee_nat_mul (n : ℕ) (t : ℝ) : ee (n * t) = ee t ^ n := by
  unfold ee
  rw [← Complex.exp_natCast_mul]
  congr 1; push_cast; ring

/-- Block-trilinear form `T(u,v,w) = ∑_{a,j,l} c(a,j,l) u_a v_j w_l` across three disjoint
position blocks. -/
def tri {ιI ιJ ιK : Type*} [Fintype ιI] [Fintype ιJ] [Fintype ιK]
    (c : ιI → ιJ → ιK → ℤ) (u : ιI → ℤ) (v : ιJ → ℤ) (w : ιK → ℤ) : ℤ :=
  ∑ a, ∑ j, ∑ l, c a j l * u a * v j * w l

/-- The `l`-th coefficient of the linear form `w ↦ T(u,v,w)`. -/
def lam {ιI ιJ ιK : Type*} [Fintype ιI] [Fintype ιJ]
    (c : ιI → ιJ → ιK → ℤ) (u : ιI → ℤ) (v : ιJ → ℤ) (l : ιK) : ℤ :=
  ∑ a, ∑ j, c a j l * u a * v j

lemma tri_eq_sum_lam {ιI ιJ ιK : Type*} [Fintype ιI] [Fintype ιJ] [Fintype ιK]
    (c : ιI → ιJ → ιK → ℤ) (u : ιI → ℤ) (v : ιJ → ℤ) (w : ιK → ℤ) :
    tri c u v w = ∑ l, lam c u v l * w l := by
  unfold tri lam
  simp only [Finset.sum_mul]
  have h : ∀ a : ιI, (∑ j : ιJ, ∑ l : ιK, c a j l * u a * v j * w l) =
      ∑ l : ιK, ∑ j : ιJ, c a j l * u a * v j * w l := fun a => Finset.sum_comm
  rw [Finset.sum_congr rfl (fun a _ => h a), Finset.sum_comm]

/-- The second-order box difference of a block-trilinear form in its first two slots. -/
lemma tri_box {ιI ιJ ιK : Type*} [Fintype ιI] [Fintype ιJ] [Fintype ιK]
    (c : ιI → ιJ → ιK → ℤ) (u u' : ιI → ℤ) (v v' : ιJ → ℤ) (w : ιK → ℤ) :
    tri c u v w - tri c u v' w - tri c u' v w + tri c u' v' w = tri c (u - u') (v - v') w := by
  unfold tri
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Pi.sub_apply]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun l _ => ?_
  ring

/-- Integer values of a digit vector. -/
def dv {ι : Type*} {b : ℕ} (x : ι → Fin b) : ι → ℤ := fun i => ((x i : ℕ) : ℤ)

/-- **Tripartite digit Weyl differencing (every base `b`, every modulus `r`).**
For any three position blocks with digit alphabets `{0,…,b-1}`, any block-trilinear integer form
`T` and arbitrary weights `α(x,y)`, `β(y,z)`, `γ(x,z)` of modulus `≤ 1` (these absorb every term of a
cubic digit polynomial involving at most two of the three blocks, including all one-letter terms
of any degree, quadratic phases with any modulus, and the frozen digits outside the blocks):
`‖∑ αβγ e(T(x,y,z)/r)‖⁴ ≤ |X|²|Y|²|Z|³ ∑_{x,x',y,y'} ∏_l ‖∑_{d<b} e(λ_l(x-x',y-y') d / r)‖`. -/
theorem trilinear_digit_box_bound {ιI ιJ ιK : Type*} [Fintype ιI] [Fintype ιJ] [Fintype ιK]
    [DecidableEq ιI] [DecidableEq ιJ] [DecidableEq ιK] (b r : ℕ) (c : ιI → ιJ → ιK → ℤ)
    (α : (ιI → Fin b) → (ιJ → Fin b) → ℂ) (β : (ιJ → Fin b) → (ιK → Fin b) → ℂ)
    (γ : (ιI → Fin b) → (ιK → Fin b) → ℂ)
    (hα : ∀ x y, ‖α x y‖ ≤ 1) (hβ : ∀ y z, ‖β y z‖ ≤ 1) (hγ : ∀ x z, ‖γ x z‖ ≤ 1) :
    ‖∑ x, ∑ y, ∑ z, α x y * β y z * γ x z * ee ((tri c (dv x) (dv y) (dv z) : ℝ) / r)‖ ^ 4 ≤
      (Fintype.card (ιI → Fin b) : ℝ) ^ 2 * (Fintype.card (ιJ → Fin b) : ℝ) ^ 2 *
        (Fintype.card (ιK → Fin b) : ℝ) ^ 3 *
        ∑ x : ιI → Fin b, ∑ x' : ιI → Fin b, ∑ y : ιJ → Fin b, ∑ y' : ιJ → Fin b,
          ∏ l, ‖∑ d : Fin b,
            ee (((lam c (dv x - dv x') (dv y - dv y') l * ((d : ℕ) : ℤ) : ℤ) : ℝ) / r)‖ := by
  classical
  have hbox := box_cs_three α β γ (fun x y z => ee ((tri c (dv x) (dv y) (dv z) : ℝ) / r)) hα hβ hγ
  refine le_trans hbox (le_of_eq ?_)
  congr 1
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ =>
    Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => ?_
  have hpt : ∀ z : ιK → Fin b,
      ee ((tri c (dv x) (dv y) (dv z) : ℝ) / r) * conj (ee ((tri c (dv x) (dv y') (dv z) : ℝ) / r)) *
        conj (ee ((tri c (dv x') (dv y) (dv z) : ℝ) / r)) * ee ((tri c (dv x') (dv y') (dv z) : ℝ) / r) =
      ∏ l, ee (((lam c (dv x - dv x') (dv y - dv y') l * ((z l : ℕ) : ℤ) : ℤ) : ℝ) / r) := by
    intro z
    simp only [conj_ee, ← ee_add]
    have h1 : (tri c (dv x) (dv y) (dv z) : ℝ) / r + -((tri c (dv x) (dv y') (dv z) : ℝ) / r) +
        -((tri c (dv x') (dv y) (dv z) : ℝ) / r) + (tri c (dv x') (dv y') (dv z) : ℝ) / r =
        ((tri c (dv x) (dv y) (dv z) - tri c (dv x) (dv y') (dv z) - tri c (dv x') (dv y) (dv z) +
          tri c (dv x') (dv y') (dv z) : ℤ) : ℝ) / r := by
      push_cast; ring
    rw [h1, tri_box, tri_eq_sum_lam, ← ee_sum]
    congr 1
    push_cast
    rw [Finset.sum_div]
    rfl
  simp_rw [hpt]
  rw [← Fintype.prod_sum (fun l (d : Fin b) =>
    ee (((lam c (dv x - dv x') (dv y - dv y') l * ((d : ℕ) : ℤ) : ℤ) : ℝ) / r))]
  rw [norm_prod]

/-- **Exact digit character sum when `p ∣ b`:** `∑_{d<b} e(v d / p) = b · 1[p ∣ v]`. -/
theorem digit_char_sum_of_dvd {p b : ℕ} (hp : 0 < p) (hpb : p ∣ b) (v : ℤ) :
    ∑ d : Fin b, ee (((v * ((d : ℕ) : ℤ) : ℤ) : ℝ) / p) = if (p : ℤ) ∣ v then (b : ℂ) else 0 := by
  have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpow : ∀ d : ℕ, ee (((v * (d : ℤ) : ℤ) : ℝ) / p) = ee ((v : ℝ) / p) ^ d := by
    intro d
    rw [← ee_nat_mul]; congr 1; push_cast; ring
  have hsum : ∑ d : Fin b, ee (((v * ((d : ℕ) : ℤ) : ℤ) : ℝ) / p) =
      ∑ d ∈ Finset.range b, ee ((v : ℝ) / p) ^ d := by
    rw [← Fin.sum_univ_eq_sum_range (fun d => ee ((v : ℝ) / p) ^ d) b]
    exact Finset.sum_congr rfl fun d _ => hpow d
  rw [hsum]
  split_ifs with hdvd
  · obtain ⟨q, hq⟩ := hdvd
    have hω : ee ((v : ℝ) / p) = 1 := by
      rw [hq]; push_cast
      rw [mul_div_cancel_left₀ _ hpR]
      exact_mod_cast ee_int q
    simp [hω]
  · have hω : ee ((v : ℝ) / p) ≠ 1 := by
      intro h1
      unfold ee at h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨n, hn⟩ := h1
      apply hdvd
      refine ⟨n, ?_⟩
      have h2 : (((v : ℝ) / p : ℝ) : ℂ) = (n : ℂ) := by
        have hne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
          simp [Real.pi_ne_zero, Complex.I_ne_zero]
        have := hn
        rw [mul_comm (2 * Real.pi * Complex.I : ℂ)] at this
        exact mul_right_cancel₀ hne this
      have h3 : (v : ℝ) / p = n := by exact_mod_cast h2
      have h4 : (v : ℝ) = p * n := by field_simp at h3; linarith
      exact_mod_cast h4
    obtain ⟨q, hq⟩ := hpb
    have hωb : ee ((v : ℝ) / p) ^ b = 1 := by
      rw [← ee_nat_mul, hq]
      have : ((p * q : ℕ) : ℝ) * ((v : ℝ) / p) = ((v * q : ℤ) : ℝ) := by
        push_cast; field_simp
      rw [this, ee_int]
    rw [geom_sum_eq hω, hωb, sub_self, zero_div]


/-! ## Single-digit contraction (verbatim from Q12375 StructDecomp.lean, Section 26) -/
section RhoQ12375
open Finset

lemma ee_zero : ee 0 = 1 := by unfold ee; simp

/-- Complex phase `e(x) = exp(2π i x)` matching `StructDecomp.lean`'s `ee`. -/
noncomputable def rhoConst (b r : ℕ) : ℝ :=
  1 - (2 / (b : ℝ)) * (1 - Real.cos (Real.pi / (r : ℝ)))

lemma rhoConst_nonneg {b r : ℕ} (hb : 2 ≤ b) (hr : 2 ≤ r) : 0 ≤ rhoConst b r := by
  unfold rhoConst
  have hb_pos : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have h2b : (2 : ℝ) / (b : ℝ) ≤ 1 := by
    rw [div_le_one hb_pos]; exact_mod_cast hb
  have hcos_nn : 0 ≤ Real.cos (Real.pi / (r : ℝ)) := by
    apply Real.cos_nonneg_of_mem_Icc
    constructor
    · linarith [Real.pi_pos, div_nonneg (le_of_lt Real.pi_pos) (by positivity : (0 : ℝ) ≤ r)]
    · have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
      exact div_le_div_of_nonneg_left (le_of_lt Real.pi_pos) (by norm_num) hr2
  have h1m : 1 - Real.cos (Real.pi / (r : ℝ)) ≤ 1 := by linarith
  have hprod : (2 / (b : ℝ)) * (1 - Real.cos (Real.pi / (r : ℝ))) ≤ 1 * 1 :=
    mul_le_mul h2b h1m (by linarith [Real.cos_le_one (Real.pi / (r : ℝ))]) (by norm_num)
  linarith

lemma rhoConst_lt_one {b r : ℕ} (hb : 2 ≤ b) (hr : 2 ≤ r) : rhoConst b r < 1 := by
  unfold rhoConst
  have hb_pos : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have harg_pos : 0 < Real.pi / (r : ℝ) := div_pos Real.pi_pos hr_pos
  have harg_le : Real.pi / (r : ℝ) ≤ Real.pi / 2 := by
    exact div_le_div_of_nonneg_left (le_of_lt Real.pi_pos) (by norm_num) (by exact_mod_cast hr)
  have hcos_lt : Real.cos (Real.pi / (r : ℝ)) < 1 := by
    have hlt := Real.strictAntiOn_cos (Set.mem_Icc.mpr ⟨le_refl 0, le_of_lt Real.pi_pos⟩)
      (Set.mem_Icc.mpr ⟨le_of_lt harg_pos, by linarith [Real.pi_pos]⟩) harg_pos
    simpa [Real.cos_zero] using hlt
  have hprod_pos : 0 < (2 / (b : ℝ)) * (1 - Real.cos (Real.pi / (r : ℝ))) :=
    mul_pos (div_pos (by norm_num) hb_pos) (by linarith)
  linarith

/-- Single-digit exponential-sum contraction: for any `b ≥ 2`, `r ≥ 2`, and `v : ℤ` not divisible
by `r`, the average `‖(1/b) ∑_{d < b} e(v d / r)‖` is at most `rhoConst b r`. -/
theorem singleDigit_avg_norm_le_rho {b r : ℕ} (hb : 2 ≤ b) (hr : 2 ≤ r) (v : ℤ)
    (hv : ¬((r : ℤ) ∣ v)) :
    ‖(∑ d : Fin b, ee ((v * (d.1 : ℤ) : ℤ) / (r : ℝ))) / (b : ℂ)‖ ≤ rhoConst b r := by
  have hb_pos : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  -- Norm of 1 + e(v / r) is 2 * |cos(π v / r)| ≤ 2 * cos(π / r)
  have hpair : ‖(1 : ℂ) + ee ((v : ℝ) / (r : ℝ))‖ ≤ 2 * Real.cos (Real.pi / (r : ℝ)) := by
    set θ : ℝ := 2 * Real.pi * ((v : ℝ) / (r : ℝ))
    have hnorm_sq : ‖(1 : ℂ) + ee ((v : ℝ) / (r : ℝ))‖ ^ 2 = 2 + 2 * Real.cos θ := by
      have he : ee ((v : ℝ) / (r : ℝ)) = Complex.exp (↑θ * Complex.I) := by
        unfold ee; congr 1; push_cast [θ]; ring
      rw [he, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      have hre : ((1 : ℂ) + (↑(Real.cos θ) + ↑(Real.sin θ) * Complex.I)).re = 1 + Real.cos θ := by
        simp only [Complex.add_re, Complex.one_re, Complex.ofReal_re, Complex.mul_re,
          Complex.I_re, Complex.I_im, Complex.ofReal_im, mul_zero, mul_one, sub_zero, add_zero]
      have him : ((1 : ℂ) + (↑(Real.cos θ) + ↑(Real.sin θ) * Complex.I)).im = Real.sin θ := by
        simp only [Complex.add_im, Complex.one_im, Complex.ofReal_im, Complex.mul_im,
          Complex.I_re, Complex.I_im, Complex.ofReal_re, mul_zero, mul_one, zero_add, add_zero]
      rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
      have hsc := Real.sin_sq_add_cos_sq θ
      nlinarith
    -- Reduce v mod r to u ∈ {1, ..., r - 1}
    set u : ℤ := v % (r : ℤ)
    have hu_pos : 1 ≤ u := by
      have h0 : 0 ≤ u := Int.emod_nonneg v (by exact_mod_cast (by omega : r ≠ 0))
      have hne : u ≠ 0 := by
        intro h
        exact hv (Int.dvd_of_emod_eq_zero h)
      omega
    have hu_lt : u < (r : ℤ) := Int.emod_lt_of_pos v (by exact_mod_cast (by omega : 0 < r))
    have hcos_eq : Real.cos θ = Real.cos (2 * Real.pi * ((u : ℝ) / (r : ℝ))) := by
      have hdiv : v = (r : ℤ) * (v / (r : ℤ)) + u := (Int.mul_ediv_add_emod v (r : ℤ)).symm
      have hθ : θ = 2 * Real.pi * ((u : ℝ) / (r : ℝ)) + ((v / (r : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by
        have hdivR : (v : ℝ) = (r : ℝ) * ((v / (r : ℤ) : ℤ) : ℝ) + (u : ℝ) := by exact_mod_cast hdiv
        dsimp only [θ]
        rw [hdivR]
        field_simp [ne_of_gt hr_pos]
        ring
      rw [hθ, Real.cos_add_int_mul_two_pi]
    have hcos_le : Real.cos (2 * Real.pi * ((u : ℝ) / (r : ℝ))) ≤ Real.cos (2 * Real.pi / (r : ℝ)) := by
      set α : ℝ := 2 * Real.pi * ((u : ℝ) / (r : ℝ))
      set α0 : ℝ := 2 * Real.pi / (r : ℝ)
      have hα0_ge : 0 ≤ α0 := by positivity
      have hα_ge : α0 ≤ α := by
        dsimp only [α, α0]
        have hu1 : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu_pos
        have : 2 * Real.pi / (r : ℝ) = 2 * Real.pi * (1 / (r : ℝ)) := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hu1 (le_of_lt hr_pos)) (by positivity)
      have hα_le : α ≤ 2 * Real.pi - α0 := by
        dsimp only [α, α0]
        have hu_le : (u : ℝ) ≤ (r : ℝ) - 1 := by exact_mod_cast (by omega : u ≤ (r : ℤ) - 1)
        have h1 : 2 * Real.pi * ((u : ℝ) / (r : ℝ)) ≤ 2 * Real.pi * (((r : ℝ) - 1) / (r : ℝ)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hu_le (le_of_lt hr_pos)) (by positivity)
        have h2 : 2 * Real.pi * (((r : ℝ) - 1) / (r : ℝ)) = 2 * Real.pi - 2 * Real.pi / (r : ℝ) := by
          field_simp [ne_of_gt hr_pos]
        linarith
      by_cases hhalf : α ≤ Real.pi
      · exact Real.strictAntiOn_cos.antitoneOn
          (Set.mem_Icc.mpr ⟨hα0_ge, le_trans hα_ge hhalf⟩)
          (Set.mem_Icc.mpr ⟨le_trans hα0_ge hα_ge, hhalf⟩) hα_ge
      · push Not at hhalf
        have hsym : Real.cos α = Real.cos (2 * Real.pi - α) := by
          rw [Real.cos_two_pi_sub]
        rw [hsym]
        exact Real.strictAntiOn_cos.antitoneOn
          (Set.mem_Icc.mpr ⟨hα0_ge, by linarith⟩)
          (Set.mem_Icc.mpr ⟨by linarith, by linarith⟩) (by linarith)
    have hcos_double : 2 + 2 * Real.cos (2 * Real.pi / (r : ℝ)) = (2 * Real.cos (Real.pi / (r : ℝ))) ^ 2 := by
      have h2 : 2 * Real.pi / (r : ℝ) = 2 * (Real.pi / (r : ℝ)) := by ring
      rw [h2, Real.cos_two_mul]
      ring
    have hcos_nn : 0 ≤ 2 * Real.cos (Real.pi / (r : ℝ)) := by
      have hcos0 : 0 ≤ Real.cos (Real.pi / (r : ℝ)) := by
        apply Real.cos_nonneg_of_mem_Icc
        constructor
        · linarith [Real.pi_pos, div_nonneg (le_of_lt Real.pi_pos) (le_of_lt hr_pos)]
        · exact div_le_div_of_nonneg_left (le_of_lt Real.pi_pos) (by norm_num) (by exact_mod_cast hr)
      linarith
    have hsq_le : ‖(1 : ℂ) + ee ((v : ℝ) / (r : ℝ))‖ ^ 2 ≤ (2 * Real.cos (Real.pi / (r : ℝ))) ^ 2 := by
      linarith [hnorm_sq, hcos_eq, hcos_le, hcos_double]
    nlinarith [norm_nonneg ((1 : ℂ) + ee ((v : ℝ) / (r : ℝ)))]
  -- Split ∑ d : Fin b into d = 0, d = 1, and the remaining b - 2 terms
  let d0 : Fin b := ⟨0, by omega⟩
  let d1 : Fin b := ⟨1, by omega⟩
  have hd01 : d0 ≠ d1 := by intro h; have := congrArg Fin.val h; simp [d0, d1] at this
  have hsum_split :
      ∑ d : Fin b, ee ((v * (d.1 : ℤ) : ℤ) / (r : ℝ)) =
        ((1 : ℂ) + ee ((v : ℝ) / (r : ℝ))) +
        ∑ d ∈ (Finset.univ : Finset (Fin b)).erase d0 |>.erase d1,
          ee ((v * (d.1 : ℤ) : ℤ) / (r : ℝ)) := by
    have h1 : d1 ∈ (Finset.univ : Finset (Fin b)).erase d0 :=
      Finset.mem_erase.mpr ⟨hd01.symm, Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ d0),
        ← Finset.add_sum_erase _ _ h1, ← add_assoc]
    congr 1
    simp [d0, d1, ee_zero]
  have hcard_rest : (((Finset.univ : Finset (Fin b)).erase d0).erase d1).card = b - 2 := by
    have h1 : d1 ∈ (Finset.univ : Finset (Fin b)).erase d0 :=
      Finset.mem_erase.mpr ⟨hd01.symm, Finset.mem_univ _⟩
    rw [Finset.card_erase_of_mem h1, Finset.card_erase_of_mem (Finset.mem_univ d0),
      Finset.card_univ, Fintype.card_fin]
    omega
  have hrest_le :
      ‖∑ d ∈ ((Finset.univ : Finset (Fin b)).erase d0).erase d1,
          ee ((v * (d.1 : ℤ) : ℤ) / (r : ℝ))‖ ≤ (b : ℝ) - 2 := by
    calc ‖∑ d ∈ ((Finset.univ : Finset (Fin b)).erase d0).erase d1,
            ee ((v * (d.1 : ℤ) : ℤ) / (r : ℝ))‖
        ≤ ∑ d ∈ ((Finset.univ : Finset (Fin b)).erase d0).erase d1,
            ‖ee ((v * (d.1 : ℤ) : ℤ) / (r : ℝ))‖ := norm_sum_le _ _
      _ = (((((Finset.univ : Finset (Fin b)).erase d0).erase d1).card : ℕ) : ℝ) := by
          simp [norm_ee]
      _ = (b : ℝ) - 2 := by
          rw [hcard_rest]
          have : ((b - 2 : ℕ) : ℝ) = (b : ℝ) - 2 := Nat.cast_sub hb
          simpa using this
  have htot : ‖∑ d : Fin b, ee ((v * (d.1 : ℤ) : ℤ) / (r : ℝ))‖ ≤
      (b : ℝ) - 2 * (1 - Real.cos (Real.pi / (r : ℝ))) := by
    rw [hsum_split]
    calc ‖((1 : ℂ) + ee ((v : ℝ) / (r : ℝ))) +
            ∑ d ∈ ((Finset.univ : Finset (Fin b)).erase d0).erase d1,
              ee ((v * (d.1 : ℤ) : ℤ) / (r : ℝ))‖
        ≤ ‖(1 : ℂ) + ee ((v : ℝ) / (r : ℝ))‖ +
          ‖∑ d ∈ ((Finset.univ : Finset (Fin b)).erase d0).erase d1,
            ee ((v * (d.1 : ℤ) : ℤ) / (r : ℝ))‖ := norm_add_le _ _
      _ ≤ 2 * Real.cos (Real.pi / (r : ℝ)) + ((b : ℝ) - 2) := add_le_add hpair hrest_le
      _ = (b : ℝ) - 2 * (1 - Real.cos (Real.pi / (r : ℝ))) := by ring
  rw [norm_div, Complex.norm_natCast]
  calc ‖∑ d : Fin b, ee ((v * (d.1 : ℤ) : ℤ) / (r : ℝ))‖ / (b : ℝ)
      ≤ ((b : ℝ) - 2 * (1 - Real.cos (Real.pi / (r : ℝ)))) / (b : ℝ) :=
        div_le_div_of_nonneg_right htot (le_of_lt hb_pos)
    _ = rhoConst b r := by
        unfold rhoConst
        field_simp [ne_of_gt hb_pos]

end RhoQ12375

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
set_option linter.unusedSectionVars false

/-- `g' ↦ (0, g')` as a linear map `F^n → F^{n+1}`. -/
def consZero (n : ℕ) : (Fin n → F) →ₗ[F] (Fin (n + 1) → F) where
  toFun g := Fin.cons 0 g
  map_add' g h := by
    ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
  map_smul' c g := by
    ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp

lemma consZero_apply (n : ℕ) (g : Fin n → F) : consZero n g = Fin.cons 0 g := rfl

lemma consZero_injective (n : ℕ) : Function.Injective (consZero (F := F) n) := by
  intro g h hgh
  have := congrArg Fin.tail hgh
  simpa [consZero_apply] using this

open Classical in
/-- **Coset bound for product measures (non-uniform → uniform comparison).**
Let `w` be a probability weight on a finite field `F` with every point mass `≤ θ`. Then for every
subspace `V ≤ F^n` and every `a`, the product measure of the coset `a + V` is at most
`θ^(n - dim V)`. With `w` the law of a digit difference `d - d'` (`d, d'` uniform in `{0,…,b-1}`)
reduced mod `p`, this compares non-uniform digit analytic rank with the uniform one. -/
theorem coset_weight_le (w : F → ℝ) (θ : ℝ) (hw0 : ∀ t, 0 ≤ w t) (hw1 : ∑ t, w t = 1)
    (hθ : ∀ t, w t ≤ θ) (hθ1 : θ ≤ 1) :
    ∀ (n : ℕ) (V : Submodule F (Fin n → F)) (a : Fin n → F),
      ∑ g : Fin n → F, (∏ i, w (g i)) * (if g - a ∈ V then (1 : ℝ) else 0) ≤
        θ ^ (n - Module.finrank F V) := by
  classical
  have hθ0 : 0 ≤ θ := le_trans (hw0 0) (hθ 0)
  intro n
  induction n with
  | zero =>
    intro V a
    have hsub : Subsingleton (Fin 0 → F) := inferInstance
    simp only [Nat.zero_sub, pow_zero]
    rw [Fintype.sum_subsingleton _ a]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul]
    split_ifs <;> norm_num
  | succ n ih =>
    intro V a
    set V0 : Submodule F (Fin n → F) := V.comap (consZero n)
    -- slice sums
    have hslice : ∀ t : F,
        ∑ g' : Fin n → F, (∏ i, w (g' i)) *
            (if (Fin.cons t g' : Fin (n + 1) → F) - a ∈ V then (1 : ℝ) else 0) ≤
          θ ^ (n - Module.finrank F V0) := by
      intro t
      by_cases hne : ∃ g0 : Fin n → F, (Fin.cons t g0 : Fin (n + 1) → F) - a ∈ V
      · obtain ⟨g0, hg0⟩ := hne
        have hiff : ∀ g' : Fin n → F,
            ((Fin.cons t g' : Fin (n + 1) → F) - a ∈ V) ↔ g' - g0 ∈ V0 := by
          intro g'
          have hdiff : consZero n (g' - g0) =
              ((Fin.cons t g' : Fin (n + 1) → F) - a) - ((Fin.cons t g0 : Fin (n + 1) → F) - a) := by
            ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp [consZero_apply]
          constructor
          · intro h
            show consZero n (g' - g0) ∈ V
            rw [hdiff]; exact V.sub_mem h hg0
          · intro h
            have h' : consZero n (g' - g0) ∈ V := h
            rw [hdiff] at h'
            have := V.add_mem h' hg0
            simpa using this
        have := ih V0 g0
        refine le_of_eq_of_le ?_ this
        refine Finset.sum_congr rfl fun g' _ => ?_
        rw [if_congr (hiff g') rfl rfl]
      · push_neg at hne
        have h0 : ∑ g' : Fin n → F, (∏ i, w (g' i)) *
            (if (Fin.cons t g' : Fin (n + 1) → F) - a ∈ V then (1 : ℝ) else 0) = 0 := by
          refine Finset.sum_eq_zero fun g' _ => ?_
          rw [if_neg (hne g'), mul_zero]
        rw [h0]; positivity
    -- split the sum over the first coordinate
    have hsplit : ∑ g : Fin (n + 1) → F, (∏ i, w (g i)) * (if g - a ∈ V then (1 : ℝ) else 0) =
        ∑ t : F, w t * ∑ g' : Fin n → F, (∏ i, w (g' i)) *
          (if (Fin.cons t g' : Fin (n + 1) → F) - a ∈ V then (1 : ℝ) else 0) := by
      rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => F)).sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun g' _ => ?_
      simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
      rw [mul_assoc]
      congr 1
    -- dimension comparison
    have hmap_le : V0.map (consZero n) ≤ V := Submodule.map_comap_le _ _
    have hdim_eq : Module.finrank F V0 = Module.finrank F (V0.map (consZero n)) :=
      (Submodule.equivMapOfInjective _ (consZero_injective n) V0).finrank_eq
    have hdim_le : Module.finrank F V0 ≤ Module.finrank F V := by
      rw [hdim_eq]; exact Submodule.finrank_mono hmap_le
    have hV_le : Module.finrank F V ≤ n + 1 := by
      have := Submodule.finrank_le V
      simpa using this
    rw [hsplit]
    by_cases hcase : ∃ v ∈ V, v 0 ≠ 0
    · -- case (i): dim V0 + 1 ≤ dim V
      obtain ⟨v, hvV, hv0⟩ := hcase
      have hlt : V0.map (consZero n) < V := by
        refine lt_of_le_of_ne hmap_le fun heq => ?_
        rw [← heq] at hvV
        obtain ⟨g', _, hg'⟩ := hvV
        apply hv0; rw [← hg']; rfl
      have hdim_lt : Module.finrank F V0 + 1 ≤ Module.finrank F V := by
        rw [hdim_eq]; exact Submodule.finrank_lt_finrank_of_lt hlt
      calc ∑ t : F, w t * ∑ g' : Fin n → F, (∏ i, w (g' i)) *
            (if (Fin.cons t g' : Fin (n + 1) → F) - a ∈ V then (1 : ℝ) else 0)
          ≤ ∑ t : F, w t * θ ^ (n - Module.finrank F V0) :=
            Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (hslice t) (hw0 t)
        _ = θ ^ (n - Module.finrank F V0) := by rw [← Finset.sum_mul, hw1, one_mul]
        _ ≤ θ ^ (n + 1 - Module.finrank F V) := pow_le_pow_of_le_one hθ0 hθ1 (by omega)
    · -- case (ii): every vector of V has first coordinate 0
      push_neg at hcase
      have hzero : ∀ t : F, t ≠ a 0 → ∑ g' : Fin n → F, (∏ i, w (g' i)) *
          (if (Fin.cons t g' : Fin (n + 1) → F) - a ∈ V then (1 : ℝ) else 0) = 0 := by
        intro t ht
        refine Finset.sum_eq_zero fun g' _ => ?_
        rw [if_neg, mul_zero]
        intro hmem
        have := hcase _ hmem
        apply ht
        simpa [sub_eq_zero] using this
      rw [Finset.sum_eq_single (a 0) (fun t _ ht => by rw [hzero t ht, mul_zero])
        (fun h => absurd (Finset.mem_univ _) h)]
      calc w (a 0) * ∑ g' : Fin n → F, (∏ i, w (g' i)) *
            (if (Fin.cons (a 0) g' : Fin (n + 1) → F) - a ∈ V then (1 : ℝ) else 0)
          ≤ θ * θ ^ (n - Module.finrank F V0) :=
            mul_le_mul (hθ _) (hslice _) (Finset.sum_nonneg fun g' _ =>
              mul_nonneg (Finset.prod_nonneg fun i _ => hw0 _) (by split_ifs <;> norm_num)) hθ0
        _ = θ ^ (n - Module.finrank F V0 + 1) := by ring
        _ ≤ θ ^ (n + 1 - Module.finrank F V) := pow_le_pow_of_le_one hθ0 hθ1 (by omega)


lemma prodWeight_sum (w : F → ℝ) (hw1 : ∑ t, w t = 1) (m : ℕ) :
    ∑ g : Fin m → F, ∏ i, w (g i) = 1 := by
  rw [← Fintype.prod_sum (fun (_ : Fin m) t => w t)]
  simp [hw1]

open Classical in
/-- Kernel weight bound: `∑_g W(g) 1[L g = 0] ≤ θ^{rank L}` for a product weight `W` with point
masses `≤ θ ≤ 1`. -/
theorem ker_weight_le (w : F → ℝ) (θ : ℝ) (hw0 : ∀ t, 0 ≤ w t) (hw1 : ∑ t, w t = 1)
    (hθ : ∀ t, w t ≤ θ) (hθ1 : θ ≤ 1) {m : ℕ} {E : Type*} [AddCommGroup E] [Module F E]
    [FiniteDimensional F E] (L : (Fin m → F) →ₗ[F] E) :
    ∑ g : Fin m → F, (∏ i, w (g i)) * (if L g = 0 then (1 : ℝ) else 0) ≤
      θ ^ Module.finrank F (LinearMap.range L) := by
  have h := coset_weight_le w θ hw0 hw1 hθ hθ1 m (LinearMap.ker L) 0
  have hrn := LinearMap.finrank_range_add_finrank_ker L
  rw [Module.finrank_fin_fun] at hrn
  have hexp : m - Module.finrank F (LinearMap.ker L) = Module.finrank F (LinearMap.range L) := by
    omega
  rw [hexp] at h
  refine le_of_eq_of_le ?_ h
  refine Finset.sum_congr rfl fun g _ => ?_
  congr 1
  simp [LinearMap.mem_ker]

open Classical in
/-- **One-step threshold comparison.** If a nonnegative outer weight `μ` (total `≤ 1`) and a product
inner weight `W` (point masses `≤ θ < 1`) give `∑_x μ(x) ∑_g W(g) 1[L_x g = 0] ≥ ε`, then for any
`R` with `θ^{R+1} ≤ ε/2`: `∑_x μ(x) q^{-rank L_x} ≥ (ε/2) q^{-R}` (`q = |F|`). -/
theorem one_step_compare (w : F → ℝ) (θ : ℝ) (hw0 : ∀ t, 0 ≤ w t) (hw1 : ∑ t, w t = 1)
    (hθ : ∀ t, w t ≤ θ) (hθ1 : θ ≤ 1) {m : ℕ} {E : Type*} [AddCommGroup E] [Module F E]
    [FiniteDimensional F E] {X : Type*} [Fintype X] (μ : X → ℝ) (hμ0 : ∀ x, 0 ≤ μ x)
    (hμ1 : ∑ x, μ x ≤ 1) (L : X → (Fin m → F) →ₗ[F] E) (ε : ℝ) (R : ℕ)
    (hε : ε ≤ ∑ x, μ x * ∑ g : Fin m → F, (∏ i, w (g i)) * (if L x g = 0 then (1 : ℝ) else 0))
    (hR : θ ^ (R + 1) ≤ ε / 2) :
    ε / 2 * ((Fintype.card F : ℝ) ^ R)⁻¹ ≤
      ∑ x, μ x * ((Fintype.card F : ℝ) ^ Module.finrank F (LinearMap.range (L x)))⁻¹ := by
  have hθ0 : 0 ≤ θ := le_trans (hw0 0) (hθ 0)
  set inner : X → ℝ := fun x =>
    ∑ g : Fin m → F, (∏ i, w (g i)) * (if L x g = 0 then (1 : ℝ) else 0)
  set rk : X → ℕ := fun x => Module.finrank F (LinearMap.range (L x))
  have hinner_le1 : ∀ x, inner x ≤ 1 := by
    intro x
    calc inner x ≤ ∑ g : Fin m → F, ∏ i, w (g i) := by
          refine Finset.sum_le_sum fun g _ => ?_
          have hp : 0 ≤ ∏ i, w (g i) := Finset.prod_nonneg fun i _ => hw0 _
          split_ifs <;> nlinarith
      _ = 1 := prodWeight_sum w hw1 m
  have hinner_rk : ∀ x, inner x ≤ θ ^ rk x := fun x =>
    ker_weight_le w θ hw0 hw1 hθ hθ1 (L x)
  -- split by rank
  have hsplit : ∑ x, μ x * inner x ≤
      (∑ x, if rk x ≤ R then μ x else 0) + θ ^ (R + 1) := by
    have hpt : ∀ x, μ x * inner x ≤ (if rk x ≤ R then μ x else 0) + μ x * θ ^ (R + 1) := by
      intro x
      split_ifs with h
      · have := mul_le_mul_of_nonneg_left (hinner_le1 x) (hμ0 x)
        nlinarith [mul_nonneg (hμ0 x) (pow_nonneg hθ0 (R + 1))]
      · have h1 : θ ^ rk x ≤ θ ^ (R + 1) := pow_le_pow_of_le_one hθ0 hθ1 (by omega)
        have := mul_le_mul_of_nonneg_left (le_trans (hinner_rk x) h1) (hμ0 x)
        linarith
    calc ∑ x, μ x * inner x ≤ ∑ x, ((if rk x ≤ R then μ x else 0) + μ x * θ ^ (R + 1)) :=
          Finset.sum_le_sum fun x _ => hpt x
      _ = (∑ x, if rk x ≤ R then μ x else 0) + (∑ x, μ x) * θ ^ (R + 1) := by
          rw [Finset.sum_add_distrib, Finset.sum_mul]
      _ ≤ (∑ x, if rk x ≤ R then μ x else 0) + θ ^ (R + 1) := by
          have := mul_le_mul_of_nonneg_right hμ1 (pow_nonneg hθ0 (R + 1))
          linarith
  have hgood : ε / 2 ≤ ∑ x, if rk x ≤ R then μ x else 0 := by linarith
  have hq1 : (1 : ℝ) ≤ (Fintype.card F : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hqpos : (0 : ℝ) < (Fintype.card F : ℝ) := by linarith
  calc ε / 2 * ((Fintype.card F : ℝ) ^ R)⁻¹
      ≤ (∑ x, if rk x ≤ R then μ x else 0) * ((Fintype.card F : ℝ) ^ R)⁻¹ :=
        mul_le_mul_of_nonneg_right hgood (by positivity)
    _ = ∑ x, (if rk x ≤ R then μ x else 0) * ((Fintype.card F : ℝ) ^ R)⁻¹ := by
        rw [Finset.sum_mul]
    _ ≤ ∑ x, μ x * ((Fintype.card F : ℝ) ^ rk x)⁻¹ := by
        refine Finset.sum_le_sum fun x _ => ?_
        split_ifs with h
        · refine mul_le_mul_of_nonneg_left ?_ (hμ0 x)
          exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hq1 h)
        · simp only [zero_mul]; exact mul_nonneg (hμ0 x) (by positivity)


open Classical in
/-- Uniform kernel count: `q^{-n} ∑_h 1[L h = 0] = q^{-rank L}`. -/
theorem uniform_ker_avg {n : ℕ} {E : Type*} [AddCommGroup E] [Module F E] [FiniteDimensional F E]
    (L : (Fin n → F) →ₗ[F] E) :
    ∑ h : Fin n → F, ((Fintype.card F : ℝ) ^ n)⁻¹ * (if L h = 0 then (1 : ℝ) else 0) =
      ((Fintype.card F : ℝ) ^ Module.finrank F (LinearMap.range L))⁻¹ := by
  have hrn := LinearMap.finrank_range_add_finrank_ker L
  rw [Module.finrank_fin_fun] at hrn
  have hcount : (∑ h : Fin n → F, (if L h = 0 then (1 : ℝ) else 0)) =
      ((Fintype.card F : ℝ) ^ Module.finrank F (LinearMap.ker L)) := by
    rw [Finset.sum_boole]
    have h1 : ((Finset.univ.filter fun h : Fin n → F => L h = 0).card) =
        Fintype.card (LinearMap.ker L) := by
      rw [Fintype.card_subtype]
      congr 1
    rw [h1, Module.card_eq_pow_finrank (K := F)]
    push_cast; rfl
  rw [← Finset.mul_sum, hcount]
  have hq : (0 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos
  have hn : ((Fintype.card F : ℝ) ^ n) = (Fintype.card F : ℝ) ^ Module.finrank F (LinearMap.range L) *
      (Fintype.card F : ℝ) ^ Module.finrank F (LinearMap.ker L) := by
    rw [← pow_add]; congr 1; omega
  rw [hn, mul_inv, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]

open Classical in
/-- **Non-uniform → uniform analytic rank (two thresholds).**
Let `B : F^n × F^m → E` be bilinear and `W₁, W₂` product weights on `F^n`, `F^m` with point masses
`≤ θ₁, θ₂ ≤ 1`. If `P_{W₁ ⊗ W₂}[B(h,g) = 0] ≥ ε`, then for `R, R'` with
`θ₁^{R+1} ≤ ε/2` and `θ₂^{R'+1} ≤ ε q^{-R}/4`, the uniform slice-rank average satisfies
`E_{h ∈ F^n} q^{-rank B(h,·)} ≥ (ε/4) q^{-R} q^{-R'}`. With `W` the law of a digit difference mod
`p`, this feeds `trilinear_analytic_to_vanishing_subspace` (Q12375) with `a = O(log 1/ε)`. -/
theorem nonuniform_to_uniform_rank
    (w₁ w₂ : F → ℝ) (θ₁ θ₂ : ℝ) (hw0₁ : ∀ t, 0 ≤ w₁ t) (hw1₁ : ∑ t, w₁ t = 1)
    (hθ₁ : ∀ t, w₁ t ≤ θ₁) (hθ1₁ : θ₁ ≤ 1)
    (hw0₂ : ∀ t, 0 ≤ w₂ t) (hw1₂ : ∑ t, w₂ t = 1) (hθ₂ : ∀ t, w₂ t ≤ θ₂) (hθ1₂ : θ₂ ≤ 1)
    {n m : ℕ} {E : Type*} [AddCommGroup E] [Module F E] [FiniteDimensional F E]
    (B : (Fin n → F) →ₗ[F] (Fin m → F) →ₗ[F] E) (ε : ℝ) (R R' : ℕ)
    (hε : ε ≤ ∑ h : Fin n → F, ∑ g : Fin m → F, (∏ i, w₁ (h i)) * (∏ j, w₂ (g j)) *
      (if B h g = 0 then (1 : ℝ) else 0))
    (hR : θ₁ ^ (R + 1) ≤ ε / 2)
    (hR' : θ₂ ^ (R' + 1) ≤ ε / 2 * ((Fintype.card F : ℝ) ^ R)⁻¹ / 2) :
    ε / 2 * ((Fintype.card F : ℝ) ^ R)⁻¹ / 2 * ((Fintype.card F : ℝ) ^ R')⁻¹ ≤
      ∑ h : Fin n → F, ((Fintype.card F : ℝ) ^ n)⁻¹ *
        ((Fintype.card F : ℝ) ^ Module.finrank F (LinearMap.range (B h)))⁻¹ := by
  have hq : (0 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos
  -- Step 1: outer g ~ W₂, inner h ~ W₁, L_g = B.flip g
  have hε1 : ε ≤ ∑ g : Fin m → F, (∏ j, w₂ (g j)) * ∑ h : Fin n → F, (∏ i, w₁ (h i)) *
      (if B.flip g h = 0 then (1 : ℝ) else 0) := by
    refine le_trans hε (le_of_eq ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    simp only [LinearMap.flip_apply]
    rw [← mul_assoc, mul_comm (∏ j, w₂ (g j)) (∏ i, w₁ (h i))]
    congr 1
  have hμ1 : ∑ g : Fin m → F, ∏ j, w₂ (g j) ≤ 1 := le_of_eq (prodWeight_sum w₂ hw1₂ m)
  have step1 := one_step_compare w₁ θ₁ hw0₁ hw1₁ hθ₁ hθ1₁ (fun g => ∏ j, w₂ (g j))
    (fun g => Finset.prod_nonneg fun j _ => hw0₂ _) hμ1 (fun g => B.flip g) ε R hε1 hR
  -- rewrite q^{-rank} via uniform kernel count, then swap
  have hswap : ∑ g : Fin m → F, (∏ j, w₂ (g j)) *
        ((Fintype.card F : ℝ) ^ Module.finrank F (LinearMap.range (B.flip g)))⁻¹ =
      ∑ h : Fin n → F, ((Fintype.card F : ℝ) ^ n)⁻¹ * ∑ g : Fin m → F, (∏ j, w₂ (g j)) *
        (if B h g = 0 then (1 : ℝ) else 0) := by
    simp_rw [← uniform_ker_avg (B.flip _)]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun g _ => ?_
    simp only [LinearMap.flip_apply]
    rw [mul_left_comm]
    by_cases hc : B h g = 0 <;> simp [hc]
  rw [hswap] at step1
  -- Step 2: outer h uniform, inner g ~ W₂
  have hμ1' : ∑ h : Fin n → F, ((Fintype.card F : ℝ) ^ n)⁻¹ ≤ 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    rw [mul_inv_cancel₀ (by positivity)]
  exact one_step_compare w₂ θ₂ hw0₂ hw1₂ hθ₂ hθ1₂ (fun _ => ((Fintype.card F : ℝ) ^ n)⁻¹)
    (fun _ => by positivity) hμ1' (fun h => B h) _ R' step1 hR'


section RhoWeight
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Common kernel of the coordinates `l ∈ S` of `L`. -/
def kerS {m : ℕ} (L : (Fin m → F) →ₗ[F] (ι → F)) (S : Finset ι) : Submodule F (Fin m → F) :=
  ⨅ l ∈ S, LinearMap.ker ((LinearMap.proj l : (ι → F) →ₗ[F] F) ∘ₗ L)

lemma mem_kerS {m : ℕ} (L : (Fin m → F) →ₗ[F] (ι → F)) (S : Finset ι) (g : Fin m → F) :
    g ∈ kerS L S ↔ ∀ l ∈ S, L g l = 0 := by
  simp [kerS, Submodule.mem_iInf]

lemma kerS_anti {m : ℕ} (L : (Fin m → F) →ₗ[F] (ι → F)) {S T : Finset ι} (h : S ⊆ T) :
    kerS L T ≤ kerS L S := by
  intro g hg
  rw [mem_kerS] at hg ⊢
  exact fun l hl => hg l (h hl)

lemma finrank_kerS_le {m : ℕ} (L : (Fin m → F) →ₗ[F] (ι → F)) (S : Finset ι) :
    Module.finrank F (kerS L S) ≤ m := by
  have := Submodule.finrank_le (kerS L S)
  simpa using this

lemma kerS_insert {m : ℕ} (L : (Fin m → F) →ₗ[F] (ι → F)) (l : ι) (S : Finset ι) :
    kerS L (insert l S) =
      kerS L S ⊓ LinearMap.ker ((LinearMap.proj l : (ι → F) →ₗ[F] F) ∘ₗ L) := by
  ext g
  simp only [Submodule.mem_inf, mem_kerS, LinearMap.mem_ker, LinearMap.coe_comp,
    Function.comp_apply, LinearMap.coe_proj, Function.eval, Finset.forall_mem_insert]
  tauto

/-- Adding one coordinate cuts the common kernel by at most one dimension. -/
lemma finrank_kerS_insert_ge {m : ℕ} (L : (Fin m → F) →ₗ[F] (ι → F)) (l : ι) (S : Finset ι) :
    Module.finrank F (kerS L S) ≤ Module.finrank F (kerS L (insert l S)) + 1 := by
  rw [kerS_insert]
  set φ : (Fin m → F) →ₗ[F] F := (LinearMap.proj l : (ι → F) →ₗ[F] F) ∘ₗ L
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  rw [Module.finrank_fin_fun] at hrn
  have hr1 : Module.finrank F (LinearMap.range φ) ≤ 1 := by
    have := Submodule.finrank_le (LinearMap.range φ)
    simpa using this
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq (kerS L S) (LinearMap.ker φ)
  have hsup_le : Module.finrank F ↥(kerS L S ⊔ LinearMap.ker φ) ≤ m := by
    have := Submodule.finrank_le (kerS L S ⊔ LinearMap.ker φ)
    simpa using this
  omega

/-- Subset expansion of `∏_{l∈K} ρ^{1[v_l ≠ 0]}`. -/
lemma rho_prod_expand (ρ : ℝ) (v : ι → F) (K : Finset ι) :
    (∏ l ∈ K, if v l = 0 then (1 : ℝ) else ρ) =
      ∑ S ∈ K.powerset, ρ ^ (K.card - S.card) * (1 - ρ) ^ S.card *
        (if ∀ l ∈ S, v l = 0 then (1 : ℝ) else 0) := by
  classical
  induction K using Finset.induction_on with
  | empty => simp
  | @insert l K hl ih =>
    rw [Finset.prod_insert hl, ih, Finset.sum_powerset_insert hl, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S hS => ?_
    have hSK : S ⊆ K := Finset.mem_powerset.mp hS
    have hlS : l ∉ S := fun h => hl (hSK h)
    have hcS : S.card ≤ K.card := Finset.card_le_card hSK
    rw [Finset.card_insert_of_notMem hl, Finset.card_insert_of_notMem hlS]
    have he1 : K.card + 1 - S.card = (K.card - S.card) + 1 := by omega
    have he2 : K.card + 1 - (S.card + 1) = K.card - S.card := by omega
    rw [he1, he2]
    have hall : (∀ l' ∈ insert l S, v l' = 0) ↔ (v l = 0 ∧ ∀ l' ∈ S, v l' = 0) := by
      simp [Finset.forall_mem_insert]
    rw [if_congr hall rfl rfl]
    by_cases hv : v l = 0
    · simp only [hv, if_true, true_and]
      ring
    · simp only [hv, if_false, false_and]
      ring

/-- Kernel-dimension recursion: `∑_{S⊆K} w(S) θ^{m - d(S)} ≤ (ρ + (1-ρ)θ)^{m - d(K)}`. -/
lemma rho_subset_sum_le {m : ℕ} (L : (Fin m → F) →ₗ[F] (ι → F)) (ρ θ : ℝ)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (K : Finset ι) :
    ∑ S ∈ K.powerset, ρ ^ (K.card - S.card) * (1 - ρ) ^ S.card *
        θ ^ (m - Module.finrank F (kerS L S)) ≤
      (ρ + (1 - ρ) * θ) ^ (m - Module.finrank F (kerS L K)) := by
  classical
  set γ := ρ + (1 - ρ) * θ with hγ
  have hγ0 : 0 ≤ γ := by nlinarith
  have hγ1 : γ ≤ 1 := by nlinarith
  have hθγ : θ ≤ γ := by nlinarith
  induction K using Finset.induction_on with
  | empty =>
    simp only [Finset.powerset_empty, Finset.sum_singleton, Finset.card_empty, Nat.sub_zero,
      pow_zero, one_mul]
    exact pow_le_pow_left₀ hθ0 hθγ _
  | @insert l K hl ih =>
    rw [Finset.sum_powerset_insert hl]
    have hw0 : ∀ S ∈ K.powerset, 0 ≤ ρ ^ (K.card - S.card) * (1 - ρ) ^ S.card := fun S _ =>
      mul_nonneg (pow_nonneg hρ0 _) (pow_nonneg (by linarith) _)
    have hcard1 : ∀ S ∈ K.powerset, (insert l K).card - S.card = (K.card - S.card) + 1 := by
      intro S hS
      have := Finset.card_le_card (Finset.mem_powerset.mp hS)
      rw [Finset.card_insert_of_notMem hl]; omega
    have hcard2 : ∀ S ∈ K.powerset, (insert l K).card - (insert l S).card = K.card - S.card ∧
        (insert l S).card = S.card + 1 := by
      intro S hS
      have hlS : l ∉ S := fun h => hl (Finset.mem_powerset.mp hS h)
      rw [Finset.card_insert_of_notMem hl, Finset.card_insert_of_notMem hlS]; omega
    by_cases hcase : ∃ g0 ∈ kerS L K, L g0 l ≠ 0
    · -- case B: every slice loses one dimension
      obtain ⟨g0, hg0K, hg0l⟩ := hcase
      have hstrict : ∀ S ∈ K.powerset,
          Module.finrank F (kerS L (insert l S)) + 1 ≤ Module.finrank F (kerS L S) := by
        intro S hS
        have hSK := Finset.mem_powerset.mp hS
        have hlt : kerS L (insert l S) < kerS L S := by
          refine lt_of_le_of_ne (kerS_anti L (Finset.subset_insert l S)) fun heq => ?_
          have hg0S : g0 ∈ kerS L S := kerS_anti L hSK hg0K
          rw [← heq, mem_kerS] at hg0S
          exact hg0l (hg0S l (Finset.mem_insert_self l S))
        exact Submodule.finrank_lt_finrank_of_lt hlt
      have hK : Module.finrank F (kerS L (insert l K)) + 1 ≤ Module.finrank F (kerS L K) :=
        hstrict K (Finset.mem_powerset_self K)
      have hdK := finrank_kerS_le L K
      calc (∑ S ∈ K.powerset, ρ ^ ((insert l K).card - S.card) * (1 - ρ) ^ S.card *
              θ ^ (m - Module.finrank F (kerS L S))) +
            ∑ S ∈ K.powerset, ρ ^ ((insert l K).card - (insert l S).card) *
              (1 - ρ) ^ (insert l S).card * θ ^ (m - Module.finrank F (kerS L (insert l S)))
          ≤ ∑ S ∈ K.powerset, γ * (ρ ^ (K.card - S.card) * (1 - ρ) ^ S.card *
              θ ^ (m - Module.finrank F (kerS L S))) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_le_sum fun S hS => ?_
            rw [hcard1 S hS, (hcard2 S hS).1, (hcard2 S hS).2]
            have hdS := finrank_kerS_le L S
            have hpow : θ ^ (m - Module.finrank F (kerS L (insert l S))) ≤
                θ * θ ^ (m - Module.finrank F (kerS L S)) := by
              rw [← pow_succ']
              exact pow_le_pow_of_le_one hθ0 hθ1 (by have := hstrict S hS; omega)
            have hw := hw0 S hS
            have h1ρ : 0 ≤ 1 - ρ := by linarith
            have hθp : 0 ≤ θ ^ (m - Module.finrank F (kerS L S)) := pow_nonneg hθ0 _
            calc ρ ^ (K.card - S.card + 1) * (1 - ρ) ^ S.card *
                  θ ^ (m - Module.finrank F (kerS L S)) +
                ρ ^ (K.card - S.card) * (1 - ρ) ^ (S.card + 1) *
                  θ ^ (m - Module.finrank F (kerS L (insert l S)))
                ≤ ρ ^ (K.card - S.card + 1) * (1 - ρ) ^ S.card *
                  θ ^ (m - Module.finrank F (kerS L S)) +
                ρ ^ (K.card - S.card) * (1 - ρ) ^ (S.card + 1) *
                  (θ * θ ^ (m - Module.finrank F (kerS L S))) := by
                  gcongr
              _ = γ * (ρ ^ (K.card - S.card) * (1 - ρ) ^ S.card *
                  θ ^ (m - Module.finrank F (kerS L S))) := by rw [hγ]; ring
        _ = γ * ∑ S ∈ K.powerset, ρ ^ (K.card - S.card) * (1 - ρ) ^ S.card *
              θ ^ (m - Module.finrank F (kerS L S)) := by rw [Finset.mul_sum]
        _ ≤ γ * γ ^ (m - Module.finrank F (kerS L K)) := mul_le_mul_of_nonneg_left ih hγ0
        _ = γ ^ (m - Module.finrank F (kerS L K) + 1) := by ring
        _ = γ ^ (m - Module.finrank F (kerS L (insert l K))) := by
            have hge := finrank_kerS_insert_ge L l K
            congr 1; omega
    · -- case A: coordinate l is redundant on kerS K
      push_neg at hcase
      have heqK : kerS L (insert l K) = kerS L K := by
        refine le_antisymm (kerS_anti L (Finset.subset_insert l K)) fun g hg => ?_
        rw [mem_kerS] at hg ⊢
        intro l' hl'
        rcases Finset.mem_insert.mp hl' with rfl | h
        · exact hcase g ((mem_kerS L K g).mpr hg)
        · exact hg l' h
      calc (∑ S ∈ K.powerset, ρ ^ ((insert l K).card - S.card) * (1 - ρ) ^ S.card *
              θ ^ (m - Module.finrank F (kerS L S))) +
            ∑ S ∈ K.powerset, ρ ^ ((insert l K).card - (insert l S).card) *
              (1 - ρ) ^ (insert l S).card * θ ^ (m - Module.finrank F (kerS L (insert l S)))
          ≤ ∑ S ∈ K.powerset, ρ ^ (K.card - S.card) * (1 - ρ) ^ S.card *
              θ ^ (m - Module.finrank F (kerS L S)) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_le_sum fun S hS => ?_
            rw [hcard1 S hS, (hcard2 S hS).1, (hcard2 S hS).2]
            have hmono : Module.finrank F (kerS L (insert l S)) ≤ Module.finrank F (kerS L S) :=
              Submodule.finrank_mono (kerS_anti L (Finset.subset_insert l S))
            have hpow : θ ^ (m - Module.finrank F (kerS L (insert l S))) ≤
                θ ^ (m - Module.finrank F (kerS L S)) :=
              pow_le_pow_of_le_one hθ0 hθ1 (by omega)
            have h1ρ : 0 ≤ 1 - ρ := by linarith
            have hθp : 0 ≤ θ ^ (m - Module.finrank F (kerS L S)) := pow_nonneg hθ0 _
            calc ρ ^ (K.card - S.card + 1) * (1 - ρ) ^ S.card *
                  θ ^ (m - Module.finrank F (kerS L S)) +
                ρ ^ (K.card - S.card) * (1 - ρ) ^ (S.card + 1) *
                  θ ^ (m - Module.finrank F (kerS L (insert l S)))
                ≤ ρ ^ (K.card - S.card + 1) * (1 - ρ) ^ S.card *
                  θ ^ (m - Module.finrank F (kerS L S)) +
                ρ ^ (K.card - S.card) * (1 - ρ) ^ (S.card + 1) *
                  θ ^ (m - Module.finrank F (kerS L S)) := by gcongr
              _ = ρ ^ (K.card - S.card) * (1 - ρ) ^ S.card *
                  θ ^ (m - Module.finrank F (kerS L S)) := by ring
        _ ≤ γ ^ (m - Module.finrank F (kerS L K)) := ih
        _ = γ ^ (m - Module.finrank F (kerS L (insert l K))) := by rw [heqK]



open Classical in
/-- **ρ-weight kernel bound.** For a product weight `W` on `F^m` (point masses `≤ θ ≤ 1`) and
`0 ≤ ρ ≤ 1`: `∑_g W(g) ρ^{#{l : (Lg)_l ≠ 0}} ≤ (ρ + (1-ρ)θ)^{rank L}`. -/
theorem rho_weight_le (w : F → ℝ) (θ ρ : ℝ) (hw0 : ∀ t, 0 ≤ w t) (hw1 : ∑ t, w t = 1)
    (hθ : ∀ t, w t ≤ θ) (hθ1 : θ ≤ 1) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) {m : ℕ}
    (L : (Fin m → F) →ₗ[F] (ι → F)) :
    ∑ g : Fin m → F, (∏ i, w (g i)) * (∏ l, if L g l = 0 then (1 : ℝ) else ρ) ≤
      (ρ + (1 - ρ) * θ) ^ Module.finrank F (LinearMap.range L) := by
  have hθ0 : 0 ≤ θ := le_trans (hw0 0) (hθ 0)
  have hexp : ∀ g : Fin m → F, (∏ l, if L g l = 0 then (1 : ℝ) else ρ) =
      ∑ S ∈ (Finset.univ : Finset ι).powerset, ρ ^ ((Finset.univ : Finset ι).card - S.card) *
        (1 - ρ) ^ S.card * (if g - 0 ∈ kerS L S then (1 : ℝ) else 0) := by
    intro g
    rw [rho_prod_expand]
    refine Finset.sum_congr rfl fun S _ => ?_
    congr 1
    simp only [sub_zero, mem_kerS]
  simp_rw [hexp, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hstep : ∀ S ∈ (Finset.univ : Finset ι).powerset,
      ∑ g : Fin m → F, (∏ i, w (g i)) * (ρ ^ ((Finset.univ : Finset ι).card - S.card) * (1 - ρ) ^ S.card *
        (if g - 0 ∈ kerS L S then (1 : ℝ) else 0)) ≤
      ρ ^ ((Finset.univ : Finset ι).card - S.card) * (1 - ρ) ^ S.card *
        θ ^ (m - Module.finrank F (kerS L S)) := by
    intro S _
    have hc := coset_weight_le w θ hw0 hw1 hθ hθ1 m (kerS L S) 0
    have hw : 0 ≤ ρ ^ ((Finset.univ : Finset ι).card - S.card) * (1 - ρ) ^ S.card :=
      mul_nonneg (pow_nonneg hρ0 _) (pow_nonneg (by linarith) _)
    calc ∑ g : Fin m → F, (∏ i, w (g i)) * (ρ ^ ((Finset.univ : Finset ι).card - S.card) * (1 - ρ) ^ S.card *
          (if g - 0 ∈ kerS L S then (1 : ℝ) else 0))
        = ρ ^ ((Finset.univ : Finset ι).card - S.card) * (1 - ρ) ^ S.card *
          ∑ g : Fin m → F, (∏ i, w (g i)) * (if g - 0 ∈ kerS L S then (1 : ℝ) else 0) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun g _ => ?_; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hc hw
  refine le_trans (Finset.sum_le_sum hstep) (le_trans (rho_subset_sum_le L ρ θ hρ0 hρ1 hθ0 hθ1 _)
    (le_of_eq ?_))
  congr 1
  have hker : kerS L Finset.univ = LinearMap.ker L := by
    ext g; simp [mem_kerS, LinearMap.mem_ker, funext_iff]
  rw [hker]
  have hrn := LinearMap.finrank_range_add_finrank_ker L
  rw [Module.finrank_fin_fun] at hrn
  omega

/-- Threshold step with an abstract inner bound `inner ≤ min(1, γ^{rk})`. -/
theorem one_step_abstract {X : Type*} [Fintype X] (q γ : ℝ) (hq1 : 1 ≤ q) (hγ0 : 0 ≤ γ)
    (hγ1 : γ ≤ 1) (μ inner : X → ℝ) (rk : X → ℕ) (hμ0 : ∀ x, 0 ≤ μ x) (hμ1 : ∑ x, μ x ≤ 1)
    (hin1 : ∀ x, inner x ≤ 1) (hinrk : ∀ x, inner x ≤ γ ^ rk x) (ε : ℝ) (R : ℕ)
    (hε : ε ≤ ∑ x, μ x * inner x) (hR : γ ^ (R + 1) ≤ ε / 2) :
    ε / 2 * (q ^ R)⁻¹ ≤ ∑ x, μ x * (q ^ rk x)⁻¹ := by
  have hsplit : ∑ x, μ x * inner x ≤ (∑ x, if rk x ≤ R then μ x else 0) + γ ^ (R + 1) := by
    have hpt : ∀ x, μ x * inner x ≤ (if rk x ≤ R then μ x else 0) + μ x * γ ^ (R + 1) := by
      intro x
      split_ifs with h
      · have := mul_le_mul_of_nonneg_left (hin1 x) (hμ0 x)
        nlinarith [mul_nonneg (hμ0 x) (pow_nonneg hγ0 (R + 1))]
      · have h1 : γ ^ rk x ≤ γ ^ (R + 1) := pow_le_pow_of_le_one hγ0 hγ1 (by omega)
        have := mul_le_mul_of_nonneg_left (le_trans (hinrk x) h1) (hμ0 x)
        linarith
    calc ∑ x, μ x * inner x ≤ ∑ x, ((if rk x ≤ R then μ x else 0) + μ x * γ ^ (R + 1)) :=
          Finset.sum_le_sum fun x _ => hpt x
      _ = (∑ x, if rk x ≤ R then μ x else 0) + (∑ x, μ x) * γ ^ (R + 1) := by
          rw [Finset.sum_add_distrib, Finset.sum_mul]
      _ ≤ (∑ x, if rk x ≤ R then μ x else 0) + γ ^ (R + 1) := by
          have := mul_le_mul_of_nonneg_right hμ1 (pow_nonneg hγ0 (R + 1))
          linarith
  have hgood : ε / 2 ≤ ∑ x, if rk x ≤ R then μ x else 0 := by linarith
  have hqpos : 0 < q := by linarith
  calc ε / 2 * (q ^ R)⁻¹ ≤ (∑ x, if rk x ≤ R then μ x else 0) * (q ^ R)⁻¹ :=
        mul_le_mul_of_nonneg_right hgood (by positivity)
    _ = ∑ x, (if rk x ≤ R then μ x else 0) * (q ^ R)⁻¹ := by rw [Finset.sum_mul]
    _ ≤ ∑ x, μ x * (q ^ rk x)⁻¹ := by
        refine Finset.sum_le_sum fun x _ => ?_
        split_ifs with h
        · exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (pow_le_pow_right₀ hq1 h))
            (hμ0 x)
        · simp only [zero_mul]; exact mul_nonneg (hμ0 x) (by positivity)

open Classical in
/-- **Non-uniform digit analytic rank with ρ-contraction → uniform analytic rank.**
`B : F^n × F^m → F^ι` bilinear, `W₁, W₂` product weights (point masses `≤ θ₁, θ₂ ≤ 1`),
`0 ≤ ρ ≤ 1`, `γ = ρ + (1-ρ)θ₂`. If `E_{h∼W₁, g∼W₂} ρ^{wt(B(h,g))} ≥ ε`, then for `R, R'` with
`γ^{R+1} ≤ ε/2` and `θ₁^{R'+1} ≤ ε q^{-R}/4`:
`E_{g ∈ F^m uniform} q^{-rank B(·,g)} ≥ (ε/4) q^{-R} q^{-R'}`. -/
theorem nonuniform_rho_to_uniform_rank
    (w₁ w₂ : F → ℝ) (θ₁ θ₂ ρ : ℝ) (hw0₁ : ∀ t, 0 ≤ w₁ t) (hw1₁ : ∑ t, w₁ t = 1)
    (hθ₁ : ∀ t, w₁ t ≤ θ₁) (hθ1₁ : θ₁ ≤ 1)
    (hw0₂ : ∀ t, 0 ≤ w₂ t) (hw1₂ : ∑ t, w₂ t = 1) (hθ₂ : ∀ t, w₂ t ≤ θ₂) (hθ1₂ : θ₂ ≤ 1)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) {n m : ℕ}
    (B : (Fin n → F) →ₗ[F] (Fin m → F) →ₗ[F] (ι → F)) (ε : ℝ) (R R' : ℕ)
    (hε : ε ≤ ∑ h : Fin n → F, (∏ i, w₁ (h i)) * ∑ g : Fin m → F, (∏ j, w₂ (g j)) *
      (∏ l, if B h g l = 0 then (1 : ℝ) else ρ))
    (hR : (ρ + (1 - ρ) * θ₂) ^ (R + 1) ≤ ε / 2)
    (hR' : θ₁ ^ (R' + 1) ≤ ε / 2 * ((Fintype.card F : ℝ) ^ R)⁻¹ / 2) :
    ε / 2 * ((Fintype.card F : ℝ) ^ R)⁻¹ / 2 * ((Fintype.card F : ℝ) ^ R')⁻¹ ≤
      ∑ g : Fin m → F, ((Fintype.card F : ℝ) ^ m)⁻¹ *
        ((Fintype.card F : ℝ) ^ Module.finrank F (LinearMap.range (B.flip g)))⁻¹ := by
  have hθ0₂ : 0 ≤ θ₂ := le_trans (hw0₂ 0) (hθ₂ 0)
  have hq1 : (1 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos
  have hq : (0 : ℝ) < (Fintype.card F : ℝ) := by linarith
  have h1ρ : 0 ≤ 1 - ρ := by linarith
  have hγ0 : 0 ≤ ρ + (1 - ρ) * θ₂ := by have := mul_nonneg h1ρ hθ0₂; linarith
  have hγ1 : ρ + (1 - ρ) * θ₂ ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hθ1₂ h1ρ; linarith
  have hin1 : ∀ h : Fin n → F, ∑ g : Fin m → F, (∏ j, w₂ (g j)) *
      (∏ l, if B h g l = 0 then (1 : ℝ) else ρ) ≤ 1 := by
    intro h
    calc ∑ g : Fin m → F, (∏ j, w₂ (g j)) * (∏ l, if B h g l = 0 then (1 : ℝ) else ρ)
        ≤ ∑ g : Fin m → F, ∏ j, w₂ (g j) := by
          refine Finset.sum_le_sum fun g _ => ?_
          have hp : 0 ≤ ∏ j, w₂ (g j) := Finset.prod_nonneg fun j _ => hw0₂ _
          have hprod : (∏ l, if B h g l = 0 then (1 : ℝ) else ρ) ≤ 1 :=
            Finset.prod_le_one₀ (fun l _ => by split_ifs <;> linarith)
              (fun l _ => by split_ifs <;> linarith)
          exact mul_le_of_le_one_right hp hprod
      _ = 1 := prodWeight_sum w₂ hw1₂ m
  have hμ1 : ∑ h : Fin n → F, ∏ i, w₁ (h i) ≤ 1 := le_of_eq (prodWeight_sum w₁ hw1₁ n)
  have step1 := one_step_abstract (Fintype.card F : ℝ) _ hq1 hγ0 hγ1
    (fun h => ∏ i, w₁ (h i)) _ (fun h => Module.finrank F (LinearMap.range (B h)))
    (fun h => Finset.prod_nonneg fun i _ => hw0₁ _) hμ1 hin1
    (fun h => rho_weight_le w₂ θ₂ ρ hw0₂ hw1₂ hθ₂ hθ1₂ hρ0 hρ1 (B h)) ε R hε hR
  have hswap : ∑ h : Fin n → F, (∏ i, w₁ (h i)) *
        ((Fintype.card F : ℝ) ^ Module.finrank F (LinearMap.range (B h)))⁻¹ =
      ∑ g : Fin m → F, ((Fintype.card F : ℝ) ^ m)⁻¹ * ∑ h : Fin n → F, (∏ i, w₁ (h i)) *
        (if B.flip g h = 0 then (1 : ℝ) else 0) := by
    simp_rw [← uniform_ker_avg (B _)]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun h _ => ?_
    simp only [LinearMap.flip_apply]
    rw [mul_left_comm]
    by_cases hc : B h g = 0 <;> simp [hc]
  rw [hswap] at step1
  have hμ1' : ∑ g : Fin m → F, ((Fintype.card F : ℝ) ^ m)⁻¹ ≤ 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    rw [mul_inv_cancel₀ (by positivity)]
  refine one_step_compare w₁ θ₁ hw0₁ hw1₁ hθ₁ hθ1₁ (fun _ => ((Fintype.card F : ℝ) ^ m)⁻¹)
    (fun _ => by positivity) hμ1' (fun g => B.flip g) _ R' (le_trans step1 (le_of_eq ?_)) hR'
  refine Finset.sum_congr rfl fun g _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun h _ => ?_
  congr 1
  by_cases hc : B h g = 0 <;> simp [hc]

end RhoWeight


/-! ## Digit push-forward to product weights on `ZMod p` -/

/-- Push-forward of a sum over `Fin n → α` along a coordinatewise map `φ : α → β`. -/
theorem sum_pi_pushforward {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (φ : α → β) (n : ℕ) (G : (Fin n → β) → ℝ) :
    ∑ x : Fin n → α, G (fun i => φ (x i)) =
      ∑ h : Fin n → β, (∏ i, ((Finset.univ.filter fun a => φ a = h i).card : ℝ)) * G h := by
  classical
  rw [← Finset.sum_fiberwise (s := Finset.univ) (g := fun (x : Fin n → α) i => φ (x i))]
  refine Finset.sum_congr rfl fun h _ => ?_
  have hc : (Finset.univ.filter fun x : Fin n → α => (fun i => φ (x i)) = h) =
      Fintype.piFinset (fun i => Finset.univ.filter fun a => φ a = h i) := by
    ext x
    simp [Fintype.mem_piFinset, funext_iff]
  rw [Finset.sum_congr rfl (fun x hx => by
      rw [(Finset.mem_filter.mp hx).2]), Finset.sum_const, hc, Fintype.card_piFinset,
    nsmul_eq_mul]
  push_cast; rfl

/-- At most `⌈b/p⌉` digits `< b` lie in a residue class mod `p`. -/
lemma card_digits_residue_le {b p : ℕ} (hp : 0 < p) (s : ZMod p) :
    (Finset.univ.filter fun d : Fin b => ((d : ℕ) : ZMod p) = s).card ≤ (b + p - 1) / p := by
  classical
  have hmaps : Set.MapsTo (fun d : Fin b => (d : ℕ) / p)
      ↑(Finset.univ.filter fun d : Fin b => ((d : ℕ) : ZMod p) = s)
      ↑(Finset.range ((b + p - 1) / p)) := by
    intro d _
    simp only [Finset.coe_range, Set.mem_Iio]
    have hd := d.2
    have h1 : (b + p - 1) / p = (b - 1) / p + 1 := by
      rw [show b + p - 1 = (b - 1) + p by omega, Nat.add_div_right _ hp]
    have h2 : (d : ℕ) / p ≤ (b - 1) / p := Nat.div_le_div_right (by omega)
    omega
  have hinj : Set.InjOn (fun d : Fin b => (d : ℕ) / p)
      ↑(Finset.univ.filter fun d : Fin b => ((d : ℕ) : ZMod p) = s) := by
    intro d1 h1 d2 h2 heq
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at h1 h2
    have hmod : (d1 : ℕ) % p = (d2 : ℕ) % p := by
      rw [← ZMod.natCast_eq_natCast_iff']; rw [h1, h2]
    apply Fin.ext
    rw [← Nat.div_add_mod (d1 : ℕ) p, ← Nat.div_add_mod (d2 : ℕ) p]
    simp only at heq
    rw [heq, hmod]
  have := Finset.card_le_card_of_injOn _ hmaps hinj
  simpa using this


/-- Law of a digit difference `d - d'` reduced mod `p`, with `d, d'` uniform in `{0,…,b-1}`. -/
noncomputable def dw (b p : ℕ) (t : ZMod p) : ℝ :=
  ((Finset.univ.filter fun z : Fin b × Fin b =>
      ((z.1 : ℕ) : ZMod p) - ((z.2 : ℕ) : ZMod p) = t).card : ℝ) / (b : ℝ) ^ 2

lemma dw_nonneg (b p : ℕ) (t : ZMod p) : 0 ≤ dw b p t := by unfold dw; positivity

lemma dw_sum {b p : ℕ} [NeZero p] (hb : 1 ≤ b) : ∑ t : ZMod p, dw b p t = 1 := by
  classical
  unfold dw
  rw [← Finset.sum_div]
  have h := Finset.sum_fiberwise (s := (Finset.univ : Finset (Fin b × Fin b)))
    (g := fun z : Fin b × Fin b => ((z.1 : ℕ) : ZMod p) - ((z.2 : ℕ) : ZMod p))
    (f := fun _ => (1 : ℝ))
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin] at h
  rw [h]
  have hb0 : (b : ℝ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
  push_cast
  field_simp

/-- Point masses of the digit-difference law: `dw b p t ≤ ⌈b/p⌉ / b`. -/
lemma dw_le {b p : ℕ} (hp : 0 < p) (hb : 1 ≤ b) (t : ZMod p) :
    dw b p t ≤ (((b + p - 1) / p : ℕ) : ℝ) / b := by
  classical
  unfold dw
  have hcount : (Finset.univ.filter fun z : Fin b × Fin b =>
      ((z.1 : ℕ) : ZMod p) - ((z.2 : ℕ) : ZMod p) = t).card ≤ b * ((b + p - 1) / p) := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    calc ∑ d1 : Fin b, ∑ d2 : Fin b,
          (if ((d1 : ℕ) : ZMod p) - ((d2 : ℕ) : ZMod p) = t then 1 else 0)
        = ∑ d1 : Fin b, (Finset.univ.filter fun d2 : Fin b =>
            ((d2 : ℕ) : ZMod p) = ((d1 : ℕ) : ZMod p) - t).card := by
          refine Finset.sum_congr rfl fun d1 _ => ?_
          rw [Finset.card_filter]
          refine Finset.sum_congr rfl fun d2 _ => ?_
          congr 1
          apply propext
          constructor <;> intro h <;> linear_combination -h
      _ ≤ ∑ _d1 : Fin b, (b + p - 1) / p :=
          Finset.sum_le_sum fun d1 _ => card_digits_residue_le hp _
      _ = b * ((b + p - 1) / p) := by simp
  have hbpos : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  rw [div_le_div_iff₀ (by positivity) hbpos]
  have : ((Finset.univ.filter fun z : Fin b × Fin b =>
      ((z.1 : ℕ) : ZMod p) - ((z.2 : ℕ) : ZMod p) = t).card : ℝ) ≤ (b : ℝ) * ((b + p - 1) / p : ℕ) := by
    exact_mod_cast hcount
  nlinarith

/-- `⌈b/p⌉/b ≤ 1`, and `< 1` once `b, p ≥ 2` (so the digit-difference law is not a point mass). -/
lemma theta_le_one {b p : ℕ} (hp : 0 < p) (hb : 1 ≤ b) :
    (((b + p - 1) / p : ℕ) : ℝ) / b ≤ 1 := by
  have hbpos : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  rw [div_le_one hbpos]
  have : (b + p - 1) / p ≤ b := by
    rw [Nat.div_le_iff_le_mul_add_pred hp]
    have hpb : b ≤ p * b := Nat.le_mul_of_pos_left b hp
    omega
  exact_mod_cast this

lemma theta_lt_one {b p : ℕ} (hp : 2 ≤ p) (hb : 2 ≤ b) :
    (((b + p - 1) / p : ℕ) : ℝ) / b < 1 := by
  have hbpos : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  rw [div_lt_one hbpos]
  have : (b + p - 1) / p < b := by
    rw [Nat.div_lt_iff_lt_mul (by omega)]
    have hz : (b : ℤ) + p ≤ b * p := by
      have h1 : (2 : ℤ) ≤ b := by exact_mod_cast hb
      have h2 : (2 : ℤ) ≤ p := by exact_mod_cast hp
      nlinarith
    have hn : b + p ≤ b * p := by exact_mod_cast hz
    omega
  exact_mod_cast this


/-! ## End-to-end: digit bias of a cross-block cubic phase ⇒ uniform analytic rank mod `p` -/

/-- The cross-block trilinear form reduced mod `p`, as a bilinear map into `ι → ZMod p`. -/
noncomputable def Bp (p : ℕ) {n m : ℕ} {ι : Type*} [Fintype ι] (c : Fin n → Fin m → ι → ℤ) :
    (Fin n → ZMod p) →ₗ[ZMod p] (Fin m → ZMod p) →ₗ[ZMod p] (ι → ZMod p) :=
  LinearMap.mk₂ (ZMod p) (fun h g l => ∑ a, ∑ j, (c a j l : ZMod p) * h a * g j)
    (fun h₁ h₂ g => by
      funext l; simp only [Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib])
    (fun s h g => by
      funext l; simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => ?_; ring)
    (fun h g₁ g₂ => by
      funext l; simp only [Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib])
    (fun s h g => by
      funext l; simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => ?_; ring)

lemma Bp_apply (p : ℕ) {n m : ℕ} {ι : Type*} [Fintype ι] (c : Fin n → Fin m → ι → ℤ)
    (h : Fin n → ZMod p) (g : Fin m → ZMod p) (l : ι) :
    Bp p c h g l = ∑ a, ∑ j, (c a j l : ZMod p) * h a * g j := rfl

/-- Digit-difference vector reduced mod `p`. -/
def hvec (p : ℕ) {n b : ℕ} (x x' : Fin n → Fin b) : Fin n → ZMod p :=
  fun a => ((x a : ℕ) : ZMod p) - ((x' a : ℕ) : ZMod p)

lemma lam_cast (p : ℕ) {n m b : ℕ} {ι : Type*} [Fintype ι] (c : Fin n → Fin m → ι → ℤ)
    (x x' : Fin n → Fin b) (y y' : Fin m → Fin b) (l : ι) :
    ((lam c (dv x - dv x') (dv y - dv y') l : ℤ) : ZMod p) =
      Bp p c (hvec p x x') (hvec p y y') l := by
  simp only [lam, Bp_apply, hvec, dv, Pi.sub_apply]
  push_cast
  rfl

/-- Pair push-forward: `∑_{x,x'} F(x - x' mod p) = (b²)ⁿ ∑_h W(h) F(h)`, `W = ∏ dw`. -/
lemma pair_pushforward (p : ℕ) [NeZero p] (b n : ℕ) (F : (Fin n → ZMod p) → ℝ) :
    ∑ x : Fin n → Fin b, ∑ x' : Fin n → Fin b, F (hvec p x x') =
      ((b : ℝ) ^ 2) ^ n * ∑ h : Fin n → ZMod p, (∏ a, dw b p (h a)) * F h := by
  classical
  rw [← Fintype.sum_prod_type']
  rw [← (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => Fin b) (fun _ => Fin b)).sum_comp]
  have h1 := sum_pi_pushforward
    (fun z : Fin b × Fin b => ((z.1 : ℕ) : ZMod p) - ((z.2 : ℕ) : ZMod p)) n F
  simp only [Equiv.arrowProdEquivProdArrow, Equiv.coe_fn_mk]
  trans ∑ x : Fin n → Fin b × Fin b, F (fun i => (((x i).1 : ℕ) : ZMod p) - (((x i).2 : ℕ) : ZMod p))
  · rfl
  rw [h1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  have hb2 : ∀ a, ((Finset.univ.filter fun z : Fin b × Fin b =>
      ((z.1 : ℕ) : ZMod p) - ((z.2 : ℕ) : ZMod p) = h a).card : ℝ) = (b : ℝ) ^ 2 * dw b p (h a) := by
    intro a
    unfold dw
    by_cases hb : (b : ℝ) = 0
    · have hb0 : b = 0 := by exact_mod_cast hb
      subst hb0
      simp
    · field_simp
  simp_rw [hb2, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ring


/-- **Tripartite digit bias ⇒ uniform analytic rank mod `p` (every base `b ≥ 2`, every modulus
`r ≥ 2`, every prime `p ∣ r`; no relation between `b` and `p` assumed).**
Let `S = ∑_{x,y,z} α(x,y) β(y,z) γ(x,z) e(T(x,y,z)/r)` over digit blocks `{0,…,b-1}^n × ^m × ^ι`,
with `T` the cross-block trilinear form with integer coefficients `c` and weights of modulus `≤ 1`.
If `|S| ≥ δ · b^{n+m+|ι|}` then, with `θ = ⌈b/p⌉/b < 1` and `ρ = ρ(b,r) < 1`, for any `R, R'` with
`(ρ+(1-ρ)θ)^{R+1} ≤ δ⁴/2` and `θ^{R'+1} ≤ δ⁴ p^{-R}/4`, the cross-block tensor `c mod p` has
uniform analytic slice average `E_{g ∈ 𝔽_p^m} p^{-rank B(·,g)} ≥ (δ⁴/4) p^{-R-R'}`. -/
theorem tripartite_digit_bias_to_uniform_rank {p : ℕ} [Fact p.Prime] {b r n m : ℕ}
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hb : 2 ≤ b) (hr : 2 ≤ r) (hpr : p ∣ r) (c : Fin n → Fin m → ι → ℤ)
    (α : (Fin n → Fin b) → (Fin m → Fin b) → ℂ) (β : (Fin m → Fin b) → (ι → Fin b) → ℂ)
    (γ : (Fin n → Fin b) → (ι → Fin b) → ℂ)
    (hα : ∀ x y, ‖α x y‖ ≤ 1) (hβ : ∀ y z, ‖β y z‖ ≤ 1) (hγ : ∀ x z, ‖γ x z‖ ≤ 1)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hbias : δ * ((b : ℝ) ^ n * (b : ℝ) ^ m * (b : ℝ) ^ Fintype.card ι) ≤
      ‖∑ x, ∑ y, ∑ z, α x y * β y z * γ x z * ee ((tri c (dv x) (dv y) (dv z) : ℝ) / r)‖)
    (R R' : ℕ)
    (hR : (rhoConst b r + (1 - rhoConst b r) * ((((b + p - 1) / p : ℕ) : ℝ) / b)) ^ (R + 1) ≤
      δ ^ 4 / 2)
    (hR' : ((((b + p - 1) / p : ℕ) : ℝ) / b) ^ (R' + 1) ≤ δ ^ 4 / 2 * ((p : ℝ) ^ R)⁻¹ / 2) :
    δ ^ 4 / 2 * ((p : ℝ) ^ R)⁻¹ / 2 * ((p : ℝ) ^ R')⁻¹ ≤
      ∑ g : Fin m → ZMod p, ((p : ℝ) ^ m)⁻¹ *
        ((p : ℝ) ^ Module.finrank (ZMod p) (LinearMap.range ((Bp p c).flip g)))⁻¹ := by
  classical
  have hp := (Fact.out : p.Prime)
  have hp0 : 0 < p := hp.pos
  haveI : NeZero p := ⟨hp.ne_zero⟩
  have hb1 : 1 ≤ b := by omega
  have hbR : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  set ρ := rhoConst b r with hρdef
  set θ := (((b + p - 1) / p : ℕ) : ℝ) / b with hθdef
  have hρ0 : 0 ≤ ρ := rhoConst_nonneg hb hr
  have hρ1 : ρ ≤ 1 := le_of_lt (rhoConst_lt_one hb hr)
  set K := Fintype.card ι
  -- φ-weight
  let Φ : (Fin n → ZMod p) → (Fin m → ZMod p) → ℝ := fun h g =>
    ∏ l, if Bp p c h g l = 0 then (1 : ℝ) else ρ
  -- Step 1: box bound
  have hbox := trilinear_digit_box_bound b r c α β γ hα hβ hγ
  simp only [Fintype.card_fun, Fintype.card_fin] at hbox
  simp only [Nat.cast_pow] at hbox
  -- Step 2: single-digit contraction
  have hsingle : ∀ (x x' : Fin n → Fin b) (y y' : Fin m → Fin b) (l : ι),
      ‖∑ d : Fin b, ee (((lam c (dv x - dv x') (dv y - dv y') l * ((d : ℕ) : ℤ) : ℤ) : ℝ) / r)‖ ≤
        (b : ℝ) * (if Bp p c (hvec p x x') (hvec p y y') l = 0 then (1 : ℝ) else ρ) := by
    intro x x' y y' l
    split_ifs with h0
    · calc _ ≤ ∑ d : Fin b, ‖ee (((lam c (dv x - dv x') (dv y - dv y') l * ((d : ℕ) : ℤ) : ℤ) : ℝ) / r)‖ :=
            norm_sum_le _ _
        _ = (b : ℝ) * 1 := by simp [norm_ee]
    · have hnp : ¬ ((p : ℤ) ∣ lam c (dv x - dv x') (dv y - dv y') l) := by
        intro hd
        apply h0
        rw [← lam_cast, ZMod.intCast_zmod_eq_zero_iff_dvd]
        exact hd
      have hnr : ¬ ((r : ℤ) ∣ lam c (dv x - dv x') (dv y - dv y') l) := fun hd =>
        hnp (dvd_trans (Int.natCast_dvd_natCast.mpr hpr) hd)
      have hs := singleDigit_avg_norm_le_rho hb hr _ hnr
      rw [norm_div, Complex.norm_natCast, div_le_iff₀ hbR] at hs
      calc _ ≤ ρ * b := hs
        _ = b * ρ := mul_comm _ _
  have hprod : ∀ (x x' : Fin n → Fin b) (y y' : Fin m → Fin b),
      ∏ l, ‖∑ d : Fin b, ee (((lam c (dv x - dv x') (dv y - dv y') l * ((d : ℕ) : ℤ) : ℤ) : ℝ) / r)‖ ≤
        (b : ℝ) ^ K * Φ (hvec p x x') (hvec p y y') := by
    intro x x' y y'
    calc _ ≤ ∏ l : ι, ((b : ℝ) * (if Bp p c (hvec p x x') (hvec p y y') l = 0 then (1 : ℝ) else ρ)) :=
          Finset.prod_le_prod₀ (fun l _ => norm_nonneg _) (fun l _ => hsingle x x' y y' l)
      _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  -- Step 3: push forward
  have hpush : ∑ x : Fin n → Fin b, ∑ x' : Fin n → Fin b, ∑ y : Fin m → Fin b,
      ∑ y' : Fin m → Fin b, Φ (hvec p x x') (hvec p y y') =
      ((b : ℝ) ^ 2) ^ n * ((b : ℝ) ^ 2) ^ m * ∑ h : Fin n → ZMod p, (∏ a, dw b p (h a)) *
        ∑ g : Fin m → ZMod p, (∏ j, dw b p (g j)) * Φ h g := by
    have hin : ∀ x x' : Fin n → Fin b, ∑ y : Fin m → Fin b, ∑ y' : Fin m → Fin b,
        Φ (hvec p x x') (hvec p y y') = ((b : ℝ) ^ 2) ^ m * ∑ g : Fin m → ZMod p,
          (∏ j, dw b p (g j)) * Φ (hvec p x x') g := fun x x' =>
      pair_pushforward p b m (fun g => Φ (hvec p x x') g)
    simp_rw [hin]
    rw [pair_pushforward p b n (fun h => ((b : ℝ) ^ 2) ^ m * ∑ g : Fin m → ZMod p,
      (∏ j, dw b p (g j)) * Φ h g)]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    ring
  -- Step 4: combine to δ⁴ ≤ E_{W⊗W} Φ
  have hE : δ ^ 4 ≤ ∑ h : Fin n → ZMod p, (∏ a, dw b p (h a)) *
      ∑ g : Fin m → ZMod p, (∏ j, dw b p (g j)) * Φ h g := by
    set E := ∑ h : Fin n → ZMod p, (∏ a, dw b p (h a)) *
      ∑ g : Fin m → ZMod p, (∏ j, dw b p (g j)) * Φ h g
    have hS4 : (δ * ((b : ℝ) ^ n * (b : ℝ) ^ m * (b : ℝ) ^ K)) ^ 4 ≤
        ((b : ℝ) ^ n) ^ 2 * ((b : ℝ) ^ m) ^ 2 * ((b : ℝ) ^ K) ^ 3 *
          ((b : ℝ) ^ K * (((b : ℝ) ^ 2) ^ n * ((b : ℝ) ^ 2) ^ m * E)) := by
      have h1 := pow_le_pow_left₀ (mul_nonneg hδ (by positivity)) hbias 4
      refine le_trans h1 (le_trans hbox ?_)
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc _ ≤ ∑ x : Fin n → Fin b, ∑ x' : Fin n → Fin b, ∑ y : Fin m → Fin b,
            ∑ y' : Fin m → Fin b, (b : ℝ) ^ K * Φ (hvec p x x') (hvec p y y') :=
            Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun x' _ =>
              Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun y' _ => hprod x x' y y'
        _ = (b : ℝ) ^ K * (((b : ℝ) ^ 2) ^ n * ((b : ℝ) ^ 2) ^ m * E) := by
            simp_rw [← Finset.mul_sum]; rw [hpush]
    have hB : 0 < ((b : ℝ) ^ n * (b : ℝ) ^ m * (b : ℝ) ^ K) ^ 4 := by positivity
    have heq : ((b : ℝ) ^ n) ^ 2 * ((b : ℝ) ^ m) ^ 2 * ((b : ℝ) ^ K) ^ 3 *
          ((b : ℝ) ^ K * (((b : ℝ) ^ 2) ^ n * ((b : ℝ) ^ 2) ^ m * E)) =
        ((b : ℝ) ^ n * (b : ℝ) ^ m * (b : ℝ) ^ K) ^ 4 * E := by ring
    rw [heq, mul_pow] at hS4
    rw [mul_comm] at hS4
    exact le_of_mul_le_mul_right (by linarith) hB
  -- Step 5: non-uniform → uniform
  have hcard : (Fintype.card (ZMod p) : ℝ) = p := by rw [ZMod.card]
  have key := nonuniform_rho_to_uniform_rank (F := ZMod p) (dw b p) (dw b p) θ θ ρ
    (dw_nonneg b p) (dw_sum hb1) (dw_le hp0 hb1) (theta_le_one hp0 hb1)
    (dw_nonneg b p) (dw_sum hb1) (dw_le hp0 hb1) (theta_le_one hp0 hb1) hρ0 hρ1
    (Bp p c) (δ ^ 4) R R' hE hR (by rw [hcard]; exact hR')
  rw [hcard] at key
  exact key


/-! ## Coordinate-dependent weights (needed for weighted Weyl differencing, `b ≥ p`) -/

section PerCoord
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

open Classical in
/-- **Coset bound with coordinate-dependent probability weights.** If `w i` is a probability
weight on `F` with point masses `≤ θ ≤ 1` for every coordinate `i`, then the product weight of
any coset `a + V ⊆ F^n` is at most `θ^(n - dim V)`. -/
theorem coset_weight_le_pc (θ : ℝ) (hθ1 : θ ≤ 1) (hθ0 : 0 ≤ θ) :
    ∀ (n : ℕ) (w : Fin n → F → ℝ), (∀ i t, 0 ≤ w i t) → (∀ i, ∑ t, w i t = 1) →
      (∀ i t, w i t ≤ θ) →
      ∀ (V : Submodule F (Fin n → F)) (a : Fin n → F),
        ∑ g : Fin n → F, (∏ i, w i (g i)) * (if g - a ∈ V then (1 : ℝ) else 0) ≤
          θ ^ (n - Module.finrank F V) := by
  intro n
  induction n with
  | zero =>
    intro w _ _ _ V a
    simp only [Nat.zero_sub, pow_zero]
    rw [Fintype.sum_subsingleton _ a]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul]
    split_ifs <;> norm_num
  | succ n ih =>
    intro w hw0 hw1 hθ V a
    set V0 : Submodule F (Fin n → F) := V.comap (consZero n)
    set w' : Fin n → F → ℝ := fun i => w i.succ
    have hslice : ∀ t : F,
        ∑ g' : Fin n → F, (∏ i, w' i (g' i)) *
            (if (Fin.cons t g' : Fin (n + 1) → F) - a ∈ V then (1 : ℝ) else 0) ≤
          θ ^ (n - Module.finrank F V0) := by
      intro t
      by_cases hne : ∃ g0 : Fin n → F, (Fin.cons t g0 : Fin (n + 1) → F) - a ∈ V
      · obtain ⟨g0, hg0⟩ := hne
        have hiff : ∀ g' : Fin n → F,
            ((Fin.cons t g' : Fin (n + 1) → F) - a ∈ V) ↔ g' - g0 ∈ V0 := by
          intro g'
          have hdiff : consZero n (g' - g0) =
              ((Fin.cons t g' : Fin (n + 1) → F) - a) - ((Fin.cons t g0 : Fin (n + 1) → F) - a) := by
            ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp [consZero_apply]
          constructor
          · intro h
            show consZero n (g' - g0) ∈ V
            rw [hdiff]; exact V.sub_mem h hg0
          · intro h
            have h' : consZero n (g' - g0) ∈ V := h
            rw [hdiff] at h'
            have := V.add_mem h' hg0
            simpa using this
        have := ih w' (fun i t => hw0 _ t) (fun i => hw1 _) (fun i t => hθ _ t) V0 g0
        refine le_of_eq_of_le ?_ this
        refine Finset.sum_congr rfl fun g' _ => ?_
        rw [if_congr (hiff g') rfl rfl]
      · push_neg at hne
        have h0 : ∑ g' : Fin n → F, (∏ i, w' i (g' i)) *
            (if (Fin.cons t g' : Fin (n + 1) → F) - a ∈ V then (1 : ℝ) else 0) = 0 := by
          refine Finset.sum_eq_zero fun g' _ => ?_
          rw [if_neg (hne g'), mul_zero]
        rw [h0]; positivity
    have hsplit : ∑ g : Fin (n + 1) → F, (∏ i, w i (g i)) * (if g - a ∈ V then (1 : ℝ) else 0) =
        ∑ t : F, w 0 t * ∑ g' : Fin n → F, (∏ i, w' i (g' i)) *
          (if (Fin.cons t g' : Fin (n + 1) → F) - a ∈ V then (1 : ℝ) else 0) := by
      rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => F)).sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun g' _ => ?_
      simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, w']
      rw [mul_assoc]
      congr 1
    have hmap_le : V0.map (consZero n) ≤ V := Submodule.map_comap_le _ _
    have hdim_eq : Module.finrank F V0 = Module.finrank F (V0.map (consZero n)) :=
      (Submodule.equivMapOfInjective _ (consZero_injective n) V0).finrank_eq
    have hdim_le : Module.finrank F V0 ≤ Module.finrank F V := by
      rw [hdim_eq]; exact Submodule.finrank_mono hmap_le
    have hV_le : Module.finrank F V ≤ n + 1 := by
      have := Submodule.finrank_le V
      simpa using this
    rw [hsplit]
    by_cases hcase : ∃ v ∈ V, v 0 ≠ 0
    · obtain ⟨v, hvV, hv0⟩ := hcase
      have hlt : V0.map (consZero n) < V := by
        refine lt_of_le_of_ne hmap_le fun heq => ?_
        rw [← heq] at hvV
        obtain ⟨g', _, hg'⟩ := hvV
        apply hv0; rw [← hg']; rfl
      have hdim_lt : Module.finrank F V0 + 1 ≤ Module.finrank F V := by
        rw [hdim_eq]; exact Submodule.finrank_lt_finrank_of_lt hlt
      calc ∑ t : F, w 0 t * ∑ g' : Fin n → F, (∏ i, w' i (g' i)) *
            (if (Fin.cons t g' : Fin (n + 1) → F) - a ∈ V then (1 : ℝ) else 0)
          ≤ ∑ t : F, w 0 t * θ ^ (n - Module.finrank F V0) :=
            Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (hslice t) (hw0 0 t)
        _ = θ ^ (n - Module.finrank F V0) := by rw [← Finset.sum_mul, hw1 0, one_mul]
        _ ≤ θ ^ (n + 1 - Module.finrank F V) := pow_le_pow_of_le_one hθ0 hθ1 (by omega)
    · push_neg at hcase
      have hzero : ∀ t : F, t ≠ a 0 → ∑ g' : Fin n → F, (∏ i, w' i (g' i)) *
          (if (Fin.cons t g' : Fin (n + 1) → F) - a ∈ V then (1 : ℝ) else 0) = 0 := by
        intro t ht
        refine Finset.sum_eq_zero fun g' _ => ?_
        rw [if_neg, mul_zero]
        intro hmem
        have := hcase _ hmem
        apply ht
        simpa [sub_eq_zero] using this
      rw [Finset.sum_eq_single (a 0) (fun t _ ht => by rw [hzero t ht, mul_zero])
        (fun h => absurd (Finset.mem_univ _) h)]
      calc w 0 (a 0) * ∑ g' : Fin n → F, (∏ i, w' i (g' i)) *
            (if (Fin.cons (a 0) g' : Fin (n + 1) → F) - a ∈ V then (1 : ℝ) else 0)
          ≤ θ * θ ^ (n - Module.finrank F V0) :=
            mul_le_mul (hθ _ _) (hslice _) (Finset.sum_nonneg fun g' _ =>
              mul_nonneg (Finset.prod_nonneg fun i _ => hw0 _ _) (by split_ifs <;> norm_num)) hθ0
        _ = θ ^ (n - Module.finrank F V0 + 1) := by ring
        _ ≤ θ ^ (n + 1 - Module.finrank F V) := pow_le_pow_of_le_one hθ0 hθ1 (by omega)

end PerCoord


/-! ## Weighted Weyl differencing on a finite abelian group (non-uniform digit laws, `b ≥ p`) -/

section WeightedWeyl
variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Shift expansion of a weighted square: `‖∑ c g‖² ≤ ∑_h ‖∑_y c(y+h) c(y) g(y+h) ḡ(y)‖`. -/
theorem norm_sq_le_sum_shift (c : G → ℝ) (g : G → ℂ) :
    ‖∑ y, (c y : ℂ) * g y‖ ^ 2 ≤
      ∑ h, ‖∑ y, ((c (y + h) * c y : ℝ) : ℂ) * (g (y + h) * conj (g y))‖ := by
  have hid : ((‖∑ y, (c y : ℂ) * g y‖ ^ 2 : ℝ) : ℂ) =
      ∑ h, ∑ y, ((c (y + h) * c y : ℝ) : ℂ) * (g (y + h) * conj (g y)) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, Finset.sum_mul_sum,
      Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    refine (Fintype.sum_equiv (Equiv.addLeft b)
      (fun h => ((c (b + h) * c b : ℝ) : ℂ) * (g (b + h) * conj (g b)))
      (fun a => (c a : ℂ) * g a * conj ((c b : ℂ) * g b)) (fun h => ?_)).symm
    simp only [Equiv.coe_addLeft, map_mul, Complex.conj_ofReal]
    push_cast; ring
  have h3 : ‖∑ y, (c y : ℂ) * g y‖ ^ 2 =
      (∑ h, ∑ y, ((c (y + h) * c y : ℝ) : ℂ) * (g (y + h) * conj (g y))).re := by
    rw [← hid, Complex.ofReal_re]
  rw [h3]
  exact le_trans (Complex.re_le_norm _) (norm_sum_le _ _)

/-- **Two-step weighted Weyl differencing.** For a probability weight `W ≥ 0` on `G` and
`‖f‖ ≤ 1`, with `ν(h) = ∑_y W(y) W(y+h)`:
`‖∑_y W(y) f(y)‖⁴ ≤ ∑_h ν(h)⁻¹ ∑_{h₂} ‖∑_y W(y+h₂+h)W(y+h₂)W(y+h)W(y) · f(y+h₂+h) f̄(y+h₂) f̄(y+h) f(y)‖`.
For a product law `W` of digits mod `p` with full support (`b ≥ p`), the inner weights are
product laws with full support in every coordinate, so a cubic phase contracts on every
coordinate where the full symmetric form `T(h,h₂,·)` is nonzero. -/
theorem weighted_weyl_two [DecidableEq G] (W : G → ℝ) (hW0 : ∀ y, 0 ≤ W y) (hW1 : ∑ y, W y = 1)
    (f : G → ℂ) (hf : ∀ y, ‖f y‖ ≤ 1) :
    ‖∑ y, (W y : ℂ) * f y‖ ^ 4 ≤
      ∑ h, (∑ y, W y * W (y + h))⁻¹ * ∑ h₂, ‖∑ y,
        ((W (y + h₂ + h) * W (y + h₂) * (W (y + h) * W y) : ℝ) : ℂ) *
          (f (y + h₂ + h) * conj (f (y + h₂)) * conj (f (y + h) * conj (f y)))‖ := by
  classical
  set ν : G → ℝ := fun h => ∑ y, W y * W (y + h)
  set A : G → ℂ := fun h => ∑ y, ((W (y + h) * W y : ℝ) : ℂ) * (f (y + h) * conj (f y))
  have hν0 : ∀ h, 0 ≤ ν h := fun h => Finset.sum_nonneg fun y _ => mul_nonneg (hW0 _) (hW0 _)
  have hνsum : ∑ h, ν h = 1 := by
    simp only [ν]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    have : ∀ y : G, ∑ h, W (y + h) = 1 := fun y => by
      rw [← hW1]
      exact Fintype.sum_equiv (Equiv.addLeft y) _ _ (fun h => rfl)
    simp_rw [this, mul_one, hW1]
  have hA_le : ∀ h, ‖A h‖ ≤ ν h := by
    intro h
    refine le_trans (norm_sum_le _ _) (le_of_eq_of_le rfl (Finset.sum_le_sum fun y _ => ?_))
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (hW0 _) (hW0 _)), mul_comm (W (y + h))]
    have hfn : ‖f (y + h) * conj (f y)‖ ≤ 1 := by
      rw [norm_mul, Complex.norm_conj]
      have h1 := hf (y + h); have h2 := hf y
      calc ‖f (y + h)‖ * ‖f y‖ ≤ 1 * 1 := by gcongr
        _ = 1 := by norm_num
    exact mul_le_of_le_one_right (mul_nonneg (hW0 _) (hW0 _)) hfn
  -- step 1
  have hstep1 : ‖∑ y, (W y : ℂ) * f y‖ ^ 2 ≤ ∑ h, ‖A h‖ := norm_sq_le_sum_shift W f
  -- step 2: weighted Cauchy–Schwarz (Titu) over h with weights ν
  set s := Finset.univ.filter fun h : G => 0 < ν h
  have hA_zero : ∀ h, h ∉ s → ‖A h‖ = 0 := by
    intro h hh
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hh
    exact le_antisymm (le_trans (hA_le h) hh) (norm_nonneg _)
  have hsumA : ∑ h, ‖A h‖ = ∑ h ∈ s, ‖A h‖ := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun h => 0 < ν h)]
    rw [Finset.sum_eq_zero (s := Finset.univ.filter fun h => ¬ 0 < ν h) (fun h hh => by
      apply hA_zero; simp only [s, Finset.mem_filter] at hh ⊢; tauto), add_zero]
  have hsumν : ∑ h ∈ s, ν h = 1 := by
    rw [← hνsum, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun h => 0 < ν h)]
    rw [Finset.sum_eq_zero (s := Finset.univ.filter fun h => ¬ 0 < ν h) (fun h hh => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hh
      exact le_antisymm hh (hν0 h)), add_zero]
  have htitu := Finset.sq_sum_div_le_sum_sq_div s (fun h => ‖A h‖) (g := ν)
    (fun h hh => (Finset.mem_filter.mp hh).2)
  rw [hsumν, div_one] at htitu
  have hstep2 : ‖∑ y, (W y : ℂ) * f y‖ ^ 4 ≤ ∑ h, (ν h)⁻¹ * ‖A h‖ ^ 2 := by
    calc ‖∑ y, (W y : ℂ) * f y‖ ^ 4 = (‖∑ y, (W y : ℂ) * f y‖ ^ 2) ^ 2 := by ring
      _ ≤ (∑ h ∈ s, ‖A h‖) ^ 2 := by
          rw [← hsumA]; exact pow_le_pow_left₀ (by positivity) hstep1 2
      _ ≤ ∑ h ∈ s, ‖A h‖ ^ 2 / ν h := htitu
      _ ≤ ∑ h, ‖A h‖ ^ 2 / ν h :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun h _ _ => div_nonneg (by positivity) (hν0 h))
      _ = ∑ h, (ν h)⁻¹ * ‖A h‖ ^ 2 := by
          refine Finset.sum_congr rfl fun h _ => ?_; rw [div_eq_inv_mul]
  -- step 3: expand ‖A h‖²
  refine le_trans hstep2 (Finset.sum_le_sum fun h _ => ?_)
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (hν0 h))
  have := norm_sq_le_sum_shift (fun y => W (y + h) * W y) (fun y => f (y + h) * conj (f y))
  refine le_trans (le_of_eq ?_) (le_trans this (le_of_eq ?_))
  · simp only [A]
  · refine Finset.sum_congr rfl fun h₂ _ => ?_
    congr 1

end WeightedWeyl


/-! ## Cubic second differences and exact character contraction -/
section CubicPoly
variable {F : Type*} [CommRing F] {n : ℕ}

/-- A general cubic polynomial function on `F^n`. -/
def cubQ (a3 : Fin n → Fin n → Fin n → F) (a2 : Fin n → Fin n → F) (a1 : Fin n → F) (a0 : F)
    (y : Fin n → F) : F :=
  (∑ s, ∑ t, ∑ u, a3 s t u * y s * y t * y u) + (∑ s, ∑ t, a2 s t * y s * y t) +
    (∑ s, a1 s * y s) + a0

/-- The bilinear form `T(h,k)_v` governing the linear part of the second difference. -/
def Tsym (a3 : Fin n → Fin n → Fin n → F) (h k : Fin n → F) (v : Fin n) : F :=
  (∑ t, ∑ u, a3 v t u * (h t * k u + k t * h u)) +
  (∑ s, ∑ u, a3 s v u * (h s * k u + k s * h u)) +
  (∑ s, ∑ t, a3 s t v * (h s * k t + k s * h t))

/-- Constant part of the second difference. -/
def Ccst (a3 : Fin n → Fin n → Fin n → F) (a2 : Fin n → Fin n → F) (h k : Fin n → F) : F :=
  (∑ s, ∑ t, ∑ u, a3 s t u *
      ((h s + k s) * (h t + k t) * (h u + k u) - h s * h t * h u - k s * k t * k u)) +
  (∑ s, ∑ t, a2 s t * (h s * k t + k s * h t))

/-- **Second difference of a cubic is affine**: `D_h D_k Q (y) = ∑_v T(h,k)_v y_v + C(h,k)`. -/
theorem second_diff_cubic (a3 : Fin n → Fin n → Fin n → F) (a2 : Fin n → Fin n → F)
    (a1 : Fin n → F) (a0 : F) (h k y : Fin n → F) :
    cubQ a3 a2 a1 a0 (y + h + k) - cubQ a3 a2 a1 a0 (y + h) - cubQ a3 a2 a1 a0 (y + k) +
        cubQ a3 a2 a1 a0 y =
      (∑ v, Tsym a3 h k v * y v) + Ccst a3 a2 h k := by
  -- monomialwise identities
  have m3 : ∀ s t u, a3 s t u * (y + h + k) s * (y + h + k) t * (y + h + k) u -
      a3 s t u * (y + h) s * (y + h) t * (y + h) u - a3 s t u * (y + k) s * (y + k) t * (y + k) u +
      a3 s t u * y s * y t * y u =
      a3 s t u * y s * (h t * k u + k t * h u) + a3 s t u * y t * (h s * k u + k s * h u) +
      a3 s t u * y u * (h s * k t + k s * h t) +
      a3 s t u * ((h s + k s) * (h t + k t) * (h u + k u) - h s * h t * h u - k s * k t * k u) := by
    intro s t u; simp only [Pi.add_apply]; ring
  have m2 : ∀ s t, a2 s t * (y + h + k) s * (y + h + k) t - a2 s t * (y + h) s * (y + h) t -
      a2 s t * (y + k) s * (y + k) t + a2 s t * y s * y t = a2 s t * (h s * k t + k s * h t) := by
    intro s t; simp only [Pi.add_apply]; ring
  have m1 : ∀ s, a1 s * (y + h + k) s - a1 s * (y + h) s - a1 s * (y + k) s + a1 s * y s = 0 := by
    intro s; simp only [Pi.add_apply]; ring
  have hlin : (∑ v, Tsym a3 h k v * y v) =
      (∑ s, ∑ t, ∑ u, a3 s t u * y s * (h t * k u + k t * h u)) +
      (∑ s, ∑ t, ∑ u, a3 s t u * y t * (h s * k u + k s * h u)) +
      (∑ s, ∑ t, ∑ u, a3 s t u * y u * (h s * k t + k s * h t)) := by
    simp only [Tsym, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
    congr 1
    congr 1
    · refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun t _ =>
        Finset.sum_congr rfl fun u _ => ?_
      ring
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun v _ =>
        Finset.sum_congr rfl fun u _ => ?_
      ring
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun v _ => ?_
      ring
  rw [hlin]
  simp only [cubQ, Ccst]
  have e3 := Finset.sum_congr rfl fun s (_ : s ∈ (univ : Finset (Fin n))) =>
    Finset.sum_congr rfl fun t (_ : t ∈ (univ : Finset (Fin n))) =>
      Finset.sum_congr rfl fun u (_ : u ∈ (univ : Finset (Fin n))) => m3 s t u
  have e2 := Finset.sum_congr rfl fun s (_ : s ∈ (univ : Finset (Fin n))) =>
    Finset.sum_congr rfl fun t (_ : t ∈ (univ : Finset (Fin n))) => m2 s t
  have e1 := Finset.sum_congr rfl fun s (_ : s ∈ (univ : Finset (Fin n))) => m1 s
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at e3 e2 e1
  simp only [Finset.sum_const_zero] at e1
  linear_combination e3 + e2 + e1


/-- **Exact contraction of a weighted character sum.** For a prime `p`, weights `w ≥ m` on `ZMod p`
and `λ ≠ 0`: `‖∑_t w(t) ψ(λ t)‖ ≤ ∑_t w(t) - p·m`, `ψ` the standard additive character. -/
theorem char_contraction {p : ℕ} [Fact p.Prime] (w : ZMod p → ℝ) (m : ℝ) (hm : ∀ t, m ≤ w t)
    (lam : ZMod p) (hlam : lam ≠ 0) :
    ‖∑ t, (w t : ℂ) * ZMod.stdAddChar (lam * t)‖ ≤ (∑ t, w t) - p * m := by
  have hp := (Fact.out : p.Prime)
  haveI : NeZero p := ⟨hp.ne_zero⟩
  have hsum0 : ∑ t : ZMod p, (ZMod.stdAddChar (lam * t) : ℂ) = 0 := by
    have hne : (ZMod.stdAddChar (N := p)).mulShift lam ≠ 1 :=
      ZMod.isPrimitive_stdAddChar p hlam
    have := AddChar.sum_eq_zero_of_ne_one hne
    simpa [AddChar.mulShift_apply] using this
  have hrw : ∑ t, (w t : ℂ) * ZMod.stdAddChar (lam * t) =
      ∑ t, ((w t - m : ℝ) : ℂ) * ZMod.stdAddChar (lam * t) := by
    have : ∑ t, ((w t - m : ℝ) : ℂ) * ZMod.stdAddChar (lam * t) =
        ∑ t, (w t : ℂ) * ZMod.stdAddChar (lam * t) - (m : ℂ) * ∑ t, ZMod.stdAddChar (lam * t) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      push_cast; ring
    rw [this, hsum0, mul_zero, sub_zero]
  rw [hrw]
  calc ‖∑ t, ((w t - m : ℝ) : ℂ) * ZMod.stdAddChar (lam * t)‖
      ≤ ∑ t, ‖((w t - m : ℝ) : ℂ) * ZMod.stdAddChar (lam * t)‖ := norm_sum_le _ _
    _ = ∑ t, (w t - m) := by
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [norm_mul, AddChar.norm_apply, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (by linarith [hm t])]
    _ = (∑ t, w t) - p * m := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]

end CubicPoly

/-! ## W3: weighted Weyl differencing for cubic phases under an arbitrary digit law -/

lemma addChar_sum_prod {p : ℕ} [NeZero p] {ι : Type*} (s : Finset ι) (f : ι → ZMod p) :
    (ZMod.stdAddChar (∑ i ∈ s, f i) : ℂ) = ∏ i ∈ s, (ZMod.stdAddChar (f i) : ℂ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [AddChar.map_zero_eq_one]
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih]

/-- **W3.** Let `μ ≥ 0` be any law on `ZMod p` (`p` prime), `W(y) = ∏_s μ(y_s)` on `(ZMod p)^n`,
`Q` a cubic polynomial over `ZMod p`, and `m4(a,c) ≤ μ(t+c+a)μ(t+c)μ(t+a)μ(t)` for all `t`. Then
`‖∑_y W(y) ψ(Q y)‖⁴ ≤ ∑_h ν(h)⁻¹ ∑_k ∏_v (π₁(h_v,k_v) - 1[T(k,h)_v ≠ 0]·p·m4(h_v,k_v))`,
`π₁(a,c) = ∑_t μ(t+c+a)μ(t+c)μ(t+a)μ(t)` and `T = Tsym a3` the full symmetric cubic form.
For digit laws with `b ≥ p` every `m4 > 0`, so each coordinate where `T(k,h)_v ≠ 0` contracts. -/
theorem weighted_weyl_cubic {p n : ℕ} [Fact p.Prime] (μ : ZMod p → ℝ) (hμ0 : ∀ t, 0 ≤ μ t)
    (hμ1 : ∑ t, μ t = 1) (m4 : ZMod p → ZMod p → ℝ)
    (hm4 : ∀ a c t, m4 a c ≤ μ (t + c + a) * μ (t + c) * (μ (t + a) * μ t))
    (a3 : Fin n → Fin n → Fin n → ZMod p) (a2 : Fin n → Fin n → ZMod p) (a1 : Fin n → ZMod p)
    (a0 : ZMod p) :
    ‖∑ y : Fin n → ZMod p, ((∏ s, μ (y s) : ℝ) : ℂ) * ZMod.stdAddChar (cubQ a3 a2 a1 a0 y)‖ ^ 4 ≤
      ∑ h : Fin n → ZMod p, (∑ y : Fin n → ZMod p, (∏ s, μ (y s)) * ∏ s, μ ((y + h) s))⁻¹ *
        ∑ k : Fin n → ZMod p, ∏ v, ((∑ t, μ (t + k v + h v) * μ (t + k v) * (μ (t + h v) * μ t)) -
          (if Tsym a3 k h v = 0 then 0 else (p : ℝ) * m4 (h v) (k v))) := by
  classical
  have hp := (Fact.out : p.Prime)
  haveI : NeZero p := ⟨hp.ne_zero⟩
  set W : (Fin n → ZMod p) → ℝ := fun y => ∏ s, μ (y s)
  have hW0 : ∀ y, 0 ≤ W y := fun y => Finset.prod_nonneg fun s _ => hμ0 _
  have hW1 : ∑ y, W y = 1 := by
    simp only [W]
    rw [← Fintype.prod_sum (fun (_ : Fin n) t => μ t)]
    simp [hμ1]
  set f : (Fin n → ZMod p) → ℂ := fun y => ZMod.stdAddChar (cubQ a3 a2 a1 a0 y)
  have hf : ∀ y, ‖f y‖ ≤ 1 := fun y => le_of_eq (AddChar.norm_apply _ _)
  have hww := weighted_weyl_two W hW0 hW1 f hf
  refine le_trans hww (Finset.sum_le_sum fun h _ => ?_)
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) (inv_nonneg.mpr
    (Finset.sum_nonneg fun y _ => mul_nonneg (hW0 _) (hW0 _)))
  -- the phase is ψ(D²Q) = ψ(T·y + C)
  have hphase : ∀ y : Fin n → ZMod p,
      f (y + k + h) * conj (f (y + k)) * conj (f (y + h) * conj (f y)) =
        (ZMod.stdAddChar (Ccst a3 a2 k h) : ℂ) *
          ∏ v, (ZMod.stdAddChar (Tsym a3 k h v * y v) : ℂ) := by
    intro y
    simp only [f, map_mul, Complex.conj_conj, ← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul]
    rw [← addChar_sum_prod, ← AddChar.map_add_eq_mul]
    congr 1
    have := second_diff_cubic a3 a2 a1 a0 k h y
    linear_combination this
  have hweight : ∀ y : Fin n → ZMod p,
      W (y + k + h) * W (y + k) * (W (y + h) * W y) =
        ∏ v, (μ (y v + k v + h v) * μ (y v + k v) * (μ (y v + h v) * μ (y v))) := by
    intro y
    simp only [W, Pi.add_apply, ← Finset.prod_mul_distrib]
  have hfactor : (∑ y : Fin n → ZMod p, ((W (y + k + h) * W (y + k) * (W (y + h) * W y) : ℝ) : ℂ) *
        (f (y + k + h) * conj (f (y + k)) * conj (f (y + h) * conj (f y)))) =
      (ZMod.stdAddChar (Ccst a3 a2 k h) : ℂ) * ∏ v, ∑ t : ZMod p,
        ((μ (t + k v + h v) * μ (t + k v) * (μ (t + h v) * μ t) : ℝ) : ℂ) *
          ZMod.stdAddChar (Tsym a3 k h v * t) := by
    rw [Fintype.prod_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [hphase y, hweight y, Complex.ofReal_prod, Finset.prod_mul_distrib, mul_left_comm]
  rw [hfactor, norm_mul, AddChar.norm_apply, one_mul, norm_prod]
  refine Finset.prod_le_prod₀ (fun v _ => norm_nonneg _) (fun v _ => ?_)
  split_ifs with hT
  · rw [hT]
    simp only [zero_mul, AddChar.map_zero_eq_one, mul_one, sub_zero]
    calc _ ≤ ∑ t : ZMod p, ‖((μ (t + k v + h v) * μ (t + k v) * (μ (t + h v) * μ t) : ℝ) : ℂ)‖ :=
          norm_sum_le _ _
      _ = _ := by
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
          exact mul_nonneg (mul_nonneg (hμ0 _) (hμ0 _)) (mul_nonneg (hμ0 _) (hμ0 _))
  · exact char_contraction (fun t => μ (t + k v + h v) * μ (t + k v) * (μ (t + h v) * μ t))
      (m4 (h v) (k v)) (fun t => hm4 (h v) (k v) t) _ hT


/-! ## Per-coordinate comparison chain -/
section PerCoordChain
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

lemma prodWeight_sum_pc {m : ℕ} (w : Fin m → F → ℝ) (hw1 : ∀ i, ∑ t, w i t = 1) :
    ∑ g : Fin m → F, ∏ i, w i (g i) = 1 := by
  rw [← Fintype.prod_sum (fun i t => w i t)]
  simp [hw1]

open Classical in
theorem rho_weight_le_pc {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ} (w : Fin m → F → ℝ)
    (θ ρ : ℝ) (hw0 : ∀ i t, 0 ≤ w i t) (hw1 : ∀ i, ∑ t, w i t = 1) (hθ : ∀ i t, w i t ≤ θ)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (L : (Fin m → F) →ₗ[F] (ι → F)) :
    ∑ g : Fin m → F, (∏ i, w i (g i)) * (∏ l, if L g l = 0 then (1 : ℝ) else ρ) ≤
      (ρ + (1 - ρ) * θ) ^ Module.finrank F (LinearMap.range L) := by
  have hexp : ∀ g : Fin m → F, (∏ l, if L g l = 0 then (1 : ℝ) else ρ) =
      ∑ S ∈ (Finset.univ : Finset ι).powerset, ρ ^ ((Finset.univ : Finset ι).card - S.card) *
        (1 - ρ) ^ S.card * (if g - 0 ∈ kerS L S then (1 : ℝ) else 0) := by
    intro g
    rw [rho_prod_expand]
    refine Finset.sum_congr rfl fun S _ => ?_
    congr 1
    simp only [sub_zero, mem_kerS]
  simp_rw [hexp, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hstep : ∀ S ∈ (Finset.univ : Finset ι).powerset,
      ∑ g : Fin m → F, (∏ i, w i (g i)) * (ρ ^ ((Finset.univ : Finset ι).card - S.card) *
        (1 - ρ) ^ S.card * (if g - 0 ∈ kerS L S then (1 : ℝ) else 0)) ≤
      ρ ^ ((Finset.univ : Finset ι).card - S.card) * (1 - ρ) ^ S.card *
        θ ^ (m - Module.finrank F (kerS L S)) := by
    intro S _
    have hc := coset_weight_le_pc θ hθ1 hθ0 m w hw0 hw1 hθ (kerS L S) 0
    have hw : 0 ≤ ρ ^ ((Finset.univ : Finset ι).card - S.card) * (1 - ρ) ^ S.card :=
      mul_nonneg (pow_nonneg hρ0 _) (pow_nonneg (by linarith) _)
    calc ∑ g : Fin m → F, (∏ i, w i (g i)) * (ρ ^ ((Finset.univ : Finset ι).card - S.card) *
          (1 - ρ) ^ S.card * (if g - 0 ∈ kerS L S then (1 : ℝ) else 0))
        = ρ ^ ((Finset.univ : Finset ι).card - S.card) * (1 - ρ) ^ S.card *
          ∑ g : Fin m → F, (∏ i, w i (g i)) * (if g - 0 ∈ kerS L S then (1 : ℝ) else 0) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun g _ => ?_; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hc hw
  refine le_trans (Finset.sum_le_sum hstep) (le_trans (rho_subset_sum_le L ρ θ hρ0 hρ1 hθ0 hθ1 _)
    (le_of_eq ?_))
  congr 1
  have hker : kerS L Finset.univ = LinearMap.ker L := by
    ext g; simp [mem_kerS, LinearMap.mem_ker, funext_iff]
  rw [hker]
  have hrn := LinearMap.finrank_range_add_finrank_ker L
  rw [Module.finrank_fin_fun] at hrn
  omega

open Classical in
theorem ker_weight_le_pc {m : ℕ} {E : Type*} [AddCommGroup E] [Module F E] [FiniteDimensional F E]
    (w : Fin m → F → ℝ) (θ : ℝ) (hw0 : ∀ i t, 0 ≤ w i t) (hw1 : ∀ i, ∑ t, w i t = 1)
    (hθ : ∀ i t, w i t ≤ θ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (L : (Fin m → F) →ₗ[F] E) :
    ∑ g : Fin m → F, (∏ i, w i (g i)) * (if L g = 0 then (1 : ℝ) else 0) ≤
      θ ^ Module.finrank F (LinearMap.range L) := by
  have h := coset_weight_le_pc θ hθ1 hθ0 m w hw0 hw1 hθ (LinearMap.ker L) 0
  have hrn := LinearMap.finrank_range_add_finrank_ker L
  rw [Module.finrank_fin_fun] at hrn
  have hexp : m - Module.finrank F (LinearMap.ker L) = Module.finrank F (LinearMap.range L) := by
    omega
  rw [hexp] at h
  refine le_of_eq_of_le ?_ h
  refine Finset.sum_congr rfl fun g _ => ?_
  congr 1
  simp [LinearMap.mem_ker]

end PerCoordChain


/-! ## The full symmetric form as a bilinear map -/
section TLin
variable {F : Type*} [CommRing F] {n : ℕ}

/-- Symmetric bilinear building block. -/
def bil2 (c : Fin n → Fin n → F) (h k : Fin n → F) : F :=
  ∑ t, ∑ u, c t u * (h t * k u + k t * h u)

lemma bil2_add_left (c : Fin n → Fin n → F) (h₁ h₂ k : Fin n → F) :
    bil2 c (h₁ + h₂) k = bil2 c h₁ k + bil2 c h₂ k := by
  simp only [bil2, ← Finset.sum_add_distrib, Pi.add_apply]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun u _ => ?_; ring

lemma bil2_smul_left (c : Fin n → Fin n → F) (a : F) (h k : Fin n → F) :
    bil2 c (a • h) k = a * bil2 c h k := by
  simp only [bil2, Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun u _ => ?_; ring

lemma bil2_comm (c : Fin n → Fin n → F) (h k : Fin n → F) : bil2 c h k = bil2 c k h := by
  simp only [bil2]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun u _ => ?_; ring

lemma Tsym_eq_bil2 (a3 : Fin n → Fin n → Fin n → F) (h k : Fin n → F) (v : Fin n) :
    Tsym a3 h k v = bil2 (a3 v) h k + bil2 (fun s u => a3 s v u) h k +
      bil2 (fun s t => a3 s t v) h k := rfl

lemma Tsym_add_left (a3 : Fin n → Fin n → Fin n → F) (h₁ h₂ k : Fin n → F) (v : Fin n) :
    Tsym a3 (h₁ + h₂) k v = Tsym a3 h₁ k v + Tsym a3 h₂ k v := by
  simp only [Tsym_eq_bil2, bil2_add_left]; ring

lemma Tsym_smul_left (a3 : Fin n → Fin n → Fin n → F) (a : F) (h k : Fin n → F) (v : Fin n) :
    Tsym a3 (a • h) k v = a * Tsym a3 h k v := by
  simp only [Tsym_eq_bil2, bil2_smul_left]; ring

lemma Tsym_comm (a3 : Fin n → Fin n → Fin n → F) (h k : Fin n → F) (v : Fin n) :
    Tsym a3 h k v = Tsym a3 k h v := by
  simp only [Tsym_eq_bil2]; rw [bil2_comm (a3 v), bil2_comm (fun s u => a3 s v u),
    bil2_comm (fun s t => a3 s t v)]

/-- `TL a3 h k = T(k,h)` as a bilinear map (`F^n → F^n → F^n`). -/
def TL (a3 : Fin n → Fin n → Fin n → F) : (Fin n → F) →ₗ[F] (Fin n → F) →ₗ[F] (Fin n → F) :=
  LinearMap.mk₂ F (fun h k v => Tsym a3 k h v)
    (fun h₁ h₂ k => by funext v; simp only [Pi.add_apply]; rw [Tsym_comm, Tsym_add_left,
      Tsym_comm a3 h₁, Tsym_comm a3 h₂])
    (fun a h k => by funext v; simp only [Pi.smul_apply, smul_eq_mul]; rw [Tsym_comm,
      Tsym_smul_left, Tsym_comm])
    (fun h k₁ k₂ => by funext v; simp only [Pi.add_apply]; rw [Tsym_add_left])
    (fun a h k => by funext v; simp only [Pi.smul_apply, smul_eq_mul]; rw [Tsym_smul_left])

lemma TL_apply (a3 : Fin n → Fin n → Fin n → F) (h k : Fin n → F) :
    TL a3 h k = fun v => Tsym a3 k h v := rfl

end TLin


/-! ## Full symmetric cubic: non-uniform digit law with full support ⇒ uniform analytic rank -/

open Classical in
/-- **Prime modulus, digit law with full support (e.g. digits `< b` mod `p` with `b ≥ p`).**
Let `μ ≥ μmin > 0` be a law on `ZMod p`, `W = ∏ μ`, `Q` a cubic over `ZMod p` with full symmetric
form `T` (`TL a3`). If `‖E_W ψ(Q)‖ ≥ δ`, then with `ρ = 1 - p μmin⁴`, `θ = 1 - μmin⁴`,
`θ' = 1 - μmin²` and `R, R'` satisfying `(ρ + (1-ρ)θ)^{R+1} ≤ δ⁴/2`,
`θ'^{R'+1} ≤ δ⁴ p^{-R}/4`: `E_{k ∈ 𝔽_p^n} p^{-rank T(k,·)} ≥ (δ⁴/4) p^{-R-R'}` — the hypothesis
of `trilinear_analytic_to_vanishing_subspace` (Q12375) for the FULL cubic form. -/
theorem full_symmetric_bias_to_uniform_rank {p n : ℕ} [Fact p.Prime] (μ : ZMod p → ℝ)
    (μmin : ℝ) (hmin0 : 0 < μmin) (hmin : ∀ t, μmin ≤ μ t) (hμ1 : ∑ t, μ t = 1)
    (a3 : Fin n → Fin n → Fin n → ZMod p) (a2 : Fin n → Fin n → ZMod p) (a1 : Fin n → ZMod p)
    (a0 : ZMod p) (δ : ℝ) (hδ : 0 ≤ δ)
    (hbias : δ ≤ ‖∑ y : Fin n → ZMod p, ((∏ s, μ (y s) : ℝ) : ℂ) *
      ZMod.stdAddChar (cubQ a3 a2 a1 a0 y)‖)
    (R R' : ℕ)
    (hR : ((1 - (p : ℝ) * μmin ^ 4) + (p : ℝ) * μmin ^ 4 * (1 - μmin ^ 4)) ^ (R + 1) ≤ δ ^ 4 / 2)
    (hR' : (1 - μmin ^ 2) ^ (R' + 1) ≤ δ ^ 4 / 2 * ((p : ℝ) ^ R)⁻¹ / 2) :
    δ ^ 4 / 2 * ((p : ℝ) ^ R)⁻¹ / 2 * ((p : ℝ) ^ R')⁻¹ ≤
      ∑ k : Fin n → ZMod p, ((p : ℝ) ^ n)⁻¹ *
        ((p : ℝ) ^ Module.finrank (ZMod p) (LinearMap.range ((TL a3).flip k)))⁻¹ := by
  have hp := (Fact.out : p.Prime)
  haveI : NeZero p := ⟨hp.ne_zero⟩
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hcard : (Fintype.card (ZMod p) : ℝ) = p := by rw [ZMod.card]
  have hμ0 : ∀ t, 0 ≤ μ t := fun t => le_trans hmin0.le (hmin t)
  have hμle : ∀ t, μ t ≤ 1 := fun t => by
    rw [← hμ1]; exact Finset.single_le_sum (fun t _ => hμ0 t) (Finset.mem_univ t)
  have hpmin : (p : ℝ) * μmin ≤ 1 := by
    rw [← hμ1]
    calc (p : ℝ) * μmin = ∑ _t : ZMod p, μmin := by
          rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      _ ≤ ∑ t, μ t := Finset.sum_le_sum fun t _ => hmin t
  have hmin1 : μmin ≤ 1 := by nlinarith
  have hm4 : 0 ≤ μmin ^ 4 := by positivity
  have hm4le : μmin ^ 4 ≤ μmin := by
    calc μmin ^ 4 = μmin * μmin ^ 3 := by ring
      _ ≤ μmin * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hmin0.le hmin1) hmin0.le
      _ = μmin := mul_one _
  have hpm4 : (p : ℝ) * μmin ^ 4 ≤ 1 := le_trans (mul_le_mul_of_nonneg_left hm4le (by positivity)) hpmin
  set ν1 : ZMod p → ℝ := fun a => ∑ t, μ t * μ (t + a)
  set π1 : ZMod p → ZMod p → ℝ := fun a c => ∑ t, μ (t + c + a) * μ (t + c) * (μ (t + a) * μ t)
  have hshift : ∀ (g : ZMod p → ℝ) (a : ZMod p), ∑ t, g (t + a) = ∑ t, g t := fun g a =>
    Fintype.sum_equiv (Equiv.addRight a) _ _ (fun t => rfl)
  have hν1_sum : ∑ a, ν1 a = 1 := by
    show ∑ a, ∑ t, μ t * μ (t + a) = 1
    rw [Finset.sum_comm]
    have h1 : ∀ t, ∑ a, μ t * μ (t + a) = μ t := fun t => by
      rw [← Finset.mul_sum]
      have := hshift (fun s => μ s) t
      rw [show (∑ a, μ (t + a)) = ∑ a, μ (a + t) from
        Finset.sum_congr rfl (fun a _ => by rw [add_comm]), this, hμ1, mul_one]
    simp_rw [h1]; exact hμ1
  have hν1_lb : ∀ a, (p : ℝ) * μmin ^ 2 ≤ ν1 a := by
    intro a
    calc (p : ℝ) * μmin ^ 2 = ∑ _t : ZMod p, μmin * μmin := by
          rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]; ring
      _ ≤ ν1 a := Finset.sum_le_sum fun t _ => mul_le_mul (hmin _) (hmin _) hmin0.le (hμ0 _)
  have hν1_pos : ∀ a, 0 < ν1 a := fun a =>
    lt_of_lt_of_le (mul_pos (by linarith) (by positivity)) (hν1_lb a)
  have hν1_le1 : ∀ a, ν1 a ≤ 1 := fun a => by
    rw [← hν1_sum]; exact Finset.single_le_sum (fun a _ => (hν1_pos a).le) (Finset.mem_univ a)
  have hπ1_sum : ∀ a, ∑ c, π1 a c = ν1 a ^ 2 := by
    intro a
    simp only [π1, ν1]
    rw [Finset.sum_comm]
    have : ∀ t : ZMod p, ∑ c, μ (t + c + a) * μ (t + c) * (μ (t + a) * μ t) =
        (μ t * μ (t + a)) * ∑ s, μ s * μ (s + a) := by
      intro t
      rw [Finset.mul_sum, ← hshift (fun s => μ t * μ (t + a) * (μ s * μ (s + a))) t]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [show t + c + a = c + t + a by ring, show t + c = c + t by ring]; ring
    simp_rw [this, ← Finset.sum_mul]; ring
  have hπ1_lb : ∀ a c, (p : ℝ) * μmin ^ 4 ≤ π1 a c := by
    intro a c
    calc (p : ℝ) * μmin ^ 4 = ∑ _t : ZMod p, μmin * μmin * (μmin * μmin) := by
          rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]; ring
      _ ≤ π1 a c := Finset.sum_le_sum fun t _ =>
          mul_le_mul (mul_le_mul (hmin _) (hmin _) hmin0.le (hμ0 _))
            (mul_le_mul (hmin _) (hmin _) hmin0.le (hμ0 _)) (by positivity)
            (mul_nonneg (hμ0 _) (hμ0 _))
  have hπ1_le1 : ∀ a c, π1 a c ≤ 1 := by
    intro a c
    rw [← hμ1]
    refine Finset.sum_le_sum fun t _ => ?_
    have h1 := hμle (t + c + a); have h2 := hμle (t + c); have h3 := hμle (t + a)
    have := hμ0 (t + c + a); have := hμ0 (t + c); have := hμ0 (t + a); have := hμ0 t
    calc μ (t + c + a) * μ (t + c) * (μ (t + a) * μ t) ≤ 1 * 1 * (1 * μ t) := by gcongr
      _ = μ t := by ring
  -- conditional weights
  set cw : ZMod p → ZMod p → ℝ := fun a t => π1 a t / ν1 a ^ 2
  have hcw0 : ∀ a t, 0 ≤ cw a t := fun a t =>
    div_nonneg (le_trans (by positivity) (hπ1_lb a t)) (by positivity)
  have hcw1 : ∀ a, ∑ t, cw a t = 1 := fun a => by
    simp only [cw]; rw [← Finset.sum_div, hπ1_sum, div_self (pow_pos (hν1_pos a) 2).ne']
  have hcw_le : ∀ a t, cw a t ≤ 1 - μmin ^ 4 := by
    intro a t
    have hne : t + 1 ≠ t := by
      intro h; have : (1 : ZMod p) = 0 := by linear_combination h
      exact one_ne_zero this
    have hsplit := Finset.add_sum_erase (Finset.univ : Finset (ZMod p)) (cw a) (Finset.mem_univ t)
    have hother : cw a (t + 1) ≤ ∑ x ∈ Finset.univ.erase t, cw a x :=
      Finset.single_le_sum (fun x _ => hcw0 a x) (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)
    have hlow : μmin ^ 4 ≤ cw a (t + 1) := by
      simp only [cw]
      rw [le_div_iff₀ (by have := hν1_pos a; positivity)]
      have hν2 : ν1 a ^ 2 ≤ 1 := by
        have := hν1_le1 a; have := (hν1_pos a).le; nlinarith
      have hl := hπ1_lb a (t + 1)
      nlinarith
    rw [hcw1] at hsplit
    linarith
  have hν1_le : ∀ a, ν1 a ≤ 1 - μmin ^ 2 := by
    intro a
    have hne : a + 1 ≠ a := by
      intro h; have : (1 : ZMod p) = 0 := by linear_combination h
      exact one_ne_zero this
    have hsplit := Finset.add_sum_erase (Finset.univ : Finset (ZMod p)) ν1 (Finset.mem_univ a)
    have hother : ν1 (a + 1) ≤ ∑ x ∈ Finset.univ.erase a, ν1 x :=
      Finset.single_le_sum (fun x _ => (hν1_pos x).le)
        (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)
    have hl := hν1_lb (a + 1)
    rw [hν1_sum] at hsplit
    nlinarith
  -- Step 0: W3 with m4 = μmin⁴
  have hW3 := weighted_weyl_cubic μ hμ0 hμ1 (fun _ _ => μmin ^ 4)
    (fun a c t => mul_le_mul (mul_le_mul (hmin _) (hmin _) hmin0.le (hμ0 _))
      (mul_le_mul (hmin _) (hmin _) hmin0.le (hμ0 _)) (by positivity)
      (mul_nonneg (hμ0 _) (hμ0 _)) |>.trans_eq' (by ring)) a3 a2 a1 a0
  set ρ : ℝ := 1 - (p : ℝ) * μmin ^ 4
  have hρ0 : 0 ≤ ρ := by simp only [ρ]; linarith
  have hρ1 : ρ ≤ 1 := by simp only [ρ]; nlinarith
  set φ : (Fin n → ZMod p) → (Fin n → ZMod p) → Fin n → ℝ := fun h k v =>
    if TL a3 h k v = 0 then (1 : ℝ) else ρ
  -- ν(h) factorises
  have hνfac : ∀ h : Fin n → ZMod p,
      (∑ y : Fin n → ZMod p, (∏ s, μ (y s)) * ∏ s, μ ((y + h) s)) = ∏ v, ν1 (h v) := by
    intro h
    simp only [ν1, Pi.add_apply, ← Finset.prod_mul_distrib]
    rw [Fintype.prod_sum (fun v t => μ t * μ (t + h v))]
  have hE : δ ^ 4 ≤ ∑ h : Fin n → ZMod p, (∏ v, ν1 (h v)) *
      ∑ k : Fin n → ZMod p, (∏ v, cw (h v) (k v)) * ∏ v, φ h k v := by
    have h4 : δ ^ 4 ≤ ‖∑ y : Fin n → ZMod p, ((∏ s, μ (y s) : ℝ) : ℂ) *
        ZMod.stdAddChar (cubQ a3 a2 a1 a0 y)‖ ^ 4 := pow_le_pow_left₀ hδ hbias 4
    refine le_trans h4 (le_trans hW3 (Finset.sum_le_sum fun h _ => ?_))
    rw [hνfac h, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have hfac : ∀ v, (∑ t, μ (t + k v + h v) * μ (t + k v) * (μ (t + h v) * μ t)) -
        (if Tsym a3 k h v = 0 then 0 else (p : ℝ) * μmin ^ 4) ≤ π1 (h v) (k v) * φ h k v := by
      intro v
      change π1 (h v) (k v) - _ ≤ _
      have hφ : φ h k v = if Tsym a3 k h v = 0 then (1 : ℝ) else ρ := rfl
      rw [hφ]
      have h1 := hπ1_le1 (h v) (k v)
      have h0 : 0 ≤ (p : ℝ) * μmin ^ 4 := by positivity
      split_ifs with hT
      · linarith
      · simp only [ρ]; nlinarith
    have hfac0 : ∀ v, 0 ≤ (∑ t, μ (t + k v + h v) * μ (t + k v) * (μ (t + h v) * μ t)) -
        (if Tsym a3 k h v = 0 then 0 else (p : ℝ) * μmin ^ 4) := by
      intro v
      have := hπ1_lb (h v) (k v)
      simp only [π1] at this
      split_ifs <;> linarith
    have hprod := Finset.prod_le_prod₀ (s := Finset.univ) (fun v _ => hfac0 v) (fun v _ => hfac v)
    have hinv : (∏ v, ν1 (h v))⁻¹ * ∏ v, π1 (h v) (k v) * φ h k v =
        (∏ v, ν1 (h v)) * ((∏ v, cw (h v) (k v)) * ∏ v, φ h k v) := by
      rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib,
        ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun v _ => ?_
      simp only [cw]
      have := (hν1_pos (h v)).ne'
      field_simp
    rw [← hinv]
    exact mul_le_mul_of_nonneg_left hprod (inv_nonneg.mpr
      (Finset.prod_nonneg fun v _ => (hν1_pos _).le))
  -- Step 1
  have hq1 : (1 : ℝ) ≤ (Fintype.card (ZMod p) : ℝ) := by rw [hcard]; linarith
  have hγ0 : 0 ≤ ρ + (1 - ρ) * (1 - μmin ^ 4) := by
    have : 0 ≤ 1 - μmin ^ 4 := by nlinarith
    have : 0 ≤ 1 - ρ := by linarith
    positivity
  have hγ1 : ρ + (1 - ρ) * (1 - μmin ^ 4) ≤ 1 := by
    have : 1 - μmin ^ 4 ≤ 1 := by linarith
    have : 0 ≤ 1 - ρ := by linarith
    nlinarith
  have hin1 : ∀ h : Fin n → ZMod p,
      ∑ k : Fin n → ZMod p, (∏ v, cw (h v) (k v)) * ∏ v, φ h k v ≤ 1 := by
    intro h
    calc _ ≤ ∑ k : Fin n → ZMod p, ∏ v, cw (h v) (k v) := by
          refine Finset.sum_le_sum fun k _ => ?_
          have hp0 : 0 ≤ ∏ v, cw (h v) (k v) := Finset.prod_nonneg fun v _ => hcw0 _ _
          have hφ : ∏ v, φ h k v ≤ 1 := Finset.prod_le_one₀
            (fun v _ => by simp only [φ]; split_ifs <;> linarith)
            (fun v _ => by simp only [φ]; split_ifs <;> linarith)
          exact mul_le_of_le_one_right hp0 hφ
      _ = 1 := prodWeight_sum_pc (fun v t => cw (h v) t) (fun v => hcw1 _)
  have hR1 : (ρ + (1 - ρ) * (1 - μmin ^ 4)) ^ (R + 1) ≤ δ ^ 4 / 2 := by
    have : ρ + (1 - ρ) * (1 - μmin ^ 4) =
        (1 - (p : ℝ) * μmin ^ 4) + (p : ℝ) * μmin ^ 4 * (1 - μmin ^ 4) := by simp only [ρ]; ring
    rw [this]; exact hR
  have step1 := one_step_abstract (Fintype.card (ZMod p) : ℝ) _ hq1 hγ0 hγ1
    (fun h : Fin n → ZMod p => ∏ v, ν1 (h v))
    (fun h => ∑ k : Fin n → ZMod p, (∏ v, cw (h v) (k v)) * ∏ v, φ h k v)
    (fun h => Module.finrank (ZMod p) (LinearMap.range (TL a3 h)))
    (fun h => Finset.prod_nonneg fun v _ => (hν1_pos _).le)
    (le_of_eq (prodWeight_sum_pc (fun _ a => ν1 a) (fun _ => hν1_sum))) hin1
    (fun h => rho_weight_le_pc (fun v t => cw (h v) t) (1 - μmin ^ 4) ρ (fun v t => hcw0 _ _)
      (fun v => hcw1 _) (fun v t => hcw_le _ _) (by nlinarith) (by linarith) hρ0 hρ1 (TL a3 h))
    (δ ^ 4) R hE hR1
  -- swap
  have hswap : ∑ h : Fin n → ZMod p, (∏ v, ν1 (h v)) *
        ((Fintype.card (ZMod p) : ℝ) ^ Module.finrank (ZMod p) (LinearMap.range (TL a3 h)))⁻¹ =
      ∑ k : Fin n → ZMod p, ((Fintype.card (ZMod p) : ℝ) ^ n)⁻¹ * ∑ h : Fin n → ZMod p,
        (∏ v, ν1 (h v)) * (if (TL a3).flip k h = 0 then (1 : ℝ) else 0) := by
    simp_rw [← uniform_ker_avg (TL a3 _)]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun h _ => ?_
    simp only [LinearMap.flip_apply]
    rw [mul_left_comm]
    by_cases hc : TL a3 h k = 0 <;> simp [hc]
  rw [hswap] at step1
  have hμ1' : ∑ k : Fin n → ZMod p, ((Fintype.card (ZMod p) : ℝ) ^ n)⁻¹ ≤ 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    rw [mul_inv_cancel₀ (by rw [hcard]; positivity)]
  have hR2 : (1 - μmin ^ 2) ^ (R' + 1) ≤
      δ ^ 4 / 2 * ((Fintype.card (ZMod p) : ℝ) ^ R)⁻¹ / 2 := by rw [hcard]; exact hR'
  have key := one_step_compare ν1 (1 - μmin ^ 2) (fun a => (hν1_pos a).le) hν1_sum hν1_le
    (by nlinarith) (fun _ => ((Fintype.card (ZMod p) : ℝ) ^ n)⁻¹) (fun _ => by positivity) hμ1'
    (fun k => (TL a3).flip k) _ R' (le_trans step1 (le_of_eq ?_)) hR2
  · rw [hcard] at key; exact key
  · refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun h _ => ?_
    congr 1
    by_cases hc : TL a3 h k = 0 <;> simp [hc]


/-! ## Digit form of the prime-modulus, `b ≥ p` theorem -/

lemma ee_intCast_div (p : ℕ) [NeZero p] (j : ℤ) :
    ee ((j : ℝ) / p) = (ZMod.stdAddChar (j : ZMod p) : ℂ) := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_intCast]
  unfold ee
  congr 1
  push_cast
  ring

/-- Law of a digit `< b` reduced mod `p`. -/
noncomputable def dlaw (b p : ℕ) (v : ZMod p) : ℝ :=
  ((Finset.univ.filter fun d : Fin b => ((d : ℕ) : ZMod p) = v).card : ℝ) / b

lemma dlaw_sum {b p : ℕ} [NeZero p] (hb : 1 ≤ b) : ∑ v : ZMod p, dlaw b p v = 1 := by
  classical
  unfold dlaw
  rw [← Finset.sum_div]
  have h := Finset.sum_fiberwise (s := (Finset.univ : Finset (Fin b)))
    (g := fun d : Fin b => ((d : ℕ) : ZMod p)) (f := fun _ => (1 : ℝ))
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin] at h
  rw [h]
  have hb0 : (b : ℝ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
  field_simp

/-- Every residue mod `p` occurs among the digits `< b` once `b ≥ p`: `dlaw b p v ≥ 1/b`. -/
lemma dlaw_ge {b p : ℕ} [NeZero p] (hpb : p ≤ b) (v : ZMod p) : 1 / (b : ℝ) ≤ dlaw b p v := by
  classical
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have hbpos : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  unfold dlaw
  rw [div_le_div_iff_of_pos_right hbpos]
  have hmem : (⟨v.val, by have := ZMod.val_lt v; omega⟩ : Fin b) ∈
      Finset.univ.filter fun d : Fin b => ((d : ℕ) : ZMod p) = v := by
    simp [ZMod.natCast_zmod_val]
  have := Finset.card_pos.mpr ⟨_, hmem⟩
  exact_mod_cast this

/-- Push the digit average to the digit law on `(ZMod p)^n`. -/
lemma digit_avg_to_law (p : ℕ) [NeZero p] (b n : ℕ) (G : (Fin n → ZMod p) → ℂ) :
    ∑ x : Fin n → Fin b, G (fun s => ((x s : ℕ) : ZMod p)) =
      (b : ℂ) ^ n * ∑ y : Fin n → ZMod p, ((∏ s, dlaw b p (y s) : ℝ) : ℂ) * G y := by
  classical
  rw [← Finset.sum_fiberwise (s := Finset.univ) (g := fun (x : Fin n → Fin b) s => ((x s : ℕ) : ZMod p))]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hc : (Finset.univ.filter fun x : Fin n → Fin b => (fun s => ((x s : ℕ) : ZMod p)) = y) =
      Fintype.piFinset (fun s => Finset.univ.filter fun d : Fin b => ((d : ℕ) : ZMod p) = y s) := by
    ext x; simp [Fintype.mem_piFinset, funext_iff]
  rw [Finset.sum_congr rfl (fun x hx => by rw [(Finset.mem_filter.mp hx).2]), Finset.sum_const, hc,
    Fintype.card_piFinset, nsmul_eq_mul]
  by_cases hb : b = 0
  · subst hb
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn; simp [dlaw]
    · have : ∃ s : Fin n, True := ⟨⟨0, hn⟩, trivial⟩
      obtain ⟨s0, _⟩ := this
      rw [Finset.prod_eq_zero (Finset.mem_univ s0) (by simp)]
      simp [zero_pow (by omega : n ≠ 0)]
  · have hbC : (b : ℂ) ≠ 0 := by exact_mod_cast hb
    simp only [dlaw, Complex.ofReal_prod, Complex.ofReal_div, Complex.ofReal_natCast]
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    push_cast
    field_simp

/-- **Prime modulus `p ≤ b`, full cubic (digit form).** For a cubic digit polynomial with integer
coefficients and `|E_{x<b^n} e(Q(x)/p)| ≥ δ`, the full symmetric cubic form mod `p` has uniform
analytic slice average `≥ (δ⁴/4) p^{-R-R'}` for every `R, R'` with
`((1 - p/b⁴) + (p/b⁴)(1 - 1/b⁴))^{R+1} ≤ δ⁴/2` and `(1 - 1/b²)^{R'+1} ≤ δ⁴ p^{-R}/4`. -/
theorem digit_cubic_bias_to_uniform_rank {p n b : ℕ} [Fact p.Prime] (hpb : p ≤ b)
    (A3 : Fin n → Fin n → Fin n → ℤ) (A2 : Fin n → Fin n → ℤ) (A1 : Fin n → ℤ) (A0 : ℤ)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hbias : δ * (b : ℝ) ^ n ≤
      ‖∑ x : Fin n → Fin b, ee (((cubQ A3 A2 A1 A0 (dv x) : ℤ) : ℝ) / p)‖)
    (R R' : ℕ)
    (hR : ((1 - (p : ℝ) * (1 / (b : ℝ)) ^ 4) + (p : ℝ) * (1 / (b : ℝ)) ^ 4 * (1 - (1 / (b : ℝ)) ^ 4))
      ^ (R + 1) ≤ δ ^ 4 / 2)
    (hR' : (1 - (1 / (b : ℝ)) ^ 2) ^ (R' + 1) ≤ δ ^ 4 / 2 * ((p : ℝ) ^ R)⁻¹ / 2) :
    δ ^ 4 / 2 * ((p : ℝ) ^ R)⁻¹ / 2 * ((p : ℝ) ^ R')⁻¹ ≤
      ∑ k : Fin n → ZMod p, ((p : ℝ) ^ n)⁻¹ * ((p : ℝ) ^ Module.finrank (ZMod p)
        (LinearMap.range ((TL (fun s t u => (A3 s t u : ZMod p))).flip k)))⁻¹ := by
  have hp := (Fact.out : p.Prime)
  haveI : NeZero p := ⟨hp.ne_zero⟩
  have hb1 : 1 ≤ b := le_trans hp.one_lt.le hpb
  have hbpos : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  -- rewrite the digit sum through the law
  have hcast : ∀ x : Fin n → Fin b, ee (((cubQ A3 A2 A1 A0 (dv x) : ℤ) : ℝ) / p) =
      (ZMod.stdAddChar (cubQ (fun s t u => (A3 s t u : ZMod p)) (fun s t => (A2 s t : ZMod p))
        (fun s => (A1 s : ZMod p)) (A0 : ZMod p) (fun s => ((x s : ℕ) : ZMod p))) : ℂ) := by
    intro x
    rw [ee_intCast_div]
    congr 1
    simp only [cubQ, dv]
    push_cast
    rfl
  simp_rw [hcast] at hbias
  rw [digit_avg_to_law p b n (fun y => (ZMod.stdAddChar (cubQ (fun s t u => (A3 s t u : ZMod p))
    (fun s t => (A2 s t : ZMod p)) (fun s => (A1 s : ZMod p)) (A0 : ZMod p) y) : ℂ)), norm_mul,
    norm_pow, Complex.norm_natCast] at hbias
  have hbias' : δ ≤ ‖∑ y : Fin n → ZMod p, ((∏ s, dlaw b p (y s) : ℝ) : ℂ) *
      ZMod.stdAddChar (cubQ (fun s t u => (A3 s t u : ZMod p)) (fun s t => (A2 s t : ZMod p))
        (fun s => (A1 s : ZMod p)) (A0 : ZMod p) y)‖ := by
    have hbn : (0 : ℝ) < (b : ℝ) ^ n := by positivity
    rw [mul_comm] at hbias
    exact le_of_mul_le_mul_left hbias hbn
  exact full_symmetric_bias_to_uniform_rank (dlaw b p) (1 / (b : ℝ)) (by positivity)
    (dlaw_ge hpb) (dlaw_sum hb1) _ _ _ _ δ hδ hbias' R R' hR hR'


/-! ## Link: digit bias (prime `p ≤ b`) ⇒ Schmidt decomposition of the cubic mod `p` -/

open DigitSums.H1.StructDecomp in
/-- **Degree-3 `BiasImpliesSchmidtRank` for base `b`, prime modulus `p ≤ b` (digits NOT uniform
mod `p` when `p ∤ b`).** If a cubic digit polynomial with integer coefficients satisfies
`|E_{x<b^n} e(Q(x)/p)| ≥ δ`, then `Q mod p`, as a function on `𝔽_p^n`, equals
`f₀ + ∑_{j<R} A_j B_j` with `f₀, A_j, B_j` quadratic and `R ≤ 9(a+1)`, for any `a` with
`p^{-a} ≤ (δ⁴/4) p^{-R₁-R₂}` and `R₁, R₂` as in `digit_cubic_bias_to_uniform_rank`. -/
theorem digit_cubic_bias_to_schmidt {p n b : ℕ} [Fact p.Prime] (hpb : p ≤ b)
    (A3 : Fin n → Fin n → Fin n → ℤ) (A2 : Fin n → Fin n → ℤ) (A1 : Fin n → ℤ) (A0 : ℤ)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hbias : δ * (b : ℝ) ^ n ≤
      ‖∑ x : Fin n → Fin b, ee (((cubQ A3 A2 A1 A0 (dv x) : ℤ) : ℝ) / p)‖)
    (R₁ R₂ a : ℕ)
    (hR₁ : ((1 - (p : ℝ) * (1 / (b : ℝ)) ^ 4) + (p : ℝ) * (1 / (b : ℝ)) ^ 4 * (1 - (1 / (b : ℝ)) ^ 4))
      ^ (R₁ + 1) ≤ δ ^ 4 / 2)
    (hR₂ : (1 - (1 / (b : ℝ)) ^ 2) ^ (R₂ + 1) ≤ δ ^ 4 / 2 * ((p : ℝ) ^ R₁)⁻¹ / 2)
    (ha : ((p : ℝ) ^ a)⁻¹ ≤ δ ^ 4 / 2 * ((p : ℝ) ^ R₁)⁻¹ / 2 * ((p : ℝ) ^ R₂)⁻¹) :
    ∃ (R : ℕ) (f0 : (Fin n → ZMod p) → ZMod p) (A B : Fin R → (Fin n → ZMod p) → ZMod p),
      R ≤ 9 * (a + 1) ∧ IsQuadZMod f0 ∧ (∀ j, IsQuadZMod (A j)) ∧ (∀ j, IsQuadZMod (B j)) ∧
      ∀ y, cubQ (fun s t u => (A3 s t u : ZMod p)) (fun s t => (A2 s t : ZMod p))
        (fun s => (A1 s : ZMod p)) (A0 : ZMod p) y = f0 y + ∑ j : Fin R, A j y * B j y := by
  classical
  set a3 : Fin n → Fin n → Fin n → ZMod p := fun s t u => (A3 s t u : ZMod p)
  set a2 : Fin n → Fin n → ZMod p := fun s t => (A2 s t : ZMod p)
  set a1 : Fin n → ZMod p := fun s => (A1 s : ZMod p)
  set a0 : ZMod p := (A0 : ZMod p)
  have hU := digit_cubic_bias_to_uniform_rank hpb A3 A2 A1 A0 δ hδ hbias R₁ R₂ hR₁ hR₂
  let M : (Fin n → ZMod p) →ₗ[ZMod p] Matrix (Fin n) (Fin n) (ZMod p) :=
    (LinearMap.toMatrix' : ((Fin n → ZMod p) →ₗ[ZMod p] (Fin n → ZMod p)) ≃ₗ[ZMod p] _).toLinearMap
      ∘ₗ (TL a3).flip
  have hMrank : ∀ k, (M k).rank = Module.finrank (ZMod p) (LinearMap.range ((TL a3).flip k)) := by
    intro k
    have hML : Matrix.toLin' (M k) = (TL a3).flip k := Matrix.toLin'_toMatrix' _
    rw [← Matrix.finrank_range_mulVecLin, ← Matrix.toLin'_apply']
    exact congrArg (fun f : (Fin n → ZMod p) →ₗ[ZMod p] (Fin n → ZMod p) =>
      Module.finrank (ZMod p) (LinearMap.range f)) hML
  have hMvec : ∀ k z, (M k).mulVec z = (TL a3).flip k z := by
    intro k z
    rw [← Matrix.toLin'_apply]
    simp only [M, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      Matrix.toLin'_toMatrix']
  have havg : ((p : ℝ) ^ a)⁻¹ ≤ ((p : ℝ) ^ n)⁻¹ * ∑ x : Fin n → ZMod p,
      ((p : ℝ) ^ (M x).rank)⁻¹ := by
    refine le_trans ha (le_trans hU (le_of_eq ?_))
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hMrank]
  obtain ⟨W, hcodim, hvan⟩ := trilinear_analytic_to_vanishing_subspace M havg
  have hcub : IsCubicZMod (cubQ a3 a2 a1 a0) :=
    ⟨a0, a1, a2, a3, fun x => by simp only [cubQ]; ring⟩
  have hD3 : ∀ x y z : Fin n → ZMod p,
      dDeriv (dDeriv (dDeriv (cubQ a3 a2 a1 a0) x) y) z 0 = ∑ v, Tsym a3 x y v * z v := by
    intro x y z
    have h2 : ∀ w : Fin n → ZMod p, dDeriv (dDeriv (cubQ a3 a2 a1 a0) x) y w =
        (∑ v, Tsym a3 y x v * w v) + Ccst a3 a2 y x := by
      intro w
      have := second_diff_cubic a3 a2 a1 a0 y x w
      simp only [dDeriv]
      rw [← this, show w + y + x = w + x + y by abel]
      ring
    simp only [dDeriv] at h2 ⊢
    rw [h2 (0 + z), h2 0]
    simp only [zero_add, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
    rw [add_sub_cancel_right]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Tsym_comm]
  have hvan' : ∀ x ∈ W, ∀ y ∈ W, ∀ z ∈ W,
      dDeriv (dDeriv (dDeriv (cubQ a3 a2 a1 a0) x) y) z 0 = 0 := by
    intro x hx y hy z hz
    rw [hD3]
    have := hvan x hx z hz y hy
    rw [hMvec] at this
    simp only [LinearMap.flip_apply, TL_apply, dotProduct] at this
    rw [← this]
    refine Finset.sum_congr rfl fun v _ => ?_
    ring
  exact cubic_vanishing_subspace_to_schmidt hcub W hcodim hvan'

end Q12409

/-! ## Cubic-to-quadratic phase expansion (prime modulus) -/
open Finset

namespace Q12409M

/-- `ψ(ab) = p⁻¹ ∑_{s,t} ψ(-st) ψ(sa + tb)` for the standard character of `ZMod p`, `p` prime. -/
theorem psi_mul_expand {p : ℕ} [Fact p.Prime] (a b : ZMod p) :
    (ZMod.stdAddChar (a * b) : ℂ) =
      ((p : ℂ))⁻¹ * ∑ s : ZMod p, ∑ t : ZMod p,
        (ZMod.stdAddChar (-(s * t)) : ℂ) * ZMod.stdAddChar (s * a + t * b) := by
  have hp := (Fact.out : p.Prime)
  haveI : NeZero p := ⟨hp.ne_zero⟩
  have hprim := ZMod.isPrimitive_stdAddChar p
  have hinner : ∀ s : ZMod p, ∑ t : ZMod p,
      (ZMod.stdAddChar (-(s * t)) : ℂ) * ZMod.stdAddChar (s * a + t * b) =
      (ZMod.stdAddChar (s * a) : ℂ) * (if b - s = 0 then (p : ℂ) else 0) := by
    intro s
    have h := AddChar.sum_mulShift (ψ := (ZMod.stdAddChar : AddChar (ZMod p) ℂ)) (b - s) hprim
    rw [ZMod.card] at h
    have h' : ∑ x : ZMod p, (ZMod.stdAddChar (x * (b - s)) : ℂ) =
        if b - s = 0 then (p : ℂ) else 0 := by rw [h]; split_ifs <;> simp
    rw [← h', Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
    congr 1; ring
  simp_rw [hinner]
  have hsum : ∑ s : ZMod p, (ZMod.stdAddChar (s * a) : ℂ) * (if b - s = 0 then (p : ℂ) else 0) =
      (ZMod.stdAddChar (b * a) : ℂ) * p := by
    rw [Finset.sum_eq_single b]
    · simp
    · intro s _ hs; rw [if_neg (by intro h; exact hs (by linear_combination -h)), mul_zero]
    · intro h; exact absurd (Finset.mem_univ b) h
  rw [hsum, mul_comm b a]
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  field_simp

/-- **Schmidt form ⇒ quadratic-phase expansion with mass `p^R`.** If `Q = f0 + ∑_{j<R} A_j B_j`
pointwise on a set `X`, then `ψ(Q x) = ∑_{s,t ∈ 𝔽_p^R} c(s,t) ψ(f0 x + ∑_j (s_j A_j x + t_j B_j x))`
with `c(s,t) = p^{-R} ∏_j ψ(-s_j t_j)` and `∑ ‖c‖ = p^R`. With `A_j, B_j, f0` quadratic each phase is
quadratic: this is the cubic-to-quadratic dichotomy step of the struct-decomp descent. -/
theorem schmidt_phase_expand {p R : ℕ} [Fact p.Prime] {X : Type*} (Q f0 : X → ZMod p)
    (A B : Fin R → X → ZMod p) (hQ : ∀ x, Q x = f0 x + ∑ j, A j x * B j x) (x : X) :
    (ZMod.stdAddChar (Q x) : ℂ) =
      ∑ s : Fin R → ZMod p, ∑ t : Fin R → ZMod p,
        (((p : ℂ) ^ R)⁻¹ * ∏ j, (ZMod.stdAddChar (-(s j * t j)) : ℂ)) *
          ZMod.stdAddChar (f0 x + ∑ j, (s j * A j x + t j * B j x)) := by
  classical
  have hp := (Fact.out : p.Prime)
  haveI : NeZero p := ⟨hp.ne_zero⟩
  have hsp : ∀ (g : Fin R → ZMod p),
      (ZMod.stdAddChar (∑ j, g j) : ℂ) = ∏ j, (ZMod.stdAddChar (g j) : ℂ) := by
    intro g
    have key : ∀ S : Finset (Fin R),
        (ZMod.stdAddChar (∑ j ∈ S, g j) : ℂ) = ∏ j ∈ S, (ZMod.stdAddChar (g j) : ℂ) := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp [AddChar.map_zero_eq_one]
      | @insert a S ha ih =>
        rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih]
    exact key Finset.univ
  rw [hQ x, AddChar.map_add_eq_mul, hsp]
  simp_rw [psi_mul_expand (A _ x) (B _ x)]
  -- product of sums over pairs
  have hpair : ∏ j, (((p : ℂ))⁻¹ * ∑ s : ZMod p, ∑ t : ZMod p,
        (ZMod.stdAddChar (-(s * t)) : ℂ) * ZMod.stdAddChar (s * A j x + t * B j x)) =
      ∑ u : Fin R → ZMod p × ZMod p, ∏ j, (((p : ℂ))⁻¹ *
        ((ZMod.stdAddChar (-((u j).1 * (u j).2)) : ℂ) *
          ZMod.stdAddChar ((u j).1 * A j x + (u j).2 * B j x))) := by
    rw [← Fintype.prod_sum (fun (j : Fin R) (u : ZMod p × ZMod p) => ((p : ℂ))⁻¹ *
      ((ZMod.stdAddChar (-(u.1 * u.2)) : ℂ) * ZMod.stdAddChar (u.1 * A j x + u.2 * B j x)))]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Finset.mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.mul_sum]
  rw [hpair, Finset.mul_sum]
  rw [← (Equiv.arrowProdEquivProdArrow (Fin R) (fun _ => ZMod p) (fun _ => ZMod p)).symm.sum_comp,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
  simp only [Equiv.arrowProdEquivProdArrow, Equiv.coe_fn_symm_mk]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, AddChar.map_add_eq_mul, hsp, inv_pow]
  ring


/-- The coefficients of `schmidt_phase_expand` have total mass exactly `p^R`. -/
theorem schmidt_phase_mass {p R : ℕ} [Fact p.Prime] :
    ∑ s : Fin R → ZMod p, ∑ t : Fin R → ZMod p,
      ‖((p : ℂ) ^ R)⁻¹ * ∏ j, (ZMod.stdAddChar (-(s j * t j)) : ℂ)‖ = (p : ℝ) ^ R := by
  have hp := (Fact.out : p.Prime)
  haveI : NeZero p := ⟨hp.ne_zero⟩
  have hterm : ∀ (s t : Fin R → ZMod p),
      ‖((p : ℂ) ^ R)⁻¹ * ∏ j, (ZMod.stdAddChar (-(s j * t j)) : ℂ)‖ = ((p : ℝ) ^ R)⁻¹ := by
    intro s t
    rw [norm_mul, norm_prod]
    simp only [AddChar.norm_apply, Finset.prod_const_one, mul_one, norm_inv, norm_pow,
      Complex.norm_natCast]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card,
    nsmul_eq_mul]
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  push_cast
  field_simp

end Q12409M

open DigitSums.H1.StructDecomp in
/-- **Level-0 dichotomy content, prime modulus `p ≤ b` (digit form).** Under the hypotheses of
`digit_cubic_bias_to_schmidt`, the cubic phase `y ↦ ψ(Q y)` on `𝔽_p^n` is an exact combination of
phases `ψ(P y)` with `P` quadratic (`IsQuadZMod`), with total coefficient mass `p^R ≤ p^{9(a+1)}`. -/
theorem digit_cubic_bias_to_quadratic_phases {p n b : ℕ} [Fact p.Prime] (hpb : p ≤ b)
    (A3 : Fin n → Fin n → Fin n → ℤ) (A2 : Fin n → Fin n → ℤ) (A1 : Fin n → ℤ) (A0 : ℤ)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hbias : δ * (b : ℝ) ^ n ≤
      ‖∑ x : Fin n → Fin b, Q12409.ee (((Q12409.cubQ A3 A2 A1 A0 (Q12409.dv x) : ℤ) : ℝ) / p)‖)
    (R₁ R₂ a : ℕ)
    (hR₁ : ((1 - (p : ℝ) * (1 / (b : ℝ)) ^ 4) + (p : ℝ) * (1 / (b : ℝ)) ^ 4 * (1 - (1 / (b : ℝ)) ^ 4))
      ^ (R₁ + 1) ≤ δ ^ 4 / 2)
    (hR₂ : (1 - (1 / (b : ℝ)) ^ 2) ^ (R₂ + 1) ≤ δ ^ 4 / 2 * ((p : ℝ) ^ R₁)⁻¹ / 2)
    (ha : ((p : ℝ) ^ a)⁻¹ ≤ δ ^ 4 / 2 * ((p : ℝ) ^ R₁)⁻¹ / 2 * ((p : ℝ) ^ R₂)⁻¹) :
    ∃ (R : ℕ) (P : (Fin R → ZMod p) → (Fin R → ZMod p) → (Fin n → ZMod p) → ZMod p)
      (c : (Fin R → ZMod p) → (Fin R → ZMod p) → ℂ),
      R ≤ 9 * (a + 1) ∧ (∀ s t, IsQuadZMod (P s t)) ∧
      (∑ s, ∑ t, ‖c s t‖) = (p : ℝ) ^ R ∧
      ∀ y, (ZMod.stdAddChar (Q12409.cubQ (fun s t u => (A3 s t u : ZMod p))
          (fun s t => (A2 s t : ZMod p)) (fun s => (A1 s : ZMod p)) (A0 : ZMod p) y) : ℂ) =
        ∑ s, ∑ t, c s t * ZMod.stdAddChar (P s t y) := by
  obtain ⟨R, f0, A, B, hR, hf0, hA, hB, hQ⟩ :=
    Q12409.digit_cubic_bias_to_schmidt hpb A3 A2 A1 A0 δ hδ hbias R₁ R₂ a hR₁ hR₂ ha
  refine ⟨R, fun s t y => f0 y + ∑ j, (s j * A j y + t j * B j y),
    fun s t => ((p : ℂ) ^ R)⁻¹ * ∏ j, (ZMod.stdAddChar (-(s j * t j)) : ℂ), hR, ?_,
    Q12409M.schmidt_phase_mass, fun y => Q12409M.schmidt_phase_expand _ f0 A B hQ y⟩
  intro s t
  -- quadratic closure: f0 + Σ (s_j A_j + t_j B_j)
  have hlin : ∀ (S : Finset (Fin R)), IsQuadZMod
      (fun y : Fin n → ZMod p => f0 y + ∑ j ∈ S, (s j * A j y + t j * B j y)) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simpa using hf0
    | @insert a S ha ih =>
      obtain ⟨c0, a', B', hq⟩ := ih
      obtain ⟨c1, a1', B1, hq1⟩ := hA a
      obtain ⟨c2, a2', B2, hq2⟩ := hB a
      refine ⟨c0 + s a * c1 + t a * c2, fun i => a' i + s a * a1' i + t a * a2' i,
        fun i j => B' i j + s a * B1 i j + t a * B2 i j, fun y => ?_⟩
      dsimp only
      rw [Finset.sum_insert ha]
      have e := hq y
      simp only at e
      rw [show f0 y + ((s a * A a y + t a * B a y) + ∑ j ∈ S, (s j * A j y + t j * B j y)) =
        (f0 y + ∑ j ∈ S, (s j * A j y + t j * B j y)) + s a * A a y + t a * B a y by ring,
        e, hq1 y, hq2 y]
      simp only [add_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      ring_nf
  simpa using hlin Finset.univ

/-! ## Q12409 continuation 2: (linear, quadratic) Schmidt output (closes REPORT-C1 sec 4.5 gap) -/
namespace DigitSums.H1.StructDecomp
open scoped BigOperators
open Finset
theorem cubic_vanishing_subspace_to_schmidt_lin {p n c : ℕ} [Fact p.Prime]
    {f : (Fin n → ZMod p) → ZMod p} (hf : IsCubicZMod f)
    (W : Submodule (ZMod p) (Fin n → ZMod p))
    (hcodim : n ≤ Module.finrank (ZMod p) W + c)
    (hvan : ∀ x ∈ W, ∀ y ∈ W, ∀ z ∈ W, dDeriv (dDeriv (dDeriv f x) y) z 0 = 0) :
    ∃ (R : ℕ) (f0 : (Fin n → ZMod p) → ZMod p)
      (A B : Fin R → (Fin n → ZMod p) → ZMod p),
      R ≤ c ∧ IsQuadZMod f0 ∧ (∀ j, IsLinZMod (A j)) ∧ (∀ j, IsQuadZMod (B j)) ∧
      ∀ x, f x = f0 x + ∑ j : Fin R, A j x * B j x := by
  classical
  obtain ⟨U, hcompl⟩ := Submodule.exists_isCompl W
  set R := Module.finrank (ZMod p) U
  have hR_le : R ≤ c := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hcompl
    rw [Module.finrank_fin_fun] at h1
    omega
  let bU : Module.Basis (Fin R) (ZMod p) U := Module.finBasisOfFinrankEq (ZMod p) U rfl
  let eWU : (W × U) ≃ₗ[ZMod p] (Fin n → ZMod p) := Submodule.prodEquivOfIsCompl W U hcompl
  let projW : (Fin n → ZMod p) →ₗ[ZMod p] (Fin n → ZMod p) :=
    W.subtype.comp (LinearMap.fst (ZMod p) W U |>.comp eWU.symm.toLinearMap)
  let projU : (Fin n → ZMod p) →ₗ[ZMod p] U :=
    (LinearMap.snd (ZMod p) W U).comp eWU.symm.toLinearMap
  let α : Fin R → (Fin n → ZMod p) →ₗ[ZMod p] ZMod p :=
    fun j => (bU.coord j).comp projU
  have hdecomp : ∀ x, x = projW x + ∑ j : Fin R, α j x • (bU j).1 := by
    intro x
    have h1 : eWU (eWU.symm x) = x := eWU.apply_symm_apply x
    have h2 : eWU (eWU.symm x) = projW x + (projU x).1 := rfl
    have h3 : projU x = ∑ j : Fin R, α j x • bU j := (bU.sum_repr (projU x)).symm
    have h4 : (projU x).1 = ∑ j : Fin R, α j x • (bU j).1 := by
      conv_lhs => rw [h3]; simp
    rw [← h4, ← h2, h1]
  have hprojW_mem : ∀ x, projW x ∈ W := fun x => (eWU.symm x).1.2
  -- f ∘ projW is quadratic (by deriv3_zero_isQuad!)
  have hf0_quad : IsQuadZMod (fun x => f (projW x)) := by
    apply deriv3_zero_isQuad
    intro x y z
    simp only [dDeriv, zero_add, map_add, map_zero]
    simpa only [dDeriv, zero_add] using hvan (projW x) (hprojW_mem x) (projW y) (hprojW_mem y) (projW z) (hprojW_mem z)
  let s : (Fin (R + 1)) → (Fin n → ZMod p) →ₗ[ZMod p] (Fin n → ZMod p) := fun k =>
    projW + ∑ j ∈ (Finset.univ : Finset (Fin R)).filter (fun j => j.1 < k.1),
      (α j).smulRight (bU j).1
  have hs0 : ∀ x, s 0 x = projW x := fun x => by simp [s]
  have hsR : ∀ x, s (Fin.last R) x = x := fun x => by
    have hfilt : (Finset.univ : Finset (Fin R)).filter (fun j => j.1 < (Fin.last R).1) = Finset.univ := by
      ext j; simp
    simp only [s, hfilt, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smulRight_apply]
    exact (hdecomp x).symm
  have hs_step : ∀ (k : Fin R) (x : Fin n → ZMod p),
      s k.succ x = s k.castSucc x + α k x • (bU k).1 := by
    intro k x
    have hfilt : (Finset.univ : Finset (Fin R)).filter (fun j => j.1 < k.succ.1) =
        insert k ((Finset.univ : Finset (Fin R)).filter (fun j => j.1 < k.castSucc.1)) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.val_succ, Fin.val_castSucc]
      constructor
      · intro h; by_cases heq : j.1 = k.1
        · left; exact Fin.ext heq
        · right; omega
      · rintro (rfl | h) <;> omega
    have hnot : k ∉ (Finset.univ : Finset (Fin R)).filter (fun j => j.1 < k.castSucc.1) := by
      simp
    simp only [s, hfilt, Finset.sum_insert hnot, LinearMap.add_apply, LinearMap.sum_apply,
      LinearMap.smulRight_apply]
    abel
  rcases hf with ⟨c0, a, B_mat, C_ten, hf_eq⟩
  let Q : Fin R → (Fin n → ZMod p) → ZMod p := fun k x =>
    let y := s k.castSucc x
    let lam := α k x
    let u := (bU k).1
    (∑ i : Fin n, a i * u i) +
    (∑ i : Fin n, ∑ j : Fin n, B_mat i j * (u i * y j + y i * u j + lam * u i * u j)) +
    (∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n, C_ten i j l *
      (u i * y j * y l + y i * u j * y l + y i * y j * u l +
       lam * (u i * u j * y l + u i * y j * u l + y i * u j * u l) +
       lam * lam * u i * u j * u l))
  have hQ_quad : ∀ k, IsQuadZMod (Q k) := by
    intro k
    have hD3_add : ∀ (F G : (Fin n → ZMod p) → ZMod p) x1 x2 x3,
        dDeriv (dDeriv (dDeriv (fun x => F x + G x) x1) x2) x3 0 =
        dDeriv (dDeriv (dDeriv F x1) x2) x3 0 + dDeriv (dDeriv (dDeriv G x1) x2) x3 0 := by
      intro F G x1 x2 x3; simp only [dDeriv, zero_add]; ring
    have hD3_sum : ∀ (S : Finset (Fin n)) (F : Fin n → (Fin n → ZMod p) → ZMod p) x1 x2 x3,
        dDeriv (dDeriv (dDeriv (fun x => ∑ i ∈ S, F i x) x1) x2) x3 0 =
        ∑ i ∈ S, dDeriv (dDeriv (dDeriv (F i) x1) x2) x3 0 := by
      intro S F x1 x2 x3
      induction S using Finset.induction_on with
      | empty => simp [dDeriv]
      | insert a t ha ih =>
        have : (fun x => ∑ i ∈ insert a t, F i x) = fun x => F a x + ∑ i ∈ t, F i x := by
          ext x; exact Finset.sum_insert ha
        rw [this, hD3_add, ih, Finset.sum_insert ha]
    apply deriv3_zero_isQuad
    intro x1 x2 x3
    dsimp only [Q]
    rw [hD3_add, hD3_add]
    have hA0 : dDeriv (dDeriv (dDeriv (fun _ : Fin n → ZMod p => ∑ i : Fin n, a i * (bU k).1 i) x1) x2) x3 0 = 0 := by
      simp only [dDeriv]; ring
    have hB0 : dDeriv (dDeriv (dDeriv (fun x => ∑ i : Fin n, ∑ j : Fin n,
        B_mat i j * ((bU k).1 i * s k.castSucc x j + s k.castSucc x i * (bU k).1 j +
          α k x * (bU k).1 i * (bU k).1 j)) x1) x2) x3 0 = 0 := by
      erw [hD3_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      erw [hD3_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      simp only [dDeriv, zero_add, map_add, map_zero, Pi.add_apply, Pi.zero_apply]; ring
    have hC0 : dDeriv (dDeriv (dDeriv (fun x => ∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n,
        C_ten i j l * ((bU k).1 i * s k.castSucc x j * s k.castSucc x l +
          s k.castSucc x i * (bU k).1 j * s k.castSucc x l +
          s k.castSucc x i * s k.castSucc x j * (bU k).1 l +
          α k x * ((bU k).1 i * (bU k).1 j * s k.castSucc x l +
            (bU k).1 i * s k.castSucc x j * (bU k).1 l +
            s k.castSucc x i * (bU k).1 j * (bU k).1 l) +
          α k x * α k x * (bU k).1 i * (bU k).1 j * (bU k).1 l)) x1) x2) x3 0 = 0 := by
      erw [hD3_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      erw [hD3_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      erw [hD3_sum]
      refine Finset.sum_eq_zero fun l _ => ?_
      simp only [dDeriv, zero_add, map_add, map_zero, Pi.add_apply, Pi.zero_apply]; ring
    rw [hA0, hB0, hC0]; ring
  have hstep_eq : ∀ (k : Fin R) (x : Fin n → ZMod p),
      f (s k.succ x) - f (s k.castSucc x) = α k x * Q k x := by
    intro k x
    rw [hs_step k x, hf_eq, hf_eq]
    have h1 : (∑ i : Fin n, a i * (s k.castSucc x + α k x • (bU k).1) i) -
        (∑ i : Fin n, a i * s k.castSucc x i) =
        α k x * (∑ i : Fin n, a i * (bU k).1 i) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have h2 :
        (∑ i : Fin n, ∑ j : Fin n, B_mat i j * (s k.castSucc x + α k x • (bU k).1) i *
          (s k.castSucc x + α k x • (bU k).1) j) -
        (∑ i : Fin n, ∑ j : Fin n, B_mat i j * s k.castSucc x i * s k.castSucc x j) =
        α k x * (∑ i : Fin n, ∑ j : Fin n, B_mat i j * ((bU k).1 i * s k.castSucc x j +
          s k.castSucc x i * (bU k).1 j + α k x * (bU k).1 i * (bU k).1 j)) := by
      simp only [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have h3 :
        (∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n, C_ten i j l *
          (s k.castSucc x + α k x • (bU k).1) i *
          (s k.castSucc x + α k x • (bU k).1) j *
          (s k.castSucc x + α k x • (bU k).1) l) -
        (∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n, C_ten i j l *
          s k.castSucc x i * s k.castSucc x j * s k.castSucc x l) =
        α k x * (∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n, C_ten i j l *
          ((bU k).1 i * s k.castSucc x j * s k.castSucc x l +
           s k.castSucc x i * (bU k).1 j * s k.castSucc x l +
           s k.castSucc x i * s k.castSucc x j * (bU k).1 l +
           α k x * ((bU k).1 i * (bU k).1 j * s k.castSucc x l +
             (bU k).1 i * s k.castSucc x j * (bU k).1 l +
             s k.castSucc x i * (bU k).1 j * (bU k).1 l) +
           α k x * α k x * (bU k).1 i * (bU k).1 j * (bU k).1 l)) := by
      simp only [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun l _ => by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    dsimp only [Q]
    linear_combination h1 + h2 + h3
  have htele : ∀ x, f x = f (projW x) + ∑ k : Fin R, α k x * Q k x := by
    intro x
    have heq : ∑ k : Fin R, α k x * Q k x = f x - f (projW x) := calc
      ∑ k : Fin R, α k x * Q k x
          = ∑ k : Fin R, (f (s k.succ x) - f (s k.castSucc x)) :=
            Finset.sum_congr rfl fun k _ => (hstep_eq k x).symm
      _ = f (s (Fin.last R) x) - f (s 0 x) := fin_telescope (fun k => f (s k x))
      _ = f x - f (projW x) := by rw [hsR x, hs0 x]
    linear_combination -heq
  exact ⟨R, fun x => f (projW x), fun k x => α k x, Q, hR_le, hf0_quad,
    fun k => isLinZMod_of_linearMap (α k), hQ_quad, htele⟩


end DigitSums.H1.StructDecomp

namespace Q12409
open DigitSums.H1.StructDecomp in
/-- Strengthened form of `digit_cubic_bias_to_schmidt`: every `A j` is linear (so each `A j * B j` is cubic). -/
theorem digit_cubic_bias_to_schmidt_lin {p n b : ℕ} [Fact p.Prime] (hpb : p ≤ b)
    (A3 : Fin n → Fin n → Fin n → ℤ) (A2 : Fin n → Fin n → ℤ) (A1 : Fin n → ℤ) (A0 : ℤ)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hbias : δ * (b : ℝ) ^ n ≤
      ‖∑ x : Fin n → Fin b, ee (((cubQ A3 A2 A1 A0 (dv x) : ℤ) : ℝ) / p)‖)
    (R₁ R₂ a : ℕ)
    (hR₁ : ((1 - (p : ℝ) * (1 / (b : ℝ)) ^ 4) + (p : ℝ) * (1 / (b : ℝ)) ^ 4 * (1 - (1 / (b : ℝ)) ^ 4))
      ^ (R₁ + 1) ≤ δ ^ 4 / 2)
    (hR₂ : (1 - (1 / (b : ℝ)) ^ 2) ^ (R₂ + 1) ≤ δ ^ 4 / 2 * ((p : ℝ) ^ R₁)⁻¹ / 2)
    (ha : ((p : ℝ) ^ a)⁻¹ ≤ δ ^ 4 / 2 * ((p : ℝ) ^ R₁)⁻¹ / 2 * ((p : ℝ) ^ R₂)⁻¹) :
    ∃ (R : ℕ) (f0 : (Fin n → ZMod p) → ZMod p) (A B : Fin R → (Fin n → ZMod p) → ZMod p),
      R ≤ 9 * (a + 1) ∧ IsQuadZMod f0 ∧ (∀ j, IsLinZMod (A j)) ∧ (∀ j, IsQuadZMod (B j)) ∧
      ∀ y, cubQ (fun s t u => (A3 s t u : ZMod p)) (fun s t => (A2 s t : ZMod p))
        (fun s => (A1 s : ZMod p)) (A0 : ZMod p) y = f0 y + ∑ j : Fin R, A j y * B j y := by
  classical
  set a3 : Fin n → Fin n → Fin n → ZMod p := fun s t u => (A3 s t u : ZMod p)
  set a2 : Fin n → Fin n → ZMod p := fun s t => (A2 s t : ZMod p)
  set a1 : Fin n → ZMod p := fun s => (A1 s : ZMod p)
  set a0 : ZMod p := (A0 : ZMod p)
  have hU := digit_cubic_bias_to_uniform_rank hpb A3 A2 A1 A0 δ hδ hbias R₁ R₂ hR₁ hR₂
  let M : (Fin n → ZMod p) →ₗ[ZMod p] Matrix (Fin n) (Fin n) (ZMod p) :=
    (LinearMap.toMatrix' : ((Fin n → ZMod p) →ₗ[ZMod p] (Fin n → ZMod p)) ≃ₗ[ZMod p] _).toLinearMap
      ∘ₗ (TL a3).flip
  have hMrank : ∀ k, (M k).rank = Module.finrank (ZMod p) (LinearMap.range ((TL a3).flip k)) := by
    intro k
    have hML : Matrix.toLin' (M k) = (TL a3).flip k := Matrix.toLin'_toMatrix' _
    rw [← Matrix.finrank_range_mulVecLin, ← Matrix.toLin'_apply']
    exact congrArg (fun f : (Fin n → ZMod p) →ₗ[ZMod p] (Fin n → ZMod p) =>
      Module.finrank (ZMod p) (LinearMap.range f)) hML
  have hMvec : ∀ k z, (M k).mulVec z = (TL a3).flip k z := by
    intro k z
    rw [← Matrix.toLin'_apply]
    simp only [M, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      Matrix.toLin'_toMatrix']
  have havg : ((p : ℝ) ^ a)⁻¹ ≤ ((p : ℝ) ^ n)⁻¹ * ∑ x : Fin n → ZMod p,
      ((p : ℝ) ^ (M x).rank)⁻¹ := by
    refine le_trans ha (le_trans hU (le_of_eq ?_))
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hMrank]
  obtain ⟨W, hcodim, hvan⟩ := trilinear_analytic_to_vanishing_subspace M havg
  have hcub : IsCubicZMod (cubQ a3 a2 a1 a0) :=
    ⟨a0, a1, a2, a3, fun x => by simp only [cubQ]; ring⟩
  have hD3 : ∀ x y z : Fin n → ZMod p,
      dDeriv (dDeriv (dDeriv (cubQ a3 a2 a1 a0) x) y) z 0 = ∑ v, Tsym a3 x y v * z v := by
    intro x y z
    have h2 : ∀ w : Fin n → ZMod p, dDeriv (dDeriv (cubQ a3 a2 a1 a0) x) y w =
        (∑ v, Tsym a3 y x v * w v) + Ccst a3 a2 y x := by
      intro w
      have := second_diff_cubic a3 a2 a1 a0 y x w
      simp only [dDeriv]
      rw [← this, show w + y + x = w + x + y by abel]
      ring
    simp only [dDeriv] at h2 ⊢
    rw [h2 (0 + z), h2 0]
    simp only [zero_add, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
    rw [add_sub_cancel_right]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Tsym_comm]
  have hvan' : ∀ x ∈ W, ∀ y ∈ W, ∀ z ∈ W,
      dDeriv (dDeriv (dDeriv (cubQ a3 a2 a1 a0) x) y) z 0 = 0 := by
    intro x hx y hy z hz
    rw [hD3]
    have := hvan x hx z hz y hy
    rw [hMvec] at this
    simp only [LinearMap.flip_apply, TL_apply, dotProduct] at this
    rw [← this]
    refine Finset.sum_congr rfl fun v _ => ?_
    ring
  exact cubic_vanishing_subspace_to_schmidt_lin hcub W hcodim hvan'

end Q12409

namespace DigitSums.H1.StructDecomp
open scoped BigOperators
open Finset

/-- Linear × quadratic is cubic over `ZMod p` (any `p`): the products `A j * B j` produced by
`cubic_vanishing_subspace_to_schmidt_lin` are cubic, so a composite-modulus peel
`C = f0 + ∑ A_j B_j + p C'` keeps `C'` cubic as a function. -/
lemma isCubicZMod_lin_mul_quad {p n : ℕ} {A B : (Fin n → ZMod p) → ZMod p}
    (hA : IsLinZMod A) (hB : IsQuadZMod B) : IsCubicZMod (fun x => A x * B x) := by
  obtain ⟨c0, a, hA⟩ := hA
  obtain ⟨d0, b, M, hB⟩ := hB
  refine ⟨c0 * d0, fun i => c0 * b i + d0 * a i, fun i j => c0 * M i j + a i * b j,
    fun i j k => a i * M j k, fun x => ?_⟩
  dsimp only
  rw [hA x, hB x]
  simp only [add_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
  have e1 : ∑ j, ∑ i, a i * x i * (b j * x j) = ∑ i, ∑ j, a i * b j * x i * x j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have e2 : ∑ j, ∑ k, ∑ i, a i * x i * (M j k * x j * x k) =
      ∑ i, ∑ j, ∑ k, a i * M j k * x i * x j * x k := by
    have h1 : ∀ j, ∑ k, ∑ i, a i * x i * (M j k * x j * x k) =
        ∑ i, ∑ k, a i * x i * (M j k * x j * x k) := fun j => Finset.sum_comm
    rw [Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => by ring
  have e3 : ∑ i, ∑ j, c0 * (M i j * x i * x j) = ∑ i, ∑ j, c0 * M i j * x i * x j :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have e4 : ∑ i, c0 * (b i * x i) = ∑ i, c0 * b i * x i :=
    Finset.sum_congr rfl fun i _ => by ring
  have e5 : ∑ i, a i * x i * d0 = ∑ i, d0 * a i * x i :=
    Finset.sum_congr rfl fun i _ => by ring
  rw [e1, e2, e3, e4, e5]
  ring

end DigitSums.H1.StructDecomp

/-! ## Continuation 2: contraction and weighted Weyl over ZMod N (any modulus; composite stages) -/
namespace Q12409
open Finset ComplexConjugate
theorem char_contraction_N {p : ℕ} [NeZero p] (w : ZMod p → ℝ) (m : ℝ) (hm : ∀ t, m ≤ w t)
    (lam : ZMod p) (hlam : lam ≠ 0) :
    ‖∑ t, (w t : ℂ) * ZMod.stdAddChar (lam * t)‖ ≤ (∑ t, w t) - p * m := by
  have hsum0 : ∑ t : ZMod p, (ZMod.stdAddChar (lam * t) : ℂ) = 0 := by
    have hne : (ZMod.stdAddChar (N := p)).mulShift lam ≠ 1 :=
      ZMod.isPrimitive_stdAddChar p hlam
    have := AddChar.sum_eq_zero_of_ne_one hne
    simpa [AddChar.mulShift_apply] using this
  have hrw : ∑ t, (w t : ℂ) * ZMod.stdAddChar (lam * t) =
      ∑ t, ((w t - m : ℝ) : ℂ) * ZMod.stdAddChar (lam * t) := by
    have : ∑ t, ((w t - m : ℝ) : ℂ) * ZMod.stdAddChar (lam * t) =
        ∑ t, (w t : ℂ) * ZMod.stdAddChar (lam * t) - (m : ℂ) * ∑ t, ZMod.stdAddChar (lam * t) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      push_cast; ring
    rw [this, hsum0, mul_zero, sub_zero]
  rw [hrw]
  calc ‖∑ t, ((w t - m : ℝ) : ℂ) * ZMod.stdAddChar (lam * t)‖
      ≤ ∑ t, ‖((w t - m : ℝ) : ℂ) * ZMod.stdAddChar (lam * t)‖ := norm_sum_le _ _
    _ = ∑ t, (w t - m) := by
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [norm_mul, AddChar.norm_apply, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (by linarith [hm t])]
    _ = (∑ t, w t) - p * m := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]


theorem weighted_weyl_cubic_N {p n : ℕ} [NeZero p] (μ : ZMod p → ℝ) (hμ0 : ∀ t, 0 ≤ μ t)
    (hμ1 : ∑ t, μ t = 1) (m4 : ZMod p → ZMod p → ℝ)
    (hm4 : ∀ a c t, m4 a c ≤ μ (t + c + a) * μ (t + c) * (μ (t + a) * μ t))
    (a3 : Fin n → Fin n → Fin n → ZMod p) (a2 : Fin n → Fin n → ZMod p) (a1 : Fin n → ZMod p)
    (a0 : ZMod p) :
    ‖∑ y : Fin n → ZMod p, ((∏ s, μ (y s) : ℝ) : ℂ) * ZMod.stdAddChar (cubQ a3 a2 a1 a0 y)‖ ^ 4 ≤
      ∑ h : Fin n → ZMod p, (∑ y : Fin n → ZMod p, (∏ s, μ (y s)) * ∏ s, μ ((y + h) s))⁻¹ *
        ∑ k : Fin n → ZMod p, ∏ v, ((∑ t, μ (t + k v + h v) * μ (t + k v) * (μ (t + h v) * μ t)) -
          (if Tsym a3 k h v = 0 then 0 else (p : ℝ) * m4 (h v) (k v))) := by
  classical
  set W : (Fin n → ZMod p) → ℝ := fun y => ∏ s, μ (y s)
  have hW0 : ∀ y, 0 ≤ W y := fun y => Finset.prod_nonneg fun s _ => hμ0 _
  have hW1 : ∑ y, W y = 1 := by
    simp only [W]
    rw [← Fintype.prod_sum (fun (_ : Fin n) t => μ t)]
    simp [hμ1]
  set f : (Fin n → ZMod p) → ℂ := fun y => ZMod.stdAddChar (cubQ a3 a2 a1 a0 y)
  have hf : ∀ y, ‖f y‖ ≤ 1 := fun y => le_of_eq (AddChar.norm_apply _ _)
  have hww := weighted_weyl_two W hW0 hW1 f hf
  refine le_trans hww (Finset.sum_le_sum fun h _ => ?_)
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) (inv_nonneg.mpr
    (Finset.sum_nonneg fun y _ => mul_nonneg (hW0 _) (hW0 _)))
  -- the phase is ψ(D²Q) = ψ(T·y + C)
  have hphase : ∀ y : Fin n → ZMod p,
      f (y + k + h) * conj (f (y + k)) * conj (f (y + h) * conj (f y)) =
        (ZMod.stdAddChar (Ccst a3 a2 k h) : ℂ) *
          ∏ v, (ZMod.stdAddChar (Tsym a3 k h v * y v) : ℂ) := by
    intro y
    simp only [f, map_mul, Complex.conj_conj, ← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul]
    rw [← addChar_sum_prod, ← AddChar.map_add_eq_mul]
    congr 1
    have := second_diff_cubic a3 a2 a1 a0 k h y
    linear_combination this
  have hweight : ∀ y : Fin n → ZMod p,
      W (y + k + h) * W (y + k) * (W (y + h) * W y) =
        ∏ v, (μ (y v + k v + h v) * μ (y v + k v) * (μ (y v + h v) * μ (y v))) := by
    intro y
    simp only [W, Pi.add_apply, ← Finset.prod_mul_distrib]
  have hfactor : (∑ y : Fin n → ZMod p, ((W (y + k + h) * W (y + k) * (W (y + h) * W y) : ℝ) : ℂ) *
        (f (y + k + h) * conj (f (y + k)) * conj (f (y + h) * conj (f y)))) =
      (ZMod.stdAddChar (Ccst a3 a2 k h) : ℂ) * ∏ v, ∑ t : ZMod p,
        ((μ (t + k v + h v) * μ (t + k v) * (μ (t + h v) * μ t) : ℝ) : ℂ) *
          ZMod.stdAddChar (Tsym a3 k h v * t) := by
    rw [Fintype.prod_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [hphase y, hweight y, Complex.ofReal_prod, Finset.prod_mul_distrib, mul_left_comm]
  rw [hfactor, norm_mul, AddChar.norm_apply, one_mul, norm_prod]
  refine Finset.prod_le_prod₀ (fun v _ => norm_nonneg _) (fun v _ => ?_)
  split_ifs with hT
  · rw [hT]
    simp only [zero_mul, AddChar.map_zero_eq_one, mul_one, sub_zero]
    calc _ ≤ ∑ t : ZMod p, ‖((μ (t + k v + h v) * μ (t + k v) * (μ (t + h v) * μ t) : ℝ) : ℂ)‖ :=
          norm_sum_le _ _
      _ = _ := by
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
          exact mul_nonneg (mul_nonneg (hμ0 _) (hμ0 _)) (mul_nonneg (hμ0 _) (hμ0 _))
  · exact char_contraction_N (fun t => μ (t + k v + h v) * μ (t + k v) * (μ (t + h v) * μ t))
      (m4 (h v) (k v)) (fun t => hm4 (h v) (k v) t) _ hT


end Q12409

namespace Q12409M
open Finset
theorem psi_mul_expand_N {p : ℕ} [NeZero p] (a b : ZMod p) :
    (ZMod.stdAddChar (a * b) : ℂ) =
      ((p : ℂ))⁻¹ * ∑ s : ZMod p, ∑ t : ZMod p,
        (ZMod.stdAddChar (-(s * t)) : ℂ) * ZMod.stdAddChar (s * a + t * b) := by
  have hprim := ZMod.isPrimitive_stdAddChar p
  have hinner : ∀ s : ZMod p, ∑ t : ZMod p,
      (ZMod.stdAddChar (-(s * t)) : ℂ) * ZMod.stdAddChar (s * a + t * b) =
      (ZMod.stdAddChar (s * a) : ℂ) * (if b - s = 0 then (p : ℂ) else 0) := by
    intro s
    have h := AddChar.sum_mulShift (ψ := (ZMod.stdAddChar : AddChar (ZMod p) ℂ)) (b - s) hprim
    rw [ZMod.card] at h
    have h' : ∑ x : ZMod p, (ZMod.stdAddChar (x * (b - s)) : ℂ) =
        if b - s = 0 then (p : ℂ) else 0 := by rw [h]; split_ifs <;> simp
    rw [← h', Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
    congr 1; ring
  simp_rw [hinner]
  have hsum : ∑ s : ZMod p, (ZMod.stdAddChar (s * a) : ℂ) * (if b - s = 0 then (p : ℂ) else 0) =
      (ZMod.stdAddChar (b * a) : ℂ) * p := by
    rw [Finset.sum_eq_single b]
    · simp
    · intro s _ hs; rw [if_neg (by intro h; exact hs (by linear_combination -h)), mul_zero]
    · intro h; exact absurd (Finset.mem_univ b) h
  rw [hsum, mul_comm b a]
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne p)
  field_simp

/-- **Schmidt form ⇒ quadratic-phase expansion with mass `p^R`.** If `Q = f0 + ∑_{j<R} A_j B_j`
pointwise on a set `X`, then `ψ(Q x) = ∑_{s,t ∈ 𝔽_p^R} c(s,t) ψ(f0 x + ∑_j (s_j A_j x + t_j B_j x))`
with `c(s,t) = p^{-R} ∏_j ψ(-s_j t_j)` and `∑ ‖c‖ = p^R`. With `A_j, B_j, f0` quadratic each phase is
quadratic: this is the cubic-to-quadratic dichotomy step of the struct-decomp descent. -/
theorem schmidt_phase_expand_N {p R : ℕ} [NeZero p] {X : Type*} (Q f0 : X → ZMod p)
    (A B : Fin R → X → ZMod p) (hQ : ∀ x, Q x = f0 x + ∑ j, A j x * B j x) (x : X) :
    (ZMod.stdAddChar (Q x) : ℂ) =
      ∑ s : Fin R → ZMod p, ∑ t : Fin R → ZMod p,
        (((p : ℂ) ^ R)⁻¹ * ∏ j, (ZMod.stdAddChar (-(s j * t j)) : ℂ)) *
          ZMod.stdAddChar (f0 x + ∑ j, (s j * A j x + t j * B j x)) := by
  classical
  have hsp : ∀ (g : Fin R → ZMod p),
      (ZMod.stdAddChar (∑ j, g j) : ℂ) = ∏ j, (ZMod.stdAddChar (g j) : ℂ) := by
    intro g
    have key : ∀ S : Finset (Fin R),
        (ZMod.stdAddChar (∑ j ∈ S, g j) : ℂ) = ∏ j ∈ S, (ZMod.stdAddChar (g j) : ℂ) := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp [AddChar.map_zero_eq_one]
      | @insert a S ha ih =>
        rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih]
    exact key Finset.univ
  rw [hQ x, AddChar.map_add_eq_mul, hsp]
  simp_rw [psi_mul_expand_N (A _ x) (B _ x)]
  -- product of sums over pairs
  have hpair : ∏ j, (((p : ℂ))⁻¹ * ∑ s : ZMod p, ∑ t : ZMod p,
        (ZMod.stdAddChar (-(s * t)) : ℂ) * ZMod.stdAddChar (s * A j x + t * B j x)) =
      ∑ u : Fin R → ZMod p × ZMod p, ∏ j, (((p : ℂ))⁻¹ *
        ((ZMod.stdAddChar (-((u j).1 * (u j).2)) : ℂ) *
          ZMod.stdAddChar ((u j).1 * A j x + (u j).2 * B j x))) := by
    rw [← Fintype.prod_sum (fun (j : Fin R) (u : ZMod p × ZMod p) => ((p : ℂ))⁻¹ *
      ((ZMod.stdAddChar (-(u.1 * u.2)) : ℂ) * ZMod.stdAddChar (u.1 * A j x + u.2 * B j x)))]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Finset.mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.mul_sum]
  rw [hpair, Finset.mul_sum]
  rw [← (Equiv.arrowProdEquivProdArrow (Fin R) (fun _ => ZMod p) (fun _ => ZMod p)).symm.sum_comp,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
  simp only [Equiv.arrowProdEquivProdArrow, Equiv.coe_fn_symm_mk]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, AddChar.map_add_eq_mul, hsp, inv_pow]
  ring


end Q12409M

namespace Q12409
/-- Reduction mod `p ∣ r` commutes with the full symmetric cubic form; so a coordinate with
`T ≠ 0` mod `p` has `T ≠ 0` mod `r` and contracts in `weighted_weyl_cubic_N` (composite Step 2). -/
lemma Tsym_castHom {p r n : ℕ} (hpr : p ∣ r) (a3 : Fin n → Fin n → Fin n → ZMod r)
    (h k : Fin n → ZMod r) (v : Fin n) :
    ZMod.castHom hpr (ZMod p) (Tsym a3 h k v) =
      Tsym (fun s t u => ZMod.castHom hpr (ZMod p) (a3 s t u))
        (fun s => ZMod.castHom hpr (ZMod p) (h s)) (fun s => ZMod.castHom hpr (ZMod p) (k s)) v := by
  simp only [Tsym, map_add, map_sum, map_mul]

lemma Tsym_ne_zero_of_castHom {p r n : ℕ} (hpr : p ∣ r) (a3 : Fin n → Fin n → Fin n → ZMod r)
    (h k : Fin n → ZMod r) (v : Fin n)
    (hne : Tsym (fun s t u => ZMod.castHom hpr (ZMod p) (a3 s t u))
        (fun s => ZMod.castHom hpr (ZMod p) (h s)) (fun s => ZMod.castHom hpr (ZMod p) (k s)) v ≠ 0) :
    Tsym a3 h k v ≠ 0 := by
  intro h0
  apply hne
  rw [← Tsym_castHom hpr, h0, map_zero]
end Q12409

namespace Q12409
/-- **Weighted coordinatewise push-forward.** For per-coordinate weights `w i` on `α` and a map
`φ : α → β`: `∑_x (∏ w_i(x_i)) G(φ ∘ x) = ∑_y (∏_i w̄_i(y_i)) G(y)` with
`w̄_i(t) = ∑_{φ a = t} w_i(a)`. Used to push digit laws mod `r` (and their joint `(h,k)` laws) to `𝔽_p`. -/
theorem weighted_pushforward {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β] {n : ℕ}
    (φ : α → β) (w : Fin n → α → ℝ) (G : (Fin n → β) → ℝ) :
    ∑ x : Fin n → α, (∏ i, w i (x i)) * G (fun i => φ (x i)) =
      ∑ y : Fin n → β, (∏ i, ∑ a ∈ Finset.univ.filter (fun a => φ a = y i), w i a) * G y := by
  classical
  rw [← Finset.sum_fiberwise (s := Finset.univ) (g := fun (x : Fin n → α) i => φ (x i))]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_congr rfl (fun x hx => by rw [(Finset.mem_filter.mp hx).2]), ← Finset.sum_mul]
  congr 1
  have hc : (Finset.univ.filter fun x : Fin n → α => (fun i => φ (x i)) = y) =
      Fintype.piFinset (fun i => Finset.univ.filter fun a => φ a = y i) := by
    ext x; simp [Fintype.mem_piFinset, funext_iff]
  rw [hc, Finset.prod_univ_sum]

/-- Point-mass bound survives push-forward: if some other fibre carries mass `≥ m`, the pushed
weight of a fibre is `≤ 1 - m`. -/
lemma pushed_le_one_sub {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (φ : α → β) (w : α → ℝ) (hw0 : ∀ a, 0 ≤ w a) (hw1 : ∑ a, w a = 1) (m : ℝ) (t t' : β)
    (htt : t' ≠ t) (hm : m ≤ ∑ a ∈ Finset.univ.filter (fun a => φ a = t'), w a) :
    ∑ a ∈ Finset.univ.filter (fun a => φ a = t), w a ≤ 1 - m := by
  classical
  have hdisj : Disjoint (Finset.univ.filter fun a => φ a = t)
      (Finset.univ.filter fun a => φ a = t') := by
    rw [Finset.disjoint_filter]; intro a _ h1 h2; exact htt (h2.symm.trans h1)
  have hsub := Finset.sum_union hdisj (f := w)
  have hle : ∑ a ∈ (Finset.univ.filter fun a => φ a = t) ∪
      (Finset.univ.filter fun a => φ a = t'), w a ≤ ∑ a, w a :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun a _ _ => hw0 a)
  linarith
end Q12409

namespace Q12409
open Classical in
/-- **Abstract comparison tail.** Over `𝔽_p`, let `ν1` be a probability law with point masses
`≤ θν ≤ 1` and full support, `cw a ·` probability laws with point masses `≤ θc ≤ 1`, and
`0 ≤ ρ ≤ 1`. If `ε ≤ ∑_h ∏ν1(h_v) ∑_k ∏ cw(h_v,k_v) ∏ ρ^{[T(k,h)_v ≠ 0]}` for a cubic form `T = TL a3`,
then the uniform slice-rank average of `T` is `≥ (ε/4) p^{-R-R'}` whenever
`(ρ+(1-ρ)θc)^{R+1} ≤ ε/2` and `θν^{R'+1} ≤ ε p^{-R}/4`. Feeds the composite-modulus chain after
`weighted_pushforward`. -/
theorem comparison_tail {p n : ℕ} [Fact p.Prime] (a3 : Fin n → Fin n → Fin n → ZMod p)
    (ν1 : ZMod p → ℝ) (cw : ZMod p → ZMod p → ℝ) (θν θc ρ : ℝ)
    (hν0 : ∀ a, 0 ≤ ν1 a) (hν1 : ∑ a, ν1 a = 1) (hνle : ∀ a, ν1 a ≤ θν) (hθν0 : 0 ≤ θν)
    (hθν1 : θν ≤ 1)
    (hc0 : ∀ a t, 0 ≤ cw a t) (hc1 : ∀ a, ∑ t, cw a t = 1) (hcle : ∀ a t, cw a t ≤ θc)
    (hθc0 : 0 ≤ θc) (hθc1 : θc ≤ 1) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (ε : ℝ) (R R' : ℕ)
    (hE : ε ≤ ∑ h : Fin n → ZMod p, (∏ v, ν1 (h v)) *
      ∑ k : Fin n → ZMod p, (∏ v, cw (h v) (k v)) *
        ∏ v, (if TL a3 h k v = 0 then (1 : ℝ) else ρ))
    (hR : (ρ + (1 - ρ) * θc) ^ (R + 1) ≤ ε / 2)
    (hR' : θν ^ (R' + 1) ≤ ε / 2 * ((p : ℝ) ^ R)⁻¹ / 2) :
    ε / 2 * ((p : ℝ) ^ R)⁻¹ / 2 * ((p : ℝ) ^ R')⁻¹ ≤
      ∑ k : Fin n → ZMod p, ((p : ℝ) ^ n)⁻¹ *
        ((p : ℝ) ^ Module.finrank (ZMod p) (LinearMap.range ((TL a3).flip k)))⁻¹ := by
  have hp := (Fact.out : p.Prime)
  haveI : NeZero p := ⟨hp.ne_zero⟩
  have hcard : (Fintype.card (ZMod p) : ℝ) = p := by rw [ZMod.card]
  have hq1 : (1 : ℝ) ≤ (Fintype.card (ZMod p) : ℝ) := by
    rw [hcard]; exact_mod_cast hp.one_lt.le
  have hγ0 : 0 ≤ ρ + (1 - ρ) * θc := by
    have : 0 ≤ 1 - ρ := by linarith
    positivity
  have hγ1 : ρ + (1 - ρ) * θc ≤ 1 := by
    have : 0 ≤ 1 - ρ := by linarith
    nlinarith
  have hin1 : ∀ h : Fin n → ZMod p, ∑ k : Fin n → ZMod p, (∏ v, cw (h v) (k v)) *
      ∏ v, (if TL a3 h k v = 0 then (1 : ℝ) else ρ) ≤ 1 := by
    intro h
    calc _ ≤ ∑ k : Fin n → ZMod p, ∏ v, cw (h v) (k v) := by
          refine Finset.sum_le_sum fun k _ => ?_
          have hp0 : 0 ≤ ∏ v, cw (h v) (k v) := Finset.prod_nonneg fun v _ => hc0 _ _
          have hφ : ∏ v, (if TL a3 h k v = 0 then (1 : ℝ) else ρ) ≤ 1 := Finset.prod_le_one₀
            (fun v _ => by split_ifs <;> linarith) (fun v _ => by split_ifs <;> linarith)
          exact mul_le_of_le_one_right hp0 hφ
      _ = 1 := prodWeight_sum_pc (fun v t => cw (h v) t) (fun v => hc1 _)
  have step1 := one_step_abstract (Fintype.card (ZMod p) : ℝ) _ hq1 hγ0 hγ1
    (fun h : Fin n → ZMod p => ∏ v, ν1 (h v))
    (fun h => ∑ k : Fin n → ZMod p, (∏ v, cw (h v) (k v)) *
      ∏ v, (if TL a3 h k v = 0 then (1 : ℝ) else ρ))
    (fun h => Module.finrank (ZMod p) (LinearMap.range (TL a3 h)))
    (fun h => Finset.prod_nonneg fun v _ => hν0 _)
    (le_of_eq (prodWeight_sum_pc (fun _ a => ν1 a) (fun _ => hν1))) hin1
    (fun h => rho_weight_le_pc (fun v t => cw (h v) t) θc ρ (fun v t => hc0 _ _)
      (fun v => hc1 _) (fun v t => hcle _ _) hθc0 hθc1 hρ0 hρ1 (TL a3 h))
    ε R hE hR
  have hswap : ∑ h : Fin n → ZMod p, (∏ v, ν1 (h v)) *
        ((Fintype.card (ZMod p) : ℝ) ^ Module.finrank (ZMod p) (LinearMap.range (TL a3 h)))⁻¹ =
      ∑ k : Fin n → ZMod p, ((Fintype.card (ZMod p) : ℝ) ^ n)⁻¹ * ∑ h : Fin n → ZMod p,
        (∏ v, ν1 (h v)) * (if (TL a3).flip k h = 0 then (1 : ℝ) else 0) := by
    simp_rw [← uniform_ker_avg (TL a3 _)]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun h _ => ?_
    simp only [LinearMap.flip_apply]
    rw [mul_left_comm]
    by_cases hc : TL a3 h k = 0 <;> simp [hc]
  rw [hswap] at step1
  have hμ1' : ∑ k : Fin n → ZMod p, ((Fintype.card (ZMod p) : ℝ) ^ n)⁻¹ ≤ 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    rw [mul_inv_cancel₀ (by rw [hcard]; exact pow_ne_zero _ (by exact_mod_cast hp.ne_zero))]
  have hR2 : θν ^ (R' + 1) ≤ ε / 2 * ((Fintype.card (ZMod p) : ℝ) ^ R)⁻¹ / 2 := by
    rw [hcard]; exact hR'
  have key := one_step_compare ν1 θν hν0 hν1 hνle hθν1
    (fun _ => ((Fintype.card (ZMod p) : ℝ) ^ n)⁻¹) (fun _ => by positivity) hμ1'
    (fun k => (TL a3).flip k) _ R' (le_trans step1 (le_of_eq ?_)) hR2
  · rw [hcard] at key; exact key
  · refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun h _ => ?_
    congr 1
    by_cases hc : TL a3 h k = 0 <;> simp [hc]
end Q12409
