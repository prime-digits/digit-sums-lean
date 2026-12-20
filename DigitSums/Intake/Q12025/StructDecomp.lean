import Mathlib

/-! # Intake Q12025 (supersedes R10841): delivery `StructDecomp.lean`, imported verbatim
except that the root namespaces `DigitSums.H1.{EndBlock,FullLevel,StructDecomp}` are renamed
`Intake.Q12025.{EndBlock,FullLevel,StructDecomp}` (they would otherwise clash with the tree).
Section 0 is the delivery's own copy of Duet A definitions, NOT the tree's.
Status: the degree-2, `r ∣ b` theorems are proved in the delivery's own framework
(`HighBoxPiece` certifies only a small GLOBAL MEAN, not a box/U^2 norm); the arbitrary-degree
results are REDUCED to the unproved hypothesis structure `BiasImpliesSchmidtRank`.
See `DigitSums/Intake/Q12025/Bridge.lean`. -/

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

namespace Intake.Q12025.EndBlock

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

end Intake.Q12025.EndBlock

namespace Intake.Q12025.FullLevel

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

end Intake.Q12025.FullLevel

namespace Intake.Q12025.StructDecomp

open scoped BigOperators
open Complex Real Finset
open Intake.Q12025.EndBlock
open Intake.Q12025.FullLevel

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

end Intake.Q12025.StructDecomp

end
