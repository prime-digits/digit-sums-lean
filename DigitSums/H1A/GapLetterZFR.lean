import Mathlib
import DigitSums.H1A.GapLetterInputs
import DigitSums.H1A.GapLetterZeta
/-!
# Zero-free region for all characters of 2-power modulus (from Iwaniec and Ford; small heights from Mathlib)

`zfr_two_power`: there is `c > 0` such that for every `χ` mod `2^k`, `T ≥ 3`, every zero `ρ`
(`zmult χ* ρ ≠ 0`, `0 < Re ρ < 1`, `|Im ρ| ≤ T`) of `L(s, χ*)` (`χ*` the primitive character
inducing `χ`; `ζ` when `χ` is principal) satisfies
`1 − Re ρ ≥ c / (ℓ log 2ℓ)^{3/4}`, `ℓ = log(2^k (T + 3))`.

This is v4.3 ll. 984–1001 for `W = 2`.  Iwaniec's possible exceptional real zero of a real
primitive character is handled as in v4.3 ("real zeros of primitive real conductors dividing
`8W`, effectively isolated from 1"): a real primitive character of 2-power conductor has
conductor `≤ 8` (`real_prim_two_pow_le_eight`, since units `≡ 1 mod 8` are squares mod `2^j`),
and the finitely many nontrivial `L(s, ψ)` of level `≤ 8` do not vanish near `s = 1`
(`L(1, ψ) ≠ 0`, Mathlib) — an ineffective but sufficient constant.
-/

namespace GapLetter

open Complex
open scoped Classical

noncomputable section

set_option linter.style.haveILetI false
set_option linter.unnecessarySimpa false

/-! ## Units `≡ 1 (mod 8)` are squares modulo `2^j` -/

theorem int_sq_mod_two_pow (u : ℤ) (hu : u % 8 = 1) :
    ∀ j : ℕ, 3 ≤ j → ∃ v : ℤ, Odd v ∧ (2 : ℤ) ^ j ∣ v ^ 2 - u := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base =>
    refine ⟨1, odd_one, ?_⟩
    have : (8 : ℤ) ∣ 1 - u := by omega
    simpa using this
  | succ j hj ih =>
    obtain ⟨v, hv, m, hm⟩ := ih
    rcases Int.even_or_odd m with ⟨t, ht⟩ | hmo
    · refine ⟨v, hv, t, ?_⟩
      rw [hm, ht, pow_succ]; ring
    · refine ⟨v + 2 ^ (j - 1), ?_, ?_⟩
      · have : Even ((2 : ℤ) ^ (j - 1)) := Int.even_pow.mpr ⟨even_two, by omega⟩
        exact hv.add_even this
      · obtain ⟨w, hw⟩ := hv
        obtain ⟨s, hs⟩ := hmo
        have e1 : (v + 2 ^ (j - 1)) ^ 2 - u = (v ^ 2 - u) + 2 ^ j * v + 2 ^ (2 * j - 2) := by
          have h2 : (2 : ℤ) ^ j = 2 * 2 ^ (j - 1) := by
            rw [← pow_succ']; congr 1; omega
          have h3 : (2 : ℤ) ^ (2 * j - 2) = 2 ^ (j - 1) * 2 ^ (j - 1) := by
            rw [← pow_add]; congr 1; omega
          rw [h2, h3]; ring
        rw [e1, hm, hs, hw]
        refine ⟨s + w + 1 + 2 ^ (2 * j - 2 - (j + 1)), ?_⟩
        have h4 : (2 : ℤ) ^ (2 * j - 2) = 2 ^ (j + 1) * 2 ^ (2 * j - 2 - (j + 1)) := by
          rw [← pow_add]; congr 1; omega
        rw [h4, pow_succ]; ring

/-- A unit modulo `2^j` (`j ≥ 3`) that is `1` modulo `8` is a square. -/
theorem unit_sq_of_ker (j : ℕ) (hj : 3 ≤ j) (h8 : 8 ∣ 2 ^ j) (x : (ZMod (2 ^ j))ˣ)
    (hx : ZMod.unitsMap h8 x = 1) : ∃ y : (ZMod (2 ^ j))ˣ, x = y ^ 2 := by
  haveI : NeZero (2 ^ j) := ⟨by positivity⟩
  have hx8 : ((x : ZMod (2 ^ j)).val : ZMod 8) = 1 := by
    have := congrArg (fun z : (ZMod 8)ˣ => (z : ZMod 8)) hx
    simpa [ZMod.unitsMap_val, ← ZMod.natCast_val] using this
  have hu : (((x : ZMod (2 ^ j)).val : ℤ)) % 8 = 1 := by
    have : ((x : ZMod (2 ^ j)).val : ZMod 8) = ((1 : ℕ) : ZMod 8) := by simpa using hx8
    rw [ZMod.natCast_eq_natCast_iff'] at this
    omega
  obtain ⟨v, _, hdiv⟩ := int_sq_mod_two_pow _ hu j hj
  have hsq : ((v : ZMod (2 ^ j))) ^ 2 = (x : ZMod (2 ^ j)) := by
    have : ((v ^ 2 - ((x : ZMod (2 ^ j)).val : ℤ) : ℤ) : ZMod (2 ^ j)) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; exact_mod_cast hdiv
    push_cast at this
    rw [ZMod.natCast_zmod_val] at this
    exact sub_eq_zero.mp this
  have hunit : IsUnit ((v : ZMod (2 ^ j))) := by
    have : IsUnit ((v : ZMod (2 ^ j)) ^ 2) := hsq ▸ x.isUnit
    exact isUnit_of_mul_isUnit_left (by rwa [sq] at this)
  refine ⟨hunit.unit, ?_⟩
  ext; simp [hsq]

/-- A real character modulo `2^j` factors through `8` (`j ≥ 3`). -/
theorem real_factorsThrough_eight (j : ℕ) (hj : 3 ≤ j) (ψ : DirichletCharacter ℂ (2 ^ j))
    (hψ : ψ ^ 2 = 1) : ψ.FactorsThrough 8 := by
  haveI : NeZero (2 ^ j) := ⟨by positivity⟩
  have h8 : 8 ∣ 2 ^ j := by
    have : (8 : ℕ) = 2 ^ 3 := by norm_num
    rw [this]; exact Nat.pow_dvd_pow 2 hj
  rw [DirichletCharacter.factorsThrough_iff_ker_unitsMap h8]
  intro x hx
  rw [MonoidHom.mem_ker] at hx ⊢
  obtain ⟨y, rfl⟩ := unit_sq_of_ker j hj h8 x hx
  rw [map_pow]
  have : (ψ.toUnitHom y) ^ 2 = (ψ ^ 2).toUnitHom y := by
    ext; simp [MulChar.pow_apply' ψ (two_ne_zero)]
  rw [this, hψ]
  ext; simp

/-- A real primitive character of 2-power level has level `≤ 8`. -/
theorem real_prim_two_pow_le_eight (k d : ℕ) (hd : d ∣ 2 ^ k) (ψ : DirichletCharacter ℂ d)
    (hψ : ψ ^ 2 = 1) (hprim : ψ.IsPrimitive) : d ≤ 8 := by
  obtain ⟨j, _, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hd
  by_contra hgt
  push Not at hgt
  have hj : 3 ≤ j := by
    by_contra h; push Not at h
    have : 2 ^ j ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hf := real_factorsThrough_eight j hj ψ hψ
  have hle : ψ.conductor ≤ 8 := Nat.sInf_le hf
  rw [hprim] at hle
  omega

/-! ## Uniform constants over finite families -/

theorem uniform_pos_of_finite {α : Type*} [Finite α] (P : α → ℝ → Prop)
    (hmono : ∀ a ε ε', 0 < ε' → ε' ≤ ε → P a ε → P a ε') (h : ∀ a, ∃ ε > 0, P a ε) :
    ∃ ε > 0, ∀ a, P a ε := by
  classical
  haveI := Fintype.ofFinite α
  choose e he hP using h
  by_cases hne : Nonempty α
  · obtain ⟨a0, -, ha0⟩ := Finset.exists_min_image Finset.univ e Finset.univ_nonempty
    exact ⟨e a0, he a0, fun a => hmono a (e a) (e a0) (he a0) (ha0 a (Finset.mem_univ a)) (hP a)⟩
  · exact ⟨1, one_pos, fun a => (hne ⟨a⟩).elim⟩

/-! ## The finitely many possible exceptional characters -/

/-- Nontrivial `L(s, ψ)` of level `2, …, 8` do not vanish near `s = 1` (Mathlib: `L(1,ψ) ≠ 0`). -/
theorem exc_const : ∃ c0 > (0 : ℝ), ∀ (d : ℕ) [NeZero d], 2 ≤ d → d ≤ 8 →
    ∀ ψ : DirichletCharacter ℂ d, ψ ≠ 1 →
      ∀ s : ℂ, ‖s - 1‖ < c0 → DirichletCharacter.LFunction ψ s ≠ 0 := by
  have hloc : ∀ (d : ℕ) [NeZero d] (ψ : DirichletCharacter ℂ d), ψ ≠ 1 →
      ∃ ε > (0 : ℝ), ∀ s : ℂ, ‖s - 1‖ < ε → DirichletCharacter.LFunction ψ s ≠ 0 := by
    intro d _ ψ hψ
    have hc : ContinuousAt (DirichletCharacter.LFunction ψ) 1 :=
      (DirichletCharacter.differentiable_LFunction hψ).continuous.continuousAt
    have h1 : DirichletCharacter.LFunction ψ 1 ≠ 0 :=
      DirichletCharacter.LFunction_ne_zero_of_one_le_re ψ (Or.inl hψ) (by simp)
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (hc.eventually_ne h1)
    exact ⟨ε, hε, fun s hs => hball (by rwa [dist_eq_norm])⟩
  let α := ↥(Set.Icc (2 : ℕ) 8)
  haveI : Finite α := (Set.finite_Icc (2 : ℕ) 8).to_subtype
  have hd : ∀ a : α, ∃ ε > (0 : ℝ), ∀ (h : NeZero a.1) (ψ : DirichletCharacter ℂ a.1), ψ ≠ 1 →
      ∀ s : ℂ, ‖s - 1‖ < ε → DirichletCharacter.LFunction ψ s ≠ 0 := by
    intro a
    haveI : NeZero a.1 := ⟨by have := a.2.1; omega⟩
    obtain ⟨ε, hε, h⟩ := uniform_pos_of_finite
      (fun (ψ : DirichletCharacter ℂ a.1) ε => ψ ≠ 1 → ∀ s : ℂ, ‖s - 1‖ < ε →
        DirichletCharacter.LFunction ψ s ≠ 0)
      (fun ψ ε ε' _ hle hP hψ s hs => hP hψ s (lt_of_lt_of_le hs hle))
      (fun ψ => by
        by_cases hψ : ψ = 1
        · exact ⟨1, one_pos, fun h => (h hψ).elim⟩
        · obtain ⟨ε, hε, h⟩ := hloc a.1 ψ hψ
          exact ⟨ε, hε, fun _ => h⟩)
    exact ⟨ε, hε, fun _ ψ hψ s hs => h ψ hψ s hs⟩
  obtain ⟨ε, hε, h⟩ := uniform_pos_of_finite
    (fun (a : α) ε => ∀ (h : NeZero a.1) (ψ : DirichletCharacter ℂ a.1), ψ ≠ 1 →
      ∀ s : ℂ, ‖s - 1‖ < ε → DirichletCharacter.LFunction ψ s ≠ 0)
    (fun a ε ε' _ hle hP h ψ hψ s hs => hP h ψ hψ s (lt_of_lt_of_le hs hle)) hd
  exact ⟨ε, hε, fun d hnz h2 h8 ψ hψ s hs => h ⟨d, h2, h8⟩ hnz ψ hψ s hs⟩

/-! ## The size function `ℓ = log(2^k (T+3))` -/

/-- `ℓ = log(2^k (T + 3))`. -/
def Lz (k : ℕ) (T : ℝ) : ℝ := Real.log ((2 : ℝ) ^ k * (T + 3))

/-- `X(ℓ) = (ℓ log 2ℓ)^{3/4}`. -/
def Xz (l : ℝ) : ℝ := (l * Real.log (2 * l)) ^ (3 / 4 : ℝ)

theorem log_six_gt : (1.69 : ℝ) < Real.log 6 := by
  have h2 := Real.log_two_gt_d9
  have h3 : 1 < Real.log 3 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    linarith [Real.exp_one_lt_d9]
  have : Real.log 6 = Real.log 2 + Real.log 3 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  linarith

theorem one_le_log_two_mul {l : ℝ} (hl : 1.69 ≤ l) : 1 ≤ Real.log (2 * l) := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  linarith [Real.exp_one_lt_d9]

theorem one_le_Xz {l : ℝ} (hl : 1.69 ≤ l) : 1 ≤ Xz l := by
  unfold Xz
  have h1 := one_le_log_two_mul hl
  apply Real.one_le_rpow _ (by norm_num)
  nlinarith

theorem Xz_mono {l l' : ℝ} (hl : 1.69 ≤ l) (hll : l ≤ l') : Xz l ≤ Xz l' := by
  unfold Xz
  have h1 := one_le_log_two_mul hl
  have h2 : Real.log (2 * l) ≤ Real.log (2 * l') := Real.log_le_log (by linarith) (by linarith)
  apply Real.rpow_le_rpow (by nlinarith) _ (by norm_num)
  nlinarith

theorem Xz_pos {l : ℝ} (hl : 1.69 ≤ l) : 0 < Xz l := lt_of_lt_of_le one_pos (one_le_Xz hl)

theorem Lz_ge {k : ℕ} {T : ℝ} (hT : 3 ≤ T) : 1.69 ≤ Lz k T := by
  unfold Lz
  have : (6 : ℝ) ≤ (2 : ℝ) ^ k * (T + 3) := by
    have : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    nlinarith
  linarith [Real.log_le_log (by norm_num) this, log_six_gt]

/-! ## The zero-free region -/

theorem radN_two_pow {j : ℕ} (hj : 1 ≤ j) : radN (2 ^ j) = 2 := by
  unfold radN
  rw [Nat.primeFactors_prime_pow (by omega) Nat.prime_two]
  simp

/-- Ford + `zeta_local`: zeros of `ζ` in the box. -/
theorem zfr_zeta (hF : Ford02_Thm5) :
    ∃ c > (0 : ℝ), ∀ (k : ℕ) (T : ℝ), 3 ≤ T → ∀ ρ : ℂ, riemannZeta ρ = 0 → ρ.re < 1 →
      |ρ.im| ≤ T → c / Xz (Lz k T) ≤ 1 - ρ.re := by
  obtain ⟨cM, hcM, hM⟩ := zeta_local
  refine ⟨min (1 / 57.54) cM, lt_min (by norm_num) hcM, ?_⟩
  intro k T hT ρ hρ hre him
  have hL := Lz_ge (k := k) hT
  have hX1 := one_le_Xz hL
  have hXp := Xz_pos hL
  by_cases h3 : 3 ≤ |ρ.im|
  · -- Ford
    have hρeq : ρ = ((ρ.re : ℂ) + (ρ.im : ℂ) * I) := (Complex.re_add_im ρ).symm
    have hnot : ¬ (1 - ρ.re ≤ 1 / (57.54 * Real.log |ρ.im| ^ (2 / 3 : ℝ) *
        Real.log (Real.log |ρ.im|) ^ (1 / 3 : ℝ))) := by
      intro h; exact hF ρ.re ρ.im h3 h (by rw [← hρeq]; exact hρ)
    push Not at hnot
    set a := Real.log |ρ.im| with ha
    have ha1 : 1 < a := by
      rw [ha, Real.lt_log_iff_exp_lt (by linarith)]
      linarith [Real.exp_one_lt_d9]
    have haL : a ≤ Lz k T := by
      unfold Lz
      apply Real.log_le_log (by linarith)
      have : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      nlinarith
    have hla : 0 < Real.log a := Real.log_pos ha1
    have hl2 := one_le_log_two_mul hL
    have hlaL : Real.log a ≤ Real.log (2 * Lz k T) :=
      Real.log_le_log (by linarith) (by linarith)
    have hA : a ^ (2 / 3 : ℝ) ≤ Lz k T ^ (3 / 4 : ℝ) :=
      le_trans (Real.rpow_le_rpow (by linarith) haL (by norm_num))
        (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
    have hB : Real.log a ^ (1 / 3 : ℝ) ≤ Real.log (2 * Lz k T) ^ (3 / 4 : ℝ) :=
      le_trans (Real.rpow_le_rpow hla.le hlaL (by norm_num))
        (Real.rpow_le_rpow_of_exponent_le hl2 (by norm_num))
    have hXeq : Xz (Lz k T) = Lz k T ^ (3 / 4 : ℝ) * Real.log (2 * Lz k T) ^ (3 / 4 : ℝ) := by
      unfold Xz; rw [Real.mul_rpow (by linarith) (by linarith)]
    have hprod : 57.54 * a ^ (2 / 3 : ℝ) * Real.log a ^ (1 / 3 : ℝ) ≤ 57.54 * Xz (Lz k T) := by
      rw [hXeq, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact mul_le_mul hA hB (by positivity) (by positivity)
    have hpos : 0 < 57.54 * a ^ (2 / 3 : ℝ) * Real.log a ^ (1 / 3 : ℝ) := by positivity
    calc min (1 / 57.54) cM / Xz (Lz k T) ≤ (1 / 57.54) / Xz (Lz k T) :=
          div_le_div_of_nonneg_right (min_le_left _ _) hXp.le
      _ = 1 / (57.54 * Xz (Lz k T)) := by field_simp
      _ ≤ 1 / (57.54 * a ^ (2 / 3 : ℝ) * Real.log a ^ (1 / 3 : ℝ)) :=
          one_div_le_one_div_of_le hpos hprod
      _ ≤ 1 - ρ.re := hnot.le
  · push Not at h3
    have h := hM ρ hρ h3.le hre
    calc min (1 / 57.54) cM / Xz (Lz k T) ≤ cM / Xz (Lz k T) :=
          div_le_div_of_nonneg_right (min_le_right _ _) hXp.le
      _ ≤ cM := div_le_self hcM.le hX1
      _ ≤ 1 - ρ.re := h

/-- Iwaniec + exceptional characters + `ζ`: zero-free region for primitive characters of
2-power level dividing `2^k`. -/
theorem zfr_core (hI : Iwaniec74_Thm2) (hF : Ford02_Thm5) :
    ∃ c > (0 : ℝ), ∀ (k d : ℕ) (ψ : DirichletCharacter ℂ d), d ∣ 2 ^ k → ψ.IsPrimitive →
      ∀ T : ℝ, 3 ≤ T → ∀ ρ : ℂ, zmult ψ ρ ≠ 0 → ρ.re < 1 → |ρ.im| ≤ T →
        c / Xz (Lz k T) ≤ 1 - ρ.re := by
  obtain ⟨cZ, hcZ, hZ⟩ := zfr_zeta hF
  obtain ⟨cI, hcI, hIw⟩ := hI
  obtain ⟨c0, hc0, hexc⟩ := exc_const
  refine ⟨min cZ (min (cI / 2) c0), lt_min hcZ (lt_min (by linarith) hc0), ?_⟩
  intro k d ψ hd hprim T hT ρ hz hre him
  have hL := Lz_ge (k := k) hT
  have hXp := Xz_pos hL
  have hX1 := one_le_Xz hL
  obtain ⟨j, hjk, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hd
  rcases Nat.eq_zero_or_pos j with hj0 | hjpos
  · -- level 1: `ζ`
    subst hj0
    haveI : NeZero (2 ^ 0) := ⟨by norm_num⟩
    have hzero := zero_of_zmult_ne hz
    have e : DirichletCharacter.LFunction ψ ρ = riemannZeta ρ :=
      congrFun (DirichletCharacter.LFunction_modOne_eq (χ := (ψ : DirichletCharacter ℂ 1))) ρ
    rw [e] at hzero
    exact le_trans (div_le_div_of_nonneg_right (min_le_left _ _) hXp.le)
      (hZ k T hT ρ hzero hre him)
  · haveI : NeZero (2 ^ j) := ⟨by positivity⟩
    have hzero := zero_of_zmult_ne hz
    have h2j : 2 ≤ 2 ^ j := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hjpos
    have h2jk : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hjk
    rcases hIw (2 ^ j) h2j ψ hprim ρ hzero with hA | ⟨hsq, him0⟩
    · set l := Real.log (((2 ^ j : ℕ) : ℝ) * (|ρ.im| + 3)) with hl
      have hl6 : (6 : ℝ) ≤ ((2 ^ j : ℕ) : ℝ) * (|ρ.im| + 3) := by
        have : (2 : ℝ) ≤ ((2 ^ j : ℕ) : ℝ) := by exact_mod_cast h2j
        nlinarith [abs_nonneg ρ.im]
      have hl1 : 1.69 ≤ l := by
        rw [hl]; linarith [Real.log_le_log (by norm_num) hl6, log_six_gt]
      have hlL : l ≤ Lz k T := by
        rw [hl]; unfold Lz
        apply Real.log_le_log (by positivity)
        push_cast
        exact mul_le_mul h2jk (by linarith) (by positivity) (by positivity)
      have hXl : Xz l ≤ Xz (Lz k T) := Xz_mono hl1 hlL
      have hrad : Real.log (radN (2 ^ j)) ≤ 1 := by
        rw [radN_two_pow hjpos]; push_cast
        linarith [Real.log_two_lt_d9]
      have hden : Real.log (radN (2 ^ j)) + Xz l ≤ 2 * Xz (Lz k T) := by
        linarith [one_le_Xz hl1]
      have hdenp : 0 < Real.log (radN (2 ^ j)) + Xz l := by
        have := one_le_Xz hl1
        have : 0 ≤ Real.log (radN (2 ^ j)) := by
          rw [radN_two_pow hjpos]; exact Real.log_nonneg (by norm_num)
        linarith
      have hA' : cI / (Real.log (radN (2 ^ j)) + Xz l) ≤ 1 - ρ.re := by
        have := hA; unfold Xz; linarith
      calc min cZ (min (cI / 2) c0) / Xz (Lz k T) ≤ (cI / 2) / Xz (Lz k T) :=
            div_le_div_of_nonneg_right
              (le_trans (min_le_right _ _) (min_le_left _ _)) hXp.le
        _ = cI / (2 * Xz (Lz k T)) := by field_simp
        _ ≤ cI / (Real.log (radN (2 ^ j)) + Xz l) :=
            div_le_div_of_nonneg_left hcI.le hdenp hden
        _ ≤ 1 - ρ.re := hA'
    · have h8 := real_prim_two_pow_le_eight k (2 ^ j) hd ψ hsq hprim
      have hψ1 : ψ ≠ 1 := by
        intro h1
        have hc := DirichletCharacter.conductor_one (R := ℂ) (n := 2 ^ j)
        rw [← h1, hprim] at hc
        omega
      have hρ : ρ = ((ρ.re : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [him0]
      have hge : c0 ≤ 1 - ρ.re := by
        by_contra hlt; push Not at hlt
        apply hexc (2 ^ j) h2j h8 ψ hψ1 ρ _ hzero
        rw [hρ, show ((ρ.re : ℂ) - 1) = ((ρ.re - 1 : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_real, Real.norm_eq_abs, abs_lt]
        constructor <;> linarith
      calc min cZ (min (cI / 2) c0) / Xz (Lz k T) ≤ c0 / Xz (Lz k T) :=
            div_le_div_of_nonneg_right
              (le_trans (min_le_right _ _) (min_le_right _ _)) hXp.le
        _ ≤ c0 := div_le_self hc0.le hX1
        _ ≤ 1 - ρ.re := hge

/-- **Zero-free region for all characters modulo `2^k`** (v4.3 ll. 984–1001, `W = 2`). -/
theorem zfr_two_power (hI : Iwaniec74_Thm2) (hF : Ford02_Thm5) :
    ∃ c > (0 : ℝ), ∀ (k : ℕ) (χ : DirichletCharacter ℂ (2 ^ k)) (T : ℝ), 3 ≤ T →
      ∀ ρ : ℂ, zmult χ.primitiveCharacter ρ ≠ 0 → ρ.re < 1 → |ρ.im| ≤ T →
        c / Xz (Lz k T) ≤ 1 - ρ.re := by
  obtain ⟨c, hc, h⟩ := zfr_core hI hF
  exact ⟨c, hc, fun k χ T hT ρ hz hre him =>
    h k _ χ.primitiveCharacter χ.conductor_dvd_level χ.primitiveCharacter_isPrimitive T hT ρ hz
      hre him⟩

end

end GapLetter
