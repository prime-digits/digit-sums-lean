import Mathlib
import DigitSums.H1A.SignedECore
import DigitSums.H1A.SignedEFamily
import DigitSums.H1A.GapLetterBox
/-!
# The signed box estimate on odd integers (`SignedEBox`)

Signed analogue of `GapLetter.BoxMajorBound` (v4.3 ll. 1062–1111, "Periodic unit weights", `W = 2`):
for `ν ∈ {μ, λ}`, a box `(X, X+Y]` with `X ≥ e^{2000}`, `X^{999/1000} ≤ Y ≤ X`, a weight `h₀`
periodic modulo `2^j ≤ X^{1/100}` with `|h₀| ≤ 1`, and a slow twist `e(βm)` with `|β| Y ≤ 1`,

`|Σ_{X < m ≤ X+Y, m odd} ν(m) h₀(m) e(βm)| ≤ C Y (log X)^D (X^{-1/1000} + e^{-c log X / X(log X)})`.

Steps (as in v4.3): expand `h₀·1_odd` in characters modulo `2^j` (`GapLetter.char_expansion`,
coefficients `≤ 1`), replace the sharp cut-off by the trapezoid `trap` at scale `h = X^{998/1000}`
(cost `2(h+1)`), bound the smoothed character sums by `SignedE.signed_core_len` with the families
`SignedE.familyOK_mob`, `SignedE.familyOK_liou` (Dirichlet series `1/L(s,χ)`, `L(2s,χ²)/L(s,χ)`),
and remove the twist by partial summation (`GapLetter.abel_twist`).

Result: `signedBoxBound_mob`, `signedBoxBound_liou : GapLetter.Inputs → SignedBoxBound ν`.
-/

namespace SignedE

open Complex Finset SignedOne DigitSums.H1A.Spec
open scoped Classical

noncomputable section

/-- The body of `signed_core_len` for fixed constants. -/
def CoreLen (c C : ℝ) (D : ℕ) : Prop :=
  ∀ (k : ℕ) (x a b h : ℝ), 1 ≤ k → Real.exp 250 ≤ x →
      (2 : ℝ) ^ k ≤ x ^ (1 / 100 : ℝ) → x ≤ a → a + 2 * h ≤ b → b ≤ 2 * x →
      x ^ (998 / 1000 : ℝ) ≤ h →
      ∀ (f : DirichletCharacter ℂ (2 ^ k) → ℕ → ℂ) (Nf : DirichletCharacter ℂ (2 ^ k) → ℂ → ℂ),
      FamilyOK f Nf →
      ∑ χ : DirichletCharacter ℂ (2 ^ k), ‖∑' n : ℕ, f χ n * ((trap a b h n : ℝ) : ℂ)‖ ≤
        C * Real.log x ^ D * (x * x ^ (-(1 / 200) : ℝ) + (b - a) * (x ^ (-(1 / 200) : ℝ) +
          Real.exp (-(c * Real.log x / GapLetter.Xz (Real.log x)))))

theorem coreLen_of_inputs (hin : GapLetter.Inputs) : ∃ c > (0 : ℝ), ∃ (C : ℝ) (D : ℕ), CoreLen c C D :=
  signed_core_len hin

/-- A weight `ν` whose twists `χ ν` (all characters modulo `2^k`, `k ≥ 1`) form a `FamilyOK`. -/
def SignedFamily (ν : ℕ → ℝ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ Nf : DirichletCharacter ℂ (2 ^ k) → ℂ → ℂ,
    FamilyOK (k := k) (fun χ n => χ n * ((ν n : ℝ) : ℂ)) Nf

theorem signedFamily_mob : SignedFamily weightMob := fun _ hk => ⟨_, familyOK_mob hk⟩

theorem signedFamily_liou : SignedFamily weightLiouville := fun _ hk => ⟨_, familyOK_liou hk⟩

/-- **The signed box estimate** (statement). -/
def SignedBoxBound (ν : ℕ → ℝ) : Prop :=
  ∃ c > (0 : ℝ), ∃ (C : ℝ) (D : ℕ), ∀ (j X Y : ℕ) (h0 : ℕ → ℂ) (β : ℝ), 1 ≤ j →
    Real.exp 2000 ≤ X → (2 : ℝ) ^ j ≤ (X : ℝ) ^ (1 / 100 : ℝ) →
    (X : ℝ) ^ (999 / 1000 : ℝ) ≤ Y → Y ≤ X →
    (∀ m, h0 (m + 2 ^ j) = h0 m) → (∀ m, ‖h0 m‖ ≤ 1) → |β| * Y ≤ 1 →
    ‖∑ m ∈ (Ico (X + 1) (X + 1 + Y)).filter (fun m => m % 2 = 1),
        ((ν m : ℝ) : ℂ) * h0 m * eC (β * m)‖ ≤
      C * Y * Real.log X ^ D *
        ((X : ℝ) ^ (-(1 / 1000) : ℝ) + Real.exp (-(c * Real.log X / GapLetter.Xz (Real.log X))))

/-! ## Sharp versus smoothed cut-off -/

lemma ind_sub_trap {X B : ℕ} {h : ℝ} (hh : 0 < h) (hab : (X : ℝ) + 2 * h ≤ B) (m : ℕ) (hm : m < B) :
    |(if X + 1 ≤ m then (1 : ℝ) else 0) - trap X B h m| ≤
      (if m ∈ Ico (X + 1) (X + ⌈h⌉₊) then 1 else 0) +
        (if m ∈ Ico (B - ⌈h⌉₊) B then 1 else 0) := by
  have t0 := trap_nonneg hh hab (m : ℝ)
  have t1 := trap_le_one hh hab (m : ℝ)
  have hnn : (0 : ℝ) ≤ (if m ∈ Ico (B - ⌈h⌉₊) B then 1 else 0) := by split_ifs <;> norm_num
  have hnn1 : (0 : ℝ) ≤ (if m ∈ Ico (X + 1) (X + ⌈h⌉₊) then 1 else 0) := by split_ifs <;> norm_num
  by_cases hX : X + 1 ≤ m
  · rw [if_pos hX]
    by_cases h1 : m ∈ Ico (X + 1) (X + ⌈h⌉₊)
    · rw [if_pos h1, abs_le]; constructor <;> linarith
    by_cases h2 : m ∈ Ico (B - ⌈h⌉₊) B
    · rw [if_pos h2, abs_le]; constructor <;> linarith
    rw [if_neg h1, if_neg h2]
    have hm1 : X + ⌈h⌉₊ ≤ m := by simp only [Finset.mem_Ico] at h1; omega
    have hm2 : m + ⌈h⌉₊ < B := by simp only [Finset.mem_Ico] at h2; omega
    have hc : h ≤ (⌈h⌉₊ : ℝ) := Nat.le_ceil h
    have r1 : (X : ℝ) + h ≤ m := by
      have : ((X + ⌈h⌉₊ : ℕ) : ℝ) ≤ m := by exact_mod_cast hm1
      push_cast at this; linarith
    have r2 : (m : ℝ) ≤ B - h := by
      have : ((m + ⌈h⌉₊ : ℕ) : ℝ) ≤ B := by exact_mod_cast hm2.le
      push_cast at this; linarith
    rw [trap_mid hh hab r1 r2]; simp
  · rw [if_neg hX]
    have hle : (m : ℝ) ≤ X := by exact_mod_cast (by omega : m ≤ X)
    rw [trap_of_le hh hab hle]; simp only [sub_zero, abs_zero]; linarith

lemma sharp_smooth {X B : ℕ} {h : ℝ} (hh : 0 < h) (hab : (X : ℝ) + 2 * h ≤ B) (g : ℕ → ℂ)
    (hg : ∀ m, ‖g m‖ ≤ 1) :
    ‖∑ m ∈ Ico (X + 1) B, g m - ∑ m ∈ range B, g m * ((trap X B h m : ℝ) : ℂ)‖ ≤ 2 * (h + 1) := by
  have e : ∑ m ∈ Ico (X + 1) B, g m - ∑ m ∈ range B, g m * ((trap X B h m : ℝ) : ℂ) =
      ∑ m ∈ range B, g m * (((if X + 1 ≤ m then (1 : ℝ) else 0) - trap X B h m : ℝ) : ℂ) := by
    have : ∑ m ∈ Ico (X + 1) B, g m = ∑ m ∈ range B, g m * (((if X + 1 ≤ m then (1 : ℝ) else 0) : ℝ) : ℂ) := by
      rw [Finset.range_eq_Ico]
      rw [← Finset.sum_Ico_consecutive _ (Nat.zero_le (min (X + 1) B)) (min_le_right (X + 1) B)]
      have h1 : ∑ m ∈ Ico 0 (min (X + 1) B), g m * (((if X + 1 ≤ m then (1 : ℝ) else 0) : ℝ) : ℂ) = 0 :=
        Finset.sum_eq_zero fun m hm => by
          rw [if_neg (by simp only [Finset.mem_Ico] at hm; omega)]; simp
      rw [h1, zero_add]
      rcases le_total (X + 1) B with hXB | hXB
      · rw [min_eq_left hXB]
        exact Finset.sum_congr rfl fun m hm => by
          rw [if_pos (Finset.mem_Ico.mp hm).1]; simp
      · rw [min_eq_right hXB, Finset.Ico_self, Finset.sum_empty, Finset.Ico_eq_empty (by omega),
          Finset.sum_empty]
    rw [this, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun m _ => by push_cast; ring
  rw [e]
  refine (norm_sum_le _ _).trans ?_
  have hpt : ∀ m ∈ range B, ‖g m * (((if X + 1 ≤ m then (1 : ℝ) else 0) - trap X B h m : ℝ) : ℂ)‖ ≤
      (if m ∈ Ico (X + 1) (X + ⌈h⌉₊) then 1 else 0) + (if m ∈ Ico (B - ⌈h⌉₊) B then 1 else 0) := by
    intro m hm
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have := ind_sub_trap hh hab m (Finset.mem_range.mp hm)
    have := hg m
    nlinarith [norm_nonneg (g m), abs_nonneg ((if X + 1 ≤ m then (1 : ℝ) else 0) - trap X B h m)]
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_boole]
  have c1 : (((range B).filter (fun m => m ∈ Ico (X + 1) (X + ⌈h⌉₊))).card : ℝ) ≤ ⌈h⌉₊ := by
    have := Finset.card_le_card (s := (range B).filter (fun m => m ∈ Ico (X + 1) (X + ⌈h⌉₊)))
      (t := Ico (X + 1) (X + ⌈h⌉₊)) (fun m hm => (Finset.mem_filter.mp hm).2)
    rw [Nat.card_Ico] at this
    exact_mod_cast this.trans (by omega)
  have c2 : (((range B).filter (fun m => m ∈ Ico (B - ⌈h⌉₊) B)).card : ℝ) ≤ ⌈h⌉₊ := by
    have := Finset.card_le_card (s := (range B).filter (fun m => m ∈ Ico (B - ⌈h⌉₊) B))
      (t := Ico (B - ⌈h⌉₊) B) (fun m hm => (Finset.mem_filter.mp hm).2)
    rw [Nat.card_Ico] at this
    exact_mod_cast this.trans (by omega)
  have hc : (⌈h⌉₊ : ℝ) < h + 1 := Nat.ceil_lt_add_one hh.le
  linarith

/-! ## The untwisted box -/

set_option maxHeartbeats 1000000 in
lemma untwisted {ν : ℕ → ℝ} (hfam : SignedFamily ν) (hν : ∀ m, |ν m| ≤ 1) {c C : ℝ} {D : ℕ}
    (hcore : CoreLen c C D) {j X B : ℕ} (h0 : ℕ → ℂ) (hj : 1 ≤ j) (hX : Real.exp 250 ≤ (X : ℝ))
    (hq : (2 : ℝ) ^ j ≤ (X : ℝ) ^ (1 / 100 : ℝ))
    (hB1 : (X : ℝ) + 2 * (X : ℝ) ^ (998 / 1000 : ℝ) ≤ B) (hB2 : (B : ℝ) ≤ 2 * X)
    (hper : ∀ m, h0 (m + 2 ^ j) = h0 m) (hb : ∀ m, ‖h0 m‖ ≤ 1) :
    ‖∑ m ∈ (Ico (X + 1) B).filter (fun m => m % 2 = 1), ((ν m : ℝ) : ℂ) * h0 m‖ ≤
      2 * ((X : ℝ) ^ (998 / 1000 : ℝ) + 1) + C * Real.log X ^ D *
        ((X : ℝ) * (X : ℝ) ^ (-(1 / 200) : ℝ) + ((B : ℝ) - X) * ((X : ℝ) ^ (-(1 / 200) : ℝ) +
          Real.exp (-(c * Real.log X / GapLetter.Xz (Real.log X))))) := by
  haveI : NeZero (2 ^ j) := ⟨by positivity⟩
  have hx0 : (0 : ℝ) < X := lt_of_lt_of_le (Real.exp_pos _) hX
  set h : ℝ := (X : ℝ) ^ (998 / 1000 : ℝ) with hhdef
  have hh : 0 < h := Real.rpow_pos_of_pos hx0 _
  obtain ⟨Nf, hNf⟩ := hfam j hj
  set F : DirichletCharacter ℂ (2 ^ j) → ℕ → ℂ := fun χ n => χ n * ((ν n : ℝ) : ℂ) with hF
  have hcl := hcore j X X B h hj hX hq le_rfl hB1 hB2 le_rfl F Nf hNf
  set g : ℕ → ℂ := fun m => (if m % 2 = 1 then h0 m else 0) * ((ν m : ℝ) : ℂ) with hg
  have hgb : ∀ m, ‖g m‖ ≤ 1 := by
    intro m
    simp only [hg, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h1 : ‖(if m % 2 = 1 then h0 m else 0)‖ ≤ 1 := by split_ifs <;> simp [hb]
    have := hν m
    nlinarith [norm_nonneg (if m % 2 = 1 then h0 m else 0), abs_nonneg (ν m)]
  have hfilt : ∑ m ∈ (Ico (X + 1) B).filter (fun m => m % 2 = 1), ((ν m : ℝ) : ℂ) * h0 m =
      ∑ m ∈ Ico (X + 1) B, g m := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun m _ => by simp only [hg]; split_ifs <;> simp [mul_comm]
  have hexp : ∀ m, g m = ∑ χ : DirichletCharacter ℂ (2 ^ j), GapLetter.hhat j h0 χ * F χ m := by
    intro m
    simp only [hg, hF]
    rw [GapLetter.char_expansion hj h0 hper m, Finset.sum_mul]
    exact Finset.sum_congr rfl fun χ _ => by ring
  have htsum : ∀ χ : DirichletCharacter ℂ (2 ^ j),
      ∑' n : ℕ, F χ n * ((trap X B h n : ℝ) : ℂ) = ∑ n ∈ range B, F χ n * ((trap X B h n : ℝ) : ℂ) := by
    intro χ
    refine tsum_eq_sum fun n hn => ?_
    have hnB : (B : ℝ) ≤ n := by exact_mod_cast (by simpa using hn : B ≤ n)
    rw [trap_of_ge hh hB1 hnB]; simp
  have hsmooth : ∑ m ∈ range B, g m * ((trap X B h m : ℝ) : ℂ) =
      ∑ χ : DirichletCharacter ℂ (2 ^ j), GapLetter.hhat j h0 χ *
        ∑' n : ℕ, F χ n * ((trap X B h n : ℝ) : ℂ) := by
    simp_rw [htsum, hexp, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun χ _ => Finset.sum_congr rfl fun m _ => by ring
  have hsm_le : ‖∑ m ∈ range B, g m * ((trap X B h m : ℝ) : ℂ)‖ ≤
      ∑ χ : DirichletCharacter ℂ (2 ^ j), ‖∑' n : ℕ, F χ n * ((trap X B h n : ℝ) : ℂ)‖ := by
    rw [hsmooth]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun χ _ => ?_)
    rw [norm_mul]
    have := GapLetter.hhat_norm_le j h0 hb χ
    exact mul_le_of_le_one_left (norm_nonneg _) this
  have hss := sharp_smooth hh hB1 g hgb
  rw [hfilt]
  calc ‖∑ m ∈ Ico (X + 1) B, g m‖
      ≤ ‖∑ m ∈ Ico (X + 1) B, g m - ∑ m ∈ range B, g m * ((trap X B h m : ℝ) : ℂ)‖ +
          ‖∑ m ∈ range B, g m * ((trap X B h m : ℝ) : ℂ)‖ := norm_le_norm_sub_add _ _
    _ ≤ _ := add_le_add hss (hsm_le.trans hcl)

/-! ## The twisted box -/

lemma rpow_div_500_ge {X : ℝ} (hX : Real.exp 2000 ≤ X) : 13 ≤ X ^ (1 / 500 : ℝ) := by
  have hx0 : 0 < X := lt_of_lt_of_le (Real.exp_pos _) hX
  have hL : 2000 ≤ Real.log X := by rw [Real.le_log_iff_exp_le hx0]; exact hX
  rw [Real.rpow_def_of_pos hx0]
  have h4 : (4 : ℝ) ≤ Real.log X * (1 / 500) := by linarith
  have := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 4 by norm_num)
  have := Real.exp_le_exp.mpr h4
  nlinarith

set_option maxHeartbeats 2000000 in
/-- **Signed box estimate** for a signed family. -/
theorem signedBoxBound_of {ν : ℕ → ℝ} (hfam : SignedFamily ν) (hν : ∀ m, |ν m| ≤ 1)
    (hin : GapLetter.Inputs) : SignedBoxBound ν := by
  obtain ⟨c, hc, C, D, hcore⟩ := coreLen_of_inputs hin
  refine ⟨c, hc, (1 + 2 * Real.pi) * (3 * |C| + 10), D, ?_⟩
  intro j X Y h0 β hj hX hq hY hYX hper hb hβ
  set L := Real.log (X : ℝ) with hL
  have hx0 : 0 < (X : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hX
  have hL2000 : 2000 ≤ L := by rw [hL, Real.le_log_iff_exp_le hx0]; exact hX
  have hX250 : Real.exp 250 ≤ (X : ℝ) := le_trans (Real.exp_le_exp.mpr (by norm_num)) hX
  have hx1 : (1 : ℝ) ≤ X := le_trans (Real.one_le_exp (by norm_num)) hX
  have hX1 : 1 ≤ X := by exact_mod_cast hx1
  have hpowx : ∀ a b : ℝ, a ≤ b → (X : ℝ) ^ a ≤ (X : ℝ) ^ b := fun a b h =>
    Real.rpow_le_rpow_of_exponent_le hx1 h
  have hmulx : ∀ a b : ℝ, (X : ℝ) ^ a * (X : ℝ) ^ b = (X : ℝ) ^ (a + b) := fun a b =>
    (Real.rpow_add hx0 a b).symm
  set w := (X : ℝ) ^ (-(1 / 1000) : ℝ) with hw
  set E := Real.exp (-(c * L / GapLetter.Xz L)) with hE
  set h := (X : ℝ) ^ (998 / 1000 : ℝ) with hhdef
  have hw0 : 0 ≤ w := Real.rpow_nonneg hx0.le _
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have hh1 : 1 ≤ h := Real.one_le_rpow hx1 (by norm_num)
  have hYr : (Y : ℝ) ≤ (X : ℝ) := by exact_mod_cast hYX
  have hhYw : h ≤ Y * w := by
    have : h = (X : ℝ) ^ (999 / 1000 : ℝ) * w := by rw [hhdef, hw, hmulx]; norm_num
    rw [this]; exact mul_le_mul_of_nonneg_right hY hw0
  have h13 : 13 * h ≤ X := by
    have := rpow_div_500_ge hX
    have e : h * (X : ℝ) ^ (1 / 500 : ℝ) = X := by
      rw [hhdef, hmulx]; norm_num
    nlinarith
  have hL1 : 1 ≤ L := by linarith
  have hLD : 1 ≤ L ^ D := one_le_pow₀ hL1
  -- the odd-restricted coefficients
  set a : ℕ → ℂ := fun m => if m % 2 = 1 then ((ν m : ℝ) : ℂ) * h0 m else 0 with ha
  have hab : ∀ m, ‖a m‖ ≤ 1 := by
    intro m; simp only [ha]; split_ifs
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have := hν m; have := hb m
      nlinarith [norm_nonneg (h0 m), abs_nonneg (ν m)]
    · simp
  have hsumfilt : ∀ p q : ℕ, ∑ m ∈ (Ico p q).filter (fun m => m % 2 = 1), ((ν m : ℝ) : ℂ) * h0 m =
      ∑ m ∈ Ico p q, a m := fun p q => by rw [Finset.sum_filter]
  have htriv : ∀ p i : ℕ, ‖∑ m ∈ Ico p (p + i), a m‖ ≤ i := by
    intro p i
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun m _ => hab m).trans ?_
    simp
  set Cp : ℝ := |C| * L ^ D * ((X : ℝ) * (X : ℝ) ^ (-(1 / 200) : ℝ) +
    2 * Y * ((X : ℝ) ^ (-(1 / 200) : ℝ) + E)) with hCp
  have hx200 : 0 ≤ (X : ℝ) ^ (-(1 / 200) : ℝ) := Real.rpow_nonneg hx0.le _
  have hCp0 : 0 ≤ Cp := by positivity
  set P : ℝ := 4 * h + 1 + 2 * (h + 1) + Cp with hP
  have hprefix : ∀ i ≤ Y, ‖∑ m ∈ Ico (X + 1) (X + 1 + i), a m‖ ≤ P := by
    intro i hi
    have hir : (i : ℝ) ≤ Y := by exact_mod_cast hi
    by_cases hsmall : (i : ℝ) < 4 * h
    · refine (htriv _ _).trans ?_
      simp only [hP]; linarith
    push Not at hsmall
    set i' := min i (X - 1) with hi'
    have hi'i : i' ≤ i := min_le_left _ _
    have hi'X : i' ≤ X - 1 := min_le_right _ _
    have hdiff : i ≤ i' + 1 := by omega
    have hsplit : ∑ m ∈ Ico (X + 1) (X + 1 + i), a m =
        ∑ m ∈ Ico (X + 1) (X + 1 + i'), a m + ∑ m ∈ Ico (X + 1 + i') (X + 1 + i' + (i - i')), a m := by
      rw [show X + 1 + i' + (i - i') = X + 1 + i by omega]
      exact (Finset.sum_Ico_consecutive _ (by omega) (by omega)).symm
    have h2 : ‖∑ m ∈ Ico (X + 1 + i') (X + 1 + i' + (i - i')), a m‖ ≤ 1 := by
      refine (htriv _ _).trans ?_
      exact_mod_cast (by omega : i - i' ≤ 1)
    have hi'big : 2 * h ≤ (i' : ℝ) := by
      rcases le_total i (X - 1) with hle | hle
      · rw [hi', min_eq_left hle]; linarith
      · rw [hi', min_eq_right hle]
        have : ((X - 1 : ℕ) : ℝ) = (X : ℝ) - 1 := by rw [Nat.cast_sub hX1]; simp
        rw [this]; linarith
    have hB1 : (X : ℝ) + 2 * h ≤ ((X + 1 + i' : ℕ) : ℝ) := by push_cast; linarith
    have hB2 : ((X + 1 + i' : ℕ) : ℝ) ≤ 2 * X := by
      have : X + 1 + i' ≤ 2 * X := by omega
      exact_mod_cast this
    have hu := untwisted hfam hν hcore h0 hj hX250 hq hB1 hB2 hper hb
    rw [hsumfilt] at hu
    have hBX : ((X + 1 + i' : ℕ) : ℝ) - X ≤ 2 * Y := by
      push_cast
      have : (i' : ℝ) ≤ Y := le_trans (by exact_mod_cast hi'i) hir
      have hY1 : (1 : ℝ) ≤ Y := by
        have : (1 : ℝ) ≤ (X : ℝ) ^ (999 / 1000 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
        linarith
      linarith
    have hBX0 : 0 ≤ ((X + 1 + i' : ℕ) : ℝ) - X := by
      push_cast; have : (0 : ℝ) ≤ i' := Nat.cast_nonneg _
      linarith
    have hcmp : C * L ^ D * ((X : ℝ) * (X : ℝ) ^ (-(1 / 200) : ℝ) + (((X + 1 + i' : ℕ) : ℝ) - X) *
        ((X : ℝ) ^ (-(1 / 200) : ℝ) + E)) ≤ Cp := by
      have hin0 : 0 ≤ (X : ℝ) * (X : ℝ) ^ (-(1 / 200) : ℝ) + (((X + 1 + i' : ℕ) : ℝ) - X) *
          ((X : ℝ) ^ (-(1 / 200) : ℝ) + E) := by positivity
      calc C * L ^ D * _ ≤ |C| * L ^ D * ((X : ℝ) * (X : ℝ) ^ (-(1 / 200) : ℝ) +
            (((X + 1 + i' : ℕ) : ℝ) - X) * ((X : ℝ) ^ (-(1 / 200) : ℝ) + E)) := by
            apply mul_le_mul_of_nonneg_right _ hin0
            exact mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
        _ ≤ Cp := by
            simp only [hCp]
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            have := mul_le_mul_of_nonneg_right hBX (add_nonneg hx200 hE0)
            linarith
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    simp only [hP]
    have : (0 : ℝ) ≤ h := by linarith
    linarith
  have habel := GapLetter.abel_twist a (X + 1) Y β P hprefix
  have hβY : 1 + 2 * Real.pi * |β| * Y ≤ 1 + 2 * Real.pi := by
    have := Real.pi_pos; nlinarith
  have hP0 : 0 ≤ P := by simp only [hP]; positivity
  -- `P` in final form
  have hPfin : P ≤ (3 * |C| + 10) * Y * L ^ D * (w + E) := by
    have hx199 : (X : ℝ) * (X : ℝ) ^ (-(1 / 200) : ℝ) ≤ Y * w := by
      have : (X : ℝ) * (X : ℝ) ^ (-(1 / 200) : ℝ) ≤ h := by
        nth_rewrite 1 [← Real.rpow_one (X : ℝ)]; rw [hmulx, hhdef]; exact hpowx _ _ (by norm_num)
      linarith
    have h200 : (X : ℝ) ^ (-(1 / 200) : ℝ) ≤ w := hpowx _ _ (by norm_num)
    have hYw0 : 0 ≤ (Y : ℝ) * w := by positivity
    have hCL : 0 ≤ |C| * L ^ D := by positivity
    have t1 : Cp ≤ |C| * L ^ D * (Y * w) + |C| * L ^ D * (2 * Y * (w + E)) := by
      simp only [hCp]
      rw [← mul_add]
      apply mul_le_mul_of_nonneg_left _ hCL
      have := mul_le_mul_of_nonneg_left (add_le_add_right h200 E) (by positivity : (0 : ℝ) ≤ 2 * Y)
      linarith
    have t2 : 4 * h + 1 + 2 * (h + 1) ≤ 9 * (Y * w) := by linarith
    have t3 : Y * w ≤ Y * L ^ D * (w + E) := by
      have : (Y : ℝ) * w * 1 ≤ Y * (w + E) * L ^ D :=
        mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg Y)) hLD
          zero_le_one (by positivity)
      nlinarith
    have t4 : |C| * L ^ D * (2 * Y * (w + E)) = 2 * |C| * (Y * L ^ D * (w + E)) := by ring
    have t5 : |C| * L ^ D * (Y * w) ≤ |C| * (Y * L ^ D * (w + E)) := by
      have hYwE : (Y : ℝ) * w ≤ Y * (w + E) := mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg Y)
      calc |C| * L ^ D * (Y * w) ≤ |C| * L ^ D * (Y * (w + E)) := mul_le_mul_of_nonneg_left hYwE hCL
        _ = |C| * (Y * L ^ D * (w + E)) := by ring
    have t6 : (3 * |C| + 10) * Y * L ^ D * (w + E) = 3 * |C| * (Y * L ^ D * (w + E)) +
        10 * (Y * L ^ D * (w + E)) := by ring
    have t7 : 0 ≤ Y * L ^ D * (w + E) := by positivity
    simp only [hP]
    nlinarith
  have e : ∑ m ∈ Ico (X + 1) (X + 1 + Y), a m * eC (β * m) =
      ∑ m ∈ (Ico (X + 1) (X + 1 + Y)).filter (fun m => m % 2 = 1),
        ((ν m : ℝ) : ℂ) * h0 m * eC (β * m) := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun m _ => by simp only [ha]; split_ifs <;> simp
  rw [← e]
  calc _ ≤ P * (1 + 2 * Real.pi * |β| * Y) := habel
    _ ≤ P * (1 + 2 * Real.pi) := mul_le_mul_of_nonneg_left hβY hP0
    _ ≤ ((3 * |C| + 10) * Y * L ^ D * (w + E)) * (1 + 2 * Real.pi) :=
        mul_le_mul_of_nonneg_right hPfin (by positivity)
    _ = _ := by ring

/-- **Signed box estimate for `μ`**, from the published inputs. -/
theorem signedBoxBound_mob (hin : GapLetter.Inputs) : SignedBoxBound weightMob :=
  signedBoxBound_of signedFamily_mob (fun m => by
    unfold weightMob; exact_mod_cast ArithmeticFunction.abs_moebius_le_one) hin

/-- **Signed box estimate for `λ`**, from the published inputs. -/
theorem signedBoxBound_liou (hin : GapLetter.Inputs) : SignedBoxBound weightLiouville :=
  signedBoxBound_of signedFamily_liou abs_weightLiouville_le hin

end

end SignedE

#print axioms SignedE.sharp_smooth
#print axioms SignedE.untwisted
#print axioms SignedE.signedBoxBound_mob
#print axioms SignedE.signedBoxBound_liou
