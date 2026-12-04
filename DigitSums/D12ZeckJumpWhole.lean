/-
Copyright (c) 2026 Martin. All rights reserved.
Formalization of Task L031 (Paper D12 `block_functions.tex`, §2.5 `lem:zeck_jump` — WHOLE LEMMA):
1. **Golden-ratio identity & Zeckendorf tail bound**:
   - `fibZ_succ_sub_phi_mul`: `fibZ (n + 1) - φ * fibZ n = (-φ)^(-(n + 1))` for all `n : ℕ`.
   - `zeck_tail_sum_lt`: for any `IsZeckSupport S` with `∀ i ∈ S, m ≤ i`,
     `∑ i ∈ S, φ^(-(i + 1)) < φ^(-m)`.
2. **Part (i) — Exact stabilization of `g_Z(a) := s_Z(a * F_r)`**:
   - `zeck_mul_fib_shift`: for any `a r : ℕ` with `(a : ℝ) ≤ φ^(r - 1)` (`r ≥ 1`),
     the Zeckendorf support of `a * F_{r+1}` is the exact `+1`-shift of the Zeckendorf support of `a * F_r`,
     and `sZ (a * fibZ (r + 1)) = sZ (a * fibZ r)`.
   - `lem_zeck_jump_part1`: for `dZ a := 2 * Nat.clog 2 (a + 3) + 4` and all `r > dZ a`,
     `sZ (a * fibZ r) = gZ a`, every Zeckendorf digit of `a * F_r` lies in `[r - dZ a, r + dZ a]`,
     and `gZ a ≤ 2 * Nat.clog 2 (a + 3) + 6`.
3. **Part (ii) — Non-vanishing `k`-th forward difference for ALL `k ≥ 1`**:
   - `lem_zeck_jump_part2_all_k`: for EVERY `k ≥ 1`, with `M_k := 2^(k + 4) * k!`, there exist
     `0 ≤ a₁ < a₂ ≤ M_k - k` such that `fwdDiff k gZ a₂ - fwdDiff k gZ a₁ ≠ 0`.
   - `lem_zeck_jump_whole`: combines Parts (i), (ii) for all `k ≥ 1`, and the exact `k ∈ {1, 2, 3, 4}`
     alternating jump `= 1` (reusing `D12GowersElem.zeck_alternating_jump_small`).

Zero `sorry`, `admit`, `axiom`, `native_decide`, `opaque`, `implemented_by`, or `unsafe`.
-/
import Mathlib
import DigitSums.D12GowersElem

set_option autoImplicit false
open scoped Classical

namespace DigitSums.D12ZeckJumpWhole

open Finset BigOperators Real DigitSums.D12GowersElem

/-! ## Section 1: Golden-Ratio Identity and Sharp Zeckendorf Tail Bound -/

/-- Golden ratio `φ = (1 + √5) / 2`. -/
noncomputable def phi : ℝ := (1 + Real.sqrt 5) / 2

theorem phi_pos : 0 < phi := by
  unfold phi
  have h : (0 : ℝ) < Real.sqrt 5 := Real.sqrt_pos.2 (by norm_num)
  linarith

theorem phi_gt_one : 1 < phi := by
  unfold phi
  have h : (1 : ℝ) < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  linarith

theorem phi_sq : phi ^ 2 = phi + 1 := by
  unfold phi
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith

theorem phi_inv_add_inv_sq : phi ^ (-1 : ℤ) + phi ^ (-2 : ℤ) = 1 := by
  have hp : phi ≠ 0 := phi_pos.ne'
  have hsq : phi ^ 2 = phi + 1 := phi_sq
  rw [zpow_neg, zpow_neg, zpow_one, zpow_two]
  field_simp [hp]
  nlinarith

theorem phi_sq_gt_two : 2 < phi ^ 2 := by
  rw [phi_sq]; linarith [phi_gt_one]

/-- Exact Fibonacci-golden-ratio identity:
for every `n : ℕ`, `(fibZ (n + 1) : ℝ) - φ * (fibZ n : ℝ) = (-φ)^(-(n + 1))`. -/
theorem fibZ_succ_sub_phi_mul (n : ℕ) :
    (fibZ (n + 1) : ℝ) - phi * (fibZ n : ℝ) = (-phi) ^ (-(n + 1 : ℤ)) := by
  have hp : phi ≠ 0 := phi_pos.ne'
  have hsq : phi ^ 2 = phi + 1 := phi_sq
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 =>
      change (1 : ℝ) - phi * 1 = (-phi) ^ (-1 : ℤ)
      rw [mul_one, zpow_neg, zpow_one]
      field_simp [hp]
      nlinarith
    | 1 =>
      change (2 : ℝ) - phi * 1 = (-phi) ^ (-2 : ℤ)
      rw [mul_one, zpow_neg, zpow_two]
      field_simp [hp]
      nlinarith
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      have hrec1 : (fibZ (m + 3) : ℝ) = (fibZ (m + 2) : ℝ) + (fibZ (m + 1) : ℝ) := by
        exact_mod_cast fibZ_rec (m + 1)
      have hrec2 : (fibZ (m + 2) : ℝ) = (fibZ (m + 1) : ℝ) + (fibZ m : ℝ) := by
        exact_mod_cast fibZ_rec m
      have hstep : (fibZ (m + 3) : ℝ) - phi * (fibZ (m + 2) : ℝ) =
          ((fibZ (m + 2) : ℝ) - phi * (fibZ (m + 1) : ℝ)) +
          ((fibZ (m + 1) : ℝ) - phi * (fibZ m : ℝ)) := by
        rw [hrec1, hrec2]; ring
      rw [hstep, h1, h2]
      have hnp : (-phi : ℝ) ≠ 0 := neg_ne_zero.2 hp
      have hexp1 : -((m + 1 : ℕ) + 1 : ℤ) = -((m + 2 : ℕ) + 1 : ℤ) + 1 := by omega
      have hexp2 : -((m : ℕ) + 1 : ℤ) = -((m + 2 : ℕ) + 1 : ℤ) + 2 := by omega
      rw [hexp1, hexp2, zpow_add₀ hnp, zpow_add₀ hnp, zpow_one, zpow_two]
      have hfac : (-phi) + (-phi) * (-phi) = 1 := by nlinarith
      calc (-phi) ^ (-((m + 2 : ℕ) + 1 : ℤ)) * (-phi) +
            (-phi) ^ (-((m + 2 : ℕ) + 1 : ℤ)) * ((-phi) * (-phi))
          = (-phi) ^ (-((m + 2 : ℕ) + 1 : ℤ)) * ((-phi) + (-phi) * (-phi)) := by ring
        _ = (-phi) ^ (-((m + 2 : ℕ) + 1 : ℤ)) := by rw [hfac, mul_one]

/-- Sharp tail bound for any valid Zeckendorf support `S`:
if `∀ i ∈ S, m ≤ i`, then `∑ i ∈ S, φ^(-(i + 1)) < φ^(-m)`. -/
theorem zeck_tail_sum_lt (S : Finset ℕ) (hS : IsZeckSupport S) :
    ∀ m : ℕ, (∀ i ∈ S, m ≤ i) →
      ∑ i ∈ S, phi ^ (-(i + 1 : ℤ)) < phi ^ (-(m : ℤ)) := by
  induction S using Finset.strongInduction with
  | H S ih =>
    intro m hm
    by_cases hne : S.Nonempty
    · let k := S.min' hne
      have hk_mem : k ∈ S := Finset.min'_mem S hne
      have hmk : m ≤ k := hm k hk_mem
      let S' := S.erase k
      have hS'_sub : S' ⊂ S := Finset.erase_ssubset hk_mem
      have hS'_zeck : IsZeckSupport S' := by
        refine ⟨fun i hi => hS.1 i (Finset.mem_of_mem_erase hi),
          fun i hi h => hS.2 i (Finset.mem_of_mem_erase hi) (Finset.mem_of_mem_erase h)⟩
      have hS'_ge : ∀ i ∈ S', k + 2 ≤ i := by
        intro i hi
        have hne_ik : i ≠ k := (Finset.mem_erase.1 hi).1
        have hi_mem : i ∈ S := Finset.mem_of_mem_erase hi
        have hki : k ≤ i := Finset.min'_le S i hi_mem
        have hnot_adj : k + 1 ∉ S := hS.2 k hk_mem
        have hne_adj : k + 1 ≠ i := fun h => hnot_adj (h ▸ hi_mem)
        omega
      have hih := ih S' hS'_sub hS'_zeck (k + 2) hS'_ge
      have hih' : ∑ i ∈ S', phi ^ (-(i + 1 : ℤ)) < phi ^ (-(k + 2 : ℤ)) := by
        simpa [Nat.cast_add] using hih
      rw [← Finset.add_sum_erase _ _ hk_mem]
      have hsum_eq : phi ^ (-(k + 1 : ℤ)) + phi ^ (-(k + 2 : ℤ)) = phi ^ (-(k : ℤ)) := by
        have hp : phi ≠ 0 := phi_pos.ne'
        have h1 : -(k + 1 : ℤ) = -(k : ℤ) + (-1 : ℤ) := by omega
        have h2 : -(k + 2 : ℤ) = -(k : ℤ) + (-2 : ℤ) := by omega
        rw [h1, h2, zpow_add₀ hp, zpow_add₀ hp, ← mul_add, phi_inv_add_inv_sq, mul_one]
      have hmono : phi ^ (-(k : ℤ)) ≤ phi ^ (-(m : ℤ)) :=
        zpow_le_zpow_right₀ phi_gt_one.le (by omega)
      have hlt : phi ^ (-(k + 1 : ℤ)) + ∑ x ∈ S', phi ^ (-(x + 1 : ℤ)) < phi ^ (-(k : ℤ)) := by
        linarith
      exact lt_of_lt_of_le hlt hmono
    · rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.sum_empty]
      exact zpow_pos phi_pos _

/-! ## Section 2: Part (i) — Exact Stabilization of `a * F_r` -/

/-- One-step shift theorem: if `r ≥ 1` and `(a : ℝ) ≤ φ^(r - 1)`, then the Zeckendorf support
of `a * F_{r+1}` is the `+1`-shift of the Zeckendorf support of `a * F_r`, and
`sZ (a * fibZ (r + 1)) = sZ (a * fibZ r)`. -/
theorem zeck_mul_fib_shift {a r : ℕ} (hr : 1 ≤ r) (ha : (a : ℝ) ≤ phi ^ (r - 1 : ℕ)) :
    let S := (zeck_exists (a * fibZ r)).choose
    IsZeckSupport (S.image (· + 1)) ∧
    ∑ j ∈ S.image (· + 1), fibZ j = a * fibZ (r + 1) ∧
    sZ (a * fibZ (r + 1)) = sZ (a * fibZ r) := by
  set S := (zeck_exists (a * fibZ r)).choose
  have hS_zeck : IsZeckSupport S := (zeck_exists (a * fibZ r)).choose_spec.1
  have hS_sum : ∑ i ∈ S, fibZ i = a * fibZ r := (zeck_exists (a * fibZ r)).choose_spec.2
  have hS'_zeck : IsZeckSupport (S.image (· + 1)) := by
    constructor
    · intro j hj
      rcases Finset.mem_image.1 hj with ⟨i, _, rfl⟩
      omega
    · intro j₁ hj₁ hj₂
      rcases Finset.mem_image.1 hj₁ with ⟨i₁, hi₁, rfl⟩
      rcases Finset.mem_image.1 hj₂ with ⟨i₂, hi₂, h2⟩
      have hi_eq : i₂ = i₁ + 1 := by omega
      exact hS_zeck.2 i₁ hi₁ (hi_eq ▸ hi₂)
  have hsum_eq : ∑ j ∈ S.image (· + 1), fibZ j = a * fibZ (r + 1) := by
    rw [Finset.sum_image (fun _ _ _ _ h => by omega)]
    have hdiff_real : |(∑ i ∈ S, (fibZ (i + 1) : ℝ)) - (a : ℝ) * (fibZ (r + 1) : ℝ)| < 1 := by
      have hlin : (∑ i ∈ S, (fibZ (i + 1) : ℝ)) - (a : ℝ) * (fibZ (r + 1) : ℝ) =
          (∑ i ∈ S, ((fibZ (i + 1) : ℝ) - phi * (fibZ i : ℝ))) -
          (a : ℝ) * ((fibZ (r + 1) : ℝ) - phi * (fibZ r : ℝ)) := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
        have hS_real : ∑ i ∈ S, (fibZ i : ℝ) = (a : ℝ) * (fibZ r : ℝ) := by exact_mod_cast hS_sum
        rw [hS_real]; ring
      rw [hlin]
      have hterm : ∑ i ∈ S, ((fibZ (i + 1) : ℝ) - phi * (fibZ i : ℝ)) =
          ∑ i ∈ S, (-phi) ^ (-(i + 1 : ℤ)) :=
        Finset.sum_congr rfl fun i _ => fibZ_succ_sub_phi_mul i
      rw [hterm, fibZ_succ_sub_phi_mul r]
      have htri : |(∑ i ∈ S, (-phi) ^ (-(i + 1 : ℤ))) - (a : ℝ) * (-phi) ^ (-(r + 1 : ℤ))| ≤
          (∑ i ∈ S, phi ^ (-(i + 1 : ℤ))) + (a : ℝ) * phi ^ (-(r + 1 : ℤ)) := by
        calc |(∑ i ∈ S, (-phi) ^ (-(i + 1 : ℤ))) - (a : ℝ) * (-phi) ^ (-(r + 1 : ℤ))|
            ≤ |∑ i ∈ S, (-phi) ^ (-(i + 1 : ℤ))| + |(a : ℝ) * (-phi) ^ (-(r + 1 : ℤ))| := abs_sub _ _
          _ ≤ (∑ i ∈ S, |(-phi) ^ (-(i + 1 : ℤ))|) + (a : ℝ) * |(-phi) ^ (-(r + 1 : ℤ))| := by
              gcongr
              · exact Finset.abs_sum_le_sum_abs _ _
              · rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg a)]
          _ = (∑ i ∈ S, phi ^ (-(i + 1 : ℤ))) + (a : ℝ) * phi ^ (-(r + 1 : ℤ)) := by
              congr 1
              · refine Finset.sum_congr rfl fun i _ => ?_
                rw [abs_zpow, abs_neg, abs_of_pos phi_pos]
              · rw [abs_zpow, abs_neg, abs_of_pos phi_pos]
      have hS_lt : ∑ i ∈ S, phi ^ (-(i + 1 : ℤ)) < phi ^ (-1 : ℤ) :=
        zeck_tail_sum_lt S hS_zeck 1 hS_zeck.1
      have ha_le : (a : ℝ) * phi ^ (-(r + 1 : ℤ)) ≤ phi ^ (-2 : ℤ) := by
        have hp : phi ≠ 0 := phi_pos.ne'
        calc (a : ℝ) * phi ^ (-(r + 1 : ℤ))
            ≤ phi ^ (r - 1 : ℕ) * phi ^ (-(r + 1 : ℤ)) :=
              mul_le_mul_of_nonneg_right ha (zpow_pos phi_pos _).le
          _ = phi ^ ((r - 1 : ℕ) : ℤ) * phi ^ (-(r + 1 : ℤ)) := by rw [zpow_natCast]
          _ = phi ^ (((r - 1 : ℕ) : ℤ) + -(r + 1 : ℤ)) := (zpow_add₀ hp _ _).symm
          _ = phi ^ (-2 : ℤ) := by congr 1; omega
      linarith [phi_inv_add_inv_sq]
    have hdiff_int : ((∑ i ∈ S, fibZ (i + 1) : ℕ) : ℤ) - ((a * fibZ (r + 1) : ℕ) : ℤ) = 0 := by
      have hlt : |(((∑ i ∈ S, fibZ (i + 1) : ℕ) : ℤ) - ((a * fibZ (r + 1) : ℕ) : ℤ) : ℝ)| < 1 := by
        push_cast; exact hdiff_real
      have hltZ : |((∑ i ∈ S, fibZ (i + 1) : ℕ) : ℤ) - ((a * fibZ (r + 1) : ℕ) : ℤ)| < 1 := by
        exact_mod_cast hlt
      rw [abs_lt] at hltZ
      omega
    omega
  refine ⟨hS'_zeck, hsum_eq, ?_⟩
  rw [sZ_eq_card_of_valid hS'_zeck hsum_eq, Finset.card_image_of_injective _ (fun _ _ h => by omega)]
  exact (sZ_eq_card_of_valid hS_zeck hS_sum).symm

/-- Stabilization threshold `dZ a = 2 * Nat.clog 2 (a + 3) + 4`. -/
def dZ (a : ℕ) : ℕ := 2 * Nat.clog 2 (a + 3) + 4

private lemma nat_le_phi_pow_dZ_sub (a : ℕ) : (a : ℝ) ≤ phi ^ (dZ a - 1 : ℕ) := by
  unfold dZ
  set c := Nat.clog 2 (a + 3)
  have h1 : a + 3 ≤ 2 ^ c := Nat.le_pow_clog (by decide) (a + 3)
  have h2 : (2 : ℝ) ^ c ≤ (phi ^ 2) ^ c :=
    pow_le_pow_left₀ (by norm_num) phi_sq_gt_two.le c
  have h3 : (phi ^ 2) ^ c = phi ^ (2 * c) := by rw [← pow_mul]
  have h4 : phi ^ (2 * c) ≤ phi ^ (2 * c + 4 - 1) :=
    pow_le_pow_right₀ phi_gt_one.le (by omega)
  have ha_le : (a : ℝ) ≤ (2 : ℝ) ^ c := by exact_mod_cast (show a ≤ 2 ^ c by omega)
  linarith

private lemma fibZ_ge_two_pow_half (m : ℕ) : 2 ^ m ≤ fibZ (2 * m + 1) := by
  induction m with
  | zero => decide
  | succ m ih =>
    have h1 : fibZ (2 * m + 3) = fibZ (2 * m + 2) + fibZ (2 * m + 1) := fibZ_rec (2 * m + 1)
    have h2 : fibZ (2 * m + 1) ≤ fibZ (2 * m + 2) := fibZ_mono (by omega)
    have h3 : 2 * (m + 1) + 1 = 2 * m + 3 := by omega
    rw [h3, pow_succ]; omega

/-- Stabilized Zeckendorf digit sum `g_Z(a) := s_Z(a * F_{dZ a + 1})`. -/
noncomputable def gZ (a : ℕ) : ℕ := sZ (a * fibZ (dZ a + 1))

theorem gZ_zero : gZ 0 = 0 := by
  unfold gZ; rw [zero_mul]
  exact sZ_eq_card_of_valid (S := ∅) ⟨by simp, by simp⟩ (by simp)

theorem gZ_one : gZ 1 = 1 := by
  unfold gZ; rw [one_mul]
  refine sZ_eq_card_of_valid (S := {dZ 1 + 1}) ?_ (by simp)
  exact ⟨fun i hi => by simp only [Finset.mem_singleton] at hi; omega,
    fun i hi hj => by simp only [Finset.mem_singleton] at hi hj; omega⟩

/-- **Paper: D12 §2.5, Lemma `lem:zeck_jump` (Part (i) — exact stabilization & growth bound)**:
For every `a : ℕ` and every `r > dZ a`:
1. `sZ (a * fibZ r) = gZ a` (independent of `r`);
2. Every Zeckendorf digit of `a * F_r` lies in `[r - dZ a, r + dZ a]`;
3. `gZ a ≤ dZ a + 1 = 2 * Nat.clog 2 (a + 3) + 5`. -/
theorem lem_zeck_jump_part1 (a : ℕ) :
    (∀ r, dZ a < r → sZ (a * fibZ r) = gZ a) ∧
    (∀ r, dZ a < r → ∀ i ∈ (zeck_exists (a * fibZ r)).choose, r - dZ a ≤ i ∧ i ≤ r + dZ a) ∧
    gZ a ≤ dZ a + 1 := by
  have hshift_all : ∀ k : ℕ,
      let r₀ := dZ a + 1
      let S₀ := (zeck_exists (a * fibZ r₀)).choose
      (zeck_exists (a * fibZ (r₀ + k))).choose = S₀.image (· + k) ∧
      sZ (a * fibZ (r₀ + k)) = gZ a := by
    intro k
    induction k with
    | zero =>
      dsimp only [gZ]
      simp
    | succ k ih =>
      dsimp only at ih ⊢
      have hr : 1 ≤ dZ a + 1 + k := by omega
      have ha : (a : ℝ) ≤ phi ^ (dZ a + 1 + k - 1 : ℕ) :=
        le_trans (nat_le_phi_pow_dZ_sub a) (pow_le_pow_right₀ phi_gt_one.le (by omega))
      have hstep := zeck_mul_fib_shift hr ha
      have hS_next : (zeck_exists (a * fibZ (dZ a + 1 + (k + 1)))).choose =
          (zeck_exists (a * fibZ (dZ a + 1 + k))).choose.image (· + 1) := by
        apply zeck_unique (zeck_exists _).choose_spec.1 hstep.1
        rw [(zeck_exists _).choose_spec.2, hstep.2.1, show dZ a + 1 + (k + 1) = dZ a + 1 + k + 1 by omega]
      rw [hS_next, ih.1, Finset.image_image]
      constructor
      · refine Finset.image_congr fun x _ => by simp only [Function.comp_apply]; omega
      · rw [show dZ a + 1 + (k + 1) = (dZ a + 1 + k) + 1 by omega, hstep.2.2, ih.2]
  -- Bound the support of S₀ = zeck(a * F_{dZ a + 1}): all digits lie in [1, 2 * dZ a + 1]
  have hS₀_upper : ∀ i ∈ (zeck_exists (a * fibZ (dZ a + 1))).choose, i ≤ 2 * dZ a + 1 := by
    intro i hi
    have hsum := (zeck_exists (a * fibZ (dZ a + 1))).choose_spec.2
    have hfi_le : fibZ i ≤ a * fibZ (dZ a + 1) := by
      rw [← hsum]
      exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi
    have hprod_lt : a * fibZ (dZ a + 1) < fibZ (2 * dZ a + 2) := by
      have ha_lt : a < fibZ (dZ a) := by
        have h1 : a + 3 ≤ 2 ^ Nat.clog 2 (a + 3) := Nat.le_pow_clog (by decide) (a + 3)
        have h2 : 2 ^ Nat.clog 2 (a + 3) ≤ fibZ (2 * Nat.clog 2 (a + 3) + 1) :=
          fibZ_ge_two_pow_half _
        have h3 : fibZ (2 * Nat.clog 2 (a + 3) + 1) ≤ fibZ (dZ a) :=
          fibZ_mono (by unfold dZ; omega)
        omega
      -- Use fibZ p * fibZ q < fibZ (p + q) for p ≥ 2, q ≥ 2
      have hfib_mul : ∀ p q : ℕ, 1 ≤ p → 1 ≤ q → fibZ p * fibZ q ≤ fibZ (p + q) := by
        intro p
        induction p using Nat.strong_induction_on with
        | ind p ihp =>
          intro q hp hq
          match p with
          | 0 => omega
          | 1 => rw [show fibZ 1 = 1 from rfl, one_mul]; exact fibZ_mono (by omega)
          | 2 =>
            have h2 : fibZ 2 = 2 := rfl
            rw [h2]
            have hrec : fibZ (q + 2) = fibZ (q + 1) + fibZ q := fibZ_rec q
            have hle : fibZ q ≤ fibZ (q + 1) := fibZ_mono (by omega)
            rw [show 2 + q = q + 2 by omega, hrec]; omega
          | m + 3 =>
            have hrec : fibZ (m + 3) = fibZ (m + 2) + fibZ (m + 1) := fibZ_rec (m + 1)
            have h1 := ihp (m + 2) (by omega) q (by omega) hq
            have h2 := ihp (m + 1) (by omega) q (by omega) hq
            have hrec2 : fibZ (m + 3 + q) = fibZ (m + 2 + q) + fibZ (m + 1 + q) := by
              rw [show m + 3 + q = (m + 1 + q) + 2 by omega,
                  show m + 2 + q = (m + 1 + q) + 1 by omega]
              exact fibZ_rec (m + 1 + q)
            rw [hrec, add_mul, hrec2]; omega
      have hmul_le : fibZ (dZ a) * fibZ (dZ a + 1) ≤ fibZ (2 * dZ a + 1) := by
        have := hfib_mul (dZ a) (dZ a + 1) (by unfold dZ; omega) (by omega)
        rwa [show dZ a + (dZ a + 1) = 2 * dZ a + 1 by omega] at this
      have hlt_step : fibZ (2 * dZ a + 1) < fibZ (2 * dZ a + 2) := by
        have hrec := fibZ_rec (2 * dZ a)
        have hpos : 0 < fibZ (2 * dZ a) := by
          have := fibZ_mono (i := 1) (j := 2 * dZ a) (by unfold dZ; omega)
          change 1 ≤ fibZ (2 * dZ a) at this; omega
        omega
      have hmul_lt : a * fibZ (dZ a + 1) < fibZ (dZ a) * fibZ (dZ a + 1) :=
        Nat.mul_lt_mul_of_pos_right ha_lt (by
          have := fibZ_mono (i := 1) (j := dZ a + 1) (by omega)
          change 1 ≤ fibZ (dZ a + 1) at this; omega)
      omega
    have hlt : fibZ i < fibZ (2 * dZ a + 2) := lt_of_le_of_lt hfi_le hprod_lt
    by_contra hgt
    push Not at hgt
    have := fibZ_mono (show 2 * dZ a + 2 ≤ i by omega)
    omega
  -- Also any IsZeckSupport S ⊆ [1, 2*dZ a + 1] has card ≤ dZ a + 1
  have hcard_le : gZ a ≤ dZ a + 1 := by
    unfold gZ sZ
    set S := (zeck_exists (a * fibZ (dZ a + 1))).choose
    have hS_zeck : IsZeckSupport S := (zeck_exists _).choose_spec.1
    have hpair : ∀ N : ℕ, ∀ T : Finset ℕ, IsZeckSupport T → (∀ i ∈ T, i ≤ 2 * N + 1) → T.card ≤ N + 1 := by
      intro N
      induction N with
      | zero =>
        intro T hT hle
        have hsub : T ⊆ {1} := fun i hi => by
          have h1 := hT.1 i hi; have h2 := hle i hi
          simp only [Finset.mem_singleton]; omega
        exact le_trans (Finset.card_le_card hsub) (by simp)
      | succ N ih =>
        intro T hT hle
        let T_lo := T.filter (· ≤ 2 * N + 1)
        let T_hi := T.filter (fun i => 2 * N + 2 ≤ i)
        have hT_lo_zeck : IsZeckSupport T_lo :=
          ⟨fun i hi => hT.1 i (Finset.mem_filter.1 hi).1,
           fun i hi h => hT.2 i (Finset.mem_filter.1 hi).1 (Finset.mem_filter.1 h).1⟩
        have hlo_card : T_lo.card ≤ N + 1 := ih T_lo hT_lo_zeck (fun i hi => (Finset.mem_filter.1 hi).2)
        have hhi_card : T_hi.card ≤ 1 := by
          rw [Finset.card_le_one]
          intro x hx y hy
          have hx1 := (Finset.mem_filter.1 hx).1; have hx2 := (Finset.mem_filter.1 hx).2
          have hy1 := (Finset.mem_filter.1 hy).1; have hy2 := (Finset.mem_filter.1 hy).2
          have hx3 := hle x hx1; have hy3 := hle y hy1
          have hna1 : x + 1 ∉ T := hT.2 x hx1
          have hna2 : y + 1 ∉ T := hT.2 y hy1
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact hna1 ((show x + 1 = y by omega) ▸ hy1)
          · exact hna2 ((show y + 1 = x by omega) ▸ hx1)
        have hunion : T ⊆ T_lo ∪ T_hi := fun i hi => by
          simp only [Finset.mem_union, Finset.mem_filter, T_lo, T_hi]
          by_cases h : i ≤ 2 * N + 1
          · exact Or.inl ⟨hi, h⟩
          · exact Or.inr ⟨hi, by omega⟩
        have := le_trans (Finset.card_le_card hunion) (Finset.card_union_le T_lo T_hi)
        omega
    exact hpair (dZ a) S hS_zeck hS₀_upper
  refine ⟨fun r hr => ?_, fun r hr i hi => ?_, hcard_le⟩
  · have h := (hshift_all (r - (dZ a + 1))).2
    rwa [show dZ a + 1 + (r - (dZ a + 1)) = r by omega] at h
  · have h := (hshift_all (r - (dZ a + 1))).1
    rw [show dZ a + 1 + (r - (dZ a + 1)) = r by omega] at h
    rw [h] at hi
    rcases Finset.mem_image.1 hi with ⟨i₀, hi₀, rfl⟩
    have h1 := (zeck_exists (a * fibZ (dZ a + 1))).choose_spec.1.1 i₀ hi₀
    have h2 := hS₀_upper i₀ hi₀
    omega

/-! ## Section 3: Part (ii) — Non-vanishing `k`-th Forward Difference for ALL `k ≥ 1` -/

private lemma gZ_le_linear (a : ℕ) : gZ a ≤ 2 * Nat.clog 2 (a + 3) + 5 :=
  (lem_zeck_jump_part1 a).2.2

private lemma clog2_le_of_le (n : ℕ) : Nat.clog 2 (n + 3) ≤ n + 2 := by
  rw [Nat.clog_le_iff_le_pow (by decide)]
  induction n with
  | zero => decide
  | succ m ih => rw [pow_succ]; omega

private lemma two_mul_add_two_le_two_pow_add_four (k : ℕ) : 2 * k + 2 ≤ 2 ^ (k + 4) := by
  induction k with
  | zero => decide
  | succ m ih => rw [show m + 1 + 4 = (m + 4) + 1 by omega, pow_succ]; omega

/-- **Paper: D12 §2.5, Lemma `lem:zeck_jump` (Part (ii) for ALL `k ≥ 1`)**:
For every integer `k ≥ 1`, with `M_k := 2^(k + 4) * k!`, there exist
`0 ≤ a₁ < a₂ ≤ M_k - k` such that
`fwdDiff k (fun a => (gZ a : ℤ)) a₂ - fwdDiff k (fun a => (gZ a : ℤ)) a₁ ≠ 0`. -/
theorem lem_zeck_jump_part2_all_k {k : ℕ} (hk : 1 ≤ k) :
    let M_k := 2 ^ (k + 4) * Nat.factorial k
    ∃ a₁ a₂ : ℕ, a₁ < a₂ ∧ a₂ + k ≤ M_k ∧
      D12GowersElem.fwdDiff k (fun a => (gZ a : ℤ)) a₂ -
      D12GowersElem.fwdDiff k (fun a => (gZ a : ℤ)) a₁ ≠ 0 := by
  dsimp only
  set M := 2 ^ (k + 4) * Nat.factorial k
  set F : ℕ → ℤ := fun a => (gZ a : ℤ)
  have hM_ge : 32 ≤ M := by
    have h1 : 2 ^ 5 ≤ 2 ^ (k + 4) := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : 1 ≤ Nat.factorial k := Nat.factorial_pos k
    have h3 : 2 ^ 5 * 1 ≤ M := Nat.mul_le_mul h1 h2
    omega
  have h2k_le_M : 2 * k + 2 ≤ M :=
    le_trans (two_mul_add_two_le_two_pow_add_four k) (Nat.le_mul_of_pos_right _ (Nat.factorial_pos k))
  by_contra hnone
  push Not at hnone
  have hconst : ∀ a, a + k ≤ M → D12GowersElem.fwdDiff k F a = D12GowersElem.fwdDiff k F 0 := by
    intro a ha
    by_cases ha0 : a = 0
    · subst ha0; rfl
    · have := hnone 0 a (by omega) ha; omega
  -- Hence fwdDiff (k + 1) F a = 0 for all a + (k + 1) ≤ M
  have hdiff_zero : ∀ a, a + (k + 1) ≤ M → D12GowersElem.fwdDiff (k + 1) F a = 0 := by
    intro a ha
    change D12GowersElem.fwdDiff k F (a + 1) - D12GowersElem.fwdDiff k F a = 0
    rw [hconst (a + 1) (by omega), hconst a (by omega), sub_self]
  -- By Newton's forward difference expansion, for all n ≤ M, F n = ∑_{j ≤ k} c_j * C(n, j)
  set c : ℕ → ℤ := fun j => D12GowersElem.fwdDiff j F 0
  have hnewton : ∀ n ≤ M, F n = ∑ j ∈ Finset.range (k + 1), c j * (Nat.choose n j : ℤ) := by
    intro n hn
    have hexp : F n = ∑ j ∈ Finset.range (n + 1), c j * (Nat.choose n j : ℤ) := by
      rw [newton_fwdDiff_expansion F n]
      refine Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [hexp]
    by_cases hnk : n ≤ k
    · refine Finset.sum_subset (Finset.range_mono (by omega)) fun j hj hnot => ?_
      simp only [Finset.mem_range, not_lt] at hnot
      rw [Nat.choose_eq_zero_of_lt (by omega), Int.ofNat_zero, mul_zero]
    · symm
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun j hj hnot => ?_
      simp only [Finset.mem_range, not_lt] at hnot
      have hj0 : c j = 0 := by
        dsimp [c]
        have hjn : j < n + 1 := Finset.mem_range.1 hj
        exact fwdDiff_eq_zero_of_higher (F := F) (N := M) (r := k + 1) hdiff_zero j (by omega) 0 (by omega)
      rw [hj0, zero_mul]
  -- c 0 = 0 and c 1 = 1
  have hc0 : c 0 = 0 := by
    dsimp [c, F, D12GowersElem.fwdDiff]; exact_mod_cast gZ_zero
  have hc1 : c 1 = 1 := by
    dsimp [c, F, D12GowersElem.fwdDiff]; rw [gZ_one, gZ_zero]; norm_num
  -- Let d be the largest index in {1, ..., k} with c d ≠ 0
  have hex_d : ((Finset.range (k + 1)).filter (fun j => c j ≠ 0)).Nonempty :=
    ⟨1, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), by omega⟩⟩
  let d := ((Finset.range (k + 1)).filter (fun j => c j ≠ 0)).max' hex_d
  have hd_mem := Finset.max'_mem _ hex_d
  have hd_le_k : d ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_filter.1 hd_mem).1)
  have hcd_ne : c d ≠ 0 := (Finset.mem_filter.1 hd_mem).2
  have hd_ge_1 : 1 ≤ d := by
    have h1_mem : 1 ∈ (Finset.range (k + 1)).filter (fun j => c j ≠ 0) :=
      Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), by omega⟩
    exact Finset.le_max' _ 1 h1_mem
  have hc_above : ∀ j ∈ Finset.range (k + 1), d < j → c j = 0 := by
    intro j hj hgt
    by_contra hne
    have hjm : j ∈ (Finset.range (k + 1)).filter (fun j => c j ≠ 0) := Finset.mem_filter.2 ⟨hj, hne⟩
    have := Finset.le_max' _ j hjm
    omega
  -- Evaluate at n = M: F M = c d * C(M, d) + ∑_{j < d} c j * C(M, j)
  have hFM : F M = c d * (Nat.choose M d : ℤ) +
      ∑ j ∈ Finset.range d, c j * (Nat.choose M j : ℤ) := by
    rw [hnewton M (le_refl _)]
    have hsub : Finset.range (d + 1) ⊆ Finset.range (k + 1) := Finset.range_mono (by omega)
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_range_succ]; ring
    · intro j hj hnot
      simp only [Finset.mem_range, not_lt] at hnot
      rw [hc_above j hj (by omega), zero_mul]
  -- Pointwise bound |c j| ≤ 2^j * (2 * j + 9)
  have hcj_bound : ∀ j : ℕ, |c j| ≤ (2 ^ j * (2 * j + 9) : ℤ) := by
    intro j
    -- Prove by induction on j that |fwdDiff j F a| ≤ 2^j * (2 * (a + j) + 9)
    have hgen : ∀ m a : ℕ, |D12GowersElem.fwdDiff m F a| ≤ (2 ^ m * (2 * (a + m) + 9) : ℤ) := by
      intro m
      induction m with
      | zero =>
        intro a
        change |(gZ a : ℤ)| ≤ (2 ^ 0 * (2 * (a + 0) + 9) : ℤ)
        rw [abs_of_nonneg (Nat.cast_nonneg _)]
        have h1 := gZ_le_linear a
        have h2 := clog2_le_of_le a
        omega
      | succ m ihm =>
        intro a
        change |D12GowersElem.fwdDiff m F (a + 1) - D12GowersElem.fwdDiff m F a| ≤ _
        have h1 := ihm (a + 1)
        have h2 := ihm a
        have htri : |D12GowersElem.fwdDiff m F (a + 1) - D12GowersElem.fwdDiff m F a| ≤
            |D12GowersElem.fwdDiff m F (a + 1)| + |D12GowersElem.fwdDiff m F a| := abs_sub _ _
        have hpow : (2 : ℤ) ^ (m + 1) = 2 * (2 : ℤ) ^ m := by rw [pow_succ]; ring
        have h2m : (0 : ℤ) ≤ (2 : ℤ) ^ m := by positivity
        push_cast at h1 h2 ⊢
        nlinarith
    simpa [c] using hgen j 0
  -- Bound |F M| = gZ M:
  have hFM_upper : |F M| ≤ (2 * Nat.clog 2 (M + 3) + 5 : ℤ) := by
    dsimp [F]; rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast gZ_le_linear M
  -- Case split: d = 1 vs d ≥ 2
  by_cases hd1 : d = 1
  · rw [hd1, Finset.sum_range_one, hc0, zero_mul, add_zero, hc1, one_mul, Nat.choose_one_right] at hFM
    -- So gZ M = M, contradicting gZ M ≤ 2 * clog 2 (M + 3) + 5 < M (since M ≥ 32)
    have hM_le : M ≤ 2 * Nat.clog 2 (M + 3) + 5 := by
      have h1 := hFM_upper; rw [hFM] at h1
      rw [abs_of_nonneg (Nat.cast_nonneg _)] at h1
      exact_mod_cast h1
    have hclog_lt : 2 * Nat.clog 2 (M + 3) + 5 < M := by
      -- Since M ≥ 32, M + 3 ≤ 2 ^ ((M - 6) / 2)
      have hpow : M + 3 ≤ 2 ^ ((M - 6) / 2) := by
        have haux : ∀ t : ℕ, 13 ≤ t → 2 * t + 10 ≤ 2 ^ t := by
          intro t ht
          induction t with
          | zero => omega
          | succ m ih =>
            by_cases hm : m = 12
            · subst hm; decide
            · have := ih (by omega); rw [pow_succ]; omega
        have ht : 13 ≤ (M - 6) / 2 := by omega
        have := haux ((M - 6) / 2) ht
        omega
      have hclog_le : Nat.clog 2 (M + 3) ≤ (M - 6) / 2 :=
        (Nat.clog_le_iff_le_pow (by decide)).2 hpow
      omega
    omega
  · -- d ≥ 2: compare C(M, d) with ∑_{j < d} |c j| * C(M, j) + |F M|
    have hd2 : 2 ≤ d := by omega
    have hchoose_ratio : ∀ j < d, d * Nat.choose M j ≤ (M - d + 1) * Nat.choose M d → True := fun _ _ _ => trivial
    -- Key binomial step: for every j < d, (M - d + 1) * C(M, j) ≤ d * C(M, d) is FALSE;
    -- the TRUE direction is: (M - j) * C(M, j) = (j + 1) * C(M, j + 1),
    -- so C(M, j) * (M - d + 1) ≤ C(M, j + 1) * d ≤ ... ≤ C(M, d) * d!
    have hbin_step : ∀ j < d, (M - d + 1) * Nat.choose M j ≤ d * Nat.choose M d := by
      intro j hj
      -- First prove by downward induction from j to d - 1 that C(M, j) ≤ C(M, d - 1)
      have hmono : ∀ t, t + 1 ≤ d → Nat.choose M t ≤ Nat.choose M (t + 1) := by
        intro t ht
        have h3 : (M - t) * Nat.choose M t = (t + 1) * Nat.choose M (t + 1) := by
          have h := Nat.choose_succ_right_eq M t
          nlinarith
        have hMt : t + 1 ≤ M - t := by omega
        nlinarith
      have hle_prev : Nat.choose M j ≤ Nat.choose M (d - 1) := by
        have hmono_k : ∀ m, j + m ≤ d - 1 → Nat.choose M j ≤ Nat.choose M (j + m) := by
          intro m
          induction m with
          | zero => intro _; simp
          | succ m ih =>
            intro hjm
            exact le_trans (ih (by omega)) (hmono (j + m) (by omega))
        have heq : j + (d - 1 - j) = d - 1 := by omega
        rw [← heq]
        exact hmono_k (d - 1 - j) (by omega)
      have hlast : (M - (d - 1)) * Nat.choose M (d - 1) = d * Nat.choose M d := by
        have h := Nat.choose_succ_right_eq M (d - 1)
        rw [Nat.sub_add_cancel hd_ge_1] at h
        nlinarith
      have heq : M - d + 1 = M - (d - 1) := by
        have hsub : ∀ a b : ℕ, 1 ≤ b → b ≤ a → a - b + 1 = a - (b - 1) := by intros; omega
        exact hsub M d hd_ge_1 (by omega)
      rw [heq, ← hlast]
      exact Nat.mul_le_mul_left _ hle_prev
    -- Multiply |c_d| * C(M, d) ≥ C(M, d) by (M - d + 1)
    have hlow : (Nat.choose M d : ℤ) ≤ |c d * (Nat.choose M d : ℤ)| := by
      rw [abs_mul, abs_of_nonneg (a := (Nat.choose M d : ℤ)) (Nat.cast_nonneg _)]
      have hcd1 : (1 : ℤ) ≤ |c d| := Int.one_le_abs hcd_ne
      nlinarith
    have htri_M : |c d * (Nat.choose M d : ℤ)| ≤ |F M| + ∑ j ∈ Finset.range d, |c j| * (Nat.choose M j : ℤ) := by
      have heq : c d * (Nat.choose M d : ℤ) = F M - ∑ j ∈ Finset.range d, c j * (Nat.choose M j : ℤ) := by
        linarith
      rw [heq]
      calc |F M - ∑ j ∈ Finset.range d, c j * (Nat.choose M j : ℤ)|
          ≤ |F M| + |∑ j ∈ Finset.range d, c j * (Nat.choose M j : ℤ)| := abs_sub _ _
        _ ≤ |F M| + ∑ j ∈ Finset.range d, |c j * (Nat.choose M j : ℤ)| := by
            gcongr; exact Finset.abs_sum_le_sum_abs _ _
        _ = |F M| + ∑ j ∈ Finset.range d, |c j| * (Nat.choose M j : ℤ) := by
            congr 1; refine Finset.sum_congr rfl fun j _ => ?_
            rw [abs_mul, abs_of_nonneg (a := (Nat.choose M j : ℤ)) (Nat.cast_nonneg _)]
    -- Bound ∑_{j < d} |c j| * (M - d + 1) * C(M, j) ≤ (∑_{j < d} 2^j * (2j + 9)) * d * C(M, d)
    have hsum_bound : (M - d + 1 : ℤ) * (∑ j ∈ Finset.range d, |c j| * (Nat.choose M j : ℤ)) ≤
        ((2 ^ d * (2 * d + 9) * d : ℕ) : ℤ) * (Nat.choose M d : ℤ) := by
      rw [Finset.mul_sum]
      calc ∑ j ∈ Finset.range d, (M - d + 1 : ℤ) * (|c j| * (Nat.choose M j : ℤ))
          ≤ ∑ j ∈ Finset.range d, ((2 ^ j * (2 * d + 9) : ℕ) : ℤ) * ((d : ℤ) * (Nat.choose M d : ℤ)) := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hjd : j < d := Finset.mem_range.1 hj
            have h1 : |c j| ≤ ((2 ^ j * (2 * d + 9) : ℕ) : ℤ) := by
              have := hcj_bound j; push_cast at this ⊢; nlinarith [pow_nonneg (by norm_num : (0 : ℤ) ≤ 2) j]
            have h2 : (M - d + 1 : ℤ) * (Nat.choose M j : ℤ) ≤ (d : ℤ) * (Nat.choose M d : ℤ) := by
              have := hbin_step j hjd
              have hcast : (M - d + 1 : ℤ) = ((M - d + 1 : ℕ) : ℤ) := by omega
              rw [hcast]; exact_mod_cast this
            have hrearr : (M - d + 1 : ℤ) * (|c j| * (Nat.choose M j : ℤ)) =
                |c j| * ((M - d + 1 : ℤ) * (Nat.choose M j : ℤ)) := by ring
            have hMd_nn : (0 : ℤ) ≤ (M - d + 1 : ℤ) := by omega
            rw [hrearr]
            exact mul_le_mul h1 h2 (mul_nonneg hMd_nn (Nat.cast_nonneg _)) (by positivity)
        _ = (∑ j ∈ Finset.range d, ((2 ^ j : ℕ) : ℤ)) * ((2 * d + 9 : ℕ) : ℤ) * (d : ℤ) * (Nat.choose M d : ℤ) := by
            rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => by push_cast; ring
        _ ≤ ((2 ^ d : ℕ) : ℤ) * ((2 * d + 9 : ℕ) : ℤ) * (d : ℤ) * (Nat.choose M d : ℤ) := by
            have hgeom : ∑ j ∈ Finset.range d, (2 ^ j : ℕ) ≤ 2 ^ d := by
              induction d with
              | zero => simp
              | succ m ih => rw [Finset.sum_range_succ, pow_succ]; omega
            have hgeomZ : ∑ j ∈ Finset.range d, ((2 ^ j : ℕ) : ℤ) ≤ ((2 ^ d : ℕ) : ℤ) := by exact_mod_cast hgeom
            gcongr
        _ = ((2 ^ d * (2 * d + 9) * d : ℕ) : ℤ) * (Nat.choose M d : ℤ) := by push_cast; ring
    -- Also show (M - d + 1) * |F M| < (M - d + 1) * C(M, d) / 4, in fact 2 * |F M| ≤ C(M, d)
    have hFM_half : 2 * |F M| < (Nat.choose M d : ℤ) := by
      have hC2 : M * (M - 1) / 2 ≤ Nat.choose M d := by
        have hC2_eq : Nat.choose M 2 = M * (M - 1) / 2 := Nat.choose_two_right M
        rw [← hC2_eq]
        -- C(M, 2) ≤ C(M, d) since 2 ≤ d ≤ k and 2 * k ≤ M
        have hmono2 : ∀ m, 2 + m ≤ k → Nat.choose M 2 ≤ Nat.choose M (2 + m) := by
          intro m
          induction m with
          | zero => intro _; simp
          | succ m ih =>
            intro hmk
            have hstep : Nat.choose M (2 + m) ≤ Nat.choose M (2 + m + 1) := by
              have h := Nat.choose_succ_right_eq M (2 + m)
              have hMt : 2 + m + 1 ≤ M - (2 + m) := by omega
              nlinarith
            exact le_trans (ih (by omega)) hstep
        have hd_eq : 2 + (d - 2) = d := by omega
        rw [← hd_eq]
        exact hmono2 (d - 2) (by omega)
      have hclog_le := clog2_le_of_le M
      have hFM_M : |F M| ≤ (2 * M + 9 : ℤ) := by
        have := hFM_upper; omega
      have hM_big : 2 * (2 * M + 9) < M * (M - 1) / 2 := by
        have hM2 : 128 ≤ M := by
          have h1 : 2 ^ 6 ≤ 2 ^ (k + 4) := Nat.pow_le_pow_right (by decide) (by omega)
          have h2 : 2 ≤ Nat.factorial k := by
            have := Nat.factorial_le (show 2 ≤ k by omega); simpa using this
          have h3 : 2 ^ 6 * 2 ≤ M := Nat.mul_le_mul h1 h2
          omega
        have hM1 : M - 1 + 1 = M := by omega
        have hmul : 4 * (2 * M + 9) + 2 ≤ M * (M - 1) := by nlinarith
        omega
      have hC2Z : ((M * (M - 1) / 2 : ℕ) : ℤ) ≤ (Nat.choose M d : ℤ) := by exact_mod_cast hC2
      omega
    -- For d = 2, we only have j = 0 (c_0 = 0) and j = 1 (c_1 = 1), so ∑_{j < 2} |c j| C(M, j) = M!
    by_cases hd2_eq : d = 2
    · rw [hd2_eq] at htri_M hlow
      have hsum2 : ∑ j ∈ Finset.range 2, |c j| * (Nat.choose M j : ℤ) = (M : ℤ) := by
        rw [Finset.sum_range_succ, Finset.sum_range_one, hc0, hc1]
        simp
      rw [hsum2] at htri_M
      have hC2 : Nat.choose M 2 = M * (M - 1) / 2 := Nat.choose_two_right M
      have hM2 : 128 ≤ M := by
        have h1 : 2 ^ 6 ≤ 2 ^ (k + 4) := Nat.pow_le_pow_right (by decide) (by omega)
        have h2 : 2 ≤ Nat.factorial k := by
          have := Nat.factorial_le (show 2 ≤ k by omega); simpa using this
        have h3 : 2 ^ 6 * 2 ≤ M := Nat.mul_le_mul h1 h2
        omega
      have hFM_M : |F M| ≤ (2 * M + 9 : ℤ) := by have := hFM_upper; have := clog2_le_of_le M; omega
      have hC2_nat : 3 * M + 10 < M * (M - 1) / 2 := by
        have hM1 : M - 1 + 1 = M := by omega
        have hmul : 2 * (3 * M + 10) + 2 ≤ M * (M - 1) := by nlinarith
        omega
      have hC2_big : (3 * M + 10 : ℤ) < (Nat.choose M 2 : ℤ) := by
        rw [hC2]; exact_mod_cast hC2_nat
      linarith
    · -- d ≥ 3: we have 2 * (2^d * (2*d + 9) * d) ≤ M - d + 1!
      have hd3 : 3 ≤ d := by omega
      have hfact_dom : 2 * (2 ^ d * (2 * d + 9) * d) ≤ M - d + 1 := by
        have hM_ge_d : 2 ^ (d + 4) * Nat.factorial d ≤ M :=
          Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega)) (Nat.factorial_le hd_le_k)
        have haux : ∀ n : ℕ, 3 ≤ n → 2 * (2 ^ n * (2 * n + 9) * n) + n ≤ 2 ^ (n + 4) * Nat.factorial n := by
          intro n hn
          induction n with
          | zero => omega
          | succ m ih =>
            by_cases hm : m = 2
            · subst hm; decide
            · have hm3 : 3 ≤ m := by omega
              have hprev := ih hm3
              have hstep : 4 * (2 ^ (m + 4) * Nat.factorial m) ≤ 2 ^ (m + 1 + 4) * Nat.factorial (m + 1) := by
                have hpow : 2 ^ (m + 1 + 4) = 2 * 2 ^ (m + 4) := by
                  rw [show m + 1 + 4 = (m + 4) + 1 by omega, pow_succ]; ring
                rw [hpow, Nat.factorial_succ]
                have hpos : 0 < 2 ^ (m + 4) * Nat.factorial m := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.factorial_pos m)
                nlinarith
              have h2m : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
              have hlhs : 2 * (2 ^ (m + 1) * (2 * (m + 1) + 9) * (m + 1)) + (m + 1) ≤
                  4 * (2 * (2 ^ m * (2 * m + 9) * m) + m) := by
                have hpoly : 4 * (2 * (m + 1) + 9) * (m + 1) + 1 ≤ 8 * (2 * m + 9) * m := by nlinarith
                have hmul := Nat.mul_le_mul_left (2 ^ m) hpoly
                have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ]; ring
                rw [hpow]
                nlinarith
              omega
        have := haux d hd3
        omega
      have hMd_pos : (0 : ℤ) < (M - d + 1 : ℤ) := by omega
      have hcomb : (M - d + 1 : ℤ) * (Nat.choose M d : ℤ) ≤
          (M - d + 1 : ℤ) * |F M| + (M - d + 1 : ℤ) * (∑ j ∈ Finset.range d, |c j| * (Nat.choose M j : ℤ)) := by
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (le_trans hlow htri_M) hMd_pos.le
      have h1 : 2 * ((M - d + 1 : ℤ) * |F M|) < (M - d + 1 : ℤ) * (Nat.choose M d : ℤ) := by
        have h1' := mul_lt_mul_of_pos_left hFM_half hMd_pos
        linarith
      have h2 : 2 * ((M - d + 1 : ℤ) * (∑ j ∈ Finset.range d, |c j| * (Nat.choose M j : ℤ))) ≤
          (M - d + 1 : ℤ) * (Nat.choose M d : ℤ) := by
        have hdomZ : (2 * ((2 ^ d * (2 * d + 9) * d : ℕ) : ℤ)) ≤ (M - d + 1 : ℤ) := by
          have hcast : (M - d + 1 : ℤ) = ((M - d + 1 : ℕ) : ℤ) := by omega
          rw [hcast]; exact_mod_cast hfact_dom
        have hC_nn : (0 : ℤ) ≤ (Nat.choose M d : ℤ) := Nat.cast_nonneg _
        have hmul := mul_le_mul_of_nonneg_right hdomZ hC_nn
        linarith
      linarith

/-- **Paper: D12 §2.5, WHOLE Lemma `lem:zeck_jump` (Parts (i), (ii) for all `k ≥ 1`, and `k ≤ 4`)**:
Combines Part (i) (`lem_zeck_jump_part1`), Part (ii) for every `k ≥ 1` (`lem_zeck_jump_part2_all_k`),
and the explicit small-`k` (`1 ≤ k ≤ 4`) alternating jump `= 1` (`zeck_alternating_jump_small`). -/
theorem lem_zeck_jump_whole :
    (∀ a r, dZ a < r → sZ (a * fibZ r) = gZ a ∧
      ∀ i ∈ (zeck_exists (a * fibZ r)).choose, r - dZ a ≤ i ∧ i ≤ r + dZ a) ∧
    (∀ k, 1 ≤ k → ∃ a₁ a₂ : ℕ, a₁ < a₂ ∧ a₂ + k ≤ 2 ^ (k + 4) * Nat.factorial k ∧
      D12GowersElem.fwdDiff k (fun a => (gZ a : ℤ)) a₂ -
      D12GowersElem.fwdDiff k (fun a => (gZ a : ℤ)) a₁ ≠ 0) ∧
    (∀ r k, 4 ≤ r → 1 ≤ k → k ≤ 4 →
      ∑ j ∈ Finset.range (k + 1), (-1 : ℤ) ^ j * (Nat.choose k j : ℤ) *
        ((sZ (fibZ (r + 1) + j * fibZ r) : ℤ) - (sZ (j * fibZ r) : ℤ)) = 1) := by
  refine ⟨fun a r hr => ⟨(lem_zeck_jump_part1 a).1 r hr, (lem_zeck_jump_part1 a).2.1 r hr⟩,
    fun k hk => lem_zeck_jump_part2_all_k hk,
    fun r k hr hk1 hk4 => zeck_alternating_jump_small hr hk1 hk4⟩

#print axioms fibZ_succ_sub_phi_mul
#print axioms zeck_tail_sum_lt
#print axioms zeck_mul_fib_shift
#print axioms lem_zeck_jump_part1
#print axioms lem_zeck_jump_part2_all_k
#print axioms lem_zeck_jump_whole

end DigitSums.D12ZeckJumpWhole
