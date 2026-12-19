import Mathlib
import DigitSums.H1A.Spec
import DigitSums.H1A.PrefixBridge
import DigitSums.H1A.ThmMainV43
import DigitSums.H1A.ThmMainParts
/-!
# `thm:signed` interval clause from its odd part (`SignedLetterParity`)

For `ν ∈ {μ, λ}` the interval clause of `Spec.thm_signed` (= v4.3 `thm:main`(iii), first clause)
follows from the same bound restricted to odd `m` (`oddInterval ν`):
* `μ(2k) = -μ(k) 1_{k odd}`, so the even part of a `μ`-sum is minus an odd `μ`-sum over
  `[⌈L/2⌉, ⌈U/2⌉)` with the phase `P ∘ sh`, `sh` the bit shift `x ↦ 2x` on `F₂ⁿ` (additive, so
  `P ∘ sh` has degree `≤ d`);
* `λ(2k) = -λ(k)`, iterated at most `n + 1` times; the factor `n + 1` is absorbed into the
  computable envelope.
-/

namespace SignedLetter

open Finset DigitSums.H1A.Spec
open scoped BigOperators Classical

noncomputable section

/-- The odd part of the interval clause for one weight `ν`, constants coded by `k`. -/
def oddIntervalAt (ν : ℕ → ℝ) (k : ℕ → ℕ) : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ n : ℕ, 1 ≤ n → ∀ P : Phase n, degreeLE d P → ∀ L U : ℕ, 1 ≤ L → U ≤ 2 ^ n →
    ((2 : ℝ) ^ n)⁻¹ * ‖∑ m ∈ (Ico L U).filter (fun m => m % 2 = 1), ((ν m : ℝ) : ℂ) * phaseAt P m‖ ≤
      envZ (k d) n

def oddInterval (ν : ℕ → ℝ) : Prop := ∃ k : ℕ → ℕ, Computable k ∧ oddIntervalAt ν k

/-! ## The bit shift -/

/-- `sh x` = the word of `2·[x]` (truncated to `n` bits). -/
def sh {n : ℕ} (x : Word n) : Word n := fun i => if i.val = 0 then 0 else x ⟨i.val - 1, by omega⟩

lemma sh_add {n : ℕ} (x y : Word n) : sh (x + y) = sh x + sh y := by
  funext i; simp only [sh, Pi.add_apply]; split_ifs <;> simp

lemma bits_two_mul (n k : ℕ) : bits n (2 * k) = sh (bits n k) := by
  funext i
  simp only [bits, sh]
  by_cases hi : i.val = 0
  · rw [ite_eq_left hi]
    rw [hi, Nat.testBit_eq_decide_div_mod_eq]
    simp
  · rw [ite_eq_right hi]
    have e : i.val = (i.val - 1) + 1 := by omega
    have : (2 * k).testBit i.val = k.testBit (i.val - 1) := by
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
      conv_lhs => rw [e, pow_succ']
      rw [Nat.mul_div_mul_left _ _ (by norm_num : 0 < 2)]
    rw [this]

lemma degreeLE_comp_add (j : ℕ) : ∀ {n : ℕ} (P : Phase n) (T : Word n → Word n),
    (∀ x y, T (x + y) = T x + T y) → degreeLE j P → degreeLE j (fun x => P (T x)) := by
  induction j with
  | zero => intro n P T _ hP x y; exact hP _ _
  | succ j ih =>
    intro n P T hT hP h
    have e : (fun x => P (T (x + h)) - P (T x)) = fun x => (fun y => P (y + T h) - P y) (T x) := by
      funext x; rw [hT]
    rw [e]
    exact ih _ T hT (hP (T h))

lemma phaseAt_two_mul {n : ℕ} (P : Phase n) (k : ℕ) :
    phaseAt P (2 * k) = phaseAt (fun x => P (sh x)) k := by
  unfold phaseAt phaseVal; rw [bits_two_mul]

/-! ## Arithmetic of `μ`, `λ` at even arguments -/

lemma mob_two_mul (k : ℕ) : weightMob (2 * k) = if k % 2 = 1 then -weightMob k else 0 := by
  unfold weightMob
  split_ifs with hk
  · have hc : Nat.Coprime 2 k := by
      rw [Nat.coprime_two_left]; exact Nat.odd_iff.mpr hk
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hc,
      ArithmeticFunction.moebius_apply_prime Nat.prime_two]
    push_cast; ring
  · obtain ⟨k', rfl⟩ : 2 ∣ k := by omega
    have : ¬ Squarefree (2 * (2 * k')) := by
      intro hsq
      have := hsq 2 ⟨k', by ring⟩
      exact absurd (Nat.isUnit_iff.mp this) (by norm_num)
    rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree this]; simp

lemma liou_two_mul {k : ℕ} (hk : 1 ≤ k) : weightLiouville (2 * k) = -weightLiouville k := by
  unfold weightLiouville
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  have hp := Nat.perm_primeFactorsList_mul (a := 2) (b := k) (by norm_num) (by omega)
  rw [hp.length_eq, List.length_append, Nat.primeFactorsList_prime Nat.prime_two]
  simp [pow_succ]; ring

/-! ## Splitting off the even part -/

lemma sum_even_part (ν : ℕ → ℝ) {n : ℕ} (P : Phase n) (L U : ℕ) :
    ∑ m ∈ (Ico L U).filter (fun m => ¬ m % 2 = 1), ((ν m : ℝ) : ℂ) * phaseAt P m =
      ∑ k ∈ Ico ((L + 1) / 2) ((U + 1) / 2), ((ν (2 * k) : ℝ) : ℂ) * phaseAt (fun x => P (sh x)) k := by
  have himg : (Ico L U).filter (fun m => ¬ m % 2 = 1) =
      (Ico ((L + 1) / 2) ((U + 1) / 2)).image (fun k => 2 * k) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_image]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨m / 2, ⟨by omega, by omega⟩, by omega⟩
    · rintro ⟨k, ⟨h1, h2⟩, rfl⟩
      exact ⟨⟨by omega, by omega⟩, by omega⟩
  rw [himg, Finset.sum_image (fun a _ b _ h => by omega)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [phaseAt_two_mul]

lemma sum_split_parity (ν : ℕ → ℝ) {n : ℕ} (P : Phase n) (L U : ℕ) :
    ∑ m ∈ Ico L U, ((ν m : ℝ) : ℂ) * phaseAt P m =
      ∑ m ∈ (Ico L U).filter (fun m => m % 2 = 1), ((ν m : ℝ) : ℂ) * phaseAt P m +
      ∑ k ∈ Ico ((L + 1) / 2) ((U + 1) / 2), ((ν (2 * k) : ℝ) : ℂ) * phaseAt (fun x => P (sh x)) k := by
  rw [← sum_even_part, Finset.sum_filter_add_sum_filter_not]

/-! ## Absorbing the factor `n + 1` -/

lemma envZ_mono {K K' : ℕ} (h : K ≤ K') (n : ℕ) (hn : 1 ≤ n) : envZ K n ≤ envZ K' n := by
  unfold envZ
  have hZ := ThmMainV43.Z_nonneg hn
  have h1 : (K : ℝ) + 1 ≤ (K' : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right h 1
  apply mul_le_mul h1 _ (Real.exp_pos _).le (by positivity)
  apply Real.exp_le_exp.mpr
  have := div_le_div_of_nonneg_left hZ (by positivity) h1
  linarith

/-- There is a constant `c₁` with `(n+1) envZ K n ≤ envZ (c₁ (K+1)^9 + 2K + 1) n`. -/
lemma absorb_n : ∃ c₁ : ℕ, ∀ K n : ℕ, 1 ≤ n →
    ((n : ℝ) + 1) * envZ K n ≤ envZ (c₁ * (K + 1) ^ 9 + 2 * K + 1) n := by
  obtain ⟨Kb, hKb, hb⟩ := D40Bridge.scale_lower (β := 1 / 8) (by norm_num)
  set c₁ : ℕ := ⌈2 * (Nat.factorial 8 : ℝ) * (2 * Kb) ^ 8⌉₊ with hc₁
  refine ⟨c₁, fun K n hn => ?_⟩
  set A : ℝ := (K : ℝ) + 1 with hA
  have hA1 : 1 ≤ A := by rw [hA]; have : (0 : ℝ) ≤ K := Nat.cast_nonneg K; linarith
  set K' : ℕ := c₁ * (K + 1) ^ 9 + 2 * K + 1 with hK'
  have hK'A : 2 * A ≤ (K' : ℝ) + 1 := by
    rw [hK', hA]; push_cast; have : (0 : ℝ) ≤ c₁ * ((K : ℝ) + 1) ^ 9 := by positivity
    linarith
  have hZ := ThmMainV43.Z_nonneg hn
  -- `n + 1 ≤ 2 n ≤ 2·8!·(2 A Kb)^8 e^{Z/(2A)}`
  set a : ℝ := 1 / (2 * A * Kb) with ha
  have ha0 : 0 < a := by positivity
  set x : ℝ := (n : ℝ) ^ (1 / 8 : ℝ) with hx
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hx0 : 0 ≤ x := Real.rpow_nonneg hn0 _
  have hx8 : x ^ 8 = n := by
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul hn0]; norm_num
  have hax : a * x ≤ Z n / (2 * A) := by
    have := hb n hn
    rw [ha, div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hpow := ThmMainParts.pow_le_exp ha0 hx0 8
  rw [hx8] at hpow
  have hn1 : (n : ℝ) + 1 ≤ 2 * n := by have : (1 : ℝ) ≤ n := by exact_mod_cast hn
                                       linarith
  have hfa : (Nat.factorial 8 : ℝ) / a ^ 8 = (Nat.factorial 8 : ℝ) * (2 * Kb) ^ 8 * A ^ 8 := by
    rw [ha]; field_simp
  have hc : 2 * (Nat.factorial 8 : ℝ) * (2 * Kb) ^ 8 ≤ c₁ := Nat.le_ceil _
  have key : ((n : ℝ) + 1) * Real.exp (-(Z n / (2 * A))) ≤ (c₁ : ℝ) * A ^ 8 := by
    have e1 : Real.exp (a * x) * Real.exp (-(Z n / (2 * A))) ≤ 1 := by
      rw [← Real.exp_add]; exact Real.exp_le_one_iff.mpr (by linarith)
    calc ((n : ℝ) + 1) * Real.exp (-(Z n / (2 * A))) ≤ (2 * n) * Real.exp (-(Z n / (2 * A))) :=
          mul_le_mul_of_nonneg_right hn1 (Real.exp_pos _).le
      _ ≤ (2 * ((Nat.factorial 8 : ℝ) / a ^ 8 * Real.exp (a * x))) * Real.exp (-(Z n / (2 * A))) := by
          gcongr
      _ = 2 * ((Nat.factorial 8 : ℝ) / a ^ 8) * (Real.exp (a * x) * Real.exp (-(Z n / (2 * A)))) := by
          ring
      _ ≤ 2 * ((Nat.factorial 8 : ℝ) / a ^ 8) * 1 := by gcongr
      _ = 2 * (Nat.factorial 8 : ℝ) * (2 * Kb) ^ 8 * A ^ 8 := by rw [hfa]; ring
      _ ≤ (c₁ : ℝ) * A ^ 8 := by gcongr
  unfold envZ
  rw [← hA]
  have hexp : Real.exp (-(Z n / A)) ≤ Real.exp (-(Z n / (2 * A))) * Real.exp (-(Z n / ((K' : ℝ) + 1))) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h1 : Z n / ((K' : ℝ) + 1) ≤ Z n / (2 * A) :=
      div_le_div_of_nonneg_left hZ (by positivity) hK'A
    have h2 : Z n / A = Z n / (2 * A) + Z n / (2 * A) := by field_simp; ring
    linarith
  have hK'big : (c₁ : ℝ) * A ^ 9 ≤ (K' : ℝ) + 1 := by
    rw [hK', hA]; push_cast; linarith
  calc ((n : ℝ) + 1) * (A * Real.exp (-(Z n / A)))
      ≤ ((n : ℝ) + 1) * (A * (Real.exp (-(Z n / (2 * A))) * Real.exp (-(Z n / ((K' : ℝ) + 1))))) := by
        gcongr
    _ = A * (((n : ℝ) + 1) * Real.exp (-(Z n / (2 * A)))) * Real.exp (-(Z n / ((K' : ℝ) + 1))) := by ring
    _ ≤ A * ((c₁ : ℝ) * A ^ 8) * Real.exp (-(Z n / ((K' : ℝ) + 1))) := by gcongr
    _ = ((c₁ : ℝ) * A ^ 9) * Real.exp (-(Z n / ((K' : ℝ) + 1))) := by ring
    _ ≤ ((K' : ℝ) + 1) * Real.exp (-(Z n / ((K' : ℝ) + 1))) := by gcongr

/-! ## The reduction -/

lemma primrec_succ_pow (j : ℕ) : Primrec (fun K : ℕ => (K + 1) ^ j) := by
  induction j with
  | zero => simpa using (Primrec.const 1 : Primrec (fun _ : ℕ => 1))
  | succ j ih =>
    have : (fun K : ℕ => (K + 1) ^ (j + 1)) = fun K => (K + 1) ^ j * (K + 1) := by
      funext K; ring
    rw [this]; exact Primrec.nat_mul.comp ih Primrec.succ

lemma primrec_absorb (c : ℕ) : Primrec (fun K : ℕ => c * (K + 1) ^ 9 + 2 * K + 1) := by
  have h2 : Primrec (fun K : ℕ => c * (K + 1) ^ 9) :=
    Primrec.nat_mul.comp (Primrec.const c) (primrec_succ_pow 9)
  have h3 : Primrec (fun K : ℕ => 2 * K) := Primrec.nat_mul.comp (Primrec.const 2) Primrec.id
  exact Primrec.succ.comp (Primrec.nat_add.comp h2 h3)

/-- Full `λ`-sums from odd ones: `‖∑_{[L,U)} λ e(P)‖ ≤ (j+1) B` when `U ≤ 2^j`. -/
lemma liou_full_bound {n d : ℕ} (B : ℝ)
    (hodd : ∀ P : Phase n, degreeLE d P → ∀ L U : ℕ, 1 ≤ L → U ≤ 2 ^ n →
      ‖∑ m ∈ (Ico L U).filter (fun m => m % 2 = 1), ((weightLiouville m : ℝ) : ℂ) * phaseAt P m‖ ≤ B)
    (hB : 0 ≤ B) :
    ∀ j : ℕ, ∀ (P : Phase n), degreeLE d P → ∀ L U : ℕ, 1 ≤ L → U ≤ 2 ^ n → U ≤ 2 ^ j →
      ‖∑ m ∈ Ico L U, ((weightLiouville m : ℝ) : ℂ) * phaseAt P m‖ ≤ ((j : ℝ) + 1) * B := by
  intro j
  induction j with
  | zero =>
    intro P _ L U hL _ hU
    rw [Finset.Ico_eq_empty (by simp at hU; omega)]; simp; linarith
  | succ j ih =>
    intro P hP L U hL hUn hUj
    rw [sum_split_parity]
    have hrec : ∑ k ∈ Ico ((L + 1) / 2) ((U + 1) / 2),
          ((weightLiouville (2 * k) : ℝ) : ℂ) * phaseAt (fun x => P (sh x)) k =
        -∑ k ∈ Ico ((L + 1) / 2) ((U + 1) / 2),
          ((weightLiouville k : ℝ) : ℂ) * phaseAt (fun x => P (sh x)) k := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [liou_two_mul (by have := (Finset.mem_Ico.mp hk).1; omega)]; push_cast; ring
    rw [hrec]
    have hP' : degreeLE d (fun x => P (sh x)) := degreeLE_comp_add d P sh sh_add hP
    have h1 := hodd P hP L U hL hUn
    have h2 := ih (fun x => P (sh x)) hP' ((L + 1) / 2) ((U + 1) / 2) (by omega)
      (by have : (U + 1) / 2 ≤ U ∨ U = 0 := by omega
          rcases this with h | h
          · exact h.trans hUn
          · rw [h]; simp)
      (by rw [pow_succ] at hUj; omega)
    calc _ ≤ _ := norm_add_le _ _
      _ ≤ B + ((j : ℝ) + 1) * B := by rw [norm_neg]; exact add_le_add h1 h2
      _ = (((j + 1 : ℕ) : ℝ) + 1) * B := by push_cast; ring

/-- Full `μ`-sums from odd ones: `‖∑_{[L,U)} μ e(P)‖ ≤ 2 B`. -/
lemma mob_full_bound {n d : ℕ} (B : ℝ)
    (hodd : ∀ P : Phase n, degreeLE d P → ∀ L U : ℕ, 1 ≤ L → U ≤ 2 ^ n →
      ‖∑ m ∈ (Ico L U).filter (fun m => m % 2 = 1), ((weightMob m : ℝ) : ℂ) * phaseAt P m‖ ≤ B)
    (P : Phase n) (hP : degreeLE d P) (L U : ℕ) (hL : 1 ≤ L) (hUn : U ≤ 2 ^ n) :
    ‖∑ m ∈ Ico L U, ((weightMob m : ℝ) : ℂ) * phaseAt P m‖ ≤ 2 * B := by
  rw [sum_split_parity]
  have hrec : ∑ k ∈ Ico ((L + 1) / 2) ((U + 1) / 2),
        ((weightMob (2 * k) : ℝ) : ℂ) * phaseAt (fun x => P (sh x)) k =
      -∑ k ∈ (Ico ((L + 1) / 2) ((U + 1) / 2)).filter (fun k => k % 2 = 1),
        ((weightMob k : ℝ) : ℂ) * phaseAt (fun x => P (sh x)) k := by
    rw [Finset.sum_filter, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mob_two_mul]; split_ifs <;> push_cast <;> ring
  rw [hrec]
  have hP' : degreeLE d (fun x => P (sh x)) := degreeLE_comp_add d P sh sh_add hP
  have h1 := hodd P hP L U hL hUn
  have h2 := hodd (fun x => P (sh x)) hP' ((L + 1) / 2) ((U + 1) / 2) (by omega)
    (by have : (U + 1) / 2 ≤ U ∨ U = 0 := by omega
        rcases this with h | h
        · exact h.trans hUn
        · rw [h]; simp)
  calc _ ≤ _ := norm_add_le _ _
    _ ≤ B + B := by rw [norm_neg]; exact add_le_add h1 h2
    _ = 2 * B := by ring

/-- **The interval clause of `thm:signed` from its odd parts (`μ` and `λ`).** -/
theorem interval_of_odd (hμ : oddInterval weightMob) (hlam : oddInterval weightLiouville) :
    thm_signed_part_interval := by
  obtain ⟨kμ, hkμ, hμ'⟩ := hμ
  obtain ⟨klam, hklam, hlam'⟩ := hlam
  obtain ⟨c₁, habs⟩ := absorb_n
  set K0 : ℕ → ℕ := fun d => max (kμ d) (klam d) with hK0
  have hK0c : Computable K0 := ThmMainV43.computable_max.comp hkμ hklam
  refine ⟨fun d => c₁ * (K0 d + 1) ^ 9 + 2 * K0 d + 1, (primrec_absorb c₁).to_comp.comp hK0c, ?_⟩
  intro ν hν d hd n hn P hP L U hL hU
  have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  set B : ℝ := (2 : ℝ) ^ n * envZ (K0 d) n with hB
  have hB0 : 0 ≤ B := by unfold envZ at hB; rw [hB]; positivity
  have hfull : ‖∑ m ∈ Ico L U, ((ν m : ℝ) : ℂ) * phaseAt P m‖ ≤ ((n : ℝ) + 1) * B := by
    rcases hν with rfl | rfl
    · have hodd : ∀ Q : Phase n, degreeLE d Q → ∀ L U : ℕ, 1 ≤ L → U ≤ 2 ^ n →
          ‖∑ m ∈ (Ico L U).filter (fun m => m % 2 = 1), ((weightMob m : ℝ) : ℂ) * phaseAt Q m‖ ≤ B := by
        intro Q hQ L U hL hU
        have := hμ' d hd n hn Q hQ L U hL hU
        have hm : envZ (kμ d) n ≤ envZ (K0 d) n := envZ_mono (le_max_left _ _) n hn
        rw [hB, ← inv_mul_le_iff₀ h2n]; linarith
      refine (mob_full_bound B hodd P hP L U hL hU).trans ?_
      have : (2 : ℝ) ≤ (n : ℝ) + 1 := by have : (1 : ℝ) ≤ n := by exact_mod_cast hn
                                         linarith
      nlinarith
    · have hodd : ∀ Q : Phase n, degreeLE d Q → ∀ L U : ℕ, 1 ≤ L → U ≤ 2 ^ n →
          ‖∑ m ∈ (Ico L U).filter (fun m => m % 2 = 1), ((weightLiouville m : ℝ) : ℂ) * phaseAt Q m‖ ≤
            B := by
        intro Q hQ L U hL hU
        have := hlam' d hd n hn Q hQ L U hL hU
        have hm : envZ (klam d) n ≤ envZ (K0 d) n := envZ_mono (le_max_right _ _) n hn
        rw [hB, ← inv_mul_le_iff₀ h2n]; linarith
      exact liou_full_bound B hodd hB0 n P hP L U hL hU hU
  have := habs (K0 d) n hn
  calc ((2 : ℝ) ^ n)⁻¹ * ‖∑ m ∈ Ico L U, ((ν m : ℝ) : ℂ) * phaseAt P m‖
      ≤ ((2 : ℝ) ^ n)⁻¹ * (((n : ℝ) + 1) * B) := by gcongr
    _ = ((n : ℝ) + 1) * envZ (K0 d) n := by rw [hB]; field_simp
    _ ≤ _ := this

end

end SignedLetter

#print axioms SignedLetter.interval_of_odd
