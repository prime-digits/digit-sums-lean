import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# T1GVN (polynomials): from `z`-coordinates to integer Tao–Ziegler forms

Formal positions `Z ∈ ℤ[σ]` are realized at `z_a = r + W v_a` (variables of `z`-type) and
`h̃_a = W v_a` (the others). This file proves, for a fixed `Z`:

* `sigP` : the substituted polynomial `Z(r + W·, W·)`, with `eval v (sigP Z) = eval (realize v) Z`;
* `sigP_coeff` : every non-constant coefficient of `sigP Z` is divisible by `W`, and all
  coefficients are `≤ K (W + r + 1)^{N₀}` with `K, N₀` depending only on `Z`;
* `totalDegree_sigP_le` : `deg (sigP Z) ≤ deg Z`;
* `divW` and `quotP` : `Q = (sigP Z - c)/W` with `W Q(v) = Z(realize v) - Z(realize 0)`,
  `deg Q ≤ deg Z`, `|coeff Q| ≤ |coeff (sigP Z)|`;
* `abs_eval_le_l1` : `|Z(x)| ≤ ‖Z‖₁ B^{deg Z}` for `|x_a| ≤ B`, `B ≥ 1`;
* `quotP_nonconst` : if `Z` takes two values then so does `Q` (via `MvPolynomial.funext_set`
  on the grid `∏ (r + Wℤ or Wℤ)`).
-/

open Finset MvPolynomial

namespace H4P.HL.E.T1GVN

variable {σ : Type*}

/-! ## The substitution -/

theorem coeffAdd (p q : MvPolynomial σ ℤ) (s : σ →₀ ℕ) :
    (p + q).coeff s = p.coeff s + q.coeff s := by simp

theorem coeffSub (p q : MvPolynomial σ ℤ) (s : σ →₀ ℕ) :
    (p - q).coeff s = p.coeff s - q.coeff s := by simp

/-- `z_a ↦ r + W X_a` (if `isZ a`) or `h̃_a ↦ W X_a`. -/
noncomputable def rpoly (isZ : σ → Bool) (W r : ℕ) (a : σ) : MvPolynomial σ ℤ :=
  if isZ a then C (r : ℤ) + C (W : ℤ) * X a else C (W : ℤ) * X a

def realize (isZ : σ → Bool) (W r : ℕ) (v : σ → ℤ) : σ → ℤ :=
  fun a => if isZ a then (r : ℤ) + W * v a else W * v a

noncomputable def sigP (isZ : σ → Bool) (W r : ℕ) (Z : MvPolynomial σ ℤ) : MvPolynomial σ ℤ :=
  aeval (rpoly isZ W r) Z

theorem eval_aeval'' {τ : Type*} (g : σ → MvPolynomial τ ℤ) (x : τ → ℤ) (P : MvPolynomial σ ℤ) :
    eval x (aeval g P) = eval (fun i => eval x (g i)) P := by
  have := comp_aeval_apply g (aeval x : MvPolynomial τ ℤ →ₐ[ℤ] ℤ) P
  simpa [coe_aeval_eq_eval] using this

theorem eval_sigP (isZ : σ → Bool) (W r : ℕ) (Z : MvPolynomial σ ℤ) (v : σ → ℤ) :
    eval v (sigP isZ W r Z) = eval (realize isZ W r v) Z := by
  unfold sigP
  rw [eval_aeval'']
  refine congrArg (fun g => eval g Z) (funext fun a => ?_)
  unfold rpoly realize
  split_ifs <;> simp

theorem sigP_C (isZ : σ → Bool) (W r : ℕ) (a : ℤ) : sigP isZ W r (C a) = C a := by
  unfold sigP; simp

theorem sigP_add (isZ : σ → Bool) (W r : ℕ) (p q : MvPolynomial σ ℤ) :
    sigP isZ W r (p + q) = sigP isZ W r p + sigP isZ W r q := by
  unfold sigP; simp

theorem sigP_mul_X (isZ : σ → Bool) (W r : ℕ) (p : MvPolynomial σ ℤ) (a : σ) :
    sigP isZ W r (p * X a) = sigP isZ W r p * rpoly isZ W r a := by
  unfold sigP; simp

/-- **Coefficients of the substituted polynomial.** -/
theorem sigP_coeff (isZ : σ → Bool) (Z : MvPolynomial σ ℤ) :
    ∃ K : ℝ, ∃ N0 : ℕ, 0 ≤ K ∧ ∀ W r : ℕ,
      (∀ s, s ≠ 0 → (W : ℤ) ∣ (sigP isZ W r Z).coeff s) ∧
      ∀ s, |((sigP isZ W r Z).coeff s : ℝ)| ≤ K * ((W : ℝ) + r + 1) ^ N0 := by
  classical
  induction Z using MvPolynomial.induction_on with
  | C a =>
    refine ⟨|(a : ℝ)|, 0, abs_nonneg _, fun W r => ⟨fun s hs => ?_, fun s => ?_⟩⟩
    · rw [sigP_C, coeff_C, if_neg (Ne.symm hs)]; exact dvd_zero _
    · rw [sigP_C, coeff_C, pow_zero, mul_one]
      split_ifs <;> simp
  | add p q hp hq =>
    obtain ⟨K1, N1, hK1, h1⟩ := hp
    obtain ⟨K2, N2, hK2, h2⟩ := hq
    refine ⟨K1 + K2, max N1 N2, by positivity, fun W r => ⟨fun s hs => ?_, fun s => ?_⟩⟩
    · rw [sigP_add, coeffAdd]
      exact dvd_add ((h1 W r).1 s hs) ((h2 W r).1 s hs)
    · rw [sigP_add, coeffAdd]
      have hB : (1 : ℝ) ≤ (W : ℝ) + r + 1 := by
        have : (0 : ℝ) ≤ W := W.cast_nonneg; have : (0 : ℝ) ≤ r := r.cast_nonneg; linarith
      have e1 : ((W : ℝ) + r + 1) ^ N1 ≤ ((W : ℝ) + r + 1) ^ max N1 N2 :=
        pow_le_pow_right₀ hB (le_max_left _ _)
      have e2 : ((W : ℝ) + r + 1) ^ N2 ≤ ((W : ℝ) + r + 1) ^ max N1 N2 :=
        pow_le_pow_right₀ hB (le_max_right _ _)
      push_cast
      calc |((sigP isZ W r p).coeff s : ℝ) + (sigP isZ W r q).coeff s|
          ≤ |((sigP isZ W r p).coeff s : ℝ)| + |((sigP isZ W r q).coeff s : ℝ)| := abs_add_le _ _
        _ ≤ K1 * ((W : ℝ) + r + 1) ^ N1 + K2 * ((W : ℝ) + r + 1) ^ N2 :=
            add_le_add ((h1 W r).2 s) ((h2 W r).2 s)
        _ ≤ K1 * ((W : ℝ) + r + 1) ^ max N1 N2 + K2 * ((W : ℝ) + r + 1) ^ max N1 N2 := by
            gcongr
        _ = _ := by ring
  | mul_X p a hp =>
    obtain ⟨K, N0, hK, h⟩ := hp
    refine ⟨K, N0 + 1, hK, fun W r => ⟨fun s hs => ?_, fun s => ?_⟩⟩
    · rw [sigP_mul_X]
      unfold rpoly
      split_ifs
      · rw [mul_add, coeffAdd, mul_comm (sigP isZ W r p) (C _), coeff_C_mul,
          show sigP isZ W r p * (C (W : ℤ) * X a) = C (W : ℤ) * (sigP isZ W r p * X a) by ring,
          coeff_C_mul]
        exact dvd_add (dvd_mul_of_dvd_right ((h W r).1 s hs) _) (dvd_mul_right _ _)
      · rw [mul_comm, mul_assoc, coeff_C_mul]
        exact dvd_mul_right _ _
    · rw [sigP_mul_X]
      have hB0 : (0 : ℝ) ≤ W := W.cast_nonneg
      have hr0 : (0 : ℝ) ≤ r := r.cast_nonneg
      have hP : ∀ t, |((sigP isZ W r p).coeff t : ℝ)| ≤ K * ((W : ℝ) + r + 1) ^ N0 := (h W r).2
      have hPX : |(((sigP isZ W r p) * X a).coeff s : ℝ)| ≤ K * ((W : ℝ) + r + 1) ^ N0 := by
        rw [coeff_mul_X']
        split_ifs
        · exact hP _
        · simp only [Int.cast_zero, abs_zero]; positivity
      unfold rpoly
      split_ifs
      · rw [mul_add, coeffAdd, mul_comm (sigP isZ W r p) (C _), coeff_C_mul,
          show sigP isZ W r p * (C (W : ℤ) * X a) = C (W : ℤ) * (sigP isZ W r p * X a) by ring,
          coeff_C_mul]
        push_cast
        calc |(r : ℝ) * ((sigP isZ W r p).coeff s : ℝ) + (W : ℝ) * ((sigP isZ W r p * X a).coeff s : ℝ)|
            ≤ (r : ℝ) * |((sigP isZ W r p).coeff s : ℝ)| +
                (W : ℝ) * |((sigP isZ W r p * X a).coeff s : ℝ)| := by
              refine (abs_add_le _ _).trans ?_
              rw [abs_mul, abs_mul, abs_of_nonneg hr0, abs_of_nonneg hB0]
          _ ≤ (r : ℝ) * (K * ((W : ℝ) + r + 1) ^ N0) + (W : ℝ) * (K * ((W : ℝ) + r + 1) ^ N0) := by
              gcongr
              exact hP s
          _ ≤ K * ((W : ℝ) + r + 1) ^ (N0 + 1) := by
              rw [pow_succ]
              have : 0 ≤ K * ((W : ℝ) + r + 1) ^ N0 := by positivity
              nlinarith
      · rw [show sigP isZ W r p * (C (W : ℤ) * X a) = C (W : ℤ) * (sigP isZ W r p * X a) by ring,
          coeff_C_mul]
        push_cast
        rw [abs_mul, abs_of_nonneg hB0, pow_succ]
        have : 0 ≤ K * ((W : ℝ) + r + 1) ^ N0 := by positivity
        calc (W : ℝ) * |((sigP isZ W r p * X a).coeff s : ℝ)| ≤ (W : ℝ) * (K * ((W : ℝ) + r + 1) ^ N0) :=
              mul_le_mul_of_nonneg_left hPX hB0
          _ ≤ _ := by nlinarith

/-! ## Degree -/

theorem totalDegree_rpoly_le (isZ : σ → Bool) (W r : ℕ) (a : σ) :
    (rpoly isZ W r a).totalDegree ≤ 1 := by
  unfold rpoly
  split_ifs
  · refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · rw [totalDegree_C]; omega
    · refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add]
      exact (totalDegree_X _).le
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact (totalDegree_X _).le

theorem totalDegree_sigP_le (isZ : σ → Bool) (W r : ℕ) (Z : MvPolynomial σ ℤ) :
    (sigP isZ W r Z).totalDegree ≤ Z.totalDegree := by
  classical
  unfold sigP
  rw [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq]
  refine totalDegree_finsetSum_le fun s hs => ?_
  refine (totalDegree_mul _ _).trans ?_
  have hC : ((algebraMap ℤ (MvPolynomial σ ℤ)) (Z.coeff s)).totalDegree = 0 := by
    rw [MvPolynomial.algebraMap_eq]; exact totalDegree_C _
  rw [hC, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  calc ∑ i ∈ s.support, (rpoly isZ W r i ^ s i).totalDegree
      ≤ ∑ i ∈ s.support, s i := by
        refine sum_le_sum fun i _ => ?_
        refine (totalDegree_pow _ _).trans ?_
        have := totalDegree_rpoly_le isZ W r i
        nlinarith
    _ = s.sum (fun _ e => e) := by rw [Finsupp.sum]
    _ ≤ Z.totalDegree := le_totalDegree hs

/-! ## Exact division by `W` -/

/-- Coefficientwise division. -/
noncomputable def divW (W : ℤ) (P : MvPolynomial σ ℤ) : MvPolynomial σ ℤ :=
  ∑ s ∈ P.support, monomial s (P.coeff s / W)

theorem coeff_divW (W : ℤ) (P : MvPolynomial σ ℤ) (t : σ →₀ ℕ) :
    (divW W P).coeff t = P.coeff t / W := by
  classical
  unfold divW
  rw [coeff_sum]
  simp only [coeff_monomial]
  rw [sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, Int.zero_ediv]

/-- `Q = (sigP Z - c)/W`. -/
noncomputable def quotP (isZ : σ → Bool) (W r : ℕ) (Z : MvPolynomial σ ℤ) : MvPolynomial σ ℤ :=
  divW W (sigP isZ W r Z - C ((sigP isZ W r Z).coeff 0))

open Classical in
theorem coeff_quotP (isZ : σ → Bool) (W r : ℕ) (Z : MvPolynomial σ ℤ) (t : σ →₀ ℕ) :
    (quotP isZ W r Z).coeff t = if t = 0 then 0 else (sigP isZ W r Z).coeff t / W := by
  unfold quotP
  rw [coeff_divW, coeffSub, coeff_C]
  split_ifs with h1 h2 h2
  · subst h2; simp
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · simp

theorem C_mul_quotP (isZ : σ → Bool) (W r : ℕ) (Z : MvPolynomial σ ℤ)
    (hdiv : ∀ s, s ≠ 0 → (W : ℤ) ∣ (sigP isZ W r Z).coeff s) :
    C (W : ℤ) * quotP isZ W r Z = sigP isZ W r Z - C ((sigP isZ W r Z).coeff 0) := by
  classical
  ext t
  rw [coeff_C_mul, coeff_quotP, coeffSub, coeff_C]
  by_cases ht : t = 0
  · subst ht; simp
  · rw [if_neg ht, if_neg (Ne.symm ht), sub_zero]
    exact Int.mul_ediv_cancel' (hdiv t ht)

theorem eval_quotP (isZ : σ → Bool) (W r : ℕ) (Z : MvPolynomial σ ℤ)
    (hdiv : ∀ s, s ≠ 0 → (W : ℤ) ∣ (sigP isZ W r Z).coeff s) (v : σ → ℤ) :
    (W : ℤ) * eval v (quotP isZ W r Z) =
      eval (realize isZ W r v) Z - eval (realize isZ W r 0) Z := by
  have h := congrArg (eval v) (C_mul_quotP isZ W r Z hdiv)
  rw [eval_mul, eval_C, eval_sub, eval_C, eval_sigP] at h
  rw [h]
  congr 1
  rw [← constantCoeff_eq, ← eval_zero', eval_sigP]
  rfl

theorem totalDegree_quotP_le (isZ : σ → Bool) (W r : ℕ) (Z : MvPolynomial σ ℤ) :
    (quotP isZ W r Z).totalDegree ≤ Z.totalDegree := by
  refine le_trans (totalDegree_le_of_support_subset ?_) (totalDegree_sigP_le isZ W r Z)
  intro t ht
  rw [mem_support_iff, coeff_quotP] at ht
  rw [mem_support_iff]
  split_ifs at ht with h
  · exact absurd rfl ht
  · intro h0; rw [h0, Int.zero_ediv] at ht; exact ht rfl

theorem abs_coeff_quotP_le (isZ : σ → Bool) (W r : ℕ) (hW : 1 ≤ W) (Z : MvPolynomial σ ℤ)
    (t : σ →₀ ℕ) : |((quotP isZ W r Z).coeff t : ℝ)| ≤ |((sigP isZ W r Z).coeff t : ℝ)| := by
  rw [coeff_quotP]
  split_ifs
  · simp
  · rw [← Int.cast_abs, ← Int.cast_abs]
    exact_mod_cast (Int.abs_ediv_le_abs _ _)

/-! ## The `ℓ¹` evaluation bound -/

noncomputable def l1 (P : MvPolynomial σ ℤ) : ℝ := ∑ s ∈ P.support, |(P.coeff s : ℝ)|

theorem l1_nonneg (P : MvPolynomial σ ℤ) : 0 ≤ l1 P :=
  sum_nonneg fun _ _ => abs_nonneg _

theorem abs_eval_le_l1 (P : MvPolynomial σ ℤ) (x : σ → ℤ) (B : ℝ) (hB : 1 ≤ B)
    (hx : ∀ a, |(x a : ℝ)| ≤ B) : |(eval x P : ℝ)| ≤ l1 P * B ^ P.totalDegree := by
  rw [eval_eq]
  push_cast
  refine (abs_sum_le_sum_abs _ _).trans ?_
  unfold l1
  rw [sum_mul]
  refine sum_le_sum fun s hs => ?_
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [abs_prod]
  calc ∏ i ∈ s.support, |(x i : ℝ) ^ s i| ≤ ∏ i ∈ s.support, B ^ s i := by
        refine prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => ?_
        rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hx i) _
    _ = B ^ (s.sum fun _ e => e) := by rw [Finsupp.sum, prod_pow_eq_pow_sum]
    _ ≤ B ^ P.totalDegree := pow_le_pow_right₀ hB (le_totalDegree hs)

/-! ## Non-constancy on the grid -/

/-- If `Z` takes two values, so does its quotient `Q`. -/
theorem quotP_nonconst (isZ : σ → Bool) (W r : ℕ) (hW : 1 ≤ W) (Z : MvPolynomial σ ℤ)
    (hdiv : ∀ s, s ≠ 0 → (W : ℤ) ∣ (sigP isZ W r Z).coeff s)
    (hZ : ∃ a b : σ → ℤ, eval a Z ≠ eval b Z) :
    ∃ v v' : σ → ℤ, eval v (quotP isZ W r Z) ≠ eval v' (quotP isZ W r Z) := by
  by_contra hc
  push Not at hc
  obtain ⟨a, b, hab⟩ := hZ
  set c := eval (realize isZ W r 0) Z
  have hconst : ∀ v, eval (realize isZ W r v) Z = c := by
    intro v
    have h1 := eval_quotP isZ W r Z hdiv v
    have h0 := eval_quotP isZ W r Z hdiv 0
    rw [hc v 0] at h1
    have : eval (realize isZ W r 0) Z - eval (realize isZ W r 0) Z = 0 := sub_self _
    linarith
  set S : σ → Set ℤ := fun i => if isZ i then {t | ∃ u : ℤ, t = r + W * u} else {t | ∃ u : ℤ, t = W * u}
  have hW0 : (W : ℤ) ≠ 0 := by exact_mod_cast (show W ≠ 0 by omega)
  have hS : ∀ i, (S i).Infinite := by
    intro i
    have hinj : Function.Injective (fun u : ℤ => (W : ℤ) * u) := fun u u' h =>
      mul_left_cancel₀ hW0 h
    have hinj' : Function.Injective (fun u : ℤ => (r : ℤ) + W * u) := fun u u' h =>
      mul_left_cancel₀ hW0 (add_left_cancel h)
    simp only [S]
    split_ifs
    · have : Set.range (fun u : ℤ => (r : ℤ) + W * u) = {t | ∃ u : ℤ, t = r + W * u} := by
        ext t; simp [eq_comm]
      rw [← this]; exact Set.infinite_range_of_injective hinj'
    · have : Set.range (fun u : ℤ => (W : ℤ) * u) = {t | ∃ u : ℤ, t = W * u} := by
        ext t; simp [eq_comm]
      rw [← this]; exact Set.infinite_range_of_injective hinj
  have hZc : Z = C c := by
    refine funext_set S hS fun x hx => ?_
    rw [eval_C]
    have : ∀ i, ∃ u : ℤ, x i = (if isZ i then (r : ℤ) + W * u else W * u) := by
      intro i
      have := hx i (Set.mem_univ i)
      simp only [S] at this
      split_ifs at this with h
      · obtain ⟨u, hu⟩ := this; exact ⟨u, by rw [if_pos h]; exact hu⟩
      · obtain ⟨u, hu⟩ := this; exact ⟨u, by rw [if_neg h]; exact hu⟩
    choose u hu using this
    have hxr : x = realize isZ W r u := funext fun i => hu i
    rw [hxr, hconst]
  apply hab
  rw [hZc, eval_C, eval_C]

end H4P.HL.E.T1GVN
