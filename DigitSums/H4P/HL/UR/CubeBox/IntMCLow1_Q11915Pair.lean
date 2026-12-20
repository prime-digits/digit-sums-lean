/-
Q11915 (Stage 2): Unconditional Lean 4 infrastructure for `H4P.HL.UR.DC.CubePair`
(Paper 4, Section 4, `lem:dual-insert` / `CubePair`) and `b`-adic carry truncation /
step-`q` van der Corput differencing.

Self-contained against Mathlib; reproduces exact frozen definitions from
`DigitSums/H4P/HL/UR/DCFinal.lean` and `DCLocal.lean`.
-/
import Mathlib

set_option maxHeartbeats 1200000

open scoped BigOperators Classical
open Finset Polynomial

namespace IntMCLow1Q11915Pair

/-- Complex exponential `e(t) = exp(2π i t)`. Matches `H4P.SpecHL.e`. -/
noncomputable def e (t : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * t)

/-- Base-`b` digit sum on `ℕ`. -/
def sbNat (b n : ℕ) : ℕ := (Nat.digits b n).sum

/-- Base-`b` digit sum on `ℤ` (`0` for `n < 0`). Matches `H4P.SpecHL.sb`. -/
def sb (b : ℕ) (n : ℤ) : ℕ := sbNat b n.toNat

/-- Hamming weight `|ω|` of `ω : Fin r → Bool`. Matches `H4P.SpecHL.cubeWeight`. -/
def cubeWeight {r : ℕ} (ω : Fin r → Bool) : ℕ :=
  (Finset.univ.filter (fun i : Fin r => ω i = true)).card

/-- Optional conjugation `𝒞^k z`. Matches `H4P.SpecHL.conjPow`. -/
def conjPow (k : ℕ) (z : ℂ) : ℂ := if Even k then z else starRingEnd ℂ z

/-- Discrete Fejér weight on `ℤ`. Matches `H4P.HL.UR.fejerWeight`. -/
noncomputable def fejerWeight (J : ℕ) (s : ℤ) : ℝ :=
  if |s| < (J : ℤ) then ((J : ℝ) - (|s| : ℝ)) / (J : ℝ) ^ 2 else 0

/-- `r`-dimensional cube product on `ℤ`. Matches `H4P.HL.UR.cubeProdZ`. -/
noncomputable def cubeProdZ {r : ℕ} (A : ℤ → ℂ) (y : ℤ) (s : Fin r → ℤ) : ℂ :=
  ∏ ω : Fin r → Bool, conjPow (cubeWeight ω) (A (y + ∑ j : Fin r, if ω j then s j else 0))

/-- Window of `F : ℕ → ℂ` on `[a, a + Y)`, moved to `[0, Y)`. Matches `H4P.HL.UR.DC.win`. -/
noncomputable def win (F : ℕ → ℂ) (a Y : ℕ) (y : ℤ) : ℂ :=
  if 0 ≤ y ∧ y < (Y : ℤ) then F (a + y.toNat) else 0

/-- Fejér-weighted local `r`-cube average. Matches `H4P.HL.UR.DC.locCube`. -/
noncomputable def locCube (r : ℕ) (A : ℤ → ℂ) (Y J : ℕ) : ℝ :=
  ∑ s ∈ Fintype.piFinset (fun _ : Fin r => Ioo (-(J : ℤ)) J),
    (∏ j : Fin r, fejerWeight J (s j)) *
      ‖((Y : ℂ)⁻¹) * ∑ y ∈ Ico (0 : ℤ) Y, cubeProdZ A y s‖

/-- Pair-dilate digit phase. Matches `H4P.HL.UR.DC.psi2`. -/
noncomputable def psi2 (b : ℕ) (P : ℤ[X]) (γ : ℝ) (k₁ k₂ : ℕ) (R : ℝ[X]) (x : ℕ) : ℂ :=
  e (γ * (sb b (P.eval ((k₁ * x : ℕ) : ℤ)) : ℝ) - γ * (sb b (P.eval ((k₂ * x : ℕ) : ℤ)) : ℝ)
    + R.eval (x : ℝ))

/-- Truncated pair-dilate digit phase modulo `b^lam`. -/
noncomputable def psi2Trunc (b : ℕ) (P : ℤ[X]) (γ : ℝ) (k₁ k₂ : ℕ) (R : ℝ[X]) (lam : ℕ) (x : ℕ) : ℂ :=
  e (γ * (sbNat b ((P.eval ((k₁ * x : ℕ) : ℤ)).toNat % b ^ lam) : ℝ) -
    γ * (sbNat b ((P.eval ((k₂ * x : ℕ) : ℤ)).toNat % b ^ lam) : ℝ) + R.eval (x : ℝ))

/-- Pair-dilate cube box. Matches `H4P.HL.UR.DC.CubePair`. -/
def CubePair (b : ℕ) (P : ℤ[X]) (γ : ℝ) (r : ℕ) (u c₂ : ℝ) (D : ℕ) : Prop :=
  ∃ C₂ : ℝ, ∃ X₂ : ℕ, ∀ X : ℕ, X₂ ≤ X → ∀ K : ℕ, (X : ℝ) ^ u ≤ K → K ≤ X →
    ∀ a a' : ℕ → ℕ → ℕ, (∀ k₁ k₂, X ≤ a k₁ k₂ ∧ a' k₁ k₂ ≤ 2 * X) →
    ∀ R : ℕ → ℕ → ℝ[X], (∀ k₁ k₂, (R k₁ k₂).natDegree ≤ D) →
      ∃ J : ℕ → ℕ → ℕ, (∀ k₁ k₂, a k₁ k₂ < a' k₁ k₂ → 1 ≤ J k₁ k₂ ∧ J k₁ k₂ ≤ a' k₁ k₂ - a k₁ k₂) ∧
        ∑ k₁ ∈ Ico K (2 * K), ∑ k₂ ∈ Ico K (2 * K),
          ((a' k₁ k₂ - a k₁ k₂ : ℕ) : ℝ) ^ (2 ^ r) *
            locCube r (win (psi2 b P γ k₁ k₂ (R k₁ k₂)) (a k₁ k₂) (a' k₁ k₂ - a k₁ k₂))
              (a' k₁ k₂ - a k₁ k₂) (J k₁ k₂)
          ≤ C₂ * (K : ℝ) ^ 2 * ((X : ℝ) ^ (1 - c₂)) ^ (2 ^ r)

/-! ### Basic lemmas -/

lemma norm_e (t : ℝ) : ‖e t‖ = 1 := by
  unfold e
  have h : (2 * Real.pi * Complex.I * (t : ℂ)) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

lemma e_add (x y : ℝ) : e (x + y) = e x * e y := by
  unfold e
  rw [← Complex.exp_add]
  congr 1; push_cast; ring

lemma e_zero : e 0 = 1 := by
  unfold e; simp

lemma e_neg (x : ℝ) : e (-x) = starRingEnd ℂ (e x) := by
  unfold e
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
  ring

lemma conjPow_e (k : ℕ) (t : ℝ) : conjPow k (e t) = e (((-1 : ℝ) ^ k) * t) := by
  unfold conjPow
  split_ifs with hk
  · rw [hk.neg_one_pow, one_mul]
  · rw [(Nat.not_even_iff_odd.mp hk).neg_one_pow, neg_one_mul, e_neg]

lemma conjPow_mul (k : ℕ) (z w : ℂ) : conjPow k (z * w) = conjPow k z * conjPow k w := by
  unfold conjPow
  split_ifs
  · rfl
  · exact map_mul (starRingEnd ℂ) z w

lemma norm_conjPow (k : ℕ) (z : ℂ) : ‖conjPow k z‖ = ‖z‖ := by
  unfold conjPow
  split_ifs
  · rfl
  · exact Complex.norm_conj z

lemma sbNat_zero (b : ℕ) : sbNat b 0 = 0 := by simp [sbNat]

lemma sbNat_add_mul (b : ℕ) (hb : 2 ≤ b) (r q : ℕ) (hr : r < b) :
    sbNat b (r + b * q) = r + sbNat b q := by
  unfold sbNat
  by_cases hq : q = 0
  · subst hq
    simp only [mul_zero, add_zero, Nat.digits_zero, List.sum_nil]
    by_cases hr0 : r = 0
    · subst hr0; simp
    · rw [Nat.digits_of_lt b r hr0 hr]; simp
  · rw [Nat.digits_add b (by omega) r q hr (Or.inr hq)]
    simp

lemma sbNat_add_mul_pow (b : ℕ) (hb : 2 ≤ b) :
    ∀ (m r q : ℕ), r < b ^ m → sbNat b (r + b ^ m * q) = sbNat b r + sbNat b q := by
  intro m
  induction m with
  | zero =>
    intro r q hr
    have hr0 : r = 0 := by simp at hr; omega
    subst hr0; simp [sbNat_zero]
  | succ m ih =>
    intro r q hr
    have hb0 : 0 < b := by omega
    have hdiv : r / b < b ^ m := by
      rw [Nat.div_lt_iff_lt_mul hb0]
      rw [pow_succ] at hr; exact hr
    have hmod : r % b < b := Nat.mod_lt r hb0
    have hsplit : r + b ^ (m + 1) * q = r % b + b * (r / b + b ^ m * q) := by
      have h1 := Nat.mod_add_div r b
      rw [pow_succ']; linarith
    have hr_split : r = r % b + b * (r / b) := (Nat.mod_add_div r b).symm
    rw [hsplit, sbNat_add_mul b hb (r % b) (r / b + b ^ m * q) hmod, ih (r / b) q hdiv]
    conv_rhs => rw [hr_split, sbNat_add_mul b hb (r % b) (r / b) hmod]
    ring

lemma sbNat_mod_add_div (b : ℕ) (hb : 2 ≤ b) (lam n : ℕ) :
    sbNat b n = sbNat b (n % b ^ lam) + sbNat b (n / b ^ lam) := by
  have hpos : 0 < b ^ lam := pow_pos (by omega) lam
  conv_lhs => rw [← Nat.mod_add_div n (b ^ lam)]
  exact sbNat_add_mul_pow b hb lam (n % b ^ lam) (n / b ^ lam) (Nat.mod_lt n hpos)

/-- **Exact `b^lam`-shift low-digit cancellation**:
shifting any `n : ℕ` by `b ^ lam * t` leaves the low `lam` digits unchanged, so
`s_b(n + b^lam * t) - s_b(n) = s_b(⌊n / b^lam⌋ + t) - s_b(⌊n / b^lam⌋)`. -/
theorem sbNat_shift_low_digit_cancel (b : ℕ) (hb : 2 ≤ b) (lam n t : ℕ) :
    (sbNat b (n + b ^ lam * t) : ℤ) - (sbNat b n : ℤ) =
      (sbNat b (n / b ^ lam + t) : ℤ) - (sbNat b (n / b ^ lam) : ℤ) := by
  have hpos : 0 < b ^ lam := pow_pos (by omega) lam
  have hrew : n + b ^ lam * t = n % b ^ lam + b ^ lam * (n / b ^ lam + t) := by
    have := Nat.mod_add_div n (b ^ lam)
    linarith
  rw [hrew, sbNat_add_mul_pow b hb lam (n % b ^ lam) (n / b ^ lam + t) (Nat.mod_lt n hpos)]
  rw [sbNat_mod_add_div b hb lam n]
  push_cast; ring

lemma fejerWeight_nonneg (J : ℕ) (s : ℤ) : 0 ≤ fejerWeight J s := by
  unfold fejerWeight
  split_ifs with h
  · apply div_nonneg _ (sq_nonneg _)
    have hlt : (|s| : ℝ) < (J : ℝ) := by exact_mod_cast h
    linarith
  · exact le_refl 0

lemma sum_fejerWeight_eq_one (J : ℕ) (hJ : 1 ≤ J) :
    ∑ s ∈ Ioo (-(J : ℤ)) J, fejerWeight J s = 1 := by
  have hJ0 : (J : ℝ) ≠ 0 := by exact_mod_cast (by omega : J ≠ 0)
  have hsplit : Ioo (-(J : ℤ)) J = (Ico (0 : ℤ) J) ∪ (Ioo (-(J : ℤ)) 0) := by
    ext x; simp only [mem_Ioo, mem_union, mem_Ico]; omega
  have hdisj : Disjoint (Ico (0 : ℤ) J) (Ioo (-(J : ℤ)) 0) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [mem_Ico, mem_Ioo] at hx1 hx2; omega
  rw [hsplit, Finset.sum_union hdisj]
  have hpos : ∑ s ∈ Ico (0 : ℤ) J, fejerWeight J s =
      ∑ k ∈ range J, ((J : ℝ) - (k : ℝ)) / (J : ℝ) ^ 2 := by
    refine Finset.sum_nbij' (fun s => s.toNat) (fun k => (k : ℤ)) ?_ ?_ ?_ ?_ ?_
    · intro s hs; simp only [mem_Ico, mem_range] at hs ⊢; omega
    · intro k hk; simp only [mem_range, mem_Ico] at hk ⊢; omega
    · intro s hs; simp only [mem_Ico] at hs; omega
    · intro k _; simp
    · intro s hs
      simp only [mem_Ico] at hs
      unfold fejerWeight
      have hsR : (0 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs.1
      rw [ite_eq_left (by rw [abs_of_nonneg hs.1]; exact hs.2), abs_of_nonneg hsR]
      have : (s.toNat : ℝ) = (s : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hs.1
      rw [this]
  have hneg : ∑ s ∈ Ioo (-(J : ℤ)) 0, fejerWeight J s =
      ∑ k ∈ Ico 1 J, ((J : ℝ) - (k : ℝ)) / (J : ℝ) ^ 2 := by
    refine Finset.sum_nbij' (fun s => (-s).toNat) (fun k => -(k : ℤ)) ?_ ?_ ?_ ?_ ?_
    · intro s hs; simp only [mem_Ioo, mem_Ico] at hs ⊢; omega
    · intro k hk; simp only [mem_Ico, mem_Ioo] at hk ⊢; omega
    · intro s hs; simp only [mem_Ioo] at hs; omega
    · intro k _; simp
    · intro s hs
      simp only [mem_Ioo] at hs
      unfold fejerWeight
      have hsR : (s : ℝ) < 0 := by exact_mod_cast hs.2
      rw [ite_eq_left (by rw [abs_of_neg hs.2]; omega), abs_of_neg hsR]
      have : ((-s).toNat : ℝ) = -(s : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ -s)
      rw [this]
  rw [hpos, hneg]
  have hrange : range J = insert 0 (Ico 1 J) := by
    ext k; simp only [mem_range, mem_insert, mem_Ico]; omega
  rw [hrange, Finset.sum_insert (by simp), add_assoc, ← Finset.sum_add_distrib]
  have hsum_k : ∑ k ∈ Ico 1 J, (((J : ℝ) - (k : ℝ)) / (J : ℝ) ^ 2 + ((J : ℝ) - (k : ℝ)) / (J : ℝ) ^ 2) =
      ((J : ℝ) ^ 2 - (J : ℝ)) / (J : ℝ) ^ 2 := by
    have h1 : ∑ k ∈ Ico 1 J, (((J : ℝ) - (k : ℝ)) / (J : ℝ) ^ 2 + ((J : ℝ) - (k : ℝ)) / (J : ℝ) ^ 2) =
        (2 * ∑ k ∈ Ico 1 J, ((J : ℝ) - (k : ℝ))) / (J : ℝ) ^ 2 := by
      rw [Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [h1]
    congr 1
    have hsum_nat : 2 * ∑ k ∈ range J, k = J * (J - 1) := by
      have := Finset.sum_range_id_mul_two J; linarith
    have hsum_Ico : ∑ k ∈ Ico 1 J, (k : ℝ) = ∑ k ∈ range J, (k : ℝ) := by
      rw [hrange, Finset.sum_insert (by simp)]; simp
    rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, hsum_Ico]
    have hcast : 2 * ∑ k ∈ range J, (k : ℝ) = (J : ℝ) * ((J : ℝ) - 1) := by
      have h1' : ((2 * ∑ k ∈ range J, k : ℕ) : ℝ) = ((J * (J - 1) : ℕ) : ℝ) := by exact_mod_cast hsum_nat
      rw [Nat.cast_mul, Nat.cast_sum, Nat.cast_mul, Nat.cast_sub hJ] at h1'
      simpa using h1'
    have hJsub : ((J - 1 : ℕ) : ℝ) = (J : ℝ) - 1 := Nat.cast_sub hJ
    rw [hJsub]; linarith
  rw [hsum_k]
  field_simp [hJ0]
  ring

lemma locCube_nonneg (r Y J : ℕ) (A : ℤ → ℂ) : 0 ≤ locCube r A Y J := by
  unfold locCube
  refine Finset.sum_nonneg fun s _ => mul_nonneg ?_ (norm_nonneg _)
  exact Finset.prod_nonneg fun j _ => fejerWeight_nonneg J (s j)

lemma locCube_le_one (r Y J : ℕ) (hY : 1 ≤ Y) (hJ : 1 ≤ J) (A : ℤ → ℂ)
    (hA : ∀ y : ℤ, ‖A y‖ ≤ 1) :
    locCube r A Y J ≤ 1 := by
  unfold locCube
  have hYpos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hY
  have hterm : ∀ s ∈ Fintype.piFinset (fun _ : Fin r => Ioo (-(J : ℤ)) J),
      (∏ j : Fin r, fejerWeight J (s j)) * ‖((Y : ℂ)⁻¹) * ∑ y ∈ Ico (0 : ℤ) Y, cubeProdZ A y s‖ ≤
      ∏ j : Fin r, fejerWeight J (s j) := by
    intro s _
    have hW : 0 ≤ ∏ j : Fin r, fejerWeight J (s j) :=
      Finset.prod_nonneg fun j _ => fejerWeight_nonneg J (s j)
    have hnorm : ‖((Y : ℂ)⁻¹) * ∑ y ∈ Ico (0 : ℤ) Y, cubeProdZ A y s‖ ≤ 1 := by
      rw [norm_mul, norm_inv, Complex.norm_natCast]
      have hsum : ‖∑ y ∈ Ico (0 : ℤ) Y, cubeProdZ A y s‖ ≤ (Y : ℝ) := by
        refine (norm_sum_le _ _).trans ?_
        calc ∑ y ∈ Ico (0 : ℤ) Y, ‖cubeProdZ A y s‖
            ≤ ∑ _y ∈ Ico (0 : ℤ) Y, (1 : ℝ) := by
              refine Finset.sum_le_sum fun y _ => ?_
              unfold cubeProdZ
              rw [norm_prod]
              have hind : ∀ (T : Finset (Fin r → Bool)),
                  ∏ ω ∈ T, ‖conjPow (cubeWeight ω) (A (y + ∑ j : Fin r, if ω j then s j else 0))‖ ≤ 1 := fun T => by
                induction T using Finset.induction_on with
                | empty => simp
                | insert a T ha ih =>
                  rw [Finset.prod_insert ha]
                  have h1 : ‖conjPow (cubeWeight a) (A (y + ∑ j : Fin r, if a j then s j else 0))‖ ≤ 1 := by
                    rw [norm_conjPow]; exact hA _
                  calc _ ≤ 1 * 1 := mul_le_mul h1 ih (Finset.prod_nonneg fun _ _ => norm_nonneg _) zero_le_one
                    _ = 1 := one_mul 1
              exact hind Finset.univ
          _ = (Y : ℝ) := by simp
      calc (Y : ℝ)⁻¹ * ‖∑ y ∈ Ico (0 : ℤ) Y, cubeProdZ A y s‖
          ≤ (Y : ℝ)⁻¹ * (Y : ℝ) := mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = 1 := inv_mul_cancel₀ hYpos.ne'
    calc (∏ j : Fin r, fejerWeight J (s j)) * ‖((Y : ℂ)⁻¹) * ∑ y ∈ Ico (0 : ℤ) Y, cubeProdZ A y s‖
        ≤ (∏ j : Fin r, fejerWeight J (s j)) * 1 := mul_le_mul_of_nonneg_left hnorm hW
      _ = ∏ j : Fin r, fejerWeight J (s j) := mul_one _
  refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
  rw [← Finset.prod_univ_sum (t := fun _ : Fin r => Ioo (-(J : ℤ)) J) (f := fun _ s => fejerWeight J s)]
  simp_rw [sum_fejerWeight_eq_one J hJ]
  simp

lemma sum_neg_one_pow_cubeWeight (t : ℕ) (ht : 1 ≤ t) :
    ∑ ω : Fin t → Bool, (-1 : ℝ) ^ (cubeWeight ω) = 0 := by
  obtain ⟨t', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  have heq : (∑ ω : Fin (t' + 1) → Bool, (-1 : ℝ) ^ (cubeWeight ω)) =
      ∑ b₀ : Bool, ∑ ω' : Fin t' → Bool, (-1 : ℝ) ^ (cubeWeight (@Fin.cons t' (fun _ => Bool) b₀ ω')) := by
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (t' + 1) => Bool))]
    rw [Fintype.sum_prod_type]
    rfl
  rw [heq, Fintype.sum_bool]
  have hcw : ∀ (b₀ : Bool) (ω' : Fin t' → Bool),
      cubeWeight (@Fin.cons t' (fun _ => Bool) b₀ ω') =
        (if b₀ = true then 1 else 0) + cubeWeight ω' := by
    intro b₀ ω'
    unfold cubeWeight
    have hset : (Finset.univ.filter (fun i : Fin (t' + 1) => (@Fin.cons t' (fun _ => Bool) b₀ ω') i = true)) =
        (if b₀ = true then {(0 : Fin (t' + 1))} else ∅) ∪
          ((Finset.univ.filter (fun j : Fin t' => ω' j = true)).map (Fin.succEmb t')) := by
      ext i
      refine Fin.cases ?_ ?_ i
      · cases b₀ <;> simp [Fin.succEmb]
      · intro j; cases b₀ <;> simp [Fin.succEmb]
    rw [hset, Finset.card_union_of_disjoint]
    · cases b₀ <;> simp
    · rw [Finset.disjoint_left]
      intro i hi1 hi2
      cases b₀
      · simp at hi1
      · simp only [↓reduceIte, mem_singleton] at hi1
        subst hi1
        simp [Fin.succEmb] at hi2
  simp_rw [hcw]
  simp only [↓reduceIte, Bool.false_eq_true, zero_add, pow_add, pow_one, neg_one_mul]
  rw [Finset.sum_neg_distrib]
  ring

/-! ### Theorem 1: Diagonal and Good-Pair Reduction for `CubePair` -/

/-- Exact diagonal pair cardinality on `Ico K (2 * K) ×ˢ Ico K (2 * K)`. -/
theorem diag_pairs_card_le (K X : ℕ) (u : ℝ) (hX : 1 ≤ X) (hKu : (X : ℝ) ^ u ≤ (K : ℝ)) :
    (((Ico K (2 * K) ×ˢ Ico K (2 * K)).filter (fun p => p.1 = p.2)).card : ℝ) ≤
      (K : ℝ) ^ 2 * (X : ℝ) ^ (-u) := by
  have hcard : ((Ico K (2 * K) ×ˢ Ico K (2 * K)).filter (fun p => p.1 = p.2)).card = K := by
    have hbij : ((Ico K (2 * K) ×ˢ Ico K (2 * K)).filter (fun p => p.1 = p.2)).card =
        (Ico K (2 * K)).card := by
      refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
      · intro p hp; simp only [mem_filter, mem_product] at hp; exact hp.1.1
      · intro p₁ hp₁ p₂ hp₂ heq
        simp only [mem_filter] at hp₁ hp₂
        exact Prod.ext heq (by rw [← hp₁.2, ← hp₂.2, heq])
      · intro k hk; exact ⟨(k, k), by simp [hk], rfl⟩
    rw [hbij, Nat.card_Ico]; omega
  rw [hcard]
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hXu_pos : (0 : ℝ) < (X : ℝ) ^ u := Real.rpow_pos_of_pos hXpos u
  have hKpos : (0 : ℝ) < (K : ℝ) := lt_of_lt_of_le hXu_pos hKu
  rw [Real.rpow_neg hXpos.le]
  have h1 : (K : ℝ) * (X : ℝ) ^ u ≤ (K : ℝ) ^ 2 := by nlinarith
  have h2 : (K : ℝ) ≤ (K : ℝ) ^ 2 / (X : ℝ) ^ u := (le_div_iff₀ hXu_pos).2 h1
  rwa [div_eq_mul_inv] at h2

/-- **Unconditional Good-Pair Reduction for `CubePair`**:
reduces the exact frozen `CubePair b P γ r u c₂ D` to bounding `locCube` on long intervals
`Y > X^{1 - c₂}` outside a bad-pair set of density `≤ C_bad * X^{-c₂ * 2^r}`. -/
theorem cubePair_of_good_pairs
    (b : ℕ) (P : ℤ[X]) (γ : ℝ) (r : ℕ) (u c₂ : ℝ) (D : ℕ)
    (C_bad C_good : ℝ) (hCbad : 0 ≤ C_bad) (hCgood : 0 ≤ C_good) (X₀ : ℕ)
    (hmain : ∀ X : ℕ, max 1 X₀ ≤ X → ∀ K : ℕ, (X : ℝ) ^ u ≤ K → K ≤ X →
      ∀ a a' : ℕ → ℕ → ℕ, (∀ k₁ k₂, X ≤ a k₁ k₂ ∧ a' k₁ k₂ ≤ 2 * X) →
      ∀ R : ℕ → ℕ → ℝ[X], (∀ k₁ k₂, (R k₁ k₂).natDegree ≤ D) →
        ∃ (Good : ℕ → ℕ → Prop) (_ : DecidableRel Good),
          (((Ico K (2 * K) ×ˢ Ico K (2 * K)).filter (fun p => ¬ Good p.1 p.2)).card : ℝ) ≤
            C_bad * (K : ℝ) ^ 2 * ((X : ℝ) ^ (-c₂)) ^ (2 ^ r) ∧
          ∀ k₁ ∈ Ico K (2 * K), ∀ k₂ ∈ Ico K (2 * K), Good k₁ k₂ →
            (X : ℝ) ^ (1 - c₂) < ((a' k₁ k₂ - a k₁ k₂ : ℕ) : ℝ) →
              ∃ J : ℕ, 1 ≤ J ∧ J ≤ a' k₁ k₂ - a k₁ k₂ ∧
                locCube r (win (psi2 b P γ k₁ k₂ (R k₁ k₂)) (a k₁ k₂) (a' k₁ k₂ - a k₁ k₂))
                  (a' k₁ k₂ - a k₁ k₂) J ≤ C_good * ((X : ℝ) ^ (-c₂)) ^ (2 ^ r)) :
    CubePair b P γ r u c₂ D := by
  classical
  refine ⟨C_bad + max 1 C_good, max 1 X₀, fun X hX K hKu hKX a a' haa' R hRdeg => ?_⟩
  obtain ⟨Good, instDec, hbad_card, hgood_bd⟩ := hmain X hX K hKu hKX a a' haa' R hRdeg
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  -- Choose `J k₁ k₂` piecewise: from `hgood_bd` when good & long, else `1`
  have hexJ : ∀ k₁ k₂ : ℕ,
      ∃ j : ℕ, (a k₁ k₂ < a' k₁ k₂ → 1 ≤ j ∧ j ≤ a' k₁ k₂ - a k₁ k₂) ∧
        (k₁ ∈ Ico K (2 * K) → k₂ ∈ Ico K (2 * K) → Good k₁ k₂ →
          (X : ℝ) ^ (1 - c₂) < ((a' k₁ k₂ - a k₁ k₂ : ℕ) : ℝ) →
          locCube r (win (psi2 b P γ k₁ k₂ (R k₁ k₂)) (a k₁ k₂) (a' k₁ k₂ - a k₁ k₂))
            (a' k₁ k₂ - a k₁ k₂) j ≤ C_good * ((X : ℝ) ^ (-c₂)) ^ (2 ^ r)) := by
    intro k₁ k₂
    by_cases hcond : k₁ ∈ Ico K (2 * K) ∧ k₂ ∈ Ico K (2 * K) ∧ Good k₁ k₂ ∧
        (X : ℝ) ^ (1 - c₂) < ((a' k₁ k₂ - a k₁ k₂ : ℕ) : ℝ)
    · obtain ⟨hk₁, hk₂, hg, hlong⟩ := hcond
      obtain ⟨j, hj1, hj2, hloc⟩ := hgood_bd k₁ hk₁ k₂ hk₂ hg hlong
      exact ⟨j, fun _ => ⟨hj1, hj2⟩, fun _ _ _ _ => hloc⟩
    · refine ⟨1, fun hlt => ⟨le_refl 1, by omega⟩, fun hk₁ hk₂ hg hlong => ?_⟩
      exact absurd ⟨hk₁, hk₂, hg, hlong⟩ hcond
  choose J hJ_rng hJ_loc using hexJ
  refine ⟨J, hJ_rng, ?_⟩
  let S : Finset (ℕ × ℕ) := Ico K (2 * K) ×ˢ Ico K (2 * K)
  let F : ℕ × ℕ → ℝ := fun p =>
    ((a' p.1 p.2 - a p.1 p.2 : ℕ) : ℝ) ^ (2 ^ r) *
      locCube r (win (psi2 b P γ p.1 p.2 (R p.1 p.2)) (a p.1 p.2) (a' p.1 p.2 - a p.1 p.2))
        (a' p.1 p.2 - a p.1 p.2) (J p.1 p.2)
  have hF_triv : ∀ p : ℕ × ℕ, F p ≤ (X : ℝ) ^ (2 ^ r) := by
    intro p
    dsimp only [F]
    set Y := a' p.1 p.2 - a p.1 p.2
    by_cases hY0 : Y = 0
    · rw [hY0]
      have h0 : ((0 : ℕ) : ℝ) ^ (2 ^ r) = 0 := zero_pow (by positivity)
      rw [h0, zero_mul]; positivity
    · have hY1 : 1 ≤ Y := by omega
      have hlt : a p.1 p.2 < a' p.1 p.2 := by omega
      have hJ1 : 1 ≤ J p.1 p.2 := (hJ_rng p.1 p.2 hlt).1
      have hloc1 : locCube r (win (psi2 b P γ p.1 p.2 (R p.1 p.2)) (a p.1 p.2) Y) Y (J p.1 p.2) ≤ 1 := by
        refine locCube_le_one r Y (J p.1 p.2) hY1 hJ1 _ fun y => ?_
        unfold win psi2
        split_ifs
        · rw [norm_e]
        · simp
      have hYX : (Y : ℝ) ≤ (X : ℝ) := by
        have := haa' p.1 p.2
        exact_mod_cast (by omega : Y ≤ X)
      calc (Y : ℝ) ^ (2 ^ r) * locCube r (win (psi2 b P γ p.1 p.2 (R p.1 p.2)) (a p.1 p.2) Y) Y (J p.1 p.2)
          ≤ (Y : ℝ) ^ (2 ^ r) * 1 := mul_le_mul_of_nonneg_left hloc1 (by positivity)
        _ = (Y : ℝ) ^ (2 ^ r) := mul_one _
        _ ≤ (X : ℝ) ^ (2 ^ r) := pow_le_pow_left₀ (by positivity) hYX _
  have hF_good : ∀ p ∈ S, Good p.1 p.2 → F p ≤ max 1 C_good * ((X : ℝ) ^ (1 - c₂)) ^ (2 ^ r) := by
    intro p hp hg
    simp only [S, mem_product] at hp
    dsimp only [F]
    set Y := a' p.1 p.2 - a p.1 p.2
    by_cases hYshort : (Y : ℝ) ≤ (X : ℝ) ^ (1 - c₂)
    · by_cases hY0 : Y = 0
      · rw [hY0, Nat.cast_zero, zero_pow (by positivity), zero_mul]; positivity
      · have hY1 : 1 ≤ Y := by omega
        have hJ1 : 1 ≤ J p.1 p.2 := (hJ_rng p.1 p.2 (by omega)).1
        have hloc1 : locCube r (win (psi2 b P γ p.1 p.2 (R p.1 p.2)) (a p.1 p.2) Y) Y (J p.1 p.2) ≤ 1 := by
          refine locCube_le_one r Y (J p.1 p.2) hY1 hJ1 _ fun y => ?_
          unfold win psi2; split_ifs <;> simp [norm_e]
        calc (Y : ℝ) ^ (2 ^ r) * locCube r _ Y (J p.1 p.2)
            ≤ (Y : ℝ) ^ (2 ^ r) * 1 := mul_le_mul_of_nonneg_left hloc1 (by positivity)
          _ = (Y : ℝ) ^ (2 ^ r) := mul_one _
          _ ≤ ((X : ℝ) ^ (1 - c₂)) ^ (2 ^ r) := pow_le_pow_left₀ (by positivity) hYshort _
          _ = 1 * ((X : ℝ) ^ (1 - c₂)) ^ (2 ^ r) := (one_mul _).symm
          _ ≤ max 1 C_good * ((X : ℝ) ^ (1 - c₂)) ^ (2 ^ r) :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    · push Not at hYshort
      have hloc := hJ_loc p.1 p.2 hp.1 hp.2 hg hYshort
      have hYX : (Y : ℝ) ≤ (X : ℝ) := by
        have := haa' p.1 p.2; exact_mod_cast (by omega : Y ≤ X)
      have hpow_eq : (X : ℝ) ^ (2 ^ r) * ((X : ℝ) ^ (-c₂)) ^ (2 ^ r) = ((X : ℝ) ^ (1 - c₂)) ^ (2 ^ r) := by
        rw [← mul_pow]
        congr 1
        conv_lhs => arg 1; rw [← Real.rpow_one (X : ℝ)]
        rw [← Real.rpow_add hXpos, sub_eq_add_neg]
      calc (Y : ℝ) ^ (2 ^ r) * locCube r _ Y (J p.1 p.2)
          ≤ (X : ℝ) ^ (2 ^ r) * (C_good * ((X : ℝ) ^ (-c₂)) ^ (2 ^ r)) :=
            mul_le_mul (pow_le_pow_left₀ (by positivity) hYX _) hloc (locCube_nonneg _ _ _ _) (by positivity)
        _ = C_good * ((X : ℝ) ^ (2 ^ r) * ((X : ℝ) ^ (-c₂)) ^ (2 ^ r)) := by ring
        _ = C_good * ((X : ℝ) ^ (1 - c₂)) ^ (2 ^ r) := by rw [hpow_eq]
        _ ≤ max 1 C_good * ((X : ℝ) ^ (1 - c₂)) ^ (2 ^ r) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  have hsum_eq : ∑ k₁ ∈ Ico K (2 * K), ∑ k₂ ∈ Ico K (2 * K), F (k₁, k₂) = ∑ p ∈ S, F p :=
    (Finset.sum_product _ _ _).symm
  change ∑ k₁ ∈ Ico K (2 * K), ∑ k₂ ∈ Ico K (2 * K), F (k₁, k₂) ≤ _
  rw [hsum_eq, ← Finset.sum_filter_add_sum_filter_not S (fun p => Good p.1 p.2)]
  have hgood_sum : ∑ p ∈ S.filter (fun p => Good p.1 p.2), F p ≤
      max 1 C_good * (K : ℝ) ^ 2 * ((X : ℝ) ^ (1 - c₂)) ^ (2 ^ r) := by
    calc ∑ p ∈ S.filter (fun p => Good p.1 p.2), F p
        ≤ ∑ _p ∈ S.filter (fun p => Good p.1 p.2), (max 1 C_good * ((X : ℝ) ^ (1 - c₂)) ^ (2 ^ r)) :=
          Finset.sum_le_sum fun p hp => hF_good p (Finset.mem_filter.1 hp).1 (Finset.mem_filter.1 hp).2
      _ = ((S.filter (fun p => Good p.1 p.2)).card : ℝ) * (max 1 C_good * ((X : ℝ) ^ (1 - c₂)) ^ (2 ^ r)) := by
          simp [nsmul_eq_mul]
      _ ≤ (S.card : ℝ) * (max 1 C_good * ((X : ℝ) ^ (1 - c₂)) ^ (2 ^ r)) := by
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_filter_le _ _) (by positivity)
      _ = max 1 C_good * (K : ℝ) ^ 2 * ((X : ℝ) ^ (1 - c₂)) ^ (2 ^ r) := by
          have hScard : S.card = K ^ 2 := by
            have hK : 2 * K - K = K := by omega
            simp only [S, Finset.card_product, Nat.card_Ico, hK, sq]
          rw [hScard]; push_cast; ring
  have hbad_sum : ∑ p ∈ S.filter (fun p => ¬ Good p.1 p.2), F p ≤
      C_bad * (K : ℝ) ^ 2 * ((X : ℝ) ^ (1 - c₂)) ^ (2 ^ r) := by
    have hpow_eq : ((X : ℝ) ^ (-c₂)) ^ (2 ^ r) * (X : ℝ) ^ (2 ^ r) = ((X : ℝ) ^ (1 - c₂)) ^ (2 ^ r) := by
      rw [← mul_pow]; congr 1
      rw [mul_comm]
      conv_lhs => arg 1; rw [← Real.rpow_one (X : ℝ)]
      rw [← Real.rpow_add hXpos, sub_eq_add_neg]
    calc ∑ p ∈ S.filter (fun p => ¬ Good p.1 p.2), F p
        ≤ ∑ _p ∈ S.filter (fun p => ¬ Good p.1 p.2), (X : ℝ) ^ (2 ^ r) :=
          Finset.sum_le_sum fun p _ => hF_triv p
      _ = ((S.filter (fun p => ¬ Good p.1 p.2)).card : ℝ) * (X : ℝ) ^ (2 ^ r) := by
          simp [nsmul_eq_mul]
      _ ≤ (C_bad * (K : ℝ) ^ 2 * ((X : ℝ) ^ (-c₂)) ^ (2 ^ r)) * (X : ℝ) ^ (2 ^ r) :=
          mul_le_mul_of_nonneg_right hbad_card (by positivity)
      _ = C_bad * (K : ℝ) ^ 2 * (((X : ℝ) ^ (-c₂)) ^ (2 ^ r) * (X : ℝ) ^ (2 ^ r)) := by ring
      _ = C_bad * (K : ℝ) ^ 2 * ((X : ℝ) ^ (1 - c₂)) ^ (2 ^ r) := by rw [hpow_eq]
  linarith

/-! ### Theorem 2: Diophantine Good-Pair Density Bound -/

/-- **Diophantine Good-Pair Density Bound**:
the number of pairs `(k₁, k₂) ∈ [K, 2K)^2` admitting a nonzero integer vector
`(m₁, m₂) ∈ [-M, M]^2 \ {(0, 0)}` with `|m₁ k₁ + m₂ k₂| ≤ T` is at most
`(2 M + 1)^2 * K * (2 T + 1)`. -/
theorem bad_linear_relation_card_le (K M T : ℕ) :
    ((Ico K (2 * K) ×ˢ Ico K (2 * K)).filter (fun p =>
      ∃ m₁ ∈ Icc (-(M : ℤ)) M, ∃ m₂ ∈ Icc (-(M : ℤ)) M,
        (m₁ ≠ 0 ∨ m₂ ≠ 0) ∧ |m₁ * (p.1 : ℤ) + m₂ * (p.2 : ℤ)| ≤ (T : ℤ))).card
      ≤ (2 * M + 1) ^ 2 * K * (2 * T + 1) := by
  let S := Ico K (2 * K) ×ˢ Ico K (2 * K)
  let B := Icc (-(M : ℤ)) M ×ˢ Icc (-(M : ℤ)) M
  let F : ℤ × ℤ → Finset (ℕ × ℕ) := fun m =>
    if m.1 = 0 ∧ m.2 = 0 then ∅
    else S.filter (fun p => |m.1 * (p.1 : ℤ) + m.2 * (p.2 : ℤ)| ≤ (T : ℤ))
  have hsub : S.filter (fun p =>
      ∃ m₁ ∈ Icc (-(M : ℤ)) M, ∃ m₂ ∈ Icc (-(M : ℤ)) M,
        (m₁ ≠ 0 ∨ m₂ ≠ 0) ∧ |m₁ * (p.1 : ℤ) + m₂ * (p.2 : ℤ)| ≤ (T : ℤ)) ⊆ B.biUnion F := by
    intro p hp
    simp only [mem_filter] at hp
    rcases hp.2 with ⟨m₁, hm₁, m₂, hm₂, hne, habs⟩
    rw [Finset.mem_biUnion]
    refine ⟨(m₁, m₂), Finset.mem_product.2 ⟨hm₁, hm₂⟩, ?_⟩
    have hnot : ¬ (m₁ = 0 ∧ m₂ = 0) := by rcases hne with h | h <;> intro ⟨h1, h2⟩ <;> exact h (by assumption)
    simp only [F, hnot, ↓reduceIte, mem_filter]
    exact ⟨hp.1, habs⟩
  have hF_card : ∀ m ∈ B, (F m).card ≤ K * (2 * T + 1) := by
    intro m _
    dsimp only [F]
    split_ifs with hm0
    · simp
    · have hne : m.1 ≠ 0 ∨ m.2 ≠ 0 := by
        by_contra h; push Not at h; exact hm0 h
      have hcard_Icc : (Icc (-(T : ℤ)) T).card = 2 * T + 1 := by
        rw [Int.card_Icc]; omega
      rcases hne with hm1 | hm2
      · -- Inject `(k₁, k₂) ↦ (k₂, m₁ * k₁ + m₂ * k₂)` into `Ico K (2*K) ×ˢ Icc (-T) T`
        have hinj : (S.filter (fun p => |m.1 * (p.1 : ℤ) + m.2 * (p.2 : ℤ)| ≤ (T : ℤ))).card ≤
            (Ico K (2 * K) ×ˢ Icc (-(T : ℤ)) T).card := by
          refine Finset.card_le_card_of_injOn (fun p => (p.2, m.1 * (p.1 : ℤ) + m.2 * (p.2 : ℤ))) ?_ ?_
          · intro p hp
            simp only [Finset.mem_coe, S, mem_filter, mem_product, mem_Icc] at hp ⊢
            exact ⟨hp.1.2, abs_le.1 hp.2⟩
          · intro p₁ hp₁ p₂ hp₂ heq
            rcases Prod.ext_iff.1 heq with ⟨h2, hlin⟩
            dsimp only at h2 hlin
            rw [h2] at hlin
            have h1Z : (p₁.1 : ℤ) = (p₂.1 : ℤ) := mul_left_cancel₀ hm1 (by linarith)
            exact Prod.ext (by exact_mod_cast h1Z) h2
        refine hinj.trans (le_of_eq ?_)
        have hK : 2 * K - K = K := by omega
        rw [Finset.card_product, Nat.card_Ico, hK, hcard_Icc]
      · -- Symmetric: inject `(k₁, k₂) ↦ (k₁, m₁ * k₁ + m₂ * k₂)` into `Ico K (2*K) ×ˢ Icc (-T) T`
        have hinj : (S.filter (fun p => |m.1 * (p.1 : ℤ) + m.2 * (p.2 : ℤ)| ≤ (T : ℤ))).card ≤
            (Ico K (2 * K) ×ˢ Icc (-(T : ℤ)) T).card := by
          refine Finset.card_le_card_of_injOn (fun p => (p.1, m.1 * (p.1 : ℤ) + m.2 * (p.2 : ℤ))) ?_ ?_
          · intro p hp
            simp only [Finset.mem_coe, S, mem_filter, mem_product, mem_Icc] at hp ⊢
            exact ⟨hp.1.1, abs_le.1 hp.2⟩
          · intro p₁ hp₁ p₂ hp₂ heq
            rcases Prod.ext_iff.1 heq with ⟨h1, hlin⟩
            dsimp only at h1 hlin
            rw [h1] at hlin
            have h2Z : (p₁.2 : ℤ) = (p₂.2 : ℤ) := mul_left_cancel₀ hm2 (by linarith)
            exact Prod.ext h1 (by exact_mod_cast h2Z)
        refine hinj.trans (le_of_eq ?_)
        have hK : 2 * K - K = K := by omega
        rw [Finset.card_product, Nat.card_Ico, hK, hcard_Icc]
  calc (S.filter _).card ≤ (B.biUnion F).card := Finset.card_le_card hsub
    _ ≤ ∑ m ∈ B, (F m).card := Finset.card_biUnion_le
    _ ≤ ∑ _m ∈ B, (K * (2 * T + 1)) := Finset.sum_le_sum hF_card
    _ = B.card * (K * (2 * T + 1)) := by simp
    _ = (2 * M + 1) ^ 2 * K * (2 * T + 1) := by
        have hB : B.card = (2 * M + 1) ^ 2 := by
          have hM : (Icc (-(M : ℤ)) M).card = 2 * M + 1 := by rw [Int.card_Icc]; omega
          simp only [B, Finset.card_product, hM, sq]
        rw [hB]; ring

/-! ### Theorem 3: Carry-Free High-Digit Cancellation & `locCube` Truncation -/

/-- **Exact high-digit cancellation in `cubeProdZ`**:
if the high-digit quotients `⌊P(k_i (a + y + ω · s)) / b^lam⌋` are constant across `ω : Fin r → Bool`
(for `i = 1, 2`), then `cubeProdZ` of `psi2` equals `cubeProdZ` of `psi2Trunc ... lam` identically. -/
theorem cubeProdZ_high_digit_cancel
    (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (γ : ℝ) (k₁ k₂ : ℕ) (R : ℝ[X])
    (r a Y lam : ℕ) (hr : 1 ≤ r) (y : ℤ) (s : Fin r → ℤ)
    (hq₁ : ∀ ω : Fin r → Bool, 0 ≤ y + (∑ j : Fin r, if ω j then s j else 0) →
      y + (∑ j : Fin r, if ω j then s j else 0) < (Y : ℤ) →
      (P.eval ((k₁ * (a + (y + ∑ j : Fin r, if ω j then s j else 0).toNat) : ℕ) : ℤ)).toNat / b ^ lam =
      (P.eval ((k₁ * (a + y.toNat) : ℕ) : ℤ)).toNat / b ^ lam)
    (hq₂ : ∀ ω : Fin r → Bool, 0 ≤ y + (∑ j : Fin r, if ω j then s j else 0) →
      y + (∑ j : Fin r, if ω j then s j else 0) < (Y : ℤ) →
      (P.eval ((k₂ * (a + (y + ∑ j : Fin r, if ω j then s j else 0).toNat) : ℕ) : ℤ)).toNat / b ^ lam =
      (P.eval ((k₂ * (a + y.toNat) : ℕ) : ℤ)).toNat / b ^ lam) :
    cubeProdZ (win (psi2 b P γ k₁ k₂ R) a Y) y s =
      cubeProdZ (win (psi2Trunc b P γ k₁ k₂ R lam) a Y) y s := by
  unfold cubeProdZ
  by_cases hall : ∀ ω : Fin r → Bool,
      0 ≤ y + (∑ j : Fin r, if ω j then s j else 0) ∧
      y + (∑ j : Fin r, if ω j then s j else 0) < (Y : ℤ)
  · set C_hi : ℝ := γ * (sbNat b ((P.eval ((k₁ * (a + y.toNat) : ℕ) : ℤ)).toNat / b ^ lam) : ℝ) -
      γ * (sbNat b ((P.eval ((k₂ * (a + y.toNat) : ℕ) : ℤ)).toNat / b ^ lam) : ℝ)
    have hpt : ∀ ω : Fin r → Bool,
        conjPow (cubeWeight ω) (win (psi2 b P γ k₁ k₂ R) a Y (y + ∑ j : Fin r, if ω j then s j else 0)) =
        e ((-1 : ℝ) ^ cubeWeight ω * C_hi) *
          conjPow (cubeWeight ω) (win (psi2Trunc b P γ k₁ k₂ R lam) a Y (y + ∑ j : Fin r, if ω j then s j else 0)) := by
      intro ω
      have hω := hall ω
      unfold win psi2 psi2Trunc sb
      rw [ite_eq_left hω, ite_eq_left hω]
      set n₁ := (P.eval ((k₁ * (a + (y + ∑ j : Fin r, if ω j then s j else 0).toNat) : ℕ) : ℤ)).toNat
      set n₂ := (P.eval ((k₂ * (a + (y + ∑ j : Fin r, if ω j then s j else 0).toNat) : ℕ) : ℤ)).toNat
      have hs₁ := sbNat_mod_add_div b hb lam n₁
      have hs₂ := sbNat_mod_add_div b hb lam n₂
      have h1 : n₁ / b ^ lam = (P.eval ((k₁ * (a + y.toNat) : ℕ) : ℤ)).toNat / b ^ lam := hq₁ ω hω.1 hω.2
      have h2 : n₂ / b ^ lam = (P.eval ((k₂ * (a + y.toNat) : ℕ) : ℤ)).toNat / b ^ lam := hq₂ ω hω.1 hω.2
      rw [hs₁, hs₂, h1, h2]
      have harg : γ * ((sbNat b (n₁ % b ^ lam) + sbNat b ((P.eval ((k₁ * (a + y.toNat) : ℕ) : ℤ)).toNat / b ^ lam) : ℕ) : ℝ) -
          γ * ((sbNat b (n₂ % b ^ lam) + sbNat b ((P.eval ((k₂ * (a + y.toNat) : ℕ) : ℤ)).toNat / b ^ lam) : ℕ) : ℝ) +
          R.eval ((a + (y + ∑ j : Fin r, if ω j then s j else 0).toNat : ℕ) : ℝ) =
          C_hi + (γ * (sbNat b (n₁ % b ^ lam) : ℝ) - γ * (sbNat b (n₂ % b ^ lam) : ℝ) +
            R.eval ((a + (y + ∑ j : Fin r, if ω j then s j else 0).toNat : ℕ) : ℝ)) := by
        dsimp only [C_hi]; push_cast; ring
      rw [harg, e_add, conjPow_mul, conjPow_e]
    simp_rw [hpt]
    rw [Finset.prod_mul_distrib]
    have hprod_e : ∀ (S : Finset (Fin r → Bool)) (φ : (Fin r → Bool) → ℝ),
        ∏ ω ∈ S, e (φ ω) = e (∑ ω ∈ S, φ ω) := by
      intro S φ
      induction S using Finset.induction_on with
      | empty => simp [e_zero]
      | insert a S ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, e_add]
    rw [hprod_e, ← Finset.sum_mul, sum_neg_one_pow_cubeWeight r hr, zero_mul, e_zero, one_mul]
  · push Not at hall
    obtain ⟨ω₀, hω₀⟩ := hall
    have hnot : ¬ (0 ≤ y + (∑ j : Fin r, if ω₀ j then s j else 0) ∧
        y + (∑ j : Fin r, if ω₀ j then s j else 0) < (Y : ℤ)) := fun h => by
      have := hω₀ h.1; omega
    have hL0 : ∏ ω : Fin r → Bool, conjPow (cubeWeight ω)
        (win (psi2 b P γ k₁ k₂ R) a Y (y + ∑ j : Fin r, if ω j then s j else 0)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ ω₀) (by unfold win; rw [ite_eq_right hnot]; simp [conjPow])
    have hR0 : ∏ ω : Fin r → Bool, conjPow (cubeWeight ω)
        (win (psi2Trunc b P γ k₁ k₂ R lam) a Y (y + ∑ j : Fin r, if ω j then s j else 0)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ ω₀) (by unfold win; rw [ite_eq_right hnot]; simp [conjPow])
    rw [hL0, hR0]

/-- **Monotonicity carry-crossing count on an arithmetic progression**:
for any step `d ≥ 1`, modulus `M ≥ 1`, radius `R_rad : ℕ`, the number of `y ∈ range Y`
for which `(v₀ + d * y) / M ≠ (v₀ + d * y') / M` for some `y'` with `|y' - y| ≤ R_rad`
is at most `((d * (Y + R_rad)) / M + 2) * (2 * R_rad + 1)`. -/
theorem ap_carry_crossing_count_le (v₀ d Y R_rad M : ℕ) (hd : 1 ≤ d) (hM : 1 ≤ M) :
    ((range Y).filter (fun y : ℕ =>
      ∃ y' : ℕ, ((y' : ℤ) - (y : ℤ)).natAbs ≤ R_rad ∧
        (v₀ + d * y') / M ≠ (v₀ + d * y) / M)).card
      ≤ ((d * (Y + R_rad)) / M + 2) * (2 * R_rad + 1) := by
  set q₀ := v₀ / M
  set Qmax := (d * (Y + R_rad)) / M + 2
  let Qset : Finset ℕ := Ico q₀ (q₀ + Qmax)
  let BadAt : ℕ → Finset ℕ := fun q =>
    (range Y).filter (fun y => |(v₀ + d * y : ℤ) - ((q * M : ℕ) : ℤ)| ≤ ((d * R_rad : ℕ) : ℤ))
  have hsub : (range Y).filter (fun y : ℕ =>
      ∃ y' : ℕ, ((y' : ℤ) - (y : ℤ)).natAbs ≤ R_rad ∧
        (v₀ + d * y') / M ≠ (v₀ + d * y) / M) ⊆ Qset.biUnion BadAt := by
    intro y hy
    simp only [mem_filter, mem_range] at hy
    rcases hy.2 with ⟨y', hy'dist, hqne⟩
    -- Pick the boundary multiple `q * M` strictly between `v₀ + d * y` and `v₀ + d * y'`
    set a := v₀ + d * y
    set b' := v₀ + d * y'
    have hdiff : |(a : ℤ) - (b' : ℤ)| ≤ ((d * R_rad : ℕ) : ℤ) := by
      have h1 : (a : ℤ) - (b' : ℤ) = (d : ℤ) * ((y : ℤ) - (y' : ℤ)) := by
        dsimp only [a, b']; push_cast; ring
      rw [h1, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ d)]
      have h2 : |(y : ℤ) - (y' : ℤ)| ≤ (R_rad : ℤ) := by
        rw [abs_sub_comm, ← Int.natCast_natAbs]; exact_mod_cast hy'dist
      push_cast; nlinarith
    have hex_q : ∃ q : ℕ, q₀ ≤ q ∧ q < q₀ + Qmax ∧ |(a : ℤ) - ((q * M : ℕ) : ℤ)| ≤ ((d * R_rad : ℕ) : ℤ) := by
      by_cases hlt : a / M < b' / M
      · refine ⟨b' / M, ?_, ?_, ?_⟩
        · exact Nat.div_le_div_right (Nat.le_add_right v₀ (d * y'))
        · have hy'_le : y' ≤ Y + R_rad := by omega
          have h1 : b' ≤ v₀ + d * (Y + R_rad) := Nat.add_le_add_left (Nat.mul_le_mul_left d hy'_le) v₀
          have h2 : b' / M ≤ (v₀ + d * (Y + R_rad)) / M := Nat.div_le_div_right h1
          have h3 : (v₀ + d * (Y + R_rad)) / M ≤ v₀ / M + (d * (Y + R_rad)) / M + 1 := by
            have hMpos : 0 < M := by omega
            have hdiv1 := Nat.div_add_mod v₀ M
            have hdiv2 := Nat.div_add_mod (d * (Y + R_rad)) M
            have hm1 := Nat.mod_lt v₀ hMpos
            have hm2 := Nat.mod_lt (d * (Y + R_rad)) hMpos
            rw [Nat.div_le_iff_le_mul_add_pred hMpos]
            have : M * (v₀ / M + (d * (Y + R_rad)) / M + 1) + (M - 1) =
                M * (v₀ / M) + M * ((d * (Y + R_rad)) / M) + (M + (M - 1)) := by ring
            omega
          dsimp only [q₀, Qmax]; omega
        · have hle1 : a < (b' / M) * M := by
            have h1 : a / M + 1 ≤ b' / M := hlt
            have h2 := Nat.div_add_mod a M
            have h3 := Nat.mod_lt a (by omega : 0 < M)
            nlinarith
          have hle2 : (b' / M) * M ≤ b' := by rw [mul_comm]; exact Nat.mul_div_le b' M
          rw [abs_le] at hdiff ⊢
          constructor <;> omega
      · have hgt : b' / M < a / M := by omega
        refine ⟨a / M, ?_, ?_, ?_⟩
        · exact Nat.div_le_div_right (Nat.le_add_right v₀ (d * y))
        · have h1 : a ≤ v₀ + d * (Y + R_rad) := Nat.add_le_add_left (Nat.mul_le_mul_left d (by omega)) v₀
          have h2 : a / M ≤ (v₀ + d * (Y + R_rad)) / M := Nat.div_le_div_right h1
          have h3 : (v₀ + d * (Y + R_rad)) / M ≤ v₀ / M + (d * (Y + R_rad)) / M + 1 := by
            have hMpos : 0 < M := by omega
            have hdiv1 := Nat.div_add_mod v₀ M
            have hdiv2 := Nat.div_add_mod (d * (Y + R_rad)) M
            have hm1 := Nat.mod_lt v₀ hMpos
            have hm2 := Nat.mod_lt (d * (Y + R_rad)) hMpos
            rw [Nat.div_le_iff_le_mul_add_pred hMpos]
            have : M * (v₀ / M + (d * (Y + R_rad)) / M + 1) + (M - 1) =
                M * (v₀ / M) + M * ((d * (Y + R_rad)) / M) + (M + (M - 1)) := by ring
            omega
          dsimp only [q₀, Qmax]; omega
        · have hle1 : b' < (a / M) * M := by
            have h1 : b' / M + 1 ≤ a / M := hgt
            have h2 := Nat.div_add_mod b' M
            have h3 := Nat.mod_lt b' (by omega : 0 < M)
            nlinarith
          have hle2 : (a / M) * M ≤ a := by rw [mul_comm]; exact Nat.mul_div_le a M
          rw [abs_le] at hdiff ⊢
          constructor <;> omega
    obtain ⟨q, hq1, hq2, hq3⟩ := hex_q
    rw [Finset.mem_biUnion]
    refine ⟨q, mem_Ico.2 ⟨hq1, hq2⟩, mem_filter.2 ⟨mem_range.2 hy.1, ?_⟩⟩
    exact_mod_cast hq3
  have hBad_card : ∀ q ∈ Qset, (BadAt q).card ≤ 2 * R_rad + 1 := by
    intro q _
    by_cases hempty : (BadAt q).Nonempty
    · obtain ⟨y₀, hy₀⟩ := hempty
      have hsub_y : BadAt q ⊆ Icc (y₀ - 2 * R_rad) (y₀ + 2 * R_rad) := by
        -- Even tighter: use the minimum element of `BadAt q`!
        intro y hy
        simp only [BadAt, mem_filter, mem_range] at hy hy₀
        have hdZ : (1 : ℤ) ≤ (d : ℤ) := by exact_mod_cast hd
        have h1 := abs_le.1 hy.2
        have h2 := abs_le.1 hy₀.2
        have hdy : (d : ℤ) * |(y : ℤ) - (y₀ : ℤ)| ≤ (d : ℤ) * (2 * (R_rad : ℤ)) := by
          have : (d : ℤ) * ((y : ℤ) - (y₀ : ℤ)) =
              ((v₀ + d * y : ℤ) - ((q * M : ℕ) : ℤ)) - ((v₀ + d * y₀ : ℤ) - ((q * M : ℕ) : ℤ)) := by
            push_cast; ring
          have habs : |(d : ℤ) * ((y : ℤ) - (y₀ : ℤ))| ≤ 2 * ((d * R_rad : ℕ) : ℤ) := by
            rw [this, abs_le]; constructor <;> linarith
          rw [abs_mul, abs_of_nonneg (by omega : (0 : ℤ) ≤ d)] at habs
          push_cast at habs; linarith
        have hdist : |(y : ℤ) - (y₀ : ℤ)| ≤ 2 * (R_rad : ℤ) := by nlinarith
        rw [abs_le] at hdist
        simp only [mem_Icc]; omega
      -- Use `min'` to get `BadAt q ⊆ Icc m (m + 2 * R_rad)` of exact card `2 * R_rad + 1`!
      set m := (BadAt q).min' ⟨y₀, hy₀⟩
      have hm_mem : m ∈ BadAt q := Finset.min'_mem (BadAt q) ⟨y₀, hy₀⟩
      have hsub_m : BadAt q ⊆ Icc m (m + 2 * R_rad) := by
        intro y hy
        have hmy : m ≤ y := Finset.min'_le (BadAt q) y hy
        simp only [BadAt, mem_filter, mem_range] at hy hm_mem
        have hdZ : (1 : ℤ) ≤ (d : ℤ) := by exact_mod_cast hd
        have h1 := abs_le.1 hy.2
        have h2 := abs_le.1 hm_mem.2
        have hdy : (d : ℤ) * ((y : ℤ) - (m : ℤ)) ≤ (d : ℤ) * (2 * (R_rad : ℤ)) := by
          have : (d : ℤ) * ((y : ℤ) - (m : ℤ)) =
              ((v₀ + d * y : ℤ) - ((q * M : ℕ) : ℤ)) - ((v₀ + d * m : ℤ) - ((q * M : ℕ) : ℤ)) := by
            push_cast; ring
          push_cast at h1 h2; linarith
        have hdist : (y : ℤ) - (m : ℤ) ≤ 2 * (R_rad : ℤ) := by nlinarith
        simp only [mem_Icc]; omega
      calc (BadAt q).card ≤ (Icc m (m + 2 * R_rad)).card := Finset.card_le_card hsub_m
        _ = 2 * R_rad + 1 := by rw [Nat.card_Icc]; omega
    · rw [Finset.not_nonempty_iff_eq_empty.1 hempty]; simp
  calc ((range Y).filter _).card ≤ (Qset.biUnion BadAt).card := Finset.card_le_card hsub
    _ ≤ ∑ q ∈ Qset, (BadAt q).card := Finset.card_biUnion_le
    _ ≤ ∑ _q ∈ Qset, (2 * R_rad + 1) := Finset.sum_le_sum hBad_card
    _ = Qset.card * (2 * R_rad + 1) := by simp
    _ = Qmax * (2 * R_rad + 1) := by simp [Qset, Nat.card_Ico]

/-- **Unconditional Carry-Free High-Digit Truncation for `locCube` (Linear `P`)**:
for any degree-1 `P(n) = a₁ n + a₀` (`a₁ ≥ 1`), `k₁, k₂ ≥ 1`, `r ≥ 1`, `Y ≥ 1`, `J ≥ 1`, `lam : ℕ`,
provided `0 ≤ P(k_i * a)` (`i = 1, 2`), truncating `psi2` modulo `b^lam` changes `locCube` by at most
`2 * (2 r J + 1) / Y * (⌊a₁ k₁ (Y + r J) / b^lam⌋ + ⌊a₁ k₂ (Y + r J) / b^lam⌋ + 4)`. -/
theorem locCube_high_digit_truncation
    (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hPdeg : P.natDegree = 1) (hPlc : 0 < P.leadingCoeff)
    (γ : ℝ) (k₁ k₂ : ℕ) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (R : ℝ[X])
    (r a Y J lam : ℕ) (hr : 1 ≤ r) (hY : 1 ≤ Y) (hJ : 1 ≤ J)
    (hpos₁ : 0 ≤ P.eval ((k₁ * a : ℕ) : ℤ)) (hpos₂ : 0 ≤ P.eval ((k₂ * a : ℕ) : ℤ)) :
    |locCube r (win (psi2 b P γ k₁ k₂ R) a Y) Y J -
      locCube r (win (psi2Trunc b P γ k₁ k₂ R lam) a Y) Y J| ≤
      (2 * ((2 * r * J + 1 : ℕ) : ℝ) / (Y : ℝ)) *
        ((((P.leadingCoeff.toNat * k₁ * (Y + r * J)) / b ^ lam + 2 : ℕ) : ℝ) +
         (((P.leadingCoeff.toNat * k₂ * (Y + r * J)) / b ^ lam + 2 : ℕ) : ℝ)) := by
  set a₁ := P.leadingCoeff.toNat
  have ha₁_pos : 1 ≤ a₁ := by omega
  have ha₁_cast : (a₁ : ℤ) = P.leadingCoeff := Int.toNat_of_nonneg (le_of_lt hPlc)
  have hP_eval : ∀ z : ℤ, P.eval z = P.leadingCoeff * z + P.coeff 0 := by
    intro z
    rw [Polynomial.eval_eq_sum_range, hPdeg, Finset.sum_range_succ, Finset.sum_range_one]
    have hlc : P.leadingCoeff = P.coeff 1 := by rw [Polynomial.leadingCoeff, hPdeg]
    rw [hlc]; ring
  set v₀₁ := (P.eval ((k₁ * a : ℕ) : ℤ)).toNat
  set v₀₂ := (P.eval ((k₂ * a : ℕ) : ℤ)).toNat
  have hP_ap₁ : ∀ y : ℕ, (P.eval ((k₁ * (a + y) : ℕ) : ℤ)).toNat = v₀₁ + (a₁ * k₁) * y := by
    intro y
    have hZ : P.eval ((k₁ * (a + y) : ℕ) : ℤ) = ((v₀₁ + (a₁ * k₁) * y : ℕ) : ℤ) := by
      rw [hP_eval]
      have hv : (v₀₁ : ℤ) = P.leadingCoeff * ((k₁ * a : ℕ) : ℤ) + P.coeff 0 := by
        rw [← hP_eval]; exact Int.toNat_of_nonneg hpos₁
      simp only [Nat.cast_add, Nat.cast_mul, hv, ha₁_cast]; ring
    rw [hZ, Int.toNat_natCast]
  have hP_ap₂ : ∀ y : ℕ, (P.eval ((k₂ * (a + y) : ℕ) : ℤ)).toNat = v₀₂ + (a₁ * k₂) * y := by
    intro y
    have hZ : P.eval ((k₂ * (a + y) : ℕ) : ℤ) = ((v₀₂ + (a₁ * k₂) * y : ℕ) : ℤ) := by
      rw [hP_eval]
      have hv : (v₀₂ : ℤ) = P.leadingCoeff * ((k₂ * a : ℕ) : ℤ) + P.coeff 0 := by
        rw [← hP_eval]; exact Int.toNat_of_nonneg hpos₂
      simp only [Nat.cast_add, Nat.cast_mul, hv, ha₁_cast]; ring
    rw [hZ, Int.toNat_natCast]
  have hYpos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hY
  have hMpos : 1 ≤ b ^ lam := Nat.one_le_pow lam b (by omega)
  let Sr := Fintype.piFinset (fun _ : Fin r => Ioo (-(J : ℤ)) J)
  let Bad₁ : Finset ℕ := (range Y).filter (fun y : ℕ =>
    ∃ y' : ℕ, ((y' : ℤ) - (y : ℤ)).natAbs ≤ r * J ∧
      (v₀₁ + (a₁ * k₁) * y') / b ^ lam ≠ (v₀₁ + (a₁ * k₁) * y) / b ^ lam)
  let Bad₂ : Finset ℕ := (range Y).filter (fun y : ℕ =>
    ∃ y' : ℕ, ((y' : ℤ) - (y : ℤ)).natAbs ≤ r * J ∧
      (v₀₂ + (a₁ * k₂) * y') / b ^ lam ≠ (v₀₂ + (a₁ * k₂) * y) / b ^ lam)
  have hBad₁_le := ap_carry_crossing_count_le v₀₁ (a₁ * k₁) Y (r * J) (b ^ lam) (Nat.mul_pos ha₁_pos hk₁) hMpos
  have hBad₂_le := ap_carry_crossing_count_le v₀₂ (a₁ * k₂) Y (r * J) (b ^ lam) (Nat.mul_pos ha₁_pos hk₂) hMpos
  have hper_s : ∀ s ∈ Sr,
      |‖((Y : ℂ)⁻¹) * ∑ y ∈ Ico (0 : ℤ) Y, cubeProdZ (win (psi2 b P γ k₁ k₂ R) a Y) y s‖ -
        ‖((Y : ℂ)⁻¹) * ∑ y ∈ Ico (0 : ℤ) Y, cubeProdZ (win (psi2Trunc b P γ k₁ k₂ R lam) a Y) y s‖| ≤
      (2 * ((2 * r * J + 1 : ℕ) : ℝ) / (Y : ℝ)) *
        ((((a₁ * k₁ * (Y + r * J)) / b ^ lam + 2 : ℕ) : ℝ) +
         (((a₁ * k₂ * (Y + r * J)) / b ^ lam + 2 : ℕ) : ℝ)) := by
    intro s hs
    simp only [Sr, Fintype.mem_piFinset, mem_Ioo] at hs
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [← mul_sub, norm_mul, norm_inv, Complex.norm_natCast, ← Finset.sum_sub_distrib]
    have hdiff_sum : ‖∑ y ∈ Ico (0 : ℤ) Y,
        (cubeProdZ (win (psi2 b P γ k₁ k₂ R) a Y) y s -
         cubeProdZ (win (psi2Trunc b P γ k₁ k₂ R lam) a Y) y s)‖ ≤
        2 * (((Bad₁ ∪ Bad₂).card : ℕ) : ℝ) := by
      refine (norm_sum_le _ _).trans ?_
      have hrew : ∑ y ∈ Ico (0 : ℤ) Y,
          ‖cubeProdZ (win (psi2 b P γ k₁ k₂ R) a Y) y s -
           cubeProdZ (win (psi2Trunc b P γ k₁ k₂ R lam) a Y) y s‖ =
          ∑ y ∈ range Y,
          ‖cubeProdZ (win (psi2 b P γ k₁ k₂ R) a Y) (y : ℤ) s -
           cubeProdZ (win (psi2Trunc b P γ k₁ k₂ R lam) a Y) (y : ℤ) s‖ := by
        refine Finset.sum_nbij' (fun y => y.toNat) (fun n => (n : ℤ)) ?_ ?_ ?_ ?_ ?_
        · intro y hy; simp only [mem_Ico, mem_range] at hy ⊢; omega
        · intro n hn; simp only [mem_range, mem_Ico] at hn ⊢; omega
        · intro y hy; simp only [mem_Ico] at hy; omega
        · intro n _; simp
        · intro y hy; simp only [mem_Ico] at hy; congr 3 <;> omega
      rw [hrew]
      have hterm_le : ∀ y ∈ range Y,
          ‖cubeProdZ (win (psi2 b P γ k₁ k₂ R) a Y) (y : ℤ) s -
           cubeProdZ (win (psi2Trunc b P γ k₁ k₂ R lam) a Y) (y : ℤ) s‖ ≤
          if y ∈ Bad₁ ∪ Bad₂ then (2 : ℝ) else 0 := by
        intro y hy
        by_cases hbad : y ∈ Bad₁ ∪ Bad₂
        · rw [ite_eq_left hbad]
          have hnorm1 : ∀ A : ℤ → ℂ, (∀ z, ‖A z‖ ≤ 1) → ‖cubeProdZ A (y : ℤ) s‖ ≤ 1 := by
            intro A hA; unfold cubeProdZ; rw [norm_prod]
            have hind : ∀ (T : Finset (Fin r → Bool)),
                ∏ ω ∈ T, ‖conjPow (cubeWeight ω) (A ((y : ℤ) + ∑ j : Fin r, if ω j then s j else 0))‖ ≤ 1 := fun T => by
              induction T using Finset.induction_on with
              | empty => simp
              | insert a T ha ih =>
                rw [Finset.prod_insert ha]
                have h1 : ‖conjPow (cubeWeight a) (A ((y : ℤ) + ∑ j : Fin r, if a j then s j else 0))‖ ≤ 1 := by
                  rw [norm_conjPow]; exact hA _
                calc _ ≤ 1 * 1 := mul_le_mul h1 ih (Finset.prod_nonneg fun _ _ => norm_nonneg _) zero_le_one
                  _ = 1 := one_mul 1
            exact hind Finset.univ
          have h1 := hnorm1 (win (psi2 b P γ k₁ k₂ R) a Y) (fun z => by unfold win psi2; split_ifs <;> simp [norm_e])
          have h2 := hnorm1 (win (psi2Trunc b P γ k₁ k₂ R lam) a Y) (fun z => by unfold win psi2Trunc; split_ifs <;> simp [norm_e])
          exact (norm_sub_le _ _).trans (by linarith)
        · rw [ite_eq_right hbad]
          have hnot1 : y ∉ Bad₁ := fun h => hbad (mem_union_left _ h)
          have hnot2 : y ∉ Bad₂ := fun h => hbad (mem_union_right _ h)
          have hcancel : cubeProdZ (win (psi2 b P γ k₁ k₂ R) a Y) (y : ℤ) s =
              cubeProdZ (win (psi2Trunc b P γ k₁ k₂ R lam) a Y) (y : ℤ) s := by
            refine cubeProdZ_high_digit_cancel b hb P γ k₁ k₂ R r a Y lam hr (y : ℤ) s ?_ ?_
            · intro ω hlo _
              rw [Int.toNat_natCast, hP_ap₁, hP_ap₁]
              by_contra hne
              apply hnot1
              simp only [Bad₁, mem_filter]
              refine ⟨hy, ((y : ℤ) + ∑ j : Fin r, if ω j then s j else 0).toNat, ?_, hne⟩
              have hcast : ((((y : ℤ) + ∑ j : Fin r, if ω j then s j else 0).toNat : ℤ) - (y : ℤ)) =
                  ∑ j : Fin r, if ω j then s j else 0 := by rw [Int.toNat_of_nonneg hlo]; ring
              rw [hcast]
              have habs : |∑ j : Fin r, if ω j then s j else 0| ≤ ((r * J : ℕ) : ℤ) := by
                refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
                calc ∑ j : Fin r, |if ω j then s j else 0| ≤ ∑ _j : Fin r, (J : ℤ) := by
                      refine Finset.sum_le_sum fun j _ => ?_
                      split_ifs
                      · have := hs j; rw [abs_le]; constructor <;> omega
                      · simp
                  _ = ((r * J : ℕ) : ℤ) := by simp
              exact Int.ofNat_le.1 (by simpa [Int.natCast_natAbs] using habs)
            · intro ω hlo _
              rw [Int.toNat_natCast, hP_ap₂, hP_ap₂]
              by_contra hne
              apply hnot2
              simp only [Bad₂, mem_filter]
              refine ⟨hy, ((y : ℤ) + ∑ j : Fin r, if ω j then s j else 0).toNat, ?_, hne⟩
              have hcast : ((((y : ℤ) + ∑ j : Fin r, if ω j then s j else 0).toNat : ℤ) - (y : ℤ)) =
                  ∑ j : Fin r, if ω j then s j else 0 := by rw [Int.toNat_of_nonneg hlo]; ring
              rw [hcast]
              have habs : |∑ j : Fin r, if ω j then s j else 0| ≤ ((r * J : ℕ) : ℤ) := by
                refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
                calc ∑ j : Fin r, |if ω j then s j else 0| ≤ ∑ _j : Fin r, (J : ℤ) := by
                      refine Finset.sum_le_sum fun j _ => ?_
                      split_ifs
                      · have := hs j; rw [abs_le]; constructor <;> omega
                      · simp
                  _ = ((r * J : ℕ) : ℤ) := by simp
              exact Int.ofNat_le.1 (by simpa [Int.natCast_natAbs] using habs)
          rw [hcancel, sub_self, norm_zero]
      refine (Finset.sum_le_sum hterm_le).trans ?_
      rw [Finset.sum_ite_mem]
      simp only [Finset.sum_const, nsmul_eq_mul]
      have hle : (range Y ∩ (Bad₁ ∪ Bad₂)).card ≤ (Bad₁ ∪ Bad₂).card :=
        Finset.card_le_card Finset.inter_subset_right
      have hleR : ((range Y ∩ (Bad₁ ∪ Bad₂)).card : ℝ) ≤ ((Bad₁ ∪ Bad₂).card : ℝ) := by exact_mod_cast hle
      linarith
    have hcard_u : (((Bad₁ ∪ Bad₂).card : ℕ) : ℝ) ≤
        ((2 * r * J + 1 : ℕ) : ℝ) *
          ((((a₁ * k₁ * (Y + r * J)) / b ^ lam + 2 : ℕ) : ℝ) +
           (((a₁ * k₂ * (Y + r * J)) / b ^ lam + 2 : ℕ) : ℝ)) := by
      have hu : (Bad₁ ∪ Bad₂).card ≤ Bad₁.card + Bad₂.card := Finset.card_union_le Bad₁ Bad₂
      have huR : (((Bad₁ ∪ Bad₂).card : ℕ) : ℝ) ≤ (Bad₁.card : ℝ) + (Bad₂.card : ℝ) := by exact_mod_cast hu
      have h1R : (Bad₁.card : ℝ) ≤ (((a₁ * k₁ * (Y + r * J)) / b ^ lam + 2 : ℕ) : ℝ) * ((2 * r * J + 1 : ℕ) : ℝ) := by
        have h : Bad₁.card ≤ ((a₁ * k₁ * (Y + r * J)) / b ^ lam + 2) * (2 * r * J + 1) := by
          simpa only [Bad₁, mul_assoc] using hBad₁_le
        exact_mod_cast h
      have h2R : (Bad₂.card : ℝ) ≤ (((a₁ * k₂ * (Y + r * J)) / b ^ lam + 2 : ℕ) : ℝ) * ((2 * r * J + 1 : ℕ) : ℝ) := by
        have h : Bad₂.card ≤ ((a₁ * k₂ * (Y + r * J)) / b ^ lam + 2) * (2 * r * J + 1) := by
          simpa only [Bad₂, mul_assoc] using hBad₂_le
        exact_mod_cast h
      linarith
    calc (Y : ℝ)⁻¹ * ‖∑ y ∈ Ico (0 : ℤ) Y, _‖
        ≤ (Y : ℝ)⁻¹ * (2 * (((Bad₁ ∪ Bad₂).card : ℕ) : ℝ)) := mul_le_mul_of_nonneg_left hdiff_sum (by positivity)
      _ ≤ (Y : ℝ)⁻¹ * (2 * (((2 * r * J + 1 : ℕ) : ℝ) *
            ((((a₁ * k₁ * (Y + r * J)) / b ^ lam + 2 : ℕ) : ℝ) +
             (((a₁ * k₂ * (Y + r * J)) / b ^ lam + 2 : ℕ) : ℝ)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcard_u (by norm_num)) (by positivity)
      _ = (2 * ((2 * r * J + 1 : ℕ) : ℝ) / (Y : ℝ)) *
            ((((a₁ * k₁ * (Y + r * J)) / b ^ lam + 2 : ℕ) : ℝ) +
             (((a₁ * k₂ * (Y + r * J)) / b ^ lam + 2 : ℕ) : ℝ)) := by ring
  unfold locCube
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hsumW : ∑ s ∈ Sr, (∏ j : Fin r, fejerWeight J (s j)) = 1 := by
    dsimp only [Sr]
    rw [← Finset.prod_univ_sum (t := fun _ : Fin r => Ioo (-(J : ℤ)) J) (f := fun _ s => fejerWeight J s)]
    simp_rw [sum_fejerWeight_eq_one J hJ]; simp
  calc ∑ s ∈ Sr, |(∏ j : Fin r, fejerWeight J (s j)) * _ - (∏ j : Fin r, fejerWeight J (s j)) * _|
      = ∑ s ∈ Sr, (∏ j : Fin r, fejerWeight J (s j)) *
          |‖((Y : ℂ)⁻¹) * ∑ y ∈ Ico (0 : ℤ) Y, cubeProdZ (win (psi2 b P γ k₁ k₂ R) a Y) y s‖ -
           ‖((Y : ℂ)⁻¹) * ∑ y ∈ Ico (0 : ℤ) Y, cubeProdZ (win (psi2Trunc b P γ k₁ k₂ R lam) a Y) y s‖| := by
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [← mul_sub, abs_mul, abs_of_nonneg (Finset.prod_nonneg fun j _ => fejerWeight_nonneg J (s j))]
    _ ≤ ∑ s ∈ Sr, (∏ j : Fin r, fejerWeight J (s j)) *
          ((2 * ((2 * r * J + 1 : ℕ) : ℝ) / (Y : ℝ)) *
            ((((a₁ * k₁ * (Y + r * J)) / b ^ lam + 2 : ℕ) : ℝ) +
             (((a₁ * k₂ * (Y + r * J)) / b ^ lam + 2 : ℕ) : ℝ))) :=
        Finset.sum_le_sum fun s hs =>
          mul_le_mul_of_nonneg_left (hper_s s hs) (Finset.prod_nonneg fun j _ => fejerWeight_nonneg J (s j))
    _ = (∑ s ∈ Sr, (∏ j : Fin r, fejerWeight J (s j))) * _ := (Finset.sum_mul _ _ _).symm
    _ = _ := by rw [hsumW, one_mul]

/-! ### Theorem 4: Step-`q` van der Corput Inequality on `ℤ` -/

/-- **Step-`q` van der Corput inequality on `ℤ`**:
for any `f : ℤ → ℂ` supported on `[0, Y)` (`Y ≥ 1`), any step `q ≥ 1`, and any window `H ≥ 1`,
`‖∑_{y=0}^{Y-1} f(y)‖^2 ≤ ((Y + q * H) / H) * ∑_{|h| < H} (1 - |h|/H) * Re(∑_{y=0}^{Y-1} f(y) conj(f(y + q * h)))`.
Taking `q = b^lam` couples directly with `sbNat_shift_low_digit_cancel` to cancel low `lam` digits. -/
theorem van_der_corput_step (Y q H : ℕ) (hH : 1 ≤ H) (f : ℤ → ℂ)
    (hsupp : ∀ z : ℤ, ¬ (0 ≤ z ∧ z < (Y : ℤ)) → f z = 0) :
    ‖∑ y ∈ Ico (0 : ℤ) Y, f y‖ ^ 2 ≤
      (((Y + q * H : ℕ) : ℝ) / (H : ℝ)) *
        ∑ h ∈ Ioo (-(H : ℤ)) H, (1 - (|h| : ℝ) / (H : ℝ)) *
          (∑ y ∈ Ico (0 : ℤ) Y, f y * starRingEnd ℂ (f (y + (q : ℤ) * h))).re := by
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
  set N := Y + q * H
  -- Step 1: `H * ∑_{y ∈ [0, Y)} f y = ∑_{z ∈ [0, N)} ∑_{j < H} f(z - q * j)`
  have hshift : (H : ℂ) * ∑ y ∈ Ico (0 : ℤ) Y, f y =
      ∑ z ∈ Ico (0 : ℤ) N, ∑ j ∈ range H, f (z - (q : ℤ) * (j : ℤ)) := by
    rw [Finset.sum_comm]
    have hinner : ∀ j ∈ range H, ∑ z ∈ Ico (0 : ℤ) N, f (z - (q : ℤ) * (j : ℤ)) =
        ∑ y ∈ Ico (0 : ℤ) Y, f y := by
      intro j hj
      rw [mem_range] at hj
      have hrew : ∑ z ∈ Ico (0 : ℤ) N, f (z - (q : ℤ) * (j : ℤ)) =
          ∑ y ∈ Ico (-((q : ℤ) * (j : ℤ))) ((N : ℤ) - (q : ℤ) * (j : ℤ)), f y := by
        refine Finset.sum_nbij' (fun z => z - (q : ℤ) * (j : ℤ)) (fun y => y + (q : ℤ) * (j : ℤ)) ?_ ?_ ?_ ?_ ?_
        · intro z hz; simp only [mem_Ico] at hz ⊢; constructor <;> linarith
        · intro y hy; simp only [mem_Ico] at hy ⊢; constructor <;> linarith
        · intro z _; ring
        · intro y _; ring
        · intro _ _; rfl
      rw [hrew]
      refine (Finset.sum_subset (fun y hy => ?_) (fun y _ hnot => hsupp y (by simp only [mem_Ico] at hnot; exact hnot))).symm
      simp only [mem_Ico] at hy ⊢
      have hqj : (q : ℤ) * (j : ℤ) ≤ (q : ℤ) * (H : ℤ) := by
        have : (j : ℤ) ≤ (H : ℤ) := by exact_mod_cast (le_of_lt hj)
        nlinarith
      have hN : (N : ℤ) = (Y : ℤ) + (q : ℤ) * (H : ℤ) := by dsimp only [N]; push_cast; rfl
      have hqj0 : 0 ≤ (q : ℤ) * (j : ℤ) := by positivity
      constructor <;> linarith
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  -- Step 2: Cauchy-Schwarz over `z ∈ Ico 0 N`
  have hcs : (H : ℝ) ^ 2 * ‖∑ y ∈ Ico (0 : ℤ) Y, f y‖ ^ 2 ≤
      (N : ℝ) * ∑ z ∈ Ico (0 : ℤ) N, ‖∑ j ∈ range H, f (z - (q : ℤ) * (j : ℤ))‖ ^ 2 := by
    have hnorm : (H : ℝ) * ‖∑ y ∈ Ico (0 : ℤ) Y, f y‖ ≤
        ∑ z ∈ Ico (0 : ℤ) N, ‖∑ j ∈ range H, f (z - (q : ℤ) * (j : ℤ))‖ := by
      have h1 : (H : ℝ) * ‖∑ y ∈ Ico (0 : ℤ) Y, f y‖ = ‖(H : ℂ) * ∑ y ∈ Ico (0 : ℤ) Y, f y‖ := by
        rw [norm_mul, Complex.norm_natCast]
      rw [h1, hshift]
      exact norm_sum_le _ _
    have hsq := pow_le_pow_left₀ (by positivity) hnorm 2
    rw [mul_pow] at hsq
    have hcs1 := Finset.sum_mul_sq_le_sq_mul_sq (Ico (0 : ℤ) N)
      (fun _ => (1 : ℝ)) (fun z => ‖∑ j ∈ range H, f (z - (q : ℤ) * (j : ℤ))‖)
    simp only [one_mul, one_pow, Finset.sum_const, Int.card_Ico, sub_zero, Int.toNat_natCast,
      nsmul_eq_mul, mul_one] at hcs1
    exact hsq.trans hcs1
  -- Step 3: Expand `∑_z ‖∑_{j < H} f(z - q * j)‖^2` into `∑_{h ∈ (-H, H)} (H - |h|) * Re(∑_y f(y) conj(f(y + q * h)))`
  have hexpand : ∑ z ∈ Ico (0 : ℤ) N, ‖∑ j ∈ range H, f (z - (q : ℤ) * (j : ℤ))‖ ^ 2 =
      ∑ h ∈ Ioo (-(H : ℤ)) H, ((H : ℝ) - (|h| : ℝ)) *
        (∑ y ∈ Ico (0 : ℤ) Y, f y * starRingEnd ℂ (f (y + (q : ℤ) * h))).re := by
    have hC : ((∑ z ∈ Ico (0 : ℤ) N, ‖∑ j ∈ range H, f (z - (q : ℤ) * (j : ℤ))‖ ^ 2 : ℝ) : ℂ) =
        ∑ j₁ ∈ range H, ∑ j₂ ∈ range H,
          ∑ y ∈ Ico (0 : ℤ) Y, f y * starRingEnd ℂ (f (y + (q : ℤ) * ((j₁ : ℤ) - (j₂ : ℤ)))) := by
      rw [Complex.ofReal_sum]
      have hsqC : ∀ z : ℤ, ((‖∑ j ∈ range H, f (z - (q : ℤ) * (j : ℤ))‖ ^ 2 : ℝ) : ℂ) =
          ∑ j₁ ∈ range H, ∑ j₂ ∈ range H,
            f (z - (q : ℤ) * (j₁ : ℤ)) * starRingEnd ℂ (f (z - (q : ℤ) * (j₂ : ℤ))) := by
        intro z
        rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j₁ _ => Finset.mul_sum _ _ _
      simp_rw [hsqC]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j₁ hj₁ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j₂ _ => ?_
      rw [mem_range] at hj₁
      have hrew : ∑ z ∈ Ico (0 : ℤ) N, f (z - (q : ℤ) * (j₁ : ℤ)) * starRingEnd ℂ (f (z - (q : ℤ) * (j₂ : ℤ))) =
          ∑ y ∈ Ico (-((q : ℤ) * (j₁ : ℤ))) ((N : ℤ) - (q : ℤ) * (j₁ : ℤ)),
            f y * starRingEnd ℂ (f (y + (q : ℤ) * ((j₁ : ℤ) - (j₂ : ℤ)))) := by
        refine Finset.sum_nbij' (fun z => z - (q : ℤ) * (j₁ : ℤ)) (fun y => y + (q : ℤ) * (j₁ : ℤ)) ?_ ?_ ?_ ?_ ?_
        · intro z hz; simp only [mem_Ico] at hz ⊢; constructor <;> linarith
        · intro y hy; simp only [mem_Ico] at hy ⊢; constructor <;> linarith
        · intro z _; ring
        · intro y _; ring
        · intro z _; congr 3; ring
      rw [hrew]
      refine (Finset.sum_subset (fun y hy => ?_) (fun y _ hnot => ?_)).symm
      · simp only [mem_Ico] at hy ⊢
        have hqj : (q : ℤ) * (j₁ : ℤ) ≤ (q : ℤ) * (H : ℤ) := by
          have : (j₁ : ℤ) ≤ (H : ℤ) := by exact_mod_cast (le_of_lt hj₁)
          nlinarith
        have hN : (N : ℤ) = (Y : ℤ) + (q : ℤ) * (H : ℤ) := by dsimp only [N]; push_cast; rfl
        have hqj0 : 0 ≤ (q : ℤ) * (j₁ : ℤ) := by positivity
        constructor <;> linarith
      · have hf0 : f y = 0 := hsupp y (by simp only [mem_Ico] at hnot; exact hnot)
        rw [hf0, zero_mul]
    have hre := congr_arg Complex.re hC
    rw [Complex.ofReal_re] at hre
    rw [hre]
    rw [Complex.re_sum]
    refine Eq.trans (Finset.sum_congr rfl fun j₁ _ => Complex.re_sum _ _) ?_
    -- Group pairs `(j₁, j₂) ∈ range H ×ˢ range H` by `h = j₁ - j₂ ∈ Ioo (-H) H`
    rw [← Finset.sum_product']
    have hfiber : ∑ p ∈ range H ×ˢ range H,
        (∑ y ∈ Ico (0 : ℤ) Y, f y * starRingEnd ℂ (f (y + (q : ℤ) * ((p.1 : ℤ) - (p.2 : ℤ))))).re =
        ∑ h ∈ Ioo (-(H : ℤ)) H, ∑ p ∈ (range H ×ˢ range H).filter (fun p => (p.1 : ℤ) - (p.2 : ℤ) = h),
          (∑ y ∈ Ico (0 : ℤ) Y, f y * starRingEnd ℂ (f (y + (q : ℤ) * h))).re := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : ℕ × ℕ => (p.1 : ℤ) - (p.2 : ℤ))
        (t := Ioo (-(H : ℤ)) H)]
      · refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun p hp => ?_
        rw [(Finset.mem_filter.1 hp).2]
      · intro p hp; simp only [mem_product, mem_range, mem_Ioo] at hp ⊢; omega
    rw [hfiber]
    refine Finset.sum_congr rfl fun h hh => ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    congr 1
    simp only [mem_Ioo] at hh
    have hcard : (((range H ×ˢ range H).filter (fun p => (p.1 : ℤ) - (p.2 : ℤ) = h)).card : ℝ) =
        (H : ℝ) - (|h| : ℝ) := by
      by_cases h0 : 0 ≤ h
      · have hbij : ((range H ×ˢ range H).filter (fun p => (p.1 : ℤ) - (p.2 : ℤ) = h)).card =
            (range (H - h.toNat)).card := by
          refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
          · intro p hp; simp only [mem_filter, mem_product, mem_range] at hp ⊢; omega
          · intro p₁ hp₁ p₂ hp₂ heq
            simp only [mem_filter] at hp₁ hp₂
            exact Prod.ext (by omega) heq
          · intro j hj; simp only [mem_range] at hj
            exact ⟨(j + h.toNat, j), by simp only [mem_filter, mem_product, mem_range]; omega, rfl⟩
        rw [hbij, Finset.card_range, Nat.cast_sub (by omega : h.toNat ≤ H)]
        have : (h.toNat : ℝ) = |(h : ℝ)| := by
          rw [abs_of_nonneg (by exact_mod_cast h0 : (0 : ℝ) ≤ (h : ℝ))]
          exact_mod_cast Int.toNat_of_nonneg h0
        rw [this]
      · have hbij : ((range H ×ˢ range H).filter (fun p => (p.1 : ℤ) - (p.2 : ℤ) = h)).card =
            (range (H - (-h).toNat)).card := by
          refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
          · intro p hp; simp only [mem_filter, mem_product, mem_range] at hp ⊢; omega
          · intro p₁ hp₁ p₂ hp₂ heq
            simp only [mem_filter] at hp₁ hp₂
            exact Prod.ext heq (by omega)
          · intro j hj; simp only [mem_range] at hj
            exact ⟨(j, j + (-h).toNat), by simp only [mem_filter, mem_product, mem_range]; omega, rfl⟩
        rw [hbij, Finset.card_range, Nat.cast_sub (by omega : (-h).toNat ≤ H)]
        have : ((-h).toNat : ℝ) = |(h : ℝ)| := by
          rw [abs_of_neg (by exact_mod_cast (by omega : h < 0) : (h : ℝ) < 0)]
          exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ -h)
        rw [this]
    exact hcard
  rw [hexpand] at hcs
  have hdiv : ‖∑ y ∈ Ico (0 : ℤ) Y, f y‖ ^ 2 ≤
      ((N : ℝ) / (H : ℝ) ^ 2) * ∑ h ∈ Ioo (-(H : ℤ)) H, ((H : ℝ) - (|h| : ℝ)) *
        (∑ y ∈ Ico (0 : ℤ) Y, f y * starRingEnd ℂ (f (y + (q : ℤ) * h))).re := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hHpos)]
    linarith
  refine hdiv.trans (le_of_eq ?_)
  have hpull : (N : ℝ) / (H : ℝ) ^ 2 = ((N : ℝ) / (H : ℝ)) * (H : ℝ)⁻¹ := by
    field_simp [hHpos.ne']
  rw [hpull, mul_assoc, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun h _ => ?_
  field_simp [hHpos.ne']

end IntMCLow1Q11915Pair

#print axioms IntMCLow1Q11915Pair.cubePair_of_good_pairs
#print axioms IntMCLow1Q11915Pair.locCube_high_digit_truncation
#print axioms IntMCLow1Q11915Pair.van_der_corput_step
