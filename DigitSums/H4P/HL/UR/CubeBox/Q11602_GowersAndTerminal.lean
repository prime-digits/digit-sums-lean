import Mathlib

/-!
# Q11602_GowersAndTerminal — Gowers `U^s` toolkit, Fejér lift, and Carry-Array Terminal Cube Bound

Self-contained against Mathlib (zero `sorry`, standard axioms only). Proves:
1. `gowersIP` and **Gowers-Cauchy-Schwarz** (`gowers_cauchy_schwarz`) on `ZMod L`.
2. `gowersNormPow_nonneg`, **Gowers monotonicity** (`gowersNormPow_mono`, `gowersNormPow_mono_iter`),
   **translation invariance** (`gowersNormPow_translate`), **character invariance**
   (`gowersNormPow_mul_char`), and **Gowers triangle inequality for finite linear combinations**
   (`gowersNormPow_sum_le`).
3. **No-wraparound discrete polynomial phase elimination** (`gowersNormPow_mul_poly_eq`):
   for `g : ZMod L → ℂ` supported on `{v | v.val < B}` with `(s + 1) * B < L` and any real
   polynomial `Q : ℝ[X]` of degree `< s`, `gowersNormPow s L (fun v => e (Q.eval v.val) * g v) =
   gowersNormPow s L g`.
4. **Carry-Array Terminal Cube Bound (Paper 4 Appendix F, lines 829–838)**:
   for every `K' ≥ 1`, every carry array `c : (Fin K' → Bool) → ZMod L`, and every `f : ZMod L → ℂ`,
   `(((L : ℝ) ^ K')⁻¹ * ∑ h : Fin K' → ZMod L, ‖(L : ℂ)⁻¹ * ∑ v : ZMod L,
     ∏ ω : Fin K' → Bool, conjPow (cubeWeight ω) (f (v + dotZ ω h + c ω))‖) ^ 2
     ≤ gowersNormPow (K' + 1) L f`.
-/

open Finset BigOperators Polynomial

namespace Q11602Gowers

/-- Complex exponential `e(t) = exp(2π i t)`. -/
noncomputable def e (t : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * t)

/-- Hamming weight `|ω|` of `ω : Fin r → Bool`. -/
def cubeWeight {r : ℕ} (ω : Fin r → Bool) : ℕ :=
  (Finset.univ.filter (fun i : Fin r => ω i = true)).card

/-- Optional conjugation `𝒞^k z`. -/
def conjPow (k : ℕ) (z : ℂ) : ℂ := if Even k then z else starRingEnd ℂ z

/-- Dot product `ω · h` in `ZMod M`. -/
def dotZ {r M : ℕ} (ω : Fin r → Bool) (h : Fin r → ZMod M) : ZMod M :=
  ∑ i : Fin r, if ω i = true then h i else 0

/-- The `2^t`-th power of the Gowers `U^t(ZMod L)` norm. -/
noncomputable def gowersNormPow (t L : ℕ) [NeZero L] (g : ZMod L → ℂ) : ℝ :=
  (((L : ℂ) ^ (t + 1))⁻¹ * ∑ x : ZMod L, ∑ h : Fin t → ZMod L,
    ∏ ω : Fin t → Bool, conjPow (cubeWeight ω) (g (x + dotZ ω h))).re

/-- Gowers `U^s(ZMod L)` inner product of `2^s` functions `F : (Fin s → Bool) → ZMod L → ℂ`. -/
noncomputable def gowersIP (s L : ℕ) [NeZero L] (F : (Fin s → Bool) → ZMod L → ℂ) : ℂ :=
  ((L : ℂ) ^ (s + 1))⁻¹ * ∑ x : ZMod L, ∑ h : Fin s → ZMod L,
    ∏ ω : Fin s → Bool, conjPow (cubeWeight ω) (F ω (x + dotZ ω h))

/-! ### Basic lemmas on `e`, `conjPow`, `cubeWeight`, `dotZ` -/

lemma norm_e (t : ℝ) : ‖e t‖ = 1 := by
  unfold e
  have h : (2 * Real.pi * Complex.I * (t : ℂ)) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

lemma e_add (x y : ℝ) : e (x + y) = e x * e y := by
  unfold e; rw [← Complex.exp_add]; congr 1; push_cast; ring

lemma e_zero : e 0 = 1 := by unfold e; simp

lemma e_neg (x : ℝ) : e (-x) = starRingEnd ℂ (e x) := by
  unfold e; rw [← Complex.exp_conj]; congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]; ring

lemma e_int (z : ℤ) : e (z : ℝ) = 1 := by
  unfold e
  rw [Complex.exp_eq_one_iff]
  exact ⟨z, by push_cast; ring⟩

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

lemma conjPow_succ (k : ℕ) (z : ℂ) : conjPow (k + 1) z = starRingEnd ℂ (conjPow k z) := by
  unfold conjPow
  by_cases hk : Even k
  · have hk1 : ¬ Even (k + 1) := by
      rw [Nat.even_add_one]; exact not_not.2 hk
    simp [hk, hk1]
  · have hk1 : Even (k + 1) := by
      rw [Nat.even_add_one]; exact hk
    simp [hk, hk1]

lemma conjPow_add (k₁ k₂ : ℕ) (z : ℂ) : conjPow (k₁ + k₂) z = conjPow k₁ (conjPow k₂ z) := by
  induction k₁ with
  | zero => simp [conjPow]
  | succ k₁ ih =>
    rw [Nat.succ_add, conjPow_succ, conjPow_succ, ih]

lemma norm_conjPow (k : ℕ) (z : ℂ) : ‖conjPow k z‖ = ‖z‖ := by
  unfold conjPow
  split_ifs
  · rfl
  · exact Complex.norm_conj z

lemma cubeWeight_update_true {s : ℕ} (ω : Fin s → Bool) (k : Fin s) (hk : ω k = false) :
    cubeWeight (Function.update ω k true) = cubeWeight ω + 1 := by
  unfold cubeWeight
  have hset : Finset.univ.filter (fun i : Fin s => Function.update ω k true i = true) =
      insert k (Finset.univ.filter (fun i : Fin s => ω i = true)) := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_insert]
    by_cases hik : i = k
    · subst hik; simp [hk]
    · simp [hik, Function.update_of_ne]
  rw [hset, Finset.card_insert_of_notMem]
  simp [hk]

lemma dotZ_update_true {s L : ℕ} (ω : Fin s → Bool) (k : Fin s) (hk : ω k = false)
    (h : Fin s → ZMod L) :
    dotZ (Function.update ω k true) h = dotZ ω h + h k := by
  unfold dotZ
  have hpt : ∀ i : Fin s,
      (if Function.update ω k true i = true then h i else 0) =
      (if ω i = true then h i else 0) + (if i = k then h k else 0) := by
    intro i
    by_cases hik : i = k
    · subst hik; simp [hk]
    · simp [hik, Function.update_of_ne]
  simp_rw [hpt]
  rw [Finset.sum_add_distrib]
  simp

lemma dotZ_update_false_eq {s L : ℕ} (ω : Fin s → Bool) (k : Fin s) (hk : ω k = false)
    (h : Fin s → ZMod L) (a : ZMod L) :
    dotZ ω (Function.update h k a) = dotZ ω h := by
  unfold dotZ
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hik : i = k
  · subst hik; simp [hk]
  · simp [hik, Function.update_of_ne]

/-! ### Coordinate-splitting Cauchy-Schwarz for `gowersIP` -/

/-- Splitting `gowersIP s L F` along coordinate `k : Fin s`:
expresses `gowersIP s L F` as the normalized inner product of two `h'`-indexed sums. -/
lemma gowersIP_split_coord {s L : ℕ} [NeZero L] (k : Fin s) (F : (Fin s → Bool) → ZMod L → ℂ) :
    gowersIP s L F =
      ((L : ℂ) ^ (s - 1))⁻¹ *
        ∑ h' : {i : Fin s // i ≠ k} → ZMod L,
          (((L : ℂ)⁻¹ * ∑ x : ZMod L,
            ∏ ω ∈ Finset.univ.filter (fun ω : Fin s → Bool => ω k = false),
              conjPow (cubeWeight ω)
                (F ω (x + ∑ i : {i : Fin s // i ≠ k}, if ω i.1 = true then h' i else 0))) *
           starRingEnd ℂ ((L : ℂ)⁻¹ * ∑ y : ZMod L,
            ∏ ω ∈ Finset.univ.filter (fun ω : Fin s → Bool => ω k = false),
              conjPow (cubeWeight ω)
                (F (Function.update ω k true)
                  (y + ∑ i : {i : Fin s // i ≠ k}, if ω i.1 = true then h' i else 0)))) := by
  have hs1 : 1 ≤ s := Nat.pos_of_ne_zero (fun h0 => by subst h0; exact k.elim0)
  have hL0 : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
  -- Equivalences splitting `Fin s → ZMod L` at `k`
  let eH : (Fin s → ZMod L) ≃ ZMod L × ({i : Fin s // i ≠ k} → ZMod L) :=
    { toFun := fun h => (h k, fun i => h i.1)
      invFun := fun p i => if hi : i = k then p.1 else p.2 ⟨i, hi⟩
      left_inv := fun h => by funext i; by_cases hi : i = k <;> simp [hi]
      right_inv := fun p => Prod.ext (by simp) (by funext i; simp [i.2]) }
  -- Split `∏ ω : Fin s → Bool` into `ω k = false` and `ω k = true`
  let S0 : Finset (Fin s → Bool) := Finset.univ.filter (fun ω => ω k = false)
  let S1 : Finset (Fin s → Bool) := Finset.univ.filter (fun ω => ω k = true)
  have hS01_disj : Disjoint S0 S1 := by
    rw [Finset.disjoint_filter]; intro ω _ h0 h1; rw [h0] at h1; exact Bool.false_ne_true h1
  have hS01_union : S0 ∪ S1 = Finset.univ := by
    ext ω; simp only [S0, S1, mem_union, mem_filter, mem_univ, true_and]
    cases ω k <;> simp
  have hS1_bij : ∀ (g : (Fin s → Bool) → ℂ),
      ∏ ω ∈ S1, g ω = ∏ ω ∈ S0, g (Function.update ω k true) := by
    intro g
    refine Finset.prod_nbij' (fun ω => Function.update ω k false)
      (fun ω => Function.update ω k true) ?_ ?_ ?_ ?_ ?_
    · intro ω _; simp [S0]
    · intro ω _; simp [S1]
    · intro ω hω
      simp only [S1, mem_filter, mem_univ, true_and] at hω
      funext i; by_cases hik : i = k
      · subst hik; simp [hω]
      · simp [hik]
    · intro ω hω
      simp only [S0, mem_filter, mem_univ, true_and] at hω
      funext i; by_cases hik : i = k
      · subst hik; simp [hω]
      · simp [hik]
    · intro ω hω
      simp only [S1, mem_filter, mem_univ, true_and] at hω
      congr 1; funext i; by_cases hik : i = k
      · subst hik; simp [hω]
      · simp [hik]
  have hdot_split : ∀ (ω : Fin s → Bool) (h0 : ZMod L) (h' : {i : Fin s // i ≠ k} → ZMod L),
      ω k = false →
      dotZ ω (eH.symm (h0, h')) = ∑ i : {i : Fin s // i ≠ k}, if ω i.1 = true then h' i else 0 := by
    intro ω h0 h' hω
    unfold dotZ
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin s => i = k)]
    have h1 : (∑ i ∈ Finset.univ.filter (fun i : Fin s => i = k),
        if ω i = true then eH.symm (h0, h') i else 0) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      simp only [mem_filter, mem_univ, true_and] at hi; subst hi; simp [hω]
    rw [h1, zero_add]
    refine Finset.sum_bij (fun i hi => ⟨i, (Finset.mem_filter.1 hi).2⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro i₁ _ i₂ _ heq; exact congr_arg Subtype.val heq
    · intro j _; exact ⟨j.1, by simp [j.2], rfl⟩
    · intro i hi
      simp only [mem_filter, mem_univ, true_and] at hi
      simp [eH, hi]
  unfold gowersIP
  -- Rewrite sum over `h` via `eH`, swap `x` and `h'`
  have hsum_h : ∀ x : ZMod L,
      ∑ h : Fin s → ZMod L, ∏ ω : Fin s → Bool, conjPow (cubeWeight ω) (F ω (x + dotZ ω h)) =
      ∑ h' : {i : Fin s // i ≠ k} → ZMod L, ∑ h0 : ZMod L,
        ∏ ω : Fin s → Bool, conjPow (cubeWeight ω) (F ω (x + dotZ ω (eH.symm (h0, h')))) := by
    intro x
    rw [← Equiv.sum_comp eH.symm, Fintype.sum_prod_type, Finset.sum_comm]
  simp_rw [hsum_h]
  rw [Finset.sum_comm]
  have hpow : ((L : ℂ) ^ (s + 1))⁻¹ = ((L : ℂ) ^ (s - 1))⁻¹ * ((L : ℂ)⁻¹ * (L : ℂ)⁻¹) := by
    have hs_eq : s + 1 = (s - 1) + 2 := by omega
    rw [hs_eq, pow_add, pow_two]
    field_simp [hL0]
  rw [hpow, mul_assoc, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun h' _ => ?_
  rw [map_mul, map_inv₀, Complex.conj_natCast, map_sum]
  have hinner :
      ∑ x : ZMod L, ∑ h0 : ZMod L,
        ∏ ω : Fin s → Bool, conjPow (cubeWeight ω) (F ω (x + dotZ ω (eH.symm (h0, h')))) =
      (∑ x : ZMod L,
        ∏ ω ∈ S0, conjPow (cubeWeight ω)
          (F ω (x + ∑ i : {i : Fin s // i ≠ k}, if ω i.1 = true then h' i else 0))) *
      (∑ y : ZMod L,
        starRingEnd ℂ (∏ ω ∈ S0, conjPow (cubeWeight ω)
          (F (Function.update ω k true)
            (y + ∑ i : {i : Fin s // i ≠ k}, if ω i.1 = true then h' i else 0)))) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    -- Change variable `h0 ↦ y = x + h0`
    refine Finset.sum_nbij' (fun h0 => x + h0) (fun y => y - x) ?_ ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro _ _; exact Finset.mem_univ _
    · intro h0 _; ring
    · intro y _; ring
    · intro h0 _
      rw [← hS01_union, Finset.prod_union hS01_disj, hS1_bij, map_prod]
      congr 1
      · refine Finset.prod_congr rfl fun ω hω => ?_
        have hω0 : ω k = false := (Finset.mem_filter.1 hω).2
        rw [hdot_split ω h0 h' hω0]
      · refine Finset.prod_congr rfl fun ω hω => ?_
        have hω0 : ω k = false := (Finset.mem_filter.1 hω).2
        rw [cubeWeight_update_true ω k hω0, conjPow_succ, dotZ_update_true ω k hω0,
          hdot_split ω h0 h' hω0]
        have heHk : eH.symm (h0, h') k = h0 := by simp [eH]
        rw [heHk]
        congr 2; ring
  rw [hinner]
  ring

/-- Special case: when `F` does not depend on coordinate `k`, `gowersIP s L F` is real and `≥ 0`. -/
lemma gowersIP_indep_coord_nonneg {s L : ℕ} [NeZero L] (k : Fin s)
    (F : (Fin s → Bool) → ZMod L → ℂ)
    (hF : ∀ ω, F (Function.update ω k true) = F (Function.update ω k false)) :
    (gowersIP s L F).im = 0 ∧ 0 ≤ (gowersIP s L F).re := by
  rw [gowersIP_split_coord k F]
  have hsame : ∀ h' : {i : Fin s // i ≠ k} → ZMod L,
      ((L : ℂ)⁻¹ * ∑ y : ZMod L,
        ∏ ω ∈ Finset.univ.filter (fun ω : Fin s → Bool => ω k = false),
          conjPow (cubeWeight ω)
            (F (Function.update ω k true)
              (y + ∑ i : {i : Fin s // i ≠ k}, if ω i.1 = true then h' i else 0))) =
      ((L : ℂ)⁻¹ * ∑ x : ZMod L,
        ∏ ω ∈ Finset.univ.filter (fun ω : Fin s → Bool => ω k = false),
          conjPow (cubeWeight ω)
            (F ω (x + ∑ i : {i : Fin s // i ≠ k}, if ω i.1 = true then h' i else 0))) := by
    intro h'
    congr 1
    refine Finset.sum_congr rfl fun x _ => Finset.prod_congr rfl fun ω hω => ?_
    have hω0 : ω k = false := (Finset.mem_filter.1 hω).2
    have hupd : Function.update ω k false = ω := by
      funext i; by_cases hik : i = k
      · subst hik; simp [hω0]
      · simp [hik]
    rw [hF ω, hupd]
  simp_rw [hsame]
  have hterm : ∀ z : ℂ, z * starRingEnd ℂ z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    intro z; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp_rw [hterm]
  have hcast : ((L : ℂ) ^ (s - 1))⁻¹ * ∑ h' : {i : Fin s // i ≠ k} → ZMod L,
      ((‖((L : ℂ)⁻¹ * ∑ x : ZMod L,
        ∏ ω ∈ Finset.univ.filter (fun ω : Fin s → Bool => ω k = false),
          conjPow (cubeWeight ω)
            (F ω (x + ∑ i : {i : Fin s // i ≠ k}, if ω i.1 = true then h' i else 0)))‖ ^ 2 : ℝ) : ℂ) =
      ((((L : ℝ) ^ (s - 1))⁻¹ * ∑ h' : {i : Fin s // i ≠ k} → ZMod L,
        ‖((L : ℂ)⁻¹ * ∑ x : ZMod L,
          ∏ ω ∈ Finset.univ.filter (fun ω : Fin s → Bool => ω k = false),
            conjPow (cubeWeight ω)
              (F ω (x + ∑ i : {i : Fin s // i ≠ k}, if ω i.1 = true then h' i else 0)))‖ ^ 2 : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hcast, Complex.ofReal_im, Complex.ofReal_re]
  refine ⟨rfl, mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)⟩

/-- `gowersNormPow s L g` is nonnegative for every `s ≥ 1`. -/
lemma gowersNormPow_nonneg {s L : ℕ} [NeZero L] (hs : 1 ≤ s) (g : ZMod L → ℂ) :
    0 ≤ gowersNormPow s L g := by
  have h := gowersIP_indep_coord_nonneg (⟨0, hs⟩ : Fin s) (fun _ => g) (fun _ => rfl)
  exact h.2

/-- `gowersIP s L (fun _ => g) = (gowersNormPow s L g : ℂ)` for `s ≥ 1`. -/
lemma gowersIP_const_eq {s L : ℕ} [NeZero L] (hs : 1 ≤ s) (g : ZMod L → ℂ) :
    gowersIP s L (fun _ => g) = (gowersNormPow s L g : ℂ) := by
  have h := gowersIP_indep_coord_nonneg (⟨0, hs⟩ : Fin s) (fun _ => g) (fun _ => rfl)
  apply Complex.ext
  · rfl
  · simp [h.1]

/-- Single-coordinate Cauchy-Schwarz step for `gowersIP`. -/
lemma gowersIP_cs_coord {s L : ℕ} [NeZero L] (k : Fin s) (F : (Fin s → Bool) → ZMod L → ℂ) :
    ‖gowersIP s L F‖ ^ 2 ≤
      ‖gowersIP s L (fun ω => F (Function.update ω k false))‖ *
      ‖gowersIP s L (fun ω => F (Function.update ω k true))‖ := by
  let A : ({i : Fin s // i ≠ k} → ZMod L) → ℂ := fun h' =>
    (L : ℂ)⁻¹ * ∑ x : ZMod L,
      ∏ ω ∈ Finset.univ.filter (fun ω : Fin s → Bool => ω k = false),
        conjPow (cubeWeight ω)
          (F ω (x + ∑ i : {i : Fin s // i ≠ k}, if ω i.1 = true then h' i else 0))
  let B : ({i : Fin s // i ≠ k} → ZMod L) → ℂ := fun h' =>
    (L : ℂ)⁻¹ * ∑ y : ZMod L,
      ∏ ω ∈ Finset.univ.filter (fun ω : Fin s → Bool => ω k = false),
        conjPow (cubeWeight ω)
          (F (Function.update ω k true)
            (y + ∑ i : {i : Fin s // i ≠ k}, if ω i.1 = true then h' i else 0))
  have hF_eq : gowersIP s L F = ((L : ℂ) ^ (s - 1))⁻¹ * ∑ h', A h' * starRingEnd ℂ (B h') :=
    gowersIP_split_coord k F
  have hF0_eq : gowersIP s L (fun ω => F (Function.update ω k false)) =
      ((((L : ℝ) ^ (s - 1))⁻¹ * ∑ h', ‖A h'‖ ^ 2 : ℝ) : ℂ) := by
    rw [gowersIP_split_coord k]
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun h' _ => ?_
    have h1 : (L : ℂ)⁻¹ * ∑ x : ZMod L,
        ∏ ω ∈ Finset.univ.filter (fun ω : Fin s → Bool => ω k = false),
          conjPow (cubeWeight ω)
            (F (Function.update ω k false)
              (x + ∑ i : {i : Fin s // i ≠ k}, if ω i.1 = true then h' i else 0)) = A h' := by
      congr 1; refine Finset.sum_congr rfl fun x _ => Finset.prod_congr rfl fun ω hω => ?_
      have hω0 : ω k = false := (Finset.mem_filter.1 hω).2
      have hupd : Function.update ω k false = ω := by
        funext i
        by_cases hik : i = k
        · subst hik; simp [hω0]
        · simp [hik]
      rw [hupd]
    have h2 : (L : ℂ)⁻¹ * ∑ y : ZMod L,
        ∏ ω ∈ Finset.univ.filter (fun ω : Fin s → Bool => ω k = false),
          conjPow (cubeWeight ω)
            (F (Function.update (Function.update ω k true) k false)
              (y + ∑ i : {i : Fin s // i ≠ k}, if ω i.1 = true then h' i else 0)) = A h' := by
      congr 1; refine Finset.sum_congr rfl fun y _ => Finset.prod_congr rfl fun ω hω => ?_
      have hω0 : ω k = false := (Finset.mem_filter.1 hω).2
      have hupd : Function.update (Function.update ω k true) k false = ω := by
        funext i
        by_cases hik : i = k
        · subst hik; simp [hω0]
        · simp [hik]
      rw [hupd]
    rw [h1, h2, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast; rfl
  have hF1_eq : gowersIP s L (fun ω => F (Function.update ω k true)) =
      ((((L : ℝ) ^ (s - 1))⁻¹ * ∑ h', ‖B h'‖ ^ 2 : ℝ) : ℂ) := by
    rw [gowersIP_split_coord k]
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun h' _ => ?_
    have h1 : (L : ℂ)⁻¹ * ∑ x : ZMod L,
        ∏ ω ∈ Finset.univ.filter (fun ω : Fin s → Bool => ω k = false),
          conjPow (cubeWeight ω)
            (F (Function.update ω k true)
              (x + ∑ i : {i : Fin s // i ≠ k}, if ω i.1 = true then h' i else 0)) = B h' := rfl
    have h2 : (L : ℂ)⁻¹ * ∑ y : ZMod L,
        ∏ ω ∈ Finset.univ.filter (fun ω : Fin s → Bool => ω k = false),
          conjPow (cubeWeight ω)
            (F (Function.update (Function.update ω k true) k true)
              (y + ∑ i : {i : Fin s // i ≠ k}, if ω i.1 = true then h' i else 0)) = B h' := by
      congr 1; refine Finset.sum_congr rfl fun y _ => Finset.prod_congr rfl fun ω _ => ?_
      have hupd : Function.update (Function.update ω k true) k true = Function.update ω k true := by
        funext i
        by_cases hik : i = k
        · subst hik; simp
        · simp [hik]
      rw [hupd]
    rw [h1, h2, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast; rfl
  rw [hF_eq, hF0_eq, hF1_eq, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)),
    Real.norm_of_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _))]
  rw [norm_mul, norm_inv, norm_pow, Complex.norm_natCast, mul_pow]
  have hcs : ‖∑ h', A h' * starRingEnd ℂ (B h')‖ ^ 2 ≤ (∑ h', ‖A h'‖ ^ 2) * (∑ h', ‖B h'‖ ^ 2) := by
    have h1 : ‖∑ h', A h' * starRingEnd ℂ (B h')‖ ≤ ∑ h', ‖A h'‖ * ‖B h'‖ := by
      refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun h' _ => ?_))
      rw [norm_mul, Complex.norm_conj]
    have h2 : (∑ h', ‖A h'‖ * ‖B h'‖) ^ 2 ≤ (∑ h', ‖A h'‖ ^ 2) * (∑ h', ‖B h'‖ ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun h' => ‖A h'‖) (fun h' => ‖B h'‖)
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2
  calc (((L : ℝ) ^ (s - 1))⁻¹) ^ 2 * ‖∑ h', A h' * starRingEnd ℂ (B h')‖ ^ 2
      ≤ (((L : ℝ) ^ (s - 1))⁻¹) ^ 2 * ((∑ h', ‖A h'‖ ^ 2) * (∑ h', ‖B h'‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
    _ = (((L : ℝ) ^ (s - 1))⁻¹ * ∑ h', ‖A h'‖ ^ 2) * (((L : ℝ) ^ (s - 1))⁻¹ * ∑ h', ‖B h'‖ ^ 2) := by
        ring

/-- **Gowers-Cauchy-Schwarz inequality** on `ZMod L` for all `s ≥ 1`. -/
theorem gowers_cauchy_schwarz {s L : ℕ} [NeZero L] (hs : 1 ≤ s)
    (F : (Fin s → Bool) → ZMod L → ℂ) :
    ‖gowersIP s L F‖ ^ (2 ^ s) ≤ ∏ ω : Fin s → Bool, gowersNormPow s L (F ω) := by
  -- Induction on `m ≤ s`: override the first `m` coordinates of `ω` by `α : Fin m → Bool`.
  have hstep : ∀ (m : ℕ) (hm : m ≤ s),
      ‖gowersIP s L F‖ ^ (2 ^ m) ≤
        ∏ α : Fin m → Bool,
          ‖gowersIP s L (fun ω => F (fun i => if hi : i.1 < m then α ⟨i.1, hi⟩ else ω i))‖ := by
    intro m
    induction m with
    | zero =>
      intro _
      simp only [pow_zero, pow_one]
      have hcard : (Finset.univ : Finset (Fin 0 → Bool)) = {fun i => i.elim0} := by
        ext α; simp only [mem_univ, mem_singleton, true_iff]; funext i; exact i.elim0
      rw [hcard, Finset.prod_singleton]
      have heq : (fun ω : Fin s → Bool => F (fun i => if hi : i.1 < 0 then (fun j : Fin 0 => j.elim0) ⟨i.1, hi⟩ else ω i)) = F := by
        funext ω; simp
      rw [heq]
    | succ m ih =>
      intro hm
      have ih' := ih (Nat.le_of_succ_le hm)
      have hsq : ‖gowersIP s L F‖ ^ (2 ^ (m + 1)) = (‖gowersIP s L F‖ ^ (2 ^ m)) ^ 2 := by
        rw [pow_succ, pow_mul]
      rw [hsq]
      refine (pow_le_pow_left₀ (by positivity) ih' 2).trans ?_
      rw [← Finset.prod_pow]
      have hcs_each : ∀ α : Fin m → Bool,
          ‖gowersIP s L (fun ω => F (fun i => if hi : i.1 < m then α ⟨i.1, hi⟩ else ω i))‖ ^ 2 ≤
          ‖gowersIP s L (fun ω => F (fun i => if hi : i.1 < m + 1 then (@Fin.snoc m (fun _ => Bool) α false) ⟨i.1, hi⟩ else ω i))‖ *
          ‖gowersIP s L (fun ω => F (fun i => if hi : i.1 < m + 1 then (@Fin.snoc m (fun _ => Bool) α true) ⟨i.1, hi⟩ else ω i))‖ := by
        intro α
        have hcs := gowersIP_cs_coord (⟨m, hm⟩ : Fin s)
          (fun ω => F (fun i => if hi : i.1 < m then α ⟨i.1, hi⟩ else ω i))
        convert hcs using 2
        · apply congr_arg norm; apply congr_arg (gowersIP s L); funext ω; apply congr_arg F; funext i
          by_cases hlt : i.1 < m
          · have hne : i ≠ ⟨m, hm⟩ := fun h => by subst h; exact Nat.lt_irrefl _ hlt
            have hlt1 : i.1 < m + 1 := Nat.lt_succ_of_lt hlt
            simp [hlt, hlt1, hne, Fin.snoc]
          · by_cases heq : i.1 = m
            · have hi_eq : i = ⟨m, hm⟩ := Fin.ext heq
              subst hi_eq
              simp [Fin.snoc]
            · have hne : i ≠ ⟨m, hm⟩ := fun h => heq (congr_arg Fin.val h)
              have hlt1 : ¬ (i.1 < m + 1) := by omega
              simp [hlt, hlt1, hne]
        · apply congr_arg norm; apply congr_arg (gowersIP s L); funext ω; apply congr_arg F; funext i
          by_cases hlt : i.1 < m
          · have hne : i ≠ ⟨m, hm⟩ := fun h => by subst h; exact Nat.lt_irrefl _ hlt
            have hlt1 : i.1 < m + 1 := Nat.lt_succ_of_lt hlt
            simp [hlt, hlt1, hne, Fin.snoc]
          · by_cases heq : i.1 = m
            · have hi_eq : i = ⟨m, hm⟩ := Fin.ext heq
              subst hi_eq
              simp [Fin.snoc]
            · have hne : i ≠ ⟨m, hm⟩ := fun h => heq (congr_arg Fin.val h)
              have hlt1 : ¬ (i.1 < m + 1) := by omega
              simp [hlt, hlt1, hne]
      have hprod_le : ∀ (T : Finset (Fin m → Bool)),
          ∏ α ∈ T, ‖gowersIP s L (fun ω => F (fun i => if hi : i.1 < m then α ⟨i.1, hi⟩ else ω i))‖ ^ 2 ≤
          ∏ α ∈ T, (‖gowersIP s L (fun ω => F (fun i => if hi : i.1 < m + 1 then (@Fin.snoc m (fun _ => Bool) α false) ⟨i.1, hi⟩ else ω i))‖ *
            ‖gowersIP s L (fun ω => F (fun i => if hi : i.1 < m + 1 then (@Fin.snoc m (fun _ => Bool) α true) ⟨i.1, hi⟩ else ω i))‖) := by
        intro T
        induction T using Finset.induction_on with
        | empty => simp
        | insert a T ha ihT =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha]
          exact mul_le_mul (hcs_each a) ihT (Finset.prod_nonneg fun _ _ => sq_nonneg _)
            (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      refine (hprod_le Finset.univ).trans ?_
      rw [Finset.prod_mul_distrib]
      -- Recombine `α : Fin m → Bool` and `b : Bool` via `Fin.snoc`
      let eSnoc : (Fin m → Bool) × Bool ≃ (Fin (m + 1) → Bool) :=
        { toFun := fun p => @Fin.snoc m (fun _ => Bool) p.1 p.2
          invFun := fun β => (Fin.init β, β (Fin.last m))
          left_inv := fun p => Prod.ext (by funext i; simp [Fin.init_snoc]) (by simp [Fin.snoc_last])
          right_inv := fun β => Fin.snoc_init_self β }
      rw [← Equiv.prod_comp eSnoc, Fintype.prod_prod_type, Finset.prod_comm, Fintype.prod_bool]
      simp only [eSnoc, Equiv.coe_fn_mk, mul_comm]
      exact le_refl _
  refine (hstep s (le_refl s)).trans (le_of_eq ?_)
  refine Finset.prod_congr rfl fun ω _ => ?_
  have hconst : (fun ω' : Fin s → Bool => F (fun i => if hi : i.1 < s then ω ⟨i.1, hi⟩ else ω' i)) =
      fun _ => F ω := by
    funext ω'; congr 1; funext i; simp [i.2]
  rw [hconst, gowersIP_const_eq hs, Complex.norm_real,
    Real.norm_of_nonneg (gowersNormPow_nonneg hs (F ω))]

/-! ### Monotonicity, translation invariance, character invariance, and triangle inequality -/

/-- **Gowers monotonicity**: `‖g‖_{U^s}^{2^{s+1}} ≤ ‖g‖_{U^{s+1}}^{2^{s+1}}`, i.e.,
`gowersNormPow s L g ^ 2 ≤ gowersNormPow (s + 1) L g`. -/
theorem gowersNormPow_mono {s L : ℕ} [NeZero L] (hs : 1 ≤ s) (g : ZMod L → ℂ) :
    gowersNormPow s L g ^ 2 ≤ gowersNormPow (s + 1) L g := by
  let F : (Fin (s + 1) → Bool) → ZMod L → ℂ := fun ω x =>
    if ω 0 = false then g x else 1
  have hIP : gowersIP (s + 1) L F = (gowersNormPow s L g : ℂ) := by
    rw [gowersIP_split_coord (0 : Fin (s + 1)) F]
    have h1 : ∀ h' : {i : Fin (s + 1) // i ≠ 0} → ZMod L,
        ((L : ℂ)⁻¹ * ∑ y : ZMod L,
          ∏ ω ∈ Finset.univ.filter (fun ω : Fin (s + 1) → Bool => ω 0 = false),
            conjPow (cubeWeight ω)
              (F (Function.update ω 0 true)
                (y + ∑ i : {i : Fin (s + 1) // i ≠ 0}, if ω i.1 = true then h' i else 0))) = 1 := by
      intro h'
      have hprod1 : ∀ y : ZMod L,
          ∏ ω ∈ Finset.univ.filter (fun ω : Fin (s + 1) → Bool => ω 0 = false),
            conjPow (cubeWeight ω)
              (F (Function.update ω 0 true)
                (y + ∑ i : {i : Fin (s + 1) // i ≠ 0}, if ω i.1 = true then h' i else 0)) = 1 := by
        intro y
        refine Finset.prod_eq_one fun ω _ => ?_
        simp [F, conjPow]
      simp_rw [hprod1]
      have hL0 : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
      simp [ZMod.card, hL0]
    simp_rw [h1, map_one, mul_one]
    rw [← gowersIP_const_eq hs g]
    unfold gowersIP
    have hL0 : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
    -- Reindex `{i : Fin (s + 1) // i ≠ 0} ≃ Fin s` via `Fin.succ`
    let eIdx : Fin s ≃ {i : Fin (s + 1) // i ≠ 0} :=
      { toFun := fun i => ⟨i.succ, Fin.succ_ne_zero i⟩
        invFun := fun j => j.1.pred j.2
        left_inv := fun i => Fin.pred_succ i
        right_inv := fun j => Subtype.ext (Fin.succ_pred j.1 j.2) }
    let eH : (Fin s → ZMod L) ≃ ({i : Fin (s + 1) // i ≠ 0} → ZMod L) :=
      Equiv.arrowCongr eIdx (Equiv.refl _)
    rw [← Equiv.sum_comp eH]
    simp only [Nat.add_sub_cancel]
    have hpow : ((L : ℂ) ^ (s + 1))⁻¹ = ((L : ℂ) ^ s)⁻¹ * (L : ℂ)⁻¹ := by
      rw [pow_succ, mul_inv]
    rw [hpow, mul_assoc]
    congr 1
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun h _ => ?_
    -- Bijection between `Fin s → Bool` and `{ω : Fin (s + 1) → Bool | ω 0 = false}`
    refine Finset.prod_nbij' (fun ω => Fin.tail ω) (fun ω' => Fin.cons false ω') ?_ ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro _ _; simp
    · intro ω hω
      simp only [mem_filter, mem_univ, true_and] at hω
      funext i; refine Fin.cases ?_ ?_ i
      · simp [hω]
      · intro j; simp [Fin.tail]
    · intro ω' _; funext j; simp [Fin.tail]
    · intro ω hω
      simp only [mem_filter, mem_univ, true_and] at hω
      simp only [F, hω, ↓reduceIte]
      have hcw : cubeWeight ω = cubeWeight (Fin.tail ω) := by
        unfold cubeWeight
        refine Finset.card_bij (fun i hi => i.pred (by
          intro h0; subst h0; simp [hω] at hi)) ?_ ?_ ?_
        · intro i hi; simp only [mem_filter, mem_univ, true_and] at hi ⊢
          simpa [Fin.tail] using hi
        · intro i₁ _ i₂ _ heq
          exact Fin.pred_inj.1 heq
        · intro j hj; refine ⟨j.succ, ?_, Fin.pred_succ j⟩
          simp only [mem_filter, mem_univ, true_and] at hj ⊢
          exact hj
      have hdot : (∑ i : {i : Fin (s + 1) // i ≠ 0}, if ω i.1 = true then eH h i else 0) =
          dotZ (Fin.tail ω) h := by
        unfold dotZ
        rw [← Equiv.sum_comp eIdx]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [eIdx, eH, Fin.tail]; rfl
      rw [hcw, hdot]
  have hcs := gowers_cauchy_schwarz (Nat.le_add_left 1 s) F
  rw [hIP, Complex.norm_real, Real.norm_of_nonneg (gowersNormPow_nonneg hs g)] at hcs
  have h1_norm : gowersNormPow (s + 1) L (fun _ => (1 : ℂ)) = 1 := by
    unfold gowersNormPow
    dsimp only
    have hL0 : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
    have hprod1 : ∏ ω : Fin (s + 1) → Bool, conjPow (cubeWeight ω) (1 : ℂ) = 1 := by
      refine Finset.prod_eq_one fun _ _ => ?_
      unfold conjPow
      split_ifs
      · rfl
      · exact map_one _
    have hsum1 : ∑ _x : ZMod L, ∑ _h : Fin (s + 1) → ZMod L,
        ∏ ω : Fin (s + 1) → Bool, conjPow (cubeWeight ω) (1 : ℂ) = (L : ℂ) ^ (s + 2) := by
      simp [hprod1, ZMod.card, pow_succ']
    rw [hsum1, inv_mul_cancel₀ (pow_ne_zero _ hL0)]; rfl
  have hrhs : ∏ ω : Fin (s + 1) → Bool, gowersNormPow (s + 1) L (F ω) =
      gowersNormPow (s + 1) L g ^ (2 ^ s) := by
    have hpt : ∀ ω : Fin (s + 1) → Bool,
        gowersNormPow (s + 1) L (F ω) = if ω 0 = false then gowersNormPow (s + 1) L g else 1 := by
      intro ω; by_cases h0 : ω 0 = false
      · have : F ω = g := by funext x; simp [F, h0]
        simp [h0, this]
      · have : F ω = fun _ => 1 := by funext x; simp [F, h0]
        simp [h0, this, h1_norm]
    simp_rw [hpt]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    congr 1
    have hcard : (Finset.univ.filter (fun ω : Fin (s + 1) → Bool => ω 0 = false)).card =
        (Finset.univ : Finset (Fin s → Bool)).card := by
      refine Finset.card_bij (fun ω _ => Fin.tail ω) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro ω₁ h₁ ω₂ h₂ heq
        simp only [mem_filter, mem_univ, true_and] at h₁ h₂
        funext i; refine Fin.cases ?_ ?_ i
        · rw [h₁, h₂]
        · intro j; exact congr_fun heq j
      · intro ω' _; refine ⟨Fin.cons false ω', by simp, by funext j; simp [Fin.tail]⟩
    rw [hcard]; simp
  rw [hrhs] at hcs
  have hpow2 : gowersNormPow s L g ^ (2 ^ (s + 1)) = (gowersNormPow s L g ^ 2) ^ (2 ^ s) := by
    rw [← pow_mul, mul_comm, ← pow_succ]
  rw [hpow2] at hcs
  by_contra hlt
  push_neg at hlt
  have hnn : 0 ≤ gowersNormPow (s + 1) L g := gowersNormPow_nonneg (by omega) g
  have hstrict : gowersNormPow (s + 1) L g ^ (2 ^ s) < (gowersNormPow s L g ^ 2) ^ (2 ^ s) :=
    pow_lt_pow_left₀ hlt hnn (by positivity)
  linarith

/-- Iterated Gowers monotonicity: for `1 ≤ r ≤ s`, `gowersNormPow r L g ^ (2 ^ (s - r)) ≤ gowersNormPow s L g`. -/
theorem gowersNormPow_mono_iter {r s L : ℕ} [NeZero L] (hr : 1 ≤ r) (hrs : r ≤ s)
    (g : ZMod L → ℂ) :
    gowersNormPow r L g ^ (2 ^ (s - r)) ≤ gowersNormPow s L g := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hrs
  rw [Nat.add_sub_cancel_left]
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := gowersNormPow_mono (by omega : 1 ≤ r + k) g
    have hnn : 0 ≤ gowersNormPow r L g := gowersNormPow_nonneg hr g
    calc gowersNormPow r L g ^ (2 ^ (k + 1))
        = (gowersNormPow r L g ^ (2 ^ k)) ^ 2 := by rw [pow_succ, pow_mul]
      _ ≤ gowersNormPow (r + k) L g ^ 2 := pow_le_pow_left₀ (by positivity) (ih (by omega)) 2
      _ ≤ gowersNormPow (r + k + 1) L g := h1

/-- Translation invariance of `gowersNormPow`. -/
theorem gowersNormPow_translate {s L : ℕ} [NeZero L] (g : ZMod L → ℂ) (a : ZMod L) :
    gowersNormPow s L (fun x => g (x + a)) = gowersNormPow s L g := by
  unfold gowersNormPow
  congr 2
  refine Finset.sum_nbij' (fun x => x + a) (fun y => y - a) ?_ ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro _ _; exact Finset.mem_univ _
  · intro x _; ring
  · intro y _; ring
  · intro x _
    refine Finset.sum_congr rfl fun h _ => Finset.prod_congr rfl fun ω _ => ?_
    congr 2; ring

/-- Linear-character invariance of `gowersNormPow` on `ZMod L` for `s ≥ 2`. -/
theorem gowersNormPow_mul_char {s L : ℕ} [NeZero L] (hs : 2 ≤ s) (ξ : ZMod L) (g : ZMod L → ℂ) :
    gowersNormPow s L (fun x => e (((ξ * x).val : ℝ) / (L : ℝ)) * g x) = gowersNormPow s L g := by
  unfold gowersNormPow
  congr 2
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun h _ => ?_
  simp_rw [conjPow_mul, Finset.prod_mul_distrib]
  have hchar1 : ∏ ω : Fin s → Bool,
      conjPow (cubeWeight ω) (e (((ξ * (x + dotZ ω h)).val : ℝ) / (L : ℝ))) = 1 := by
    -- Express `e((ξ * z).val / L)` using `ξ.val * z.val / L` (same mod 1!)
    have he_val : ∀ z : ZMod L,
        e (((ξ * z).val : ℝ) / (L : ℝ)) = e (((ξ.val : ℝ) * (z.val : ℝ)) / (L : ℝ)) := by
      intro z
      have hmod : (ξ * z).val = (ξ.val * z.val) % L := by
        rw [ZMod.val_mul]
      have hdiv := Nat.div_add_mod (ξ.val * z.val) L
      have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast NeZero.pos L
      have hdiff : ((ξ.val : ℝ) * (z.val : ℝ)) / (L : ℝ) =
          (((ξ * z).val : ℝ) / (L : ℝ)) + (((ξ.val * z.val / L : ℕ) : ℤ) : ℝ) := by
        rw [hmod]
        have hcast : ((ξ.val : ℝ) * (z.val : ℝ)) =
            (L : ℝ) * ((ξ.val * z.val / L : ℕ) : ℝ) + (((ξ.val * z.val) % L : ℕ) : ℝ) := by
          exact_mod_cast hdiv.symm
        have hci : (((ξ.val * z.val / L : ℕ) : ℤ) : ℝ) = ((ξ.val * z.val / L : ℕ) : ℝ) := by norm_cast
        rw [hci]; field_simp [hLpos.ne']; linarith
      rw [hdiff, e_add, e_int, mul_one]
    have he_add_zmod : ∀ a b : ZMod L,
        e (((ξ * (a + b)).val : ℝ) / (L : ℝ)) =
        e (((ξ * a).val : ℝ) / (L : ℝ)) * e (((ξ * b).val : ℝ) / (L : ℝ)) := by
      intro a b
      rw [he_val, he_val, he_val, ← e_add]
      have hmod : (a + b).val = (a.val + b.val) % L := ZMod.val_add a b
      have hdiv := Nat.div_add_mod (a.val + b.val) L
      have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast NeZero.pos L
      have hdiff : ((ξ.val : ℝ) * (a.val : ℝ)) / (L : ℝ) + ((ξ.val : ℝ) * (b.val : ℝ)) / (L : ℝ) =
          ((ξ.val : ℝ) * ((a + b).val : ℝ)) / (L : ℝ) +
          (((ξ.val * ((a.val + b.val) / L) : ℕ) : ℤ) : ℝ) := by
        rw [hmod]
        have hcast : (a.val : ℝ) + (b.val : ℝ) =
            (L : ℝ) * (((a.val + b.val) / L : ℕ) : ℝ) + (((a.val + b.val) % L : ℕ) : ℝ) := by
          exact_mod_cast hdiv.symm
        have hci : (((ξ.val * ((a.val + b.val) / L) : ℕ) : ℤ) : ℝ) = (ξ.val : ℝ) * (((a.val + b.val) / L : ℕ) : ℝ) := by
          norm_cast
        rw [hci]; field_simp [hLpos.ne']; nlinarith
      rw [hdiff, e_add, e_int, mul_one]
    have hprod_e : ∀ (S : Finset (Fin s → Bool)) (φ : (Fin s → Bool) → ℝ),
        ∏ ω ∈ S, e (φ ω) = e (∑ ω ∈ S, φ ω) := by
      intro S φ
      induction S using Finset.induction_on with
      | empty => simp [e_zero]
      | insert a S ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, e_add]
    -- Show each factor is `e((-1)^|ω| * ((ξ*x).val/L + ∑_j (if ω j then (ξ*h j).val/L else 0)))`
    have hfac : ∀ ω : Fin s → Bool,
        conjPow (cubeWeight ω) (e (((ξ * (x + dotZ ω h)).val : ℝ) / (L : ℝ))) =
        e (((-1 : ℝ) ^ cubeWeight ω) *
          (((ξ * x).val : ℝ) / (L : ℝ) +
            ∑ j : Fin s, if ω j = true then ((ξ * h j).val : ℝ) / (L : ℝ) else 0)) := by
      intro ω
      rw [he_add_zmod, conjPow_mul, conjPow_e]
      have hdot_e : ∀ (S : Finset (Fin s)),
          e (((ξ * (∑ j ∈ S, if ω j = true then h j else 0)).val : ℝ) / (L : ℝ)) =
          e (∑ j ∈ S, if ω j = true then ((ξ * h j).val : ℝ) / (L : ℝ) else 0) := by
        intro S
        induction S using Finset.induction_on with
        | empty => simp [e_zero]
        | insert j S hj ih =>
          rw [Finset.sum_insert hj, Finset.sum_insert hj, he_add_zmod, ih, e_add]
          congr 1
          split_ifs
          · rfl
          · simp [e_zero]
      rw [dotZ, hdot_e Finset.univ, conjPow_e, ← e_add]
      congr 1; ring
    simp_rw [hfac, hprod_e]
    -- The exponent sums to 0 since `s ≥ 2`!
    have hexp0 : ∑ ω : Fin s → Bool, (-1 : ℝ) ^ cubeWeight ω *
        (((ξ * x).val : ℝ) / (L : ℝ) +
          ∑ j : Fin s, if ω j = true then ((ξ * h j).val : ℝ) / (L : ℝ) else 0) = 0 := by
      have hsum_alt : ∀ (k : Fin s) (φ : (Fin s → Bool) → ℝ),
          (∀ ω, φ (Function.update ω k true) = φ (Function.update ω k false)) →
          ∑ ω : Fin s → Bool, (-1 : ℝ) ^ cubeWeight ω * φ ω = 0 := by
        intro k φ hφ
        let S0 : Finset (Fin s → Bool) := Finset.univ.filter (fun ω => ω k = false)
        let S1 : Finset (Fin s → Bool) := Finset.univ.filter (fun ω => ω k = true)
        have hdisj : Disjoint S0 S1 := by
          rw [Finset.disjoint_filter]; intro ω _ h0 h1; rw [h0] at h1; exact Bool.false_ne_true h1
        have hunion : S0 ∪ S1 = Finset.univ := by
          ext ω; simp only [S0, S1, mem_union, mem_filter, mem_univ, true_and]; cases ω k <;> simp
        rw [← hunion, Finset.sum_union hdisj]
        have hS1 : ∑ ω ∈ S1, (-1 : ℝ) ^ cubeWeight ω * φ ω =
            ∑ ω ∈ S0, -((-1 : ℝ) ^ cubeWeight ω * φ ω) := by
          refine Finset.sum_nbij' (fun ω => Function.update ω k false)
            (fun ω => Function.update ω k true) ?_ ?_ ?_ ?_ ?_
          · intro _ _; simp [S0]
          · intro _ _; simp [S1]
          · intro ω hω; simp only [S1, mem_filter, mem_univ, true_and] at hω
            funext i
            by_cases hik : i = k
            · subst hik; simp [hω]
            · simp [hik]
          · intro ω hω; simp only [S0, mem_filter, mem_univ, true_and] at hω
            funext i
            by_cases hik : i = k
            · subst hik; simp [hω]
            · simp [hik]
          · intro ω hω
            simp only [S1, mem_filter, mem_univ, true_and] at hω
            have h0 : (Function.update ω k false) k = false := by simp
            have hupd : Function.update (Function.update ω k false) k true = ω := by
              funext i
              by_cases hik : i = k
              · subst hik; simp [hω]
              · simp [hik]
            have hcw : cubeWeight ω = cubeWeight (Function.update ω k false) + 1 := by
              conv_lhs => rw [← hupd]
              exact cubeWeight_update_true _ k h0
            have hφ' : φ ω = φ (Function.update ω k false) := by
              conv_lhs => rw [← hupd]
              rw [hφ (Function.update ω k false)]
              congr 1; funext i
              by_cases hik : i = k
              · subst hik; simp
              · simp [hik]
            rw [hcw, hφ', pow_succ]; ring
        rw [hS1, Finset.sum_neg_distrib, add_neg_cancel]
      simp_rw [mul_add, Finset.sum_add_distrib]
      have h1 : ∑ ω : Fin s → Bool, (-1 : ℝ) ^ cubeWeight ω * (((ξ * x).val : ℝ) / (L : ℝ)) = 0 :=
        hsum_alt ⟨0, by omega⟩ (fun _ => ((ξ * x).val : ℝ) / (L : ℝ)) (fun _ => rfl)
      have h2 : ∑ ω : Fin s → Bool, (-1 : ℝ) ^ cubeWeight ω *
          (∑ j : Fin s, if ω j = true then ((ξ * h j).val : ℝ) / (L : ℝ) else 0) = 0 := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun j _ => ?_
        -- Pick a coordinate `k ≠ j` (exists since `s ≥ 2`!)
        have hk_ex : ∃ k : Fin s, k ≠ j := by
          by_cases hj0 : j = ⟨0, by omega⟩
          · exact ⟨⟨1, by omega⟩, by intro h; rw [hj0] at h; exact absurd (congr_arg Fin.val h) (by norm_num)⟩
          · exact ⟨⟨0, by omega⟩, fun h => hj0 h.symm⟩
        obtain ⟨k, hkj⟩ := hk_ex
        exact hsum_alt k (fun ω => if ω j = true then ((ξ * h j).val : ℝ) / (L : ℝ) else 0)
          (fun ω => by simp [Function.update_of_ne hkj.symm])
      rw [h1, h2, add_zero]
    rw [hexp0, e_zero]
  rw [hchar1, one_mul]

/-- **Gowers triangle inequality for finite sums** (pure `Nat`-power form, zero `rpow`):
if `g x = ∑ ξ ∈ S, c ξ * g_ξ x` and `∀ ξ ∈ S, gowersNormPow s L (g_ξ) ≤ M` (`0 ≤ M`),
then `gowersNormPow s L g ≤ (∑ ξ ∈ S, ‖c ξ‖) ^ (2 ^ s) * M`. -/
theorem gowersNormPow_sum_le {ι : Type*} [DecidableEq ι] {s L : ℕ} [NeZero L] (hs : 1 ≤ s)
    (S : Finset ι) (c : ι → ℂ) (G : ι → ZMod L → ℂ) (M : ℝ) (hM0 : 0 ≤ M)
    (hG : ∀ ξ ∈ S, gowersNormPow s L (G ξ) ≤ M) :
    gowersNormPow s L (fun x => ∑ ξ ∈ S, c ξ * G ξ x) ≤ (∑ ξ ∈ S, ‖c ξ‖) ^ (2 ^ s) * M := by
  have hmultilin :
      gowersIP s L (fun _ => fun x => ∑ ξ ∈ S, c ξ * G ξ x) =
      ∑ ξs ∈ Fintype.piFinset (fun _ : Fin s → Bool => S),
        (∏ ω : Fin s → Bool, conjPow (cubeWeight ω) (c (ξs ω))) *
        gowersIP s L (fun ω => G (ξs ω)) := by
    unfold gowersIP
    have hprod_expand' : ∀ (x : ZMod L) (h : Fin s → ZMod L),
        ∏ ω : Fin s → Bool, conjPow (cubeWeight ω) (∑ ξ ∈ S, c ξ * G ξ (x + dotZ ω h)) =
        ∑ ξs ∈ Fintype.piFinset (fun _ : Fin s → Bool => S),
          (∏ ω : Fin s → Bool, conjPow (cubeWeight ω) (c (ξs ω))) *
          (∏ ω : Fin s → Bool, conjPow (cubeWeight ω) (G (ξs ω) (x + dotZ ω h))) := by
      intro x h
      have hconj_sum : ∀ (ω : Fin s → Bool),
          conjPow (cubeWeight ω) (∑ ξ ∈ S, c ξ * G ξ (x + dotZ ω h)) =
          ∑ ξ ∈ S, conjPow (cubeWeight ω) (c ξ) * conjPow (cubeWeight ω) (G ξ (x + dotZ ω h)) := by
        intro ω
        unfold conjPow; split_ifs
        · rfl
        · rw [map_sum]; refine Finset.sum_congr rfl fun ξ _ => map_mul _ _ _
      simp_rw [hconj_sum]
      rw [Finset.prod_univ_sum (t := fun _ => S)]
      refine Finset.sum_congr rfl fun ξs _ => ?_
      rw [Finset.prod_mul_distrib]
    simp_rw [hprod_expand']
    have hswap1 : ∀ x : ZMod L,
        ∑ h : Fin s → ZMod L, ∑ ξs ∈ Fintype.piFinset (fun _ : Fin s → Bool => S),
          (∏ ω : Fin s → Bool, conjPow (cubeWeight ω) (c (ξs ω))) *
          (∏ ω : Fin s → Bool, conjPow (cubeWeight ω) (G (ξs ω) (x + dotZ ω h))) =
        ∑ ξs ∈ Fintype.piFinset (fun _ : Fin s → Bool => S), ∑ h : Fin s → ZMod L,
          (∏ ω : Fin s → Bool, conjPow (cubeWeight ω) (c (ξs ω))) *
          (∏ ω : Fin s → Bool, conjPow (cubeWeight ω) (G (ξs ω) (x + dotZ ω h))) := by
      intro x; exact Finset.sum_comm
    simp_rw [hswap1]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ξs _ => ?_
    simp_rw [← Finset.mul_sum]
    ring
  have hre : gowersNormPow s L (fun x => ∑ ξ ∈ S, c ξ * G ξ x) =
      (gowersIP s L (fun _ => fun x => ∑ ξ ∈ S, c ξ * G ξ x)).re := rfl
  rw [hre, hmultilin]
  refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
  have hterm_le : ∀ ξs ∈ Fintype.piFinset (fun _ : Fin s → Bool => S),
      ‖(∏ ω : Fin s → Bool, conjPow (cubeWeight ω) (c (ξs ω))) * gowersIP s L (fun ω => G (ξs ω))‖ ≤
      (∏ ω : Fin s → Bool, ‖c (ξs ω)‖) * M := by
    intro ξs hξs
    rw [norm_mul, norm_prod]
    simp_rw [norm_conjPow]
    refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    have hcs := gowers_cauchy_schwarz hs (fun ω => G (ξs ω))
    have hprodM : ∏ ω : Fin s → Bool, gowersNormPow s L (G (ξs ω)) ≤ M ^ (2 ^ s) := by
      have hind : ∀ (T : Finset (Fin s → Bool)), ∏ ω ∈ T, gowersNormPow s L (G (ξs ω)) ≤ M ^ T.card := by
        intro T
        induction T using Finset.induction_on with
        | empty => simp
        | insert a T ha ih =>
          rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
          exact mul_le_mul (hG (ξs a) (Fintype.mem_piFinset.1 hξs a)) ih
            (Finset.prod_nonneg fun ω _ => gowersNormPow_nonneg hs _) hM0
      simpa using hind Finset.univ
    have hpow : ‖gowersIP s L (fun ω => G (ξs ω))‖ ^ (2 ^ s) ≤ M ^ (2 ^ s) := hcs.trans hprodM
    by_contra hlt
    push Not at hlt
    have hstrict : M ^ (2 ^ s) < ‖gowersIP s L (fun ω => G (ξs ω))‖ ^ (2 ^ s) :=
      pow_lt_pow_left₀ hlt hM0 (by positivity)
    linarith
  refine (Finset.sum_le_sum hterm_le).trans ?_
  rw [← Finset.sum_mul]
  have hsum_pi : ∑ ξs ∈ Fintype.piFinset (fun _ : Fin s → Bool => S), ∏ ω : Fin s → Bool, ‖c (ξs ω)‖ =
      (∑ ξ ∈ S, ‖c ξ‖) ^ (2 ^ s) := by
    rw [← Finset.prod_univ_sum (t := fun _ => S) (f := fun _ ξ => ‖c ξ‖)]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  rw [hsum_pi]

/-! ### No-wraparound discrete polynomial phase elimination on small-support cubes -/

/-- Alternating cube sum of any real polynomial of degree `< s` vanishes identically. -/
lemma poly_cube_sum_zero :
    ∀ (s : ℕ) (Q : ℝ[X]), (Q = 0 ∨ Q.natDegree < s) → ∀ (x : ℝ) (h : Fin s → ℝ),
      ∑ ω : Fin s → Bool, (-1 : ℝ) ^ cubeWeight ω *
        Q.eval (x + ∑ j : Fin s, if ω j = true then h j else 0) = 0 := by
  intro s
  induction s with
  | zero =>
    intro Q hQ _ _
    rcases hQ with rfl | hdeg
    · simp
    · omega
  | succ s ih =>
    intro Q hQ x h
    -- Split `ω` at coordinate `0`: `ω = Fin.cons b₀ ω'`
    have hsplit : (∑ ω : Fin (s + 1) → Bool, (-1 : ℝ) ^ cubeWeight ω *
        Q.eval (x + ∑ j : Fin (s + 1), if ω j = true then h j else 0)) =
        ∑ ω' : Fin s → Bool, (-1 : ℝ) ^ cubeWeight ω' *
          ((Q.comp (X + C (h 0)) - Q).eval (x + ∑ j : Fin s, if ω' j = true then h j.succ else 0)) * (-1) := by
      rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (s + 1) => Bool))]
      rw [Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ω' _ => ?_
      have hcw_f : cubeWeight (@Fin.cons s (fun _ => Bool) false ω') = cubeWeight ω' := by
        unfold cubeWeight
        refine Finset.card_bij (fun i hi => i.pred (by intro h0; subst h0; simp at hi)) ?_ ?_ ?_
        · intro i hi; simp only [mem_filter, mem_univ, true_and] at hi ⊢
          have hne : i ≠ 0 := by intro h0; subst h0; simp at hi
          have hi' : (@Fin.cons s (fun _ => Bool) false ω') (i.pred hne).succ = true := by
            rwa [Fin.succ_pred]
          rw [Fin.cons_succ] at hi'; exact hi'
        · intro i₁ _ i₂ _ heq
          exact Fin.pred_inj.1 heq
        · intro j hj; refine ⟨j.succ, ?_, Fin.pred_succ j⟩
          simp only [mem_filter, mem_univ, true_and] at hj ⊢; exact hj
      have hcw_t : cubeWeight (@Fin.cons s (fun _ => Bool) true ω') = cubeWeight ω' + 1 := by
        have hupd : @Fin.cons s (fun _ => Bool) true ω' =
            Function.update (@Fin.cons s (fun _ => Bool) false ω') 0 true := by
          funext i; refine Fin.cases ?_ ?_ i <;> simp
        rw [hupd, cubeWeight_update_true _ 0 (by simp), hcw_f]
      have hsum_f : (∑ j : Fin (s + 1), if (@Fin.cons s (fun _ => Bool) false ω') j = true then h j else 0) =
          ∑ j : Fin s, if ω' j = true then h j.succ else 0 := by
        rw [Fin.sum_univ_succ]; simp
      have hsum_t : (∑ j : Fin (s + 1), if (@Fin.cons s (fun _ => Bool) true ω') j = true then h j else 0) =
          h 0 + ∑ j : Fin s, if ω' j = true then h j.succ else 0 := by
        rw [Fin.sum_univ_succ]; simp
      change (-1 : ℝ) ^ cubeWeight (@Fin.cons s (fun _ => Bool) true ω') *
          Q.eval (x + ∑ j : Fin (s + 1), if (@Fin.cons s (fun _ => Bool) true ω') j = true then h j else 0) +
        (-1 : ℝ) ^ cubeWeight (@Fin.cons s (fun _ => Bool) false ω') *
          Q.eval (x + ∑ j : Fin (s + 1), if (@Fin.cons s (fun _ => Bool) false ω') j = true then h j else 0) = _
      rw [hcw_f, hcw_t, hsum_f, hsum_t, pow_succ]
      simp only [Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_C]
      have harg : x + (h 0 + ∑ j : Fin s, if ω' j = true then h j.succ else 0) =
          (x + ∑ j : Fin s, if ω' j = true then h j.succ else 0) + h 0 := by ring
      rw [harg]; ring
    rw [hsplit]
    have hdeg_diff : (Q.comp (X + C (h 0)) - Q) = 0 ∨ (Q.comp (X + C (h 0)) - Q).natDegree < s := by
      rcases hQ with rfl | hdeg
      · left; simp
      · by_cases h0 : Q.comp (X + C (h 0)) - Q = 0
        · exact Or.inl h0
        · right
          by_cases hQ0 : Q.natDegree = 0
          · exfalso; apply h0
            rw [Polynomial.eq_C_of_natDegree_eq_zero hQ0]; simp
          · have hlt : (Q.comp (X + C (h 0)) - Q).natDegree < Q.natDegree := by
              rw [Polynomial.natDegree_lt_iff_degree_lt h0]
              have hQne : Q ≠ 0 := Polynomial.ne_zero_of_natDegree_gt (Nat.pos_of_ne_zero hQ0)
              have hdeg1 : (Q.comp (X + C (h 0))).degree = Q.degree := by
                rw [Polynomial.degree_comp, Polynomial.degree_X_add_C, mul_one]
                rw [Polynomial.degree_X_add_C]; exact WithBot.coe_pos.2 Nat.one_pos
              have hQcomp_ne : Q.comp (X + C (h 0)) ≠ 0 := by
                intro hcomp; rw [hcomp, Polynomial.degree_zero] at hdeg1
                exact hQne (Polynomial.degree_eq_bot.1 hdeg1.symm)
              have hlc1 : (Q.comp (X + C (h 0))).leadingCoeff = Q.leadingCoeff := by
                have hmon : (X + C (h 0) : ℝ[X]).Monic := Polynomial.monic_X_add_C _
                rw [Polynomial.leadingCoeff_comp (by rw [Polynomial.natDegree_X_add_C]; omega)]
                simp [hmon.leadingCoeff]
              have hsub := Polynomial.degree_sub_lt_left hdeg1 hQcomp_ne hlc1
              rw [hdeg1, Polynomial.degree_eq_natDegree hQne] at hsub
              exact hsub
            omega
    simp_rw [← Finset.sum_mul]
    rw [ih (Q.comp (X + C (h 0)) - Q) hdeg_diff x (fun j => h j.succ), zero_mul]

/-- **No-wraparound discrete polynomial phase elimination**:
if `g : ZMod L → ℂ` is supported on `{v | v.val < B}` with `(s + 1) * B < L`,
then multiplying `g` by `e(Q.eval v.val)` for any `Q : ℝ[X]` with `Q = 0 ∨ Q.natDegree < s`
preserves `gowersNormPow s L g`. -/
theorem gowersNormPow_mul_poly_eq {s L B : ℕ} [NeZero L]
    (hBL : (s + 1) * B < L) (g : ZMod L → ℂ) (hsupp : ∀ v : ZMod L, B ≤ v.val → g v = 0)
    (Q : ℝ[X]) (hQ : Q = 0 ∨ Q.natDegree < s) :
    gowersNormPow s L (fun v => e (Q.eval (v.val : ℝ)) * g v) = gowersNormPow s L g := by
  unfold gowersNormPow
  congr 2
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun h _ => ?_
  by_cases hall : ∀ ω : Fin s → Bool, (x + dotZ ω h).val < B
  · simp_rw [conjPow_mul, Finset.prod_mul_distrib]
    -- Reconstruct integer shifts `hZ j = (x + h j).val - x.val` with no wraparound!
    let xZ : ℤ := (x.val : ℤ)
    let hZ : Fin s → ℤ := fun j => ((x + h j).val : ℤ) - xZ
    have hval_eq : ∀ ω : Fin s → Bool,
        ((x + dotZ ω h).val : ℤ) = xZ + ∑ j : Fin s, if ω j = true then hZ j else 0 := by
      intro ω
      have hcast_hj : ∀ j : Fin s, (hZ j : ZMod L) = h j := by
        intro j; simp [hZ, xZ]
      have hmod_eq : ((xZ + ∑ j : Fin s, if ω j = true then hZ j else 0 : ℤ) : ZMod L) =
          (((x + dotZ ω h).val : ℤ) : ZMod L) := by
        simp only [Int.cast_add, Int.cast_sum, Int.cast_natCast, ZMod.natCast_zmod_val, xZ]
        unfold dotZ
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs
        · exact hcast_hj j
        · simp
      have hdvd : (L : ℤ) ∣ (xZ + ∑ j : Fin s, if ω j = true then hZ j else 0) - ((x + dotZ ω h).val : ℤ) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, hmod_eq, sub_self]
      have hxB : x.val < B := by
        have := hall (fun _ => false); simpa [dotZ] using this
      have hhjB : ∀ j : Fin s, |hZ j| < (B : ℤ) := by
        intro j
        have h1 : (x + h j).val < B := by
          have := hall (fun i => decide (i = j))
          have hdot1 : dotZ (fun i => decide (i = j)) h = h j := by
            unfold dotZ; simp
          rwa [hdot1] at this
        simp only [hZ, xZ, abs_lt]; constructor <;> omega
      have hsumB : |∑ j : Fin s, if ω j = true then hZ j else 0| ≤ (s : ℤ) * (B : ℤ) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ j : Fin s, |if ω j = true then hZ j else 0|
            ≤ ∑ _j : Fin s, (B : ℤ) := by
              refine Finset.sum_le_sum fun j _ => ?_
              split_ifs
              · exact le_of_lt (hhjB j)
              · simp
          _ = (s : ℤ) * (B : ℤ) := by simp
      have hωB : (x + dotZ ω h).val < B := hall ω
      have hdiff_lt : |(xZ + ∑ j : Fin s, if ω j = true then hZ j else 0) - ((x + dotZ ω h).val : ℤ)| < (L : ℤ) := by
        have hBLZ : ((s + 1 : ℕ) : ℤ) * (B : ℤ) < (L : ℤ) := by exact_mod_cast hBL
        have h1 : |xZ - ((x + dotZ ω h).val : ℤ)| < (B : ℤ) := by
          rw [abs_lt]; constructor <;> omega
        have htri : |(xZ + ∑ j : Fin s, if ω j = true then hZ j else 0) - ((x + dotZ ω h).val : ℤ)| ≤
            |xZ - ((x + dotZ ω h).val : ℤ)| + |∑ j : Fin s, if ω j = true then hZ j else 0| := by
          have : (xZ + ∑ j : Fin s, if ω j = true then hZ j else 0) - ((x + dotZ ω h).val : ℤ) =
              (xZ - ((x + dotZ ω h).val : ℤ)) + (∑ j : Fin s, if ω j = true then hZ j else 0) := by ring
          rw [this]; exact abs_add_le _ _
        push_cast at hBLZ
        linarith
      have hzero : (xZ + ∑ j : Fin s, if ω j = true then hZ j else 0) - ((x + dotZ ω h).val : ℤ) = 0 := by
        obtain ⟨q, hq⟩ := hdvd
        by_contra hne
        have hqne : q ≠ 0 := by intro hq0; apply hne; rw [hq, hq0, mul_zero]
        have h1 : (1 : ℤ) ≤ |q| := Int.one_le_abs hqne
        have h2 : (L : ℤ) ≤ |(L : ℤ) * q| := by
          rw [abs_mul, abs_of_nonneg (by omega : (0 : ℤ) ≤ L)]
          nlinarith
        rw [← hq] at h2; omega
      linarith
    have hphase1 : ∏ ω : Fin s → Bool, conjPow (cubeWeight ω) (e (Q.eval ((x + dotZ ω h).val : ℝ))) = 1 := by
      simp_rw [conjPow_e]
      have hprod_e : ∀ (S : Finset (Fin s → Bool)) (φ : (Fin s → Bool) → ℝ),
          ∏ ω ∈ S, e (φ ω) = e (∑ ω ∈ S, φ ω) := by
        intro S φ
        induction S using Finset.induction_on with
        | empty => simp [e_zero]
        | insert a S ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, e_add]
      rw [hprod_e]
      have harg : ∀ ω : Fin s → Bool,
          ((x + dotZ ω h).val : ℝ) = (xZ : ℝ) + ∑ j : Fin s, if ω j = true then (hZ j : ℝ) else 0 := by
        intro ω
        have h1 : (((x + dotZ ω h).val : ℤ) : ℝ) =
            ((xZ + ∑ j : Fin s, if ω j = true then hZ j else 0 : ℤ) : ℝ) := by
          exact_mod_cast hval_eq ω
        simpa [Int.cast_sum, apply_ite] using h1
      simp_rw [harg]
      rw [poly_cube_sum_zero s Q hQ (xZ : ℝ) (fun j => (hZ j : ℝ)), e_zero]
    rw [hphase1, one_mul]
  · push_neg at hall
    obtain ⟨ω₀, hω₀⟩ := hall
    have hg0 : g (x + dotZ ω₀ h) = 0 := hsupp _ hω₀
    have hL0 : ∏ ω : Fin s → Bool, conjPow (cubeWeight ω) (e (Q.eval ((x + dotZ ω h).val : ℝ)) * g (x + dotZ ω h)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ ω₀) (by simp [hg0, conjPow])
    have hR0 : ∏ ω : Fin s → Bool, conjPow (cubeWeight ω) (g (x + dotZ ω h)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ ω₀) (by simp [hg0, conjPow])
    rw [hL0, hR0]

/-! ### Carry-Array Terminal Cube Bound (Paper 4 Appendix F, lines 829–838) -/

/-- **Carry-Array Terminal Cube Bound (Paper 4 Appendix F, lines 829–838)**:
for ANY `K' ≥ 1`, ANY carry array `c : (Fin K' → Bool) → ZMod L`, and ANY `f : ZMod L → ℂ`,
the squared average over `h ∈ (ZMod L)^{K'}` of the shifted cube-sum norm is bounded by
`gowersNormPow (K' + 1) L f`.
Combined with `Q11602.cyclic_digit_cube_power_saving` at `t = K' + 1`, this unconditionally closes
the terminal `(K' + r)`-cube step of `lem:dual-insert` for ALL `d ≥ 2` and `d = 1` pair. -/
theorem carry_array_cube_bound {K' L : ℕ} [NeZero L]
    (c : (Fin K' → Bool) → ZMod L) (f : ZMod L → ℂ) :
    (((L : ℝ) ^ K')⁻¹ * ∑ h : Fin K' → ZMod L,
      ‖(L : ℂ)⁻¹ * ∑ v : ZMod L,
        ∏ ω : Fin K' → Bool, conjPow (cubeWeight ω) (f (v + dotZ ω h + c ω))‖) ^ 2
      ≤ gowersNormPow (K' + 1) L f := by
  let S : (Fin K' → ZMod L) → ℝ := fun h =>
    ‖(L : ℂ)⁻¹ * ∑ v : ZMod L,
      ∏ ω : Fin K' → Bool, conjPow (cubeWeight ω) (f (v + dotZ ω h + c ω))‖
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast NeZero.pos L
  -- Step 1: Cauchy-Schwarz over `h : Fin K' → ZMod L`
  have hcs1 : (((L : ℝ) ^ K')⁻¹ * ∑ h : Fin K' → ZMod L, S h) ^ 2 ≤
      ((L : ℝ) ^ K')⁻¹ * ∑ h : Fin K' → ZMod L, (S h) ^ 2 := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin K' → ZMod L))
      (fun _ => (1 : ℝ)) S
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      ZMod.card, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow] at h1
    rw [mul_pow]
    have hLKpos : (0 : ℝ) < (L : ℝ) ^ K' := pow_pos hLpos K'
    calc (((L : ℝ) ^ K')⁻¹) ^ 2 * (∑ h, S h) ^ 2
        ≤ (((L : ℝ) ^ K')⁻¹) ^ 2 * ((L : ℝ) ^ K' * ∑ h, S h ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      _ = ((L : ℝ) ^ K')⁻¹ * ∑ h, S h ^ 2 := by field_simp [hLKpos.ne']
  -- Step 2: Identify `((L : ℝ)^K')⁻¹ * ∑ h, (S h)^2` with `(gowersIP (K' + 1) L F).re`
  let F : (Fin (K' + 1) → Bool) → ZMod L → ℂ := fun ω v => f (v + c (Fin.tail ω))
  have hIP_eq : gowersIP (K' + 1) L F = ((((L : ℝ) ^ K')⁻¹ * ∑ h : Fin K' → ZMod L, (S h) ^ 2 : ℝ) : ℂ) := by
    rw [gowersIP_split_coord (0 : Fin (K' + 1)) F]
    simp only [Nat.add_sub_cancel]
    let eIdx : Fin K' ≃ {i : Fin (K' + 1) // i ≠ 0} :=
      { toFun := fun i => ⟨i.succ, Fin.succ_ne_zero i⟩
        invFun := fun j => j.1.pred j.2
        left_inv := fun i => Fin.pred_succ i
        right_inv := fun j => Subtype.ext (Fin.succ_pred j.1 j.2) }
    let eH : (Fin K' → ZMod L) ≃ ({i : Fin (K' + 1) // i ≠ 0} → ZMod L) :=
      Equiv.arrowCongr eIdx (Equiv.refl _)
    rw [← Equiv.sum_comp eH]
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun h _ => ?_
    have hA : (L : ℂ)⁻¹ * ∑ x : ZMod L,
        ∏ ω ∈ Finset.univ.filter (fun ω : Fin (K' + 1) → Bool => ω 0 = false),
          conjPow (cubeWeight ω)
            (F ω (x + ∑ i : {i : Fin (K' + 1) // i ≠ 0}, if ω i.1 = true then eH h i else 0)) =
        (L : ℂ)⁻¹ * ∑ v : ZMod L,
          ∏ ω' : Fin K' → Bool, conjPow (cubeWeight ω') (f (v + dotZ ω' h + c ω')) := by
      congr 1
      refine Finset.sum_congr rfl fun x _ => ?_
      refine Finset.prod_nbij' (fun ω => Fin.tail ω) (fun ω' => Fin.cons false ω') ?_ ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro _ _; simp
      · intro ω hω
        simp only [mem_filter, mem_univ, true_and] at hω
        funext i
        refine Fin.cases ?_ ?_ i
        · simp [hω]
        · intro j; simp [Fin.tail]
      · intro ω' _; funext j; simp [Fin.tail]
      · intro ω hω
        simp only [mem_filter, mem_univ, true_and] at hω
        have hcw : cubeWeight ω = cubeWeight (Fin.tail ω) := by
          unfold cubeWeight
          refine Finset.card_bij (fun i hi => i.pred (by intro h0; subst h0; simp [hω] at hi)) ?_ ?_ ?_
          · intro i hi; simp only [mem_filter, mem_univ, true_and] at hi ⊢
            simpa [Fin.tail] using hi
          · intro i₁ _ i₂ _ heq
            exact Fin.pred_inj.1 heq
          · intro j hj; refine ⟨j.succ, ?_, Fin.pred_succ j⟩
            simp only [mem_filter, mem_univ, true_and] at hj ⊢; exact hj
        have hdot : (∑ i : {i : Fin (K' + 1) // i ≠ 0}, if ω i.1 = true then eH h i else 0) =
            dotZ (Fin.tail ω) h := by
          unfold dotZ; rw [← Equiv.sum_comp eIdx]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp [eIdx, eH, Fin.tail]; rfl
        rw [hcw, hdot]
    have hB : (L : ℂ)⁻¹ * ∑ y : ZMod L,
        ∏ ω ∈ Finset.univ.filter (fun ω : Fin (K' + 1) → Bool => ω 0 = false),
          conjPow (cubeWeight ω)
            (F (Function.update ω 0 true)
              (y + ∑ i : {i : Fin (K' + 1) // i ≠ 0}, if ω i.1 = true then eH h i else 0)) =
        (L : ℂ)⁻¹ * ∑ v : ZMod L,
          ∏ ω' : Fin K' → Bool, conjPow (cubeWeight ω') (f (v + dotZ ω' h + c ω')) := by
      have htail : ∀ ω : Fin (K' + 1) → Bool, Fin.tail (Function.update ω 0 true) = Fin.tail ω := by
        intro ω; funext j; simp [Fin.tail, Fin.succ_ne_zero]
      have hFeq : ∀ ω x, F (Function.update ω 0 true) x = F ω x := by
        intro ω x; simp [F, htail]
      simp_rw [hFeq]; exact hA
    rw [hA, hB, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast; rfl
  -- Step 3: Apply Gowers-Cauchy-Schwarz + translation invariance!
  have hcs2 := gowers_cauchy_schwarz (Nat.le_add_left 1 K') F
  have hrhs : ∏ ω : Fin (K' + 1) → Bool, gowersNormPow (K' + 1) L (F ω) =
      gowersNormPow (K' + 1) L f ^ (2 ^ (K' + 1)) := by
    have htr : ∀ ω : Fin (K' + 1) → Bool, gowersNormPow (K' + 1) L (F ω) = gowersNormPow (K' + 1) L f :=
      fun ω => gowersNormPow_translate f (c (Fin.tail ω))
    simp_rw [htr]
    simp [Finset.prod_const]
  rw [hIP_eq, Complex.norm_real,
    Real.norm_of_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)),
    hrhs] at hcs2
  have hle : ((L : ℝ) ^ K')⁻¹ * ∑ h : Fin K' → ZMod L, (S h) ^ 2 ≤ gowersNormPow (K' + 1) L f := by
    by_contra hlt
    push_neg at hlt
    have hnn : 0 ≤ gowersNormPow (K' + 1) L f := gowersNormPow_nonneg (by omega) f
    have hstrict : gowersNormPow (K' + 1) L f ^ (2 ^ (K' + 1)) <
        (((L : ℝ) ^ K')⁻¹ * ∑ h : Fin K' → ZMod L, (S h) ^ 2) ^ (2 ^ (K' + 1)) :=
      pow_lt_pow_left₀ hlt hnn (by positivity)
    linarith
  exact hcs1.trans hle

end Q11602Gowers

#print axioms Q11602Gowers.gowers_cauchy_schwarz
#print axioms Q11602Gowers.gowersNormPow_mono_iter
#print axioms Q11602Gowers.gowersNormPow_mul_char
#print axioms Q11602Gowers.gowersNormPow_sum_le
#print axioms Q11602Gowers.gowersNormPow_mul_poly_eq
#print axioms Q11602Gowers.carry_array_cube_bound
