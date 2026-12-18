import Mathlib
import DigitSums.H1A.Spec
import DigitSums.H1A.InternalSpecs
/-!
# H1 §2 Random Restriction Lemma (`D40dRestriction`)

Proves `DigitSums.H1A.InternalSpecs.lem_restriction` unconditionally from `DigitSums.H1A.InternalSpecs.lem_mass`
(H1 Lemma `lem:restriction`, lines 906–912).

## Proof architecture (pure finite combinatorics + elementary `exp` bounds)
1. **Non-negativity & Lipschitz/monotonicity of `Lcost j (restrictUnits unitOf R P)`**:
   From `DigitSums.H1A.InternalSpecs.lem_mass`, `Lcost j` is non-negative, monotone under `R ⊆ R'`
   (via affine pullback), and increases by at most `B = b * log 2` when adding a
   single unit `u` (via `zeroBits`).
2. **Thinning monotonicity**:
   If `q' u ≤ q u ≤ 1` for all `u`, then for any monotone function `F : Finset (Fin r) → ℝ`,
   `E_{q'}[F] ≤ E_q[F]` (proved by induction on `r` via splitting on `Fin.last`).
   This both reduces `q u ≥ p` to constant `p` (for `F(R) = -exp(-Lcost j (P_R))`)
   and compares `Bernoulli(m / k)` to `Bernoulli(p / 2)` when `m / k ≤ p / 2`.
3. **Coloring + Möbius inversion lower bound**:
   Let `k := Nat.ceil (2 * j / p)`. For every coloring `col : Fin r → Fin k`,
   Möbius inversion on the `k` color classes writes `P` as a signed sum of
   `K := ∑_{V ⊆ Fin k, |V| ≤ j} 2^|V|` restrictions `restrictUnits unitOf (col⁻¹(W)) P`
   with `|W| ≤ j`. Averaging over all `k^r` colorings and using thinning monotonicity
   (`|W| / k ≤ j / k ≤ p / 2`) yields
   `Lcost j P ≤ K * E_{p/2}[Lcost j (P_R)]`.
4. **Tensorized exponential-moment bound**:
   With `α := min 1 (1 / (2 * b * log 2))`, induction on `r` using the 1-bit inequality
   `(1 - p) + p * exp(-u) ≤ exp(-p * u / 2)` for `u ∈ [0, 1/2]` gives
   `E_p[exp(-α * Lcost j (P_R))] ≤ exp(-α * E_{p/2}[Lcost j (P_R)])`.
   Chaining Steps 1–4 proves `DigitSums.H1A.InternalSpecs.lem_restriction` with explicit constant
   `c = α / K > 0` (even with prefactor `1 ≤ 2`).
-/

namespace D40dRestriction

open Finset DigitSums.H1A.Spec DigitSums.H1A.InternalSpecs
open scoped BigOperators Classical

noncomputable section

/-! ## Section 1: Elementary `Lcost` and `degreeLE` properties from `DigitSums.H1A.InternalSpecs.lem_mass` -/

lemma degreeLE_zero_of_const {n : ℕ} (c : AddCircle (1 : ℝ)) :
    degreeLE 0 (fun _ : Word n => c) := fun _ _ => rfl

lemma degreeLE_succ {n j : ℕ} {P : Phase n} (hP : degreeLE j P) :
    degreeLE (j + 1) P := by
  induction j generalizing P with
  | zero => intro h x y; simp [hP (x + h) x, hP (y + h) y]
  | succ j ih => intro h; exact ih (hP h)

lemma degreeLE_le {n j₁ j₂ : ℕ} (h : j₁ ≤ j₂) {P : Phase n} (hP : degreeLE j₁ P) :
    degreeLE j₂ P := by
  induction h with
  | refl => exact hP
  | step _ ih => exact degreeLE_succ ih

lemma degreeLE_add {n j : ℕ} {P Q : Phase n} (hP : degreeLE j P) (hQ : degreeLE j Q) :
    degreeLE j (fun x => P x + Q x) := by
  induction j generalizing P Q with
  | zero => intro x y; show P x + Q x = P y + Q y; rw [hP x y, hQ x y]
  | succ j ih =>
    intro h
    have : (fun x => P (x + h) + Q (x + h) - (P x + Q x)) =
        fun x => (P (x + h) - P x) + (Q (x + h) - Q x) := by ext x; abel
    rw [this]; exact ih (hP h) (hQ h)

lemma degreeLE_neg {n j : ℕ} {P : Phase n} (hP : degreeLE j P) :
    degreeLE j (fun x => -P x) := by
  induction j generalizing P with
  | zero => intro x y; show -P x = -P y; rw [hP x y]
  | succ j ih =>
    intro h
    have : (fun x => -P (x + h) - -P x) = fun x => -(P (x + h) - P x) := by ext x; abel
    rw [this]; exact ih (hP h)

lemma degreeLE_zsmul {n j : ℕ} (k : ℤ) {P : Phase n} (hP : degreeLE j P) :
    degreeLE j (fun x => k • P x) := by
  induction k using Int.induction_on with
  | zero =>
    exact degreeLE_le (Nat.zero_le j) (fun _ _ => by simp)
  | succ m ih =>
    have : (fun x => ((m : ℤ) + 1) • P x) = fun x => (m : ℤ) • P x + P x := by
      ext x; rw [add_zsmul, one_zsmul]
    rw [this]; exact degreeLE_add ih hP
  | pred m ih =>
    have : (fun x => (-(m : ℤ) - 1) • P x) = fun x => (-(m : ℤ)) • P x + (-P x) := by
      ext x; rw [sub_zsmul, one_zsmul]; try abel
    rw [this]; exact degreeLE_add ih (degreeLE_neg hP)

lemma degreeLE_sum {n j : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Phase n)
    (hf : ∀ i ∈ s, degreeLE j (f i)) :
    degreeLE j (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact degreeLE_le (Nat.zero_le j) (degreeLE_zero_of_const 0)
  | insert a s ha ih =>
    have : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [this]
    exact degreeLE_add (hf a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

lemma degreeLE_affine {m n j : ℕ} (T : Word m →ₗ[ZMod 2] Word n) (v : Word n)
    {P : Phase n} (hP : degreeLE j P) :
    degreeLE j (fun y => P (T y + v)) := by
  induction j generalizing P with
  | zero => intro x y; exact hP _ _
  | succ j ih =>
    intro h
    have : (fun y => P (T (y + h) + v) - P (T y + v)) =
        fun y => (fun z => P (z + T h) - P z) (T y + v) := by
      ext y; rw [map_add]; congr 2; abel
    rw [this]; exact ih (hP (T h))

/-- Linear map zeroing coordinates in `S : Finset (Fin n)`. -/
def zeroBitsLin {n : ℕ} (S : Finset (Fin n)) : Word n →ₗ[ZMod 2] Word n where
  toFun x i := if i ∈ S then 0 else x i
  map_add' x y := by ext i; by_cases h : i ∈ S <;> simp [h]
  map_smul' c x := by ext i; by_cases h : i ∈ S <;> simp [h]

lemma zeroBits_eq_lin {n : ℕ} (S : Finset (Fin n)) (P : Phase n) :
    zeroBits S P = fun x => P (zeroBitsLin S x + 0) := by
  ext x; simp [zeroBits, zeroBitsLin]

lemma degreeLE_zeroBits {n j : ℕ} (S : Finset (Fin n)) {P : Phase n} (hP : degreeLE j P) :
    degreeLE j (zeroBits S P) := by
  rw [zeroBits_eq_lin]
  exact degreeLE_affine (zeroBitsLin S) 0 hP

lemma degreeLE_restrictUnits {n r j : ℕ} (unitOf : Fin n → Fin r) (R : Finset (Fin r))
    {P : Phase n} (hP : degreeLE j P) :
    degreeLE j (restrictUnits unitOf R P) :=
  degreeLE_zeroBits _ hP

lemma Lcost_zero_eq_zero {n j : ℕ} (hj : 2 ≤ j) (hmass : DigitSums.H1A.InternalSpecs.lem_mass) :
    Lcost j (0 : Phase n) = 0 := by
  have h0deg : degreeLE j (0 : Phase n) := degreeLE_le (Nat.zero_le j) (degreeLE_zero_of_const 0)
  have h0deg' : degreeLE (j - 1) (0 : Phase n) := degreeLE_le (Nat.zero_le _) (degreeLE_zero_of_const 0)
  have hle : Real.exp (Lcost j (0 : Phase n)) ≤ 1 := by
    have hmin := (hmass.1 n j hj (0 : Phase n) h0deg).1 {0} (fun _ => 1) (fun _ => (0 : Phase n))
      (fun _ _ => h0deg') (fun x => by simp [phaseVal])
    simpa using hmin
  have hnonpos : Lcost j (0 : Phase n) ≤ 0 := by
    by_contra hpos; push_neg at hpos
    linarith [Real.one_lt_exp_iff.mpr hpos]
  have hsub := (hmass.2 n j hj).1 (0 : Phase n) (0 : Phase n) h0deg h0deg
  have hz0 : (fun x => (0 : Phase n) x + (0 : Phase n) x) = (0 : Phase n) := by ext x; simp
  rw [hz0] at hsub
  have hnonneg : 0 ≤ Lcost j (0 : Phase n) := by linarith
  exact le_antisymm hnonpos hnonneg

lemma Lcost_nonneg {n j : ℕ} (hj : 2 ≤ j) (hmass : DigitSums.H1A.InternalSpecs.lem_mass)
    {P : Phase n} (hP : degreeLE j P) :
    0 ≤ Lcost j P := by
  have hneg : degreeLE j (fun x => -P x) := degreeLE_neg hP
  have hsub := (hmass.2 n j hj).1 P (fun x => -P x) hP hneg
  have hsum0 : (fun x => P x + -P x) = (0 : Phase n) := by ext x; simp
  rw [hsum0, Lcost_zero_eq_zero hj hmass, (hmass.2 n j hj).2.1 P hP] at hsub
  linarith

lemma Lcost_sum_le {n j : ℕ} (hj : 2 ≤ j) (hmass : DigitSums.H1A.InternalSpecs.lem_mass)
    {ι : Type*} (s : Finset ι) (f : ι → Phase n) (hf : ∀ i ∈ s, degreeLE j (f i)) :
    Lcost j (fun x => ∑ i ∈ s, f i x) ≤ ∑ i ∈ s, Lcost j (f i) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have : (fun _ : Word n => (0 : AddCircle (1 : ℝ))) = (0 : Phase n) := rfl
    rw [this, Lcost_zero_eq_zero hj hmass]
  | insert a s ha ih =>
    have hrew : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hrew, Finset.sum_insert ha]
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs := degreeLE_sum s f (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have h1 := (hmass.2 n j hj).1 (f a) (fun x => ∑ i ∈ s, f i x) hfa hfs
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    linarith

lemma Lcost_restrictUnits_mono {n r j : ℕ} (hj : 2 ≤ j) (hmass : DigitSums.H1A.InternalSpecs.lem_mass)
    (unitOf : Fin n → Fin r) {R₁ R₂ : Finset (Fin r)} (hsub : R₁ ⊆ R₂)
    {P : Phase n} (hP : degreeLE j P) :
    Lcost j (restrictUnits unitOf R₁ P) ≤ Lcost j (restrictUnits unitOf R₂ P) := by
  have hcomp : restrictUnits unitOf R₁ P =
      fun x => restrictUnits unitOf R₂ P
        (zeroBitsLin (Finset.univ.filter (fun i : Fin n => unitOf i ∉ R₁)) x + 0) := by
    ext x
    unfold restrictUnits zeroBits zeroBitsLin
    simp only [LinearMap.coe_mk, AddHom.coe_mk, add_zero]
    congr 1; ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h1 : unitOf i ∉ R₁
    · simp [h1]
    · push_neg at h1
      have h2 : unitOf i ∈ R₂ := hsub h1
      simp [h1, h2]
  rw [hcomp]
  exact (hmass.2 n j hj).2.2.2.1 n (restrictUnits unitOf R₂ P)
    (zeroBitsLin (Finset.univ.filter (fun i : Fin n => unitOf i ∉ R₁))) 0
    (degreeLE_restrictUnits unitOf R₂ hP)

lemma Lcost_restrictUnits_insert_le {n r j b : ℕ} (hj : 2 ≤ j) (hmass : DigitSums.H1A.InternalSpecs.lem_mass)
    (unitOf : Fin n → Fin r)
    (hb : ∀ u : Fin r, (Finset.univ.filter (fun i : Fin n => unitOf i = u)).card ≤ b)
    (R : Finset (Fin r)) (u : Fin r) {P : Phase n} (hP : degreeLE j P) :
    Lcost j (restrictUnits unitOf (insert u R) P) ≤
      Lcost j (restrictUnits unitOf R P) + (b : ℝ) * Real.log 2 := by
  by_cases hu : u ∈ R
  · rw [Finset.insert_eq_of_mem hu]
    have : 0 ≤ (b : ℝ) * Real.log 2 := mul_nonneg (Nat.cast_nonneg b) (le_of_lt (Real.log_pos (by norm_num)))
    linarith
  · set S_u : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => unitOf i = u)
    have hzero_eq : zeroBits S_u (restrictUnits unitOf (insert u R) P) =
        restrictUnits unitOf R P := by
      ext x
      unfold restrictUnits zeroBits
      congr 1; ext i
      simp only [S_u, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, not_or]
      by_cases hi : unitOf i = u
      · simp [hi, hu]
      · simp [hi]
    have hz := (hmass.2 n j hj).2.2.2.2 (restrictUnits unitOf (insert u R) P) S_u
      (degreeLE_restrictUnits unitOf (insert u R) hP)
    rw [hzero_eq] at hz
    have hcard : (S_u.card : ℝ) * Real.log 2 ≤ (b : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hb u) (le_of_lt (Real.log_pos (by norm_num)))
    linarith

/-! ## Section 2: Product probability `prodProb` splitting and thinning monotonicity -/

/-- Pull a subset `R : Finset (Fin (r + 1))` back to `Fin r` via `Fin.castSuccEmb`,
and embed `R₀ : Finset (Fin r)` into `Finset (Fin (r + 1))`. -/
lemma prodProb_sum_succ {r : ℕ} (q : Fin (r + 1) → ℝ) (F : Finset (Fin (r + 1)) → ℝ) :
    ∑ R : Finset (Fin (r + 1)), prodProb (r + 1) q R * F R =
      ∑ R₀ : Finset (Fin r), prodProb r (fun i => q i.castSucc) R₀ *
        ((1 - q (Fin.last r)) * F (R₀.map Fin.castSuccEmb) +
          q (Fin.last r) * F (insert (Fin.last r) (R₀.map Fin.castSuccEmb))) := by
  let E0 := (Finset.univ : Finset (Finset (Fin (r + 1)))).filter (fun R => Fin.last r ∉ R)
  let E1 := (Finset.univ : Finset (Finset (Fin (r + 1)))).filter (fun R => Fin.last r ∈ R)
  have hunion : (Finset.univ : Finset (Finset (Fin (r + 1)))) = E0 ∪ E1 := by
    ext R; simp [E0, E1]; tauto
  have hdisj : Disjoint E0 E1 := by
    rw [Finset.disjoint_left]; intro R h0 h1
    exact (Finset.mem_filter.mp h0).2 (Finset.mem_filter.mp h1).2
  rw [hunion, Finset.sum_union hdisj]
  have hlast_not_map : ∀ R₀ : Finset (Fin r), Fin.last r ∉ R₀.map Fin.castSuccEmb := by
    intro R₀ hmem
    rcases Finset.mem_map.mp hmem with ⟨i, _, hi⟩
    exact Fin.castSucc_ne_last i hi
  have hprod_map0 : ∀ R₀ : Finset (Fin r),
      prodProb (r + 1) q (R₀.map Fin.castSuccEmb) =
        prodProb r (fun i => q i.castSucc) R₀ * (1 - q (Fin.last r)) := by
    intro R₀
    unfold prodProb
    have h1 : ∏ u ∈ R₀.map Fin.castSuccEmb, q u = ∏ i ∈ R₀, q i.castSucc :=
      Finset.prod_map R₀ Fin.castSuccEmb q
    have hsdiff : (Finset.univ : Finset (Fin (r + 1))) \ R₀.map Fin.castSuccEmb =
        insert (Fin.last r) (((Finset.univ : Finset (Fin r)) \ R₀).map Fin.castSuccEmb) := by
      ext u
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_map]
      refine Fin.lastCases ?_ ?_ u
      · simp [hlast_not_map R₀]
      · intro i
        constructor
        · intro hnot; right; refine ⟨i, fun hi => hnot ⟨i, hi, rfl⟩, rfl⟩
        · rintro (heq | ⟨j, hj, heq⟩)
          · exact absurd heq (Fin.castSucc_ne_last i)
          · rintro ⟨k, hk, hk'⟩
            have hji : j = i := Fin.castSucc_injective r heq
            have hki : k = i := Fin.castSucc_injective r hk'
            exact hj (hji ▸ hki ▸ hk)
    have h2 : ∏ u ∈ (Finset.univ : Finset (Fin (r + 1))) \ R₀.map Fin.castSuccEmb, (1 - q u) =
        (1 - q (Fin.last r)) * ∏ i ∈ (Finset.univ : Finset (Fin r)) \ R₀, (1 - q i.castSucc) := by
      rw [hsdiff, Finset.prod_insert (hlast_not_map _), Finset.prod_map]; rfl
    rw [h1, h2]; ring
  have hprod_map1 : ∀ R₀ : Finset (Fin r),
      prodProb (r + 1) q (insert (Fin.last r) (R₀.map Fin.castSuccEmb)) =
        prodProb r (fun i => q i.castSucc) R₀ * q (Fin.last r) := by
    intro R₀
    unfold prodProb
    have h1 : ∏ u ∈ insert (Fin.last r) (R₀.map Fin.castSuccEmb), q u =
        q (Fin.last r) * ∏ i ∈ R₀, q i.castSucc := by
      rw [Finset.prod_insert (hlast_not_map R₀), Finset.prod_map]; rfl
    have hsdiff : (Finset.univ : Finset (Fin (r + 1))) \ insert (Fin.last r) (R₀.map Fin.castSuccEmb) =
        ((Finset.univ : Finset (Fin r)) \ R₀).map Fin.castSuccEmb := by
      ext u
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert, not_or, Finset.mem_map]
      refine Fin.lastCases ?_ ?_ u
      · simp
      · intro i
        constructor
        · rintro ⟨_, hnot⟩; exact ⟨i, fun hi => hnot ⟨i, hi, rfl⟩, rfl⟩
        · rintro ⟨j, hj, heq⟩
          have hji : j = i := Fin.castSucc_injective r heq
          refine ⟨Fin.castSucc_ne_last i, ?_⟩
          rintro ⟨k, hk, hk'⟩
          have hki : k = i := Fin.castSucc_injective r hk'
          exact hj (hji ▸ hki ▸ hk)
    have h2 : ∏ u ∈ (Finset.univ : Finset (Fin (r + 1))) \ insert (Fin.last r) (R₀.map Fin.castSuccEmb),
        (1 - q u) = ∏ i ∈ (Finset.univ : Finset (Fin r)) \ R₀, (1 - q i.castSucc) := by
      rw [hsdiff, Finset.prod_map]; rfl
    rw [h1, h2]; ring
  have hsum0 : ∑ R ∈ E0, prodProb (r + 1) q R * F R =
      ∑ R₀ : Finset (Fin r), prodProb r (fun i => q i.castSucc) R₀ *
        ((1 - q (Fin.last r)) * F (R₀.map Fin.castSuccEmb)) := by
    symm
    refine Finset.sum_bij (fun R₀ _ => R₀.map Fin.castSuccEmb) ?_ ?_ ?_ ?_
    · intro R₀ _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlast_not_map R₀⟩
    · intro R₁ _ R₂ _ heq; exact Finset.map_injective Fin.castSuccEmb heq
    · intro R hR
      have hnot := (Finset.mem_filter.mp hR).2
      refine ⟨Finset.univ.filter (fun i : Fin r => i.castSucc ∈ R), Finset.mem_univ _, ?_⟩
      ext u
      refine Fin.lastCases ?_ ?_ u
      · simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨j, _, heq⟩; exact absurd heq (Fin.castSucc_ne_last j)
        · intro h; exact absurd h hnot
      · intro i
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨j, hj, heq⟩
          have hji : j = i := Fin.castSucc_injective r heq
          subst hji; exact hj
        · intro hi; exact ⟨i, hi, rfl⟩
    · intro R₀ _; rw [hprod_map0 R₀]; ring
  have hsum1 : ∑ R ∈ E1, prodProb (r + 1) q R * F R =
      ∑ R₀ : Finset (Fin r), prodProb r (fun i => q i.castSucc) R₀ *
        (q (Fin.last r) * F (insert (Fin.last r) (R₀.map Fin.castSuccEmb))) := by
    symm
    refine Finset.sum_bij (fun R₀ _ => insert (Fin.last r) (R₀.map Fin.castSuccEmb)) ?_ ?_ ?_ ?_
    · intro R₀ _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self _ _⟩
    · intro R₁ _ R₂ _ heq
      have her := congr_arg (fun S => S.erase (Fin.last r)) heq
      simp only [Finset.erase_insert (hlast_not_map R₁), Finset.erase_insert (hlast_not_map R₂)] at her
      exact Finset.map_injective Fin.castSuccEmb her
    · intro R hR
      have hmem := (Finset.mem_filter.mp hR).2
      refine ⟨Finset.univ.filter (fun i : Fin r => i.castSucc ∈ R), Finset.mem_univ _, ?_⟩
      ext u
      refine Fin.lastCases ?_ ?_ u
      · simp [hmem]
      · intro i
        simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro (heq | ⟨j, hj, heq⟩)
          · exact absurd heq (Fin.castSucc_ne_last i)
          · have hji : j = i := Fin.castSucc_injective r heq
            subst hji; exact hj
        · intro hi; right; exact ⟨i, hi, rfl⟩
    · intro R₀ _; rw [hprod_map1 R₀]; ring
  rw [hsum0, hsum1, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun R₀ _ => by ring

/-- Thinning monotonicity: if `0 ≤ q₁ u ≤ q₂ u ≤ 1` for all `u` and `F` is monotone
(`F R ≤ F (insert u R)`), then `E_{q₁}[F] ≤ E_{q₂}[F]`. -/
lemma prodProb_mono {r : ℕ} (q₁ q₂ : Fin r → ℝ)
    (hq1 : ∀ u, 0 ≤ q₁ u) (hq12 : ∀ u, q₁ u ≤ q₂ u) (hq2 : ∀ u, q₂ u ≤ 1)
    (F : Finset (Fin r) → ℝ) (hF : ∀ R u, F R ≤ F (insert u R)) :
    ∑ R : Finset (Fin r), prodProb r q₁ R * F R ≤
      ∑ R : Finset (Fin r), prodProb r q₂ R * F R := by
  induction r with
  | zero =>
    have huniv : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := by
      ext R; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Finset.eq_empty_of_isEmpty R
    rw [huniv]; simp [prodProb]
  | succ r ih =>
    rw [prodProb_sum_succ q₁ F, prodProb_sum_succ q₂ F]
    have hstep1 : ∀ R₀ : Finset (Fin r),
        (1 - q₁ (Fin.last r)) * F (R₀.map Fin.castSuccEmb) +
          q₁ (Fin.last r) * F (insert (Fin.last r) (R₀.map Fin.castSuccEmb)) ≤
        (1 - q₂ (Fin.last r)) * F (R₀.map Fin.castSuccEmb) +
          q₂ (Fin.last r) * F (insert (Fin.last r) (R₀.map Fin.castSuccEmb)) := by
      intro R₀
      have h1 := hF (R₀.map Fin.castSuccEmb) (Fin.last r)
      have h2 := hq12 (Fin.last r)
      nlinarith
    have hprod_nn : ∀ R₀ : Finset (Fin r), 0 ≤ prodProb r (fun i => q₁ i.castSucc) R₀ := by
      intro R₀; unfold prodProb
      exact mul_nonneg (Finset.prod_nonneg fun i _ => hq1 i.castSucc)
        (Finset.prod_nonneg fun i _ => by linarith [hq12 i.castSucc, hq2 i.castSucc])
    have h1 : ∑ R₀ : Finset (Fin r), prodProb r (fun i => q₁ i.castSucc) R₀ *
          ((1 - q₁ (Fin.last r)) * F (R₀.map Fin.castSuccEmb) +
            q₁ (Fin.last r) * F (insert (Fin.last r) (R₀.map Fin.castSuccEmb))) ≤
        ∑ R₀ : Finset (Fin r), prodProb r (fun i => q₁ i.castSucc) R₀ *
          ((1 - q₂ (Fin.last r)) * F (R₀.map Fin.castSuccEmb) +
            q₂ (Fin.last r) * F (insert (Fin.last r) (R₀.map Fin.castSuccEmb))) :=
      Finset.sum_le_sum fun R₀ _ => mul_le_mul_of_nonneg_left (hstep1 R₀) (hprod_nn R₀)
    refine le_trans h1 ?_
    apply ih (fun i => q₁ i.castSucc) (fun i => q₂ i.castSucc)
      (fun i => hq1 i.castSucc) (fun i => hq12 i.castSucc) (fun i => hq2 i.castSucc)
    intro R₀ u
    have h0 : F (R₀.map Fin.castSuccEmb) ≤ F ((insert u R₀).map Fin.castSuccEmb) := by
      rw [Finset.map_insert]; exact hF _ _
    have h1' : F (insert (Fin.last r) (R₀.map Fin.castSuccEmb)) ≤
        F (insert (Fin.last r) ((insert u R₀).map Fin.castSuccEmb)) := by
      rw [Finset.map_insert, Finset.insert_comm]; exact hF _ _
    have hq2_nn : 0 ≤ q₂ (Fin.last r) := le_trans (hq1 (Fin.last r)) (hq12 (Fin.last r))
    have h1q2_nn : 0 ≤ 1 - q₂ (Fin.last r) := by linarith [hq2 (Fin.last r)]
    nlinarith

/-- Uniform-coloring average of a function of the preimage `col⁻¹(W)` equals the
`prodProb` expectation with retention probability `W.card / k`. -/
lemma avg_coloring_eq_prodProb {r k : ℕ} (hk : 1 ≤ k) (W : Finset (Fin k))
    (F : Finset (Fin r) → ℝ) :
    (∑ col : Fin r → Fin k, F (Finset.univ.filter (fun u => col u ∈ W))) / ((k : ℝ) ^ r) =
      ∑ R : Finset (Fin r), prodProb r (fun _ => (W.card : ℝ) / (k : ℝ)) R * F R := by
  -- Group colorings `col : Fin r → Fin k` by `R = {u | col u ∈ W}`:
  -- Each `R` has exactly `W.card ^ R.card * (k - W.card) ^ (r - R.card)` colorings!
  have hfib : ∑ col : Fin r → Fin k, F (Finset.univ.filter (fun u => col u ∈ W)) =
      ∑ R : Finset (Fin r),
        ((Finset.univ.filter (fun col : Fin r → Fin k =>
          Finset.univ.filter (fun u => col u ∈ W) = R)).card : ℝ) * F R := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun col : Fin r → Fin k =>
      Finset.univ.filter (fun u => col u ∈ W)) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun R _ => ?_
    rw [Finset.sum_congr rfl (fun col hcol => by rw [(Finset.mem_filter.mp hcol).2]),
        Finset.sum_const, nsmul_eq_mul]
  rw [hfib, Finset.sum_div]
  refine Finset.sum_congr rfl fun R _ => ?_
  rw [mul_div_right_comm]; congr 1
  -- Count colorings with preimage `R` via `Fintype.piFinset`
  have hcard : (Finset.univ.filter (fun col : Fin r → Fin k =>
      Finset.univ.filter (fun u => col u ∈ W) = R)).card =
      W.card ^ R.card * (k - W.card) ^ ((Finset.univ : Finset (Fin r)) \ R).card := by
    have hset : Finset.univ.filter (fun col : Fin r → Fin k =>
        Finset.univ.filter (fun u => col u ∈ W) = R) =
        Fintype.piFinset (fun u : Fin r => if u ∈ R then W else Finset.univ \ W) := by
      ext col
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
      constructor
      · intro h u
        have hmem : ∀ u, u ∈ R ↔ col u ∈ W := fun u => by
          rw [← h]; simp
        by_cases hu : u ∈ R
        · rw [if_pos hu]; exact (hmem u).mp hu
        · rw [if_neg hu]
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hW => hu ((hmem u).mpr hW)⟩
      · intro h
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hu' := h u
        by_cases hu : u ∈ R
        · rw [if_pos hu] at hu'; exact ⟨fun _ => hu, fun _ => hu'⟩
        · rw [if_neg hu] at hu'
          have hnW := (Finset.mem_sdiff.mp hu').2
          exact ⟨fun hW => absurd hW hnW, fun hR => absurd hR hu⟩
    have hcsW : ((Finset.univ : Finset (Fin k)) \ W).card = k - W.card := by
      have h0 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ W)
      rw [Finset.card_univ, Fintype.card_fin] at h0; omega
    have hprod : (∏ u ∈ R, (if u ∈ R then W else Finset.univ \ W).card) *
        (∏ u ∈ Rᶜ, (if u ∈ R then W else Finset.univ \ W).card) =
        ∏ u : Fin r, (if u ∈ R then W else Finset.univ \ W).card :=
      Finset.prod_mul_prod_compl R _
    have key1 : ∀ u ∈ R, (if u ∈ R then W else Finset.univ \ W).card = W.card :=
      fun u hu => by rw [if_pos hu]
    have key2 : ∀ u ∈ Rᶜ, (if u ∈ R then W else Finset.univ \ W).card = k - W.card :=
      fun u hu => by rw [if_neg (Finset.mem_compl.mp hu), hcsW]
    rw [hset, Fintype.card_piFinset, ← hprod, Finset.prod_congr rfl key1,
      Finset.prod_congr rfl key2, Finset.prod_const, Finset.prod_const, Finset.compl_eq_univ_sdiff]
  rw [hcard]
  unfold prodProb
  rw [Finset.prod_const, Finset.prod_const]
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hW_le : W.card ≤ k := by simpa using Finset.card_le_univ W
  have h1sub : 1 - (W.card : ℝ) / (k : ℝ) = ((k - W.card : ℕ) : ℝ) / (k : ℝ) := by
    rw [Nat.cast_sub hW_le]; field_simp
  rw [h1sub, div_pow, div_pow, ← mul_div_mul_comm, ← pow_add]
  have hcard_sum : R.card + ((Finset.univ : Finset (Fin r)) \ R).card = r := by
    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ R)
    simpa [add_comm] using this
  rw [hcard_sum]; push_cast <;> ring

/-! ## Section 3: Coloring + Möbius inversion lower bound on `E_{q₀}[Lcost j (P_R)]` -/

/-- Keep coordinates whose unit has color in `V : Finset (Fin k)`. -/
def keepColorSet {n r k : ℕ} (unitOf : Fin n → Fin r) (col : Fin r → Fin k)
    (V : Finset (Fin k)) (x : Word n) : Word n :=
  fun i => if col (unitOf i) ∈ V then x i else 0

lemma restrictUnits_preimage_eq {n r k : ℕ} (unitOf : Fin n → Fin r) (col : Fin r → Fin k)
    (W : Finset (Fin k)) (P : Phase n) (x : Word n) :
    restrictUnits unitOf (Finset.univ.filter (fun u => col u ∈ W)) P x =
      P (keepColorSet unitOf col W x) := by
  unfold restrictUnits zeroBits keepColorSet
  congr 1; ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases h : col (unitOf i) ∈ W <;> simp [h]

/-- Color-class Möbius component `P_V` for `V ⊆ Fin k`. -/
def colorComp {n r k : ℕ} (unitOf : Fin n → Fin r) (col : Fin r → Fin k)
    (V : Finset (Fin k)) (P : Phase n) : Phase n :=
  fun x => ∑ W ∈ V.powerset, (((-1 : ℤ) ^ (V.card - W.card) : ℤ) • P (keepColorSet unitOf col W x))

lemma colorComp_sum {n r k : ℕ} (unitOf : Fin n → Fin r) (col : Fin r → Fin k)
    (P : Phase n) (x : Word n) :
    ∑ V : Finset (Fin k), colorComp unitOf col V P x = P x := by
  unfold colorComp
  have hkeep_univ : keepColorSet unitOf col Finset.univ x = x := by
    ext i; simp [keepColorSet]
  have hswap : ∑ V : Finset (Fin k), ∑ W ∈ V.powerset,
        (((-1 : ℤ) ^ (V.card - W.card) : ℤ) • P (keepColorSet unitOf col W x)) =
      ∑ W : Finset (Fin k),
        (∑ V ∈ (Finset.univ : Finset (Finset (Fin k))).filter (fun V => W ⊆ V),
          ((-1 : ℤ) ^ (V.card - W.card) : ℤ)) • P (keepColorSet unitOf col W x) := by
    simp_rw [Finset.sum_smul]
    apply Finset.sum_comm'
    intro V W; simp [Finset.mem_powerset]
  rw [hswap, Finset.sum_eq_single Finset.univ]
  · have hfilt : (Finset.univ : Finset (Finset (Fin k))).filter (fun V => Finset.univ ⊆ V) =
        {Finset.univ} := by ext V; simp [Finset.univ_subset_iff]
    rw [hfilt, Finset.sum_singleton, Nat.sub_self, pow_zero, one_zsmul, hkeep_univ]
  · intro W _ hne
    have hne_sdiff : (Finset.univ \ W).Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h
      exact hne (Finset.univ_subset_iff.mp h)
    obtain ⟨c₀, hc₀⟩ := hne_sdiff
    have hc₀_not : c₀ ∉ W := (Finset.mem_sdiff.mp hc₀).2
    have hzero : ∑ V ∈ (Finset.univ : Finset (Finset (Fin k))).filter (fun V => W ⊆ V),
        ((-1 : ℤ) ^ (V.card - W.card) : ℤ) = 0 := by
      apply Finset.sum_involution (fun V _ => if c₀ ∈ V then V.erase c₀ else insert c₀ V)
      · intro V hV
        have hWV : W ⊆ V := (Finset.mem_filter.mp hV).2
        have hcardW : W.card ≤ V.card := Finset.card_le_card hWV
        split_ifs with hmem
        · have hlt : W.card < V.card := Finset.card_lt_card
            (Finset.ssubset_iff_subset_ne.mpr ⟨hWV, fun heq => hc₀_not (heq ▸ hmem)⟩)
          rw [Finset.card_erase_of_mem hmem]
          rw [show V.card - W.card = (V.card - 1 - W.card) + 1 by omega, pow_succ]; ring
        · rw [Finset.card_insert_eq_ite, if_neg hmem]
          rw [show V.card + 1 - W.card = (V.card - W.card) + 1 by omega, pow_succ]; ring
      · intro V _ _ heq
        split_ifs at heq with hmem
        · exact Finset.notMem_erase c₀ V (by rw [heq]; exact hmem)
        · exact absurd (heq ▸ Finset.mem_insert_self c₀ V) hmem
      · intro V _
        by_cases hmem : c₀ ∈ V
        · simp [hmem, Finset.insert_erase hmem]
        · simp [hmem, Finset.erase_insert hmem]
      · intro V hV
        have hWV : W ⊆ V := (Finset.mem_filter.mp hV).2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        split_ifs with hmem
        · intro x hx; exact Finset.mem_erase.mpr ⟨fun h => hc₀_not (h ▸ hx), hWV hx⟩
        · exact hWV.trans (Finset.subset_insert c₀ V)
    rw [hzero, zero_zsmul]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma colorComp_vanish_of_gt_deg {n r k d : ℕ} (unitOf : Fin n → Fin r) (col : Fin r → Fin k)
    (V : Finset (Fin k)) (P : Phase n) (hP : degreeLE d P) (hcard : d < V.card) :
    ∀ x : Word n, colorComp unitOf col V P x = 0 := by
  induction d generalizing V P with
  | zero =>
    intro x
    obtain ⟨c₀, hc₀⟩ := Finset.card_pos.mp hcard
    unfold colorComp
    have hconst : ∀ W ∈ V.powerset,
        (((-1 : ℤ) ^ (V.card - W.card) : ℤ) • P (keepColorSet unitOf col W x)) =
        (((-1 : ℤ) ^ (V.card - W.card) : ℤ) • P 0) := fun W _ => by rw [hP _ 0]
    rw [Finset.sum_congr rfl hconst, ← Finset.sum_smul]
    have hzero : ∑ W ∈ V.powerset, ((-1 : ℤ) ^ (V.card - W.card) : ℤ) = 0 := by
      apply Finset.sum_involution (fun W _ => if c₀ ∈ W then W.erase c₀ else insert c₀ W)
      · intro W hW
        have hWV := Finset.mem_powerset.mp hW
        have hle := Finset.card_le_card hWV
        split_ifs with hmem
        · rw [Finset.card_erase_of_mem hmem]
          have h1 : 1 ≤ W.card := Finset.one_le_card.mpr ⟨c₀, hmem⟩
          rw [show V.card - (W.card - 1) = (V.card - W.card) + 1 by omega, pow_succ]; ring
        · rw [Finset.card_insert_eq_ite, if_neg hmem]
          have hlt : W.card < V.card := Finset.card_lt_card
            (Finset.ssubset_iff_subset_ne.mpr ⟨hWV, fun heq => hmem (heq ▸ hc₀)⟩)
          rw [show V.card - W.card = (V.card - (W.card + 1)) + 1 by omega, pow_succ]; ring
      · intro W _ _ heq
        split_ifs at heq with hmem
        · exact Finset.notMem_erase c₀ W (by rw [heq]; exact hmem)
        · exact absurd (heq ▸ Finset.mem_insert_self c₀ W) hmem
      · intro W _
        by_cases hmem : c₀ ∈ W
        · simp [hmem, Finset.insert_erase hmem]
        · simp [hmem, Finset.erase_insert hmem]
      · intro W hW
        have hWV := Finset.mem_powerset.mp hW
        rw [Finset.mem_powerset]
        split_ifs with hmem
        · exact (Finset.erase_subset c₀ W).trans hWV
        · exact Finset.insert_subset hc₀ hWV
    rw [hzero, zero_zsmul]
  | succ d ih =>
    intro x
    obtain ⟨c₀, hc₀⟩ := Finset.card_pos.mp (by omega : 0 < V.card)
    let V' := V.erase c₀
    let h₀ : Word n := keepColorSet unitOf col {c₀} x
    let ΔP : Phase n := fun y => P (y + h₀) - P y
    have hΔP : degreeLE d ΔP := hP h₀
    have hcard' : d < V'.card := by rw [Finset.card_erase_of_mem hc₀]; omega
    have hsplit : colorComp unitOf col V P x = colorComp unitOf col V' ΔP x := by
      unfold colorComp
      have hpow_disj : Disjoint (V'.powerset) (V'.powerset.image (insert c₀)) := by
        rw [Finset.disjoint_left]; intro W h1 h2
        rcases Finset.mem_image.mp h2 with ⟨W', _, rfl⟩
        exact Finset.notMem_erase c₀ V (Finset.mem_powerset.mp h1 (Finset.mem_insert_self c₀ W'))
      have hpow_union : V.powerset = V'.powerset ∪ V'.powerset.image (insert c₀) := by
        ext W; simp only [Finset.mem_powerset, Finset.mem_union, Finset.mem_image]
        constructor
        · intro hWV
          by_cases hmem : c₀ ∈ W
          · right; exact ⟨W.erase c₀, Finset.erase_subset_erase c₀ hWV, Finset.insert_erase hmem⟩
          · left; intro a ha; exact Finset.mem_erase.mpr ⟨fun heq => hmem (heq ▸ ha), hWV ha⟩
        · rintro (h | ⟨W', hW', rfl⟩)
          · exact h.trans (Finset.erase_subset c₀ V)
          · exact Finset.insert_subset hc₀ (hW'.trans (Finset.erase_subset c₀ V))
      rw [hpow_union, Finset.sum_union hpow_disj, Finset.sum_image]
      · rw [add_comm, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun W hW => ?_
        have hWV' := Finset.mem_powerset.mp hW
        have hc₀_notW : c₀ ∉ W := fun h => Finset.notMem_erase c₀ V (hWV' h)
        have hcardV : V.card = V'.card + 1 := by
          rw [Finset.card_erase_of_mem hc₀]; exact (Nat.sub_add_cancel (Finset.one_le_card.mpr ⟨c₀, hc₀⟩)).symm
        have hcard_ins : (insert c₀ W).card = W.card + 1 := by rw [Finset.card_insert_eq_ite, if_neg hc₀_notW]
        have hle : W.card ≤ V'.card := Finset.card_le_card hWV'
        have hexp1 : V.card - (insert c₀ W).card = V'.card - W.card := by omega
        have hexp2 : V.card - W.card = (V'.card - W.card) + 1 := by omega
        have hkeep_add : keepColorSet unitOf col (insert c₀ W) x = keepColorSet unitOf col W x + h₀ := by
          ext i; simp only [Pi.add_apply, keepColorSet, h₀, Finset.mem_insert, Finset.mem_singleton]
          by_cases h1 : col (unitOf i) = c₀
          · have h2 : col (unitOf i) ∉ W := h1 ▸ hc₀_notW
            simp [h1, hc₀_notW]
          · by_cases h2 : col (unitOf i) ∈ W <;> simp [h1, h2]
        rw [hkeep_add, hexp1, hexp2, pow_succ, mul_neg_one, neg_zsmul]
        dsimp only [ΔP]; rw [zsmul_sub]; abel
      · intro W₁ hW₁ W₂ hW₂ heq
        have h1 : c₀ ∉ W₁ := fun h => Finset.notMem_erase c₀ V (Finset.mem_powerset.mp hW₁ h)
        have h2 : c₀ ∉ W₂ := fun h => Finset.notMem_erase c₀ V (Finset.mem_powerset.mp hW₂ h)
        have := congrArg (fun s => s.erase c₀) heq
        simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
    rw [hsplit]
    exact ih V' ΔP hΔP hcard' x

/-- Coloring + Möbius lower bound: for `k ≥ 1` with `j / k ≤ q₀ ≤ 1`,
`Lcost j P ≤ K * E_{q₀}[Lcost j (restrictUnits unitOf R P)]` where `K = ∑_{|V| ≤ j} 2^|V|`. -/
lemma Lcost_le_coloring_expectation {n r j k : ℕ} (hj : 2 ≤ j) (hk : 1 ≤ k)
    (hmass : DigitSums.H1A.InternalSpecs.lem_mass) (unitOf : Fin n → Fin r)
    {q₀ : ℝ} (hq₀_lo : (j : ℝ) / (k : ℝ) ≤ q₀) (hq₀_hi : q₀ ≤ 1)
    {P : Phase n} (hP : degreeLE j P) :
    let K : ℕ := ∑ V ∈ (Finset.univ : Finset (Finset (Fin k))).filter (fun V => V.card ≤ j), 2 ^ V.card
    Lcost j P ≤ (K : ℝ) * ∑ R : Finset (Fin r),
      prodProb r (fun _ => q₀) R * Lcost j (restrictUnits unitOf R P) := by
  intro K
  -- Deterministic bound for each coloring `col : Fin r → Fin k`
  have hdet : ∀ col : Fin r → Fin k,
      Lcost j P ≤ ∑ V ∈ (Finset.univ : Finset (Finset (Fin k))).filter (fun V => V.card ≤ j),
        ∑ W ∈ V.powerset, Lcost j (restrictUnits unitOf (Finset.univ.filter (fun u => col u ∈ W)) P) := by
    intro col
    have hP_eq : P = fun x => ∑ V ∈ (Finset.univ : Finset (Finset (Fin k))).filter (fun V => V.card ≤ j),
        colorComp unitOf col V P x := by
      ext x
      rw [← colorComp_sum unitOf col P x]
      symm
      rw [Finset.sum_subset (Finset.filter_subset _ _)]
      intro V _ hnot
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
      exact colorComp_vanish_of_gt_deg unitOf col V P hP hnot x
    have hcomp_deg : ∀ V : Finset (Fin k), degreeLE j (colorComp unitOf col V P) := by
      intro V; unfold colorComp
      apply degreeLE_sum; intro W _
      apply degreeLE_zsmul
      have hrew : (fun x => P (keepColorSet unitOf col W x)) =
          restrictUnits unitOf (Finset.univ.filter (fun u => col u ∈ W)) P := by
        ext x; exact (restrictUnits_preimage_eq unitOf col W P x).symm
      rw [hrew]; exact degreeLE_restrictUnits _ _ hP
    calc Lcost j P
        = Lcost j (fun x => ∑ V ∈ (Finset.univ : Finset (Finset (Fin k))).filter (fun V => V.card ≤ j),
            colorComp unitOf col V P x) := by rw [← hP_eq]
      _ ≤ ∑ V ∈ (Finset.univ : Finset (Finset (Fin k))).filter (fun V => V.card ≤ j),
            Lcost j (colorComp unitOf col V P) :=
          Lcost_sum_le hj hmass _ _ (fun V _ => hcomp_deg V)
      _ ≤ ∑ V ∈ (Finset.univ : Finset (Finset (Fin k))).filter (fun V => V.card ≤ j),
            ∑ W ∈ V.powerset, Lcost j (restrictUnits unitOf (Finset.univ.filter (fun u => col u ∈ W)) P) := by
          refine Finset.sum_le_sum fun V _ => ?_
          unfold colorComp
          have hW_deg : ∀ W ∈ V.powerset,
              degreeLE j (fun x => ((-1 : ℤ) ^ (V.card - W.card) : ℤ) • P (keepColorSet unitOf col W x)) := by
            intro W _
            apply degreeLE_zsmul
            have hrew : (fun x => P (keepColorSet unitOf col W x)) =
                restrictUnits unitOf (Finset.univ.filter (fun u => col u ∈ W)) P := by
              ext x; exact (restrictUnits_preimage_eq unitOf col W P x).symm
            rw [hrew]; exact degreeLE_restrictUnits _ _ hP
          refine le_trans (Lcost_sum_le hj hmass V.powerset _ hW_deg) ?_
          refine Finset.sum_le_sum fun W _ => ?_
          have hrew : (fun x => P (keepColorSet unitOf col W x)) =
              restrictUnits unitOf (Finset.univ.filter (fun u => col u ∈ W)) P := by
            ext x; exact (restrictUnits_preimage_eq unitOf col W P x).symm
          have hsign : ((-1 : ℤ) ^ (V.card - W.card) = 1 ∨ (-1 : ℤ) ^ (V.card - W.card) = -1) :=
            neg_one_pow_eq_or ℤ (V.card - W.card)
          rcases hsign with h1 | hm1
          · rw [h1]; simp only [one_zsmul, hrew]; exact le_rfl
          · rw [hm1]; simp only [neg_zsmul, one_zsmul]
            have hrew' : (fun x => -P (keepColorSet unitOf col W x)) =
                fun x => -(restrictUnits unitOf (Finset.univ.filter (fun u => col u ∈ W)) P) x := by
              ext x; rw [restrictUnits_preimage_eq]
            rw [hrew']
            exact le_of_eq ((hmass.2 n j hj).2.1 _ (degreeLE_restrictUnits _ _ hP))
  -- Average `hdet` over all `col : Fin r → Fin k`
  have hkr_pos : (0 : ℝ) < (k : ℝ) ^ r := by
    have : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    positivity
  have havg : Lcost j P ≤
      (∑ col : Fin r → Fin k,
        ∑ V ∈ (Finset.univ : Finset (Finset (Fin k))).filter (fun V => V.card ≤ j),
          ∑ W ∈ V.powerset, Lcost j (restrictUnits unitOf (Finset.univ.filter (fun u => col u ∈ W)) P)) /
      ((k : ℝ) ^ r) := by
    rw [le_div_iff₀ hkr_pos]
    calc Lcost j P * (k : ℝ) ^ r
        = ∑ _col : Fin r → Fin k, Lcost j P := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
              Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun col _ => hdet col
  refine le_trans havg ?_
  rw [Finset.sum_comm, Finset.sum_div]
  have hK_eq : (K : ℝ) = ∑ V ∈ (Finset.univ : Finset (Finset (Fin k))).filter (fun V => V.card ≤ j),
      ∑ _W ∈ V.powerset, (1 : ℝ) := by
    dsimp only [K]; push_cast
    refine Finset.sum_congr rfl fun V _ => by simp
  rw [hK_eq, Finset.sum_mul]
  refine Finset.sum_le_sum fun V hV => ?_
  have hVcard : V.card ≤ j := (Finset.mem_filter.mp hV).2
  rw [Finset.sum_comm, Finset.sum_div, Finset.sum_mul]
  refine Finset.sum_le_sum fun W hW => ?_
  rw [one_mul, avg_coloring_eq_prodProb hk W (fun R => Lcost j (restrictUnits unitOf R P))]
  apply prodProb_mono (fun _ => (W.card : ℝ) / (k : ℝ)) (fun _ => q₀)
  · intro _; positivity
  · intro _
    have hWle : W.card ≤ j := le_trans (Finset.card_le_card (Finset.mem_powerset.mp hW)) hVcard
    exact le_trans (div_le_div_of_nonneg_right (by exact_mod_cast hWle) (by positivity)) hq₀_lo
  · intro _; exact hq₀_hi
  · intro R u; exact Lcost_restrictUnits_mono hj hmass unitOf (Finset.subset_insert u R) hP

/-! ## Section 4: Tensorized exponential-moment bound & Main theorem -/

/-- Elementary 1-bit inequality: for `p ∈ [0, 1]` and `u ∈ [0, 1/2]`,
`(1 - p) + p * exp(-u) ≤ exp(-p * u / 2)`. -/
lemma one_bit_exp_bound {p u : ℝ} (hp0 : 0 ≤ p) (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    (1 - p) + p * Real.exp (-u) ≤ Real.exp (-(p * u / 2)) := by
  have hexp_u : 1 + u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
  have hinv_le : Real.exp (-u) ≤ 1 - (2 / 3 : ℝ) * u := by
    rw [Real.exp_neg]
    have h1 : (Real.exp u)⁻¹ ≤ (1 + u)⁻¹ := inv_anti₀ (by linarith) hexp_u
    have h2 : (1 + u)⁻¹ ≤ 1 - (2 / 3 : ℝ) * u := by
      rw [inv_le_iff_one_le_mul₀ (by linarith)]
      nlinarith
    linarith
  have hlin : (1 - p) + p * Real.exp (-u) ≤ 1 - p * u / 2 := by
    have h1 : p * Real.exp (-u) ≤ p * (1 - (2 / 3 : ℝ) * u) :=
      mul_le_mul_of_nonneg_left hinv_le hp0
    nlinarith
  have hexp_r : 1 - p * u / 2 ≤ Real.exp (-(p * u / 2)) := by
    linarith [Real.add_one_le_exp (-(p * u / 2))]
  linarith

/-- Tensorized exponential-moment bound by induction on `r`:
if `0 ≤ f (insert u R) - f R ≤ B` for all `R, u`, and `0 ≤ α` satisfies `α * B ≤ 1 / 2`,
then `E_p[exp(-α * f R)] ≤ exp(-α * E_{p/2}[f R])`. -/
lemma tensorized_exp_bound {r : ℕ} {p B α : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hα0 : 0 ≤ α) (hαB : α * B ≤ 1 / 2)
    (f : Finset (Fin r) → ℝ)
    (hmono : ∀ R u, f R ≤ f (insert u R))
    (hlip : ∀ R u, f (insert u R) ≤ f R + B) :
    ∑ R : Finset (Fin r), prodProb r (fun _ => p) R * Real.exp (-α * f R) ≤
      Real.exp (-α * ∑ R : Finset (Fin r), prodProb r (fun _ => p / 2) R * f R) := by
  induction r with
  | zero =>
    have huniv : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := by
      ext R; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Finset.eq_empty_of_isEmpty R
    rw [huniv]; simp [prodProb]
  | succ r ih =>
    rw [prodProb_sum_succ (fun _ => p) (fun R => Real.exp (-α * f R)),
        prodProb_sum_succ (fun _ => p / 2) f]
    let g₀ : Finset (Fin r) → ℝ := fun R₀ => f (R₀.map Fin.castSuccEmb)
    let g₁ : Finset (Fin r) → ℝ := fun R₀ => f (insert (Fin.last r) (R₀.map Fin.castSuccEmb))
    let h : Finset (Fin r) → ℝ := fun R₀ => (1 - p / 2) * g₀ R₀ + (p / 2) * g₁ R₀
    have hpt : ∀ R₀ : Finset (Fin r),
        (1 - p) * Real.exp (-α * g₀ R₀) + p * Real.exp (-α * g₁ R₀) ≤
          Real.exp (-α * h R₀) := by
      intro R₀
      obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = g₁ R₀ - g₀ R₀ := ⟨_, rfl⟩
      have hm := hmono (R₀.map Fin.castSuccEmb) (Fin.last r)
      have hl := hlip (R₀.map Fin.castSuccEmb) (Fin.last r)
      have hδ0 : 0 ≤ δ := by
        rw [hδ]; show 0 ≤ f (insert (Fin.last r) (R₀.map Fin.castSuccEmb)) - f (R₀.map Fin.castSuccEmb)
        linarith
      have hδB : δ ≤ B := by
        rw [hδ]; show f (insert (Fin.last r) (R₀.map Fin.castSuccEmb)) - f (R₀.map Fin.castSuccEmb) ≤ B
        linarith
      have hu0 : 0 ≤ α * δ := mul_nonneg hα0 hδ0
      have hu1 : α * δ ≤ 1 / 2 := le_trans (mul_le_mul_of_nonneg_left hδB hα0) hαB
      have h1bit := one_bit_exp_bound hp0 hu0 hu1
      have hexp : Real.exp (-α * g₁ R₀) = Real.exp (-α * g₀ R₀) * Real.exp (-(α * δ)) := by
        rw [← Real.exp_add]; congr 1; rw [hδ]; ring
      have hfac : (1 - p) * Real.exp (-α * g₀ R₀) + p * Real.exp (-α * g₁ R₀) =
          Real.exp (-α * g₀ R₀) * ((1 - p) + p * Real.exp (-(α * δ))) := by
        rw [hexp]; ring
      rw [hfac]
      calc Real.exp (-α * g₀ R₀) * ((1 - p) + p * Real.exp (-(α * δ)))
          ≤ Real.exp (-α * g₀ R₀) * Real.exp (-(p * (α * δ) / 2)) :=
            mul_le_mul_of_nonneg_left h1bit (le_of_lt (Real.exp_pos _))
        _ = Real.exp (-α * h R₀) := by
            rw [← Real.exp_add]; congr 1; dsimp only [h]; rw [hδ]; ring
    have hprod_nn : ∀ R₀ : Finset (Fin r), 0 ≤ prodProb r (fun _ => p) R₀ := fun R₀ =>
      mul_nonneg (Finset.prod_nonneg fun _ _ => hp0) (Finset.prod_nonneg fun _ _ => by linarith)
    have h1 : ∑ R₀ : Finset (Fin r), prodProb r (fun _ => p) R₀ *
          ((1 - p) * Real.exp (-α * g₀ R₀) + p * Real.exp (-α * g₁ R₀)) ≤
        ∑ R₀ : Finset (Fin r), prodProb r (fun _ => p) R₀ * Real.exp (-α * h R₀) :=
      Finset.sum_le_sum fun R₀ _ => mul_le_mul_of_nonneg_left (hpt R₀) (hprod_nn R₀)
    refine le_trans h1 ?_
    apply ih h
    · intro R₀ u
      have hm0 : g₀ R₀ ≤ g₀ (insert u R₀) := by
        dsimp only [g₀]; rw [Finset.map_insert]; exact hmono _ _
      have hm1 : g₁ R₀ ≤ g₁ (insert u R₀) := by
        dsimp only [g₁]; rw [Finset.map_insert, Finset.insert_comm]; exact hmono _ _
      dsimp only [h]; nlinarith
    · intro R₀ u
      have hl0 : g₀ (insert u R₀) ≤ g₀ R₀ + B := by
        dsimp only [g₀]; rw [Finset.map_insert]; exact hlip _ _
      have hl1 : g₁ (insert u R₀) ≤ g₁ R₀ + B := by
        dsimp only [g₁]; rw [Finset.map_insert, Finset.insert_comm]; exact hlip _ _
      dsimp only [h]; nlinarith

/-- Explicit primitive-recursive constant function `restrK` for `lem_restriction`. -/
def restrK (x : ℕ) : ℕ :=
  let j := x.unpair.1
  let bm := x.unpair.2
  let b := bm.unpair.1
  let mp := bm.unpair.2
  2 * b * 3 ^ (2 * j * (mp + 1))

lemma computable_restrK : Computable restrK := by
  have hp : Primrec restrK := by
    unfold restrK
    have h1 : Primrec (fun x : ℕ => x.unpair.1) := Primrec.fst.comp Primrec.unpair
    have h2 : Primrec (fun x : ℕ => x.unpair.2.unpair.1) :=
      Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))
    have h3 : Primrec (fun x : ℕ => x.unpair.2.unpair.2) :=
      Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))
    have h3p : Primrec (fun x : ℕ => x.unpair.2.unpair.2 + 1) :=
      Primrec.nat_add.comp h3 (Primrec.const 1)
    have h2j : Primrec (fun x : ℕ => 2 * x.unpair.1) :=
      Primrec.nat_mul.comp (Primrec.const 2) h1
    have hexp : Primrec (fun x : ℕ => 2 * x.unpair.1 * (x.unpair.2.unpair.2 + 1)) :=
      Primrec.nat_mul.comp h2j h3p
    have hpow : Primrec (fun x : ℕ => 3 ^ (2 * x.unpair.1 * (x.unpair.2.unpair.2 + 1))) :=
      (Primrec₂.unpaired'.1 Nat.Primrec.pow).comp (Primrec.const 3) hexp
    have h2b : Primrec (fun x : ℕ => 2 * x.unpair.2.unpair.1) :=
      Primrec.nat_mul.comp (Primrec.const 2) h2
    exact Primrec.nat_mul.comp h2b hpow
  exact hp.to_comp

/-- Proof of `DigitSums.H1A.InternalSpecs.lem_restriction` from `DigitSums.H1A.InternalSpecs.lem_mass`. -/
theorem lem_restriction_of_lem_mass (hmass : DigitSums.H1A.InternalSpecs.lem_mass) :
    DigitSums.H1A.InternalSpecs.lem_restriction := by
  refine ⟨restrK, computable_restrK, ?_⟩
  intro j b mp hj hb
  set p : ℝ := 1 / ((mp : ℝ) + 1)
  have hp0 : 0 < p := by positivity
  have hp1 : p ≤ 1 := by
    dsimp only [p]
    rw [div_le_one (by positivity)]
    have : (0 : ℝ) ≤ (mp : ℝ) := Nat.cast_nonneg mp
    linarith
  let B : ℝ := (b : ℝ) * Real.log 2
  have hB_pos : 0 < B := mul_pos (by exact_mod_cast hb) (Real.log_pos (by norm_num))
  let α : ℝ := min 1 (1 / (2 * B))
  have hα_pos : 0 < α := lt_min (by norm_num) (by positivity)
  have hα_le1 : α ≤ 1 := min_le_left _ _
  have hαB : α * B ≤ 1 / 2 := by
    have h1 : α ≤ 1 / (2 * B) := min_le_right _ _
    calc α * B ≤ (1 / (2 * B)) * B := mul_le_mul_of_nonneg_right h1 (le_of_lt hB_pos)
      _ = 1 / 2 := by field_simp [ne_of_gt hB_pos]
  let k : ℕ := 2 * j * (mp + 1)
  have hk_ge1 : 1 ≤ k := by
    have : 1 ≤ mp + 1 := Nat.succ_pos mp
    have : 2 ≤ 2 * j := by omega
    exact Nat.mul_pos (by omega) (by omega)
  have hjk_le : (j : ℝ) / (k : ℝ) ≤ p / 2 := by
    dsimp only [k, p]
    have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
    have hmp_pos : (0 : ℝ) < (mp : ℝ) + 1 := by positivity
    push_cast
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hEq : (j : ℝ) * 2 = 1 / ((mp : ℝ) + 1) * (2 * (j : ℝ) * ((mp : ℝ) + 1)) := by
      field_simp [ne_of_gt hmp_pos]
    linarith
  let K : ℕ := ∑ V ∈ (Finset.univ : Finset (Finset (Fin k))).filter (fun V => V.card ≤ j), 2 ^ V.card
  have hK_pos : 1 ≤ K := by
    have h0_mem : (∅ : Finset (Fin k)) ∈
        (Finset.univ : Finset (Finset (Fin k))).filter (fun V => V.card ≤ j) := by simp
    calc 1 = 2 ^ (∅ : Finset (Fin k)).card := by simp
      _ ≤ K := Finset.single_le_sum (f := fun V : Finset (Fin k) => 2 ^ V.card)
          (fun _ _ => Nat.zero_le _) h0_mem
  have hK_le : K ≤ 3 ^ k := by
    calc K ≤ ∑ V : Finset (Fin k), 2 ^ V.card :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ = ∑ V : Finset (Fin k), 2 ^ V.card * 1 ^ (k - V.card) := by
          refine Finset.sum_congr rfl fun V _ => by simp
      _ = (2 + 1) ^ k := by
          simpa [Fintype.card_fin] using (Finset.sum_pow_mul_eq_add_pow (2 : ℕ) 1 (Finset.univ : Finset (Fin k)))
      _ = 3 ^ k := by norm_num
  have hlog2_le1 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hB_le : B ≤ (b : ℝ) := by
    dsimp only [B]
    calc (b : ℝ) * Real.log 2 ≤ (b : ℝ) * 1 := mul_le_mul_of_nonneg_left hlog2_le1 (Nat.cast_nonneg b)
      _ = (b : ℝ) := mul_one _
  have hα_ge : 1 / (2 * (b : ℝ)) ≤ α := by
    apply le_min
    · rw [div_le_one (by exact_mod_cast (show 0 < 2 * b by omega))]
      have : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
      linarith
    · exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have hc_le : 1 / ((restrK (Nat.pair j (Nat.pair b mp)) : ℝ) + 1) ≤ α / (K : ℝ) := by
    have hrestr : restrK (Nat.pair j (Nat.pair b mp)) = 2 * b * 3 ^ k := by
      simp [restrK, Nat.unpair_pair, k]
    rw [hrestr]
    have hK_pos' : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK_pos
    have hden_ge : 2 * (b : ℝ) * (K : ℝ) ≤ ((2 * b * 3 ^ k : ℕ) : ℝ) + 1 := by
      have h1 : (K : ℝ) ≤ (3 : ℝ) ^ k := by exact_mod_cast hK_le
      push_cast
      nlinarith [show (0 : ℝ) ≤ 2 * (b : ℝ) by positivity]
    have h2b_pos : (0 : ℝ) < 2 * (b : ℝ) * (K : ℝ) := by
      have : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
      positivity
    calc 1 / (((2 * b * 3 ^ k : ℕ) : ℝ) + 1)
        ≤ 1 / (2 * (b : ℝ) * (K : ℝ)) := one_div_le_one_div_of_le h2b_pos hden_ge
      _ = (1 / (2 * (b : ℝ))) / (K : ℝ) := by ring
      _ ≤ α / (K : ℝ) := div_le_div_of_nonneg_right hα_ge (le_of_lt hK_pos')
  dsimp only
  intro n r unitOf q hunit hq P hP
  -- Step 1: Thin `q` down to constant `p` (applied to `-exp(-Lcost j (P_R))`, which is monotone in `R`!)
  have hthin : ∑ R : Finset (Fin r), prodProb r q R * Real.exp (-Lcost j (restrictUnits unitOf R P)) ≤
      ∑ R : Finset (Fin r), prodProb r (fun _ => p) R * Real.exp (-Lcost j (restrictUnits unitOf R P)) := by
    have hneg := prodProb_mono (fun _ => p) q
      (fun _ => le_of_lt hp0) (fun u => (hq u).1) (fun u => (hq u).2)
      (fun R => -Real.exp (-Lcost j (restrictUnits unitOf R P)))
      (fun R u => by
        rw [neg_le_neg_iff]
        apply Real.exp_le_exp.mpr
        rw [neg_le_neg_iff]
        exact Lcost_restrictUnits_mono hj hmass unitOf (Finset.subset_insert u R) hP)
    simp only [mul_neg, Finset.sum_neg_distrib, neg_le_neg_iff] at hneg
    exact hneg
  -- Step 2: Replace `-Lcost` by `-α * Lcost` since `α ≤ 1` and `Lcost ≥ 0`
  have halpha : ∑ R : Finset (Fin r), prodProb r (fun _ => p) R * Real.exp (-Lcost j (restrictUnits unitOf R P)) ≤
      ∑ R : Finset (Fin r), prodProb r (fun _ => p) R * Real.exp (-α * Lcost j (restrictUnits unitOf R P)) := by
    refine Finset.sum_le_sum fun R _ => ?_
    have hprod_nn : 0 ≤ prodProb r (fun _ => p) R :=
      mul_nonneg (Finset.prod_nonneg fun _ _ => le_of_lt hp0)
        (Finset.prod_nonneg fun _ _ => by linarith)
    apply mul_le_mul_of_nonneg_left _ hprod_nn
    apply Real.exp_le_exp.mpr
    have hnn := Lcost_nonneg hj hmass (degreeLE_restrictUnits unitOf R hP)
    nlinarith
  -- Step 3: Tensorized exponential-moment bound
  have htens := tensorized_exp_bound (le_of_lt hp0) hp1 (le_of_lt hα_pos) hαB
    (fun R => Lcost j (restrictUnits unitOf R P))
    (fun R u => Lcost_restrictUnits_mono hj hmass unitOf (Finset.subset_insert u R) hP)
    (fun R u => Lcost_restrictUnits_insert_le hj hmass unitOf hunit R u hP)
  -- Step 4: Coloring + Möbius lower bound on `E_{p/2}[Lcost j (P_R)]`
  have hcol := Lcost_le_coloring_expectation hj hk_ge1 hmass unitOf hjk_le (by linarith) hP
  have hexp_final :
      Real.exp (-α * ∑ R : Finset (Fin r), prodProb r (fun _ => p / 2) R *
        Lcost j (restrictUnits unitOf R P)) ≤
      Real.exp (-(α / (K : ℝ)) * Lcost j P) := by
    apply Real.exp_le_exp.mpr
    have hK_pos' : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK_pos
    have hdiv : Lcost j P / (K : ℝ) ≤
        ∑ R : Finset (Fin r), prodProb r (fun _ => p / 2) R * Lcost j (restrictUnits unitOf R P) :=
      (div_le_iff₀ hK_pos').mpr (by linarith)
    have hmul := mul_le_mul_of_nonneg_left hdiv (le_of_lt hα_pos)
    have : α * (Lcost j P / (K : ℝ)) = (α / (K : ℝ)) * Lcost j P := by ring
    linarith
  calc ∑ R : Finset (Fin r), prodProb r q R * Real.exp (-Lcost j (restrictUnits unitOf R P))
      ≤ ∑ R : Finset (Fin r), prodProb r (fun _ => p) R * Real.exp (-Lcost j (restrictUnits unitOf R P)) := hthin
    _ ≤ ∑ R : Finset (Fin r), prodProb r (fun _ => p) R * Real.exp (-α * Lcost j (restrictUnits unitOf R P)) := halpha
    _ ≤ Real.exp (-α * ∑ R : Finset (Fin r), prodProb r (fun _ => p / 2) R *
          Lcost j (restrictUnits unitOf R P)) := htens
    _ ≤ Real.exp (-(α / (K : ℝ)) * Lcost j P) := hexp_final
    _ ≤ Real.exp (-(1 / ((restrK (Nat.pair j (Nat.pair b mp)) : ℝ) + 1)) * Lcost j P) := by
        apply Real.exp_le_exp.mpr
        have hLnn := Lcost_nonneg hj hmass hP
        nlinarith
    _ ≤ 2 * Real.exp (-(1 / ((restrK (Nat.pair j (Nat.pair b mp)) : ℝ) + 1)) * Lcost j P) := by
        linarith [Real.exp_pos (-(1 / ((restrK (Nat.pair j (Nat.pair b mp)) : ℝ) + 1)) * Lcost j P)]

end

end D40dRestriction
