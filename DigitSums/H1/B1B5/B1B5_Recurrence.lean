import Mathlib

/-!
# Section 7 Shared Recurrence Engine (`lem:rec` and `lem:joint`)

Unconditional, completely self-contained Lean 4 proofs of:
- `lem_rec_linear` (Paper 1, Lemma 7.1, degree `j = 1`)
- `lem_rec_quadratic` (Paper 1, Lemma 7.1, degree `j = 2`)
- `lem_joint` (Paper 1, Lemma 7.2, 4-variable joint recurrence)

This single Diophantine engine powers both `prop:high-full` (high parts) and
`prop:term-full` (terminal twisted end-block cylinders) at levels `1/2 - ε`
(well-factorable) and `1/3 - ε` (unfactored).

All proofs are complete and rely only on standard Lean/Mathlib foundations.
-/

namespace B1B5Recurrence

open scoped BigOperators Classical
open Finset

/-- Distance to the nearest integer `‖x‖ = |x - round(x)|`. -/
noncomputable def distInt (x : ℝ) : ℝ := |x - (round x : ℝ)|

lemma distInt_nonneg (x : ℝ) : 0 ≤ distInt x := abs_nonneg _

lemma distInt_le_half (x : ℝ) : distInt x ≤ 1 / 2 := by
  simpa [distInt, abs_sub_comm] using abs_sub_round x

lemma distInt_le_abs_sub_int (x : ℝ) (k : ℤ) : distInt x ≤ |x - (k : ℝ)| := by
  simpa [distInt] using round_le x k

lemma distInt_neg (x : ℝ) : distInt (-x) = distInt x := by
  apply le_antisymm
  · calc distInt (-x) ≤ |-x - (-(round x) : ℤ)| := distInt_le_abs_sub_int (-x) (-round x)
      _ = |-(x - (round x : ℝ))| := by push_cast; ring_nf
      _ = distInt x := by rw [abs_neg]; rfl
  · calc distInt x ≤ |x - (-(round (-x)) : ℤ)| := distInt_le_abs_sub_int x (-round (-x))
      _ = |-(-x - (round (-x) : ℝ))| := by push_cast; ring_nf
      _ = distInt (-x) := by rw [abs_neg]; rfl

lemma distInt_add_le (x y : ℝ) : distInt (x + y) ≤ distInt x + distInt y := by
  calc distInt (x + y)
      ≤ |x + y - ((round x + round y : ℤ) : ℝ)| := distInt_le_abs_sub_int _ _
    _ = |(x - (round x : ℝ)) + (y - (round y : ℝ))| := by push_cast; ring_nf
    _ ≤ |x - (round x : ℝ)| + |y - (round y : ℝ)| := abs_add_le _ _

lemma distInt_sub_le (x y : ℝ) : distInt (x - y) ≤ distInt x + distInt y := by
  rw [sub_eq_add_neg]
  exact (distInt_add_le x (-y)).trans (by rw [distInt_neg])

lemma distInt_nat_mul_le (k : ℕ) (x : ℝ) : distInt ((k : ℝ) * x) ≤ (k : ℝ) * distInt x := by
  induction k with
  | zero =>
    simp [distInt]
  | succ k ih =>
    push_cast
    rw [add_mul, one_mul, add_mul, one_mul]
    exact (distInt_add_le _ _).trans (add_le_add ih le_rfl)


/-- Clean version of `rich_subset_card` with `0 ≤ θ`. -/
lemma rich_subset_card' {α : Type*} (s : Finset α) (f : α → ℝ) (M B θ : ℝ)
    (hB : 0 < B) (hθ : 0 ≤ θ)
    (hsum : M ≤ ∑ i ∈ s, f i)
    (hbound : ∀ i ∈ s, f i ≤ B) :
    (M - (s.card : ℝ) * θ) / B ≤ ((s.filter (fun i => θ ≤ f i)).card : ℝ) := by
  have hsplit : ∑ i ∈ s, f i =
      (∑ i ∈ s.filter (fun i => θ ≤ f i), f i) +
      (∑ i ∈ s.filter (fun i => ¬ θ ≤ f i), f i) :=
    (Finset.sum_filter_add_sum_filter_not s (fun i => θ ≤ f i) f).symm
  have h1 : ∑ i ∈ s.filter (fun i => θ ≤ f i), f i ≤
      ((s.filter (fun i => θ ≤ f i)).card : ℝ) * B := by
    calc ∑ i ∈ s.filter (fun i => θ ≤ f i), f i
        ≤ ∑ _i ∈ s.filter (fun i => θ ≤ f i), B :=
          Finset.sum_le_sum (fun i hi => hbound i (Finset.mem_of_mem_filter i hi))
      _ = ((s.filter (fun i => θ ≤ f i)).card : ℝ) * B := by simp
  have h2 : ∑ i ∈ s.filter (fun i => ¬ θ ≤ f i), f i ≤ (s.card : ℝ) * θ := by
    calc ∑ i ∈ s.filter (fun i => ¬ θ ≤ f i), f i
        ≤ ∑ _i ∈ s.filter (fun i => ¬ θ ≤ f i), θ :=
          Finset.sum_le_sum (fun i hi => le_of_lt (lt_of_not_ge (Finset.mem_filter.mp hi).2))
      _ = ((s.filter (fun i => ¬ θ ≤ f i)).card : ℝ) * θ := by simp
      _ ≤ (s.card : ℝ) * θ :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_filter_le s _) hθ
  rw [div_le_iff₀ hB]
  linarith

/-- Pigeonhole on a single progression `j ∈ [0, L)` with step `ũ` of size `u = |ũ| > 0`:
if `|γ + j * ũ - m_j| ≤ E` for all `j ∈ A ⊆ [0, L)`, then `|A| ≤ (L * u + 2) * (2 * E / u + 1)`. -/
lemma progression_hits_bound (L : ℕ) (A : Finset ℕ) (γ u_tilde E : ℝ)
    (hA : A ⊆ Finset.range L)
    (hu_pos : 0 < |u_tilde|)
    (hE : 0 ≤ E)
    (hhits : ∀ j ∈ A, distInt (γ + (j : ℝ) * u_tilde) ≤ E) :
    (A.card : ℝ) ≤ ((L : ℝ) * |u_tilde| + 2) * (2 * E / |u_tilde| + 1) := by
  set u := |u_tilde|
  by_cases hAne : A.Nonempty
  · -- Map each j ∈ A to its nearest integer m_j = round(γ + j * u_tilde)
    let mFn : ℕ → ℤ := fun j => round (γ + (j : ℝ) * u_tilde)
    let img := A.image mFn
    -- Step 1: Every fibre {j ∈ A : mFn j = m} has cardinality ≤ 2E / u + 1
    have hfibre : ∀ m ∈ img, ((A.filter (fun j => mFn j = m)).card : ℝ) ≤ 2 * E / u + 1 := by
      intro m _
      set F := A.filter (fun j => mFn j = m)
      by_cases hFne : F.Nonempty
      · let jmin := F.min' hFne
        let jmax := F.max' hFne
        have hmin_mem : jmin ∈ F := Finset.min'_mem F hFne
        have hmax_mem : jmax ∈ F := Finset.max'_mem F hFne
        have hmin_A : jmin ∈ A := (Finset.mem_filter.mp hmin_mem).1
        have hmax_A : jmax ∈ A := (Finset.mem_filter.mp hmax_mem).1
        have hmin_m : mFn jmin = m := (Finset.mem_filter.mp hmin_mem).2
        have hmax_m : mFn jmax = m := (Finset.mem_filter.mp hmax_mem).2
        have h1 : |γ + (jmin : ℝ) * u_tilde - (m : ℝ)| ≤ E := by
          rw [← hmin_m]; exact hhits jmin hmin_A
        have h2 : |γ + (jmax : ℝ) * u_tilde - (m : ℝ)| ≤ E := by
          rw [← hmax_m]; exact hhits jmax hmax_A
        have hdiff : ((jmax : ℝ) - (jmin : ℝ)) * u ≤ 2 * E := by
          have hle : jmin ≤ jmax := Finset.min'_le F jmax hmax_mem
          have hnonneg : 0 ≤ (jmax : ℝ) - (jmin : ℝ) := by
            have : (jmin : ℝ) ≤ (jmax : ℝ) := by exact_mod_cast hle
            linarith
          have heq : ((jmax : ℝ) - (jmin : ℝ)) * u =
              |(γ + (jmax : ℝ) * u_tilde - (m : ℝ)) - (γ + (jmin : ℝ) * u_tilde - (m : ℝ))| := by
            have : (γ + (jmax : ℝ) * u_tilde - (m : ℝ)) - (γ + (jmin : ℝ) * u_tilde - (m : ℝ)) =
                ((jmax : ℝ) - (jmin : ℝ)) * u_tilde := by ring
            rw [this, abs_mul, abs_of_nonneg hnonneg]
          rw [heq]
          exact (abs_sub _ _).trans (by linarith)
        have hcard_le : F.card ≤ jmax - jmin + 1 := by
          have hsub : F ⊆ Finset.Icc jmin jmax := by
            intro j hj
            exact Finset.mem_Icc.mpr ⟨Finset.min'_le F j hj, Finset.le_max' F j hj⟩
          calc F.card ≤ (Finset.Icc jmin jmax).card := Finset.card_le_card hsub
            _ = jmax + 1 - jmin := Nat.card_Icc jmin jmax
            _ = jmax - jmin + 1 := by
              have : jmin ≤ jmax := Finset.min'_le F jmax hmax_mem
              omega
        have hle_nat : jmin ≤ jmax := Finset.min'_le F jmax hmax_mem
        have hcard_real : (F.card : ℝ) ≤ ((jmax : ℝ) - (jmin : ℝ)) + 1 := by
          have : (F.card : ℝ) ≤ ((jmax - jmin + 1 : ℕ) : ℝ) := by exact_mod_cast hcard_le
          rw [Nat.cast_add, Nat.cast_sub hle_nat, Nat.cast_one] at this
          exact this
        have hjm : (jmax : ℝ) - (jmin : ℝ) ≤ 2 * E / u := (le_div_iff₀ hu_pos).mpr hdiff
        linarith
      · rw [Finset.not_nonempty_iff_eq_empty.mp hFne]
        simp only [Finset.card_empty, Nat.cast_zero]
        positivity
    -- Step 2: img has cardinality ≤ L * u + 2
    have himg_card : (img.card : ℝ) ≤ (L : ℝ) * u + 2 := by
      have himg_ne : img.Nonempty := hAne.image mFn
      let mmin := img.min' himg_ne
      let mmax := img.max' himg_ne
      obtain ⟨j1, hj1A, hj1m⟩ := Finset.mem_image.mp (Finset.min'_mem img himg_ne)
      obtain ⟨j2, hj2A, hj2m⟩ := Finset.mem_image.mp (Finset.max'_mem img himg_ne)
      have hj1L : (j1 : ℝ) < (L : ℝ) := by exact_mod_cast Finset.mem_range.mp (hA hj1A)
      have hj2L : (j2 : ℝ) < (L : ℝ) := by exact_mod_cast Finset.mem_range.mp (hA hj2A)
      have h1 : |γ + (j1 : ℝ) * u_tilde - (mmin : ℝ)| ≤ 1 / 2 := by
        change |γ + (j1 : ℝ) * u_tilde - ((img.min' himg_ne : ℤ) : ℝ)| ≤ 1 / 2
        rw [← hj1m]; exact distInt_le_half _
      have h2 : |γ + (j2 : ℝ) * u_tilde - (mmax : ℝ)| ≤ 1 / 2 := by
        change |γ + (j2 : ℝ) * u_tilde - ((img.max' himg_ne : ℤ) : ℝ)| ≤ 1 / 2
        rw [← hj2m]; exact distInt_le_half _
      have hm_diff : ((mmax : ℝ) - (mmin : ℝ)) ≤ (L : ℝ) * u + 1 := by
        have hsub : |(mmax : ℝ) - (mmin : ℝ)| ≤ |(j2 : ℝ) - (j1 : ℝ)| * u + 1 := by
          have hid : (mmax : ℝ) - (mmin : ℝ) =
              ((j2 : ℝ) - (j1 : ℝ)) * u_tilde +
              (γ + (j1 : ℝ) * u_tilde - (mmin : ℝ)) -
              (γ + (j2 : ℝ) * u_tilde - (mmax : ℝ)) := by ring
          rw [hid]
          calc |((j2 : ℝ) - (j1 : ℝ)) * u_tilde + (γ + (j1 : ℝ) * u_tilde - (mmin : ℝ)) -
                (γ + (j2 : ℝ) * u_tilde - (mmax : ℝ))|
              ≤ |((j2 : ℝ) - (j1 : ℝ)) * u_tilde + (γ + (j1 : ℝ) * u_tilde - (mmin : ℝ))| +
                |γ + (j2 : ℝ) * u_tilde - (mmax : ℝ)| := abs_sub _ _
            _ ≤ |((j2 : ℝ) - (j1 : ℝ)) * u_tilde| + |γ + (j1 : ℝ) * u_tilde - (mmin : ℝ)| +
                |γ + (j2 : ℝ) * u_tilde - (mmax : ℝ)| := by
                linarith [abs_add_le (((j2 : ℝ) - (j1 : ℝ)) * u_tilde) (γ + (j1 : ℝ) * u_tilde - (mmin : ℝ))]
            _ = |(j2 : ℝ) - (j1 : ℝ)| * u + |γ + (j1 : ℝ) * u_tilde - (mmin : ℝ)| +
                |γ + (j2 : ℝ) * u_tilde - (mmax : ℝ)| := by rw [abs_mul]
            _ ≤ |(j2 : ℝ) - (j1 : ℝ)| * u + 1 / 2 + 1 / 2 := by linarith
            _ = |(j2 : ℝ) - (j1 : ℝ)| * u + 1 := by ring
        have hjd : |(j2 : ℝ) - (j1 : ℝ)| ≤ (L : ℝ) := by
          rw [abs_le]
          constructor <;> linarith [Nat.cast_nonneg (α := ℝ) j1, Nat.cast_nonneg (α := ℝ) j2]
        have h1' : (mmax : ℝ) - (mmin : ℝ) ≤ |(mmax : ℝ) - (mmin : ℝ)| := le_abs_self _
        have h2' : |(j2 : ℝ) - (j1 : ℝ)| * u ≤ (L : ℝ) * u :=
          mul_le_mul_of_nonneg_right hjd (le_of_lt hu_pos)
        linarith
      have himg_sub : img ⊆ Finset.Icc mmin mmax := by
        intro m hm
        exact Finset.mem_Icc.mpr ⟨Finset.min'_le img m hm, Finset.le_max' img m hm⟩
      have hcard_int : (img.card : ℝ) ≤ ((mmax : ℝ) - (mmin : ℝ)) + 1 := by
        have hle_int : mmin ≤ mmax := Finset.min'_le img mmax (Finset.max'_mem img himg_ne)
        have hc : img.card ≤ (Finset.Icc mmin mmax).card := Finset.card_le_card himg_sub
        have hicc : ((Finset.Icc mmin mmax).card : ℤ) = mmax + 1 - mmin := by
          rw [Int.card_Icc]
          omega
        have hc_real : (img.card : ℝ) ≤ ((Finset.Icc mmin mmax).card : ℝ) := by exact_mod_cast hc
        have hicc_real : ((Finset.Icc mmin mmax).card : ℝ) = (mmax : ℝ) + 1 - (mmin : ℝ) := by
          exact_mod_cast hicc
        linarith
      linarith
    -- Step 3: Combine via Finset.card_eq_sum_card_fiberwise
    have hsum_card : (A.card : ℝ) = ∑ m ∈ img, ((A.filter (fun j => mFn j = m)).card : ℝ) := by
      have hnat : A.card = ∑ m ∈ img, (A.filter (fun j => mFn j = m)).card := by
        rw [Finset.card_eq_sum_card_fiberwise (f := mFn) (t := img) (fun a ha => Finset.mem_image_of_mem mFn ha)]
      exact_mod_cast hnat
    rw [hsum_card]
    calc ∑ m ∈ img, ((A.filter (fun j => mFn j = m)).card : ℝ)
        ≤ ∑ _m ∈ img, (2 * E / u + 1) := Finset.sum_le_sum hfibre
      _ = (img.card : ℝ) * (2 * E / u + 1) := by simp; ring
      _ ≤ ((L : ℝ) * u + 2) * (2 * E / u + 1) :=
          mul_le_mul_of_nonneg_right himg_card (by positivity)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hAne]
    simp only [Finset.card_empty, Nat.cast_zero]
    positivity

/-- **Lemma 7.1 (`lem:rec`), Degree 1 (Linear Recurrence Estimate)**:
If `‖α + β x‖ ≤ E` on at least `X / T` integers in `[x₀, x₀ + X)`, with `T ≥ 2`,
`X ≥ 16 * T`, and `0 < E ≤ 1 / (16 * T)`, then there exists `1 ≤ k ≤ ⌊2 * T⌋₊`
such that `‖k * β‖ ≤ 32 * T^2 * E / X`. -/
theorem lem_rec_linear (x0 : ℤ) (X : ℕ) (S : Finset ℤ) (α β T E : ℝ)
    (hS_sub : S ⊆ Finset.Ico x0 (x0 + (X : ℤ)))
    (hT : 2 ≤ T)
    (hX : 16 * T ≤ (X : ℝ))
    (hE_pos : 0 < E)
    (hE_ub : E ≤ 1 / (16 * T))
    (hcard : (X : ℝ) / T ≤ (S.card : ℝ))
    (hhits : ∀ x ∈ S, distInt (α + β * (x : ℝ)) ≤ E) :
    ∃ k : ℕ, 1 ≤ k ∧ (k : ℝ) ≤ 2 * T ∧ distInt ((k : ℝ) * β) ≤ 32 * T ^ 2 * E / (X : ℝ) := by
  have hT_pos : 0 < T := by linarith
  have hX_pos : (0 : ℝ) < (X : ℝ) := by linarith
  -- Step 1: Pigeonhole to find 1 ≤ r ≤ ⌊2T⌋ with ‖rβ‖ ≤ 2E
  let L : ℕ := ⌊2 * T⌋₊
  have hL_ge : 2 * T - 1 < (L : ℝ) := Nat.sub_one_lt_floor (2 * T)
  have hL_le : (L : ℝ) ≤ 2 * T := Nat.floor_le (by linarith)
  have hL_pos : 0 < L := by
    have : (1 : ℝ) < (L : ℝ) := by linarith
    exact_mod_cast (by linarith : (0 : ℝ) < (L : ℝ))
  let M : ℕ := (X + L - 1) / L
  have hM_lt_card : M < S.card := by
    have hM_real : (M : ℝ) < (X : ℝ) / T := by
      have h1 : (M : ℝ) ≤ ((X + L - 1 : ℕ) : ℝ) / (L : ℝ) := by
        rw [le_div_iff₀ (by exact_mod_cast hL_pos : (0 : ℝ) < (L : ℝ))]
        exact_mod_cast Nat.div_mul_le_self (X + L - 1) L
      have h2 : ((X + L - 1 : ℕ) : ℝ) ≤ (X : ℝ) + (L : ℝ) := by
        have : X + L - 1 ≤ X + L := Nat.sub_le _ _
        exact_mod_cast this
      have hL_ge_32 : (3 / 2 : ℝ) * T ≤ (L : ℝ) := by linarith
      have h3 : ((X : ℝ) + (L : ℝ)) / (L : ℝ) = (X : ℝ) / (L : ℝ) + 1 := by
        rw [add_div, div_self (ne_of_gt (by exact_mod_cast hL_pos : (0 : ℝ) < (L : ℝ)))]
      have h4 : (X : ℝ) / (L : ℝ) ≤ (X : ℝ) / ((3 / 2 : ℝ) * T) :=
        div_le_div_of_nonneg_left (le_of_lt hX_pos) (by linarith) hL_ge_32
      have h5 : (X : ℝ) / ((3 / 2 : ℝ) * T) = (2 / 3 : ℝ) * ((X : ℝ) / T) := by ring
      have h6 : (1 : ℝ) < (1 / 3 : ℝ) * ((X : ℝ) / T) := by
        have : 16 ≤ (X : ℝ) / T := (le_div_iff₀ hT_pos).mpr (by linarith)
        linarith
      have h7 : ((X + L - 1 : ℕ) : ℝ) / (L : ℝ) ≤ ((X : ℝ) + (L : ℝ)) / (L : ℝ) :=
        div_le_div_of_nonneg_right h2 (by exact_mod_cast le_of_lt hL_pos)
      linarith
    exact_mod_cast lt_of_lt_of_le hM_real hcard
  let blockOf : ℤ → ℕ := fun x => (x - x0).toNat / L
  have hmaps : ∀ x ∈ S, blockOf x ∈ Finset.range M := by
    intro x hx
    rw [Finset.mem_range]
    have hxI := Finset.mem_Ico.mp (hS_sub hx)
    have hlt : (x - x0).toNat < X := by omega
    have hle : (x - x0).toNat + 1 ≤ X := hlt
    have : (x - x0).toNat / L < (X + L - 1) / L := by
      apply Nat.div_lt_of_lt_mul
      have hdiv := Nat.div_add_mod (X + L - 1) L
      have hmod := Nat.mod_lt (X + L - 1) hL_pos
      omega
    exact this
  obtain ⟨x1, hx1, x2, hx2, hne, heq_blk⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to (by simpa using hM_lt_card) hmaps
  -- Put r = |x2 - x1| (as an opaque existential witness so whnf never unfolds it)
  have hex_r : ∃ r : ℕ, 1 ≤ r ∧ (r : ℝ) ≤ 2 * T ∧ distInt ((r : ℝ) * β) ≤ 2 * E := by
    refine ⟨(x2 - x1).natAbs, ?_, ?_, ?_⟩
    · have : x2 - x1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
      exact Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr this)
    · have hr_lt_L : (x2 - x1).natAbs < L := by
        have h1 := Finset.mem_Ico.mp (hS_sub hx1)
        have h2 := Finset.mem_Ico.mp (hS_sub hx2)
        have hd1 : (x1 - x0).toNat / L = (x2 - x0).toNat / L := heq_blk
        have ha1 := Nat.div_add_mod (x1 - x0).toNat L
        have ha2 := Nat.div_add_mod (x2 - x0).toNat L
        rw [hd1] at ha1
        have hm1 := Nat.mod_lt (x1 - x0).toNat hL_pos
        have hm2 := Nat.mod_lt (x2 - x0).toNat hL_pos
        have hsub_eq : x2 - x1 = ((x2 - x0).toNat : ℤ) - ((x1 - x0).toNat : ℤ) := by omega
        rw [hsub_eq]; omega
      have : ((x2 - x1).natAbs : ℝ) ≤ (L : ℝ) := by exact_mod_cast le_of_lt hr_lt_L
      linarith
    · have hdiff_eq : distInt (((x2 - x1).natAbs : ℝ) * β) = distInt ((α + β * (x2 : ℝ)) - (α + β * (x1 : ℝ))) := by
        rcases le_total x1 x2 with hle | hle
        · have h1 : ((x2 - x1).natAbs : ℤ) = x2 - x1 := Int.natAbs_of_nonneg (by omega)
          have h' : ((x2 - x1).natAbs : ℝ) = (x2 : ℝ) - (x1 : ℝ) := by
            rw [← Int.cast_natCast, h1, Int.cast_sub]
          congr 1; rw [h']; ring
        · have h1 : ((x2 - x1).natAbs : ℤ) = x1 - x2 := by omega
          have h' : ((x2 - x1).natAbs : ℝ) = (x1 : ℝ) - (x2 : ℝ) := by
            rw [← Int.cast_natCast, h1, Int.cast_sub]
          rw [← distInt_neg]; congr 1; rw [h']; ring
      rw [hdiff_eq]
      exact (distInt_sub_le _ _).trans (by linarith [hhits x1 hx1, hhits x2 hx2])
  rcases hex_r with ⟨r, hr_pos, hr_le_2T, hu_le_2E⟩
  -- Case 1: X ≤ 16 * T^2 or distInt (r * β) = 0
  refine ⟨r, hr_pos, hr_le_2T, ?_⟩
  set u := distInt ((r : ℝ) * β)
  by_cases hcase : (X : ℝ) ≤ 16 * T ^ 2 ∨ u = 0
  · rcases hcase with hXsmall | hu0
    · rw [le_div_iff₀ hX_pos]
      calc u * (X : ℝ) ≤ (2 * E) * (16 * T ^ 2) :=
            mul_le_mul hu_le_2E hXsmall (le_of_lt hX_pos) (by positivity)
        _ = 32 * T ^ 2 * E := by ring
    · rw [hu0]; positivity
  · -- Case 2: X > 16 * T^2 and u > 0
    push Not at hcase
    rcases hcase with ⟨hXbig, hu_ne⟩
    have hu_pos : 0 < u := lt_of_le_of_ne (distInt_nonneg _) (Ne.symm hu_ne)
    set u_tilde : ℝ := (r : ℝ) * β - (round ((r : ℝ) * β) : ℝ)
    have hu_tilde_abs : |u_tilde| = u := rfl
    -- Count hits along residue classes c ∈ Finset.range r
    have hclass : ∀ c ∈ Finset.range r,
        (((Finset.range ((X + r - 1 - c) / r)).filter
          (fun (j : ℕ) => x0 + (c : ℤ) + (j : ℤ) * (r : ℤ) ∈ S)).card : ℝ) ≤
          ((((X + r - 1 - c) / r : ℕ) : ℝ) * u + 2) * (2 * E / u + 1) := by
      intro c _
      have hprog := progression_hits_bound ((X + r - 1 - c) / r)
        ((Finset.range ((X + r - 1 - c) / r)).filter
          (fun (j : ℕ) => x0 + (c : ℤ) + (j : ℤ) * (r : ℤ) ∈ S))
        (α + β * ((x0 + (c : ℤ) : ℤ) : ℝ)) u_tilde E
        (Finset.filter_subset _ _)
        (by rw [hu_tilde_abs]; exact hu_pos)
        (le_of_lt hE_pos)
        (by
          intro j hj
          have hxS : x0 + (c : ℤ) + (j : ℤ) * (r : ℤ) ∈ S := (Finset.mem_filter.mp hj).2
          have hhit := hhits _ hxS
          have heq_mod : distInt (α + β * ((x0 + (c : ℤ) : ℤ) : ℝ) + (j : ℝ) * u_tilde) =
              distInt (α + β * ((x0 + (c : ℤ) + (j : ℤ) * (r : ℤ) : ℤ) : ℝ)) := by
            set kint : ℤ := (j : ℤ) * round ((r : ℝ) * β)
            have hrel : α + β * ((x0 + (c : ℤ) + (j : ℤ) * (r : ℤ) : ℤ) : ℝ) =
                (α + β * ((x0 + (c : ℤ) : ℤ) : ℝ) + (j : ℝ) * u_tilde) + (kint : ℝ) := by
              simp only [kint, u_tilde]; push_cast; ring
            rw [hrel]
            apply le_antisymm
            · calc distInt (α + β * ((x0 + (c : ℤ) : ℤ) : ℝ) + (j : ℝ) * u_tilde)
                  ≤ |((α + β * ((x0 + (c : ℤ) : ℤ) : ℝ) + (j : ℝ) * u_tilde) + (kint : ℝ)) -
                      (round ((α + β * ((x0 + (c : ℤ) : ℤ) : ℝ) + (j : ℝ) * u_tilde) + (kint : ℝ)) : ℝ)| := by
                    have h1 := distInt_le_abs_sub_int (α + β * ((x0 + (c : ℤ) : ℤ) : ℝ) + (j : ℝ) * u_tilde)
                      (round ((α + β * ((x0 + (c : ℤ) : ℤ) : ℝ) + (j : ℝ) * u_tilde) + (kint : ℝ)) - kint)
                    convert h1 using 2; push_cast; ring
                _ = distInt ((α + β * ((x0 + (c : ℤ) : ℤ) : ℝ) + (j : ℝ) * u_tilde) + (kint : ℝ)) := rfl
            · calc distInt ((α + β * ((x0 + (c : ℤ) : ℤ) : ℝ) + (j : ℝ) * u_tilde) + (kint : ℝ))
                  ≤ |(α + β * ((x0 + (c : ℤ) : ℤ) : ℝ) + (j : ℝ) * u_tilde) -
                      (round (α + β * ((x0 + (c : ℤ) : ℤ) : ℝ) + (j : ℝ) * u_tilde) : ℝ)| := by
                    have h2 := distInt_le_abs_sub_int ((α + β * ((x0 + (c : ℤ) : ℤ) : ℝ) + (j : ℝ) * u_tilde) + (kint : ℝ))
                      (round (α + β * ((x0 + (c : ℤ) : ℤ) : ℝ) + (j : ℝ) * u_tilde) + kint)
                    convert h2 using 2; push_cast; ring
                _ = distInt (α + β * ((x0 + (c : ℤ) : ℤ) : ℝ) + (j : ℝ) * u_tilde) := rfl
          rw [heq_mod]
          exact hhit)
      rw [hu_tilde_abs] at hprog
      exact hprog
    -- Total hits ≤ ∑_{c < r} |Ac|
    have hS_le_sum : (S.card : ℝ) ≤ ∑ c ∈ Finset.range r,
        (((Finset.range ((X + r - 1 - c) / r)).filter
          (fun (j : ℕ) => x0 + (c : ℤ) + (j : ℤ) * (r : ℤ) ∈ S)).card : ℝ) := by
      have hnat : S.card ≤ ∑ c ∈ Finset.range r,
          ((Finset.range ((X + r - 1 - c) / r)).filter
            (fun (j : ℕ) => x0 + (c : ℤ) + (j : ℤ) * (r : ℤ) ∈ S)).card := by
        rw [← Finset.card_sigma]
        apply Finset.card_le_card_of_injOn
          (fun x => (⟨(x - x0).toNat % r, (x - x0).toNat / r⟩ : Σ _ : ℕ, ℕ))
        · intro x hx
          have hxI := Finset.mem_Ico.mp (hS_sub hx)
          rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, Finset.mem_range]
          dsimp only
          refine ⟨Nat.mod_lt _ (by omega), ?_, ?_⟩
          · have hlt : (x - x0).toNat < X := by omega
            have hdiv := Nat.div_add_mod (x - x0).toNat r
            have hmod := Nat.mod_lt (x - x0).toNat (by omega : 0 < r)
            have hdiv2 := Nat.div_add_mod (X + r - 1 - (x - x0).toNat % r) r
            have hmod2 := Nat.mod_lt (X + r - 1 - (x - x0).toNat % r) (by omega : 0 < r)
            by_contra hge
            push Not at hge
            have hm : r * ((X + r - 1 - (x - x0).toNat % r) / r) ≤ r * ((x - x0).toNat / r) :=
              Nat.mul_le_mul_left r hge
            omega
          · have hdiv := Nat.div_add_mod (x - x0).toNat r
            have : x0 + (((x - x0).toNat % r : ℕ) : ℤ) + (((x - x0).toNat / r : ℕ) : ℤ) * (r : ℤ) = x := by
              have h1 : ((x - x0).toNat : ℤ) = x - x0 := Int.toNat_of_nonneg (by omega)
              have h2 : ((x - x0).toNat : ℤ) = (r : ℤ) * (((x - x0).toNat / r : ℕ) : ℤ) + (((x - x0).toNat % r : ℕ) : ℤ) := by
                exact_mod_cast hdiv.symm
              linarith
            rw [this]; exact hx
        · intro x1 hx1 x2 hx2 heq
          have h1 := Finset.mem_Ico.mp (hS_sub hx1)
          have h2 := Finset.mem_Ico.mp (hS_sub hx2)
          have hmod_eq : (x1 - x0).toNat % r = (x2 - x0).toNat % r := congrArg Sigma.fst heq
          have hdiv_eq : (x1 - x0).toNat / r = (x2 - x0).toNat / r := eq_of_heq (Sigma.mk.inj_iff.mp heq).2
          have hd1 := Nat.div_add_mod (x1 - x0).toNat r
          have hd2 := Nat.div_add_mod (x2 - x0).toNat r
          rw [hmod_eq, hdiv_eq] at hd1
          omega
      exact_mod_cast hnat
    -- Sum of Lc over c < r equals X
    have hsum_Lc : (∑ c ∈ Finset.range r, ((X + r - 1 - c) / r : ℕ)) = X := by
      have hbij : (Finset.range X).card =
          ∑ c ∈ Finset.range r, ((Finset.range ((X + r - 1 - c) / r)).card) := by
        rw [← Finset.card_sigma]
        apply Finset.card_bij (fun n _ => (⟨n % r, n / r⟩ : Σ _ : ℕ, ℕ))
        · intro n hn
          rw [Finset.mem_range] at hn
          rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range]
          dsimp only
          refine ⟨Nat.mod_lt n (by omega), ?_⟩
          have hd := Nat.div_add_mod n r
          have hm := Nat.mod_lt n (by omega : 0 < r)
          have hd2 := Nat.div_add_mod (X + r - 1 - n % r) r
          have hm2 := Nat.mod_lt (X + r - 1 - n % r) (by omega : 0 < r)
          by_contra hge
          push Not at hge
          have hmul : r * ((X + r - 1 - n % r) / r) ≤ r * (n / r) := Nat.mul_le_mul_left r hge
          omega
        · intro n1 _ n2 _ heq
          have hm : n1 % r = n2 % r := congrArg Sigma.fst heq
          have hd : n1 / r = n2 / r := eq_of_heq (Sigma.mk.inj_iff.mp heq).2
          have h1 := Nat.div_add_mod n1 r
          have h2 := Nat.div_add_mod n2 r
          rw [hm, hd] at h1
          omega
        · intro ⟨c, j⟩ hcj
          rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hcj
          dsimp only at hcj
          refine ⟨j * r + c, ?_, ?_⟩
          · rw [Finset.mem_range]
            have hlt : j < (X + r - 1 - c) / r := hcj.2
            have hmul : (j + 1) * r ≤ X + r - 1 - c := by
              have : j + 1 ≤ (X + r - 1 - c) / r := hlt
              exact (Nat.mul_le_mul_right r this).trans (Nat.div_mul_le_self _ r)
            have hexp : (j + 1) * r = j * r + r := by ring
            omega
          · ext
            · simp [Nat.add_mod, Nat.mod_eq_of_lt hcj.1]
            · rw [Nat.add_div_of_dvd_right (dvd_mul_left r j),
                  Nat.mul_div_cancel _ (by omega : 0 < r),
                  Nat.div_eq_of_lt hcj.1, add_zero]
      simpa using hbij.symm
    have hsum_Lc_real : (∑ c ∈ Finset.range r, (((X + r - 1 - c) / r : ℕ) : ℝ)) = (X : ℝ) := by
      exact_mod_cast hsum_Lc
    -- Combine bounds: X / T ≤ (X * u + 2 * r) * (2 * E / u + 1)
    have hmain : (X : ℝ) / T ≤ ((X : ℝ) * u + 2 * (r : ℝ)) * (2 * E / u + 1) := by
      calc (X : ℝ) / T ≤ (S.card : ℝ) := hcard
        _ ≤ ∑ c ∈ Finset.range r,
              ((((X + r - 1 - c) / r : ℕ) : ℝ) * u + 2) * (2 * E / u + 1) :=
            hS_le_sum.trans (Finset.sum_le_sum hclass)
        _ = (∑ c ∈ Finset.range r, ((((X + r - 1 - c) / r : ℕ) : ℝ) * u + 2)) * (2 * E / u + 1) := by
            rw [← Finset.sum_mul]
        _ = ((∑ c ∈ Finset.range r, (((X + r - 1 - c) / r : ℕ) : ℝ)) * u +
              ∑ _c ∈ Finset.range r, (2 : ℝ)) * (2 * E / u + 1) := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul]
        _ = ((X : ℝ) * u + 2 * (r : ℝ)) * (2 * E / u + 1) := by
            rw [hsum_Lc_real, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    -- Rearrange: 2*X*E + X*u + 4*r*E/u + 2*r ≥ X/T
    have hexp : ((X : ℝ) * u + 2 * (r : ℝ)) * (2 * E / u + 1) =
        2 * (X : ℝ) * E + (X : ℝ) * u + 4 * (r : ℝ) * E / u + 2 * (r : ℝ) := by
      field_simp [ne_of_gt hu_pos]; ring
    rw [hexp] at hmain
    have h2E : 2 * E ≤ 1 / (8 * T) := by
      have h' : 2 * (1 / (16 * T)) = 1 / (8 * T) := by ring
      linarith
    have h1 : 2 * (X : ℝ) * E ≤ (X : ℝ) / (8 * T) := by
      calc 2 * (X : ℝ) * E = (X : ℝ) * (2 * E) := by ring
        _ ≤ (X : ℝ) * (1 / (8 * T)) := mul_le_mul_of_nonneg_left h2E (le_of_lt hX_pos)
        _ = (X : ℝ) / (8 * T) := by ring
    have h2 : (X : ℝ) * u ≤ (X : ℝ) / (8 * T) := by
      have : u ≤ 1 / (8 * T) := by linarith
      calc (X : ℝ) * u ≤ (X : ℝ) * (1 / (8 * T)) := mul_le_mul_of_nonneg_left this (le_of_lt hX_pos)
        _ = (X : ℝ) / (8 * T) := by ring
    have h3 : 2 * (r : ℝ) ≤ (X : ℝ) / (4 * T) := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 4 * T)]
      nlinarith
    have h4 : (X : ℝ) / (2 * T) ≤ 4 * (r : ℝ) * E / u := by
      have hfrac : (X : ℝ) / (8 * T) + (X : ℝ) / (8 * T) + (X : ℝ) / (4 * T) + (X : ℝ) / (2 * T) = (X : ℝ) / T := by ring
      linarith
    have h5 : 4 * (r : ℝ) * E / u ≤ 8 * T * E / u := by
      apply div_le_div_of_nonneg_right _ (le_of_lt hu_pos)
      nlinarith
    have h6 : (X : ℝ) / (2 * T) ≤ 8 * T * E / u := h4.trans h5
    have h7 : u * (X : ℝ) ≤ 16 * T ^ 2 * E := by
      have h6' := (le_div_iff₀ hu_pos).mp h6
      have h6'' := mul_le_mul_of_nonneg_right h6' (by positivity : (0 : ℝ) ≤ 2 * T)
      field_simp [ne_of_gt hT_pos] at h6''
      nlinarith
    rw [le_div_iff₀ hX_pos]
    nlinarith

/-- **Lemma 7.1 (`lem:rec`), Degree 2 (Quadratic Recurrence Estimate)**:
If `‖c₀ + c₁ x + β x²‖ ≤ E` on at least `X / T` integers in `[x₀, x₀ + X)`, with `T ≥ 2`,
`X ≥ 4096 * T^6`, and `0 < E ≤ 1 / (65536 * T^6)`, then there exists
`1 ≤ k ≤ 8192 * T^6` such that `‖k * β‖ ≤ 2^32 * T^12 * E / X^2`. -/
theorem lem_rec_quadratic (x0 : ℤ) (X : ℕ) (S : Finset ℤ) (c0 c1 β T E : ℝ)
    (hS_sub : S ⊆ Finset.Ico x0 (x0 + (X : ℤ)))
    (hT : 2 ≤ T)
    (hX : 4096 * T ^ 6 ≤ (X : ℝ))
    (hE_pos : 0 < E)
    (hE_ub : E ≤ 1 / (65536 * T ^ 6))
    (hcard : (X : ℝ) / T ≤ (S.card : ℝ))
    (hhits : ∀ x ∈ S, distInt (c0 + c1 * (x : ℝ) + β * (x : ℝ) ^ 2) ≤ E) :
    ∃ k : ℕ, 1 ≤ k ∧ (k : ℝ) ≤ 8192 * T ^ 6 ∧
      distInt ((k : ℝ) * β) ≤ (2 : ℝ) ^ 32 * T ^ 12 * E / (X : ℝ) ^ 2 := by
  have hT_pos : 0 < T := by linarith
  have hX_pos : (0 : ℝ) < (X : ℝ) := by linarith [show (0 : ℝ) < 4096 * T ^ 6 by positivity]
  -- Step 1: Pair counting over positive differences h ∈ [1, X)
  let Sh : ℕ → Finset ℤ := fun h => S.filter (fun x => x + (h : ℤ) ∈ S)
  let Hset : Finset ℕ := Finset.Ico 1 X
  have hsum_pairs : (∑ h ∈ Hset, (Sh h).card) = S.card * (S.card - 1) / 2 := by
    -- Bijection between ordered pairs (x, y) ∈ S × S with x < y and Σ_{h ∈ [1, X)} Sh h
    have h1 : (∑ h ∈ Hset, (Sh h).card) = ((S ×ˢ S).filter (fun p => p.1 < p.2)).card := by
      rw [← Finset.card_sigma]
      apply Finset.card_bij (fun p _ => (p.2, p.2 + (p.1 : ℤ)))
      · intro ⟨h, x⟩ hp
        rw [Finset.mem_sigma, Finset.mem_Ico, Finset.mem_filter] at hp
        rw [Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨hp.2.1, hp.2.2⟩, by omega⟩
      · intro ⟨h1, x1⟩ _ ⟨h2, x2⟩ _ heq
        simp only [Prod.mk.injEq] at heq
        simp only [Sigma.mk.inj_iff, heq_eq_eq]
        exact ⟨by omega, heq.1⟩
      · intro ⟨x, y⟩ hxy
        rw [Finset.mem_filter, Finset.mem_product] at hxy
        have hxI := Finset.mem_Ico.mp (hS_sub hxy.1.1)
        have hyI := Finset.mem_Ico.mp (hS_sub hxy.1.2)
        refine ⟨⟨(y - x).toNat, x⟩, ?_, ?_⟩
        · rw [Finset.mem_sigma, Finset.mem_Ico, Finset.mem_filter]
          dsimp only
          refine ⟨⟨by omega, by omega⟩, hxy.1.1, ?_⟩
          have : x + ((y - x).toNat : ℤ) = y := by omega
          rw [this]; exact hxy.1.2
        · simp only [Prod.mk.injEq, true_and]; omega
    rw [h1]
    have h2 : 2 * ((S ×ˢ S).filter (fun p => p.1 < p.2)).card + S.card = S.card * S.card := by
      have hdisj : ((S ×ˢ S).filter (fun p => p.1 < p.2)).card =
          ((S ×ˢ S).filter (fun p => p.2 < p.1)).card := by
        apply Finset.card_bij (fun p _ => (p.2, p.1))
        · intro p hp; simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢; exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
        · intro p1 _ p2 _ heq; simp only [Prod.mk.injEq] at heq; exact Prod.ext heq.2 heq.1
        · intro p hp; simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
          exact ⟨(p.2, p.1), ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩, rfl⟩
      have hdiag : ((S ×ˢ S).filter (fun p => p.1 = p.2)).card = S.card := by
        apply Finset.card_bij (fun p _ => p.1)
        · intro p hp; exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
        · intro p1 hp1 p2 hp2 heq
          have e1 := (Finset.mem_filter.mp hp1).2
          have e2 := (Finset.mem_filter.mp hp2).2
          exact Prod.ext heq (by rw [← e1, heq, e2])
        · intro x hx
          exact ⟨(x, x), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hx⟩, rfl⟩, rfl⟩
      have hpart : (S ×ˢ S).card =
          ((S ×ˢ S).filter (fun p => p.1 < p.2)).card +
          ((S ×ˢ S).filter (fun p => p.2 < p.1)).card +
          ((S ×ˢ S).filter (fun p => p.1 = p.2)).card := by
        have hlt_eq : (S ×ˢ S).filter (fun p => p.1 ≤ p.2) =
            (S ×ˢ S).filter (fun p => p.1 < p.2) ∪ (S ×ˢ S).filter (fun p => p.1 = p.2) := by
          ext ⟨a, b⟩; simp only [Finset.mem_filter, Finset.mem_union]
          constructor
          · rintro ⟨hmem, hle⟩; rcases lt_or_eq_of_le hle with h | h <;> [exact Or.inl ⟨hmem, h⟩; exact Or.inr ⟨hmem, h⟩]
          · rintro (⟨hmem, hlt⟩ | ⟨hmem, heq⟩) <;> exact ⟨hmem, by omega⟩
        have hdisj1 : Disjoint ((S ×ˢ S).filter (fun p => p.1 < p.2))
            ((S ×ˢ S).filter (fun p => p.1 = p.2)) := by
          rw [Finset.disjoint_left]; intro ⟨a, b⟩ h1 h2
          simp only [Finset.mem_filter] at h1 h2; omega
        have hsplit := Finset.card_filter_add_card_filter_not (s := S ×ˢ S) (p := fun p => p.1 ≤ p.2)
        have hnot : (S ×ˢ S).filter (fun p => ¬ p.1 ≤ p.2) = (S ×ˢ S).filter (fun p => p.2 < p.1) := by
          ext p; simp only [Finset.mem_filter, not_le]
        rw [hnot, hlt_eq, Finset.card_union_of_disjoint hdisj1] at hsplit
        omega
      rw [Finset.card_product] at hpart
      omega
    have h3 : S.card * (S.card - 1) = S.card * S.card - S.card := by
      cases hc : S.card with
      | zero => simp
      | succ m => simp [Nat.mul_succ]
    omega
  -- Lower bound on ∑_{h ∈ Hset} |Sh h| ≥ X^2 / (4 T^2)
  have hsum_real : (X : ℝ) ^ 2 / (4 * T ^ 2) ≤ ∑ h ∈ Hset, ((Sh h).card : ℝ) := by
    have hS_ge_2 : (2 : ℝ) ≤ (S.card : ℝ) := by
      have h1 : 4096 * T ^ 5 ≤ (X : ℝ) / T := by
        rw [le_div_iff₀ hT_pos]; linarith [show (4096 * T ^ 5) * T = 4096 * T ^ 6 by ring]
      have h2 : (1 : ℝ) ≤ T ^ 5 := one_le_pow₀ (by linarith)
      linarith
    have hnat_ge : 2 ≤ S.card := by exact_mod_cast hS_ge_2
    have hcast : (∑ h ∈ Hset, ((Sh h).card : ℝ)) = ((S.card * (S.card - 1) / 2 : ℕ) : ℝ) := by
      exact_mod_cast hsum_pairs
    rw [hcast]
    have heven : 2 ∣ S.card * (S.card - 1) := Nat.even_mul_pred_self S.card |> Even.two_dvd
    have hdiv_cast : ((S.card * (S.card - 1) / 2 : ℕ) : ℝ) =
        ((S.card : ℝ) * ((S.card : ℝ) - 1)) / 2 := by
      rw [Nat.cast_div heven (by norm_num)]
      rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ S.card), Nat.cast_one]
      norm_num
    rw [hdiv_cast]
    have hhalf : (S.card : ℝ) / 2 ≤ (S.card : ℝ) - 1 := by linarith
    have hmul : ((X : ℝ) / T) * (((X : ℝ) / T) / 2) ≤ (S.card : ℝ) * ((S.card : ℝ) - 1) := by
      have h0 : 0 ≤ (X : ℝ) / T := by positivity
      calc ((X : ℝ) / T) * (((X : ℝ) / T) / 2)
          ≤ (S.card : ℝ) * ((S.card : ℝ) / 2) := by nlinarith
        _ ≤ (S.card : ℝ) * ((S.card : ℝ) - 1) := by nlinarith
    have hsq : ((X : ℝ) / T) * (((X : ℝ) / T) / 2) / 2 = (X : ℝ) ^ 2 / (4 * T ^ 2) := by ring
    linarith
  -- Step 2: Rich differences h with |Sh h| ≥ X / (8 T^2)
  let Hrich := Hset.filter (fun h => (X : ℝ) / (8 * T ^ 2) ≤ ((Sh h).card : ℝ))
  have hHrich_card : (X : ℝ) / (8 * T ^ 2) ≤ (Hrich.card : ℝ) := by
    have hbound : ∀ h ∈ Hset, ((Sh h).card : ℝ) ≤ (X : ℝ) := by
      intro h _
      have : (Sh h).card ≤ (Finset.Ico x0 (x0 + (X : ℤ))).card :=
        Finset.card_le_card ((Finset.filter_subset _ _).trans hS_sub)
      have hicc : (Finset.Ico x0 (x0 + (X : ℤ))).card = X := by simp
      rw [hicc] at this
      exact_mod_cast this
    have hrich := rich_subset_card' Hset (fun h => ((Sh h).card : ℝ))
      ((X : ℝ) ^ 2 / (4 * T ^ 2)) (X : ℝ) ((X : ℝ) / (8 * T ^ 2)) hX_pos (by positivity) hsum_real hbound
    have hHset_card : (Hset.card : ℝ) ≤ (X : ℝ) := by
      have : Hset.card = X - 1 := by simp [Hset]
      rw [this]
      exact_mod_cast Nat.sub_le X 1
    have hnum : (X : ℝ) ^ 2 / (8 * T ^ 2) ≤
        (X : ℝ) ^ 2 / (4 * T ^ 2) - (Hset.card : ℝ) * ((X : ℝ) / (8 * T ^ 2)) := by
      have h0 : (Hset.card : ℝ) * ((X : ℝ) / (8 * T ^ 2)) ≤ (X : ℝ) * ((X : ℝ) / (8 * T ^ 2)) :=
        mul_le_mul_of_nonneg_right hHset_card (by positivity)
      have h1 : (X : ℝ) * ((X : ℝ) / (8 * T ^ 2)) = (X : ℝ) ^ 2 / (8 * T ^ 2) := by ring
      have h2 : (X : ℝ) ^ 2 / (4 * T ^ 2) = 2 * ((X : ℝ) ^ 2 / (8 * T ^ 2)) := by ring
      linarith
    calc (X : ℝ) / (8 * T ^ 2) = ((X : ℝ) ^ 2 / (8 * T ^ 2)) / (X : ℝ) := by
          field_simp [ne_of_gt hX_pos]
      _ ≤ ((X : ℝ) ^ 2 / (4 * T ^ 2) - (Hset.card : ℝ) * ((X : ℝ) / (8 * T ^ 2))) / (X : ℝ) :=
          div_le_div_of_nonneg_right hnum (le_of_lt hX_pos)
      _ ≤ (Hrich.card : ℝ) := hrich
  -- Step 3: For each rich h, apply lem_rec_linear to P(x+h) - P(x)
  have hlin_h : ∀ h ∈ Hrich,
      ∃ k : ℕ, 1 ≤ k ∧ (k : ℝ) ≤ 16 * T ^ 2 ∧
        distInt ((k : ℝ) * (2 * (h : ℝ) * β)) ≤ 4096 * T ^ 4 * E / (X : ℝ) := by
    intro h hh
    have hcard_h : (X : ℝ) / (8 * T ^ 2) ≤ ((Sh h).card : ℝ) := (Finset.mem_filter.mp hh).2
    have hres := lem_rec_linear x0 X (Sh h) (c1 * (h : ℝ) + β * (h : ℝ) ^ 2) (2 * (h : ℝ) * β)
      (8 * T ^ 2) (2 * E) ((Finset.filter_subset _ _).trans hS_sub)
      (by nlinarith)
      (by nlinarith [pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ T) (by norm_num : 2 ≤ 6)])
      (by positivity)
      (by
        have hT4 : 1 ≤ T ^ 4 := one_le_pow₀ (by linarith)
        have h1 : 256 * T ^ 2 ≤ 65536 * T ^ 6 := by nlinarith
        have h2 : 1 / (65536 * T ^ 6) ≤ 1 / (256 * T ^ 2) :=
          one_div_le_one_div_of_le (by positivity) h1
        have h3 : 2 * (1 / (256 * T ^ 2)) = 1 / (16 * (8 * T ^ 2)) := by ring
        linarith)
      hcard_h
      (by
        intro x hx
        have hxS : x ∈ S := (Finset.mem_filter.mp hx).1
        have hxhS : x + (h : ℤ) ∈ S := (Finset.mem_filter.mp hx).2
        have hdiff_id : (c1 * (h : ℝ) + β * (h : ℝ) ^ 2) + 2 * (h : ℝ) * β * (x : ℝ) =
            (c0 + c1 * ((x + (h : ℤ) : ℤ) : ℝ) + β * ((x + (h : ℤ) : ℤ) : ℝ) ^ 2) -
            (c0 + c1 * (x : ℝ) + β * (x : ℝ) ^ 2) := by
          push_cast; ring
        rw [hdiff_id]
        exact (distInt_sub_le _ _).trans (by linarith [hhits _ hxhS, hhits _ hxS]))
    rcases hres with ⟨k, hk1, hk2, hk3⟩
    refine ⟨k, hk1, by linarith, ?_⟩
    have : 32 * (8 * T ^ 2) ^ 2 * (2 * E) / (X : ℝ) = 4096 * T ^ 4 * E / (X : ℝ) := by ring
    linarith
  -- Step 4: Pigeonhole the multiplier k ∈ [1, ⌊16 T^2⌋]
  let Kmax : ℕ := ⌊16 * T ^ 2⌋₊
  let kOf : ℕ → ℕ := fun h =>
    if hh : h ∈ Hrich then (hlin_h h hh).choose else 1
  have hkOf_mem : ∀ h ∈ Hrich, kOf h ∈ Finset.Icc 1 Kmax := by
    intro h hh
    simp only [kOf, hh, ↓reduceDIte, Finset.mem_Icc]
    have hspec := (hlin_h h hh).choose_spec
    exact ⟨hspec.1, Nat.le_floor hspec.2.1⟩
  have hKmax_pos : 0 < Kmax := by
    have : (1 : ℝ) ≤ 16 * T ^ 2 := by nlinarith
    exact Nat.floor_pos.mpr this
  have hKmax_le : (Kmax : ℝ) ≤ 16 * T ^ 2 := Nat.floor_le (by positivity)
  have hsum_fib : (Hrich.card : ℝ) =
      ∑ k ∈ Finset.Icc 1 Kmax, ((Hrich.filter (fun h => kOf h = k)).card : ℝ) := by
    have hnat := Finset.card_eq_sum_card_fiberwise (f := kOf) (s := Hrich) (t := Finset.Icc 1 Kmax) hkOf_mem
    exact_mod_cast hnat
  have hex_k : ∃ k ∈ Finset.Icc 1 Kmax,
      (X : ℝ) / (128 * T ^ 4) ≤ ((Hrich.filter (fun h => kOf h = k)).card : ℝ) := by
    by_contra hall
    push Not at hall
    have hlt : ∑ k ∈ Finset.Icc 1 Kmax, ((Hrich.filter (fun h => kOf h = k)).card : ℝ) <
        ((Finset.Icc 1 Kmax).card : ℝ) * ((X : ℝ) / (128 * T ^ 4)) := by
      have hne : (Finset.Icc 1 Kmax).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hKmax_pos⟩⟩
      calc ∑ k ∈ Finset.Icc 1 Kmax, ((Hrich.filter (fun h => kOf h = k)).card : ℝ)
          < ∑ _k ∈ Finset.Icc 1 Kmax, ((X : ℝ) / (128 * T ^ 4)) :=
            Finset.sum_lt_sum_of_nonempty hne hall
        _ = ((Finset.Icc 1 Kmax).card : ℝ) * ((X : ℝ) / (128 * T ^ 4)) := by simp
    have hIcc_card : ((Finset.Icc 1 Kmax).card : ℝ) = (Kmax : ℝ) := by
      simp [Nat.card_Icc]
    rw [hIcc_card, ← hsum_fib] at hlt
    have hprod : (Kmax : ℝ) * ((X : ℝ) / (128 * T ^ 4)) ≤ (X : ℝ) / (8 * T ^ 2) := by
      calc (Kmax : ℝ) * ((X : ℝ) / (128 * T ^ 4))
          ≤ (16 * T ^ 2) * ((X : ℝ) / (128 * T ^ 4)) :=
            mul_le_mul_of_nonneg_right hKmax_le (by positivity)
        _ = (X : ℝ) / (8 * T ^ 2) := by field_simp [ne_of_gt hT_pos]; ring
    linarith
  rcases hex_k with ⟨k1, hk1_mem, hk1_card⟩
  have hk1_ge : 1 ≤ k1 := (Finset.mem_Icc.mp hk1_mem).1
  have hk1_le : (k1 : ℝ) ≤ 16 * T ^ 2 :=
    (by exact_mod_cast (Finset.mem_Icc.mp hk1_mem).2 : (k1 : ℝ) ≤ (Kmax : ℝ)).trans hKmax_le
  -- Step 5: Apply lem_rec_linear in h on Hk1 = (Hrich.filter (kOf h = k1)) mapped to ℤ
  let Hk1_int : Finset ℤ := (Hrich.filter (fun h => kOf h = k1)).image Int.ofNat
  have hHk1_card : (X : ℝ) / (128 * T ^ 4) ≤ (Hk1_int.card : ℝ) := by
    rw [Finset.card_image_of_injective _ Int.ofNat_injective]
    exact hk1_card
  have hHk1_sub : Hk1_int ⊆ Finset.Ico (0 : ℤ) (0 + (X : ℤ)) := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨h, hh, rfl⟩
    have hh1 := Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hh).1).1
    rw [Finset.mem_Ico]; simp only [Int.ofNat_eq_natCast]; omega
  have hres2 := lem_rec_linear 0 X Hk1_int 0 (2 * (k1 : ℝ) * β)
    (128 * T ^ 4) (4096 * T ^ 4 * E / (X : ℝ)) hHk1_sub
    (by nlinarith [pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ T) (by norm_num : 1 ≤ 4)])
    (by
      have hT2 : 4 ≤ T ^ 2 := by nlinarith
      have hT4 : 0 ≤ T ^ 4 := by positivity
      have h1 : 16 * (128 * T ^ 4) = 2048 * T ^ 4 := by ring
      have h2 : 2048 * T ^ 4 ≤ 4096 * T ^ 6 := by
        calc 2048 * T ^ 4 ≤ 4096 * T ^ 4 := by nlinarith
          _ ≤ 4096 * (T ^ 4 * T ^ 2) := by
              have : T ^ 4 ≤ T ^ 4 * T ^ 2 := by nlinarith
              nlinarith
          _ = 4096 * T ^ 6 := by ring
      linarith)
    (by positivity)
    (by
      rw [div_le_div_iff₀ hX_pos (by positivity)]
      have hE1 : E * (65536 * T ^ 6) ≤ 1 := (le_div_iff₀ (by positivity)).mp (by simpa [one_div] using hE_ub)
      have hT6 : 1 ≤ T ^ 6 := one_le_pow₀ (by linarith)
      have hT2 : 1 ≤ T ^ 2 := one_le_pow₀ (by linarith)
      have hmul : (4096 * T ^ 4 * E) * (16 * (128 * T ^ 4)) = (E * (65536 * T ^ 6)) * (128 * T ^ 2) := by ring
      rw [hmul]
      calc (E * (65536 * T ^ 6)) * (128 * T ^ 2)
          ≤ 1 * (128 * T ^ 2) := mul_le_mul_of_nonneg_right hE1 (by positivity)
        _ = 128 * T ^ 2 := by ring
        _ ≤ 4096 * T ^ 6 := by
            have : T ^ 2 ≤ T ^ 6 := pow_le_pow_right₀ (by linarith) (by norm_num)
            nlinarith
        _ ≤ 1 * (X : ℝ) := by linarith)
    hHk1_card
    (by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨h, hh, rfl⟩
      have hh_rich : h ∈ Hrich := (Finset.mem_filter.mp hh).1
      have hk_eq : kOf h = k1 := (Finset.mem_filter.mp hh).2
      have hspec := (hlin_h h hh_rich).choose_spec.2.2
      have hchoose : (hlin_h h hh_rich).choose = k1 := by
        simpa [kOf, hh_rich] using hk_eq
      rw [hchoose] at hspec
      have heq : 0 + 2 * (k1 : ℝ) * β * ((Int.ofNat h : ℤ) : ℝ) = (k1 : ℝ) * (2 * (h : ℝ) * β) := by
        simp only [Int.ofNat_eq_natCast, Int.cast_natCast]; ring
      rw [heq]; exact hspec)
  rcases hres2 with ⟨k2, hk2_ge, hk2_le, hk2_dist⟩
  refine ⟨2 * k1 * k2, Nat.mul_pos (Nat.mul_pos (by decide) hk1_ge) hk2_ge, ?_, ?_⟩
  · push_cast
    calc 2 * (k1 : ℝ) * (k2 : ℝ)
        ≤ 2 * (16 * T ^ 2) * (2 * (128 * T ^ 4)) := by
          have h1 : 2 * (k1 : ℝ) ≤ 2 * (16 * T ^ 2) := by linarith
          exact mul_le_mul h1 hk2_le (Nat.cast_nonneg k2) (by positivity)
      _ = 8192 * T ^ 6 := by ring
  · have hmul_eq : ((2 * k1 * k2 : ℕ) : ℝ) * β = (k2 : ℝ) * (2 * (k1 : ℝ) * β) := by
      push_cast; ring
    rw [hmul_eq]
    have hconst : 32 * (128 * T ^ 4) ^ 2 * (4096 * T ^ 4 * E / (X : ℝ)) / (X : ℝ) =
        (2 : ℝ) ^ 31 * T ^ 12 * E / (X : ℝ) ^ 2 := by
      field_simp [ne_of_gt hX_pos]; ring
    have hle2 : (2 : ℝ) ^ 31 * T ^ 12 * E / (X : ℝ) ^ 2 ≤ (2 : ℝ) ^ 32 * T ^ 12 * E / (X : ℝ) ^ 2 := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      nlinarith [pow_nonneg (le_of_lt hT_pos) 12]
    linarith


/-- Generic pigeonhole over a finite multiplier range `[1, K]`. -/
private lemma pigeonhole_multiplier {α : Type*} (S : Finset α) (f : α → ℕ) (K : ℕ) (M : ℝ)
    (hK : 0 < K) (hM : M ≤ (S.card : ℝ))
    (hmaps : ∀ a ∈ S, 1 ≤ f a ∧ f a ≤ K) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ K ∧ M / (K : ℝ) ≤ ((S.filter (fun a => f a = k)).card : ℝ) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  by_contra hall
  push Not at hall
  have hne : (Finset.Icc 1 K).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hK⟩⟩
  have hsum : (S.card : ℝ) = ∑ k ∈ Finset.Icc 1 K, ((S.filter (fun a => f a = k)).card : ℝ) := by
    have hnat := Finset.card_eq_sum_card_fiberwise (f := f) (s := S) (t := Finset.Icc 1 K)
      (fun a ha => Finset.mem_Icc.mpr (hmaps a ha))
    exact_mod_cast hnat
  have hlt : ∑ k ∈ Finset.Icc 1 K, ((S.filter (fun a => f a = k)).card : ℝ) <
      ∑ _k ∈ Finset.Icc 1 K, (M / (K : ℝ)) := by
    apply Finset.sum_lt_sum_of_nonempty hne
    intro k hk
    have hk' := Finset.mem_Icc.mp hk
    exact hall k hk'.1 hk'.2
  simp only [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel] at hlt
  rw [← hsum] at hlt
  have hcancel : (K : ℝ) * (M / (K : ℝ)) = M := mul_div_cancel₀ M (ne_of_gt hK_pos)
  linarith

/-- Helper for `lem_joint_core`: eliminate `e, e'` when `R > T^10` via two calls to `lem_rec_linear`. -/
private lemma lem_joint_reduce_R_large (D R H g k1 : ℕ) (T E β : ℝ)
    (B3_k1 : Finset (ℕ × ℕ × ℕ))
    (hD : 1 ≤ D) (hR : 1 ≤ R) (hk1_ge : 1 ≤ k1) (hk1_le : (k1 : ℝ) ≤ 4 * T)
    (hT : (2 : ℝ) ^ 20 ≤ T) (hH : T ^ 10 ≤ (H : ℝ))
    (hRbig : T ^ 10 < (R : ℝ))
    (hE_pos : 0 < E) (hE_inv : E ≤ 1 / T ^ 200)
    (hcard : (D : ℝ) * (R : ℝ) ^ 2 / (8 * T ^ 2) ≤ (B3_k1.card : ℝ))
    (hprop : ∀ t ∈ B3_k1,
      t.1 ∈ Finset.Ico D (2 * D) ∧ t.2.1 ∈ Finset.Ico R (2 * R) ∧ t.2.2 ∈ Finset.Ico R (2 * R) ∧
      distInt (((k1 : ℝ) * (t.1 : ℝ) ^ 2 * (g : ℝ) ^ 2 * (t.2.1 : ℝ) * (t.2.2 : ℝ)) * β) ≤
        128 * T ^ 2 * E / (H : ℝ)) :
    ∃ (mR : ℕ) (D_good : Finset ℕ),
      1 ≤ mR ∧ (mR : ℝ) ≤ (2 : ℝ) ^ 18 * T ^ 21 ∧
      D_good ⊆ Finset.Ico D (2 * D) ∧
      (D : ℝ) / ((2 : ℝ) ^ 21 * T ^ 8) ≤ (D_good.card : ℝ) ∧
      ∀ d ∈ D_good,
        distInt (((mR : ℝ) * (d : ℝ) ^ 2 * (g : ℝ) ^ 2) * β) ≤
          (2 : ℝ) ^ 30 * T ^ 22 * E / ((H : ℝ) * (R : ℝ) ^ 2) := by
  have hT_pos : 0 < T := by positivity
  have hT_ge_2 : 2 ≤ T := by linarith [show (2 : ℝ) ≤ (2 : ℝ) ^ 20 by norm_num]
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
  have hH_pos : (0 : ℝ) < (H : ℝ) := by linarith [show (0 : ℝ) < T ^ 10 by positivity]
  have hE1 : E * T ^ 200 ≤ 1 := (le_div_iff₀ (by positivity)).mp hE_inv
  -- Step 1: Reduce e' on B2 = [D, 2D) × [R, 2R)
  let B2 : Finset (ℕ × ℕ) := Finset.Ico D (2 * D) ×ˢ Finset.Ico R (2 * R)
  have hB2_card : (B2.card : ℝ) = (D : ℝ) * (R : ℝ) := by
    simp only [B2, Finset.card_product, Nat.card_Ico]
    have h1 : 2 * D - D = D := by omega
    have h2 : 2 * R - R = R := by omega
    rw [h1, h2]; push_cast; ring
  let e'Count : ℕ × ℕ → ℝ := fun p =>
    (((Finset.Ico R (2 * R)).filter (fun e' => (p.1, p.2, e') ∈ B3_k1)).card : ℝ)
  have hsum_B2 : (D : ℝ) * (R : ℝ) ^ 2 / (8 * T ^ 2) ≤ ∑ p ∈ B2, e'Count p := by
    have hnat : B3_k1.card = ∑ p ∈ B2, ((Finset.Ico R (2 * R)).filter (fun e' => (p.1, p.2, e') ∈ B3_k1)).card := by
      rw [← Finset.card_sigma]
      apply Finset.card_bij (fun t _ => ⟨(t.1, t.2.1), t.2.2⟩)
      · intro t ht
        have ht' := hprop t ht
        simp only [B2, Finset.mem_sigma, Finset.mem_product, Finset.mem_filter]
        exact ⟨⟨ht'.1, ht'.2.1⟩, ht'.2.2.1, ht⟩
      · intro t1 _ t2 _ heq
        simp only [Sigma.mk.inj_iff, Prod.mk.injEq, heq_eq_eq] at heq
        exact Prod.ext heq.1.1 (Prod.ext heq.1.2 heq.2)
      · intro ⟨⟨d, e⟩, e'⟩ hp
        simp only [B2, Finset.mem_sigma, Finset.mem_product, Finset.mem_filter] at hp
        exact ⟨(d, e, e'), hp.2.2, rfl⟩
    have hcast : (B3_k1.card : ℝ) = ∑ p ∈ B2, e'Count p := by
      dsimp only [e'Count]; exact_mod_cast hnat
    linarith
  let B2_rich := B2.filter (fun p => (R : ℝ) / (16 * T ^ 2) ≤ e'Count p)
  have hB2_rich_card : (D : ℝ) * (R : ℝ) / (16 * T ^ 2) ≤ (B2_rich.card : ℝ) := by
    have hrich := rich_subset_card' B2 e'Count
      ((D : ℝ) * (R : ℝ) ^ 2 / (8 * T ^ 2)) (R : ℝ) ((R : ℝ) / (16 * T ^ 2)) hR_pos (by positivity)
      hsum_B2 (by
        intro p _
        have hle : ((Finset.Ico R (2 * R)).filter (fun e' => (p.1, p.2, e') ∈ B3_k1)).card ≤
            (Finset.Ico R (2 * R)).card := Finset.card_filter_le _ _
        have hc : (Finset.Ico R (2 * R)).card = R := by simp; omega
        rw [hc] at hle; exact Nat.cast_le.mpr hle)
    rw [hB2_card] at hrich
    have hsimp : ((D : ℝ) * (R : ℝ) ^ 2 / (8 * T ^ 2) -
        (D : ℝ) * (R : ℝ) * ((R : ℝ) / (16 * T ^ 2))) / (R : ℝ) =
        (D : ℝ) * (R : ℝ) / (16 * T ^ 2) := by
      field_simp [ne_of_gt hR_pos, ne_of_gt hT_pos]; ring
    linarith
  have hlin_p : ∀ p ∈ B2_rich,
      ∃ k2 : ℕ, 1 ≤ k2 ∧ (k2 : ℝ) ≤ 32 * T ^ 2 ∧
        distInt ((k2 : ℝ) * ((k1 : ℝ) * (p.1 : ℝ) ^ 2 * (g : ℝ) ^ 2 * (p.2 : ℝ) * β)) ≤
          (2 : ℝ) ^ 20 * T ^ 6 * E / ((H : ℝ) * (R : ℝ)) := by
    intro p hp
    have hcp := (Finset.mem_filter.mp hp).2
    let Se' : Finset ℤ := ((Finset.Ico R (2 * R)).filter (fun e' => (p.1, p.2, e') ∈ B3_k1)).image Int.ofNat
    have hSe'_card : (R : ℝ) / (16 * T ^ 2) ≤ (Se'.card : ℝ) := by
      rw [Finset.card_image_of_injective _ Int.ofNat_injective]; exact hcp
    have hSe'_sub : Se' ⊆ Finset.Ico (R : ℤ) ((R : ℤ) + (R : ℤ)) := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨e', he', rfl⟩
      have he'I := Finset.mem_Ico.mp (Finset.mem_filter.mp he').1
      rw [Finset.mem_Ico]; simp only [Int.ofNat_eq_natCast]; omega
    have hR_big' : 16 * (16 * T ^ 2) ≤ (R : ℝ) := by
      have hT2 : 256 ≤ T := by linarith [show (256 : ℝ) ≤ (2 : ℝ) ^ 20 by norm_num]
      have : 256 * T ^ 2 ≤ T ^ 10 := by
        calc 256 * T ^ 2 ≤ T * T ^ 2 := mul_le_mul_of_nonneg_right hT2 (by positivity)
          _ = T ^ 3 := by ring
          _ ≤ T ^ 10 := pow_le_pow_right₀ (by linarith) (by norm_num)
      linarith
    have hE1_ub : 128 * T ^ 2 * E / (H : ℝ) ≤ 1 / (16 * (16 * T ^ 2)) := by
      rw [div_le_div_iff₀ hH_pos (by positivity)]
      have h2 : 128 * 256 * T ^ 4 ≤ T ^ 200 := by
        have hT2 : 32768 ≤ T := by linarith [show (32768 : ℝ) ≤ (2 : ℝ) ^ 20 by norm_num]
        calc 128 * 256 * T ^ 4 = 32768 * T ^ 4 := by ring
          _ ≤ T * T ^ 4 := mul_le_mul_of_nonneg_right hT2 (by positivity)
          _ = T ^ 5 := by ring
          _ ≤ T ^ 200 := pow_le_pow_right₀ (by linarith) (by norm_num)
      have h4 : 1 ≤ (H : ℝ) := by linarith [one_le_pow₀ (by linarith : (1 : ℝ) ≤ T) (n := 10)]
      calc 128 * T ^ 2 * E * (16 * (16 * T ^ 2)) = (128 * 256 * T ^ 4) * E := by ring
        _ ≤ T ^ 200 * E := mul_le_mul_of_nonneg_right h2 (le_of_lt hE_pos)
        _ = E * T ^ 200 := by ring
        _ ≤ 1 := hE1
        _ ≤ 1 * (H : ℝ) := by linarith
    have hT2_ge : 2 ≤ 16 * T ^ 2 := by linarith [one_le_pow₀ (by linarith : (1 : ℝ) ≤ T) (n := 2)]
    have hres := lem_rec_linear (R : ℤ) R Se' 0 ((k1 : ℝ) * (p.1 : ℝ) ^ 2 * (g : ℝ) ^ 2 * (p.2 : ℝ) * β)
      (16 * T ^ 2) (128 * T ^ 2 * E / (H : ℝ)) hSe'_sub hT2_ge hR_big' (by positivity)
      hE1_ub hSe'_card (by
        intro z hz
        rcases Finset.mem_image.mp hz with ⟨e', he', rfl⟩
        have hp' := (hprop (p.1, p.2, e') (Finset.mem_filter.mp he').2).2.2.2
        convert hp' using 2; simp only [Int.ofNat_eq_natCast, Int.cast_natCast]; ring)
    rcases hres with ⟨k2, hk2_ge, hk2_le, hk2_dist⟩
    refine ⟨k2, hk2_ge, by linarith, ?_⟩
    have hcalc : 32 * (16 * T ^ 2) ^ 2 * (128 * T ^ 2 * E / (H : ℝ)) / (R : ℝ) =
        (2 : ℝ) ^ 20 * T ^ 6 * E / ((H : ℝ) * (R : ℝ)) := by
      field_simp [ne_of_gt hH_pos, ne_of_gt hR_pos]; ring
    linarith
  -- Pigeonhole k2 ∈ [1, ⌊32 T^2⌋]
  let K2 : ℕ := ⌊32 * T ^ 2⌋₊
  have hK2_pos : 0 < K2 := Nat.floor_pos.mpr (by linarith [one_le_pow₀ (by linarith : (1 : ℝ) ≤ T) (n := 2)])
  have hK2_le : (K2 : ℝ) ≤ 32 * T ^ 2 := Nat.floor_le (by positivity)
  let k2Of : ℕ × ℕ → ℕ := fun p => if hp : p ∈ B2_rich then (hlin_p p hp).choose else 1
  obtain ⟨k2, hk2_ge, hk2_leK, hk2_card_raw⟩ := pigeonhole_multiplier B2_rich k2Of K2
    ((D : ℝ) * (R : ℝ) / (16 * T ^ 2)) hK2_pos hB2_rich_card
    (fun p hp => by
      simp only [k2Of, hp, ↓reduceDIte]
      exact ⟨(hlin_p p hp).choose_spec.1, Nat.le_floor (hlin_p p hp).choose_spec.2.1⟩)
  have hk2_le : (k2 : ℝ) ≤ 32 * T ^ 2 := (by exact_mod_cast hk2_leK : (k2 : ℝ) ≤ (K2 : ℝ)).trans hK2_le
  set B2_k2 := B2_rich.filter (fun p => k2Of p = k2)
  have hk2_card : (D : ℝ) * (R : ℝ) / (512 * T ^ 4) ≤ (B2_k2.card : ℝ) := by
    calc (D : ℝ) * (R : ℝ) / (512 * T ^ 4)
        = ((D : ℝ) * (R : ℝ) / (16 * T ^ 2)) / (32 * T ^ 2) := by field_simp [ne_of_gt hT_pos]; ring
      _ ≤ ((D : ℝ) * (R : ℝ) / (16 * T ^ 2)) / (K2 : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast hK2_pos) hK2_le
      _ ≤ (B2_k2.card : ℝ) := hk2_card_raw
  -- Step 2: Reduce e on [D, 2D)
  let eCount : ℕ → ℝ := fun d =>
    (((Finset.Ico R (2 * R)).filter (fun e => (d, e) ∈ B2_k2)).card : ℝ)
  have hsum_D : (D : ℝ) * (R : ℝ) / (512 * T ^ 4) ≤ ∑ d ∈ Finset.Ico D (2 * D), eCount d := by
    have hnat : B2_k2.card = ∑ d ∈ Finset.Ico D (2 * D), ((Finset.Ico R (2 * R)).filter (fun e => (d, e) ∈ B2_k2)).card := by
      rw [← Finset.card_sigma]
      apply Finset.card_bij (fun p _ => ⟨p.1, p.2⟩)
      · intro p hp
        have hpB2 : p ∈ B2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
        simp only [B2, Finset.mem_product] at hpB2
        simp only [Finset.mem_sigma, Finset.mem_filter]
        exact ⟨hpB2.1, hpB2.2, hp⟩
      · intro p1 _ p2 _ heq
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
        exact Prod.ext heq.1 heq.2
      · intro ⟨d, e⟩ hp
        simp only [Finset.mem_sigma, Finset.mem_filter] at hp
        exact ⟨(d, e), hp.2.2, rfl⟩
    have hcast : (B2_k2.card : ℝ) = ∑ d ∈ Finset.Ico D (2 * D), eCount d := by
      dsimp only [eCount]; exact_mod_cast hnat
    linarith
  let D_rich := (Finset.Ico D (2 * D)).filter (fun d => (R : ℝ) / (1024 * T ^ 4) ≤ eCount d)
  have hD_rich_card : (D : ℝ) / (1024 * T ^ 4) ≤ (D_rich.card : ℝ) := by
    have hrich := rich_subset_card' (Finset.Ico D (2 * D)) eCount
      ((D : ℝ) * (R : ℝ) / (512 * T ^ 4)) (R : ℝ) ((R : ℝ) / (1024 * T ^ 4)) hR_pos (by positivity)
      hsum_D (by
        intro d _
        have hle : ((Finset.Ico R (2 * R)).filter (fun e => (d, e) ∈ B2_k2)).card ≤
            (Finset.Ico R (2 * R)).card := Finset.card_filter_le _ _
        have hc : (Finset.Ico R (2 * R)).card = R := by simp; omega
        rw [hc] at hle; exact Nat.cast_le.mpr hle)
    have hDcard : ((Finset.Ico D (2 * D)).card : ℝ) = (D : ℝ) := by
      have : (Finset.Ico D (2 * D)).card = D := by simp; omega
      exact_mod_cast this
    rw [hDcard] at hrich
    have hsimp : ((D : ℝ) * (R : ℝ) / (512 * T ^ 4) -
        (D : ℝ) * ((R : ℝ) / (1024 * T ^ 4))) / (R : ℝ) =
        (D : ℝ) / (1024 * T ^ 4) := by
      field_simp [ne_of_gt hR_pos, ne_of_gt hT_pos]; ring
    linarith
  have hlin_d : ∀ d ∈ D_rich,
      ∃ k3 : ℕ, 1 ≤ k3 ∧ (k3 : ℝ) ≤ 2048 * T ^ 4 ∧
        distInt ((k3 : ℝ) * ((k2 : ℝ) * (k1 : ℝ) * (d : ℝ) ^ 2 * (g : ℝ) ^ 2 * β)) ≤
          (2 : ℝ) ^ 30 * T ^ 22 * E / ((H : ℝ) * (R : ℝ) ^ 2) := by
    intro d hd
    have hcd := (Finset.mem_filter.mp hd).2
    let Se : Finset ℤ := ((Finset.Ico R (2 * R)).filter (fun e => (d, e) ∈ B2_k2)).image Int.ofNat
    have hSe_card : (R : ℝ) / (1024 * T ^ 4) ≤ (Se.card : ℝ) := by
      rw [Finset.card_image_of_injective _ Int.ofNat_injective]; exact hcd
    have hSe_sub : Se ⊆ Finset.Ico (R : ℤ) ((R : ℤ) + (R : ℤ)) := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨e, he, rfl⟩
      have heI := Finset.mem_Ico.mp (Finset.mem_filter.mp he).1
      rw [Finset.mem_Ico]; simp only [Int.ofNat_eq_natCast]; omega
    have hR_big' : 16 * (1024 * T ^ 4) ≤ (R : ℝ) := by
      have hT2 : 16384 ≤ T := by linarith [show (16384 : ℝ) ≤ (2 : ℝ) ^ 20 by norm_num]
      have : 16 * (1024 * T ^ 4) ≤ T ^ 10 := by
        calc 16 * (1024 * T ^ 4) = 16384 * T ^ 4 := by ring
          _ ≤ T * T ^ 4 := mul_le_mul_of_nonneg_right hT2 (by positivity)
          _ = T ^ 5 := by ring
          _ ≤ T ^ 10 := pow_le_pow_right₀ (by linarith) (by norm_num)
      linarith
    have hE2_ub : (2 : ℝ) ^ 20 * T ^ 6 * E / ((H : ℝ) * (R : ℝ)) ≤ 1 / (16 * (1024 * T ^ 4)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h2 : (2 : ℝ) ^ 20 * (16 * 1024) * T ^ 10 ≤ T ^ 200 := by
        have hT3 : 16 * 1024 ≤ T := by linarith [show (16 * 1024 : ℝ) ≤ (2 : ℝ) ^ 20 by norm_num]
        have hprod : (2 : ℝ) ^ 20 * (16 * 1024) ≤ T * T := mul_le_mul hT hT3 (by positivity) (by positivity)
        calc (2 : ℝ) ^ 20 * (16 * 1024) * T ^ 10 ≤ (T * T) * T ^ 10 := mul_le_mul_of_nonneg_right hprod (by positivity)
          _ = T ^ 12 := by ring
          _ ≤ T ^ 200 := pow_le_pow_right₀ (by linarith) (by norm_num)
      have h3 : 1 ≤ (H : ℝ) * (R : ℝ) := by
        have hH1 : 1 ≤ (H : ℝ) := by linarith [one_le_pow₀ (by linarith : (1 : ℝ) ≤ T) (n := 10)]
        have hR1 : 1 ≤ (R : ℝ) := by exact_mod_cast hR
        exact one_le_mul_of_one_le_of_one_le hH1 hR1
      calc (2 : ℝ) ^ 20 * T ^ 6 * E * (16 * (1024 * T ^ 4))
          = ((2 : ℝ) ^ 20 * (16 * 1024) * T ^ 10) * E := by ring
        _ ≤ T ^ 200 * E := mul_le_mul_of_nonneg_right h2 (le_of_lt hE_pos)
        _ = E * T ^ 200 := by ring
        _ ≤ 1 := hE1
        _ ≤ 1 * ((H : ℝ) * (R : ℝ)) := by linarith
    have hT4_ge : 2 ≤ 1024 * T ^ 4 := by
      have : 1 ≤ T ^ 4 := one_le_pow₀ (by linarith)
      linarith
    have hres := lem_rec_linear (R : ℤ) R Se 0 ((k2 : ℝ) * (k1 : ℝ) * (d : ℝ) ^ 2 * (g : ℝ) ^ 2 * β)
      (1024 * T ^ 4) ((2 : ℝ) ^ 20 * T ^ 6 * E / ((H : ℝ) * (R : ℝ))) hSe_sub
      hT4_ge hR_big' (by positivity) hE2_ub hSe_card (by
        intro z hz
        rcases Finset.mem_image.mp hz with ⟨e, he, rfl⟩
        have hp_mem : (d, e) ∈ B2_k2 := (Finset.mem_filter.mp he).2
        have hp_rich : (d, e) ∈ B2_rich := (Finset.mem_filter.mp hp_mem).1
        have hk2_eq : k2Of (d, e) = k2 := (Finset.mem_filter.mp hp_mem).2
        have hspec := (hlin_p (d, e) hp_rich).choose_spec.2.2
        have hch : (hlin_p (d, e) hp_rich).choose = k2 := by simpa [k2Of, hp_rich] using hk2_eq
        rw [hch] at hspec
        convert hspec using 2; simp only [Int.ofNat_eq_natCast, Int.cast_natCast]; ring)
    rcases hres with ⟨k3, hk3_ge, hk3_le, hk3_dist⟩
    refine ⟨k3, hk3_ge, by linarith, ?_⟩
    have hcalc : 32 * (1024 * T ^ 4) ^ 2 * ((2 : ℝ) ^ 20 * T ^ 6 * E / ((H : ℝ) * (R : ℝ))) / (R : ℝ) =
        (2 : ℝ) ^ 45 * T ^ 14 * E / ((H : ℝ) * (R : ℝ) ^ 2) := by
      field_simp [ne_of_gt hH_pos, ne_of_gt hR_pos]; ring
    have hpow : (2 : ℝ) ^ 45 * T ^ 14 ≤ (2 : ℝ) ^ 30 * T ^ 22 := by
      have h15 : (2 : ℝ) ^ 15 ≤ T ^ 8 := by
        calc (2 : ℝ) ^ 15 ≤ (2 : ℝ) ^ 20 := by norm_num
          _ ≤ T := hT
          _ ≤ T ^ 8 := le_self_pow₀ (by linarith) (by norm_num)
      calc (2 : ℝ) ^ 45 * T ^ 14 = ((2 : ℝ) ^ 15) * ((2 : ℝ) ^ 30 * T ^ 14) := by ring
        _ ≤ T ^ 8 * ((2 : ℝ) ^ 30 * T ^ 14) := mul_le_mul_of_nonneg_right h15 (by positivity)
        _ = (2 : ℝ) ^ 30 * T ^ 22 := by ring
    calc distInt ((k3 : ℝ) * ((k2 : ℝ) * (k1 : ℝ) * (d : ℝ) ^ 2 * (g : ℝ) ^ 2 * β))
        ≤ (2 : ℝ) ^ 45 * T ^ 14 * E / ((H : ℝ) * (R : ℝ) ^ 2) := by linarith
      _ ≤ (2 : ℝ) ^ 30 * T ^ 22 * E / ((H : ℝ) * (R : ℝ) ^ 2) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_right hpow (le_of_lt hE_pos)
  -- Pigeonhole k3 ∈ [1, ⌊2048 T^4⌋]
  let K3 : ℕ := ⌊2048 * T ^ 4⌋₊
  have hK3_pos : 0 < K3 := Nat.floor_pos.mpr (by linarith [one_le_pow₀ (by linarith : (1 : ℝ) ≤ T) (n := 4)])
  have hK3_le : (K3 : ℝ) ≤ 2048 * T ^ 4 := Nat.floor_le (by positivity)
  let k3Of : ℕ → ℕ := fun d => if hd : d ∈ D_rich then (hlin_d d hd).choose else 1
  obtain ⟨k3, hk3_ge, hk3_leK, hk3_card_raw⟩ := pigeonhole_multiplier D_rich k3Of K3
    ((D : ℝ) / (1024 * T ^ 4)) hK3_pos hD_rich_card
    (fun d hd => by
      simp only [k3Of, hd, ↓reduceDIte]
      exact ⟨(hlin_d d hd).choose_spec.1, Nat.le_floor (hlin_d d hd).choose_spec.2.1⟩)
  have hk3_le : (k3 : ℝ) ≤ 2048 * T ^ 4 := (by exact_mod_cast hk3_leK : (k3 : ℝ) ≤ (K3 : ℝ)).trans hK3_le
  refine ⟨k3 * k2 * k1, D_rich.filter (fun d => k3Of d = k3),
    Nat.mul_pos (Nat.mul_pos hk3_ge hk2_ge) hk1_ge, ?_,
    (Finset.filter_subset _ _).trans (Finset.filter_subset _ _), ?_, ?_⟩
  · push_cast
    have h1 : (k3 : ℝ) * (k2 : ℝ) ≤ (2048 * T ^ 4) * (32 * T ^ 2) :=
      mul_le_mul hk3_le hk2_le (Nat.cast_nonneg k2) (by positivity)
    have h2 : (k3 : ℝ) * (k2 : ℝ) * (k1 : ℝ) ≤ ((2048 * T ^ 4) * (32 * T ^ 2)) * (4 * T) :=
      mul_le_mul h1 hk1_le (Nat.cast_nonneg k1) (by positivity)
    have hT7 : T ^ 7 ≤ T ^ 21 := pow_le_pow_right₀ (by linarith) (by norm_num)
    calc (k3 : ℝ) * (k2 : ℝ) * (k1 : ℝ)
        ≤ (2 : ℝ) ^ 18 * T ^ 7 := by linarith
      _ ≤ (2 : ℝ) ^ 18 * T ^ 21 := mul_le_mul_of_nonneg_left hT7 (by positivity)
  · calc (D : ℝ) / ((2 : ℝ) ^ 21 * T ^ 8)
        = ((D : ℝ) / (1024 * T ^ 4)) / (2048 * T ^ 4) := by field_simp [ne_of_gt hT_pos]; ring
      _ ≤ ((D : ℝ) / (1024 * T ^ 4)) / (K3 : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast hK3_pos) hK3_le
      _ ≤ ((D_rich.filter (fun d => k3Of d = k3)).card : ℝ) := hk3_card_raw
  · intro d hd
    have hd_rich : d ∈ D_rich := (Finset.mem_filter.mp hd).1
    have hk3_eq : k3Of d = k3 := (Finset.mem_filter.mp hd).2
    have hspec := (hlin_d d hd_rich).choose_spec.2.2
    have hch : (hlin_d d hd_rich).choose = k3 := by simpa [k3Of, hd_rich] using hk3_eq
    rw [hch] at hspec
    convert hspec using 2; push_cast; ring

/-- Helper for `lem_joint_core`: eliminate `e, e'` in both small-`R` and large-`R` regimes. -/
private lemma lem_joint_reduce_R (D R H g k1 : ℕ) (T E β : ℝ)
    (B3_k1 : Finset (ℕ × ℕ × ℕ))
    (hD : 1 ≤ D) (hR : 1 ≤ R) (hk1_ge : 1 ≤ k1) (hk1_le : (k1 : ℝ) ≤ 4 * T)
    (hT : (2 : ℝ) ^ 20 ≤ T) (hH : T ^ 10 ≤ (H : ℝ))
    (hE_pos : 0 < E) (hE_inv : E ≤ 1 / T ^ 200)
    (hcard : (D : ℝ) * (R : ℝ) ^ 2 / (8 * T ^ 2) ≤ (B3_k1.card : ℝ))
    (hprop : ∀ t ∈ B3_k1,
      t.1 ∈ Finset.Ico D (2 * D) ∧ t.2.1 ∈ Finset.Ico R (2 * R) ∧ t.2.2 ∈ Finset.Ico R (2 * R) ∧
      distInt (((k1 : ℝ) * (t.1 : ℝ) ^ 2 * (g : ℝ) ^ 2 * (t.2.1 : ℝ) * (t.2.2 : ℝ)) * β) ≤
        128 * T ^ 2 * E / (H : ℝ)) :
    ∃ (mR : ℕ) (D_good : Finset ℕ),
      1 ≤ mR ∧ (mR : ℝ) ≤ (2 : ℝ) ^ 18 * T ^ 21 ∧
      D_good ⊆ Finset.Ico D (2 * D) ∧
      (D : ℝ) / ((2 : ℝ) ^ 21 * T ^ 8) ≤ (D_good.card : ℝ) ∧
      ∀ d ∈ D_good,
        distInt (((mR : ℝ) * (d : ℝ) ^ 2 * (g : ℝ) ^ 2) * β) ≤
          (2 : ℝ) ^ 30 * T ^ 22 * E / ((H : ℝ) * (R : ℝ) ^ 2) := by
  by_cases hRsmall : (R : ℝ) ≤ T ^ 10
  · have hT_pos : 0 < T := by positivity
    have hT_ge_2 : 2 ≤ T := by linarith [show (2 : ℝ) ≤ (2 : ℝ) ^ 20 by norm_num]
    have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
    have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
    have hH_pos : (0 : ℝ) < (H : ℝ) := by linarith [show (0 : ℝ) < T ^ 10 by positivity]
    have hB2_card : ((Finset.Ico R (2 * R) ×ˢ Finset.Ico R (2 * R)).card : ℝ) = (R : ℝ) ^ 2 := by
      simp only [Finset.card_product, Nat.card_Ico]
      have : 2 * R - R = R := by omega
      rw [this]; push_cast; ring
    have hsum_ee : (D : ℝ) * (R : ℝ) ^ 2 / (8 * T ^ 2) ≤
        ∑ p ∈ Finset.Ico R (2 * R) ×ˢ Finset.Ico R (2 * R),
          (((Finset.Ico D (2 * D)).filter (fun d => (d, p.1, p.2) ∈ B3_k1)).card : ℝ) := by
      have hnat : B3_k1.card =
          ∑ p ∈ Finset.Ico R (2 * R) ×ˢ Finset.Ico R (2 * R),
            ((Finset.Ico D (2 * D)).filter (fun d => (d, p.1, p.2) ∈ B3_k1)).card := by
        rw [← Finset.card_sigma]
        apply Finset.card_bij (fun t _ => ⟨(t.2.1, t.2.2), t.1⟩)
        · intro t ht
          have ht' := hprop t ht
          simp only [Finset.mem_sigma, Finset.mem_product, Finset.mem_filter]
          exact ⟨⟨ht'.2.1, ht'.2.2.1⟩, ht'.1, ht⟩
        · intro t1 _ t2 _ heq
          simp only [Sigma.mk.inj_iff, Prod.mk.injEq, heq_eq_eq] at heq
          exact Prod.ext heq.2 (Prod.ext heq.1.1 heq.1.2)
        · intro ⟨⟨e, e'⟩, d⟩ hp
          simp only [Finset.mem_sigma, Finset.mem_product, Finset.mem_filter] at hp
          exact ⟨(d, e, e'), hp.2.2, rfl⟩
      have hcast : (B3_k1.card : ℝ) =
          ∑ p ∈ Finset.Ico R (2 * R) ×ˢ Finset.Ico R (2 * R),
            (((Finset.Ico D (2 * D)).filter (fun d => (d, p.1, p.2) ∈ B3_k1)).card : ℝ) := by
        exact_mod_cast hnat
      linarith
    have hex_ee : ∃ p ∈ Finset.Ico R (2 * R) ×ˢ Finset.Ico R (2 * R),
        (D : ℝ) / (8 * T ^ 2) ≤
          (((Finset.Ico D (2 * D)).filter (fun d => (d, p.1, p.2) ∈ B3_k1)).card : ℝ) := by
      by_contra hall
      push Not at hall
      have hne : (Finset.Ico R (2 * R) ×ˢ Finset.Ico R (2 * R)).Nonempty :=
        ⟨(R, R), Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩,
          Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩⟩
      have hlt := Finset.sum_lt_sum_of_nonempty hne hall
      simp only [Finset.sum_const, nsmul_eq_mul] at hlt
      rw [hB2_card] at hlt
      have heq : (R : ℝ) ^ 2 * ((D : ℝ) / (8 * T ^ 2)) = (D : ℝ) * (R : ℝ) ^ 2 / (8 * T ^ 2) := by ring
      linarith
    rcases hex_ee with ⟨⟨e, e'⟩, hee_mem, hee_card⟩
    have heI := Finset.mem_Ico.mp (Finset.mem_product.mp hee_mem).1
    have he'I := Finset.mem_Ico.mp (Finset.mem_product.mp hee_mem).2
    have he_pos : 1 ≤ e := by omega
    have he'_pos : 1 ≤ e' := by omega
    refine ⟨k1 * e * e', (Finset.Ico D (2 * D)).filter (fun d => (d, e, e') ∈ B3_k1),
      Nat.mul_pos (Nat.mul_pos hk1_ge he_pos) he'_pos, ?_, Finset.filter_subset _ _, ?_, ?_⟩
    · have he_le : (e : ℝ) ≤ 2 * T ^ 10 := by
        have : (e : ℝ) ≤ 2 * (R : ℝ) := by exact_mod_cast le_of_lt heI.2
        linarith
      have he'_le : (e' : ℝ) ≤ 2 * T ^ 10 := by
        have : (e' : ℝ) ≤ 2 * (R : ℝ) := by exact_mod_cast le_of_lt he'I.2
        linarith
      push_cast
      have h1 : (k1 : ℝ) * (e : ℝ) ≤ (4 * T) * (2 * T ^ 10) :=
        mul_le_mul hk1_le he_le (Nat.cast_nonneg e) (by positivity)
      have h2 : (k1 : ℝ) * (e : ℝ) * (e' : ℝ) ≤ ((4 * T) * (2 * T ^ 10)) * (2 * T ^ 10) :=
        mul_le_mul h1 he'_le (Nat.cast_nonneg e') (by positivity)
      have h3 : ((4 * T) * (2 * T ^ 10)) * (2 * T ^ 10) = 16 * T ^ 21 := by ring
      have h4 : (16 : ℝ) ≤ (2 : ℝ) ^ 18 := by norm_num
      calc (k1 : ℝ) * (e : ℝ) * (e' : ℝ) ≤ 16 * T ^ 21 := by linarith
        _ ≤ (2 : ℝ) ^ 18 * T ^ 21 := mul_le_mul_of_nonneg_right h4 (by positivity)
    · calc (D : ℝ) / ((2 : ℝ) ^ 21 * T ^ 8)
          ≤ (D : ℝ) / (8 * T ^ 2) := by
            apply div_le_div_of_nonneg_left (le_of_lt hD_pos) (by positivity)
            have hT28 : T ^ 2 ≤ T ^ 8 := pow_le_pow_right₀ (by linarith) (by norm_num)
            have h8 : (8 : ℝ) ≤ (2 : ℝ) ^ 21 := by norm_num
            exact mul_le_mul h8 hT28 (by positivity) (by positivity)
        _ ≤ _ := hee_card
    · intro d hd
      have hp' := (hprop (d, e, e') (Finset.mem_filter.mp hd).2).2.2.2
      have hcast : ((k1 * e * e' : ℕ) : ℝ) * (d : ℝ) ^ 2 * (g : ℝ) ^ 2 * β =
          (k1 : ℝ) * (d : ℝ) ^ 2 * (g : ℝ) ^ 2 * (e : ℝ) * (e' : ℝ) * β := by
        push_cast; ring
      rw [hcast]
      calc distInt ((k1 : ℝ) * (d : ℝ) ^ 2 * (g : ℝ) ^ 2 * (e : ℝ) * (e' : ℝ) * β)
          ≤ 128 * T ^ 2 * E / (H : ℝ) := hp'
        _ ≤ (2 : ℝ) ^ 30 * T ^ 22 * E / ((H : ℝ) * (R : ℝ) ^ 2) := by
            rw [div_le_div_iff₀ hH_pos (by positivity)]
            have hR2 : (R : ℝ) ^ 2 ≤ T ^ 20 := by
              calc (R : ℝ) ^ 2 ≤ (T ^ 10) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg R) hRsmall 2
                _ = T ^ 20 := by ring
            have h128 : (128 : ℝ) ≤ (2 : ℝ) ^ 30 := by norm_num
            calc 128 * T ^ 2 * E * ((H : ℝ) * (R : ℝ) ^ 2)
                ≤ 128 * T ^ 2 * E * ((H : ℝ) * T ^ 20) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hR2 (le_of_lt hH_pos)) (by positivity)
              _ = 128 * (T ^ 22 * E * (H : ℝ)) := by ring
              _ ≤ (2 : ℝ) ^ 30 * (T ^ 22 * E * (H : ℝ)) := mul_le_mul_of_nonneg_right h128 (by positivity)
              _ = (2 : ℝ) ^ 30 * T ^ 22 * E * (H : ℝ) := by ring
  · push Not at hRsmall
    exact lem_joint_reduce_R_large D R H g k1 T E β B3_k1 hD hR hk1_ge hk1_le hT hH hRsmall
      hE_pos hE_inv hcard hprop

/-- **Lemma 7.2 (`lem:joint`) — 4-Variable Joint Recurrence Estimate (Core Fibre Step)**:
If `‖x_{d,e,e'} + h · d² g² e e' β‖ ≤ E` holds for at least `D R² H / T` tuples
`(d, e, e', h)` with `d ∈ [D, 2D)`, `e, e' ∈ [R, 2R)`, `h ∈ [h0(d,e,e'), h0(d,e,e') + H)`,
with `1 ≤ g ≤ T`, `T ≥ 2^70`, `H ≥ T^10`, `E ≤ T^{-200}`, then there exists
`1 ≤ k ≤ T^160` such that `‖k * β‖ ≤ T^160 * E / (H * D^2 * R^2)`. -/
theorem lem_joint_core (D R H g : ℕ) (T E β : ℝ)
    (h0 : ℕ → ℕ → ℕ → ℤ) (xOff : ℕ → ℕ → ℕ → ℝ)
    (hD : 1 ≤ D) (hR : 1 ≤ R) (hg1 : 1 ≤ g) (hgT : (g : ℝ) ≤ T)
    (hT70 : (2 : ℝ) ^ 70 ≤ T)
    (hH : T ^ 10 ≤ (H : ℝ))
    (hE_pos : 0 < E) (hE_ub : E ≤ T ^ (-200 : ℤ))
    (hgood :
      (D : ℝ) * (R : ℝ) ^ 2 * (H : ℝ) / T ≤
        ∑ d ∈ Finset.Ico D (2 * D),
          ∑ e ∈ Finset.Ico R (2 * R),
            ∑ e' ∈ Finset.Ico R (2 * R),
              (((Finset.Ico (h0 d e e') (h0 d e e' + (H : ℤ))).filter
                (fun (h : ℤ) => distInt (xOff d e e' +
                  (h : ℝ) * (d : ℝ) ^ 2 * (g : ℝ) ^ 2 * (e : ℝ) * (e' : ℝ) * β) ≤ E)).card : ℝ)) :
    ∃ k : ℕ, 1 ≤ k ∧ (k : ℝ) ≤ T ^ 160 ∧
      distInt ((k : ℝ) * β) ≤ T ^ 160 * E / ((H : ℝ) * (D : ℝ) ^ 2 * (R : ℝ) ^ 2) := by
  have hT : (2 : ℝ) ^ 20 ≤ T := by linarith [show (2 : ℝ) ^ 20 ≤ (2 : ℝ) ^ 70 by norm_num]
  have hT_pos : 0 < T := by positivity
  have hT_ge_2 : 2 ≤ T := by linarith [show (2 : ℝ) ≤ (2 : ℝ) ^ 20 by norm_num]
  have hE_inv : E ≤ 1 / T ^ 200 := by
    have h1 : T ^ (-200 : ℤ) = 1 / T ^ 200 := by rw [zpow_neg, one_div]; norm_cast
    linarith
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
  have hH_pos : (0 : ℝ) < (H : ℝ) := by linarith [show (0 : ℝ) < T ^ 10 by positivity]
  -- Step 1: Rich triples in B3 = [D, 2D) × [R, 2R) × [R, 2R)
  let B3 : Finset (ℕ × ℕ × ℕ) :=
    Finset.Ico D (2 * D) ×ˢ (Finset.Ico R (2 * R) ×ˢ Finset.Ico R (2 * R))
  have hB3_card : (B3.card : ℝ) = (D : ℝ) * (R : ℝ) ^ 2 := by
    simp only [B3, Finset.card_product, Nat.card_Ico]
    have h1 : 2 * D - D = D := by omega
    have h2 : 2 * R - R = R := by omega
    rw [h1, h2]; push_cast; ring
  let hCount : ℕ × ℕ × ℕ → ℝ := fun t =>
    (((Finset.Ico (h0 t.1 t.2.1 t.2.2) (h0 t.1 t.2.1 t.2.2 + (H : ℤ))).filter
      (fun (h : ℤ) => distInt (xOff t.1 t.2.1 t.2.2 +
        (h : ℝ) * (t.1 : ℝ) ^ 2 * (g : ℝ) ^ 2 * (t.2.1 : ℝ) * (t.2.2 : ℝ) * β) ≤ E)).card : ℝ)
  have hsum_B3 : (D : ℝ) * (R : ℝ) ^ 2 * (H : ℝ) / T ≤ ∑ t ∈ B3, hCount t := by
    simpa [B3, hCount, Finset.sum_product] using hgood
  let B3_rich := B3.filter (fun t => (H : ℝ) / (2 * T) ≤ hCount t)
  have hB3_rich_card : (D : ℝ) * (R : ℝ) ^ 2 / (2 * T) ≤ (B3_rich.card : ℝ) := by
    have hrich := rich_subset_card' B3 hCount
      ((D : ℝ) * (R : ℝ) ^ 2 * (H : ℝ) / T) (H : ℝ) ((H : ℝ) / (2 * T)) hH_pos (by positivity)
      hsum_B3 (by
        intro t _
        have hc : ((Finset.Ico (h0 t.1 t.2.1 t.2.2) (h0 t.1 t.2.1 t.2.2 + (H : ℤ))).filter
            (fun (h : ℤ) => distInt (xOff t.1 t.2.1 t.2.2 +
              (h : ℝ) * (t.1 : ℝ) ^ 2 * (g : ℝ) ^ 2 * (t.2.1 : ℝ) * (t.2.2 : ℝ) * β) ≤ E)).card ≤
            (Finset.Ico (h0 t.1 t.2.1 t.2.2) (h0 t.1 t.2.1 t.2.2 + (H : ℤ))).card :=
          Finset.card_filter_le _ _
        simp only [Int.card_Ico, add_sub_cancel_left, Int.toNat_natCast] at hc
        exact Nat.cast_le.mpr hc)
    rw [hB3_card] at hrich
    have hsimp : ((D : ℝ) * (R : ℝ) ^ 2 * (H : ℝ) / T -
        (D : ℝ) * (R : ℝ) ^ 2 * ((H : ℝ) / (2 * T))) / (H : ℝ) =
        (D : ℝ) * (R : ℝ) ^ 2 / (2 * T) := by
      field_simp [ne_of_gt hH_pos, ne_of_gt hT_pos]; ring
    linarith
  -- Step 2: Apply lem_rec_linear in h and pigeonhole k1 ∈ [1, ⌊4T⌋]
  have hlin_t : ∀ t ∈ B3_rich,
      ∃ k : ℕ, 1 ≤ k ∧ (k : ℝ) ≤ 4 * T ∧
        distInt ((k : ℝ) * ((t.1 : ℝ) ^ 2 * (g : ℝ) ^ 2 * (t.2.1 : ℝ) * (t.2.2 : ℝ) * β)) ≤
          128 * T ^ 2 * E / (H : ℝ) := by
    intro t ht
    have hct := (Finset.mem_filter.mp ht).2
    have hE_small : E ≤ 1 / (16 * (2 * T)) := by
      have h2 : 32 * T ≤ T ^ 200 := by
        have hT2 : 32 ≤ T := by linarith [show (32 : ℝ) ≤ (2 : ℝ) ^ 20 by norm_num]
        calc 32 * T ≤ T * T := mul_le_mul_of_nonneg_right hT2 (le_of_lt hT_pos)
          _ = T ^ 2 := by ring
          _ ≤ T ^ 200 := pow_le_pow_right₀ (by linarith) (by norm_num)
      have h3 : 1 / T ^ 200 ≤ 1 / (32 * T) := one_div_le_one_div_of_le (by positivity) h2
      have h4 : 1 / (32 * T) = 1 / (16 * (2 * T)) := by ring
      linarith
    have hH_big : 16 * (2 * T) ≤ (H : ℝ) := by
      have hT2 : 32 ≤ T := by linarith [show (32 : ℝ) ≤ (2 : ℝ) ^ 20 by norm_num]
      have : 32 * T ≤ T ^ 10 := by
        calc 32 * T ≤ T * T := mul_le_mul_of_nonneg_right hT2 (le_of_lt hT_pos)
          _ = T ^ 2 := by ring
          _ ≤ T ^ 10 := pow_le_pow_right₀ (by linarith) (by norm_num)
      linarith
    have hres := lem_rec_linear (h0 t.1 t.2.1 t.2.2) H
      ((Finset.Ico (h0 t.1 t.2.1 t.2.2) (h0 t.1 t.2.1 t.2.2 + (H : ℤ))).filter
        (fun (h : ℤ) => distInt (xOff t.1 t.2.1 t.2.2 +
          (h : ℝ) * (t.1 : ℝ) ^ 2 * (g : ℝ) ^ 2 * (t.2.1 : ℝ) * (t.2.2 : ℝ) * β) ≤ E))
      (xOff t.1 t.2.1 t.2.2)
      ((t.1 : ℝ) ^ 2 * (g : ℝ) ^ 2 * (t.2.1 : ℝ) * (t.2.2 : ℝ) * β)
      (2 * T) E (Finset.filter_subset _ _) (by linarith) hH_big hE_pos hE_small hct
      (by
        intro h hh
        have h1 := (Finset.mem_filter.mp hh).2
        have h2 : xOff t.1 t.2.1 t.2.2 + (t.1 : ℝ) ^ 2 * (g : ℝ) ^ 2 * (t.2.1 : ℝ) * (t.2.2 : ℝ) * β * (h : ℝ) =
            xOff t.1 t.2.1 t.2.2 + (h : ℝ) * (t.1 : ℝ) ^ 2 * (g : ℝ) ^ 2 * (t.2.1 : ℝ) * (t.2.2 : ℝ) * β := by ring
        rw [h2]; exact h1)
    rcases hres with ⟨k, hk1, hk2, hk3⟩
    refine ⟨k, hk1, by linarith, ?_⟩
    have : 32 * (2 * T) ^ 2 * E / (H : ℝ) = 128 * T ^ 2 * E / (H : ℝ) := by ring
    linarith
  let K1 : ℕ := ⌊4 * T⌋₊
  have hK1_pos : 0 < K1 := Nat.floor_pos.mpr (by linarith)
  have hK1_le : (K1 : ℝ) ≤ 4 * T := Nat.floor_le (by positivity)
  let k1Of : ℕ × ℕ × ℕ → ℕ := fun t => if ht : t ∈ B3_rich then (hlin_t t ht).choose else 1
  obtain ⟨k1, hk1_ge, hk1_leK, hk1_card_raw⟩ := pigeonhole_multiplier B3_rich k1Of K1
    ((D : ℝ) * (R : ℝ) ^ 2 / (2 * T)) hK1_pos hB3_rich_card
    (fun t ht => by
      simp only [k1Of, ht, ↓reduceDIte]
      exact ⟨(hlin_t t ht).choose_spec.1, Nat.le_floor (hlin_t t ht).choose_spec.2.1⟩)
  have hk1_le : (k1 : ℝ) ≤ 4 * T := (by exact_mod_cast hk1_leK : (k1 : ℝ) ≤ (K1 : ℝ)).trans hK1_le
  set B3_k1 := B3_rich.filter (fun t => k1Of t = k1)
  have hk1_card : (D : ℝ) * (R : ℝ) ^ 2 / (8 * T ^ 2) ≤ (B3_k1.card : ℝ) := by
    calc (D : ℝ) * (R : ℝ) ^ 2 / (8 * T ^ 2)
        = ((D : ℝ) * (R : ℝ) ^ 2 / (2 * T)) / (4 * T) := by field_simp [ne_of_gt hT_pos]; ring
      _ ≤ ((D : ℝ) * (R : ℝ) ^ 2 / (2 * T)) / (K1 : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast hK1_pos) hK1_le
      _ ≤ (B3_k1.card : ℝ) := hk1_card_raw
  -- Step 3: Eliminate e, e' via lem_joint_reduce_R
  obtain ⟨mR, D_good, hmR_ge, hmR_le, hD_sub, hD_card, hD_prop⟩ :=
    lem_joint_reduce_R D R H g k1 T E β B3_k1 hD hR hk1_ge hk1_le hT hH hE_pos hE_inv hk1_card
      (by
        intro t ht
        have ht_rich : t ∈ B3_rich := (Finset.mem_filter.mp ht).1
        have ht_B3 : t ∈ B3 := (Finset.mem_filter.mp ht_rich).1
        simp only [B3, Finset.mem_product] at ht_B3
        have hk_eq : k1Of t = k1 := (Finset.mem_filter.mp ht).2
        have hspec := (hlin_t t ht_rich).choose_spec.2.2
        have hch : (hlin_t t ht_rich).choose = k1 := by simpa [k1Of, ht_rich] using hk_eq
        rw [hch] at hspec
        refine ⟨ht_B3.1, ht_B3.2.1, ht_B3.2.2, ?_⟩
        convert hspec using 2; ring)
  -- Step 4: Handle D ≤ T^50 vs D > T^50 (using lem_rec_quadratic)
  by_cases hDsmall : (D : ℝ) ≤ T ^ 50
  · have hD_ne : D_good.Nonempty := by
      apply Finset.ne_empty_iff_nonempty.mp
      intro hemp
      rw [hemp] at hD_card
      simp only [Finset.card_empty, Nat.cast_zero] at hD_card
      have : (0 : ℝ) < (D : ℝ) / ((2 : ℝ) ^ 21 * T ^ 8) := by positivity
      linarith
    obtain ⟨d, hd⟩ := hD_ne
    have hdI := Finset.mem_Ico.mp (hD_sub hd)
    have hd_pos : 1 ≤ d := by omega
    refine ⟨mR * d ^ 2 * g ^ 2,
      Nat.mul_pos (Nat.mul_pos hmR_ge (Nat.pow_pos hd_pos)) (Nat.pow_pos hg1), ?_, ?_⟩
    · have hd_le : (d : ℝ) ≤ 2 * T ^ 50 := by
        have : (d : ℝ) ≤ 2 * (D : ℝ) := by exact_mod_cast le_of_lt hdI.2
        linarith
      push_cast
      have h1 : (d : ℝ) ^ 2 ≤ (2 * T ^ 50) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg d) hd_le 2
      have h2 : (g : ℝ) ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg g) hgT 2
      have h3 : (mR : ℝ) * (d : ℝ) ^ 2 ≤ ((2 : ℝ) ^ 18 * T ^ 21) * (2 * T ^ 50) ^ 2 :=
        mul_le_mul hmR_le h1 (by positivity) (by positivity)
      have h4 : (mR : ℝ) * (d : ℝ) ^ 2 * (g : ℝ) ^ 2 ≤
          (((2 : ℝ) ^ 18 * T ^ 21) * (2 * T ^ 50) ^ 2) * T ^ 2 :=
        mul_le_mul h3 h2 (by positivity) (by positivity)
      calc (mR : ℝ) * (d : ℝ) ^ 2 * (g : ℝ) ^ 2
          ≤ (2 : ℝ) ^ 20 * T ^ 123 := by linarith
        _ ≤ T * T ^ 123 := mul_le_mul_of_nonneg_right hT (by positivity)
        _ = T ^ 124 := by ring
        _ ≤ T ^ 160 := pow_le_pow_right₀ (by linarith) (by norm_num)
    · have hprop := hD_prop d hd
      have hcast : ((mR * d ^ 2 * g ^ 2 : ℕ) : ℝ) * β = (mR : ℝ) * (d : ℝ) ^ 2 * (g : ℝ) ^ 2 * β := by
        push_cast; ring
      rw [hcast]
      calc distInt ((mR : ℝ) * (d : ℝ) ^ 2 * (g : ℝ) ^ 2 * β)
          ≤ (2 : ℝ) ^ 30 * T ^ 22 * E / ((H : ℝ) * (R : ℝ) ^ 2) := hprop
        _ ≤ T ^ 160 * E / ((H : ℝ) * (D : ℝ) ^ 2 * (R : ℝ) ^ 2) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            have hD2 : (D : ℝ) ^ 2 ≤ T ^ 100 := by
              calc (D : ℝ) ^ 2 ≤ (T ^ 50) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg D) hDsmall 2
                _ = T ^ 100 := by ring
            have h230 : (2 : ℝ) ^ 30 ≤ T ^ 2 := by
              calc (2 : ℝ) ^ 30 ≤ ((2 : ℝ) ^ 20) ^ 2 := by norm_num
                _ ≤ T ^ 2 := pow_le_pow_left₀ (by positivity) hT 2
            have h1 : (2 : ℝ) ^ 30 * T ^ 22 * (D : ℝ) ^ 2 ≤ T ^ 160 := by
              have ha : (2 : ℝ) ^ 30 * T ^ 22 ≤ T ^ 2 * T ^ 22 :=
                mul_le_mul_of_nonneg_right h230 (by positivity)
              calc (2 : ℝ) ^ 30 * T ^ 22 * (D : ℝ) ^ 2
                  ≤ (T ^ 2 * T ^ 22) * T ^ 100 := mul_le_mul ha hD2 (by positivity) (by positivity)
                _ = T ^ 124 := by ring
                _ ≤ T ^ 160 := pow_le_pow_right₀ (by linarith) (by norm_num)
            have hcoeff : (2 : ℝ) ^ 30 * T ^ 22 * E * ((H : ℝ) * (D : ℝ) ^ 2 * (R : ℝ) ^ 2) =
                ((2 : ℝ) ^ 30 * T ^ 22 * (D : ℝ) ^ 2) * (E * ((H : ℝ) * (R : ℝ) ^ 2)) := by ring
            have hcoeff2 : T ^ 160 * E * ((H : ℝ) * (R : ℝ) ^ 2) =
                T ^ 160 * (E * ((H : ℝ) * (R : ℝ) ^ 2)) := by ring
            rw [hcoeff, hcoeff2]
            exact mul_le_mul_of_nonneg_right h1 (by positivity)
  · push Not at hDsmall
    let D_int : Finset ℤ := D_good.image Int.ofNat
    have hD_int_card : (D : ℝ) / ((2 : ℝ) ^ 21 * T ^ 8) ≤ (D_int.card : ℝ) := by
      rw [Finset.card_image_of_injective _ Int.ofNat_injective]; exact hD_card
    have hD_int_sub : D_int ⊆ Finset.Ico (D : ℤ) ((D : ℤ) + (D : ℤ)) := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨d, hd, rfl⟩
      have hdI := Finset.mem_Ico.mp (hD_sub hd)
      rw [Finset.mem_Ico]; simp only [Int.ofNat_eq_natCast]; omega
    have hT_big : 2 ≤ (2 : ℝ) ^ 21 * T ^ 8 := by
      have : 1 ≤ T ^ 8 := one_le_pow₀ (by linarith)
      linarith
    have hD_big : 4096 * ((2 : ℝ) ^ 21 * T ^ 8) ^ 6 ≤ (D : ℝ) := by
      have h2138 : (2 : ℝ) ^ 138 ≤ T ^ 2 := by
        calc (2 : ℝ) ^ 138 ≤ ((2 : ℝ) ^ 70) ^ 2 := by norm_num
          _ ≤ T ^ 2 := pow_le_pow_left₀ (by positivity) hT70 2
      have h1 : 4096 * ((2 : ℝ) ^ 21 * T ^ 8) ^ 6 = (2 : ℝ) ^ 138 * T ^ 48 := by ring
      rw [h1]
      calc (2 : ℝ) ^ 138 * T ^ 48 ≤ T ^ 2 * T ^ 48 := mul_le_mul_of_nonneg_right h2138 (by positivity)
        _ = T ^ 50 := by ring
        _ ≤ (D : ℝ) := le_of_lt hDsmall
    have hE_quad : (2 : ℝ) ^ 30 * T ^ 22 * E / ((H : ℝ) * (R : ℝ) ^ 2) ≤
        1 / (65536 * ((2 : ℝ) ^ 21 * T ^ 8) ^ 6) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : E * T ^ 200 ≤ 1 := (le_div_iff₀ (by positivity)).mp hE_inv
      have h2172 : (2 : ℝ) ^ 172 ≤ T ^ 3 := by
        calc (2 : ℝ) ^ 172 ≤ ((2 : ℝ) ^ 70) ^ 3 := by norm_num
          _ ≤ T ^ 3 := pow_le_pow_left₀ (by positivity) hT70 3
      have h2 : (2 : ℝ) ^ 172 * T ^ 70 ≤ T ^ 200 := by
        calc (2 : ℝ) ^ 172 * T ^ 70 ≤ T ^ 3 * T ^ 70 := mul_le_mul_of_nonneg_right h2172 (by positivity)
          _ = T ^ 73 := by ring
          _ ≤ T ^ 200 := pow_le_pow_right₀ (by linarith) (by norm_num)
      have hHR : 1 ≤ (H : ℝ) * (R : ℝ) ^ 2 := by
        have hH1 : 1 ≤ (H : ℝ) := by linarith [one_le_pow₀ (by linarith : (1 : ℝ) ≤ T) (n := 10)]
        have hR1 : 1 ≤ (R : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hR)
        exact one_le_mul_of_one_le_of_one_le hH1 hR1
      calc (2 : ℝ) ^ 30 * T ^ 22 * E * (65536 * ((2 : ℝ) ^ 21 * T ^ 8) ^ 6)
          = ((2 : ℝ) ^ 172 * T ^ 70) * E := by ring
        _ ≤ T ^ 200 * E := mul_le_mul_of_nonneg_right h2 (le_of_lt hE_pos)
        _ = E * T ^ 200 := by ring
        _ ≤ 1 := h1
        _ ≤ 1 * ((H : ℝ) * (R : ℝ) ^ 2) := by linarith
    have hres_q := lem_rec_quadratic (D : ℤ) D D_int 0 0 ((mR : ℝ) * (g : ℝ) ^ 2 * β)
      ((2 : ℝ) ^ 21 * T ^ 8) ((2 : ℝ) ^ 30 * T ^ 22 * E / ((H : ℝ) * (R : ℝ) ^ 2))
      hD_int_sub hT_big hD_big (by positivity) hE_quad hD_int_card (by
        intro z hz
        rcases Finset.mem_image.mp hz with ⟨d, hd, rfl⟩
        have hprop := hD_prop d hd
        convert hprop using 2; simp only [Int.ofNat_eq_natCast, Int.cast_natCast]; ring)
    rcases hres_q with ⟨k4, hk4_ge, hk4_le, hk4_dist⟩
    refine ⟨k4 * mR * g ^ 2,
      Nat.mul_pos (Nat.mul_pos hk4_ge hmR_ge) (Nat.pow_pos hg1), ?_, ?_⟩
    · push_cast
      have h2157 : (2 : ℝ) ^ 157 ≤ T ^ 3 := by
        calc (2 : ℝ) ^ 157 ≤ ((2 : ℝ) ^ 70) ^ 3 := by norm_num
          _ ≤ T ^ 3 := pow_le_pow_left₀ (by positivity) hT70 3
      have hk4_le' : (k4 : ℝ) ≤ (2 : ℝ) ^ 139 * T ^ 48 := by
        have : 8192 * ((2 : ℝ) ^ 21 * T ^ 8) ^ 6 = (2 : ℝ) ^ 139 * T ^ 48 := by ring
        linarith
      have hg2 : (g : ℝ) ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg g) hgT 2
      have h1 : (k4 : ℝ) * (mR : ℝ) ≤ ((2 : ℝ) ^ 139 * T ^ 48) * ((2 : ℝ) ^ 18 * T ^ 21) :=
        mul_le_mul hk4_le' hmR_le (Nat.cast_nonneg mR) (by positivity)
      have h2 : (k4 : ℝ) * (mR : ℝ) * (g : ℝ) ^ 2 ≤
          (((2 : ℝ) ^ 139 * T ^ 48) * ((2 : ℝ) ^ 18 * T ^ 21)) * T ^ 2 :=
        mul_le_mul h1 hg2 (by positivity) (by positivity)
      calc (k4 : ℝ) * (mR : ℝ) * (g : ℝ) ^ 2
          ≤ (2 : ℝ) ^ 157 * T ^ 71 := by linarith
        _ ≤ T ^ 3 * T ^ 71 := mul_le_mul_of_nonneg_right h2157 (by positivity)
        _ = T ^ 74 := by ring
        _ ≤ T ^ 160 := pow_le_pow_right₀ (by linarith) (by norm_num)
    · have hcast : ((k4 * mR * g ^ 2 : ℕ) : ℝ) * β = (k4 : ℝ) * ((mR : ℝ) * (g : ℝ) ^ 2 * β) := by
        push_cast; ring
      rw [hcast]
      have hcalc : (2 : ℝ) ^ 32 * ((2 : ℝ) ^ 21 * T ^ 8) ^ 12 *
          ((2 : ℝ) ^ 30 * T ^ 22 * E / ((H : ℝ) * (R : ℝ) ^ 2)) / (D : ℝ) ^ 2 =
          ((2 : ℝ) ^ 157) ^ 2 * T ^ 118 * E / ((H : ℝ) * (D : ℝ) ^ 2 * (R : ℝ) ^ 2) := by
        field_simp [ne_of_gt hH_pos, ne_of_gt hR_pos, ne_of_gt hD_pos]
      have h2314 : ((2 : ℝ) ^ 157) ^ 2 ≤ T ^ 5 := by
        have hpow_le : ((2 : ℝ) ^ 157) ^ 2 ≤ ((2 : ℝ) ^ 70) ^ 5 := by
          rw [← pow_mul, ← pow_mul]
          exact pow_le_pow_right₀ (by norm_num) (by norm_num)
        exact hpow_le.trans (pow_le_pow_left₀ (by positivity) hT70 5)
      have hbound : ((2 : ℝ) ^ 157) ^ 2 * T ^ 118 ≤ T ^ 160 := by
        calc ((2 : ℝ) ^ 157) ^ 2 * T ^ 118 ≤ T ^ 5 * T ^ 118 := mul_le_mul_of_nonneg_right h2314 (by positivity)
          _ = T ^ 123 := by ring
          _ ≤ T ^ 160 := pow_le_pow_right₀ (by linarith) (by norm_num)
      calc distInt ((k4 : ℝ) * ((mR : ℝ) * (g : ℝ) ^ 2 * β))
          ≤ ((2 : ℝ) ^ 157) ^ 2 * T ^ 118 * E / ((H : ℝ) * (D : ℝ) ^ 2 * (R : ℝ) ^ 2) := by linarith
        _ ≤ T ^ 160 * E / ((H : ℝ) * (D : ℝ) ^ 2 * (R : ℝ) ^ 2) := by
            apply div_le_div_of_nonneg_right _ (by positivity)
            exact mul_le_mul_of_nonneg_right hbound (le_of_lt hE_pos)

end B1B5Recurrence
