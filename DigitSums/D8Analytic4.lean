import Mathlib
import DigitSums.D8Analytic3
import DigitSums.D8Coverage

/-!
# D8 analytic lemmas, part 4 (work package A2)

Paper: `papers/D8-central-without-note/central_without_the_note.tex` (labels only).

1. Lemma `lem:wgG` (enough `n`-good windows): `lem_wgG`.
2. For Lemmas `lem:wgW` / `lem:wgAv`: the digit-block bijection (the `8`-digit blocks of a
   uniform residue modulo `2^{8K}` are independent and uniform, `sum_range_pow_blocks`,
   `avg_blocks_bound`) and the window count of a tiling (`tiling_inside`, `tiling_card`,
   `straddle_unique`).
3. Lemma `pvmb-lem:char_contract` (Postnikov linearization and the character contraction):
   `postnikov`, `char_contract_strong`, `char_contract`.
4. Lemma `pvmb-lem:collar_peel`: the identity (`collar_peel_identity`) and the bound on `|E_{a'}|`
   (`collar_peel_card_E`).
5. The Wiener-norm bounds (collar peeling, double collar): named `Prop`s `CollarPeelWiener`,
   `CollarPeelWienerDouble`, not proved.
Not covered: the identification of the integer `Γ` of `lem:wgW` with a block chain.
-/

set_option autoImplicit false

namespace DigitSums.D8Analytic4

open Finset

/-! ## Part 1: Lemma `lem:wgG` -/

/-- `n` (with `Q` digits) has no run longer than `R`: among any `R + 1` consecutive positions
`i, …, i + R` below `Q` there is a transition `n_{i+k} ≠ n_{i+k+1}`, `k < R`. -/
def NoRunLonger (n Q R : ℕ) : Prop :=
  ∀ i, i + R < Q → ∃ k < R, n.testBit (i + k) ≠ n.testBit (i + k + 1)

/-- The window `[j, j+8)` straddles `Q*`: `j < Q* < j + 8`. -/
def Straddle (Qs j : ℕ) : Prop := j < Qs ∧ Qs < j + 8

/-- The window `[j, j+8)` is `n`-good: `n`-free (`W ⊂ [Q*, ∞)`), or `W ⊂ [0, Q*)` and the digits
`n_j, …, n_{j+5}` are not all equal (some transition at `j + k`, `k < 5`).  (The windows are
assumed to lie in `[0, λ)`.) -/
def NGood (n Qs j : ℕ) : Prop :=
  Qs ≤ j ∨ (j + 8 ≤ Qs ∧ ∃ k < 5, n.testBit (j + k) ≠ n.testBit (j + k + 1))

instance (Qs j : ℕ) : Decidable (Straddle Qs j) := by unfold Straddle; infer_instance
instance (n Qs j : ℕ) : Decidable (NGood n Qs j) := by unfold NGood; infer_instance

theorem not_straddle_of_good {n Qs j : ℕ} (h : NGood n Qs j) : ¬ Straddle Qs j := by
  unfold NGood at h; unfold Straddle; omega

/-- `Σ_{x < A B} F x = Σ_{i < B} Σ_{o < A} F (o + A i)`. -/
theorem sum_range_mul_split {β : Type} [AddCommMonoid β] (A : ℕ) (F : ℕ → β) :
    ∀ B, ∑ x ∈ range (A * B), F x = ∑ i ∈ range B, ∑ o ∈ range A, F (o + A * i)
  | 0 => by simp
  | B + 1 => by
    rw [mul_add, mul_one, sum_range_add, sum_range_mul_split A F B, sum_range_succ]
    congr 1
    apply sum_congr rfl; intro o _; rw [add_comm]

/-- The indicator count of `P` on `[x, y)`. -/
def cntI (P : ℕ → Prop) [DecidablePred P] (x y : ℕ) : ℕ := ∑ j ∈ Ico x y, if P j then 1 else 0

theorem cntI_split (P : ℕ → Prop) [DecidablePred P] {x y z : ℕ} (h1 : x ≤ y) (h2 : y ≤ z) :
    cntI P x z = cntI P x y + cntI P y z := by
  unfold cntI; rw [sum_Ico_consecutive _ h1 h2]

theorem cntI_mono_right (P : ℕ → Prop) [DecidablePred P] {x y z : ℕ} (h2 : y ≤ z) :
    cntI P x y ≤ cntI P x z := by
  unfold cntI
  exact sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico le_rfl h2) (fun _ _ _ => Nat.zero_le _)

theorem cntI_mono_left (P : ℕ → Prop) [DecidablePred P] {x y z : ℕ} (h1 : x ≤ y) :
    cntI P y z ≤ cntI P x z := by
  unfold cntI
  exact sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico h1 le_rfl) (fun _ _ _ => Nat.zero_le _)

theorem cntI_pos (P : ℕ → Prop) [DecidablePred P] {x y j : ℕ} (hj1 : x ≤ j) (hj2 : j < y)
    (hP : P j) : 1 ≤ cntI P x y := by
  unfold cntI
  have : j ∈ Ico x y := mem_Ico.2 ⟨hj1, hj2⟩
  calc 1 = (if P j then 1 else 0) := by simp [hP]
    _ ≤ _ := single_le_sum (f := fun j => if P j then 1 else 0) (fun _ _ => Nat.zero_le _) this

theorem cntI_all (P : ℕ → Prop) [DecidablePred P] {x y : ℕ} (h : ∀ j, x ≤ j → j < y → P j) :
    cntI P x y = y - x := by
  unfold cntI
  rw [sum_congr rfl (g := fun _ => 1) (fun j hj => by simp [h j (mem_Ico.1 hj).1 (mem_Ico.1 hj).2]),
    sum_const, Nat.card_Ico, smul_eq_mul, mul_one]

/-- If every block `[x + B i, x + B (i+1))`, `i < m`, contains a `j` with `P j`, then `P` holds
at `≥ m` points of `[x, x + B m)`. -/
theorem cntI_blocks (P : ℕ → Prop) [DecidablePred P] (x B : ℕ) : ∀ m,
    (∀ i, i < m → ∃ j, x + B * i ≤ j ∧ j < x + B * i + B ∧ P j) → m ≤ cntI P x (x + B * m)
  | 0 => by simp
  | m + 1 => by
    intro h
    have ih := cntI_blocks P x B m (fun i hi => h i (by omega))
    obtain ⟨j, hj1, hj2, hj3⟩ := h m (by omega)
    rw [cntI_split P (by omega : x ≤ x + B * m) (by nlinarith : x + B * m ≤ x + B * (m + 1))]
    have := cntI_pos P hj1 (by nlinarith : j < x + B * (m + 1)) hj3
    omega

/-- In any block `[y, y + R + 1)` of low starting points (`y + R + 8 ≤ Q*`) there is an `n`-good
window. -/
theorem good_in_block {n Q R Qs : ℕ} (hR : NoRunLonger n Q R) (hQs : Qs ≤ Q) (y : ℕ)
    (hy : y + R + 8 ≤ Qs) : ∃ j, y ≤ j ∧ j < y + (R + 1) ∧ NGood n Qs j := by
  obtain ⟨k, hk, hne⟩ := hR y (by omega)
  refine ⟨y + k - min k 4, by omega, by omega, Or.inr ⟨by omega, min k 4, by omega, ?_⟩⟩
  have e : y + k - min k 4 + min k 4 = y + k := by omega
  rw [e]; exact hne

/-- The count of `n`-good starting points in `[x, x + ℓ)`, all low (`x + ℓ + 7 ≤ Q*`):
`≥ ⌊ℓ/(R+1)⌋`. -/
theorem cnt_low {n Q R Qs : ℕ} (hR : NoRunLonger n Q R) (hQs : Qs ≤ Q) (x ℓ : ℕ)
    (hlow : x + ℓ + 7 ≤ Qs) : ℓ / (R + 1) ≤ cntI (NGood n Qs) x (x + ℓ) := by
  have hdm := Nat.div_mul_le_self ℓ (R + 1)
  have hb := cntI_blocks (NGood n Qs) x (R + 1) (ℓ / (R + 1)) (fun i hi => by
    have : (R + 1) * i + (R + 1) ≤ ℓ := by nlinarith
    exact good_in_block hR hQs _ (by omega))
  exact le_trans hb (cntI_mono_right _ (by nlinarith))

/-- The `n`-good starting points in `[a, a + ℓ)`: at least `(ℓ - 7)/(R+1) - 1` of them. -/
theorem cnt_total {n Q R Qs : ℕ} (hR : NoRunLonger n Q R) (hQs : Qs ≤ Q) (a ℓ : ℕ) :
    ((ℓ : ℝ) - 7) / (R + 1) - 1 ≤ cntI (NGood n Qs) a (a + ℓ) := by
  set z := a + ℓ
  set ℓ1 := min z (Qs - 7) - a
  set w := min z (max a Qs)
  have h1 : a + ℓ1 ≤ w := by omega
  have h2 : w ≤ z := by omega
  have hsplit : cntI (NGood n Qs) a z =
      cntI (NGood n Qs) a (a + ℓ1) + cntI (NGood n Qs) (a + ℓ1) w + cntI (NGood n Qs) w z := by
    rw [← cntI_split _ (by omega) h1, ← cntI_split _ (by omega) h2]
  have hhigh : cntI (NGood n Qs) w z = z - w := cntI_all _ (fun j hj1 hj2 => Or.inl (by omega))
  have hlow : ℓ1 / (R + 1) ≤ cntI (NGood n Qs) a (a + ℓ1) := by
    rcases Nat.eq_zero_or_pos ℓ1 with h0 | h0
    · rw [h0]; simp
    · exact cnt_low hR hQs a ℓ1 (by omega)
  have hlen : ℓ ≤ ℓ1 + (z - w) + 7 := by omega
  have hq := Nat.lt_mul_div_succ ℓ1 (Nat.succ_pos R)
  set q := ℓ1 / (R + 1)
  have hcnt : q + (z - w) ≤ cntI (NGood n Qs) a z := by rw [hsplit, hhigh]; omega
  have hB : (0 : ℝ) < R + 1 := by positivity
  have hqR : (ℓ1 : ℝ) < (R + 1) * (q + 1) := by exact_mod_cast hq
  have hlenR : (ℓ : ℝ) ≤ ℓ1 + ((z - w : ℕ) : ℝ) + 7 := by exact_mod_cast hlen
  have hcntR : (q : ℝ) + ((z - w : ℕ) : ℝ) ≤ cntI (NGood n Qs) a z := by exact_mod_cast hcnt
  have hzw : (0 : ℝ) ≤ ((z - w : ℕ) : ℝ) := Nat.cast_nonneg _
  rw [div_sub_one hB.ne', div_le_iff₀ hB]
  have : ((z - w : ℕ) : ℝ) ≤ (R + 1) * ((z - w : ℕ) : ℝ) := by
    have : (1 : ℝ) ≤ R + 1 := by have := (Nat.cast_nonneg R : (0 : ℝ) ≤ R); linarith
    nlinarith
  nlinarith

/-- **Lemma `lem:wgG` (Enough `n`-good windows).**

Paper: D8 §3.1, Lemma \ref{lem:wgG}: let `n` have exactly `Q` digits and no run longer than `R`,
`Q* ≤ Q`, `a ≥ 0`, `ρ ≥ 24`.  For some `o ∈ [0, 8)`, among the windows
`[a + o + 8i, a + o + 8i + 8)`, `0 ≤ i < ⌊ρ/8⌋ - 1`, at least `ρ/(8(R+1)) - 6` are `n`-good and
not straddling.

Full, and slightly more general: the hypotheses "exactly `Q` digits" and `ρ ≥ 24` are not
needed (the statement is trivial for small `ρ`).  The proof is not the paper's boundary count:
the windows of the eight tilings together start at every point of `[a, a + 8(⌊ρ/8⌋ - 1))`
(`sum_range_mul_split`), every `R + 1` consecutive low starting points contain an `n`-good one
(`good_in_block`), and every starting point `≥ Q*` is `n`-good; this gives at least
`ρ/(R+1) - 23` good windows in all, hence `ρ/(8(R+1)) - 23/8` for some offset. -/
theorem lem_wgG (n Q R Qs a ρ : ℕ) (hR : NoRunLonger n Q R) (hQs : Qs ≤ Q) :
    ∃ o < 8, (ρ : ℝ) / (8 * (R + 1)) - 6 ≤
      ((range (ρ / 8 - 1)).filter
        (fun i => NGood n Qs (a + o + 8 * i) ∧ ¬ Straddle Qs (a + o + 8 * i))).card := by
  set M := ρ / 8 - 1
  set cnt : ℕ → ℕ := fun o => ((range M).filter
    (fun i => NGood n Qs (a + o + 8 * i) ∧ ¬ Straddle Qs (a + o + 8 * i))).card
  have hcnt : ∀ o, cnt o = ∑ i ∈ range M, if NGood n Qs (a + o + 8 * i) then 1 else 0 := by
    intro o
    simp only [cnt, card_eq_sum_ones, sum_filter]
    apply sum_congr rfl; intro i _
    by_cases h : NGood n Qs (a + o + 8 * i)
    · simp [h, not_straddle_of_good h]
    · simp [h]
  have hsum : ∑ o ∈ range 8, cnt o = cntI (NGood n Qs) a (a + 8 * M) := by
    simp only [hcnt]
    rw [sum_comm, cntI, sum_Ico_eq_sum_range, show a + 8 * M - a = 8 * M by omega,
      sum_range_mul_split 8 _ M]
    apply sum_congr rfl; intro i _; apply sum_congr rfl; intro o _
    rw [show a + (o + 8 * i) = a + o + 8 * i by ring]
  have htot := cnt_total hR hQs a (8 * M)
  rw [← hsum] at htot
  have hM : (ρ : ℝ) - 15 ≤ ((8 * M : ℕ) : ℝ) := by
    have h8 : ρ ≤ 8 * (ρ / 8) + 7 := by omega
    have : ρ ≤ 8 * M + 15 := by omega
    have : (ρ : ℝ) ≤ ((8 * M : ℕ) : ℝ) + 15 := by exact_mod_cast this
    linarith
  have hB : (0 : ℝ) < R + 1 := by positivity
  have hB1 : (1 : ℝ) ≤ R + 1 := by have := (Nat.cast_nonneg R : (0 : ℝ) ≤ R); linarith
  have hlow : (ρ : ℝ) / (R + 1) - 23 ≤ ((8 * M : ℕ) - 7 : ℝ) / (R + 1) - 1 := by
    have : ((ρ : ℝ) - 22) / (R + 1) ≤ ((8 * M : ℕ) - 7 : ℝ) / (R + 1) :=
      div_le_div_of_nonneg_right (by linarith) hB.le
    have h22 : (22 : ℝ) / (R + 1) ≤ 22 := by rw [div_le_iff₀ hB]; nlinarith
    rw [sub_div] at this
    linarith
  by_contra hcon
  push Not at hcon
  have hlt : ∑ o ∈ range 8, (cnt o : ℝ) < ∑ _o ∈ range 8, ((ρ : ℝ) / (8 * (R + 1)) - 6) :=
    sum_lt_sum_of_nonempty ⟨0, by simp⟩ (fun o ho => hcon o (mem_range.1 ho))
  rw [sum_const, card_range, nsmul_eq_mul] at hlt
  have e : (8 : ℝ) * ((ρ : ℝ) / (8 * (R + 1)) - 6) = ρ / (R + 1) - 48 := by
    field_simp; ring
  have hcast : ((∑ o ∈ range 8, cnt o : ℕ) : ℝ) = ∑ o ∈ range 8, (cnt o : ℝ) := by push_cast; rfl
  linarith

/-! ## Part 2: the digit blocks and the tilings of `lem:wgW` / `lem:wgAv` -/

/-- The `i`-th `8`-digit block of `r` above offset `o`: the digits of `r` on `[o+8i, o+8i+8)`. -/
def blk (o r i : ℕ) : ℕ := r / 2 ^ (o + 8 * i) % 256

theorem blk_lt (o r i : ℕ) : blk o r i < 256 := Nat.mod_lt _ (by norm_num)

theorem testBit_blk (r i t : ℕ) (ht : t < 8) : (blk 0 r i).testBit t = r.testBit (8 * i + t) := by
  unfold blk
  rw [show (256 : ℕ) = 2 ^ 8 by norm_num, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  simp [ht, add_comm]

/-- The block map `r ↦ (blk 0 r i)_{i < K}` is injective on `[0, 2^{8K})`. -/
theorem blk_injOn (K : ℕ) : Set.InjOn (fun r : ℕ => fun i : Fin K => blk 0 r i)
    (range (2 ^ (8 * K)) : Set ℕ) := by
  intro r hr r' hr' h
  simp only [coe_range, Set.mem_Iio] at hr hr'
  apply Nat.eq_of_testBit_eq
  intro p
  by_cases hp : p < 8 * K
  · have hi : p / 8 < K := by omega
    have e := congrFun h ⟨p / 8, hi⟩
    simp only at e
    have h1 := testBit_blk r (p / 8) (p % 8) (Nat.mod_lt _ (by norm_num))
    have h2 := testBit_blk r' (p / 8) (p % 8) (Nat.mod_lt _ (by norm_num))
    rw [e, show 8 * (p / 8) + p % 8 = p by omega] at h1
    rw [show 8 * (p / 8) + p % 8 = p by omega] at h2
    rw [← h1, ← h2]
  · push Not at hp
    have hpow : 2 ^ (8 * K) ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) hp
    rw [Nat.testBit_eq_false_of_lt (by omega), Nat.testBit_eq_false_of_lt (by omega)]

/-- **The digit blocks of a uniform residue modulo `2^{8K}` are independent and uniform**: the
block map is a bijection of `[0, 2^{8K})` onto `[0, 256)^K`, so for every `G`,
`Σ_{r < 2^{8K}} G(blocks of r) = Σ_{h ∈ [0,256)^K} G(h)`. -/
theorem sum_range_pow_blocks (K : ℕ) (G : (Fin K → ℕ) → ℝ) :
    ∑ r ∈ range (2 ^ (8 * K)), G (fun i => blk 0 r i) =
      ∑ h ∈ Fintype.piFinset (fun _ : Fin K => range 256), G h := by
  have himg : (range (2 ^ (8 * K))).image (fun r : ℕ => fun i : Fin K => blk 0 r i) =
      Fintype.piFinset (fun _ : Fin K => range 256) := by
    apply eq_of_subset_of_card_le
    · intro h hh
      simp only [mem_image] at hh
      obtain ⟨r, _, rfl⟩ := hh
      simp only [Fintype.mem_piFinset, mem_range]
      exact fun i => blk_lt 0 r i
    · rw [card_image_of_injOn (blk_injOn K), Fintype.card_piFinset, card_range]
      simp [pow_mul]
  rw [← himg, sum_image (blk_injOn K)]

/-- `Σ_{x < A B} f(⌊x/A⌋) = A Σ_{i < B} f(i)`. -/
theorem sum_div_const (A B : ℕ) (hA : 0 < A) (f : ℕ → ℝ) :
    ∑ x ∈ range (A * B), f (x / A) = A * ∑ i ∈ range B, f i := by
  rw [sum_range_mul_split A _ B, mul_sum]
  apply sum_congr rfl; intro i _
  rw [sum_congr rfl (g := fun _ => f i) (fun o ho => by
    rw [show (o + A * i) / A = i by
      rw [Nat.add_mul_div_left _ _ hA, Nat.div_eq_of_lt (mem_range.1 ho), zero_add]])]
  simp

/-- `Σ_{x < A B} f(x mod A) = B Σ_{o < A} f(o)`. -/
theorem sum_mod_const (A B : ℕ) (f : ℕ → ℝ) :
    ∑ x ∈ range (A * B), f (x % A) = B * ∑ o ∈ range A, f o := by
  rw [sum_range_mul_split A _ B]
  rw [sum_congr rfl (g := fun _ => ∑ o ∈ range A, f o) (fun i _ => sum_congr rfl (fun o ho => by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (mem_range.1 ho)]))]
  simp

theorem blk_shift (o r i : ℕ) : blk o r i = blk 0 (r / 2 ^ o) i := by
  unfold blk; rw [Nat.div_div_eq_div_mul, ← pow_add, zero_add]

theorem blk_mod (r i M : ℕ) (hi : i < M) : blk 0 r i = blk 0 (r % 2 ^ (8 * M)) i := by
  unfold blk
  simp only [zero_add]
  rw [show (256 : ℕ) = 2 ^ 8 by norm_num]
  apply Nat.eq_of_testBit_eq; intro t
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow,
    Nat.testBit_div_two_pow, Nat.testBit_mod_two_pow]
  by_cases ht : t < 8
  · simp [ht, show t + 8 * i < 8 * M by omega]
  · simp [ht]

/-- **Independence of the digit blocks for a tiling with offset `o` (`lem:wgAv`).**
Let `r` be uniform on `[0, 2^ρ)` and `o + 8M ≤ ρ`.  If `0 ≤ F(r) ≤ Π_{i<M} (1 - δ_i 1[block i of r
above o is 8])` (the per-shift bound of `lem:wgW`, with window `i` isolated iff the digits of `r`
on `[o+8i, o+8i+8)` are those of `2³`), then `E_r F(r) ≤ Π_i (1 - 2⁻⁸ δ_i)`.  This is the
independence step of the proof of `lem:wgAv`(a), with the digit bijection now formalized. -/
theorem avg_blocks_bound (ρ o M : ℕ) (hM : o + 8 * M ≤ ρ) (δ : Fin M → ℝ) (F : ℕ → ℝ)
    (hF : ∀ r < 2 ^ ρ, F r ≤ ∏ i : Fin M, (1 - δ i * if blk o r i = 8 then 1 else 0)) :
    (∑ r ∈ range (2 ^ ρ), F r) / 2 ^ ρ ≤ ∏ i : Fin M, (1 - 2 ^ (-8 : ℤ) * δ i) := by
  set G : (Fin M → ℕ) → ℝ := fun h => ∏ i : Fin M, (1 - δ i * if h i = 8 then 1 else 0)
  have h1 : ∑ r ∈ range (2 ^ ρ), F r ≤ ∑ r ∈ range (2 ^ ρ), G (fun i => blk o r i) :=
    sum_le_sum (fun r hr => hF r (mem_range.1 hr))
  have hsplit : (2 : ℕ) ^ ρ = 2 ^ o * (2 ^ (8 * M) * 2 ^ (ρ - o - 8 * M)) := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  have h2 : ∑ r ∈ range (2 ^ ρ), G (fun i => blk o r i) =
      (2 ^ o * 2 ^ (ρ - o - 8 * M) : ℕ) *
        ∑ h ∈ Fintype.piFinset (fun _ : Fin M => range 256), G h := by
    rw [hsplit]
    simp only [blk_shift o]
    rw [sum_div_const (2 ^ o) _ (by positivity) (fun x => G (fun i => blk 0 x i))]
    rw [sum_congr rfl (g := fun x => G (fun i => blk 0 (x % 2 ^ (8 * M)) i)) (fun x _ => by
      have : (fun i : Fin M => blk 0 x i) = fun i : Fin M => blk 0 (x % 2 ^ (8 * M)) i := by
        funext i; exact blk_mod x i M i.2
      rw [this])]
    rw [sum_mod_const (2 ^ (8 * M)) _ (fun y => G (fun i => blk 0 y i)), sum_range_pow_blocks]
    push_cast; ring
  have h3 := (D8Analytic.lem_wgAv δ).1 G (fun h _ => le_rfl)
  have hpos : (0 : ℝ) < 2 ^ ρ := by positivity
  have hpi : ∏ _i : Fin M, (256 : ℝ) = 2 ^ (8 * M) := by
    rw [prod_const, card_univ, Fintype.card_fin, pow_mul]; norm_num
  rw [hpi] at h3
  rw [div_le_iff₀ hpos]
  have e : (2 : ℝ) ^ ρ = 2 ^ o * 2 ^ (ρ - o - 8 * M) * 2 ^ (8 * M) := by
    have := congrArg (fun k : ℕ => (k : ℝ)) hsplit; push_cast at this; rw [this]; ring
  have hA : (0 : ℝ) ≤ 2 ^ o * 2 ^ (ρ - o - 8 * M) := by positivity
  have h8 : (0 : ℝ) < 2 ^ (8 * M) := by positivity
  rw [div_le_iff₀ h8] at h3
  calc ∑ r ∈ range (2 ^ ρ), F r ≤ _ := h1
    _ = (2 ^ o * 2 ^ (ρ - o - 8 * M) : ℝ) *
        ∑ h ∈ Fintype.piFinset (fun _ : Fin M => range 256), G h := by rw [h2]; push_cast; ring
    _ ≤ (2 ^ o * 2 ^ (ρ - o - 8 * M) : ℝ) *
        ((∏ i : Fin M, (1 - 2 ^ (-8 : ℤ) * δ i)) * 2 ^ (8 * M)) :=
          mul_le_mul_of_nonneg_left h3 hA
    _ = (∏ i : Fin M, (1 - 2 ^ (-8 : ℤ) * δ i)) * 2 ^ ρ := by rw [e]; ring

/-- **The tiling count of `lem:wgAv`(a).**  For an offset `o < 8`, the windows
`[o + 8i, o + 8i + 8)`, `i < ⌊ρ/8⌋ - 1`, lie in `[0, ρ)`; there are `⌊ρ/8⌋ - 1` of them. -/
theorem tiling_inside (ρ o i : ℕ) (ho : o < 8) (hi : i < ρ / 8 - 1) : o + 8 * i + 8 ≤ ρ := by
  omega

theorem tiling_card (ρ : ℕ) : (range (ρ / 8 - 1)).card = ρ / 8 - 1 := card_range _

/-- At most one window of a tiling straddles `Q*`. -/
theorem straddle_unique (Qs o i i' : ℕ) (h : Straddle Qs (o + 8 * i))
    (h' : Straddle Qs (o + 8 * i')) : i = i' := by
  unfold Straddle at h h'; omega

/-! ## Part 3: Lemma `pvmb-lem:char_contract` -/

section CharContract

open DigitSums.ClassicalIneq DigitSums.D8Analytic2 DigitSums.D8Analytic2.M2 DigitSums.D8Analytic3 ComplexConjugate

/-- `e(½(A - B)) = (-1)^{A+B}`. -/
theorem eC_half_sub (A B : ℕ) : eC (1 / 2 * ((A : ℝ) - B)) = (-1 : ℂ) ^ (A + B) := by
  rw [show (1 / 2 : ℝ) * ((A : ℝ) - B) = A * (1 / 2) + B * (-(1 / 2)) by ring, eC_add, eC_natMul,
    eC_natMul, eC_half, eC_neg_half, pow_add]

/-- The additive contraction with an incoming borrow `c` (from `D8Analytic3.factor` at `δ = 0`
and `add_contract_matrix`): `|Σ_{u < 2^k} (-1)^{s(u) + s((N₁ - u - c) mod 2^k)} e(θu)| ≤
2^k (3/4)^{⌊T(N₁)/3⌋}`. -/
theorem inner_bound (k N1 : ℕ) (hN1 : N1 < 2 ^ k) (c : Bool) (θ : ℝ) :
    ‖∑ u ∈ range (2 ^ k), (-1 : ℂ) ^ (bs u + bs ((N1 + 2 ^ k - u - c.toNat) % 2 ^ k)) *
        eC (θ * u)‖ ≤ 2 ^ k * (3 / 4) ^ (Tbits N1 k / 3) := by
  have hG : ∑ u ∈ range (2 ^ k), (-1 : ℂ) ^ (bs u + bs ((N1 + 2 ^ k - u - c.toNat) % 2 ^ k)) *
      eC (θ * u) = (2 ^ k : ℂ) * (G k N1 (1 / 2 + 0) c false θ + G k N1 (1 / 2 + 0) c true θ) := by
    simp only [G, ← mul_add, ← mul_assoc, ← sum_add_distrib]
    rw [show (2 ^ k : ℂ) * (1 / 2 ^ k) = 1 by field_simp, one_mul]
    apply sum_congr rfl; intro u _
    simp only [g, add_zero]
    rw [← eC_half_sub]
    cases decide (N1 < u + c.toNat) <;> simp
  rw [hG, factor 0 k N1 hN1 θ c false, factor 0 k N1 hN1 θ c true, norm_mul]
  have hP := add_contract_matrix (fun j => N1.testBit j) k θ
  set P := prodFrom (Mj (fun j => N1.testBit j) θ 0) 0 k
  have hrow : ‖ent P c false + ent P c true‖ ≤ rn P := by
    cases c
    · exact (norm_add_le _ _).trans (by simpa [ent] using row0_le P)
    · exact (norm_add_le _ _).trans (by simpa [ent] using row1_le P)
  have h2 : ‖(2 ^ k : ℂ)‖ = 2 ^ k := by simp
  rw [h2]
  exact mul_le_mul_of_nonneg_left (hrow.trans hP) (by positivity)

/-- `s(x₀ + 2^j u) = s(x₀) + s(u)` for `x₀ < 2^j`. -/
theorem bs_add_two_pow_mul : ∀ (j x0 u : ℕ), x0 < 2 ^ j → bs (x0 + 2 ^ j * u) = bs x0 + bs u
  | 0, x0, u, h => by
    have : x0 = 0 := by simpa using h
    subst this; simp [bs]
  | j + 1, x0, u, h => by
    have e1 : x0 + 2 ^ (j + 1) * u = 2 * (x0 / 2 + 2 ^ j * u) + x0 % 2 := by
      rw [pow_succ]; have := Nat.div_add_mod x0 2; ring_nf; omega
    have e2 : x0 = 2 * (x0 / 2) + x0 % 2 := (Nat.div_add_mod x0 2).symm
    have hx : x0 / 2 < 2 ^ j := by rw [pow_succ] at h; omega
    rw [e1, bs_two_mul_add _ _ (Nat.mod_lt _ (by norm_num)),
      bs_add_two_pow_mul j (x0 / 2) u hx]
    conv_rhs => rw [e2, bs_two_mul_add _ _ (Nat.mod_lt _ (by norm_num))]
    ring

/-- `(r + P Y) mod (P Q) = r + P (Y mod Q)` for `r < P`. -/
theorem mod_split (P Q r Y : ℕ) (hQ : 0 < Q) (hr : r < P) :
    (r + P * Y) % (P * Q) = r + P * (Y % Q) := by
  have hY := Nat.mod_add_div Y Q
  have e : r + P * Y = (r + P * (Y % Q)) + (P * Q) * (Y / Q) := by
    conv_lhs => rw [← hY]
    ring
  rw [e, Nat.add_mul_mod_self_left]
  apply Nat.mod_eq_of_lt
  have : Y % Q + 1 ≤ Q := Nat.mod_lt _ hQ
  nlinarith

/-- The subtraction `N - x mod 2^a` split at position `j` (`P = 2^j`, `Q = 2^{a-j}`):
with `N = N₀ + P N₁`, `x = x₀ + P u` and the borrow `c = [N₀ < x₀]` into position `j`,
`(N - x) mod PQ = ((N₀ - x₀) mod P) + P ((N₁ - u - c) mod Q)`. -/
theorem sub_split (P Q N0 N1 x0 u : ℕ) (hQ : 0 < Q) (hx0 : x0 < P) (hN0 : N0 < P) (hu : u < Q) :
    (N0 + P * N1 + P * Q - (x0 + P * u)) % (P * Q) =
      (N0 + P - x0) % P + P * ((N1 + Q - u - (decide (N0 < x0)).toNat) % Q) := by
  have hPu : P * u + P ≤ P * Q := by nlinarith
  by_cases h : N0 < x0
  · simp only [h, decide_true, Bool.toNat_true]
    have e : N0 + P * N1 + P * Q - (x0 + P * u) = (N0 + P - x0) + P * (N1 + Q - u - 1) := by
      zify [(by omega : x0 ≤ N0 + P), (by omega : u + 1 ≤ N1 + Q),
        (by nlinarith : x0 + P * u ≤ N0 + P * N1 + P * Q)]
      push_cast [Nat.sub_sub, (by omega : u + 1 ≤ N1 + Q)]
      ring
    rw [e, mod_split P Q _ _ hQ (by omega), Nat.mod_eq_of_lt (by omega : N0 + P - x0 < P),
      Nat.sub_sub]
  · simp only [h, decide_false, Bool.toNat_false, Nat.sub_zero]
    push Not at h
    have e : N0 + P * N1 + P * Q - (x0 + P * u) = (N0 - x0) + P * (N1 + Q - u) := by
      zify [h, (by omega : u ≤ N1 + Q), (by nlinarith : x0 + P * u ≤ N0 + P * N1 + P * Q)]
      ring
    have e2 : (N0 + P - x0) % P = N0 - x0 := by
      rw [show N0 + P - x0 = (N0 - x0) + P * 1 by omega, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (by omega)]
    rw [e, mod_split P Q _ _ hQ (by omega), e2]

/-- **The `2`-adic Postnikov linearization** in the proof of `pvmb-lem:char_contract`: for
`a ≤ 2j`, `j ≤ a`, and a Dirichlet character `χ` modulo `2^a`, there is an integer `c_χ` with
`χ(1 + 2^j v) = e(c_χ v / 2^{a-j})` for all `v` (the group `1 + 2^j ℤ/2^a` is cyclic of order
`2^{a-j}`, generated by `1 + 2^j`). -/
theorem postnikov (a j : ℕ) (hj : j ≤ a) (h2j : a ≤ 2 * j) (χ : DirichletCharacter ℂ (2 ^ a)) :
    ∃ c : ℕ, ∀ v : ℕ, χ ((1 + 2 ^ j * v : ℕ) : ZMod (2 ^ a)) = eC ((c * v : ℝ) / 2 ^ (a - j)) := by
  have h0 : (2 : ZMod (2 ^ a)) ^ a = 0 := by exact_mod_cast ZMod.natCast_self (2 ^ a)
  have h2 : (2 : ZMod (2 ^ a)) ^ (2 * j) = 0 := by
    rw [show 2 * j = a + (2 * j - a) by omega, pow_add, h0, zero_mul]
  set w := χ ((1 + 2 ^ j : ℕ) : ZMod (2 ^ a))
  have hpow : ∀ v : ℕ, χ ((1 + 2 ^ j * v : ℕ) : ZMod (2 ^ a)) = w ^ v := by
    intro v
    induction v with
    | zero => simp
    | succ v ih =>
      have e : ((1 + 2 ^ j * (v + 1) : ℕ) : ZMod (2 ^ a)) =
          ((1 + 2 ^ j * v : ℕ) : ZMod (2 ^ a)) * ((1 + 2 ^ j : ℕ) : ZMod (2 ^ a)) := by
        push_cast
        linear_combination (-(v : ZMod (2 ^ a))) * h2
      rw [e, map_mul, ih, pow_succ]
  have hw : w ^ (2 ^ (a - j)) = 1 := by
    rw [← hpow]
    have e : ((1 + 2 ^ j * 2 ^ (a - j) : ℕ) : ZMod (2 ^ a)) = 1 := by
      push_cast; rw [← pow_add, show j + (a - j) = a by omega, h0, add_zero]
    rw [e, map_one]
  have : NeZero (2 ^ (a - j)) := ⟨by positivity⟩
  have hprim := Complex.isPrimitiveRoot_exp (2 ^ (a - j)) (by positivity)
  obtain ⟨i, _, hi⟩ := hprim.eq_pow_of_pow_eq_one hw
  refine ⟨i, fun v => ?_⟩
  rw [hpow, ← hi, ← pow_mul, ← Complex.exp_natCast_mul, eC]
  congr 1
  push_cast
  field_simp

/-- `χ(x₀ + 2^j u) = χ(x₀) χ(1 + 2^j x₀⁻¹ u)` for odd `x₀` (`x₀⁻¹` the inverse modulo `2^a`). -/
theorem chi_split (a j x0 u : ℕ) (hx0 : Odd x0) (χ : DirichletCharacter ℂ (2 ^ a)) :
    χ ((x0 + 2 ^ j * u : ℕ) : ZMod (2 ^ a)) = χ (x0 : ZMod (2 ^ a)) *
      χ ((1 + 2 ^ j * (((x0 : ZMod (2 ^ a))⁻¹).val * u) : ℕ) : ZMod (2 ^ a)) := by
  have : NeZero (2 ^ a) := ⟨by positivity⟩
  have hcop : Nat.Coprime x0 (2 ^ a) := Nat.Coprime.pow_right a (Nat.coprime_two_right.2 hx0)
  have hinv : (x0 : ZMod (2 ^ a)) * (((x0 : ZMod (2 ^ a))⁻¹).val : ZMod (2 ^ a)) = 1 := by
    rw [ZMod.natCast_zmod_val]; exact ZMod.coe_mul_inv_eq_one x0 hcop
  rw [← map_mul]
  congr 1
  push_cast
  linear_combination (-((2 : ZMod (2 ^ a)) ^ j * u)) * hinv

theorem odd_count : ∀ m, ((range (2 * m)).filter Odd).card = m
  | 0 => by simp
  | m + 1 => by
    have ih := odd_count m
    rw [card_filter] at ih ⊢
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih]
    have h1 : ¬ Odd (2 * m) := by simp
    have h2 : Odd (2 * m + 1) := by simp
    simp [h1, h2]

/-- **Lemma `pvmb-lem:char_contract`, strong form.**  For `a ≥ 1`, `N < 2^a` and every Dirichlet
character `χ` modulo `2^a`, with `j = ⌈a/2⌉`:
`(1/φ(2^a)) |Σ_{x ∈ (ℤ/2^a)^×} (-1)^{s_a(x) + s_a((N - x) mod 2^a)} χ̄(x)| ≤
(3/4)^{⌊T(N; [j, a))/3⌋}`.
The units of `ℤ/2^a` are the odd `x < 2^a`; `T(N; [j, a))` counts the `i ∈ [j, a-1)` with
`N_i ≠ N_{i+1}` (`Tcnt … j (a - j)`).  This is stronger than the printed statement (exponent
`⌊T/3⌋` instead of `⌊(T-1)/3⌋`, and `a ≥ 1` instead of `a ≥ 6`): the incoming borrow `c_in(x₀)`
into position `j` is kept as the incoming state of the transfer-matrix product
(`D8Analytic3.factor` with incoming borrow), so the paper's step "subtracting `1` changes the
transition count by at most `1`" is not needed. -/
theorem char_contract_strong (a N : ℕ) (ha : 1 ≤ a) (hN : N < 2 ^ a)
    (χ : DirichletCharacter ℂ (2 ^ a)) :
    ‖∑ x ∈ (range (2 ^ a)).filter Odd,
        (-1 : ℂ) ^ (bs x + bs ((N + 2 ^ a - x) % 2 ^ a)) * conj (χ (x : ZMod (2 ^ a)))‖ /
        (Nat.totient (2 ^ a) : ℝ) ≤
      (3 / 4) ^ (Tcnt (trans (fun i => N.testBit i)) ((a + 1) / 2) (a - (a + 1) / 2) / 3) := by
  set j := (a + 1) / 2 with hjdef
  set k := a - j with hkdef
  have hj1 : 1 ≤ j := by omega
  have hjk : j + k = a := by omega
  have h2j : a ≤ 2 * j := by omega
  set P := 2 ^ j with hPdef
  set Q := 2 ^ k with hQdef
  have hPQ : 2 ^ a = P * Q := by rw [hPdef, hQdef, ← pow_add, hjk]
  have hQ : 0 < Q := by positivity
  have hP : 0 < P := by positivity
  obtain ⟨c, hc⟩ := postnikov a j (by omega) h2j χ
  set N0 := N % P with hN0def
  set N1 := N / P with hN1def
  have hNsplit : N = N0 + P * N1 := (Nat.mod_add_div N P).symm
  have hN0 : N0 < P := Nat.mod_lt _ hP
  have hN1 : N1 < Q := by
    rw [hN1def, Nat.div_lt_iff_lt_mul hP]; rw [hPQ] at hN; linarith [mul_comm P Q]
  set B : ℝ := (3 / 4) ^ (Tbits N1 k / 3) with hBdef
  have hT : Tbits N1 k = Tcnt (trans (fun i => N.testBit i)) j k := by
    unfold Tbits Tcnt
    apply sum_congr rfl; intro i _
    simp only [D8Analytic2.trans, hN1def, hPdef, Nat.testBit_div_two_pow, zero_add]
    rw [show i + 1 + j = j + i + 1 by ring, show i + j = j + i by ring]
  -- the pieces
  set inv : ℕ → ℕ := fun x0 => ((x0 : ZMod (2 ^ a))⁻¹).val
  set θ : ℕ → ℝ := fun x0 => -((c * inv x0 : ℕ) : ℝ) / 2 ^ k
  set A : ℕ → ℂ := fun x0 =>
    (-1 : ℂ) ^ (bs x0 + bs ((N0 + P - x0) % P)) * conj (χ (x0 : ZMod (2 ^ a)))
  set Bs : ℕ → ℂ := fun x0 => ∑ u ∈ range (2 ^ k),
    (-1 : ℂ) ^ (bs u + bs ((N1 + 2 ^ k - u - (decide (N0 < x0)).toNat) % 2 ^ k)) *
      eC (θ x0 * u)
  have hterm : ∀ x0, Odd x0 → x0 < P → ∀ u, u < Q →
      (-1 : ℂ) ^ (bs (x0 + P * u) + bs ((N + 2 ^ a - (x0 + P * u)) % 2 ^ a)) *
          conj (χ ((x0 + P * u : ℕ) : ZMod (2 ^ a))) =
        A x0 * ((-1 : ℂ) ^ (bs u + bs ((N1 + 2 ^ k - u - (decide (N0 < x0)).toNat) % 2 ^ k)) *
          eC (θ x0 * u)) := by
    intro x0 hx0 hx0P u hu
    have hsub : (N + 2 ^ a - (x0 + P * u)) % 2 ^ a =
        (N0 + P - x0) % P + P * ((N1 + 2 ^ k - u - (decide (N0 < x0)).toNat) % 2 ^ k) := by
      rw [hPQ, hNsplit]; exact sub_split P Q N0 N1 x0 u hQ hx0P hN0 hu
    have hr : (N0 + P - x0) % P < 2 ^ j := Nat.mod_lt _ hP
    rw [hsub, bs_add_two_pow_mul j x0 u hx0P, bs_add_two_pow_mul j _ _ hr, chi_split a j x0 u hx0,
      hc, map_mul, conj_eC]
    simp only [A, θ, inv, pow_add]
    have e : -((c : ℝ) * ((((x0 : ZMod (2 ^ a))⁻¹).val * u : ℕ) : ℝ) / 2 ^ (a - j)) =
        -(((c * ((x0 : ZMod (2 ^ a))⁻¹).val : ℕ) : ℝ)) / 2 ^ k * u := by
      push_cast; rw [hkdef]; ring
    rw [e]; ring
  have hsum : ∑ x ∈ (range (2 ^ a)).filter Odd,
      (-1 : ℂ) ^ (bs x + bs ((N + 2 ^ a - x) % 2 ^ a)) * conj (χ (x : ZMod (2 ^ a))) =
      ∑ x0 ∈ (range P).filter Odd, A x0 * Bs x0 := by
    have hrange : range (2 ^ a) = range (P * Q) := by rw [hPQ]
    rw [sum_filter, sum_filter, hrange, sum_range_mul_split P _ Q, sum_comm]
    apply sum_congr rfl; intro x0 hx0
    have hEven : Even P := by rw [hPdef]; exact (Nat.even_pow' (by omega)).2 even_two
    by_cases hodd : Odd x0
    · rw [if_pos hodd]
      simp only [Bs, mul_sum]
      apply sum_congr rfl; intro u hu
      have : Odd (x0 + P * u) := by
        rw [Nat.odd_add]; exact iff_of_true hodd (hEven.mul_right u)
      rw [if_pos this, hterm x0 hodd (mem_range.1 hx0) u (mem_range.1 hu)]
    · rw [if_neg hodd]
      apply sum_eq_zero; intro u _
      have : ¬ Odd (x0 + P * u) := by
        rw [Nat.odd_add]; exact fun h => hodd (h.2 (hEven.mul_right u))
      rw [if_neg this]
  rw [hsum]
  have hA : ∀ x0, ‖A x0‖ ≤ 1 := by
    intro x0
    simp only [A, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_conj]
    exact DirichletCharacter.norm_le_one χ _
  have hBs : ∀ x0, ‖Bs x0‖ ≤ 2 ^ k * B := fun x0 => inner_bound k N1 hN1 _ (θ x0)
  have hB0 : 0 ≤ B := by positivity
  have hnorm : ‖∑ x0 ∈ (range P).filter Odd, A x0 * Bs x0‖ ≤
      ((range P).filter Odd).card * (2 ^ k * B) := by
    refine (norm_sum_le _ _).trans ?_
    rw [← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum; intro x0 _
    rw [norm_mul]
    calc ‖A x0‖ * ‖Bs x0‖ ≤ 1 * (2 ^ k * B) :=
          mul_le_mul (hA x0) (hBs x0) (norm_nonneg _) zero_le_one
      _ = 2 ^ k * B := one_mul _
  have hcard : ((range P).filter Odd).card = 2 ^ (j - 1) := by
    rw [hPdef, show 2 ^ j = 2 * 2 ^ (j - 1) by rw [← pow_succ']; congr 1; omega, odd_count]
  have htot : (Nat.totient (2 ^ a) : ℝ) = 2 ^ (a - 1) := by
    rw [Nat.totient_prime_pow Nat.prime_two (by omega)]; norm_num
  rw [htot, div_le_iff₀ (by positivity), ← hT]
  rw [hcard] at hnorm
  push_cast at hnorm
  calc _ ≤ (2 : ℝ) ^ (j - 1) * (2 ^ k * B) := hnorm
    _ = B * 2 ^ (a - 1) := by
      rw [← mul_assoc, ← pow_add, show j - 1 + k = a - 1 by omega]; ring

/-- **Lemma `pvmb-lem:char_contract`** as printed: for `a ≥ 6` (`a ≥ 1` suffices), `N < 2^a` and
every Dirichlet character `χ` modulo `2^a`,
`(1/φ(2^a)) |Σ_{x ∈ (ℤ/2^a)^×} (-1)^{s_a(x)+s_a((N-x) mod 2^a)} χ̄(x)| ≤
(3/4)^{⌊(T(N; [⌈a/2⌉, a)) - 1)/3⌋}`.  Paper: D8 Appendix, Lemma
\ref{pvmb-lem:char_contract}.  Full (from `char_contract_strong`). -/
theorem char_contract (a N : ℕ) (ha : 1 ≤ a) (hN : N < 2 ^ a)
    (χ : DirichletCharacter ℂ (2 ^ a)) :
    ‖∑ x ∈ (range (2 ^ a)).filter Odd,
        (-1 : ℂ) ^ (bs x + bs ((N + 2 ^ a - x) % 2 ^ a)) * conj (χ (x : ZMod (2 ^ a)))‖ /
        (Nat.totient (2 ^ a) : ℝ) ≤
      (3 / 4) ^ ((Tcnt (trans (fun i => N.testBit i)) ((a + 1) / 2) (a - (a + 1) / 2) - 1) / 3) :=
  (char_contract_strong a N ha hN χ).trans
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.div_le_div_right (Nat.sub_le _ _)))

end CharContract

/-! ## Part 4: Lemma `pvmb-lem:collar_peel` (the identity and `|E_{a'}|`) -/

section CollarPeel

open DigitSums.D8Coverage

/-- `ε = (-1)^{s(n) + s_{a'}(n) + (b - a' + 1) b_*}`, `b_* = 1 - d_run` (the paper's
`(-1)^{s(n) - s_{a'}(n) + (b-a'+1) b_*}`, same parity). -/
def epsCP (n a' b d : ℕ) : ℤ := (-1) ^ (s n + s (n % 2 ^ a') + (b + 1 - a') * (1 - d))

/-- **Lemma `pvmb-lem:collar_peel`, the identity.**  Let `n < 2^L` have a constant run `[a, b)` of
digit `d`, `1 ≤ a' ≤ b < L`.  For every `x ≤ n` outside `E_{a'}` (some digit of `x` in `[a, a')`
differs from `d`):
`(-1)^{s(x) + s(n - x)} = ε · F_hi(x) · F_lo(x mod 2^{a'})`,
with `ε = epsCP`, `F_hi = D8Coverage.Fhi n L b d` (the borrow chain started at `c_b = b_*`,
reading the digits of `x` at positions `≥ b`, i.e. a function of `⌊x/2^b⌋`, by
`D8Coverage.Fhi_congr`; its rule `c_{j+1} = x_j` if `c_j = n_j`, else `c_j`, is the paper's
`c_{j+1} = 1[y_{j-b} + c_j > n_j]`), and `F_lo = D8Coverage.Hbot n a'`
(`(-1)^{s_{a'}(u) + s_{a'}((n - u) mod 2^{a'})}`).
Paper: D8 Appendix, Lemma \ref{pvmb-lem:collar_peel}, first display.  Full for the identity; the
paper's `a' = a + 3ρ` and run length `b - a ≥ 4ρ + 200⌈ln L⌉` are not needed for it.  The
Wiener-norm bound is `CollarPeelWiener` (not proved). -/
theorem collar_peel_identity {n L x a b d a' : ℕ} (hn : n < 2 ^ L) (hx : x ≤ n) (hd : d ≤ 1)
    (ha' : 1 ≤ a') (ha'b : a' ≤ b) (hbL : b < L)
    (hrun : ∀ i, a ≤ i → i < b → bit n i = d) (hE : ∃ i, a ≤ i ∧ i < a' ∧ bit x i ≠ d) :
    (-1 : ℤ) ^ (s x + s (n - x)) = epsCP n a' b d * Fhi n L b d x * Hbot n a' x := by
  have hxL : x < 2 ^ L := lt_of_le_of_lt hx hn
  have h0 := parity_chain hxL hn
  rw [chain_a_ychain hxL hn hx] at h0
  rw [h0]
  have hpow : 0 < 2 ^ a' := by positivity
  have hb := parity_chain (Nat.mod_lt x hpow) (Nat.mod_lt n hpow)
  rw [ychain_eq_mod (Nat.mod_lt x hpow) (Nat.mod_lt n hpow)] at hb
  rw [sum_congr rfl (fun j hj => carry_mod_two_pow n x a' j (by
    have := (mem_Ico.1 hj).2; omega))] at hb
  have hH : Hbot n a' x = (-1) ^ (s (n % 2 ^ a') + ∑ j ∈ Ico 1 a', carry n x j) := by
    unfold Hbot; rw [hb]
  have hsplit : ∑ j ∈ Ico 1 L, carry n x j =
      ∑ j ∈ Ico 1 a', carry n x j + ∑ j ∈ Ico a' (b + 1), carry n x j +
      ∑ j ∈ Ico (b + 1) L, carry n x j := by
    rw [sum_Ico_consecutive _ ha' (by omega : a' ≤ b + 1),
      sum_Ico_consecutive _ (by omega : 1 ≤ b + 1) (by omega : b + 1 ≤ L)]
  have hlock := carry_locked hd hrun hE
  have hS2 : ∑ j ∈ Ico a' (b + 1), carry n x j = (b + 1 - a') * (1 - d) :=
    sum_Ico_const_carry (fun j h1 h2 => hlock j h1 (by omega))
  have hS3 : ∑ j ∈ Ico (b + 1) L, carry n x j = ∑ m ∈ Ico 1 (L - b), cf n x b (1 - d) m :=
    sum_Ico_carry_cf (hlock b ha'b le_rfl)
  rw [hH, hsplit, hS2, hS3]
  unfold epsCP Fhi
  simp only [← pow_add]
  set A := ∑ j ∈ Ico 1 a', carry n x j
  set C := ∑ m ∈ Ico 1 (L - b), cf n x b (1 - d) m
  have e : s n + s (n % 2 ^ a') + (b + 1 - a') * (1 - d) + C + (s (n % 2 ^ a') + A) =
      (s n + (A + (b + 1 - a') * (1 - d) + C)) + 2 * s (n % 2 ^ a') := by ring
  rw [e, pow_add (-1 : ℤ) _ (2 * s (n % 2 ^ a')), pow_mul, neg_one_sq, one_pow, mul_one]

/-- **Lemma `pvmb-lem:collar_peel`, the bound on `|E_{a'}|`.**  For `n ∈ [2^{L-1}, 2^L)` and
`a' = a + 3ρ ≤ L`, the set `E_{a'}` of `x ∈ [0, n)` whose digits on `[a, a')` all equal `d` has
`|E_{a'}| ≤ 2n 2^{-3ρ}`.  Full. -/
theorem collar_peel_card_E {n L a ρ d : ℕ} (hn : InRange n L) (hL : 1 ≤ L) (h : a + 3 * ρ ≤ L) :
    (((range n).filter (fun x : ℕ => ∀ i, a ≤ i → i < a + 3 * ρ → bit x i = d)).card : ℝ) ≤
      2 * n * ((2 : ℝ) ^ (3 * ρ))⁻¹ := by
  have hc : ((range n).filter (fun x : ℕ => ∀ i, a ≤ i → i < a + 3 * ρ → bit x i = d)).card ≤
      2 ^ (L - 3 * ρ) := by
    refine le_trans (card_le_card ?_) (card_prescribed_bits_le (k := a) (T := 3 * ρ) (L := L) h
      (fun _ => d))
    intro x hx
    simp only [mem_filter, mem_range] at hx ⊢
    exact ⟨lt_trans hx.1 hn.2, hx.2⟩
  have e := two_pow_sub_le (k := 3 * ρ) hn.1 (by omega) hL
  have hc' : (((range n).filter (fun x : ℕ => ∀ i, a ≤ i → i < a + 3 * ρ → bit x i = d)).card : ℝ)
      ≤ ((2 ^ (L - 3 * ρ) : ℕ) : ℝ) := by exact_mod_cast hc
  linarith

end CollarPeel

/-! ## Part 5: the Wiener-norm bounds and the `Γ` = chain identification (named, not proved) -/

/-- The discrete Wiener norm on `ℤ/2^L`: `‖f‖_A = Σ_h |f̂(h)|`,
`f̂(h) = 2^{-L} Σ_x f(x) e(-hx/2^L)`. -/
noncomputable def wiener (L : ℕ) (f : ℕ → ℂ) : ℝ :=
  ∑ h ∈ range (2 ^ L), ‖(1 / 2 ^ L : ℂ) * ∑ x ∈ range (2 ^ L),
    f x * DigitSums.ClassicalIneq.eC (-((h : ℝ) * x / 2 ^ L))‖

/-- **Not proved (named hypothesis).**  The Wiener-norm bound of Lemma
\ref{pvmb-lem:collar_peel}: `‖F_hi(⌊·/2^b⌋)‖_{A(ℤ/2^L)} ≤ 2^{T_top} (2L²)^{T_top + 1}`,
`T_top = T(n; [b, L))` (6.3–6.4 count, `D8Coverage.Tj`).  It serves Row 4 (Theorem
\ref{pvmb-thm:midband}, Stage 1) and Row 5 (through `CollarPeelWienerDouble`).  See the report for
a point in the paper's proof (the interval indicators need moduli `2^w`, `u_i ≤ w ≤ v_i`, not
only `2^{v_i}`). -/
def CollarPeelWiener : Prop :=
  ∀ (n L b d : ℕ), b < L → n < 2 ^ L →
    wiener L (fun x => (D8Coverage.Fhi n L b d x : ℂ)) ≤
      2 ^ D8Coverage.Tj n L b L * (2 * (L : ℝ) ^ 2) ^ (D8Coverage.Tj n L b L + 1)

/-- **Not proved (named hypothesis).**  The Wiener-norm bound of Lemma
\ref{pvcc-lem:double-collar}: `‖F_hi F_mid‖_{A(ℤ/2^L)} ≤ 2^{T_top + T_mid} (2L²)^{T_top+T_mid+2}`,
`T_top = T(n; [b₁, L))`, `T_mid = T(n; [b₂, a₁'))`.  It serves Row 5 (Theorem
\ref{pvcc-thm:residual}). -/
def CollarPeelWienerDouble : Prop :=
  ∀ (n L b₁ d₁ b₂ d₂ a₁' : ℕ), b₂ < a₁' → a₁' ≤ b₁ → b₁ < L → n < 2 ^ L →
    wiener L (fun x => (D8Coverage.Fhi n L b₁ d₁ x * D8Coverage.Fmid n b₂ d₂ a₁' x : ℂ)) ≤
      2 ^ (D8Coverage.Tj n L b₁ L + D8Coverage.Tj n L b₂ a₁') *
        (2 * (L : ℝ) ^ 2) ^ (D8Coverage.Tj n L b₁ L + D8Coverage.Tj n L b₂ a₁' + 2)

end DigitSums.D8Analytic4

#print axioms DigitSums.D8Analytic4.lem_wgG
#print axioms DigitSums.D8Analytic4.sum_range_mul_split
#print axioms DigitSums.D8Analytic4.sum_range_pow_blocks
#print axioms DigitSums.D8Analytic4.avg_blocks_bound
#print axioms DigitSums.D8Analytic4.tiling_inside
#print axioms DigitSums.D8Analytic4.straddle_unique
#print axioms DigitSums.D8Analytic4.inner_bound
#print axioms DigitSums.D8Analytic4.postnikov
#print axioms DigitSums.D8Analytic4.chi_split
#print axioms DigitSums.D8Analytic4.sub_split
#print axioms DigitSums.D8Analytic4.char_contract_strong
#print axioms DigitSums.D8Analytic4.char_contract
#print axioms DigitSums.D8Analytic4.collar_peel_identity
#print axioms DigitSums.D8Analytic4.collar_peel_card_E
