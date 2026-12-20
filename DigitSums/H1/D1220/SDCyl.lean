import DigitSums.H1.D1220.B3Sampler
import DigitSums.H1.StructDecompOneLetter

/-!
# D1220 / prop:struct-decomp: from part (ii)'s cylinders to the (b3) terminal format

Paper 1 v4.3, `prop:struct-decomp` (ii) (l.1479-1481) and its use at l.1801-1815
(eq:T-pointwise).  The Lean part (ii) (`DigitSums.H1.StructDecomp.*_of_oneLetter`) produces,
for each fine cell with collar values `w`, a combination of `EndBlock.TwCyl`s with weighted mass
`∑ |c| M_f ≤ Mass · M_z`.  The (b3) node `D1220.B3.Node_StructDecomp` uses `D1220.B3.TwCyl`
(top cell `(top, rz)`, prescribed interior digits, list of runs) with unweighted per-cell mass
(eq:T-pointwise).  This file proves the exact conversion:

* `inZ_cellW_iff`: the cell `{⌊m/b^{n-c}⌋ = τ, m mod b^c = ρ}` is the fine cell with collar
  values `cellW τ ρ` (for `2c ≤ n`).
* `eval_toB3`: the converted cylinder evaluates to the original one on the cell, `0` off it.
* `toB3_WF`: the converted cylinder satisfies `TwCyl.WF` (interior digits, runs, `rad(b r_0)`).
* `cell_list_of_partII`: per cell, a list of converted cylinders reproducing `T` on the cell
  with unweighted mass `≤ b^{K_1} Mass` (this is the paper's step `M_f ≥ b^{-K_1} M_z`).
* `assemble_cells`: gluing the cells into one `TermWF`-shaped list.
* `point_decomp`: the trivial decomposition into point cylinders (used for bounded `n`).
-/

namespace D1220.SD

open scoped BigOperators Classical
open Finset

abbrev EBCyl := DigitSums.H1.EndBlock.TwCyl
abbrev B3Cyl := D1220.B3.TwCyl

local notation "dig" => DigitSums.H1.EndBlock.dig
local notation "inZ" => DigitSums.H1.EndBlock.inZ
local notation "cardZ" => DigitSums.H1.EndBlock.cardZ
local notation "ecollar" => DigitSums.H1.StructDecomp.collar

/-! ## Digits -/

lemma dig_mod_of_lt {b c s m : ℕ} (hs : s < c) : dig b s (m % b ^ c) = dig b s m := by
  unfold DigitSums.H1.EndBlock.dig
  have hc : b ^ c = b ^ s * b ^ (c - s) := by rw [← pow_add, Nat.add_sub_cancel' hs.le]
  rw [hc, Nat.mod_mul_right_div_self]
  have : b ∣ b ^ (c - s) := dvd_pow_self b (by omega)
  exact Nat.mod_mod_of_dvd _ this

lemma eq_of_dig_eq {b n x y : ℕ} (hx : x < b ^ n) (hy : y < b ^ n)
    (h : ∀ s < n, dig b s x = dig b s y) : x = y := by
  rw [DigitSums.H1.EndBlock.eq_sum_dig hx, DigitSums.H1.EndBlock.eq_sum_dig hy]
  exact sum_congr rfl fun s hs => by rw [h s (mem_range.1 hs)]

lemma dig_lt {b s m : ℕ} (hb : 0 < b) : dig b s m < b := Nat.mod_lt _ hb

lemma div_lt_of_lt_pow {b n c m : ℕ} (hcn : c ≤ n) (hm : m < b ^ n) : m / b ^ (n - c) < b ^ c := by
  apply Nat.div_lt_of_lt_mul
  rwa [← pow_add, Nat.sub_add_cancel hcn]

/-- Collar values of the cell `(τ, ρ)`: bottom collar from `ρ`, top collar from `τ`. -/
def cellW (b n c τ ρ : ℕ) : ℕ → ℕ := fun s =>
  if s < c then dig b s ρ else dig b (s - (n - c)) τ

lemma cellW_lt {b n c τ ρ : ℕ} (hb : 0 < b) (s : ℕ) : cellW b n c τ ρ s < b := by
  unfold cellW; split_ifs <;> exact dig_lt hb

/-- The cell `{⌊m/b^{n-c}⌋ = τ, m mod b^c = ρ}` is the fine cell with collar values `cellW`. -/
lemma inZ_cellW_iff {b n c τ ρ m : ℕ} (hb : 0 < b) (h2c : 2 * c ≤ n) (hm : m < b ^ n)
    (hτ : τ < b ^ c) (hρ : ρ < b ^ c) :
    inZ b (ecollar n c) (cellW b n c τ ρ) m ↔ (m / b ^ (n - c) = τ ∧ m % b ^ c = ρ) := by
  have hcn : c ≤ n := by omega
  constructor
  · intro H
    constructor
    · refine eq_of_dig_eq (n := c) (div_lt_of_lt_pow hcn hm) hτ fun s hs => ?_
      rw [DigitSums.H1.StructDecomp.dig_div_pow]
      have hmem : n - c + s ∈ ecollar n c := by
        simp only [DigitSums.H1.StructDecomp.collar, mem_union, mem_range, mem_Ico]; right; omega
      rw [H _ hmem]
      unfold cellW
      rw [if_neg (by omega)]
      congr 1; omega
    · have hlt : m % b ^ c < b ^ c := Nat.mod_lt _ (pow_pos hb c)
      refine eq_of_dig_eq (n := c) hlt hρ fun s hs => ?_
      rw [dig_mod_of_lt hs]
      have hmem : s ∈ ecollar n c := by
        simp only [DigitSums.H1.StructDecomp.collar, mem_union, mem_range]; left; exact hs
      rw [H _ hmem]; unfold cellW; rw [if_pos hs]
  · rintro ⟨h1, h2⟩ s hs
    unfold cellW
    split_ifs with hsc
    · rw [← h2, dig_mod_of_lt hsc]
    · simp only [DigitSums.H1.StructDecomp.collar, mem_union, mem_range, mem_Ico] at hs
      rw [← h1, DigitSums.H1.StructDecomp.dig_div_pow]
      congr 1; omega

/-! ## Phases -/

lemma ePhase_eq_ee (x : ℝ) : SpecB1B5.ePhase x = DigitSums.H1.EndBlock.ee x := by
  unfold SpecB1B5.ePhase DigitSums.H1.EndBlock.ee; congr 1; push_cast; ring

lemma prod_map_filter_eq {α : Type*} (L : List α) (p : α → Bool) (g : α → ℂ)
    (hg : ∀ x ∈ L, p x = false → g x = 1) :
    ((L.filter p).map g).prod = (L.map g).prod := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have ih' := ih fun x hx => hg x (List.mem_cons_of_mem a hx)
    by_cases ha : p a
    · simp [ha, ih']
    · have : g a = 1 := hg a (List.mem_cons_self) (by simpa using ha)
      simp [ha, ih', this]

lemma sum_map_filter_ite {α M : Type*} [AddCommMonoid M] (l : List α) (q : α → Bool)
    (h : α → M) :
    ((l.filter q).map h).sum = (l.map (fun x => if q x then h x else 0)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => by_cases ha : q a <;> simp [ha, ih]

/-! ## The conversion -/

/-- The run triples of an `EndBlock` cylinder (empty runs dropped). -/
def runsOf (C : EBCyl) : List (ℕ × ℕ × ℤ) :=
  ((List.finRange C.T).map (fun t => (C.st t, C.st t + C.len t, C.u t))).filter
    (fun x => decide (x.1 < x.2.1))

/-- An `EndBlock` cylinder as a (b3) cylinder on the top cell `(τ, ρ)` with collar `c`. -/
def toB3 (C : EBCyl) (n c τ ρ : ℕ) : B3Cyl where
  top := τ
  rz := ρ
  r0 := C.r0
  pres := C.Z \ ecollar n c
  pval := C.dv
  runs := runsOf C

lemma runVal_eq_xR (C : EBCyl) (b m : ℕ) (t : Fin C.T) :
    D1220.B3.runVal b (C.st t) (C.st t + C.len t) m = C.xR b t m := by
  unfold D1220.B3.runVal DigitSums.H1.EndBlock.TwCyl.xR
  rw [Nat.add_sub_cancel_left, DigitSums.H1.StructDecomp.div_pow_mod_eq_bval,
    DigitSums.H1.StructDecomp.bval, Finset.sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel_left]

lemma runs_prod_eq (C : EBCyl) (b m : ℕ) :
    ((runsOf C).map (fun x => SpecB1B5.ePhase ((x.2.2 : ℝ) * (D1220.B3.runVal b x.1 x.2.1 m : ℝ) /
      (C.r0 : ℝ)))).prod =
    ∏ t : Fin C.T, DigitSums.H1.EndBlock.ee ((C.u t : ℝ) * (C.xR b t m : ℝ) / (C.r0 : ℝ)) := by
  unfold runsOf
  rw [prod_map_filter_eq]
  · rw [List.map_map, Fin.prod_univ_def]
    congr 1
    refine List.map_congr_left fun t _ => ?_
    simp only [Function.comp]
    rw [runVal_eq_xR, ePhase_eq_ee]
  · intro x hx hp
    simp only [List.mem_map, List.mem_finRange, true_and] at hx
    obtain ⟨t, rfl⟩ := hx
    simp only [decide_eq_false_iff_not, not_lt] at hp
    have hl : C.len t = 0 := by omega
    rw [runVal_eq_xR]
    simp [DigitSums.H1.EndBlock.TwCyl.xR, hl, ePhase_eq_ee, DigitSums.H1.EndBlock.ee]

/-- **The converted cylinder evaluates to the original on its cell and to `0` off it**, provided
its collar prescriptions are the cell's. -/
lemma eval_toB3 {b n c τ ρ m : ℕ} (C : EBCyl) (hb : 0 < b) (h2c : 2 * c ≤ n) (hm : m < b ^ n)
    (hτ : τ < b ^ c) (hρ : ρ < b ^ c)
    (hcol : ∀ s ∈ ecollar n c, C.dv s = cellW b n c τ ρ s) :
    D1220.B3.TwCyl.eval b n c (toB3 C n c τ ρ) m =
      if (m / b ^ (n - c) = τ ∧ m % b ^ c = ρ) then C.g b m else 0 := by
  unfold D1220.B3.TwCyl.eval DigitSums.H1.EndBlock.TwCyl.g
  simp only [toB3]
  by_cases hcell : (m / b ^ (n - c) = τ ∧ m % b ^ c = ρ)
  · rw [if_pos hcell]
    have hZc := (inZ_cellW_iff hb h2c hm hτ hρ).2 hcell
    rw [runs_prod_eq]
    by_cases hint : ∀ i ∈ C.Z \ ecollar n c, SpecB1B5.digitBase b i m = C.dv i
    · have hZ : inZ b C.Z C.dv m := by
        intro s hs
        by_cases hsc : s ∈ ecollar n c
        · rw [hcol s hsc]; exact hZc s hsc
        · exact hint s (mem_sdiff.2 ⟨hs, hsc⟩)
      rw [if_pos hZ, one_mul]
      exact if_pos ⟨hcell.1, hcell.2, hint⟩
    · have hZ : ¬ inZ b C.Z C.dv m := fun H => hint fun i hi => H i (mem_sdiff.1 hi).1
      rw [if_neg hZ, zero_mul]
      exact if_neg (fun H => hint H.2.2)
  · rw [if_neg hcell]
    exact if_neg (fun H => hcell ⟨H.1, H.2.1⟩)

/-- **The converted cylinder is well formed** (l.1810-1813): interior prescribed digits and runs
inside `[c, n-c)`, at most `K` of each, `rad(b r_0) ∣ rad(b r)`. -/
lemma toB3_WF {b r n c K1 Truns r' τ ρ : ℕ} {K : ℝ} (C : EBCyl)
    (hC : DigitSums.H1.StructDecomp.IsEndBlockCyl b n c K1 Truns r' C)
    (hτ : τ < b ^ c) (hρ : ρ < b ^ c) (hr' : ∀ p : ℕ, p.Prime → p ∣ r' → p ∣ b * r)
    (hK1 : (K1 : ℝ) ≤ K) (hTr : (Truns : ℝ) ≤ K) :
    (toB3 C n c τ ρ).WF b r n c K := by
  refine ⟨hτ, hρ, hC.pos, hC.cop, fun p hp hpd => hr' p hp (dvd_trans hpd hC.dvd), ?_, ?_, ?_, ?_⟩
  · intro i hi
    simp only [toB3, mem_sdiff, DigitSums.H1.StructDecomp.collar, mem_union, mem_range,
      mem_Ico, not_or, not_and, not_lt] at hi
    have := mem_range.1 (hC.Zsub hi.1)
    obtain ⟨h1, h2⟩ := hi.2
    constructor
    · exact h1
    · by_contra hh; push_neg at hh; have := h2 hh; omega
  · simp only [toB3]
    exact le_trans (by exact_mod_cast hC.interior) hK1
  · simp only [toB3, runsOf]
    refine le_trans ?_ hTr
    have h1 := List.length_filter_le (fun x : ℕ × ℕ × ℤ => decide (x.1 < x.2.1))
      ((List.finRange C.T).map (fun t => (C.st t, C.st t + C.len t, C.u t)))
    simp only [List.length_map, List.length_finRange] at h1
    exact_mod_cast le_trans h1 hC.runs
  · intro x hx
    simp only [toB3, runsOf, List.mem_filter, List.mem_map, List.mem_finRange, true_and,
      decide_eq_true_eq] at hx
    obtain ⟨⟨t, rfl⟩, hlt⟩ := hx
    simp only at hlt ⊢
    have hl : 0 < C.len t := by omega
    have i0 := hC.inside t 0 hl
    have i1 := hC.inside t (C.len t - 1) (by omega)
    refine ⟨by simpa using i0.1, hlt, ?_⟩
    omega

/-- **Per cell: part (ii)'s cylinders in the (b3) format.**  From the output of part (ii) on the
fine cell `(τ, ρ)` (identity, shape, weighted mass `∑|c| M_f ≤ Mass M_z`), a list of (b3)
cylinders on that cell reproducing `T` there, with unweighted mass `≤ b^{K_1} Mass` (the paper's
`M_f ≥ b^{-K_1} M_z`, l.1814).  Cylinders that vanish on the cell are dropped. -/
theorem cell_list_of_partII {b r n c K1 Truns r' τ ρ : ℕ} {K Mass : ℝ} {Tf : ℕ → ℂ}
    (hb : 0 < b) (h2c : 2 * c ≤ n) (hτ : τ < b ^ c) (hρ : ρ < b ^ c)
    (hr' : ∀ p : ℕ, p.Prime → p ∣ r' → p ∣ b * r) (hK1 : (K1 : ℝ) ≤ K) (hTr : (Truns : ℝ) ≤ K)
    (H : ∃ (ι : Type) (_ : Fintype ι) (coeff : ι → ℂ) (C : ι → EBCyl),
      (∀ m < b ^ n, (if inZ b (ecollar n c) (cellW b n c τ ρ) m then Tf m else 0) =
        ∑ α, coeff α * (C α).g b m) ∧
      (∀ α, DigitSums.H1.StructDecomp.IsEndBlockCyl b n c K1 Truns r' (C α)) ∧
      (∑ α, ‖coeff α‖ * (cardZ b n (C α).Z (C α).dv : ℝ)) ≤
        Mass * (cardZ b n (ecollar n c) (cellW b n c τ ρ) : ℝ)) :
    ∃ Lc : List (ℂ × B3Cyl), (∀ p ∈ Lc, p.2.top = τ ∧ p.2.rz = ρ ∧ p.2.WF b r n c K) ∧
      (Lc.map (fun p => ‖p.1‖)).sum ≤ (b : ℝ) ^ K1 * Mass ∧
      ∀ m < b ^ n, D1220.B3.termEval b n c Lc m =
        if (m / b ^ (n - c) = τ ∧ m % b ^ c = ρ) then Tf m else 0 := by
  obtain ⟨ι, hι, coeff, C, hid, hcyl, hmass⟩ := H
  set w := cellW b n c τ ρ with hw
  have hcn : c ≤ n := by omega
  have hb1 : 1 ≤ b := hb
  have hcolR : ecollar n c ⊆ range n := DigitSums.H1.StructDecomp.LightTerm.collar_sub_range hcn
  let kept : ι → Prop := fun α =>
    (∀ s ∈ ecollar n c, (C α).dv s = w s) ∧ 0 < cardZ b n (C α).Z (C α).dv
  let S : Finset ι := univ.filter kept
  -- vanishing of the dropped cylinders on the cell
  have hdrop : ∀ α, α ∉ S → ∀ m < b ^ n, (m / b ^ (n - c) = τ ∧ m % b ^ c = ρ) →
      (C α).g b m = 0 := by
    intro α hα m hm hcell
    have hZc := (inZ_cellW_iff hb h2c hm hτ hρ).2 hcell
    unfold DigitSums.H1.EndBlock.TwCyl.g
    rw [if_neg, zero_mul]
    intro hZ
    apply hα
    simp only [S, mem_filter, mem_univ, true_and]
    refine ⟨fun s hs => ?_, ?_⟩
    · exact (hZ s ((hcyl α).collar_sub hs)).symm.trans (hZc s hs)
    · unfold DigitSums.H1.EndBlock.cardZ
      exact card_pos.2 ⟨m, mem_filter.2 ⟨mem_range.2 hm, hZ⟩⟩
  -- mass comparison for kept cylinders
  have hMz : (cardZ b n (ecollar n c) w : ℝ) =
      (b : ℝ) ^ ((range n).filter (· ∉ ecollar n c)).card :=
    DigitSums.H1.EndBlock.cardZ_eq hb1 hcolR fun s _ => cellW_lt hb s
  have hMzpos : 0 < (cardZ b n (ecollar n c) w : ℝ) := by
    rw [hMz]; exact pow_pos (by exact_mod_cast hb) _
  have hcmp : ∀ α ∈ S, (cardZ b n (ecollar n c) w : ℝ) ≤
      (b : ℝ) ^ K1 * (cardZ b n (C α).Z (C α).dv : ℝ) := by
    intro α hα
    simp only [S, mem_filter, mem_univ, true_and] at hα
    obtain ⟨x, hx⟩ := card_pos.1 hα.2
    rw [mem_filter, mem_range] at hx
    have hdv : ∀ s ∈ (C α).Z, (C α).dv s < b := fun s hs => by
      rw [← hx.2 s hs]; exact dig_lt hb
    rw [hMz, DigitSums.H1.EndBlock.cardZ_eq hb1 (hcyl α).Zsub hdv, ← pow_add]
    apply pow_le_pow_right₀ (by exact_mod_cast hb1)
    have hsub : (range n).filter (· ∉ ecollar n c) ⊆
        (range n).filter (· ∉ (C α).Z) ∪ ((C α).Z \ ecollar n c) := by
      intro s hs
      rw [mem_filter] at hs
      by_cases hsZ : s ∈ (C α).Z
      · exact mem_union_right _ (mem_sdiff.2 ⟨hsZ, hs.2⟩)
      · exact mem_union_left _ (mem_filter.2 ⟨hs.1, hsZ⟩)
    have := le_trans (card_le_card hsub) (card_union_le _ _)
    have h2 := (hcyl α).interior
    omega
  refine ⟨S.toList.map (fun α => (coeff α, toB3 (C α) n c τ ρ)), ?_, ?_, ?_⟩
  · intro p hp
    simp only [List.mem_map, Finset.mem_toList] at hp
    obtain ⟨α, _, rfl⟩ := hp
    exact ⟨rfl, rfl, toB3_WF (C α) (hcyl α) hτ hρ hr' hK1 hTr⟩
  · rw [List.map_map]
    simp only [Function.comp_def]
    rw [Finset.sum_map_toList]
    have key : (∑ α ∈ S, ‖coeff α‖) * (cardZ b n (ecollar n c) w : ℝ) ≤
        ((b : ℝ) ^ K1 * Mass) * (cardZ b n (ecollar n c) w : ℝ) := by
      calc (∑ α ∈ S, ‖coeff α‖) * (cardZ b n (ecollar n c) w : ℝ)
          = ∑ α ∈ S, ‖coeff α‖ * (cardZ b n (ecollar n c) w : ℝ) := by rw [sum_mul]
        _ ≤ ∑ α ∈ S, ‖coeff α‖ * ((b : ℝ) ^ K1 * (cardZ b n (C α).Z (C α).dv : ℝ)) :=
            sum_le_sum fun α hα => mul_le_mul_of_nonneg_left (hcmp α hα) (norm_nonneg _)
        _ = (b : ℝ) ^ K1 * ∑ α ∈ S, ‖coeff α‖ * (cardZ b n (C α).Z (C α).dv : ℝ) := by
            rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
        _ ≤ (b : ℝ) ^ K1 * ∑ α, ‖coeff α‖ * (cardZ b n (C α).Z (C α).dv : ℝ) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity
        _ ≤ (b : ℝ) ^ K1 * (Mass * (cardZ b n (ecollar n c) w : ℝ)) :=
            mul_le_mul_of_nonneg_left hmass (by positivity)
        _ = ((b : ℝ) ^ K1 * Mass) * (cardZ b n (ecollar n c) w : ℝ) := by ring
    exact le_of_mul_le_mul_right key hMzpos
  · intro m hm
    unfold D1220.B3.termEval
    rw [List.map_map]
    simp only [Function.comp_def]
    rw [Finset.sum_map_toList]
    have e1 : ∀ α ∈ S, coeff α * D1220.B3.TwCyl.eval b n c (toB3 (C α) n c τ ρ) m =
        coeff α * (if (m / b ^ (n - c) = τ ∧ m % b ^ c = ρ) then (C α).g b m else 0) := by
      intro α hα
      simp only [S, mem_filter, mem_univ, true_and] at hα
      rw [eval_toB3 (C α) hb h2c hm hτ hρ hα.1]
    rw [sum_congr rfl e1]
    by_cases hcell : (m / b ^ (n - c) = τ ∧ m % b ^ c = ρ)
    · simp only [if_pos hcell]
      have hZc := (inZ_cellW_iff hb h2c hm hτ hρ).2 hcell
      have := hid m hm
      rw [if_pos hZc] at this
      rw [this]
      refine sum_subset (subset_univ _) fun α _ hα => ?_
      rw [hdrop α hα m hm hcell, mul_zero]
    · simp only [if_neg hcell, mul_zero, sum_const_zero]

/-! ## Gluing the cells -/

lemma termEval_flatMap {α : Type*} (b n c m : ℕ) (L : List α) (g : α → List (ℂ × B3Cyl)) :
    D1220.B3.termEval b n c (L.flatMap g) m = (L.map fun a => D1220.B3.termEval b n c (g a) m).sum := by
  induction L with
  | nil => simp [D1220.B3.termEval]
  | cons a L ih =>
    rw [List.flatMap_cons, List.map_cons, List.sum_cons, ← ih]
    simp [D1220.B3.termEval, List.map_append, List.sum_append]

lemma mass_flatMap {α : Type*} (q : ℂ × B3Cyl → Bool) (L : List α) (g : α → List (ℂ × B3Cyl)) :
    (((L.flatMap g).filter q).map (fun p => ‖p.1‖)).sum =
      (L.map fun a => (((g a).filter q).map (fun p => ‖p.1‖)).sum).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.flatMap_cons, List.map_cons, List.sum_cons, ← ih, List.filter_append,
      List.map_append, List.sum_append]

lemma list_range_sum {M : Type*} [AddCommMonoid M] (N : ℕ) (f : ℕ → M) :
    ((List.range N).map f).sum = ∑ i ∈ range N, f i := by
  induction N with
  | zero => simp
  | succ N ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp

/-- **Gluing the cells**: per-cell lists (each on its own cell, mass `≤ Bd`, reproducing `T` on
the cell) combine to one list in the (b3) `TermWF` shape reproducing `T` on `[0, b^n)`. -/
theorem assemble_cells {b r n c : ℕ} {K Bd : ℝ} {Tf : ℕ → ℂ} (hb : 0 < b) (hcn : c ≤ n) (hBd : 0 ≤ Bd)
    (H : ∀ τ < b ^ c, ∀ ρ < b ^ c, ∃ Lc : List (ℂ × B3Cyl),
      (∀ p ∈ Lc, p.2.top = τ ∧ p.2.rz = ρ ∧ p.2.WF b r n c K) ∧
      (Lc.map (fun p => ‖p.1‖)).sum ≤ Bd ∧
      ∀ m < b ^ n, D1220.B3.termEval b n c Lc m =
        if (m / b ^ (n - c) = τ ∧ m % b ^ c = ρ) then Tf m else 0) :
    ∃ T : List (ℂ × B3Cyl), (∀ p ∈ T, p.2.WF b r n c K) ∧
      (∀ τ ρ : ℕ, ((T.filter (fun p => decide (p.2.top = τ ∧ p.2.rz = ρ))).map
        (fun p => ‖p.1‖)).sum ≤ Bd) ∧
      ∀ m < b ^ n, D1220.B3.termEval b n c T m = Tf m := by
  let Lf : ℕ → ℕ → List (ℂ × B3Cyl) := fun τ ρ =>
    if h : τ < b ^ c ∧ ρ < b ^ c then Classical.choose (H τ h.1 ρ h.2) else []
  have hLf : ∀ τ ρ, (∀ p ∈ Lf τ ρ, p.2.top = τ ∧ p.2.rz = ρ ∧ p.2.WF b r n c K) ∧
      ((Lf τ ρ).map (fun p => ‖p.1‖)).sum ≤ Bd ∧
      (τ < b ^ c → ρ < b ^ c → ∀ m < b ^ n, D1220.B3.termEval b n c (Lf τ ρ) m =
        if (m / b ^ (n - c) = τ ∧ m % b ^ c = ρ) then Tf m else 0) := by
    intro τ ρ
    by_cases h : τ < b ^ c ∧ ρ < b ^ c
    · have hs := Classical.choose_spec (H τ h.1 ρ h.2)
      simp only [Lf, dif_pos h]
      exact ⟨hs.1, hs.2.1, fun _ _ => hs.2.2⟩
    · simp only [Lf, dif_neg h]
      exact ⟨by simp, by simpa using hBd, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  refine ⟨(List.range (b ^ c)).flatMap (fun τ => (List.range (b ^ c)).flatMap (fun ρ => Lf τ ρ)),
    ?_, ?_, ?_⟩
  · intro p hp
    simp only [List.mem_flatMap] at hp
    obtain ⟨τ, _, ρ, _, hp⟩ := hp
    exact ((hLf τ ρ).1 p hp).2.2
  · intro τ' ρ'
    rw [mass_flatMap]
    simp only [mass_flatMap]
    rw [list_range_sum]
    simp only [list_range_sum]
    have hcell : ∀ τ ρ, (((Lf τ ρ).filter (fun p => decide (p.2.top = τ' ∧ p.2.rz = ρ'))).map
        (fun p => ‖p.1‖)).sum = if (τ = τ' ∧ ρ = ρ') then ((Lf τ ρ).map (fun p => ‖p.1‖)).sum
          else 0 := by
      intro τ ρ
      split_ifs with he
      · congr 2
        refine List.filter_eq_self.2 fun p hp => ?_
        obtain ⟨h1, h2, _⟩ := (hLf τ ρ).1 p hp
        simp [h1, h2, he.1, he.2]
      · rw [List.filter_eq_nil_iff.2]
        · simp
        · intro p hp
          obtain ⟨h1, h2, _⟩ := (hLf τ ρ).1 p hp
          simp only [decide_eq_true_eq, not_and]
          intro e1 e2; exact he ⟨h1 ▸ e1, h2 ▸ e2⟩
    simp only [hcell]
    calc ∑ τ ∈ range (b ^ c), ∑ ρ ∈ range (b ^ c),
          (if (τ = τ' ∧ ρ = ρ') then ((Lf τ ρ).map (fun p => ‖p.1‖)).sum else 0)
        ≤ ∑ τ ∈ range (b ^ c), ∑ ρ ∈ range (b ^ c), (if (τ = τ' ∧ ρ = ρ') then Bd else 0) := by
          gcongr with τ _ ρ _
          split_ifs
          · exact (hLf τ ρ).2.1
          · exact le_rfl
      _ ≤ Bd := by
          simp only [ite_and]
          have hin : ∀ τ, (∑ ρ ∈ range (b ^ c), (if τ = τ' then (if ρ = ρ' then Bd else 0) else 0))
              = if τ = τ' then (if ρ' ∈ range (b ^ c) then Bd else 0) else 0 := by
            intro τ; by_cases hτ : τ = τ' <;> simp [hτ, sum_ite_eq']
          simp only [hin, sum_ite_eq']
          split_ifs <;> simp [hBd]
  · intro m hm
    rw [termEval_flatMap]
    simp only [termEval_flatMap]
    rw [list_range_sum]
    simp only [list_range_sum]
    have hτ : m / b ^ (n - c) < b ^ c := div_lt_of_lt_pow hcn hm
    have hρ : m % b ^ c < b ^ c := Nat.mod_lt _ (pow_pos hb c)
    rw [sum_eq_single (m / b ^ (n - c))]
    · rw [sum_eq_single (m % b ^ c)]
      · rw [(hLf _ _).2.2 hτ hρ m hm, if_pos ⟨rfl, rfl⟩]
      · intro ρ hρ' hne
        rw [(hLf _ _).2.2 hτ (mem_range.1 hρ') m hm, if_neg (fun H => hne H.2.symm)]
      · intro h; exact absurd (mem_range.2 hρ) h
    · intro τ hτ' hne
      refine sum_eq_zero fun ρ hρ' => ?_
      rw [(hLf _ _).2.2 (mem_range.1 hτ') (mem_range.1 hρ') m hm, if_neg (fun H => hne H.1.symm)]
    · intro h; exact absurd (mem_range.2 hτ) h

/-! ## The trivial decomposition into point cylinders (bounded `n`) -/

/-- The point cylinder of `m`: top cell of `m`, all interior digits prescribed, no runs. -/
def ptCyl (b n c m : ℕ) : B3Cyl where
  top := m / b ^ (n - c)
  rz := m % b ^ c
  r0 := 1
  pres := Ico c (n - c)
  pval := fun i => SpecB1B5.digitBase b i m
  runs := []

lemma eval_ptCyl {b n c m m' : ℕ} (hcn : c ≤ n) (hm : m < b ^ n) (hm' : m' < b ^ n) :
    D1220.B3.TwCyl.eval b n c (ptCyl b n c m) m' = if m' = m then 1 else 0 := by
  unfold D1220.B3.TwCyl.eval
  simp only [ptCyl, List.map_nil, List.prod_nil]
  by_cases he : m' = m
  · subst he; rw [if_pos rfl]; exact if_pos ⟨rfl, rfl, fun _ _ => rfl⟩
  · rw [if_neg he]
    refine if_neg fun H => he (eq_of_dig_eq hm' hm fun s hs => ?_)
    obtain ⟨h1, h2, h3⟩ := H
    by_cases hsc : s < c
    · rw [← dig_mod_of_lt hsc, h2, dig_mod_of_lt hsc]
    · by_cases hs2 : s < n - c
      · exact h3 s (mem_Ico.2 ⟨by omega, hs2⟩)
      · have e : s = (n - c) + (s - (n - c)) := by omega
        rw [e, ← DigitSums.H1.StructDecomp.dig_div_pow, h1, DigitSums.H1.StructDecomp.dig_div_pow]

lemma card_top_le (b n c τ : ℕ) (hb : 0 < b) :
    ((range (b ^ n)).filter (fun m => m / b ^ (n - c) = τ)).card ≤ b ^ (n - c) := by
  have := Finset.card_le_card_of_injOn (fun m => m % b ^ (n - c))
    (s := (range (b ^ n)).filter (fun m => m / b ^ (n - c) = τ)) (t := range (b ^ (n - c)))
    (fun m _ => by simp only [coe_range, Set.mem_Iio]; exact Nat.mod_lt _ (pow_pos hb _))
    (by
      intro x hx y hy hxy
      simp only [coe_filter, Set.mem_setOf_eq] at hx hy
      simp only at hxy
      rw [← Nat.div_add_mod x (b ^ (n - c)), ← Nat.div_add_mod y (b ^ (n - c)), hx.2, hy.2, hxy])
  simpa using this

/-- **Trivial decomposition** (used for bounded `n`): every `1`-bounded `F` on `[0, b^n)` is a
combination of point cylinders, each well formed when `n - 1 ≤ K` and `c ≥ 1`, with per-cell
mass `≤ b^{n-c}`. -/
theorem point_decomp {b r n c : ℕ} {K : ℝ} (F : ℕ → ℂ) (hb : 0 < b) (hc1 : 1 ≤ c) (hcn : c ≤ n)
    (hF : ∀ m, ‖F m‖ ≤ 1) (hK : ((n - 1 : ℕ) : ℝ) ≤ K) :
    ∃ T : List (ℂ × B3Cyl), (∀ p ∈ T, p.2.WF b r n c K) ∧
      (∀ τ ρ : ℕ, ((T.filter (fun p => decide (p.2.top = τ ∧ p.2.rz = ρ))).map
        (fun p => ‖p.1‖)).sum ≤ (b : ℝ) ^ (n - c)) ∧
      ∀ m < b ^ n, D1220.B3.termEval b n c T m = F m := by
  refine ⟨(range (b ^ n)).toList.map (fun m => (F m, ptCyl b n c m)), ?_, ?_, ?_⟩
  · intro p hp
    simp only [List.mem_map, mem_toList, mem_range] at hp
    obtain ⟨m, hm, rfl⟩ := hp
    have hK0 : (0 : ℝ) ≤ K := le_trans (Nat.cast_nonneg _) hK
    refine ⟨div_lt_of_lt_pow hcn hm, Nat.mod_lt _ (pow_pos hb c), le_rfl, Nat.coprime_one_left b,
      fun p hp hpd => absurd (Nat.le_of_dvd one_pos hpd) (not_le.2 hp.one_lt), ?_, ?_, ?_, ?_⟩
    · intro i hi; simp only [ptCyl, mem_Ico] at hi; exact hi
    · simp only [ptCyl, Nat.card_Ico]
      refine le_trans ?_ hK
      exact_mod_cast (by omega : n - c - c ≤ n - 1)
    · simpa [ptCyl] using hK0
    · intro x hx; simp [ptCyl] at hx
  · intro τ ρ
    rw [sum_map_filter_ite, List.map_map]
    simp only [Function.comp_def]
    rw [Finset.sum_map_toList]
    calc ∑ m ∈ range (b ^ n), (if decide ((ptCyl b n c m).top = τ ∧ (ptCyl b n c m).rz = ρ)
            then ‖F m‖ else 0)
        ≤ ∑ m ∈ range (b ^ n), (if m / b ^ (n - c) = τ then (1 : ℝ) else 0) := by
          gcongr with m _
          simp only [ptCyl]
          split_ifs with h1 h2
          · exact hF m
          · exact absurd (of_decide_eq_true h1).1 h2
          · exact zero_le_one
          · exact le_rfl
      _ = (((range (b ^ n)).filter (fun m => m / b ^ (n - c) = τ)).card : ℝ) := by
          rw [← sum_filter]; simp
      _ ≤ (b : ℝ) ^ (n - c) := by exact_mod_cast card_top_le b n c τ hb
  · intro m hm
    unfold D1220.B3.termEval
    rw [List.map_map]
    simp only [Function.comp_def]
    rw [Finset.sum_map_toList]
    rw [sum_congr rfl fun m' hm' => by rw [eval_ptCyl hcn (mem_range.1 hm') hm]]
    simp only [mul_ite, mul_one, mul_zero]
    rw [sum_ite_eq, if_pos (mem_range.2 hm)]

end D1220.SD
