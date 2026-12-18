import Mathlib
import DigitSums.H1.RedMPBCb

/-!
# `prop:both`, B-17: B-11 on the samples, and the split of the mode sums

`b11_apply`: `b11_B3_avg` for the samples of `b678_units` (`V₀`, `c_V = 5/2`, `ψ ≡ 1`,
`q₁ = gp`, `q₂ = gv`, `β₁ = u_k b_{gp}`, `β₂ = w_k b_{gv}`, `s = gpv/B`, `a = α gpv`,
`Z₀ = N₀ = W₀`). `side_generic`: a weighted square sum of mode sums over the samples is
dominated by the uniform class sums (B-6 transfer).
-/

open Finset
open scoped BigOperators ComplexConjugate

noncomputable section

namespace DigitSums.H1.RedM

namespace B17C

open B17 B16

/-- The modulus `max (gk) 1` (`= gk` for `k ≥ 1`). -/
def qk1 (g k : ℕ) : ℕ := max (g * k) 1

instance qk1_neZero (g k : ℕ) : NeZero (qk1 g k) := ⟨by unfold qk1; omega⟩

lemma qk1_eq (g k : ℕ) (hg : 0 < g) (hk : 0 < k) : qk1 g k = g * k :=
  max_eq_left (Nat.mul_pos hg hk)

/-- The window `[-W₀, W₀]² × [-J₀, J₀]` of `(z, n, j)`. -/
def T0 (W0 J0 : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  Icc (-(W0 : ℤ)) W0 ×ˢ Icc (-(W0 : ℤ)) W0 ×ˢ Icc (-(J0 : ℤ)) J0

/-- `s = gpv/B`. -/
def sW (g : ℕ) (B : ℝ) (ω : ShiftIdx) : ℝ := ((g * ω.1.1 * ω.1.2 : ℕ) : ℝ) / B

/-- `|S_X(z, n, j)|` for the sample `ω`, `t = (z, n, j)`. -/
def FXf (g : ℕ) (Xn : Finset ℕ) (α : ℝ) (b : ℕ → ℕ) (u0 : ℕ → ℕ → ℤ) (ω : ShiftIdx)
    (t : ℤ × ℤ × ℤ) : ℝ :=
  ‖SXg (qk1 g ω.1.1) (unitsZ Xn (g * ω.1.1)) (b11cX (fun _ => (1 : ℝ)) α (ω.1.1 : ℤ) t.2.1)
    ((shiftU u0 ω * (b (g * ω.1.1) : ℤ) : ℤ) : ZMod (qk1 g ω.1.1)) t.1 t.2.2‖

/-- `|S_Y(z, n, j)|` for the sample `ω`, `t = (z, n, j)`. -/
def FYf (g : ℕ) (Xn : Finset ℕ) (α : ℝ) (b : ℕ → ℕ) (w0 : ℕ → ℕ → ℤ) (ω : ShiftIdx)
    (t : ℤ × ℤ × ℤ) : ℝ :=
  ‖SXg (qk1 g ω.1.2) (unitsZ Xn (g * ω.1.2)) (b11cY (fun _ => (1 : ℝ)) α (ω.1.2 : ℤ) t.1)
    ((shiftW w0 ω * (b (g * ω.1.2) : ℤ) : ℤ) : ZMod (qk1 g ω.1.2)) t.2.1 t.2.2‖

lemma card_unitsZ_le (Xn : Finset ℕ) (q : ℕ) : (unitsZ Xn q).card ≤ Xn.card :=
  card_image_le.trans (card_filter_le _ _)

/-- **B-11 on the samples.** -/
theorem b11_apply (J : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : ℕ) (P : ℝ) (PV : Finset (ℕ × ℕ))
    (u0 w0 : ℕ → ℕ → ℤ) (Xn : Finset ℕ) (B α : ℝ) (b : ℕ → ℕ) (W0 J0 : ℕ),
    0 < g → 0 < B → 0 < P → (∀ pv ∈ PV, P < pv.1 ∧ P < pv.2) →
    (∀ pv ∈ PV, 10 < ((g * pv.1 * pv.2 : ℕ) : ℝ) / B) → ⌊5 * B / P⌋₊ ≤ W0 →
    (∀ pv ∈ PV, 2 * W0 < g * pv.1 ∧ 2 * W0 < g * pv.2) → 1 ≤ J0 →
    ∑ ω ∈ shiftSamples g PV u0 w0, shiftWeight g P u0 w0 ω *
        ∑ x ∈ unitsZ Xn (g * ω.1.1), ∑ x' ∈ unitsZ Xn (g * ω.1.1),
          ‖b8T (unitsZ Xn (g * ω.1.2)) (fun _ => (1 : ℝ)) (kerB8 V0 B α b g u0 w0 ω) x x'‖ ^ 2
      ≤ ∑ i ∈ (shiftSamples g PV u0 w0).sigma (fun _ => T0 W0 J0),
          shiftWeight g P u0 w0 i.1 * (C / sW g B i.1) *
            |FXf g Xn α b u0 i.1 i.2| * |FYf g Xn α b w0 i.1 i.2|
        + C / (J0 : ℝ) ^ J * ∑ ω ∈ shiftSamples g PV u0 w0, shiftWeight g P u0 w0 ω *
            (sW g B ω ^ (J + 1) * (((Xn.card : ℝ)) ^ 2 * ((Xn.card : ℝ)) ^ 2)) := by
  obtain ⟨C, hC0, hC⟩ := b11_B3_avg V0 V0_contDiff (5 / 2) (by norm_num) V0_zero_of_abs J
  refine ⟨C, hC0, ?_⟩
  intro g P PV u0 w0 Xn B α b W0 J0 hg hB hP hPV hs10 hW0 hWq hJ0
  set Ω := shiftSamples g PV u0 w0 with hΩ
  have hmem : ∀ ω ∈ Ω, ω.1 ∈ PV := fun ω hω => (Finset.mem_sigma.1 hω).1
  have hpos : ∀ ω ∈ Ω, 0 < ω.1.1 ∧ 0 < ω.1.2 := by
    intro ω hω
    obtain ⟨h1, h2⟩ := hPV _ (hmem ω hω)
    constructor
    · have : (0 : ℝ) < ω.1.1 := hP.trans h1
      exact_mod_cast this
    · have : (0 : ℝ) < ω.1.2 := hP.trans h2
      exact_mod_cast this
  have hw : ∀ ω ∈ Ω, 0 ≤ shiftWeight g P u0 w0 ω := fun ω _ => by
    unfold shiftWeight; positivity
  have h := hC Ω (shiftWeight g P u0 w0) hw (fun ω => qk1 g ω.1.1) (fun ω => qk1 g ω.1.2)
    (fun ω => shiftU u0 ω * (b (g * ω.1.1) : ℤ)) (fun ω => shiftW w0 ω * (b (g * ω.1.2) : ℤ))
    (fun ω => (ω.1.1 : ℤ)) (fun ω => (ω.1.2 : ℤ)) α
    (fun ω => α * ((g * ω.1.1 * ω.1.2 : ℕ) : ℝ)) (sW g B)
    (fun ω hω => by have := hs10 _ (hmem ω hω); unfold sW; linarith)
    (fun ω hω => by have := hs10 _ (hmem ω hω); unfold sW; linarith)
    (fun ω hω => by
      simp only [qk1_eq g _ hg (hpos ω hω).1]; push_cast; ring)
    (fun ω hω => by
      simp only [qk1_eq g _ hg (hpos ω hω).2]; push_cast; ring)
    (fun _ => W0) (fun _ => W0) J0
    (fun ω hω => by
      simp only [qk1_eq g _ hg (hpos ω hω).1]
      refine le_trans (Nat.floor_le_floor ?_) hW0
      have hv := (hPV _ (hmem ω hω)).2
      have hp0 : (0 : ℝ) < ω.1.1 := by exact_mod_cast (hpos ω hω).1
      have hv0 : (0 : ℝ) < ω.1.2 := by exact_mod_cast (hpos ω hω).2
      have hg0 : (0 : ℝ) < g := by exact_mod_cast hg
      unfold sW
      rw [show 2 * (5 / 2 : ℝ) * ((g * ω.1.1 : ℕ) : ℝ) / (((g * ω.1.1 * ω.1.2 : ℕ) : ℝ) / B)
          = 5 * B / ω.1.2 by push_cast; field_simp]
      exact div_le_div_of_nonneg_left (by positivity) hP hv.le)
    (fun ω hω => by simp only [qk1_eq g _ hg (hpos ω hω).1]; exact (hWq _ (hmem ω hω)).1)
    (fun ω hω => by
      simp only [qk1_eq g _ hg (hpos ω hω).2]
      refine le_trans (Nat.floor_le_floor ?_) hW0
      have hp := (hPV _ (hmem ω hω)).1
      have hp0 : (0 : ℝ) < ω.1.1 := by exact_mod_cast (hpos ω hω).1
      have hv0 : (0 : ℝ) < ω.1.2 := by exact_mod_cast (hpos ω hω).2
      have hg0 : (0 : ℝ) < g := by exact_mod_cast hg
      unfold sW
      rw [show 2 * (5 / 2 : ℝ) * ((g * ω.1.2 : ℕ) : ℝ) / (((g * ω.1.1 * ω.1.2 : ℕ) : ℝ) / B)
          = 5 * B / ω.1.1 by push_cast; field_simp]
      exact div_le_div_of_nonneg_left (by positivity) hP hp.le)
    (fun ω hω => by simp only [qk1_eq g _ hg (hpos ω hω).2]; exact (hWq _ (hmem ω hω)).2)
    hJ0 (fun ω => unitsZ Xn (g * ω.1.1)) (fun ω => unitsZ Xn (g * ω.1.2))
    (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ)) (fun _ => ⟨zero_le_one, le_rfl⟩)
    (fun _ => ⟨zero_le_one, le_rfl⟩)
  -- the left sides agree
  have hL : ∑ ω ∈ Ω, shiftWeight g P u0 w0 ω *
        ∑ x ∈ unitsZ Xn (g * ω.1.1), ∑ x' ∈ unitsZ Xn (g * ω.1.1),
          ‖b8T (unitsZ Xn (g * ω.1.2)) (fun _ => (1 : ℝ)) (kerB8 V0 B α b g u0 w0 ω) x x'‖ ^ 2
      = ∑ ω ∈ Ω, shiftWeight g P u0 w0 ω *
        ∑ x ∈ unitsZ Xn (g * ω.1.1), ∑ x' ∈ unitsZ Xn (g * ω.1.1), (1 : ℝ) * 1 *
          ‖b8T (unitsZ Xn (g * ω.1.2)) (fun _ => (1 : ℝ)) (fun x y => b8K V0 (sW g B ω)
            (α * ((g * ω.1.1 * ω.1.2 : ℕ) : ℝ))
            (b8xVal (qk1 g ω.1.1) (shiftU u0 ω * (b (g * ω.1.1) : ℤ)) x)
            (b8xVal (qk1 g ω.1.2) (shiftW w0 ω * (b (g * ω.1.2) : ℤ)) y) x y) x x'‖ ^ 2 := by
    refine sum_congr rfl fun ω hω => ?_
    rw [qk1_eq g _ hg (hpos ω hω).1, qk1_eq g _ hg (hpos ω hω).2]
    simp only [one_mul]
    rfl
  rw [hL]
  refine h.trans (add_le_add (le_of_eq rfl) ?_)
  have hJ0' : (0 : ℝ) ≤ C / (J0 : ℝ) ^ J := by positivity
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun ω hω => ?_) hJ0'
  refine mul_le_mul_of_nonneg_left ?_ (hw ω hω)
  have hs0 : 0 ≤ sW g B ω := by unfold sW; positivity
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hs0 _)
  have c1 : ((unitsZ Xn (g * ω.1.1)).card : ℝ) ≤ Xn.card := by
    exact_mod_cast card_unitsZ_le Xn _
  have c2 : ((unitsZ Xn (g * ω.1.2)).card : ℝ) ≤ Xn.card := by
    exact_mod_cast card_unitsZ_le Xn _
  gcongr

/-- **The B-6 transfer for a weighted square sum of mode sums over the samples.** -/
theorem side_generic (Ω : Finset ShiftIdx) (w : ShiftIdx → ℝ) (hw : ∀ ω ∈ Ω, 0 ≤ w ω)
    (key : ShiftIdx → ℕ) (Ks : Finset ℕ) (hkey : ∀ ω ∈ Ω, key ω ∈ Ks) (qk : ℕ → ℕ)
    [∀ k, NeZero (qk k)] (βZ : ShiftIdx → ℤ) (s : ShiftIdx → ℝ) (L C Cmd Q : ℝ) (hL : 0 < L)
    (hC : 0 ≤ C) (hs : ∀ ω ∈ Ω, L ≤ s ω) (hQ : 0 < Q) (hqQ : ∀ k ∈ Ks, Q ≤ qk k)
    (hCmd : 0 ≤ Cmd)
    (hmd : ∀ k ∈ Ks, ∀ F : ZMod (qk k) → ℝ, (∀ r, 0 ≤ F r) →
      ∑ ω ∈ Ω.filter (fun ω => key ω = k), w ω * F (βZ ω) ≤ Cmd / qk k * ∑ r, F r)
    (Gk : ℕ → Finset ℕ)
    (hG : ∀ ω ∈ Ω, Nat.gcd ((βZ ω : ZMod (qk (key ω)))).val (qk (key ω)) ∈ Gk (key ω))
    (T : Finset (ℤ × ℤ × ℤ)) (F : (k : ℕ) → ZMod (qk k) → (ℤ × ℤ × ℤ) → ℝ) (Btot : ℝ)
    (hB : ∑ k ∈ Ks, ∑ r ∈ univ.filter (fun r : ZMod (qk k) => Nat.gcd r.val (qk k) ∈ Gk k),
        ∑ t ∈ T, F k r t ^ 2 ≤ Btot) :
    ∑ i ∈ Ω.sigma (fun _ => T), w i.1 * (C / s i.1) * F (key i.1) (βZ i.1) i.2 ^ 2
      ≤ C / L * (Cmd / Q) * Btot := by
  classical
  rw [sum_sigma]
  have h1 : ∀ ω ∈ Ω, ∑ t ∈ T, w ω * (C / s ω) * F (key ω) (βZ ω) t ^ 2
      = w ω * (C / s ω) * (fun k r => ∑ t ∈ T, F k r t ^ 2) (key ω) (βZ ω) := by
    intro ω _; rw [mul_sum]
  rw [sum_congr rfl h1]
  have h2 := side_md Ω w hw key Ks hkey qk βZ s L C Cmd Q hL hC hs hQ hqQ hCmd hmd
    (fun k => univ.filter (fun r : ZMod (qk k) => Nat.gcd r.val (qk k) ∈ Gk k))
    (fun ω hω => mem_filter.2 ⟨mem_univ _, hG ω hω⟩)
    (fun k r => ∑ t ∈ T, F k r t ^ 2) (fun k r => sum_nonneg fun _ _ => sq_nonneg _)
  refine h2.trans ?_
  have hc : 0 ≤ C / L * (Cmd / Q) := by positivity
  exact mul_le_mul_of_nonneg_left hB hc

/-! ### The split of the mode sums: `j ≠ 0`, and the four loci of `j = 0` -/

/-- The nonzero part of `[-W, W]`. -/
def nz (W : ℕ) : Finset ℤ := (Icc (-(W : ℤ)) W).filter (fun z => z ≠ 0)

lemma card_nz (W : ℕ) : ((nz W).card : ℝ) ≤ 2 * W := by
  unfold nz
  rw [filter_ne' (Icc (-(W : ℤ)) W) 0, card_erase_of_mem (by simp), Int.card_Icc]
  have : ((W : ℤ) + 1 - -(W : ℤ)).toNat = 2 * W + 1 := by omega
  rw [this]
  push_cast
  simp

lemma mem_nz {W : ℕ} {z : ℤ} : z ∈ nz W ↔ z ≠ 0 ∧ |z| ≤ W := by
  unfold nz
  rw [mem_filter, mem_Icc, abs_le]
  tauto

lemma sum_sigma_filter' (Ω : Finset ShiftIdx) (T : Finset (ℤ × ℤ × ℤ)) (p : ℤ × ℤ × ℤ → Prop)
    [DecidablePred p] (f : ShiftIdx → ℤ × ℤ × ℤ → ℝ) :
    ∑ i ∈ (Ω.sigma fun _ => T).filter (fun i => p i.2), f i.1 i.2
      = ∑ i ∈ Ω.sigma (fun _ => T.filter p), f i.1 i.2 := by
  rw [sum_filter, sum_sigma, sum_sigma]
  refine sum_congr rfl fun ω _ => ?_
  rw [sum_filter]

lemma sum_sigma_const (Ω : Finset ShiftIdx) (T : Finset (ℤ × ℤ × ℤ)) (f : ShiftIdx → ℝ) :
    ∑ i ∈ Ω.sigma (fun _ => T), f i.1 = T.card * ∑ ω ∈ Ω, f ω := by
  rw [sum_sigma, mul_sum]
  refine sum_congr rfl fun ω _ => ?_
  simp [sum_const, nsmul_eq_mul]

lemma le_sqrt_mul_sqrt {x a b : ℝ} (hx : 0 ≤ x) (h : x ^ 2 ≤ a * b) (ha : 0 ≤ a) :
    x ≤ Real.sqrt a * Real.sqrt b := by
  rw [← Real.sqrt_mul ha]
  exact Real.le_sqrt_of_sq_le h

/-- **The split.** `w'` is the sample weight `w (C/s)`. -/
theorem main_split (Ω : Finset ShiftIdx) (w' : ShiftIdx → ℝ) (hw' : ∀ ω ∈ Ω, 0 ≤ w' ω)
    (W0 J0 : ℕ) (FX FY : ShiftIdx → ℤ × ℤ × ℤ → ℝ) (BX BY : ℝ) (hBX0 : 0 ≤ BX) (hBY0 : 0 ≤ BY)
    (hBX : ∀ ω ∈ Ω, ∀ n : ℤ, |FX ω (0, n, 0)| ≤ BX)
    (hBY : ∀ ω ∈ Ω, ∀ z : ℤ, |FY ω (z, 0, 0)| ≤ BY) :
    ∑ i ∈ Ω.sigma (fun _ => T0 W0 J0), w' i.1 * |FX i.1 i.2| * |FY i.1 i.2|
      ≤ Real.sqrt (∑ i ∈ Ω.sigma (fun _ => Icc (-(W0 : ℤ)) W0 ×ˢ Icc (-(W0 : ℤ)) W0 ×ˢ nz J0),
            w' i.1 * FX i.1 i.2 ^ 2) *
          Real.sqrt (∑ i ∈ Ω.sigma (fun _ => Icc (-(W0 : ℤ)) W0 ×ˢ Icc (-(W0 : ℤ)) W0 ×ˢ nz J0),
            w' i.1 * FY i.1 i.2 ^ 2)
        + BX * BY * ∑ ω ∈ Ω, w' ω
        + BX * Real.sqrt (2 * W0 * ∑ ω ∈ Ω, w' ω) *
            Real.sqrt (∑ i ∈ Ω.sigma (fun _ => ({0} : Finset ℤ) ×ˢ nz W0 ×ˢ ({0} : Finset ℤ)),
              w' i.1 * FY i.1 i.2 ^ 2)
        + BY * Real.sqrt (2 * W0 * ∑ ω ∈ Ω, w' ω) *
            Real.sqrt (∑ i ∈ Ω.sigma (fun _ => nz W0 ×ˢ ({0} : Finset ℤ) ×ˢ ({0} : Finset ℤ)),
              w' i.1 * FX i.1 i.2 ^ 2)
        + Real.sqrt (∑ i ∈ Ω.sigma (fun _ => nz W0 ×ˢ nz W0 ×ˢ ({0} : Finset ℤ)),
              w' i.1 * FX i.1 i.2 ^ 2) *
          Real.sqrt (∑ i ∈ Ω.sigma (fun _ => nz W0 ×ˢ nz W0 ×ˢ ({0} : Finset ℤ)),
              w' i.1 * FY i.1 i.2 ^ 2) := by
  classical
  set I := Ω.sigma (fun _ => T0 W0 J0) with hI
  have hwI : ∀ i ∈ I, 0 ≤ w' i.1 := fun i hi => hw' _ (mem_sigma.1 hi).1
  -- split by `j`
  have hsplit := sum_filter_add_sum_filter_not I (fun i => i.2.2.2 ≠ 0)
    (fun i => w' i.1 * |FX i.1 i.2| * |FY i.1 i.2|)
  rw [← hsplit]
  have eJ : (T0 W0 J0).filter (fun t => t.2.2 ≠ 0)
      = Icc (-(W0 : ℤ)) W0 ×ˢ Icc (-(W0 : ℤ)) W0 ×ˢ nz J0 := by
    ext ⟨z, n, j⟩; simp [T0, nz, mem_filter, mem_product]; omega
  have eZ : (T0 W0 J0).filter (fun t => ¬ t.2.2 ≠ 0)
      = Icc (-(W0 : ℤ)) W0 ×ˢ Icc (-(W0 : ℤ)) W0 ×ˢ ({0} : Finset ℤ) := by
    ext ⟨z, n, j⟩; simp [T0, mem_filter, mem_product]; omega
  rw [hI, sum_sigma_filter' Ω (T0 W0 J0) (fun t => t.2.2 ≠ 0)
      (fun ω t => w' ω * |FX ω t| * |FY ω t|),
    sum_sigma_filter' Ω (T0 W0 J0) (fun t => ¬ t.2.2 ≠ 0)
      (fun ω t => w' ω * |FX ω t| * |FY ω t|), eJ, eZ]
  -- `j ≠ 0`: Cauchy
  set IJ := Ω.sigma (fun _ => Icc (-(W0 : ℤ)) W0 ×ˢ Icc (-(W0 : ℤ)) W0 ×ˢ nz J0) with hIJ
  have hwJ : ∀ i ∈ IJ, 0 ≤ w' i.1 := fun i hi => hw' _ (mem_sigma.1 hi).1
  have hJ := b3_cauchy IJ (fun i => w' i.1) (fun i => FX i.1 i.2) (fun i => FY i.1 i.2) hwJ
  have hJ' : ∑ i ∈ IJ, w' i.1 * |FX i.1 i.2| * |FY i.1 i.2|
      ≤ Real.sqrt (∑ i ∈ IJ, w' i.1 * FX i.1 i.2 ^ 2) *
          Real.sqrt (∑ i ∈ IJ, w' i.1 * FY i.1 i.2 ^ 2) :=
    le_sqrt_mul_sqrt (sum_nonneg fun i hi => mul_nonneg (mul_nonneg (hwJ i hi) (abs_nonneg _))
      (abs_nonneg _)) hJ (sum_nonneg fun i hi => mul_nonneg (hwJ i hi) (sq_nonneg _))
  -- `j = 0`: four loci
  set IZ := Ω.sigma (fun _ => Icc (-(W0 : ℤ)) W0 ×ˢ Icc (-(W0 : ℤ)) W0 ×ˢ ({0} : Finset ℤ))
    with hIZ
  have hwZ : ∀ i ∈ IZ, 0 ≤ w' i.1 := fun i hi => hw' _ (mem_sigma.1 hi).1
  have hfl := four_loci IZ (fun i => w' i.1) (fun i => FX i.1 i.2) (fun i => FY i.1 i.2) hwZ
    (fun i => i.2.1) (fun i => i.2.2.1) BX BY
    (fun i hi hz => by
      obtain ⟨ω, z, n, j⟩ := i
      rw [hIZ] at hi
      simp only [mem_sigma, mem_product, mem_singleton] at hi hz ⊢
      obtain ⟨hω, -, -, hj⟩ := hi
      subst hz; subst hj; exact hBX _ hω _)
    (fun i hi hn => by
      obtain ⟨ω, z, n, j⟩ := i
      rw [hIZ] at hi
      simp only [mem_sigma, mem_product, mem_singleton] at hi hn ⊢
      obtain ⟨hω, -, -, hj⟩ := hi
      subst hn; subst hj; exact hBY _ hω _)
  have e1 : IZ.filter (fun i => i.2.1 = 0 ∧ i.2.2.1 = 0)
      = Ω.sigma (fun _ => ({0} : Finset ℤ) ×ˢ ({0} : Finset ℤ) ×ˢ ({0} : Finset ℤ)) := by
    ext ⟨ω, z, n, j⟩; by_cases hω : ω ∈ Ω <;> simp [hIZ, hω, mem_sigma, mem_filter, mem_product] <;> omega
  have e2 : IZ.filter (fun i => i.2.1 = 0 ∧ i.2.2.1 ≠ 0)
      = Ω.sigma (fun _ => ({0} : Finset ℤ) ×ˢ nz W0 ×ˢ ({0} : Finset ℤ)) := by
    ext ⟨ω, z, n, j⟩; by_cases hω : ω ∈ Ω <;> simp [hIZ, hω, nz, mem_sigma, mem_filter, mem_product] <;> omega
  have e3 : IZ.filter (fun i => i.2.1 ≠ 0 ∧ i.2.2.1 = 0)
      = Ω.sigma (fun _ => nz W0 ×ˢ ({0} : Finset ℤ) ×ˢ ({0} : Finset ℤ)) := by
    ext ⟨ω, z, n, j⟩; by_cases hω : ω ∈ Ω <;> simp [hIZ, hω, nz, mem_sigma, mem_filter, mem_product] <;> omega
  have e4 : IZ.filter (fun i => i.2.1 ≠ 0 ∧ i.2.2.1 ≠ 0)
      = Ω.sigma (fun _ => nz W0 ×ˢ nz W0 ×ˢ ({0} : Finset ℤ)) := by
    ext ⟨ω, z, n, j⟩; by_cases hω : ω ∈ Ω <;> simp [hIZ, hω, nz, mem_sigma, mem_filter, mem_product] <;> omega
  rw [e1, e2, e3, e4] at hfl
  -- the three remaining pieces
  have m1 : ∑ i ∈ Ω.sigma (fun _ => ({0} : Finset ℤ) ×ˢ ({0} : Finset ℤ) ×ˢ ({0} : Finset ℤ)),
      w' i.1 = ∑ ω ∈ Ω, w' ω := by
    rw [sum_sigma_const]; simp
  have hM0 : 0 ≤ ∑ ω ∈ Ω, w' ω := sum_nonneg hw'
  have cauchy1 : ∀ (T : Finset (ℤ × ℤ × ℤ)) (F : ShiftIdx → ℤ × ℤ × ℤ → ℝ),
      (T.card : ℝ) ≤ 2 * W0 →
      ∑ i ∈ Ω.sigma (fun _ => T), w' i.1 * |F i.1 i.2|
        ≤ Real.sqrt (2 * W0 * ∑ ω ∈ Ω, w' ω) *
            Real.sqrt (∑ i ∈ Ω.sigma (fun _ => T), w' i.1 * F i.1 i.2 ^ 2) := by
    intro T F hT
    have hwT : ∀ i ∈ Ω.sigma (fun _ => T), 0 ≤ w' i.1 := fun i hi => hw' _ (mem_sigma.1 hi).1
    have hc := b3_cauchy (Ω.sigma (fun _ => T)) (fun i => w' i.1) (fun _ => 1)
      (fun i => F i.1 i.2) hwT
    simp only [abs_one, mul_one, one_pow] at hc
    have hmass : ∑ i ∈ Ω.sigma (fun _ => T), w' i.1 ≤ 2 * W0 * ∑ ω ∈ Ω, w' ω := by
      rw [sum_sigma_const]; exact mul_le_mul_of_nonneg_right hT hM0
    refine le_sqrt_mul_sqrt (sum_nonneg fun i hi => mul_nonneg (hwT i hi) (abs_nonneg _))
      (hc.trans ?_) (by positivity)
    exact mul_le_mul_of_nonneg_right hmass (sum_nonneg fun i hi => mul_nonneg (hwT i hi)
      (sq_nonneg _))
  have c2 := cauchy1 (({0} : Finset ℤ) ×ˢ nz W0 ×ˢ ({0} : Finset ℤ)) FY (by
    rw [card_product, card_product]; simp only [card_singleton, one_mul, mul_one]
    exact card_nz W0)
  have c3 := cauchy1 (nz W0 ×ˢ ({0} : Finset ℤ) ×ˢ ({0} : Finset ℤ)) FX (by
    rw [card_product, card_product]; simp only [card_singleton, one_mul, mul_one]
    exact card_nz W0)
  rw [m1] at hfl
  have hfl' := hfl.trans (add_le_add (add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left c2 hBX0)) (mul_le_mul_of_nonneg_left c3 hBY0)) le_rfl)
  have := add_le_add hJ' hfl'
  linarith

end B17C

end DigitSums.H1.RedM
