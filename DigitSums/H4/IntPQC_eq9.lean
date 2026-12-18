import Mathlib
import DigitSums.H4.IntPairQuadSkeleton
import DigitSums.H4.IntQC_eq9

/-!
# `claimPQ_eq9` (PR l.48 + "Quadratics" + INT eq. (9), pair case `d = 2`; Q8010b)

`claimPQ_eq9_of (h5 : claimPQ_eq5quad) (hst : claimPQ_stability) (hms : claimPQ_mass) :
claimPQ_eq9`.  Compiles; `sorry` only in ONE named sub-lemma, `claimPQ_eq9_mixed_harm`.

Port of `IntPC_eq9.lean` (pair, `d ≥ 3`) to the `d = 2` pair objects `Q2.*` (`μ = .05`,
`B = ⌊.03ν⌋`, endpoints `IntQ.C2.endpts`, `V0 = b^{C2.v0}`), with `IntQC_eq9`'s counting
(`eq9_card_endpts`, `eq9_num`, `eq9_mem_endpts`) for the `d = 2` numerics.

Structure.
* union over the tests and counting: `claimPQ_eq9_det`, `claimPQ_eq9_step`; assembly
  `claimPQ_eq9_of` (θ fixed before ℓ).
* Section 5 transfer for the pair (`claimPQ_eq9_transfer[_ct]`, from `claimPQ_stability`,
  `claimPQ_mass`); counting `claimPQ_eq9_count` (`H4.poly_arc_count` with `h = 1`: the slopes
  `(d/dx)P(k_i x)` are linear with top coefficient `2·lead·k_i²`; good pairs
  `claimPQ_eq9_count_good`; bad pairs `claimPQ_eq9_badpairs`: one label by
  `claimPQ_eq9_bad_single`/`rootmod`, both labels by `claimPQ_eq9_badpairs_both`).
* `claimPQ_eq9_badpairs_both` (PROVED here, open in the `d ≥ 3` template): for fixed `q, k₁`, two
  admissible `k₂, k₂'` satisfy `m ∣ k₂² - k₂'²` with `m ≥ b^w/|2 q lead k'|`
  (`claimPQ_eq9_S_sq`); the pairs `(y, y') ∈ [K,2K)²` with `m ∣ y² - y'²` number
  `≤ 3K + 8τ(m)(K²/m + K)` (`claimPQ_eq9_npair`, gcd sums); Cauchy–Schwarz and `H4.tau_bound`.
* base estimate `claimPQ_eq9_base` ⇒ the four distinguished-corner tests (`claimPQ_eq9_easy`):
  `claimPQ_eq9_bnd_T2`, `_T3same`, `_T3lab` (label 2 at corner 0 against the distinguished
  slope, PR l.48) and with the path-undo `claimPQ_eq9_undo` also `claimPQ_eq9_bnd_T1`: all
  sorry-free (axioms propext, Classical.choice, Quot.sound).
* mixed test at `ω ≠ 0` (`claimPQ_eq9_bnd_T3path`): Fejér majorant (INT `claim_eq9_fejer`) +
  harmonics `claimPQ_eq9_mixed_harm` (OPEN).  The draw move of the pair (`claimPQ_eq9_move`, with
  the `U = b^{⌊.03ν⌋}` of `d = 2` as a parameter `Bx` of `claimPQ_eq9_mphG`/`move_fixedG`) is
  ported and proved but not used by the open lemma; see its docstring.
-/

open Finset Polynomial
open scoped Classical
set_option linter.unusedVariables false

namespace H4.IntPQ

open H4.Int H4.IntP
open H4.IntQ (muQ BexQ)

noncomputable section

/-! ## The tests (9) of the pair, one at a time -/

/-- slope `a_{i,ω} = (d/dx) P(k_i x)` at the terminal corner `ω`. -/
def claimPQ_eq9_a (pc : PCtx) {N : ℕ} (s : PSched pc.H N) (x : ℤ) (M k1 k2 : ℕ)
    (u : Fin pc.H → ℕ) (t t' : Fin N → ℕ) (i : Bool) (ω : Fin N → Bool) : ℝ :=
  (((derivative (Pk pc.P (kOf k1 k2 i))).eval (pc.zc s x M u t t' ω) : ℤ) : ℝ)

/-- `Y^{-1/4}`. -/
def claimPQ_eq9_Yq (pc : PCtx) : ℝ := (pc.base.Y : ℝ) ^ (-(1 / 4 : ℝ))

/-- first test: `‖n a_{i,ω} / b^v‖ ≥ Y^{-1/4}`. -/
def claimPQ_eq9_T1 (pc : PCtx) {N : ℕ} (s : PSched pc.H N) (x : ℤ) (M k1 k2 : ℕ)
    (u : Fin pc.H → ℕ) (t t' : Fin N → ℕ) (n : ℤ) (v : ℕ) (i : Bool) (ω : Fin N → Bool) : Prop :=
  claimPQ_eq9_Yq pc ≤ dist1 (n * claimPQ_eq9_a pc s x M k1 k2 u t t' i ω / (pc.b : ℝ) ^ v)

/-- second test: `‖l V0 a_{1,0} / U‖ ≥ Y^{-1/4}` (`U = b^{⌊.03ν⌋}`, `V0` of `C2`). -/
def claimPQ_eq9_T2 (pc : PCtx) {N : ℕ} (s : PSched pc.H N) (ℓ : ℝ) (x : ℤ) (M k1 k2 : ℕ)
    (u : Fin pc.H → ℕ) (t t' : Fin N → ℕ) (l : ℤ) : Prop :=
  claimPQ_eq9_Yq pc ≤ dist1 (l * (pc.b : ℝ) ^ H4.IntQ.C2.v0 pc.base ℓ *
    claimPQ_eq9_a pc s x M k1 k2 u t t' false (fun _ => false) / (pc.b : ℝ) ^ Q2.B pc)

/-- mixed test, exclusion only at label 1, corner 0. -/
def claimPQ_eq9_T3 (pc : PCtx) {N : ℕ} (s : PSched pc.H N) (x : ℤ) (M k1 k2 : ℕ)
    (u : Fin pc.H → ℕ) (t t' : Fin N → ℕ) (l n : ℤ) (v : ℕ) (i : Bool) (ω : Fin N → Bool) :
    Prop :=
  ((i = false ∧ ω = fun _ => false) ∧ (l : ℝ) / (pc.b : ℝ) ^ Q2.B pc + n / (pc.b : ℝ) ^ v = 0) ∨
    claimPQ_eq9_Yq pc ≤ dist1 (l * claimPQ_eq9_a pc s x M k1 k2 u t t' false (fun _ => false) /
      (pc.b : ℝ) ^ Q2.B pc + n * claimPQ_eq9_a pc s x M k1 k2 u t t' i ω / (pc.b : ℝ) ^ v)

theorem claimPQ_eq9_pass9_iff (pc : PCtx) {N : ℕ} (s : PSched pc.H N) (ℓ : ℝ) (x : ℤ)
    (M k1 k2 : ℕ) (u : Fin pc.H → ℕ) (t t' : Fin N → ℕ) :
    Q2.pass9 pc s ℓ x M k1 k2 u t t' ↔ ∀ l n : ℤ, 1 ≤ |l| → |l| ≤ (pc.L ℓ : ℤ) ^ 100 → 1 ≤ |n| →
      |n| ≤ (pc.L ℓ : ℤ) ^ 100 → ∀ v ∈ H4.IntQ.C2.endpts pc.base ℓ, ∀ i : Bool,
        ∀ ω : Fin N → Bool,
        claimPQ_eq9_T1 pc s x M k1 k2 u t t' n v i ω ∧ claimPQ_eq9_T2 pc s ℓ x M k1 k2 u t t' l ∧
          claimPQ_eq9_T3 pc s x M k1 k2 u t t' l n v i ω := Iff.rfl

/-! ## Failing masses -/

/-- mass, in the pair sampling law (`k₁, k₂ ∈ [K, 2K)`, `x ∈ [X, 2bX)`), where `Q` fails. -/
def claimPQ_eq9_smass (pc : PCtx) {N : ℕ} (s : PSched pc.H N)
    (Q : ℕ → ℕ → ℤ → ℕ → (Fin pc.H → ℕ) → (Fin N → ℕ) → (Fin N → ℕ) → Prop) : ℝ :=
  ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ pc.xret, ∑ M ∈ Q2.Mset pc, ∑ u ∈ pc.base.ubox,
    ∑ t ∈ pc.tbox s, ∑ t' ∈ pc.tbox s,
      if Q k1 k2 x M u t t' then 0 else Q2.lawW pc s x M k1 k2 u t t'

/-- type of a per-test failing mass. -/
abbrev claimPQ_eq9_FT : Type :=
  (pc : PCtx) → ℝ → (N : ℕ) → PSched pc.H N → ℤ → ℤ → ℕ → Bool → (Fin N → Bool) → ℝ

/-- first test (fixed `n, v, i, ω`). -/
def claimPQ_eq9_F1 : claimPQ_eq9_FT := fun pc _ℓ _N s _l n v i ω =>
  claimPQ_eq9_smass pc s (fun k1 k2 x M u t t' => claimPQ_eq9_T1 pc s x M k1 k2 u t t' n v i ω)

/-- second test (fixed `l`). -/
def claimPQ_eq9_F2 : claimPQ_eq9_FT := fun pc ℓ _N s l _n _v _i _ω =>
  claimPQ_eq9_smass pc s (fun k1 k2 x M u t t' => claimPQ_eq9_T2 pc s ℓ x M k1 k2 u t t' l)

/-- mixed test, label 1 at corner 0 (zero otherwise). -/
def claimPQ_eq9_F3 : claimPQ_eq9_FT := fun pc _ℓ _N s l n v i ω =>
  claimPQ_eq9_smass pc s (fun k1 k2 x M u t t' =>
    ¬ (i = false ∧ ω = fun _ => false) ∨ claimPQ_eq9_T3 pc s x M k1 k2 u t t' l n v i ω)

/-- mixed test, label 2 at corner 0 (zero otherwise). -/
def claimPQ_eq9_F4 : claimPQ_eq9_FT := fun pc _ℓ _N s l n v i ω =>
  claimPQ_eq9_smass pc s (fun k1 k2 x M u t t' =>
    ¬ (i = true ∧ ω = fun _ => false) ∨ claimPQ_eq9_T3 pc s x M k1 k2 u t t' l n v i ω)

/-- mixed test at a different formal path `ω ≠ 0`, either label (zero for `ω = 0`). -/
def claimPQ_eq9_F5 : claimPQ_eq9_FT := fun pc _ℓ _N s l n v i ω =>
  claimPQ_eq9_smass pc s (fun k1 k2 x M u t t' =>
    (ω = fun _ => false) ∨ claimPQ_eq9_T3 pc s x M k1 k2 u t t' l n v i ω)

def claimPQ_eq9_Fall : claimPQ_eq9_FT := fun pc ℓ N s l n v i ω =>
  max (max (max (max (claimPQ_eq9_F1 pc ℓ N s l n v i ω) (claimPQ_eq9_F2 pc ℓ N s l n v i ω))
    (claimPQ_eq9_F3 pc ℓ N s l n v i ω)) (claimPQ_eq9_F4 pc ℓ N s l n v i ω))
    (claimPQ_eq9_F5 pc ℓ N s l n v i ω)

/-- the per-test estimate: a saving `X^{-θ}` for each single test, `θ` fixed before `ℓ` and
`Nmax`, uniformly in the test parameters and in admissible `K`. -/
def claimPQ_eq9_Bnd (b : ℕ) (u : ℝ) (pcs : ℕ → ℕ → PCtx) (F : claimPQ_eq9_FT) : Prop :=
  ∃ θ : ℝ, 0 < θ ∧ ∃ ℓ1 : ℝ, 0 < ℓ1 ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ1 → ∀ Nmax : ℕ,
    ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b u ν K → ∀ N ≤ Nmax,
      ∀ s : PSched (pcs ν K).H N, (pcs ν K).SchedOKP s →
      ∀ l n : ℤ, 1 ≤ |l| → |l| ≤ ((pcs ν K).L ℓ : ℤ) ^ 100 → 1 ≤ |n| →
        |n| ≤ ((pcs ν K).L ℓ : ℤ) ^ 100 → ∀ v ∈ H4.IntQ.C2.endpts (pcs ν K).base ℓ, ∀ i : Bool,
          ∀ ω : Fin N → Bool, F (pcs ν K) ℓ N s l n v i ω ≤ C * (pcs ν K).Xr ^ (-θ)

theorem claimPQ_eq9_bnd_max (b : ℕ) (u : ℝ) (pcs : ℕ → ℕ → PCtx)
    (hX : ∀ ν K, 1 ≤ (pcs ν K).Xr) (F G : claimPQ_eq9_FT)
    (hF : claimPQ_eq9_Bnd b u pcs F) (hG : claimPQ_eq9_Bnd b u pcs G) :
    claimPQ_eq9_Bnd b u pcs (fun pc ℓ N s l n v i ω => max (F pc ℓ N s l n v i ω)
      (G pc ℓ N s l n v i ω)) := by
  obtain ⟨θ1, hθ1, ℓ1, hℓ1, H1⟩ := hF
  obtain ⟨θ2, hθ2, ℓ2, hℓ2, H2⟩ := hG
  refine ⟨min θ1 θ2, lt_min hθ1 hθ2, min ℓ1 ℓ2, lt_min hℓ1 hℓ2, fun ℓ hℓ hℓ' Nmax => ?_⟩
  obtain ⟨C1, hC1, ν1, K1⟩ := H1 ℓ hℓ (lt_of_lt_of_le hℓ' (min_le_left _ _)) Nmax
  obtain ⟨C2, hC2, ν2, K2⟩ := H2 ℓ hℓ (lt_of_lt_of_le hℓ' (min_le_right _ _)) Nmax
  refine ⟨max C1 C2, le_trans hC1 (le_max_left _ _), max ν1 ν2,
    fun ν hν K hK N hN s hs l n h1 h2 h3 h4 v hv i ω => ?_⟩
  have hX0 : 0 ≤ (pcs ν K).Xr := by linarith [hX ν K]
  have mono : ∀ θ, min θ1 θ2 ≤ θ → ∀ C0, C0 ≤ max C1 C2 → 0 ≤ C0 →
      C0 * (pcs ν K).Xr ^ (-θ) ≤ max C1 C2 * (pcs ν K).Xr ^ (-min θ1 θ2) := by
    intro θ hθ C0 hC0 hC00
    exact mul_le_mul hC0 (Real.rpow_le_rpow_of_exponent_le (hX ν K) (by linarith))
      (Real.rpow_nonneg hX0 _) (le_trans hC00 hC0)
  exact max_le
    ((K1 ν (le_of_max_le_left hν) K hK N hN s hs l n h1 h2 h3 h4 v hv i ω).trans
      (mono θ1 (min_le_left _ _) C1 (le_max_left _ _) hC1))
    ((K2 ν (le_of_max_le_right hν) K hK N hN s hs l n h1 h2 h3 h4 v hv i ω).trans
      (mono θ2 (min_le_right _ _) C2 (le_max_right _ _) hC2))

/-! ## Union bound and counting -/

theorem claimPQ_eq9_union (pc : PCtx) {N : ℕ} (s : PSched pc.H N) {ι : Type} (I : Finset ι)
    (Q : ℕ → ℕ → ℤ → ℕ → (Fin pc.H → ℕ) → (Fin N → ℕ) → (Fin N → ℕ) → Prop)
    (Qi : ι → ℕ → ℕ → ℤ → ℕ → (Fin pc.H → ℕ) → (Fin N → ℕ) → (Fin N → ℕ) → Prop)
    (h : ∀ k1 k2 x M u t t', ¬ Q k1 k2 x M u t t' → ∃ i ∈ I, ¬ Qi i k1 k2 x M u t t') :
    claimPQ_eq9_smass pc s Q ≤ ∑ i ∈ I, claimPQ_eq9_smass pc s (Qi i) := by
  unfold claimPQ_eq9_smass
  rw [Finset.sum_comm (s := I)]
  refine sum_le_sum fun k1 _ => ?_
  rw [Finset.sum_comm (s := I)]
  refine sum_le_sum fun k2 _ => ?_
  rw [Finset.sum_comm (s := I)]
  refine sum_le_sum fun x _ => ?_
  rw [Finset.sum_comm (s := I)]
  refine sum_le_sum fun M _ => ?_
  rw [Finset.sum_comm (s := I)]
  refine sum_le_sum fun u _ => ?_
  rw [Finset.sum_comm (s := I)]
  refine sum_le_sum fun t _ => ?_
  rw [Finset.sum_comm (s := I)]
  refine sum_le_sum fun t' _ => ?_
  have hw := Q2.lawW_nonneg pc s (x : ℤ) M k1 k2 u t t'
  have hnn : ∀ i ∈ I, 0 ≤ (if Qi i k1 k2 x M u t t' then (0 : ℝ)
      else Q2.lawW pc s x M k1 k2 u t t') :=
    fun i _ => by split_ifs <;> [exact le_rfl; exact hw]
  by_cases hq : Q k1 k2 x M u t t'
  · rw [if_pos hq]; exact sum_nonneg hnn
  · obtain ⟨i, hi, hni⟩ := h _ _ _ _ _ _ _ hq
    rw [if_neg hq]
    calc Q2.lawW pc s x M k1 k2 u t t' = (if Qi i k1 k2 x M u t t' then (0 : ℝ)
          else Q2.lawW pc s x M k1 k2 u t t') := by rw [if_neg hni]
      _ ≤ _ := single_le_sum (f := fun i => if Qi i k1 k2 x M u t t' then (0 : ℝ)
          else Q2.lawW pc s x M k1 k2 u t t') hnn hi

/-- the predicate of test number `j`. -/
def claimPQ_eq9_Q (pc : PCtx) {N : ℕ} (s : PSched pc.H N) (ℓ : ℝ)
    (i : (ℤ × ℤ × ℕ × Bool × (Fin N → Bool)) × Fin 5) :
    ℕ → ℕ → ℤ → ℕ → (Fin pc.H → ℕ) → (Fin N → ℕ) → (Fin N → ℕ) → Prop :=
  fun k1 k2 x M u t t' =>
    if i.2 = 0 then claimPQ_eq9_T1 pc s x M k1 k2 u t t' i.1.2.1 i.1.2.2.1 i.1.2.2.2.1 i.1.2.2.2.2
    else if i.2 = 1 then claimPQ_eq9_T2 pc s ℓ x M k1 k2 u t t' i.1.1
    else if i.2 = 2 then ¬ (i.1.2.2.2.1 = false ∧ i.1.2.2.2.2 = fun _ => false) ∨
      claimPQ_eq9_T3 pc s x M k1 k2 u t t' i.1.1 i.1.2.1 i.1.2.2.1 i.1.2.2.2.1 i.1.2.2.2.2
    else if i.2 = 3 then ¬ (i.1.2.2.2.1 = true ∧ i.1.2.2.2.2 = fun _ => false) ∨
      claimPQ_eq9_T3 pc s x M k1 k2 u t t' i.1.1 i.1.2.1 i.1.2.2.1 i.1.2.2.2.1 i.1.2.2.2.2
    else (i.1.2.2.2.2 = fun _ => false) ∨
      claimPQ_eq9_T3 pc s x M k1 k2 u t t' i.1.1 i.1.2.1 i.1.2.2.1 i.1.2.2.2.1 i.1.2.2.2.2

theorem claimPQ_eq9_det (pc : PCtx) {N : ℕ} (s : PSched pc.H N) (ℓ E : ℝ)
    (hE : ∀ l n : ℤ, 1 ≤ |l| → |l| ≤ (pc.L ℓ : ℤ) ^ 100 → 1 ≤ |n| →
      |n| ≤ (pc.L ℓ : ℤ) ^ 100 → ∀ v ∈ H4.IntQ.C2.endpts pc.base ℓ, ∀ i : Bool,
        ∀ ω : Fin N → Bool, claimPQ_eq9_Fall pc ℓ N s l n v i ω ≤ E) :
    Q2.failMass pc s ℓ ≤
      ((claim_eq9_Tset ((pc.L ℓ : ℤ) ^ 100)).card *
        ((claim_eq9_Tset ((pc.L ℓ : ℤ) ^ 100)).card *
          ((H4.IntQ.C2.endpts pc.base ℓ).card * (2 * 2 ^ N))) * 5 : ℕ) * E := by
  set T := claim_eq9_Tset ((pc.L ℓ : ℤ) ^ 100) with hT
  set I : Finset ((ℤ × ℤ × ℕ × Bool × (Fin N → Bool)) × Fin 5) :=
    (T ×ˢ T ×ˢ H4.IntQ.C2.endpts pc.base ℓ ×ˢ (Finset.univ : Finset Bool) ×ˢ
      (Finset.univ : Finset (Fin N → Bool))) ×ˢ Finset.univ with hI
  have hcard : I.card =
      T.card * (T.card * ((H4.IntQ.C2.endpts pc.base ℓ).card * (2 * 2 ^ N))) * 5 := by
    simp [hI, Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_bool]
  have hfail : Q2.failMass pc s ℓ =
      claimPQ_eq9_smass pc s (fun k1 k2 x M u t t' => Q2.pass9 pc s ℓ x M k1 k2 u t t') := rfl
  have hmemT : ∀ l, l ∈ T ↔ 1 ≤ |l| ∧ |l| ≤ (pc.L ℓ : ℤ) ^ 100 := by
    intro l
    simp only [hT, claim_eq9_Tset, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h3, abs_le.2 ⟨h1, h2⟩⟩
    · rintro ⟨h3, h4⟩; exact ⟨abs_le.1 h4, h3⟩
  rw [hfail]
  refine (claimPQ_eq9_union pc s I _ (claimPQ_eq9_Q pc s ℓ) ?_).trans ?_
  · intro k1 k2 x M u t t' hq
    rw [claimPQ_eq9_pass9_iff] at hq
    push_neg at hq
    obtain ⟨l, n, hl1, hl2, hn1, hn2, v, hv, i, ω, hfail⟩ := hq
    have hmem : ∀ j : Fin 5, ((l, n, v, i, ω), j) ∈ I := fun j => by
      simp only [hI, Finset.mem_product, Finset.mem_univ, and_true]
      exact ⟨(hmemT l).2 ⟨hl1, hl2⟩, (hmemT n).2 ⟨hn1, hn2⟩, hv⟩
    by_cases h1 : claimPQ_eq9_T1 pc s x M k1 k2 u t t' n v i ω
    · by_cases h2 : claimPQ_eq9_T2 pc s ℓ x M k1 k2 u t t' l
      · have h3 := hfail h1 h2
        by_cases hω : ω = fun _ => false
        · cases i
          · refine ⟨((l, n, v, false, ω), 2), hmem 2, ?_⟩
            simp only [claimPQ_eq9_Q]
            simp only [show (2 : Fin 5) ≠ 0 by decide, show (2 : Fin 5) ≠ 1 by decide, if_false,
              if_true]
            push_neg
            exact ⟨by simp [hω], h3⟩
          · refine ⟨((l, n, v, true, ω), 3), hmem 3, ?_⟩
            simp only [claimPQ_eq9_Q]
            simp only [show (3 : Fin 5) ≠ 0 by decide, show (3 : Fin 5) ≠ 1 by decide,
              show (3 : Fin 5) ≠ 2 by decide, if_false, if_true]
            push_neg
            exact ⟨by simp [hω], h3⟩
        · refine ⟨((l, n, v, i, ω), 4), hmem 4, ?_⟩
          simp only [claimPQ_eq9_Q]
          simp only [show (4 : Fin 5) ≠ 0 by decide, show (4 : Fin 5) ≠ 1 by decide,
            show (4 : Fin 5) ≠ 2 by decide, show (4 : Fin 5) ≠ 3 by decide, if_false]
          push_neg
          exact ⟨hω, h3⟩
      · refine ⟨((l, n, v, i, ω), 1), hmem 1, ?_⟩
        simp only [claimPQ_eq9_Q]
        simp only [show (1 : Fin 5) ≠ 0 by decide, if_false, if_true]
        exact h2
    · refine ⟨((l, n, v, i, ω), 0), hmem 0, ?_⟩
      simp only [claimPQ_eq9_Q, if_true]
      exact h1
  · rw [← hcard]
    have : ∀ j ∈ I, claimPQ_eq9_smass pc s (claimPQ_eq9_Q pc s ℓ j) ≤ E := by
      rintro ⟨⟨l, n, v, i, ω⟩, j⟩ hj
      simp only [hI, Finset.mem_product, Finset.mem_univ, and_true] at hj
      obtain ⟨hl, hn, hv⟩ := hj
      have hb := hE l n ((hmemT l).1 hl).1 ((hmemT l).1 hl).2 ((hmemT n).1 hn).1
        ((hmemT n).1 hn).2 v hv i ω
      simp only [claimPQ_eq9_Fall] at hb
      refine le_trans ?_ hb
      fin_cases j
      · exact (le_max_left _ _).trans ((le_max_left _ _).trans
          ((le_max_left _ _).trans (le_max_left _ _)))
      · exact (le_max_right _ _).trans ((le_max_left _ _).trans
          ((le_max_left _ _).trans (le_max_left _ _)))
      · exact (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
      · exact (le_max_right _ _).trans (le_max_left _ _)
      · exact le_max_right _ _
    calc ∑ j ∈ I, claimPQ_eq9_smass pc s (claimPQ_eq9_Q pc s ℓ j) ≤ ∑ _j ∈ I, E :=
          sum_le_sum this
      _ = (I.card : ℝ) * E := by rw [Finset.sum_const, nsmul_eq_mul]

/-- one scale: from the per-test bound `C X^{-θ}` to the bound on the failing mass. -/
theorem claimPQ_eq9_step (pc : PCtx) (hb : 2 ≤ pc.b) (hη : 0 < pc.pr.η1) (hχ : 0 < pc.pr.χ)
    (hχ1 : pc.pr.χ ≤ 1) (θ ℓ : ℝ) (hθ : 0 < θ) (hℓ : 0 < ℓ)
    (hℓθ : 100 * (ℓ * pc.pr.η1) ≤ θ / 8) (C : ℝ) (hC : 0 ≤ C) {N : ℕ} (Nmax : ℕ) (hN : N ≤ Nmax)
    (s : PSched pc.H N)
    (hE : ∀ l n : ℤ, 1 ≤ |l| → |l| ≤ (pc.L ℓ : ℤ) ^ 100 → 1 ≤ |n| →
      |n| ≤ (pc.L ℓ : ℤ) ^ 100 → ∀ v ∈ H4.IntQ.C2.endpts pc.base ℓ, ∀ i : Bool,
        ∀ ω : Fin N → Bool, claimPQ_eq9_Fall pc ℓ N s l n v i ω ≤ C * pc.Xr ^ (-θ)) :
    Q2.failMass pc s ℓ ≤
      (90 * (2 + 1 / (θ / 4 * Real.log 2)) * 2 ^ Nmax * C) * pc.Xr ^ (-(θ / 2)) := by
  have hb1 : (1 : ℝ) < pc.b := by exact_mod_cast (by omega : 1 < pc.b)
  have hX1 : 1 ≤ pc.Xr := one_le_pow₀ hb1.le
  have hX0 : 0 < pc.Xr := by linarith
  have hdet := claimPQ_eq9_det pc s ℓ _ hE
  set T := claim_eq9_Tset ((pc.L ℓ : ℤ) ^ 100) with hT
  set K : ℝ := 2 + 1 / (θ / 4 * Real.log 2) with hK
  set q : ℝ := pc.Xr ^ (θ / 8) with hq
  have hq0 : 0 ≤ q := by positivity
  have hL1 : (1 : ℝ) ≤ pc.L ℓ := by
    show (1 : ℝ) ≤ ((pc.b ^ pc.base.lexp ℓ : ℕ) : ℝ)
    push_cast; exact one_le_pow₀ hb1.le
  have hLq : (pc.L ℓ : ℝ) ^ 100 ≤ q := by
    have h1 : (pc.L ℓ : ℝ) ≤ pc.Xr ^ (ℓ * pc.pr.η1) :=
      claim_eq9_L_le pc.base hb ℓ hℓ.le hη hχ hχ1
    have h2 : (pc.L ℓ : ℝ) ^ 100 ≤ (pc.Xr ^ (ℓ * pc.pr.η1)) ^ (100 : ℕ) :=
      pow_le_pow_left₀ (by positivity) h1 100
    rw [← Real.rpow_natCast (pc.Xr ^ (ℓ * pc.pr.η1)) 100, ← Real.rpow_mul hX0.le] at h2
    refine h2.trans (Real.rpow_le_rpow_of_exponent_le hX1 ?_)
    push_cast; linarith
  have hTc : (T.card : ℝ) ≤ 3 * q := by
    have h := claim_eq9_cardT ((pc.L ℓ : ℤ) ^ 100) (by positivity)
    push_cast at h
    have : (1 : ℝ) ≤ (pc.L ℓ : ℝ) ^ 100 := one_le_pow₀ hL1
    linarith
  have hEc : ((H4.IntQ.C2.endpts pc.base ℓ).card : ℝ) ≤ K * q ^ 2 := by
    have h1 := H4.IntQ.eq9_card_endpts pc.base ℓ
    have h2 := claim_eq9_nu_le pc.b hb (θ / 4) (by positivity) pc.ν
    have h3 : ((pc.b : ℝ) ^ pc.ν) ^ (θ / 4) = q ^ 2 := by
      rw [hq, ← Real.rpow_natCast (pc.Xr ^ (θ / 8)) 2, ← Real.rpow_mul hX0.le]
      show ((pc.b : ℝ) ^ pc.ν) ^ (θ / 4) = ((pc.b : ℝ) ^ pc.ν) ^ (θ / 8 * ((2 : ℕ) : ℝ))
      congr 1; push_cast; ring
    rw [h3] at h2
    have h1' : ((H4.IntQ.C2.endpts pc.base ℓ).card : ℝ) ≤ pc.ν + 2 := h1
    linarith
  have h2N : (2 : ℝ) ^ N ≤ 2 ^ Nmax := pow_le_pow_right₀ (by norm_num) hN
  have hq4 : q ^ 4 * pc.Xr ^ (-θ) = pc.Xr ^ (-(θ / 2)) := by
    rw [hq, ← Real.rpow_natCast (pc.Xr ^ (θ / 8)) 4, ← Real.rpow_mul hX0.le, ← Real.rpow_add hX0]
    congr 1; push_cast; ring
  refine hdet.trans ?_
  push_cast
  have hCX : 0 ≤ C * pc.Xr ^ (-θ) := by positivity
  calc (T.card : ℝ) * ((T.card : ℝ) *
        (((H4.IntQ.C2.endpts pc.base ℓ).card : ℝ) * (2 * 2 ^ N))) * 5 * (C * pc.Xr ^ (-θ))
      ≤ (3 * q) * ((3 * q) * ((K * q ^ 2) * (2 * 2 ^ Nmax))) * 5 * (C * pc.Xr ^ (-θ)) := by
        gcongr
    _ = 90 * K * 2 ^ Nmax * C * (q ^ 4 * pc.Xr ^ (-θ)) := by ring
    _ = _ := by rw [hq4]

/-! ## Per-test estimates -/

/-- the regime facts used by the counting step. -/
theorem claimPQ_eq9_basic (b : ℕ) (P : ℤ[X]) :
    PRegimeQ b P (fun pp => 0 < pp.η1 ∧ 0 < pp.χ ∧ pp.χ ≤ 1) := by
  intro m E hE a0 c0 l' ha hc0 CP hCP
  exact ⟨0, fun k _ _ => ⟨1, one_pos, fun η1 h1 _ => ⟨1, one_pos, fun χ h3 h4 => ⟨h1, h3, h4.le⟩⟩⟩⟩

/-- the hypotheses common to the per-test estimates. -/
def claimPQ_eq9_Est (F : claimPQ_eq9_FT) : Prop :=
  ∀ (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : P.natDegree = 2) (hlead : 0 < P.leadingCoeff)
    (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ) (u : ℝ) (hu : 0 < u),
    PRegimeQ b P (fun pp => ForBandsP b P u pp (fun pcs => claimPQ_eq9_Bnd b u pcs F))

/-! ## Transfer to uniform `(x, k₁, k₂)` (Section 5 for the pair: stability + mass) -/

/-- mass, in the `(k₁, k₂, x, M, u)`-part of the pair law, of the samples where `F` fails at
`z_0 = x + ∑ q_h u_h`. -/
def claimPQ_eq9_tmass (pc : PCtx) (F : ℕ → ℕ → ℤ → Prop) : ℝ :=
  ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ pc.xret, ∑ M ∈ Q2.Mset pc, ∑ u ∈ pc.base.ubox,
    if F k1 k2 ((x : ℤ) + ∑ h : Fin pc.H, pc.base.q h M * (u h : ℤ)) then 0
    else Q2.jw pc x M k1 k2 * ∏ h : Fin pc.H, ((pc.base.R h : ℝ))⁻¹

theorem claimPQ_eq9_Wext_nonneg (pc : PCtx) (x : ℤ) (M k1 k2 : ℕ) : 0 ≤ Q2.Wext pc 1 x M k1 k2 := by
  have h := Q2.jw_nonneg pc x M k1 k2
  unfold Q2.jw at h
  have hZ := Q2.Z_nonneg pc 1
  have hD : (0 : ℝ) ≤ (pc.xN : ℝ) * (Q2.Mset pc).card * (pc.K : ℝ) ^ 2 := by positivity
  unfold Q2.Wext at h ⊢
  split_ifs with h1
  · unfold Q2.W
    refine Finset.prod_nonneg fun τ _ => ?_
    have : 0 ≤ 1 * pc.base.sig τ := by unfold Ctx.sig Ctx.Xr; positivity
    unfold ptent
    exact mul_nonneg (mul_nonneg (inv_nonneg.2 this) (le_max_left _ _))
      (mul_nonneg (inv_nonneg.2 this) (le_max_left _ _))
  · exact le_rfl

theorem claimPQ_eq9_swap5 {α β γ δ ε : Type*} (A : Finset α) (B : Finset β) (C : Finset γ)
    (D : Finset δ) (E : Finset ε) (f : α → β → γ → δ → ε → ℝ) :
    ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, ∑ d ∈ D, ∑ e ∈ E, f a b c d e =
      ∑ e ∈ E, ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, ∑ d ∈ D, f a b c d e := by
  have h1 : ∀ a b c, ∑ d ∈ D, ∑ e ∈ E, f a b c d e = ∑ e ∈ E, ∑ d ∈ D, f a b c d e :=
    fun _ _ _ => Finset.sum_comm
  have h2 : ∀ a b, ∑ c ∈ C, ∑ e ∈ E, ∑ d ∈ D, f a b c d e =
      ∑ e ∈ E, ∑ c ∈ C, ∑ d ∈ D, f a b c d e := fun _ _ => Finset.sum_comm
  have h3 : ∀ a, ∑ b ∈ B, ∑ e ∈ E, ∑ c ∈ C, ∑ d ∈ D, f a b c d e =
      ∑ e ∈ E, ∑ b ∈ B, ∑ c ∈ C, ∑ d ∈ D, f a b c d e := fun _ => Finset.sum_comm
  simp only [h1, h2, h3]
  exact Finset.sum_comm

/-- the transfer at one scale. -/
theorem claimPQ_eq9_transfer_ct (pc : PCtx) (hb : 2 ≤ pc.b) (hη : 0 < pc.pr.η1)
    (hηΔ : pc.pr.η1 ≤ pc.base.Δ / 10) (hχ : 0 < pc.pr.χ) (hχ1 : pc.pr.χ ≤ 1)
    (c2 C2 cm Cm : ℝ) (hC2 : 0 ≤ C2) (hCm : 0 ≤ Cm)
    (hst : ∀ (uu : Fin pc.H → ℕ → ℕ → ℕ → ℤ) (y : ℕ → ℕ → ℕ → ℤ),
        (∀ h M k1 k2, (|uu h M k1 k2| : ℝ) ≤ pc.Xr ^ (pc.base.Δ / 10)) →
        (∀ M k1 k2, (|y M k1 k2| : ℝ) ≤ pc.Xr ^ (pc.base.Δ / 10)) →
        ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox,
          ∑ x ∈ Finset.Ico (-(pc.Xn : ℤ)) (pc.xN + pc.Xn), ∑ M ∈ Q2.Mset pc,
            |Q2.Wext pc 1 (x + ∑ h : Fin pc.H, pc.base.q h M * uu h M k1 k2
                + (pc.base.Q : ℤ) * y M k1 k2) M k1 k2 - Q2.Wext pc 1 x M k1 k2| / Q2.Z pc 1 /
              ((pc.xN : ℝ) * (Q2.Mset pc).card * (pc.K : ℝ) ^ 2)
          ≤ C2 * pc.Xr ^ (-c2))
    (hms : ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN,
        |∑ M ∈ Q2.Mset pc, Q2.jw pc x M k1 k2 - ((pc.xN : ℝ) * (pc.K : ℝ) ^ 2)⁻¹|
          ≤ Cm * pc.Xr ^ (-cm))
    (F : ℕ → ℕ → ℤ → Prop) :
    claimPQ_eq9_tmass pc F ≤ (∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox,
        (((Finset.range pc.xN).filter (fun x : ℕ => ¬ F k1 k2 x)).card : ℝ)) /
        ((pc.xN : ℝ) * (pc.K : ℝ) ^ 2) + (C2 + Cm) * pc.Xr ^ (-min c2 cm) := by
  have hb1 : (1 : ℝ) ≤ pc.b := by exact_mod_cast (by omega : 1 ≤ pc.b)
  have hX1 : 1 ≤ pc.Xr := one_le_pow₀ hb1
  have hX0 : 0 ≤ pc.Xr := by linarith
  have hZ0 : 0 ≤ Q2.Z pc 1 := Q2.Z_nonneg pc 1
  set Dd : ℝ := (pc.xN : ℝ) * (Q2.Mset pc).card * (pc.K : ℝ) ^ 2 with hDd
  have hD0 : 0 ≤ Dd := by positivity
  set N0 : ℝ := (pc.xN : ℝ) * (pc.K : ℝ) ^ 2 with hN0
  have hjw : ∀ (x : ℤ) M k1 k2, Q2.jw pc x M k1 k2 = Q2.Wext pc 1 x M k1 k2 / Q2.Z pc 1 / Dd :=
    fun x M k1 k2 => rfl
  have hW0 := claimPQ_eq9_Wext_nonneg pc
  have hWs : ∀ (x : ℤ) M k1 k2, Q2.Wext pc 1 x M k1 k2 ≠ 0 → 0 ≤ x ∧ x < (pc.xN : ℤ) := by
    intro x M k1 k2 h
    unfold Q2.Wext at h
    split_ifs at h with h1
    · exact h1
    · exact absurd rfl h
  set Kb : ℝ := (∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox,
        (((Finset.range pc.xN).filter (fun x : ℕ => ¬ F k1 k2 x)).card : ℝ)) / N0
      + (C2 + Cm) * pc.Xr ^ (-min c2 cm) with hKb
  have hpow : ∀ c, min c2 cm ≤ c → pc.Xr ^ (-c) ≤ pc.Xr ^ (-min c2 cm) := fun c hc =>
    Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have hper : ∀ u ∈ pc.base.ubox, ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ pc.xret,
      ∑ M ∈ Q2.Mset pc,
      (if F k1 k2 ((x : ℤ) + ∑ h : Fin pc.H, pc.base.q h M * (u h : ℤ)) then 0
        else Q2.jw pc x M k1 k2) ≤ Kb := by
    intro u hu
    set S : ℕ → ℤ := fun M => ∑ h : Fin pc.H, pc.base.q h M * (u h : ℤ) with hS
    have hu' : ∀ (h : Fin pc.H) (M k1 k2 : ℕ),
        (|((u h : ℕ) : ℤ)| : ℝ) ≤ pc.Xr ^ (pc.base.Δ / 10) := by
      intro h M k1 k2
      have hR : u h < pc.base.R h := by
        have := Fintype.mem_piFinset.1 hu h
        simpa using this
      have e1 : ((u h : ℕ) : ℝ) ≤ pc.Xr ^ pc.base.η h := by
        have : ((u h : ℕ) : ℝ) < (pc.base.R h : ℝ) := by exact_mod_cast hR
        have h2 : (pc.base.R h : ℝ) ≤ pc.Xr ^ pc.base.η h := by
          unfold Ctx.R; exact Nat.floor_le (Real.rpow_nonneg hX0 _)
        linarith
      have hηh : pc.base.η h ≤ pc.base.Δ / 10 := by
        unfold Ctx.η
        have : pc.pr.χ ^ (2 * (h : ℕ)) ≤ 1 := pow_le_one₀ hχ.le hχ1
        have : pc.pr.χ ^ (2 * (h : ℕ)) * pc.pr.η1 ≤ pc.pr.η1 := by nlinarith
        exact this.trans hηΔ
      have e2 : pc.Xr ^ pc.base.η h ≤ pc.Xr ^ (pc.base.Δ / 10) :=
        Real.rpow_le_rpow_of_exponent_le hX1 hηh
      push_cast
      rw [abs_of_nonneg (Nat.cast_nonneg _)]
      exact e1.trans e2
    have hst' := hst (fun h _ _ _ => ((u h : ℕ) : ℤ)) (fun _ _ _ => 0) hu' (fun _ _ _ => by
      simp only [abs_zero, Int.cast_zero]; positivity)
    simp only [mul_zero, add_zero] at hst'
    have hsplit : ∀ k1 k2 (x : ℕ) M, (if F k1 k2 ((x : ℤ) + S M) then 0 else Q2.jw pc x M k1 k2) ≤
        (if F k1 k2 ((x : ℤ) + S M) then 0 else Q2.Wext pc 1 ((x : ℤ) + S M) M k1 k2 / Q2.Z pc 1 / Dd)
        + |Q2.Wext pc 1 ((x : ℤ) + S M) M k1 k2 - Q2.Wext pc 1 x M k1 k2| / Q2.Z pc 1 / Dd := by
      intro k1 k2 x M
      have hE : 0 ≤ |Q2.Wext pc 1 ((x : ℤ) + S M) M k1 k2 - Q2.Wext pc 1 x M k1 k2| / Q2.Z pc 1 / Dd := by
        positivity
      split_ifs
      · linarith
      · rw [hjw, ← add_div, ← add_div]
        refine div_le_div_of_nonneg_right (div_le_div_of_nonneg_right ?_ hZ0) hD0
        have := le_abs_self (Q2.Wext pc 1 x M k1 k2 - Q2.Wext pc 1 ((x : ℤ) + S M) M k1 k2)
        rw [abs_sub_comm] at this
        linarith
    -- main part, per pair
    have hmain1 : ∀ k1 k2, ∑ x ∈ pc.xret, ∑ M ∈ Q2.Mset pc,
        (if F k1 k2 ((x : ℤ) + S M) then 0 else Q2.Wext pc 1 ((x : ℤ) + S M) M k1 k2 / Q2.Z pc 1 / Dd)
        ≤ ∑ x ∈ Finset.range pc.xN, ∑ M ∈ Q2.Mset pc,
            (if F k1 k2 (x : ℤ) then 0 else Q2.jw pc x M k1 k2) := by
      intro k1 k2
      rw [Finset.sum_comm]
      have h1 : ∀ M ∈ Q2.Mset pc, ∑ x ∈ pc.xret,
          (if F k1 k2 ((x : ℤ) + S M) then 0 else Q2.Wext pc 1 ((x : ℤ) + S M) M k1 k2 / Q2.Z pc 1 / Dd)
          ≤ ∑ x ∈ Finset.range pc.xN, (if F k1 k2 (x : ℤ) then 0 else Q2.jw pc x M k1 k2) := by
        intro M _
        refine claim_eq9_shift _ (S M) pc.xN
          (fun z => if F k1 k2 z then 0 else Q2.Wext pc 1 z M k1 k2 / Q2.Z pc 1 / Dd)
          (fun z => ?_) (fun z hz => ?_)
        · split_ifs
          · exact le_rfl
          · exact div_nonneg (div_nonneg (hW0 _ _ _ _) hZ0) hD0
        · split_ifs at hz with hF
          · exact absurd rfl hz
          · have : Q2.Wext pc 1 z M k1 k2 ≠ 0 := by
              intro h0; apply hz; rw [h0]; simp
            exact hWs z M k1 k2 this
      refine (Finset.sum_le_sum h1).trans (le_of_eq ?_)
      exact Finset.sum_comm
    have hmain2 : ∀ k1 k2, ∑ x ∈ Finset.range pc.xN, ∑ M ∈ Q2.Mset pc,
          (if F k1 k2 (x : ℤ) then 0 else Q2.jw pc x M k1 k2)
        ≤ (((Finset.range pc.xN).filter (fun x : ℕ => ¬ F k1 k2 x)).card : ℝ) / N0 +
          ∑ x ∈ Finset.range pc.xN, |∑ M ∈ Q2.Mset pc, Q2.jw pc x M k1 k2 - N0⁻¹| := by
      intro k1 k2
      have h2 : ∀ x ∈ Finset.range pc.xN, ∑ M ∈ Q2.Mset pc,
          (if F k1 k2 (x : ℤ) then 0 else Q2.jw pc x M k1 k2)
          ≤ (if F k1 k2 (x : ℤ) then 0 else N0⁻¹) +
            |∑ M ∈ Q2.Mset pc, Q2.jw pc x M k1 k2 - N0⁻¹| := by
        intro x _
        split_ifs
        · simp
        · have := le_abs_self (∑ M ∈ Q2.Mset pc, Q2.jw pc x M k1 k2 - N0⁻¹)
          linarith
      refine (Finset.sum_le_sum h2).trans ?_
      rw [Finset.sum_add_distrib]
      refine add_le_add (le_of_eq ?_) le_rfl
      rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul,
        div_eq_mul_inv]
    have hmain : ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ pc.xret, ∑ M ∈ Q2.Mset pc,
        (if F k1 k2 ((x : ℤ) + S M) then 0 else Q2.Wext pc 1 ((x : ℤ) + S M) M k1 k2 / Q2.Z pc 1 / Dd)
        ≤ (∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox,
            (((Finset.range pc.xN).filter (fun x : ℕ => ¬ F k1 k2 x)).card : ℝ)) / N0
          + Cm * pc.Xr ^ (-cm) := by
      calc _ ≤ ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox,
            ((((Finset.range pc.xN).filter (fun x : ℕ => ¬ F k1 k2 x)).card : ℝ) / N0 +
              ∑ x ∈ Finset.range pc.xN, |∑ M ∈ Q2.Mset pc, Q2.jw pc x M k1 k2 - N0⁻¹|) :=
            Finset.sum_le_sum fun k1 _ => Finset.sum_le_sum fun k2 _ =>
              (hmain1 k1 k2).trans (hmain2 k1 k2)
        _ = _ := by simp only [Finset.sum_add_distrib, Finset.sum_div]
        _ ≤ _ := add_le_add le_rfl hms
    have herr : ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ pc.xret, ∑ M ∈ Q2.Mset pc,
        |Q2.Wext pc 1 ((x : ℤ) + S M) M k1 k2 - Q2.Wext pc 1 x M k1 k2| / Q2.Z pc 1 / Dd
        ≤ C2 * pc.Xr ^ (-c2) := by
      refine le_trans ?_ hst'
      refine Finset.sum_le_sum fun k1 _ => Finset.sum_le_sum fun k2 _ => ?_
      have hinj : Set.InjOn (fun x : ℕ => (x : ℤ)) ((pc.xret : Finset ℕ) : Set ℕ) := by
        intro x _ y _ h; simpa using h
      rw [← Finset.sum_image (f := fun z : ℤ => ∑ M ∈ Q2.Mset pc,
        |Q2.Wext pc 1 (z + S M) M k1 k2 - Q2.Wext pc 1 z M k1 k2| / Q2.Z pc 1 / Dd) hinj]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun z _ _ =>
        Finset.sum_nonneg fun M _ => by positivity)
      intro z hz
      simp only [Finset.mem_image, PCtx.xret, Finset.mem_Ico] at hz
      obtain ⟨x, ⟨h1, h2⟩, rfl⟩ := hz
      rw [Finset.mem_Ico]
      have : 2 * pc.b * pc.Xn ≤ pc.xN := by unfold PCtx.xN; nlinarith
      constructor <;> push_cast <;> omega
    calc _ ≤ ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ pc.xret, ∑ M ∈ Q2.Mset pc,
          ((if F k1 k2 ((x : ℤ) + S M) then 0
              else Q2.Wext pc 1 ((x : ℤ) + S M) M k1 k2 / Q2.Z pc 1 / Dd) +
            |Q2.Wext pc 1 ((x : ℤ) + S M) M k1 k2 - Q2.Wext pc 1 x M k1 k2| / Q2.Z pc 1 / Dd) :=
          Finset.sum_le_sum fun k1 _ => Finset.sum_le_sum fun k2 _ =>
            Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun M _ => hsplit k1 k2 x M
      _ = _ + _ := by simp only [Finset.sum_add_distrib]
      _ ≤ _ := add_le_add hmain herr
      _ ≤ Kb := by
          rw [hKb]
          have a1 := mul_le_mul_of_nonneg_left (hpow cm (min_le_right _ _)) hCm
          have a2 := mul_le_mul_of_nonneg_left (hpow c2 (min_le_left _ _)) hC2
          nlinarith
  -- average over u
  have hK0 : 0 ≤ Kb := by
    have h1 : 0 ≤ (∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox,
        (((Finset.range pc.xN).filter (fun x : ℕ => ¬ F k1 k2 x)).card : ℝ)) / N0 :=
      div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
        (by positivity)
    have h2 : 0 ≤ (C2 + Cm) * pc.Xr ^ (-min c2 cm) :=
      mul_nonneg (add_nonneg hC2 hCm) (Real.rpow_nonneg hX0 _)
    exact add_nonneg h1 h2
  have hsumu : ∑ u ∈ pc.base.ubox, ∏ h : Fin pc.H, ((pc.base.R h : ℝ))⁻¹ ≤ 1 := by
    unfold Ctx.ubox
    refine le_trans (le_of_eq (Finset.prod_univ_sum (ι := Fin pc.base.H)
      (fun h => Finset.range (pc.base.R h)) (fun h (_ : ℕ) => ((pc.base.R h : ℝ))⁻¹)).symm) ?_
    refine Finset.prod_le_one₀ (fun h _ => ?_) fun h _ => ?_
    · exact Finset.sum_nonneg fun _ _ => inv_nonneg.2 (Nat.cast_nonneg _)
    · simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      by_cases h0 : (pc.base.R h : ℝ) = 0
      · simp [h0]
      · rw [mul_inv_cancel₀ h0]
  have hP0 : 0 ≤ ∏ h : Fin pc.H, ((pc.base.R h : ℝ))⁻¹ :=
    Finset.prod_nonneg fun _ _ => inv_nonneg.2 (Nat.cast_nonneg _)
  calc claimPQ_eq9_tmass pc F
      = ∑ u ∈ pc.base.ubox, (∏ h : Fin pc.H, ((pc.base.R h : ℝ))⁻¹) *
          ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ pc.xret, ∑ M ∈ Q2.Mset pc,
            (if F k1 k2 ((x : ℤ) + ∑ h : Fin pc.H, pc.base.q h M * (u h : ℤ)) then 0
              else Q2.jw pc x M k1 k2) := by
        unfold claimPQ_eq9_tmass
        rw [claimPQ_eq9_swap5]
        refine Finset.sum_congr rfl fun u _ => ?_
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k1 _ => Finset.sum_congr rfl fun k2 _ =>
          Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun M _ => ?_
        split_ifs
        · simp
        · ring
    _ ≤ ∑ u ∈ pc.base.ubox, (∏ h : Fin pc.H, ((pc.base.R h : ℝ))⁻¹) * Kb :=
        Finset.sum_le_sum fun u hu => mul_le_mul_of_nonneg_left (hper u hu) hP0
    _ = (∑ u ∈ pc.base.ubox, ∏ h : Fin pc.H, ((pc.base.R h : ℝ))⁻¹) * Kb := by
        rw [Finset.sum_mul]
    _ ≤ 1 * Kb := mul_le_mul_of_nonneg_right hsumu hK0
    _ = Kb := one_mul Kb

/-! ### Regime transfer, counting, base estimate -/

theorem claimPQ_eq9_basic3 (b : ℕ) (P : ℤ[X]) (hd : P.natDegree = 2) :
    PRegimeQ b P (fun pp => 0 < pp.η1 ∧ pp.η1 ≤ 2 * lam P.natDegree / (pp.m : ℝ) ^ pp.k / 10 ∧
      pp.η1 ≤ 1 / 1000 ∧ 0 < pp.χ ∧ pp.χ ≤ 1) := by
  intro m E hE a0 c0 l' ha hc0 CP hCP
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast hE.1
  have hd0 : (0 : ℝ) < P.natDegree := by exact_mod_cast (by omega : 0 < P.natDegree)
  refine ⟨0, fun k _ _ => ⟨min (2 * lam P.natDegree / (m : ℝ) ^ k / 10) (1 / 1000), ?_,
    fun η1 h1 h2 => ⟨1, one_pos, fun χ h3 h4 => ⟨h1, h2.le.trans (min_le_left _ _),
      h2.le.trans (min_le_right _ _), h3, h4.le⟩⟩⟩⟩
  refine lt_min ?_ (by norm_num)
  unfold lam
  have : (0 : ℝ) < (m : ℝ) ^ k := by positivity
  positivity

/-- Section 5 for the pair: tests on `z_0` transfer to uniform `(x, k₁, k₂)`. -/
theorem claimPQ_eq9_transfer (hms : claimPQ_mass) (hst : claimPQ_stability)
    (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : P.natDegree = 2) (hlead : 0 < P.leadingCoeff)
    (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ) (u : ℝ) (hu : 0 < u) :
    PRegimeQ b P (fun pp => ForBandsP b P u pp (fun pcs => ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b u ν K → ∀ F : ℕ → ℕ → ℤ → Prop,
        claimPQ_eq9_tmass (pcs ν K) F ≤ (∑ k1 ∈ (pcs ν K).kbox, ∑ k2 ∈ (pcs ν K).kbox,
          (((Finset.range (pcs ν K).xN).filter (fun x : ℕ => ¬ F k1 k2 x)).card : ℝ)) /
          (((pcs ν K).xN : ℝ) * ((pcs ν K).K : ℝ) ^ 2) + C * (pcs ν K).Xr ^ (-c))) := by
  refine pregimeQ_mono (pregimeQ_and (claimPQ_eq9_basic3 b P hd)
    (pregimeQ_and (hst b hb P hd hlead γ hγ D u hu)
      (hms b hb P hd hlead γ hγ D u hu))) ?_
  rintro pp ⟨⟨hη, hηΔ, -, hχ, hχ1⟩, hst, hms⟩ ν1 bands hbands
  obtain ⟨c2, hc2, C2, hC2, ν2, H2⟩ := hst ν1 bands hbands
  obtain ⟨cm, hcm, Cm, hCm, νm, Hm⟩ := hms ν1 bands hbands
  refine ⟨min c2 cm, lt_min hc2 hcm, C2 + Cm, by positivity, max ν2 νm, fun ν hν K hK F => ?_⟩
  exact claimPQ_eq9_transfer_ct ⟨b, P, pp.at b ν K, ν, K, bands ν K⟩ hb hη hηΔ hχ hχ1
    c2 C2 cm Cm hC2 hCm (H2 ν (le_trans (le_max_left _ _) hν) K hK)
    (Hm ν (le_trans (le_max_right _ _) hν) K hK).2 F


/-- the integer numerator of the top `x`-coefficient (degree `d - 1`) of
`k·(d/dx)P(k₁x) + k'·(d/dx)P(k₂x)`. -/
def claimPQ_eq9_topA (P : ℤ[X]) (k k' : ℤ) (k1 k2 : ℕ) : ℤ :=
  k * (derivative (Pk P k1)).coeff (P.natDegree - 1) +
    k' * (derivative (Pk P k2)).coeff (P.natDegree - 1)

theorem claimPQ_eq9_dist1_ndvd (m Bn : ℤ) (hB : 0 < Bn) (hm : ¬ Bn ∣ m) :
    1 / (Bn : ℝ) ≤ dist1 ((m : ℝ) / Bn) := by
  unfold dist1
  set r := round ((m : ℝ) / Bn) with hr
  have hBr : (0 : ℝ) < Bn := by exact_mod_cast hB
  have e : (m : ℝ) / Bn - r = ((m - r * Bn : ℤ) : ℝ) / Bn := by
    push_cast; field_simp
  rw [e, abs_div, abs_of_pos hBr]
  have hne : m - r * Bn ≠ 0 := by
    intro h0
    apply hm
    exact ⟨r, by linarith⟩
  have h1 : (1 : ℝ) ≤ |((m - r * Bn : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hne
  exact div_le_div_of_nonneg_right h1 hBr.le

theorem claimPQ_eq9_natDegree_dPk (P : ℤ[X]) (k : ℕ) :
    (derivative (Pk P k)).natDegree ≤ P.natDegree - 1 := by
  refine (Polynomial.natDegree_derivative_le _).trans ?_
  have h1 : (Pk P k).natDegree ≤ P.natDegree := by
    unfold Pk
    refine (Polynomial.natDegree_comp_le).trans ?_
    have : (Polynomial.C (k : ℤ) * Polynomial.X).natDegree ≤ 1 := by
      refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      simp
    calc P.natDegree * (Polynomial.C (k : ℤ) * Polynomial.X).natDegree ≤ P.natDegree * 1 :=
          Nat.mul_le_mul_left _ this
      _ = P.natDegree := mul_one _
  omega

/-- counting for one good pair `(k₁, k₂)` (top coefficient not divisible by `b^w` after any
multiplier `q ≤ X^ρ`): `poly_arc_count` in `x ∈ [0, 4bX)`. -/
theorem claimPQ_eq9_count_good (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : P.natDegree = 2)
    (θY : ℝ) (hθY : 0 < θY) (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ θ : ℝ, 0 < θ ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ Y : ℝ, ((b : ℝ) ^ ν) ^ θY ≤ Y →
      ∀ (k k' : ℤ) (w : ℕ), (b : ℝ) ^ w ≤ ((b : ℝ) ^ ν) ^ (0.9 : ℝ) → ∀ k1 k2 : ℕ,
        (∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ ((b : ℝ) ^ ν) ^ ρ →
          ¬ ((b : ℤ) ^ w ∣ (q : ℤ) * claimPQ_eq9_topA P k k' k1 k2)) →
        (((Finset.range (4 * b * b ^ ν)).filter (fun x : ℕ => ¬ (Y ^ (-(1 / 4 : ℝ)) ≤
            dist1 (((k : ℝ) * (((derivative (Pk P k1)).eval (x : ℤ) : ℤ) : ℝ) +
              (k' : ℝ) * (((derivative (Pk P k2)).eval (x : ℤ) : ℤ) : ℝ)) / (b : ℝ) ^ w)))).card
            : ℝ) ≤ 16 * ((b : ℝ) ^ ν) ^ (-θ) * ((4 * b * b ^ ν : ℕ) : ℝ) := by
  set h : ℕ := P.natDegree - 1 with hh
  have hh1 : h = 1 := by omega
  obtain ⟨C0, K0, hC0, hK0, hPAC⟩ := H4.poly_arc_count h (by omega)
  have hhR : (h : ℝ) ≤ P.natDegree := by exact_mod_cast (by omega : h ≤ P.natDegree)
  set τ : ℝ := min (min (θY / (1000 * (K0 + P.natDegree))) (1 / (40 * (K0 + P.natDegree))))
    (ρ / (2 * (K0 + 1))) with hτdef
  have hKd : 0 < K0 + P.natDegree := by positivity
  have hτ : 0 < τ := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  have hτ2 : τ * (K0 + h) ≤ 1 / 40 := by
    have h1 : τ ≤ 1 / (40 * (K0 + P.natDegree)) := (min_le_left _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  have hτK : τ * K0 ≤ 1 / 40 := by nlinarith
  have hτρ : τ * (K0 + 1) ≤ ρ / 2 := by
    have h1 : τ ≤ ρ / (2 * (K0 + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  refine ⟨min (θY / 4) (τ / 2), lt_min (by positivity) (by positivity), ?_⟩
  obtain ⟨n1, H1⟩ := claim_eq9_tend b hb τ hτ 2
  obtain ⟨n2, H2⟩ := claim_eq9_tend b hb (1 / 40) (by norm_num) C0
  obtain ⟨n3, H3⟩ := claim_eq9_tend b hb (ρ / 2) (by positivity) C0
  refine ⟨max n1 (max n2 n3), fun ν hν Y hY k k' w hbw k1 k2 hgood => ?_⟩
  set X : ℝ := (b : ℝ) ^ ν with hXdef
  have hX00 : 0 ≤ X := by positivity
  have hXT : 2 ≤ X ^ τ := H1 ν (le_trans (le_max_left _ _) hν)
  have hX1 : 1 < X := by
    by_contra hc
    push_neg at hc
    have := Real.rpow_le_one hX00 hc hτ.le
    linarith
  have hX0 : 0 < X := by linarith
  have hC0X : C0 ≤ X ^ (1 / 40 : ℝ) :=
    H2 ν (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν)
  have hC0ρ : C0 ≤ X ^ (ρ / 2) :=
    H3 ν (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hν)
  set T : ℝ := X ^ τ with hT
  set Hn : ℕ := ⌊X ^ τ⌋₊ with hHn
  have hH1 : 1 ≤ Hn := Nat.le_floor (by push_cast; linarith)
  have hHle : (Hn : ℝ) ≤ X ^ τ := Nat.floor_le (by positivity)
  have hHlt : X ^ τ < Hn + 1 := Nat.lt_floor_add_one _
  set N : ℕ := 4 * b * b ^ ν with hNdef
  have hbR : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hN : (N : ℝ) = 4 * b * X := by rw [hNdef]; push_cast; rfl
  have hNX : 4 * X ≤ (N : ℝ) := by rw [hN]; nlinarith
  have hTK : T ^ K0 = X ^ (τ * K0) := by rw [hT, ← Real.rpow_mul hX0.le]
  have hrp : ∀ e1 e2 : ℝ, e1 ≤ e2 → X ^ e1 ≤ X ^ e2 := fun e1 e2 he =>
    Real.rpow_le_rpow_of_exponent_le hX1.le he
  have hcond1 : C0 * T ^ K0 ≤ N := by
    rw [hTK]
    have a := hrp _ _ hτK
    calc C0 * X ^ (τ * K0) ≤ X ^ (1 / 40 : ℝ) * X ^ (1 / 40 : ℝ) :=
          mul_le_mul hC0X a (by positivity) (by positivity)
      _ = X ^ (1 / 20 : ℝ) := by rw [← Real.rpow_add hX0]; norm_num
      _ ≤ X ^ (1 : ℝ) := hrp _ _ (by norm_num)
      _ ≤ N := by rw [Real.rpow_one]; linarith
  -- coefficients
  set c : ℕ → ℝ := fun i => ((k : ℝ) * (((derivative (Pk P k1)).coeff i : ℤ) : ℝ) +
    (k' : ℝ) * (((derivative (Pk P k2)).coeff i : ℤ) : ℝ)) / (b : ℝ) ^ w with hc
  have hpoly : ∀ x : ℕ, ((k : ℝ) * (((derivative (Pk P k1)).eval (x : ℤ) : ℤ) : ℝ) +
      (k' : ℝ) * (((derivative (Pk P k2)).eval (x : ℤ) : ℤ) : ℝ)) / (b : ℝ) ^ w =
      ∑ i ∈ Finset.range (h + 1), c i * (x : ℝ) ^ i - 0 := by
    intro x
    rw [Polynomial.eval_eq_sum_range' (n := h + 1) (p := derivative (Pk P k1)) (by
      have := claimPQ_eq9_natDegree_dPk P k1; omega)]
    rw [Polynomial.eval_eq_sum_range' (n := h + 1) (p := derivative (Pk P k2)) (by
      have := claimPQ_eq9_natDegree_dPk P k2; omega)]
    push_cast
    rw [sub_zero, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hc]
    ring
  -- Diophantine condition
  have hdio : ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ C0 * T ^ K0 * Hn →
      C0 * T ^ K0 * Hn ^ h / (N : ℝ) ^ h < dist1 (q * c h) := by
    intro q hq1 hq
    have hqX : (q : ℝ) ≤ X ^ ρ := by
      calc (q : ℝ) ≤ C0 * T ^ K0 * Hn := hq
        _ ≤ X ^ (ρ / 2) * X ^ (τ * K0) * X ^ τ := by rw [hTK]; gcongr
        _ = X ^ (ρ / 2 + τ * (K0 + 1)) := by
            rw [← Real.rpow_add hX0, ← Real.rpow_add hX0]; ring_nf
        _ ≤ X ^ ρ := hrp _ _ (by linarith)
    have hnd := hgood q hq1 hqX
    set m : ℤ := (q : ℤ) * claimPQ_eq9_topA P k k' k1 k2 with hm
    set Bn : ℤ := (b : ℤ) ^ w with hBn
    have hBpos : 0 < Bn := by rw [hBn]; positivity
    have hBnR : ((Bn : ℤ) : ℝ) = (b : ℝ) ^ w := by rw [hBn]; push_cast; rfl
    have hd1 := claimPQ_eq9_dist1_ndvd m Bn hBpos hnd
    have heq : (q : ℝ) * c h = (m : ℝ) / (Bn : ℝ) := by
      rw [hBnR, hm, hc]; unfold claimPQ_eq9_topA; push_cast; ring
    rw [heq]
    refine lt_of_lt_of_le ?_ hd1
    have hHh : (Hn : ℝ) ^ h ≤ X ^ (τ * h) := by
      calc (Hn : ℝ) ^ h ≤ (X ^ τ) ^ h := pow_le_pow_left₀ (Nat.cast_nonneg _) hHle h
        _ = X ^ (τ * h) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hX0.le]
    have hNh : X ≤ (N : ℝ) ^ h := by rw [hh1, pow_one]; linarith
    have hlhs : C0 * T ^ K0 * Hn ^ h / (N : ℝ) ^ h ≤ X ^ (-(19 / 20 : ℝ)) := by
      rw [div_le_iff₀ (lt_of_lt_of_le hX0 hNh), hTK]
      calc C0 * X ^ (τ * K0) * (Hn : ℝ) ^ h ≤ X ^ (1 / 40 : ℝ) * X ^ (τ * K0) * X ^ (τ * h) := by
            gcongr
        _ = X ^ (1 / 40 + τ * K0 + τ * h) := by rw [Real.rpow_add hX0, Real.rpow_add hX0]
        _ ≤ X ^ (1 / 20 : ℝ) := hrp _ _ (by nlinarith [hτ2])
        _ = X ^ (-(19 / 20 : ℝ)) * X ^ (1 : ℝ) := by rw [← Real.rpow_add hX0]; norm_num
        _ = X ^ (-(19 / 20 : ℝ)) * X := by rw [Real.rpow_one]
        _ ≤ X ^ (-(19 / 20 : ℝ)) * (N : ℝ) ^ h := by gcongr
    have hlt : X ^ (-(19 / 20 : ℝ)) < X ^ (-(0.9 : ℝ)) :=
      Real.rpow_lt_rpow_of_exponent_lt hX1 (by norm_num)
    have hgeB : X ^ (-(0.9 : ℝ)) ≤ 1 / (Bn : ℝ) := by
      rw [hBnR, Real.rpow_neg hX0.le, one_div]
      exact inv_anti₀ (by positivity) hbw
    linarith
  have hcount := hPAC N Hn T (Y ^ (-(1 / 4 : ℝ))) 0 c hXT hcond1 hH1
    (Real.rpow_nonneg (le_trans (Real.rpow_nonneg hX00 _) hY) _) hdio
  have hsub : ((Finset.range N).filter (fun x : ℕ => ¬ (Y ^ (-(1 / 4 : ℝ)) ≤
      dist1 (((k : ℝ) * (((derivative (Pk P k1)).eval (x : ℤ) : ℤ) : ℝ) +
        (k' : ℝ) * (((derivative (Pk P k2)).eval (x : ℤ) : ℤ) : ℝ)) / (b : ℝ) ^ w)))).card ≤
      ((Finset.range N).filter (fun t : ℕ =>
        dist1 (∑ i ∈ Finset.range (h + 1), c i * (t : ℝ) ^ i - 0) ≤ Y ^ (-(1 / 4 : ℝ)))).card := by
    refine Finset.card_le_card fun x hx => ?_
    simp only [Finset.mem_filter] at hx ⊢
    refine ⟨hx.1, ?_⟩
    rw [← hpoly x]
    push_neg at hx
    exact hx.2.le
  have hsubR := (Nat.cast_le (α := ℝ)).2 hsub
  have hNpos : (0 : ℝ) < N := by linarith
  set θ := min (θY / 4) (τ / 2) with hθ
  have hY0 : 0 < X ^ θY := by positivity
  have hη : Y ^ (-(1 / 4 : ℝ)) ≤ X ^ (-θ) := by
    calc Y ^ (-(1 / 4 : ℝ)) ≤ (X ^ θY) ^ (-(1 / 4 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos hY0 hY (by norm_num)
      _ = X ^ (-(θY / 4)) := by rw [← Real.rpow_mul hX0.le]; ring_nf
      _ ≤ X ^ (-θ) := hrp _ _ (by have := min_le_left (θY / 4) (τ / 2); linarith)
  have hHinv : 8 / ((Hn : ℝ) + 1) ≤ 8 * X ^ (-θ) := by
    have e1 : 8 / ((Hn : ℝ) + 1) ≤ 8 / X ^ τ :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) hHlt.le
    have e2 : 8 / X ^ τ = 8 * X ^ (-τ) := by rw [Real.rpow_neg hX0.le]; ring
    have e3 : X ^ (-τ) ≤ X ^ (-θ) := hrp _ _ (by have := min_le_right (θY / 4) (τ / 2); linarith)
    linarith
  have hlog : 2 * (1 + Real.log Hn) / T ≤ 6 * X ^ (-θ) := by
    have hl := Real.log_le_rpow_div (Nat.cast_nonneg Hn) (by norm_num : (0 : ℝ) < 1 / 2)
    have hs : (Hn : ℝ) ^ (1 / 2 : ℝ) ≤ X ^ (τ / 2) := by
      calc (Hn : ℝ) ^ (1 / 2 : ℝ) ≤ (X ^ τ) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hHle (by norm_num)
        _ = X ^ (τ / 2) := by rw [← Real.rpow_mul hX0.le]; ring_nf
    have h1 : 1 ≤ X ^ (τ / 2) := Real.one_le_rpow hX1.le (by positivity)
    have hTpos : 0 < T := by positivity
    have hsplit : T = X ^ (τ / 2) * X ^ (τ / 2) := by rw [hT, ← Real.rpow_add hX0]; ring_nf
    have e3 : X ^ (-(τ / 2)) ≤ X ^ (-θ) :=
      hrp _ _ (by have := min_le_right (θY / 4) (τ / 2); linarith)
    have e4 : X ^ (-(τ / 2)) * X ^ (τ / 2) = 1 := by
      rw [← Real.rpow_add hX0]; simp
    rw [div_le_iff₀ hTpos, hsplit]
    have : 2 * (1 + Real.log Hn) ≤ 6 * X ^ (τ / 2) := by
      have : Real.log Hn ≤ 2 * X ^ (τ / 2) := by
        calc Real.log Hn ≤ (Hn : ℝ) ^ (1 / 2 : ℝ) / (1 / 2) := hl
          _ ≤ X ^ (τ / 2) / (1 / 2) := by gcongr
          _ = 2 * X ^ (τ / 2) := by ring
      linarith
    have hp : 0 < X ^ (τ / 2) := by positivity
    calc 2 * (1 + Real.log Hn) ≤ 6 * X ^ (τ / 2) := this
      _ = 6 * (X ^ (-(τ / 2)) * X ^ (τ / 2)) * X ^ (τ / 2) := by rw [e4]; ring
      _ ≤ 6 * (X ^ (-θ) * X ^ (τ / 2)) * X ^ (τ / 2) := by gcongr
      _ = 6 * X ^ (-θ) * (X ^ (τ / 2) * X ^ (τ / 2)) := by ring
  have hX : 0 ≤ X ^ (-θ) := by positivity
  calc _ ≤ _ := hsubR
    _ ≤ 2 * Y ^ (-(1 / 4 : ℝ)) * N + 8 * N / ((Hn : ℝ) + 1) + 2 * N * (1 + Real.log Hn) / T :=
        hcount
    _ = (2 * Y ^ (-(1 / 4 : ℝ)) + 8 / ((Hn : ℝ) + 1) + 2 * (1 + Real.log Hn) / T) * N := by
        field_simp
    _ ≤ (2 * X ^ (-θ) + 8 * X ^ (-θ) + 6 * X ^ (-θ)) * N := by gcongr
    _ = 16 * X ^ (-θ) * N := by ring

/-- `g | y^d` forces a fixed divisor `g₂ | y` with `g ≤ g₂^d` (`g₂ = ∏ p^{⌈v_p(g)/d⌉}`). -/
theorem claimPQ_eq9_rootmod (g d : ℕ) (hg : g ≠ 0) (hd : 1 ≤ d) :
    ∃ g2 : ℕ, g2 ≠ 0 ∧ g ≤ g2 ^ d ∧ ∀ y : ℕ, y ≠ 0 → g ∣ y ^ d → g2 ∣ y := by
  have h0 : (fun e : ℕ => (e + d - 1) / d) 0 = 0 := by
    show (0 + d - 1) / d = 0
    exact Nat.div_eq_of_lt (by omega)
  set f : ℕ →₀ ℕ := Finsupp.mapRange (fun e => (e + d - 1) / d) h0 g.factorization with hf
  have hfp : ∀ p, f p = (g.factorization p + d - 1) / d := fun p => by
    simp [hf]
  have hfle : f ≤ g.factorization := by
    intro p
    rw [hfp]
    rcases Nat.eq_zero_or_pos (g.factorization p) with he | he
    · rw [he]; simp; omega
    · refine Nat.div_le_of_le_mul ?_
      obtain ⟨e', he'⟩ : ∃ e', g.factorization p = e' + 1 := ⟨_, (Nat.succ_pred_eq_of_pos he).symm⟩
      rw [he']
      have : e' ≤ d * e' := Nat.le_mul_of_pos_left e' (by omega)
      rw [Nat.mul_succ]
      omega
  have hfac : (f.prod (· ^ ·)).factorization = f :=
    Nat.factorization_prod_pow_eq_self_of_le_factorization hfle
  have hdvdg : f.prod (· ^ ·) ∣ g := Nat.prod_pow_dvd_of_le_factorization hfle
  have hg2 : f.prod (· ^ ·) ≠ 0 := by
    intro h0'; rw [h0'] at hdvdg; exact hg (Nat.eq_zero_of_zero_dvd hdvdg)
  refine ⟨f.prod (· ^ ·), hg2, ?_, ?_⟩
  · refine Nat.le_of_dvd (pow_pos (Nat.pos_of_ne_zero hg2) _) ?_
    rw [← Nat.factorization_le_iff_dvd hg (pow_ne_zero _ hg2), Nat.factorization_pow, hfac]
    intro p
    simp only [Finsupp.smul_apply, smul_eq_mul, hfp]
    have h1 := Nat.div_add_mod (g.factorization p + d - 1) d
    have h2 := Nat.mod_lt (g.factorization p + d - 1) (by omega : 0 < d)
    generalize d * ((g.factorization p + d - 1) / d) = DQ at h1 ⊢
    omega
  · intro y hy hdvd
    rw [← Nat.factorization_le_iff_dvd hg2 hy, hfac]
    intro p
    have := (Nat.factorization_le_iff_dvd hg (pow_ne_zero _ hy)).2 hdvd p
    rw [Nat.factorization_pow] at this
    simp only [Finsupp.smul_apply, smul_eq_mul] at this
    rw [hfp]
    have h3 : (g.factorization p + d - 1) / d < y.factorization p + 1 := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]
      have h4 : (y.factorization p + 1) * d = d * y.factorization p + d := by ring
      rw [h4]
      generalize d * y.factorization p = DV at this ⊢
      omega
    omega

theorem claimPQ_eq9_coeff_top (P : ℤ[X]) (hd : 1 ≤ P.natDegree) (y : ℕ) :
    (derivative (Pk P y)).coeff (P.natDegree - 1) =
      P.leadingCoeff * (P.natDegree : ℤ) * (y : ℤ) ^ P.natDegree := by
  rw [Polynomial.coeff_derivative, Pk, Polynomial.comp_C_mul_X_coeff,
    show P.natDegree - 1 + 1 = P.natDegree by omega, Polynomial.leadingCoeff]
  push_cast
  rw [show ((P.natDegree - 1 : ℕ) : ℤ) + 1 = (P.natDegree : ℤ) by omega]
  ring

/-- bad multipliers for one label (`k' = 0`): `y ∈ [K, 2K)` with `b^w | q·k·d·lead·y^d` for some
`q ≤ X^ρ` have density `≤ C X^{-θ}`. -/
theorem claimPQ_eq9_bad_single (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : 2 ≤ P.natDegree) (u : ℝ)
    (hu : 0 < u) (θY : ℝ) (hθY : 0 < θY) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ θ : ℝ, 0 < θ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ ν : ℕ,
      ∀ K, Kok b u ν K → ∀ Y : ℝ, ((b : ℝ) ^ ν) ^ θY ≤ Y → ∀ (k : ℤ) (w : ℕ),
        k ≠ 0 → |(k : ℝ)| * Y ^ (0.008 : ℝ) ≤ (b : ℝ) ^ w →
        (((Finset.Ico K (2 * K)).filter (fun y : ℕ =>
          ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ ((b : ℝ) ^ ν) ^ ρ ∧
            (b : ℤ) ^ w ∣ (q : ℤ) * (k * (derivative (Pk P y)).coeff (P.natDegree - 1)))).card
            : ℝ) ≤ C * ((b : ℝ) ^ ν) ^ (-θ) * (K : ℝ) := by
  set d := P.natDegree with hdd
  have hd1 : 1 ≤ d := by omega
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hlead0 : P.leadingCoeff ≠ 0 := by
    intro h; rw [Polynomial.leadingCoeff_eq_zero] at h
    have : P.natDegree = 0 := by rw [h, Polynomial.natDegree_zero]
    omega
  set L0 : ℕ := P.leadingCoeff.natAbs * d with hL0
  have hL01 : 1 ≤ L0 := by
    have : 1 ≤ P.leadingCoeff.natAbs := Int.natAbs_pos.2 hlead0
    rw [hL0]; nlinarith
  set a : ℝ := 0.008 * θY with ha
  have ha0 : 0 < a := by positivity
  set ρ : ℝ := a / (4 * d) with hρ
  have hρ0 : 0 < ρ := by positivity
  refine ⟨ρ, hρ0, a / (2 * d), by positivity, 2 * L0, by positivity,
    fun ν K hK Y hY k w hk hkw => ?_⟩
  set X : ℝ := (b : ℝ) ^ ν with hX
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
  have hX1 : 1 ≤ X := one_le_pow₀ hb1
  have hX0 : 0 < X := by linarith
  have hK1 : 1 ≤ K := Kok_one_le hb hu hK
  have hKR : (1 : ℝ) ≤ K := by exact_mod_cast hK1
  have hkabs : (1 : ℝ) ≤ |(k : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hk
  have hYa : X ^ a ≤ Y ^ (0.008 : ℝ) := by
    calc X ^ a = (X ^ θY) ^ (0.008 : ℝ) := by rw [← Real.rpow_mul hX0.le, ha]; ring_nf
      _ ≤ Y ^ (0.008 : ℝ) := Real.rpow_le_rpow (by positivity) hY (by norm_num)
  set Qn : ℕ := ⌊X ^ ρ⌋₊ with hQn
  have hQn : (Qn : ℝ) ≤ X ^ ρ := Nat.floor_le (by positivity)
  set E : ℝ := 2 * (K : ℝ) * (L0 : ℝ) * X ^ (-((a - ρ) / d)) with hE
  -- per multiplier q
  have hper : ∀ q ∈ Finset.Icc 1 Qn, (((Finset.Ico K (2 * K)).filter (fun y : ℕ =>
      (b : ℤ) ^ w ∣ (q : ℤ) * (k * (derivative (Pk P y)).coeff (P.natDegree - 1)))).card : ℝ)
      ≤ E := by
    intro q hq
    have hq1 : 1 ≤ q := (Finset.mem_Icc.1 hq).1
    have hqX : (q : ℝ) ≤ X ^ ρ := le_trans (by exact_mod_cast (Finset.mem_Icc.1 hq).2) hQn
    set A : ℕ := q * k.natAbs * L0 with hA
    have hA1 : 1 ≤ A := by
      have : 1 ≤ k.natAbs := Int.natAbs_pos.2 hk
      rw [hA]; have := Nat.mul_le_mul (Nat.mul_le_mul hq1 this) hL01; simpa using this
    set g : ℕ := b ^ w with hg
    have hg0 : g ≠ 0 := by rw [hg]; positivity
    set c : ℕ := Nat.gcd g A with hc
    have hc0 : 0 < c := Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hg0)
    set g1 : ℕ := g / c with hg1
    have hg1c : g1 * c = g := Nat.div_mul_cancel (Nat.gcd_dvd_left g A)
    have hg10 : g1 ≠ 0 := by intro h; rw [h, zero_mul] at hg1c; exact hg0 hg1c.symm
    obtain ⟨g2, hg20, hg2d, hg2y⟩ := claimPQ_eq9_rootmod g1 d hg10 hd1
    -- lower bound for g1
    have hcA : (c : ℝ) ≤ A := by exact_mod_cast Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right g A)
    have hAR : (A : ℝ) ≤ X ^ ρ * |(k : ℝ)| * L0 := by
      have hkn : ((k.natAbs : ℕ) : ℝ) = |(k : ℝ)| := by
        rw [Nat.cast_natAbs, Int.cast_abs]
      rw [hA]; push_cast
      rw [hkn]
      gcongr
    have hgR : ((g : ℕ) : ℝ) = (b : ℝ) ^ w := by rw [hg]; push_cast; rfl
    have hg1R : X ^ (a - ρ) / L0 ≤ (g1 : ℝ) := by
      have e1 : (g1 : ℝ) * c = (b : ℝ) ^ w := by rw [← hgR]; exact_mod_cast hg1c
      have hcpos : (0 : ℝ) < c := by exact_mod_cast hc0
      have hL0R : (0 : ℝ) < L0 := by exact_mod_cast hL01
      have e2 : |(k : ℝ)| * X ^ a ≤ (g1 : ℝ) * c := by
        rw [e1]; refine le_trans ?_ hkw; gcongr
      have e3 : (g1 : ℝ) * c ≤ (g1 : ℝ) * (X ^ ρ * |(k : ℝ)| * L0) := by
        gcongr; exact hcA.trans hAR
      have e4 : X ^ (a - ρ) * X ^ ρ = X ^ a := by rw [← Real.rpow_add hX0]; ring_nf
      rw [div_le_iff₀ hL0R]
      have hXρ : 0 < X ^ ρ := by positivity
      have : |(k : ℝ)| * X ^ ρ * (X ^ (a - ρ)) ≤ |(k : ℝ)| * X ^ ρ * ((g1 : ℝ) * L0) := by
        nlinarith
      have hkρ : 0 < |(k : ℝ)| * X ^ ρ := by positivity
      exact le_of_mul_le_mul_left this hkρ
    have hg2R : (X ^ (a - ρ) / L0) ^ ((d : ℝ)⁻¹) ≤ (g2 : ℝ) := by
      have h1 : (X ^ (a - ρ) / L0) ≤ (g2 : ℝ) ^ d :=
        hg1R.trans (by exact_mod_cast hg2d)
      have h2 := Real.rpow_le_rpow (by positivity) h1 (by positivity : (0 : ℝ) ≤ (d : ℝ)⁻¹)
      rwa [Real.pow_rpow_inv_natCast (Nat.cast_nonneg _) (by omega)] at h2
    have hg2pos : (0 : ℝ) < g2 := by exact_mod_cast Nat.pos_of_ne_zero hg20
    -- the count
    have hsub : (Finset.Ico K (2 * K)).filter (fun y : ℕ =>
        (b : ℤ) ^ w ∣ (q : ℤ) * (k * (derivative (Pk P y)).coeff (P.natDegree - 1))) ⊆
        (Finset.Ioc 0 (2 * K)).filter (fun y => g2 ∣ y) := by
      intro y hy
      simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Ioc] at hy ⊢
      obtain ⟨⟨hy1, hy2⟩, hdv⟩ := hy
      refine ⟨⟨by omega, by omega⟩, hg2y y (by omega) ?_⟩
      rw [claimPQ_eq9_coeff_top P (by omega) y] at hdv
      have hdvN : g ∣ A * y ^ d := by
        have := Int.natAbs_dvd_natAbs.2 hdv
        rw [hg]
        have e : ((q : ℤ) * (k * (P.leadingCoeff * (d : ℤ) * (y : ℤ) ^ d))).natAbs =
            A * y ^ d := by
          rw [hA, hL0]; simp [Int.natAbs_mul, Int.natAbs_pow]; ring
        rw [e] at this
        simpa [Int.natAbs_pow] using this
      -- divide by the gcd
      obtain ⟨A1, hA1e⟩ := Nat.gcd_dvd_right g A
      have hcop : Nat.Coprime g1 A1 := by
        have := Nat.coprime_div_gcd_div_gcd (m := g) (n := A) hc0
        have hA1' : A / c = A1 := by
          rw [show A = c * A1 from hA1e]; exact Nat.mul_div_cancel_left _ hc0
        rw [hA1'] at this
        exact this
      have h1 : g1 * c ∣ (A1 * y ^ d) * c := by
        rw [hg1c]
        have : A * y ^ d = (A1 * y ^ d) * c := by
          rw [show A = c * A1 from hA1e]; ring
        rw [← this]; exact hdvN
      have h2 : g1 ∣ A1 * y ^ d := Nat.dvd_of_mul_dvd_mul_right hc0 h1
      exact hcop.dvd_of_dvd_mul_left h2
    have hcnt := Finset.card_le_card hsub
    rw [Nat.Ioc_filter_dvd_card_eq_div] at hcnt
    have hcntR : (((Finset.Ico K (2 * K)).filter (fun y : ℕ =>
        (b : ℤ) ^ w ∣ (q : ℤ) * (k * (derivative (Pk P y)).coeff (P.natDegree - 1)))).card : ℝ)
        ≤ 2 * (K : ℝ) / g2 := by
      refine le_trans ((Nat.cast_le (α := ℝ)).2 hcnt) ?_
      rw [le_div_iff₀ hg2pos]
      have := Nat.div_mul_le_self (2 * K) g2
      exact_mod_cast this
    refine hcntR.trans ?_
    -- 2K/g2 ≤ E
    have hL0R : (1 : ℝ) ≤ L0 := by exact_mod_cast hL01
    have e5 : (X ^ (a - ρ) / L0) ^ ((d : ℝ)⁻¹) =
        X ^ ((a - ρ) / d) / (L0 : ℝ) ^ ((d : ℝ)⁻¹) := by
      rw [Real.div_rpow (by positivity) (by positivity), ← Real.rpow_mul hX0.le]; ring_nf
    have e6 : (L0 : ℝ) ^ ((d : ℝ)⁻¹) ≤ L0 :=
      Real.rpow_le_self_of_one_le hL0R (by
        rw [inv_le_one₀ (by positivity)]; exact_mod_cast hd1)
    have hpos : 0 < X ^ ((a - ρ) / d) / (L0 : ℝ) ^ ((d : ℝ)⁻¹) := by positivity
    rw [div_le_iff₀ hg2pos, hE]
    have hneg : X ^ (-((a - ρ) / d)) * X ^ ((a - ρ) / d) = 1 := by
      rw [← Real.rpow_add hX0]; simp
    calc 2 * (K : ℝ) = 2 * (K : ℝ) * (X ^ (-((a - ρ) / d)) * X ^ ((a - ρ) / d)) := by
          rw [hneg, mul_one]
      _ = 2 * (K : ℝ) * X ^ (-((a - ρ) / d)) *
          ((X ^ ((a - ρ) / d) / (L0 : ℝ) ^ ((d : ℝ)⁻¹)) * (L0 : ℝ) ^ ((d : ℝ)⁻¹)) := by
          field_simp
      _ ≤ 2 * (K : ℝ) * X ^ (-((a - ρ) / d)) * ((g2 : ℝ) * L0) := by
          gcongr
          · exact e5 ▸ hg2R
      _ = _ := by ring
  -- union over q
  have hsubU : (Finset.Ico K (2 * K)).filter (fun y : ℕ =>
      ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ X ^ ρ ∧
        (b : ℤ) ^ w ∣ (q : ℤ) * (k * (derivative (Pk P y)).coeff (P.natDegree - 1))) ⊆
      (Finset.Icc 1 Qn).biUnion (fun q => (Finset.Ico K (2 * K)).filter (fun y : ℕ =>
        (b : ℤ) ^ w ∣ (q : ℤ) * (k * (derivative (Pk P y)).coeff (P.natDegree - 1)))) := by
    intro y hy
    simp only [Finset.mem_filter] at hy
    obtain ⟨hy, q, hq1, hqX, hdv⟩ := hy
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨q, ⟨hq1, Nat.le_floor hqX⟩, hy, hdv⟩
  have hU := (Finset.card_le_card hsubU).trans Finset.card_biUnion_le
  have hUR : (((Finset.Ico K (2 * K)).filter (fun y : ℕ =>
      ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ X ^ ρ ∧
        (b : ℤ) ^ w ∣ (q : ℤ) * (k * (derivative (Pk P y)).coeff (P.natDegree - 1)))).card : ℝ)
      ≤ (Qn : ℝ) * E := by
    refine le_trans ((Nat.cast_le (α := ℝ)).2 hU) ?_
    push_cast
    refine (Finset.sum_le_sum hper).trans ?_
    rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    push_cast
    simp
  refine hUR.trans ?_
  have hE0 : 0 ≤ E := by positivity
  have hexp : X ^ ρ * X ^ (-((a - ρ) / d)) ≤ X ^ (-(a / (2 * d))) := by
    rw [← Real.rpow_add hX0]
    refine Real.rpow_le_rpow_of_exponent_le hX1 ?_
    have hd0 : (0 : ℝ) < d := by linarith
    rw [hρ]
    rw [show a / (4 * d) + -((a - a / (4 * d)) / d) = a / d * (1 / 4 - 1 + 1 / (4 * d)) by
      field_simp; ring]
    rw [show -(a / (2 * d)) = a / d * (-(1 / 2)) by ring]
    have had : 0 ≤ a / d := by positivity
    have h4 : 1 / (4 * (d : ℝ)) ≤ 1 / 8 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    nlinarith
  calc (Qn : ℝ) * E ≤ X ^ ρ * E := by gcongr
    _ = 2 * L0 * (X ^ ρ * X ^ (-((a - ρ) / d))) * K := by rw [hE]; ring
    _ ≤ 2 * L0 * X ^ (-(a / (2 * d))) * K := by gcongr
    _ = _ := by push_cast; ring


/-! ### Pairs with `m ∣ y² - y'²` (for the two-label bad pairs at `d = 2`) -/

theorem claimPQ_eq9_mult_card (r N : ℕ) (hr : 1 ≤ r) :
    (((Finset.range N).filter (fun s => r ∣ s)).card : ℝ) ≤ (N : ℝ) / r + 1 := by
  have h1 : ((Finset.range N).filter (fun s => r ∣ s)).card ≤ (Finset.range (N / r + 1)).card := by
    refine Finset.card_le_card_of_injOn (fun s => s / r) (fun s hs => ?_) (fun s hs s' hs' h => ?_)
    · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hs ⊢
      have : s / r ≤ N / r := Nat.div_le_div_right hs.1.le
      omega
    · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hs hs'
      have e1 := Nat.div_mul_cancel hs.2
      have e2 := Nat.div_mul_cancel hs'.2
      simp only at h
      rw [← e1, ← e2, h]
  rw [Finset.card_range] at h1
  have h2 : ((N / r : ℕ) : ℝ) ≤ (N : ℝ) / r := Nat.cast_div_le
  calc _ ≤ ((N / r + 1 : ℕ) : ℝ) := by exact_mod_cast h1
    _ ≤ _ := by push_cast; linarith

theorem claimPQ_eq9_mult_card_gcd (m a N : ℕ) (hm : 1 ≤ m) (ha : 1 ≤ a) :
    (((Finset.range N).filter (fun s => m ∣ a * s)).card : ℝ) ≤
      (N : ℝ) * (Nat.gcd m a : ℝ) / m + 1 := by
  set g := Nat.gcd m a with hg
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
  have hgm : g ∣ m := Nat.gcd_dvd_left m a
  have hga : g ∣ a := Nat.gcd_dvd_right m a
  have hr : 1 ≤ m / g := Nat.div_pos (Nat.le_of_dvd (by omega) hgm) hg0
  have hsub : (Finset.range N).filter (fun s => m ∣ a * s) ⊆
      (Finset.range N).filter (fun s => m / g ∣ s) := by
    intro s hs
    simp only [Finset.mem_filter] at hs ⊢
    refine ⟨hs.1, ?_⟩
    have hcop : Nat.Coprime (m / g) (a / g) := Nat.coprime_div_gcd_div_gcd hg0
    have h1 : m / g ∣ a / g * s := by
      obtain ⟨c, hc⟩ := hs.2
      refine ⟨c, ?_⟩
      have e1 : m = g * (m / g) := (Nat.mul_div_cancel' hgm).symm
      have e2 : a = g * (a / g) := (Nat.mul_div_cancel' hga).symm
      have : g * (a / g * s) = g * (m / g * c) := by
        calc g * (a / g * s) = (g * (a / g)) * s := by ring
          _ = a * s := by rw [← e2]
          _ = m * c := hc
          _ = g * (m / g * c) := by rw [← mul_assoc, ← e1]
      exact Nat.eq_of_mul_eq_mul_left hg0 this
    exact (Nat.Coprime.dvd_mul_left hcop).1 h1
  have hc := (Nat.cast_le (α := ℝ)).2 (Finset.card_le_card hsub)
  refine hc.trans ((claimPQ_eq9_mult_card (m / g) N hr).trans (le_of_eq ?_))
  have hmR : ((m / g : ℕ) : ℝ) = (m : ℝ) / g := Nat.cast_div hgm (by exact_mod_cast hg0.ne')
  have hg0R : (0 : ℝ) < g := by exact_mod_cast hg0
  have hm0R : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  rw [hmR]
  field_simp

theorem claimPQ_eq9_gcd_sum (m K : ℕ) (hm : 1 ≤ m) :
    (∑ a ∈ Finset.range K, (Nat.gcd m a : ℝ)) ≤ (m.divisors.card : ℝ) * ((K : ℝ) + m) := by
  have h1 : ∀ a ∈ Finset.range K, (Nat.gcd m a : ℝ) ≤
      ∑ g ∈ m.divisors, (if g ∣ a then (g : ℝ) else 0) := by
    intro a _
    have hmem : Nat.gcd m a ∈ m.divisors :=
      Nat.mem_divisors.2 ⟨Nat.gcd_dvd_left m a, by omega⟩
    have := Finset.single_le_sum (f := fun g => if g ∣ a then (g : ℝ) else 0)
      (fun g _ => by split_ifs <;> positivity) hmem
    simpa [Nat.gcd_dvd_right m a] using this
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_comm]
  have h2 : ∀ g ∈ m.divisors, (∑ a ∈ Finset.range K, (if g ∣ a then (g : ℝ) else 0)) ≤
      (K : ℝ) + m := by
    intro g hg
    have hg1 : 1 ≤ g := Nat.pos_of_mem_divisors hg
    have hgm : g ≤ m := Nat.divisor_le hg
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hc := claimPQ_eq9_mult_card g K hg1
    have hg0 : (0 : ℝ) < g := by exact_mod_cast hg1
    have hgmR : (g : ℝ) ≤ m := by exact_mod_cast hgm
    calc _ ≤ ((K : ℝ) / g + 1) * g := mul_le_mul_of_nonneg_right hc hg0.le
      _ = K + g := by field_simp
      _ ≤ _ := by linarith
  calc _ ≤ ∑ g ∈ m.divisors, ((K : ℝ) + m) := Finset.sum_le_sum h2
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]


theorem claimPQ_eq9_npair_gt (m K : ℕ) (hm : 1 ≤ m) :
    ((((Finset.Ico K (2 * K)) ×ˢ (Finset.Ico K (2 * K))).filter (fun p : ℕ × ℕ =>
      p.2 < p.1 ∧ (m : ℤ) ∣ (p.1 : ℤ) ^ 2 - (p.2 : ℤ) ^ 2)).card : ℝ) ≤
      K + 4 * (m.divisors.card : ℝ) * ((K : ℝ) ^ 2 / m + K) := by
  set T := ((Finset.Ico 1 K) ×ˢ (Finset.range (4 * K))).filter (fun p : ℕ × ℕ => m ∣ p.1 * p.2)
    with hT
  have h1 : (((Finset.Ico K (2 * K)) ×ˢ (Finset.Ico K (2 * K))).filter (fun p : ℕ × ℕ =>
      p.2 < p.1 ∧ (m : ℤ) ∣ (p.1 : ℤ) ^ 2 - (p.2 : ℤ) ^ 2)).card ≤ T.card := by
    refine Finset.card_le_card_of_injOn (fun p => (p.1 - p.2, p.1 + p.2)) (fun p hp => ?_)
      (fun p hp p' hp' h => ?_)
    · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at hp
      simp only [hT, Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico,
        Finset.mem_range]
      obtain ⟨⟨⟨a1, a2⟩, b1, b2⟩, hlt, hdv⟩ := hp
      refine ⟨⟨⟨by omega, by omega⟩, by omega⟩, ?_⟩
      have e : (p.1 : ℤ) ^ 2 - (p.2 : ℤ) ^ 2 = (((p.1 - p.2) * (p.1 + p.2) : ℕ) : ℤ) := by
        push_cast [Nat.cast_sub hlt.le]; ring
      rw [e] at hdv
      exact Int.natCast_dvd_natCast.1 hdv
    · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at hp hp'
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, h2⟩ := h
      have := hp.2.1; have := hp'.2.1
      ext <;> omega
  have h2 : (T.card : ℝ) = ∑ a ∈ Finset.Ico 1 K,
      (((Finset.range (4 * K)).filter (fun s => m ∣ a * s)).card : ℝ) := by
    rw [hT, Finset.card_filter, Finset.sum_product]
    push_cast
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.card_filter]
    push_cast
    rfl
  have h3 : ∀ a ∈ Finset.Ico 1 K, (((Finset.range (4 * K)).filter (fun s => m ∣ a * s)).card : ℝ)
      ≤ ((4 * K : ℕ) : ℝ) * (Nat.gcd m a : ℝ) / m + 1 := fun a ha =>
    claimPQ_eq9_mult_card_gcd m a (4 * K) hm (Finset.mem_Ico.1 ha).1
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have h4 : ∑ a ∈ Finset.Ico 1 K, (Nat.gcd m a : ℝ) ≤ ∑ a ∈ Finset.range K, (Nat.gcd m a : ℝ) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
    intro a ha
    simp only [Finset.mem_Ico, Finset.mem_range] at ha ⊢
    omega
  have h5 := claimPQ_eq9_gcd_sum m K hm
  have hKc : ((Finset.Ico 1 K).card : ℝ) ≤ K := by
    rw [Nat.card_Ico]; exact_mod_cast (by omega : K - 1 ≤ K)
  have hτ0 : (0 : ℝ) ≤ (m.divisors.card : ℝ) := by positivity
  calc _ ≤ (T.card : ℝ) := by exact_mod_cast h1
    _ = _ := h2
    _ ≤ ∑ a ∈ Finset.Ico 1 K, (((4 * K : ℕ) : ℝ) * (Nat.gcd m a : ℝ) / m + 1) :=
        Finset.sum_le_sum h3
    _ = ((4 * K : ℕ) : ℝ) / m * ∑ a ∈ Finset.Ico 1 K, (Nat.gcd m a : ℝ) +
          ((Finset.Ico 1 K).card : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one]
        congr 1
        refine Finset.sum_congr rfl fun a _ => ?_
        ring
    _ ≤ ((4 * K : ℕ) : ℝ) / m * ((m.divisors.card : ℝ) * ((K : ℝ) + m)) + K := by
        gcongr
        exact h4.trans h5
    _ = _ := by push_cast; field_simp; ring

theorem claimPQ_eq9_npair (m K : ℕ) (hm : 1 ≤ m) :
    ((((Finset.Ico K (2 * K)) ×ˢ (Finset.Ico K (2 * K))).filter (fun p : ℕ × ℕ =>
      (m : ℤ) ∣ (p.1 : ℤ) ^ 2 - (p.2 : ℤ) ^ 2)).card : ℝ) ≤
      3 * K + 8 * (m.divisors.card : ℝ) * ((K : ℝ) ^ 2 / m + K) := by
  set I := Finset.Ico K (2 * K) with hI
  set F := (I ×ˢ I).filter (fun p : ℕ × ℕ => (m : ℤ) ∣ (p.1 : ℤ) ^ 2 - (p.2 : ℤ) ^ 2) with hF
  set D := F.filter (fun p : ℕ × ℕ => p.1 = p.2) with hD
  set G := (I ×ˢ I).filter (fun p : ℕ × ℕ => p.2 < p.1 ∧ (m : ℤ) ∣ (p.1 : ℤ) ^ 2 - (p.2 : ℤ) ^ 2)
    with hG
  set Lt := (I ×ˢ I).filter (fun p : ℕ × ℕ => p.1 < p.2 ∧
    (m : ℤ) ∣ (p.1 : ℤ) ^ 2 - (p.2 : ℤ) ^ 2) with hLt
  have hsplit : F ⊆ D ∪ (G ∪ Lt) := by
    intro p hp
    simp only [hF, hD, hG, hLt, Finset.mem_filter, Finset.mem_union] at hp ⊢
    rcases lt_trichotomy p.1 p.2 with h | h | h
    · exact Or.inr (Or.inr ⟨hp.1, h, hp.2⟩)
    · exact Or.inl ⟨hp, h⟩
    · exact Or.inr (Or.inl ⟨hp.1, h, hp.2⟩)
  have hDc : D.card ≤ K := by
    have : D.card ≤ I.card := by
      refine Finset.card_le_card_of_injOn (fun p => p.1) (fun p hp => ?_) (fun p hp p' hp' h => ?_)
      · simp only [hD, hF, Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp
        exact hp.1.1.1
      · simp only [hD, hF, Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp hp'
        simp only at h
        ext
        · exact h
        · rw [← hp.2, ← hp'.2, h]
    rw [hI, Nat.card_Ico] at this
    omega
  have hLc : Lt.card ≤ G.card := by
    refine Finset.card_le_card_of_injOn (fun p => (p.2, p.1)) (fun p hp => ?_)
      (fun p hp p' hp' h => ?_)
    · simp only [hLt, hG, Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp ⊢
      refine ⟨⟨hp.1.2, hp.1.1⟩, hp.2.1, ?_⟩
      have := hp.2.2
      rw [show (p.2 : ℤ) ^ 2 - (p.1 : ℤ) ^ 2 = -((p.1 : ℤ) ^ 2 - (p.2 : ℤ) ^ 2) by ring]
      exact (dvd_neg).2 this
    · simp only [Prod.mk.injEq] at h
      ext
      · exact h.2
      · exact h.1
  have hGc := claimPQ_eq9_npair_gt m K hm
  have hc := (Finset.card_le_card hsplit).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le G Lt) D.card))
  have hcR : (F.card : ℝ) ≤ D.card + (G.card + Lt.card) := by exact_mod_cast hc
  have hDR : (D.card : ℝ) ≤ K := by exact_mod_cast hDc
  have hLR : (Lt.card : ℝ) ≤ G.card := by exact_mod_cast hLc
  have hGR : (G.card : ℝ) ≤ K + 4 * (m.divisors.card : ℝ) * ((K : ℝ) ^ 2 / m + K) := hGc
  linarith


theorem claimPQ_eq9_topA_two (P : ℤ[X]) (hd : P.natDegree = 2) (k k' : ℤ) (k1 k2 : ℕ) :
    claimPQ_eq9_topA P k k' k1 k2 = 2 * P.leadingCoeff * (k * (k1 : ℤ) ^ 2 + k' * (k2 : ℤ) ^ 2) := by
  unfold claimPQ_eq9_topA
  rw [claimPQ_eq9_coeff_top P (by omega) k1, claimPQ_eq9_coeff_top P (by omega) k2, hd]
  push_cast
  ring

theorem claimPQ_eq9_div_gcd (n t z : ℕ) (hn : 0 < n) (h : n ∣ t * z) : n / Nat.gcd n t ∣ z := by
  set g := Nat.gcd n t with hg
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_left _ hn
  have hgn : g ∣ n := Nat.gcd_dvd_left n t
  have hgt : g ∣ t := Nat.gcd_dvd_right n t
  have hcop : Nat.Coprime (n / g) (t / g) := Nat.coprime_div_gcd_div_gcd hg0
  have h1 : n / g ∣ t / g * z := by
    obtain ⟨c, hc⟩ := h
    refine ⟨c, ?_⟩
    have e1 : n = g * (n / g) := (Nat.mul_div_cancel' hgn).symm
    have e2 : t = g * (t / g) := (Nat.mul_div_cancel' hgt).symm
    have : g * (t / g * z) = g * (n / g * c) := by
      calc g * (t / g * z) = (g * (t / g)) * z := by ring
        _ = t * z := by rw [← e2]
        _ = n * c := hc
        _ = g * (n / g * c) := by rw [← mul_assoc, ← e1]
    exact Nat.eq_of_mul_eq_mul_left hg0 this
  exact (Nat.Coprime.dvd_mul_left hcop).1 h1

/-- for fixed `q, k₁`, any two admissible `k₂, k₂'` satisfy `m ∣ k₂² - k₂'²`. -/
theorem claimPQ_eq9_S_sq (P : ℤ[X]) (hd : P.natDegree = 2) (b w q : ℕ) (hb : 2 ≤ b)
    (k k' : ℤ) (K k1 : ℕ) :
    ((((Finset.Ico K (2 * K)).filter (fun k2 : ℕ =>
        (b : ℤ) ^ w ∣ (q : ℤ) * claimPQ_eq9_topA P k k' k1 k2)).card : ℝ)) ^ 2 ≤
      ((((Finset.Ico K (2 * K)) ×ˢ (Finset.Ico K (2 * K))).filter (fun p : ℕ × ℕ =>
        ((b ^ w / Nat.gcd (b ^ w) ((q : ℤ) * (2 * P.leadingCoeff * k')).natAbs : ℕ) : ℤ) ∣
          (p.1 : ℤ) ^ 2 - (p.2 : ℤ) ^ 2)).card : ℝ) := by
  set S := (Finset.Ico K (2 * K)).filter (fun k2 : ℕ =>
        (b : ℤ) ^ w ∣ (q : ℤ) * claimPQ_eq9_topA P k k' k1 k2) with hS
  set T : ℤ := (q : ℤ) * (2 * P.leadingCoeff * k') with hT
  have hsub : S ×ˢ S ⊆ ((Finset.Ico K (2 * K)) ×ˢ (Finset.Ico K (2 * K))).filter
      (fun p : ℕ × ℕ => ((b ^ w / Nat.gcd (b ^ w) T.natAbs : ℕ) : ℤ) ∣
        (p.1 : ℤ) ^ 2 - (p.2 : ℤ) ^ 2) := by
    intro p hp
    simp only [hS, Finset.mem_product, Finset.mem_filter] at hp ⊢
    obtain ⟨⟨h1, d1⟩, h2, d2⟩ := hp
    refine ⟨⟨h1, h2⟩, ?_⟩
    have hdiff : (b : ℤ) ^ w ∣ T * ((p.1 : ℤ) ^ 2 - (p.2 : ℤ) ^ 2) := by
      have := dvd_sub d1 d2
      rw [claimPQ_eq9_topA_two P hd, claimPQ_eq9_topA_two P hd] at this
      convert this using 1
      rw [hT]; ring
    have hnat : b ^ w ∣ T.natAbs * ((p.1 : ℤ) ^ 2 - (p.2 : ℤ) ^ 2).natAbs := by
      have := Int.natAbs_dvd_natAbs.2 hdiff
      rw [Int.natAbs_mul] at this
      have e : ((b : ℤ) ^ w).natAbs = b ^ w := by
        rw [Int.natAbs_pow]; rfl
      rwa [e] at this
    have hm := claimPQ_eq9_div_gcd (b ^ w) T.natAbs _ (by positivity) hnat
    exact Int.ofNat_dvd_left.2 hm
  have hc := Finset.card_le_card hsub
  rw [Finset.card_product] at hc
  have : ((S.card : ℝ)) ^ 2 = ((S.card * S.card : ℕ) : ℝ) := by push_cast; ring
  rw [this]
  exact_mod_cast hc

set_option maxHeartbeats 1000000 in
/-- bad pairs when both multipliers are nonzero, `d = 2`: for fixed `q, k₁` any two admissible
`k₂, k₂'` satisfy `m ∣ k₂² - k₂'²` with `m ≥ b^w/|2 q lead k'| ≥ Y^{.008}/(2 q |lead|)`
(`claimPQ_eq9_S_sq`), so their number is `≤ √(#{m ∣ y² - y'²}) ≤ √(3K + 8τ(m)(K²/m + K))`
(`claimPQ_eq9_npair`); the divisor bound `τ(m) ≪ m^ε` finishes. -/
theorem claimPQ_eq9_badpairs_both (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : P.natDegree = 2) (u : ℝ)
    (hu : 0 < u) (θY : ℝ) (hθY : 0 < θY) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ θ : ℝ, 0 < θ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
      ∀ K, Kok b u ν K → ∀ Y : ℝ, ((b : ℝ) ^ ν) ^ θY ≤ Y → ∀ (k k' : ℤ) (w : ℕ),
        k ≠ 0 → k' ≠ 0 → (|(k : ℝ)| + |(k' : ℝ)|) * Y ^ (0.008 : ℝ) ≤ (b : ℝ) ^ w →
        (b : ℝ) ^ w ≤ ((b : ℝ) ^ ν) ^ (0.9 : ℝ) →
        ((((Finset.Ico K (2 * K)) ×ˢ (Finset.Ico K (2 * K))).filter (fun p : ℕ × ℕ =>
          ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ ((b : ℝ) ^ ν) ^ ρ ∧
            (b : ℤ) ^ w ∣ (q : ℤ) * claimPQ_eq9_topA P k k' p.1 p.2)).card : ℝ)
          ≤ C * ((b : ℝ) ^ ν) ^ (-θ) * (K : ℝ) ^ 2 := by
  set σ : ℝ := min u (0.008 * θY) with hσ
  have hσ0 : 0 < σ := lt_min hu (by positivity)
  have hσu : σ ≤ u := min_le_left _ _
  have hσY : σ ≤ 0.008 * θY := min_le_right _ _
  obtain ⟨Cτ, hCτ, Hτ⟩ := H4.tau_bound (σ / 16) (by positivity)
  set L : ℝ := |(P.leadingCoeff : ℝ)| with hL
  have hL0 : 0 ≤ L := abs_nonneg _
  set C1 : ℝ := 3 + 8 * Cτ * (2 * L + 1) with hC1
  have hC10 : 0 ≤ C1 := by positivity
  refine ⟨σ / 16, by positivity, 3 * σ / 8, by positivity, Real.sqrt C1, Real.sqrt_nonneg _, 0,
    fun ν _ K hK Y hY k k' w hk hk' hkw hbw => ?_⟩
  set X : ℝ := (b : ℝ) ^ ν with hXdef
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
  have hX1 : 1 ≤ X := one_le_pow₀ hb1
  have hX0 : 0 < X := by linarith
  have hXa : ∀ a c : ℝ, a ≤ c → X ^ a ≤ X ^ c := fun a c h =>
    Real.rpow_le_rpow_of_exponent_le hX1 h
  have hK1 : 1 ≤ K := Kok_one_le hb hu hK
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK1
  have hKu : X ^ u ≤ (K : ℝ) := hK.1
  -- `K ≤ K² X^{-σ}`
  have hKK : (K : ℝ) ≤ (K : ℝ) ^ 2 * X ^ (-σ) := by
    have h1 : X ^ σ ≤ (K : ℝ) := (hXa _ _ hσu).trans hKu
    have h2 : X ^ σ * X ^ (-σ) = 1 := by rw [← Real.rpow_add hX0]; simp
    have h3 : 0 ≤ X ^ (-σ) := by positivity
    calc (K : ℝ) = K * (X ^ σ * X ^ (-σ)) := by rw [h2, mul_one]
      _ = K * X ^ σ * X ^ (-σ) := by ring
      _ ≤ K * K * X ^ (-σ) := by gcongr
      _ = (K : ℝ) ^ 2 * X ^ (-σ) := by ring
  -- `|k'| X^{.008 θY} ≤ b^w`
  have hY0 : 0 < Y := lt_of_lt_of_le (by positivity) hY
  have hYp : X ^ (0.008 * θY) ≤ Y ^ (0.008 : ℝ) := by
    have := Real.rpow_le_rpow (by positivity) hY (by norm_num : (0 : ℝ) ≤ 0.008)
    rwa [← Real.rpow_mul hX0.le, mul_comm] at this
  have hk'w : |(k' : ℝ)| * X ^ (0.008 * θY) ≤ (b : ℝ) ^ w := by
    have h1 : |(k' : ℝ)| * Y ^ (0.008 : ℝ) ≤ (b : ℝ) ^ w := by
      have : 0 ≤ |(k : ℝ)| * Y ^ (0.008 : ℝ) := by positivity
      nlinarith
    exact (mul_le_mul_of_nonneg_left hYp (abs_nonneg _)).trans h1
  have hbw0 : (0 : ℝ) < (b : ℝ) ^ w := by positivity
  -- the per-`(q, k₁)` bound
  set R : ℝ := Real.sqrt C1 * K * X ^ (-(7 * σ / 16)) with hR
  have hR0 : 0 ≤ R := by positivity
  set I := Finset.Ico K (2 * K) with hI
  have hIc : I.card = K := by rw [hI, Nat.card_Ico]; omega
  have hper : ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ X ^ (σ / 16) → ∀ k1 : ℕ,
      (((I.filter (fun k2 : ℕ => (b : ℤ) ^ w ∣ (q : ℤ) * claimPQ_eq9_topA P k k' k1 k2)).card
        : ℝ)) ≤ R := by
    intro q hq hqX k1
    set T : ℤ := (q : ℤ) * (2 * P.leadingCoeff * k') with hT
    have hlead0 : P.leadingCoeff ≠ 0 := by
      intro h; rw [Polynomial.leadingCoeff_eq_zero] at h; rw [h] at hd; simp at hd
    have hT0 : T ≠ 0 := by
      rw [hT]
      exact mul_ne_zero (by exact_mod_cast (by omega : q ≠ 0))
        (mul_ne_zero (mul_ne_zero two_ne_zero hlead0) hk')
    set g := Nat.gcd (b ^ w) T.natAbs with hg
    set m := b ^ w / g with hm
    have hbwpos : 0 < b ^ w := by positivity
    have hg0 : 0 < g := Nat.gcd_pos_of_pos_left _ hbwpos
    have hgb : g ∣ b ^ w := Nat.gcd_dvd_left _ _
    have hgT : g ≤ T.natAbs := Nat.le_of_dvd (Int.natAbs_pos.2 hT0) (Nat.gcd_dvd_right _ _)
    have hm1 : 1 ≤ m := Nat.div_pos (Nat.le_of_dvd hbwpos hgb) hg0
    have hmb : m ≤ b ^ w := Nat.div_le_self _ _
    have hmg : m * g = b ^ w := Nat.div_mul_cancel hgb
    have hmR0 : (0 : ℝ) < m := by exact_mod_cast hm1
    -- `b^w ≤ m |T|`
    have hTabs : ((T.natAbs : ℕ) : ℝ) = (q : ℝ) * (2 * L * |(k' : ℝ)|) := by
      rw [Nat.cast_natAbs, Int.cast_abs, hT]
      push_cast
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (q : ℝ)),
        abs_two]
    have hbm : (b : ℝ) ^ w ≤ (m : ℝ) * ((T.natAbs : ℕ) : ℝ) := by
      have e : ((b ^ w : ℕ) : ℝ) = (m : ℝ) * (g : ℝ) := by rw [← hmg]; push_cast; ring
      have hgTR : (g : ℝ) ≤ ((T.natAbs : ℕ) : ℝ) := by exact_mod_cast hgT
      calc (b : ℝ) ^ w = ((b ^ w : ℕ) : ℝ) := by push_cast; rfl
        _ = (m : ℝ) * g := e
        _ ≤ _ := mul_le_mul_of_nonneg_left hgTR hmR0.le
    -- `K²/m ≤ 2 L K² X^{σ/16 - .008 θY}`
    have hKm : (K : ℝ) ^ 2 / m ≤ 2 * L * (K : ℝ) ^ 2 * X ^ (σ / 16 - 0.008 * θY) := by
      rw [div_le_iff₀ hmR0]
      have e1 : X ^ (σ / 16 - 0.008 * θY) * X ^ (0.008 * θY) = X ^ (σ / 16) := by
        rw [← Real.rpow_add hX0]; ring_nf
      have hq0 : (0 : ℝ) ≤ q := by positivity
      have h1 : (q : ℝ) * (2 * L * |(k' : ℝ)|) * X ^ (0.008 * θY) ≤
          X ^ (σ / 16) * (2 * L) * (b : ℝ) ^ w := by
        calc (q : ℝ) * (2 * L * |(k' : ℝ)|) * X ^ (0.008 * θY)
            = (q : ℝ) * (2 * L) * (|(k' : ℝ)| * X ^ (0.008 * θY)) := by ring
          _ ≤ X ^ (σ / 16) * (2 * L) * (b : ℝ) ^ w := by gcongr
      have h2 : (b : ℝ) ^ w * X ^ (0.008 * θY) ≤ (m : ℝ) * (X ^ (σ / 16) * (2 * L) * (b : ℝ) ^ w) := by
        calc (b : ℝ) ^ w * X ^ (0.008 * θY) ≤ (m : ℝ) * ((T.natAbs : ℕ) : ℝ) * X ^ (0.008 * θY) :=
              mul_le_mul_of_nonneg_right hbm (by positivity)
          _ = (m : ℝ) * ((q : ℝ) * (2 * L * |(k' : ℝ)|) * X ^ (0.008 * θY)) := by rw [hTabs]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left h1 hmR0.le
      -- divide by `b^w X^{.008 θY}`
      have hpos : 0 < (b : ℝ) ^ w * X ^ (0.008 * θY) := by positivity
      have h3 : 1 ≤ (m : ℝ) * (2 * L * X ^ (σ / 16 - 0.008 * θY)) := by
        have : (m : ℝ) * (X ^ (σ / 16) * (2 * L) * (b : ℝ) ^ w) =
            ((m : ℝ) * (2 * L * X ^ (σ / 16 - 0.008 * θY))) * ((b : ℝ) ^ w * X ^ (0.008 * θY)) := by
          rw [← e1]; ring
        rw [this] at h2
        by_contra hcon
        push_neg at hcon
        have := mul_lt_mul_of_pos_right hcon hpos
        linarith
      have hK2 : (0 : ℝ) ≤ (K : ℝ) ^ 2 := by positivity
      nlinarith
    -- `τ(m) ≤ Cτ X^{σ/16}`
    have hτm : ((m.divisors.card : ℕ) : ℝ) ≤ Cτ * X ^ (σ / 16) := by
      have h1 := Hτ m hm1
      have hmX : (m : ℝ) ≤ X ^ (0.9 : ℝ) := by
        have : (m : ℝ) ≤ (b : ℝ) ^ w := by
          have h0 := (Nat.cast_le (α := ℝ)).2 hmb
          push_cast at h0
          exact h0
        exact this.trans hbw
      have h2 : (m : ℝ) ^ (σ / 16) ≤ (X ^ (0.9 : ℝ)) ^ (σ / 16) :=
        Real.rpow_le_rpow (by positivity) hmX (by positivity)
      rw [← Real.rpow_mul hX0.le] at h2
      have h3 : X ^ ((0.9 : ℝ) * (σ / 16)) ≤ X ^ (σ / 16) := hXa _ _ (by nlinarith)
      nlinarith
    -- assemble the square bound
    have hsq := claimPQ_eq9_S_sq P hd b w q hb k k' K k1
    have hnp := claimPQ_eq9_npair m K hm1
    have hτ0 : (0 : ℝ) ≤ ((m.divisors.card : ℕ) : ℝ) := by positivity
    have hS2 : (((I.filter (fun k2 : ℕ => (b : ℤ) ^ w ∣ (q : ℤ) * claimPQ_eq9_topA P k k' k1 k2)).card
        : ℝ)) ^ 2 ≤ C1 * (K : ℝ) ^ 2 * X ^ (-(7 * σ / 8)) := by
      refine hsq.trans (hnp.trans ?_)
      have e1 : X ^ (σ / 16) * X ^ (σ / 16 - 0.008 * θY) ≤ X ^ (-(7 * σ / 8)) := by
        rw [← Real.rpow_add hX0]; exact hXa _ _ (by linarith)
      have e2 : X ^ (σ / 16) * X ^ (-σ) ≤ X ^ (-(7 * σ / 8)) := by
        rw [← Real.rpow_add hX0]; exact hXa _ _ (by linarith)
      have e3 : X ^ (-σ) ≤ X ^ (-(7 * σ / 8)) := hXa _ _ (by linarith)
      have hK2 : (0 : ℝ) ≤ (K : ℝ) ^ 2 := by positivity
      have hXs : 0 ≤ X ^ (σ / 16) := by positivity
      have hinner : (K : ℝ) ^ 2 / m + K ≤
          (K : ℝ) ^ 2 * (2 * L * X ^ (σ / 16 - 0.008 * θY) + X ^ (-σ)) := by
        calc (K : ℝ) ^ 2 / m + K ≤ 2 * L * (K : ℝ) ^ 2 * X ^ (σ / 16 - 0.008 * θY) +
              (K : ℝ) ^ 2 * X ^ (-σ) := add_le_add hKm hKK
          _ = _ := by ring
      have hτ8 : 8 * ((m.divisors.card : ℕ) : ℝ) ≤ 8 * (Cτ * X ^ (σ / 16)) := by linarith
      have hin0 : (0 : ℝ) ≤ (K : ℝ) ^ 2 / m + K := by positivity
      have hstep1 : 3 * (K : ℝ) + 8 * ((m.divisors.card : ℕ) : ℝ) * ((K : ℝ) ^ 2 / m + K)
          ≤ 3 * ((K : ℝ) ^ 2 * X ^ (-σ)) + 8 * (Cτ * X ^ (σ / 16)) *
              ((K : ℝ) ^ 2 * (2 * L * X ^ (σ / 16 - 0.008 * θY) + X ^ (-σ))) :=
        add_le_add (by linarith) (mul_le_mul hτ8 hinner hin0 (by positivity))
      have hB' : Cτ * (L * (X ^ (σ / 16) * X ^ (σ / 16 - 0.008 * θY))) ≤
          Cτ * (L * X ^ (-(7 * σ / 8))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e1 hL0) hCτ.le
      have hC' : Cτ * (X ^ (σ / 16) * X ^ (-σ)) ≤ Cτ * X ^ (-(7 * σ / 8)) :=
        mul_le_mul_of_nonneg_left e2 hCτ.le
      have hinner2 : 3 * X ^ (-σ) + 8 * Cτ * (2 * L * (X ^ (σ / 16) *
              X ^ (σ / 16 - 0.008 * θY)) + X ^ (σ / 16) * X ^ (-σ)) ≤
          C1 * X ^ (-(7 * σ / 8)) := by
        rw [hC1]; nlinarith
      calc 3 * (K : ℝ) + 8 * ((m.divisors.card : ℕ) : ℝ) * ((K : ℝ) ^ 2 / m + K)
          ≤ _ := hstep1
        _ = (K : ℝ) ^ 2 * (3 * X ^ (-σ) + 8 * Cτ * (2 * L * (X ^ (σ / 16) *
              X ^ (σ / 16 - 0.008 * θY)) + X ^ (σ / 16) * X ^ (-σ))) := by ring
        _ ≤ (K : ℝ) ^ 2 * (C1 * X ^ (-(7 * σ / 8))) := mul_le_mul_of_nonneg_left hinner2 hK2
        _ = C1 * (K : ℝ) ^ 2 * X ^ (-(7 * σ / 8)) := by ring
    have hx2 : (X ^ (-(7 * σ / 16))) ^ 2 = X ^ (-(7 * σ / 8)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hX0.le]
      congr 1; push_cast; ring
    have hR2 : R ^ 2 = C1 * (K : ℝ) ^ 2 * X ^ (-(7 * σ / 8)) := by
      rw [hR, mul_pow, mul_pow, Real.sq_sqrt hC10, hx2]
    rw [← hR2] at hS2
    exact (pow_le_pow_iff_left₀ (by positivity) hR0 two_ne_zero).1 hS2
  -- union over `q`, sum over `k₁`
  set Qn : ℕ := ⌊X ^ (σ / 16)⌋₊ with hQn
  have hsubU : (I ×ˢ I).filter (fun p : ℕ × ℕ =>
      ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ X ^ (σ / 16) ∧
        (b : ℤ) ^ w ∣ (q : ℤ) * claimPQ_eq9_topA P k k' p.1 p.2) ⊆
      (Finset.Icc 1 Qn).biUnion (fun q => (I ×ˢ I).filter (fun p : ℕ × ℕ =>
        (b : ℤ) ^ w ∣ (q : ℤ) * claimPQ_eq9_topA P k k' p.1 p.2)) := by
    intro p hp
    simp only [Finset.mem_filter] at hp
    obtain ⟨hp, q, hq1, hqX, hdv⟩ := hp
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨q, ⟨hq1, Nat.le_floor hqX⟩, hp, hdv⟩
  have hU := (Finset.card_le_card hsubU).trans Finset.card_biUnion_le
  have hperq : ∀ q ∈ Finset.Icc 1 Qn, (((I ×ˢ I).filter (fun p : ℕ × ℕ =>
      (b : ℤ) ^ w ∣ (q : ℤ) * claimPQ_eq9_topA P k k' p.1 p.2)).card : ℝ) ≤ K * R := by
    intro q hq
    rw [Finset.mem_Icc] at hq
    have hqX : (q : ℝ) ≤ X ^ (σ / 16) :=
      le_trans (by exact_mod_cast hq.2) (Nat.floor_le (by positivity))
    have e : (((I ×ˢ I).filter (fun p : ℕ × ℕ =>
        (b : ℤ) ^ w ∣ (q : ℤ) * claimPQ_eq9_topA P k k' p.1 p.2)).card : ℝ) =
        ∑ k1 ∈ I, (((I.filter (fun k2 : ℕ =>
          (b : ℤ) ^ w ∣ (q : ℤ) * claimPQ_eq9_topA P k k' k1 k2)).card : ℝ)) := by
      rw [Finset.card_filter, Finset.sum_product]
      push_cast
      refine Finset.sum_congr rfl fun k1 _ => ?_
      rw [Finset.card_filter]
      push_cast
      rfl
    rw [e]
    calc _ ≤ ∑ _k1 ∈ I, R := Finset.sum_le_sum fun k1 _ => hper q hq.1 hqX k1
      _ = K * R := by rw [Finset.sum_const, nsmul_eq_mul, hIc]
  have hQX : (Qn : ℝ) ≤ X ^ (σ / 16) := Nat.floor_le (by positivity)
  calc _ ≤ ((∑ q ∈ Finset.Icc 1 Qn, ((I ×ˢ I).filter (fun p : ℕ × ℕ =>
        (b : ℤ) ^ w ∣ (q : ℤ) * claimPQ_eq9_topA P k k' p.1 p.2)).card : ℕ) : ℝ) := by
        exact_mod_cast hU
    _ = ∑ q ∈ Finset.Icc 1 Qn, (((I ×ˢ I).filter (fun p : ℕ × ℕ =>
        (b : ℤ) ^ w ∣ (q : ℤ) * claimPQ_eq9_topA P k k' p.1 p.2)).card : ℝ) := by push_cast; rfl
    _ ≤ ∑ _q ∈ Finset.Icc 1 Qn, (K : ℝ) * R := Finset.sum_le_sum hperq
    _ = (Qn : ℝ) * (K * R) := by rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]; push_cast; ring
    _ ≤ X ^ (σ / 16) * (K * R) := by gcongr
    _ = Real.sqrt C1 * (X ^ (σ / 16) * X ^ (-(7 * σ / 16))) * (K : ℝ) ^ 2 := by rw [hR]; ring
    _ = Real.sqrt C1 * X ^ (-(3 * σ / 8)) * (K : ℝ) ^ 2 := by
        rw [← Real.rpow_add hX0]; ring_nf

/-- bad pairs are rare (single-label cases proved; `k k' ≠ 0` from
`claimPQ_eq9_badpairs_both`). -/
theorem claimPQ_eq9_badpairs (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : P.natDegree = 2) (u : ℝ)
    (hu : 0 < u) (θY : ℝ) (hθY : 0 < θY) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ θ : ℝ, 0 < θ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
      ∀ K, Kok b u ν K → ∀ Y : ℝ, ((b : ℝ) ^ ν) ^ θY ≤ Y → ∀ (k k' : ℤ) (w : ℕ),
        (k ≠ 0 ∨ k' ≠ 0) → (|(k : ℝ)| + |(k' : ℝ)|) * Y ^ (0.008 : ℝ) ≤ (b : ℝ) ^ w →
        (b : ℝ) ^ w ≤ ((b : ℝ) ^ ν) ^ (0.9 : ℝ) →
        ((((Finset.Ico K (2 * K)) ×ˢ (Finset.Ico K (2 * K))).filter (fun p : ℕ × ℕ =>
          ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ ((b : ℝ) ^ ν) ^ ρ ∧
            (b : ℤ) ^ w ∣ (q : ℤ) * claimPQ_eq9_topA P k k' p.1 p.2)).card : ℝ)
          ≤ C * ((b : ℝ) ^ ν) ^ (-θ) * (K : ℝ) ^ 2 := by
  obtain ⟨ρ1, hρ1, θ1, hθ1, C1, hC1, H1⟩ := claimPQ_eq9_bad_single b hb P (by omega) u hu θY hθY
  obtain ⟨ρ2, hρ2, θ2, hθ2, C2, hC2, ν2, H2⟩ := claimPQ_eq9_badpairs_both b hb P hd u hu θY hθY
  refine ⟨min ρ1 ρ2, lt_min hρ1 hρ2, min θ1 θ2, lt_min hθ1 hθ2, C1 + C2, by positivity, ν2,
    fun ν hν K hK Y hY k k' w hk hkw hbw => ?_⟩
  set X : ℝ := (b : ℝ) ^ ν with hX
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
  have hX1 : 1 ≤ X := one_le_pow₀ hb1
  have hX0 : 0 < X := by linarith
  have hK1 : 1 ≤ K := Kok_one_le hb hu hK
  have hKR : (1 : ℝ) ≤ K := by exact_mod_cast hK1
  set I := Finset.Ico K (2 * K) with hI
  have hIc : I.card = K := by rw [hI, Nat.card_Ico]; omega
  have hρm : ∀ q : ℕ, (q : ℝ) ≤ X ^ min ρ1 ρ2 → (q : ℝ) ≤ X ^ ρ1 ∧ (q : ℝ) ≤ X ^ ρ2 :=
    fun q hq => ⟨hq.trans (Real.rpow_le_rpow_of_exponent_le hX1 (min_le_left _ _)),
      hq.trans (Real.rpow_le_rpow_of_exponent_le hX1 (min_le_right _ _))⟩
  have hpow : ∀ e, min θ1 θ2 ≤ e → X ^ (-e) ≤ X ^ (-min θ1 θ2) :=
    fun e he => Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have hK2 : (K : ℝ) ≤ (K : ℝ) ^ 2 := by nlinarith
  have hfin : ∀ (S : Finset (ℕ × ℕ)) (B : ℝ), (S.card : ℝ) ≤ B → B ≤ (C1 + C2) * X ^ (-min θ1 θ2) * (K : ℝ) ^ 2 →
      (S.card : ℝ) ≤ (C1 + C2) * X ^ (-min θ1 θ2) * (K : ℝ) ^ 2 := fun S B h1 h2 => h1.trans h2
  by_cases hk0 : k = 0
  · -- label 2 only
    have hk' : k' ≠ 0 := hk.resolve_left (not_not.2 hk0)
    have hkw' : |(k' : ℝ)| * Y ^ (0.008 : ℝ) ≤ (b : ℝ) ^ w := by
      rw [hk0] at hkw; simpa using hkw
    have hS := H1 ν K hK Y hY k' w hk' hkw'
    have hsub : (I ×ˢ I).filter (fun p : ℕ × ℕ => ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ X ^ min ρ1 ρ2 ∧
        (b : ℤ) ^ w ∣ (q : ℤ) * claimPQ_eq9_topA P k k' p.1 p.2) ⊆
        I ×ˢ (I.filter (fun y : ℕ => ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ X ^ ρ1 ∧
          (b : ℤ) ^ w ∣ (q : ℤ) * (k' * (derivative (Pk P y)).coeff (P.natDegree - 1)))) := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
      obtain ⟨⟨h1, h2⟩, q, hq1, hqX, hdv⟩ := hp
      refine ⟨h1, h2, q, hq1, (hρm q hqX).1, ?_⟩
      simpa [claimPQ_eq9_topA, hk0] using hdv
    have hc := Finset.card_le_card hsub
    rw [Finset.card_product, hIc] at hc
    refine hfin _ _ ((Nat.cast_le (α := ℝ)).2 hc) ?_
    push_cast
    have a1 := mul_le_mul_of_nonneg_left (hpow θ1 (min_le_left _ _)) hC1
    have hXm : 0 ≤ X ^ (-min θ1 θ2) := by positivity
    calc (K : ℝ) * _ ≤ (K : ℝ) * (C1 * X ^ (-θ1) * K) := mul_le_mul_of_nonneg_left hS (by positivity)
      _ ≤ (K : ℝ) * (C1 * X ^ (-min θ1 θ2) * K) := by gcongr
      _ ≤ _ := by
          have : 0 ≤ C2 * X ^ (-min θ1 θ2) * (K : ℝ) ^ 2 := by positivity
          nlinarith
  · by_cases hk0' : k' = 0
    · -- label 1 only
      have hkw' : |(k : ℝ)| * Y ^ (0.008 : ℝ) ≤ (b : ℝ) ^ w := by
        rw [hk0'] at hkw; simpa using hkw
      have hS := H1 ν K hK Y hY k w hk0 hkw'
      have hsub : (I ×ˢ I).filter (fun p : ℕ × ℕ => ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ X ^ min ρ1 ρ2 ∧
          (b : ℤ) ^ w ∣ (q : ℤ) * claimPQ_eq9_topA P k k' p.1 p.2) ⊆
          (I.filter (fun y : ℕ => ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ X ^ ρ1 ∧
            (b : ℤ) ^ w ∣ (q : ℤ) * (k * (derivative (Pk P y)).coeff (P.natDegree - 1)))) ×ˢ I := by
        intro p hp
        simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
        obtain ⟨⟨h1, h2⟩, q, hq1, hqX, hdv⟩ := hp
        refine ⟨⟨h1, q, hq1, (hρm q hqX).1, ?_⟩, h2⟩
        simpa [claimPQ_eq9_topA, hk0'] using hdv
      have hc := Finset.card_le_card hsub
      rw [Finset.card_product, hIc] at hc
      refine hfin _ _ ((Nat.cast_le (α := ℝ)).2 hc) ?_
      push_cast
      have hXm : 0 ≤ X ^ (-min θ1 θ2) := by positivity
      calc _ * (K : ℝ) ≤ (C1 * X ^ (-θ1) * K) * K := mul_le_mul_of_nonneg_right hS (by positivity)
        _ ≤ (C1 * X ^ (-min θ1 θ2) * K) * K :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hpow θ1 (min_le_left _ _)) hC1) (by positivity))
              (by positivity)
        _ ≤ _ := by
            have : 0 ≤ C2 * X ^ (-min θ1 θ2) * (K : ℝ) ^ 2 := by positivity
            nlinarith
    · have hS := H2 ν hν K hK Y hY k k' w hk0 hk0' hkw hbw
      have hsub : (I ×ˢ I).filter (fun p : ℕ × ℕ => ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ X ^ min ρ1 ρ2 ∧
          (b : ℤ) ^ w ∣ (q : ℤ) * claimPQ_eq9_topA P k k' p.1 p.2) ⊆
          (I ×ˢ I).filter (fun p : ℕ × ℕ => ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ X ^ ρ2 ∧
          (b : ℤ) ^ w ∣ (q : ℤ) * claimPQ_eq9_topA P k k' p.1 p.2) := by
        intro p hp
        simp only [Finset.mem_filter] at hp ⊢
        obtain ⟨h1, q, hq1, hqX, hdv⟩ := hp
        exact ⟨h1, q, hq1, (hρm q hqX).2, hdv⟩
      have hc := Finset.card_le_card hsub
      refine hfin _ _ ((Nat.cast_le (α := ℝ)).2 hc) ?_
      have hXm : 0 ≤ X ^ (-min θ1 θ2) := by positivity
      calc _ ≤ C2 * X ^ (-θ2) * (K : ℝ) ^ 2 := hS
        _ ≤ C2 * X ^ (-min θ1 θ2) * (K : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hpow θ2 (min_le_right _ _)) hC2) (by positivity)
        _ ≤ _ := by
            have : 0 ≤ C1 * X ^ (-min θ1 θ2) * (K : ℝ) ^ 2 := by positivity
            nlinarith

/-- counting for the pair: good pairs by `poly_arc_count`, bad pairs by
`claimPQ_eq9_badpairs`. -/
theorem claimPQ_eq9_count2 (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : P.natDegree = 2) (u : ℝ)
    (hu : 0 < u) (θY : ℝ) (hθY : 0 < θY) :
    ∃ θ : ℝ, 0 < θ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b u ν K → ∀ Y : ℝ,
      ((b : ℝ) ^ ν) ^ θY ≤ Y → ∀ (k k' : ℤ) (w : ℕ), (k ≠ 0 ∨ k' ≠ 0) →
        (b : ℝ) ^ w ≤ ((b : ℝ) ^ ν) ^ (0.9 : ℝ) →
        (|(k : ℝ)| + |(k' : ℝ)|) * Y ^ (0.008 : ℝ) ≤ (b : ℝ) ^ w →
        (∑ k1 ∈ Finset.Ico K (2 * K), ∑ k2 ∈ Finset.Ico K (2 * K),
          (((Finset.range (4 * b * b ^ ν)).filter (fun x : ℕ => ¬ (Y ^ (-(1 / 4 : ℝ)) ≤
            dist1 (((k : ℝ) * (((derivative (Pk P k1)).eval (x : ℤ) : ℤ) : ℝ) +
              (k' : ℝ) * (((derivative (Pk P k2)).eval (x : ℤ) : ℤ) : ℝ)) / (b : ℝ) ^ w)))).card
            : ℝ)) / (((4 * b * b ^ ν : ℕ) : ℝ) * (K : ℝ) ^ 2)
          ≤ C * ((b : ℝ) ^ ν) ^ (-θ) := by
  obtain ⟨ρ, hρ, θb, hθb, Cb, hCb, νb, HB⟩ := claimPQ_eq9_badpairs b hb P hd u hu θY hθY
  obtain ⟨θg, hθg, νg, HG⟩ := claimPQ_eq9_count_good b hb P hd θY hθY ρ hρ
  refine ⟨min θb θg, lt_min hθb hθg, Cb + 16, by positivity, max νb νg,
    fun ν hν K hK Y hY k k' w hk hbw hkw => ?_⟩
  have hνb : νb ≤ ν := le_trans (le_max_left _ _) hν
  have hνg : νg ≤ ν := le_trans (le_max_right _ _) hν
  set X : ℝ := (b : ℝ) ^ ν with hXdef
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
  have hX1 : 1 ≤ X := one_le_pow₀ hb1
  set N : ℕ := 4 * b * b ^ ν with hNdef
  have hNpos : (0 : ℝ) < N := by
    have : 0 < N := by rw [hNdef]; positivity
    exact_mod_cast this
  have hK1 : 1 ≤ K := Kok_one_le hb hu hK
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK1
  set I := Finset.Ico K (2 * K) with hI
  have hIc : I.card = K := by rw [hI, Nat.card_Ico]; omega
  set B : ℕ × ℕ → Prop := fun p => ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ X ^ ρ ∧
    (b : ℤ) ^ w ∣ (q : ℤ) * claimPQ_eq9_topA P k k' p.1 p.2 with hB
  set cnt : ℕ → ℕ → ℝ := fun k1 k2 =>
    (((Finset.range N).filter (fun x : ℕ => ¬ (Y ^ (-(1 / 4 : ℝ)) ≤
      dist1 (((k : ℝ) * (((derivative (Pk P k1)).eval (x : ℤ) : ℤ) : ℝ) +
        (k' : ℝ) * (((derivative (Pk P k2)).eval (x : ℤ) : ℤ) : ℝ)) / (b : ℝ) ^ w)))).card : ℝ)
    with hcnt
  have hpair : ∀ k1 k2, cnt k1 k2 ≤ (if B (k1, k2) then (N : ℝ) else 0) + 16 * X ^ (-θg) * N := by
    intro k1 k2
    have hX0 : 0 ≤ 16 * X ^ (-θg) * N := by positivity
    by_cases hbad : B (k1, k2)
    · rw [if_pos hbad]
      have : cnt k1 k2 ≤ N := by
        simp only [hcnt]
        have := Finset.card_filter_le (Finset.range N) (fun x : ℕ => ¬ (Y ^ (-(1 / 4 : ℝ)) ≤
          dist1 (((k : ℝ) * (((derivative (Pk P k1)).eval (x : ℤ) : ℤ) : ℝ) +
            (k' : ℝ) * (((derivative (Pk P k2)).eval (x : ℤ) : ℤ) : ℝ)) / (b : ℝ) ^ w)))
        rw [Finset.card_range] at this
        exact_mod_cast this
      linarith
    · rw [if_neg hbad, zero_add]
      refine HG ν hνg Y hY k k' w hbw k1 k2 fun q hq1 hqX hdvd => hbad ⟨q, hq1, hqX, hdvd⟩
  have hsum : ∑ k1 ∈ I, ∑ k2 ∈ I, cnt k1 k2 ≤
      ((I ×ˢ I).filter B).card * (N : ℝ) + (K : ℝ) ^ 2 * (16 * X ^ (-θg) * N) := by
    calc ∑ k1 ∈ I, ∑ k2 ∈ I, cnt k1 k2
        ≤ ∑ k1 ∈ I, ∑ k2 ∈ I, ((if B (k1, k2) then (N : ℝ) else 0) + 16 * X ^ (-θg) * N) :=
          Finset.sum_le_sum fun k1 _ => Finset.sum_le_sum fun k2 _ => hpair k1 k2
      _ = ∑ p ∈ I ×ˢ I, ((if B p then (N : ℝ) else 0) + 16 * X ^ (-θg) * N) :=
          (Finset.sum_product (s := I) (t := I)
            (f := fun p => (if B p then (N : ℝ) else 0) + 16 * X ^ (-θg) * N)).symm
      _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
            Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, Finset.card_product,
            hIc]
          push_cast; ring
  have hbadc := HB ν hνb K hK Y hY k k' w hk hkw hbw
  have hbadc' : (((I ×ˢ I).filter B).card : ℝ) ≤ Cb * X ^ (-θb) * (K : ℝ) ^ 2 := hbadc
  have hpow : ∀ e, min θb θg ≤ e → X ^ (-e) ≤ X ^ (-min θb θg) :=
    fun e he => Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have a1 := mul_le_mul_of_nonneg_left (hpow θb (min_le_left _ _)) hCb
  have a2 := hpow θg (min_le_right _ _)
  show (∑ k1 ∈ I, ∑ k2 ∈ I, cnt k1 k2) / ((N : ℝ) * (K : ℝ) ^ 2) ≤ (Cb + 16) * X ^ (-min θb θg)
  rw [div_le_iff₀ (by positivity)]
  have hK2 : (0 : ℝ) < (K : ℝ) ^ 2 := by positivity
  have hXg : 0 ≤ X ^ (-θg) := by positivity
  have hXb : 0 ≤ X ^ (-min θb θg) := by positivity
  calc _ ≤ _ := hsum
    _ ≤ Cb * X ^ (-θb) * (K : ℝ) ^ 2 * N + (K : ℝ) ^ 2 * (16 * X ^ (-θg) * N) := by
        gcongr
    _ = (Cb * X ^ (-θb) + 16 * X ^ (-θg)) * ((N : ℝ) * (K : ℝ) ^ 2) := by ring
    _ ≤ (Cb * X ^ (-min θb θg) + 16 * X ^ (-min θb θg)) * ((N : ℝ) * (K : ℝ) ^ 2) := by
        gcongr
    _ = _ := by ring

/-- counting for the pair at `d = 2` (from `claimPQ_eq9_count2`). -/
theorem claimPQ_eq9_count (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : P.natDegree = 2) (u : ℝ)
    (hu : 0 < u) (θY : ℝ) (hθY : 0 < θY) :
    ∃ θ : ℝ, 0 < θ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b u ν K → ∀ Y : ℝ,
      ((b : ℝ) ^ ν) ^ θY ≤ Y → ∀ (k k' : ℤ) (w : ℕ), (k ≠ 0 ∨ k' ≠ 0) →
        (b : ℝ) ^ w ≤ ((b : ℝ) ^ ν) ^ (0.9 : ℝ) →
        (|(k : ℝ)| + |(k' : ℝ)|) * Y ^ (0.008 : ℝ) ≤ (b : ℝ) ^ w →
        (∑ k1 ∈ Finset.Ico K (2 * K), ∑ k2 ∈ Finset.Ico K (2 * K),
          (((Finset.range (4 * b * b ^ ν)).filter (fun x : ℕ => ¬ (Y ^ (-(1 / 4 : ℝ)) ≤
            dist1 (((k : ℝ) * (((derivative (Pk P k1)).eval (x : ℤ) : ℤ) : ℝ) +
              (k' : ℝ) * (((derivative (Pk P k2)).eval (x : ℤ) : ℤ) : ℝ)) / (b : ℝ) ^ w)))).card
            : ℝ)) / (((4 * b * b ^ ν : ℕ) : ℝ) * (K : ℝ) ^ 2)
          ≤ C * ((b : ℝ) ^ ν) ^ (-θ) :=
  claimPQ_eq9_count2 b hb P hd u hu θY hθY

/-- the distinguished slope of label `i` at a point `z`. -/
def claimPQ_eq9_a0 (pc : PCtx) (k1 k2 : ℕ) (i : Bool) (z : ℤ) : ℝ :=
  (((derivative (Pk pc.P (kOf k1 k2 i))).eval z : ℤ) : ℝ)

/-- base mass: `‖(k a_{1,0} + k' a_{2,0}) / b^w‖ < Y^{-1/4}` at `z_0`. -/
def claimPQ_eq9_bmass (pc : PCtx) (k k' : ℤ) (w : ℕ) : ℝ :=
  claimPQ_eq9_tmass pc (fun k1 k2 z => claimPQ_eq9_Yq pc ≤
    dist1 (((k : ℝ) * claimPQ_eq9_a0 pc k1 k2 false z + (k' : ℝ) * claimPQ_eq9_a0 pc k1 k2 true z)
      / (pc.b : ℝ) ^ w))

/-- the base estimate (from the transfer and the count). -/
theorem claimPQ_eq9_base (hms : claimPQ_mass) (hst : claimPQ_stability)
    (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : P.natDegree = 2) (hlead : 0 < P.leadingCoeff)
    (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ) (u : ℝ) (hu : 0 < u) :
    PRegimeQ b P (fun pp => ForBandsP b P u pp (fun pcs => ∃ θ : ℝ, 0 < θ ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b u ν K → ∀ (k k' : ℤ) (w : ℕ), (k ≠ 0 ∨ k' ≠ 0) →
        w ≤ (pcs ν K).base.A →
        (|(k : ℝ)| + |(k' : ℝ)|) * ((pcs ν K).base.Y : ℝ) ^ (0.008 : ℝ) ≤ (b : ℝ) ^ w →
        claimPQ_eq9_bmass (pcs ν K) k k' w ≤ C * (pcs ν K).Xr ^ (-θ))) := by
  refine pregimeQ_mono (pregimeQ_and
    (claimPQ_eq9_transfer hms hst b hb P hd hlead γ hγ D u hu)
    (claimPQ_L_growth_holds b hb P hd u hu)) ?_
  rintro pp ⟨htr, hLg⟩ ν1 bands hbands
  obtain ⟨c, hc, C, hC, νt, Ht⟩ := htr ν1 bands hbands
  obtain ⟨θY, hθY, νL, HL⟩ := hLg ν1 bands hbands 1 one_pos
  obtain ⟨θ, hθ, Ck, hCk, νk, Hk⟩ := claimPQ_eq9_count b hb P hd u hu θY hθY
  refine ⟨min θ c, lt_min hθ hc, Ck + C, by positivity, max (max νt νL) (max νk 1),
    fun ν hν K hK k k' w hk hw hkw => ?_⟩
  have hνt : νt ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hν
  have hνL : νL ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hν
  have hνk : νk ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν
  have hν1 : 1 ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hν
  set pc : PCtx := ⟨b, P, pp.at b ν K, ν, K, bands ν K⟩ with hpc
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have hX1 : (1 : ℝ) ≤ (b : ℝ) ^ ν := one_le_pow₀ hb1.le
  have hY : ((b : ℝ) ^ ν) ^ θY ≤ (pc.base.Y : ℝ) := by
    have h1 : ((b : ℝ) ^ ν) ^ θY ≤ (pc.L 1 : ℝ) := HL ν hνL K hK
    have h2 := claim_eq9_L_le_Y pc.base hb
    have h3 : 1 < ((b : ℝ) ^ ν) ^ θY := Real.one_lt_rpow (one_lt_pow₀ hb1 (by omega)) hθY
    by_contra hlt
    push_neg at hlt
    have : max 1 (pc.base.Y : ℝ) < ((b : ℝ) ^ ν) ^ θY := max_lt h3 hlt
    have : (pc.L 1 : ℝ) ≤ max 1 (pc.base.Y : ℝ) := h2
    linarith
  have hbw : (b : ℝ) ^ w ≤ ((b : ℝ) ^ ν) ^ (0.9 : ℝ) := by
    have hwA : w ≤ ⌊(0.9 : ℝ) * ν⌋₊ := hw
    calc (b : ℝ) ^ w ≤ (b : ℝ) ^ (⌊(0.9 : ℝ) * ν⌋₊) := pow_le_pow_right₀ hb1.le hwA
      _ = (b : ℝ) ^ ((⌊(0.9 : ℝ) * ν⌋₊ : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ (b : ℝ) ^ ((0.9 : ℝ) * ν) :=
          Real.rpow_le_rpow_of_exponent_le hb1.le (Nat.floor_le (by positivity))
      _ = ((b : ℝ) ^ ν) ^ (0.9 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_comm]
  have h1 := Ht ν hνt K hK (fun k1 k2 z => claimPQ_eq9_Yq pc ≤
    dist1 (((k : ℝ) * claimPQ_eq9_a0 pc k1 k2 false z + (k' : ℝ) * claimPQ_eq9_a0 pc k1 k2 true z)
      / (pc.b : ℝ) ^ w))
  have h2 := Hk ν hνk K hK (pc.base.Y : ℝ) hY k k' w hk hbw hkw
  have h2' : (∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox,
      (((Finset.range pc.xN).filter (fun x : ℕ => ¬ (claimPQ_eq9_Yq pc ≤
        dist1 (((k : ℝ) * claimPQ_eq9_a0 pc k1 k2 false x + (k' : ℝ) * claimPQ_eq9_a0 pc k1 k2 true x)
          / (pc.b : ℝ) ^ w)))).card : ℝ)) / ((pc.xN : ℝ) * (pc.K : ℝ) ^ 2)
      ≤ Ck * ((b : ℝ) ^ ν) ^ (-θ) := h2
  have hpow : ∀ e, min θ c ≤ e → ((b : ℝ) ^ ν) ^ (-e) ≤ ((b : ℝ) ^ ν) ^ (-min θ c) :=
    fun e he => Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have a1 := mul_le_mul_of_nonneg_left (hpow θ (min_le_left _ _)) hCk
  have a2 := mul_le_mul_of_nonneg_left (hpow c (min_le_right _ _)) hC
  have h1' : claimPQ_eq9_bmass pc k k' w ≤ _ := h1
  show claimPQ_eq9_bmass pc k k' w ≤ (Ck + C) * ((b : ℝ) ^ ν) ^ (-min θ c)
  have h1'' : claimPQ_eq9_bmass pc k k' w ≤ _ + C * ((b : ℝ) ^ ν) ^ (-c) := h1'
  nlinarith

/-! ### Distinguished-corner tests from the base estimate -/

theorem claimPQ_eq9_smass_anti (pc : PCtx) {N : ℕ} (s : PSched pc.H N)
    (Qa Qb : ℕ → ℕ → ℤ → ℕ → (Fin pc.H → ℕ) → (Fin N → ℕ) → (Fin N → ℕ) → Prop)
    (h : ∀ k1 k2 x M u t t', Qa k1 k2 x M u t t' → Qb k1 k2 x M u t t') :
    claimPQ_eq9_smass pc s Qb ≤ claimPQ_eq9_smass pc s Qa := by
  unfold claimPQ_eq9_smass
  refine sum_le_sum fun k1 _ => sum_le_sum fun k2 _ => sum_le_sum fun x _ =>
    sum_le_sum fun M _ => sum_le_sum fun u _ => sum_le_sum fun t _ => sum_le_sum fun t' _ => ?_
  have hw := Q2.lawW_nonneg pc s (x : ℤ) M k1 k2 u t t'
  by_cases h1 : Qa k1 k2 x M u t t'
  · rw [if_pos (h _ _ _ _ _ _ _ h1), if_pos h1]
  · rw [if_neg h1]; split_ifs <;> [exact hw; exact le_rfl]

theorem claimPQ_eq9_smass_true (pc : PCtx) {N : ℕ} (s : PSched pc.H N)
    (Q : ℕ → ℕ → ℤ → ℕ → (Fin pc.H → ℕ) → (Fin N → ℕ) → (Fin N → ℕ) → Prop)
    (h : ∀ k1 k2 x M u t t', Q k1 k2 x M u t t') : claimPQ_eq9_smass pc s Q ≤ 0 := by
  unfold claimPQ_eq9_smass
  refine le_of_eq ?_
  refine sum_eq_zero fun k1 _ => sum_eq_zero fun k2 _ => sum_eq_zero fun x _ =>
    sum_eq_zero fun M _ => sum_eq_zero fun u _ => sum_eq_zero fun t _ => sum_eq_zero fun t' _ => ?_
  split_ifs with hq
  · rfl
  · exact absurd (h _ _ _ _ _ _ _) hq

theorem claimPQ_eq9_drawsum (pc : PCtx) {N : ℕ} (s : PSched pc.H N) (hs : pc.SchedOKP s)
    (x : ℤ) (M k1 k2 : ℕ) (u : Fin pc.H → ℕ) :
    ∑ t ∈ pc.tbox s, ∑ t' ∈ pc.tbox s, ∏ i, ((pc.lab (kOf k1 k2 (s.lab i))).dlaw (s.band i) M
        (s.hi i) (pc.base.cornerPos s.toSched x M u t t' i) (t i) *
      (pc.lab (kOf k1 k2 (s.lab i))).dlaw (s.band i) M (s.hi i)
        (pc.base.cornerPos s.toSched x M u t t' i) (t' i)) ≤ 1 := by
  classical
  have hdl0 : ∀ (kk : ℕ) (hb : Fin pc.H) (M p : ℕ) (c : ℤ) (t : ℕ),
      0 ≤ (pc.lab kk).dlaw hb M p c t :=
    fun kk hb M p c t => (pc.lab kk).dlaw_nonneg hb M p c t
  have hdl1 : ∀ (kk : ℕ) (hb : Fin pc.H) (M p : ℕ) (c : ℤ),
      ∑ t ∈ Finset.range (pc.base.G hb), (pc.lab kk).dlaw hb M p c t ≤ 1 := by
    intro kk hb M p c
    have hdw0 : ∀ t, 0 ≤ (pc.lab kk).dwt hb M p c t :=
      fun t => Finset.prod_nonneg fun _ _ => le_max_left _ _
    show ∑ t ∈ Finset.range ((pc.lab kk).G hb), (pc.lab kk).dlaw hb M p c t ≤ 1
    unfold Ctx.dlaw
    rw [← Finset.sum_div]
    exact div_le_one_of_le₀ le_rfl (Finset.sum_nonneg fun _ _ => hdw0 _)
  have hs' : pc.base.SchedOK s.toSched := hs
  refine claim_law_mass_abs (fun i => Finset.range (pc.base.G (s.band i)))
    (fun i => (s.band i : ℕ))
    (fun i t t' => (pc.lab (kOf k1 k2 (s.lab i))).dlaw (s.band i) M (s.hi i)
        (pc.base.cornerPos s.toSched x M u t t' i) (t i) *
      (pc.lab (kOf k1 k2 (s.lab i))).dlaw (s.band i) M (s.hi i)
        (pc.base.cornerPos s.toSched x M u t t' i) (t' i))
    (fun i t t' => mul_nonneg (hdl0 _ _ _ _ _ _) (hdl0 _ _ _ _ _ _)) ?_ ?_
  · intro i t t' t2 t2' h
    have hc : pc.base.cornerPos s.toSched x M u t t' i =
        pc.base.cornerPos s.toSched x M u t2 t2' i := by
      unfold Ctx.cornerPos
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : s.corner i j = true
      · have hlt := (hs' i).2.2.2.2 j hj
        have := h j (Or.inl (by exact_mod_cast hlt))
        simp [hj, this.1, this.2]
      · simp [hj]
    rw [hc, (h i (Or.inr rfl)).1, (h i (Or.inr rfl)).2]
  · intro i t t'
    have hc : ∀ a b, pc.base.cornerPos s.toSched x M u (Function.update t i a)
        (Function.update t' i b) i = pc.base.cornerPos s.toSched x M u t t' i := by
      intro a b
      unfold Ctx.cornerPos
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hji : j = i
      · subst hji
        have : s.corner j j = false := by
          by_contra hh
          have := (hs' j).2.2.2.2 j (by simpa using hh)
          exact lt_irrefl _ this
        simp [this]
      · simp [Function.update_of_ne hji]
    simp only [hc, Function.update_self]
    rw [← Finset.sum_mul_sum]
    exact mul_le_one₀ (hdl1 _ _ _ _ _) (Finset.sum_nonneg fun _ _ => hdl0 _ _ _ _ _ _)
      (hdl1 _ _ _ _ _)

/-- a test depending only on `(k₁, k₂, x, M, u)`: the draws integrate out. -/
theorem claimPQ_eq9_drawfree (pc : PCtx) {N : ℕ} (s : PSched pc.H N) (hs : pc.SchedOKP s)
    (Q : ℕ → ℕ → ℤ → ℕ → (Fin pc.H → ℕ) → Prop) :
    claimPQ_eq9_smass pc s (fun k1 k2 x M u _ _ => Q k1 k2 x M u) ≤
      ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ pc.xret, ∑ M ∈ Q2.Mset pc, ∑ u ∈ pc.base.ubox,
        if Q k1 k2 x M u then 0 else Q2.jw pc x M k1 k2 * ∏ h : Fin pc.H, ((pc.base.R h : ℝ))⁻¹ := by
  unfold claimPQ_eq9_smass
  refine sum_le_sum fun k1 _ => sum_le_sum fun k2 _ => sum_le_sum fun x _ =>
    sum_le_sum fun M _ => sum_le_sum fun u _ => ?_
  by_cases hq : Q k1 k2 x M u
  · simp [hq]
  · simp only [hq, if_false]
    have hA0 : 0 ≤ Q2.jw pc x M k1 k2 * ∏ h : Fin pc.H, ((pc.base.R h : ℝ))⁻¹ :=
      mul_nonneg (Q2.jw_nonneg pc _ _ _ _)
        (Finset.prod_nonneg fun _ _ => inv_nonneg.2 (Nat.cast_nonneg _))
    calc ∑ t ∈ pc.tbox s, ∑ t' ∈ pc.tbox s, Q2.lawW pc s x M k1 k2 u t t'
        = (Q2.jw pc x M k1 k2 * ∏ h : Fin pc.H, ((pc.base.R h : ℝ))⁻¹) *
          ∑ t ∈ pc.tbox s, ∑ t' ∈ pc.tbox s, ∏ i,
            ((pc.lab (kOf k1 k2 (s.lab i))).dlaw (s.band i) M (s.hi i)
              (pc.base.cornerPos s.toSched x M u t t' i) (t i) *
            (pc.lab (kOf k1 k2 (s.lab i))).dlaw (s.band i) M (s.hi i)
              (pc.base.cornerPos s.toSched x M u t t' i) (t' i)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [Finset.mul_sum]
          rfl
      _ ≤ (Q2.jw pc x M k1 k2 * ∏ h : Fin pc.H, ((pc.base.R h : ℝ))⁻¹) * 1 :=
          mul_le_mul_of_nonneg_left (claimPQ_eq9_drawsum pc s hs x M k1 k2 u) hA0
      _ = _ := mul_one _

theorem claimPQ_eq9_a_zero (pc : PCtx) {N : ℕ} (s : PSched pc.H N) (x : ℤ) (M k1 k2 : ℕ)
    (u : Fin pc.H → ℕ) (t t' : Fin N → ℕ) (i : Bool) :
    claimPQ_eq9_a pc s x M k1 k2 u t t' i (fun _ => false) =
      claimPQ_eq9_a0 pc k1 k2 i (x + ∑ h : Fin pc.H, pc.base.q h M * (u h : ℤ)) := by
  simp [claimPQ_eq9_a, claimPQ_eq9_a0, PCtx.zc, Ctx.zc] <;> rfl

/-- the base mass bounds the mass of any test implied by the arc test at `z_0`. -/
theorem claimPQ_eq9_to_base (pc : PCtx) {N : ℕ} (s : PSched pc.H N) (hs : pc.SchedOKP s)
    (Q : ℕ → ℕ → ℤ → ℕ → (Fin pc.H → ℕ) → (Fin N → ℕ) → (Fin N → ℕ) → Prop) (k k' : ℤ) (w : ℕ)
    (h : ∀ k1 k2 x M u t t', claimPQ_eq9_Yq pc ≤
      dist1 (((k : ℝ) * claimPQ_eq9_a0 pc k1 k2 false (x + ∑ h : Fin pc.H, pc.base.q h M * (u h : ℤ))
        + (k' : ℝ) * claimPQ_eq9_a0 pc k1 k2 true (x + ∑ h : Fin pc.H, pc.base.q h M * (u h : ℤ)))
        / (pc.b : ℝ) ^ w) → Q k1 k2 x M u t t') :
    claimPQ_eq9_smass pc s Q ≤ claimPQ_eq9_bmass pc k k' w :=
  (claimPQ_eq9_smass_anti pc s _ Q h).trans (claimPQ_eq9_drawfree pc s hs _)

/-- first test at the distinguished corner only. -/
def claimPQ_eq9_F1z : claimPQ_eq9_FT := fun pc _ℓ _N s _l n v i ω =>
  claimPQ_eq9_smass pc s (fun k1 k2 x M u t t' =>
    (ω ≠ fun _ => false) ∨ claimPQ_eq9_T1 pc s x M k1 k2 u t t' n v i ω)

/-- first test at a corner `ω ≠ 0` only. -/
def claimPQ_eq9_F1p : claimPQ_eq9_FT := fun pc _ℓ _N s _l n v i ω =>
  claimPQ_eq9_smass pc s (fun k1 k2 x M u t t' =>
    (ω = fun _ => false) ∨ claimPQ_eq9_T1 pc s x M k1 k2 u t t' n v i ω)

/-- at one scale: the four distinguished-corner tests from the base estimate. -/
theorem claimPQ_eq9_easy_ct (pc : PCtx) (hb : 2 ≤ pc.b) (hη' : pc.pr.η1 ≤ 1 / 1000)
    (hη : 0 < pc.pr.η1) (hχ : 0 < pc.pr.χ) (hχ1 : pc.pr.χ ≤ 1) (ℓ : ℝ) (hℓ : 0 < ℓ)
    (hℓ' : ℓ ≤ 1 / 100000) (hlexp : 1 ≤ pc.lexp ℓ) (hν : 100 ≤ pc.ν) {N : ℕ}
    (s : PSched pc.H N) (hs : pc.SchedOKP s) (l n : ℤ) (hl1 : 1 ≤ |l|)
    (hl2 : |l| ≤ (pc.L ℓ : ℤ) ^ 100) (hn1 : 1 ≤ |n|) (hn2 : |n| ≤ (pc.L ℓ : ℤ) ^ 100)
    (v : ℕ) (hv : v ∈ H4.IntQ.C2.endpts pc.base ℓ) (i : Bool) (ω : Fin N → Bool) (E : ℝ) (hE0 : 0 ≤ E)
    (hbase : ∀ (k k' : ℤ) (w : ℕ), (k ≠ 0 ∨ k' ≠ 0) → w ≤ pc.base.A →
      (|(k : ℝ)| + |(k' : ℝ)|) * (pc.base.Y : ℝ) ^ (0.008 : ℝ) ≤ (pc.b : ℝ) ^ w →
      claimPQ_eq9_bmass pc k k' w ≤ E) :
    claimPQ_eq9_F1z pc ℓ N s l n v i ω ≤ E ∧ claimPQ_eq9_F2 pc ℓ N s l n v i ω ≤ E ∧
      claimPQ_eq9_F3 pc ℓ N s l n v i ω ≤ E ∧ claimPQ_eq9_F4 pc ℓ N s l n v i ω ≤ E := by
  obtain ⟨hv0B', hBA', h3', h4⟩ := H4.IntQ.eq9_num pc.base hb hη' hη hχ hχ1 ℓ hℓ hℓ' hlexp hν
  have hv0B : H4.IntQ.C2.v0 pc.base ℓ ≤ Q2.B pc := hv0B'
  have hBA : Q2.B pc ≤ pc.base.A := hBA'
  have h3 : ∀ m : ℤ, |m| ≤ (pc.L ℓ : ℤ) ^ 100 →
      (|m| : ℝ) * (pc.base.Y : ℝ) ^ (0.008 : ℝ) * (pc.b : ℝ) ^ H4.IntQ.C2.v0 pc.base ℓ
        ≤ (pc.b : ℝ) ^ (Q2.B pc) := h3'
  obtain ⟨hv0v, hvA⟩ := H4.IntQ.eq9_mem_endpts pc.base ℓ (hv0B.trans hBA) v hv
  have hb0 : (0 : ℝ) < pc.b := by exact_mod_cast (by omega : 0 < pc.b)
  have hβ : (pc.b : ℝ) ≠ 0 := hb0.ne'
  have hb1 : (1 : ℝ) ≤ pc.b := by exact_mod_cast (by omega : 1 ≤ pc.b)
  have hl0 : l ≠ 0 := by rintro rfl; simp at hl1
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn1
  have hYp : (0 : ℝ) ≤ (pc.base.Y : ℝ) ^ (0.008 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hsingle : ∀ m : ℤ, |m| ≤ (pc.L ℓ : ℤ) ^ 100 → ∀ w, H4.IntQ.C2.v0 pc.base ℓ ≤ w →
      2 * ((|m| : ℝ) * (pc.base.Y : ℝ) ^ (0.008 : ℝ)) ≤ (pc.b : ℝ) ^ w := fun m hm w hw =>
    (h4 m hm).trans (pow_le_pow_right₀ hb1 hw)
  -- the combined multiplier for the mixed tests
  set w := max (Q2.B pc) v with hw
  have e1 : (pc.b : ℝ) ^ w = (pc.b : ℝ) ^ (Q2.B pc) * (pc.b : ℝ) ^ (w - (Q2.B pc)) := by
    rw [← pow_add, Nat.add_sub_cancel' (le_max_left _ _)]
  have e2 : (pc.b : ℝ) ^ w = (pc.b : ℝ) ^ v * (pc.b : ℝ) ^ (w - v) := by
    rw [← pow_add, Nat.add_sub_cancel' (le_max_right _ _)]
  have hp1 : (0 : ℝ) < (pc.b : ℝ) ^ (w - (Q2.B pc)) := by positivity
  have hp2 : (0 : ℝ) < (pc.b : ℝ) ^ (w - v) := by positivity
  set kl : ℤ := l * (pc.b : ℤ) ^ (w - (Q2.B pc)) with hkl
  set kn : ℤ := n * (pc.b : ℤ) ^ (w - v) with hkn
  have hkl0 : kl ≠ 0 := mul_ne_zero hl0 (pow_ne_zero _ (by exact_mod_cast hβ))
  have hid : ∀ a a' : ℝ, ((kl : ℝ) * a + (kn : ℝ) * a') / (pc.b : ℝ) ^ w =
      l * a / (pc.b : ℝ) ^ (Q2.B pc) + n * a' / (pc.b : ℝ) ^ v := by
    intro a a'
    have t1 : (l : ℝ) * (pc.b : ℝ) ^ (w - (Q2.B pc)) * a / (pc.b : ℝ) ^ w
        = l * a / (pc.b : ℝ) ^ (Q2.B pc) := by rw [e1]; field_simp
    have t2 : (n : ℝ) * (pc.b : ℝ) ^ (w - v) * a' / (pc.b : ℝ) ^ w
        = n * a' / (pc.b : ℝ) ^ v := by rw [e2]; field_simp
    rw [hkl, hkn]; push_cast
    rw [← t1, ← t2]; ring
  have habs : (|(kl : ℝ)| + |(kn : ℝ)|) * (pc.base.Y : ℝ) ^ (0.008 : ℝ) ≤ (pc.b : ℝ) ^ w := by
    have hlB := hsingle l hl2 (Q2.B pc) hv0B
    have hnv := hsingle n hn2 v hv0v
    have ekl : |(kl : ℝ)| = |(l : ℝ)| * (pc.b : ℝ) ^ (w - (Q2.B pc)) := by
      rw [hkl]; push_cast; rw [abs_mul, abs_of_pos hp1]
    have ekn : |(kn : ℝ)| = |(n : ℝ)| * (pc.b : ℝ) ^ (w - v) := by
      rw [hkn]; push_cast; rw [abs_mul, abs_of_pos hp2]
    have hlx : (0 : ℝ) ≤ |(l : ℝ)| * (pc.base.Y : ℝ) ^ (0.008 : ℝ) := by positivity
    have hnx : (0 : ℝ) ≤ |(n : ℝ)| * (pc.base.Y : ℝ) ^ (0.008 : ℝ) := by positivity
    have a1 : |(l : ℝ)| * (pc.base.Y : ℝ) ^ (0.008 : ℝ) * (pc.b : ℝ) ^ (w - (Q2.B pc))
        ≤ (pc.b : ℝ) ^ w / 2 := by
      rw [e1]; nlinarith
    have a2 : |(n : ℝ)| * (pc.base.Y : ℝ) ^ (0.008 : ℝ) * (pc.b : ℝ) ^ (w - v)
        ≤ (pc.b : ℝ) ^ w / 2 := by
      rw [e2]; nlinarith
    rw [ekl, ekn]
    nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- first test at ω = 0, label i
    by_cases hω : ω = fun _ => false
    · have hsn := hsingle n hn2 v hv0v
      have hnn : (0 : ℝ) ≤ (|(n : ℝ)|) * (pc.base.Y : ℝ) ^ (0.008 : ℝ) := by positivity
      cases i
      · refine (claimPQ_eq9_to_base pc s hs _ n 0 v fun k1 k2 x M u t t' h => Or.inr ?_).trans
          (hbase n 0 v (Or.inl hn0) hvA ?_)
        · unfold claimPQ_eq9_T1; rw [hω, claimPQ_eq9_a_zero]
          simpa [mul_div_assoc] using h
        · simp only [Int.cast_zero, abs_zero, add_zero]
          linarith
      · refine (claimPQ_eq9_to_base pc s hs _ 0 n v fun k1 k2 x M u t t' h => Or.inr ?_).trans
          (hbase 0 n v (Or.inr hn0) hvA ?_)
        · unfold claimPQ_eq9_T1; rw [hω, claimPQ_eq9_a_zero]
          simpa [mul_div_assoc] using h
        · simp only [Int.cast_zero, abs_zero, zero_add]
          linarith
    · exact (claimPQ_eq9_smass_true pc s _ fun _ _ _ _ _ _ _ => Or.inl hω).trans hE0
  · -- second test
    have hsplit : (pc.b : ℝ) ^ (Q2.B pc) =
        (pc.b : ℝ) ^ H4.IntQ.C2.v0 pc.base ℓ * (pc.b : ℝ) ^ ((Q2.B pc) - H4.IntQ.C2.v0 pc.base ℓ) := by
      rw [← pow_add, Nat.add_sub_cancel' hv0B]
    refine (claimPQ_eq9_to_base pc s hs _ l 0 ((Q2.B pc) - H4.IntQ.C2.v0 pc.base ℓ)
      fun k1 k2 x M u t t' h => ?_).trans
      (hbase l 0 ((Q2.B pc) - H4.IntQ.C2.v0 pc.base ℓ) (Or.inl hl0) (le_trans (Nat.sub_le _ _) hBA) ?_)
    · unfold claimPQ_eq9_T2
      rw [claimPQ_eq9_a_zero]
      simp only [Int.cast_zero, zero_mul, add_zero] at h
      convert h using 2
      rw [hsplit]; field_simp
    · have h : |(l : ℝ)| * (pc.base.Y : ℝ) ^ (0.008 : ℝ) * (pc.b : ℝ) ^ H4.IntQ.C2.v0 pc.base ℓ
          ≤ (pc.b : ℝ) ^ (Q2.B pc) := h3 l hl2
      rw [hsplit] at h
      have hp : (0 : ℝ) < (pc.b : ℝ) ^ H4.IntQ.C2.v0 pc.base ℓ := by positivity
      simp only [Int.cast_zero, abs_zero, add_zero]
      nlinarith
  · -- mixed test, label 1 at corner 0
    by_cases hω : i = false ∧ ω = fun _ => false
    · obtain ⟨hi, hω⟩ := hω
      subst hi
      by_cases hz : (l : ℝ) / (pc.b : ℝ) ^ (Q2.B pc) + n / (pc.b : ℝ) ^ v = 0
      · exact (claimPQ_eq9_smass_true pc s _ fun _ _ _ _ _ _ _ =>
          Or.inr (Or.inl ⟨⟨rfl, hω⟩, hz⟩)).trans hE0
      · have hk0 : kl + kn ≠ 0 := by
          intro h0
          apply hz
          have := hid 1 1
          have h0' : (kl : ℝ) + kn = 0 := by exact_mod_cast h0
          rw [show (kl : ℝ) * 1 + (kn : ℝ) * 1 = (kl : ℝ) + kn by ring, h0'] at this
          simp only [zero_div, mul_one] at this
          linarith
        refine (claimPQ_eq9_to_base pc s hs _ (kl + kn) 0 w
          fun k1 k2 x M u t t' h => Or.inr (Or.inr ?_)).trans
          (hbase (kl + kn) 0 w (Or.inl hk0) (max_le hBA hvA) ?_)
        · rw [claimPQ_eq9_a_zero, hω, claimPQ_eq9_a_zero, ← hid]
          simp only [Int.cast_zero, zero_mul, add_zero] at h
          convert h using 2
          push_cast; ring
        · simp only [Int.cast_zero, abs_zero, add_zero]
          have : |((kl + kn : ℤ) : ℝ)| ≤ |(kl : ℝ)| + |(kn : ℝ)| := by
            push_cast; exact abs_add_le _ _
          nlinarith
    · exact (claimPQ_eq9_smass_true pc s _ fun _ _ _ _ _ _ _ => Or.inl hω).trans hE0
  · -- mixed test, label 2 at corner 0 (no exclusion)
    by_cases hω : i = true ∧ ω = fun _ => false
    · obtain ⟨hi, hω⟩ := hω
      subst hi
      refine (claimPQ_eq9_to_base pc s hs _ kl kn w
        fun k1 k2 x M u t t' h => Or.inr (Or.inr ?_)).trans
        (hbase kl kn w (Or.inl hkl0) (max_le hBA hvA) habs)
      rw [claimPQ_eq9_a_zero, hω, claimPQ_eq9_a_zero, ← hid]
      exact h
    · exact (claimPQ_eq9_smass_true pc s _ fun _ _ _ _ _ _ _ => Or.inl hω).trans hE0

theorem claimPQ_eq9_basic2 (b : ℕ) (P : ℤ[X]) :
    PRegimeQ b P (fun pp => 0 < pp.η1 ∧ pp.η1 ≤ 1 / 1000 ∧ 0 < pp.χ ∧ pp.χ ≤ 1) := by
  intro m E hE a0 c0 l' ha hc0 CP hCP
  exact ⟨0, fun k _ _ => ⟨1 / 1000, by norm_num, fun η1 h1 h2 =>
    ⟨1, one_pos, fun χ h3 h4 => ⟨h1, h2.le, h3, h4.le⟩⟩⟩⟩

theorem claimPQ_eq9_bnd_mono (b : ℕ) (u : ℝ) (pcs : ℕ → ℕ → PCtx) (F G : claimPQ_eq9_FT)
    (hFG : ∀ pc ℓ N s l n v i ω, F pc ℓ N s l n v i ω ≤ G pc ℓ N s l n v i ω)
    (hG : claimPQ_eq9_Bnd b u pcs G) : claimPQ_eq9_Bnd b u pcs F := by
  obtain ⟨θ, hθ, ℓ1, hℓ1, H⟩ := hG
  refine ⟨θ, hθ, ℓ1, hℓ1, fun ℓ hℓ hℓ' Nmax => ?_⟩
  obtain ⟨C, hC, ν0, K⟩ := H ℓ hℓ hℓ' Nmax
  exact ⟨C, hC, ν0, fun ν hν K' hK N hN s hs l n h1 h2 h3 h4 v hv i ω =>
    (hFG _ _ _ _ _ _ _ _ _).trans (K ν hν K' hK N hN s hs l n h1 h2 h3 h4 v hv i ω)⟩

/-- the four distinguished-corner tests (proved from the base estimate). -/
theorem claimPQ_eq9_easy (hms : claimPQ_mass) (hst : claimPQ_stability) :
    claimPQ_eq9_Est (fun pc ℓ N s l n v i ω => max (max (max (claimPQ_eq9_F1z pc ℓ N s l n v i ω)
      (claimPQ_eq9_F2 pc ℓ N s l n v i ω)) (claimPQ_eq9_F3 pc ℓ N s l n v i ω))
      (claimPQ_eq9_F4 pc ℓ N s l n v i ω)) := by
  intro b hb P hd hlead γ hγ D u hu
  refine pregimeQ_mono (pregimeQ_and (claimPQ_eq9_basic2 b P)
    (pregimeQ_and (claimPQ_eq9_base hms hst b hb P hd hlead γ hγ D u hu)
      (claimPQ_L_growth_holds b hb P hd u hu))) ?_
  rintro pp ⟨⟨hη, hη', hχ, hχ1⟩, hbase, hLg⟩ ν1 bands hbands
  obtain ⟨θ, hθ, C, hC, νb, HB⟩ := hbase ν1 bands hbands
  refine ⟨θ, hθ, 1 / 100000, by norm_num, fun ℓ hℓ hℓ' Nmax => ?_⟩
  obtain ⟨θ', hθ', νL, HL⟩ := hLg ν1 bands hbands ℓ hℓ
  refine ⟨C, hC, max (max νb νL) 100,
    fun ν hν K hK N hN s hs l n hl1 hl2 hn1 hn2 v hv i ω => ?_⟩
  have hνb : νb ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hν
  have hνL : νL ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hν
  have hν100 : 100 ≤ ν := le_trans (le_max_right _ _) hν
  set pc : PCtx := ⟨b, P, pp.at b ν K, ν, K, bands ν K⟩ with hpc
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have hlexp : 1 ≤ pc.lexp ℓ := by
    by_contra h0
    have h0' : pc.lexp ℓ = 0 := by omega
    have hL := HL ν hνL K hK
    have hL1 : (pc.L ℓ : ℝ) = 1 := by
      show ((b ^ pc.lexp ℓ : ℕ) : ℝ) = 1
      rw [h0']; simp
    have hX : (1 : ℝ) < (b : ℝ) ^ ν := one_lt_pow₀ hb1 (by omega)
    have := Real.one_lt_rpow hX hθ'
    have hL' : ((b : ℝ) ^ ν) ^ θ' ≤ (pc.L ℓ : ℝ) := hL
    rw [hL1] at hL'
    linarith
  have hE0 : 0 ≤ C * pc.Xr ^ (-θ) := by
    have : (0 : ℝ) ≤ pc.Xr := by show (0 : ℝ) ≤ (b : ℝ) ^ ν; positivity
    positivity
  obtain ⟨e1, e2, e3, e4⟩ := claimPQ_eq9_easy_ct pc hb hη' hη hχ hχ1 ℓ hℓ hℓ'.le hlexp hν100 s hs
    l n hl1 hl2 hn1 hn2 v hv i ω _ hE0 (fun k k' w hk hw hkw => HB ν hνb K hK k k' w hk hw hkw)
  exact max_le (max_le (max_le e1 e2) e3) e4

/-! ### Single corners `ω ≠ 0`: undoing path shifts -/


/-- INT `claim_eq9_undo` at one `(x, M)`, with step-dependent draw laws `dl i` (normalized). -/
theorem claimPQ_eq9_undo_core (ct : Ctx) {N : ℕ} (s : Sched ct.H N) (hs : ct.SchedOK s)
    (ω : Fin N → Bool) (E : ℤ → Prop) (x : ℤ) (M : ℕ) (jw0 : ℝ) (hjw0 : 0 ≤ jw0)
    (dl : Fin N → Fin ct.H → ℕ → ℕ → ℤ → ℕ → ℝ)
    (hdl0 : ∀ i (hb : Fin ct.H) M p c t, 0 ≤ dl i hb M p c t)
    (hdl1 : ∀ i (hb : Fin ct.H) M p c, ∑ t ∈ Finset.range (ct.G hb), dl i hb M p c t ≤ 1) :
    ∑ u ∈ ct.ubox, ∑ t ∈ ct.tbox s, ∑ t' ∈ ct.tbox s,
      (if E (ct.zc s x M u t t' ω) then 0 else
        jw0 * (∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹) *
          ∏ i, (dl i (s.band i) M (s.hi i) (ct.cornerPos s x M u t t' i) (t i) *
            dl i (s.band i) M (s.hi i) (ct.cornerPos s x M u t t' i) (t' i))) ≤
      ∑ u ∈ ct.ubox, (if E (x + ∑ h : Fin ct.H, ct.q h M * (u h : ℤ)) then 0
        else jw0 * ∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹) +
      jw0 * ∑ i : Fin N, (ct.G (s.band i) : ℝ) / ct.R (s.band i) := by
  classical
  set w : ℝ := ∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹ with hw
  set F : Fin N → (Fin ct.H → ℕ) → (Fin N → ℕ) → (Fin N → ℕ) → ℝ := fun i u t t' =>
    dl i (s.band i) M (s.hi i) (ct.cornerPos s x M u t t' i) (t i) *
      dl i (s.band i) M (s.hi i) (ct.cornerPos s x M u t t' i) (t' i) with hF
  set D : Fin N → ℕ → ℕ → ℤ := fun i a b => if ω i then (a : ℤ) - b else 0 with hD
  set ψ : (Fin ct.H → ℤ) → ℝ := fun v =>
    if E (x + ∑ h : Fin ct.H, ct.q h M * v h) then 0 else 1 with hψ
  set Gs : Fin N → ℕ := fun i => ct.G (s.band i) with hGs
  have habs := claim_eq9_undo_abs s.band (fun h : Fin ct.H => ct.R h) Gs F
    (fun i u t t' => mul_nonneg (hdl0 _ _ _ _ _ _) (hdl0 _ _ _ _ _ _))
    (by
      intro j u h a t t' hjh
      have hc : ct.cornerPos s x M (Function.update u h a) t t' j = ct.cornerPos s x M u t t' j := by
        unfold Ctx.cornerPos
        congr 2
        refine Finset.sum_congr rfl fun h' _ => ?_
        by_cases hlt : h' < s.band j
        · have : h' ≠ h := fun e => by subst e; exact absurd hjh (not_le.2 hlt)
          simp [hlt, Function.update_of_ne this]
        · simp [hlt]
      simp only [hF, hc])
    (by
      intro i u t t' t2 t2' h
      have hc : ct.cornerPos s x M u t t' i = ct.cornerPos s x M u t2 t2' i := by
        unfold Ctx.cornerPos
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : s.corner i j = true
        · have hlt := (hs i).2.2.2.2 j hj
          have := h j (Or.inl (by exact_mod_cast hlt))
          simp [hj, this.1, this.2]
        · simp [hj]
      simp only [hF]
      rw [hc, (h i (Or.inr rfl)).1, (h i (Or.inr rfl)).2])
    (by
      intro i u t t'
      have hc : ∀ a b, ct.cornerPos s x M u (Function.update t i a) (Function.update t' i b) i
          = ct.cornerPos s x M u t t' i := by
        intro a b
        unfold Ctx.cornerPos
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hji : j = i
        · subst hji
          have : s.corner j j = false := by
            by_contra hh
            have := (hs j).2.2.2.2 j (by simpa using hh)
            exact lt_irrefl _ this
          simp [this]
        · simp [Function.update_of_ne hji]
      simp only [hF, hc, Function.update_self, hGs]
      rw [← Finset.sum_mul_sum]
      exact mul_le_one₀ (hdl1 _ _ _ _ _) (Finset.sum_nonneg fun _ _ => hdl0 _ _ _ _ _ _)
        (hdl1 _ _ _ _ _))
    D
    (by
      intro i a b ha hb
      simp only [hD]
      split_ifs
      · push_cast
        rw [abs_le]
        have : (a : ℝ) < Gs i := by exact_mod_cast ha
        have : (b : ℝ) < Gs i := by exact_mod_cast hb
        constructor <;> nlinarith [(Nat.cast_nonneg a : (0 : ℝ) ≤ a),
          (Nat.cast_nonneg b : (0 : ℝ) ≤ b)]
      · simp)
    ψ (fun v => by simp only [hψ]; split_ifs <;> norm_num)
    (fun v => by simp only [hψ]; split_ifs <;> norm_num) Finset.univ
  have hbox : claim_eq9_box Gs Finset.univ = ct.tbox s := by
    unfold claim_eq9_box Ctx.tbox
    simp [hGs]
  rw [hbox] at habs
  have hzc : ∀ u t t', ct.zc s x M u t t' ω = x + ∑ h : Fin ct.H, ct.q h M *
      ((u h : ℤ) + ∑ i ∈ Finset.univ, if s.band i = h then D i (t i) (t' i) else 0) := by
    intro u t t'
    have key : (∑ i : Fin N, if ω i then ct.q (s.band i) M * ((t i : ℤ) - t' i) else 0) =
        ∑ h : Fin ct.H, ct.q h M *
          ∑ i ∈ Finset.univ, (if s.band i = h then D i (t i) (t' i) else 0) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [mul_ite, mul_zero]
      rw [Finset.sum_ite_eq]
      simp only [Finset.mem_univ, if_true, hD]
      split_ifs <;> simp
    unfold Ctx.zc
    rw [key]
    simp only [mul_add, Finset.sum_add_distrib]
    ring
  have e1 : ∑ u ∈ ct.ubox, ∑ t ∈ ct.tbox s, ∑ t' ∈ ct.tbox s,
      (if E (ct.zc s x M u t t' ω) then 0 else
        jw0 * w * ∏ i, (dl i (s.band i) M (s.hi i) (ct.cornerPos s x M u t t' i) (t i) *
            dl i (s.band i) M (s.hi i) (ct.cornerPos s x M u t t' i) (t' i))) =
      jw0 * ∑ u ∈ Fintype.piFinset (fun h : Fin ct.H => Finset.range (ct.R h)), w *
        ∑ t ∈ ct.tbox s, ∑ t' ∈ ct.tbox s, (∏ j ∈ Finset.univ, F j u t t') *
          ψ (fun h => (u h : ℤ) + ∑ i ∈ Finset.univ,
            if s.band i = h then D i (t i) (t' i) else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t' _ => ?_
    rw [hzc]
    simp only [hψ, hF]
    split_ifs <;> ring
  have e2 : ∑ u ∈ ct.ubox, (if E (x + ∑ h : Fin ct.H, ct.q h M * (u h : ℤ)) then 0
      else jw0 * w) =
      jw0 * ∑ u ∈ Fintype.piFinset (fun h : Fin ct.H => Finset.range (ct.R h)),
        w * ψ (fun h => (u h : ℤ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [hψ]
    split_ifs <;> ring
  rw [e1, e2, ← mul_add]
  exact mul_le_mul_of_nonneg_left habs hjw0

theorem claimPQ_eq9_dlaw_sum (pc : PCtx) (kk : ℕ) (hb : Fin pc.base.H) (M p : ℕ) (c : ℤ) :
    ∑ t ∈ Finset.range (pc.base.G hb), (pc.lab kk).dlaw hb M p c t ≤ 1 := by
  have hdw0 : ∀ t, 0 ≤ (pc.lab kk).dwt hb M p c t :=
    fun t => Finset.prod_nonneg fun _ _ => le_max_left _ _
  show ∑ t ∈ Finset.range ((pc.lab kk).G hb), (pc.lab kk).dlaw hb M p c t ≤ 1
  unfold Ctx.dlaw
  rw [← Finset.sum_div]
  exact div_le_one_of_le₀ le_rfl (Finset.sum_nonneg fun _ _ => hdw0 _)

/-- INT `claim_eq9_undo` for the pair: for an event depending only on `(k₁, k₂)` and the
terminal corner `z_ω`, undo the path shifts (cost `∑ G_h/R_h`); draws of either label are
normalized. Proved from `claim_eq9_undo_abs` (via `claimPQ_eq9_undo_core`). -/
theorem claimPQ_eq9_undo (pc : PCtx) {N : ℕ} (s : PSched pc.H N) (hs : pc.SchedOKP s)
    (ω : Fin N → Bool) (E : ℕ → ℕ → ℤ → Prop) :
    claimPQ_eq9_smass pc s (fun k1 k2 x M u t t' => E k1 k2 (pc.zc s x M u t t' ω)) ≤
      claimPQ_eq9_tmass pc E +
      (∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ pc.xret, ∑ M ∈ Q2.Mset pc, Q2.jw pc x M k1 k2) *
        ∑ i : Fin N, (pc.base.G (s.band i) : ℝ) / pc.base.R (s.band i) := by
  unfold claimPQ_eq9_smass claimPQ_eq9_tmass
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k1 _ => ?_
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k2 _ => ?_
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun M _ => ?_
  exact claimPQ_eq9_undo_core pc.base s.toSched hs ω (E k1 k2) x M (Q2.jw pc x M k1 k2)
    (Q2.jw_nonneg pc _ _ _ _) (fun i => (pc.lab (kOf k1 k2 (s.lab i))).dlaw)
    (fun i hb M p c t => (pc.lab _).dlaw_nonneg hb M p c t)
    (fun i (hb : Fin pc.base.H) M p c => claimPQ_eq9_dlaw_sum pc _ hb M p c)

theorem claimPQ_eq9_tmass_congr (pc : PCtx) (F G : ℕ → ℕ → ℤ → Prop)
    (h : ∀ k1 k2 z, F k1 k2 z ↔ G k1 k2 z) : claimPQ_eq9_tmass pc F = claimPQ_eq9_tmass pc G := by
  unfold claimPQ_eq9_tmass
  refine Finset.sum_congr rfl fun k1 _ => Finset.sum_congr rfl fun k2 _ =>
    Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun M _ =>
      Finset.sum_congr rfl fun u _ => ?_
  by_cases hF : F k1 k2 ((x : ℤ) + ∑ h : Fin pc.H, pc.base.q h M * (u h : ℤ))
  · rw [if_pos hF, if_pos ((h _ _ _).1 hF)]
  · rw [if_neg hF, if_neg (fun hG => hF ((h _ _ _).2 hG))]

set_option maxHeartbeats 2000000 in
/-- first test at corners `ω ≠ 0`, either label: from `claimPQ_eq9_undo` and the base. -/
theorem claimPQ_eq9_bnd_T1path (h5 : claimPQ_eq5quad) (hst : claimPQ_stability)
    (hms : claimPQ_mass) : claimPQ_eq9_Est claimPQ_eq9_F1p := by
  intro b hb P hd hlead γ hγ D u hu
  refine pregimeQ_mono (pregimeQ_and (claimPQ_eq9_basic2 b P)
    (pregimeQ_and (claimPQ_eq9_base hms hst b hb P hd hlead γ hγ D u hu)
      (pregimeQ_and (hms b hb P hd hlead γ hγ D u hu) (claimPQ_L_growth_holds b hb P hd u hu)))) ?_
  rintro pp ⟨⟨hη, hη', hχ, hχ1⟩, hbase, hms, hLg⟩ ν1 bands hbands
  obtain ⟨θb, hθb, Cb, hCb, νb, HB⟩ := hbase ν1 bands hbands
  obtain ⟨cm, hcm, Cm, hCm, νm, Hm⟩ := hms ν1 bands hbands
  obtain ⟨θY, hθY, νY, HY⟩ := hLg ν1 bands hbands 1 one_pos
  obtain ⟨n2, H2⟩ := claim_eq9_tend b hb θY hθY 2
  refine ⟨min θb (θY / 2), lt_min hθb (by positivity), 1 / 100000, by norm_num,
    fun ℓ hℓ hℓ' Nmax => ?_⟩
  obtain ⟨θ', hθ', νL, HL⟩ := hLg ν1 bands hbands ℓ hℓ
  refine ⟨Cb + (1 + Cm) * (Nmax * 2), by positivity,
    max (max (max νb νm) (max νY νL)) (max n2 100),
    fun ν hν K hK N hN s hs l n hl1 hl2 hn1 hn2 v hv i ω => ?_⟩
  have hνb : νb ≤ ν := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _)
    (le_max_left _ _))) hν
  have hνm : νm ≤ ν := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _)
    (le_max_left _ _))) hν
  have hνY : νY ≤ ν := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
    (le_max_left _ _))) hν
  have hνL : νL ≤ ν := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
    (le_max_left _ _))) hν
  have hn2' : n2 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν
  have hν100 : 100 ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hν
  set pc : PCtx := ⟨b, P, pp.at b ν K, ν, K, bands ν K⟩ with hpc
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  set X : ℝ := (b : ℝ) ^ ν with hXdef
  have hX1' : (1 : ℝ) < X := one_lt_pow₀ hb1 (by omega)
  have hX1 : (1 : ℝ) ≤ X := hX1'.le
  have hX0 : (0 : ℝ) < X := by linarith
  have hlexp : 1 ≤ pc.lexp ℓ := by
    by_contra h0
    have h0' : pc.lexp ℓ = 0 := by omega
    have hL : X ^ θ' ≤ (pc.L ℓ : ℝ) := HL ν hνL K hK
    have hL1 : (pc.L ℓ : ℝ) = 1 := by
      show ((b ^ pc.lexp ℓ : ℕ) : ℝ) = 1
      rw [h0']; simp
    have := Real.one_lt_rpow hX1' hθ'
    rw [hL1] at hL
    linarith
  obtain ⟨hv0B, hBA, -, h4⟩ := H4.IntQ.eq9_num pc.base hb hη' hη hχ hχ1 ℓ hℓ hℓ'.le hlexp hν100
  obtain ⟨hv0v, hvA⟩ := H4.IntQ.eq9_mem_endpts pc.base ℓ (hv0B.trans hBA) v hv
  have hpow : ∀ e, min θb (θY / 2) ≤ e → X ^ (-e) ≤ X ^ (-min θb (θY / 2)) :=
    fun e he => Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have hRHS0 : 0 ≤ (Cb + (1 + Cm) * (Nmax * 2)) * X ^ (-min θb (θY / 2)) := by positivity
  by_cases hω : ω = fun _ => false
  · exact (claimPQ_eq9_smass_true pc s _ fun _ _ _ _ _ _ _ => Or.inl hω).trans hRHS0
  set E : ℕ → ℕ → ℤ → Prop := fun k1 k2 z => claimPQ_eq9_Yq pc ≤
    dist1 (n * claimPQ_eq9_a0 pc k1 k2 i z / (b : ℝ) ^ v) with hE
  have h1 := claimPQ_eq9_smass_anti pc s
    (fun k1 k2 x M u t t' => E k1 k2 (pc.zc s x M u t t' ω))
    (fun k1 k2 x M u t t' => (ω = fun _ => false) ∨ claimPQ_eq9_T1 pc s x M k1 k2 u t t' n v i ω)
    (fun k1 k2 x M u t t' h => Or.inr h)
  have h2 := claimPQ_eq9_undo pc s hs ω E
  -- base term
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn1
  have hb1' : (1 : ℝ) ≤ b := hb1.le
  have hsn : 2 * (|(n : ℝ)| * (pc.base.Y : ℝ) ^ (0.008 : ℝ)) ≤ (b : ℝ) ^ v :=
    (h4 n hn2).trans (pow_le_pow_right₀ hb1' hv0v)
  have hnn : (0 : ℝ) ≤ |(n : ℝ)| * (pc.base.Y : ℝ) ^ (0.008 : ℝ) := by positivity
  have h3 : claimPQ_eq9_tmass pc E ≤ Cb * X ^ (-θb) := by
    cases i
    · rw [claimPQ_eq9_tmass_congr pc E _ (fun k1 k2 z => by
        show _ ↔ claimPQ_eq9_Yq pc ≤ dist1 (((n : ℝ) * claimPQ_eq9_a0 pc k1 k2 false z +
          ((0 : ℤ) : ℝ) * claimPQ_eq9_a0 pc k1 k2 true z) / (pc.b : ℝ) ^ v)
        simp only [hE, Int.cast_zero, zero_mul, add_zero]; rfl)]
      refine HB ν hνb K hK n 0 v (Or.inl hn0) hvA ?_
      simp only [Int.cast_zero, abs_zero, add_zero]
      show |(n : ℝ)| * (pc.base.Y : ℝ) ^ (0.008 : ℝ) ≤ (b : ℝ) ^ v
      linarith
    · rw [claimPQ_eq9_tmass_congr pc E _ (fun k1 k2 z => by
        show _ ↔ claimPQ_eq9_Yq pc ≤ dist1 ((((0 : ℤ) : ℝ) * claimPQ_eq9_a0 pc k1 k2 false z +
          (n : ℝ) * claimPQ_eq9_a0 pc k1 k2 true z) / (pc.b : ℝ) ^ v)
        simp only [hE, Int.cast_zero, zero_mul, zero_add]; rfl)]
      refine HB ν hνb K hK 0 n v (Or.inr hn0) hvA ?_
      simp only [Int.cast_zero, abs_zero, zero_add]
      show |(n : ℝ)| * (pc.base.Y : ℝ) ^ (0.008 : ℝ) ≤ (b : ℝ) ^ v
      linarith
  -- mass
  have hjw0 : ∀ (x : ℤ) M k1 k2, 0 ≤ Q2.jw pc x M k1 k2 := fun x M k1 k2 => Q2.jw_nonneg pc x M k1 k2
  have h5 : ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ pc.xret, ∑ M ∈ Q2.Mset pc,
      Q2.jw pc x M k1 k2 ≤ 1 + Cm := by
    have hm1 : |∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN,
        ∑ M ∈ Q2.Mset pc, Q2.jw pc x M k1 k2 - 1| ≤ Cm * X ^ (-cm) := (Hm ν hνm K hK).1
    have hsub : ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ pc.xret, ∑ M ∈ Q2.Mset pc,
        Q2.jw pc x M k1 k2 ≤ ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN,
          ∑ M ∈ Q2.Mset pc, Q2.jw pc x M k1 k2 := by
      refine Finset.sum_le_sum fun k1 _ => Finset.sum_le_sum fun k2 _ => ?_
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun x _ _ =>
        Finset.sum_nonneg fun M _ => hjw0 _ _ _ _
      intro x hx
      have : 2 * pc.b * pc.Xn ≤ pc.xN := by unfold PCtx.xN; nlinarith
      simp only [PCtx.xret, Finset.mem_Ico, Finset.mem_range] at hx ⊢
      omega
    have hXc : X ^ (-cm) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hX1 (by linarith)
    have := le_abs_self (∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN,
        ∑ M ∈ Q2.Mset pc, Q2.jw pc x M k1 k2 - 1)
    have : Cm * X ^ (-cm) ≤ Cm := mul_le_of_le_one_right hCm hXc
    linarith
  -- Y ≥ X^θY and G/R
  have hY : X ^ θY ≤ (pc.base.Y : ℝ) := by
    have h1 : X ^ θY ≤ (pc.L 1 : ℝ) := HY ν hνY K hK
    have h2 := claim_eq9_L_le_Y pc.base hb
    have h3 : 1 < X ^ θY := Real.one_lt_rpow hX1' hθY
    by_contra hlt
    push_neg at hlt
    have : max 1 (pc.base.Y : ℝ) < X ^ θY := max_lt h3 hlt
    have : (pc.L 1 : ℝ) ≤ max 1 (pc.base.Y : ℝ) := h2
    linarith
  have hX2 : 2 ≤ X ^ θY := H2 ν hn2'
  have h6 : ∀ hh : Fin pc.H, (pc.base.G hh : ℝ) / pc.base.R hh ≤ 2 * X ^ (-(θY / 2)) := by
    intro hh
    have hηH : pc.base.η pc.base.H ≤ pc.base.η hh := by
      unfold Ctx.η
      have : pc.pr.χ ^ (2 * pc.base.H) ≤ pc.pr.χ ^ (2 * (hh : ℕ)) :=
        pow_le_pow_of_le_one hχ.le hχ1 (by
          have h2 : (hh : ℕ) < pc.bd.H := hh.2
          show 2 * (hh : ℕ) ≤ 2 * pc.bd.H; omega)
      exact mul_le_mul_of_nonneg_right this hη.le
    have hYle : (pc.base.Y : ℝ) ≤ X ^ pc.base.η pc.base.H := by
      show ((⌊X ^ pc.base.η pc.base.H⌋₊ : ℕ) : ℝ) ≤ X ^ pc.base.η pc.base.H
      exact Nat.floor_le (by positivity)
    have hθη : θY ≤ pc.base.η hh := by
      have : X ^ θY ≤ X ^ pc.base.η pc.base.H := hY.trans hYle
      have := (Real.rpow_le_rpow_left_iff hX1').1 this
      linarith
    set η := pc.base.η hh with hηdef
    have hXη2 : 2 ≤ X ^ η := hX2.trans (Real.rpow_le_rpow_of_exponent_le hX1 hθη)
    have hG : (pc.base.G hh : ℝ) ≤ X ^ (η / 2) := by
      show ((⌊X ^ (η / 2)⌋₊ : ℕ) : ℝ) ≤ X ^ (η / 2)
      exact Nat.floor_le (by positivity)
    have hR : X ^ η / 2 ≤ (pc.base.R hh : ℝ) := by
      show X ^ η / 2 ≤ ((⌊X ^ η⌋₊ : ℕ) : ℝ)
      have := Nat.sub_one_lt_floor (X ^ η)
      linarith
    have hRpos : (0 : ℝ) < pc.base.R hh := by linarith
    have hsq : X ^ (η / 2) * X ^ (η / 2) = X ^ η := by rw [← Real.rpow_add hX0]; ring_nf
    have hneg : X ^ (-(η / 2)) * X ^ (η / 2) = 1 := by rw [← Real.rpow_add hX0]; simp
    have hp : 0 < X ^ (η / 2) := by positivity
    have hmono : X ^ (-(η / 2)) ≤ X ^ (-(θY / 2)) :=
      Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
    rw [div_le_iff₀ hRpos]
    calc (pc.base.G hh : ℝ) ≤ X ^ (η / 2) := hG
      _ = 2 * X ^ (-(η / 2)) * (X ^ η / 2) := by
          rw [← hsq]; field_simp; nlinarith [hneg]
      _ ≤ 2 * X ^ (-(θY / 2)) * (pc.base.R hh : ℝ) := by gcongr
  have h7 : ∑ i : Fin N, (pc.base.G (s.band i) : ℝ) / pc.base.R (s.band i) ≤
      Nmax * 2 * X ^ (-(θY / 2)) := by
    calc ∑ i : Fin N, (pc.base.G (s.band i) : ℝ) / pc.base.R (s.band i)
        ≤ ∑ _i : Fin N, 2 * X ^ (-(θY / 2)) := Finset.sum_le_sum fun i _ => h6 _
      _ = N * (2 * X ^ (-(θY / 2))) := by simp
      _ ≤ Nmax * (2 * X ^ (-(θY / 2))) := by
          gcongr
      _ = _ := by ring
  have hS0 : 0 ≤ ∑ i : Fin N, (pc.base.G (s.band i) : ℝ) / pc.base.R (s.band i) :=
    Finset.sum_nonneg fun i _ => by positivity
  have a1 := mul_le_mul_of_nonneg_left (hpow θb (min_le_left _ _)) hCb
  have a2 := hpow (θY / 2) (min_le_right _ _)
  have h8 : (∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ pc.xret, ∑ M ∈ Q2.Mset pc,
      Q2.jw pc x M k1 k2) * ∑ i : Fin N, (pc.base.G (s.band i) : ℝ) / pc.base.R (s.band i) ≤
      (1 + Cm) * (Nmax * 2) * X ^ (-min θb (θY / 2)) := by
    calc _ ≤ (1 + Cm) * (Nmax * 2 * X ^ (-(θY / 2))) := mul_le_mul h5 h7 hS0 (by positivity)
      _ = (1 + Cm) * (Nmax * 2) * X ^ (-(θY / 2)) := by ring
      _ ≤ _ := by gcongr
  show claimPQ_eq9_F1p pc ℓ N s l n v i ω ≤ _
  refine le_trans h1 (le_trans h2 ?_)
  refine le_trans (add_le_add h3 h8) ?_
  change _ ≤ (Cb + (1 + Cm) * (Nmax * 2)) * X ^ (-min θb (θY / 2))
  nlinarith

theorem claimPQ_eq9_bnd_T1 (h5 : claimPQ_eq5quad) (hst : claimPQ_stability)
    (hms : claimPQ_mass) : claimPQ_eq9_Est claimPQ_eq9_F1 := by
  intro b hb P hd hlead γ hγ D u hu
  refine pregimeQ_mono (pregimeQ_and
    (claimPQ_eq9_easy hms hst b hb P hd hlead γ hγ D u hu)
    (claimPQ_eq9_bnd_T1path h5 hst hms b hb P hd hlead γ hγ D u hu)) ?_
  rintro pp ⟨h1, h2⟩ ν1 bands hbands
  set pcs : ℕ → ℕ → PCtx := fun ν K => ⟨b, P, pp.at b ν K, ν, K, bands ν K⟩
  have hX : ∀ ν K, 1 ≤ (pcs ν K).Xr := fun ν K =>
    one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ b))
  have hz := claimPQ_eq9_bnd_mono b u pcs claimPQ_eq9_F1z _
    (fun pc ℓ N s l n v i ω => (le_max_left _ _).trans ((le_max_left _ _).trans
      (le_max_left _ _))) (h1 ν1 bands hbands)
  refine claimPQ_eq9_bnd_mono b u pcs claimPQ_eq9_F1 _ ?_
    (claimPQ_eq9_bnd_max b u pcs hX _ _ hz (h2 ν1 bands hbands))
  intro pc ℓ N s l n v i ω
  by_cases hω : ω = fun _ => false
  · refine le_trans (le_of_eq ?_) (le_max_left _ _)
    simp only [claimPQ_eq9_F1, claimPQ_eq9_F1z, claimPQ_eq9_smass, hω]
    simp
  · refine le_trans (le_of_eq ?_) (le_max_right _ _)
    simp only [claimPQ_eq9_F1, claimPQ_eq9_F1p, claimPQ_eq9_smass, hω]
    simp

theorem claimPQ_eq9_bnd_T2 (h5 : claimPQ_eq5quad) (hst : claimPQ_stability)
    (hms : claimPQ_mass) : claimPQ_eq9_Est claimPQ_eq9_F2 := by
  intro b hb P hd hlead γ hγ D u hu
  exact pregimeQ_mono (claimPQ_eq9_easy hms hst b hb P hd hlead γ hγ D u hu)
    fun _ h ν1 bands hbands => claimPQ_eq9_bnd_mono b u _ claimPQ_eq9_F2 _
      (fun _ _ _ _ _ _ _ _ _ => (le_max_right _ _).trans ((le_max_left _ _).trans
        (le_max_left _ _))) (h ν1 bands hbands)

theorem claimPQ_eq9_bnd_T3same (h5 : claimPQ_eq5quad) (hst : claimPQ_stability)
    (hms : claimPQ_mass) : claimPQ_eq9_Est claimPQ_eq9_F3 := by
  intro b hb P hd hlead γ hγ D u hu
  exact pregimeQ_mono (claimPQ_eq9_easy hms hst b hb P hd hlead γ hγ D u hu)
    fun _ h ν1 bands hbands => claimPQ_eq9_bnd_mono b u _ claimPQ_eq9_F3 _
      (fun _ _ _ _ _ _ _ _ _ => (le_max_right _ _).trans (le_max_left _ _)) (h ν1 bands hbands)

/-- mixed test, label 2 at corner 0 against the distinguished slope (PR l.48; from the base
estimate, whose count carries the coefficient `2·lead·(k k₁² + k' k₂²)` of `x`). -/
theorem claimPQ_eq9_bnd_T3lab (h5 : claimPQ_eq5quad) (hst : claimPQ_stability)
    (hms : claimPQ_mass) : claimPQ_eq9_Est claimPQ_eq9_F4 := by
  intro b hb P hd hlead γ hγ D u hu
  exact pregimeQ_mono (claimPQ_eq9_easy hms hst b hb P hd hlead γ hγ D u hu)
    fun _ h ν1 bands hbands => claimPQ_eq9_bnd_mono b u _ claimPQ_eq9_F4 _
      (fun _ _ _ _ _ _ _ _ _ => le_max_right _ _) (h ν1 bands hbands)

theorem claimPQ_eq9_sumu (pc : PCtx) :
    ∑ u ∈ pc.base.ubox, ∏ h : Fin pc.H, ((pc.base.R h : ℝ))⁻¹ ≤ 1 := by
  unfold Ctx.ubox
  refine le_trans (le_of_eq (Finset.prod_univ_sum (ι := Fin pc.base.H)
    (fun h => Finset.range (pc.base.R h)) (fun h (_ : ℕ) => ((pc.base.R h : ℝ))⁻¹)).symm) ?_
  refine Finset.prod_le_one₀ (fun h _ => ?_) fun h _ => ?_
  · exact Finset.sum_nonneg fun _ _ => inv_nonneg.2 (Nat.cast_nonneg _)
  · simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    by_cases h0 : (pc.base.R h : ℝ) = 0
    · simp [h0]
    · rw [mul_inv_cancel₀ h0]

/-- the pair sampling law has mass at most the `(k₁, k₂, x, M)`-mass on `x ∈ [X, 2bX)`. -/
theorem claimPQ_eq9_lawMass_le (pc : PCtx) {N : ℕ} (s : PSched pc.H N) (hs : pc.SchedOKP s) :
    Q2.lawMass pc s ≤ ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ pc.xret, ∑ M ∈ Q2.Mset pc,
      Q2.jw pc x M k1 k2 := by
  have h1 : Q2.lawMass pc s = claimPQ_eq9_smass pc s (fun _ _ _ _ _ _ _ => False) := by
    unfold Q2.lawMass claimPQ_eq9_smass
    simp
  rw [h1]
  refine (claimPQ_eq9_drawfree pc s hs (fun _ _ _ _ _ => False)).trans ?_
  refine Finset.sum_le_sum fun k1 _ => Finset.sum_le_sum fun k2 _ =>
    Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun M _ => ?_
  simp only [if_false]
  rw [← Finset.mul_sum]
  have := claimPQ_eq9_sumu pc
  have h0 := Q2.jw_nonneg pc x M k1 k2
  nlinarith

/-- the phase of the mixed test: `l a_{1,0}/U + n a_{i,ω}/b^v`. -/
def claimPQ_eq9_mphase (pc : PCtx) {N : ℕ} (s : PSched pc.H N) (x : ℤ) (M k1 k2 : ℕ)
    (u : Fin pc.H → ℕ) (t t' : Fin N → ℕ) (l n : ℤ) (v : ℕ) (i : Bool) (ω : Fin N → Bool) : ℝ :=
  l * claimPQ_eq9_a pc s x M k1 k2 u t t' false (fun _ => false) / (pc.b : ℝ) ^ (Q2.B pc) +
    n * claimPQ_eq9_a pc s x M k1 k2 u t t' i ω / (pc.b : ℝ) ^ v

/-- the `m`-th harmonic of the mixed phase in the pair sampling law. -/
def claimPQ_eq9_hsum (pc : PCtx) {N : ℕ} (s : PSched pc.H N) (l n : ℤ) (v : ℕ) (i : Bool)
    (ω : Fin N → Bool) (m : ℤ) : ℝ :=
  ‖∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ pc.xret, ∑ M ∈ Q2.Mset pc, ∑ u ∈ pc.base.ubox,
    ∑ t ∈ pc.tbox s, ∑ t' ∈ pc.tbox s, ((Q2.lawW pc s x M k1 k2 u t t' : ℝ) : ℂ) *
      Spec.e (m * claimPQ_eq9_mphase pc s x M k1 k2 u t t' l n v i ω)‖

/-! ### The draw move for the pair (INT `claim_eq9_move`, step-dependent draw laws) -/

/-- the mixed phase with distinguished polynomial `P1` and path polynomial `P2`. -/
def claimPQ_eq9_mphG (ct : Ctx) {N : ℕ} (s : Sched ct.H N) (x : ℤ) (M : ℕ) (u : Fin ct.H → ℕ)
    (t t' : Fin N → ℕ) (l n : ℤ) (v : ℕ) (ω : Fin N → Bool) (P1 P2 : ℤ[X]) (Bx : ℕ) : ℝ :=
  l * (((derivative P1).eval (ct.zc s x M u t t' (fun _ => false)) : ℤ) : ℝ) /
      (ct.b : ℝ) ^ Bx +
    n * (((derivative P2).eval (ct.zc s x M u t t' ω) : ℤ) : ℝ) / (ct.b : ℝ) ^ v

/-- conditional mean of the moved distinguished phase `κ P1'(z - q_h t)` under a draw law `π`. -/
def claimPQ_eq9_tsG (ct : Ctx) (π : ℕ → ℝ) (hh : Fin ct.H) (M : ℕ) (z : ℤ) (κ : ℝ)
    (P1 : ℤ[X]) : ℝ :=
  ‖∑ t ∈ Finset.range (ct.G hh), ((π t : ℝ) : ℂ) *
    Spec.e (κ * (((derivative P1).eval (z - ct.q hh M * t) : ℤ) : ℝ))‖

theorem claimPQ_eq9_phase_splitG (ct : Ctx) (Bx : ℕ) (P1 P2 : ℤ[X]) {N : ℕ} (s : Sched ct.H N) (l n : ℤ) (v : ℕ)
    (ω : Fin N → Bool) (m : ℤ) (i0 : Fin N) (hi0 : ω i0 = true) (x M : ℕ) (u' : Fin ct.H → ℕ)
    (t t' : Fin N → ℕ) (a b c : ℕ) :
    Spec.e (m * claimPQ_eq9_mphG ct s x M (Function.update u' (s.band i0) c)
      (Function.update t i0 a) (Function.update t' i0 b) l n v ω P1 P2 Bx) =
    Spec.e ((((m * l : ℤ) : ℝ) / (ct.b : ℝ) ^ Bx) * (((derivative P1).eval
      (claim_eq9_z0' ct x M u' (s.band i0) + ct.q (s.band i0) M * (c : ℤ)) : ℤ) : ℝ)) *
    Spec.e ((((m * n : ℤ) : ℝ) / (ct.b : ℝ) ^ v) * (((derivative P2).eval
      (claim_eq9_z0' ct x M u' (s.band i0) + ct.q (s.band i0) M * (((c : ℤ) + a) - b) +
        claim_eq9_ssh ct s ω i0 M t t') : ℤ) : ℝ)) := by
  rw [← H4.wi_e_add]
  unfold claimPQ_eq9_mphG Ctx.zc
  rw [claim_eq9_qsum_update ct M u' (s.band i0) c,
    claim_eq9_shsum_update ct s M ω i0 hi0 t t' a b]
  have e0 : (∑ i, if (fun _ => false : Fin N → Bool) i = true then ct.q (s.band i) M *
      (((Function.update t i0 a i : ℕ) : ℤ) - (Function.update t' i0 b i : ℕ)) else 0) = 0 := by
    simp
  rw [e0]
  have e1 : (x : ℤ) + (∑ h : Fin ct.H, ct.q h M * ((Function.update u' (s.band i0) 0 h : ℕ) : ℤ) +
      ct.q (s.band i0) M * c) + 0 = claim_eq9_z0' ct x M u' (s.band i0) + ct.q (s.band i0) M * c := by
    unfold claim_eq9_z0'; ring
  have e2 : (x : ℤ) + (∑ h : Fin ct.H, ct.q h M * ((Function.update u' (s.band i0) 0 h : ℕ) : ℤ) +
      ct.q (s.band i0) M * c) + (ct.q (s.band i0) M * ((a : ℤ) - b) +
        ∑ i, if ω i ∧ i ≠ i0 then ct.q (s.band i) M * ((t i : ℤ) - t' i) else 0) =
      claim_eq9_z0' ct x M u' (s.band i0) + ct.q (s.band i0) M * (((c : ℤ) + a) - b) +
        claim_eq9_ssh ct s ω i0 M t t' := by
    unfold claim_eq9_z0' claim_eq9_ssh; ring
  rw [e1, e2]
  congr 1
  push_cast
  ring

theorem claimPQ_eq9_tsum_eqG (ct : Ctx) (P1 : ℤ[X]) {N : ℕ} (s : Sched ct.H N) (i0 : Fin N) (x M : ℕ)
    (u' : Fin ct.H → ℕ) (t t' : Fin N → ℕ) (c : ℕ) (κ : ℝ) (π : ℕ → ℝ) :
    ‖∑ a ∈ Finset.range (ct.G (s.band i0)), ((π a : ℝ) : ℂ) * Spec.e (κ * (((derivative P1).eval
        (claim_eq9_z0' ct x M u' (s.band i0) + ct.q (s.band i0) M * ((c : ℤ) - a)) : ℤ) : ℝ))‖ =
      claimPQ_eq9_tsG ct π (s.band i0) M
        ((x : ℤ) + ∑ h : Fin ct.H, ct.q h M * ((Function.update u' (s.band i0) c h : ℕ) : ℤ)) κ P1 := by
  unfold claimPQ_eq9_tsG
  refine congrArg norm (Finset.sum_congr rfl fun a _ => ?_)
  rw [claim_eq9_qsum_update ct M u' (s.band i0) c]
  unfold claim_eq9_z0'
  congr 4
  ring

set_option maxHeartbeats 1000000 in
/-- INT `claim_eq9_move_fixed` with step-dependent draw laws and two polynomials. -/
theorem claimPQ_eq9_move_fixedG (ct : Ctx) (Bx : ℕ) (P1 P2 : ℤ[X]) (hG : ∀ hh : Fin ct.H, 1 ≤ ct.G hh)
    (hR : ∀ hh : Fin ct.H, 1 ≤ ct.R hh) {N : ℕ}
    (s : Sched ct.H N) (hs : ct.SchedOK s)
    (dlw : Fin N → Fin ct.H → ℕ → ℕ → ℤ → ℕ → ℝ)
    (hdw0 : ∀ i (hb : Fin ct.H) M p c a, 0 ≤ dlw i hb M p c a)
    (hdw1 : ∀ i (hb : Fin ct.H) M p c, ∑ a ∈ Finset.range (ct.G hb), dlw i hb M p c a = 1)
    (l n : ℤ) (v : ℕ) (ω : Fin N → Bool) (m : ℤ)
    (i0 : Fin N) (hi0 : ω i0 = true) (hmax0 : ∀ i, ω i = true → s.band i ≤ s.band i0)
    (x M : ℕ) (Λ' : (Fin ct.H → ℕ) → ℝ)
    (hΛ' : ∀ (u : Fin ct.H → ℕ) (p : ℕ) (c : ℤ),
      claimPQ_eq9_tsG ct (dlw i0 (s.band i0) M p c) (s.band i0) M
        ((x : ℤ) + ∑ h : Fin ct.H, ct.q h M * (u h : ℤ))
        (((m * l : ℤ) : ℝ) / (ct.b : ℝ) ^ Bx) P1 ≤ Λ' u) :
    ‖∑ u ∈ ct.ubox, ∑ t ∈ ct.tbox s, ∑ t' ∈ ct.tbox s,
      (((∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹) * ∏ i, (dlw i (s.band i) M (s.hi i)
        (ct.cornerPos s x M u t t' i) (t i) * dlw i (s.band i) M (s.hi i)
        (ct.cornerPos s x M u t t' i) (t' i)) : ℝ) : ℂ) *
        Spec.e (m * claimPQ_eq9_mphG ct s x M u t t' l n v ω P1 P2 Bx)‖ ≤
      ∑ u ∈ ct.ubox, (∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹) * Λ' u +
        2 * ((ct.G (s.band i0) : ℝ) / ct.R (s.band i0)) := by
  classical
  set hh := s.band i0 with hhh
  set w : ℝ := ∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹ with hw
  have hw0 : 0 ≤ w := Finset.prod_nonneg fun _ _ => inv_nonneg.2 (Nat.cast_nonneg _)
  set Gs : Fin N → ℕ := fun i => ct.G (s.band i) with hGs
  set dl : Fin N → (Fin ct.H → ℕ) → (Fin N → ℕ) → (Fin N → ℕ) → ℕ → ℝ := fun i u t t' a =>
    dlw i (s.band i) M (s.hi i) (ct.cornerPos s x M u t t' i) a with hdl
  set F : Fin N → (Fin ct.H → ℕ) → (Fin N → ℕ) → (Fin N → ℕ) → ℝ := fun i u t t' =>
    dl i u t t' (t i) * dl i u t t' (t' i) with hF
  set Φ : (Fin ct.H → ℕ) → (Fin N → ℕ) → (Fin N → ℕ) → ℂ := fun u t t' =>
    Spec.e (m * claimPQ_eq9_mphG ct s x M u t t' l n v ω P1 P2 Bx) with hΦ
  have hdl0 : ∀ i u t t' a, 0 ≤ dl i u t t' a := fun i u t t' a => hdw0 _ _ _ _ _ _
  have hF0 : ∀ i u t t', 0 ≤ F i u t t' := fun i u t t' => mul_nonneg (hdl0 _ _ _ _ _) (hdl0 _ _ _ _ _)
  -- corner invariances
  have hcU : ∀ j u (h : Fin ct.H) a t t', s.band j ≤ h →
      ct.cornerPos s x M (Function.update u h a) t t' j = ct.cornerPos s x M u t t' j := by
    intro j u h a t t' hjh
    unfold Ctx.cornerPos
    congr 2
    refine Finset.sum_congr rfl fun h' _ => ?_
    by_cases hlt : h' < s.band j
    · have : h' ≠ h := fun e => by subst e; exact absurd hjh (not_le.2 hlt)
      simp [hlt, Function.update_of_ne this]
    · simp [hlt]
  have hcT : ∀ i u t t' t2 t2', (∀ j, ((s.band j : ℕ) < s.band i ∨ j = i) →
      t j = t2 j ∧ t' j = t2' j) → ct.cornerPos s x M u t t' i = ct.cornerPos s x M u t2 t2' i := by
    intro i u t t' t2 t2' h
    unfold Ctx.cornerPos
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : s.corner i j = true
    · have hlt := (hs i).2.2.2.2 j hj
      have := h j (Or.inl (by exact_mod_cast hlt))
      simp [hj, this.1, this.2]
    · simp [hj]
  have hcS : ∀ i u t t' a b, ct.cornerPos s x M u (Function.update t i a)
      (Function.update t' i b) i = ct.cornerPos s x M u t t' i := by
    intro i u t t' a b
    unfold Ctx.cornerPos
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hji : j = i
    · subst hji
      have : s.corner j j = false := by
        by_contra hh'
        have := (hs j).2.2.2.2 j (by simpa using hh')
        exact lt_irrefl _ this
      simp [this]
    · simp [Function.update_of_ne hji]
  have hFU : ∀ j u (h : Fin ct.H) a t t', s.band j ≤ h →
      F j (Function.update u h a) t t' = F j u t t' := by
    intro j u h a t t' hjh; simp only [hF, hdl, hcU j u h a t t' hjh]
  have hFT : ∀ i u t t' t2 t2', (∀ j, ((s.band j : ℕ) < s.band i ∨ j = i) →
      t j = t2 j ∧ t' j = t2' j) → F i u t t' = F i u t2 t2' := by
    intro i u t t' t2 t2' h
    simp only [hF, hdl]
    rw [hcT i u t t' t2 t2' h, (h i (Or.inr rfl)).1, (h i (Or.inr rfl)).2]
  have hnorm1 : ∀ i u t t', ∑ a ∈ Finset.range (Gs i), ∑ b ∈ Finset.range (Gs i),
      F i u (Function.update t i a) (Function.update t' i b) = 1 := by
    intro i u t t'
    simp only [hF, hdl, hcS, Function.update_self, hGs]
    rw [← Finset.sum_mul_sum, hdw1, one_mul]
  -- zc invariance
  have hzc : ∀ j u t t' a b (ω' : Fin N → Bool), ω' j = false →
      ct.zc s x M u (Function.update t j a) (Function.update t' j b) ω' = ct.zc s x M u t t' ω' := by
    intro j u t t' a b ω' hj
    unfold Ctx.zc
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hij : i = j
    · subst hij; simp [hj]
    · simp [Function.update_of_ne hij]
  set J : Finset (Fin N) := Finset.univ.filter (fun j => (s.band i0 : ℕ) < s.band j) with hJ
  have hωJ : ∀ j ∈ J, ω j = false := by
    intro j hj
    simp only [hJ, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    by_contra h
    have := hmax0 j (by simpa using h)
    have : (s.band j : ℕ) ≤ s.band i0 := this
    omega
  have hΦJ : ∀ j ∈ J, ∀ u t t' a b, Φ u (Function.update t j a) (Function.update t' j b) = Φ u t t' := by
    intro j hj u t t' a b
    simp only [hΦ, claimPQ_eq9_mphG]
    rw [hzc j u t t' a b ω (hωJ j hj), hzc j u t t' a b (fun _ => false) rfl]
  have hJr : ∀ j ∈ J, ∀ i ∉ J, (s.band i : ℕ) < s.band j := by
    intro j hj i hi
    simp only [hJ, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj hi
    omega
  have hbox : ct.tbox s = claim_eq9_box Gs Finset.univ := by
    unfold claim_eq9_box Ctx.tbox; simp [hGs]
  -- step A/B: integrate out the later steps
  have hAB : ∑ u ∈ ct.ubox, ∑ t ∈ ct.tbox s, ∑ t' ∈ ct.tbox s,
      (((∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹) * ∏ i, (dlw i (s.band i) M (s.hi i)
        (ct.cornerPos s x M u t t' i) (t i) * dlw i (s.band i) M (s.hi i)
        (ct.cornerPos s x M u t t' i) (t' i)) : ℝ) : ℂ) *
        Spec.e (m * claimPQ_eq9_mphG ct s x M u t t' l n v ω P1 P2 Bx) =
      ∑ u ∈ ct.ubox, (w : ℂ) * ∑ t ∈ claim_eq9_box Gs Jᶜ, ∑ t' ∈ claim_eq9_box Gs Jᶜ,
        ((∏ i ∈ Jᶜ, F i u t t' : ℝ) : ℂ) * Φ u t t' := by
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← claim_eq9_intout (fun i => (s.band i : ℕ)) Gs (fun i t t' => F i u t t')
      (fun i t t' t2 t2' h => hFT i u t t' t2 t2' h) (Φ u) J hJr
      (fun j hj t t' a b => hΦJ j hj u t t' a b) (fun j _ t t' => hnorm1 j u t t'), ← hbox,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t' _ => ?_
    simp only [hF, hdl, hΦ, hw]
    push_cast
    ring
  rw [hAB]
  have hi0C : i0 ∈ Jᶜ := by simp [hJ]
  set C' := Jᶜ.erase i0 with hC'
  set S' : Fin N → Finset ℕ := fun k => if k ∈ Jᶜ then Finset.range (Gs k) else {0} with hS'
  have hupd : Function.update S' i0 {0} = fun k => if k ∈ C' then Finset.range (Gs k) else {0} := by
    funext k
    by_cases hk : k = i0
    · subst hk; simp [hC']
    · simp [Function.update_of_ne hk, hS', hC', hk]
  have hSi : S' i0 = Finset.range (Gs i0) := by
    show (if i0 ∈ Jᶜ then Finset.range (Gs i0) else {0}) = _
    rw [if_pos hi0C]
  have hbC : claim_eq9_box Gs Jᶜ = Fintype.piFinset S' := rfl
  have hbC' : claim_eq9_box Gs C' =
      Fintype.piFinset (fun k => if k ∈ C' then Finset.range (Gs k) else {0}) := rfl
  set Su : Fin ct.H → Finset ℕ := fun h => Finset.range (ct.R h) with hSu
  set U' := Fintype.piFinset (Function.update Su hh {0}) with hU'
  have hub : ct.ubox = Fintype.piFinset Su := rfl
  set κ : ℝ := ((m * l : ℤ) : ℝ) / (ct.b : ℝ) ^ Bx with hκ
  set κ2 : ℝ := ((m * n : ℤ) : ℝ) / (ct.b : ℝ) ^ v with hκ2
  set A1 : (Fin ct.H → ℕ) → ℤ → ℂ := fun u' w' => Spec.e (κ * (((derivative P1).eval
    (claim_eq9_z0' ct x M u' hh + ct.q hh M * w') : ℤ) : ℝ)) with hA1
  set B1 : (Fin ct.H → ℕ) → (Fin N → ℕ) → (Fin N → ℕ) → ℕ → ℤ → ℂ := fun u' t t' b w' =>
    Spec.e (κ2 * (((derivative P2).eval (claim_eq9_z0' ct x M u' hh + ct.q hh M * (w' - b) +
      claim_eq9_ssh ct s ω i0 M t t') : ℤ) : ℝ)) with hB1
  set Q : (Fin ct.H → ℕ) → (Fin N → ℕ) → (Fin N → ℕ) → ℝ := fun u' t t' =>
    ∏ i ∈ C', F i u' t t' with hQ
  have hQ0 : ∀ u' t t', 0 ≤ Q u' t t' := fun u' t t' => Finset.prod_nonneg fun i _ => hF0 _ _ _ _
  have hfac : ∀ u' t t' (a b c : ℕ),
      ((∏ i ∈ Jᶜ, F i (Function.update u' hh c) (Function.update t i0 a)
        (Function.update t' i0 b) : ℝ) : ℂ) *
        Φ (Function.update u' hh c) (Function.update t i0 a) (Function.update t' i0 b) =
      ((dl i0 u' t t' a * dl i0 u' t t' b * Q u' t t' : ℝ) : ℂ) *
        (A1 u' c * B1 u' t t' b ((c : ℤ) + a)) := by
    intro u' t t' a b c
    rw [← Finset.mul_prod_erase Jᶜ _ hi0C]
    have h1 : F i0 (Function.update u' hh c) (Function.update t i0 a) (Function.update t' i0 b) =
        dl i0 u' t t' a * dl i0 u' t t' b := by
      simp only [hF, hdl, Function.update_self]
      rw [hcU i0 u' hh c _ _ le_rfl, hcS]
    have h2 : ∏ i ∈ C', F i (Function.update u' hh c) (Function.update t i0 a)
        (Function.update t' i0 b) = Q u' t t' := by
      refine Finset.prod_congr rfl fun j hj => ?_
      have hjC : j ∈ Jᶜ := Finset.mem_of_mem_erase hj
      have hj0 : j ≠ i0 := Finset.ne_of_mem_erase hj
      have hjh : s.band j ≤ hh := by
        simp only [hJ, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
          not_lt] at hjC
        exact_mod_cast hjC
      rw [hFU j u' hh c _ _ hjh]
      refine hFT j u' _ _ _ _ fun k hk => ?_
      have hk0 : k ≠ i0 := by
        rcases hk with hk | hk
        · intro e; subst e
          have : (s.band j : ℕ) ≤ s.band k := by exact_mod_cast hjh
          omega
        · exact hk ▸ hj0
      simp [Function.update_of_ne hk0]
    rw [h1, h2]
    have h3 := claimPQ_eq9_phase_splitG ct Bx P1 P2 s l n v ω m i0 hi0 x M u' t t' a b c
    simp only [hΦ]
    rw [h3]
  -- decomposition
  have hdec : ∑ u ∈ ct.ubox, (w : ℂ) * ∑ t ∈ claim_eq9_box Gs Jᶜ, ∑ t' ∈ claim_eq9_box Gs Jᶜ,
      ((∏ i ∈ Jᶜ, F i u t t' : ℝ) : ℂ) * Φ u t t' =
      ∑ u' ∈ U', ∑ t ∈ claim_eq9_box Gs C', ∑ t' ∈ claim_eq9_box Gs C', ∑ b ∈ Finset.range (Gs i0),
        ((w * dl i0 u' t t' b * Q u' t t' : ℝ) : ℂ) *
          ∑ a ∈ Finset.range (Gs i0), ((dl i0 u' t t' a : ℝ) : ℂ) *
            ∑ c ∈ Finset.range (ct.R hh), A1 u' c * B1 u' t t' b ((c : ℤ) + a) := by
    rw [hub, claim_eq9_decomp Su hh]
    refine Finset.sum_congr rfl fun u' _ => ?_
    have e1 : ∀ c, (w : ℂ) * ∑ t ∈ claim_eq9_box Gs Jᶜ, ∑ t' ∈ claim_eq9_box Gs Jᶜ,
        ((∏ i ∈ Jᶜ, F i (Function.update u' hh c) t t' : ℝ) : ℂ) * Φ (Function.update u' hh c) t t' =
        ∑ t ∈ claim_eq9_box Gs C', ∑ a ∈ Finset.range (Gs i0), ∑ t' ∈ claim_eq9_box Gs C',
          ∑ b ∈ Finset.range (Gs i0), ((w * dl i0 u' t t' b * Q u' t t' : ℝ) : ℂ) *
            (((dl i0 u' t t' a : ℝ) : ℂ) * (A1 u' c * B1 u' t t' b ((c : ℤ) + a))) := by
      intro c
      rw [hbC, claim_eq9_decomp S' i0, hupd, hSi, ← hbC', Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [claim_eq9_decomp S' i0, hupd, hSi, ← hbC', Finset.mul_sum]
      refine Finset.sum_congr rfl fun t' _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [hfac]
      push_cast
      ring
    have hSuh : Su hh = Finset.range (ct.R hh) := rfl
    rw [hSuh, Finset.sum_congr rfl fun c _ => e1 c, claim_eq9_perm5]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun t' _ =>
      Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
  rw [hdec]
  have hrange : ∀ (R : ℕ) (g : ℤ → ℂ), ∑ c ∈ Finset.range R, g (c : ℤ) =
      ∑ c ∈ Finset.Ico (0 : ℤ) R, g c := by
    intro R g
    have hinj : Set.InjOn (fun a : ℕ => (a : ℤ)) ((Finset.range R : Finset ℕ) : Set ℕ) := by
      intro x _ y _ h; simpa using h
    have himg : (Finset.range R).image (fun a : ℕ => (a : ℤ)) = Finset.Ico (0 : ℤ) R := by
      ext z; simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Ico]
      constructor
      · rintro ⟨a, ha, rfl⟩; omega
      · intro h; exact ⟨z.toNat, by omega, by omega⟩
    rw [← himg, Finset.sum_image (f := g) hinj]
  have hrangeR : ∀ (R : ℕ) (g : ℤ → ℝ), ∑ c ∈ Finset.range R, g (c : ℤ) =
      ∑ c ∈ Finset.Ico (0 : ℤ) R, g c := by
    intro R g
    have hinj : Set.InjOn (fun a : ℕ => (a : ℤ)) ((Finset.range R : Finset ℕ) : Set ℕ) := by
      intro x _ y _ h; simpa using h
    have himg : (Finset.range R).image (fun a : ℕ => (a : ℤ)) = Finset.Ico (0 : ℤ) R := by
      ext z; simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Ico]
      constructor
      · rintro ⟨a, ha, rfl⟩; omega
      · intro h; exact ⟨z.toNat, by omega, by omega⟩
    rw [← himg, Finset.sum_image (f := g) hinj]
  have hΛ0 : ∀ u, 0 ≤ Λ' u := fun u => (norm_nonneg _).trans (hΛ' u 0 0)
  set L : (Fin ct.H → ℕ) → ℝ := fun u' => ∑ c ∈ Finset.range (ct.R hh),
    Λ' (Function.update u' hh c) with hL
  have hL0 : ∀ u', 0 ≤ L u' := fun u' => Finset.sum_nonneg fun c _ => hΛ0 _
  have hcore : ∀ u' t t' b, ‖∑ a ∈ Finset.range (Gs i0), ((dl i0 u' t t' a : ℝ) : ℂ) *
      ∑ c ∈ Finset.range (ct.R hh), A1 u' c * B1 u' t t' b ((c : ℤ) + a)‖ ≤
      L u' + 2 * (Gs i0 : ℝ) := by
    intro u' t t' b
    have e1 : ∀ a : ℕ, ∑ c ∈ Finset.range (ct.R hh), A1 u' c * B1 u' t t' b ((c : ℤ) + a) =
        ∑ c ∈ Finset.Ico (0 : ℤ) (ct.R hh), A1 u' c * B1 u' t t' b (c + a) :=
      fun a => hrange _ (fun c => A1 u' c * B1 u' t t' b (c + a))
    simp only [e1]
    have hc := claim_eq9_core1D (ct.R hh) (Gs i0) (hR hh) (dl i0 u' t t') (hdl0 i0 u' t t')
      (hdw1 _ _ _ _ _) (A1 u') (B1 u' t t' b)
      (fun w' => by simp only [hA1]; rw [H4.norm_e]) (fun w' => by simp only [hB1]; rw [H4.norm_e])
    refine hc.trans (add_le_add ?_ le_rfl)
    rw [← hrangeR (ct.R hh) (fun c => ‖∑ a ∈ Finset.range (Gs i0), ((dl i0 u' t t' a : ℝ) : ℂ) *
      A1 u' (c - a)‖)]
    refine Finset.sum_le_sum fun c _ => ?_
    refine le_trans (le_of_eq ?_) (hΛ' (Function.update u' hh c) (s.hi i0)
      (ct.cornerPos s x M u' t t' i0))
    rw [← claimPQ_eq9_tsum_eqG ct P1 s i0 x M u' t t' c]
  -- the final bound
  have hdraw : ∀ u', ∑ t ∈ claim_eq9_box Gs C', ∑ t' ∈ claim_eq9_box Gs C',
      Q u' t t' * ∑ b ∈ Finset.range (Gs i0), dl i0 u' t t' b ≤ 1 := by
    intro u'
    have hk := claim_eq9_key Gs (fun i => (s.band i : ℕ)) (fun j t t' => F j u' t t')
      (fun j t t' => hF0 _ _ _ _) (fun j t t' t2 t2' h => hFT j u' t t' t2 t2' h)
      (fun j t t' => (hnorm1 j u' t t').le) C'
    refine le_trans (Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun t' _ => ?_) hk
    have h1 : ∑ b ∈ Finset.range (Gs i0), dl i0 u' t t' b ≤ 1 := by
      rw [hdw1]
    calc Q u' t t' * ∑ b ∈ Finset.range (Gs i0), dl i0 u' t t' b ≤ Q u' t t' * 1 :=
          mul_le_mul_of_nonneg_left h1 (hQ0 _ _ _)
      _ = _ := mul_one _
  have hU'w : ∑ u' ∈ U', w ≤ ((ct.R hh : ℝ))⁻¹ := claim_eq9_Uw ct hh
  have hback : ∑ u' ∈ U', w * L u' = ∑ u ∈ ct.ubox, w * Λ' u := by
    rw [hub, claim_eq9_decomp Su hh (fun u => w * Λ' u)]
    refine Finset.sum_congr rfl fun u' _ => ?_
    rw [hL, Finset.mul_sum]
  calc _ ≤ ∑ u' ∈ U', ∑ t ∈ claim_eq9_box Gs C', ∑ t' ∈ claim_eq9_box Gs C',
        ∑ b ∈ Finset.range (Gs i0), (w * dl i0 u' t t' b * Q u' t t') *
          (L u' + 2 * (Gs i0 : ℝ)) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun u' _ => ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ => ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t' _ => ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg
          (mul_nonneg (mul_nonneg hw0 (hdl0 _ _ _ _ _)) (hQ0 _ _ _))]
        exact mul_le_mul_of_nonneg_left (hcore u' t t' b)
          (mul_nonneg (mul_nonneg hw0 (hdl0 _ _ _ _ _)) (hQ0 _ _ _))
    _ = ∑ u' ∈ U', (w * (L u' + 2 * (Gs i0 : ℝ))) * ∑ t ∈ claim_eq9_box Gs C',
          ∑ t' ∈ claim_eq9_box Gs C', Q u' t t' * ∑ b ∈ Finset.range (Gs i0), dl i0 u' t t' b := by
        refine Finset.sum_congr rfl fun u' _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t' _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        ring
    _ ≤ ∑ u' ∈ U', (w * (L u' + 2 * (Gs i0 : ℝ))) * 1 := by
        refine Finset.sum_le_sum fun u' _ => mul_le_mul_of_nonneg_left (hdraw u') ?_
        have := hL0 u'
        positivity
    _ = ∑ u' ∈ U', w * L u' + 2 * (Gs i0 : ℝ) * ∑ u' ∈ U', w := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun u' _ => ?_
        ring
    _ ≤ ∑ u ∈ ct.ubox, w * Λ' u + 2 * ((ct.G hh : ℝ) / ct.R hh) := by
        rw [hback]
        have h2 : 2 * (Gs i0 : ℝ) * ∑ u' ∈ U', w ≤ 2 * ((ct.G hh : ℝ) / ct.R hh) := by
          have : (Gs i0 : ℝ) = ct.G hh := rfl
          rw [this, div_eq_mul_inv]
          have := mul_le_mul_of_nonneg_left hU'w (by positivity : (0 : ℝ) ≤ 2 * (ct.G hh : ℝ))
          linarith
        linarith



set_option maxHeartbeats 4000000 in
/-- the draw move for the pair: the harmonic sum is bounded by the average of the moved
conditional means (draw law of the moved step's label, distinguished phase of label 1) plus
`2 G_h/R_h`. -/
theorem claimPQ_eq9_move (pc : PCtx) (hG : ∀ hh : Fin pc.base.H, 1 ≤ pc.base.G hh)
    (hR : ∀ hh : Fin pc.base.H, 1 ≤ pc.base.R hh) {N : ℕ} (s : PSched pc.H N)
    (hs : pc.SchedOKP s) (l n : ℤ) (v : ℕ) (i : Bool) (ω : Fin N → Bool)
    (hω : ω ≠ fun _ => false) (m : ℤ)
    (Λ : Fin pc.base.H → ℕ → ℕ → ℕ → ℕ → (Fin pc.base.H → ℕ) → ℝ)
    (hΛ : ∀ (hh : Fin pc.base.H) (k1 k2 x M : ℕ) (u : Fin pc.base.H → ℕ) (lb : Bool) (p : ℕ)
      (c : ℤ), claimPQ_eq9_tsG pc.base ((pc.lab (kOf k1 k2 lb)).dlaw hh M p c) hh M
        ((x : ℤ) + ∑ h : Fin pc.base.H, pc.base.q h M * (u h : ℤ))
        (((m * l : ℤ) : ℝ) / (pc.b : ℝ) ^ (Q2.B pc)) (Pk pc.P (kOf k1 k2 false))
        ≤ Λ hh k1 k2 x M u) :
    ∃ hh : Fin pc.base.H, claimPQ_eq9_hsum pc s l n v i ω m ≤
      (∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ pc.xret, ∑ M ∈ Q2.Mset pc, ∑ u ∈ pc.base.ubox,
        Q2.jw pc x M k1 k2 * (∏ h : Fin pc.H, ((pc.base.R h : ℝ))⁻¹) * Λ hh k1 k2 x M u) +
      2 * ((pc.base.G hh : ℝ) / pc.base.R hh) *
        ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ pc.xret, ∑ M ∈ Q2.Mset pc, Q2.jw pc x M k1 k2 := by
  classical
  have hs' : pc.base.SchedOK s.toSched := hs
  have hne : (Finset.univ.filter (fun i => ω i = true)).Nonempty := by
    by_contra h
    apply hω
    funext i
    by_contra hi
    exact h ⟨i, by simpa using hi⟩
  obtain ⟨i0, hi0S, hmax⟩ := Finset.exists_max_image _ (fun i => s.band i) hne
  have hi0 : ω i0 = true := by simpa using hi0S
  have hmax0 : ∀ i, ω i = true → s.band i ≤ s.band i0 := fun i hi =>
    hmax i (by simpa using hi)
  refine ⟨s.band i0, ?_⟩
  set w : ℝ := ∏ h : Fin pc.H, ((pc.base.R h : ℝ))⁻¹ with hw
  have hjw0 : ∀ (x : ℤ) M k1 k2, 0 ≤ Q2.jw pc x M k1 k2 := fun x M k1 k2 => Q2.jw_nonneg pc x M k1 k2
  have hfix : ∀ (k1 k2 x M : ℕ), ‖∑ u ∈ pc.base.ubox, ∑ t ∈ pc.tbox s, ∑ t' ∈ pc.tbox s,
      (((∏ h : Fin pc.H, ((pc.base.R h : ℝ))⁻¹) *
        ∏ j, ((pc.lab (kOf k1 k2 (s.lab j))).dlaw (s.band j) M (s.hi j)
          (pc.base.cornerPos s.toSched x M u t t' j) (t j) *
          (pc.lab (kOf k1 k2 (s.lab j))).dlaw (s.band j) M (s.hi j)
          (pc.base.cornerPos s.toSched x M u t t' j) (t' j)) : ℝ) : ℂ) *
        Spec.e (m * claimPQ_eq9_mphG pc.base s.toSched x M u t t' l n v ω
          (Pk pc.P (kOf k1 k2 false)) (Pk pc.P (kOf k1 k2 i)) (Q2.B pc))‖ ≤
      ∑ u ∈ pc.base.ubox, w * Λ (s.band i0) k1 k2 x M u +
        2 * ((pc.base.G (s.band i0) : ℝ) / pc.base.R (s.band i0)) := fun k1 k2 x M =>
    claimPQ_eq9_move_fixedG pc.base (Q2.B pc) (Pk pc.P (kOf k1 k2 false)) (Pk pc.P (kOf k1 k2 i)) hG hR
      s.toSched hs' (fun j => (pc.lab (kOf k1 k2 (s.lab j))).dlaw)
      (fun j hb M p c a => (pc.lab _).dlaw_nonneg hb M p c a)
      (fun j (hb : Fin pc.base.H) M p c => claim_eq9_dlaw_sum (pc.lab _) hb M p c (hG hb))
      l n v ω m i0 hi0 hmax0 x M (Λ (s.band i0) k1 k2 x M)
      (fun u p c => hΛ (s.band i0) k1 k2 x M u (s.lab i0) p c)
  unfold claimPQ_eq9_hsum
  have e : ∀ (k1 k2 x M : ℕ), ∑ u ∈ pc.base.ubox, ∑ t ∈ pc.tbox s, ∑ t' ∈ pc.tbox s,
      ((Q2.lawW pc s x M k1 k2 u t t' : ℝ) : ℂ) *
        Spec.e (m * claimPQ_eq9_mphase pc s x M k1 k2 u t t' l n v i ω) =
      ((Q2.jw pc x M k1 k2 : ℝ) : ℂ) * ∑ u ∈ pc.base.ubox, ∑ t ∈ pc.tbox s, ∑ t' ∈ pc.tbox s,
        (((∏ h : Fin pc.H, ((pc.base.R h : ℝ))⁻¹) *
          ∏ j, ((pc.lab (kOf k1 k2 (s.lab j))).dlaw (s.band j) M (s.hi j)
            (pc.base.cornerPos s.toSched x M u t t' j) (t j) *
            (pc.lab (kOf k1 k2 (s.lab j))).dlaw (s.band j) M (s.hi j)
            (pc.base.cornerPos s.toSched x M u t t' j) (t' j)) : ℝ) : ℂ) *
          Spec.e (m * claimPQ_eq9_mphG pc.base s.toSched x M u t t' l n v ω
            (Pk pc.P (kOf k1 k2 false)) (Pk pc.P (kOf k1 k2 i)) (Q2.B pc)) := by
    intro k1 k2 x M
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t' _ => ?_
    have hph : claimPQ_eq9_mphase pc s x M k1 k2 u t t' l n v i ω =
        claimPQ_eq9_mphG pc.base s.toSched x M u t t' l n v ω
          (Pk pc.P (kOf k1 k2 false)) (Pk pc.P (kOf k1 k2 i)) (Q2.B pc) := rfl
    rw [hph]
    simp only [Q2.lawW]
    push_cast
    ring
  simp only [e]
  calc _ ≤ ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ pc.xret, ∑ M ∈ Q2.Mset pc, Q2.jw pc x M k1 k2 *
        (∑ u ∈ pc.base.ubox, w * Λ (s.band i0) k1 k2 x M u +
          2 * ((pc.base.G (s.band i0) : ℝ) / pc.base.R (s.band i0))) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k1 _ => ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k2 _ => ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun M _ => ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hjw0 _ _ _ _)]
        exact mul_le_mul_of_nonneg_left (hfix k1 k2 x M) (hjw0 _ _ _ _)
    _ = _ := by
        rw [Finset.mul_sum]
        simp only [Finset.mul_sum, mul_add, Finset.sum_add_distrib]
        congr 1
        · refine Finset.sum_congr rfl fun k1 _ => Finset.sum_congr rfl fun k2 _ =>
            Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun M _ =>
            Finset.sum_congr rfl fun u _ => ?_
          ring
        · refine Finset.sum_congr rfl fun k1 _ => Finset.sum_congr rfl fun k2 _ =>
            Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun M _ => ?_
          ring

theorem claimPQ_eq9_tsG_le_one (pc : PCtx) (kk : ℕ) (hh : Fin pc.base.H) (M p : ℕ) (c z : ℤ)
    (κ : ℝ) (P1 : ℤ[X]) :
    claimPQ_eq9_tsG pc.base ((pc.lab kk).dlaw hh M p c) hh M z κ P1 ≤ 1 := by
  unfold claimPQ_eq9_tsG
  refine (norm_sum_le _ _).trans ?_
  have h1 : ∀ t ∈ Finset.range (pc.base.G hh), ‖(((pc.lab kk).dlaw hh M p c t : ℝ) : ℂ) *
      Spec.e (κ * (((derivative P1).eval (z - pc.base.q hh M * t) : ℤ) : ℝ))‖ =
      (pc.lab kk).dlaw hh M p c t := by
    intro t _
    rw [norm_mul, Complex.norm_real, H4.norm_e, mul_one,
      Real.norm_of_nonneg ((pc.lab kk).dlaw_nonneg hh M p c t)]
  rw [Finset.sum_congr rfl h1]
  exact claimPQ_eq9_dlaw_sum pc kk hh M p c

/-- OPEN (sorried; believed true, PR "Quadratics" l.50–72): the harmonics of the mixed phase at
`ω ≠ 0` for the `d = 2` pair are power-small on average over the pair sampling law.
Why it is not closed by the routes available:
* `IntQC_eq9.eq9_mixed_harm` (single, `d = 2`) uses that the draw law (8) is uniform up to
  `X^{-.74}` (all tents trivial).  For the pair, the tents of label `k` carry the factor `k²`
  (`f_0 = q_h·k P'(k c)/b^p ≈ 2·lead·k²·q_h c/b^p`), so for `t = log_X K` beyond about `.37`
  (low bands, `p` near `2A`) the tents are nontrivial and the law is not uniform.
* the `d ≥ 3` pair route (`claimPQ_eq9_move` + a bound `Λ` uniform in the corner `c`) fails at
  `d = 2`: the moved distinguished phase `κ P₁'(z - q_h t)` is linear in `t`, and for a corner
  `c` with `f_0(c) ≡ -κ·2·lead·k₁²·q_h (mod 1)` the tent of (8) makes the conditional mean `≈ 1`;
  such `c` exist for every `(k₁, M)`, so the supremum over `c` is not small.
What is needed is PR's `E_G` route: Fourier-expand the tents of (8) at the actual corner, square
out the `t`-sum, and apply `claimPQ_eq5quad` (whose tent indices `n_α` and label `j` are there for
this purpose) to each difference `t - t'`, keeping the corner `c` coupled to `x`. -/
theorem claimPQ_eq9_mixed_harm (h5 : claimPQ_eq5quad) (hst : claimPQ_stability)
    (hms : claimPQ_mass) (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : P.natDegree = 2)
    (hlead : 0 < P.leadingCoeff) (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ) (u : ℝ)
    (hu : 0 < u) :
    PRegimeQ b P (fun pp => ForBandsP b P u pp (fun pcs => ∃ θ : ℝ, 0 < θ ∧ ∃ ℓ1 : ℝ, 0 < ℓ1 ∧
      ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ1 → ∀ Nmax : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
        ∀ K, Kok b u ν K → ∀ N ≤ Nmax, ∀ s : PSched (pcs ν K).H N, (pcs ν K).SchedOKP s →
        ∀ l n : ℤ, 1 ≤ |l| → |l| ≤ ((pcs ν K).L ℓ : ℤ) ^ 100 → 1 ≤ |n| →
        |n| ≤ ((pcs ν K).L ℓ : ℤ) ^ 100 → ∀ v ∈ H4.IntQ.C2.endpts (pcs ν K).base ℓ, ∀ i : Bool,
        ∀ ω : Fin N → Bool, (ω ≠ fun _ => false) → ∀ m : ℤ, m ≠ 0 →
        (|m| : ℝ) ≤ ((pcs ν K).base.Y : ℝ) ^ (0.001 : ℝ) →
          claimPQ_eq9_hsum (pcs ν K) s l n v i ω m ≤ C * (pcs ν K).Xr ^ (-θ))) := by
  sorry

theorem claimPQ_eq9_flat {β : Type*} [AddCommMonoid β] (pc : PCtx) {N : ℕ} (s : PSched pc.H N)
    (g : ℕ → ℕ → ℕ → ℕ → (Fin pc.base.H → ℕ) → (Fin N → ℕ) → (Fin N → ℕ) → β) :
    ∑ p ∈ pc.kbox ×ˢ (pc.kbox ×ˢ (pc.xret ×ˢ (Q2.Mset pc ×ˢ (pc.base.ubox ×ˢ
        (pc.tbox s ×ˢ pc.tbox s))))),
      g p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2 =
    ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ pc.xret, ∑ M ∈ Q2.Mset pc, ∑ u ∈ pc.base.ubox,
      ∑ t ∈ pc.tbox s, ∑ t' ∈ pc.tbox s, g k1 k2 x M u t t' := by
  simp only [Finset.sum_product]

set_option maxHeartbeats 2000000 in
/-- mixed test at `ω ≠ 0`, either label: Fejér majorant `claim_eq9_fejer` + harmonics
`claimPQ_eq9_mixed_harm` (INT `claim_eq9_mixed_path`). -/
theorem claimPQ_eq9_bnd_T3path (h5 : claimPQ_eq5quad) (hst : claimPQ_stability)
    (hms : claimPQ_mass) : claimPQ_eq9_Est claimPQ_eq9_F5 := by
  intro b hb P hd hlead γ hγ D u hu
  refine pregimeQ_mono (pregimeQ_and
    (claimPQ_eq9_mixed_harm h5 hst hms b hb P hd hlead γ hγ D u hu)
    (pregimeQ_and (hms b hb P hd hlead γ hγ D u hu) (claimPQ_L_growth_holds b hb P hd u hu))) ?_
  rintro pp ⟨hharm, hms, hLg⟩ ν1 bands hbands
  obtain ⟨θh, hθh, ℓ1, hℓ1, HH⟩ := hharm ν1 bands hbands
  obtain ⟨cm, hcm, Cm, hCm, νm, Hm⟩ := hms ν1 bands hbands
  obtain ⟨θY, hθY, νY, HY⟩ := hLg ν1 bands hbands 1 one_pos
  obtain ⟨n2, H2⟩ := claim_eq9_tend b hb (0.249 * θY) (by positivity) 16
  refine ⟨min θh (0.001 * θY), lt_min hθh (by positivity), ℓ1, hℓ1, fun ℓ hℓ hℓ' Nmax => ?_⟩
  obtain ⟨C, hC, νh, HC⟩ := HH ℓ hℓ hℓ' Nmax
  refine ⟨4 * (1 + Cm) + 4 * C, by positivity, max (max νh νm) (max νY (max n2 1)),
    fun ν hν K hK N hN s hs l n hl1 hl2 hn1 hn2 v hv i ω => ?_⟩
  have hνh : νh ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hν
  have hνm : νm ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hν
  have hνY : νY ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν
  have hn2' : n2 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
    (le_max_right _ _))) hν
  have hν1 : 1 ≤ ν := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
    (le_max_right _ _))) hν
  set pc : PCtx := ⟨b, P, pp.at b ν K, ν, K, bands ν K⟩ with hpc
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  set X : ℝ := (b : ℝ) ^ ν with hXdef
  have hX1' : (1 : ℝ) < X := one_lt_pow₀ hb1 (by omega)
  have hX1 : (1 : ℝ) ≤ X := hX1'.le
  have hX0 : (0 : ℝ) < X := by linarith
  have hRHS0 : 0 ≤ (4 * (1 + Cm) + 4 * C) * X ^ (-min θh (0.001 * θY)) := by positivity
  by_cases hω : ω = fun _ => false
  · exact (claimPQ_eq9_smass_true pc s _ fun _ _ _ _ _ _ _ => Or.inl hω).trans hRHS0
  have hY : X ^ θY ≤ (pc.base.Y : ℝ) := by
    have h1 : X ^ θY ≤ (pc.L 1 : ℝ) := HY ν hνY K hK
    have h2 := claim_eq9_L_le_Y pc.base hb
    have h3 : 1 < X ^ θY := Real.one_lt_rpow hX1' hθY
    by_contra hlt
    push_neg at hlt
    have : max 1 (pc.base.Y : ℝ) < X ^ θY := max_lt h3 hlt
    have : (pc.L 1 : ℝ) ≤ max 1 (pc.base.Y : ℝ) := h2
    linarith
  have hY0 : (0 : ℝ) < pc.base.Y := lt_of_lt_of_le (by positivity) hY
  have hY1 : (1 : ℝ) ≤ pc.base.Y := le_trans (Real.one_le_rpow hX1 hθY.le) hY
  set Hn : ℕ := ⌊(pc.base.Y : ℝ) ^ (0.001 : ℝ)⌋₊ with hHn
  have hYa : (1 : ℝ) ≤ (pc.base.Y : ℝ) ^ (0.001 : ℝ) := Real.one_le_rpow hY1 (by norm_num)
  have hHle : (Hn : ℝ) ≤ (pc.base.Y : ℝ) ^ (0.001 : ℝ) := Nat.floor_le (by positivity)
  have hHlt : (pc.base.Y : ℝ) ^ (0.001 : ℝ) < Hn + 1 := Nat.lt_floor_add_one _
  have hδ : claimPQ_eq9_Yq pc ≤ 1 / (8 * ((Hn : ℝ) + 1)) := by
    have h16 : (16 : ℝ) ≤ (pc.base.Y : ℝ) ^ (0.249 : ℝ) := by
      have := H2 ν hn2'
      calc (16 : ℝ) ≤ X ^ (0.249 * θY) := this
        _ = (X ^ θY) ^ (0.249 : ℝ) := by rw [← Real.rpow_mul hX0.le]; ring_nf
        _ ≤ _ := Real.rpow_le_rpow (by positivity) hY (by norm_num)
    have hH1 : (Hn : ℝ) + 1 ≤ 2 * (pc.base.Y : ℝ) ^ (0.001 : ℝ) := by linarith
    have hsplit : (pc.base.Y : ℝ) ^ (0.25 : ℝ) =
        (pc.base.Y : ℝ) ^ (0.249 : ℝ) * (pc.base.Y : ℝ) ^ (0.001 : ℝ) := by
      rw [← Real.rpow_add hY0]; norm_num
    have hq : claimPQ_eq9_Yq pc = ((pc.base.Y : ℝ) ^ (0.25 : ℝ))⁻¹ := by
      unfold claimPQ_eq9_Yq; rw [Real.rpow_neg hY0.le]; norm_num
    rw [hq, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, one_mul,
      hsplit]
    have hp : 0 < (pc.base.Y : ℝ) ^ (0.001 : ℝ) := by positivity
    nlinarith
  set θs : ℕ → ℕ → ℤ → ℕ → (Fin pc.H → ℕ) → (Fin N → ℕ) → (Fin N → ℕ) → ℝ :=
    fun k1 k2 x M u t t' => claimPQ_eq9_mphase pc s x M k1 k2 u t t' l n v i ω with hθs
  have h1 := claimPQ_eq9_smass_anti pc s
    (fun k1 k2 x M u t t' => claimPQ_eq9_Yq pc ≤ dist1 (θs k1 k2 x M u t t'))
    (fun k1 k2 x M u t t' => (ω = fun _ => false) ∨ claimPQ_eq9_T3 pc s x M k1 k2 u t t' l n v i ω)
    (fun k1 k2 x M u t t' h => Or.inr (Or.inr h))
  set PS := pc.kbox ×ˢ (pc.kbox ×ˢ (pc.xret ×ˢ (Q2.Mset pc ×ˢ (pc.base.ubox ×ˢ
      (pc.tbox s ×ˢ pc.tbox s))))) with hPS
  set wp : ℕ × ℕ × ℕ × ℕ × (Fin pc.base.H → ℕ) × (Fin N → ℕ) × (Fin N → ℕ) → ℝ :=
    fun p => Q2.lawW pc s p.2.2.1 p.2.2.2.1 p.1 p.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2
    with hwp
  set θp : ℕ × ℕ × ℕ × ℕ × (Fin pc.base.H → ℕ) × (Fin N → ℕ) × (Fin N → ℕ) → ℝ :=
    fun p => θs p.1 p.2.1 (p.2.2.1 : ℤ) p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2
    with hθp
  have h2 : claimPQ_eq9_smass pc s
      (fun k1 k2 x M u t t' => claimPQ_eq9_Yq pc ≤ dist1 (θs k1 k2 x M u t t')) ≤
      ∑ p ∈ PS, (if claimPQ_eq9_Yq pc < dist1 (θp p) then 0 else wp p) := by
    rw [hPS, claimPQ_eq9_flat pc s (fun k1 k2 x M u t t' =>
      if claimPQ_eq9_Yq pc < dist1 (θs k1 k2 (x : ℤ) M u t t') then 0
      else Q2.lawW pc s x M k1 k2 u t t')]
    unfold claimPQ_eq9_smass
    refine Finset.sum_le_sum fun k1 _ => Finset.sum_le_sum fun k2 _ =>
      Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun M _ => Finset.sum_le_sum fun u _ =>
      Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun t' _ => ?_
    have hw := Q2.lawW_nonneg pc s (x : ℤ) M k1 k2 u t t'
    by_cases ha : claimPQ_eq9_Yq pc ≤ dist1 (θs k1 k2 (x : ℤ) M u t t')
    · rw [if_pos ha]; split_ifs <;> linarith
    · rw [if_neg ha, if_neg (fun h => ha h.le)]
  have hε : ∀ m : ℤ, m ≠ 0 → |m| ≤ Hn →
      ‖∑ p ∈ PS, (wp p : ℂ) * DigitSums.ErdosTuran.e (m * θp p)‖ ≤ C * X ^ (-θh) := by
    intro m hm hmH
    have hmY : (|m| : ℝ) ≤ (pc.base.Y : ℝ) ^ (0.001 : ℝ) := by
      have : (|m| : ℝ) ≤ (Hn : ℝ) := by exact_mod_cast hmH
      linarith
    have := HC ν hνh K hK N hN s hs l n hl1 hl2 hn1 hn2 v hv i ω hω m hm hmY
    refine le_of_eq_of_le ?_ this
    unfold claimPQ_eq9_hsum
    rw [hPS, claimPQ_eq9_flat pc s (fun k1 k2 x M u t t' =>
      ((Q2.lawW pc s x M k1 k2 u t t' : ℝ) : ℂ) *
        DigitSums.ErdosTuran.e (m * θs k1 k2 (x : ℤ) M u t t'))]
    simp only [H4.pac_e_eq, hθs]
    rfl
  have hfej := claim_eq9_fejer PS wp (fun p => Q2.lawW_nonneg pc s _ _ _ _ _ _ _) θp Hn
    (claimPQ_eq9_Yq pc) hδ (C * X ^ (-θh)) (by positivity) hε
  have hW : ∑ p ∈ PS, wp p ≤ 1 + Cm := by
    have e : ∑ p ∈ PS, wp p = Q2.lawMass pc s := by
      rw [hPS, claimPQ_eq9_flat pc s (fun k1 k2 x M u t t' => Q2.lawW pc s x M k1 k2 u t t')]; rfl
    rw [e]
    refine (claimPQ_eq9_lawMass_le pc s hs).trans ?_
    have hjw0 : ∀ (x : ℤ) M k1 k2, 0 ≤ Q2.jw pc x M k1 k2 := fun x M k1 k2 => Q2.jw_nonneg pc x M k1 k2
    have hm1 : |∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN,
        ∑ M ∈ Q2.Mset pc, Q2.jw pc x M k1 k2 - 1| ≤ Cm * X ^ (-cm) := (Hm ν hνm K hK).1
    have hsub : ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ pc.xret, ∑ M ∈ Q2.Mset pc,
        Q2.jw pc x M k1 k2 ≤ ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN,
          ∑ M ∈ Q2.Mset pc, Q2.jw pc x M k1 k2 := by
      refine Finset.sum_le_sum fun k1 _ => Finset.sum_le_sum fun k2 _ => ?_
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun x _ _ =>
        Finset.sum_nonneg fun M _ => hjw0 _ _ _ _
      intro x hx
      have : 2 * pc.b * pc.Xn ≤ pc.xN := by unfold PCtx.xN; nlinarith
      simp only [PCtx.xret, Finset.mem_Ico, Finset.mem_range] at hx ⊢
      omega
    have hXc : X ^ (-cm) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hX1 (by linarith)
    have := le_abs_self (∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN,
        ∑ M ∈ Q2.Mset pc, Q2.jw pc x M k1 k2 - 1)
    have : Cm * X ^ (-cm) ≤ Cm := mul_le_of_le_one_right hCm hXc
    linarith
  have hHX : X ^ (0.001 * θY) ≤ (Hn : ℝ) + 1 := by
    calc X ^ (0.001 * θY) = (X ^ θY) ^ (0.001 : ℝ) := by rw [← Real.rpow_mul hX0.le]; ring_nf
      _ ≤ (pc.base.Y : ℝ) ^ (0.001 : ℝ) := Real.rpow_le_rpow (by positivity) hY (by norm_num)
      _ ≤ _ := hHlt.le
  have hW0 : 0 ≤ ∑ p ∈ PS, wp p := Finset.sum_nonneg fun p _ => Q2.lawW_nonneg pc s _ _ _ _ _ _ _
  have hfirst : 4 * (∑ p ∈ PS, wp p) / ((Hn : ℝ) + 1) ≤ 4 * (1 + Cm) * X ^ (-(0.001 * θY)) := by
    rw [Real.rpow_neg hX0.le, div_le_iff₀ (by positivity)]
    have hp : 0 < X ^ (0.001 * θY) := by positivity
    calc 4 * (∑ p ∈ PS, wp p) ≤ 4 * (1 + Cm) := by linarith
      _ = 4 * (1 + Cm) * ((X ^ (0.001 * θY))⁻¹ * X ^ (0.001 * θY)) := by
          rw [inv_mul_cancel₀ hp.ne']; ring
      _ ≤ 4 * (1 + Cm) * (X ^ (0.001 * θY))⁻¹ * ((Hn : ℝ) + 1) := by
          rw [← mul_assoc]; gcongr
  have hpow : ∀ e, min θh (0.001 * θY) ≤ e → X ^ (-e) ≤ X ^ (-min θh (0.001 * θY)) :=
    fun e he => Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have a1 := mul_le_mul_of_nonneg_left (hpow _ (min_le_right _ _))
    (by positivity : (0 : ℝ) ≤ 4 * (1 + Cm))
  have a2 := mul_le_mul_of_nonneg_left (hpow _ (min_le_left _ _))
    (by positivity : (0 : ℝ) ≤ 4 * C)
  change claimPQ_eq9_F5 pc ℓ N s l n v i ω ≤ (4 * (1 + Cm) + 4 * C) * X ^ (-min θh (0.001 * θY))
  refine le_trans h1 (le_trans h2 (le_trans hfej ?_))
  nlinarith


/-! ## Assembly -/

theorem claimPQ_eq9_of (h5 : claimPQ_eq5quad) (hst : claimPQ_stability)
    (hms : claimPQ_mass) : claimPQ_eq9 := by
  intro b hb P hd hlead γ hγ D u hu
  have e1 := claimPQ_eq9_bnd_T1 h5 hst hms b hb P hd hlead γ hγ D u hu
  have e2 := claimPQ_eq9_bnd_T2 h5 hst hms b hb P hd hlead γ hγ D u hu
  have e3 := claimPQ_eq9_bnd_T3same h5 hst hms b hb P hd hlead γ hγ D u hu
  have e4 := claimPQ_eq9_bnd_T3lab h5 hst hms b hb P hd hlead γ hγ D u hu
  have e5 := claimPQ_eq9_bnd_T3path h5 hst hms b hb P hd hlead γ hγ D u hu
  refine pregimeQ_mono (pregimeQ_and (claimPQ_eq9_basic b P) (pregimeQ_and e1 (pregimeQ_and e2
    (pregimeQ_and e3 (pregimeQ_and e4 e5))))) ?_
  rintro pp ⟨⟨hη, hχ, hχ1⟩, h1, h2, h3, h4, h5⟩ ν1 bands hbands
  set pcs : ℕ → ℕ → PCtx := fun ν K => ⟨b, P, pp.at b ν K, ν, K, bands ν K⟩ with hpcs
  have hX : ∀ ν K, 1 ≤ (pcs ν K).Xr := fun ν K =>
    one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ b))
  have hall := claimPQ_eq9_bnd_max b u pcs hX _ _
    (claimPQ_eq9_bnd_max b u pcs hX _ _
      (claimPQ_eq9_bnd_max b u pcs hX _ _
        (claimPQ_eq9_bnd_max b u pcs hX _ _ (h1 ν1 bands hbands) (h2 ν1 bands hbands))
        (h3 ν1 bands hbands)) (h4 ν1 bands hbands)) (h5 ν1 bands hbands)
  obtain ⟨θ, hθ, ℓ1, hℓ1, H⟩ := hall
  refine ⟨min ℓ1 (θ / (800 * pp.η1)), lt_min hℓ1 (by positivity), fun ℓ hℓ hℓ0 Nmax => ?_⟩
  obtain ⟨C, hC, ν0, HC⟩ := H ℓ hℓ (lt_of_lt_of_le hℓ0 (min_le_left _ _)) Nmax
  have hℓθ : 100 * (ℓ * pp.η1) ≤ θ / 8 := by
    have h := lt_of_lt_of_le hℓ0 (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at h
    nlinarith
  refine ⟨θ / 2, by positivity, 90 * (2 + 1 / (θ / 4 * Real.log 2)) * 2 ^ Nmax * C, ?_, ν0,
    fun ν hν K hK N hN s hs => ?_⟩
  · have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  exact claimPQ_eq9_step (pcs ν K) hb hη hχ hχ1 θ ℓ hθ hℓ hℓθ C hC Nmax hN s
    (fun l n a1 a2 a3 a4 v hv i ω => HC ν hν K hK N hN s hs l n a1 a2 a3 a4 v hv i ω)

end

end H4.IntPQ

