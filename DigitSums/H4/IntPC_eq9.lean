import Mathlib
import DigitSums.H4.IntPairSkeleton
import DigitSums.H4.IntPC_eq5u

/-!
# `claimP_eq9` (PR l.48 + INT eq. (9), §7, pair case `d ≥ 3`; Q8010b)

`claimP_eq9_holds` proves `claimP_eq9` from five per-test estimates.

Structure:
* tests (9) of the pair at one sample, split per label `i` and corner `ω`
  (`claimP_eq9_T1/T2/T3`, `claimP_eq9_pass9_iff`, by `Iff.rfl`);
* failing masses in the pair sampling law (`claimP_eq9_smass`, sums over `k₁, k₂ ∈ [K,2K)`,
  `x ∈ [X, 2bX)`, `M, u, t, t'`), five failure types (`claimP_eq9_F1 … F5`);
* union bound over the tests (`claimP_eq9_union`, `claimP_eq9_det`) and counting
  (`claimP_eq9_step`, which calls the INT counting lemmas `claim_eq9_cardT`,
  `claim_eq9_card_endpts`, `claim_eq9_L_le`, `claim_eq9_nu_le` on `pc.base` verbatim);
* assembly `claimP_eq9_holds` (θ fixed before ℓ, as in INT `claim_eq9_proof`).

Per-test estimates (`claimP_eq9_bnd_*`, statements of the form `PRegime … BndP`):
* `claimP_eq9_bnd_T1`  first test `‖n a_{i,ω}/b^v‖ ≥ Y^{-1/4}`, both labels, all corners
  (INT `claim_eq9_single` per label);
* `claimP_eq9_bnd_T2`  second test `‖l V0 a_{1,0}/U‖ ≥ Y^{-1/4}` (INT `claim_eq9_dist`);
* `claimP_eq9_bnd_T3same`  mixed test, label 1, corner 0, with the exclusion
  (INT `claim_eq9_mixed_same`);
* `claimP_eq9_bnd_T3lab`  mixed test, label 2 at corner 0 against the distinguished slope
  (PR l.48: coefficient of `k₁^d x^{d-1}`; diagonal `k₁ = k₂` has density `1/K ≤ X^{-u}`);
* `claimP_eq9_bnd_T3path`  mixed test at `ω ≠ 0`, either label (PR l.48: (5) with label 1;
  INT `claim_eq9_mixed_path`).

Proof status (compiles; `sorry` only in two named sub-lemmas, both believed true):
* PROVED: union/counting/assembly; Section 5 transfer for the pair (`claimP_eq9_transfer_ct`,
  `claimP_eq9_transfer` from `claimP_stability` + `claimP_mass`); the counting
  `claimP_eq9_count` from `claimP_eq9_count_good` (`H4.poly_arc_count` in `x ∈ [0,4bX)`, for
  pairs whose top `x`-coefficient `claimP_eq9_topA` survives every multiplier `q ≤ X^ρ` modulo
  `b^w`) and `claimP_eq9_badpairs` (single-label case `claimP_eq9_bad_single` proved via
  `claimP_eq9_rootmod`); the base estimate `claimP_eq9_base`; draw integration
  (`claimP_eq9_drawsum/drawfree`); the four distinguished-corner tests
  (`claimP_eq9_easy_ct`, `claimP_eq9_easy`); single corners `ω ≠ 0`
  (`claimP_eq9_undo_core` from INT `claim_eq9_undo_abs`, `claimP_eq9_bnd_T1path`); the mixed
  test at `ω ≠ 0`: Fejér reduction (`claimP_eq9_bnd_T3path`), the draw move with step-dependent
  draw laws (`claimP_eq9_move_fixedG`, `claimP_eq9_move`), the tent-weighted Weyl bound
  uniformly in `k₁` and in the label of the draw law (`claimP_eq9_weylstepU`,
  `claimP_eq9_widths`, `claimP_eq9_tweyl`), the exceptional set (`claimP_eq9_transferM`,
  `claimP_eq9_excmass` from `claimP_eq9_eq5u`), `claimP_eq9_moved`, `claimP_eq9_mixed_harm`.
* OPEN (sorry):
  - `claimP_eq9_badpairs_both` (arithmetic: pairs with `b^w | q·d·lead·(k k₁^d + k' k₂^d)`,
    `k k' ≠ 0`, have density `≤ C X^{-θ}`; needed only by the label-2/corner-0 mixed test;
    needs counting `d`-th roots modulo divisors of `b^w`; numerically checked, small cases);
  - `claimP_eq9_eq5u` ((5) for label 1 in the pair law with `c₁` fixed before `η₁, χ`, the pair
    analogue of INT `claim_eq9_eq5u`). NOTE: `claimP_eq5` as stated in the skeleton quantifies
    `c₁` after `pp` (inside `ForBandsP`), which is too weak for the exceptional set (the union
    over `v ≤ G_h^{.05}` needs `η₁ < c₁/10`); INT met the same issue and re-derived (5) with
    `c₁ = min (1/40) (τ₀/2)` (`claim_eq9_eq5scale`). Everything else in the exceptional set
    (`claimP_eq9_excmass`) is proved from it.
-/

open Finset Polynomial
open scoped Classical

namespace H4.IntP

open H4.Int

noncomputable section

/-! ## The tests (9) of the pair, one at a time -/

/-- slope `a_{i,ω} = (d/dx) P(k_i x)` at the terminal corner `ω`. -/
def claimP_eq9_a (pc : PCtx) {N : ℕ} (s : PSched pc.H N) (x : ℤ) (M k1 k2 : ℕ)
    (u : Fin pc.H → ℕ) (t t' : Fin N → ℕ) (i : Bool) (ω : Fin N → Bool) : ℝ :=
  (((derivative (Pk pc.P (kOf k1 k2 i))).eval (pc.zc s x M u t t' ω) : ℤ) : ℝ)

/-- `Y^{-1/4}`. -/
def claimP_eq9_Yq (pc : PCtx) : ℝ := (pc.base.Y : ℝ) ^ (-(1 / 4 : ℝ))

/-- first test: `‖n a_{i,ω} / b^v‖ ≥ Y^{-1/4}`. -/
def claimP_eq9_T1 (pc : PCtx) {N : ℕ} (s : PSched pc.H N) (x : ℤ) (M k1 k2 : ℕ)
    (u : Fin pc.H → ℕ) (t t' : Fin N → ℕ) (n : ℤ) (v : ℕ) (i : Bool) (ω : Fin N → Bool) : Prop :=
  claimP_eq9_Yq pc ≤ dist1 (n * claimP_eq9_a pc s x M k1 k2 u t t' i ω / (pc.b : ℝ) ^ v)

/-- second test: `‖l V0 a_{1,0} / U‖ ≥ Y^{-1/4}`. -/
def claimP_eq9_T2 (pc : PCtx) {N : ℕ} (s : PSched pc.H N) (ℓ : ℝ) (x : ℤ) (M k1 k2 : ℕ)
    (u : Fin pc.H → ℕ) (t t' : Fin N → ℕ) (l : ℤ) : Prop :=
  claimP_eq9_Yq pc ≤ dist1 (l * (pc.b : ℝ) ^ pc.base.v0 ℓ *
    claimP_eq9_a pc s x M k1 k2 u t t' false (fun _ => false) / (pc.b : ℝ) ^ pc.base.B)

/-- mixed test, exclusion only at label 1, corner 0. -/
def claimP_eq9_T3 (pc : PCtx) {N : ℕ} (s : PSched pc.H N) (x : ℤ) (M k1 k2 : ℕ)
    (u : Fin pc.H → ℕ) (t t' : Fin N → ℕ) (l n : ℤ) (v : ℕ) (i : Bool) (ω : Fin N → Bool) :
    Prop :=
  ((i = false ∧ ω = fun _ => false) ∧ (l : ℝ) / (pc.b : ℝ) ^ pc.base.B + n / (pc.b : ℝ) ^ v = 0) ∨
    claimP_eq9_Yq pc ≤ dist1 (l * claimP_eq9_a pc s x M k1 k2 u t t' false (fun _ => false) /
      (pc.b : ℝ) ^ pc.base.B + n * claimP_eq9_a pc s x M k1 k2 u t t' i ω / (pc.b : ℝ) ^ v)

theorem claimP_eq9_pass9_iff (pc : PCtx) {N : ℕ} (s : PSched pc.H N) (ℓ : ℝ) (x : ℤ)
    (M k1 k2 : ℕ) (u : Fin pc.H → ℕ) (t t' : Fin N → ℕ) :
    pc.pass9 s ℓ x M k1 k2 u t t' ↔ ∀ l n : ℤ, 1 ≤ |l| → |l| ≤ (pc.L ℓ : ℤ) ^ 100 → 1 ≤ |n| →
      |n| ≤ (pc.L ℓ : ℤ) ^ 100 → ∀ v ∈ pc.base.endpts ℓ, ∀ i : Bool, ∀ ω : Fin N → Bool,
        claimP_eq9_T1 pc s x M k1 k2 u t t' n v i ω ∧ claimP_eq9_T2 pc s ℓ x M k1 k2 u t t' l ∧
          claimP_eq9_T3 pc s x M k1 k2 u t t' l n v i ω := Iff.rfl

/-! ## Failing masses -/

/-- mass, in the pair sampling law (`k₁, k₂ ∈ [K, 2K)`, `x ∈ [X, 2bX)`), where `Q` fails. -/
def claimP_eq9_smass (pc : PCtx) {N : ℕ} (s : PSched pc.H N)
    (Q : ℕ → ℕ → ℤ → ℕ → (Fin pc.H → ℕ) → (Fin N → ℕ) → (Fin N → ℕ) → Prop) : ℝ :=
  ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ pc.xret, ∑ M ∈ pc.base.Mset, ∑ u ∈ pc.base.ubox,
    ∑ t ∈ pc.tbox s, ∑ t' ∈ pc.tbox s,
      if Q k1 k2 x M u t t' then 0 else pc.lawW s x M k1 k2 u t t'

/-- type of a per-test failing mass. -/
abbrev claimP_eq9_FT : Type :=
  (pc : PCtx) → ℝ → (N : ℕ) → PSched pc.H N → ℤ → ℤ → ℕ → Bool → (Fin N → Bool) → ℝ

/-- first test (fixed `n, v, i, ω`). -/
def claimP_eq9_F1 : claimP_eq9_FT := fun pc _ℓ _N s _l n v i ω =>
  claimP_eq9_smass pc s (fun k1 k2 x M u t t' => claimP_eq9_T1 pc s x M k1 k2 u t t' n v i ω)

/-- second test (fixed `l`). -/
def claimP_eq9_F2 : claimP_eq9_FT := fun pc ℓ _N s l _n _v _i _ω =>
  claimP_eq9_smass pc s (fun k1 k2 x M u t t' => claimP_eq9_T2 pc s ℓ x M k1 k2 u t t' l)

/-- mixed test, label 1 at corner 0 (zero otherwise). -/
def claimP_eq9_F3 : claimP_eq9_FT := fun pc _ℓ _N s l n v i ω =>
  claimP_eq9_smass pc s (fun k1 k2 x M u t t' =>
    ¬ (i = false ∧ ω = fun _ => false) ∨ claimP_eq9_T3 pc s x M k1 k2 u t t' l n v i ω)

/-- mixed test, label 2 at corner 0 (zero otherwise). -/
def claimP_eq9_F4 : claimP_eq9_FT := fun pc _ℓ _N s l n v i ω =>
  claimP_eq9_smass pc s (fun k1 k2 x M u t t' =>
    ¬ (i = true ∧ ω = fun _ => false) ∨ claimP_eq9_T3 pc s x M k1 k2 u t t' l n v i ω)

/-- mixed test at a different formal path `ω ≠ 0`, either label (zero for `ω = 0`). -/
def claimP_eq9_F5 : claimP_eq9_FT := fun pc _ℓ _N s l n v i ω =>
  claimP_eq9_smass pc s (fun k1 k2 x M u t t' =>
    (ω = fun _ => false) ∨ claimP_eq9_T3 pc s x M k1 k2 u t t' l n v i ω)

def claimP_eq9_Fall : claimP_eq9_FT := fun pc ℓ N s l n v i ω =>
  max (max (max (max (claimP_eq9_F1 pc ℓ N s l n v i ω) (claimP_eq9_F2 pc ℓ N s l n v i ω))
    (claimP_eq9_F3 pc ℓ N s l n v i ω)) (claimP_eq9_F4 pc ℓ N s l n v i ω))
    (claimP_eq9_F5 pc ℓ N s l n v i ω)

/-- the per-test estimate: a saving `X^{-θ}` for each single test, `θ` fixed before `ℓ` and
`Nmax`, uniformly in the test parameters and in admissible `K`. -/
def claimP_eq9_Bnd (b : ℕ) (u : ℝ) (pcs : ℕ → ℕ → PCtx) (F : claimP_eq9_FT) : Prop :=
  ∃ θ : ℝ, 0 < θ ∧ ∃ ℓ1 : ℝ, 0 < ℓ1 ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ1 → ∀ Nmax : ℕ,
    ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b u ν K → ∀ N ≤ Nmax,
      ∀ s : PSched (pcs ν K).H N, (pcs ν K).SchedOKP s →
      ∀ l n : ℤ, 1 ≤ |l| → |l| ≤ ((pcs ν K).L ℓ : ℤ) ^ 100 → 1 ≤ |n| →
        |n| ≤ ((pcs ν K).L ℓ : ℤ) ^ 100 → ∀ v ∈ (pcs ν K).base.endpts ℓ, ∀ i : Bool,
          ∀ ω : Fin N → Bool, F (pcs ν K) ℓ N s l n v i ω ≤ C * (pcs ν K).Xr ^ (-θ)

theorem claimP_eq9_bnd_max (b : ℕ) (u : ℝ) (pcs : ℕ → ℕ → PCtx)
    (hX : ∀ ν K, 1 ≤ (pcs ν K).Xr) (F G : claimP_eq9_FT)
    (hF : claimP_eq9_Bnd b u pcs F) (hG : claimP_eq9_Bnd b u pcs G) :
    claimP_eq9_Bnd b u pcs (fun pc ℓ N s l n v i ω => max (F pc ℓ N s l n v i ω)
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

theorem claimP_eq9_union (pc : PCtx) {N : ℕ} (s : PSched pc.H N) {ι : Type} (I : Finset ι)
    (Q : ℕ → ℕ → ℤ → ℕ → (Fin pc.H → ℕ) → (Fin N → ℕ) → (Fin N → ℕ) → Prop)
    (Qi : ι → ℕ → ℕ → ℤ → ℕ → (Fin pc.H → ℕ) → (Fin N → ℕ) → (Fin N → ℕ) → Prop)
    (h : ∀ k1 k2 x M u t t', ¬ Q k1 k2 x M u t t' → ∃ i ∈ I, ¬ Qi i k1 k2 x M u t t') :
    claimP_eq9_smass pc s Q ≤ ∑ i ∈ I, claimP_eq9_smass pc s (Qi i) := by
  unfold claimP_eq9_smass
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
  have hw := pc.lawW_nonneg s (x : ℤ) M k1 k2 u t t'
  have hnn : ∀ i ∈ I, 0 ≤ (if Qi i k1 k2 x M u t t' then (0 : ℝ)
      else pc.lawW s x M k1 k2 u t t') :=
    fun i _ => by split_ifs <;> [exact le_rfl; exact hw]
  by_cases hq : Q k1 k2 x M u t t'
  · rw [if_pos hq]; exact sum_nonneg hnn
  · obtain ⟨i, hi, hni⟩ := h _ _ _ _ _ _ _ hq
    rw [if_neg hq]
    calc pc.lawW s x M k1 k2 u t t' = (if Qi i k1 k2 x M u t t' then (0 : ℝ)
          else pc.lawW s x M k1 k2 u t t') := by rw [if_neg hni]
      _ ≤ _ := single_le_sum (f := fun i => if Qi i k1 k2 x M u t t' then (0 : ℝ)
          else pc.lawW s x M k1 k2 u t t') hnn hi

/-- the predicate of test number `j`. -/
def claimP_eq9_Q (pc : PCtx) {N : ℕ} (s : PSched pc.H N) (ℓ : ℝ)
    (i : (ℤ × ℤ × ℕ × Bool × (Fin N → Bool)) × Fin 5) :
    ℕ → ℕ → ℤ → ℕ → (Fin pc.H → ℕ) → (Fin N → ℕ) → (Fin N → ℕ) → Prop :=
  fun k1 k2 x M u t t' =>
    if i.2 = 0 then claimP_eq9_T1 pc s x M k1 k2 u t t' i.1.2.1 i.1.2.2.1 i.1.2.2.2.1 i.1.2.2.2.2
    else if i.2 = 1 then claimP_eq9_T2 pc s ℓ x M k1 k2 u t t' i.1.1
    else if i.2 = 2 then ¬ (i.1.2.2.2.1 = false ∧ i.1.2.2.2.2 = fun _ => false) ∨
      claimP_eq9_T3 pc s x M k1 k2 u t t' i.1.1 i.1.2.1 i.1.2.2.1 i.1.2.2.2.1 i.1.2.2.2.2
    else if i.2 = 3 then ¬ (i.1.2.2.2.1 = true ∧ i.1.2.2.2.2 = fun _ => false) ∨
      claimP_eq9_T3 pc s x M k1 k2 u t t' i.1.1 i.1.2.1 i.1.2.2.1 i.1.2.2.2.1 i.1.2.2.2.2
    else (i.1.2.2.2.2 = fun _ => false) ∨
      claimP_eq9_T3 pc s x M k1 k2 u t t' i.1.1 i.1.2.1 i.1.2.2.1 i.1.2.2.2.1 i.1.2.2.2.2

theorem claimP_eq9_det (pc : PCtx) {N : ℕ} (s : PSched pc.H N) (ℓ E : ℝ)
    (hE : ∀ l n : ℤ, 1 ≤ |l| → |l| ≤ (pc.L ℓ : ℤ) ^ 100 → 1 ≤ |n| →
      |n| ≤ (pc.L ℓ : ℤ) ^ 100 → ∀ v ∈ pc.base.endpts ℓ, ∀ i : Bool, ∀ ω : Fin N → Bool,
        claimP_eq9_Fall pc ℓ N s l n v i ω ≤ E) :
    pc.failMass s ℓ ≤
      ((claim_eq9_Tset ((pc.L ℓ : ℤ) ^ 100)).card *
        ((claim_eq9_Tset ((pc.L ℓ : ℤ) ^ 100)).card *
          ((pc.base.endpts ℓ).card * (2 * 2 ^ N))) * 5 : ℕ) * E := by
  set T := claim_eq9_Tset ((pc.L ℓ : ℤ) ^ 100) with hT
  set I : Finset ((ℤ × ℤ × ℕ × Bool × (Fin N → Bool)) × Fin 5) :=
    (T ×ˢ T ×ˢ pc.base.endpts ℓ ×ˢ (Finset.univ : Finset Bool) ×ˢ
      (Finset.univ : Finset (Fin N → Bool))) ×ˢ Finset.univ with hI
  have hcard : I.card = T.card * (T.card * ((pc.base.endpts ℓ).card * (2 * 2 ^ N))) * 5 := by
    simp [hI, Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_bool]
  have hfail : pc.failMass s ℓ =
      claimP_eq9_smass pc s (fun k1 k2 x M u t t' => pc.pass9 s ℓ x M k1 k2 u t t') := rfl
  have hmemT : ∀ l, l ∈ T ↔ 1 ≤ |l| ∧ |l| ≤ (pc.L ℓ : ℤ) ^ 100 := by
    intro l
    simp only [hT, claim_eq9_Tset, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h3, abs_le.2 ⟨h1, h2⟩⟩
    · rintro ⟨h3, h4⟩; exact ⟨abs_le.1 h4, h3⟩
  rw [hfail]
  refine (claimP_eq9_union pc s I _ (claimP_eq9_Q pc s ℓ) ?_).trans ?_
  · intro k1 k2 x M u t t' hq
    rw [claimP_eq9_pass9_iff] at hq
    push_neg at hq
    obtain ⟨l, n, hl1, hl2, hn1, hn2, v, hv, i, ω, hfail⟩ := hq
    have hmem : ∀ j : Fin 5, ((l, n, v, i, ω), j) ∈ I := fun j => by
      simp only [hI, Finset.mem_product, Finset.mem_univ, and_true]
      exact ⟨(hmemT l).2 ⟨hl1, hl2⟩, (hmemT n).2 ⟨hn1, hn2⟩, hv⟩
    by_cases h1 : claimP_eq9_T1 pc s x M k1 k2 u t t' n v i ω
    · by_cases h2 : claimP_eq9_T2 pc s ℓ x M k1 k2 u t t' l
      · have h3 := hfail h1 h2
        by_cases hω : ω = fun _ => false
        · cases i
          · refine ⟨((l, n, v, false, ω), 2), hmem 2, ?_⟩
            simp only [claimP_eq9_Q]
            simp only [show (2 : Fin 5) ≠ 0 by decide, show (2 : Fin 5) ≠ 1 by decide, if_false,
              if_true]
            push_neg
            exact ⟨by simp [hω], h3⟩
          · refine ⟨((l, n, v, true, ω), 3), hmem 3, ?_⟩
            simp only [claimP_eq9_Q]
            simp only [show (3 : Fin 5) ≠ 0 by decide, show (3 : Fin 5) ≠ 1 by decide,
              show (3 : Fin 5) ≠ 2 by decide, if_false, if_true]
            push_neg
            exact ⟨by simp [hω], h3⟩
        · refine ⟨((l, n, v, i, ω), 4), hmem 4, ?_⟩
          simp only [claimP_eq9_Q]
          simp only [show (4 : Fin 5) ≠ 0 by decide, show (4 : Fin 5) ≠ 1 by decide,
            show (4 : Fin 5) ≠ 2 by decide, show (4 : Fin 5) ≠ 3 by decide, if_false]
          push_neg
          exact ⟨hω, h3⟩
      · refine ⟨((l, n, v, i, ω), 1), hmem 1, ?_⟩
        simp only [claimP_eq9_Q]
        simp only [show (1 : Fin 5) ≠ 0 by decide, if_false, if_true]
        exact h2
    · refine ⟨((l, n, v, i, ω), 0), hmem 0, ?_⟩
      simp only [claimP_eq9_Q, if_true]
      exact h1
  · rw [← hcard]
    have : ∀ j ∈ I, claimP_eq9_smass pc s (claimP_eq9_Q pc s ℓ j) ≤ E := by
      rintro ⟨⟨l, n, v, i, ω⟩, j⟩ hj
      simp only [hI, Finset.mem_product, Finset.mem_univ, and_true] at hj
      obtain ⟨hl, hn, hv⟩ := hj
      have hb := hE l n ((hmemT l).1 hl).1 ((hmemT l).1 hl).2 ((hmemT n).1 hn).1
        ((hmemT n).1 hn).2 v hv i ω
      simp only [claimP_eq9_Fall] at hb
      refine le_trans ?_ hb
      fin_cases j
      · exact (le_max_left _ _).trans ((le_max_left _ _).trans
          ((le_max_left _ _).trans (le_max_left _ _)))
      · exact (le_max_right _ _).trans ((le_max_left _ _).trans
          ((le_max_left _ _).trans (le_max_left _ _)))
      · exact (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
      · exact (le_max_right _ _).trans (le_max_left _ _)
      · exact le_max_right _ _
    calc ∑ j ∈ I, claimP_eq9_smass pc s (claimP_eq9_Q pc s ℓ j) ≤ ∑ _j ∈ I, E := sum_le_sum this
      _ = (I.card : ℝ) * E := by rw [Finset.sum_const, nsmul_eq_mul]

/-- one scale: from the per-test bound `C X^{-θ}` to the bound on the failing mass. -/
theorem claimP_eq9_step (pc : PCtx) (hb : 2 ≤ pc.b) (hη : 0 < pc.pr.η1) (hχ : 0 < pc.pr.χ)
    (hχ1 : pc.pr.χ ≤ 1) (θ ℓ : ℝ) (hθ : 0 < θ) (hℓ : 0 < ℓ)
    (hℓθ : 100 * (ℓ * pc.pr.η1) ≤ θ / 8) (C : ℝ) (hC : 0 ≤ C) {N : ℕ} (Nmax : ℕ) (hN : N ≤ Nmax)
    (s : PSched pc.H N)
    (hE : ∀ l n : ℤ, 1 ≤ |l| → |l| ≤ (pc.L ℓ : ℤ) ^ 100 → 1 ≤ |n| →
      |n| ≤ (pc.L ℓ : ℤ) ^ 100 → ∀ v ∈ pc.base.endpts ℓ, ∀ i : Bool, ∀ ω : Fin N → Bool,
        claimP_eq9_Fall pc ℓ N s l n v i ω ≤ C * pc.Xr ^ (-θ)) :
    pc.failMass s ℓ ≤
      (90 * (2 + 1 / (θ / 4 * Real.log 2)) * 2 ^ Nmax * C) * pc.Xr ^ (-(θ / 2)) := by
  have hb1 : (1 : ℝ) < pc.b := by exact_mod_cast (by omega : 1 < pc.b)
  have hX1 : 1 ≤ pc.Xr := one_le_pow₀ hb1.le
  have hX0 : 0 < pc.Xr := by linarith
  have hdet := claimP_eq9_det pc s ℓ _ hE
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
  have hEc : ((pc.base.endpts ℓ).card : ℝ) ≤ K * q ^ 2 := by
    have h1 := claim_eq9_card_endpts pc.base ℓ
    have h2 := claim_eq9_nu_le pc.b hb (θ / 4) (by positivity) pc.ν
    have h3 : ((pc.b : ℝ) ^ pc.ν) ^ (θ / 4) = q ^ 2 := by
      rw [hq, ← Real.rpow_natCast (pc.Xr ^ (θ / 8)) 2, ← Real.rpow_mul hX0.le]
      show ((pc.b : ℝ) ^ pc.ν) ^ (θ / 4) = ((pc.b : ℝ) ^ pc.ν) ^ (θ / 8 * ((2 : ℕ) : ℝ))
      congr 1; push_cast; ring
    rw [h3] at h2
    have h1' : ((pc.base.endpts ℓ).card : ℝ) ≤ pc.ν + 2 := h1
    linarith
  have h2N : (2 : ℝ) ^ N ≤ 2 ^ Nmax := pow_le_pow_right₀ (by norm_num) hN
  have hq4 : q ^ 4 * pc.Xr ^ (-θ) = pc.Xr ^ (-(θ / 2)) := by
    rw [hq, ← Real.rpow_natCast (pc.Xr ^ (θ / 8)) 4, ← Real.rpow_mul hX0.le, ← Real.rpow_add hX0]
    congr 1; push_cast; ring
  refine hdet.trans ?_
  push_cast
  have hCX : 0 ≤ C * pc.Xr ^ (-θ) := by positivity
  calc (T.card : ℝ) * ((T.card : ℝ) * (((pc.base.endpts ℓ).card : ℝ) * (2 * 2 ^ N))) * 5 *
        (C * pc.Xr ^ (-θ))
      ≤ (3 * q) * ((3 * q) * ((K * q ^ 2) * (2 * 2 ^ Nmax))) * 5 * (C * pc.Xr ^ (-θ)) := by
        gcongr
    _ = 90 * K * 2 ^ Nmax * C * (q ^ 4 * pc.Xr ^ (-θ)) := by ring
    _ = _ := by rw [hq4]

/-! ## Transfer to uniform `(x, k₁, k₂)` (Section 5 for the pair: stability + mass) -/

/-- mass, in the `(k₁, k₂, x, M, u)`-part of the pair law, of the samples where `F` fails at
`z_0 = x + ∑ q_h u_h`. -/
def claimP_eq9_tmass (pc : PCtx) (F : ℕ → ℕ → ℤ → Prop) : ℝ :=
  ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ pc.xret, ∑ M ∈ pc.base.Mset, ∑ u ∈ pc.base.ubox,
    if F k1 k2 ((x : ℤ) + ∑ h : Fin pc.H, pc.base.q h M * (u h : ℤ)) then 0
    else pc.jw x M k1 k2 * ∏ h : Fin pc.H, ((pc.base.R h : ℝ))⁻¹

theorem claimP_eq9_Wext_nonneg (pc : PCtx) (x : ℤ) (M k1 k2 : ℕ) : 0 ≤ pc.Wext 1 x M k1 k2 := by
  have h := pc.jw_nonneg x M k1 k2
  unfold PCtx.jw at h
  have hZ := pc.Z_nonneg 1
  have hD : (0 : ℝ) ≤ (pc.xN : ℝ) * pc.base.Mset.card * (pc.K : ℝ) ^ 2 := by positivity
  unfold PCtx.Wext at h ⊢
  split_ifs with h1
  · unfold PCtx.W
    refine Finset.prod_nonneg fun τ _ => ?_
    have : 0 ≤ 1 * pc.base.sig τ := by unfold Ctx.sig Ctx.Xr; positivity
    unfold ptent
    exact mul_nonneg (mul_nonneg (inv_nonneg.2 this) (le_max_left _ _))
      (mul_nonneg (inv_nonneg.2 this) (le_max_left _ _))
  · exact le_rfl

theorem claimP_eq9_swap5 {α β γ δ ε : Type*} (A : Finset α) (B : Finset β) (C : Finset γ)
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
theorem claimP_eq9_transfer_ct (pc : PCtx) (hb : 2 ≤ pc.b) (hη : 0 < pc.pr.η1)
    (hηΔ : pc.pr.η1 ≤ pc.base.Δ / 10) (hχ : 0 < pc.pr.χ) (hχ1 : pc.pr.χ ≤ 1)
    (c2 C2 cm Cm : ℝ) (hC2 : 0 ≤ C2) (hCm : 0 ≤ Cm)
    (hst : ∀ (uu : Fin pc.H → ℕ → ℕ → ℕ → ℤ) (y : ℕ → ℕ → ℕ → ℤ),
        (∀ h M k1 k2, (|uu h M k1 k2| : ℝ) ≤ pc.Xr ^ (pc.base.Δ / 10)) →
        (∀ M k1 k2, (|y M k1 k2| : ℝ) ≤ pc.Xr ^ (pc.base.Δ / 10)) →
        ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox,
          ∑ x ∈ Finset.Ico (-(pc.Xn : ℤ)) (pc.xN + pc.Xn), ∑ M ∈ pc.base.Mset,
            |pc.Wext 1 (x + ∑ h : Fin pc.H, pc.base.q h M * uu h M k1 k2
                + (pc.base.Q : ℤ) * y M k1 k2) M k1 k2 - pc.Wext 1 x M k1 k2| / pc.Z 1 /
              ((pc.xN : ℝ) * pc.base.Mset.card * (pc.K : ℝ) ^ 2)
          ≤ C2 * pc.Xr ^ (-c2))
    (hms : ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN,
        |∑ M ∈ pc.base.Mset, pc.jw x M k1 k2 - ((pc.xN : ℝ) * (pc.K : ℝ) ^ 2)⁻¹|
          ≤ Cm * pc.Xr ^ (-cm))
    (F : ℕ → ℕ → ℤ → Prop) :
    claimP_eq9_tmass pc F ≤ (∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox,
        (((Finset.range pc.xN).filter (fun x : ℕ => ¬ F k1 k2 x)).card : ℝ)) /
        ((pc.xN : ℝ) * (pc.K : ℝ) ^ 2) + (C2 + Cm) * pc.Xr ^ (-min c2 cm) := by
  have hb1 : (1 : ℝ) ≤ pc.b := by exact_mod_cast (by omega : 1 ≤ pc.b)
  have hX1 : 1 ≤ pc.Xr := one_le_pow₀ hb1
  have hX0 : 0 ≤ pc.Xr := by linarith
  have hZ0 : 0 ≤ pc.Z 1 := pc.Z_nonneg 1
  set Dd : ℝ := (pc.xN : ℝ) * pc.base.Mset.card * (pc.K : ℝ) ^ 2 with hDd
  have hD0 : 0 ≤ Dd := by positivity
  set N0 : ℝ := (pc.xN : ℝ) * (pc.K : ℝ) ^ 2 with hN0
  have hjw : ∀ (x : ℤ) M k1 k2, pc.jw x M k1 k2 = pc.Wext 1 x M k1 k2 / pc.Z 1 / Dd :=
    fun x M k1 k2 => rfl
  have hW0 := claimP_eq9_Wext_nonneg pc
  have hWs : ∀ (x : ℤ) M k1 k2, pc.Wext 1 x M k1 k2 ≠ 0 → 0 ≤ x ∧ x < (pc.xN : ℤ) := by
    intro x M k1 k2 h
    unfold PCtx.Wext at h
    split_ifs at h with h1
    · exact h1
    · exact absurd rfl h
  set Kb : ℝ := (∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox,
        (((Finset.range pc.xN).filter (fun x : ℕ => ¬ F k1 k2 x)).card : ℝ)) / N0
      + (C2 + Cm) * pc.Xr ^ (-min c2 cm) with hKb
  have hpow : ∀ c, min c2 cm ≤ c → pc.Xr ^ (-c) ≤ pc.Xr ^ (-min c2 cm) := fun c hc =>
    Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have hper : ∀ u ∈ pc.base.ubox, ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ pc.xret,
      ∑ M ∈ pc.base.Mset,
      (if F k1 k2 ((x : ℤ) + ∑ h : Fin pc.H, pc.base.q h M * (u h : ℤ)) then 0
        else pc.jw x M k1 k2) ≤ Kb := by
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
    have hsplit : ∀ k1 k2 (x : ℕ) M, (if F k1 k2 ((x : ℤ) + S M) then 0 else pc.jw x M k1 k2) ≤
        (if F k1 k2 ((x : ℤ) + S M) then 0 else pc.Wext 1 ((x : ℤ) + S M) M k1 k2 / pc.Z 1 / Dd)
        + |pc.Wext 1 ((x : ℤ) + S M) M k1 k2 - pc.Wext 1 x M k1 k2| / pc.Z 1 / Dd := by
      intro k1 k2 x M
      have hE : 0 ≤ |pc.Wext 1 ((x : ℤ) + S M) M k1 k2 - pc.Wext 1 x M k1 k2| / pc.Z 1 / Dd := by
        positivity
      split_ifs
      · linarith
      · rw [hjw, ← add_div, ← add_div]
        refine div_le_div_of_nonneg_right (div_le_div_of_nonneg_right ?_ hZ0) hD0
        have := le_abs_self (pc.Wext 1 x M k1 k2 - pc.Wext 1 ((x : ℤ) + S M) M k1 k2)
        rw [abs_sub_comm] at this
        linarith
    -- main part, per pair
    have hmain1 : ∀ k1 k2, ∑ x ∈ pc.xret, ∑ M ∈ pc.base.Mset,
        (if F k1 k2 ((x : ℤ) + S M) then 0 else pc.Wext 1 ((x : ℤ) + S M) M k1 k2 / pc.Z 1 / Dd)
        ≤ ∑ x ∈ Finset.range pc.xN, ∑ M ∈ pc.base.Mset,
            (if F k1 k2 (x : ℤ) then 0 else pc.jw x M k1 k2) := by
      intro k1 k2
      rw [Finset.sum_comm]
      have h1 : ∀ M ∈ pc.base.Mset, ∑ x ∈ pc.xret,
          (if F k1 k2 ((x : ℤ) + S M) then 0 else pc.Wext 1 ((x : ℤ) + S M) M k1 k2 / pc.Z 1 / Dd)
          ≤ ∑ x ∈ Finset.range pc.xN, (if F k1 k2 (x : ℤ) then 0 else pc.jw x M k1 k2) := by
        intro M _
        refine claim_eq9_shift _ (S M) pc.xN
          (fun z => if F k1 k2 z then 0 else pc.Wext 1 z M k1 k2 / pc.Z 1 / Dd)
          (fun z => ?_) (fun z hz => ?_)
        · split_ifs
          · exact le_rfl
          · exact div_nonneg (div_nonneg (hW0 _ _ _ _) hZ0) hD0
        · split_ifs at hz with hF
          · exact absurd rfl hz
          · have : pc.Wext 1 z M k1 k2 ≠ 0 := by
              intro h0; apply hz; rw [h0]; simp
            exact hWs z M k1 k2 this
      refine (Finset.sum_le_sum h1).trans (le_of_eq ?_)
      exact Finset.sum_comm
    have hmain2 : ∀ k1 k2, ∑ x ∈ Finset.range pc.xN, ∑ M ∈ pc.base.Mset,
          (if F k1 k2 (x : ℤ) then 0 else pc.jw x M k1 k2)
        ≤ (((Finset.range pc.xN).filter (fun x : ℕ => ¬ F k1 k2 x)).card : ℝ) / N0 +
          ∑ x ∈ Finset.range pc.xN, |∑ M ∈ pc.base.Mset, pc.jw x M k1 k2 - N0⁻¹| := by
      intro k1 k2
      have h2 : ∀ x ∈ Finset.range pc.xN, ∑ M ∈ pc.base.Mset,
          (if F k1 k2 (x : ℤ) then 0 else pc.jw x M k1 k2)
          ≤ (if F k1 k2 (x : ℤ) then 0 else N0⁻¹) +
            |∑ M ∈ pc.base.Mset, pc.jw x M k1 k2 - N0⁻¹| := by
        intro x _
        split_ifs
        · simp
        · have := le_abs_self (∑ M ∈ pc.base.Mset, pc.jw x M k1 k2 - N0⁻¹)
          linarith
      refine (Finset.sum_le_sum h2).trans ?_
      rw [Finset.sum_add_distrib]
      refine add_le_add (le_of_eq ?_) le_rfl
      rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul,
        div_eq_mul_inv]
    have hmain : ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ pc.xret, ∑ M ∈ pc.base.Mset,
        (if F k1 k2 ((x : ℤ) + S M) then 0 else pc.Wext 1 ((x : ℤ) + S M) M k1 k2 / pc.Z 1 / Dd)
        ≤ (∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox,
            (((Finset.range pc.xN).filter (fun x : ℕ => ¬ F k1 k2 x)).card : ℝ)) / N0
          + Cm * pc.Xr ^ (-cm) := by
      calc _ ≤ ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox,
            ((((Finset.range pc.xN).filter (fun x : ℕ => ¬ F k1 k2 x)).card : ℝ) / N0 +
              ∑ x ∈ Finset.range pc.xN, |∑ M ∈ pc.base.Mset, pc.jw x M k1 k2 - N0⁻¹|) :=
            Finset.sum_le_sum fun k1 _ => Finset.sum_le_sum fun k2 _ =>
              (hmain1 k1 k2).trans (hmain2 k1 k2)
        _ = _ := by simp only [Finset.sum_add_distrib, Finset.sum_div]
        _ ≤ _ := add_le_add le_rfl hms
    have herr : ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ pc.xret, ∑ M ∈ pc.base.Mset,
        |pc.Wext 1 ((x : ℤ) + S M) M k1 k2 - pc.Wext 1 x M k1 k2| / pc.Z 1 / Dd
        ≤ C2 * pc.Xr ^ (-c2) := by
      refine le_trans ?_ hst'
      refine Finset.sum_le_sum fun k1 _ => Finset.sum_le_sum fun k2 _ => ?_
      have hinj : Set.InjOn (fun x : ℕ => (x : ℤ)) ((pc.xret : Finset ℕ) : Set ℕ) := by
        intro x _ y _ h; simpa using h
      rw [← Finset.sum_image (f := fun z : ℤ => ∑ M ∈ pc.base.Mset,
        |pc.Wext 1 (z + S M) M k1 k2 - pc.Wext 1 z M k1 k2| / pc.Z 1 / Dd) hinj]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun z _ _ =>
        Finset.sum_nonneg fun M _ => by positivity)
      intro z hz
      simp only [Finset.mem_image, PCtx.xret, Finset.mem_Ico] at hz
      obtain ⟨x, ⟨h1, h2⟩, rfl⟩ := hz
      rw [Finset.mem_Ico]
      have : 2 * pc.b * pc.Xn ≤ pc.xN := by unfold PCtx.xN; nlinarith
      constructor <;> push_cast <;> omega
    calc _ ≤ ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ pc.xret, ∑ M ∈ pc.base.Mset,
          ((if F k1 k2 ((x : ℤ) + S M) then 0
              else pc.Wext 1 ((x : ℤ) + S M) M k1 k2 / pc.Z 1 / Dd) +
            |pc.Wext 1 ((x : ℤ) + S M) M k1 k2 - pc.Wext 1 x M k1 k2| / pc.Z 1 / Dd) :=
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
  calc claimP_eq9_tmass pc F
      = ∑ u ∈ pc.base.ubox, (∏ h : Fin pc.H, ((pc.base.R h : ℝ))⁻¹) *
          ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ pc.xret, ∑ M ∈ pc.base.Mset,
            (if F k1 k2 ((x : ℤ) + ∑ h : Fin pc.H, pc.base.q h M * (u h : ℤ)) then 0
              else pc.jw x M k1 k2) := by
        unfold claimP_eq9_tmass
        rw [claimP_eq9_swap5]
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

/-! ## Per-test estimates -/

/-- the regime facts used by the counting step. -/
theorem claimP_eq9_basic (b : ℕ) (P : ℤ[X]) :
    PRegime b P (fun pp => 0 < pp.η1 ∧ 0 < pp.χ ∧ pp.χ ≤ 1) := by
  intro m E hE a0 c0 l' ha hc0 CP hCP
  exact ⟨0, fun k _ _ => ⟨1, one_pos, fun η1 h1 _ => ⟨1, one_pos, fun χ h3 h4 => ⟨h1, h3, h4.le⟩⟩⟩⟩

/-- the hypotheses common to the per-test estimates. -/
def claimP_eq9_Est (F : claimP_eq9_FT) : Prop :=
  ∀ (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : 3 ≤ P.natDegree) (hlead : 0 < P.leadingCoeff)
    (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ) (u : ℝ) (hu : 0 < u),
    PRegime b P (fun pp => ForBandsP b P u pp (fun pcs => claimP_eq9_Bnd b u pcs F))

/-! ### Regime transfer, counting, base estimate -/

theorem claimP_eq9_basic3 (b : ℕ) (P : ℤ[X]) (hd : 3 ≤ P.natDegree) :
    PRegime b P (fun pp => 0 < pp.η1 ∧ pp.η1 ≤ 2 * lam P.natDegree / (pp.m : ℝ) ^ pp.k / 10 ∧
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
theorem claimP_eq9_transfer (h_mass : claimP_mass) (h_stability : claimP_stability)
    (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : 3 ≤ P.natDegree) (hlead : 0 < P.leadingCoeff)
    (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ) (u : ℝ) (hu : 0 < u) :
    PRegime b P (fun pp => ForBandsP b P u pp (fun pcs => ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b u ν K → ∀ F : ℕ → ℕ → ℤ → Prop,
        claimP_eq9_tmass (pcs ν K) F ≤ (∑ k1 ∈ (pcs ν K).kbox, ∑ k2 ∈ (pcs ν K).kbox,
          (((Finset.range (pcs ν K).xN).filter (fun x : ℕ => ¬ F k1 k2 x)).card : ℝ)) /
          (((pcs ν K).xN : ℝ) * ((pcs ν K).K : ℝ) ^ 2) + C * (pcs ν K).Xr ^ (-c))) := by
  refine pregime_mono (pregime_and (claimP_eq9_basic3 b P hd)
    (pregime_and (h_stability b hb P hd hlead γ hγ D u hu)
      (h_mass b hb P hd hlead γ hγ D u hu))) ?_
  rintro pp ⟨⟨hη, hηΔ, -, hχ, hχ1⟩, hst, hms⟩ ν1 bands hbands
  obtain ⟨c2, hc2, C2, hC2, ν2, H2⟩ := hst ν1 bands hbands
  obtain ⟨cm, hcm, Cm, hCm, νm, Hm⟩ := hms ν1 bands hbands
  refine ⟨min c2 cm, lt_min hc2 hcm, C2 + Cm, by positivity, max ν2 νm, fun ν hν K hK F => ?_⟩
  exact claimP_eq9_transfer_ct ⟨b, P, pp.at b ν K, ν, K, bands ν K⟩ hb hη hηΔ hχ hχ1
    c2 C2 cm Cm hC2 hCm (H2 ν (le_trans (le_max_left _ _) hν) K hK)
    (Hm ν (le_trans (le_max_right _ _) hν) K hK).2 F

/-- the integer numerator of the top `x`-coefficient (degree `d - 1`) of
`k·(d/dx)P(k₁x) + k'·(d/dx)P(k₂x)`. -/
def claimP_eq9_topA (P : ℤ[X]) (k k' : ℤ) (k1 k2 : ℕ) : ℤ :=
  k * (derivative (Pk P k1)).coeff (P.natDegree - 1) +
    k' * (derivative (Pk P k2)).coeff (P.natDegree - 1)

theorem claimP_eq9_dist1_ndvd (m Bn : ℤ) (hB : 0 < Bn) (hm : ¬ Bn ∣ m) :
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

theorem claimP_eq9_natDegree_dPk (P : ℤ[X]) (k : ℕ) :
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
theorem claimP_eq9_count_good (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : 3 ≤ P.natDegree)
    (θY : ℝ) (hθY : 0 < θY) (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ θ : ℝ, 0 < θ ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ Y : ℝ, ((b : ℝ) ^ ν) ^ θY ≤ Y →
      ∀ (k k' : ℤ) (w : ℕ), (b : ℝ) ^ w ≤ ((b : ℝ) ^ ν) ^ (0.9 : ℝ) → ∀ k1 k2 : ℕ,
        (∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ ((b : ℝ) ^ ν) ^ ρ →
          ¬ ((b : ℤ) ^ w ∣ (q : ℤ) * claimP_eq9_topA P k k' k1 k2)) →
        (((Finset.range (4 * b * b ^ ν)).filter (fun x : ℕ => ¬ (Y ^ (-(1 / 4 : ℝ)) ≤
            dist1 (((k : ℝ) * (((derivative (Pk P k1)).eval (x : ℤ) : ℤ) : ℝ) +
              (k' : ℝ) * (((derivative (Pk P k2)).eval (x : ℤ) : ℤ) : ℝ)) / (b : ℝ) ^ w)))).card
            : ℝ) ≤ 16 * ((b : ℝ) ^ ν) ^ (-θ) * ((4 * b * b ^ ν : ℕ) : ℝ) := by
  set h : ℕ := P.natDegree - 1 with hh
  have hh2 : 2 ≤ h := by omega
  obtain ⟨C0, K0, hC0, hK0, hPAC⟩ := H4.poly_arc_count h (by omega)
  have hdR : (3 : ℝ) ≤ P.natDegree := by exact_mod_cast hd
  have hh2R : (2 : ℝ) ≤ h := by exact_mod_cast hh2
  have hhR : (h : ℝ) ≤ P.natDegree := by exact_mod_cast (by omega : h ≤ P.natDegree)
  set τ : ℝ := min (min (θY / (1000 * (K0 + P.natDegree))) (1 / (4 * (K0 + P.natDegree))))
    (ρ / (2 * (K0 + 1))) with hτdef
  have hKd : 0 < K0 + P.natDegree := by positivity
  have hτ : 0 < τ := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  have hτ2 : τ * (K0 + h) ≤ 1 / 4 := by
    have h1 : τ ≤ 1 / (4 * (K0 + P.natDegree)) := (min_le_left _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  have hτK : τ * K0 ≤ 1 / 4 := by nlinarith
  have hτρ : τ * (K0 + 1) ≤ ρ / 2 := by
    have h1 : τ ≤ ρ / (2 * (K0 + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  refine ⟨min (θY / 4) (τ / 2), lt_min (by positivity) (by positivity), ?_⟩
  obtain ⟨n1, H1⟩ := claim_eq9_tend b hb τ hτ 2
  obtain ⟨n2, H2⟩ := claim_eq9_tend b hb (1 / 2) (by norm_num) C0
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
  have hC0X : C0 ≤ X ^ (1 / 2 : ℝ) :=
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
    calc C0 * X ^ (τ * K0) ≤ X ^ (1 / 2 : ℝ) * X ^ (1 / 4 : ℝ) :=
          mul_le_mul hC0X a (by positivity) (by positivity)
      _ = X ^ (3 / 4 : ℝ) := by rw [← Real.rpow_add hX0]; norm_num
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
      have := claimP_eq9_natDegree_dPk P k1; omega)]
    rw [Polynomial.eval_eq_sum_range' (n := h + 1) (p := derivative (Pk P k2)) (by
      have := claimP_eq9_natDegree_dPk P k2; omega)]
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
    set m : ℤ := (q : ℤ) * claimP_eq9_topA P k k' k1 k2 with hm
    set Bn : ℤ := (b : ℤ) ^ w with hBn
    have hBpos : 0 < Bn := by rw [hBn]; positivity
    have hBnR : ((Bn : ℤ) : ℝ) = (b : ℝ) ^ w := by rw [hBn]; push_cast; rfl
    have hd1 := claimP_eq9_dist1_ndvd m Bn hBpos hnd
    have heq : (q : ℝ) * c h = (m : ℝ) / (Bn : ℝ) := by
      rw [hBnR, hm, hc]; unfold claimP_eq9_topA; push_cast; ring
    rw [heq]
    refine lt_of_lt_of_le ?_ hd1
    have hHh : (Hn : ℝ) ^ h ≤ X ^ (τ * h) := by
      calc (Hn : ℝ) ^ h ≤ (X ^ τ) ^ h := pow_le_pow_left₀ (Nat.cast_nonneg _) hHle h
        _ = X ^ (τ * h) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hX0.le]
    have hNh : X ^ (2 : ℝ) ≤ (N : ℝ) ^ h := by
      calc X ^ (2 : ℝ) = X ^ (2 : ℕ) := by norm_cast
        _ ≤ X ^ h := pow_le_pow_right₀ hX1.le hh2
        _ ≤ (N : ℝ) ^ h := pow_le_pow_left₀ hX0.le (by linarith) h
    have hX2 : 0 < X ^ (2 : ℝ) := by positivity
    have hlhs : C0 * T ^ K0 * Hn ^ h / (N : ℝ) ^ h ≤ X ^ (-(5 / 4 : ℝ)) := by
      rw [div_le_iff₀ (lt_of_lt_of_le hX2 hNh), hTK]
      calc C0 * X ^ (τ * K0) * (Hn : ℝ) ^ h ≤ X ^ (1 / 2 : ℝ) * X ^ (τ * K0) * X ^ (τ * h) := by
            gcongr
        _ = X ^ (1 / 2 + τ * K0 + τ * h) := by rw [Real.rpow_add hX0, Real.rpow_add hX0]
        _ ≤ X ^ (3 / 4 : ℝ) := hrp _ _ (by nlinarith)
        _ = X ^ (-(5 / 4 : ℝ)) * X ^ (2 : ℝ) := by rw [← Real.rpow_add hX0]; norm_num
        _ ≤ X ^ (-(5 / 4 : ℝ)) * (N : ℝ) ^ h := by gcongr
    have hlt : X ^ (-(5 / 4 : ℝ)) < X ^ (-(0.9 : ℝ)) :=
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
theorem claimP_eq9_rootmod (g d : ℕ) (hg : g ≠ 0) (hd : 1 ≤ d) :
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

theorem claimP_eq9_coeff_top (P : ℤ[X]) (hd : 1 ≤ P.natDegree) (y : ℕ) :
    (derivative (Pk P y)).coeff (P.natDegree - 1) =
      P.leadingCoeff * (P.natDegree : ℤ) * (y : ℤ) ^ P.natDegree := by
  rw [Polynomial.coeff_derivative, Pk, Polynomial.comp_C_mul_X_coeff,
    show P.natDegree - 1 + 1 = P.natDegree by omega, Polynomial.leadingCoeff]
  push_cast
  rw [show ((P.natDegree - 1 : ℕ) : ℤ) + 1 = (P.natDegree : ℤ) by omega]
  ring

/-- bad multipliers for one label (`k' = 0`): `y ∈ [K, 2K)` with `b^w | q·k·d·lead·y^d` for some
`q ≤ X^ρ` have density `≤ C X^{-θ}`. -/
theorem claimP_eq9_bad_single (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : 3 ≤ P.natDegree) (u : ℝ)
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
  have hdR : (3 : ℝ) ≤ d := by exact_mod_cast hd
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
    obtain ⟨g2, hg20, hg2d, hg2y⟩ := claimP_eq9_rootmod g1 d hg10 hd1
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
      rw [claimP_eq9_coeff_top P (by omega) y] at hdv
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
    have h4 : 1 / (4 * (d : ℝ)) ≤ 1 / 12 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    nlinarith
  calc (Qn : ℝ) * E ≤ X ^ ρ * E := by gcongr
    _ = 2 * L0 * (X ^ ρ * X ^ (-((a - ρ) / d))) * K := by rw [hE]; ring
    _ ≤ 2 * L0 * X ^ (-(a / (2 * d))) * K := by gcongr
    _ = _ := by push_cast; ring

/-- values `y^d` in one residue class modulo `g'`, `y < M`: at most `M^d/g' + 1` of them. -/
theorem claimP_eq9_fiberB (d g' M : ℕ) (hd : 1 ≤ d) (hg' : 0 < g') (S : Finset ℕ)
    (hS : ∀ y ∈ S, y < M) (hc : ∀ y ∈ S, ∀ z ∈ S, (g' : ℤ) ∣ (y : ℤ) ^ d - (z : ℤ) ^ d) :
    S.card ≤ M ^ d / g' + 1 := by
  have hinj : Set.InjOn (fun y : ℕ => y ^ d / g') S := by
    intro y hy z hz hyz
    simp only at hyz
    have hmod : z ^ d ≡ y ^ d [MOD g'] := (Nat.modEq_iff_dvd).2 (by push_cast; exact hc y hy z hz)
    have he : y ^ d = z ^ d := by
      rw [← Nat.div_add_mod (y ^ d) g', ← Nat.div_add_mod (z ^ d) g', hyz]
      unfold Nat.ModEq at hmod
      rw [hmod]
    exact Nat.pow_left_injective (by omega) he
  have hmaps : ∀ y ∈ S, y ^ d / g' ∈ Finset.range (M ^ d / g' + 1) := by
    intro y hy
    rw [Finset.mem_range]
    have := Nat.pow_le_pow_left (hS y hy).le d
    exact Nat.lt_succ_of_le (Nat.div_le_div_right this)
  calc S.card ≤ (Finset.range (M ^ d / g' + 1)).card :=
        Finset.card_le_card_of_injOn _ (fun y hy => hmaps y hy) hinj
    _ = _ := Finset.card_range _

/-- reduce `A'/g` to lowest terms `a/g'`, with `g ≤ g'·|A'|`. -/
theorem claimP_eq9_red (g : ℕ) (hg : 0 < g) (A' : ℤ) (hA' : A' ≠ 0) :
    ∃ (g' : ℕ) (a : ℤ), 0 < g' ∧ (A' : ℝ) / g = (a : ℝ) / g' ∧ IsCoprime (g' : ℤ) a ∧
      (g : ℝ) ≤ g' * |(A' : ℝ)| := by
  set c : ℕ := Int.gcd (g : ℤ) A' with hc
  have hc0 : 0 < c := Int.gcd_pos_of_ne_zero_right _ hA'
  have hcg : (c : ℤ) ∣ (g : ℤ) := Int.gcd_dvd_left _ _
  have hcA : (c : ℤ) ∣ A' := Int.gcd_dvd_right _ _
  obtain ⟨g1, hg1⟩ := hcg
  obtain ⟨a, ha⟩ := hcA
  have hcz : (0 : ℤ) < c := by exact_mod_cast hc0
  have hgz : (0 : ℤ) < g := by exact_mod_cast hg
  have hg1pos : 0 < g1 := by
    by_contra hneg; push_neg at hneg
    have : (c : ℤ) * g1 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hcz.le hneg
    linarith
  have hcop : IsCoprime ((g : ℤ) / c) (A' / c) := Int.isCoprime_iff_gcd_eq_one.2 (Int.gcd_div_gcd_div_gcd hc0)
  have e1 : (g : ℤ) / c = g1 := by rw [hg1]; exact Int.mul_ediv_cancel_left _ hcz.ne'
  have e2 : A' / c = a := by rw [ha]; exact Int.mul_ediv_cancel_left _ hcz.ne'
  rw [e1, e2] at hcop
  have hg1n : ((g1.toNat : ℕ) : ℤ) = g1 := Int.toNat_of_nonneg hg1pos.le
  refine ⟨g1.toNat, a, by omega, ?_, by rw [hg1n]; exact hcop, ?_⟩
  · have hgR : (g : ℝ) = (c : ℝ) * ((g1.toNat : ℕ) : ℝ) := by
      have : ((g : ℤ) : ℝ) = ((c : ℤ) : ℝ) * ((g1 : ℤ) : ℝ) := by rw [hg1]; push_cast; ring
      rw [← hg1n] at this; exact_mod_cast this
    have hAR : (A' : ℝ) = (c : ℝ) * (a : ℝ) := by rw [ha]; push_cast; ring
    have hcR : (0 : ℝ) < c := by exact_mod_cast hc0
    rw [hgR, hAR, mul_div_mul_left _ _ hcR.ne']
  · have hcle : (c : ℝ) ≤ |(A' : ℝ)| := by
      have h1 : c ≤ A'.natAbs := Nat.le_of_dvd (Int.natAbs_pos.2 hA') (by
        have := Int.natAbs_dvd_natAbs.2 (show (c : ℤ) ∣ A' from ⟨a, ha⟩)
        simpa using this)
      have h2 : ((A'.natAbs : ℕ) : ℝ) = |(A' : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
      rw [← h2]; exact_mod_cast h1
    have hgR : (g : ℝ) = (c : ℝ) * ((g1.toNat : ℕ) : ℝ) := by
      have : ((g : ℤ) : ℝ) = ((c : ℤ) : ℝ) * ((g1 : ℤ) : ℝ) := by rw [hg1]; push_cast; ring
      rw [← hg1n] at this; exact_mod_cast this
    rw [hgR, mul_comm]
    gcongr


set_option maxHeartbeats 1000000 in
/-- one fibre: `y ∈ [K, 2K)` with `g ∣ A + A' y^d`, where `g ≥ |A'| X^a`, has density
`≤ 28 X^{-θ}` (`poly_arc_count` in `y` when `g/(g,A') ≤ (2K)^d X^{-σ}`, else the values `y^d`
lie in one residue class modulo a large `g/(g,A')`). -/
theorem claimP_eq9_fiber (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 2 ≤ d) (u : ℝ) (hu : 0 < u)
    (a : ℝ) (ha : 0 < a) :
    ∃ θ : ℝ, 0 < θ ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b u ν K → ∀ (A A' : ℤ) (g : ℕ), 0 < g →
      A' ≠ 0 → |(A' : ℝ)| * ((b : ℝ) ^ ν) ^ a ≤ g →
      (((Finset.Ico K (2 * K)).filter (fun y : ℕ => (g : ℤ) ∣ A + A' * (y : ℤ) ^ d)).card : ℝ)
        ≤ 28 * ((b : ℝ) ^ ν) ^ (-θ) * K := by
  obtain ⟨C0, K0, hC0, hK0, hPAC⟩ := H4.poly_arc_count d (by omega)
  set σ : ℝ := min u a / 2 with hσdef
  have hσ : 0 < σ := by positivity
  have hσu : σ ≤ u / 2 := by have := min_le_left u a; rw [hσdef]; linarith
  have hσa : σ ≤ a / 2 := by have := min_le_right u a; rw [hσdef]; linarith
  set τ : ℝ := σ / (4 * (K0 + d + 1)) with hτdef
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hτ : 0 < τ := by positivity
  have hτK : τ * (K0 + d + 1) = σ / 4 := by rw [hτdef]; field_simp
  have hτσ : τ ≤ σ / 4 := by nlinarith
  refine ⟨τ / 2, by positivity, ?_⟩
  obtain ⟨n1, H1⟩ := claim_eq9_tend b hb τ hτ 2
  obtain ⟨n2, H2⟩ := claim_eq9_tend b hb (σ / 2) (by positivity) C0
  refine ⟨max n1 n2, fun ν hν K hK A A' g hg hA' hgA => ?_⟩
  set X : ℝ := (b : ℝ) ^ ν with hXdef
  have hX00 : 0 ≤ X := by positivity
  have hXT : 2 ≤ X ^ τ := H1 ν (le_trans (le_max_left _ _) hν)
  have hX1 : 1 < X := by
    by_contra hc
    push_neg at hc
    have := Real.rpow_le_one hX00 hc hτ.le
    linarith
  have hX0 : 0 < X := by linarith
  have hC0X : C0 ≤ X ^ (σ / 2) := H2 ν (le_trans (le_max_right _ _) hν)
  have hrp : ∀ e1 e2 : ℝ, e1 ≤ e2 → X ^ e1 ≤ X ^ e2 := fun e1 e2 he =>
    Real.rpow_le_rpow_of_exponent_le hX1.le he
  have hrlt : ∀ e1 e2 : ℝ, e1 < e2 → X ^ e1 < X ^ e2 := fun e1 e2 he =>
    Real.rpow_lt_rpow_of_exponent_lt hX1 he
  have hKX : X ^ u ≤ K := hK.1
  have hK1 : 1 ≤ K := Kok_one_le hb hu hK
  have hKR : (1 : ℝ) ≤ K := by exact_mod_cast hK1
  obtain ⟨g', a', hg'0, hratio, hcop, hgle⟩ := claimP_eq9_red g hg A' hA'
  have hg'R : (0 : ℝ) < g' := by exact_mod_cast hg'0
  have hA'1 : (1 : ℝ) ≤ |(A' : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hA'
  have hg'X : X ^ a ≤ g' := by
    have h1 : |(A' : ℝ)| * X ^ a ≤ |(A' : ℝ)| * g' := by nlinarith
    exact le_of_mul_le_mul_left h1 (by linarith)
  set S := (Finset.Ico K (2 * K)).filter (fun y : ℕ => (g : ℤ) ∣ A + A' * (y : ℤ) ^ d) with hS
  set N : ℕ := 2 * K with hNdef
  have hNR : (N : ℝ) = 2 * K := by rw [hNdef]; push_cast; ring
  have hgR0 : (0 : ℝ) < g := by exact_mod_cast hg
  have hXθ : 0 < X ^ (-(τ / 2)) := by positivity
  by_cases hcase : (g' : ℝ) * X ^ σ ≤ (N : ℝ) ^ d
  · -- `poly_arc_count` in `y ∈ [0, N)`
    set T : ℝ := X ^ τ with hT
    set Hn : ℕ := ⌊X ^ τ⌋₊ with hHn
    have hH1 : 1 ≤ Hn := Nat.le_floor (by push_cast; linarith)
    have hHle : (Hn : ℝ) ≤ X ^ τ := Nat.floor_le (by positivity)
    have hHlt : X ^ τ < Hn + 1 := Nat.lt_floor_add_one _
    have hTK : T ^ K0 = X ^ (τ * K0) := by rw [hT, ← Real.rpow_mul hX0.le]
    have hHd : (Hn : ℝ) ^ d ≤ X ^ (τ * d) := by
      calc (Hn : ℝ) ^ d ≤ (X ^ τ) ^ d := pow_le_pow_left₀ (Nat.cast_nonneg _) hHle d
        _ = X ^ (τ * d) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hX0.le]
    -- `C0 T^K0 H^d ≤ X^{3σ/4}` and `C0 T^K0 H ≤ X^{3σ/4}`
    have hbig : C0 * T ^ K0 * (Hn : ℝ) ^ d ≤ X ^ (3 * σ / 4) := by
      rw [hTK]
      calc C0 * X ^ (τ * K0) * (Hn : ℝ) ^ d ≤ X ^ (σ / 2) * X ^ (τ * K0) * X ^ (τ * d) := by
            gcongr
        _ = X ^ (σ / 2 + τ * K0 + τ * d) := by rw [Real.rpow_add hX0, Real.rpow_add hX0]
        _ ≤ X ^ (3 * σ / 4) := hrp _ _ (by nlinarith)
    have hHH : (Hn : ℝ) ≤ (Hn : ℝ) ^ d := by
      have : (1 : ℝ) ≤ Hn := by exact_mod_cast hH1
      calc (Hn : ℝ) = (Hn : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (Hn : ℝ) ^ d := pow_le_pow_right₀ this (by omega)
    have hsmall : C0 * T ^ K0 * (Hn : ℝ) ≤ X ^ (3 * σ / 4) := by
      refine le_trans ?_ hbig
      gcongr
    have hcond1 : C0 * T ^ K0 ≤ N := by
      have h1 : C0 * T ^ K0 ≤ C0 * T ^ K0 * (Hn : ℝ) := by
        have : (1 : ℝ) ≤ Hn := by exact_mod_cast hH1
        have : 0 ≤ C0 * T ^ K0 := by positivity
        nlinarith
      have h2 : X ^ (3 * σ / 4) ≤ X ^ u := hrp _ _ (by nlinarith)
      rw [hNR]; linarith
    set c : ℕ → ℝ := fun i => if i = d then (A' : ℝ) / g else 0 with hc
    set α : ℝ := -((A : ℝ) / g) with hα
    have hdio : ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ C0 * T ^ K0 * Hn →
        C0 * T ^ K0 * Hn ^ d / (N : ℝ) ^ d < dist1 (q * c d) := by
      intro q hq1 hq
      have hcd : c d = (a' : ℝ) / g' := by simp only [hc, if_pos rfl]; exact hratio
      have hqg : (q : ℝ) < g' :=
        lt_of_le_of_lt (hq.trans hsmall) (lt_of_lt_of_le (hrlt _ _ (by linarith)) hg'X)
      have hnd : ¬ ((g' : ℤ) ∣ (q : ℤ) * a') := by
        intro hdv
        have h1 : (g' : ℤ) ∣ (q : ℤ) := hcop.dvd_of_dvd_mul_right hdv
        have h2 : g' ∣ q := by exact_mod_cast h1
        have h3 : g' ≤ q := Nat.le_of_dvd (by omega) h2
        have : (g' : ℝ) ≤ q := by exact_mod_cast h3
        linarith
      have hd1 := claimP_eq9_dist1_ndvd ((q : ℤ) * a') g' (by exact_mod_cast hg'0) hnd
      have heq : (q : ℝ) * c d = (((q : ℤ) * a' : ℤ) : ℝ) / ((g' : ℤ) : ℝ) := by
        rw [hcd]; push_cast; ring
      rw [heq]
      refine lt_of_lt_of_le ?_ hd1
      have hNd : (0 : ℝ) < (N : ℝ) ^ d := by
        have : (0 : ℝ) < N := by rw [hNR]; linarith
        positivity
      rw [div_lt_iff₀ hNd]
      push_cast
      rw [div_mul_eq_mul_div, one_mul, lt_div_iff₀ hg'R]
      calc C0 * T ^ K0 * (Hn : ℝ) ^ d * g' ≤ X ^ (3 * σ / 4) * g' := by gcongr
        _ < X ^ σ * g' := by gcongr; exact hrlt _ _ (by linarith)
        _ ≤ (N : ℝ) ^ d := by linarith
    have hcount := hPAC N Hn T 0 α c hXT hcond1 hH1 le_rfl hdio
    have hsub : S ⊆ (Finset.range N).filter (fun t : ℕ =>
        dist1 (∑ i ∈ Finset.range (d + 1), c i * (t : ℝ) ^ i - α) ≤ 0) := by
      intro y hy
      simp only [hS, Finset.mem_filter, Finset.mem_Ico] at hy
      obtain ⟨⟨hy1, hy2⟩, m, hm⟩ := hy
      simp only [Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, ?_⟩
      have hsum : ∑ i ∈ Finset.range (d + 1), c i * (y : ℝ) ^ i = (A' : ℝ) / g * (y : ℝ) ^ d := by
        simp only [hc, ite_mul, zero_mul]
        rw [Finset.sum_ite_eq' (Finset.range (d + 1)) d, if_pos (Finset.mem_range.2 (by omega))]
      have hval : ∑ i ∈ Finset.range (d + 1), c i * (y : ℝ) ^ i - α = ((m : ℤ) : ℝ) := by
        rw [hsum, hα]
        have : ((A + A' * (y : ℤ) ^ d : ℤ) : ℝ) = ((g * m : ℤ) : ℝ) := by rw [hm]
        push_cast at this
        field_simp
        linarith
      rw [hval]
      unfold dist1
      simp
    have hc1 := Finset.card_le_card hsub
    have hc1R : (S.card : ℝ) ≤ _ := (Nat.cast_le (α := ℝ)).2 hc1
    have hNpos : (0 : ℝ) < N := by rw [hNR]; linarith
    have hHinv : 8 / ((Hn : ℝ) + 1) ≤ 8 * X ^ (-(τ / 2)) := by
      have e1 : 8 / ((Hn : ℝ) + 1) ≤ 8 / X ^ τ :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) hHlt.le
      have e2 : 8 / X ^ τ = 8 * X ^ (-τ) := by rw [Real.rpow_neg hX0.le]; ring
      have e3 : X ^ (-τ) ≤ X ^ (-(τ / 2)) := hrp _ _ (by linarith)
      linarith
    have hlog : 2 * (1 + Real.log Hn) / T ≤ 6 * X ^ (-(τ / 2)) := by
      have hl := Real.log_le_rpow_div (Nat.cast_nonneg Hn) (by norm_num : (0 : ℝ) < 1 / 2)
      have hs : (Hn : ℝ) ^ (1 / 2 : ℝ) ≤ X ^ (τ / 2) := by
        calc (Hn : ℝ) ^ (1 / 2 : ℝ) ≤ (X ^ τ) ^ (1 / 2 : ℝ) :=
              Real.rpow_le_rpow (Nat.cast_nonneg _) hHle (by norm_num)
          _ = X ^ (τ / 2) := by rw [← Real.rpow_mul hX0.le]; ring_nf
      have hTpos : 0 < T := by positivity
      have hsplit : T = X ^ (τ / 2) * X ^ (τ / 2) := by rw [hT, ← Real.rpow_add hX0]; ring_nf
      have e4 : X ^ (-(τ / 2)) * X ^ (τ / 2) = 1 := by
        rw [← Real.rpow_add hX0]; simp
      rw [div_le_iff₀ hTpos, hsplit]
      have : 2 * (1 + Real.log Hn) ≤ 6 * X ^ (τ / 2) := by
        have h1 : 1 ≤ X ^ (τ / 2) := Real.one_le_rpow hX1.le (by positivity)
        have : Real.log Hn ≤ 2 * X ^ (τ / 2) := by
          calc Real.log Hn ≤ (Hn : ℝ) ^ (1 / 2 : ℝ) / (1 / 2) := hl
            _ ≤ X ^ (τ / 2) / (1 / 2) := by gcongr
            _ = 2 * X ^ (τ / 2) := by ring
        linarith
      calc 2 * (1 + Real.log Hn) ≤ 6 * X ^ (τ / 2) := this
        _ = 6 * (X ^ (-(τ / 2)) * X ^ (τ / 2)) * X ^ (τ / 2) := by rw [e4]; ring
        _ = 6 * X ^ (-(τ / 2)) * (X ^ (τ / 2) * X ^ (τ / 2)) := by ring
    calc (S.card : ℝ) ≤ _ := hc1R
      _ ≤ 2 * 0 * N + 8 * N / (Hn + 1) + 2 * N * (1 + Real.log Hn) / T := hcount
      _ = (8 / ((Hn : ℝ) + 1) + 2 * (1 + Real.log Hn) / T) * N := by field_simp; ring
      _ ≤ (8 * X ^ (-(τ / 2)) + 6 * X ^ (-(τ / 2))) * N :=
          mul_le_mul_of_nonneg_right (add_le_add hHinv hlog) hNpos.le
      _ = 28 * X ^ (-(τ / 2)) * K := by rw [hNR]; ring
  · -- the values `y^d` lie in one class modulo `g' > N^d X^{-σ}`
    push_neg at hcase
    have hcong : ∀ y ∈ S, ∀ z ∈ S, (g' : ℤ) ∣ (y : ℤ) ^ d - (z : ℤ) ^ d := by
      intro y hy z hz
      simp only [hS, Finset.mem_filter] at hy hz
      obtain ⟨m1, hm1⟩ := hy.2
      obtain ⟨m2, hm2⟩ := hz.2
      have e : A' * ((y : ℤ) ^ d - (z : ℤ) ^ d) = g * (m1 - m2) := by linear_combination hm1 - hm2
      have eR : (a' : ℝ) * (((y : ℤ) ^ d - (z : ℤ) ^ d : ℤ) : ℝ) = g' * (((m1 - m2) : ℤ) : ℝ) := by
        have h1 : ((A' * ((y : ℤ) ^ d - (z : ℤ) ^ d) : ℤ) : ℝ) = ((g * (m1 - m2) : ℤ) : ℝ) := by
          rw [e]
        push_cast at h1 ⊢
        have h2 : (A' : ℝ) = (a' : ℝ) / g' * g := by
          rw [← hratio]; field_simp
        rw [h2] at h1
        field_simp at h1
        nlinarith [h1]
      have eZ : a' * ((y : ℤ) ^ d - (z : ℤ) ^ d) = (g' : ℤ) * (m1 - m2) := by exact_mod_cast eR
      exact hcop.dvd_of_dvd_mul_left ⟨m1 - m2, eZ⟩
    have hlt : ∀ y ∈ S, y < N := by
      intro y hy; simp only [hS, Finset.mem_filter, Finset.mem_Ico] at hy; omega
    have hB := claimP_eq9_fiberB d g' N (by omega) hg'0 S hlt hcong
    have hBR : (S.card : ℝ) ≤ (N : ℝ) ^ d / g' + 1 := by
      have h1 : (S.card : ℝ) ≤ ((N ^ d / g' : ℕ) : ℝ) + 1 := by exact_mod_cast hB
      have h2 : ((N ^ d / g' : ℕ) : ℝ) ≤ (N : ℝ) ^ d / g' := by
        rw [le_div_iff₀ hg'R]; exact_mod_cast Nat.div_mul_le_self _ _
      linarith
    have h3 : (N : ℝ) ^ d / g' < X ^ σ := by rw [div_lt_iff₀ hg'R]; linarith
    have h4 : (1 : ℝ) ≤ X ^ σ := Real.one_le_rpow hX1.le hσ.le
    have h5 : X ^ σ ≤ X ^ (-(τ / 2)) * K := by
      have : X ^ σ = X ^ (-(τ / 2)) * X ^ (σ + τ / 2) := by rw [← Real.rpow_add hX0]; ring_nf
      rw [this]
      gcongr
      exact (hrp _ _ (by linarith)).trans hKX
    calc (S.card : ℝ) ≤ (N : ℝ) ^ d / g' + 1 := hBR
      _ ≤ 2 * X ^ σ := by linarith
      _ ≤ 2 * (X ^ (-(τ / 2)) * K) := by linarith
      _ ≤ 28 * X ^ (-(τ / 2)) * K := by nlinarith

/-- bad pairs when both multipliers are nonzero (only the mixed test of label 2 at corner 0
needs it): for fixed `q ≤ X^ρ` and `k₁`, `b^w | q·d·lead·(k k₁^d + k' k₂^d)` is
`g ∣ A + A' k₂^d` with `g ≥ |A'| X^{a/2}`, counted by `claimP_eq9_fiber` (the diagonal
`k₁ = k₂` when `k = -k'` is inside the fibre bound since `K ≥ X^u`). -/
theorem claimP_eq9_badpairs_both (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : 3 ≤ P.natDegree) (u : ℝ)
    (hu : 0 < u) (θY : ℝ) (hθY : 0 < θY) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ θ : ℝ, 0 < θ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
      ∀ K, Kok b u ν K → ∀ Y : ℝ, ((b : ℝ) ^ ν) ^ θY ≤ Y → ∀ (k k' : ℤ) (w : ℕ),
        k ≠ 0 → k' ≠ 0 → (|(k : ℝ)| + |(k' : ℝ)|) * Y ^ (0.008 : ℝ) ≤ (b : ℝ) ^ w →
        ((((Finset.Ico K (2 * K)) ×ˢ (Finset.Ico K (2 * K))).filter (fun p : ℕ × ℕ =>
          ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ ((b : ℝ) ^ ν) ^ ρ ∧
            (b : ℤ) ^ w ∣ (q : ℤ) * claimP_eq9_topA P k k' p.1 p.2)).card : ℝ)
          ≤ C * ((b : ℝ) ^ ν) ^ (-θ) * (K : ℝ) ^ 2 := by
  set d := P.natDegree with hdd
  have hlead0 : P.leadingCoeff ≠ 0 := by
    intro h; rw [Polynomial.leadingCoeff_eq_zero] at h
    have : P.natDegree = 0 := by rw [h, Polynomial.natDegree_zero]
    omega
  set L0 : ℕ := P.leadingCoeff.natAbs * d with hL0
  set a0 : ℝ := 0.008 * θY with ha0
  have ha00 : 0 < a0 := by positivity
  obtain ⟨θf, hθf, νf, Hf⟩ := claimP_eq9_fiber b hb d (by omega) u hu (a0 / 2) (by positivity)
  obtain ⟨nL, HL⟩ := claim_eq9_tend b hb (a0 / 4) (by positivity) (L0 : ℝ)
  set ρ : ℝ := min (a0 / 4) (θf / 2) with hρ
  have hρ0 : 0 < ρ := lt_min (by positivity) (by positivity)
  refine ⟨ρ, hρ0, θf / 2, by positivity, 28, by norm_num, max νf nL,
    fun ν hν K hK Y hY k k' w hk hk' hkw => ?_⟩
  set X : ℝ := (b : ℝ) ^ ν with hX
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
  have hX1 : 1 ≤ X := one_le_pow₀ hb1
  have hX0 : 0 < X := by linarith
  have hK1 : 1 ≤ K := Kok_one_le hb hu hK
  have hKR : (1 : ℝ) ≤ K := by exact_mod_cast hK1
  have hrp : ∀ e1 e2 : ℝ, e1 ≤ e2 → X ^ e1 ≤ X ^ e2 := fun e1 e2 he =>
    Real.rpow_le_rpow_of_exponent_le hX1 he
  have hYa : X ^ a0 ≤ Y ^ (0.008 : ℝ) := by
    calc X ^ a0 = (X ^ θY) ^ (0.008 : ℝ) := by rw [← Real.rpow_mul hX0.le, ha0]; ring_nf
      _ ≤ Y ^ (0.008 : ℝ) := Real.rpow_le_rpow (by positivity) hY (by norm_num)
  have hkg : |(k' : ℝ)| * X ^ a0 ≤ (b : ℝ) ^ w := by
    refine le_trans ?_ hkw
    have hY0 : 0 ≤ Y := le_trans (by positivity) hY
    have hYc : 0 ≤ Y ^ (0.008 : ℝ) := Real.rpow_nonneg hY0 _
    calc |(k' : ℝ)| * X ^ a0 ≤ |(k' : ℝ)| * Y ^ (0.008 : ℝ) :=
          mul_le_mul_of_nonneg_left hYa (abs_nonneg _)
      _ ≤ (|(k : ℝ)| + |(k' : ℝ)|) * Y ^ (0.008 : ℝ) := by
          have := abs_nonneg (k : ℝ); nlinarith
  have hLX : (L0 : ℝ) ≤ X ^ (a0 / 4) := HL ν (le_trans (le_max_right _ _) hν)
  set Qn : ℕ := ⌊X ^ ρ⌋₊ with hQn
  have hQn : (Qn : ℝ) ≤ X ^ ρ := Nat.floor_le (by positivity)
  set I := Finset.Ico K (2 * K) with hI
  have hIc : I.card = K := by rw [hI, Nat.card_Ico]; omega
  set g : ℕ := b ^ w with hg
  have hg0 : 0 < g := by rw [hg]; positivity
  have hgZ : ((g : ℕ) : ℤ) = (b : ℤ) ^ w := by rw [hg]; push_cast; rfl
  have hgR : ((g : ℕ) : ℝ) = (b : ℝ) ^ w := by rw [hg]; push_cast; rfl
  -- fibres
  have hper : ∀ q ∈ Finset.Icc 1 Qn, ((((I ×ˢ I).filter (fun p : ℕ × ℕ =>
      (b : ℤ) ^ w ∣ (q : ℤ) * claimP_eq9_topA P k k' p.1 p.2)).card : ℕ) : ℝ) ≤
      (K : ℝ) * (28 * X ^ (-θf) * K) := by
    intro q hq
    have hq1 : 1 ≤ q := (Finset.mem_Icc.1 hq).1
    have hqX : (q : ℝ) ≤ X ^ ρ := le_trans (by exact_mod_cast (Finset.mem_Icc.1 hq).2) hQn
    rw [Finset.card_filter, Finset.sum_product]
    simp only [← Finset.card_filter]
    push_cast
    have hcardI : (K : ℝ) * (28 * X ^ (-θf) * K) = ∑ _k1 ∈ I, (28 * X ^ (-θf) * K) := by
      rw [Finset.sum_const, hIc, nsmul_eq_mul]
    rw [hcardI]
    refine Finset.sum_le_sum fun k1 _ => ?_
    set A : ℤ := (q : ℤ) * k * (P.leadingCoeff * (d : ℤ) * (k1 : ℤ) ^ d) with hA
    set A' : ℤ := (q : ℤ) * k' * (P.leadingCoeff * (d : ℤ)) with hA'
    have hA'0 : A' ≠ 0 := by
      rw [hA']
      have : (d : ℤ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
      have : (q : ℤ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
      positivity
    have hA'abs : |(A' : ℝ)| = q * |(k' : ℝ)| * L0 := by
      rw [hA', hL0]; push_cast
      simp only [abs_mul, Nat.abs_cast, Nat.cast_natAbs, Int.cast_abs]
    have hAg : |(A' : ℝ)| * X ^ (a0 / 2) ≤ g := by
      rw [hA'abs, hgR]
      refine le_trans ?_ hkg
      have e : X ^ a0 = X ^ (a0 / 4) * X ^ (a0 / 4) * X ^ (a0 / 2) := by
        rw [← Real.rpow_add hX0, ← Real.rpow_add hX0]; ring_nf
      rw [e]
      have hq' : (q : ℝ) ≤ X ^ (a0 / 4) := hqX.trans (hrp _ _ (min_le_left _ _))
      have : 0 ≤ |(k' : ℝ)| := abs_nonneg _
      have : 0 ≤ X ^ (a0 / 2) := by positivity
      calc (q : ℝ) * |(k' : ℝ)| * L0 * X ^ (a0 / 2) =
            |(k' : ℝ)| * ((q : ℝ) * L0) * X ^ (a0 / 2) := by ring
        _ ≤ |(k' : ℝ)| * (X ^ (a0 / 4) * X ^ (a0 / 4)) * X ^ (a0 / 2) := by gcongr
        _ = _ := by ring
    have hF := Hf ν (le_trans (le_max_left _ _) hν) K hK A A' g hg0 hA'0 hAg
    have hset : I.filter (fun k2 => (b : ℤ) ^ w ∣ (q : ℤ) * claimP_eq9_topA P k k' (k1, k2).1 (k1, k2).2)
        = I.filter (fun y : ℕ => (g : ℤ) ∣ A + A' * (y : ℤ) ^ d) := by
      refine Finset.filter_congr fun y _ => ?_
      rw [hgZ]
      have e : (q : ℤ) * claimP_eq9_topA P k k' (k1, y).1 (k1, y).2 = A + A' * (y : ℤ) ^ d := by
        simp only [claimP_eq9_topA]
        rw [claimP_eq9_coeff_top P (by omega) k1, claimP_eq9_coeff_top P (by omega) y, hA, hA']
        ring
      rw [e]
    rw [hset]
    exact hF
  -- union over `q`
  have hsubU : (I ×ˢ I).filter (fun p : ℕ × ℕ =>
      ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ X ^ ρ ∧
        (b : ℤ) ^ w ∣ (q : ℤ) * claimP_eq9_topA P k k' p.1 p.2) ⊆
      (Finset.Icc 1 Qn).biUnion (fun q => (I ×ˢ I).filter (fun p : ℕ × ℕ =>
        (b : ℤ) ^ w ∣ (q : ℤ) * claimP_eq9_topA P k k' p.1 p.2)) := by
    intro p hp
    simp only [Finset.mem_filter] at hp
    obtain ⟨hp, q, hq1, hqX, hdv⟩ := hp
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨q, ⟨hq1, Nat.le_floor hqX⟩, hp, hdv⟩
  have hU := (Finset.card_le_card hsubU).trans Finset.card_biUnion_le
  have hUR := (Nat.cast_le (α := ℝ)).2 hU
  push_cast at hUR
  refine hUR.trans ?_
  refine (Finset.sum_le_sum hper).trans ?_
  rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
  simp only [add_tsub_cancel_right]
  have hexp : X ^ ρ * X ^ (-θf) ≤ X ^ (-(θf / 2)) := by
    rw [← Real.rpow_add hX0]
    exact hrp _ _ (by have := min_le_right (a0 / 4) (θf / 2); linarith)
  have hXθ : 0 ≤ X ^ (-θf) := by positivity
  calc (Qn : ℝ) * ((K : ℝ) * (28 * X ^ (-θf) * K)) ≤ X ^ ρ * ((K : ℝ) * (28 * X ^ (-θf) * K)) := by
        gcongr
    _ = 28 * (X ^ ρ * X ^ (-θf)) * (K : ℝ) ^ 2 := by ring
    _ ≤ 28 * X ^ (-(θf / 2)) * (K : ℝ) ^ 2 := by gcongr


/-- bad pairs are rare (single-label cases by `claimP_eq9_bad_single`; `k k' ≠ 0` by
`claimP_eq9_badpairs_both`). -/
theorem claimP_eq9_badpairs (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : 3 ≤ P.natDegree) (u : ℝ)
    (hu : 0 < u) (θY : ℝ) (hθY : 0 < θY) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ θ : ℝ, 0 < θ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
      ∀ K, Kok b u ν K → ∀ Y : ℝ, ((b : ℝ) ^ ν) ^ θY ≤ Y → ∀ (k k' : ℤ) (w : ℕ),
        (k ≠ 0 ∨ k' ≠ 0) → (|(k : ℝ)| + |(k' : ℝ)|) * Y ^ (0.008 : ℝ) ≤ (b : ℝ) ^ w →
        ((((Finset.Ico K (2 * K)) ×ˢ (Finset.Ico K (2 * K))).filter (fun p : ℕ × ℕ =>
          ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ ((b : ℝ) ^ ν) ^ ρ ∧
            (b : ℤ) ^ w ∣ (q : ℤ) * claimP_eq9_topA P k k' p.1 p.2)).card : ℝ)
          ≤ C * ((b : ℝ) ^ ν) ^ (-θ) * (K : ℝ) ^ 2 := by
  obtain ⟨ρ1, hρ1, θ1, hθ1, C1, hC1, H1⟩ := claimP_eq9_bad_single b hb P hd u hu θY hθY
  obtain ⟨ρ2, hρ2, θ2, hθ2, C2, hC2, ν2, H2⟩ := claimP_eq9_badpairs_both b hb P hd u hu θY hθY
  refine ⟨min ρ1 ρ2, lt_min hρ1 hρ2, min θ1 θ2, lt_min hθ1 hθ2, C1 + C2, by positivity, ν2,
    fun ν hν K hK Y hY k k' w hk hkw => ?_⟩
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
        (b : ℤ) ^ w ∣ (q : ℤ) * claimP_eq9_topA P k k' p.1 p.2) ⊆
        I ×ˢ (I.filter (fun y : ℕ => ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ X ^ ρ1 ∧
          (b : ℤ) ^ w ∣ (q : ℤ) * (k' * (derivative (Pk P y)).coeff (P.natDegree - 1)))) := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
      obtain ⟨⟨h1, h2⟩, q, hq1, hqX, hdv⟩ := hp
      refine ⟨h1, h2, q, hq1, (hρm q hqX).1, ?_⟩
      simpa [claimP_eq9_topA, hk0] using hdv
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
          (b : ℤ) ^ w ∣ (q : ℤ) * claimP_eq9_topA P k k' p.1 p.2) ⊆
          (I.filter (fun y : ℕ => ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ X ^ ρ1 ∧
            (b : ℤ) ^ w ∣ (q : ℤ) * (k * (derivative (Pk P y)).coeff (P.natDegree - 1)))) ×ˢ I := by
        intro p hp
        simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
        obtain ⟨⟨h1, h2⟩, q, hq1, hqX, hdv⟩ := hp
        refine ⟨⟨h1, q, hq1, (hρm q hqX).1, ?_⟩, h2⟩
        simpa [claimP_eq9_topA, hk0'] using hdv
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
    · have hS := H2 ν hν K hK Y hY k k' w hk0 hk0' hkw
      have hsub : (I ×ˢ I).filter (fun p : ℕ × ℕ => ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ X ^ min ρ1 ρ2 ∧
          (b : ℤ) ^ w ∣ (q : ℤ) * claimP_eq9_topA P k k' p.1 p.2) ⊆
          (I ×ˢ I).filter (fun p : ℕ × ℕ => ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ X ^ ρ2 ∧
          (b : ℤ) ^ w ∣ (q : ℤ) * claimP_eq9_topA P k k' p.1 p.2) := by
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
`claimP_eq9_badpairs`. -/
theorem claimP_eq9_count (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : 3 ≤ P.natDegree) (u : ℝ)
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
  obtain ⟨ρ, hρ, θb, hθb, Cb, hCb, νb, HB⟩ := claimP_eq9_badpairs b hb P hd u hu θY hθY
  obtain ⟨θg, hθg, νg, HG⟩ := claimP_eq9_count_good b hb P hd θY hθY ρ hρ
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
    (b : ℤ) ^ w ∣ (q : ℤ) * claimP_eq9_topA P k k' p.1 p.2 with hB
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
  have hbadc := HB ν hνb K hK Y hY k k' w hk hkw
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

/-- the distinguished slope of label `i` at a point `z`. -/
def claimP_eq9_a0 (pc : PCtx) (k1 k2 : ℕ) (i : Bool) (z : ℤ) : ℝ :=
  (((derivative (Pk pc.P (kOf k1 k2 i))).eval z : ℤ) : ℝ)

/-- base mass: `‖(k a_{1,0} + k' a_{2,0}) / b^w‖ < Y^{-1/4}` at `z_0`. -/
def claimP_eq9_bmass (pc : PCtx) (k k' : ℤ) (w : ℕ) : ℝ :=
  claimP_eq9_tmass pc (fun k1 k2 z => claimP_eq9_Yq pc ≤
    dist1 (((k : ℝ) * claimP_eq9_a0 pc k1 k2 false z + (k' : ℝ) * claimP_eq9_a0 pc k1 k2 true z)
      / (pc.b : ℝ) ^ w))

/-- the base estimate (from the transfer and the count). -/
theorem claimP_eq9_base (h_mass : claimP_mass) (h_stability : claimP_stability)
    (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : 3 ≤ P.natDegree) (hlead : 0 < P.leadingCoeff)
    (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ) (u : ℝ) (hu : 0 < u) :
    PRegime b P (fun pp => ForBandsP b P u pp (fun pcs => ∃ θ : ℝ, 0 < θ ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b u ν K → ∀ (k k' : ℤ) (w : ℕ), (k ≠ 0 ∨ k' ≠ 0) →
        w ≤ (pcs ν K).base.A →
        (|(k : ℝ)| + |(k' : ℝ)|) * ((pcs ν K).base.Y : ℝ) ^ (0.008 : ℝ) ≤ (b : ℝ) ^ w →
        claimP_eq9_bmass (pcs ν K) k k' w ≤ C * (pcs ν K).Xr ^ (-θ))) := by
  refine pregime_mono (pregime_and
    (claimP_eq9_transfer h_mass h_stability b hb P hd hlead γ hγ D u hu)
    (claim_L_growth_P b hb P hd u hu)) ?_
  rintro pp ⟨htr, hLg⟩ ν1 bands hbands
  obtain ⟨c, hc, C, hC, νt, Ht⟩ := htr ν1 bands hbands
  obtain ⟨θY, hθY, νL, HL⟩ := hLg ν1 bands hbands 1 one_pos
  obtain ⟨θ, hθ, Ck, hCk, νk, Hk⟩ := claimP_eq9_count b hb P hd u hu θY hθY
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
  have h1 := Ht ν hνt K hK (fun k1 k2 z => claimP_eq9_Yq pc ≤
    dist1 (((k : ℝ) * claimP_eq9_a0 pc k1 k2 false z + (k' : ℝ) * claimP_eq9_a0 pc k1 k2 true z)
      / (pc.b : ℝ) ^ w))
  have h2 := Hk ν hνk K hK (pc.base.Y : ℝ) hY k k' w hk hbw hkw
  have h2' : (∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox,
      (((Finset.range pc.xN).filter (fun x : ℕ => ¬ (claimP_eq9_Yq pc ≤
        dist1 (((k : ℝ) * claimP_eq9_a0 pc k1 k2 false x + (k' : ℝ) * claimP_eq9_a0 pc k1 k2 true x)
          / (pc.b : ℝ) ^ w)))).card : ℝ)) / ((pc.xN : ℝ) * (pc.K : ℝ) ^ 2)
      ≤ Ck * ((b : ℝ) ^ ν) ^ (-θ) := h2
  have hpow : ∀ e, min θ c ≤ e → ((b : ℝ) ^ ν) ^ (-e) ≤ ((b : ℝ) ^ ν) ^ (-min θ c) :=
    fun e he => Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have a1 := mul_le_mul_of_nonneg_left (hpow θ (min_le_left _ _)) hCk
  have a2 := mul_le_mul_of_nonneg_left (hpow c (min_le_right _ _)) hC
  have h1' : claimP_eq9_bmass pc k k' w ≤ _ := h1
  show claimP_eq9_bmass pc k k' w ≤ (Ck + C) * ((b : ℝ) ^ ν) ^ (-min θ c)
  have h1'' : claimP_eq9_bmass pc k k' w ≤ _ + C * ((b : ℝ) ^ ν) ^ (-c) := h1'
  nlinarith

/-! ### Distinguished-corner tests from the base estimate -/

theorem claimP_eq9_smass_anti (pc : PCtx) {N : ℕ} (s : PSched pc.H N)
    (Q1 Q2 : ℕ → ℕ → ℤ → ℕ → (Fin pc.H → ℕ) → (Fin N → ℕ) → (Fin N → ℕ) → Prop)
    (h : ∀ k1 k2 x M u t t', Q1 k1 k2 x M u t t' → Q2 k1 k2 x M u t t') :
    claimP_eq9_smass pc s Q2 ≤ claimP_eq9_smass pc s Q1 := by
  unfold claimP_eq9_smass
  refine sum_le_sum fun k1 _ => sum_le_sum fun k2 _ => sum_le_sum fun x _ =>
    sum_le_sum fun M _ => sum_le_sum fun u _ => sum_le_sum fun t _ => sum_le_sum fun t' _ => ?_
  have hw := pc.lawW_nonneg s (x : ℤ) M k1 k2 u t t'
  by_cases h1 : Q1 k1 k2 x M u t t'
  · rw [if_pos (h _ _ _ _ _ _ _ h1), if_pos h1]
  · rw [if_neg h1]; split_ifs <;> [exact hw; exact le_rfl]

theorem claimP_eq9_smass_true (pc : PCtx) {N : ℕ} (s : PSched pc.H N)
    (Q : ℕ → ℕ → ℤ → ℕ → (Fin pc.H → ℕ) → (Fin N → ℕ) → (Fin N → ℕ) → Prop)
    (h : ∀ k1 k2 x M u t t', Q k1 k2 x M u t t') : claimP_eq9_smass pc s Q ≤ 0 := by
  unfold claimP_eq9_smass
  refine le_of_eq ?_
  refine sum_eq_zero fun k1 _ => sum_eq_zero fun k2 _ => sum_eq_zero fun x _ =>
    sum_eq_zero fun M _ => sum_eq_zero fun u _ => sum_eq_zero fun t _ => sum_eq_zero fun t' _ => ?_
  split_ifs with hq
  · rfl
  · exact absurd (h _ _ _ _ _ _ _) hq

theorem claimP_eq9_drawsum (pc : PCtx) {N : ℕ} (s : PSched pc.H N) (hs : pc.SchedOKP s)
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
theorem claimP_eq9_drawfree (pc : PCtx) {N : ℕ} (s : PSched pc.H N) (hs : pc.SchedOKP s)
    (Q : ℕ → ℕ → ℤ → ℕ → (Fin pc.H → ℕ) → Prop) :
    claimP_eq9_smass pc s (fun k1 k2 x M u _ _ => Q k1 k2 x M u) ≤
      ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ pc.xret, ∑ M ∈ pc.base.Mset, ∑ u ∈ pc.base.ubox,
        if Q k1 k2 x M u then 0 else pc.jw x M k1 k2 * ∏ h : Fin pc.H, ((pc.base.R h : ℝ))⁻¹ := by
  unfold claimP_eq9_smass
  refine sum_le_sum fun k1 _ => sum_le_sum fun k2 _ => sum_le_sum fun x _ =>
    sum_le_sum fun M _ => sum_le_sum fun u _ => ?_
  by_cases hq : Q k1 k2 x M u
  · simp [hq]
  · simp only [hq, if_false]
    have hA0 : 0 ≤ pc.jw x M k1 k2 * ∏ h : Fin pc.H, ((pc.base.R h : ℝ))⁻¹ :=
      mul_nonneg (pc.jw_nonneg _ _ _ _)
        (Finset.prod_nonneg fun _ _ => inv_nonneg.2 (Nat.cast_nonneg _))
    calc ∑ t ∈ pc.tbox s, ∑ t' ∈ pc.tbox s, pc.lawW s x M k1 k2 u t t'
        = (pc.jw x M k1 k2 * ∏ h : Fin pc.H, ((pc.base.R h : ℝ))⁻¹) *
          ∑ t ∈ pc.tbox s, ∑ t' ∈ pc.tbox s, ∏ i,
            ((pc.lab (kOf k1 k2 (s.lab i))).dlaw (s.band i) M (s.hi i)
              (pc.base.cornerPos s.toSched x M u t t' i) (t i) *
            (pc.lab (kOf k1 k2 (s.lab i))).dlaw (s.band i) M (s.hi i)
              (pc.base.cornerPos s.toSched x M u t t' i) (t' i)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [Finset.mul_sum]
          rfl
      _ ≤ (pc.jw x M k1 k2 * ∏ h : Fin pc.H, ((pc.base.R h : ℝ))⁻¹) * 1 :=
          mul_le_mul_of_nonneg_left (claimP_eq9_drawsum pc s hs x M k1 k2 u) hA0
      _ = _ := mul_one _

theorem claimP_eq9_a_zero (pc : PCtx) {N : ℕ} (s : PSched pc.H N) (x : ℤ) (M k1 k2 : ℕ)
    (u : Fin pc.H → ℕ) (t t' : Fin N → ℕ) (i : Bool) :
    claimP_eq9_a pc s x M k1 k2 u t t' i (fun _ => false) =
      claimP_eq9_a0 pc k1 k2 i (x + ∑ h : Fin pc.H, pc.base.q h M * (u h : ℤ)) := by
  simp [claimP_eq9_a, claimP_eq9_a0, PCtx.zc, Ctx.zc] <;> rfl

/-- the base mass bounds the mass of any test implied by the arc test at `z_0`. -/
theorem claimP_eq9_to_base (pc : PCtx) {N : ℕ} (s : PSched pc.H N) (hs : pc.SchedOKP s)
    (Q : ℕ → ℕ → ℤ → ℕ → (Fin pc.H → ℕ) → (Fin N → ℕ) → (Fin N → ℕ) → Prop) (k k' : ℤ) (w : ℕ)
    (h : ∀ k1 k2 x M u t t', claimP_eq9_Yq pc ≤
      dist1 (((k : ℝ) * claimP_eq9_a0 pc k1 k2 false (x + ∑ h : Fin pc.H, pc.base.q h M * (u h : ℤ))
        + (k' : ℝ) * claimP_eq9_a0 pc k1 k2 true (x + ∑ h : Fin pc.H, pc.base.q h M * (u h : ℤ)))
        / (pc.b : ℝ) ^ w) → Q k1 k2 x M u t t') :
    claimP_eq9_smass pc s Q ≤ claimP_eq9_bmass pc k k' w :=
  (claimP_eq9_smass_anti pc s _ Q h).trans (claimP_eq9_drawfree pc s hs _)

/-- first test at the distinguished corner only. -/
def claimP_eq9_F1z : claimP_eq9_FT := fun pc _ℓ _N s _l n v i ω =>
  claimP_eq9_smass pc s (fun k1 k2 x M u t t' =>
    (ω ≠ fun _ => false) ∨ claimP_eq9_T1 pc s x M k1 k2 u t t' n v i ω)

/-- first test at a corner `ω ≠ 0` only. -/
def claimP_eq9_F1p : claimP_eq9_FT := fun pc _ℓ _N s _l n v i ω =>
  claimP_eq9_smass pc s (fun k1 k2 x M u t t' =>
    (ω = fun _ => false) ∨ claimP_eq9_T1 pc s x M k1 k2 u t t' n v i ω)

/-- at one scale: the four distinguished-corner tests from the base estimate. -/
theorem claimP_eq9_easy_ct (pc : PCtx) (hb : 2 ≤ pc.b) (hη' : pc.pr.η1 ≤ 1 / 1000)
    (hη : 0 < pc.pr.η1) (hχ : 0 < pc.pr.χ) (hχ1 : pc.pr.χ ≤ 1) (ℓ : ℝ) (hℓ : 0 < ℓ)
    (hℓ' : ℓ ≤ 1 / 100000) (hlexp : 1 ≤ pc.lexp ℓ) (hν : 100 ≤ pc.ν) {N : ℕ}
    (s : PSched pc.H N) (hs : pc.SchedOKP s) (l n : ℤ) (hl1 : 1 ≤ |l|)
    (hl2 : |l| ≤ (pc.L ℓ : ℤ) ^ 100) (hn1 : 1 ≤ |n|) (hn2 : |n| ≤ (pc.L ℓ : ℤ) ^ 100)
    (v : ℕ) (hv : v ∈ pc.base.endpts ℓ) (i : Bool) (ω : Fin N → Bool) (E : ℝ) (hE0 : 0 ≤ E)
    (hbase : ∀ (k k' : ℤ) (w : ℕ), (k ≠ 0 ∨ k' ≠ 0) → w ≤ pc.base.A →
      (|(k : ℝ)| + |(k' : ℝ)|) * (pc.base.Y : ℝ) ^ (0.008 : ℝ) ≤ (pc.b : ℝ) ^ w →
      claimP_eq9_bmass pc k k' w ≤ E) :
    claimP_eq9_F1z pc ℓ N s l n v i ω ≤ E ∧ claimP_eq9_F2 pc ℓ N s l n v i ω ≤ E ∧
      claimP_eq9_F3 pc ℓ N s l n v i ω ≤ E ∧ claimP_eq9_F4 pc ℓ N s l n v i ω ≤ E := by
  obtain ⟨hv0B, hBA, h3, h4⟩ := claim_eq9_num pc.base hb hη' hη hχ hχ1 ℓ hℓ hℓ' hlexp hν
  obtain ⟨hv0v, hvA⟩ := claim_eq9_mem_endpts pc.base ℓ (hv0B.trans hBA) v hv
  have hb0 : (0 : ℝ) < pc.b := by exact_mod_cast (by omega : 0 < pc.b)
  have hβ : (pc.b : ℝ) ≠ 0 := hb0.ne'
  have hb1 : (1 : ℝ) ≤ pc.b := by exact_mod_cast (by omega : 1 ≤ pc.b)
  have hl0 : l ≠ 0 := by rintro rfl; simp at hl1
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn1
  have hYp : (0 : ℝ) ≤ (pc.base.Y : ℝ) ^ (0.008 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hsingle : ∀ m : ℤ, |m| ≤ (pc.L ℓ : ℤ) ^ 100 → ∀ w, pc.base.v0 ℓ ≤ w →
      2 * ((|m| : ℝ) * (pc.base.Y : ℝ) ^ (0.008 : ℝ)) ≤ (pc.b : ℝ) ^ w := fun m hm w hw =>
    (h4 m hm).trans (pow_le_pow_right₀ hb1 hw)
  -- the combined multiplier for the mixed tests
  set w := max pc.base.B v with hw
  have e1 : (pc.b : ℝ) ^ w = (pc.b : ℝ) ^ pc.base.B * (pc.b : ℝ) ^ (w - pc.base.B) := by
    rw [← pow_add, Nat.add_sub_cancel' (le_max_left _ _)]
  have e2 : (pc.b : ℝ) ^ w = (pc.b : ℝ) ^ v * (pc.b : ℝ) ^ (w - v) := by
    rw [← pow_add, Nat.add_sub_cancel' (le_max_right _ _)]
  have hp1 : (0 : ℝ) < (pc.b : ℝ) ^ (w - pc.base.B) := by positivity
  have hp2 : (0 : ℝ) < (pc.b : ℝ) ^ (w - v) := by positivity
  set kl : ℤ := l * (pc.b : ℤ) ^ (w - pc.base.B) with hkl
  set kn : ℤ := n * (pc.b : ℤ) ^ (w - v) with hkn
  have hkl0 : kl ≠ 0 := mul_ne_zero hl0 (pow_ne_zero _ (by exact_mod_cast hβ))
  have hid : ∀ a a' : ℝ, ((kl : ℝ) * a + (kn : ℝ) * a') / (pc.b : ℝ) ^ w =
      l * a / (pc.b : ℝ) ^ pc.base.B + n * a' / (pc.b : ℝ) ^ v := by
    intro a a'
    have t1 : (l : ℝ) * (pc.b : ℝ) ^ (w - pc.base.B) * a / (pc.b : ℝ) ^ w
        = l * a / (pc.b : ℝ) ^ pc.base.B := by rw [e1]; field_simp
    have t2 : (n : ℝ) * (pc.b : ℝ) ^ (w - v) * a' / (pc.b : ℝ) ^ w
        = n * a' / (pc.b : ℝ) ^ v := by rw [e2]; field_simp
    rw [hkl, hkn]; push_cast
    rw [← t1, ← t2]; ring
  have habs : (|(kl : ℝ)| + |(kn : ℝ)|) * (pc.base.Y : ℝ) ^ (0.008 : ℝ) ≤ (pc.b : ℝ) ^ w := by
    have hlB := hsingle l hl2 pc.base.B hv0B
    have hnv := hsingle n hn2 v hv0v
    have ekl : |(kl : ℝ)| = |(l : ℝ)| * (pc.b : ℝ) ^ (w - pc.base.B) := by
      rw [hkl]; push_cast; rw [abs_mul, abs_of_pos hp1]
    have ekn : |(kn : ℝ)| = |(n : ℝ)| * (pc.b : ℝ) ^ (w - v) := by
      rw [hkn]; push_cast; rw [abs_mul, abs_of_pos hp2]
    have hlx : (0 : ℝ) ≤ |(l : ℝ)| * (pc.base.Y : ℝ) ^ (0.008 : ℝ) := by positivity
    have hnx : (0 : ℝ) ≤ |(n : ℝ)| * (pc.base.Y : ℝ) ^ (0.008 : ℝ) := by positivity
    have a1 : |(l : ℝ)| * (pc.base.Y : ℝ) ^ (0.008 : ℝ) * (pc.b : ℝ) ^ (w - pc.base.B)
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
      · refine (claimP_eq9_to_base pc s hs _ n 0 v fun k1 k2 x M u t t' h => Or.inr ?_).trans
          (hbase n 0 v (Or.inl hn0) hvA ?_)
        · unfold claimP_eq9_T1; rw [hω, claimP_eq9_a_zero]
          simpa [mul_div_assoc] using h
        · simp only [Int.cast_zero, abs_zero, add_zero]
          linarith
      · refine (claimP_eq9_to_base pc s hs _ 0 n v fun k1 k2 x M u t t' h => Or.inr ?_).trans
          (hbase 0 n v (Or.inr hn0) hvA ?_)
        · unfold claimP_eq9_T1; rw [hω, claimP_eq9_a_zero]
          simpa [mul_div_assoc] using h
        · simp only [Int.cast_zero, abs_zero, zero_add]
          linarith
    · exact (claimP_eq9_smass_true pc s _ fun _ _ _ _ _ _ _ => Or.inl hω).trans hE0
  · -- second test
    have hsplit : (pc.b : ℝ) ^ pc.base.B =
        (pc.b : ℝ) ^ pc.base.v0 ℓ * (pc.b : ℝ) ^ (pc.base.B - pc.base.v0 ℓ) := by
      rw [← pow_add, Nat.add_sub_cancel' hv0B]
    refine (claimP_eq9_to_base pc s hs _ l 0 (pc.base.B - pc.base.v0 ℓ)
      fun k1 k2 x M u t t' h => ?_).trans
      (hbase l 0 (pc.base.B - pc.base.v0 ℓ) (Or.inl hl0) (le_trans (Nat.sub_le _ _) hBA) ?_)
    · unfold claimP_eq9_T2
      rw [claimP_eq9_a_zero]
      simp only [Int.cast_zero, zero_mul, add_zero] at h
      convert h using 2
      rw [hsplit]; field_simp
    · have h : |(l : ℝ)| * (pc.base.Y : ℝ) ^ (0.008 : ℝ) * (pc.b : ℝ) ^ pc.base.v0 ℓ
          ≤ (pc.b : ℝ) ^ pc.base.B := h3 l hl2
      rw [hsplit] at h
      have hp : (0 : ℝ) < (pc.b : ℝ) ^ pc.base.v0 ℓ := by positivity
      simp only [Int.cast_zero, abs_zero, add_zero]
      nlinarith
  · -- mixed test, label 1 at corner 0
    by_cases hω : i = false ∧ ω = fun _ => false
    · obtain ⟨hi, hω⟩ := hω
      subst hi
      by_cases hz : (l : ℝ) / (pc.b : ℝ) ^ pc.base.B + n / (pc.b : ℝ) ^ v = 0
      · exact (claimP_eq9_smass_true pc s _ fun _ _ _ _ _ _ _ =>
          Or.inr (Or.inl ⟨⟨rfl, hω⟩, hz⟩)).trans hE0
      · have hk0 : kl + kn ≠ 0 := by
          intro h0
          apply hz
          have := hid 1 1
          have h0' : (kl : ℝ) + kn = 0 := by exact_mod_cast h0
          rw [show (kl : ℝ) * 1 + (kn : ℝ) * 1 = (kl : ℝ) + kn by ring, h0'] at this
          simp only [zero_div, mul_one] at this
          linarith
        refine (claimP_eq9_to_base pc s hs _ (kl + kn) 0 w
          fun k1 k2 x M u t t' h => Or.inr (Or.inr ?_)).trans
          (hbase (kl + kn) 0 w (Or.inl hk0) (max_le hBA hvA) ?_)
        · rw [claimP_eq9_a_zero, hω, claimP_eq9_a_zero, ← hid]
          simp only [Int.cast_zero, zero_mul, add_zero] at h
          convert h using 2
          push_cast; ring
        · simp only [Int.cast_zero, abs_zero, add_zero]
          have : |((kl + kn : ℤ) : ℝ)| ≤ |(kl : ℝ)| + |(kn : ℝ)| := by
            push_cast; exact abs_add_le _ _
          nlinarith
    · exact (claimP_eq9_smass_true pc s _ fun _ _ _ _ _ _ _ => Or.inl hω).trans hE0
  · -- mixed test, label 2 at corner 0 (no exclusion)
    by_cases hω : i = true ∧ ω = fun _ => false
    · obtain ⟨hi, hω⟩ := hω
      subst hi
      refine (claimP_eq9_to_base pc s hs _ kl kn w
        fun k1 k2 x M u t t' h => Or.inr (Or.inr ?_)).trans
        (hbase kl kn w (Or.inl hkl0) (max_le hBA hvA) habs)
      rw [claimP_eq9_a_zero, hω, claimP_eq9_a_zero, ← hid]
      exact h
    · exact (claimP_eq9_smass_true pc s _ fun _ _ _ _ _ _ _ => Or.inl hω).trans hE0

theorem claimP_eq9_basic2 (b : ℕ) (P : ℤ[X]) :
    PRegime b P (fun pp => 0 < pp.η1 ∧ pp.η1 ≤ 1 / 1000 ∧ 0 < pp.χ ∧ pp.χ ≤ 1) := by
  intro m E hE a0 c0 l' ha hc0 CP hCP
  exact ⟨0, fun k _ _ => ⟨1 / 1000, by norm_num, fun η1 h1 h2 =>
    ⟨1, one_pos, fun χ h3 h4 => ⟨h1, h2.le, h3, h4.le⟩⟩⟩⟩

theorem claimP_eq9_bnd_mono (b : ℕ) (u : ℝ) (pcs : ℕ → ℕ → PCtx) (F G : claimP_eq9_FT)
    (hFG : ∀ pc ℓ N s l n v i ω, F pc ℓ N s l n v i ω ≤ G pc ℓ N s l n v i ω)
    (hG : claimP_eq9_Bnd b u pcs G) : claimP_eq9_Bnd b u pcs F := by
  obtain ⟨θ, hθ, ℓ1, hℓ1, H⟩ := hG
  refine ⟨θ, hθ, ℓ1, hℓ1, fun ℓ hℓ hℓ' Nmax => ?_⟩
  obtain ⟨C, hC, ν0, K⟩ := H ℓ hℓ hℓ' Nmax
  exact ⟨C, hC, ν0, fun ν hν K' hK N hN s hs l n h1 h2 h3 h4 v hv i ω =>
    (hFG _ _ _ _ _ _ _ _ _).trans (K ν hν K' hK N hN s hs l n h1 h2 h3 h4 v hv i ω)⟩

/-- the four distinguished-corner tests (proved from the base estimate). -/
theorem claimP_eq9_easy (h_mass : claimP_mass) (h_stability : claimP_stability) :
    claimP_eq9_Est (fun pc ℓ N s l n v i ω => max (max (max (claimP_eq9_F1z pc ℓ N s l n v i ω)
      (claimP_eq9_F2 pc ℓ N s l n v i ω)) (claimP_eq9_F3 pc ℓ N s l n v i ω))
      (claimP_eq9_F4 pc ℓ N s l n v i ω)) := by
  intro b hb P hd hlead γ hγ D u hu
  refine pregime_mono (pregime_and (claimP_eq9_basic2 b P)
    (pregime_and (claimP_eq9_base h_mass h_stability b hb P hd hlead γ hγ D u hu)
      (claim_L_growth_P b hb P hd u hu))) ?_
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
  obtain ⟨e1, e2, e3, e4⟩ := claimP_eq9_easy_ct pc hb hη' hη hχ hχ1 ℓ hℓ hℓ'.le hlexp hν100 s hs
    l n hl1 hl2 hn1 hn2 v hv i ω _ hE0 (fun k k' w hk hw hkw => HB ν hνb K hK k k' w hk hw hkw)
  exact max_le (max_le (max_le e1 e2) e3) e4

/-! ### Single corners `ω ≠ 0`: undoing path shifts -/

/-- INT `claim_eq9_undo` at one `(x, M)`, with step-dependent draw laws `dl i` (normalized). -/
theorem claimP_eq9_undo_core (ct : Ctx) {N : ℕ} (s : Sched ct.H N) (hs : ct.SchedOK s)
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

theorem claimP_eq9_dlaw_sum (pc : PCtx) (kk : ℕ) (hb : Fin pc.base.H) (M p : ℕ) (c : ℤ) :
    ∑ t ∈ Finset.range (pc.base.G hb), (pc.lab kk).dlaw hb M p c t ≤ 1 := by
  have hdw0 : ∀ t, 0 ≤ (pc.lab kk).dwt hb M p c t :=
    fun t => Finset.prod_nonneg fun _ _ => le_max_left _ _
  show ∑ t ∈ Finset.range ((pc.lab kk).G hb), (pc.lab kk).dlaw hb M p c t ≤ 1
  unfold Ctx.dlaw
  rw [← Finset.sum_div]
  exact div_le_one_of_le₀ le_rfl (Finset.sum_nonneg fun _ _ => hdw0 _)

/-- INT `claim_eq9_undo` for the pair: for an event depending only on `(k₁, k₂)` and the
terminal corner `z_ω`, undo the path shifts (cost `∑ G_h/R_h`); draws of either label are
normalized. Proved from `claim_eq9_undo_abs` (via `claimP_eq9_undo_core`). -/
theorem claimP_eq9_undo (pc : PCtx) {N : ℕ} (s : PSched pc.H N) (hs : pc.SchedOKP s)
    (ω : Fin N → Bool) (E : ℕ → ℕ → ℤ → Prop) :
    claimP_eq9_smass pc s (fun k1 k2 x M u t t' => E k1 k2 (pc.zc s x M u t t' ω)) ≤
      claimP_eq9_tmass pc E +
      (∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ pc.xret, ∑ M ∈ pc.base.Mset, pc.jw x M k1 k2) *
        ∑ i : Fin N, (pc.base.G (s.band i) : ℝ) / pc.base.R (s.band i) := by
  unfold claimP_eq9_smass claimP_eq9_tmass
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k1 _ => ?_
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k2 _ => ?_
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun M _ => ?_
  exact claimP_eq9_undo_core pc.base s.toSched hs ω (E k1 k2) x M (pc.jw x M k1 k2)
    (pc.jw_nonneg _ _ _ _) (fun i => (pc.lab (kOf k1 k2 (s.lab i))).dlaw)
    (fun i hb M p c t => (pc.lab _).dlaw_nonneg hb M p c t)
    (fun i (hb : Fin pc.base.H) M p c => claimP_eq9_dlaw_sum pc _ hb M p c)

theorem claimP_eq9_tmass_congr (pc : PCtx) (F G : ℕ → ℕ → ℤ → Prop)
    (h : ∀ k1 k2 z, F k1 k2 z ↔ G k1 k2 z) : claimP_eq9_tmass pc F = claimP_eq9_tmass pc G := by
  unfold claimP_eq9_tmass
  refine Finset.sum_congr rfl fun k1 _ => Finset.sum_congr rfl fun k2 _ =>
    Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun M _ =>
      Finset.sum_congr rfl fun u _ => ?_
  by_cases hF : F k1 k2 ((x : ℤ) + ∑ h : Fin pc.H, pc.base.q h M * (u h : ℤ))
  · rw [if_pos hF, if_pos ((h _ _ _).1 hF)]
  · rw [if_neg hF, if_neg (fun hG => hF ((h _ _ _).2 hG))]

set_option maxHeartbeats 2000000 in
/-- first test at corners `ω ≠ 0`, either label: from `claimP_eq9_undo` and the base. -/
theorem claimP_eq9_bnd_T1path (h_eq4 : claimP_eq4) (h_eq5 : claimP_eq5) (h_mass : claimP_mass)
    (h_stability : claimP_stability) : claimP_eq9_Est claimP_eq9_F1p := by
  intro b hb P hd hlead γ hγ D u hu
  refine pregime_mono (pregime_and (claimP_eq9_basic2 b P)
    (pregime_and (claimP_eq9_base h_mass h_stability b hb P hd hlead γ hγ D u hu)
      (pregime_and (h_mass b hb P hd hlead γ hγ D u hu) (claim_L_growth_P b hb P hd u hu)))) ?_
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
  obtain ⟨hv0B, hBA, -, h4⟩ := claim_eq9_num pc.base hb hη' hη hχ hχ1 ℓ hℓ hℓ'.le hlexp hν100
  obtain ⟨hv0v, hvA⟩ := claim_eq9_mem_endpts pc.base ℓ (hv0B.trans hBA) v hv
  have hpow : ∀ e, min θb (θY / 2) ≤ e → X ^ (-e) ≤ X ^ (-min θb (θY / 2)) :=
    fun e he => Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have hRHS0 : 0 ≤ (Cb + (1 + Cm) * (Nmax * 2)) * X ^ (-min θb (θY / 2)) := by positivity
  by_cases hω : ω = fun _ => false
  · exact (claimP_eq9_smass_true pc s _ fun _ _ _ _ _ _ _ => Or.inl hω).trans hRHS0
  set E : ℕ → ℕ → ℤ → Prop := fun k1 k2 z => claimP_eq9_Yq pc ≤
    dist1 (n * claimP_eq9_a0 pc k1 k2 i z / (b : ℝ) ^ v) with hE
  have h1 := claimP_eq9_smass_anti pc s
    (fun k1 k2 x M u t t' => E k1 k2 (pc.zc s x M u t t' ω))
    (fun k1 k2 x M u t t' => (ω = fun _ => false) ∨ claimP_eq9_T1 pc s x M k1 k2 u t t' n v i ω)
    (fun k1 k2 x M u t t' h => Or.inr h)
  have h2 := claimP_eq9_undo pc s hs ω E
  -- base term
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn1
  have hb1' : (1 : ℝ) ≤ b := hb1.le
  have hsn : 2 * (|(n : ℝ)| * (pc.base.Y : ℝ) ^ (0.008 : ℝ)) ≤ (b : ℝ) ^ v :=
    (h4 n hn2).trans (pow_le_pow_right₀ hb1' hv0v)
  have hnn : (0 : ℝ) ≤ |(n : ℝ)| * (pc.base.Y : ℝ) ^ (0.008 : ℝ) := by positivity
  have h3 : claimP_eq9_tmass pc E ≤ Cb * X ^ (-θb) := by
    cases i
    · rw [claimP_eq9_tmass_congr pc E _ (fun k1 k2 z => by
        show _ ↔ claimP_eq9_Yq pc ≤ dist1 (((n : ℝ) * claimP_eq9_a0 pc k1 k2 false z +
          ((0 : ℤ) : ℝ) * claimP_eq9_a0 pc k1 k2 true z) / (pc.b : ℝ) ^ v)
        simp only [hE, Int.cast_zero, zero_mul, add_zero]; rfl)]
      refine HB ν hνb K hK n 0 v (Or.inl hn0) hvA ?_
      simp only [Int.cast_zero, abs_zero, add_zero]
      show |(n : ℝ)| * (pc.base.Y : ℝ) ^ (0.008 : ℝ) ≤ (b : ℝ) ^ v
      linarith
    · rw [claimP_eq9_tmass_congr pc E _ (fun k1 k2 z => by
        show _ ↔ claimP_eq9_Yq pc ≤ dist1 ((((0 : ℤ) : ℝ) * claimP_eq9_a0 pc k1 k2 false z +
          (n : ℝ) * claimP_eq9_a0 pc k1 k2 true z) / (pc.b : ℝ) ^ v)
        simp only [hE, Int.cast_zero, zero_mul, zero_add]; rfl)]
      refine HB ν hνb K hK 0 n v (Or.inr hn0) hvA ?_
      simp only [Int.cast_zero, abs_zero, zero_add]
      show |(n : ℝ)| * (pc.base.Y : ℝ) ^ (0.008 : ℝ) ≤ (b : ℝ) ^ v
      linarith
  -- mass
  have hjw0 : ∀ (x : ℤ) M k1 k2, 0 ≤ pc.jw x M k1 k2 := fun x M k1 k2 => pc.jw_nonneg x M k1 k2
  have h5 : ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ pc.xret, ∑ M ∈ pc.base.Mset,
      pc.jw x M k1 k2 ≤ 1 + Cm := by
    have hm1 : |∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN,
        ∑ M ∈ pc.base.Mset, pc.jw x M k1 k2 - 1| ≤ Cm * X ^ (-cm) := (Hm ν hνm K hK).1
    have hsub : ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ pc.xret, ∑ M ∈ pc.base.Mset,
        pc.jw x M k1 k2 ≤ ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN,
          ∑ M ∈ pc.base.Mset, pc.jw x M k1 k2 := by
      refine Finset.sum_le_sum fun k1 _ => Finset.sum_le_sum fun k2 _ => ?_
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun x _ _ =>
        Finset.sum_nonneg fun M _ => hjw0 _ _ _ _
      intro x hx
      have : 2 * pc.b * pc.Xn ≤ pc.xN := by unfold PCtx.xN; nlinarith
      simp only [PCtx.xret, Finset.mem_Ico, Finset.mem_range] at hx ⊢
      omega
    have hXc : X ^ (-cm) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hX1 (by linarith)
    have := le_abs_self (∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN,
        ∑ M ∈ pc.base.Mset, pc.jw x M k1 k2 - 1)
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
  have h8 : (∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ pc.xret, ∑ M ∈ pc.base.Mset,
      pc.jw x M k1 k2) * ∑ i : Fin N, (pc.base.G (s.band i) : ℝ) / pc.base.R (s.band i) ≤
      (1 + Cm) * (Nmax * 2) * X ^ (-min θb (θY / 2)) := by
    calc _ ≤ (1 + Cm) * (Nmax * 2 * X ^ (-(θY / 2))) := mul_le_mul h5 h7 hS0 (by positivity)
      _ = (1 + Cm) * (Nmax * 2) * X ^ (-(θY / 2)) := by ring
      _ ≤ _ := by gcongr
  show claimP_eq9_F1p pc ℓ N s l n v i ω ≤ _
  refine le_trans h1 (le_trans h2 ?_)
  refine le_trans (add_le_add h3 h8) ?_
  change _ ≤ (Cb + (1 + Cm) * (Nmax * 2)) * X ^ (-min θb (θY / 2))
  nlinarith

theorem claimP_eq9_bnd_T1 (h_eq4 : claimP_eq4) (h_eq5 : claimP_eq5) (h_mass : claimP_mass)
    (h_stability : claimP_stability) : claimP_eq9_Est claimP_eq9_F1 := by
  intro b hb P hd hlead γ hγ D u hu
  refine pregime_mono (pregime_and
    (claimP_eq9_easy h_mass h_stability b hb P hd hlead γ hγ D u hu)
    (claimP_eq9_bnd_T1path h_eq4 h_eq5 h_mass h_stability b hb P hd hlead γ hγ D u hu)) ?_
  rintro pp ⟨h1, h2⟩ ν1 bands hbands
  set pcs : ℕ → ℕ → PCtx := fun ν K => ⟨b, P, pp.at b ν K, ν, K, bands ν K⟩
  have hX : ∀ ν K, 1 ≤ (pcs ν K).Xr := fun ν K =>
    one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ b))
  have hz := claimP_eq9_bnd_mono b u pcs claimP_eq9_F1z _
    (fun pc ℓ N s l n v i ω => (le_max_left _ _).trans ((le_max_left _ _).trans
      (le_max_left _ _))) (h1 ν1 bands hbands)
  refine claimP_eq9_bnd_mono b u pcs claimP_eq9_F1 _ ?_
    (claimP_eq9_bnd_max b u pcs hX _ _ hz (h2 ν1 bands hbands))
  intro pc ℓ N s l n v i ω
  by_cases hω : ω = fun _ => false
  · refine le_trans (le_of_eq ?_) (le_max_left _ _)
    simp only [claimP_eq9_F1, claimP_eq9_F1z, claimP_eq9_smass, hω]
    simp
  · refine le_trans (le_of_eq ?_) (le_max_right _ _)
    simp only [claimP_eq9_F1, claimP_eq9_F1p, claimP_eq9_smass, hω]
    simp

theorem claimP_eq9_bnd_T2 (h_eq4 : claimP_eq4) (h_eq5 : claimP_eq5) (h_mass : claimP_mass)
    (h_stability : claimP_stability) : claimP_eq9_Est claimP_eq9_F2 := by
  intro b hb P hd hlead γ hγ D u hu
  exact pregime_mono (claimP_eq9_easy h_mass h_stability b hb P hd hlead γ hγ D u hu)
    fun _ h ν1 bands hbands => claimP_eq9_bnd_mono b u _ claimP_eq9_F2 _
      (fun _ _ _ _ _ _ _ _ _ => (le_max_right _ _).trans ((le_max_left _ _).trans
        (le_max_left _ _))) (h ν1 bands hbands)

theorem claimP_eq9_bnd_T3same (h_eq4 : claimP_eq4) (h_eq5 : claimP_eq5) (h_mass : claimP_mass)
    (h_stability : claimP_stability) : claimP_eq9_Est claimP_eq9_F3 := by
  intro b hb P hd hlead γ hγ D u hu
  exact pregime_mono (claimP_eq9_easy h_mass h_stability b hb P hd hlead γ hγ D u hu)
    fun _ h ν1 bands hbands => claimP_eq9_bnd_mono b u _ claimP_eq9_F3 _
      (fun _ _ _ _ _ _ _ _ _ => (le_max_right _ _).trans (le_max_left _ _)) (h ν1 bands hbands)

/-- mixed test, label 2 at corner 0 against the distinguished slope (PR l.48; proved from the
base estimate, whose count `claimP_eq9_count` carries the coefficient of `k₁^d x^{d-1}`). -/
theorem claimP_eq9_bnd_T3lab (h_eq4 : claimP_eq4) (h_eq5 : claimP_eq5) (h_mass : claimP_mass)
    (h_stability : claimP_stability) : claimP_eq9_Est claimP_eq9_F4 := by
  intro b hb P hd hlead γ hγ D u hu
  exact pregime_mono (claimP_eq9_easy h_mass h_stability b hb P hd hlead γ hγ D u hu)
    fun _ h ν1 bands hbands => claimP_eq9_bnd_mono b u _ claimP_eq9_F4 _
      (fun _ _ _ _ _ _ _ _ _ => le_max_right _ _) (h ν1 bands hbands)

/-! ### Mixed test at `ω ≠ 0`: Fejér majorant + harmonics -/

theorem claimP_eq9_sumu (pc : PCtx) :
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
theorem claimP_eq9_lawMass_le (pc : PCtx) {N : ℕ} (s : PSched pc.H N) (hs : pc.SchedOKP s) :
    pc.lawMass s ≤ ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ pc.xret, ∑ M ∈ pc.base.Mset,
      pc.jw x M k1 k2 := by
  have h1 : pc.lawMass s = claimP_eq9_smass pc s (fun _ _ _ _ _ _ _ => False) := by
    unfold PCtx.lawMass claimP_eq9_smass
    simp
  rw [h1]
  refine (claimP_eq9_drawfree pc s hs (fun _ _ _ _ _ => False)).trans ?_
  refine Finset.sum_le_sum fun k1 _ => Finset.sum_le_sum fun k2 _ =>
    Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun M _ => ?_
  simp only [if_false]
  rw [← Finset.mul_sum]
  have := claimP_eq9_sumu pc
  have h0 := pc.jw_nonneg x M k1 k2
  nlinarith

/-- the phase of the mixed test: `l a_{1,0}/U + n a_{i,ω}/b^v`. -/
def claimP_eq9_mphase (pc : PCtx) {N : ℕ} (s : PSched pc.H N) (x : ℤ) (M k1 k2 : ℕ)
    (u : Fin pc.H → ℕ) (t t' : Fin N → ℕ) (l n : ℤ) (v : ℕ) (i : Bool) (ω : Fin N → Bool) : ℝ :=
  l * claimP_eq9_a pc s x M k1 k2 u t t' false (fun _ => false) / (pc.b : ℝ) ^ pc.base.B +
    n * claimP_eq9_a pc s x M k1 k2 u t t' i ω / (pc.b : ℝ) ^ v

/-- the `m`-th harmonic of the mixed phase in the pair sampling law. -/
def claimP_eq9_hsum (pc : PCtx) {N : ℕ} (s : PSched pc.H N) (l n : ℤ) (v : ℕ) (i : Bool)
    (ω : Fin N → Bool) (m : ℤ) : ℝ :=
  ‖∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ pc.xret, ∑ M ∈ pc.base.Mset, ∑ u ∈ pc.base.ubox,
    ∑ t ∈ pc.tbox s, ∑ t' ∈ pc.tbox s, ((pc.lawW s x M k1 k2 u t t' : ℝ) : ℂ) *
      Spec.e (m * claimP_eq9_mphase pc s x M k1 k2 u t t' l n v i ω)‖

/-! ### The draw move for the pair (INT `claim_eq9_move`, step-dependent draw laws) -/

/-- the mixed phase with distinguished polynomial `P1` and path polynomial `P2`. -/
def claimP_eq9_mphG (ct : Ctx) {N : ℕ} (s : Sched ct.H N) (x : ℤ) (M : ℕ) (u : Fin ct.H → ℕ)
    (t t' : Fin N → ℕ) (l n : ℤ) (v : ℕ) (ω : Fin N → Bool) (P1 P2 : ℤ[X]) : ℝ :=
  l * (((derivative P1).eval (ct.zc s x M u t t' (fun _ => false)) : ℤ) : ℝ) /
      (ct.b : ℝ) ^ ct.B +
    n * (((derivative P2).eval (ct.zc s x M u t t' ω) : ℤ) : ℝ) / (ct.b : ℝ) ^ v

/-- conditional mean of the moved distinguished phase `κ P1'(z - q_h t)` under a draw law `π`. -/
def claimP_eq9_tsG (ct : Ctx) (π : ℕ → ℝ) (hh : Fin ct.H) (M : ℕ) (z : ℤ) (κ : ℝ)
    (P1 : ℤ[X]) : ℝ :=
  ‖∑ t ∈ Finset.range (ct.G hh), ((π t : ℝ) : ℂ) *
    Spec.e (κ * (((derivative P1).eval (z - ct.q hh M * t) : ℤ) : ℝ))‖

theorem claimP_eq9_phase_splitG (ct : Ctx) (P1 P2 : ℤ[X]) {N : ℕ} (s : Sched ct.H N) (l n : ℤ) (v : ℕ)
    (ω : Fin N → Bool) (m : ℤ) (i0 : Fin N) (hi0 : ω i0 = true) (x M : ℕ) (u' : Fin ct.H → ℕ)
    (t t' : Fin N → ℕ) (a b c : ℕ) :
    Spec.e (m * claimP_eq9_mphG ct s x M (Function.update u' (s.band i0) c)
      (Function.update t i0 a) (Function.update t' i0 b) l n v ω P1 P2) =
    Spec.e ((((m * l : ℤ) : ℝ) / (ct.b : ℝ) ^ ct.B) * (((derivative P1).eval
      (claim_eq9_z0' ct x M u' (s.band i0) + ct.q (s.band i0) M * (c : ℤ)) : ℤ) : ℝ)) *
    Spec.e ((((m * n : ℤ) : ℝ) / (ct.b : ℝ) ^ v) * (((derivative P2).eval
      (claim_eq9_z0' ct x M u' (s.band i0) + ct.q (s.band i0) M * (((c : ℤ) + a) - b) +
        claim_eq9_ssh ct s ω i0 M t t') : ℤ) : ℝ)) := by
  rw [← H4.wi_e_add]
  unfold claimP_eq9_mphG Ctx.zc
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

theorem claimP_eq9_tsum_eqG (ct : Ctx) (P1 : ℤ[X]) {N : ℕ} (s : Sched ct.H N) (i0 : Fin N) (x M : ℕ)
    (u' : Fin ct.H → ℕ) (t t' : Fin N → ℕ) (c : ℕ) (κ : ℝ) (π : ℕ → ℝ) :
    ‖∑ a ∈ Finset.range (ct.G (s.band i0)), ((π a : ℝ) : ℂ) * Spec.e (κ * (((derivative P1).eval
        (claim_eq9_z0' ct x M u' (s.band i0) + ct.q (s.band i0) M * ((c : ℤ) - a)) : ℤ) : ℝ))‖ =
      claimP_eq9_tsG ct π (s.band i0) M
        ((x : ℤ) + ∑ h : Fin ct.H, ct.q h M * ((Function.update u' (s.band i0) c h : ℕ) : ℤ)) κ P1 := by
  unfold claimP_eq9_tsG
  refine congrArg norm (Finset.sum_congr rfl fun a _ => ?_)
  rw [claim_eq9_qsum_update ct M u' (s.band i0) c]
  unfold claim_eq9_z0'
  congr 4
  ring

set_option maxHeartbeats 1000000 in
/-- INT `claim_eq9_move_fixed` with step-dependent draw laws and two polynomials. -/
theorem claimP_eq9_move_fixedG (ct : Ctx) (P1 P2 : ℤ[X]) (hG : ∀ hh : Fin ct.H, 1 ≤ ct.G hh)
    (hR : ∀ hh : Fin ct.H, 1 ≤ ct.R hh) {N : ℕ}
    (s : Sched ct.H N) (hs : ct.SchedOK s)
    (dlw : Fin N → Fin ct.H → ℕ → ℕ → ℤ → ℕ → ℝ)
    (hdw0 : ∀ i (hb : Fin ct.H) M p c a, 0 ≤ dlw i hb M p c a)
    (hdw1 : ∀ i (hb : Fin ct.H) M p c, ∑ a ∈ Finset.range (ct.G hb), dlw i hb M p c a = 1)
    (l n : ℤ) (v : ℕ) (ω : Fin N → Bool) (m : ℤ)
    (i0 : Fin N) (hi0 : ω i0 = true) (hmax0 : ∀ i, ω i = true → s.band i ≤ s.band i0)
    (x M : ℕ) (Λ' : (Fin ct.H → ℕ) → ℝ)
    (hΛ' : ∀ (u : Fin ct.H → ℕ) (p : ℕ) (c : ℤ),
      claimP_eq9_tsG ct (dlw i0 (s.band i0) M p c) (s.band i0) M
        ((x : ℤ) + ∑ h : Fin ct.H, ct.q h M * (u h : ℤ))
        (((m * l : ℤ) : ℝ) / (ct.b : ℝ) ^ ct.B) P1 ≤ Λ' u) :
    ‖∑ u ∈ ct.ubox, ∑ t ∈ ct.tbox s, ∑ t' ∈ ct.tbox s,
      (((∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹) * ∏ i, (dlw i (s.band i) M (s.hi i)
        (ct.cornerPos s x M u t t' i) (t i) * dlw i (s.band i) M (s.hi i)
        (ct.cornerPos s x M u t t' i) (t' i)) : ℝ) : ℂ) *
        Spec.e (m * claimP_eq9_mphG ct s x M u t t' l n v ω P1 P2)‖ ≤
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
    Spec.e (m * claimP_eq9_mphG ct s x M u t t' l n v ω P1 P2) with hΦ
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
    simp only [hΦ, claimP_eq9_mphG]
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
        Spec.e (m * claimP_eq9_mphG ct s x M u t t' l n v ω P1 P2) =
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
  set κ : ℝ := ((m * l : ℤ) : ℝ) / (ct.b : ℝ) ^ ct.B with hκ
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
    have h3 := claimP_eq9_phase_splitG ct P1 P2 s l n v ω m i0 hi0 x M u' t t' a b c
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
    rw [← claimP_eq9_tsum_eqG ct P1 s i0 x M u' t t' c]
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
theorem claimP_eq9_move (pc : PCtx) (hG : ∀ hh : Fin pc.base.H, 1 ≤ pc.base.G hh)
    (hR : ∀ hh : Fin pc.base.H, 1 ≤ pc.base.R hh) {N : ℕ} (s : PSched pc.H N)
    (hs : pc.SchedOKP s) (l n : ℤ) (v : ℕ) (i : Bool) (ω : Fin N → Bool)
    (hω : ω ≠ fun _ => false) (m : ℤ)
    (Λ : Fin pc.base.H → ℕ → ℕ → ℕ → ℕ → (Fin pc.base.H → ℕ) → ℝ)
    (hΛ : ∀ (hh : Fin pc.base.H) (k1 k2 x M : ℕ) (u : Fin pc.base.H → ℕ) (lb : Bool) (p : ℕ)
      (c : ℤ), claimP_eq9_tsG pc.base ((pc.lab (kOf k1 k2 lb)).dlaw hh M p c) hh M
        ((x : ℤ) + ∑ h : Fin pc.base.H, pc.base.q h M * (u h : ℤ))
        (((m * l : ℤ) : ℝ) / (pc.b : ℝ) ^ pc.base.B) (Pk pc.P (kOf k1 k2 false))
        ≤ Λ hh k1 k2 x M u) :
    ∃ hh : Fin pc.base.H, claimP_eq9_hsum pc s l n v i ω m ≤
      (∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ pc.xret, ∑ M ∈ pc.base.Mset, ∑ u ∈ pc.base.ubox,
        pc.jw x M k1 k2 * (∏ h : Fin pc.H, ((pc.base.R h : ℝ))⁻¹) * Λ hh k1 k2 x M u) +
      2 * ((pc.base.G hh : ℝ) / pc.base.R hh) *
        ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ pc.xret, ∑ M ∈ pc.base.Mset, pc.jw x M k1 k2 := by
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
  have hjw0 : ∀ (x : ℤ) M k1 k2, 0 ≤ pc.jw x M k1 k2 := fun x M k1 k2 => pc.jw_nonneg x M k1 k2
  have hfix : ∀ (k1 k2 x M : ℕ), ‖∑ u ∈ pc.base.ubox, ∑ t ∈ pc.tbox s, ∑ t' ∈ pc.tbox s,
      (((∏ h : Fin pc.H, ((pc.base.R h : ℝ))⁻¹) *
        ∏ j, ((pc.lab (kOf k1 k2 (s.lab j))).dlaw (s.band j) M (s.hi j)
          (pc.base.cornerPos s.toSched x M u t t' j) (t j) *
          (pc.lab (kOf k1 k2 (s.lab j))).dlaw (s.band j) M (s.hi j)
          (pc.base.cornerPos s.toSched x M u t t' j) (t' j)) : ℝ) : ℂ) *
        Spec.e (m * claimP_eq9_mphG pc.base s.toSched x M u t t' l n v ω
          (Pk pc.P (kOf k1 k2 false)) (Pk pc.P (kOf k1 k2 i)))‖ ≤
      ∑ u ∈ pc.base.ubox, w * Λ (s.band i0) k1 k2 x M u +
        2 * ((pc.base.G (s.band i0) : ℝ) / pc.base.R (s.band i0)) := fun k1 k2 x M =>
    claimP_eq9_move_fixedG pc.base (Pk pc.P (kOf k1 k2 false)) (Pk pc.P (kOf k1 k2 i)) hG hR
      s.toSched hs' (fun j => (pc.lab (kOf k1 k2 (s.lab j))).dlaw)
      (fun j hb M p c a => (pc.lab _).dlaw_nonneg hb M p c a)
      (fun j (hb : Fin pc.base.H) M p c => claim_eq9_dlaw_sum (pc.lab _) hb M p c (hG hb))
      l n v ω m i0 hi0 hmax0 x M (Λ (s.band i0) k1 k2 x M)
      (fun u p c => hΛ (s.band i0) k1 k2 x M u (s.lab i0) p c)
  unfold claimP_eq9_hsum
  have e : ∀ (k1 k2 x M : ℕ), ∑ u ∈ pc.base.ubox, ∑ t ∈ pc.tbox s, ∑ t' ∈ pc.tbox s,
      ((pc.lawW s x M k1 k2 u t t' : ℝ) : ℂ) *
        Spec.e (m * claimP_eq9_mphase pc s x M k1 k2 u t t' l n v i ω) =
      ((pc.jw x M k1 k2 : ℝ) : ℂ) * ∑ u ∈ pc.base.ubox, ∑ t ∈ pc.tbox s, ∑ t' ∈ pc.tbox s,
        (((∏ h : Fin pc.H, ((pc.base.R h : ℝ))⁻¹) *
          ∏ j, ((pc.lab (kOf k1 k2 (s.lab j))).dlaw (s.band j) M (s.hi j)
            (pc.base.cornerPos s.toSched x M u t t' j) (t j) *
            (pc.lab (kOf k1 k2 (s.lab j))).dlaw (s.band j) M (s.hi j)
            (pc.base.cornerPos s.toSched x M u t t' j) (t' j)) : ℝ) : ℂ) *
          Spec.e (m * claimP_eq9_mphG pc.base s.toSched x M u t t' l n v ω
            (Pk pc.P (kOf k1 k2 false)) (Pk pc.P (kOf k1 k2 i))) := by
    intro k1 k2 x M
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t' _ => ?_
    have hph : claimP_eq9_mphase pc s x M k1 k2 u t t' l n v i ω =
        claimP_eq9_mphG pc.base s.toSched x M u t t' l n v ω
          (Pk pc.P (kOf k1 k2 false)) (Pk pc.P (kOf k1 k2 i)) := rfl
    rw [hph]
    simp only [PCtx.lawW]
    push_cast
    ring
  simp only [e]
  calc _ ≤ ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ pc.xret, ∑ M ∈ pc.base.Mset, pc.jw x M k1 k2 *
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

/-- the exceptional event (7) for label 1: the quadratic coefficient `k q_h² (P(k₁·)')_2(z)/b^B`
is close to a rational with small denominator `v ≤ G_h^{.05}`. -/
def claimP_eq9_exc (pc : PCtx) (hh : Fin pc.base.H) (M k1 : ℕ) (z k : ℤ) : Prop :=
  ∃ v : ℕ, 1 ≤ v ∧ (v : ℝ) ≤ (pc.base.G hh : ℝ) ^ (0.05 : ℝ) ∧
    dist1 (v * k * (pc.base.q hh M : ℝ) ^ 2 *
      (((hasseDeriv 2 (derivative (Pk pc.P k1))).eval z : ℤ) : ℝ) / (pc.b : ℝ) ^ pc.base.B)
      ≤ (pc.base.G hh : ℝ) ^ (-(1.9 : ℝ))

/-- INT `claim_eq9_weylstep` with constants depending only on `d` (uniform in `P`). -/
theorem claimP_eq9_weylstepU (d : ℕ) (hd : 3 ≤ d) :
    ∃ C K : ℝ, 0 < C ∧ 0 < K ∧ ∀ (P : ℤ[X]), P.natDegree = d → ∀ (G : ℕ) (T κ : ℝ) (z q : ℤ),
      2 ≤ T → C * T ^ K ≤ G →
      (∀ v : ℕ, 1 ≤ v → (v : ℝ) ≤ C * T ^ K → C * T ^ K / (G : ℝ) ^ 2 <
        dist1 (v * (κ * (q : ℝ) ^ 2 * (((hasseDeriv 2 (derivative P)).eval z : ℤ) : ℝ)))) →
      ∀ θ : ℝ, ‖∑ t ∈ Finset.range G,
        Spec.e (κ * (((derivative P).eval (z - q * t) : ℤ) : ℝ) + θ * t)‖ < G / T := by
  set h : ℕ := d - 1 with hh
  have hh2 : 2 ≤ h := by omega
  obtain ⟨C, K, hC, hK, H⟩ := H4.inverse_one_all h 0 le_rfl
  refine ⟨C, K, hC, hK, fun P hPd G T κ z q hT hG hv θ => ?_⟩
  by_contra hge
  push_neg at hge
  set Q : ℤ[X] := (derivative P).comp (Polynomial.C z + Polynomial.C (-q) * Polynomial.X) with hQ
  have hQdeg : Q.natDegree < h + 1 := by
    have h1 : Q.natDegree ≤ (derivative P).natDegree * (Polynomial.C z +
        Polynomial.C (-q) * Polynomial.X).natDegree := Polynomial.natDegree_comp_le
    have h2 : (Polynomial.C z + Polynomial.C (-q) * Polynomial.X).natDegree ≤ 1 := by
      refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
      exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    have h3 : (derivative P).natDegree < P.natDegree :=
      Polynomial.natDegree_derivative_lt (by omega)
    have : (derivative P).natDegree * (Polynomial.C z +
        Polynomial.C (-q) * Polynomial.X).natDegree ≤ (derivative P).natDegree :=
      (Nat.mul_le_mul_left _ h2).trans (by simp)
    omega
  set c : ℕ → ℝ := fun i => κ * (Q.coeff i : ℝ) + (if i = 1 then θ else 0) with hc
  have hpt : ∀ x : ℤ, κ * (((derivative P).eval (z - q * x) : ℤ) : ℝ) + θ * x =
      ∑ i ∈ Finset.range (h + 1), c i * (x : ℝ) ^ i := by
    intro x
    have e1 : (derivative P).eval (z - q * x) = Q.eval x := by
      rw [hQ, Polynomial.eval_comp]; simp; ring
    rw [e1, Polynomial.eval_eq_sum_range' hQdeg]
    simp only [hc, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
    rw [Finset.sum_ite_eq' (Finset.range (h + 1)) 1]
    simp only [Finset.mem_range, show 1 < h + 1 by omega, if_true, pow_one]
    push_cast
    rw [Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_; ring
  have hsum : ∑ t ∈ Finset.range G, Spec.e (κ * (((derivative P).eval (z - q * t) : ℤ) : ℝ) + θ * t)
      = ∑ x ∈ Finset.Ico (0 : ℤ) (0 + G), Spec.e (∑ i ∈ Finset.range (h + 1), c i * (x : ℝ) ^ i) := by
    have hinj : Set.InjOn (fun a : ℕ => (a : ℤ)) ((Finset.range G : Finset ℕ) : Set ℕ) := by
      intro x _ y _ hxy; simpa using hxy
    have himg : (Finset.range G).image (fun a : ℕ => (a : ℤ)) = Finset.Ico (0 : ℤ) (0 + G) := by
      ext w; simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Ico]
      constructor
      · rintro ⟨a, ha, rfl⟩; omega
      · intro hw; exact ⟨w.toNat, by omega, by omega⟩
    rw [← himg, Finset.sum_image (f := fun x : ℤ => Spec.e (∑ i ∈ Finset.range (h + 1),
      c i * (x : ℝ) ^ i)) hinj]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← hpt]
    push_cast
    rfl
  have hge' : (G : ℝ) / T ≤ ‖∑ x ∈ Finset.Ico (0 : ℤ) (0 + G),
      Spec.e (∑ i ∈ Finset.range (h + 1), c i * (x : ℝ) ^ i)‖ := by rw [← hsum]; exact hge
  obtain ⟨v, hv1, hvC, hvd⟩ := H G 0 T c hT hG (by simp) hge' 2 (by norm_num) hh2
  have hc2 : c 2 = κ * (q : ℝ) ^ 2 * (((hasseDeriv 2 (derivative P)).eval z : ℤ) : ℝ) := by
    simp only [hc, show (2 : ℕ) ≠ 1 by norm_num, if_false, add_zero]
    rw [hQ, H4.moved_draw_quadratic]
    push_cast; ring
  have := hv v hv1 hvC
  rw [hc2] at hvd
  linarith


set_option maxHeartbeats 1000000 in
/-- INT `claim_eq9_widths` for the pair (sizes in (8) for the draw law of any label). -/
theorem claimP_eq9_widths (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : 3 ≤ P.natDegree) (u : ℝ)
    (hu : 0 < u) (τ : ℝ) (hτ : 0 < τ) :
    PRegime b P (fun pp => ForBandsP b P u pp (fun pcs => ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
      ∀ K, Kok b u ν K → ∀ (kk : ℕ) (hh : Fin (pcs ν K).base.H),
        (∀ α ∈ ((pcs ν K).lab kk).monos hh, 0 < ((pcs ν K).lab kk).dco hh α ∧
          ((pcs ν K).lab kk).dco hh α ≤ 1 / 2) ∧
        (2 : ℝ) ^ ((((pcs ν K).lab kk).monos hh).card + 1) *
          ∏ α ∈ ((pcs ν K).lab kk).monos hh, (⌈4 / ((pcs ν K).lab kk).dco hh α⌉₊ : ℝ) ≤
            ((pcs ν K).base.G hh : ℝ) ^ τ)) := by
  intro m E hE a0 c0 l' ha hc0 CP hCP
  set d := P.natDegree with hdd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ P.natDegree)
  have hd0 : (0 : ℝ) < d := by linarith
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hE.1
  refine ⟨0, fun k _ _ => ?_⟩
  set Δ0 : ℝ := 2 * lam P.natDegree / (m : ℝ) ^ k with hΔ0
  have hΔ : 0 < Δ0 := by rw [hΔ0]; unfold lam; positivity
  set Hmax : ℕ := ⌈4 * (3 * (P.natDegree : ℝ) + 2) / Δ0⌉₊ with hHmax
  set Kmax : ℕ := d ^ Hmax * d with hKmax
  refine ⟨1, one_pos, fun η1 hη1 _ => ?_⟩
  set χ0 : ℝ := min 1 (τ / (8 * ((Kmax : ℝ) + 1) * (4 + d))) with hχ0def
  refine ⟨χ0, lt_min one_pos (by positivity), fun χ hχ hχ0 => ?_⟩
  intro ν1 bands hbands
  set pp : PPrm := ⟨m, E, a0, k, CP, η1, χ⟩ with hpp
  have hχ1 : χ ≤ 1 := hχ0.le.trans (min_le_left _ _)
  have hχτ : χ ≤ τ / (8 * ((Kmax : ℝ) + 1) * (4 + d)) := hχ0.le.trans (min_le_right _ _)
  have hDl : ∀ ν K, Dl P.natDegree (pp.at b ν K) = Δ0 := fun ν K => rfl
  have hHb : ∀ ν, ν1 ≤ ν → CP + 1 ≤ ν → ∀ K, Kok b u ν K → (bands ν K).H ≤ Hmax := by
    intro ν hν hCPν K hK
    obtain ⟨hH1, hbot, htop, hcont, hlen⟩ := hbands ν hν K hK
    rw [hDl] at hlen
    have tele : ∀ n, n < (bands ν K).H → ∑ h ∈ Finset.range (n + 1),
        (((bands ν K).top h : ℝ) - (bands ν K).bot h) = (bands ν K).top n - (bands ν K).bot 0 := by
      intro n
      induction n with
      | zero => intro _; simp
      | succ n ih =>
        intro hn
        rw [Finset.sum_range_succ, ih (by omega), hcont n (by omega)]
        ring
    have hsum := tele ((bands ν K).H - 1) (by omega)
    rw [show (bands ν K).H - 1 + 1 = (bands ν K).H by omega, htop, hbot] at hsum
    have hlow : ∀ h ∈ Finset.range (bands ν K).H,
        Δ0 * ν / 4 ≤ ((bands ν K).top h : ℝ) - (bands ν K).bot h :=
      fun h hh => (hlen h (Finset.mem_range.1 hh)).1
    have hcn := Finset.card_nsmul_le_sum _ _ _ hlow
    rw [Finset.card_range, nsmul_eq_mul, hsum] at hcn
    have hνr : (1 : ℝ) ≤ ν := by exact_mod_cast (by omega : 1 ≤ ν)
    have hCPr : (CP : ℝ) + 1 ≤ ν := by exact_mod_cast hCPν
    obtain ⟨ht0, ht2⟩ := tv_bounds hb (by omega) (Kok_one_le hb hu hK) hK.2
    have hceil : ((⌈(P.natDegree : ℝ) * (1 + tv b ν K) * ν⌉₊ : ℕ) : ℝ)
        ≤ (P.natDegree : ℝ) * (1 + tv b ν K) * ν + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have htv : (P.natDegree : ℝ) * (1 + tv b ν K) * ν ≤ 3 * (P.natDegree : ℝ) * ν := by
      have : (1 + tv b ν K) ≤ 3 := by linarith
      have h0 : (0 : ℝ) ≤ P.natDegree * ν := by positivity
      nlinarith
    have hA : (0 : ℝ) ≤ ((2 * Aex ν : ℕ) : ℝ) := by positivity
    unfold topP at hcn
    push_cast at hcn hA hceil
    have hCPe : (((pp.at b ν K).CP : ℕ) : ℝ) = CP := rfl
    rw [hCPe] at hcn
    have key : ((bands ν K).H : ℝ) * (Δ0 * ν) ≤ 4 * ((3 * (P.natDegree : ℝ) + 2) * ν) := by
      nlinarith
    have hle : ((bands ν K).H : ℝ) ≤ 4 * (3 * (P.natDegree : ℝ) + 2) / Δ0 := by
      rw [le_div_iff₀ hΔ]
      have hν0 : (0 : ℝ) < ν := by linarith
      nlinarith
    exact Nat.cast_le.1 (hle.trans (Nat.le_ceil _))
  set ηs : ℝ := χ ^ (2 * Hmax) * η1 with hηs
  have hηs0 : 0 < ηs := by positivity
  set cχ : ℝ := 4 * χ + d * χ ^ 2 with hcχ
  have hcχ0 : 0 ≤ cχ := by positivity
  have hcK : cχ * Kmax ≤ τ / 8 := by
    have h1 : cχ ≤ χ * (4 + d) := by
      have : χ ^ 2 ≤ χ := by nlinarith
      rw [hcχ]; nlinarith
    have hK0 : (0 : ℝ) ≤ Kmax := Nat.cast_nonneg _
    have h2 : χ * (4 + d) * ((Kmax : ℝ) + 1) ≤ τ / 8 := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 8 * ((Kmax : ℝ) + 1) * (4 + d))] at hχτ
      nlinarith
    nlinarith
  obtain ⟨n1, H1⟩ := claim_eq9_tend b hb (ηs / 4) (by positivity) 2
  obtain ⟨n2, H2⟩ := claim_eq9_tend b hb (4 * χ * ηs) (by positivity) 2
  obtain ⟨n3, H3⟩ := claim_eq9_tend b hb (ηs * τ / 8) (by positivity) (16 ^ (Kmax + 1))
  refine ⟨max (max ν1 (max (CP + 1) 1)) (max n1 (max n2 n3)), fun ν hν K hK kk hh => ?_⟩
  beta_reduce at hh ⊢
  have hν1' : ν1 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hν
  have hνCP : CP + 1 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
    (le_max_left _ _))) hν
  have hνone : 1 ≤ ν := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
    (le_max_left _ _))) hν
  have hn1 : n1 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν
  have hn2 : n2 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
    (le_max_right _ _))) hν
  have hn3 : n3 ≤ ν := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
    (le_max_right _ _))) hν
  set ct : Ctx := (⟨b, P, pp.at b ν K, ν, K, bands ν K⟩ : PCtx).lab kk with hct
  have hctd : ct.d ≤ d := by
    show (Pk P kk).natDegree ≤ P.natDegree
    unfold Pk
    refine (Polynomial.natDegree_comp_le).trans ?_
    have : (Polynomial.C (kk : ℤ) * Polynomial.X).natDegree ≤ 1 := by
      refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      simp
    calc P.natDegree * (Polynomial.C (kk : ℤ) * Polynomial.X).natDegree ≤ P.natDegree * 1 :=
          Nat.mul_le_mul_left _ this
      _ = P.natDegree := mul_one _
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have hb0 : (0 : ℝ) < b := by linarith
  set X : ℝ := (b : ℝ) ^ ν with hXdef
  have hX1 : (1 : ℝ) ≤ X := one_le_pow₀ hb1.le
  have hX0 : (0 : ℝ) < X := by linarith
  have hXr : ct.Xr = X := rfl
  have hH : ct.H ≤ Hmax := hHb ν hν1' hνCP K hK
  have hhH : (hh : ℕ) < ct.H := hh.2
  set η := ct.η hh with hηdef
  have hηeq : η = χ ^ (2 * (hh : ℕ)) * η1 := rfl
  have hηs_le : ηs ≤ η := by
    rw [hηeq, hηs]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hχ.le hχ1 (by omega)) hη1.le
  have hη0 : 0 < η := lt_of_lt_of_le hηs0 hηs_le
  have hrp : ∀ e1 e2 : ℝ, e1 ≤ e2 → X ^ e1 ≤ X ^ e2 := fun e1 e2 he =>
    Real.rpow_le_rpow_of_exponent_le hX1 he
  -- later exponents
  have hlater : ∀ h : ℕ, (hh : ℕ) < h → ct.η h ≤ χ ^ 2 * η := by
    intro h hlt
    show χ ^ (2 * h) * η1 ≤ χ ^ 2 * (χ ^ (2 * (hh : ℕ)) * η1)
    rw [← mul_assoc, ← pow_add]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hχ.le hχ1 (by omega)) hη1.le
  have hRge : ∀ h : ℕ, (1 : ℝ) ≤ ct.R h := by
    intro h
    show (1 : ℝ) ≤ ((⌊X ^ ct.η h⌋₊ : ℕ) : ℝ)
    exact_mod_cast Nat.le_floor (by push_cast; exact Real.one_le_rpow hX1 (by
      show 0 ≤ χ ^ (2 * h) * η1; positivity))
  have hRle : ∀ h : ℕ, (hh : ℕ) < h → (ct.R h : ℝ) ≤ X ^ (χ ^ 2 * η) := by
    intro h hlt
    have : (ct.R h : ℝ) ≤ X ^ ct.η h := by
      show ((⌊X ^ ct.η h⌋₊ : ℕ) : ℝ) ≤ X ^ ct.η h
      exact Nat.floor_le (by positivity)
    exact this.trans (hrp _ _ (hlater h hlt))
  -- card of monomials
  have hcard : (ct.monos hh).card ≤ Kmax := by
    unfold Ctx.monos
    refine (Finset.card_filter_le _ _).trans ?_
    rw [Finset.card_product, Finset.card_range, Fintype.card_piFinset]
    have : ∏ h : Fin ct.H, (if hh < h then Finset.range ct.d else ({0} : Finset ℕ)).card ≤ d ^ Hmax := by
      calc ∏ h : Fin ct.H, (if hh < h then Finset.range ct.d else ({0} : Finset ℕ)).card
          ≤ ∏ _h : Fin ct.H, d := Finset.prod_le_prod' fun h _ => by
            split_ifs
            · simp only [Finset.card_range]; exact hctd
            · simp; omega
        _ = d ^ ct.H := by simp
        _ ≤ d ^ Hmax := Nat.pow_le_pow_right (by omega) hH
    exact Nat.mul_le_mul this hctd
  -- widths
  have hdco : ∀ α ∈ ct.monos hh, X ^ (-(cχ * η)) ≤ ct.dco hh α ∧ ct.dco hh α ≤ 1 / 2 := by
    intro α hα
    unfold Ctx.monos at hα
    simp only [Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset] at hα
    obtain ⟨⟨hα1, hα2⟩, hαs⟩ := hα
    have hαz : ∀ h : Fin ct.H, α.1 h ≠ 0 → hh < h := by
      intro h hne
      have h1 := hα1 h
      by_contra hlt
      split_ifs at h1 with hc
      · exact hlt hc
      · exact hne (Finset.mem_singleton.1 h1)
    have e1 : (ct.b : ℝ) ^ (-(4 * ct.wd hh)) = X ^ (-(4 * χ * η)) := by
      show (b : ℝ) ^ (-(4 * (χ * η * ν))) = ((b : ℝ) ^ ν) ^ (-(4 * χ * η))
      rw [← Real.rpow_natCast, ← Real.rpow_mul hb0.le]; ring_nf
    have hprodR : ∏ h : Fin ct.H, ((ct.R h : ℝ) ^ (α.1 h)) ≤
        X ^ (χ ^ 2 * η * (∑ h : Fin ct.H, (α.1 h : ℝ))) := by
      rw [Finset.mul_sum, Real.rpow_sum_of_pos hX0]
      refine Finset.prod_le_prod₀ (fun h _ => by have := hRge h; positivity) fun h _ => ?_
      rw [Real.rpow_mul hX0.le, Real.rpow_natCast]
      by_cases h0 : α.1 h = 0
      · rw [h0]; simp
      · exact pow_le_pow_left₀ (by linarith [hRge h]) (hRle h (by exact_mod_cast hαz h h0)) _
    have hprod1 : 1 ≤ ∏ h : Fin ct.H, ((ct.R h : ℝ) ^ (α.1 h)) := by
      calc (1 : ℝ) = ∏ _h : Fin ct.H, (1 : ℝ) := by simp
        _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => by norm_num) fun h _ => one_le_pow₀ (hRge h)
    have hHgt : (hh : ℕ) < ct.H := hhH
    have hY : (ct.Y : ℝ) = ct.R ct.H := rfl
    have hYle : (ct.Y : ℝ) ^ α.2 ≤ X ^ (χ ^ 2 * η * (α.2 : ℝ)) := by
      rw [hY, Real.rpow_mul hX0.le, Real.rpow_natCast]
      exact pow_le_pow_left₀ (by linarith [hRge ct.H]) (hRle ct.H hHgt) _
    have hY1 : 1 ≤ (ct.Y : ℝ) ^ α.2 := by rw [hY]; exact one_le_pow₀ (hRge _)
    have hdcoeq : ct.dco hh α = X ^ (-(4 * χ * η)) * (∏ h : Fin ct.H, ((ct.R h : ℝ) ^ (α.1 h)))⁻¹ *
        ((ct.Y : ℝ) ^ α.2)⁻¹ := by
      unfold Ctx.dco
      rw [e1, Finset.prod_inv_distrib]
    have hsumα : (∑ h : Fin ct.H, (α.1 h : ℝ)) + (α.2 : ℝ) ≤ d := by
      have : (∑ h : Fin ct.H, α.1 h) + α.2 ≤ d := by
        have := hαs; omega
      exact_mod_cast this
    have hsα0 : 0 ≤ ∑ h : Fin ct.H, (α.1 h : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    have hp1 : 0 < ∏ h : Fin ct.H, ((ct.R h : ℝ) ^ (α.1 h)) := by linarith
    have hp2 : 0 < (ct.Y : ℝ) ^ α.2 := by linarith
    constructor
    · rw [hdcoeq]
      have i1 : X ^ (-(χ ^ 2 * η * (∑ h : Fin ct.H, (α.1 h : ℝ)))) ≤
          (∏ h : Fin ct.H, ((ct.R h : ℝ) ^ (α.1 h)))⁻¹ := by
        rw [Real.rpow_neg hX0.le]; exact inv_anti₀ hp1 hprodR
      have i2 : X ^ (-(χ ^ 2 * η * (α.2 : ℝ))) ≤ ((ct.Y : ℝ) ^ α.2)⁻¹ := by
        rw [Real.rpow_neg hX0.le]; exact inv_anti₀ hp2 hYle
      calc X ^ (-(cχ * η)) ≤ X ^ (-(4 * χ * η) + -(χ ^ 2 * η * (∑ h : Fin ct.H, (α.1 h : ℝ))) +
            -(χ ^ 2 * η * (α.2 : ℝ))) := by
            refine hrp _ _ ?_
            rw [hcχ]
            have : χ ^ 2 * η * ((∑ h : Fin ct.H, (α.1 h : ℝ)) + α.2) ≤ χ ^ 2 * η * d :=
              mul_le_mul_of_nonneg_left hsumα (by positivity)
            nlinarith
        _ = X ^ (-(4 * χ * η)) * X ^ (-(χ ^ 2 * η * (∑ h : Fin ct.H, (α.1 h : ℝ)))) *
              X ^ (-(χ ^ 2 * η * (α.2 : ℝ))) := by
            rw [Real.rpow_add hX0, Real.rpow_add hX0]
        _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left i1 (by positivity)) i2 (by positivity)
            (mul_nonneg (by positivity) (inv_nonneg.2 hp1.le))
    · rw [hdcoeq]
      have i1 : (∏ h : Fin ct.H, ((ct.R h : ℝ) ^ (α.1 h)))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hprod1
      have i2 : ((ct.Y : ℝ) ^ α.2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hY1
      have i3 : X ^ (-(4 * χ * η)) ≤ 1 / 2 := by
        have h2 := H2 ν hn2
        have : X ^ (-(4 * χ * η)) ≤ X ^ (-(4 * χ * ηs)) := hrp _ _ (by
          have := mul_le_mul_of_nonneg_left hηs_le (by positivity : (0 : ℝ) ≤ 4 * χ); linarith)
        have h2' : X ^ (-(4 * χ * ηs)) ≤ 1 / 2 := by
          rw [Real.rpow_neg hX0.le, one_div]; exact inv_anti₀ (by norm_num) h2
        exact this.trans h2'
      have h0 : 0 ≤ X ^ (-(4 * χ * η)) := by positivity
      calc X ^ (-(4 * χ * η)) * (∏ h : Fin ct.H, ((ct.R h : ℝ) ^ (α.1 h)))⁻¹ * ((ct.Y : ℝ) ^ α.2)⁻¹
          ≤ X ^ (-(4 * χ * η)) * 1 * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left i1 h0) i2 (inv_nonneg.2 hp2.le) (by positivity)
        _ ≤ 1 / 2 := by linarith
  -- assemble
  refine ⟨fun α hα => ⟨lt_of_lt_of_le (by positivity) (hdco α hα).1, (hdco α hα).2⟩, ?_⟩
  set K := (ct.monos hh).card with hK
  have hceil : ∀ α ∈ ct.monos hh, (⌈4 / ct.dco hh α⌉₊ : ℝ) ≤ 8 * X ^ (cχ * η) := by
    intro α hα
    obtain ⟨hl, hu⟩ := hdco α hα
    have hpos : 0 < ct.dco hh α := lt_of_lt_of_le (by positivity) hl
    have hge : (2 : ℝ)⁻¹ ≤ 4 / ct.dco hh α := by
      rw [le_div_iff₀ hpos]; linarith
    refine (Nat.ceil_le_two_mul hge).trans ?_
    have : 4 / ct.dco hh α ≤ 4 * X ^ (cχ * η) := by
      rw [div_le_iff₀ hpos]
      have e : X ^ (cχ * η) * X ^ (-(cχ * η)) = 1 := by rw [← Real.rpow_add hX0]; simp
      have hX' : 0 ≤ X ^ (cχ * η) := by positivity
      calc (4 : ℝ) = 4 * (X ^ (cχ * η) * X ^ (-(cχ * η))) := by rw [e]; ring
        _ ≤ 4 * (X ^ (cχ * η) * ct.dco hh α) := by gcongr
        _ = 4 * X ^ (cχ * η) * ct.dco hh α := by ring
    linarith
  have hB1 : (1 : ℝ) ≤ 8 * X ^ (cχ * η) := by
    have := Real.one_le_rpow hX1 (by positivity : 0 ≤ cχ * η); linarith
  have hprodC : ∏ α ∈ ct.monos hh, (⌈4 / ct.dco hh α⌉₊ : ℝ) ≤ (8 * X ^ (cχ * η)) ^ Kmax := by
    calc ∏ α ∈ ct.monos hh, (⌈4 / ct.dco hh α⌉₊ : ℝ) ≤ ∏ _α ∈ ct.monos hh, 8 * X ^ (cχ * η) :=
          Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) hceil
      _ = (8 * X ^ (cχ * η)) ^ K := by simp [hK]
      _ ≤ _ := pow_le_pow_right₀ hB1 hcard
  have h2K : (2 : ℝ) ^ (K + 1) ≤ 2 ^ (Kmax + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hXK : (X ^ (cχ * η)) ^ Kmax ≤ X ^ (η * τ / 8) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hX0.le]
    refine hrp _ _ ?_
    have := mul_le_mul_of_nonneg_left hcK hη0.le
    nlinarith
  have h16 : (16 : ℝ) ^ (Kmax + 1) ≤ X ^ (η * τ / 8) := by
    refine (H3 ν hn3).trans (hrp _ _ ?_)
    have := mul_le_mul_of_nonneg_right hηs_le hτ.le
    linarith
  have hG : X ^ (η / 4) ≤ (ct.G hh : ℝ) := by
    have h1 := H1 ν hn1
    have h1' : 2 ≤ X ^ (η / 4) := h1.trans (hrp _ _ (by linarith))
    have e2 : X ^ (η / 2 / 1) - 1 < (ct.G hh : ℝ) := by
      show X ^ (η / 2 / 1) - 1 < ((⌊X ^ (ct.η hh / 2)⌋₊ : ℕ) : ℝ)
      rw [div_one]; exact Nat.sub_one_lt_floor _
    have e3 : X ^ (η / 2 / 1) = X ^ (η / 4) * X ^ (η / 4) := by
      rw [← Real.rpow_add hX0]; ring_nf
    nlinarith
  have hGτ : X ^ (η * τ / 4) ≤ (ct.G hh : ℝ) ^ τ := by
    calc X ^ (η * τ / 4) = (X ^ (η / 4)) ^ τ := by rw [← Real.rpow_mul hX0.le]; ring_nf
      _ ≤ _ := Real.rpow_le_rpow (by positivity) hG hτ.le
  calc (2 : ℝ) ^ (K + 1) * ∏ α ∈ ct.monos hh, (⌈4 / ct.dco hh α⌉₊ : ℝ)
      ≤ 2 ^ (Kmax + 1) * (8 * X ^ (cχ * η)) ^ Kmax := by gcongr
    _ = 2 * 16 ^ Kmax * (X ^ (cχ * η)) ^ Kmax := by
        rw [mul_pow, pow_succ, show (16 : ℝ) = 2 * 8 by norm_num, mul_pow]; ring
    _ ≤ 16 ^ (Kmax + 1) * (X ^ (cχ * η)) ^ Kmax := by
        rw [pow_succ]
        have h1 : (0 : ℝ) ≤ 16 ^ Kmax * (X ^ (cχ * η)) ^ Kmax := by positivity
        nlinarith
    _ ≤ 16 ^ (Kmax + 1) * X ^ (η * τ / 8) := mul_le_mul_of_nonneg_left hXK (by positivity)
    _ ≤ X ^ (η * τ / 8) * X ^ (η * τ / 8) := by gcongr
    _ = X ^ (η * τ / 4) := by rw [← Real.rpow_add hX0]; ring_nf
    _ ≤ _ := hGτ


set_option maxHeartbeats 1000000 in
/-- INT `claim_eq9_tweyl` for the pair: off the exceptional event (7) of label 1, the conditional
mean of the moved distinguished phase under the draw law (8) of either label is power-small
(uniformly in `k₁, k₂ ∈ [K, 2K)`). -/
theorem claimP_eq9_tweyl (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : 3 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ) (u : ℝ)
    (hu : 0 < u) :
    PRegime b P (fun pp => ForBandsP b P u pp (fun pcs => ∃ θ : ℝ, 0 < θ ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b u ν K → ∀ (hh : Fin (pcs ν K).base.H) (M p : ℕ)
        (c z k : ℤ) (k1 k2 : ℕ) (lb : Bool), k1 ∈ (pcs ν K).kbox → k2 ∈ (pcs ν K).kbox →
        ¬ claimP_eq9_exc (pcs ν K) hh M (kOf k1 k2 false) z k →
        claimP_eq9_tsG (pcs ν K).base (((pcs ν K).lab (kOf k1 k2 lb)).dlaw hh M p c) hh M z
          ((k : ℝ) / ((pcs ν K).b : ℝ) ^ (pcs ν K).base.B) (Pk (pcs ν K).P (kOf k1 k2 false))
          ≤ C * (pcs ν K).Xr ^ (-θ))) := by
  obtain ⟨Cw, Kw, hCw, hKw, HW⟩ := claimP_eq9_weylstepU P.natDegree hd
  set τ : ℝ := 1 / (400 * (Kw + 1)) with hτdef
  have hτ : 0 < τ := by positivity
  have hτK : 2 * τ * Kw ≤ 1 / 100 := by
    rw [hτdef, show 2 * (1 / (400 * (Kw + 1))) * Kw = Kw / (200 * (Kw + 1)) by field_simp; ring,
      div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  refine pregime_mono (pregime_and (claimP_eq9_basic2 b P)
    (pregime_and (claimP_eq9_widths b hb P hd u hu τ hτ) (claim_L_growth_P b hb P hd u hu))) ?_
  rintro pp ⟨⟨hη, hη', hχ, hχ1⟩, hwid, hLg⟩ ν1 bands hbands
  obtain ⟨νw, HWd⟩ := hwid ν1 bands hbands
  obtain ⟨θY, hθY, νY, HY⟩ := hLg ν1 bands hbands 1 one_pos
  -- G large
  obtain ⟨n1, H1⟩ := claim_eq9_tend b hb (θY / 4) (by positivity) (max 2 ((Cw + 1) ^ (25 : ℕ)))
  obtain ⟨n2, H2⟩ := claim_eq9_tend b hb (θY / 4) (by positivity) (2 ^ (1 / (2 * τ)) + 2)
  obtain ⟨n3, H3⟩ := claim_eq9_tend b hb (θY / 4) (by positivity) 2
  refine ⟨τ * (θY / 4), by positivity, 1, by norm_num, max (max νw νY) (max (max n1 n2) (max n3 1)),
    fun ν hν K hK => ?_⟩
  beta_reduce
  set pc : PCtx := ⟨b, P, pp.at b ν K, ν, K, bands ν K⟩ with hpc
  intro hh M p c z k k1 k2 lb hk1 hk2 hexc
  have hνw : νw ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hν
  have hνY : νY ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hν
  have hn1 : n1 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _)
    (le_max_right _ _))) hν
  have hn2 : n2 ≤ ν := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _)
    (le_max_right _ _))) hν
  have hn3 : n3 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
    (le_max_right _ _))) hν
  have hν1 : 1 ≤ ν := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
    (le_max_right _ _))) hν
  set lab : Ctx := pc.lab (kOf k1 k2 lb) with hlab
  set P1 : ℤ[X] := Pk P (kOf k1 k2 false) with hP1
  have hk1pos : 1 ≤ kOf k1 k2 false := by
    have h1 : K ≤ k1 := (Finset.mem_Ico.1 hk1).1
    have := Kok_one_le hb hu hK
    show 1 ≤ k1; omega
  have hP1d : P1.natDegree = P.natDegree := by
    rw [hP1, Pk, Polynomial.natDegree_comp, Polynomial.natDegree_C_mul_X _ (by
      have : (1 : ℤ) ≤ (kOf k1 k2 false : ℤ) := by exact_mod_cast hk1pos
      omega), mul_one]
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  set X : ℝ := (b : ℝ) ^ ν with hXdef
  have hX1' : (1 : ℝ) < X := one_lt_pow₀ hb1 (by omega)
  have hX1 : (1 : ℝ) ≤ X := hX1'.le
  have hX0 : (0 : ℝ) < X := by linarith
  -- lower bound for G
  have hY : X ^ θY ≤ (pc.base.Y : ℝ) := by
    have h1 : X ^ θY ≤ (pc.base.L 1 : ℝ) := HY ν hνY K hK
    have h2 := claim_eq9_L_le_Y pc.base hb
    have h3 : 1 < X ^ θY := Real.one_lt_rpow hX1' hθY
    by_contra hlt
    push_neg at hlt
    have : max 1 (pc.base.Y : ℝ) < X ^ θY := max_lt h3 hlt
    have : (pc.base.L 1 : ℝ) ≤ max 1 (pc.base.Y : ℝ) := h2
    linarith
  have hθη : θY ≤ pc.base.η hh := by
    have hηH : pc.base.η pc.base.H ≤ pc.base.η hh := by
      unfold Ctx.η
      have : pc.base.pr.χ ^ (2 * pc.base.H) ≤ pc.base.pr.χ ^ (2 * (hh : ℕ)) :=
        pow_le_pow_of_le_one hχ.le hχ1 (by
          have h2 : (hh : ℕ) < pc.bd.H := hh.2
          show 2 * (hh : ℕ) ≤ 2 * pc.bd.H; omega)
      exact mul_le_mul_of_nonneg_right this hη.le
    have hYle : (pc.base.Y : ℝ) ≤ X ^ pc.base.η pc.base.H := by
      show ((⌊X ^ pc.base.η pc.base.H⌋₊ : ℕ) : ℝ) ≤ X ^ pc.base.η pc.base.H
      exact Nat.floor_le (by positivity)
    have : X ^ θY ≤ X ^ pc.base.η pc.base.H := hY.trans hYle
    have := (Real.rpow_le_rpow_left_iff hX1').1 this
    linarith
  set Gn := pc.base.G hh with hGn
  have hGX : X ^ (θY / 4) ≤ (Gn : ℝ) := by
    have e1 : X ^ (θY / 2) ≤ X ^ (pc.base.η hh / 2) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
    have e2 : X ^ (pc.base.η hh / 2) - 1 < (Gn : ℝ) := Nat.sub_one_lt_floor _
    have e3 : X ^ (θY / 2) = X ^ (θY / 4) * X ^ (θY / 4) := by rw [← Real.rpow_add hX0]; ring_nf
    have e4 := H3 ν hn3
    nlinarith
  have hG2 : 2 ≤ (Gn : ℝ) := le_trans (le_trans (le_max_left _ _) (H1 ν hn1)) hGX
  have hGpos : (0 : ℝ) < Gn := by linarith
  have hG1n : 1 ≤ Gn := by exact_mod_cast (by linarith : (1 : ℝ) ≤ Gn)
  have hGC : (Cw + 1) ^ (25 : ℕ) ≤ (Gn : ℝ) := le_trans (le_trans (le_max_right _ _) (H1 ν hn1)) hGX
  have hCw04 : Cw ≤ (Gn : ℝ) ^ (0.04 : ℝ) := by
    have : (Cw + 1) ≤ (Gn : ℝ) ^ (0.04 : ℝ) := by
      calc Cw + 1 = ((Cw + 1) ^ (25 : ℕ)) ^ (0.04 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
        _ ≤ _ := Real.rpow_le_rpow (by positivity) hGC (by norm_num)
    linarith
  set T : ℝ := (Gn : ℝ) ^ (2 * τ) with hT
  have hT2 : 2 ≤ T := by
    have h := H2 ν hn2
    have hGb : 2 ^ (1 / (2 * τ)) ≤ (Gn : ℝ) := by linarith
    calc (2 : ℝ) = (2 ^ (1 / (2 * τ))) ^ (2 * τ) := by
          rw [← Real.rpow_mul (by norm_num)]; field_simp; norm_num
      _ ≤ T := Real.rpow_le_rpow (by positivity) hGb (by positivity)
  have hTK : T ^ Kw ≤ (Gn : ℝ) ^ (0.01 : ℝ) := by
    rw [hT, ← Real.rpow_mul hGpos.le]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hCT : Cw * T ^ Kw ≤ (Gn : ℝ) ^ (0.05 : ℝ) := by
    calc Cw * T ^ Kw ≤ (Gn : ℝ) ^ (0.04 : ℝ) * (Gn : ℝ) ^ (0.01 : ℝ) :=
          mul_le_mul hCw04 hTK (by positivity) (by positivity)
      _ = _ := by rw [← Real.rpow_add hGpos]; norm_num
  have hG05 : (Gn : ℝ) ^ (0.05 : ℝ) ≤ Gn := by
    calc (Gn : ℝ) ^ (0.05 : ℝ) ≤ (Gn : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = Gn := Real.rpow_one _
  -- the Weyl step for every linear twist
  set κ : ℝ := (k : ℝ) / (b : ℝ) ^ pc.base.B with hκ
  set q : ℤ := pc.base.q hh M with hq
  have hweyl : ∀ θ : ℝ, ‖∑ t ∈ Finset.range Gn,
      Spec.e (κ * (((derivative P1).eval (z - q * t) : ℤ) : ℝ) + θ * t)‖ ≤ Gn / T := by
    intro θ
    refine (HW P1 hP1d Gn T κ z q hT2 ((hCT.trans hG05)) ?_ θ).le
    intro v hv1 hvC
    unfold claimP_eq9_exc at hexc
    push_neg at hexc
    have h1 := hexc v hv1 (hvC.trans hCT)
    have e : (v : ℝ) * k * (pc.base.q hh M : ℝ) ^ 2 *
        (((hasseDeriv 2 (derivative (Pk pc.P (kOf k1 k2 false)))).eval z : ℤ) : ℝ) /
          (pc.b : ℝ) ^ pc.base.B =
        v * (κ * (q : ℝ) ^ 2 * (((hasseDeriv 2 (derivative P1)).eval z : ℤ) : ℝ)) := by
      rw [hκ, hq]; ring
    rw [e] at h1
    refine lt_of_le_of_lt ?_ h1
    rw [div_le_iff₀ (by positivity), ← Real.rpow_natCast, ← Real.rpow_add hGpos]
    calc Cw * T ^ Kw ≤ (Gn : ℝ) ^ (0.05 : ℝ) := hCT
      _ ≤ (Gn : ℝ) ^ ((-(1.9 : ℝ)) + ((2 : ℕ) : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  -- sizes
  obtain ⟨hδ, hPw⟩ := HWd ν hνw K hK (kOf k1 k2 lb) hh
  set S := lab.monos hh with hS
  set w : ℕ → ℝ := fun t => ∏ α ∈ S, max 0 (1 - dist1 (lab.fco hh M p c α * t) / lab.dco hh α)
    with hw
  have hnorm := claim_eq9_normalizer S Gn hG1n (fun α => lab.fco hh M p c α) (fun α => lab.dco hh α)
    (fun α hα => ⟨(hδ α hα).1, by linarith [(hδ α hα).2]⟩)
  have htent := claim_eq9_tentsum' S Gn (fun α => lab.fco hh M p c α) (fun α => lab.dco hh α) hδ
    (fun t => κ * (((derivative P1).eval (z - q * t) : ℤ) : ℝ)) (Gn / T) hweyl
  set Z : ℝ := ∑ t ∈ Finset.range Gn, w t with hZ
  set W : ℝ := (2 : ℝ) ^ (S.card + 1) * ∏ α ∈ S, (⌈4 / lab.dco hh α⌉₊ : ℝ) with hW
  have hW0 : 0 < W := by
    rw [hW]
    refine mul_pos (by positivity) (Finset.prod_pos fun α hα => ?_)
    have := (hδ α hα).1
    exact_mod_cast Nat.ceil_pos.2 (by positivity)
  have hZpos : 0 < Z := by
    have : (Gn : ℝ) ≤ W * Z := hnorm
    by_contra h0; push_neg at h0; nlinarith
  have heq : claimP_eq9_tsG pc.base (lab.dlaw hh M p c) hh M z κ P1 =
      Z⁻¹ * ‖∑ t ∈ Finset.range Gn, ((w t : ℝ) : ℂ) *
        Spec.e (κ * (((derivative P1).eval (z - q * t) : ℤ) : ℝ))‖ := by
    unfold claimP_eq9_tsG
    rw [← abs_of_pos (inv_pos.2 hZpos), ← Real.norm_eq_abs, ← Complex.norm_real, ← norm_mul,
      Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    have hGl : lab.G hh = Gn := rfl
    simp only [Ctx.dlaw, Ctx.dwt, hw, hZ, hq, hGl, ← hS]
    push_cast
    ring
  change claimP_eq9_tsG pc.base (lab.dlaw hh M p c) hh M z κ P1 ≤ 1 * X ^ (-(τ * (θY / 4)))
  rw [heq, one_mul]
  have hfin : Z⁻¹ * ‖∑ t ∈ Finset.range Gn, ((w t : ℝ) : ℂ) *
      Spec.e (κ * (((derivative P1).eval (z - q * t) : ℤ) : ℝ))‖ ≤ (Gn : ℝ) ^ (-τ) := by
    calc _ ≤ Z⁻¹ * (Gn / T) := mul_le_mul_of_nonneg_left htent (by positivity)
      _ ≤ (W / Gn) * (Gn / T) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [inv_le_iff_one_le_mul₀ hZpos, div_mul_eq_mul_div, le_div_iff₀ hGpos]
          linarith [hnorm]
      _ = W / T := by field_simp
      _ ≤ (Gn : ℝ) ^ τ / T := by gcongr
      _ = (Gn : ℝ) ^ (-τ) := by
          rw [hT, div_eq_iff (by positivity), ← Real.rpow_add hGpos]; ring_nf
  refine hfin.trans ?_
  calc (Gn : ℝ) ^ (-τ) ≤ (X ^ (θY / 4)) ^ (-τ) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hGX (by linarith)
    _ = X ^ (-(τ * (θY / 4))) := by rw [← Real.rpow_mul hX0.le]; ring_nf



/-- transfer of a test on `(k₁, k₂, z_0, M)` keeping the joint law (stability only; INT
`claim_eq9_transferM` for the pair), at one scale. -/
theorem claimP_eq9_transferM_ct (pc : PCtx) (hb : 2 ≤ pc.b) (hη : 0 < pc.pr.η1)
    (hηΔ : pc.pr.η1 ≤ pc.base.Δ / 10) (hχ : 0 < pc.pr.χ) (hχ1 : pc.pr.χ ≤ 1)
    (c2 C2 : ℝ) (hC2 : 0 ≤ C2)
    (hst : ∀ (uu : Fin pc.H → ℕ → ℕ → ℕ → ℤ) (y : ℕ → ℕ → ℕ → ℤ),
        (∀ h M k1 k2, (|uu h M k1 k2| : ℝ) ≤ pc.Xr ^ (pc.base.Δ / 10)) →
        (∀ M k1 k2, (|y M k1 k2| : ℝ) ≤ pc.Xr ^ (pc.base.Δ / 10)) →
        ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox,
          ∑ x ∈ Finset.Ico (-(pc.Xn : ℤ)) (pc.xN + pc.Xn), ∑ M ∈ pc.base.Mset,
            |pc.Wext 1 (x + ∑ h : Fin pc.H, pc.base.q h M * uu h M k1 k2
                + (pc.base.Q : ℤ) * y M k1 k2) M k1 k2 - pc.Wext 1 x M k1 k2| / pc.Z 1 /
              ((pc.xN : ℝ) * pc.base.Mset.card * (pc.K : ℝ) ^ 2)
          ≤ C2 * pc.Xr ^ (-c2))
    (F : ℕ → ℕ → ℤ → ℕ → Prop) :
    ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ pc.xret, ∑ M ∈ pc.base.Mset, ∑ u ∈ pc.base.ubox,
      (if F k1 k2 ((x : ℤ) + ∑ h : Fin pc.H, pc.base.q h M * (u h : ℤ)) M then 0
        else pc.jw x M k1 k2 * ∏ h : Fin pc.H, ((pc.base.R h : ℝ))⁻¹) ≤
      (∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN, ∑ M ∈ pc.base.Mset,
        (if F k1 k2 (x : ℤ) M then 0 else pc.jw x M k1 k2)) + C2 * pc.Xr ^ (-c2) := by
  have hb1 : (1 : ℝ) ≤ pc.b := by exact_mod_cast (by omega : 1 ≤ pc.b)
  have hX1 : 1 ≤ pc.Xr := one_le_pow₀ hb1
  have hX0 : 0 ≤ pc.Xr := by linarith
  have hZ0 : 0 ≤ pc.Z 1 := pc.Z_nonneg 1
  set Dd : ℝ := (pc.xN : ℝ) * pc.base.Mset.card * (pc.K : ℝ) ^ 2 with hDd
  have hD0 : 0 ≤ Dd := by positivity
  have hjw : ∀ (x : ℤ) M k1 k2, pc.jw x M k1 k2 = pc.Wext 1 x M k1 k2 / pc.Z 1 / Dd :=
    fun x M k1 k2 => rfl
  have hW0 := claimP_eq9_Wext_nonneg pc
  have hWs : ∀ (x : ℤ) M k1 k2, pc.Wext 1 x M k1 k2 ≠ 0 → 0 ≤ x ∧ x < (pc.xN : ℤ) := by
    intro x M k1 k2 h
    unfold PCtx.Wext at h
    split_ifs at h with h1
    · exact h1
    · exact absurd rfl h
  set Kb : ℝ := (∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN, ∑ M ∈ pc.base.Mset,
        (if F k1 k2 (x : ℤ) M then 0 else pc.jw x M k1 k2)) + C2 * pc.Xr ^ (-c2) with hKb
  have hper : ∀ u ∈ pc.base.ubox, ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ pc.xret,
      ∑ M ∈ pc.base.Mset,
      (if F k1 k2 ((x : ℤ) + ∑ h : Fin pc.H, pc.base.q h M * (u h : ℤ)) M then 0
        else pc.jw x M k1 k2) ≤ Kb := by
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
    have hsplit : ∀ k1 k2 (x : ℕ) M,
        (if F k1 k2 ((x : ℤ) + S M) M then 0 else pc.jw x M k1 k2) ≤
        (if F k1 k2 ((x : ℤ) + S M) M then 0
          else pc.Wext 1 ((x : ℤ) + S M) M k1 k2 / pc.Z 1 / Dd)
        + |pc.Wext 1 ((x : ℤ) + S M) M k1 k2 - pc.Wext 1 x M k1 k2| / pc.Z 1 / Dd := by
      intro k1 k2 x M
      have hE : 0 ≤ |pc.Wext 1 ((x : ℤ) + S M) M k1 k2 - pc.Wext 1 x M k1 k2| / pc.Z 1 / Dd := by
        positivity
      split_ifs
      · linarith
      · rw [hjw, ← add_div, ← add_div]
        refine div_le_div_of_nonneg_right (div_le_div_of_nonneg_right ?_ hZ0) hD0
        have := le_abs_self (pc.Wext 1 x M k1 k2 - pc.Wext 1 ((x : ℤ) + S M) M k1 k2)
        rw [abs_sub_comm] at this
        linarith
    have hmain : ∀ k1 k2, ∑ x ∈ pc.xret, ∑ M ∈ pc.base.Mset,
        (if F k1 k2 ((x : ℤ) + S M) M then 0
          else pc.Wext 1 ((x : ℤ) + S M) M k1 k2 / pc.Z 1 / Dd)
        ≤ ∑ x ∈ Finset.range pc.xN, ∑ M ∈ pc.base.Mset,
            (if F k1 k2 (x : ℤ) M then 0 else pc.jw x M k1 k2) := by
      intro k1 k2
      rw [Finset.sum_comm]
      have h1 : ∀ M ∈ pc.base.Mset, ∑ x ∈ pc.xret,
          (if F k1 k2 ((x : ℤ) + S M) M then 0
            else pc.Wext 1 ((x : ℤ) + S M) M k1 k2 / pc.Z 1 / Dd)
          ≤ ∑ x ∈ Finset.range pc.xN, (if F k1 k2 (x : ℤ) M then 0 else pc.jw x M k1 k2) := by
        intro M _
        refine claim_eq9_shift _ (S M) pc.xN
          (fun z => if F k1 k2 z M then 0 else pc.Wext 1 z M k1 k2 / pc.Z 1 / Dd)
          (fun z => ?_) (fun z hz => ?_)
        · split_ifs
          · exact le_rfl
          · exact div_nonneg (div_nonneg (hW0 _ _ _ _) hZ0) hD0
        · split_ifs at hz with hF
          · exact absurd rfl hz
          · have : pc.Wext 1 z M k1 k2 ≠ 0 := by
              intro h0; apply hz; rw [h0]; simp
            exact hWs z M k1 k2 this
      refine (Finset.sum_le_sum h1).trans (le_of_eq ?_)
      exact Finset.sum_comm
    have herr : ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ pc.xret, ∑ M ∈ pc.base.Mset,
        |pc.Wext 1 ((x : ℤ) + S M) M k1 k2 - pc.Wext 1 x M k1 k2| / pc.Z 1 / Dd
        ≤ C2 * pc.Xr ^ (-c2) := by
      refine le_trans ?_ hst'
      refine Finset.sum_le_sum fun k1 _ => Finset.sum_le_sum fun k2 _ => ?_
      have hinj : Set.InjOn (fun x : ℕ => (x : ℤ)) ((pc.xret : Finset ℕ) : Set ℕ) := by
        intro x _ y _ h; simpa using h
      rw [← Finset.sum_image (f := fun z : ℤ => ∑ M ∈ pc.base.Mset,
        |pc.Wext 1 (z + S M) M k1 k2 - pc.Wext 1 z M k1 k2| / pc.Z 1 / Dd) hinj]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun z _ _ =>
        Finset.sum_nonneg fun M _ => by positivity)
      intro z hz
      simp only [Finset.mem_image, PCtx.xret, Finset.mem_Ico] at hz
      obtain ⟨x, ⟨h1, h2⟩, rfl⟩ := hz
      rw [Finset.mem_Ico]
      have : 2 * pc.b * pc.Xn ≤ pc.xN := by unfold PCtx.xN; nlinarith
      constructor <;> push_cast <;> omega
    calc _ ≤ ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ pc.xret, ∑ M ∈ pc.base.Mset,
          ((if F k1 k2 ((x : ℤ) + S M) M then 0
              else pc.Wext 1 ((x : ℤ) + S M) M k1 k2 / pc.Z 1 / Dd) +
            |pc.Wext 1 ((x : ℤ) + S M) M k1 k2 - pc.Wext 1 x M k1 k2| / pc.Z 1 / Dd) :=
          Finset.sum_le_sum fun k1 _ => Finset.sum_le_sum fun k2 _ =>
            Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun M _ => hsplit k1 k2 x M
      _ = _ + _ := by simp only [Finset.sum_add_distrib]
      _ ≤ _ := add_le_add (Finset.sum_le_sum fun k1 _ => Finset.sum_le_sum fun k2 _ =>
            hmain k1 k2) herr
  have hK0 : 0 ≤ Kb := by
    have h1 : 0 ≤ ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN,
        ∑ M ∈ pc.base.Mset, (if F k1 k2 (x : ℤ) M then 0 else pc.jw x M k1 k2) :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => by split_ifs <;> [exact le_rfl; exact pc.jw_nonneg _ _ _ _]
    have h2 : 0 ≤ C2 * pc.Xr ^ (-c2) := mul_nonneg hC2 (Real.rpow_nonneg hX0 _)
    exact add_nonneg h1 h2
  have hsumu := claimP_eq9_sumu pc
  have hP0 : 0 ≤ ∏ h : Fin pc.H, ((pc.base.R h : ℝ))⁻¹ :=
    Finset.prod_nonneg fun _ _ => inv_nonneg.2 (Nat.cast_nonneg _)
  calc _ = ∑ u ∈ pc.base.ubox, (∏ h : Fin pc.H, ((pc.base.R h : ℝ))⁻¹) *
          ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ pc.xret, ∑ M ∈ pc.base.Mset,
            (if F k1 k2 ((x : ℤ) + ∑ h : Fin pc.H, pc.base.q h M * (u h : ℤ)) M then 0
              else pc.jw x M k1 k2) := by
        rw [claimP_eq9_swap5]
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

/-- Section 5 transfer for tests on `(k₁, k₂, z_0, M)`, regime form. -/
theorem claimP_eq9_transferM (h_stability : claimP_stability)
    (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : 3 ≤ P.natDegree) (hlead : 0 < P.leadingCoeff)
    (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ) (u : ℝ) (hu : 0 < u) :
    PRegime b P (fun pp => ForBandsP b P u pp (fun pcs => ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b u ν K → ∀ F : ℕ → ℕ → ℤ → ℕ → Prop,
        ∑ k1 ∈ (pcs ν K).kbox, ∑ k2 ∈ (pcs ν K).kbox, ∑ x ∈ (pcs ν K).xret,
          ∑ M ∈ (pcs ν K).base.Mset, ∑ uu ∈ (pcs ν K).base.ubox,
            (if F k1 k2 ((x : ℤ) + ∑ h : Fin (pcs ν K).H, (pcs ν K).base.q h M * (uu h : ℤ)) M
              then 0 else (pcs ν K).jw x M k1 k2 *
                ∏ h : Fin (pcs ν K).H, (((pcs ν K).base.R h : ℝ))⁻¹) ≤
          (∑ k1 ∈ (pcs ν K).kbox, ∑ k2 ∈ (pcs ν K).kbox, ∑ x ∈ Finset.range (pcs ν K).xN,
            ∑ M ∈ (pcs ν K).base.Mset,
              (if F k1 k2 (x : ℤ) M then 0 else (pcs ν K).jw x M k1 k2)) +
            C * (pcs ν K).Xr ^ (-c))) := by
  refine pregime_mono (pregime_and (claimP_eq9_basic3 b P hd)
    (h_stability b hb P hd hlead γ hγ D u hu)) ?_
  rintro pp ⟨⟨hη, hηΔ, -, hχ, hχ1⟩, hst⟩ ν1 bands hbands
  obtain ⟨c2, hc2, C2, hC2, ν2, H2⟩ := hst ν1 bands hbands
  exact ⟨c2, hc2, C2, hC2, ν2, fun ν hν K hK F =>
    claimP_eq9_transferM_ct ⟨b, P, pp.at b ν K, ν, K, bands ν K⟩ hb hη hηΔ hχ hχ1
      c2 C2 hC2 (H2 ν hν K hK) F⟩

/-- OPEN (sorried, true): (5) for label 1 in the pair law with `c₁` fixed before `η₁, χ`
(INT `claim_eq9_eq5u`, derived there from `claim_eq9_eq5scale`, a copy of `claim_eq5_scale`
with `c₁ = min (1/40) (τ₀/2)`). `claimP_eq5` gives the same bound with `c₁` chosen after
`η₁, χ`, which is too weak for the exceptional set. -/
theorem claimP_eq9_eq5u (h_eq4 : claimP_eq4) (h_eq5 : claimP_eq5) (h_mass : claimP_mass)
    (h_stability : claimP_stability) (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : 3 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ) (u : ℝ)
    (hu : 0 < u) :
    ∀ m E, HaightOK P.natDegree m E → ∀ (a0 : ℝ → ℝ) (c0 : ℝ) (l' : ℕ),
      (∀ s : ℝ, 0 ≤ s → s ≤ 2 → lam P.natDegree ≤ a0 s ∧ a0 s ≤ 2 * lam P.natDegree ∧
        SepOKP P.natDegree m E (a0 s) c0 l' s) → 0 < c0 →
      ∀ CP, CPOKP b P CP → ∃ k0 : ℕ, ∀ k, k0 ≤ k → l' ≤ k → ∃ c1 : ℝ, 0 < c1 ∧
        ∃ η0 : ℝ, 0 < η0 ∧ ∀ η1 : ℝ, 0 < η1 → η1 < η0 → ∃ χ0 : ℝ, 0 < χ0 ∧ ∀ χ : ℝ, 0 < χ →
          χ < χ0 → ForBandsP b P u ⟨m, E, a0, k, CP, η1, χ⟩ (fun pcs => ∃ C : ℝ, 0 ≤ C ∧
            ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b u ν K → ∀ h < (pcs ν K).H, ∀ v : ℤ, v ≠ 0 →
              (|v| : ℝ) ≤ ((b : ℝ) ^ ν) ^ (0.01 : ℝ) →
              ‖∑ k1 ∈ (pcs ν K).kbox, ∑ k2 ∈ (pcs ν K).kbox, ∑ x ∈ Finset.range (pcs ν K).xN,
                ∑ M ∈ (pcs ν K).base.Mset, ((pcs ν K).jw x M k1 k2 : ℂ) *
                  Spec.e (v * ((pcs ν K).base.q h M : ℝ) ^ 2 *
                    (((hasseDeriv 2 (derivative (Pk P (kOf k1 k2 false)))).eval (x : ℤ) : ℤ) : ℝ) /
                      (b : ℝ) ^ (pcs ν K).base.B)‖
                ≤ C * ((b : ℝ) ^ ν) ^ (-c1)) :=
  claimP_eq5u_holds b hb P hd hlead γ hγ D u hu

set_option maxHeartbeats 4000000 in
/-- INT `claim_eq9_excmass` for the pair: the exceptional event (7) of label 1 at `z_0` has
power-small mass (transfer, union over `v ≤ G^{.05}`, Fejér majorant, uniform (5)). -/
theorem claimP_eq9_excmass (h_eq4 : claimP_eq4) (h_eq5 : claimP_eq5) (h_mass : claimP_mass)
    (h_stability : claimP_stability) (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : 3 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ) (u : ℝ)
    (hu : 0 < u) :
    PRegime b P (fun pp => ForBandsP b P u pp (fun pcs => ∃ θ : ℝ, 0 < θ ∧ ∃ ℓ1 : ℝ, 0 < ℓ1 ∧
      ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ1 → ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b u ν K →
        ∀ (hh : Fin (pcs ν K).base.H) (l m : ℤ), 1 ≤ |l| → |l| ≤ ((pcs ν K).L ℓ : ℤ) ^ 100 →
        m ≠ 0 → (|m| : ℝ) ≤ ((pcs ν K).base.Y : ℝ) ^ (0.001 : ℝ) →
        ∑ k1 ∈ (pcs ν K).kbox, ∑ k2 ∈ (pcs ν K).kbox, ∑ x ∈ (pcs ν K).xret,
          ∑ M ∈ (pcs ν K).base.Mset, ∑ uu ∈ (pcs ν K).base.ubox,
            (if claimP_eq9_exc (pcs ν K) hh M (kOf k1 k2 false)
                ((x : ℤ) + ∑ h : Fin (pcs ν K).base.H, (pcs ν K).base.q h M * (uu h : ℤ)) (m * l)
              then (pcs ν K).jw x M k1 k2 * ∏ h : Fin (pcs ν K).H, (((pcs ν K).base.R h : ℝ))⁻¹
              else 0) ≤
          C * (pcs ν K).Xr ^ (-θ))) := by
  intro mm E hE a0 c0 l' ha hc0 CP hCP
  obtain ⟨kA, HkA⟩ := claimP_eq9_eq5u h_eq4 h_eq5 h_mass h_stability b hb P hd hlead γ hγ D u hu
    mm E hE a0 c0 l' ha hc0 CP hCP
  obtain ⟨kB, HkB⟩ := pregime_and (claimP_eq9_basic2 b P)
    (pregime_and (claimP_eq9_transferM h_stability b hb P hd hlead γ hγ D u hu)
      (pregime_and (h_mass b hb P hd hlead γ hγ D u hu) (claim_L_growth_P b hb P hd u hu)))
    mm E hE a0 c0 l' ha hc0 CP hCP
  refine ⟨max kA kB, fun k hk hl => ?_⟩
  obtain ⟨c5, hc5, η5, hη5, H5⟩ := HkA k (le_of_max_le_left hk) hl
  obtain ⟨η6, hη6, H6⟩ := HkB k (le_of_max_le_right hk) hl
  refine ⟨min (min η5 η6) (c5 / 10), lt_min (lt_min hη5 hη6) (by positivity), fun η1 h1 h2 => ?_⟩
  obtain ⟨χ5, hχ5, G5⟩ := H5 η1 h1 (lt_of_lt_of_le h2 (le_trans (min_le_left _ _) (min_le_left _ _)))
  obtain ⟨χ6, hχ6, G6⟩ := H6 η1 h1
    (lt_of_lt_of_le h2 (le_trans (min_le_left _ _) (min_le_right _ _)))
  have hηc : η1 < c5 / 10 := lt_of_lt_of_le h2 (min_le_right _ _)
  refine ⟨min χ5 χ6, lt_min hχ5 hχ6, fun χ hχ hχ' => ?_⟩
  have g5 := G5 χ hχ (lt_of_lt_of_le hχ' (min_le_left _ _))
  obtain ⟨⟨hη, hη', hχp, hχ1⟩, htr, hms, hLg⟩ := G6 χ hχ (lt_of_lt_of_le hχ' (min_le_right _ _))
  intro ν1 bands hbands
  obtain ⟨C5, hC5, ν5, H5'⟩ := g5 ν1 bands hbands
  obtain ⟨ctr, hctr, Ctr, hCtr, νt, Ht⟩ := htr ν1 bands hbands
  obtain ⟨cm, hcm, Cm, hCm, νm, Hm⟩ := hms ν1 bands hbands
  obtain ⟨θY, hθY, νY, HY⟩ := hLg ν1 bands hbands 1 one_pos
  obtain ⟨n2, H2⟩ := claim_eq9_tend b hb (θY / 4) (by positivity) 16
  refine ⟨min (min ctr (c5 / 2)) (θY / 4), lt_min (lt_min hctr (by positivity)) (by positivity),
    1 / 1000, by norm_num, fun ℓ hℓ hℓ' => ?_⟩
  refine ⟨Ctr + 64 * (1 + Cm) + 4 * C5, by positivity,
    max (max (max νt νm) (max νY ν5)) (max n2 1), fun ν hν K hK => ?_⟩
  beta_reduce
  set pp : PPrm := ⟨mm, E, a0, k, CP, η1, χ⟩ with hpp
  set pc : PCtx := ⟨b, P, pp.at b ν K, ν, K, bands ν K⟩ with hpc
  intro hh l m hl1 hl2 hm hmY
  have hνt : νt ≤ ν := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _)
    (le_max_left _ _))) hν
  have hνm : νm ≤ ν := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _)
    (le_max_left _ _))) hν
  have hνY : νY ≤ ν := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
    (le_max_left _ _))) hν
  have hν5 : ν5 ≤ ν := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
    (le_max_left _ _))) hν
  have hn2' : n2 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν
  have hν1 : 1 ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hν
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  set X : ℝ := (b : ℝ) ^ ν with hXdef
  have hX1' : (1 : ℝ) < X := one_lt_pow₀ hb1 (by omega)
  have hX1 : (1 : ℝ) ≤ X := hX1'.le
  have hX0 : (0 : ℝ) < X := by linarith
  have hrp : ∀ e1 e2 : ℝ, e1 ≤ e2 → X ^ e1 ≤ X ^ e2 := fun e1 e2 he =>
    Real.rpow_le_rpow_of_exponent_le hX1 he
  have hY : X ^ θY ≤ (pc.base.Y : ℝ) := by
    have h1 : X ^ θY ≤ (pc.base.L 1 : ℝ) := HY ν hνY K hK
    have h2 := claim_eq9_L_le_Y pc.base hb
    have h3 : 1 < X ^ θY := Real.one_lt_rpow hX1' hθY
    by_contra hlt
    push_neg at hlt
    have : max 1 (pc.base.Y : ℝ) < X ^ θY := max_lt h3 hlt
    have : (pc.base.L 1 : ℝ) ≤ max 1 (pc.base.Y : ℝ) := h2
    linarith
  have hηH1 : pc.base.η pc.base.H ≤ η1 := by
    show χ ^ (2 * pc.base.H) * η1 ≤ η1
    have : χ ^ (2 * pc.base.H) ≤ 1 := pow_le_one₀ hχ.le hχ1
    nlinarith
  have hθη : θY ≤ pc.base.η hh := by
    have hηH : pc.base.η pc.base.H ≤ pc.base.η hh := by
      show χ ^ (2 * pc.base.H) * η1 ≤ χ ^ (2 * (hh : ℕ)) * η1
      have : χ ^ (2 * pc.base.H) ≤ χ ^ (2 * (hh : ℕ)) :=
        pow_le_pow_of_le_one hχ.le hχ1 (by
          have h2 : (hh : ℕ) < pc.bd.H := hh.2
          show 2 * (hh : ℕ) ≤ 2 * pc.bd.H; omega)
      exact mul_le_mul_of_nonneg_right this hη.le
    have hYle : (pc.base.Y : ℝ) ≤ X ^ pc.base.η pc.base.H := by
      show ((⌊X ^ pc.base.η pc.base.H⌋₊ : ℕ) : ℝ) ≤ X ^ pc.base.η pc.base.H
      exact Nat.floor_le (by positivity)
    have : X ^ θY ≤ X ^ pc.base.η pc.base.H := hY.trans hYle
    have := (Real.rpow_le_rpow_left_iff hX1').1 this
    linarith
  set η := pc.base.η hh with hηdef
  have hη1' : η ≤ η1 := by
    show χ ^ (2 * (hh : ℕ)) * η1 ≤ η1
    have : χ ^ (2 * (hh : ℕ)) ≤ 1 := pow_le_one₀ hχ.le hχ1
    nlinarith
  set Gn := pc.base.G hh with hGn
  have hGX : X ^ (θY / 4) ≤ (Gn : ℝ) := by
    have e1 : X ^ (θY / 2) ≤ X ^ (η / 2) := hrp _ _ (by linarith)
    have e2 : X ^ (η / 2) - 1 < (Gn : ℝ) := Nat.sub_one_lt_floor _
    have e3 : X ^ (θY / 2) = X ^ (θY / 4) * X ^ (θY / 4) := by rw [← Real.rpow_add hX0]; ring_nf
    have e4 := H2 ν hn2'
    nlinarith
  have hG16 : (16 : ℝ) ≤ Gn := (H2 ν hn2').trans hGX
  have hGpos : (0 : ℝ) < Gn := by linarith
  have hGup : (Gn : ℝ) ≤ X ^ (η / 2) := by
    show ((⌊X ^ (pc.base.η hh / 2)⌋₊ : ℕ) : ℝ) ≤ X ^ (η / 2)
    exact Nat.floor_le (by positivity)
  set kk : ℤ := m * l with hkk
  set δ : ℝ := (Gn : ℝ) ^ (-(1.9 : ℝ)) with hδdef
  set V : ℕ := ⌊(Gn : ℝ) ^ (0.05 : ℝ)⌋₊ with hV
  set θv : ℕ → ℕ → ℕ → ℕ → ℕ → ℝ := fun v k1 k2 x M => v * kk * (pc.base.q hh M : ℝ) ^ 2 *
    (((hasseDeriv 2 (derivative (Pk P (kOf k1 k2 false)))).eval (x : ℤ) : ℤ) : ℝ) /
      (pc.b : ℝ) ^ pc.base.B with hθv
  have hjw0 : ∀ (x : ℤ) M k1 k2, 0 ≤ pc.jw x M k1 k2 := fun x M k1 k2 => pc.jw_nonneg x M k1 k2
  -- step 1: transfer
  have ht := Ht ν hνt K hK (fun k1 k2 z M => ¬ claimP_eq9_exc pc hh M (kOf k1 k2 false) z kk)
  simp only [ite_not] at ht
  -- step 2: union over v
  have hunion : ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN, ∑ M ∈ pc.base.Mset,
      (if claimP_eq9_exc pc hh M (kOf k1 k2 false) (x : ℤ) kk then pc.jw x M k1 k2 else 0) ≤
      ∑ v ∈ Finset.Icc 1 V, ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN,
        ∑ M ∈ pc.base.Mset, (if dist1 (θv v k1 k2 x M) ≤ δ then pc.jw x M k1 k2 else 0) := by
    rw [← claimP_eq9_swap5]
    refine Finset.sum_le_sum fun k1 _ => Finset.sum_le_sum fun k2 _ =>
      Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun M _ => ?_
    have hnn : ∀ v ∈ Finset.Icc 1 V,
        0 ≤ (if dist1 (θv v k1 k2 x M) ≤ δ then pc.jw x M k1 k2 else 0) :=
      fun v _ => by split_ifs <;> [exact hjw0 _ _ _ _; exact le_rfl]
    split_ifs with hex
    · obtain ⟨v, hv1, hvG, hdv⟩ := hex
      have hvV : v ∈ Finset.Icc 1 V := Finset.mem_Icc.2 ⟨hv1, Nat.le_floor hvG⟩
      refine le_trans ?_ (Finset.single_le_sum hnn hvV)
      have : dist1 (θv v k1 k2 x M) ≤ δ := by simpa [hθv] using hdv
      rw [if_pos this]
    · exact Finset.sum_nonneg hnn
  -- the mass
  have hW : ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN, ∑ M ∈ pc.base.Mset,
      pc.jw x M k1 k2 ≤ 1 + Cm := by
    have hm1 : |∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN,
        ∑ M ∈ pc.base.Mset, pc.jw x M k1 k2 - 1| ≤ Cm * X ^ (-cm) := (Hm ν hνm K hK).1
    have hXc : X ^ (-cm) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hX1 (by linarith)
    have := le_abs_self (∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN,
        ∑ M ∈ pc.base.Mset, pc.jw x M k1 k2 - 1)
    have : Cm * X ^ (-cm) ≤ Cm := mul_le_of_le_one_right hCm hXc
    linarith
  -- size of the multipliers
  have hk : (|kk| : ℝ) ≤ X ^ (0.101 * η1) := by
    have hYa : (pc.base.Y : ℝ) ≤ X ^ η1 := by
      have : (pc.base.Y : ℝ) ≤ X ^ pc.base.η pc.base.H := by
        show ((⌊X ^ pc.base.η pc.base.H⌋₊ : ℕ) : ℝ) ≤ X ^ pc.base.η pc.base.H
        exact Nat.floor_le (by positivity)
      exact this.trans (hrp _ _ hηH1)
    have hm' : (|m| : ℝ) ≤ X ^ (0.001 * η1) := by
      refine hmY.trans ?_
      calc ((pc.base.Y : ℝ)) ^ (0.001 : ℝ) ≤ (X ^ η1) ^ (0.001 : ℝ) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hYa (by norm_num)
        _ = X ^ (0.001 * η1) := by rw [← Real.rpow_mul hX0.le]; ring_nf
    have hL := claim_eq9_L_le pc.base hb ℓ hℓ.le hη hχp hχ1
    have hl' : (|l| : ℝ) ≤ X ^ (0.1 * η1) := by
      have h1 : (|l| : ℝ) ≤ ((pc.base.L ℓ : ℝ)) ^ 100 := by
        have : ((|l| : ℤ) : ℝ) ≤ (((pc.base.L ℓ : ℤ) ^ 100 : ℤ) : ℝ) := by exact_mod_cast hl2
        push_cast at this; exact this
      refine h1.trans ?_
      calc ((pc.base.L ℓ : ℝ)) ^ 100 ≤ (X ^ (ℓ * η1)) ^ (100 : ℕ) :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hL 100
        _ = X ^ (ℓ * η1 * 100) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hX0.le]; norm_cast
        _ ≤ X ^ (0.1 * η1) := hrp _ _ (by
            have := mul_le_mul_of_nonneg_right hℓ'.le hη.le; linarith)
    rw [hkk]; push_cast
    rw [abs_mul]
    calc |(m : ℝ)| * |(l : ℝ)| ≤ X ^ (0.001 * η1) * X ^ (0.1 * η1) :=
          mul_le_mul hm' hl' (abs_nonneg _) (by positivity)
      _ = X ^ (0.101 * η1) := by rw [← Real.rpow_add hX0]; ring_nf
  -- step 3: the Fejér majorant for each v
  set H : ℕ := ⌊(Gn : ℝ) ^ (1.9 : ℝ) / 16⌋₊ with hHdef
  have hG1 : (1 : ℝ) ≤ Gn := by linarith
  have hG19 : (Gn : ℝ) ≤ (Gn : ℝ) ^ (1.9 : ℝ) := by
    calc (Gn : ℝ) = (Gn : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hG1 (by norm_num)
  have hGp : 0 < (Gn : ℝ) ^ (1.9 : ℝ) := by positivity
  have hHlt : (Gn : ℝ) ^ (1.9 : ℝ) / 16 < H + 1 := Nat.lt_floor_add_one _
  have hHle : (H : ℝ) ≤ (Gn : ℝ) ^ (1.9 : ℝ) / 16 := Nat.floor_le (by positivity)
  have hδinv : δ = ((Gn : ℝ) ^ (1.9 : ℝ))⁻¹ := by rw [hδdef, Real.rpow_neg hGpos.le]
  have hδH : δ ≤ 1 / (8 * ((H : ℝ) + 1)) := by
    rw [hδinv, inv_eq_one_div, div_le_div_iff₀ hGp (by positivity)]
    linarith
  have hstep3 : ∀ v ∈ Finset.Icc 1 V, ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox,
      ∑ x ∈ Finset.range pc.xN, ∑ M ∈ pc.base.Mset,
      (if dist1 (θv v k1 k2 x M) ≤ δ then pc.jw x M k1 k2 else 0) ≤
      64 * (1 + Cm) * δ + 4 * (C5 * X ^ (-c5)) := by
    intro v hv
    have hv1 : 1 ≤ v := (Finset.mem_Icc.1 hv).1
    have hvV : v ≤ V := (Finset.mem_Icc.1 hv).2
    set S := pc.kbox ×ˢ (pc.kbox ×ˢ (Finset.range pc.xN ×ˢ pc.base.Mset)) with hS
    have hε : ∀ r : ℤ, r ≠ 0 → |r| ≤ H →
        ‖∑ p ∈ S, ((pc.jw p.2.2.1 p.2.2.2 p.1 p.2.1 : ℝ) : ℂ) *
          DigitSums.ErdosTuran.e (r * θv v p.1 p.2.1 p.2.2.1 p.2.2.2)‖ ≤ C5 * X ^ (-c5) := by
      intro r hr hrH
      have hl0 : l ≠ 0 := by rintro rfl; simp at hl1
      have hne : r * (v : ℤ) * kk ≠ 0 :=
        mul_ne_zero (mul_ne_zero hr (by exact_mod_cast (by omega : v ≠ 0)))
          (mul_ne_zero hm hl0)
      have hsz : |(((r * (v : ℤ) * kk : ℤ)) : ℝ)| ≤ X ^ (0.01 : ℝ) := by
        have hr' : (|r| : ℝ) ≤ (Gn : ℝ) ^ (1.9 : ℝ) := by
          have : (|r| : ℝ) ≤ (H : ℝ) := by exact_mod_cast hrH
          linarith
        have hv' : (v : ℝ) ≤ (Gn : ℝ) ^ (0.05 : ℝ) := by
          have : (v : ℝ) ≤ (V : ℝ) := by exact_mod_cast hvV
          exact this.trans (Nat.floor_le (by positivity))
        have hG195 : (Gn : ℝ) ^ (1.9 : ℝ) * (Gn : ℝ) ^ (0.05 : ℝ) ≤ X ^ (0.975 * η1) := by
          rw [← Real.rpow_add hGpos]
          calc (Gn : ℝ) ^ ((1.9 : ℝ) + 0.05) ≤ (X ^ (η / 2)) ^ ((1.9 : ℝ) + 0.05) :=
                Real.rpow_le_rpow hGpos.le hGup (by norm_num)
            _ = X ^ (0.975 * η) := by rw [← Real.rpow_mul hX0.le]; ring_nf
            _ ≤ X ^ (0.975 * η1) := hrp _ _ (by linarith)
        have e : |(((r * (v : ℤ) * kk : ℤ)) : ℝ)| = |(r : ℝ)| * (v : ℝ) * |(kk : ℝ)| := by
          push_cast; rw [abs_mul, abs_mul, Nat.abs_cast]
        rw [e]
        calc |(r : ℝ)| * (v : ℝ) * |(kk : ℝ)| ≤ (Gn : ℝ) ^ (1.9 : ℝ) * (Gn : ℝ) ^ (0.05 : ℝ) *
              X ^ (0.101 * η1) :=
            mul_le_mul (mul_le_mul hr' hv' (Nat.cast_nonneg _) (by positivity)) hk (abs_nonneg _)
              (by positivity)
          _ ≤ X ^ (0.975 * η1) * X ^ (0.101 * η1) :=
              mul_le_mul_of_nonneg_right hG195 (by positivity)
          _ = X ^ (1.076 * η1) := by rw [← Real.rpow_add hX0]; ring_nf
          _ ≤ X ^ (0.01 : ℝ) := hrp _ _ (by linarith)
      have h5 := H5' ν hν5 K hK (hh : ℕ) hh.2 (r * (v : ℤ) * kk) hne hsz
      refine le_of_eq_of_le ?_ h5
      beta_reduce
      rw [hS]
      simp only [Finset.sum_product]
      refine congrArg norm (Finset.sum_congr rfl fun k1 _ => Finset.sum_congr rfl fun k2 _ =>
        Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun M _ => ?_)
      have harg : (r : ℝ) * θv v k1 k2 x M = ((r * (v : ℤ) * kk : ℤ) : ℝ) *
          (pc.base.q hh M : ℝ) ^ 2 *
          (((hasseDeriv 2 (derivative (Pk P (kOf k1 k2 false)))).eval (x : ℤ) : ℤ) : ℝ) /
            (b : ℝ) ^ pc.base.B := by
        simp only [hθv]; push_cast; ring
      (rw [← H4.pac_e_eq, harg]) <;> rfl
    have hfej := claim_eq9_fejer S (fun p => pc.jw p.2.2.1 p.2.2.2 p.1 p.2.1)
      (fun p => hjw0 _ _ _ _) (fun p => θv v p.1 p.2.1 p.2.2.1 p.2.2.2) H δ hδH
      (C5 * X ^ (-c5)) (by positivity) hε
    have hlhs : ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN, ∑ M ∈ pc.base.Mset,
        (if dist1 (θv v k1 k2 x M) ≤ δ then pc.jw x M k1 k2 else 0) =
        ∑ p ∈ S, (if δ < dist1 (θv v p.1 p.2.1 p.2.2.1 p.2.2.2) then 0
          else pc.jw p.2.2.1 p.2.2.2 p.1 p.2.1) := by
      rw [hS]
      simp only [Finset.sum_product]
      refine Finset.sum_congr rfl fun k1 _ => Finset.sum_congr rfl fun k2 _ =>
        Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun M _ => ?_
      by_cases hd : dist1 (θv v k1 k2 x M) ≤ δ
      · rw [if_pos hd, if_neg (not_lt.2 hd)]
      · rw [if_neg hd, if_pos (lt_of_not_ge hd)]
    have hWS : ∑ p ∈ S, pc.jw p.2.2.1 p.2.2.2 p.1 p.2.1 ≤ 1 + Cm := by
      rw [hS]
      simp only [Finset.sum_product]
      exact hW
    have hWS0 : 0 ≤ ∑ p ∈ S, pc.jw p.2.2.1 p.2.2.2 p.1 p.2.1 :=
      Finset.sum_nonneg fun p _ => hjw0 _ _ _ _
    rw [hlhs]
    refine hfej.trans ?_
    have hH1 : (0 : ℝ) < (H : ℝ) + 1 := by positivity
    have : 4 * (∑ p ∈ S, pc.jw p.2.2.1 p.2.2.2 p.1 p.2.1) / ((H : ℝ) + 1) ≤
        64 * (1 + Cm) * δ := by
      rw [div_le_iff₀ hH1, hδinv]
      have h1 : 4 * (∑ p ∈ S, pc.jw p.2.2.1 p.2.2.2 p.1 p.2.1) ≤ 4 * (1 + Cm) := by linarith
      have h2 : 4 * (1 + Cm) = 64 * (1 + Cm) * ((Gn : ℝ) ^ (1.9 : ℝ))⁻¹ *
          ((Gn : ℝ) ^ (1.9 : ℝ) / 16) := by field_simp; ring
      have h3 : 64 * (1 + Cm) * ((Gn : ℝ) ^ (1.9 : ℝ))⁻¹ * ((Gn : ℝ) ^ (1.9 : ℝ) / 16) ≤
          64 * (1 + Cm) * ((Gn : ℝ) ^ (1.9 : ℝ))⁻¹ * ((H : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left hHlt.le (by positivity)
      linarith
    linarith
  -- step 4: assemble
  have hsum4 : ∑ v ∈ Finset.Icc 1 V, ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox,
      ∑ x ∈ Finset.range pc.xN, ∑ M ∈ pc.base.Mset,
      (if dist1 (θv v k1 k2 x M) ≤ δ then pc.jw x M k1 k2 else 0) ≤
      (Gn : ℝ) ^ (0.05 : ℝ) * (64 * (1 + Cm) * δ + 4 * (C5 * X ^ (-c5))) := by
    refine (Finset.sum_le_sum hstep3).trans ?_
    rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    have : ((V + 1 - 1 : ℕ) : ℝ) ≤ (Gn : ℝ) ^ (0.05 : ℝ) := by
      rw [Nat.add_sub_cancel]; exact Nat.floor_le (by positivity)
    exact mul_le_mul_of_nonneg_right this (by rw [hδinv]; positivity)
  have hA : (Gn : ℝ) ^ (0.05 : ℝ) * δ ≤ X ^ (-(θY / 4)) := by
    rw [hδdef, ← Real.rpow_add hGpos]
    calc (Gn : ℝ) ^ ((0.05 : ℝ) + -(1.9 : ℝ)) ≤ (Gn : ℝ) ^ (-(1 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hG1 (by norm_num)
      _ ≤ (X ^ (θY / 4)) ^ (-(1 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hGX (by norm_num)
      _ = X ^ (-(θY / 4)) := by rw [← Real.rpow_mul hX0.le]; ring_nf
  have hB : (Gn : ℝ) ^ (0.05 : ℝ) * X ^ (-c5) ≤ X ^ (-(c5 / 2)) := by
    have : (Gn : ℝ) ^ (0.05 : ℝ) ≤ X ^ (0.025 * η1) := by
      calc (Gn : ℝ) ^ (0.05 : ℝ) ≤ (X ^ (η / 2)) ^ (0.05 : ℝ) :=
            Real.rpow_le_rpow hGpos.le hGup (by norm_num)
        _ = X ^ (0.025 * η) := by rw [← Real.rpow_mul hX0.le]; ring_nf
        _ ≤ X ^ (0.025 * η1) := hrp _ _ (by linarith)
    calc (Gn : ℝ) ^ (0.05 : ℝ) * X ^ (-c5) ≤ X ^ (0.025 * η1) * X ^ (-c5) :=
          mul_le_mul_of_nonneg_right this (by positivity)
      _ = X ^ (0.025 * η1 + -c5) := by rw [← Real.rpow_add hX0]
      _ ≤ X ^ (-(c5 / 2)) := hrp _ _ (by linarith)
  have hpow : ∀ e, min (min ctr (c5 / 2)) (θY / 4) ≤ e →
      X ^ (-e) ≤ X ^ (-min (min ctr (c5 / 2)) (θY / 4)) := fun e he => hrp _ _ (by linarith)
  have a1 := mul_le_mul_of_nonneg_left (hpow ctr (le_trans (min_le_left _ _) (min_le_left _ _))) hCtr
  have a2 := mul_le_mul_of_nonneg_left (hpow (θY / 4) (min_le_right _ _))
    (by positivity : (0 : ℝ) ≤ 64 * (1 + Cm))
  have a3 := mul_le_mul_of_nonneg_left (hpow (c5 / 2) (le_trans (min_le_left _ _) (min_le_right _ _)))
    (by positivity : (0 : ℝ) ≤ 4 * C5)
  have hht : ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ pc.xret, ∑ M ∈ pc.base.Mset,
      ∑ uu ∈ pc.base.ubox,
      (if claimP_eq9_exc pc hh M (kOf k1 k2 false)
          ((x : ℤ) + ∑ h : Fin pc.base.H, pc.base.q h M * (uu h : ℤ)) kk
        then pc.jw x M k1 k2 * ∏ h : Fin pc.H, ((pc.base.R h : ℝ))⁻¹ else 0) ≤
      (∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN, ∑ M ∈ pc.base.Mset,
        (if claimP_eq9_exc pc hh M (kOf k1 k2 false) (x : ℤ) kk then pc.jw x M k1 k2 else 0)) +
        Ctr * X ^ (-ctr) := ht
  refine hht.trans ?_
  have hC : (Gn : ℝ) ^ (0.05 : ℝ) * (64 * (1 + Cm) * δ + 4 * (C5 * X ^ (-c5))) =
      64 * (1 + Cm) * ((Gn : ℝ) ^ (0.05 : ℝ) * δ) +
        4 * C5 * ((Gn : ℝ) ^ (0.05 : ℝ) * X ^ (-c5)) := by
    ring
  have b1 := mul_le_mul_of_nonneg_left hA (by positivity : (0 : ℝ) ≤ 64 * (1 + Cm))
  have b2 := mul_le_mul_of_nonneg_left hB (by positivity : (0 : ℝ) ≤ 4 * C5)
  have := hunion.trans hsum4
  show _ ≤ (Ctr + 64 * (1 + Cm) + 4 * C5) * X ^ (-min (min ctr (c5 / 2)) (θY / 4))
  linarith

theorem claimP_eq9_tsG_le_one (pc : PCtx) (kk : ℕ) (hh : Fin pc.base.H) (M p : ℕ) (c z : ℤ)
    (κ : ℝ) (P1 : ℤ[X]) :
    claimP_eq9_tsG pc.base ((pc.lab kk).dlaw hh M p c) hh M z κ P1 ≤ 1 := by
  unfold claimP_eq9_tsG
  refine (norm_sum_le _ _).trans ?_
  have h1 : ∀ t ∈ Finset.range (pc.base.G hh), ‖(((pc.lab kk).dlaw hh M p c t : ℝ) : ℂ) *
      Spec.e (κ * (((derivative P1).eval (z - pc.base.q hh M * t) : ℤ) : ℝ))‖ =
      (pc.lab kk).dlaw hh M p c t := by
    intro t _
    rw [norm_mul, Complex.norm_real, H4.norm_e, mul_one,
      Real.norm_of_nonneg ((pc.lab kk).dlaw_nonneg hh M p c t)]
  rw [Finset.sum_congr rfl h1]
  exact claimP_eq9_dlaw_sum pc kk hh M p c

/-- the moved conditional means are power-small on average: from `claimP_eq9_tweyl` and
`claimP_eq9_excmass` (INT `claim_eq9_mixed_harm`, first part). -/
theorem claimP_eq9_moved (h_eq4 : claimP_eq4) (h_eq5 : claimP_eq5) (h_mass : claimP_mass)
    (h_stability : claimP_stability) (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : 3 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ) (u : ℝ)
    (hu : 0 < u) :
    PRegime b P (fun pp => ForBandsP b P u pp (fun pcs => ∃ θ : ℝ, 0 < θ ∧ ∃ ℓ1 : ℝ, 0 < ℓ1 ∧
      ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ1 → ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b u ν K →
      ∀ (hh : Fin (pcs ν K).base.H) (l m : ℤ), 1 ≤ |l| → |l| ≤ ((pcs ν K).L ℓ : ℤ) ^ 100 →
        m ≠ 0 → (|m| : ℝ) ≤ ((pcs ν K).base.Y : ℝ) ^ (0.001 : ℝ) →
        ∃ Λ : ℕ → ℕ → ℕ → ℕ → (Fin (pcs ν K).base.H → ℕ) → ℝ,
          (∀ (k1 k2 x M : ℕ) (uu : Fin (pcs ν K).base.H → ℕ) (lb : Bool) (p : ℕ) (c : ℤ),
            claimP_eq9_tsG (pcs ν K).base (((pcs ν K).lab (kOf k1 k2 lb)).dlaw hh M p c) hh M
              ((x : ℤ) + ∑ h : Fin (pcs ν K).base.H, (pcs ν K).base.q h M * (uu h : ℤ))
              (((m * l : ℤ) : ℝ) / ((pcs ν K).b : ℝ) ^ (pcs ν K).base.B)
              (Pk (pcs ν K).P (kOf k1 k2 false)) ≤ Λ k1 k2 x M uu) ∧
          ∑ k1 ∈ (pcs ν K).kbox, ∑ k2 ∈ (pcs ν K).kbox, ∑ x ∈ (pcs ν K).xret,
            ∑ M ∈ (pcs ν K).base.Mset, ∑ uu ∈ (pcs ν K).base.ubox,
              (pcs ν K).jw x M k1 k2 * (∏ h : Fin (pcs ν K).H, (((pcs ν K).base.R h : ℝ))⁻¹) *
                Λ k1 k2 x M uu
            ≤ C * (pcs ν K).Xr ^ (-θ))) := by
  refine pregime_mono (pregime_and (claimP_eq9_tweyl b hb P hd hlead γ hγ D u hu)
    (pregime_and (claimP_eq9_excmass h_eq4 h_eq5 h_mass h_stability b hb P hd hlead γ hγ D u hu)
      (h_mass b hb P hd hlead γ hγ D u hu))) ?_
  rintro pp ⟨htw, hex, hms⟩ ν1 bands hbands
  obtain ⟨θb, hθb, Cb, hCb, νb, HB⟩ := htw ν1 bands hbands
  obtain ⟨θc, hθc, ℓc, hℓc, HE⟩ := hex ν1 bands hbands
  obtain ⟨cm, hcm, Cm, hCm, νm, Hm⟩ := hms ν1 bands hbands
  refine ⟨min θb θc, lt_min hθb hθc, ℓc, hℓc, fun ℓ hℓ hℓ' => ?_⟩
  obtain ⟨Cc, hCc, νc, HC⟩ := HE ℓ hℓ hℓ'
  refine ⟨Cc + Cb * (1 + Cm), by positivity, max (max νb νc) νm,
    fun ν hν K hK hh l m hl1 hl2 hm hmY => ?_⟩
  have hνb : νb ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hν
  have hνc : νc ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hν
  have hνm : νm ≤ ν := le_trans (le_max_right _ _) hν
  set pc : PCtx := ⟨b, P, pp.at b ν K, ν, K, bands ν K⟩ with hpc
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
  set X : ℝ := (b : ℝ) ^ ν with hXdef
  have hX1 : (1 : ℝ) ≤ X := one_le_pow₀ hb1
  have hCbX : 0 ≤ Cb * X ^ (-θb) := by positivity
  set E : ℕ → ℕ → ℕ → ℕ → (Fin pc.base.H → ℕ) → Prop := fun k1 k2 x M uu =>
    k1 ∈ pc.kbox ∧ k2 ∈ pc.kbox ∧ ¬ claimP_eq9_exc pc hh M (kOf k1 k2 false)
      ((x : ℤ) + ∑ h : Fin pc.base.H, pc.base.q h M * (uu h : ℤ)) (m * l) with hE
  refine ⟨fun k1 k2 x M uu => if E k1 k2 x M uu then Cb * X ^ (-θb) else 1, ?_, ?_⟩
  · intro k1 k2 x M uu lb p c
    by_cases hEk : E k1 k2 x M uu
    · exact le_trans (HB ν hνb K hK hh M p c _ (m * l) k1 k2 lb hEk.1 hEk.2.1 hEk.2.2)
        (le_of_eq (if_pos hEk).symm)
    · exact le_trans (claimP_eq9_tsG_le_one pc _ hh M p c _ _ _) (le_of_eq (if_neg hEk).symm)
  · have hjw0 : ∀ (x : ℤ) M k1 k2, 0 ≤ pc.jw x M k1 k2 := fun x M k1 k2 => pc.jw_nonneg x M k1 k2
    have hP0 : 0 ≤ ∏ h : Fin pc.H, ((pc.base.R h : ℝ))⁻¹ :=
      Finset.prod_nonneg fun _ _ => inv_nonneg.2 (Nat.cast_nonneg _)
    have hpt : ∀ k1 ∈ pc.kbox, ∀ k2 ∈ pc.kbox, ∀ (x M : ℕ) (uu : Fin pc.base.H → ℕ),
        pc.jw x M k1 k2 * (∏ h : Fin pc.H, ((pc.base.R h : ℝ))⁻¹) *
          (if E k1 k2 x M uu then Cb * X ^ (-θb) else 1) ≤
        (if claimP_eq9_exc pc hh M (kOf k1 k2 false)
            ((x : ℤ) + ∑ h : Fin pc.base.H, pc.base.q h M * (uu h : ℤ)) (m * l)
          then pc.jw x M k1 k2 * ∏ h : Fin pc.H, ((pc.base.R h : ℝ))⁻¹ else 0) +
        Cb * X ^ (-θb) * (pc.jw x M k1 k2 * ∏ h : Fin pc.H, ((pc.base.R h : ℝ))⁻¹) := by
      intro k1 hk1 k2 hk2 x M uu
      have h0 : 0 ≤ pc.jw x M k1 k2 * ∏ h : Fin pc.H, ((pc.base.R h : ℝ))⁻¹ :=
        mul_nonneg (hjw0 _ _ _ _) hP0
      by_cases hex' : claimP_eq9_exc pc hh M (kOf k1 k2 false)
          ((x : ℤ) + ∑ h : Fin pc.base.H, pc.base.q h M * (uu h : ℤ)) (m * l)
      · have hnE : ¬ E k1 k2 x M uu := fun h => h.2.2 hex'
        rw [if_neg hnE, if_pos hex']
        nlinarith
      · have hEk : E k1 k2 x M uu := ⟨hk1, hk2, hex'⟩
        rw [if_pos hEk, if_neg hex']
        nlinarith
    have hsumu := claimP_eq9_sumu pc
    have h5 : ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ pc.xret, ∑ M ∈ pc.base.Mset,
        ∑ uu ∈ pc.base.ubox, pc.jw x M k1 k2 * ∏ h : Fin pc.H, ((pc.base.R h : ℝ))⁻¹ ≤
        1 + Cm := by
      have hm1 : |∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN,
          ∑ M ∈ pc.base.Mset, pc.jw x M k1 k2 - 1| ≤ Cm * X ^ (-cm) := (Hm ν hνm K hK).1
      have hsub : ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ pc.xret, ∑ M ∈ pc.base.Mset,
          ∑ uu ∈ pc.base.ubox, pc.jw x M k1 k2 * ∏ h : Fin pc.H, ((pc.base.R h : ℝ))⁻¹ ≤
          ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN,
            ∑ M ∈ pc.base.Mset, pc.jw x M k1 k2 := by
        refine Finset.sum_le_sum fun k1 _ => Finset.sum_le_sum fun k2 _ => ?_
        refine le_trans (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun M _ =>
          (show ∑ uu ∈ pc.base.ubox, pc.jw x M k1 k2 * ∏ h : Fin pc.H,
              ((pc.base.R h : ℝ))⁻¹ ≤ pc.jw x M k1 k2 by
            rw [← Finset.mul_sum]
            have := hjw0 x M k1 k2
            nlinarith)) ?_
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun x _ _ =>
          Finset.sum_nonneg fun M _ => hjw0 _ _ _ _
        intro x hx
        have : 2 * pc.b * pc.Xn ≤ pc.xN := by unfold PCtx.xN; nlinarith
        simp only [PCtx.xret, Finset.mem_Ico, Finset.mem_range] at hx ⊢
        omega
      have hXc : X ^ (-cm) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hX1 (by linarith)
      have := le_abs_self (∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN,
          ∑ M ∈ pc.base.Mset, pc.jw x M k1 k2 - 1)
      have : Cm * X ^ (-cm) ≤ Cm := mul_le_of_le_one_right hCm hXc
      linarith
    have hexc := HC ν hνc K hK hh l m hl1 hl2 hm hmY
    have hpow : ∀ e, min θb θc ≤ e → X ^ (-e) ≤ X ^ (-min θb θc) :=
      fun e he => Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
    have a1 := mul_le_mul_of_nonneg_left (hpow θc (min_le_right _ _)) hCc
    have a2 := mul_le_mul_of_nonneg_left (hpow θb (min_le_left _ _))
      (by positivity : (0 : ℝ) ≤ Cb * (1 + Cm))
    calc _ ≤ ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ pc.xret, ∑ M ∈ pc.base.Mset,
          ∑ uu ∈ pc.base.ubox,
          ((if claimP_eq9_exc pc hh M (kOf k1 k2 false)
              ((x : ℤ) + ∑ h : Fin pc.base.H, pc.base.q h M * (uu h : ℤ)) (m * l)
            then pc.jw x M k1 k2 * ∏ h : Fin pc.H, ((pc.base.R h : ℝ))⁻¹ else 0) +
          Cb * X ^ (-θb) * (pc.jw x M k1 k2 * ∏ h : Fin pc.H, ((pc.base.R h : ℝ))⁻¹)) :=
          Finset.sum_le_sum fun k1 hk1 => Finset.sum_le_sum fun k2 hk2 =>
            Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun M _ =>
              Finset.sum_le_sum fun uu _ => hpt k1 hk1 k2 hk2 x M uu
      _ = (∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ pc.xret, ∑ M ∈ pc.base.Mset,
            ∑ uu ∈ pc.base.ubox,
            (if claimP_eq9_exc pc hh M (kOf k1 k2 false)
                ((x : ℤ) + ∑ h : Fin pc.base.H, pc.base.q h M * (uu h : ℤ)) (m * l)
              then pc.jw x M k1 k2 * ∏ h : Fin pc.H, ((pc.base.R h : ℝ))⁻¹ else 0)) +
          Cb * X ^ (-θb) * ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ pc.xret, ∑ M ∈ pc.base.Mset,
            ∑ uu ∈ pc.base.ubox, pc.jw x M k1 k2 * ∏ h : Fin pc.H, ((pc.base.R h : ℝ))⁻¹ := by
          simp only [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ Cc * X ^ (-θc) + Cb * X ^ (-θb) * (1 + Cm) :=
          add_le_add hexc (mul_le_mul_of_nonneg_left h5 hCbX)
      _ ≤ (Cc + Cb * (1 + Cm)) * X ^ (-min θb θc) := by nlinarith

set_option maxHeartbeats 2000000 in
/-- the harmonics of the mixed phase at `ω ≠ 0` (INT `claim_eq9_mixed_harm`): from the draw
move `claimP_eq9_move` and `claimP_eq9_moved`. -/
theorem claimP_eq9_mixed_harm (h_eq4 : claimP_eq4) (h_eq5 : claimP_eq5) (h_mass : claimP_mass)
    (h_stability : claimP_stability) (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : 3 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ) (u : ℝ)
    (hu : 0 < u) :
    PRegime b P (fun pp => ForBandsP b P u pp (fun pcs => ∃ θ : ℝ, 0 < θ ∧ ∃ ℓ1 : ℝ, 0 < ℓ1 ∧
      ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ1 → ∀ Nmax : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
        ∀ K, Kok b u ν K → ∀ N ≤ Nmax, ∀ s : PSched (pcs ν K).H N, (pcs ν K).SchedOKP s →
        ∀ l n : ℤ, 1 ≤ |l| → |l| ≤ ((pcs ν K).L ℓ : ℤ) ^ 100 → 1 ≤ |n| →
        |n| ≤ ((pcs ν K).L ℓ : ℤ) ^ 100 → ∀ v ∈ (pcs ν K).base.endpts ℓ, ∀ i : Bool,
        ∀ ω : Fin N → Bool, (ω ≠ fun _ => false) → ∀ m : ℤ, m ≠ 0 →
        (|m| : ℝ) ≤ ((pcs ν K).base.Y : ℝ) ^ (0.001 : ℝ) →
          claimP_eq9_hsum (pcs ν K) s l n v i ω m ≤ C * (pcs ν K).Xr ^ (-θ))) := by
  refine pregime_mono (pregime_and (claimP_eq9_basic2 b P)
    (pregime_and (claimP_eq9_moved h_eq4 h_eq5 h_mass h_stability b hb P hd hlead γ hγ D u hu)
      (pregime_and (h_mass b hb P hd hlead γ hγ D u hu) (claim_L_growth_P b hb P hd u hu)))) ?_
  rintro pp ⟨⟨hη, hη', hχ, hχ1⟩, hmv, hms, hLg⟩ ν1 bands hbands
  obtain ⟨θc, hθc, ℓc, hℓc, HE⟩ := hmv ν1 bands hbands
  obtain ⟨cm, hcm, Cm, hCm, νm, Hm⟩ := hms ν1 bands hbands
  obtain ⟨θY, hθY, νY, HY⟩ := hLg ν1 bands hbands 1 one_pos
  obtain ⟨n2, H2⟩ := claim_eq9_tend b hb θY hθY 2
  refine ⟨min θc (θY / 2), lt_min hθc (by positivity), ℓc, hℓc, fun ℓ hℓ hℓ' Nmax => ?_⟩
  obtain ⟨Cc, hCc, νc, HC⟩ := HE ℓ hℓ hℓ'
  refine ⟨Cc + 4 * (1 + Cm), by positivity, max (max νc νm) (max νY (max n2 1)),
    fun ν hν K hK N hN s hs l n hl1 hl2 hn1 hn2 v hv i ω hω m hm hmY => ?_⟩
  have hνc : νc ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hν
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
  have hjw0 : ∀ (x : ℤ) M k1 k2, 0 ≤ pc.jw x M k1 k2 := fun x M k1 k2 => pc.jw_nonneg x M k1 k2
  have h5 : ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ pc.xret, ∑ M ∈ pc.base.Mset,
      pc.jw x M k1 k2 ≤ 1 + Cm := by
    have hm1 : |∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN,
        ∑ M ∈ pc.base.Mset, pc.jw x M k1 k2 - 1| ≤ Cm * X ^ (-cm) := (Hm ν hνm K hK).1
    have hsub : ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ pc.xret, ∑ M ∈ pc.base.Mset,
        pc.jw x M k1 k2 ≤ ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN,
          ∑ M ∈ pc.base.Mset, pc.jw x M k1 k2 := by
      refine Finset.sum_le_sum fun k1 _ => Finset.sum_le_sum fun k2 _ => ?_
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun x _ _ =>
        Finset.sum_nonneg fun M _ => hjw0 _ _ _ _
      intro x hx
      have : 2 * pc.b * pc.Xn ≤ pc.xN := by unfold PCtx.xN; nlinarith
      simp only [PCtx.xret, Finset.mem_Ico, Finset.mem_range] at hx ⊢
      omega
    have hXc : X ^ (-cm) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hX1 (by linarith)
    have := le_abs_self (∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN,
        ∑ M ∈ pc.base.Mset, pc.jw x M k1 k2 - 1)
    have : Cm * X ^ (-cm) ≤ Cm := mul_le_of_le_one_right hCm hXc
    linarith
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
  have hθη : ∀ hh : Fin pc.base.H, θY ≤ pc.base.η hh := by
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
    have : X ^ θY ≤ X ^ pc.base.η pc.base.H := hY.trans hYle
    have := (Real.rpow_le_rpow_left_iff hX1').1 this
    linarith
  have hG1 : ∀ hh : Fin pc.base.H, 1 ≤ pc.base.G hh := by
    intro hh
    show 1 ≤ ⌊X ^ (pc.base.η hh / 2)⌋₊
    refine Nat.le_floor ?_
    push_cast
    exact Real.one_le_rpow hX1 (by have := hθη hh; linarith)
  have hR1 : ∀ hh : Fin pc.base.H, 1 ≤ pc.base.R hh := by
    intro hh
    show 1 ≤ ⌊X ^ pc.base.η hh⌋₊
    refine Nat.le_floor ?_
    push_cast
    exact Real.one_le_rpow hX1 (by have := hθη hh; linarith)
  have h6 : ∀ hh : Fin pc.base.H, (pc.base.G hh : ℝ) / pc.base.R hh ≤ 2 * X ^ (-(θY / 2)) := by
    intro hh
    have hθη' := hθη hh
    set η := pc.base.η hh with hηdef
    have hXη2 : 2 ≤ X ^ η := hX2.trans (Real.rpow_le_rpow_of_exponent_le hX1 hθη')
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
  have HC' := fun hh : Fin pc.base.H => HC ν hνc K hK hh l m hl1 hl2 hm hmY
  choose Λ hΛ1 hΛ2 using HC'
  obtain ⟨hh, hmove⟩ := claimP_eq9_move pc hG1 hR1 s hs l n v i ω hω m Λ
    (fun hh k1 k2 x M uu lb p c => hΛ1 hh k1 k2 x M uu lb p c)
  have hpow : ∀ e, min θc (θY / 2) ≤ e → X ^ (-e) ≤ X ^ (-min θc (θY / 2)) :=
    fun e he => Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have a1 := mul_le_mul_of_nonneg_left (hpow θc (min_le_left _ _)) hCc
  have a3 := mul_le_mul_of_nonneg_left (hpow (θY / 2) (min_le_right _ _))
    (by positivity : (0 : ℝ) ≤ 4 * (1 + Cm))
  have hM0 : 0 ≤ ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ pc.xret, ∑ M ∈ pc.base.Mset,
      pc.jw x M k1 k2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => hjw0 _ _ _ _
  have herr : 2 * ((pc.base.G hh : ℝ) / pc.base.R hh) * ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox,
      ∑ x ∈ pc.xret, ∑ M ∈ pc.base.Mset, pc.jw x M k1 k2 ≤ 4 * (1 + Cm) * X ^ (-(θY / 2)) := by
    have := h6 hh
    have hGR : 0 ≤ (pc.base.G hh : ℝ) / pc.base.R hh := by positivity
    calc _ ≤ 2 * (2 * X ^ (-(θY / 2))) * (1 + Cm) := by gcongr
      _ = _ := by ring
  have hmain := le_trans hmove (add_le_add (hΛ2 hh) herr)
  change claimP_eq9_hsum pc s l n v i ω m ≤ (Cc + 4 * (1 + Cm)) * X ^ (-min θc (θY / 2))
  have hmain' : claimP_eq9_hsum pc s l n v i ω m ≤
      Cc * X ^ (-θc) + 4 * (1 + Cm) * X ^ (-(θY / 2)) := hmain
  nlinarith

theorem claimP_eq9_flat {β : Type*} [AddCommMonoid β] (pc : PCtx) {N : ℕ} (s : PSched pc.H N)
    (g : ℕ → ℕ → ℕ → ℕ → (Fin pc.base.H → ℕ) → (Fin N → ℕ) → (Fin N → ℕ) → β) :
    ∑ p ∈ pc.kbox ×ˢ (pc.kbox ×ˢ (pc.xret ×ˢ (pc.base.Mset ×ˢ (pc.base.ubox ×ˢ
        (pc.tbox s ×ˢ pc.tbox s))))),
      g p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2 =
    ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ pc.xret, ∑ M ∈ pc.base.Mset, ∑ u ∈ pc.base.ubox,
      ∑ t ∈ pc.tbox s, ∑ t' ∈ pc.tbox s, g k1 k2 x M u t t' := by
  simp only [Finset.sum_product]

set_option maxHeartbeats 2000000 in
/-- mixed test at `ω ≠ 0`, either label: Fejér majorant `claim_eq9_fejer` + harmonics
`claimP_eq9_mixed_harm` (INT `claim_eq9_mixed_path`). -/
theorem claimP_eq9_bnd_T3path (h_eq4 : claimP_eq4) (h_eq5 : claimP_eq5) (h_mass : claimP_mass)
    (h_stability : claimP_stability) : claimP_eq9_Est claimP_eq9_F5 := by
  intro b hb P hd hlead γ hγ D u hu
  refine pregime_mono (pregime_and
    (claimP_eq9_mixed_harm h_eq4 h_eq5 h_mass h_stability b hb P hd hlead γ hγ D u hu)
    (pregime_and (h_mass b hb P hd hlead γ hγ D u hu) (claim_L_growth_P b hb P hd u hu))) ?_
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
  · exact (claimP_eq9_smass_true pc s _ fun _ _ _ _ _ _ _ => Or.inl hω).trans hRHS0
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
  have hδ : claimP_eq9_Yq pc ≤ 1 / (8 * ((Hn : ℝ) + 1)) := by
    have h16 : (16 : ℝ) ≤ (pc.base.Y : ℝ) ^ (0.249 : ℝ) := by
      have := H2 ν hn2'
      calc (16 : ℝ) ≤ X ^ (0.249 * θY) := this
        _ = (X ^ θY) ^ (0.249 : ℝ) := by rw [← Real.rpow_mul hX0.le]; ring_nf
        _ ≤ _ := Real.rpow_le_rpow (by positivity) hY (by norm_num)
    have hH1 : (Hn : ℝ) + 1 ≤ 2 * (pc.base.Y : ℝ) ^ (0.001 : ℝ) := by linarith
    have hsplit : (pc.base.Y : ℝ) ^ (0.25 : ℝ) =
        (pc.base.Y : ℝ) ^ (0.249 : ℝ) * (pc.base.Y : ℝ) ^ (0.001 : ℝ) := by
      rw [← Real.rpow_add hY0]; norm_num
    have hq : claimP_eq9_Yq pc = ((pc.base.Y : ℝ) ^ (0.25 : ℝ))⁻¹ := by
      unfold claimP_eq9_Yq; rw [Real.rpow_neg hY0.le]; norm_num
    rw [hq, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, one_mul,
      hsplit]
    have hp : 0 < (pc.base.Y : ℝ) ^ (0.001 : ℝ) := by positivity
    nlinarith
  set θs : ℕ → ℕ → ℤ → ℕ → (Fin pc.H → ℕ) → (Fin N → ℕ) → (Fin N → ℕ) → ℝ :=
    fun k1 k2 x M u t t' => claimP_eq9_mphase pc s x M k1 k2 u t t' l n v i ω with hθs
  have h1 := claimP_eq9_smass_anti pc s
    (fun k1 k2 x M u t t' => claimP_eq9_Yq pc ≤ dist1 (θs k1 k2 x M u t t'))
    (fun k1 k2 x M u t t' => (ω = fun _ => false) ∨ claimP_eq9_T3 pc s x M k1 k2 u t t' l n v i ω)
    (fun k1 k2 x M u t t' h => Or.inr (Or.inr h))
  set PS := pc.kbox ×ˢ (pc.kbox ×ˢ (pc.xret ×ˢ (pc.base.Mset ×ˢ (pc.base.ubox ×ˢ
      (pc.tbox s ×ˢ pc.tbox s))))) with hPS
  set wp : ℕ × ℕ × ℕ × ℕ × (Fin pc.base.H → ℕ) × (Fin N → ℕ) × (Fin N → ℕ) → ℝ :=
    fun p => pc.lawW s p.2.2.1 p.2.2.2.1 p.1 p.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2
    with hwp
  set θp : ℕ × ℕ × ℕ × ℕ × (Fin pc.base.H → ℕ) × (Fin N → ℕ) × (Fin N → ℕ) → ℝ :=
    fun p => θs p.1 p.2.1 (p.2.2.1 : ℤ) p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2
    with hθp
  have h2 : claimP_eq9_smass pc s
      (fun k1 k2 x M u t t' => claimP_eq9_Yq pc ≤ dist1 (θs k1 k2 x M u t t')) ≤
      ∑ p ∈ PS, (if claimP_eq9_Yq pc < dist1 (θp p) then 0 else wp p) := by
    rw [hPS, claimP_eq9_flat pc s (fun k1 k2 x M u t t' =>
      if claimP_eq9_Yq pc < dist1 (θs k1 k2 (x : ℤ) M u t t') then 0
      else pc.lawW s x M k1 k2 u t t')]
    unfold claimP_eq9_smass
    refine Finset.sum_le_sum fun k1 _ => Finset.sum_le_sum fun k2 _ =>
      Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun M _ => Finset.sum_le_sum fun u _ =>
      Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun t' _ => ?_
    have hw := pc.lawW_nonneg s (x : ℤ) M k1 k2 u t t'
    by_cases ha : claimP_eq9_Yq pc ≤ dist1 (θs k1 k2 (x : ℤ) M u t t')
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
    unfold claimP_eq9_hsum
    rw [hPS, claimP_eq9_flat pc s (fun k1 k2 x M u t t' =>
      ((pc.lawW s x M k1 k2 u t t' : ℝ) : ℂ) *
        DigitSums.ErdosTuran.e (m * θs k1 k2 (x : ℤ) M u t t'))]
    simp only [H4.pac_e_eq, hθs]
    rfl
  have hfej := claim_eq9_fejer PS wp (fun p => pc.lawW_nonneg s _ _ _ _ _ _ _) θp Hn
    (claimP_eq9_Yq pc) hδ (C * X ^ (-θh)) (by positivity) hε
  have hW : ∑ p ∈ PS, wp p ≤ 1 + Cm := by
    have e : ∑ p ∈ PS, wp p = pc.lawMass s := by
      rw [hPS, claimP_eq9_flat pc s (fun k1 k2 x M u t t' => pc.lawW s x M k1 k2 u t t')]; rfl
    rw [e]
    refine (claimP_eq9_lawMass_le pc s hs).trans ?_
    have hjw0 : ∀ (x : ℤ) M k1 k2, 0 ≤ pc.jw x M k1 k2 := fun x M k1 k2 => pc.jw_nonneg x M k1 k2
    have hm1 : |∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN,
        ∑ M ∈ pc.base.Mset, pc.jw x M k1 k2 - 1| ≤ Cm * X ^ (-cm) := (Hm ν hνm K hK).1
    have hsub : ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ pc.xret, ∑ M ∈ pc.base.Mset,
        pc.jw x M k1 k2 ≤ ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN,
          ∑ M ∈ pc.base.Mset, pc.jw x M k1 k2 := by
      refine Finset.sum_le_sum fun k1 _ => Finset.sum_le_sum fun k2 _ => ?_
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun x _ _ =>
        Finset.sum_nonneg fun M _ => hjw0 _ _ _ _
      intro x hx
      have : 2 * pc.b * pc.Xn ≤ pc.xN := by unfold PCtx.xN; nlinarith
      simp only [PCtx.xret, Finset.mem_Ico, Finset.mem_range] at hx ⊢
      omega
    have hXc : X ^ (-cm) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hX1 (by linarith)
    have := le_abs_self (∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN,
        ∑ M ∈ pc.base.Mset, pc.jw x M k1 k2 - 1)
    have : Cm * X ^ (-cm) ≤ Cm := mul_le_of_le_one_right hCm hXc
    linarith
  have hHX : X ^ (0.001 * θY) ≤ (Hn : ℝ) + 1 := by
    calc X ^ (0.001 * θY) = (X ^ θY) ^ (0.001 : ℝ) := by rw [← Real.rpow_mul hX0.le]; ring_nf
      _ ≤ (pc.base.Y : ℝ) ^ (0.001 : ℝ) := Real.rpow_le_rpow (by positivity) hY (by norm_num)
      _ ≤ _ := hHlt.le
  have hW0 : 0 ≤ ∑ p ∈ PS, wp p := Finset.sum_nonneg fun p _ => pc.lawW_nonneg s _ _ _ _ _ _ _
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
  change claimP_eq9_F5 pc ℓ N s l n v i ω ≤ (4 * (1 + Cm) + 4 * C) * X ^ (-min θh (0.001 * θY))
  refine le_trans h1 (le_trans h2 (le_trans hfej ?_))
  nlinarith

/-! ## The claim -/

theorem claimP_eq9_holds (h_eq4 : claimP_eq4) (h_eq5 : claimP_eq5) (h_mass : claimP_mass)
    (h_stability : claimP_stability) : claimP_eq9 := by
  intro b hb P hd hlead γ hγ D u hu
  have e1 := claimP_eq9_bnd_T1 h_eq4 h_eq5 h_mass h_stability b hb P hd hlead γ hγ D u hu
  have e2 := claimP_eq9_bnd_T2 h_eq4 h_eq5 h_mass h_stability b hb P hd hlead γ hγ D u hu
  have e3 := claimP_eq9_bnd_T3same h_eq4 h_eq5 h_mass h_stability b hb P hd hlead γ hγ D u hu
  have e4 := claimP_eq9_bnd_T3lab h_eq4 h_eq5 h_mass h_stability b hb P hd hlead γ hγ D u hu
  have e5 := claimP_eq9_bnd_T3path h_eq4 h_eq5 h_mass h_stability b hb P hd hlead γ hγ D u hu
  refine pregime_mono (pregime_and (claimP_eq9_basic b P) (pregime_and e1 (pregime_and e2
    (pregime_and e3 (pregime_and e4 e5))))) ?_
  rintro pp ⟨⟨hη, hχ, hχ1⟩, h1, h2, h3, h4, h5⟩ ν1 bands hbands
  set pcs : ℕ → ℕ → PCtx := fun ν K => ⟨b, P, pp.at b ν K, ν, K, bands ν K⟩ with hpcs
  have hX : ∀ ν K, 1 ≤ (pcs ν K).Xr := fun ν K =>
    one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ b))
  have hall := claimP_eq9_bnd_max b u pcs hX _ _
    (claimP_eq9_bnd_max b u pcs hX _ _
      (claimP_eq9_bnd_max b u pcs hX _ _
        (claimP_eq9_bnd_max b u pcs hX _ _ (h1 ν1 bands hbands) (h2 ν1 bands hbands))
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
  exact claimP_eq9_step (pcs ν K) hb hη hχ hχ1 θ ℓ hθ hℓ hℓθ C hC Nmax hN s
    (fun l n a1 a2 a3 a4 v hv i ω => HC ν hν K hK N hN s hs l n a1 a2 a3 a4 v hv i ω)

example : type_of% @claimP_eq9_holds =
    (claimP_eq4 → claimP_eq5 → claimP_mass → claimP_stability → claimP_eq9) := rfl

end

end H4.IntP
