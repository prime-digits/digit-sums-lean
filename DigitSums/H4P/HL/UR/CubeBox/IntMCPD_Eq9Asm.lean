import DigitSums.H4P.HL.UR.CubeBox.IntMCPD_Eq9Count

/-!
# Duet D3 (20 Dec): `Eq9MCPP`, `d ≥ 3` — the tests (9) of the pair family split into seven

The pair family's tests (9) (`PMC.pass9PP`) run over the corners `(path ω, dilate i, offset ι)`;
the distinguished corner is `(0, false, lab0)`. A failing sample fails one of seven events
(G3-CORNERS §18, table of 15.3):

* `F1` — the single test `‖n a_{ω,i,ι}/V‖ ≥ Y^{-1/4}` (T1);
* `F2` — the base test `‖l V0 a_{0,false,lab0}/U‖ ≥ Y^{-1/4}` (T2);
* `F3` — the mixed test at the distinguished corner (public `T3same`);
* `F4` — the mixed test at a path `ω ≠ 0` (T3a, moved draws; public `T3path`);
* `F5` — the mixed test at path `0`, dilate `2` (T3b; public `T3lab`);
* `F6` — the mixed test at path `0`, dilate `1`, `ι ≠ lab0`, off the line `l/U + n/V = 0`
  (T3c off the line: lead `d a_d k₁^d (l/U + n/V)`, the public same-corner polynomial);
* `F7` — the same, ON the line `l/U + n/V = 0` (T3c on the line: the CHANGED test, where
  `labPG_diff`, `t3cBadK_holds`, `t3cGood_holds` apply).

PROVED here (port of `claimP_eq9_det`, `claimP_eq9_step`, `eq9_bnd_maxPU`, `eq9_bnd_monoPU`,
`eq9PU_of_bnds`, with the extra union over offsets `ι`, a factor `2^q`, and `η` (the offset
exponent of `FamOKP`) chosen after `ℓ`, `N_max` as in `Eq9MCPP`):
`PMC9.smass_union`, `PMC9.det`, `PMC9.step`, `eq9_bnd_maxMCPP`, `eq9_bnd_monoMCPP`,
**`eq9MCPP_of_bnds : (seven per-test bounds) → Eq9MCPP`**.
-/

open Finset Polynomial
open scoped Classical
set_option linter.unusedVariables false

namespace H4P.HL.UR.DC.IntMCP

open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.MultiCorner H4P.HL.UR.DC.IntMC
open H4 H4.Int H4.IntP H4.IntPU

noncomputable section

namespace PMC9

section tests

variable (pc : PCtx) {q : ℕ} (ρ : (Fin q → Bool) → ℤ) {N : ℕ} (s : PMSched pc.H N q)

/-- the slope `a_{ω,i,ι} = (Q_{k_i}(· + ρ_ι))'(z_ω)` of `PMC.pass9PP`. -/
def aPP (x : ℤ) (M k1 k2 : ℕ) (u : Fin pc.H → ℕ) (t t' : Fin N → ℕ) (ω : Fin N → Bool)
    (i : Bool) (ι : Fin q → Bool) : ℝ :=
  (((derivative (PMC.labC pc ρ (kOf k1 k2 i) ι).P).eval
    (pc.base.zc s.toSched x M u t t' ω) : ℤ) : ℝ)

/-- (T1) `‖n a_{ω,i,ι}/V‖ ≥ Y^{-1/4}`. -/
def T1 (x : ℤ) (M k1 k2 : ℕ) (u : Fin pc.H → ℕ) (t t' : Fin N → ℕ) (n : ℤ) (v : ℕ)
    (ω : Fin N → Bool) (i : Bool) (ι : Fin q → Bool) : Prop :=
  (pc.base.Y : ℝ) ^ (-(1 / 4 : ℝ)) ≤
    H4.dist1 (n * aPP pc ρ s x M k1 k2 u t t' ω i ι / (pc.b : ℝ) ^ v)

/-- (T2) `‖l V0 a_{0,false,lab0}/U‖ ≥ Y^{-1/4}`. -/
def T2 (ℓ : ℝ) (x : ℤ) (M k1 k2 : ℕ) (u : Fin pc.H → ℕ) (t t' : Fin N → ℕ) (l : ℤ) : Prop :=
  (pc.base.Y : ℝ) ^ (-(1 / 4 : ℝ)) ≤ H4.dist1 (l * (pc.b : ℝ) ^ pc.base.v0 ℓ *
    aPP pc ρ s x M k1 k2 u t t' (fun _ => false) false (lab0 q) / (pc.b : ℝ) ^ pc.base.B)

/-- (T3) the mixed test, excluded only at `(0, false, lab0)` on `l/U + n/V = 0`. -/
def T3 (x : ℤ) (M k1 k2 : ℕ) (u : Fin pc.H → ℕ) (t t' : Fin N → ℕ) (l n : ℤ) (v : ℕ)
    (ω : Fin N → Bool) (i : Bool) (ι : Fin q → Bool) : Prop :=
  (((ω = fun _ => false) ∧ i = false ∧ ι = lab0 q) ∧
      (l : ℝ) / (pc.b : ℝ) ^ pc.base.B + n / (pc.b : ℝ) ^ v = 0) ∨
    (pc.base.Y : ℝ) ^ (-(1 / 4 : ℝ)) ≤ H4.dist1
      (l * aPP pc ρ s x M k1 k2 u t t' (fun _ => false) false (lab0 q) / (pc.b : ℝ) ^ pc.base.B
        + n * aPP pc ρ s x M k1 k2 u t t' ω i ι / (pc.b : ℝ) ^ v)

/-- the exceptional line `l/U + n/V = 0`. -/
def OnLine (l n : ℤ) (v : ℕ) : Prop :=
  (l : ℝ) / (pc.b : ℝ) ^ pc.base.B + n / (pc.b : ℝ) ^ v = 0

theorem pass9PP_iff (ℓ : ℝ) (x : ℤ) (M k1 k2 : ℕ) (u : Fin pc.H → ℕ) (t t' : Fin N → ℕ) :
    PMC.pass9PP pc ρ s ℓ x M k1 k2 u t t' ↔ ∀ l n : ℤ, 1 ≤ |l| → |l| ≤ (pc.L ℓ : ℤ) ^ 100 →
      1 ≤ |n| → |n| ≤ (pc.L ℓ : ℤ) ^ 100 → ∀ v ∈ pc.base.endpts ℓ, ∀ ω : Fin N → Bool,
        ∀ i : Bool, ∀ ι : Fin q → Bool,
          T1 pc ρ s x M k1 k2 u t t' n v ω i ι ∧ T2 pc ρ s ℓ x M k1 k2 u t t' l ∧
            T3 pc ρ s x M k1 k2 u t t' l n v ω i ι := Iff.rfl

/-- the pair-law mass of the samples (`x ∈ [X, 2bX)`) where `Q` fails. -/
def smass (Q : ℤ → ℕ → ℕ → ℕ → (Fin pc.H → ℕ) → (Fin N → ℕ) → (Fin N → ℕ) → Prop) : ℝ :=
  ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ pc.xret, ∑ M ∈ pc.base.Mset, ∑ u ∈ pc.base.ubox,
    ∑ t ∈ PMC.tboxPP pc s, ∑ t' ∈ PMC.tboxPP pc s,
      if Q x M k1 k2 u t t' then 0 else PMC.lawWPP pc ρ s x M k1 k2 u t t'

end tests

/-- the type of a per-test failing mass of the pair family. -/
abbrev FTy (q : ℕ) := (pc : PCtx) → ((Fin q → Bool) → ℤ) → ℝ → (N : ℕ) → PMSched pc.H N q →
  ℤ → ℤ → ℕ → (Fin N → Bool) → Bool → (Fin q → Bool) → ℝ

def F1 {q : ℕ} : FTy q := fun pc ρ _ℓ _N s _l n v ω i ι =>
  smass pc ρ s (fun x M k1 k2 u t t' => T1 pc ρ s x M k1 k2 u t t' n v ω i ι)

def F2 {q : ℕ} : FTy q := fun pc ρ ℓ _N s l _n _v _ω _i _ι =>
  smass pc ρ s (fun x M k1 k2 u t t' => T2 pc ρ s ℓ x M k1 k2 u t t' l)

/-- the mixed test at the distinguished corner `(0, false, lab0)`. -/
def F3 {q : ℕ} : FTy q := fun pc ρ _ℓ _N s l n v ω i ι =>
  smass pc ρ s (fun x M k1 k2 u t t' =>
    ¬ ((ω = fun _ => false) ∧ i = false ∧ ι = lab0 q) ∨ T3 pc ρ s x M k1 k2 u t t' l n v ω i ι)

/-- the mixed test at a path `ω ≠ 0`. -/
def F4 {q : ℕ} : FTy q := fun pc ρ _ℓ _N s l n v ω i ι =>
  smass pc ρ s (fun x M k1 k2 u t t' =>
    (ω = fun _ => false) ∨ T3 pc ρ s x M k1 k2 u t t' l n v ω i ι)

/-- the mixed test at path `0`, dilate `2` (any offset). -/
def F5 {q : ℕ} : FTy q := fun pc ρ _ℓ _N s l n v ω i ι =>
  smass pc ρ s (fun x M k1 k2 u t t' =>
    (ω ≠ fun _ => false) ∨ i = false ∨ T3 pc ρ s x M k1 k2 u t t' l n v ω i ι)

/-- T3c off the exceptional line: path `0`, dilate `1`, `ι ≠ lab0`, `l/U + n/V ≠ 0`. -/
def F6 {q : ℕ} : FTy q := fun pc ρ _ℓ _N s l n v ω i ι =>
  smass pc ρ s (fun x M k1 k2 u t t' =>
    (ω ≠ fun _ => false) ∨ i = true ∨ ι = lab0 q ∨ OnLine pc l n v ∨
      T3 pc ρ s x M k1 k2 u t t' l n v ω i ι)

/-- **T3c on the exceptional line** (the CHANGED test): path `0`, dilate `1`, `ι ≠ lab0`,
`l/U + n/V = 0`. -/
def F7 {q : ℕ} : FTy q := fun pc ρ _ℓ _N s l n v ω i ι =>
  smass pc ρ s (fun x M k1 k2 u t t' =>
    (ω ≠ fun _ => false) ∨ i = true ∨ ι = lab0 q ∨ ¬ OnLine pc l n v ∨
      T3 pc ρ s x M k1 k2 u t t' l n v ω i ι)

def Fall {q : ℕ} : FTy q := fun pc ρ ℓ N s l n v ω i ι =>
  max (max (max (max (max (max (F1 pc ρ ℓ N s l n v ω i ι) (F2 pc ρ ℓ N s l n v ω i ι))
    (F3 pc ρ ℓ N s l n v ω i ι)) (F4 pc ρ ℓ N s l n v ω i ι)) (F5 pc ρ ℓ N s l n v ω i ι))
    (F6 pc ρ ℓ N s l n v ω i ι)) (F7 pc ρ ℓ N s l n v ω i ι)

theorem smass_union (pc : PCtx) {q : ℕ} (ρ : (Fin q → Bool) → ℤ) {N : ℕ}
    (s : PMSched pc.H N q) {α : Type} (I : Finset α)
    (Q : ℤ → ℕ → ℕ → ℕ → (Fin pc.H → ℕ) → (Fin N → ℕ) → (Fin N → ℕ) → Prop)
    (Qi : α → ℤ → ℕ → ℕ → ℕ → (Fin pc.H → ℕ) → (Fin N → ℕ) → (Fin N → ℕ) → Prop)
    (h : ∀ x M k1 k2 u t t', ¬ Q x M k1 k2 u t t' → ∃ j ∈ I, ¬ Qi j x M k1 k2 u t t') :
    smass pc ρ s Q ≤ ∑ j ∈ I, smass pc ρ s (Qi j) := by
  unfold smass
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
  have hw := lawWPP_nonneg pc ρ s (x : ℤ) M k1 k2 u t t'
  have hnn : ∀ j ∈ I, 0 ≤ (if Qi j x M k1 k2 u t t' then (0 : ℝ)
      else PMC.lawWPP pc ρ s x M k1 k2 u t t') :=
    fun j _ => by split_ifs <;> [exact le_rfl; exact hw]
  by_cases hq : Q x M k1 k2 u t t'
  · rw [if_pos hq]; exact sum_nonneg hnn
  · obtain ⟨j, hj, hnj⟩ := h _ _ _ _ _ _ _ hq
    rw [if_neg hq]
    calc PMC.lawWPP pc ρ s x M k1 k2 u t t'
        = (if Qi j x M k1 k2 u t t' then (0 : ℝ) else PMC.lawWPP pc ρ s x M k1 k2 u t t') := by
          rw [if_neg hnj]
      _ ≤ _ := single_le_sum (f := fun j => if Qi j x M k1 k2 u t t' then (0 : ℝ)
          else PMC.lawWPP pc ρ s x M k1 k2 u t t') hnn hj

/-- index of a test: `(l, n, v, ω, i, ι)` and its number. -/
abbrev Idx (N q : ℕ) := (ℤ × ℤ × ℕ × (Fin N → Bool) × Bool × (Fin q → Bool)) × Fin 7

/-- the predicate of test number `j` at `(l, n, v, ω, i, ι)`. -/
def Qt (pc : PCtx) {q : ℕ} (ρ : (Fin q → Bool) → ℤ) {N : ℕ} (s : PMSched pc.H N q) (ℓ : ℝ)
    (j : Idx N q) : ℤ → ℕ → ℕ → ℕ → (Fin pc.H → ℕ) → (Fin N → ℕ) → (Fin N → ℕ) → Prop :=
  fun x M k1 k2 u t t' =>
    let l := j.1.1
    let n := j.1.2.1
    let v := j.1.2.2.1
    let ω := j.1.2.2.2.1
    let i := j.1.2.2.2.2.1
    let ι := j.1.2.2.2.2.2
    if j.2 = 0 then T1 pc ρ s x M k1 k2 u t t' n v ω i ι
    else if j.2 = 1 then T2 pc ρ s ℓ x M k1 k2 u t t' l
    else if j.2 = 2 then ¬ ((ω = fun _ => false) ∧ i = false ∧ ι = lab0 q) ∨
      T3 pc ρ s x M k1 k2 u t t' l n v ω i ι
    else if j.2 = 3 then (ω = fun _ => false) ∨ T3 pc ρ s x M k1 k2 u t t' l n v ω i ι
    else if j.2 = 4 then (ω ≠ fun _ => false) ∨ i = false ∨
      T3 pc ρ s x M k1 k2 u t t' l n v ω i ι
    else if j.2 = 5 then (ω ≠ fun _ => false) ∨ i = true ∨ ι = lab0 q ∨ OnLine pc l n v ∨
      T3 pc ρ s x M k1 k2 u t t' l n v ω i ι
    else (ω ≠ fun _ => false) ∨ i = true ∨ ι = lab0 q ∨ ¬ OnLine pc l n v ∨
      T3 pc ρ s x M k1 k2 u t t' l n v ω i ι

set_option maxHeartbeats 2000000 in
theorem det (pc : PCtx) {q : ℕ} (ρ : (Fin q → Bool) → ℤ) {N : ℕ} (s : PMSched pc.H N q)
    (ℓ E : ℝ)
    (hE : ∀ l n : ℤ, 1 ≤ |l| → |l| ≤ (pc.L ℓ : ℤ) ^ 100 → 1 ≤ |n| →
      |n| ≤ (pc.L ℓ : ℤ) ^ 100 → ∀ v ∈ pc.base.endpts ℓ, ∀ ω : Fin N → Bool, ∀ i : Bool,
        ∀ ι : Fin q → Bool, Fall pc ρ ℓ N s l n v ω i ι ≤ E) :
    PMC.failMassPP pc ρ s ℓ ≤
      ((claim_eq9_Tset ((pc.L ℓ : ℤ) ^ 100)).card *
        ((claim_eq9_Tset ((pc.L ℓ : ℤ) ^ 100)).card *
          ((pc.base.endpts ℓ).card * (2 ^ N * 2 * 2 ^ q))) * 7 : ℕ) * E := by
  set T := claim_eq9_Tset ((pc.L ℓ : ℤ) ^ 100) with hT
  set I : Finset (Idx N q) :=
    (T ×ˢ T ×ˢ pc.base.endpts ℓ ×ˢ (Finset.univ : Finset (Fin N → Bool)) ×ˢ
      (Finset.univ : Finset Bool) ×ˢ (Finset.univ : Finset (Fin q → Bool))) ×ˢ Finset.univ
    with hI
  have hcard : I.card = T.card * (T.card * ((pc.base.endpts ℓ).card * (2 ^ N * 2 * 2 ^ q))) * 7 := by
    simp only [hI, Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin]
    ring
  have hfail : PMC.failMassPP pc ρ s ℓ =
      smass pc ρ s (fun x M k1 k2 u t t' => PMC.pass9PP pc ρ s ℓ x M k1 k2 u t t') := rfl
  have hmemT : ∀ l, l ∈ T ↔ 1 ≤ |l| ∧ |l| ≤ (pc.L ℓ : ℤ) ^ 100 := by
    intro l
    simp only [hT, claim_eq9_Tset, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h3, abs_le.2 ⟨h1, h2⟩⟩
    · rintro ⟨h3, h4⟩; exact ⟨abs_le.1 h4, h3⟩
  rw [hfail]
  refine (smass_union pc ρ s I _ (Qt pc ρ s ℓ) ?_).trans ?_
  · intro x M k1 k2 u t t' hq
    rw [pass9PP_iff] at hq
    push_neg at hq
    obtain ⟨l, n, hl1, hl2, hn1, hn2, v, hv, ω, i, ι, hfl⟩ := hq
    have hmem : ∀ j : Fin 7, ((l, n, v, ω, i, ι), j) ∈ I := fun j => by
      simp only [hI, Finset.mem_product, Finset.mem_univ, and_true]
      exact ⟨(hmemT l).2 ⟨hl1, hl2⟩, (hmemT n).2 ⟨hn1, hn2⟩, hv⟩
    by_cases h1 : T1 pc ρ s x M k1 k2 u t t' n v ω i ι
    · by_cases h2 : T2 pc ρ s ℓ x M k1 k2 u t t' l
      · have h3 := hfl h1 h2
        by_cases hc : (ω = fun _ => false) ∧ i = false ∧ ι = lab0 q
        · refine ⟨((l, n, v, ω, i, ι), 2), hmem 2, ?_⟩
          simp only [Qt]
          simp only [show (2 : Fin 7) ≠ 0 by decide, show (2 : Fin 7) ≠ 1 by decide, if_false,
            if_true]
          push_neg
          exact ⟨hc, h3⟩
        · by_cases hω : ω = fun _ => false
          · by_cases hi : i = false
            · have hι : ι ≠ lab0 q := fun h => hc ⟨hω, hi, h⟩
              by_cases hon : OnLine pc l n v
              · refine ⟨((l, n, v, ω, i, ι), 6), hmem 6, ?_⟩
                simp only [Qt]
                simp only [show (6 : Fin 7) ≠ 0 by decide, show (6 : Fin 7) ≠ 1 by decide,
                  show (6 : Fin 7) ≠ 2 by decide, show (6 : Fin 7) ≠ 3 by decide,
                  show (6 : Fin 7) ≠ 4 by decide, show (6 : Fin 7) ≠ 5 by decide, if_false]
                push_neg
                exact ⟨hω, by simpa using hi, hι, hon, h3⟩
              · refine ⟨((l, n, v, ω, i, ι), 5), hmem 5, ?_⟩
                simp only [Qt]
                simp only [show (5 : Fin 7) ≠ 0 by decide, show (5 : Fin 7) ≠ 1 by decide,
                  show (5 : Fin 7) ≠ 2 by decide, show (5 : Fin 7) ≠ 3 by decide,
                  show (5 : Fin 7) ≠ 4 by decide, if_false, if_true]
                push_neg
                exact ⟨hω, by simpa using hi, hι, hon, h3⟩
            · refine ⟨((l, n, v, ω, i, ι), 4), hmem 4, ?_⟩
              simp only [Qt]
              simp only [show (4 : Fin 7) ≠ 0 by decide, show (4 : Fin 7) ≠ 1 by decide,
                show (4 : Fin 7) ≠ 2 by decide, show (4 : Fin 7) ≠ 3 by decide, if_false,
                if_true]
              push_neg
              exact ⟨hω, hi, h3⟩
          · refine ⟨((l, n, v, ω, i, ι), 3), hmem 3, ?_⟩
            simp only [Qt]
            simp only [show (3 : Fin 7) ≠ 0 by decide, show (3 : Fin 7) ≠ 1 by decide,
              show (3 : Fin 7) ≠ 2 by decide, if_false, if_true]
            push_neg
            exact ⟨hω, h3⟩
      · refine ⟨((l, n, v, ω, i, ι), 1), hmem 1, ?_⟩
        simp only [Qt]
        simp only [show (1 : Fin 7) ≠ 0 by decide, if_false, if_true]
        exact h2
    · refine ⟨((l, n, v, ω, i, ι), 0), hmem 0, ?_⟩
      simp only [Qt, if_true]
      exact h1
  · rw [← hcard]
    have : ∀ j ∈ I, smass pc ρ s (Qt pc ρ s ℓ j) ≤ E := by
      rintro ⟨⟨l, n, v, ω, i, ι⟩, j⟩ hj
      simp only [hI, Finset.mem_product, Finset.mem_univ, and_true] at hj
      obtain ⟨hl, hn, hv⟩ := hj
      have hb := hE l n ((hmemT l).1 hl).1 ((hmemT l).1 hl).2 ((hmemT n).1 hn).1
        ((hmemT n).1 hn).2 v hv ω i ι
      unfold Fall at hb
      refine le_trans ?_ hb
      fin_cases j
      · exact (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans
          ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))))
      · exact (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans
          ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))))
      · exact (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans
          ((le_max_left _ _).trans (le_max_left _ _))))
      · exact (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans
          (le_max_left _ _)))
      · exact (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
      · exact (le_max_right _ _).trans (le_max_left _ _)
      · exact le_max_right _ _
    calc ∑ j ∈ I, smass pc ρ s (Qt pc ρ s ℓ j) ≤ ∑ _j ∈ I, E := sum_le_sum this
      _ = (I.card : ℝ) * E := by rw [Finset.sum_const, nsmul_eq_mul]

/-- one scale: from the per-test bound `C X^{-θ}` to the pair-family failing mass (port of
`claimP_eq9_step`, one more factor `2^q`, `7` tests). -/
theorem step (pc : PCtx) (hb : 2 ≤ pc.b) (hη : 0 < pc.pr.η1) (hχ : 0 < pc.pr.χ)
    (hχ1 : pc.pr.χ ≤ 1) (θ ℓ : ℝ) (hθ : 0 < θ) (hℓ : 0 < ℓ)
    (hℓθ : 100 * (ℓ * pc.pr.η1) ≤ θ / 8) (C : ℝ) (hC : 0 ≤ C) {q : ℕ}
    (ρ : (Fin q → Bool) → ℤ) {N : ℕ} (Nmax : ℕ) (hN : N ≤ Nmax) (s : PMSched pc.H N q)
    (hE : ∀ l n : ℤ, 1 ≤ |l| → |l| ≤ (pc.L ℓ : ℤ) ^ 100 → 1 ≤ |n| →
      |n| ≤ (pc.L ℓ : ℤ) ^ 100 → ∀ v ∈ pc.base.endpts ℓ, ∀ ω : Fin N → Bool, ∀ i : Bool,
        ∀ ι : Fin q → Bool, Fall pc ρ ℓ N s l n v ω i ι ≤ C * pc.Xr ^ (-θ)) :
    PMC.failMassPP pc ρ s ℓ ≤
      (126 * (2 + 1 / (θ / 4 * Real.log 2)) * 2 ^ Nmax * 2 ^ q * C) * pc.Xr ^ (-(θ / 2)) := by
  have hb1 : (1 : ℝ) < pc.b := by exact_mod_cast (by omega : 1 < pc.b)
  have hX1 : 1 ≤ pc.Xr := one_le_pow₀ hb1.le
  have hX0 : 0 < pc.Xr := by linarith
  have hdet := det pc ρ s ℓ _ hE
  set T := claim_eq9_Tset ((pc.L ℓ : ℤ) ^ 100) with hT
  set K : ℝ := 2 + 1 / (θ / 4 * Real.log 2) with hK
  set qq : ℝ := pc.Xr ^ (θ / 8) with hq
  have hq0 : 0 ≤ qq := by positivity
  have hL1 : (1 : ℝ) ≤ pc.L ℓ := by
    show (1 : ℝ) ≤ ((pc.b ^ pc.base.lexp ℓ : ℕ) : ℝ)
    push_cast; exact one_le_pow₀ hb1.le
  have hLq : (pc.L ℓ : ℝ) ^ 100 ≤ qq := by
    have h1 : (pc.L ℓ : ℝ) ≤ pc.Xr ^ (ℓ * pc.pr.η1) :=
      claim_eq9_L_le pc.base hb ℓ hℓ.le hη hχ hχ1
    have h2 : (pc.L ℓ : ℝ) ^ 100 ≤ (pc.Xr ^ (ℓ * pc.pr.η1)) ^ (100 : ℕ) :=
      pow_le_pow_left₀ (by positivity) h1 100
    rw [← Real.rpow_natCast (pc.Xr ^ (ℓ * pc.pr.η1)) 100, ← Real.rpow_mul hX0.le] at h2
    refine h2.trans (Real.rpow_le_rpow_of_exponent_le hX1 ?_)
    push_cast; linarith
  have hTc : (T.card : ℝ) ≤ 3 * qq := by
    have h := claim_eq9_cardT ((pc.L ℓ : ℤ) ^ 100) (by positivity)
    push_cast at h
    have : (1 : ℝ) ≤ (pc.L ℓ : ℝ) ^ 100 := one_le_pow₀ hL1
    linarith
  have hEc : ((pc.base.endpts ℓ).card : ℝ) ≤ K * qq ^ 2 := by
    have h1 := claim_eq9_card_endpts pc.base ℓ
    have h2 := claim_eq9_nu_le pc.b hb (θ / 4) (by positivity) pc.ν
    have h3 : ((pc.b : ℝ) ^ pc.ν) ^ (θ / 4) = qq ^ 2 := by
      rw [hq, ← Real.rpow_natCast (pc.Xr ^ (θ / 8)) 2, ← Real.rpow_mul hX0.le]
      show ((pc.b : ℝ) ^ pc.ν) ^ (θ / 4) = ((pc.b : ℝ) ^ pc.ν) ^ (θ / 8 * ((2 : ℕ) : ℝ))
      congr 1; push_cast; ring
    rw [h3] at h2
    have h1' : ((pc.base.endpts ℓ).card : ℝ) ≤ pc.ν + 2 := h1
    linarith
  have h2N : (2 : ℝ) ^ N ≤ 2 ^ Nmax := pow_le_pow_right₀ (by norm_num) hN
  have hq4 : qq ^ 4 * pc.Xr ^ (-θ) = pc.Xr ^ (-(θ / 2)) := by
    rw [hq, ← Real.rpow_natCast (pc.Xr ^ (θ / 8)) 4, ← Real.rpow_mul hX0.le,
      ← Real.rpow_add hX0]
    congr 1; push_cast; ring
  refine hdet.trans ?_
  push_cast
  have hCX : 0 ≤ C * pc.Xr ^ (-θ) := by positivity
  calc (T.card : ℝ) * ((T.card : ℝ) * (((pc.base.endpts ℓ).card : ℝ) * (2 ^ N * 2 * 2 ^ q))) *
        7 * (C * pc.Xr ^ (-θ))
      ≤ (3 * qq) * ((3 * qq) * ((K * qq ^ 2) * (2 ^ Nmax * 2 * 2 ^ q))) * 7 *
          (C * pc.Xr ^ (-θ)) := by
        gcongr
    _ = 126 * K * 2 ^ Nmax * 2 ^ q * C * (qq ^ 4 * pc.Xr ^ (-θ)) := by ring
    _ = _ := by rw [hq4]

end PMC9

/-- a per-test failing-mass bound for the pair family: `θ`, `ℓ1` before `P`, the offset exponent
`η` after `ℓ, N_max` (as in `Eq9MCPP`), `RegimeUP` form (`SepOK⁺` as input). -/
def Eq9BndMCPP (b d : ℕ) (u : ℝ) (q : ℕ) (F : PMC9.FTy q) : Prop :=
  PRegimeUP d (fun pp => ∃ θ : ℝ, 0 < θ ∧ ∃ ℓ1 : ℝ, 0 < ℓ1 ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ1 →
    ∀ Nmax : ℕ, ∃ η : ℝ, 0 < η ∧ ForPPU b d u pp (fun P pcs =>
    ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b u ν K →
      ∀ ρ : (Fin q → Bool) → ℤ, FamOKP b ν η ρ →
      ∀ N ≤ Nmax, ∀ s : PMSched (pcs ν K).H N q, PMC.SchedOKPP (pcs ν K) s →
      ∀ l n : ℤ, 1 ≤ |l| → |l| ≤ ((pcs ν K).L ℓ : ℤ) ^ 100 → 1 ≤ |n| →
        |n| ≤ ((pcs ν K).L ℓ : ℤ) ^ 100 → ∀ v ∈ (pcs ν K).base.endpts ℓ,
          ∀ ω : Fin N → Bool, ∀ i : Bool, ∀ ι : Fin q → Bool,
            F (pcs ν K) ρ ℓ N s l n v ω i ι ≤ C * (pcs ν K).Xr ^ (-θ)))

theorem eq9_bnd_maxMCPP (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (u : ℝ) (q : ℕ) (F G : PMC9.FTy q)
    (hF : Eq9BndMCPP b d u q F) (hG : Eq9BndMCPP b d u q G) :
    Eq9BndMCPP b d u q (fun pc ρ ℓ N s l n v ω i ι =>
      max (F pc ρ ℓ N s l n v ω i ι) (G pc ρ ℓ N s l n v ω i ι)) := by
  refine pregimeUP_mono (pregimeUP_and hF hG) ?_
  rintro pp ⟨⟨θ1, hθ1, ℓ1, hℓ1, H1⟩, ⟨θ2, hθ2, ℓ2, hℓ2, H2⟩⟩
  refine ⟨min θ1 θ2, lt_min hθ1 hθ2, min ℓ1 ℓ2, lt_min hℓ1 hℓ2, fun ℓ hℓ hℓ' Nmax => ?_⟩
  obtain ⟨η1, hη1, K1'⟩ := H1 ℓ hℓ (lt_of_lt_of_le hℓ' (min_le_left _ _)) Nmax
  obtain ⟨η2, hη2, K2'⟩ := H2 ℓ hℓ (lt_of_lt_of_le hℓ' (min_le_right _ _)) Nmax
  refine ⟨min η1 η2, lt_min hη1 hη2, ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨C1, hC1, ν1', K1⟩ := K1' P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨C2, hC2, ν2, K2⟩ := K2' P hPd hlead CP hCP ν1 bands hbands
  refine ⟨max C1 C2, le_trans hC1 (le_max_left _ _), max ν1' ν2,
    fun ν hν K hK ρ hρ N hN s hs l n h1 h2 h3 h4 v hv ω i ι => ?_⟩
  set pc : PCtx := ⟨b, P, (pwithCP pp CP).at b ν K, ν, K, bands ν K⟩ with hpc
  have hb1 : 1 ≤ b := by omega
  have hX : 1 ≤ pc.Xr := one_le_pow₀ (by exact_mod_cast hb1)
  have hX0 : 0 ≤ pc.Xr := by linarith
  have mono : ∀ θ, min θ1 θ2 ≤ θ → ∀ C0, C0 ≤ max C1 C2 → 0 ≤ C0 →
      C0 * pc.Xr ^ (-θ) ≤ max C1 C2 * pc.Xr ^ (-min θ1 θ2) := by
    intro θ hθ C0 hC0 hC00
    exact mul_le_mul hC0 (Real.rpow_le_rpow_of_exponent_le hX (by linarith))
      (Real.rpow_nonneg hX0 _) (le_trans hC00 hC0)
  exact max_le
    ((K1 ν (le_of_max_le_left hν) K hK ρ (famOKP_mono hb1 (min_le_left _ _) hρ) N hN s hs l n
        h1 h2 h3 h4 v hv ω i ι).trans (mono θ1 (min_le_left _ _) C1 (le_max_left _ _) hC1))
    ((K2 ν (le_of_max_le_right hν) K hK ρ (famOKP_mono hb1 (min_le_right _ _) hρ) N hN s hs l n
        h1 h2 h3 h4 v hv ω i ι).trans (mono θ2 (min_le_right _ _) C2 (le_max_right _ _) hC2))

theorem eq9_bnd_monoMCPP (b d : ℕ) (u : ℝ) (q : ℕ) (F G : PMC9.FTy q)
    (hFG : ∀ pc ρ ℓ N s l n v ω i ι, F pc ρ ℓ N s l n v ω i ι ≤ G pc ρ ℓ N s l n v ω i ι)
    (hG : Eq9BndMCPP b d u q G) : Eq9BndMCPP b d u q F := by
  refine pregimeUP_mono hG ?_
  rintro pp ⟨θ, hθ, ℓ1, hℓ1, H⟩
  refine ⟨θ, hθ, ℓ1, hℓ1, fun ℓ hℓ hℓ' Nmax => ?_⟩
  obtain ⟨η, hη, K'⟩ := H ℓ hℓ hℓ' Nmax
  refine ⟨η, hη, ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨C, hC, ν0, K⟩ := K' P hPd hlead CP hCP ν1 bands hbands
  exact ⟨C, hC, ν0, fun ν hν K' hK ρ hρ N hN s hs l n h1 h2 h3 h4 v hv ω i ι =>
    (hFG _ _ _ _ _ _ _ _ _ _ _).trans (K ν hν K' hK ρ hρ N hN s hs l n h1 h2 h3 h4 v hv ω i ι)⟩

/-- the regime facts used by the step (`RegimeUP` form). -/
theorem eq9_basicMCPP (d : ℕ) : PRegimeUP d (fun pp => 0 < pp.η1 ∧ 0 < pp.χ ∧ pp.χ ≤ 1) := by
  intro m E hE a0 c0 l' ha hc0
  exact ⟨0, fun k _ _ => ⟨1, one_pos, fun η1 h1 _ => ⟨1, one_pos, fun χ h3 h4 => ⟨h1, h3, h4.le⟩⟩⟩⟩

set_option maxHeartbeats 2000000 in
/-- **PROVED** (from the seven per-test bounds): `Eq9MCPP`, the proof of `eq9PU_of_bnds` for the
pair family (`ℓ0 = min ℓ1 (θ/(800η₁))`, saving `θ/2`, both before `P`; `η` of the bounds). -/
theorem eq9MCPP_of_bnds (b : ℕ) (hb : 2 ≤ b) (d q : ℕ) (u : ℝ)
    (h1 : Eq9BndMCPP b d u q PMC9.F1) (h2 : Eq9BndMCPP b d u q PMC9.F2)
    (h3 : Eq9BndMCPP b d u q PMC9.F3) (h4 : Eq9BndMCPP b d u q PMC9.F4)
    (h5 : Eq9BndMCPP b d u q PMC9.F5) (h6 : Eq9BndMCPP b d u q PMC9.F6)
    (h7 : Eq9BndMCPP b d u q PMC9.F7) : Eq9MCPP b d q u := by
  have hall := eq9_bnd_maxMCPP b hb d u q _ _ (eq9_bnd_maxMCPP b hb d u q _ _
    (eq9_bnd_maxMCPP b hb d u q _ _ (eq9_bnd_maxMCPP b hb d u q _ _
      (eq9_bnd_maxMCPP b hb d u q _ _ (eq9_bnd_maxMCPP b hb d u q _ _ h1 h2) h3) h4) h5) h6) h7
  refine pregimeUP_mono (pregimeUP_and (eq9_basicMCPP d) hall) ?_
  rintro pp ⟨⟨hη, hχ, hχ1⟩, ⟨θ, hθ, ℓ1, hℓ1, H⟩⟩
  refine ⟨min ℓ1 (θ / (800 * pp.η1)), lt_min hℓ1 (by positivity), fun ℓ hℓ hℓ0 Nmax => ?_⟩
  have hℓθ : 100 * (ℓ * pp.η1) ≤ θ / 8 := by
    have h := lt_of_lt_of_le hℓ0 (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at h
    nlinarith
  obtain ⟨η, hη0, K'⟩ := H ℓ hℓ (lt_of_lt_of_le hℓ0 (min_le_left _ _)) Nmax
  refine ⟨θ / 2, by positivity, η, hη0, ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨C, hC, ν0, HC⟩ := K' P hPd hlead CP hCP ν1 bands hbands
  set pcs : ℕ → ℕ → PCtx := fun ν K => ⟨b, P, (pwithCP pp CP).at b ν K, ν, K, bands ν K⟩
    with hpcs
  refine ⟨126 * (2 + 1 / (θ / 4 * Real.log 2)) * 2 ^ Nmax * 2 ^ q * C, ?_, ν0,
    fun ν hν K hK ρ hρ N hN s hs => ?_⟩
  · have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  exact PMC9.step (pcs ν K) hb hη hχ hχ1 θ ℓ hθ hℓ hℓθ C hC ρ Nmax hN s
    (fun l n a1 a2 a3 a4 v hv ω i ι => HC ν hν K hK ρ hρ N hN s hs l n a1 a2 a3 a4 v hv ω i ι)

end

end H4P.HL.UR.DC.IntMCP

#print axioms H4P.HL.UR.DC.IntMCP.PMC9.det
#print axioms H4P.HL.UR.DC.IntMCP.PMC9.step
#print axioms H4P.HL.UR.DC.IntMCP.eq9_bnd_maxMCPP
#print axioms H4P.HL.UR.DC.IntMCP.eq9_bnd_monoMCPP
#print axioms H4P.HL.UR.DC.IntMCP.eq9MCPP_of_bnds
