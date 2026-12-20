import DigitSums.H4P.HL.UR.CubeBox.IntMCQD3_Final
import DigitSums.H4P.HL.UR.CubeBox.IntMCEq9Asm
import DigitSums.H4.IntQC_eq9

/-!
# App. G, d = 2 (MCQD3): `Eq9MCQ` from five per-test failure bounds (assembly PROVED)

Port of `IntMC.eq9W_of_bnds` (`IntMCEq9Asm`) to the d = 2 test set `MCQ.pass9Q` and law
`MCQ.lawWQ` (`(x, M)` from `C2.jw`, `M ∈ C2.Mset`, endpoints `C2.endpts`, `U = b^{C2.B}`,
`V0 = b^{C2.v0}`). The tests split into the same five failure events; the only d = 2 change is in
the mixed test `T3Q`: the identity line `l/U + n/V = 0` is excluded at path `0` for **every**
label (`MCQ.pass9Q`), so `F5Q` (the mixed test at `(0, ι ≠ lab0)`) is the failure of
`‖l a_{0,lab0}/U + n a_{0,ι}/V‖ ≥ Y^{-1/4}` **off** the identity line (G3-CORNERS §15.3: a degree-1
base event in `z_0` with leading coefficient `2a₂m²(l/U + n/V) ≠ 0`).

* `MCQ9.T2Q`, `MCQ9.T3Q`, `MCQ9.pass9Q_iff`, `MCQ9.smassQ`, `MCQ9.F1Q`–`F5Q`, `MCQ9.detQ`,
  `MCQ9.stepQ` (PROVED);
* `Eq9BndMCQ`, `eq9_bnd_maxMCQ`, `eq9_bnd_monoMCQ`, `eq9WQ_of_bnds`, **`eq9MCQ_of_bnds :
  (five per-test bounds) → Eq9MCQ b q`** (PROVED).
-/

open Finset Polynomial

namespace H4P.HL.UR.DC.IntMCQD2

open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.MultiCorner H4P.HL.UR.DC.IntMC H4P.HL.UR.DC.IntMCQ
open H4.Int H4.IntQ
open H4.IntU (withCP ForPU)
open H4.IntQU (RegimeQU regimeQU_and regimeQU_mono)
open scoped Classical

namespace MCQ9

open MC (aP T1P)

section tests

variable (ct : Ctx) {q : ℕ} (m : ℕ) (ρ : (Fin q → Bool) → ℤ) {N : ℕ} (ms : MSched ct.H N q)

/-- (T2) `‖l V0 a_{0,lab0}/U‖ ≥ Y^{-1/4}`. -/
def T2Q (ℓ : ℝ) (x : ℤ) (M : ℕ) (u : Fin ct.H → ℕ) (t t' : Fin N → ℕ) (l : ℤ) : Prop :=
  (ct.Y : ℝ) ^ (-(1 / 4 : ℝ)) ≤ H4.dist1 (l * (ct.b : ℝ) ^ C2.v0 ct ℓ *
    aP ct m ρ ms x M u t t' (fun _ => false) (lab0 q) / (ct.b : ℝ) ^ C2.B ct)

/-- (T3, d = 2) the mixed test, excluded at every `(0, ι)` with `l/U + n/V = 0`. -/
def T3Q (x : ℤ) (M : ℕ) (u : Fin ct.H → ℕ) (t t' : Fin N → ℕ) (l n : ℤ) (v : ℕ)
    (ω : Fin N → Bool) (ι : Fin q → Bool) : Prop :=
  ((ω = fun _ => false) ∧ (l : ℝ) / (ct.b : ℝ) ^ C2.B ct + n / (ct.b : ℝ) ^ v = 0) ∨
    (ct.Y : ℝ) ^ (-(1 / 4 : ℝ)) ≤ H4.dist1 (l * aP ct m ρ ms x M u t t' (fun _ => false) (lab0 q)
      / (ct.b : ℝ) ^ C2.B ct + n * aP ct m ρ ms x M u t t' ω ι / (ct.b : ℝ) ^ v)

theorem pass9Q_iff (ℓ : ℝ) (x : ℤ) (M : ℕ) (u : Fin ct.H → ℕ) (t t' : Fin N → ℕ) :
    MCQ.pass9Q ct m ρ ms ℓ x M u t t' ↔ ∀ l n : ℤ, 1 ≤ |l| → |l| ≤ (ct.L ℓ : ℤ) ^ 100 → 1 ≤ |n| →
      |n| ≤ (ct.L ℓ : ℤ) ^ 100 → ∀ v ∈ C2.endpts ct ℓ, ∀ ω : Fin N → Bool, ∀ ι : Fin q → Bool,
        T1P ct m ρ ms x M u t t' n v ω ι ∧ T2Q ct m ρ ms ℓ x M u t t' l ∧
          T3Q ct m ρ ms x M u t t' l n v ω ι := Iff.rfl

/-- the family-law mass of the samples (`x ∈ [X, 2X)`) where `Q` fails. -/
noncomputable def smassQ (Q : ℤ → ℕ → (Fin ct.H → ℕ) → (Fin N → ℕ) → (Fin N → ℕ) → Prop) : ℝ :=
  ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ C2.Mset ct, ∑ u ∈ ct.ubox, ∑ t ∈ ct.tbox ms.s,
    ∑ t' ∈ ct.tbox ms.s, if Q x M u t t' then 0 else MCQ.lawWQ ct m ρ ms x M u t t'

end tests

/-- the type of a per-test failing mass. -/
abbrev FTy (q : ℕ) := (ct : Ctx) → ℕ → ((Fin q → Bool) → ℤ) → ℝ → (N : ℕ) → MSched ct.H N q →
  ℤ → ℤ → ℕ → (Fin N → Bool) → (Fin q → Bool) → ℝ

noncomputable def F1Q {q : ℕ} : FTy q := fun ct m ρ _ℓ _N ms _l n v ω ι =>
  smassQ ct m ρ ms (fun x M u t t' => T1P ct m ρ ms x M u t t' n v ω ι)

noncomputable def F2Q {q : ℕ} : FTy q := fun ct m ρ ℓ _N ms l _n _v _ω _ι =>
  smassQ ct m ρ ms (fun x M u t t' => T2Q ct m ρ ms ℓ x M u t t' l)

noncomputable def F3Q {q : ℕ} : FTy q := fun ct m ρ _ℓ _N ms l n v ω ι =>
  smassQ ct m ρ ms (fun x M u t t' =>
    ¬ ((ω = fun _ => false) ∧ ι = lab0 q) ∨ T3Q ct m ρ ms x M u t t' l n v ω ι)

noncomputable def F4Q {q : ℕ} : FTy q := fun ct m ρ _ℓ _N ms l n v ω ι =>
  smassQ ct m ρ ms (fun x M u t t' => (ω = fun _ => false) ∨ T3Q ct m ρ ms x M u t t' l n v ω ι)

/-- the new case: the mixed test at `(0, ι ≠ lab0)`. -/
noncomputable def F5Q {q : ℕ} : FTy q := fun ct m ρ _ℓ _N ms l n v ω ι =>
  smassQ ct m ρ ms (fun x M u t t' =>
    (ω ≠ fun _ => false) ∨ ι = lab0 q ∨ T3Q ct m ρ ms x M u t t' l n v ω ι)

noncomputable def FallQ {q : ℕ} : FTy q := fun ct m ρ ℓ N ms l n v ω ι =>
  max (max (max (max (F1Q ct m ρ ℓ N ms l n v ω ι) (F2Q ct m ρ ℓ N ms l n v ω ι))
    (F3Q ct m ρ ℓ N ms l n v ω ι)) (F4Q ct m ρ ℓ N ms l n v ω ι)) (F5Q ct m ρ ℓ N ms l n v ω ι)

theorem smassP_union (ct : Ctx) {q : ℕ} (m : ℕ) (ρ : (Fin q → Bool) → ℤ) {N : ℕ}
    (ms : MSched ct.H N q) {ι : Type} (I : Finset ι)
    (Q : ℤ → ℕ → (Fin ct.H → ℕ) → (Fin N → ℕ) → (Fin N → ℕ) → Prop)
    (Qi : ι → ℤ → ℕ → (Fin ct.H → ℕ) → (Fin N → ℕ) → (Fin N → ℕ) → Prop)
    (h : ∀ x M u t t', ¬ Q x M u t t' → ∃ i ∈ I, ¬ Qi i x M u t t') :
    smassQ ct m ρ ms Q ≤ ∑ i ∈ I, smassQ ct m ρ ms (Qi i) := by
  unfold smassQ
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
  have hw := MCQ.lawWQ_nonneg ct m ρ ms (x : ℤ) M u t t'
  have hnn : ∀ i ∈ I, 0 ≤ (if Qi i x M u t t' then (0 : ℝ) else MCQ.lawWQ ct m ρ ms x M u t t') :=
    fun i _ => by split_ifs <;> [exact le_rfl; exact hw]
  by_cases hq : Q x M u t t'
  · rw [if_pos hq]; exact sum_nonneg hnn
  · obtain ⟨i, hi, hni⟩ := h _ _ _ _ _ hq
    rw [if_neg hq]
    calc MCQ.lawWQ ct m ρ ms x M u t t'
        = (if Qi i x M u t t' then (0 : ℝ) else MCQ.lawWQ ct m ρ ms x M u t t') := by rw [if_neg hni]
      _ ≤ _ := single_le_sum (f := fun i => if Qi i x M u t t' then (0 : ℝ)
          else MCQ.lawWQ ct m ρ ms x M u t t') hnn hi

/-- the predicate of test number `j` at `(l, n, v, ω, ι)`. -/
def QQ (ct : Ctx) {q : ℕ} (m : ℕ) (ρ : (Fin q → Bool) → ℤ) {N : ℕ} (ms : MSched ct.H N q)
    (ℓ : ℝ) (i : (ℤ × ℤ × ℕ × (Fin N → Bool) × (Fin q → Bool)) × Fin 5) :
    ℤ → ℕ → (Fin ct.H → ℕ) → (Fin N → ℕ) → (Fin N → ℕ) → Prop :=
  fun x M u t t' =>
    if i.2 = 0 then T1P ct m ρ ms x M u t t' i.1.2.1 i.1.2.2.1 i.1.2.2.2.1 i.1.2.2.2.2
    else if i.2 = 1 then T2Q ct m ρ ms ℓ x M u t t' i.1.1
    else if i.2 = 2 then ¬ ((i.1.2.2.2.1 = fun _ => false) ∧ i.1.2.2.2.2 = lab0 q) ∨
      T3Q ct m ρ ms x M u t t' i.1.1 i.1.2.1 i.1.2.2.1 i.1.2.2.2.1 i.1.2.2.2.2
    else if i.2 = 3 then (i.1.2.2.2.1 = fun _ => false) ∨
      T3Q ct m ρ ms x M u t t' i.1.1 i.1.2.1 i.1.2.2.1 i.1.2.2.2.1 i.1.2.2.2.2
    else (i.1.2.2.2.1 ≠ fun _ => false) ∨ i.1.2.2.2.2 = lab0 q ∨
      T3Q ct m ρ ms x M u t t' i.1.1 i.1.2.1 i.1.2.2.1 i.1.2.2.2.1 i.1.2.2.2.2

set_option maxHeartbeats 1000000 in
theorem detQ (ct : Ctx) {q : ℕ} (m : ℕ) (ρ : (Fin q → Bool) → ℤ) {N : ℕ}
    (ms : MSched ct.H N q) (ℓ E : ℝ)
    (hE : ∀ l n : ℤ, 1 ≤ |l| → |l| ≤ (ct.L ℓ : ℤ) ^ 100 → 1 ≤ |n| →
      |n| ≤ (ct.L ℓ : ℤ) ^ 100 → ∀ v ∈ C2.endpts ct ℓ, ∀ ω : Fin N → Bool, ∀ ι : Fin q → Bool,
        FallQ ct m ρ ℓ N ms l n v ω ι ≤ E) :
    MCQ.failMassQ ct m ρ ms ℓ ≤
      ((claim_eq9_Tset ((ct.L ℓ : ℤ) ^ 100)).card *
        ((claim_eq9_Tset ((ct.L ℓ : ℤ) ^ 100)).card *
          ((C2.endpts ct ℓ).card * (2 ^ N * 2 ^ q))) * 5 : ℕ) * E := by
  set T := claim_eq9_Tset ((ct.L ℓ : ℤ) ^ 100) with hT
  set I : Finset ((ℤ × ℤ × ℕ × (Fin N → Bool) × (Fin q → Bool)) × Fin 5) :=
    (T ×ˢ T ×ˢ C2.endpts ct ℓ ×ˢ (Finset.univ : Finset (Fin N → Bool)) ×ˢ
      (Finset.univ : Finset (Fin q → Bool))) ×ˢ Finset.univ with hI
  have hcard : I.card = T.card * (T.card * ((C2.endpts ct ℓ).card * (2 ^ N * 2 ^ q))) * 5 := by
    simp [hI, Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_bool]
  have hfail : MCQ.failMassQ ct m ρ ms ℓ =
      smassQ ct m ρ ms (fun x M u t t' => MCQ.pass9Q ct m ρ ms ℓ x M u t t') := rfl
  have hmemT : ∀ l, l ∈ T ↔ 1 ≤ |l| ∧ |l| ≤ (ct.L ℓ : ℤ) ^ 100 := by
    intro l
    simp only [hT, claim_eq9_Tset, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h3, abs_le.2 ⟨h1, h2⟩⟩
    · rintro ⟨h3, h4⟩; exact ⟨abs_le.1 h4, h3⟩
  rw [hfail]
  refine (smassP_union ct m ρ ms I _ (QQ ct m ρ ms ℓ) ?_).trans ?_
  · intro x M u t t' hq
    rw [pass9Q_iff] at hq
    push_neg at hq
    obtain ⟨l, n, hl1, hl2, hn1, hn2, v, hv, ω, ι, hfail⟩ := hq
    have hmem : ∀ j : Fin 5, ((l, n, v, ω, ι), j) ∈ I := fun j => by
      simp only [hI, Finset.mem_product, Finset.mem_univ, and_true]
      exact ⟨(hmemT l).2 ⟨hl1, hl2⟩, (hmemT n).2 ⟨hn1, hn2⟩, hv⟩
    by_cases h1 : T1P ct m ρ ms x M u t t' n v ω ι
    · by_cases h2 : T2Q ct m ρ ms ℓ x M u t t' l
      · have h3 := hfail h1 h2
        by_cases hc : (ω = fun _ => false) ∧ ι = lab0 q
        · refine ⟨((l, n, v, ω, ι), 2), hmem 2, ?_⟩
          simp only [QQ]
          simp only [show (2 : Fin 5) ≠ 0 by decide, show (2 : Fin 5) ≠ 1 by decide, if_false,
            if_true]
          push_neg
          exact ⟨hc, h3⟩
        · by_cases hω : ω = fun _ => false
          · have hι : ι ≠ lab0 q := fun h => hc ⟨hω, h⟩
            refine ⟨((l, n, v, ω, ι), 4), hmem 4, ?_⟩
            simp only [QQ]
            simp only [show (4 : Fin 5) ≠ 0 by decide, show (4 : Fin 5) ≠ 1 by decide,
              show (4 : Fin 5) ≠ 2 by decide, show (4 : Fin 5) ≠ 3 by decide, if_false]
            push_neg
            exact ⟨hω, hι, h3⟩
          · refine ⟨((l, n, v, ω, ι), 3), hmem 3, ?_⟩
            simp only [QQ]
            simp only [show (3 : Fin 5) ≠ 0 by decide, show (3 : Fin 5) ≠ 1 by decide,
              show (3 : Fin 5) ≠ 2 by decide, if_false, if_true]
            push_neg
            exact ⟨hω, h3⟩
      · refine ⟨((l, n, v, ω, ι), 1), hmem 1, ?_⟩
        simp only [QQ]
        simp only [show (1 : Fin 5) ≠ 0 by decide, if_false, if_true]
        exact h2
    · refine ⟨((l, n, v, ω, ι), 0), hmem 0, ?_⟩
      simp only [QQ, if_true]
      exact h1
  · rw [← hcard]
    have : ∀ i ∈ I, smassQ ct m ρ ms (QQ ct m ρ ms ℓ i) ≤ E := by
      rintro ⟨⟨l, n, v, ω, ι⟩, j⟩ hi
      simp only [hI, Finset.mem_product, Finset.mem_univ, and_true] at hi
      obtain ⟨hl, hn, hv⟩ := hi
      have hb := hE l n ((hmemT l).1 hl).1 ((hmemT l).1 hl).2 ((hmemT n).1 hn).1
        ((hmemT n).1 hn).2 v hv ω ι
      unfold FallQ at hb
      refine le_trans ?_ hb
      fin_cases j
      · exact (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans
          (le_max_left _ _)))
      · exact (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans
          (le_max_left _ _)))
      · exact (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
      · exact (le_max_right _ _).trans (le_max_left _ _)
      · exact le_max_right _ _
    calc ∑ i ∈ I, smassQ ct m ρ ms (QQ ct m ρ ms ℓ i) ≤ ∑ _i ∈ I, E := sum_le_sum this
      _ = (I.card : ℝ) * E := by rw [Finset.sum_const, nsmul_eq_mul]

/-- one scale: from the per-test bound `C X^{-θ}` to the bound on the family failing mass
(port of `claim_eq9_step`, one more factor `2^q`). -/
theorem stepQ (ct : Ctx) (hb : 2 ≤ ct.b) (hη : 0 < ct.pr.η1) (hχ : 0 < ct.pr.χ)
    (hχ1 : ct.pr.χ ≤ 1) (θ ℓ : ℝ) (hθ : 0 < θ) (hℓ : 0 < ℓ)
    (hℓθ : 100 * (ℓ * ct.pr.η1) ≤ θ / 8) (C : ℝ) (hC : 0 ≤ C) {q : ℕ} (m : ℕ)
    (ρ : (Fin q → Bool) → ℤ) {N : ℕ} (Nmax : ℕ) (hN : N ≤ Nmax) (ms : MSched ct.H N q)
    (hE : ∀ l n : ℤ, 1 ≤ |l| → |l| ≤ (ct.L ℓ : ℤ) ^ 100 → 1 ≤ |n| →
      |n| ≤ (ct.L ℓ : ℤ) ^ 100 → ∀ v ∈ C2.endpts ct ℓ, ∀ ω : Fin N → Bool, ∀ ι : Fin q → Bool,
        FallQ ct m ρ ℓ N ms l n v ω ι ≤ C * ct.Xr ^ (-θ)) :
    MCQ.failMassQ ct m ρ ms ℓ ≤
      (45 * (2 + 1 / (θ / 4 * Real.log 2)) * 2 ^ Nmax * 2 ^ q * C) * ct.Xr ^ (-(θ / 2)) := by
  have hb1 : (1 : ℝ) < ct.b := by exact_mod_cast (by omega : 1 < ct.b)
  have hX1 : 1 ≤ ct.Xr := one_le_pow₀ hb1.le
  have hX0 : 0 < ct.Xr := by linarith
  have hdet := detQ ct m ρ ms ℓ _ hE
  set T := claim_eq9_Tset ((ct.L ℓ : ℤ) ^ 100) with hT
  set K : ℝ := 2 + 1 / (θ / 4 * Real.log 2) with hK
  set qq : ℝ := ct.Xr ^ (θ / 8) with hq
  have hq0 : 0 ≤ qq := by positivity
  have hL1 : (1 : ℝ) ≤ ct.L ℓ := by
    unfold Ctx.L; push_cast; exact one_le_pow₀ hb1.le
  have hLq : (ct.L ℓ : ℝ) ^ 100 ≤ qq := by
    have h1 := claim_eq9_L_le ct hb ℓ hℓ.le hη hχ hχ1
    have h2 : (ct.L ℓ : ℝ) ^ 100 ≤ (ct.Xr ^ (ℓ * ct.pr.η1)) ^ (100 : ℕ) :=
      pow_le_pow_left₀ (by positivity) h1 100
    rw [← Real.rpow_natCast (ct.Xr ^ (ℓ * ct.pr.η1)) 100, ← Real.rpow_mul hX0.le] at h2
    refine h2.trans (Real.rpow_le_rpow_of_exponent_le hX1 ?_)
    push_cast; linarith
  have hTc : (T.card : ℝ) ≤ 3 * qq := by
    have h := claim_eq9_cardT ((ct.L ℓ : ℤ) ^ 100) (by positivity)
    push_cast at h
    have : (1 : ℝ) ≤ (ct.L ℓ : ℝ) ^ 100 := one_le_pow₀ hL1
    linarith
  have hEc : ((C2.endpts ct ℓ).card : ℝ) ≤ K * qq ^ 2 := by
    have h1 := H4.IntQ.eq9_card_endpts ct ℓ
    have h2 := claim_eq9_nu_le ct.b hb (θ / 4) (by positivity) ct.ν
    have h3 : ((ct.b : ℝ) ^ ct.ν) ^ (θ / 4) = qq ^ 2 := by
      rw [hq, ← Real.rpow_natCast (ct.Xr ^ (θ / 8)) 2, ← Real.rpow_mul hX0.le]
      show ((ct.b : ℝ) ^ ct.ν) ^ (θ / 4) = ((ct.b : ℝ) ^ ct.ν) ^ (θ / 8 * ((2 : ℕ) : ℝ))
      congr 1; push_cast; ring
    rw [h3] at h2
    linarith
  have h2N : (2 : ℝ) ^ N ≤ 2 ^ Nmax := pow_le_pow_right₀ (by norm_num) hN
  have hq4 : qq ^ 4 * ct.Xr ^ (-θ) = ct.Xr ^ (-(θ / 2)) := by
    rw [hq, ← Real.rpow_natCast (ct.Xr ^ (θ / 8)) 4, ← Real.rpow_mul hX0.le,
      ← Real.rpow_add hX0]
    congr 1; push_cast; ring
  refine hdet.trans ?_
  push_cast
  have hCX : 0 ≤ C * ct.Xr ^ (-θ) := by positivity
  calc (T.card : ℝ) * ((T.card : ℝ) * (((C2.endpts ct ℓ).card : ℝ) * (2 ^ N * 2 ^ q))) * 5 *
        (C * ct.Xr ^ (-θ))
      ≤ (3 * qq) * ((3 * qq) * ((K * qq ^ 2) * (2 ^ Nmax * 2 ^ q))) * 5 * (C * ct.Xr ^ (-θ)) := by
        gcongr
    _ = 45 * K * 2 ^ Nmax * 2 ^ q * C * (qq ^ 4 * ct.Xr ^ (-θ)) := by ring
    _ = _ := by rw [hq4]

end MCQ9

/-- a per-test failing-mass bound for the family, `θ` and `ℓ1` before `P`, under a guard `G`
on the regime point (`G = fun _ => True` for the unguarded form). -/
def Eq9BndMCQ (G : Prm → Prop) (b d q : ℕ) (F : MCQ9.FTy q) : Prop :=
  RegimeQU d (fun pr => G pr → ∃ θ : ℝ, 0 < θ ∧ ∃ ℓ1 : ℝ, 0 < ℓ1 ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ1 →
    ∀ Nmax : ℕ, ∃ η : ℝ, 0 < η ∧ ForPU b d pr (fun _ cts =>
    ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ m : ℕ, ∀ ρ : (Fin q → Bool) → ℤ,
      FamOK b ν η m ρ → ∀ N ≤ Nmax, ∀ ms : MSched (cts ν).H N q, (cts ν).SchedOK ms.s →
      ∀ l n : ℤ, 1 ≤ |l| → |l| ≤ ((cts ν).L ℓ : ℤ) ^ 100 → 1 ≤ |n| →
        |n| ≤ ((cts ν).L ℓ : ℤ) ^ 100 → ∀ v ∈ C2.endpts (cts ν) ℓ, ∀ ω : Fin N → Bool,
          ∀ ι : Fin q → Bool, F (cts ν) m ρ ℓ N ms l n v ω ι ≤ C * (cts ν).Xr ^ (-θ)))

theorem eq9_bnd_maxMCQ (G : Prm → Prop) (b : ℕ) (hb : 2 ≤ b) (d q : ℕ) (F F' : MCQ9.FTy q)
    (hF : Eq9BndMCQ G b d q F) (hF' : Eq9BndMCQ G b d q F') :
    Eq9BndMCQ G b d q (fun ct m ρ ℓ N ms l n v ω ι =>
      max (F ct m ρ ℓ N ms l n v ω ι) (F' ct m ρ ℓ N ms l n v ω ι)) := by
  refine regimeQU_mono (regimeQU_and hF hF') ?_
  rintro pr ⟨H1', H2'⟩ hG
  obtain ⟨θ1, hθ1, ℓ1, hℓ1, H1⟩ := H1' hG
  obtain ⟨θ2, hθ2, ℓ2, hℓ2, H2⟩ := H2' hG
  refine ⟨min θ1 θ2, lt_min hθ1 hθ2, min ℓ1 ℓ2, lt_min hℓ1 hℓ2, fun ℓ hℓ hℓ' Nmax => ?_⟩
  obtain ⟨η1, hη1, K1'⟩ := H1 ℓ hℓ (lt_of_lt_of_le hℓ' (min_le_left _ _)) Nmax
  obtain ⟨η2, hη2, K2'⟩ := H2 ℓ hℓ (lt_of_lt_of_le hℓ' (min_le_right _ _)) Nmax
  refine ⟨min η1 η2, lt_min hη1 hη2, ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨C1, hC1, ν1', K1⟩ := K1' P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨C2, hC2, ν2, K2⟩ := K2' P hPd hlead CP hCP ν1 bands hbands
  refine ⟨max C1 C2, le_trans hC1 (le_max_left _ _), max ν1' ν2,
    fun ν hν m ρ hF N hN ms hs l n h1 h2 h3 h4 v hv ω ι => ?_⟩
  set ct : Ctx := ⟨b, P, withCP pr CP, ν, bands ν⟩ with hct
  have hb1 : 1 ≤ b := by omega
  have hX : 1 ≤ ct.Xr := one_le_pow₀ (by exact_mod_cast hb1)
  have hX0 : 0 ≤ ct.Xr := by linarith
  have mono : ∀ θ, min θ1 θ2 ≤ θ → ∀ C0, C0 ≤ max C1 C2 → 0 ≤ C0 →
      C0 * ct.Xr ^ (-θ) ≤ max C1 C2 * ct.Xr ^ (-min θ1 θ2) := by
    intro θ hθ C0 hC0 hC00
    exact mul_le_mul hC0 (Real.rpow_le_rpow_of_exponent_le hX (by linarith))
      (Real.rpow_nonneg hX0 _) (le_trans hC00 hC0)
  exact max_le
    ((K1 ν (le_of_max_le_left hν) m ρ (famOK_mono hb1 (min_le_left _ _) hF) N hN ms hs l n
        h1 h2 h3 h4 v hv ω ι).trans (mono θ1 (min_le_left _ _) C1 (le_max_left _ _) hC1))
    ((K2 ν (le_of_max_le_right hν) m ρ (famOK_mono hb1 (min_le_right _ _) hF) N hN ms hs l n
        h1 h2 h3 h4 v hv ω ι).trans (mono θ2 (min_le_right _ _) C2 (le_max_right _ _) hC2))

theorem eq9_bnd_monoMCQ (G : Prm → Prop) (b d q : ℕ) (F F' : MCQ9.FTy q)
    (hFG : ∀ ct m ρ ℓ N ms l n v ω ι, F ct m ρ ℓ N ms l n v ω ι ≤ F' ct m ρ ℓ N ms l n v ω ι)
    (hG : Eq9BndMCQ G b d q F') : Eq9BndMCQ G b d q F := by
  refine regimeQU_mono hG ?_
  intro pr H' hg
  obtain ⟨θ, hθ, ℓ1, hℓ1, H⟩ := H' hg
  refine ⟨θ, hθ, ℓ1, hℓ1, fun ℓ hℓ hℓ' Nmax => ?_⟩
  obtain ⟨η, hη, K'⟩ := H ℓ hℓ hℓ' Nmax
  refine ⟨η, hη, ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨C, hC, ν0, K⟩ := K' P hPd hlead CP hCP ν1 bands hbands
  exact ⟨C, hC, ν0, fun ν hν m ρ hF N hN ms hs l n h1 h2 h3 h4 v hv ω ι =>
    (hFG _ _ _ _ _ _ _ _ _ _ _).trans (K ν hν m ρ hF N hN ms hs l n h1 h2 h3 h4 v hv ω ι)⟩

set_option maxHeartbeats 2000000 in
/-- **PROVED** (from the five per-test bounds, guard `G`): the failing mass of the family tests
is power-small, with `ℓ0 = min ℓ1 (θ/(800η₁))` and the saving `θ/2` before `P` (port of
`eq9U_of_bnds`). With `G = SepPlusAt d` this is mcA's `Eq9MCG` (definitionally). -/
theorem eq9WQ_of_bnds (G : Prm → Prop) (b : ℕ) (hb : 2 ≤ b) (d q : ℕ)
    (h1 : Eq9BndMCQ G b d q MCQ9.F1Q) (h2 : Eq9BndMCQ G b d q MCQ9.F2Q)
    (h3 : Eq9BndMCQ G b d q MCQ9.F3Q) (h4 : Eq9BndMCQ G b d q MCQ9.F4Q)
    (h5 : Eq9BndMCQ G b d q MCQ9.F5Q) :
    RegimeQU d (fun pr => G pr → ∃ ℓ0 : ℝ, 0 < ℓ0 ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ0 → ∀ Nmax : ℕ,
      ∃ c : ℝ, 0 < c ∧ ∃ η : ℝ, 0 < η ∧
      ForPU b d pr (fun _ cts => ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
        ∀ m : ℕ, ∀ ρ : (Fin q → Bool) → ℤ, FamOK b ν η m ρ →
        ∀ N ≤ Nmax, ∀ ms : MSched (cts ν).H N q, (cts ν).SchedOK ms.s →
          MCQ.failMassQ (cts ν) m ρ ms ℓ ≤ C * ((b : ℝ) ^ ν) ^ (-c))) := by
  have hbas : RegimeQU d (fun pr => 0 < pr.η1 ∧ 0 < pr.χ ∧ pr.χ ≤ 1) := by
    intro m E hE a0 c0 l' ha1 ha2 hc0 hs
    exact ⟨0, fun k _ _ => ⟨1, one_pos, fun η1 h1 _ => ⟨1, one_pos, fun χ h3 h4 => ⟨h1, h3, h4.le⟩⟩⟩⟩
  have hall := eq9_bnd_maxMCQ G b hb d q _ _ (eq9_bnd_maxMCQ G b hb d q _ _
    (eq9_bnd_maxMCQ G b hb d q _ _ (eq9_bnd_maxMCQ G b hb d q _ _ h1 h2) h3) h4) h5
  refine regimeQU_mono (regimeQU_and hbas hall) ?_
  rintro pr ⟨⟨hη, hχ, hχ1⟩, H'⟩ hg
  obtain ⟨θ, hθ, ℓ1, hℓ1, H⟩ := H' hg
  refine ⟨min ℓ1 (θ / (800 * pr.η1)), lt_min hℓ1 (by positivity), fun ℓ hℓ hℓ0 Nmax => ?_⟩
  have hℓθ : 100 * (ℓ * pr.η1) ≤ θ / 8 := by
    have h := lt_of_lt_of_le hℓ0 (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at h
    nlinarith
  obtain ⟨η, hη0, K'⟩ := H ℓ hℓ (lt_of_lt_of_le hℓ0 (min_le_left _ _)) Nmax
  refine ⟨θ / 2, by positivity, η, hη0, ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨C, hC, ν0, HC⟩ := K' P hPd hlead CP hCP ν1 bands hbands
  set cts : ℕ → Ctx := fun ν => ⟨b, P, withCP pr CP, ν, bands ν⟩ with hcts
  refine ⟨45 * (2 + 1 / (θ / 4 * Real.log 2)) * 2 ^ Nmax * 2 ^ q * C, ?_, ν0,
    fun ν hν m ρ hF N hN ms hs => ?_⟩
  · have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  exact MCQ9.stepQ (cts ν) hb hη hχ hχ1 θ ℓ hθ hℓ hℓθ C hC m ρ Nmax hN ms
    (fun l n a1 a2 a3 a4 v hv ω ι => HC ν hν m ρ hF N hN ms hs l n a1 a2 a3 a4 v hv ω ι)

/-- **PROVED**: the five unguarded per-test bounds give `Eq9MC`. -/
theorem eq9MCQd_of_bnds (b : ℕ) (hb : 2 ≤ b) (d q : ℕ)
    (h1 : Eq9BndMCQ (fun _ => True) b d q MCQ9.F1Q) (h2 : Eq9BndMCQ (fun _ => True) b d q MCQ9.F2Q)
    (h3 : Eq9BndMCQ (fun _ => True) b d q MCQ9.F3Q) (h4 : Eq9BndMCQ (fun _ => True) b d q MCQ9.F4Q)
    (h5 : Eq9BndMCQ (fun _ => True) b d q MCQ9.F5Q) : RegimeQU d (fun pr => ∃ ℓ0 : ℝ, 0 < ℓ0 ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ0 → ∀ Nmax : ℕ,
      ∃ c : ℝ, 0 < c ∧ ∃ η : ℝ, 0 < η ∧
      ForPU b d pr (fun _ cts => ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
        ∀ m : ℕ, ∀ ρ : (Fin q → Bool) → ℤ, FamOK b ν η m ρ →
        ∀ N ≤ Nmax, ∀ ms : MSched (cts ν).H N q, (cts ν).SchedOK ms.s →
          MCQ.failMassQ (cts ν) m ρ ms ℓ ≤ C * ((b : ℝ) ^ ν) ^ (-c))) :=
  regimeQU_mono (eq9WQ_of_bnds (fun _ => True) b hb d q h1 h2 h3 h4 h5)
    (fun _ h => h trivial)

/-- **`Eq9MCQ` from the five per-test bounds** (PROVED). -/
theorem eq9MCQ_of_bnds (b : ℕ) (hb : 2 ≤ b) (q : ℕ)
    (h1 : Eq9BndMCQ (fun _ => True) b 2 q MCQ9.F1Q) (h2 : Eq9BndMCQ (fun _ => True) b 2 q MCQ9.F2Q)
    (h3 : Eq9BndMCQ (fun _ => True) b 2 q MCQ9.F3Q) (h4 : Eq9BndMCQ (fun _ => True) b 2 q MCQ9.F4Q)
    (h5 : Eq9BndMCQ (fun _ => True) b 2 q MCQ9.F5Q) : Eq9MCQ b q :=
  eq9MCQd_of_bnds b hb 2 q h1 h2 h3 h4 h5

end H4P.HL.UR.DC.IntMCQD2

#print axioms H4P.HL.UR.DC.IntMCQD2.MCQ9.detQ
#print axioms H4P.HL.UR.DC.IntMCQD2.MCQ9.stepQ
#print axioms H4P.HL.UR.DC.IntMCQD2.eq9WQ_of_bnds
#print axioms H4P.HL.UR.DC.IntMCQD2.eq9MCQ_of_bnds
