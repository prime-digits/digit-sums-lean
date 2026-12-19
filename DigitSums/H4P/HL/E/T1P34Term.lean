import DigitSums.H4P.HL.E.T1P34Mu

/-!
# T1P34 (one term): [TZ18, Prop. 3.4] for `K' = 0, 1, 2` at one point, any family of `U`-duals

A `U`-dual (`UD`) is a generalized dual `E_{θ ∈ Θ} ∏_{ω ≠ 0} f_ω(x + ω · V(θ))` with a step `q`
and a length `L` such that it is `2 m r T / L`-almost invariant under the box `□((qr)[T]^m)`
for every `r ≥ 0` (`UD.Good`); both the `U^{D_*}_{q[L]}` duals of [TZ18, Thm 2.6] and the lifted
`U¹_{q[L]}` duals are `Good` (`UD.good_qL`, `UD.good_U1`).

For a finite family of `Good` `U`-duals, clearing denominators with `Q = ∏ q_j` gives
(`termK0`, `termK1`, `termK2`) at a point where `MajorantM4` holds with accuracy `ε`:
`|E (μ-1) X ∏_j F_j| ≤ #ι (2 m Q_b T / L_min) · 3 + β`, `X ∈ {1, G, G G'}` for averaged box
duals `G, G'` of the polynomial family `P`, `β = ∑_{D ∈ {m, m+D', m+2D'}} (2^{2^D} ε)^{2^{-D}}`.
-/

open Finset MvPolynomial
open H4P.SpecHL H4P.HL2a H4P.HL H4P.HL.C3 H4P.HL.D.R15 H4P.HL.D.R8

namespace H4P.HL.E.T1Dens

open H4P.HL.E.R9f.CFZBox
open T1Core (aOf SOf hBox)

/-- A `U`-type dual. -/
structure UD (N m : ℕ) where
  Θ : Finset (Fin m → ℤ × ℤ)
  V : (Fin m → ℤ × ℤ) → Fin m → ℤ
  f : (Fin m → Bool) → ZMod N → ℝ
  q : ℕ
  L : ℕ

noncomputable def UD.ev {N m : ℕ} (u : UD N m) (x : ZMod N) : ℝ := gDual u.Θ u.V u.f x

def UD.Good {N m : ℕ} (u : UD N m) (T : ℕ) : Prop :=
  (∀ ω y, |u.f ω y| ≤ 1) ∧ 1 ≤ u.q ∧ 1 ≤ u.L ∧
    ∀ r : ℤ, 0 ≤ r → ShiftInv u.Θ u.V (fun _ => (u.q : ℤ) * r) (fun _ => Icc (1 : ℤ) T)
      (2 * m * r * T / u.L)

theorem UD.abs_ev_le {N m : ℕ} {u : UD N m} {T : ℕ} (hu : u.Good T) (x : ZMod N) :
    |u.ev x| ≤ 1 := abs_gDual_le _ _ _ hu.1 x

/-- The `U^{m}_{q[L]}` dual of a `1`-bounded `g`. -/
def UD.qL {N : ℕ} (m q L : ℕ) (g : ZMod N → ℝ) : UD N m :=
  ⟨ThL m L, VqL (q : ℤ), fun _ => g, q, L⟩

/-- The lifted `U¹_{q[L]}` dual of a `1`-bounded `s`. -/
def UD.U1 {N : ℕ} (m q L : ℕ) (s : ZMod N → ℝ) : UD N m :=
  ⟨ThL m L, VU1 (q : ℤ), fU1 s, q, L⟩

theorem UD.good_qL {N : ℕ} (m q L T : ℕ) (g : ZMod N → ℝ) (hg : ∀ y, |g y| ≤ 1) (hq : 1 ≤ q)
    (hL : 1 ≤ L) : (UD.qL m q L g).Good T :=
  ⟨fun _ y => hg y, hq, hL, fun r hr => shiftInv_qL hL (q : ℤ) r hr⟩

theorem UD.good_U1 {N : ℕ} (m q L T : ℕ) (s : ZMod N → ℝ) (hs : ∀ y, |s y| ≤ 1) (hq : 1 ≤ q)
    (hL : 1 ≤ L) : (UD.U1 m q L s).Good T :=
  ⟨fun ω y => abs_fU1_le s hs ω y, hq, hL, fun r hr => shiftInv_U1 hL (q : ℤ) r hr⟩

theorem shiftInv_mono {m : ℕ} {β : Type*} {Θ : Finset β} {V : β → Fin m → ℤ} {a : Fin m → ℤ}
    {S : Fin m → Finset ℤ} {δ δ' : ℝ} (h : ShiftInv Θ V a S δ) (hδ : δ ≤ δ') :
    ShiftInv Θ V a S δ' := fun p hp g hg => (h p hp g hg).trans hδ

/-- The clearing modulus of a family. -/
def Qof {N m : ℕ} {ι : Type*} [Fintype ι] (D : ι → UD N m) : ℕ := ∏ j, (D j).q

theorem Qof_pos {N m : ℕ} {ι : Type*} [Fintype ι] {D : ι → UD N m} {T : ℕ}
    (hD : ∀ j, (D j).Good T) : 1 ≤ Qof D :=
  Nat.one_le_iff_ne_zero.2 (prod_ne_zero_iff.2 fun j _ => by have := (hD j).2.1; omega)

theorem Qof_le {N m : ℕ} {ι : Type*} [Fintype ι] {D : ι → UD N m} {qm : ℕ}
    (hq : ∀ j, (D j).q ≤ qm) : Qof D ≤ qm ^ Fintype.card ι := by
  unfold Qof
  calc ∏ j, (D j).q ≤ ∏ _j : ι, qm := prod_le_prod' fun j _ => hq j
    _ = qm ^ Fintype.card ι := by simp

/-- Every member of a `Good` family is almost invariant under `□(Q[T]^m)`, `Q = ∏ q_j`. -/
theorem family_shiftInv {N m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (D : ι → UD N m)
    {T Lmin : ℕ} (hD : ∀ j, (D j).Good T) (hLmin : 1 ≤ Lmin) (hL : ∀ j, Lmin ≤ (D j).L) (j : ι) :
    ShiftInv (D j).Θ (D j).V (fun _ => ((Qof D : ℕ) : ℤ)) (fun _ => Icc (1 : ℤ) T)
      (2 * m * (Qof D : ℕ) * T / Lmin) := by
  set r : ℕ := ∏ j' ∈ univ.erase j, (D j').q
  have hQ : Qof D = (D j).q * r := (mul_prod_erase univ (fun j => (D j).q) (mem_univ j)).symm
  have h := (hD j).2.2.2 (r : ℤ) (by positivity)
  have e : ((D j).q : ℤ) * (r : ℤ) = ((Qof D : ℕ) : ℤ) := by rw [hQ]; push_cast; ring
  rw [e] at h
  refine shiftInv_mono h ?_
  have hrQ : (r : ℝ) ≤ (Qof D : ℕ) := by
    rw [hQ]; push_cast
    have : (1 : ℝ) ≤ (D j).q := by exact_mod_cast (hD j).2.1
    nlinarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
  have hL1 : (0 : ℝ) < Lmin := by exact_mod_cast hLmin
  have hLj : (Lmin : ℝ) ≤ (D j).L := by exact_mod_cast hL j
  push_cast
  calc 2 * (m : ℝ) * r * T / (D j).L ≤ 2 * m * r * T / Lmin :=
        div_le_div_of_nonneg_left (by positivity) hL1 hLj
    _ ≤ 2 * m * (Qof D : ℕ) * T / Lmin := by
        refine div_le_div_of_nonneg_right ?_ hL1.le
        have : (0 : ℝ) ≤ 2 * m := by positivity
        have : (0 : ℝ) ≤ T := by positivity
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrQ (by positivity))
          (by positivity)

/-- **One term, abstract `ν₀`.** -/
theorem term_clear {N m : ℕ} [NeZero N] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : ι → UD N m) {T Lmin : ℕ} (hT1 : 1 ≤ T) (hD : ∀ j, (D j).Good T) (hLmin : 1 ≤ Lmin)
    (hL : ∀ j, Lmin ≤ (D j).L) (ν0 : ZMod N → ℝ) {B : ℝ}
    (hB : ∀ F : (Fin m → Bool) → ZMod N → ℝ, (∀ ω y, |F ω y| ≤ 1) →
      |avg univ (fun x => ν0 x * boxDualGen (fun _ => ((Qof D : ℕ) : ℤ))
        (fun _ => Icc (1 : ℤ) T) F x)| ≤ B) :
    |avg univ (fun x => ν0 x * ∏ j, (D j).ev x)| ≤
      Fintype.card ι * (2 * m * (Qof D : ℕ) * T / Lmin) * avg univ (fun x => |ν0 x|) + B :=
  clear_gen (fun _ => ((Qof D : ℕ) : ℤ)) (fun _ => Icc (1 : ℤ) T)
    (fun _ => nonempty_Icc.2 (by exact_mod_cast hT1)) ν0 (fun j => (D j).Θ) (fun j => (D j).V)
    (fun j => (D j).f) (fun j => (hD j).1) (family_shiftInv D hD hLmin hL) hB

/-! ## The point hypotheses -/

/-- Everything needed at one point `(X, H, b, r, y, u, j)` with `N_TZ`, `MajorantM4` accuracy `ε`,
clearing box `□(Q[T]^m)` (`Q ≤ Q_b`), box family `P` on `[M]^{s_0}`. -/
structure PtHyp (d : ℕ) (Lmax Cc : ℝ) (χ : ℝ → ℝ) (w : ℕ) (Rr : ℝ) (b r j : ℕ) (y u : ℤ)
    (Nt : ℕ) [NeZero Nt] (Hr AC ε : ℝ) (m s0 D' : ℕ) (P : Fin D' → MvPolynomial (Fin s0) ℤ)
    (T M : ℕ) (Qb B0 : ℝ) : Prop where
  hM : MPt d Lmax Cc χ w Rr b r y u Nt Hr AC ε
  hj : j ≤ d
  hε : 0 ≤ ε
  hd : 1 ≤ d
  hm : 1 ≤ m
  hσC : ((s0 + s0 + 2 * (m + (D' + D')) : ℕ) : ℝ) + 1 ≤ Cc
  hL : ((2 ^ (m + (D' + D')) : ℕ) : ℝ) ≤ Lmax
  hT : Hr ≤ T ∧ T ≤ Nt
  hT1 : 1 ≤ T
  hMr : Hr ≤ M
  hM2 : 2 * M + 1 ≤ Nt
  hM1 : 1 ≤ M
  hNt : Hr ≤ Nt
  hne : ∀ i, P i ≠ 0
  hdeg : ∀ i, (P i).totalDegree ≤ d - 1
  hB0 : 0 ≤ B0
  hcoef : ∀ i s, |((P i).coeff s : ℝ)| ≤ B0
  hQb1 : 1 ≤ Qb
  hQB : ((m + (D' + D') : ℕ) : ℝ) * Qb ≤ AC
  hPB : ((m + (D' + D') : ℕ) : ℝ) * B0 ≤ AC
  hrange : ((m + (D' + D') : ℕ) : ℝ) *
      (max Qb (((d - 1 + 1) ^ (s0 + s0) : ℕ) * B0 * (M : ℝ) ^ (d - 1)) * max (T : ℝ) M) ≤ AC * Nt
  hνpos : ∀ z, 0 ≤ mT χ w Rr (bJ b r j) y u Nt z
  hEν : avg univ (fun z => mT χ w Rr (bJ b r j) y u Nt z) ≤ 2

/-- `β = ∑_{D ∈ {m, m+D', m+2D'}} (2^{2^D} ε)^{2^{-D}}`. -/
noncomputable def betaB (m D' : ℕ) (ε : ℝ) : ℝ :=
  (2 ^ (2 ^ m) * ε) ^ ((2 ^ m : ℕ) : ℝ)⁻¹ + (2 ^ (2 ^ (m + D')) * ε) ^ ((2 ^ (m + D') : ℕ) : ℝ)⁻¹ +
    (2 ^ (2 ^ (m + (D' + D'))) * ε) ^ ((2 ^ (m + (D' + D')) : ℕ) : ℝ)⁻¹

section Pt

variable {d : ℕ} {Lmax Cc : ℝ} {χ : ℝ → ℝ} {w : ℕ} {Rr : ℝ} {b r j : ℕ} {y u : ℤ}
    {Nt : ℕ} [NeZero Nt] {Hr AC ε : ℝ} {m s0 D' : ℕ} {P : Fin D' → MvPolynomial (Fin s0) ℤ}
    {T M : ℕ} {Qb B0 : ℝ}

theorem PtHyp.AC_nonneg (h : PtHyp d Lmax Cc χ w Rr b r j y u Nt Hr AC ε m s0 D' P T M Qb B0) :
    0 ≤ AC := le_trans (by have := h.hQb1; positivity) h.hQB

theorem PtHyp.avg_abs_le (h : PtHyp d Lmax Cc χ w Rr b r j y u Nt Hr AC ε m s0 D' P T M Qb B0) :
    avg univ (fun z => |mT χ w Rr (bJ b r j) y u Nt z - 1|) ≤ 3 := by
  have e : ∀ z, |mT χ w Rr (bJ b r j) y u Nt z - 1| ≤ mT χ w Rr (bJ b r j) y u Nt z + 1 := by
    intro z; have := h.hνpos z; rw [abs_le]; constructor <;> linarith
  refine (avg_le_avg fun z _ => e z).trans ?_
  rw [avg_add, avg_const univ_nonempty]
  linarith [h.hEν]

theorem betaB_nonneg (m D' : ℕ) {ε : ℝ} (hε : 0 ≤ ε) : 0 ≤ betaB m D' ε := by
  unfold betaB; positivity

theorem le_betaB_1 (m D' : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    (2 ^ (2 ^ m) * ε) ^ ((2 ^ m : ℕ) : ℝ)⁻¹ ≤ betaB m D' ε := by
  unfold betaB
  have := Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ (2 ^ (m + D')) * ε)
    ((2 ^ (m + D') : ℕ) : ℝ)⁻¹
  have := Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ (2 ^ (m + (D' + D'))) * ε)
    ((2 ^ (m + (D' + D')) : ℕ) : ℝ)⁻¹
  linarith

theorem le_betaB_2 (m D' : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    (2 ^ (2 ^ (m + D')) * ε) ^ ((2 ^ (m + D') : ℕ) : ℝ)⁻¹ ≤ betaB m D' ε := by
  unfold betaB
  have := Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ (2 ^ m) * ε) ((2 ^ m : ℕ) : ℝ)⁻¹
  have := Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ (2 ^ (m + (D' + D'))) * ε)
    ((2 ^ (m + (D' + D')) : ℕ) : ℝ)⁻¹
  linarith

theorem le_betaB_3 (m D' : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    (2 ^ (2 ^ (m + (D' + D'))) * ε) ^ ((2 ^ (m + (D' + D')) : ℕ) : ℝ)⁻¹ ≤ betaB m D' ε := by
  unfold betaB
  have := Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ (2 ^ m) * ε) ((2 ^ m : ℕ) : ℝ)⁻¹
  have := Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ (2 ^ (m + D')) * ε)
    ((2 ^ (m + D') : ℕ) : ℝ)⁻¹
  linarith

theorem PtHyp.Q_le (h : PtHyp d Lmax Cc χ w Rr b r j y u Nt Hr AC ε m s0 D' P T M Qb B0)
    {ι : Type*} [Fintype ι] {D : ι → UD Nt m} {qm : ℕ} (hq : ∀ j, (D j).q ≤ qm)
    (hQb : ((qm ^ Fintype.card ι : ℕ) : ℝ) ≤ Qb) : ((Qof D : ℕ) : ℝ) ≤ Qb :=
  le_trans (by exact_mod_cast Qof_le hq) hQb

theorem PtHyp.shift_le (h : PtHyp d Lmax Cc χ w Rr b r j y u Nt Hr AC ε m s0 D' P T M Qb B0)
    {ι : Type*} [Fintype ι] {D : ι → UD Nt m} {qm Lmin : ℕ} (hLmin : 1 ≤ Lmin)
    (hq : ∀ j, (D j).q ≤ qm) (hQb : ((qm ^ Fintype.card ι : ℕ) : ℝ) ≤ Qb) {A : ℝ}
    (hA : A ≤ 3) (hA0 : 0 ≤ A) :
    Fintype.card ι * (2 * m * (Qof D : ℕ) * T / Lmin) * A ≤
      Fintype.card ι * (2 * m * Qb * T / Lmin) * 3 := by
  have hQ := h.Q_le hq hQb
  have hL : (0 : ℝ) < Lmin := by exact_mod_cast hLmin
  have h1 : 2 * (m : ℝ) * (Qof D : ℕ) * T / Lmin ≤ 2 * m * Qb * T / Lmin := by
    refine div_le_div_of_nonneg_right ?_ hL.le
    have : (0 : ℝ) ≤ T := by positivity
    have : (0 : ℝ) ≤ 2 * m := by positivity
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQ (by positivity)) (by positivity)
  have h0 : 0 ≤ 2 * (m : ℝ) * (Qof D : ℕ) * T / Lmin := by positivity
  calc Fintype.card ι * (2 * m * (Qof D : ℕ) * T / Lmin) * A
      ≤ Fintype.card ι * (2 * m * Qb * T / Lmin) * 3 := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) hA hA0 ?_
        exact mul_nonneg (by positivity) (h0.trans h1)

theorem two_mul_le_of (m s0 D' : ℕ) {Cc : ℝ}
    (h : ((s0 + s0 + 2 * (m + (D' + D')) : ℕ) : ℝ) + 1 ≤ Cc) : ((2 * m : ℕ) : ℝ) + 1 ≤ Cc := by
  refine le_trans ?_ h
  have : ((2 * m : ℕ) : ℝ) ≤ ((s0 + s0 + 2 * (m + (D' + D')) : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 2 * m ≤ s0 + s0 + 2 * (m + (D' + D')))
  linarith

theorem pow_two_le_of {a b : ℕ} (hab : a ≤ b) {Lmax : ℝ} (h : ((2 ^ b : ℕ) : ℝ) ≤ Lmax) :
    ((2 ^ a : ℕ) : ℝ) ≤ Lmax :=
  le_trans (by exact_mod_cast Nat.pow_le_pow_right (by norm_num) hab) h

theorem E1_le_E2 (d s0 : ℕ) {B0 : ℝ} (hB0 : 0 ≤ B0) (M : ℕ) :
    (((d - 1 + 1) ^ s0 : ℕ) : ℝ) * B0 * (M : ℝ) ^ (d - 1) ≤
      (((d - 1 + 1) ^ (s0 + s0) : ℕ) : ℝ) * B0 * (M : ℝ) ^ (d - 1) := by
  have : (((d - 1 + 1) ^ s0 : ℕ) : ℝ) ≤ (((d - 1 + 1) ^ (s0 + s0) : ℕ) : ℝ) := by
    exact_mod_cast Nat.pow_le_pow_right (by omega) (by omega)
  have : (0 : ℝ) ≤ (M : ℝ) ^ (d - 1) := by positivity
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by assumption) hB0) this

/-- **Term bound, `K' = 0`.** -/
theorem termK0 (h : PtHyp d Lmax Cc χ w Rr b r j y u Nt Hr AC ε m s0 D' P T M Qb B0)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (D : ι → UD Nt m) (hD : ∀ j, (D j).Good T)
    {qm Lmin : ℕ} (hLmin : 1 ≤ Lmin) (hL : ∀ j, Lmin ≤ (D j).L) (hq : ∀ j, (D j).q ≤ qm)
    (hQb : ((qm ^ Fintype.card ι : ℕ) : ℝ) ≤ Qb) :
    |avg univ (fun x => (mT χ w Rr (bJ b r j) y u Nt x - 1) * ∏ j, (D j).ev x)| ≤
      Fintype.card ι * (2 * m * Qb * T / Lmin) * 3 + betaB m D' ε := by
  have hQ := h.Q_le hq hQb
  have hQ1 : 1 ≤ Qof D := Qof_pos hD
  have hAC := h.AC_nonneg
  have hmD : (m : ℝ) ≤ ((m + (D' + D') : ℕ) : ℝ) := by exact_mod_cast (by omega)
  have key := term_clear D h.hT1 hD hLmin hL (fun x => mT χ w Rr (bJ b r j) y u Nt x - 1)
    (B := (2 ^ (2 ^ m) * ε) ^ ((2 ^ m : ℕ) : ℝ)⁻¹) (fun F hF => by
      rw [avg_mul_boxDualGen_eq_boxInner]
      refine (abs_boxInner_update_le _ _ _ F hF).trans ?_
      refine Real.rpow_le_rpow (abs_nonneg _) ?_ (by positivity)
      refine guU_sub h.hM h.hj h.hε h.hd m _ (by exact_mod_cast (by omega : (Qof D : ℤ) ≠ 0)) T
        (two_mul_le_of m s0 D' h.hσC) (pow_two_le_of (by omega) h.hL) h.hT h.hT1 h.hNt ?_ ?_
      · have : |(((Qof D : ℕ) : ℤ) : ℝ)| ≤ Qb := by simpa using hQ
        calc (m : ℝ) * |(((Qof D : ℕ) : ℤ) : ℝ)| ≤ ((m + (D' + D') : ℕ) : ℝ) * Qb :=
              mul_le_mul hmD this (abs_nonneg _) (by positivity)
          _ ≤ AC := h.hQB
      · refine le_trans ?_ h.hrange
        have hq' : |(((Qof D : ℕ) : ℤ) : ℝ)| ≤ max Qb (((d - 1 + 1) ^ (s0 + s0) : ℕ) * B0 *
            (M : ℝ) ^ (d - 1)) := by simpa using hQ.trans (le_max_left _ _)
        have hT' : (T : ℝ) ≤ max (T : ℝ) M := le_max_left _ _
        exact mul_le_mul hmD (mul_le_mul hq' hT' (by positivity) ((abs_nonneg _).trans hq'))
          (by positivity) (by positivity))
  refine key.trans (add_le_add ?_ (le_betaB_1 m D' h.hε))
  exact h.shift_le hLmin hq hQb h.avg_abs_le (avg_nonneg fun _ _ => abs_nonneg _)

theorem avg_abs_mul_le (h : PtHyp d Lmax Cc χ w Rr b r j y u Nt Hr AC ε m s0 D' P T M Qb B0)
    (G : ZMod Nt → ℝ) (hG : ∀ x, |G x| ≤ 1) :
    avg univ (fun x => |(mT χ w Rr (bJ b r j) y u Nt x - 1) * G x|) ≤ 3 := by
  refine le_trans (avg_le_avg fun x _ => ?_) h.avg_abs_le
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_left (hG x) (abs_nonneg _)).trans (by simp)

/-- **Term bound, `K' = 1`.** -/
theorem termK1 (h : PtHyp d Lmax Cc χ w Rr b r j y u Nt Hr AC ε m s0 D' P T M Qb B0)
    (g : (Fin D' → Bool) → ZMod Nt → ℝ) (hg : ∀ ω, ω ≠ (fun _ => false) → ∀ y, |g ω y| ≤ 1)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (D : ι → UD Nt m) (hD : ∀ j, (D j).Good T)
    {qm Lmin : ℕ} (hLmin : 1 ≤ Lmin) (hL : ∀ j, Lmin ≤ (D j).L) (hq : ∀ j, (D j).q ≤ qm)
    (hQb : ((qm ^ Fintype.card ι : ℕ) : ℝ) ≤ Qb) :
    |avg univ (fun x => (mT χ w Rr (bJ b r j) y u Nt x - 1) *
        T1Core.Densify.AD (hBox s0 M) (aOf P) (SOf D' M) g x * ∏ j, (D j).ev x)| ≤
      Fintype.card ι * (2 * m * Qb * T / Lmin) * 3 + betaB m D' ε := by
  have hQ := h.Q_le hq hQb
  have hQ1 : 1 ≤ Qof D := Qof_pos hD
  have hAC := h.AC_nonneg
  have hmD : ((m + D' : ℕ) : ℝ) ≤ ((m + (D' + D') : ℕ) : ℝ) := by exact_mod_cast (by omega)
  have hAD : ∀ x, |T1Core.Densify.AD (hBox s0 M) (aOf P) (SOf D' M) g x| ≤ 1 :=
    T1Core.abs_AD_le_one _ _ _ g hg
  have key := term_clear D h.hT1 hD hLmin hL
    (fun x => (mT χ w Rr (bJ b r j) y u Nt x - 1) *
      T1Core.Densify.AD (hBox s0 M) (aOf P) (SOf D' M) g x)
    (B := (2 ^ (2 ^ (m + D')) * ε) ^ ((2 ^ (m + D') : ℕ) : ℝ)⁻¹) (fun F hF => by
      refine (pairing_AD_le _ _ _ (aOf P) (SOf D' M) _ g hg F hF).trans ?_
      refine Real.rpow_le_rpow (avg_nonneg fun _ _ => abs_nonneg _) ?_ (by positivity)
      have hq' : |(((Qof D : ℕ) : ℤ) : ℝ)| ≤ Qb := by simpa using hQ
      refine B1_bound h.hM h.hj h.hε h.hd h.hm _ (by exact_mod_cast (by omega : (Qof D : ℤ) ≠ 0))
        P T M ?_ (pow_two_le_of (by omega) h.hL) h.hT h.hT1 h.hMr h.hM2 h.hM1 h.hNt h.hne h.hdeg
        h.hB0 h.hcoef ?_ ?_ ?_
      · refine le_trans ?_ h.hσC
        have : ((s0 + 2 * (m + D') : ℕ) : ℝ) ≤ ((s0 + s0 + 2 * (m + (D' + D')) : ℕ) : ℝ) := by
          exact_mod_cast (by omega)
        linarith
      · exact (mul_le_mul hmD hq' (abs_nonneg _) (by positivity)).trans h.hQB
      · exact (mul_le_mul_of_nonneg_right hmD h.hB0).trans h.hPB
      · refine le_trans ?_ h.hrange
        refine mul_le_mul hmD (mul_le_mul_of_nonneg_right (max_le_max hq'
          (E1_le_E2 d s0 h.hB0 M)) (by positivity)) (by positivity) (by positivity))
  refine key.trans (add_le_add ?_ (le_betaB_2 m D' h.hε))
  exact h.shift_le hLmin hq hQb (avg_abs_mul_le h _ hAD) (avg_nonneg fun _ _ => abs_nonneg _)

/-- **Term bound, `K' = 2`.** -/
theorem termK2 (h : PtHyp d Lmax Cc χ w Rr b r j y u Nt Hr AC ε m s0 D' P T M Qb B0)
    (g g' : (Fin D' → Bool) → ZMod Nt → ℝ)
    (hg : ∀ ω, ω ≠ (fun _ => false) → ∀ y, |g ω y| ≤ 1)
    (hg' : ∀ ω, ω ≠ (fun _ => false) → ∀ y, |g' ω y| ≤ 1)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (D : ι → UD Nt m) (hD : ∀ j, (D j).Good T)
    {qm Lmin : ℕ} (hLmin : 1 ≤ Lmin) (hL : ∀ j, Lmin ≤ (D j).L) (hq : ∀ j, (D j).q ≤ qm)
    (hQb : ((qm ^ Fintype.card ι : ℕ) : ℝ) ≤ Qb) :
    |avg univ (fun x => (mT χ w Rr (bJ b r j) y u Nt x - 1) *
        (T1Core.Densify.AD (hBox s0 M) (aOf P) (SOf D' M) g x *
          T1Core.Densify.AD (hBox s0 M) (aOf P) (SOf D' M) g' x) * ∏ j, (D j).ev x)| ≤
      Fintype.card ι * (2 * m * Qb * T / Lmin) * 3 + betaB m D' ε := by
  have hQ := h.Q_le hq hQb
  have hQ1 : 1 ≤ Qof D := Qof_pos hD
  have hAC := h.AC_nonneg
  have hgg : ∀ Ω, Ω ≠ (fun _ => false) → ∀ y, |comb g g' Ω y| ≤ 1 :=
    fun Ω hΩ y => abs_comb_le' g g' hg hg' Ω hΩ y
  simp_rw [AD_mul_AD]
  have hAD : ∀ x, |T1Core.Densify.AD (hBox s0 M ×ˢ hBox s0 M)
      (fun hh => Fin.append (aOf P hh.1) (aOf P hh.2)) (Fin.append (SOf D' M) (SOf D' M))
      (comb g g') x| ≤ 1 :=
    T1Core.abs_AD_le_one _ _ _ _ hgg
  have key := term_clear D h.hT1 hD hLmin hL
    (fun x => (mT χ w Rr (bJ b r j) y u Nt x - 1) *
      T1Core.Densify.AD (hBox s0 M ×ˢ hBox s0 M)
      (fun hh => Fin.append (aOf P hh.1) (aOf P hh.2)) (Fin.append (SOf D' M) (SOf D' M))
      (comb g g') x)
    (B := (2 ^ (2 ^ (m + (D' + D'))) * ε) ^ ((2 ^ (m + (D' + D')) : ℕ) : ℝ)⁻¹) (fun F hF => by
      refine (pairing_AD_le _ _ _ _ _ _ _ hgg F hF).trans ?_
      refine Real.rpow_le_rpow (avg_nonneg fun _ _ => abs_nonneg _) ?_ (by positivity)
      have hq' : |(((Qof D : ℕ) : ℤ) : ℝ)| ≤ Qb := by simpa using hQ
      exact B2_bound h.hM h.hj h.hε h.hd h.hm _ (by exact_mod_cast (by omega : (Qof D : ℤ) ≠ 0))
        P T M h.hσC h.hL h.hT h.hT1 h.hMr h.hM2 h.hM1 h.hNt h.hne h.hdeg
        h.hB0 h.hcoef ((mul_le_mul_of_nonneg_left hq' (by positivity)).trans h.hQB) h.hPB
        (le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (max_le_max hq' le_rfl) (by positivity)) (by positivity)) h.hrange))
  refine key.trans (add_le_add ?_ (le_betaB_3 m D' h.hε))
  exact h.shift_le hLmin hq hQb (avg_abs_mul_le h _ hAD) (avg_nonneg fun _ _ => abs_nonneg _)

end Pt

end H4P.HL.E.T1Dens
