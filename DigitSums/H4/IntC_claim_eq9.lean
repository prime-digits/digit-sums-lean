import Mathlib
import DigitSums.H4.IntSkeleton
import DigitSums.H4.IntC_claim_law_mass
import DigitSums.H4.IntC_claim_eq5
import DigitSums.H4.PolyArcCount
import DigitSums.H4.DrawNormalizer
import DigitSums.H4.InverseBox
import DigitSums.H4.MovedDraw

/-!
# `claim_eq9` (INT eq. (9), §7)

`claim_eq9_proof` proves `claim_eq9` (statement checked by `type_of%` at the end).

Structure (all proved; the file has no `sorry`):
* union over the tests of (9): `claim_eq9_union`, `claim_eq9_det`, counting `claim_eq9_step`;
* distinguished corner (`ω = 0`): `claim_eq9_easy` from `claim_eq9_base`
  (= `claim_eq9_transfer` [Section 5] + `claim_eq9_count` [(3) + Erdős–Turán, `poly_arc_count`]);
* single corners `ω ≠ 0`: `claim_eq9_single_path` from `claim_eq9_undo` (generic induction
  `claim_eq9_undo_abs`) and the base estimate;
* mixed test at `ω ≠ 0`: `claim_eq9_mixed_path` = Fejér majorant `claim_eq9_fejer` +
  `claim_eq9_mixed_harm`, which is proved from
  (a) the draw move `claim_eq9_move` (`claim_eq9_move_fixed`, `claim_eq9_intout`,
      `claim_eq9_core1D` via `H4.moved_draw_shift`, `claim_eq9_phase_split`),
  (b) the tent-weighted Weyl bound `claim_eq9_tweyl` (`claim_eq9_tentsum'` [tent expansion],
      `claim_eq9_normalizer` [`H4.draw_normalizer`], `claim_eq9_weylstep` [`H4.inverse_one_all`,
      `H4.moved_draw_quadratic`], `claim_eq9_widths` [sizes of (8)]),
  (c) the exceptional set `claim_eq9_excmass` (`claim_eq9_transferM` [Section 5], union over
      `v ≤ G^{.05}`, Fejér majorant, and (5) in the form `claim_eq9_eq5u`, with `c₁` fixed
      before `η₁, χ` as INT §6 ¶1 requires; derived from `claim_eq9_eq5scale`, a copy of
      `claim_eq5_scale` (IntC_claim_eq5) whose `c₁ = min (1/40) (τ₀/2)` does not depend on `pr`).
Skeleton claims used: `claim_stability`, `claim_mass`, `claim_eq4` (still `sorry` in the
skeleton), `claim_L_growth` (proved). Proved nodes imported: IntC_claim_law_mass,
IntC_claim_eq5, InverseBox, PolyArcCount, DrawNormalizer, MovedDraw.
-/

open Finset Polynomial
open scoped Classical

namespace H4.Int

noncomputable section

/-- slope `a_ω = P'(z_ω)` at the terminal corner `ω`. -/
def claim_eq9_a (ct : Ctx) {N : ℕ} (s : Sched ct.H N) (x : ℤ) (M : ℕ) (u : Fin ct.H → ℕ)
    (t t' : Fin N → ℕ) (ω : Fin N → Bool) : ℝ :=
  (((derivative ct.P).eval (ct.zc s x M u t t' ω) : ℤ) : ℝ)

/-- `Y^{-1/4}`. -/
def claim_eq9_Yq (ct : Ctx) : ℝ := (ct.Y : ℝ) ^ (-(1 / 4 : ℝ))

/-- first test of (9): `‖n a_ω / V‖ ≥ Y^{-1/4}`. -/
def claim_eq9_T1 (ct : Ctx) {N : ℕ} (s : Sched ct.H N) (x : ℤ) (M : ℕ) (u : Fin ct.H → ℕ)
    (t t' : Fin N → ℕ) (n : ℤ) (v : ℕ) (ω : Fin N → Bool) : Prop :=
  claim_eq9_Yq ct ≤ dist1 (n * claim_eq9_a ct s x M u t t' ω / (ct.b : ℝ) ^ v)

/-- second test of (9): `‖l V0 a_0 / U‖ ≥ Y^{-1/4}`. -/
def claim_eq9_T2 (ct : Ctx) {N : ℕ} (s : Sched ct.H N) (ℓ : ℝ) (x : ℤ) (M : ℕ)
    (u : Fin ct.H → ℕ) (t t' : Fin N → ℕ) (l : ℤ) : Prop :=
  claim_eq9_Yq ct ≤ dist1 (l * (ct.b : ℝ) ^ ct.v0 ℓ * claim_eq9_a ct s x M u t t' (fun _ => false)
    / (ct.b : ℝ) ^ ct.B)

/-- third (mixed) test of (9), with the exclusion at `ω = 0`. -/
def claim_eq9_T3 (ct : Ctx) {N : ℕ} (s : Sched ct.H N) (x : ℤ) (M : ℕ) (u : Fin ct.H → ℕ)
    (t t' : Fin N → ℕ) (l n : ℤ) (v : ℕ) (ω : Fin N → Bool) : Prop :=
  ((ω = fun _ => false) ∧ (l : ℝ) / (ct.b : ℝ) ^ ct.B + n / (ct.b : ℝ) ^ v = 0) ∨
    claim_eq9_Yq ct ≤ dist1 (l * claim_eq9_a ct s x M u t t' (fun _ => false) / (ct.b : ℝ) ^ ct.B
      + n * claim_eq9_a ct s x M u t t' ω / (ct.b : ℝ) ^ v)

theorem claim_eq9_pass9_iff (ct : Ctx) {N : ℕ} (s : Sched ct.H N) (ℓ : ℝ) (x : ℤ) (M : ℕ)
    (u : Fin ct.H → ℕ) (t t' : Fin N → ℕ) :
    ct.pass9 s ℓ x M u t t' ↔ ∀ l n : ℤ, 1 ≤ |l| → |l| ≤ (ct.L ℓ : ℤ) ^ 100 → 1 ≤ |n| →
      |n| ≤ (ct.L ℓ : ℤ) ^ 100 → ∀ v ∈ ct.endpts ℓ, ∀ ω : Fin N → Bool,
        claim_eq9_T1 ct s x M u t t' n v ω ∧ claim_eq9_T2 ct s ℓ x M u t t' l ∧
          claim_eq9_T3 ct s x M u t t' l n v ω := Iff.rfl

/-- the mass, in the actual sampling law (`x ∈ [X, 2X)`), of the samples where `Q` fails. -/
def claim_eq9_smass (ct : Ctx) {N : ℕ} (s : Sched ct.H N)
    (Q : ℤ → ℕ → (Fin ct.H → ℕ) → (Fin N → ℕ) → (Fin N → ℕ) → Prop) : ℝ :=
  ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ ct.Mset, ∑ u ∈ ct.ubox, ∑ t ∈ ct.tbox s,
    ∑ t' ∈ ct.tbox s, if Q x M u t t' then 0 else ct.lawW s x M u t t'

/-- failing mass of the first test (fixed `n, V, ω`). -/
def claim_eq9_F1 (ct : Ctx) (_ℓ : ℝ) (N : ℕ) (s : Sched ct.H N) (_l n : ℤ) (v : ℕ)
    (ω : Fin N → Bool) : ℝ :=
  claim_eq9_smass ct s (fun x M u t t' => claim_eq9_T1 ct s x M u t t' n v ω)

/-- failing mass of the second test (fixed `l`). -/
def claim_eq9_F2 (ct : Ctx) (ℓ : ℝ) (N : ℕ) (s : Sched ct.H N) (l _n : ℤ) (_v : ℕ)
    (_ω : Fin N → Bool) : ℝ :=
  claim_eq9_smass ct s (fun x M u t t' => claim_eq9_T2 ct s ℓ x M u t t' l)

/-- failing mass of the mixed test at the distinguished corner `ω = 0` (zero for `ω ≠ 0`). -/
def claim_eq9_F3 (ct : Ctx) (_ℓ : ℝ) (N : ℕ) (s : Sched ct.H N) (l n : ℤ) (v : ℕ)
    (ω : Fin N → Bool) : ℝ :=
  claim_eq9_smass ct s (fun x M u t t' =>
    (ω ≠ fun _ => false) ∨ claim_eq9_T3 ct s x M u t t' l n v ω)

/-- failing mass of the mixed test at a different formal path `ω ≠ 0` (zero for `ω = 0`). -/
def claim_eq9_F4 (ct : Ctx) (_ℓ : ℝ) (N : ℕ) (s : Sched ct.H N) (l n : ℤ) (v : ℕ)
    (ω : Fin N → Bool) : ℝ :=
  claim_eq9_smass ct s (fun x M u t t' =>
    (ω = fun _ => false) ∨ claim_eq9_T3 ct s x M u t t' l n v ω)

def claim_eq9_Fall (ct : Ctx) (ℓ : ℝ) (N : ℕ) (s : Sched ct.H N) (l n : ℤ) (v : ℕ)
    (ω : Fin N → Bool) : ℝ :=
  max (max (max (claim_eq9_F1 ct ℓ N s l n v ω) (claim_eq9_F2 ct ℓ N s l n v ω))
    (claim_eq9_F3 ct ℓ N s l n v ω)) (claim_eq9_F4 ct ℓ N s l n v ω)

/-- the per-test estimate: a saving `X^{-θ}` for each single test of (9), with `θ` fixed
before `ℓ` (and before `Nmax`), uniformly in the test parameters. -/
def claim_eq9_Bnd (cts : ℕ → Ctx)
    (F : (ct : Ctx) → ℝ → (N : ℕ) → Sched ct.H N → ℤ → ℤ → ℕ → (Fin N → Bool) → ℝ) : Prop :=
  ∃ θ : ℝ, 0 < θ ∧ ∃ ℓ1 : ℝ, 0 < ℓ1 ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ1 → ∀ Nmax : ℕ,
    ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ N ≤ Nmax, ∀ s : Sched (cts ν).H N,
      (cts ν).SchedOK s → ∀ l n : ℤ, 1 ≤ |l| → |l| ≤ ((cts ν).L ℓ : ℤ) ^ 100 → 1 ≤ |n| →
        |n| ≤ ((cts ν).L ℓ : ℤ) ^ 100 → ∀ v ∈ (cts ν).endpts ℓ, ∀ ω : Fin N → Bool,
          F (cts ν) ℓ N s l n v ω ≤ C * (cts ν).Xr ^ (-θ)

/-! ### Open analytic inputs (INT §7) -/

/-- distinguished slope `a_0 = P'(z_0)`, `z_0 = x + ∑_h q_h u_h` (no draws). -/
def claim_eq9_a0 (ct : Ctx) (x : ℤ) (M : ℕ) (u : Fin ct.H → ℕ) : ℝ :=
  (((derivative ct.P).eval (x + ∑ h : Fin ct.H, ct.q h M * (u h : ℤ)) : ℤ) : ℝ)

/-- mass, in the `(x, M, u)`-part of the sampling law, of `‖k a_0 / b^w‖ < Y^{-1/4}`. -/
def claim_eq9_bmass (ct : Ctx) (k : ℤ) (w : ℕ) : ℝ :=
  ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ ct.Mset, ∑ u ∈ ct.ubox,
    if claim_eq9_Yq ct ≤ dist1 (k * claim_eq9_a0 ct x M u / (ct.b : ℝ) ^ w) then 0
    else ct.jw x M * ∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹

/-! #### The base estimate: transfer (stability, mass) and counting (poly_arc_count) -/

/-- shifting a sum over `ℕ` into a function supported on `[0, N)`. -/
theorem claim_eq9_shift (A : Finset ℕ) (S : ℤ) (Nn : ℕ) (φ : ℤ → ℝ) (hφ0 : ∀ z, 0 ≤ φ z)
    (hsupp : ∀ z, φ z ≠ 0 → 0 ≤ z ∧ z < Nn) :
    ∑ x ∈ A, φ ((x : ℤ) + S) ≤ ∑ x ∈ Finset.range Nn, φ (x : ℤ) := by
  classical
  have hinj : Set.InjOn (fun x : ℕ => (x : ℤ) + S) (A : Set ℕ) := by
    intro x _ y _ h; simpa using h
  have hinj2 : Set.InjOn (fun x : ℕ => (x : ℤ)) ((Finset.range Nn : Finset ℕ) : Set ℕ) := by
    intro x _ y _ h; simpa using h
  calc ∑ x ∈ A, φ ((x : ℤ) + S) = ∑ z ∈ A.image (fun x : ℕ => (x : ℤ) + S), φ z :=
        (Finset.sum_image (f := φ) hinj).symm
    _ = ∑ z ∈ (A.image (fun x : ℕ => (x : ℤ) + S)).filter (fun z : ℤ => 0 ≤ z ∧ z < (Nn : ℤ)), φ z :=
        (Finset.sum_filter_of_ne (fun z _ hz => hsupp z hz)).symm
    _ ≤ ∑ z ∈ (Finset.range Nn).image (fun x : ℕ => (x : ℤ)), φ z := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun z _ _ => hφ0 z)
        intro z hz
        simp only [Finset.mem_filter, Finset.mem_image] at hz
        obtain ⟨-, h0, h1⟩ := hz
        simp only [Finset.mem_image, Finset.mem_range]
        exact ⟨z.toNat, by omega, by omega⟩
    _ = ∑ x ∈ Finset.range Nn, φ (x : ℤ) := Finset.sum_image (f := φ) hinj2

theorem claim_eq9_basic3 (b : ℕ) (P : ℤ[X]) (hd : 3 ≤ P.natDegree) :
    Regime b P (fun pr => 0 < pr.η1 ∧ pr.η1 ≤ Dl P.natDegree pr / 10 ∧ 0 < pr.χ ∧ pr.χ ≤ 1) := by
  intro m E hE a0 c0 l' ha1 ha2 hc0 hs CP hCP
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast hE.1
  have hd0 : (0 : ℝ) < P.natDegree := by exact_mod_cast (by omega : 0 < P.natDegree)
  refine ⟨0, fun k _ _ => ⟨Dl P.natDegree ⟨m, E, a0, k, CP, 0, 0⟩ / 10, ?_, fun η1 h1 h2 =>
    ⟨1, one_pos, fun χ h3 h4 => ⟨h1, h2.le, h3, h4.le⟩⟩⟩⟩
  unfold Dl lam
  have : (0 : ℝ) < (m : ℝ) ^ k := by positivity
  positivity

/-- proved below: transfer of a test on `z_0 = x + ∑ q_h u_h` to uniform `x`
(Section 5: `claim_stability` with the shift `∑ q_h u_h`, then the `x`-marginal by
`claim_mass`). -/
theorem claim_eq9_transfer (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : 3 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) :
    Regime b P (fun pr => ForBands b P pr (fun cts => ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ F : ℤ → Prop,
        ∑ x ∈ Finset.Ico (cts ν).Xn (2 * (cts ν).Xn), ∑ M ∈ (cts ν).Mset, ∑ u ∈ (cts ν).ubox,
          (if F ((x : ℤ) + ∑ h : Fin (cts ν).H, (cts ν).q h M * (u h : ℤ)) then 0
            else (cts ν).jw x M * ∏ h : Fin (cts ν).H, (((cts ν).R h : ℝ))⁻¹)
        ≤ (((Finset.range (4 * (cts ν).Xn)).filter (fun x : ℕ => ¬ F x)).card : ℝ) /
            ((4 * (cts ν).Xn : ℕ) : ℝ) + C * (cts ν).Xr ^ (-c))) := by
  refine regime_mono b P (regime_and (claim_eq9_basic3 b P hd)
    (regime_and (claim_stability b hb P hd hlead) (claim_mass b hb P hd hlead))) ?_
  rintro pr ⟨⟨hη, hηΔ, hχ, hχ1⟩, hst, hms⟩ ν1 bands hbands
  obtain ⟨c2, hc2, C2, hC2, ν2, H2⟩ := hst ν1 bands hbands
  obtain ⟨cm, hcm, Cm, hCm, νm, Hm⟩ := hms ν1 bands hbands
  refine ⟨min c2 cm, lt_min hc2 hcm, C2 + Cm, by positivity, max ν2 νm, fun ν hν F => ?_⟩
  set ct : Ctx := ⟨b, P, pr, ν, bands ν⟩ with hct
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
  have hX1 : 1 ≤ ct.Xr := one_le_pow₀ hb1
  have hX0 : 0 ≤ ct.Xr := by linarith
  have hZ0 : 0 ≤ ct.Z 1 := ct.Z_nonneg 1
  set D : ℝ := 4 * (ct.Xn : ℝ) * ct.Mset.card with hD
  have hD0 : 0 ≤ D := by positivity
  have hjw : ∀ (x : ℤ) M, ct.jw x M = ct.Wext 1 x M / ct.Z 1 / D := fun x M => rfl
  have hW0 : ∀ (x : ℤ) M, 0 ≤ ct.Wext 1 x M := by
    intro x M
    unfold Ctx.Wext
    split_ifs
    · unfold Ctx.W
      refine Finset.prod_nonneg fun τ _ => ?_
      unfold ptent
      have : 0 ≤ 1 * ct.sig τ := by unfold Ctx.sig Ctx.Xr; positivity
      exact mul_nonneg (inv_nonneg.2 this) (le_max_left _ _)
    · exact le_rfl
  have hWs : ∀ (x : ℤ) M, ct.Wext 1 x M ≠ 0 → 0 ≤ x ∧ x < 4 * (ct.Xn : ℤ) := by
    intro x M h
    unfold Ctx.Wext at h
    split_ifs at h with h1
    · exact h1
    · exact absurd rfl h
  -- the error bounds
  have hstab := H2 ν (le_trans (le_max_left _ _) hν)
  have hmass := (Hm ν (le_trans (le_max_right _ _) hν)).2
  set K : ℝ := (((Finset.range (4 * ct.Xn)).filter (fun x : ℕ => ¬ F x)).card : ℝ) /
      ((4 * ct.Xn : ℕ) : ℝ) + (C2 + Cm) * ct.Xr ^ (-min c2 cm) with hK
  have hpow : ∀ c, min c2 cm ≤ c → ct.Xr ^ (-c) ≤ ct.Xr ^ (-min c2 cm) := fun c hc =>
    Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  -- per u
  have hper : ∀ u ∈ ct.ubox, ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ ct.Mset,
      (if F ((x : ℤ) + ∑ h : Fin ct.H, ct.q h M * (u h : ℤ)) then 0 else ct.jw x M) ≤ K := by
    intro u hu
    set S : ℕ → ℤ := fun M => ∑ h : Fin ct.H, ct.q h M * (u h : ℤ) with hS
    -- stability with the shift u
    have hu' : ∀ (h : Fin ct.H) (M : ℕ), (|((u h : ℕ) : ℤ)| : ℝ) ≤ ((b : ℝ) ^ ν) ^ (ct.Δ / 10) := by
      intro h M
      have hR : u h < ct.R h := by
        have := Fintype.mem_piFinset.1 hu h
        simpa using this
      have e1 : ((u h : ℕ) : ℝ) ≤ ct.Xr ^ ct.η h := by
        have : ((u h : ℕ) : ℝ) < (ct.R h : ℝ) := by exact_mod_cast hR
        have h2 : (ct.R h : ℝ) ≤ ct.Xr ^ ct.η h := by
          unfold Ctx.R; exact Nat.floor_le (Real.rpow_nonneg hX0 _)
        linarith
      have hηh : ct.η h ≤ ct.Δ / 10 := by
        unfold Ctx.η
        have : ct.pr.χ ^ (2 * (h : ℕ)) ≤ 1 := pow_le_one₀ hχ.le hχ1
        have : ct.pr.χ ^ (2 * (h : ℕ)) * ct.pr.η1 ≤ ct.pr.η1 := by nlinarith
        exact this.trans hηΔ
      have e2 : ct.Xr ^ ct.η h ≤ ct.Xr ^ (ct.Δ / 10) :=
        Real.rpow_le_rpow_of_exponent_le hX1 hηh
      push_cast
      rw [abs_of_nonneg (Nat.cast_nonneg _)]
      exact e1.trans e2
    have hst' := hstab (fun h _ => ((u h : ℕ) : ℤ)) (fun _ => 0) hu' (fun _ => by
      simp only [abs_zero, Int.cast_zero]; positivity)
    simp only [mul_zero, add_zero] at hst'
    -- pointwise split
    have hsplit : ∀ (x : ℕ) M, (if F ((x : ℤ) + S M) then 0 else ct.jw x M) ≤
        (if F ((x : ℤ) + S M) then 0 else ct.Wext 1 ((x : ℤ) + S M) M / ct.Z 1 / D) +
        |ct.Wext 1 ((x : ℤ) + S M) M - ct.Wext 1 x M| / ct.Z 1 / D := by
      intro x M
      have hE : 0 ≤ |ct.Wext 1 ((x : ℤ) + S M) M - ct.Wext 1 x M| / ct.Z 1 / D := by positivity
      split_ifs
      · linarith
      · rw [hjw, ← add_div, ← add_div]
        refine div_le_div_of_nonneg_right (div_le_div_of_nonneg_right ?_ hZ0) hD0
        have := le_abs_self (ct.Wext 1 x M - ct.Wext 1 ((x : ℤ) + S M) M)
        rw [abs_sub_comm] at this
        linarith
    -- main part
    have hmain : ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ ct.Mset,
        (if F ((x : ℤ) + S M) then 0 else ct.Wext 1 ((x : ℤ) + S M) M / ct.Z 1 / D)
        ≤ (((Finset.range (4 * ct.Xn)).filter (fun x : ℕ => ¬ F x)).card : ℝ) /
            ((4 * ct.Xn : ℕ) : ℝ) + Cm * ct.Xr ^ (-cm) := by
      rw [Finset.sum_comm]
      have h1 : ∀ M ∈ ct.Mset, ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn),
          (if F ((x : ℤ) + S M) then 0 else ct.Wext 1 ((x : ℤ) + S M) M / ct.Z 1 / D)
          ≤ ∑ x ∈ Finset.range (4 * ct.Xn), (if F (x : ℤ) then 0 else ct.jw x M) := by
        intro M _
        refine claim_eq9_shift _ (S M) (4 * ct.Xn)
          (fun z => if F z then 0 else ct.Wext 1 z M / ct.Z 1 / D) (fun z => ?_) (fun z hz => ?_)
        · split_ifs
          · exact le_rfl
          · exact div_nonneg (div_nonneg (hW0 _ _) hZ0) hD0
        · split_ifs at hz with hF
          · exact absurd rfl hz
          · have : ct.Wext 1 z M ≠ 0 := by
              intro h0; apply hz; rw [h0]; simp
            have := hWs z M this
            exact ⟨this.1, by exact_mod_cast this.2⟩
      refine (Finset.sum_le_sum h1).trans ?_
      rw [Finset.sum_comm]
      have h2 : ∀ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ ct.Mset,
          (if F (x : ℤ) then 0 else ct.jw x M)
          ≤ (if F (x : ℤ) then 0 else ((4 * ct.Xn : ℕ) : ℝ)⁻¹) +
            |∑ M ∈ ct.Mset, ct.jw x M - ((4 * ct.Xn : ℕ) : ℝ)⁻¹| := by
        intro x _
        split_ifs
        · simp
        · have := le_abs_self (∑ M ∈ ct.Mset, ct.jw x M - ((4 * ct.Xn : ℕ) : ℝ)⁻¹)
          linarith
      refine (Finset.sum_le_sum h2).trans ?_
      rw [Finset.sum_add_distrib]
      refine add_le_add (le_of_eq ?_) hmass
      rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul,
        div_eq_mul_inv]
    -- error part
    have herr : ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ ct.Mset,
        |ct.Wext 1 ((x : ℤ) + S M) M - ct.Wext 1 x M| / ct.Z 1 / D ≤ C2 * ct.Xr ^ (-c2) := by
      refine le_trans ?_ hst'
      have hinj : Set.InjOn (fun x : ℕ => (x : ℤ)) ((Finset.Ico ct.Xn (2 * ct.Xn) : Finset ℕ) : Set ℕ) := by
        intro x _ y _ h; simpa using h
      rw [← Finset.sum_image (f := fun z : ℤ => ∑ M ∈ ct.Mset,
        |ct.Wext 1 (z + S M) M - ct.Wext 1 z M| / ct.Z 1 / D) hinj]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun z _ _ =>
        Finset.sum_nonneg fun M _ => by positivity)
      intro z hz
      simp only [Finset.mem_image, Finset.mem_Ico] at hz
      obtain ⟨x, ⟨h1, h2⟩, rfl⟩ := hz
      rw [Finset.mem_Ico]
      change -(ct.Xn : ℤ) ≤ (x : ℤ) ∧ (x : ℤ) < 5 * (ct.Xn : ℤ)
      constructor <;> omega
    calc ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ ct.Mset,
          (if F ((x : ℤ) + S M) then 0 else ct.jw x M)
        ≤ ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ ct.Mset,
          ((if F ((x : ℤ) + S M) then 0 else ct.Wext 1 ((x : ℤ) + S M) M / ct.Z 1 / D) +
            |ct.Wext 1 ((x : ℤ) + S M) M - ct.Wext 1 x M| / ct.Z 1 / D) :=
          Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun M _ => hsplit x M
      _ = _ + _ := by simp only [Finset.sum_add_distrib]
      _ ≤ _ := add_le_add hmain herr
      _ ≤ K := by
          rw [hK]
          have a1 := mul_le_mul_of_nonneg_left (hpow cm (min_le_right _ _)) hCm
          have a2 := mul_le_mul_of_nonneg_left (hpow c2 (min_le_left _ _)) hC2
          nlinarith
  -- average over u
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  have hsumu : ∑ u ∈ ct.ubox, ∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹ ≤ 1 := by
    unfold Ctx.ubox
    rw [← Finset.prod_univ_sum (ι := Fin ct.H) (fun h => Finset.range (ct.R h))
      (fun h (_ : ℕ) => ((ct.R h : ℝ))⁻¹)]
    refine Finset.prod_le_one₀ (fun h _ => ?_) fun h _ => ?_
    · exact Finset.sum_nonneg fun _ _ => inv_nonneg.2 (Nat.cast_nonneg _)
    · simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      by_cases h0 : (ct.R h : ℝ) = 0
      · simp [h0]
      · rw [mul_inv_cancel₀ h0]
  have hP0 : 0 ≤ ∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹ :=
    Finset.prod_nonneg fun _ _ => inv_nonneg.2 (Nat.cast_nonneg _)
  calc ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ ct.Mset, ∑ u ∈ ct.ubox,
        (if F ((x : ℤ) + ∑ h : Fin ct.H, ct.q h M * (u h : ℤ)) then 0
          else ct.jw x M * ∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹)
      = ∑ u ∈ ct.ubox, (∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹) *
          ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ ct.Mset,
            (if F ((x : ℤ) + ∑ h : Fin ct.H, ct.q h M * (u h : ℤ)) then 0 else ct.jw x M) := by
        refine Eq.trans (Finset.sum_congr rfl fun x _ => Finset.sum_comm) ?_
        refine Eq.trans Finset.sum_comm ?_
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun M _ => ?_
        split_ifs <;> ring
    _ ≤ ∑ u ∈ ct.ubox, (∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹) * K :=
        Finset.sum_le_sum fun u hu => mul_le_mul_of_nonneg_left (hper u hu) hP0
    _ = (∑ u ∈ ct.ubox, ∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹) * K := by rw [Finset.sum_mul]
    _ ≤ 1 * K := mul_le_mul_of_nonneg_right hsumu hK0
    _ = K := one_mul K

theorem claim_eq9_dist1_int (m Bn : ℤ) (hB : 0 < Bn) (hm0 : m ≠ 0) (hm : |m| < Bn) :
    1 / (Bn : ℝ) ≤ dist1 ((m : ℝ) / Bn) := by
  unfold dist1
  set r := round ((m : ℝ) / Bn) with hr
  have hBr : (0 : ℝ) < Bn := by exact_mod_cast hB
  have e : (m : ℝ) / Bn - r = ((m - r * Bn : ℤ) : ℝ) / Bn := by
    push_cast; field_simp
  rw [e, abs_div, abs_of_pos hBr]
  have hne : m - r * Bn ≠ 0 := by
    intro h0
    have hm' : m = r * Bn := by linarith
    have hr0 : r ≠ 0 := by
      intro hr0; rw [hr0, zero_mul] at hm'; exact hm0 hm'
    have : Bn ≤ |m| := by
      rw [hm', abs_mul, abs_of_pos hB]
      have := Int.one_le_abs hr0
      nlinarith
    omega
  have h1 : (1 : ℝ) ≤ |((m - r * Bn : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hne
  exact div_le_div_of_nonneg_right h1 hBr.le

theorem claim_eq9_tend (b : ℕ) (hb : 2 ≤ b) (s : ℝ) (hs : 0 < s) (K : ℝ) :
    ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → K ≤ ((b : ℝ) ^ ν) ^ s := by
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have ht : Filter.Tendsto (fun ν : ℕ => ((b : ℝ) ^ ν) ^ s) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hs).comp (tendsto_pow_atTop_atTop_of_one_lt hb1)
  exact Filter.eventually_atTop.1 (ht.eventually_ge_atTop K)

/-- Counting (INT (3) on the leading coefficient + Erdős–Turán, `H4.poly_arc_count`):
for `x` uniform on `[0, 4X)` the arc `‖k P'(x)/b^w‖ < Y^{-1/4}` has density `≤ C X^{-θ}`
when `k ≠ 0`, `b^w ≤ X^{.9}`, `|k| Y^{.008} ≤ b^w` and `Y ≥ X^{θ_Y}`. -/
theorem claim_eq9_count (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : 3 ≤ P.natDegree)
    (θY : ℝ) (hθY : 0 < θY) :
    ∃ θ : ℝ, 0 < θ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ Y : ℝ,
      ((b : ℝ) ^ ν) ^ θY ≤ Y → ∀ (k : ℤ) (w : ℕ), k ≠ 0 →
        (b : ℝ) ^ w ≤ ((b : ℝ) ^ ν) ^ (0.9 : ℝ) → (|k| : ℝ) * Y ^ (0.008 : ℝ) ≤ (b : ℝ) ^ w →
        (((Finset.range (4 * b ^ ν)).filter (fun x : ℕ => ¬ (Y ^ (-(1 / 4 : ℝ)) ≤
          dist1 (k * (((derivative P).eval (x : ℤ) : ℤ) : ℝ) / (b : ℝ) ^ w)))).card : ℝ) /
          ((4 * b ^ ν : ℕ) : ℝ) ≤ C * ((b : ℝ) ^ ν) ^ (-θ) := by
  set h : ℕ := P.natDegree - 1 with hh
  have hh2 : 2 ≤ h := by omega
  have hhd : h + 1 = P.natDegree := by omega
  obtain ⟨C0, K0, hC0, hK0, hPAC⟩ := H4.poly_arc_count h (by omega)
  set A1 : ℤ := (derivative P).coeff h with hA1
  have hP0 : P ≠ 0 := by rintro rfl; simp at hd
  have hA1ne : A1 ≠ 0 := by
    rw [hA1, Polynomial.coeff_derivative, hhd]
    refine mul_ne_zero ?_ (by positivity)
    rw [Polynomial.coeff_natDegree]
    exact Polynomial.leadingCoeff_ne_zero.2 hP0
  set a1 : ℝ := |(A1 : ℝ)| with ha1def
  have ha1 : 1 ≤ a1 := by
    rw [ha1def, ← Int.cast_abs]; exact_mod_cast Int.one_le_abs hA1ne
  have hdR : (3 : ℝ) ≤ P.natDegree := by exact_mod_cast hd
  have hhR : (h : ℝ) ≤ P.natDegree := by exact_mod_cast (by omega : h ≤ P.natDegree)
  have hh2R : (2 : ℝ) ≤ h := by exact_mod_cast hh2
  set τ : ℝ := min (θY / (1000 * (K0 + P.natDegree))) (1 / (4 * (K0 + P.natDegree))) with hτdef
  have hKd : 0 < K0 + P.natDegree := by positivity
  have hτ : 0 < τ := lt_min (by positivity) (by positivity)
  have hτ1 : τ * (K0 + 1) ≤ θY / 1000 := by
    have h1 : τ ≤ θY / (1000 * (K0 + P.natDegree)) := min_le_left _ _
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  have hτ2 : τ * (K0 + h) ≤ 1 / 4 := by
    have h1 : τ ≤ 1 / (4 * (K0 + P.natDegree)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  have hτK : τ * K0 ≤ 1 / 4 := by nlinarith
  refine ⟨min (θY / 4) (τ / 2), lt_min (by positivity) (by positivity), 16, by norm_num, ?_⟩
  obtain ⟨n1, H1⟩ := claim_eq9_tend b hb τ hτ 2
  obtain ⟨n2, H2⟩ := claim_eq9_tend b hb (1 / 2) (by norm_num) C0
  obtain ⟨n3, H3⟩ := claim_eq9_tend b hb (0.007 * θY) (by positivity) (C0 * a1 + 1)
  refine ⟨max n1 (max n2 n3), fun ν hν Y hY k w hk hbw hkw => ?_⟩
  set X : ℝ := (b : ℝ) ^ ν with hXdef
  have hX00 : 0 ≤ X := by positivity
  have hXT : 2 ≤ X ^ τ := H1 ν (le_trans (le_max_left _ _) hν)
  have hX1 : 1 < X := by
    by_contra hc
    push_neg at hc
    have := Real.rpow_le_one hX00 hc hτ.le
    linarith
  have hX0 : 0 < X := by linarith
  have hC0X : C0 ≤ X ^ (1 / 2 : ℝ) := H2 ν (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν)
  have hC0a : C0 * a1 + 1 ≤ X ^ (0.007 * θY) :=
    H3 ν (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hν)
  set T : ℝ := X ^ τ with hT
  set Hn : ℕ := ⌊X ^ τ⌋₊ with hHn
  have hH1 : 1 ≤ Hn := Nat.le_floor (by push_cast; linarith)
  have hHle : (Hn : ℝ) ≤ X ^ τ := Nat.floor_le (by positivity)
  have hHlt : X ^ τ < Hn + 1 := Nat.lt_floor_add_one _
  set N : ℕ := 4 * b ^ ν with hNdef
  have hN : (N : ℝ) = 4 * X := by rw [hNdef]; push_cast; rfl
  have hTK : T ^ K0 = X ^ (τ * K0) := by rw [hT, ← Real.rpow_mul hX0.le]
  have hrp : ∀ e1 e2 : ℝ, e1 ≤ e2 → X ^ e1 ≤ X ^ e2 := fun e1 e2 he =>
    Real.rpow_le_rpow_of_exponent_le hX1.le he
  -- C0 T^K0 ≤ N
  have hcond1 : C0 * T ^ K0 ≤ N := by
    rw [hTK, hN]
    have a := hrp _ _ hτK
    calc C0 * X ^ (τ * K0) ≤ X ^ (1 / 2 : ℝ) * X ^ (1 / 4 : ℝ) :=
          mul_le_mul hC0X a (by positivity) (by positivity)
      _ = X ^ (3 / 4 : ℝ) := by rw [← Real.rpow_add hX0]; norm_num
      _ ≤ X ^ (1 : ℝ) := hrp _ _ (by norm_num)
      _ ≤ 4 * X := by rw [Real.rpow_one]; linarith
  -- coefficients
  set c : ℕ → ℝ := fun i => k * (((derivative P).coeff i : ℤ) : ℝ) / (b : ℝ) ^ w with hc
  have hpoly : ∀ x : ℕ, (k : ℝ) * (((derivative P).eval (x : ℤ) : ℤ) : ℝ) / (b : ℝ) ^ w =
      ∑ i ∈ Finset.range (h + 1), c i * (x : ℝ) ^ i - 0 := by
    intro x
    rw [Polynomial.eval_eq_sum_range' (n := h + 1) (by
      rw [hhd]; exact Polynomial.natDegree_derivative_lt (by omega))]
    push_cast
    rw [sub_zero, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hc]
    ring
  -- Diophantine condition
  have hdio : ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ C0 * T ^ K0 * Hn →
      C0 * T ^ K0 * Hn ^ h / (N : ℝ) ^ h < dist1 (q * c h) := by
    intro q hq1 hq
    have hq' : (q : ℝ) ≤ C0 * X ^ (τ * (K0 + 1)) := by
      calc (q : ℝ) ≤ C0 * T ^ K0 * Hn := hq
        _ ≤ C0 * X ^ (τ * K0) * X ^ τ := by rw [hTK]; gcongr
        _ = C0 * X ^ (τ * (K0 + 1)) := by
            rw [mul_assoc, ← Real.rpow_add hX0]; ring_nf
    have hXs : X ^ (τ * (K0 + 1)) ≤ X ^ (0.001 * θY) := hrp _ _ (by linarith)
    have hYp : X ^ (0.008 * θY) ≤ Y ^ (0.008 : ℝ) := by
      calc X ^ (0.008 * θY) = (X ^ θY) ^ (0.008 : ℝ) := by
            rw [← Real.rpow_mul hX0.le]; ring_nf
        _ ≤ Y ^ (0.008 : ℝ) := Real.rpow_le_rpow (by positivity) hY (by norm_num)
    have hqa : (q : ℝ) * a1 < Y ^ (0.008 : ℝ) := by
      have hpos : 0 < X ^ (0.001 * θY) := by positivity
      have e1 : X ^ (0.007 * θY) * X ^ (0.001 * θY) = X ^ (0.008 * θY) := by
        rw [← Real.rpow_add hX0]; ring_nf
      calc (q : ℝ) * a1 ≤ C0 * X ^ (τ * (K0 + 1)) * a1 := by gcongr
        _ ≤ C0 * X ^ (0.001 * θY) * a1 := by gcongr
        _ = (C0 * a1) * X ^ (0.001 * θY) := by ring
        _ < X ^ (0.007 * θY) * X ^ (0.001 * θY) := by
            apply mul_lt_mul_of_pos_right _ hpos; linarith
        _ = X ^ (0.008 * θY) := e1
        _ ≤ _ := hYp
    set m : ℤ := q * k * A1 with hm
    have hm0 : m ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by exact_mod_cast (by omega : q ≠ 0)) hk) hA1ne
    set Bn : ℤ := (b : ℤ) ^ w with hBn
    have hBpos : 0 < Bn := by rw [hBn]; positivity
    have hBnR : ((Bn : ℤ) : ℝ) = (b : ℝ) ^ w := by rw [hBn]; push_cast; rfl
    have hmB : |m| < Bn := by
      have hk1 : (0 : ℝ) < |(k : ℝ)| := by
        rw [← Int.cast_abs]; exact_mod_cast abs_pos.2 hk
      have hmR : |(m : ℝ)| = ((q : ℝ) * a1) * |(k : ℝ)| := by
        rw [hm, ha1def]; push_cast
        rw [abs_mul, abs_mul, Nat.abs_cast]; ring
      have : |(m : ℝ)| < (Bn : ℝ) := by
        rw [hmR, hBnR]
        calc (q : ℝ) * a1 * |(k : ℝ)| < Y ^ (0.008 : ℝ) * |(k : ℝ)| :=
              mul_lt_mul_of_pos_right hqa hk1
          _ = |(k : ℝ)| * Y ^ (0.008 : ℝ) := by ring
          _ ≤ (b : ℝ) ^ w := hkw
      rw [← Int.cast_abs] at this
      exact_mod_cast this
    have hd1 := claim_eq9_dist1_int m Bn hBpos hm0 hmB
    have heq : (q : ℝ) * c h = (m : ℝ) / (Bn : ℝ) := by
      rw [hBnR, hm, hc]; push_cast; ring
    rw [heq]
    refine lt_of_lt_of_le ?_ hd1
    -- size of the left side
    have hHh : (Hn : ℝ) ^ h ≤ X ^ (τ * h) := by
      calc (Hn : ℝ) ^ h ≤ (X ^ τ) ^ h := pow_le_pow_left₀ (Nat.cast_nonneg _) hHle h
        _ = X ^ (τ * h) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hX0.le]
    have hNh : X ^ (2 : ℝ) ≤ (N : ℝ) ^ h := by
      rw [hN]
      calc X ^ (2 : ℝ) = X ^ (2 : ℕ) := by norm_cast
        _ ≤ X ^ h := pow_le_pow_right₀ hX1.le hh2
        _ ≤ (4 * X) ^ h := pow_le_pow_left₀ hX0.le (by linarith) h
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
      dist1 (k * (((derivative P).eval (x : ℤ) : ℤ) : ℝ) / (b : ℝ) ^ w)))).card ≤
      ((Finset.range N).filter (fun t : ℕ =>
        dist1 (∑ i ∈ Finset.range (h + 1), c i * (t : ℝ) ^ i - 0) ≤ Y ^ (-(1 / 4 : ℝ)))).card := by
    refine Finset.card_le_card fun x hx => ?_
    simp only [Finset.mem_filter] at hx ⊢
    refine ⟨hx.1, ?_⟩
    rw [← hpoly x]
    push_neg at hx
    exact hx.2.le
  have hsubR := (Nat.cast_le (α := ℝ)).2 hsub
  -- final numerics
  have hNpos : (0 : ℝ) < N := by rw [hN]; linarith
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
    have e3 : X ^ (-(τ / 2)) ≤ X ^ (-θ) := hrp _ _ (by have := min_le_right (θY / 4) (τ / 2); linarith)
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
  change (_ : ℝ) / (N : ℝ) ≤ 16 * X ^ (-θ)
  rw [div_le_iff₀ hNpos]
  have hX : 0 ≤ X ^ (-θ) := by positivity
  calc _ ≤ _ := hsubR
    _ ≤ 2 * Y ^ (-(1 / 4 : ℝ)) * N + 8 * N / ((Hn : ℝ) + 1) + 2 * N * (1 + Real.log Hn) / T :=
        hcount
    _ = (2 * Y ^ (-(1 / 4 : ℝ)) + 8 / ((Hn : ℝ) + 1) + 2 * (1 + Real.log Hn) / T) * N := by
        field_simp
    _ ≤ (2 * X ^ (-θ) + 8 * X ^ (-θ) + 6 * X ^ (-θ)) * N := by gcongr
    _ = 16 * X ^ (-θ) * N := by ring

theorem claim_eq9_L_le_Y (ct : Ctx) (hb : 2 ≤ ct.b) : (ct.L 1 : ℝ) ≤ max 1 (ct.Y : ℝ) := by
  have hb1 : (1 : ℝ) < ct.b := by exact_mod_cast (by omega : 1 < ct.b)
  have hb0 : (0 : ℝ) < ct.b := by linarith
  unfold Ctx.L Ctx.lexp
  push_cast
  rcases Nat.eq_zero_or_pos ct.Y with h0 | hpos
  · rw [h0]; simp
  · have hY0 : (0 : ℝ) < ct.Y := by exact_mod_cast hpos
    have hY1 : (1 : ℝ) ≤ ct.Y := by exact_mod_cast hpos
    refine le_trans ?_ (le_max_right _ _)
    rw [← Real.rpow_natCast]
    calc (ct.b : ℝ) ^ ((⌊1 * Real.logb ct.b ct.Y⌋₊ : ℕ) : ℝ) ≤ (ct.b : ℝ) ^ (Real.logb ct.b ct.Y) :=
          Real.rpow_le_rpow_of_exponent_le hb1.le (by
            rw [one_mul]; exact Nat.floor_le (Real.logb_nonneg hb1 hY1))
      _ = ct.Y := Real.rpow_logb hb0 hb1.ne' hY0

/-- INT §7 ¶3, base transfer at the distinguished corner: for a multiplier `k/b^w`,
`k ≠ 0`, `w ≤ A`, `|k| Y^{.008} ≤ b^w` (so the multiplier of `P'(z_0)` lies between `X^{-.91}`
and `Y^{-.008}`), the arc `‖k P'(z_0)/b^w‖ < Y^{-1/4}` has power-small mass. Proved from
`claim_eq9_transfer` (Section 5) and `claim_eq9_count` ((3) + Erdős–Turán). -/
theorem claim_eq9_base (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : 3 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) :
    Regime b P (fun pr => ForBands b P pr (fun cts => ∃ θ : ℝ, 0 < θ ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ (k : ℤ) (w : ℕ), k ≠ 0 → w ≤ (cts ν).A →
        (|k| : ℝ) * ((cts ν).Y : ℝ) ^ (0.008 : ℝ) ≤ ((cts ν).b : ℝ) ^ w →
        claim_eq9_bmass (cts ν) k w ≤ C * (cts ν).Xr ^ (-θ))) := by
  refine regime_mono b P (regime_and (claim_eq9_transfer b hb P hd hlead)
    (claim_L_growth b hb P hd)) ?_
  rintro pr ⟨htr, hLg⟩ ν1 bands hbands
  obtain ⟨c, hc, C, hC, νt, Ht⟩ := htr ν1 bands hbands
  obtain ⟨θY, hθY, νL, HL⟩ := hLg ν1 bands hbands 1 one_pos
  obtain ⟨θ, hθ, Ck, hCk, νk, Hk⟩ := claim_eq9_count b hb P hd θY hθY
  refine ⟨min θ c, lt_min hθ hc, Ck + C, by positivity, max (max νt νL) (max νk 1),
    fun ν hν k w hk hw hkw => ?_⟩
  have hνt : νt ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hν
  have hνL : νL ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hν
  have hνk : νk ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν
  have hν1 : 1 ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hν
  set ct : Ctx := ⟨b, P, pr, ν, bands ν⟩ with hct
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have hX1 : (1 : ℝ) ≤ (b : ℝ) ^ ν := one_le_pow₀ hb1.le
  have hY : ((b : ℝ) ^ ν) ^ θY ≤ (ct.Y : ℝ) := by
    have h1 := HL ν hνL
    have h2 := claim_eq9_L_le_Y ct hb
    have h3 : 1 < ((b : ℝ) ^ ν) ^ θY := Real.one_lt_rpow (one_lt_pow₀ hb1 (by omega)) hθY
    by_contra hlt
    push_neg at hlt
    have : max 1 (ct.Y : ℝ) < ((b : ℝ) ^ ν) ^ θY := max_lt h3 hlt
    have : (ct.L 1 : ℝ) ≤ max 1 (ct.Y : ℝ) := h2
    linarith
  have hbw : (b : ℝ) ^ w ≤ ((b : ℝ) ^ ν) ^ (0.9 : ℝ) := by
    have hwA : w ≤ ⌊(0.9 : ℝ) * ν⌋₊ := hw
    calc (b : ℝ) ^ w ≤ (b : ℝ) ^ (⌊(0.9 : ℝ) * ν⌋₊) := pow_le_pow_right₀ hb1.le hwA
      _ = (b : ℝ) ^ ((⌊(0.9 : ℝ) * ν⌋₊ : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ (b : ℝ) ^ ((0.9 : ℝ) * ν) :=
          Real.rpow_le_rpow_of_exponent_le hb1.le (Nat.floor_le (by positivity))
      _ = ((b : ℝ) ^ ν) ^ (0.9 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_comm]
  have h1 := Ht ν hνt (fun z => claim_eq9_Yq ct ≤
    dist1 (k * (((derivative P).eval z : ℤ) : ℝ) / (b : ℝ) ^ w))
  have h2 := Hk ν hνk (ct.Y : ℝ) hY k w hk hbw hkw
  have hpow : ∀ e, min θ c ≤ e → ((b : ℝ) ^ ν) ^ (-e) ≤ ((b : ℝ) ^ ν) ^ (-min θ c) :=
    fun e he => Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have a1 := mul_le_mul_of_nonneg_left (hpow θ (min_le_left _ _)) hCk
  have a2 := mul_le_mul_of_nonneg_left (hpow c (min_le_right _ _)) hC
  have h1' : claim_eq9_bmass ct k w ≤ _ := h1
  have h2' : (((Finset.range (4 * ct.Xn)).filter (fun x : ℕ => ¬ (claim_eq9_Yq ct ≤
      dist1 (k * (((derivative P).eval (x : ℤ) : ℤ) : ℝ) / (b : ℝ) ^ w)))).card : ℝ) /
      ((4 * ct.Xn : ℕ) : ℝ) ≤ Ck * ((b : ℝ) ^ ν) ^ (-θ) := h2
  show claim_eq9_bmass ct k w ≤ (Ck + C) * ((b : ℝ) ^ ν) ^ (-min θ c)
  have h1'' : claim_eq9_bmass ct k w ≤ _ + C * ((b : ℝ) ^ ν) ^ (-c) := h1'
  nlinarith

/-- failing mass of the first test at the distinguished corner `ω = 0` (zero for `ω ≠ 0`). -/
def claim_eq9_F1z (ct : Ctx) (_ℓ : ℝ) (N : ℕ) (s : Sched ct.H N) (_l n : ℤ) (v : ℕ)
    (ω : Fin N → Bool) : ℝ :=
  claim_eq9_smass ct s (fun x M u t t' =>
    (ω ≠ fun _ => false) ∨ claim_eq9_T1 ct s x M u t t' n v ω)

/-- failing mass of the first test at a corner `ω ≠ 0` (zero for `ω = 0`). -/
def claim_eq9_F1p (ct : Ctx) (_ℓ : ℝ) (N : ℕ) (s : Sched ct.H N) (_l n : ℤ) (v : ℕ)
    (ω : Fin N → Bool) : ℝ :=
  claim_eq9_smass ct s (fun x M u t t' =>
    (ω = fun _ => false) ∨ claim_eq9_T1 ct s x M u t t' n v ω)



/-! ### Union over the tests (proved) -/

theorem claim_eq9_basic (b : ℕ) (P : ℤ[X]) :
    Regime b P (fun pr => 0 < pr.η1 ∧ 0 < pr.χ ∧ pr.χ ≤ 1) := by
  intro m E hE a0 c0 l' ha1 ha2 hc0 hs CP hCP
  exact ⟨0, fun k _ _ => ⟨1, one_pos, fun η1 h1 _ => ⟨1, one_pos, fun χ h3 h4 => ⟨h1, h3, h4.le⟩⟩⟩⟩

theorem claim_eq9_bnd_max (cts : ℕ → Ctx) (hX : ∀ ν, 1 ≤ (cts ν).Xr)
    (F G : (ct : Ctx) → ℝ → (N : ℕ) → Sched ct.H N → ℤ → ℤ → ℕ → (Fin N → Bool) → ℝ)
    (hF : claim_eq9_Bnd cts F) (hG : claim_eq9_Bnd cts G) :
    claim_eq9_Bnd cts (fun ct ℓ N s l n v ω => max (F ct ℓ N s l n v ω) (G ct ℓ N s l n v ω)) := by
  obtain ⟨θ1, hθ1, ℓ1, hℓ1, H1⟩ := hF
  obtain ⟨θ2, hθ2, ℓ2, hℓ2, H2⟩ := hG
  refine ⟨min θ1 θ2, lt_min hθ1 hθ2, min ℓ1 ℓ2, lt_min hℓ1 hℓ2, fun ℓ hℓ hℓ' Nmax => ?_⟩
  obtain ⟨C1, hC1, ν1, K1⟩ := H1 ℓ hℓ (lt_of_lt_of_le hℓ' (min_le_left _ _)) Nmax
  obtain ⟨C2, hC2, ν2, K2⟩ := H2 ℓ hℓ (lt_of_lt_of_le hℓ' (min_le_right _ _)) Nmax
  refine ⟨max C1 C2, le_trans hC1 (le_max_left _ _), max ν1 ν2,
    fun ν hν N hN s hs l n h1 h2 h3 h4 v hv ω => ?_⟩
  have hX0 : 0 ≤ (cts ν).Xr := by linarith [hX ν]
  have mono : ∀ θ, min θ1 θ2 ≤ θ → ∀ C0, C0 ≤ max C1 C2 → 0 ≤ C0 →
      C0 * (cts ν).Xr ^ (-θ) ≤ max C1 C2 * (cts ν).Xr ^ (-min θ1 θ2) := by
    intro θ hθ C0 hC0 hC00
    exact mul_le_mul hC0 (Real.rpow_le_rpow_of_exponent_le (hX ν) (by linarith))
      (Real.rpow_nonneg hX0 _) (le_trans hC00 hC0)
  exact max_le
    ((K1 ν (le_of_max_le_left hν) N hN s hs l n h1 h2 h3 h4 v hv ω).trans
      (mono θ1 (min_le_left _ _) C1 (le_max_left _ _) hC1))
    ((K2 ν (le_of_max_le_right hν) N hN s hs l n h1 h2 h3 h4 v hv ω).trans
      (mono θ2 (min_le_right _ _) C2 (le_max_right _ _) hC2))

/-- union bound: a sample failing `Q` fails some `Q_i`, `i ∈ I`. -/
theorem claim_eq9_union (ct : Ctx) {N : ℕ} (s : Sched ct.H N) {ι : Type} (I : Finset ι)
    (Q : ℤ → ℕ → (Fin ct.H → ℕ) → (Fin N → ℕ) → (Fin N → ℕ) → Prop)
    (Qi : ι → ℤ → ℕ → (Fin ct.H → ℕ) → (Fin N → ℕ) → (Fin N → ℕ) → Prop)
    (h : ∀ x M u t t', ¬ Q x M u t t' → ∃ i ∈ I, ¬ Qi i x M u t t') :
    claim_eq9_smass ct s Q ≤ ∑ i ∈ I, claim_eq9_smass ct s (Qi i) := by
  unfold claim_eq9_smass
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
  have hw := ct.lawW_nonneg s (x : ℤ) M u t t'
  have hnn : ∀ i ∈ I, 0 ≤ (if Qi i x M u t t' then (0 : ℝ) else ct.lawW s x M u t t') :=
    fun i _ => by split_ifs <;> [exact le_rfl; exact hw]
  by_cases hq : Q x M u t t'
  · rw [if_pos hq]; exact sum_nonneg hnn
  · obtain ⟨i, hi, hni⟩ := h _ _ _ _ _ hq
    rw [if_neg hq]
    calc ct.lawW s x M u t t' = (if Qi i x M u t t' then (0 : ℝ) else ct.lawW s x M u t t') := by
          rw [if_neg hni]
      _ ≤ _ := single_le_sum (f := fun i => if Qi i x M u t t' then (0 : ℝ)
          else ct.lawW s x M u t t') hnn hi

/-- the test set of `l` (and of `n`). -/
def claim_eq9_Tset (Lc : ℤ) : Finset ℤ := (Finset.Icc (-Lc) Lc).filter fun l => 1 ≤ |l|

/-- the predicate of test number `j`. -/
def claim_eq9_Q (ct : Ctx) {N : ℕ} (s : Sched ct.H N) (ℓ : ℝ)
    (i : (ℤ × ℤ × ℕ × (Fin N → Bool)) × Fin 4) :
    ℤ → ℕ → (Fin ct.H → ℕ) → (Fin N → ℕ) → (Fin N → ℕ) → Prop :=
  fun x M u t t' =>
    if i.2 = 0 then claim_eq9_T1 ct s x M u t t' i.1.2.1 i.1.2.2.1 i.1.2.2.2
    else if i.2 = 1 then claim_eq9_T2 ct s ℓ x M u t t' i.1.1
    else if i.2 = 2 then (i.1.2.2.2 ≠ fun _ => false) ∨
      claim_eq9_T3 ct s x M u t t' i.1.1 i.1.2.1 i.1.2.2.1 i.1.2.2.2
    else (i.1.2.2.2 = fun _ => false) ∨
      claim_eq9_T3 ct s x M u t t' i.1.1 i.1.2.1 i.1.2.2.1 i.1.2.2.2

theorem claim_eq9_det (ct : Ctx) {N : ℕ} (s : Sched ct.H N) (ℓ E : ℝ)
    (hE : ∀ l n : ℤ, 1 ≤ |l| → |l| ≤ (ct.L ℓ : ℤ) ^ 100 → 1 ≤ |n| →
      |n| ≤ (ct.L ℓ : ℤ) ^ 100 → ∀ v ∈ ct.endpts ℓ, ∀ ω : Fin N → Bool,
        claim_eq9_Fall ct ℓ N s l n v ω ≤ E) :
    ct.failMass s ℓ ≤
      ((claim_eq9_Tset ((ct.L ℓ : ℤ) ^ 100)).card *
        ((claim_eq9_Tset ((ct.L ℓ : ℤ) ^ 100)).card * ((ct.endpts ℓ).card * 2 ^ N)) * 4 : ℕ) * E := by
  set T := claim_eq9_Tset ((ct.L ℓ : ℤ) ^ 100) with hT
  set I : Finset ((ℤ × ℤ × ℕ × (Fin N → Bool)) × Fin 4) :=
    (T ×ˢ T ×ˢ ct.endpts ℓ ×ˢ (Finset.univ : Finset (Fin N → Bool))) ×ˢ Finset.univ with hI
  have hcard : I.card = T.card * (T.card * ((ct.endpts ℓ).card * 2 ^ N)) * 4 := by
    simp [hI, Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_bool]
  have hfail : ct.failMass s ℓ = claim_eq9_smass ct s (fun x M u t t' => ct.pass9 s ℓ x M u t t') :=
    rfl
  have hmemT : ∀ l, l ∈ T ↔ 1 ≤ |l| ∧ |l| ≤ (ct.L ℓ : ℤ) ^ 100 := by
    intro l
    simp only [hT, claim_eq9_Tset, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h3, abs_le.2 ⟨h1, h2⟩⟩
    · rintro ⟨h3, h4⟩; exact ⟨abs_le.1 h4, h3⟩
  rw [hfail]
  refine (claim_eq9_union ct s I _ (claim_eq9_Q ct s ℓ) ?_).trans ?_
  · intro x M u t t' hq
    rw [claim_eq9_pass9_iff] at hq
    push_neg at hq
    obtain ⟨l, n, hl1, hl2, hn1, hn2, v, hv, ω, hfail⟩ := hq
    have hmem : ∀ j : Fin 4, ((l, n, v, ω), j) ∈ I := fun j => by
      simp only [hI, Finset.mem_product, Finset.mem_univ, and_true]
      exact ⟨(hmemT l).2 ⟨hl1, hl2⟩, (hmemT n).2 ⟨hn1, hn2⟩, hv⟩
    by_cases h1 : claim_eq9_T1 ct s x M u t t' n v ω
    · by_cases h2 : claim_eq9_T2 ct s ℓ x M u t t' l
      · have h3 := hfail h1 h2
        by_cases hω : ω = fun _ => false
        · refine ⟨((l, n, v, ω), 2), hmem 2, ?_⟩
          simp only [claim_eq9_Q]
          simp only [show (2 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 1 by decide, if_false,
            if_true]
          push_neg
          exact ⟨hω, h3⟩
        · refine ⟨((l, n, v, ω), 3), hmem 3, ?_⟩
          simp only [claim_eq9_Q]
          simp only [show (3 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 1 by decide,
            show (3 : Fin 4) ≠ 2 by decide, if_false]
          push_neg
          exact ⟨hω, h3⟩
      · refine ⟨((l, n, v, ω), 1), hmem 1, ?_⟩
        simp only [claim_eq9_Q]
        simp only [show (1 : Fin 4) ≠ 0 by decide, if_false, if_true]
        exact h2
    · refine ⟨((l, n, v, ω), 0), hmem 0, ?_⟩
      simp only [claim_eq9_Q, if_true]
      exact h1
  · rw [← hcard]
    have : ∀ i ∈ I, claim_eq9_smass ct s (claim_eq9_Q ct s ℓ i) ≤ E := by
      rintro ⟨⟨l, n, v, ω⟩, j⟩ hi
      simp only [hI, Finset.mem_product, Finset.mem_univ, and_true] at hi
      obtain ⟨hl, hn, hv⟩ := hi
      have hb := hE l n ((hmemT l).1 hl).1 ((hmemT l).1 hl).2 ((hmemT n).1 hn).1
        ((hmemT n).1 hn).2 v hv ω
      unfold claim_eq9_Fall at hb
      refine le_trans ?_ hb
      fin_cases j
      · exact (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
      · exact (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
      · exact (le_max_right _ _).trans (le_max_left _ _)
      · exact le_max_right _ _
    calc ∑ i ∈ I, claim_eq9_smass ct s (claim_eq9_Q ct s ℓ i) ≤ ∑ _i ∈ I, E := sum_le_sum this
      _ = (I.card : ℝ) * E := by rw [Finset.sum_const, nsmul_eq_mul]

/-! ### Counting the tests -/

theorem claim_eq9_cardT (Lc : ℤ) (h : 0 ≤ Lc) :
    ((claim_eq9_Tset Lc).card : ℝ) ≤ 2 * Lc + 1 := by
  have h1 := Finset.card_filter_le (Finset.Icc (-Lc) Lc) (fun l : ℤ => 1 ≤ |l|)
  rw [Int.card_Icc] at h1
  have h2 : ((Lc + 1 - -Lc).toNat : ℤ) = 2 * Lc + 1 := by
    rw [Int.toNat_of_nonneg (by omega)]; ring
  have h3 : (((Lc + 1 - -Lc).toNat : ℕ) : ℝ) = 2 * Lc + 1 := by exact_mod_cast h2
  calc ((claim_eq9_Tset Lc).card : ℝ) ≤ ((Lc + 1 - -Lc).toNat : ℕ) := by
        unfold claim_eq9_Tset; exact_mod_cast h1
    _ = _ := h3

theorem claim_eq9_card_endpts (ct : Ctx) (ℓ : ℝ) : ((ct.endpts ℓ).card : ℝ) ≤ ct.ν + 2 := by
  have h1 : (ct.endpts ℓ).card ≤ ct.A + 1 + 1 := by
    unfold Ctx.endpts
    refine (Finset.card_insert_le _ _).trans ?_
    have := Finset.card_filter_le (Finset.range (ct.A + 1))
      (fun v => ct.v0 ℓ ≤ v ∧ ct.lexp ℓ ∣ v - ct.v0 ℓ)
    rw [Finset.card_range] at this
    omega
  have h2 : (ct.A : ℝ) ≤ ct.ν := by
    unfold Ctx.A Aex
    have hν : (0 : ℝ) ≤ ct.ν := by positivity
    calc (⌊(0.9 : ℝ) * ct.ν⌋₊ : ℝ) ≤ (0.9 : ℝ) * ct.ν := Nat.floor_le (by positivity)
      _ ≤ ct.ν := by linarith
  have h3 : ((ct.endpts ℓ).card : ℝ) ≤ (ct.A : ℝ) + 1 + 1 := by exact_mod_cast h1
  linarith

theorem claim_eq9_L_le (ct : Ctx) (hb : 2 ≤ ct.b) (ℓ : ℝ) (hℓ : 0 ≤ ℓ) (hη : 0 < ct.pr.η1)
    (hχ : 0 < ct.pr.χ) (hχ1 : ct.pr.χ ≤ 1) :
    (ct.L ℓ : ℝ) ≤ ct.Xr ^ (ℓ * ct.pr.η1) := by
  have hb1 : (1 : ℝ) < ct.b := by exact_mod_cast (by omega : 1 < ct.b)
  have hb0 : (0 : ℝ) < ct.b := by linarith
  have hX1 : 1 ≤ ct.Xr := one_le_pow₀ hb1.le
  have hX0 : 0 ≤ ct.Xr := by linarith
  have hηH : ct.η ct.H ≤ ct.pr.η1 := by
    unfold Ctx.η
    have : ct.pr.χ ^ (2 * ct.H) ≤ 1 := pow_le_one₀ hχ.le hχ1
    nlinarith
  have hηH0 : 0 ≤ ct.η ct.H := by unfold Ctx.η; positivity
  unfold Ctx.L Ctx.lexp
  push_cast
  rcases Nat.eq_zero_or_pos ct.Y with h0 | hpos
  · rw [h0]
    simp only [Nat.cast_zero, Real.logb_zero, mul_zero, Nat.floor_zero, pow_zero]
    exact Real.one_le_rpow hX1 (by positivity)
  · have hY1 : (1 : ℝ) ≤ ct.Y := by exact_mod_cast hpos
    have hY0 : (0 : ℝ) < ct.Y := by linarith
    have hlog : 0 ≤ Real.logb ct.b ct.Y := Real.logb_nonneg hb1 hY1
    have e1 : (ct.b : ℝ) ^ (⌊ℓ * Real.logb ct.b ct.Y⌋₊ : ℕ) ≤ (ct.b : ℝ) ^ (ℓ * Real.logb ct.b ct.Y) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hb1.le (Nat.floor_le (by positivity))
    have e2 : (ct.b : ℝ) ^ (ℓ * Real.logb ct.b ct.Y) = (ct.Y : ℝ) ^ ℓ := by
      rw [mul_comm, Real.rpow_mul hb0.le, Real.rpow_logb hb0 hb1.ne' hY0]
    have e3 : (ct.Y : ℝ) ≤ ct.Xr ^ ct.η ct.H := by
      unfold Ctx.Y Ctx.R
      exact Nat.floor_le (Real.rpow_nonneg hX0 _)
    have e4 : (ct.Y : ℝ) ^ ℓ ≤ (ct.Xr ^ ct.η ct.H) ^ ℓ := Real.rpow_le_rpow hY0.le e3 hℓ
    rw [← Real.rpow_mul hX0] at e4
    have e5 : ct.Xr ^ (ct.η ct.H * ℓ) ≤ ct.Xr ^ (ℓ * ct.pr.η1) :=
      Real.rpow_le_rpow_of_exponent_le hX1 (by nlinarith)
    linarith

theorem claim_eq9_nu_le (b : ℕ) (hb : 2 ≤ b) (ε : ℝ) (hε : 0 < ε) (ν : ℕ) :
    (ν : ℝ) + 2 ≤ (2 + 1 / (ε * Real.log 2)) * ((b : ℝ) ^ ν) ^ ε := by
  have hb2 : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hb0 : (0 : ℝ) < b := by linarith
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlb : Real.log 2 ≤ Real.log b := Real.log_le_log (by norm_num) hb2
  set Z := ((b : ℝ) ^ ν) ^ ε with hZ
  have hZe : Z = Real.exp (ν * Real.log b * ε) := by
    rw [hZ, Real.rpow_def_of_pos (by positivity), Real.log_pow]
  have hZ1 : 1 + ν * Real.log b * ε ≤ Z := by
    rw [hZe]; linarith [Real.add_one_le_exp (ν * Real.log b * ε)]
  have hν0 : (0 : ℝ) ≤ ν := by positivity
  have h1 : (ν : ℝ) * (ε * Real.log 2) ≤ Z := by
    have : (ν : ℝ) * (ε * Real.log 2) ≤ ν * Real.log b * ε := by
      have := mul_le_mul_of_nonneg_left hlb (mul_nonneg hν0 hε.le); nlinarith
    have : 0 ≤ ν * Real.log b * ε := by positivity
    linarith
  have hpos : 0 < ε * Real.log 2 := by positivity
  have k : (ν : ℝ) ≤ 1 / (ε * Real.log 2) * Z := by
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hpos]; exact h1
  have hZ1' : 1 ≤ Z := by
    have : 0 ≤ ν * Real.log b * ε := by positivity
    linarith
  calc (ν : ℝ) + 2 ≤ 1 / (ε * Real.log 2) * Z + 2 * Z := by linarith
    _ = _ := by ring

/-- one scale: from the per-test bound `C X^{-θ}` to the bound on the failing mass. -/
theorem claim_eq9_step (ct : Ctx) (hb : 2 ≤ ct.b) (hη : 0 < ct.pr.η1) (hχ : 0 < ct.pr.χ)
    (hχ1 : ct.pr.χ ≤ 1) (θ ℓ : ℝ) (hθ : 0 < θ) (hℓ : 0 < ℓ)
    (hℓθ : 100 * (ℓ * ct.pr.η1) ≤ θ / 8) (C : ℝ) (hC : 0 ≤ C) {N : ℕ} (Nmax : ℕ) (hN : N ≤ Nmax)
    (s : Sched ct.H N)
    (hE : ∀ l n : ℤ, 1 ≤ |l| → |l| ≤ (ct.L ℓ : ℤ) ^ 100 → 1 ≤ |n| →
      |n| ≤ (ct.L ℓ : ℤ) ^ 100 → ∀ v ∈ ct.endpts ℓ, ∀ ω : Fin N → Bool,
        claim_eq9_Fall ct ℓ N s l n v ω ≤ C * ct.Xr ^ (-θ)) :
    ct.failMass s ℓ ≤
      (36 * (2 + 1 / (θ / 4 * Real.log 2)) * 2 ^ Nmax * C) * ct.Xr ^ (-(θ / 2)) := by
  have hb1 : (1 : ℝ) < ct.b := by exact_mod_cast (by omega : 1 < ct.b)
  have hX1 : 1 ≤ ct.Xr := one_le_pow₀ hb1.le
  have hX0 : 0 < ct.Xr := by linarith
  have hdet := claim_eq9_det ct s ℓ _ hE
  set T := claim_eq9_Tset ((ct.L ℓ : ℤ) ^ 100) with hT
  set K : ℝ := 2 + 1 / (θ / 4 * Real.log 2) with hK
  set q : ℝ := ct.Xr ^ (θ / 8) with hq
  have hq0 : 0 ≤ q := by positivity
  -- L ≥ 1 and L^100 ≤ q
  have hL1 : (1 : ℝ) ≤ ct.L ℓ := by
    unfold Ctx.L; push_cast; exact one_le_pow₀ hb1.le
  have hLq : (ct.L ℓ : ℝ) ^ 100 ≤ q := by
    have h1 := claim_eq9_L_le ct hb ℓ hℓ.le hη hχ hχ1
    have h2 : (ct.L ℓ : ℝ) ^ 100 ≤ (ct.Xr ^ (ℓ * ct.pr.η1)) ^ (100 : ℕ) :=
      pow_le_pow_left₀ (by positivity) h1 100
    rw [← Real.rpow_natCast (ct.Xr ^ (ℓ * ct.pr.η1)) 100, ← Real.rpow_mul hX0.le] at h2
    refine h2.trans (Real.rpow_le_rpow_of_exponent_le hX1 ?_)
    push_cast; linarith
  have hTc : (T.card : ℝ) ≤ 3 * q := by
    have h := claim_eq9_cardT ((ct.L ℓ : ℤ) ^ 100) (by positivity)
    push_cast at h
    have : (1 : ℝ) ≤ (ct.L ℓ : ℝ) ^ 100 := one_le_pow₀ hL1
    linarith
  have hEc : ((ct.endpts ℓ).card : ℝ) ≤ K * q ^ 2 := by
    have h1 := claim_eq9_card_endpts ct ℓ
    have h2 := claim_eq9_nu_le ct.b hb (θ / 4) (by positivity) ct.ν
    have h3 : ((ct.b : ℝ) ^ ct.ν) ^ (θ / 4) = q ^ 2 := by
      rw [hq, ← Real.rpow_natCast (ct.Xr ^ (θ / 8)) 2, ← Real.rpow_mul hX0.le]
      show ((ct.b : ℝ) ^ ct.ν) ^ (θ / 4) = ((ct.b : ℝ) ^ ct.ν) ^ (θ / 8 * ((2 : ℕ) : ℝ))
      congr 1; push_cast; ring
    rw [h3] at h2
    linarith
  have h2N : (2 : ℝ) ^ N ≤ 2 ^ Nmax := pow_le_pow_right₀ (by norm_num) hN
  have hq4 : q ^ 4 * ct.Xr ^ (-θ) = ct.Xr ^ (-(θ / 2)) := by
    rw [hq, ← Real.rpow_natCast (ct.Xr ^ (θ / 8)) 4, ← Real.rpow_mul hX0.le, ← Real.rpow_add hX0]
    congr 1; push_cast; ring
  refine hdet.trans ?_
  push_cast
  have hCX : 0 ≤ C * ct.Xr ^ (-θ) := by positivity
  calc (T.card : ℝ) * ((T.card : ℝ) * (((ct.endpts ℓ).card : ℝ) * 2 ^ N)) * 4 * (C * ct.Xr ^ (-θ))
      ≤ (3 * q) * ((3 * q) * ((K * q ^ 2) * 2 ^ Nmax)) * 4 * (C * ct.Xr ^ (-θ)) := by
        gcongr
    _ = 36 * K * 2 ^ Nmax * C * (q ^ 4 * ct.Xr ^ (-θ)) := by ring
    _ = _ := by rw [hq4]

/-! ### Reductions of the distinguished-corner tests to `claim_eq9_base` (proved) -/

theorem claim_eq9_smass_anti (ct : Ctx) {N : ℕ} (s : Sched ct.H N)
    (Q1 Q2 : ℤ → ℕ → (Fin ct.H → ℕ) → (Fin N → ℕ) → (Fin N → ℕ) → Prop)
    (h : ∀ x M u t t', Q1 x M u t t' → Q2 x M u t t') :
    claim_eq9_smass ct s Q2 ≤ claim_eq9_smass ct s Q1 := by
  unfold claim_eq9_smass
  refine sum_le_sum fun x _ => sum_le_sum fun M _ => sum_le_sum fun u _ =>
    sum_le_sum fun t _ => sum_le_sum fun t' _ => ?_
  have hw := ct.lawW_nonneg s (x : ℤ) M u t t'
  by_cases h1 : Q1 x M u t t'
  · rw [if_pos (h _ _ _ _ _ h1), if_pos h1]
  · rw [if_neg h1]; split_ifs <;> [exact hw; exact le_rfl]

theorem claim_eq9_smass_true (ct : Ctx) {N : ℕ} (s : Sched ct.H N)
    (Q : ℤ → ℕ → (Fin ct.H → ℕ) → (Fin N → ℕ) → (Fin N → ℕ) → Prop)
    (h : ∀ x M u t t', Q x M u t t') : claim_eq9_smass ct s Q ≤ 0 := by
  unfold claim_eq9_smass
  refine le_of_eq ?_
  refine sum_eq_zero fun x _ => sum_eq_zero fun M _ => sum_eq_zero fun u _ =>
    sum_eq_zero fun t _ => sum_eq_zero fun t' _ => ?_
  rw [if_pos (h _ _ _ _ _)]

theorem claim_eq9_drawsum (ct : Ctx) {N : ℕ} (s : Sched ct.H N) (hs : ct.SchedOK s) (x : ℤ)
    (M : ℕ) (u : Fin ct.H → ℕ) :
    ∑ t ∈ ct.tbox s, ∑ t' ∈ ct.tbox s, ∏ i, (ct.dlaw (s.band i) M (s.hi i)
        (ct.cornerPos s x M u t t' i) (t i) *
      ct.dlaw (s.band i) M (s.hi i) (ct.cornerPos s x M u t t' i) (t' i)) ≤ 1 := by
  classical
  have hdw0 : ∀ (hb : Fin ct.H) (M p : ℕ) (c : ℤ) (t : ℕ), 0 ≤ ct.dwt hb M p c t :=
    fun hb M p c t => Finset.prod_nonneg fun _ _ => le_max_left _ _
  have hdl0 : ∀ (hb : Fin ct.H) (M p : ℕ) (c : ℤ) (t : ℕ), 0 ≤ ct.dlaw hb M p c t :=
    fun hb M p c t => ct.dlaw_nonneg hb M p c t
  have hdl1 : ∀ (hb : Fin ct.H) (M p : ℕ) (c : ℤ),
      ∑ t ∈ Finset.range (ct.G hb), ct.dlaw hb M p c t ≤ 1 := by
    intro hb M p c
    unfold Ctx.dlaw
    rw [← Finset.sum_div]
    exact div_le_one_of_le₀ le_rfl (Finset.sum_nonneg fun _ _ => hdw0 _ _ _ _ _)
  refine claim_law_mass_abs (fun i => Finset.range (ct.G (s.band i))) (fun i => (s.band i : ℕ))
    (fun i t t' => ct.dlaw (s.band i) M (s.hi i) (ct.cornerPos s x M u t t' i) (t i) *
      ct.dlaw (s.band i) M (s.hi i) (ct.cornerPos s x M u t t' i) (t' i))
    (fun i t t' => mul_nonneg (hdl0 _ _ _ _ _) (hdl0 _ _ _ _ _)) ?_ ?_
  · intro i t t' t2 t2' h
    have hc : ct.cornerPos s x M u t t' i = ct.cornerPos s x M u t2 t2' i := by
      unfold Ctx.cornerPos
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : s.corner i j = true
      · have hlt := (hs i).2.2.2.2 j hj
        have := h j (Or.inl (by exact_mod_cast hlt))
        simp [hj, this.1, this.2]
      · simp [hj]
    rw [hc, (h i (Or.inr rfl)).1, (h i (Or.inr rfl)).2]
  · intro i t t'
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
    simp only [hc, Function.update_self]
    rw [← Finset.sum_mul_sum]
    exact mul_le_one₀ (hdl1 _ _ _ _) (Finset.sum_nonneg fun _ _ => hdl0 _ _ _ _ _) (hdl1 _ _ _ _)

/-- a test depending only on `(x, M, u)`: the draws integrate out. -/
theorem claim_eq9_drawfree (ct : Ctx) {N : ℕ} (s : Sched ct.H N) (hs : ct.SchedOK s)
    (Q : ℤ → ℕ → (Fin ct.H → ℕ) → Prop) :
    claim_eq9_smass ct s (fun x M u _ _ => Q x M u) ≤
      ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ ct.Mset, ∑ u ∈ ct.ubox,
        if Q x M u then 0 else ct.jw x M * ∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹ := by
  unfold claim_eq9_smass
  refine sum_le_sum fun x _ => sum_le_sum fun M _ => sum_le_sum fun u _ => ?_
  by_cases hq : Q x M u
  · simp [hq]
  · simp only [hq, if_false]
    have hA0 : 0 ≤ ct.jw x M * ∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹ :=
      mul_nonneg (ct.jw_nonneg _ _) (Finset.prod_nonneg fun _ _ => inv_nonneg.2 (Nat.cast_nonneg _))
    calc ∑ t ∈ ct.tbox s, ∑ t' ∈ ct.tbox s, ct.lawW s x M u t t'
        = (ct.jw x M * ∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹) *
          ∑ t ∈ ct.tbox s, ∑ t' ∈ ct.tbox s, ∏ i, (ct.dlaw (s.band i) M (s.hi i)
            (ct.cornerPos s x M u t t' i) (t i) *
          ct.dlaw (s.band i) M (s.hi i) (ct.cornerPos s x M u t t' i) (t' i)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [Finset.mul_sum]
          rfl
      _ ≤ (ct.jw x M * ∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹) * 1 :=
          mul_le_mul_of_nonneg_left (claim_eq9_drawsum ct s hs x M u) hA0
      _ = _ := mul_one _

theorem claim_eq9_a_zero (ct : Ctx) {N : ℕ} (s : Sched ct.H N) (x : ℤ) (M : ℕ)
    (u : Fin ct.H → ℕ) (t t' : Fin N → ℕ) :
    claim_eq9_a ct s x M u t t' (fun _ => false) = claim_eq9_a0 ct x M u := by
  simp [claim_eq9_a, claim_eq9_a0, Ctx.zc]

/-- the base mass bounds the mass of any `(x, M, u)`-test equivalent to the arc test. -/
theorem claim_eq9_to_base (ct : Ctx) {N : ℕ} (s : Sched ct.H N) (hs : ct.SchedOK s)
    (Q : ℤ → ℕ → (Fin ct.H → ℕ) → (Fin N → ℕ) → (Fin N → ℕ) → Prop) (k : ℤ) (w : ℕ)
    (h : ∀ x M u t t', claim_eq9_Yq ct ≤ dist1 (k * claim_eq9_a0 ct x M u / (ct.b : ℝ) ^ w) →
      Q x M u t t') :
    claim_eq9_smass ct s Q ≤ claim_eq9_bmass ct k w :=
  (claim_eq9_smass_anti ct s _ Q h).trans (claim_eq9_drawfree ct s hs _)

/-- numerical facts at one scale (`η₁ ≤ 1/1000`, `ℓ ≤ 10^{-5}`, `ℓ'' ≥ 1`, `ν ≥ 100`). -/
theorem claim_eq9_num (ct : Ctx) (hb : 2 ≤ ct.b) (hη' : ct.pr.η1 ≤ 1 / 1000)
    (hη : 0 < ct.pr.η1) (hχ : 0 < ct.pr.χ) (hχ1 : ct.pr.χ ≤ 1) (ℓ : ℝ) (hℓ : 0 < ℓ)
    (hℓ' : ℓ ≤ 1 / 100000) (hlexp : 1 ≤ ct.lexp ℓ) (hν : 100 ≤ ct.ν) :
    ct.v0 ℓ ≤ ct.B ∧ ct.B ≤ ct.A ∧
    (∀ m : ℤ, |m| ≤ (ct.L ℓ : ℤ) ^ 100 →
      (|m| : ℝ) * (ct.Y : ℝ) ^ (0.008 : ℝ) * (ct.b : ℝ) ^ ct.v0 ℓ ≤ (ct.b : ℝ) ^ ct.B) ∧
    (∀ m : ℤ, |m| ≤ (ct.L ℓ : ℤ) ^ 100 →
      2 * ((|m| : ℝ) * (ct.Y : ℝ) ^ (0.008 : ℝ)) ≤ (ct.b : ℝ) ^ ct.v0 ℓ) := by
  have hb1 : (1 : ℝ) < ct.b := by exact_mod_cast (by omega : 1 < ct.b)
  have hb2 : (2 : ℝ) ≤ ct.b := by exact_mod_cast hb
  have hb0 : (0 : ℝ) < ct.b := by linarith
  have hX0 : (0 : ℝ) ≤ ct.Xr := by unfold Ctx.Xr; positivity
  have hYpos : 0 < ct.Y := by
    rcases Nat.eq_zero_or_pos ct.Y with h0 | h0
    · exfalso
      have : ct.lexp ℓ = 0 := by unfold Ctx.lexp; rw [h0]; simp
      omega
    · exact h0
  have hY0 : (0 : ℝ) < ct.Y := by exact_mod_cast hYpos
  have hY1 : (1 : ℝ) ≤ ct.Y := by exact_mod_cast hYpos
  set y : ℝ := Real.logb ct.b ct.Y with hy
  have hy0 : 0 ≤ y := Real.logb_nonneg hb1 hY1
  have hYe : (ct.Y : ℝ) = (ct.b : ℝ) ^ y := (Real.rpow_logb hb0 hb1.ne' hY0).symm
  have hlexp_le : (ct.lexp ℓ : ℝ) ≤ ℓ * y := Nat.floor_le (by positivity)
  have hℓy : ℓ * y ≤ y / 100000 := by nlinarith
  have hlexp1 : (1 : ℝ) ≤ ct.lexp ℓ := by exact_mod_cast hlexp
  have hy1 : 100000 ≤ y := by linarith
  -- y ≤ ν / 1000
  have hyν : y ≤ ct.ν / 1000 := by
    have e3 : (ct.Y : ℝ) ≤ ct.Xr ^ ct.η ct.H := by
      unfold Ctx.Y Ctx.R; exact Nat.floor_le (Real.rpow_nonneg hX0 _)
    have e4 : ct.Xr ^ ct.η ct.H = (ct.b : ℝ) ^ ((ct.ν : ℝ) * ct.η ct.H) := by
      unfold Ctx.Xr; rw [← Real.rpow_natCast, ← Real.rpow_mul hb0.le]
    have e5 : y ≤ (ct.ν : ℝ) * ct.η ct.H := by
      rw [hy, ← Real.logb_rpow hb0 hb1.ne' (x := (ct.ν : ℝ) * ct.η ct.H)]
      exact Real.logb_le_logb_of_le hb1 hY0 (by rw [← e4]; exact e3)
    have hηH : ct.η ct.H ≤ ct.pr.η1 := by
      unfold Ctx.η
      have : ct.pr.χ ^ (2 * ct.H) ≤ 1 := pow_le_one₀ hχ.le hχ1
      nlinarith
    have hν0 : (0 : ℝ) ≤ ct.ν := by positivity
    have : (ct.ν : ℝ) * ct.η ct.H ≤ ct.ν * (1 / 1000) :=
      mul_le_mul_of_nonneg_left (hηH.trans hη') hν0
    linarith
  have hνr : (100 : ℝ) ≤ ct.ν := by exact_mod_cast hν
  -- v0 bounds
  have hc_lt : ((⌈(0.01 : ℝ) * y⌉₊ : ℕ) : ℝ) < 0.01 * y + 1 := Nat.ceil_lt_add_one (by positivity)
  have hc_ge : (0.01 : ℝ) * y ≤ ((⌈(0.01 : ℝ) * y⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
  have hr : ((((ct.B : ℤ) - ⌈(0.01 : ℝ) * y⌉₊) % (ct.lexp ℓ : ℤ)).toNat) < ct.lexp ℓ := by
    have h1 := Int.emod_nonneg ((ct.B : ℤ) - ⌈(0.01 : ℝ) * y⌉₊) (by omega : (ct.lexp ℓ : ℤ) ≠ 0)
    have h2 := Int.emod_lt_of_pos ((ct.B : ℤ) - ⌈(0.01 : ℝ) * y⌉₊) (by omega : (0 : ℤ) < ct.lexp ℓ)
    omega
  have hv0def : ct.v0 ℓ = ⌈(0.01 : ℝ) * y⌉₊ +
      ((((ct.B : ℤ) - ⌈(0.01 : ℝ) * y⌉₊) % (ct.lexp ℓ : ℤ)).toNat) := rfl
  have hr' : (((((ct.B : ℤ) - ⌈(0.01 : ℝ) * y⌉₊) % (ct.lexp ℓ : ℤ)).toNat : ℕ) : ℝ) + 1
      ≤ ct.lexp ℓ := by exact_mod_cast hr
  have hv0_le : (ct.v0 ℓ : ℝ) ≤ 0.01 * y + ℓ * y := by
    rw [hv0def]; push_cast; linarith
  have hv0_ge : (0.01 : ℝ) * y ≤ ct.v0 ℓ := by
    rw [hv0def]; push_cast
    have : (0 : ℝ) ≤ (((((ct.B : ℤ) - ⌈(0.01 : ℝ) * y⌉₊) % (ct.lexp ℓ : ℤ)).toNat : ℕ) : ℝ) :=
      Nat.cast_nonneg _
    linarith
  -- B bounds
  have hB : (ct.ν : ℝ) * 0.05 - 1 < ct.B := by
    unfold Ctx.B Bex
    have hν0 : (0 : ℝ) ≤ ct.ν := by positivity
    split_ifs
    · have := Nat.lt_floor_add_one ((0.05 : ℝ) * ct.ν); linarith
    · have := Nat.lt_floor_add_one ((0.5 : ℝ) * ct.ν); linarith
  have hBA : ct.B ≤ ct.A := by
    unfold Ctx.B Ctx.A Bex Aex
    have hν0 : (0 : ℝ) ≤ ct.ν := by positivity
    split_ifs
    · exact Nat.floor_le_floor (by linarith)
    · exact Nat.floor_le_floor (by linarith)
  have hv0B : ct.v0 ℓ ≤ ct.B := by
    have : (ct.v0 ℓ : ℝ) < ct.B + 1 := by linarith
    have : ct.v0 ℓ < ct.B + 1 := by exact_mod_cast this
    omega
  -- powers
  have hpow : ∀ n : ℕ, (ct.b : ℝ) ^ n = (ct.b : ℝ) ^ (n : ℝ) := fun n => (Real.rpow_natCast _ _).symm
  have hm : ∀ m : ℤ, |m| ≤ (ct.L ℓ : ℤ) ^ 100 →
      (|m| : ℝ) ≤ (ct.b : ℝ) ^ ((100 : ℝ) * ct.lexp ℓ) := by
    intro m hm'
    have h1 : (|m| : ℝ) ≤ ((ct.L ℓ : ℝ)) ^ 100 := by
      have : ((|m| : ℤ) : ℝ) ≤ (((ct.L ℓ : ℤ) ^ 100 : ℤ) : ℝ) := by exact_mod_cast hm'
      push_cast at this; exact this
    have h2 : ((ct.L ℓ : ℝ)) ^ 100 = (ct.b : ℝ) ^ ((100 : ℝ) * ct.lexp ℓ) := by
      unfold Ctx.L; push_cast
      rw [← pow_mul, hpow]; congr 1; push_cast; ring
    linarith
  have hYp : (ct.Y : ℝ) ^ (0.008 : ℝ) = (ct.b : ℝ) ^ (0.008 * y) := by
    rw [hYe, ← Real.rpow_mul hb0.le, mul_comm]
  refine ⟨hv0B, hBA, ?_, ?_⟩
  · intro m hm'
    have h1 := hm m hm'
    rw [hYp, hpow (ct.v0 ℓ), hpow ct.B]
    calc (|m| : ℝ) * (ct.b : ℝ) ^ (0.008 * y) * (ct.b : ℝ) ^ (ct.v0 ℓ : ℝ)
        ≤ (ct.b : ℝ) ^ ((100 : ℝ) * ct.lexp ℓ) * (ct.b : ℝ) ^ (0.008 * y) *
            (ct.b : ℝ) ^ (ct.v0 ℓ : ℝ) := by gcongr
      _ = (ct.b : ℝ) ^ ((100 : ℝ) * ct.lexp ℓ + 0.008 * y + ct.v0 ℓ) := by
          rw [Real.rpow_add hb0, Real.rpow_add hb0]
      _ ≤ (ct.b : ℝ) ^ (ct.B : ℝ) := Real.rpow_le_rpow_of_exponent_le hb1.le (by linarith)
  · intro m hm'
    have h1 := hm m hm'
    rw [hYp, hpow (ct.v0 ℓ)]
    calc 2 * ((|m| : ℝ) * (ct.b : ℝ) ^ (0.008 * y))
        ≤ (ct.b : ℝ) ^ (1 : ℝ) * ((ct.b : ℝ) ^ ((100 : ℝ) * ct.lexp ℓ) * (ct.b : ℝ) ^ (0.008 * y)) := by
          rw [Real.rpow_one]; gcongr
      _ = (ct.b : ℝ) ^ (1 + (100 : ℝ) * ct.lexp ℓ + 0.008 * y) := by
          rw [Real.rpow_add hb0, Real.rpow_add hb0]; ring
      _ ≤ (ct.b : ℝ) ^ (ct.v0 ℓ : ℝ) := Real.rpow_le_rpow_of_exponent_le hb1.le (by linarith)

theorem claim_eq9_mem_endpts (ct : Ctx) (ℓ : ℝ) (hv0A : ct.v0 ℓ ≤ ct.A) (v : ℕ)
    (hv : v ∈ ct.endpts ℓ) : ct.v0 ℓ ≤ v ∧ v ≤ ct.A := by
  unfold Ctx.endpts at hv
  rcases Finset.mem_insert.1 hv with h | h
  · subst h; exact ⟨hv0A, le_rfl⟩
  · simp only [Finset.mem_filter, Finset.mem_range] at h
    exact ⟨h.2.1, by omega⟩

/-- at one scale: the three distinguished-corner tests from the base estimate. -/
theorem claim_eq9_easy_ct (ct : Ctx) (hb : 2 ≤ ct.b) (hη' : ct.pr.η1 ≤ 1 / 1000)
    (hη : 0 < ct.pr.η1) (hχ : 0 < ct.pr.χ) (hχ1 : ct.pr.χ ≤ 1) (ℓ : ℝ) (hℓ : 0 < ℓ)
    (hℓ' : ℓ ≤ 1 / 100000) (hlexp : 1 ≤ ct.lexp ℓ) (hν : 100 ≤ ct.ν) {N : ℕ}
    (s : Sched ct.H N) (hs : ct.SchedOK s) (l n : ℤ) (hl1 : 1 ≤ |l|)
    (hl2 : |l| ≤ (ct.L ℓ : ℤ) ^ 100) (hn1 : 1 ≤ |n|) (hn2 : |n| ≤ (ct.L ℓ : ℤ) ^ 100)
    (v : ℕ) (hv : v ∈ ct.endpts ℓ) (ω : Fin N → Bool) (E : ℝ) (hE0 : 0 ≤ E)
    (hbase : ∀ (k : ℤ) (w : ℕ), k ≠ 0 → w ≤ ct.A →
      (|k| : ℝ) * (ct.Y : ℝ) ^ (0.008 : ℝ) ≤ (ct.b : ℝ) ^ w → claim_eq9_bmass ct k w ≤ E) :
    claim_eq9_F1z ct ℓ N s l n v ω ≤ E ∧ claim_eq9_F2 ct ℓ N s l n v ω ≤ E ∧
      claim_eq9_F3 ct ℓ N s l n v ω ≤ E := by
  obtain ⟨hv0B, hBA, h3, h4⟩ := claim_eq9_num ct hb hη' hη hχ hχ1 ℓ hℓ hℓ' hlexp hν
  obtain ⟨hv0v, hvA⟩ := claim_eq9_mem_endpts ct ℓ (hv0B.trans hBA) v hv
  have hb0 : (0 : ℝ) < ct.b := by exact_mod_cast (by omega : 0 < ct.b)
  have hβ : (ct.b : ℝ) ≠ 0 := hb0.ne'
  have hb1 : (1 : ℝ) ≤ ct.b := by exact_mod_cast (by omega : 1 ≤ ct.b)
  have hl0 : l ≠ 0 := by rintro rfl; simp at hl1
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn1
  have hYp : (0 : ℝ) ≤ (ct.Y : ℝ) ^ (0.008 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  -- single test bound
  have hsingle : ∀ m : ℤ, |m| ≤ (ct.L ℓ : ℤ) ^ 100 → ∀ w, ct.v0 ℓ ≤ w →
      2 * ((|m| : ℝ) * (ct.Y : ℝ) ^ (0.008 : ℝ)) ≤ (ct.b : ℝ) ^ w := fun m hm w hw =>
    (h4 m hm).trans (pow_le_pow_right₀ hb1 hw)
  refine ⟨?_, ?_, ?_⟩
  · -- first test at ω = 0
    by_cases hω : ω = fun _ => false
    · refine (claim_eq9_to_base ct s hs _ n v fun x M u t t' h => Or.inr ?_).trans
        (hbase n v hn0 hvA ?_)
      · unfold claim_eq9_T1; rw [hω, claim_eq9_a_zero]; exact h
      · have := hsingle n hn2 v hv0v
        have : (0 : ℝ) ≤ (|n| : ℝ) * (ct.Y : ℝ) ^ (0.008 : ℝ) := by positivity
        linarith
    · exact (claim_eq9_smass_true ct s _ fun _ _ _ _ _ => Or.inl hω).trans hE0
  · -- second test
    have hsplit : (ct.b : ℝ) ^ ct.B = (ct.b : ℝ) ^ ct.v0 ℓ * (ct.b : ℝ) ^ (ct.B - ct.v0 ℓ) := by
      rw [← pow_add, Nat.add_sub_cancel' hv0B]
    refine (claim_eq9_to_base ct s hs _ l (ct.B - ct.v0 ℓ) fun x M u t t' h => ?_).trans
      (hbase l (ct.B - ct.v0 ℓ) hl0 (le_trans (Nat.sub_le _ _) hBA) ?_)
    · unfold claim_eq9_T2
      rw [claim_eq9_a_zero]
      convert h using 2
      rw [hsplit]; field_simp
    · have h := h3 l hl2
      rw [hsplit] at h
      have hp : (0 : ℝ) < (ct.b : ℝ) ^ ct.v0 ℓ := by positivity
      nlinarith
  · -- mixed test at ω = 0
    by_cases hω : ω = fun _ => false
    · by_cases hz : (l : ℝ) / (ct.b : ℝ) ^ ct.B + n / (ct.b : ℝ) ^ v = 0
      · exact (claim_eq9_smass_true ct s _ fun _ _ _ _ _ => Or.inr (Or.inl ⟨hω, hz⟩)).trans hE0
      · set w := max ct.B v with hw
        set k : ℤ := l * (ct.b : ℤ) ^ (w - ct.B) + n * (ct.b : ℤ) ^ (w - v) with hk
        have e1 : (ct.b : ℝ) ^ w = (ct.b : ℝ) ^ ct.B * (ct.b : ℝ) ^ (w - ct.B) := by
          rw [← pow_add, Nat.add_sub_cancel' (le_max_left _ _)]
        have e2 : (ct.b : ℝ) ^ w = (ct.b : ℝ) ^ v * (ct.b : ℝ) ^ (w - v) := by
          rw [← pow_add, Nat.add_sub_cancel' (le_max_right _ _)]
        have hid : ∀ a : ℝ, (k : ℝ) * a / (ct.b : ℝ) ^ w =
            l * a / (ct.b : ℝ) ^ ct.B + n * a / (ct.b : ℝ) ^ v := by
          intro a
          have t1 : (l : ℝ) * (ct.b : ℝ) ^ (w - ct.B) * a / (ct.b : ℝ) ^ w
              = l * a / (ct.b : ℝ) ^ ct.B := by rw [e1]; field_simp
          have t2 : (n : ℝ) * (ct.b : ℝ) ^ (w - v) * a / (ct.b : ℝ) ^ w
              = n * a / (ct.b : ℝ) ^ v := by rw [e2]; field_simp
          rw [hk]; push_cast
          rw [← t1, ← t2]; ring
        have hk0 : k ≠ 0 := by
          intro h0
          apply hz
          have := hid 1
          rw [h0] at this
          simp only [Int.cast_zero, zero_mul, zero_div, mul_one] at this
          linarith
        refine (claim_eq9_to_base ct s hs _ k w fun x M u t t' h => Or.inr (Or.inr ?_)).trans
          (hbase k w hk0 (max_le hBA hvA) ?_)
        · rw [claim_eq9_a_zero, hω, claim_eq9_a_zero, ← hid]; exact h
        · have hkabs : (|k| : ℝ) ≤ |(l : ℝ)| * (ct.b : ℝ) ^ (w - ct.B)
              + |(n : ℝ)| * (ct.b : ℝ) ^ (w - v) := by
            have : (k : ℝ) = l * (ct.b : ℝ) ^ (w - ct.B) + n * (ct.b : ℝ) ^ (w - v) := by
              rw [hk]; push_cast; ring
            rw [this]
            refine (abs_add_le _ _).trans (le_of_eq ?_)
            rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (ct.b : ℝ) ^ (w - ct.B)),
              abs_of_pos (by positivity : (0 : ℝ) < (ct.b : ℝ) ^ (w - v))]
          have hlB := hsingle l hl2 ct.B hv0B
          have hnv := hsingle n hn2 v hv0v
          have hp1 : (0 : ℝ) < (ct.b : ℝ) ^ (w - ct.B) := by positivity
          have hp2 : (0 : ℝ) < (ct.b : ℝ) ^ (w - v) := by positivity
          have hlx : (0 : ℝ) ≤ |(l : ℝ)| * (ct.Y : ℝ) ^ (0.008 : ℝ) := by positivity
          have hnx : (0 : ℝ) ≤ |(n : ℝ)| * (ct.Y : ℝ) ^ (0.008 : ℝ) := by positivity
          have a1 : |(l : ℝ)| * (ct.Y : ℝ) ^ (0.008 : ℝ) * (ct.b : ℝ) ^ (w - ct.B)
              ≤ (ct.b : ℝ) ^ w / 2 := by
            rw [e1]; nlinarith
          have a2 : |(n : ℝ)| * (ct.Y : ℝ) ^ (0.008 : ℝ) * (ct.b : ℝ) ^ (w - v)
              ≤ (ct.b : ℝ) ^ w / 2 := by
            rw [e2]; nlinarith
          calc (|k| : ℝ) * (ct.Y : ℝ) ^ (0.008 : ℝ)
              ≤ (|(l : ℝ)| * (ct.b : ℝ) ^ (w - ct.B) + |(n : ℝ)| * (ct.b : ℝ) ^ (w - v)) *
                  (ct.Y : ℝ) ^ (0.008 : ℝ) := mul_le_mul_of_nonneg_right hkabs hYp
            _ = |(l : ℝ)| * (ct.Y : ℝ) ^ (0.008 : ℝ) * (ct.b : ℝ) ^ (w - ct.B)
                + |(n : ℝ)| * (ct.Y : ℝ) ^ (0.008 : ℝ) * (ct.b : ℝ) ^ (w - v) := by ring
            _ ≤ _ := by linarith
    · exact (claim_eq9_smass_true ct s _ fun _ _ _ _ _ => Or.inl hω).trans hE0

theorem claim_eq9_basic2 (b : ℕ) (P : ℤ[X]) :
    Regime b P (fun pr => 0 < pr.η1 ∧ pr.η1 ≤ 1 / 1000 ∧ 0 < pr.χ ∧ pr.χ ≤ 1) := by
  intro m E hE a0 c0 l' ha1 ha2 hc0 hs CP hCP
  exact ⟨0, fun k _ _ => ⟨1 / 1000, by norm_num, fun η1 h1 h2 =>
    ⟨1, one_pos, fun χ h3 h4 => ⟨h1, h2.le, h3, h4.le⟩⟩⟩⟩

theorem claim_eq9_bnd_mono (cts : ℕ → Ctx)
    (F G : (ct : Ctx) → ℝ → (N : ℕ) → Sched ct.H N → ℤ → ℤ → ℕ → (Fin N → Bool) → ℝ)
    (hFG : ∀ ct ℓ N s l n v ω, F ct ℓ N s l n v ω ≤ G ct ℓ N s l n v ω)
    (hG : claim_eq9_Bnd cts G) : claim_eq9_Bnd cts F := by
  obtain ⟨θ, hθ, ℓ1, hℓ1, H⟩ := hG
  refine ⟨θ, hθ, ℓ1, hℓ1, fun ℓ hℓ hℓ' Nmax => ?_⟩
  obtain ⟨C, hC, ν0, K⟩ := H ℓ hℓ hℓ' Nmax
  exact ⟨C, hC, ν0, fun ν hν N hN s hs l n h1 h2 h3 h4 v hv ω =>
    (hFG _ _ _ _ _ _ _ _).trans (K ν hν N hN s hs l n h1 h2 h3 h4 v hv ω)⟩

/-- the three distinguished-corner tests, from `claim_eq9_base` and `claim_L_growth`. -/
theorem claim_eq9_easy (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : 3 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) :
    Regime b P (fun pr => ForBands b P pr (fun cts => claim_eq9_Bnd cts
      (fun ct ℓ N s l n v ω => max (max (claim_eq9_F1z ct ℓ N s l n v ω)
        (claim_eq9_F2 ct ℓ N s l n v ω)) (claim_eq9_F3 ct ℓ N s l n v ω)))) := by
  refine regime_mono b P (regime_and (claim_eq9_basic2 b P)
    (regime_and (claim_eq9_base b hb P hd hlead) (claim_L_growth b hb P hd))) ?_
  rintro pr ⟨⟨hη, hη', hχ, hχ1⟩, hbase, hLg⟩ ν1 bands hbands
  obtain ⟨θ, hθ, C, hC, νb, HB⟩ := hbase ν1 bands hbands
  refine ⟨θ, hθ, 1 / 100000, by norm_num, fun ℓ hℓ hℓ' Nmax => ?_⟩
  obtain ⟨θ', hθ', νL, HL⟩ := hLg ν1 bands hbands ℓ hℓ
  refine ⟨C, hC, max (max νb νL) 100, fun ν hν N hN s hs l n hl1 hl2 hn1 hn2 v hv ω => ?_⟩
  have hνb : νb ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hν
  have hνL : νL ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hν
  have hν100 : 100 ≤ ν := le_trans (le_max_right _ _) hν
  set ct : Ctx := ⟨b, P, pr, ν, bands ν⟩ with hct
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have hlexp : 1 ≤ ct.lexp ℓ := by
    by_contra h0
    have h0' : ct.lexp ℓ = 0 := by omega
    have hL := HL ν hνL
    have hL1 : (ct.L ℓ : ℝ) = 1 := by
      show ((b ^ ct.lexp ℓ : ℕ) : ℝ) = 1
      rw [h0']; simp
    have hX : (1 : ℝ) < (b : ℝ) ^ ν := one_lt_pow₀ hb1 (by omega)
    have := Real.one_lt_rpow hX hθ'
    rw [hL1] at hL
    linarith
  have hE0 : 0 ≤ C * ct.Xr ^ (-θ) := by
    have : (0 : ℝ) ≤ ct.Xr := by show (0 : ℝ) ≤ (b : ℝ) ^ ν; positivity
    positivity
  obtain ⟨e1, e2, e3⟩ := claim_eq9_easy_ct ct hb hη' hη hχ hχ1 ℓ hℓ hℓ'.le hlexp hν100 s hs
    l n hl1 hl2 hn1 hn2 v hv ω _ hE0 (fun k w hk hw hkw => HB ν hνb k w hk hw hkw)
  exact max_le (max_le e1 e2) e3

/-! #### Undoing path shifts (generic) -/

theorem claim_eq9_shift1 (f : ℤ → ℝ) (hf0 : ∀ z, 0 ≤ f z) (hf1 : ∀ z, f z ≤ 1) (R : ℕ) (D : ℤ) :
    ∑ a ∈ Finset.range R, f ((a : ℤ) + D) ≤ ∑ a ∈ Finset.range R, f (a : ℤ) + |(D : ℝ)| := by
  classical
  have hinj : Set.InjOn (fun a : ℕ => (a : ℤ) + D) ((Finset.range R : Finset ℕ) : Set ℕ) := by
    intro x _ y _ h; simpa using h
  have hinj2 : Set.InjOn (fun a : ℕ => (a : ℤ)) ((Finset.range R : Finset ℕ) : Set ℕ) := by
    intro x _ y _ h; simpa using h
  have himg1 : (Finset.range R).image (fun a : ℕ => (a : ℤ) + D) = Finset.Ico D (D + R) := by
    ext z; simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Ico]
    constructor
    · rintro ⟨a, ha, rfl⟩; omega
    · intro h; exact ⟨(z - D).toNat, by omega, by omega⟩
  have himg2 : (Finset.range R).image (fun a : ℕ => (a : ℤ)) = Finset.Ico 0 (R : ℤ) := by
    ext z; simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Ico]
    constructor
    · rintro ⟨a, ha, rfl⟩; omega
    · intro h; exact ⟨z.toNat, by omega, by omega⟩
  rw [← Finset.sum_image (f := f) hinj, ← Finset.sum_image (f := f) hinj2, himg1, himg2]
  set A := Finset.Ico D (D + R)
  set B := Finset.Ico (0 : ℤ) R
  have hsplit : ∑ z ∈ A, f z = ∑ z ∈ A.filter (· ∈ B), f z + ∑ z ∈ A.filter (· ∉ B), f z :=
    (Finset.sum_filter_add_sum_filter_not A (· ∈ B) f).symm
  have h1 : ∑ z ∈ A.filter (· ∈ B), f z ≤ ∑ z ∈ B, f z :=
    Finset.sum_le_sum_of_subset_of_nonneg (fun z hz => (Finset.mem_filter.1 hz).2)
      (fun z _ _ => hf0 z)
  have h2 : ∑ z ∈ A.filter (· ∉ B), f z ≤ ((A.filter (· ∉ B)).card : ℝ) := by
    calc ∑ z ∈ A.filter (· ∉ B), f z ≤ ∑ _z ∈ A.filter (· ∉ B), (1 : ℝ) :=
          Finset.sum_le_sum fun z _ => hf1 z
      _ = _ := by simp
  have h3 : (A.filter (· ∉ B)).card ≤ (Finset.Ico D 0 ∪ Finset.Ico (R : ℤ) (D + R)).card := by
    refine Finset.card_le_card fun z hz => ?_
    simp only [Finset.mem_filter, A, B, Finset.mem_Ico, not_and, not_lt] at hz
    simp only [Finset.mem_union, Finset.mem_Ico]
    omega
  have h4 : (Finset.Ico D 0 ∪ Finset.Ico (R : ℤ) (D + R)).card ≤ D.natAbs := by
    have e1 : (Finset.Ico D 0).card = (0 - D).toNat := Int.card_Ico _ _
    have e2 : (Finset.Ico (R : ℤ) (D + R)).card = (D + R - R).toNat := Int.card_Ico _ _
    have := Finset.card_union_le (Finset.Ico D 0) (Finset.Ico (R : ℤ) (D + R))
    omega
  have h5 : (((A.filter (· ∉ B)).card : ℕ) : ℝ) ≤ |(D : ℝ)| := by
    have : (A.filter (· ∉ B)).card ≤ D.natAbs := h3.trans h4
    have h6 : ((D.natAbs : ℕ) : ℝ) = |(D : ℝ)| := by
      rw [Nat.cast_natAbs, Int.cast_abs]
    calc (((A.filter (· ∉ B)).card : ℕ) : ℝ) ≤ ((D.natAbs : ℕ) : ℝ) := by exact_mod_cast this
      _ = _ := h6
  linarith

theorem claim_eq9_vshift {H : ℕ} (S : Fin H → Finset ℕ) (k : Fin H) (Rk : ℕ)
    (hS : S k = Finset.range Rk) (g : (Fin H → ℕ) → ℝ) (hg0 : ∀ u, 0 ≤ g u)
    (hg : ∀ u a, g (Function.update u k a) = g u) (Ψ : (Fin H → ℤ) → ℝ)
    (hΨ0 : ∀ v, 0 ≤ Ψ v) (hΨ1 : ∀ v, Ψ v ≤ 1) (D : ℤ) :
    ∑ u ∈ Fintype.piFinset S, g u * Ψ (fun h => (u h : ℤ) + if h = k then D else 0) ≤
      ∑ u ∈ Fintype.piFinset S, g u * Ψ (fun h => (u h : ℤ)) +
        |(D : ℝ)| * ∑ u ∈ Fintype.piFinset (Function.update S k {0}), g u := by
  classical
  rw [claim_law_mass_decomp S k, claim_law_mass_decomp S k, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun u _ => ?_
  set f : ℤ → ℝ := fun z => Ψ (fun h => if h = k then z else (u h : ℤ)) with hf
  have e1 : ∀ a : ℕ, Ψ (fun h => ((Function.update u k a h : ℕ) : ℤ) + if h = k then D else 0)
      = f ((a : ℤ) + D) := by
    intro a; simp only [hf]; congr 1; funext h
    by_cases hh : h = k
    · subst hh; simp
    · simp [Function.update_of_ne hh, hh]
  have e2 : ∀ a : ℕ, Ψ (fun h => ((Function.update u k a h : ℕ) : ℤ)) = f (a : ℤ) := by
    intro a; simp only [hf]; congr 1; funext h
    by_cases hh : h = k
    · subst hh; simp
    · simp [Function.update_of_ne hh, hh]
  simp only [hg, e1, e2, hS, ← Finset.mul_sum]
  have := claim_eq9_shift1 f (fun z => hΨ0 _) (fun z => hΨ1 _) Rk D
  have hg0' := hg0 u
  nlinarith

/-- the draw box with the coordinates outside `T` set to zero. -/
def claim_eq9_box {N : ℕ} (Gs : Fin N → ℕ) (T : Finset (Fin N)) : Finset (Fin N → ℕ) :=
  Fintype.piFinset fun k => if k ∈ T then Finset.range (Gs k) else {0}

theorem claim_eq9_key {N : ℕ} (Gs : Fin N → ℕ) (r : Fin N → ℕ)
    (F : Fin N → (Fin N → ℕ) → (Fin N → ℕ) → ℝ)
    (hF0 : ∀ i t t', 0 ≤ F i t t')
    (hdep : ∀ i t t' t2 t2', (∀ j, (r j < r i ∨ j = i) → t j = t2 j ∧ t' j = t2' j) →
      F i t t' = F i t2 t2')
    (hnorm : ∀ i t t', ∑ a ∈ Finset.range (Gs i), ∑ b ∈ Finset.range (Gs i),
      F i (Function.update t i a) (Function.update t' i b) ≤ 1) (T : Finset (Fin N)) :
    ∑ t ∈ claim_eq9_box Gs T, ∑ t' ∈ claim_eq9_box Gs T, ∏ j ∈ T, F j t t' ≤ 1 := by
  classical
  unfold claim_eq9_box
  induction T using Finset.induction_on_max_value r with
  | empty => simp
  | insert i T hi hmax ih =>
    set S' : Fin N → Finset ℕ := fun k => if k ∈ insert i T then Finset.range (Gs k) else {0}
      with hS'
    have hupd : Function.update S' i {0} = fun k => if k ∈ T then Finset.range (Gs k) else {0} := by
      funext k
      by_cases hk : k = i
      · subst hk; simp [hi]
      · simp [Function.update_of_ne hk, hS', hk]
    have hSi : S' i = Finset.range (Gs i) := by simp [hS']
    rw [claim_law_mass_decomp S' i, hupd]
    set B := Fintype.piFinset (fun k => if k ∈ T then Finset.range (Gs k) else {0}) with hB
    calc ∑ t ∈ B, ∑ a ∈ S' i, ∑ t' ∈ Fintype.piFinset S',
          ∏ j ∈ insert i T, F j (Function.update t i a) t'
        = ∑ t ∈ B, ∑ t' ∈ B, ∑ a ∈ Finset.range (Gs i), ∑ b ∈ Finset.range (Gs i),
            ∏ j ∈ insert i T, F j (Function.update t i a) (Function.update t' i b) := by
          refine Finset.sum_congr rfl fun t ht => ?_
          rw [hSi]
          have : ∀ a ∈ Finset.range (Gs i), ∑ t' ∈ Fintype.piFinset S',
              ∏ j ∈ insert i T, F j (Function.update t i a) t' =
              ∑ t' ∈ B, ∑ b ∈ Finset.range (Gs i),
                ∏ j ∈ insert i T, F j (Function.update t i a) (Function.update t' i b) := by
            intro a _
            rw [claim_law_mass_decomp S' i, hupd, hSi]
          rw [Finset.sum_congr rfl this, Finset.sum_comm]
      _ ≤ ∑ t ∈ B, ∑ t' ∈ B, ∏ j ∈ T, F j t t' := by
          refine Finset.sum_le_sum fun t ht => Finset.sum_le_sum fun t' ht' => ?_
          have hP : ∀ a b, ∏ j ∈ T, F j (Function.update t i a) (Function.update t' i b)
              = ∏ j ∈ T, F j t t' := by
            intro a b
            refine Finset.prod_congr rfl fun j hj => hdep j _ _ _ _ fun k hk => ?_
            have hji : j ≠ i := fun h => hi (h ▸ hj)
            have hki : k ≠ i := by
              rcases hk with hk | hk
              · have := hmax j hj
                intro h; subst h; omega
              · exact hk ▸ hji
            simp [Function.update_of_ne hki]
          have hP0 : 0 ≤ ∏ j ∈ T, F j t t' := Finset.prod_nonneg fun j _ => hF0 _ _ _
          calc ∑ a ∈ Finset.range (Gs i), ∑ b ∈ Finset.range (Gs i), ∏ j ∈ insert i T,
                F j (Function.update t i a) (Function.update t' i b)
              = (∑ a ∈ Finset.range (Gs i), ∑ b ∈ Finset.range (Gs i),
                  F i (Function.update t i a) (Function.update t' i b)) * ∏ j ∈ T, F j t t' := by
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun a _ => ?_
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun b _ => ?_
                rw [Finset.prod_insert hi, hP]
            _ ≤ 1 * ∏ j ∈ T, F j t t' := mul_le_mul_of_nonneg_right (hnorm i t t') hP0
            _ = _ := one_mul _
      _ ≤ 1 := ih

theorem claim_eq9_pull {α β γ δ ε : Type*} (A : Finset α) (B : Finset β) (C : Finset γ)
    (D : Finset δ) (E : Finset ε) (f : α → β → γ → δ → ε → ℝ) :
    ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, ∑ d ∈ D, ∑ e ∈ E, f a b c d e =
      ∑ e ∈ E, ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, ∑ d ∈ D, f a b c d e := by
  calc _ = ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, ∑ e ∈ E, ∑ d ∈ D, f a b c d e :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
          Finset.sum_congr rfl fun c _ => Finset.sum_comm
    _ = ∑ a ∈ A, ∑ b ∈ B, ∑ e ∈ E, ∑ c ∈ C, ∑ d ∈ D, f a b c d e :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_comm
    _ = ∑ a ∈ A, ∑ e ∈ E, ∑ b ∈ B, ∑ c ∈ C, ∑ d ∈ D, f a b c d e :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

/-- generic undo of path shifts (induction over the steps, highest band first). -/
theorem claim_eq9_undo_abs {H N : ℕ} (β : Fin N → Fin H) (R : Fin H → ℕ) (Gs : Fin N → ℕ)
    (F : Fin N → (Fin H → ℕ) → (Fin N → ℕ) → (Fin N → ℕ) → ℝ)
    (hF0 : ∀ i u t t', 0 ≤ F i u t t')
    (hdepU : ∀ j u h a t t', β j ≤ h → F j (Function.update u h a) t t' = F j u t t')
    (hdepT : ∀ i u t t' t2 t2', (∀ j, ((β j : ℕ) < β i ∨ j = i) → t j = t2 j ∧ t' j = t2' j) →
      F i u t t' = F i u t2 t2')
    (hnorm : ∀ i u t t', ∑ a ∈ Finset.range (Gs i), ∑ b ∈ Finset.range (Gs i),
      F i u (Function.update t i a) (Function.update t' i b) ≤ 1)
    (D : Fin N → ℕ → ℕ → ℤ) (hD : ∀ i a b, a < Gs i → b < Gs i → |(D i a b : ℝ)| ≤ Gs i)
    (ψ : (Fin H → ℤ) → ℝ) (hψ0 : ∀ v, 0 ≤ ψ v) (hψ1 : ∀ v, ψ v ≤ 1) (T : Finset (Fin N)) :
    ∑ u ∈ Fintype.piFinset (fun h => Finset.range (R h)), (∏ h, ((R h : ℝ))⁻¹) *
      ∑ t ∈ claim_eq9_box Gs T, ∑ t' ∈ claim_eq9_box Gs T, (∏ j ∈ T, F j u t t') *
        ψ (fun h => (u h : ℤ) + ∑ i ∈ T, if β i = h then D i (t i) (t' i) else 0)
    ≤ ∑ u ∈ Fintype.piFinset (fun h => Finset.range (R h)), (∏ h, ((R h : ℝ))⁻¹) *
        ψ (fun h => (u h : ℤ)) + ∑ i ∈ T, (Gs i : ℝ) / R (β i) := by
  classical
  set U := Fintype.piFinset (fun h => Finset.range (R h)) with hU
  set w : ℝ := ∏ h, ((R h : ℝ))⁻¹ with hw
  have hw0 : 0 ≤ w := Finset.prod_nonneg fun _ _ => inv_nonneg.2 (Nat.cast_nonneg _)
  induction T using Finset.induction_on_max_value (fun i => (β i : ℕ)) with
  | empty =>
    have hb : claim_eq9_box Gs (∅ : Finset (Fin N)) = {fun _ => 0} := by
      unfold claim_eq9_box
      ext t
      simp only [Finset.notMem_empty, if_false, Fintype.mem_piFinset, Finset.mem_singleton]
      exact ⟨fun h => funext h, fun h k => by rw [h]⟩
    simp [hb]
  | insert i T hi hmax ih =>
    set S' : Fin N → Finset ℕ := fun k => if k ∈ insert i T then Finset.range (Gs k) else {0}
      with hS'
    have hupd : Function.update S' i {0} = fun k => if k ∈ T then Finset.range (Gs k) else {0} := by
      funext k
      by_cases hk : k = i
      · subst hk; simp [hi]
      · simp [Function.update_of_ne hk, hS', hk]
    have hSi : S' i = Finset.range (Gs i) := by simp [hS']
    have hboxI : claim_eq9_box Gs (insert i T) = Fintype.piFinset S' := rfl
    have hboxT : claim_eq9_box Gs T =
        Fintype.piFinset (fun k => if k ∈ T then Finset.range (Gs k) else {0}) := rfl
    set bT := claim_eq9_box Gs T with hbT
    set Gi := Finset.range (Gs i) with hGi
    -- notation
    set Pt : (Fin H → ℕ) → (Fin N → ℕ) → (Fin N → ℕ) → ℝ :=
      fun u t t' => ∏ j ∈ T, F j u t t' with hPt
    set sh : (Fin N → ℕ) → (Fin N → ℕ) → Fin H → ℤ :=
      fun t t' h => ∑ j ∈ T, if β j = h then D j (t j) (t' j) else 0 with hsh
    set Ψ : (Fin N → ℕ) → (Fin N → ℕ) → (Fin H → ℤ) → ℝ :=
      fun t t' v => ψ (fun h => v h + sh t t' h) with hΨ
    set g : (Fin N → ℕ) → (Fin N → ℕ) → ℕ → ℕ → (Fin H → ℕ) → ℝ :=
      fun t t' a b u => w * (F i u (Function.update t i a) (Function.update t' i b) * Pt u t t')
      with hg
    have hPt0 : ∀ u t t', 0 ≤ Pt u t t' := fun u t t' => Finset.prod_nonneg fun j _ => hF0 _ _ _ _
    have hg0 : ∀ t t' a b u, 0 ≤ g t t' a b u := fun t t' a b u =>
      mul_nonneg hw0 (mul_nonneg (hF0 _ _ _ _) (hPt0 _ _ _))
    -- summand rewriting
    have hPtupd : ∀ u t t' a b, Pt u (Function.update t i a) (Function.update t' i b) = Pt u t t' := by
      intro u t t' a b
      refine Finset.prod_congr rfl fun j hj => hdepT j _ _ _ _ _ fun k hk => ?_
      have hji : j ≠ i := fun h => hi (h ▸ hj)
      have hki : k ≠ i := by
        rcases hk with hk | hk
        · have := hmax j hj
          intro h; subst h; omega
        · exact hk ▸ hji
      simp [Function.update_of_ne hki]
    have hsum : ∀ u t t' a b,
        (∏ j ∈ insert i T, F j u (Function.update t i a) (Function.update t' i b)) *
          ψ (fun h => ((u h : ℕ) : ℤ) + ∑ j ∈ insert i T, if β j = h then
            D j (Function.update t i a j) (Function.update t' i b j) else 0)
        = F i u (Function.update t i a) (Function.update t' i b) * Pt u t t' *
          Ψ t t' (fun h => (u h : ℤ) + if h = β i then D i a b else 0) := by
      intro u t t' a b
      rw [Finset.prod_insert hi, show (∏ j ∈ T, F j u (Function.update t i a)
        (Function.update t' i b)) = Pt u t t' from hPtupd u t t' a b]
      congr 1
      simp only [hΨ, hsh]
      congr 1
      funext h
      rw [Finset.sum_insert hi]
      simp only [Function.update_self]
      have : ∑ j ∈ T, (if β j = h then D j (Function.update t i a j) (Function.update t' i b j)
          else 0) = ∑ j ∈ T, (if β j = h then D j (t j) (t' j) else 0) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hji : j ≠ i := fun h => hi (h ▸ hj)
        simp [Function.update_of_ne hji]
      rw [this]
      by_cases hh : h = β i
      · subst hh; simp; ring
      · have : ¬ β i = h := fun e => hh e.symm
        simp [hh, this]
    -- E1: decomposition
    have E1 : ∑ u ∈ U, w * ∑ t ∈ claim_eq9_box Gs (insert i T), ∑ t' ∈ claim_eq9_box Gs (insert i T),
        (∏ j ∈ insert i T, F j u t t') *
          ψ (fun h => (u h : ℤ) + ∑ j ∈ insert i T, if β j = h then D j (t j) (t' j) else 0)
        = ∑ u ∈ U, ∑ t ∈ bT, ∑ a ∈ Gi, ∑ t' ∈ bT, ∑ b ∈ Gi,
            g t t' a b u * Ψ t t' (fun h => (u h : ℤ) + if h = β i then D i a b else 0) := by
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [hboxI, claim_law_mass_decomp S' i, hupd, hSi, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [claim_law_mass_decomp S' i, hupd, hSi, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t' _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [hsum]
      simp only [hg]
      ring
    -- E3: shift in coordinate β i
    have E3 : ∀ t t' a b, a ∈ Gi → b ∈ Gi →
        ∑ u ∈ U, g t t' a b u * Ψ t t' (fun h => (u h : ℤ) + if h = β i then D i a b else 0)
        ≤ ∑ u ∈ U, g t t' a b u * Ψ t t' (fun h => (u h : ℤ)) +
          (Gs i : ℝ) * ∑ u ∈ Fintype.piFinset (Function.update (fun h => Finset.range (R h)) (β i) {0}),
            g t t' a b u := by
      intro t t' a b ha hb
      have hv := claim_eq9_vshift (fun h => Finset.range (R h)) (β i) (R (β i)) rfl (g t t' a b)
        (hg0 t t' a b) (fun u c => by
          simp only [hg, hPt]
          rw [hdepU i u (β i) c _ _ le_rfl]
          congr 2
          exact Finset.prod_congr rfl fun j hj => hdepU j u (β i) c _ _ (by
            have := hmax j hj; exact_mod_cast this))
        (Ψ t t') (fun v => hψ0 _) (fun v => hψ1 _) (D i a b)
      have hDa := hD i a b (Finset.mem_range.1 ha) (Finset.mem_range.1 hb)
      have hS0 : 0 ≤ ∑ u ∈ Fintype.piFinset (Function.update (fun h => Finset.range (R h)) (β i) {0}),
          g t t' a b u := Finset.sum_nonneg fun u _ => hg0 _ _ _ _ _
      refine hv.trans ?_
      gcongr
    -- bound on the boundary box
    have hU' : ∑ u ∈ Fintype.piFinset (Function.update (fun h => Finset.range (R h)) (β i) {0}), w
        ≤ ((R (β i) : ℝ))⁻¹ := by
      rw [Finset.sum_const, nsmul_eq_mul, Fintype.card_piFinset, hw]
      push_cast
      rw [← Finset.prod_mul_distrib]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (β i))]
      simp only [Function.update_self, Finset.card_singleton, Nat.cast_one, one_mul]
      have : ∏ x ∈ Finset.univ.erase (β i),
          ((Function.update (fun h => Finset.range (R h)) (β i) {0} x).card : ℝ) * ((R x : ℝ))⁻¹ ≤ 1 := by
        refine Finset.prod_le_one₀ (fun x _ => by positivity) fun x hx => ?_
        have hx' : x ≠ β i := Finset.ne_of_mem_erase hx
        rw [Function.update_of_ne hx', Finset.card_range]
        by_cases h0 : (R x : ℝ) = 0
        · simp [h0]
        · rw [mul_inv_cancel₀ h0]
      calc ((R (β i) : ℝ))⁻¹ * _ ≤ ((R (β i) : ℝ))⁻¹ * 1 :=
            mul_le_mul_of_nonneg_left this (by positivity)
        _ = _ := mul_one _
    -- assemble
    have hdraw : ∀ u, ∑ t ∈ bT, ∑ t' ∈ bT, Pt u t t' ≤ 1 := fun u =>
      claim_eq9_key Gs (fun i => (β i : ℕ)) (fun j t t' => F j u t t') (fun j t t' => hF0 _ _ _ _)
        (fun j t t' t2 t2' h => hdepT j u t t' t2 t2' h) (fun j t t' => hnorm j u t t') T
    rw [E1, (claim_eq9_pull bT Gi bT Gi U (fun t a t' b u => g t t' a b u *
      Ψ t t' (fun h => (u h : ℤ) + if h = β i then D i a b else 0))).symm]
    calc ∑ t ∈ bT, ∑ a ∈ Gi, ∑ t' ∈ bT, ∑ b ∈ Gi, ∑ u ∈ U,
          g t t' a b u * Ψ t t' (fun h => (u h : ℤ) + if h = β i then D i a b else 0)
        ≤ ∑ t ∈ bT, ∑ a ∈ Gi, ∑ t' ∈ bT, ∑ b ∈ Gi,
            (∑ u ∈ U, g t t' a b u * Ψ t t' (fun h => (u h : ℤ)) +
              (Gs i : ℝ) * ∑ u ∈ Fintype.piFinset
                (Function.update (fun h => Finset.range (R h)) (β i) {0}), g t t' a b u) :=
          Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun a ha =>
            Finset.sum_le_sum fun t' _ => Finset.sum_le_sum fun b hb => E3 t t' a b ha hb
      _ = (∑ t ∈ bT, ∑ a ∈ Gi, ∑ t' ∈ bT, ∑ b ∈ Gi, ∑ u ∈ U,
              g t t' a b u * Ψ t t' (fun h => (u h : ℤ))) +
          (Gs i : ℝ) * ∑ t ∈ bT, ∑ a ∈ Gi, ∑ t' ∈ bT, ∑ b ∈ Gi, ∑ u ∈ Fintype.piFinset
                (Function.update (fun h => Finset.range (R h)) (β i) {0}), g t t' a b u := by
          simp only [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ (∑ u ∈ U, w * ∑ t ∈ bT, ∑ t' ∈ bT, Pt u t t' * ψ (fun h => (u h : ℤ) + sh t t' h)) +
          (Gs i : ℝ) * ((R (β i) : ℝ))⁻¹ := by
          refine add_le_add ?_ (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
          · rw [claim_eq9_pull bT Gi bT Gi U (fun t a t' b u => g t t' a b u *
              Ψ t t' (fun h => (u h : ℤ)))]
            refine Finset.sum_le_sum fun u _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun t _ => ?_
            rw [Finset.sum_comm, Finset.mul_sum]
            refine Finset.sum_le_sum fun t' _ => ?_
            have hfac : ∑ a ∈ Gi, ∑ b ∈ Gi, g t t' a b u * Ψ t t' (fun h => (u h : ℤ)) =
                (∑ a ∈ Gi, ∑ b ∈ Gi, F i u (Function.update t i a) (Function.update t' i b)) *
                  (w * (Pt u t t' * ψ (fun h => (u h : ℤ) + sh t t' h))) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun b _ => ?_
              simp only [hg, hΨ]
              ring
            rw [hfac]
            have h0 : 0 ≤ w * (Pt u t t' * ψ (fun h => (u h : ℤ) + sh t t' h)) :=
              mul_nonneg hw0 (mul_nonneg (hPt0 _ _ _) (hψ0 _))
            calc _ ≤ 1 * (w * (Pt u t t' * ψ (fun h => (u h : ℤ) + sh t t' h))) :=
                  mul_le_mul_of_nonneg_right (hnorm i u t t') h0
              _ = _ := one_mul _
          · rw [claim_eq9_pull bT Gi bT Gi
              (Fintype.piFinset (Function.update (fun h => Finset.range (R h)) (β i) {0}))
              (fun t a t' b u => g t t' a b u)]
            calc ∑ u ∈ Fintype.piFinset (Function.update (fun h => Finset.range (R h)) (β i) {0}),
                  ∑ t ∈ bT, ∑ a ∈ Gi, ∑ t' ∈ bT, ∑ b ∈ Gi, g t t' a b u
                ≤ ∑ u ∈ Fintype.piFinset (Function.update (fun h => Finset.range (R h)) (β i) {0}),
                    w := by
                  refine Finset.sum_le_sum fun u _ => ?_
                  have e : ∑ t ∈ bT, ∑ a ∈ Gi, ∑ t' ∈ bT, ∑ b ∈ Gi, g t t' a b u =
                      w * ∑ t ∈ bT, ∑ t' ∈ bT, Pt u t t' *
                        ∑ a ∈ Gi, ∑ b ∈ Gi, F i u (Function.update t i a) (Function.update t' i b) := by
                    rw [Finset.mul_sum]
                    refine Finset.sum_congr rfl fun t _ => ?_
                    rw [Finset.sum_comm, Finset.mul_sum]
                    refine Finset.sum_congr rfl fun t' _ => ?_
                    rw [Finset.mul_sum, Finset.mul_sum]
                    refine Finset.sum_congr rfl fun a _ => ?_
                    rw [Finset.mul_sum, Finset.mul_sum]
                    refine Finset.sum_congr rfl fun b _ => ?_
                    simp only [hg]; ring
                  rw [e]
                  calc w * ∑ t ∈ bT, ∑ t' ∈ bT, Pt u t t' *
                        ∑ a ∈ Gi, ∑ b ∈ Gi, F i u (Function.update t i a) (Function.update t' i b)
                      ≤ w * ∑ t ∈ bT, ∑ t' ∈ bT, Pt u t t' := by
                        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ =>
                          Finset.sum_le_sum fun t' _ => ?_) hw0
                        calc _ ≤ Pt u t t' * 1 :=
                              mul_le_mul_of_nonneg_left (hnorm i u t t') (hPt0 _ _ _)
                          _ = _ := mul_one _
                    _ ≤ w * 1 := mul_le_mul_of_nonneg_left (hdraw u) hw0
                    _ = w := mul_one w
              _ ≤ _ := hU'
      _ ≤ _ := by
          rw [Finset.sum_insert hi]
          have := ih
          have e : (Gs i : ℝ) * ((R (β i) : ℝ))⁻¹ = (Gs i : ℝ) / R (β i) := by ring
          rw [e]
          linarith

/-- INT §6 last ¶ / §7 ¶3 ("undo all path shifts in reverse order as for the guards"):
for an event depending only on the terminal corner `z_ω`, process the steps from the highest
band down; the draws of a band do not depend on its own uniform coordinate `u_h`, so
`u_h ↦ u_h + Δ` costs at most `G_h/R_h` per step in normalized boundary mass, and draws no
longer used integrate out (laws normalized). Proved from `claim_eq9_undo_abs`. -/
theorem claim_eq9_undo (ct : Ctx) {N : ℕ} (s : Sched ct.H N) (hs : ct.SchedOK s)
    (ω : Fin N → Bool) (E : ℤ → Prop) :
    claim_eq9_smass ct s (fun x M u t t' => E (ct.zc s x M u t t' ω)) ≤
      (∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ ct.Mset, ∑ u ∈ ct.ubox,
        if E ((x : ℤ) + ∑ h : Fin ct.H, ct.q h M * (u h : ℤ)) then 0
        else ct.jw x M * ∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹) +
      (∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ ct.Mset, ct.jw x M) *
        ∑ i : Fin N, (ct.G (s.band i) : ℝ) / ct.R (s.band i) := by
  classical
  unfold claim_eq9_smass
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun M _ => ?_
  set w : ℝ := ∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹ with hw
  set F : Fin N → (Fin ct.H → ℕ) → (Fin N → ℕ) → (Fin N → ℕ) → ℝ := fun i u t t' =>
    ct.dlaw (s.band i) M (s.hi i) (ct.cornerPos s x M u t t' i) (t i) *
      ct.dlaw (s.band i) M (s.hi i) (ct.cornerPos s x M u t t' i) (t' i) with hF
  set D : Fin N → ℕ → ℕ → ℤ := fun i a b => if ω i then (a : ℤ) - b else 0 with hD
  set ψ : (Fin ct.H → ℤ) → ℝ := fun v =>
    if E ((x : ℤ) + ∑ h : Fin ct.H, ct.q h M * v h) then 0 else 1 with hψ
  set Gs : Fin N → ℕ := fun i => ct.G (s.band i) with hGs
  have hdl0 : ∀ (hb : Fin ct.H) (M p : ℕ) (c : ℤ) (t : ℕ), 0 ≤ ct.dlaw hb M p c t :=
    fun hb M p c t => ct.dlaw_nonneg hb M p c t
  have hdw0 : ∀ (hb : Fin ct.H) (M p : ℕ) (c : ℤ) (t : ℕ), 0 ≤ ct.dwt hb M p c t :=
    fun hb M p c t => Finset.prod_nonneg fun _ _ => le_max_left _ _
  have hdl1 : ∀ (hb : Fin ct.H) (M p : ℕ) (c : ℤ),
      ∑ t ∈ Finset.range (ct.G hb), ct.dlaw hb M p c t ≤ 1 := by
    intro hb M p c
    unfold Ctx.dlaw
    rw [← Finset.sum_div]
    exact div_le_one_of_le₀ le_rfl (Finset.sum_nonneg fun _ _ => hdw0 _ _ _ _ _)
  have habs := claim_eq9_undo_abs s.band (fun h : Fin ct.H => ct.R h) Gs F
    (fun i u t t' => mul_nonneg (hdl0 _ _ _ _ _) (hdl0 _ _ _ _ _))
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
      exact mul_le_one₀ (hdl1 _ _ _ _) (Finset.sum_nonneg fun _ _ => hdl0 _ _ _ _ _) (hdl1 _ _ _ _))
    D
    (by
      intro i a b ha hb
      simp only [hD]
      split_ifs
      · push_cast
        rw [abs_le]
        have : (a : ℝ) < Gs i := by exact_mod_cast ha
        have : (b : ℝ) < Gs i := by exact_mod_cast hb
        constructor <;> nlinarith [(Nat.cast_nonneg a : (0 : ℝ) ≤ a), (Nat.cast_nonneg b : (0 : ℝ) ≤ b)]
      · simp)
    ψ (fun v => by simp only [hψ]; split_ifs <;> norm_num)
    (fun v => by simp only [hψ]; split_ifs <;> norm_num) Finset.univ
  have hbox : claim_eq9_box Gs Finset.univ = ct.tbox s := by
    unfold claim_eq9_box Ctx.tbox
    simp [hGs]
  rw [hbox] at habs
  have hzc : ∀ u t t', ct.zc s x M u t t' ω = (x : ℤ) + ∑ h : Fin ct.H, ct.q h M *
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
  have hjw0 : 0 ≤ ct.jw x M := ct.jw_nonneg _ _
  have e1 : ∑ u ∈ ct.ubox, ∑ t ∈ ct.tbox s, ∑ t' ∈ ct.tbox s,
      (if E (ct.zc s x M u t t' ω) then 0 else ct.lawW s x M u t t') =
      ct.jw x M * ∑ u ∈ Fintype.piFinset (fun h : Fin ct.H => Finset.range (ct.R h)), w *
        ∑ t ∈ ct.tbox s, ∑ t' ∈ ct.tbox s, (∏ j ∈ Finset.univ, F j u t t') *
          ψ (fun h => (u h : ℤ) + ∑ i ∈ Finset.univ, if s.band i = h then D i (t i) (t' i) else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t' _ => ?_
    rw [hzc]
    simp only [hψ, Ctx.lawW, hF, hw]
    split_ifs <;> ring
  have e2 : ∑ u ∈ ct.ubox, (if E ((x : ℤ) + ∑ h : Fin ct.H, ct.q h M * (u h : ℤ)) then 0
      else ct.jw x M * w) =
      ct.jw x M * ∑ u ∈ Fintype.piFinset (fun h : Fin ct.H => Finset.range (ct.R h)), w * ψ (fun h => (u h : ℤ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [hψ]
    split_ifs <;> ring
  rw [e1, e2, ← mul_add]
  exact mul_le_mul_of_nonneg_left habs hjw0


/-- INT §7 ¶3, single corners `ω ≠ 0`: from `claim_eq9_undo` and the base estimate. -/
theorem claim_eq9_single_path (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : 3 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) :
    Regime b P (fun pr => ForBands b P pr (fun cts => claim_eq9_Bnd cts claim_eq9_F1p)) := by
  refine regime_mono b P (regime_and (claim_eq9_basic2 b P)
    (regime_and (claim_eq9_base b hb P hd hlead)
      (regime_and (claim_mass b hb P hd hlead) (claim_L_growth b hb P hd)))) ?_
  rintro pr ⟨⟨hη, hη', hχ, hχ1⟩, hbase, hms, hLg⟩ ν1 bands hbands
  obtain ⟨θb, hθb, Cb, hCb, νb, HB⟩ := hbase ν1 bands hbands
  obtain ⟨cm, hcm, Cm, hCm, νm, Hm⟩ := hms ν1 bands hbands
  obtain ⟨θY, hθY, νY, HY⟩ := hLg ν1 bands hbands 1 one_pos
  obtain ⟨n2, H2⟩ := claim_eq9_tend b hb θY hθY 2
  refine ⟨min θb (θY / 2), lt_min hθb (by positivity), 1 / 100000, by norm_num,
    fun ℓ hℓ hℓ' Nmax => ?_⟩
  obtain ⟨θ', hθ', νL, HL⟩ := hLg ν1 bands hbands ℓ hℓ
  refine ⟨Cb + (1 + Cm) * (Nmax * 2), by positivity,
    max (max (max νb νm) (max νY νL)) (max n2 100),
    fun ν hν N hN s hs l n hl1 hl2 hn1 hn2 v hv ω => ?_⟩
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
  set ct : Ctx := ⟨b, P, pr, ν, bands ν⟩ with hct
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  set X : ℝ := (b : ℝ) ^ ν with hXdef
  have hX1' : (1 : ℝ) < X := one_lt_pow₀ hb1 (by omega)
  have hX1 : (1 : ℝ) ≤ X := hX1'.le
  have hX0 : (0 : ℝ) < X := by linarith
  have hlexp : 1 ≤ ct.lexp ℓ := by
    by_contra h0
    have h0' : ct.lexp ℓ = 0 := by omega
    have hL := HL ν hνL
    have hL1 : (ct.L ℓ : ℝ) = 1 := by
      show ((b ^ ct.lexp ℓ : ℕ) : ℝ) = 1
      rw [h0']; simp
    have := Real.one_lt_rpow hX1' hθ'
    rw [hL1] at hL
    linarith
  obtain ⟨hv0B, hBA, -, h4⟩ := claim_eq9_num ct hb hη' hη hχ hχ1 ℓ hℓ hℓ'.le hlexp hν100
  obtain ⟨hv0v, hvA⟩ := claim_eq9_mem_endpts ct ℓ (hv0B.trans hBA) v hv
  have hpow : ∀ e, min θb (θY / 2) ≤ e → X ^ (-e) ≤ X ^ (-min θb (θY / 2)) :=
    fun e he => Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have hRHS0 : 0 ≤ (Cb + (1 + Cm) * (Nmax * 2)) * X ^ (-min θb (θY / 2)) := by positivity
  by_cases hω : ω = fun _ => false
  · exact (claim_eq9_smass_true ct s _ fun _ _ _ _ _ => Or.inl hω).trans hRHS0
  set E : ℤ → Prop := fun z => claim_eq9_Yq ct ≤
    dist1 (n * (((derivative P).eval z : ℤ) : ℝ) / (b : ℝ) ^ v) with hE
  have h1 := claim_eq9_smass_anti ct s (fun x M u t t' => E (ct.zc s x M u t t' ω))
    (fun x M u t t' => (ω = fun _ => false) ∨ claim_eq9_T1 ct s x M u t t' n v ω)
    (fun x M u t t' h => Or.inr h)
  have h2 := claim_eq9_undo ct s hs ω E
  -- base term
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn1
  have hb1' : (1 : ℝ) ≤ b := hb1.le
  have h3 : claim_eq9_bmass ct n v ≤ Cb * X ^ (-θb) := by
    refine HB ν hνb n v hn0 hvA ?_
    have := (h4 n hn2).trans (pow_le_pow_right₀ hb1' hv0v)
    have : (0 : ℝ) ≤ (|n| : ℝ) * (ct.Y : ℝ) ^ (0.008 : ℝ) := by positivity
    show (|n| : ℝ) * (ct.Y : ℝ) ^ (0.008 : ℝ) ≤ (b : ℝ) ^ v
    linarith
  -- mass
  have hjw0 : ∀ (x : ℤ) M, 0 ≤ ct.jw x M := fun x M => ct.jw_nonneg x M
  have h5 : ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ ct.Mset, ct.jw x M ≤ 1 + Cm := by
    have hm1 := (Hm ν hνm).1
    have hsub : ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ ct.Mset, ct.jw x M ≤
        ∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ ct.Mset, ct.jw x M := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun x _ _ =>
        Finset.sum_nonneg fun M _ => hjw0 _ _
      intro x hx
      simp only [Finset.mem_Ico, Finset.mem_range] at hx ⊢
      omega
    have hXc : X ^ (-cm) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hX1 (by linarith)
    have := le_abs_self (∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ ct.Mset, ct.jw x M - 1)
    have : Cm * X ^ (-cm) ≤ Cm := mul_le_of_le_one_right hCm hXc
    have hm1' : |∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ ct.Mset, ct.jw x M - 1|
        ≤ Cm * X ^ (-cm) := hm1
    linarith
  -- Y ≥ X^θY and G/R
  have hY : X ^ θY ≤ (ct.Y : ℝ) := by
    have h1 := HY ν hνY
    have h2 := claim_eq9_L_le_Y ct hb
    have h3 : 1 < X ^ θY := Real.one_lt_rpow hX1' hθY
    by_contra hlt
    push_neg at hlt
    have : max 1 (ct.Y : ℝ) < X ^ θY := max_lt h3 hlt
    have : (ct.L 1 : ℝ) ≤ max 1 (ct.Y : ℝ) := h2
    linarith
  have hX2 : 2 ≤ X ^ θY := H2 ν hn2'
  have h6 : ∀ hh : Fin ct.H, (ct.G hh : ℝ) / ct.R hh ≤ 2 * X ^ (-(θY / 2)) := by
    intro hh
    have hηH : ct.η ct.H ≤ ct.η hh := by
      unfold Ctx.η
      have : ct.pr.χ ^ (2 * ct.H) ≤ ct.pr.χ ^ (2 * (hh : ℕ)) :=
        pow_le_pow_of_le_one hχ.le hχ1 (by have := hh.2; omega)
      exact mul_le_mul_of_nonneg_right this hη.le
    have hYle : (ct.Y : ℝ) ≤ X ^ ct.η ct.H := by
      show ((⌊X ^ ct.η ct.H⌋₊ : ℕ) : ℝ) ≤ X ^ ct.η ct.H
      exact Nat.floor_le (by positivity)
    have hθη : θY ≤ ct.η hh := by
      have : X ^ θY ≤ X ^ ct.η ct.H := hY.trans hYle
      have := (Real.rpow_le_rpow_left_iff hX1').1 this
      linarith
    set η := ct.η hh with hηdef
    have hXη2 : 2 ≤ X ^ η := hX2.trans (Real.rpow_le_rpow_of_exponent_le hX1 hθη)
    have hG : (ct.G hh : ℝ) ≤ X ^ (η / 2) := by
      show ((⌊X ^ (η / 2)⌋₊ : ℕ) : ℝ) ≤ X ^ (η / 2)
      exact Nat.floor_le (by positivity)
    have hR : X ^ η / 2 ≤ (ct.R hh : ℝ) := by
      show X ^ η / 2 ≤ ((⌊X ^ η⌋₊ : ℕ) : ℝ)
      have := Nat.sub_one_lt_floor (X ^ η)
      linarith
    have hRpos : (0 : ℝ) < ct.R hh := by linarith
    have hsq : X ^ (η / 2) * X ^ (η / 2) = X ^ η := by rw [← Real.rpow_add hX0]; ring_nf
    have hneg : X ^ (-(η / 2)) * X ^ (η / 2) = 1 := by rw [← Real.rpow_add hX0]; simp
    have hp : 0 < X ^ (η / 2) := by positivity
    have hmono : X ^ (-(η / 2)) ≤ X ^ (-(θY / 2)) :=
      Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
    rw [div_le_iff₀ hRpos]
    calc (ct.G hh : ℝ) ≤ X ^ (η / 2) := hG
      _ = 2 * X ^ (-(η / 2)) * (X ^ η / 2) := by
          rw [← hsq]; field_simp; nlinarith [hneg]
      _ ≤ 2 * X ^ (-(θY / 2)) * (ct.R hh : ℝ) := by gcongr
  have h7 : ∑ i : Fin N, (ct.G (s.band i) : ℝ) / ct.R (s.band i) ≤ Nmax * 2 * X ^ (-(θY / 2)) := by
    calc ∑ i : Fin N, (ct.G (s.band i) : ℝ) / ct.R (s.band i)
        ≤ ∑ _i : Fin N, 2 * X ^ (-(θY / 2)) := Finset.sum_le_sum fun i _ => h6 _
      _ = N * (2 * X ^ (-(θY / 2))) := by simp
      _ ≤ Nmax * (2 * X ^ (-(θY / 2))) := by
          gcongr
      _ = _ := by ring
  have hM0 : 0 ≤ ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ ct.Mset, ct.jw x M :=
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun M _ => hjw0 _ _
  have hS0 : 0 ≤ ∑ i : Fin N, (ct.G (s.band i) : ℝ) / ct.R (s.band i) :=
    Finset.sum_nonneg fun i _ => by positivity
  have a1 := mul_le_mul_of_nonneg_left (hpow θb (min_le_left _ _)) hCb
  have a2 := hpow (θY / 2) (min_le_right _ _)
  have h8 : (∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ ct.Mset, ct.jw x M) *
      ∑ i : Fin N, (ct.G (s.band i) : ℝ) / ct.R (s.band i) ≤
      (1 + Cm) * (Nmax * 2) * X ^ (-min θb (θY / 2)) := by
    calc _ ≤ (1 + Cm) * (Nmax * 2 * X ^ (-(θY / 2))) := mul_le_mul h5 h7 hS0 (by positivity)
      _ = (1 + Cm) * (Nmax * 2) * X ^ (-(θY / 2)) := by ring
      _ ≤ _ := by gcongr
  have hbm : claim_eq9_bmass ct n v = ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ ct.Mset,
      ∑ u ∈ ct.ubox, (if E ((x : ℤ) + ∑ h : Fin ct.H, ct.q h M * (u h : ℤ)) then 0
        else ct.jw x M * ∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹) := rfl
  show claim_eq9_F1p ct ℓ N s l n v ω ≤ _
  refine le_trans h1 (le_trans h2 ?_)
  refine le_trans (add_le_add (le_of_eq_of_le hbm.symm h3) h8) ?_
  change _ ≤ (Cb + (1 + Cm) * (Nmax * 2)) * X ^ (-min θb (θY / 2))
  nlinarith

/-! #### Mixed test with a different path: Fejér majorant (proved) + harmonics (open) -/

theorem claim_eq9_K_ge (H : ℕ) (θ : ℝ) (hθ : dist1 θ ≤ 1 / (8 * ((H : ℝ) + 1))) :
    ((H : ℝ) + 1) / 4 ≤ DigitSums.ErdosTuran.K H θ := by
  set r := round θ with hr
  set θ' := θ - r with hθ'
  have habs : |θ'| = dist1 θ := rfl
  have hK : DigitSums.ErdosTuran.K H θ = DigitSums.ErdosTuran.K H θ' := by
    have := DigitSums.ErdosTuran.K_add_int H θ' r
    rw [show θ' + (r : ℝ) = θ by rw [hθ']; ring] at this
    exact this
  rw [hK]
  have hH0 : (0 : ℝ) < (H : ℝ) + 1 := by positivity
  have hcos : ∀ j ∈ Finset.range (H + 1), (1 / 2 : ℝ) ≤
      (DigitSums.ErdosTuran.e ((j : ℝ) * θ')).re := by
    intro j hj
    have hjH : (j : ℝ) ≤ H := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    unfold DigitSums.ErdosTuran.e
    rw [mul_comm, Complex.exp_ofReal_mul_I_re]
    have hb : |2 * Real.pi * ((j : ℝ) * θ')| ≤ 1 := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi), abs_mul,
        abs_of_nonneg (Nat.cast_nonneg j), habs]
      have hpi := Real.pi_lt_four
      have h1 : (j : ℝ) * dist1 θ ≤ H * (1 / (8 * ((H : ℝ) + 1))) :=
        mul_le_mul hjH hθ (abs_nonneg _) (Nat.cast_nonneg _)
      have h2 : (H : ℝ) * (1 / (8 * ((H : ℝ) + 1))) ≤ 1 / 8 := by
        rw [mul_one_div, div_le_iff₀ (by positivity)]; linarith
      have h3 : 0 ≤ (j : ℝ) * dist1 θ := mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)
      nlinarith [Real.pi_pos]
    have := Real.one_sub_sq_div_two_le_cos (x := 2 * Real.pi * ((j : ℝ) * θ'))
    have hsq : (2 * Real.pi * ((j : ℝ) * θ')) ^ 2 ≤ 1 := by
      rw [← sq_abs]; nlinarith [abs_nonneg (2 * Real.pi * ((j : ℝ) * θ'))]
    linarith
  have hre : ((H : ℝ) + 1) / 2 ≤ ‖∑ j ∈ Finset.range (H + 1), DigitSums.ErdosTuran.e ((j : ℝ) * θ')‖ := by
    refine le_trans ?_ (Complex.re_le_norm _)
    rw [Complex.re_sum]
    calc ((H : ℝ) + 1) / 2 = ∑ _j ∈ Finset.range (H + 1), (1 / 2 : ℝ) := by
          simp; ring
      _ ≤ _ := Finset.sum_le_sum hcos
  unfold DigitSums.ErdosTuran.K
  rw [le_div_iff₀ hH0]
  have : (((H : ℝ) + 1) / 2) ^ 2 ≤
      ‖∑ j ∈ Finset.range (H + 1), DigitSums.ErdosTuran.e ((j : ℝ) * θ')‖ ^ 2 :=
    pow_le_pow_left₀ (by positivity) hre 2
  push_cast
  nlinarith

/-- weighted Fejér majorant for a short arc. -/
theorem claim_eq9_fejer {α : Type*} (S : Finset α) (w : α → ℝ) (hw : ∀ a, 0 ≤ w a) (θ : α → ℝ)
    (H : ℕ) (δ : ℝ) (hδ : δ ≤ 1 / (8 * ((H : ℝ) + 1))) (ε : ℝ) (hε0 : 0 ≤ ε)
    (hε : ∀ m : ℤ, m ≠ 0 → |m| ≤ H →
      ‖∑ a ∈ S, (w a : ℂ) * DigitSums.ErdosTuran.e (m * θ a)‖ ≤ ε) :
    ∑ a ∈ S, (if δ < dist1 (θ a) then 0 else w a) ≤ 4 * (∑ a ∈ S, w a) / ((H : ℝ) + 1) + 4 * ε := by
  have hH0 : (0 : ℝ) < (H : ℝ) + 1 := by positivity
  have hpt : ∀ a ∈ S, (if δ < dist1 (θ a) then 0 else w a) ≤
      4 / ((H : ℝ) + 1) * (w a * DigitSums.ErdosTuran.K H (θ a)) := by
    intro a _
    have hK0 := DigitSums.ErdosTuran.K_nonneg H (θ a)
    split_ifs with h
    · have := hw a; positivity
    · push_neg at h
      have := claim_eq9_K_ge H (θ a) (h.trans hδ)
      rw [div_mul_eq_mul_div, le_div_iff₀ hH0]
      nlinarith [hw a]
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [← Finset.mul_sum]
  -- the Fejér sum
  have hexp : (∑ a ∈ S, w a * DigitSums.ErdosTuran.K H (θ a) : ℝ) =
      ((1 / ((H : ℂ) + 1)) * ∑ j ∈ Finset.range (H + 1), ∑ j' ∈ Finset.range (H + 1),
        ∑ a ∈ S, (w a : ℂ) * DigitSums.ErdosTuran.e (((j : ℝ) - j') * θ a)).re := by
    have : ((∑ a ∈ S, w a * DigitSums.ErdosTuran.K H (θ a) : ℝ) : ℂ) =
        (1 / ((H : ℂ) + 1)) * ∑ j ∈ Finset.range (H + 1), ∑ j' ∈ Finset.range (H + 1),
          ∑ a ∈ S, (w a : ℂ) * DigitSums.ErdosTuran.e (((j : ℝ) - j') * θ a) := by
      push_cast
      simp only [DigitSums.ErdosTuran.K_expand]
      rw [Finset.mul_sum]
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j' _ => ?_
      refine Finset.sum_congr rfl fun a _ => ?_
      ring
    rw [← this, Complex.ofReal_re]
  have hbound : ‖∑ j ∈ Finset.range (H + 1), ∑ j' ∈ Finset.range (H + 1),
      ∑ a ∈ S, (w a : ℂ) * DigitSums.ErdosTuran.e (((j : ℝ) - j') * θ a)‖ ≤
      ((H : ℝ) + 1) * (∑ a ∈ S, w a) + ((H : ℝ) + 1) ^ 2 * ε := by
    have hterm : ∀ j ∈ Finset.range (H + 1), ∀ j' ∈ Finset.range (H + 1),
        ‖∑ a ∈ S, (w a : ℂ) * DigitSums.ErdosTuran.e (((j : ℝ) - j') * θ a)‖ ≤
        (if j = j' then ∑ a ∈ S, w a else 0) + ε := by
      intro j hj j' hj'
      by_cases hjj : j = j'
      · subst hjj
        simp only [sub_self, zero_mul, DigitSums.ErdosTuran.e_zero, mul_one, if_true]
        rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_of_nonneg
          (Finset.sum_nonneg fun a _ => hw a)]
        linarith
      · simp only [hjj, if_false, zero_add]
        have hm : ((j : ℤ) - j') ≠ 0 := by omega
        have hmH : |((j : ℤ) - j')| ≤ H := by
          simp only [Finset.mem_range] at hj hj'
          rw [abs_le]; constructor <;> omega
        have := hε _ hm hmH
        push_cast at this
        exact this
    calc _ ≤ ∑ j ∈ Finset.range (H + 1), ∑ j' ∈ Finset.range (H + 1),
          ‖∑ a ∈ S, (w a : ℂ) * DigitSums.ErdosTuran.e (((j : ℝ) - j') * θ a)‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => norm_sum_le _ _)
      _ ≤ ∑ j ∈ Finset.range (H + 1), ∑ j' ∈ Finset.range (H + 1),
          ((if j = j' then ∑ a ∈ S, w a else 0) + ε) :=
          Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun j' hj' => hterm j hj j' hj'
      _ = ∑ _j ∈ Finset.range (H + 1), ((∑ a ∈ S, w a) + ((H : ℝ) + 1) * ε) :=
          Finset.sum_congr rfl fun j hj => by
            rw [Finset.sum_add_distrib, Finset.sum_ite_eq, if_pos hj, Finset.sum_const,
              Finset.card_range, nsmul_eq_mul]
            push_cast; ring
      _ = ((H : ℝ) + 1) * (∑ a ∈ S, w a) + ((H : ℝ) + 1) ^ 2 * ε := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          push_cast; ring
  have hre : (∑ a ∈ S, w a * DigitSums.ErdosTuran.K H (θ a) : ℝ) ≤
      (∑ a ∈ S, w a) + ((H : ℝ) + 1) * ε := by
    rw [hexp]
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul, norm_div, norm_one]
    have hn : ‖((H : ℂ) + 1)‖ = (H : ℝ) + 1 := by
      rw [show ((H : ℂ) + 1) = (((H : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
        Real.norm_of_nonneg hH0.le]
    rw [hn, one_div, inv_mul_le_iff₀ hH0]
    nlinarith
  calc 4 / ((H : ℝ) + 1) * ∑ a ∈ S, w a * DigitSums.ErdosTuran.K H (θ a)
      ≤ 4 / ((H : ℝ) + 1) * ((∑ a ∈ S, w a) + ((H : ℝ) + 1) * ε) :=
        mul_le_mul_of_nonneg_left hre (by positivity)
    _ = _ := by field_simp

/-- the phase of the mixed test: `l a_0/U + n a_ω/V`. -/
def claim_eq9_mphase (ct : Ctx) {N : ℕ} (s : Sched ct.H N) (x : ℤ) (M : ℕ) (u : Fin ct.H → ℕ)
    (t t' : Fin N → ℕ) (l n : ℤ) (v : ℕ) (ω : Fin N → Bool) : ℝ :=
  l * claim_eq9_a ct s x M u t t' (fun _ => false) / (ct.b : ℝ) ^ ct.B +
    n * claim_eq9_a ct s x M u t t' ω / (ct.b : ℝ) ^ v

/-- the `m`-th harmonic of the mixed phase in the actual sampling law. -/
def claim_eq9_hsum (ct : Ctx) {N : ℕ} (s : Sched ct.H N) (l n : ℤ) (v : ℕ) (ω : Fin N → Bool)
    (m : ℤ) : ℝ :=
  ‖∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ ct.Mset, ∑ u ∈ ct.ubox, ∑ t ∈ ct.tbox s,
    ∑ t' ∈ ct.tbox s, ((ct.lawW s x M u t t' : ℝ) : ℂ) *
      Spec.e (m * claim_eq9_mphase ct s x M u t t' l n v ω)‖

/-! #### The mixed harmonics: (a) draw move, (b) tent-weighted Weyl bound, (c) exceptional set -/

/-- the conditional mean, under one draw law (8), of the moved distinguished phase
`κ P'(z - q_h t)`. -/
def claim_eq9_tsum (ct : Ctx) (hh : Fin ct.H) (M p : ℕ) (c z : ℤ) (κ : ℝ) : ℝ :=
  ‖∑ t ∈ Finset.range (ct.G hh), ((ct.dlaw hh M p c t : ℝ) : ℂ) *
    Spec.e (κ * (((derivative ct.P).eval (z - ct.q hh M * t) : ℤ) : ℝ))‖

/-- the exceptional event (7) for the quadratic coefficient `k q_h² P'_2(z)/b^B`. -/
def claim_eq9_exc (ct : Ctx) (hh : Fin ct.H) (M : ℕ) (z k : ℤ) : Prop :=
  ∃ v : ℕ, 1 ≤ v ∧ (v : ℝ) ≤ (ct.G hh : ℝ) ^ (0.05 : ℝ) ∧
    dist1 (v * k * (ct.q hh M : ℝ) ^ 2 * (((hasseDeriv 2 (derivative ct.P)).eval z : ℤ) : ℝ) /
      (ct.b : ℝ) ^ ct.B) ≤ (ct.G hh : ℝ) ^ (-(1.9 : ℝ))

theorem claim_eq9_tsum_le_one (ct : Ctx) (hh : Fin ct.H) (M p : ℕ) (c z : ℤ) (κ : ℝ) :
    claim_eq9_tsum ct hh M p c z κ ≤ 1 := by
  unfold claim_eq9_tsum
  refine (norm_sum_le _ _).trans ?_
  have hdw0 : ∀ (t : ℕ), 0 ≤ ct.dwt hh M p c t :=
    fun t => Finset.prod_nonneg fun _ _ => le_max_left _ _
  calc ∑ t ∈ Finset.range (ct.G hh), ‖((ct.dlaw hh M p c t : ℝ) : ℂ) *
        Spec.e (κ * (((derivative ct.P).eval (z - ct.q hh M * t) : ℤ) : ℝ))‖
      = ∑ t ∈ Finset.range (ct.G hh), ct.dlaw hh M p c t := by
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [norm_mul, H4.norm_e, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (ct.dlaw_nonneg _ _ _ _ _)]
    _ ≤ 1 := by
        unfold Ctx.dlaw
        rw [← Finset.sum_div]
        exact div_le_one_of_le₀ le_rfl (Finset.sum_nonneg fun _ _ => hdw0 _)

/-- (a1) the one-dimensional move (`H4.moved_draw_shift`): moving the draw `a` from the path
factor `B₁(c + a)` to the distinguished factor `A₁(c - a)` costs `2G`. -/
theorem claim_eq9_core1D (R G : ℕ) (hR : 1 ≤ R) (π : ℕ → ℝ) (hπ0 : ∀ a, 0 ≤ π a)
    (hπ1 : ∑ a ∈ Finset.range G, π a = 1) (A1 B1 : ℤ → ℂ) (hA : ∀ w, ‖A1 w‖ ≤ 1)
    (hB : ∀ w, ‖B1 w‖ ≤ 1) :
    ‖∑ a ∈ Finset.range G, (π a : ℂ) * ∑ c ∈ Finset.Ico (0 : ℤ) R, A1 c * B1 (c + a)‖ ≤
      ∑ c ∈ Finset.Ico (0 : ℤ) R, ‖∑ a ∈ Finset.range G, (π a : ℂ) * A1 (c - a)‖ + 2 * G := by
  classical
  have hRpos : (0 : ℝ) < R := by exact_mod_cast hR
  set T : Finset ℤ := (Finset.range G).image (fun a : ℕ => (a : ℤ)) with hT
  have hinj : Set.InjOn (fun a : ℕ => (a : ℤ)) ((Finset.range G : Finset ℕ) : Set ℕ) := by
    intro x _ y _ h; simpa using h
  set π' : ℤ → ℝ := fun t => π t.toNat with hπ'
  have hsumT : ∀ g : ℤ → ℂ, ∑ t ∈ T, g t = ∑ a ∈ Finset.range G, g (a : ℤ) := fun g =>
    Finset.sum_image (f := g) hinj
  have hπ'1 : ∑ t ∈ T, π' t = 1 := by
    have := Finset.sum_image (f := π') hinj
    rw [this]; simpa [hπ'] using hπ1
  have hTb : ∀ t ∈ T, |t| ≤ (G : ℤ) := by
    intro t ht
    simp only [hT, Finset.mem_image, Finset.mem_range] at ht
    obtain ⟨a, ha, rfl⟩ := ht
    rw [abs_of_nonneg (by positivity)]; omega
  have hmv := H4.moved_draw_shift R hR T π' (fun t => hπ0 _) hπ'1 G hTb
    (fun w1 w0 => A1 w0 * B1 w1) (fun u v => by
      rw [norm_mul]; exact mul_le_one₀ (hA _) (norm_nonneg _) (hB _))
  simp only [H4.avg] at hmv
  rw [hsumT, hsumT] at hmv
  simp only [hπ', Int.toNat_natCast] at hmv
  set S1 := ∑ a ∈ Finset.range G, (π a : ℂ) * ∑ c ∈ Finset.Ico (0 : ℤ) R, A1 c * B1 (c + a)
  set S2 := ∑ a ∈ Finset.range G, (π a : ℂ) * ∑ c ∈ Finset.Ico (0 : ℤ) R, A1 (c - a) * B1 c
  have e1 : ∑ a ∈ Finset.range G, (π a : ℂ) * (((R : ℂ))⁻¹ *
      ∑ u ∈ Finset.Ico (0 : ℤ) R, A1 u * B1 (u + a)) = ((R : ℂ))⁻¹ * S1 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_; ring
  have e2 : ∑ a ∈ Finset.range G, (π a : ℂ) * (((R : ℂ))⁻¹ *
      ∑ u ∈ Finset.Ico (0 : ℤ) R, A1 (u - a) * B1 u) = ((R : ℂ))⁻¹ * S2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_; ring
  rw [e1, e2, ← mul_sub, norm_mul, norm_inv, Complex.norm_natCast] at hmv
  have hdiff : ‖S1 - S2‖ ≤ 2 * G := by
    have := mul_le_mul_of_nonneg_left hmv hRpos.le
    rw [← mul_assoc, mul_inv_cancel₀ hRpos.ne', one_mul] at this
    calc ‖S1 - S2‖ ≤ (R : ℝ) * (2 * (G : ℝ) / R) := this
      _ = 2 * G := by field_simp
  have hS2 : ‖S2‖ ≤ ∑ c ∈ Finset.Ico (0 : ℤ) R, ‖∑ a ∈ Finset.range G, (π a : ℂ) * A1 (c - a)‖ := by
    have e : S2 = ∑ c ∈ Finset.Ico (0 : ℤ) R, B1 c * ∑ a ∈ Finset.range G, (π a : ℂ) * A1 (c - a) := by
      simp only [S2, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => ?_
      ring
    rw [e]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hB c)
  calc ‖S1‖ = ‖(S1 - S2) + S2‖ := by ring_nf
    _ ≤ ‖S1 - S2‖ + ‖S2‖ := norm_add_le _ _
    _ ≤ _ := by linarith

theorem claim_eq9_decomp {β : Type*} [AddCommMonoid β] {N : ℕ} (S : Fin N → Finset ℕ)
    (i : Fin N) (g : (Fin N → ℕ) → β) :
    ∑ t ∈ Fintype.piFinset S, g t =
      ∑ t ∈ Fintype.piFinset (Function.update S i {0}), ∑ a ∈ S i, g (Function.update t i a) := by
  classical
  rw [Finset.sum_sigma']
  symm
  refine Finset.sum_bij' (fun x _ => Function.update x.1 i x.2)
    (fun t _ => ⟨Function.update t i 0, t i⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨t, a⟩ h
    simp only [Finset.mem_sigma, Fintype.mem_piFinset] at h ⊢
    intro k
    by_cases hk : k = i
    · subst hk; simpa using h.2
    · have := h.1 k
      simpa [Function.update_of_ne hk, hk] using this
  · intro t h
    simp only [Finset.mem_sigma, Fintype.mem_piFinset] at h ⊢
    refine ⟨fun k => ?_, by simpa using h i⟩
    by_cases hk : k = i
    · subst hk; simp
    · simpa [Function.update_of_ne hk, hk] using h k
  · rintro ⟨t, a⟩ h
    simp only [Finset.mem_sigma, Fintype.mem_piFinset] at h
    have ht := h.1 i
    simp only [Function.update_self, Finset.mem_singleton] at ht
    simp [ht]
  · intro t h
    simp
  · intro x h
    rfl

/-- (a2) draws not used by the phase integrate out exactly (laws normalized). -/
theorem claim_eq9_intout {N : ℕ} (r : Fin N → ℕ) (Gs : Fin N → ℕ)
    (F : Fin N → (Fin N → ℕ) → (Fin N → ℕ) → ℝ)
    (hdepT : ∀ i t t' t2 t2', (∀ j, (r j < r i ∨ j = i) → t j = t2 j ∧ t' j = t2' j) →
      F i t t' = F i t2 t2')
    (Φ : (Fin N → ℕ) → (Fin N → ℕ) → ℂ) (J : Finset (Fin N))
    (hJ : ∀ j ∈ J, ∀ i ∉ J, r i < r j)
    (hΦ : ∀ j ∈ J, ∀ t t' a b, Φ (Function.update t j a) (Function.update t' j b) = Φ t t')
    (hnorm : ∀ j ∈ J, ∀ t t', ∑ a ∈ Finset.range (Gs j), ∑ b ∈ Finset.range (Gs j),
      F j (Function.update t j a) (Function.update t' j b) = 1) :
    ∑ t ∈ claim_eq9_box Gs Finset.univ, ∑ t' ∈ claim_eq9_box Gs Finset.univ,
      ((∏ i, F i t t' : ℝ) : ℂ) * Φ t t' =
    ∑ t ∈ claim_eq9_box Gs Jᶜ, ∑ t' ∈ claim_eq9_box Gs Jᶜ,
      ((∏ i ∈ Jᶜ, F i t t' : ℝ) : ℂ) * Φ t t' := by
  classical
  have key : ∀ J'' : Finset (Fin N), J'' ⊆ J →
      ∑ t ∈ claim_eq9_box Gs (Jᶜ ∪ J''), ∑ t' ∈ claim_eq9_box Gs (Jᶜ ∪ J''),
        ((∏ i ∈ Jᶜ ∪ J'', F i t t' : ℝ) : ℂ) * Φ t t' =
      ∑ t ∈ claim_eq9_box Gs Jᶜ, ∑ t' ∈ claim_eq9_box Gs Jᶜ,
        ((∏ i ∈ Jᶜ, F i t t' : ℝ) : ℂ) * Φ t t' := by
    intro J''
    induction J'' using Finset.induction_on_max_value r with
    | empty => intro _; simp
    | insert j J'' hj hmax ih =>
      intro hsub
      have hjJ : j ∈ J := hsub (Finset.mem_insert_self _ _)
      have hsub' : J'' ⊆ J := fun x hx => hsub (Finset.mem_insert_of_mem hx)
      set C := Jᶜ ∪ J'' with hC
      have hjC : j ∉ C := by
        simp only [hC, Finset.mem_union, Finset.mem_compl, not_or, not_not]; exact ⟨hjJ, hj⟩
      have hins : Jᶜ ∪ insert j J'' = insert j C := by
        ext x; simp only [hC, Finset.mem_union, Finset.mem_insert]; tauto
      rw [hins, ← ih hsub']
      set S' : Fin N → Finset ℕ := fun k => if k ∈ insert j C then Finset.range (Gs k) else {0}
        with hS'
      have hupd : Function.update S' j {0} = fun k => if k ∈ C then Finset.range (Gs k) else {0} := by
        funext k
        by_cases hk : k = j
        · subst hk; simp [hjC]
        · simp [Function.update_of_ne hk, hS', hk]
      have hSj : S' j = Finset.range (Gs j) := by simp [hS']
      have hbI : claim_eq9_box Gs (insert j C) = Fintype.piFinset S' := rfl
      have hbC : claim_eq9_box Gs C =
          Fintype.piFinset (fun k => if k ∈ C then Finset.range (Gs k) else {0}) := rfl
      have hFC : ∀ t t' a b, ∏ i ∈ C, F i (Function.update t j a) (Function.update t' j b)
          = ∏ i ∈ C, F i t t' := by
        intro t t' a b
        refine Finset.prod_congr rfl fun i hi => hdepT i _ _ _ _ fun k hk => ?_
        have hij : i ≠ j := fun h => hjC (h ▸ hi)
        have hkj : k ≠ j := by
          rcases hk with hk | hk
          · intro h; subst h
            rcases Finset.mem_union.1 hi with h1 | h1
            · have := hJ k hjJ i (Finset.mem_compl.1 h1); omega
            · have := hmax i h1; omega
          · exact hk ▸ hij
        simp [Function.update_of_ne hkj]
      rw [hbI]
      rw [claim_eq9_decomp S' j]
      rw [hupd]
      rw [hSj]
      rw [← hbC]
      refine Finset.sum_congr rfl fun t _ => ?_
      have e : ∀ a ∈ Finset.range (Gs j), ∑ t' ∈ Fintype.piFinset S',
          ((∏ i ∈ insert j C, F i (Function.update t j a) t' : ℝ) : ℂ) *
            Φ (Function.update t j a) t' =
          ∑ t' ∈ claim_eq9_box Gs C, ∑ b ∈ Finset.range (Gs j),
            ((F j (Function.update t j a) (Function.update t' j b) : ℝ) : ℂ) *
              (((∏ i ∈ C, F i t t' : ℝ) : ℂ) * Φ t t') := by
        intro a _
        rw [claim_eq9_decomp S' j, hupd, hSj, ← hbC]
        refine Finset.sum_congr rfl fun t' _ => Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.prod_insert hjC, hFC, hΦ j hjJ]
        push_cast; ring
      rw [Finset.sum_congr rfl e, Finset.sum_comm]
      refine Finset.sum_congr rfl fun t' _ => ?_
      have hn : ∑ a ∈ Finset.range (Gs j), ∑ b ∈ Finset.range (Gs j),
          ((F j (Function.update t j a) (Function.update t' j b) : ℝ) : ℂ) = 1 := by
        exact_mod_cast hnorm j hjJ t t'
      simp only [← Finset.sum_mul]
      rw [hn, one_mul]
  have := key J le_rfl
  have hu : Jᶜ ∪ J = Finset.univ := by
    ext x; simp only [Finset.mem_union, Finset.mem_compl, Finset.mem_univ, iff_true]; tauto
  rw [hu] at this
  simpa using this

theorem claim_eq9_perm5 {β α1 α2 α3 α4 α5 : Type*} [AddCommMonoid β] (A : Finset α1)
    (B : Finset α2) (C : Finset α3) (D : Finset α4) (E : Finset α5)
    (f : α1 → α2 → α3 → α4 → α5 → β) :
    ∑ c ∈ A, ∑ t ∈ B, ∑ a ∈ C, ∑ t' ∈ D, ∑ b ∈ E, f c t a t' b =
      ∑ t ∈ B, ∑ t' ∈ D, ∑ b ∈ E, ∑ a ∈ C, ∑ c ∈ A, f c t a t' b := by
  calc _ = ∑ t ∈ B, ∑ c ∈ A, ∑ a ∈ C, ∑ t' ∈ D, ∑ b ∈ E, f c t a t' b := Finset.sum_comm
    _ = ∑ t ∈ B, ∑ c ∈ A, ∑ t' ∈ D, ∑ a ∈ C, ∑ b ∈ E, f c t a t' b :=
        Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun c _ => Finset.sum_comm
    _ = ∑ t ∈ B, ∑ c ∈ A, ∑ t' ∈ D, ∑ b ∈ E, ∑ a ∈ C, f c t a t' b :=
        Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun c _ =>
          Finset.sum_congr rfl fun t' _ => Finset.sum_comm
    _ = ∑ t ∈ B, ∑ t' ∈ D, ∑ c ∈ A, ∑ b ∈ E, ∑ a ∈ C, f c t a t' b :=
        Finset.sum_congr rfl fun t _ => Finset.sum_comm
    _ = ∑ t ∈ B, ∑ t' ∈ D, ∑ b ∈ E, ∑ c ∈ A, ∑ a ∈ C, f c t a t' b :=
        Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun t' _ => Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun t' _ =>
        Finset.sum_congr rfl fun b _ => Finset.sum_comm

theorem claim_eq9_dlaw_sum (ct : Ctx) (hb : Fin ct.H) (M p : ℕ) (c : ℤ) (hG : 1 ≤ ct.G hb) :
    ∑ t ∈ Finset.range (ct.G hb), ct.dlaw hb M p c t = 1 := by
  have hdw0 : ∀ t, 0 ≤ ct.dwt hb M p c t := fun t => Finset.prod_nonneg fun _ _ => le_max_left _ _
  have h0 : ct.dwt hb M p c 0 = 1 := by
    unfold Ctx.dwt
    refine Finset.prod_eq_one fun α _ => ?_
    simp [dist1]
  have hpos : 0 < ∑ t ∈ Finset.range (ct.G hb), ct.dwt hb M p c t := by
    have := Finset.single_le_sum (f := fun t => ct.dwt hb M p c t) (fun t _ => hdw0 t)
      (Finset.mem_range.2 (by omega : 0 < ct.G hb))
    simp only [h0] at this; linarith
  unfold Ctx.dlaw
  rw [← Finset.sum_div, div_self hpos.ne']

/-- the sum over the coordinate `h` of a function of `Σ_h q_h u_h`. -/
theorem claim_eq9_qsum_update (ct : Ctx) (M : ℕ) (u : Fin ct.H → ℕ) (hh : Fin ct.H) (c : ℕ) :
    ∑ h : Fin ct.H, ct.q h M * ((Function.update u hh c h : ℕ) : ℤ) =
      ∑ h : Fin ct.H, ct.q h M * ((Function.update u hh 0 h : ℕ) : ℤ) + ct.q hh M * c := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ hh),
    ← Finset.add_sum_erase _ (fun h : Fin ct.H => ct.q h M * ((Function.update u hh 0 h : ℕ) : ℤ))
      (Finset.mem_univ hh)]
  simp only [Function.update_self, Nat.cast_zero, mul_zero, zero_add]
  rw [add_comm]
  congr 1
  refine Finset.sum_congr rfl fun h hh' => ?_
  have : h ≠ hh := Finset.ne_of_mem_erase hh'
  simp [Function.update_of_ne this]

theorem claim_eq9_shsum_update (ct : Ctx) {N : ℕ} (s : Sched ct.H N) (M : ℕ) (ω : Fin N → Bool)
    (i0 : Fin N) (hi0 : ω i0 = true) (t t' : Fin N → ℕ) (a b : ℕ) :
    (∑ i, if ω i then ct.q (s.band i) M * (((Function.update t i0 a i : ℕ) : ℤ) -
        (Function.update t' i0 b i : ℕ)) else 0) =
      ct.q (s.band i0) M * ((a : ℤ) - b) +
        ∑ i, if ω i ∧ i ≠ i0 then ct.q (s.band i) M * ((t i : ℤ) - t' i) else 0 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
    ← Finset.add_sum_erase _ (fun i => if ω i ∧ i ≠ i0 then ct.q (s.band i) M *
      ((t i : ℤ) - t' i) else 0) (Finset.mem_univ i0)]
  simp only [hi0, if_true, Function.update_self, ne_eq, not_true_eq_false, and_false, if_false]
  rw [zero_add]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have : i ≠ i0 := Finset.ne_of_mem_erase hi
  simp [Function.update_of_ne this, this]

/-- base point with the coordinate `hh` set to zero. -/
def claim_eq9_z0' (ct : Ctx) (x M : ℕ) (u' : Fin ct.H → ℕ) (hh : Fin ct.H) : ℤ :=
  (x : ℤ) + ∑ h : Fin ct.H, ct.q h M * ((Function.update u' hh 0 h : ℕ) : ℤ)

/-- other path shifts (all steps of `ω` except `i0`). -/
def claim_eq9_ssh (ct : Ctx) {N : ℕ} (s : Sched ct.H N) (ω : Fin N → Bool) (i0 : Fin N) (M : ℕ)
    (t t' : Fin N → ℕ) : ℤ :=
  ∑ i, if ω i ∧ i ≠ i0 then ct.q (s.band i) M * ((t i : ℤ) - t' i) else 0

theorem claim_eq9_phase_split (ct : Ctx) {N : ℕ} (s : Sched ct.H N) (l n : ℤ) (v : ℕ)
    (ω : Fin N → Bool) (m : ℤ) (i0 : Fin N) (hi0 : ω i0 = true) (x M : ℕ) (u' : Fin ct.H → ℕ)
    (t t' : Fin N → ℕ) (a b c : ℕ) :
    Spec.e (m * claim_eq9_mphase ct s x M (Function.update u' (s.band i0) c)
      (Function.update t i0 a) (Function.update t' i0 b) l n v ω) =
    Spec.e ((((m * l : ℤ) : ℝ) / (ct.b : ℝ) ^ ct.B) * (((derivative ct.P).eval
      (claim_eq9_z0' ct x M u' (s.band i0) + ct.q (s.band i0) M * (c : ℤ)) : ℤ) : ℝ)) *
    Spec.e ((((m * n : ℤ) : ℝ) / (ct.b : ℝ) ^ v) * (((derivative ct.P).eval
      (claim_eq9_z0' ct x M u' (s.band i0) + ct.q (s.band i0) M * (((c : ℤ) + a) - b) +
        claim_eq9_ssh ct s ω i0 M t t') : ℤ) : ℝ)) := by
  rw [← H4.wi_e_add]
  unfold claim_eq9_mphase claim_eq9_a Ctx.zc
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

theorem claim_eq9_Uw (ct : Ctx) (hh : Fin ct.H) :
    ∑ u' ∈ Fintype.piFinset (Function.update (fun h : Fin ct.H => Finset.range (ct.R h)) hh {0}),
      ∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹ ≤ ((ct.R hh : ℝ))⁻¹ := by
  classical
  rw [Finset.sum_const, nsmul_eq_mul, Fintype.card_piFinset]
  push_cast
  rw [← Finset.prod_mul_distrib]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ hh)]
  simp only [Function.update_self, Finset.card_singleton, Nat.cast_one, one_mul]
  have : ∏ y ∈ Finset.univ.erase hh,
      ((Function.update (fun h : Fin ct.H => Finset.range (ct.R h)) hh {0} y).card : ℝ) *
        ((ct.R y : ℝ))⁻¹ ≤ 1 := by
    refine Finset.prod_le_one₀ (fun y _ => by positivity) fun y hy => ?_
    have hy' : y ≠ hh := Finset.ne_of_mem_erase hy
    rw [Function.update_of_ne hy', Finset.card_range]
    by_cases h0 : (ct.R y : ℝ) = 0
    · simp [h0]
    · rw [mul_inv_cancel₀ h0]
  calc ((ct.R hh : ℝ))⁻¹ * _ ≤ ((ct.R hh : ℝ))⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left this (by positivity)
    _ = _ := mul_one _

theorem claim_eq9_tsum_eq (ct : Ctx) {N : ℕ} (s : Sched ct.H N) (i0 : Fin N) (x M : ℕ)
    (u' : Fin ct.H → ℕ) (t t' : Fin N → ℕ) (c : ℕ) (κ : ℝ) :
    ‖∑ a ∈ Finset.range (ct.G (s.band i0)), ((ct.dlaw (s.band i0) M (s.hi i0)
        (ct.cornerPos s x M u' t t' i0) a : ℝ) : ℂ) * Spec.e (κ * (((derivative ct.P).eval
        (claim_eq9_z0' ct x M u' (s.band i0) + ct.q (s.band i0) M * ((c : ℤ) - a)) : ℤ) : ℝ))‖ =
      claim_eq9_tsum ct (s.band i0) M (s.hi i0) (ct.cornerPos s x M u' t t' i0)
        ((x : ℤ) + ∑ h : Fin ct.H, ct.q h M * ((Function.update u' (s.band i0) c h : ℕ) : ℤ)) κ := by
  unfold claim_eq9_tsum
  refine congrArg norm (Finset.sum_congr rfl fun a _ => ?_)
  rw [claim_eq9_qsum_update ct M u' (s.band i0) c]
  unfold claim_eq9_z0'
  congr 4
  ring

set_option maxHeartbeats 1000000 in
/-- (a3) the move at fixed `(x, M)`. -/
theorem claim_eq9_move_fixed (ct : Ctx) (hG : ∀ hh : Fin ct.H, 1 ≤ ct.G hh)
    (hR : ∀ hh : Fin ct.H, 1 ≤ ct.R hh) {N : ℕ}
    (s : Sched ct.H N) (hs : ct.SchedOK s) (l n : ℤ) (v : ℕ) (ω : Fin N → Bool) (m : ℤ)
    (i0 : Fin N) (hi0 : ω i0 = true) (hmax0 : ∀ i, ω i = true → s.band i ≤ s.band i0)
    (x M : ℕ) (Λ' : (Fin ct.H → ℕ) → ℝ)
    (hΛ' : ∀ (u : Fin ct.H → ℕ) (p : ℕ) (c : ℤ),
      claim_eq9_tsum ct (s.band i0) M p c ((x : ℤ) + ∑ h : Fin ct.H, ct.q h M * (u h : ℤ))
        (((m * l : ℤ) : ℝ) / (ct.b : ℝ) ^ ct.B) ≤ Λ' u) :
    ‖∑ u ∈ ct.ubox, ∑ t ∈ ct.tbox s, ∑ t' ∈ ct.tbox s,
      (((∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹) * ∏ i, (ct.dlaw (s.band i) M (s.hi i)
        (ct.cornerPos s x M u t t' i) (t i) * ct.dlaw (s.band i) M (s.hi i)
        (ct.cornerPos s x M u t t' i) (t' i)) : ℝ) : ℂ) *
        Spec.e (m * claim_eq9_mphase ct s x M u t t' l n v ω)‖ ≤
      ∑ u ∈ ct.ubox, (∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹) * Λ' u +
        2 * ((ct.G (s.band i0) : ℝ) / ct.R (s.band i0)) := by
  classical
  set hh := s.band i0 with hhh
  set w : ℝ := ∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹ with hw
  have hw0 : 0 ≤ w := Finset.prod_nonneg fun _ _ => inv_nonneg.2 (Nat.cast_nonneg _)
  set Gs : Fin N → ℕ := fun i => ct.G (s.band i) with hGs
  set dl : Fin N → (Fin ct.H → ℕ) → (Fin N → ℕ) → (Fin N → ℕ) → ℕ → ℝ := fun i u t t' a =>
    ct.dlaw (s.band i) M (s.hi i) (ct.cornerPos s x M u t t' i) a with hdl
  set F : Fin N → (Fin ct.H → ℕ) → (Fin N → ℕ) → (Fin N → ℕ) → ℝ := fun i u t t' =>
    dl i u t t' (t i) * dl i u t t' (t' i) with hF
  set Φ : (Fin ct.H → ℕ) → (Fin N → ℕ) → (Fin N → ℕ) → ℂ := fun u t t' =>
    Spec.e (m * claim_eq9_mphase ct s x M u t t' l n v ω) with hΦ
  have hdl0 : ∀ i u t t' a, 0 ≤ dl i u t t' a := fun i u t t' a => ct.dlaw_nonneg _ _ _ _ _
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
    rw [← Finset.sum_mul_sum, claim_eq9_dlaw_sum _ _ _ _ _ (hG _), one_mul]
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
    simp only [hΦ, claim_eq9_mphase, claim_eq9_a]
    rw [hzc j u t t' a b ω (hωJ j hj), hzc j u t t' a b (fun _ => false) rfl]
  have hJr : ∀ j ∈ J, ∀ i ∉ J, (s.band i : ℕ) < s.band j := by
    intro j hj i hi
    simp only [hJ, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj hi
    omega
  have hbox : ct.tbox s = claim_eq9_box Gs Finset.univ := by
    unfold claim_eq9_box Ctx.tbox; simp [hGs]
  -- step A/B: integrate out the later steps
  have hAB : ∑ u ∈ ct.ubox, ∑ t ∈ ct.tbox s, ∑ t' ∈ ct.tbox s,
      (((∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹) * ∏ i, (ct.dlaw (s.band i) M (s.hi i)
        (ct.cornerPos s x M u t t' i) (t i) * ct.dlaw (s.band i) M (s.hi i)
        (ct.cornerPos s x M u t t' i) (t' i)) : ℝ) : ℂ) *
        Spec.e (m * claim_eq9_mphase ct s x M u t t' l n v ω) =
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
  set A1 : (Fin ct.H → ℕ) → ℤ → ℂ := fun u' w' => Spec.e (κ * (((derivative ct.P).eval
    (claim_eq9_z0' ct x M u' hh + ct.q hh M * w') : ℤ) : ℝ)) with hA1
  set B1 : (Fin ct.H → ℕ) → (Fin N → ℕ) → (Fin N → ℕ) → ℕ → ℤ → ℂ := fun u' t t' b w' =>
    Spec.e (κ2 * (((derivative ct.P).eval (claim_eq9_z0' ct x M u' hh + ct.q hh M * (w' - b) +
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
    have h3 := claim_eq9_phase_split ct s l n v ω m i0 hi0 x M u' t t' a b c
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
      (claim_eq9_dlaw_sum _ _ _ _ _ (hG _)) (A1 u') (B1 u' t t' b)
      (fun w' => by simp only [hA1]; rw [H4.norm_e]) (fun w' => by simp only [hB1]; rw [H4.norm_e])
    refine hc.trans (add_le_add ?_ le_rfl)
    rw [← hrangeR (ct.R hh) (fun c => ‖∑ a ∈ Finset.range (Gs i0), ((dl i0 u' t t' a : ℝ) : ℂ) *
      A1 u' (c - a)‖)]
    refine Finset.sum_le_sum fun c _ => ?_
    refine le_trans (le_of_eq ?_) (hΛ' (Function.update u' hh c) (s.hi i0)
      (ct.cornerPos s x M u' t t' i0))
    rw [← claim_eq9_tsum_eq ct s i0 x M u' t t' c]
  -- the final bound
  have hdraw : ∀ u', ∑ t ∈ claim_eq9_box Gs C', ∑ t' ∈ claim_eq9_box Gs C',
      Q u' t t' * ∑ b ∈ Finset.range (Gs i0), dl i0 u' t t' b ≤ 1 := by
    intro u'
    have hk := claim_eq9_key Gs (fun i => (s.band i : ℕ)) (fun j t t' => F j u' t t')
      (fun j t t' => hF0 _ _ _ _) (fun j t t' t2 t2' h => hFT j u' t t' t2 t2' h)
      (fun j t t' => (hnorm1 j u' t t').le) C'
    refine le_trans (Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun t' _ => ?_) hk
    have h1 : ∑ b ∈ Finset.range (Gs i0), dl i0 u' t t' b ≤ 1 := by
      rw [claim_eq9_dlaw_sum _ _ _ _ _ (hG _)]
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


/-- (a) INT §7 ¶4, the draw move: take the last band `h` used by the path `ω ≠ 0` and one of
its steps; later draws integrate out (`claim_eq9_intout`); the draws of band `h` do not depend
on `u_h`, so `H4.moved_draw_shift` (`claim_eq9_core1D`) moves the selected draw from the path
to the distinguished corner at cost `2G_h/R_h`; what remains is the conditional mean
`claim_eq9_tsum` at `z_0`. Proved from `claim_eq9_move_fixed`. -/
theorem claim_eq9_move (ct : Ctx) (hG : ∀ hh : Fin ct.H, 1 ≤ ct.G hh)
    (hR : ∀ hh : Fin ct.H, 1 ≤ ct.R hh) {N : ℕ}
    (s : Sched ct.H N) (hs : ct.SchedOK s) (l n : ℤ) (v : ℕ) (ω : Fin N → Bool)
    (hω : ω ≠ fun _ => false) (m : ℤ) (Λ : Fin ct.H → ℕ → ℕ → (Fin ct.H → ℕ) → ℝ)
    (hΛ : ∀ (hh : Fin ct.H) (x M : ℕ) (u : Fin ct.H → ℕ) (p : ℕ) (c : ℤ),
      claim_eq9_tsum ct hh M p c ((x : ℤ) + ∑ h : Fin ct.H, ct.q h M * (u h : ℤ))
        (((m * l : ℤ) : ℝ) / (ct.b : ℝ) ^ ct.B) ≤ Λ hh x M u) :
    ∃ hh : Fin ct.H, claim_eq9_hsum ct s l n v ω m ≤
      (∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ ct.Mset, ∑ u ∈ ct.ubox,
        ct.jw x M * (∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹) * Λ hh x M u) +
      2 * ((ct.G hh : ℝ) / ct.R hh) * ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ ct.Mset, ct.jw x M := by
  classical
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
  set w : ℝ := ∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹ with hw
  have hjw0 : ∀ (x : ℤ) M, 0 ≤ ct.jw x M := fun x M => ct.jw_nonneg x M
  have hfix := fun (x M : ℕ) => claim_eq9_move_fixed ct hG hR s hs l n v ω m i0 hi0 hmax0 x M
    (Λ (s.band i0) x M) (fun u p c => hΛ (s.band i0) x M u p c)
  unfold claim_eq9_hsum
  have e : ∀ (x M : ℕ), ∑ u ∈ ct.ubox, ∑ t ∈ ct.tbox s, ∑ t' ∈ ct.tbox s,
      ((ct.lawW s x M u t t' : ℝ) : ℂ) * Spec.e (m * claim_eq9_mphase ct s x M u t t' l n v ω) =
      ((ct.jw x M : ℝ) : ℂ) * ∑ u ∈ ct.ubox, ∑ t ∈ ct.tbox s, ∑ t' ∈ ct.tbox s,
        (((∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹) * ∏ i, (ct.dlaw (s.band i) M (s.hi i)
          (ct.cornerPos s x M u t t' i) (t i) * ct.dlaw (s.band i) M (s.hi i)
          (ct.cornerPos s x M u t t' i) (t' i)) : ℝ) : ℂ) *
          Spec.e (m * claim_eq9_mphase ct s x M u t t' l n v ω) := by
    intro x M
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t' _ => ?_
    simp only [Ctx.lawW]
    push_cast
    ring
  simp only [e]
  calc _ ≤ ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ ct.Mset, ct.jw x M *
        (∑ u ∈ ct.ubox, w * Λ (s.band i0) x M u + 2 * ((ct.G (s.band i0) : ℝ) / ct.R (s.band i0))) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun M _ => ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hjw0 _ _)]
        exact mul_le_mul_of_nonneg_left (hfix x M) (hjw0 _ _)
    _ = _ := by
        rw [Finset.mul_sum]
        simp only [Finset.mul_sum, mul_add, Finset.sum_add_distrib]
        congr 1
        · refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun M _ =>
            Finset.sum_congr rfl fun u _ => ?_
          ring
        · refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun M _ => ?_
          ring


/-- (b1) tent-weighted exponential sums: the weight of (8) expands in linear phases of total
coefficient mass one (`ptent_hasSum`, `ptent_mass`), so a uniform bound for all linearly
twisted sums bounds the weighted sum. -/
theorem claim_eq9_tentsum {K : ℕ} (G : ℕ) (f δ : Fin K → ℝ) (hδ : ∀ α, 0 < δ α ∧ δ α ≤ 1 / 2)
    (φ : ℕ → ℝ) (B : ℝ) (hB : ∀ θ : ℝ, ‖∑ t ∈ Finset.range G, Spec.e (φ t + θ * t)‖ ≤ B) :
    ‖∑ t ∈ Finset.range G, ((∏ α, max 0 (1 - dist1 (f α * t) / δ α) : ℝ) : ℂ) * Spec.e (φ t)‖
      ≤ B := by
  classical
  have key : ∀ S : Finset (Fin K), ∀ θ0 : ℝ, ‖∑ t ∈ Finset.range G,
      ((∏ α ∈ S, max 0 (1 - dist1 (f α * t) / δ α) : ℝ) : ℂ) * Spec.e (φ t + θ0 * t)‖ ≤ B := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro θ0; simpa using hB θ0
    | insert α S hα ih =>
      intro θ0
      obtain ⟨h0, h1⟩ := hδ α
      have hexp : ∀ t : ℕ, HasSum (fun n : ℤ => ((δ α * ptentCoeff (δ α) n : ℝ) : ℂ) *
          Spec.e (n * (f α * t))) ((max 0 (1 - dist1 (f α * t) / δ α) : ℝ) : ℂ) := by
        intro t
        have := (ptent_hasSum (δ α) h0 h1 (f α * t)).mul_left ((δ α : ℝ) : ℂ)
        have e : ((δ α : ℝ) : ℂ) * (ptent (δ α) (f α * t) : ℂ) =
            ((max 0 (1 - dist1 (f α * t) / δ α) : ℝ) : ℂ) := by
          unfold ptent
          rw [← Complex.ofReal_mul, ← mul_assoc, mul_inv_cancel₀ h0.ne', one_mul]
        rw [e] at this
        convert this using 1
        funext n
        push_cast
        ring
      set A : ℕ → ℂ := fun t => ((∏ β ∈ S, max 0 (1 - dist1 (f β * t) / δ β) : ℝ) : ℂ) *
        Spec.e (φ t + θ0 * t) with hA
      have hsum : HasSum (fun n : ℤ => ∑ t ∈ Finset.range G,
          ((δ α * ptentCoeff (δ α) n : ℝ) : ℂ) * Spec.e (n * (f α * t)) * A t)
          (∑ t ∈ Finset.range G, ((max 0 (1 - dist1 (f α * t) / δ α) : ℝ) : ℂ) * A t) :=
        hasSum_sum fun t _ => (hexp t).mul_right (A t)
      have hbound : HasSum (fun n : ℤ => δ α * ptentCoeff (δ α) n * B) (δ α * (δ α)⁻¹ * B) :=
        ((ptent_mass (δ α) h0 h1).mul_left (δ α)).mul_right B
      have hle : ∀ n : ℤ, ‖∑ t ∈ Finset.range G,
          ((δ α * ptentCoeff (δ α) n : ℝ) : ℂ) * Spec.e (n * (f α * t)) * A t‖ ≤
          δ α * ptentCoeff (δ α) n * B := by
        intro n
        have hc0 : 0 ≤ δ α * ptentCoeff (δ α) n := mul_nonneg h0.le (ptentCoeff_nonneg _ _)
        have e : ∑ t ∈ Finset.range G, ((δ α * ptentCoeff (δ α) n : ℝ) : ℂ) *
            Spec.e (n * (f α * t)) * A t = ((δ α * ptentCoeff (δ α) n : ℝ) : ℂ) *
            ∑ t ∈ Finset.range G, ((∏ β ∈ S, max 0 (1 - dist1 (f β * t) / δ β) : ℝ) : ℂ) *
              Spec.e (φ t + (θ0 + n * f α) * t) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ => ?_
          simp only [hA]
          rw [show φ t + (θ0 + n * f α) * t = (n * (f α * t)) + (φ t + θ0 * t) by ring]
          simp only [H4.wi_e_add]
          ring
        rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc0]
        exact mul_le_mul_of_nonneg_left (ih _) hc0
      have hfin := hsum.norm_le_of_bounded hbound hle
      rw [mul_inv_cancel₀ h0.ne', one_mul] at hfin
      refine le_of_eq_of_le ?_ hfin
      congr 1
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.prod_insert hα]
      simp only [hA]
      push_cast
      ring
  simpa using key Finset.univ 0

/-- (b1') `claim_eq9_tentsum` over an arbitrary finite index set. -/
theorem claim_eq9_tentsum' {ι : Type*} (S : Finset ι) (G : ℕ) (f δ : ι → ℝ)
    (hδ : ∀ α ∈ S, 0 < δ α ∧ δ α ≤ 1 / 2)
    (φ : ℕ → ℝ) (B : ℝ) (hB : ∀ θ : ℝ, ‖∑ t ∈ Finset.range G, Spec.e (φ t + θ * t)‖ ≤ B) :
    ‖∑ t ∈ Finset.range G, ((∏ α ∈ S, max 0 (1 - dist1 (f α * t) / δ α) : ℝ) : ℂ) * Spec.e (φ t)‖
      ≤ B := by
  classical
  set e : Fin S.card ≃ S := S.equivFin.symm
  have h := claim_eq9_tentsum G (fun i => f (e i)) (fun i => δ (e i))
    (fun i => hδ _ (e i).2) φ B hB
  have hp : ∀ t : ℕ, (∏ i : Fin S.card, max 0 (1 - dist1 (f (e i) * t) / δ (e i))) =
      ∏ α ∈ S, max 0 (1 - dist1 (f α * t) / δ α) := by
    intro t
    rw [← Finset.prod_coe_sort S (fun α => max 0 (1 - dist1 (f α * t) / δ α))]
    exact Equiv.prod_comp e (fun α : S => max 0 (1 - dist1 (f α * t) / δ α))
  simpa only [hp] using h

/-- (b2) the normalizer of (8): `Σ_{t<G} w(t) ≥ G / (2^{K+1} ∏ ⌈4/δ_α⌉)` (`H4.draw_normalizer`
at half widths). -/
theorem claim_eq9_normalizer {ι : Type*} (S : Finset ι) (G : ℕ) (hG : 1 ≤ G) (f δ : ι → ℝ)
    (hδ : ∀ α ∈ S, 0 < δ α ∧ δ α ≤ 1) :
    (G : ℝ) ≤ 2 ^ (S.card + 1) * (∏ α ∈ S, (⌈4 / δ α⌉₊ : ℝ)) *
      ∑ t ∈ Finset.range G, ∏ α ∈ S, max 0 (1 - dist1 (f α * t) / δ α) := by
  classical
  set K := S.card
  set e : Fin K ≃ S := S.equivFin.symm
  have hdn := H4.draw_normalizer G K hG (fun i => f (e i)) (fun i => δ (e i) / 2)
    (fun i => ⟨by have := (hδ _ (e i).2).1; positivity,
      by have := (hδ _ (e i).2).2; linarith⟩)
  have hprod : (∏ i : Fin K, (⌈2 / (δ (e i) / 2)⌉₊ : ℝ)) = ∏ α ∈ S, (⌈4 / δ α⌉₊ : ℝ) := by
    rw [← Finset.prod_coe_sort S (fun α => (⌈4 / δ α⌉₊ : ℝ))]
    rw [← Equiv.prod_comp e (fun α : S => (⌈4 / δ α⌉₊ : ℝ))]
    refine Finset.prod_congr rfl fun i _ => ?_
    congr 2
    have := (hδ _ (e i).2).1
    field_simp
    ring
  rw [hprod] at hdn
  set Sset := (Finset.Ioo (-(G : ℤ)) G).filter
    (fun s : ℤ => ∀ i, dist1 ((fun i => f (e i)) i * s) ≤ (fun i => δ (e i) / 2) i) with hSset
  set T := (Finset.range G).filter (fun t : ℕ => ∀ α ∈ S, dist1 (f α * t) ≤ δ α / 2) with hT
  have hcard : Sset.card ≤ 2 * T.card := by
    have hsub : Sset ⊆ T.image (fun t : ℕ => (t : ℤ)) ∪ T.image (fun t : ℕ => -(t : ℤ)) := by
      intro s hs
      simp only [hSset, Finset.mem_filter, Finset.mem_Ioo] at hs
      obtain ⟨⟨h1, h2⟩, h3⟩ := hs
      have hS : ∀ α ∈ S, dist1 (f α * s) ≤ δ α / 2 := by
        intro α hα
        have := h3 (e.symm ⟨α, hα⟩)
        simpa using this
      rcases le_or_gt 0 s with h0 | h0
      · refine Finset.mem_union_left _ (Finset.mem_image.2 ⟨s.toNat, ?_, by omega⟩)
        simp only [hT, Finset.mem_filter, Finset.mem_range]
        refine ⟨by omega, fun α hα => ?_⟩
        have hc : ((s.toNat : ℕ) : ℝ) = (s : ℝ) := by exact_mod_cast Int.toNat_of_nonneg h0
        rw [hc]; exact hS α hα
      · refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨(-s).toNat, ?_, by omega⟩)
        simp only [hT, Finset.mem_filter, Finset.mem_range]
        refine ⟨by omega, fun α hα => ?_⟩
        have hc : (((-s).toNat : ℕ) : ℝ) = -(s : ℝ) := by
          have : (((-s).toNat : ℕ) : ℤ) = -s := Int.toNat_of_nonneg (by omega)
          exact_mod_cast this
        rw [hc, mul_neg, H4.wi_dist1_neg]; exact hS α hα
    calc Sset.card ≤ (T.image (fun t : ℕ => (t : ℤ)) ∪ T.image (fun t : ℕ => -(t : ℤ))).card :=
          Finset.card_le_card hsub
      _ ≤ (T.image (fun t : ℕ => (t : ℤ))).card + (T.image (fun t : ℕ => -(t : ℤ))).card :=
          Finset.card_union_le _ _
      _ ≤ T.card + T.card := add_le_add Finset.card_image_le Finset.card_image_le
      _ = 2 * T.card := by ring
  have hw : ∀ t ∈ T, (1 / 2 : ℝ) ^ K ≤ ∏ α ∈ S, max 0 (1 - dist1 (f α * t) / δ α) := by
    intro t ht
    simp only [hT, Finset.mem_filter] at ht
    rw [show (1 / 2 : ℝ) ^ K = ∏ _α ∈ S, (1 / 2 : ℝ) by simp [K]]
    gcongr with α hα
    have hd := (hδ α hα).1
    have h1 := ht.2 α hα
    refine le_trans ?_ (le_max_right _ _)
    rw [le_sub_comm, div_le_iff₀ hd]
    linarith
  have hsumT : (T.card : ℝ) * (1 / 2) ^ K ≤
      ∑ t ∈ Finset.range G, ∏ α ∈ S, max 0 (1 - dist1 (f α * t) / δ α) := by
    calc (T.card : ℝ) * (1 / 2) ^ K = ∑ _t ∈ T, (1 / 2 : ℝ) ^ K := by simp
      _ ≤ ∑ t ∈ T, ∏ α ∈ S, max 0 (1 - dist1 (f α * t) / δ α) := Finset.sum_le_sum hw
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun t _ _ => Finset.prod_nonneg fun _ _ => le_max_left _ _)
  have hPi0 : 0 ≤ ∏ α ∈ S, (⌈4 / δ α⌉₊ : ℝ) := Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _
  have hcR : (Sset.card : ℝ) ≤ 2 * T.card := by exact_mod_cast hcard
  have h2K : (2 : ℝ) ^ (K + 1) * (1 / 2) ^ K = 2 := by
    rw [pow_succ, mul_comm ((2 : ℝ) ^ K) 2, mul_assoc, ← mul_pow]; norm_num
  calc (G : ℝ) ≤ Sset.card * ∏ α ∈ S, (⌈4 / δ α⌉₊ : ℝ) := hdn
    _ ≤ (2 * T.card) * ∏ α ∈ S, (⌈4 / δ α⌉₊ : ℝ) := mul_le_mul_of_nonneg_right hcR hPi0
    _ = (2 ^ (K + 1) * (1 / 2) ^ K) * ((T.card : ℝ) * ∏ α ∈ S, (⌈4 / δ α⌉₊ : ℝ)) := by
        rw [h2K]; ring
    _ = 2 ^ (K + 1) * (∏ α ∈ S, (⌈4 / δ α⌉₊ : ℝ)) * ((T.card : ℝ) * (1 / 2) ^ K) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hsumT (by positivity)

/-- (b3) INT (3) on the moved polynomial: a large linearly twisted sum of `κ P'(z - q t)` over
`[0, G)` forces a small multiplier for the quadratic coefficient `κ q² P'_2(z)`
(`H4.inverse_one_all`, `H4.moved_draw_quadratic`). -/
theorem claim_eq9_weylstep (P : ℤ[X]) (hd : 3 ≤ P.natDegree) :
    ∃ C K : ℝ, 0 < C ∧ 0 < K ∧ ∀ (G : ℕ) (T κ : ℝ) (z q : ℤ), 2 ≤ T → C * T ^ K ≤ G →
      (∀ v : ℕ, 1 ≤ v → (v : ℝ) ≤ C * T ^ K → C * T ^ K / (G : ℝ) ^ 2 <
        dist1 (v * (κ * (q : ℝ) ^ 2 * (((hasseDeriv 2 (derivative P)).eval z : ℤ) : ℝ)))) →
      ∀ θ : ℝ, ‖∑ t ∈ Finset.range G,
        Spec.e (κ * (((derivative P).eval (z - q * t) : ℤ) : ℝ) + θ * t)‖ < G / T := by
  set h := P.natDegree - 1 with hh
  have hh2 : 2 ≤ h := by omega
  obtain ⟨C, K, hC, hK, H⟩ := H4.inverse_one_all h 0 le_rfl
  refine ⟨C, K, hC, hK, fun G T κ z q hT hG hv θ => ?_⟩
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
/-- (b4) Sizes in (8) (INT §6 ¶1 and "mean normalizer ≫ ∏δ_α ... at least `G_h^{-c_3/4}`
by the choice of χ"): for every fixed `τ > 0`, once `χ` is small (after `k, η₁`), every width
`δ_α = b^{-4w_h} ∏ R_i^{-α_i} Y^{-α_y}` lies in `(0, 1/2]` and
`2^{K+1} ∏_α ⌈4/δ_α⌉ ≤ G_h^τ` (`K` = number of monomials, bounded since the band count is). -/
theorem claim_eq9_widths (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : 3 ≤ P.natDegree) (τ : ℝ)
    (hτ : 0 < τ) :
    Regime b P (fun pr => ForBands b P pr (fun cts => ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
      ∀ hh : Fin (cts ν).H, (∀ α ∈ (cts ν).monos hh, 0 < (cts ν).dco hh α ∧
          (cts ν).dco hh α ≤ 1 / 2) ∧
        (2 : ℝ) ^ (((cts ν).monos hh).card + 1) *
          ∏ α ∈ (cts ν).monos hh, (⌈4 / (cts ν).dco hh α⌉₊ : ℝ) ≤ ((cts ν).G hh : ℝ) ^ τ)) := by
  intro m E hE a0 c0 l' ha1 ha2 hc0 hs CP hCP
  set d := P.natDegree with hdd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ P.natDegree)
  have hd0 : (0 : ℝ) < d := by linarith
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hE.1
  refine ⟨0, fun k _ _ => ?_⟩
  set Dl0 : ℝ := Dl d ⟨m, E, a0, k, CP, 0, 0⟩ with hDl0def
  have hDl0 : 0 < Dl0 := by
    rw [hDl0def]; unfold Dl lam
    have : (0 : ℝ) < (m : ℝ) ^ k := by positivity
    positivity
  set Hmax : ℕ := ⌈4 * ((d : ℝ) + 1) / Dl0⌉₊ with hHmax
  set Kmax : ℕ := d ^ Hmax * d with hKmax
  refine ⟨1, one_pos, fun η1 hη1 _ => ?_⟩
  set χ0 : ℝ := min 1 (τ / (8 * ((Kmax : ℝ) + 1) * (4 + d))) with hχ0def
  refine ⟨χ0, lt_min one_pos (by positivity), fun χ hχ hχ0 => ?_⟩
  intro ν1 bands hbands
  set pr : Prm := ⟨m, E, a0, k, CP, η1, χ⟩ with hpr
  have hχ1 : χ ≤ 1 := hχ0.le.trans (min_le_left _ _)
  have hχτ : χ ≤ τ / (8 * ((Kmax : ℝ) + 1) * (4 + d)) := hχ0.le.trans (min_le_right _ _)
  have hDl : Dl d pr = Dl0 := rfl
  have hHb : ∀ ν, ν1 ≤ ν → CP ≤ ν → 1 ≤ ν → (bands ν).H ≤ Hmax := by
    intro ν hν hCPν hν1
    obtain ⟨hH1, hbot, htop, hcont, hlen⟩ := hbands ν hν
    have tele : ∀ n, n < (bands ν).H → ∑ h ∈ Finset.range (n + 1),
        (((bands ν).top h : ℝ) - (bands ν).bot h) = (bands ν).top n - (bands ν).bot 0 := by
      intro n
      induction n with
      | zero => intro _; simp
      | succ n ih =>
        intro hn
        rw [Finset.sum_range_succ, ih (by omega), hcont n (by omega)]
        ring
    have hsum := tele ((bands ν).H - 1) (by omega)
    rw [show (bands ν).H - 1 + 1 = (bands ν).H by omega, htop, hbot] at hsum
    have hlow : ∀ h ∈ Finset.range (bands ν).H,
        Dl P.natDegree pr * ν / 4 ≤ ((bands ν).top h : ℝ) - (bands ν).bot h :=
      fun h hh => (hlen h (Finset.mem_range.1 hh)).1
    have hcn := Finset.card_nsmul_le_sum _ _ _ hlow
    rw [Finset.card_range, nsmul_eq_mul, hsum] at hcn
    have hνr : (1 : ℝ) ≤ ν := by exact_mod_cast hν1
    have hCPr : (CP : ℝ) ≤ ν := by exact_mod_cast hCPν
    have hA : (0 : ℝ) ≤ ((2 * Aex ν : ℕ) : ℝ) := by positivity
    push_cast at hcn hA
    rw [show Dl P.natDegree pr = Dl0 from rfl] at hcn
    have key : ((bands ν).H : ℝ) * (Dl0 * ν) ≤ 4 * (((d : ℝ) + 1) * ν) := by
      nlinarith
    have hle : ((bands ν).H : ℝ) ≤ 4 * ((d : ℝ) + 1) / Dl0 := by
      rw [le_div_iff₀ hDl0]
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
  refine ⟨max (max ν1 (max CP 1)) (max n1 (max n2 n3)), fun ν hν hh => ?_⟩
  have hν1' : ν1 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hν
  have hνCP : CP ≤ ν := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
    (le_max_left _ _))) hν
  have hνone : 1 ≤ ν := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
    (le_max_left _ _))) hν
  have hn1 : n1 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν
  have hn2 : n2 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
    (le_max_right _ _))) hν
  have hn3 : n3 ≤ ν := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
    (le_max_right _ _))) hν
  set ct : Ctx := ⟨b, P, pr, ν, bands ν⟩ with hct
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have hb0 : (0 : ℝ) < b := by linarith
  set X : ℝ := (b : ℝ) ^ ν with hXdef
  have hX1 : (1 : ℝ) ≤ X := one_le_pow₀ hb1.le
  have hX0 : (0 : ℝ) < X := by linarith
  have hXr : ct.Xr = X := rfl
  have hH : ct.H ≤ Hmax := hHb ν hν1' hνCP hνone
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
            · simp only [Finset.card_range]; exact le_rfl
            · simp; omega
        _ = d ^ ct.H := by simp
        _ ≤ d ^ Hmax := Nat.pow_le_pow_right (by omega) hH
    exact Nat.mul_le_mul_right _ this
  -- widths
  have hdco : ∀ α ∈ ct.monos hh, X ^ (-(cχ * η)) ≤ ct.dco hh α ∧ ct.dco hh α ≤ 1 / 2 := by
    intro α hα
    unfold Ctx.monos at hα
    simp only [Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset] at hα
    obtain ⟨⟨hα1, hα2⟩, hαs⟩ := hα
    have hαz : ∀ h : Fin ct.H, α.1 h ≠ 0 → hh < h := by
      intro h hne
      have := hα1 h
      by_contra hlt
      rw [if_neg hlt, Finset.mem_singleton] at this
      exact hne this
    have e1 : (b : ℝ) ^ (-(4 * ct.wd hh)) = X ^ (-(4 * χ * η)) := by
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
        have hcd : ct.d = d := rfl
        have := hαs; rw [hcd] at this; omega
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

/-- (b) INT (3) for tent-weighted draw sums: off the exceptional set (7) the conditional mean
under any draw law (8) of band `h` is power-small. Proved from the tent expansion
`claim_eq9_tentsum'`, the normalizer `claim_eq9_normalizer`, the Weyl step `claim_eq9_weylstep`
and the sizes `claim_eq9_widths`. -/
theorem claim_eq9_tweyl (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : 3 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) :
    Regime b P (fun pr => ForBands b P pr (fun cts => ∃ θ : ℝ, 0 < θ ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ (hh : Fin (cts ν).H) (M p : ℕ) (c z k : ℤ),
        ¬ claim_eq9_exc (cts ν) hh M z k →
        claim_eq9_tsum (cts ν) hh M p c z ((k : ℝ) / ((cts ν).b : ℝ) ^ (cts ν).B)
          ≤ C * (cts ν).Xr ^ (-θ))) := by
  obtain ⟨Cw, Kw, hCw, hKw, HW⟩ := claim_eq9_weylstep P hd
  set τ : ℝ := 1 / (400 * (Kw + 1)) with hτdef
  have hτ : 0 < τ := by positivity
  have hτK : 2 * τ * Kw ≤ 1 / 100 := by
    rw [hτdef, show 2 * (1 / (400 * (Kw + 1))) * Kw = Kw / (200 * (Kw + 1)) by field_simp; ring,
      div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  refine regime_mono b P (regime_and (claim_eq9_basic2 b P)
    (regime_and (claim_eq9_widths b hb P hd τ hτ) (claim_L_growth b hb P hd))) ?_
  rintro pr ⟨⟨hη, hη', hχ, hχ1⟩, hwid, hLg⟩ ν1 bands hbands
  obtain ⟨νw, HWd⟩ := hwid ν1 bands hbands
  obtain ⟨θY, hθY, νY, HY⟩ := hLg ν1 bands hbands 1 one_pos
  -- G large
  obtain ⟨n1, H1⟩ := claim_eq9_tend b hb (θY / 4) (by positivity) (max 2 ((Cw + 1) ^ (25 : ℕ)))
  obtain ⟨n2, H2⟩ := claim_eq9_tend b hb (θY / 4) (by positivity) (2 ^ (1 / (2 * τ)) + 2)
  obtain ⟨n3, H3⟩ := claim_eq9_tend b hb (θY / 4) (by positivity) 2
  refine ⟨τ * (θY / 4), by positivity, 1, by norm_num, max (max νw νY) (max (max n1 n2) (max n3 1)),
    fun ν hν hh M p c z k hexc => ?_⟩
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
  set ct : Ctx := ⟨b, P, pr, ν, bands ν⟩ with hct
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  set X : ℝ := (b : ℝ) ^ ν with hXdef
  have hX1' : (1 : ℝ) < X := one_lt_pow₀ hb1 (by omega)
  have hX1 : (1 : ℝ) ≤ X := hX1'.le
  have hX0 : (0 : ℝ) < X := by linarith
  -- lower bound for G
  have hY : X ^ θY ≤ (ct.Y : ℝ) := by
    have h1 := HY ν hνY
    have h2 := claim_eq9_L_le_Y ct hb
    have h3 : 1 < X ^ θY := Real.one_lt_rpow hX1' hθY
    by_contra hlt
    push_neg at hlt
    have : max 1 (ct.Y : ℝ) < X ^ θY := max_lt h3 hlt
    have : (ct.L 1 : ℝ) ≤ max 1 (ct.Y : ℝ) := h2
    linarith
  have hθη : θY ≤ ct.η hh := by
    have hηH : ct.η ct.H ≤ ct.η hh := by
      unfold Ctx.η
      have : ct.pr.χ ^ (2 * ct.H) ≤ ct.pr.χ ^ (2 * (hh : ℕ)) :=
        pow_le_pow_of_le_one hχ.le hχ1 (by have := hh.2; change (hh : ℕ) < ct.H at this; omega)
      exact mul_le_mul_of_nonneg_right this hη.le
    have hYle : (ct.Y : ℝ) ≤ X ^ ct.η ct.H := by
      show ((⌊X ^ ct.η ct.H⌋₊ : ℕ) : ℝ) ≤ X ^ ct.η ct.H
      exact Nat.floor_le (by positivity)
    have : X ^ θY ≤ X ^ ct.η ct.H := hY.trans hYle
    have := (Real.rpow_le_rpow_left_iff hX1').1 this
    linarith
  set Gn := ct.G hh with hGn
  have hGX : X ^ (θY / 4) ≤ (Gn : ℝ) := by
    have e1 : X ^ (θY / 2) ≤ X ^ (ct.η hh / 2) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
    have e2 : X ^ (ct.η hh / 2) - 1 < (Gn : ℝ) := Nat.sub_one_lt_floor _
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
  set κ : ℝ := (k : ℝ) / (b : ℝ) ^ ct.B with hκ
  set q : ℤ := ct.q hh M with hq
  have hweyl : ∀ θ : ℝ, ‖∑ t ∈ Finset.range Gn,
      Spec.e (κ * (((derivative P).eval (z - q * t) : ℤ) : ℝ) + θ * t)‖ ≤ Gn / T := by
    intro θ
    refine (HW Gn T κ z q hT2 ((hCT.trans hG05)) ?_ θ).le
    intro v hv1 hvC
    unfold claim_eq9_exc at hexc
    push_neg at hexc
    have h1 := hexc v hv1 (hvC.trans hCT)
    have e : (v : ℝ) * k * (ct.q hh M : ℝ) ^ 2 *
        (((hasseDeriv 2 (derivative ct.P)).eval z : ℤ) : ℝ) / (ct.b : ℝ) ^ ct.B =
        v * (κ * (q : ℝ) ^ 2 * (((hasseDeriv 2 (derivative P)).eval z : ℤ) : ℝ)) := by
      rw [hκ, hq]; ring
    rw [e] at h1
    refine lt_of_le_of_lt ?_ h1
    rw [div_le_iff₀ (by positivity), ← Real.rpow_natCast, ← Real.rpow_add hGpos]
    calc Cw * T ^ Kw ≤ (Gn : ℝ) ^ (0.05 : ℝ) := hCT
      _ ≤ (Gn : ℝ) ^ ((-(1.9 : ℝ)) + ((2 : ℕ) : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  -- sizes
  obtain ⟨hδ, hPw⟩ := HWd ν hνw hh
  set S := ct.monos hh with hS
  set w : ℕ → ℝ := fun t => ∏ α ∈ S, max 0 (1 - dist1 (ct.fco hh M p c α * t) / ct.dco hh α)
    with hw
  have hnorm := claim_eq9_normalizer S Gn hG1n (fun α => ct.fco hh M p c α) (fun α => ct.dco hh α)
    (fun α hα => ⟨(hδ α hα).1, by linarith [(hδ α hα).2]⟩)
  have htent := claim_eq9_tentsum' S Gn (fun α => ct.fco hh M p c α) (fun α => ct.dco hh α) hδ
    (fun t => κ * (((derivative P).eval (z - q * t) : ℤ) : ℝ)) (Gn / T) hweyl
  set Z : ℝ := ∑ t ∈ Finset.range Gn, w t with hZ
  set W : ℝ := (2 : ℝ) ^ (S.card + 1) * ∏ α ∈ S, (⌈4 / ct.dco hh α⌉₊ : ℝ) with hW
  have hW0 : 0 < W := by
    rw [hW]
    refine mul_pos (by positivity) (Finset.prod_pos fun α hα => ?_)
    have := (hδ α hα).1
    exact_mod_cast Nat.ceil_pos.2 (by positivity)
  have hZpos : 0 < Z := by
    have : (Gn : ℝ) ≤ W * Z := hnorm
    by_contra h0; push_neg at h0; nlinarith
  have heq : claim_eq9_tsum ct hh M p c z κ =
      Z⁻¹ * ‖∑ t ∈ Finset.range Gn, ((w t : ℝ) : ℂ) *
        Spec.e (κ * (((derivative P).eval (z - q * t) : ℤ) : ℝ))‖ := by
    unfold claim_eq9_tsum
    rw [← abs_of_pos (inv_pos.2 hZpos), ← Real.norm_eq_abs, ← Complex.norm_real, ← norm_mul,
      Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [Ctx.dlaw, Ctx.dwt, hw, hZ, hGn, hq]
    push_cast
    ring
  change claim_eq9_tsum ct hh M p c z κ ≤ 1 * X ^ (-(τ * (θY / 4)))
  rw [heq, one_mul]
  have hfin : Z⁻¹ * ‖∑ t ∈ Finset.range Gn, ((w t : ℝ) : ℂ) *
      Spec.e (κ * (((derivative P).eval (z - q * t) : ℤ) : ℝ))‖ ≤ (Gn : ℝ) ^ (-τ) := by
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


/-- (c1) transfer of a test on `(z_0, M)` (Section 5: `claim_stability` with the shift
`∑ q_h u_h`), keeping the joint law of `(x, M)`. -/
theorem claim_eq9_transferM (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : 3 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) :
    Regime b P (fun pr => ForBands b P pr (fun cts => ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ F : ℤ → ℕ → Prop,
        ∑ x ∈ Finset.Ico (cts ν).Xn (2 * (cts ν).Xn), ∑ M ∈ (cts ν).Mset, ∑ u ∈ (cts ν).ubox,
          (if F ((x : ℤ) + ∑ h : Fin (cts ν).H, (cts ν).q h M * (u h : ℤ)) M then 0
            else (cts ν).jw x M * ∏ h : Fin (cts ν).H, (((cts ν).R h : ℝ))⁻¹)
        ≤ (∑ x ∈ Finset.range (4 * (cts ν).Xn), ∑ M ∈ (cts ν).Mset,
            (if F (x : ℤ) M then 0 else (cts ν).jw x M)) + C * (cts ν).Xr ^ (-c))) := by
  refine regime_mono b P (regime_and (claim_eq9_basic3 b P hd)
    (regime_and (claim_stability b hb P hd hlead) (claim_mass b hb P hd hlead))) ?_
  rintro pr ⟨⟨hη, hηΔ, hχ, hχ1⟩, hst, hms⟩ ν1 bands hbands
  obtain ⟨c2, hc2, C2, hC2, ν2, H2⟩ := hst ν1 bands hbands
  obtain ⟨cm, hcm, Cm, hCm, νm, Hm⟩ := hms ν1 bands hbands
  refine ⟨min c2 cm, lt_min hc2 hcm, C2 + Cm, by positivity, max ν2 νm, fun ν hν F => ?_⟩
  set ct : Ctx := ⟨b, P, pr, ν, bands ν⟩ with hct
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
  have hX1 : 1 ≤ ct.Xr := one_le_pow₀ hb1
  have hX0 : 0 ≤ ct.Xr := by linarith
  have hZ0 : 0 ≤ ct.Z 1 := ct.Z_nonneg 1
  set D : ℝ := 4 * (ct.Xn : ℝ) * ct.Mset.card with hD
  have hD0 : 0 ≤ D := by positivity
  have hjw : ∀ (x : ℤ) M, ct.jw x M = ct.Wext 1 x M / ct.Z 1 / D := fun x M => rfl
  have hW0 : ∀ (x : ℤ) M, 0 ≤ ct.Wext 1 x M := by
    intro x M
    unfold Ctx.Wext
    split_ifs
    · unfold Ctx.W
      refine Finset.prod_nonneg fun τ _ => ?_
      unfold ptent
      have : 0 ≤ 1 * ct.sig τ := by unfold Ctx.sig Ctx.Xr; positivity
      exact mul_nonneg (inv_nonneg.2 this) (le_max_left _ _)
    · exact le_rfl
  have hWs : ∀ (x : ℤ) M, ct.Wext 1 x M ≠ 0 → 0 ≤ x ∧ x < 4 * (ct.Xn : ℤ) := by
    intro x M h
    unfold Ctx.Wext at h
    split_ifs at h with h1
    · exact h1
    · exact absurd rfl h
  -- the error bounds
  have hstab := H2 ν (le_trans (le_max_left _ _) hν)
  set T0 : ℝ := ∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ ct.Mset,
      (if F (x : ℤ) M then 0 else ct.jw x M) with hT0
  have hT00 : 0 ≤ T0 := Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun M _ => by
    split_ifs
    · exact le_rfl
    · exact ct.jw_nonneg _ _
  set K : ℝ := T0 + (C2 + Cm) * ct.Xr ^ (-min c2 cm) with hK
  have hpow : ∀ c, min c2 cm ≤ c → ct.Xr ^ (-c) ≤ ct.Xr ^ (-min c2 cm) := fun c hc =>
    Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  -- per u
  have hper : ∀ u ∈ ct.ubox, ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ ct.Mset,
      (if F ((x : ℤ) + ∑ h : Fin ct.H, ct.q h M * (u h : ℤ)) M then 0 else ct.jw x M) ≤ K := by
    intro u hu
    set S : ℕ → ℤ := fun M => ∑ h : Fin ct.H, ct.q h M * (u h : ℤ) with hS
    -- stability with the shift u
    have hu' : ∀ (h : Fin ct.H) (M : ℕ), (|((u h : ℕ) : ℤ)| : ℝ) ≤ ((b : ℝ) ^ ν) ^ (ct.Δ / 10) := by
      intro h M
      have hR : u h < ct.R h := by
        have := Fintype.mem_piFinset.1 hu h
        simpa using this
      have e1 : ((u h : ℕ) : ℝ) ≤ ct.Xr ^ ct.η h := by
        have : ((u h : ℕ) : ℝ) < (ct.R h : ℝ) := by exact_mod_cast hR
        have h2 : (ct.R h : ℝ) ≤ ct.Xr ^ ct.η h := by
          unfold Ctx.R; exact Nat.floor_le (Real.rpow_nonneg hX0 _)
        linarith
      have hηh : ct.η h ≤ ct.Δ / 10 := by
        unfold Ctx.η
        have : ct.pr.χ ^ (2 * (h : ℕ)) ≤ 1 := pow_le_one₀ hχ.le hχ1
        have : ct.pr.χ ^ (2 * (h : ℕ)) * ct.pr.η1 ≤ ct.pr.η1 := by nlinarith
        exact this.trans hηΔ
      have e2 : ct.Xr ^ ct.η h ≤ ct.Xr ^ (ct.Δ / 10) :=
        Real.rpow_le_rpow_of_exponent_le hX1 hηh
      push_cast
      rw [abs_of_nonneg (Nat.cast_nonneg _)]
      exact e1.trans e2
    have hst' := hstab (fun h _ => ((u h : ℕ) : ℤ)) (fun _ => 0) hu' (fun _ => by
      simp only [abs_zero, Int.cast_zero]; positivity)
    simp only [mul_zero, add_zero] at hst'
    -- pointwise split
    have hsplit : ∀ (x : ℕ) M, (if F ((x : ℤ) + S M) M then 0 else ct.jw x M) ≤
        (if F ((x : ℤ) + S M) M then 0 else ct.Wext 1 ((x : ℤ) + S M) M / ct.Z 1 / D) +
        |ct.Wext 1 ((x : ℤ) + S M) M - ct.Wext 1 x M| / ct.Z 1 / D := by
      intro x M
      have hE : 0 ≤ |ct.Wext 1 ((x : ℤ) + S M) M - ct.Wext 1 x M| / ct.Z 1 / D := by positivity
      split_ifs
      · linarith
      · rw [hjw, ← add_div, ← add_div]
        refine div_le_div_of_nonneg_right (div_le_div_of_nonneg_right ?_ hZ0) hD0
        have := le_abs_self (ct.Wext 1 x M - ct.Wext 1 ((x : ℤ) + S M) M)
        rw [abs_sub_comm] at this
        linarith
    -- main part
    have hmain : ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ ct.Mset,
        (if F ((x : ℤ) + S M) M then 0 else ct.Wext 1 ((x : ℤ) + S M) M / ct.Z 1 / D)
        ≤ T0 + Cm * ct.Xr ^ (-cm) := by
      rw [Finset.sum_comm]
      have h1 : ∀ M ∈ ct.Mset, ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn),
          (if F ((x : ℤ) + S M) M then 0 else ct.Wext 1 ((x : ℤ) + S M) M / ct.Z 1 / D)
          ≤ ∑ x ∈ Finset.range (4 * ct.Xn), (if F (x : ℤ) M then 0 else ct.jw x M) := by
        intro M _
        refine claim_eq9_shift _ (S M) (4 * ct.Xn)
          (fun z => if F z M then 0 else ct.Wext 1 z M / ct.Z 1 / D) (fun z => ?_) (fun z hz => ?_)
        · split_ifs
          · exact le_rfl
          · exact div_nonneg (div_nonneg (hW0 _ _) hZ0) hD0
        · split_ifs at hz with hF
          · exact absurd rfl hz
          · have : ct.Wext 1 z M ≠ 0 := by
              intro h0; apply hz; rw [h0]; simp
            have := hWs z M this
            exact ⟨this.1, by exact_mod_cast this.2⟩
      refine (Finset.sum_le_sum h1).trans ?_
      rw [Finset.sum_comm]
      have : 0 ≤ Cm * ct.Xr ^ (-cm) := by positivity
      linarith
    -- error part
    have herr : ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ ct.Mset,
        |ct.Wext 1 ((x : ℤ) + S M) M - ct.Wext 1 x M| / ct.Z 1 / D ≤ C2 * ct.Xr ^ (-c2) := by
      refine le_trans ?_ hst'
      have hinj : Set.InjOn (fun x : ℕ => (x : ℤ)) ((Finset.Ico ct.Xn (2 * ct.Xn) : Finset ℕ) : Set ℕ) := by
        intro x _ y _ h; simpa using h
      rw [← Finset.sum_image (f := fun z : ℤ => ∑ M ∈ ct.Mset,
        |ct.Wext 1 (z + S M) M - ct.Wext 1 z M| / ct.Z 1 / D) hinj]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun z _ _ =>
        Finset.sum_nonneg fun M _ => by positivity)
      intro z hz
      simp only [Finset.mem_image, Finset.mem_Ico] at hz
      obtain ⟨x, ⟨h1, h2⟩, rfl⟩ := hz
      rw [Finset.mem_Ico]
      change -(ct.Xn : ℤ) ≤ (x : ℤ) ∧ (x : ℤ) < 5 * (ct.Xn : ℤ)
      constructor <;> omega
    calc ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ ct.Mset,
          (if F ((x : ℤ) + S M) M then 0 else ct.jw x M)
        ≤ ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ ct.Mset,
          ((if F ((x : ℤ) + S M) M then 0 else ct.Wext 1 ((x : ℤ) + S M) M / ct.Z 1 / D) +
            |ct.Wext 1 ((x : ℤ) + S M) M - ct.Wext 1 x M| / ct.Z 1 / D) :=
          Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun M _ => hsplit x M
      _ = _ + _ := by simp only [Finset.sum_add_distrib]
      _ ≤ _ := add_le_add hmain herr
      _ ≤ K := by
          rw [hK]
          have a1 := mul_le_mul_of_nonneg_left (hpow cm (min_le_right _ _)) hCm
          have a2 := mul_le_mul_of_nonneg_left (hpow c2 (min_le_left _ _)) hC2
          nlinarith
  -- average over u
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  have hsumu : ∑ u ∈ ct.ubox, ∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹ ≤ 1 := by
    unfold Ctx.ubox
    rw [← Finset.prod_univ_sum (ι := Fin ct.H) (fun h => Finset.range (ct.R h))
      (fun h (_ : ℕ) => ((ct.R h : ℝ))⁻¹)]
    refine Finset.prod_le_one₀ (fun h _ => ?_) fun h _ => ?_
    · exact Finset.sum_nonneg fun _ _ => inv_nonneg.2 (Nat.cast_nonneg _)
    · simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      by_cases h0 : (ct.R h : ℝ) = 0
      · simp [h0]
      · rw [mul_inv_cancel₀ h0]
  have hP0 : 0 ≤ ∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹ :=
    Finset.prod_nonneg fun _ _ => inv_nonneg.2 (Nat.cast_nonneg _)
  calc ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ ct.Mset, ∑ u ∈ ct.ubox,
        (if F ((x : ℤ) + ∑ h : Fin ct.H, ct.q h M * (u h : ℤ)) M then 0
          else ct.jw x M * ∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹)
      = ∑ u ∈ ct.ubox, (∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹) *
          ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ ct.Mset,
            (if F ((x : ℤ) + ∑ h : Fin ct.H, ct.q h M * (u h : ℤ)) M then 0 else ct.jw x M) := by
        refine Eq.trans (Finset.sum_congr rfl fun x _ => Finset.sum_comm) ?_
        refine Eq.trans Finset.sum_comm ?_
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun M _ => ?_
        split_ifs <;> ring
    _ ≤ ∑ u ∈ ct.ubox, (∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹) * K :=
        Finset.sum_le_sum fun u hu => mul_le_mul_of_nonneg_left (hper u hu) hP0
    _ = (∑ u ∈ ct.ubox, ∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹) * K := by rw [Finset.sum_mul]
    _ ≤ 1 * K := mul_le_mul_of_nonneg_right hsumu hK0
    _ = K := one_mul K


set_option maxHeartbeats 2000000 in
/-- `claim_eq5_scale` (IntC_claim_eq5) with the saving `c₁` quantified first: its proof already
uses `c₁ = min (1/40) (τ₀/2)`, independent of `pr` (copied proof, quantifier moved). -/
theorem claim_eq9_eq5scale (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : 3 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) :
    ∃ c1 : ℝ, 0 < c1 ∧ ∃ β0 : ℝ, 0 < β0 ∧ ∀ pr : Prm, HaightOK P.natDegree pr.m pr.E →
      lam P.natDegree ≤ pr.a0 → pr.a0 ≤ 2 * lam P.natDegree → 1 ≤ pr.k →
      10 * P.natDegree * (2 * lam P.natDegree / (pr.m : ℝ) ^ pr.k) *
          claim_eq5_cntB P.natDegree pr.m pr.E pr.k ≤ β0 →
      ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ bd : Bands,
        BandsOK P pr ν bd → 1 ≤ (Ctx.mk b P pr ν bd).Z 1 →
        ∀ h < (Ctx.mk b P pr ν bd).H, ∀ v : ℤ, v ≠ 0 →
        (|v| : ℝ) ≤ ((b : ℝ) ^ ν) ^ (0.01 : ℝ) →
        ‖∑ x ∈ Finset.range (4 * (Ctx.mk b P pr ν bd).Xn), ∑ M ∈ (Ctx.mk b P pr ν bd).Mset,
            ((Ctx.mk b P pr ν bd).jw x M : ℂ) *
            Spec.e (v * ((Ctx.mk b P pr ν bd).q h M : ℝ) ^ 2 *
              (((hasseDeriv 2 (derivative P)).eval (x : ℤ) : ℤ) : ℝ) /
                (b : ℝ) ^ (Ctx.mk b P pr ν bd).B)‖
          ≤ C * ((b : ℝ) ^ ν) ^ (-c1) := by
  obtain ⟨τ0, hτ0, Hmode⟩ := claim_eq5_mode b hb P hd hlead
  refine ⟨min (1 / 40) (τ0 / 2), by positivity, min (τ0 / 2) (1 / 40), by positivity, ?_⟩
  intro pr hE ha1 ha2 hk hβ
  obtain ⟨νm, Hm⟩ := Hmode pr hE ha1 ha2
  set β0 : ℝ := min (τ0 / 2) (1 / 40) with hβ0def
  have hβ0a : β0 ≤ τ0 / 2 := min_le_left _ _
  have hβ0b : β0 ≤ 1 / 40 := min_le_right _ _
  have hβ00 : 0 < β0 := by positivity
  set d := P.natDegree with hdd
  set Δ : ℝ := 2 * lam d / (pr.m : ℝ) ^ pr.k with hΔ
  set cB := claim_eq5_cntB d pr.m pr.E pr.k with hcB
  have hm : 1 ≤ pr.m := hE.1
  have hcB1 : 1 ≤ cB := claim_eq5_cntB_one d pr.m pr.E pr.k (by omega) hE.2.2.1
  have hΔ0 : 0 < Δ := by
    rw [hΔ]; unfold lam
    have : (0 : ℝ) < pr.m := by exact_mod_cast hm
    have : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
    positivity
  have hdΔ : 10 * d * Δ ≤ β0 := by
    have : 10 * (d : ℝ) * Δ * 1 ≤ 10 * d * Δ * cB :=
      mul_le_mul_of_nonneg_left hcB1 (by positivity)
    linarith
  obtain ⟨ν1, hν1⟩ := claim_eq5_large b hb (20 * Δ) (by positivity) 2
  obtain ⟨ν2, hν2⟩ := claim_eq5_large b hb (1 / 10) (by norm_num) 2
  refine ⟨2 * cB + 1, by positivity,
    max νm (max ν1 (max ν2 2)), ?_⟩
  intro ν hν bd hB hZ h hh v hv0 hv
  have hνm : νm ≤ ν := le_trans (le_max_left _ _) hν
  have hν1' : ν1 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν
  have hν2' : ν2 ≤ ν := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_max_right _ _)) hν
  have hν3 : 2 ≤ ν := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
    (le_max_right _ _)) hν
  set ct : Ctx := ⟨b, P, pr, ν, bd⟩ with hct
  set X : ℝ := (b : ℝ) ^ ν with hX
  have hX1 : 1 ≤ X := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ b))
  have hX0 : 0 < X := by linarith
  have hXΔ : 2 ≤ X ^ (20 * Δ) := hν1 ν hν1'
  have hX10 : 2 ≤ X ^ (1 / 10 : ℝ) := hν2 ν hν2'
  have hcard : ((ct.active.card : ℕ) : ℝ) ≤ cB := claim_eq5_count b P pr ν bd hE ha1 ha2 hν3 hB hd
  -- exponents of the tents
  set ex : ct.active → ℝ := fun τ => 10 * ((τ.1.1 : ℝ) + τ.1.2.1) * Δ with hex
  have hex1 : ∀ τ : ct.active, 20 * Δ ≤ ex τ ∧ ex τ ≤ 10 * d * Δ := by
    intro τ
    obtain ⟨h1, h2⟩ := claim_eq5_active_rj ct τ.1 τ.2
    have h1' : (2 : ℝ) ≤ τ.1.1 := by exact_mod_cast h1
    have h2' : (τ.1.1 : ℝ) + τ.1.2.1 ≤ d := by exact_mod_cast h2
    have h3 : (0 : ℝ) ≤ τ.1.2.1 := Nat.cast_nonneg _
    constructor
    · simp only [hex]; nlinarith
    · simp only [hex]; nlinarith
  set σ : ct.active → ℝ := fun τ => 1 * ct.sig τ.1 with hσ
  have hσe : ∀ τ : ct.active, σ τ = X ^ (-(ex τ)) := fun τ => by
    simp only [hσ, one_mul]; rfl
  have hσ0 : ∀ τ, 0 < σ τ := fun τ => by rw [hσe]; exact Real.rpow_pos_of_pos hX0 _
  have hσinv : ∀ τ, (σ τ)⁻¹ = X ^ (ex τ) := fun τ => by
    rw [hσe, Real.rpow_neg hX0.le, inv_inv]
  have hσ1 : ∀ τ, σ τ ≤ 1 / 2 := fun τ => by
    have h2 : 2 ≤ X ^ (ex τ) :=
      hXΔ.trans (Real.rpow_le_rpow_of_exponent_le hX1 (hex1 τ).1)
    have := hσinv τ
    have hp := hσ0 τ
    rw [← this] at h2
    rw [le_div_iff₀ (by norm_num)]
    have : σ τ * (σ τ)⁻¹ = 1 := mul_inv_cancel₀ hp.ne'
    nlinarith
  have hσle : ∀ τ, (σ τ)⁻¹ ≤ X ^ β0 := fun τ => by
    rw [hσinv]
    exact Real.rpow_le_rpow_of_exponent_le hX1 ((hex1 τ).2.trans
      (by have : (10 * d * Δ) ≤ β0 := hdΔ; linarith))
  -- the product of all inverse widths
  have hprod : ∏ τ, (σ τ)⁻¹ ≤ X ^ β0 := by
    simp_rw [hσinv]
    rw [← Real.rpow_sum_of_pos hX0]
    apply Real.rpow_le_rpow_of_exponent_le hX1
    calc ∑ τ, ex τ ≤ ∑ _τ : ct.active, 10 * (d : ℝ) * Δ :=
          Finset.sum_le_sum fun τ _ => (hex1 τ).2
      _ = (ct.active.card : ℝ) * (10 * d * Δ) := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_coe]
      _ ≤ cB * (10 * d * Δ) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ ≤ β0 := by linarith
  have hsumsq : ∑ τ, (σ τ)⁻¹ ^ 2 ≤ cB * (X ^ β0) ^ 2 := by
    calc ∑ τ, (σ τ)⁻¹ ^ 2 ≤ ∑ _τ : ct.active, (X ^ β0) ^ 2 :=
          Finset.sum_le_sum fun τ _ =>
            pow_le_pow_left₀ (inv_nonneg.2 (hσ0 τ).le) (hσle τ) 2
      _ = (ct.active.card : ℝ) * (X ^ β0) ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_coe]
      _ ≤ cB * (X ^ β0) ^ 2 := mul_le_mul_of_nonneg_right hcard (by positivity)
  -- truncation level
  set N : ℕ := ⌊X ^ (1 / 10 : ℝ)⌋₊ with hN
  have hNlt : X ^ (1 / 10 : ℝ) < N + 1 := Nat.lt_floor_add_one _
  have hNle : (N : ℝ) ≤ X ^ (1 / 10 : ℝ) := Nat.floor_le (by positivity)
  have hN1 : 1 ≤ N := by
    have : (1 : ℝ) < N + 1 := by linarith
    have : (0 : ℝ) < N := by linarith
    exact_mod_cast this
  have hNinv : (1 : ℝ) / N ≤ 2 * X ^ (-(1 / 10 : ℝ)) := by
    rw [Real.rpow_neg hX0.le, div_le_iff₀ (by exact_mod_cast hN1)]
    have hp : 0 < X ^ (1 / 10 : ℝ) := by positivity
    rw [mul_assoc, mul_comm, mul_assoc]
    have : X ^ (1 / 10 : ℝ) ≤ 2 * N := by linarith
    calc (1 : ℝ) = (X ^ (1 / 10 : ℝ))⁻¹ * X ^ (1 / 10 : ℝ) := by field_simp
      _ ≤ (X ^ (1 / 10 : ℝ))⁻¹ * (2 * N) := by gcongr
      _ = _ := by ring
  set eb : ℝ := (∑ τ, (σ τ)⁻¹ ^ 2) / N * ∏ τ, (σ τ)⁻¹ with heb
  have heb : eb ≤ 2 * cB * X ^ (-(1 / 40 : ℝ)) := by
    have e1 : eb ≤ (cB * (X ^ β0) ^ 2) * (2 * X ^ (-(1 / 10 : ℝ))) * X ^ β0 := by
      rw [heb, div_eq_mul_one_div]
      apply mul_le_mul _ hprod (Finset.prod_nonneg fun τ _ => (inv_nonneg.2 (hσ0 τ).le))
        (by positivity)
      exact mul_le_mul hsumsq hNinv (by positivity) (by positivity)
    have e2 : (X ^ β0) ^ 2 * X ^ (-(1 / 10 : ℝ)) * X ^ β0 ≤ X ^ (-(1 / 40 : ℝ)) := by
      rw [sq, ← Real.rpow_add hX0, ← Real.rpow_add hX0, ← Real.rpow_add hX0]
      exact Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
    calc eb ≤ _ := e1
      _ = 2 * cB * ((X ^ β0) ^ 2 * X ^ (-(1 / 10 : ℝ)) * X ^ β0) := by ring
      _ ≤ 2 * cB * X ^ (-(1 / 40 : ℝ)) := by gcongr
  -- the Fourier expansion at each point
  set box := Fintype.piFinset (fun _ : ct.active => Finset.Icc (-(N : ℤ)) N) with hbox
  set a : (ct.active → ℤ) → ℝ := fun n => ∏ τ, ptentCoeff (σ τ) (n τ) with ha
  have ha0 : ∀ n, 0 ≤ a n := fun n => Finset.prod_nonneg fun τ _ => ptentCoeff_nonneg _ _
  have hmass : ∑ n ∈ box, a n ≤ X ^ β0 := (claim_eq5_mass σ hσ0 hσ1 N).trans hprod
  set Tr : ℤ → ℕ → ℂ := fun x M =>
    ∑ n ∈ box, (a n : ℂ) * Spec.e (∑ τ : ct.active, (n τ : ℝ) * ct.phi τ.1 x M) with hTr
  have hW : ∀ (x : ℤ) (M : ℕ), ‖((ct.W 1 x M : ℝ) : ℂ) - Tr x M‖ ≤ eb := by
    intro x M
    have hWp : ct.W 1 x M = ∏ τ : ct.active, ptent (σ τ) (ct.phi τ.1 x M) := by
      unfold Ctx.W
      rw [← Finset.prod_coe_sort]
    rw [hWp]
    exact claim_eq5_trunc σ (fun τ => ct.phi τ.1 x M) hσ0 hσ1 N hN1
  -- the modes
  have hnb : ∀ n ∈ box, ∀ τ, (|n τ| : ℝ) ≤ X ^ (1 / 10 : ℝ) := by
    intro n hn τ
    have := Fintype.mem_piFinset.1 hn τ
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 this
    have : |n τ| ≤ (N : ℤ) := abs_le.2 ⟨h1, h2⟩
    have : (|n τ| : ℝ) ≤ (N : ℝ) := by exact_mod_cast this
    linarith
  set K : ℝ := ((4 * ct.Xn : ℕ) : ℝ) * (ct.Mset.card : ℝ) with hK
  have hK0 : 0 ≤ K := by positivity
  have hmode : ∀ n ∈ box, ‖∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ ct.Mset,
      Spec.e (∑ τ : ct.active, (n τ : ℝ) * ct.phi τ.1 x M + claim_eq5_psi ct h v x M)‖
      ≤ K * X ^ (-τ0) := fun n hn =>
    Hm ν hνm bd hB n (hnb n hn) h hh v hv0 hv
  -- the main sum
  set S : ℂ := ∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ ct.Mset,
      ((ct.W 1 x M : ℝ) : ℂ) * Spec.e (claim_eq5_psi ct h v x M) with hS
  have hsplit : S = ∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ ct.Mset,
        (((ct.W 1 x M : ℝ) : ℂ) - Tr x M) * Spec.e (claim_eq5_psi ct h v x M) +
      ∑ n ∈ box, (a n : ℂ) * ∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ ct.Mset,
        Spec.e (∑ τ : ct.active, (n τ : ℝ) * ct.phi τ.1 x M + claim_eq5_psi ct h v x M) := by
    have hTe : ∀ (x : ℤ) (M : ℕ), Tr x M * Spec.e (claim_eq5_psi ct h v x M) =
        ∑ n ∈ box, (a n : ℂ) *
          Spec.e (∑ τ : ct.active, (n τ : ℝ) * ct.phi τ.1 x M + claim_eq5_psi ct h v x M) := by
      intro x M
      rw [hTr, Finset.sum_mul]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [H4.e_add]; ring
    have h2 : ∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ ct.Mset,
        Tr x M * Spec.e (claim_eq5_psi ct h v x M) =
        ∑ n ∈ box, (a n : ℂ) * ∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ ct.Mset,
          Spec.e (∑ τ : ct.active, (n τ : ℝ) * ct.phi τ.1 x M + claim_eq5_psi ct h v x M) := by
      simp_rw [hTe, Finset.mul_sum]
      have hc : ∀ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ ct.Mset, ∑ n ∈ box, (a n : ℂ) *
            Spec.e (∑ τ : ct.active, (n τ : ℝ) * ct.phi τ.1 (x : ℤ) M +
              claim_eq5_psi ct h v (x : ℤ) M)
          = ∑ n ∈ box, ∑ M ∈ ct.Mset, (a n : ℂ) *
            Spec.e (∑ τ : ct.active, (n τ : ℝ) * ct.phi τ.1 (x : ℤ) M +
              claim_eq5_psi ct h v (x : ℤ) M) := fun x _ => Finset.sum_comm
      rw [Finset.sum_congr rfl hc]
      exact Finset.sum_comm
    rw [← h2, hS, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun M _ => ?_
    ring
  have hSb : ‖S‖ ≤ K * (2 * cB * X ^ (-(1 / 40 : ℝ))) + X ^ β0 * (K * X ^ (-τ0)) := by
    rw [hsplit]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (norm_sum_le _ _).trans ?_
      calc ∑ x ∈ Finset.range (4 * ct.Xn), ‖∑ M ∈ ct.Mset,
            (((ct.W 1 x M : ℝ) : ℂ) - Tr x M) * Spec.e (claim_eq5_psi ct h v x M)‖
          ≤ ∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ ct.Mset, eb := by
            refine Finset.sum_le_sum fun x _ => (norm_sum_le _ _).trans
              (Finset.sum_le_sum fun M _ => ?_)
            rw [norm_mul, H4.norm_e, mul_one]; exact hW x M
        _ = K * eb := by
            rw [Finset.sum_const, Finset.sum_const, Finset.card_range, hK]
            simp only [nsmul_eq_mul]; push_cast; ring
        _ ≤ K * (2 * cB * X ^ (-(1 / 40 : ℝ))) := mul_le_mul_of_nonneg_left heb hK0
    · refine (norm_sum_le _ _).trans ?_
      calc ∑ n ∈ box, ‖(a n : ℂ) * ∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ ct.Mset,
            Spec.e (∑ τ : ct.active, (n τ : ℝ) * ct.phi τ.1 x M + claim_eq5_psi ct h v x M)‖
          ≤ ∑ n ∈ box, a n * (K * X ^ (-τ0)) := by
            refine Finset.sum_le_sum fun n hn => ?_
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (ha0 n)]
            exact mul_le_mul_of_nonneg_left (hmode n hn) (ha0 n)
        _ = (∑ n ∈ box, a n) * (K * X ^ (-τ0)) := by rw [Finset.sum_mul]
        _ ≤ X ^ β0 * (K * X ^ (-τ0)) :=
            mul_le_mul_of_nonneg_right hmass (by positivity)
  -- back to the normalized weight
  have hZ0 : 0 < ct.Z 1 := by linarith
  have hgoal : ∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ ct.Mset, ((ct.jw x M : ℝ) : ℂ) *
        Spec.e (v * (ct.q h M : ℝ) ^ 2 *
          (((hasseDeriv 2 (derivative P)).eval (x : ℤ) : ℤ) : ℝ) / (b : ℝ) ^ ct.B)
      = (((ct.Z 1 * K)⁻¹ : ℝ) : ℂ) * S := by
    rw [hS, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun M _ => ?_
    have hx' : (0 : ℤ) ≤ (x : ℤ) ∧ (x : ℤ) < 4 * (ct.Xn : ℤ) := by
      have := Finset.mem_range.1 hx
      constructor
      · positivity
      · exact_mod_cast this
    have hj : ct.jw x M = ct.W 1 x M * (ct.Z 1 * K)⁻¹ := by
      unfold Ctx.jw Ctx.Wext
      rw [if_pos hx', hK]
      push_cast
      field_simp
    rw [hj]
    unfold claim_eq5_psi
    push_cast
    ring
  rw [hgoal, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hZK : (ct.Z 1 * K)⁻¹ * K ≤ 1 := by
    rcases eq_or_lt_of_le hK0 with h0 | h0
    · rw [← h0]; simp
    · rw [mul_inv, mul_assoc, inv_mul_cancel₀ h0.ne', mul_one]
      exact inv_le_one_of_one_le₀ hZ
  have hc1 : X ^ (-(1 / 40 : ℝ)) ≤ X ^ (-(min (1 / 40) (τ0 / 2))) :=
    Real.rpow_le_rpow_of_exponent_le hX1 (by
      have := min_le_left (1 / 40 : ℝ) (τ0 / 2); linarith)
  have hc2 : X ^ β0 * X ^ (-τ0) ≤ X ^ (-(min (1 / 40) (τ0 / 2))) := by
    rw [← Real.rpow_add hX0]
    exact Real.rpow_le_rpow_of_exponent_le hX1 (by
      have := min_le_right (1 / 40 : ℝ) (τ0 / 2); linarith)
  have hfin : ‖S‖ ≤ K * ((2 * cB + 1) * X ^ (-(min (1 / 40) (τ0 / 2)))) := by
    refine hSb.trans ?_
    have : K * (2 * cB * X ^ (-(1 / 40 : ℝ))) + X ^ β0 * (K * X ^ (-τ0))
        = K * (2 * cB * X ^ (-(1 / 40 : ℝ)) + X ^ β0 * X ^ (-τ0)) := by ring
    rw [this]
    apply mul_le_mul_of_nonneg_left _ hK0
    have h2cB : 0 ≤ 2 * cB := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hc1 h2cB]
  calc (ct.Z 1 * K)⁻¹ * ‖S‖ ≤ (ct.Z 1 * K)⁻¹ * (K * ((2 * cB + 1) *
          X ^ (-(min (1 / 40) (τ0 / 2))))) :=
        mul_le_mul_of_nonneg_left hfin (by positivity)
    _ = ((ct.Z 1 * K)⁻¹ * K) * ((2 * cB + 1) * X ^ (-(min (1 / 40) (τ0 / 2)))) := by ring
    _ ≤ 1 * ((2 * cB + 1) * X ^ (-(min (1 / 40) (τ0 / 2)))) :=
        mul_le_mul_of_nonneg_right hZK (by positivity)
    _ = _ := one_mul _


/-- (c2) INT eq. (5) with the order of choices of INT: the saving `c₁` is fixed after `k`
and BEFORE `η₁, χ` (INT §6 ¶1: "Fix `0 < η₁ ≪ c₂, Δ, c₁`"). The skeleton's `claim_eq5` chooses
`c₁` inside `ForBands`, i.e. after `η₁`; the union over `v ≤ G_h^{.05}` in (7) needs
`η₁ ≪ c₁`. Proved from `claim_eq9_eq5scale`, `claim_eq5_kchoice`, `claim_eq4`. -/
theorem claim_eq9_eq5u (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : 3 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) :
    ∀ m E, HaightOK P.natDegree m E → ∀ a0 c0 : ℝ, ∀ l' : ℕ,
      lam P.natDegree ≤ a0 → a0 ≤ 2 * lam P.natDegree → 0 < c0 → SepOK P.natDegree m E a0 c0 l' →
      ∀ CP, CPOK b P CP → ∃ k0 : ℕ, ∀ k, k0 ≤ k → l' ≤ k → ∃ c1 : ℝ, 0 < c1 ∧
        ∃ η0 : ℝ, 0 < η0 ∧ ∀ η1 : ℝ, 0 < η1 → η1 < η0 → ∃ χ0 : ℝ, 0 < χ0 ∧ ∀ χ : ℝ, 0 < χ →
          χ < χ0 → ForBands b P ⟨m, E, a0, k, CP, η1, χ⟩ (fun cts => ∃ C : ℝ, 0 ≤ C ∧
            ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ h < (cts ν).H, ∀ v : ℤ, v ≠ 0 →
              (|v| : ℝ) ≤ ((b : ℝ) ^ ν) ^ (0.01 : ℝ) →
              ‖∑ x ∈ Finset.range (4 * (cts ν).Xn), ∑ M ∈ (cts ν).Mset, ((cts ν).jw x M : ℂ) *
                  Spec.e (v * ((cts ν).q h M : ℝ) ^ 2 *
                    (((hasseDeriv 2 (derivative P)).eval (x : ℤ) : ℤ) : ℝ) / (b : ℝ) ^ (cts ν).B)‖
                ≤ C * ((b : ℝ) ^ ν) ^ (-c1)) := by
  intro m E hE a0 c0 l' ha1 ha2 hc0 hs CP hCP
  obtain ⟨c1, hc1, β0, hβ0, Hs⟩ := claim_eq9_eq5scale b hb P hd hlead
  obtain ⟨k1, hk1⟩ := claim_eq5_kchoice P.natDegree m E (by omega) hE β0 hβ0
  obtain ⟨k2, hk2⟩ := claim_eq4 b hb P hd hlead m E hE a0 c0 l' ha1 ha2 hc0 hs CP hCP
  refine ⟨max k1 (max k2 1), fun k hk hl => ⟨c1, hc1, ?_⟩⟩
  obtain ⟨η0, hη0, H⟩ := hk2 k (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hk) hl
  refine ⟨η0, hη0, fun η1 h1 h2 => ?_⟩
  obtain ⟨χ0, hχ0, G⟩ := H η1 h1 h2
  refine ⟨χ0, hχ0, fun χ hχ hχ' => ?_⟩
  intro ν1 bands hbands
  obtain ⟨_, _, _, _, ν0', hZ⟩ := G χ hχ hχ' ν1 bands hbands
  obtain ⟨C, hC, ν0, Hν⟩ := Hs ⟨m, E, a0, k, CP, η1, χ⟩ hE ha1 ha2
    (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hk)
    (hk1 k (le_trans (le_max_left _ _) hk))
  refine ⟨C, hC, max ν0 (max ν0' ν1), fun ν hν => ?_⟩
  exact Hν ν (le_trans (le_max_left _ _) hν) (bands ν)
    (hbands ν (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hν))
    (hZ ν (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν)).2.2

set_option maxHeartbeats 2000000 in
/-- (c) INT §7 ¶4, the exceptional set (7) has power-small mass in the `(x, M, u)`-law:
transfer by Section 5 (`claim_eq9_transferM`), union over `v ≤ G^{.05}`, the Fejér majorant
of the arc `‖·‖ ≤ G^{-1.9}` (`claim_eq9_fejer`) and (5) in the uniform form `claim_eq9_eq5u`. -/
theorem claim_eq9_excmass (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : 3 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) :
    Regime b P (fun pr => ForBands b P pr (fun cts => ∃ θ : ℝ, 0 < θ ∧ ∃ ℓ1 : ℝ, 0 < ℓ1 ∧
      ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ1 → ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
        ∀ (hh : Fin (cts ν).H) (l m : ℤ), 1 ≤ |l| → |l| ≤ ((cts ν).L ℓ : ℤ) ^ 100 → m ≠ 0 →
        (|m| : ℝ) ≤ ((cts ν).Y : ℝ) ^ (0.001 : ℝ) →
        ∑ x ∈ Finset.Ico (cts ν).Xn (2 * (cts ν).Xn), ∑ M ∈ (cts ν).Mset, ∑ u ∈ (cts ν).ubox,
          (if claim_eq9_exc (cts ν) hh M ((x : ℤ) + ∑ h : Fin (cts ν).H, (cts ν).q h M * (u h : ℤ))
              (m * l)
            then (cts ν).jw x M * ∏ h : Fin (cts ν).H, (((cts ν).R h : ℝ))⁻¹ else 0)
          ≤ C * (cts ν).Xr ^ (-θ))) := by
  intro mm E hE a0 c0 l' ha1 ha2 hc0 hs CP hCP
  obtain ⟨k1, Hk1⟩ := claim_eq9_eq5u b hb P hd hlead mm E hE a0 c0 l' ha1 ha2 hc0 hs CP hCP
  obtain ⟨k2, Hk2⟩ := regime_and (claim_eq9_basic2 b P) (regime_and (claim_eq9_transferM b hb P hd hlead)
    (regime_and (claim_mass b hb P hd hlead) (claim_L_growth b hb P hd)))
    mm E hE a0 c0 l' ha1 ha2 hc0 hs CP hCP
  refine ⟨max k1 k2, fun k hk hl => ?_⟩
  obtain ⟨c5, hc5, η5, hη5, H5⟩ := Hk1 k (le_of_max_le_left hk) hl
  obtain ⟨η6, hη6, H6⟩ := Hk2 k (le_of_max_le_right hk) hl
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
    max (max (max νt νm) (max νY ν5)) (max n2 1), fun ν hν hh l m hl1 hl2 hm hmY => ?_⟩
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
  set ct : Ctx := ⟨b, P, ⟨mm, E, a0, k, CP, η1, χ⟩, ν, bands ν⟩ with hct
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  set X : ℝ := (b : ℝ) ^ ν with hXdef
  have hX1' : (1 : ℝ) < X := one_lt_pow₀ hb1 (by omega)
  have hX1 : (1 : ℝ) ≤ X := hX1'.le
  have hX0 : (0 : ℝ) < X := by linarith
  have hrp : ∀ e1 e2 : ℝ, e1 ≤ e2 → X ^ e1 ≤ X ^ e2 := fun e1 e2 he =>
    Real.rpow_le_rpow_of_exponent_le hX1 he
  have hY : X ^ θY ≤ (ct.Y : ℝ) := by
    have h1 := HY ν hνY
    have h2 := claim_eq9_L_le_Y ct hb
    have h3 : 1 < X ^ θY := Real.one_lt_rpow hX1' hθY
    by_contra hlt
    push_neg at hlt
    have : max 1 (ct.Y : ℝ) < X ^ θY := max_lt h3 hlt
    have : (ct.L 1 : ℝ) ≤ max 1 (ct.Y : ℝ) := h2
    linarith
  have hηH1 : ct.η ct.H ≤ η1 := by
    show χ ^ (2 * ct.H) * η1 ≤ η1
    have : χ ^ (2 * ct.H) ≤ 1 := pow_le_one₀ hχ.le hχ1
    nlinarith
  have hθη : θY ≤ ct.η hh := by
    have hηH : ct.η ct.H ≤ ct.η hh := by
      show χ ^ (2 * ct.H) * η1 ≤ χ ^ (2 * (hh : ℕ)) * η1
      have : χ ^ (2 * ct.H) ≤ χ ^ (2 * (hh : ℕ)) :=
        pow_le_pow_of_le_one hχ.le hχ1 (by have := hh.2; change (hh : ℕ) < ct.H at this; omega)
      exact mul_le_mul_of_nonneg_right this hη.le
    have hYle : (ct.Y : ℝ) ≤ X ^ ct.η ct.H := by
      show ((⌊X ^ ct.η ct.H⌋₊ : ℕ) : ℝ) ≤ X ^ ct.η ct.H
      exact Nat.floor_le (by positivity)
    have : X ^ θY ≤ X ^ ct.η ct.H := hY.trans hYle
    have := (Real.rpow_le_rpow_left_iff hX1').1 this
    linarith
  set η := ct.η hh with hηdef
  have hη1' : η ≤ η1 := by
    show χ ^ (2 * (hh : ℕ)) * η1 ≤ η1
    have : χ ^ (2 * (hh : ℕ)) ≤ 1 := pow_le_one₀ hχ.le hχ1
    nlinarith
  set Gn := ct.G hh with hGn
  have hGX : X ^ (θY / 4) ≤ (Gn : ℝ) := by
    have e1 : X ^ (θY / 2) ≤ X ^ (η / 2) := hrp _ _ (by linarith)
    have e2 : X ^ (η / 2) - 1 < (Gn : ℝ) := Nat.sub_one_lt_floor _
    have e3 : X ^ (θY / 2) = X ^ (θY / 4) * X ^ (θY / 4) := by rw [← Real.rpow_add hX0]; ring_nf
    have e4 := H2 ν hn2'
    nlinarith
  have hG16 : (16 : ℝ) ≤ Gn := (H2 ν hn2').trans hGX
  have hGpos : (0 : ℝ) < Gn := by linarith
  have hGup : (Gn : ℝ) ≤ X ^ (η / 2) := by
    show ((⌊X ^ (ct.η hh / 2)⌋₊ : ℕ) : ℝ) ≤ X ^ (η / 2)
    exact Nat.floor_le (by positivity)
  set kk : ℤ := m * l with hkk
  set δ : ℝ := (Gn : ℝ) ^ (-(1.9 : ℝ)) with hδdef
  set V : ℕ := ⌊(Gn : ℝ) ^ (0.05 : ℝ)⌋₊ with hV
  set θv : ℕ → ℕ → ℕ → ℝ := fun v x M => v * kk * (ct.q hh M : ℝ) ^ 2 *
    (((hasseDeriv 2 (derivative ct.P)).eval (x : ℤ) : ℤ) : ℝ) / (ct.b : ℝ) ^ ct.B with hθv
  have hjw0 : ∀ (x : ℤ) M, 0 ≤ ct.jw x M := fun x M => ct.jw_nonneg x M
  -- step 1: transfer
  have ht := Ht ν hνt (fun z M => ¬ claim_eq9_exc ct hh M z kk)
  simp only [ite_not] at ht
  -- step 2: union over v
  have hunion : ∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ ct.Mset,
      (if claim_eq9_exc ct hh M (x : ℤ) kk then ct.jw x M else 0) ≤
      ∑ v ∈ Finset.Icc 1 V, ∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ ct.Mset,
        (if dist1 (θv v x M) ≤ δ then ct.jw x M else 0) := by
    rw [Finset.sum_comm (s := Finset.Icc 1 V)]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [Finset.sum_comm (s := Finset.Icc 1 V)]
    refine Finset.sum_le_sum fun M _ => ?_
    have hnn : ∀ v ∈ Finset.Icc 1 V, 0 ≤ (if dist1 (θv v x M) ≤ δ then ct.jw x M else 0) :=
      fun v _ => by split_ifs <;> [exact hjw0 _ _; exact le_rfl]
    split_ifs with hex
    · obtain ⟨v, hv1, hvG, hdv⟩ := hex
      have hvV : v ∈ Finset.Icc 1 V := Finset.mem_Icc.2 ⟨hv1, Nat.le_floor hvG⟩
      refine le_trans ?_ (Finset.single_le_sum hnn hvV)
      have : dist1 (θv v x M) ≤ δ := by simpa [hθv] using hdv
      rw [if_pos this]
    · exact Finset.sum_nonneg hnn
  -- the mass
  have hW : ∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ ct.Mset, ct.jw x M ≤ 1 + Cm := by
    have hm1 := (Hm ν hνm).1
    have hXc : X ^ (-cm) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hX1 (by linarith)
    have := le_abs_self (∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ ct.Mset, ct.jw x M - 1)
    have : Cm * X ^ (-cm) ≤ Cm := mul_le_of_le_one_right hCm hXc
    have hm1' : |∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ ct.Mset, ct.jw x M - 1|
        ≤ Cm * X ^ (-cm) := hm1
    linarith
  -- size of the multipliers
  have hk : (|kk| : ℝ) ≤ X ^ (0.101 * η1) := by
    have hYa : (ct.Y : ℝ) ≤ X ^ η1 := by
      have : (ct.Y : ℝ) ≤ X ^ ct.η ct.H := by
        show ((⌊X ^ ct.η ct.H⌋₊ : ℕ) : ℝ) ≤ X ^ ct.η ct.H
        exact Nat.floor_le (by positivity)
      exact this.trans (hrp _ _ hηH1)
    have hm' : (|m| : ℝ) ≤ X ^ (0.001 * η1) := by
      refine hmY.trans ?_
      calc ((ct.Y : ℝ)) ^ (0.001 : ℝ) ≤ (X ^ η1) ^ (0.001 : ℝ) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hYa (by norm_num)
        _ = X ^ (0.001 * η1) := by rw [← Real.rpow_mul hX0.le]; ring_nf
    have hL := claim_eq9_L_le ct hb ℓ hℓ.le hη hχ hχ1
    have hl' : (|l| : ℝ) ≤ X ^ (0.1 * η1) := by
      have h1 : (|l| : ℝ) ≤ ((ct.L ℓ : ℝ)) ^ 100 := by
        have : ((|l| : ℤ) : ℝ) ≤ (((ct.L ℓ : ℤ) ^ 100 : ℤ) : ℝ) := by exact_mod_cast hl2
        push_cast at this; exact this
      refine h1.trans ?_
      calc ((ct.L ℓ : ℝ)) ^ 100 ≤ (X ^ (ℓ * η1)) ^ (100 : ℕ) :=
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
  have hstep3 : ∀ v ∈ Finset.Icc 1 V, ∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ ct.Mset,
      (if dist1 (θv v x M) ≤ δ then ct.jw x M else 0) ≤
      64 * (1 + Cm) * δ + 4 * (C5 * X ^ (-c5)) := by
    intro v hv
    have hv1 : 1 ≤ v := (Finset.mem_Icc.1 hv).1
    have hvV : v ≤ V := (Finset.mem_Icc.1 hv).2
    set S := Finset.range (4 * ct.Xn) ×ˢ ct.Mset with hS
    have hε : ∀ r : ℤ, r ≠ 0 → |r| ≤ H →
        ‖∑ p ∈ S, ((ct.jw p.1 p.2 : ℝ) : ℂ) * DigitSums.ErdosTuran.e (r * θv v p.1 p.2)‖ ≤
          C5 * X ^ (-c5) := by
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
      have h5 := H5' ν hν5 hh hh.2 (r * (v : ℤ) * kk) hne hsz
      refine le_of_eq_of_le ?_ h5
      rw [hS, Finset.sum_product]
      refine congrArg norm (Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun M _ => ?_)
      have harg : (r : ℝ) * θv v x M = ((r * (v : ℤ) * kk : ℤ) : ℝ) * (ct.q hh M : ℝ) ^ 2 *
          (((hasseDeriv 2 (derivative ct.P)).eval (x : ℤ) : ℤ) : ℝ) / (ct.b : ℝ) ^ ct.B := by
        simp only [hθv]; push_cast; ring
      rw [← H4.pac_e_eq, harg]
    have hfej := claim_eq9_fejer S (fun p => ct.jw p.1 p.2) (fun p => hjw0 _ _)
      (fun p => θv v p.1 p.2) H δ hδH (C5 * X ^ (-c5)) (by positivity) hε
    have hlhs : ∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ ct.Mset,
        (if dist1 (θv v x M) ≤ δ then ct.jw x M else 0) =
        ∑ p ∈ S, (if δ < dist1 (θv v p.1 p.2) then 0 else ct.jw p.1 p.2) := by
      rw [hS, Finset.sum_product]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun M _ => ?_
      by_cases hd : dist1 (θv v x M) ≤ δ
      · rw [if_pos hd, if_neg (not_lt.2 hd)]
      · rw [if_neg hd, if_pos (lt_of_not_ge hd)]
    have hWS : ∑ p ∈ S, ct.jw p.1 p.2 ≤ 1 + Cm := by
      rw [hS, Finset.sum_product]; exact hW
    have hWS0 : 0 ≤ ∑ p ∈ S, ct.jw p.1 p.2 := Finset.sum_nonneg fun p _ => hjw0 _ _
    rw [hlhs]
    refine hfej.trans ?_
    have hH1 : (0 : ℝ) < (H : ℝ) + 1 := by positivity
    have : 4 * (∑ p ∈ S, ct.jw p.1 p.2) / ((H : ℝ) + 1) ≤ 64 * (1 + Cm) * δ := by
      rw [div_le_iff₀ hH1, hδinv]
      have h1 : 4 * (∑ p ∈ S, ct.jw p.1 p.2) ≤ 4 * (1 + Cm) := by linarith
      have h2 : 4 * (1 + Cm) = 64 * (1 + Cm) * ((Gn : ℝ) ^ (1.9 : ℝ))⁻¹ *
          ((Gn : ℝ) ^ (1.9 : ℝ) / 16) := by field_simp; ring
      have h3 : 64 * (1 + Cm) * ((Gn : ℝ) ^ (1.9 : ℝ))⁻¹ * ((Gn : ℝ) ^ (1.9 : ℝ) / 16) ≤
          64 * (1 + Cm) * ((Gn : ℝ) ^ (1.9 : ℝ))⁻¹ * ((H : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left hHlt.le (by positivity)
      linarith
    linarith
  -- step 4: assemble
  have hsum4 : ∑ v ∈ Finset.Icc 1 V, ∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ ct.Mset,
      (if dist1 (θv v x M) ≤ δ then ct.jw x M else 0) ≤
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
  have hht : ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ ct.Mset, ∑ u ∈ ct.ubox,
      (if claim_eq9_exc ct hh M ((x : ℤ) + ∑ h : Fin ct.H, ct.q h M * (u h : ℤ)) kk
        then ct.jw x M * ∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹ else 0) ≤
      (∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ ct.Mset,
        (if claim_eq9_exc ct hh M (x : ℤ) kk then ct.jw x M else 0)) + Ctr * X ^ (-ctr) := ht
  change _ ≤ (Ctr + 64 * (1 + Cm) + 4 * C5) * X ^ (-min (min ctr (c5 / 2)) (θY / 4))
  refine hht.trans ?_
  have hC : (Gn : ℝ) ^ (0.05 : ℝ) * (64 * (1 + Cm) * δ + 4 * (C5 * X ^ (-c5))) =
      64 * (1 + Cm) * ((Gn : ℝ) ^ (0.05 : ℝ) * δ) + 4 * C5 * ((Gn : ℝ) ^ (0.05 : ℝ) * X ^ (-c5)) := by
    ring
  have b1 := mul_le_mul_of_nonneg_left hA (by positivity : (0 : ℝ) ≤ 64 * (1 + Cm))
  have b2 := mul_le_mul_of_nonneg_left hB (by positivity : (0 : ℝ) ≤ 4 * C5)
  have := hunion.trans hsum4
  linarith


/-- INT §7 ¶4: every nonzero harmonic `|m| ≤ Y^{.001}` of the mixed phase at a different
formal path `ω ≠ 0` saves a fixed power (independent of small `ℓ`). Route: take the last band
`h` used by the path; integrate later draws out; select one draw `t` of that band and change
`u_h` by the signed draw (`H4.moved_draw_shift`, strip `O(G_h/R_h)`); the `t`-dependent phase is
`m l P'(z_0 ± q_h t)/b^B` with quadratic coefficient `m l q_h² P'_2(z_0)/b^B`
(`H4.moved_draw_quadratic`); off the exceptional set (7) the tent expansion of (8)
(`ptent_hasSum`) and the normalizer (`H4.draw_normalizer`) give `O(G_h^{-3c_3/4})` by (3)
(`H4.weyl_inverse`); the exceptional set has mass `≪ G_h^{.05}(G_h^{-1.9} + X^{-c_1}) + X^{-c_2}`
by `claim_eq5` and `claim_stability`. -/
theorem claim_eq9_mixed_harm (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : 3 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) :
    Regime b P (fun pr => ForBands b P pr (fun cts => ∃ θ : ℝ, 0 < θ ∧ ∃ ℓ1 : ℝ, 0 < ℓ1 ∧
      ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ1 → ∀ Nmax : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
        ∀ N ≤ Nmax, ∀ s : Sched (cts ν).H N, (cts ν).SchedOK s →
        ∀ l n : ℤ, 1 ≤ |l| → |l| ≤ ((cts ν).L ℓ : ℤ) ^ 100 → 1 ≤ |n| →
        |n| ≤ ((cts ν).L ℓ : ℤ) ^ 100 → ∀ v ∈ (cts ν).endpts ℓ, ∀ ω : Fin N → Bool,
        (ω ≠ fun _ => false) → ∀ m : ℤ, m ≠ 0 → (|m| : ℝ) ≤ ((cts ν).Y : ℝ) ^ (0.001 : ℝ) →
          claim_eq9_hsum (cts ν) s l n v ω m ≤ C * (cts ν).Xr ^ (-θ))) := by
  refine regime_mono b P (regime_and (claim_eq9_basic2 b P)
    (regime_and (claim_eq9_tweyl b hb P hd hlead)
      (regime_and (claim_eq9_excmass b hb P hd hlead)
        (regime_and (claim_mass b hb P hd hlead) (claim_L_growth b hb P hd))))) ?_
  rintro pr ⟨⟨hη, hη', hχ, hχ1⟩, htw, hex, hms, hLg⟩ ν1 bands hbands
  obtain ⟨θb, hθb, Cb, hCb, νb, HB⟩ := htw ν1 bands hbands
  obtain ⟨θc, hθc, ℓc, hℓc, HE⟩ := hex ν1 bands hbands
  obtain ⟨cm, hcm, Cm, hCm, νm, Hm⟩ := hms ν1 bands hbands
  obtain ⟨θY, hθY, νY, HY⟩ := hLg ν1 bands hbands 1 one_pos
  obtain ⟨n2, H2⟩ := claim_eq9_tend b hb θY hθY 2
  refine ⟨min (min θb θc) (θY / 2), lt_min (lt_min hθb hθc) (by positivity), ℓc, hℓc,
    fun ℓ hℓ hℓ' Nmax => ?_⟩
  obtain ⟨Cc, hCc, νc, HC⟩ := HE ℓ hℓ hℓ'
  refine ⟨Cc + Cb * (1 + Cm) + 4 * (1 + Cm), by positivity,
    max (max (max νb νc) (max νm νY)) (max n2 1),
    fun ν hν N hN s hs l n hl1 hl2 hn1 hn2 v hv ω hω m hm hmY => ?_⟩
  have hνb : νb ≤ ν := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _)
    (le_max_left _ _))) hν
  have hνc : νc ≤ ν := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _)
    (le_max_left _ _))) hν
  have hνm : νm ≤ ν := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
    (le_max_left _ _))) hν
  have hνY : νY ≤ ν := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
    (le_max_left _ _))) hν
  have hn2' : n2 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν
  have hν1 : 1 ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hν
  set ct : Ctx := ⟨b, P, pr, ν, bands ν⟩ with hct
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  set X : ℝ := (b : ℝ) ^ ν with hXdef
  have hX1' : (1 : ℝ) < X := one_lt_pow₀ hb1 (by omega)
  have hX1 : (1 : ℝ) ≤ X := hX1'.le
  have hX0 : (0 : ℝ) < X := by linarith
  have hjw0 : ∀ (x : ℤ) M, 0 ≤ ct.jw x M := fun x M => ct.jw_nonneg x M
  -- mass
  have h5 : ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ ct.Mset, ct.jw x M ≤ 1 + Cm := by
    have hm1 := (Hm ν hνm).1
    have hsub : ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ ct.Mset, ct.jw x M ≤
        ∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ ct.Mset, ct.jw x M := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun x _ _ =>
        Finset.sum_nonneg fun M _ => hjw0 _ _
      intro x hx
      simp only [Finset.mem_Ico, Finset.mem_range] at hx ⊢
      omega
    have hXc : X ^ (-cm) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hX1 (by linarith)
    have := le_abs_self (∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ ct.Mset, ct.jw x M - 1)
    have : Cm * X ^ (-cm) ≤ Cm := mul_le_of_le_one_right hCm hXc
    have hm1' : |∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ ct.Mset, ct.jw x M - 1|
        ≤ Cm * X ^ (-cm) := hm1
    linarith
  have hM0 : 0 ≤ ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ ct.Mset, ct.jw x M :=
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun M _ => hjw0 _ _
  -- Y ≥ X^θY and G/R
  have hY : X ^ θY ≤ (ct.Y : ℝ) := by
    have h1 := HY ν hνY
    have h2 := claim_eq9_L_le_Y ct hb
    have h3 : 1 < X ^ θY := Real.one_lt_rpow hX1' hθY
    by_contra hlt
    push_neg at hlt
    have : max 1 (ct.Y : ℝ) < X ^ θY := max_lt h3 hlt
    have : (ct.L 1 : ℝ) ≤ max 1 (ct.Y : ℝ) := h2
    linarith
  have hX2 : 2 ≤ X ^ θY := H2 ν hn2'
  have hθη : ∀ hh : Fin ct.H, θY ≤ ct.η hh := by
    intro hh
    have hηH : ct.η ct.H ≤ ct.η hh := by
      unfold Ctx.η
      have : ct.pr.χ ^ (2 * ct.H) ≤ ct.pr.χ ^ (2 * (hh : ℕ)) :=
        pow_le_pow_of_le_one hχ.le hχ1 (by have := hh.2; omega)
      exact mul_le_mul_of_nonneg_right this hη.le
    have hYle : (ct.Y : ℝ) ≤ X ^ ct.η ct.H := by
      show ((⌊X ^ ct.η ct.H⌋₊ : ℕ) : ℝ) ≤ X ^ ct.η ct.H
      exact Nat.floor_le (by positivity)
    have : X ^ θY ≤ X ^ ct.η ct.H := hY.trans hYle
    have := (Real.rpow_le_rpow_left_iff hX1').1 this
    linarith
  have hG1 : ∀ hh : Fin ct.H, 1 ≤ ct.G hh := by
    intro hh
    show 1 ≤ ⌊X ^ (ct.η hh / 2)⌋₊
    refine Nat.le_floor ?_
    push_cast
    exact Real.one_le_rpow hX1 (by have := hθη hh; linarith)
  have h6 : ∀ hh : Fin ct.H, (ct.G hh : ℝ) / ct.R hh ≤ 2 * X ^ (-(θY / 2)) := by
    intro hh
    have hθη' := hθη hh
    set η := ct.η hh with hηdef
    have hXη2 : 2 ≤ X ^ η := hX2.trans (Real.rpow_le_rpow_of_exponent_le hX1 hθη')
    have hG : (ct.G hh : ℝ) ≤ X ^ (η / 2) := by
      show ((⌊X ^ (η / 2)⌋₊ : ℕ) : ℝ) ≤ X ^ (η / 2)
      exact Nat.floor_le (by positivity)
    have hR : X ^ η / 2 ≤ (ct.R hh : ℝ) := by
      show X ^ η / 2 ≤ ((⌊X ^ η⌋₊ : ℕ) : ℝ)
      have := Nat.sub_one_lt_floor (X ^ η)
      linarith
    have hRpos : (0 : ℝ) < ct.R hh := by linarith
    have hsq : X ^ (η / 2) * X ^ (η / 2) = X ^ η := by rw [← Real.rpow_add hX0]; ring_nf
    have hneg : X ^ (-(η / 2)) * X ^ (η / 2) = 1 := by rw [← Real.rpow_add hX0]; simp
    have hp : 0 < X ^ (η / 2) := by positivity
    have hmono : X ^ (-(η / 2)) ≤ X ^ (-(θY / 2)) :=
      Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
    rw [div_le_iff₀ hRpos]
    calc (ct.G hh : ℝ) ≤ X ^ (η / 2) := hG
      _ = 2 * X ^ (-(η / 2)) * (X ^ η / 2) := by
          rw [← hsq]; field_simp; nlinarith [hneg]
      _ ≤ 2 * X ^ (-(θY / 2)) * (ct.R hh : ℝ) := by gcongr
  have hR1 : ∀ hh : Fin ct.H, 1 ≤ ct.R hh := by
    intro hh
    show 1 ≤ ⌊X ^ ct.η hh⌋₊
    refine Nat.le_floor ?_
    push_cast
    exact Real.one_le_rpow hX1 (by have := hθη hh; linarith)
  -- the move
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : Fin ct.H → ℕ → ℕ → (Fin ct.H → ℕ) → ℝ, Λ = fun (hh : Fin ct.H) (x M : ℕ) (u : Fin ct.H → ℕ) =>
    if claim_eq9_exc ct hh M ((x : ℤ) + ∑ h : Fin ct.H, ct.q h M * (u h : ℤ)) (m * l) then 1
    else Cb * X ^ (-θb) := ⟨_, rfl⟩
  obtain ⟨hh, hmove⟩ := claim_eq9_move ct hG1 hR1 s hs l n v ω hω m Λ (by
    intro hh x M u p c
    simp only [hΛ]
    split_ifs with he
    · exact claim_eq9_tsum_le_one _ _ _ _ _ _ _
    · exact HB ν hνb hh M p c _ (m * l) he)
  have hP0 : 0 ≤ ∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹ :=
    Finset.prod_nonneg fun _ _ => inv_nonneg.2 (Nat.cast_nonneg _)
  have hsumu : ∑ u ∈ ct.ubox, ∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹ ≤ 1 := by
    unfold Ctx.ubox
    rw [← Finset.prod_univ_sum (ι := Fin ct.H) (fun h => Finset.range (ct.R h))
      (fun h (_ : ℕ) => ((ct.R h : ℝ))⁻¹)]
    refine Finset.prod_le_one₀ (fun h _ => ?_) fun h _ => ?_
    · exact Finset.sum_nonneg fun _ _ => inv_nonneg.2 (Nat.cast_nonneg _)
    · simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      by_cases h0 : (ct.R h : ℝ) = 0
      · simp [h0]
      · rw [mul_inv_cancel₀ h0]
  have hCbX : 0 ≤ Cb * X ^ (-θb) := by positivity
  have hsplit : (∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ ct.Mset, ∑ u ∈ ct.ubox,
      ct.jw x M * (∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹) * Λ hh x M u) ≤
      Cc * X ^ (-θc) + Cb * X ^ (-θb) * (1 + Cm) := by
    have hexc := HC ν hνc hh l m hl1 hl2 hm hmY
    have e1 : ∀ (x M : ℕ) (u : Fin ct.H → ℕ), ct.jw x M * (∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹) * Λ hh x M u ≤
        (if claim_eq9_exc ct hh M ((x : ℤ) + ∑ h : Fin ct.H, ct.q h M * (u h : ℤ)) (m * l)
          then ct.jw x M * ∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹ else 0) +
        Cb * X ^ (-θb) * (ct.jw x M * ∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹) := by
      intro x M u
      have h0 : 0 ≤ ct.jw x M * ∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹ := mul_nonneg (hjw0 _ _) hP0
      simp only [hΛ]
      split_ifs
      · nlinarith
      · linarith
    have e2 : ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ ct.Mset, ∑ u ∈ ct.ubox,
        ct.jw x M * ∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹ ≤ 1 + Cm := by
      refine le_trans ?_ h5
      refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun M _ => ?_
      rw [← Finset.mul_sum]
      calc ct.jw x M * _ ≤ ct.jw x M * 1 := mul_le_mul_of_nonneg_left hsumu (hjw0 _ _)
        _ = _ := mul_one _
    calc _ ≤ ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ ct.Mset, ∑ u ∈ ct.ubox,
          ((if claim_eq9_exc ct hh M ((x : ℤ) + ∑ h : Fin ct.H, ct.q h M * (u h : ℤ)) (m * l)
            then ct.jw x M * ∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹ else 0) +
          Cb * X ^ (-θb) * (ct.jw x M * ∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹)) :=
          Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun M _ =>
            Finset.sum_le_sum fun u _ => e1 x M u
      _ = (∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ ct.Mset, ∑ u ∈ ct.ubox,
            (if claim_eq9_exc ct hh M ((x : ℤ) + ∑ h : Fin ct.H, ct.q h M * (u h : ℤ)) (m * l)
              then ct.jw x M * ∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹ else 0)) +
          ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ ct.Mset, ∑ u ∈ ct.ubox,
            Cb * X ^ (-θb) * (ct.jw x M * ∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹) := by
          simp only [Finset.sum_add_distrib]
      _ ≤ Cc * X ^ (-θc) + Cb * X ^ (-θb) * (1 + Cm) := by
          refine add_le_add hexc ?_
          have eq : (∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ ct.Mset, ∑ u ∈ ct.ubox,
              Cb * X ^ (-θb) * (ct.jw x M * ∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹)) =
              Cb * X ^ (-θb) * ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ ct.Mset, ∑ u ∈ ct.ubox,
                ct.jw x M * ∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹ := by
            simp only [Finset.mul_sum]
          rw [eq]
          exact mul_le_mul_of_nonneg_left e2 hCbX
  have hpow : ∀ e, min (min θb θc) (θY / 2) ≤ e → X ^ (-e) ≤ X ^ (-min (min θb θc) (θY / 2)) :=
    fun e he => Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have a1 := mul_le_mul_of_nonneg_left (hpow θc (le_trans (min_le_left _ _) (min_le_right _ _))) hCc
  have a2 := mul_le_mul_of_nonneg_left
    (hpow θb (le_trans (min_le_left _ _) (min_le_left _ _))) (by positivity : (0 : ℝ) ≤ Cb * (1 + Cm))
  have a3 := mul_le_mul_of_nonneg_left (hpow (θY / 2) (min_le_right _ _))
    (by positivity : (0 : ℝ) ≤ 4 * (1 + Cm))
  have herr : 2 * ((ct.G hh : ℝ) / ct.R hh) * ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn),
      ∑ M ∈ ct.Mset, ct.jw x M ≤ 4 * (1 + Cm) * X ^ (-(θY / 2)) := by
    have := h6 hh
    have hGR : 0 ≤ (ct.G hh : ℝ) / ct.R hh := by positivity
    calc _ ≤ 2 * (2 * X ^ (-(θY / 2))) * (1 + Cm) := by gcongr
      _ = _ := by ring
  change claim_eq9_hsum ct s l n v ω m ≤ (Cc + Cb * (1 + Cm) + 4 * (1 + Cm)) *
    X ^ (-min (min θb θc) (θY / 2))
  refine le_trans hmove ?_
  have : Cb * X ^ (-θb) * (1 + Cm) = Cb * (1 + Cm) * X ^ (-θb) := by ring
  linarith

theorem claim_eq9_flat {β : Type*} [AddCommMonoid β] (ct : Ctx) {N : ℕ} (s : Sched ct.H N)
    (g : ℕ → ℕ → (Fin ct.H → ℕ) → (Fin N → ℕ) → (Fin N → ℕ) → β) :
    ∑ p ∈ Finset.Ico ct.Xn (2 * ct.Xn) ×ˢ (ct.Mset ×ˢ (ct.ubox ×ˢ (ct.tbox s ×ˢ ct.tbox s))),
      g p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 =
    ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ ct.Mset, ∑ u ∈ ct.ubox, ∑ t ∈ ct.tbox s,
      ∑ t' ∈ ct.tbox s, g x M u t t' := by
  simp only [Finset.sum_product]

/-- INT §7 ¶4 + Erdős–Turán: the mixed test at `ω ≠ 0`, from the harmonic estimate
`claim_eq9_mixed_harm` and the Fejér majorant `claim_eq9_fejer` (harmonics up to `Y^{.001}`). -/
theorem claim_eq9_mixed_path (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : 3 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) :
    Regime b P (fun pr => ForBands b P pr (fun cts => claim_eq9_Bnd cts claim_eq9_F4)) := by
  refine regime_mono b P (regime_and (claim_eq9_mixed_harm b hb P hd hlead)
    (regime_and (claim_mass b hb P hd hlead) (claim_L_growth b hb P hd))) ?_
  rintro pr ⟨hharm, hms, hLg⟩ ν1 bands hbands
  obtain ⟨θh, hθh, ℓ1, hℓ1, HH⟩ := hharm ν1 bands hbands
  obtain ⟨cm, hcm, Cm, hCm, νm, Hm⟩ := hms ν1 bands hbands
  obtain ⟨θY, hθY, νY, HY⟩ := hLg ν1 bands hbands 1 one_pos
  obtain ⟨n2, H2⟩ := claim_eq9_tend b hb (0.249 * θY) (by positivity) 16
  refine ⟨min θh (0.001 * θY), lt_min hθh (by positivity), ℓ1, hℓ1, fun ℓ hℓ hℓ' Nmax => ?_⟩
  obtain ⟨C, hC, νh, HC⟩ := HH ℓ hℓ hℓ' Nmax
  refine ⟨4 * (1 + Cm) + 4 * C, by positivity, max (max νh νm) (max νY (max n2 1)),
    fun ν hν N hN s hs l n hl1 hl2 hn1 hn2 v hv ω => ?_⟩
  have hνh : νh ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hν
  have hνm : νm ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hν
  have hνY : νY ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν
  have hn2' : n2 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
    (le_max_right _ _))) hν
  have hν1 : 1 ≤ ν := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
    (le_max_right _ _))) hν
  set ct : Ctx := ⟨b, P, pr, ν, bands ν⟩ with hct
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  set X : ℝ := (b : ℝ) ^ ν with hXdef
  have hX1' : (1 : ℝ) < X := one_lt_pow₀ hb1 (by omega)
  have hX1 : (1 : ℝ) ≤ X := hX1'.le
  have hX0 : (0 : ℝ) < X := by linarith
  have hRHS0 : 0 ≤ (4 * (1 + Cm) + 4 * C) * X ^ (-min θh (0.001 * θY)) := by positivity
  by_cases hω : ω = fun _ => false
  · exact (claim_eq9_smass_true ct s _ fun _ _ _ _ _ => Or.inl hω).trans hRHS0
  -- Y ≥ X^θY
  have hY : X ^ θY ≤ (ct.Y : ℝ) := by
    have h1 := HY ν hνY
    have h2 := claim_eq9_L_le_Y ct hb
    have h3 : 1 < X ^ θY := Real.one_lt_rpow hX1' hθY
    by_contra hlt
    push_neg at hlt
    have : max 1 (ct.Y : ℝ) < X ^ θY := max_lt h3 hlt
    have : (ct.L 1 : ℝ) ≤ max 1 (ct.Y : ℝ) := h2
    linarith
  have hY0 : (0 : ℝ) < ct.Y := lt_of_lt_of_le (by positivity) hY
  have hY1 : (1 : ℝ) ≤ ct.Y := le_trans (Real.one_le_rpow hX1 hθY.le) hY
  -- parameters of the majorant
  set Hn : ℕ := ⌊(ct.Y : ℝ) ^ (0.001 : ℝ)⌋₊ with hHn
  have hYa : (1 : ℝ) ≤ (ct.Y : ℝ) ^ (0.001 : ℝ) := Real.one_le_rpow hY1 (by norm_num)
  have hHle : (Hn : ℝ) ≤ (ct.Y : ℝ) ^ (0.001 : ℝ) := Nat.floor_le (by positivity)
  have hHlt : (ct.Y : ℝ) ^ (0.001 : ℝ) < Hn + 1 := Nat.lt_floor_add_one _
  have hδ : claim_eq9_Yq ct ≤ 1 / (8 * ((Hn : ℝ) + 1)) := by
    have h16 : (16 : ℝ) ≤ (ct.Y : ℝ) ^ (0.249 : ℝ) := by
      have := H2 ν hn2'
      calc (16 : ℝ) ≤ X ^ (0.249 * θY) := this
        _ = (X ^ θY) ^ (0.249 : ℝ) := by rw [← Real.rpow_mul hX0.le]; ring_nf
        _ ≤ _ := Real.rpow_le_rpow (by positivity) hY (by norm_num)
    have hH1 : (Hn : ℝ) + 1 ≤ 2 * (ct.Y : ℝ) ^ (0.001 : ℝ) := by linarith
    have hsplit : (ct.Y : ℝ) ^ (0.25 : ℝ) = (ct.Y : ℝ) ^ (0.249 : ℝ) * (ct.Y : ℝ) ^ (0.001 : ℝ) := by
      rw [← Real.rpow_add hY0]; norm_num
    have hq : claim_eq9_Yq ct = ((ct.Y : ℝ) ^ (0.25 : ℝ))⁻¹ := by
      unfold claim_eq9_Yq; rw [Real.rpow_neg hY0.le]; norm_num
    rw [hq, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, one_mul, hsplit]
    have hp : 0 < (ct.Y : ℝ) ^ (0.001 : ℝ) := by positivity
    nlinarith
  -- reduction to an arc of the phase
  set θs : ℤ → ℕ → (Fin ct.H → ℕ) → (Fin N → ℕ) → (Fin N → ℕ) → ℝ :=
    fun x M u t t' => claim_eq9_mphase ct s x M u t t' l n v ω with hθs
  have h1 := claim_eq9_smass_anti ct s
    (fun x M u t t' => claim_eq9_Yq ct ≤ dist1 (θs x M u t t'))
    (fun x M u t t' => (ω = fun _ => false) ∨ claim_eq9_T3 ct s x M u t t' l n v ω)
    (fun x M u t t' h => Or.inr (Or.inr h))
  set PS := Finset.Ico ct.Xn (2 * ct.Xn) ×ˢ (ct.Mset ×ˢ (ct.ubox ×ˢ (ct.tbox s ×ˢ ct.tbox s)))
    with hPS
  set wp : ℕ × ℕ × (Fin ct.H → ℕ) × (Fin N → ℕ) × (Fin N → ℕ) → ℝ :=
    fun p => ct.lawW s p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 with hwp
  set θp : ℕ × ℕ × (Fin ct.H → ℕ) × (Fin N → ℕ) × (Fin N → ℕ) → ℝ :=
    fun p => θs (p.1 : ℤ) p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 with hθp
  have h2 : claim_eq9_smass ct s (fun x M u t t' => claim_eq9_Yq ct ≤ dist1 (θs x M u t t')) ≤
      ∑ p ∈ PS, (if claim_eq9_Yq ct < dist1 (θp p) then 0 else wp p) := by
    rw [hPS, claim_eq9_flat ct s (fun x M u t t' =>
      if claim_eq9_Yq ct < dist1 (θs (x : ℤ) M u t t') then 0 else ct.lawW s x M u t t')]
    unfold claim_eq9_smass
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun M _ => Finset.sum_le_sum fun u _ =>
      Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun t' _ => ?_
    have hw := ct.lawW_nonneg s (x : ℤ) M u t t'
    by_cases ha : claim_eq9_Yq ct ≤ dist1 (θs (x : ℤ) M u t t')
    · rw [if_pos ha]; split_ifs <;> linarith
    · rw [if_neg ha, if_neg (fun h => ha h.le)]
  have hε : ∀ m : ℤ, m ≠ 0 → |m| ≤ Hn →
      ‖∑ p ∈ PS, (wp p : ℂ) * DigitSums.ErdosTuran.e (m * θp p)‖ ≤ C * X ^ (-θh) := by
    intro m hm hmH
    have hmY : (|m| : ℝ) ≤ (ct.Y : ℝ) ^ (0.001 : ℝ) := by
      have : (|m| : ℝ) ≤ (Hn : ℝ) := by exact_mod_cast hmH
      linarith
    have := HC ν hνh N hN s hs l n hl1 hl2 hn1 hn2 v hv ω hω m hm hmY
    refine le_of_eq_of_le ?_ this
    unfold claim_eq9_hsum
    rw [hPS, claim_eq9_flat ct s (fun x M u t t' =>
      ((ct.lawW s x M u t t' : ℝ) : ℂ) * DigitSums.ErdosTuran.e (m * θs (x : ℤ) M u t t'))]
    simp only [H4.pac_e_eq, hθs]
    rfl
  have hfej := claim_eq9_fejer PS wp (fun p => ct.lawW_nonneg s _ _ _ _ _) θp Hn
    (claim_eq9_Yq ct) hδ (C * X ^ (-θh)) (by positivity) hε
  -- total mass
  have hW : ∑ p ∈ PS, wp p ≤ 1 + Cm := by
    have e : ∑ p ∈ PS, wp p = ct.lawMass s := by
      rw [hPS, claim_eq9_flat ct s (fun x M u t t' => ct.lawW s x M u t t')]; rfl
    rw [e]
    refine (claim_law_mass_ctx ct (ct.Z_nonneg 1) s hs).trans ?_
    have hm1 := (Hm ν hνm).1
    have hXc : X ^ (-cm) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hX1 (by linarith)
    have := le_abs_self (∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ ct.Mset, ct.jw x M - 1)
    have : Cm * X ^ (-cm) ≤ Cm := mul_le_of_le_one_right hCm hXc
    have hm1' : |∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ ct.Mset, ct.jw x M - 1|
        ≤ Cm * X ^ (-cm) := hm1
    linarith
  have hHX : X ^ (0.001 * θY) ≤ (Hn : ℝ) + 1 := by
    calc X ^ (0.001 * θY) = (X ^ θY) ^ (0.001 : ℝ) := by rw [← Real.rpow_mul hX0.le]; ring_nf
      _ ≤ (ct.Y : ℝ) ^ (0.001 : ℝ) := Real.rpow_le_rpow (by positivity) hY (by norm_num)
      _ ≤ _ := hHlt.le
  have hW0 : 0 ≤ ∑ p ∈ PS, wp p := Finset.sum_nonneg fun p _ => ct.lawW_nonneg s _ _ _ _ _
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
  have a1 := mul_le_mul_of_nonneg_left (hpow _ (min_le_right _ _)) (by positivity : (0 : ℝ) ≤ 4 * (1 + Cm))
  have a2 := mul_le_mul_of_nonneg_left (hpow _ (min_le_left _ _)) (by positivity : (0 : ℝ) ≤ 4 * C)
  change claim_eq9_F4 ct ℓ N s l n v ω ≤ (4 * (1 + Cm) + 4 * C) * X ^ (-min θh (0.001 * θY))
  refine le_trans h1 (le_trans h2 (le_trans hfej ?_))
  nlinarith

/-! ### The four per-test estimates -/

theorem claim_eq9_single (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : 3 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) :
    Regime b P (fun pr => ForBands b P pr (fun cts => claim_eq9_Bnd cts claim_eq9_F1)) := by
  refine regime_mono b P (regime_and (claim_eq9_easy b hb P hd hlead)
    (claim_eq9_single_path b hb P hd hlead)) ?_
  rintro pr ⟨h1, h2⟩ ν1 bands hbands
  set cts : ℕ → Ctx := fun ν => ⟨b, P, pr, ν, bands ν⟩
  have hX : ∀ ν, 1 ≤ (cts ν).Xr := fun ν =>
    one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ b))
  have hz := claim_eq9_bnd_mono cts claim_eq9_F1z _
    (fun ct ℓ N s l n v ω => (le_max_left _ _).trans (le_max_left _ _)) (h1 ν1 bands hbands)
  refine claim_eq9_bnd_mono cts claim_eq9_F1 _ ?_
    (claim_eq9_bnd_max cts hX _ _ hz (h2 ν1 bands hbands))
  intro ct ℓ N s l n v ω
  by_cases hω : ω = fun _ => false
  · refine le_trans (le_of_eq ?_) (le_max_left _ _)
    unfold claim_eq9_F1 claim_eq9_F1z claim_eq9_smass
    simp [hω]
  · refine le_trans (le_of_eq ?_) (le_max_right _ _)
    unfold claim_eq9_F1 claim_eq9_F1p claim_eq9_smass
    simp [hω]

theorem claim_eq9_dist (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : 3 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) :
    Regime b P (fun pr => ForBands b P pr (fun cts => claim_eq9_Bnd cts claim_eq9_F2)) :=
  regime_mono b P (claim_eq9_easy b hb P hd hlead) fun _ h ν1 bands hbands =>
    claim_eq9_bnd_mono _ claim_eq9_F2 _
      (fun _ _ _ _ _ _ _ _ => (le_max_right _ _).trans (le_max_left _ _)) (h ν1 bands hbands)

theorem claim_eq9_mixed_same (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : 3 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) :
    Regime b P (fun pr => ForBands b P pr (fun cts => claim_eq9_Bnd cts claim_eq9_F3)) :=
  regime_mono b P (claim_eq9_easy b hb P hd hlead) fun _ h ν1 bands hbands =>
    claim_eq9_bnd_mono _ claim_eq9_F3 _ (fun _ _ _ _ _ _ _ _ => le_max_right _ _)
      (h ν1 bands hbands)

/-! ### The claim -/

theorem claim_eq9_proof (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : 3 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) :
    Regime b P (fun pr => ForBands b P pr (fun cts => ∃ ℓ0 : ℝ, 0 < ℓ0 ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ0 →
      ∀ Nmax : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
        ∀ N ≤ Nmax, ∀ s : Sched (cts ν).H N, (cts ν).SchedOK s →
          (cts ν).failMass s ℓ ≤ C * ((b : ℝ) ^ ν) ^ (-c))) := by
  refine regime_mono b P (regime_and (claim_eq9_basic b P)
    (regime_and (claim_eq9_single b hb P hd hlead)
      (regime_and (claim_eq9_dist b hb P hd hlead)
        (regime_and (claim_eq9_mixed_same b hb P hd hlead)
          (claim_eq9_mixed_path b hb P hd hlead))))) ?_
  rintro pr ⟨⟨hη, hχ, hχ1⟩, h1, h2, h3, h4⟩ ν1 bands hbands
  set cts : ℕ → Ctx := fun ν => ⟨b, P, pr, ν, bands ν⟩ with hcts
  have hX : ∀ ν, 1 ≤ (cts ν).Xr := fun ν =>
    one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ b))
  have hall := claim_eq9_bnd_max cts hX _ _
    (claim_eq9_bnd_max cts hX _ _
      (claim_eq9_bnd_max cts hX _ _ (h1 ν1 bands hbands) (h2 ν1 bands hbands))
      (h3 ν1 bands hbands)) (h4 ν1 bands hbands)
  obtain ⟨θ, hθ, ℓ1, hℓ1, H⟩ := hall
  refine ⟨min ℓ1 (θ / (800 * pr.η1)), lt_min hℓ1 (by positivity), fun ℓ hℓ hℓ0 Nmax => ?_⟩
  obtain ⟨C, hC, ν0, HC⟩ := H ℓ hℓ (lt_of_lt_of_le hℓ0 (min_le_left _ _)) Nmax
  have hℓθ : 100 * (ℓ * pr.η1) ≤ θ / 8 := by
    have h := lt_of_lt_of_le hℓ0 (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at h
    nlinarith
  refine ⟨θ / 2, by positivity, 36 * (2 + 1 / (θ / 4 * Real.log 2)) * 2 ^ Nmax * C, ?_, ν0,
    fun ν hν N hN s hs => ?_⟩
  · have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  exact claim_eq9_step (cts ν) hb hη hχ hχ1 θ ℓ hθ hℓ hℓθ C hC Nmax hN s
    (fun l n a1 a2 a3 a4 v hv ω => HC ν hν N hN s hs l n a1 a2 a3 a4 v hv ω)

example : type_of% @claim_eq9_proof = type_of% @claim_eq9 := rfl

end

end H4.Int


