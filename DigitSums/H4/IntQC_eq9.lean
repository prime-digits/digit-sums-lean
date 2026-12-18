import Mathlib
import DigitSums.H4.IntQuadSkeleton

/-!
# `claimQ_eq9` (INT eq. (9) at `d = 2`; Q8010b, node IntQC_eq9)

`claimQ_eq9_of (h5 : claimQ_eq5quad) (hst : claimQ_stability) (hms0 : claimQ_mass) : claimQ_eq9`.
Fully proved; the only inputs are the three skeleton claims named (axioms: propext, choice, Quot.sound).

Structure.
* Port of `IntC_claim_eq9.lean` to the `d = 2` objects `C2.*` (`μ = .05`, `B = ⌊.03ν⌋`):
  union over the tests (`eq9_union`, `eq9_det`, `eq9_step`), distinguished corner
  (`eq9_easy` from `eq9_base` = `eq9_transfer` [`claimQ_stability`, `claimQ_mass`] +
  `eq9_count` [`H4.poly_arc_count` with `h = 1`: `P'` is linear, `b^w ≤ X^{.9}`]), single corners
  (`eq9_single_path`, `eq9_undo`), mixed test at `ω ≠ 0` (`eq9_mixed_path`: Fejér majorant +
  `eq9_mixed_harm`), numerics `eq9_num` with `B = ⌊.03ν⌋`.
* Mixed harmonics at `d = 2` (PR "Quadratics", l.50–72; INT (5) is false at `d = 2` and is not
  used): the draw move `eq9_move` (INT's, with the conditional mean needed only at the corners
  actually reached) leaves the moved distinguished draw mean `eq9_tsum`; since
  `P'(z - q t) = P'(z) - 2a q t` (`eq9_dP`) it is a linear exponential sum in `t`
  (`eq9_tsum_le_geo`).  At `d = 2` every tent of (8) is `1 - O(X^{-.74})` (`eq9_term_bound`,
  `eq9_dwt_ge`), so the draw law is uniform up to `O(X^{-.74})` (`eq9_tv_unif`,
  `eq9_dlaw_unif`); the uniform geometric mean `eq9_geo` is bounded on average by AM–GM and the
  squared expansion (`eq9_geo_sq`, `eq9_geo_avg`), each difference `t ≠ t'` being an instance of
  `claimQ_eq5quad` with `v = -(m l)(t - t')`, `|v| ≤ X^{.002}`, and `n = 0`.  This replaces the
  `E_G` / arc-majorant route of PR l.66–72 (the tents being trivial at `d = 2`, the squared
  expansion gives the harmonic saving directly).
-/

open Finset Polynomial
open scoped Classical

namespace H4.IntQ

open H4.Int (Prm Bands lam Aex Dl lmax HaightOK CPOK BandsOK Ctx Sched cubeCarry ForBands)

noncomputable section

/-- slope `a_ω = P'(z_ω)` at the terminal corner `ω`. -/
def eq9_a (ct : Ctx) {N : ℕ} (s : Sched ct.H N) (x : ℤ) (M : ℕ) (u : Fin ct.H → ℕ)
    (t t' : Fin N → ℕ) (ω : Fin N → Bool) : ℝ :=
  (((derivative ct.P).eval (ct.zc s x M u t t' ω) : ℤ) : ℝ)

/-- `Y^{-1/4}`. -/
def eq9_Yq (ct : Ctx) : ℝ := (ct.Y : ℝ) ^ (-(1 / 4 : ℝ))

/-- first test of (9): `‖n a_ω / V‖ ≥ Y^{-1/4}`. -/
def eq9_T1 (ct : Ctx) {N : ℕ} (s : Sched ct.H N) (x : ℤ) (M : ℕ) (u : Fin ct.H → ℕ)
    (t t' : Fin N → ℕ) (n : ℤ) (v : ℕ) (ω : Fin N → Bool) : Prop :=
  eq9_Yq ct ≤ dist1 (n * eq9_a ct s x M u t t' ω / (ct.b : ℝ) ^ v)

/-- second test of (9): `‖l V0 a_0 / U‖ ≥ Y^{-1/4}`. -/
def eq9_T2 (ct : Ctx) {N : ℕ} (s : Sched ct.H N) (ℓ : ℝ) (x : ℤ) (M : ℕ)
    (u : Fin ct.H → ℕ) (t t' : Fin N → ℕ) (l : ℤ) : Prop :=
  eq9_Yq ct ≤ dist1 (l * (ct.b : ℝ) ^ C2.v0 ct ℓ * eq9_a ct s x M u t t' (fun _ => false)
    / (ct.b : ℝ) ^ (C2.B ct))

/-- third (mixed) test of (9), with the exclusion at `ω = 0`. -/
def eq9_T3 (ct : Ctx) {N : ℕ} (s : Sched ct.H N) (x : ℤ) (M : ℕ) (u : Fin ct.H → ℕ)
    (t t' : Fin N → ℕ) (l n : ℤ) (v : ℕ) (ω : Fin N → Bool) : Prop :=
  ((ω = fun _ => false) ∧ (l : ℝ) / (ct.b : ℝ) ^ (C2.B ct) + n / (ct.b : ℝ) ^ v = 0) ∨
    eq9_Yq ct ≤ dist1 (l * eq9_a ct s x M u t t' (fun _ => false) / (ct.b : ℝ) ^ (C2.B ct)
      + n * eq9_a ct s x M u t t' ω / (ct.b : ℝ) ^ v)

theorem eq9_pass9_iff (ct : Ctx) {N : ℕ} (s : Sched ct.H N) (ℓ : ℝ) (x : ℤ) (M : ℕ)
    (u : Fin ct.H → ℕ) (t t' : Fin N → ℕ) :
    C2.pass9 ct s ℓ x M u t t' ↔ ∀ l n : ℤ, 1 ≤ |l| → |l| ≤ (ct.L ℓ : ℤ) ^ 100 → 1 ≤ |n| →
      |n| ≤ (ct.L ℓ : ℤ) ^ 100 → ∀ v ∈ C2.endpts ct ℓ, ∀ ω : Fin N → Bool,
        eq9_T1 ct s x M u t t' n v ω ∧ eq9_T2 ct s ℓ x M u t t' l ∧
          eq9_T3 ct s x M u t t' l n v ω := Iff.rfl

/-- the mass, in the actual sampling law (`x ∈ [X, 2X)`), of the samples where `Q` fails. -/
def eq9_smass (ct : Ctx) {N : ℕ} (s : Sched ct.H N)
    (Q : ℤ → ℕ → (Fin ct.H → ℕ) → (Fin N → ℕ) → (Fin N → ℕ) → Prop) : ℝ :=
  ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ (C2.Mset ct), ∑ u ∈ ct.ubox, ∑ t ∈ ct.tbox s,
    ∑ t' ∈ ct.tbox s, if Q x M u t t' then 0 else C2.lawW ct s x M u t t'

/-- failing mass of the first test (fixed `n, V, ω`). -/
def eq9_F1 (ct : Ctx) (_ℓ : ℝ) (N : ℕ) (s : Sched ct.H N) (_l n : ℤ) (v : ℕ)
    (ω : Fin N → Bool) : ℝ :=
  eq9_smass ct s (fun x M u t t' => eq9_T1 ct s x M u t t' n v ω)

/-- failing mass of the second test (fixed `l`). -/
def eq9_F2 (ct : Ctx) (ℓ : ℝ) (N : ℕ) (s : Sched ct.H N) (l _n : ℤ) (_v : ℕ)
    (_ω : Fin N → Bool) : ℝ :=
  eq9_smass ct s (fun x M u t t' => eq9_T2 ct s ℓ x M u t t' l)

/-- failing mass of the mixed test at the distinguished corner `ω = 0` (zero for `ω ≠ 0`). -/
def eq9_F3 (ct : Ctx) (_ℓ : ℝ) (N : ℕ) (s : Sched ct.H N) (l n : ℤ) (v : ℕ)
    (ω : Fin N → Bool) : ℝ :=
  eq9_smass ct s (fun x M u t t' =>
    (ω ≠ fun _ => false) ∨ eq9_T3 ct s x M u t t' l n v ω)

/-- failing mass of the mixed test at a different formal path `ω ≠ 0` (zero for `ω = 0`). -/
def eq9_F4 (ct : Ctx) (_ℓ : ℝ) (N : ℕ) (s : Sched ct.H N) (l n : ℤ) (v : ℕ)
    (ω : Fin N → Bool) : ℝ :=
  eq9_smass ct s (fun x M u t t' =>
    (ω = fun _ => false) ∨ eq9_T3 ct s x M u t t' l n v ω)

def eq9_Fall (ct : Ctx) (ℓ : ℝ) (N : ℕ) (s : Sched ct.H N) (l n : ℤ) (v : ℕ)
    (ω : Fin N → Bool) : ℝ :=
  max (max (max (eq9_F1 ct ℓ N s l n v ω) (eq9_F2 ct ℓ N s l n v ω))
    (eq9_F3 ct ℓ N s l n v ω)) (eq9_F4 ct ℓ N s l n v ω)

/-- the per-test estimate: a saving `X^{-θ}` for each single test of (9), with `θ` fixed
before `ℓ` (and before `Nmax`), uniformly in the test parameters. -/
def eq9_Bnd (cts : ℕ → Ctx)
    (F : (ct : Ctx) → ℝ → (N : ℕ) → Sched ct.H N → ℤ → ℤ → ℕ → (Fin N → Bool) → ℝ) : Prop :=
  ∃ θ : ℝ, 0 < θ ∧ ∃ ℓ1 : ℝ, 0 < ℓ1 ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ1 → ∀ Nmax : ℕ,
    ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ N ≤ Nmax, ∀ s : Sched (cts ν).H N,
      (cts ν).SchedOK s → ∀ l n : ℤ, 1 ≤ |l| → |l| ≤ ((cts ν).L ℓ : ℤ) ^ 100 → 1 ≤ |n| →
        |n| ≤ ((cts ν).L ℓ : ℤ) ^ 100 → ∀ v ∈ C2.endpts (cts ν) ℓ, ∀ ω : Fin N → Bool,
          F (cts ν) ℓ N s l n v ω ≤ C * (cts ν).Xr ^ (-θ)

/-! ### Open analytic inputs (INT §7) -/

/-- distinguished slope `a_0 = P'(z_0)`, `z_0 = x + ∑_h q_h u_h` (no draws). -/
def eq9_a0 (ct : Ctx) (x : ℤ) (M : ℕ) (u : Fin ct.H → ℕ) : ℝ :=
  (((derivative ct.P).eval (x + ∑ h : Fin ct.H, ct.q h M * (u h : ℤ)) : ℤ) : ℝ)

/-- mass, in the `(x, M, u)`-part of the sampling law, of `‖k a_0 / b^w‖ < Y^{-1/4}`. -/
def eq9_bmass (ct : Ctx) (k : ℤ) (w : ℕ) : ℝ :=
  ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ (C2.Mset ct), ∑ u ∈ ct.ubox,
    if eq9_Yq ct ≤ dist1 (k * eq9_a0 ct x M u / (ct.b : ℝ) ^ w) then 0
    else C2.jw ct x M * ∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹

/-! #### The base estimate: transfer (stability, mass) and counting (poly_arc_count) -/

/-- shifting a sum over `ℕ` into a function supported on `[0, N)`. -/
theorem eq9_shift (A : Finset ℕ) (S : ℤ) (Nn : ℕ) (φ : ℤ → ℝ) (hφ0 : ∀ z, 0 ≤ φ z)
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

theorem eq9_basic3 (b : ℕ) (P : ℤ[X]) (hd : P.natDegree = 2) :
    RegimeQ b P (fun pr => 0 < pr.η1 ∧ pr.η1 ≤ Dl P.natDegree pr / 10 ∧ 0 < pr.χ ∧ pr.χ ≤ 1) := by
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
theorem eq9_transfer (hst : claimQ_stability) (hms0 : claimQ_mass) (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : P.natDegree = 2)
    (hlead : 0 < P.leadingCoeff) :
    RegimeQ b P (fun pr => ForBands b P pr (fun cts => ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ F : ℤ → Prop,
        ∑ x ∈ Finset.Ico (cts ν).Xn (2 * (cts ν).Xn), ∑ M ∈ (C2.Mset (cts ν)), ∑ u ∈ (cts ν).ubox,
          (if F ((x : ℤ) + ∑ h : Fin (cts ν).H, (cts ν).q h M * (u h : ℤ)) then 0
            else C2.jw (cts ν) x M * ∏ h : Fin (cts ν).H, (((cts ν).R h : ℝ))⁻¹)
        ≤ (((Finset.range (4 * (cts ν).Xn)).filter (fun x : ℕ => ¬ F x)).card : ℝ) /
            ((4 * (cts ν).Xn : ℕ) : ℝ) + C * (cts ν).Xr ^ (-c))) := by
  refine regimeQ_mono (regimeQ_and (eq9_basic3 b P hd)
    (regimeQ_and (hst b hb P hd hlead) (hms0 b hb P hd hlead))) ?_
  rintro pr ⟨⟨hη, hηΔ, hχ, hχ1⟩, hst, hms⟩ ν1 bands hbands
  obtain ⟨c2, hc2, Cst2, hC2, ν2, H2⟩ := hst ν1 bands hbands
  obtain ⟨cm, hcm, Cm, hCm, νm, Hm⟩ := hms ν1 bands hbands
  refine ⟨min c2 cm, lt_min hc2 hcm, Cst2 + Cm, by positivity, max ν2 νm, fun ν hν F => ?_⟩
  set ct : Ctx := ⟨b, P, pr, ν, bands ν⟩ with hct
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
  have hX1 : 1 ≤ ct.Xr := one_le_pow₀ hb1
  have hX0 : 0 ≤ ct.Xr := by linarith
  have hZ0 : 0 ≤ C2.Z ct 1 := C2.Z_nonneg ct 1
  set D : ℝ := 4 * (ct.Xn : ℝ) * (C2.Mset ct).card with hD
  have hD0 : 0 ≤ D := by positivity
  have hjw : ∀ (x : ℤ) M, C2.jw ct x M = C2.Wext ct 1 x M / C2.Z ct 1 / D := fun x M => rfl
  have hW0 : ∀ (x : ℤ) M, 0 ≤ C2.Wext ct 1 x M := by
    intro x M
    unfold C2.Wext
    split_ifs
    · unfold C2.W
      refine Finset.prod_nonneg fun τ _ => ?_
      unfold ptent
      have : 0 ≤ 1 * ct.sig τ := by unfold Ctx.sig Ctx.Xr; positivity
      exact mul_nonneg (inv_nonneg.2 this) (le_max_left _ _)
    · exact le_rfl
  have hWs : ∀ (x : ℤ) M, C2.Wext ct 1 x M ≠ 0 → 0 ≤ x ∧ x < 4 * (ct.Xn : ℤ) := by
    intro x M h
    unfold C2.Wext at h
    split_ifs at h with h1
    · exact h1
    · exact absurd rfl h
  -- the error bounds
  have hstab := H2 ν (le_trans (le_max_left _ _) hν)
  have hmass := (Hm ν (le_trans (le_max_right _ _) hν)).2
  set K : ℝ := (((Finset.range (4 * ct.Xn)).filter (fun x : ℕ => ¬ F x)).card : ℝ) /
      ((4 * ct.Xn : ℕ) : ℝ) + (Cst2 + Cm) * ct.Xr ^ (-min c2 cm) with hK
  have hpow : ∀ c, min c2 cm ≤ c → ct.Xr ^ (-c) ≤ ct.Xr ^ (-min c2 cm) := fun c hc =>
    Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  -- per u
  have hper : ∀ u ∈ ct.ubox, ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ (C2.Mset ct),
      (if F ((x : ℤ) + ∑ h : Fin ct.H, ct.q h M * (u h : ℤ)) then 0 else C2.jw ct x M) ≤ K := by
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
    have hsplit : ∀ (x : ℕ) M, (if F ((x : ℤ) + S M) then 0 else C2.jw ct x M) ≤
        (if F ((x : ℤ) + S M) then 0 else C2.Wext ct 1 ((x : ℤ) + S M) M / C2.Z ct 1 / D) +
        |C2.Wext ct 1 ((x : ℤ) + S M) M - C2.Wext ct 1 x M| / C2.Z ct 1 / D := by
      intro x M
      have hE : 0 ≤ |C2.Wext ct 1 ((x : ℤ) + S M) M - C2.Wext ct 1 x M| / C2.Z ct 1 / D := by positivity
      split_ifs
      · linarith
      · rw [hjw, ← add_div, ← add_div]
        refine div_le_div_of_nonneg_right (div_le_div_of_nonneg_right ?_ hZ0) hD0
        have := le_abs_self (C2.Wext ct 1 x M - C2.Wext ct 1 ((x : ℤ) + S M) M)
        rw [abs_sub_comm] at this
        linarith
    -- main part
    have hmain : ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ (C2.Mset ct),
        (if F ((x : ℤ) + S M) then 0 else C2.Wext ct 1 ((x : ℤ) + S M) M / C2.Z ct 1 / D)
        ≤ (((Finset.range (4 * ct.Xn)).filter (fun x : ℕ => ¬ F x)).card : ℝ) /
            ((4 * ct.Xn : ℕ) : ℝ) + Cm * ct.Xr ^ (-cm) := by
      rw [Finset.sum_comm]
      have h1 : ∀ M ∈ (C2.Mset ct), ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn),
          (if F ((x : ℤ) + S M) then 0 else C2.Wext ct 1 ((x : ℤ) + S M) M / C2.Z ct 1 / D)
          ≤ ∑ x ∈ Finset.range (4 * ct.Xn), (if F (x : ℤ) then 0 else C2.jw ct x M) := by
        intro M _
        refine eq9_shift _ (S M) (4 * ct.Xn)
          (fun z => if F z then 0 else C2.Wext ct 1 z M / C2.Z ct 1 / D) (fun z => ?_) (fun z hz => ?_)
        · split_ifs
          · exact le_rfl
          · exact div_nonneg (div_nonneg (hW0 _ _) hZ0) hD0
        · split_ifs at hz with hF
          · exact absurd rfl hz
          · have : C2.Wext ct 1 z M ≠ 0 := by
              intro h0; apply hz; rw [h0]; simp
            have := hWs z M this
            exact ⟨this.1, by exact_mod_cast this.2⟩
      refine (Finset.sum_le_sum h1).trans ?_
      rw [Finset.sum_comm]
      have h2 : ∀ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ (C2.Mset ct),
          (if F (x : ℤ) then 0 else C2.jw ct x M)
          ≤ (if F (x : ℤ) then 0 else ((4 * ct.Xn : ℕ) : ℝ)⁻¹) +
            |∑ M ∈ (C2.Mset ct), C2.jw ct x M - ((4 * ct.Xn : ℕ) : ℝ)⁻¹| := by
        intro x _
        split_ifs
        · simp
        · have := le_abs_self (∑ M ∈ (C2.Mset ct), C2.jw ct x M - ((4 * ct.Xn : ℕ) : ℝ)⁻¹)
          linarith
      refine (Finset.sum_le_sum h2).trans ?_
      rw [Finset.sum_add_distrib]
      refine add_le_add (le_of_eq ?_) hmass
      rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul,
        div_eq_mul_inv]
    -- error part
    have herr : ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ (C2.Mset ct),
        |C2.Wext ct 1 ((x : ℤ) + S M) M - C2.Wext ct 1 x M| / C2.Z ct 1 / D ≤ Cst2 * ct.Xr ^ (-c2) := by
      refine le_trans ?_ hst'
      have hinj : Set.InjOn (fun x : ℕ => (x : ℤ)) ((Finset.Ico ct.Xn (2 * ct.Xn) : Finset ℕ) : Set ℕ) := by
        intro x _ y _ h; simpa using h
      rw [← Finset.sum_image (f := fun z : ℤ => ∑ M ∈ (C2.Mset ct),
        |C2.Wext ct 1 (z + S M) M - C2.Wext ct 1 z M| / C2.Z ct 1 / D) hinj]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun z _ _ =>
        Finset.sum_nonneg fun M _ => by positivity)
      intro z hz
      simp only [Finset.mem_image, Finset.mem_Ico] at hz
      obtain ⟨x, ⟨h1, h2⟩, rfl⟩ := hz
      rw [Finset.mem_Ico]
      change -(ct.Xn : ℤ) ≤ (x : ℤ) ∧ (x : ℤ) < 5 * (ct.Xn : ℤ)
      constructor <;> omega
    calc ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ (C2.Mset ct),
          (if F ((x : ℤ) + S M) then 0 else C2.jw ct x M)
        ≤ ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ (C2.Mset ct),
          ((if F ((x : ℤ) + S M) then 0 else C2.Wext ct 1 ((x : ℤ) + S M) M / C2.Z ct 1 / D) +
            |C2.Wext ct 1 ((x : ℤ) + S M) M - C2.Wext ct 1 x M| / C2.Z ct 1 / D) :=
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
  calc ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ (C2.Mset ct), ∑ u ∈ ct.ubox,
        (if F ((x : ℤ) + ∑ h : Fin ct.H, ct.q h M * (u h : ℤ)) then 0
          else C2.jw ct x M * ∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹)
      = ∑ u ∈ ct.ubox, (∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹) *
          ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ (C2.Mset ct),
            (if F ((x : ℤ) + ∑ h : Fin ct.H, ct.q h M * (u h : ℤ)) then 0 else C2.jw ct x M) := by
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

theorem eq9_dist1_int (m Bn : ℤ) (hB : 0 < Bn) (hm0 : m ≠ 0) (hm : |m| < Bn) :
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

theorem eq9_tend (b : ℕ) (hb : 2 ≤ b) (s : ℝ) (hs : 0 < s) (K : ℝ) :
    ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → K ≤ ((b : ℝ) ^ ν) ^ s := by
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have ht : Filter.Tendsto (fun ν : ℕ => ((b : ℝ) ^ ν) ^ s) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hs).comp (tendsto_pow_atTop_atTop_of_one_lt hb1)
  exact Filter.eventually_atTop.1 (ht.eventually_ge_atTop K)

/-- Counting (INT (3) on the leading coefficient + Erdős–Turán, `H4.poly_arc_count`):
for `x` uniform on `[0, 4X)` the arc `‖k P'(x)/b^w‖ < Y^{-1/4}` has density `≤ C X^{-θ}`
when `k ≠ 0`, `b^w ≤ X^{.9}`, `|k| Y^{.008} ≤ b^w` and `Y ≥ X^{θ_Y}`. -/
theorem eq9_count (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : P.natDegree = 2)
    (θY : ℝ) (hθY : 0 < θY) :
    ∃ θ : ℝ, 0 < θ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ Y : ℝ,
      ((b : ℝ) ^ ν) ^ θY ≤ Y → ∀ (k : ℤ) (w : ℕ), k ≠ 0 →
        (b : ℝ) ^ w ≤ ((b : ℝ) ^ ν) ^ (0.9 : ℝ) → (|k| : ℝ) * Y ^ (0.008 : ℝ) ≤ (b : ℝ) ^ w →
        (((Finset.range (4 * b ^ ν)).filter (fun x : ℕ => ¬ (Y ^ (-(1 / 4 : ℝ)) ≤
          dist1 (k * (((derivative P).eval (x : ℤ) : ℤ) : ℝ) / (b : ℝ) ^ w)))).card : ℝ) /
          ((4 * b ^ ν : ℕ) : ℝ) ≤ C * ((b : ℝ) ^ ν) ^ (-θ) := by
  set h : ℕ := P.natDegree - 1 with hh
  have hh2 : h = 1 := by omega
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
  have hdR : (2 : ℝ) ≤ P.natDegree := by rw [hd]; norm_num
  have hhR : (h : ℝ) ≤ P.natDegree := by exact_mod_cast (by omega : h ≤ P.natDegree)
  have hh0R : (0 : ℝ) ≤ h := Nat.cast_nonneg _
  set τ : ℝ := min (θY / (1000 * (K0 + P.natDegree))) (1 / (100 * (K0 + P.natDegree))) with hτdef
  have hKd : 0 < K0 + P.natDegree := by positivity
  have hτ : 0 < τ := lt_min (by positivity) (by positivity)
  have hτ1 : τ * (K0 + 1) ≤ θY / 1000 := by
    have h1 : τ ≤ θY / (1000 * (K0 + P.natDegree)) := min_le_left _ _
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  have hτ2 : τ * (K0 + h) ≤ 1 / 100 := by
    have h1 : τ ≤ 1 / (100 * (K0 + P.natDegree)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  have hτK : τ * K0 ≤ 1 / 4 := by nlinarith
  refine ⟨min (θY / 4) (τ / 2), lt_min (by positivity) (by positivity), 16, by norm_num, ?_⟩
  obtain ⟨n1, H1⟩ := eq9_tend b hb τ hτ 2
  obtain ⟨n2, H2⟩ := eq9_tend b hb (1 / 100) (by norm_num) C0
  obtain ⟨n3, H3⟩ := eq9_tend b hb (0.007 * θY) (by positivity) (C0 * a1 + 1)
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
  have hC0X : C0 ≤ X ^ (1 / 100 : ℝ) := H2 ν (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν)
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
    calc C0 * X ^ (τ * K0) ≤ X ^ (1 / 100 : ℝ) * X ^ (1 / 4 : ℝ) :=
          mul_le_mul hC0X a (by positivity) (by positivity)
      _ = X ^ (26 / 100 : ℝ) := by rw [← Real.rpow_add hX0]; norm_num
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
    have hd1 := eq9_dist1_int m Bn hBpos hm0 hmB
    have heq : (q : ℝ) * c h = (m : ℝ) / (Bn : ℝ) := by
      rw [hBnR, hm, hc]; push_cast; ring
    rw [heq]
    refine lt_of_lt_of_le ?_ hd1
    -- size of the left side
    have hHh : (Hn : ℝ) ^ h ≤ X ^ (τ * h) := by
      calc (Hn : ℝ) ^ h ≤ (X ^ τ) ^ h := pow_le_pow_left₀ (Nat.cast_nonneg _) hHle h
        _ = X ^ (τ * h) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hX0.le]
    have hNh : X ^ (1 : ℝ) ≤ (N : ℝ) ^ h := by
      rw [hN, hh2, pow_one, Real.rpow_one]; linarith
    have hX2 : 0 < X ^ (1 : ℝ) := by positivity
    have hlhs : C0 * T ^ K0 * Hn ^ h / (N : ℝ) ^ h ≤ X ^ (-(19 / 20 : ℝ)) := by
      rw [div_le_iff₀ (lt_of_lt_of_le hX2 hNh), hTK]
      calc C0 * X ^ (τ * K0) * (Hn : ℝ) ^ h ≤ X ^ (1 / 100 : ℝ) * X ^ (τ * K0) * X ^ (τ * h) := by
            gcongr
        _ = X ^ (1 / 100 + τ * K0 + τ * h) := by rw [Real.rpow_add hX0, Real.rpow_add hX0]
        _ ≤ X ^ (1 / 20 : ℝ) := hrp _ _ (by nlinarith)
        _ = X ^ (-(19 / 20 : ℝ)) * X ^ (1 : ℝ) := by rw [← Real.rpow_add hX0]; norm_num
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

theorem eq9_L_le_Y (ct : Ctx) (hb : 2 ≤ ct.b) : (ct.L 1 : ℝ) ≤ max 1 (ct.Y : ℝ) := by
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
`eq9_transfer` (Section 5) and `eq9_count` ((3) + Erdős–Turán). -/
theorem eq9_base (hst : claimQ_stability) (hms0 : claimQ_mass) (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : P.natDegree = 2)
    (hlead : 0 < P.leadingCoeff) :
    RegimeQ b P (fun pr => ForBands b P pr (fun cts => ∃ θ : ℝ, 0 < θ ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ (k : ℤ) (w : ℕ), k ≠ 0 → w ≤ (cts ν).A →
        (|k| : ℝ) * ((cts ν).Y : ℝ) ^ (0.008 : ℝ) ≤ ((cts ν).b : ℝ) ^ w →
        eq9_bmass (cts ν) k w ≤ C * (cts ν).Xr ^ (-θ))) := by
  refine regimeQ_mono (regimeQ_and (eq9_transfer hst hms0 b hb P hd hlead)
    (claimQ_L_growth_holds b hb P hd)) ?_
  rintro pr ⟨htr, hLg⟩ ν1 bands hbands
  obtain ⟨c, hc, C, hC, νt, Ht⟩ := htr ν1 bands hbands
  obtain ⟨θY, hθY, νL, HL⟩ := hLg ν1 bands hbands 1 one_pos
  obtain ⟨θ, hθ, Ck, hCk, νk, Hk⟩ := eq9_count b hb P hd θY hθY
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
    have h2 := eq9_L_le_Y ct hb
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
  have h1 := Ht ν hνt (fun z => eq9_Yq ct ≤
    dist1 (k * (((derivative P).eval z : ℤ) : ℝ) / (b : ℝ) ^ w))
  have h2 := Hk ν hνk (ct.Y : ℝ) hY k w hk hbw hkw
  have hpow : ∀ e, min θ c ≤ e → ((b : ℝ) ^ ν) ^ (-e) ≤ ((b : ℝ) ^ ν) ^ (-min θ c) :=
    fun e he => Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have a1 := mul_le_mul_of_nonneg_left (hpow θ (min_le_left _ _)) hCk
  have a2 := mul_le_mul_of_nonneg_left (hpow c (min_le_right _ _)) hC
  have h1' : eq9_bmass ct k w ≤ _ := h1
  have h2' : (((Finset.range (4 * ct.Xn)).filter (fun x : ℕ => ¬ (eq9_Yq ct ≤
      dist1 (k * (((derivative P).eval (x : ℤ) : ℤ) : ℝ) / (b : ℝ) ^ w)))).card : ℝ) /
      ((4 * ct.Xn : ℕ) : ℝ) ≤ Ck * ((b : ℝ) ^ ν) ^ (-θ) := h2
  show eq9_bmass ct k w ≤ (Ck + C) * ((b : ℝ) ^ ν) ^ (-min θ c)
  have h1'' : eq9_bmass ct k w ≤ _ + C * ((b : ℝ) ^ ν) ^ (-c) := h1'
  nlinarith

/-- failing mass of the first test at the distinguished corner `ω = 0` (zero for `ω ≠ 0`). -/
def eq9_F1z (ct : Ctx) (_ℓ : ℝ) (N : ℕ) (s : Sched ct.H N) (_l n : ℤ) (v : ℕ)
    (ω : Fin N → Bool) : ℝ :=
  eq9_smass ct s (fun x M u t t' =>
    (ω ≠ fun _ => false) ∨ eq9_T1 ct s x M u t t' n v ω)

/-- failing mass of the first test at a corner `ω ≠ 0` (zero for `ω = 0`). -/
def eq9_F1p (ct : Ctx) (_ℓ : ℝ) (N : ℕ) (s : Sched ct.H N) (_l n : ℤ) (v : ℕ)
    (ω : Fin N → Bool) : ℝ :=
  eq9_smass ct s (fun x M u t t' =>
    (ω = fun _ => false) ∨ eq9_T1 ct s x M u t t' n v ω)



/-! ### Union over the tests (proved) -/

theorem eq9_basic (b : ℕ) (P : ℤ[X]) :
    RegimeQ b P (fun pr => 0 < pr.η1 ∧ 0 < pr.χ ∧ pr.χ ≤ 1) := by
  intro m E hE a0 c0 l' ha1 ha2 hc0 hs CP hCP
  exact ⟨0, fun k _ _ => ⟨1, one_pos, fun η1 h1 _ => ⟨1, one_pos, fun χ h3 h4 => ⟨h1, h3, h4.le⟩⟩⟩⟩

theorem eq9_bnd_max (cts : ℕ → Ctx) (hX : ∀ ν, 1 ≤ (cts ν).Xr)
    (F G : (ct : Ctx) → ℝ → (N : ℕ) → Sched ct.H N → ℤ → ℤ → ℕ → (Fin N → Bool) → ℝ)
    (hF : eq9_Bnd cts F) (hG : eq9_Bnd cts G) :
    eq9_Bnd cts (fun ct ℓ N s l n v ω => max (F ct ℓ N s l n v ω) (G ct ℓ N s l n v ω)) := by
  obtain ⟨θ1, hθ1, ℓ1, hℓ1, H1⟩ := hF
  obtain ⟨θ2, hθ2, ℓ2, hℓ2, H2⟩ := hG
  refine ⟨min θ1 θ2, lt_min hθ1 hθ2, min ℓ1 ℓ2, lt_min hℓ1 hℓ2, fun ℓ hℓ hℓ' Nmax => ?_⟩
  obtain ⟨C1, hC1, ν1, K1⟩ := H1 ℓ hℓ (lt_of_lt_of_le hℓ' (min_le_left _ _)) Nmax
  obtain ⟨Cst2, hC2, ν2, K2⟩ := H2 ℓ hℓ (lt_of_lt_of_le hℓ' (min_le_right _ _)) Nmax
  refine ⟨max C1 Cst2, le_trans hC1 (le_max_left _ _), max ν1 ν2,
    fun ν hν N hN s hs l n h1 h2 h3 h4 v hv ω => ?_⟩
  have hX0 : 0 ≤ (cts ν).Xr := by linarith [hX ν]
  have mono : ∀ θ, min θ1 θ2 ≤ θ → ∀ C0, C0 ≤ max C1 Cst2 → 0 ≤ C0 →
      C0 * (cts ν).Xr ^ (-θ) ≤ max C1 Cst2 * (cts ν).Xr ^ (-min θ1 θ2) := by
    intro θ hθ C0 hC0 hC00
    exact mul_le_mul hC0 (Real.rpow_le_rpow_of_exponent_le (hX ν) (by linarith))
      (Real.rpow_nonneg hX0 _) (le_trans hC00 hC0)
  exact max_le
    ((K1 ν (le_of_max_le_left hν) N hN s hs l n h1 h2 h3 h4 v hv ω).trans
      (mono θ1 (min_le_left _ _) C1 (le_max_left _ _) hC1))
    ((K2 ν (le_of_max_le_right hν) N hN s hs l n h1 h2 h3 h4 v hv ω).trans
      (mono θ2 (min_le_right _ _) Cst2 (le_max_right _ _) hC2))

/-- union bound: a sample failing `Q` fails some `Q_i`, `i ∈ I`. -/
theorem eq9_union (ct : Ctx) {N : ℕ} (s : Sched ct.H N) {ι : Type} (I : Finset ι)
    (Q : ℤ → ℕ → (Fin ct.H → ℕ) → (Fin N → ℕ) → (Fin N → ℕ) → Prop)
    (Qi : ι → ℤ → ℕ → (Fin ct.H → ℕ) → (Fin N → ℕ) → (Fin N → ℕ) → Prop)
    (h : ∀ x M u t t', ¬ Q x M u t t' → ∃ i ∈ I, ¬ Qi i x M u t t') :
    eq9_smass ct s Q ≤ ∑ i ∈ I, eq9_smass ct s (Qi i) := by
  unfold eq9_smass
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
  have hw := C2.lawW_nonneg ct s (x : ℤ) M u t t'
  have hnn : ∀ i ∈ I, 0 ≤ (if Qi i x M u t t' then (0 : ℝ) else C2.lawW ct s x M u t t') :=
    fun i _ => by split_ifs <;> [exact le_rfl; exact hw]
  by_cases hq : Q x M u t t'
  · rw [if_pos hq]; exact sum_nonneg hnn
  · obtain ⟨i, hi, hni⟩ := h _ _ _ _ _ hq
    rw [if_neg hq]
    calc C2.lawW ct s x M u t t' = (if Qi i x M u t t' then (0 : ℝ) else C2.lawW ct s x M u t t') := by
          rw [if_neg hni]
      _ ≤ _ := single_le_sum (f := fun i => if Qi i x M u t t' then (0 : ℝ)
          else C2.lawW ct s x M u t t') hnn hi

/-- the test set of `l` (and of `n`). -/
def eq9_Tset (Lc : ℤ) : Finset ℤ := (Finset.Icc (-Lc) Lc).filter fun l => 1 ≤ |l|

/-- the predicate of test number `j`. -/
def eq9_Q (ct : Ctx) {N : ℕ} (s : Sched ct.H N) (ℓ : ℝ)
    (i : (ℤ × ℤ × ℕ × (Fin N → Bool)) × Fin 4) :
    ℤ → ℕ → (Fin ct.H → ℕ) → (Fin N → ℕ) → (Fin N → ℕ) → Prop :=
  fun x M u t t' =>
    if i.2 = 0 then eq9_T1 ct s x M u t t' i.1.2.1 i.1.2.2.1 i.1.2.2.2
    else if i.2 = 1 then eq9_T2 ct s ℓ x M u t t' i.1.1
    else if i.2 = 2 then (i.1.2.2.2 ≠ fun _ => false) ∨
      eq9_T3 ct s x M u t t' i.1.1 i.1.2.1 i.1.2.2.1 i.1.2.2.2
    else (i.1.2.2.2 = fun _ => false) ∨
      eq9_T3 ct s x M u t t' i.1.1 i.1.2.1 i.1.2.2.1 i.1.2.2.2

theorem eq9_det (ct : Ctx) {N : ℕ} (s : Sched ct.H N) (ℓ E : ℝ)
    (hE : ∀ l n : ℤ, 1 ≤ |l| → |l| ≤ (ct.L ℓ : ℤ) ^ 100 → 1 ≤ |n| →
      |n| ≤ (ct.L ℓ : ℤ) ^ 100 → ∀ v ∈ C2.endpts ct ℓ, ∀ ω : Fin N → Bool,
        eq9_Fall ct ℓ N s l n v ω ≤ E) :
    C2.failMass ct s ℓ ≤
      ((eq9_Tset ((ct.L ℓ : ℤ) ^ 100)).card *
        ((eq9_Tset ((ct.L ℓ : ℤ) ^ 100)).card * ((C2.endpts ct ℓ).card * 2 ^ N)) * 4 : ℕ) * E := by
  set T := eq9_Tset ((ct.L ℓ : ℤ) ^ 100) with hT
  set I : Finset ((ℤ × ℤ × ℕ × (Fin N → Bool)) × Fin 4) :=
    (T ×ˢ T ×ˢ C2.endpts ct ℓ ×ˢ (Finset.univ : Finset (Fin N → Bool))) ×ˢ Finset.univ with hI
  have hcard : I.card = T.card * (T.card * ((C2.endpts ct ℓ).card * 2 ^ N)) * 4 := by
    simp [hI, Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_bool]
  have hfail : C2.failMass ct s ℓ = eq9_smass ct s (fun x M u t t' => C2.pass9 ct s ℓ x M u t t') :=
    rfl
  have hmemT : ∀ l, l ∈ T ↔ 1 ≤ |l| ∧ |l| ≤ (ct.L ℓ : ℤ) ^ 100 := by
    intro l
    simp only [hT, eq9_Tset, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h3, abs_le.2 ⟨h1, h2⟩⟩
    · rintro ⟨h3, h4⟩; exact ⟨abs_le.1 h4, h3⟩
  rw [hfail]
  refine (eq9_union ct s I _ (eq9_Q ct s ℓ) ?_).trans ?_
  · intro x M u t t' hq
    rw [eq9_pass9_iff] at hq
    push_neg at hq
    obtain ⟨l, n, hl1, hl2, hn1, hn2, v, hv, ω, hfail⟩ := hq
    have hmem : ∀ j : Fin 4, ((l, n, v, ω), j) ∈ I := fun j => by
      simp only [hI, Finset.mem_product, Finset.mem_univ, and_true]
      exact ⟨(hmemT l).2 ⟨hl1, hl2⟩, (hmemT n).2 ⟨hn1, hn2⟩, hv⟩
    by_cases h1 : eq9_T1 ct s x M u t t' n v ω
    · by_cases h2 : eq9_T2 ct s ℓ x M u t t' l
      · have h3 := hfail h1 h2
        by_cases hω : ω = fun _ => false
        · refine ⟨((l, n, v, ω), 2), hmem 2, ?_⟩
          simp only [eq9_Q]
          simp only [show (2 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 1 by decide, if_false,
            if_true]
          push_neg
          exact ⟨hω, h3⟩
        · refine ⟨((l, n, v, ω), 3), hmem 3, ?_⟩
          simp only [eq9_Q]
          simp only [show (3 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 1 by decide,
            show (3 : Fin 4) ≠ 2 by decide, if_false]
          push_neg
          exact ⟨hω, h3⟩
      · refine ⟨((l, n, v, ω), 1), hmem 1, ?_⟩
        simp only [eq9_Q]
        simp only [show (1 : Fin 4) ≠ 0 by decide, if_false, if_true]
        exact h2
    · refine ⟨((l, n, v, ω), 0), hmem 0, ?_⟩
      simp only [eq9_Q, if_true]
      exact h1
  · rw [← hcard]
    have : ∀ i ∈ I, eq9_smass ct s (eq9_Q ct s ℓ i) ≤ E := by
      rintro ⟨⟨l, n, v, ω⟩, j⟩ hi
      simp only [hI, Finset.mem_product, Finset.mem_univ, and_true] at hi
      obtain ⟨hl, hn, hv⟩ := hi
      have hb := hE l n ((hmemT l).1 hl).1 ((hmemT l).1 hl).2 ((hmemT n).1 hn).1
        ((hmemT n).1 hn).2 v hv ω
      unfold eq9_Fall at hb
      refine le_trans ?_ hb
      fin_cases j
      · exact (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
      · exact (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
      · exact (le_max_right _ _).trans (le_max_left _ _)
      · exact le_max_right _ _
    calc ∑ i ∈ I, eq9_smass ct s (eq9_Q ct s ℓ i) ≤ ∑ _i ∈ I, E := sum_le_sum this
      _ = (I.card : ℝ) * E := by rw [Finset.sum_const, nsmul_eq_mul]

/-! ### Counting the tests -/

theorem eq9_cardT (Lc : ℤ) (h : 0 ≤ Lc) :
    ((eq9_Tset Lc).card : ℝ) ≤ 2 * Lc + 1 := by
  have h1 := Finset.card_filter_le (Finset.Icc (-Lc) Lc) (fun l : ℤ => 1 ≤ |l|)
  rw [Int.card_Icc] at h1
  have h2 : ((Lc + 1 - -Lc).toNat : ℤ) = 2 * Lc + 1 := by
    rw [Int.toNat_of_nonneg (by omega)]; ring
  have h3 : (((Lc + 1 - -Lc).toNat : ℕ) : ℝ) = 2 * Lc + 1 := by exact_mod_cast h2
  calc ((eq9_Tset Lc).card : ℝ) ≤ ((Lc + 1 - -Lc).toNat : ℕ) := by
        unfold eq9_Tset; exact_mod_cast h1
    _ = _ := h3

theorem eq9_card_endpts (ct : Ctx) (ℓ : ℝ) : ((C2.endpts ct ℓ).card : ℝ) ≤ ct.ν + 2 := by
  have h1 : (C2.endpts ct ℓ).card ≤ ct.A + 1 + 1 := by
    unfold C2.endpts
    refine (Finset.card_insert_le _ _).trans ?_
    have := Finset.card_filter_le (Finset.range (ct.A + 1))
      (fun v => C2.v0 ct ℓ ≤ v ∧ ct.lexp ℓ ∣ v - C2.v0 ct ℓ)
    rw [Finset.card_range] at this
    omega
  have h2 : (ct.A : ℝ) ≤ ct.ν := by
    unfold Ctx.A Aex
    have hν : (0 : ℝ) ≤ ct.ν := by positivity
    calc (⌊(0.9 : ℝ) * ct.ν⌋₊ : ℝ) ≤ (0.9 : ℝ) * ct.ν := Nat.floor_le (by positivity)
      _ ≤ ct.ν := by linarith
  have h3 : ((C2.endpts ct ℓ).card : ℝ) ≤ (ct.A : ℝ) + 1 + 1 := by exact_mod_cast h1
  linarith

theorem eq9_L_le (ct : Ctx) (hb : 2 ≤ ct.b) (ℓ : ℝ) (hℓ : 0 ≤ ℓ) (hη : 0 < ct.pr.η1)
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

theorem eq9_nu_le (b : ℕ) (hb : 2 ≤ b) (ε : ℝ) (hε : 0 < ε) (ν : ℕ) :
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
theorem eq9_step (ct : Ctx) (hb : 2 ≤ ct.b) (hη : 0 < ct.pr.η1) (hχ : 0 < ct.pr.χ)
    (hχ1 : ct.pr.χ ≤ 1) (θ ℓ : ℝ) (hθ : 0 < θ) (hℓ : 0 < ℓ)
    (hℓθ : 100 * (ℓ * ct.pr.η1) ≤ θ / 8) (C : ℝ) (hC : 0 ≤ C) {N : ℕ} (Nmax : ℕ) (hN : N ≤ Nmax)
    (s : Sched ct.H N)
    (hE : ∀ l n : ℤ, 1 ≤ |l| → |l| ≤ (ct.L ℓ : ℤ) ^ 100 → 1 ≤ |n| →
      |n| ≤ (ct.L ℓ : ℤ) ^ 100 → ∀ v ∈ C2.endpts ct ℓ, ∀ ω : Fin N → Bool,
        eq9_Fall ct ℓ N s l n v ω ≤ C * ct.Xr ^ (-θ)) :
    C2.failMass ct s ℓ ≤
      (36 * (2 + 1 / (θ / 4 * Real.log 2)) * 2 ^ Nmax * C) * ct.Xr ^ (-(θ / 2)) := by
  have hb1 : (1 : ℝ) < ct.b := by exact_mod_cast (by omega : 1 < ct.b)
  have hX1 : 1 ≤ ct.Xr := one_le_pow₀ hb1.le
  have hX0 : 0 < ct.Xr := by linarith
  have hdet := eq9_det ct s ℓ _ hE
  set T := eq9_Tset ((ct.L ℓ : ℤ) ^ 100) with hT
  set K : ℝ := 2 + 1 / (θ / 4 * Real.log 2) with hK
  set q : ℝ := ct.Xr ^ (θ / 8) with hq
  have hq0 : 0 ≤ q := by positivity
  -- L ≥ 1 and L^100 ≤ q
  have hL1 : (1 : ℝ) ≤ ct.L ℓ := by
    unfold Ctx.L; push_cast; exact one_le_pow₀ hb1.le
  have hLq : (ct.L ℓ : ℝ) ^ 100 ≤ q := by
    have h1 := eq9_L_le ct hb ℓ hℓ.le hη hχ hχ1
    have h2 : (ct.L ℓ : ℝ) ^ 100 ≤ (ct.Xr ^ (ℓ * ct.pr.η1)) ^ (100 : ℕ) :=
      pow_le_pow_left₀ (by positivity) h1 100
    rw [← Real.rpow_natCast (ct.Xr ^ (ℓ * ct.pr.η1)) 100, ← Real.rpow_mul hX0.le] at h2
    refine h2.trans (Real.rpow_le_rpow_of_exponent_le hX1 ?_)
    push_cast; linarith
  have hTc : (T.card : ℝ) ≤ 3 * q := by
    have h := eq9_cardT ((ct.L ℓ : ℤ) ^ 100) (by positivity)
    push_cast at h
    have : (1 : ℝ) ≤ (ct.L ℓ : ℝ) ^ 100 := one_le_pow₀ hL1
    linarith
  have hEc : ((C2.endpts ct ℓ).card : ℝ) ≤ K * q ^ 2 := by
    have h1 := eq9_card_endpts ct ℓ
    have h2 := eq9_nu_le ct.b hb (θ / 4) (by positivity) ct.ν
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
  calc (T.card : ℝ) * ((T.card : ℝ) * (((C2.endpts ct ℓ).card : ℝ) * 2 ^ N)) * 4 * (C * ct.Xr ^ (-θ))
      ≤ (3 * q) * ((3 * q) * ((K * q ^ 2) * 2 ^ Nmax)) * 4 * (C * ct.Xr ^ (-θ)) := by
        gcongr
    _ = 36 * K * 2 ^ Nmax * C * (q ^ 4 * ct.Xr ^ (-θ)) := by ring
    _ = _ := by rw [hq4]

/-! ### Reductions of the distinguished-corner tests to `eq9_base` (proved) -/

theorem eq9_smass_anti (ct : Ctx) {N : ℕ} (s : Sched ct.H N)
    (Q1 Q2 : ℤ → ℕ → (Fin ct.H → ℕ) → (Fin N → ℕ) → (Fin N → ℕ) → Prop)
    (h : ∀ x M u t t', Q1 x M u t t' → Q2 x M u t t') :
    eq9_smass ct s Q2 ≤ eq9_smass ct s Q1 := by
  unfold eq9_smass
  refine sum_le_sum fun x _ => sum_le_sum fun M _ => sum_le_sum fun u _ =>
    sum_le_sum fun t _ => sum_le_sum fun t' _ => ?_
  have hw := C2.lawW_nonneg ct s (x : ℤ) M u t t'
  by_cases h1 : Q1 x M u t t'
  · rw [if_pos (h _ _ _ _ _ h1), if_pos h1]
  · rw [if_neg h1]; split_ifs <;> [exact hw; exact le_rfl]

theorem eq9_smass_true (ct : Ctx) {N : ℕ} (s : Sched ct.H N)
    (Q : ℤ → ℕ → (Fin ct.H → ℕ) → (Fin N → ℕ) → (Fin N → ℕ) → Prop)
    (h : ∀ x M u t t', Q x M u t t') : eq9_smass ct s Q ≤ 0 := by
  unfold eq9_smass
  refine le_of_eq ?_
  refine sum_eq_zero fun x _ => sum_eq_zero fun M _ => sum_eq_zero fun u _ =>
    sum_eq_zero fun t _ => sum_eq_zero fun t' _ => ?_
  rw [if_pos (h _ _ _ _ _)]

theorem eq9_drawsum (ct : Ctx) {N : ℕ} (s : Sched ct.H N) (hs : ct.SchedOK s) (x : ℤ)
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
  refine H4.Int.claim_law_mass_abs (fun i => Finset.range (ct.G (s.band i))) (fun i => (s.band i : ℕ))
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
theorem eq9_drawfree (ct : Ctx) {N : ℕ} (s : Sched ct.H N) (hs : ct.SchedOK s)
    (Q : ℤ → ℕ → (Fin ct.H → ℕ) → Prop) :
    eq9_smass ct s (fun x M u _ _ => Q x M u) ≤
      ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ (C2.Mset ct), ∑ u ∈ ct.ubox,
        if Q x M u then 0 else C2.jw ct x M * ∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹ := by
  unfold eq9_smass
  refine sum_le_sum fun x _ => sum_le_sum fun M _ => sum_le_sum fun u _ => ?_
  by_cases hq : Q x M u
  · simp [hq]
  · simp only [hq, if_false]
    have hA0 : 0 ≤ C2.jw ct x M * ∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹ :=
      mul_nonneg (C2.jw_nonneg ct _ _) (Finset.prod_nonneg fun _ _ => inv_nonneg.2 (Nat.cast_nonneg _))
    calc ∑ t ∈ ct.tbox s, ∑ t' ∈ ct.tbox s, C2.lawW ct s x M u t t'
        = (C2.jw ct x M * ∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹) *
          ∑ t ∈ ct.tbox s, ∑ t' ∈ ct.tbox s, ∏ i, (ct.dlaw (s.band i) M (s.hi i)
            (ct.cornerPos s x M u t t' i) (t i) *
          ct.dlaw (s.band i) M (s.hi i) (ct.cornerPos s x M u t t' i) (t' i)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [Finset.mul_sum]
          rfl
      _ ≤ (C2.jw ct x M * ∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹) * 1 :=
          mul_le_mul_of_nonneg_left (eq9_drawsum ct s hs x M u) hA0
      _ = _ := mul_one _

theorem eq9_a_zero (ct : Ctx) {N : ℕ} (s : Sched ct.H N) (x : ℤ) (M : ℕ)
    (u : Fin ct.H → ℕ) (t t' : Fin N → ℕ) :
    eq9_a ct s x M u t t' (fun _ => false) = eq9_a0 ct x M u := by
  simp [eq9_a, eq9_a0, Ctx.zc]

/-- the base mass bounds the mass of any `(x, M, u)`-test equivalent to the arc test. -/
theorem eq9_to_base (ct : Ctx) {N : ℕ} (s : Sched ct.H N) (hs : ct.SchedOK s)
    (Q : ℤ → ℕ → (Fin ct.H → ℕ) → (Fin N → ℕ) → (Fin N → ℕ) → Prop) (k : ℤ) (w : ℕ)
    (h : ∀ x M u t t', eq9_Yq ct ≤ dist1 (k * eq9_a0 ct x M u / (ct.b : ℝ) ^ w) →
      Q x M u t t') :
    eq9_smass ct s Q ≤ eq9_bmass ct k w :=
  (eq9_smass_anti ct s _ Q h).trans (eq9_drawfree ct s hs _)

/-- numerical facts at one scale (`η₁ ≤ 1/1000`, `ℓ ≤ 10^{-5}`, `ℓ'' ≥ 1`, `ν ≥ 100`). -/
theorem eq9_num (ct : Ctx) (hb : 2 ≤ ct.b) (hη' : ct.pr.η1 ≤ 1 / 1000)
    (hη : 0 < ct.pr.η1) (hχ : 0 < ct.pr.χ) (hχ1 : ct.pr.χ ≤ 1) (ℓ : ℝ) (hℓ : 0 < ℓ)
    (hℓ' : ℓ ≤ 1 / 100000) (hlexp : 1 ≤ ct.lexp ℓ) (hν : 100 ≤ ct.ν) :
    C2.v0 ct ℓ ≤ (C2.B ct) ∧ (C2.B ct) ≤ ct.A ∧
    (∀ m : ℤ, |m| ≤ (ct.L ℓ : ℤ) ^ 100 →
      (|m| : ℝ) * (ct.Y : ℝ) ^ (0.008 : ℝ) * (ct.b : ℝ) ^ C2.v0 ct ℓ ≤ (ct.b : ℝ) ^ (C2.B ct)) ∧
    (∀ m : ℤ, |m| ≤ (ct.L ℓ : ℤ) ^ 100 →
      2 * ((|m| : ℝ) * (ct.Y : ℝ) ^ (0.008 : ℝ)) ≤ (ct.b : ℝ) ^ C2.v0 ct ℓ) := by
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
  have hr : (((((C2.B ct) : ℤ) - ⌈(0.01 : ℝ) * y⌉₊) % (ct.lexp ℓ : ℤ)).toNat) < ct.lexp ℓ := by
    have h1 := Int.emod_nonneg (((C2.B ct) : ℤ) - ⌈(0.01 : ℝ) * y⌉₊) (by omega : (ct.lexp ℓ : ℤ) ≠ 0)
    have h2 := Int.emod_lt_of_pos (((C2.B ct) : ℤ) - ⌈(0.01 : ℝ) * y⌉₊) (by omega : (0 : ℤ) < ct.lexp ℓ)
    omega
  have hv0def : C2.v0 ct ℓ = ⌈(0.01 : ℝ) * y⌉₊ +
      (((((C2.B ct) : ℤ) - ⌈(0.01 : ℝ) * y⌉₊) % (ct.lexp ℓ : ℤ)).toNat) := rfl
  have hr' : ((((((C2.B ct) : ℤ) - ⌈(0.01 : ℝ) * y⌉₊) % (ct.lexp ℓ : ℤ)).toNat : ℕ) : ℝ) + 1
      ≤ ct.lexp ℓ := by exact_mod_cast hr
  have hv0_le : (C2.v0 ct ℓ : ℝ) ≤ 0.01 * y + ℓ * y := by
    rw [hv0def]; push_cast; linarith
  have hv0_ge : (0.01 : ℝ) * y ≤ C2.v0 ct ℓ := by
    rw [hv0def]; push_cast
    have : (0 : ℝ) ≤ ((((((C2.B ct) : ℤ) - ⌈(0.01 : ℝ) * y⌉₊) % (ct.lexp ℓ : ℤ)).toNat : ℕ) : ℝ) :=
      Nat.cast_nonneg _
    linarith
  -- B bounds
  have hB : (ct.ν : ℝ) * 0.03 - 1 < (C2.B ct) := by
    unfold C2.B BexQ
    have := Nat.lt_floor_add_one ((0.03 : ℝ) * ct.ν); linarith
  have hBA : (C2.B ct) ≤ ct.A := by
    unfold C2.B Ctx.A BexQ Aex
    have hν0 : (0 : ℝ) ≤ ct.ν := by positivity
    exact Nat.floor_le_floor (by linarith)
  have hv0B : C2.v0 ct ℓ ≤ (C2.B ct) := by
    have : (C2.v0 ct ℓ : ℝ) < (C2.B ct) + 1 := by linarith
    have : C2.v0 ct ℓ < (C2.B ct) + 1 := by exact_mod_cast this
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
    rw [hYp, hpow (C2.v0 ct ℓ), hpow (C2.B ct)]
    calc (|m| : ℝ) * (ct.b : ℝ) ^ (0.008 * y) * (ct.b : ℝ) ^ (C2.v0 ct ℓ : ℝ)
        ≤ (ct.b : ℝ) ^ ((100 : ℝ) * ct.lexp ℓ) * (ct.b : ℝ) ^ (0.008 * y) *
            (ct.b : ℝ) ^ (C2.v0 ct ℓ : ℝ) := by gcongr
      _ = (ct.b : ℝ) ^ ((100 : ℝ) * ct.lexp ℓ + 0.008 * y + C2.v0 ct ℓ) := by
          rw [Real.rpow_add hb0, Real.rpow_add hb0]
      _ ≤ (ct.b : ℝ) ^ ((C2.B ct) : ℝ) := Real.rpow_le_rpow_of_exponent_le hb1.le (by linarith)
  · intro m hm'
    have h1 := hm m hm'
    rw [hYp, hpow (C2.v0 ct ℓ)]
    calc 2 * ((|m| : ℝ) * (ct.b : ℝ) ^ (0.008 * y))
        ≤ (ct.b : ℝ) ^ (1 : ℝ) * ((ct.b : ℝ) ^ ((100 : ℝ) * ct.lexp ℓ) * (ct.b : ℝ) ^ (0.008 * y)) := by
          rw [Real.rpow_one]; gcongr
      _ = (ct.b : ℝ) ^ (1 + (100 : ℝ) * ct.lexp ℓ + 0.008 * y) := by
          rw [Real.rpow_add hb0, Real.rpow_add hb0]; ring
      _ ≤ (ct.b : ℝ) ^ (C2.v0 ct ℓ : ℝ) := Real.rpow_le_rpow_of_exponent_le hb1.le (by linarith)

theorem eq9_mem_endpts (ct : Ctx) (ℓ : ℝ) (hv0A : C2.v0 ct ℓ ≤ ct.A) (v : ℕ)
    (hv : v ∈ C2.endpts ct ℓ) : C2.v0 ct ℓ ≤ v ∧ v ≤ ct.A := by
  unfold C2.endpts at hv
  rcases Finset.mem_insert.1 hv with h | h
  · subst h; exact ⟨hv0A, le_rfl⟩
  · simp only [Finset.mem_filter, Finset.mem_range] at h
    exact ⟨h.2.1, by omega⟩

/-- at one scale: the three distinguished-corner tests from the base estimate. -/
theorem eq9_easy_ct (ct : Ctx) (hb : 2 ≤ ct.b) (hη' : ct.pr.η1 ≤ 1 / 1000)
    (hη : 0 < ct.pr.η1) (hχ : 0 < ct.pr.χ) (hχ1 : ct.pr.χ ≤ 1) (ℓ : ℝ) (hℓ : 0 < ℓ)
    (hℓ' : ℓ ≤ 1 / 100000) (hlexp : 1 ≤ ct.lexp ℓ) (hν : 100 ≤ ct.ν) {N : ℕ}
    (s : Sched ct.H N) (hs : ct.SchedOK s) (l n : ℤ) (hl1 : 1 ≤ |l|)
    (hl2 : |l| ≤ (ct.L ℓ : ℤ) ^ 100) (hn1 : 1 ≤ |n|) (hn2 : |n| ≤ (ct.L ℓ : ℤ) ^ 100)
    (v : ℕ) (hv : v ∈ C2.endpts ct ℓ) (ω : Fin N → Bool) (E : ℝ) (hE0 : 0 ≤ E)
    (hbase : ∀ (k : ℤ) (w : ℕ), k ≠ 0 → w ≤ ct.A →
      (|k| : ℝ) * (ct.Y : ℝ) ^ (0.008 : ℝ) ≤ (ct.b : ℝ) ^ w → eq9_bmass ct k w ≤ E) :
    eq9_F1z ct ℓ N s l n v ω ≤ E ∧ eq9_F2 ct ℓ N s l n v ω ≤ E ∧
      eq9_F3 ct ℓ N s l n v ω ≤ E := by
  obtain ⟨hv0B, hBA, h3, h4⟩ := eq9_num ct hb hη' hη hχ hχ1 ℓ hℓ hℓ' hlexp hν
  obtain ⟨hv0v, hvA⟩ := eq9_mem_endpts ct ℓ (hv0B.trans hBA) v hv
  have hb0 : (0 : ℝ) < ct.b := by exact_mod_cast (by omega : 0 < ct.b)
  have hβ : (ct.b : ℝ) ≠ 0 := hb0.ne'
  have hb1 : (1 : ℝ) ≤ ct.b := by exact_mod_cast (by omega : 1 ≤ ct.b)
  have hl0 : l ≠ 0 := by rintro rfl; simp at hl1
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn1
  have hYp : (0 : ℝ) ≤ (ct.Y : ℝ) ^ (0.008 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  -- single test bound
  have hsingle : ∀ m : ℤ, |m| ≤ (ct.L ℓ : ℤ) ^ 100 → ∀ w, C2.v0 ct ℓ ≤ w →
      2 * ((|m| : ℝ) * (ct.Y : ℝ) ^ (0.008 : ℝ)) ≤ (ct.b : ℝ) ^ w := fun m hm w hw =>
    (h4 m hm).trans (pow_le_pow_right₀ hb1 hw)
  refine ⟨?_, ?_, ?_⟩
  · -- first test at ω = 0
    by_cases hω : ω = fun _ => false
    · refine (eq9_to_base ct s hs _ n v fun x M u t t' h => Or.inr ?_).trans
        (hbase n v hn0 hvA ?_)
      · unfold eq9_T1; rw [hω, eq9_a_zero]; exact h
      · have := hsingle n hn2 v hv0v
        have : (0 : ℝ) ≤ (|n| : ℝ) * (ct.Y : ℝ) ^ (0.008 : ℝ) := by positivity
        linarith
    · exact (eq9_smass_true ct s _ fun _ _ _ _ _ => Or.inl hω).trans hE0
  · -- second test
    have hsplit : (ct.b : ℝ) ^ (C2.B ct) = (ct.b : ℝ) ^ C2.v0 ct ℓ * (ct.b : ℝ) ^ ((C2.B ct) - C2.v0 ct ℓ) := by
      rw [← pow_add, Nat.add_sub_cancel' hv0B]
    refine (eq9_to_base ct s hs _ l ((C2.B ct) - C2.v0 ct ℓ) fun x M u t t' h => ?_).trans
      (hbase l ((C2.B ct) - C2.v0 ct ℓ) hl0 (le_trans (Nat.sub_le _ _) hBA) ?_)
    · unfold eq9_T2
      rw [eq9_a_zero]
      convert h using 2
      rw [hsplit]; field_simp
    · have h := h3 l hl2
      rw [hsplit] at h
      have hp : (0 : ℝ) < (ct.b : ℝ) ^ C2.v0 ct ℓ := by positivity
      nlinarith
  · -- mixed test at ω = 0
    by_cases hω : ω = fun _ => false
    · by_cases hz : (l : ℝ) / (ct.b : ℝ) ^ (C2.B ct) + n / (ct.b : ℝ) ^ v = 0
      · exact (eq9_smass_true ct s _ fun _ _ _ _ _ => Or.inr (Or.inl ⟨hω, hz⟩)).trans hE0
      · set w := max (C2.B ct) v with hw
        set k : ℤ := l * (ct.b : ℤ) ^ (w - (C2.B ct)) + n * (ct.b : ℤ) ^ (w - v) with hk
        have e1 : (ct.b : ℝ) ^ w = (ct.b : ℝ) ^ (C2.B ct) * (ct.b : ℝ) ^ (w - (C2.B ct)) := by
          rw [← pow_add, Nat.add_sub_cancel' (le_max_left _ _)]
        have e2 : (ct.b : ℝ) ^ w = (ct.b : ℝ) ^ v * (ct.b : ℝ) ^ (w - v) := by
          rw [← pow_add, Nat.add_sub_cancel' (le_max_right _ _)]
        have hid : ∀ a : ℝ, (k : ℝ) * a / (ct.b : ℝ) ^ w =
            l * a / (ct.b : ℝ) ^ (C2.B ct) + n * a / (ct.b : ℝ) ^ v := by
          intro a
          have t1 : (l : ℝ) * (ct.b : ℝ) ^ (w - (C2.B ct)) * a / (ct.b : ℝ) ^ w
              = l * a / (ct.b : ℝ) ^ (C2.B ct) := by rw [e1]; field_simp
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
        refine (eq9_to_base ct s hs _ k w fun x M u t t' h => Or.inr (Or.inr ?_)).trans
          (hbase k w hk0 (max_le hBA hvA) ?_)
        · rw [eq9_a_zero, hω, eq9_a_zero, ← hid]; exact h
        · have hkabs : (|k| : ℝ) ≤ |(l : ℝ)| * (ct.b : ℝ) ^ (w - (C2.B ct))
              + |(n : ℝ)| * (ct.b : ℝ) ^ (w - v) := by
            have : (k : ℝ) = l * (ct.b : ℝ) ^ (w - (C2.B ct)) + n * (ct.b : ℝ) ^ (w - v) := by
              rw [hk]; push_cast; ring
            rw [this]
            refine (abs_add_le _ _).trans (le_of_eq ?_)
            rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (ct.b : ℝ) ^ (w - (C2.B ct))),
              abs_of_pos (by positivity : (0 : ℝ) < (ct.b : ℝ) ^ (w - v))]
          have hlB := hsingle l hl2 (C2.B ct) hv0B
          have hnv := hsingle n hn2 v hv0v
          have hp1 : (0 : ℝ) < (ct.b : ℝ) ^ (w - (C2.B ct)) := by positivity
          have hp2 : (0 : ℝ) < (ct.b : ℝ) ^ (w - v) := by positivity
          have hlx : (0 : ℝ) ≤ |(l : ℝ)| * (ct.Y : ℝ) ^ (0.008 : ℝ) := by positivity
          have hnx : (0 : ℝ) ≤ |(n : ℝ)| * (ct.Y : ℝ) ^ (0.008 : ℝ) := by positivity
          have a1 : |(l : ℝ)| * (ct.Y : ℝ) ^ (0.008 : ℝ) * (ct.b : ℝ) ^ (w - (C2.B ct))
              ≤ (ct.b : ℝ) ^ w / 2 := by
            rw [e1]; nlinarith
          have a2 : |(n : ℝ)| * (ct.Y : ℝ) ^ (0.008 : ℝ) * (ct.b : ℝ) ^ (w - v)
              ≤ (ct.b : ℝ) ^ w / 2 := by
            rw [e2]; nlinarith
          calc (|k| : ℝ) * (ct.Y : ℝ) ^ (0.008 : ℝ)
              ≤ (|(l : ℝ)| * (ct.b : ℝ) ^ (w - (C2.B ct)) + |(n : ℝ)| * (ct.b : ℝ) ^ (w - v)) *
                  (ct.Y : ℝ) ^ (0.008 : ℝ) := mul_le_mul_of_nonneg_right hkabs hYp
            _ = |(l : ℝ)| * (ct.Y : ℝ) ^ (0.008 : ℝ) * (ct.b : ℝ) ^ (w - (C2.B ct))
                + |(n : ℝ)| * (ct.Y : ℝ) ^ (0.008 : ℝ) * (ct.b : ℝ) ^ (w - v) := by ring
            _ ≤ _ := by linarith
    · exact (eq9_smass_true ct s _ fun _ _ _ _ _ => Or.inl hω).trans hE0

theorem eq9_basic2 (b : ℕ) (P : ℤ[X]) :
    RegimeQ b P (fun pr => 0 < pr.η1 ∧ pr.η1 ≤ 1 / 1000 ∧ 0 < pr.χ ∧ pr.χ ≤ 1) := by
  intro m E hE a0 c0 l' ha1 ha2 hc0 hs CP hCP
  exact ⟨0, fun k _ _ => ⟨1 / 1000, by norm_num, fun η1 h1 h2 =>
    ⟨1, one_pos, fun χ h3 h4 => ⟨h1, h2.le, h3, h4.le⟩⟩⟩⟩

theorem eq9_bnd_mono (cts : ℕ → Ctx)
    (F G : (ct : Ctx) → ℝ → (N : ℕ) → Sched ct.H N → ℤ → ℤ → ℕ → (Fin N → Bool) → ℝ)
    (hFG : ∀ ct ℓ N s l n v ω, F ct ℓ N s l n v ω ≤ G ct ℓ N s l n v ω)
    (hG : eq9_Bnd cts G) : eq9_Bnd cts F := by
  obtain ⟨θ, hθ, ℓ1, hℓ1, H⟩ := hG
  refine ⟨θ, hθ, ℓ1, hℓ1, fun ℓ hℓ hℓ' Nmax => ?_⟩
  obtain ⟨C, hC, ν0, K⟩ := H ℓ hℓ hℓ' Nmax
  exact ⟨C, hC, ν0, fun ν hν N hN s hs l n h1 h2 h3 h4 v hv ω =>
    (hFG _ _ _ _ _ _ _ _).trans (K ν hν N hN s hs l n h1 h2 h3 h4 v hv ω)⟩

/-- the three distinguished-corner tests, from `eq9_base` and `claim_L_growth`. -/
theorem eq9_easy (hst : claimQ_stability) (hms0 : claimQ_mass) (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : P.natDegree = 2)
    (hlead : 0 < P.leadingCoeff) :
    RegimeQ b P (fun pr => ForBands b P pr (fun cts => eq9_Bnd cts
      (fun ct ℓ N s l n v ω => max (max (eq9_F1z ct ℓ N s l n v ω)
        (eq9_F2 ct ℓ N s l n v ω)) (eq9_F3 ct ℓ N s l n v ω)))) := by
  refine regimeQ_mono (regimeQ_and (eq9_basic2 b P)
    (regimeQ_and (eq9_base hst hms0 b hb P hd hlead) (claimQ_L_growth_holds b hb P hd))) ?_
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
  obtain ⟨e1, e2, e3⟩ := eq9_easy_ct ct hb hη' hη hχ hχ1 ℓ hℓ hℓ'.le hlexp hν100 s hs
    l n hl1 hl2 hn1 hn2 v hv ω _ hE0 (fun k w hk hw hkw => HB ν hνb k w hk hw hkw)
  exact max_le (max_le e1 e2) e3

/-! #### Undoing path shifts (generic) -/

theorem eq9_shift1 (f : ℤ → ℝ) (hf0 : ∀ z, 0 ≤ f z) (hf1 : ∀ z, f z ≤ 1) (R : ℕ) (D : ℤ) :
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

theorem eq9_vshift {H : ℕ} (S : Fin H → Finset ℕ) (k : Fin H) (Rk : ℕ)
    (hS : S k = Finset.range Rk) (g : (Fin H → ℕ) → ℝ) (hg0 : ∀ u, 0 ≤ g u)
    (hg : ∀ u a, g (Function.update u k a) = g u) (Ψ : (Fin H → ℤ) → ℝ)
    (hΨ0 : ∀ v, 0 ≤ Ψ v) (hΨ1 : ∀ v, Ψ v ≤ 1) (D : ℤ) :
    ∑ u ∈ Fintype.piFinset S, g u * Ψ (fun h => (u h : ℤ) + if h = k then D else 0) ≤
      ∑ u ∈ Fintype.piFinset S, g u * Ψ (fun h => (u h : ℤ)) +
        |(D : ℝ)| * ∑ u ∈ Fintype.piFinset (Function.update S k {0}), g u := by
  classical
  rw [H4.Int.claim_law_mass_decomp S k, H4.Int.claim_law_mass_decomp S k, Finset.mul_sum, ← Finset.sum_add_distrib]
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
  have := eq9_shift1 f (fun z => hΨ0 _) (fun z => hΨ1 _) Rk D
  have hg0' := hg0 u
  nlinarith

/-- the draw box with the coordinates outside `T` set to zero. -/
def eq9_box {N : ℕ} (Gs : Fin N → ℕ) (T : Finset (Fin N)) : Finset (Fin N → ℕ) :=
  Fintype.piFinset fun k => if k ∈ T then Finset.range (Gs k) else {0}

theorem eq9_key {N : ℕ} (Gs : Fin N → ℕ) (r : Fin N → ℕ)
    (F : Fin N → (Fin N → ℕ) → (Fin N → ℕ) → ℝ)
    (hF0 : ∀ i t t', 0 ≤ F i t t')
    (hdep : ∀ i t t' t2 t2', (∀ j, (r j < r i ∨ j = i) → t j = t2 j ∧ t' j = t2' j) →
      F i t t' = F i t2 t2')
    (hnorm : ∀ i t t', ∑ a ∈ Finset.range (Gs i), ∑ b ∈ Finset.range (Gs i),
      F i (Function.update t i a) (Function.update t' i b) ≤ 1) (T : Finset (Fin N)) :
    ∑ t ∈ eq9_box Gs T, ∑ t' ∈ eq9_box Gs T, ∏ j ∈ T, F j t t' ≤ 1 := by
  classical
  unfold eq9_box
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
    rw [H4.Int.claim_law_mass_decomp S' i, hupd]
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
            rw [H4.Int.claim_law_mass_decomp S' i, hupd, hSi]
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

theorem eq9_pull {α β γ δ ε : Type*} (A : Finset α) (B : Finset β) (C : Finset γ)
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
theorem eq9_undo_abs {H N : ℕ} (β : Fin N → Fin H) (R : Fin H → ℕ) (Gs : Fin N → ℕ)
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
      ∑ t ∈ eq9_box Gs T, ∑ t' ∈ eq9_box Gs T, (∏ j ∈ T, F j u t t') *
        ψ (fun h => (u h : ℤ) + ∑ i ∈ T, if β i = h then D i (t i) (t' i) else 0)
    ≤ ∑ u ∈ Fintype.piFinset (fun h => Finset.range (R h)), (∏ h, ((R h : ℝ))⁻¹) *
        ψ (fun h => (u h : ℤ)) + ∑ i ∈ T, (Gs i : ℝ) / R (β i) := by
  classical
  set U := Fintype.piFinset (fun h => Finset.range (R h)) with hU
  set w : ℝ := ∏ h, ((R h : ℝ))⁻¹ with hw
  have hw0 : 0 ≤ w := Finset.prod_nonneg fun _ _ => inv_nonneg.2 (Nat.cast_nonneg _)
  induction T using Finset.induction_on_max_value (fun i => (β i : ℕ)) with
  | empty =>
    have hb : eq9_box Gs (∅ : Finset (Fin N)) = {fun _ => 0} := by
      unfold eq9_box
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
    have hboxI : eq9_box Gs (insert i T) = Fintype.piFinset S' := rfl
    have hboxT : eq9_box Gs T =
        Fintype.piFinset (fun k => if k ∈ T then Finset.range (Gs k) else {0}) := rfl
    set bT := eq9_box Gs T with hbT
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
    have E1 : ∑ u ∈ U, w * ∑ t ∈ eq9_box Gs (insert i T), ∑ t' ∈ eq9_box Gs (insert i T),
        (∏ j ∈ insert i T, F j u t t') *
          ψ (fun h => (u h : ℤ) + ∑ j ∈ insert i T, if β j = h then D j (t j) (t' j) else 0)
        = ∑ u ∈ U, ∑ t ∈ bT, ∑ a ∈ Gi, ∑ t' ∈ bT, ∑ b ∈ Gi,
            g t t' a b u * Ψ t t' (fun h => (u h : ℤ) + if h = β i then D i a b else 0) := by
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [hboxI, H4.Int.claim_law_mass_decomp S' i, hupd, hSi, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [H4.Int.claim_law_mass_decomp S' i, hupd, hSi, Finset.mul_sum]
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
      have hv := eq9_vshift (fun h => Finset.range (R h)) (β i) (R (β i)) rfl (g t t' a b)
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
      eq9_key Gs (fun i => (β i : ℕ)) (fun j t t' => F j u t t') (fun j t t' => hF0 _ _ _ _)
        (fun j t t' t2 t2' h => hdepT j u t t' t2 t2' h) (fun j t t' => hnorm j u t t') T
    rw [E1, (eq9_pull bT Gi bT Gi U (fun t a t' b u => g t t' a b u *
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
          · rw [eq9_pull bT Gi bT Gi U (fun t a t' b u => g t t' a b u *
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
          · rw [eq9_pull bT Gi bT Gi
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
longer used integrate out (laws normalized). Proved from `eq9_undo_abs`. -/
theorem eq9_undo (ct : Ctx) {N : ℕ} (s : Sched ct.H N) (hs : ct.SchedOK s)
    (ω : Fin N → Bool) (E : ℤ → Prop) :
    eq9_smass ct s (fun x M u t t' => E (ct.zc s x M u t t' ω)) ≤
      (∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ (C2.Mset ct), ∑ u ∈ ct.ubox,
        if E ((x : ℤ) + ∑ h : Fin ct.H, ct.q h M * (u h : ℤ)) then 0
        else C2.jw ct x M * ∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹) +
      (∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ (C2.Mset ct), C2.jw ct x M) *
        ∑ i : Fin N, (ct.G (s.band i) : ℝ) / ct.R (s.band i) := by
  classical
  unfold eq9_smass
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
  have habs := eq9_undo_abs s.band (fun h : Fin ct.H => ct.R h) Gs F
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
  have hbox : eq9_box Gs Finset.univ = ct.tbox s := by
    unfold eq9_box Ctx.tbox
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
  have hjw0 : 0 ≤ C2.jw ct x M := C2.jw_nonneg ct _ _
  have e1 : ∑ u ∈ ct.ubox, ∑ t ∈ ct.tbox s, ∑ t' ∈ ct.tbox s,
      (if E (ct.zc s x M u t t' ω) then 0 else C2.lawW ct s x M u t t') =
      C2.jw ct x M * ∑ u ∈ Fintype.piFinset (fun h : Fin ct.H => Finset.range (ct.R h)), w *
        ∑ t ∈ ct.tbox s, ∑ t' ∈ ct.tbox s, (∏ j ∈ Finset.univ, F j u t t') *
          ψ (fun h => (u h : ℤ) + ∑ i ∈ Finset.univ, if s.band i = h then D i (t i) (t' i) else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t' _ => ?_
    rw [hzc]
    simp only [hψ, C2.lawW, hF, hw]
    split_ifs <;> ring
  have e2 : ∑ u ∈ ct.ubox, (if E ((x : ℤ) + ∑ h : Fin ct.H, ct.q h M * (u h : ℤ)) then 0
      else C2.jw ct x M * w) =
      C2.jw ct x M * ∑ u ∈ Fintype.piFinset (fun h : Fin ct.H => Finset.range (ct.R h)), w * ψ (fun h => (u h : ℤ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [hψ]
    split_ifs <;> ring
  rw [e1, e2, ← mul_add]
  exact mul_le_mul_of_nonneg_left habs hjw0


/-- INT §7 ¶3, single corners `ω ≠ 0`: from `eq9_undo` and the base estimate. -/
theorem eq9_single_path (hst : claimQ_stability) (hms0 : claimQ_mass) (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : P.natDegree = 2)
    (hlead : 0 < P.leadingCoeff) :
    RegimeQ b P (fun pr => ForBands b P pr (fun cts => eq9_Bnd cts eq9_F1p)) := by
  refine regimeQ_mono (regimeQ_and (eq9_basic2 b P)
    (regimeQ_and (eq9_base hst hms0 b hb P hd hlead)
      (regimeQ_and (hms0 b hb P hd hlead) (claimQ_L_growth_holds b hb P hd)))) ?_
  rintro pr ⟨⟨hη, hη', hχ, hχ1⟩, hbase, hms, hLg⟩ ν1 bands hbands
  obtain ⟨θb, hθb, Cb, hCb, νb, HB⟩ := hbase ν1 bands hbands
  obtain ⟨cm, hcm, Cm, hCm, νm, Hm⟩ := hms ν1 bands hbands
  obtain ⟨θY, hθY, νY, HY⟩ := hLg ν1 bands hbands 1 one_pos
  obtain ⟨n2, H2⟩ := eq9_tend b hb θY hθY 2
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
  obtain ⟨hv0B, hBA, -, h4⟩ := eq9_num ct hb hη' hη hχ hχ1 ℓ hℓ hℓ'.le hlexp hν100
  obtain ⟨hv0v, hvA⟩ := eq9_mem_endpts ct ℓ (hv0B.trans hBA) v hv
  have hpow : ∀ e, min θb (θY / 2) ≤ e → X ^ (-e) ≤ X ^ (-min θb (θY / 2)) :=
    fun e he => Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have hRHS0 : 0 ≤ (Cb + (1 + Cm) * (Nmax * 2)) * X ^ (-min θb (θY / 2)) := by positivity
  by_cases hω : ω = fun _ => false
  · exact (eq9_smass_true ct s _ fun _ _ _ _ _ => Or.inl hω).trans hRHS0
  set E : ℤ → Prop := fun z => eq9_Yq ct ≤
    dist1 (n * (((derivative P).eval z : ℤ) : ℝ) / (b : ℝ) ^ v) with hE
  have h1 := eq9_smass_anti ct s (fun x M u t t' => E (ct.zc s x M u t t' ω))
    (fun x M u t t' => (ω = fun _ => false) ∨ eq9_T1 ct s x M u t t' n v ω)
    (fun x M u t t' h => Or.inr h)
  have h2 := eq9_undo ct s hs ω E
  -- base term
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn1
  have hb1' : (1 : ℝ) ≤ b := hb1.le
  have h3 : eq9_bmass ct n v ≤ Cb * X ^ (-θb) := by
    refine HB ν hνb n v hn0 hvA ?_
    have := (h4 n hn2).trans (pow_le_pow_right₀ hb1' hv0v)
    have : (0 : ℝ) ≤ (|n| : ℝ) * (ct.Y : ℝ) ^ (0.008 : ℝ) := by positivity
    show (|n| : ℝ) * (ct.Y : ℝ) ^ (0.008 : ℝ) ≤ (b : ℝ) ^ v
    linarith
  -- mass
  have hjw0 : ∀ (x : ℤ) M, 0 ≤ C2.jw ct x M := fun x M => C2.jw_nonneg ct x M
  have h5 : ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ (C2.Mset ct), C2.jw ct x M ≤ 1 + Cm := by
    have hm1 := (Hm ν hνm).1
    have hsub : ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ (C2.Mset ct), C2.jw ct x M ≤
        ∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ (C2.Mset ct), C2.jw ct x M := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun x _ _ =>
        Finset.sum_nonneg fun M _ => hjw0 _ _
      intro x hx
      simp only [Finset.mem_Ico, Finset.mem_range] at hx ⊢
      omega
    have hXc : X ^ (-cm) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hX1 (by linarith)
    have := le_abs_self (∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ (C2.Mset ct), C2.jw ct x M - 1)
    have : Cm * X ^ (-cm) ≤ Cm := mul_le_of_le_one_right hCm hXc
    have hm1' : |∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ (C2.Mset ct), C2.jw ct x M - 1|
        ≤ Cm * X ^ (-cm) := hm1
    linarith
  -- Y ≥ X^θY and G/R
  have hY : X ^ θY ≤ (ct.Y : ℝ) := by
    have h1 := HY ν hνY
    have h2 := eq9_L_le_Y ct hb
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
  have hM0 : 0 ≤ ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ (C2.Mset ct), C2.jw ct x M :=
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun M _ => hjw0 _ _
  have hS0 : 0 ≤ ∑ i : Fin N, (ct.G (s.band i) : ℝ) / ct.R (s.band i) :=
    Finset.sum_nonneg fun i _ => by positivity
  have a1 := mul_le_mul_of_nonneg_left (hpow θb (min_le_left _ _)) hCb
  have a2 := hpow (θY / 2) (min_le_right _ _)
  have h8 : (∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ (C2.Mset ct), C2.jw ct x M) *
      ∑ i : Fin N, (ct.G (s.band i) : ℝ) / ct.R (s.band i) ≤
      (1 + Cm) * (Nmax * 2) * X ^ (-min θb (θY / 2)) := by
    calc _ ≤ (1 + Cm) * (Nmax * 2 * X ^ (-(θY / 2))) := mul_le_mul h5 h7 hS0 (by positivity)
      _ = (1 + Cm) * (Nmax * 2) * X ^ (-(θY / 2)) := by ring
      _ ≤ _ := by gcongr
  have hbm : eq9_bmass ct n v = ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ (C2.Mset ct),
      ∑ u ∈ ct.ubox, (if E ((x : ℤ) + ∑ h : Fin ct.H, ct.q h M * (u h : ℤ)) then 0
        else C2.jw ct x M * ∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹) := rfl
  show eq9_F1p ct ℓ N s l n v ω ≤ _
  refine le_trans h1 (le_trans h2 ?_)
  refine le_trans (add_le_add (le_of_eq_of_le hbm.symm h3) h8) ?_
  change _ ≤ (Cb + (1 + Cm) * (Nmax * 2)) * X ^ (-min θb (θY / 2))
  nlinarith

/-! #### Mixed test with a different path: Fejér majorant (proved) + harmonics (open) -/

theorem eq9_K_ge (H : ℕ) (θ : ℝ) (hθ : dist1 θ ≤ 1 / (8 * ((H : ℝ) + 1))) :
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
theorem eq9_fejer {α : Type*} (S : Finset α) (w : α → ℝ) (hw : ∀ a, 0 ≤ w a) (θ : α → ℝ)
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
      have := eq9_K_ge H (θ a) (h.trans hδ)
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
def eq9_mphase (ct : Ctx) {N : ℕ} (s : Sched ct.H N) (x : ℤ) (M : ℕ) (u : Fin ct.H → ℕ)
    (t t' : Fin N → ℕ) (l n : ℤ) (v : ℕ) (ω : Fin N → Bool) : ℝ :=
  l * eq9_a ct s x M u t t' (fun _ => false) / (ct.b : ℝ) ^ (C2.B ct) +
    n * eq9_a ct s x M u t t' ω / (ct.b : ℝ) ^ v

/-- the `m`-th harmonic of the mixed phase in the actual sampling law. -/
def eq9_hsum (ct : Ctx) {N : ℕ} (s : Sched ct.H N) (l n : ℤ) (v : ℕ) (ω : Fin N → Bool)
    (m : ℤ) : ℝ :=
  ‖∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ (C2.Mset ct), ∑ u ∈ ct.ubox, ∑ t ∈ ct.tbox s,
    ∑ t' ∈ ct.tbox s, ((C2.lawW ct s x M u t t' : ℝ) : ℂ) *
      Spec.e (m * eq9_mphase ct s x M u t t' l n v ω)‖

/-- the conditional mean, under one draw law (8), of the moved distinguished phase
`κ P'(z - q_h t)`. -/
def eq9_tsum (ct : Ctx) (hh : Fin ct.H) (M p : ℕ) (c z : ℤ) (κ : ℝ) : ℝ :=
  ‖∑ t ∈ Finset.range (ct.G hh), ((ct.dlaw hh M p c t : ℝ) : ℂ) *
    Spec.e (κ * (((derivative ct.P).eval (z - ct.q hh M * t) : ℤ) : ℝ))‖

theorem eq9_tsum_le_one (ct : Ctx) (hh : Fin ct.H) (M p : ℕ) (c z : ℤ) (κ : ℝ) :
    eq9_tsum ct hh M p c z κ ≤ 1 := by
  unfold eq9_tsum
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
theorem eq9_core1D (R G : ℕ) (hR : 1 ≤ R) (π : ℕ → ℝ) (hπ0 : ∀ a, 0 ≤ π a)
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

theorem eq9_decomp {β : Type*} [AddCommMonoid β] {N : ℕ} (S : Fin N → Finset ℕ)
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
theorem eq9_intout {N : ℕ} (r : Fin N → ℕ) (Gs : Fin N → ℕ)
    (F : Fin N → (Fin N → ℕ) → (Fin N → ℕ) → ℝ)
    (hdepT : ∀ i t t' t2 t2', (∀ j, (r j < r i ∨ j = i) → t j = t2 j ∧ t' j = t2' j) →
      F i t t' = F i t2 t2')
    (Φ : (Fin N → ℕ) → (Fin N → ℕ) → ℂ) (J : Finset (Fin N))
    (hJ : ∀ j ∈ J, ∀ i ∉ J, r i < r j)
    (hΦ : ∀ j ∈ J, ∀ t t' a b, Φ (Function.update t j a) (Function.update t' j b) = Φ t t')
    (hnorm : ∀ j ∈ J, ∀ t t', ∑ a ∈ Finset.range (Gs j), ∑ b ∈ Finset.range (Gs j),
      F j (Function.update t j a) (Function.update t' j b) = 1) :
    ∑ t ∈ eq9_box Gs Finset.univ, ∑ t' ∈ eq9_box Gs Finset.univ,
      ((∏ i, F i t t' : ℝ) : ℂ) * Φ t t' =
    ∑ t ∈ eq9_box Gs Jᶜ, ∑ t' ∈ eq9_box Gs Jᶜ,
      ((∏ i ∈ Jᶜ, F i t t' : ℝ) : ℂ) * Φ t t' := by
  classical
  have key : ∀ J'' : Finset (Fin N), J'' ⊆ J →
      ∑ t ∈ eq9_box Gs (Jᶜ ∪ J''), ∑ t' ∈ eq9_box Gs (Jᶜ ∪ J''),
        ((∏ i ∈ Jᶜ ∪ J'', F i t t' : ℝ) : ℂ) * Φ t t' =
      ∑ t ∈ eq9_box Gs Jᶜ, ∑ t' ∈ eq9_box Gs Jᶜ,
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
      have hbI : eq9_box Gs (insert j C) = Fintype.piFinset S' := rfl
      have hbC : eq9_box Gs C =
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
      rw [eq9_decomp S' j]
      rw [hupd]
      rw [hSj]
      rw [← hbC]
      refine Finset.sum_congr rfl fun t _ => ?_
      have e : ∀ a ∈ Finset.range (Gs j), ∑ t' ∈ Fintype.piFinset S',
          ((∏ i ∈ insert j C, F i (Function.update t j a) t' : ℝ) : ℂ) *
            Φ (Function.update t j a) t' =
          ∑ t' ∈ eq9_box Gs C, ∑ b ∈ Finset.range (Gs j),
            ((F j (Function.update t j a) (Function.update t' j b) : ℝ) : ℂ) *
              (((∏ i ∈ C, F i t t' : ℝ) : ℂ) * Φ t t') := by
        intro a _
        rw [eq9_decomp S' j, hupd, hSj, ← hbC]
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

theorem eq9_perm5 {β α1 α2 α3 α4 α5 : Type*} [AddCommMonoid β] (A : Finset α1)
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

theorem eq9_dlaw_sum (ct : Ctx) (hb : Fin ct.H) (M p : ℕ) (c : ℤ) (hG : 1 ≤ ct.G hb) :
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
theorem eq9_qsum_update (ct : Ctx) (M : ℕ) (u : Fin ct.H → ℕ) (hh : Fin ct.H) (c : ℕ) :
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

theorem eq9_shsum_update (ct : Ctx) {N : ℕ} (s : Sched ct.H N) (M : ℕ) (ω : Fin N → Bool)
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
def H4.Int.claim_eq9_z0' (ct : Ctx) (x M : ℕ) (u' : Fin ct.H → ℕ) (hh : Fin ct.H) : ℤ :=
  (x : ℤ) + ∑ h : Fin ct.H, ct.q h M * ((Function.update u' hh 0 h : ℕ) : ℤ)

/-- other path shifts (all steps of `ω` except `i0`). -/
def eq9_ssh (ct : Ctx) {N : ℕ} (s : Sched ct.H N) (ω : Fin N → Bool) (i0 : Fin N) (M : ℕ)
    (t t' : Fin N → ℕ) : ℤ :=
  ∑ i, if ω i ∧ i ≠ i0 then ct.q (s.band i) M * ((t i : ℤ) - t' i) else 0

theorem eq9_phase_split (ct : Ctx) {N : ℕ} (s : Sched ct.H N) (l n : ℤ) (v : ℕ)
    (ω : Fin N → Bool) (m : ℤ) (i0 : Fin N) (hi0 : ω i0 = true) (x M : ℕ) (u' : Fin ct.H → ℕ)
    (t t' : Fin N → ℕ) (a b c : ℕ) :
    Spec.e (m * eq9_mphase ct s x M (Function.update u' (s.band i0) c)
      (Function.update t i0 a) (Function.update t' i0 b) l n v ω) =
    Spec.e ((((m * l : ℤ) : ℝ) / (ct.b : ℝ) ^ (C2.B ct)) * (((derivative ct.P).eval
      (H4.Int.claim_eq9_z0' ct x M u' (s.band i0) + ct.q (s.band i0) M * (c : ℤ)) : ℤ) : ℝ)) *
    Spec.e ((((m * n : ℤ) : ℝ) / (ct.b : ℝ) ^ v) * (((derivative ct.P).eval
      (H4.Int.claim_eq9_z0' ct x M u' (s.band i0) + ct.q (s.band i0) M * (((c : ℤ) + a) - b) +
        eq9_ssh ct s ω i0 M t t') : ℤ) : ℝ)) := by
  rw [← H4.wi_e_add]
  unfold eq9_mphase eq9_a Ctx.zc
  rw [eq9_qsum_update ct M u' (s.band i0) c,
    eq9_shsum_update ct s M ω i0 hi0 t t' a b]
  have e0 : (∑ i, if (fun _ => false : Fin N → Bool) i = true then ct.q (s.band i) M *
      (((Function.update t i0 a i : ℕ) : ℤ) - (Function.update t' i0 b i : ℕ)) else 0) = 0 := by
    simp
  rw [e0]
  have e1 : (x : ℤ) + (∑ h : Fin ct.H, ct.q h M * ((Function.update u' (s.band i0) 0 h : ℕ) : ℤ) +
      ct.q (s.band i0) M * c) + 0 = H4.Int.claim_eq9_z0' ct x M u' (s.band i0) + ct.q (s.band i0) M * c := by
    unfold H4.Int.claim_eq9_z0'; ring
  have e2 : (x : ℤ) + (∑ h : Fin ct.H, ct.q h M * ((Function.update u' (s.band i0) 0 h : ℕ) : ℤ) +
      ct.q (s.band i0) M * c) + (ct.q (s.band i0) M * ((a : ℤ) - b) +
        ∑ i, if ω i ∧ i ≠ i0 then ct.q (s.band i) M * ((t i : ℤ) - t' i) else 0) =
      H4.Int.claim_eq9_z0' ct x M u' (s.band i0) + ct.q (s.band i0) M * (((c : ℤ) + a) - b) +
        eq9_ssh ct s ω i0 M t t' := by
    unfold H4.Int.claim_eq9_z0' eq9_ssh; ring
  rw [e1, e2]
  congr 1
  push_cast
  ring

theorem eq9_Uw (ct : Ctx) (hh : Fin ct.H) :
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

theorem eq9_tsum_eq (ct : Ctx) {N : ℕ} (s : Sched ct.H N) (i0 : Fin N) (x M : ℕ)
    (u' : Fin ct.H → ℕ) (t t' : Fin N → ℕ) (c : ℕ) (κ : ℝ) :
    ‖∑ a ∈ Finset.range (ct.G (s.band i0)), ((ct.dlaw (s.band i0) M (s.hi i0)
        (ct.cornerPos s x M u' t t' i0) a : ℝ) : ℂ) * Spec.e (κ * (((derivative ct.P).eval
        (H4.Int.claim_eq9_z0' ct x M u' (s.band i0) + ct.q (s.band i0) M * ((c : ℤ) - a)) : ℤ) : ℝ))‖ =
      eq9_tsum ct (s.band i0) M (s.hi i0) (ct.cornerPos s x M u' t t' i0)
        ((x : ℤ) + ∑ h : Fin ct.H, ct.q h M * ((Function.update u' (s.band i0) c h : ℕ) : ℤ)) κ := by
  unfold eq9_tsum
  refine congrArg norm (Finset.sum_congr rfl fun a _ => ?_)
  rw [eq9_qsum_update ct M u' (s.band i0) c]
  unfold H4.Int.claim_eq9_z0'
  congr 4
  ring

set_option maxHeartbeats 1000000 in
/-- (a3) the move at fixed `(x, M)`. -/
theorem eq9_move_fixed (ct : Ctx) (hG : ∀ hh : Fin ct.H, 1 ≤ ct.G hh)
    (hR : ∀ hh : Fin ct.H, 1 ≤ ct.R hh) {N : ℕ}
    (s : Sched ct.H N) (hs : ct.SchedOK s) (l n : ℤ) (v : ℕ) (ω : Fin N → Bool) (m : ℤ)
    (i0 : Fin N) (hi0 : ω i0 = true) (hmax0 : ∀ i, ω i = true → s.band i ≤ s.band i0)
    (x M : ℕ) (Λ' : (Fin ct.H → ℕ) → ℝ)
    (hΛ' : ∀ (u : Fin ct.H → ℕ) (t t' : Fin N → ℕ), (∀ i, t i < ct.G (s.band i)) →
      (∀ i, t' i < ct.G (s.band i)) →
      eq9_tsum ct (s.band i0) M (s.hi i0) (ct.cornerPos s x M u t t' i0)
        ((x : ℤ) + ∑ h : Fin ct.H, ct.q h M * (u h : ℤ))
        (((m * l : ℤ) : ℝ) / (ct.b : ℝ) ^ (C2.B ct)) ≤ Λ' u) :
    ‖∑ u ∈ ct.ubox, ∑ t ∈ ct.tbox s, ∑ t' ∈ ct.tbox s,
      (((∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹) * ∏ i, (ct.dlaw (s.band i) M (s.hi i)
        (ct.cornerPos s x M u t t' i) (t i) * ct.dlaw (s.band i) M (s.hi i)
        (ct.cornerPos s x M u t t' i) (t' i)) : ℝ) : ℂ) *
        Spec.e (m * eq9_mphase ct s x M u t t' l n v ω)‖ ≤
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
    Spec.e (m * eq9_mphase ct s x M u t t' l n v ω) with hΦ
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
    rw [← Finset.sum_mul_sum, eq9_dlaw_sum _ _ _ _ _ (hG _), one_mul]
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
    simp only [hΦ, eq9_mphase, eq9_a]
    rw [hzc j u t t' a b ω (hωJ j hj), hzc j u t t' a b (fun _ => false) rfl]
  have hJr : ∀ j ∈ J, ∀ i ∉ J, (s.band i : ℕ) < s.band j := by
    intro j hj i hi
    simp only [hJ, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj hi
    omega
  have hbox : ct.tbox s = eq9_box Gs Finset.univ := by
    unfold eq9_box Ctx.tbox; simp [hGs]
  -- step A/B: integrate out the later steps
  have hAB : ∑ u ∈ ct.ubox, ∑ t ∈ ct.tbox s, ∑ t' ∈ ct.tbox s,
      (((∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹) * ∏ i, (ct.dlaw (s.band i) M (s.hi i)
        (ct.cornerPos s x M u t t' i) (t i) * ct.dlaw (s.band i) M (s.hi i)
        (ct.cornerPos s x M u t t' i) (t' i)) : ℝ) : ℂ) *
        Spec.e (m * eq9_mphase ct s x M u t t' l n v ω) =
      ∑ u ∈ ct.ubox, (w : ℂ) * ∑ t ∈ eq9_box Gs Jᶜ, ∑ t' ∈ eq9_box Gs Jᶜ,
        ((∏ i ∈ Jᶜ, F i u t t' : ℝ) : ℂ) * Φ u t t' := by
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← eq9_intout (fun i => (s.band i : ℕ)) Gs (fun i t t' => F i u t t')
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
  have hbC : eq9_box Gs Jᶜ = Fintype.piFinset S' := rfl
  have hbC' : eq9_box Gs C' =
      Fintype.piFinset (fun k => if k ∈ C' then Finset.range (Gs k) else {0}) := rfl
  set Su : Fin ct.H → Finset ℕ := fun h => Finset.range (ct.R h) with hSu
  set U' := Fintype.piFinset (Function.update Su hh {0}) with hU'
  have hub : ct.ubox = Fintype.piFinset Su := rfl
  set κ : ℝ := ((m * l : ℤ) : ℝ) / (ct.b : ℝ) ^ (C2.B ct) with hκ
  set κ2 : ℝ := ((m * n : ℤ) : ℝ) / (ct.b : ℝ) ^ v with hκ2
  set A1 : (Fin ct.H → ℕ) → ℤ → ℂ := fun u' w' => Spec.e (κ * (((derivative ct.P).eval
    (H4.Int.claim_eq9_z0' ct x M u' hh + ct.q hh M * w') : ℤ) : ℝ)) with hA1
  set B1 : (Fin ct.H → ℕ) → (Fin N → ℕ) → (Fin N → ℕ) → ℕ → ℤ → ℂ := fun u' t t' b w' =>
    Spec.e (κ2 * (((derivative ct.P).eval (H4.Int.claim_eq9_z0' ct x M u' hh + ct.q hh M * (w' - b) +
      eq9_ssh ct s ω i0 M t t') : ℤ) : ℝ)) with hB1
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
    have h3 := eq9_phase_split ct s l n v ω m i0 hi0 x M u' t t' a b c
    simp only [hΦ]
    rw [h3]
  -- decomposition
  have hdec : ∑ u ∈ ct.ubox, (w : ℂ) * ∑ t ∈ eq9_box Gs Jᶜ, ∑ t' ∈ eq9_box Gs Jᶜ,
      ((∏ i ∈ Jᶜ, F i u t t' : ℝ) : ℂ) * Φ u t t' =
      ∑ u' ∈ U', ∑ t ∈ eq9_box Gs C', ∑ t' ∈ eq9_box Gs C', ∑ b ∈ Finset.range (Gs i0),
        ((w * dl i0 u' t t' b * Q u' t t' : ℝ) : ℂ) *
          ∑ a ∈ Finset.range (Gs i0), ((dl i0 u' t t' a : ℝ) : ℂ) *
            ∑ c ∈ Finset.range (ct.R hh), A1 u' c * B1 u' t t' b ((c : ℤ) + a) := by
    rw [hub, eq9_decomp Su hh]
    refine Finset.sum_congr rfl fun u' _ => ?_
    have e1 : ∀ c, (w : ℂ) * ∑ t ∈ eq9_box Gs Jᶜ, ∑ t' ∈ eq9_box Gs Jᶜ,
        ((∏ i ∈ Jᶜ, F i (Function.update u' hh c) t t' : ℝ) : ℂ) * Φ (Function.update u' hh c) t t' =
        ∑ t ∈ eq9_box Gs C', ∑ a ∈ Finset.range (Gs i0), ∑ t' ∈ eq9_box Gs C',
          ∑ b ∈ Finset.range (Gs i0), ((w * dl i0 u' t t' b * Q u' t t' : ℝ) : ℂ) *
            (((dl i0 u' t t' a : ℝ) : ℂ) * (A1 u' c * B1 u' t t' b ((c : ℤ) + a))) := by
      intro c
      rw [hbC, eq9_decomp S' i0, hupd, hSi, ← hbC', Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [eq9_decomp S' i0, hupd, hSi, ← hbC', Finset.mul_sum]
      refine Finset.sum_congr rfl fun t' _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [hfac]
      push_cast
      ring
    have hSuh : Su hh = Finset.range (ct.R hh) := rfl
    rw [hSuh, Finset.sum_congr rfl fun c _ => e1 c, eq9_perm5]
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
  have hΛ0 : ∀ u, 0 ≤ Λ' u := fun u => (norm_nonneg _).trans
    (hΛ' u (fun _ => 0) (fun _ => 0) (fun i => hG _) (fun i => hG _))
  have hbd : ∀ t ∈ eq9_box Gs C', ∀ i, t i < ct.G (s.band i) := by
    intro t ht i
    unfold eq9_box at ht
    have h1 := Fintype.mem_piFinset.1 ht i
    by_cases hi : i ∈ C'
    · rw [if_pos hi, Finset.mem_range] at h1; exact h1
    · rw [if_neg hi, Finset.mem_singleton] at h1; rw [h1]; exact hG _
  set L : (Fin ct.H → ℕ) → ℝ := fun u' => ∑ c ∈ Finset.range (ct.R hh),
    Λ' (Function.update u' hh c) with hL
  have hL0 : ∀ u', 0 ≤ L u' := fun u' => Finset.sum_nonneg fun c _ => hΛ0 _
  have hcore : ∀ u' t t' b, t ∈ eq9_box Gs C' → t' ∈ eq9_box Gs C' → ‖∑ a ∈ Finset.range (Gs i0), ((dl i0 u' t t' a : ℝ) : ℂ) *
      ∑ c ∈ Finset.range (ct.R hh), A1 u' c * B1 u' t t' b ((c : ℤ) + a)‖ ≤
      L u' + 2 * (Gs i0 : ℝ) := by
    intro u' t t' b ht ht'
    have e1 : ∀ a : ℕ, ∑ c ∈ Finset.range (ct.R hh), A1 u' c * B1 u' t t' b ((c : ℤ) + a) =
        ∑ c ∈ Finset.Ico (0 : ℤ) (ct.R hh), A1 u' c * B1 u' t t' b (c + a) :=
      fun a => hrange _ (fun c => A1 u' c * B1 u' t t' b (c + a))
    simp only [e1]
    have hc := eq9_core1D (ct.R hh) (Gs i0) (hR hh) (dl i0 u' t t') (hdl0 i0 u' t t')
      (eq9_dlaw_sum _ _ _ _ _ (hG _)) (A1 u') (B1 u' t t' b)
      (fun w' => by simp only [hA1]; rw [H4.norm_e]) (fun w' => by simp only [hB1]; rw [H4.norm_e])
    refine hc.trans (add_le_add ?_ le_rfl)
    rw [← hrangeR (ct.R hh) (fun c => ‖∑ a ∈ Finset.range (Gs i0), ((dl i0 u' t t' a : ℝ) : ℂ) *
      A1 u' (c - a)‖)]
    refine Finset.sum_le_sum fun c _ => ?_
    refine le_trans (le_of_eq ?_) (hΛ' (Function.update u' hh c) t t' (hbd t ht) (hbd t' ht'))
    rw [hcU i0 u' hh c t t' le_rfl, ← eq9_tsum_eq ct s i0 x M u' t t' c]
  -- the final bound
  have hdraw : ∀ u', ∑ t ∈ eq9_box Gs C', ∑ t' ∈ eq9_box Gs C',
      Q u' t t' * ∑ b ∈ Finset.range (Gs i0), dl i0 u' t t' b ≤ 1 := by
    intro u'
    have hk := eq9_key Gs (fun i => (s.band i : ℕ)) (fun j t t' => F j u' t t')
      (fun j t t' => hF0 _ _ _ _) (fun j t t' t2 t2' h => hFT j u' t t' t2 t2' h)
      (fun j t t' => (hnorm1 j u' t t').le) C'
    refine le_trans (Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun t' _ => ?_) hk
    have h1 : ∑ b ∈ Finset.range (Gs i0), dl i0 u' t t' b ≤ 1 := by
      rw [eq9_dlaw_sum _ _ _ _ _ (hG _)]
    calc Q u' t t' * ∑ b ∈ Finset.range (Gs i0), dl i0 u' t t' b ≤ Q u' t t' * 1 :=
          mul_le_mul_of_nonneg_left h1 (hQ0 _ _ _)
      _ = _ := mul_one _
  have hU'w : ∑ u' ∈ U', w ≤ ((ct.R hh : ℝ))⁻¹ := eq9_Uw ct hh
  have hback : ∑ u' ∈ U', w * L u' = ∑ u ∈ ct.ubox, w * Λ' u := by
    rw [hub, eq9_decomp Su hh (fun u => w * Λ' u)]
    refine Finset.sum_congr rfl fun u' _ => ?_
    rw [hL, Finset.mul_sum]
  calc _ ≤ ∑ u' ∈ U', ∑ t ∈ eq9_box Gs C', ∑ t' ∈ eq9_box Gs C',
        ∑ b ∈ Finset.range (Gs i0), (w * dl i0 u' t t' b * Q u' t t') *
          (L u' + 2 * (Gs i0 : ℝ)) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun u' _ => ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t ht => ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t' ht' => ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg
          (mul_nonneg (mul_nonneg hw0 (hdl0 _ _ _ _ _)) (hQ0 _ _ _))]
        exact mul_le_mul_of_nonneg_left (hcore u' t t' b ht ht')
          (mul_nonneg (mul_nonneg hw0 (hdl0 _ _ _ _ _)) (hQ0 _ _ _))
    _ = ∑ u' ∈ U', (w * (L u' + 2 * (Gs i0 : ℝ))) * ∑ t ∈ eq9_box Gs C',
          ∑ t' ∈ eq9_box Gs C', Q u' t t' * ∑ b ∈ Finset.range (Gs i0), dl i0 u' t t' b := by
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
its steps; later draws integrate out (`eq9_intout`); the draws of band `h` do not depend
on `u_h`, so `H4.moved_draw_shift` (`eq9_core1D`) moves the selected draw from the path
to the distinguished corner at cost `2G_h/R_h`; what remains is the conditional mean
`eq9_tsum` at `z_0`. Proved from `eq9_move_fixed`. -/
theorem eq9_move (ct : Ctx) (hG : ∀ hh : Fin ct.H, 1 ≤ ct.G hh)
    (hR : ∀ hh : Fin ct.H, 1 ≤ ct.R hh) {N : ℕ}
    (s : Sched ct.H N) (hs : ct.SchedOK s) (l n : ℤ) (v : ℕ) (ω : Fin N → Bool)
    (hω : ω ≠ fun _ => false) (m : ℤ) (Λ : Fin N → ℕ → ℕ → (Fin ct.H → ℕ) → ℝ)
    (hΛ : ∀ (i0 : Fin N) (x M : ℕ) (u : Fin ct.H → ℕ) (t t' : Fin N → ℕ),
      (∀ i, t i < ct.G (s.band i)) → (∀ i, t' i < ct.G (s.band i)) →
      eq9_tsum ct (s.band i0) M (s.hi i0) (ct.cornerPos s x M u t t' i0)
        ((x : ℤ) + ∑ h : Fin ct.H, ct.q h M * (u h : ℤ))
        (((m * l : ℤ) : ℝ) / (ct.b : ℝ) ^ (C2.B ct)) ≤ Λ i0 x M u) :
    ∃ i0 : Fin N, eq9_hsum ct s l n v ω m ≤
      (∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ (C2.Mset ct), ∑ u ∈ ct.ubox,
        C2.jw ct x M * (∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹) * Λ i0 x M u) +
      2 * ((ct.G (s.band i0) : ℝ) / ct.R (s.band i0)) * ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ (C2.Mset ct), C2.jw ct x M := by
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
  refine ⟨i0, ?_⟩
  set w : ℝ := ∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹ with hw
  have hjw0 : ∀ (x : ℤ) M, 0 ≤ C2.jw ct x M := fun x M => C2.jw_nonneg ct x M
  have hfix := fun (x M : ℕ) => eq9_move_fixed ct hG hR s hs l n v ω m i0 hi0 hmax0 x M
    (Λ i0 x M) (fun u t t' ht ht' => hΛ i0 x M u t t' ht ht')
  unfold eq9_hsum
  have e : ∀ (x M : ℕ), ∑ u ∈ ct.ubox, ∑ t ∈ ct.tbox s, ∑ t' ∈ ct.tbox s,
      ((C2.lawW ct s x M u t t' : ℝ) : ℂ) * Spec.e (m * eq9_mphase ct s x M u t t' l n v ω) =
      ((C2.jw ct x M : ℝ) : ℂ) * ∑ u ∈ ct.ubox, ∑ t ∈ ct.tbox s, ∑ t' ∈ ct.tbox s,
        (((∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹) * ∏ i, (ct.dlaw (s.band i) M (s.hi i)
          (ct.cornerPos s x M u t t' i) (t i) * ct.dlaw (s.band i) M (s.hi i)
          (ct.cornerPos s x M u t t' i) (t' i)) : ℝ) : ℂ) *
          Spec.e (m * eq9_mphase ct s x M u t t' l n v ω) := by
    intro x M
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t' _ => ?_
    simp only [C2.lawW]
    push_cast
    ring
  simp only [e]
  calc _ ≤ ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ (C2.Mset ct), C2.jw ct x M *
        (∑ u ∈ ct.ubox, w * Λ i0 x M u + 2 * ((ct.G (s.band i0) : ℝ) / ct.R (s.band i0))) := by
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


/-! ### The mixed harmonics at `d = 2` (PR "Quadratics", l.50–72)

At `d = 2`, `P'(z - q t) = P'(z) - 2 a q t` (`eq9_dP`), so the moved distinguished draw mean is a
linear exponential sum in the draw `t`.  The draw law at every sampled corner is uniform on
`[0, G_h)` up to `X^{-θ}` (`eq9_dlaw_unif`; all tents of (8) are `1 - O(X^{-.6})` since every
`f_α` is `O(X^{-.7})`), and the uniform geometric mean `eq9_geo` is bounded on average by
expanding its square and applying `claimQ_eq5quad` (the replacement of (5), with `n = 0`) to each
difference `t - t'`. -/

/-- at `d = 2`, `P'` is affine with slope `2a`. -/
theorem eq9_dP (P : ℤ[X]) (hd : P.natDegree = 2) (w s : ℤ) :
    (derivative P).eval (w - s) = (derivative P).eval w - 2 * P.leadingCoeff * s := by
  have hlc : P.leadingCoeff = P.coeff 2 := by rw [Polynomial.leadingCoeff, hd]
  have hP : P = C (P.coeff 2) * X ^ 2 + C (P.coeff 1) * X + C (P.coeff 0) := by
    conv_lhs => rw [P.as_sum_range_C_mul_X_pow, hd]
    simp [Finset.sum_range_succ]
    ring
  set a2 := P.coeff 2
  set a1 := P.coeff 1
  set a0 := P.coeff 0
  rw [hlc, hP]
  simp
  ring

/-- the uniform geometric mean `‖G⁻¹ ∑_{t<G} e(φ t)‖`. -/
def eq9_geo (G : ℕ) (φ : ℝ) : ℝ := ‖((G : ℂ))⁻¹ * ∑ t ∈ Finset.range G, Spec.e (φ * t)‖

theorem eq9_geo_nonneg (G : ℕ) (φ : ℝ) : 0 ≤ eq9_geo G φ := norm_nonneg _

/-- the moved draw mean at `d = 2`: uniform geometric mean plus the distance of the draw law
from the uniform law. -/
theorem eq9_tsum_le_geo (ct : Ctx) (hd : ct.P.natDegree = 2) (hh : Fin ct.H) (M p : ℕ)
    (c z : ℤ) (κ : ℝ) :
    eq9_tsum ct hh M p c z κ ≤
      eq9_geo (ct.G hh) (-(κ * ((2 * ct.P.leadingCoeff * ct.q hh M : ℤ) : ℝ))) +
      ∑ t ∈ Finset.range (ct.G hh), |ct.dlaw hh M p c t - ((ct.G hh : ℝ))⁻¹| := by
  unfold eq9_tsum eq9_geo
  set G := ct.G hh with hG
  set φ : ℝ := -(κ * ((2 * ct.P.leadingCoeff * ct.q hh M : ℤ) : ℝ)) with hφ
  set E0 := Spec.e (κ * (((derivative ct.P).eval z : ℤ) : ℝ)) with hE0
  have he : ∀ t : ℕ, Spec.e (κ * (((derivative ct.P).eval (z - ct.q hh M * t) : ℤ) : ℝ)) =
      E0 * Spec.e (φ * t) := by
    intro t
    rw [hE0, ← H4.wi_e_add, eq9_dP ct.P hd]
    congr 1
    rw [hφ]; push_cast; ring
  simp_rw [he]
  have h1 : ∑ t ∈ Finset.range G, ((ct.dlaw hh M p c t : ℝ) : ℂ) * (E0 * Spec.e (φ * t)) =
      E0 * ((((G : ℂ))⁻¹ * ∑ t ∈ Finset.range G, Spec.e (φ * t)) +
        ∑ t ∈ Finset.range G, (((ct.dlaw hh M p c t - ((G : ℝ))⁻¹ : ℝ) : ℂ) * Spec.e (φ * t))) := by
    rw [Finset.mul_sum (s := Finset.range G) (a := ((G : ℂ))⁻¹), ← Finset.sum_add_distrib,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    push_cast; ring
  rw [h1, norm_mul, H4.norm_e, one_mul]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun t _ => ?_))
  rw [norm_mul, H4.norm_e, mul_one, Complex.norm_real, Real.norm_eq_abs]

/-- squared geometric means, averaged: expansion into differences `t - t'`. -/
theorem eq9_geo_sq {ι : Type*} (S : Finset ι) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (φ : ι → ℝ)
    (G : ℕ) :
    ∑ i ∈ S, w i * eq9_geo G (φ i) ^ 2 ≤ ((G : ℝ) ^ 2)⁻¹ *
      ∑ t ∈ Finset.range G, ∑ t' ∈ Finset.range G,
        ‖∑ i ∈ S, (w i : ℂ) * Spec.e (φ i * ((t : ℝ) - t'))‖ := by
  have hsq : ∀ i, eq9_geo G (φ i) ^ 2 = ((G : ℝ) ^ 2)⁻¹ *
      (∑ t ∈ Finset.range G, ∑ t' ∈ Finset.range G, Spec.e (φ i * ((t : ℝ) - t'))).re := by
    intro i
    unfold eq9_geo
    set Sg := ∑ t ∈ Finset.range G, Spec.e (φ i * t) with hSg
    have e1 : ∑ t ∈ Finset.range G, ∑ t' ∈ Finset.range G, Spec.e (φ i * ((t : ℝ) - t')) =
        Sg * (starRingEnd ℂ) Sg := by
      rw [hSg, map_sum, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun t' _ => ?_
      rw [H4.wi_e_conj, ← H4.wi_e_add]
      congr 1; ring
    rw [e1, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq, norm_mul, mul_pow,
      norm_inv, Complex.norm_natCast, inv_pow]
  have hre : ∀ i, w i * eq9_geo G (φ i) ^ 2 = ((G : ℝ) ^ 2)⁻¹ *
      (∑ t ∈ Finset.range G, ∑ t' ∈ Finset.range G,
        (w i : ℂ) * Spec.e (φ i * ((t : ℝ) - t'))).re := by
    intro i
    rw [hsq i]
    have : (∑ t ∈ Finset.range G, ∑ t' ∈ Finset.range G, (w i : ℂ) * Spec.e (φ i * ((t : ℝ) - t')))
        = (w i : ℂ) * ∑ t ∈ Finset.range G, ∑ t' ∈ Finset.range G,
          Spec.e (φ i * ((t : ℝ) - t')) := by
      simp only [Finset.mul_sum]
    rw [this, Complex.re_ofReal_mul]
    ring
  simp_rw [hre]
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← Complex.re_sum]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := S)]
  rw [Complex.re_sum]
  refine Finset.sum_le_sum fun t _ => ?_
  rw [Complex.re_sum]
  refine Finset.sum_le_sum fun t' _ => ?_
  exact (Complex.re_le_norm _)

/-! #### The draw law at `d = 2` is nearly uniform -/

theorem eq9_prod_ge {ι : Type*} (S : Finset ι) (g : ι → ℝ) (h0 : ∀ i, 0 ≤ g i)
    (h1 : ∀ i, g i ≤ 1) : 1 - ∑ i ∈ S, (1 - g i) ≤ ∏ i ∈ S, g i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hP0 : 0 ≤ ∏ i ∈ S, g i := Finset.prod_nonneg fun i _ => h0 i
    have hP1 : ∏ i ∈ S, g i ≤ 1 := Finset.prod_le_one₀ (fun i _ => h0 i) fun i _ => h1 i
    nlinarith [h0 a, h1 a]

theorem eq9_dist1_le_abs (z : ℝ) : dist1 z ≤ |z| := by
  unfold dist1
  have := round_le z 0
  simpa using this

theorem eq9_dco_nonneg (ct : Ctx) (hb : Fin ct.H) (α : (Fin ct.H → ℕ) × ℕ) :
    0 ≤ ct.dco hb α := by
  unfold Ctx.dco
  have h1 : (0 : ℝ) ≤ (ct.b : ℝ) ^ (-(4 * ct.wd hb)) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have h2 : (0 : ℝ) ≤ ∏ h : Fin ct.H, ((ct.R h : ℝ) ^ (α.1 h))⁻¹ := by positivity
  have h3 : (0 : ℝ) ≤ ((ct.Y : ℝ) ^ α.2)⁻¹ := by positivity
  positivity

/-- the draw weight (8) is at least `1 - ∑_α |f_α| t δ_α⁻¹`. -/
theorem eq9_dwt_ge (ct : Ctx) (hb : Fin ct.H) (M p : ℕ) (c : ℤ) (t : ℕ) :
    1 - ∑ α ∈ ct.monos hb, |ct.fco hb M p c α| * t * (ct.dco hb α)⁻¹ ≤ ct.dwt hb M p c t := by
  unfold Ctx.dwt
  set g : (Fin ct.H → ℕ) × ℕ → ℝ := fun α =>
    max 0 (1 - dist1 (ct.fco hb M p c α * t) / ct.dco hb α) with hg
  have hy : ∀ α, 0 ≤ dist1 (ct.fco hb M p c α * t) / ct.dco hb α := fun α =>
    div_nonneg (H4.dist1_nonneg _) (eq9_dco_nonneg ct hb α)
  have h0 : ∀ α, 0 ≤ g α := fun α => le_max_left _ _
  have h1 : ∀ α, g α ≤ 1 := fun α => max_le (by norm_num) (by linarith [hy α])
  refine le_trans ?_ (eq9_prod_ge _ g h0 h1)
  have : ∀ α ∈ ct.monos hb, 1 - g α ≤ |ct.fco hb M p c α| * t * (ct.dco hb α)⁻¹ := by
    intro α _
    have e1 : 1 - g α ≤ dist1 (ct.fco hb M p c α * t) / ct.dco hb α := by
      have := le_max_right 0 (1 - dist1 (ct.fco hb M p c α * t) / ct.dco hb α)
      simp only [hg]; linarith
    refine e1.trans ?_
    rw [div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.2 (eq9_dco_nonneg ct hb α))
    refine (eq9_dist1_le_abs _).trans (le_of_eq ?_)
    rw [abs_mul, Nat.abs_cast]
  linarith [Finset.sum_le_sum this]

/-- if every draw weight is `≥ 1 - ε`, the draw law is `2ε`-close to uniform. -/
theorem eq9_tv_unif (ct : Ctx) (hb : Fin ct.H) (M p : ℕ) (c : ℤ) (ε : ℝ) (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1 / 2) (hε : ∀ t < ct.G hb, 1 - ε ≤ ct.dwt hb M p c t) :
    ∑ t ∈ Finset.range (ct.G hb), |ct.dlaw hb M p c t - ((ct.G hb : ℝ))⁻¹| ≤ 2 * ε := by
  set G := ct.G hb with hGdef
  rcases Nat.eq_zero_or_pos G with hG0 | hGpos
  · rw [hG0]; simp; linarith
  have hGr : (0 : ℝ) < G := by exact_mod_cast hGpos
  have hw1 : ∀ t, ct.dwt hb M p c t ≤ 1 := fun t =>
    Finset.prod_le_one₀ (fun α _ => le_max_left _ _) fun α _ => max_le (by norm_num) (by
      have := div_nonneg (H4.dist1_nonneg (ct.fco hb M p c α * t)) (eq9_dco_nonneg ct hb α)
      linarith)
  set S := ∑ t ∈ Finset.range G, ct.dwt hb M p c t with hS
  have hSlo : (G : ℝ) * (1 - ε) ≤ S := by
    have := Finset.sum_le_sum fun t (ht : t ∈ Finset.range G) => hε t (Finset.mem_range.1 ht)
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
    linarith
  have hShi : S ≤ G := by
    have := Finset.sum_le_sum fun t (_ : t ∈ Finset.range G) => hw1 t
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at this
    linarith
  have hSpos : 0 < S := by nlinarith
  have hper : ∀ t ∈ Finset.range G, |ct.dlaw hb M p c t - ((G : ℝ))⁻¹| ≤ ε / S := by
    intro t ht
    have h1 := hε t (Finset.mem_range.1 ht)
    have h2 := hw1 t
    have e : ct.dlaw hb M p c t - ((G : ℝ))⁻¹ = (ct.dwt hb M p c t - S / G) / S := by
      unfold Ctx.dlaw
      rw [← hS]
      field_simp
    rw [e, abs_div, abs_of_pos hSpos]
    refine div_le_div_of_nonneg_right ?_ hSpos.le
    have h3 : 1 - ε ≤ S / G := by rw [le_div_iff₀ hGr]; linarith
    have h4 : S / G ≤ 1 := by rw [div_le_iff₀ hGr]; linarith
    rw [abs_le]; constructor <;> linarith
  calc _ ≤ ∑ t ∈ Finset.range G, ε / S := Finset.sum_le_sum hper
    _ = G * (ε / S) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ 2 * ε := by
        rw [mul_div_assoc', div_le_iff₀ hSpos]
        nlinarith

/-- the coefficient `f_α` and the width `δ_α` of (8) at `d = 2`: every `α` has degree `≤ 1`. -/
theorem eq9_term_bound (ct : Ctx) (hd : ct.P.natDegree = 2) (hb : Fin ct.H) (M p : ℕ) (c : ℤ)
    (t : ℕ) (α : (Fin ct.H → ℕ) × ℕ) (hα : α ∈ ct.monos hb) (Qr Z : ℝ) (hbpos : 0 < ct.b)
    (hQ1 : 1 ≤ Qr) (hQ : (ct.Q : ℝ) ≤ Qr) (hqQ : ∀ h : Fin ct.H, |(ct.q h M : ℝ)| ≤ Qr)
    (hZ1 : 1 ≤ Z) (hRZ : ∀ h : Fin ct.H, (ct.R h : ℝ) ≤ Z) (hYZ : (ct.Y : ℝ) ≤ Z) :
    |ct.fco hb M p c α| * t * (ct.dco hb α)⁻¹ ≤
      |(ct.q hb M : ℝ)| * ((2 * |(ct.P.coeff 2 : ℝ)| + |(ct.P.coeff 1 : ℝ)|) * (|(c : ℝ)| + 1 + Qr))
        / (ct.b : ℝ) ^ p * t * ((ct.b : ℝ) ^ (4 * ct.wd hb) * Z) := by
  have hmem := (Finset.mem_filter.1 hα).2
  have hdd : ct.d = 2 := hd
  have hn : (∑ h : Fin ct.H, α.1 h) + α.2 ≤ 1 := by rw [hdd] at hmem; omega
  set n := (∑ h : Fin ct.H, α.1 h) + α.2 with hndef
  set K : ℝ := 2 * |(ct.P.coeff 2 : ℝ)| + |(ct.P.coeff 1 : ℝ)| with hK
  have hK0 : 0 ≤ K := by positivity
  -- the derivative values
  have hP : ct.P = C (ct.P.coeff 2) * X ^ 2 + C (ct.P.coeff 1) * X + C (ct.P.coeff 0) := by
    conv_lhs => rw [ct.P.as_sum_range_C_mul_X_pow, hd]
    simp [Finset.sum_range_succ]
    ring
  have hH : |((((hasseDeriv n (derivative ct.P)).eval c : ℤ) : ℝ))| * Qr ^ n ≤
      K * (|(c : ℝ)| + 1 + Qr) := by
    set a2 := ct.P.coeff 2
    set a1 := ct.P.coeff 1
    set a0 := ct.P.coeff 0
    have hc0 : 0 ≤ |(c : ℝ)| := abs_nonneg _
    have hQ0 : 0 ≤ Qr := by linarith
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hn with h0 | h1
    · rw [h0, hasseDeriv_zero, LinearMap.id_apply, pow_zero, mul_one]
      have e : (derivative ct.P).eval c = 2 * a2 * c + a1 := by rw [hP]; simp; ring
      rw [e]; push_cast
      calc |2 * (a2 : ℝ) * c + a1| ≤ |2 * (a2 : ℝ) * c| + |(a1 : ℝ)| := abs_add_le _ _
        _ = 2 * |(a2 : ℝ)| * |(c : ℝ)| + |(a1 : ℝ)| := by
            rw [abs_mul, abs_mul]; norm_num
        _ ≤ K * (|(c : ℝ)| + 1 + Qr) := by
            rw [hK]; nlinarith [abs_nonneg (a1 : ℝ), abs_nonneg (a2 : ℝ)]
    · rw [h1, hasseDeriv_one, pow_one]
      have e : (derivative (derivative ct.P)).eval c = 2 * a2 := by rw [hP]; simp; ring
      rw [e]; push_cast
      rw [abs_mul]; norm_num
      rw [hK]; nlinarith [abs_nonneg (a1 : ℝ), abs_nonneg (a2 : ℝ)]
  -- the multinomial factor
  have hmult0 : 0 ≤ ((n.factorial : ℝ) / ((∏ h : Fin ct.H, ((α.1 h).factorial : ℝ)) *
      (α.2.factorial : ℝ))) := by positivity
  have hmult1 : ((n.factorial : ℝ) / ((∏ h : Fin ct.H, ((α.1 h).factorial : ℝ)) *
      (α.2.factorial : ℝ))) ≤ 1 := by
    have hnf : (n.factorial : ℝ) = 1 := by exact_mod_cast Nat.factorial_eq_one.2 hn
    have hden : (1 : ℝ) ≤ (∏ h : Fin ct.H, ((α.1 h).factorial : ℝ)) * (α.2.factorial : ℝ) := by
      have h1n : 1 ≤ ∏ h : Fin ct.H, (α.1 h).factorial :=
        Finset.one_le_prod' fun h _ => Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero _)
      have h1 : (1 : ℝ) ≤ ∏ h : Fin ct.H, ((α.1 h).factorial : ℝ) := by exact_mod_cast h1n
      have h2 : (1 : ℝ) ≤ (α.2.factorial : ℝ) := by
        exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero _)
      nlinarith
    rw [hnf, div_le_one (by linarith)]
    exact hden
  -- the monomial factor
  have hmono : |∏ h : Fin ct.H, (ct.q h M : ℝ) ^ (α.1 h)| * |(ct.Q : ℝ) ^ α.2| ≤ Qr ^ n := by
    rw [Finset.abs_prod, hndef, pow_add, ← Finset.prod_pow_eq_pow_sum]
    refine mul_le_mul ?_ ?_ (abs_nonneg _) (by positivity)
    · refine Finset.prod_le_prod₀ (fun h _ => abs_nonneg _) fun h _ => ?_
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hqQ h) _
    · rw [abs_pow, abs_of_nonneg (Nat.cast_nonneg _)]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) hQ _
  have hbp : (0 : ℝ) < (ct.b : ℝ) ^ p := by
    have : (0 : ℝ) < ct.b := by exact_mod_cast hbpos
    positivity
  set Hn : ℝ := (((hasseDeriv n (derivative ct.P)).eval c : ℤ) : ℝ) with hHn
  set mult : ℝ := ((n.factorial : ℝ) / ((∏ h : Fin ct.H, ((α.1 h).factorial : ℝ)) *
      (α.2.factorial : ℝ))) with hmult
  set PQ : ℝ := ∏ h : Fin ct.H, (ct.q h M : ℝ) ^ (α.1 h) with hPQ
  have hf : |ct.fco hb M p c α| ≤ |(ct.q hb M : ℝ)| * (K * (|(c : ℝ)| + 1 + Qr)) /
      (ct.b : ℝ) ^ p := by
    have e : ct.fco hb M p c α = (ct.q hb M : ℝ) * Hn * mult * PQ * (ct.Q : ℝ) ^ α.2 /
        (ct.b : ℝ) ^ p := rfl
    rw [e, abs_div, abs_of_pos hbp]
    refine div_le_div_of_nonneg_right ?_ hbp.le
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hmult0]
    have hq0 : 0 ≤ |(ct.q hb M : ℝ)| := abs_nonneg _
    have h1 : |Hn| * mult * (|PQ| * |(ct.Q : ℝ) ^ α.2|) ≤ |Hn| * 1 * Qr ^ n := by
      gcongr
    calc |(ct.q hb M : ℝ)| * |Hn| * mult * |PQ| * |(ct.Q : ℝ) ^ α.2|
        = |(ct.q hb M : ℝ)| * (|Hn| * mult * (|PQ| * |(ct.Q : ℝ) ^ α.2|)) := by ring
      _ ≤ |(ct.q hb M : ℝ)| * (|Hn| * 1 * Qr ^ n) := mul_le_mul_of_nonneg_left h1 hq0
      _ ≤ _ := by rw [mul_one]; exact mul_le_mul_of_nonneg_left hH hq0
  have hdco : (ct.dco hb α)⁻¹ ≤ (ct.b : ℝ) ^ (4 * ct.wd hb) * Z := by
    unfold Ctx.dco
    rw [Real.rpow_neg (Nat.cast_nonneg _)]
    simp only [mul_inv, Finset.prod_inv_distrib, inv_inv]
    have hprod : (∏ h : Fin ct.H, (ct.R h : ℝ) ^ (α.1 h)) * (ct.Y : ℝ) ^ α.2 ≤ Z ^ n := by
      rw [hndef, pow_add, ← Finset.prod_pow_eq_pow_sum]
      refine mul_le_mul (Finset.prod_le_prod₀ (fun h _ => by positivity) fun h _ =>
        pow_le_pow_left₀ (Nat.cast_nonneg _) (hRZ h) _)
        (pow_le_pow_left₀ (Nat.cast_nonneg _) hYZ _) (by positivity) (by positivity)
    have hZn : Z ^ n ≤ Z := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hn with h | h
      · rw [h, pow_zero]; exact hZ1
      · rw [h, pow_one]
    have hb0 : 0 ≤ (ct.b : ℝ) ^ (4 * ct.wd hb) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    calc (ct.b : ℝ) ^ (4 * ct.wd hb) * (∏ h : Fin ct.H, (ct.R h : ℝ) ^ (α.1 h)) *
          (ct.Y : ℝ) ^ α.2
        = (ct.b : ℝ) ^ (4 * ct.wd hb) * ((∏ h : Fin ct.H, (ct.R h : ℝ) ^ (α.1 h)) *
          (ct.Y : ℝ) ^ α.2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hprod.trans hZn) hb0
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  have hd0 : 0 ≤ (ct.dco hb α)⁻¹ := inv_nonneg.2 (eq9_dco_nonneg ct hb α)
  calc |ct.fco hb M p c α| * t * (ct.dco hb α)⁻¹
      ≤ (|(ct.q hb M : ℝ)| * (K * (|(c : ℝ)| + 1 + Qr)) / (ct.b : ℝ) ^ p) * t *
          ((ct.b : ℝ) ^ (4 * ct.wd hb) * Z) := by
        gcongr

/-- averaged geometric means: AM–GM against `λ`, then the squared expansion. -/
theorem eq9_geo_avg (ct : Ctx) (hh : Fin ct.H) (φ : ℕ → ℝ) (A0 B0 lam : ℝ) (hlam : 0 < lam)
    (hB0 : 0 ≤ B0) (hG : 1 ≤ ct.G hh)
    (hA : ∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ C2.Mset ct, C2.jw ct x M ≤ A0)
    (hB : ∀ t t' : ℕ, t < ct.G hh → t' < ct.G hh → t ≠ t' →
      ‖∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ C2.Mset ct,
        (C2.jw ct x M : ℂ) * Spec.e (φ M * ((t : ℝ) - t'))‖ ≤ B0) :
    ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ C2.Mset ct, ∑ u ∈ ct.ubox,
      C2.jw ct x M * (∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹) * eq9_geo (ct.G hh) (φ M)
      ≤ lam / 2 * A0 + (1 / (2 * lam)) * (A0 / ct.G hh + B0) := by
  have hjw0 : ∀ (x : ℤ) M, 0 ≤ C2.jw ct x M := fun x M => C2.jw_nonneg ct x M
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
  set G := ct.G hh with hGdef
  have hGr : (1 : ℝ) ≤ G := by exact_mod_cast hG
  set g : ℕ → ℝ := fun M => eq9_geo G (φ M) with hg
  have hg0 : ∀ M, 0 ≤ g M := fun M => eq9_geo_nonneg _ _
  have hamgm : ∀ M, g M ≤ lam / 2 + g M ^ 2 / (2 * lam) := by
    intro M
    rw [div_add_div _ _ (by norm_num : (2 : ℝ) ≠ 0) (by positivity), le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (g M - lam)]
  -- step 1: drop `u`, use AM-GM, extend `x`
  have s1 : ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ C2.Mset ct, ∑ u ∈ ct.ubox,
      C2.jw ct x M * (∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹) * g M ≤
      ∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ C2.Mset ct,
        C2.jw ct x M * (lam / 2 + g M ^ 2 / (2 * lam)) := by
    calc _ ≤ ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ C2.Mset ct,
          C2.jw ct x M * (lam / 2 + g M ^ 2 / (2 * lam)) := by
          refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun M _ => ?_
          have e : ∑ u ∈ ct.ubox, C2.jw ct x M * (∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹) * g M =
              (C2.jw ct x M * g M) * ∑ u ∈ ct.ubox, ∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹ := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => ?_; ring
          rw [e]
          have h0 : 0 ≤ C2.jw ct x M * g M := mul_nonneg (hjw0 _ _) (hg0 _)
          calc (C2.jw ct x M * g M) * _ ≤ (C2.jw ct x M * g M) * 1 :=
                mul_le_mul_of_nonneg_left hsumu h0
            _ = C2.jw ct x M * g M := mul_one _
            _ ≤ _ := mul_le_mul_of_nonneg_left (hamgm M) (hjw0 _ _)
      _ ≤ _ := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun x _ _ =>
            Finset.sum_nonneg fun M _ => mul_nonneg (hjw0 _ _) (by positivity)
          intro x hx
          simp only [Finset.mem_Ico, Finset.mem_range] at hx ⊢
          omega
  -- step 2: the square
  have s2 : ∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ C2.Mset ct, C2.jw ct x M * g M ^ 2 ≤
      A0 / G + B0 := by
    have hprod := eq9_geo_sq (Finset.range (4 * ct.Xn) ×ˢ C2.Mset ct)
      (fun xM => C2.jw ct xM.1 xM.2) (fun xM => hjw0 _ _) (fun xM => φ xM.2) G
    rw [Finset.sum_product] at hprod
    refine hprod.trans ?_
    have hall : ∀ t t' : ℕ, ‖∑ xM ∈ Finset.range (4 * ct.Xn) ×ˢ C2.Mset ct,
        ((C2.jw ct xM.1 xM.2 : ℝ) : ℂ) * Spec.e (φ xM.2 * ((t : ℝ) - t'))‖ ≤ A0 := by
      intro t t'
      rw [Finset.sum_product]
      refine (norm_sum_le _ _).trans (le_trans (Finset.sum_le_sum fun x _ =>
        (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun M _ => ?_))) hA)
      rw [norm_mul, H4.norm_e, mul_one, Complex.norm_real, Real.norm_of_nonneg (hjw0 _ _)]
    have hterm : ∀ t ∈ Finset.range G, ∀ t' ∈ Finset.range G,
        ‖∑ xM ∈ Finset.range (4 * ct.Xn) ×ˢ C2.Mset ct,
          ((C2.jw ct xM.1 xM.2 : ℝ) : ℂ) * Spec.e (φ xM.2 * ((t : ℝ) - t'))‖ ≤
        (if t' = t then A0 else 0) + B0 := by
      intro t ht t' ht'
      by_cases htt : t' = t
      · rw [if_pos htt]
        exact le_trans (hall t t') (le_add_of_nonneg_right hB0)
      · rw [if_neg htt, zero_add, Finset.sum_product]
        exact hB t t' (Finset.mem_range.1 ht) (Finset.mem_range.1 ht') (Ne.symm htt)
    have hin : ∀ t ∈ Finset.range G, ∑ t' ∈ Finset.range G, ((if t' = t then A0 else 0) + B0)
        = A0 + (G : ℝ) * B0 := by
      intro t ht
      rw [Finset.sum_add_distrib]
      simp [Finset.mem_range.1 ht]
    calc ((G : ℝ) ^ 2)⁻¹ * ∑ t ∈ Finset.range G, ∑ t' ∈ Finset.range G,
          ‖∑ xM ∈ Finset.range (4 * ct.Xn) ×ˢ C2.Mset ct,
            ((C2.jw ct xM.1 xM.2 : ℝ) : ℂ) * Spec.e (φ xM.2 * ((t : ℝ) - t'))‖
        ≤ ((G : ℝ) ^ 2)⁻¹ * ∑ t ∈ Finset.range G, ∑ t' ∈ Finset.range G,
          ((if t' = t then A0 else 0) + B0) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t ht => Finset.sum_le_sum fun t' ht' =>
            hterm t ht t' ht') (by positivity)
      _ = ((G : ℝ) ^ 2)⁻¹ * ((G : ℝ) * (A0 + (G : ℝ) * B0)) := by
          rw [Finset.sum_congr rfl hin, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = A0 / G + B0 := by field_simp
  calc _ = ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ C2.Mset ct, ∑ u ∈ ct.ubox,
        C2.jw ct x M * (∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹) * g M := rfl
    _ ≤ _ := s1
    _ = lam / 2 * ∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ C2.Mset ct, C2.jw ct x M +
        (1 / (2 * lam)) * ∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ C2.Mset ct,
          C2.jw ct x M * g M ^ 2 := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun M _ => ?_
        ring
    _ ≤ _ := by
        have hA0 : 0 ≤ ∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ C2.Mset ct, C2.jw ct x M :=
          Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun M _ => hjw0 _ _
        gcongr

theorem eq9_basic4 (b : ℕ) (P : ℤ[X]) :
    RegimeQ b P (fun pr => HaightOK P.natDegree pr.m pr.E ∧ lam P.natDegree ≤ pr.a0 ∧
      pr.a0 ≤ 2 * lam P.natDegree ∧ 0 < pr.η1 ∧ pr.η1 ≤ 1 / 1000 ∧ 0 < pr.χ ∧ pr.χ ≤ 1) := by
  intro m E hE a0 c0 l' ha1 ha2 hc0 hs CP hCP
  exact ⟨0, fun k _ _ => ⟨1 / 1000, by norm_num, fun η1 h1 h2 =>
    ⟨1, one_pos, fun χ h3 h4 => ⟨hE, ha1, ha2, h1, h2.le, h3, h4.le⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
/-- (INT eq. (8) at `d = 2`): at every corner reached by the sampling
law, the draw law (8) is `X^{-θ}`-close to uniform on `[0, G_h)` in total variation.  (All `f_α`
are `O(X^{1.06 - 1.8})` because `p ≥ 2A`, while `t < G_h ≤ X^{η₁/2}` and `δ_α ≥ X^{-6η₁}`.) -/
theorem eq9_dlaw_unif (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : P.natDegree = 2)
    (hlead : 0 < P.leadingCoeff) :
    RegimeQ b P (fun pr => ForBands b P pr (fun cts => ∃ θ : ℝ, 0 < θ ∧ ∀ Nmax : ℕ, ∃ C : ℝ,
      0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ N ≤ Nmax, ∀ s : Sched (cts ν).H N, (cts ν).SchedOK s →
      ∀ (i0 : Fin N) (x : ℕ), x < 2 * (cts ν).Xn → ∀ M ∈ C2.Mset (cts ν),
      ∀ u : Fin (cts ν).H → ℕ, (∀ h, u h < (cts ν).R h) → ∀ t t' : Fin N → ℕ,
      (∀ i, t i < (cts ν).G (s.band i)) → (∀ i, t' i < (cts ν).G (s.band i)) →
        ∑ a ∈ Finset.range ((cts ν).G (s.band i0)),
          |(cts ν).dlaw (s.band i0) M (s.hi i0) ((cts ν).cornerPos s x M u t t' i0) a
            - (((cts ν).G (s.band i0) : ℕ) : ℝ)⁻¹| ≤ C * ((b : ℝ) ^ ν) ^ (-θ))) := by
  refine regimeQ_mono (eq9_basic4 b P) ?_
  rintro pr ⟨hE, ha1, ha2, hη, hη', hχ, hχ1⟩ ν1 bands hbands
  -- a uniform bound for the number of bands (as in `claimQ_L_growth_holds`)
  have hm1 : (1 : ℝ) ≤ pr.m := by exact_mod_cast hE.1
  have hd0 : (0 : ℝ) < P.natDegree := by rw [hd]; norm_num
  have hΔ : 0 < Dl P.natDegree pr := by unfold Dl lam; positivity
  set Hmax : ℕ := ⌈4 * ((P.natDegree : ℝ) + 1) / Dl P.natDegree pr⌉₊ with hHmax
  have hHb : ∀ ν, ν1 ≤ ν → pr.CP ≤ ν → 1 ≤ ν → (bands ν).H ≤ Hmax := by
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
    have hCPr : (pr.CP : ℝ) ≤ ν := by exact_mod_cast hCPν
    have hA : (0 : ℝ) ≤ ((2 * Aex ν : ℕ) : ℝ) := by positivity
    push_cast at hcn hA
    have key : ((bands ν).H : ℝ) * (Dl P.natDegree pr * ν) ≤
        4 * (((P.natDegree : ℝ) + 1) * ν) := by
      nlinarith
    have hle : ((bands ν).H : ℝ) ≤ 4 * ((P.natDegree : ℝ) + 1) / Dl P.natDegree pr := by
      rw [le_div_iff₀ hΔ]
      have hν0 : (0 : ℝ) < ν := by linarith
      nlinarith
    exact Nat.cast_le.1 (hle.trans (Nat.le_ceil _))
  refine ⟨0.743, by norm_num, fun Nmax => ?_⟩
  set K : ℝ := 2 * |(P.coeff 2 : ℝ)| + |(P.coeff 1 : ℝ)| with hK
  have hK0 : 0 ≤ K := by positivity
  set Kc : ℝ := 2 + Hmax + Nmax with hKc
  have hKc0 : 0 ≤ Kc := by positivity
  set C1 : ℝ := 2 * K * (Kc + 2) * (b : ℝ) ^ 2 with hC1
  have hC10 : 0 ≤ C1 := by positivity
  set Cm : ℝ := 2 ^ (Hmax + 1) * C1 with hCm
  have hCm0 : 0 ≤ Cm := by positivity
  obtain ⟨n1, H1⟩ := eq9_tend b hb 0.8 (by norm_num) 2
  obtain ⟨n2, H2⟩ := eq9_tend b hb 0.743 (by norm_num) (2 * Cm)
  refine ⟨2 * Cm, by positivity, max (max n1 n2) (max ν1 (max pr.CP 1)),
    fun ν hν N hN s hs i0 x hx M hM u hu t t' ht ht' => ?_⟩
  simp only [max_le_iff] at hν
  obtain ⟨⟨hn1, hn2⟩, hν1, hCPν, hone⟩ := hν
  set ct : Ctx := ⟨b, P, pr, ν, bands ν⟩ with hct
  have hdct : ct.P.natDegree = 2 := hd
  have hHle : ct.H ≤ Hmax := hHb ν hν1 hCPν hone
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have hb0 : (0 : ℝ) < b := by linarith
  set X : ℝ := (b : ℝ) ^ ν with hXdef
  have hX1' : (1 : ℝ) < X := one_lt_pow₀ hb1 (by omega)
  have hX1 : (1 : ℝ) ≤ X := hX1'.le
  have hX0 : (0 : ℝ) < X := by linarith
  have hrp : ∀ e1 e2 : ℝ, e1 ≤ e2 → X ^ e1 ≤ X ^ e2 := fun e1 e2 he =>
    Real.rpow_le_rpow_of_exponent_le hX1 he
  have hbX : ∀ e : ℝ, (b : ℝ) ^ (e * ν) = X ^ e := by
    intro e; rw [mul_comm, Real.rpow_mul hb0.le, Real.rpow_natCast]
  have hX08 : 2 ≤ X ^ (0.8 : ℝ) := H1 ν hn1
  have hXC : 2 * Cm ≤ X ^ (0.743 : ℝ) := H2 ν hn2
  have hηle : ∀ h : ℕ, ct.η h ≤ 1 / 1000 := by
    intro h
    unfold Ctx.η
    have : pr.χ ^ (2 * h) ≤ 1 := pow_le_one₀ hχ.le hχ1
    have h0 : (0 : ℝ) ≤ pr.χ ^ (2 * h) := by positivity
    show pr.χ ^ (2 * h) * pr.η1 ≤ 1 / 1000
    nlinarith
  have hη0 : ∀ h : ℕ, 0 ≤ ct.η h := fun h => by
    show 0 ≤ pr.χ ^ (2 * h) * pr.η1; positivity
  -- sizes
  have hMle : (M : ℝ) ≤ 2 * X ^ (0.05 : ℝ) := by
    have h1 := (Finset.mem_Icc.1 hM).2
    have h2 : ((⌊2 * ct.Xr ^ muQ⌋₊ : ℕ) : ℝ) ≤ 2 * ct.Xr ^ muQ :=
      Nat.floor_le (by unfold Ctx.Xr; positivity)
    have h3 : (M : ℝ) ≤ ((⌊2 * ct.Xr ^ muQ⌋₊ : ℕ) : ℝ) := by exact_mod_cast h1
    have : muQ = 0.05 := rfl
    rw [this] at h2
    exact h3.trans h2
  have hqle : ∀ h : Fin ct.H, |(ct.q h M : ℝ)| ≤ 2 * X ^ (0.0515 : ℝ) := by
    intro h
    have ha := H4.Int.claim_eq5_a_le P pr ν (bands ν) hE ha1 ha2 (hbands ν hν1) h h.2
    rw [hd] at ha
    have hlam : lam 2 = 1 / 2000 := by unfold lam; norm_num
    rw [hlam] at ha
    have hba : (b : ℝ) ^ ((bands ν).a h) ≤ X ^ (0.0015 : ℝ) := by
      rw [← Real.rpow_natCast, ← hbX]
      exact Real.rpow_le_rpow_of_exponent_le hb1.le (by linarith)
    have e : (ct.q h M : ℝ) = (b : ℝ) ^ ((bands ν).a h) * (M : ℝ) := by
      show (((b : ℤ) ^ ((bands ν).a h) * (M : ℤ) : ℤ) : ℝ) = _
      push_cast; rfl
    rw [e, abs_of_nonneg (by positivity)]
    calc (b : ℝ) ^ ((bands ν).a h) * (M : ℝ) ≤ X ^ (0.0015 : ℝ) * (2 * X ^ (0.05 : ℝ)) :=
          mul_le_mul hba hMle (Nat.cast_nonneg _) (by positivity)
      _ = 2 * X ^ (0.0515 : ℝ) := by
          rw [mul_left_comm, ← Real.rpow_add hX0]; norm_num
  have hQle : (ct.Q : ℝ) ≤ X ^ (0.9 : ℝ) := by
    show ((b ^ Aex ν : ℕ) : ℝ) ≤ _
    push_cast
    rw [← Real.rpow_natCast, ← hbX]
    exact Real.rpow_le_rpow_of_exponent_le hb1.le (by
      unfold Aex; exact Nat.floor_le (by positivity))
  have hRle : ∀ h : ℕ, (ct.R h : ℝ) ≤ X ^ (0.001 : ℝ) := by
    intro h
    have h1 : (ct.R h : ℝ) ≤ X ^ ct.η h := Nat.floor_le (Real.rpow_nonneg hX0.le _)
    exact h1.trans (hrp _ _ (by have := hηle h; norm_num at this ⊢; linarith))
  have hGle : ∀ h : ℕ, (ct.G h : ℝ) ≤ X ^ (0.0005 : ℝ) := by
    intro h
    have h1 : (ct.G h : ℝ) ≤ X ^ (ct.η h / 2) := Nat.floor_le (Real.rpow_nonneg hX0.le _)
    exact h1.trans (hrp _ _ (by have := hηle h; norm_num at this ⊢; linarith))
  have hwle : ∀ h : ℕ, (b : ℝ) ^ (4 * ct.wd h) ≤ X ^ (0.004 : ℝ) := by
    intro h
    rw [← hbX]
    refine Real.rpow_le_rpow_of_exponent_le hb1.le ?_
    show 4 * (pr.χ * ct.η h * ν) ≤ 0.004 * ν
    have hν0 : (0 : ℝ) ≤ ν := Nat.cast_nonneg _
    have := hηle h
    have := hη0 h
    have : pr.χ * ct.η h ≤ 1 / 1000 := by nlinarith
    nlinarith
  have hpow2 : 2 * X ^ (0.0525 : ℝ) ≤ X := by
    calc 2 * X ^ (0.0525 : ℝ) ≤ X ^ (0.8 : ℝ) * X ^ (0.0525 : ℝ) :=
          mul_le_mul_of_nonneg_right hX08 (by positivity)
      _ = X ^ (0.8525 : ℝ) := by rw [← Real.rpow_add hX0]; norm_num
      _ ≤ X ^ (1 : ℝ) := hrp _ _ (by norm_num)
      _ = X := Real.rpow_one X
  -- the corner
  set c := ct.cornerPos s x M u t t' i0 with hcdef
  have hcle : |(c : ℝ)| ≤ Kc * X := by
    have e : (c : ℝ) = (x : ℝ) + ∑ h : Fin ct.H, (if h < s.band i0 then
        (ct.q h M : ℝ) * (u h : ℝ) else 0) + ∑ j, (if s.corner i0 j then
        (ct.q (s.band j) M : ℝ) * ((t j : ℝ) - t' j) else 0) := by
      rw [hcdef]; unfold Ctx.cornerPos; push_cast; rfl
    have hx' : (x : ℝ) ≤ 2 * X := by
      have : x < 2 * b ^ ν := hx
      have : (x : ℝ) < 2 * (b : ℝ) ^ ν := by exact_mod_cast this
      linarith
    have h1 : ∀ h : Fin ct.H, |(if h < s.band i0 then (ct.q h M : ℝ) * (u h : ℝ) else 0)| ≤ X := by
      intro h
      split_ifs
      · rw [abs_mul, Nat.abs_cast]
        have hu' : (u h : ℝ) ≤ X ^ (0.001 : ℝ) := by
          have : (u h : ℝ) ≤ (ct.R h : ℝ) := by exact_mod_cast (hu h).le
          exact this.trans (hRle h)
        calc |(ct.q h M : ℝ)| * (u h : ℝ) ≤ (2 * X ^ (0.0515 : ℝ)) * X ^ (0.001 : ℝ) :=
              mul_le_mul (hqle h) hu' (Nat.cast_nonneg _) (by positivity)
          _ = 2 * X ^ (0.0525 : ℝ) := by rw [mul_assoc, ← Real.rpow_add hX0]; norm_num
          _ ≤ X := hpow2
      · simp; linarith
    have h2 : ∀ j : Fin N, |(if s.corner i0 j then (ct.q (s.band j) M : ℝ) * ((t j : ℝ) - t' j)
        else 0)| ≤ X := by
      intro j
      split_ifs
      · rw [abs_mul]
        have htt : |((t j : ℝ) - t' j)| ≤ X ^ (0.0005 : ℝ) := by
          have a1 : (t j : ℝ) < ct.G (s.band j) := by exact_mod_cast ht j
          have a2 : (t' j : ℝ) < ct.G (s.band j) := by exact_mod_cast ht' j
          have a3 := hGle (s.band j)
          have a4 : (0 : ℝ) ≤ t j := Nat.cast_nonneg _
          have a5 : (0 : ℝ) ≤ t' j := Nat.cast_nonneg _
          rw [abs_le]; constructor <;> linarith
        calc |(ct.q (s.band j) M : ℝ)| * |((t j : ℝ) - t' j)|
            ≤ (2 * X ^ (0.0515 : ℝ)) * X ^ (0.0005 : ℝ) :=
              mul_le_mul (hqle _) htt (abs_nonneg _) (by positivity)
          _ = 2 * X ^ (0.052 : ℝ) := by rw [mul_assoc, ← Real.rpow_add hX0]; norm_num
          _ ≤ 2 * X ^ (0.0525 : ℝ) :=
              mul_le_mul_of_nonneg_left (hrp _ _ (by norm_num)) (by norm_num)
          _ ≤ X := hpow2
      · simp; linarith
    rw [e]
    have s1 : |∑ h : Fin ct.H, (if h < s.band i0 then (ct.q h M : ℝ) * (u h : ℝ) else 0)| ≤
        Hmax * X := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum fun h _ => h1 h).trans ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have : (ct.H : ℝ) ≤ Hmax := by exact_mod_cast hHle
      nlinarith
    have s2 : |∑ j : Fin N, (if s.corner i0 j then (ct.q (s.band j) M : ℝ) * ((t j : ℝ) - t' j)
        else 0)| ≤ Nmax * X := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum fun j _ => h2 j).trans ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have : (N : ℝ) ≤ Nmax := by exact_mod_cast hN
      nlinarith
    have hx0 : |(x : ℝ)| ≤ 2 * X := by rw [Nat.abs_cast]; exact hx'
    calc |(x : ℝ) + ∑ h : Fin ct.H, (if h < s.band i0 then (ct.q h M : ℝ) * (u h : ℝ) else 0) +
          ∑ j, (if s.corner i0 j then (ct.q (s.band j) M : ℝ) * ((t j : ℝ) - t' j) else 0)|
        ≤ |(x : ℝ)| + |∑ h : Fin ct.H, (if h < s.band i0 then (ct.q h M : ℝ) * (u h : ℝ) else 0)|
          + |∑ j, (if s.corner i0 j then (ct.q (s.band j) M : ℝ) * ((t j : ℝ) - t' j) else 0)| :=
          (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ 2 * X + Hmax * X + Nmax * X := by linarith
      _ = Kc * X := by rw [hKc]; ring
  -- the word top
  obtain ⟨hs1, hs2, hs3, -⟩ := hs i0
  have hp1 : 2 * Aex ν ≤ s.hi i0 := by
    have h1 := H4.Int.claim_high_bands_deleted_bot_ge P pr ν (bands ν) (hbands ν hν1)
      (s.band i0) (s.band i0).2
    have h2 : (bands ν).bot (s.band i0) ≤ s.lo i0 := hs1
    omega
  have hbp : X ^ (1.8 : ℝ) / (b : ℝ) ^ 2 ≤ (b : ℝ) ^ (s.hi i0) := by
    rw [show X ^ (1.8 : ℝ) / (b : ℝ) ^ 2 = (b : ℝ) ^ (1.8 * (ν : ℝ) - 2) by
      rw [Real.rpow_sub hb0, hbX, Real.rpow_two], ← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le hb1.le ?_
    have hA : (0.9 : ℝ) * ν - 1 < Aex ν := Nat.sub_one_lt_floor _
    have : ((2 * Aex ν : ℕ) : ℝ) ≤ (s.hi i0 : ℝ) := by exact_mod_cast hp1
    push_cast at this ⊢
    linarith
  -- each term
  have hterm : ∀ a < ct.G (s.band i0), ∀ α ∈ ct.monos (s.band i0),
      |ct.fco (s.band i0) M (s.hi i0) c α| * a * (ct.dco (s.band i0) α)⁻¹ ≤
        C1 * X ^ (-0.743 : ℝ) := by
    intro a ha α hα
    have hQr1 : (1 : ℝ) ≤ X ^ (0.9 : ℝ) := Real.one_le_rpow hX1 (by norm_num)
    have hqQ : ∀ h : Fin ct.H, |(ct.q h M : ℝ)| ≤ X ^ (0.9 : ℝ) := fun h =>
      (hqle h).trans ((by
        calc 2 * X ^ (0.0515 : ℝ) ≤ 2 * X ^ (0.0525 : ℝ) :=
              mul_le_mul_of_nonneg_left (hrp _ _ (by norm_num)) (by norm_num)
          _ ≤ X ^ (0.8 : ℝ) * X ^ (0.0525 : ℝ) := mul_le_mul_of_nonneg_right hX08 (by positivity)
          _ = X ^ (0.8525 : ℝ) := by rw [← Real.rpow_add hX0]; norm_num
          _ ≤ X ^ (0.9 : ℝ) := hrp _ _ (by norm_num)))
    have hZ1 : (1 : ℝ) ≤ X ^ (0.001 : ℝ) := Real.one_le_rpow hX1 (by norm_num)
    have hb := eq9_term_bound ct hdct (s.band i0) M (s.hi i0) c a α hα (X ^ (0.9 : ℝ))
      (X ^ (0.001 : ℝ)) (show 0 < ct.b from by show 0 < b; omega) hQr1 hQle hqQ hZ1 (fun h : Fin ct.H => hRle h) (hRle ct.H)
    refine hb.trans ?_
    have ha' : (a : ℝ) ≤ X ^ (0.0005 : ℝ) := by
      have : (a : ℝ) ≤ ct.G (s.band i0) := by exact_mod_cast ha.le
      exact this.trans (hGle _)
    have hbpos : (0 : ℝ) < (b : ℝ) ^ (s.hi i0) := by positivity
    have hinner : K * (|(c : ℝ)| + 1 + X ^ (0.9 : ℝ)) ≤ K * ((Kc + 2) * X) := by
      have : X ^ (0.9 : ℝ) ≤ X := by
        calc X ^ (0.9 : ℝ) ≤ X ^ (1 : ℝ) := hrp _ _ (by norm_num)
          _ = X := Real.rpow_one X
      gcongr
      nlinarith
    have hdiv : 1 / (b : ℝ) ^ (s.hi i0) ≤ (b : ℝ) ^ 2 * X ^ (-1.8 : ℝ) := by
      rw [div_le_iff₀ hbpos, Real.rpow_neg hX0.le]
      have hX18 : 0 < X ^ (1.8 : ℝ) := by positivity
      calc (1 : ℝ) = (b : ℝ) ^ 2 * (X ^ (1.8 : ℝ))⁻¹ * (X ^ (1.8 : ℝ) / (b : ℝ) ^ 2) := by
            field_simp
        _ ≤ _ := by gcongr
    have hpw : X ^ (0.0515 : ℝ) * X ^ (1 : ℝ) * X ^ (-1.8 : ℝ) * X ^ (0.0005 : ℝ) *
        X ^ (0.004 : ℝ) * X ^ (0.001 : ℝ) = X ^ (-0.743 : ℝ) := by
      simp only [← Real.rpow_add hX0]; norm_num
    have hq0 : 0 ≤ |(ct.q (s.band i0) M : ℝ)| := abs_nonneg _
    calc |(ct.q (s.band i0) M : ℝ)| * (K * (|(c : ℝ)| + 1 + X ^ (0.9 : ℝ))) /
          (b : ℝ) ^ (s.hi i0) * a * ((b : ℝ) ^ (4 * ct.wd (s.band i0)) * X ^ (0.001 : ℝ))
        = |(ct.q (s.band i0) M : ℝ)| * (K * (|(c : ℝ)| + 1 + X ^ (0.9 : ℝ))) *
          (1 / (b : ℝ) ^ (s.hi i0)) * a * ((b : ℝ) ^ (4 * ct.wd (s.band i0)) * X ^ (0.001 : ℝ)) := by
          ring
      _ ≤ (2 * X ^ (0.0515 : ℝ)) * (K * ((Kc + 2) * X)) * ((b : ℝ) ^ 2 * X ^ (-1.8 : ℝ)) *
          X ^ (0.0005 : ℝ) * (X ^ (0.004 : ℝ) * X ^ (0.001 : ℝ)) := by
          gcongr
          · exact hqle _
          · exact hwle _
      _ = C1 * (X ^ (0.0515 : ℝ) * X ^ (1 : ℝ) * X ^ (-1.8 : ℝ) * X ^ (0.0005 : ℝ) *
          X ^ (0.004 : ℝ) * X ^ (0.001 : ℝ)) := by rw [hC1, Real.rpow_one]; ring
      _ = C1 * X ^ (-0.743 : ℝ) := by rw [hpw]
  -- number of monomials
  have hcard : ((ct.monos (s.band i0)).card : ℝ) ≤ 2 ^ (Hmax + 1) := by
    have h1 : (ct.monos (s.band i0)).card ≤ 2 ^ ct.H * 2 := by
      unfold Ctx.monos
      refine (Finset.card_filter_le _ _).trans ?_
      rw [Finset.card_product, Fintype.card_piFinset, Finset.card_range]
      have hdd : ct.d = 2 := hd
      rw [hdd]
      refine Nat.mul_le_mul_right _ ?_
      calc ∏ h : Fin ct.H, (if s.band i0 < h then Finset.range 2 else {0}).card
          ≤ ∏ _h : Fin ct.H, 2 := Finset.prod_le_prod' fun h _ => by split_ifs <;> simp
        _ = 2 ^ ct.H := by simp
    have h2 : 2 ^ ct.H * 2 ≤ 2 ^ (Hmax + 1) := by
      rw [pow_succ]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hHle)
    exact_mod_cast h1.trans h2
  -- conclusion
  set ε : ℝ := Cm * X ^ (-0.743 : ℝ) with hε
  have hε0 : 0 ≤ ε := by positivity
  have hε1 : ε ≤ 1 / 2 := by
    rw [hε, Real.rpow_neg hX0.le]
    have hp : 0 < X ^ (0.743 : ℝ) := by positivity
    rw [← div_eq_mul_inv, div_le_iff₀ hp]
    linarith
  have hdw : ∀ a < ct.G (s.band i0), 1 - ε ≤ ct.dwt (s.band i0) M (s.hi i0) c a := by
    intro a ha
    refine le_trans ?_ (eq9_dwt_ge ct (s.band i0) M (s.hi i0) c a)
    have hs := Finset.sum_le_sum fun α (hα : α ∈ ct.monos (s.band i0)) => hterm a ha α hα
    rw [Finset.sum_const, nsmul_eq_mul] at hs
    have h := mul_le_mul_of_nonneg_right hcard
      (mul_nonneg hC10 (Real.rpow_nonneg hX0.le (-0.743 : ℝ)))
    have hεe : ε = 2 ^ (Hmax + 1) * (C1 * X ^ (-0.743 : ℝ)) := by rw [hε, hCm]; ring
    linarith
  have htv := eq9_tv_unif ct (s.band i0) M (s.hi i0) c ε hε0 hε1 hdw
  show _ ≤ 2 * Cm * X ^ (-(0.743 : ℝ))
  have : 2 * ε = 2 * Cm * X ^ (-(0.743 : ℝ)) := by rw [hε]; norm_num; ring
  linarith


set_option maxHeartbeats 4000000 in
/-- the `m`-th harmonic of the mixed phase at a corner `ω ≠ 0` saves a fixed power of `X`
(PR l.50–72 at `d = 2`). -/
theorem eq9_mixed_harm (h5 : claimQ_eq5quad) (hst : claimQ_stability)
    (hms0 : claimQ_mass) (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : P.natDegree = 2)
    (hlead : 0 < P.leadingCoeff) :
    RegimeQ b P (fun pr => ForBands b P pr (fun cts => ∃ θ : ℝ, 0 < θ ∧ ∃ ℓ1 : ℝ, 0 < ℓ1 ∧
      ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ1 → ∀ Nmax : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
        ∀ N ≤ Nmax, ∀ s : Sched (cts ν).H N, (cts ν).SchedOK s →
        ∀ l n : ℤ, 1 ≤ |l| → |l| ≤ ((cts ν).L ℓ : ℤ) ^ 100 → 1 ≤ |n| →
        |n| ≤ ((cts ν).L ℓ : ℤ) ^ 100 → ∀ v ∈ C2.endpts (cts ν) ℓ, ∀ ω : Fin N → Bool,
        (ω ≠ fun _ => false) → ∀ m : ℤ, m ≠ 0 → (|m| : ℝ) ≤ ((cts ν).Y : ℝ) ^ (0.001 : ℝ) →
          eq9_hsum (cts ν) s l n v ω m ≤ C * (cts ν).Xr ^ (-θ))) := by
  obtain ⟨c1, hc1, H5⟩ := h5 b hb P hd hlead
  refine regimeQ_mono (regimeQ_and (eq9_basic2 b P)
    (regimeQ_and H5 (regimeQ_and (eq9_dlaw_unif b hb P hd hlead)
      (regimeQ_and (hms0 b hb P hd hlead) (claimQ_L_growth_holds b hb P hd))))) ?_
  rintro pr ⟨⟨hη, hη', hχ, hχ1⟩, h5r, hdu, hms, hLg⟩ ν1 bands hbands
  obtain ⟨C5, hC5, ν5, H5'⟩ := h5r ν1 bands hbands
  obtain ⟨θu, hθu, HU⟩ := hdu ν1 bands hbands
  obtain ⟨cm, hcm, Cm, hCm, νm, Hm⟩ := hms ν1 bands hbands
  obtain ⟨θY, hθY, νY, HY⟩ := hLg ν1 bands hbands 1 one_pos
  obtain ⟨n2, H2⟩ := eq9_tend b hb (θY / 2) (by positivity) 2
  set θg : ℝ := min (c1 / 2) (θY / 4) with hθg
  have hθg0 : 0 < θg := lt_min (by positivity) (by positivity)
  have hθg1 : θg ≤ c1 / 2 := min_le_left _ _
  have hθg2 : θg ≤ θY / 4 := min_le_right _ _
  refine ⟨min (min θg θu) (θY / 2), lt_min (lt_min hθg0 hθu) (by positivity), 1 / 100000,
    by norm_num, fun ℓ hℓ hℓ' Nmax => ?_⟩
  obtain ⟨Cu, hCu, νu, HU'⟩ := HU Nmax
  set Cg : ℝ := 3 / 2 * (1 + Cm) + C5 / 2 with hCg
  refine ⟨Cg + Cu * (1 + Cm) + 4 * (1 + Cm), by positivity,
    max (max (max ν5 νu) (max νm νY)) (max n2 (max ν1 1)),
    fun ν hν N hN s hs l n hl1 hl2 hn1 hn2 v hv ω hω m hm hmY => ?_⟩
  simp only [max_le_iff] at hν
  obtain ⟨⟨⟨h5ν, huν⟩, hmν, hYν⟩, h2ν, h1ν, hone⟩ := hν
  set ct : Ctx := ⟨b, P, pr, ν, bands ν⟩ with hct
  have hdct : ct.P.natDegree = 2 := hd
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  set X : ℝ := (b : ℝ) ^ ν with hXdef
  have hX1' : (1 : ℝ) < X := one_lt_pow₀ hb1 (by omega)
  have hX1 : (1 : ℝ) ≤ X := hX1'.le
  have hX0 : (0 : ℝ) < X := by linarith
  have hjw0 : ∀ (x : ℤ) M, 0 ≤ C2.jw ct x M := fun x M => C2.jw_nonneg ct x M
  have hrp : ∀ e1 e2 : ℝ, e1 ≤ e2 → X ^ e1 ≤ X ^ e2 := fun e1 e2 he =>
    Real.rpow_le_rpow_of_exponent_le hX1 he
  -- mass
  have hmr : ∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ C2.Mset ct, C2.jw ct x M ≤ 1 + Cm := by
    have hm1 := (Hm ν hmν).1
    have hXc : X ^ (-cm) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hX1 (by linarith)
    have := le_abs_self (∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ C2.Mset ct, C2.jw ct x M - 1)
    have : Cm * X ^ (-cm) ≤ Cm := mul_le_of_le_one_right hCm hXc
    have hm1' : |∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ C2.Mset ct, C2.jw ct x M - 1|
        ≤ Cm * X ^ (-cm) := hm1
    linarith
  have hmass : ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ C2.Mset ct, C2.jw ct x M ≤ 1 + Cm := by
    refine le_trans ?_ hmr
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun x _ _ =>
      Finset.sum_nonneg fun M _ => hjw0 _ _
    intro x hx
    simp only [Finset.mem_Ico, Finset.mem_range] at hx ⊢
    omega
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
  -- Y, G, R
  have hY : X ^ θY ≤ (ct.Y : ℝ) := by
    have h1 := HY ν hYν
    have h2 := eq9_L_le_Y ct hb
    have h3 : 1 < X ^ θY := Real.one_lt_rpow hX1' hθY
    by_contra hlt
    push_neg at hlt
    have : max 1 (ct.Y : ℝ) < X ^ θY := max_lt h3 hlt
    have : (ct.L 1 : ℝ) ≤ max 1 (ct.Y : ℝ) := h2
    linarith
  have hX2h : 2 ≤ X ^ (θY / 2) := H2 ν h2ν
  have hηle : ∀ h : ℕ, ct.η h ≤ 1 / 1000 := by
    intro h
    unfold Ctx.η
    have : ct.pr.χ ^ (2 * h) ≤ 1 := pow_le_one₀ hχ.le hχ1
    have h0 : (0 : ℝ) ≤ ct.pr.χ ^ (2 * h) := by positivity
    have : ct.pr.η1 ≤ 1 / 1000 := hη'
    have : 0 < ct.pr.η1 := hη
    nlinarith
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
  have hXη2 : ∀ hh : Fin ct.H, 2 ≤ X ^ (ct.η hh / 2) := fun hh =>
    hX2h.trans (hrp _ _ (by have := hθη hh; linarith))
  have hG1 : ∀ hh : Fin ct.H, 1 ≤ ct.G hh := by
    intro hh
    show 1 ≤ ⌊X ^ (ct.η hh / 2)⌋₊
    refine Nat.le_floor ?_
    push_cast
    linarith [hXη2 hh]
  have hGlow : ∀ hh : Fin ct.H, X ^ (θY / 2) / 2 ≤ (ct.G hh : ℝ) := by
    intro hh
    have h1 : X ^ (θY / 2) ≤ X ^ (ct.η hh / 2) := hrp _ _ (by have := hθη hh; linarith)
    have h2 : X ^ (ct.η hh / 2) - 1 < (ct.G hh : ℝ) := Nat.sub_one_lt_floor _
    have := hXη2 hh
    linarith
  have hGup : ∀ hh : Fin ct.H, (ct.G hh : ℝ) ≤ X ^ (1 / 2000 : ℝ) := by
    intro hh
    have h1 : (ct.G hh : ℝ) ≤ X ^ (ct.η hh / 2) := Nat.floor_le (Real.rpow_nonneg hX0.le _)
    exact h1.trans (hrp _ _ (by have := hηle hh; linarith))
  have h6 : ∀ hh : Fin ct.H, (ct.G hh : ℝ) / ct.R hh ≤ 2 * X ^ (-(θY / 2)) := by
    intro hh
    have hθη' := hθη hh
    set η := ct.η hh with hηdef
    have hXη : 2 ≤ X ^ η := (hXη2 hh).trans (hrp _ _ (by
      have : 0 ≤ η := by rw [hηdef]; unfold Ctx.η; positivity
      linarith))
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
    have hmono : X ^ (-(η / 2)) ≤ X ^ (-(θY / 2)) := hrp _ _ (by linarith)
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
  -- sizes of `m`, `l`
  have hYle : (ct.Y : ℝ) ≤ X ^ (1 / 1000 : ℝ) := by
    show ((⌊X ^ ct.η ct.H⌋₊ : ℕ) : ℝ) ≤ _
    exact (Nat.floor_le (by positivity)).trans (hrp _ _ (hηle _))
  have hmX : (|(m : ℝ)|) ≤ X ^ (1 / 1000000 : ℝ) := by
    refine hmY.trans ?_
    calc (ct.Y : ℝ) ^ (0.001 : ℝ) ≤ (X ^ (1 / 1000 : ℝ)) ^ (0.001 : ℝ) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) hYle (by norm_num)
      _ = X ^ (1 / 1000000 : ℝ) := by rw [← Real.rpow_mul hX0.le]; norm_num
  have hlX : |(l : ℝ)| ≤ X ^ (1 / 1000000 : ℝ) := by
    have h1 := eq9_L_le ct hb ℓ hℓ.le hη hχ hχ1
    have h2 : |(l : ℝ)| ≤ (ct.L ℓ : ℝ) ^ 100 := by
      have : ((|l| : ℤ) : ℝ) ≤ (((ct.L ℓ : ℤ) ^ 100 : ℤ) : ℝ) := by exact_mod_cast hl2
      push_cast at this; exact this
    have hη1 : pr.η1 ≤ 1 / 1000 := hη'
    have hη0 : 0 < pr.η1 := hη
    calc |(l : ℝ)| ≤ (ct.L ℓ : ℝ) ^ 100 := h2
      _ ≤ (X ^ (ℓ * pr.η1)) ^ 100 := pow_le_pow_left₀ (Nat.cast_nonneg _) h1 100
      _ = X ^ (100 * (ℓ * pr.η1)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hX0.le]; ring_nf
      _ ≤ X ^ (1 / 1000000 : ℝ) := hrp _ _ (by
          have : ℓ * pr.η1 ≤ 1 / 100000 * (1 / 1000) := mul_le_mul hℓ'.le hη1 hη0.le (by norm_num)
          linarith)
  -- the move
  set κ : ℝ := ((m * l : ℤ) : ℝ) / (ct.b : ℝ) ^ (C2.B ct) with hκ
  set φ : Fin N → ℕ → ℝ := fun i0 M =>
    -(κ * ((2 * P.leadingCoeff * ct.q (s.band i0) M : ℤ) : ℝ)) with hφ
  set Λ : Fin N → ℕ → ℕ → (Fin ct.H → ℕ) → ℝ := fun i0 x M u =>
    if x < 2 * ct.Xn ∧ M ∈ C2.Mset ct ∧ (∀ h, u h < ct.R h) then
      eq9_geo (ct.G (s.band i0)) (φ i0 M) + Cu * X ^ (-θu) else 1 with hΛdef
  have hΛ : ∀ (i0 : Fin N) (x M : ℕ) (u : Fin ct.H → ℕ) (t t' : Fin N → ℕ),
      (∀ i, t i < ct.G (s.band i)) → (∀ i, t' i < ct.G (s.band i)) →
      eq9_tsum ct (s.band i0) M (s.hi i0) (ct.cornerPos s x M u t t' i0)
        ((x : ℤ) + ∑ h : Fin ct.H, ct.q h M * (u h : ℤ)) κ ≤ Λ i0 x M u := by
    intro i0 x M u t t' ht ht'
    simp only [hΛdef]
    split_ifs with hc
    · obtain ⟨hx, hM, hu⟩ := hc
      refine (eq9_tsum_le_geo ct hdct _ _ _ _ _ _).trans (add_le_add le_rfl ?_)
      exact HU' ν huν N hN s hs i0 x hx M hM u hu t t' ht ht'
    · exact eq9_tsum_le_one _ _ _ _ _ _ _
  obtain ⟨i0, hmove⟩ := eq9_move ct hG1 hR1 s hs l n v ω hω m Λ hΛ
  set hh := s.band i0 with hhh
  -- the word top
  obtain ⟨hs1, hs2, hs3, -⟩ := hs i0
  have hp1 : 2 * ct.A ≤ s.hi i0 := by
    have h1 := H4.Int.claim_high_bands_deleted_bot_ge P pr ν (bands ν) (hbands ν h1ν) hh hh.2
    have h2 : (bands ν).bot hh ≤ s.lo i0 := hs1
    show 2 * Aex ν ≤ s.hi i0
    omega
  have hp2 : s.hi i0 ≤ 2 * ν + pr.CP := by
    have h1 := H4.Int.claim_high_bands_deleted_top_le P pr ν (bands ν) (hbands ν h1ν) hh hh.2
    rw [hd] at h1
    have h2 : s.hi i0 ≤ (bands ν).top hh := hs3
    omega
  -- the geometric means
  have hgeo : ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ C2.Mset ct, ∑ u ∈ ct.ubox,
      C2.jw ct x M * (∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹) * eq9_geo (ct.G hh) (φ i0 M)
      ≤ Cg * X ^ (-θg) := by
    have hB : ∀ t t' : ℕ, t < ct.G hh → t' < ct.G hh → t ≠ t' →
        ‖∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ C2.Mset ct,
          (C2.jw ct x M : ℂ) * Spec.e (φ i0 M * ((t : ℝ) - t'))‖ ≤ C5 * X ^ (-c1) := by
      intro t t' ht ht' htt
      set vv : ℤ := -(m * l) * ((t : ℤ) - t') with hvv
      have hl0 : l ≠ 0 := by rintro rfl; simp at hl1
      have htt' : ((t : ℤ) - t') ≠ 0 := by omega
      have hv0 : vv ≠ 0 := by
        rw [hvv]
        exact mul_ne_zero (neg_ne_zero.2 (mul_ne_zero hm hl0)) htt'
      have hvX : (|vv| : ℝ) ≤ ((b : ℝ) ^ ν) ^ (0.002 : ℝ) := by
        have e1 : ((|vv| : ℤ) : ℝ) = |(m : ℝ)| * |(l : ℝ)| * |((t : ℝ) - t')| := by
          rw [hvv]; push_cast; rw [abs_mul, abs_neg, abs_mul]
        have e2 : |((t : ℝ) - t')| ≤ X ^ (1 / 2000 : ℝ) := by
          have a1 : (t : ℝ) < ct.G hh := by exact_mod_cast ht
          have a2 : (t' : ℝ) < ct.G hh := by exact_mod_cast ht'
          have a3 : (0 : ℝ) ≤ t := Nat.cast_nonneg _
          have a4 : (0 : ℝ) ≤ t' := Nat.cast_nonneg _
          have a5 := hGup hh
          rw [abs_le]; constructor <;> linarith
        have e3 : X ^ (1 / 1000000 : ℝ) * X ^ (1 / 1000000 : ℝ) * X ^ (1 / 2000 : ℝ)
            ≤ X ^ (0.002 : ℝ) := by
          rw [← Real.rpow_add hX0, ← Real.rpow_add hX0]; exact hrp _ _ (by norm_num)
        have e4 : (|vv| : ℝ) = ((|vv| : ℤ) : ℝ) := by push_cast; rfl
        rw [e4, e1]
        refine le_trans ?_ e3
        gcongr
      have hq := H5' ν h5ν hh (s.hi i0) hp1 hp2 vv hv0 hvX (fun _ => 0)
        (fun α => by simp only [abs_zero, Int.cast_zero]; positivity) (fun _ => 0)
        (fun i => hR1 i)
      have key : ∀ M, φ i0 M * ((t : ℝ) - t') = (vv : ℝ) * 2 * (P.leadingCoeff : ℝ) *
          (ct.q hh M : ℝ) / (b : ℝ) ^ (C2.B ct) := by
        intro M
        simp only [hφ, hκ, hvv, hhh]
        push_cast
        ring
      simp_rw [key]
      simp only [Int.cast_zero, zero_mul, Finset.sum_const_zero, add_zero] at hq
      exact hq
    have hga := eq9_geo_avg ct hh (φ i0) (1 + Cm) (C5 * X ^ (-c1)) (X ^ (-θg)) (by positivity)
      (by positivity) (hG1 hh) hmr hB
    refine hga.trans ?_
    -- numerics
    set ai : ℝ := X ^ (-θg) with hai
    set a : ℝ := X ^ θg with ha
    have hai0 : 0 < ai := by positivity
    have ha0 : 0 < a := by positivity
    have haai : a * ai = 1 := by rw [ha, hai, ← Real.rpow_add hX0]; simp
    have hY2 : X ^ (-(θY / 2)) ≤ ai * ai := by
      rw [hai, ← Real.rpow_add hX0]; exact hrp _ _ (by linarith)
    have hc1' : X ^ (-c1) ≤ ai * ai := by
      rw [hai, ← Real.rpow_add hX0]; exact hrp _ _ (by linarith)
    have hGl := hGlow hh
    have hXY0 : 0 < X ^ (θY / 2) := by positivity
    have hGd : (1 + Cm) / (ct.G hh : ℝ) ≤ 2 * (1 + Cm) * X ^ (-(θY / 2)) := by
      have hZ2 : 0 < X ^ (θY / 2) / 2 := by positivity
      calc (1 + Cm) / (ct.G hh : ℝ) ≤ (1 + Cm) / (X ^ (θY / 2) / 2) :=
            div_le_div_of_nonneg_left (by positivity) hZ2 hGl
        _ = 2 * (1 + Cm) * X ^ (-(θY / 2)) := by rw [Real.rpow_neg hX0.le]; field_simp
    have hinv : 1 / (2 * ai) = a / 2 := by
      have : a = 1 / ai := by rw [eq_div_iff hai0.ne']; exact haai
      rw [this]; ring
    rw [hinv]
    have h1Cm : (0 : ℝ) ≤ 1 + Cm := by positivity
    calc ai / 2 * (1 + Cm) + a / 2 * ((1 + Cm) / (ct.G hh : ℝ) + C5 * X ^ (-c1))
        ≤ ai / 2 * (1 + Cm) + a / 2 * (2 * (1 + Cm) * (ai * ai) + C5 * (ai * ai)) := by
          gcongr
          exact hGd.trans (by gcongr)
      _ = ai / 2 * (1 + Cm) + (a * ai) * ((1 + Cm) * ai + C5 / 2 * ai) := by ring
      _ = Cg * ai := by rw [haai, hCg]; ring
  -- assembly
  have hΛsum : ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ C2.Mset ct, ∑ u ∈ ct.ubox,
      C2.jw ct x M * (∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹) * Λ i0 x M u ≤
      Cg * X ^ (-θg) + Cu * X ^ (-θu) * (1 + Cm) := by
    have e1 : ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ C2.Mset ct, ∑ u ∈ ct.ubox,
        C2.jw ct x M * (∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹) * Λ i0 x M u =
        ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ C2.Mset ct, ∑ u ∈ ct.ubox,
          (C2.jw ct x M * (∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹) * eq9_geo (ct.G hh) (φ i0 M) +
            Cu * X ^ (-θu) * (C2.jw ct x M * ∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹)) := by
      refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun M hM =>
        Finset.sum_congr rfl fun u hu => ?_
      have hx' : x < 2 * ct.Xn := (Finset.mem_Ico.1 hx).2
      have hu' : ∀ h, u h < ct.R h := fun h => by
        have := Fintype.mem_piFinset.1 hu h
        simpa using this
      simp only [hΛdef, if_pos (And.intro hx' (And.intro hM hu'))]
      ring
    rw [e1]
    simp only [Finset.sum_add_distrib]
    refine add_le_add hgeo ?_
    simp only [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine le_trans ?_ hmass
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun M _ => ?_
    calc C2.jw ct x M * _ ≤ C2.jw ct x M * 1 := mul_le_mul_of_nonneg_left hsumu (hjw0 _ _)
      _ = _ := mul_one _
  have herr : 2 * ((ct.G hh : ℝ) / ct.R hh) * ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn),
      ∑ M ∈ C2.Mset ct, C2.jw ct x M ≤ 4 * (1 + Cm) * X ^ (-(θY / 2)) := by
    have := h6 hh
    have hGR : 0 ≤ (ct.G hh : ℝ) / ct.R hh := by positivity
    have hM0 : 0 ≤ ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ C2.Mset ct, C2.jw ct x M :=
      Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun M _ => hjw0 _ _
    calc _ ≤ 2 * (2 * X ^ (-(θY / 2))) * (1 + Cm) := by gcongr
      _ = _ := by ring
  have hpow : ∀ e, min (min θg θu) (θY / 2) ≤ e → X ^ (-e) ≤ X ^ (-min (min θg θu) (θY / 2)) :=
    fun e he => hrp _ _ (by linarith)
  have a1 := mul_le_mul_of_nonneg_left (hpow θg (le_trans (min_le_left _ _) (min_le_left _ _)))
    (by positivity : (0 : ℝ) ≤ Cg)
  have a2 := mul_le_mul_of_nonneg_left (hpow θu (le_trans (min_le_left _ _) (min_le_right _ _)))
    (by positivity : (0 : ℝ) ≤ Cu * (1 + Cm))
  have a3 := mul_le_mul_of_nonneg_left (hpow (θY / 2) (min_le_right _ _))
    (by positivity : (0 : ℝ) ≤ 4 * (1 + Cm))
  change eq9_hsum ct s l n v ω m ≤ (Cg + Cu * (1 + Cm) + 4 * (1 + Cm)) *
    X ^ (-min (min θg θu) (θY / 2))
  refine le_trans hmove ?_
  have : Cu * X ^ (-θu) * (1 + Cm) = Cu * (1 + Cm) * X ^ (-θu) := by ring
  nlinarith

/-- the `d = 2` sampling law restricted to `x ∈ [X, 2X)` has mass at most the total `W/Z` mass. -/
theorem eq9_law_mass_ctx (ct : Ctx) {N : ℕ} (s : Sched ct.H N) (hs : ct.SchedOK s) :
    C2.lawMass ct s ≤ ∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ C2.Mset ct, C2.jw ct x M := by
  have h1 : C2.lawMass ct s = eq9_smass ct s (fun _ _ _ _ _ => False) := by
    unfold C2.lawMass eq9_smass; simp
  have h2 := eq9_drawfree ct s hs (fun _ _ _ => False)
  simp only [if_false] at h2
  rw [h1]
  refine h2.trans ?_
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
  have hstep : ∀ x M, ∑ u ∈ ct.ubox, C2.jw ct x M * ∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹
      ≤ C2.jw ct x M := by
    intro x M
    rw [← Finset.mul_sum]
    exact mul_le_of_le_one_right (C2.jw_nonneg ct _ _) hsumu
  calc ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ C2.Mset ct, ∑ u ∈ ct.ubox,
        C2.jw ct x M * ∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹
      ≤ ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ C2.Mset ct, C2.jw ct x M :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun M _ => hstep x M
    _ ≤ ∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ C2.Mset ct, C2.jw ct x M := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun x _ _ =>
          Finset.sum_nonneg fun M _ => C2.jw_nonneg ct _ _
        intro x hx
        simp only [Finset.mem_Ico] at hx
        simp only [Finset.mem_range]
        omega

theorem eq9_flat {β : Type*} [AddCommMonoid β] (ct : Ctx) {N : ℕ} (s : Sched ct.H N)
    (g : ℕ → ℕ → (Fin ct.H → ℕ) → (Fin N → ℕ) → (Fin N → ℕ) → β) :
    ∑ p ∈ Finset.Ico ct.Xn (2 * ct.Xn) ×ˢ ((C2.Mset ct) ×ˢ (ct.ubox ×ˢ (ct.tbox s ×ˢ ct.tbox s))),
      g p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 =
    ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ (C2.Mset ct), ∑ u ∈ ct.ubox, ∑ t ∈ ct.tbox s,
      ∑ t' ∈ ct.tbox s, g x M u t t' := by
  simp only [Finset.sum_product]

/-- INT §7 ¶4 + Erdős–Turán: the mixed test at `ω ≠ 0`, from the harmonic estimate
`eq9_mixed_harm` and the Fejér majorant `eq9_fejer` (harmonics up to `Y^{.001}`). -/
theorem eq9_mixed_path (h5 : claimQ_eq5quad) (hst : claimQ_stability) (hms0 : claimQ_mass) (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : P.natDegree = 2)
    (hlead : 0 < P.leadingCoeff) :
    RegimeQ b P (fun pr => ForBands b P pr (fun cts => eq9_Bnd cts eq9_F4)) := by
  refine regimeQ_mono (regimeQ_and (eq9_mixed_harm h5 hst hms0 b hb P hd hlead)
    (regimeQ_and (hms0 b hb P hd hlead) (claimQ_L_growth_holds b hb P hd))) ?_
  rintro pr ⟨hharm, hms, hLg⟩ ν1 bands hbands
  obtain ⟨θh, hθh, ℓ1, hℓ1, HH⟩ := hharm ν1 bands hbands
  obtain ⟨cm, hcm, Cm, hCm, νm, Hm⟩ := hms ν1 bands hbands
  obtain ⟨θY, hθY, νY, HY⟩ := hLg ν1 bands hbands 1 one_pos
  obtain ⟨n2, H2⟩ := eq9_tend b hb (0.249 * θY) (by positivity) 16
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
  · exact (eq9_smass_true ct s _ fun _ _ _ _ _ => Or.inl hω).trans hRHS0
  -- Y ≥ X^θY
  have hY : X ^ θY ≤ (ct.Y : ℝ) := by
    have h1 := HY ν hνY
    have h2 := eq9_L_le_Y ct hb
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
  have hδ : eq9_Yq ct ≤ 1 / (8 * ((Hn : ℝ) + 1)) := by
    have h16 : (16 : ℝ) ≤ (ct.Y : ℝ) ^ (0.249 : ℝ) := by
      have := H2 ν hn2'
      calc (16 : ℝ) ≤ X ^ (0.249 * θY) := this
        _ = (X ^ θY) ^ (0.249 : ℝ) := by rw [← Real.rpow_mul hX0.le]; ring_nf
        _ ≤ _ := Real.rpow_le_rpow (by positivity) hY (by norm_num)
    have hH1 : (Hn : ℝ) + 1 ≤ 2 * (ct.Y : ℝ) ^ (0.001 : ℝ) := by linarith
    have hsplit : (ct.Y : ℝ) ^ (0.25 : ℝ) = (ct.Y : ℝ) ^ (0.249 : ℝ) * (ct.Y : ℝ) ^ (0.001 : ℝ) := by
      rw [← Real.rpow_add hY0]; norm_num
    have hq : eq9_Yq ct = ((ct.Y : ℝ) ^ (0.25 : ℝ))⁻¹ := by
      unfold eq9_Yq; rw [Real.rpow_neg hY0.le]; norm_num
    rw [hq, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, one_mul, hsplit]
    have hp : 0 < (ct.Y : ℝ) ^ (0.001 : ℝ) := by positivity
    nlinarith
  -- reduction to an arc of the phase
  set θs : ℤ → ℕ → (Fin ct.H → ℕ) → (Fin N → ℕ) → (Fin N → ℕ) → ℝ :=
    fun x M u t t' => eq9_mphase ct s x M u t t' l n v ω with hθs
  have h1 := eq9_smass_anti ct s
    (fun x M u t t' => eq9_Yq ct ≤ dist1 (θs x M u t t'))
    (fun x M u t t' => (ω = fun _ => false) ∨ eq9_T3 ct s x M u t t' l n v ω)
    (fun x M u t t' h => Or.inr (Or.inr h))
  set PS := Finset.Ico ct.Xn (2 * ct.Xn) ×ˢ ((C2.Mset ct) ×ˢ (ct.ubox ×ˢ (ct.tbox s ×ˢ ct.tbox s)))
    with hPS
  set wp : ℕ × ℕ × (Fin ct.H → ℕ) × (Fin N → ℕ) × (Fin N → ℕ) → ℝ :=
    fun p => C2.lawW ct s p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 with hwp
  set θp : ℕ × ℕ × (Fin ct.H → ℕ) × (Fin N → ℕ) × (Fin N → ℕ) → ℝ :=
    fun p => θs (p.1 : ℤ) p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 with hθp
  have h2 : eq9_smass ct s (fun x M u t t' => eq9_Yq ct ≤ dist1 (θs x M u t t')) ≤
      ∑ p ∈ PS, (if eq9_Yq ct < dist1 (θp p) then 0 else wp p) := by
    rw [hPS, eq9_flat ct s (fun x M u t t' =>
      if eq9_Yq ct < dist1 (θs (x : ℤ) M u t t') then 0 else C2.lawW ct s x M u t t')]
    unfold eq9_smass
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun M _ => Finset.sum_le_sum fun u _ =>
      Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun t' _ => ?_
    have hw := C2.lawW_nonneg ct s (x : ℤ) M u t t'
    by_cases ha : eq9_Yq ct ≤ dist1 (θs (x : ℤ) M u t t')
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
    unfold eq9_hsum
    rw [hPS, eq9_flat ct s (fun x M u t t' =>
      ((C2.lawW ct s x M u t t' : ℝ) : ℂ) * DigitSums.ErdosTuran.e (m * θs (x : ℤ) M u t t'))]
    simp only [H4.pac_e_eq, hθs]
    rfl
  have hfej := eq9_fejer PS wp (fun p => C2.lawW_nonneg ct s _ _ _ _ _) θp Hn
    (eq9_Yq ct) hδ (C * X ^ (-θh)) (by positivity) hε
  -- total mass
  have hW : ∑ p ∈ PS, wp p ≤ 1 + Cm := by
    have e : ∑ p ∈ PS, wp p = C2.lawMass ct s := by
      rw [hPS, eq9_flat ct s (fun x M u t t' => C2.lawW ct s x M u t t')]; rfl
    rw [e]
    refine (eq9_law_mass_ctx ct s hs).trans ?_
    have hm1 := (Hm ν hνm).1
    have hXc : X ^ (-cm) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hX1 (by linarith)
    have := le_abs_self (∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ (C2.Mset ct), C2.jw ct x M - 1)
    have : Cm * X ^ (-cm) ≤ Cm := mul_le_of_le_one_right hCm hXc
    have hm1' : |∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ (C2.Mset ct), C2.jw ct x M - 1|
        ≤ Cm * X ^ (-cm) := hm1
    linarith
  have hHX : X ^ (0.001 * θY) ≤ (Hn : ℝ) + 1 := by
    calc X ^ (0.001 * θY) = (X ^ θY) ^ (0.001 : ℝ) := by rw [← Real.rpow_mul hX0.le]; ring_nf
      _ ≤ (ct.Y : ℝ) ^ (0.001 : ℝ) := Real.rpow_le_rpow (by positivity) hY (by norm_num)
      _ ≤ _ := hHlt.le
  have hW0 : 0 ≤ ∑ p ∈ PS, wp p := Finset.sum_nonneg fun p _ => C2.lawW_nonneg ct s _ _ _ _ _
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
  change eq9_F4 ct ℓ N s l n v ω ≤ (4 * (1 + Cm) + 4 * C) * X ^ (-min θh (0.001 * θY))
  refine le_trans h1 (le_trans h2 (le_trans hfej ?_))
  nlinarith

/-! ### The four per-test estimates -/

theorem eq9_single (hst : claimQ_stability) (hms0 : claimQ_mass) (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : P.natDegree = 2)
    (hlead : 0 < P.leadingCoeff) :
    RegimeQ b P (fun pr => ForBands b P pr (fun cts => eq9_Bnd cts eq9_F1)) := by
  refine regimeQ_mono (regimeQ_and (eq9_easy hst hms0 b hb P hd hlead)
    (eq9_single_path hst hms0 b hb P hd hlead)) ?_
  rintro pr ⟨h1, h2⟩ ν1 bands hbands
  set cts : ℕ → Ctx := fun ν => ⟨b, P, pr, ν, bands ν⟩
  have hX : ∀ ν, 1 ≤ (cts ν).Xr := fun ν =>
    one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ b))
  have hz := eq9_bnd_mono cts eq9_F1z _
    (fun ct ℓ N s l n v ω => (le_max_left _ _).trans (le_max_left _ _)) (h1 ν1 bands hbands)
  refine eq9_bnd_mono cts eq9_F1 _ ?_
    (eq9_bnd_max cts hX _ _ hz (h2 ν1 bands hbands))
  intro ct ℓ N s l n v ω
  by_cases hω : ω = fun _ => false
  · refine le_trans (le_of_eq ?_) (le_max_left _ _)
    unfold eq9_F1 eq9_F1z eq9_smass
    simp [hω]
  · refine le_trans (le_of_eq ?_) (le_max_right _ _)
    unfold eq9_F1 eq9_F1p eq9_smass
    simp [hω]

theorem eq9_dist (hst : claimQ_stability) (hms0 : claimQ_mass) (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : P.natDegree = 2)
    (hlead : 0 < P.leadingCoeff) :
    RegimeQ b P (fun pr => ForBands b P pr (fun cts => eq9_Bnd cts eq9_F2)) :=
  regimeQ_mono (eq9_easy hst hms0 b hb P hd hlead) fun _ h ν1 bands hbands =>
    eq9_bnd_mono _ eq9_F2 _
      (fun _ _ _ _ _ _ _ _ => (le_max_right _ _).trans (le_max_left _ _)) (h ν1 bands hbands)

theorem eq9_mixed_same (hst : claimQ_stability) (hms0 : claimQ_mass) (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : P.natDegree = 2)
    (hlead : 0 < P.leadingCoeff) :
    RegimeQ b P (fun pr => ForBands b P pr (fun cts => eq9_Bnd cts eq9_F3)) :=
  regimeQ_mono (eq9_easy hst hms0 b hb P hd hlead) fun _ h ν1 bands hbands =>
    eq9_bnd_mono _ eq9_F3 _ (fun _ _ _ _ _ _ _ _ => le_max_right _ _)
      (h ν1 bands hbands)

/-! ### The claim -/

theorem eq9_proof (h5 : claimQ_eq5quad) (hst : claimQ_stability) (hms0 : claimQ_mass) (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : P.natDegree = 2)
    (hlead : 0 < P.leadingCoeff) (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) :
    RegimeQ b P (fun pr => ForBands b P pr (fun cts => ∃ ℓ0 : ℝ, 0 < ℓ0 ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ0 →
      ∀ Nmax : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
        ∀ N ≤ Nmax, ∀ s : Sched (cts ν).H N, (cts ν).SchedOK s →
          C2.failMass (cts ν) s ℓ ≤ C * ((b : ℝ) ^ ν) ^ (-c))) := by
  refine regimeQ_mono (regimeQ_and (eq9_basic b P)
    (regimeQ_and (eq9_single hst hms0 b hb P hd hlead)
      (regimeQ_and (eq9_dist hst hms0 b hb P hd hlead)
        (regimeQ_and (eq9_mixed_same hst hms0 b hb P hd hlead)
          (eq9_mixed_path h5 hst hms0 b hb P hd hlead))))) ?_
  rintro pr ⟨⟨hη, hχ, hχ1⟩, h1, h2, h3, h4⟩ ν1 bands hbands
  set cts : ℕ → Ctx := fun ν => ⟨b, P, pr, ν, bands ν⟩ with hcts
  have hX : ∀ ν, 1 ≤ (cts ν).Xr := fun ν =>
    one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ b))
  have hall := eq9_bnd_max cts hX _ _
    (eq9_bnd_max cts hX _ _
      (eq9_bnd_max cts hX _ _ (h1 ν1 bands hbands) (h2 ν1 bands hbands))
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
  exact eq9_step (cts ν) hb hη hχ hχ1 θ ℓ hθ hℓ hℓθ C hC Nmax hN s
    (fun l n a1 a2 a3 a4 v hv ω => HC ν hν N hN s hs l n a1 a2 a3 a4 v hv ω)



/-- `claimQ_eq9` from the open skeleton claims (`claimQ_eq5quad` enters through
`eq9_mixed_harm`). -/
theorem claimQ_eq9_of (h5 : claimQ_eq5quad) (hst : claimQ_stability)
    (hms0 : claimQ_mass) : claimQ_eq9 :=
  fun b hb P hd hlead γ hγ => eq9_proof h5 hst hms0 b hb P hd hlead γ hγ


end

end H4.IntQ
