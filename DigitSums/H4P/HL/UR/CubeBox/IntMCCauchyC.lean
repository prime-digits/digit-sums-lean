import DigitSums.H4P.HL.UR.CubeBox.IntMCCauchyB

/-!
# INT (6) and the Cauchy step for every label on the `S⁺` support, one scale

* `cauchy_step_gen`: `H4.Int.claim_cauchy_step_nu` with the support condition `W ≠ 0` replaced
  by an arbitrary predicate `Good` (the proof uses `W ≠ 0` only to call (6)); verbatim otherwise.
* `MC.labD`, `MC.labΔ`, `MC.labMset`, `MC.labEval`, `MC.labDeriv`: the INT context `labCtx` of the
  label `P(m · + ρ ι)` has the same degree, `Δ`, `M`-range as `ct` (`1 ≤ m`).
* **`MC.eq6Lab`** (one scale): INT (6) for the context `labCtx ct m ρ ι`, on the support of the
  `S⁺` weight `W⁺` (the predicate `WP ct m ρ 1 x M ≠ 0`), from `MC.coreF` (G3-CORNERS §5).
-/

open Finset Polynomial

namespace H4P.HL.UR.DC.IntMC

open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.MultiCorner
open H4 H4.Int H4.IntU
open scoped Classical

set_option maxHeartbeats 4000000 in
/-- `claim_cauchy_step_nu` with the support predicate abstracted. -/
theorem cauchy_step_gen (ct : Ctx) (Good : ℤ → ℕ → Prop) (hb : 2 ≤ ct.b) (hd1 : ct.P.natDegree ≠ 0)
    (c4 : ℝ) (hc4 : 0 < c4)
    (hBO : BandsOK ct.P ct.pr ct.ν ct.bd)
    (hΔ : 0 < ct.Δ) (hη0 : 0 < ct.pr.η1) (hη1 : ct.pr.η1 ≤ ct.Δ / 20)
    (hχ0 : 0 < ct.pr.χ) (hχ1 : ct.pr.χ ≤ 1)
    (hc4w : ∀ h : Fin ct.H, 2 * c4 ≤ ct.pr.χ * ct.η h)
    (hc4Δ : c4 ≤ 10 * ct.Δ)
    (hl1 : 4 * ((ct.d * ct.d ^ (ct.H + 1) : ℕ) : ℝ) ≤ ((ct.b : ℝ) ^ ct.ν) ^ c4)
    (hl2 : 4 ≤ ((ct.b : ℝ) ^ ct.ν) ^ ct.Δ)
    (hl3 : 2 ≤ ((ct.b : ℝ) ^ ct.ν) ^ (ct.Δ / 20))
    (E6 : ∀ x : ℤ, 0 ≤ x → x < 4 * (ct.Xn : ℤ) → ∀ M ∈ ct.Mset, Good x M →
      ∀ h : Fin ct.H, ∀ (u : Fin ct.H → ℤ) (y : ℤ),
        (∀ i, (|u i| : ℝ) ≤ ((ct.b : ℝ) ^ ct.ν) ^ (ct.Δ / 10)) →
        (|y| : ℝ) ≤ ((ct.b : ℝ) ^ ct.ν) ^ (ct.Δ / 10) →
        let z : ℤ := x + ∑ i : Fin ct.H, (if i = h then 0 else ct.q i M * u i)
          + (ct.Q : ℤ) * y
        H4.dist1 (((ct.P.eval (z + ct.q h M * u h) - ct.P.eval z
            - ct.q h M * u h * (derivative ct.P).eval z : ℤ) : ℝ) / (ct.b : ℝ) ^ (ct.bd.p h))
          ≤ ((ct.b : ℝ) ^ ct.ν) ^ (-(15 * ct.Δ))) :
    ∀ x : ℤ, 0 ≤ x → x < 4 * (ct.Xn : ℤ) → ∀ M ∈ ct.Mset, Good x M →
      ∀ (hh : Fin ct.H) (lo hi : ℕ), ct.bd.bot hh ≤ lo → hi ≤ ct.bd.top hh →
        ct.wd hh ≤ (hi : ℝ) - lo → (hi : ℝ) - lo ≤ 3 * ct.wd hh →
      ∀ (v : Fin ct.H → ℤ), (∀ i, (|v i| : ℝ) ≤ ((ct.b : ℝ) ^ ct.ν) ^ (ct.Δ / 20)) →
      ∀ (uh : ℤ), (|uh| : ℝ) ≤ ((ct.b : ℝ) ^ ct.ν) ^ (ct.Δ / 20) →
      ∀ (ul : Fin ct.H → ℕ), (∀ i, ul i < ct.R i) → ∀ y < ct.Y,
      ∀ Δt : ℤ, |Δt| < ct.G hh →
        let c : ℤ := x + ∑ i : Fin ct.H, (if i < hh then ct.q i M * v i else 0)
        let n : ℤ := c + ct.q hh M * uh
          + ∑ i : Fin ct.H, (if hh < i then ct.q i M * (ul i : ℤ) else 0)
          + (ct.Q : ℤ) * y
        (∀ α ∈ ct.monos hh, H4.dist1 (ct.fco hh M hi c α * Δt) ≤ 2 * ct.dco hh α) →
        ((ct.b : ℝ) ^ ct.ν) ^ (-c4) < H4.dist1 (((ct.P.eval n : ℤ) : ℝ) / (ct.b : ℝ) ^ lo) →
        H4.word ct.b lo hi (ct.P.eval (n + ct.q hh M * Δt)) = H4.word ct.b lo hi (ct.P.eval n) := by
  intro x hx0 hx1 M hM hW hh lo hi hlo hhi hw1 hw2 v hv uh huh ul hul y hy Δt hΔt c n hmon hguard
  have hbpos : 0 < ct.b := by omega
  have hbR : (1 : ℝ) < ct.b := by exact_mod_cast hb
  set X : ℝ := (ct.b : ℝ) ^ ct.ν with hXdef
  have hX1 : 1 ≤ X := one_le_pow₀ hbR.le
  have hX0 : 0 < X := by linarith
  have hXr : ct.Xr = X := rfl
  -- radius bounds
  have hηle : ∀ h : ℕ, ct.η h ≤ ct.pr.η1 := by
    intro h
    unfold Ctx.η
    have : ct.pr.χ ^ (2 * h) ≤ 1 := pow_le_one₀ hχ0.le hχ1
    nlinarith
  have hηpos : ∀ h : ℕ, 0 < ct.η h := by
    intro h; unfold Ctx.η; positivity
  have hRle : ∀ h : ℕ, (ct.R h : ℝ) ≤ X ^ (ct.Δ / 20) := by
    intro h
    unfold Ctx.R
    calc ((⌊ct.Xr ^ ct.η h⌋₊ : ℕ) : ℝ) ≤ ct.Xr ^ ct.η h := Nat.floor_le (Real.rpow_nonneg hX0.le _)
      _ ≤ X ^ (ct.Δ / 20) := by
          rw [hXr]
          exact Real.rpow_le_rpow_of_exponent_le hX1 ((hηle h).trans hη1)
  have hGle : (ct.G hh : ℝ) ≤ X ^ (ct.Δ / 20) := by
    unfold Ctx.G
    calc ((⌊ct.Xr ^ (ct.η hh / 2)⌋₊ : ℕ) : ℝ) ≤ ct.Xr ^ (ct.η hh / 2) := Nat.floor_le (Real.rpow_nonneg hX0.le _)
      _ ≤ X ^ (ct.Δ / 20) := by
          rw [hXr]
          have := hηle hh
          have := hηpos hh
          exact Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have hXΔ : X ^ (ct.Δ / 20) ≤ X ^ (ct.Δ / 10) :=
    Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have hXΔ2 : X ^ (ct.Δ / 10) = X ^ (ct.Δ / 20) * X ^ (ct.Δ / 20) := by
    rw [← Real.rpow_add hX0]; congr 1; ring
  have hΔt' : (|(Δt : ℝ)|) ≤ X ^ (ct.Δ / 20) := by
    have : (|Δt| : ℤ) < (ct.G hh : ℤ) := hΔt
    have h2 : ((|Δt| : ℤ) : ℝ) < ((ct.G hh : ℤ) : ℝ) := by exact_mod_cast this
    push_cast at h2
    linarith
  -- the coordinate vectors
  set u0 : Fin ct.H → ℤ := fun i => if i < hh then v i else (ul i : ℤ) with hu0
  have hu0b : ∀ i, (|u0 i| : ℝ) ≤ X ^ (ct.Δ / 10) := by
    intro i
    simp only [hu0]
    split_ifs with h
    · exact (hv i).trans hXΔ
    · have : (ul i : ℝ) ≤ X ^ (ct.Δ / 20) := ((by exact_mod_cast (hul i).le : (ul i : ℝ) ≤ ct.R i)).trans (hRle i)
      push_cast
      rw [abs_of_nonneg (Nat.cast_nonneg _)]
      exact this.trans hXΔ
  have hub : ∀ w : ℤ, (|w| : ℝ) ≤ X ^ (ct.Δ / 10) →
      ∀ i, (|(Function.update u0 hh w) i| : ℝ) ≤ X ^ (ct.Δ / 10) := by
    intro w hw i
    by_cases hi' : i = hh
    · subst hi'; simpa using hw
    · rw [Function.update_of_ne hi']; exact hu0b i
  have hyb : (|(y : ℤ)| : ℝ) ≤ X ^ (ct.Δ / 10) := by
    have : (y : ℝ) ≤ X ^ (ct.Δ / 20) :=
      ((by exact_mod_cast hy.le : (y : ℝ) ≤ ct.Y)).trans (hRle ct.H)
    push_cast
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact this.trans hXΔ
  have hw1b : (|uh| : ℝ) ≤ X ^ (ct.Δ / 10) := huh.trans hXΔ
  have hw2b : (|uh + Δt| : ℝ) ≤ X ^ (ct.Δ / 10) := by
    push_cast
    calc |(uh : ℝ) + Δt| ≤ |(uh : ℝ)| + |(Δt : ℝ)| := abs_add_le _ _
      _ ≤ X ^ (ct.Δ / 20) + X ^ (ct.Δ / 20) := add_le_add huh hΔt'
      _ ≤ X ^ (ct.Δ / 20) * X ^ (ct.Δ / 20) := by nlinarith
      _ = X ^ (ct.Δ / 10) := hXΔ2.symm
  -- z0
  set S2 : ℤ := ∑ i : Fin ct.H, (if hh < i then ct.q i M * (ul i : ℤ) else 0) with hS2
  set z0 : ℤ := c + S2 + (ct.Q : ℤ) * y with hz0
  have hcdef : c = x + ∑ i : Fin ct.H, (if i < hh then ct.q i M * v i else 0) := rfl
  have hndef : n = c + ct.q hh M * uh + S2 + (ct.Q : ℤ) * y := rfl
  have hzeq : ∀ w : ℤ, x + ∑ i : Fin ct.H, (if i = hh then 0 else ct.q i M * (Function.update u0 hh w) i)
      + (ct.Q : ℤ) * y = z0 := by
    intro w
    have hterm : ∀ i : Fin ct.H, (if i = hh then 0 else ct.q i M * (Function.update u0 hh w) i)
        = (if i < hh then ct.q i M * v i else 0) + (if hh < i then ct.q i M * (ul i : ℤ) else 0) := by
      intro i
      by_cases hih : i = hh
      · subst hih; simp
      · rw [if_neg hih, Function.update_of_ne hih]
        rcases lt_or_gt_of_ne hih with hlt | hgt
        · simp [hu0, hlt, not_lt.mpr hlt.le]
        · simp [hu0, hgt, not_lt.mpr hgt.le]
    simp only [hterm, Finset.sum_add_distrib]
    rw [hz0, hcdef, hS2]
    ring
  have hnz : n = z0 + ct.q hh M * uh := by rw [hndef, hz0]; ring
  -- eq (6) twice
  have e1 : H4.dist1 (((ct.P.eval (z0 + ct.q hh M * uh) - ct.P.eval z0
      - ct.q hh M * uh * (derivative ct.P).eval z0 : ℤ) : ℝ) / (ct.b : ℝ) ^ (ct.bd.p hh))
      ≤ X ^ (-(15 * ct.Δ)) := by
    have := E6 x hx0 hx1 M hM hW hh (Function.update u0 hh uh) (y : ℤ) (hub uh hw1b) hyb
    simp only [hzeq, Function.update_self] at this
    exact this
  have e2 : H4.dist1 (((ct.P.eval (z0 + ct.q hh M * (uh + Δt)) - ct.P.eval z0
      - ct.q hh M * (uh + Δt) * (derivative ct.P).eval z0 : ℤ) : ℝ) / (ct.b : ℝ) ^ (ct.bd.p hh))
      ≤ X ^ (-(15 * ct.Δ)) := by
    have := E6 x hx0 hx1 M hM hW hh (Function.update u0 hh (uh + Δt)) (y : ℤ) (hub (uh + Δt) (by push_cast; exact hw2b)) hyb
    simp only [hzeq, Function.update_self] at this
    exact this
  -- the linear term
  have hTb := claim_cauchy_step_T ct hbpos hd1 hh M hi c ul hul y hy Δt hmon
  -- bands
  obtain ⟨hH1, hb0', htop, hcont, hall⟩ := hBO
  obtain ⟨hlen1, hlen2, htp, hpb, -⟩ := hall hh.val hh.isLt
  have hΔd : Dl ct.P.natDegree ct.pr = ct.Δ := rfl
  rw [hΔd] at hpb
  have hwpos : 0 < ct.pr.χ * ct.η hh := mul_pos hχ0 (hηpos hh)
  have hwd : ct.wd hh = (ct.pr.χ * ct.η hh) * ct.ν := rfl
  have hlohi : lo ≤ hi := by
    have h0 : (0 : ℝ) ≤ ct.wd hh := by rw [hwd]; positivity
    have : (lo : ℝ) ≤ hi := by linarith
    exact_mod_cast this
  have hhp : hi ≤ ct.bd.p hh := hhi.trans htp
  have hpR : ((ct.bd.p hh : ℕ) : ℝ) ≤ lo + 4 * ct.Δ * ct.ν := by
    have : (ct.bd.bot hh : ℝ) ≤ lo := by exact_mod_cast hlo
    linarith
  have hnum := claim_cauchy_step_num (ct.b : ℝ) (by exact_mod_cast hb) ct.ν lo hi (ct.bd.p hh)
    ((ct.d * ct.d ^ (ct.H + 1) : ℕ) : ℝ) (ct.pr.χ * ct.η hh) ct.Δ c4 (Nat.cast_nonneg _) hwpos hΔ hc4
    (by rw [← hwd]; exact hw2) hpR (hc4w hh) hc4Δ hl1 hl2
  rw [← hwd] at hnum
  -- apply core
  have hbpR : (0 : ℝ) < (ct.b : ℝ) ^ hi := by positivity
  have hbpR2 : (0 : ℝ) < (ct.b : ℝ) ^ (ct.bd.p hh) := by positivity
  have hTe : (Δt * ct.q hh M * (derivative ct.P).eval z0 : ℤ) = Δt * ct.q hh M *
      (derivative ct.P).eval (c + S2 + (ct.Q : ℤ) * y) := rfl
  refine claim_cauchy_step_core ct.b hb lo hi (ct.bd.p hh) hlohi hhp
    (ct.P.eval n) (ct.P.eval (n + ct.q hh M * Δt))
    (Δt * ct.q hh M * (derivative ct.P).eval z0)
    (ct.P.eval (z0 + ct.q hh M * uh) - ct.P.eval z0 - ct.q hh M * uh * (derivative ct.P).eval z0)
    (ct.P.eval (z0 + ct.q hh M * (uh + Δt)) - ct.P.eval z0
      - ct.q hh M * (uh + Δt) * (derivative ct.P).eval z0)
    (X ^ (-c4)) ((ct.b : ℝ) ^ hi * (((ct.d * ct.d ^ (ct.H + 1) : ℕ) : ℝ) *
      (2 * (ct.b : ℝ) ^ (-(4 * ct.wd hh))))) (X ^ (-(15 * ct.Δ))) (by positivity) ?_ ?_ ?_ ?_ hguard hnum
  · have : n + ct.q hh M * Δt = z0 + ct.q hh M * (uh + Δt) := by rw [hnz]; ring
    rw [this, hnz]; ring
  · obtain ⟨j, hj⟩ := claim_cauchy_step_dist1_exists _ _ hTb
    refine ⟨j, ?_⟩
    have : ((Δt * ct.q hh M * (derivative ct.P).eval z0 : ℤ) : ℝ) - j * (ct.b : ℝ) ^ hi =
        ((((Δt * ct.q hh M * (derivative ct.P).eval (c + S2 + (ct.Q : ℤ) * y) : ℤ) : ℝ) /
          (ct.b : ℝ) ^ hi) - j) * (ct.b : ℝ) ^ hi := by
      rw [hTe]; field_simp
    rw [this, abs_mul, abs_of_pos hbpR]
    have h := mul_le_mul_of_nonneg_right hj hbpR.le
    linarith
  · obtain ⟨j, hj⟩ := claim_cauchy_step_dist1_exists _ _ e1
    refine ⟨j, ?_⟩
    have : (((ct.P.eval (z0 + ct.q hh M * uh) - ct.P.eval z0
      - ct.q hh M * uh * (derivative ct.P).eval z0 : ℤ)) : ℝ) - j * (ct.b : ℝ) ^ (ct.bd.p hh) =
        (((ct.P.eval (z0 + ct.q hh M * uh) - ct.P.eval z0
      - ct.q hh M * uh * (derivative ct.P).eval z0 : ℤ) : ℝ) / (ct.b : ℝ) ^ (ct.bd.p hh) - j)
        * (ct.b : ℝ) ^ (ct.bd.p hh) := by field_simp
    rw [this, abs_mul, abs_of_pos hbpR2]
    exact mul_le_mul_of_nonneg_right hj hbpR2.le
  · obtain ⟨j, hj⟩ := claim_cauchy_step_dist1_exists _ _ e2
    refine ⟨j, ?_⟩
    have : (((ct.P.eval (z0 + ct.q hh M * (uh + Δt)) - ct.P.eval z0
      - ct.q hh M * (uh + Δt) * (derivative ct.P).eval z0 : ℤ)) : ℝ) - j * (ct.b : ℝ) ^ (ct.bd.p hh) =
        (((ct.P.eval (z0 + ct.q hh M * (uh + Δt)) - ct.P.eval z0
      - ct.q hh M * (uh + Δt) * (derivative ct.P).eval z0 : ℤ) : ℝ) / (ct.b : ℝ) ^ (ct.bd.p hh) - j)
        * (ct.b : ℝ) ^ (ct.bd.p hh) := by field_simp
    rw [this, abs_mul, abs_of_pos hbpR2]
    exact mul_le_mul_of_nonneg_right hj hbpR2.le

namespace MC

variable (ct : Ctx) {q : ℕ} (m : ℕ) (ρ : (Fin q → Bool) → ℤ)

theorem labD (hm : 1 ≤ m) (ι : Fin q → Bool) : (labCtx ct m ρ ι).d = ct.d := by
  show (ct.P.comp (Polynomial.C (m : ℤ) * Polynomial.X + Polynomial.C (ρ ι))).natDegree
    = ct.P.natDegree
  exact (labPoly_facts ct.P m (ρ ι) hm).1

theorem labΔ (hm : 1 ≤ m) (ι : Fin q → Bool) : (labCtx ct m ρ ι).Δ = ct.Δ := by
  show Dl (labCtx ct m ρ ι).d ct.pr = Dl ct.d ct.pr
  rw [labD ct m ρ hm]

theorem labMset (hm : 1 ≤ m) (ι : Fin q → Bool) : (labCtx ct m ρ ι).Mset = ct.Mset := by
  show Finset.Icc ⌈ct.Xr ^ mu (labCtx ct m ρ ι).d⌉₊ ⌊2 * ct.Xr ^ mu (labCtx ct m ρ ι).d⌋₊ = _
  rw [labD ct m ρ hm]
  rfl

theorem labEval (ι : Fin q → Bool) (n : ℤ) :
    (labCtx ct m ρ ι).P.eval n = ct.P.eval ((m : ℤ) * n + ρ ι) := by
  show (ct.P.comp (Polynomial.C (m : ℤ) * Polynomial.X + Polynomial.C (ρ ι))).eval n = _
  simp [eval_comp]

theorem labDeriv (ι : Fin q → Bool) (n : ℤ) :
    (derivative (labCtx ct m ρ ι).P).eval n =
      (m : ℤ) * (derivative ct.P).eval ((m : ℤ) * n + ρ ι) := by
  show (derivative (ct.P.comp (Polynomial.C (m : ℤ) * Polynomial.X + Polynomial.C (ρ ι)))).eval n
    = _
  rw [derivative_comp]
  simp [eval_comp]

set_option maxHeartbeats 4000000 in
/-- **INT (6) for every label on the `S⁺` support, one scale** (G3-CORNERS §5). -/
theorem eq6Lab (c0 : ℝ) (l' : ℕ) (hy : claim_eq6_Hyps ct c0 l')
    (hSP : SepOKPlus ct.d ct.pr.m ct.pr.E ct.pr.a0 c0 l')
    (hm1 : 1 ≤ m) (hmb : m ≤ ct.b) (hρ0 : |(ρ (lab0 q) : ℝ)| ≤ ct.Xr)
    (ι : Fin q → Bool) (hδ : |((ρ ι - ρ (lab0 q) : ℤ) : ℝ)| ≤ ct.Xr ^ (ct.Δ / 10))
    (Hmax : ℕ) (hH : ct.H ≤ Hmax)
    (hfin : (ct.d : ℝ) * ((ct.d : ℝ) * (((Hmax : ℝ) + 2) ^ ct.d * BF ct c0))
      ≤ ct.Xr ^ (-(15 * ct.Δ))) :
    ∀ x : ℤ, 0 ≤ x → x < 4 * ((labCtx ct m ρ ι).Xn : ℤ) → ∀ M ∈ (labCtx ct m ρ ι).Mset,
      WP ct m ρ 1 x M ≠ 0 →
      ∀ h : Fin (labCtx ct m ρ ι).H, ∀ (u : Fin (labCtx ct m ρ ι).H → ℤ) (y : ℤ),
        (∀ i, (|u i| : ℝ) ≤ (((labCtx ct m ρ ι).b : ℝ) ^ (labCtx ct m ρ ι).ν) ^
          ((labCtx ct m ρ ι).Δ / 10)) →
        (|y| : ℝ) ≤ (((labCtx ct m ρ ι).b : ℝ) ^ (labCtx ct m ρ ι).ν) ^
          ((labCtx ct m ρ ι).Δ / 10) →
        let z : ℤ := x + ∑ i : Fin (labCtx ct m ρ ι).H,
          (if i = h then 0 else (labCtx ct m ρ ι).q i M * u i)
          + ((labCtx ct m ρ ι).Q : ℤ) * y
        H4.dist1 ((((labCtx ct m ρ ι).P.eval (z + (labCtx ct m ρ ι).q h M * u h)
            - (labCtx ct m ρ ι).P.eval z
            - (labCtx ct m ρ ι).q h M * u h * (derivative (labCtx ct m ρ ι).P).eval z : ℤ) : ℝ)
              / ((labCtx ct m ρ ι).b : ℝ) ^ ((labCtx ct m ρ ι).bd.p h))
          ≤ (((labCtx ct m ρ ι).b : ℝ) ^ (labCtx ct m ρ ι).ν) ^ (-(15 * (labCtx ct m ρ ι).Δ)) := by
  rw [labΔ ct m ρ hm1, labMset ct m ρ hm1]
  intro x hx0 hx4 M hM hWP h u y hu hy' z
  have hW : ∀ τ ∈ activeP ct, H4.dist1 (phiP ct m ρ τ x M) < sigP ct τ := by
    intro τ hτ
    have h1 := Finset.prod_ne_zero_iff.1 hWP τ hτ
    have hpos : 0 < sigP ct τ := by
      unfold sigP
      apply Real.rpow_pos_of_pos
      have : (1 : ℝ) ≤ (ct.b : ℝ) ^ ct.ν :=
        one_le_pow₀ (by exact_mod_cast (by have := hy.hb; omega : 1 ≤ ct.b))
      unfold Ctx.Xr; linarith
    rw [one_mul] at h1
    exact claim_eq6_ptent _ _ hpos h1
  have hde : ct.d = (ct.d - 2) + 2 := by have := hy.hd3; omega
  set S : ℤ := (∑ i : Fin ct.H, (if i = h then 0 else ct.q i M * u i)) + (ct.Q : ℤ) * y with hS
  set w : ℤ := ct.q h M * u h with hw
  have core := coreF ct m ρ c0 l' hy hSP hm1 hmb hρ0 Hmax hH (ct.d - 2) hde x hx0 hx4 M hM hW
    h u y hu hy' (ρ ι - ρ (lab0 q)) hδ S w (by rw [hS]; congr 1; exact Finset.sum_congr rfl fun i _ => by congr) hw
  have hz : z = x + S := by
    simp only [z, hS]
    rw [add_assoc, add_right_inj]
    congr 1
    exact Finset.sum_congr rfl fun i _ => if_congr Iff.rfl rfl rfl
  have hnum : (labCtx ct m ρ ι).P.eval (z + (labCtx ct m ρ ι).q h M * u h)
      - (labCtx ct m ρ ι).P.eval z
      - (labCtx ct m ρ ι).q h M * u h * (derivative (labCtx ct m ρ ι).P).eval z =
      ct.P.eval ((m : ℤ) * x + ρ (lab0 q) + (ρ ι - ρ (lab0 q) + (m : ℤ) * S) + (m : ℤ) * w)
        - ct.P.eval ((m : ℤ) * x + ρ (lab0 q) + (ρ ι - ρ (lab0 q) + (m : ℤ) * S))
        - (m : ℤ) * w * (derivative ct.P).eval
            ((m : ℤ) * x + ρ (lab0 q) + (ρ ι - ρ (lab0 q) + (m : ℤ) * S)) := by
    rw [labEval, labEval, labDeriv, hz]
    have hq : (labCtx ct m ρ ι).q h M * u h = w := rfl
    rw [hq]
    have e1 : (m : ℤ) * (x + S + w) + ρ ι =
        (m : ℤ) * x + ρ (lab0 q) + (ρ ι - ρ (lab0 q) + (m : ℤ) * S) + (m : ℤ) * w := by ring
    have e2 : (m : ℤ) * (x + S) + ρ ι =
        (m : ℤ) * x + ρ (lab0 q) + (ρ ι - ρ (lab0 q) + (m : ℤ) * S) := by ring
    rw [e1, e2]; ring
  rw [hnum]
  exact core.trans hfin

end MC

end H4P.HL.UR.DC.IntMC

#print axioms H4P.HL.UR.DC.IntMC.cauchy_step_gen
#print axioms H4P.HL.UR.DC.IntMC.MC.labMset
#print axioms H4P.HL.UR.DC.IntMC.MC.labDeriv
#print axioms H4P.HL.UR.DC.IntMC.MC.eq6Lab
