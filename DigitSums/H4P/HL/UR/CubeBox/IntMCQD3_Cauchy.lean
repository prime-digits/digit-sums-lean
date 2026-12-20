import DigitSums.H4P.HL.UR.CubeBox.IntMCQD3_Eq6
import DigitSums.H4P.HL.UR.CubeBox.IntMCCauchyC

/-!
# App. G, d = 2 (MCQD3): `CauchyStepMCQd` PROVED (INT (6) and the Cauchy step for every label)

The d = 2 analogue of `IntMC.cauchyStepMCP_holds`: the support predicate is that of the IntQ weight
`C2.W` of `P` (the d = 2 law `C2.jw` is the weight of `P` alone). This suffices at d = 2: for the
label polynomial `Q = P(m · + ρ ι)` the remainder in (6) is `a₂ (m w)²`, the remainder of `P` at the
increment `m w`, and `m < b` costs only a constant (`IntMCQD3_Eq6.eq6LabQd_holds`). The Cauchy step
itself is `IntMC.cauchy_step_gen` with the `M`-range folded into the support predicate
(`cauchy_step_genQ`, since the d = 2 `M`-range is `C2.Mset`, not `Ctx.Mset`), applied to the label
context `MC.labCtx` (same `b, pr, ν, bands`, same degree and `Δ`).

* `cauchy_step_genQ`; **`cauchyStepMCQd_holds : CauchyStepMCQd b d q`** (`d = 2`, PROVED, no
  input; `η` arbitrary).
-/

open Finset Polynomial

namespace H4P.HL.UR.DC.IntMCQD2

open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.MultiCorner H4P.HL.UR.DC.IntMC H4P.HL.UR.DC.IntMCQ
open H4 H4.Int H4.IntQ
open H4.IntU (withCP ForPU)
open H4.IntQU (RegimeQU)
open scoped Classical

set_option maxHeartbeats 4000000 in
/-- `IntMC.cauchy_step_gen` with the `M`-range folded into the support predicate `Good`. -/
theorem cauchy_step_genQ (ct : Ctx) (Good : ℤ → ℕ → Prop) (hb : 2 ≤ ct.b) (hd1 : ct.P.natDegree ≠ 0)
    (c4 : ℝ) (hc4 : 0 < c4)
    (hBO : BandsOK ct.P ct.pr ct.ν ct.bd)
    (hΔ : 0 < ct.Δ) (hη0 : 0 < ct.pr.η1) (hη1 : ct.pr.η1 ≤ ct.Δ / 20)
    (hχ0 : 0 < ct.pr.χ) (hχ1 : ct.pr.χ ≤ 1)
    (hc4w : ∀ h : Fin ct.H, 2 * c4 ≤ ct.pr.χ * ct.η h)
    (hc4Δ : c4 ≤ 10 * ct.Δ)
    (hl1 : 4 * ((ct.d * ct.d ^ (ct.H + 1) : ℕ) : ℝ) ≤ ((ct.b : ℝ) ^ ct.ν) ^ c4)
    (hl2 : 4 ≤ ((ct.b : ℝ) ^ ct.ν) ^ ct.Δ)
    (hl3 : 2 ≤ ((ct.b : ℝ) ^ ct.ν) ^ (ct.Δ / 20))
    (E6 : ∀ x : ℤ, 0 ≤ x → x < 4 * (ct.Xn : ℤ) → ∀ M : ℕ, Good x M →
      ∀ h : Fin ct.H, ∀ (u : Fin ct.H → ℤ) (y : ℤ),
        (∀ i, (|u i| : ℝ) ≤ ((ct.b : ℝ) ^ ct.ν) ^ (ct.Δ / 10)) →
        (|y| : ℝ) ≤ ((ct.b : ℝ) ^ ct.ν) ^ (ct.Δ / 10) →
        let z : ℤ := x + ∑ i : Fin ct.H, (if i = h then 0 else ct.q i M * u i)
          + (ct.Q : ℤ) * y
        H4.dist1 (((ct.P.eval (z + ct.q h M * u h) - ct.P.eval z
            - ct.q h M * u h * (derivative ct.P).eval z : ℤ) : ℝ) / (ct.b : ℝ) ^ (ct.bd.p h))
          ≤ ((ct.b : ℝ) ^ ct.ν) ^ (-(15 * ct.Δ))) :
    ∀ x : ℤ, 0 ≤ x → x < 4 * (ct.Xn : ℤ) → ∀ M : ℕ, Good x M →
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
  intro x hx0 hx1 M hW hh lo hi hlo hhi hw1 hw2 v hv uh huh ul hul y hy Δt hΔt c n hmon hguard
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
    have := E6 x hx0 hx1 M hW hh (Function.update u0 hh uh) (y : ℤ) (hub uh hw1b) hyb
    simp only [hzeq, Function.update_self] at this
    exact this
  have e2 : H4.dist1 (((ct.P.eval (z0 + ct.q hh M * (uh + Δt)) - ct.P.eval z0
      - ct.q hh M * (uh + Δt) * (derivative ct.P).eval z0 : ℤ) : ℝ) / (ct.b : ℝ) ^ (ct.bd.p hh))
      ≤ X ^ (-(15 * ct.Δ)) := by
    have := E6 x hx0 hx1 M hW hh (Function.update u0 hh (uh + Δt)) (y : ℤ) (hub (uh + Δt) (by push_cast; exact hw2b)) hyb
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


set_option maxHeartbeats 4000000 in
/-- **`CauchyStepMCQd` PROVED** (d = 2). -/
theorem cauchyStepMCQd_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : d = 2) (q : ℕ) :
    CauchyStepMCQd b d q := by
  intro m E hE a0 c0 l' ha1 ha2 hc0 hs
  obtain ⟨k0, hk⟩ := eq6LabQd_holds b hb d hd m E hE a0 c0 l' ha1 ha2 hc0 hs
  refine ⟨k0, fun k hk0 hl => ?_⟩
  obtain ⟨η0, hη0, H⟩ := hk k hk0 hl
  have hm : 1 ≤ m := hE.1
  have hlam : 0 < lam d := by
    unfold lam
    have : (2 : ℝ) ≤ d := by rw [hd]; norm_num
    positivity
  set Δ0 : ℝ := 2 * lam d / (m : ℝ) ^ k with hΔ0
  have hΔ0pos : 0 < Δ0 := by
    have : (0 : ℝ) < m := by exact_mod_cast hm
    positivity
  refine ⟨min η0 (Δ0 / 20), lt_min hη0 (by positivity), fun η1 hη1pos hη1lt => ?_⟩
  obtain ⟨χ0, hχ0, G⟩ := H η1 hη1pos (lt_of_lt_of_le hη1lt (min_le_left _ _))
  have hη1Δ : η1 ≤ Δ0 / 20 := (hη1lt.trans_le (min_le_right _ _)).le
  refine ⟨min χ0 1, lt_min hχ0 one_pos, fun χ hχpos hχlt => ?_⟩
  have eq6 := G χ hχpos (lt_of_lt_of_le hχlt (min_le_left _ _))
  have hχ1 : χ ≤ 1 := (hχlt.trans_le (min_le_right _ _)).le
  set C0 : ℕ := ⌈4 * ((d : ℝ) + 1) / Δ0⌉₊ with hC0
  set c40 : ℝ := χ ^ (2 * C0 + 1) * η1 / 2 with hc40
  have hc40pos : 0 < c40 := by positivity
  refine ⟨c40, hc40pos, fun c4 hc4 hc4lt => ?_⟩
  refine ⟨1, one_pos, ?_⟩
  intro P hPd hlead CP hCP ν1 bands hB _hCPM
  subst hPd
  obtain ⟨ν6, h6⟩ := eq6 P rfl hlead CP hCP ν1 bands hB
  dsimp (config := { zeta := false }) only [withCP] at hB h6 ⊢
  set pr : Prm := ⟨m, E, a0, k, CP, η1, χ⟩ with hpr
  have hDl : Dl P.natDegree pr = Δ0 := rfl
  have hHb0 : ∀ ν, ν1 ≤ ν → CP ≤ ν → 1 ≤ ν → (bands ν).H ≤ C0 := by
    intro ν hν hCPν hν1
    obtain ⟨hH1, hbot, htop, hcont, hlen⟩ := hB ν hν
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
    have hΔ : 0 < Dl P.natDegree pr := by rw [hDl]; exact hΔ0pos
    have key : ((bands ν).H : ℝ) * (Dl P.natDegree pr * ν) ≤ 4 * (((P.natDegree : ℝ) + 1) * ν) := by
      nlinarith
    have hle : ((bands ν).H : ℝ) ≤ 4 * ((P.natDegree : ℝ) + 1) / Dl P.natDegree pr := by
      rw [le_div_iff₀ hΔ]
      have hν0 : (0 : ℝ) < ν := by linarith
      nlinarith
    rw [hDl] at hle
    exact Nat.cast_le.1 (hle.trans (Nat.le_ceil _))
  have hHb : ∀ ν, max ν1 (max CP 1) ≤ ν → (bands ν).H ≤ C0 := fun ν hν =>
    hHb0 ν (le_trans (le_max_left _ _) hν) (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν)
      (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hν)
  set d : ℕ := P.natDegree with hdd
  obtain ⟨n1, hn1⟩ := claim_cauchy_step_large b hb c4 (4 * ((d * d ^ (C0 + 1) : ℕ) : ℝ)) hc4
  obtain ⟨n2, hn2⟩ := claim_cauchy_step_large b hb Δ0 4 hΔ0pos
  obtain ⟨n3, hn3⟩ := claim_cauchy_step_large b hb (Δ0 / 20) 2 (by positivity)
  refine ⟨max (max ν1 ν6) (max (max CP 1) (max n1 (max n2 n3))), fun ν hν mf ρ hF ι => ?_⟩
  have hν1 : ν1 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hν
  have hν6 : ν6 ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hν
  have hνCP1 : max CP 1 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν
  have hν01 : 1 ≤ ν := le_trans (le_max_right _ _) hνCP1
  have hνn1 : n1 ≤ ν := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hν
  have hνn2 : n2 ≤ ν := le_trans (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_max_right _ _)) (le_max_right _ _)) hν
  have hνn3 : n3 ≤ ν := le_trans (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
    (le_max_right _ _)) (le_max_right _ _)) hν
  have hHν : (bands ν).H ≤ C0 := hHb ν (max_le hν1 hνCP1)
  have hd0 : 1 ≤ d := by omega
  have hKmono : (d * d ^ ((bands ν).H + 1) : ℕ) ≤ d * d ^ (C0 + 1) :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hd0 (by omega))
  have hKR : (((d * d ^ ((bands ν).H + 1) : ℕ)) : ℝ) ≤ ((d * d ^ (C0 + 1) : ℕ) : ℝ) := by
    exact_mod_cast hKmono
  have hc40le : c40 ≤ η1 / 2 := by
    have : χ ^ (2 * C0 + 1) ≤ 1 := pow_le_one₀ hχpos.le hχ1
    rw [hc40]; nlinarith
  have hm1 : 1 ≤ mf := hF.1
  have hmb : mf < b := hF.2.1
  have hband := hB ν hν1
  set ct : Ctx := ⟨b, P, pr, ν, bands ν⟩ with hct
  have hN : (MC.labCtx ct mf ρ ι).P.natDegree = P.natDegree := MC.labD ct mf ρ hm1 ι
  have hLΔ : (MC.labCtx ct mf ρ ι).Δ = ct.Δ := MC.labΔ ct mf ρ hm1 ι
  have hLΔ0 : (MC.labCtx ct mf ρ ι).Δ = Δ0 := hLΔ.trans hDl
  have hBO : BandsOK (MC.labCtx ct mf ρ ι).P (MC.labCtx ct mf ρ ι).pr (MC.labCtx ct mf ρ ι).ν
      (MC.labCtx ct mf ρ ι).bd := by
    unfold BandsOK; rw [hN]; exact hband
  have G := cauchy_step_genQ (MC.labCtx ct mf ρ ι)
    (fun x M => M ∈ C2.Mset ct ∧ C2.W ct 1 x M ≠ 0) hb (by rw [hN]; omega) c4 hc4 hBO
    (by rw [hLΔ0]; exact hΔ0pos) hη1pos (by rw [hLΔ0]; exact hη1Δ) hχpos hχ1
    (by
      intro h
      show 2 * c4 ≤ χ * (χ ^ (2 * (h : ℕ)) * η1)
      have hhC : (h : ℕ) ≤ C0 := le_trans (Nat.le_of_lt h.isLt) hHν
      have h1 : χ ^ (2 * C0 + 1) ≤ χ ^ (2 * (h : ℕ) + 1) :=
        pow_le_pow_of_le_one hχpos.le hχ1 (by omega)
      have : χ * (χ ^ (2 * (h : ℕ)) * η1) = χ ^ (2 * (h : ℕ) + 1) * η1 := by ring
      rw [this]
      have := mul_le_mul_of_nonneg_right h1 hη1pos.le
      rw [hc40] at hc4lt
      linarith)
    (by rw [hLΔ0]; linarith)
    (by
      have hd' : (MC.labCtx ct mf ρ ι).d = d := hN
      rw [hd']
      show 4 * (((d * d ^ ((bands ν).H + 1) : ℕ) : ℝ)) ≤ ((b : ℝ) ^ ν) ^ c4
      have := hn1 ν hνn1
      linarith)
    (by rw [hLΔ0]; exact hn2 ν hνn2)
    (by rw [hLΔ0]; exact hn3 ν hνn3)
    (by
      intro x hx0 hx4 M hMW h u y hu hy
      rw [hLΔ] at hu hy ⊢
      exact h6 ν hν6 mf hm1 hmb (ρ ι) x hx0 hx4 M hMW.1 hMW.2 h u y hu hy)
  unfold MQC.CSAtQ
  intro x hx0 hx4 M hM hW hh lo hi hlo hhi hw1 hw2 v hv uh huh ul hul y hy0 Δt hΔt hmon hguard
  have hv' : ∀ i, (|v i| : ℝ) ≤ (((MC.labCtx ct mf ρ ι).b : ℝ) ^ (MC.labCtx ct mf ρ ι).ν) ^
      ((MC.labCtx ct mf ρ ι).Δ / 20) := by rw [hLΔ]; exact hv
  have huh' : (|uh| : ℝ) ≤ (((MC.labCtx ct mf ρ ι).b : ℝ) ^ (MC.labCtx ct mf ρ ι).ν) ^
      ((MC.labCtx ct mf ρ ι).Δ / 20) := by rw [hLΔ]; exact huh
  have := G x hx0 hx4 M ⟨hM, hW⟩ hh lo hi hlo hhi hw1 hw2 v hv' uh huh' ul hul y hy0 Δt hΔt hmon
    (by rw [MC.labEval]; exact hguard)
  simp only [MC.labEval] at this
  exact this

end H4P.HL.UR.DC.IntMCQD2

#print axioms H4P.HL.UR.DC.IntMCQD2.cauchy_step_genQ
#print axioms H4P.HL.UR.DC.IntMCQD2.cauchyStepMCQd_holds
