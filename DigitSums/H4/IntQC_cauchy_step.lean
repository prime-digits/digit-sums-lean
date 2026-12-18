import Mathlib
import DigitSums.H4.IntQuadSkeleton

/-!
# Q8010b node `claimQ_cauchy_step` (INT l.120, degree 2)

Adapted from `IntC_claim_cauchy_step.lean` nearly verbatim: the Taylor bound
`H4.Int.claim_cauchy_step_T`, the numerics `H4.Int.claim_cauchy_step_num`, the guarded-word core
`H4.Int.claim_cauchy_step_core` and the band-count bound `H4.Int.claim_cauchy_step_Hbound` are reused
by name; the per-scale step `cauchy_step_nu` is INT's with `C2.Mset`, `C2.W` (`μ = .05`).
Input: eq. (6) at `d = 2` on the support `W ≠ 0`, i.e. the skeleton claim `claimQ_eq6`.
-/

open Finset Polynomial
open scoped Classical

namespace H4.IntQ

open H4.Int (Prm Bands lam Aex Dl lmax HaightOK CPOK BandsOK Ctx Sched cubeCarry ForBands)

noncomputable section

theorem cauchy_step_nu (ct : Ctx) (hb : 2 ≤ ct.b) (hd1 : ct.P.natDegree ≠ 0)
    (c4 : ℝ) (hc4 : 0 < c4)
    (hBO : BandsOK ct.P ct.pr ct.ν ct.bd)
    (hΔ : 0 < ct.Δ) (hη0 : 0 < ct.pr.η1) (hη1 : ct.pr.η1 ≤ ct.Δ / 20)
    (hχ0 : 0 < ct.pr.χ) (hχ1 : ct.pr.χ ≤ 1)
    (hc4w : ∀ h : Fin ct.H, 2 * c4 ≤ ct.pr.χ * ct.η h)
    (hc4Δ : c4 ≤ 10 * ct.Δ)
    (hl1 : 4 * ((ct.d * ct.d ^ (ct.H + 1) : ℕ) : ℝ) ≤ ((ct.b : ℝ) ^ ct.ν) ^ c4)
    (hl2 : 4 ≤ ((ct.b : ℝ) ^ ct.ν) ^ ct.Δ)
    (hl3 : 2 ≤ ((ct.b : ℝ) ^ ct.ν) ^ (ct.Δ / 20))
    (E6 : ∀ x : ℤ, 0 ≤ x → x < 4 * (ct.Xn : ℤ) → ∀ M ∈ C2.Mset ct, C2.W ct 1 x M ≠ 0 →
      ∀ h : Fin ct.H, ∀ (u : Fin ct.H → ℤ) (y : ℤ),
        (∀ i, (|u i| : ℝ) ≤ ((ct.b : ℝ) ^ ct.ν) ^ (ct.Δ / 10)) →
        (|y| : ℝ) ≤ ((ct.b : ℝ) ^ ct.ν) ^ (ct.Δ / 10) →
        let z : ℤ := x + ∑ i : Fin ct.H, (if i = h then 0 else ct.q i M * u i)
          + (ct.Q : ℤ) * y
        H4.dist1 (((ct.P.eval (z + ct.q h M * u h) - ct.P.eval z
            - ct.q h M * u h * (derivative ct.P).eval z : ℤ) : ℝ) / (ct.b : ℝ) ^ (ct.bd.p h))
          ≤ ((ct.b : ℝ) ^ ct.ν) ^ (-(15 * ct.Δ))) :
    ∀ x : ℤ, 0 ≤ x → x < 4 * (ct.Xn : ℤ) → ∀ M ∈ C2.Mset ct, C2.W ct 1 x M ≠ 0 →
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
  have hTb := H4.Int.claim_cauchy_step_T ct hbpos hd1 hh M hi c ul hul y hy Δt hmon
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
  have hnum := H4.Int.claim_cauchy_step_num (ct.b : ℝ) (by exact_mod_cast hb) ct.ν lo hi (ct.bd.p hh)
    ((ct.d * ct.d ^ (ct.H + 1) : ℕ) : ℝ) (ct.pr.χ * ct.η hh) ct.Δ c4 (Nat.cast_nonneg _) hwpos hΔ hc4
    (by rw [← hwd]; exact hw2) hpR (hc4w hh) hc4Δ hl1 hl2
  rw [← hwd] at hnum
  -- apply core
  have hbpR : (0 : ℝ) < (ct.b : ℝ) ^ hi := by positivity
  have hbpR2 : (0 : ℝ) < (ct.b : ℝ) ^ (ct.bd.p hh) := by positivity
  have hTe : (Δt * ct.q hh M * (derivative ct.P).eval z0 : ℤ) = Δt * ct.q hh M *
      (derivative ct.P).eval (c + S2 + (ct.Q : ℤ) * y) := rfl
  refine H4.Int.claim_cauchy_step_core ct.b hb lo hi (ct.bd.p hh) hlohi hhp
    (ct.P.eval n) (ct.P.eval (n + ct.q hh M * Δt))
    (Δt * ct.q hh M * (derivative ct.P).eval z0)
    (ct.P.eval (z0 + ct.q hh M * uh) - ct.P.eval z0 - ct.q hh M * uh * (derivative ct.P).eval z0)
    (ct.P.eval (z0 + ct.q hh M * (uh + Δt)) - ct.P.eval z0
      - ct.q hh M * (uh + Δt) * (derivative ct.P).eval z0)
    (X ^ (-c4)) ((ct.b : ℝ) ^ hi * (((ct.d * ct.d ^ (ct.H + 1) : ℕ) : ℝ) *
      (2 * (ct.b : ℝ) ^ (-(4 * ct.wd hh))))) (X ^ (-(15 * ct.Δ))) (by positivity) ?_ ?_ ?_ ?_ hguard hnum
  · have : n + ct.q hh M * Δt = z0 + ct.q hh M * (uh + Δt) := by rw [hnz]; ring
    rw [this, hnz]; ring
  · obtain ⟨j, hj⟩ := H4.Int.claim_cauchy_step_dist1_exists _ _ hTb
    refine ⟨j, ?_⟩
    have : ((Δt * ct.q hh M * (derivative ct.P).eval z0 : ℤ) : ℝ) - j * (ct.b : ℝ) ^ hi =
        ((((Δt * ct.q hh M * (derivative ct.P).eval (c + S2 + (ct.Q : ℤ) * y) : ℤ) : ℝ) /
          (ct.b : ℝ) ^ hi) - j) * (ct.b : ℝ) ^ hi := by
      rw [hTe]; field_simp
    rw [this, abs_mul, abs_of_pos hbpR]
    have h := mul_le_mul_of_nonneg_right hj hbpR.le
    linarith
  · obtain ⟨j, hj⟩ := H4.Int.claim_cauchy_step_dist1_exists _ _ e1
    refine ⟨j, ?_⟩
    have : (((ct.P.eval (z0 + ct.q hh M * uh) - ct.P.eval z0
      - ct.q hh M * uh * (derivative ct.P).eval z0 : ℤ)) : ℝ) - j * (ct.b : ℝ) ^ (ct.bd.p hh) =
        (((ct.P.eval (z0 + ct.q hh M * uh) - ct.P.eval z0
      - ct.q hh M * uh * (derivative ct.P).eval z0 : ℤ) : ℝ) / (ct.b : ℝ) ^ (ct.bd.p hh) - j)
        * (ct.b : ℝ) ^ (ct.bd.p hh) := by field_simp
    rw [this, abs_mul, abs_of_pos hbpR2]
    exact mul_le_mul_of_nonneg_right hj hbpR2.le
  · obtain ⟨j, hj⟩ := H4.Int.claim_cauchy_step_dist1_exists _ _ e2
    refine ⟨j, ?_⟩
    have : (((ct.P.eval (z0 + ct.q hh M * (uh + Δt)) - ct.P.eval z0
      - ct.q hh M * (uh + Δt) * (derivative ct.P).eval z0 : ℤ)) : ℝ) - j * (ct.b : ℝ) ^ (ct.bd.p hh) =
        (((ct.P.eval (z0 + ct.q hh M * (uh + Δt)) - ct.P.eval z0
      - ct.q hh M * (uh + Δt) * (derivative ct.P).eval z0 : ℤ) : ℝ) / (ct.b : ℝ) ^ (ct.bd.p hh) - j)
        * (ct.b : ℝ) ^ (ct.bd.p hh) := by field_simp
    rw [this, abs_mul, abs_of_pos hbpR2]
    exact mul_le_mul_of_nonneg_right hj hbpR2.le

theorem claimQ_cauchy_step_of (h6q : claimQ_eq6) : claimQ_cauchy_step := by
  intro b hb P hd hlead
  intro m E hE a0 c0 l' ha1 ha2 hc0 hs CP hCP
  obtain ⟨k0, hk⟩ := h6q b hb P hd hlead m E hE a0 c0 l' ha1 ha2 hc0 hs CP hCP
  refine ⟨k0, fun k hk0 hl => ?_⟩
  obtain ⟨η0, hη0, H⟩ := hk k hk0 hl
  have hm : 1 ≤ m := hE.1
  have hlam : 0 < lam P.natDegree := by
    unfold lam
    have : (2 : ℝ) ≤ P.natDegree := by rw [hd]; norm_num
    positivity
  set Δ0 : ℝ := 2 * lam P.natDegree / (m : ℝ) ^ k with hΔ0
  have hΔ0pos : 0 < Δ0 := by
    have : (0 : ℝ) < m := by exact_mod_cast hm
    positivity
  refine ⟨min η0 (Δ0 / 20), lt_min hη0 (by positivity), fun η1 hη1pos hη1lt => ?_⟩
  obtain ⟨χ0, hχ0, G⟩ := H η1 hη1pos (lt_of_lt_of_le hη1lt (min_le_left _ _))
  have hη1Δ : η1 ≤ Δ0 / 20 := (hη1lt.trans_le (min_le_right _ _)).le
  refine ⟨min χ0 1, lt_min hχ0 one_pos, fun χ hχpos hχlt => ?_⟩
  have eq6 := G χ hχpos (lt_of_lt_of_le hχlt (min_le_left _ _))
  have hχ1 : χ ≤ 1 := (hχlt.trans_le (min_le_right _ _)).le
  set pr : Prm := ⟨m, E, a0, k, CP, η1, χ⟩ with hpr
  have hDl : Dl P.natDegree pr = Δ0 := rfl
  intro ν1 bands hB
  obtain ⟨ν6, h6⟩ := eq6 ν1 bands hB
  set C0 : ℕ := ⌈4 * ((P.natDegree : ℝ) + CP) / Δ0⌉₊ with hC0
  have hHb : ∀ ν, max ν1 1 ≤ ν → (bands ν).H ≤ C0 := by
    intro ν hν
    have := H4.Int.claim_cauchy_step_Hbound P pr ν (bands ν) (hB ν (le_trans (le_max_left _ _) hν))
      (le_trans (le_max_right _ _) hν) (by rw [hDl]; exact hΔ0pos)
    rw [hDl] at this
    have h2 : (4 * ((P.natDegree : ℝ) + CP) / Δ0) ≤ C0 := Nat.le_ceil _
    exact_mod_cast this.trans h2
  set c40 : ℝ := χ ^ (2 * C0 + 1) * η1 / 2 with hc40
  have hc40pos : 0 < c40 := by positivity
  refine ⟨c40, hc40pos, fun c4 hc4 hc4lt => ?_⟩
  set d : ℕ := P.natDegree with hdd
  obtain ⟨n1, hn1⟩ := H4.Int.claim_cauchy_step_large b hb c4 (4 * ((d * d ^ (C0 + 1) : ℕ) : ℝ)) hc4
  obtain ⟨n2, hn2⟩ := H4.Int.claim_cauchy_step_large b hb Δ0 4 hΔ0pos
  obtain ⟨n3, hn3⟩ := H4.Int.claim_cauchy_step_large b hb (Δ0 / 20) 2 (by positivity)
  refine ⟨max (max ν1 ν6) (max 1 (max n1 (max n2 n3))), fun ν hν => ?_⟩
  have hν1 : ν1 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hν
  have hν6 : ν6 ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hν
  have hν01 : 1 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν
  have hνn1 : n1 ≤ ν := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hν
  have hνn2 : n2 ≤ ν := le_trans (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_max_right _ _)) (le_max_right _ _)) hν
  have hνn3 : n3 ≤ ν := le_trans (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
    (le_max_right _ _)) (le_max_right _ _)) hν
  have hHν : (bands ν).H ≤ C0 := hHb ν (max_le hν1 hν01)
  have hd0 : 1 ≤ d := by omega
  have hKmono : (d * d ^ ((bands ν).H + 1) : ℕ) ≤ d * d ^ (C0 + 1) :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hd0 (by omega))
  have hKR : (((d * d ^ ((bands ν).H + 1) : ℕ)) : ℝ) ≤ ((d * d ^ (C0 + 1) : ℕ) : ℝ) := by
    exact_mod_cast hKmono
  have hc40le : c40 ≤ η1 / 2 := by
    have : χ ^ (2 * C0 + 1) ≤ 1 := pow_le_one₀ hχpos.le hχ1
    rw [hc40]; nlinarith
  refine cauchy_step_nu (⟨b, P, pr, ν, bands ν⟩ : Ctx) hb (by show P.natDegree ≠ 0; omega) c4 hc4 (hB ν hν1)
    ?_ hη1pos ?_ hχpos hχ1 ?_ ?_ ?_ ?_ ?_ (h6 ν hν6)
  · show 0 < Dl P.natDegree pr
    rw [hDl]; exact hΔ0pos
  · show η1 ≤ Dl P.natDegree pr / 20
    rw [hDl]; exact hη1Δ
  · intro h
    show 2 * c4 ≤ χ * (χ ^ (2 * (h : ℕ)) * η1)
    have hhC : (h : ℕ) ≤ C0 := le_trans (Nat.le_of_lt h.isLt) hHν
    have h1 : χ ^ (2 * C0 + 1) ≤ χ ^ (2 * (h : ℕ) + 1) :=
      pow_le_pow_of_le_one hχpos.le hχ1 (by omega)
    have : χ * (χ ^ (2 * (h : ℕ)) * η1) = χ ^ (2 * (h : ℕ) + 1) * η1 := by ring
    rw [this]
    have := mul_le_mul_of_nonneg_right h1 hη1pos.le
    rw [hc40] at hc4lt
    linarith
  · show c4 ≤ 10 * Dl P.natDegree pr
    rw [hDl]; linarith
  · show 4 * (((d * d ^ ((bands ν).H + 1) : ℕ) : ℝ)) ≤ ((b : ℝ) ^ ν) ^ c4
    have := hn1 ν hνn1
    linarith
  · show 4 ≤ ((b : ℝ) ^ ν) ^ (Dl P.natDegree pr)
    rw [hDl]; exact hn2 ν hνn2
  · show 2 ≤ ((b : ℝ) ^ ν) ^ (Dl P.natDegree pr / 20)
    rw [hDl]; exact hn3 ν hνn3

end

end H4.IntQ
