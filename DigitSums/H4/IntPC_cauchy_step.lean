import Mathlib
import DigitSums.H4.IntPairSkeleton

/-!
# Q8010b node `claimP_cauchy_step` (PR l.48, INT l.120; pair, `d ≥ 3`)

Adapted from `IntC_claim_cauchy_step.lean`: the Taylor bound `H4.Int.claim_cauchy_step_T`, the
numerics `H4.Int.claim_cauchy_step_num`, the guarded-word core `H4.Int.claim_cauchy_step_core` and
`H4.Int.claim_cauchy_step_large` are called by name. The per-scale step is INT's
`claim_cauchy_step_nu`, restated for one fixed `(x, M)` with `Δ` a parameter and only the band facts
it uses (`top ≤ p ≤ bot + 4Δν`), and applied to the label context `(pcs ν K).lab (k_i)` (polynomial
`P(k_i x)`, same bands and choices; `natDegree (P(k_i x)) = d` as `k_i ≥ K ≥ 1`).
Input: the pair eq. (6) on the support `W ≠ 0` (`claimP_eq6`). The band count is bounded as in
`claim_L_growth_P` (pair upper edge, `t ≤ 2`).
-/

open Finset Polynomial
open scoped Classical
set_option linter.unusedVariables false

namespace H4.IntP

open H4.Int

noncomputable section

theorem claimP_cauchy_step_nu (ct : Ctx) (Δ : ℝ) (hb : 2 ≤ ct.b) (hd1 : ct.P.natDegree ≠ 0)
    (c4 : ℝ) (hc4 : 0 < c4)
    (hBP : ∀ h : Fin ct.H, ct.bd.top h ≤ ct.bd.p h ∧
      (ct.bd.p h : ℝ) ≤ ct.bd.bot h + 4 * Δ * ct.ν)
    (hΔ : 0 < Δ) (hη0 : 0 < ct.pr.η1) (hη1 : ct.pr.η1 ≤ Δ / 20)
    (hχ0 : 0 < ct.pr.χ) (hχ1 : ct.pr.χ ≤ 1)
    (hc4w : ∀ h : Fin ct.H, 2 * c4 ≤ ct.pr.χ * ct.η h)
    (hc4Δ : c4 ≤ 10 * Δ)
    (hl1 : 4 * ((ct.d * ct.d ^ (ct.H + 1) : ℕ) : ℝ) ≤ ((ct.b : ℝ) ^ ct.ν) ^ c4)
    (hl2 : 4 ≤ ((ct.b : ℝ) ^ ct.ν) ^ Δ)
    (hl3 : 2 ≤ ((ct.b : ℝ) ^ ct.ν) ^ (Δ / 20))
    (x : ℤ) (M : ℕ)
    (E6 : ∀ h : Fin ct.H, ∀ (u : Fin ct.H → ℤ) (y : ℤ),
        (∀ i, (|u i| : ℝ) ≤ ((ct.b : ℝ) ^ ct.ν) ^ (Δ / 10)) →
        (|y| : ℝ) ≤ ((ct.b : ℝ) ^ ct.ν) ^ (Δ / 10) →
        let z : ℤ := x + ∑ i : Fin ct.H, (if i = h then 0 else ct.q i M * u i)
          + (ct.Q : ℤ) * y
        H4.dist1 (((ct.P.eval (z + ct.q h M * u h) - ct.P.eval z
            - ct.q h M * u h * (derivative ct.P).eval z : ℤ) : ℝ) / (ct.b : ℝ) ^ (ct.bd.p h))
          ≤ ((ct.b : ℝ) ^ ct.ν) ^ (-(15 * Δ))) :
      ∀ (hh : Fin ct.H) (lo hi : ℕ), ct.bd.bot hh ≤ lo → hi ≤ ct.bd.top hh →
        ct.wd hh ≤ (hi : ℝ) - lo → (hi : ℝ) - lo ≤ 3 * ct.wd hh →
      ∀ (v : Fin ct.H → ℤ), (∀ i, (|v i| : ℝ) ≤ ((ct.b : ℝ) ^ ct.ν) ^ (Δ / 20)) →
      ∀ (uh : ℤ), (|uh| : ℝ) ≤ ((ct.b : ℝ) ^ ct.ν) ^ (Δ / 20) →
      ∀ (ul : Fin ct.H → ℕ), (∀ i, ul i < ct.R i) → ∀ y < ct.Y,
      ∀ Δt : ℤ, |Δt| < ct.G hh →
        let c : ℤ := x + ∑ i : Fin ct.H, (if i < hh then ct.q i M * v i else 0)
        let n : ℤ := c + ct.q hh M * uh
          + ∑ i : Fin ct.H, (if hh < i then ct.q i M * (ul i : ℤ) else 0)
          + (ct.Q : ℤ) * y
        (∀ α ∈ ct.monos hh, H4.dist1 (ct.fco hh M hi c α * Δt) ≤ 2 * ct.dco hh α) →
        ((ct.b : ℝ) ^ ct.ν) ^ (-c4) < H4.dist1 (((ct.P.eval n : ℤ) : ℝ) / (ct.b : ℝ) ^ lo) →
        H4.word ct.b lo hi (ct.P.eval (n + ct.q hh M * Δt)) = H4.word ct.b lo hi (ct.P.eval n) := by
  intro hh lo hi hlo hhi hw1 hw2 v hv uh huh ul hul y hy Δt hΔt c n hmon hguard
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
  have hRle : ∀ h : ℕ, (ct.R h : ℝ) ≤ X ^ (Δ / 20) := by
    intro h
    unfold Ctx.R
    calc ((⌊ct.Xr ^ ct.η h⌋₊ : ℕ) : ℝ) ≤ ct.Xr ^ ct.η h := Nat.floor_le (Real.rpow_nonneg hX0.le _)
      _ ≤ X ^ (Δ / 20) := by
          rw [hXr]
          exact Real.rpow_le_rpow_of_exponent_le hX1 ((hηle h).trans hη1)
  have hGle : (ct.G hh : ℝ) ≤ X ^ (Δ / 20) := by
    unfold Ctx.G
    calc ((⌊ct.Xr ^ (ct.η hh / 2)⌋₊ : ℕ) : ℝ) ≤ ct.Xr ^ (ct.η hh / 2) := Nat.floor_le (Real.rpow_nonneg hX0.le _)
      _ ≤ X ^ (Δ / 20) := by
          rw [hXr]
          have := hηle hh
          have := hηpos hh
          exact Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have hXΔ : X ^ (Δ / 20) ≤ X ^ (Δ / 10) :=
    Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have hXΔ2 : X ^ (Δ / 10) = X ^ (Δ / 20) * X ^ (Δ / 20) := by
    rw [← Real.rpow_add hX0]; congr 1; ring
  have hΔt' : (|(Δt : ℝ)|) ≤ X ^ (Δ / 20) := by
    have : (|Δt| : ℤ) < (ct.G hh : ℤ) := hΔt
    have h2 : ((|Δt| : ℤ) : ℝ) < ((ct.G hh : ℤ) : ℝ) := by exact_mod_cast this
    push_cast at h2
    linarith
  -- the coordinate vectors
  set u0 : Fin ct.H → ℤ := fun i => if i < hh then v i else (ul i : ℤ) with hu0
  have hu0b : ∀ i, (|u0 i| : ℝ) ≤ X ^ (Δ / 10) := by
    intro i
    simp only [hu0]
    split_ifs with h
    · exact (hv i).trans hXΔ
    · have : (ul i : ℝ) ≤ X ^ (Δ / 20) := ((by exact_mod_cast (hul i).le : (ul i : ℝ) ≤ ct.R i)).trans (hRle i)
      push_cast
      rw [abs_of_nonneg (Nat.cast_nonneg _)]
      exact this.trans hXΔ
  have hub : ∀ w : ℤ, (|w| : ℝ) ≤ X ^ (Δ / 10) →
      ∀ i, (|(Function.update u0 hh w) i| : ℝ) ≤ X ^ (Δ / 10) := by
    intro w hw i
    by_cases hi' : i = hh
    · subst hi'; simpa using hw
    · rw [Function.update_of_ne hi']; exact hu0b i
  have hyb : (|(y : ℤ)| : ℝ) ≤ X ^ (Δ / 10) := by
    have : (y : ℝ) ≤ X ^ (Δ / 20) :=
      ((by exact_mod_cast hy.le : (y : ℝ) ≤ ct.Y)).trans (hRle ct.H)
    push_cast
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact this.trans hXΔ
  have hw1b : (|uh| : ℝ) ≤ X ^ (Δ / 10) := huh.trans hXΔ
  have hw2b : (|uh + Δt| : ℝ) ≤ X ^ (Δ / 10) := by
    push_cast
    calc |(uh : ℝ) + Δt| ≤ |(uh : ℝ)| + |(Δt : ℝ)| := abs_add_le _ _
      _ ≤ X ^ (Δ / 20) + X ^ (Δ / 20) := add_le_add huh hΔt'
      _ ≤ X ^ (Δ / 20) * X ^ (Δ / 20) := by nlinarith
      _ = X ^ (Δ / 10) := hXΔ2.symm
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
      ≤ X ^ (-(15 * Δ)) := by
    have := E6 hh (Function.update u0 hh uh) (y : ℤ) (hub uh hw1b) hyb
    simp only [hzeq, Function.update_self] at this
    exact this
  have e2 : H4.dist1 (((ct.P.eval (z0 + ct.q hh M * (uh + Δt)) - ct.P.eval z0
      - ct.q hh M * (uh + Δt) * (derivative ct.P).eval z0 : ℤ) : ℝ) / (ct.b : ℝ) ^ (ct.bd.p hh))
      ≤ X ^ (-(15 * Δ)) := by
    have := E6 hh (Function.update u0 hh (uh + Δt)) (y : ℤ) (hub (uh + Δt) (by push_cast; exact hw2b)) hyb
    simp only [hzeq, Function.update_self] at this
    exact this
  -- the linear term
  have hTb := claim_cauchy_step_T ct hbpos hd1 hh M hi c ul hul y hy Δt hmon
  -- bands
  obtain ⟨htp, hpb⟩ := hBP hh
  have hwpos : 0 < ct.pr.χ * ct.η hh := mul_pos hχ0 (hηpos hh)
  have hwd : ct.wd hh = (ct.pr.χ * ct.η hh) * ct.ν := rfl
  have hlohi : lo ≤ hi := by
    have h0 : (0 : ℝ) ≤ ct.wd hh := by rw [hwd]; positivity
    have : (lo : ℝ) ≤ hi := by linarith
    exact_mod_cast this
  have hhp : hi ≤ ct.bd.p hh := hhi.trans htp
  have hpR : ((ct.bd.p hh : ℕ) : ℝ) ≤ lo + 4 * Δ * ct.ν := by
    have : (ct.bd.bot hh : ℝ) ≤ lo := by exact_mod_cast hlo
    linarith
  have hnum := claim_cauchy_step_num (ct.b : ℝ) (by exact_mod_cast hb) ct.ν lo hi (ct.bd.p hh)
    ((ct.d * ct.d ^ (ct.H + 1) : ℕ) : ℝ) (ct.pr.χ * ct.η hh) Δ c4 (Nat.cast_nonneg _) hwpos hΔ hc4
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
      (2 * (ct.b : ℝ) ^ (-(4 * ct.wd hh))))) (X ^ (-(15 * Δ))) (by positivity) ?_ ?_ ?_ ?_ hguard hnum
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


theorem claimP_cauchy_step_holds (h_eq6 : claimP_eq6) : claimP_cauchy_step := by
  intro b hb P hd hlead γ hγ D u hu m E hE a0 c0 l' ha hc0 CP hCP
  obtain ⟨k0, hk⟩ := h_eq6 b hb P hd hlead γ hγ D u hu m E hE a0 c0 l' ha hc0 CP hCP
  refine ⟨k0, fun k hk0 hl => ?_⟩
  obtain ⟨η0, hη0, H⟩ := hk k hk0 hl
  have hm : 1 ≤ m := hE.1
  have hlam : 0 < lam P.natDegree := by
    unfold lam
    have : (3 : ℝ) ≤ P.natDegree := by exact_mod_cast hd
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
  intro ν1 bands hbands
  obtain ⟨ν6, h6⟩ := eq6 ν1 bands hbands
  set pp : PPrm := ⟨m, E, a0, k, CP, η1, χ⟩ with hpp
  have hDl : ∀ ν K, Dl P.natDegree (pp.at b ν K) = Δ0 := fun ν K => rfl
  -- the band count is bounded (as in `claim_L_growth_P`)
  set Hmax : ℕ := ⌈4 * (3 * (P.natDegree : ℝ) + 2) / Δ0⌉₊ with hHmax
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
      rw [le_div_iff₀ hΔ0pos]
      have hν0 : (0 : ℝ) < ν := by linarith
      nlinarith
    exact Nat.cast_le.1 (hle.trans (Nat.le_ceil _))
  set c40 : ℝ := χ ^ (2 * Hmax + 1) * η1 / 2 with hc40
  have hc40pos : 0 < c40 := by positivity
  refine ⟨c40, hc40pos, fun c4 hc4 hc4lt => ?_⟩
  set d : ℕ := P.natDegree with hdd
  obtain ⟨n1, hn1⟩ := claim_cauchy_step_large b hb c4 (4 * ((d * d ^ (Hmax + 1) : ℕ) : ℝ)) hc4
  obtain ⟨n2, hn2⟩ := claim_cauchy_step_large b hb Δ0 4 hΔ0pos
  obtain ⟨n3, hn3⟩ := claim_cauchy_step_large b hb (Δ0 / 20) 2 (by positivity)
  refine ⟨max (max ν1 ν6) (max (CP + 1) (max n1 (max n2 n3))), fun ν hν K hK => ?_⟩
  have hν1 : ν1 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hν
  have hν6 : ν6 ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hν
  have hνCP : CP + 1 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν
  have hνn1 : n1 ≤ ν := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_max_right _ _)) hν
  have hνn2 : n2 ≤ ν := le_trans (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_max_right _ _)) (le_max_right _ _)) hν
  have hνn3 : n3 ≤ ν := le_trans (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
    (le_max_right _ _)) (le_max_right _ _)) hν
  have hHν : (bands ν K).H ≤ Hmax := hHb ν hν1 hνCP K hK
  have hK1 : 1 ≤ K := Kok_one_le hb hu hK
  have hc40le : c40 ≤ η1 / 2 := by
    have : χ ^ (2 * Hmax + 1) ≤ 1 := pow_le_one₀ hχpos.le hχ1
    rw [hc40]; nlinarith
  intro x hx0 hx1 M hM k1 hk1 k2 hk2 hW ii
  set kk : ℕ := kOf k1 k2 ii with hkkdef
  have hkk : 1 ≤ kk := by
    have h1 : K ≤ k1 := (Finset.mem_Ico.1 hk1).1
    have h2 : K ≤ k2 := (Finset.mem_Ico.1 hk2).1
    simp only [hkkdef, kOf]
    split_ifs <;> omega
  have hdeg : (Pk P kk).natDegree = d := by
    unfold Pk
    rw [natDegree_comp, natDegree_C_mul_X _ (by exact_mod_cast (by omega : kk ≠ 0)), mul_one]
  have E6 := h6 ν hν6 K hK x hx0 hx1 M hM k1 hk1 k2 hk2 hW ii
  obtain ⟨-, -, -, -, hall⟩ := hbands ν hν1 K hK
  refine claimP_cauchy_step_nu
    ((⟨b, P, pp.at b ν K, ν, K, bands ν K⟩ : PCtx).lab kk) Δ0 hb ?_ c4 hc4 ?_ hΔ0pos hη1pos hη1Δ
    hχpos hχ1 ?_ ?_ ?_ (hn2 ν hνn2) (hn3 ν hνn3) x M E6
  · show (Pk P kk).natDegree ≠ 0
    rw [hdeg]; omega
  · intro h
    obtain ⟨-, -, htp, hpb, -⟩ := hall h.val h.isLt
    exact ⟨htp, hpb⟩
  · intro h
    show 2 * c4 ≤ χ * (χ ^ (2 * (h : ℕ)) * η1)
    have hhC : (h : ℕ) ≤ Hmax := le_trans (Nat.le_of_lt h.isLt) hHν
    have h1 : χ ^ (2 * Hmax + 1) ≤ χ ^ (2 * (h : ℕ) + 1) :=
      pow_le_pow_of_le_one hχpos.le hχ1 (by omega)
    have : χ * (χ ^ (2 * (h : ℕ)) * η1) = χ ^ (2 * (h : ℕ) + 1) * η1 := by ring
    rw [this]
    have := mul_le_mul_of_nonneg_right h1 hη1pos.le
    rw [hc40] at hc4lt
    linarith
  · linarith
  · show 4 * ((((Pk P kk).natDegree * (Pk P kk).natDegree ^ ((bands ν K).H + 1) : ℕ)) : ℝ)
      ≤ ((b : ℝ) ^ ν) ^ c4
    rw [hdeg]
    have hd0 : 1 ≤ d := by omega
    have hKmono : (d * d ^ ((bands ν K).H + 1) : ℕ) ≤ d * d ^ (Hmax + 1) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hd0 (by omega))
    have hKR : (((d * d ^ ((bands ν K).H + 1) : ℕ)) : ℝ) ≤ ((d * d ^ (Hmax + 1) : ℕ) : ℝ) := by
      exact_mod_cast hKmono
    have := hn1 ν hνn1
    linarith

end

end H4.IntP
