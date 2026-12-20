import DigitSums.H4P.HL.UR.CubeBox.IntMCQD4_Move
import DigitSums.H4P.HL.UR.CubeBox.IntMCD_Eq5Coef
import DigitSums.H4.IntQUniformH

/-!
# App. G, d = 2 (MCQD4): label draw laws are uniform (`DlawUnifMCQ`), and the moved draw mean

* `labP_natDegreeQD`, `labP_leadQD` (the label polynomial `P(m · + ρ_ι)` has degree 2 and leading
  coefficient `a₂ m²`);
* `tsumP_le_geoQD` (port of `eq9_tsum_le_geo`: the moved draw mean of the step label `ιL`, with
  the distinguished polynomial `P(m · + ρ_lab0)`, is the uniform geometric mean plus the
  `ℓ¹` distance of the label draw law from uniform);
* **`dlawUnifMCQ_holds : DlawUnifMCQ b q`** (label form of `eq9_dlaw_unifQUd`; generated from
  the public proof by `d1220-scripts/gen_qd4_dlaw.py`). The coefficients of `P(m x + ρ_ι)` are
  `≤ 3 l1(P) (b + 1)² X^{2η}` (`IntMCD.comp_lin_coeff_le'`, `|ρ| ≤ X^η`, `m < b`), so with
  `η = 0.0005` the saving drops from `0.743` to `0.742`; the draw-box bounds are needed only on
  the corner coordinates of the step.
-/

open Finset Polynomial

namespace H4P.HL.UR.DC.IntMCQD2

open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.MultiCorner H4P.HL.UR.DC.IntMC H4P.HL.UR.DC.IntMCQ
open H4.Int H4.IntQ
open H4.IntU (withCP ForPU)
open H4.IntQU (RegimeQU regimeQU_and regimeQU_mono eq9_basic4QUd)
open scoped Classical

section lab

variable (ct : Ctx) {q : ℕ} (m : ℕ) (ρ : (Fin q → Bool) → ℤ)

theorem labP_natDegreeQD (hm : 1 ≤ m) (ι : Fin q → Bool) (hd : ct.P.natDegree = 2) :
    (MC.labCtx ct m ρ ι).P.natDegree = 2 := by
  show (ct.P.comp (Polynomial.C (m : ℤ) * Polynomial.X + Polynomial.C (ρ ι))).natDegree = 2
  have hm0 : (m : ℤ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  rw [natDegree_comp, natDegree_linear hm0, mul_one, hd]

theorem labP_leadQD (hm : 1 ≤ m) (ι : Fin q → Bool) (hd : ct.P.natDegree = 2) :
    (MC.labCtx ct m ρ ι).P.leadingCoeff = ct.P.leadingCoeff * (m : ℤ) ^ 2 := by
  have hm0 : (m : ℤ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  show (ct.P.comp (Polynomial.C (m : ℤ) * Polynomial.X + Polynomial.C (ρ ι))).leadingCoeff = _
  rw [leadingCoeff_comp (by rw [natDegree_linear hm0]; norm_num), leadingCoeff_linear hm0, hd]

/-- the moved draw mean of the family at `d = 2` (port of `eq9_tsum_le_geo`). -/
theorem tsumP_le_geoQD (hm : 1 ≤ m) (hd : ct.P.natDegree = 2) (ιL : Fin q → Bool)
    (hh : Fin ct.H) (M p : ℕ) (c z : ℤ) (κ : ℝ) :
    MC.tsumP ct m ρ ιL hh M p c z κ ≤
      eq9_geo (ct.G hh) (-(κ * ((2 * (ct.P.leadingCoeff * (m : ℤ) ^ 2) * ct.q hh M : ℤ) : ℝ))) +
      ∑ t ∈ Finset.range (ct.G hh), |(MC.labCtx ct m ρ ιL).dlaw hh M p c t - ((ct.G hh : ℝ))⁻¹| := by
  unfold MC.tsumP eq9_geo
  set G := ct.G hh with hG
  set φ : ℝ := -(κ * ((2 * (ct.P.leadingCoeff * (m : ℤ) ^ 2) * ct.q hh M : ℤ) : ℝ)) with hφ
  set P0 := (MC.labCtx ct m ρ (lab0 q)).P with hP0
  set E0 := H4.Spec.e (κ * (((derivative P0).eval z : ℤ) : ℝ)) with hE0
  have hd0 : P0.natDegree = 2 := labP_natDegreeQD ct m ρ hm (lab0 q) hd
  have hl0 : P0.leadingCoeff = ct.P.leadingCoeff * (m : ℤ) ^ 2 := labP_leadQD ct m ρ hm (lab0 q) hd
  have he : ∀ t : ℕ, H4.Spec.e (κ * (((derivative P0).eval (z - ct.q hh M * t) : ℤ) : ℝ)) =
      E0 * H4.Spec.e (φ * t) := by
    intro t
    rw [hE0, ← H4.wi_e_add, eq9_dP P0 hd0, hl0]
    congr 1
    rw [hφ]; push_cast; ring
  simp_rw [he]
  have h1 : ∑ t ∈ Finset.range G, (((MC.labCtx ct m ρ ιL).dlaw hh M p c t : ℝ) : ℂ) *
      (E0 * H4.Spec.e (φ * t)) =
      E0 * ((((G : ℂ))⁻¹ * ∑ t ∈ Finset.range G, H4.Spec.e (φ * t)) +
        ∑ t ∈ Finset.range G, ((((MC.labCtx ct m ρ ιL).dlaw hh M p c t - ((G : ℝ))⁻¹ : ℝ) : ℂ) *
          H4.Spec.e (φ * t))) := by
    rw [Finset.mul_sum (s := Finset.range G) (a := ((G : ℂ))⁻¹), ← Finset.sum_add_distrib,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    push_cast; ring
  rw [h1, norm_mul, H4.norm_e, one_mul]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun t _ => ?_))
  rw [norm_mul, H4.norm_e, mul_one, Complex.norm_real, Real.norm_eq_abs]

end lab

/-- label form of `eq9_dlaw_unif` (`θ` before `Nmax` and `P`; `η` after `Nmax`): the draw law (8)
of every label context is uniform at every sampled corner. -/
def DlawUnifMCQd (b d q : ℕ) : Prop :=
  RegimeQU d (fun pr => ∃ θ : ℝ, 0 < θ ∧ ∀ Nmax : ℕ, ∃ η : ℝ, 0 < η ∧ ForPU b d pr (fun _ cts =>
    ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ m : ℕ, ∀ ρ : (Fin q → Bool) → ℤ,
      FamOK b ν η m ρ → ∀ ι : Fin q → Bool, ∀ N ≤ Nmax, ∀ s : Sched (cts ν).H N,
      (cts ν).SchedOK s → ∀ (i0 : Fin N) (x : ℕ), x < 2 * (cts ν).Xn → ∀ M ∈ C2.Mset (cts ν),
      ∀ u : Fin (cts ν).H → ℕ, (∀ h, u h < (cts ν).R h) → ∀ t t' : Fin N → ℕ,
      (∀ j, s.corner i0 j = true → t j < (cts ν).G (s.band j) ∧ t' j < (cts ν).G (s.band j)) →
        ∑ a ∈ Finset.range ((cts ν).G (s.band i0)),
          |(MC.labCtx (cts ν) m ρ ι).dlaw (s.band i0) M (s.hi i0)
              ((cts ν).cornerPos s x M u t t' i0) a
            - (((cts ν).G (s.band i0) : ℕ) : ℝ)⁻¹| ≤ C * ((b : ℝ) ^ ν) ^ (-θ)))

set_option maxHeartbeats 4000000 in
/-- **PROVED**: `DlawUnifMCQd b 2 q` (port of `eq9_dlaw_unifQUd`, `θ = 0.742`, `η = 0.0005`). -/
theorem dlawUnifMCQd_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : d = 2) (q : ℕ) :
    DlawUnifMCQd b d q := by
  refine regimeQU_mono (eq9_basic4QUd d) ?_
  rintro pr0 ⟨hE, ha1, ha2, hη, hη', hχ, hχ1⟩
  refine ⟨0.742, by norm_num, fun Nmax => ⟨0.0005, by norm_num, ?_⟩⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  subst hPd
  have hd : P.natDegree = 2 := hd
  set pr : Prm := withCP pr0 CP with hpr
  have hE : HaightOK P.natDegree pr.m pr.E := hE
  have ha1 : lam P.natDegree ≤ pr.a0 := ha1
  have ha2 : pr.a0 ≤ 2 * lam P.natDegree := ha2
  have hη : 0 < pr.η1 := hη
  have hη' : pr.η1 ≤ 1 / 1000 := hη'
  have hχ : 0 < pr.χ := hχ
  have hχ1 : pr.χ ≤ 1 := hχ1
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
  set K : ℝ := 3 * IntMCD.l1 P * ((b : ℝ) + 1) ^ 2 with hK
  have hK0 : 0 ≤ K := by have := IntMCD.l1_nonneg P; positivity
  set Kc : ℝ := 2 + Hmax + Nmax with hKc
  have hKc0 : 0 ≤ Kc := by positivity
  set C1 : ℝ := 2 * K * (Kc + 2) * (b : ℝ) ^ 2 with hC1
  have hC10 : 0 ≤ C1 := by positivity
  set Cm : ℝ := 2 ^ (Hmax + 1) * C1 with hCm
  have hCm0 : 0 ≤ Cm := by positivity
  obtain ⟨n1, H1⟩ := eq9_tend b hb 0.8 (by norm_num) 2
  obtain ⟨n2, H2⟩ := eq9_tend b hb 0.742 (by norm_num) (2 * Cm)
  refine ⟨2 * Cm, by positivity, max (max n1 n2) (max ν1 (max pr.CP 1)),
    fun ν hν m ρ hF ι N hN s hs i0 x hx M hM u hu t t' ht => ?_⟩
  simp only [max_le_iff] at hν
  obtain ⟨⟨hn1, hn2⟩, hν1, hCPν, hone⟩ := hν
  set ct : Ctx := ⟨b, P, pr, ν, bands ν⟩ with hct
  have hdct : ct.P.natDegree = 2 := hd
  have hm1 : 1 ≤ m := hF.1
  set ctl : Ctx := MC.labCtx ct m ρ ι with hctl
  have hdl : ctl.P.natDegree = 2 := labP_natDegreeQD ct m ρ hm1 ι hdct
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
  have hXC : 2 * Cm ≤ X ^ (0.742 : ℝ) := H2 ν hn2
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
      split_ifs with hcj
      · rw [abs_mul]
        have htt : |((t j : ℝ) - t' j)| ≤ X ^ (0.0005 : ℝ) := by
          have a1 : (t j : ℝ) < ct.G (s.band j) := by exact_mod_cast (ht j hcj).1
          have a2 : (t' j : ℝ) < ct.G (s.band j) := by exact_mod_cast (ht j hcj).2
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
  -- the coefficients of the label polynomial `P(m x + ρ ι)`
  have hKl : 2 * |(ctl.P.coeff 2 : ℝ)| + |(ctl.P.coeff 1 : ℝ)| ≤ K * X ^ (0.001 : ℝ) := by
    have hρ : |((ρ ι : ℤ) : ℝ)| ≤ X ^ (0.0005 : ℝ) := by
      have := hF.2.2.2 ι; push_cast at this; exact this
    have hmb : |((m : ℤ) : ℝ)| ≤ b := by
      push_cast; rw [abs_of_nonneg (by positivity)]; exact_mod_cast hF.2.1.le
    have hR1 : 1 ≤ |((m : ℤ) : ℝ)| + |((ρ ι : ℤ) : ℝ)| := by
      have : (1 : ℝ) ≤ m := by exact_mod_cast hm1
      push_cast; rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ m)]
      linarith [abs_nonneg ((ρ ι : ℤ) : ℝ)]
    have hX5 : 1 ≤ X ^ (0.0005 : ℝ) := Real.one_le_rpow hX1 (by norm_num)
    have hS : |((m : ℤ) : ℝ)| + |((ρ ι : ℤ) : ℝ)| ≤ ((b : ℝ) + 1) * X ^ (0.0005 : ℝ) := by
      nlinarith
    have hsq : X ^ (0.001 : ℝ) = X ^ (0.0005 : ℝ) * X ^ (0.0005 : ℝ) := by
      rw [← Real.rpow_add hX0]; norm_num
    have hS2 : (|((m : ℤ) : ℝ)| + |((ρ ι : ℤ) : ℝ)|) ^ 2 ≤ ((b : ℝ) + 1) ^ 2 * X ^ (0.001 : ℝ) := by
      calc (|((m : ℤ) : ℝ)| + |((ρ ι : ℤ) : ℝ)|) ^ 2 ≤ (((b : ℝ) + 1) * X ^ (0.0005 : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hS 2
        _ = _ := by rw [hsq]; ring
    have hc : ∀ k, |(ctl.P.coeff k : ℝ)| ≤ IntMCD.l1 P * (((b : ℝ) + 1) ^ 2 * X ^ (0.001 : ℝ)) := by
      intro k
      have h0 := IntMCD.comp_lin_coeff_le' P (m : ℤ) (ρ ι) 2 hd.le hR1 k
      exact h0.trans (mul_le_mul_of_nonneg_left hS2 (IntMCD.l1_nonneg P))
    have h2 := hc 2
    have h1 := hc 1
    have e : K * X ^ (0.001 : ℝ) = 3 * (IntMCD.l1 P * (((b : ℝ) + 1) ^ 2 * X ^ (0.001 : ℝ))) := by
      rw [hK]; ring
    linarith
  -- each term
  have hterm : ∀ a < ct.G (s.band i0), ∀ α ∈ ctl.monos (s.band i0),
      |ctl.fco (s.band i0) M (s.hi i0) c α| * a * (ctl.dco (s.band i0) α)⁻¹ ≤
        C1 * X ^ (-0.742 : ℝ) := by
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
    have hb := eq9_term_bound ctl hdl (s.band i0) M (s.hi i0) c a α hα (X ^ (0.9 : ℝ))
      (X ^ (0.001 : ℝ)) (show 0 < ctl.b from by show 0 < b; omega) hQr1 hQle hqQ hZ1 (fun h : Fin ct.H => hRle h) (hRle ct.H)
    refine hb.trans ?_
    have ha' : (a : ℝ) ≤ X ^ (0.0005 : ℝ) := by
      have : (a : ℝ) ≤ ct.G (s.band i0) := by exact_mod_cast ha.le
      exact this.trans (hGle _)
    have hbpos : (0 : ℝ) < (b : ℝ) ^ (s.hi i0) := by positivity
    have hinner : (2 * |(ctl.P.coeff 2 : ℝ)| + |(ctl.P.coeff 1 : ℝ)|) *
        (|(c : ℝ)| + 1 + X ^ (0.9 : ℝ)) ≤ K * X ^ (0.001 : ℝ) * ((Kc + 2) * X) := by
      have : X ^ (0.9 : ℝ) ≤ X := by
        calc X ^ (0.9 : ℝ) ≤ X ^ (1 : ℝ) := hrp _ _ (by norm_num)
          _ = X := Real.rpow_one X
      have hin : |(c : ℝ)| + 1 + X ^ (0.9 : ℝ) ≤ (Kc + 2) * X := by nlinarith
      exact mul_le_mul hKl hin (by positivity) (by positivity)
    have hdiv : 1 / (b : ℝ) ^ (s.hi i0) ≤ (b : ℝ) ^ 2 * X ^ (-1.8 : ℝ) := by
      rw [div_le_iff₀ hbpos, Real.rpow_neg hX0.le]
      have hX18 : 0 < X ^ (1.8 : ℝ) := by positivity
      calc (1 : ℝ) = (b : ℝ) ^ 2 * (X ^ (1.8 : ℝ))⁻¹ * (X ^ (1.8 : ℝ) / (b : ℝ) ^ 2) := by
            field_simp
        _ ≤ _ := by gcongr
    have hpw : X ^ (0.0515 : ℝ) * X ^ (1 : ℝ) * X ^ (-1.8 : ℝ) * X ^ (0.0005 : ℝ) *
        X ^ (0.004 : ℝ) * X ^ (0.001 : ℝ) * X ^ (0.001 : ℝ) = X ^ (-0.742 : ℝ) := by
      simp only [← Real.rpow_add hX0]; norm_num
    have hq0 : 0 ≤ |(ct.q (s.band i0) M : ℝ)| := abs_nonneg _
    calc |(ctl.q (s.band i0) M : ℝ)| * ((2 * |(ctl.P.coeff 2 : ℝ)| + |(ctl.P.coeff 1 : ℝ)|) *
          (|(c : ℝ)| + 1 + X ^ (0.9 : ℝ))) /
          (ctl.b : ℝ) ^ (s.hi i0) * a * ((ctl.b : ℝ) ^ (4 * ctl.wd (s.band i0)) * X ^ (0.001 : ℝ))
        = |(ct.q (s.band i0) M : ℝ)| * ((2 * |(ctl.P.coeff 2 : ℝ)| + |(ctl.P.coeff 1 : ℝ)|) *
          (|(c : ℝ)| + 1 + X ^ (0.9 : ℝ))) *
          (1 / (b : ℝ) ^ (s.hi i0)) * a * ((b : ℝ) ^ (4 * ct.wd (s.band i0)) * X ^ (0.001 : ℝ)) := by
          rw [div_eq_mul_one_div]; rfl
      _ ≤ (2 * X ^ (0.0515 : ℝ)) * (K * X ^ (0.001 : ℝ) * ((Kc + 2) * X)) *
          ((b : ℝ) ^ 2 * X ^ (-1.8 : ℝ)) *
          X ^ (0.0005 : ℝ) * (X ^ (0.004 : ℝ) * X ^ (0.001 : ℝ)) := by
          gcongr
          · exact hqle _
          · exact hwle _
      _ = C1 * (X ^ (0.0515 : ℝ) * X ^ (1 : ℝ) * X ^ (-1.8 : ℝ) * X ^ (0.0005 : ℝ) *
          X ^ (0.004 : ℝ) * X ^ (0.001 : ℝ) * X ^ (0.001 : ℝ)) := by rw [hC1, Real.rpow_one]; ring
      _ = C1 * X ^ (-0.742 : ℝ) := by rw [hpw]
  -- number of monomials
  have hcard : ((ctl.monos (s.band i0)).card : ℝ) ≤ 2 ^ (Hmax + 1) := by
    have h1 : (ctl.monos (s.band i0)).card ≤ 2 ^ ct.H * 2 := by
      unfold Ctx.monos
      refine (Finset.card_filter_le _ _).trans ?_
      rw [Finset.card_product, Fintype.card_piFinset, Finset.card_range]
      have hdd : ctl.d = 2 := hdl
      rw [hdd]
      refine Nat.mul_le_mul_right _ ?_
      calc ∏ h : Fin ct.H, (if s.band i0 < h then Finset.range 2 else {0}).card
          ≤ ∏ _h : Fin ct.H, 2 := Finset.prod_le_prod' fun h _ => by split_ifs <;> simp
        _ = 2 ^ ct.H := by simp
    have h2 : 2 ^ ct.H * 2 ≤ 2 ^ (Hmax + 1) := by
      rw [pow_succ]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hHle)
    exact_mod_cast h1.trans h2
  -- conclusion
  set ε : ℝ := Cm * X ^ (-0.742 : ℝ) with hε
  have hε0 : 0 ≤ ε := by positivity
  have hε1 : ε ≤ 1 / 2 := by
    rw [hε, Real.rpow_neg hX0.le]
    have hp : 0 < X ^ (0.742 : ℝ) := by positivity
    rw [← div_eq_mul_inv, div_le_iff₀ hp]
    linarith
  have hdw : ∀ a < ct.G (s.band i0), 1 - ε ≤ ctl.dwt (s.band i0) M (s.hi i0) c a := by
    intro a ha
    refine le_trans ?_ (eq9_dwt_ge ctl (s.band i0) M (s.hi i0) c a)
    have hs := Finset.sum_le_sum fun α (hα : α ∈ ctl.monos (s.band i0)) => hterm a ha α hα
    rw [Finset.sum_const, nsmul_eq_mul] at hs
    have h := mul_le_mul_of_nonneg_right hcard
      (mul_nonneg hC10 (Real.rpow_nonneg hX0.le (-0.742 : ℝ)))
    have hεe : ε = 2 ^ (Hmax + 1) * (C1 * X ^ (-0.742 : ℝ)) := by rw [hε, hCm]; ring
    linarith
  have htv := eq9_tv_unif ctl (s.band i0) M (s.hi i0) c ε hε0 hε1 hdw
  show _ ≤ 2 * Cm * X ^ (-(0.742 : ℝ))
  have : 2 * ε = 2 * Cm * X ^ (-(0.742 : ℝ)) := by rw [hε]; norm_num; ring
  exact htv.trans this.le

end H4P.HL.UR.DC.IntMCQD2

#print axioms H4P.HL.UR.DC.IntMCQD2.labP_leadQD
#print axioms H4P.HL.UR.DC.IntMCQD2.tsumP_le_geoQD
#print axioms H4P.HL.UR.DC.IntMCQD2.dlawUnifMCQd_holds
