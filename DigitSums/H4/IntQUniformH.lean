import DigitSums.H4.IntQUniformG
import DigitSums.H4.IntQC_eq5quad

/-!
# G2 for degree 2: the last §7 node `Eq9MixedPathQUd` (PROVED), and the quadratic theorem

Ports of `claimQ_eq5quad_holds` (`c1 = 1/50` before `P`), `eq9_dlaw_unif` (`θ = .743`),
`eq9_mixed_harm` (`θ = min(min(c1/2, θ_Y/4), θ_u, θ_Y/2)`, `ℓ1 = 10^{-5}`) and `eq9_mixed_path`,
all with savings before `P`.  With `IntQUniformA`–`G` this proves
`H4.IntQU.integers_quadratic_uniform` and the uniform dilated single estimate.
-/

open Finset Polynomial
open scoped Classical

namespace H4.IntQU

open H4.Int
open H4.IntQ
open H4.IntU (withCP ForPU)

noncomputable section

/-- `claimQ_eq5quad`, uniform form (`c1` before the regime and before `P`). -/
def Eq5quadQUd (b d : ℕ) : Prop :=
  ∃ c1 : ℝ, 0 < c1 ∧
    RegimeQU d (fun pr => ForPU b d pr (fun P cts => ∃ C : ℝ, 0 ≤ C ∧
      ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ h : Fin (cts ν).H, ∀ p : ℕ, 2 * (cts ν).A ≤ p →
        p ≤ 2 * ν + (cts ν).pr.CP →
        ∀ v : ℤ, v ≠ 0 → (|v| : ℝ) ≤ ((b : ℝ) ^ ν) ^ (0.002 : ℝ) →
        ∀ n : (Fin (cts ν).H → ℕ) × ℕ → ℤ,
          (∀ α, (|n α| : ℝ) ≤ ((b : ℝ) ^ ν) ^ (0.002 : ℝ)) →
        ∀ u : Fin (cts ν).H → ℕ, (∀ i, u i < (cts ν).R i) →
        ‖∑ x ∈ Finset.range (4 * (cts ν).Xn), ∑ M ∈ C2.Mset (cts ν), (C2.jw (cts ν) x M : ℂ) *
            Spec.e ((v : ℝ) * 2 * (P.leadingCoeff : ℝ) * ((cts ν).q h M : ℝ) / (b : ℝ) ^ C2.B (cts ν)
              + ∑ α ∈ (cts ν).monos h, (n α : ℝ) * (cts ν).fco h M p
                  ((x : ℤ) + ∑ i : Fin (cts ν).H, (if i < h then (cts ν).q i M * (u i : ℤ) else 0)) α)‖
          ≤ C * ((b : ℝ) ^ ν) ^ (-c1)))

set_option maxHeartbeats 4000000 in
theorem eq5quadQUd_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : d = 2) : Eq5quadQUd b d := by
  refine ⟨1 / 50, by norm_num, ?_⟩
  intro m E hE a0 c0 l' ha1 ha2 hc0 hs
  refine ⟨0, fun k _ _ => ⟨1 / 100, by norm_num, fun η1 hη1 hη1' =>
    ⟨1, one_pos, fun χ hχ hχ' => ?_⟩⟩⟩
  intro P hPd hc CP hCP ν1 bands hbands
  subst hPd
  have hd : P.natDegree = 2 := hd
  dsimp (config := { zeta := false }) only [withCP] at hbands ⊢
  set pr : Prm := ⟨m, E, a0, k, CP, η1, χ⟩ with hpr
  -- the number of bands is bounded (copy of the argument in `claimQ_L_growth_holds`)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hE.1
  have hd0 : (0 : ℝ) < P.natDegree := by exact_mod_cast (by omega : 0 < P.natDegree)
  have hΔ : 0 < Dl P.natDegree pr := by
    unfold Dl lam; simp only [hpr]; positivity
  set Hmax : ℕ := ⌈4 * ((P.natDegree : ℝ) + 1) / Dl P.natDegree pr⌉₊ with hHmax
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
    have key : ((bands ν).H : ℝ) * (Dl P.natDegree pr * ν) ≤
        4 * (((P.natDegree : ℝ) + 1) * ν) := by
      nlinarith
    have hle : ((bands ν).H : ℝ) ≤ 4 * ((P.natDegree : ℝ) + 1) / Dl P.natDegree pr := by
      rw [le_div_iff₀ hΔ]
      have hν0 : (0 : ℝ) < ν := by linarith
      nlinarith
    exact Nat.cast_le.1 (hle.trans (Nat.le_ceil _))
  obtain ⟨νa, hνa⟩ := H4.Int.claim_eq5_large b hb 0.05 (by norm_num) 2
  obtain ⟨νb, hνb⟩ := H4.Int.claim_eq5_large b hb 0.0255 (by norm_num)
    (8 * (P.leadingCoeff : ℝ))
  obtain ⟨νc, hνc⟩ := H4.Int.claim_eq5_large b hb 0.7 (by norm_num)
    (13 * (4 * ((Hmax : ℝ) + 1) * eq5quad_K P * (6 + 2 * (Hmax : ℝ))))
  refine ⟨1, zero_le_one, max (max ν1 (max CP 1000)) (max νa (max νb νc)), ?_⟩
  intro ν hν h p hp _ v hv hv' n hn u hu
  have hν1 : ν1 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hν
  have hνCP : CP ≤ ν :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hν
  have hν1000 : 1000 ≤ ν :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hν
  have hνa' : νa ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν
  have hνb' : νb ≤ ν :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hν
  have hνc' : νc ≤ ν :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hν
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
  have hR : ∀ i : ℕ, ((⟨b, P, pr, ν, bands ν⟩ : Ctx).R i : ℝ) ≤ ((b : ℝ) ^ ν) ^ (0.01 : ℝ) := by
    intro i
    show ((⌊((b : ℝ) ^ ν) ^ (χ ^ (2 * i) * η1)⌋₊ : ℕ) : ℝ) ≤ _
    refine (Nat.floor_le (by positivity)).trans ?_
    apply Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ hb1)
    have : χ ^ (2 * i) ≤ 1 := pow_le_one₀ hχ.le hχ'.le
    nlinarith
  have key := eq5quad_core ⟨b, P, pr, ν, bands ν⟩ hb hd hc hE ha1 ha2 (hbands ν hν1) hR Hmax
    (hHb ν hν1 hνCP (by omega)) hν1000 (hνa ν hνa') (hνb ν hνb') (hνc ν hνc') h p hp v hv hv'
    n hn u hu
  refine le_of_le_of_eq key ?_
  show ((b : ℝ) ^ ν) ^ (-(0.02 : ℝ)) = 1 * ((b : ℝ) ^ ν) ^ (-(1 / 50 : ℝ))
  rw [one_mul]; norm_num

theorem eq9_basic4QUd (d : ℕ) :
    RegimeQU d (fun pr => HaightOK d pr.m pr.E ∧ lam d ≤ pr.a0 ∧
      pr.a0 ≤ 2 * lam d ∧ 0 < pr.η1 ∧ pr.η1 ≤ 1 / 1000 ∧ 0 < pr.χ ∧ pr.χ ≤ 1) := by
  intro m E hE a0 c0 l' ha1 ha2 hc0 hs
  exact ⟨0, fun k _ _ => ⟨1 / 1000, by norm_num, fun η1 h1 h2 =>
    ⟨1, one_pos, fun χ h3 h4 => ⟨hE, ha1, ha2, h1, h2.le, h3, h4.le⟩⟩⟩⟩

/-- `eq9_dlaw_unif`, uniform form (`θ` before `Nmax` and `P`). -/
def DlawUnifQUd (b d : ℕ) : Prop :=
    RegimeQU d (fun pr => ∃ θ : ℝ, 0 < θ ∧ ∀ Nmax : ℕ, ForPU b d pr (fun _ cts => ∃ C : ℝ,
      0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ N ≤ Nmax, ∀ s : Sched (cts ν).H N, (cts ν).SchedOK s →
      ∀ (i0 : Fin N) (x : ℕ), x < 2 * (cts ν).Xn → ∀ M ∈ C2.Mset (cts ν),
      ∀ u : Fin (cts ν).H → ℕ, (∀ h, u h < (cts ν).R h) → ∀ t t' : Fin N → ℕ,
      (∀ i, t i < (cts ν).G (s.band i)) → (∀ i, t' i < (cts ν).G (s.band i)) →
        ∑ a ∈ Finset.range ((cts ν).G (s.band i0)),
          |(cts ν).dlaw (s.band i0) M (s.hi i0) ((cts ν).cornerPos s x M u t t' i0) a
            - (((cts ν).G (s.band i0) : ℕ) : ℝ)⁻¹| ≤ C * ((b : ℝ) ^ ν) ^ (-θ)))

set_option maxHeartbeats 4000000 in
theorem eq9_dlaw_unifQUd (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : d = 2) : DlawUnifQUd b d := by
  refine regimeQU_mono (eq9_basic4QUd d) ?_
  rintro pr0 ⟨hE, ha1, ha2, hη, hη', hχ, hχ1⟩
  refine ⟨0.743, by norm_num, fun Nmax => ?_⟩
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

/-- `eq9_mixed_harm`, uniform form (`θ`, `ℓ1` before `P`). -/
def MixedHarmQUd (b d : ℕ) : Prop :=
    RegimeQU d (fun pr => ∃ θ : ℝ, 0 < θ ∧ ∃ ℓ1 : ℝ, 0 < ℓ1 ∧
      ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ1 → ∀ Nmax : ℕ, ForPU b d pr (fun _ cts => ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
        ∀ N ≤ Nmax, ∀ s : Sched (cts ν).H N, (cts ν).SchedOK s →
        ∀ l n : ℤ, 1 ≤ |l| → |l| ≤ ((cts ν).L ℓ : ℤ) ^ 100 → 1 ≤ |n| →
        |n| ≤ ((cts ν).L ℓ : ℤ) ^ 100 → ∀ v ∈ C2.endpts (cts ν) ℓ, ∀ ω : Fin N → Bool,
        (ω ≠ fun _ => false) → ∀ m : ℤ, m ≠ 0 → (|m| : ℝ) ≤ ((cts ν).Y : ℝ) ^ (0.001 : ℝ) →
          eq9_hsum (cts ν) s l n v ω m ≤ C * (cts ν).Xr ^ (-θ)))

set_option maxHeartbeats 4000000 in
theorem eq9_mixed_harmQUd (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : d = 2) : MixedHarmQUd b d := by
  obtain ⟨c1, hc1, H5⟩ := eq5quadQUd_holds b hb d hd
  refine regimeQU_mono (regimeQU_and (eq9_basic2QUd d)
    (regimeQU_and H5 (regimeQU_and (eq9_dlaw_unifQUd b hb d hd)
      (regimeQU_and (massQUd_holds b hb d hd) (lGrowthQU_holds b hb d (by omega)))))) ?_
  rintro pr0 ⟨⟨hη, hη', hχ, hχ1⟩, h5r, ⟨θu, hθu, hdu⟩, ⟨cm, hcm, hms⟩, hLg⟩
  obtain ⟨θY, hθY, HY0⟩ := hLg 1 one_pos
  obtain ⟨n2, H2⟩ := eq9_tend b hb (θY / 2) (by positivity) 2
  set θg : ℝ := min (c1 / 2) (θY / 4) with hθg
  have hθg0 : 0 < θg := lt_min (by positivity) (by positivity)
  have hθg1 : θg ≤ c1 / 2 := min_le_left _ _
  have hθg2 : θg ≤ θY / 4 := min_le_right _ _
  refine ⟨min (min θg θu) (θY / 2), lt_min (lt_min hθg0 hθu) (by positivity), 1 / 100000,
    by norm_num, fun ℓ hℓ hℓ' Nmax => ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨C5, hC5, ν5, H5'⟩ := h5r P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨Cu, hCu, νu, HU'⟩ := hdu Nmax P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨Cm, hCm, νm, Hm⟩ := hms P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨νY, HY⟩ := HY0 P hPd hlead CP hCP ν1 bands hbands
  subst hPd
  have hd : P.natDegree = 2 := hd
  set pr : Prm := withCP pr0 CP with hpr
  have hη : 0 < pr.η1 := hη
  have hη' : pr.η1 ≤ 1 / 1000 := hη'
  have hχ : 0 < pr.χ := hχ
  have hχ1 : pr.χ ≤ 1 := hχ1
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

set_option maxHeartbeats 4000000 in
theorem eq9_mixed_pathQUd (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : d = 2) :
    Eq9MixedPathQUd b d := by
  unfold Eq9MixedPathQUd Eq9BndQUd
  refine regimeQU_mono (regimeQU_and (eq9_mixed_harmQUd b hb d hd)
    (regimeQU_and (massQUd_holds b hb d hd) (lGrowthQU_holds b hb d (by omega)))) ?_
  rintro pr0 ⟨⟨θh, hθh, ℓ1, hℓ1, HH⟩, ⟨cm, hcm, hms⟩, hLg⟩
  obtain ⟨θY, hθY, HY0⟩ := hLg 1 one_pos
  obtain ⟨n2, H2⟩ := eq9_tend b hb (0.249 * θY) (by positivity) 16
  refine ⟨min θh (0.001 * θY), lt_min hθh (by positivity), ℓ1, hℓ1, fun ℓ hℓ hℓ' Nmax => ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨C, hC, νh, HC⟩ := HH ℓ hℓ hℓ' Nmax P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨Cm, hCm, νm, Hm⟩ := hms P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨νY, HY⟩ := HY0 P hPd hlead CP hCP ν1 bands hbands
  subst hPd
  have hd : P.natDegree = 2 := hd
  set pr : Prm := withCP pr0 CP with hpr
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

/-- **PROVED**: `Eq9MixedPathQUd b 2`. -/
theorem eq9MixedPathQU_holds (b : ℕ) (hb : 2 ≤ b) : Eq9MixedPathQUd b 2 :=
  eq9_mixed_pathQUd b hb 2 rfl

/-- **G2, degree 2 — PROVED**: for `b ≥ 2`, `γ` with `(b-1)γ ∉ ℤ`, `D`, the bound of
`H4.integers_quadratic` with the saving `c` chosen before the quadratic `P`. -/
theorem integers_quadratic_uniform (b : ℕ) (hb : 2 ≤ b) (γ : ℝ)
    (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ P : ℤ[X], P.natDegree = 2 → 0 < P.leadingCoeff →
      ∃ C : ℝ, ∃ ν₀ : ℕ, ∀ ν : ℕ, ν₀ ≤ ν → ∀ a a' : ℕ, b ^ ν ≤ a → a' ≤ 2 * b ^ ν →
      ∀ R : ℝ[X], R.natDegree ≤ D →
        ‖∑ n ∈ Ico a a', Spec.e (γ * (Spec.sb b (P.eval (n : ℤ)) : ℝ) + R.eval (n : ℝ))‖
          ≤ C * ((b : ℝ) ^ ν) ^ (1 - c) :=
  integers_quadratic_uniform_of_mixed b hb γ hγ D (eq9MixedPathQU_holds b hb)

/-- **PROVED**: the uniform dilated single estimate in degree 2 (port of
`H4.single_quad_of_claims`): `u₀` and the saving before `P`. -/
theorem single_quad_uniform_holds (b : ℕ) (hb : 2 ≤ b) (γ : ℝ)
    (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ) :
    ∃ u₀ : ℝ, 0 < u₀ ∧ ∃ c : ℝ, 0 < c ∧ ∀ P : ℤ[X], P.natDegree = 2 → 0 < P.leadingCoeff →
      H4.SingleEstDC b P γ u₀ c D :=
  single_quad_uniform_of_mixed b hb γ hγ D (eq9MixedPathQU_holds b hb)

end

end H4.IntQU

#print axioms H4.IntQU.eq5quadQUd_holds
#print axioms H4.IntQU.eq9_basic4QUd
#print axioms H4.IntQU.eq9_dlaw_unifQUd
#print axioms H4.IntQU.eq9_mixed_harmQUd
#print axioms H4.IntQU.eq9_mixed_pathQUd
#print axioms H4.IntQU.eq9MixedPathQU_holds
#print axioms H4.IntQU.integers_quadratic_uniform
#print axioms H4.IntQU.single_quad_uniform_holds
