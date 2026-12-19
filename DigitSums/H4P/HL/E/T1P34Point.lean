import DigitSums.H4P.HL.E.T1P34Dom

/-!
# T1P34 (one point of `Prop34Node`): `|E_{n ∈ [N_*]} (μ - 1) ∏ c_l| ≤ 16 B + 6 L/N_*`

At one point, with `MajorantM4` (accuracy `ε`, `PtHyp`), the [TZ18, Thm 2.6] approximants of the
box duals of `P` (`TZOut`), and the size relations between `L_min`, `L_3`, `L_TZ`, `q`'s:
for `c_1, …, c_{k'}` each a `U¹_{q[L_3]}` dual or an averaged box dual of `P`,
`|E_{n ∈ [N]} (μ(n) - 1) ∏_l c_l(n)| ≤ 16 B + 6 L_min / N` where `B` is the bound of
`point_gen` with `K'' = k' + 1` factors (the extra factor is the smoothed cutoff `1_{[N]}`).
-/

open Finset MvPolynomial
open H4P.SpecHL H4P.HL2a H4P.HL H4P.HL.C3 H4P.HL.D.R15 H4P.HL.D.R8 H4P.HL.E.R9

namespace H4P.HL.E.T1Dens

open H4P.HL.E.R9f.CFZBox
open T1Core (aOf SOf hBox)

/-- The bound of `point_gen`. -/
noncomputable def BdGen (K'' Kt m D' : ℕ) (Qb T Lmin ε εa : ℝ) : ℝ :=
  (Kt : ℝ) ^ K'' * ((K'' * Kt : ℕ) * (2 * m * Qb * T / Lmin) * 3 + betaB m D' ε) +
    (∑ l : Fin K'', (2 : ℝ) ^ l.val) * Real.sqrt 3 *
      Real.sqrt (d12 Kt (2 * m * Qb * T / Lmin) (betaB m D' ε) + 2 * εa ^ 2)

theorem L2_self_sub {N : ℕ} [NeZero N] (G : ZMod N → ℝ) :
    R9f.Prop34.L2 (fun x => G x - G x) = 0 := by
  unfold R9f.Prop34.L2; simp [R9f.Prop34.avg]

set_option maxHeartbeats 2000000 in
/-- **One point of `Prop34Node`.** -/
theorem point_main {d : ℕ} {Lmax Cc : ℝ} {χ : ℝ → ℝ} {w : ℕ} {Rr : ℝ} {b r j : ℕ} {y u : ℤ}
    {Nt : ℕ} [NeZero Nt] {Hr AC ε : ℝ} {m s0 D' : ℕ} {P : Fin D' → MvPolynomial (Fin s0) ℤ}
    {T M : ℕ} {Qb B0 : ℝ}
    (h : PtHyp d Lmax Cc χ w Rr b r j y u Nt Hr AC ε m s0 D' P T M Qb B0) (hε1 : ε ≤ 1)
    (N : ℕ) (hN1 : 1 ≤ N) (hNt8 : 8 * N < Nt) (hNt16 : Nt ≤ 16 * N)
    {Lmin L3v Ltz qm Kt : ℕ} (hLmin : 1 ≤ Lmin) (hLminN : Lmin ≤ N) (hLminHr : Hr ≤ Lmin)
    (hL3 : Lmin ≤ L3v) (hLtz : Lmin ≤ Ltz) (hqm : 1 ≤ qm) (hKt : 1 ≤ Kt)
    {qMaxR qR εa : ℝ} (hεa : 0 ≤ εa)
    (hqU : ∀ q : ℕ, (q : ℝ) ≤ qMaxR → q ≤ qm) (hqR : ∀ q : ℕ, (q : ℝ) ≤ qR → q ≤ qm)
    {k' : ℕ} (hQb : ((qm ^ ((k' + 1 + 2) * Kt) : ℕ) : ℝ) ≤ Qb)
    (hTZ : ∀ g : (Fin D' → Bool) → ZMod Nt → ℝ,
      (∀ ω, ω ≠ (fun _ => false) → ∀ y, |g ω y| ≤ 1) →
      ∃ A : Approx Nt m, TZOut Nt m Kt qR Ltz
        (T1Core.Densify.AD (hBox s0 M) (aOf P) (SOf D' M) g) εa A)
    (c : Fin k' → ℤ → ℝ)
    (hc : ∀ l, (∃ (q : ℕ) (s : ℤ → ℝ), 1 ≤ q ∧ (q : ℝ) ≤ qMaxR ∧ (∀ x, |s x| ≤ 1) ∧
        c l = u1Dual N q L3v s) ∨ c l ∈ T1Core.boxDualFam Nt P M) :
    |EN N (fun n => (mT χ w Rr (bJ b r j) y u Nt (n : ZMod Nt) - 1) * ∏ l, c l n)| ≤
      16 * BdGen (k' + 1) Kt m D' Qb T Lmin ε εa + 6 * Lmin / N := by
  classical
  have hNNt : N < Nt := by omega
  set ν := mT χ w Rr (bJ b r j) y u Nt
  -- representations of the factors
  have hrep : ∀ l, ∃ (G' : ZMod Nt → ℝ) (A : Approx Nt m),
      (∀ n ∈ Icc (1 : ℤ) N, c l n = G' (n : ZMod Nt)) ∧ (∀ z, |G' z| ≤ 1) ∧
      A.Good T Lmin qm Kt ∧ (∀ x, |A.ev x| ≤ 2) ∧
      R9f.Prop34.L2 (fun x => G' x - A.ev x) ≤ εa ∧
      ((∀ x, G' x = A.ev x) ∨
        ∃ g : (Fin D' → Bool) → ZMod Nt → ℝ, (∀ ω, ω ≠ (fun _ => false) → ∀ y, |g ω y| ≤ 1) ∧
          ∀ x, G' x = T1Core.Densify.AD (hBox s0 M) (aOf P) (SOf D' M) g x) := by
    intro l
    rcases hc l with ⟨q, s, hq1, hqM, hs, hcl⟩ | ⟨g, hg, hcl⟩
    · set U := UD.U1 m q L3v (sU1 N q L3v Nt s)
      have hU : U.Good T := UD.good_U1 m q L3v T _ (abs_sU1_le s hs) hq1 (by omega)
      refine ⟨U.ev, Approx.single U, fun n hn => ?_, fun z => UD.abs_ev_le hU z,
        Approx.single_good hU hL3 (hqU q hqM) hKt, fun x => ?_, ?_, Or.inl fun x => ?_⟩
      · rw [hcl]; exact u1Dual_eq h.hm (by omega) hNNt s n hn
      · rw [Approx.single_ev]; exact (UD.abs_ev_le hU x).trans (by norm_num)
      · have e : (fun x => U.ev x - (Approx.single U).ev x) = fun x => U.ev x - U.ev x := by
          funext x; rw [Approx.single_ev]
        rw [e, L2_self_sub]; exact hεa
      · rw [Approx.single_ev]
    · obtain ⟨A, hAn, hAc, hAk, hAD, hAev, hAL2⟩ := hTZ g hg
      refine ⟨T1Core.Densify.AD (hBox s0 M) (aOf P) (SOf D' M) g, A, fun n _ => by rw [hcl],
        fun z => T1Core.abs_AD_le_one _ _ _ g hg z, ⟨hAn, hAc, hAk, fun i jj => ?_⟩, hAev, hAL2,
        Or.inr ⟨g, hg, fun x => rfl⟩⟩
      obtain ⟨q, g', hq1, hqR', hg', hD⟩ := hAD i jj
      rw [hD]
      exact ⟨UD.good_qL m q Ltz T g' hg' hq1 (by omega), hLtz, hqR q hqR'⟩
  choose G' A hGc hG1 hAg hA2 hAL hAcase using hrep
  -- the cutoff
  set S := smoothInd Nt N m Lmin
  have hSg : S.Good T := UD.good_U1 m 1 Lmin T _ (fun z => abs_indZ_le _ _ z) le_rfl hLmin
  set GG : Fin (k' + 1) → ZMod Nt → ℝ := Fin.cons S.ev G'
  set AA : Fin (k' + 1) → Approx Nt m := Fin.cons (Approx.single S) A
  have hpg := point_gen h GG AA (Lmin := Lmin) (qm := qm) (Kt := Kt)
    (fun l => Fin.cases (Approx.single_good hSg le_rfl hqm hKt) (fun l => hAg l) l) hLmin hqm hQb
    (fun l x => Fin.cases (UD.abs_ev_le hSg x) (fun l => hG1 l x) l)
    (fun l x => Fin.cases (by
      show |(Approx.single S).ev x| ≤ 2
      rw [Approx.single_ev]; exact (UD.abs_ev_le hSg x).trans (by norm_num)) (fun l => hA2 l x) l)
    (εa := εa)
    (fun l => Fin.cases (by
      show R9f.Prop34.L2 (fun x => S.ev x - (Approx.single S).ev x) ≤ εa
      have e : (fun x => S.ev x - (Approx.single S).ev x) = fun x => S.ev x - S.ev x := by
        funext x; rw [Approx.single_ev]
      rw [e, L2_self_sub]; exact hεa) (fun l => hAL l) l)
    (fun l => Fin.cases (Or.inl fun x => by
      show S.ev x = (Approx.single S).ev x
      rw [Approx.single_ev]) (fun l => hAcase l) l)
  -- transfer to `ℤ/N_tℤ`
  set ψ : ZMod Nt → ℝ := fun z => (ν z - 1) * ∏ l, G' l z
  have hEN := EN_eq_avg N hNNt hN1 (fun n => (ν (n : ZMod Nt) - 1) * ∏ l, c l n) ψ
    (fun n hn => by
      show (ν (n : ZMod Nt) - 1) * ∏ l, c l n = (ν (n : ZMod Nt) - 1) * ∏ l, G' l (n : ZMod Nt)
      congr 1; exact prod_congr rfl fun l _ => hGc l n hn)
  rw [hEN]
  have hsplit : avg univ (fun z => indZ Nt (Icc (1 : ℤ) N) z * ψ z) =
      avg univ (fun z => (ν z - 1) * ∏ l, GG l z) +
        avg univ (fun z => (indZ Nt (Icc (1 : ℤ) N) z - S.ev z) * ψ z) := by
    rw [← avg_add]
    refine avg_congr fun z _ => ?_
    simp only [GG, ψ, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    ring
  rw [hsplit]
  have hψ : ∀ z, |ψ z| ≤ ν z + 1 := by
    intro z
    simp only [ψ]
    rw [abs_mul]
    have h1 : |∏ l, G' l z| ≤ 1 := by
      rw [abs_prod]; exact prod_le_one₀ (fun _ _ => abs_nonneg _) fun l _ => hG1 l z
    have h2 : |ν z - 1| ≤ ν z + 1 := by
      have := h.hνpos z; rw [abs_le]; constructor <;> linarith
    calc |ν z - 1| * |∏ l, G' l z| ≤ (ν z + 1) * 1 :=
          mul_le_mul h2 h1 (abs_nonneg _) (by linarith [h.hνpos z])
      _ = ν z + 1 := mul_one _
  have hstrip : |avg univ (fun z => (indZ Nt (Icc (1 : ℤ) N) z - S.ev z) * ψ z)| ≤
      2 * ((2 + ε) * Lmin / Nt) := by
    refine (R9f.CFZBox.abs_avg_le _ _).trans ?_
    have hpt : ∀ z, |(indZ Nt (Icc (1 : ℤ) N) z - S.ev z) * ψ z| ≤
        indZ Nt (Icc (1 : ℤ) Lmin) z * (ν z + 1) +
          indZ Nt (Icc ((N : ℤ) + 1) (N + Lmin)) z * (ν z + 1) := by
      intro z
      rw [abs_mul, ← add_mul]
      exact mul_le_mul (abs_ind_sub_smooth_le h.hm hLmin (by omega) z) (hψ z) (abs_nonneg _)
        (add_nonneg (indZ_nonneg _ _ _) (indZ_nonneg _ _ _))
    refine (avg_le_avg fun z _ => hpt z).trans ?_
    rw [avg_add]
    have hL1 : (1 : ℝ) ≤ Lmax := pow_two_le_of (Nat.zero_le _) h.hL |>.trans' (by simp)
    have hC1 : (1 : ℝ) ≤ Cc := by
      have := h.hσC; have : (0 : ℝ) ≤ ((s0 + s0 + 2 * (m + (D' + D')) : ℕ) : ℝ) := by positivity
      linarith
    have hcard1 : (#(Icc (1 : ℤ) Lmin) : ℝ) = Lmin := by simp
    have hcard2 : (#(Icc ((N : ℤ) + 1) (N + Lmin)) : ℝ) = Lmin := by
      rw [Int.card_Icc]; push_cast
      rw [show ((N : ℤ) + Lmin + 1 - (N + 1)) = Lmin by ring]; simp
    have s1 := strip_bound h.hM h.hj hL1 hC1 h.AC_nonneg h.hNt 1 Lmin (N + Lmin) (by omega)
      (fun x hx => by rw [mem_Icc] at hx ⊢; push_cast; omega) (by rw [hcard1]; exact hLminHr)
      (by exact_mod_cast hLmin)
    have s2 := strip_bound h.hM h.hj hL1 hC1 h.AC_nonneg h.hNt ((N : ℤ) + 1) (N + Lmin)
      (N + Lmin) (by omega) (fun x hx => by rw [mem_Icc] at hx ⊢; push_cast; omega)
      (by rw [hcard2]; exact hLminHr) (by omega)
    rw [hcard1] at s1; rw [hcard2] at s2
    linarith
  have hNtN : (Nt : ℝ) / N ≤ 16 := by
    rw [div_le_iff₀ (by exact_mod_cast hN1)]; exact_mod_cast hNt16
  have hNt0 : (0 : ℝ) < Nt := by exact_mod_cast (by omega : 0 < Nt)
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < Nt / N)]
  have hB : |avg univ (fun z => (ν z - 1) * ∏ l, GG l z) +
      avg univ (fun z => (indZ Nt (Icc (1 : ℤ) N) z - S.ev z) * ψ z)| ≤
      BdGen (k' + 1) Kt m D' Qb T Lmin ε εa + 2 * ((2 + ε) * Lmin / Nt) :=
    (abs_add_le _ _).trans (add_le_add hpg hstrip)
  have hBd0 : 0 ≤ BdGen (k' + 1) Kt m D' Qb T Lmin ε εa := (abs_nonneg _).trans hpg
  calc (Nt : ℝ) / N * |avg univ (fun z => (ν z - 1) * ∏ l, GG l z) +
        avg univ (fun z => (indZ Nt (Icc (1 : ℤ) N) z - S.ev z) * ψ z)|
      ≤ (Nt : ℝ) / N * (BdGen (k' + 1) Kt m D' Qb T Lmin ε εa + 2 * ((2 + ε) * Lmin / Nt)) :=
        mul_le_mul_of_nonneg_left hB (by positivity)
    _ = (Nt : ℝ) / N * BdGen (k' + 1) Kt m D' Qb T Lmin ε εa + 2 * (2 + ε) * Lmin / N := by
        field_simp
    _ ≤ 16 * BdGen (k' + 1) Kt m D' Qb T Lmin ε εa + 6 * Lmin / N := by
        refine add_le_add (mul_le_mul_of_nonneg_right hNtN hBd0) ?_
        rw [div_le_div_iff_of_pos_right hN0]
        have : (0 : ℝ) ≤ Lmin := by positivity
        nlinarith

end H4P.HL.E.T1Dens
