import DigitSums.H4P.HL.E.T1P34Fin
import DigitSums.H4P.HL.E.T1CoreNodes

/-!
# T1P34 ([TZ18, Thm 2.6] in uniform form for the box duals of a polynomial family)

`tzU` : from `R9f.TZ18_Thm2_6T`, for `d, D' ≥ 1` and any `s_0` there is `D_thr` such that for
`m ≥ D_thr`, `1 ≤ k ≤ d`, `ε > 0` there are `K_t` and `A_thr` such that for `A_TZ ≥ A_thr` and
coefficient bounds `B ≤ A_TZ` there is one threshold `M_t` (uniform over the finitely many
families `P` with `PolyFamOK k d B P`) such that every averaged box dual
`E_{h ∈ [M]^{s_0}} 𝒟_{P(h)[-M,M]}(g)` on `ℤ/N_tℤ` (`M ≥ M_t`, `N_t ≥ M^d`) has an approximant
(`TZOut`) by at most `K_t` products of at most `K_t` duals `𝒟^m_{q[L]}`, `q ≤ A_TZ^m`,
`L = ⌊A_TZ^{-2m} M^k⌋`, with `L²` error `≤ ε`.
(`s_0` is padded to `s_0 + 1` variables since [TZ18, Thm 2.6] is stated for `r ≥ 1`.)
-/

open Finset MvPolynomial

namespace H4P.HL.E.T1Dens

open H4P.HL.E.R9f.CFZBox
open T1Core (aOf SOf hBox PolyFamOK)

/-- The output of [TZ18, Thm 2.6] as an `Approx`. -/
def TZOut (Nt m Kt : ℕ) [NeZero Nt] (qR : ℝ) (L : ℕ) (Gf : ZMod Nt → ℝ) (ε : ℝ)
    (A : Approx Nt m) : Prop :=
  A.nt ≤ Kt ∧ (∀ i, |A.cc i| ≤ 1) ∧ (∀ i, A.kk i ≤ Kt) ∧
    (∀ i j, ∃ (q : ℕ) (g : ZMod Nt → ℝ), 1 ≤ q ∧ (q : ℝ) ≤ qR ∧ (∀ y, |g y| ≤ 1) ∧
      A.D i j = UD.qL m q L g) ∧
    (∀ x, |A.ev x| ≤ 2) ∧ R9f.Prop34.L2 (fun x => Gf x - A.ev x) ≤ ε

theorem dI_nat (M : ℕ) : R9f.dI (-(M : ℝ)) M = Icc (-(M : ℤ)) M := by
  unfold R9f.dI; rw [Int.ceil_neg, Int.floor_natCast]

theorem nI_nat (M : ℕ) : R9f.nI (M : ℝ) = Icc (1 : ℤ) M := by
  unfold R9f.nI; rw [Int.floor_natCast]

theorem boxDualGen_update {N m : ℕ} (a : Fin m → ℤ) (S : Fin m → Finset ℤ)
    (g : (Fin m → Bool) → ZMod N → ℝ) (x : ZMod N) :
    boxDualGen a S (Function.update g (fun _ => false) (fun _ => 0)) x = boxDualGen a S g x := by
  unfold boxDualGen diffAvg
  refine avg_congr fun p _ => prod_congr rfl fun ω hω => ?_
  rw [Function.update_of_ne (mem_erase.1 hω).1]

/-- The input `F` of [TZ18, Thm 2.6] (with the padded family) is our averaged box dual. -/
theorem TZF_eq_AD {s0 D' : ℕ} (P : Fin D' → MvPolynomial (Fin s0) ℤ) (M : ℕ) (hM : 1 ≤ M)
    {Nt : ℕ} (g : (Fin D' → Bool) → ZMod Nt → ℝ) (x : ZMod Nt) :
    R9f.avg (Fintype.piFinset fun _ : Fin (s0 + 1) => R9f.nI (M : ℝ)) (fun h =>
      R9f.dualT (m := D') (fun j => eval h (rename Fin.castSucc (P j)))
        (fun _ => R9f.dI (-(M : ℝ)) M) (Function.update g (fun _ => false) (fun _ => 0)) x) =
      T1Core.Densify.AD (hBox s0 M) (aOf P) (SOf D' M) g x := by
  rw [nI_nat, dI_nat]
  have e : ∀ h : Fin (s0 + 1) → ℤ, R9f.dualT (m := D') (fun j => eval h (rename Fin.castSucc (P j)))
      (fun _ => Icc (-(M : ℤ)) M) (Function.update g (fun _ => false) (fun _ => 0)) x =
      boxDualGen (aOf P (h ∘ Fin.castSucc)) (SOf D' M) g x := by
    intro h
    rw [← boxDualGen_update]
    have : (fun j => eval h (rename Fin.castSucc (P j))) = aOf P (h ∘ Fin.castSucc) := by
      funext j; simp [aOf, eval_rename]
    rw [this]; rfl
  show avg (hBox (s0 + 1) M) _ = _
  simp_rw [e]
  unfold T1Core.Densify.AD
  exact avg_hBox_succ s0 M hM (fun h => boxDualGen (aOf P h) (SOf D' M) g x)

set_option maxHeartbeats 1600000 in
/-- **[TZ18, Thm 2.6], uniform form.** -/
theorem tzU (hTZ : R9f.TZ18_Thm2_6T) (d s0 D' : ℕ) (hd : 1 ≤ d) (hD' : 1 ≤ D') :
    ∃ Dthr : ℕ, ∀ m : ℕ, Dthr ≤ m → ∀ k : ℕ, 1 ≤ k → k ≤ d → ∀ ε : ℝ, 0 < ε →
    ∃ Kt : ℕ, 1 ≤ Kt ∧ ∃ Athr : ℝ, ∀ AT : ℝ, Athr ≤ AT → ∀ B : ℝ, B ≤ AT →
    ∃ Mt : ℝ, ∀ P : Fin D' → MvPolynomial (Fin s0) ℤ, PolyFamOK k d B P →
    ∀ M : ℕ, Mt ≤ M → ∀ (Nt : ℕ) [NeZero Nt], (M : ℝ) ^ d ≤ Nt →
    ∀ g : (Fin D' → Bool) → ZMod Nt → ℝ, (∀ ω, ω ≠ (fun _ => false) → ∀ y, |g ω y| ≤ 1) →
    ∃ A : Approx Nt m, TZOut Nt m Kt (AT ^ m) ⌊AT ^ (-(2 * (m : ℝ))) * (M : ℝ) ^ k⌋₊
      (T1Core.Densify.AD (hBox s0 M) (aOf P) (SOf D' M) g) ε A := by
  classical
  have hk : ∀ k : ℕ, ∃ Dk : ℕ, 1 ≤ k → k ≤ d → ∀ Dstar : ℕ, Dk ≤ Dstar → 1 ≤ Dstar →
      ∀ ε : ℝ, 0 < ε → ∃ Kthr : ℝ, ∀ K : ℝ, Kthr ≤ K → ∃ Athr : ℝ, ∀ A : ℝ, Athr ≤ A →
      ∀ P : Fin D' → MvPolynomial (Fin (s0 + 1)) ℤ, (∀ j, P j ≠ 0) →
        (∀ j, k - 1 ≤ (P j).totalDegree ∧ (P j).totalDegree ≤ d - 1) →
        (∀ j s, |((P j).coeff s : ℝ)| ≤ A) →
      ∃ Mthr : ℝ, ∀ M : ℝ, Mthr ≤ M → ∀ M₀ : ℝ, A⁻¹ * M ≤ M₀ → M₀ ≤ A * M →
      ∀ (N : ℕ) [NeZero N], A⁻¹ * M ^ d ≤ (N : ℝ) →
      ∀ f : (Fin D' → Bool) → ZMod N → ℝ, (∀ ω x, |f ω x| ≤ 1) →
        ∃ (kn : ℕ) (c : Fin kn → ℝ) (kk : Fin kn → ℕ) (q : (i : Fin kn) → Fin (kk i) → ℕ)
          (g : (i : Fin kn) → Fin (kk i) → ZMod N → ℝ),
          (kn : ℝ) ≤ K ∧ (∀ i, |c i| ≤ 1) ∧ (∀ i, (kk i : ℝ) ≤ K) ∧
          (∀ i j, 1 ≤ q i j ∧ (q i j : ℝ) ≤ A ^ Dstar) ∧ (∀ i j x, |g i j x| ≤ 1) ∧
          (let Ft : ZMod N → ℝ := fun x => ∑ i, c i * ∏ j, R9f.dual (m := Dstar)
              (fun _ => (q i j : ℤ)) (fun _ => R9f.nI (A ^ (-(2 * (Dstar : ℝ))) * M ^ k)) (g i j) x
          let F : ZMod N → ℝ := fun x =>
            R9f.avg (Fintype.piFinset fun _ : Fin (s0 + 1) => R9f.nI M₀) fun h =>
              R9f.dualT (m := D') (fun j => MvPolynomial.eval h (P j)) (fun _ => R9f.dI (-M) M) f x
          (∀ x, |Ft x| ≤ 2) ∧ R9f.L2 (fun x => F x - Ft x) ≤ ε) := by
    intro k
    by_cases hkk : 1 ≤ k ∧ k ≤ d
    · obtain ⟨Dk, hDk⟩ := hTZ d (s0 + 1) D' hd (by omega) hD' k hkk.1 hkk.2
      exact ⟨Dk, fun _ _ => hDk⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hkk⟩
  choose Dk hDk using hk
  refine ⟨1 + ∑ k ∈ range (d + 1), Dk k, fun m hm k hk1 hkd ε hε => ?_⟩
  have hDkm : Dk k ≤ m := by
    have := single_le_sum (f := Dk) (fun _ _ => Nat.zero_le _)
      (mem_range.2 (by omega : k < d + 1))
    omega
  obtain ⟨Kthr, hK⟩ := hDk k hk1 hkd m hDkm (by omega) ε hε
  set K : ℝ := max Kthr 1
  obtain ⟨Athr, hA⟩ := hK K (le_max_left _ _)
  have hKt : (1 : ℝ) ≤ K := le_max_right _ _
  refine ⟨⌈K⌉₊, Nat.one_le_iff_ne_zero.2 (by
    have := Nat.le_ceil K; intro h0; rw [h0] at this; push_cast at this; linarith),
    max Athr 1, fun AT hAT B hB => ?_⟩
  have hAT1 : 1 ≤ AT := le_trans (le_max_right _ _) hAT
  have hAT0 : 0 < AT := by linarith
  -- the finite set of families
  have hfin : {P : Fin D' → MvPolynomial (Fin s0) ℤ | PolyFamOK k d B P}.Finite :=
    (polySet_finite s0 D' (d - 1) B).subset fun P hP => fun i => ⟨(hP.2.1 i).2, hP.2.2 i⟩
  obtain ⟨t, ht0, ht⟩ := exists_uniform_threshold hfin _ (fun P hP => by
    obtain ⟨hne, hdeg, hcoef⟩ := hP
    have hB0 : 0 ≤ B := (abs_nonneg _).trans (hcoef ⟨0, hD'⟩ 0)
    exact hA AT (le_trans (le_max_left _ _) hAT) (fun j => rename Fin.castSucc (P j))
      (fun j h0 => hne j (rename_injective _ (Fin.castSucc_injective _)
        (h0.trans (map_zero _).symm)))
      (fun j => by rw [totalDegree_rename_castSucc]; exact hdeg j)
      (fun j s => (coeff_rename_abs_le _ (Fin.castSucc_injective _) _ hB0 (hcoef j) s).trans hB))
  refine ⟨max t 1, fun P hP M hM Nt _ hMN g hg => ?_⟩
  have hM1 : 1 ≤ M := by exact_mod_cast (le_max_right _ _).trans hM
  have hMr : (0 : ℝ) ≤ M := by positivity
  obtain ⟨kn, c, kk, q, g', hkn, hc, hkk, hq, hg', hFt, hL2⟩ :=
    ht P hP M ((le_max_left _ _).trans hM) M
      (by rw [inv_mul_le_iff₀ hAT0]; nlinarith) (by nlinarith) Nt
      (by
        refine le_trans ?_ hMN
        rw [inv_mul_le_iff₀ hAT0]
        have : (0 : ℝ) ≤ (M : ℝ) ^ d := by positivity
        nlinarith)
      (Function.update g (fun _ => false) (fun _ => 0)) (fun ω x => by
        by_cases hω : ω = fun _ => false
        · subst hω; simp
        · rw [Function.update_of_ne hω]; exact hg ω hω x)
  set L : ℕ := ⌊AT ^ (-(2 * (m : ℝ))) * (M : ℝ) ^ k⌋₊
  have hLr : 0 ≤ AT ^ (-(2 * (m : ℝ))) * (M : ℝ) ^ k := by positivity
  let A : Approx Nt m := ⟨kn, c, kk, fun i j => UD.qL m (q i j) L (g' i j)⟩
  have hev : ∀ x, A.ev x = ∑ i, c i * ∏ j, R9f.dual (m := m)
      (fun _ => (q i j : ℤ)) (fun _ => R9f.nI (AT ^ (-(2 * (m : ℝ))) * M ^ k)) (g' i j) x := by
    intro x
    show ∑ i, c i * ∏ j, (UD.qL m (q i j) L (g' i j)).ev x = _
    refine sum_congr rfl fun i _ => congrArg (c i * ·) (prod_congr rfl fun j _ => ?_)
    show gDual (ThL m L) (VqL ((q i j : ℕ) : ℤ)) (fun _ => g' i j) x = _
    rw [dual_eq_gDual _ _ hLr]
  refine ⟨A, ?_, hc, ?_, fun i j => ⟨q i j, g' i j, (hq i j).1, (hq i j).2,
    fun y => hg' i j y, rfl⟩, fun x => by rw [hev]; exact hFt x, ?_⟩
  · have : (kn : ℝ) ≤ ⌈K⌉₊ := hkn.trans (Nat.le_ceil K)
    exact_mod_cast this
  · intro i
    have : (kk i : ℝ) ≤ ⌈K⌉₊ := (hkk i).trans (Nat.le_ceil K)
    exact_mod_cast this
  · have e : (fun x => T1Core.Densify.AD (hBox s0 M) (aOf P) (SOf D' M) g x - A.ev x) =
        fun x => R9f.avg (Fintype.piFinset fun _ : Fin (s0 + 1) => R9f.nI (M : ℝ)) (fun h =>
          R9f.dualT (m := D') (fun j => eval h (rename Fin.castSucc (P j)))
            (fun _ => R9f.dI (-(M : ℝ)) M) (Function.update g (fun _ => false) (fun _ => 0)) x) -
          ∑ i, c i * ∏ j, R9f.dual (m := m)
            (fun _ => (q i j : ℤ)) (fun _ => R9f.nI (AT ^ (-(2 * (m : ℝ))) * M ^ k)) (g' i j) x := by
      funext x; rw [TZF_eq_AD P M hM1 g x, hev]
    rw [e]
    exact hL2

end H4P.HL.E.T1Dens
