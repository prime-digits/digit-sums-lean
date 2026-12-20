import Mathlib
import DigitSums.H4.IntPQUniformStab
import DigitSums.H4.IntPUniformGuard
import DigitSums.H4.IntPQC_guard

/-!
# G2 pairs `d = 2`: `claimPQ_guard` with the savings chosen before `P`

Port of `claimPQ_guard_of`: `c40 = 1`; for `c4 < 1` the saving `min (min c4 τ) (min c_m c_2)`,
with `τ` from `H4.IntPU.guard_boxcountPU` (degree-generic, `τ` before `P` and `C_P`), `c_m`
from `MassPQU`, `c_2` from `StabilityPQU`; the guard margin `ε = χ^{2H_max+1} η₁` uses the
`C_P`-free band bound `H_max = ⌈4(3d+2)/Δ⌉`.
-/

open Finset Polynomial
open scoped Classical
set_option linter.unusedVariables false

namespace H4.IntPQU

open H4.Int H4.IntPQ H4.IntPU
open H4.IntP hiding claimP_eq4_Ico_sum claimP_eq4_R3 claimP_eq4_Xi claimP_eq4_e1 claimP_eq4_e2 claimP_eq4_e3 claimP_eq4_e4 claimP_eq4_hasse_eval claimP_eq4_kbox_card claimP_eq4_mono claimP_eq4_pc claimP_eq4_sum_pi5
open H4.IntQ (muQ BexQ)
noncomputable section

/-- `claimPQ_guard`, uniform form: `c40` and, for each `c4 < c40`, the saving before `P`. -/
def GuardPQU (b d : ℕ) (u : ℝ) : Prop :=
  PRegimeQU d (fun pp => ∃ c40 : ℝ, 0 < c40 ∧ ∀ c4 : ℝ, 0 < c4 → c4 < c40 → ∃ c : ℝ, 0 < c ∧
    ForPPU b d u pp (fun P pcs => ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b u ν K →
        ∀ ii : Bool, ∀ l : ℕ, (1.79 : ℝ) * ν ≤ l →
          (l : ℝ) + (pcs ν K).base.wd ((pcs ν K).H - 1) ≤ (pcs ν K).top →
          ∑ k1 ∈ (pcs ν K).kbox, ∑ k2 ∈ (pcs ν K).kbox, ∑ x ∈ Finset.range (pcs ν K).xN,
            ∑ M ∈ Q2.Mset (pcs ν K), Q2.jw (pcs ν K) x M k1 k2 *
            ((((pcs ν K).base.ubox ×ˢ Finset.range (pcs ν K).base.Y).filter (fun uy =>
              dist1 ((((Pk P (kOf k1 k2 ii)).eval ((pcs ν K).base.pos x M uy.1 uy.2) : ℤ) : ℝ) /
                (b : ℝ) ^ l) ≤ ((b : ℝ) ^ ν) ^ (-c4))).card : ℝ) /
              ((∏ h : Fin (pcs ν K).H, ((pcs ν K).base.R h : ℝ)) * (pcs ν K).base.Y)
          ≤ C * ((b : ℝ) ^ ν) ^ (-c)))

set_option maxHeartbeats 4000000 in
/-- **PROVED**: `GuardPQU` (proof of `claimPQ_guard_of`, savings before `P`). -/
theorem guardPQU_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd2 : d = 2) (u : ℝ) (hu : 0 < u) :
    GuardPQU b d u := by
  have hms := pregimeQU_and (massPQU_holds b hb d hd2 u hu) (stabilityPQU_holds b hb d hd2 u hu)
  intro m E hE a0 c0 l' ha hc0
  obtain ⟨k0, hk⟩ := hms m E hE a0 c0 l' ha hc0
  refine ⟨k0, fun k hk1 hk2 => ?_⟩
  obtain ⟨η0, hη0, H⟩ := hk k hk1 hk2
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hE.1
  have hd0 : (0 : ℝ) < d := by rw [hd2]; norm_num
  set Δk : ℝ := 2 * lam d / (m : ℝ) ^ k with hΔk
  have hΔk0 : 0 < Δk := by rw [hΔk]; unfold lam; positivity
  refine ⟨min η0 (min (1 / 2) (Δk / 10)), lt_min hη0 (lt_min (by norm_num) (by positivity)),
    fun η1 hη1 hη1' => ?_⟩
  obtain ⟨χ0, hχ0, G⟩ := H η1 hη1 (lt_of_lt_of_le hη1' (min_le_left _ _))
  have hη1Δ : η1 ≤ Δk / 10 :=
    (lt_of_lt_of_le hη1' (le_trans (min_le_right _ _) (min_le_right _ _))).le
  refine ⟨min χ0 1, lt_min hχ0 one_pos, fun χ hχ hχ' => ?_⟩
  obtain ⟨⟨cm, hcm, Gm⟩, ⟨c2, hc2, Gs⟩⟩ := G χ hχ (lt_of_lt_of_le hχ' (min_le_left _ _))
  have hχ1 : χ ≤ 1 := (lt_of_lt_of_le hχ' (min_le_right _ _)).le
  set Hmax : ℕ := ⌈4 * (3 * (d : ℝ) + 2) / Δk⌉₊ with hHmax
  set ε : ℝ := χ * χ ^ (2 * Hmax) * η1 with hε
  have hε0 : 0 < ε := by positivity
  obtain ⟨τ, hτ, Hg0⟩ := guard_boxcountPU b hb d (by omega) ε hε0 u hu
  refine ⟨1, one_pos, fun c4 hc4 _ => ?_⟩
  set c : ℝ := min (min c4 τ) (min cm c2) with hc
  have hc0' : 0 < c := lt_min (lt_min hc4 hτ) (lt_min hcm hc2)
  refine ⟨c, hc0', ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  subst hPd
  have hd : P.natDegree = 2 := hd2
  obtain ⟨Cm, hCm, νm, Hm⟩ := Gm P rfl hlead CP hCP ν1 bands hbands
  obtain ⟨C2, hC2, νs, Hs⟩ := Gs P rfl hlead CP hCP ν1 bands hbands
  dsimp (config := { zeta := false, beta := false }) only [pwithCP] at hbands Hm Hs ⊢
  set pp : PPrm := ⟨m, E, a0, k, CP, η1, χ⟩ with hpp
  have hDl : ∀ ν K, Dl P.natDegree (pp.at b ν K) = Δk := fun ν K => rfl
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
        Δk * ν / 4 ≤ ((bands ν K).top h : ℝ) - (bands ν K).bot h :=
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
    have key : ((bands ν K).H : ℝ) * (Δk * ν) ≤ 4 * ((3 * (P.natDegree : ℝ) + 2) * ν) := by
      nlinarith
    have hle : ((bands ν K).H : ℝ) ≤ 4 * (3 * (P.natDegree : ℝ) + 2) / Δk := by
      rw [le_div_iff₀ hΔk0]
      have hν0 : (0 : ℝ) < ν := by linarith
      nlinarith
    exact Nat.cast_le.1 (hle.trans (Nat.le_ceil _))
  obtain ⟨Cg, hCg, νg, Hg⟩ := Hg0 P rfl hlead (CP + 1)
  refine ⟨2 + Cg + Cm + C2, by positivity,
    max (max ν1 (CP + 1)) (max νg (max νm νs)), fun ν hν K hK ii l hl1 hl2 => ?_⟩
  have hν1 : ν1 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hν
  have hνCP : CP + 1 ≤ ν :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hν
  have hνg : νg ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν
  have hνm : νm ≤ ν :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hν
  have hνs : νs ≤ ν :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hν
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  set X : ℝ := (b : ℝ) ^ ν with hX
  have hX1 : 1 ≤ X := one_le_pow₀ hb1.le
  have hX0 : 0 < X := by linarith
  have hK1 : 1 ≤ K := Kok_one_le hb hu hK
  set pc : PCtx := ⟨b, P, pp.at b ν K, ν, K, bands ν K⟩ with hpc
  -- box coordinates within the stability range
  have hRb : ∀ h : ℕ, (pc.base.R h : ℝ) ≤ X ^ (Δk / 10) := by
    intro h
    have hηh : pc.base.η h ≤ Δk / 10 := by
      show χ ^ (2 * h) * η1 ≤ Δk / 10
      have : χ ^ (2 * h) ≤ 1 := pow_le_one₀ hχ.le hχ1
      nlinarith
    calc (pc.base.R h : ℝ) ≤ X ^ pc.base.η h := Nat.floor_le (Real.rpow_nonneg hX0.le _)
      _ ≤ X ^ (Δk / 10) := Real.rpow_le_rpow_of_exponent_le hX1 hηh
  have hstab : ∀ uu ∈ pc.base.ubox, ∀ y < pc.base.Y, ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox,
      ∑ x ∈ Ico (-(pc.Xn : ℤ)) (pc.xN + pc.Xn), ∑ M ∈ (Q2.Mset pc),
      |Q2.Wext pc 1 (pc.base.pos x M uu y) M k1 k2 - Q2.Wext pc 1 x M k1 k2| / Q2.Z pc 1 /
        ((pc.xN : ℝ) * (Q2.Mset pc).card * (pc.K : ℝ) ^ 2) ≤ C2 * X ^ (-c2) := by
    intro uu huu y hy
    rw [Ctx.ubox, Fintype.mem_piFinset] at huu
    refine Hs ν hνs K hK (fun h _ _ _ => (uu h : ℤ)) (fun _ _ _ => (y : ℤ))
      (fun h _ _ _ => ?_) (fun _ _ _ => ?_)
    · have h1 : ((uu h : ℤ) : ℝ) ≤ pc.base.R h := by
        have := Finset.mem_range.1 (huu h)
        exact_mod_cast this.le
      rw [abs_of_nonneg (by positivity)]
      exact h1.trans (hRb h)
    · have h1 : ((y : ℤ) : ℝ) ≤ pc.base.Y := by exact_mod_cast hy.le
      rw [abs_of_nonneg (by positivity)]
      exact h1.trans (hRb _)
  have hmass := (Hm ν hνm K hK).2
  -- the lower edge is at distance `≥ εν` below the top
  have hHν : (bands ν K).H ≤ Hmax := hHb ν hν1 hνCP K hK
  have hwd : ε * ν ≤ pc.base.wd (pc.H - 1) := by
    show χ * χ ^ (2 * Hmax) * η1 * ν ≤ χ * (χ ^ (2 * ((bands ν K).H - 1)) * η1) * ν
    have : χ ^ (2 * Hmax) ≤ χ ^ (2 * ((bands ν K).H - 1)) :=
      pow_le_pow_of_le_one hχ.le hχ1 (by omega)
    have hνr : (0 : ℝ) ≤ ν := by positivity
    have := mul_le_mul_of_nonneg_left this hχ.le
    have := mul_le_mul_of_nonneg_right this hη1.le
    have := mul_le_mul_of_nonneg_right this hνr
    nlinarith
  have hl1' : (ν : ℝ) ≤ l := by
    have : (0 : ℝ) ≤ ν := by positivity
    linarith
  obtain ⟨ht0, -⟩ := tv_bounds hb (by omega) hK1 hK.2
  have htop := H4.IntP.claimP_guard_top b ν K l CP P.natDegree hb (by omega) hK1 ε ht0 (by
    have h2 : (l : ℝ) + pc.base.wd (pc.H - 1) ≤ pc.top := hl2
    have h3 : (pc.top : ℝ) = (⌈(P.natDegree : ℝ) * (1 + tv b ν K) * ν⌉₊ : ℝ) + CP := by
      show ((topP P.natDegree ν (tv b ν K) CP : ℕ) : ℝ) = _
      unfold topP; push_cast; ring
    linarith)
  have hθ0 : (0 : ℝ) ≤ X ^ (-c4) := by positivity
  have hbox := Hg ν hνg K hK.1 l hl1' (by
    have : (b : ℝ) ^ (CP + 1) * ((b : ℝ) ^ ν) ^ P.natDegree * (K : ℝ) ^ P.natDegree =
      (b : ℝ) ^ (CP + 1) * ((b : ℝ) ^ ν) ^ P.natDegree * (K : ℝ) ^ P.natDegree := rfl
    exact htop) (X ^ (-c4)) hθ0
  have hkc : pc.kbox.card = K := by
    show (Finset.Ico K (2 * K)).card = K
    simp; omega
  have hred : ∀ f : ℕ → ℝ, ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, f (kOf k1 k2 ii) =
      K * ∑ k ∈ pc.kbox, f k := by
    intro f
    cases ii
    · simp only [kOf, Bool.false_eq_true, if_false, Finset.sum_const, hkc, nsmul_eq_mul]
      rw [Finset.mul_sum]
    · simp only [kOf, if_true]
      rw [Finset.sum_const, hkc, nsmul_eq_mul]
  have hxN : (pc.xN : ℝ) = 4 * b * X := by
    show ((4 * b * b ^ ν : ℕ) : ℝ) = _
    push_cast; rfl
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK1
  have hcount : ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, (((range pc.xN).filter (fun n : ℕ =>
      dist1 ((((Pk pc.P (kOf k1 k2 ii)).eval (n : ℤ) : ℤ) : ℝ) / (pc.b : ℝ) ^ l) ≤ X ^ (-c4))).card : ℝ) *
        ((pc.xN : ℝ) * (pc.K : ℝ) ^ 2)⁻¹ ≤ 2 * X ^ (-c4) + Cg * X ^ (-τ) := by
    rw [hred (fun k => (((range pc.xN).filter (fun n : ℕ =>
      dist1 ((((Pk pc.P k).eval (n : ℤ) : ℤ) : ℝ) / (pc.b : ℝ) ^ l) ≤ X ^ (-c4))).card : ℝ) *
        ((pc.xN : ℝ) * (pc.K : ℝ) ^ 2)⁻¹), ← Finset.sum_mul]
    have hb' : ∑ k ∈ pc.kbox, (((range pc.xN).filter (fun n : ℕ =>
      dist1 ((((Pk pc.P k).eval (n : ℤ) : ℤ) : ℝ) / (pc.b : ℝ) ^ l) ≤ X ^ (-c4))).card : ℝ)
        ≤ K * (4 * b * X) * (2 * X ^ (-c4) + Cg * X ^ (-τ)) := hbox
    have hKK : (pc.K : ℝ) = K := rfl
    have key : ∀ S A : ℝ, S ≤ K * (4 * b * X) * A →
        (K : ℝ) * (S * ((4 * b * X) * (K : ℝ) ^ 2)⁻¹) ≤ A := by
      intro S A h
      have hN : (0 : ℝ) < 4 * b * X := by positivity
      have e : (K : ℝ) * (S * ((4 * b * X) * (K : ℝ) ^ 2)⁻¹) = S / ((4 * b * X) * K) := by
        field_simp
      rw [e, div_le_iff₀ (by positivity)]
      calc S ≤ K * (4 * b * X) * A := h
        _ = A * ((4 * b * X) * K) := by ring
    rw [hxN, hKK]
    exact key _ _ hb'
  have hmain := claimPQ_guard_main pc ii l (X ^ (-c4)) (Cm * X ^ (-cm)) (C2 * X ^ (-c2))
    (2 * X ^ (-c4) + Cg * X ^ (-τ)) hmass hstab hcount (by positivity)
  refine le_trans hmain ?_
  have hpow : ∀ a : ℝ, c ≤ a → X ^ (-a) ≤ X ^ (-c) := fun a ha =>
    Real.rpow_le_rpow_of_exponent_le hX1 (neg_le_neg ha)
  have e1 := hpow c4 (le_trans (min_le_left _ _) (min_le_left _ _))
  have e2 := hpow τ (le_trans (min_le_left _ _) (min_le_right _ _))
  have e3 := hpow cm (le_trans (min_le_right _ _) (min_le_left _ _))
  have e4 := hpow c2 (le_trans (min_le_right _ _) (min_le_right _ _))
  have f2 := mul_le_mul_of_nonneg_left e2 hCg
  have f3 := mul_le_mul_of_nonneg_left e3 hCm
  have f4 := mul_le_mul_of_nonneg_left e4 hC2
  nlinarith

end

end H4.IntPQU

#print axioms H4.IntPQU.guardPQU_holds
