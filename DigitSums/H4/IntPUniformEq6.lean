import Mathlib
import DigitSums.H4.IntPUniform
import DigitSums.H4.IntPC_eq6
import DigitSums.H4.IntPC_cauchy_step

/-!
# G2 pairs: `claimP_eq6` and `claimP_cauchy_step` with the regime and `c40` before `P`

`claimP_eq6` has no saving: its regime threshold `k0 = ⌈2λ_d(d+15)/c0⌉` is a function of `d`, `c0`.
`claimP_cauchy_step`: `η0' = min η0 (Δ/20)`, `χ0' = min χ0 1` and `c40 = χ^{2Hmax+1}η₁/2` with
`Hmax = ⌈4(3d+2)/Δ⌉` (`Δ = 2λ_d/m^k`) are functions of `d` and the regime choices.
-/

open Finset Polynomial
open scoped Classical
set_option linter.unusedVariables false

namespace H4.IntPU

open H4.Int H4.IntP

noncomputable section

/-- `claimP_eq6`, uniform form (no saving; the regime thresholds before `P`). -/
def Eq6PU (b d : ℕ) (u : ℝ) : Prop :=
  PRegimeU d (fun pp => ForPPU b d u pp (fun P pcs => ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
      ∀ K, Kok b u ν K →
      ∀ x : ℤ, 0 ≤ x → x < ((pcs ν K).xN : ℤ) → ∀ M ∈ (pcs ν K).base.Mset,
      ∀ k1 ∈ (pcs ν K).kbox, ∀ k2 ∈ (pcs ν K).kbox, (pcs ν K).W 1 x M k1 k2 ≠ 0 →
      ∀ ii : Bool, ∀ h : Fin (pcs ν K).H, ∀ (uu : Fin (pcs ν K).H → ℤ) (y : ℤ),
        (∀ i, (|uu i| : ℝ) ≤ ((b : ℝ) ^ ν) ^ ((pcs ν K).base.Δ / 10)) →
        (|y| : ℝ) ≤ ((b : ℝ) ^ ν) ^ ((pcs ν K).base.Δ / 10) →
        let z : ℤ := x + ∑ i : Fin (pcs ν K).H,
          (if i = h then 0 else (pcs ν K).base.q i M * uu i) + ((pcs ν K).base.Q : ℤ) * y
        dist1 ((((Pk P (kOf k1 k2 ii)).eval (z + (pcs ν K).base.q h M * uu h)
            - (Pk P (kOf k1 k2 ii)).eval z
            - (pcs ν K).base.q h M * uu h * (derivative (Pk P (kOf k1 k2 ii))).eval z : ℤ) : ℝ) /
              (b : ℝ) ^ ((pcs ν K).bd.p h))
          ≤ ((b : ℝ) ^ ν) ^ (-(15 * (pcs ν K).base.Δ))))

set_option maxHeartbeats 4000000 in
/-- **PROVED**: `Eq6PU` (proof of `claimP_eq6_holds`, regime before `P`). -/
theorem eq6PU_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd3 : 3 ≤ d) (u : ℝ) (hu : 0 < u) :
    Eq6PU b d u := by
  intro m E hE a0 c0 l' ha hc0
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hlam : 0 < lam d := by unfold lam; positivity
  set K : ℝ := 2 * lam d * ((d : ℝ) + 15) / c0 with hK
  refine ⟨⌈K⌉₊, fun k hk hl' => ⟨1, one_pos, fun η1 hη1 _ => ⟨1, one_pos, fun χ hχ _ => ?_⟩⟩⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  subst hPd
  have hd : 3 ≤ P.natDegree := hd3
  dsimp only [pwithCP] at hbands
  have hm2 : 2 ≤ m := claim_eq6_m_ge _ m E hd hE
  set pp : PPrm := ⟨m, E, a0, k, CP, η1, χ⟩ with hpp
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm2
  have hmk : (0 : ℝ) < (m : ℝ) ^ k := by positivity
  set Δ : ℝ := 2 * lam P.natDegree / (m : ℝ) ^ k with hΔset
  have hΔ : 0 < Δ := by rw [hΔset]; positivity
  have hkK : K < (m : ℝ) ^ k := by
    have h1 : (k : ℝ) < 2 ^ k := by exact_mod_cast Nat.lt_two_pow_self
    have h2 : (2 : ℝ) ^ k ≤ (m : ℝ) ^ k := pow_le_pow_left₀ (by norm_num) hmR k
    have h3 : K ≤ (k : ℝ) := (Nat.le_ceil K).trans (by exact_mod_cast hk)
    linarith
  have hgap : (P.natDegree : ℝ) * Δ / 10 + 15 * Δ < c0 := by
    have h1 : 2 * lam P.natDegree * ((P.natDegree : ℝ) + 15) < (m : ℝ) ^ k * c0 :=
      (div_lt_iff₀ hc0).1 hkK
    have h2 : Δ * ((P.natDegree : ℝ) + 15) < c0 := by
      rw [hΔset, div_mul_eq_mul_div, div_lt_iff₀ hmk]
      linarith
    have h3 : (P.natDegree : ℝ) * Δ ≥ 0 := by positivity
    nlinarith
  set Hmax : ℕ := ⌊4 * (3 * (P.natDegree : ℝ) + 1 + CP) / Δ⌋₊ with hHmax
  set Kc : ℝ := claimP_eq6_Kl P (4 * b) with hKcdef
  have hKc0 : 0 ≤ Kc := claimP_eq6_Kl_nonneg P _ (by positivity)
  set K0 : ℝ := (P.natDegree : ℝ) * ((P.natDegree : ℝ) * (((Hmax : ℝ) + 1) ^ P.natDegree)) with hK0
  have hK00 : 0 ≤ K0 := by positivity
  set K1 : ℝ := K0 * P.natDegree with hK1
  set K2 : ℝ := K0 * P.natDegree * 2 ^ P.natDegree * Kc with hK2
  have hK1p : 0 ≤ K1 := by positivity
  have hK2p : 0 ≤ K2 := by positivity
  obtain ⟨νa, hνa⟩ := claim_eq6_tend b hb (4.8 * Δ) (by positivity) (2 * K1)
  obtain ⟨νb, hνb⟩ := claim_eq6_tend b hb (c0 - (P.natDegree : ℝ) * Δ / 10 - 15 * Δ)
    (by linarith) (2 * K2)
  obtain ⟨νc, hνc⟩ : ∃ νc : ℕ, ∀ ν : ℕ, νc ≤ ν → ((P.natDegree : ℝ) + 1) < c0 * ν := by
    refine ⟨⌈((P.natDegree : ℝ) + 1) / c0⌉₊ + 1, fun ν hν => ?_⟩
    have h1 : ((P.natDegree : ℝ) + 1) / c0 ≤ ⌈((P.natDegree : ℝ) + 1) / c0⌉₊ := Nat.le_ceil _
    have h2 : (⌈((P.natDegree : ℝ) + 1) / c0⌉₊ : ℝ) + 1 ≤ ν := by exact_mod_cast hν
    have := (div_le_iff₀ hc0).1 h1
    nlinarith
  refine ⟨max (max ν1 1) (max νa (max νb νc)),
    fun ν hν KK hKK x hx0 hx4 M hM k1 hk1 k2 hk2 hW ii h uu y hu' hy' => ?_⟩
  have hν1 : ν1 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hν
  have hνone : 1 ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hν
  have hνa' : νa ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν
  have hνb' : νb ≤ ν :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hν
  have hνc' : νc ≤ ν :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) hν
  set pc : PCtx := ⟨b, P, pp.at b ν KK, ν, KK, bands ν KK⟩ with hpc
  have hKK1 : 1 ≤ KK := Kok_one_le hb hu hKK
  obtain ⟨ht0, ht2⟩ := tv_bounds hb hνone hKK1 hKK.2
  have hB : BandsOKP P (pp.at b ν KK) ν (tv b ν KK) (bands ν KK) := hbands ν hν1 KK hKK
  obtain ⟨ha1, ha2, hS⟩ := ha (tv b ν KK) ht0 ht2
  set X : ℝ := (b : ℝ) ^ ν with hX
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have hX1 : 1 ≤ X := one_le_pow₀ hb1.le
  have hX0 : 0 < X := by linarith
  have hXne : X ≠ 1 := by rw [hX]; exact ne_of_gt (one_lt_pow₀ hb1 (by omega))
  have hKX : (KK : ℝ) = X ^ (tv b ν KK) := by
    unfold tv; rw [Real.rpow_logb hX0 hXne (by exact_mod_cast hKK1)]
  have hkmem : ∀ kk ∈ pc.kbox, KK ≤ kk ∧ kk < 2 * KK := fun kk hk => by
    unfold PCtx.kbox at hk; exact Finset.mem_Ico.mp hk
  set kk := kOf k1 k2 ii with hkkdef
  have hkkb : KK ≤ kk ∧ kk < 2 * KK := by
    rw [hkkdef]; unfold kOf; split_ifs
    · exact hkmem k2 hk2
    · exact hkmem k1 hk1
  have hk0 : kk ≠ 0 := by omega
  obtain ⟨hld, hls, hlg, hlM, hlΔ⟩ := claimP_eq6_lab pc kk hk0
  set ct := pc.lab kk with hct
  have hΔct : ct.Δ = Δ := hlΔ
  have hdct : ct.d = P.natDegree := hld
  have hH : ct.H ≤ Hmax := by
    have h1 := claimP_eq6_H_bound P (pp.at b ν KK) ν (tv b ν KK) (bands ν KK) hB
    have hνr : (1 : ℝ) ≤ ν := by exact_mod_cast hνone
    change ((bands ν KK).H : ℝ) * (Δ * ν / 4) ≤ (topP P.natDegree ν (tv b ν KK) CP : ℝ) at h1
    have htop : (topP P.natDegree ν (tv b ν KK) CP : ℝ) ≤ (3 * (P.natDegree : ℝ) + 1 + CP) * ν := by
      unfold topP
      push_cast
      have hc := Nat.ceil_lt_add_one
        (show (0 : ℝ) ≤ (P.natDegree : ℝ) * (1 + tv b ν KK) * ν by positivity)
      have : (P.natDegree : ℝ) * (1 + tv b ν KK) * ν ≤ 3 * P.natDegree * ν := by
        have : (0 : ℝ) ≤ P.natDegree * ν := by positivity
        nlinarith
      have hCP0 : (0 : ℝ) ≤ CP := by positivity
      nlinarith
    apply Nat.le_floor
    rw [le_div_iff₀ hΔ]
    have : ((bands ν KK).H : ℝ) * Δ / 4 * ν ≤ (3 * (P.natDegree : ℝ) + 1 + CP) * ν := by nlinarith
    have := le_of_mul_le_mul_right this (by linarith)
    change ((bands ν KK).H : ℝ) * Δ ≤ 4 * (3 * (P.natDegree : ℝ) + 1 + CP)
    linarith
  have hex := fun i : Fin (bands ν KK).H => (hB.2.2.2.2 i i.2).2.2.2.2
  choose ll hll0 hll1 ee hee ee' hee' hpe hae using hex
  have hppos : ∀ i : Fin (bands ν KK).H, 0 < (bands ν KK).p i := by
    intro i
    obtain ⟨hl1, _, hl3, _⟩ := hB.2.2.2.2 i i.2
    have h1 : (0 : ℝ) < Dl P.natDegree (pp.at b ν KK) * ν / 4 := by
      have : (0 : ℝ) < ν := by exact_mod_cast hνone
      change (0 : ℝ) < Δ * ν / 4
      positivity
    have h2 : (bands ν KK).bot i < (bands ν KK).top i := by
      exact_mod_cast (by linarith : ((bands ν KK).bot i : ℝ) < (bands ν KK).top i)
    omega
  have hy : claimP_eq6_Hyps ct (tv b ν KK) c0 l' :=
    { hd3 := by rw [hdct]; exact hd, hb := hb, hν := hνone, hc0 := hc0,
      hSep := by rw [hdct]; exact hS, hk := hl', ha1 := by rw [hdct]; exact ha1,
      hνc := by rw [hdct]; exact hνc ν hνc', hΔ := by rw [hΔct]; exact hΔ, hm := hE.1,
      ll := ll, ee := ee, ee' := ee',
      hll := fun i => ⟨hll0 i, by rw [hdct]; exact hll1 i⟩, hee := hee, hee' := hee',
      hp := by rw [hdct]; exact hpe, ha := by rw [hdct]; exact hae,
      hppos := hppos }
  have hactI : ∀ τ, τ ∈ pc.activeP ↔ τ ∈ ct.slots ∧ 0 < τ.2.2 ∧
      (τ.2.2 : ℝ) < ((ct.d : ℝ) - τ.1 - τ.2.1 + τ.1 * mu ct.d + ct.d * (tv b ν KK)) * ct.ν := by
    intro τ; rw [hld, hls]; unfold PCtx.activeP; rw [Finset.mem_filter]; rfl
  have hKx : ∀ n ≤ ct.d, |(((hasseDeriv n ct.P).eval x : ℤ) : ℝ)|
      ≤ Kc * ct.Xr ^ ((ct.d : ℝ) - n + ct.d * (tv b ν KK)) := by
    rw [hdct]
    intro n hn
    have hkr : (kk : ℝ) ≤ 2 * X ^ (tv b ν KK) := by
      rw [← hKX]; exact_mod_cast (by omega : kk ≤ 2 * KK)
    have hxr : |(x : ℝ)| ≤ (4 * b) * X := by
      rw [abs_of_nonneg (by exact_mod_cast hx0)]
      have : (x : ℝ) < (pc.xN : ℝ) := by exact_mod_cast hx4
      have e : (pc.xN : ℝ) = 4 * b * X := by
        change ((4 * b * b ^ ν : ℕ) : ℝ) = _; push_cast; rfl
      linarith
    exact claimP_eq6_hK P kk hk0 X (4 * b) (tv b ν KK) hX1 (by linarith) ht0 hkr x hxr n hn
  have hM' : M ∈ ct.Mset := by rw [hlM]; exact hM
  have hW' : ∀ τ ∈ pc.activeP, H4.dist1 (ct.phi τ x M) < ct.sig τ := by
    intro τ hτ
    rw [claimP_eq6_W_prod] at hW
    have h1 := (Finset.prod_ne_zero_iff.mp hW) (τ, ii) (Finset.mem_product.mpr ⟨hτ, Finset.mem_univ _⟩)
    have hpos : 0 < pc.base.sig τ := claim_stability_sig_pos pc.base hb τ
    rw [one_mul] at h1
    rw [hlg]
    exact claim_eq6_ptent _ _ hpos h1
  have hde : ct.d = (P.natDegree - 2) + 2 := by rw [hdct]; omega
  have hu'' : ∀ i, |(uu i : ℝ)| ≤ ct.Xr ^ (ct.Δ / 10) := by rw [hlΔ]; exact hu'
  have hy'' : |(y : ℝ)| ≤ ct.Xr ^ (ct.Δ / 10) := by rw [hlΔ]; exact hy'
  have core := claimP_eq6_core ct pc.activeP (tv b ν KK) c0 l' hactI hy Hmax hH (P.natDegree - 2) hde
    x Kc hKc0 hKx M hM' hW' h uu y hu'' hy''
    ((∑ i : Fin ct.H, (if i = h then 0 else ct.q i M * uu i)) + (ct.Q : ℤ) * y)
    (ct.q h M * uu h) (by congr 1; exact Finset.sum_congr rfl fun i _ => by congr) (by rfl)
  intro z
  have hzS : z = x + ((∑ i : Fin ct.H, (if i = h then 0 else ct.q i M * uu i)) + (ct.Q : ℤ) * y) := by
    show (x + _) + _ = _
    rw [add_assoc]; congr 2; exact Finset.sum_congr rfl fun i _ => by split_ifs <;> first | rfl | (exfalso; tauto)
  rw [hzS]
  refine core.trans ?_
  have hfin := claim_eq6_final ((b : ℝ) ^ ν) Δ c0 K1 K2 P.natDegree hX1 hΔ hK1p hK2p
    (hνa ν hνa') (hνb ν hνb')
  have heq : (ct.d : ℝ) * ((ct.d : ℝ) * (((Hmax : ℝ) + 1) ^ ct.d *
      claimP_eq6_B ct c0 Kc)) =
      K1 * ((b : ℝ) ^ ν) ^ (-(19.8 * Δ)) +
        K2 * (((b : ℝ) ^ ν) ^ ((P.natDegree : ℝ) * Δ / 10) * ((b : ℝ) ^ ν) ^ (-c0)) := by
    unfold claimP_eq6_B
    have e2 : ct.Xr = (b : ℝ) ^ ν := rfl
    rw [hdct, e2, hΔct, hK1, hK2, hK0]
    ring
  rw [heq]
  have e4 : pc.base.Δ = Δ := rfl
  skip
  exact hfin

/-- `claimP_cauchy_step`, uniform form: `c40` before `P`. -/
def CauchyPU (b d : ℕ) (u : ℝ) : Prop :=
  PRegimeU d (fun pp => ∃ c40 : ℝ, 0 < c40 ∧ ∀ c4 : ℝ, 0 < c4 → c4 < c40 →
    ForPPU b d u pp (fun P pcs => ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b u ν K →
      ∀ x : ℤ, 0 ≤ x → x < ((pcs ν K).xN : ℤ) → ∀ M ∈ (pcs ν K).base.Mset,
      ∀ k1 ∈ (pcs ν K).kbox, ∀ k2 ∈ (pcs ν K).kbox, (pcs ν K).W 1 x M k1 k2 ≠ 0 → ∀ ii : Bool,
      ∀ (hh : Fin (pcs ν K).H) (lo hi : ℕ), (pcs ν K).bd.bot hh ≤ lo → hi ≤ (pcs ν K).bd.top hh →
        (pcs ν K).base.wd hh ≤ (hi : ℝ) - lo → (hi : ℝ) - lo ≤ 3 * (pcs ν K).base.wd hh →
      ∀ (v : Fin (pcs ν K).H → ℤ), (∀ i, (|v i| : ℝ) ≤ ((b : ℝ) ^ ν) ^ ((pcs ν K).base.Δ / 20)) →
      ∀ (uh : ℤ), (|uh| : ℝ) ≤ ((b : ℝ) ^ ν) ^ ((pcs ν K).base.Δ / 20) →
      ∀ (ul : Fin (pcs ν K).H → ℕ), (∀ i, ul i < (pcs ν K).base.R i) → ∀ y < (pcs ν K).base.Y,
      ∀ Δt : ℤ, |Δt| < (pcs ν K).base.G hh →
        let c : ℤ := x + ∑ i : Fin (pcs ν K).H, (if i < hh then (pcs ν K).base.q i M * v i else 0)
        let n : ℤ := c + (pcs ν K).base.q hh M * uh
          + ∑ i : Fin (pcs ν K).H, (if hh < i then (pcs ν K).base.q i M * (ul i : ℤ) else 0)
          + ((pcs ν K).base.Q : ℤ) * y
        (∀ α ∈ ((pcs ν K).lab (kOf k1 k2 ii)).monos hh,
          dist1 (((pcs ν K).lab (kOf k1 k2 ii)).fco hh M hi c α * Δt)
            ≤ 2 * ((pcs ν K).lab (kOf k1 k2 ii)).dco hh α) →
        ((b : ℝ) ^ ν) ^ (-c4) < dist1 ((((Pk P (kOf k1 k2 ii)).eval n : ℤ) : ℝ) / (b : ℝ) ^ lo) →
        H4.word b lo hi ((Pk P (kOf k1 k2 ii)).eval (n + (pcs ν K).base.q hh M * Δt))
          = H4.word b lo hi ((Pk P (kOf k1 k2 ii)).eval n)))

set_option maxHeartbeats 4000000 in
/-- **PROVED**: `CauchyPU` (proof of `claimP_cauchy_step_holds`, `c40` before `P`). -/
theorem cauchyPU_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd3 : 3 ≤ d) (u : ℝ) (hu : 0 < u) :
    CauchyPU b d u := by
  intro m E hE a0 c0 l' ha hc0
  obtain ⟨k0, hk⟩ := eq6PU_holds b hb d hd3 u hu m E hE a0 c0 l' ha hc0
  refine ⟨k0, fun k hk0 hl => ?_⟩
  obtain ⟨η0, hη0, H⟩ := hk k hk0 hl
  have hm : 1 ≤ m := hE.1
  have hlam : 0 < lam d := by
    unfold lam
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd3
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
  set Hmax : ℕ := ⌈4 * (3 * (d : ℝ) + 2) / Δ0⌉₊ with hHmax
  set c40 : ℝ := χ ^ (2 * Hmax + 1) * η1 / 2 with hc40
  have hc40pos : 0 < c40 := by positivity
  refine ⟨c40, hc40pos, fun c4 hc4 hc4lt => ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  subst hPd
  have hd : 3 ≤ P.natDegree := hd3
  dsimp only [pwithCP] at hbands
  obtain ⟨ν6, h6⟩ := eq6 P rfl hlead CP hCP ν1 bands hbands
  set pp : PPrm := ⟨m, E, a0, k, CP, η1, χ⟩ with hpp
  have hDl : ∀ ν K, Dl P.natDegree (pp.at b ν K) = Δ0 := fun ν K => rfl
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

end H4.IntPU

#print axioms H4.IntPU.eq6PU_holds
#print axioms H4.IntPU.cauchyPU_holds
