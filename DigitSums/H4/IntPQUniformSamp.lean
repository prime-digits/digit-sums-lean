import Mathlib
import DigitSums.H4.IntPQUniformStab
import DigitSums.H4.IntPQC_sampling

/-!
# G2 pairs `d = 2`: `claimPQ_sampling` with the saving chosen before `P`

Port of `claimPQ_sampling_of`: saving `min (min c_m c_2) (1/20)` (`c_m` from `MassPQU`, `c_2`
from `StabilityPQU`), the `η₁, χ` thresholds (`Δ/10`, `1/1000`, `1`) before `P`; the band
count `HB` and `C_P` enter constants and thresholds after `P`.
-/

open Finset Polynomial
open scoped Classical
set_option linter.unusedVariables false

namespace H4.IntPQU

open H4.Int H4.IntPQ H4.IntPU
open H4.IntP hiding claimP_eq4_Ico_sum claimP_eq4_R3 claimP_eq4_Xi claimP_eq4_e1 claimP_eq4_e2 claimP_eq4_e3 claimP_eq4_e4 claimP_eq4_hasse_eval claimP_eq4_kbox_card claimP_eq4_mono claimP_eq4_pc claimP_eq4_sum_pi5
open H4.IntQ (muQ BexQ)
noncomputable section

set_option maxHeartbeats 4000000 in
/-- **PROVED**: `SamplingPQU` (proof of `claimPQ_sampling_of`, saving before `P`). -/
theorem samplingPQU_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hdd2 : d = 2) (γ : ℝ) (D : ℕ) (u : ℝ)
    (hu : 0 < u) : SamplingPQU b d γ D u := by
  have hreg := pregimeQU_and (massPQU_holds b hb d hdd2 u hu) (stabilityPQU_holds b hb d hdd2 u hu)
  intro m E hE a0 c0 l' ha hc0
  obtain ⟨k0, hk⟩ := hreg m E hE a0 c0 l' ha hc0
  refine ⟨k0, fun k hk0 hkl => ?_⟩
  obtain ⟨η0, hη0, H⟩ := hk k hk0 hkl
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hE.1
  have hlamv : lam d = 1 / 2000 := by
    unfold lam; rw [hdd2]; norm_num
  have hlam : 0 < lam d := by rw [hlamv]; norm_num
  set Δ : ℝ := 2 * lam d / (m : ℝ) ^ k with hΔdef
  have hΔ : 0 < Δ := by positivity
  refine ⟨min η0 (min (Δ / 10) (1 / 1000)),
    lt_min hη0 (lt_min (by positivity) (by norm_num)), fun η1 h1 h2 => ?_⟩
  have h2a : η1 < η0 := lt_of_lt_of_le h2 (min_le_left _ _)
  have h2b : η1 < Δ / 10 := lt_of_lt_of_le h2 ((min_le_right _ _).trans (min_le_left _ _))
  have h2c : η1 < 1 / 1000 := lt_of_lt_of_le h2 ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨χ0, hχ0, G⟩ := H η1 h1 h2a
  refine ⟨min χ0 1, lt_min hχ0 one_pos, fun χ hχ hχ' => ?_⟩
  obtain ⟨⟨cm, hcm, hMass⟩, ⟨c2, hc2, hStab⟩⟩ := G χ hχ (lt_of_lt_of_le hχ' (min_le_left _ _))
  have hχ1 : χ ≤ 1 := (lt_of_lt_of_le hχ' (min_le_right _ _)).le
  have hc : 0 < min (min cm c2) (1 / 20) := lt_min (lt_min hcm hc2) (by norm_num)
  refine ⟨min (min cm c2) (1 / 20), hc, ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  subst hPd
  have hd : P.natDegree = 2 := hdd2
  obtain ⟨Cm, hCm, νm, HM⟩ := hMass P rfl hlead CP hCP ν1 bands hbands
  obtain ⟨Cs, hCs, νs, HS⟩ := hStab P rfl hlead CP hCP ν1 bands hbands
  dsimp only [pwithCP] at hbands HM HS ⊢
  set pp : PPrm := ⟨m, E, a0, k, CP, η1, χ⟩ with hpp
  set HB : ℝ := 4 * (3 * (P.natDegree : ℝ) + 2) / Δ with hHB
  have hHB0 : 0 ≤ HB := by positivity
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have hb0 : (0 : ℝ) < b := by linarith
  have tend : ∀ s : ℝ, 0 < s → ∀ K : ℝ, ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → K ≤ ((b : ℝ) ^ ν) ^ s := by
    intro s hs K
    have ht : Filter.Tendsto (fun ν : ℕ => ((b : ℝ) ^ ν) ^ s) Filter.atTop Filter.atTop :=
      (tendsto_rpow_atTop hs).comp (tendsto_pow_atTop_atTop_of_one_lt hb1)
    exact Filter.eventually_atTop.1 (ht.eventually_ge_atTop K)
  obtain ⟨νa, hνa⟩ := tend 0.049 (by norm_num) 2
  obtain ⟨νb, hνb⟩ := tend 0.848 (by norm_num) (4 * HB + 1)
  refine ⟨8 * b * Cm + 4 * b * Cs + 8, by positivity,
    max (max ν1 (max CP 1)) (max (max νm νs) (max νa νb)), ?_⟩
  intro ν hν K hK a a' haa' Rf hRf
  have hν1 : ν1 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hν
  have hνCP : CP ≤ ν :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hν
  have hνone : 1 ≤ ν :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hν
  have hνm : νm ≤ ν :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hν
  have hνs : νs ≤ ν :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hν
  have hνa' : νa ≤ ν :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hν
  have hνb' : νb ≤ ν :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hν
  have hK1 : 1 ≤ K := Kok_one_le hb hu hK
  have ht := tv_bounds hb hνone hK1 hK.2
  have ha1 : lam P.natDegree ≤ a0 (tv b ν K) := (ha _ ht.1 ht.2).1
  have ha2 : a0 (tv b ν K) ≤ 2 * lam P.natDegree := (ha _ ht.1 ht.2).2.1
  have hBν : BandsOKP P (pp.at b ν K) ν (tv b ν K) (bands ν K) := hbands ν hν1 K hK
  set pc : PCtx := ⟨b, P, pp.at b ν K, ν, K, bands ν K⟩ with hpc
  set ct : Ctx := pc.base with hct
  set X : ℝ := (b : ℝ) ^ ν with hXdef
  have hX1 : 1 ≤ X := one_le_pow₀ hb1.le
  have hX0 : 0 < X := by linarith
  have hXr : ct.Xr = X := rfl
  have hXnr : (ct.Xn : ℝ) = X := by simp [Ctx.Xn, ct, pc, PCtx.base, X]
  have hXn1 : 1 ≤ ct.Xn := by
    have : (1 : ℝ) ≤ ct.Xn := by rw [hXnr]; exact hX1
    exact_mod_cast this
  have hctΔ : ct.Δ = Δ := rfl
  -- coordinates
  have hηle : ∀ h : ℕ, ct.η h ≤ η1 := by
    intro h
    show χ ^ (2 * h) * η1 ≤ η1
    have : χ ^ (2 * h) ≤ 1 := pow_le_one₀ hχ.le hχ1
    nlinarith
  have hη0' : ∀ h : ℕ, 0 ≤ ct.η h := fun h => by
    show 0 ≤ χ ^ (2 * h) * η1
    positivity
  have hRle : ∀ h : ℕ, (ct.R h : ℝ) ≤ X ^ η1 := by
    intro h
    refine (Nat.floor_le (Real.rpow_nonneg hX0.le _)).trans ?_
    exact Real.rpow_le_rpow_of_exponent_le hX1 (hηle h)
  have hR1 : ∀ h : ℕ, 1 ≤ ct.R h := by
    intro h
    exact Nat.le_floor (by rw [Nat.cast_one]; exact Real.one_le_rpow hX1 (hη0' h))
  have hXηΔ : X ^ η1 ≤ X ^ (Δ / 10) := Real.rpow_le_rpow_of_exponent_le hX1 h2b.le
  have hXη3 : X ^ η1 ≤ X ^ (1 / 1000 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 h2c.le
  have hu : ∀ u ∈ ct.ubox, ∀ h, (u h : ℝ) ≤ ct.Xr ^ (ct.Δ / 10) := by
    intro u hu h
    rw [Ctx.ubox, Fintype.mem_piFinset] at hu
    have h1 : u h < ct.R h := Finset.mem_range.1 (hu h)
    have h2 : (u h : ℝ) ≤ ct.R h := by exact_mod_cast h1.le
    rw [hXr, hctΔ]
    calc (u h : ℝ) ≤ ct.R h := h2
      _ ≤ X ^ η1 := hRle h
      _ ≤ X ^ (Δ / 10) := hXηΔ
  have huX : ∀ u ∈ ct.ubox, ∀ h, (u h : ℝ) ≤ X ^ (1 / 1000 : ℝ) := by
    intro u hu h
    rw [Ctx.ubox, Fintype.mem_piFinset] at hu
    have h1 : u h < ct.R h := Finset.mem_range.1 (hu h)
    have h2 : (u h : ℝ) ≤ ct.R h := by exact_mod_cast h1.le
    calc (u h : ℝ) ≤ ct.R h := h2
      _ ≤ X ^ η1 := hRle h
      _ ≤ X ^ (1 / 1000 : ℝ) := hXη3
  have hy : ∀ y < ct.Y, (y : ℝ) ≤ ct.Xr ^ (ct.Δ / 10) := by
    intro y hy
    have h2 : (y : ℝ) ≤ ct.Y := by exact_mod_cast hy.le
    rw [hXr, hctΔ]
    calc (y : ℝ) ≤ ct.Y := h2
      _ ≤ X ^ η1 := hRle ct.H
      _ ≤ X ^ (Δ / 10) := hXηΔ
  have hyX : ∀ y < ct.Y, (y : ℝ) ≤ X ^ (1 / 1000 : ℝ) := by
    intro y hy
    have h2 : (y : ℝ) ≤ ct.Y := by exact_mod_cast hy.le
    calc (y : ℝ) ≤ ct.Y := h2
      _ ≤ X ^ η1 := hRle ct.H
      _ ≤ X ^ (1 / 1000 : ℝ) := hXη3
  -- sizes of `b^{a_h}` (`a_h ≤ 3λν = .0015ν ≤ .002ν` at `d = 2`), `M`, `Q`, `H`
  have hal : ∀ h : Fin ct.H, (b : ℝ) ^ (ct.bd.a h) ≤ X ^ (1 / 500 : ℝ) := by
    intro h
    obtain ⟨-, -, -, -, l, -, -, e, he, e', -, -, hae⟩ := hBν.2.2.2.2 h h.2
    have hae' : (bands ν K).a h = ⌊(a0 (tv b ν K) + lam P.natDegree * e / (m : ℝ) ^ k) * ν⌋₊ :=
      hae
    have he' : e ∈ digitSet m E k := he
    apply claim_sampling_powle b ν _ (by omega)
    have hemk : (e : ℝ) < (m : ℝ) ^ k := by
      exact_mod_cast claim_sampling_digitSet_lt m E k hE.2.1 e he'
    have hmk : (0 : ℝ) < (m : ℝ) ^ k := by positivity
    have hfr : (e : ℝ) / (m : ℝ) ^ k ≤ 1 := (div_le_one hmk).2 hemk.le
    have hfr0 : 0 ≤ (e : ℝ) / (m : ℝ) ^ k := by positivity
    have hν0 : (0 : ℝ) ≤ ν := by positivity
    have hlo : 0 ≤ (a0 (tv b ν K) + lam P.natDegree * e / (m : ℝ) ^ k) * ν := by
      have : 0 ≤ lam P.natDegree * e / (m : ℝ) ^ k := by positivity
      nlinarith
    show ((bands ν K).a h : ℝ) ≤ 1 / 500 * ν
    rw [hae']
    refine (Nat.floor_le hlo).trans ?_
    have : lam P.natDegree * e / (m : ℝ) ^ k ≤ lam P.natDegree := by
      rw [mul_div_assoc]; nlinarith
    have hs3 : a0 (tv b ν K) + lam P.natDegree * e / (m : ℝ) ^ k ≤ 1 / 500 := by
      have ha2' := ha2
      rw [hlamv] at this ha2' ⊢
      linarith
    exact mul_le_mul_of_nonneg_right hs3 hν0
  have hMle : ∀ M ∈ Q2.Mset pc, (M : ℝ) ≤ 2 * X ^ (1 / 20 : ℝ) := by
    intro M hM
    rw [Q2.Mset, H4.IntQ.C2.Mset, Finset.mem_Icc] at hM
    have h1 : (M : ℝ) ≤ 2 * ct.Xr ^ H4.IntQ.muQ :=
      (Nat.cast_le.2 hM.2).trans (Nat.floor_le (by unfold Ctx.Xr; positivity))
    rw [hXr, show H4.IntQ.muQ = (1 / 20 : ℝ) by unfold H4.IntQ.muQ; norm_num] at h1
    exact h1
  have hQ : (ct.Q : ℝ) ≤ X ^ (0.9 : ℝ) := by
    show ((b ^ Aex ν : ℕ) : ℝ) ≤ X ^ (0.9 : ℝ)
    push_cast
    apply claim_sampling_powle b ν _ (by omega)
    exact Nat.floor_le (by positivity)
  have hHle : (ct.H : ℝ) ≤ HB :=
    claimP_sampling_Hbound P (pp.at b ν K) ν (tv b ν K) (bands ν K) hBν hΔ hνCP hνone ht.1 ht.2
  -- the shift bound
  have hXa := hνa ν hνa'
  have hXb := hνb ν hνb'
  have hS : ∀ M ∈ Q2.Mset pc, ∀ u ∈ ct.ubox, ∀ y < ct.Y,
      ((∑ h : Fin ct.H, ct.q h M * (u h : ℤ) + (ct.Q : ℤ) * y : ℤ) : ℝ) < ct.Xr ^ (0.95 : ℝ) ∧
      ∑ h : Fin ct.H, ct.q h M * (u h : ℤ) + (ct.Q : ℤ) * y ≤ ct.Xn := by
    intro M hM u hu y hy
    have hterm : ∀ h : Fin ct.H, ((ct.q h M * (u h : ℤ) : ℤ) : ℝ) ≤ 2 * X ^ (0.053 : ℝ) := by
      intro h
      have e1 : ((ct.q h M * (u h : ℤ) : ℤ) : ℝ) = (b : ℝ) ^ (ct.bd.a h) * M * u h := by
        unfold Ctx.q; push_cast; rfl
      rw [e1]
      have hp : X ^ (1 / 500 : ℝ) * (2 * X ^ (1 / 20 : ℝ)) * X ^ (1 / 1000 : ℝ)
          = 2 * X ^ (0.053 : ℝ) := by
        rw [show (0.053 : ℝ) = 1 / 500 + 1 / 20 + 1 / 1000 by norm_num,
          Real.rpow_add hX0, Real.rpow_add hX0]
        ring
      rw [← hp]
      have hu0 : (0 : ℝ) ≤ u h := by positivity
      have hM0 : (0 : ℝ) ≤ M := by positivity
      exact mul_le_mul (mul_le_mul (hal h) (hMle M hM) hM0 (by positivity)) (huX u hu h) hu0
        (by positivity)
    have hsum : ((∑ h : Fin ct.H, ct.q h M * (u h : ℤ) : ℤ) : ℝ) ≤ HB * (2 * X ^ (0.053 : ℝ)) := by
      rw [Int.cast_sum]
      calc ∑ h : Fin ct.H, ((ct.q h M * (u h : ℤ) : ℤ) : ℝ)
          ≤ ∑ h : Fin ct.H, 2 * X ^ (0.053 : ℝ) := Finset.sum_le_sum fun h _ => hterm h
        _ = (ct.H : ℝ) * (2 * X ^ (0.053 : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ HB * (2 * X ^ (0.053 : ℝ)) := mul_le_mul_of_nonneg_right hHle (by positivity)
    have hQy : (((ct.Q : ℤ) * y : ℤ) : ℝ) ≤ X ^ (0.901 : ℝ) := by
      push_cast
      have hp : X ^ (0.9 : ℝ) * X ^ (1 / 1000 : ℝ) = X ^ (0.901 : ℝ) := by
        rw [← Real.rpow_add hX0]; norm_num
      rw [← hp]
      exact mul_le_mul (hQ) (hyX y hy) (by positivity) (by positivity)
    have hsplit1 : X ^ (0.901 : ℝ) = X ^ (0.848 : ℝ) * X ^ (0.053 : ℝ) := by
      rw [← Real.rpow_add hX0]; norm_num
    have hsplit2 : X ^ (0.95 : ℝ) = X ^ (0.049 : ℝ) * X ^ (0.901 : ℝ) := by
      rw [← Real.rpow_add hX0]; norm_num
    have hp52 : 0 < X ^ (0.053 : ℝ) := by positivity
    have hp901 : 0 < X ^ (0.901 : ℝ) := by positivity
    have k1 : HB * (2 * X ^ (0.053 : ℝ)) ≤ X ^ (0.901 : ℝ) / 2 := by
      rw [hsplit1]
      have := mul_le_mul_of_nonneg_right hXb hp52.le
      nlinarith
    have k2 : 2 * X ^ (0.901 : ℝ) ≤ X ^ (0.95 : ℝ) := by
      rw [hsplit2]; exact mul_le_mul_of_nonneg_right hXa hp901.le
    have hlt : ((∑ h : Fin ct.H, ct.q h M * (u h : ℤ) + (ct.Q : ℤ) * y : ℤ) : ℝ)
        < X ^ (0.95 : ℝ) := by
      rw [Int.cast_add]
      linarith
    refine ⟨by rw [hXr]; exact hlt, ?_⟩
    have h95 : X ^ (0.95 : ℝ) ≤ X := by
      calc X ^ (0.95 : ℝ) ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
        _ = X := Real.rpow_one X
    have : ((∑ h : Fin ct.H, ct.q h M * (u h : ℤ) + (ct.Q : ℤ) * y : ℤ) : ℝ)
        ≤ ((ct.Xn : ℤ) : ℝ) := by
      rw [Int.cast_natCast, hXnr]; linarith
    exact_mod_cast this
  -- the per-pair sampling step
  have hb1' : 1 ≤ pc.b := by show 1 ≤ b; omega
  set T := ct.ubox ×ˢ range ct.Y with hTdef
  have hT : T.Nonempty := by
    refine ⟨(fun _ => 0, 0), ?_⟩
    simp only [hTdef, Finset.mem_product, Ctx.ubox, Fintype.mem_piFinset, Finset.mem_range]
    exact ⟨fun h => by have := hR1 h; omega, by have := hR1 ct.H; exact this⟩
  set Sf : (Fin ct.H → ℕ) × ℕ → ℕ → ℤ :=
    fun i M => ∑ h : Fin ct.H, ct.q h M * (i.1 h : ℤ) + (ct.Q : ℤ) * i.2 with hSf
  set stab : ℕ → ℕ → (Fin ct.H → ℕ) × ℕ → ℝ := fun k1 k2 i =>
    ∑ x ∈ Ico (-(pc.Xn : ℤ)) ((pc.xN : ℤ) + pc.Xn), ∑ M ∈ Q2.Mset pc,
      |(K : ℝ) ^ 2 * Q2.jw pc (x + Sf i M) M k1 k2 - (K : ℝ) ^ 2 * Q2.jw pc x M k1 k2| with hstab
  set emf : ℕ → ℕ → ℝ := fun k1 k2 =>
    ∑ x ∈ range pc.xN, |∑ M ∈ Q2.Mset pc, (K : ℝ) ^ 2 * Q2.jw pc x M k1 k2 - (pc.xN : ℝ)⁻¹| with hemf
  set Inn : ℕ → ℕ → ℝ := fun k1 k2 =>
    ∑ x ∈ range pc.xN, ∑ M ∈ Q2.Mset pc, Q2.jw pc x M k1 k2 *
      (if (a k1 k2 : ℝ) + pc.Xr ^ (0.95 : ℝ) ≤ x ∧ (x : ℝ) + pc.Xr ^ (0.95 : ℝ) ≤ a' k1 k2
        then 1 else 0) *
      ‖((∏ h : Fin pc.H, (ct.R h : ℂ)) * ct.Y)⁻¹ *
        ∑ uu ∈ ct.ubox, ∑ y ∈ Finset.range ct.Y,
          pc.Fp γ (Rf k1 k2) k1 k2 (ct.pos x M uu y)‖ with hInn
  have hmodel : Q2.model pc γ Rf a a' = ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, Inn k1 k2 := rfl
  have hpair : ∀ k1 k2, ‖∑ n ∈ Ico (a k1 k2) (a' k1 k2), pc.Fp γ (Rf k1 k2) k1 k2 n‖
      ≤ 4 * ((pc.b * pc.Xn : ℕ) : ℝ) * ((K : ℝ) ^ 2 * Inn k1 k2)
        + 4 * ((pc.b * pc.Xn : ℕ) : ℝ) * (2 * emf k1 k2 + T.sup' hT (stab k1 k2))
        + 4 * (⌈pc.Xr ^ (0.95 : ℝ)⌉₊ : ℝ) := by
    intro k1 k2
    have ha'' : a' k1 k2 ≤ 2 * (pc.b * pc.Xn) := by
      have := (haa' k1 k2).2
      rw [pow_succ'] at this
      exact this
    have hes1 : ∀ uu ∈ ct.ubox, ∀ y < ct.Y, stab k1 k2 (uu, y) ≤ T.sup' hT (stab k1 k2) :=
      fun uu huu y hy => Finset.le_sup' (stab k1 k2)
        (Finset.mem_product.2 ⟨huu, Finset.mem_range.2 hy⟩)
    have hes2 : ∀ uu ∈ pc.base.ubox, ∀ y < pc.base.Y,
      ∑ x ∈ Ico (-(pc.Xn : ℤ)) ((pc.xN : ℤ) + pc.Xn), ∑ M ∈ Q2.Mset pc,
        |(pc.K : ℝ) ^ 2 * Q2.jw pc (x + (∑ h : Fin pc.base.H, pc.base.q h M * (uu h : ℤ)
            + (pc.base.Q : ℤ) * y)) M k1 k2 - (pc.K : ℝ) ^ 2 * Q2.jw pc x M k1 k2|
          ≤ T.sup' hT (stab k1 k2) := by
      intro uu huu y hy
      have := hes1 uu huu y hy
      simp only [hstab, hSf] at this
      exact this
    have hem2 : ∑ x ∈ range pc.xN, |∑ M ∈ Q2.Mset pc, (pc.K : ℝ) ^ 2 * Q2.jw pc x M k1 k2
        - (pc.xN : ℝ)⁻¹| ≤ emf k1 k2 := le_rfl
    have := claimPQ_sampling_at pc k1 k2 γ (Rf k1 k2) (a k1 k2) (a' k1 k2) hXn1 hb1' ha''
      (emf k1 k2) (T.sup' hT (stab k1 k2)) hem2 hes2 hS hR1 (hR1 _)
    exact this
  -- the mass error summed over pairs
  have hKpos : (0 : ℝ) < (K : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ K := by exact_mod_cast hK1
    positivity
  have hxNpos : (0 : ℝ) < (pc.xN : ℝ) := by
    have : 0 < pc.xN := by
      show 0 < 4 * b * b ^ ν
      exact Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) (pow_pos (by omega) ν)
    exact_mod_cast this
  have hM2 : ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN,
      |∑ M ∈ Q2.Mset pc, Q2.jw pc x M k1 k2 - ((pc.xN : ℝ) * (K : ℝ) ^ 2)⁻¹| ≤ Cm * X ^ (-cm) :=
    (HM ν hνm K hK).2
  have hemsum : ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, emf k1 k2 ≤ (K : ℝ) ^ 2 * (Cm * X ^ (-cm)) := by
    have hk : (K : ℝ) ^ 2 * ((pc.xN : ℝ) * (K : ℝ) ^ 2)⁻¹ = (pc.xN : ℝ)⁻¹ := by
      field_simp
    have e : ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, emf k1 k2 = (K : ℝ) ^ 2 *
        ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN,
          |∑ M ∈ Q2.Mset pc, Q2.jw pc x M k1 k2 - ((pc.xN : ℝ) * (K : ℝ) ^ 2)⁻¹| := by
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k1 _ => Finset.sum_congr rfl fun k2 _ => ?_
      simp only [hemf]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.mul_sum, ← hk, ← mul_sub, abs_mul, abs_of_pos hKpos]
    rw [e]
    exact mul_le_mul_of_nonneg_left hM2 hKpos.le
  -- the stability error summed over pairs (worst shift per pair)
  have hex : ∀ k1 k2, ∃ i ∈ T, T.sup' hT (stab k1 k2) = stab k1 k2 i :=
    fun k1 k2 => Finset.exists_mem_eq_sup' hT _
  choose istar histar hseq using hex
  have hmemT : ∀ k1 k2, (istar k1 k2).1 ∈ ct.ubox ∧ (istar k1 k2).2 < ct.Y := by
    intro k1 k2
    have := histar k1 k2
    rw [hTdef, Finset.mem_product, Finset.mem_range] at this
    exact this
  set uu : Fin pc.H → ℕ → ℕ → ℕ → ℤ := fun h M k1 k2 => ((istar k1 k2).1 h : ℤ) with huu
  set yy : ℕ → ℕ → ℕ → ℤ := fun M k1 k2 => ((istar k1 k2).2 : ℤ) with hyy
  have huub : ∀ h M k1 k2, (|uu h M k1 k2| : ℝ) ≤ ((b : ℝ) ^ ν) ^ (pc.base.Δ / 10) := by
    intro h M k1 k2
    have := hu _ (hmemT k1 k2).1 h
    simp only [huu, Int.cast_abs, Int.cast_natCast, Nat.abs_cast]
    exact this
  have hyyb : ∀ M k1 k2, (|yy M k1 k2| : ℝ) ≤ ((b : ℝ) ^ ν) ^ (pc.base.Δ / 10) := by
    intro M k1 k2
    have := hy _ (hmemT k1 k2).2
    simp only [hyy, Int.cast_abs, Int.cast_natCast, Nat.abs_cast]
    exact this
  have hS2 : ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox,
      ∑ x ∈ Finset.Ico (-(pc.Xn : ℤ)) (pc.xN + pc.Xn), ∑ M ∈ Q2.Mset pc,
        |Q2.Wext pc 1 (x + ∑ h : Fin pc.H, ct.q h M * uu h M k1 k2 + (ct.Q : ℤ) * yy M k1 k2) M k1 k2
          - Q2.Wext pc 1 x M k1 k2| / Q2.Z pc 1 / ((pc.xN : ℝ) * (Q2.Mset pc).card * (K : ℝ) ^ 2)
        ≤ Cs * X ^ (-c2) :=
    HS ν hνs K hK uu yy huub hyyb
  have hZ := Q2.Z_nonneg pc 1
  have hDen : (0 : ℝ) ≤ (pc.xN : ℝ) * (Q2.Mset pc).card * (K : ℝ) ^ 2 := by positivity
  have hepsum : ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, T.sup' hT (stab k1 k2)
      ≤ (K : ℝ) ^ 2 * (Cs * X ^ (-c2)) := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hS2 hKpos.le)
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k1 _ => Finset.sum_congr rfl fun k2 _ => ?_
    rw [hseq k1 k2]
    simp only [hstab]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun M _ => ?_
    simp only [hSf, huu, hyy, ← add_assoc]
    unfold Q2.jw
    rw [← mul_sub, ← sub_div, ← sub_div, abs_mul, abs_div, abs_div, abs_of_nonneg hZ,
      abs_of_nonneg hDen, abs_of_pos hKpos]
    rfl
  -- assembling
  have hF : ∀ k1 k2 (x : ℕ), Spec.e (γ * (Spec.sb b (P.eval ((k1 * x : ℕ) : ℤ)) : ℝ)
      - γ * (Spec.sb b (P.eval ((k2 * x : ℕ) : ℤ)) : ℝ) + (Rf k1 k2).eval (x : ℝ))
        = pc.Fp γ (Rf k1 k2) k1 k2 (x : ℤ) := by
    intro k1 k2 x
    show _ = Spec.e (γ * (Spec.sb b ((Pk P k1).eval (x : ℤ)) : ℝ)
      - γ * (Spec.sb b ((Pk P k2).eval (x : ℤ)) : ℝ) + (Rf k1 k2).eval (((x : ℤ)) : ℝ))
    simp [Pk, eval_comp]
  have hcard : (pc.kbox.card : ℝ) = K := by
    show ((Finset.Ico K (2 * K)).card : ℝ) = K
    rw [Nat.card_Ico]
    congr 1
    omega
  have hXb : ((pc.b * pc.Xn : ℕ) : ℝ) = b * X := by
    show ((b * b ^ ν : ℕ) : ℝ) = b * X
    push_cast; rfl
  have hstep1 : ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox,
      ‖∑ x ∈ Ico (a k1 k2) (a' k1 k2), pc.Fp γ (Rf k1 k2) k1 k2 (x : ℤ)‖
      ≤ 4 * (b * X) * ((K : ℝ) ^ 2 * Q2.model pc γ Rf a a')
        + 4 * (b * X) * (2 * ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, emf k1 k2
          + ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, T.sup' hT (stab k1 k2))
        + (K : ℝ) ^ 2 * (4 * (⌈X ^ (0.95 : ℝ)⌉₊ : ℝ)) := by
    refine (Finset.sum_le_sum fun k1 _ => Finset.sum_le_sum fun k2 _ => hpair k1 k2).trans
      (le_of_eq ?_)
    rw [hXb, hmodel]
    simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, hcard]
    have : pc.Xr = X := rfl
    rw [this]
    ring
  set c := min (min cm c2) (1 / 20 : ℝ) with hcdef
  have hcm' : c ≤ cm := (min_le_left _ _).trans (min_le_left _ _)
  have hc2' : c ≤ c2 := (min_le_left _ _).trans (min_le_right _ _)
  have hc20 : c ≤ 1 / 20 := min_le_right _ _
  have ex : ∀ t : ℝ, c ≤ t → X * X ^ (-t) ≤ X ^ (1 - c) := by
    intro t ht
    rw [show X * X ^ (-t) = X ^ (1 - t) by
      rw [sub_eq_add_neg, Real.rpow_add hX0, Real.rpow_one]]
    exact Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have e1 := mul_le_mul_of_nonneg_left (ex cm hcm') hCm
  have e2 := mul_le_mul_of_nonneg_left (ex c2 hc2') hCs
  have hceil : (⌈X ^ (0.95 : ℝ)⌉₊ : ℝ) ≤ 2 * X ^ (1 - c) := by
    have h1 : (⌈X ^ (0.95 : ℝ)⌉₊ : ℝ) < X ^ (0.95 : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : X ^ (0.95 : ℝ) ≤ X ^ (1 - c) :=
      Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
    have h3 : 1 ≤ X ^ (1 - c) := Real.one_le_rpow hX1 (by linarith)
    linarith
  have hfin : 8 * b * (Cm * (X * X ^ (-cm))) + 4 * b * (Cs * (X * X ^ (-c2)))
      + 4 * (⌈X ^ (0.95 : ℝ)⌉₊ : ℝ) ≤ (8 * b * Cm + 4 * b * Cs + 8) * X ^ (1 - c) := by
    have f1 := mul_le_mul_of_nonneg_left e1 hb0.le
    have f2 := mul_le_mul_of_nonneg_left e2 hb0.le
    have r1 : (8 * b * Cm + 4 * b * Cs + 8) * X ^ (1 - c) = 8 * (b * (Cm * X ^ (1 - c)))
        + 4 * (b * (Cs * X ^ (1 - c))) + 8 * X ^ (1 - c) := by ring
    have r2 : 8 * b * (Cm * (X * X ^ (-cm))) + 4 * b * (Cs * (X * X ^ (-c2)))
        = 8 * (b * (Cm * (X * X ^ (-cm)))) + 4 * (b * (Cs * (X * X ^ (-c2)))) := by ring
    rw [r1, r2]
    linarith
  have hbX : 0 ≤ 4 * (b * X) := by positivity
  have hgoal : ∑ k1 ∈ Ico K (2 * K), ∑ k2 ∈ Ico K (2 * K),
      ‖∑ x ∈ Ico (a k1 k2) (a' k1 k2),
        Spec.e (γ * (Spec.sb b (P.eval ((k1 * x : ℕ) : ℤ)) : ℝ)
          - γ * (Spec.sb b (P.eval ((k2 * x : ℕ) : ℤ)) : ℝ) + (Rf k1 k2).eval (x : ℝ))‖
      ≤ (K : ℝ) ^ 2 * (4 * b * X * Q2.model pc γ Rf a a' + (8 * b * Cm + 4 * b * Cs + 8) *
          X ^ (1 - c)) := by
    have e0 : ∀ k1 k2, ∑ x ∈ Ico (a k1 k2) (a' k1 k2),
        Spec.e (γ * (Spec.sb b (P.eval ((k1 * x : ℕ) : ℤ)) : ℝ)
          - γ * (Spec.sb b (P.eval ((k2 * x : ℕ) : ℤ)) : ℝ) + (Rf k1 k2).eval (x : ℝ))
        = ∑ x ∈ Ico (a k1 k2) (a' k1 k2), pc.Fp γ (Rf k1 k2) k1 k2 (x : ℤ) :=
      fun k1 k2 => Finset.sum_congr rfl fun x _ => hF k1 k2 x
    simp only [e0]
    refine hstep1.trans ?_
    calc 4 * (b * X) * ((K : ℝ) ^ 2 * Q2.model pc γ Rf a a')
          + 4 * (b * X) * (2 * ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, emf k1 k2
            + ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, T.sup' hT (stab k1 k2))
          + (K : ℝ) ^ 2 * (4 * (⌈X ^ (0.95 : ℝ)⌉₊ : ℝ))
        ≤ 4 * (b * X) * ((K : ℝ) ^ 2 * Q2.model pc γ Rf a a')
          + 4 * (b * X) * (2 * ((K : ℝ) ^ 2 * (Cm * X ^ (-cm)))
            + (K : ℝ) ^ 2 * (Cs * X ^ (-c2)))
          + (K : ℝ) ^ 2 * (4 * (⌈X ^ (0.95 : ℝ)⌉₊ : ℝ)) := by
          gcongr
      _ = (K : ℝ) ^ 2 * (4 * b * X * Q2.model pc γ Rf a a'
          + (8 * b * (Cm * (X * X ^ (-cm))) + 4 * b * (Cs * (X * X ^ (-c2)))
            + 4 * (⌈X ^ (0.95 : ℝ)⌉₊ : ℝ))) := by ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ hKpos.le
          linarith
  exact hgoal


end

end H4.IntPQU

#print axioms H4.IntPQU.samplingPQU_holds
