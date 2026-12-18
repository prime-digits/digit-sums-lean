import DigitSums.H4L.PQMH_Link
import DigitSums.H4L.PQMH_Est
import DigitSums.H4L.PQMH_Num

/-! # Q10117 / mixed_harm, step 5e: the bound at one scale, all parameters explicit. -/

open Finset Polynomial
open scoped Classical
set_option linter.unusedVariables false

namespace H4L.PQMH

open H4 H4.Int H4.IntP H4.IntPQ

noncomputable section

/-- `claimPQ_eq5quad` at one scale (the body of its `ForBandsP` clause). -/
def Eq5At (pc : PCtx) (c1 C5 : ℝ) : Prop :=
  ∀ h : Fin pc.H, ∀ j : Bool,
    ∀ p : ℕ, 2 * pc.base.A ≤ p → p ≤ pc.top →
    ∀ v : ℤ, v ≠ 0 → (|v| : ℝ) ≤ ((pc.b : ℝ) ^ pc.ν) ^ (0.002 : ℝ) →
    ∀ n : (Fin pc.H → ℕ) × ℕ → ℤ,
      (∀ α, (|n α| : ℝ) ≤ ((pc.b : ℝ) ^ pc.ν) ^ (0.002 : ℝ)) →
    ∀ uu : Fin pc.H → ℕ, (∀ i, uu i < pc.base.R i) →
    ‖∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN,
      ∑ M ∈ Q2.Mset pc, (Q2.jw pc x M k1 k2 : ℂ) *
        Spec.e ((v : ℝ) * 2 * (pc.P.leadingCoeff : ℝ) * (k1 : ℝ) ^ 2 *
            (pc.base.q h M : ℝ) / (pc.b : ℝ) ^ Q2.B pc
          + ∑ α ∈ (pc.lab (kOf k1 k2 j)).monos h,
              (n α : ℝ) * (pc.lab (kOf k1 k2 j)).fco h M p
                ((x : ℤ) + ∑ i : Fin pc.H,
                  (if i < h then pc.base.q i M * (uu i : ℤ) else 0)) α)‖
      ≤ C5 * ((pc.b : ℝ) ^ pc.ν) ^ (-c1)

set_option maxHeartbeats 8000000 in
theorem scale_bound (pc : PCtx) (hd : pc.P.natDegree = 2) (hb : 2 ≤ pc.b) (hK : 1 ≤ pc.K)
    (hν : 1 ≤ pc.ν)
    (hη : 0 < pc.pr.η1) (hη' : pc.pr.η1 ≤ 1 / 1000) (hχ : 0 < pc.pr.χ) (hχ1 : pc.pr.χ ≤ 1)
    (Hm : ℕ) (hHm : pc.H ≤ Hm)
    (hχs : pc.pr.χ * ((2 : ℝ) ^ (Hm + 1) * ((Hm : ℝ) + 5)) ≤ 1 / 64)
    (c1 C5 Cm θY : ℝ) (hc1 : 0 < c1) (hC5 : 0 ≤ C5) (hCm : 0 ≤ Cm) (hθY : 0 < θY)
    (hηc : pc.pr.η1 ≤ c1) (H5 : Eq5At pc c1 C5) (hmF : mF pc ≤ 1 + Cm)
    (hθη : ∀ hh : Fin pc.base.H, θY ≤ pc.base.η hh)
    (hX2 : 2 ≤ pc.Xr ^ (θY / 2)) (hX3 : 2 ≤ pc.Xr ^ (1 / 1000 : ℝ))
    (hwd : ∀ hh : Fin pc.base.H, 1 ≤ 4 * pc.base.wd hh)
    (hB : BandsOKP pc.P pc.pr pc.ν pc.t pc.bd)
    (ℓ : ℝ) (hℓ : 0 < ℓ) (hℓ' : ℓ ≤ 1 / 100000) (Nmax N : ℕ) (hN : N ≤ Nmax)
    (s : PSched pc.H N) (hs : pc.SchedOKP s) (l n : ℤ) (hl1 : 1 ≤ |l|)
    (hl2 : |l| ≤ (pc.L ℓ : ℤ) ^ 100) (v : ℕ) (i : Bool) (ω : Fin N → Bool)
    (hω : ω ≠ fun _ => false) (m : ℤ) (hm : m ≠ 0)
    (hmY : (|m| : ℝ) ≤ (pc.base.Y : ℝ) ^ (0.001 : ℝ)) :
    claimPQ_eq9_hsum pc s l n v i ω m ≤
      ((10 : ℝ) ^ (2 ^ (Hm + 1) + 1) * (4 * (1 + Cm) + 4 * C5) +
        (1 + Cm) * ((10 : ℝ) ^ (2 ^ (Hm + 1) + 1) * (16 + 2 * ((2 : ℝ) ^ (Hm + 1)))) +
        (1 + Cm) * (4 + 2 * (Nmax : ℝ))) *
      pc.Xr ^ (-(min (min (θY / 8) (c1 / 2)) (1 / 2000))) := by
  set X : ℝ := pc.Xr with hXdef
  have hb1 : (1 : ℝ) < pc.b := by exact_mod_cast (by omega : 1 < pc.b)
  have hX1' : (1 : ℝ) < X := one_lt_pow₀ hb1 (by omega)
  have hX1 : (1 : ℝ) ≤ X := hX1'.le
  have hX0 : (0 : ℝ) < X := by linarith
  have hrp : ∀ e1 e2 : ℝ, e1 ≤ e2 → X ^ e1 ≤ X ^ e2 := fun e1 e2 he =>
    Real.rpow_le_rpow_of_exponent_le hX1 he
  have hbX : pc.base.Xr = X := rfl
  -- η
  have hη0 : ∀ h : ℕ, 0 ≤ pc.base.η h := fun h => by
    show 0 ≤ pc.pr.χ ^ (2 * h) * pc.pr.η1
    exact mul_nonneg (pow_nonneg hχ.le _) hη.le
  have hηle : ∀ h : ℕ, pc.base.η h ≤ 1 / 1000 := by
    intro h
    show pc.pr.χ ^ (2 * h) * pc.pr.η1 ≤ 1 / 1000
    have : pc.pr.χ ^ (2 * h) ≤ 1 := pow_le_one₀ hχ.le hχ1
    have h0 : (0 : ℝ) ≤ pc.pr.χ ^ (2 * h) := pow_nonneg hχ.le _
    nlinarith
  have hηc' : ∀ h : ℕ, pc.base.η h ≤ c1 := by
    intro h
    show pc.pr.χ ^ (2 * h) * pc.pr.η1 ≤ c1
    have : pc.pr.χ ^ (2 * h) ≤ 1 := pow_le_one₀ hχ.le hχ1
    have h0 : (0 : ℝ) ≤ pc.pr.χ ^ (2 * h) := pow_nonneg hχ.le _
    nlinarith
  -- G, R
  have hXη2 : ∀ hh : Fin pc.base.H, 2 ≤ X ^ (pc.base.η hh / 2) := fun hh =>
    hX2.trans (hrp _ _ (by have := hθη hh; linarith))
  have hG1 : ∀ hh : Fin pc.base.H, 1 ≤ pc.base.G hh := by
    intro hh
    show 1 ≤ ⌊X ^ (pc.base.η hh / 2)⌋₊
    refine Nat.le_floor ?_
    push_cast
    linarith [hXη2 hh]
  have hGlow : ∀ hh : Fin pc.base.H, X ^ (pc.base.η hh / 2) / 2 ≤ (pc.base.G hh : ℝ) := by
    intro hh
    have h2 : X ^ (pc.base.η hh / 2) - 1 < (pc.base.G hh : ℝ) := Nat.sub_one_lt_floor _
    have := hXη2 hh
    linarith
  have hR1 : ∀ hh : Fin pc.base.H, 1 ≤ pc.base.R hh := by
    intro hh
    show 1 ≤ ⌊X ^ pc.base.η hh⌋₊
    refine Nat.le_floor ?_
    push_cast
    exact Real.one_le_rpow hX1 (hη0 _)
  have h6 : ∀ hh : Fin pc.base.H, (pc.base.G hh : ℝ) / pc.base.R hh ≤ 2 * X ^ (-(θY / 2)) := by
    intro hh
    have hθη' := hθη hh
    set η := pc.base.η hh with hηdef
    have hXη : 2 ≤ X ^ η := (hXη2 hh).trans (hrp _ _ (by
      have : 0 ≤ η := hη0 _
      linarith))
    have hG : (pc.base.G hh : ℝ) ≤ X ^ (η / 2) := by
      show ((⌊X ^ (η / 2)⌋₊ : ℕ) : ℝ) ≤ X ^ (η / 2)
      exact Nat.floor_le (by positivity)
    have hR : X ^ η / 2 ≤ (pc.base.R hh : ℝ) := by
      show X ^ η / 2 ≤ ((⌊X ^ η⌋₊ : ℕ) : ℝ)
      have := Nat.sub_one_lt_floor (X ^ η)
      linarith
    have hRpos : (0 : ℝ) < pc.base.R hh := by linarith
    have hsq : X ^ (η / 2) * X ^ (η / 2) = X ^ η := by rw [← Real.rpow_add hX0]; ring_nf
    have hneg : X ^ (-(η / 2)) * X ^ (η / 2) = 1 := by rw [← Real.rpow_add hX0]; simp
    have hp : 0 < X ^ (η / 2) := by positivity
    have hmono : X ^ (-(η / 2)) ≤ X ^ (-(θY / 2)) := hrp _ _ (by linarith)
    rw [div_le_iff₀ hRpos]
    calc (pc.base.G hh : ℝ) ≤ X ^ (η / 2) := hG
      _ = 2 * X ^ (-(η / 2)) * (X ^ η / 2) := by
          rw [← hsq]; field_simp; nlinarith [hneg]
      _ ≤ 2 * X ^ (-(θY / 2)) * (pc.base.R hh : ℝ) := by gcongr
  -- sizes of `m`, `l`
  have hYle : (pc.base.Y : ℝ) ≤ X ^ (1 / 1000 : ℝ) := by
    show ((⌊X ^ pc.base.η pc.base.H⌋₊ : ℕ) : ℝ) ≤ _
    exact (Nat.floor_le (by positivity)).trans (hrp _ _ (hηle _))
  have hmX : (|(m : ℝ)|) ≤ X ^ (1 / 1000000 : ℝ) := by
    refine hmY.trans ?_
    calc (pc.base.Y : ℝ) ^ (0.001 : ℝ) ≤ (X ^ (1 / 1000 : ℝ)) ^ (0.001 : ℝ) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) hYle (by norm_num)
      _ = X ^ (1 / 1000000 : ℝ) := by rw [← Real.rpow_mul hX0.le]; norm_num
  have hlX : |(l : ℝ)| ≤ X ^ (1 / 1000000 : ℝ) := by
    have h1 := H4.IntQ.eq9_L_le pc.base hb ℓ hℓ.le hη hχ hχ1
    have h2 : |(l : ℝ)| ≤ (pc.L ℓ : ℝ) ^ 100 := by
      have : ((|l| : ℤ) : ℝ) ≤ (((pc.L ℓ : ℤ) ^ 100 : ℤ) : ℝ) := by exact_mod_cast hl2
      push_cast at this; exact this
    calc |(l : ℝ)| ≤ (pc.L ℓ : ℝ) ^ 100 := h2
      _ ≤ (X ^ (ℓ * pc.pr.η1)) ^ 100 := pow_le_pow_left₀ (Nat.cast_nonneg _) h1 100
      _ = X ^ (100 * (ℓ * pc.pr.η1)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hX0.le]; ring_nf
      _ ≤ X ^ (1 / 1000000 : ℝ) := hrp _ _ (by
          have : ℓ * pc.pr.η1 ≤ 1 / 100000 * (1 / 1000) :=
            mul_le_mul hℓ' hη' hη.le (by norm_num)
          linarith)
  have hl0 : l ≠ 0 := by rintro rfl; simp at hl1
  -- Fejér orders, truncation
  set Hf : Fin pc.base.H → ℕ := fun hh => ⌊X ^ (pc.base.η hh / 4)⌋₊ with hHf
  set N0 : ℕ := ⌊X ^ (1 / 1000 : ℝ)⌋₊ with hN0def
  have hN0 : 1 ≤ N0 := Nat.le_floor (by push_cast; linarith)
  have hN0' : X ^ (1 / 1000 : ℝ) / 2 ≤ (N0 : ℝ) := by
    have := Nat.sub_one_lt_floor (X ^ (1 / 1000 : ℝ))
    linarith
  have hN0le : (N0 : ℝ) ≤ X ^ (1 / 1000 : ℝ) := Nat.floor_le (by positivity)
  have hHfle : ∀ hh, (Hf hh : ℝ) ≤ X ^ (pc.base.η hh / 4) := fun hh => Nat.floor_le (by positivity)
  -- word tops, widths
  have hdco : ∀ hh : Fin pc.base.H, ∀ α ∈ pc.base.monos hh,
      0 < pc.base.dco hh α ∧ pc.base.dco hh α ≤ 1 / 2 :=
    fun hh α hα => ⟨(dco_bounds pc hd hb hη hχ hχ1 hh (hwd hh) α hα).1,
      (dco_bounds pc hd hb hη hχ hχ1 hh (hwd hh) α hα).2.1⟩
  -- the harmonic bounds from `claimPQ_eq5quad`
  set ε : ℝ := C5 * X ^ (-c1) with hεdef
  have hε0 : 0 ≤ ε := by positivity
  have hε : ∀ i0 : Fin N, ∀ uu : Fin pc.base.H → ℕ, (∀ h, uu h < pc.base.R h) →
      ∀ nn ∈ nbox pc (s.band i0) N0, ∀ r : ℤ, r ≠ 0 → |r| ≤ Hf (s.band i0) →
      ‖∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN, ∑ M ∈ Q2.Mset pc,
        (Q2.jw pc x M k1 k2 : ℂ) *
          Spec.e (r * bphase pc (s.band i0) (s.lab i0) (s.hi i0) uu nn m l k1 k2 M x)‖ ≤ ε := by
    intro i0 uu hu nn hnn r hr hrH
    obtain ⟨hp1, hp2⟩ := hi_range pc hB s hs i0
    have hrX : |(r : ℝ)| ≤ X ^ (pc.base.η (s.band i0) / 4) := by
      have : ((|r| : ℤ) : ℝ) ≤ ((Hf (s.band i0) : ℤ) : ℝ) := by exact_mod_cast hrH
      push_cast at this
      exact this.trans (hHfle _)
    have hηi := hηle (s.band i0)
    have hv0 : -(r * m * l) ≠ 0 := by
      simp only [neg_ne_zero]
      exact mul_ne_zero (mul_ne_zero hr hm) hl0
    have hvX : |((-(r * m * l) : ℤ) : ℝ)| ≤ X ^ (0.002 : ℝ) := by
      push_cast
      rw [abs_neg, abs_mul, abs_mul]
      calc |(r : ℝ)| * |(m : ℝ)| * |(l : ℝ)|
          ≤ X ^ (pc.base.η (s.band i0) / 4) * X ^ (1 / 1000000 : ℝ) * X ^ (1 / 1000000 : ℝ) := by
            gcongr
        _ = X ^ (pc.base.η (s.band i0) / 4 + 1 / 1000000 + 1 / 1000000) := by
            rw [Real.rpow_add hX0, Real.rpow_add hX0]
        _ ≤ X ^ (0.002 : ℝ) := hrp _ _ (by linarith)
    have hnX : ∀ α, |((next pc (s.band i0) (fun a => r * nn a) α : ℤ) : ℝ)| ≤ X ^ (0.002 : ℝ) := by
      intro α
      unfold next
      split_ifs with hα
      · have hn1 : |nn ⟨α, hα⟩| ≤ (N0 : ℤ) := by
          have := Fintype.mem_piFinset.1 hnn ⟨α, hα⟩
          simp only [Finset.mem_Icc] at this
          exact abs_le.2 this
        have hn1' : |(nn ⟨α, hα⟩ : ℝ)| ≤ (N0 : ℝ) := by
          have : ((|nn ⟨α, hα⟩| : ℤ) : ℝ) ≤ ((N0 : ℤ) : ℝ) := by exact_mod_cast hn1
          push_cast at this; exact this
        push_cast
        rw [abs_mul]
        calc |(r : ℝ)| * |(nn ⟨α, hα⟩ : ℝ)|
            ≤ X ^ (pc.base.η (s.band i0) / 4) * X ^ (1 / 1000 : ℝ) := by
              gcongr
              exact hn1'.trans hN0le
          _ = X ^ (pc.base.η (s.band i0) / 4 + 1 / 1000) := by rw [Real.rpow_add hX0]
          _ ≤ X ^ (0.002 : ℝ) := hrp _ _ (by linarith)
      · simp only [abs_zero, Int.cast_zero]
        positivity
    have h5 := H5 (s.band i0) (s.lab i0) (s.hi i0) hp1 hp2 (-(r * m * l)) hv0 hvX
      (next pc (s.band i0) (fun a => r * nn a)) hnX uu hu
    refine le_trans (le_of_eq ?_) h5
    refine congrArg norm ?_
    refine Finset.sum_congr rfl fun k1 hk1 => Finset.sum_congr rfl fun k2 hk2 =>
      Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun M _ => ?_
    rw [link pc hK _ _ _ uu nn m l r k1 k2 M x hk1 hk2]
    rfl
  -- the core bound
  obtain ⟨i0, hcore⟩ := core pc hd hK hG1 hR1 hdco s hs l n v i ω hω m Hf N0 hN0 ε hε0 hε
  set hh := s.band i0 with hhh
  set e : ℝ := pc.base.η hh with hedef
  have he0 : 0 ≤ e := hη0 _
  -- normalizer constant and widths
  set K : ℕ := Fintype.card (Mon pc hh) with hKdef
  set Kc : ℕ := 2 ^ (Hm + 1) with hKc
  have hKK : K ≤ Kc := (card_mon_le pc hd hh).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  set σ : ℝ := ((pc.H : ℝ) + 5) * pc.pr.χ * e with hσ
  have hσ0 : 0 ≤ σ := by positivity
  have hHmR : (pc.H : ℝ) ≤ Hm := by exact_mod_cast hHm
  have hKcR : (K : ℝ) ≤ (2 : ℝ) ^ (Hm + 1) := by
    have : (K : ℝ) ≤ (Kc : ℝ) := by exact_mod_cast hKK
    simpa [hKc] using this
  have hKσ : (K : ℝ) * σ ≤ e / 64 := by
    have h1 : (K : ℝ) * (((pc.H : ℝ) + 5) * pc.pr.χ) ≤ (2 : ℝ) ^ (Hm + 1) * (((Hm : ℝ) + 5) * pc.pr.χ) :=
      mul_le_mul hKcR (mul_le_mul_of_nonneg_right (by linarith) hχ.le) (by positivity) (by positivity)
    have h2 : (2 : ℝ) ^ (Hm + 1) * (((Hm : ℝ) + 5) * pc.pr.χ) ≤ 1 / 64 := by nlinarith
    calc (K : ℝ) * σ = (K : ℝ) * (((pc.H : ℝ) + 5) * pc.pr.χ) * e := by rw [hσ]; ring
      _ ≤ 1 / 64 * e := mul_le_mul_of_nonneg_right (h1.trans h2) he0
      _ = e / 64 := by ring
  have hσe : σ ≤ e / 64 := by
    have h1 : ((pc.H : ℝ) + 5) * pc.pr.χ ≤ (2 : ℝ) ^ (Hm + 1) * (((Hm : ℝ) + 5) * pc.pr.χ) := by
      have h2p : (1 : ℝ) ≤ (2 : ℝ) ^ (Hm + 1) := one_le_pow₀ (by norm_num)
      have hHχ : ((pc.H : ℝ) + 5) * pc.pr.χ ≤ ((Hm : ℝ) + 5) * pc.pr.χ :=
        mul_le_mul_of_nonneg_right (by linarith) hχ.le
      exact hHχ.trans (le_mul_of_one_le_left (by positivity) h2p)
    have h2 : (2 : ℝ) ^ (Hm + 1) * (((Hm : ℝ) + 5) * pc.pr.χ) ≤ 1 / 64 := by nlinarith
    calc σ = ((pc.H : ℝ) + 5) * pc.pr.χ * e := rfl
      _ ≤ 1 / 64 * e := mul_le_mul_of_nonneg_right (h1.trans h2) he0
      _ = e / 64 := by ring
  have hdcb : ∀ α ∈ pc.base.monos hh, 0 < pc.base.dco hh α ∧ pc.base.dco hh α ≤ 1 / 2 ∧
      (pc.base.dco hh α)⁻¹ ≤ pc.base.Xr ^ σ :=
    fun α hα => dco_bounds pc hd hb hη hχ hχ1 hh (hwd hh) α hα
  set A0 : ℝ := (10 : ℝ) ^ (2 ^ (Hm + 1) + 1) with hA0
  have hCn : Cn pc hh ≤ A0 * X ^ (e / 64) := by
    have h1 := Cn_le pc hh σ hσ0 hX1 hdcb
    refine h1.trans ?_
    have h2 : (10 : ℝ) ^ (K + 1) ≤ A0 := pow_le_pow_right₀ (by norm_num) (by omega)
    have h3 : pc.base.Xr ^ ((K : ℝ) * σ) ≤ X ^ (e / 64) := hrp _ _ hKσ
    exact mul_le_mul h2 h3 (Real.rpow_nonneg (hbX ▸ hX0.le) _) (by positivity)
  have hCn0 : 0 ≤ Cn pc hh := by
    unfold Cn
    exact mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)
  have hS : ∑ α : Mon pc hh, 1 / (pc.base.dco hh α.1 * (N0 : ℝ)) ≤
      ((2 : ℝ) ^ (Hm + 1)) * X ^ (e / 64) / N0 := by
    have hN0p : (0 : ℝ) < N0 := by exact_mod_cast hN0
    have h1 : ∀ α : Mon pc hh, 1 / (pc.base.dco hh α.1 * (N0 : ℝ)) ≤ X ^ (e / 64) / N0 := by
      intro α
      obtain ⟨d0, -, d2⟩ := hdcb α.1 α.2
      rw [one_div, mul_inv, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (d2.trans (hrp _ _ hσe)) (by positivity)
    refine (Finset.sum_le_sum fun α _ => h1 α).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_assoc]
    exact mul_le_mul_of_nonneg_right hKcR (by positivity)
  have hS0 : 0 ≤ ∑ α : Mon pc hh, 1 / (pc.base.dco hh α.1 * (N0 : ℝ)) :=
    Finset.sum_nonneg fun α _ => by have := (hdcb α.1 α.2).1; positivity
  -- masses and costs
  have hjw0 : ∀ (x : ℤ) M k1 k2, 0 ≤ Q2.jw pc x M k1 k2 := fun x M k1 k2 => Q2.jw_nonneg pc x M k1 k2
  have hmF0 : 0 ≤ mF pc := by
    unfold mF
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => hjw0 _ _ _ _
  have hmR0 : 0 ≤ mR pc := by
    unfold mR
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => hjw0 _ _ _ _
  have hmRF : mR pc ≤ mF pc := by
    unfold mR mF
    refine Finset.sum_le_sum fun k1 _ => Finset.sum_le_sum fun k2 _ => ?_
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun x _ _ =>
      Finset.sum_nonneg fun M _ => hjw0 _ _ _ _
    intro x hx
    have : 2 * pc.b * pc.Xn ≤ pc.xN := by unfold PCtx.xN; nlinarith
    simp only [PCtx.xret, Finset.mem_Ico, Finset.mem_range] at hx ⊢
    omega
  set cost : ℝ := 2 * ((pc.base.G hh : ℝ) / pc.base.R hh) +
    ∑ j : Fin N, (pc.base.G (s.band j) : ℝ) / pc.base.R (s.band j) with hcost
  have hcost0 : 0 ≤ cost := by
    have : 0 ≤ ∑ j : Fin N, (pc.base.G (s.band j) : ℝ) / pc.base.R (s.band j) :=
      Finset.sum_nonneg fun j _ => by positivity
    simp only [hcost]; positivity
  have hcost : cost ≤ (4 + 2 * (Nmax : ℝ)) * X ^ (-(θY / 2)) := by
    have h1 : ∑ j : Fin N, (pc.base.G (s.band j) : ℝ) / pc.base.R (s.band j) ≤
        N * (2 * X ^ (-(θY / 2))) := by
      calc _ ≤ ∑ _j : Fin N, 2 * X ^ (-(θY / 2)) := Finset.sum_le_sum fun j _ => h6 _
        _ = N * (2 * X ^ (-(θY / 2))) := by simp
    have h2 := h6 hh
    have hNR : (N : ℝ) ≤ Nmax := by exact_mod_cast hN
    have hp : 0 ≤ X ^ (-(θY / 2)) := by positivity
    simp only [hcost]
    nlinarith
  -- Fejér order bounds
  have hH1 : X ^ (e / 4) ≤ (Hf hh : ℝ) + 1 := (Nat.lt_floor_add_one _).le
  have hH2 : (Hf hh : ℝ) + 1 ≤ 2 * X ^ (e / 4) := by
    have := hHfle hh
    have : 1 ≤ X ^ (e / 4) := Real.one_le_rpow hX1 (by positivity)
    linarith
  have hfin := num_final X e θY c1 Cm C5 (4 + 2 * (Nmax : ℝ)) A0 ((2 : ℝ) ^ (Hm + 1)) hX1' hθY
    (hθη hh) (hηc' _) (hηle _) hCm hC5 (by positivity) (by positivity) (by positivity)
    (Cn pc hh) (Hf hh) (pc.base.G hh) N0 (mF pc) (mR pc)
    (∑ α : Mon pc hh, 1 / (pc.base.dco hh α.1 * (N0 : ℝ))) cost
    hCn0 hCn hH1 hH2 (hGlow hh) hmF0 hmF hmR0 (hmRF.trans hmF) hS0 hS hN0' hcost0 hcost
  exact hcore.trans hfin

end

end H4L.PQMH
