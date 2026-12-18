import DigitSums.H4L.PQMH_Scale
import DigitSums.H4L.PQClose
import DigitSums.H4.IntPQC_high_bands_deleted

/-!
# Q10117 / mixed_harm, step 5f: `H4.IntPQ.MixedHarm`

The order of choices of `PRegimeQ` and the eventual conditions, around the one-scale bound
`H4L.PQMH.scale_bound`:

* `c1` (from `claimPQ_eq5quad`) is fixed before the regime, so `η₁ ≤ min c1 (1/1000)` is a
  constraint on `η₀`;
* `Hmax = ⌈4(3d+3)/Δ⌉` bounds the number of bands (`claimPQ_high_bands_deleted_Hbound`) and depends
  only on `m, k`, so `χ (2^{Hmax+1}(Hmax+5)) ≤ 1/64` is a constraint on `χ₀`;
* the saving is `θ = min(θ_Y/8, c1/2, 1/2000)` with `θ_Y = χ^{2 Hmax} η₁ ≤ η_h` for every band;
* `mF ≤ 1 + C_m` from `claimPQ_mass`; `ν₀` collects `ν ≥ 2/(χ^{2Hmax+1}η₁)` (so `4 w_h ≥ 1`),
  `X^{θ_Y/2} ≥ 2`, `X^{1/1000} ≥ 2`, `C_P ≤ ν`, and the thresholds of the two claims.

`claimPQ_stability` is not used.
-/

open Finset Polynomial
open scoped Classical
set_option linter.unusedVariables false

namespace H4L.PQ

open H4 H4.Int H4.IntP H4.IntPQ H4L.PQMH

/-- the small-parameter facts for the mixed harmonics, given the saving `c1` of `claimPQ_eq5quad`. -/
theorem mixed_harm_params (b : ℕ) (P : ℤ[X]) (c1 : ℝ) (hc1 : 0 < c1) :
    PRegimeQ b P (fun pp => 0 < pp.η1 ∧ pp.η1 ≤ c1 ∧ pp.η1 ≤ 1 / 1000 ∧ 0 < pp.χ ∧ pp.χ ≤ 1 ∧
      HaightOK P.natDegree pp.m pp.E ∧
      pp.χ * ((2 : ℝ) ^ (⌈4 * (3 * (P.natDegree : ℝ) + 3) / (2 * lam P.natDegree /
          (pp.m : ℝ) ^ pp.k)⌉₊ + 1) *
        ((⌈4 * (3 * (P.natDegree : ℝ) + 3) / (2 * lam P.natDegree /
          (pp.m : ℝ) ^ pp.k)⌉₊ : ℝ) + 5)) ≤ 1 / 64) := by
  intro m E hE a0 c0 l' ha hc0 CP hCP
  refine ⟨0, fun k _ _ => ⟨min c1 (1 / 1000), lt_min hc1 (by norm_num), fun η1 h1 h2 => ?_⟩⟩
  set Hm : ℕ := ⌈4 * (3 * (P.natDegree : ℝ) + 3) / (2 * lam P.natDegree / (m : ℝ) ^ k)⌉₊ with hHm
  have hA : (0 : ℝ) < (2 : ℝ) ^ (Hm + 1) * ((Hm : ℝ) + 5) := by positivity
  refine ⟨min 1 (1 / (64 * ((2 : ℝ) ^ (Hm + 1) * ((Hm : ℝ) + 5)))), lt_min one_pos (by positivity),
    fun χ h3 h4 => ⟨h1, (h2.trans_le (min_le_left _ _)).le, (h2.trans_le (min_le_right _ _)).le,
      h3, (h4.trans_le (min_le_left _ _)).le, hE, ?_⟩⟩
  have h5 : χ ≤ 1 / (64 * ((2 : ℝ) ^ (Hm + 1) * ((Hm : ℝ) + 5))) :=
    (h4.trans_le (min_le_right _ _)).le
  show χ * ((2 : ℝ) ^ (Hm + 1) * ((Hm : ℝ) + 5)) ≤ 1 / 64
  rw [le_div_iff₀ (by positivity)] at h5
  linarith

set_option maxHeartbeats 4000000 in
/-- **`H4.IntPQ.MixedHarm`**: the harmonics of the mixed phase at `ω ≠ 0` for the `d = 2` pair are
power-small on average over the pair sampling law. -/
theorem mixed_harm : H4.IntPQ.MixedHarm := by
  intro h5 hst hms b hb P hd hlead γ hγ D u hu
  obtain ⟨c1, hc1, H5⟩ := h5 b hb P hd hlead γ hγ D u hu
  have H := pregimeQ_and H5 (pregimeQ_and (hms b hb P hd hlead γ hγ D u hu)
    (mixed_harm_params b P c1 hc1))
  refine pregimeQ_mono H ?_
  intro pp ⟨hE5, hMs, hη1, hηc, hη', hχ, hχ1, hE, hχs⟩ ν1 bands hbands
  obtain ⟨C5, hC5, ν5, h5b⟩ := hE5 ν1 bands hbands
  obtain ⟨cm, hcm, Cm, hCm, νm, hmass⟩ := hMs ν1 bands hbands
  set d := P.natDegree with hdd
  set Hmax : ℕ := ⌈4 * (3 * (d : ℝ) + 3) / (2 * lam d / (pp.m : ℝ) ^ pp.k)⌉₊ with hHmax
  have hm1 : 1 ≤ pp.m := hE.1
  set θY : ℝ := pp.χ ^ (2 * Hmax) * pp.η1 with hθYdef
  have hθY : 0 < θY := by positivity
  set cs : ℝ := pp.χ ^ (2 * Hmax + 1) * pp.η1 with hcs
  have hcs0 : 0 < cs := by positivity
  set θ : ℝ := min (min (θY / 8) (c1 / 2)) (1 / 2000) with hθdef
  have hθ : 0 < θ := lt_min (lt_min (by positivity) (by positivity)) (by norm_num)
  refine ⟨θ, hθ, 1 / 100000, by norm_num, fun ℓ hℓ hℓ1 Nmax => ?_⟩
  set A1 : ℝ := (10 : ℝ) ^ (2 ^ (Hmax + 1) + 1) with hA1
  set C : ℝ := A1 * (4 * (1 + Cm) + 4 * C5) + (1 + Cm) * (A1 * (16 + 2 * ((2 : ℝ) ^ (Hmax + 1)))) +
    (1 + Cm) * (4 + 2 * (Nmax : ℝ)) with hCdef
  have hC0 : 0 ≤ C := by positivity
  obtain ⟨νa, hνa⟩ := claimP_high_bands_deleted_tend b hb (θY / 2) (by positivity) 2
  obtain ⟨νb, hνb⟩ := claimP_high_bands_deleted_tend b hb (1 / 1000) (by norm_num) 2
  set ν0 : ℕ := ν1 + ν5 + νm + pp.CP + 1 + ⌈2 / cs⌉₊ + νa + νb with hν0
  refine ⟨C, hC0, ν0, fun ν hν K hK N hN s hs l n hl1 hl2 hn1 hn2 v hv i ω hω m hm hmY => ?_⟩
  have hν1 : ν1 ≤ ν := by omega
  have hνone : 1 ≤ ν := by omega
  have hνCP : pp.CP ≤ ν := by omega
  set pc : PCtx := ⟨b, P, pp.at b ν K, ν, K, bands ν K⟩ with hpc
  have hB : BandsOKP pc.P pc.pr pc.ν pc.t pc.bd := hbands ν hν1 K hK
  have hK1 : 1 ≤ K := Kok_one_le hb hu hK
  obtain ⟨ht0, ht2⟩ := tv_bounds hb hνone hK1 hK.2
  have hH : pc.H ≤ Hmax :=
    claimPQ_high_bands_deleted_Hbound P (by omega) (pp.at b ν K) hm1 ν (tv b ν K) ht0 ht2
      (bands ν K) hB hνCP hνone
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have hX1 : (1 : ℝ) ≤ (b : ℝ) ^ ν := one_le_pow₀ hb1.le
  -- mass
  have hmF : mF pc ≤ 1 + Cm := by
    have h := (hmass ν (by omega) K hK).1
    have hp : ((b : ℝ) ^ ν) ^ (-cm) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hX1 (by linarith)
    have h' : mF pc - 1 ≤ Cm * ((b : ℝ) ^ ν) ^ (-cm) := (le_abs_self _).trans h
    have : Cm * ((b : ℝ) ^ ν) ^ (-cm) ≤ Cm := by
      calc Cm * ((b : ℝ) ^ ν) ^ (-cm) ≤ Cm * 1 := mul_le_mul_of_nonneg_left hp hCm
        _ = Cm := mul_one _
    linarith
  -- eq5quad at this scale
  have H5at : Eq5At pc c1 C5 := fun h j p hp1 hp2 v' hv' hv'' n' hn' uu huu =>
    h5b ν (by omega) K hK h j p hp1 hp2 v' hv' hv'' n' hn' uu huu
  -- η-facts
  have hχle : ∀ e1 e2 : ℕ, e1 ≤ e2 → pp.χ ^ e2 ≤ pp.χ ^ e1 := fun e1 e2 he =>
    pow_le_pow_of_le_one hχ.le hχ1 he
  have hθη : ∀ hh : Fin pc.base.H, θY ≤ pc.base.η hh := by
    intro hh
    have hh' : (hh : ℕ) < Hmax := lt_of_lt_of_le hh.2 hH
    show pp.χ ^ (2 * Hmax) * pp.η1 ≤ pp.χ ^ (2 * (hh : ℕ)) * pp.η1
    exact mul_le_mul_of_nonneg_right (hχle _ _ (by omega)) hη1.le
  have hwd : ∀ hh : Fin pc.base.H, 1 ≤ 4 * pc.base.wd hh := by
    intro hh
    have hh' : (hh : ℕ) < Hmax := lt_of_lt_of_le hh.2 hH
    have hcsle : cs ≤ pp.χ * (pp.χ ^ (2 * (hh : ℕ)) * pp.η1) := by
      show pp.χ ^ (2 * Hmax + 1) * pp.η1 ≤ pp.χ * (pp.χ ^ (2 * (hh : ℕ)) * pp.η1)
      rw [← mul_assoc, ← pow_succ']
      exact mul_le_mul_of_nonneg_right (hχle _ _ (by omega)) hη1.le
    have hνc : 2 / cs ≤ (ν : ℝ) := by
      have := Nat.le_ceil (2 / cs)
      have h2 : ((⌈2 / cs⌉₊ : ℕ) : ℝ) ≤ ν := by exact_mod_cast (show ⌈2 / cs⌉₊ ≤ ν by omega)
      linarith
    have h2 : 2 ≤ cs * ν := by
      rw [div_le_iff₀ hcs0] at hνc
      linarith
    show 1 ≤ 4 * (pp.χ * (pp.χ ^ (2 * (hh : ℕ)) * pp.η1) * ν)
    have : cs * ν ≤ pp.χ * (pp.χ ^ (2 * (hh : ℕ)) * pp.η1) * ν :=
      mul_le_mul_of_nonneg_right hcsle (by positivity)
    linarith
  have hX2 : 2 ≤ pc.Xr ^ (θY / 2) := hνa ν (by omega)
  have hX3 : 2 ≤ pc.Xr ^ (1 / 1000 : ℝ) := hνb ν (by omega)
  have hsb := scale_bound pc hd hb hK1 hνone hη1 hη' hχ hχ1 Hmax hH hχs c1 C5 Cm θY hc1 hC5 hCm
    hθY hηc H5at hmF hθη hX2 hX3 hwd hB ℓ hℓ (by linarith) Nmax N hN s hs l n hl1 hl2 v i ω hω m
    hm hmY
  exact hsb

end H4L.PQ

#print axioms H4L.PQ.mixed_harm
