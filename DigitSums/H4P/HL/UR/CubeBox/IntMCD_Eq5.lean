import DigitSums.H4P.HL.UR.CubeBox.IntMCD_Eq5Coef
import DigitSums.H4P.HL.UR.CubeBox.IntMCEq9MixedGen

/-!
# Duet D (20 Dec): `Eq5MCP` PROVED (INT (5) for `P̂ = P(m · + ρ₀)` under `W⁺/Z⁺`)

The rerun of `IntU.eq5_scaleU` for the `S⁺` weight, as `eq4MCP_of_mode` reran `eq4_varianceU`
(G3-CORNERS §4 "(5): for `P̂`", §16):
* `eq5_fourier` (PROVED): Fourier expansion of `W⁺` on the box `|n| ≤ N` (`MC.WP_trunc`), `Z⁺ ≥ 1`:
  the `W⁺/Z⁺` mean of `e(ψ)` is at most the lost tail mass plus `mass ·` (the worst mode sum);
* `cf_window` (PROVED): for every mode `n` of the box `|n| ≤ X^{1/10}` (zero modes included) the
  coefficient of `x^{d-3} M^2` of `Φ_n + ψ̂` lies in `[1/(2b^B), (|c'|+1) X^{0.012}/b^B]`: `ψ̂`
  contributes `v b^{2a_h} c'/b^B` with `c' = C(d-1,2) d a_d m^d` (`ρ₀`-free), the weight only through
  `S⁺` slots `(2, j, j' ≤ 1, D)` with `D ≥ .898ν − 1` (`MC.activeP_D2`), whose `Q̂`-coefficients
  cost `(m + |ρ₀|)^d ≤ (2b)^d X^{1/100}` (`η = 1/(100 d)`: the offset exponent of `Eq5MCP`);
* `eq5_mode_abs` (part 1) then bounds each mode sum by `X^{-τ₀}`;
* **`eq5MCP_holds : Eq5MCP b d q`** (PROVED), `c₁ = min(1/40, τ₀/2)` after `k`, before `η₁`
  (`η₀ = c₁/10` gives `10η₁ < c₁`). `SepOK⁺` is not used (INT (5) needs no separation);
-/

open Finset Polynomial

namespace H4P.HL.UR.DC.IntMCD

open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.MultiCorner H4P.HL.UR.DC.IntMC
open H4 H4.Int H4.IntU
open scoped Classical

noncomputable section

set_option maxHeartbeats 2000000 in
/-- **PROVED**: the Fourier part of INT (5) for `W⁺/Z⁺` (port of the second half of
`IntU.eq5_scaleU`). -/
theorem eq5_fourier (ct : Ctx) (mf : ℕ) {q : ℕ} (ρ : (Fin q → Bool) → ℤ) (hmf : mf ≠ 0)
    (hb : 2 ≤ ct.b) (N : ℕ) (hσ : ∀ τ : IntMC.MC.activeP ct, 1 * IntMC.MC.sigP ct τ.1 ≤ 1 / 2)
    (ψ : ℤ → ℕ → ℝ) (Bm : ℝ) (hBm : 0 ≤ Bm)
    (hmode : ∀ n ∈ IntMC.MC.boxP ct N,
      ‖∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ ct.Mset,
          Spec.e (IntMC.MC.PhiM ct mf ρ n x M + ψ x M)‖
        ≤ ((4 * ct.Xn : ℕ) : ℝ) * (ct.Mset.card : ℝ) * Bm) :
    ‖∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ ct.Mset,
        ((IntMC.MC.jwP ct mf ρ x M : ℝ) : ℂ) * Spec.e (ψ x M)‖
      ≤ (IntMC.MC.massP ct 1 - IntMC.MC.tmassP ct 1 N) + IntMC.MC.massP ct 1 * Bm := by
  have hM := ct.claim_eq4_Mset_nonempty hb
  have hX : 0 < ct.Xn := pow_pos (by omega) _
  set K : ℝ := ((4 * ct.Xn : ℕ) : ℝ) * (ct.Mset.card : ℝ) with hK
  have hK0 : 0 < K := by
    have : (0 : ℝ) < (ct.Mset.card : ℝ) := by exact_mod_cast hM.card_pos
    have : (0 : ℝ) < ((4 * ct.Xn : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 4 * ct.Xn)
    positivity
  have hKe : (4 * (ct.Xn : ℝ) * ct.Mset.card) = K := by rw [hK]; push_cast; ring
  have hZ1 : 1 ≤ IntMC.MC.ZP ct mf 1 := IntMC.MC.ZP_one_le ct mf hb
  have hZ0 : 0 < IntMC.MC.ZP ct mf 1 := by linarith
  set ε : ℝ := IntMC.MC.massP ct 1 - IntMC.MC.tmassP ct 1 N with hε
  set Tr : ℤ → ℕ → ℂ := fun x M => ∑ n ∈ IntMC.MC.boxP ct N,
    (IntMC.MC.cP ct 1 n : ℂ) * Spec.e (IntMC.MC.PhiM ct mf ρ n x M) with hTr
  have hW : ∀ (x : ℤ) (M : ℕ), ‖((IntMC.MC.WP ct mf ρ 1 x M : ℝ) : ℂ) - Tr x M‖ ≤ ε :=
    fun x M => IntMC.MC.WP_trunc ct mf ρ hb 1 one_pos hσ N x M
  -- the weight on the range
  have hjw : ∀ x ∈ Finset.range (4 * ct.Xn), ∀ M : ℕ,
      IntMC.MC.jwP ct mf ρ x M = IntMC.MC.WP ct mf ρ 1 x M / IntMC.MC.ZP ct mf 1 / K := by
    intro x hx M
    have hx' : x < 4 * ct.Xn := Finset.mem_range.mp hx
    unfold IntMC.MC.jwP IntMC.MC.WextP
    rw [if_pos ⟨by positivity, by exact_mod_cast hx'⟩, hKe]
  set T : ℂ := ∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ ct.Mset,
      ((IntMC.MC.WP ct mf ρ 1 x M : ℝ) : ℂ) * Spec.e (ψ x M) with hT
  have hST : ∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ ct.Mset,
        ((IntMC.MC.jwP ct mf ρ x M : ℝ) : ℂ) * Spec.e (ψ x M)
      = ((IntMC.MC.ZP ct mf 1 * K)⁻¹ : ℝ) * T := by
    rw [hT, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun M _ => ?_
    rw [hjw x hx M]
    push_cast
    field_simp
  have hsplit : T = ∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ ct.Mset,
        (((IntMC.MC.WP ct mf ρ 1 x M : ℝ) : ℂ) - Tr x M) * Spec.e (ψ x M) +
      ∑ n ∈ IntMC.MC.boxP ct N, (IntMC.MC.cP ct 1 n : ℂ) *
        ∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ ct.Mset,
          Spec.e (IntMC.MC.PhiM ct mf ρ n x M + ψ x M) := by
    have hTe : ∀ (x : ℤ) (M : ℕ), Tr x M * Spec.e (ψ x M) =
        ∑ n ∈ IntMC.MC.boxP ct N, (IntMC.MC.cP ct 1 n : ℂ) *
          Spec.e (IntMC.MC.PhiM ct mf ρ n x M + ψ x M) := by
      intro x M
      rw [hTr, Finset.sum_mul]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [H4.e_add]; ring
    have h2 : ∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ ct.Mset, Tr x M * Spec.e (ψ x M) =
        ∑ n ∈ IntMC.MC.boxP ct N, (IntMC.MC.cP ct 1 n : ℂ) *
          ∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ ct.Mset,
            Spec.e (IntMC.MC.PhiM ct mf ρ n x M + ψ x M) := by
      simp_rw [hTe, Finset.mul_sum]
      have hc : ∀ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ ct.Mset, ∑ n ∈ IntMC.MC.boxP ct N,
            (IntMC.MC.cP ct 1 n : ℂ) * Spec.e (IntMC.MC.PhiM ct mf ρ n (x : ℤ) M + ψ (x : ℤ) M)
          = ∑ n ∈ IntMC.MC.boxP ct N, ∑ M ∈ ct.Mset, (IntMC.MC.cP ct 1 n : ℂ) *
            Spec.e (IntMC.MC.PhiM ct mf ρ n (x : ℤ) M + ψ (x : ℤ) M) := fun x _ => Finset.sum_comm
      rw [Finset.sum_congr rfl hc]
      exact Finset.sum_comm
    rw [← h2, hT, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun M _ => ?_
    ring
  have hε0 : 0 ≤ ε := by
    have := IntMC.MC.tmassP_le ct hb 1 one_pos hσ N
    rw [hε]; linarith
  have hmass0 : 0 ≤ IntMC.MC.massP ct 1 :=
    Finset.prod_nonneg fun τ _ => (inv_pos.mpr (mul_pos one_pos
      (IntMC.MC.sigP_pos ct hb τ.1))).le
  have hTb : ‖T‖ ≤ K * ε + IntMC.MC.massP ct 1 * (K * Bm) := by
    rw [hsplit]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (norm_sum_le _ _).trans ?_
      calc ∑ x ∈ Finset.range (4 * ct.Xn), ‖∑ M ∈ ct.Mset,
            (((IntMC.MC.WP ct mf ρ 1 x M : ℝ) : ℂ) - Tr x M) * Spec.e (ψ x M)‖
          ≤ ∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ ct.Mset, ε := by
            refine Finset.sum_le_sum fun x _ => (norm_sum_le _ _).trans
              (Finset.sum_le_sum fun M _ => ?_)
            rw [norm_mul, H4.norm_e, mul_one]; exact hW x M
        _ = K * ε := by
            rw [Finset.sum_const, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
              nsmul_eq_mul, hK]
            push_cast; ring
    · refine (norm_sum_le _ _).trans ?_
      calc ∑ n ∈ IntMC.MC.boxP ct N, ‖(IntMC.MC.cP ct 1 n : ℂ) *
            ∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ ct.Mset,
              Spec.e (IntMC.MC.PhiM ct mf ρ n x M + ψ x M)‖
          ≤ ∑ n ∈ IntMC.MC.boxP ct N, IntMC.MC.cP ct 1 n * (K * Bm) := by
            refine Finset.sum_le_sum fun n hn => ?_
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (IntMC.MC.cP_nonneg ct 1 n)]
            exact mul_le_mul_of_nonneg_left (hmode n hn) (IntMC.MC.cP_nonneg ct 1 n)
        _ = IntMC.MC.tmassP ct 1 N * (K * Bm) := by
            rw [← Finset.sum_mul, IntMC.MC.boxP_sum]
        _ ≤ IntMC.MC.massP ct 1 * (K * Bm) :=
            mul_le_mul_of_nonneg_right (IntMC.MC.tmassP_le ct hb 1 one_pos hσ N) (by positivity)
  rw [hST, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [mul_inv]
  calc (IntMC.MC.ZP ct mf 1)⁻¹ * K⁻¹ * ‖T‖ ≤ 1 * K⁻¹ * (K * ε + IntMC.MC.massP ct 1 * (K * Bm)) := by
        gcongr
        exact inv_le_one_of_one_le₀ hZ1
    _ = ε + IntMC.MC.massP ct 1 * Bm := by field_simp

/-- the three facts about `b^B` used by INT (5) (`Bex`: `B = ⌊ν/20⌋` for `d = 3`, `⌊ν/2⌋` else). -/
theorem bB_facts (b : ℕ) (hb : 2 ≤ b) (d ν : ℕ) :
    (b : ℝ) ^ Bex d ν ≤ ((b : ℝ) ^ ν) ^ (1 / 2 : ℝ) ∧
    (d = 3 → (b : ℝ) ^ Bex d ν ≤ ((b : ℝ) ^ ν) ^ (1 / 20 : ℝ)) ∧
    ((b : ℝ) ^ ν) ^ (1 / 20 : ℝ) ≤ b * (b : ℝ) ^ Bex d ν := by
  have hb1 : 1 ≤ b := by omega
  have hνR : (0 : ℝ) ≤ ν := Nat.cast_nonneg _
  refine ⟨?_, ?_, ?_⟩
  · apply claim_eq5_powle b ν _ hb1
    unfold Bex; split_ifs
    · exact (Nat.floor_le (by positivity)).trans (by nlinarith)
    · exact (Nat.floor_le (by positivity)).trans (by nlinarith)
  · intro h3
    apply claim_eq5_powle b ν _ hb1
    unfold Bex; rw [if_pos h3]
    exact (Nat.floor_le (by positivity)).trans (by nlinarith)
  · have : ((b : ℝ) ^ ν) ^ (1 / 20 : ℝ) ≤ (b : ℝ) ^ (Bex d ν + 1) := by
      apply claim_eq5_powge b ν _ hb1
      push_cast
      unfold Bex; split_ifs
      · have := Nat.lt_floor_add_one ((0.05 : ℝ) * ν); nlinarith
      · have := Nat.lt_floor_add_one ((0.5 : ℝ) * ν); nlinarith
    rw [pow_succ] at this; linarith [mul_comm (b : ℝ) ((b : ℝ) ^ Bex d ν)]

/-- `b^{-(.898ν - 1)} = b X^{-.898}`. -/
theorem bpow_Dl (b ν : ℕ) (hb : 1 ≤ b) :
    (b : ℝ) ^ (-((898 / 1000 : ℝ) * ν - 1)) = b * ((b : ℝ) ^ ν) ^ (-(898 / 1000 : ℝ)) := by
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have e : (b : ℝ) * ((b : ℝ) ^ ν) ^ (-(898 / 1000 : ℝ)) = (b : ℝ) ^ (1 + (ν : ℝ) * (-(898 / 1000))) := by
    rw [Real.rpow_add hb0, Real.rpow_one, ← Real.rpow_natCast (b : ℝ) ν, ← Real.rpow_mul hb0.le]
  rw [e]; congr 1; ring

/-- the constant `C(d-1,2) a_d b^d d` bounding `|c'|` uniformly in `m ≤ b`. -/
def KcP (ct : Ctx) : ℝ :=
  (((ct.d - 3 + 2).choose 2 : ℕ) : ℝ) * (ct.P.leadingCoeff : ℝ) * (ct.b : ℝ) ^ ct.d *
    (((ct.d - 3 + 2 : ℕ) : ℝ) + 1)

/-- `‖P^{[2]}‖₁ + ‖P^{[3]}‖₁`. -/
def LhP (ct : Ctx) : ℝ := l1 (hasseDeriv 2 ct.P) + l1 (hasseDeriv 3 ct.P)

/-- the constant of the weight part of the `x^{d-3} M^2` coefficient. -/
def K2P (ct : Ctx) (A : ℕ) : ℝ :=
  ((ct.d : ℝ) + 1) * A * ct.b * (ct.b : ℝ) ^ ct.d * LhP ct * (2 * (ct.b : ℝ)) ^ ct.d

theorem LhP_nonneg (ct : Ctx) : 0 ≤ LhP ct := add_nonneg (l1_nonneg _) (l1_nonneg _)

set_option maxHeartbeats 4000000 in
/-- **PROVED**: the coefficient of `x^{d-3} M^2` of `Φ_n + ψ̂` lies in the window of
`eq5_mode_abs`, for every mode `n` with `|n| ≤ X^{1/10}` (zero modes included). -/
theorem cf_window (ct : Ctx) (mf : ℕ) (hb : 2 ≤ ct.b) (hd : 3 ≤ ct.d) (hmf1 : 1 ≤ mf)
    (hmfb : mf ≤ ct.b)
    (hE : HaightOK ct.P.natDegree ct.pr.m ct.pr.E) (ha1 : lam ct.P.natDegree ≤ ct.pr.a0)
    (ha2 : ct.pr.a0 ≤ 2 * lam ct.P.natDegree) (hB : BandsOK ct.P ct.pr ct.ν ct.bd)
    (hlead : 0 < ct.P.leadingCoeff)
    (c : ℤ) (hc : |(c : ℝ)| ≤ ct.Xr ^ (1 / (100 * (ct.d : ℝ))))
    (A : ℕ) (hA : (IntMC.MC.activeP ct).card ≤ A)
    (n : IntMC.MC.activeP ct → ℤ) (hn : ∀ τ, |(n τ : ℝ)| ≤ ct.Xr ^ (1 / 10 : ℝ))
    (h : ℕ) (hh : h < ct.H) (v : ℤ) (hv0 : v ≠ 0) (hv : |(v : ℝ)| ≤ ct.Xr ^ (0.01 : ℝ))
    (hbig : 2 * K2P ct A ≤ ct.Xr ^ (288 / 1000 : ℝ)) :
    1 / (2 * (ct.b : ℝ) ^ ct.B) ≤ |cfP ct mf c n h v (ct.d - 3) 2| ∧
      |cfP ct mf c n h v (ct.d - 3) 2| ≤ (KcP ct + 1) * ct.Xr ^ (12 / 1000 : ℝ) / (ct.b : ℝ) ^ ct.B := by
  set X : ℝ := ct.Xr with hXdef
  have hX1 : 1 ≤ X := ct.claim_eq4_Xr_ge_one hb
  have hX0 : 0 < X := by linarith
  have hb1 : 1 ≤ ct.b := by omega
  have hbR : (1 : ℝ) ≤ ct.b := by exact_mod_cast hb1
  have hb0 : (0 : ℝ) < ct.b := by linarith
  have rp : ∀ s t : ℝ, X ^ s * X ^ t = X ^ (s + t) := fun s t => (Real.rpow_add hX0 s t).symm
  have rmono : ∀ s t : ℝ, s ≤ t → X ^ s ≤ X ^ t := fun s t hst =>
    Real.rpow_le_rpow_of_exponent_le hX1 hst
  have rpos : ∀ s : ℝ, 0 < X ^ s := fun s => Real.rpow_pos_of_pos hX0 s
  set bB : ℝ := (ct.b : ℝ) ^ ct.B with hbB
  have hbB0 : 0 < bB := by positivity
  obtain ⟨hBhalf, -, -⟩ := bB_facts ct.b hb ct.d ct.ν
  change bB ≤ X ^ (1 / 2 : ℝ) at hBhalf
  have hdR : (3 : ℝ) ≤ ct.d := by exact_mod_cast hd
  have hdR' : (3 : ℝ) ≤ ct.P.natDegree := hdR
  have hlam1 : lam ct.P.natDegree ≤ 1 / 3000 := by
    unfold lam; rw [div_le_div_iff₀ (by nlinarith) (by norm_num)]
    nlinarith
  have hmf0 : mf ≠ 0 := by omega
  -- the ψ̂ part
  set c' : ℤ := (hasseDeriv 2 (derivative (ct.P.comp (Polynomial.C (mf : ℤ) * Polynomial.X +
      Polynomial.C c)))).coeff
      (ct.d - 3) with hc'
  have hc'e := MC.psiP_coeff ct mf hmf0 hd c
  rw [← hc'] at hc'e
  have hc'0 : c' ≠ 0 := by
    rw [hc'e]
    refine mul_ne_zero (mul_ne_zero ?_ (mul_ne_zero hlead.ne' ?_)) ?_
    · exact_mod_cast (Nat.choose_pos (by omega)).ne'
    · exact pow_ne_zero _ (by exact_mod_cast hmf0)
    · have : (0 : ℤ) < ((ct.d - 3 + 2 : ℕ) : ℤ) + 1 := by positivity
      exact this.ne'
  have hc'1 : (1 : ℝ) ≤ |(c' : ℝ)| := by
    have := Int.one_le_abs hc'0
    rw [← Int.cast_abs]; exact_mod_cast this
  have hcR : ((c' : ℤ) : ℝ) = (((ct.d - 3 + 2).choose 2 : ℕ) : ℝ) *
      ((ct.P.leadingCoeff : ℝ) * (mf : ℝ) ^ ct.d) * (((ct.d - 3 + 2 : ℕ) : ℝ) + 1) := by
    rw [hc'e]; push_cast; ring
  have hc'K : |(c' : ℝ)| ≤ KcP ct := by
    rw [hcR, KcP]
    have hl0 : (0 : ℝ) < (ct.P.leadingCoeff : ℝ) := by exact_mod_cast hlead
    have hmb : (mf : ℝ) ^ ct.d ≤ (ct.b : ℝ) ^ ct.d :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hmfb) _
    have hk0 : (0 : ℝ) < ((ct.d - 3 + 2 : ℕ) : ℝ) + 1 := by positivity
    have hch : (0 : ℝ) ≤ (((ct.d - 3 + 2).choose 2 : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg hch (mul_nonneg hl0.le (by positivity))) hk0.le)]
    calc (((ct.d - 3 + 2).choose 2 : ℕ) : ℝ) * ((ct.P.leadingCoeff : ℝ) * (mf : ℝ) ^ ct.d) *
          (((ct.d - 3 + 2 : ℕ) : ℝ) + 1)
        ≤ (((ct.d - 3 + 2).choose 2 : ℕ) : ℝ) * ((ct.P.leadingCoeff : ℝ) * (ct.b : ℝ) ^ ct.d) *
          (((ct.d - 3 + 2 : ℕ) : ℝ) + 1) := by
          apply mul_le_mul_of_nonneg_right _ hk0.le
          apply mul_le_mul_of_nonneg_left _ hch
          exact mul_le_mul_of_nonneg_left hmb hl0.le
      _ = _ := by ring
  set G : ℝ := (v : ℝ) * (ct.b : ℝ) ^ (2 * ct.bd.a h) / bB * (c' : ℝ) with hG
  have hv1 : (1 : ℝ) ≤ |(v : ℝ)| := by
    have := Int.one_le_abs hv0
    rw [← Int.cast_abs]; exact_mod_cast this
  have hba1 : (1 : ℝ) ≤ (ct.b : ℝ) ^ (2 * ct.bd.a h) := one_le_pow₀ hbR
  have ha_le := claim_eq5_a_le ct.P ct.pr ct.ν ct.bd hE ha1 ha2 hB h hh
  have hba2 : (ct.b : ℝ) ^ (2 * ct.bd.a h) ≤ X ^ (1 / 500 : ℝ) := by
    apply claim_eq5_powle ct.b ct.ν _ hb1
    push_cast; nlinarith
  have hGlo : 1 / bB ≤ |G| := by
    rw [hG, abs_mul, abs_div, abs_mul, abs_of_pos hbB0,
      abs_of_pos (by positivity : (0 : ℝ) < (ct.b : ℝ) ^ (2 * ct.bd.a h))]
    rw [div_le_iff₀ hbB0]
    have : 1 ≤ |(v : ℝ)| * (ct.b : ℝ) ^ (2 * ct.bd.a h) := by nlinarith
    field_simp
    nlinarith
  have hvX : |(v : ℝ)| ≤ X ^ (1 / 100 : ℝ) := by
    have e : (1 / 100 : ℝ) = 0.01 := by norm_num
    rw [e]; exact hv
  have hGhi : |G| ≤ X ^ (12 / 1000 : ℝ) * KcP ct / bB := by
    rw [hG, abs_mul, abs_div, abs_mul, abs_of_pos hbB0,
      abs_of_pos (by positivity : (0 : ℝ) < (ct.b : ℝ) ^ (2 * ct.bd.a h))]
    rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ hbB0.le
    have e : X ^ (12 / 1000 : ℝ) = X ^ (1 / 100 : ℝ) * X ^ (1 / 500 : ℝ) := by
      rw [rp]; norm_num
    rw [e]
    have := mul_le_mul hvX hba2 (by positivity) (rpos _).le
    exact mul_le_mul this hc'K (abs_nonneg _) (by positivity)
  -- the weight part
  set η : ℝ := 1 / (100 * (ct.d : ℝ)) with hη
  have hη0 : 0 < η := by positivity
  have hXη1 : 1 ≤ X ^ η := Real.one_le_rpow hX1 hη0.le
  have hXηd : (X ^ η) ^ ct.d = X ^ (1 / 100 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hX0.le]
    congr 1; rw [hη]; field_simp
  have hR : ((mf : ℝ) + |(c : ℝ)|) ^ ct.d ≤ (2 * (ct.b : ℝ)) ^ ct.d * X ^ (1 / 100 : ℝ) := by
    have h1 : (mf : ℝ) + |(c : ℝ)| ≤ 2 * (ct.b : ℝ) * X ^ η := by
      have : (mf : ℝ) ≤ ct.b := by exact_mod_cast hmfb
      nlinarith
    calc ((mf : ℝ) + |(c : ℝ)|) ^ ct.d ≤ (2 * (ct.b : ℝ) * X ^ η) ^ ct.d :=
          pow_le_pow_left₀ (by positivity) h1 _
      _ = (2 * (ct.b : ℝ)) ^ ct.d * X ^ (1 / 100 : ℝ) := by rw [mul_pow, hXηd]
  set Tt : ℝ := A * X ^ (1 / 10 : ℝ) * (ct.b * X ^ (-(898 / 1000 : ℝ))) *
    ((ct.b : ℝ) ^ ct.d * (LhP ct * ((2 * (ct.b : ℝ)) ^ ct.d * X ^ (1 / 100 : ℝ)))) with hTt
  have hTt0 : 0 ≤ Tt := by
    have := LhP_nonneg ct
    positivity
  have hterm : ∀ j ∈ range (ct.d + 1),
      |IntMC.MC.gP ct mf n 2 j * ((((IntMC.MC.Qh ct mf c (2 + j)).coeff (ct.d - 3) : ℤ)) : ℝ)| ≤ Tt := by
    intro j _
    by_cases hj : 2 ≤ j
    · rw [IntMC.MC.Qh_coeff_high ct mf c _ _ (by omega)]
      simpa using hTt0
    · have hj1 : j ≤ 1 := by omega
      have hg := IntMC.MC.gP_upper ct mf hb hmf1 n 2 j ((898 / 1000 : ℝ) * ct.ν - 1)
        (X ^ (1 / 10 : ℝ))
        (fun τ hr hjj => by
          have := MC.activeP_D2 ct hb1 hE ha1 ha2 hB hlam1 τ.1 τ.2 hr (by omega)
          linarith) hn
      rw [bpow_Dl ct.b ct.ν hb1] at hg
      change |IntMC.MC.gP ct mf n 2 j| ≤ ((IntMC.MC.activeP ct).card : ℝ) * X ^ (1 / 10 : ℝ) *
        (ct.b * X ^ (-(898 / 1000 : ℝ))) at hg
      have hcard : ((IntMC.MC.activeP ct).card : ℝ) ≤ A := by exact_mod_cast hA
      have hg' : |IntMC.MC.gP ct mf n 2 j| ≤ A * X ^ (1 / 10 : ℝ) * (ct.b * X ^ (-(898 / 1000 : ℝ))) :=
        hg.trans (by gcongr)
      have hq := MC.Qh_coeff_le ct mf c (2 + j) (ct.d - 3) hmf1
      have hmpow : (mf : ℝ) ^ (2 + j) ≤ (ct.b : ℝ) ^ ct.d := by
        calc (mf : ℝ) ^ (2 + j) ≤ (ct.b : ℝ) ^ (2 + j) :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hmfb) _
          _ ≤ (ct.b : ℝ) ^ ct.d := pow_le_pow_right₀ hbR (by omega)
      have hl1 : l1 (hasseDeriv (2 + j) ct.P) ≤ LhP ct := by
        unfold LhP
        rcases (by omega : j = 0 ∨ j = 1) with h0 | h0 <;> subst h0
        · linarith [l1_nonneg (hasseDeriv 3 ct.P)]
        · linarith [l1_nonneg (hasseDeriv 2 ct.P)]
      have hq' : |((((IntMC.MC.Qh ct mf c (2 + j)).coeff (ct.d - 3) : ℤ)) : ℝ)| ≤
          (ct.b : ℝ) ^ ct.d * (LhP ct * ((2 * (ct.b : ℝ)) ^ ct.d * X ^ (1 / 100 : ℝ))) := by
        refine hq.trans ?_
        have := l1_nonneg (hasseDeriv (2 + j) ct.P)
        have := LhP_nonneg ct
        gcongr
      rw [abs_mul, hTt]
      exact mul_le_mul hg' hq' (abs_nonneg _) (by positivity)
  have hAP : |IntMC.MC.AP ct mf c n 2 (ct.d - 3)| ≤ ((ct.d : ℝ) + 1) * Tt := by
    unfold IntMC.MC.AP
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  have hAP2 : |IntMC.MC.AP ct mf c n 2 (ct.d - 3)| ≤ 1 / (2 * bB) := by
    refine hAP.trans ?_
    have e : ((ct.d : ℝ) + 1) * Tt = K2P ct A * (X ^ (1 / 10 : ℝ) * X ^ (-(898 / 1000 : ℝ)) *
        X ^ (1 / 100 : ℝ)) := by
      rw [hTt, K2P]; ring
    have e2 : X ^ (1 / 10 : ℝ) * X ^ (-(898 / 1000 : ℝ)) * X ^ (1 / 100 : ℝ) * X ^ (1 / 2 : ℝ)
        = X ^ (-(288 / 1000 : ℝ)) := by
      rw [rp, rp, rp]; norm_num
    have hK2 : 0 ≤ K2P ct A := by
      unfold K2P; have := LhP_nonneg ct; positivity
    rw [e, le_div_iff₀ (by positivity)]
    calc K2P ct A * (X ^ (1 / 10 : ℝ) * X ^ (-(898 / 1000 : ℝ)) * X ^ (1 / 100 : ℝ)) * (2 * bB)
        ≤ K2P ct A * (X ^ (1 / 10 : ℝ) * X ^ (-(898 / 1000 : ℝ)) * X ^ (1 / 100 : ℝ)) *
            (2 * X ^ (1 / 2 : ℝ)) := by gcongr
      _ = 2 * K2P ct A * X ^ (-(288 / 1000 : ℝ)) := by rw [← e2]; ring
      _ ≤ X ^ (288 / 1000 : ℝ) * X ^ (-(288 / 1000 : ℝ)) := by gcongr
      _ = 1 := by rw [rp]; norm_num
  -- the window
  have hcf : cfP ct mf c n h v (ct.d - 3) 2 = IntMC.MC.AP ct mf c n 2 (ct.d - 3) + G := by
    unfold cfP; rw [if_pos rfl, hG, hc']
  rw [hcf]
  constructor
  · have := abs_sub_abs_le_abs_sub G (-IntMC.MC.AP ct mf c n 2 (ct.d - 3))
    rw [abs_neg, sub_neg_eq_add, add_comm G] at this
    have e : 1 / (2 * bB) = 1 / bB - 1 / (2 * bB) := by field_simp; ring
    linarith
  · have hX12 : 1 ≤ X ^ (12 / 1000 : ℝ) := Real.one_le_rpow hX1 (by norm_num)
    have h1 : 1 / (2 * bB) ≤ X ^ (12 / 1000 : ℝ) / bB := by
      rw [div_le_div_iff₀ (by positivity) hbB0]; nlinarith
    have e : (KcP ct + 1) * X ^ (12 / 1000 : ℝ) / bB =
        X ^ (12 / 1000 : ℝ) * KcP ct / bB + X ^ (12 / 1000 : ℝ) / bB := by ring
    rw [e]
    linarith [abs_add_le (IntMC.MC.AP ct mf c n 2 (ct.d - 3)) G]


end

end H4P.HL.UR.DC.IntMCD

#print axioms H4P.HL.UR.DC.IntMCD.eq5_fourier
#print axioms H4P.HL.UR.DC.IntMCD.cf_window
