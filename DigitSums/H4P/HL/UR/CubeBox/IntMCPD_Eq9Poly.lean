import DigitSums.H4P.HL.UR.CubeBox.IntMCPD_Marg
import DigitSums.H4.IntPUniformEq9Count
import DigitSums.H4P.HL.UR.CubeBox.IntMCEq9Poly

/-!
# Duet D3 (20 Dec): `Eq9MCPP`, `d ≥ 3` — the changed test T3c (G3-CORNERS §18, 15.3)

The pair family labels are `(i, ι) ↦ Q_{k_i}(x + ρ_ι)`, `Q_k = P(k ·)` (`PMC.labC`). Their slope
polynomials are `g_{k,ι} = (Q_k(· + ρ_ι))'` (`labPG`). Only test T3c changes against the public
pair `eq9` (`H4.IntPU.eq9PU_holds`): path `0`, dilate `1`, corner `ι ≠ lab0`, on the exceptional
line `l/U + n/V = 0`, where the test quantity is `l (g_{k₁,lab0} − g_{k₁,ι})(z₀)/U`, a polynomial
of degree `d − 2` whose leading coefficient carries `k₁^d`.

PROVED here (no `sorry`):
* `gP_coeff`, `gP_top`, `gP_diff` (the Taylor step (N3) for `P(k · + r)`, any `k ≥ 1`, `r`);
* `labPC_P` (`(PMC.labC pc ρ k ι).P = (Pk pc.P k).comp (X + C ρ_ι)`, `rfl`) and
  `labPG_eq` (`labPG P ρ k ι = gP P k (k ρ_ι)`);
* **`labPG_top`**: `g_{k,ι}` has degree `d − 1`, leading coefficient `a_d d k^d` (= the public
  `(Pk P k)'` top coefficient, `claimP_eq9_coeff_top`), for every corner;
* **`labPG_diff`**: `g_{k,lab0} − g_{k,ι}` has degree `d − 2` and leading coefficient
  `(ρ_{lab0} − ρ_ι)(d − 1) · a_d d k^d` (nonzero iff `ρ_ι ≠ ρ_{lab0}`);
* **`t3c_line`**: on `l/U + n/V = 0`, `l a_{0,lab0}/U + n a_{0,ι}/V = l (a_{0,lab0} − a_{0,ι})/U`;
* **`t3cBadK_holds`** (the bad-`k₁` family of T3c, savings `ρ, θ` before `P`): multipliers
  `k ∈ [K, 2K)` with `b^w | q · l · lead(g_{k,lab0} − g_{k,ι})` for some `q ≤ X^ρ` have density
  `≤ C X^{-θ}`, whenever `l ≠ 0`, `ρ_ι ≠ ρ_{lab0}` and `|l σ (d−1)| Y^{0.008} ≤ b^w`
  (`σ = ρ_{lab0} − ρ_ι`). This is `H4.IntPU.eq9_bad_singlePU` with the numerator `l` replaced
  by `l σ (d − 1)`, exactly as G3-CORNERS §18 15.3 says: no new arithmetic node.
-/

open Finset Polynomial
open scoped Classical

namespace H4P.HL.UR.DC.IntMCP

open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.MultiCorner H4P.HL.UR.DC.IntMC
open H4 H4.Int H4.IntP H4.IntPU

noncomputable section

/-! ## Slope polynomials of `P(k · + r)` -/

/-- the slope polynomial of `P(k x + r)`. -/
def gP (P : ℤ[X]) (k : ℕ) (r : ℤ) : ℤ[X] :=
  derivative (P.comp (Polynomial.C (k : ℤ) * X + Polynomial.C r))

theorem gP_P_coeff (P : ℤ[X]) (k : ℕ) (r : ℤ) (n : ℕ) :
    (P.comp (Polynomial.C (k : ℤ) * X + Polynomial.C r)).coeff n =
      (hasseDeriv n P).eval r * (k : ℤ) ^ n := by
  have e : P.comp (Polynomial.C (k : ℤ) * X + Polynomial.C r) =
      (taylor r P).comp (Polynomial.C (k : ℤ) * X) := by
    rw [taylor_apply, comp_assoc]
    congr 1
    simp [add_comp]
  rw [e, comp_C_mul_X_coeff, taylor_coeff]

theorem gP_coeff (P : ℤ[X]) (k : ℕ) (r : ℤ) (n : ℕ) :
    (gP P k r).coeff n = (hasseDeriv (n + 1) P).eval r * (k : ℤ) ^ (n + 1) * ((n : ℤ) + 1) := by
  unfold gP
  rw [coeff_derivative, gP_P_coeff]

theorem gP_high (P : ℤ[X]) (k : ℕ) (r : ℤ) (n : ℕ) (hn : P.natDegree ≤ n) :
    (gP P k r).coeff n = 0 := by
  rw [gP_coeff, hasseDeriv_eq_zero_of_lt_natDegree _ _ (by omega)]
  simp

/-- `gP P k r` has degree `d - 1` and leading coefficient `a_d k^d d`, for every shift `r`. -/
theorem gP_top (P : ℤ[X]) (k : ℕ) (hk : 1 ≤ k) (hd : 1 ≤ P.natDegree) (hP0 : P.leadingCoeff ≠ 0)
    (r : ℤ) :
    (gP P k r).coeff (P.natDegree - 1) = P.leadingCoeff * (k : ℤ) ^ P.natDegree * (P.natDegree : ℤ) ∧
    (gP P k r).natDegree = P.natDegree - 1 ∧
    (gP P k r).leadingCoeff = P.leadingCoeff * (k : ℤ) ^ P.natDegree * (P.natDegree : ℤ) := by
  have hc : (gP P k r).coeff (P.natDegree - 1) =
      P.leadingCoeff * (k : ℤ) ^ P.natDegree * (P.natDegree : ℤ) := by
    rw [gP_coeff, show P.natDegree - 1 + 1 = P.natDegree by omega,
      hasseDeriv_natDegree_eq_C, eval_C]
    rw [Nat.cast_sub hd]; push_cast; ring
  have hne : P.leadingCoeff * (k : ℤ) ^ P.natDegree * (P.natDegree : ℤ) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero hP0 (pow_ne_zero _ (by exact_mod_cast (by omega : k ≠ 0))))
      (by exact_mod_cast (by omega : P.natDegree ≠ 0))
  obtain ⟨h1, h2⟩ := MC.natDeg_lead_of _ _ _ hc hne (fun n hn => gP_high P k r n (by omega))
  exact ⟨hc, h1, h2⟩

/-- the Taylor coefficient `(hasseDeriv (d-1) P)(r) = a_{d-1} + d a_d r`, as a difference. -/
theorem hasse_subP (P : ℤ[X]) (hd : 1 ≤ P.natDegree) (r s : ℤ) :
    (hasseDeriv (P.natDegree - 1) P).eval r - (hasseDeriv (P.natDegree - 1) P).eval s
      = P.leadingCoeff * (P.natDegree : ℤ) * (r - s) := by
  have hdeg0 : (hasseDeriv (P.natDegree - 1) P).natDegree < 2 := by
    have := natDegree_hasseDeriv_le P (P.natDegree - 1)
    omega
  set H := hasseDeriv (P.natDegree - 1) P with hH
  have hev : ∀ z, H.eval z = H.coeff 0 + H.coeff 1 * z := by
    intro z
    rw [Polynomial.eval_eq_sum_range' (n := 2) hdeg0]
    simp [Finset.sum_range_succ]
  have h1 : H.coeff 1 = P.leadingCoeff * (P.natDegree : ℤ) := by
    rw [hH, hasseDeriv_coeff, show 1 + (P.natDegree - 1) = P.natDegree by omega]
    rw [Nat.choose_symm (by omega : 1 ≤ P.natDegree), Nat.choose_one_right,
      Polynomial.leadingCoeff]
    ring
  rw [hev, hev, h1]; ring

/-- **(N3) for `P(k · + r)`**: `gP P k r - gP P k s` has degree `d - 2` and leading coefficient
`a_d d (r - s) k^{d-1} (d - 1)` when `r ≠ s` (`d ≥ 3`). -/
theorem gP_diff (P : ℤ[X]) (k : ℕ) (hk : 1 ≤ k) (hd : 3 ≤ P.natDegree) (hP0 : P.leadingCoeff ≠ 0)
    (r s : ℤ) (hrs : r ≠ s) :
    (gP P k r - gP P k s).natDegree = P.natDegree - 2 ∧
    (gP P k r - gP P k s).leadingCoeff =
      P.leadingCoeff * (P.natDegree : ℤ) * (r - s) * (k : ℤ) ^ (P.natDegree - 1) *
        ((P.natDegree : ℤ) - 1) := by
  have hc : (gP P k r - gP P k s).coeff (P.natDegree - 2) =
      P.leadingCoeff * (P.natDegree : ℤ) * (r - s) * (k : ℤ) ^ (P.natDegree - 1) *
        ((P.natDegree : ℤ) - 1) := by
    rw [coeff_sub, gP_coeff, gP_coeff, show P.natDegree - 2 + 1 = P.natDegree - 1 by omega]
    have := hasse_subP P (by omega) r s
    have e : ((P.natDegree - 2 : ℕ) : ℤ) + 1 = (P.natDegree : ℤ) - 1 := by
      rw [Nat.cast_sub (by omega)]; ring
    rw [e]
    linear_combination ((k : ℤ) ^ (P.natDegree - 1) * ((P.natDegree : ℤ) - 1)) * this
  have hne : P.leadingCoeff * (P.natDegree : ℤ) * (r - s) * (k : ℤ) ^ (P.natDegree - 1) *
      ((P.natDegree : ℤ) - 1) ≠ 0 := by
    have h1 : (P.natDegree : ℤ) ≠ 0 := by exact_mod_cast (by omega : P.natDegree ≠ 0)
    have h2 : r - s ≠ 0 := sub_ne_zero.2 hrs
    have h3 : (k : ℤ) ^ (P.natDegree - 1) ≠ 0 :=
      pow_ne_zero _ (by exact_mod_cast (by omega : k ≠ 0))
    have h4 : (P.natDegree : ℤ) - 1 ≠ 0 := by
      have : (3 : ℤ) ≤ P.natDegree := by exact_mod_cast hd
      omega
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hP0 h1) h2) h3) h4
  refine MC.natDeg_lead_of _ _ _ hc hne (fun n hn => ?_)
  rw [coeff_sub]
  rcases Nat.lt_or_ge n P.natDegree with h | h
  · have hn1 : n = P.natDegree - 1 := by omega
    subst hn1
    rw [(gP_top P k hk (by omega) hP0 r).1, (gP_top P k hk (by omega) hP0 s).1, sub_self]
  · rw [gP_high P k r n h, gP_high P k s n h, sub_self]

/-! ## The pair labels -/

/-- the slope polynomial of the pair label `(k, ι)`: `(Q_k(· + ρ_ι))'`. -/
def labPG (P : ℤ[X]) {q : ℕ} (ρ : (Fin q → Bool) → ℤ) (k : ℕ) (ι : Fin q → Bool) : ℤ[X] :=
  derivative ((Pk P k).comp (Polynomial.X + Polynomial.C (ρ ι)))

/-- the label context's polynomial is `Q_k(· + ρ_ι)`, so `a_{ω,(i,ι)}` of `PMC.pass9PP` is
`labPG pc.P ρ k_i ι` at the corner. -/
theorem labPC_P (pc : PCtx) {q : ℕ} (ρ : (Fin q → Bool) → ℤ) (k : ℕ) (ι : Fin q → Bool) :
    derivative (PMC.labC pc ρ k ι).P = labPG pc.P ρ k ι := rfl

theorem labPG_eq (P : ℤ[X]) {q : ℕ} (ρ : (Fin q → Bool) → ℤ) (k : ℕ) (ι : Fin q → Bool) :
    labPG P ρ k ι = gP P k ((k : ℤ) * ρ ι) := by
  unfold labPG gP Pk
  congr 1
  rw [comp_assoc]
  congr 1
  simp only [mul_comp, C_comp, X_comp, mul_add, C_mul]

/-- **PROVED**: `g_{k,ι}` has degree `d − 1` and the public top coefficient `a_d d k^d`. -/
theorem labPG_top (P : ℤ[X]) (hd : 1 ≤ P.natDegree) (hP0 : P.leadingCoeff ≠ 0) {q : ℕ}
    (ρ : (Fin q → Bool) → ℤ) (k : ℕ) (hk : 1 ≤ k) (ι : Fin q → Bool) :
    (labPG P ρ k ι).natDegree = P.natDegree - 1 ∧
    (labPG P ρ k ι).leadingCoeff = (derivative (Pk P k)).coeff (P.natDegree - 1) := by
  rw [labPG_eq, claimP_eq9_coeff_top P hd]
  obtain ⟨_, h2, h3⟩ := gP_top P k hk hd hP0 ((k : ℤ) * ρ ι)
  exact ⟨h2, by rw [h3]; ring⟩

/-- **PROVED (T3c polynomial)**: `g_{k,lab0} − g_{k,ι}` has degree `d − 2` and leading
coefficient `(ρ_{lab0} − ρ_ι)(d − 1) · a_d d k^d`. -/
theorem labPG_diff (P : ℤ[X]) (hd : 3 ≤ P.natDegree) (hP0 : P.leadingCoeff ≠ 0) {q : ℕ}
    (ρ : (Fin q → Bool) → ℤ) (k : ℕ) (hk : 1 ≤ k) (ι : Fin q → Bool) (hρ : ρ (lab0 q) ≠ ρ ι) :
    (labPG P ρ k (lab0 q) - labPG P ρ k ι).natDegree = P.natDegree - 2 ∧
    (labPG P ρ k (lab0 q) - labPG P ρ k ι).leadingCoeff =
      (ρ (lab0 q) - ρ ι) * ((P.natDegree : ℤ) - 1) *
        (derivative (Pk P k)).coeff (P.natDegree - 1) := by
  have hk0 : (k : ℤ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hrs : (k : ℤ) * ρ (lab0 q) ≠ (k : ℤ) * ρ ι := fun h => hρ (mul_left_cancel₀ hk0 h)
  rw [labPG_eq, labPG_eq, claimP_eq9_coeff_top P (by omega)]
  obtain ⟨h1, h2⟩ := gP_diff P k hk hd hP0 _ _ hrs
  refine ⟨h1, ?_⟩
  rw [h2]
  have e : (k : ℤ) ^ P.natDegree = (k : ℤ) * (k : ℤ) ^ (P.natDegree - 1) := by
    rw [← pow_succ']; congr 1; omega
  rw [e]; ring

/-- **PROVED**: on the exceptional line `l/U + n/V = 0` the mixed test quantity of the corner
`(0, (1, ι))` is `l (a_{0,lab0} − a_{0,ι}) / U`. -/
theorem t3c_line (l n a0 a U V : ℝ) (h : l / U + n / V = 0) :
    l * a0 / U + n * a / V = l * (a0 - a) / U := by
  have hn : n / V = -(l / U) := by linarith
  have : n * a / V = -(l * a / U) := by
    rw [mul_div_right_comm, hn, neg_mul, mul_div_right_comm]
  rw [this]; ring

/-- **PROVED: the bad-`k₁` family of T3c** (G3-CORNERS §18, 15.3), savings `ρ, θ` before `P`:
`k ∈ [K, 2K)` such that `b^w` divides `q · l · lead(g_{k,lab0} − g_{k,ι})` for some `q ≤ X^ρ` have
density `≤ C X^{-θ}`, provided `l ≠ 0`, `ρ_ι ≠ ρ_{lab0}` and `|l σ (d − 1)| Y^{0.008} ≤ b^w`,
`σ = ρ_{lab0} − ρ_ι`. -/
theorem t3cBadK_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd0 : 3 ≤ d) (u : ℝ) (hu : 0 < u)
    (θY : ℝ) (hθY : 0 < θY) :
    ∃ ρe : ℝ, 0 < ρe ∧ ∃ θ : ℝ, 0 < θ ∧ ∀ P : ℤ[X], P.natDegree = d → ∃ C : ℝ, 0 ≤ C ∧
      ∀ ν : ℕ, ∀ K, Kok b u ν K → ∀ Y : ℝ, ((b : ℝ) ^ ν) ^ θY ≤ Y →
      ∀ {q : ℕ} (ρ : (Fin q → Bool) → ℤ) (ι : Fin q → Bool) (l : ℤ) (w : ℕ),
        l ≠ 0 → ρ (lab0 q) ≠ ρ ι →
        |((l * (ρ (lab0 q) - ρ ι) * ((d : ℤ) - 1) : ℤ) : ℝ)| * Y ^ (0.008 : ℝ) ≤ (b : ℝ) ^ w →
        (((Finset.Ico K (2 * K)).filter (fun k : ℕ =>
          ∃ q' : ℕ, 1 ≤ q' ∧ (q' : ℝ) ≤ ((b : ℝ) ^ ν) ^ ρe ∧
            (b : ℤ) ^ w ∣ (q' : ℤ) *
              (l * (labPG P ρ k (lab0 q) - labPG P ρ k ι).leadingCoeff))).card : ℝ)
          ≤ C * ((b : ℝ) ^ ν) ^ (-θ) * (K : ℝ) := by
  obtain ⟨ρe, hρe, θ, hθ, H⟩ := eq9_bad_singlePU b hb d hd0 u hu θY hθY
  refine ⟨ρe, hρe, θ, hθ, fun P hPd => ?_⟩
  obtain ⟨C, hC, HP⟩ := H P hPd
  refine ⟨C, hC, fun ν K hK Y hY q ρ ι l w hl hρ hsz => ?_⟩
  have hP0 : P.leadingCoeff ≠ 0 := by
    intro h; rw [Polynomial.leadingCoeff_eq_zero] at h
    have : P.natDegree = 0 := by rw [h, Polynomial.natDegree_zero]
    omega
  have hK1 : 1 ≤ K := Kok_one_le hb hu hK
  set k' : ℤ := l * (ρ (lab0 q) - ρ ι) * ((d : ℤ) - 1) with hk'
  have hk'0 : k' ≠ 0 := by
    have h4 : (d : ℤ) - 1 ≠ 0 := by
      have : (3 : ℤ) ≤ d := by exact_mod_cast hd0
      omega
    exact mul_ne_zero (mul_ne_zero hl (sub_ne_zero.2 hρ)) h4
  have hmain := HP ν K hK Y hY k' w hk'0 hsz
  refine le_trans (le_of_eq ?_) hmain
  congr 2
  refine Finset.filter_congr fun k hk => ?_
  have hk1 : 1 ≤ k := le_trans hK1 (Finset.mem_Ico.1 hk).1
  rw [(labPG_diff P (by omega) hP0 ρ k hk1 ι hρ).2, hPd, hk']
  constructor
  · rintro ⟨q', h1, h2, h3⟩; exact ⟨q', h1, h2, by convert h3 using 1; ring⟩
  · rintro ⟨q', h1, h2, h3⟩; exact ⟨q', h1, h2, by convert h3 using 1; ring⟩

end

end H4P.HL.UR.DC.IntMCP

#print axioms H4P.HL.UR.DC.IntMCP.gP_top
#print axioms H4P.HL.UR.DC.IntMCP.gP_diff
#print axioms H4P.HL.UR.DC.IntMCP.labPG_eq
#print axioms H4P.HL.UR.DC.IntMCP.labPG_top
#print axioms H4P.HL.UR.DC.IntMCP.labPG_diff
#print axioms H4P.HL.UR.DC.IntMCP.t3c_line
#print axioms H4P.HL.UR.DC.IntMCP.t3cBadK_holds
