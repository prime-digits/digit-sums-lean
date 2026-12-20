import Mathlib
import DigitSums.H1.D1220.CovP2Glue

/-!
# Paper 1 v4.3, `thm:covering` (P2): encoding translations (seat D1220)

Between the frozen `CoveringSpec` / `DigitSums.H1.Spec` encodings and the frozen `SpecB1B5`
encodings; plus the elementary growth bound `n^{1+A} ≪ b^{ε n}`.
-/

open Finset
open scoped BigOperators

noncomputable section

namespace DigitSums.H1.CovP2

open DigitSums.H1.Spec

/-! ## 1. Pointwise identifications -/

lemma digitF_eq_polyCellTest (b r n t : ℕ) (Q : MvPolynomial (Fin n) ℤ)
    (Qs : Fin t → MvPolynomial (Fin n) ℤ) (v : Fin t → ℤ) (m : ℕ) :
    digitF b r n t Q Qs v m = SpecB1B5.polyCellTest b r n t Q Qs v m := by
  unfold digitF SpecB1B5.polyCellTest SpecB1B5.inPolyCell SpecB1B5.evalDigitPoly
  have hv : (fun i : Fin n => (SpecB1B5.digitBase b i.val m : ℤ)) = digitVec b n m := by
    funext i; rfl
  rw [hv]
  split_ifs
  · unfold e SpecB1B5.ePhase
    congr 1
    push_cast; ring
  · rfl

lemma rad_eq_radNat (k : ℕ) : rad k = SpecB1B5.radNat k := by
  unfold rad SpecB1B5.radNat; rfl

lemma vonMangoldtC_eq (m : ℕ) : vonMangoldtC m = ((SpecB1B5.vonMangoldtReal m : ℝ) : ℂ) := rfl

lemma moebiusC_eq (m : ℕ) : moebiusC m = ((SpecB1B5.mobiusReal m : ℝ) : ℂ) := by
  unfold moebiusC SpecB1B5.mobiusReal; push_cast; rfl

lemma liouville_eq (m : ℕ) (hm : 1 ≤ m) :
    liouville m = ((SpecB1B5.liouvilleReal m : ℝ) : ℂ) := by
  unfold liouville SpecB1B5.liouvilleReal
  rw [if_neg (by omega), ArithmeticFunction.cardFactors_apply]
  push_cast; rfl

/-! ## 2. Discrepancy translation -/

lemma delta_eq_deltaDisc (f : ℕ → ℝ) (F : ℕ → ℂ) (g : ℕ → ℂ) (L U q a : ℕ)
    (hg : ∀ m, L ≤ m → m ≤ U → g m = (f m : ℂ) * F m) :
    Delta g L U q a = SpecB1B5.deltaDisc f F (SpecB1B5.discInterval L (U + 1)) q a := by
  rw [delta_congr L U q a hg]
  unfold Delta SpecB1B5.deltaDisc SpecB1B5.discInterval
  have hI : Finset.Ico L (U + 1) = Finset.Icc L U := by
    ext m; simp [Nat.lt_succ_iff]
  rw [hI, one_div, Finset.sum_filter, Finset.sum_filter]
  rfl

lemma deltaDisc_mod (f : ℕ → ℝ) (F : ℕ → ℂ) (I : Finset ℕ) (q a : ℕ) :
    SpecB1B5.deltaDisc f F I q (a % q) = SpecB1B5.deltaDisc f F I q a := by
  unfold SpecB1B5.deltaDisc; simp [Nat.mod_mod]

lemma coprime_mod (a q : ℕ) (h : Nat.Coprime a q) : Nat.Coprime (a % q) q := by
  unfold Nat.Coprime at *
  rw [← Nat.gcd_rec, Nat.gcd_comm]; exact h

lemma le_maxUnitNorm (g : ℕ → ℂ) (q a : ℕ) (hq : 1 ≤ q) (ha : Nat.Coprime a q)
    (hper : g (a % q) = g a) : ‖g a‖ ≤ SpecB1B5.maxUnitNorm q g := by
  unfold SpecB1B5.maxUnitNorm
  have hmem : a % q ∈ (Finset.range q).filter (fun a => Nat.Coprime a q) :=
    Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.mod_lt _ hq), coprime_mod a q ha⟩
  have := Finset.le_sup (f := fun a => ‖g a‖₊) hmem
  rw [← hper]
  exact_mod_cast this

lemma maxUnitNorm_nonneg (q : ℕ) (g : ℕ → ℂ) : 0 ≤ SpecB1B5.maxUnitNorm q g := by
  unfold SpecB1B5.maxUnitNorm; exact NNReal.coe_nonneg _

/-- Combined: our `‖Δ‖` at `a` is dominated by the `(b1)` max-over-units. -/
lemma delta_le_max (f : ℕ → ℝ) (F g : ℕ → ℂ) (L U q a : ℕ) (hq : 1 ≤ q)
    (ha : Nat.Coprime a q) (hg : ∀ m, L ≤ m → m ≤ U → g m = (f m : ℂ) * F m) :
    ‖Delta g L U q a‖ ≤ SpecB1B5.maxUnitNorm q
      (fun a => SpecB1B5.deltaDisc f F (SpecB1B5.discInterval L (U + 1)) q a) := by
  rw [delta_eq_deltaDisc f F g L U q a hg]
  exact le_maxUnitNorm _ q a hq ha (deltaDisc_mod _ _ _ _ _)

/-! ## 3. Well-factorable weights -/

/-- `τ_1(d) = 1_{d ≥ 1}` for the recursive `SpecB1B5.tauK`. -/
lemma tauK_one (d : ℕ) : SpecB1B5.tauK 1 d = if d = 0 then 0 else 1 := by
  unfold SpecB1B5.tauK
  split_ifs with hd
  · subst hd; simp
  · simp only [SpecB1B5.tauK]
    rw [Finset.sum_ite_eq']
    simp [hd]

/-- A covering-spec well-factorable weight (coefficients `|α|,|β| ≤ 1`) is `1`-bounded. -/
lemma wf_abs_le_one {D : ℝ} {lam : ℕ → ℝ} (hD : 1 ≤ D)
    (h : Covering.IsWellFactorable D lam) (q : ℕ) : |lam q| ≤ 1 := by
  obtain ⟨α, β, hα1, _, hβ1, hβs, hconv⟩ := h D 1 hD (le_refl 1) (mul_one D)
  rw [hconv q]
  rcases Nat.eq_zero_or_pos q with hq | hq
  · subst hq; simp
  rw [Finset.sum_eq_single q]
  · rw [Nat.div_self hq, abs_mul]
    exact (mul_le_mul (hα1 q) (hβ1 1) (abs_nonneg _) zero_le_one).trans (by norm_num)
  · intro d hd hdq
    have hdvd : d ∣ q := Nat.dvd_of_mem_divisors hd
    have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
    have hk : 1 < q / d := by
      have hle : d ≤ q := Nat.le_of_dvd hq hdvd
      have hlt : d < q := lt_of_le_of_ne hle hdq
      obtain ⟨k, hk⟩ := hdvd
      rw [hk, Nat.mul_div_cancel_left _ hdpos]
      by_contra hc
      have : k ≤ 1 := by omega
      interval_cases k <;> simp_all
    rw [hβs (q / d) (by exact_mod_cast hk), mul_zero]
  · intro h; exact absurd (Nat.mem_divisors_self q hq.ne') h

/-- A covering-spec well-factorable weight is `SpecB1B5`-well-factorable of order `C₀ = 1`. -/
lemma wf_to_B1B5 {D : ℝ} {lam : ℕ → ℝ} (h : Covering.IsWellFactorable D lam) :
    SpecB1B5.IsWellFactorable D 1 (fun q => (lam q : ℂ)) := by
  intro R S hR hS hRS
  obtain ⟨α, β, hα1, hαs, hβ1, hβs, hconv⟩ := h R S hR hS hRS
  refine ⟨fun d => if d = 0 then 0 else (α d : ℂ), fun d => if d = 0 then 0 else (β d : ℂ),
    ?_, ?_, ?_, ?_, ?_⟩
  · intro d hd
    by_cases h0 : d = 0
    · simp [h0] at hd
    refine ⟨Nat.one_le_iff_ne_zero.2 h0, ?_⟩
    by_contra hc; push_neg at hc
    simp [h0, hαs d hc] at hd
  · intro d hd
    by_cases h0 : d = 0
    · simp [h0] at hd
    refine ⟨Nat.one_le_iff_ne_zero.2 h0, ?_⟩
    by_contra hc; push_neg at hc
    simp [h0, hβs d hc] at hd
  · intro d; rw [tauK_one]
    split_ifs with h0 <;> simp [h0, Complex.norm_real, hα1 d]
  · intro d; rw [tauK_one]
    split_ifs with h0 <;> simp [h0, Complex.norm_real, hβ1 d]
  · intro q hq
    show (lam q : ℂ) = _
    rw [hconv q, SpecB1B5.dirichletConv]
    push_cast
    refine Finset.sum_congr rfl fun d hd => ?_
    have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
    have hk : q / d ≠ 0 := by
      have := Nat.div_pos (Nat.le_of_dvd hq (Nat.dvd_of_mem_divisors hd)) hdpos
      omega
    simp [hdpos.ne', hk]

/-! ## 4. Growth: `n^{1+A} ≤ K b^{ε n}` -/

lemma poly_le_exp (b : ℕ) (hb : 2 ≤ b) (ε A : ℝ) (hε : 0 < ε) (hA : 0 ≤ A) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 1 ≤ n → (n : ℝ) ^ (1 + A) ≤ K * ((b : ℝ) ^ n) ^ ε := by
  set k : ℕ := ⌈1 + A⌉₊
  have hlb : 0 < Real.log b := Real.log_pos (by exact_mod_cast (by omega : 1 < b))
  set c : ℝ := ε * Real.log b
  have hc : 0 < c := mul_pos hε hlb
  refine ⟨(k.factorial : ℝ) / c ^ k, div_pos (by exact_mod_cast Nat.factorial_pos k)
    (pow_pos hc k), fun n hn => ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hb0 : (0 : ℝ) < b := by positivity
  have h1 : (n : ℝ) ^ (1 + A) ≤ (n : ℝ) ^ (k : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hn1 (Nat.le_ceil _)
  have h2 : ((b : ℝ) ^ n) ^ ε = Real.exp (c * n) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hb0.le, Real.rpow_def_of_pos hb0]
    congr 1; ring
  have h3 : (c * n) ^ k / k.factorial ≤ Real.exp (c * n) :=
    Real.pow_div_factorial_le_exp _ (by positivity) k
  rw [h2]
  rw [Real.rpow_natCast] at h1
  calc (n : ℝ) ^ (1 + A) ≤ (n : ℝ) ^ k := h1
    _ = (k.factorial : ℝ) / c ^ k * ((c * n) ^ k / k.factorial) := by
        have hck : c ^ k ≠ 0 := pow_ne_zero _ hc.ne'
        have hfk : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
        rw [mul_pow]; field_simp
        simp only [c, mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)

end DigitSums.H1.CovP2
