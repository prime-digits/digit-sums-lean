import DigitSums.H1.SH.CoreLamChar
import DigitSums.H1.SH.FixedTwistLS
/-!
# Core estimate of `prop:small-height`: Type II sums (reusable part)

Paper 1 v4.3, proof of `prop:small-height`, Steps 7–9, for general Type II coefficients
`a_m`, `b_k` (vanishing for `m, k ≤ U₀`, bounded by `B_a`, `B_b`):

* `dyadic_sum`, `typeII_dyadic`: the Type II sum as a sum of `O(log² N)` dyadic blocks;
* `block_mellin`: Mellin inversion of the weight separates `m` and `k` in a block, up to a
  tail controlled by the decay of `F̃` beyond `T₁`;
* `ls_cs`, `ls_block`: Cauchy–Schwarz (as AM–GM) and the large sieve with a fixed twist,
  summed dyadically over the conductor `r`;
* `typeII_summed`: the Type II contribution summed over `q`, `χ mod q`, `ψ mod s`, after
  regrouping by primitive characters.
-/

open Finset MeasureTheory Complex

noncomputable section

namespace DigitSums.H1.SH

open DigitSums.H1.Spec (e)

namespace CoreLam

/-! ### Dyadic decomposition -/

lemma sum_dyadic_Ioc {E : Type*} [AddCommMonoid E] (f : ℕ → E) (I : ℕ) :
    ∑ i ∈ range I, ∑ m ∈ Ioc (2 ^ i) (2 * 2 ^ i), f m = ∑ m ∈ Ioc 1 (2 ^ I), f m := by
  induction I with
  | zero => simp
  | succ I ih =>
    rw [Finset.sum_range_succ, ih, pow_succ, mul_comm (2 ^ I) 2]
    exact Finset.sum_Ioc_consecutive f (Nat.one_le_two_pow) (by omega)

/-- **Dyadic decomposition** of `∑_{1 ≤ m ≤ X} f(m)` when `f(1) = 0` and `f = 0` beyond `X`. -/
theorem dyadic_sum {E : Type*} [AddCommMonoid E] (f : ℕ → E) (X I : ℕ) (hI : X < 2 ^ I)
    (h1 : f 1 = 0) (hX : ∀ m, X < m → f m = 0) :
    ∑ m ∈ Icc 1 X, f m = ∑ i ∈ range I, ∑ m ∈ Ioc (2 ^ i) (2 * 2 ^ i), f m := by
  rw [sum_dyadic_Ioc]
  have hIoc : ∀ Y : ℕ, Finset.Ioc 0 Y = Finset.Icc 1 Y := fun Y => Finset.val_inj.mp rfl
  rw [← hIoc]
  have e1 : ∑ m ∈ Ioc 0 X, f m = ∑ m ∈ Ioc 0 (2 ^ I), f m := by
    rw [← Finset.sum_Ioc_consecutive f (Nat.zero_le X) hI.le,
      Finset.sum_eq_zero (s := Ioc X (2 ^ I)) (fun m hm => hX m (Finset.mem_Ioc.1 hm).1), add_zero]
  have e2 : ∑ m ∈ Ioc 0 (2 ^ I), f m = ∑ m ∈ Ioc 1 (2 ^ I), f m := by
    rw [← Finset.sum_Ioc_consecutive f (Nat.zero_le 1) Nat.one_le_two_pow]
    simp [h1]
  rw [e1, e2]

/-- The Type II sum as a sum of dyadic blocks. -/
theorem typeII_dyadic (X I : ℕ) (hI : X < 2 ^ I) (a b lam G : ℕ → ℂ) (ha1 : a 1 = 0)
    (hb1 : b 1 = 0) (hG : ∀ n, X < n → G n = 0) :
    ∑ m ∈ Icc 1 X, ∑ k ∈ Icc 1 (X / m), a m * b k * lam m * lam k * G (m * k)
      = ∑ i ∈ range I, ∑ j ∈ range I, ∑ m ∈ Ioc (2 ^ i) (2 * 2 ^ i),
          ∑ k ∈ Ioc (2 ^ j) (2 * 2 ^ j), a m * b k * lam m * lam k * G (m * k) := by
  set f : ℕ → ℕ → ℂ := fun m k => a m * b k * lam m * lam k * G (m * k) with hf
  -- extend the inner range
  have hext : ∀ m ∈ Icc 1 X, ∑ k ∈ Icc 1 (X / m), f m k = ∑ k ∈ Icc 1 X, f m k := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.1 hm).1
    refine Finset.sum_subset ?_ fun k hk hk' => ?_
    · intro k hk
      simp only [Finset.mem_Icc] at hk ⊢
      exact ⟨hk.1, hk.2.trans (Nat.div_le_self X m)⟩
    · simp only [Finset.mem_Icc, not_and, not_le] at hk hk'
      have : X < k * m := (Nat.div_lt_iff_lt_mul hm1).1 (hk' hk.1)
      simp only [hf]
      rw [hG (m * k) (by rw [mul_comm]; exact this), mul_zero]
  rw [Finset.sum_congr rfl hext]
  -- inner decomposition
  have hin : ∀ m, 1 ≤ m → ∑ k ∈ Icc 1 X, f m k
      = ∑ j ∈ range I, ∑ k ∈ Ioc (2 ^ j) (2 * 2 ^ j), f m k := by
    intro m hm
    refine dyadic_sum (f m) X I hI (by simp [hf, hb1]) fun k hk => ?_
    simp only [hf]
    rw [hG (m * k) (lt_of_lt_of_le hk (Nat.le_mul_of_pos_left k hm)), mul_zero]
  rw [Finset.sum_congr rfl fun m hm => hin m (Finset.mem_Icc.1 hm).1]
  -- outer decomposition
  rw [dyadic_sum (fun m => ∑ j ∈ range I, ∑ k ∈ Ioc (2 ^ j) (2 * 2 ^ j), f m k) X I hI
    (by simp [hf, ha1]) fun m hm => ?_]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
  · refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k hk => ?_
    have hk1 : 1 ≤ k := by
      have := (Finset.mem_Ioc.1 hk).1
      exact le_trans Nat.one_le_two_pow this.le
    simp only [hf]
    rw [hG (m * k) (lt_of_lt_of_le hm (Nat.le_mul_of_pos_right m hk1)), mul_zero]

/-! ### Mellin inversion on a block -/

lemma norm_natCast_cpow_neg_tI {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    ‖(n : ℂ) ^ (-((t : ℂ) * I))‖ = 1 := by
  rw [Complex.norm_natCast_cpow_of_pos (by omega)]
  simp

lemma continuous_natCast_cpow {n : ℕ} (hn : 1 ≤ n) :
    Continuous (fun t : ℝ => (n : ℂ) ^ (-((t : ℂ) * I))) :=
  Continuous.const_cpow (by fun_prop) (Or.inl (by exact_mod_cast (by omega : n ≠ 0)))

lemma continuous_dirSum (S : Finset ℕ) (hS : ∀ n ∈ S, 1 ≤ n) (u : ℕ → ℂ) :
    Continuous (fun t : ℝ => ∑ n ∈ S, u n * (n : ℂ) ^ (-((t : ℂ) * I))) :=
  continuous_finsetSum _ fun n hn => continuous_const.mul (continuous_natCast_cpow (hS n hn))

lemma norm_dirSum_le (S : Finset ℕ) (hS : ∀ n ∈ S, 1 ≤ n) (u : ℕ → ℂ) (t : ℝ) :
    ‖∑ n ∈ S, u n * (n : ℂ) ^ (-((t : ℂ) * I))‖ ≤ ∑ n ∈ S, ‖u n‖ := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
  rw [norm_mul, norm_natCast_cpow_neg_tI (hS n hn), mul_one]

/-- The constant `∫ (1 + |t|)⁻² dt`. -/
def I2 : ℝ := ∫ t : ℝ, (1 + ‖t‖) ^ (-(2 : ℝ))

lemma integrable_I2 : Integrable (fun t : ℝ => (1 + ‖t‖) ^ (-(2 : ℝ))) :=
  integrable_one_add_norm (by simp)

lemma I2_nonneg : 0 ≤ I2 := integral_nonneg fun t => by positivity

/-- **Mellin inversion on a block**: for `F(x) = (2π)⁻¹ ∫ F̃(t) x^{-it} dt` with `|F̃| ≤ C₁`
everywhere and `|F̃(t)| ≤ C₂ (1+|t|)^{-2}` for `|t| ≥ T₁`,
`|∑_m ∑_k u_m v_k F(mk)| ≤ (2π)⁻¹ (C₁ ∫_{-T₁}^{T₁} |A(t)||B(t)| dt + C₂ I₂ ‖u‖₁ ‖v‖₁)`. -/
theorem block_mellin (F Ft : ℝ → ℂ) (hFt : Integrable Ft) (hFtc : Continuous Ft)
    (hinv : ∀ x : ℝ, 0 < x → F x = (1 / (2 * Real.pi)) * ∫ t : ℝ, Ft t * (x : ℂ) ^ (-((t : ℂ) * I)))
    (C1 C2 T1 : ℝ) (hT1 : 0 ≤ T1) (hC2n : 0 ≤ C2) (hC1 : ∀ t, ‖Ft t‖ ≤ C1)
    (hC2 : ∀ t, T1 ≤ |t| → ‖Ft t‖ ≤ C2 * (1 + |t|) ^ (-(2 : ℝ)))
    (S1 S2 : Finset ℕ) (hS1 : ∀ m ∈ S1, 1 ≤ m) (hS2 : ∀ k ∈ S2, 1 ≤ k) (u v : ℕ → ℂ) :
    ‖∑ m ∈ S1, ∑ k ∈ S2, u m * v k * F ((m * k : ℕ) : ℝ)‖
      ≤ (1 / (2 * Real.pi)) * ((C1 * ∫ t in (-T1)..T1,
            ‖∑ m ∈ S1, u m * (m : ℂ) ^ (-((t : ℂ) * I))‖ *
              ‖∑ k ∈ S2, v k * (k : ℂ) ^ (-((t : ℂ) * I))‖)
          + C2 * I2 * ((∑ m ∈ S1, ‖u m‖) * ∑ k ∈ S2, ‖v k‖)) := by
  set A : ℝ → ℂ := fun t => ∑ m ∈ S1, u m * (m : ℂ) ^ (-((t : ℂ) * I)) with hA
  set B : ℝ → ℂ := fun t => ∑ k ∈ S2, v k * (k : ℂ) ^ (-((t : ℂ) * I)) with hB
  have hAc : Continuous A := continuous_dirSum S1 hS1 u
  have hBc : Continuous B := continuous_dirSum S2 hS2 v
  have hC1' : 0 ≤ C1 := (norm_nonneg _).trans (hC1 0)
  -- integrability of each term
  have hint : ∀ n : ℕ, 1 ≤ n → ∀ c : ℂ,
      Integrable (fun t : ℝ => c * (Ft t * (n : ℂ) ^ (-((t : ℂ) * I)))) := by
    intro n hn c
    refine (hFt.norm.const_mul ‖c‖).mono'
      ((continuous_const.mul (hFtc.mul (continuous_natCast_cpow hn))).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun t => ?_)
    rw [norm_mul, norm_mul, norm_natCast_cpow_neg_tI hn, mul_one]
  -- the identity
  have hid : ∑ m ∈ S1, ∑ k ∈ S2, u m * v k * F ((m * k : ℕ) : ℝ)
      = (1 / (2 * Real.pi)) * ∫ t : ℝ, Ft t * (A t * B t) := by
    have hAB : ∀ t, Ft t * (A t * B t) = ∑ m ∈ S1, ∑ k ∈ S2,
        u m * v k * (Ft t * ((m * k : ℕ) : ℂ) ^ (-((t : ℂ) * I))) := by
      intro t
      simp only [hA, hB]
      rw [Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Nat.cast_mul, Complex.natCast_mul_cpow]
      ring
    simp_rw [hAB]
    rw [integral_finsetSum _ fun m hm => integrable_finsetSum _ fun k hk =>
      hint (m * k) (Nat.mul_le_mul (hS1 m hm) (hS2 k hk)) _]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [integral_finsetSum _ fun k hk =>
      hint (m * k) (Nat.mul_le_mul (hS1 m hm) (hS2 k hk)) _, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hpos : (0 : ℝ) < ((m * k : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_le_mul (hS1 m hm) (hS2 k hk)
    rw [hinv _ hpos, integral_const_mul]
    push_cast
    ring
  rw [hid, norm_mul]
  have h2pi : ‖(1 / (2 * Real.pi) : ℂ)‖ = 1 / (2 * Real.pi) := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
  rw [show ((1 : ℂ) / (2 * (Real.pi : ℂ))) = ((1 / (2 * Real.pi) : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  set SA := ∑ m ∈ S1, ‖u m‖
  set SB := ∑ k ∈ S2, ‖v k‖
  set g : ℝ → ℝ := fun t => (Set.Icc (-T1) T1).indicator (fun t => C1 * (‖A t‖ * ‖B t‖)) t
    + C2 * (SA * SB) * (1 + ‖t‖) ^ (-(2 : ℝ)) with hg
  have hC2' : ∀ t, T1 ≤ |t| → 0 ≤ C2 * (1 + |t|) ^ (-(2 : ℝ)) := fun t _ => by positivity
  have hpt : ∀ t, ‖Ft t * (A t * B t)‖ ≤ g t := by
    intro t
    rw [norm_mul, norm_mul]
    simp only [hg, Real.norm_eq_abs]
    by_cases ht : t ∈ Set.Icc (-T1) T1
    · rw [Set.indicator_of_mem ht]
      have h0 : 0 ≤ C2 * (SA * SB) * (1 + |t|) ^ (-(2 : ℝ)) := by positivity
      have := mul_le_mul_of_nonneg_right (hC1 t) (by positivity : 0 ≤ ‖A t‖ * ‖B t‖)
      linarith
    · rw [Set.indicator_of_notMem ht, zero_add]
      have hT : T1 ≤ |t| := by
        simp only [Set.mem_Icc, not_and_or, not_le] at ht
        rcases ht with h | h
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      have h1 := hC2 t hT
      have hA' := norm_dirSum_le S1 hS1 u t
      have hB' := norm_dirSum_le S2 hS2 v t
      calc ‖Ft t‖ * (‖A t‖ * ‖B t‖) ≤ (C2 * (1 + |t|) ^ (-(2 : ℝ))) * (SA * SB) :=
            mul_le_mul h1 (mul_le_mul hA' hB' (norm_nonneg _) (by positivity)) (by positivity)
              (hC2' t hT)
        _ = C2 * (SA * SB) * (1 + |t|) ^ (-(2 : ℝ)) := by ring
  have hgi : Integrable g := by
    refine Integrable.add ?_ (integrable_I2.const_mul _)
    refine (integrable_indicator_iff measurableSet_Icc).2 ?_
    exact (continuous_const.mul (hAc.norm.mul hBc.norm)).integrableOn_Icc
  refine (norm_integral_le_integral_norm _).trans ((integral_mono
    (by
      refine (hFt.norm.mul_const (SA * SB)).mono' ?_ ?_ |>.norm
      · exact (hFtc.mul (hAc.mul hBc)).aestronglyMeasurable
      · refine Filter.Eventually.of_forall fun t => ?_
        rw [norm_mul, norm_mul]
        exact mul_le_mul_of_nonneg_left (mul_le_mul (norm_dirSum_le S1 hS1 u t)
          (norm_dirSum_le S2 hS2 v t) (norm_nonneg _) (by positivity)) (norm_nonneg _))
    hgi hpt).trans (le_of_eq ?_))
  have h1 : Integrable (fun t => (Set.Icc (-T1) T1).indicator
      (fun t => C1 * (‖A t‖ * ‖B t‖)) t) :=
    (integrable_indicator_iff measurableSet_Icc).2
      (continuous_const.mul (hAc.norm.mul hBc.norm)).integrableOn_Icc
  have h2 : Integrable (fun t : ℝ => C2 * (SA * SB) * (1 + ‖t‖) ^ (-(2 : ℝ))) :=
    integrable_I2.const_mul _
  have e : ∫ t, g t = C1 * (∫ t in (-T1)..T1, ‖A t‖ * ‖B t‖) + C2 * I2 * (SA * SB) := by
    calc ∫ t, g t = (∫ t, (Set.Icc (-T1) T1).indicator (fun t => C1 * (‖A t‖ * ‖B t‖)) t)
          + ∫ t, C2 * (SA * SB) * (1 + ‖t‖) ^ (-(2 : ℝ)) := integral_add h1 h2
      _ = _ := by
        rw [integral_indicator measurableSet_Icc, integral_const_mul, integral_Icc_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le (by linarith), integral_const_mul]
        simp only [I2]
        ring
  rw [e]

/-! ### Large sieve with Cauchy–Schwarz -/

open Classical in
/-- The conclusion of `fixed_twist_ls`, with constant `CLS`. -/
def LSHyp (CLS : ℝ) : Prop :=
  ∀ (s R M : ℕ) (T : ℝ), 1 ≤ s → 1 ≤ R → 1 ≤ M → 1 ≤ T → ∀ b : ℕ → ℂ,
    ∑ r ∈ (Finset.Icc 1 R).filter (fun r => Nat.Coprime r s),
      ((r : ℝ) / (Nat.totient r : ℝ)) *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (fun χ => χ.IsPrimitive),
          ∑ ψ : DirichletCharacter ℂ s,
            ∫ t in (-T)..T, ‖∑ n ∈ Finset.Ioc M (2 * M),
                b n * χ (n : ZMod r) * ψ (n : ZMod s) * ((n : ℂ) ^ (-((t : ℂ) * Complex.I)))‖ ^ 2
      ≤ CLS * ((M : ℝ) + s * (R : ℝ) ^ 2 * T) * ∑ n ∈ Finset.Ioc M (2 * M), ‖b n‖ ^ 2

lemma lsHyp_of_inputs (h1 : C1_LargeSieve) (h2 : C2_Gallagher) :
    ∃ CLS : ℝ, 0 < CLS ∧ LSHyp CLS := by
  obtain ⟨C, hC, h⟩ := fixed_twist_ls h1 h2
  exact ⟨C, hC, h⟩

/-- The twisted Dirichlet polynomial `∑_{M < n ≤ 2M} a_n χ(n) ψ(n) n^{-it}`. -/
def dirPoly {r s : ℕ} (M : ℕ) (a : ℕ → ℂ) (χ : DirichletCharacter ℂ r)
    (ψ : DirichletCharacter ℂ s) (t : ℝ) : ℂ :=
  ∑ n ∈ Finset.Ioc M (2 * M), a n * χ (n : ZMod r) * ψ (n : ZMod s) * (n : ℂ) ^ (-((t : ℂ) * I))

lemma continuous_dirPoly {r s : ℕ} (M : ℕ) (a : ℕ → ℂ) (χ : DirichletCharacter ℂ r)
    (ψ : DirichletCharacter ℂ s) : Continuous (dirPoly M a χ ψ) :=
  continuous_dirSum _ (fun n hn => by have := (Finset.mem_Ioc.1 hn).1; omega)
    (fun n => a n * χ (n : ZMod r) * ψ (n : ZMod s))

lemma amgm (l x y : ℝ) (hl : 0 < l) : x * y ≤ l / 2 * x ^ 2 + 1 / (2 * l) * y ^ 2 := by
  have key : 2 * l * (x * y) ≤ l ^ 2 * x ^ 2 + y ^ 2 := by nlinarith [sq_nonneg (l * x - y)]
  have e : l / 2 * x ^ 2 + 1 / (2 * l) * y ^ 2 = (l ^ 2 * x ^ 2 + y ^ 2) / (2 * l) := by
    field_simp
  rw [e, le_div_iff₀ (by positivity)]
  linarith

lemma sum_le_two {ι : Type*} (S : Finset ι) (f g h : ι → ℝ) (a b : ℝ)
    (H : ∀ i ∈ S, f i ≤ a * g i + b * h i) :
    ∑ i ∈ S, f i ≤ a * ∑ i ∈ S, g i + b * ∑ i ∈ S, h i := by
  calc ∑ i ∈ S, f i ≤ ∑ i ∈ S, (a * g i + b * h i) := Finset.sum_le_sum H
    _ = _ := by rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]

open Classical in
/-- **Cauchy–Schwarz and the large sieve** (as AM–GM with the optimal weight). -/
theorem ls_cs (CLS : ℝ) (hCLS : 0 < CLS) (hLS : LSHyp CLS) (s R M K : ℕ) (T1 : ℝ)
    (hs : 1 ≤ s) (hR : 1 ≤ R) (hM : 1 ≤ M) (hK : 1 ≤ K) (hT1 : 1 ≤ T1)
    (a b : ℕ → ℂ) (α β : ℝ) (hα0 : 0 < α) (hβ0 : 0 < β)
    (hα : ∑ n ∈ Finset.Ioc M (2 * M), ‖a n‖ ^ 2 ≤ α)
    (hβ : ∑ n ∈ Finset.Ioc K (2 * K), ‖b n‖ ^ 2 ≤ β) :
    ∑ r ∈ (Finset.Icc 1 R).filter (fun r => Nat.Coprime r s),
      ((r : ℝ) / (Nat.totient r : ℝ)) *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (fun χ => χ.IsPrimitive),
          ∑ ψ : DirichletCharacter ℂ s,
            ∫ t in (-T1)..T1, ‖dirPoly M a χ ψ t‖ * ‖dirPoly K b χ ψ t‖
      ≤ CLS * Real.sqrt (α * β) *
          Real.sqrt (((M : ℝ) + s * (R : ℝ) ^ 2 * T1) * ((K : ℝ) + s * (R : ℝ) ^ 2 * T1)) := by
  set X := (s : ℝ) * (R : ℝ) ^ 2 * T1 with hX
  have hX0 : 0 ≤ X := by positivity
  set P1 := CLS * ((M : ℝ) + X) * α with hP1
  set P2 := CLS * ((K : ℝ) + X) * β with hP2
  have hM0 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hK0 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hP1pos : 0 < P1 := by positivity
  have hP2pos : 0 < P2 := by positivity
  set p := Real.sqrt P1
  set q := Real.sqrt P2
  have hp : 0 < p := Real.sqrt_pos.2 hP1pos
  have hq : 0 < q := Real.sqrt_pos.2 hP2pos
  set l := q / p with hl
  have hl0 : 0 < l := by positivity
  have hLA := hLS s R M T1 hs hR hM hT1 a
  have hLB := hLS s R K T1 hs hR hK hT1 b
  have hLA' : ∑ r ∈ (Finset.Icc 1 R).filter (fun r => Nat.Coprime r s),
      ((r : ℝ) / (Nat.totient r : ℝ)) *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (fun χ => χ.IsPrimitive),
          ∑ ψ : DirichletCharacter ℂ s, ∫ t in (-T1)..T1, ‖dirPoly M a χ ψ t‖ ^ 2 ≤ P1 :=
    hLA.trans (by rw [hP1]; gcongr)
  have hLB' : ∑ r ∈ (Finset.Icc 1 R).filter (fun r => Nat.Coprime r s),
      ((r : ℝ) / (Nat.totient r : ℝ)) *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (fun χ => χ.IsPrimitive),
          ∑ ψ : DirichletCharacter ℂ s, ∫ t in (-T1)..T1, ‖dirPoly K b χ ψ t‖ ^ 2 ≤ P2 :=
    hLB.trans (by rw [hP2]; gcongr)
  have hT : -T1 ≤ T1 := by linarith
  have step : ∑ r ∈ (Finset.Icc 1 R).filter (fun r => Nat.Coprime r s),
      ((r : ℝ) / (Nat.totient r : ℝ)) *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (fun χ => χ.IsPrimitive),
          ∑ ψ : DirichletCharacter ℂ s,
            ∫ t in (-T1)..T1, ‖dirPoly M a χ ψ t‖ * ‖dirPoly K b χ ψ t‖
      ≤ l / 2 * (∑ r ∈ (Finset.Icc 1 R).filter (fun r => Nat.Coprime r s),
      ((r : ℝ) / (Nat.totient r : ℝ)) *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (fun χ => χ.IsPrimitive),
          ∑ ψ : DirichletCharacter ℂ s, ∫ t in (-T1)..T1, ‖dirPoly M a χ ψ t‖ ^ 2)
        + 1 / (2 * l) * (∑ r ∈ (Finset.Icc 1 R).filter (fun r => Nat.Coprime r s),
      ((r : ℝ) / (Nat.totient r : ℝ)) *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (fun χ => χ.IsPrimitive),
          ∑ ψ : DirichletCharacter ℂ s, ∫ t in (-T1)..T1, ‖dirPoly K b χ ψ t‖ ^ 2) := by
    refine sum_le_two _ _ _ _ _ _ fun r _ => ?_
    have hw : 0 ≤ (r : ℝ) / (Nat.totient r : ℝ) := by positivity
    have inner : ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter
          (fun χ => χ.IsPrimitive), ∑ ψ : DirichletCharacter ℂ s,
            ∫ t in (-T1)..T1, ‖dirPoly M a χ ψ t‖ * ‖dirPoly K b χ ψ t‖
        ≤ l / 2 * (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter
          (fun χ => χ.IsPrimitive), ∑ ψ : DirichletCharacter ℂ s,
            ∫ t in (-T1)..T1, ‖dirPoly M a χ ψ t‖ ^ 2)
          + 1 / (2 * l) * (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter
          (fun χ => χ.IsPrimitive), ∑ ψ : DirichletCharacter ℂ s,
            ∫ t in (-T1)..T1, ‖dirPoly K b χ ψ t‖ ^ 2) := by
      refine sum_le_two _ _ _ _ _ _ fun χ _ => sum_le_two _ _ _ _ _ _ fun ψ _ => ?_
      have hA := (continuous_dirPoly M a χ ψ).norm
      have hB := (continuous_dirPoly K b χ ψ).norm
      have hA2 : Continuous (fun t => l / 2 * ‖dirPoly M a χ ψ t‖ ^ 2) :=
        continuous_const.mul ((continuous_dirPoly M a χ ψ).norm.pow 2)
      have hB2 : Continuous (fun t => 1 / (2 * l) * ‖dirPoly K b χ ψ t‖ ^ 2) :=
        continuous_const.mul ((continuous_dirPoly K b χ ψ).norm.pow 2)
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add (hA2.intervalIntegrable _ _) (hB2.intervalIntegrable _ _)]
      exact intervalIntegral.integral_mono_on hT ((hA.mul hB).intervalIntegrable _ _)
        ((hA2.add hB2).intervalIntegrable _ _) fun t _ => amgm l _ _ hl0
    calc ((r : ℝ) / (Nat.totient r : ℝ)) * _ ≤ ((r : ℝ) / (Nat.totient r : ℝ)) *
          (l / 2 * _ + 1 / (2 * l) * _) := mul_le_mul_of_nonneg_left inner hw
      _ = _ := by ring
  refine step.trans ?_
  have hfin : l / 2 * P1 + 1 / (2 * l) * P2 = p * q := by
    have e1 : P1 = p ^ 2 := (Real.sq_sqrt hP1pos.le).symm
    have e2 : P2 = q ^ 2 := (Real.sq_sqrt hP2pos.le).symm
    rw [e1, e2, hl]; field_simp; ring
  calc _ ≤ l / 2 * P1 + 1 / (2 * l) * P2 := by gcongr
    _ = p * q := hfin
    _ = CLS * Real.sqrt (α * β) * Real.sqrt (((M : ℝ) + X) * ((K : ℝ) + X)) := by
        rw [← Real.sqrt_mul hP1pos.le, hP1, hP2]
        rw [show CLS * ((M : ℝ) + X) * α * (CLS * ((K : ℝ) + X) * β)
            = (CLS * CLS) * ((α * β) * (((M : ℝ) + X) * ((K : ℝ) + X))) by ring,
          Real.sqrt_mul (by positivity), Real.sqrt_mul_self hCLS.le,
          Real.sqrt_mul (by positivity), mul_assoc]

lemma sqrt_prod_le (M K X : ℝ) (hM : 0 ≤ M) (hK : 0 ≤ K) (hX : 0 ≤ X) :
    Real.sqrt ((M + X) * (K + X))
      ≤ Real.sqrt M * Real.sqrt K + Real.sqrt X * (Real.sqrt M + Real.sqrt K) + X := by
  rw [Real.sqrt_le_iff]
  have h1 := Real.sq_sqrt hM
  have h2 := Real.sq_sqrt hK
  have h3 := Real.sq_sqrt hX
  have p1 := Real.sqrt_nonneg M
  have p2 := Real.sqrt_nonneg K
  have p3 := Real.sqrt_nonneg X
  refine ⟨by positivity, ?_⟩
  nlinarith [mul_nonneg p1 p2, mul_nonneg p3 p1, mul_nonneg p3 p2, mul_nonneg (mul_nonneg p1 p2) p3,
    mul_nonneg (mul_nonneg p3 p3) p1, mul_nonneg (mul_nonneg p3 p3) p2]

open Classical in
/-- The inner large-sieve sum `Y_r = ∑*_{χ mod r} ∑_ψ ∫_{-T₁}^{T₁} |A||B|`. -/
def Ysum (s M K : ℕ) (T1 : ℝ) (a b : ℕ → ℂ) (r : ℕ) : ℝ :=
  ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (fun χ => χ.IsPrimitive),
    ∑ ψ : DirichletCharacter ℂ s,
      ∫ t in (-T1)..T1, ‖dirPoly M a χ ψ t‖ * ‖dirPoly K b χ ψ t‖

lemma Ysum_nonneg (s M K : ℕ) {T1 : ℝ} (hT1 : 0 ≤ T1) (a b : ℕ → ℂ) (r : ℕ) :
    0 ≤ Ysum s M K T1 a b r :=
  Finset.sum_nonneg fun χ _ => Finset.sum_nonneg fun ψ _ =>
    intervalIntegral.integral_nonneg (by linarith) fun t _ => by positivity

open Classical in
lemma ls_kappa (CLS : ℝ) (hCLS : 0 < CLS) (hLS : LSHyp CLS) (s M K : ℕ) (T1 : ℝ)
    (hs : 1 ≤ s) (hM : 1 ≤ M) (hK : 1 ≤ K) (hT1 : 1 ≤ T1)
    (a b : ℕ → ℂ) (α β : ℝ) (hα0 : 0 < α) (hβ0 : 0 < β)
    (hα : ∑ n ∈ Finset.Ioc M (2 * M), ‖a n‖ ^ 2 ≤ α)
    (hβ : ∑ n ∈ Finset.Ioc K (2 * K), ‖b n‖ ^ 2 ≤ β) (κ : ℕ) :
    (1 / 2 : ℝ) ^ κ * ∑ r ∈ (Finset.Icc 1 (2 ^ (κ + 1))).filter (fun r => Nat.Coprime r s),
        ((r : ℝ) / (Nat.totient r : ℝ)) * Ysum s M K T1 a b r
      ≤ CLS * Real.sqrt (α * β) * ((1 / 2 : ℝ) ^ κ * (Real.sqrt M * Real.sqrt K)
          + 2 * Real.sqrt (s * T1) * (Real.sqrt M + Real.sqrt K) + 4 * 2 ^ κ * (s * T1)) := by
  have hR : 1 ≤ 2 ^ (κ + 1) := Nat.one_le_two_pow
  have h := ls_cs CLS hCLS hLS s (2 ^ (κ + 1)) M K T1 hs hR hM hK hT1 a b α β hα0 hβ0 hα hβ
  have hsT : 0 ≤ (s : ℝ) * T1 := by positivity
  set u : ℝ := 2 ^ κ with hu
  have hu0 : 0 < u := by positivity
  have hR' : ((2 ^ (κ + 1) : ℕ) : ℝ) = 2 * u := by push_cast; rw [pow_succ]; ring
  rw [hR'] at h
  set X := (s : ℝ) * (2 * u) ^ 2 * T1 with hX
  have hXsq : Real.sqrt X = 2 * u * Real.sqrt (s * T1) := by
    rw [hX, show (s : ℝ) * (2 * u) ^ 2 * T1 = (2 * u) ^ 2 * (s * T1) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have hsq := sqrt_prod_le M K X (by positivity) (by positivity) (by positivity)
  rw [hXsq] at hsq
  have hc : 0 ≤ CLS * Real.sqrt (α * β) := by positivity
  have h2 : ∑ r ∈ (Finset.Icc 1 (2 ^ (κ + 1))).filter (fun r => Nat.Coprime r s),
        ((r : ℝ) / (Nat.totient r : ℝ)) * Ysum s M K T1 a b r
      ≤ CLS * Real.sqrt (α * β) * (Real.sqrt M * Real.sqrt K
          + 2 * u * Real.sqrt (s * T1) * (Real.sqrt M + Real.sqrt K) + X) :=
    h.trans (mul_le_mul_of_nonneg_left hsq hc)
  have hhalf : (1 / 2 : ℝ) ^ κ = u⁻¹ := by rw [hu, one_div, inv_pow]
  rw [hhalf]
  calc u⁻¹ * _ ≤ u⁻¹ * (CLS * Real.sqrt (α * β) * (Real.sqrt M * Real.sqrt K
          + 2 * u * Real.sqrt (s * T1) * (Real.sqrt M + Real.sqrt K) + X)) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by rw [hX]; field_simp; ring

open Classical in
/-- **The large sieve summed dyadically over the conductor** (Step 9). -/
theorem ls_block (CLS : ℝ) (hCLS : 0 < CLS) (hLS : LSHyp CLS) (s R0 M K : ℕ) (T1 : ℝ)
    (hs : 1 ≤ s) (hR0 : 1 ≤ R0) (hM : 1 ≤ M) (hK : 1 ≤ K) (hT1 : 1 ≤ T1)
    (a b : ℕ → ℂ) (α β : ℝ) (hα0 : 0 < α) (hβ0 : 0 < β)
    (hα : ∑ n ∈ Finset.Ioc M (2 * M), ‖a n‖ ^ 2 ≤ α)
    (hβ : ∑ n ∈ Finset.Ioc K (2 * K), ‖b n‖ ^ 2 ≤ β) :
    ∑ r ∈ (Finset.Icc 1 R0).filter (fun r => Nat.Coprime r s),
        (1 / (Nat.totient r : ℝ)) * Ysum s M K T1 a b r
      ≤ CLS * Real.sqrt (α * β) * (2 * (Real.sqrt M * Real.sqrt K)
          + 2 * (Nat.log 2 R0 + 1) * Real.sqrt (s * T1) * (Real.sqrt M + Real.sqrt K)
          + 8 * R0 * (s * T1)) := by
  set Rs := (Finset.Icc 1 R0).filter (fun r => Nat.Coprime r s) with hRs
  set K' := Nat.log 2 R0 + 1 with hK'
  have hY0 := Ysum_nonneg s M K (by linarith : (0 : ℝ) ≤ T1) a b
  -- weights
  have h1 : ∀ r ∈ Rs, (1 / (Nat.totient r : ℝ)) * Ysum s M K T1 a b r
      ≤ (1 / 2 : ℝ) ^ (Nat.log 2 r) * (((r : ℝ) / (Nat.totient r : ℝ)) * Ysum s M K T1 a b r) := by
    intro r hr
    have hr1 : 1 ≤ r := (Finset.mem_Icc.1 (Finset.mem_filter.1 hr).1).1
    have hφ : (0 : ℝ) < Nat.totient r := by exact_mod_cast Nat.totient_pos.2 hr1
    have hpow : ((2 ^ Nat.log 2 r : ℕ) : ℝ) ≤ r := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    push_cast at hpow
    have hr0 : (0 : ℝ) < r := by exact_mod_cast hr1
    have e : (1 / (Nat.totient r : ℝ)) = ((r : ℝ) / (Nat.totient r : ℝ)) * (1 / r) := by
      field_simp
    rw [e, mul_assoc]
    rw [show (1 / 2 : ℝ) ^ Nat.log 2 r * ((r : ℝ) / (Nat.totient r : ℝ) * Ysum s M K T1 a b r)
        = (r : ℝ) / (Nat.totient r : ℝ) * ((1 / 2 : ℝ) ^ Nat.log 2 r * Ysum s M K T1 a b r) by ring]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (hY0 r)) (by positivity)
    rw [one_div_pow]
    exact one_div_le_one_div_of_le (by positivity) hpow
  have hmaps : ∀ r ∈ Rs, Nat.log 2 r ∈ Finset.range K' := by
    intro r hr
    have := (Finset.mem_Icc.1 (Finset.mem_filter.1 hr).1).2
    exact Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.log_mono_right this))
  have h2 : ∑ r ∈ Rs, (1 / 2 : ℝ) ^ (Nat.log 2 r) *
        (((r : ℝ) / (Nat.totient r : ℝ)) * Ysum s M K T1 a b r)
      = ∑ κ ∈ Finset.range K', (1 / 2 : ℝ) ^ κ * ∑ r ∈ Rs.filter (fun r => Nat.log 2 r = κ),
          ((r : ℝ) / (Nat.totient r : ℝ)) * Ysum s M K T1 a b r := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun κ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [(Finset.mem_filter.1 hr).2]
  have h3 : ∀ κ, ∑ r ∈ Rs.filter (fun r => Nat.log 2 r = κ),
        ((r : ℝ) / (Nat.totient r : ℝ)) * Ysum s M K T1 a b r
      ≤ ∑ r ∈ (Finset.Icc 1 (2 ^ (κ + 1))).filter (fun r => Nat.Coprime r s),
        ((r : ℝ) / (Nat.totient r : ℝ)) * Ysum s M K T1 a b r := by
    intro κ
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun r _ _ => by
      have := hY0 r; positivity
    intro r hr
    simp only [hRs, Finset.mem_filter, Finset.mem_Icc] at hr ⊢
    refine ⟨⟨hr.1.1.1, ?_⟩, hr.1.2⟩
    have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) r
    rw [hr.2] at this
    exact this.le
  have hsum : ∑ r ∈ Rs, (1 / (Nat.totient r : ℝ)) * Ysum s M K T1 a b r
      ≤ ∑ κ ∈ Finset.range K', CLS * Real.sqrt (α * β) * ((1 / 2 : ℝ) ^ κ *
          (Real.sqrt M * Real.sqrt K) + 2 * Real.sqrt (s * T1) * (Real.sqrt M + Real.sqrt K)
          + 4 * 2 ^ κ * (s * T1)) := by
    refine (Finset.sum_le_sum h1).trans ?_
    rw [h2]
    refine Finset.sum_le_sum fun κ _ => ?_
    exact (mul_le_mul_of_nonneg_left (h3 κ) (by positivity)).trans
      (ls_kappa CLS hCLS hLS s M K T1 hs hM hK hT1 a b α β hα0 hβ0 hα hβ κ)
  refine hsum.trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum]
  have g1 := sum_geometric_two_le K'
  have g2 : ∑ κ ∈ Finset.range K', (2 : ℝ) ^ κ ≤ 2 * R0 := by
    rw [geom_sum_eq (by norm_num), hK']
    have : ((2 ^ Nat.log 2 R0 : ℕ) : ℝ) ≤ R0 := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    push_cast at this
    rw [pow_succ]
    linarith
  have hsK : 0 ≤ Real.sqrt M * Real.sqrt K := by positivity
  have hst : 0 ≤ (s : ℝ) * T1 := by positivity
  have hc : 0 ≤ CLS * Real.sqrt (α * β) := by positivity
  apply mul_le_mul_of_nonneg_left _ hc
  have hK'c : (K' : ℝ) = Nat.log 2 R0 + 1 := by rw [hK']; push_cast; ring
  rw [hK'c]
  have f1 := mul_le_mul_of_nonneg_right g1 hsK
  have f2 := mul_le_mul_of_nonneg_right g2 hst
  nlinarith

/-! ### The summed Type II bound -/

/-- Mellin data for the weights `F_q`, uniformly in `q ∈ Qs`. -/
structure MellinData (Qs : Finset ℕ) (Fq Ftq : ℕ → ℝ → ℂ) (C1 C2 T1 : ℝ) : Prop where
  integrable : ∀ q ∈ Qs, Integrable (Ftq q)
  cont : ∀ q ∈ Qs, Continuous (Ftq q)
  inv : ∀ q ∈ Qs, ∀ x : ℝ, 0 < x →
    Fq q x = (1 / (2 * Real.pi)) * ∫ t : ℝ, Ftq q t * (x : ℂ) ^ (-((t : ℂ) * I))
  bound1 : ∀ q ∈ Qs, ∀ t, ‖Ftq q t‖ ≤ C1
  bound2 : ∀ q ∈ Qs, ∀ t, T1 ≤ |t| → ‖Ftq q t‖ ≤ C2 * (1 + |t|) ^ (-(2 : ℝ))

/-- The twist `λ = χ* ψ`. -/
def lamPair {q s : ℕ} (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ s) (n : ℕ) : ℂ :=
  χ.primitiveCharacter (n : ZMod χ.conductor) * ψ (n : ZMod s)

open Classical in
/-- **A good dyadic block, summed over `q, χ, ψ`.** -/
theorem blockSum_good (CLS : ℝ) (hCLS : 0 < CLS) (hLS : LSHyp CLS)
    (CK2 ε : ℝ) (hK2 : ∀ X : ℝ, 1 ≤ X → ∀ m : ℕ, 1 ≤ m →
      ∑ q ∈ (Icc 1 ⌊X⌋₊).filter (m ∣ ·), (1 : ℝ) / Nat.totient q ≤ CK2 * X ^ ε / Nat.totient m)
    (s : ℕ) (hs : 1 ≤ s) (Q' : ℝ) (hQ' : 1 / 2 ≤ Q') (Qs : Finset ℕ)
    (hQs : ∀ q ∈ Qs, 1 ≤ q ∧ (q : ℝ) ≤ 2 * Q' ∧ Nat.Coprime q s)
    (N : ℝ) (hN : 1 ≤ N) (Fq Ftq : ℕ → ℝ → ℂ) (C1 C2 T1 : ℝ) (hT1 : 1 ≤ T1) (hC1 : 0 ≤ C1)
    (hC2 : 0 ≤ C2) (hCK2 : 0 ≤ CK2) (hMD : MellinData Qs Fq Ftq C1 C2 T1)
    (U0 : ℕ) (hU0 : 1 ≤ U0) (a b : ℕ → ℂ) (Ba Bb : ℝ) (hBa : 0 < Ba) (hBb : 0 < Bb)
    (ha : ∀ m : ℕ, (m : ℝ) ≤ 4 * N → ‖a m‖ ≤ Ba) (hb : ∀ k : ℕ, (k : ℝ) ≤ 4 * N → ‖b k‖ ≤ Bb)
    (M K : ℕ) (hM1 : 1 ≤ M) (hK1 : 1 ≤ K) (hMU : U0 < 2 * M) (hKU : U0 < 2 * K)
    (hMK : (M : ℝ) * K < 2 * N) :
    ∑ q ∈ Qs, (1 / (Nat.totient q : ℝ)) * ∑ χ : DirichletCharacter ℂ q,
        ∑ ψ : DirichletCharacter ℂ s,
          ‖∑ m ∈ Ioc M (2 * M), ∑ k ∈ Ioc K (2 * K),
            a m * b k * lamPair χ ψ m * lamPair χ ψ k * Fq q ((m * k : ℕ) : ℝ)‖
      ≤ Ba * Bb * (C1 / (2 * Real.pi) * CK2 * (2 * Q') ^ ε * CLS *
            (4 * N + 8 * (Nat.log 2 ⌊2 * Q'⌋₊ + 1) * Real.sqrt (s * T1) *
              Real.sqrt (N / U0) * Real.sqrt (2 * N) + 8 * ⌊2 * Q'⌋₊ * (s * T1) * Real.sqrt (2 * N))
          + Qs.card * s.totient * (C2 * I2 * (2 * N) / (2 * Real.pi))) := by
  have hpi : 0 < 2 * Real.pi := by positivity
  set R0 := ⌊2 * Q'⌋₊ with hR0
  have hR01 : 1 ≤ R0 := Nat.le_floor (by push_cast; linarith)
  set Rs := (Icc 1 R0).filter (fun r => Nat.Coprime r s) with hRs
  have hM0 : (1 : ℝ) ≤ M := by exact_mod_cast hM1
  have hK0 : (1 : ℝ) ≤ K := by exact_mod_cast hK1
  have hMN : (M : ℝ) < 2 * N := lt_of_le_of_lt (le_mul_of_one_le_right (by positivity) hK0) hMK
  have hKN : (K : ℝ) < 2 * N := lt_of_le_of_lt (le_mul_of_one_le_left (by positivity) hM0) hMK
  set Φψ : (Σ r : ℕ, DirichletCharacter ℂ r) → DirichletCharacter ℂ s → ℝ := fun x ψ =>
    ∫ t in (-T1)..T1, ‖dirPoly M a x.2 ψ t‖ * ‖dirPoly K b x.2 ψ t‖ with hΦψ
  set Φ : (Σ r : ℕ, DirichletCharacter ℂ r) → ℝ := fun x => ∑ ψ : DirichletCharacter ℂ s, Φψ x ψ
    with hΦ
  have hΦψ0 : ∀ x ψ, 0 ≤ Φψ x ψ := fun x ψ =>
    intervalIntegral.integral_nonneg (by linarith) fun t _ => by positivity
  have hΦ0 : ∀ x, 0 ≤ Φ x := fun x => Finset.sum_nonneg fun ψ _ => hΦψ0 x ψ
  set c1 := C1 / (2 * Real.pi) with hc1
  set c2 := C2 * I2 * ((M * Ba) * (K * Bb)) / (2 * Real.pi) with hc2
  have hc10 : 0 ≤ c1 := by positivity
  have hc20 : 0 ≤ c2 := by have := I2_nonneg; positivity
  -- Step 1: each block
  have hblock : ∀ q ∈ Qs, ∀ (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ s),
      ‖∑ m ∈ Ioc M (2 * M), ∑ k ∈ Ioc K (2 * K),
          a m * b k * lamPair χ ψ m * lamPair χ ψ k * Fq q ((m * k : ℕ) : ℝ)‖
        ≤ c1 * Φψ (primData χ) ψ + c2 := by
    intro q hq χ ψ
    have hS1 : ∀ m ∈ Ioc M (2 * M), 1 ≤ m := fun m hm => by
      have := (Finset.mem_Ioc.1 hm).1; omega
    have hS2 : ∀ k ∈ Ioc K (2 * K), 1 ≤ k := fun k hk => by
      have := (Finset.mem_Ioc.1 hk).1; omega
    have e : ∑ m ∈ Ioc M (2 * M), ∑ k ∈ Ioc K (2 * K),
          a m * b k * lamPair χ ψ m * lamPair χ ψ k * Fq q ((m * k : ℕ) : ℝ)
        = ∑ m ∈ Ioc M (2 * M), ∑ k ∈ Ioc K (2 * K),
          (a m * lamPair χ ψ m) * (b k * lamPair χ ψ k) * Fq q ((m * k : ℕ) : ℝ) :=
      Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun k _ => by ring
    rw [e]
    refine (block_mellin (Fq q) (Ftq q) (hMD.integrable q hq) (hMD.cont q hq) (hMD.inv q hq)
      C1 C2 T1 (by linarith) hC2 (hMD.bound1 q hq) (hMD.bound2 q hq) _ _ hS1 hS2
      (fun m => a m * lamPair χ ψ m) (fun k => b k * lamPair χ ψ k)).trans ?_
    have hA : ∀ t : ℝ, ∑ m ∈ Ioc M (2 * M), (a m * lamPair χ ψ m) * (m : ℂ) ^ (-((t : ℂ) * I))
        = dirPoly M a χ.primitiveCharacter ψ t := fun t =>
      Finset.sum_congr rfl fun m _ => by simp only [lamPair]; ring
    have hB : ∀ t : ℝ, ∑ k ∈ Ioc K (2 * K), (b k * lamPair χ ψ k) * (k : ℂ) ^ (-((t : ℂ) * I))
        = dirPoly K b χ.primitiveCharacter ψ t := fun t =>
      Finset.sum_congr rfl fun m _ => by simp only [lamPair]; ring
    simp_rw [hA, hB]
    have hlam : ∀ n, ‖lamPair χ ψ n‖ ≤ 1 := fun n => by
      simp only [lamPair, norm_mul]
      calc ‖χ.primitiveCharacter (n : ZMod χ.conductor)‖ * ‖ψ (n : ZMod s)‖ ≤ 1 * 1 :=
            mul_le_mul (DirichletCharacter.norm_le_one _ _) (DirichletCharacter.norm_le_one _ _)
              (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have hSA : ∑ m ∈ Ioc M (2 * M), ‖a m * lamPair χ ψ m‖ ≤ M * Ba := by
      calc ∑ m ∈ Ioc M (2 * M), ‖a m * lamPair χ ψ m‖ ≤ ∑ m ∈ Ioc M (2 * M), Ba := by
            refine Finset.sum_le_sum fun m hm => ?_
            have hm2 : (m : ℝ) ≤ 4 * N := by
              have := (Finset.mem_Ioc.1 hm).2
              have : (m : ℝ) ≤ 2 * M := by exact_mod_cast this
              linarith
            rw [norm_mul]
            exact (mul_le_of_le_one_right (norm_nonneg _) (hlam m)).trans (ha m hm2)
        _ = M * Ba := by
            rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, show 2 * M - M = M by omega]
    have hSB : ∑ k ∈ Ioc K (2 * K), ‖b k * lamPair χ ψ k‖ ≤ K * Bb := by
      calc ∑ k ∈ Ioc K (2 * K), ‖b k * lamPair χ ψ k‖ ≤ ∑ k ∈ Ioc K (2 * K), Bb := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hk2 : (k : ℝ) ≤ 4 * N := by
              have := (Finset.mem_Ioc.1 hk).2
              have : (k : ℝ) ≤ 2 * K := by exact_mod_cast this
              linarith
            rw [norm_mul]
            exact (mul_le_of_le_one_right (norm_nonneg _) (hlam k)).trans (hb k hk2)
        _ = K * Bb := by
            rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, show 2 * K - K = K by omega]
    have hI2 := I2_nonneg
    have hprod : (∑ m ∈ Ioc M (2 * M), ‖a m * lamPair χ ψ m‖) *
        (∑ k ∈ Ioc K (2 * K), ‖b k * lamPair χ ψ k‖) ≤ (M * Ba) * (K * Bb) :=
      mul_le_mul hSA hSB (by positivity) (by positivity)
    have : (1 / (2 * Real.pi)) * ((C1 * Φψ (primData χ) ψ) +
        C2 * I2 * ((∑ m ∈ Ioc M (2 * M), ‖a m * lamPair χ ψ m‖) *
          ∑ k ∈ Ioc K (2 * K), ‖b k * lamPair χ ψ k‖))
        ≤ c1 * Φψ (primData χ) ψ + c2 := by
      rw [hc1, hc2]
      have := mul_le_mul_of_nonneg_left hprod (by positivity : 0 ≤ C2 * I2)
      have h2 : 0 < 1 / (2 * Real.pi) := by positivity
      calc (1 / (2 * Real.pi)) * ((C1 * Φψ (primData χ) ψ) + C2 * I2 *
            ((∑ m ∈ Ioc M (2 * M), ‖a m * lamPair χ ψ m‖) *
              ∑ k ∈ Ioc K (2 * K), ‖b k * lamPair χ ψ k‖))
          ≤ (1 / (2 * Real.pi)) * ((C1 * Φψ (primData χ) ψ) + C2 * I2 * ((M * Ba) * (K * Bb))) := by
            gcongr
        _ = _ := by ring
    exact this
  -- Step 2: sum over `q, χ, ψ`
  have hw : ∀ q, 0 ≤ (1 / (Nat.totient q : ℝ)) := fun q => by positivity
  have hstep2 : ∑ q ∈ Qs, (1 / (Nat.totient q : ℝ)) * ∑ χ : DirichletCharacter ℂ q,
        ∑ ψ : DirichletCharacter ℂ s,
          ‖∑ m ∈ Ioc M (2 * M), ∑ k ∈ Ioc K (2 * K),
            a m * b k * lamPair χ ψ m * lamPair χ ψ k * Fq q ((m * k : ℕ) : ℝ)‖
      ≤ c1 * (∑ q ∈ Qs, (1 / (Nat.totient q : ℝ)) * ∑ χ : DirichletCharacter ℂ q, Φ (primData χ))
        + Qs.card * s.totient * c2 := by
    have hs' : NeZero s := ⟨by omega⟩
    have hcs := card_dirichletCharacter s
    calc _ ≤ ∑ q ∈ Qs, (1 / (Nat.totient q : ℝ)) * ∑ χ : DirichletCharacter ℂ q,
          ∑ ψ : DirichletCharacter ℂ s, (c1 * Φψ (primData χ) ψ + c2) :=
          Finset.sum_le_sum fun q hq => mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun χ _ => Finset.sum_le_sum fun ψ _ => hblock q hq χ ψ) (hw q)
      _ = ∑ q ∈ Qs, (c1 * ((1 / (Nat.totient q : ℝ)) * ∑ χ : DirichletCharacter ℂ q,
            Φ (primData χ)) + s.totient * c2) := by
          refine Finset.sum_congr rfl fun q hq => ?_
          have hq' : NeZero q := ⟨by have := (hQs q hq).1; omega⟩
          have hcq := card_dirichletCharacter q
          have hφq : (Nat.totient q : ℝ) ≠ 0 := by
            have := Nat.totient_pos.2 (hQs q hq).1; positivity
          simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
          rw [hcs, hcq]
          simp only [hΦ]
          field_simp
      _ = c1 * (∑ q ∈ Qs, (1 / (Nat.totient q : ℝ)) * ∑ χ : DirichletCharacter ℂ q,
            Φ (primData χ)) + Qs.card * s.totient * c2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]; ring
  -- Step 3: regrouping and `K2`
  have hRsdiv : ∀ q ∈ Qs, ∀ r, r ∣ q → r ∈ Rs := by
    intro q hq r hr
    obtain ⟨hq1, hq2, hq3⟩ := hQs q hq
    have hr1 : 1 ≤ r := Nat.pos_of_dvd_of_pos hr hq1
    have hrq : r ≤ q := Nat.le_of_dvd hq1 hr
    simp only [hRs, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨hr1, Nat.le_floor ?_⟩, Nat.Coprime.coprime_dvd_left hr hq3⟩
    have : (r : ℝ) ≤ q := by exact_mod_cast hrq
    linarith
  have hreg := regroup_primitive Qs Rs hRsdiv (fun q => 1 / (Nat.totient q : ℝ)) hw Φ hΦ0
  have hX1 : (1 : ℝ) ≤ 2 * Q' := by linarith
  have hK2' : ∀ r ∈ Rs, ∑ q ∈ Qs.filter (r ∣ ·), (1 / (Nat.totient q : ℝ))
      ≤ CK2 * (2 * Q') ^ ε * (1 / (Nat.totient r : ℝ)) := by
    intro r hr
    have hr1 : 1 ≤ r := (Finset.mem_Icc.1 (Finset.mem_filter.1 hr).1).1
    refine le_trans ?_ ((hK2 (2 * Q') hX1 r hr1).trans (le_of_eq (by ring)))
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun q _ _ => hw q
    intro q hq
    simp only [Finset.mem_filter, Finset.mem_Icc] at hq ⊢
    obtain ⟨hq1, hq2, -⟩ := hQs q hq.1
    exact ⟨⟨hq1, Nat.le_floor hq2⟩, hq.2⟩
  have hYdef : ∀ r, ∑ χ' ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter
      (fun χ' => χ'.IsPrimitive), Φ ⟨r, χ'⟩ = Ysum s M K T1 a b r := fun r => rfl
  have hY0 := Ysum_nonneg s M K (by linarith : (0 : ℝ) ≤ T1) a b
  have hstep3 : ∑ q ∈ Qs, (1 / (Nat.totient q : ℝ)) * ∑ χ : DirichletCharacter ℂ q, Φ (primData χ)
      ≤ CK2 * (2 * Q') ^ ε * ∑ r ∈ Rs, (1 / (Nat.totient r : ℝ)) * Ysum s M K T1 a b r := by
    refine hreg.trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun r hr => ?_
    rw [hYdef]
    calc Ysum s M K T1 a b r * ∑ q ∈ Qs.filter (r ∣ ·), (1 / (Nat.totient q : ℝ))
        ≤ Ysum s M K T1 a b r * (CK2 * (2 * Q') ^ ε * (1 / (Nat.totient r : ℝ))) :=
          mul_le_mul_of_nonneg_left (hK2' r hr) (hY0 r)
      _ = _ := by ring
  -- Step 4: the large sieve
  have hα : ∑ n ∈ Ioc M (2 * M), ‖a n‖ ^ 2 ≤ M * Ba ^ 2 := by
    calc ∑ n ∈ Ioc M (2 * M), ‖a n‖ ^ 2 ≤ ∑ n ∈ Ioc M (2 * M), Ba ^ 2 := by
          refine Finset.sum_le_sum fun n hn => ?_
          have : (n : ℝ) ≤ 2 * M := by exact_mod_cast (Finset.mem_Ioc.1 hn).2
          exact pow_le_pow_left₀ (norm_nonneg _) (ha n (by linarith)) 2
      _ = M * Ba ^ 2 := by
          rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, show 2 * M - M = M by omega]
  have hβ : ∑ n ∈ Ioc K (2 * K), ‖b n‖ ^ 2 ≤ K * Bb ^ 2 := by
    calc ∑ n ∈ Ioc K (2 * K), ‖b n‖ ^ 2 ≤ ∑ n ∈ Ioc K (2 * K), Bb ^ 2 := by
          refine Finset.sum_le_sum fun n hn => ?_
          have : (n : ℝ) ≤ 2 * K := by exact_mod_cast (Finset.mem_Ioc.1 hn).2
          exact pow_le_pow_left₀ (norm_nonneg _) (hb n (by linarith)) 2
      _ = K * Bb ^ 2 := by
          rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, show 2 * K - K = K by omega]
  have hls := ls_block CLS hCLS hLS s R0 M K T1 hs hR01 hM1 hK1 hT1 a b (M * Ba ^ 2) (K * Bb ^ 2)
    (by positivity) (by positivity) hα hβ
  -- arithmetic
  set K' : ℝ := (Nat.log 2 R0 : ℝ) + 1 with hK'
  set sM := Real.sqrt M
  set sK := Real.sqrt K
  have hsMK : Real.sqrt ((M * Ba ^ 2) * (K * Bb ^ 2)) = Ba * Bb * (sM * sK) := by
    rw [show (M : ℝ) * Ba ^ 2 * (K * Bb ^ 2) = (Ba * Bb) ^ 2 * (M * K) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), Real.sqrt_mul (by positivity)]
  rw [hsMK] at hls
  have hsM0 : 0 ≤ sM := Real.sqrt_nonneg _
  have hsK0 : 0 ≤ sK := Real.sqrt_nonneg _
  have hMM : sM * sM = M := Real.mul_self_sqrt (by positivity)
  have hKK : sK * sK = K := Real.mul_self_sqrt (by positivity)
  have hsMKle : sM * sK ≤ Real.sqrt (2 * N) := by
    rw [← Real.sqrt_mul (by positivity)]; exact Real.sqrt_le_sqrt hMK.le
  have hU0r : (1 : ℝ) ≤ U0 := by exact_mod_cast hU0
  have hMU' : (M : ℝ) ≤ 4 * (N / U0) := by
    have h1 : (U0 : ℝ) < 2 * K := by exact_mod_cast hKU
    rw [mul_div_assoc', le_div_iff₀ (by positivity)]
    nlinarith
  have hKU' : (K : ℝ) ≤ 4 * (N / U0) := by
    have h1 : (U0 : ℝ) < 2 * M := by exact_mod_cast hMU
    rw [mul_div_assoc', le_div_iff₀ (by positivity)]
    nlinarith
  have hsq4 : Real.sqrt (4 * (N / U0)) = 2 * Real.sqrt (N / U0) := by
    rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsMle : sM ≤ 2 * Real.sqrt (N / U0) := by rw [← hsq4]; exact Real.sqrt_le_sqrt hMU'
  have hsKle : sK ≤ 2 * Real.sqrt (N / U0) := by rw [← hsq4]; exact Real.sqrt_le_sqrt hKU'
  have hsT : 0 ≤ Real.sqrt (s * T1) := Real.sqrt_nonneg _
  have hK'0 : 0 ≤ K' := by positivity
  have hR0r : (0 : ℝ) ≤ R0 := by positivity
  have hP : sM * sK * (2 * (sM * sK) + 2 * K' * Real.sqrt (s * T1) * (sM + sK) + 8 * R0 * (s * T1))
      ≤ 4 * N + 8 * K' * Real.sqrt (s * T1) * Real.sqrt (N / U0) * Real.sqrt (2 * N)
        + 8 * R0 * (s * T1) * Real.sqrt (2 * N) := by
    have t1 : sM * sK * (2 * (sM * sK)) ≤ 4 * N := by
      have : sM * sK * (2 * (sM * sK)) = 2 * ((sM * sM) * (sK * sK)) := by ring
      rw [this, hMM, hKK]; linarith
    have t2 : sM * sK * (2 * K' * Real.sqrt (s * T1) * (sM + sK))
        ≤ 8 * K' * Real.sqrt (s * T1) * Real.sqrt (N / U0) * Real.sqrt (2 * N) := by
      have h1 : sM + sK ≤ 4 * Real.sqrt (N / U0) := by linarith
      have h2 : 0 ≤ 2 * K' * Real.sqrt (s * T1) := by positivity
      calc sM * sK * (2 * K' * Real.sqrt (s * T1) * (sM + sK))
          ≤ Real.sqrt (2 * N) * (2 * K' * Real.sqrt (s * T1) * (4 * Real.sqrt (N / U0))) :=
            mul_le_mul hsMKle (mul_le_mul_of_nonneg_left h1 h2) (by positivity) (by positivity)
        _ = _ := by ring
    have t3 : sM * sK * (8 * R0 * (s * T1)) ≤ 8 * R0 * (s * T1) * Real.sqrt (2 * N) := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left hsMKle (by positivity)
    have e : sM * sK * (2 * (sM * sK) + 2 * K' * Real.sqrt (s * T1) * (sM + sK) + 8 * R0 * (s * T1))
        = sM * sK * (2 * (sM * sK)) + sM * sK * (2 * K' * Real.sqrt (s * T1) * (sM + sK))
          + sM * sK * (8 * R0 * (s * T1)) := by ring
    rw [e]; linarith
  have hc2le : c2 ≤ Ba * Bb * (C2 * I2 * (2 * N) / (2 * Real.pi)) := by
    rw [hc2]
    have hI2 := I2_nonneg
    have : (M * Ba) * (K * Bb) ≤ Ba * Bb * (2 * N) := by
      have : (M * Ba) * (K * Bb) = Ba * Bb * (M * K) := by ring
      rw [this]; exact mul_le_mul_of_nonneg_left hMK.le (by positivity)
    rw [div_le_iff₀ hpi, mul_div_assoc', div_mul_cancel₀ _ hpi.ne']
    calc C2 * I2 * ((M * Ba) * (K * Bb)) ≤ C2 * I2 * (Ba * Bb * (2 * N)) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by ring
  refine hstep2.trans ?_
  have hQc : (0 : ℝ) ≤ Qs.card * s.totient := by positivity
  have hfin1 : c1 * (∑ q ∈ Qs, (1 / (Nat.totient q : ℝ)) * ∑ χ : DirichletCharacter ℂ q,
      Φ (primData χ)) ≤ Ba * Bb * (C1 / (2 * Real.pi) * CK2 * (2 * Q') ^ ε * CLS *
        (4 * N + 8 * K' * Real.sqrt (s * T1) * Real.sqrt (N / U0) * Real.sqrt (2 * N)
          + 8 * R0 * (s * T1) * Real.sqrt (2 * N))) := by
    have hQe : 0 ≤ CK2 * (2 * Q') ^ ε := by positivity
    calc c1 * (∑ q ∈ Qs, (1 / (Nat.totient q : ℝ)) * ∑ χ : DirichletCharacter ℂ q,
          Φ (primData χ))
        ≤ c1 * (CK2 * (2 * Q') ^ ε * (CLS * (Ba * Bb * (sM * sK)) *
          (2 * (sM * sK) + 2 * K' * Real.sqrt (s * T1) * (sM + sK) + 8 * R0 * (s * T1)))) :=
          mul_le_mul_of_nonneg_left (hstep3.trans (mul_le_mul_of_nonneg_left hls hQe)) hc10
      _ = c1 * CK2 * (2 * Q') ^ ε * CLS * (Ba * Bb) * (sM * sK *
          (2 * (sM * sK) + 2 * K' * Real.sqrt (s * T1) * (sM + sK) + 8 * R0 * (s * T1))) := by ring
      _ ≤ c1 * CK2 * (2 * Q') ^ ε * CLS * (Ba * Bb) * (4 * N + 8 * K' * Real.sqrt (s * T1) *
          Real.sqrt (N / U0) * Real.sqrt (2 * N) + 8 * R0 * (s * T1) * Real.sqrt (2 * N)) :=
          mul_le_mul_of_nonneg_left hP (by positivity)
      _ = _ := by rw [hc1]; ring
  have hfin2 := mul_le_mul_of_nonneg_left hc2le hQc
  calc _ ≤ Ba * Bb * (C1 / (2 * Real.pi) * CK2 * (2 * Q') ^ ε * CLS *
        (4 * N + 8 * K' * Real.sqrt (s * T1) * Real.sqrt (N / U0) * Real.sqrt (2 * N)
          + 8 * R0 * (s * T1) * Real.sqrt (2 * N)))
        + Qs.card * s.totient * (Ba * Bb * (C2 * I2 * (2 * N) / (2 * Real.pi))) :=
        add_le_add hfin1 hfin2
    _ = _ := by rw [hK']; ring

lemma swap_sums {s : ℕ} (Qs : Finset ℕ) (w : ℕ → ℝ) (I : ℕ)
    (f : (q : ℕ) → DirichletCharacter ℂ q → DirichletCharacter ℂ s → ℕ → ℕ → ℝ) :
    ∑ q ∈ Qs, w q * ∑ χ : DirichletCharacter ℂ q, ∑ ψ : DirichletCharacter ℂ s,
        ∑ i ∈ range I, ∑ j ∈ range I, f q χ ψ i j
      = ∑ i ∈ range I, ∑ j ∈ range I, ∑ q ∈ Qs, w q * ∑ χ : DirichletCharacter ℂ q,
          ∑ ψ : DirichletCharacter ℂ s, f q χ ψ i j := by
  have h1 : ∀ q (χ : DirichletCharacter ℂ q), ∑ ψ : DirichletCharacter ℂ s,
      ∑ i ∈ range I, ∑ j ∈ range I, f q χ ψ i j
      = ∑ i ∈ range I, ∑ j ∈ range I, ∑ ψ : DirichletCharacter ℂ s, f q χ ψ i j := by
    intro q χ
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  have h2 : ∀ q, ∑ χ : DirichletCharacter ℂ q, ∑ i ∈ range I, ∑ j ∈ range I,
      ∑ ψ : DirichletCharacter ℂ s, f q χ ψ i j
      = ∑ i ∈ range I, ∑ j ∈ range I, ∑ χ : DirichletCharacter ℂ q,
          ∑ ψ : DirichletCharacter ℂ s, f q χ ψ i j := by
    intro q
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  simp_rw [h1, h2, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

open Classical in
/-- **The summed Type II bound (Steps 7–9), general coefficients.** For the Type II sum of
Vaughan's identity with coefficients `a_m`, `b_k` (vanishing for `m, k ≤ U₀`, bounded by
`B_a`, `B_b` on `[1, 4N]`) and twist `λ = χ* ψ`, summed over `q ∈ Qs`, `χ mod q` (weight
`1/φ(q)`) and `ψ mod s`. -/
theorem typeII_summed (CLS : ℝ) (hCLS : 0 < CLS) (hLS : LSHyp CLS)
    (CK2 ε : ℝ) (hK2 : ∀ X : ℝ, 1 ≤ X → ∀ m : ℕ, 1 ≤ m →
      ∑ q ∈ (Icc 1 ⌊X⌋₊).filter (m ∣ ·), (1 : ℝ) / Nat.totient q ≤ CK2 * X ^ ε / Nat.totient m)
    (s : ℕ) (hs : 1 ≤ s) (Q' : ℝ) (hQ' : 1 / 2 ≤ Q') (Qs : Finset ℕ)
    (hQs : ∀ q ∈ Qs, 1 ≤ q ∧ (q : ℝ) ≤ 2 * Q' ∧ Nat.Coprime q s)
    (N : ℝ) (hN : 1 ≤ N) (Fq Ftq : ℕ → ℝ → ℂ) (C1 C2 T1 : ℝ) (hT1 : 1 ≤ T1) (hC1 : 0 ≤ C1)
    (hC2 : 0 ≤ C2) (hCK2 : 0 ≤ CK2) (hMD : MellinData Qs Fq Ftq C1 C2 T1)
    (hsupp : ∀ q ∈ Qs, ∀ x : ℝ, 2 * N ≤ x → Fq q x = 0)
    (U0 : ℕ) (hU0 : 1 ≤ U0) (a b : ℕ → ℂ) (ha0 : ∀ m, m ≤ U0 → a m = 0)
    (hb0 : ∀ k, k ≤ U0 → b k = 0) (Ba Bb : ℝ) (hBa : 0 < Ba) (hBb : 0 < Bb)
    (ha : ∀ m : ℕ, (m : ℝ) ≤ 4 * N → ‖a m‖ ≤ Ba) (hb : ∀ k : ℕ, (k : ℝ) ≤ 4 * N → ‖b k‖ ≤ Bb) :
    ∑ q ∈ Qs, (1 / (Nat.totient q : ℝ)) * ∑ χ : DirichletCharacter ℂ q,
        ∑ ψ : DirichletCharacter ℂ s,
          ‖∑ m ∈ Icc 1 ⌊2 * N⌋₊, ∑ k ∈ Icc 1 (⌊2 * N⌋₊ / m),
            a m * b k * lamPair χ ψ m * lamPair χ ψ k * Fq q ((m * k : ℕ) : ℝ)‖
      ≤ ((Nat.log 2 ⌊2 * N⌋₊ + 1 : ℕ) : ℝ) ^ 2 * (Ba * Bb * (C1 / (2 * Real.pi) * CK2 *
            (2 * Q') ^ ε * CLS *
            (4 * N + 8 * (Nat.log 2 ⌊2 * Q'⌋₊ + 1) * Real.sqrt (s * T1) *
              Real.sqrt (N / U0) * Real.sqrt (2 * N) + 8 * ⌊2 * Q'⌋₊ * (s * T1) * Real.sqrt (2 * N))
          + Qs.card * s.totient * (C2 * I2 * (2 * N) / (2 * Real.pi)))) := by
  set X := ⌊2 * N⌋₊ with hX
  set I := Nat.log 2 X + 1 with hI
  have hXI : X < 2 ^ I := Nat.lt_pow_succ_log_self (by norm_num) X
  set Bound := Ba * Bb * (C1 / (2 * Real.pi) * CK2 * (2 * Q') ^ ε * CLS *
            (4 * N + 8 * (Nat.log 2 ⌊2 * Q'⌋₊ + 1) * Real.sqrt (s * T1) *
              Real.sqrt (N / U0) * Real.sqrt (2 * N) + 8 * ⌊2 * Q'⌋₊ * (s * T1) * Real.sqrt (2 * N))
          + Qs.card * s.totient * (C2 * I2 * (2 * N) / (2 * Real.pi))) with hBound
  have hBound0 : 0 ≤ Bound := by
    have := I2_nonneg
    have : 0 ≤ (2 * Q') ^ ε := Real.rpow_nonneg (by linarith) _
    positivity
  have hw : ∀ q, 0 ≤ (1 / (Nat.totient q : ℝ)) := fun q => by positivity
  set B : (q : ℕ) → DirichletCharacter ℂ q → DirichletCharacter ℂ s → ℕ → ℕ → ℂ :=
    fun q χ ψ i j => ∑ m ∈ Ioc (2 ^ i) (2 * 2 ^ i), ∑ k ∈ Ioc (2 ^ j) (2 * 2 ^ j),
      a m * b k * lamPair χ ψ m * lamPair χ ψ k * Fq q ((m * k : ℕ) : ℝ) with hB
  -- the dyadic decomposition, pointwise in `(q, χ, ψ)`
  have hdec : ∀ q ∈ Qs, ∀ (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ s),
      ‖∑ m ∈ Icc 1 X, ∑ k ∈ Icc 1 (X / m),
          a m * b k * lamPair χ ψ m * lamPair χ ψ k * Fq q ((m * k : ℕ) : ℝ)‖
        ≤ ∑ i ∈ range I, ∑ j ∈ range I, ‖B q χ ψ i j‖ := by
    intro q hq χ ψ
    rw [typeII_dyadic X I hXI a b (lamPair χ ψ) (fun n => Fq q (n : ℝ)) (ha0 1 hU0) (hb0 1 hU0)
      fun n hn => hsupp q hq n ?_]
    · exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => norm_sum_le _ _)
    · have h1 : (X : ℝ) + 1 ≤ n := by exact_mod_cast hn
      have h2 := Nat.lt_floor_add_one (2 * N)
      rw [← hX] at h2
      linarith
  -- each block, summed
  have hblk : ∀ i j, ∑ q ∈ Qs, (1 / (Nat.totient q : ℝ)) * ∑ χ : DirichletCharacter ℂ q,
      ∑ ψ : DirichletCharacter ℂ s, ‖B q χ ψ i j‖ ≤ Bound := by
    intro i j
    set M := 2 ^ i with hM
    set K := 2 ^ j with hK
    have hM1 : 1 ≤ M := Nat.one_le_two_pow
    have hK1 : 1 ≤ K := Nat.one_le_two_pow
    by_cases hgood : U0 < 2 * M ∧ U0 < 2 * K ∧ (M : ℝ) * K < 2 * N
    · exact blockSum_good CLS hCLS hLS CK2 ε hK2 s hs Q' hQ' Qs hQs N hN Fq Ftq C1 C2 T1 hT1 hC1
        hC2 hCK2 hMD U0 hU0 a b Ba Bb hBa hBb ha hb M K hM1 hK1 hgood.1 hgood.2.1 hgood.2.2
    · refine le_trans (le_of_eq ?_) hBound0
      refine Finset.sum_eq_zero fun q hq => ?_
      rw [Finset.sum_eq_zero fun χ _ => Finset.sum_eq_zero fun ψ _ => ?_, mul_zero]
      rw [norm_eq_zero]
      refine Finset.sum_eq_zero fun m hm => Finset.sum_eq_zero fun k hk => ?_
      have hm' := Finset.mem_Ioc.1 hm
      have hk' := Finset.mem_Ioc.1 hk
      simp only [not_and_or, not_lt] at hgood
      rcases hgood with h | h | h
      · rw [ha0 m (by omega)]; ring
      · rw [hb0 k (by omega)]; ring
      · rw [hsupp q hq _ ?_]; · ring
        have hmk : M * K ≤ m * k := Nat.mul_le_mul hm'.1.le hk'.1.le
        have : ((M * K : ℕ) : ℝ) ≤ ((m * k : ℕ) : ℝ) := by exact_mod_cast hmk
        push_cast at this ⊢
        linarith
  calc _ ≤ ∑ q ∈ Qs, (1 / (Nat.totient q : ℝ)) * ∑ χ : DirichletCharacter ℂ q,
        ∑ ψ : DirichletCharacter ℂ s, ∑ i ∈ range I, ∑ j ∈ range I, ‖B q χ ψ i j‖ :=
        Finset.sum_le_sum fun q hq => mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun χ _ => Finset.sum_le_sum fun ψ _ => hdec q hq χ ψ) (hw q)
    _ = ∑ i ∈ range I, ∑ j ∈ range I, ∑ q ∈ Qs, (1 / (Nat.totient q : ℝ)) *
          ∑ χ : DirichletCharacter ℂ q, ∑ ψ : DirichletCharacter ℂ s, ‖B q χ ψ i j‖ :=
        swap_sums Qs _ I (fun q χ ψ i j => ‖B q χ ψ i j‖)
    _ ≤ ∑ i ∈ range I, ∑ j ∈ range I, Bound :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hblk i j
    _ = (I : ℝ) ^ 2 * Bound := by
        rw [Finset.sum_const, Finset.sum_const, Finset.card_range, nsmul_eq_mul, nsmul_eq_mul]
        ring

end CoreLam

end DigitSums.H1.SH
