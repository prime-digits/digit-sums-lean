import DigitSums.H4P.SpecD5.S3_ArcBridge
import DigitSums.H4P.SpecD5.S3_Vec
import DigitSums.H4P.SpecD5.S3_Num

/-!
# Q13143: eq:arc-i of Step 3 (pointwise error bound `‖E_h‖² ≤ C₃ X U^{3/2} log⁴(2X)`)
from `ArcNode` + Dirichlet + the window bounds of Q13046.
-/

open Finset

namespace H4P.SpecD5.LMS.S3

open H4P.HL.D.G10 (Gw)

/-- Dirichlet's approximation with a coprime fraction. -/
lemma dirichlet_coprime (ξ : ℝ) (n : ℕ) (hn : 0 < n) :
    ∃ (q : ℕ) (a : ℤ), 1 ≤ q ∧ q ≤ n ∧ IsCoprime a (q : ℤ) ∧
      |(q : ℝ) * ξ - a| ≤ 1 / ((n : ℝ) + 1) := by
  obtain ⟨j, k, hk0, hkn, hjk⟩ := Real.exists_int_int_abs_mul_sub_le ξ hn
  have hg : 0 < Int.gcd j k := Int.gcd_pos_of_ne_zero_right j hk0.ne'
  obtain ⟨g, m', n', hg0, hgcd, hj, hk⟩ := Int.exists_gcd_one' hg
  have hgz : (1 : ℤ) ≤ g := by exact_mod_cast hg0
  have hn'pos : 0 < n' := by
    by_contra h
    push_neg at h
    nlinarith
  have hq : ((n'.toNat : ℕ) : ℤ) = n' := Int.toNat_of_nonneg hn'pos.le
  refine ⟨n'.toNat, m', ?_, ?_, ?_, ?_⟩
  · omega
  · have : n' ≤ k := by rw [hk]; nlinarith
    omega
  · rw [hq]
    exact Int.isCoprime_iff_gcd_eq_one.mpr hgcd
  · have e1 : ((n'.toNat : ℕ) : ℝ) = (n' : ℝ) := by exact_mod_cast hq
    rw [e1]
    have e2 : (k : ℝ) * ξ - j = (g : ℝ) * ((n' : ℝ) * ξ - m') := by
      rw [hk, hj]; push_cast; ring
    have hgR : (1 : ℝ) ≤ g := by exact_mod_cast hgz
    have h3 : |(n' : ℝ) * ξ - m'| ≤ |(k : ℝ) * ξ - j| := by
      rw [e2, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < g)]
      nlinarith [abs_nonneg ((n' : ℝ) * ξ - m')]
    exact le_trans h3 hjk

/-- Major-arc datum: `q ≤ U^{1/4}`, `|ϑ - a/q| ≤ U^{-3/4}` (stated as `|η|⁴ U³ ≤ 1`). -/
def MajP (U : ℕ) (ϑ : ℝ) (p : ℕ × ℤ) : Prop :=
  1 ≤ p.1 ∧ ((p.1 : ℝ)) ^ 4 ≤ U ∧ IsCoprime p.2 (p.1 : ℤ) ∧
    |ϑ - (p.2 : ℝ) / p.1| ^ 4 * (U : ℝ) ^ 3 ≤ 1

/-- The major-arc model `M_h = μ(q)/φ(q) W_U[t^{(η)}]` (zero off the major arcs); the pair `(a,q)`
is chosen classically (it is unique for large `U`, but uniqueness is not needed here). -/
noncomputable def Mvec (X : ℝ) (U : ℕ) (ϑ : ℝ) : EuclideanSpace ℂ (Fin (⌊4 * X⌋₊ + 1 + U)) := by
  classical
  exact if h : ∃ p : ℕ × ℤ, MajP U ϑ p then
    ((ArithmeticFunction.moebius (Classical.choose h).1 : ℂ) /
      (Nat.totient (Classical.choose h).1 : ℂ)) •
      wv (lmsSet X) (tseq (ϑ - ((Classical.choose h).2 : ℝ) / (Classical.choose h).1)) U _
  else 0

lemma sqnorm_sub (s : Finset ℕ) (A B : ℕ → ℂ) (c : ℂ) (U N : ℕ) :
    ‖wv s A U N - c • wv s B U N‖ ^ 2 =
      ∑ m ∈ range N, ‖Gw s A U m - c * Gw s B U m‖ ^ 2 := by
  rw [← wv_sub, norm_sq_wv]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [Gw_comb]

lemma sq_add_le_two {E : Type*} [NormedAddCommGroup E] (x y : E) :
    ‖x + y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  have h1 := norm_add_le x y
  nlinarith [sq_nonneg (‖x‖ - ‖y‖), norm_nonneg (x + y), norm_nonneg x, norm_nonneg y]

/-- the body of `ArcNode` after the GRH hypothesis. -/
def ArcBody (C2 : ℝ) : Prop :=
  ∀ (X : ℝ) (U q : ℕ) (a : ℤ) (η : ℝ), 2 ≤ U → (U : ℝ) ≤ X →
    1 ≤ q → (q : ℝ) ≤ X → IsCoprime a (q : ℤ) → |η| ≤ 1 / 2 →
    ∑ m ∈ range (⌊4 * X⌋₊ + 1 + U),
        ‖H4P.HL.D.G10.Gw (lmsSet X) (coefA ((a : ℝ) / q + η)) U m -
          ((ArithmeticFunction.moebius q : ℂ) / (Nat.totient q : ℂ)) *
            H4P.HL.D.G10.Gw (lmsSet X) (tseq η) U m‖ ^ 2 ≤
      C2 * q * X * (U : ℝ) ^ 2 * (1 / (U : ℝ) + |η|) * Real.log (2 * X) ^ 4

lemma norm_c_le_one (q : ℕ) (hq : 1 ≤ q) :
    ‖(ArithmeticFunction.moebius q : ℂ) / (Nat.totient q : ℂ)‖ ≤ 1 := by
  rw [norm_div]
  have h1 : ‖(ArithmeticFunction.moebius q : ℂ)‖ ≤ 1 := by
    have := ArithmeticFunction.abs_moebius_le_one (n := q)
    rw [Complex.norm_intCast]
    exact_mod_cast this
  have h2 : (1 : ℝ) ≤ ‖(Nat.totient q : ℂ)‖ := by
    have : 1 ≤ Nat.totient q := Nat.totient_pos.2 (by omega)
    simpa using this
  exact (div_le_one (by linarith)).2 (le_trans h1 h2)

lemma norm_c_le_inv (q : ℕ) (hq : 1 ≤ q) :
    ‖(ArithmeticFunction.moebius q : ℂ) / (Nat.totient q : ℂ)‖ ≤ 1 / (Nat.totient q : ℝ) := by
  rw [norm_div]
  have h1 : ‖(ArithmeticFunction.moebius q : ℂ)‖ ≤ 1 := by
    have := ArithmeticFunction.abs_moebius_le_one (n := q)
    rw [Complex.norm_intCast]
    exact_mod_cast this
  have h2 : ‖(Nat.totient q : ℂ)‖ = (Nat.totient q : ℝ) := by simp
  rw [h2]
  have : (0 : ℝ) < Nat.totient q := by exact_mod_cast Nat.totient_pos.2 (by omega)
  exact div_le_div_of_nonneg_right h1 this.le

/-- `Nat.log 2 q + 1 ≤ 3 log(2X)` for `1 ≤ q ≤ X`, `X ≥ 2`. -/
lemma natlog_le (q : ℕ) (X : ℝ) (hq : 1 ≤ q) (hqX : (q : ℝ) ≤ X) (hX : 2 ≤ X) :
    ((Nat.log 2 q : ℝ) + 1) ≤ 3 * Real.log (2 * X) := by
  have h2 : 2 ^ Nat.log 2 q ≤ q := Nat.pow_log_le_self 2 (by omega)
  have h3 : ((2 : ℝ) ^ Nat.log 2 q) ≤ X := le_trans (by exact_mod_cast h2) hqX
  have h4 : (Nat.log 2 q : ℝ) * Real.log 2 ≤ Real.log X := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) h3
  have hl2 := Real.log_two_gt_d9
  have hL1 : (1 : ℝ) ≤ Real.log (2 * X) := by
    have h4' : (4 : ℝ) ≤ 2 * X := by linarith
    have : Real.log 4 ≤ Real.log (2 * X) := Real.log_le_log (by norm_num) h4'
    have h42 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    linarith
  have hlogX : Real.log X ≤ Real.log (2 * X) := Real.log_le_log (by linarith) (by linarith)
  have hn : (Nat.log 2 q : ℝ) ≤ 2 * Real.log X := by
    have : (Nat.log 2 q : ℝ) * (1 / 2) ≤ (Nat.log 2 q : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    linarith
  linarith

/-- major arc case. -/
lemma caseA {C2 : ℝ} (hC2 : 0 < C2) (hC : ArcBody C2) (X : ℝ) (U : ℕ) (ϑ u : ℝ)
    (hu0 : 0 ≤ u) (hu4 : u ^ 4 = U) (hu2 : 2 ≤ u) (hUX : (U : ℝ) ≤ X) (p : ℕ × ℤ)
    (hp : MajP U ϑ p) :
    ‖wv (lmsSet X) (coefA ϑ) U (⌊4 * X⌋₊ + 1 + U) -
        ((ArithmeticFunction.moebius p.1 : ℂ) / (Nat.totient p.1 : ℂ)) •
          wv (lmsSet X) (tseq (ϑ - (p.2 : ℝ) / p.1)) U (⌊4 * X⌋₊ + 1 + U)‖ ^ 2 ≤
      2 * C2 * X * u ^ 6 * Real.log (2 * X) ^ 4 := by
  obtain ⟨q, a⟩ := p
  obtain ⟨hq1, hq4, hcop, hη⟩ := hp
  simp only at hq1 hq4 hcop hη ⊢
  set η : ℝ := ϑ - (a : ℝ) / q with hηdef
  have hUr : (2 : ℝ) ≤ U := by rw [← hu4]; nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hu2 4]
  have hX2 : (2 : ℝ) ≤ X := le_trans hUr hUX
  have hU2 : 2 ≤ U := by exact_mod_cast hUr
  have hqu : (q : ℝ) ≤ u := by
    by_contra h
    push_neg at h
    have := pow_lt_pow_left₀ h hu0 (by norm_num : (4 : ℕ) ≠ 0)
    rw [hu4] at this
    linarith
  have hqX : (q : ℝ) ≤ X := by
    have : u ≤ u ^ 4 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hu2 3, sq_nonneg u]
    linarith
  have hE : |η| * u ^ 3 ≤ 1 := by
    have h1 : (|η| * u ^ 3) ^ 4 ≤ 1 := by
      have : (|η| * u ^ 3) ^ 4 = |η| ^ 4 * (U : ℝ) ^ 3 := by rw [← hu4]; ring
      rw [this]; exact hη
    exact (pow_le_one_iff_of_nonneg (by positivity) (by norm_num)).1 h1
  have hη2 : |η| ≤ 1 / 2 := by
    have h8 : (8 : ℝ) ≤ u ^ 3 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hu2 3]
    have : |η| * 8 ≤ 1 := by nlinarith [abs_nonneg η]
    linarith
  have hshape : ϑ = (a : ℝ) / q + η := by rw [hηdef]; ring
  have key := hC X U q a η hU2 hUX hq1 hqX hcop hη2
  rw [← hshape, ← sqnorm_sub] at key
  refine le_trans key ?_
  have hb : (q : ℝ) * (U : ℝ) ^ 2 * (1 / (U : ℝ) + |η|) ≤ 2 * u ^ 6 := by
    have hUpos : (0 : ℝ) < U := by linarith
    have e1 : (q : ℝ) * (U : ℝ) ^ 2 * (1 / (U : ℝ) + |η|) = q * U + q * U ^ 2 * |η| := by
      field_simp
    rw [e1, ← hu4]
    have h1 : (q : ℝ) * u ^ 4 ≤ u * u ^ 4 := mul_le_mul_of_nonneg_right hqu (by positivity)
    have h2 : (q : ℝ) * (u ^ 4) ^ 2 * |η| ≤ u * (u ^ 4) ^ 2 * |η| :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hqu (by positivity)) (abs_nonneg _)
    have h3 : u * (u ^ 4) ^ 2 * |η| = u ^ 6 * (|η| * u ^ 3) := by ring
    have h4 : u ^ 6 * (|η| * u ^ 3) ≤ u ^ 6 := by
      nlinarith [pow_nonneg hu0 6]
    have h5 : u * u ^ 4 ≤ u ^ 6 := by
      nlinarith [pow_nonneg hu0 5, pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) (by linarith : (1:ℝ) ≤ u) 5]
    linarith
  have hL : 0 ≤ Real.log (2 * X) ^ 4 := by positivity
  have : C2 * q * X * (U : ℝ) ^ 2 * (1 / (U : ℝ) + |η|) * Real.log (2 * X) ^ 4 =
      C2 * X * ((q : ℝ) * (U : ℝ) ^ 2 * (1 / (U : ℝ) + |η|)) * Real.log (2 * X) ^ 4 := by ring
  rw [this]
  have hCX : 0 ≤ C2 * X := by positivity
  calc C2 * X * ((q : ℝ) * (U : ℝ) ^ 2 * (1 / (U : ℝ) + |η|)) * Real.log (2 * X) ^ 4
      ≤ C2 * X * (2 * u ^ 6) * Real.log (2 * X) ^ 4 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb hCX) hL
    _ = 2 * C2 * X * u ^ 6 * Real.log (2 * X) ^ 4 := by ring

/-- `‖W_U[t^{(η)}]‖² ≤ 6 X B²` when every window sum is `≤ B`. -/
lemma wt_sq_le (X : ℝ) (U : ℕ) (η B : ℝ) (hB : 0 ≤ B) (hUX : (U : ℝ) ≤ X) (hX : 1 ≤ X)
    (hw : ∀ m, ‖Gw (lmsSet X) (tseq η) U m‖ ≤ B) :
    ‖wv (lmsSet X) (tseq η) U (⌊4 * X⌋₊ + 1 + U)‖ ^ 2 ≤ 6 * X * B ^ 2 := by
  have h := wv_t_norm_le X η U (⌊4 * X⌋₊ + 1 + U) B hB hw
  have hN : ((⌊4 * X⌋₊ + 1 + U : ℕ) : ℝ) ≤ 6 * X := by
    push_cast
    have := Nat.floor_le (show (0 : ℝ) ≤ 4 * X by linarith)
    linarith
  have h2 : ‖wv (lmsSet X) (tseq η) U (⌊4 * X⌋₊ + 1 + U)‖ ^ 2 ≤
      (Real.sqrt ((⌊4 * X⌋₊ + 1 + U : ℕ) : ℝ) * B) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)] at h2
  calc _ ≤ _ := h2
    _ ≤ 6 * X * B ^ 2 := mul_le_mul_of_nonneg_right hN (by positivity)

set_option maxHeartbeats 2000000 in
/-- minor arc case. -/
lemma caseB {C2 : ℝ} (hC2 : 0 < C2) (hC : ArcBody C2) (X : ℝ) (U : ℕ) (ϑ u : ℝ)
    (hu0 : 0 ≤ u) (hu4 : u ^ 4 = U) (hu2 : 2 ≤ u) (hUX : (U : ℝ) ≤ X)
    (hno : ¬ ∃ p : ℕ × ℤ, MajP U ϑ p) :
    ‖wv (lmsSet X) (coefA ϑ) U (⌊4 * X⌋₊ + 1 + U)‖ ^ 2 ≤
      (4 * C2 + 108) * X * u ^ 6 * Real.log (2 * X) ^ 4 := by
  have hUr : (2 : ℝ) ≤ U := by rw [← hu4]; nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hu2 4]
  have hX2 : (2 : ℝ) ≤ X := le_trans hUr hUX
  have hU2 : 2 ≤ U := by exact_mod_cast hUr
  have hL1 : (1 : ℝ) ≤ Real.log (2 * X) := by
    have h4' : (4 : ℝ) ≤ 2 * X := by linarith
    have : Real.log 4 ≤ Real.log (2 * X) := Real.log_le_log (by norm_num) h4'
    have h42 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    have := Real.log_two_gt_d9
    linarith
  set L := Real.log (2 * X) with hLdef
  have hL4 : 1 ≤ L ^ 4 := one_le_pow₀ hL1
  have hu6 : (0 : ℝ) ≤ u ^ 6 := by positivity
  -- Dirichlet with n = ⌊u²⌋
  have hu2sq : (4 : ℝ) ≤ u ^ 2 := by nlinarith
  have hn0 : 0 < ⌊u ^ 2⌋₊ := Nat.floor_pos.2 (by linarith)
  obtain ⟨q, a, hq1, hqn, hcop, hdir⟩ := dirichlet_coprime ϑ ⌊u ^ 2⌋₊ hn0
  have hnle : ((⌊u ^ 2⌋₊ : ℕ) : ℝ) ≤ u ^ 2 := Nat.floor_le (by positivity)
  have hnlt : u ^ 2 < ((⌊u ^ 2⌋₊ : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one _
  have hqr : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hqu2 : (q : ℝ) ≤ u ^ 2 := le_trans (by exact_mod_cast hqn) hnle
  have hqX : (q : ℝ) ≤ X := by
    have : u ^ 2 ≤ u ^ 4 := by nlinarith
    linarith
  set η : ℝ := ϑ - (a : ℝ) / q with hηdef
  have hqpos : (0 : ℝ) < q := by linarith
  have hqη : (q : ℝ) * |η| ≤ 1 / (u ^ 2) := by
    have e1 : (q : ℝ) * ϑ - a = (q : ℝ) * η := by rw [hηdef]; field_simp
    rw [e1, abs_mul, abs_of_pos hqpos] at hdir
    refine le_trans hdir ?_
    exact one_div_le_one_div_of_le (by positivity) hnlt.le
  have hqη' : (q : ℝ) * |η| * u ^ 2 ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hqη (by positivity : (0 : ℝ) ≤ u ^ 2)
    rwa [one_div, inv_mul_cancel₀ (by positivity)] at this
  have hη4 : |η| ≤ 1 / 4 := by
    nlinarith [abs_nonneg η, mul_nonneg (abs_nonneg η) (by linarith : (0 : ℝ) ≤ q - 1)]
  have hη2 : |η| ≤ 1 / 2 := by linarith
  have hshape : ϑ = (a : ℝ) / q + η := by rw [hηdef]; ring
  have key := hC X U q a η hU2 hUX hq1 hqX hcop hη2
  rw [← hshape, ← sqnorm_sub] at key
  set c : ℂ := (ArithmeticFunction.moebius q : ℂ) / (Nat.totient q : ℂ) with hc
  set Wt := wv (lmsSet X) (tseq η) U (⌊4 * X⌋₊ + 1 + U) with hWt
  set W := wv (lmsSet X) (coefA ϑ) U (⌊4 * X⌋₊ + 1 + U) with hW
  -- bound on the Arc error
  have hb : (q : ℝ) * (U : ℝ) ^ 2 * (1 / (U : ℝ) + |η|) ≤ 2 * u ^ 6 := by
    have hUpos : (0 : ℝ) < U := by linarith
    have e1 : (q : ℝ) * (U : ℝ) ^ 2 * (1 / (U : ℝ) + |η|) = q * U + (q * |η|) * U ^ 2 := by
      field_simp
    rw [e1, ← hu4]
    have h1 : (q : ℝ) * u ^ 4 ≤ u ^ 2 * u ^ 4 := mul_le_mul_of_nonneg_right hqu2 (by positivity)
    have h2 : (q : ℝ) * |η| * (u ^ 4) ^ 2 ≤ 1 / (u ^ 2) * (u ^ 4) ^ 2 :=
      mul_le_mul_of_nonneg_right hqη (by positivity)
    have h3 : 1 / (u ^ 2) * (u ^ 4) ^ 2 = u ^ 6 := by field_simp
    have h4 : u ^ 2 * u ^ 4 = u ^ 6 := by ring
    linarith
  have hErr : ‖W - c • Wt‖ ^ 2 ≤ 2 * C2 * X * u ^ 6 * L ^ 4 := by
    refine le_trans key ?_
    have : C2 * q * X * (U : ℝ) ^ 2 * (1 / (U : ℝ) + |η|) * L ^ 4 =
        C2 * X * ((q : ℝ) * (U : ℝ) ^ 2 * (1 / (U : ℝ) + |η|)) * L ^ 4 := by ring
    rw [this]
    have hCX : 0 ≤ C2 * X := by positivity
    calc C2 * X * ((q : ℝ) * (U : ℝ) ^ 2 * (1 / (U : ℝ) + |η|)) * L ^ 4
        ≤ C2 * X * (2 * u ^ 6) * L ^ 4 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb hCX) (by positivity)
      _ = 2 * C2 * X * u ^ 6 * L ^ 4 := by ring
  -- bound on the subtracted term
  have hsub : ‖c • Wt‖ ^ 2 ≤ 54 * X * u ^ 6 * L ^ 4 := by
    rw [norm_smul, mul_pow]
    by_cases hqu : (q : ℝ) ≤ u
    · -- q ≤ D₀: then |η| > ρ₀
      have hηbig : 1 < |η| * u ^ 3 := by
        by_contra hle
        push_neg at hle
        apply hno
        refine ⟨(q, a), hq1, ?_, hcop, ?_⟩
        · show (q : ℝ) ^ 4 ≤ U
          rw [← hu4]; exact pow_le_pow_left₀ (by positivity) hqu 4
        · show |ϑ - (a : ℝ) / q| ^ 4 * (U : ℝ) ^ 3 ≤ 1
          have : |η| ^ 4 * (U : ℝ) ^ 3 = (|η| * u ^ 3) ^ 4 := by rw [← hu4]; ring
          rw [← hηdef, this]
          exact pow_le_one₀ (by positivity) hle
      have hηpos : 0 < |η| := by
        by_contra h0
        have : |η| = 0 := le_antisymm (not_lt.1 h0) (abs_nonneg _)
        rw [this] at hηbig; linarith
      have hnd : nd η = |η| := by
        unfold nd
        have : round η = 0 := by
          rw [round_eq_zero_iff]
          exact Set.mem_Ico.2 ⟨by linarith [(abs_le.1 hη4).1], by linarith [(abs_le.1 hη4).2]⟩
        rw [this]; simp
      have hndpos : 0 < nd η := by rw [hnd]; exact hηpos
      have hw : ∀ m, ‖Gw (lmsSet X) (tseq η) U m‖ ≤ u ^ 3 / 2 := by
        intro m
        refine le_trans (Gw_t_le_inv X η U m hndpos) ?_
        rw [hnd]
        have : 1 / (2 * |η|) ≤ u ^ 3 / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
        exact this
      have h1 := wt_sq_le X U η (u ^ 3 / 2) (by positivity) hUX (by linarith) hw
      have hc := norm_c_le_one q hq1
      have hc2 : ‖c‖ ^ 2 ≤ 1 := by
        have := pow_le_pow_left₀ (norm_nonneg c) hc 2; simpa using this
      calc ‖c‖ ^ 2 * ‖Wt‖ ^ 2 ≤ 1 * (6 * X * (u ^ 3 / 2) ^ 2) :=
            mul_le_mul hc2 h1 (by positivity) (by norm_num)
        _ = 3 / 2 * X * u ^ 6 := by ring
        _ ≤ 54 * X * u ^ 6 * L ^ 4 := by
            have : 0 ≤ X * u ^ 6 := by positivity
            nlinarith
    · push_neg at hqu
      have hw : ∀ m, ‖Gw (lmsSet X) (tseq η) U m‖ ≤ U := fun m => Gw_t_le_U X η U m
      have h1 := wt_sq_le X U η U (by positivity) hUX (by linarith) hw
      have htot := totient_mul_log_ge q hq1
      have hlam := natlog_le q X hq1 hqX hX2
      have hφpos : (0 : ℝ) < Nat.totient q := by exact_mod_cast Nat.totient_pos.2 (by omega)
      have hc := norm_c_le_inv q hq1
      -- ‖c‖ ≤ 3L/u
      have hc' : ‖c‖ ≤ 3 * L / u := by
        refine le_trans hc ?_
        rw [div_le_div_iff₀ hφpos (by linarith)]
        have : (q : ℝ) ≤ Nat.totient q * (3 * L) :=
          le_trans htot (mul_le_mul_of_nonneg_left hlam hφpos.le)
        nlinarith
      have hc2 : ‖c‖ ^ 2 ≤ (3 * L / u) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hc' 2
      calc ‖c‖ ^ 2 * ‖Wt‖ ^ 2 ≤ (3 * L / u) ^ 2 * (6 * X * (U : ℝ) ^ 2) :=
            mul_le_mul hc2 h1 (by positivity) (by positivity)
        _ = 54 * X * u ^ 6 * L ^ 2 := by rw [← hu4]; field_simp; ring
        _ ≤ 54 * X * u ^ 6 * L ^ 4 := by
            have : L ^ 2 ≤ L ^ 4 := pow_le_pow_right₀ hL1 (by norm_num)
            have : 0 ≤ 54 * X * u ^ 6 := by positivity
            nlinarith
  have hdec : W = (W - c • Wt) + c • Wt := by abel
  have hsq := sq_add_le_two (W - c • Wt) (c • Wt)
  rw [← hdec] at hsq
  have hXpos : 0 ≤ X * u ^ 6 * L ^ 4 := by positivity
  nlinarith

/-- **eq:arc-i** of Step 3, from `ArcNode` (hence from N3.6): for every `ϑ`,
`‖W_U[a^{(ϑ)}] - M(ϑ)‖² ≤ C₃ X U^{3/2} log⁴(2X)`. -/
theorem arc_i (hA : ArcNode) (hG : Lit_Alp26_GRH) :
    ∃ C3 : ℝ, 0 < C3 ∧ ∀ (X : ℝ) (U : ℕ) (ϑ : ℝ), 16 ≤ U → (U : ℝ) ≤ X →
      ‖wv (lmsSet X) (coefA ϑ) U (⌊4 * X⌋₊ + 1 + U) - Mvec X U ϑ‖ ^ 2 ≤
        C3 * X * (U : ℝ) ^ (3 / 2 : ℝ) * Real.log (2 * X) ^ 4 := by
  obtain ⟨C2, hC2, hC⟩ := hA hG
  refine ⟨4 * C2 + 108, by positivity, ?_⟩
  intro X U ϑ hU hUX
  set u : ℝ := Real.sqrt (Real.sqrt (U : ℝ)) with hu
  have hU0 : (0 : ℝ) ≤ U := Nat.cast_nonneg _
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hu4 : u ^ 4 = U := by
    have h1 : u ^ 2 = Real.sqrt (U : ℝ) := Real.sq_sqrt (Real.sqrt_nonneg _)
    have h2 : (Real.sqrt (U : ℝ)) ^ 2 = U := Real.sq_sqrt hU0
    calc u ^ 4 = (u ^ 2) ^ 2 := by ring
      _ = (U : ℝ) := by rw [h1, h2]
  have hU16 : (16 : ℝ) ≤ U := by exact_mod_cast hU
  have hu2 : 2 ≤ u := by
    by_contra h
    push_neg at h
    have := pow_lt_pow_left₀ h hu0 (by norm_num : (4 : ℕ) ≠ 0)
    rw [hu4] at this
    norm_num at this
    linarith
  have hu6 : (U : ℝ) ^ (3 / 2 : ℝ) = u ^ 6 := by
    rw [← hu4, ← Real.rpow_natCast u 4, ← Real.rpow_mul hu0]
    rw [← Real.rpow_natCast u 6]
    norm_num
  rw [hu6]
  unfold Mvec
  by_cases hex : ∃ p : ℕ × ℤ, MajP U ϑ p
  · rw [dif_pos hex]
    have := caseA hC2 hC X U ϑ u hu0 hu4 hu2 hUX _ (Classical.choose_spec hex)
    refine le_trans this ?_
    have hL : 0 ≤ X * u ^ 6 * Real.log (2 * X) ^ 4 := by
      have : (0 : ℝ) ≤ X := by linarith
      positivity
    nlinarith
  · rw [dif_neg hex, sub_zero]
    exact caseB hC2 hC X U ϑ u hu0 hu4 hu2 hUX hex

end H4P.SpecD5.LMS.S3

#print axioms H4P.SpecD5.LMS.S3.arc_i
