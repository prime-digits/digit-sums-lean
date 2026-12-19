import Mathlib
import DigitSums.H1A.ColumnFinalTypeI

/-!
# Type II sums (`ColumnFinalTypeII`, step G9c)

Rows `a` in a dyadic block, Cauchy–Schwarz in the column `c`, row pairs `(a, a')` handled by the
column bound with `E₂ = conj E` (good pairs) or trivially (exceptional pairs, `bad_pairs`).
-/

namespace ColumnCS

open Finset DigitSums.H1A.Spec DigitSums.H1A.InternalSpecs D40dSampler H1ADivisor
open scoped BigOperators ComplexConjugate

noncomputable section

/-- The conjugate of a distinguished decomposition is a nuisance decomposition. -/
lemma nuisDecomp_conj (P : ColGeom) (D S : ℕ) (κ u M : ℝ) (E : ℕ → ℂ)
    (h : DistDecomp P D S κ u M E) : NuisDecomp P D S M False (fun m => conj (E m)) := by
  intro z hz
  obtain ⟨ι, coeff, distT, numOther, otherT, hmass, hprop, hdec⟩ := h z hz
  refine ⟨ι, fun α => conj (coeff α), fun α => numOther α + 1,
    fun α => Fin.cons (conjTab (distT α)) (fun q => conjTab (otherT α q)), ?_, ?_, ?_⟩
  · simpa using hmass
  · intro α hα
    obtain ⟨_, hval, hnum, _, hoth, _⟩ := hprop α hα
    refine ⟨show numOther α + 1 ≤ S / 2 by omega, fun q => ?_, fun h => h.elim⟩
    have hv : ∀ T : BlockTable P.lo P.hi, BlockTableValid D T → BlockTableValid D (conjTab T) := by
      intro T ⟨h1, h2, h3⟩
      exact ⟨h1, h2, fun x => by simpa [conjTab] using h3 x⟩
    refine Fin.cases ?_ (fun q => ?_) q
    · simpa using hv _ hval
    · simpa using hv _ (hoth q).1
  · intro m hm hodd hlab
    show conj (E m) = _
    rw [hdec m hm hodd hlab, map_sum]
    refine sum_congr rfl fun α _ => ?_
    rw [Fin.prod_univ_succ, map_mul, map_mul, map_prod]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [mul_assoc]; rfl

lemma Hs_le_log (K : ℕ) : Hs K ≤ 1 + Real.log ((K : ℝ) + 1) := by
  have e : Hs K = ∑ k ∈ range K, (1 : ℝ) / ((k : ℝ) + 1) := by
    unfold Hs
    induction K with
    | zero => simp
    | succ k ih => rw [sum_Icc_succ_top (by omega), ih, sum_range_succ]; push_cast; ring
  rw [e]; exact harmonic_sum_le K

lemma Hs_le_n (K n : ℕ) (hK : K ≤ 2 ^ n) : Hs K ≤ n + 2 := by
  refine (Hs_le_log K).trans ?_
  have h1 : (K : ℝ) + 1 ≤ 2 ^ (n + 1) := by
    have : (K : ℝ) ≤ 2 ^ n := by exact_mod_cast hK
    have : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    rw [pow_succ]; linarith
  have h2 := Real.log_le_log (by positivity) h1
  rw [Real.log_pow] at h2
  have := Real.log_two_lt_d9
  have : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by positivity
  push_cast at h2 this
  nlinarith

namespace ColSetting

variable (Q : ColSetting)

/-- The rest constant of the bilinear sums. -/
def Trest : ℝ := 2 ^ (Q.P.F + 1) / 2 ^ Q.P.W₀ + Real.sqrt (4 ^ Q.P.b * 6 * Q.C1 / 2 ^ Q.P.W₀)

lemma Trest_nonneg : 0 ≤ Q.Trest := by unfold Trest; positivity

/-- The column-indicator kernel. -/
def kern (L U a c : ℕ) : ℂ := if a * c ∈ oddSet Q.P.n L U then Q.E (a * c) else 0

lemma kern_norm (L U a c : ℕ) : ‖Q.kern L U a c‖ ≤ Q.M0 := by
  unfold kern; split_ifs with h
  · simp only [oddSet, mem_filter, mem_range] at h
    exact Q.hE _ (mem_range.2 h.1) h.2.2.2
  · simpa using Q.hM0

lemma kern_even (L U a c : ℕ) (ha : a % 2 = 0) : Q.kern L U a c = 0 := by
  unfold kern; rw [ite_eq_right_iff.2 (fun h => absurd h ?_)]
  simp only [oddSet, mem_filter, not_and]
  intro _ _ _; rw [Nat.mul_mod, ha]; simp

lemma oddSet_lt {n L U m : ℕ} (h : m ∈ oddSet n L U) : m < 2 ^ n := by
  simp only [oddSet, mem_filter, mem_range] at h; exact h.1

/-- Good row pairs: the column correlation. -/
lemma pair_good (L U i a a' : ℕ) (ha2 : a * 2 ^ Q.P.l ≤ 2 ^ Q.P.n)
    (ha'2 : a' * 2 ^ Q.P.l ≤ 2 ^ Q.P.n) (hao : a % 2 = 1) (ha'o : a' % 2 = 1) (hai : 2 ^ i ≤ a)
    (hg : Q.goodPair i a a') (K : ℕ) (hK : ∀ c, a * c < 2 ^ Q.P.n → c ≤ K) :
    ‖∑ c ∈ Icc 1 K, Q.kern L U a c * conj (Q.kern L U a' c)‖ ≤
      ((2 : ℝ) ^ Q.P.n / 2 ^ i + 1) * (Q.M * Q.M * Q.Bp) +
        2 ^ (3 * Q.P.l) * (Q.Lp i : ℝ) * (Q.M0 * Q.M0) := by
  classical
  have ha0 : 0 < a := by omega
  have ha'0 : 0 < a' := by omega
  set lo := max (max 1 (cdiv L a)) (max 1 (cdiv L a')) with hlo
  set hi := min (cdiv (min U (2 ^ Q.P.n)) a) (cdiv (min U (2 ^ Q.P.n)) a') with hhi
  have e : ∑ c ∈ Icc 1 K, Q.kern L U a c * conj (Q.kern L U a' c) =
      ∑ v ∈ (Ico lo hi).filter (fun v => v % 2 = 1), Q.E (a * v) * conj (Q.E (a' * v)) := by
    unfold kern
    have e1 : ∀ c, (if a * c ∈ oddSet Q.P.n L U then Q.E (a * c) else 0) *
        conj (if a' * c ∈ oddSet Q.P.n L U then Q.E (a' * c) else 0) =
        if (a * c ∈ oddSet Q.P.n L U ∧ a' * c ∈ oddSet Q.P.n L U) then
          Q.E (a * c) * conj (Q.E (a' * c)) else 0 := by
      intro c; split_ifs <;> simp_all
    simp_rw [e1]
    rw [← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext c
    have h1 := Finset.ext_iff.1 (typeI_column_set Q.P.n L U a hao) c
    have h2 := Finset.ext_iff.1 (typeI_column_set Q.P.n L U a' ha'o) c
    simp only [hlo, hhi, mem_filter, mem_Icc, mem_Ico, max_le_iff, lt_min_iff] at h1 h2 ⊢
    constructor
    · rintro ⟨⟨hc1, hcK⟩, hP, hP'⟩
      have hlt := oddSet_lt hP
      have hlt' := oddSet_lt hP'
      have hc2 : c ≤ 2 ^ Q.P.n := by nlinarith
      have := h1.1 ⟨⟨hc1, hc2⟩, hP⟩
      have := h2.1 ⟨⟨hc1, hc2⟩, hP'⟩
      omega
    · rintro ⟨⟨⟨⟨hA1, hA2⟩, hB1, hB2⟩, hC1, hC2⟩, hodd⟩
      have k1 := h1.2 ⟨⟨⟨hA1, hA2⟩, hC1⟩, hodd⟩
      have k2 := h2.2 ⟨⟨⟨hB1, hB2⟩, hC2⟩, hodd⟩
      exact ⟨⟨hA1, hK c (oddSet_lt k1.2)⟩, k1.2, k2.2⟩
  rw [e]
  have hJ : ∀ v ∈ Ico lo hi, a * v < 2 ^ Q.P.n ∧ a' * v < 2 ^ Q.P.n := by
    intro v hv
    obtain ⟨_, h2⟩ := mem_Ico.1 hv
    have k1 := (lt_cdiv_iff ha0).1 (lt_of_lt_of_le h2 (min_le_left _ _))
    have k2 := (lt_cdiv_iff ha'0).1 (lt_of_lt_of_le h2 (min_le_right _ _))
    exact ⟨lt_of_lt_of_le k1 (min_le_right _ _), lt_of_lt_of_le k2 (min_le_right _ _)⟩
  have hE2 : ∀ m ∈ range (2 ^ Q.P.n), m % 2 = 1 → ‖(fun m => conj (Q.E m)) m‖ ≤ Q.M0 := by
    intro m hm ho; simpa using Q.hE m hm ho
  have h := column_bound Q.P Q.hdisj Q.hΓ6 Q.hW₀4 Q.hl1 Q.hln Q.D Q.S Q.hD Q.hNo Q.κ Q.u Q.M Q.M
    Q.M0 Q.M0 Q.hM Q.hM Q.hM0 Q.hM0 Q.hu0 Q.E (fun m => conj (Q.E m)) False Q.hdec
    (nuisDecomp_conj Q.P Q.D Q.S Q.κ Q.u Q.M Q.E Q.hdec) Q.hE hE2 Q.hpos a a' hao ha'o ha2 ha'2
    lo hi hJ (Q.Lp i) (Q.Lp_ge i) (fun Obs hc _ => hg Obs hc) Q.hδ
  refine h.trans (add_le_add ?_ le_rfl)
  have hBp := Q.Bp_nonneg
  unfold Bp at hBp
  have hlen : ((hi - lo : ℕ) : ℝ) ≤ (2 : ℝ) ^ Q.P.n / 2 ^ i + 1 := by
    have h1 : hi ≤ cdiv (2 ^ Q.P.n) a := by
      refine (min_le_left _ _).trans ?_
      unfold cdiv
      exact Nat.div_le_div_right (by have := min_le_right U (2 ^ Q.P.n); omega)
    have h2 : ((hi - lo : ℕ) : ℝ) ≤ ((cdiv (2 ^ Q.P.n) a : ℕ) : ℝ) := by
      exact_mod_cast (Nat.sub_le _ _).trans h1
    have h3 := cdiv_real_le (2 ^ Q.P.n) a ha0
    have h4 : (2 : ℝ) ^ Q.P.n / a ≤ 2 ^ Q.P.n / 2 ^ i :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast hai)
    push_cast at h3; linarith
  have : 0 ≤ Q.M * Q.M * (colMass Q.P.b Q.P.n (Q.S + 2 * Q.D) * (Q.u +
      (2 * (((Q.S + 2 * Q.D : ℕ) : ℝ) * opDelta Q.P)) ^ ((1 : ℝ) / (2 : ℝ) ^ (Q.S + 2 * Q.D)))) :=
    mul_nonneg (mul_nonneg Q.hM Q.hM) hBp
  calc ((hi - lo : ℕ) : ℝ) * (Q.M * Q.M * (colMass Q.P.b Q.P.n (Q.S + 2 * Q.D) * (Q.u +
      (2 * (((Q.S + 2 * Q.D : ℕ) : ℝ) * opDelta Q.P)) ^ ((1 : ℝ) / (2 : ℝ) ^ (Q.S + 2 * Q.D)))))
      ≤ ((2 : ℝ) ^ Q.P.n / 2 ^ i + 1) * (Q.M * Q.M * (colMass Q.P.b Q.P.n (Q.S + 2 * Q.D) * (Q.u +
      (2 * (((Q.S + 2 * Q.D : ℕ) : ℝ) * opDelta Q.P)) ^ ((1 : ℝ) / (2 : ℝ) ^ (Q.S + 2 * Q.D))))) :=
        mul_le_mul_of_nonneg_right hlen this
    _ = _ := by unfold Bp; ring

lemma fib_two_pow (n i : ℕ) {a : ℕ} (ha : a ∈ (Icc 1 (2 ^ n)).filter (fun a => Nat.log 2 a = i)) :
    2 ^ i ≤ a ∧ a < 2 * 2 ^ i := mem_Ico.1 (fib_sub (2 ^ n) i ha)

lemma sum_sq_divisors_le (K n : ℕ) (hK : K ≤ 2 ^ n) (β : ℕ → ℝ)
    (hβ : ∀ b, |β b| ≤ (b.divisors.card : ℝ)) :
    ∑ c ∈ Icc 1 K, ‖((β c : ℝ) : ℂ)‖ ^ 2 ≤ K * ((n : ℝ) + 2) ^ 3 := by
  calc ∑ c ∈ Icc 1 K, ‖((β c : ℝ) : ℂ)‖ ^ 2 ≤ ∑ c ∈ Icc 1 K, (c.divisors.card : ℝ) ^ 2 := by
        refine sum_le_sum fun c _ => ?_
        rw [Complex.norm_real, Real.norm_eq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hβ c) 2
    _ ≤ K * Hs K ^ 3 := divisor_sq_sum K
    _ ≤ K * ((n : ℝ) + 2) ^ 3 := by
        gcongr
        · exact Hs_nonneg K
        · exact Hs_le_n K n hK

open Classical in
/-- **One dyadic block of the Type II sum.** -/
theorem typeII_block (L U i : ℕ) (hA : 2 ^ ((Q.P.E + 1) * Q.P.Wmax + Q.P.F) ≤ 2 ^ i)
    (hsm : i + 3 * Q.P.l + Q.Lam0 + Q.P.W₀ ≤ Q.P.n) (hil : i + 1 + Q.P.l ≤ Q.P.n)
    (α β : ℕ → ℝ) (hα : ∀ a, |α a| ≤ Q.P.n) (hβ : ∀ b, |β b| ≤ (b.divisors.card : ℝ)) :
    ‖∑ a ∈ (Icc 1 (2 ^ Q.P.n)).filter (fun a => Nat.log 2 a = i), ((α a : ℝ) : ℂ) *
        ∑ b ∈ col Q.P.n L U a, ((β b : ℝ) : ℂ) * Q.E (a * b)‖ ≤
      ((Q.P.n : ℝ) + 2) ^ 3 * 2 ^ Q.P.n * (Q.M * Real.sqrt (2 * Q.Bp) + Q.M0 * Real.sqrt Q.Trest) := by
  set fib := (Icc 1 (2 ^ Q.P.n)).filter (fun a => Nat.log 2 a = i) with hfibdef
  set K : ℕ := 2 ^ (Q.P.n - i) with hKdef
  have hin : i ≤ Q.P.n := by omega
  have hKn : K ≤ 2 ^ Q.P.n := Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)
  have hiK : 2 ^ i * K = 2 ^ Q.P.n := by rw [hKdef, ← pow_add, Nat.add_sub_cancel' hin]
  -- column bound `c < K` for rows of the block
  have hcK : ∀ a ∈ fib, ∀ c, a * c < 2 ^ Q.P.n → c < K := by
    intro a ha c hc
    have h1 := (fib_two_pow _ _ ha).1
    have : 2 ^ i * c < 2 ^ i * K := by rw [hiK]; exact lt_of_le_of_lt (Nat.mul_le_mul_right c h1) hc
    exact Nat.lt_of_mul_lt_mul_left this
  have hrow : ∀ a ∈ fib, ∑ b ∈ col Q.P.n L U a, ((β b : ℝ) : ℂ) * Q.E (a * b) =
      ∑ c ∈ Icc 1 K, ((β c : ℝ) : ℂ) * Q.kern L U a c := by
    intro a ha
    unfold kern
    simp_rw [mul_ite, mul_zero]
    rw [← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext c
    simp only [col, mem_filter, mem_Icc]
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩
      exact ⟨⟨h1, (hcK a ha c (oddSet_lt h3)).le⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨h1, h2.trans hKn⟩, h3⟩
  have e : ∑ a ∈ fib, ((α a : ℝ) : ℂ) * ∑ b ∈ col Q.P.n L U a, ((β b : ℝ) : ℂ) * Q.E (a * b) =
      ∑ a ∈ fib, ∑ c ∈ Icc 1 K, ((α a : ℝ) : ℂ) * ((β c : ℝ) : ℂ) * Q.kern L U a c := by
    refine sum_congr rfl fun a ha => ?_
    rw [hrow a ha, mul_sum]; refine sum_congr rfl fun c _ => ?_; ring
  rw [e]
  set Bad := (fib ×ˢ fib).filter (fun p : ℕ × ℕ => p.1 % 2 = 1 ∧ p.2 % 2 = 1 ∧
    ¬ Q.goodPair i p.1 p.2) with hBad
  have hBp := Q.Bp_nonneg
  have hM := Q.hM
  have hM0 := Q.hM0
  set Bg : ℝ := ((2 : ℝ) ^ Q.P.n / 2 ^ i + 1) * (Q.M * Q.M * Q.Bp) +
    2 ^ (3 * Q.P.l) * (Q.Lp i : ℝ) * (Q.M0 * Q.M0) with hBg
  set Bb : ℝ := (K : ℝ) * (Q.M0 * Q.M0) with hBb
  have hBg0 : 0 ≤ Bg := by positivity
  have hBb0 : 0 ≤ Bb := by positivity
  have hal : ∀ a ∈ fib, a * 2 ^ Q.P.l ≤ 2 ^ Q.P.n := by
    intro a ha
    have h2 := (fib_two_pow _ _ ha).2
    calc a * 2 ^ Q.P.l ≤ 2 * 2 ^ i * 2 ^ Q.P.l := Nat.mul_le_mul_right _ h2.le
      _ = 2 ^ (i + 1 + Q.P.l) := by ring
      _ ≤ 2 ^ Q.P.n := Nat.pow_le_pow_right (by norm_num) hil
  have hgood : ∀ r ∈ fib, ∀ r' ∈ fib, (r, r') ∉ Bad →
      ‖∑ c ∈ Icc 1 K, Q.kern L U r c * conj (Q.kern L U r' c)‖ ≤ Bg := by
    intro r hr r' hr' hnb
    rcases Nat.mod_two_eq_zero_or_one r with he | ho
    · simp [Q.kern_even L U r _ he, hBg0]
    rcases Nat.mod_two_eq_zero_or_one r' with he' | ho'
    · simp [Q.kern_even L U r' _ he', hBg0]
    have hg : Q.goodPair i r r' := by
      by_contra hng; exact hnb (mem_filter.2 ⟨mem_product.2 ⟨hr, hr'⟩, ho, ho', hng⟩)
    exact Q.pair_good L U i r r' (hal r hr) (hal r' hr') ho ho' (fib_two_pow _ _ hr).1 hg K
      (fun c hc => (hcK r hr c hc).le)
  have hbad : ∀ p ∈ Bad, ‖∑ c ∈ Icc 1 K, Q.kern L U p.1 c * conj (Q.kern L U p.2 c)‖ ≤ Bb := by
    intro p _
    refine (norm_sum_le _ _).trans ?_
    calc ∑ c ∈ Icc 1 K, ‖Q.kern L U p.1 c * conj (Q.kern L U p.2 c)‖
        ≤ ∑ _c ∈ Icc 1 K, Q.M0 * Q.M0 := sum_le_sum fun c _ => by
          rw [norm_mul, Complex.norm_conj]
          exact mul_le_mul (Q.kern_norm _ _ _ _) (Q.kern_norm _ _ _ _) (norm_nonneg _) hM0
      _ = Bb := by rw [sum_const, Nat.card_Icc, nsmul_eq_mul]; simp [hBb]
  have hsub : Bad ⊆ fib ×ˢ fib := filter_subset _ _
  have hbe := bilinear_exceptional fib (Icc 1 K) (fun a => ((α a : ℝ) : ℂ)) (fun c => ((β c : ℝ) : ℂ))
    (Q.kern L U) Bad hsub Bg Bb hBg0 hBb0 hgood hbad
  -- the numerical bounds
  have hfibc : (fib.card : ℝ) ≤ 2 ^ i := by
    have := card_le_card (fib_sub (2 ^ Q.P.n) i)
    rw [Nat.card_Ico, show 2 * 2 ^ i - 2 ^ i = 2 ^ i by omega] at this
    exact_mod_cast this
  have hn0 : (0 : ℝ) ≤ Q.P.n := by positivity
  have hSA : ∑ a ∈ fib, ‖((α a : ℝ) : ℂ)‖ ≤ 2 ^ i * Q.P.n := by
    calc ∑ a ∈ fib, ‖((α a : ℝ) : ℂ)‖ ≤ ∑ _a ∈ fib, (Q.P.n : ℝ) :=
          sum_le_sum fun a _ => by rw [Complex.norm_real, Real.norm_eq_abs]; exact hα a
      _ = fib.card * Q.P.n := by rw [sum_const, nsmul_eq_mul]
      _ ≤ 2 ^ i * Q.P.n := mul_le_mul_of_nonneg_right hfibc hn0
  have hSA2 : ∑ a ∈ fib, ‖((α a : ℝ) : ℂ)‖ ^ 2 ≤ 2 ^ i * (Q.P.n : ℝ) ^ 2 := by
    calc ∑ a ∈ fib, ‖((α a : ℝ) : ℂ)‖ ^ 2 ≤ ∑ _a ∈ fib, (Q.P.n : ℝ) ^ 2 :=
          sum_le_sum fun a _ => by
            rw [Complex.norm_real, Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hα a) 2
      _ = fib.card * (Q.P.n : ℝ) ^ 2 := by rw [sum_const, nsmul_eq_mul]
      _ ≤ 2 ^ i * (Q.P.n : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hfibc (by positivity)
  have hSB := sum_sq_divisors_le K Q.P.n hKn β hβ
  set R : ℝ := Real.sqrt (4 ^ Q.P.b * 6 * Q.C1 / 2 ^ Q.P.W₀) with hR
  have hC1 := Q.C1_nonneg
  have hsBad : Real.sqrt Bad.card ≤ 2 ^ i * R := by
    have hc : (Bad.card : ℝ) ≤ 4 ^ Q.P.b * (6 * (2 ^ i) ^ 2 * Q.C1 / 2 ^ Q.P.W₀) := by
      refine le_trans ?_ (Q.bad_pairs i hA)
      refine Nat.cast_le.2 (card_le_card fun p hp => ?_)
      obtain ⟨hp1, _, _, hp4⟩ := mem_filter.1 hp
      obtain ⟨h1, h2⟩ := mem_product.1 hp1
      exact mem_filter.2 ⟨mem_product.2 ⟨fib_sub _ _ h1, fib_sub _ _ h2⟩, hp4⟩
    calc Real.sqrt Bad.card ≤ Real.sqrt (4 ^ Q.P.b * (6 * (2 ^ i) ^ 2 * Q.C1 / 2 ^ Q.P.W₀)) :=
          Real.sqrt_le_sqrt hc
      _ = 2 ^ i * R := by
          rw [hR, show (4 : ℝ) ^ Q.P.b * (6 * (2 ^ i) ^ 2 * Q.C1 / 2 ^ Q.P.W₀) =
            ((2 : ℝ) ^ i) ^ 2 * (4 ^ Q.P.b * 6 * Q.C1 / 2 ^ Q.P.W₀) by ring,
            Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have hR0 : 0 ≤ R := Real.sqrt_nonneg _
  set x : ℝ := 2 ^ i with hx
  set Kr : ℝ := (K : ℝ) with hKr
  have hxK : x * Kr = 2 ^ Q.P.n := by rw [hx, hKr]; exact_mod_cast hiK
  have hx0 : 0 < x := by positivity
  have hK0 : 0 ≤ Kr := by positivity
  have hdiv : (2 : ℝ) ^ Q.P.n / 2 ^ i = Kr := by rw [← hx, ← hxK]; field_simp
  have hloss := Q.loss i hsm
  push_cast at hloss
  set lam : ℝ := 2 ^ (Q.P.F + 1) * 2 ^ Q.P.n / 2 ^ Q.P.W₀ with hlam
  set H3 : ℝ := ((Q.P.n : ℝ) + 2) ^ 3 with hH3
  have hH0 : 0 ≤ H3 := by positivity
  have hxle : x ≤ 2 ^ Q.P.n := by rw [← hxK]; have : (1 : ℝ) ≤ Kr := by
                                    rw [hKr]; exact_mod_cast Nat.one_le_two_pow
                                  nlinarith
  have hxBg : x * Bg ≤ 2 * 2 ^ Q.P.n * (Q.M * Q.M * Q.Bp) + lam * (Q.M0 * Q.M0) := by
    rw [hBg, hdiv]
    have e1 : x * ((Kr + 1) * (Q.M * Q.M * Q.Bp) + 2 ^ (3 * Q.P.l) * (Q.Lp i : ℝ) * (Q.M0 * Q.M0)) =
        (x * Kr + x) * (Q.M * Q.M * Q.Bp) + (x * 2 ^ (3 * Q.P.l) * (Q.Lp i : ℝ)) * (Q.M0 * Q.M0) := by
      ring
    rw [e1, hxK]
    have h1 : (0 : ℝ) ≤ Q.M * Q.M * Q.Bp := by positivity
    have h2 := mul_le_mul_of_nonneg_right hloss (mul_nonneg hM0 hM0)
    nlinarith
  have hmain : ‖∑ a ∈ fib, ∑ c ∈ Icc 1 K, ((α a : ℝ) : ℂ) * ((β c : ℝ) : ℂ) * Q.kern L U a c‖ ^ 2 ≤
      H3 * (Q.P.n : ℝ) ^ 2 * (2 ^ Q.P.n) ^ 2 *
        (2 * (Q.M * Q.M * Q.Bp) + Q.Trest * (Q.M0 * Q.M0)) := by
    refine hbe.trans ?_
    have hSA0 : 0 ≤ ∑ a ∈ fib, ‖((α a : ℝ) : ℂ)‖ := sum_nonneg fun _ _ => norm_nonneg _
    have hSA20 : 0 ≤ ∑ a ∈ fib, ‖((α a : ℝ) : ℂ)‖ ^ 2 := sum_nonneg fun _ _ => by positivity
    have hSB0 : 0 ≤ ∑ c ∈ Icc 1 K, ‖((β c : ℝ) : ℂ)‖ ^ 2 := sum_nonneg fun _ _ => by positivity
    have step1 : (∑ c ∈ Icc 1 K, ‖((β c : ℝ) : ℂ)‖ ^ 2) *
        ((∑ a ∈ fib, ‖((α a : ℝ) : ℂ)‖) ^ 2 * Bg +
          Real.sqrt Bad.card * (∑ a ∈ fib, ‖((α a : ℝ) : ℂ)‖ ^ 2) * Bb) ≤
        (Kr * H3) * ((x * Q.P.n) ^ 2 * Bg + (x * R) * (x * (Q.P.n : ℝ) ^ 2) * Bb) := by
      apply mul_le_mul hSB _ (by positivity) (by positivity)
      apply add_le_add
      · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hSA0 hSA 2) hBg0
      · apply mul_le_mul_of_nonneg_right _ hBb0
        exact mul_le_mul hsBad hSA2 hSA20 (by positivity)
    have e3 : (Kr * H3) * ((x * Q.P.n) ^ 2 * Bg + (x * R) * (x * (Q.P.n : ℝ) ^ 2) * Bb) =
        H3 * (Q.P.n : ℝ) ^ 2 * ((x * Kr) * (x * Bg) + (x * Kr) ^ 2 * R * (Q.M0 * Q.M0)) := by
      rw [hBb]; ring
    refine step1.trans (e3.le.trans ?_)
    rw [hxK]
    have h1 := mul_le_mul_of_nonneg_left hxBg (by positivity : (0 : ℝ) ≤ 2 ^ Q.P.n)
    have hT : Q.Trest = 2 ^ (Q.P.F + 1) / 2 ^ Q.P.W₀ + R := rfl
    have hpos : 0 ≤ H3 * (Q.P.n : ℝ) ^ 2 := by positivity
    have : (2 : ℝ) ^ Q.P.n * (x * Bg) + (2 ^ Q.P.n) ^ 2 * R * (Q.M0 * Q.M0) ≤
        (2 ^ Q.P.n) ^ 2 * (2 * (Q.M * Q.M * Q.Bp) + Q.Trest * (Q.M0 * Q.M0)) := by
      rw [hT]
      have e2 : (2 : ℝ) ^ Q.P.n * (2 * 2 ^ Q.P.n * (Q.M * Q.M * Q.Bp) + lam * (Q.M0 * Q.M0)) =
          (2 ^ Q.P.n) ^ 2 * (2 * (Q.M * Q.M * Q.Bp) + 2 ^ (Q.P.F + 1) / 2 ^ Q.P.W₀ * (Q.M0 * Q.M0)) := by
        rw [hlam]; field_simp
      have e6 : ((2 : ℝ) ^ Q.P.n) ^ 2 * (2 * (Q.M * Q.M * Q.Bp) +
          (2 ^ (Q.P.F + 1) / 2 ^ Q.P.W₀ + R) * (Q.M0 * Q.M0)) =
          (2 ^ Q.P.n) ^ 2 * (2 * (Q.M * Q.M * Q.Bp) + 2 ^ (Q.P.F + 1) / 2 ^ Q.P.W₀ * (Q.M0 * Q.M0)) +
            (2 ^ Q.P.n) ^ 2 * R * (Q.M0 * Q.M0) := by ring
      rw [e6]; linarith
    calc H3 * (Q.P.n : ℝ) ^ 2 * (2 ^ Q.P.n * (x * Bg) + (2 ^ Q.P.n) ^ 2 * R * (Q.M0 * Q.M0))
        ≤ H3 * (Q.P.n : ℝ) ^ 2 * ((2 ^ Q.P.n) ^ 2 * (2 * (Q.M * Q.M * Q.Bp) +
            Q.Trest * (Q.M0 * Q.M0))) := mul_le_mul_of_nonneg_left this hpos
      _ = _ := by ring
  -- take square roots
  have hTr := Q.Trest_nonneg
  have hrhs0 : 0 ≤ ((Q.P.n : ℝ) + 2) ^ 3 * 2 ^ Q.P.n *
      (Q.M * Real.sqrt (2 * Q.Bp) + Q.M0 * Real.sqrt Q.Trest) := by positivity
  rw [← pow_le_pow_iff_left₀ (norm_nonneg _) hrhs0 two_ne_zero]
  refine hmain.trans ?_
  have hs1 : Real.sqrt (2 * Q.Bp) ^ 2 = 2 * Q.Bp := Real.sq_sqrt (by positivity)
  have hs2 : Real.sqrt Q.Trest ^ 2 = Q.Trest := Real.sq_sqrt hTr
  have hsq : 2 * (Q.M * Q.M * Q.Bp) + Q.Trest * (Q.M0 * Q.M0) ≤
      (Q.M * Real.sqrt (2 * Q.Bp) + Q.M0 * Real.sqrt Q.Trest) ^ 2 := by
    have : 0 ≤ Q.M * Real.sqrt (2 * Q.Bp) * (Q.M0 * Real.sqrt Q.Trest) := by positivity
    have e4 : (Q.M * Real.sqrt (2 * Q.Bp) + Q.M0 * Real.sqrt Q.Trest) ^ 2 =
        Q.M ^ 2 * Real.sqrt (2 * Q.Bp) ^ 2 + 2 * (Q.M * Real.sqrt (2 * Q.Bp) *
          (Q.M0 * Real.sqrt Q.Trest)) + Q.M0 ^ 2 * Real.sqrt Q.Trest ^ 2 := by ring
    rw [e4, hs1, hs2]
    have e5 : 2 * (Q.M * Q.M * Q.Bp) + Q.Trest * (Q.M0 * Q.M0) =
        Q.M ^ 2 * (2 * Q.Bp) + Q.M0 ^ 2 * Q.Trest := by ring
    rw [e5]; linarith
  have hnH : H3 * (Q.P.n : ℝ) ^ 2 ≤ (((Q.P.n : ℝ) + 2) ^ 3) ^ 2 := by
    have h1 : (Q.P.n : ℝ) ^ 2 ≤ ((Q.P.n : ℝ) + 2) ^ 3 := by
      have k1 : (Q.P.n : ℝ) ^ 2 ≤ ((Q.P.n : ℝ) + 2) ^ 2 := pow_le_pow_left₀ hn0 (by linarith) 2
      have k2 : ((Q.P.n : ℝ) + 2) ^ 2 ≤ ((Q.P.n : ℝ) + 2) ^ 3 :=
        pow_le_pow_right₀ (by linarith) (by norm_num)
      linarith
    calc H3 * (Q.P.n : ℝ) ^ 2 ≤ H3 * H3 := mul_le_mul_of_nonneg_left (by rw [hH3]; exact h1) hH0
      _ = _ := by rw [hH3]; ring
  calc H3 * (Q.P.n : ℝ) ^ 2 * (2 ^ Q.P.n) ^ 2 * (2 * (Q.M * Q.M * Q.Bp) + Q.Trest * (Q.M0 * Q.M0))
      ≤ (((Q.P.n : ℝ) + 2) ^ 3) ^ 2 * (2 ^ Q.P.n) ^ 2 *
          (Q.M * Real.sqrt (2 * Q.Bp) + Q.M0 * Real.sqrt Q.Trest) ^ 2 := by
        apply mul_le_mul (mul_le_mul_of_nonneg_right hnH (by positivity)) hsq (by positivity)
          (by positivity)
    _ = _ := by ring

/-- **Type II sum** over all rows. -/
theorem typeII_total (L U uE vE : ℕ) (α β : ℕ → ℝ) (hα : ∀ a, |α a| ≤ Q.P.n)
    (hα0 : ∀ a, a ≤ 2 ^ uE → α a = 0) (hβ : ∀ b, |β b| ≤ (b.divisors.card : ℝ))
    (hβ0 : ∀ b, b ≤ 2 ^ vE → β b = 0)
    (hu : (Q.P.E + 1) * Q.P.Wmax + Q.P.F ≤ uE) (hv : 3 * Q.P.l + Q.Lam0 + Q.P.W₀ + Q.P.l + 1 ≤ vE) :
    ‖∑ a ∈ Icc 1 (2 ^ Q.P.n), ((α a : ℝ) : ℂ) *
        ∑ b ∈ col Q.P.n L U a, ((β b : ℝ) : ℂ) * Q.E (a * b)‖ ≤
      ((Q.P.n : ℝ) + 1) * (((Q.P.n : ℝ) + 2) ^ 3 * 2 ^ Q.P.n *
        (Q.M * Real.sqrt (2 * Q.Bp) + Q.M0 * Real.sqrt Q.Trest)) := by
  rw [← sum_fiberwise_of_maps_to (s := Icc 1 (2 ^ Q.P.n)) (t := range (Q.P.n + 1))
    (g := fun a => Nat.log 2 a) (fun a ha => by
      rw [mem_range]
      have := Nat.log_mono_right (b := 2) (mem_Icc.1 ha).2
      rw [Nat.log_pow (by norm_num)] at this; omega)]
  refine (norm_sum_le _ _).trans ?_
  have hTr := Q.Trest_nonneg
  have hBp := Q.Bp_nonneg
  have hM := Q.hM
  have hM0 := Q.hM0
  have hRHS : 0 ≤ ((Q.P.n : ℝ) + 2) ^ 3 * 2 ^ Q.P.n *
      (Q.M * Real.sqrt (2 * Q.Bp) + Q.M0 * Real.sqrt Q.Trest) := by positivity
  suffices hblock : ∀ i ∈ range (Q.P.n + 1),
      ‖∑ a ∈ (Icc 1 (2 ^ Q.P.n)).filter (fun a => Nat.log 2 a = i), ((α a : ℝ) : ℂ) *
        ∑ b ∈ col Q.P.n L U a, ((β b : ℝ) : ℂ) * Q.E (a * b)‖ ≤
      ((Q.P.n : ℝ) + 2) ^ 3 * 2 ^ Q.P.n * (Q.M * Real.sqrt (2 * Q.Bp) + Q.M0 * Real.sqrt Q.Trest) by
    refine (sum_le_sum hblock).trans (le_of_eq ?_)
    rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
  intro i _
  by_cases h1 : i < uE
  · rw [sum_eq_zero fun a ha => by
      have := (fib_two_pow _ _ ha).2
      rw [hα0 a (by calc a ≤ 2 * 2 ^ i := this.le
        _ = 2 ^ (i + 1) := by ring
        _ ≤ 2 ^ uE := Nat.pow_le_pow_right (by norm_num) h1)]; simp]
    simpa using hRHS
  by_cases h2 : Q.P.n ≤ i + vE
  · rw [sum_eq_zero fun a ha => by
      rw [sum_eq_zero fun b hb => by
        have hai := (fib_two_pow _ _ ha).1
        obtain ⟨_, _, hab, _⟩ := col_mem _ _ _ _ hb
        rw [hβ0 b (by
          by_contra hcon; push Not at hcon
          have : 2 ^ i * 2 ^ vE < a * b := Nat.mul_lt_mul_of_le_of_lt hai hcon (lt_of_lt_of_le (Nat.two_pow_pos i) hai)
          have : 2 ^ Q.P.n ≤ 2 ^ i * 2 ^ vE := by
            rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) h2
          omega)]
        simp]
      simp]
    simpa using hRHS
  push Not at h1 h2
  have hA : 2 ^ ((Q.P.E + 1) * Q.P.Wmax + Q.P.F) ≤ 2 ^ i :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  exact Q.typeII_block L U i hA (by omega) (by omega) α β hα hβ

end ColSetting

end

end ColumnCS
