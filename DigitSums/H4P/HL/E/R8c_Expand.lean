import DigitSums.H4P.HL.E.R8c_Local
import DigitSums.H4P.HL.E.R8_Requested

/-!
# Seat r8c: the Euler-product expansion of the Goldston–Yıldırım sum

Paper: `h4v73.tex` l.325–329 ("We evaluate the main term on vertical Mellin lines").

With `L = log R`, `Y > R` and `P = ∏_{w<p<Y} p`, every `d ≤ R` with `λ(d) ≠ 0` divides `P`,
and every divisor `d > R` of `P` has `λ(d) = 0`; so the `d`-sums of `GYSum` may be taken over
the divisors of `P`. For those, `λ(d) = ∫ θ(ξ) ∏_{p ∣ d} (-p^{-a(ξ)/L}) dξ` (`gw_eq_integral`),
and the sum over `(d, d')` factors over the primes `w < p < Y` (`sum_SS_eq_prod`). Result
(`gySum_eq_integral`):

  `GYSum = ∫_{x : ι → ℝ×ℝ} N^k ∏_a θ(ξ_a) θ(ξ'_a) · ∏_{w<p<Y} E_p(z, z') dx`.

PROVED; no Input.
-/

open Real Complex MeasureTheory Set Filter Topology Finset
open H4P.HL.E.R8

namespace H4P.HL.E.R8c

/-! ## Number theory of `P = ∏_{w<p<Y} p` -/

/-- `P = ∏_{w<p<Y} p`. -/
def PP (w Y : ℕ) : ℕ := ∏ p ∈ PS w Y, p

theorem PS_prime {w Y p : ℕ} (hp : p ∈ PS w Y) : p.Prime := (mem_PS.mp hp).2.1

theorem PP_ne_zero (w Y : ℕ) : PP w Y ≠ 0 :=
  prod_ne_zero_iff.mpr fun _ hp => (PS_prime hp).ne_zero

theorem prime_dvd_prod_iff {Q : Finset ℕ} (hQ : ∀ q ∈ Q, q.Prime) {p : ℕ} (hp : p.Prime) :
    p ∣ ∏ q ∈ Q, q ↔ p ∈ Q := by
  constructor
  · intro h
    obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hp.prime id).mp h
    rwa [(Nat.prime_dvd_prime_iff_eq hp (hQ q hq)).mp hpq]
  · intro h; exact dvd_prod_of_mem _ h

theorem prime_dvd_PP_iff {w Y p : ℕ} (hp : p.Prime) : p ∣ PP w Y ↔ p ∈ PS w Y :=
  prime_dvd_prod_iff (fun _ hq => PS_prime hq) hp

theorem PP_squarefree (w Y : ℕ) : Squarefree (PP w Y) := by
  unfold PP
  refine Finset.squarefree_prod_of_pairwise_isCoprime (fun p hp q hq hpq => ?_)
    fun _ hp => (PS_prime hp).prime.squarefree
  exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (PS_prime hp) (PS_prime hq)).mpr hpq)

theorem dvd_PP_eq {w Y d : ℕ} (hd : d ∣ PP w Y) :
    d = ∏ p ∈ (PS w Y).filter (· ∣ d), p := by
  have hsq : Squarefree d := (PP_squarefree w Y).squarefree_of_dvd hd
  have hd0 : d ≠ 0 := fun h => PP_ne_zero w Y (zero_dvd_iff.mp (h ▸ hd))
  conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hsq]
  congr 1
  ext p
  simp only [Nat.mem_primeFactors, mem_filter]
  constructor
  · rintro ⟨hp, hpd, -⟩; exact ⟨(prime_dvd_PP_iff hp).mp (hpd.trans hd), hpd⟩
  · rintro ⟨hp, hpd⟩; exact ⟨PS_prime hp, hpd, hd0⟩

theorem prod_dvd_PP {w Y : ℕ} {Q : Finset ℕ} (hQ : Q ⊆ PS w Y) : ∏ q ∈ Q, q ∣ PP w Y :=
  prod_dvd_prod_of_subset _ _ _ hQ

theorem dvd_prod_sub_iff {w Y : ℕ} {Q : Finset ℕ} (hQ : Q ⊆ PS w Y) {p : ℕ} (hp : p ∈ PS w Y) :
    p ∣ ∏ q ∈ Q, q ↔ p ∈ Q :=
  prime_dvd_prod_iff (fun _ hq => PS_prime (hQ hq)) (PS_prime hp)

/-! ## The weights `λ(d)` -/

theorem coprime_of_dvd_PP {w Y d : ℕ} (hd : d ∣ PP w Y) : Nat.Coprime d (primorial w) := by
  refine Nat.coprime_of_dvd fun k hk hkd hkW => ?_
  have h1 := (mem_PS.mp ((prime_dvd_PP_iff hk).mp (hkd.trans hd))).2.2
  have h2 := hk.dvd_primorial_iff.mp hkW
  omega

theorem dvd_PP_of_gw {χ : ℝ → ℝ} {R : ℝ} {w Y n : ℕ} (hRY : R < Y) (hn : n ∈ Finset.Icc 1 ⌊R⌋₊)
    (hg : gyWeight χ R (primorial w) n ≠ 0) : n ∣ PP w Y := by
  unfold gyWeight at hg
  by_cases hc : Nat.Coprime n (primorial w)
  swap
  · simp [hc] at hg
  rw [if_pos hc] at hg
  have hmu : ArithmeticFunction.moebius n ≠ 0 := by
    intro h; apply hg; simp [h]
  have hsq := ArithmeticFunction.moebius_ne_zero_iff_squarefree.mp hmu
  rw [← Nat.prod_primeFactors_of_squarefree hsq]
  refine prod_dvd_PP fun p hp => ?_
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hpn := Nat.dvd_of_mem_primeFactors hp
  have hn1 := (Finset.mem_Icc.mp hn)
  have hpY : p < Y := by
    have h1 : p ≤ n := Nat.le_of_dvd (by omega) hpn
    have h2 : (n : ℝ) ≤ R := by
      have := Nat.floor_le (show 0 ≤ R by
        by_contra h; push Not at h
        have : ⌊R⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith)
        omega)
      exact le_trans (by exact_mod_cast hn1.2) this
    have : (p : ℝ) < Y := by
      have : (p : ℝ) ≤ n := by exact_mod_cast h1
      linarith
    exact_mod_cast this
  have hwp : w < p := by
    by_contra h; push Not at h
    have hpW : p ∣ primorial w := hpp.dvd_primorial_iff.mpr h
    have h3 : p ∣ Nat.gcd n (primorial w) := Nat.dvd_gcd hpn hpW
    rw [hc.gcd_eq_one] at h3
    exact hpp.one_lt.ne' (Nat.dvd_one.mp h3)
  exact mem_PS.mpr ⟨hpY, hpp, hwp⟩

theorem gw_eq_zero_of_gt {χ : ℝ → ℝ} (hχ : ChiHyp χ) {R : ℝ} (hR : 1 < R) {w n : ℕ}
    (hn : R < n) : gyWeight χ R (primorial w) n = 0 := by
  unfold gyWeight
  split_ifs
  · have hL : 0 < Real.log R := Real.log_pos hR
    have hlt : Real.log R < Real.log n := Real.log_lt_log (by linarith) hn
    have : χ (Real.log n / Real.log R) = 0 := by
      apply hχ.supp
      rw [abs_of_pos (div_pos (by linarith) hL), one_lt_div hL]; exact hlt
    rw [this, mul_zero]
  · rfl

/-! ## `λ(d)` as an integral -/

/-- `∏_{w<p<Y} (-p^{-a(ξ)/L})^{[p ∣ d]}`. -/
noncomputable def ef (w Y : ℕ) (L : ℝ) (d : ℕ) (ξ : ℝ) : ℂ :=
  ∏ p ∈ PS w Y, bf (decide (p ∣ d)) (-(p : ℂ) ^ (-zz L ξ))

theorem ef_eq (w Y : ℕ) (L : ℝ) (d : ℕ) (ξ : ℝ) :
    ef w Y L d ξ = ∏ p ∈ (PS w Y).filter (· ∣ d), (-(p : ℂ) ^ (-zz L ξ)) := by
  unfold ef
  rw [prod_filter]
  refine prod_congr rfl fun p _ => ?_
  by_cases h : p ∣ d <;> simp [bf, h]

theorem cpow_zz_eq {p : ℕ} (hp : p.Prime) (L ξ : ℝ) :
    (p : ℂ) ^ (-zz L ξ) = cexp (-((Real.log p / L : ℝ) : ℂ) * aa ξ) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hp.ne_zero), ← Complex.natCast_log]
  congr 1
  unfold zz
  push_cast
  ring

theorem continuous_ef (w Y : ℕ) (L : ℝ) (d : ℕ) : Continuous (ef w Y L d) := by
  unfold ef
  refine continuous_multiset_prod _ fun p hp => ?_
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (PS_prime hp).ne_zero
  cases h : decide (p ∣ d)
  · simp only [bf]; exact continuous_const
  · simp only [bf, ite_true]
    exact ((continuous_zz L).neg.const_cpow (Or.inl hp0)).neg

theorem norm_ef_le (w Y : ℕ) {L : ℝ} (hL : 0 < L) (d : ℕ) (ξ : ℝ) : ‖ef w Y L d ξ‖ ≤ 1 := by
  unfold ef
  rw [norm_prod]
  refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun p hp => norm_bf_le ?_
  rw [norm_neg]; exact norm_ppow_le_one (PS_prime hp) (zz_re_nonneg hL ξ)

theorem theta_ef_integrable {χ : ℝ → ℝ} (hχ : ChiHyp χ) (w Y : ℕ) {L : ℝ} (hL : 0 < L)
    (d : ℕ) : Integrable fun ξ => theta χ ξ * ef w Y L d ξ :=
  theta_mul_integrable hχ (continuous_ef w Y L d) (norm_ef_le w Y hL d)

theorem gw_eq_integral {χ : ℝ → ℝ} (hχ : ChiHyp χ) {R : ℝ} {w Y d : ℕ}
    (hd : d ∣ PP w Y) :
    ((gyWeight χ R (primorial w) d : ℝ) : ℂ) =
      ∫ ξ, theta χ ξ * ef w Y (Real.log R) d ξ := by
  set L := Real.log R
  set Q := (PS w Y).filter (· ∣ d) with hQ
  have hQp : ∀ p ∈ Q, p.Prime := fun p hp => PS_prime (mem_filter.mp hp).1
  have hdQ : d = ∏ p ∈ Q, p := dvd_PP_eq hd
  have hgw : gyWeight χ R (primorial w) d =
      (ArithmeticFunction.moebius d : ℝ) * χ (Real.log d / L) := by
    unfold gyWeight; rw [if_pos (coprime_of_dvd_PP hd)]
  have hmu : (ArithmeticFunction.moebius d : ℂ) = ∏ p ∈ Q, (-1 : ℂ) := by
    rw [hdQ, ArithmeticFunction.IsMultiplicative.map_prod_of_prime
      ArithmeticFunction.isMultiplicative_moebius Q hQp]
    push_cast
    exact prod_congr rfl fun p hp => by
      rw [ArithmeticFunction.moebius_apply_prime (hQp p hp)]; norm_num
  have hlog : Real.log d = ∑ p ∈ Q, Real.log p := by
    rw [hdQ]; push_cast
    exact Real.log_prod fun p hp => by exact_mod_cast (hQp p hp).ne_zero
  have hexp : ∀ ξ, cexp (-((Real.log d / L : ℝ) : ℂ) * aa ξ) =
      ∏ p ∈ Q, (p : ℂ) ^ (-zz L ξ) := fun ξ => by
    rw [hlog, Finset.sum_div, Complex.ofReal_sum, ← Finset.sum_neg_distrib, Finset.sum_mul,
      Complex.exp_sum]
    exact prod_congr rfl fun p hp => (cpow_zz_eq (hQp p hp) L ξ).symm
  have hef : ∀ ξ, ef w Y L d ξ = (∏ p ∈ Q, (-1 : ℂ)) * ∏ p ∈ Q, (p : ℂ) ^ (-zz L ξ) :=
    fun ξ => by
      rw [ef_eq, ← prod_mul_distrib]
      exact prod_congr rfl fun p _ => by ring
  rw [hgw]
  push_cast
  rw [hmu, chi_eq_integral hχ]
  simp only [hef, hexp]
  rw [← integral_const_mul]
  congr 1; ext ξ; ring

/-! ## Factorisation over the primes `w < p < Y` -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `(d_a)_a` with every `d_a ∣ P`. -/
def SS (ι : Type*) [Fintype ι] [DecidableEq ι] (w Y : ℕ) : Finset (ι → ℕ) :=
  Fintype.piFinset fun _ : ι => (PP w Y).divisors

/-- `U_p(d) = {a : p ∣ d_a}`. -/
def Uset (p : ℕ) (dd : ι → ℕ) : Finset ι := univ.filter fun a => p ∣ dd a

theorem mem_SS {w Y : ℕ} {dd : ι → ℕ} : dd ∈ SS ι w Y ↔ ∀ a, dd a ∣ PP w Y := by
  simp [SS, Fintype.mem_piFinset, Nat.mem_divisors, PP_ne_zero]

/-- The sum over `(d, d')` factors over the primes. -/
theorem sum_SS_eq_prod (w Y : ℕ) (g : ℕ → Finset ι → Finset ι → ℂ) :
    ∑ dd ∈ SS ι w Y, ∑ dd' ∈ SS ι w Y, ∏ p ∈ PS w Y, g p (Uset p dd) (Uset p dd') =
      ∏ p ∈ PS w Y, ∑ U ∈ (univ : Finset ι).powerset, ∑ U' ∈ (univ : Finset ι).powerset,
        g p U U' := by
  set T := (univ : Finset ι).powerset ×ˢ (univ : Finset ι).powerset with hT
  have hR : ∏ p ∈ PS w Y, ∑ U ∈ (univ : Finset ι).powerset, ∑ U' ∈ (univ : Finset ι).powerset,
      g p U U' = ∏ p : PS w Y, ∑ UU ∈ T, g p UU.1 UU.2 := by
    rw [← Finset.prod_coe_sort]
    refine prod_congr rfl fun p _ => ?_
    rw [hT, sum_product]
  rw [hR, prod_univ_sum, ← sum_product']
  let ext : (PS w Y → Finset ι × Finset ι) → ℕ → Finset ι × Finset ι :=
    fun f p => if h : p ∈ PS w Y then f ⟨p, h⟩ else (∅, ∅)
  refine sum_nbij' (fun q => fun p => (Uset p.1 q.1, Uset p.1 q.2))
    (fun f => (fun a => ∏ p ∈ (PS w Y).filter (fun p => a ∈ (ext f p).1), p,
      fun a => ∏ p ∈ (PS w Y).filter (fun p => a ∈ (ext f p).2), p)) ?_ ?_ ?_ ?_ ?_
  · intro q _
    simp only [Fintype.mem_piFinset, hT, Finset.mem_product, Finset.mem_powerset,
      Finset.subset_univ, and_self, implies_true]
  · intro f _
    simp only [Finset.mem_product, mem_SS]
    exact ⟨fun a => prod_dvd_PP (filter_subset _ _), fun a => prod_dvd_PP (filter_subset _ _)⟩
  · intro q hq
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hq
    rw [mem_SS] at h1 h2
    ext a
    · show ∏ p ∈ (PS w Y).filter _, p = q.1 a
      conv_rhs => rw [dvd_PP_eq (h1 a)]
      congr 1
      refine filter_congr fun p hp => ?_
      simp [ext, hp, Uset]
    · show ∏ p ∈ (PS w Y).filter _, p = q.2 a
      conv_rhs => rw [dvd_PP_eq (h2 a)]
      congr 1
      refine filter_congr fun p hp => ?_
      simp [ext, hp, Uset]
  · intro f _
    funext p
    have hp := p.2
    ext a
    · simp only [Uset, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [dvd_prod_sub_iff (filter_subset _ _) hp, Finset.mem_filter]
      simp [ext, hp]
    · simp only [Uset, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [dvd_prod_sub_iff (filter_subset _ _) hp, Finset.mem_filter]
      simp [ext, hp]
  · intro q _
    rw [← Finset.prod_coe_sort]

/-! ## The expansion -/

/-- The `(d, d')`-integrand on one coordinate. -/
noncomputable def Fy (χ : ℝ → ℝ) (w Y : ℕ) (L : ℝ) (d d' : ℕ) (y : ℝ × ℝ) : ℂ :=
  theta χ y.1 * ef w Y L d y.1 * (theta χ y.2 * ef w Y L d' y.2)

theorem Fy_integrable {χ : ℝ → ℝ} (hχ : ChiHyp χ) (w Y : ℕ) {L : ℝ} (hL : 0 < L) (d d' : ℕ) :
    Integrable (Fy χ w Y L d d') := by
  have h := Integrable.mul_prod (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    (theta_ef_integrable hχ w Y hL d) (theta_ef_integrable hχ w Y hL d')
  rw [← Measure.volume_eq_prod] at h
  exact h

theorem integral_Fy (χ : ℝ → ℝ) (w Y : ℕ) (L : ℝ) (d d' : ℕ) :
    ∫ y, Fy χ w Y L d d' y =
      (∫ ξ, theta χ ξ * ef w Y L d ξ) * ∫ ξ, theta χ ξ * ef w Y L d' ξ := by
  unfold Fy
  rw [Measure.volume_eq_prod]
  exact integral_prod_mul (fun ξ => theta χ ξ * ef w Y L d ξ)
    (fun ξ => theta χ ξ * ef w Y L d' ξ)

theorem prodFy_integrable {χ : ℝ → ℝ} (hχ : ChiHyp χ) (w Y : ℕ) {L : ℝ} (hL : 0 < L)
    (dd dd' : ι → ℕ) :
    Integrable fun x : ι → ℝ × ℝ => ∏ a, Fy χ w Y L (dd a) (dd' a) (x a) := by
  rw [volume_pi]
  exact Integrable.fintype_prod fun a => Fy_integrable hχ w Y hL (dd a) (dd' a)

theorem prod_gw_eq {χ : ℝ → ℝ} (hχ : ChiHyp χ) (R : ℝ) {w Y : ℕ} {dd dd' : ι → ℕ}
    (h1 : ∀ a, dd a ∣ PP w Y) (h2 : ∀ a, dd' a ∣ PP w Y) :
    ((∏ a, gyWeight χ R (primorial w) (dd a) * gyWeight χ R (primorial w) (dd' a) : ℝ) : ℂ) =
      ∫ x : ι → ℝ × ℝ, ∏ a, Fy χ w Y (Real.log R) (dd a) (dd' a) (x a) := by
  rw [volume_pi, integral_fintype_prod_eq_prod (fun a => Fy χ w Y (Real.log R) (dd a) (dd' a))]
  push_cast
  refine prod_congr rfl fun a _ => ?_
  rw [integral_Fy, gw_eq_integral hχ (h1 a), gw_eq_integral hχ (h2 a)]

theorem Omega_eq {w Y : ℕ} (ω : ℕ → Finset ι → ℝ) {dd dd' : ι → ℕ}
    (h1 : ∀ a, dd a ∣ PP w Y) (h2 : ∀ a, dd' a ∣ PP w Y) :
    ∏ p ∈ (∏ a, dd a * dd' a).primeFactors, ω p (univ.filter fun a => p ∣ dd a * dd' a) =
      ∏ p ∈ PS w Y, ωe ω p (Uset p dd ∪ Uset p dd') := by
  have hU : ∀ p, p.Prime → univ.filter (fun a => p ∣ dd a * dd' a) = Uset p dd ∪ Uset p dd' :=
    fun p hp => by ext a; simp [Uset, Nat.Prime.dvd_mul hp]
  have hne : ∀ a, dd a ≠ 0 ∧ dd' a ≠ 0 := fun a =>
    ⟨fun h => PP_ne_zero w Y (zero_dvd_iff.mp (h ▸ h1 a)),
      fun h => PP_ne_zero w Y (zero_dvd_iff.mp (h ▸ h2 a))⟩
  have hM0 : ∏ a, dd a * dd' a ≠ 0 :=
    prod_ne_zero_iff.mpr fun a _ => mul_ne_zero (hne a).1 (hne a).2
  have hmemM : ∀ p, p.Prime → (p ∣ ∏ a, dd a * dd' a ↔ ∃ a, p ∣ dd a * dd' a) := fun p hp => by
    rw [Prime.dvd_finsetProd_iff hp.prime]; simp
  have hsub : (∏ a, dd a * dd' a).primeFactors ⊆ PS w Y := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    obtain ⟨a, ha⟩ := (hmemM p hpp).mp (Nat.dvd_of_mem_primeFactors hp)
    rcases (Nat.Prime.dvd_mul hpp).mp ha with h | h
    · exact (prime_dvd_PP_iff hpp).mp (h.trans (h1 a))
    · exact (prime_dvd_PP_iff hpp).mp (h.trans (h2 a))
  rw [← prod_subset hsub (f := fun p => ωe ω p (Uset p dd ∪ Uset p dd'))]
  · refine prod_congr rfl fun p hp => ?_
    have hpp := Nat.prime_of_mem_primeFactors hp
    obtain ⟨a, ha⟩ := (hmemM p hpp).mp (Nat.dvd_of_mem_primeFactors hp)
    have hne' : Uset p dd ∪ Uset p dd' ≠ ∅ := by
      rw [← hU p hpp]
      exact Finset.ne_empty_of_mem (a := a) (by simp [ha])
    simp only [ωe, hne', ↓reduceIte, hU p hpp]
  · intro p hp hpn
    have hpp := PS_prime hp
    have he : Uset p dd ∪ Uset p dd' = ∅ := by
      rw [← hU p hpp]
      refine Finset.filter_eq_empty_iff.mpr fun a _ ha => hpn ?_
      exact Nat.mem_primeFactors.mpr ⟨hpp, (hmemM p hpp).mpr ⟨a, ha⟩, hM0⟩
    simp [ωe, he]

theorem prod_ef_eq (w Y : ℕ) (L : ℝ) (x : ι → ℝ × ℝ) (dd dd' : ι → ℕ) :
    ∏ a, (ef w Y L (dd a) (x a).1 * ef w Y L (dd' a) (x a).2) =
      ∏ p ∈ PS w Y, mono p (zv L x) (zv' L x) (Uset p dd) (Uset p dd') := by
  unfold ef mono
  simp only [← prod_mul_distrib]
  rw [Finset.prod_comm]
  refine prod_congr rfl fun p _ => prod_congr rfl fun a _ => ?_
  simp [Uset, zv, zv']

/-- `N = (φ(W)/W) log R`, as in `GYSum`. -/
noncomputable def Nc (w : ℕ) (R : ℝ) : ℝ :=
  (Nat.totient (primorial w) : ℝ) / primorial w * Real.log R

theorem sum_support {f : (ι → ℕ) → (ι → ℕ) → ℝ} (A S : Finset (ι → ℕ))
    (hz : ∀ dd dd', (dd ∉ S ∧ dd ∈ A) ∨ (dd ∈ S ∧ dd ∉ A) ∨ (dd' ∉ S ∧ dd' ∈ A) ∨
      (dd' ∈ S ∧ dd' ∉ A) → f dd dd' = 0) :
    ∑ dd ∈ A, ∑ dd' ∈ A, f dd dd' = ∑ dd ∈ S, ∑ dd' ∈ S, f dd dd' := by
  have key : ∀ B : Finset (ι → ℕ), (B = A ∨ B = S) →
      ∑ dd ∈ B, ∑ dd' ∈ B, f dd dd' = ∑ dd ∈ A ∩ S, ∑ dd' ∈ A ∩ S, f dd dd' := by
    intro B hB
    have hsub : A ∩ S ⊆ B := by
      rcases hB with rfl | rfl
      · exact inter_subset_left
      · exact inter_subset_right
    have hzero : ∀ dd ∈ B, dd ∉ A ∩ S → ∀ dd', f dd dd' = 0 ∧ f dd' dd = 0 := by
      intro dd hdB hdn dd'
      rw [Finset.mem_inter, not_and_or] at hdn
      rcases hB with rfl | rfl
      · rcases hdn with h | h
        · exact absurd hdB h
        · exact ⟨hz _ _ (Or.inl ⟨h, hdB⟩), hz _ _ (Or.inr (Or.inr (Or.inl ⟨h, hdB⟩)))⟩
      · rcases hdn with h | h
        · exact ⟨hz _ _ (Or.inr (Or.inl ⟨hdB, h⟩)),
            hz _ _ (Or.inr (Or.inr (Or.inr ⟨hdB, h⟩)))⟩
        · exact absurd hdB h
    symm
    rw [← sum_subset hsub fun dd hdB hdn => sum_eq_zero fun dd' _ => (hzero dd hdB hdn dd').1]
    refine sum_congr rfl fun dd _ => ?_
    exact sum_subset hsub fun dd' hdB hdn => (hzero dd' hdB hdn dd).2
  rw [key A (Or.inl rfl), key S (Or.inr rfl)]

/-- **The Euler-product expansion of `GYSum`.** PROVED. -/
theorem gySum_eq_integral {χ : ℝ → ℝ} (hχ : ChiHyp χ) {R : ℝ} (hR : 1 < R) {w Y : ℕ}
    (hRY : R < Y) (ω : ℕ → Finset ι → ℝ) :
    ((GYSum χ R w ω : ℝ) : ℂ) = ∫ x : ι → ℝ × ℝ, (Nc w R : ℂ) ^ Fintype.card ι *
      ((∏ a, theta χ (x a).1 * theta χ (x a).2) *
        ∏ p ∈ PS w Y, Ep ω p (zv (Real.log R) x) (zv' (Real.log R) x)) := by
  set L := Real.log R with hLdef
  have hL : 0 < L := Real.log_pos hR
  have hR0 : 0 ≤ R := by linarith
  set gw := fun n => gyWeight χ R (primorial w) n
  set term : (ι → ℕ) → (ι → ℕ) → ℝ := fun dd dd' =>
    (∏ a, gw (dd a) * gw (dd' a)) *
      ∏ p ∈ (∏ a, dd a * dd' a).primeFactors, ω p (univ.filter fun a => p ∣ dd a * dd' a)
    with htermdef
  -- support change
  have hzero_of : ∀ dd dd' : ι → ℕ, (∃ a, gw (dd a) = 0) ∨ (∃ a, gw (dd' a) = 0) →
      term dd dd' = 0 := by
    intro dd dd' h
    simp only [htermdef]
    rcases h with ⟨a, ha⟩ | ⟨a, ha⟩
    · rw [prod_eq_zero (mem_univ a) (by rw [ha, zero_mul]), zero_mul]
    · rw [prod_eq_zero (mem_univ a) (by rw [ha, mul_zero]), zero_mul]
  have hAS : ∀ dd, dd ∉ SS ι w Y → dd ∈ Fintype.piFinset (fun _ : ι => Finset.Icc 1 ⌊R⌋₊) →
      ∃ a, gw (dd a) = 0 := by
    intro dd hS hA
    rw [mem_SS] at hS; push Not at hS
    obtain ⟨a, ha⟩ := hS
    refine ⟨a, ?_⟩
    by_contra hg
    exact ha (dvd_PP_of_gw hRY (Fintype.mem_piFinset.mp hA a) hg)
  have hSA : ∀ dd, dd ∈ SS ι w Y → dd ∉ Fintype.piFinset (fun _ : ι => Finset.Icc 1 ⌊R⌋₊) →
      ∃ a, gw (dd a) = 0 := by
    intro dd hS hA
    rw [Fintype.mem_piFinset] at hA; push Not at hA
    obtain ⟨a, ha⟩ := hA
    refine ⟨a, gw_eq_zero_of_gt hχ hR ?_⟩
    have hd := (mem_SS.mp hS) a
    have h1 : 1 ≤ dd a := Nat.pos_of_ne_zero fun h =>
      PP_ne_zero w Y (zero_dvd_iff.mp (h ▸ hd))
    have h2 : ⌊R⌋₊ < dd a := by
      by_contra h; push Not at h; exact ha (Finset.mem_Icc.mpr ⟨h1, h⟩)
    exact (Nat.floor_lt hR0).mp h2
  have hsupp : ∑ dd ∈ Fintype.piFinset (fun _ : ι => Finset.Icc 1 ⌊R⌋₊),
      ∑ dd' ∈ Fintype.piFinset (fun _ : ι => Finset.Icc 1 ⌊R⌋₊), term dd dd' =
      ∑ dd ∈ SS ι w Y, ∑ dd' ∈ SS ι w Y, term dd dd' := by
    refine sum_support _ _ fun dd dd' h => hzero_of dd dd' ?_
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl (hAS dd h1 h2)
    · exact Or.inl (hSA dd h1 h2)
    · exact Or.inr (hAS dd' h1 h2)
    · exact Or.inr (hSA dd' h1 h2)
  -- the integrand of one term
  set Iterm : (ι → ℕ) → (ι → ℕ) → (ι → ℝ × ℝ) → ℂ := fun dd dd' x =>
    ((∏ p ∈ PS w Y, ωe ω p (Uset p dd ∪ Uset p dd') : ℝ) : ℂ) *
      ∏ a, Fy χ w Y L (dd a) (dd' a) (x a) with hIdef
  have hIint : ∀ dd dd', Integrable (Iterm dd dd') := fun dd dd' =>
    (prodFy_integrable hχ w Y hL dd dd').const_mul _
  have hterm : ∀ dd ∈ SS ι w Y, ∀ dd' ∈ SS ι w Y,
      ((term dd dd' : ℝ) : ℂ) = ∫ x, Iterm dd dd' x := by
    intro dd hdd dd' hdd'
    have h1 := mem_SS.mp hdd
    have h2 := mem_SS.mp hdd'
    simp only [htermdef, hIdef]
    rw [Complex.ofReal_mul, prod_gw_eq hχ R h1 h2, Omega_eq ω h1 h2, integral_const_mul,
      mul_comm]
  have hpt : ∀ x : ι → ℝ × ℝ, ∑ dd ∈ SS ι w Y, ∑ dd' ∈ SS ι w Y, Iterm dd dd' x =
      (∏ a, theta χ (x a).1 * theta χ (x a).2) *
        ∏ p ∈ PS w Y, Ep ω p (zv L x) (zv' L x) := by
    intro x
    have e : ∀ dd dd', Iterm dd dd' x = (∏ a, theta χ (x a).1 * theta χ (x a).2) *
        ∏ p ∈ PS w Y, ((ωe ω p (Uset p dd ∪ Uset p dd') : ℝ) : ℂ) *
          mono p (zv L x) (zv' L x) (Uset p dd) (Uset p dd') := fun dd dd' => by
      simp only [hIdef]
      have hF : ∏ a, Fy χ w Y L (dd a) (dd' a) (x a) =
          (∏ a, theta χ (x a).1 * theta χ (x a).2) *
            ∏ a, (ef w Y L (dd a) (x a).1 * ef w Y L (dd' a) (x a).2) := by
        rw [← prod_mul_distrib]
        refine prod_congr rfl fun a _ => ?_
        unfold Fy; ring
      rw [hF, prod_ef_eq, prod_mul_distrib (s := PS w Y)]
      push_cast
      ring
    simp only [e, ← mul_sum]
    rw [sum_SS_eq_prod w Y (fun p U U' => ((ωe ω p (U ∪ U') : ℝ) : ℂ) *
      mono p (zv L x) (zv' L x) U U')]
    rfl
  unfold GYSum
  rw [hsupp, show (Nat.totient (primorial w) : ℝ) / primorial w * Real.log R = Nc w R from rfl]
  push_cast
  calc (Nc w R : ℂ) ^ Fintype.card ι * ∑ dd ∈ SS ι w Y, ∑ dd' ∈ SS ι w Y, ((term dd dd' : ℝ) : ℂ)
      = (Nc w R : ℂ) ^ Fintype.card ι * ∑ dd ∈ SS ι w Y, ∑ dd' ∈ SS ι w Y,
          ∫ x, Iterm dd dd' x := by
        congr 1
        exact sum_congr rfl fun dd hdd => sum_congr rfl fun dd' hdd' => hterm dd hdd dd' hdd'
    _ = (Nc w R : ℂ) ^ Fintype.card ι * ∫ x, ∑ dd ∈ SS ι w Y, ∑ dd' ∈ SS ι w Y,
          Iterm dd dd' x := by
        congr 1
        rw [integral_finsetSum _ fun dd _ => integrable_finsetSum _ fun dd' _ => hIint dd dd']
        refine sum_congr rfl fun dd _ => ?_
        rw [integral_finsetSum _ fun dd' _ => hIint dd dd']
    _ = _ := by
        rw [← integral_const_mul]
        congr 1; ext x; rw [hpt x]

end H4P.HL.E.R8c
