import Mathlib
import DigitSums.H1.Defs
import DigitSums.H1.MuLambdaDefs
import DigitSums.H1.TypeIIAssembly
import DigitSums.H1.WeightedALS
import DigitSums.H1.PerronKernel

open Finset
open scoped BigOperators
noncomputable section
namespace DigitSums.H1

/-!
Route used here (simpler than the source's bilinear route, and correct): the set `A1`
(`Y0`-smooth part `> Pmax ≥ x^{2η}`, `Y0 = (log x)^100`) is very sparse. Rankin's trick with
`σ = 1/log Y0` and the Euler product over `Y0`-smooth numbers give
`#(A1 ∩ [1, 2x]) ≤ 2x · Pmax^{-σ} · exp(12(1 + log Y0))`, which is `≪_η x (log x)^{-9}`.
The weighted additive large sieve `w_als` then bounds the whole dyadic sum by
`≪ (log x)^{1/2} · x^{1/2} · ‖g‖₂ ≪_η x (log x)^{-4}`.
-/

namespace PieceA1Aux

lemma smoothPart_pos (Y : ℝ) (n : ℕ) : 0 < smoothPart Y n := by
  unfold smoothPart
  apply Finset.prod_pos
  intro p hp
  have : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hp).1
  exact pow_pos this.pos _

lemma smoothPart_dvd (Y : ℝ) (n : ℕ) (hn : n ≠ 0) : smoothPart Y n ∣ n := by
  unfold smoothPart
  have h := Nat.prod_factorization_pow_eq_self hn
  rw [Finsupp.prod, Nat.support_factorization,
    ← Finset.prod_filter_mul_prod_filter_not n.primeFactors (fun p : ℕ => (p : ℝ) < Y)] at h
  exact Dvd.intro _ h

lemma smoothPart_mem (Y : ℝ) (n : ℕ) : smoothPart Y n ∈ (⌈Y⌉₊).smoothNumbers := by
  rw [Nat.mem_smoothNumbers']
  intro q hq hdvd
  unfold smoothPart at hdvd
  obtain ⟨p, hp, hqp⟩ := (Prime.dvd_finsetProd_iff (Nat.Prime.prime hq) _).1 hdvd
  have hpS := Finset.mem_filter.1 hp
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hpS.1
  have : q = p := (Nat.prime_dvd_prime_iff_eq hq hpp).1 (hq.dvd_of_dvd_pow hqp)
  subst this
  exact Nat.lt_ceil.2 hpS.2

/-- `n ↦ n^{σ-1}` as a monoid hom. -/
def fpow (σ : ℝ) : ℕ →* ℝ where
  toFun n := (n : ℝ) ^ (σ - 1)
  map_one' := by simp
  map_mul' a b := by
    push_cast
    exact Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)

lemma fpow_apply (σ : ℝ) (n : ℕ) : fpow σ n = (n : ℝ) ^ (σ - 1) := rfl

lemma euler_bound (σ : ℝ) (hσ : σ < 1) (M : ℕ) (D : Finset ℕ)
    (hD : ∀ d ∈ D, d ∈ M.smoothNumbers) :
    ∑ d ∈ D, (d : ℝ) ^ (σ - 1) ≤ ∏ p ∈ M.primesBelow, (1 - (p : ℝ) ^ (σ - 1))⁻¹ := by
  have hf : ∀ {p : ℕ}, p.Prime → ‖fpow σ p‖ < 1 := by
    intro p hp
    rw [fpow_apply, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by linarith)
  have h := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric hf M).2
  have h' : HasSum ((M.smoothNumbers).indicator (fun n => fpow σ n))
      (∏ p ∈ M.primesBelow, (1 - fpow σ p)⁻¹) :=
    hasSum_subtype_iff_indicator.1 h
  have hle := sum_le_hasSum D (fun i _ => Set.indicator_nonneg
    (fun j _ => by rw [fpow_apply]; positivity) i) h'
  simp only [fpow_apply] at hle
  calc ∑ d ∈ D, (d : ℝ) ^ (σ - 1)
      = ∑ d ∈ D, (M.smoothNumbers).indicator (fun n : ℕ => (n : ℝ) ^ (σ - 1)) d := by
        refine Finset.sum_congr rfl (fun d hd => ?_)
        rw [Set.indicator_of_mem (hD d hd)]
    _ ≤ _ := hle

lemma inv_le_exp (u : ℝ) (h0 : 0 ≤ u) (h1 : u ≤ 3 / 4) : (1 - u)⁻¹ ≤ Real.exp (4 * u) := by
  have hpos : 0 < 1 - u := by linarith
  calc (1 - u)⁻¹ ≤ 1 + 4 * u := by
        rw [inv_eq_one_div, div_le_iff₀ hpos]
        nlinarith
    _ ≤ Real.exp (4 * u) := by linarith [Real.add_one_le_exp (4 * u)]

lemma harmonic_part (Y : ℝ) (hY : 1 ≤ Y) :
    ∑ p ∈ (⌈Y⌉₊).primesBelow, (1 / (p : ℝ)) ≤ 1 + Real.log Y := by
  have hsub : ∑ p ∈ (⌈Y⌉₊).primesBelow, (1 / (p : ℝ)) ≤ ∑ i ∈ Finset.range ⌈Y⌉₊, (1 / (i : ℝ)) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun i _ _ => by positivity)
  have hM : 1 ≤ ⌈Y⌉₊ := Nat.one_le_iff_ne_zero.2 (by
    intro h0; rw [Nat.ceil_eq_zero] at h0; linarith)
  obtain ⟨k, hk⟩ : ∃ k, ⌈Y⌉₊ = k + 1 := ⟨⌈Y⌉₊ - 1, by omega⟩
  have hkY : (k : ℝ) < Y := by
    have h1 := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ Y by linarith)
    rw [hk] at h1; push_cast at h1; linarith
  have hharm : ∑ i ∈ Finset.range ⌈Y⌉₊, (1 / (i : ℝ)) = (harmonic k : ℝ) := by
    rw [hk, Finset.sum_range_succ', harmonic]
    push_cast
    simp
  have hlog : Real.log k ≤ Real.log Y := by
    rcases Nat.eq_zero_or_pos k with h | h
    · rw [h]; simp only [Nat.cast_zero, Real.log_zero]; exact Real.log_nonneg hY
    · exact Real.log_le_log (by exact_mod_cast h) hkY.le
  linarith [harmonic_le_one_add_log k]

lemma prod_bound (Y : ℝ) (hY1 : 1 ≤ Y) (hY : 2 ≤ Real.log Y) :
    ∏ p ∈ (⌈Y⌉₊).primesBelow, (1 - (p : ℝ) ^ (1 / Real.log Y - 1))⁻¹
      ≤ Real.exp (12 * (1 + Real.log Y)) := by
  set σ := 1 / Real.log Y with hσ
  have hlY : 0 < Real.log Y := by linarith
  have hσ0 : 0 < σ := by rw [hσ]; positivity
  have hσ1 : σ ≤ 1 / 2 := by
    rw [hσ, div_le_div_iff₀ hlY (by norm_num)]; linarith
  have hYpos : 0 < Y := by linarith
  have hYσ : Y ^ σ = Real.exp 1 := by
    rw [Real.rpow_def_of_pos hYpos, hσ]; congr 1; field_simp
  have he3 : Real.exp 1 < 3 := by
    have := Real.exp_one_lt_d9; norm_num at this ⊢; linarith
  have hp : ∀ p ∈ (⌈Y⌉₊).primesBelow, 0 ≤ (p : ℝ) ^ (σ - 1) ∧ (p : ℝ) ^ (σ - 1) ≤ 3 / 4 ∧
      (p : ℝ) ^ (σ - 1) ≤ 3 * (1 / (p : ℝ)) := by
    intro p hpm
    have hpp : p.Prime := (Nat.mem_primesBelow.1 hpm).2
    have hpY : (p : ℝ) < Y := Nat.lt_ceil.1 (Nat.mem_primesBelow.1 hpm).1
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
    have hp0 : (0 : ℝ) < p := by linarith
    rw [Real.rpow_sub_one hp0.ne']
    refine ⟨by positivity, ?_, ?_⟩
    · have h1 : (p : ℝ) ^ σ ≤ (p : ℝ) ^ ((1 : ℝ) / 2) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) hσ1
      have h2 : (p : ℝ) ^ ((1 : ℝ) / 2) ≤ 3 / 4 * p := by
        rw [← Real.sqrt_eq_rpow]
        calc Real.sqrt p ≤ Real.sqrt ((3 / 4 * (p : ℝ)) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
          _ = 3 / 4 * p := Real.sqrt_sq (by positivity)
      rw [div_le_iff₀ hp0]; linarith
    · have h1 : (p : ℝ) ^ σ ≤ Y ^ σ := Real.rpow_le_rpow hp0.le hpY.le hσ0.le
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right (by linarith) hp0.le
  calc ∏ p ∈ (⌈Y⌉₊).primesBelow, (1 - (p : ℝ) ^ (σ - 1))⁻¹
      ≤ ∏ p ∈ (⌈Y⌉₊).primesBelow, Real.exp (4 * (p : ℝ) ^ (σ - 1)) := by
        apply Finset.prod_le_prod₀
        · intro p hpm
          have := hp p hpm
          exact inv_nonneg.2 (by linarith)
        · intro p hpm
          exact inv_le_exp _ (hp p hpm).1 (hp p hpm).2.1
    _ = Real.exp (∑ p ∈ (⌈Y⌉₊).primesBelow, 4 * (p : ℝ) ^ (σ - 1)) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp (12 * (1 + Real.log Y)) := by
        apply Real.exp_le_exp.2
        calc ∑ p ∈ (⌈Y⌉₊).primesBelow, 4 * (p : ℝ) ^ (σ - 1)
            ≤ ∑ p ∈ (⌈Y⌉₊).primesBelow, 12 * (1 / (p : ℝ)) := by
              apply Finset.sum_le_sum
              intro p hpm
              have := (hp p hpm).2.2
              linarith
          _ = 12 * ∑ p ∈ (⌈Y⌉₊).primesBelow, (1 / (p : ℝ)) := by rw [Finset.mul_sum]
          _ ≤ 12 * (1 + Real.log Y) := by
              have := harmonic_part Y hY1
              linarith

lemma rankin (Y Z : ℝ) (hY1 : 1 ≤ Y) (hY : 2 ≤ Real.log Y) (hZ : 0 < Z) (N : ℕ) :
    ∑ n ∈ Finset.range (N + 1), (if 0 < n ∧ Z < (smoothPart Y n : ℝ) then (1 : ℝ) else 0)
      ≤ (N : ℝ) * Z ^ (-(1 / Real.log Y)) * Real.exp (12 * (1 + Real.log Y)) := by
  set σ := 1 / Real.log Y with hσ
  have hlY : 0 < Real.log Y := by linarith
  have hσ0 : 0 < σ := by rw [hσ]; positivity
  have hσ1 : σ < 1 := by
    rw [hσ, div_lt_one hlY]; linarith
  set T := (Finset.range (N + 1)).filter (fun n => 0 < n) with hT
  have step1 : ∑ n ∈ Finset.range (N + 1),
      (if 0 < n ∧ Z < (smoothPart Y n : ℝ) then (1 : ℝ) else 0)
      ≤ ∑ n ∈ T, (smoothPart Y n : ℝ) ^ σ * Z ^ (-σ) := by
    rw [hT, Finset.sum_filter]
    apply Finset.sum_le_sum
    intro n _
    by_cases h0 : 0 < n
    · rw [if_pos h0]
      by_cases hz : Z < (smoothPart Y n : ℝ)
      · rw [if_pos ⟨h0, hz⟩]
        rw [Real.rpow_neg hZ.le, ← div_eq_mul_inv, ← Real.div_rpow (by positivity) hZ.le]
        exact Real.one_le_rpow ((one_le_div hZ).2 hz.le) hσ0.le
      · rw [if_neg (fun h => hz h.2)]; positivity
    · rw [if_neg (fun h => h0 h.1), if_neg h0]
  have step2 : ∑ n ∈ T, (smoothPart Y n : ℝ) ^ σ
      ≤ (N : ℝ) * ∑ d ∈ T.image (smoothPart Y), (d : ℝ) ^ (σ - 1) := by
    rw [Finset.sum_comp (fun d : ℕ => (d : ℝ) ^ σ) (smoothPart Y), Finset.mul_sum]
    apply Finset.sum_le_sum
    intro d hd
    obtain ⟨n0, _, hn0⟩ := Finset.mem_image.1 hd
    have hdpos : 0 < (d : ℝ) := by rw [← hn0]; exact_mod_cast smoothPart_pos Y n0
    have hcard : ((#{a ∈ T | smoothPart Y a = d} : ℕ) : ℝ) ≤ (N : ℝ) / d := by
      have hsub : #{a ∈ T | smoothPart Y a = d} ≤ #{x ∈ Finset.Ioc 0 N | d ∣ x} := by
        apply Finset.card_le_card
        intro a ha
        simp only [hT, Finset.mem_filter, Finset.mem_range] at ha
        simp only [Finset.mem_filter, Finset.mem_Ioc]
        refine ⟨⟨ha.1.2, by omega⟩, ?_⟩
        rw [← ha.2]
        exact smoothPart_dvd Y a (by omega)
      rw [Nat.Ioc_filter_dvd_card_eq_div] at hsub
      calc ((#{a ∈ T | smoothPart Y a = d} : ℕ) : ℝ) ≤ ((N / d : ℕ) : ℝ) := by exact_mod_cast hsub
        _ ≤ (N : ℝ) / d := Nat.cast_div_le
    rw [nsmul_eq_mul]
    calc ((#{a ∈ T | smoothPart Y a = d} : ℕ) : ℝ) * (d : ℝ) ^ σ ≤ ((N : ℝ) / d) * (d : ℝ) ^ σ :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = (N : ℝ) * (d : ℝ) ^ (σ - 1) := by rw [Real.rpow_sub_one hdpos.ne']; ring
  have step3 := euler_bound σ hσ1 ⌈Y⌉₊ (T.image (smoothPart Y)) (by
    intro d hd
    obtain ⟨n, _, hn⟩ := Finset.mem_image.1 hd
    rw [← hn]; exact smoothPart_mem Y n)
  have step4 := prod_bound Y hY1 hY
  have hZσ : 0 ≤ Z ^ (-σ) := by positivity
  calc ∑ n ∈ Finset.range (N + 1), (if 0 < n ∧ Z < (smoothPart Y n : ℝ) then (1 : ℝ) else 0)
      ≤ (∑ n ∈ T, (smoothPart Y n : ℝ) ^ σ) * Z ^ (-σ) := by rw [Finset.sum_mul]; exact step1
    _ ≤ ((N : ℝ) * ∑ d ∈ T.image (smoothPart Y), (d : ℝ) ^ (σ - 1)) * Z ^ (-σ) :=
        mul_le_mul_of_nonneg_right step2 hZσ
    _ ≤ ((N : ℝ) * Real.exp (12 * (1 + Real.log Y))) * Z ^ (-σ) := by
        apply mul_le_mul_of_nonneg_right _ hZσ
        apply mul_le_mul_of_nonneg_left (step3.trans step4) (Nat.cast_nonneg _)
    _ = (N : ℝ) * Z ^ (-σ) * Real.exp (12 * (1 + Real.log Y)) := by ring

lemma key_ineq (η u : ℝ) (hη : 0 < η) (hu : 0 < u) :
    1209 * u - η * (Real.exp u / (50 * u)) ≤ 1209 ^ 2 * 1350 / (4 * η) := by
  have h1 : (u / 3) ^ 3 ≤ Real.exp u := by
    have ha : u / 3 ≤ Real.exp (u / 3) := by linarith [Real.add_one_le_exp (u / 3)]
    have hb : (u / 3) ^ 3 ≤ (Real.exp (u / 3)) ^ 3 := pow_le_pow_left₀ (by positivity) ha 3
    have hc : (Real.exp (u / 3)) ^ 3 = Real.exp u := by
      rw [pow_three, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    linarith
  have h2 : u ^ 2 / 1350 ≤ Real.exp u / (50 * u) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith
  have h3 : η * (u ^ 2 / 1350) ≤ η * (Real.exp u / (50 * u)) :=
    mul_le_mul_of_nonneg_left h2 hη.le
  have h4 : 1209 * u - η * (u ^ 2 / 1350) ≤ 1209 ^ 2 * 1350 / (4 * η) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (1209 * 1350 - 2 * η * u)]
  linarith

lemma delta_eq (F G : ℕ → ℂ) (L U N q a : ℕ) (hsub : Finset.Icc L U ⊆ Finset.Icc 1 N)
    (hFG : ∀ n ∈ Finset.Icc L U, F n = G n)
    (hG : ∀ n ∈ Finset.Icc 1 N, n ∉ Finset.Icc L U → G n = 0) :
    Spec.Delta F L U q a = Spec.Delta G 1 N q a := by
  unfold Spec.Delta
  have h1 : ∑ n ∈ Finset.Icc L U, (if n ≡ a [MOD q] then F n else 0)
      = ∑ n ∈ Finset.Icc 1 N, (if n ≡ a [MOD q] then G n else 0) := by
    rw [← Finset.sum_subset hsub (fun n hn hn' => by simp [hG n hn hn'])]
    exact Finset.sum_congr rfl (fun n hn => by rw [hFG n hn])
  have h2 : ∑ n ∈ Finset.Icc L U, (if Nat.Coprime n q then F n else 0)
      = ∑ n ∈ Finset.Icc 1 N, (if Nat.Coprime n q then G n else 0) := by
    rw [← Finset.sum_subset hsub (fun n hn hn' => by simp [hG n hn hn'])]
    exact Finset.sum_congr rfl (fun n hn => by rw [hFG n hn])
  rw [h1, h2]

end PieceA1Aux

open Classical PieceA1Aux in
theorem pieceA1 : PieceBound inA1 (fun x => x * (Real.log x) ^ (-(4 : ℝ))) := by
  obtain ⟨C, hC, hW⟩ := w_als
  intro η hη0 hη1
  refine ⟨C * Real.sqrt (8 * Real.exp (12 + 1209 ^ 2 * 1350 / (4 * η))), ?_⟩
  intro f hfm hf1 x Q hx hQ1 hQx s h hs1 hs2 hhs L U hL hU a ha
  obtain ⟨G, hGdef⟩ : ∃ G : ℝ, G = Real.exp (12 + 1209 ^ 2 * 1350 / (4 * η)) := ⟨_, rfl⟩
  rw [← hGdef]
  beta_reduce
  have hx0 : 0 < x := by linarith
  have hLx2 : 2 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le hx0]
    have h1 := Real.exp_one_lt_d9
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos 1]
  obtain ⟨Lx, hLx⟩ : ∃ Lx : ℝ, Lx = Real.log x := ⟨_, rfl⟩
  rw [← hLx] at hLx2 ⊢
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = Real.log Lx := ⟨_, rfl⟩
  have hu0 : 0 < u := by rw [hu]; exact Real.log_pos (by linarith)
  have hLxe : Real.exp u = Lx := by rw [hu]; exact Real.exp_log (by linarith)
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = Y0of x := ⟨_, rfl⟩
  rw [← hY]
  have hlogY : Real.log Y = 100 * u := by
    rw [hY, Y0of, Real.log_pow, ← hLx, ← hu]; push_cast; ring
  have hY1 : 1 ≤ Y := by rw [hY, Y0of, ← hLx]; exact one_le_pow₀ (by linarith)
  have hlogY2 : 2 ≤ Real.log Y := by
    rw [hlogY]
    have h1 := Real.log_two_gt_d9
    have h2 : Real.log 2 ≤ u := by rw [hu]; exact Real.log_le_log (by norm_num) hLx2
    linarith
  obtain ⟨Pm, hPm⟩ : ∃ P : ℝ, P = Pmaxof x Q η := ⟨_, rfl⟩
  rw [← hPm]
  have hQ2 : Q ^ 2 ≤ x ^ (1 - 4 * η) := by
    have h1 : Q ^ 2 ≤ (x ^ (1 / 2 - 2 * η)) ^ 2 := pow_le_pow_left₀ (by linarith) hQx 2
    have h2 : (x ^ (1 / 2 - 2 * η)) ^ 2 = x ^ (1 - 4 * η) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le,
        show (1 / 2 - 2 * η) * ((2 : ℕ) : ℝ) = 1 - 4 * η by push_cast; ring]
    linarith
  have hQ2x : Q ^ 2 ≤ x := hQ2.trans (by
    calc x ^ (1 - 4 * η) ≤ x ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ = x := Real.rpow_one x)
  have hQx' : Q ≤ x := by nlinarith
  have hPm_ge : x ^ (2 * η) ≤ Pm := by
    rw [hPm, Pmaxof]
    have h3 : x ^ (1 - 2 * η) / x ^ (1 - 4 * η) = x ^ (2 * η) := by
      rw [← Real.rpow_sub hx0, show 1 - 2 * η - (1 - 4 * η) = 2 * η by ring]
    rw [← h3]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hQ2
  have hPm0 : 0 < Pm := lt_of_lt_of_le (by positivity) hPm_ge
  have hPmσ : Pm ^ (-(1 / Real.log Y)) ≤ Real.exp (-(η * (Real.exp u / (50 * u)))) := by
    have hneg : -(1 / Real.log Y) ≤ 0 := by
      rw [hlogY]; have : 0 < 100 * u := by positivity
      exact neg_nonpos.2 (by positivity)
    calc Pm ^ (-(1 / Real.log Y)) ≤ (x ^ (2 * η)) ^ (-(1 / Real.log Y)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hPm_ge hneg
      _ = Real.exp (-(η * (Real.exp u / (50 * u)))) := by
          rw [← Real.rpow_mul hx0.le, Real.rpow_def_of_pos hx0, hlogY, ← hLx, ← hLxe]
          apply congrArg Real.exp
          field_simp
          norm_num
  -- the sequence fed to the weighted large sieve
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℂ, g = fun n => if L ≤ n ∧ n ≤ U ∧ inA1 x Y Pm n then f n else 0 :=
    ⟨_, rfl⟩
  have hgsupp : ∀ n : ℕ, ¬ (x < n ∧ (n : ℝ) ≤ 2 * x) → g n = 0 := by
    intro n hn
    simp only [hg]
    rw [if_neg]
    rintro ⟨_, _, h3⟩
    simp only [inA1] at h3
    exact hn ⟨h3.1, h3.2.1⟩
  have hW' := hW Q x ((h : ℝ) / s) hQ1 (by linarith) g hgsupp a ha
  have hL1 : 1 ≤ L := by
    have : (0 : ℝ) < L := by linarith
    exact_mod_cast this
  have hEq : ∀ q, Spec.Delta (fun n => (if inA1 x Y Pm n then f n else 0) * Spec.e (h * n / s))
      L U q (a q) = Spec.Delta (fun n => g n * Spec.e ((h : ℝ) / s * n)) 1 ⌊2 * x⌋₊ q (a q) := by
    intro q
    apply delta_eq
    · intro n hn
      simp only [Finset.mem_Icc] at hn ⊢
      refine ⟨le_trans hL1 hn.1, Nat.le_floor ?_⟩
      have : (n : ℝ) ≤ U := by exact_mod_cast hn.2
      linarith
    · intro n hn
      have hn' := Finset.mem_Icc.1 hn
      simp only [hg]
      by_cases hA : inA1 x Y Pm n
      · rw [if_pos hA, if_pos ⟨hn'.1, hn'.2, hA⟩]
        rw [div_mul_eq_mul_div]
      · rw [if_neg hA, if_neg (fun h' => hA h'.2.2)]; simp
    · intro n _ hn
      simp only [hg]
      rw [if_neg, zero_mul]
      rintro ⟨h1, h2, -⟩
      exact hn (Finset.mem_Icc.2 ⟨h1, h2⟩)
  -- the ℓ² mass of g
  have hS : ∑ n ∈ Finset.range (⌊2 * x⌋₊ + 1), ‖g n‖ ^ 2
      ≤ ∑ n ∈ Finset.range (⌊2 * x⌋₊ + 1),
          (if 0 < n ∧ Pm < (smoothPart Y n : ℝ) then (1 : ℝ) else 0) := by
    apply Finset.sum_le_sum
    intro n _
    simp only [hg]
    by_cases hc : L ≤ n ∧ n ≤ U ∧ inA1 x Y Pm n
    · rw [if_pos hc]
      obtain ⟨_, _, hA⟩ := hc
      simp only [inA1] at hA
      have hn0 : 0 < n := by
        have : (0 : ℝ) < n := by linarith [hA.1]
        exact_mod_cast this
      rw [if_pos ⟨hn0, hA.2.2⟩]
      exact pow_le_one₀ (norm_nonneg _) (hf1 n)
    · rw [if_neg hc]; simp only [norm_zero]
      split_ifs <;> norm_num
  have hR := rankin Y Pm hY1 hlogY2 hPm0 ⌊2 * x⌋₊
  have hN : (⌊2 * x⌋₊ : ℝ) ≤ 2 * x := Nat.floor_le (by positivity)
  obtain ⟨S, hSdef⟩ : ∃ S : ℝ, S = ∑ n ∈ Finset.range (⌊2 * x⌋₊ + 1), ‖g n‖ ^ 2 := ⟨_, rfl⟩
  rw [← hSdef] at hS hW'
  have hS0 : 0 ≤ S := by rw [hSdef]; positivity
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = Real.exp (12 + 1200 * u - η * (Real.exp u / (50 * u))) := ⟨_, rfl⟩
  have hSb : S ≤ 2 * x * E := by
    calc S ≤ (⌊2 * x⌋₊ : ℝ) * Pm ^ (-(1 / Real.log Y)) * Real.exp (12 * (1 + Real.log Y)) :=
          hS.trans hR
      _ ≤ (2 * x) * Real.exp (-(η * (Real.exp u / (50 * u)))) * Real.exp (12 * (1 + 100 * u)) := by
          rw [show Real.exp (12 * (1 + 100 * u)) = Real.exp (12 * (1 + Real.log Y)) by rw [hlogY]]
          exact mul_le_mul_of_nonneg_right (mul_le_mul hN hPmσ (Real.rpow_nonneg hPm0.le _)
            (by linarith)) (Real.exp_pos _).le
      _ = 2 * x * E := by
          rw [hE, mul_assoc, ← Real.exp_add]
          rw [show -(η * (Real.exp u / (50 * u))) + 12 * (1 + 100 * u)
            = 12 + 1200 * u - η * (Real.exp u / (50 * u)) by ring]
  have hlogQ : Real.log (2 * Q) ≤ 2 * Lx := by
    have h1 : Real.log (2 * Q) ≤ Real.log (2 * x) := Real.log_le_log (by positivity) (by linarith)
    have h2 : Real.log (2 * x) = Real.log 2 + Lx := by rw [hLx]; exact Real.log_mul (by norm_num) hx0.ne'
    have h3 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
    linarith
  have hlogQ0 : 0 ≤ Real.log (2 * Q) := Real.log_nonneg (by linarith)
  have hLx0 : 0 < Lx := by linarith
  have hL9 : Lx ^ 9 = Real.exp (u * 9) := by
    rw [Real.exp_mul, hLxe]; exact_mod_cast (Real.rpow_natCast Lx 9).symm
  have hkey : Lx ^ 9 * E ≤ G := by
    rw [hL9, hE, hGdef, ← Real.exp_add]
    apply Real.exp_le_exp.2
    have := key_ineq η u hη0 hu0
    linarith
  have h4 : Lx ^ (-(4 : ℝ)) = 1 / Lx ^ 4 := by
    rw [Real.rpow_neg hLx0.le, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    ring
  have inner : Real.sqrt (Real.log (2 * Q)) * Real.sqrt (x + Q ^ 2) * Real.sqrt S
      ≤ Real.sqrt (8 * G) * (x * Lx ^ (-(4 : ℝ))) := by
    rw [← Real.sqrt_mul hlogQ0, ← Real.sqrt_mul (by positivity)]
    have hR4 : x * Lx ^ (-(4 : ℝ)) = Real.sqrt ((x * (1 / Lx ^ 4)) ^ 2) := by
      rw [Real.sqrt_sq (by positivity), h4]
    rw [hR4, ← Real.sqrt_mul (by rw [hGdef]; positivity)]
    apply Real.sqrt_le_sqrt
    have hLx8 : 0 < Lx ^ 8 := by positivity
    have hE0 : 0 ≤ E := by rw [hE]; positivity
    calc Real.log (2 * Q) * (x + Q ^ 2) * S ≤ (2 * Lx) * (2 * x) * (2 * x * E) := by
          apply mul_le_mul _ hSb hS0 (by positivity)
          exact mul_le_mul hlogQ (by linarith) (by positivity) (by positivity)
      _ = 8 * x ^ 2 * (Lx ^ 9 * E) / Lx ^ 8 := by field_simp; ring
      _ ≤ 8 * x ^ 2 * G / Lx ^ 8 := by gcongr
      _ = 8 * G * (x * (1 / Lx ^ 4)) ^ 2 := by field_simp
  calc ∑ q ∈ Spec.dyadic Q,
        ‖Spec.Delta (fun n => (if inA1 x Y Pm n then f n else 0) * Spec.e (h * n / s)) L U q (a q)‖
      = ∑ q ∈ Spec.dyadic Q,
        ‖Spec.Delta (fun n => g n * Spec.e ((h : ℝ) / s * n)) 1 ⌊2 * x⌋₊ q (a q)‖ :=
        Finset.sum_congr rfl (fun q _ => by rw [hEq q])
    _ ≤ C * Real.sqrt (Real.log (2 * Q)) * Real.sqrt (x + Q ^ 2) * Real.sqrt S := hW'
    _ = C * (Real.sqrt (Real.log (2 * Q)) * Real.sqrt (x + Q ^ 2) * Real.sqrt S) := by ring
    _ ≤ C * (Real.sqrt (8 * G) * (x * Lx ^ (-(4 : ℝ)))) := mul_le_mul_of_nonneg_left inner hC.le
    _ = C * Real.sqrt (8 * G) * (x * Lx ^ (-(4 : ℝ))) := by ring

end DigitSums.H1
