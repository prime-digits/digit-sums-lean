import Mathlib
import DigitSums.H4P.Q13060.Spec
import DigitSums.H4P.Q13060.Counting

/-! # Q13060 SingSeries: the uniform lower bound `S_d(h) ≥ c_d > 0` on admissible `h ≥ 2`.

`c_d = ∏_{p ≤ d+1} p⁻¹ (1-1/p)^{-(d+1)} · ∏_{p > d+1} (1-(d+1)/p) (1-1/p)^{-(d+1)}`
(as printed in the proof of `thm:all-d-popular-dig`).  Proved:
* `cd_pos` : `c_d > 0` (convergence of the lower product);
* `sfrak_ge_cd` : for `h ≥ 2` admissible, `c_d ≤ S_d(h)`;
* `nu_eq_of_not_dvd` : for `h ≥ 2` and a prime `p` not dividing `N_{d,h}`, `ν_p(h) = d+1`. -/

namespace Q13060
open Finset

/-- factor of the lower product. -/
noncomputable def cfac (d p : ℕ) : ℝ :=
  if p ≤ d + 1 then (1 / (p : ℝ)) / (1 - 1 / (p : ℝ)) ^ (d + 1)
  else (1 - ((d : ℝ) + 1) / p) / (1 - 1 / (p : ℝ)) ^ (d + 1)

/-- `c_d`. -/
noncomputable def cd (d : ℕ) : ℝ := ∏' p : Nat.Primes, cfac d p

theorem bonferroni (n : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (1 - x) ^ n ≤ 1 - n * x + (n * (n - 1) / 2) * x ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : 0 ≤ 1 - x := by linarith
    have := mul_le_mul_of_nonneg_left ih h1
    calc (1 - x) ^ (n + 1) = (1 - x) * (1 - x) ^ n := by ring
      _ ≤ (1 - x) * (1 - n * x + (n * (n - 1) / 2) * x ^ 2) := this
      _ ≤ 1 - ((n + 1 : ℕ) : ℝ) * x + (((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) - 1) / 2) * x ^ 2 := by
        have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
        have hc : 0 ≤ (n : ℝ) * (n - 1) / 2 := by
          rcases Nat.eq_zero_or_pos n with h0 | h0
          · simp [h0]
          · have : (1:ℝ) ≤ n := by exact_mod_cast h0
            have : 0 ≤ (n : ℝ) * (n - 1) := mul_nonneg hn (by linarith)
            positivity
        have e : (1 - x) * (1 - n * x + (n * (n - 1) / 2) * x ^ 2)
            = 1 - (n + 1) * x + ((n + 1) * n / 2) * x ^ 2 - (n * (n - 1) / 2) * x ^ 3 := by ring
        push_cast
        have := mul_nonneg hc (pow_nonneg hx0 3)
        nlinarith [e]

theorem cfac_pos (d : ℕ) (p : Nat.Primes) : 0 < cfac d p := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast p.2.two_le
  have hden : 0 < (1 - 1 / (p : ℝ)) ^ (d + 1) := by
    apply pow_pos; rw [sub_pos, div_lt_one (by linarith)]; linarith
  unfold cfac
  split_ifs with h
  · exact div_pos (by positivity) hden
  · refine div_pos ?_ hden
    have : (d : ℝ) + 1 < p := by exact_mod_cast (by omega : d + 1 < (p : ℕ))
    rw [sub_pos, div_lt_one (by linarith)]; exact this

/-- `|c_p - 1| ≤ K/p²` for `p > d+1`. -/
theorem cfac_sub_one_le (d : ℕ) {p : ℕ} (hp : d + 1 < p) :
    |cfac d p - 1| ≤ ((d + 1) * d / 2 * (d + 2) : ℝ) / (p : ℝ) ^ 2 := by
  have hpR : (d : ℝ) + 2 ≤ p := by exact_mod_cast (by omega : d + 2 ≤ p)
  have hp0 : (0 : ℝ) < p := by linarith [(Nat.cast_nonneg d : (0:ℝ) ≤ d)]
  set x : ℝ := 1 / p with hx
  have hx0 : 0 ≤ x := by positivity
  have hxle : x ≤ 1 / ((d : ℝ) + 2) := by
    rw [hx]; exact one_div_le_one_div_of_le (by positivity) hpR
  have hx1 : x ≤ 1 := by
    have : 1 / ((d : ℝ) + 2) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg d : (0:ℝ) ≤ d)]
    linarith
  have hn : (d : ℝ) + 1 = ((d + 1 : ℕ) : ℝ) := by push_cast; ring
  have hnx : (d + 1 : ℝ) * x ≤ (d + 1) / (d + 2) := by
    calc (d + 1 : ℝ) * x ≤ (d + 1) * (1 / ((d : ℝ) + 2)) :=
          mul_le_mul_of_nonneg_left hxle (by positivity)
      _ = (d + 1) / (d + 2) := by ring
  have hlow : 1 / ((d : ℝ) + 2) ≤ 1 - ((d + 1 : ℕ) : ℝ) * x := by
    have : (1 : ℝ) / (d + 2) = 1 - (d + 1) / (d + 2) := by field_simp; ring
    push_cast; linarith
  have hbern : 1 - ((d + 1 : ℕ) : ℝ) * x ≤ (1 - x) ^ (d + 1) := by
    have := one_add_mul_le_pow (a := -x) (by linarith) (d + 1)
    simpa [sub_eq_add_neg, mul_neg] using this
  have hbon := bonferroni (d + 1) hx0 hx1
  have hpos : 0 < (1 - x) ^ (d + 1) := lt_of_lt_of_le (by positivity) (hlow.trans hbern)
  have hcf : cfac d p = (1 - ((d : ℝ) + 1) * x) / (1 - x) ^ (d + 1) := by
    unfold cfac
    rw [if_neg (by omega)]
    simp only [hx]; congr 1; field_simp
  rw [hcf]
  have hb : 1 / ((d : ℝ) + 2) ≤ (1 - x) ^ (d + 1) := hlow.trans hbern
  have hd2 : (0 : ℝ) < (d : ℝ) + 2 := by positivity
  have hb' : 1 ≤ ((d : ℝ) + 2) * (1 - x) ^ (d + 1) := by
    have := mul_le_mul_of_nonneg_left hb hd2.le
    rwa [mul_one_div_cancel hd2.ne'] at this
  have hbon' : (1 - x) ^ (d + 1) - (1 - ((d : ℝ) + 1) * x) ≤ ((d + 1) * d / 2 : ℝ) * x ^ 2 := by
    have e : ((d + 1 : ℕ) : ℝ) * (((d + 1 : ℕ) : ℝ) - 1) / 2 = (d + 1) * d / 2 := by
      push_cast; ring
    have e2 : ((d + 1 : ℕ) : ℝ) * x = ((d : ℝ) + 1) * x := by push_cast; ring
    rw [e] at hbon; rw [e2] at hbon; linarith
  have h1 : (1 - ((d : ℝ) + 1) * x) / (1 - x) ^ (d + 1) - 1
      = ((1 - ((d : ℝ) + 1) * x) - (1 - x) ^ (d + 1)) / (1 - x) ^ (d + 1) := by
    field_simp
  have hK : ((d + 1) * d / 2 * (d + 2) : ℝ) / (p : ℝ) ^ 2 = ((d + 1) * d / 2 * (d + 2)) * x ^ 2 := by
    rw [hx]; field_simp
  have hbern' : 1 - ((d : ℝ) + 1) * x ≤ (1 - x) ^ (d + 1) := by
    have := hbern; push_cast at this; linarith
  rw [h1, abs_div, abs_of_pos hpos, abs_of_nonpos (by linarith), hK, div_le_iff₀ hpos]
  have hc : (0 : ℝ) ≤ (d + 1) * d / 2 := by positivity
  have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
  calc -((1 - ((d : ℝ) + 1) * x) - (1 - x) ^ (d + 1))
      = (1 - x) ^ (d + 1) - (1 - ((d : ℝ) + 1) * x) := by ring
    _ ≤ ((d + 1) * d / 2 : ℝ) * x ^ 2 := hbon'
    _ = ((d + 1) * d / 2 : ℝ) * x ^ 2 * 1 := by ring
    _ ≤ ((d + 1) * d / 2 : ℝ) * x ^ 2 * (((d : ℝ) + 2) * (1 - x) ^ (d + 1)) :=
        mul_le_mul_of_nonneg_left hb' (mul_nonneg hc hx2)
    _ = ((d + 1) * d / 2 * (d + 2) : ℝ) * x ^ 2 * (1 - x) ^ (d + 1) := by ring


theorem summable_cfac_sub_one (d : ℕ) : Summable (fun p : Nat.Primes => cfac d p - 1) := by
  have hg : Summable (fun p : Nat.Primes => ((d + 1) * d / 2 * (d + 2) : ℝ) * (((p : ℕ) : ℝ) ^ 2)⁻¹) := by
    have h0 : Summable (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) := Real.summable_nat_pow_inv.mpr (by norm_num)
    exact (h0.comp_injective Nat.Primes.coe_nat_injective).mul_left _
  refine hg.of_norm_bounded_eventually ?_
  rw [Filter.eventually_cofinite]
  refine ((Set.finite_Iic (d + 1)).preimage Nat.Primes.coe_nat_injective.injOn).subset ?_
  intro p hp
  have hp' : ¬ ‖cfac d p - 1‖ ≤ ((d + 1) * d / 2 * (d + 2) : ℝ) * ((((p : ℕ) : ℝ)) ^ 2)⁻¹ := hp
  simp only [Set.mem_preimage, Set.mem_Iic]
  by_contra hcon
  have := cfac_sub_one_le d (p := p) (by omega)
  rw [Real.norm_eq_abs, ← div_eq_mul_inv] at hp'
  exact hp' this

theorem cd_pos (d : ℕ) : 0 < cd d := by
  have hlog : Summable (fun p : Nat.Primes => Real.log (cfac d p)) := by
    have := Real.summable_log_one_add_of_summable (summable_cfac_sub_one d)
    simpa using this
  unfold cd
  rw [← Real.rexp_tsum_eq_tprod (fun p => cfac_pos d p) hlog]
  exact Real.exp_pos _

/-- for `h ≥ 2` only finitely many primes can fail `ν_p(h) = d+1`. -/
theorem nu_eq_of_not_dvd (d : ℕ) {h : ℕ} (hh : 2 ≤ h) :
    ∃ N : ℕ, N ≠ 0 ∧ ∀ p : ℕ, p.Prime → ¬ p ∣ N → nu d p h = d + 1 := by
  refine ⟨h * ∏ i ∈ Finset.Icc 1 d, ∏ j ∈ Finset.Ioc i d, (h ^ j - h ^ i), ?_, ?_⟩
  · refine mul_ne_zero (by omega) (Finset.prod_ne_zero_iff.mpr fun i hi => ?_)
    refine Finset.prod_ne_zero_iff.mpr fun j hj => ?_
    have hij : i < j := (Finset.mem_Ioc.mp hj).1
    have := Nat.pow_lt_pow_right (by omega : 1 < h) hij
    omega
  · intro p hp hpN
    haveI : Fact p.Prime := ⟨hp⟩
    have hph : ¬ p ∣ h := fun hd => hpN (Dvd.dvd.mul_right hd _)
    have hh0 : (h : ZMod p) ≠ 0 := by
      rwa [Ne, ZMod.natCast_eq_zero_iff]
    have hinj : Set.InjOn (fun j : ℕ => (h : ZMod p) ^ j) (Finset.Icc 1 d : Set ℕ) := by
      have key : ∀ i j : ℕ, 1 ≤ i → i < j → j ≤ d → (h : ZMod p) ^ i ≠ (h : ZMod p) ^ j := by
        intro i j hi hij hj heq
        apply hpN
        have hlt : h ^ i < h ^ j := Nat.pow_lt_pow_right (by omega : 1 < h) hij
        have hz : (((h ^ j - h ^ i : ℕ)) : ZMod p) = 0 := by
          rw [Nat.cast_sub hlt.le]; push_cast; rw [heq]; ring
        have hd : p ∣ h ^ j - h ^ i := (ZMod.natCast_eq_zero_iff _ _).mp hz
        have h1 : (h ^ j - h ^ i) ∣ ∏ j' ∈ Finset.Ioc i d, (h ^ j' - h ^ i) :=
          Finset.dvd_prod_of_mem (fun j' => h ^ j' - h ^ i) (Finset.mem_Ioc.mpr ⟨hij, hj⟩)
        have h2 : (∏ j' ∈ Finset.Ioc i d, (h ^ j' - h ^ i)) ∣
            ∏ i' ∈ Finset.Icc 1 d, ∏ j' ∈ Finset.Ioc i' d, (h ^ j' - h ^ i') :=
          Finset.dvd_prod_of_mem (fun i' => ∏ j' ∈ Finset.Ioc i' d, (h ^ j' - h ^ i'))
            (Finset.mem_Icc.mpr ⟨hi, by omega⟩)
        exact hd.trans (h1.trans (h2.trans (dvd_mul_left _ _)))
      intro i hi j hj heq
      simp only [Finset.coe_Icc, Set.mem_Icc] at hi hj
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · exact absurd heq (key i j hi.1 hlt hj.2)
      · rfl
      · exact absurd heq.symm (key j i hj.1 hgt hi.2)
    unfold nu
    rw [Finset.card_insert_of_notMem, Finset.card_image_of_injOn hinj]
    · simp
    · intro hmem
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem
      exact pow_ne_zero j hh0 hj

/-- the uniform lower bound `S_d(h) ≥ c_d` for admissible `h ≥ 2`. -/
theorem sfrak_ge_cd {d h : ℕ} (hh : 2 ≤ h) (hadm : Admissible d h) : cd d ≤ Sfrak d h := by
  obtain ⟨N, hN0, hN⟩ := nu_eq_of_not_dvd d hh
  set f : Nat.Primes → ℝ := fun p => (1 - (nu d p h : ℝ) / p) / (1 - 1 / (p : ℝ)) ^ (d + 1) with hf
  have hden : ∀ p : Nat.Primes, 0 < (1 - 1 / ((p : ℕ) : ℝ)) ^ (d + 1) := by
    intro p
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast p.2.two_le
    apply pow_pos; rw [sub_pos, div_lt_one (by linarith)]; linarith
  have hfpos : ∀ p : Nat.Primes, 0 < f p := by
    intro p
    have hlt : (nu d p h : ℝ) < p := by exact_mod_cast hadm p p.2
    have hp0 : (0 : ℝ) < p := by exact_mod_cast p.2.pos
    refine div_pos ?_ (hden p)
    rw [sub_pos, div_lt_one hp0]; exact hlt
  have hge : ∀ p : Nat.Primes, cfac d p ≤ f p := by
    intro p
    have hp0 : (0 : ℝ) < p := by exact_mod_cast p.2.pos
    unfold cfac
    simp only [hf]
    split_ifs with hle
    · have hlt : nu d p h < p := hadm p p.2
      have h1 : (nu d p h : ℝ) + 1 ≤ p := by exact_mod_cast hlt
      have h2 : (nu d p h : ℝ) / p + 1 / p ≤ 1 := by
        rw [← add_div, div_le_one hp0]; exact h1
      exact div_le_div_of_nonneg_right (by linarith) (hden p).le
    · have hn := nu_le_succ d p h
      have h1 : (nu d p h : ℝ) ≤ d + 1 := by exact_mod_cast hn
      have h2 : (nu d p h : ℝ) / p ≤ ((d : ℝ) + 1) / p := div_le_div_of_nonneg_right h1 hp0.le
      exact div_le_div_of_nonneg_right (by linarith) (hden p).le
  have hevt : ∀ᶠ p : Nat.Primes in Filter.cofinite, f p = cfac d p := by
    rw [Filter.eventually_cofinite]
    refine ((Set.finite_Iic (d + 1 + N)).preimage Nat.Primes.coe_nat_injective.injOn).subset ?_
    intro p hp
    simp only [Set.mem_preimage, Set.mem_Iic]
    by_contra hcon
    apply hp
    have h1 : d + 1 < (p : ℕ) := by omega
    have h2 : ¬ (p : ℕ) ∣ N := fun hd => by
      have := Nat.le_of_dvd (Nat.pos_of_ne_zero hN0) hd
      omega
    have h3 := hN p p.2 h2
    unfold cfac; simp only [hf]; rw [if_neg (by omega), h3]; push_cast; ring_nf
  have hlogc : Summable (fun p : Nat.Primes => Real.log (cfac d p)) := by
    have := Real.summable_log_one_add_of_summable (summable_cfac_sub_one d)
    simpa using this
  have hlogf : Summable (fun p : Nat.Primes => Real.log (f p)) := by
    have hfin : (Function.support (fun p : Nat.Primes => Real.log (f p) - Real.log (cfac d p))).Finite := by
      have := Filter.eventually_cofinite.mp hevt
      refine this.subset ?_
      intro p hp
      simp only [Function.mem_support] at hp
      simp only [Set.mem_setOf_eq]
      intro heq; apply hp; rw [heq]; ring
    have := hlogc.add (summable_of_hasFiniteSupport hfin)
    simpa using this
  have hS : Sfrak d h = Real.exp (∑' p : Nat.Primes, Real.log (f p)) := by
    unfold Sfrak
    exact (Real.rexp_tsum_eq_tprod hfpos hlogf).symm
  have hc : cd d = Real.exp (∑' p : Nat.Primes, Real.log (cfac d p)) := by
    unfold cd
    exact (Real.rexp_tsum_eq_tprod (fun p => cfac_pos d p) hlogc).symm
  rw [hS, hc]
  apply Real.exp_le_exp.mpr
  exact Summable.tsum_le_tsum (fun p => Real.log_le_log (cfac_pos d p) (hge p)) hlogc hlogf

end Q13060
