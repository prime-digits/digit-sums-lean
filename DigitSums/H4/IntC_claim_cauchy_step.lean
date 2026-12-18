import Mathlib
import DigitSums.H4.IntSkeleton
import DigitSums.H4.GuardedWord

open Finset Polynomial
open scoped Classical
namespace H4.Int

noncomputable section

theorem claim_cauchy_step_dist1_add (a b : ℝ) : H4.dist1 (a + b) ≤ H4.dist1 a + H4.dist1 b := by
  unfold H4.dist1
  calc |a + b - round (a + b)| ≤ |a + b - (((round a + round b : ℤ)) : ℝ)| := round_le _ _
    _ = |(a - round a) + (b - round b)| := by congr 1; push_cast; ring
    _ ≤ _ := abs_add_le _ _

theorem claim_cauchy_step_dist1_nat_mul (n : ℕ) (a : ℝ) :
    H4.dist1 ((n : ℝ) * a) ≤ n * H4.dist1 a := by
  unfold H4.dist1
  calc |(n : ℝ) * a - round ((n : ℝ) * a)| ≤ |(n : ℝ) * a - (((n : ℤ) * round a : ℤ) : ℝ)| :=
        round_le _ _
    _ = n * |a - round a| := by
        have : (n : ℝ) * a - (((n : ℤ) * round a : ℤ) : ℝ) = n * (a - round a) := by
          push_cast; ring
        rw [this, abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]

theorem claim_cauchy_step_dist1_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    H4.dist1 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, H4.dist1 (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [H4.dist1]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (claim_cauchy_step_dist1_add _ _).trans (by linarith)

theorem claim_cauchy_step_dist1_zero : H4.dist1 0 = 0 := by simp [H4.dist1]

theorem claim_cauchy_step_dist1_le_sub (t : ℝ) (z : ℤ) : H4.dist1 t ≤ |t - z| :=
  round_le _ _

theorem claim_cauchy_step_dist1_exists (t ε : ℝ) (h : H4.dist1 t ≤ ε) :
    ∃ j : ℤ, |t - j| ≤ ε := ⟨round t, h⟩

theorem claim_cauchy_step_taylor {ι : Type*} [Fintype ι] [DecidableEq ι] (Pd : ℤ[X]) (d : ℕ)
    (hd : Pd.natDegree < d) (c : ℤ) (g : ι → ℤ) :
    Pd.eval (c + ∑ i, g i) =
      ∑ n ∈ range d, (hasseDeriv n Pd).eval c * ∑ k ∈ Finset.piAntidiag Finset.univ n,
        (Nat.multinomial Finset.univ k : ℤ) * ∏ i, g i ^ k i := by
  have h1 := Polynomial.taylor_eval c Pd (∑ i, g i)
  rw [add_comm (∑ i, g i) c] at h1
  rw [← h1, Polynomial.eval_eq_sum_range' (n := d) (by rwa [natDegree_taylor])]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [taylor_coeff, Finset.sum_pow_eq_sum_piAntidiag]

theorem claim_cauchy_step_term (ct : Ctx) (hbpos : 0 < ct.b)
    (hh : Fin ct.H) (M hi : ℕ) (c : ℤ) (ul : Fin ct.H → ℕ) (hul : ∀ i, ul i < ct.R i)
    (y : ℕ) (hy : y < ct.Y) (Δt : ℤ)
    (hmon : ∀ α ∈ ct.monos hh, H4.dist1 (ct.fco hh M hi c α * Δt) ≤ 2 * ct.dco hh α)
    (n : ℕ) (hn : n < ct.d) (k : Option (Fin ct.H) → ℕ)
    (hk : k ∈ Finset.piAntidiag Finset.univ n)
    (g : Option (Fin ct.H) → ℤ)
    (hg : ∀ i : Fin ct.H, g (some i) = if hh < i then ct.q i M * (ul i : ℤ) else 0)
    (hg0 : g none = (ct.Q : ℤ) * y) :
    H4.dist1 ((Δt : ℝ) * ((ct.q hh M : ℝ) / (ct.b : ℝ) ^ hi *
        (((hasseDeriv n (derivative ct.P)).eval c : ℤ) : ℝ) *
        (Nat.multinomial Finset.univ k : ℝ) * ∏ o, ((g o : ℤ) : ℝ) ^ k o))
      ≤ 2 * (ct.b : ℝ) ^ (-(4 * ct.wd hh)) := by
  have hbR : (0 : ℝ) < ct.b := by exact_mod_cast hbpos
  have hpos : 0 < 2 * (ct.b : ℝ) ^ (-(4 * ct.wd hh)) := by positivity
  rw [Finset.mem_piAntidiag] at hk
  obtain ⟨hksum, -⟩ := hk
  by_cases hz : ∃ i : Fin ct.H, i ≤ hh ∧ k (some i) ≠ 0
  · obtain ⟨i, hi, hki⟩ := hz
    have : ∏ o, ((g o : ℤ) : ℝ) ^ k o = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ (some i))
      rw [hg i, if_neg (not_lt.mpr hi)]
      simp [hki]
    rw [this]
    simp only [mul_zero]
    rw [claim_cauchy_step_dist1_zero]
    exact hpos.le
  · push_neg at hz
    set α : (Fin ct.H → ℕ) × ℕ := (fun i => k (some i), k none) with hα
    have hkn : ∀ o, k o ≤ n := by
      intro o
      rw [← hksum]
      exact Finset.single_le_sum (f := k) (fun _ _ => Nat.zero_le _) (Finset.mem_univ o)
    have hsumα : (∑ h : Fin ct.H, α.1 h) + α.2 = n := by
      rw [← hksum, Fintype.sum_option]
      simp [hα]; ring
    have hmem : α ∈ ct.monos hh := by
      unfold Ctx.monos
      rw [Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset]
      refine ⟨⟨fun h => ?_, ?_⟩, ?_⟩
      · by_cases hlt : hh < h
        · simp only [hlt, if_true, Finset.mem_range]
          have := hkn (some h)
          show k (some h) < ct.d
          omega
        · simp only [hlt, if_false, Finset.mem_singleton]
          exact hz h (not_lt.mp hlt)
      · simp only [Finset.mem_range]
        have := hkn none
        show k none < ct.d
        omega
      · rw [hsumα]; omega
    have hmul : (Nat.multinomial Finset.univ k : ℝ) =
        (n.factorial : ℝ) / ((∏ h : Fin ct.H, ((α.1 h).factorial : ℝ)) * (α.2.factorial : ℝ)) := by
      have hs := Nat.multinomial_spec Finset.univ k
      rw [hksum] at hs
      have hs' : ((∏ o, ((k o).factorial : ℝ)) * (Nat.multinomial Finset.univ k : ℝ)) = n.factorial := by
        exact_mod_cast hs
      rw [Fintype.prod_option] at hs'
      have hne : ((∏ h : Fin ct.H, ((α.1 h).factorial : ℝ)) * (α.2.factorial : ℝ)) ≠ 0 := by
        positivity
      rw [eq_div_iff hne]
      rw [← hs']
      simp only [hα]
      ring
    -- the product of the g's
    have hprod : ∏ o, ((g o : ℤ) : ℝ) ^ k o =
        ((ct.Q : ℝ) * y) ^ α.2 * ((∏ h : Fin ct.H, (ct.q h M : ℝ) ^ (α.1 h)) *
          (∏ h : Fin ct.H, (ul h : ℝ) ^ (α.1 h))) := by
      rw [Fintype.prod_option, hg0]
      rw [← Finset.prod_mul_distrib]
      push_cast
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [hg i]
      by_cases hlt : hh < i
      · simp only [hlt, if_true]; push_cast; rw [mul_pow]
      · simp only [hlt, if_false]
        have h0' : k (some i) = 0 := hz i (not_lt.mp hlt)
        have h0 : α.1 i = 0 := h0'
        simp [h0', h0]
    set N : ℕ := (∏ h : Fin ct.H, ul h ^ (α.1 h)) * y ^ α.2 with hN
    have hid : (Δt : ℝ) * ((ct.q hh M : ℝ) / (ct.b : ℝ) ^ hi *
        (((hasseDeriv n (derivative ct.P)).eval c : ℤ) : ℝ) *
        (Nat.multinomial Finset.univ k : ℝ) * ∏ o, ((g o : ℤ) : ℝ) ^ k o)
        = (N : ℝ) * (ct.fco hh M hi c α * Δt) := by
      rw [hmul, hprod]
      unfold Ctx.fco
      simp only [hN]
      push_cast
      rw [hsumα]
      field_simp
      ring
    rw [hid]
    refine (claim_cauchy_step_dist1_nat_mul N _).trans ?_
    have h1 := hmon α hmem
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have hA1 : (∏ h : Fin ct.H, (ul h : ℝ) ^ (α.1 h)) *
        (∏ h : Fin ct.H, ((ct.R h : ℝ) ^ (α.1 h))⁻¹) ≤ 1 := by
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_le_one₀ (fun _ _ => by positivity)
      intro h _
      have hR : (0 : ℝ) < ct.R h := by exact_mod_cast (by have := hul h; omega : 0 < ct.R h)
      rw [← div_eq_mul_inv, ← div_pow]
      exact pow_le_one₀ (by positivity) ((div_le_one hR).mpr (by exact_mod_cast (hul h).le))
    have hA2 : (y : ℝ) ^ α.2 * (((ct.Y : ℝ) ^ α.2)⁻¹) ≤ 1 := by
      have hY : (0 : ℝ) < ct.Y := by exact_mod_cast (by omega : 0 < ct.Y)
      rw [← div_eq_mul_inv, ← div_pow]
      exact pow_le_one₀ (by positivity) ((div_le_one hY).mpr (by exact_mod_cast hy.le))
    calc (N : ℝ) * H4.dist1 (ct.fco hh M hi c α * Δt) ≤ N * (2 * ct.dco hh α) :=
          mul_le_mul_of_nonneg_left h1 hN0
      _ = 2 * (ct.b : ℝ) ^ (-(4 * ct.wd hh)) *
            (((∏ h : Fin ct.H, (ul h : ℝ) ^ (α.1 h)) * (∏ h : Fin ct.H, ((ct.R h : ℝ) ^ (α.1 h))⁻¹)) *
              ((y : ℝ) ^ α.2 * (((ct.Y : ℝ) ^ α.2)⁻¹))) := by
          unfold Ctx.dco
          simp only [hN]
          push_cast
          ring
      _ ≤ 2 * (ct.b : ℝ) ^ (-(4 * ct.wd hh)) * (1 * 1) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul hA1 hA2 (by positivity) zero_le_one) hpos.le
      _ = _ := by ring

theorem claim_cauchy_step_T (ct : Ctx) (hbpos : 0 < ct.b) (hd1 : ct.P.natDegree ≠ 0)
    (hh : Fin ct.H) (M hi : ℕ) (c : ℤ) (ul : Fin ct.H → ℕ) (hul : ∀ i, ul i < ct.R i)
    (y : ℕ) (hy : y < ct.Y) (Δt : ℤ)
    (hmon : ∀ α ∈ ct.monos hh, H4.dist1 (ct.fco hh M hi c α * Δt) ≤ 2 * ct.dco hh α) :
    H4.dist1 (((Δt * ct.q hh M * (derivative ct.P).eval
        (c + (∑ i : Fin ct.H, (if hh < i then ct.q i M * (ul i : ℤ) else 0)) + (ct.Q : ℤ) * y) : ℤ) : ℝ)
        / (ct.b : ℝ) ^ hi) ≤
      ((ct.d * ct.d ^ (ct.H + 1) : ℕ) : ℝ) * (2 * (ct.b : ℝ) ^ (-(4 * ct.wd hh))) := by
  set g : Option (Fin ct.H) → ℤ := fun o => match o with
    | none => (ct.Q : ℤ) * y
    | some i => if hh < i then ct.q i M * (ul i : ℤ) else 0 with hgdef
  have hg : ∀ i : Fin ct.H, g (some i) = if hh < i then ct.q i M * (ul i : ℤ) else 0 := fun _ => rfl
  have hg0 : g none = (ct.Q : ℤ) * y := rfl
  have hsum : c + (∑ i : Fin ct.H, (if hh < i then ct.q i M * (ul i : ℤ) else 0)) + (ct.Q : ℤ) * y
      = c + ∑ o, g o := by
    rw [Fintype.sum_option, hg0]
    simp only [hg]
    ring
  have hdeg : (derivative ct.P).natDegree < ct.d := natDegree_derivative_lt hd1
  have tay := claim_cauchy_step_taylor (derivative ct.P) ct.d hdeg c g
  have key : (((Δt * ct.q hh M * (derivative ct.P).eval
        (c + (∑ i : Fin ct.H, (if hh < i then ct.q i M * (ul i : ℤ) else 0)) + (ct.Q : ℤ) * y) : ℤ) : ℝ)
        / (ct.b : ℝ) ^ hi) =
      ∑ n ∈ range ct.d, ∑ k ∈ Finset.piAntidiag Finset.univ n, (Δt : ℝ) * ((ct.q hh M : ℝ) / (ct.b : ℝ) ^ hi *
        (((hasseDeriv n (derivative ct.P)).eval c : ℤ) : ℝ) *
        (Nat.multinomial Finset.univ k : ℝ) * ∏ o, ((g o : ℤ) : ℝ) ^ k o) := by
    rw [hsum, tay]
    push_cast
    simp only [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [key]
  have hβ : 0 ≤ 2 * (ct.b : ℝ) ^ (-(4 * ct.wd hh)) := by positivity
  refine (claim_cauchy_step_dist1_sum _ _).trans ?_
  calc ∑ n ∈ range ct.d, H4.dist1 (∑ k ∈ Finset.piAntidiag Finset.univ n, (Δt : ℝ) * ((ct.q hh M : ℝ) / (ct.b : ℝ) ^ hi *
        (((hasseDeriv n (derivative ct.P)).eval c : ℤ) : ℝ) *
        (Nat.multinomial Finset.univ k : ℝ) * ∏ o, ((g o : ℤ) : ℝ) ^ k o))
      ≤ ∑ n ∈ range ct.d, ((ct.d ^ (ct.H + 1) : ℕ) : ℝ) * (2 * (ct.b : ℝ) ^ (-(4 * ct.wd hh))) := by
        refine Finset.sum_le_sum fun n hn => ?_
        rw [Finset.mem_range] at hn
        refine (claim_cauchy_step_dist1_sum _ _).trans ?_
        calc _ ≤ ∑ k ∈ Finset.piAntidiag Finset.univ n, 2 * (ct.b : ℝ) ^ (-(4 * ct.wd hh)) :=
              Finset.sum_le_sum fun k hk =>
                claim_cauchy_step_term ct hbpos hh M hi c ul hul y hy Δt hmon n hn k hk g hg hg0
          _ = ((Finset.piAntidiag Finset.univ n).card : ℝ) * (2 * (ct.b : ℝ) ^ (-(4 * ct.wd hh))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ _ := by
              refine mul_le_mul_of_nonneg_right ?_ hβ
              have hsub : Finset.piAntidiag Finset.univ n ⊆
                  Fintype.piFinset (fun _ : Option (Fin ct.H) => Finset.range ct.d) := by
                intro k hk
                rw [Fintype.mem_piFinset]
                intro o
                rw [Finset.mem_range]
                rw [Finset.mem_piAntidiag] at hk
                have : k o ≤ n := by
                  rw [← hk.1]
                  exact Finset.single_le_sum (f := k) (fun _ _ => Nat.zero_le _) (Finset.mem_univ o)
                omega
              have := Finset.card_le_card hsub
              rw [Fintype.card_piFinset] at this
              simp only [Finset.card_range, Finset.prod_const, Finset.card_univ,
                Fintype.card_option, Fintype.card_fin] at this
              exact_mod_cast this
    _ = _ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring

theorem claim_cauchy_step_num (β : ℝ) (hβ : 2 ≤ β) (ν lo hi p : ℕ) (K s Δ c4 : ℝ)
    (hK : 0 ≤ K) (hs : 0 < s) (hΔ : 0 < Δ) (hc4 : 0 < c4)
    (hlh : (hi : ℝ) - lo ≤ 3 * (s * ν))
    (hp : (p : ℝ) ≤ lo + 4 * Δ * ν)
    (h1 : 2 * c4 ≤ s) (h2 : c4 ≤ 10 * Δ)
    (hl1 : 4 * K ≤ (β ^ ν) ^ c4) (hl2 : 4 ≤ (β ^ ν) ^ Δ) :
    β ^ hi * (K * (2 * β ^ (-(4 * (s * ν))))) + 2 * ((β ^ ν) ^ (-(15 * Δ)) * β ^ p)
      ≤ (β ^ ν) ^ (-c4) * β ^ lo := by
  have hβ1 : (1 : ℝ) ≤ β := by linarith
  have hβ0 : 0 < β := by linarith
  set X : ℝ := β ^ ν with hX
  have hX1 : 1 ≤ X := one_le_pow₀ hβ1
  have hX0 : 0 < X := by positivity
  have hXpow : ∀ t : ℝ, X ^ t = β ^ ((ν : ℝ) * t) := by
    intro t; rw [hX, ← Real.rpow_natCast, ← Real.rpow_mul hβ0.le]
  have hnat : ∀ n : ℕ, β ^ n = β ^ (n : ℝ) := fun n => (Real.rpow_natCast β n).symm
  have hν0 : (0 : ℝ) ≤ ν := Nat.cast_nonneg ν
  have hLs : 0 < β ^ lo := by positivity
  set a : ℝ := X ^ (-c4) with ha
  have ha0 : 0 < a := by positivity
  -- A1
  have A1 : β ^ hi * β ^ (-(4 * (s * ν))) ≤ β ^ lo * X ^ (-s) := by
    rw [hnat hi, hnat lo, hXpow, ← Real.rpow_add hβ0, ← Real.rpow_add hβ0]
    apply Real.rpow_le_rpow_of_exponent_le hβ1
    nlinarith
  have A2 : β ^ p ≤ β ^ lo * X ^ (4 * Δ) := by
    rw [hnat p, hnat lo, hXpow, ← Real.rpow_add hβ0]
    apply Real.rpow_le_rpow_of_exponent_le hβ1
    nlinarith
  have A3 : X ^ (-(15 * Δ)) * X ^ (4 * Δ) = X ^ (-(11 * Δ)) := by
    rw [← Real.rpow_add hX0]; congr 1; ring
  have B1 : X ^ (-s) ≤ a * a := by
    rw [ha, ← Real.rpow_add hX0]
    exact Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have B2 : 4 * K * a ≤ 1 := by
    have : X ^ c4 * a = 1 := by
      rw [ha, ← Real.rpow_add hX0]; simp
    nlinarith
  have B3 : X ^ (-(11 * Δ)) ≤ a * X ^ (-Δ) := by
    rw [ha, ← Real.rpow_add hX0]
    exact Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have B4 : 4 * X ^ (-Δ) ≤ 1 := by
    have : X ^ Δ * X ^ (-Δ) = 1 := by rw [← Real.rpow_add hX0]; simp
    have hpos : 0 < X ^ (-Δ) := by positivity
    nlinarith
  -- first term
  have T1 : β ^ hi * (K * (2 * β ^ (-(4 * (s * ν))))) ≤ (1 / 2) * (a * β ^ lo) := by
    have : β ^ hi * (K * (2 * β ^ (-(4 * (s * ν))))) = 2 * K * (β ^ hi * β ^ (-(4 * (s * ν)))) := by ring
    rw [this]
    calc 2 * K * (β ^ hi * β ^ (-(4 * (s * ν)))) ≤ 2 * K * (β ^ lo * X ^ (-s)) :=
          mul_le_mul_of_nonneg_left A1 (by positivity)
      _ ≤ 2 * K * (β ^ lo * (a * a)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left B1 hLs.le) (by positivity)
      _ = (2 * K * a) * (a * β ^ lo) := by ring
      _ ≤ (1 / 2) * (a * β ^ lo) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          linarith
  have T2 : 2 * (X ^ (-(15 * Δ)) * β ^ p) ≤ (1 / 2) * (a * β ^ lo) := by
    calc 2 * (X ^ (-(15 * Δ)) * β ^ p) ≤ 2 * (X ^ (-(15 * Δ)) * (β ^ lo * X ^ (4 * Δ))) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact mul_le_mul_of_nonneg_left A2 (by positivity)
      _ = 2 * β ^ lo * X ^ (-(11 * Δ)) := by rw [← A3]; ring
      _ ≤ 2 * β ^ lo * (a * X ^ (-Δ)) := mul_le_mul_of_nonneg_left B3 (by positivity)
      _ = (1 / 2) * (a * β ^ lo) * (4 * X ^ (-Δ)) := by ring
      _ ≤ (1 / 2) * (a * β ^ lo) * 1 := mul_le_mul_of_nonneg_left B4 (by positivity)
      _ = _ := by ring
  linarith

theorem claim_cauchy_step_core (b : ℕ) (hb : 2 ≤ b) (lo hi p : ℕ) (hlh : lo ≤ hi) (hhp : hi ≤ p)
    (A A' T E1 E2 : ℤ) (θ τ ε : ℝ) (hθ : 0 ≤ θ)
    (hAA : A' = A + T + (E2 - E1))
    (hT : ∃ j : ℤ, |(T : ℝ) - j * (b : ℝ) ^ hi| ≤ τ)
    (hE1 : ∃ j : ℤ, |(E1 : ℝ) - j * (b : ℝ) ^ p| ≤ ε * (b : ℝ) ^ p)
    (hE2 : ∃ j : ℤ, |(E2 : ℝ) - j * (b : ℝ) ^ p| ≤ ε * (b : ℝ) ^ p)
    (hguard : θ < H4.dist1 ((A : ℝ) / (b : ℝ) ^ lo))
    (hbound : τ + 2 * (ε * (b : ℝ) ^ p) ≤ θ * (b : ℝ) ^ lo) :
    H4.word b lo hi A' = H4.word b lo hi A := by
  obtain ⟨j0, h0⟩ := hT
  obtain ⟨j1, h1⟩ := hE1
  obtain ⟨j2, h2⟩ := hE2
  have hb0 : (0 : ℝ) < (b : ℝ) := by
    have : (2 : ℝ) ≤ b := by exact_mod_cast hb
    linarith
  set δ : ℤ := (T - j0 * (b : ℤ) ^ hi) + (E2 - j2 * (b : ℤ) ^ p) - (E1 - j1 * (b : ℤ) ^ p) with hδdef
  have hδ : |(δ : ℝ)| ≤ θ * (b : ℝ) ^ lo := by
    have hδr : (δ : ℝ) = ((T : ℝ) - j0 * (b : ℝ) ^ hi) + ((E2 : ℝ) - j2 * (b : ℝ) ^ p)
        - ((E1 : ℝ) - j1 * (b : ℝ) ^ p) := by
      simp only [hδdef]; push_cast; ring
    rw [hδr]
    have := abs_add_le ((T : ℝ) - j0 * (b : ℝ) ^ hi + ((E2 : ℝ) - j2 * (b : ℝ) ^ p))
      (-((E1 : ℝ) - j1 * (b : ℝ) ^ p))
    have h3 := abs_add_le ((T : ℝ) - j0 * (b : ℝ) ^ hi) ((E2 : ℝ) - j2 * (b : ℝ) ^ p)
    rw [abs_neg] at this
    have e : (T : ℝ) - j0 * (b : ℝ) ^ hi + ((E2 : ℝ) - j2 * (b : ℝ) ^ p)
        - ((E1 : ℝ) - j1 * (b : ℝ) ^ p) = (T : ℝ) - j0 * (b : ℝ) ^ hi + ((E2 : ℝ) - j2 * (b : ℝ) ^ p)
        + -((E1 : ℝ) - j1 * (b : ℝ) ^ p) := by ring
    rw [e]
    linarith
  set η : ℤ := ⌊θ * (b : ℝ) ^ lo⌋ with hη
  have hηle : (η : ℝ) ≤ θ * (b : ℝ) ^ lo := Int.floor_le _
  have hδη : |δ| ≤ η := by
    apply Int.le_floor.mpr
    push_cast
    exact hδ
  -- guard
  set B : ℤ := (b : ℤ) ^ lo with hB
  have hBpos : (0 : ℤ) < B := by positivity
  have hBr : (B : ℝ) = (b : ℝ) ^ lo := by simp [hB]
  have hBr0 : (0 : ℝ) < B := by exact_mod_cast hBpos
  set r : ℤ := A % B with hr
  set q : ℤ := A / B with hq
  have hAq : A = B * q + r := by
    have := Int.emod_add_mul_ediv A B
    linarith
  have hr0 : 0 ≤ r := Int.emod_nonneg _ hBpos.ne'
  have hrB : r < B := Int.emod_lt_of_pos _ hBpos
  have ht : (A : ℝ) / (b : ℝ) ^ lo = q + (r : ℝ) / B := by
    rw [← hBr, hAq]; push_cast; field_simp
  have hr0r : (0 : ℝ) ≤ r := by exact_mod_cast hr0
  have hrBr : (r : ℝ) < B := by exact_mod_cast hrB
  have d1 : H4.dist1 ((A : ℝ) / (b : ℝ) ^ lo) ≤ (r : ℝ) / B := by
    refine (claim_cauchy_step_dist1_le_sub _ q).trans ?_
    rw [ht]
    have : (q : ℝ) + r / B - q = r / B := by ring
    rw [this, abs_of_nonneg (by positivity)]
  have d2 : H4.dist1 ((A : ℝ) / (b : ℝ) ^ lo) ≤ 1 - (r : ℝ) / B := by
    refine (claim_cauchy_step_dist1_le_sub _ (q + 1)).trans ?_
    rw [ht]
    have : (q : ℝ) + r / B - ((q + 1 : ℤ) : ℝ) = -(1 - r / B) := by push_cast; ring
    rw [this, abs_neg, abs_of_nonneg]
    have : (r : ℝ) / B ≤ 1 := by rw [div_le_one hBr0]; exact hrBr.le
    linarith
  have hg1 : θ * B < r := by
    have := lt_of_lt_of_le hguard d1
    rw [lt_div_iff₀ hBr0] at this
    exact this
  have hg2 : (r : ℝ) < B - θ * B := by
    have := lt_of_lt_of_le hguard d2
    have e : (r : ℝ) / B < 1 - θ := by linarith
    rw [div_lt_iff₀ hBr0] at e
    nlinarith
  have hguard' : η ≤ A % (b : ℤ) ^ lo ∧ A % (b : ℤ) ^ lo < (b : ℤ) ^ lo - η := by
    have e1 : (η : ℝ) < r := by rw [hBr] at hg1; linarith
    have e2 : (r : ℝ) < B - η := by rw [hBr] at hg2 ⊢; linarith
    exact ⟨by exact_mod_cast e1.le, by exact_mod_cast e2⟩
  have hA : A' ≡ A + δ [ZMOD (b : ℤ) ^ hi] := by
    rw [Int.modEq_iff_dvd]
    obtain ⟨e, rfl⟩ : ∃ e, p = hi + e := ⟨p - hi, by omega⟩
    refine ⟨-(j0 + (j2 - j1) * (b : ℤ) ^ e), ?_⟩
    rw [hAA, hδdef, pow_add]
    ring
  exact H4.guarded_word b hb lo hi hlh A A' δ η hguard' hδη hA

theorem claim_cauchy_step_nu (ct : Ctx) (hb : 2 ≤ ct.b) (hd1 : ct.P.natDegree ≠ 0)
    (c4 : ℝ) (hc4 : 0 < c4)
    (hBO : BandsOK ct.P ct.pr ct.ν ct.bd)
    (hΔ : 0 < ct.Δ) (hη0 : 0 < ct.pr.η1) (hη1 : ct.pr.η1 ≤ ct.Δ / 20)
    (hχ0 : 0 < ct.pr.χ) (hχ1 : ct.pr.χ ≤ 1)
    (hc4w : ∀ h : Fin ct.H, 2 * c4 ≤ ct.pr.χ * ct.η h)
    (hc4Δ : c4 ≤ 10 * ct.Δ)
    (hl1 : 4 * ((ct.d * ct.d ^ (ct.H + 1) : ℕ) : ℝ) ≤ ((ct.b : ℝ) ^ ct.ν) ^ c4)
    (hl2 : 4 ≤ ((ct.b : ℝ) ^ ct.ν) ^ ct.Δ)
    (hl3 : 2 ≤ ((ct.b : ℝ) ^ ct.ν) ^ (ct.Δ / 20))
    (E6 : ∀ x : ℤ, 0 ≤ x → x < 4 * (ct.Xn : ℤ) → ∀ M ∈ ct.Mset, ct.W 1 x M ≠ 0 →
      ∀ h : Fin ct.H, ∀ (u : Fin ct.H → ℤ) (y : ℤ),
        (∀ i, (|u i| : ℝ) ≤ ((ct.b : ℝ) ^ ct.ν) ^ (ct.Δ / 10)) →
        (|y| : ℝ) ≤ ((ct.b : ℝ) ^ ct.ν) ^ (ct.Δ / 10) →
        let z : ℤ := x + ∑ i : Fin ct.H, (if i = h then 0 else ct.q i M * u i)
          + (ct.Q : ℤ) * y
        H4.dist1 (((ct.P.eval (z + ct.q h M * u h) - ct.P.eval z
            - ct.q h M * u h * (derivative ct.P).eval z : ℤ) : ℝ) / (ct.b : ℝ) ^ (ct.bd.p h))
          ≤ ((ct.b : ℝ) ^ ct.ν) ^ (-(15 * ct.Δ))) :
    ∀ x : ℤ, 0 ≤ x → x < 4 * (ct.Xn : ℤ) → ∀ M ∈ ct.Mset, ct.W 1 x M ≠ 0 →
      ∀ (hh : Fin ct.H) (lo hi : ℕ), ct.bd.bot hh ≤ lo → hi ≤ ct.bd.top hh →
        ct.wd hh ≤ (hi : ℝ) - lo → (hi : ℝ) - lo ≤ 3 * ct.wd hh →
      ∀ (v : Fin ct.H → ℤ), (∀ i, (|v i| : ℝ) ≤ ((ct.b : ℝ) ^ ct.ν) ^ (ct.Δ / 20)) →
      ∀ (uh : ℤ), (|uh| : ℝ) ≤ ((ct.b : ℝ) ^ ct.ν) ^ (ct.Δ / 20) →
      ∀ (ul : Fin ct.H → ℕ), (∀ i, ul i < ct.R i) → ∀ y < ct.Y,
      ∀ Δt : ℤ, |Δt| < ct.G hh →
        let c : ℤ := x + ∑ i : Fin ct.H, (if i < hh then ct.q i M * v i else 0)
        let n : ℤ := c + ct.q hh M * uh
          + ∑ i : Fin ct.H, (if hh < i then ct.q i M * (ul i : ℤ) else 0)
          + (ct.Q : ℤ) * y
        (∀ α ∈ ct.monos hh, H4.dist1 (ct.fco hh M hi c α * Δt) ≤ 2 * ct.dco hh α) →
        ((ct.b : ℝ) ^ ct.ν) ^ (-c4) < H4.dist1 (((ct.P.eval n : ℤ) : ℝ) / (ct.b : ℝ) ^ lo) →
        H4.word ct.b lo hi (ct.P.eval (n + ct.q hh M * Δt)) = H4.word ct.b lo hi (ct.P.eval n) := by
  intro x hx0 hx1 M hM hW hh lo hi hlo hhi hw1 hw2 v hv uh huh ul hul y hy Δt hΔt c n hmon hguard
  have hbpos : 0 < ct.b := by omega
  have hbR : (1 : ℝ) < ct.b := by exact_mod_cast hb
  set X : ℝ := (ct.b : ℝ) ^ ct.ν with hXdef
  have hX1 : 1 ≤ X := one_le_pow₀ hbR.le
  have hX0 : 0 < X := by linarith
  have hXr : ct.Xr = X := rfl
  -- radius bounds
  have hηle : ∀ h : ℕ, ct.η h ≤ ct.pr.η1 := by
    intro h
    unfold Ctx.η
    have : ct.pr.χ ^ (2 * h) ≤ 1 := pow_le_one₀ hχ0.le hχ1
    nlinarith
  have hηpos : ∀ h : ℕ, 0 < ct.η h := by
    intro h; unfold Ctx.η; positivity
  have hRle : ∀ h : ℕ, (ct.R h : ℝ) ≤ X ^ (ct.Δ / 20) := by
    intro h
    unfold Ctx.R
    calc ((⌊ct.Xr ^ ct.η h⌋₊ : ℕ) : ℝ) ≤ ct.Xr ^ ct.η h := Nat.floor_le (Real.rpow_nonneg hX0.le _)
      _ ≤ X ^ (ct.Δ / 20) := by
          rw [hXr]
          exact Real.rpow_le_rpow_of_exponent_le hX1 ((hηle h).trans hη1)
  have hGle : (ct.G hh : ℝ) ≤ X ^ (ct.Δ / 20) := by
    unfold Ctx.G
    calc ((⌊ct.Xr ^ (ct.η hh / 2)⌋₊ : ℕ) : ℝ) ≤ ct.Xr ^ (ct.η hh / 2) := Nat.floor_le (Real.rpow_nonneg hX0.le _)
      _ ≤ X ^ (ct.Δ / 20) := by
          rw [hXr]
          have := hηle hh
          have := hηpos hh
          exact Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have hXΔ : X ^ (ct.Δ / 20) ≤ X ^ (ct.Δ / 10) :=
    Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have hXΔ2 : X ^ (ct.Δ / 10) = X ^ (ct.Δ / 20) * X ^ (ct.Δ / 20) := by
    rw [← Real.rpow_add hX0]; congr 1; ring
  have hΔt' : (|(Δt : ℝ)|) ≤ X ^ (ct.Δ / 20) := by
    have : (|Δt| : ℤ) < (ct.G hh : ℤ) := hΔt
    have h2 : ((|Δt| : ℤ) : ℝ) < ((ct.G hh : ℤ) : ℝ) := by exact_mod_cast this
    push_cast at h2
    linarith
  -- the coordinate vectors
  set u0 : Fin ct.H → ℤ := fun i => if i < hh then v i else (ul i : ℤ) with hu0
  have hu0b : ∀ i, (|u0 i| : ℝ) ≤ X ^ (ct.Δ / 10) := by
    intro i
    simp only [hu0]
    split_ifs with h
    · exact (hv i).trans hXΔ
    · have : (ul i : ℝ) ≤ X ^ (ct.Δ / 20) := ((by exact_mod_cast (hul i).le : (ul i : ℝ) ≤ ct.R i)).trans (hRle i)
      push_cast
      rw [abs_of_nonneg (Nat.cast_nonneg _)]
      exact this.trans hXΔ
  have hub : ∀ w : ℤ, (|w| : ℝ) ≤ X ^ (ct.Δ / 10) →
      ∀ i, (|(Function.update u0 hh w) i| : ℝ) ≤ X ^ (ct.Δ / 10) := by
    intro w hw i
    by_cases hi' : i = hh
    · subst hi'; simpa using hw
    · rw [Function.update_of_ne hi']; exact hu0b i
  have hyb : (|(y : ℤ)| : ℝ) ≤ X ^ (ct.Δ / 10) := by
    have : (y : ℝ) ≤ X ^ (ct.Δ / 20) :=
      ((by exact_mod_cast hy.le : (y : ℝ) ≤ ct.Y)).trans (hRle ct.H)
    push_cast
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact this.trans hXΔ
  have hw1b : (|uh| : ℝ) ≤ X ^ (ct.Δ / 10) := huh.trans hXΔ
  have hw2b : (|uh + Δt| : ℝ) ≤ X ^ (ct.Δ / 10) := by
    push_cast
    calc |(uh : ℝ) + Δt| ≤ |(uh : ℝ)| + |(Δt : ℝ)| := abs_add_le _ _
      _ ≤ X ^ (ct.Δ / 20) + X ^ (ct.Δ / 20) := add_le_add huh hΔt'
      _ ≤ X ^ (ct.Δ / 20) * X ^ (ct.Δ / 20) := by nlinarith
      _ = X ^ (ct.Δ / 10) := hXΔ2.symm
  -- z0
  set S2 : ℤ := ∑ i : Fin ct.H, (if hh < i then ct.q i M * (ul i : ℤ) else 0) with hS2
  set z0 : ℤ := c + S2 + (ct.Q : ℤ) * y with hz0
  have hcdef : c = x + ∑ i : Fin ct.H, (if i < hh then ct.q i M * v i else 0) := rfl
  have hndef : n = c + ct.q hh M * uh + S2 + (ct.Q : ℤ) * y := rfl
  have hzeq : ∀ w : ℤ, x + ∑ i : Fin ct.H, (if i = hh then 0 else ct.q i M * (Function.update u0 hh w) i)
      + (ct.Q : ℤ) * y = z0 := by
    intro w
    have hterm : ∀ i : Fin ct.H, (if i = hh then 0 else ct.q i M * (Function.update u0 hh w) i)
        = (if i < hh then ct.q i M * v i else 0) + (if hh < i then ct.q i M * (ul i : ℤ) else 0) := by
      intro i
      by_cases hih : i = hh
      · subst hih; simp
      · rw [if_neg hih, Function.update_of_ne hih]
        rcases lt_or_gt_of_ne hih with hlt | hgt
        · simp [hu0, hlt, not_lt.mpr hlt.le]
        · simp [hu0, hgt, not_lt.mpr hgt.le]
    simp only [hterm, Finset.sum_add_distrib]
    rw [hz0, hcdef, hS2]
    ring
  have hnz : n = z0 + ct.q hh M * uh := by rw [hndef, hz0]; ring
  -- eq (6) twice
  have e1 : H4.dist1 (((ct.P.eval (z0 + ct.q hh M * uh) - ct.P.eval z0
      - ct.q hh M * uh * (derivative ct.P).eval z0 : ℤ) : ℝ) / (ct.b : ℝ) ^ (ct.bd.p hh))
      ≤ X ^ (-(15 * ct.Δ)) := by
    have := E6 x hx0 hx1 M hM hW hh (Function.update u0 hh uh) (y : ℤ) (hub uh hw1b) hyb
    simp only [hzeq, Function.update_self] at this
    exact this
  have e2 : H4.dist1 (((ct.P.eval (z0 + ct.q hh M * (uh + Δt)) - ct.P.eval z0
      - ct.q hh M * (uh + Δt) * (derivative ct.P).eval z0 : ℤ) : ℝ) / (ct.b : ℝ) ^ (ct.bd.p hh))
      ≤ X ^ (-(15 * ct.Δ)) := by
    have := E6 x hx0 hx1 M hM hW hh (Function.update u0 hh (uh + Δt)) (y : ℤ) (hub (uh + Δt) (by push_cast; exact hw2b)) hyb
    simp only [hzeq, Function.update_self] at this
    exact this
  -- the linear term
  have hTb := claim_cauchy_step_T ct hbpos hd1 hh M hi c ul hul y hy Δt hmon
  -- bands
  obtain ⟨hH1, hb0', htop, hcont, hall⟩ := hBO
  obtain ⟨hlen1, hlen2, htp, hpb, -⟩ := hall hh.val hh.isLt
  have hΔd : Dl ct.P.natDegree ct.pr = ct.Δ := rfl
  rw [hΔd] at hpb
  have hwpos : 0 < ct.pr.χ * ct.η hh := mul_pos hχ0 (hηpos hh)
  have hwd : ct.wd hh = (ct.pr.χ * ct.η hh) * ct.ν := rfl
  have hlohi : lo ≤ hi := by
    have h0 : (0 : ℝ) ≤ ct.wd hh := by rw [hwd]; positivity
    have : (lo : ℝ) ≤ hi := by linarith
    exact_mod_cast this
  have hhp : hi ≤ ct.bd.p hh := hhi.trans htp
  have hpR : ((ct.bd.p hh : ℕ) : ℝ) ≤ lo + 4 * ct.Δ * ct.ν := by
    have : (ct.bd.bot hh : ℝ) ≤ lo := by exact_mod_cast hlo
    linarith
  have hnum := claim_cauchy_step_num (ct.b : ℝ) (by exact_mod_cast hb) ct.ν lo hi (ct.bd.p hh)
    ((ct.d * ct.d ^ (ct.H + 1) : ℕ) : ℝ) (ct.pr.χ * ct.η hh) ct.Δ c4 (Nat.cast_nonneg _) hwpos hΔ hc4
    (by rw [← hwd]; exact hw2) hpR (hc4w hh) hc4Δ hl1 hl2
  rw [← hwd] at hnum
  -- apply core
  have hbpR : (0 : ℝ) < (ct.b : ℝ) ^ hi := by positivity
  have hbpR2 : (0 : ℝ) < (ct.b : ℝ) ^ (ct.bd.p hh) := by positivity
  have hTe : (Δt * ct.q hh M * (derivative ct.P).eval z0 : ℤ) = Δt * ct.q hh M *
      (derivative ct.P).eval (c + S2 + (ct.Q : ℤ) * y) := rfl
  refine claim_cauchy_step_core ct.b hb lo hi (ct.bd.p hh) hlohi hhp
    (ct.P.eval n) (ct.P.eval (n + ct.q hh M * Δt))
    (Δt * ct.q hh M * (derivative ct.P).eval z0)
    (ct.P.eval (z0 + ct.q hh M * uh) - ct.P.eval z0 - ct.q hh M * uh * (derivative ct.P).eval z0)
    (ct.P.eval (z0 + ct.q hh M * (uh + Δt)) - ct.P.eval z0
      - ct.q hh M * (uh + Δt) * (derivative ct.P).eval z0)
    (X ^ (-c4)) ((ct.b : ℝ) ^ hi * (((ct.d * ct.d ^ (ct.H + 1) : ℕ) : ℝ) *
      (2 * (ct.b : ℝ) ^ (-(4 * ct.wd hh))))) (X ^ (-(15 * ct.Δ))) (by positivity) ?_ ?_ ?_ ?_ hguard hnum
  · have : n + ct.q hh M * Δt = z0 + ct.q hh M * (uh + Δt) := by rw [hnz]; ring
    rw [this, hnz]; ring
  · obtain ⟨j, hj⟩ := claim_cauchy_step_dist1_exists _ _ hTb
    refine ⟨j, ?_⟩
    have : ((Δt * ct.q hh M * (derivative ct.P).eval z0 : ℤ) : ℝ) - j * (ct.b : ℝ) ^ hi =
        ((((Δt * ct.q hh M * (derivative ct.P).eval (c + S2 + (ct.Q : ℤ) * y) : ℤ) : ℝ) /
          (ct.b : ℝ) ^ hi) - j) * (ct.b : ℝ) ^ hi := by
      rw [hTe]; field_simp
    rw [this, abs_mul, abs_of_pos hbpR]
    have h := mul_le_mul_of_nonneg_right hj hbpR.le
    linarith
  · obtain ⟨j, hj⟩ := claim_cauchy_step_dist1_exists _ _ e1
    refine ⟨j, ?_⟩
    have : (((ct.P.eval (z0 + ct.q hh M * uh) - ct.P.eval z0
      - ct.q hh M * uh * (derivative ct.P).eval z0 : ℤ)) : ℝ) - j * (ct.b : ℝ) ^ (ct.bd.p hh) =
        (((ct.P.eval (z0 + ct.q hh M * uh) - ct.P.eval z0
      - ct.q hh M * uh * (derivative ct.P).eval z0 : ℤ) : ℝ) / (ct.b : ℝ) ^ (ct.bd.p hh) - j)
        * (ct.b : ℝ) ^ (ct.bd.p hh) := by field_simp
    rw [this, abs_mul, abs_of_pos hbpR2]
    exact mul_le_mul_of_nonneg_right hj hbpR2.le
  · obtain ⟨j, hj⟩ := claim_cauchy_step_dist1_exists _ _ e2
    refine ⟨j, ?_⟩
    have : (((ct.P.eval (z0 + ct.q hh M * (uh + Δt)) - ct.P.eval z0
      - ct.q hh M * (uh + Δt) * (derivative ct.P).eval z0 : ℤ)) : ℝ) - j * (ct.b : ℝ) ^ (ct.bd.p hh) =
        (((ct.P.eval (z0 + ct.q hh M * (uh + Δt)) - ct.P.eval z0
      - ct.q hh M * (uh + Δt) * (derivative ct.P).eval z0 : ℤ) : ℝ) / (ct.b : ℝ) ^ (ct.bd.p hh) - j)
        * (ct.b : ℝ) ^ (ct.bd.p hh) := by field_simp
    rw [this, abs_mul, abs_of_pos hbpR2]
    exact mul_le_mul_of_nonneg_right hj hbpR2.le

theorem claim_cauchy_step_large (b : ℕ) (hb : 2 ≤ b) (c B : ℝ) (hc : 0 < c) :
    ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → B ≤ ((b : ℝ) ^ ν) ^ c := by
  have hβ1 : (1 : ℝ) < b := by exact_mod_cast hb
  have hβ0 : (0 : ℝ) < b := by linarith
  have h1 : 1 < (b : ℝ) ^ c := Real.one_lt_rpow hβ1 hc
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt B h1
  refine ⟨n, fun ν hν => ?_⟩
  have : ((b : ℝ) ^ ν) ^ c = ((b : ℝ) ^ c) ^ ν := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hβ0.le, mul_comm, Real.rpow_mul hβ0.le,
      Real.rpow_natCast]
  rw [this]
  exact hn.le.trans (pow_le_pow_right₀ h1.le hν)

theorem claim_cauchy_step_Hbound (P : ℤ[X]) (pr : Prm) (ν : ℕ) (bd : Bands)
    (hBO : BandsOK P pr ν bd) (hν : 1 ≤ ν) (hΔ : 0 < Dl P.natDegree pr) :
    (bd.H : ℝ) ≤ 4 * (P.natDegree + pr.CP) / Dl P.natDegree pr := by
  obtain ⟨hH1, hb0, htop, hcont, hall⟩ := hBO
  have hν0 : (0 : ℝ) < ν := by exact_mod_cast hν
  have ind : ∀ h, h < bd.H → (bd.bot 0 : ℝ) + h * (Dl P.natDegree pr * ν / 4) ≤ bd.bot h := by
    intro h
    induction h with
    | zero => intro _; simp
    | succ h ih =>
      intro hh
      have h1 := ih (by omega)
      have h2 := (hall h (by omega)).1
      have h3 : (bd.top h : ℝ) = bd.bot (h + 1) := by exact_mod_cast hcont h hh
      push_cast
      linarith
  have hlast := ind (bd.H - 1) (by omega)
  have h2 := (hall (bd.H - 1) (by omega)).1
  have hHc : ((bd.H - 1 : ℕ) : ℝ) + 1 = bd.H := by
    have : 1 ≤ bd.H := hH1
    rw [Nat.cast_sub this]; push_cast; ring
  have hT : (bd.top (bd.H - 1) : ℝ) = P.natDegree * ν + pr.CP := by
    rw [htop]; push_cast; ring
  have hb0' : (0 : ℝ) ≤ bd.bot 0 := Nat.cast_nonneg _
  have hkey : (bd.H : ℝ) * (Dl P.natDegree pr * ν / 4) ≤ P.natDegree * ν + pr.CP := by
    rw [← hHc]; nlinarith
  rw [le_div_iff₀ hΔ]
  have hν1 : (1 : ℝ) ≤ ν := by exact_mod_cast hν
  have hCP0 : (0 : ℝ) ≤ pr.CP := Nat.cast_nonneg _
  have : (P.natDegree * ν + pr.CP : ℝ) ≤ (P.natDegree + pr.CP) * ν := by nlinarith
  nlinarith [mul_pos hΔ hν0]

theorem claim_cauchy_step_proof (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : 3 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) :
    Regime b P (fun pr => ForBands b P pr (fun cts => ∃ c40 : ℝ, 0 < c40 ∧ ∀ c4 : ℝ, 0 < c4 →
      c4 < c40 → ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
      ∀ x : ℤ, 0 ≤ x → x < 4 * ((cts ν).Xn : ℤ) → ∀ M ∈ (cts ν).Mset, (cts ν).W 1 x M ≠ 0 →
      ∀ (hh : Fin (cts ν).H) (lo hi : ℕ), (cts ν).bd.bot hh ≤ lo → hi ≤ (cts ν).bd.top hh →
        (cts ν).wd hh ≤ (hi : ℝ) - lo → (hi : ℝ) - lo ≤ 3 * (cts ν).wd hh →
      ∀ (v : Fin (cts ν).H → ℤ), (∀ i, (|v i| : ℝ) ≤ ((b : ℝ) ^ ν) ^ ((cts ν).Δ / 20)) →
      ∀ (uh : ℤ), (|uh| : ℝ) ≤ ((b : ℝ) ^ ν) ^ ((cts ν).Δ / 20) →
      ∀ (ul : Fin (cts ν).H → ℕ), (∀ i, ul i < (cts ν).R i) → ∀ y < (cts ν).Y,
      ∀ Δt : ℤ, |Δt| < (cts ν).G hh →
        let c : ℤ := x + ∑ i : Fin (cts ν).H, (if i < hh then (cts ν).q i M * v i else 0)
        let n : ℤ := c + (cts ν).q hh M * uh
          + ∑ i : Fin (cts ν).H, (if hh < i then (cts ν).q i M * (ul i : ℤ) else 0)
          + ((cts ν).Q : ℤ) * y
        (∀ α ∈ (cts ν).monos hh, dist1 ((cts ν).fco hh M hi c α * Δt) ≤ 2 * (cts ν).dco hh α) →
        ((b : ℝ) ^ ν) ^ (-c4) < dist1 (((P.eval n : ℤ) : ℝ) / (b : ℝ) ^ lo) →
        H4.word b lo hi (P.eval (n + (cts ν).q hh M * Δt)) = H4.word b lo hi (P.eval n))) := by
  intro m E hE a0 c0 l' ha1 ha2 hc0 hs CP hCP
  obtain ⟨k0, hk⟩ := claim_eq6 b hb P hd hlead m E hE a0 c0 l' ha1 ha2 hc0 hs CP hCP
  refine ⟨k0, fun k hk0 hl => ?_⟩
  obtain ⟨η0, hη0, H⟩ := hk k hk0 hl
  have hm : 1 ≤ m := hE.1
  have hlam : 0 < lam P.natDegree := by
    unfold lam
    have : (3 : ℝ) ≤ P.natDegree := by exact_mod_cast hd
    positivity
  set Δ0 : ℝ := 2 * lam P.natDegree / (m : ℝ) ^ k with hΔ0
  have hΔ0pos : 0 < Δ0 := by
    have : (0 : ℝ) < m := by exact_mod_cast hm
    positivity
  refine ⟨min η0 (Δ0 / 20), lt_min hη0 (by positivity), fun η1 hη1pos hη1lt => ?_⟩
  obtain ⟨χ0, hχ0, G⟩ := H η1 hη1pos (lt_of_lt_of_le hη1lt (min_le_left _ _))
  have hη1Δ : η1 ≤ Δ0 / 20 := (hη1lt.trans_le (min_le_right _ _)).le
  refine ⟨min χ0 1, lt_min hχ0 one_pos, fun χ hχpos hχlt => ?_⟩
  have eq6 := G χ hχpos (lt_of_lt_of_le hχlt (min_le_left _ _))
  have hχ1 : χ ≤ 1 := (hχlt.trans_le (min_le_right _ _)).le
  set pr : Prm := ⟨m, E, a0, k, CP, η1, χ⟩ with hpr
  have hDl : Dl P.natDegree pr = Δ0 := rfl
  intro ν1 bands hB
  obtain ⟨ν6, h6⟩ := eq6 ν1 bands hB
  set C0 : ℕ := ⌈4 * ((P.natDegree : ℝ) + CP) / Δ0⌉₊ with hC0
  have hHb : ∀ ν, max ν1 1 ≤ ν → (bands ν).H ≤ C0 := by
    intro ν hν
    have := claim_cauchy_step_Hbound P pr ν (bands ν) (hB ν (le_trans (le_max_left _ _) hν))
      (le_trans (le_max_right _ _) hν) (by rw [hDl]; exact hΔ0pos)
    rw [hDl] at this
    have h2 : (4 * ((P.natDegree : ℝ) + CP) / Δ0) ≤ C0 := Nat.le_ceil _
    exact_mod_cast this.trans h2
  set c40 : ℝ := χ ^ (2 * C0 + 1) * η1 / 2 with hc40
  have hc40pos : 0 < c40 := by positivity
  refine ⟨c40, hc40pos, fun c4 hc4 hc4lt => ?_⟩
  set d : ℕ := P.natDegree with hdd
  obtain ⟨n1, hn1⟩ := claim_cauchy_step_large b hb c4 (4 * ((d * d ^ (C0 + 1) : ℕ) : ℝ)) hc4
  obtain ⟨n2, hn2⟩ := claim_cauchy_step_large b hb Δ0 4 hΔ0pos
  obtain ⟨n3, hn3⟩ := claim_cauchy_step_large b hb (Δ0 / 20) 2 (by positivity)
  refine ⟨max (max ν1 ν6) (max 1 (max n1 (max n2 n3))), fun ν hν => ?_⟩
  have hν1 : ν1 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hν
  have hν6 : ν6 ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hν
  have hν01 : 1 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν
  have hνn1 : n1 ≤ ν := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hν
  have hνn2 : n2 ≤ ν := le_trans (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_max_right _ _)) (le_max_right _ _)) hν
  have hνn3 : n3 ≤ ν := le_trans (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
    (le_max_right _ _)) (le_max_right _ _)) hν
  have hHν : (bands ν).H ≤ C0 := hHb ν (max_le hν1 hν01)
  have hd0 : 1 ≤ d := by omega
  have hKmono : (d * d ^ ((bands ν).H + 1) : ℕ) ≤ d * d ^ (C0 + 1) :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hd0 (by omega))
  have hKR : (((d * d ^ ((bands ν).H + 1) : ℕ)) : ℝ) ≤ ((d * d ^ (C0 + 1) : ℕ) : ℝ) := by
    exact_mod_cast hKmono
  have hc40le : c40 ≤ η1 / 2 := by
    have : χ ^ (2 * C0 + 1) ≤ 1 := pow_le_one₀ hχpos.le hχ1
    rw [hc40]; nlinarith
  refine claim_cauchy_step_nu (⟨b, P, pr, ν, bands ν⟩ : Ctx) hb (by show P.natDegree ≠ 0; omega) c4 hc4 (hB ν hν1)
    ?_ hη1pos ?_ hχpos hχ1 ?_ ?_ ?_ ?_ ?_ (h6 ν hν6)
  · show 0 < Dl P.natDegree pr
    rw [hDl]; exact hΔ0pos
  · show η1 ≤ Dl P.natDegree pr / 20
    rw [hDl]; exact hη1Δ
  · intro h
    show 2 * c4 ≤ χ * (χ ^ (2 * (h : ℕ)) * η1)
    have hhC : (h : ℕ) ≤ C0 := le_trans (Nat.le_of_lt h.isLt) hHν
    have h1 : χ ^ (2 * C0 + 1) ≤ χ ^ (2 * (h : ℕ) + 1) :=
      pow_le_pow_of_le_one hχpos.le hχ1 (by omega)
    have : χ * (χ ^ (2 * (h : ℕ)) * η1) = χ ^ (2 * (h : ℕ) + 1) * η1 := by ring
    rw [this]
    have := mul_le_mul_of_nonneg_right h1 hη1pos.le
    rw [hc40] at hc4lt
    linarith
  · show c4 ≤ 10 * Dl P.natDegree pr
    rw [hDl]; linarith
  · show 4 * (((d * d ^ ((bands ν).H + 1) : ℕ) : ℝ)) ≤ ((b : ℝ) ^ ν) ^ c4
    have := hn1 ν hνn1
    linarith
  · show 4 ≤ ((b : ℝ) ^ ν) ^ (Dl P.natDegree pr)
    rw [hDl]; exact hn2 ν hνn2
  · show 2 ≤ ((b : ℝ) ^ ν) ^ (Dl P.natDegree pr / 20)
    rw [hDl]; exact hn3 ν hνn3

example : type_of% @claim_cauchy_step_proof = type_of% @claim_cauchy_step := rfl

end

end H4.Int
