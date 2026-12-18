import Mathlib
import DigitSums.H4.IntPairQuadSkeleton
import DigitSums.H4.IntQC_stability
import DigitSums.H4.IntPC_stability

/-!
# Q8010b-IntPQ: `claimPQ_stability` (PR l.42, INT §5 stability, pair, `d = 2`)

At `d = 2` every slot has `r ≥ 2`, and for every label `k` the polynomial `P(kx)` has degree
`≤ 2`, so `φ^{(k)}_τ(x, M) = M^r (P(k·))_{r+j}(x)/b^D` does not depend on `x`: the pair weight
`W(x, M, k₁, k₂) = W(0, M, k₁, k₂)` for every `x`.  Hence `|W_ext(x + S) - W_ext(x)|` is
`W(0, M, k₁, k₂)` exactly when one of `x, x + S` lies in `[0, 4bX)` and the other does not, which
forces `x` into two strips of width `2|S|`; so the `x`-sum is `≤ 4|S| W(0, M, k₁, k₂)`.
`|S| ≤ (2H + 1) X^{.91}` (`q_h ≤ X^{3λ} 2X^{.05}`, `Q ≤ X^{.9}`, `|u|, |y| ≤ X^{Δ/10}`,
`H ≤ 32/Δ` from the pair top `⌈2(1+t)ν⌉ + C_P`), and
`∑_{k₁,k₂,M} W(0,·)/(Z · 4bX · #M · K²) = mass/(4bX) ≤ (1 + C)/(4bX)` by `claimPQ_mass`.
Result: `≤ (64/Δ + 1)(1 + C) X^{-.09}`.

Proved: `claimPQ_stability_of (hmass : claimPQ_mass) : claimPQ_stability`.
-/

open Finset Polynomial
open scoped Classical
set_option linter.unusedVariables false

namespace H4.IntPQ

open H4.Int H4.IntP
open H4.IntQ (muQ BexQ)

noncomputable section

lemma claimPQ_stability_hasse_const (Q : ℤ[X]) (hQ : Q.natDegree ≤ 2) (n : ℕ) (hn : 2 ≤ n)
    (x x' : ℤ) : (hasseDeriv n Q).eval x = (hasseDeriv n Q).eval x' := by
  have h0 : (hasseDeriv n Q).natDegree = 0 := by rw [natDegree_hasseDeriv]; omega
  rw [eq_C_of_natDegree_eq_zero h0]
  simp

lemma claimPQ_stability_Pk_deg (P : ℤ[X]) (hd : P.natDegree = 2) (k : ℕ) :
    (Pk P k).natDegree ≤ 2 := by
  unfold Pk
  refine (natDegree_comp_le).trans ?_
  rw [hd]
  have : (Polynomial.C (k : ℤ) * Polynomial.X).natDegree ≤ 1 :=
    (natDegree_C_mul_le _ _).trans natDegree_X_le
  omega

lemma claimPQ_stability_W_const (pc : PCtx) (hd : pc.P.natDegree = 2) (x x' : ℤ)
    (M k1 k2 : ℕ) : Q2.W pc 1 x M k1 k2 = Q2.W pc 1 x' M k1 k2 := by
  unfold Q2.W
  refine Finset.prod_congr rfl fun τ hτ => ?_
  have hs : τ ∈ pc.base.slots := (Finset.mem_filter.1 hτ).1
  have h2 := ((H4.Int.claim_stability_mem_slots pc.base τ).1 hs).1
  have hq1 : (pc.lab k1).P.natDegree ≤ 2 := claimPQ_stability_Pk_deg pc.P hd k1
  have hq2 : (pc.lab k2).P.natDegree ≤ 2 := claimPQ_stability_Pk_deg pc.P hd k2
  unfold H4.Int.Ctx.phi
  rw [claimPQ_stability_hasse_const (pc.lab k1).P hq1 _ (by omega) x x',
    claimPQ_stability_hasse_const (pc.lab k2).P hq2 _ (by omega) x x']

lemma claimPQ_stability_W_nonneg (pc : PCtx) (x : ℤ) (M k1 k2 : ℕ) :
    0 ≤ Q2.W pc 1 x M k1 k2 := by
  unfold Q2.W
  refine Finset.prod_nonneg fun τ _ => ?_
  have : 0 ≤ 1 * pc.base.sig τ := by unfold Ctx.sig Ctx.Xr; positivity
  unfold ptent
  exact mul_nonneg (mul_nonneg (inv_nonneg.2 this) (le_max_left _ _))
    (mul_nonneg (inv_nonneg.2 this) (le_max_left _ _))

lemma claimPQ_stability_point (pc : PCtx) (hd : pc.P.natDegree = 2) (M k1 k2 : ℕ) (S x : ℤ) :
    |Q2.Wext pc 1 (x + S) M k1 k2 - Q2.Wext pc 1 x M k1 k2| ≤
      if x ∈ (Finset.Ico (-|S|) |S| ∪ Finset.Ico ((pc.xN : ℤ) - |S|) ((pc.xN : ℤ) + |S|))
      then Q2.W pc 1 0 M k1 k2 else 0 := by
  have e1 : Q2.W pc 1 (x + S) M k1 k2 = Q2.W pc 1 0 M k1 k2 :=
    claimPQ_stability_W_const pc hd _ _ M k1 k2
  have e2 : Q2.W pc 1 x M k1 k2 = Q2.W pc 1 0 M k1 k2 :=
    claimPQ_stability_W_const pc hd _ _ M k1 k2
  have hw := claimPQ_stability_W_nonneg pc 0 M k1 k2
  unfold Q2.Wext
  rw [e1, e2]
  by_cases h1 : 0 ≤ x + S ∧ x + S < (pc.xN : ℤ) <;>
    by_cases h2 : 0 ≤ x ∧ x < (pc.xN : ℤ)
  · rw [if_pos h1, if_pos h2, sub_self, abs_zero]
    split_ifs <;> linarith
  · rw [if_pos h1, if_neg h2, sub_zero, abs_of_nonneg hw, if_pos]
    simp only [Finset.mem_union, Finset.mem_Ico]
    rcases abs_cases S with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> omega
  · rw [if_neg h1, if_pos h2, zero_sub, abs_neg, abs_of_nonneg hw, if_pos]
    simp only [Finset.mem_union, Finset.mem_Ico]
    rcases abs_cases S with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> omega
  · rw [if_neg h1, if_neg h2, sub_zero, abs_zero]
    split_ifs <;> linarith

lemma claimPQ_stability_perM (pc : PCtx) (hd : pc.P.natDegree = 2) (M k1 k2 : ℕ) (S : ℤ) :
    ∑ x ∈ Finset.Ico (-(pc.Xn : ℤ)) (pc.xN + pc.Xn),
        |Q2.Wext pc 1 (x + S) M k1 k2 - Q2.Wext pc 1 x M k1 k2|
      ≤ 4 * |(S : ℝ)| * Q2.W pc 1 0 M k1 k2 := by
  have hw := claimPQ_stability_W_nonneg pc 0 M k1 k2
  set T := Finset.Ico (-|S|) |S| ∪ Finset.Ico ((pc.xN : ℤ) - |S|) ((pc.xN : ℤ) + |S|) with hT
  set I := Finset.Ico (-(pc.Xn : ℤ)) (pc.xN + pc.Xn) with hI
  calc ∑ x ∈ I, |Q2.Wext pc 1 (x + S) M k1 k2 - Q2.Wext pc 1 x M k1 k2|
      ≤ ∑ x ∈ I, (if x ∈ T then Q2.W pc 1 0 M k1 k2 else 0) :=
        Finset.sum_le_sum fun x _ => claimPQ_stability_point pc hd M k1 k2 S x
    _ = ∑ x ∈ I.filter (· ∈ T), Q2.W pc 1 0 M k1 k2 := by rw [Finset.sum_filter]
    _ = ((I.filter (· ∈ T)).card : ℝ) * Q2.W pc 1 0 M k1 k2 := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (T.card : ℝ) * Q2.W pc 1 0 M k1 k2 := by
        refine mul_le_mul_of_nonneg_right ?_ hw
        have : (I.filter (· ∈ T)).card ≤ T.card := by
          refine Finset.card_le_card fun x hx => (Finset.mem_filter.1 hx).2
        exact_mod_cast this
    _ ≤ 4 * |(S : ℝ)| * Q2.W pc 1 0 M k1 k2 :=
        mul_le_mul_of_nonneg_right (H4.IntQ.stability_card _ S) hw

set_option maxHeartbeats 8000000 in
theorem claimPQ_stability_of (hmass : claimPQ_mass) : claimPQ_stability := by
  intro b hb P hd hlead γ hγ D u hu
  intro m E hE a0 c0 l' ha hc0 CP hCP
  obtain ⟨k0, hk⟩ := hmass b hb P hd hlead γ hγ D u hu m E hE a0 c0 l' ha hc0 CP hCP
  refine ⟨k0, fun k hk1 hk2 => ?_⟩
  obtain ⟨η0, hη0, H⟩ := hk k hk1 hk2
  refine ⟨η0, hη0, fun η1 h1 h2 => ?_⟩
  obtain ⟨χ0, hχ0, G⟩ := H η1 h1 h2
  refine ⟨χ0, hχ0, fun χ h3 h4 => ?_⟩
  intro ν1 bands hbands
  obtain ⟨c, hc, C, hC, ν0, Hm⟩ := G χ h3 h4 ν1 bands hbands
  set pp : PPrm := ⟨m, E, a0, k, CP, η1, χ⟩ with hpp
  have hm1 : 1 ≤ m := hE.1
  have hlam : lam P.natDegree = 1 / 2000 := by rw [hd]; unfold lam; norm_num
  have hmk1 : (1 : ℝ) ≤ (m : ℝ) ^ k := one_le_pow₀ (by exact_mod_cast hm1)
  set Δ : ℝ := 2 * lam P.natDegree / (m : ℝ) ^ k with hΔset
  have hΔ0 : 0 < Δ := by rw [hΔset, hlam]; positivity
  have hΔ1 : Δ ≤ 1 / 1000 := by
    rw [hΔset, hlam, div_le_iff₀ (by linarith)]; nlinarith
  refine ⟨0.09, by norm_num, (64 / Δ + 1) * (1 + C), by positivity,
    max ν0 (max ν1 (max CP 1)), fun ν hν K hK uu y hu' hy' => ?_⟩
  beta_reduce at Hm hu' hy' ⊢
  have hν0 : ν0 ≤ ν := le_trans (le_max_left _ _) hν
  have hν1 : ν1 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν
  have hνCP : CP ≤ ν :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hν
  have hνone : 1 ≤ ν :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hν
  set pc : PCtx := ⟨b, P, pp.at b ν K, ν, K, bands ν K⟩ with hpc
  have hpcd : pc.P.natDegree = 2 := hd
  have hK1 : 1 ≤ K := Kok_one_le hb hu hK
  obtain ⟨ht0, ht2⟩ := tv_bounds hb hνone hK1 hK.2
  have hB : BandsOKP P (pp.at b ν K) ν (tv b ν K) (bands ν K) := hbands ν hν1 K hK
  obtain ⟨ha1, ha2, -⟩ := ha (tv b ν K) ht0 ht2
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
  set X : ℝ := (b : ℝ) ^ ν with hXdef
  have hX1 : 1 ≤ X := one_le_pow₀ hb1
  have hX0 : 0 < X := by linarith
  have hXr : pc.base.Xr = X := rfl
  have hxN : (pc.xN : ℝ) = 4 * b * X := by
    show ((4 * b * b ^ ν : ℕ) : ℝ) = _; push_cast; rfl
  have hνR : (1 : ℝ) ≤ ν := by exact_mod_cast hνone
  have hΔeq : pc.base.Δ = Δ := rfl
  -- number of bands
  have hHb : (pc.base.H : ℝ) ≤ 32 / Δ := by
    have h0 := claimP_stability_H_bound P (pp.at b ν K) ν (tv b ν K) (bands ν K) hB
    have hCPR : (CP : ℝ) ≤ ν := by exact_mod_cast hνCP
    have hdR : (P.natDegree : ℝ) = 2 := by exact_mod_cast hd
    have hH0 : (0 : ℝ) ≤ pc.base.H := Nat.cast_nonneg _
    have htop : (topP P.natDegree ν (tv b ν K) CP : ℝ) ≤ 8 * ν := by
      unfold topP
      push_cast
      have hc := Nat.ceil_lt_add_one
        (show (0 : ℝ) ≤ (P.natDegree : ℝ) * (1 + tv b ν K) * ν by positivity)
      rw [hdR] at hc ⊢
      nlinarith
    have h3 : ((pc.base.H : ℝ) * Δ) * ν ≤ 32 * ν := by
      have : (pc.base.H : ℝ) * (Δ * ν / 4) ≤ 8 * ν := by
        have h0' : ((bands ν K).H : ℝ) * (Δ * ν / 4) ≤ (topP P.natDegree ν (tv b ν K) CP : ℝ) :=
          h0
        exact h0'.trans htop
      nlinarith
    rw [le_div_iff₀ hΔ0]
    exact le_of_mul_le_mul_right h3 (by linarith)
  -- valuations
  have hag : ∀ g : Fin pc.base.H, (b : ℝ) ^ (pc.base.bd.a g) ≤ X ^ (3 * lam P.natDegree) := by
    intro g
    have hl0 : 0 ≤ lam P.natDegree := by rw [hlam]; norm_num
    have ha0 : 0 ≤ a0 (tv b ν K) := le_trans hl0 ha1
    have := claimP_stability_a_le P (pp.at b ν K) ν (tv b ν K) (bands ν K) hB hE.2.1 hm1 ha0
      ha2 hl0 g g.2
    exact H4.Int.claim_stability_bpow_le pc.base hb _ _ this
  have hQ : (pc.base.Q : ℝ) ≤ X ^ (0.9 : ℝ) := by
    have hA : (pc.base.A : ℝ) ≤ 0.9 * pc.base.ν := Nat.floor_le (by positivity)
    have := H4.Int.claim_stability_bpow_le pc.base hb pc.base.A 0.9 hA
    have e : (pc.base.Q : ℝ) = (b : ℝ) ^ pc.base.A := by
      show ((b ^ pc.base.A : ℕ) : ℝ) = _; push_cast; rfl
    rw [e]; exact this
  -- shift bound
  have hS : ∀ k1 k2, ∀ M ∈ Q2.Mset pc,
      |(((∑ h : Fin pc.H, pc.base.q h M * uu h M k1 k2 + (pc.base.Q : ℤ) * y M k1 k2 : ℤ)) : ℝ)|
        ≤ (64 / Δ + 1) * X ^ (0.91 : ℝ) := by
    intro k1 k2 M hM
    have hMb : (M : ℝ) ≤ 2 * X ^ (0.05 : ℝ) := by
      have hM' := (Finset.mem_Icc.1 hM).2
      have h0 : (0 : ℝ) ≤ 2 * X ^ (0.05 : ℝ) := by positivity
      have : M ≤ ⌊2 * X ^ (0.05 : ℝ)⌋₊ := by
        have h := hM'; unfold muQ at h; exact h
      exact (Nat.le_floor_iff h0).1 this
    have hterm : ∀ g : Fin pc.H,
        |((pc.base.q g M : ℤ) : ℝ) * (uu g M k1 k2 : ℝ)| ≤ 2 * X ^ (0.91 : ℝ) := by
      intro g
      have eq : ((pc.base.q g M : ℤ) : ℝ) = (b : ℝ) ^ (pc.base.bd.a g) * M := by
        unfold H4.Int.Ctx.q; push_cast; rfl
      rw [abs_mul, eq, abs_of_nonneg (by positivity)]
      have hu1 : |(uu g M k1 k2 : ℝ)| ≤ X ^ (Δ / 10) := hu' g M k1 k2
      calc (b : ℝ) ^ (pc.base.bd.a g) * M * |(uu g M k1 k2 : ℝ)|
          ≤ X ^ (3 * lam P.natDegree) * (2 * X ^ (0.05 : ℝ)) * X ^ (Δ / 10) := by
            apply mul_le_mul (mul_le_mul (hag g) hMb (by positivity) (by positivity)) hu1
              (abs_nonneg _) (by positivity)
        _ = 2 * X ^ (3 * lam P.natDegree + 0.05 + Δ / 10) := by
            rw [Real.rpow_add hX0, Real.rpow_add hX0]; ring
        _ ≤ 2 * X ^ (0.91 : ℝ) := by
            gcongr
            rw [hlam]; linarith
    have hyb : |((pc.base.Q : ℤ) : ℝ) * (y M k1 k2 : ℝ)| ≤ X ^ (0.91 : ℝ) := by
      rw [abs_mul]
      have hy1 : |(y M k1 k2 : ℝ)| ≤ X ^ (Δ / 10) := hy' M k1 k2
      have e : ((pc.base.Q : ℤ) : ℝ) = (pc.base.Q : ℝ) := by push_cast; rfl
      rw [e, abs_of_nonneg (Nat.cast_nonneg _)]
      calc (pc.base.Q : ℝ) * |(y M k1 k2 : ℝ)| ≤ X ^ (0.9 : ℝ) * X ^ (Δ / 10) :=
            mul_le_mul hQ hy1 (abs_nonneg _) (by positivity)
        _ = X ^ ((0.9 : ℝ) + Δ / 10) := (Real.rpow_add hX0 _ _).symm
        _ ≤ X ^ (0.91 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
    push_cast
    calc |∑ h : Fin pc.H, ((pc.base.q h M : ℤ) : ℝ) * (uu h M k1 k2 : ℝ)
            + ((pc.base.Q : ℤ) : ℝ) * (y M k1 k2 : ℝ)|
        ≤ |∑ h : Fin pc.H, ((pc.base.q h M : ℤ) : ℝ) * (uu h M k1 k2 : ℝ)|
            + |((pc.base.Q : ℤ) : ℝ) * (y M k1 k2 : ℝ)| := abs_add_le _ _
      _ ≤ ∑ h : Fin pc.H, |((pc.base.q h M : ℤ) : ℝ) * (uu h M k1 k2 : ℝ)| + X ^ (0.91 : ℝ) :=
          add_le_add (Finset.abs_sum_le_sum_abs _ _) hyb
      _ ≤ ∑ _h : Fin pc.H, 2 * X ^ (0.91 : ℝ) + X ^ (0.91 : ℝ) :=
          add_le_add (Finset.sum_le_sum fun g _ => hterm g) le_rfl
      _ = (2 * (pc.H : ℝ) + 1) * X ^ (0.91 : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ (64 / Δ + 1) * X ^ (0.91 : ℝ) := by
          have e : (64 : ℝ) / Δ = 2 * (32 / Δ) := by ring
          have hH' : (pc.H : ℝ) ≤ 32 / Δ := hHb
          have : 2 * (pc.H : ℝ) + 1 ≤ 64 / Δ + 1 := by rw [e]; linarith
          exact mul_le_mul_of_nonneg_right this (by positivity)
  -- mass
  set Dn : ℝ := (pc.xN : ℝ) * (Q2.Mset pc).card * (K : ℝ) ^ 2 with hDn
  set F : ℝ := ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ M ∈ Q2.Mset pc,
      Q2.W pc 1 0 M k1 k2 / Q2.Z pc 1 / Dn with hF
  have hmassM : F ≤ (1 + C) / (4 * b * X) := by
    obtain ⟨hm1', -⟩ := Hm ν hν0 K hK
    have hsum : ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN,
        ∑ M ∈ Q2.Mset pc, Q2.jw pc x M k1 k2 = (4 * b * X) * F := by
      rw [hF, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k1 _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k2 _ => ?_
      have hx : ∀ x ∈ Finset.range pc.xN, ∑ M ∈ Q2.Mset pc, Q2.jw pc x M k1 k2
          = ∑ M ∈ Q2.Mset pc, Q2.W pc 1 0 M k1 k2 / Q2.Z pc 1 / Dn := by
        intro x hx
        refine Finset.sum_congr rfl fun M _ => ?_
        have hx' : 0 ≤ (x : ℤ) ∧ (x : ℤ) < (pc.xN : ℤ) := by
          rw [Finset.mem_range] at hx
          exact ⟨by positivity, by exact_mod_cast hx⟩
        unfold Q2.jw Q2.Wext
        rw [if_pos hx', claimPQ_stability_W_const pc hpcd (x : ℤ) 0 M k1 k2]
      rw [Finset.sum_congr rfl hx, Finset.sum_const, Finset.card_range, nsmul_eq_mul, hxN]
    have hXc : X ^ (-c) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hX1 (by linarith)
    have hle : ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN,
        ∑ M ∈ Q2.Mset pc, Q2.jw pc x M k1 k2 ≤ 1 + C := by
      have := (abs_le.1 hm1').2
      have : C * X ^ (-c) ≤ C := by nlinarith
      linarith
    rw [hsum] at hle
    rw [le_div_iff₀ (by positivity)]
    linarith
  -- assemble
  have hZ0 : 0 ≤ Q2.Z pc 1 := Q2.Z_nonneg pc 1
  have hD0 : 0 ≤ Dn := by positivity
  set Smax : ℝ := (64 / Δ + 1) * X ^ (0.91 : ℝ) with hSmax
  have hper : ∀ k1 ∈ pc.kbox, ∀ k2 ∈ pc.kbox,
      ∑ x ∈ Finset.Ico (-(pc.Xn : ℤ)) (pc.xN + pc.Xn), ∑ M ∈ Q2.Mset pc,
        |Q2.Wext pc 1 (x + ∑ h : Fin pc.H, pc.base.q h M * uu h M k1 k2
            + (pc.base.Q : ℤ) * y M k1 k2) M k1 k2
          - Q2.Wext pc 1 x M k1 k2| / Q2.Z pc 1 / Dn
      ≤ 4 * Smax * ∑ M ∈ Q2.Mset pc, Q2.W pc 1 0 M k1 k2 / Q2.Z pc 1 / Dn := by
    intro k1 _ k2 _
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun M hM => ?_
    rw [← Finset.sum_div, ← Finset.sum_div]
    have e : 4 * Smax * (Q2.W pc 1 0 M k1 k2 / Q2.Z pc 1 / Dn) =
        4 * Smax * Q2.W pc 1 0 M k1 k2 / Q2.Z pc 1 / Dn := by ring
    rw [e]
    refine div_le_div_of_nonneg_right (div_le_div_of_nonneg_right ?_ hZ0) hD0
    have h1 := claimPQ_stability_perM pc hpcd M k1 k2
      (∑ h : Fin pc.H, pc.base.q h M * uu h M k1 k2 + (pc.base.Q : ℤ) * y M k1 k2)
    have h2 := hS k1 k2 M hM
    have hw := claimPQ_stability_W_nonneg pc 0 M k1 k2
    have h3 : 4 * |(((∑ h : Fin pc.H, pc.base.q h M * uu h M k1 k2
          + (pc.base.Q : ℤ) * y M k1 k2 : ℤ)) : ℝ)| * Q2.W pc 1 0 M k1 k2
        ≤ 4 * Smax * Q2.W pc 1 0 M k1 k2 :=
      mul_le_mul_of_nonneg_right (by linarith) hw
    refine le_trans (le_of_eq ?_) (h1.trans h3)
    refine Finset.sum_congr rfl fun x _ => ?_
    congr 3
    ring
  calc ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox,
        ∑ x ∈ Finset.Ico (-(pc.Xn : ℤ)) (pc.xN + pc.Xn), ∑ M ∈ Q2.Mset pc,
          |Q2.Wext pc 1 (x + ∑ h : Fin pc.H, pc.base.q h M * uu h M k1 k2
              + (pc.base.Q : ℤ) * y M k1 k2) M k1 k2
            - Q2.Wext pc 1 x M k1 k2| / Q2.Z pc 1 / Dn
      ≤ ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox,
          4 * Smax * ∑ M ∈ Q2.Mset pc, Q2.W pc 1 0 M k1 k2 / Q2.Z pc 1 / Dn :=
        Finset.sum_le_sum fun k1 hk1 => Finset.sum_le_sum fun k2 hk2 => hper k1 hk1 k2 hk2
    _ = 4 * Smax * F := by
        rw [hF, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k1 _ => ?_
        rw [Finset.mul_sum]
    _ ≤ 4 * Smax * ((1 + C) / (4 * b * X)) :=
        mul_le_mul_of_nonneg_left hmassM (by positivity)
    _ ≤ (64 / Δ + 1) * (1 + C) * X ^ (-(0.09 : ℝ)) := by
        have e : X ^ (0.91 : ℝ) = X ^ (-(0.09 : ℝ)) * X := by
          rw [← Real.rpow_add_one hX0.ne']; norm_num
        rw [hSmax, e]
        have hb0 : (0 : ℝ) < b := by linarith
        have hC1 : 0 ≤ 1 + C := by linarith
        have hp : 0 ≤ (64 / Δ + 1) * (1 + C) * X ^ (-(0.09 : ℝ)) := by positivity
        rw [show 4 * ((64 / Δ + 1) * (X ^ (-(0.09 : ℝ)) * X)) * ((1 + C) / (4 * b * X))
            = ((64 / Δ + 1) * (1 + C) * X ^ (-(0.09 : ℝ))) / b by field_simp]
        exact div_le_self hp hb1

end

end H4.IntPQ
