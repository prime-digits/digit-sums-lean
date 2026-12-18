import Mathlib
import DigitSums.H4.IntQuadSkeleton

/-!
# Q8010b-IntQ: `claimQ_stability` (INT stability at `d = 2`)

At `d = 2` every slot has `r ≥ 2`, so `φ_τ(x, M) = M^r P_{r+j}(x)/b^D` with `r + j ≥ 2 = deg P`:
`P_{r+j}` is constant and `W(x, M) = W(0, M)` for every `x`.  Hence
`|W_ext(x + S) - W_ext(x)| = W(0, M)` exactly when one of `x, x + S` lies in `[0, 4X)` and the
other does not, which forces `x` into two strips of width `2|S|`; so the `x`-sum is
`≤ 4|S| W(0, M)`.  `|S| ≤ (2H + 1) X^{.91}` (`q_h ≤ X^{3λ} 2X^{.05}`, `Q ≤ X^{.9}`,
`|u|, |y| ≤ X^{Δ/10}`, `H ≤ 12/Δ`), and `∑_M W(0,M)/(Z · 4X · #M) = mass/(4X) ≤ (1 + C)/(4X)`
by `claimQ_mass`.  Result: `≤ (24/Δ + 1)(1 + C) X^{-.09}`.

Proved: `claimQ_stability_of (hmass : claimQ_mass) : claimQ_stability`.
-/

open Finset Polynomial
open scoped Classical

namespace H4.IntQ

open H4.Int (Prm Bands lam Aex Dl lmax HaightOK CPOK BandsOK Ctx ForBands)

noncomputable section

lemma stability_hasse_const (P : ℤ[X]) (hd : P.natDegree = 2) (n : ℕ) (hn : 2 ≤ n) (x x' : ℤ) :
    (hasseDeriv n P).eval x = (hasseDeriv n P).eval x' := by
  have h0 : (hasseDeriv n P).natDegree = 0 := by rw [natDegree_hasseDeriv, hd]; omega
  rw [eq_C_of_natDegree_eq_zero h0]
  simp

lemma stability_W_const (ct : Ctx) (hd : ct.P.natDegree = 2) (x x' : ℤ) (M : ℕ) :
    C2.W ct 1 x M = C2.W ct 1 x' M := by
  unfold C2.W
  refine Finset.prod_congr rfl fun τ hτ => ?_
  have hs : τ ∈ ct.slots := (Finset.mem_filter.1 hτ).1
  have h2 := ((H4.Int.claim_stability_mem_slots ct τ).1 hs).1
  unfold H4.Int.Ctx.phi
  rw [stability_hasse_const ct.P hd _ (by omega) x x']

lemma stability_W_nonneg (ct : Ctx) (x : ℤ) (M : ℕ) : 0 ≤ C2.W ct 1 x M := by
  unfold C2.W
  refine Finset.prod_nonneg fun τ _ => ?_
  unfold H4.ptent
  have : 0 ≤ 1 * ct.sig τ := by unfold H4.Int.Ctx.sig H4.Int.Ctx.Xr; positivity
  exact mul_nonneg (inv_nonneg.2 this) (le_max_left _ _)

lemma stability_point (ct : Ctx) (hd : ct.P.natDegree = 2) (M : ℕ) (S x : ℤ) :
    |C2.Wext ct 1 (x + S) M - C2.Wext ct 1 x M| ≤
      if x ∈ (Finset.Ico (-|S|) |S| ∪ Finset.Ico (4 * (ct.Xn : ℤ) - |S|) (4 * (ct.Xn : ℤ) + |S|))
      then C2.W ct 1 0 M else 0 := by
  have e1 : C2.W ct 1 (x + S) M = C2.W ct 1 0 M := stability_W_const ct hd _ _ M
  have e2 : C2.W ct 1 x M = C2.W ct 1 0 M := stability_W_const ct hd _ _ M
  have hw := stability_W_nonneg ct 0 M
  unfold C2.Wext
  rw [e1, e2]
  by_cases h1 : 0 ≤ x + S ∧ x + S < 4 * (ct.Xn : ℤ) <;>
    by_cases h2 : 0 ≤ x ∧ x < 4 * (ct.Xn : ℤ)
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

lemma stability_card (N S : ℤ) :
    (((Finset.Ico (-|S|) |S| ∪ Finset.Ico (N - |S|) (N + |S|)).card : ℕ) : ℝ) ≤ 4 * |(S : ℝ)| := by
  have h := Finset.card_union_le (Finset.Ico (-|S|) |S|) (Finset.Ico (N - |S|) (N + |S|))
  rw [Int.card_Ico, Int.card_Ico] at h
  have hs := abs_nonneg S
  have h' : (((Finset.Ico (-|S|) |S| ∪ Finset.Ico (N - |S|) (N + |S|)).card : ℕ) : ℤ) ≤ 4 * |S| := by
    omega
  rw [← Int.cast_abs]
  exact_mod_cast h'

lemma stability_perM (ct : Ctx) (hd : ct.P.natDegree = 2) (M : ℕ) (S : ℤ) :
    ∑ x ∈ Finset.Ico (-(ct.Xn : ℤ)) (5 * ct.Xn), |C2.Wext ct 1 (x + S) M - C2.Wext ct 1 x M|
      ≤ 4 * |(S : ℝ)| * C2.W ct 1 0 M := by
  have hw := stability_W_nonneg ct 0 M
  set T := Finset.Ico (-|S|) |S| ∪ Finset.Ico (4 * (ct.Xn : ℤ) - |S|) (4 * (ct.Xn : ℤ) + |S|)
    with hT
  set I := Finset.Ico (-(ct.Xn : ℤ)) (5 * ct.Xn) with hI
  calc ∑ x ∈ I, |C2.Wext ct 1 (x + S) M - C2.Wext ct 1 x M|
      ≤ ∑ x ∈ I, (if x ∈ T then C2.W ct 1 0 M else 0) :=
        Finset.sum_le_sum fun x _ => stability_point ct hd M S x
    _ = ∑ x ∈ I.filter (· ∈ T), C2.W ct 1 0 M := by rw [Finset.sum_filter]
    _ = ((I.filter (· ∈ T)).card : ℝ) * C2.W ct 1 0 M := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (T.card : ℝ) * C2.W ct 1 0 M := by
        refine mul_le_mul_of_nonneg_right ?_ hw
        have : (I.filter (· ∈ T)).card ≤ T.card := by
          refine Finset.card_le_card fun x hx => (Finset.mem_filter.1 hx).2
        exact_mod_cast this
    _ ≤ 4 * |(S : ℝ)| * C2.W ct 1 0 M := mul_le_mul_of_nonneg_right (stability_card _ S) hw

set_option maxHeartbeats 4000000 in
theorem claimQ_stability_of (hmass : claimQ_mass) : claimQ_stability := by
  intro b hb P hd hlead
  intro m E hE a0 c0 l' ha1 ha2 hc0 hs CP hCP
  obtain ⟨k0, hk⟩ := hmass b hb P hd hlead m E hE a0 c0 l' ha1 ha2 hc0 hs CP hCP
  refine ⟨k0, fun k hk1 hk2 => ?_⟩
  obtain ⟨η0, hη0, H⟩ := hk k hk1 hk2
  refine ⟨η0, hη0, fun η1 h1 h2 => ?_⟩
  obtain ⟨χ0, hχ0, G⟩ := H η1 h1 h2
  refine ⟨χ0, hχ0, fun χ h3 h4 => ?_⟩
  intro ν1 bands hbands
  obtain ⟨c, hc, C, hC, ν0, Hm⟩ := G χ h3 h4 ν1 bands hbands
  set pr : Prm := ⟨m, E, a0, k, CP, η1, χ⟩ with hpr
  have hm1 : 1 ≤ m := hE.1
  have hlam : lam P.natDegree = 1 / 2000 := by rw [hd]; unfold lam; norm_num
  have hmk1 : (1 : ℝ) ≤ (m : ℝ) ^ k := one_le_pow₀ (by exact_mod_cast hm1)
  have hΔdef : Dl P.natDegree pr = 2 * lam P.natDegree / (m : ℝ) ^ k := rfl
  have hΔ0 : 0 < Dl P.natDegree pr := by rw [hΔdef, hlam]; positivity
  have hΔ1 : Dl P.natDegree pr ≤ 1 / 1000 := by
    rw [hΔdef, hlam, div_le_iff₀ (by linarith)]; nlinarith
  set Δ : ℝ := Dl P.natDegree pr with hΔset
  refine ⟨0.09, by norm_num, (24 / Δ + 1) * (1 + C), by positivity,
    max ν0 (max ν1 (max CP 1)), fun ν hν u y hu hy => ?_⟩
  have hν0 : ν0 ≤ ν := le_trans (le_max_left _ _) hν
  have hν1 : ν1 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν
  have hνCP : CP ≤ ν :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hν
  have hνone : 1 ≤ ν :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hν
  set ct : Ctx := ⟨b, P, pr, ν, bands ν⟩ with hct
  have hband := hbands ν hν1
  have hctd : ct.P.natDegree = 2 := hd
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
  set X : ℝ := (b : ℝ) ^ ν with hXdef
  have hX1 : 1 ≤ X := one_le_pow₀ hb1
  have hX0 : 0 < X := by linarith
  have hXr : ct.Xr = X := rfl
  have hXn : (ct.Xn : ℝ) = X := by show ((b ^ ν : ℕ) : ℝ) = _; push_cast; rfl
  have hνR : (1 : ℝ) ≤ ν := by exact_mod_cast hνone
  -- number of bands
  have hHb : (ct.H : ℝ) ≤ 12 / Δ := by
    have h0 := H4.Int.claim_stability_H_bound P pr ν (bands ν) hband
    have hCPR : (CP : ℝ) ≤ ν := by exact_mod_cast hνCP
    have hdR : (P.natDegree : ℝ) = 2 := by exact_mod_cast hd
    have hH0 : (0 : ℝ) ≤ ct.H := Nat.cast_nonneg _
    have h3 : ((ct.H : ℝ) * Δ) * ν ≤ 12 * ν := by
      have : (ct.H : ℝ) * (Δ * ν / 4) ≤ 2 * ν + CP := by
        have h0' : ((bands ν).H : ℝ) * (Δ * ν / 4) ≤ (P.natDegree : ℝ) * ν + CP := h0
        rw [hdR] at h0'; exact h0'
      nlinarith
    rw [le_div_iff₀ hΔ0]
    exact le_of_mul_le_mul_right h3 (by linarith)
  -- valuations
  have hag : ∀ g : Fin ct.H, (b : ℝ) ^ (ct.bd.a g) ≤ X ^ (3 * lam P.natDegree) := by
    intro g
    have hl0 : 0 ≤ lam P.natDegree := by rw [hlam]; norm_num
    have ha0 : 0 ≤ a0 := le_trans hl0 ha1
    have := H4.Int.claim_stability_a_le P pr ν (bands ν) hband hE.2.1 hm1 ha0 ha2 hl0 g g.2
    exact H4.Int.claim_stability_bpow_le ct hb _ _ this
  have hQ : (ct.Q : ℝ) ≤ X ^ (0.9 : ℝ) := by
    have hA : (ct.A : ℝ) ≤ 0.9 * ct.ν := Nat.floor_le (by positivity)
    have := H4.Int.claim_stability_bpow_le ct hb ct.A 0.9 hA
    have e : (ct.Q : ℝ) = (b : ℝ) ^ ct.A := by show ((b ^ ct.A : ℕ) : ℝ) = _; push_cast; rfl
    rw [e]; exact this
  -- shift bound
  have hS : ∀ M ∈ C2.Mset ct,
      |(((∑ h : Fin ct.H, ct.q h M * u h M + (ct.Q : ℤ) * y M : ℤ)) : ℝ)|
        ≤ (24 / Δ + 1) * X ^ (0.91 : ℝ) := by
    intro M hM
    have hMb : (M : ℝ) ≤ 2 * X ^ (0.05 : ℝ) := by
      have hM' := (Finset.mem_Icc.1 hM).2
      have h0 : (0 : ℝ) ≤ 2 * X ^ (0.05 : ℝ) := by positivity
      have : M ≤ ⌊2 * X ^ (0.05 : ℝ)⌋₊ := by
        have h := hM'; unfold muQ at h; exact h
      exact (Nat.le_floor_iff h0).1 this
    have hterm : ∀ g : Fin ct.H, |((ct.q g M : ℤ) : ℝ) * (u g M : ℝ)| ≤ 2 * X ^ (0.91 : ℝ) := by
      intro g
      have eq : ((ct.q g M : ℤ) : ℝ) = (b : ℝ) ^ (ct.bd.a g) * M := by
        unfold H4.Int.Ctx.q; push_cast; rfl
      rw [abs_mul, eq, abs_of_nonneg (by positivity)]
      have hu' : |(u g M : ℝ)| ≤ X ^ (Δ / 10) := hu g M
      calc (b : ℝ) ^ (ct.bd.a g) * M * |(u g M : ℝ)|
          ≤ X ^ (3 * lam P.natDegree) * (2 * X ^ (0.05 : ℝ)) * X ^ (Δ / 10) := by
            apply mul_le_mul (mul_le_mul (hag g) hMb (by positivity) (by positivity)) hu'
              (abs_nonneg _) (by positivity)
        _ = 2 * X ^ (3 * lam P.natDegree + 0.05 + Δ / 10) := by
            rw [Real.rpow_add hX0, Real.rpow_add hX0]; ring
        _ ≤ 2 * X ^ (0.91 : ℝ) := by
            gcongr
            rw [hlam]; linarith
    have hyb : |((ct.Q : ℤ) : ℝ) * (y M : ℝ)| ≤ X ^ (0.91 : ℝ) := by
      rw [abs_mul]
      have hy' : |(y M : ℝ)| ≤ X ^ (Δ / 10) := hy M
      have e : ((ct.Q : ℤ) : ℝ) = (ct.Q : ℝ) := by push_cast; rfl
      rw [e, abs_of_nonneg (Nat.cast_nonneg _)]
      calc (ct.Q : ℝ) * |(y M : ℝ)| ≤ X ^ (0.9 : ℝ) * X ^ (Δ / 10) :=
            mul_le_mul hQ hy' (abs_nonneg _) (by positivity)
        _ = X ^ ((0.9 : ℝ) + Δ / 10) := (Real.rpow_add hX0 _ _).symm
        _ ≤ X ^ (0.91 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
    push_cast
    calc |∑ h : Fin ct.H, ((ct.q h M : ℤ) : ℝ) * (u h M : ℝ) + ((ct.Q : ℤ) : ℝ) * (y M : ℝ)|
        ≤ |∑ h : Fin ct.H, ((ct.q h M : ℤ) : ℝ) * (u h M : ℝ)| + |((ct.Q : ℤ) : ℝ) * (y M : ℝ)| :=
          abs_add_le _ _
      _ ≤ ∑ h : Fin ct.H, |((ct.q h M : ℤ) : ℝ) * (u h M : ℝ)| + X ^ (0.91 : ℝ) :=
          add_le_add (Finset.abs_sum_le_sum_abs _ _) hyb
      _ ≤ ∑ _h : Fin ct.H, 2 * X ^ (0.91 : ℝ) + X ^ (0.91 : ℝ) :=
          add_le_add (Finset.sum_le_sum fun g _ => hterm g) le_rfl
      _ = (2 * (ct.H : ℝ) + 1) * X ^ (0.91 : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ (24 / Δ + 1) * X ^ (0.91 : ℝ) := by
          have e : (24 : ℝ) / Δ = 2 * (12 / Δ) := by ring
          have : 2 * (ct.H : ℝ) + 1 ≤ 24 / Δ + 1 := by rw [e]; linarith
          exact mul_le_mul_of_nonneg_right this (by positivity)
  -- mass
  have hmassM : ∑ M ∈ C2.Mset ct,
      C2.W ct 1 0 M / C2.Z ct 1 / (4 * (ct.Xn : ℝ) * (C2.Mset ct).card) ≤ (1 + C) / (4 * X) := by
    obtain ⟨hm1', -⟩ := Hm ν hν0
    have hsum : ∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ C2.Mset ct, C2.jw ct x M
        = (4 * X) * ∑ M ∈ C2.Mset ct,
            C2.W ct 1 0 M / C2.Z ct 1 / (4 * (ct.Xn : ℝ) * (C2.Mset ct).card) := by
      have hx : ∀ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ C2.Mset ct, C2.jw ct x M
          = ∑ M ∈ C2.Mset ct,
            C2.W ct 1 0 M / C2.Z ct 1 / (4 * (ct.Xn : ℝ) * (C2.Mset ct).card) := by
        intro x hx
        refine Finset.sum_congr rfl fun M _ => ?_
        have hx' : 0 ≤ (x : ℤ) ∧ (x : ℤ) < 4 * (ct.Xn : ℤ) := by
          rw [Finset.mem_range] at hx
          exact ⟨by positivity, by exact_mod_cast hx⟩
        unfold C2.jw C2.Wext
        rw [if_pos hx', stability_W_const ct hctd (x : ℤ) 0 M]
      rw [Finset.sum_congr rfl hx, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast
      rw [hXn]
    have hXc : X ^ (-c) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hX1 (by linarith)
    have hle : ∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ C2.Mset ct, C2.jw ct x M ≤ 1 + C := by
      have := (abs_le.1 hm1').2
      have : C * X ^ (-c) ≤ C := by nlinarith
      linarith
    rw [hsum] at hle
    rw [le_div_iff₀ (by positivity)]
    linarith
  -- assemble
  have hZ0 : 0 ≤ C2.Z ct 1 := C2.Z_nonneg ct 1
  have hD0 : 0 ≤ 4 * (ct.Xn : ℝ) * (C2.Mset ct).card := by positivity
  set Smax : ℝ := (24 / Δ + 1) * X ^ (0.91 : ℝ) with hSmax
  show ∑ x ∈ Finset.Ico (-(ct.Xn : ℤ)) (5 * ct.Xn), ∑ M ∈ C2.Mset ct,
      |C2.Wext ct 1 (x + ∑ h : Fin ct.H, ct.q h M * u h M + (ct.Q : ℤ) * y M) M
        - C2.Wext ct 1 x M| / C2.Z ct 1 / (4 * (ct.Xn : ℝ) * (C2.Mset ct).card)
      ≤ (24 / Δ + 1) * (1 + C) * X ^ (-(0.09 : ℝ))
  rw [Finset.sum_comm]
  calc ∑ M ∈ C2.Mset ct, ∑ x ∈ Finset.Ico (-(ct.Xn : ℤ)) (5 * ct.Xn),
      |C2.Wext ct 1 (x + ∑ h : Fin ct.H, ct.q h M * u h M + (ct.Q : ℤ) * y M) M
        - C2.Wext ct 1 x M| / C2.Z ct 1 / (4 * (ct.Xn : ℝ) * (C2.Mset ct).card)
      ≤ ∑ M ∈ C2.Mset ct,
          (4 * Smax * C2.W ct 1 0 M) / C2.Z ct 1 / (4 * (ct.Xn : ℝ) * (C2.Mset ct).card) := by
        refine Finset.sum_le_sum fun M hM => ?_
        rw [← Finset.sum_div, ← Finset.sum_div]
        refine div_le_div_of_nonneg_right (div_le_div_of_nonneg_right ?_ hZ0) hD0
        have h1 := stability_perM ct hctd M (∑ h : Fin ct.H, ct.q h M * u h M + (ct.Q : ℤ) * y M)
        have h2 := hS M hM
        have hw := stability_W_nonneg ct 0 M
        have h3 : 4 * |(((∑ h : Fin ct.H, ct.q h M * u h M + (ct.Q : ℤ) * y M : ℤ)) : ℝ)|
            * C2.W ct 1 0 M ≤ 4 * Smax * C2.W ct 1 0 M :=
          mul_le_mul_of_nonneg_right (by linarith) hw
        refine le_trans (le_of_eq ?_) (h1.trans h3)
        refine Finset.sum_congr rfl fun x _ => ?_
        congr 3
        ring
    _ = 4 * Smax * ∑ M ∈ C2.Mset ct,
          C2.W ct 1 0 M / C2.Z ct 1 / (4 * (ct.Xn : ℝ) * (C2.Mset ct).card) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun M _ => ?_
        ring
    _ ≤ 4 * Smax * ((1 + C) / (4 * X)) :=
        mul_le_mul_of_nonneg_left hmassM (by positivity)
    _ = (24 / Δ + 1) * (1 + C) * X ^ (-(0.09 : ℝ)) := by
        have e : X ^ (0.91 : ℝ) = X ^ (-(0.09 : ℝ)) * X := by
          rw [← Real.rpow_add_one hX0.ne']; norm_num
        rw [hSmax, e]
        field_simp

end

end H4.IntQ
