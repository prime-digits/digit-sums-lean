import DigitSums.H4P.HL.UR.CubeBox.IntMCPD_StabLab
import DigitSums.H4P.HL.UR.CubeBox.IntMCCauchyB
import DigitSums.H4.IntPC_eq6

/-!
# App. G, pairs (`d ≥ 3`): INT (6) for the pair label `P(k(· + ρ ι))` on the `S⁺` pair support

Merge of the public pair `claimP_eq6_term/_core` (threshold shifted by `ee = d t`, Hasse bound
`K_c X^{d − n + ee}`) with the extra letter `δ = ρ ι − ρ₀` of `MC.termF/MC.coreF`
(G3-CORNERS §5). The label context is `ct = labC k lab0` (polynomial `Q = P_k(· + ρ₀)`); the
label `P_k(z + ρ ι)` is `Q(z + δ)`. One term of the expansion is `cm · ct.phi (L+2, j+t, D)` with
`D = p_h − 2a_h − Σ a_l − jA` (the `S⁺` slot `(L+2, j, j+t, D)`): integer (`D ≤ 0`), active
(controlled by the pair weight), or small (`SepOK⁺` through `stPP_sep`).

* `CSP.termFP` (one term), `CSP.coreFP` (the sum over the expansion). PROVED.
-/

open Finset Polynomial
open scoped Classical
set_option linter.unusedVariables false

namespace H4P.HL.UR.DC.IntMCPD

open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.MultiCorner H4P.HL.UR.DC.IntMC H4P.HL.UR.DC.IntMCP
open H4 H4.Int H4.IntP H4.IntPU

noncomputable section

namespace CSP

set_option maxHeartbeats 4000000 in
/-- **one term of the pair family expansion**: the `S⁺` slot `(L+2, j, j+t, D)` of the label
context `ct`, times an integer `cm` with `|cm| ≤ d U^{L+j+t+2}`. -/
theorem termFP (ct : Ctx) (ee c0 : ℝ) (hb : 2 ≤ ct.b) (hd3 : 3 ≤ ct.d) (hΔ : 0 < ct.Δ)
    (hc0 : 0 < c0)
    (hsep : ∀ τ ∈ MC.slotsP ct,
      ((ct.d : ℝ) - τ.1 - τ.2.2.1 + τ.1 * mu ct.d + ee) * ct.ν ≤ τ.2.2.2 →
      ((ct.d : ℝ) - τ.1 - τ.2.2.1 + τ.1 * mu ct.d + ee + c0) * ct.ν ≤ τ.2.2.2)
    (x : ℤ) (Kc : ℝ) (hKc : 0 ≤ Kc)
    (hK : ∀ n ≤ ct.d, |(((hasseDeriv n ct.P).eval x : ℤ) : ℝ)| ≤
      Kc * ct.Xr ^ ((ct.d : ℝ) - n + ee))
    (M : ℕ) (hM : M ∈ ct.Mset)
    (hW : ∀ τ ∈ MC.slotsP ct, 0 < τ.2.2.2 →
      (τ.2.2.2 : ℝ) < ((ct.d : ℝ) - τ.1 - τ.2.2.1 + τ.1 * mu ct.d + ee) * ct.ν →
      H4.dist1 (ct.phi (τ.1, τ.2.2.1, τ.2.2.2) x M) < MC.sigP ct τ)
    (h : Fin ct.H) (L : List (Fin ct.H)) (j t : ℕ) (hn : L.length + 2 + j + t ≤ ct.d)
    (cm : ℤ) (hcm : |(cm : ℝ)| ≤ (ct.d : ℝ) * (ct.Xr ^ (ct.Δ / 10)) ^ (L.length + j + t + 2)) :
    H4.dist1 ((cm : ℝ) * ct.phi (L.length + 2, j + t, (ct.bd.p h : ℤ) - 2 * (ct.bd.a h : ℤ)
      - (((L.map (fun l : Fin ct.H => ct.bd.a l)).sum : ℕ) : ℤ) - (j : ℤ) * ct.A) x M)
    ≤ claimP_eq6_B ct c0 Kc := by
  have hb1 : (1 : ℝ) ≤ ct.b := by exact_mod_cast (by omega : 1 ≤ ct.b)
  have hb0 : (0 : ℝ) < ct.b := by linarith
  have hX1 : 1 ≤ ct.Xr := one_le_pow₀ hb1
  have hX0 : 0 < ct.Xr := by linarith
  have hd0 : (0 : ℝ) < ct.d := by exact_mod_cast (by omega : 0 < ct.d)
  have hB1 : 0 ≤ (ct.d : ℝ) * ct.Xr ^ (-(19.8 * ct.Δ)) := by positivity
  have hB2 : 0 ≤ (ct.d : ℝ) * 2 ^ ct.d * Kc *
        (ct.Xr ^ ((ct.d : ℝ) * ct.Δ / 10) * ct.Xr ^ (-c0)) := by positivity
  unfold claimP_eq6_B
  have hslot := claim_eq6_slot ct h L j (by omega)
  set D : ℤ := (ct.bd.p h : ℤ) - 2 * (ct.bd.a h : ℤ)
      - (((L.map (fun l : Fin ct.H => ct.bd.a l)).sum : ℕ) : ℤ) - (j : ℤ) * ct.A with hDdef
  have hslotP := MC.mem_slotsP_of ct (L.length + 2) j t D hslot (by omega)
  by_cases hD0 : D ≤ 0
  · -- integer case
    obtain ⟨s, hs⟩ : ∃ s : ℕ, D = -(s : ℤ) := ⟨(-D).toNat, by omega⟩
    have hφ : ct.phi (L.length + 2, j + t, D) x M =
        (((M : ℤ) ^ (L.length + 2) * (hasseDeriv (L.length + 2 + (j + t)) ct.P).eval x *
          (ct.b : ℤ) ^ s : ℤ) : ℝ) := by
      unfold Ctx.phi
      simp only
      rw [hs, zpow_neg, zpow_natCast]
      push_cast
      field_simp
    rw [hφ, ← Int.cast_mul, claim_eq6_dist1_int]
    linarith
  · have hD0' : 0 < D := not_le.1 hD0
    by_cases hact : (D : ℝ) < (((ct.d : ℝ) - ((L.length + 2 : ℕ) : ℝ) - ((j + t : ℕ) : ℝ) +
        ((L.length + 2 : ℕ) : ℝ) * mu ct.d + ee) * ct.ν)
    · -- active case
      have h1 := hW _ hslotP hD0' hact
      have hsig : MC.sigP ct (L.length + 2, j, j + t, D) =
          ct.Xr ^ (-(10 * (((L.length : ℝ) + 2) + ((j : ℝ) + t)) * ct.Δ)) := by
        unfold MC.sigP; push_cast; rfl
      rw [hsig] at h1
      have hN : (2 : ℝ) ≤ (L.length : ℝ) + j + t + 2 := by
        have : (0 : ℝ) ≤ L.length := by positivity
        have : (0 : ℝ) ≤ j := by positivity
        have : (0 : ℝ) ≤ t := by positivity
        linarith
      have hU : (ct.Xr ^ (ct.Δ / 10)) ^ (L.length + j + t + 2) =
          ct.Xr ^ (((L.length : ℝ) + j + t + 2) * (ct.Δ / 10)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hX0.le]
        congr 1; push_cast; ring
      calc H4.dist1 ((cm : ℝ) * ct.phi (L.length + 2, j + t, D) x M)
          ≤ |(cm : ℝ)| * H4.dist1 (ct.phi (L.length + 2, j + t, D) x M) :=
            claim_eq6_dist1_intmul _ _
        _ ≤ |(cm : ℝ)| * ct.Xr ^ (-(10 * (((L.length : ℝ) + 2) + ((j : ℝ) + t)) * ct.Δ)) :=
            mul_le_mul_of_nonneg_left h1.le (abs_nonneg _)
        _ ≤ (ct.d : ℝ) * (ct.Xr ^ (ct.Δ / 10)) ^ (L.length + j + t + 2) *
              ct.Xr ^ (-(10 * (((L.length : ℝ) + 2) + ((j : ℝ) + t)) * ct.Δ)) :=
            mul_le_mul_of_nonneg_right hcm (by positivity)
        _ = (ct.d : ℝ) * ct.Xr ^ (((L.length : ℝ) + j + t + 2) * (ct.Δ / 10) +
              (-(10 * (((L.length : ℝ) + 2) + ((j : ℝ) + t)) * ct.Δ))) := by
            rw [hU, mul_assoc, ← Real.rpow_add hX0]
        _ ≤ (ct.d : ℝ) * ct.Xr ^ (-(19.8 * ct.Δ)) := by
            apply mul_le_mul_of_nonneg_left _ hd0.le
            apply Real.rpow_le_rpow_of_exponent_le hX1
            nlinarith
        _ ≤ _ := le_add_of_nonneg_right hB2
    · -- small case
      have hact' := not_lt.1 hact
      have hs := hsep _ hslotP hact'
      have hlam : 0 < lam ct.d := by unfold lam; positivity
      have hμ : 0 ≤ mu ct.d := by
        unfold mu; split_ifs
        · norm_num
        · exact hlam.le
      set s' : ℕ := ct.d - (L.length + 2 + (j + t)) with hs'
      have hs'r : (s' : ℝ) = (ct.d : ℝ) - ((L.length + 2 : ℕ) : ℝ) - ((j + t : ℕ) : ℝ) := by
        rw [hs', Nat.cast_sub (by omega)]; push_cast; ring
      have hDfin : ((s' : ℝ) + ((L.length + 2 : ℕ) : ℝ) * mu ct.d + ee + c0) * ct.ν ≤ D := by
        rw [hs'r]; exact hs
      have hMle : (M : ℝ) ≤ 2 * ct.Xr ^ mu ct.d := by
        unfold Ctx.Mset at hM
        rw [mem_Icc] at hM
        exact (Nat.cast_le.2 hM.2).trans (Nat.floor_le (by positivity))
      have hXr : ct.Xr = (ct.b : ℝ) ^ ct.ν := rfl
      have hasse' : |(((hasseDeriv (L.length + 2 + (j + t)) ct.P).eval x : ℤ) : ℝ)| ≤
          Kc * ((ct.b : ℝ) ^ ct.ν) ^ ((s' : ℝ) + ee) := by
        rw [← hXr, hs', Nat.cast_sub (by omega)]
        have := hK (L.length + 2 + (j + t)) (by omega)
        convert this using 3
      have hMle' : (M : ℝ) ≤ 2 * ((ct.b : ℝ) ^ ct.ν) ^ mu ct.d := by rw [← hXr]; exact hMle
      have hsm := claimP_eq6_small ct.b hb ct.ν (L.length + 2) s' (mu ct.d) c0 Kc ee hμ hKc
        (M : ℝ) (((hasseDeriv (L.length + 2 + (j + t)) ct.P).eval x : ℤ) : ℝ)
        (Nat.cast_nonneg _) hMle' hasse' D hDfin
      have hφ : ct.phi (L.length + 2, j + t, D) x M =
          (M : ℝ) ^ (L.length + 2) *
            (((hasseDeriv (L.length + 2 + (j + t)) ct.P).eval x : ℤ) : ℝ) /
              (ct.b : ℝ) ^ D := rfl
      have hUge : 1 ≤ ct.Xr ^ (ct.Δ / 10) := Real.one_le_rpow hX1 (by positivity)
      have hUN : (ct.Xr ^ (ct.Δ / 10)) ^ (L.length + j + t + 2) ≤
          (ct.Xr ^ (ct.Δ / 10)) ^ ct.d :=
        pow_le_pow_right₀ hUge (by omega)
      have h2r : (2 : ℝ) ^ (L.length + 2) ≤ 2 ^ ct.d :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have hXc : 0 ≤ ct.Xr ^ (-c0) := by positivity
      have hUd : (ct.Xr ^ (ct.Δ / 10)) ^ ct.d = ct.Xr ^ ((ct.d : ℝ) * ct.Δ / 10) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hX0.le]; congr 1; ring
      rw [← hφ, ← hXr] at hsm
      calc H4.dist1 ((cm : ℝ) * ct.phi (L.length + 2, j + t, D) x M)
          ≤ |(cm : ℝ) * ct.phi (L.length + 2, j + t, D) x M| := claim_eq6_dist1_le_abs' _
        _ = |(cm : ℝ)| * |ct.phi (L.length + 2, j + t, D) x M| := abs_mul _ _
        _ ≤ ((ct.d : ℝ) * (ct.Xr ^ (ct.Δ / 10)) ^ (L.length + j + t + 2)) *
              (2 ^ (L.length + 2) * Kc * ct.Xr ^ (-c0)) :=
            mul_le_mul hcm hsm (abs_nonneg _) (by positivity)
        _ ≤ ((ct.d : ℝ) * (ct.Xr ^ (ct.Δ / 10)) ^ ct.d) *
              (2 ^ ct.d * Kc * ct.Xr ^ (-c0)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hUN hd0.le)
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2r hKc) hXc)
              (by positivity) (by positivity)
        _ = (ct.d : ℝ) * 2 ^ ct.d * Kc *
              (ct.Xr ^ ((ct.d : ℝ) * ct.Δ / 10) * ct.Xr ^ (-c0)) := by rw [hUd]; ring
        _ ≤ _ := le_add_of_nonneg_left hB1

/-- the sum without the `h`-th coordinate, for any decidability instance. -/
lemma sum_ite_zero {n : ℕ} (h : Fin n) (f : Fin n → ℤ) (I : ∀ i : Fin n, Decidable (i = h)) :
    (∑ i : Fin n, @ite ℤ (i = h) (I i) 0 (f i)) = (∑ i : Fin n, f i) - f h := by
  have e : ∀ i, @ite ℤ (i = h) (I i) 0 (f i) = f i - @ite ℤ (i = h) (I i) (f i) 0 := by
    intro i; by_cases hi : i = h <;> simp [hi]
  rw [Finset.sum_congr rfl (fun i _ => e i), Finset.sum_sub_distrib]
  congr 1
  rw [Finset.sum_eq_single h (fun j _ hj => by simp [hj]) (fun hh => absurd (Finset.mem_univ h) hh)]
  simp

set_option maxHeartbeats 8000000 in
/-- **INT (6) for a pair label, one scale**: for the label context `ct` (polynomial `Q`) at the
base point `x`, the extra letter `δ` and the shift `w = q_h M u_h`, the remainder
`Q(x + δ + S + w) − Q(x + δ + S) − w Q'(x + δ + S)` over `b^{p_h}` is within
`d² (H_max + 2)^d B` of an integer (`B = claimP_eq6_B ct c0 K_c`). -/
theorem coreFP (ct : Ctx) (ee c0 : ℝ) (hb : 2 ≤ ct.b) (hd3 : 3 ≤ ct.d) (hΔ : 0 < ct.Δ)
    (hc0 : 0 < c0)
    (hsep : ∀ τ ∈ MC.slotsP ct,
      ((ct.d : ℝ) - τ.1 - τ.2.2.1 + τ.1 * mu ct.d + ee) * ct.ν ≤ τ.2.2.2 →
      ((ct.d : ℝ) - τ.1 - τ.2.2.1 + τ.1 * mu ct.d + ee + c0) * ct.ν ≤ τ.2.2.2)
    (Hmax : ℕ) (hH : ct.H ≤ Hmax) (e : ℕ) (hde : ct.d = e + 2)
    (x : ℤ) (Kc : ℝ) (hKc : 0 ≤ Kc)
    (hK : ∀ n ≤ ct.d, |(((hasseDeriv n ct.P).eval x : ℤ) : ℝ)| ≤
      Kc * ct.Xr ^ ((ct.d : ℝ) - n + ee))
    (M : ℕ) (hM : M ∈ ct.Mset)
    (hW : ∀ τ ∈ MC.slotsP ct, 0 < τ.2.2.2 →
      (τ.2.2.2 : ℝ) < ((ct.d : ℝ) - τ.1 - τ.2.2.1 + τ.1 * mu ct.d + ee) * ct.ν →
      H4.dist1 (ct.phi (τ.1, τ.2.2.1, τ.2.2.2) x M) < MC.sigP ct τ)
    (h : Fin ct.H) (u : Fin ct.H → ℤ) (y : ℤ)
    (hu : ∀ i, |(u i : ℝ)| ≤ ct.Xr ^ (ct.Δ / 10)) (hy' : |(y : ℝ)| ≤ ct.Xr ^ (ct.Δ / 10))
    (δ : ℤ) (hδ : |(δ : ℝ)| ≤ ct.Xr ^ (ct.Δ / 10))
    (S w : ℤ) (hSdef0 : S = (∑ i : Fin ct.H, ct.q i M * u i) - ct.q h M * u h +
      (ct.Q : ℤ) * y) (hwdef : w = ct.q h M * u h) :
    H4.dist1 (((ct.P.eval (x + (δ + S) + w) - ct.P.eval (x + (δ + S))
        - w * (derivative ct.P).eval (x + (δ + S)) : ℤ) : ℝ) / (ct.b : ℝ) ^ (ct.bd.p h))
      ≤ (ct.d : ℝ) * ((ct.d : ℝ) * (((Hmax : ℝ) + 2) ^ ct.d * claimP_eq6_B ct c0 Kc)) := by
  have hSdef : S = (∑ i : Fin ct.H, (if i = h then 0 else ct.q i M * u i)) +
      (ct.Q : ℤ) * y := by rw [hSdef0, sum_ite_zero]
  have hb1 : (1 : ℝ) ≤ ct.b := by exact_mod_cast (by omega : 1 ≤ ct.b)
  have hX1 : 1 ≤ ct.Xr := one_le_pow₀ hb1
  have hUge : 1 ≤ ct.Xr ^ (ct.Δ / 10) := Real.one_le_rpow hX1 (by positivity)
  set U : ℝ := ct.Xr ^ (ct.Δ / 10) with hUdef
  set mz : ℤ := ((1 : ℕ) : ℤ) with hmz
  have hmz1 : mz = 1 := by simp [hmz]
  set xt : ℤ := x with hxt
  set St : ℤ := δ + mz * S with hSt
  set Wt : ℤ := mz * w with hWt
  have hgoal1 : x + (δ + S) = xt + St := by rw [hSt, hmz1, one_mul]
  have hgoal2 : w = Wt := by rw [hWt, hmz1, one_mul]
  rw [hgoal1, hgoal2]
  set t := claim_eq6_t (ct.b : ℤ) ct.A (fun l : Fin ct.H => ct.bd.a l) M u y with htdef
  set tf := MC.tF (ct.b : ℤ) ct.A (fun l : Fin ct.H => ct.bd.a l) M u y mz δ with htfdef
  have hSf := claim_eq6_S h (fun i => ct.q i M * u i) ((ct.Q : ℤ) * y) t
    (by simp [htdef, claim_eq6_t, Ctx.Q]) (fun l => by simp [htdef, claim_eq6_t, Ctx.q])
  have hsw : S + w = ∑ c, t c := by rw [hSdef, hwdef]; exact hSf.1
  have hsumF : ∑ c, tf c = δ + mz * ∑ c, t c := by
    rw [Fintype.sum_option, Finset.mul_sum]
    simp [htfdef, MC.tF, htdef]
  have htw : t (some h) = w := by
    rw [hwdef]; simp [htdef, claim_eq6_t, Ctx.q]
  have hV : St + Wt = ∑ c, tf c := by
    rw [hsumF, ← hsw, hSt, hWt]; ring
  have hS' : St = ∑ c ∈ univ.erase (some (some h)), tf c := by
    rw [Finset.sum_erase_eq_sub (mem_univ _), hsumF, ← hsw]
    have : tf (some (some h)) = mz * w := by
      rw [← htw]; simp [htfdef, MC.tF, htdef]
    rw [this, hSt]; ring
  have hdec := claim_eq6_decomp ct.P e hde xt St Wt
  have key : ∀ n k, (St + Wt) ^ (n - k) * St ^ k =
      ∑ g ∈ Fintype.piFinset (fun i : Fin (n - k + k) =>
        if i.val < n - k then (univ : Finset (Option (Option (Fin ct.H))))
        else univ.erase (some (some h))),
        ∏ i, tf (g i) := by
    intro n k
    rw [hV, hS']
    exact claim_eq6_expand univ (univ.erase (some (some h))) tf (n - k) k
  have hRint : ct.P.eval (xt + St + Wt) - ct.P.eval (xt + St) -
      Wt * (derivative ct.P).eval (xt + St) =
      ∑ n ∈ range (e + 1), ∑ k ∈ range (n + 1), ∑ g ∈ Fintype.piFinset (fun i : Fin (n - k + k) =>
        if i.val < n - k then (univ : Finset (Option (Option (Fin ct.H))))
        else univ.erase (some (some h))),
        ((hasseDeriv (n + 2) ct.P).eval xt * (Wt ^ 2 * (((k : ℤ) + 1) * ∏ i, tf (g i)))) := by
    rw [hdec]
    refine sum_congr rfl fun n _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [key n k, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  have hBnn : 0 ≤ claimP_eq6_B ct c0 Kc := by
    unfold claimP_eq6_B
    have : (0 : ℝ) ≤ ct.Xr := by unfold Ctx.Xr; positivity
    positivity
  have hterm : ∀ n ∈ range (e + 1), ∀ k ∈ range (n + 1), ∀ g ∈
      Fintype.piFinset (fun i : Fin (n - k + k) =>
        if i.val < n - k then (univ : Finset (Option (Option (Fin ct.H))))
        else univ.erase (some (some h))),
      H4.dist1 ((((hasseDeriv (n + 2) ct.P).eval xt * (Wt ^ 2 * (((k : ℤ) + 1) *
        ∏ i, tf (g i))) : ℤ) : ℝ) / (ct.b : ℝ) ^ (ct.bd.p h)) ≤ claimP_eq6_B ct c0 Kc := by
    intro n hn k hk g _
    have hn' := mem_range.1 hn
    have hk' := mem_range.1 hk
    obtain ⟨L, j, tt, c, hlen, hc, hp⟩ := MC.prodF (ct.b : ℤ) ct.A
      (fun l : Fin ct.H => ct.bd.a l) M u y mz δ U hUge hu hy' hδ (n - k + k) g
    have hmj : n + 2 = L.length + 2 + (j + tt) := by omega
    have hnn : L.length + 2 + j + tt ≤ ct.d := by omega
    have hw' : Wt = mz * ((ct.b : ℤ) ^ (ct.bd.a h) * (M : ℤ) * u h) := by
      rw [hWt, hwdef]; rfl
    rw [hp, hw', hmj]
    have hval := MC.valF ct.b (by omega) (ct.bd.p h) (ct.bd.a h) ct.A
      (L.map (fun l : Fin ct.H => ct.bd.a l)).sum j L.length M 1 (u h) c ((k : ℤ) + 1)
      ((hasseDeriv (L.length + 2 + (j + tt)) ct.P).eval xt)
    rw [hval]
    have hcm : |((((k : ℤ) + 1) * (c * u h ^ 2) : ℤ) : ℝ)| ≤
        (ct.d : ℝ) * U ^ (L.length + j + tt + 2) := by
      push_cast
      rw [abs_mul, abs_mul, abs_pow]
      have hk1 : |((k : ℝ) + 1)| ≤ ct.d := by
        rw [abs_of_nonneg (by positivity)]
        exact_mod_cast (by omega : k + 1 ≤ ct.d)
      have hcl : |(c : ℝ)| ≤ U ^ (L.length + j + tt) := by rw [hlen]; exact hc
      calc |(k : ℝ) + 1| * (|(c : ℝ)| * |(u h : ℝ)| ^ 2)
          ≤ (ct.d : ℝ) * (U ^ (L.length + j + tt) * U ^ 2) :=
            mul_le_mul hk1 (mul_le_mul hcl (pow_le_pow_left₀ (abs_nonneg _) (hu h) 2)
              (by positivity) (by positivity)) (by positivity) (by positivity)
        _ = (ct.d : ℝ) * U ^ (L.length + j + tt + 2) := by ring
    have hphi : ((M : ℝ) ^ (L.length + 2) * ((1 : ℕ) : ℝ) ^ (L.length + 2 + j) *
        (((hasseDeriv (L.length + 2 + (j + tt)) ct.P).eval xt : ℤ) : ℝ) /
        (ct.b : ℝ) ^ ((ct.bd.p h : ℤ) - 2 * (ct.bd.a h : ℤ)
          - (((L.map (fun l : Fin ct.H => ct.bd.a l)).sum : ℕ) : ℤ) - (j : ℤ) * ct.A)) =
        ct.phi (L.length + 2, j + tt, (ct.bd.p h : ℤ) - 2 * (ct.bd.a h : ℤ)
          - (((L.map (fun l : Fin ct.H => ct.bd.a l)).sum : ℕ) : ℤ) - (j : ℤ) * ct.A) x M := by
      unfold Ctx.phi; simp [hxt]
    rw [hphi]
    exact termFP ct ee c0 hb hd3 hΔ hc0 hsep x Kc hKc hK M hM hW h L j tt hnn _ hcm
  rw [hRint]
  simp only [Int.cast_sum, Finset.sum_div]
  refine (claim_eq6_dist1_sum_le _ _).trans ?_
  have hX0 : 0 ≤ ((Hmax : ℝ) + 2) ^ ct.d * claimP_eq6_B ct c0 Kc := by positivity
  have step : ∀ n ∈ range (e + 1), H4.dist1 (∑ k ∈ range (n + 1), ∑ g ∈
      Fintype.piFinset (fun i : Fin (n - k + k) =>
        if i.val < n - k then (univ : Finset (Option (Option (Fin ct.H))))
        else univ.erase (some (some h))),
      (((hasseDeriv (n + 2) ct.P).eval xt * (Wt ^ 2 * (((k : ℤ) + 1) * ∏ i, tf (g i))) : ℤ) : ℝ)
        / (ct.b : ℝ) ^ (ct.bd.p h)) ≤
        ct.d * (((Hmax : ℝ) + 2) ^ ct.d * claimP_eq6_B ct c0 Kc) := by
    intro n hn
    have hn' := mem_range.1 hn
    refine (claim_eq6_dist1_sum_le _ _).trans ?_
    calc ∑ k ∈ range (n + 1), H4.dist1 (∑ g ∈
          Fintype.piFinset (fun i : Fin (n - k + k) =>
            if i.val < n - k then (univ : Finset (Option (Option (Fin ct.H))))
            else univ.erase (some (some h))),
          (((hasseDeriv (n + 2) ct.P).eval xt * (Wt ^ 2 * (((k : ℤ) + 1) * ∏ i, tf (g i))) : ℤ)
            : ℝ) / (ct.b : ℝ) ^ (ct.bd.p h))
        ≤ ∑ k ∈ range (n + 1), (((Hmax : ℝ) + 2) ^ ct.d * claimP_eq6_B ct c0 Kc) := by
          refine sum_le_sum fun k hk => ?_
          have hk' := mem_range.1 hk
          refine (claim_eq6_dist1_sum_le _ _).trans ?_
          calc _ ≤ ∑ g ∈ Fintype.piFinset (fun i : Fin (n - k + k) =>
                if i.val < n - k then (univ : Finset (Option (Option (Fin ct.H))))
                else univ.erase (some (some h))),
                claimP_eq6_B ct c0 Kc := sum_le_sum fun g hg => hterm n hn k hk g hg
            _ = _ := by rw [sum_const, nsmul_eq_mul]
            _ ≤ ((Hmax : ℝ) + 2) ^ ct.d * claimP_eq6_B ct c0 Kc := by
                apply mul_le_mul_of_nonneg_right _ hBnn
                have := MC.cardF ct.H Hmax (n - k + k) ct.d hH (by omega) (n - k) (some (some h))
                exact_mod_cast this
      _ = ((n : ℝ) + 1) * (((Hmax : ℝ) + 2) ^ ct.d * claimP_eq6_B ct c0 Kc) := by
          rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
      _ ≤ ct.d * (((Hmax : ℝ) + 2) ^ ct.d * claimP_eq6_B ct c0 Kc) := by
          apply mul_le_mul_of_nonneg_right _ hX0
          exact_mod_cast (by omega : n + 1 ≤ ct.d)
  calc _ ≤ ∑ n ∈ range (e + 1), (ct.d : ℝ) * (((Hmax : ℝ) + 2) ^ ct.d * claimP_eq6_B ct c0 Kc) :=
        sum_le_sum step
    _ = ((e : ℝ) + 1) * ((ct.d : ℝ) * (((Hmax : ℝ) + 2) ^ ct.d * claimP_eq6_B ct c0 Kc)) := by
        rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
    _ ≤ (ct.d : ℝ) * ((ct.d : ℝ) * (((Hmax : ℝ) + 2) ^ ct.d * claimP_eq6_B ct c0 Kc)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast (by omega : e + 1 ≤ ct.d)

end CSP

end

end H4P.HL.UR.DC.IntMCPD

#print axioms H4P.HL.UR.DC.IntMCPD.CSP.termFP
#print axioms H4P.HL.UR.DC.IntMCPD.CSP.coreFP
