import DigitSums.H4P.HL.UR.CubeBox.IntMCCauchyA

/-!
# INT (6) for every label on the `S⁺` support: the sum over the expansion (G3-CORNERS §5)

`MC.coreF`: for the label `P(m · + ρ ι)` at `z = x + S` (`S` the other coordinates), with the
shift `w = q_h M u_h`, on the support of `W⁺` (`hW`), the nonlinear remainder
`P(m(z + w) + ρ ι) − P(m z + ρ ι) − m w P'(m z + ρ ι)`, divided by `b^{p_h}`, is within
`d² (H_max + 2)^d B` of an integer, `B = MC.BF` (the INT bound with `KP ↦ KP (2b)^d b^d`). This is
`claim_eq6_core` with base point `x̃ = m x + ρ₀`, the extra letter `δ = ρ ι − ρ₀` (`MC.tF`), and
`MC.termF` in place of `claim_eq6_term`.
-/

open Finset Polynomial

namespace H4P.HL.UR.DC.IntMC

open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.MultiCorner
open H4 H4.Int H4.IntU
open scoped Classical

namespace MC

theorem cardF (H Hmax N d : ℕ) (hH : H ≤ Hmax) (hN : N ≤ d) (pp : ℕ)
    (h0 : Option (Option (Fin H))) :
    (Fintype.piFinset (fun i : Fin N =>
      if i.val < pp then (univ : Finset (Option (Option (Fin H)))) else univ.erase h0)).card
      ≤ (Hmax + 2) ^ d := by
  rw [Fintype.card_piFinset]
  calc ∏ i : Fin N, (if i.val < pp then (univ : Finset (Option (Option (Fin H)))) else
          univ.erase h0).card
      ≤ ∏ _i : Fin N, (Hmax + 2) := by
        apply Finset.prod_le_prod'
        intro i _
        have h1 : (univ : Finset (Option (Option (Fin H)))).card = H + 2 := by simp
        split_ifs
        · omega
        · have := Finset.card_erase_le (s := (univ : Finset (Option (Option (Fin H))))) (a := h0)
          omega
    _ = (Hmax + 2) ^ N := by simp
    _ ≤ (Hmax + 2) ^ d := Nat.pow_le_pow_right (by omega) hN

variable (ct : Ctx) {q : ℕ} (m : ℕ) (ρ : (Fin q → Bool) → ℤ)

set_option maxHeartbeats 8000000 in
/-- **INT (6) for a label, one scale** (G3-CORNERS §5, NEW ARGUMENT). -/
theorem coreF (c0 : ℝ) (l' : ℕ) (hy : claim_eq6_Hyps ct c0 l')
    (hSP : SepOKPlus ct.d ct.pr.m ct.pr.E ct.pr.a0 c0 l')
    (hm1 : 1 ≤ m) (hmb : m ≤ ct.b) (hρ0 : |(ρ (lab0 q) : ℝ)| ≤ ct.Xr)
    (Hmax : ℕ) (hH : ct.H ≤ Hmax) (e : ℕ) (hde : ct.d = e + 2)
    (x : ℤ) (hx0 : 0 ≤ x) (hx4 : x < 4 * (ct.Xn : ℤ)) (M : ℕ) (hM : M ∈ ct.Mset)
    (hW : ∀ τ ∈ activeP ct, H4.dist1 (phiP ct m ρ τ x M) < sigP ct τ)
    (h : Fin ct.H) (u : Fin ct.H → ℤ) (y : ℤ)
    (hu : ∀ i, |(u i : ℝ)| ≤ ct.Xr ^ (ct.Δ / 10)) (hy' : |(y : ℝ)| ≤ ct.Xr ^ (ct.Δ / 10))
    (δ : ℤ) (hδ : |(δ : ℝ)| ≤ ct.Xr ^ (ct.Δ / 10))
    (S w : ℤ) (hSdef : S = (∑ i : Fin ct.H, (if i = h then 0 else ct.q i M * u i)) +
      (ct.Q : ℤ) * y) (hwdef : w = ct.q h M * u h) :
    H4.dist1 (((ct.P.eval ((m : ℤ) * x + ρ (lab0 q) + (δ + (m : ℤ) * S) + (m : ℤ) * w)
        - ct.P.eval ((m : ℤ) * x + ρ (lab0 q) + (δ + (m : ℤ) * S))
        - (m : ℤ) * w * (derivative ct.P).eval ((m : ℤ) * x + ρ (lab0 q) + (δ + (m : ℤ) * S))
        : ℤ) : ℝ) / (ct.b : ℝ) ^ (ct.bd.p h))
      ≤ (ct.d : ℝ) * ((ct.d : ℝ) * (((Hmax : ℝ) + 2) ^ ct.d * BF ct c0)) := by
  have hb1 : (1 : ℝ) ≤ ct.b := by exact_mod_cast (by have := hy.hb; omega : 1 ≤ ct.b)
  have hX1 : 1 ≤ ct.Xr := one_le_pow₀ hb1
  have hUge : 1 ≤ ct.Xr ^ (ct.Δ / 10) := Real.one_le_rpow hX1 (by have := hy.hΔ; positivity)
  set U : ℝ := ct.Xr ^ (ct.Δ / 10) with hUdef
  set mz : ℤ := (m : ℤ) with hmz
  set xt : ℤ := mz * x + ρ (lab0 q) with hxt
  set St : ℤ := δ + mz * S with hSt
  set Wt : ℤ := mz * w with hWt
  set t := claim_eq6_t (ct.b : ℤ) ct.A (fun l : Fin ct.H => ct.bd.a l) M u y with htdef
  set tf := tF (ct.b : ℤ) ct.A (fun l : Fin ct.H => ct.bd.a l) M u y mz δ with htfdef
  have hSf := claim_eq6_S h (fun i => ct.q i M * u i) ((ct.Q : ℤ) * y) t
    (by simp [htdef, claim_eq6_t, Ctx.Q]) (fun l => by simp [htdef, claim_eq6_t, Ctx.q])
  have hsw : S + w = ∑ c, t c := by rw [hSdef, hwdef]; exact hSf.1
  have hsumF : ∑ c, tf c = δ + mz * ∑ c, t c := by
    rw [Fintype.sum_option, Finset.mul_sum]
    simp [htfdef, tF, htdef]
  have htw : t (some h) = w := by
    rw [hwdef]; simp [htdef, claim_eq6_t, Ctx.q]
  have hV : St + Wt = ∑ c, tf c := by
    rw [hsumF, ← hsw, hSt, hWt]; ring
  have hS' : St = ∑ c ∈ univ.erase (some (some h)), tf c := by
    rw [Finset.sum_erase_eq_sub (mem_univ _), hsumF, ← hsw]
    have : tf (some (some h)) = mz * w := by
      rw [← htw]; simp [htfdef, tF, htdef]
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
  have hRint : ct.P.eval (xt + St + Wt) - ct.P.eval (xt + St) - Wt * (derivative ct.P).eval (xt + St) =
      ∑ n ∈ range (e + 1), ∑ k ∈ range (n + 1), ∑ g ∈ Fintype.piFinset (fun i : Fin (n - k + k) =>
        if i.val < n - k then (univ : Finset (Option (Option (Fin ct.H))))
        else univ.erase (some (some h))),
        ((hasseDeriv (n + 2) ct.P).eval xt * (Wt ^ 2 * (((k : ℤ) + 1) * ∏ i, tf (g i)))) := by
    rw [hdec]
    refine sum_congr rfl fun n _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [key n k, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  have hBnn : 0 ≤ BF ct c0 := BF_nonneg ct c0 (by have := hy.hb; omega)
  have hterm : ∀ n ∈ range (e + 1), ∀ k ∈ range (n + 1), ∀ g ∈
      Fintype.piFinset (fun i : Fin (n - k + k) =>
        if i.val < n - k then (univ : Finset (Option (Option (Fin ct.H))))
        else univ.erase (some (some h))),
      H4.dist1 ((((hasseDeriv (n + 2) ct.P).eval xt * (Wt ^ 2 * (((k : ℤ) + 1) *
        ∏ i, tf (g i))) : ℤ) : ℝ) / (ct.b : ℝ) ^ (ct.bd.p h)) ≤ BF ct c0 := by
    intro n hn k hk g _
    have hn' := mem_range.1 hn
    have hk' := mem_range.1 hk
    obtain ⟨L, j, tt, c, hlen, hc, hp⟩ := prodF (ct.b : ℤ) ct.A
      (fun l : Fin ct.H => ct.bd.a l) M u y mz δ U hUge hu hy' hδ (n - k + k) g
    have hmj : n + 2 = L.length + 2 + (j + tt) := by omega
    have hnn : L.length + 2 + j + tt ≤ ct.d := by omega
    have hw' : Wt = mz * ((ct.b : ℤ) ^ (ct.bd.a h) * (M : ℤ) * u h) := by
      rw [hWt, hwdef]; rfl
    rw [hp, hw', hmj]
    have hval := valF ct.b (by have := hy.hb; omega) (ct.bd.p h) (ct.bd.a h) ct.A
      (L.map (fun l : Fin ct.H => ct.bd.a l)).sum j L.length M m (u h) c ((k : ℤ) + 1)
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
    exact termF ct m ρ c0 l' hy hSP hm1 hmb hρ0 x hx0 hx4 M hM hW h L j tt hnn _ hcm
  rw [hRint]
  simp only [Int.cast_sum, Finset.sum_div]
  refine (claim_eq6_dist1_sum_le _ _).trans ?_
  have hX0 : 0 ≤ ((Hmax : ℝ) + 2) ^ ct.d * BF ct c0 := by positivity
  have step : ∀ n ∈ range (e + 1), H4.dist1 (∑ k ∈ range (n + 1), ∑ g ∈
      Fintype.piFinset (fun i : Fin (n - k + k) =>
        if i.val < n - k then (univ : Finset (Option (Option (Fin ct.H))))
        else univ.erase (some (some h))),
      (((hasseDeriv (n + 2) ct.P).eval xt * (Wt ^ 2 * (((k : ℤ) + 1) * ∏ i, tf (g i))) : ℤ) : ℝ)
        / (ct.b : ℝ) ^ (ct.bd.p h)) ≤ ct.d * (((Hmax : ℝ) + 2) ^ ct.d * BF ct c0) := by
    intro n hn
    have hn' := mem_range.1 hn
    refine (claim_eq6_dist1_sum_le _ _).trans ?_
    calc ∑ k ∈ range (n + 1), H4.dist1 (∑ g ∈
          Fintype.piFinset (fun i : Fin (n - k + k) =>
            if i.val < n - k then (univ : Finset (Option (Option (Fin ct.H))))
            else univ.erase (some (some h))),
          (((hasseDeriv (n + 2) ct.P).eval xt * (Wt ^ 2 * (((k : ℤ) + 1) * ∏ i, tf (g i))) : ℤ)
            : ℝ) / (ct.b : ℝ) ^ (ct.bd.p h))
        ≤ ∑ k ∈ range (n + 1), (((Hmax : ℝ) + 2) ^ ct.d * BF ct c0) := by
          refine sum_le_sum fun k hk => ?_
          have hk' := mem_range.1 hk
          refine (claim_eq6_dist1_sum_le _ _).trans ?_
          calc _ ≤ ∑ g ∈ Fintype.piFinset (fun i : Fin (n - k + k) =>
                if i.val < n - k then (univ : Finset (Option (Option (Fin ct.H))))
                else univ.erase (some (some h))),
                BF ct c0 := sum_le_sum fun g hg => hterm n hn k hk g hg
            _ = _ := by rw [sum_const, nsmul_eq_mul]
            _ ≤ ((Hmax : ℝ) + 2) ^ ct.d * BF ct c0 := by
                apply mul_le_mul_of_nonneg_right _ hBnn
                have := cardF ct.H Hmax (n - k + k) ct.d hH (by omega) (n - k) (some (some h))
                exact_mod_cast this
      _ = ((n : ℝ) + 1) * (((Hmax : ℝ) + 2) ^ ct.d * BF ct c0) := by
          rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
      _ ≤ ct.d * (((Hmax : ℝ) + 2) ^ ct.d * BF ct c0) := by
          apply mul_le_mul_of_nonneg_right _ hX0
          exact_mod_cast (by omega : n + 1 ≤ ct.d)
  calc _ ≤ ∑ n ∈ range (e + 1), (ct.d : ℝ) * (((Hmax : ℝ) + 2) ^ ct.d * BF ct c0) :=
        sum_le_sum step
    _ = ((e : ℝ) + 1) * ((ct.d : ℝ) * (((Hmax : ℝ) + 2) ^ ct.d * BF ct c0)) := by
        rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
    _ ≤ (ct.d : ℝ) * ((ct.d : ℝ) * (((Hmax : ℝ) + 2) ^ ct.d * BF ct c0)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast (by omega : e + 1 ≤ ct.d)

end MC

end H4P.HL.UR.DC.IntMC

#print axioms H4P.HL.UR.DC.IntMC.MC.cardF
#print axioms H4P.HL.UR.DC.IntMC.MC.coreF
