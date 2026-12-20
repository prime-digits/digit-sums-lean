import DigitSums.H4P.HL.UR.CubeBox.IntMCPD_StabCore

/-!
# App. G, pairs (`d ≥ 3`): the label contexts `labC k lab0` and `SepOK⁺` for INT §5

* `hasse_comp_eval`: `(Q(X + a))^{[n]}(z) = Q^{[n]}(z + a)`;
* `labC_deg`, `labC_congr`: the label context has the base degree, slots, `S⁺` slots, widths,
  `M`-set and `Δ`;
* `labC_hK`: `|(Q_k(X + ρ₀))^{[n]}(z)| ≤ K_l X^{d − n + dt}` on `|z| ≤ 5bX` (`k ≤ 2X^t`, `|ρ₀| ≤ X`),
  `K_l = claimP_stability_Kl P (6b)`;
* `stPP_sep`: separation for the `S⁺` pair threshold `d − r − j' + rμ + ds` (port of
  `claimP_stability_sep` with the second `SepOKPPlus` target).
All PROVED, standard axioms.
-/

open Finset Polynomial
open scoped Classical
set_option linter.unusedVariables false

namespace H4P.HL.UR.DC.IntMCPD

open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.MultiCorner H4P.HL.UR.DC.IntMC H4P.HL.UR.DC.IntMCP
open H4 H4.Int H4.IntP H4.IntPU

noncomputable section

lemma hasse_comp_eval (p : ℤ[X]) (a z : ℤ) (n : ℕ) :
    (hasseDeriv n (p.comp (Polynomial.X + Polynomial.C a))).eval z = (hasseDeriv n p).eval (z + a) := by
  rw [← taylor_apply, ← taylor_coeff, ← taylor_coeff, taylor_taylor]

lemma labC_deg (pc : PCtx) {q : ℕ} (ρ : (Fin q → Bool) → ℤ) (k : ℕ) (hk : k ≠ 0) (ι : Fin q → Bool) :
    (PMC.labC pc ρ k ι).d = pc.base.d := by
  show ((Pk pc.P k).comp (Polynomial.X + Polynomial.C (ρ ι))).natDegree = pc.P.natDegree
  rw [natDegree_comp, natDegree_X_add_C, mul_one]
  exact claimP_stability_Pk_deg pc.P k hk

lemma labC_congr (pc : PCtx) {q : ℕ} (ρ : (Fin q → Bool) → ℤ) (k : ℕ) (hk : k ≠ 0)
    (ι : Fin q → Bool) :
    (PMC.labC pc ρ k ι).d = pc.base.d ∧ (PMC.labC pc ρ k ι).slots = pc.base.slots ∧
      MC.slotsP (PMC.labC pc ρ k ι) = MC.slotsP pc.base ∧
      MC.sigP (PMC.labC pc ρ k ι) = MC.sigP pc.base ∧
      (PMC.labC pc ρ k ι).Mset = pc.base.Mset ∧ (PMC.labC pc ρ k ι).Δ = pc.base.Δ ∧
      (PMC.labC pc ρ k ι).Xr = pc.base.Xr := by
  have hd := labC_deg pc ρ k hk ι
  obtain ⟨hs, -, hM, hΔ⟩ := claimP_stability_congr (PMC.labC pc ρ k ι) pc.base rfl rfl rfl rfl hd
  refine ⟨hd, hs, ?_, ?_, hM, hΔ, rfl⟩
  · unfold MC.slotsP; rw [hs, hd]
  · funext τ; unfold MC.sigP; rw [hΔ]; rfl

lemma labC_hK (pc : PCtx) {q : ℕ} (ρ : (Fin q → Bool) → ℤ) (k : ℕ) (hk : k ≠ 0)
    (hb : 2 ≤ pc.b) (ht : 0 ≤ pc.t) (hkT : (k : ℝ) ≤ 2 * pc.Xr ^ pc.t)
    (hρ : |((ρ (lab0 q) : ℤ) : ℝ)| ≤ pc.Xr) :
    ∀ z : ℤ, |(z : ℝ)| ≤ 5 * (pc.b : ℝ) * pc.Xr → ∀ n ≤ (PMC.labC pc ρ k (lab0 q)).d,
      |(((hasseDeriv n (PMC.labC pc ρ k (lab0 q)).P).eval z : ℤ) : ℝ)|
        ≤ claimP_stability_Kl pc.P (6 * pc.b) * (PMC.labC pc ρ k (lab0 q)).Xr ^
          (((PMC.labC pc ρ k (lab0 q)).d : ℝ) - n + pc.d * pc.t) := by
  intro z hz n hn
  have hd := labC_deg pc ρ k hk (lab0 q)
  rw [hd] at hn ⊢
  have hX1 : 1 ≤ pc.Xr := claim_stability_Xr_ge pc.base hb
  have hbr : (2 : ℝ) ≤ pc.b := by exact_mod_cast hb
  have e : (hasseDeriv n (PMC.labC pc ρ k (lab0 q)).P).eval z
      = (hasseDeriv n (Pk pc.P k)).eval (z + ρ (lab0 q)) := hasse_comp_eval _ _ _ _
  rw [e]
  have hz' : |((z + ρ (lab0 q) : ℤ) : ℝ)| ≤ (6 * pc.b) * pc.Xr := by
    push_cast
    have := abs_add_le (z : ℝ) ((ρ (lab0 q) : ℤ) : ℝ)
    nlinarith
  exact claimP_stability_hK pc.P k hk pc.Xr (6 * pc.b) pc.t hX1 (by linarith) ht hkT _ hz' n hn

set_option maxHeartbeats 1000000 in
/-- separation for the `S⁺` pair threshold: a slot `(r, j, j', D)` above its boundary
`(d − r − j' + rμ + ds)ν` is above it by `c₀ν` (port of `claimP_stability_sep`, from `SepOK⁺`). -/
lemma stPP_sep (ct : Ctx) (hd : 3 ≤ ct.d) (s : ℝ)
    (hB : BandsOKP ct.P ct.pr ct.ν s ct.bd)
    (c0 : ℝ) (l' : ℕ) (hS : SepOKPPlus ct.d ct.pr.m ct.pr.E ct.pr.a0 c0 l' s) (hk : l' ≤ ct.pr.k)
    (ha1 : lam ct.d ≤ ct.pr.a0) (hm1 : 1 ≤ ct.pr.m) (hν1 : 1 ≤ ct.ν)
    (hνc : ((ct.d : ℝ) + 1) < c0 * ct.ν) :
    ∀ τ ∈ MC.slotsP ct, ((ct.d : ℝ) - τ.1 - τ.2.2.1 + τ.1 * mu ct.d + ct.d * s) * ct.ν ≤ τ.2.2.2 →
      ((ct.d : ℝ) - τ.1 - τ.2.2.1 + τ.1 * mu ct.d + ct.d * s + c0) * ct.ν ≤ τ.2.2.2 := by
  intro τ hτ hge
  obtain ⟨r, j, j', D⟩ := τ
  obtain ⟨hτs, hjj, hrj'⟩ := MC.mem_slotsP ct hτ
  simp only at hge hτs hjj hrj' ⊢
  obtain ⟨h2, hrj, h, hh, F, hF, hD⟩ := (claim_stability_mem_slots ct _).mp hτs
  simp only at h2 hrj hF hD
  simp only [Ctx.d] at *
  have hΔ : 0 < Dl ct.P.natDegree ct.pr := claim_stability_Dl_pos _ (by omega) _ hm1
  have hlam : 0 < lam ct.P.natDegree := claim_stability_lam_pos _ (by omega)
  set m := ct.pr.m
  set k := ct.pr.k
  set ν := ct.ν
  set a0 := ct.pr.a0
  set lm := lam ct.P.natDegree
  have hmk : (0 : ℝ) < (m : ℝ) ^ k := pow_pos (by exact_mod_cast hm1) _
  have hνr : (1 : ℝ) ≤ ν := by exact_mod_cast hν1
  have hdata : ∀ g, ∃ e : ℕ, g < ct.H → e ∈ digitSet m ct.pr.E k ∧
      (ct.bd.a g : ℝ) ≤ (a0 + lm * e / (m : ℝ) ^ k) * ν ∧
      (a0 + lm * e / (m : ℝ) ^ k) * ν - 1 < ct.bd.a g := by
    intro g
    by_cases hg : g < ct.H
    · obtain ⟨_, _, _, _, l, _, _, e, he, e', _, _, hag⟩ := (hB.2.2.2.2 g hg)
      refine ⟨e, fun _ => ⟨he, ?_, ?_⟩⟩
      · rw [hag]; apply Nat.floor_le
        exact mul_nonneg (by have : 0 ≤ lm * e / (m:ℝ)^k :=
                               div_nonneg (mul_nonneg hlam.le (Nat.cast_nonneg _)) hmk.le
                             linarith) (by positivity)
      · rw [hag]; have := Nat.lt_floor_add_one ((a0 + lm * e / (m : ℝ) ^ k) * ν); linarith
    · exact ⟨0, fun h' => absurd h' hg⟩
  choose Ee hEe using hdata
  obtain ⟨_, _, _, _, l, hl0, hl1, e, he, e', he', hph, hah⟩ := (hB.2.2.2.2 h hh)
  set v := 2 * lm * (l + ((e : ℝ) - e') / (m : ℝ) ^ k) * ν with hv
  have hp0 := claimP_stability_p_pos ct.P ct.pr ct.ν s ct.bd hB hΔ hν1 h hh
  have hv0 : 0 ≤ v := by
    by_contra hc; push_neg at hc
    have : ct.bd.p h = 0 := by rw [hph]; exact Nat.ceil_eq_zero.mpr hc.le
    omega
  have hp1 : v ≤ ct.bd.p h := by rw [hph]; exact Nat.le_ceil _
  have hp2 : (ct.bd.p h : ℝ) < v + 1 := by rw [hph]; exact Nat.ceil_lt_add_one hv0
  set w := (a0 + lm * e / (m : ℝ) ^ k) * ν with hw
  have hw0 : 0 ≤ w := by
    have : 0 ≤ lm * e / (m : ℝ) ^ k := div_nonneg (mul_nonneg hlam.le (Nat.cast_nonneg _)) hmk.le
    exact mul_nonneg (by linarith) (by positivity)
  have ha1' : (ct.bd.a h : ℝ) ≤ w := by rw [hah]; exact Nat.floor_le hw0
  have ha2' : w - 1 < (ct.bd.a h : ℝ) := by
    rw [hah]; have := Nat.lt_floor_add_one w; linarith
  have hA0 : (0 : ℝ) ≤ 0.9 * ν := by positivity
  have hA1 : (ct.A : ℝ) ≤ 0.9 * ν := Nat.floor_le hA0
  have hA2 : 0.9 * ν - 1 < (ct.A : ℝ) := by
    have := Nat.lt_floor_add_one ((0.9 : ℝ) * ν); unfold Ctx.A Aex; linarith
  set wF : ℕ → ℝ := fun q => (a0 + lm * (Ee (F q) : ℝ) / (m : ℝ) ^ k) * ν
  have hsum1 : ∑ q ∈ range (r - 2), (ct.bd.a (F q) : ℝ) ≤ ∑ q ∈ range (r - 2), wF q :=
    Finset.sum_le_sum fun q hq => (hEe (F q) (hF q (Finset.mem_range.mp hq))).2.1
  have hsum2 : ∑ q ∈ range (r - 2), wF q - (r - 2 : ℕ) ≤ ∑ q ∈ range (r - 2), (ct.bd.a (F q) : ℝ) := by
    have : ∑ q ∈ range (r - 2), (wF q - 1) ≤ ∑ q ∈ range (r - 2), (ct.bd.a (F q) : ℝ) :=
      Finset.sum_le_sum fun q hq => (hEe (F q) (hF q (Finset.mem_range.mp hq))).2.2.le
    rw [Finset.sum_sub_distrib] at this; simpa using this
  set σ : ℕ := e' + e' + ∑ q ∈ range (r - 2), Ee (F q) with hσ
  have hσmem : σ ∈ nfold (digitSet m ct.pr.E k) r := by
    obtain ⟨r0, rfl⟩ : ∃ r0, r = r0 + 2 := ⟨r - 2, by omega⟩
    have h0 := claim_stability_nfold_sum (digitSet m ct.pr.E k) (fun q => Ee (F q)) r0
      (fun q hq => (hEe (F q) (hF q (by omega))).1)
    simp only [Nat.add_sub_cancel] at hσ ⊢
    rw [hσ, show r0 + 2 = r0 + 1 + 1 by ring, nfold_succ_eq, nfold_succ_eq]
    refine Finset.mem_add.2 ⟨e' + ∑ q ∈ range r0, Ee (F q), ?_, e', he', by ring⟩
    exact Finset.mem_add.2 ⟨∑ q ∈ range r0, Ee (F q), h0, e', he', by ring⟩
  have hsep := (hS k hk r j j' h2 hjj hrj' l hl0 hl1 σ hσmem).2
  set V := 2 * lm * l - r * a0 - 0.9 * j - lm * (σ : ℝ) / (m : ℝ) ^ k with hV
  have hDr : (D : ℝ) = (ct.bd.p h : ℝ) - 2 * (ct.bd.a h : ℝ) - ∑ q ∈ range (r - 2), (ct.bd.a (F q) : ℝ)
      - j * ct.A := by rw [hD]; push_cast; ring
  have hsumw : ∑ q ∈ range (r - 2), wF q = ((r - 2 : ℕ) : ℝ) * a0 * ν
      + lm * ((∑ q ∈ range (r - 2), Ee (F q) : ℕ) : ℝ) / (m : ℝ) ^ k * ν := by
    simp only [wF]
    rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.sum_div, ← Finset.mul_sum]
    push_cast; ring
  have hr2 : ((r - 2 : ℕ) : ℝ) = r - 2 := by rw [Nat.cast_sub h2]; norm_num
  have hVν : V * ν = v - 2 * w - ∑ q ∈ range (r - 2), wF q - 0.9 * ν * j := by
    rw [hsumw, hr2, hV, hσ, hv, hw]; push_cast
    field_simp
    ring
  have hlow : V * ν ≤ D := by
    rw [hVν, hDr]
    have : (j : ℝ) * ct.A ≤ 0.9 * ν * j := by
      have : (0 : ℝ) ≤ j := by positivity
      nlinarith
    linarith
  have hup : (D : ℝ) < V * ν + (ct.P.natDegree + 1) := by
    rw [hVν, hDr]
    have hjA : 0.9 * ν * j - j ≤ (j : ℝ) * ct.A := by
      have : (0 : ℝ) ≤ j := by positivity
      nlinarith
    have hrjr : (r : ℝ) + j ≤ ct.P.natDegree := by exact_mod_cast hrj
    have : ((r - 2 : ℕ) : ℝ) + 2 + j ≤ ct.P.natDegree := by rw [hr2]; linarith
    linarith
  have hνpos : (0 : ℝ) < ν := by linarith
  rcases le_abs'.mp hsep with h' | h'
  · exfalso
    have : V * ν ≤ ((ct.P.natDegree : ℝ) - r - j' + r * mu ct.P.natDegree + ct.P.natDegree * s - c0) * ν :=
      mul_le_mul_of_nonneg_right (by linarith) hνpos.le
    have h3 : ((ct.P.natDegree : ℝ) - r - j' + r * mu ct.P.natDegree + ct.P.natDegree * s - c0) * ν
        = ((ct.P.natDegree : ℝ) - r - j' + r * mu ct.P.natDegree + ct.P.natDegree * s) * ν - c0 * ν := by
      ring
    linarith
  · have : ((ct.P.natDegree : ℝ) - r - j' + r * mu ct.P.natDegree + ct.P.natDegree * s + c0) * ν ≤ V * ν :=
      mul_le_mul_of_nonneg_right (by linarith) hνpos.le
    linarith


end

end H4P.HL.UR.DC.IntMCPD

#print axioms H4P.HL.UR.DC.IntMCPD.hasse_comp_eval
#print axioms H4P.HL.UR.DC.IntMCPD.labC_congr
#print axioms H4P.HL.UR.DC.IntMCPD.labC_hK
#print axioms H4P.HL.UR.DC.IntMCPD.stPP_sep
