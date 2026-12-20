import DigitSums.H1.D1220.SBGap

/-!
# D1220 / SB seat: `cor:small-base-smooth-middle`(b),(c) split into Section 5 node + arithmetic

Paper 1 v4.3, proof of (b) l.2517 and (c) l.2520. Both proofs run Section 5 (`sec:full-level`)
with one change: the well-factorable weight is replaced by a modulus factorization
`q = d₁ · (q/d₁)` chosen on each Type II box `(A,B)` of each top shell `x`. The paper states the
interface (l.2517): "dyadic `(D₁,D₂) ≍ (d₁(q), q/d₁(q))` satisfy `D₁/A ≤ x^{-δ}` and
`B/(D₁D₂²) ≥ x^{ε₁}`, the only properties of `(D₁,D₂)` used in Proposition `prop:high-full`
Steps 2–3 and in Proposition `prop:term-full` Step 4".

* `TypeIIFactorable`: that interface for one modulus, with explicit constants.
* `Node_FactorableLevel_b`, `Node_FactorableLevel_c`: Section 5 run over any set of moduli that are
  Type II factorable (for (c): whose `b`-coprime part is). These are the analytic nodes (the
  "Section 5 machinery" of LEAN-SPEC row 7.2); they are NOT proved here.
* `factorable_of_gf` (**proved**): every `q ≤ N^θ` in `𝒬_gf` has a Type II factorable `b`-coprime
  part; this is the whole arithmetic content of the proofs of (b),(c) (l.2517 `d₁(q)` bounds,
  l.2520 divisor-gap step).
* `spec_b_of_node`, `spec_c_gf_of_node` (**proved**): (b) and faithful (c) from the nodes.
* `spec5_of_nodes`: (b7) as frozen, from the two nodes.
-/

namespace D1220.SB

open SpecB7LargeBase Finset
open scoped Classical

set_option linter.unusedVariables false

/-- `ε₁ = min(ε, ε'/3)` (l.2517). -/
noncomputable def eps1 (ε ε' : ℝ) : ℝ := min ε (ε' / 3)
/-- Type II boxes have `A ≥ x^{ε₁/10}` (l.2517). -/
noncomputable def delta1 (ε ε' : ℝ) : ℝ := eps1 ε ε' / 10
/-- The saving exponent of `d₁/A` (l.2517: `x^{-min(ε₁/10, ε'/4)}`). -/
noncomputable def etaII (ε ε' : ℝ) : ℝ := min (delta1 ε ε') (ε' / 4)

/-- **Type II factorization interface** (l.2517). For every top shell `x ∈ [N^{1-ε'/4}, N]` and
Type II box `[A,2A) × [B,2B)` with `uv ∈ [x/b, x)` (so `AB ≥ x/(4b)`), `A ≥ x^{δ₁}`, `B ≥ x^{1/2}`,
some `d₁ ∣ q` has `B d₁ / q² ≥ x^{ε'/2}` and `d₁ ≤ 4b · A · x^{-η}`. -/
def TypeIIFactorable (b N : ℕ) (ε' δ₁ η : ℝ) (q : ℕ) : Prop :=
  ∀ x A B : ℝ, (N : ℝ) ^ (1 - ε' / 4) ≤ x → x ^ δ₁ ≤ A → x ^ (1 / 2 : ℝ) ≤ B →
    x / (4 * b) ≤ A * B →
    ∃ d : ℕ, d ∣ q ∧ x ^ (ε' / 2) * (q : ℝ) ^ 2 ≤ B * d ∧ (d : ℝ) ≤ 4 * b * A * x ^ (-η)

/-- **Node (Section 5 with modulus factorization; proof of (b), l.2517).** Over any set of moduli
`q ≤ N^θ`, `(q,W)=1`, each Type II factorable, the full polynomial cells have the log-power saving.
(The paper: top-shell decomposition `prop:struct-decomp`; Type I by `prop:high-full` Step 1;
Type II by `prop:high-full` Steps 2–3 with `γ_{d₁,d₂} = c_{d₁d₂} 1_{d₁ = d₁(d₁d₂)}`; terminal part by
`prop:term-full`(b) Steps 1–3, Subcase A, Subcase B with `(d₁(q), q/d₁(q))`, `lem:joint`,
`prop:base-endblock-char`, `lem:base-digits`(ii), Shiu, Brun–Titchmarsh, large sieve.) -/
def Node_FactorableLevel_b (weightVal : ArithWeight → ℕ → ℝ) (b r d : ℕ) (f : ArithWeight)
    (ε θ ε' A₀ : ℝ) : Prop :=
  ∃ (C : ℝ), 0 < C ∧ ∀ N : ℕ, 2 ≤ N → ∀ 𝒬 : ℕ → Prop,
    (∀ q, 𝒬 q → 1 ≤ q → (q : ℝ) ≤ (N : ℝ) ^ θ → Nat.Coprime q (rad (b * r)) →
      TypeIIFactorable b N ε' (delta1 ε ε') (etaII ε ε') q) →
    let L := Nat.ceil (Real.log (N : ℝ) / Real.log (b : ℝ))
    ∀ cell : PolyDigitCell b r d L,
      ∑ q ∈ (Finset.Icc 1 (Nat.floor ((N : ℝ) ^ θ))).filter
          (fun q => Nat.Coprime q (rad (b * r)) ∧ 𝒬 q),
        maxAPMod N q (deltaAP (weightVal f) cell.val) ≤
          C * (N : ℝ) * (Real.log (N : ℝ)) ^ (-A₀)

/-- **Node (Section 5 for `e(α s_b)` with modulus factorization; proof of (c), l.2520).** Over any
set of moduli `q ≤ N^θ` whose `b`-coprime part `q'` is Type II factorable, the uncentered
power saving holds, `(q,b) > 1` included. (The paper: the one-block cyclic-box decomposition of
`e(α s_b)` with explicit `U^k` decay, Step 0 of `prop:high-full` via `prop:sampler`, Vaughan /
`eq:mu-identity` + Type II Perron + `d₁(q')`; then removal of `q_b` through the bottom collar of
`prop:sampler`; neither `prop:term-full` nor Siegel-zero input.) -/
def Node_FactorableLevel_c (weightVal : ArithWeight → ℕ → ℝ) (b : ℕ) (f : ArithWeight)
    (ε θ ε' α : ℝ) : Prop :=
  ∃ (c : ℝ), 0 < c ∧ ∃ (C : ℝ), 0 < C ∧ ∀ N : ℕ, 2 ≤ N → ∀ 𝒬 : ℕ → Prop,
    (∀ q, 𝒬 q → 1 ≤ q → (q : ℝ) ≤ (N : ℝ) ^ θ →
      TypeIIFactorable b N ε' (delta1 ε ε') (etaII ε ε') (coPart b q)) →
    ∑ q ∈ (Finset.Icc 1 (Nat.floor ((N : ℝ) ^ θ))).filter 𝒬,
      maxAPMod N q (sumAP (weightVal f) (fun n => e (α * (digitSum b n : ℝ)))) ≤
        C * (N : ℝ) ^ (1 - c)

/-! ### The arithmetic of gap-free moduli (proved) -/

theorem coPart_eq_self {b q : ℕ} (hq : 1 ≤ q) (h : Nat.Coprime q b) : coPart b q = q := by
  unfold coPart coList
  rw [List.filter_eq_self.mpr, Nat.prod_primeFactorsList (by omega)]
  intro p hp
  have hpp := Nat.prime_of_mem_primeFactorsList hp
  have hpq := Nat.dvd_of_mem_primeFactorsList hp
  simp only [decide_eq_true_eq]
  intro hpb
  have : p ∣ 1 := by rw [← h.gcd_eq_one]; exact Nat.dvd_gcd hpq hpb
  exact hpp.one_lt.ne' (Nat.eq_one_of_dvd_one this)

theorem coprime_of_coprime_rad {q b r : ℕ} (hb : b ≠ 0) (hr : r ≠ 0)
    (h : Nat.Coprime q (rad (b * r))) : Nat.Coprime q b := by
  apply Nat.coprime_of_dvd
  intro p hp hpq hpb
  have hpr : p ∣ rad (b * r) := by
    unfold rad
    exact Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr
      ⟨hp, hpb.trans (dvd_mul_right b r), mul_ne_zero hb hr⟩)
  have : p ∣ 1 := by rw [← h.gcd_eq_one]; exact Nat.dvd_gcd hpq hpr
  exact hp.one_lt.ne' (Nat.eq_one_of_dvd_one this)

/-- **Proved (l.2517 and l.2520).** If `q' = coPart b q ≤ N^θ` and `q ∈ 𝒬_gf(N,θ,ε')`, then `q'`
is Type II factorable, for every `θ < 1/2 - 2ε'`, i.e. `ε' < (1-2θ)/4`. -/
theorem factorable_of_gf {N : ℕ} (hN : 1 ≤ N) {θ ε ε' : ℝ} (hθ0 : 0 ≤ θ) (hε : 0 < ε) (hε'0 : 0 < ε')
    (hε'1 : ε' < (1 - 2 * θ) / 4) {b q : ℕ} (hb : 1 ≤ b)
    (hq : ((coPart b q : ℕ) : ℝ) ≤ (N : ℝ) ^ θ) (hgf : InQgf N ε' b q) :
    TypeIIFactorable b N ε' (delta1 ε ε') (etaII ε ε') (coPart b q) := by
  intro x A B hx hA hB hAB
  set Q : ℝ := ((coPart b q : ℕ) : ℝ) with hQdef
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hQ0 : 0 < Q := by rw [hQdef]; exact_mod_cast coPart_pos b q
  have hθ : θ < 1 / 2 - 2 * ε' := by linarith
  have hε'4 : ε' < 1 / 4 := by linarith
  have hd1 : 0 < delta1 ε ε' := by unfold delta1 eps1; positivity
  have hη0 : 0 < etaII ε ε' := by unfold etaII; positivity
  have hηd : etaII ε ε' ≤ delta1 ε ε' := min_le_left _ _
  have hηe : etaII ε ε' ≤ ε' / 4 := min_le_right _ _
  -- `x ≥ 1`
  have hx1 : 1 ≤ x := le_trans (Real.one_le_rpow hN1 (by linarith)) hx
  have hx0 : 0 < x := by linarith
  have hA0 : 0 < A := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) hA
  have hB0 : 0 < B := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) hB
  have hbR : (1 : ℝ) ≤ b := by exact_mod_cast hb
  -- `N^a ≤ x^c` whenever `(1 - ε'/4) c ≥ a`, `c ≥ 0`.
  have hpow : ∀ a c : ℝ, 0 ≤ c → a ≤ (1 - ε' / 4) * c → (N : ℝ) ^ a ≤ x ^ c := by
    intro a c hc hac
    calc (N : ℝ) ^ a ≤ (N : ℝ) ^ ((1 - ε' / 4) * c) := Real.rpow_le_rpow_of_exponent_le hN1 hac
      _ = ((N : ℝ) ^ (1 - ε' / 4)) ^ c := by rw [Real.rpow_mul hN0.le]
      _ ≤ x ^ c := Real.rpow_le_rpow (by positivity) hx hc
  set Y : ℝ := x ^ (ε' / 2) * Q ^ 2 / B with hYdef
  have hxe : 0 < x ^ (ε' / 2) := Real.rpow_pos_of_pos hx0 _
  by_cases hY : Y ≤ 1
  · -- `d₁ = 1`
    refine ⟨1, one_dvd _, ?_, ?_⟩
    · rw [hYdef, div_le_one hB0] at hY; simpa using hY
    · have h1 : 1 ≤ A * x ^ (-etaII ε ε') := by
        have : x ^ (delta1 ε ε') * x ^ (-etaII ε ε') ≤ A * x ^ (-etaII ε ε') :=
          mul_le_mul_of_nonneg_right hA (by positivity)
        refine le_trans ?_ this
        rw [← Real.rpow_add hx0]
        exact Real.one_le_rpow hx1 (by linarith)
      push_cast
      nlinarith
  · push Not at hY
    -- `Y ≤ Q`, since `x^{ε'/2} Q ≤ x^{1/2} ≤ B`.
    have hQx : Q ≤ x ^ (1 / 2 - ε' / 2) :=
      le_trans hq (hpow θ _ (by linarith) (by nlinarith))
    have hxQ : x ^ (ε' / 2) * Q ≤ B := by
      calc x ^ (ε' / 2) * Q ≤ x ^ (ε' / 2) * x ^ (1 / 2 - ε' / 2) :=
            mul_le_mul_of_nonneg_left hQx hxe.le
        _ = x ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hx0]; ring_nf
        _ ≤ B := hB
    have hYQ : Y ≤ Q := by
      rw [hYdef, div_le_iff₀ hB0]
      calc x ^ (ε' / 2) * Q ^ 2 = (x ^ (ε' / 2) * Q) * Q := by ring
        _ ≤ B * Q := mul_le_mul_of_nonneg_right hxQ hQ0.le
        _ = Q * B := by ring
    have hne : coPart b q ≠ 1 := by
      intro h1
      have : Q = 1 := by rw [hQdef, h1]; simp
      linarith
    have hgap : GapLE ((N : ℝ) / Q ^ 2 * (N : ℝ) ^ (-ε')) (coList b q) := by
      rcases hgf with h | h
      · exact absurd h hne
      · exact h
    obtain ⟨d, hd, hYd, hdG⟩ := gf_exists_dvd hgap hne Y hY.le hYQ
    refine ⟨d, hd, ?_, ?_⟩
    · have : B * Y ≤ B * d := mul_le_mul_of_nonneg_left hYd hB0.le
      rw [hYdef, mul_div_cancel₀ _ hB0.ne'] at this
      exact this
    · -- `d ≤ G Y = N^{1-ε'} x^{ε'/2} / B ≤ 4 b A x^{-η}`
      have hGY : (N : ℝ) / Q ^ 2 * (N : ℝ) ^ (-ε') * Y = (N : ℝ) ^ (1 - ε') * x ^ (ε' / 2) / B := by
        rw [hYdef, sub_eq_add_neg, Real.rpow_add hN0, Real.rpow_one]
        field_simp
      have hNx : (N : ℝ) ^ (1 - ε') ≤ x ^ (1 - 3 * ε' / 4) :=
        hpow _ _ (by linarith) (by nlinarith)
      have hxx : x ^ (ε' / 2) * x ^ (etaII ε ε') ≤ x ^ (3 * ε' / 4) := by
        rw [← Real.rpow_add hx0]
        exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
      have hkey : (N : ℝ) ^ (1 - ε') * x ^ (ε' / 2) * x ^ (etaII ε ε') ≤ x := by
        calc (N : ℝ) ^ (1 - ε') * x ^ (ε' / 2) * x ^ (etaII ε ε')
            = (N : ℝ) ^ (1 - ε') * (x ^ (ε' / 2) * x ^ (etaII ε ε')) := by ring
          _ ≤ x ^ (1 - 3 * ε' / 4) * x ^ (3 * ε' / 4) :=
            mul_le_mul hNx hxx (by positivity) (by positivity)
          _ = x := by rw [← Real.rpow_add hx0]; ring_nf; exact Real.rpow_one x
      have hxAB : x ≤ 4 * b * (A * B) := by
        rw [div_le_iff₀ (by positivity)] at hAB; linarith
      have hxη : 0 < x ^ (etaII ε ε') := Real.rpow_pos_of_pos hx0 _
      have hfin : (N : ℝ) ^ (1 - ε') * x ^ (ε' / 2) / B ≤ 4 * b * A * x ^ (-etaII ε ε') := by
        rw [div_le_iff₀ hB0, Real.rpow_neg hx0.le]
        rw [← mul_le_mul_iff_of_pos_right hxη]
        have : 4 * (b : ℝ) * A * (x ^ (etaII ε ε'))⁻¹ * B * x ^ (etaII ε ε') = 4 * b * (A * B) := by
          field_simp
        rw [this]
        linarith
      calc (d : ℝ) ≤ (N : ℝ) / Q ^ 2 * (N : ℝ) ^ (-ε') * Y := hdG
        _ = (N : ℝ) ^ (1 - ε') * x ^ (ε' / 2) / B := hGY
        _ ≤ 4 * b * A * x ^ (-etaII ε ε') := hfin

/-! ### Assemblies (proved) -/

/-- **Proved.** `cor:small-base-smooth-middle`(b) (frozen Spec 3) from `Node_FactorableLevel_b`. -/
theorem spec_b_of_node
    {weightVal : ArithWeight → ℕ → ℝ} {b r d : ℕ} {hb : 2 ≤ b} {hr : 2 ≤ r} {hd : 1 ≤ d}
    {f : ArithWeight} {ε θ ε' A₀ : ℝ} {hε : 0 < ε ∧ ε < 1 / 100}
    {hθ : 1 / 3 < θ ∧ θ < 1 / 2 - ε} {hε' : 0 < ε' ∧ ε' < (1 - 2 * θ) / 4} {hA₀ : 0 < A₀}
    (hNode : Node_FactorableLevel_b weightVal b r d f ε θ ε' A₀) :
    Spec_cor_small_base_smooth_middle_b weightVal b r d hb hr hd f ε θ ε' A₀ hε hθ hε' hA₀ := by
  obtain ⟨C, hC, hN⟩ := hNode
  refine ⟨C, hC, fun N hN2 cell => ?_⟩
  have h := hN N hN2 (fun q => isSmooth ((N : ℝ) ^ (1 - 2 * θ - ε')) q) ?_ cell
  · exact h
  · intro q hs hq1 hq hcop
    have hcb : Nat.Coprime q b := coprime_of_coprime_rad (by omega) (by omega) hcop
    have hself := coPart_eq_self hq1 hcb
    have hgf := smooth_mem_gf (b := b) (ε' := ε') (by omega) hq1 hq hs
    have := factorable_of_gf (by omega) (by linarith [hθ.1]) hε.1 hε'.1 hε'.2 (by omega)
      (by rw [hself]; exact hq) hgf
    rwa [hself] at this

/-- **Proved.** Faithful `cor:small-base-smooth-middle`(c) from `Node_FactorableLevel_c`. -/
theorem spec_c_gf_of_node
    {weightVal : ArithWeight → ℕ → ℝ} {b : ℕ} {hb : 2 ≤ b} {f : ArithWeight}
    {ε θ ε' α : ℝ} {hε : 0 < ε ∧ ε < 1 / 100} {hθ : 1 / 3 < θ ∧ θ < 1 / 2 - ε}
    {hε' : 0 < ε' ∧ ε' < (1 - 2 * θ) / 4} {hα : ∀ n : ℤ, ((b : ℝ) - 1) * α ≠ n}
    (hNode : Node_FactorableLevel_c weightVal b f ε θ ε' α) :
    Spec_c_gf weightVal b hb f ε θ ε' α hε hθ hε' hα := by
  obtain ⟨c, hc, C, hC, hN⟩ := hNode
  refine ⟨c, hc, C, hC, fun N hN2 => hN N hN2 (fun q => InQgf N ε' b q) ?_⟩
  intro q hgf hq1 hq
  have hq' : ((coPart b q : ℕ) : ℝ) ≤ (N : ℝ) ^ θ := by
    have : coPart b q ≤ q := Nat.le_of_dvd (by omega) (coPart_dvd b q)
    exact le_trans (by exact_mod_cast this) hq
  exact factorable_of_gf (by omega) (by linarith [hθ.1]) hε.1 hε'.1 hε'.2 (by omega) hq' hgf

/-- **Theorem 1.1(b7), faithful form, from the two Section 5 nodes.** -/
theorem spec_b7_faithful_of_nodes
    {weightVal : ArithWeight → ℕ → ℝ} {b r d : ℕ} {hb : 2 ≤ b} {hr : 2 ≤ r} {hd : 1 ≤ d}
    {f : ArithWeight} {ε θ ε' A₀ α : ℝ} {hε : 0 < ε ∧ ε < 1 / 100}
    {hθ : 1 / 3 < θ ∧ θ < 1 / 2 - ε} {hε' : 0 < ε' ∧ ε' < (1 - 2 * θ) / 4} {hA₀ : 0 < A₀}
    {hα : ∀ n : ℤ, ((b : ℝ) - 1) * α ≠ n}
    (hNb : Node_FactorableLevel_b weightVal b r d f ε θ ε' A₀)
    (hNc : Node_FactorableLevel_c weightVal b f ε θ ε' α) :
    Spec_b7_faithful weightVal b r d hb hr hd f ε θ ε' A₀ α hε hθ hε' hA₀ hα :=
  ⟨spec_b_of_node hNb, spec_c_gf_of_node hNc⟩

/-- **Theorem 1.1(b7) as frozen (Spec 5) from the two Section 5 nodes.** -/
theorem spec5_of_nodes
    {weightVal : ArithWeight → ℕ → ℝ} {b r d : ℕ} {hb : 2 ≤ b} {hr : 2 ≤ r} {hd : 1 ≤ d}
    {f : ArithWeight} {ε θ ε' A₀ α : ℝ} {hε : 0 < ε ∧ ε < 1 / 100}
    {hθ : 1 / 3 < θ ∧ θ < 1 / 2 - ε} {hε' : 0 < ε' ∧ ε' < (1 - 2 * θ) / 4} {hA₀ : 0 < A₀}
    {hα : ∀ n : ℤ, ((b : ℝ) - 1) * α ≠ n}
    (hNb : Node_FactorableLevel_b weightVal b r d f ε θ ε' A₀)
    (hNc : Node_FactorableLevel_c weightVal b f ε θ ε' α) :
    Spec_thm_smooth_moduli_level weightVal b r d hb hr hd f ε θ ε' A₀ α hε hθ hε' hA₀ hα :=
  spec5_of_b7_faithful (spec_b7_faithful_of_nodes hNb hNc)

end D1220.SB

#print axioms D1220.SB.factorable_of_gf
#print axioms D1220.SB.spec_b_of_node
#print axioms D1220.SB.spec_c_gf_of_node
#print axioms D1220.SB.spec_b7_faithful_of_nodes
#print axioms D1220.SB.spec5_of_nodes
