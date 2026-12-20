import DigitSums.H4P.HL.UR.CubeBox.IntMCQD5_Transfer

/-!
# App. G, d = 2 (MCQD5): assembly `TerminalCfgQ ⟹ TermAvgQ` for `ℓ ≤ 1/2` (node 3)

* `d5_grid_termCfg` : the grid average of `termCfg` is `Σ_{K' ≤ Kmax} Σ_κ cfgCarry`;
* `TermAvgQSmall b hb γ q` : `TermAvgQ` with the extra hypothesis `ℓ ≤ 1/2` on the restriction
  exponent (NEW node, statement only differs by `ℓ ≤ 1/2`);
* **`termAvgQSmall_of_terminal : TerminalCfgQ b hb γ q → TermAvgQSmall b hb γ q`** (PROVED, every
  `q`): node 2 (`d5_lawPhi_le_grid`; `ℓ ≤ 1/2` gives `L ∣ Q U`), `TerminalCfgQ` for
  `1 ≤ K' ≤ Kmax`, `cfgCarry_zero_le_of_terminal` for `K' = 0`, and `lGrowthQU_holds` for
  `|σ| ≤ 2 X^η ≤ L^{ε₀}`.

Why `ℓ ≤ 1/2`: the transfer needs `L = b^{lexp ℓ}` to divide `Q U = b^{A+B}`; for
`ℓ log_b Y > A + B` the sample's shift parameter lies on the coarse lattice `(L / QU) ℤ` and
`cfgCarry` (grids `G ≥ 1`) does not control it. `lowMCQ_of_parts` uses `TermAvgQ` only at
`ℓ = min ℓ₀ ℓ₁ / 2`, so the restricted form suffices once that `ℓ` is also capped at `1/2`
(done in `IntMCQD5_Low.lowMCQ_of_parts_small`).
-/

open Finset Polynomial

namespace H4P.HL.UR.DC.IntMCQD2

open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.MultiCorner H4P.HL.UR.DC.IntMC H4P.HL.UR.DC.IntMCQ
open H4.Int H4.IntQ
open H4.IntU (withCP ForPU)
open H4.IntQU (RegimeQU regimeQU_and regimeQU_mono lGrowthQU_holds)
open scoped Classical

/-- **PROVED**: the grid average of the terminal functional is the sum of the `cfgCarry`s. -/
theorem d5_grid_termCfg (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (Lx Kmax : ℕ) {q : ℕ}
    (σ : (Fin q → Bool) → ℤ) (ε : (Fin q → Bool) → ℕ) (G : ℕ) :
    ((G * b ^ Lx : ℕ) : ℝ)⁻¹ * ∑ j ∈ Finset.range (G * b ^ Lx),
        termCfg b hb γ Lx Kmax σ ε ((j : ℝ) / (G : ℝ))
      = ∑ K' ∈ Finset.range (Kmax + 1), ∑ κ : (Fin K' → Bool) → (Fin q → Bool) → Fin (K' + 2),
          cfgCarry b hb γ Lx K' σ ε G (fun ω ι => (κ ω ι : ℕ)) := by
  simp only [termCfg, cfgCarry, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun K' _ => ?_
  rw [Finset.sum_comm]

/-- `TermAvgQ` restricted to restriction exponents `ℓ ≤ 1/2` (NEW; identical to
`IntMCQLow.TermAvgQ` except for the hypothesis `ℓ ≤ 1 / 2`). -/
def TermAvgQSmall (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (q : ℕ) : Prop :=
  GammaOK b γ → RegimeQU 2 (fun pr => ∀ ℓ : ℝ, 0 < ℓ → ℓ ≤ 1 / 2 → ∀ Nmax Kmax : ℕ,
    ∃ c : ℝ, 0 < c ∧ ∃ η : ℝ, 0 < η ∧
    ForPU b 2 pr (fun _ cts => ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
      ∀ m : ℕ, ∀ ρ : (Fin q → Bool) → ℤ, FamOK b ν η m ρ →
      ∀ ε : (Fin q → Bool) → ℕ, ∀ N ≤ Nmax, ∀ ms : MSched (cts ν).H N q,
        (cts ν).SchedOK ms.s →
        ∑ x ∈ Finset.Ico (cts ν).Xn (2 * (cts ν).Xn), ∑ M ∈ C2.Mset (cts ν), ∑ u ∈ (cts ν).ubox,
          ∑ t ∈ (cts ν).tbox ms.s, ∑ t' ∈ (cts ν).tbox ms.s,
            MCQ.lawWQ (cts ν) m ρ ms x M u t t' *
              termCfg b hb γ ((cts ν).lexp ℓ) Kmax (fun ι => ρ ι - ρ (lab0 q)) ε
                (MCQ.phiQ (cts ν) m ρ ms ℓ x M u t t')
          ≤ C * ((cts ν).L ℓ : ℝ) ^ (-c)))

/-- **PROVED**: `TermAvgQ` implies its restriction. -/
theorem termAvgQSmall_of_termAvgQ (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (q : ℕ)
    (h : TermAvgQ b hb γ q) : TermAvgQSmall b hb γ q :=
  fun hγ => regimeQU_mono (h hγ) fun _ H ℓ hℓ _ => H ℓ hℓ

/-- `lexp ℓ ≤ A` for `ℓ ≤ 1/2`, `η₁ ≤ 1`, `χ ≤ 1`, `ν ≥ 3`. -/
theorem d5_lexp_le (ct : H4.Int.Ctx) (hb : 2 ≤ ct.b) (hη : 0 ≤ ct.pr.η1) (hη1 : ct.pr.η1 ≤ 1)
    (hχ : 0 ≤ ct.pr.χ) (hχ1 : ct.pr.χ ≤ 1) (ℓ : ℝ) (hℓ : 0 < ℓ) (hℓ2 : ℓ ≤ 1 / 2)
    (hν : 3 ≤ ct.ν) : ct.lexp ℓ ≤ ct.A + C2.B ct := by
  have hb1 : (1 : ℝ) < ct.b := by exact_mod_cast (by omega : 1 < ct.b)
  have hXr1 : (1 : ℝ) ≤ ct.Xr := one_le_pow₀ hb1.le
  have hηH0 : 0 ≤ ct.η ct.H := by unfold Ctx.η; positivity
  have hηH1 : ct.η ct.H ≤ 1 := by
    unfold Ctx.η
    exact mul_le_one₀ (pow_le_one₀ hχ hχ1) hη hη1
  have hY : (ct.Y : ℝ) ≤ ct.Xr := by
    show ((⌊ct.Xr ^ ct.η ct.H⌋₊ : ℕ) : ℝ) ≤ _
    calc ((⌊ct.Xr ^ ct.η ct.H⌋₊ : ℕ) : ℝ) ≤ ct.Xr ^ ct.η ct.H := Nat.floor_le (by positivity)
      _ ≤ ct.Xr ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hXr1 hηH1
      _ = ct.Xr := Real.rpow_one _
  have hlog : Real.logb ct.b ct.Y ≤ ct.ν ∧ 0 ≤ Real.logb ct.b ct.Y := by
    rcases Nat.eq_zero_or_pos ct.Y with h0 | hpos
    · rw [h0]; simp
    · have hY1 : (1 : ℝ) ≤ ct.Y := by exact_mod_cast hpos
      refine ⟨?_, Real.logb_nonneg hb1 hY1⟩
      calc Real.logb ct.b ct.Y ≤ Real.logb ct.b ct.Xr :=
            Real.logb_le_logb_of_le hb1 (by linarith) hY
        _ = ct.ν := by
            show Real.logb ct.b ((ct.b : ℝ) ^ ct.ν) = _
            rw [Real.logb_pow, Real.logb_self_eq_one hb1, mul_one]
  have hl : (ct.lexp ℓ : ℝ) ≤ ct.ν / 2 := by
    show ((⌊ℓ * Real.logb ct.b ct.Y⌋₊ : ℕ) : ℝ) ≤ _
    calc ((⌊ℓ * Real.logb ct.b ct.Y⌋₊ : ℕ) : ℝ) ≤ ℓ * Real.logb ct.b ct.Y :=
          Nat.floor_le (mul_nonneg hℓ.le hlog.2)
      _ ≤ ct.ν / 2 := by nlinarith [hlog.1, hlog.2]
  have hA : (0.9 : ℝ) * ct.ν < (ct.A : ℝ) + 1 := by
    show (0.9 : ℝ) * ct.ν < ((Aex ct.ν : ℕ) : ℝ) + 1
    unfold Aex; exact Nat.lt_floor_add_one _
  have hν' : (3 : ℝ) ≤ ct.ν := by exact_mod_cast hν
  have : (ct.lexp ℓ : ℝ) < (ct.A : ℝ) := by linarith
  have : ct.lexp ℓ < ct.A := by exact_mod_cast this
  omega


set_option maxHeartbeats 4000000 in
/-- **Node 3 (PROVED): `TerminalCfgQ ⟹ TermAvgQSmall`** for every number of labels `q`
(node 2 `d5_lawPhi_le_grid` + `TerminalCfgQ` for `1 ≤ K'` + `cfgCarry_zero_le_of_terminal`). -/
theorem termAvgQSmall_of_terminal (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (q : ℕ)
    (hT : TerminalCfgQ b hb γ q) : TermAvgQSmall b hb γ q := by
  intro hγ mm E hE a0 c0' l' ha1 ha2 hc0' hsep
  obtain ⟨k0, hk⟩ := lGrowthQU_holds b hb 2 (by norm_num) mm E hE a0 c0' l' ha1 ha2 hc0' hsep
  refine ⟨k0, fun k hk0 hl => ?_⟩
  obtain ⟨η0, hη0, H⟩ := hk k hk0 hl
  refine ⟨min η0 1, lt_min hη0 one_pos, fun η1 hη1 hη1' => ?_⟩
  obtain ⟨χ0, hχ0, Gχ⟩ := H η1 hη1 (lt_of_lt_of_le hη1' (min_le_left _ _))
  refine ⟨min χ0 1, lt_min hχ0 one_pos, fun χ hχ hχ' => ?_⟩
  have hLg := Gχ χ hχ (lt_of_lt_of_le hχ' (min_le_left _ _))
  have hη11 : η1 ≤ 1 := (lt_of_lt_of_le hη1' (min_le_right _ _)).le
  have hχ1 : χ ≤ 1 := (lt_of_lt_of_le hχ' (min_le_right _ _)).le
  intro ℓ hℓ hℓ2 Nmax Kmax
  obtain ⟨c1, hc1, ε1, hε1, C1, hC1, H1⟩ := hT hγ Kmax
  obtain ⟨c0, hc0, ε0, hε0, C0, hC0, H0⟩ := cfgCarry_zero_le_of_terminal b hb γ hγ q hT
  obtain ⟨θ, hθ, HL⟩ := hLg ℓ hℓ
  set cc := min c1 c0 with hcc
  set εm := min ε1 ε0 with hεm
  have hεm0 : 0 < εm := lt_min hε1 hε0
  refine ⟨cc, lt_min hc1 hc0, θ * εm / 2, by positivity, ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨νL, HL'⟩ := HL P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨n2, H2⟩ := eq9_tend b hb (θ * εm / 2) (by positivity) 2
  have hlc : P.leadingCoeff = P.coeff 2 := by rw [Polynomial.leadingCoeff, hPd]
  have hc2 : (0 : ℝ) ≤ (P.coeff 2 : ℝ) := by
    have : 0 < P.coeff 2 := hlc ▸ hlead
    exact_mod_cast this.le
  set N0 : ℝ := ∑ K' ∈ Finset.range (Kmax + 1),
    (Fintype.card ((Fin K' → Bool) → (Fin q → Bool) → Fin (K' + 2)) : ℝ) with hN0
  have hN00 : 0 ≤ N0 := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  set Cm := max C1 C0 with hCm
  have hCm0 : 0 ≤ Cm := le_trans hC1 (le_max_left _ _)
  refine ⟨3 * (2 * (P.coeff 2 : ℝ) * b) * (N0 * Cm), by positivity,
    max (max ν1 10) (max νL n2), fun ν hν m ρ hF ε N _ ms hs => ?_⟩
  have hν1 : ν1 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hν
  have hν10 : 10 ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hν
  have hνL : νL ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν
  have hn2 : n2 ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hν
  set ct : Ctx := ⟨b, P, withCP ⟨mm, E, a0, k, 0, η1, χ⟩ CP, ν, bands ν⟩ with hct
  have hempty : ∀ τ ∈ C2.active ct, False :=
    eq5quad_active_empty ct hPd (by show HaightOK P.natDegree mm E; rw [hPd]; exact hE)
      (by show lam P.natDegree ≤ a0; rw [hPd]; exact ha1)
      (by show a0 ≤ 2 * lam P.natDegree; rw [hPd]; exact ha2)
      (hbands ν hν1) hν10
  have hjw : ∀ x : ℕ, x < 4 * ct.Xn → ∀ M,
      C2.jw ct x M = 1 / (4 * (ct.Xn : ℝ) * (C2.Mset ct).card) :=
    fun x hx M => eq5quad_jw ct hempty x hx M
  have hLe : ct.lexp ℓ ≤ ct.A + C2.B ct :=
    d5_lexp_le ct hb hη1.le hη11 hχ.le hχ1 ℓ hℓ hℓ2 (by show 3 ≤ ν; omega)
  set σ : (Fin q → Bool) → ℤ := fun ι => ρ ι - ρ (lab0 q) with hσ
  set Lx : ℕ := ct.lexp ℓ with hLx
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have hLr1 : (1 : ℝ) ≤ (b : ℝ) ^ Lx := one_le_pow₀ hb1.le
  have hLc : ((ct.L ℓ : ℕ) : ℝ) = (b : ℝ) ^ Lx := by
    show ((b ^ ct.lexp ℓ : ℕ) : ℝ) = _
    push_cast; rfl
  -- offsets
  have hσinj : Function.Injective σ := by
    intro i j hij
    have : ρ i = ρ j := by simpa [hσ] using hij
    exact hF.2.2.1 this
  have hX1 : (1 : ℝ) ≤ (b : ℝ) ^ ν := one_le_pow₀ hb1.le
  have hσbm : ∀ ι, ((|σ ι| : ℤ) : ℝ) ≤ ((b : ℝ) ^ Lx) ^ εm := by
    intro ι
    have h1 : ((|σ ι| : ℤ) : ℝ) ≤ ((|ρ ι| : ℤ) : ℝ) + ((|ρ (lab0 q)| : ℤ) : ℝ) := by
      have := abs_sub (ρ ι) (ρ (lab0 q))
      exact_mod_cast this
    have hr1 := hF.2.2.2 ι
    have hr0 := hF.2.2.2 (lab0 q)
    set Y := ((b : ℝ) ^ ν) ^ (θ * εm / 2) with hY
    have hY2 : 2 ≤ Y := H2 ν hn2
    have hYY : Y * Y = (((b : ℝ) ^ ν) ^ θ) ^ εm := by
      rw [hY, ← Real.rpow_add (by positivity), ← Real.rpow_mul (by positivity)]
      congr 1; ring
    have hgrow : ((b : ℝ) ^ ν) ^ θ ≤ (b : ℝ) ^ Lx := by
      rw [← hLc]; exact HL' ν hνL
    calc ((|σ ι| : ℤ) : ℝ) ≤ Y + Y := by linarith
      _ ≤ Y * Y := by nlinarith
      _ = (((b : ℝ) ^ ν) ^ θ) ^ εm := hYY
      _ ≤ ((b : ℝ) ^ Lx) ^ εm := Real.rpow_le_rpow (by positivity) hgrow hεm0.le
  have hσb : ∀ ε', εm ≤ ε' → ∀ ι, ((|σ ι| : ℤ) : ℝ) ≤ ((b : ℝ) ^ Lx) ^ ε' := fun ε' he ι =>
    (hσbm ι).trans (Real.rpow_le_rpow_of_exponent_le hLr1 he)
  -- each carry average
  set G : ℕ := b ^ (ct.A + C2.B ct - Lx) with hG
  have hG1 : 1 ≤ G := Nat.one_le_pow _ _ (by omega)
  have hpow : ∀ c', cc ≤ c' → ((b : ℝ) ^ Lx) ^ (-c') ≤ ((b : ℝ) ^ Lx) ^ (-cc) := fun c' h =>
    Real.rpow_le_rpow_of_exponent_le hLr1 (by linarith)
  have hcar : ∀ K' ∈ Finset.range (Kmax + 1),
      ∀ κ : (Fin K' → Bool) → (Fin q → Bool) → Fin (K' + 2),
      cfgCarry b hb γ Lx K' σ ε G (fun ω ι => (κ ω ι : ℕ)) ≤ Cm * ((b : ℝ) ^ Lx) ^ (-cc) := by
    intro K' hK' κ
    have hK := Finset.mem_range.1 hK'
    rcases Nat.eq_zero_or_pos K' with h0 | hpos
    · subst h0
      calc _ ≤ C0 * ((b : ℝ) ^ Lx) ^ (-c0) :=
            H0 Lx σ hσinj (hσb ε0 (min_le_right _ _)) ε G hG1 _
        _ ≤ Cm * ((b : ℝ) ^ Lx) ^ (-cc) :=
            mul_le_mul (le_max_right _ _) (hpow c0 (min_le_right _ _)) (by positivity) hCm0
    · calc _ ≤ C1 * ((b : ℝ) ^ Lx) ^ (-c1) :=
            H1 K' hpos (by omega) Lx σ hσinj (hσb ε1 (min_le_left _ _)) ε G hG1 _
        _ ≤ Cm * ((b : ℝ) ^ Lx) ^ (-cc) :=
            mul_le_mul (le_max_left _ _) (hpow c1 (min_le_left _ _)) (by positivity) hCm0
  have hsumcar : ∑ K' ∈ Finset.range (Kmax + 1),
      ∑ κ : (Fin K' → Bool) → (Fin q → Bool) → Fin (K' + 2),
        cfgCarry b hb γ Lx K' σ ε G (fun ω ι => (κ ω ι : ℕ))
      ≤ N0 * Cm * ((b : ℝ) ^ Lx) ^ (-cc) := by
    calc _ ≤ ∑ K' ∈ Finset.range (Kmax + 1),
          ∑ _κ : (Fin K' → Bool) → (Fin q → Bool) → Fin (K' + 2), Cm * ((b : ℝ) ^ Lx) ^ (-cc) :=
          Finset.sum_le_sum fun K' hK' => Finset.sum_le_sum fun κ _ => hcar K' hK' κ
      _ = N0 * Cm * ((b : ℝ) ^ Lx) ^ (-cc) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          rw [← Finset.sum_mul, hN0]
          ring
  -- transfer
  have htr := d5_lawPhi_le_grid ct hb hPd hlead hjw m hF.1 ρ ms hs ℓ hLe
    (termCfg b hb γ Lx Kmax σ ε) (fun φ => termCfg_nonneg _ _ _ _ _ _ _ _)
  have hgrid := d5_grid_termCfg b hb γ Lx Kmax σ ε G
  have hm : (m : ℝ) ≤ b := by exact_mod_cast hF.2.1.le
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hLpos : 0 ≤ ((b : ℝ) ^ Lx) ^ (-cc) := by positivity
  rw [hLc]
  refine htr.trans ?_
  have e : ((ct.b ^ (ct.A + C2.B ct - ct.lexp ℓ) * ct.b ^ ct.lexp ℓ : ℕ) : ℝ)⁻¹ *
      ∑ j ∈ Finset.range (ct.b ^ (ct.A + C2.B ct - ct.lexp ℓ) * ct.b ^ ct.lexp ℓ),
        termCfg b hb γ Lx Kmax σ ε ((j : ℝ) / ((ct.b ^ (ct.A + C2.B ct - ct.lexp ℓ) : ℕ) : ℝ))
      = ∑ K' ∈ Finset.range (Kmax + 1), ∑ κ : (Fin K' → Bool) → (Fin q → Bool) → Fin (K' + 2),
          cfgCarry b hb γ Lx K' σ ε G (fun ω ι => (κ ω ι : ℕ)) := hgrid
  rw [e]
  have h6 : 0 ≤ 3 * (2 * (P.coeff 2 : ℝ) * m) := by positivity
  calc 3 * (2 * (ct.P.coeff 2 : ℝ) * m) * _
      ≤ 3 * (2 * (P.coeff 2 : ℝ) * m) * (N0 * Cm * ((b : ℝ) ^ Lx) ^ (-cc)) :=
        mul_le_mul_of_nonneg_left hsumcar h6
    _ ≤ 3 * (2 * (P.coeff 2 : ℝ) * b) * (N0 * Cm * ((b : ℝ) ^ Lx) ^ (-cc)) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        nlinarith
    _ = 3 * (2 * (P.coeff 2 : ℝ) * b) * (N0 * Cm) * ((b : ℝ) ^ Lx) ^ (-cc) := by ring

end H4P.HL.UR.DC.IntMCQD2

#print axioms H4P.HL.UR.DC.IntMCQD2.d5_grid_termCfg
#print axioms H4P.HL.UR.DC.IntMCQD2.termAvgQSmall_of_termAvgQ
#print axioms H4P.HL.UR.DC.IntMCQD2.d5_lexp_le
#print axioms H4P.HL.UR.DC.IntMCQD2.termAvgQSmall_of_terminal
