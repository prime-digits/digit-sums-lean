import DigitSums.H4P.HL.UR.CubeBox.IntMCPD_Eq5PP

/-!
# Duet D3 (20 Dec): `Eq5MCPP` PROVED — INT (5) for the `S⁺` pair weight

The pair analogue of `Eq5MCP` (single sum, `IntMCD_Eq5Main`, gate D2), needed by the moved-draw
argument for `F4` (the exceptional set (7) of the distinguished quadratic coefficient, as
`eq9_excmassMC` uses `Eq5MC`).

* `PPE.Wpair5`, `PPE.core5` (PROVED; ports of `claimP_eq5_Wpair`, `claimP_eq5_core` to `WPP`,
  `ZPP`, `jwPP`): the `jwPP` mean of `e(ψ)` is at most `mass² θ + 2 mass (mass − tmass)` when every
  pair mode of the box `|n| ≤ N` has mode sum `≤ |Ξ| |M| θ`;
* `eq5_modePP` (PROVED; port of `eq5_modePU`): `τ₀` before `P`, from `PPE.mode5_pc`;
* **`Eq5MCPP b d q u`** (the statement) and **`eq5MCPP_holds : Eq5MCPP b d q u`** (`d ≥ 3`,
  `u > 0`; port of `eq9_eq5uPU`: `c₁ = min(τ₀/2, 1/20)`, `k` from `countPP`, `η₀ = c₁/10`, so
  `10 η₁ < c₁`; offset exponent `1`; `SepOK⁺` not used).
-/

open Finset Polynomial
open scoped Classical
set_option linter.unusedVariables false

namespace H4P.HL.UR.DC.IntMCPD

open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.MultiCorner H4P.HL.UR.DC.IntMC H4P.HL.UR.DC.IntMCP
open H4 H4.Int H4.IntP H4.IntPU

noncomputable section

namespace PPE

variable (pc : PCtx) {q : ℕ} (ρ : (Fin q → Bool) → ℤ)

theorem Wpair5 (hb : 2 ≤ pc.b) (hσ : ∀ τ, sg pc 1 τ ≤ 1 / 2)
    (N : ℕ) (k1 k2 : ℕ) (x : ℤ) (M : ℕ) :
    ‖((PMC.WPP pc ρ 1 x M k1 k2 : ℝ) : ℂ) -
        (∑ n ∈ claimP_eq4_box N, (claimP_eq4_c (sg pc 1) n : ℂ) *
          Spec.e (∑ τ, (n τ : ℝ) * ph pc ρ k1 x M τ)) *
        (∑ n ∈ claimP_eq4_box N, (claimP_eq4_c (sg pc 1) n : ℂ) *
          Spec.e (∑ τ, (n τ : ℝ) * ph pc ρ k2 x M τ))‖
      ≤ 2 * claimP_eq4_mass (sg pc 1) *
        (claimP_eq4_mass (sg pc 1) - claimP_eq4_tmass (sg pc 1) N) := by
  set σ := sg pc 1 with hσdef
  have hσ0 : ∀ τ, 0 < σ τ := sg_pos pc hb 1 one_pos
  set mass := claimP_eq4_mass σ
  set tm := claimP_eq4_tmass σ N
  have htm_le : tm ≤ mass := claimP_eq4_tmass_le σ hσ0 hσ N
  have htm0 : 0 ≤ tm := claimP_eq4_tmass_nonneg σ N
  set T1 := ∑ n ∈ claimP_eq4_box N, (claimP_eq4_c σ n : ℂ) *
    Spec.e (∑ τ, (n τ : ℝ) * ph pc ρ k1 x M τ)
  set T2 := ∑ n ∈ claimP_eq4_box N, (claimP_eq4_c σ n : ℂ) *
    Spec.e (∑ τ, (n τ : ℝ) * ph pc ρ k2 x M τ)
  have hT1 : ‖T1‖ ≤ tm := claimP_eq4_Tnorm σ _ hσ0 hσ N
  have hT2 : ‖T2‖ ≤ tm := claimP_eq4_Tnorm σ _ hσ0 hσ N
  rw [W_split pc ρ, Complex.ofReal_mul]
  set A1 : ℂ := (((∏ τ : PMC.activePP pc, ptent (sg pc 1 τ) (ph pc ρ k1 x M τ) : ℝ)) : ℂ)
  set A2 : ℂ := (((∏ τ : PMC.activePP pc, ptent (sg pc 1 τ) (ph pc ρ k2 x M τ) : ℝ)) : ℂ)
  have h1 : ‖A1 - T1‖ ≤ mass - tm := claimP_eq4_trunc σ _ hσ0 hσ N
  have h2 : ‖A2 - T2‖ ≤ mass - tm := claimP_eq4_trunc σ _ hσ0 hσ N
  have hε0 : 0 ≤ mass - tm := by linarith
  have hA2 : ‖A2‖ ≤ mass := by
    have := norm_sub_norm_le A2 T2
    linarith
  have e1 : A1 * A2 - T1 * T2 = (A1 - T1) * A2 + T1 * (A2 - T2) := by ring
  rw [e1]
  calc ‖(A1 - T1) * A2 + T1 * (A2 - T2)‖
      ≤ ‖A1 - T1‖ * ‖A2‖ + ‖T1‖ * ‖A2 - T2‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul]
    _ ≤ (mass - tm) * mass + mass * (mass - tm) :=
        add_le_add (mul_le_mul h1 hA2 (norm_nonneg _) hε0)
          (mul_le_mul (hT1.trans htm_le) h2 (norm_nonneg _) (htm0.trans htm_le))
    _ = 2 * mass * (mass - tm) := by ring

set_option maxHeartbeats 4000000 in
/-- the per-scale bound of (5) from the single-mode bound. -/
theorem core5 (hb : 2 ≤ pc.b) (hσ : ∀ τ, sg pc 1 τ ≤ 1 / 2)
    (N : ℕ) (hM : pc.base.Mset.Nonempty) (hX : 0 < pc.xN) (hK : 0 < pc.K) (θ : ℝ) (hθ : 0 ≤ θ)
    (ψ : ℕ × ℕ × ℕ → ℕ → ℝ)
    (hmode : ∀ n ∈ SP pc N,
      ‖∑ ξ ∈ claimP_eq4_Xi pc, ∑ M ∈ pc.base.Mset,
          Spec.e (PhiP pc ρ n ξ M + ψ ξ M)‖
        ≤ ((claimP_eq4_Xi pc).card : ℝ) * pc.base.Mset.card * θ) :
    ‖∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN,
        ∑ M ∈ pc.base.Mset, ((PMC.jwPP pc ρ x M k1 k2 : ℝ) : ℂ) * Spec.e (ψ (k1, k2, x) M)‖
      ≤ claimP_eq4_mass (sg pc 1) ^ 2 * θ +
        2 * claimP_eq4_mass (sg pc 1) *
          (claimP_eq4_mass (sg pc 1) - claimP_eq4_tmass (sg pc 1) N) := by
  set σ := sg pc 1 with hσdef
  have hσ0 : ∀ τ, 0 < σ τ := sg_pos pc hb 1 one_pos
  set mass := claimP_eq4_mass σ with hmass
  set tm := claimP_eq4_tmass σ N with htm
  have htm_le : tm ≤ mass := claimP_eq4_tmass_le σ hσ0 hσ N
  have htm0 : 0 ≤ tm := claimP_eq4_tmass_nonneg σ N
  have hm0 : 0 ≤ mass := htm0.trans htm_le
  set ε := mass - tm with hε
  have hε0 : 0 ≤ ε := by rw [hε]; linarith
  set box : Finset (PMC.activePP pc → ℤ) := claimP_eq4_box N with hbox
  set S := SP pc N with hS
  set a : (PMC.activePP pc → ℤ) × (PMC.activePP pc → ℤ) → ℝ := fun n =>
    claimP_eq4_c σ n.1 * claimP_eq4_c σ n.2 with ha
  have ha0 : ∀ n, 0 ≤ a n := fun n => mul_nonneg (claimP_eq4_c_nonneg _ _) (claimP_eq4_c_nonneg _ _)
  set T : ℕ → ℤ → ℕ → ℂ := fun k x M => ∑ n ∈ box, (claimP_eq4_c σ n : ℂ) *
      Spec.e (∑ τ, (n τ : ℝ) * ph pc ρ k x M τ) with hT
  have hfac : ∀ ξ : ℕ × ℕ × ℕ, ∀ m : ℕ,
      T ξ.1 ξ.2.2 m * T ξ.2.1 ξ.2.2 m * Spec.e (ψ ξ m)
        = ∑ n ∈ S, (a n : ℂ) * Spec.e (PhiP pc ρ n ξ m + ψ ξ m) := by
    intro ξ m
    rw [hS, SP, Finset.sum_product, hT, Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n1 _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun n2 _ => ?_
    simp only [ha, PhiP, CA.e_add]
    push_cast
    ring
  have hSa : ∑ n ∈ S, a n = tm * tm := by
    rw [hS, SP, Finset.sum_product, htm, ← claimP_eq4_box_sum, Finset.sum_mul_sum]
  -- reorganize
  have hreorg : ∀ G : ℕ → ℕ → ℕ → ℂ, ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN,
      G k1 k2 x = ∑ ξ ∈ claimP_eq4_Xi pc, G ξ.1 ξ.2.1 ξ.2.2 := by
    intro G
    unfold claimP_eq4_Xi
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun k1 _ => ?_
    rw [Finset.sum_product]
  have hcardXi : ((claimP_eq4_Xi pc).card : ℝ) = (pc.xN : ℝ) * (pc.K : ℝ) ^ 2 := by
    unfold claimP_eq4_Xi
    rw [Finset.card_product, Finset.card_product, claimP_eq4_kbox_card, Finset.card_range]
    push_cast; ring
  have hZ := (ZPP_bounds pc hb).2
  have hZ0 : 0 < PMC.ZPP pc 1 := by linarith
  have hMpos : (0 : ℝ) < pc.base.Mset.card := by exact_mod_cast hM.card_pos
  have hXipos : (0 : ℝ) < ((claimP_eq4_Xi pc).card : ℝ) := by
    rw [hcardXi]; have : (0 : ℝ) < pc.xN := by exact_mod_cast hX
    have : (0 : ℝ) < pc.K := by exact_mod_cast hK
    positivity
  set c : ℝ := (PMC.ZPP pc 1 * (((claimP_eq4_Xi pc).card : ℝ) * pc.base.Mset.card))⁻¹ with hc
  have hjw : ∀ ξ ∈ claimP_eq4_Xi pc, ∀ M,
      ((PMC.jwPP pc ρ ξ.2.2 M ξ.1 ξ.2.1 : ℝ) : ℂ) = (c : ℂ) * ((PMC.WPP pc ρ 1 ξ.2.2 M ξ.1 ξ.2.1 : ℝ) : ℂ) := by
    intro ξ hξ M
    have hx : ξ.2.2 < pc.xN := by
      unfold claimP_eq4_Xi at hξ
      simp only [Finset.mem_product, Finset.mem_range] at hξ
      exact hξ.2.2
    unfold PMC.jwPP PMC.WextPP
    rw [if_pos ⟨by positivity, by exact_mod_cast hx⟩, hc, hcardXi]
    push_cast
    field_simp
  rw [hreorg (fun k1 k2 x => ∑ M ∈ pc.base.Mset,
    ((PMC.jwPP pc ρ x M k1 k2 : ℝ) : ℂ) * Spec.e (ψ (k1, k2, x) M))]
  have hsplit : ∑ ξ ∈ claimP_eq4_Xi pc, ∑ M ∈ pc.base.Mset,
      ((PMC.jwPP pc ρ ξ.2.2 M ξ.1 ξ.2.1 : ℝ) : ℂ) * Spec.e (ψ (ξ.1, ξ.2.1, ξ.2.2) M)
      = (c : ℂ) * (∑ n ∈ S, (a n : ℂ) * ∑ ξ ∈ claimP_eq4_Xi pc, ∑ M ∈ pc.base.Mset,
            Spec.e (PhiP pc ρ n ξ M + ψ ξ M) +
          ∑ ξ ∈ claimP_eq4_Xi pc, ∑ M ∈ pc.base.Mset,
            (((PMC.WPP pc ρ 1 ξ.2.2 M ξ.1 ξ.2.1 : ℝ) : ℂ) - T ξ.1 ξ.2.2 M * T ξ.2.1 ξ.2.2 M) *
              Spec.e (ψ ξ M)) := by
    have e1 : ∀ ξ ∈ claimP_eq4_Xi pc, ∑ M ∈ pc.base.Mset,
        ((PMC.jwPP pc ρ ξ.2.2 M ξ.1 ξ.2.1 : ℝ) : ℂ) * Spec.e (ψ (ξ.1, ξ.2.1, ξ.2.2) M)
        = (c : ℂ) * ∑ M ∈ pc.base.Mset, (∑ n ∈ S, (a n : ℂ) *
            Spec.e (PhiP pc ρ n ξ M + ψ ξ M) +
          (((PMC.WPP pc ρ 1 ξ.2.2 M ξ.1 ξ.2.1 : ℝ) : ℂ) - T ξ.1 ξ.2.2 M * T ξ.2.1 ξ.2.2 M) *
            Spec.e (ψ ξ M)) := by
      intro ξ hξ
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun M _ => ?_
      rw [hjw ξ hξ M, ← hfac ξ M]
      ring
    rw [Finset.sum_congr rfl e1, ← Finset.mul_sum]
    congr 1
    simp_rw [Finset.sum_add_distrib]
    congr 1
    simp_rw [Finset.mul_sum]
    symm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    rw [Finset.sum_comm]
  rw [hsplit]
  have hB1 : ‖∑ n ∈ S, (a n : ℂ) * ∑ ξ ∈ claimP_eq4_Xi pc, ∑ M ∈ pc.base.Mset,
      Spec.e (PhiP pc ρ n ξ M + ψ ξ M)‖
      ≤ mass ^ 2 * (((claimP_eq4_Xi pc).card : ℝ) * pc.base.Mset.card * θ) := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ n ∈ S, ‖(a n : ℂ) * ∑ ξ ∈ claimP_eq4_Xi pc, ∑ M ∈ pc.base.Mset,
          Spec.e (PhiP pc ρ n ξ M + ψ ξ M)‖
        ≤ ∑ n ∈ S, a n * (((claimP_eq4_Xi pc).card : ℝ) * pc.base.Mset.card * θ) := by
          refine Finset.sum_le_sum fun n hn => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (ha0 n)]
          exact mul_le_mul_of_nonneg_left (hmode n hn) (ha0 n)
      _ = tm * tm * (((claimP_eq4_Xi pc).card : ℝ) * pc.base.Mset.card * θ) := by
          rw [← Finset.sum_mul, hSa]
      _ ≤ mass ^ 2 * (((claimP_eq4_Xi pc).card : ℝ) * pc.base.Mset.card * θ) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          rw [sq]; exact mul_le_mul htm_le htm_le htm0 hm0
  have hB2 : ‖∑ ξ ∈ claimP_eq4_Xi pc, ∑ M ∈ pc.base.Mset,
      (((PMC.WPP pc ρ 1 ξ.2.2 M ξ.1 ξ.2.1 : ℝ) : ℂ) - T ξ.1 ξ.2.2 M * T ξ.2.1 ξ.2.2 M) * Spec.e (ψ ξ M)‖
      ≤ ((claimP_eq4_Xi pc).card : ℝ) * pc.base.Mset.card * (2 * mass * ε) := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ ξ ∈ claimP_eq4_Xi pc, ‖∑ M ∈ pc.base.Mset,
          (((PMC.WPP pc ρ 1 ξ.2.2 M ξ.1 ξ.2.1 : ℝ) : ℂ) - T ξ.1 ξ.2.2 M * T ξ.2.1 ξ.2.2 M) *
            Spec.e (ψ ξ M)‖
        ≤ ∑ ξ ∈ claimP_eq4_Xi pc, ∑ M ∈ pc.base.Mset, 2 * mass * ε := by
          refine Finset.sum_le_sum fun ξ _ => (norm_sum_le _ _).trans
            (Finset.sum_le_sum fun M _ => ?_)
          rw [norm_mul, CA.norm_e, mul_one]
          exact Wpair5 pc ρ hb hσ N ξ.1 ξ.2.1 (ξ.2.2 : ℤ) M
      _ = ((claimP_eq4_Xi pc).card : ℝ) * pc.base.Mset.card * (2 * mass * ε) := by
          rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]; ring
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  have hcX : c * (((claimP_eq4_Xi pc).card : ℝ) * pc.base.Mset.card) = (PMC.ZPP pc 1)⁻¹ := by
    rw [hc]; field_simp
  have hZinv : (PMC.ZPP pc 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hZ
  have hR0 : 0 ≤ mass ^ 2 * θ + 2 * mass * ε := by positivity
  calc ‖(c : ℂ) * (∑ n ∈ S, (a n : ℂ) * ∑ ξ ∈ claimP_eq4_Xi pc, ∑ M ∈ pc.base.Mset,
            Spec.e (PhiP pc ρ n ξ M + ψ ξ M) +
          ∑ ξ ∈ claimP_eq4_Xi pc, ∑ M ∈ pc.base.Mset,
            (((PMC.WPP pc ρ 1 ξ.2.2 M ξ.1 ξ.2.1 : ℝ) : ℂ) - T ξ.1 ξ.2.2 M * T ξ.2.1 ξ.2.2 M) *
              Spec.e (ψ ξ M))‖
      ≤ c * (mass ^ 2 * (((claimP_eq4_Xi pc).card : ℝ) * pc.base.Mset.card * θ) +
          ((claimP_eq4_Xi pc).card : ℝ) * pc.base.Mset.card * (2 * mass * ε)) := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc0]
        exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hB1 hB2)) hc0
    _ = (c * (((claimP_eq4_Xi pc).card : ℝ) * pc.base.Mset.card)) *
          (mass ^ 2 * θ + 2 * mass * ε) := by ring
    _ = (PMC.ZPP pc 1)⁻¹ * (mass ^ 2 * θ + 2 * mass * ε) := by rw [hcX]
    _ ≤ 1 * (mass ^ 2 * θ + 2 * mass * ε) := mul_le_mul_of_nonneg_right hZinv hR0
    _ = mass ^ 2 * θ + 2 * mass * ε := one_mul _

end PPE

set_option maxHeartbeats 4000000 in
/-- **PROVED**: the mode bound of (5) for the `S⁺` pair weight with `τ₀` before `P` (port of
`eq5_modePU`; the card bound `A` of `activePP` is an input, offset exponent `1`). -/
theorem eq5_modePP (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd0 : 3 ≤ d) (q : ℕ) (u : ℝ) (hu : 0 < u) :
    ∃ τ0 : ℝ, 0 < τ0 ∧ ∀ P : ℤ[X], P.natDegree = d → 0 < P.leadingCoeff →
      ∀ pp : PPrm, HaightOK P.natDegree pp.m pp.E →
      (∀ s : ℝ, 0 ≤ s → s ≤ 2 → lam P.natDegree ≤ pp.a0 s ∧ pp.a0 s ≤ 2 * lam P.natDegree) →
      ∀ (bands : ℕ → ℕ → Bands) (A ν1 : ℕ),
      (∀ ν, ν1 ≤ ν → ∀ K, Kok b u ν K → BandsOKP P (pp.at b ν K) ν (tv b ν K) (bands ν K) ∧
        (PMC.activePP (claimP_eq4_pc b P pp bands ν K)).card ≤ A) →
      ∃ νm : ℕ, ∀ ν, νm ≤ ν → ∀ K, Kok b u ν K → ∀ ρ : (Fin q → Bool) → ℤ, FamOKP b ν 1 ρ →
        ∀ n ∈ PPE.SP (claimP_eq4_pc b P pp bands ν K)
            ⌊(claimP_eq4_pc b P pp bands ν K).Xr ^ (1 / 10 : ℝ)⌋₊,
        ∀ h < (claimP_eq4_pc b P pp bands ν K).H, ∀ v : ℤ, v ≠ 0 →
        (|v| : ℝ) ≤ ((b : ℝ) ^ ν) ^ (0.01 : ℝ) →
        ‖∑ ξ ∈ claimP_eq4_Xi (claimP_eq4_pc b P pp bands ν K),
            ∑ M ∈ (claimP_eq4_pc b P pp bands ν K).base.Mset,
              Spec.e (PPE.PhiP (claimP_eq4_pc b P pp bands ν K) ρ n ξ M +
                PPE.psiPP (claimP_eq4_pc b P pp bands ν K) ρ h v ξ M)‖
          ≤ ((claimP_eq4_Xi (claimP_eq4_pc b P pp bands ν K)).card : ℝ) *
              (claimP_eq4_pc b P pp bands ν K).base.Mset.card * ((b : ℝ) ^ ν) ^ (-τ0) := by
  obtain ⟨C0, Kx, hC0, hKx, IB⟩ := inverse_box 5 (3 * d) 2 (by norm_num)
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd0
  have hμ : 0 < mu d := by unfold mu lam; split_ifs <;> positivity
  set m4 : ℝ := min (min (mu d) u) (1 / 100) / 4 with hm4
  have hm40 : 0 < m4 := by positivity
  refine ⟨m4 / Kx, by positivity, ?_⟩
  intro P hPd hlead
  subst hPd
  have hd : 3 ≤ P.natDegree := hd0
  intro pp hE ha bands A ν1 hyp
  have hlead' : (0 : ℝ) < (P.leadingCoeff : ℝ) := by exact_mod_cast hlead
  set Cl : ℝ := 2 ^ P.natDegree * (P.leadingCoeff : ℝ)
  set Cm : ℝ := 2 ^ P.natDegree * P.natDegree * (P.leadingCoeff : ℝ)
  obtain ⟨νa, ha'⟩ := claim_eq4_eventually_large b hb (m4 / Kx) 2 (by positivity)
  obtain ⟨νb, hb'⟩ := claim_eq4_eventually_large b hb (3 * mu P.natDegree / 4) (2 * C0 + 3)
    (by positivity)
  obtain ⟨νe, he'⟩ := claim_eq4_eventually_large b hb (3 * u / 4) C0 (by positivity)
  obtain ⟨νw1, hw1⟩ := claim_eq4_eventually_large b hb (298 / 1000)
    (2 * ((A : ℝ) * b * Cl)) (by norm_num)
  obtain ⟨νw2, hw2⟩ := claim_eq4_eventually_large b hb (355 / 10000)
    (2 * C0 * ((b : ℝ) * Cm + (A : ℝ) * b * Cl)) (by norm_num)
  obtain ⟨νw3, hw3⟩ := claim_eq4_eventually_large b hb (4 / 100) (8 * C0 + 1) (by norm_num)
  refine ⟨max (max (max ν1 ν1) (max νa νb)) (max (max νe νw1) (max (max νw2 νw3) 1)),
    fun ν hν K hK ρ hρ => ?_⟩
  have hν1 : ν1 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _)
    (le_max_left _ _))) hν
  have hνa : νa ≤ ν := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
    (le_max_left _ _))) hν
  have hνb : νb ≤ ν := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
    (le_max_left _ _))) hν
  have hνe : νe ≤ ν := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _)
    (le_max_right _ _))) hν
  have hνw1 : νw1 ≤ ν := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _)
    (le_max_right _ _))) hν
  have hνw2 : νw2 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _)
    (le_trans (le_max_right _ _) (le_max_right _ _)))) hν
  have hνw3 : νw3 ≤ ν := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _)
    (le_trans (le_max_right _ _) (le_max_right _ _)))) hν
  have hνone : 1 ≤ ν := le_trans (le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_max_right _ _))) hν
  obtain ⟨hBd, hcardA⟩ := hyp ν hν1 K hK
  intro n hn h hh v hv0 hv
  let pc := claimP_eq4_pc b P pp bands ν K
  have hK1 : 1 ≤ pc.K := Kok_one_le hb hu hK
  have hKu : pc.Xr ^ u ≤ pc.K := hK.1
  obtain ⟨ht0, ht2⟩ := tv_bounds hb hνone hK1 hK.2
  have hapc := ha (tv b ν K) ht0 ht2
  have hw3' : 8 * C0 < ((b : ℝ) ^ ν) ^ (4 / 100 : ℝ) := by linarith [hw3 ν hνw3]
  have hρ0 : |((ρ (lab0 q) : ℤ) : ℝ)| ≤ 2 * (pc.xN : ℝ) := by
    have h1 := hρ.2 (lab0 q)
    rw [Real.rpow_one, Int.cast_abs] at h1
    have hxN : (pc.xN : ℝ) = 4 * (b : ℝ) * (b : ℝ) ^ ν := by
      show ((4 * b * b ^ ν : ℕ) : ℝ) = _
      push_cast; ring
    rw [hxN]
    have hb2 : (2 : ℝ) ≤ b := by exact_mod_cast hb
    nlinarith
  exact PPE.mode5_pc pc ρ hb hd hlead hK1 u hu hKu C0 Kx hC0 hKx IB hE hapc.1 hapc.2
    hBd A hcardA hρ0 (ha' ν hνa) (hb' ν hνb) (he' ν hνe) (hw1 ν hνw1)
    (hw2 ν hνw2) hw3' n hn h hh v hv0 hv

/-- **INT (5) for the `S⁺` pair weight** (`Eq5MCPP`, the pair analogue of `Eq5MCP`): the
harmonics of the quadratic coefficient `v q_h(M)² (g_{k₁,lab0})^{[2]}(x)/b^B` of the distinguished
pair label `(k₁, lab0)` are power-small against `jwPP`, uniformly in the offsets `|ρ| ≤ X^η`;
the saving `c₁` is chosen before `η₁` (recorded as `10 η₁ < c₁`) and before `P`. -/
def Eq5MCPP (b d q : ℕ) (u : ℝ) : Prop :=
  PRegimeUP d (fun pp => ∃ c1 : ℝ, 0 < c1 ∧ 10 * pp.η1 < c1 ∧ ∃ η : ℝ, 0 < η ∧
    ForPPU b d u pp (fun P pcs => ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b u ν K →
      ∀ ρ : (Fin q → Bool) → ℤ, FamOKP b ν η ρ → ∀ h < (pcs ν K).H, ∀ v : ℤ, v ≠ 0 →
        (|v| : ℝ) ≤ ((b : ℝ) ^ ν) ^ (0.01 : ℝ) →
        ‖∑ k1 ∈ (pcs ν K).kbox, ∑ k2 ∈ (pcs ν K).kbox, ∑ x ∈ Finset.range (pcs ν K).xN,
            ∑ M ∈ (pcs ν K).base.Mset, ((PMC.jwPP (pcs ν K) ρ x M k1 k2 : ℝ) : ℂ) *
              Spec.e (v * ((pcs ν K).base.q h M : ℝ) ^ 2 *
                (((hasseDeriv 2 (derivative (PMC.labC (pcs ν K) ρ k1 (lab0 q)).P)).eval
                  (x : ℤ) : ℤ) : ℝ) / (b : ℝ) ^ (pcs ν K).base.B)‖
          ≤ C * ((b : ℝ) ^ ν) ^ (-c1)))

set_option maxHeartbeats 4000000 in
/-- **PROVED**: `Eq5MCPP` (`d ≥ 3`). Port of `eq9_eq5uPU`: `τ₀` from `eq5_modePP` (before
everything), `c₁ = min(τ₀/2, 1/20)`, `k` with `Cρ⁺ 10^{-k} ≤ min(τ₀/4, 1/80)` (`countPP`),
`η₀ = c₁/10`, offset exponent `1`; `SepOK⁺` is not used. -/
theorem eq5MCPP_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd0 : 3 ≤ d) (q : ℕ) (u : ℝ)
    (hu : 0 < u) : Eq5MCPP b d q u := by
  intro m E hE a0 c0 l' ha hc0
  have ha12 : ∀ s : ℝ, 0 ≤ s → s ≤ 2 → lam d ≤ a0 s ∧ a0 s ≤ 2 * lam d :=
    fun s h0 h2 => ⟨(ha s h0 h2).1, (ha s h0 h2).2.1⟩
  obtain ⟨τ0, hτ0, Hmode⟩ := eq5_modePP b hb d hd0 q u hu
  obtain ⟨Cρ, hCρ, Hcount⟩ := countPP b hb d hd0 u hu
  set rr : ℝ := min (τ0 / 4) (1 / 80) with hrr
  have hrr0 : 0 < rr := lt_min (by positivity) (by norm_num)
  have hrr1 : rr ≤ τ0 / 4 := min_le_left _ _
  have hrr2 : rr ≤ 1 / 80 := min_le_right _ _
  obtain ⟨k1, hk1⟩ := exists_pow_lt_of_lt_one (show 0 < rr / (Cρ + 1) by positivity)
    (show (1 / 10 : ℝ) < 1 by norm_num)
  set c1 : ℝ := min (τ0 / 2) (1 / 20) with hc1
  have hc10 : 0 < c1 := lt_min (by positivity) (by norm_num)
  refine ⟨max k1 1, fun k hk hl => ⟨c1 / 10, by positivity, fun η1 hη1 hη1' =>
    ⟨1, one_pos, fun χ _ _ => ⟨c1, hc10, by show 10 * η1 < c1; linarith, 1, one_pos, ?_⟩⟩⟩⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  subst hPd
  have hd : 3 ≤ P.natDegree := hd0
  dsimp only [pwithCP] at hbands ⊢
  have hk1' : 1 ≤ k := le_trans (le_max_right _ _) hk
  have hρk : Cρ * (1 / 10 : ℝ) ^ k ≤ rr := by
    have h1 : (1 / 10 : ℝ) ^ k ≤ (1 / 10) ^ k1 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_trans (le_max_left _ _) hk)
    have h2 : (1 / 10 : ℝ) ^ k1 * (Cρ + 1) < rr := by
      rwa [lt_div_iff₀ (by positivity)] at hk1
    have h3 : (0 : ℝ) ≤ (1 / 10) ^ k := by positivity
    nlinarith
  set pp : PPrm := ⟨m, E, a0, k, CP, η1, χ⟩ with hpp
  obtain ⟨ν2, hcnt⟩ := Hcount P rfl m E hE a0 ha12 CP k hk1' η1 χ ν1 bands hbands
  have hm1 : 1 ≤ m := hE.1
  have hlam0 : 0 < lam P.natDegree := by
    unfold lam; have : (3 : ℝ) ≤ P.natDegree := by exact_mod_cast hd
    positivity
  set Δ0 : ℝ := 2 * lam P.natDegree / (m : ℝ) ^ k with hΔ0def
  have hΔ0 : 0 < Δ0 := by
    have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    positivity
  have hΔpc : ∀ ν K, (claimP_eq4_pc b P pp bands ν K).base.Δ = Δ0 := fun ν K => rfl
  set A : ℕ := ⌈Cρ / (20 * Δ0)⌉₊ with hA
  have hcard : ∀ ν, ν2 ≤ ν → ∀ K, Kok b u ν K →
      (PMC.activePP (claimP_eq4_pc b P pp bands ν K)).card ≤ A := by
    intro ν hν K hK
    have hsum := hcnt ν hν K hK
    set pc := claimP_eq4_pc b P pp bands ν K
    have hlow := Finset.card_nsmul_le_sum (PMC.activePP pc)
      (fun τ => 10 * ((τ.1 : ℝ) + τ.2.2.1) * pc.base.Δ) (20 * Δ0) (fun τ hτ => by
        have := (PPE.mem_activePP pc hτ).1
        have h2 : (2 : ℝ) ≤ τ.1 := by exact_mod_cast this
        have h3 : (0 : ℝ) ≤ τ.2.2.1 := Nat.cast_nonneg _
        show 20 * Δ0 ≤ 10 * ((τ.1 : ℝ) + τ.2.2.1) * pc.base.Δ
        rw [hΔpc]; nlinarith)
    rw [nsmul_eq_mul] at hlow
    have hp : (1 / 10 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hc : ((PMC.activePP pc).card : ℝ) ≤ Cρ / (20 * Δ0) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    exact_mod_cast hc.trans (Nat.le_ceil _)
  obtain ⟨νm, Hm⟩ := Hmode P rfl hlead pp hE ha12 bands A (max ν1 ν2)
    (fun ν hν K hK => ⟨hbands ν (le_trans (le_max_left _ _) hν) K hK,
      hcard ν (le_trans (le_max_right _ _) hν) K hK⟩)
  -- smallness of the tent widths
  set qq : ℝ := (b : ℝ) ^ (-(20 * Δ0)) with hq
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have hq0 : 0 ≤ qq := Real.rpow_nonneg (by linarith) _
  have hq1 : qq < 1 := Real.rpow_lt_one_of_one_lt_of_neg hb1 (by linarith)
  obtain ⟨ν5, hν5⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / 2 by norm_num) hq1
  refine ⟨1 + 2 * (A : ℝ), by positivity,
    max (max νm ν2) ν5, fun ν hν K hK ρ hρ h hh v hv0 hv => ?_⟩
  have hνm : νm ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hν
  have hν2 : ν2 ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hν
  have hν5' : ν5 ≤ ν := le_trans (le_max_right _ _) hν
  set pc := claimP_eq4_pc b P pp bands ν K with hpc
  have hbc : 2 ≤ pc.b := hb
  have hY1 : 1 ≤ pc.Xr := pc.base.claim_eq4_Xr_ge_one hbc
  have hY0 : 0 < pc.Xr := by linarith
  have hσ : ∀ τ : PMC.activePP pc, PPE.sg pc 1 τ ≤ 1 / 2 := by
    intro τ
    have h2 : (2 : ℝ) ≤ τ.1.1 := by exact_mod_cast (PPE.mem_activePP pc τ.2).1
    have h3 : (0 : ℝ) ≤ τ.1.2.2.1 := Nat.cast_nonneg _
    have hle : MC.sigP pc.base τ.1 ≤ pc.Xr ^ (-(20 * Δ0)) := by
      unfold MC.sigP
      apply Real.rpow_le_rpow_of_exponent_le hY1
      rw [hΔpc]; nlinarith
    have hXq : pc.Xr ^ (-(20 * Δ0)) = qq ^ ν := by
      show ((b : ℝ) ^ ν) ^ (-(20 * Δ0)) = _
      rw [hq, ← Real.rpow_natCast ((b : ℝ) ^ _), ← Real.rpow_natCast (b : ℝ) ν,
        ← Real.rpow_mul (by linarith), ← Real.rpow_mul (by linarith), mul_comm]
    have hqν : qq ^ ν ≤ qq ^ ν5 := pow_le_pow_of_le_one hq0 hq1.le hν5'
    show 1 * MC.sigP pc.base τ.1 ≤ 1 / 2
    linarith
  have hσ0 : ∀ τ, 0 < PPE.sg pc 1 τ := PPE.sg_pos pc hbc 1 one_pos
  have hM := pc.base.claim_eq4_Mset_nonempty hbc
  have hX : 0 < pc.xN := by
    unfold PCtx.xN PCtx.Xn; have : 0 < b ^ ν := pow_pos (by omega) _
    show 0 < 4 * b * b ^ ν
    positivity
  have hK0 : 0 < pc.K := Kok_one_le hb hu hK
  set N : ℕ := ⌊pc.Xr ^ (1 / 10 : ℝ)⌋₊ with hN
  set θ : ℝ := pc.Xr ^ (-τ0) with hθ
  have hcore := PPE.core5 pc ρ hbc hσ N hM hX hK0 θ (Real.rpow_nonneg hY0.le _)
    (PPE.psiPP pc ρ h v) (fun n hn => Hm ν hνm K hK ρ hρ n hn h hh v hv0 hv)
  refine le_trans (le_of_eq ?_) (hcore.trans ?_)
  · rfl
  have hmass0 : 0 ≤ claimP_eq4_mass (PPE.sg pc 1) :=
    Finset.prod_nonneg fun τ _ => (inv_pos.mpr (hσ0 τ)).le
  have hmass : claimP_eq4_mass (PPE.sg pc 1) ≤ pc.Xr ^ rr := by
    refine (PPE.mass_le pc hbc 1 le_rfl).trans ?_
    apply Real.rpow_le_rpow_of_exponent_le hY1
    exact (hcnt ν hν2 K hK).trans hρk
  have hε0 : 0 ≤ claimP_eq4_mass (PPE.sg pc 1) - claimP_eq4_tmass (PPE.sg pc 1) N := by
    linarith [claimP_eq4_tmass_le _ hσ0 hσ N]
  have hε : claimP_eq4_mass (PPE.sg pc 1) - claimP_eq4_tmass (PPE.sg pc 1) N
      ≤ (A : ℝ) * claimP_eq4_mass (PPE.sg pc 1) ^ 3 / ((N : ℝ) + 1) := by
    refine (claimP_eq4_eps_le _ hσ0 hσ N).trans ?_
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [Fintype.card_coe]
    exact_mod_cast hcard ν hν2 K hK
  have hNb : pc.Xr ^ (1 / 10 : ℝ) ≤ (N : ℝ) + 1 := (Nat.lt_floor_add_one _).le
  exact claimP_eq5_final_arith pc.Xr _ _ θ A ((N : ℝ) + 1) rr τ0 c1
    hY1 hmass0 hmass hε0 hε (by positivity) hNb rfl
    (by have := min_le_left (τ0 / 2) (1 / 20); linarith)
    (by have := min_le_right (τ0 / 2) (1 / 20); linarith)

end

end H4P.HL.UR.DC.IntMCPD

#print axioms H4P.HL.UR.DC.IntMCPD.PPE.core5
#print axioms H4P.HL.UR.DC.IntMCPD.eq5_modePP
#print axioms H4P.HL.UR.DC.IntMCPD.eq5MCPP_holds
