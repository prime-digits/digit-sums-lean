import DigitSums.H4P.HL.UR.CubeBox.IntMCPQ9_Decay
import DigitSums.H4P.HL.UR.CubeBox.IntMCPQ9_CubeLow

/-!
# App. G, `d = 2` pairs (IntMCPQ9): the window node from ANY per-sample power saving in `L`

`BlockDelMCPQwin` allows the per-sample bound `tmean^{2^{K'}} ≤ C L^{K'ρ} Σ_κ cubeCarry + C X^{-c}`
with `K' ≤ Kmax` chosen after `Nmax`.  Since `Σ_κ cubeCarry ≥ L^{-1}` (`cubeCarry_ge_inv`, slice
`h₀ = 0`), any fixed power saving `tmean ≤ C L^{-θ}` suffices: take `2^{K'} θ ≥ 1`.

Here (no `sorry`):

* `WinPowMCPQ b γ D q u` (OPEN; cube-free, weaker than `IntMCPQ9_Decay.WinDecayMCPQ`): on the
  window `¬ IdGapNZ`, every passing sample has `tmeanPP ≤ C L^{-θ} + C X^{-c}` for some `θ > 0`
  chosen after `ℓ, Nmax`;
* **`pow_two_pow_le`**: the real step `T ≤ C L^{-θ} + C X^{-c}`, `θ 2^n ≥ 1` ⟹
  `T^{2^n} ≤ (2C)^{2^n} L^{-1} + (2C)^{2^n} X^{-c}`;
* **`blockDelMCPQwin_of_pow`**: `WinPowMCPQ → BlockDelMCPQwin` (`K' = Kmax = ⌈1/θ⌉ + 1`);
* **`winPow_of_decay`**: `WinDecayMCPQ → WinPowMCPQ`;
* **`mcPairQ_of_pow`**: `Eq9MCPQ → WinPowMCPQ → MCPair` (`MCPair` unchanged).

The converse `BlockDelMCPQwin → WinPowMCPQ` holds for `GammaOK b γ` (the case of `Deg2PairOpen`):
`H4.Int.terminal_uniform` gives `Σ_κ cubeCarry ≤ C' L^{-c_T}` (`IntMCPQ9_Glued.cubeCarry_sum_small`),
then take `ρ < c_T/(2 Kmax)` and the `2^{K'}`-th root: `IntMCPQ9_PowConv.blockDelMCPQwin_iff_winPow`.
-/

open Finset Polynomial
open scoped Classical
set_option linter.unusedVariables false

namespace H4P.HL.UR.DC.IntMCPQ

open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.MultiCorner H4P.HL.UR.DC.IntMC H4P.HL.UR.DC.IntMCP
open H4 H4.Int H4.IntP H4.IntPU H4.IntPQ H4.IntPQU

noncomputable section

/-- the window node in cube-free form with a power saving in `L`. OPEN (sufficient for
`BlockDelMCPQwin`: `blockDelMCPQwin_of_pow`). -/
def WinPowMCPQ (b : ℕ) (γ : ℝ) (D q : ℕ) (u : ℝ) : Prop :=
  PRegimeQU 2 (fun pp => ∃ ℓ0 : ℝ, 0 < ℓ0 ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ0 → ∀ Nmax : ℕ,
    ∃ θ : ℝ, 0 < θ ∧ ∃ c : ℝ, 0 < c ∧ ∃ η : ℝ, 0 < η ∧
    ForPPU b 2 u pp (fun P pcs => ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b u ν K →
        ∀ Rf : ℕ → ℕ → ℝ[X], (∀ k1 k2, (Rf k1 k2).natDegree ≤ D) →
        ∀ ρ : (Fin q → Bool) → ℤ, FamOKP b ν η ρ → ∀ ε : (Fin q → Bool) → ℕ,
        ∀ N ≤ Nmax, ∀ s : PMSched (pcs ν K).H N q, PMC.SchedOKPP (pcs ν K) s →
        ∀ k1 ∈ (pcs ν K).kbox, ∀ k2 ∈ (pcs ν K).kbox, ∀ x ∈ (pcs ν K).xret,
        ∀ M ∈ Q2.Mset (pcs ν K), ∀ uu ∈ (pcs ν K).base.ubox,
        ∀ t ∈ PMC.tboxPP (pcs ν K) s, ∀ t' ∈ PMC.tboxPP (pcs ν K) s,
          ¬ PMCQ.IdGapNZ (pcs ν K) ρ ℓ k1 →
          PMCQ.pass9PPQ (pcs ν K) ρ s ℓ x M k1 k2 uu t t' →
            PMC.tmeanPP (pcs ν K) ρ s γ ε (Rf k1 k2) x M k1 k2 uu t t'
              ≤ C * ((pcs ν K).L ℓ : ℝ) ^ (-θ) + C * ((b : ℝ) ^ ν) ^ (-c)))

/-- `(a + b)^p ≤ 2^p (a^p + b^p)` for `a, b ≥ 0`. -/
theorem add_pow_le_two_pow (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (p : ℕ) :
    (a + b) ^ p ≤ 2 ^ p * (a ^ p + b ^ p) := by
  rcases le_total a b with h | h
  · have h1 : (a + b) ^ p ≤ (2 * b) ^ p := pow_le_pow_left₀ (by linarith) (by linarith) p
    have h2 : 0 ≤ a ^ p := pow_nonneg ha p
    rw [mul_pow] at h1; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) p]
  · have h1 : (a + b) ^ p ≤ (2 * a) ^ p := pow_le_pow_left₀ (by linarith) (by linarith) p
    have h2 : 0 ≤ b ^ p := pow_nonneg hb p
    rw [mul_pow] at h1; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) p]

/-- **PROVED**: the real step of `blockDelMCPQwin_of_pow`. -/
theorem pow_two_pow_le (T C Lr X θ c : ℝ) (n : ℕ) (hT : 0 ≤ T) (hC : 0 ≤ C) (hL : 1 ≤ Lr)
    (hX : 1 ≤ X) (hc : 0 < c) (hθ : 1 ≤ θ * 2 ^ n)
    (h : T ≤ C * Lr ^ (-θ) + C * X ^ (-c)) :
    T ^ (2 ^ n) ≤ (2 * C) ^ (2 ^ n) * Lr⁻¹ + (2 * C) ^ (2 ^ n) * X ^ (-c) := by
  have hL0 : 0 < Lr := by linarith
  have hX0 : 0 < X := by linarith
  set p : ℕ := 2 ^ n with hp
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by rw [hp]; push_cast; exact one_le_pow₀ (by norm_num)
  have ha : 0 ≤ C * Lr ^ (-θ) := mul_nonneg hC (Real.rpow_nonneg hL0.le _)
  have hb : 0 ≤ C * X ^ (-c) := mul_nonneg hC (Real.rpow_nonneg hX0.le _)
  have h1 : T ^ p ≤ (C * Lr ^ (-θ) + C * X ^ (-c)) ^ p := pow_le_pow_left₀ hT h p
  have h2 := add_pow_le_two_pow _ _ ha hb p
  have e1 : (C * Lr ^ (-θ)) ^ p = C ^ p * Lr ^ (-θ * p) := by
    rw [mul_pow, ← Real.rpow_natCast (Lr ^ (-θ)), ← Real.rpow_mul hL0.le]
  have e2 : (C * X ^ (-c)) ^ p = C ^ p * X ^ (-c * p) := by
    rw [mul_pow, ← Real.rpow_natCast (X ^ (-c)), ← Real.rpow_mul hX0.le]
  have hθp : -θ * (p : ℝ) ≤ -1 := by
    have : (p : ℝ) = 2 ^ n := by rw [hp]; push_cast; ring
    rw [this]; linarith
  have i1 : Lr ^ (-θ * (p : ℝ)) ≤ Lr⁻¹ := by
    rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le hL hθp
  have i2 : X ^ (-c * (p : ℝ)) ≤ X ^ (-c) :=
    Real.rpow_le_rpow_of_exponent_le hX (by nlinarith)
  have hCp : 0 ≤ C ^ p := pow_nonneg hC p
  have h2p : (0 : ℝ) ≤ 2 ^ p := by positivity
  calc T ^ p ≤ 2 ^ p * ((C * Lr ^ (-θ)) ^ p + (C * X ^ (-c)) ^ p) := h1.trans h2
    _ = 2 ^ p * (C ^ p * Lr ^ (-θ * p) + C ^ p * X ^ (-c * p)) := by rw [e1, e2]
    _ ≤ 2 ^ p * (C ^ p * Lr⁻¹ + C ^ p * X ^ (-c)) := by
        gcongr
    _ = (2 * C) ^ p * Lr⁻¹ + (2 * C) ^ p * X ^ (-c) := by rw [mul_pow]; ring

/-- `2^{⌈1/θ⌉ + 1} θ ≥ 1`. -/
theorem two_pow_ceil (θ : ℝ) (hθ : 0 < θ) : 1 ≤ θ * 2 ^ (⌈1 / θ⌉₊ + 1) := by
  have h1 : (1 / θ : ℝ) ≤ ⌈1 / θ⌉₊ := Nat.le_ceil _
  have h2 : ((⌈1 / θ⌉₊ + 1 : ℕ) : ℝ) < (2 : ℝ) ^ (⌈1 / θ⌉₊ + 1) := by
    exact_mod_cast Nat.lt_two_pow_self
  push_cast at h2
  have h3 : (1 / θ : ℝ) ≤ (2 : ℝ) ^ (⌈1 / θ⌉₊ + 1) := by linarith
  rw [div_le_iff₀ hθ] at h3
  linarith

/-- **PROVED**: any per-sample power saving in `L` on the window gives the window node. -/
theorem blockDelMCPQwin_of_pow (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (D q : ℕ) (u : ℝ)
    (h : WinPowMCPQ b γ D q u) : BlockDelMCPQwin b hb γ D q u := by
  refine pregimeQU_mono h ?_
  rintro pp ⟨ℓ0, hℓ0, H⟩
  refine ⟨ℓ0, hℓ0, fun ℓ hℓ hℓ' Nmax => ?_⟩
  obtain ⟨θ, hθ, c, hc, η, hη, H1⟩ := H ℓ hℓ hℓ' Nmax
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = ⌈1 / θ⌉₊ + 1 := ⟨_, rfl⟩
  have hθn : 1 ≤ θ * 2 ^ n := by rw [hn]; exact two_pow_ceil θ hθ
  refine ⟨n, fun ρc hρ hρ' => ⟨c, hc, η, hη, ?_⟩⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨C, hC, ν0, H2⟩ := H1 P hPd hlead CP hCP ν1 bands hbands
  refine ⟨(2 * C) ^ (2 ^ n), by positivity, ν0, fun ν hν K hK Rf hRf ρ hF ε N hN s hs k1 hk1
    k2 hk2 x hx M hM uu huu t ht t' ht' hw hp => ?_⟩
  have hT := H2 ν hν K hK Rf hRf ρ hF ε N hN s hs k1 hk1 k2 hk2 x hx M hM uu huu t ht t' ht'
    hw hp
  refine ⟨n, by omega, le_rfl, ?_⟩
  set pc : PCtx := ⟨b, P, (pwithCP pp CP).at b ν K, ν, K, bands ν K⟩ with hpc
  have hX : (1 : ℝ) ≤ (b : ℝ) ^ ν := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ b))
  have hLeq : ((pc.L ℓ : ℕ) : ℝ) = ((b ^ pc.lexp ℓ : ℕ) : ℝ) := rfl
  have hL1 : (1 : ℝ) ≤ ((pc.L ℓ : ℕ) : ℝ) := by
    rw [hLeq]; exact_mod_cast Nat.one_le_pow _ _ (by omega)
  have hT0 : 0 ≤ PMC.tmeanPP pc ρ s γ ε (Rf k1 k2) x M k1 k2 uu t t' := by
    unfold PMC.tmeanPP; exact norm_nonneg _
  have hstep := pow_two_pow_le _ C _ _ θ c n hT0 hC hL1 hX hc hθn hT
  -- the cube term dominates `L^{-1}`
  have hcube : ((pc.L ℓ : ℕ) : ℝ)⁻¹ ≤ ((pc.L ℓ : ℕ) : ℝ) ^ ((n : ℝ) * ρc) *
      ∑ κ : (Fin n → Bool) → Fin (n + 1),
        H4.Int.cubeCarry b hb γ (pc.lexp ℓ) n (fun ω => (κ ω : ℕ)) := by
    have h0 := IntMCQ.cubeCarry_ge_inv b hb γ (pc.lexp ℓ) n (by omega)
    have hS0 : ∀ κ : (Fin n → Bool) → Fin (n + 1),
        0 ≤ H4.Int.cubeCarry b hb γ (pc.lexp ℓ) n (fun ω => (κ ω : ℕ)) :=
      fun κ => by unfold H4.Int.cubeCarry; positivity
    have e0 : (fun ω : Fin n → Bool => (((fun _ => (0 : Fin (n + 1))) ω : Fin (n + 1)) : ℕ))
        = fun _ => 0 := by funext ω; simp
    have h1 : H4.Int.cubeCarry b hb γ (pc.lexp ℓ) n (fun _ => 0) ≤
        ∑ κ : (Fin n → Bool) → Fin (n + 1),
          H4.Int.cubeCarry b hb γ (pc.lexp ℓ) n (fun ω => (κ ω : ℕ)) := by
      rw [← e0]
      exact Finset.single_le_sum (f := fun κ : (Fin n → Bool) → Fin (n + 1) =>
          H4.Int.cubeCarry b hb γ (pc.lexp ℓ) n (fun ω => (κ ω : ℕ)))
        (fun κ _ => hS0 κ) (Finset.mem_univ (fun _ => (0 : Fin (n + 1))))
    have hS : 0 ≤ ∑ κ : (Fin n → Bool) → Fin (n + 1),
        H4.Int.cubeCarry b hb γ (pc.lexp ℓ) n (fun ω => (κ ω : ℕ)) :=
      Finset.sum_nonneg fun κ _ => hS0 κ
    have hR : (1 : ℝ) ≤ ((pc.L ℓ : ℕ) : ℝ) ^ ((n : ℝ) * ρc) :=
      Real.one_le_rpow hL1 (by positivity)
    rw [hLeq]
    rw [hLeq] at hR
    calc ((b ^ pc.lexp ℓ : ℕ) : ℝ)⁻¹ ≤ ∑ κ : (Fin n → Bool) → Fin (n + 1),
          H4.Int.cubeCarry b hb γ (pc.lexp ℓ) n (fun ω => (κ ω : ℕ)) := h0.trans h1
      _ ≤ _ := le_mul_of_one_le_left hS hR
  have hC2 : 0 ≤ (2 * C) ^ (2 ^ n) := by positivity
  calc PMC.tmeanPP pc ρ s γ ε (Rf k1 k2) x M k1 k2 uu t t' ^ (2 ^ n)
      ≤ (2 * C) ^ (2 ^ n) * ((pc.L ℓ : ℕ) : ℝ)⁻¹ + (2 * C) ^ (2 ^ n) * ((b : ℝ) ^ ν) ^ (-c) :=
        hstep
    _ ≤ (2 * C) ^ (2 ^ n) * (((pc.L ℓ : ℕ) : ℝ) ^ ((n : ℝ) * ρc) *
          ∑ κ : (Fin n → Bool) → Fin (n + 1),
            H4.Int.cubeCarry b hb γ (pc.lexp ℓ) n (fun ω => (κ ω : ℕ)))
          + (2 * C) ^ (2 ^ n) * ((b : ℝ) ^ ν) ^ (-c) := by gcongr
    _ = _ := by ring

/-- **PROVED**: the `X`-power form gives the `L`-power form (`θ = 1`, the `L` term unused). -/
theorem winPow_of_decay (b : ℕ) (γ : ℝ) (D q : ℕ) (u : ℝ) (h : WinDecayMCPQ b γ D q u) :
    WinPowMCPQ b γ D q u := by
  refine pregimeQU_mono h ?_
  rintro pp ⟨ℓ0, hℓ0, H⟩
  refine ⟨ℓ0, hℓ0, fun ℓ hℓ hℓ' Nmax => ?_⟩
  obtain ⟨c, hc, η, hη, H1⟩ := H ℓ hℓ hℓ' Nmax
  refine ⟨1, one_pos, c, hc, η, hη, ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨C, hC, ν0, H2⟩ := H1 P hPd hlead CP hCP ν1 bands hbands
  refine ⟨C, hC, ν0, fun ν hν K hK Rf hRf ρ hF ε N hN s hs k1 hk1 k2 hk2 x hx M hM uu huu t ht
    t' ht' hw hp => ?_⟩
  have hT := H2 ν hν K hK Rf hRf ρ hF ε N hN s hs k1 hk1 k2 hk2 x hx M hM uu huu t ht t' ht'
    hw hp
  have : 0 ≤ C * (((⟨b, P, (pwithCP pp CP).at b ν K, ν, K, bands ν K⟩ : PCtx).L ℓ : ℕ) : ℝ)
      ^ (-(1 : ℝ)) := mul_nonneg hC (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  linarith

/-- **PROVED**: the `d = 2` pair skeleton with open inputs `Eq9MCPQ` and the `L`-power window
node (`MCPair` unchanged). -/
theorem mcPairQ_of_pow (b : ℕ) (hb : 2 ≤ b) (γ : ℝ)
    (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (q : ℕ) (u : ℝ) (hu : 0 < u)
    (h9 : Eq9MCPQ b q u) (hw : WinPowMCPQ b γ 0 q u) :
    ∃ c : ℝ, 0 < c ∧ ∃ η : ℝ, 0 < η ∧
      ∀ P : ℤ[X], P.natDegree = 2 → 0 < P.leadingCoeff → MCPair b P γ q u c η :=
  mcPairQ_of_win b hb γ hγ q u hu h9 (blockDelMCPQwin_of_pow b hb γ 0 q u hw)

end

end H4P.HL.UR.DC.IntMCPQ

#print axioms H4P.HL.UR.DC.IntMCPQ.add_pow_le_two_pow
#print axioms H4P.HL.UR.DC.IntMCPQ.pow_two_pow_le
#print axioms H4P.HL.UR.DC.IntMCPQ.two_pow_ceil
#print axioms H4P.HL.UR.DC.IntMCPQ.blockDelMCPQwin_of_pow
#print axioms H4P.HL.UR.DC.IntMCPQ.winPow_of_decay
#print axioms H4P.HL.UR.DC.IntMCPQ.mcPairQ_of_pow
