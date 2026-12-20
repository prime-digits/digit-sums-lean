import DigitSums.H4P.HL.UR.CubeBox.IntMCGuard

/-!
# G4 corner family (thread mcA): the regime with `SepOK⁺` as its input (`RegimeUP`)

**Design correction** (G3-CORNERS §13). The guard form `RegimeU d (fun pr => SepPlusAt d pr → …)`
(`IntMCGuard`) quantifies the `SepOK⁺` constant `c₀⁺` *after* `k` (`SepPlusAt` is an `∃ c₀ l'`
at the point `pr`). The INT proof of (4) chooses `k` large *in terms of* the separation constant
(`Cρ 10^{-k} ≤ min(κ'(c₀), c₀/8)/16`, `IntUniform.eq4_varianceU`), so the `S⁺` rerun of (4) cannot
be proved in the guarded form. `RegimeUP` is `RegimeU` with the input `SepOK` replaced by
`SepOK⁺`: `k₀` is chosen after `c₀⁺`, exactly as in INT.

* `regimeUP_of_U : RegimeU d Φ → RegimeUP d Φ`, `regimeUP_of_guard : RegimeU d (SepPlusAt → Φ) →
  RegimeUP d Φ` (so both earlier forms plug in), `regimeUP_and`, `regimeUP_mono`, `regimeUP_pick`;
* every family node `X` has its `RegimeUP` form `XP` (`xP_of_x`, `xP_of_G` lift the other forms);
* PROVED: `samplingMCP_of_parts`, `lawMassMCP_of_mass`, `lowMCP_of_parts`, `highMCMP_of_parts`
  (the unguarded proofs verbatim over `RegimeUP`), `massMCP_of_eq4`, `mcIntU_of_claimsPP`,
  `mcSingle_of_openP`, `mcSingle_of_openEP` (with `Eq4MCP` in place of the mass node).
-/

open Finset Polynomial

namespace H4P.HL.UR.DC.IntMC

open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.MultiCorner
open H4 H4.Int H4.IntU
open scoped Classical

/-- INT's order of choices with the separation input `SepOK⁺` (G3-CORNERS §2, §13). -/
def RegimeUP (d : ℕ) (Φ : Prm → Prop) : Prop :=
  ∀ m E, HaightOK d m E → ∀ a0 c0 : ℝ, ∀ l' : ℕ,
    lam d ≤ a0 → a0 ≤ 2 * lam d → 0 < c0 → SepOKPlus d m E a0 c0 l' →
    ∃ k0 : ℕ, ∀ k, k0 ≤ k → l' ≤ k → ∃ η0 : ℝ, 0 < η0 ∧ ∀ η1 : ℝ, 0 < η1 → η1 < η0 →
      ∃ χ0 : ℝ, 0 < χ0 ∧ ∀ χ : ℝ, 0 < χ → χ < χ0 → Φ ⟨m, E, a0, k, 0, η1, χ⟩

theorem regimeUP_of_U {d : ℕ} {Φ : Prm → Prop} (h : RegimeU d Φ) : RegimeUP d Φ :=
  fun m E hE a0 c0 l' ha1 ha2 hc0 hs => h m E hE a0 c0 l' ha1 ha2 hc0 (sepOK_of_plus hs)

theorem regimeUP_of_guard {d : ℕ} {Φ : Prm → Prop}
    (h : RegimeU d (fun pr => SepPlusAt d pr → Φ pr)) : RegimeUP d Φ := by
  intro m E hE a0 c0 l' ha1 ha2 hc0 hs
  obtain ⟨k0, hk⟩ := h m E hE a0 c0 l' ha1 ha2 hc0 (sepOK_of_plus hs)
  refine ⟨k0, fun k hk0 hl => ?_⟩
  obtain ⟨η0, hη0, H⟩ := hk k hk0 hl
  refine ⟨η0, hη0, fun η1 h1 h2 => ?_⟩
  obtain ⟨χ0, hχ0, G⟩ := H η1 h1 h2
  exact ⟨χ0, hχ0, fun χ hχ hχ' => G χ hχ hχ' ⟨c0, hc0, l', hl, hs⟩⟩

theorem regimeUP_and {d : ℕ} {Φ Ψ : Prm → Prop} (h1 : RegimeUP d Φ) (h2 : RegimeUP d Ψ) :
    RegimeUP d (fun pr => Φ pr ∧ Ψ pr) := by
  intro m E hE a0 c0 l' ha1 ha2 hc0 hs
  obtain ⟨k1, hk1⟩ := h1 m E hE a0 c0 l' ha1 ha2 hc0 hs
  obtain ⟨k2, hk2⟩ := h2 m E hE a0 c0 l' ha1 ha2 hc0 hs
  refine ⟨max k1 k2, fun k hk hl => ?_⟩
  obtain ⟨e1, he1, H1⟩ := hk1 k (le_of_max_le_left hk) hl
  obtain ⟨e2, he2, H2⟩ := hk2 k (le_of_max_le_right hk) hl
  refine ⟨min e1 e2, lt_min he1 he2, fun η1 hη hη' => ?_⟩
  obtain ⟨x1, hx1, G1⟩ := H1 η1 hη (lt_of_lt_of_le hη' (min_le_left _ _))
  obtain ⟨x2, hx2, G2⟩ := H2 η1 hη (lt_of_lt_of_le hη' (min_le_right _ _))
  exact ⟨min x1 x2, lt_min hx1 hx2, fun χ hχ hχ' =>
    ⟨G1 χ hχ (lt_of_lt_of_le hχ' (min_le_left _ _)),
      G2 χ hχ (lt_of_lt_of_le hχ' (min_le_right _ _))⟩⟩

theorem regimeUP_mono {d : ℕ} {Φ Ψ : Prm → Prop} (h : RegimeUP d Φ)
    (hΦΨ : ∀ pr, Φ pr → Ψ pr) : RegimeUP d Ψ := by
  intro m E hE a0 c0 l' ha1 ha2 hc0 hs
  obtain ⟨k0, hk⟩ := h m E hE a0 c0 l' ha1 ha2 hc0 hs
  refine ⟨k0, fun k hk1 hk2 => ?_⟩
  obtain ⟨η0, hη0, H⟩ := hk k hk1 hk2
  refine ⟨η0, hη0, fun η1 h1 h2 => ?_⟩
  obtain ⟨χ0, hχ0, G⟩ := H η1 h1 h2
  exact ⟨χ0, hχ0, fun χ hχ hχ' => hΦΨ _ (G χ hχ hχ')⟩

/-- pick a point of a `RegimeUP` statement (inputs from `claim_separation_plus_exists`). -/
theorem regimeUP_pick {d : ℕ} (hd : 3 ≤ d) {Φ : Prm → Prop} (h : RegimeUP d Φ) :
    ∃ m E, HaightOK d m E ∧ ∃ pr : Prm, Φ pr ∧ pr.m = m ∧ pr.E = E ∧
      lam d ≤ pr.a0 ∧ pr.a0 ≤ 2 * lam d ∧ 1 ≤ pr.k := by
  obtain ⟨m, E, hE⟩ := claim_haight_exists d (by omega)
  obtain ⟨a0, ha1, ha2, c0, hc0, l', hs⟩ := claim_separation_plus_exists d hd m E hE
  obtain ⟨k0, hk⟩ := h m E hE a0 c0 l' ha1 ha2 hc0 hs
  obtain ⟨η0, hη0, H⟩ := hk (max k0 (max l' 1)) (le_max_left _ _)
    (le_trans (le_max_left _ _) (le_max_right _ _))
  obtain ⟨χ0, hχ0, G⟩ := H (η0 / 2) (half_pos hη0) (by linarith)
  exact ⟨m, E, hE, _, G (χ0 / 2) (half_pos hχ0) (by linarith), rfl, rfl, ha1, ha2,
    le_trans (le_max_right _ _) (le_max_right _ _)⟩

/-- `MassMC` over `RegimeUP`. -/
def MassMCP (b d q : ℕ) : Prop :=
  RegimeUP d (fun pr => ∃ c : ℝ, 0 < c ∧ ∃ η : ℝ, 0 < η ∧ ForPU b d pr (fun _ cts =>
    ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ m : ℕ, ∀ ρ : (Fin q → Bool) → ℤ,
      FamOK b ν η m ρ →
        |∑ x ∈ Finset.range (4 * (cts ν).Xn), ∑ M ∈ (cts ν).Mset, MC.jwP (cts ν) m ρ x M - 1|
          ≤ C * ((b : ℝ) ^ ν) ^ (-c) ∧
        ∑ x ∈ Finset.range (4 * (cts ν).Xn),
            |∑ M ∈ (cts ν).Mset, MC.jwP (cts ν) m ρ x M - ((4 * (cts ν).Xn : ℕ) : ℝ)⁻¹|
          ≤ C * ((b : ℝ) ^ ν) ^ (-c)))

/-- `StabilityMC` over `RegimeUP`. -/
def StabilityMCP (b d q : ℕ) : Prop :=
  RegimeUP d (fun pr => ∃ c2 : ℝ, 0 < c2 ∧ ∃ η : ℝ, 0 < η ∧ ForPU b d pr (fun _ cts =>
    ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ m : ℕ, ∀ ρ : (Fin q → Bool) → ℤ,
      FamOK b ν η m ρ → ∀ (u : Fin (cts ν).H → ℕ → ℤ) (y : ℕ → ℤ),
        (∀ h M, (|u h M| : ℝ) ≤ ((b : ℝ) ^ ν) ^ ((cts ν).Δ / 10)) →
        (∀ M, (|y M| : ℝ) ≤ ((b : ℝ) ^ ν) ^ ((cts ν).Δ / 10)) →
        ∑ x ∈ Finset.Ico (-((cts ν).Xn : ℤ)) (5 * (cts ν).Xn), ∑ M ∈ (cts ν).Mset,
          |MC.WextP (cts ν) m ρ 1
              (x + ∑ h : Fin (cts ν).H, (cts ν).q h M * u h M + ((cts ν).Q : ℤ) * y M) M
            - MC.WextP (cts ν) m ρ 1 x M| / MC.ZP (cts ν) m 1
              / (4 * ((cts ν).Xn : ℝ) * (cts ν).Mset.card)
          ≤ C * ((b : ℝ) ^ ν) ^ (-c2)))

/-- `LawMassMC` over `RegimeUP`. -/
def LawMassMCP (b d q : ℕ) : Prop :=
  RegimeUP d (fun pr => ∃ η : ℝ, 0 < η ∧ ForPU b d pr (fun _ cts => ∀ Nmax : ℕ, ∃ ν0 : ℕ,
    ∀ ν, ν0 ≤ ν → ∀ m : ℕ, ∀ ρ : (Fin q → Bool) → ℤ, FamOK b ν η m ρ →
      ∀ N ≤ Nmax, ∀ ms : MSched (cts ν).H N q, (cts ν).SchedOK ms.s →
        MC.lawMassP (cts ν) m ρ ms ≤ 2))

/-- `Eq9MC` over `RegimeUP`. -/
def Eq9MCP (b d q : ℕ) : Prop :=
  RegimeUP d (fun pr => ∃ ℓ0 : ℝ, 0 < ℓ0 ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ0 → ∀ Nmax : ℕ,
    ∃ c : ℝ, 0 < c ∧ ∃ η : ℝ, 0 < η ∧
    ForPU b d pr (fun _ cts => ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
      ∀ m : ℕ, ∀ ρ : (Fin q → Bool) → ℤ, FamOK b ν η m ρ →
      ∀ N ≤ Nmax, ∀ ms : MSched (cts ν).H N q, (cts ν).SchedOK ms.s →
        MC.failMassP (cts ν) m ρ ms ℓ ≤ C * ((b : ℝ) ^ ν) ^ (-c)))

/-- `BlockDelMC` over `RegimeUP`. -/
def BlockDelMCP (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (γ : ℝ) (D q : ℕ) : Prop :=
  RegimeUP d (fun pr => ∃ ℓ0 : ℝ, 0 < ℓ0 ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ0 →
    ∀ Nmax : ℕ, ∃ Kmax : ℕ, ∀ ϱ : ℝ, 0 < ϱ → ϱ < 1 / 10 → ∃ c : ℝ, 0 < c ∧ ∃ η : ℝ, 0 < η ∧
    ForPU b d pr (fun _ cts => ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
      ∀ Rp : ℝ[X], Rp.natDegree ≤ D → ∀ m : ℕ, ∀ ρ : (Fin q → Bool) → ℤ, FamOK b ν η m ρ →
      ∀ ε : (Fin q → Bool) → ℕ, ∀ N ≤ Nmax, ∀ ms : MSched (cts ν).H N q,
        (cts ν).SchedOK ms.s →
        ∀ x ∈ Finset.Ico (cts ν).Xn (2 * (cts ν).Xn), ∀ M ∈ (cts ν).Mset, ∀ u ∈ (cts ν).ubox,
        ∀ t ∈ (cts ν).tbox ms.s, ∀ t' ∈ (cts ν).tbox ms.s,
          MC.pass9P (cts ν) m ρ ms ℓ x M u t t' →
          ∃ K', 1 ≤ K' ∧ K' ≤ Kmax ∧
            (MC.tmeanP (cts ν) m ρ ms ε γ Rp x M u t t') ^ (2 ^ K')
              ≤ C * ((cts ν).L ℓ : ℝ) ^ ((K' : ℝ) * ϱ) *
                  ∑ κ : (Fin K' → Bool) → Fin (K' + 1),
                    cubeCarry b hb γ ((cts ν).lexp ℓ) K' (fun ω => (κ ω : ℕ))
                + C * ((b : ℝ) ^ ν) ^ (-c)))

/-- `HSchedMC` over `RegimeUP`. -/
def HSchedMCP (b d q : ℕ) : Prop :=
  RegimeUP d (fun pr => ∃ Nmax : ℕ, ForPU b d pr (fun P cts => CPOKM b P (cts 0).pr.CP →
    ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∃ N ≤ Nmax, ∃ ms : MSched (cts ν).H N q,
      (cts ν).SchedOK ms.s ∧ MC.INTP (cts ν) ms))

/-- `HStartMonoMC` over `RegimeUP`. -/
def HStartMonoMCP (b d : ℕ) (γ : ℝ) (q : ℕ) : Prop :=
  RegimeUP d (fun pr => ForPU b d pr (fun _ cts => ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
    ∀ m : ℕ, ∀ ρ : (Fin q → Bool) → ℤ, ∀ ε : (Fin q → Bool) → ℕ, ∀ Rp : ℝ[X], ∀ N : ℕ,
    ∀ ms : MSched (cts ν).H N q,
      (∀ a a' : ℕ, b ^ ν ≤ a → a' ≤ 2 * b ^ ν →
        MC.modelMC (cts ν) m ρ ε γ Rp a a' ≤ MC.PhiP (cts ν) m ρ ms 0 0 0 ε γ Rp) ∧
      ∀ k kd hc hc' : ℕ, hc ≤ hc' → (∀ i : Fin N, (i : ℕ) < k → (ms.s.band i : ℕ) ≤ hc) →
        MC.PhiP (cts ν) m ρ ms k kd hc ε γ Rp ≤ MC.PhiP (cts ν) m ρ ms k kd hc' ε γ Rp))

/-- `HCauchyMC` over `RegimeUP`. -/
def HCauchyMCP (b d : ℕ) (γ : ℝ) (q : ℕ) : Prop :=
  RegimeUP d (fun pr => ∀ Nmax : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ η : ℝ, 0 < η ∧
    ForPU b d pr (fun P cts => CPOKM b P (cts 0).pr.CP → ∃ C : ℝ, 1 ≤ C ∧
      ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ Rp : ℝ[X], ∀ m : ℕ, ∀ ρ : (Fin q → Bool) → ℤ,
      FamOK b ν η m ρ → ∀ ε : (Fin q → Bool) → ℕ, ∀ N ≤ Nmax, ∀ ms : MSched (cts ν).H N q,
        (cts ν).SchedOK ms.s → MC.INTP (cts ν) ms → ∀ k < N,
          MC.PhiP (cts ν) m ρ ms k k (claim_high_bands_deleted_hc (cts ν) ms.s k) ε γ Rp ^ 2
            ≤ C * MC.PhiP (cts ν) m ρ ms (k + 1) k
                (claim_high_bands_deleted_hc (cts ν) ms.s k) ε γ Rp
              + C * ((b : ℝ) ^ ν) ^ (-c)))

/-- `HCancelMC` over `RegimeUP`. -/
def HCancelMCP (b d : ℕ) (γ : ℝ) (q : ℕ) : Prop :=
  RegimeUP d (fun pr => ∀ Nmax : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ η : ℝ, 0 < η ∧
    ForPU b d pr (fun P cts => CPOKM b P (cts 0).pr.CP → ∃ C : ℝ, 0 ≤ C ∧
      ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ Rp : ℝ[X], ∀ m : ℕ, ∀ ρ : (Fin q → Bool) → ℤ,
      FamOK b ν η m ρ → ∀ ε : (Fin q → Bool) → ℕ, ∀ N ≤ Nmax, ∀ ms : MSched (cts ν).H N q,
        (cts ν).SchedOK ms.s → MC.INTP (cts ν) ms → ∀ k < N,
          MC.PhiP (cts ν) m ρ ms (k + 1) k (claim_high_bands_deleted_hc (cts ν) ms.s k) ε γ Rp
            ≤ MC.PhiP (cts ν) m ρ ms (k + 1) (k + 1)
                (claim_high_bands_deleted_hc (cts ν) ms.s k) ε γ Rp
              + C * ((b : ℝ) ^ ν) ^ (-c)))

/-- `HFinishMC` over `RegimeUP`. -/
def HFinishMCP (b d : ℕ) (γ : ℝ) (q : ℕ) : Prop :=
  RegimeUP d (fun pr => ∃ η : ℝ, 0 < η ∧ ForPU b d pr (fun P cts => CPOKM b P (cts 0).pr.CP →
    ∀ Nmax : ℕ, ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ Rp : ℝ[X], ∀ m : ℕ, ∀ ρ : (Fin q → Bool) → ℤ,
      FamOK b ν η m ρ → ∀ ε : (Fin q → Bool) → ℕ, ∀ N ≤ Nmax, ∀ ms : MSched (cts ν).H N q,
        (cts ν).SchedOK ms.s → MC.INTP (cts ν) ms →
          MC.PhiP (cts ν) m ρ ms N N (cts ν).H ε γ Rp ≤ MC.termP (cts ν) m ρ ms ε γ Rp))

/-- `HighMCM` over `RegimeUP`. -/
def HighMCMP (b d : ℕ) (γ : ℝ) (D q : ℕ) : Prop :=
  RegimeUP d (fun pr => ∃ p : ℕ, 1 ≤ p ∧ ∃ Nmax : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ η : ℝ, 0 < η ∧
    ForPU b d pr (fun P cts => CPOKM b P (cts 0).pr.CP → ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ,
      ∀ ν, ν0 ≤ ν → ∀ a a' : ℕ, b ^ ν ≤ a → a' ≤ 2 * b ^ ν → ∀ Rp : ℝ[X], Rp.natDegree ≤ D →
      ∀ m : ℕ, ∀ ρ : (Fin q → Bool) → ℤ, FamOK b ν η m ρ → ∀ ε : (Fin q → Bool) → ℕ,
        ∃ N ≤ Nmax, ∃ ms : MSched (cts ν).H N q, (cts ν).SchedOK ms.s ∧
          (MC.modelMC (cts ν) m ρ ε γ Rp a a') ^ p
            ≤ C * MC.termP (cts ν) m ρ ms ε γ Rp + C * ((b : ℝ) ^ ν) ^ (-c)))

/-- `SamplingMC` over `RegimeUP`. -/
def SamplingMCP (b d : ℕ) (γ : ℝ) (D q : ℕ) : Prop :=
  RegimeUP d (fun pr => ∃ c : ℝ, 0 < c ∧ ∃ η : ℝ, 0 < η ∧ ForPU b d pr (fun P cts =>
    ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ a a' : ℕ, b ^ ν ≤ a → a' ≤ 2 * b ^ ν →
      ∀ Rp : ℝ[X], Rp.natDegree ≤ D → ∀ m : ℕ, ∀ ρ : (Fin q → Bool) → ℤ, FamOK b ν η m ρ →
      ∀ ε : (Fin q → Bool) → ℕ,
        ‖∑ x ∈ Ico a a', famF b P γ m ρ ε Rp x‖
          ≤ 4 * (b : ℝ) ^ ν * MC.modelMC (cts ν) m ρ ε γ Rp a a' + C * ((b : ℝ) ^ ν) ^ (1 - c)))

/-- `LowMC` over `RegimeUP`. -/
def LowMCP (b d : ℕ) (γ : ℝ) (D q : ℕ) : Prop :=
  RegimeUP d (fun pr => ∀ Nmax : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ η : ℝ, 0 < η ∧
    ForPU b d pr (fun _ cts => ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
      ∀ Rp : ℝ[X], Rp.natDegree ≤ D → ∀ m : ℕ, ∀ ρ : (Fin q → Bool) → ℤ, FamOK b ν η m ρ →
      ∀ ε : (Fin q → Bool) → ℕ, ∀ N ≤ Nmax, ∀ ms : MSched (cts ν).H N q,
        (cts ν).SchedOK ms.s → MC.termP (cts ν) m ρ ms ε γ Rp ≤ C * ((b : ℝ) ^ ν) ^ (-c)))

/-- `Eq4MC` over `RegimeUP`. -/
def Eq4MCP (b d q : ℕ) : Prop :=
  RegimeUP d (fun pr => ∃ c1 : ℝ, 0 < c1 ∧ ∃ η : ℝ, 0 < η ∧
    ForPU b d pr (fun _ cts => ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
      ∀ m : ℕ, ∀ ρ : (Fin q → Bool) → ℤ, FamOK b ν η m ρ →
      ∀ w ∈ ({1, 4} : Finset ℝ),
        ((4 * (cts ν).Xn : ℕ) : ℝ)⁻¹ * ∑ x ∈ Finset.range (4 * (cts ν).Xn),
          (((cts ν).Mset.card : ℝ)⁻¹ * ∑ M ∈ (cts ν).Mset, MC.WP (cts ν) m ρ w x M
            - MC.ZP (cts ν) m w) ^ 2
        ≤ C * ((b : ℝ) ^ ν) ^ (-c1)))

theorem massMCP_of (b d q : ℕ) (h : MassMC b d q) : MassMCP b d q :=
  regimeUP_of_U h

theorem massMCP_of_G (b d q : ℕ) (h : MassMCG b d q) : MassMCP b d q :=
  regimeUP_of_guard h

theorem stabilityMCP_of (b d q : ℕ) (h : StabilityMC b d q) : StabilityMCP b d q :=
  regimeUP_of_U h

theorem stabilityMCP_of_G (b d q : ℕ) (h : StabilityMCG b d q) : StabilityMCP b d q :=
  regimeUP_of_guard h

theorem lawMassMCP_of (b d q : ℕ) (h : LawMassMC b d q) : LawMassMCP b d q :=
  regimeUP_of_U h

theorem lawMassMCP_of_G (b d q : ℕ) (h : LawMassMCG b d q) : LawMassMCP b d q :=
  regimeUP_of_guard h

theorem eq9MCP_of (b d q : ℕ) (h : Eq9MC b d q) : Eq9MCP b d q :=
  regimeUP_of_U h

theorem eq9MCP_of_G (b d q : ℕ) (h : Eq9MCG b d q) : Eq9MCP b d q :=
  regimeUP_of_guard h

theorem blockDelMCP_of (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (γ : ℝ) (D q : ℕ) (h : BlockDelMC b hb d γ D q) : BlockDelMCP b hb d γ D q :=
  regimeUP_of_U h

theorem blockDelMCP_of_G (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (γ : ℝ) (D q : ℕ) (h : BlockDelMCG b hb d γ D q) : BlockDelMCP b hb d γ D q :=
  regimeUP_of_guard h

theorem hSchedMCP_of (b d q : ℕ) (h : HSchedMC b d q) : HSchedMCP b d q :=
  regimeUP_of_U h

theorem hSchedMCP_of_G (b d q : ℕ) (h : HSchedMCG b d q) : HSchedMCP b d q :=
  regimeUP_of_guard h

theorem hStartMonoMCP_of (b d : ℕ) (γ : ℝ) (q : ℕ) (h : HStartMonoMC b d γ q) : HStartMonoMCP b d γ q :=
  regimeUP_of_U h

theorem hStartMonoMCP_of_G (b d : ℕ) (γ : ℝ) (q : ℕ) (h : HStartMonoMCG b d γ q) : HStartMonoMCP b d γ q :=
  regimeUP_of_guard h

theorem hCauchyMCP_of (b d : ℕ) (γ : ℝ) (q : ℕ) (h : HCauchyMC b d γ q) : HCauchyMCP b d γ q :=
  regimeUP_of_U h

theorem hCauchyMCP_of_G (b d : ℕ) (γ : ℝ) (q : ℕ) (h : HCauchyMCG b d γ q) : HCauchyMCP b d γ q :=
  regimeUP_of_guard h

theorem hCancelMCP_of (b d : ℕ) (γ : ℝ) (q : ℕ) (h : HCancelMC b d γ q) : HCancelMCP b d γ q :=
  regimeUP_of_U h

theorem hCancelMCP_of_G (b d : ℕ) (γ : ℝ) (q : ℕ) (h : HCancelMCG b d γ q) : HCancelMCP b d γ q :=
  regimeUP_of_guard h

theorem hFinishMCP_of (b d : ℕ) (γ : ℝ) (q : ℕ) (h : HFinishMC b d γ q) : HFinishMCP b d γ q :=
  regimeUP_of_U h

theorem hFinishMCP_of_G (b d : ℕ) (γ : ℝ) (q : ℕ) (h : HFinishMCG b d γ q) : HFinishMCP b d γ q :=
  regimeUP_of_guard h

theorem highMCMP_of (b d : ℕ) (γ : ℝ) (D q : ℕ) (h : HighMCM b d γ D q) : HighMCMP b d γ D q :=
  regimeUP_of_U h

theorem highMCMP_of_G (b d : ℕ) (γ : ℝ) (D q : ℕ) (h : HighMCMG b d γ D q) : HighMCMP b d γ D q :=
  regimeUP_of_guard h

theorem samplingMCP_of (b d : ℕ) (γ : ℝ) (D q : ℕ) (h : SamplingMC b d γ D q) : SamplingMCP b d γ D q :=
  regimeUP_of_U h

theorem samplingMCP_of_G (b d : ℕ) (γ : ℝ) (D q : ℕ) (h : SamplingMCG b d γ D q) : SamplingMCP b d γ D q :=
  regimeUP_of_guard h

theorem lowMCP_of (b d : ℕ) (γ : ℝ) (D q : ℕ) (h : LowMC b d γ D q) : LowMCP b d γ D q :=
  regimeUP_of_U h

theorem lowMCP_of_G (b d : ℕ) (γ : ℝ) (D q : ℕ) (h : LowMCG b d γ D q) : LowMCP b d γ D q :=
  regimeUP_of_guard h

theorem eq4MCP_of_G (b d q : ℕ) (h : Eq4MC b d q) : Eq4MCP b d q :=
  regimeUP_of_guard h

set_option maxHeartbeats 2000000 in
/-- **PROVED** (conditional on `MassMC`, `StabilityMC`): `SamplingMC` (the proof of
`H4.IntU.samplingU_holds` for the family summand and the `S⁺` law; the sampling step is
`samplingMC_at`). -/
theorem samplingMCP_of_parts (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (γ : ℝ) (D q : ℕ)
    (hMass : MassMCP b d q) (hStab : StabilityMCP b d q) : SamplingMCP b d γ D q := by
  have hreg := regimeUP_and hMass hStab
  intro m E hE a0 c0 l' ha1 ha2 hc0 hs
  obtain ⟨k0, hk⟩ := hreg m E hE a0 c0 l' ha1 ha2 hc0 hs
  refine ⟨k0, fun k hk0 hkl => ?_⟩
  obtain ⟨η0, hη0, H⟩ := hk k hk0 hkl
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hE.1
  have hd3' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hlamd : 0 < lam d := by unfold lam; positivity
  have hlam'd : lam d ≤ 1 / 3000 := by
    unfold lam
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  set Δ : ℝ := 2 * lam d / (m : ℝ) ^ k with hΔdef
  have hΔ : 0 < Δ := by positivity
  refine ⟨min η0 (min (Δ / 10) (1 / 1000)),
    lt_min hη0 (lt_min (by positivity) (by norm_num)), fun η1 h1 h2 => ?_⟩
  have h2a : η1 < η0 := lt_of_lt_of_le h2 (min_le_left _ _)
  have h2b : η1 < Δ / 10 := lt_of_lt_of_le h2 ((min_le_right _ _).trans (min_le_left _ _))
  have h2c : η1 < 1 / 1000 := lt_of_lt_of_le h2 ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨χ0, hχ0, G⟩ := H η1 h1 h2a
  refine ⟨min χ0 1, lt_min hχ0 one_pos, fun χ hχ hχ' => ?_⟩
  obtain ⟨⟨cm, hcm, ηm, hηm, Gm⟩, ⟨c2, hc2, ηs, hηs, Gs⟩⟩ := G χ hχ (lt_of_lt_of_le hχ' (min_le_left _ _))
  have hχ1 : χ ≤ 1 := (lt_of_lt_of_le hχ' (min_le_right _ _)).le
  have hc : 0 < min (min cm c2) (1 / 20) := lt_min (lt_min hcm hc2) (by norm_num)
  refine ⟨min (min cm c2) (1 / 20), hc, min ηm ηs, lt_min hηm hηs, ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  subst hPd
  have hd3 : (3 : ℝ) ≤ P.natDegree := hd3'
  have hlam : 0 < lam P.natDegree := hlamd
  have hlam' : lam P.natDegree ≤ 1 / 3000 := hlam'd
  obtain ⟨Cm, hCm, νm, HM⟩ := Gm P rfl hlead CP hCP ν1 bands hbands
  obtain ⟨Cs, hCs, νs, HS⟩ := Gs P rfl hlead CP hCP ν1 bands hbands
  dsimp (config := { zeta := false }) only [withCP] at hbands HM HS ⊢
  set pr : Prm := ⟨m, E, a0, k, CP, η1, χ⟩ with hpr
  have hDl : Dl P.natDegree pr = Δ := rfl
  set HB : ℝ := 4 * ((P.natDegree : ℝ) + 1) / Δ with hHB
  have hHB0 : 0 ≤ HB := by positivity
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have hb0 : (0 : ℝ) < b := by linarith
  have tend : ∀ s : ℝ, 0 < s → ∀ K : ℝ, ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → K ≤ ((b : ℝ) ^ ν) ^ s := by
    intro s hs K
    have ht : Filter.Tendsto (fun ν : ℕ => ((b : ℝ) ^ ν) ^ s) Filter.atTop Filter.atTop :=
      (tendsto_rpow_atTop hs).comp (tendsto_pow_atTop_atTop_of_one_lt hb1)
    exact Filter.eventually_atTop.1 (ht.eventually_ge_atTop K)
  obtain ⟨νa, hνa⟩ := tend 0.049 (by norm_num) 2
  obtain ⟨νb, hνb⟩ := tend 0.849 (by norm_num) (4 * HB + 1)
  refine ⟨8 * Cm + 4 * Cs + 8, by positivity,
    max (max ν1 (max CP 1)) (max (max νm νs) (max νa νb)), ?_⟩
  intro ν hν a a' ha ha' Rp hRp mf ρ hF ε
  have hFm : FamOK b ν ηm mf ρ := famOK_mono (by omega) (min_le_left _ _) hF
  have hFs : FamOK b ν ηs mf ρ := famOK_mono (by omega) (min_le_right _ _) hF
  have hν1 : ν1 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hν
  have hνCP : CP ≤ ν :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hν
  have hνone : 1 ≤ ν :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hν
  have hνm : νm ≤ ν :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hν
  have hνs : νs ≤ ν :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hν
  have hνa' : νa ≤ ν :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hν
  have hνb' : νb ≤ ν :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hν
  set ct : Ctx := ⟨b, P, pr, ν, bands ν⟩ with hct
  set X : ℝ := (b : ℝ) ^ ν with hXdef
  have hX1 : 1 ≤ X := one_le_pow₀ hb1.le
  have hX0 : 0 < X := by linarith
  have hXr : ct.Xr = X := rfl
  have hXnr : (ct.Xn : ℝ) = X := by simp [Ctx.Xn, ct, X]
  have hXn1 : 1 ≤ ct.Xn := by
    have : (1 : ℝ) ≤ ct.Xn := by rw [hXnr]; exact hX1
    exact_mod_cast this
  have hBν := hbands ν hν1
  have hctΔ : ct.Δ = Δ := rfl
  -- coordinates
  have hηle : ∀ h : ℕ, ct.η h ≤ η1 := by
    intro h
    show χ ^ (2 * h) * η1 ≤ η1
    have : χ ^ (2 * h) ≤ 1 := pow_le_one₀ hχ.le hχ1
    nlinarith
  have hη0' : ∀ h : ℕ, 0 ≤ ct.η h := fun h => by
    show 0 ≤ χ ^ (2 * h) * η1
    positivity
  have hRle : ∀ h : ℕ, (ct.R h : ℝ) ≤ X ^ η1 := by
    intro h
    refine (Nat.floor_le (Real.rpow_nonneg hX0.le _)).trans ?_
    exact Real.rpow_le_rpow_of_exponent_le hX1 (hηle h)
  have hR1 : ∀ h : ℕ, 1 ≤ ct.R h := by
    intro h
    exact Nat.le_floor (by rw [Nat.cast_one]; exact Real.one_le_rpow hX1 (hη0' h))
  have hXηΔ : X ^ η1 ≤ X ^ (Δ / 10) := Real.rpow_le_rpow_of_exponent_le hX1 h2b.le
  have hXη3 : X ^ η1 ≤ X ^ (1 / 1000 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 h2c.le
  have hu : ∀ u ∈ ct.ubox, ∀ h, (u h : ℝ) ≤ ct.Xr ^ (ct.Δ / 10) := by
    intro u hu h
    rw [Ctx.ubox, Fintype.mem_piFinset] at hu
    have h1 : u h < ct.R h := Finset.mem_range.1 (hu h)
    have h2 : (u h : ℝ) ≤ ct.R h := by exact_mod_cast h1.le
    rw [hXr, hctΔ]
    calc (u h : ℝ) ≤ ct.R h := h2
      _ ≤ X ^ η1 := hRle h
      _ ≤ X ^ (Δ / 10) := hXηΔ
  have huX : ∀ u ∈ ct.ubox, ∀ h, (u h : ℝ) ≤ X ^ (1 / 1000 : ℝ) := by
    intro u hu h
    rw [Ctx.ubox, Fintype.mem_piFinset] at hu
    have h1 : u h < ct.R h := Finset.mem_range.1 (hu h)
    have h2 : (u h : ℝ) ≤ ct.R h := by exact_mod_cast h1.le
    calc (u h : ℝ) ≤ ct.R h := h2
      _ ≤ X ^ η1 := hRle h
      _ ≤ X ^ (1 / 1000 : ℝ) := hXη3
  have hy : ∀ y < ct.Y, (y : ℝ) ≤ ct.Xr ^ (ct.Δ / 10) := by
    intro y hy
    have h2 : (y : ℝ) ≤ ct.Y := by exact_mod_cast hy.le
    rw [hXr, hctΔ]
    calc (y : ℝ) ≤ ct.Y := h2
      _ ≤ X ^ η1 := hRle ct.H
      _ ≤ X ^ (Δ / 10) := hXηΔ
  have hyX : ∀ y < ct.Y, (y : ℝ) ≤ X ^ (1 / 1000 : ℝ) := by
    intro y hy
    have h2 : (y : ℝ) ≤ ct.Y := by exact_mod_cast hy.le
    calc (y : ℝ) ≤ ct.Y := h2
      _ ≤ X ^ η1 := hRle ct.H
      _ ≤ X ^ (1 / 1000 : ℝ) := hXη3
  -- sizes of `b^{a_h}`, `M`, `Q`, `H`
  have hal : ∀ h : Fin ct.H, (b : ℝ) ^ (ct.bd.a h) ≤ X ^ (1 / 1000 : ℝ) := by
    intro h
    obtain ⟨-, -, -, -, l, -, -, e, he, e', -, -, hae⟩ := hBν.2.2.2.2 h h.2
    apply claim_sampling_powle b ν _ (by omega)
    have hemk : (e : ℝ) < (m : ℝ) ^ k := by
      exact_mod_cast claim_sampling_digitSet_lt m E k hE.2.1 e he
    have hmk : (0 : ℝ) < (m : ℝ) ^ k := by positivity
    have hfr : (e : ℝ) / (m : ℝ) ^ k ≤ 1 := (div_le_one hmk).2 hemk.le
    have hfr0 : 0 ≤ (e : ℝ) / (m : ℝ) ^ k := by positivity
    have hν0 : (0 : ℝ) ≤ ν := by positivity
    have hlo : 0 ≤ (a0 + lam P.natDegree * e / (m : ℝ) ^ k) * ν := by
      have : 0 ≤ lam P.natDegree * e / (m : ℝ) ^ k := by positivity
      nlinarith
    show ((bands ν).a h : ℝ) ≤ 1 / 1000 * ν
    rw [hae]
    refine (Nat.floor_le hlo).trans ?_
    have : lam P.natDegree * e / (m : ℝ) ^ k ≤ lam P.natDegree := by
      rw [mul_div_assoc]; nlinarith
    nlinarith
  have hMle : ∀ M ∈ ct.Mset, (M : ℝ) ≤ 2 * X ^ (1 / 20 : ℝ) := by
    intro M hM
    rw [Ctx.Mset, Finset.mem_Icc] at hM
    have h1 : (M : ℝ) ≤ 2 * ct.Xr ^ mu ct.d :=
      (Nat.cast_le.2 hM.2).trans (Nat.floor_le (by unfold Ctx.Xr; positivity))
    have hmu : mu ct.d ≤ 1 / 20 := by
      unfold mu
      split_ifs
      · norm_num
      · show lam P.natDegree ≤ 1 / 20
        linarith
    rw [hXr] at h1
    have := Real.rpow_le_rpow_of_exponent_le hX1 hmu
    linarith
  have hQ : (ct.Q : ℝ) ≤ X ^ (0.9 : ℝ) := by
    show ((b ^ Aex ν : ℕ) : ℝ) ≤ X ^ (0.9 : ℝ)
    push_cast
    apply claim_sampling_powle b ν _ (by omega)
    exact Nat.floor_le (by positivity)
  have hHle : (ct.H : ℝ) ≤ HB := by
    rw [hHB, ← hDl]
    exact claim_sampling_Hbound P pr ν (bands ν) hBν (by rw [hDl]; exact hΔ) hνCP hνone
  -- the shift bound
  have hXa := hνa ν hνa'
  have hXb := hνb ν hνb'
  have hS : ∀ M ∈ ct.Mset, ∀ u ∈ ct.ubox, ∀ y < ct.Y,
      ((∑ h : Fin ct.H, ct.q h M * (u h : ℤ) + (ct.Q : ℤ) * y : ℤ) : ℝ) < ct.Xr ^ (0.95 : ℝ) ∧
      ∑ h : Fin ct.H, ct.q h M * (u h : ℤ) + (ct.Q : ℤ) * y ≤ ct.Xn := by
    intro M hM u hu y hy
    have hterm : ∀ h : Fin ct.H, ((ct.q h M * (u h : ℤ) : ℤ) : ℝ) ≤ 2 * X ^ (0.052 : ℝ) := by
      intro h
      have e1 : ((ct.q h M * (u h : ℤ) : ℤ) : ℝ) = (b : ℝ) ^ (ct.bd.a h) * M * u h := by
        unfold Ctx.q; push_cast; rfl
      rw [e1]
      have hp : X ^ (1 / 1000 : ℝ) * (2 * X ^ (1 / 20 : ℝ)) * X ^ (1 / 1000 : ℝ)
          = 2 * X ^ (0.052 : ℝ) := by
        rw [show (0.052 : ℝ) = 1 / 1000 + 1 / 20 + 1 / 1000 by norm_num,
          Real.rpow_add hX0, Real.rpow_add hX0]
        ring
      rw [← hp]
      have hu0 : (0 : ℝ) ≤ u h := by positivity
      have hM0 : (0 : ℝ) ≤ M := by positivity
      exact mul_le_mul (mul_le_mul (hal h) (hMle M hM) hM0 (by positivity)) (huX u hu h) hu0
        (by positivity)
    have hsum : ((∑ h : Fin ct.H, ct.q h M * (u h : ℤ) : ℤ) : ℝ) ≤ HB * (2 * X ^ (0.052 : ℝ)) := by
      rw [Int.cast_sum]
      calc ∑ h : Fin ct.H, ((ct.q h M * (u h : ℤ) : ℤ) : ℝ)
          ≤ ∑ h : Fin ct.H, 2 * X ^ (0.052 : ℝ) := Finset.sum_le_sum fun h _ => hterm h
        _ = (ct.H : ℝ) * (2 * X ^ (0.052 : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ HB * (2 * X ^ (0.052 : ℝ)) := mul_le_mul_of_nonneg_right hHle (by positivity)
    have hQy : (((ct.Q : ℤ) * y : ℤ) : ℝ) ≤ X ^ (0.901 : ℝ) := by
      push_cast
      have hp : X ^ (0.9 : ℝ) * X ^ (1 / 1000 : ℝ) = X ^ (0.901 : ℝ) := by
        rw [← Real.rpow_add hX0]; norm_num
      rw [← hp]
      exact mul_le_mul (hQ) (hyX y hy) (by positivity) (by positivity)
    have hsplit1 : X ^ (0.901 : ℝ) = X ^ (0.849 : ℝ) * X ^ (0.052 : ℝ) := by
      rw [← Real.rpow_add hX0]; norm_num
    have hsplit2 : X ^ (0.95 : ℝ) = X ^ (0.049 : ℝ) * X ^ (0.901 : ℝ) := by
      rw [← Real.rpow_add hX0]; norm_num
    have hp52 : 0 < X ^ (0.052 : ℝ) := by positivity
    have hp901 : 0 < X ^ (0.901 : ℝ) := by positivity
    have k1 : HB * (2 * X ^ (0.052 : ℝ)) ≤ X ^ (0.901 : ℝ) / 2 := by
      rw [hsplit1]
      have := mul_le_mul_of_nonneg_right hXb hp52.le
      nlinarith
    have k2 : 2 * X ^ (0.901 : ℝ) ≤ X ^ (0.95 : ℝ) := by
      rw [hsplit2]; exact mul_le_mul_of_nonneg_right hXa hp901.le
    have hlt : ((∑ h : Fin ct.H, ct.q h M * (u h : ℤ) + (ct.Q : ℤ) * y : ℤ) : ℝ)
        < X ^ (0.95 : ℝ) := by
      rw [Int.cast_add]
      linarith
    refine ⟨by rw [hXr]; exact hlt, ?_⟩
    have h95 : X ^ (0.95 : ℝ) ≤ X := by
      calc X ^ (0.95 : ℝ) ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
        _ = X := Real.rpow_one X
    have : ((∑ h : Fin ct.H, ct.q h M * (u h : ℤ) + (ct.Q : ℤ) * y : ℤ) : ℝ) ≤ ((ct.Xn : ℤ) : ℝ) := by
      rw [Int.cast_natCast, hXnr]; linarith
    exact_mod_cast this
  -- the sampling step at scale `ν`
  have hmain := samplingMC_at ct mf ρ ε γ Rp a a' hXn1 ha ha' (Cm * X ^ (-cm)) (Cs * X ^ (-c2))
    (HM ν hνm mf ρ hFm).2 (fun u y hu hy => HS ν hνs mf ρ hFs u y hu hy) hu hy hS hR1 (hR1 _)
  rw [hXnr, hXr] at hmain
  refine hmain.trans ?_
  set c := min (min cm c2) (1 / 20 : ℝ) with hcdef
  have hcm' : c ≤ cm := (min_le_left _ _).trans (min_le_left _ _)
  have hc2' : c ≤ c2 := (min_le_left _ _).trans (min_le_right _ _)
  have hc20 : c ≤ 1 / 20 := min_le_right _ _
  have ex : ∀ t : ℝ, c ≤ t → X * X ^ (-t) ≤ X ^ (1 - c) := by
    intro t ht
    rw [show X * X ^ (-t) = X ^ (1 - t) by
      rw [sub_eq_add_neg, Real.rpow_add hX0, Real.rpow_one]]
    exact Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have e1 := ex cm hcm'
  have e2 := ex c2 hc2'
  have hceil : (⌈X ^ (0.95 : ℝ)⌉₊ : ℝ) ≤ 2 * X ^ (1 - c) := by
    have h1 : (⌈X ^ (0.95 : ℝ)⌉₊ : ℝ) < X ^ (0.95 : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : X ^ (0.95 : ℝ) ≤ X ^ (1 - c) :=
      Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
    have h3 : 1 ≤ X ^ (1 - c) := Real.one_le_rpow hX1 (by linarith)
    linarith
  have k1 := mul_le_mul_of_nonneg_left e1 hCm
  have k2 := mul_le_mul_of_nonneg_left e2 hCs
  have hrw : 4 * X * (2 * (Cm * X ^ (-cm)) + Cs * X ^ (-c2))
      = 8 * (Cm * (X * X ^ (-cm))) + 4 * (Cs * (X * X ^ (-c2))) := by ring
  rw [hrw]
  nlinarith


/-- **PROVED**: the mass bound gives the family law-mass bound (via `MC.lawMassP_le`). -/
theorem lawMassMCP_of_mass (b : ℕ) (hb : 2 ≤ b) (d q : ℕ) (h : MassMCP b d q) :
    LawMassMCP b d q := by
  refine regimeUP_mono h ?_
  intro pr ⟨c, hc, η, hη, F⟩
  refine ⟨η, hη, fun P hPd hlead CP hCP ν1 bands hbands Nmax => ?_⟩
  obtain ⟨C, hC, ν02, H2⟩ := F P hPd hlead CP hCP ν1 bands hbands
  have hlim : Filter.Tendsto (fun ν : ℕ => C * ((b : ℝ) ^ ν) ^ (-c)) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun ν : ℕ => (b : ℝ) ^ ν) Filter.atTop Filter.atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast hb)
    have h2 := (tendsto_rpow_neg_atTop hc).comp h1
    simpa using h2.const_mul C
  obtain ⟨ν03, H3⟩ := Filter.eventually_atTop.1 (hlim.eventually (gt_mem_nhds one_pos))
  refine ⟨max ν02 ν03, fun ν hν m ρ hF N _ ms hs => ?_⟩
  have hm := (H2 ν (le_trans (le_max_left _ _) hν) m ρ hF).1
  have h3 := H3 ν (le_trans (le_max_right _ _) hν)
  have hl := MC.lawMassP_le _ m ρ ms hs
  have := (abs_le.1 hm).2
  linarith

set_option maxHeartbeats 2000000 in
/-- **PROVED** (conditional on `Eq9MC`, `BlockDelMC`, `LawMassMC`): `LowMC` (the proof of
`H4.IntU.lowU_of_eq9_blockDel` for the family; `L` growth and `terminal_uniform` are reused,
`tmeanP ≤ 1`, `lawWP ≥ 0` above). -/
theorem lowMCP_of_parts (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (γ : ℝ)
    (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D q : ℕ)
    (h9 : Eq9MCP b d q) (hbd : BlockDelMCP b hb d γ D q) (hlm : LawMassMCP b d q) :
    LowMCP b d γ D q := by
  have hR := regimeUP_and h9 (regimeUP_and hbd (regimeUP_and hlm (regimeUP_of_U (lGrowthU_holds b hb d hd))))
  intro mm Eh hEh a0 c0 l' ha1 ha2 hc0 hsep
  obtain ⟨k0, hk⟩ := hR mm Eh hEh a0 c0 l' ha1 ha2 hc0 hsep
  refine ⟨k0, fun k hk0 hl => ?_⟩
  obtain ⟨η0, hη0, H⟩ := hk k hk0 hl
  refine ⟨η0, hη0, fun η1 hη1a hη1b => ?_⟩
  obtain ⟨χ0, hχ0, G⟩ := H η1 hη1a hη1b
  refine ⟨χ0, hχ0, fun χ hχa hχb => ?_⟩
  obtain ⟨⟨ℓ0, hℓ0, H9⟩, ⟨ℓ1, hℓ1, HB⟩, ⟨ηM, hηM, hlm'⟩, hLg⟩ := G χ hχa hχb
  intro Nmax
  have hℓpos : 0 < min ℓ0 ℓ1 / 2 := half_pos (lt_min hℓ0 hℓ1)
  have hℓ0' : min ℓ0 ℓ1 / 2 < ℓ0 := by have := min_le_left ℓ0 ℓ1; linarith
  have hℓ1' : min ℓ0 ℓ1 / 2 < ℓ1 := by have := min_le_right ℓ0 ℓ1; linarith
  set ℓ := min ℓ0 ℓ1 / 2 with hℓ
  obtain ⟨c9, hc9, η9, hη9, H9'⟩ := H9 ℓ hℓpos hℓ0' Nmax
  obtain ⟨Kmax, HB'⟩ := HB ℓ hℓpos hℓ1' Nmax
  obtain ⟨c5, hc5, C5, hC5, HT⟩ := terminal_uniform b hb γ hγ Kmax
  have hρpos : 0 < min (1 / 20) (c5 / (2 * (Kmax + 1))) := lt_min (by norm_num) (by positivity)
  have hρ1 : min (1 / 20) (c5 / (2 * (Kmax + 1))) < 1 / 10 :=
    lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  set ϱ := min (1 / 20 : ℝ) (c5 / (2 * (Kmax + 1))) with hϱ
  obtain ⟨cB, hcB, ηB, hηB, HB''⟩ := HB' ϱ hρpos hρ1
  obtain ⟨θ, hθ, HL⟩ := hLg ℓ hℓpos
  set Nκ : ℝ := (((Kmax + 1) ^ (2 ^ Kmax) : ℕ) : ℝ) with hNκ
  have hc6 : 0 < min (θ * c5 / 2) cB := lt_min (by positivity) hcB
  set c6 := min (θ * c5 / 2) cB with hc6def
  set qq : ℝ := (((2 ^ Kmax : ℕ) : ℝ))⁻¹ with hqq
  have hq0 : 0 < qq := by positivity
  set η := min η9 (min ηB ηM) with hηdef
  have hη : 0 < η := lt_min hη9 (lt_min hηB hηM)
  refine ⟨min c9 (c6 * qq), lt_min hc9 (mul_pos hc6 hq0), η, hη, ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨C9, hC9, ν9, H9''⟩ := H9' P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨CB, hCB, νB, HB3⟩ := HB'' P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨νL, HL'⟩ := HL P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨νM, HM⟩ := hlm' P hPd hlead CP hCP ν1 bands hbands Nmax
  dsimp (config := { zeta := false }) only [withCP] at H9'' HB3 HL' HM ⊢
  set pr : Prm := ⟨mm, Eh, a0, k, CP, η1, χ⟩ with hpr
  set E : ℝ := CB * Nκ * C5 + CB with hE
  have hE0 : 0 ≤ E := by positivity
  refine ⟨C9 + 2 * E ^ qq, add_nonneg hC9 (by positivity), max ν9 (max νB (max νL νM)), ?_⟩
  intro ν hν Rp hRp m ρ hF ε N hN ms hs
  have hb1' : 1 ≤ b := by omega
  have hF9 : FamOK b ν η9 m ρ := famOK_mono hb1' (min_le_left _ _) hF
  have hFB : FamOK b ν ηB m ρ :=
    famOK_mono hb1' ((min_le_right _ _).trans (min_le_left _ _)) hF
  have hFM : FamOK b ν ηM m ρ :=
    famOK_mono hb1' ((min_le_right _ _).trans (min_le_right _ _)) hF
  have hν9 : ν9 ≤ ν := le_trans (le_max_left _ _) hν
  have hνB : νB ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν
  have hνL : νL ≤ ν :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hν
  have hνM : νM ≤ ν :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hν
  revert ms
  set ct : Ctx := ⟨b, P, pr, ν, bands ν⟩ with hct
  intro ms hs
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
  have hb0 : (0 : ℝ) < b := by linarith
  set X : ℝ := (b : ℝ) ^ ν with hXdef
  have hX : 1 ≤ X := one_le_pow₀ hb1
  have hX0 : 0 < X := by linarith
  set ε' : ℝ := (E * X ^ (-c6)) ^ qq with hε'
  have hε'0 : 0 ≤ ε' := by positivity
  have hLr : X ^ θ ≤ (ct.L ℓ : ℝ) := HL' ν hνL
  have hXθ : 0 < X ^ θ := by positivity
  have hLr1 : 1 ≤ (ct.L ℓ : ℝ) := le_trans (Real.one_le_rpow hX hθ.le) hLr
  have hLpos : 0 < (ct.L ℓ : ℝ) := by linarith
  have hLb : (ct.L ℓ : ℝ) = (b : ℝ) ^ (ct.lexp ℓ) := by unfold Ctx.L; push_cast; rfl
  have hpass : ∀ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∀ M ∈ ct.Mset, ∀ u ∈ ct.ubox,
      ∀ t ∈ ct.tbox ms.s, ∀ t' ∈ ct.tbox ms.s, MC.pass9P ct m ρ ms ℓ x M u t t' →
        MC.tmeanP ct m ρ ms ε γ Rp x M u t t' ≤ ε' := by
    intro x hx M hM u hu t ht t' ht' hp
    obtain ⟨K', hK1, hK2, hbd'⟩ :=
      HB3 ν hνB Rp hRp m ρ hFB ε N hN ms hs x hx M hM u hu t ht t' ht' hp
    have hsum : ∑ κ : (Fin K' → Bool) → Fin (K' + 1),
        cubeCarry b hb γ (ct.lexp ℓ) K' (fun ω => (κ ω : ℕ))
          ≤ Nκ * (C5 * (ct.L ℓ : ℝ) ^ (-c5)) := by
      have hterm : ∀ κ : (Fin K' → Bool) → Fin (K' + 1),
          cubeCarry b hb γ (ct.lexp ℓ) K' (fun ω => (κ ω : ℕ)) ≤ C5 * (ct.L ℓ : ℝ) ^ (-c5) := by
        intro κ
        refine (HT K' hK1 hK2 (ct.lexp ℓ) _).trans (le_of_eq ?_)
        rw [hLb, ← Real.rpow_natCast, ← Real.rpow_mul hb0.le]
        congr 2; ring
      refine (Finset.sum_le_card_nsmul _ _ _ fun κ _ => hterm κ).trans ?_
      rw [nsmul_eq_mul, Finset.card_univ]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [hNκ]
      simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
      exact_mod_cast Nat.pow_le_pow_of_le (by omega) (Nat.pow_le_pow_right (by norm_num) hK2)
        |>.trans (Nat.pow_le_pow_left (by omega) _)
    have hK'ρ : (K' : ℝ) * ϱ ≤ c5 / 2 := by
      have hK : (K' : ℝ) ≤ Kmax := by exact_mod_cast hK2
      have hρle : ϱ ≤ c5 / (2 * (Kmax + 1)) := min_le_right _ _
      have hpos : (0 : ℝ) < 2 * (Kmax + 1) := by positivity
      have : ϱ * (2 * (Kmax + 1)) ≤ c5 := by
        have := (le_div_iff₀ hpos).1 hρle; linarith
      nlinarith [hρpos.le]
    have hLρ : (ct.L ℓ : ℝ) ^ ((K' : ℝ) * ϱ) * (ct.L ℓ : ℝ) ^ (-c5) ≤ X ^ (-c6) := by
      rw [← Real.rpow_add hLpos]
      calc (ct.L ℓ : ℝ) ^ ((K' : ℝ) * ϱ + -c5) ≤ (ct.L ℓ : ℝ) ^ (-(c5 / 2)) :=
            Real.rpow_le_rpow_of_exponent_le hLr1 (by linarith)
        _ ≤ (X ^ θ) ^ (-(c5 / 2)) := Real.rpow_le_rpow_of_nonpos hXθ hLr (by linarith)
        _ = X ^ (-(θ * c5 / 2)) := by rw [← Real.rpow_mul hX0.le]; congr 1; ring
        _ ≤ X ^ (-c6) := Real.rpow_le_rpow_of_exponent_le hX
            (by have := min_le_left (θ * c5 / 2) cB; linarith)
    have hX6b : X ^ (-cB) ≤ X ^ (-c6) :=
      Real.rpow_le_rpow_of_exponent_le hX (by have := min_le_right (θ * c5 / 2) cB; linarith)
    have h1 := mul_le_mul_of_nonneg_left hsum
      (show 0 ≤ CB * (ct.L ℓ : ℝ) ^ ((K' : ℝ) * ϱ) by positivity)
    have h3 := mul_le_mul_of_nonneg_left hLρ (show 0 ≤ CB * Nκ * C5 by positivity)
    have h4 := mul_le_mul_of_nonneg_left hX6b hCB
    have hEX : E * X ^ (-c6) = CB * Nκ * C5 * X ^ (-c6) + CB * X ^ (-c6) := by rw [hE]; ring
    have h2 : CB * (ct.L ℓ : ℝ) ^ ((K' : ℝ) * ϱ) * (Nκ * (C5 * (ct.L ℓ : ℝ) ^ (-c5)))
        = CB * Nκ * C5 * ((ct.L ℓ : ℝ) ^ ((K' : ℝ) * ϱ) * (ct.L ℓ : ℝ) ^ (-c5)) := by ring
    have htm : (MC.tmeanP ct m ρ ms ε γ Rp x M u t t') ^ (2 ^ K') ≤ E * X ^ (-c6) := by
      rw [hEX]; linarith
    have ht0 : 0 ≤ MC.tmeanP ct m ρ ms ε γ Rp x M u t t' := norm_nonneg _
    have ht1 := MC.tmeanP_le_one ct m ρ ms ε γ Rp x M u t t'
    have htm' : (MC.tmeanP ct m ρ ms ε γ Rp x M u t t') ^ (2 ^ Kmax) ≤ E * X ^ (-c6) :=
      (pow_le_of_le_one' ht0 ht1 (Nat.pow_le_pow_right (by norm_num) hK2)).trans htm
    have hroot := Real.pow_rpow_inv_natCast ht0 (by positivity : (2 ^ Kmax : ℕ) ≠ 0)
    rw [← hroot]
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast htm') hq0.le
  have hterm : MC.termP ct m ρ ms ε γ Rp
      ≤ MC.failMassP ct m ρ ms ℓ + ε' * MC.lawMassP ct m ρ ms := by
    have hle : MC.termP ct m ρ ms ε γ Rp ≤ ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ ct.Mset,
        ∑ u ∈ ct.ubox, ∑ t ∈ ct.tbox ms.s, ∑ t' ∈ ct.tbox ms.s,
          ((if MC.pass9P ct m ρ ms ℓ x M u t t' then 0 else MC.lawWP ct m ρ ms x M u t t')
            + ε' * MC.lawWP ct m ρ ms x M u t t') := by
      unfold MC.termP
      gcongr with x hx M hM u hu t ht t' ht'
      have hw := MC.lawWP_nonneg ct m ρ ms x M u t t'
      have h1 := MC.tmeanP_le_one ct m ρ ms ε γ Rp x M u t t'
      split_ifs with hp
      · have := hpass x hx M hM u hu t ht t' ht' hp
        nlinarith
      · nlinarith
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hle
    unfold MC.failMassP MC.lawMassP
    exact hle
  have hfail := H9'' ν hν9 m ρ hF9 N hN ms hs
  have hmass := HM ν hνM m ρ hFM N hN ms hs
  have hε'eq : ε' = E ^ qq * X ^ (-c6 * qq) := by
    rw [hε', Real.mul_rpow hE0 (by positivity), ← Real.rpow_mul hX0.le]
  have hc : min c9 (c6 * qq) ≤ c9 := min_le_left _ _
  have hc' : min c9 (c6 * qq) ≤ c6 * qq := min_le_right _ _
  have e9 : X ^ (-c9) ≤ X ^ (-(min c9 (c6 * qq))) :=
    Real.rpow_le_rpow_of_exponent_le hX (by linarith)
  have e6 : X ^ (-c6 * qq) ≤ X ^ (-(min c9 (c6 * qq))) :=
    Real.rpow_le_rpow_of_exponent_le hX (by linarith)
  have hEq0 : 0 ≤ E ^ qq := by positivity
  have k1 := mul_le_mul_of_nonneg_left e9 hC9
  have k2 := mul_le_mul_of_nonneg_left e6 hEq0
  have k3 := mul_le_mul_of_nonneg_left hmass hε'0
  rw [hε'eq] at k3
  nlinarith

set_option maxHeartbeats 2000000 in
/-- **PROVED** (conditional on the five §6 family nodes and `MassMC`): `HighMCM` (the proof of
`highU_of_parts`, with `p = 2^Nmax`). -/
theorem highMCMP_of_parts (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (γ : ℝ) (D q : ℕ)
    (hSU : HSchedMCP b d q) (hSM : HStartMonoMCP b d γ q) (hMa : MassMCP b d q)
    (hCU : HCauchyMCP b d γ q) (hNU : HCancelMCP b d γ q) (hFU : HFinishMCP b d γ q) :
    HighMCMP b d γ D q := by
  have H := regimeUP_and hSU (regimeUP_and hSM (regimeUP_and hMa
    (regimeUP_and hCU (regimeUP_and hNU hFU))))
  intro mm Eh hEh a0 c0 l' ha1 ha2 hc0' hsep
  obtain ⟨k0, hk⟩ := H mm Eh hEh a0 c0 l' ha1 ha2 hc0' hsep
  refine ⟨k0, fun k hk0 hl => ?_⟩
  obtain ⟨η0, hη0, H1⟩ := hk k hk0 hl
  refine ⟨η0, hη0, fun η1 hη1a hη1b => ?_⟩
  obtain ⟨χ0, hχ0, G⟩ := H1 η1 hη1a hη1b
  refine ⟨χ0, hχ0, fun χ hχa hχb => ?_⟩
  obtain ⟨⟨Nmax, hS⟩, hSMa, ⟨cM, hcM, ηM, hηM, hMa'⟩, hCa, hCn, ⟨ηF, hηF, hF⟩⟩ := G χ hχa hχb
  obtain ⟨c3, hc3, η3, hη3, hCa'⟩ := hCa Nmax
  obtain ⟨c4, hc4, η4, hη4, hCn'⟩ := hCn Nmax
  set c : ℝ := min c3 c4 with hc
  have hc0 : 0 < c := lt_min hc3 hc4
  set η : ℝ := min (min ηM ηF) (min η3 η4) with hηdef
  have hηpos : 0 < η := lt_min (lt_min hηM hηF) (lt_min hη3 hη4)
  refine ⟨2 ^ Nmax, Nat.one_le_two_pow, Nmax, c, hc0, η, hηpos, ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands hCPM
  obtain ⟨νS, hSν⟩ := hS P hPd hlead CP hCP ν1 bands hbands hCPM
  obtain ⟨νB, hBν⟩ := hSMa P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨CM, hCM, νM, hMν⟩ := hMa' P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨C3, hC3, ν3, h3⟩ := hCa' P hPd hlead CP hCP ν1 bands hbands hCPM
  obtain ⟨C4, hC4, ν4, h4⟩ := hCn' P hPd hlead CP hCP ν1 bands hbands hCPM
  obtain ⟨νF, hFν⟩ := hF P hPd hlead CP hCP ν1 bands hbands hCPM Nmax
  have hlim : Filter.Tendsto (fun ν : ℕ => CM * ((b : ℝ) ^ ν) ^ (-cM)) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun ν : ℕ => (b : ℝ) ^ ν) Filter.atTop Filter.atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast hb)
    have h2 := (tendsto_rpow_neg_atTop hcM).comp h1
    simpa using h2.const_mul CM
  obtain ⟨νL, HL⟩ := Filter.eventually_atTop.1 (hlim.eventually (gt_mem_nhds one_pos))
  set cts : ℕ → Ctx := fun ν => ⟨b, P, withCP ⟨mm, Eh, a0, k, 0, η1, χ⟩ CP, ν, bands ν⟩ with hcts
  set Cs : ℝ := C3 * (1 + C4) with hCs
  have hCs1 : 1 ≤ Cs := by nlinarith
  set GG : ℝ := claim_high_bands_deleted_G Cs Nmax with hGG
  have hGG1 : 1 ≤ GG := claim_high_bands_deleted_G_one_le Cs hCs1 Nmax
  refine ⟨2 ^ (2 ^ Nmax) * GG, by positivity,
    max (max νS νB) (max (max ν3 ν4) (max νF (max νM νL))), ?_⟩
  intro ν hν a a' ha ha' Rp _hRp mf ρ hFam ε
  have hνS : νS ≤ ν := by omega
  have hνB : νB ≤ ν := by omega
  have hν3 : ν3 ≤ ν := by omega
  have hν4 : ν4 ≤ ν := by omega
  have hνF : νF ≤ ν := by omega
  have hνM : νM ≤ ν := by omega
  have hνL : νL ≤ ν := by omega
  have hb1' : 1 ≤ b := by omega
  have eM : η ≤ ηM := by
    rw [hηdef]; exact le_trans (min_le_left _ _) (min_le_left _ _)
  have eF : η ≤ ηF := by
    rw [hηdef]; exact le_trans (min_le_left _ _) (min_le_right _ _)
  have e3' : η ≤ η3 := by
    rw [hηdef]; exact le_trans (min_le_right _ _) (min_le_left _ _)
  have e4' : η ≤ η4 := by
    rw [hηdef]; exact le_trans (min_le_right _ _) (min_le_right _ _)
  have hFM : FamOK b ν ηM mf ρ := famOK_mono hb1' eM hFam
  have hFF : FamOK b ν ηF mf ρ := famOK_mono hb1' eF hFam
  have hF3 : FamOK b ν η3 mf ρ := famOK_mono hb1' e3' hFam
  have hF4 : FamOK b ν η4 mf ρ := famOK_mono hb1' e4' hFam
  obtain ⟨N, hN, ms, hsOK, hsINT⟩ := hSν ν hνS
  obtain ⟨hstart0, hmono⟩ := hBν ν hνB mf ρ ε Rp N ms
  have hmass : ∑ x ∈ Finset.range (4 * (cts ν).Xn), ∑ M ∈ (cts ν).Mset,
      MC.jwP (cts ν) mf ρ x M ≤ 2 := by
    have hm := (hMν ν hνM mf ρ hFM).1
    have := (abs_le.1 hm).2
    have h3' := HL ν hνL
    linarith
  have hmod0 := MC.modelMC_nonneg (cts ν) mf ρ ε γ Rp a a'
  have hmod2 : MC.modelMC (cts ν) mf ρ ε γ Rp a a' ≤ 2 :=
    (MC.modelMC_le (cts ν) mf ρ ε γ Rp a a').trans hmass
  refine ⟨N, hN, ms, hsOK, ?_⟩
  have hb1 : (1 : ℝ) ≤ (b : ℝ) ^ ν := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ b))
  set E : ℝ := ((b : ℝ) ^ ν) ^ (-c) with hE
  have hE0 : 0 ≤ E := Real.rpow_nonneg (by positivity) _
  have hE1 : E ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hb1 (by linarith)
  have hE3 : ((b : ℝ) ^ ν) ^ (-c3) ≤ E :=
    Real.rpow_le_rpow_of_exponent_le hb1 (by simp only [neg_le_neg_iff]; exact min_le_left _ _)
  have hE4 : ((b : ℝ) ^ ν) ^ (-c4) ≤ E :=
    Real.rpow_le_rpow_of_exponent_le hb1 (by simp only [neg_le_neg_iff]; exact min_le_right _ _)
  set Φ : ℕ → ℝ := fun k => MC.PhiP (cts ν) mf ρ ms k k
    (claim_high_bands_deleted_hc (cts ν) ms.s k) ε γ Rp with hΦ
  have hΦ0 : ∀ k, 0 ≤ Φ k := fun k => MC.PhiP_nonneg (cts ν) mf ρ ms _ _ _ ε γ Rp
  have hstep : ∀ k < N, Φ k ^ 2 ≤ Cs * (Φ (k + 1) + E) := by
    intro k hk
    have e3 := h3 ν hν3 Rp mf ρ hF3 ε N hN ms hsOK hsINT k hk
    have e4 := h4 ν hν4 Rp mf ρ hF4 ε N hN ms hsOK hsINT k hk
    have hmono' : MC.PhiP (cts ν) mf ρ ms (k + 1) (k + 1)
        (claim_high_bands_deleted_hc (cts ν) ms.s k) ε γ Rp ≤ Φ (k + 1) := by
      apply hmono
      · unfold claim_high_bands_deleted_hc
        rw [dif_pos hk]
        by_cases hk1 : k + 1 < N
        · rw [dif_pos hk1]
          exact hsINT.1 _ _ (Fin.mk_le_mk.2 (by omega))
        · rw [dif_neg hk1]; exact le_of_lt (ms.s.band ⟨k, hk⟩).2
      · intro i hi
        unfold claim_high_bands_deleted_hc
        rw [dif_pos hk]
        exact hsINT.1 _ _ (Fin.mk_le_mk.2 (by omega))
    have hC4E : C4 * ((b : ℝ) ^ ν) ^ (-c4) ≤ C4 * E := mul_le_mul_of_nonneg_left hE4 hC4
    have hC3E : C3 * ((b : ℝ) ^ ν) ^ (-c3) ≤ C3 * E :=
      mul_le_mul_of_nonneg_left hE3 (by linarith)
    have hΦk1 := hΦ0 (k + 1)
    calc Φ k ^ 2 ≤ C3 * MC.PhiP (cts ν) mf ρ ms (k + 1) k
            (claim_high_bands_deleted_hc (cts ν) ms.s k) ε γ Rp
              + C3 * ((b : ℝ) ^ ν) ^ (-c3) := e3
      _ ≤ C3 * (Φ (k + 1) + C4 * E) + C3 * E := by
          have := mul_le_mul_of_nonneg_left (e4.trans (add_le_add hmono' le_rfl))
            (by linarith : (0 : ℝ) ≤ C3)
          nlinarith
      _ ≤ Cs * (Φ (k + 1) + E) := by
          rw [hCs]; nlinarith [mul_nonneg hC4 hΦk1, mul_nonneg (by linarith : (0:ℝ) ≤ C3) hΦk1]
  have hit := claim_high_bands_deleted_iter Φ Cs E hCs1 hE0 hE1 hΦ0 N hstep N 0 (by omega)
  have hstart : MC.modelMC (cts ν) mf ρ ε γ Rp a a' ≤ Φ 0 :=
    (hstart0 a a' ha ha').trans
      (hmono 0 0 0 _ (Nat.zero_le _) (fun i hi => absurd hi (Nat.not_lt_zero _)))
  have hfin : Φ N ≤ MC.termP (cts ν) mf ρ ms ε γ Rp := by
    have := hFν ν hνF Rp mf ρ hFF ε N hN ms hsOK hsINT
    simp only [hΦ, claim_high_bands_deleted_hc, lt_irrefl, dif_neg, not_false_eq_true]
    exact this
  have hlift := claim_high_bands_deleted_lift _ _ hmod0 hmod2 hstart N Nmax hN
  have hGN : claim_high_bands_deleted_G Cs N ≤ GG := claim_high_bands_deleted_G_mono Cs hCs1 hN
  simp only [zero_add] at hit
  have hterm0 : 0 ≤ MC.termP (cts ν) mf ρ ms ε γ Rp := (hΦ0 N).trans hfin
  calc MC.modelMC (cts ν) mf ρ ε γ Rp a a' ^ 2 ^ Nmax ≤ 2 ^ (2 ^ Nmax) * Φ 0 ^ (2 ^ N) := hlift
    _ ≤ 2 ^ (2 ^ Nmax) * (claim_high_bands_deleted_G Cs N * (Φ N + E)) :=
        mul_le_mul_of_nonneg_left hit (by positivity)
    _ ≤ 2 ^ (2 ^ Nmax) * (GG * (MC.termP (cts ν) mf ρ ms ε γ Rp + E)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul hGN (add_le_add hfin le_rfl) (add_nonneg (hΦ0 N) hE0) (by linarith)
    _ = 2 ^ (2 ^ Nmax) * GG * MC.termP (cts ν) mf ρ ms ε γ Rp + 2 ^ (2 ^ Nmax) * GG * E := by
        ring

/-- **PROVED** (port of `massMCG_of_eq4` over `RegimeUP`). -/
theorem massMCP_of_eq4 (b : ℕ) (hb : 2 ≤ b) (d q : ℕ) (h : Eq4MCP b d q) : MassMCP b d q := by
  refine regimeUP_mono h ?_
  intro pr H
  obtain ⟨c1, hc1, η, hη, F⟩ := H
  refine ⟨c1 / 2, by positivity, η, hη, fun P hPd hlead CP hCP ν1 bands hB => ?_⟩
  obtain ⟨C, hC, ν0, H'⟩ := F P hPd hlead CP hCP ν1 bands hB
  refine ⟨Real.sqrt C, Real.sqrt_nonneg _, ν0, fun ν hν mf ρ hF => ?_⟩
  have h4' := H' ν hν mf ρ hF 1 (by simp)
  set ct : Ctx := ⟨b, P, withCP pr CP, ν, bands ν⟩ with hct
  have hXn : ct.Xn = b ^ ν := rfl
  have hZ1 : (1 : ℝ) ≤ MC.ZP ct mf 1 := MC.ZP_one_le ct mf hb
  have hNpos : 0 < 4 * ct.Xn := by
    rw [hXn]; have : 0 < b ^ ν := pow_pos (by omega) _; omega
  set Z := MC.ZP ct mf 1 with hZdef
  set f : ℕ → ℝ := fun x => (ct.Mset.card : ℝ)⁻¹ * ∑ M ∈ ct.Mset, MC.WP ct mf ρ 1 (x : ℤ) M with hf
  have hjw : ∀ x ∈ Finset.range (4 * ct.Xn),
      ∑ M ∈ ct.Mset, MC.jwP ct mf ρ (x : ℤ) M = f x / Z / ((4 * ct.Xn : ℕ) : ℝ) := by
    intro x hx
    have hx' : 0 ≤ (x : ℤ) ∧ (x : ℤ) < 4 * (ct.Xn : ℤ) := by
      rw [Finset.mem_range] at hx
      constructor
      · positivity
      · exact_mod_cast hx
    simp only [MC.jwP, MC.WextP, if_pos hx', hf]
    rw [← Finset.sum_div, ← Finset.sum_div]
    push_cast
    have hZ0 : MC.ZP ct mf 1 ≠ 0 := by have : (1:ℝ) ≤ MC.ZP ct mf 1 := hZ1; linarith
    have hX0 : (ct.Xn : ℝ) ≠ 0 := by
      have : 0 < ct.Xn := by rw [hXn]; exact pow_pos (by omega) _
      exact_mod_cast this.ne'
    by_cases hc : (ct.Mset.card : ℝ) = 0
    · simp [hc]
    · field_simp
      rfl
  have hS : ((((4 * ct.Xn : ℕ)) : ℝ))⁻¹ * ∑ x ∈ Finset.range (4 * ct.Xn), (f x - Z) ^ 2
      ≤ C * ((b : ℝ) ^ ν) ^ (-c1) := h4'
  obtain ⟨hm1, hm2⟩ := claim_mass_core (4 * ct.Xn) hNpos f Z _ hZ1 hS
  have hsq : Real.sqrt (C * ((b : ℝ) ^ ν) ^ (-c1))
      = Real.sqrt C * ((b : ℝ) ^ ν) ^ (-(c1 / 2)) := by
    rw [Real.sqrt_mul hC, Real.sqrt_eq_rpow (((b : ℝ) ^ ν) ^ (-c1)),
      ← Real.rpow_mul (by positivity)]
    congr 2
    ring
  rw [hsq] at hm1 hm2
  have hNr : (0 : ℝ) < ((4 * ct.Xn : ℕ) : ℝ) := by exact_mod_cast hNpos
  constructor
  · have e1 : ∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ ct.Mset, MC.jwP ct mf ρ (x : ℤ) M - 1
        = ((4 * ct.Xn : ℕ) : ℝ)⁻¹ * ∑ x ∈ Finset.range (4 * ct.Xn), (f x / Z - 1) := by
      rw [Finset.sum_congr rfl hjw, Finset.sum_sub_distrib]
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [← Finset.sum_div]
      field_simp
    rw [e1]; exact hm1
  · have e2 : ∀ x ∈ Finset.range (4 * ct.Xn),
        |∑ M ∈ ct.Mset, MC.jwP ct mf ρ (x : ℤ) M - ((4 * ct.Xn : ℕ) : ℝ)⁻¹|
          = ((4 * ct.Xn : ℕ) : ℝ)⁻¹ * |f x / Z - 1| := by
      intro x hx
      rw [hjw x hx]
      have : f x / Z / ((4 * ct.Xn : ℕ) : ℝ) - ((4 * ct.Xn : ℕ) : ℝ)⁻¹
          = ((4 * ct.Xn : ℕ) : ℝ)⁻¹ * (f x / Z - 1) := by ring
      rw [this, abs_mul, abs_of_pos (inv_pos.mpr hNr)]
    rw [Finset.sum_congr rfl e2, ← Finset.mul_sum]
    exact hm2

/-- **Middle-layer assembly over `RegimeUP`** (PROVED; port of `mcIntU_of_claimsP`). -/
theorem mcIntU_of_claimsPP (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (γ : ℝ) (D q : ℕ)
    (hS : RegimeUP d (fun pr => ∃ c : ℝ, 0 < c ∧ ∃ η : ℝ, 0 < η ∧
      ForPU b d pr (fun P cts =>
        ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ a a' : ℕ, b ^ ν ≤ a → a' ≤ 2 * b ^ ν →
        ∀ Rp : ℝ[X], Rp.natDegree ≤ D → ∀ m : ℕ, ∀ ρ : (Fin q → Bool) → ℤ, FamOK b ν η m ρ →
        ∀ ε : (Fin q → Bool) → ℕ,
          ‖∑ x ∈ Ico a a', famF b P γ m ρ ε Rp x‖
            ≤ 4 * (b : ℝ) ^ ν * MC.modelMC (cts ν) m ρ ε γ Rp a a'
              + C * ((b : ℝ) ^ ν) ^ (1 - c))))
    (hH : RegimeUP d (fun pr => ∃ p : ℕ, 1 ≤ p ∧ ∃ Nmax : ℕ, ∃ c : ℝ, 0 < c ∧
      ∃ η : ℝ, 0 < η ∧ ForPU b d pr (fun P cts => CPOKM b P (cts 0).pr.CP → ∃ C : ℝ, 0 ≤ C ∧
        ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ a a' : ℕ, b ^ ν ≤ a → a' ≤ 2 * b ^ ν →
        ∀ Rp : ℝ[X], Rp.natDegree ≤ D → ∀ m : ℕ, ∀ ρ : (Fin q → Bool) → ℤ, FamOK b ν η m ρ →
        ∀ ε : (Fin q → Bool) → ℕ, ∃ N ≤ Nmax, ∃ ms : MSched (cts ν).H N q,
          (cts ν).SchedOK ms.s ∧ (MC.modelMC (cts ν) m ρ ε γ Rp a a') ^ p
            ≤ C * MC.termP (cts ν) m ρ ms ε γ Rp + C * ((b : ℝ) ^ ν) ^ (-c))))
    (hL : RegimeUP d (fun pr => ∀ Nmax : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ η : ℝ, 0 < η ∧
      ForPU b d pr (fun _ cts => ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
        ∀ Rp : ℝ[X], Rp.natDegree ≤ D → ∀ m : ℕ, ∀ ρ : (Fin q → Bool) → ℤ, FamOK b ν η m ρ →
        ∀ ε : (Fin q → Bool) → ℕ, ∀ N ≤ Nmax, ∀ ms : MSched (cts ν).H N q,
          (cts ν).SchedOK ms.s → MC.termP (cts ν) m ρ ms ε γ Rp ≤ C * ((b : ℝ) ^ ν) ^ (-c)))) :
    MCIntU b d γ D q := by
  obtain ⟨m, E, hE, pr, ⟨hS1, hH1, hL1⟩, hm, hEE, ha1, ha2, hk⟩ :=
    regimeUP_pick hd (regimeUP_and hS (regimeUP_and hH hL))
  obtain ⟨c1, hc1, ηS, hηS, FS⟩ := hS1
  obtain ⟨p, hp, Nmax, c2, hc2, ηH, hηH, FH⟩ := hH1
  obtain ⟨c3, hc3, ηL, hηL, FL'⟩ := hL1 Nmax
  have hc' : 0 < min c2 c3 := lt_min hc2 hc3
  set η := min ηS (min ηH ηL) with hηdef
  have hη : 0 < η := lt_min hηS (lt_min hηH hηL)
  refine ⟨min c1 (min c2 c3 / p), lt_min hc1 (div_pos hc' (by exact_mod_cast hp)), η, hη, ?_⟩
  intro P hPd hlead
  obtain ⟨CP0, hCP0⟩ := claim_CP_exists b hb P
  set CP := CP0 + P.natDegree with hCPdef
  have hCP : CPOK b P CP := cpok_add b (by omega) P CP0 _ hCP0
  have hCPM : CPOKM b P CP := cpokM_of_cpok b P CP0 hCP0
  have hd' : 3 ≤ P.natDegree := hPd ▸ hd
  have hE' : HaightOK P.natDegree (withCP pr CP).m (withCP pr CP).E := by
    show HaightOK P.natDegree pr.m pr.E
    rw [hm, hEE, hPd]; exact hE
  have ha1' : lam P.natDegree ≤ (withCP pr CP).a0 := by
    show lam P.natDegree ≤ pr.a0
    rw [hPd]; exact ha1
  have ha2' : (withCP pr CP).a0 ≤ 2 * lam P.natDegree := by
    show pr.a0 ≤ 2 * lam P.natDegree
    rw [hPd]; exact ha2
  obtain ⟨ν1, bands, hbands⟩ := claim_bands_exist b hb P hd' (withCP pr CP) hE' ha1' ha2' hk
  obtain ⟨C1, hC1, ν01, hS'⟩ := FS P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨C2, hC2, ν02, hH'⟩ := FH P hPd hlead CP hCP ν1 bands hbands hCPM
  obtain ⟨C3, hC3, ν03, hL'⟩ := FL' P hPd hlead CP hCP ν1 bands hbands
  refine ⟨4 * (C2 * C3 + C2) ^ ((p : ℝ)⁻¹) + C1, max ν01 (max ν02 ν03), ?_⟩
  intro ν hν a a' ha ha' R hR mm hm1 hm2 ρ hρ hρb ε
  have hν1 : ν01 ≤ ν := by omega
  have hν2 : ν02 ≤ ν := by omega
  have hν3 : ν03 ≤ ν := by omega
  have hX : (1 : ℝ) ≤ (b : ℝ) ^ ν := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ b))
  have hF : FamOK b ν η mm ρ := ⟨hm1, hm2, hρ, hρb⟩
  have eS : η ≤ ηS := by rw [hηdef]; exact min_le_left _ _
  have eH : η ≤ ηH := by rw [hηdef]; exact le_trans (min_le_right _ _) (min_le_left _ _)
  have eL : η ≤ ηL := by rw [hηdef]; exact le_trans (min_le_right _ _) (min_le_right _ _)
  have hFS : FamOK b ν ηS mm ρ := famOK_mono (by omega) eS hF
  have hFH : FamOK b ν ηH mm ρ := famOK_mono (by omega) eH hF
  have hFL : FamOK b ν ηL mm ρ := famOK_mono (by omega) eL hF
  have h1 := hS' ν hν1 a a' ha ha' R hR mm ρ hFS ε
  obtain ⟨N, hN, ms, hms, h2⟩ := hH' ν hν2 a a' ha ha' R hR mm ρ hFH ε
  have h3 := hL' ν hν3 R hR mm ρ hFL ε N hN ms hms
  have h2' : (MC.modelMC (⟨b, P, withCP pr CP, ν, bands ν⟩ : Ctx) mm ρ ε γ R a a') ^ p
      ≤ (C2 * C3 + C2) * ((b : ℝ) ^ ν) ^ (-(min c2 c3)) := by
    have e3 : ((b : ℝ) ^ ν) ^ (-c3) ≤ ((b : ℝ) ^ ν) ^ (-(min c2 c3)) :=
      Real.rpow_le_rpow_of_exponent_le hX (by have := min_le_right c2 c3; linarith)
    have e2 : ((b : ℝ) ^ ν) ^ (-c2) ≤ ((b : ℝ) ^ ν) ^ (-(min c2 c3)) :=
      Real.rpow_le_rpow_of_exponent_le hX (by have := min_le_left c2 c3; linarith)
    have := mul_le_mul_of_nonneg_left h3 hC2
    have := mul_le_mul_of_nonneg_left e3 (mul_nonneg hC2 hC3)
    have := mul_le_mul_of_nonneg_left e2 hC2
    nlinarith
  exact final_bound _ _ _ C1 c1 _ _ p hX hp hC1 (by positivity) h1 h2'

/-- **G4 assembly over `RegimeUP`** (PROVED): the nine open family nodes in `RegimeUP` form give
`MCSingle` for every `P` of degree `d ≥ 3`, with `u₀`, the saving and the offset exponent before
`P`. (Unguarded and guarded nodes plug in by `xP_of`, `xP_of_G`.) -/
theorem mcSingle_of_openP (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (γ : ℝ)
    (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (q : ℕ)
    (hMa : MassMCP b d q) (hSt : StabilityMCP b d q)
    (hSch : HSchedMCP b d q) (hSM : HStartMonoMCP b d γ q) (hCa : HCauchyMCP b d γ q)
    (hCn : HCancelMCP b d γ q) (hFi : HFinishMCP b d γ q)
    (h9 : Eq9MCP b d q) (hbd : BlockDelMCP b hb d γ 1 q) :
    ∃ u₀ : ℝ, 0 < u₀ ∧ ∃ c : ℝ, 0 < c ∧ ∃ η : ℝ, 0 < η ∧
      ∀ P : ℤ[X], P.natDegree = d → 0 < P.leadingCoeff → MCSingle b P γ q u₀ c η :=
  mcSingle_of_mcInt b hb d γ q
    (mcIntU_of_claimsPP b hb d hd γ 1 q (samplingMCP_of_parts b hb d hd γ 1 q hMa hSt)
      (highMCMP_of_parts b hb d γ 1 q hSch hSM hMa hCa hCn hFi)
      (lowMCP_of_parts b hb d hd γ hγ 1 q h9 hbd (lawMassMCP_of_mass b hb d q hMa)))

/-- **PROVED**: as `mcSingle_of_openP`, with the `S⁺` variance bound `Eq4MCP` in place of the
mass node (via `massMCP_of_eq4`). -/
theorem mcSingle_of_openEP (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (γ : ℝ)
    (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (q : ℕ)
    (h4 : Eq4MCP b d q) (hSt : StabilityMCP b d q)
    (hSch : HSchedMCP b d q) (hSM : HStartMonoMCP b d γ q) (hCa : HCauchyMCP b d γ q)
    (hCn : HCancelMCP b d γ q) (hFi : HFinishMCP b d γ q)
    (h9 : Eq9MCP b d q) (hbd : BlockDelMCP b hb d γ 1 q) :
    ∃ u₀ : ℝ, 0 < u₀ ∧ ∃ c : ℝ, 0 < c ∧ ∃ η : ℝ, 0 < η ∧
      ∀ P : ℤ[X], P.natDegree = d → 0 < P.leadingCoeff → MCSingle b P γ q u₀ c η :=
  mcSingle_of_openP b hb d hd γ hγ q (massMCP_of_eq4 b hb d q h4) hSt hSch hSM hCa hCn hFi h9 hbd

end H4P.HL.UR.DC.IntMC

#print axioms H4P.HL.UR.DC.IntMC.regimeUP_of_U
#print axioms H4P.HL.UR.DC.IntMC.regimeUP_of_guard
#print axioms H4P.HL.UR.DC.IntMC.regimeUP_and
#print axioms H4P.HL.UR.DC.IntMC.regimeUP_mono
#print axioms H4P.HL.UR.DC.IntMC.regimeUP_pick
#print axioms H4P.HL.UR.DC.IntMC.samplingMCP_of_parts
#print axioms H4P.HL.UR.DC.IntMC.lawMassMCP_of_mass
#print axioms H4P.HL.UR.DC.IntMC.lowMCP_of_parts
#print axioms H4P.HL.UR.DC.IntMC.highMCMP_of_parts
#print axioms H4P.HL.UR.DC.IntMC.massMCP_of_eq4
#print axioms H4P.HL.UR.DC.IntMC.mcIntU_of_claimsPP
#print axioms H4P.HL.UR.DC.IntMC.mcSingle_of_openP
#print axioms H4P.HL.UR.DC.IntMC.mcSingle_of_openEP
#print axioms H4P.HL.UR.DC.IntMC.massMCP_of
#print axioms H4P.HL.UR.DC.IntMC.massMCP_of_G
#print axioms H4P.HL.UR.DC.IntMC.stabilityMCP_of
#print axioms H4P.HL.UR.DC.IntMC.stabilityMCP_of_G
#print axioms H4P.HL.UR.DC.IntMC.lawMassMCP_of
#print axioms H4P.HL.UR.DC.IntMC.lawMassMCP_of_G
#print axioms H4P.HL.UR.DC.IntMC.eq9MCP_of
#print axioms H4P.HL.UR.DC.IntMC.eq9MCP_of_G
#print axioms H4P.HL.UR.DC.IntMC.blockDelMCP_of
#print axioms H4P.HL.UR.DC.IntMC.blockDelMCP_of_G
#print axioms H4P.HL.UR.DC.IntMC.hSchedMCP_of
#print axioms H4P.HL.UR.DC.IntMC.hSchedMCP_of_G
#print axioms H4P.HL.UR.DC.IntMC.hStartMonoMCP_of
#print axioms H4P.HL.UR.DC.IntMC.hStartMonoMCP_of_G
#print axioms H4P.HL.UR.DC.IntMC.hCauchyMCP_of
#print axioms H4P.HL.UR.DC.IntMC.hCauchyMCP_of_G
#print axioms H4P.HL.UR.DC.IntMC.hCancelMCP_of
#print axioms H4P.HL.UR.DC.IntMC.hCancelMCP_of_G
#print axioms H4P.HL.UR.DC.IntMC.hFinishMCP_of
#print axioms H4P.HL.UR.DC.IntMC.hFinishMCP_of_G
#print axioms H4P.HL.UR.DC.IntMC.highMCMP_of
#print axioms H4P.HL.UR.DC.IntMC.highMCMP_of_G
#print axioms H4P.HL.UR.DC.IntMC.samplingMCP_of
#print axioms H4P.HL.UR.DC.IntMC.samplingMCP_of_G
#print axioms H4P.HL.UR.DC.IntMC.lowMCP_of
#print axioms H4P.HL.UR.DC.IntMC.lowMCP_of_G
#print axioms H4P.HL.UR.DC.IntMC.eq4MCP_of_G
