import DigitSums.H4P.HL.UR.CubeBox.IntMCP

/-!
# App. G, pairs (`d ≥ 3`): the corner-family pair model and the skeleton `mcPair_of_claims`

Design: `notes/duet/lean-E-1219/G3-CORNERS.md`, section "Pairs".

The pair skeleton (`H4.IntP`, uniform form `H4.IntPU`) with each label `P(k_i x)` replaced by the
`2^q` labels `P(k_i (x + ρ ι))`, i.e. `2 · 2^q` labels `(i, ι)`; same base context `pc.base`
(bands, `A, Q, B, Δ, M, R_h, G_h, Y, L, V0`, positions), same pair law on `(x, M, k₁, k₂)`.

* `SepOKPPlus`: pair separation with the `S⁺` targets `d − r − j' + rμ + dt`, `j ≤ j' ≤ d − r`;
  `PRegimeUP` = `PRegimeU` with `SepOKPPlus` as input (`k` after `c₀⁺`, cf. G3 §13);
  `pregimeUP_of_U` (every uniform pair node plugs in), `pregimeUP_and/mono/pick`.
* model (`PMC.*`): label contexts `labC k ι`, the pair `S⁺` slots `activePP` (`MC.slotsP` of the
  base, active below `(d − r − j' + rμ + dt)ν`), `phiPP` (`M^r (P_k)_{r+j'}(x + ρ₀)/b^D`), `WPP`,
  `ZPP`, `jwPP`, the family summand `FpF`, `modelPP`, schedules with labels `(i, ι)` (`PMSched`),
  `lawWPP`, `FlowF`, `tmeanPP`, `termPP`, `lawMassPP`, `pass9PP` (corners `(path, (i, ι))`,
  distinguished `(0, (label 1, lab0))`), `failMassPP`.
* closed claims (savings and `η` before `P`): `SepPPlusExists`, `SamplingMCPP`, `HighMCPP`,
  `LowMCPP`.
* PROVED: `mcPairCoreU_of_claims` (the `pairCoreU_of_claims` proof) and `mcPair_of_claims`.
-/

open Finset Polynomial
open scoped Classical
set_option linter.unusedVariables false

namespace H4P.HL.UR.DC.IntMCP

open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.MultiCorner H4P.HL.UR.DC.IntMC
open H4 H4.Int H4.IntP H4.IntPU

noncomputable section

/-! ## Separation with the `S⁺` targets, and the regime with it as input -/

/-- pair separation (`SepOKP`) with the second target `d − r − j' + rμ + ds` for every
`j ≤ j'`, `r + j' ≤ d` (`j' = j` is `SepOKP`). -/
def SepOKPPlus (d m : ℕ) (E : Finset ℕ) (a0 c0 : ℝ) (l' : ℕ) (s : ℝ) : Prop :=
  ∀ k, l' ≤ k → ∀ r j j' : ℕ, 2 ≤ r → j ≤ j' → r + j' ≤ d → ∀ l : ℤ, 0 ≤ l → l ≤ lmaxP d →
    ∀ σ ∈ H4.nfold (digitSet m E k) r,
      c0 ≤ |2 * lam d * l - r * a0 - 0.9 * j - lam d * σ / (m : ℝ) ^ k| ∧
      c0 ≤ |2 * lam d * l - r * a0 - 0.9 * j - lam d * σ / (m : ℝ) ^ k
              - ((d : ℝ) - r - j' + r * mu d + d * s)|

theorem sepOKP_of_plus {d m : ℕ} {E : Finset ℕ} {a0 c0 : ℝ} {l' : ℕ} {s : ℝ}
    (h : SepOKPPlus d m E a0 c0 l' s) : SepOKP d m E a0 c0 l' s := by
  intro k hk r j hr hrj l hl0 hl σ hσ
  exact h k hk r j j hr le_rfl hrj l hl0 hl σ hσ

/-- existence of a separated offset function for `SepOKPPlus` (the `claimP_separation_exists`
statement with `j'`): a closed `Prop`, port of `claimP_separation_exists_holds`. -/
def SepPPlusExists (d : ℕ) : Prop :=
  ∀ (m : ℕ) (E : Finset ℕ), HaightOK d m E →
    ∃ a0 : ℝ → ℝ, ∃ c0 : ℝ, 0 < c0 ∧ ∃ l' : ℕ, ∀ s : ℝ, 0 ≤ s → s ≤ 2 →
      lam d ≤ a0 s ∧ a0 s ≤ 2 * lam d ∧ SepOKPPlus d m E (a0 s) c0 l' s

/-- the pair order of choices with `SepOKPPlus` as input. -/
def PRegimeUP (d : ℕ) (Φ : PPrm → Prop) : Prop :=
  ∀ m E, HaightOK d m E → ∀ (a0 : ℝ → ℝ) (c0 : ℝ) (l' : ℕ),
    (∀ s : ℝ, 0 ≤ s → s ≤ 2 → lam d ≤ a0 s ∧ a0 s ≤ 2 * lam d ∧
      SepOKPPlus d m E (a0 s) c0 l' s) → 0 < c0 →
    ∃ k0 : ℕ, ∀ k, k0 ≤ k → l' ≤ k → ∃ η0 : ℝ, 0 < η0 ∧ ∀ η1 : ℝ, 0 < η1 → η1 < η0 →
      ∃ χ0 : ℝ, 0 < χ0 ∧ ∀ χ : ℝ, 0 < χ → χ < χ0 → Φ ⟨m, E, a0, k, 0, η1, χ⟩

theorem pregimeUP_of_U {d : ℕ} {Φ : PPrm → Prop} (h : PRegimeU d Φ) : PRegimeUP d Φ :=
  fun m E hE a0 c0 l' ha hc0 => h m E hE a0 c0 l'
    (fun s h0 h2 => ⟨(ha s h0 h2).1, (ha s h0 h2).2.1, sepOKP_of_plus (ha s h0 h2).2.2⟩) hc0

theorem pregimeUP_and {d : ℕ} {Φ Ψ : PPrm → Prop} (h1 : PRegimeUP d Φ) (h2 : PRegimeUP d Ψ) :
    PRegimeUP d (fun pp => Φ pp ∧ Ψ pp) := by
  intro m E hE a0 c0 l' ha hc0
  obtain ⟨k1, hk1⟩ := h1 m E hE a0 c0 l' ha hc0
  obtain ⟨k2, hk2⟩ := h2 m E hE a0 c0 l' ha hc0
  refine ⟨max k1 k2, fun k hk hl => ?_⟩
  obtain ⟨e1, he1, H1⟩ := hk1 k (le_of_max_le_left hk) hl
  obtain ⟨e2, he2, H2⟩ := hk2 k (le_of_max_le_right hk) hl
  refine ⟨min e1 e2, lt_min he1 he2, fun η1 hη hη' => ?_⟩
  obtain ⟨x1, hx1, G1⟩ := H1 η1 hη (lt_of_lt_of_le hη' (min_le_left _ _))
  obtain ⟨x2, hx2, G2⟩ := H2 η1 hη (lt_of_lt_of_le hη' (min_le_right _ _))
  exact ⟨min x1 x2, lt_min hx1 hx2, fun χ hχ hχ' =>
    ⟨G1 χ hχ (lt_of_lt_of_le hχ' (min_le_left _ _)),
      G2 χ hχ (lt_of_lt_of_le hχ' (min_le_right _ _))⟩⟩

theorem pregimeUP_mono {d : ℕ} {Φ Ψ : PPrm → Prop} (h : PRegimeUP d Φ)
    (hm : ∀ pp, Φ pp → Ψ pp) : PRegimeUP d Ψ := by
  intro m E hE a0 c0 l' ha hc0
  obtain ⟨k0, hk⟩ := h m E hE a0 c0 l' ha hc0
  refine ⟨k0, fun k hk1 hk2 => ?_⟩
  obtain ⟨η0, hη0, H⟩ := hk k hk1 hk2
  refine ⟨η0, hη0, fun η1 h1 h2 => ?_⟩
  obtain ⟨χ0, hχ0, G⟩ := H η1 h1 h2
  exact ⟨χ0, hχ0, fun χ h3 h4 => hm _ (G χ h3 h4)⟩

theorem pregimeUP_pick {d : ℕ} {Φ : PPrm → Prop} (h : PRegimeUP d Φ) (m : ℕ) (E : Finset ℕ)
    (hE : HaightOK d m E) (a0 : ℝ → ℝ) (c0 : ℝ) (l' : ℕ)
    (ha : ∀ s : ℝ, 0 ≤ s → s ≤ 2 → lam d ≤ a0 s ∧ a0 s ≤ 2 * lam d ∧
      SepOKPPlus d m E (a0 s) c0 l' s) (hc0 : 0 < c0) :
    ∃ pp : PPrm, Φ pp ∧ pp.m = m ∧ pp.E = E ∧ pp.a0 = a0 ∧ 1 ≤ pp.k := by
  obtain ⟨k0, hk⟩ := h m E hE a0 c0 l' ha hc0
  obtain ⟨η0, hη0, H⟩ := hk (max k0 (max l' 1)) (le_max_left _ _)
    (le_trans (le_max_left _ _) (le_max_right _ _))
  obtain ⟨χ0, hχ0, G⟩ := H (η0 / 2) (half_pos hη0) (by linarith)
  exact ⟨_, G (χ0 / 2) (half_pos hχ0) (by linarith), rfl, rfl, rfl,
    le_trans (le_max_right _ _) (le_max_right _ _)⟩

/-! ## The model -/

/-- admissible offsets at scale `ν`: injective, `|ρ| ≤ X^η`. -/
def FamOKP (b ν : ℕ) (η : ℝ) {q : ℕ} (ρ : (Fin q → Bool) → ℤ) : Prop :=
  Function.Injective ρ ∧ ∀ ω, ((|ρ ω| : ℤ) : ℝ) ≤ ((b : ℝ) ^ ν) ^ η

lemma famOKP_mono {b ν : ℕ} (hb : 1 ≤ b) {η η' : ℝ} (h : η' ≤ η) {q : ℕ}
    {ρ : (Fin q → Bool) → ℤ} (hf : FamOKP b ν η' ρ) : FamOKP b ν η ρ := by
  have hX : (1 : ℝ) ≤ (b : ℝ) ^ ν := one_le_pow₀ (by exact_mod_cast hb)
  exact ⟨hf.1, fun ω => (hf.2 ω).trans (Real.rpow_le_rpow_of_exponent_le hX h)⟩

/-- pair schedule whose steps carry a label `(i, ι)`: dilate `k_i` and corner `ι`. -/
structure PMSched (H N q : ℕ) extends Sched H N where
  lab : Fin N → Bool × (Fin q → Bool)

namespace PMC

variable (pc : PCtx) {q : ℕ} (ρ : (Fin q → Bool) → ℤ)

/-- the INT context of the label `(k, ι)`: polynomial `P(k(x + ρ ι))`, same bands. -/
def labC (k : ℕ) (ι : Fin q → Bool) : Ctx :=
  ⟨pc.b, (Pk pc.P k).comp (Polynomial.X + Polynomial.C (ρ ι)), pc.pr, pc.ν, pc.bd⟩

/-- pair `S⁺` slots `(r, j, j', D)`, active: `0 < D < (d − r − j' + rμ + dt)ν`. -/
def activePP : Finset (ℕ × ℕ × ℕ × ℤ) :=
  (MC.slotsP pc.base).filter fun τ =>
    0 < τ.2.2.2 ∧
      (τ.2.2.2 : ℝ) < ((pc.d : ℝ) - τ.1 - τ.2.2.1 + τ.1 * mu pc.d + pc.d * pc.t) * pc.ν

/-- `φ⁺ = M^r (P_k)_{r+j'}(x + ρ₀)/b^D` (the label-`(k, lab0)` INT slot function at `(r, j', D)`). -/
def phiPP (k : ℕ) (τ : ℕ × ℕ × ℕ × ℤ) (x : ℤ) (M : ℕ) : ℝ :=
  (labC pc ρ k (lab0 q)).phi (τ.1, τ.2.2.1, τ.2.2.2) x M

/-- pair `S⁺` weight: tents at both dilates, widths `w σ_{r j'}`. -/
def WPP (w : ℝ) (x : ℤ) (M k1 k2 : ℕ) : ℝ :=
  ∏ τ ∈ activePP pc, (H4.ptent (w * MC.sigP pc.base τ) (phiPP pc ρ k1 τ x M) *
    H4.ptent (w * MC.sigP pc.base τ) (phiPP pc ρ k2 τ x M))

def WextPP (w : ℝ) (x : ℤ) (M k1 k2 : ℕ) : ℝ :=
  if 0 ≤ x ∧ x < (pc.xN : ℤ) then WPP pc ρ w x M k1 k2 else 0

/-- zero modes for one dilate, grouped by `(r, j')`. -/
def zeroModePP (n : activePP pc → ℤ) : Prop :=
  ∀ r j' : ℕ, (∑ τ : activePP pc, if τ.1.1 = r ∧ τ.1.2.2.1 = j' then
      (n τ : ℝ) * (pc.b : ℝ) ^ (-τ.1.2.2.2) else 0) = 0

def ZPP (w : ℝ) : ℝ :=
  ∑' n : (activePP pc → ℤ) × (activePP pc → ℤ),
    if zeroModePP pc n.1 ∧ zeroModePP pc n.2 then
      (∏ τ : activePP pc, H4.ptentCoeff (w * MC.sigP pc.base τ.1) (n.1 τ)) *
        ∏ τ : activePP pc, H4.ptentCoeff (w * MC.sigP pc.base τ.1) (n.2 τ)
    else 0

/-- joint law of `(x, M, k₁, k₂)` with the `S⁺` weight. -/
def jwPP (x : ℤ) (M k1 k2 : ℕ) : ℝ :=
  WextPP pc ρ 1 x M k1 k2 / ZPP pc 1 / ((pc.xN : ℝ) * pc.base.Mset.card * (pc.K : ℝ) ^ 2)

/-- the pair family summand on `ℤ`. -/
def FpF (γ : ℝ) (ε : (Fin q → Bool) → ℕ) (Rp : ℝ[X]) (k1 k2 : ℕ) (n : ℤ) : ℂ :=
  e (Rp.eval (n : ℝ)) * ∏ ι : Fin q → Bool, conjPow (ε ι)
    (e (γ * (sb pc.b (pc.P.eval ((k1 : ℤ) * (n + ρ ι))) : ℝ)
      - γ * (sb pc.b (pc.P.eval ((k2 : ℤ) * (n + ρ ι))) : ℝ)))

/-- low part: digits below `2A` of every label, twist once. -/
def FlowF (γ : ℝ) (ε : (Fin q → Bool) → ℕ) (Rp : ℝ[X]) (k1 k2 : ℕ) (n : ℤ) : ℂ :=
  e (Rp.eval (n : ℝ)) * ∏ ι : Fin q → Bool, conjPow (ε ι)
    (e (γ * (sb pc.b (pc.P.eval ((k1 : ℤ) * (n + ρ ι)) % (pc.b : ℤ) ^ (2 * pc.base.A)) : ℝ)
      - γ * (sb pc.b (pc.P.eval ((k2 : ℤ) * (n + ρ ι)) % (pc.b : ℤ) ^ (2 * pc.base.A)) : ℝ)))

/-- the pair family model. -/
def modelPP (γ : ℝ) (ε : (Fin q → Bool) → ℕ) (Rf : ℕ → ℕ → ℝ[X]) (a a' : ℕ → ℕ → ℕ) : ℝ :=
  ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN, ∑ M ∈ pc.base.Mset,
    jwPP pc ρ x M k1 k2 *
      (if (a k1 k2 : ℝ) + pc.Xr ^ (0.95 : ℝ) ≤ x ∧ (x : ℝ) + pc.Xr ^ (0.95 : ℝ) ≤ a' k1 k2
        then 1 else 0) *
      ‖((∏ h : Fin pc.H, (pc.base.R h : ℂ)) * pc.base.Y)⁻¹ *
        ∑ u ∈ pc.base.ubox, ∑ y ∈ Finset.range pc.base.Y,
          FpF pc ρ γ ε (Rf k1 k2) k1 k2 (pc.base.pos x M u y)‖

/-- validity: INT's `SchedOK` (labels free). -/
def SchedOKPP {N : ℕ} (s : PMSched pc.H N q) : Prop := pc.base.SchedOK s.toSched

/-- sample weight: pair law, `u` uniform, two draws (8) per step for the step's label `(i, ι)`. -/
def lawWPP {N : ℕ} (s : PMSched pc.H N q) (x : ℤ) (M k1 k2 : ℕ) (u : Fin pc.H → ℕ)
    (t t' : Fin N → ℕ) : ℝ :=
  jwPP pc ρ x M k1 k2 * (∏ h : Fin pc.H, ((pc.base.R h : ℝ))⁻¹) *
    ∏ i, ((labC pc ρ (kOf k1 k2 (s.lab i).1) (s.lab i).2).dlaw (s.band i) M (s.hi i)
            (pc.base.cornerPos s.toSched x M u t t' i) (t i) *
          (labC pc ρ (kOf k1 k2 (s.lab i).1) (s.lab i).2).dlaw (s.band i) M (s.hi i)
            (pc.base.cornerPos s.toSched x M u t t' i) (t' i))

def tboxPP {N : ℕ} (s : PMSched pc.H N q) : Finset (Fin N → ℕ) :=
  Fintype.piFinset fun i => Finset.range (pc.base.G (s.band i))

def tmeanPP {N : ℕ} (s : PMSched pc.H N q) (γ : ℝ) (ε : (Fin q → Bool) → ℕ) (Rp : ℝ[X])
    (x : ℤ) (M k1 k2 : ℕ) (u : Fin pc.H → ℕ) (t t' : Fin N → ℕ) : ℝ :=
  ‖((pc.base.Y : ℂ))⁻¹ * ∑ y ∈ Finset.range pc.base.Y,
      ∏ ω : Fin N → Bool, H4.cpow ω
        (FlowF pc ρ γ ε Rp k1 k2 (pc.base.zc s.toSched x M u t t' ω + (pc.base.Q : ℤ) * y))‖

def termPP {N : ℕ} (s : PMSched pc.H N q) (γ : ℝ) (ε : (Fin q → Bool) → ℕ)
    (Rf : ℕ → ℕ → ℝ[X]) : ℝ :=
  ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ pc.xret, ∑ M ∈ pc.base.Mset, ∑ u ∈ pc.base.ubox,
    ∑ t ∈ tboxPP pc s, ∑ t' ∈ tboxPP pc s,
      lawWPP pc ρ s x M k1 k2 u t t' * tmeanPP pc ρ s γ ε (Rf k1 k2) x M k1 k2 u t t'

def lawMassPP {N : ℕ} (s : PMSched pc.H N q) : ℝ :=
  ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ pc.xret, ∑ M ∈ pc.base.Mset, ∑ u ∈ pc.base.ubox,
    ∑ t ∈ tboxPP pc s, ∑ t' ∈ tboxPP pc s, lawWPP pc ρ s x M k1 k2 u t t'

/-- tests (9) over the corners `(path ω, label (i, ι))`; the distinguished corner is
`(0, (label 1, lab0))`; the mixed test is excluded only there with `l/U + n/V = 0`. -/
def pass9PP {N : ℕ} (s : PMSched pc.H N q) (ℓ : ℝ) (x : ℤ) (M k1 k2 : ℕ) (u : Fin pc.H → ℕ)
    (t t' : Fin N → ℕ) : Prop :=
  let a : (Fin N → Bool) → Bool → (Fin q → Bool) → ℝ := fun ω i ι =>
    (((derivative (labC pc ρ (kOf k1 k2 i) ι).P).eval
      (pc.base.zc s.toSched x M u t t' ω) : ℤ) : ℝ)
  let a00 : ℝ := a (fun _ => false) false (lab0 q)
  let U : ℝ := (pc.b : ℝ) ^ pc.base.B
  let V0 : ℝ := (pc.b : ℝ) ^ pc.base.v0 ℓ
  let Lc : ℤ := (pc.L ℓ : ℤ) ^ 100
  let Yq : ℝ := (pc.base.Y : ℝ) ^ (-(1 / 4 : ℝ))
  ∀ l n : ℤ, 1 ≤ |l| → |l| ≤ Lc → 1 ≤ |n| → |n| ≤ Lc →
    ∀ v ∈ pc.base.endpts ℓ, ∀ ω : Fin N → Bool, ∀ i : Bool, ∀ ι : Fin q → Bool,
      Yq ≤ H4.dist1 (n * a ω i ι / (pc.b : ℝ) ^ v) ∧
      Yq ≤ H4.dist1 (l * V0 * a00 / U) ∧
      (((ω = fun _ => false) ∧ i = false ∧ ι = lab0 q) ∧ (l : ℝ) / U + n / (pc.b : ℝ) ^ v = 0 ∨
        Yq ≤ H4.dist1 (l * a00 / U + n * a ω i ι / (pc.b : ℝ) ^ v))

def failMassPP {N : ℕ} (s : PMSched pc.H N q) (ℓ : ℝ) : ℝ :=
  ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ pc.xret, ∑ M ∈ pc.base.Mset, ∑ u ∈ pc.base.ubox,
    ∑ t ∈ tboxPP pc s, ∑ t' ∈ tboxPP pc s,
      if pass9PP pc ρ s ℓ x M k1 k2 u t t' then 0 else lawWPP pc ρ s x M k1 k2 u t t'

end PMC

/-! ## The INT-level claims for the pair corner family (closed `Prop`s, savings before `P`) -/

/-- sampling (INT §6 ¶2, pair average) for the family. OPEN. -/
def SamplingMCPP (b d : ℕ) (γ : ℝ) (D q : ℕ) (u : ℝ) : Prop :=
  PRegimeUP d (fun pp => ∃ c : ℝ, 0 < c ∧ ∃ η : ℝ, 0 < η ∧ ForPPU b d u pp (fun P pcs =>
    ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b u ν K →
      ∀ a a' : ℕ → ℕ → ℕ, (∀ k1 k2, b ^ ν ≤ a k1 k2 ∧ a' k1 k2 ≤ 2 * b ^ (ν + 1)) →
      ∀ Rf : ℕ → ℕ → ℝ[X], (∀ k1 k2, (Rf k1 k2).natDegree ≤ D) →
      ∀ ρ : (Fin q → Bool) → ℤ, FamOKP b ν η ρ → ∀ ε : (Fin q → Bool) → ℕ,
        ∑ k1 ∈ Ico K (2 * K), ∑ k2 ∈ Ico K (2 * K),
          ‖∑ x ∈ Ico (a k1 k2) (a' k1 k2), famP2 b P γ k1 k2 ρ ε (Rf k1 k2) x‖
        ≤ (K : ℝ) ^ 2 * (4 * b * (b : ℝ) ^ ν * PMC.modelPP (pcs ν K) ρ γ ε Rf a a'
            + C * ((b : ℝ) ^ ν) ^ (1 - c))))

/-- high bands deleted (INT §6, schedule over path × (dilate, corner)). OPEN. -/
def HighMCPP (b d : ℕ) (γ : ℝ) (D q : ℕ) (u : ℝ) : Prop :=
  PRegimeUP d (fun pp => ∃ p : ℕ, 1 ≤ p ∧ ∃ Nmax : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ η : ℝ, 0 < η ∧
    ForPPU b d u pp (fun P pcs => ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b u ν K →
      ∀ a a' : ℕ → ℕ → ℕ, (∀ k1 k2, b ^ ν ≤ a k1 k2 ∧ a' k1 k2 ≤ 2 * b ^ (ν + 1)) →
      ∀ Rf : ℕ → ℕ → ℝ[X], (∀ k1 k2, (Rf k1 k2).natDegree ≤ D) →
      ∀ ρ : (Fin q → Bool) → ℤ, FamOKP b ν η ρ → ∀ ε : (Fin q → Bool) → ℕ,
        ∃ N ≤ Nmax, ∃ s : PMSched (pcs ν K).H N q, PMC.SchedOKPP (pcs ν K) s ∧
          (PMC.modelPP (pcs ν K) ρ γ ε Rf a a') ^ p
            ≤ C * PMC.termPP (pcs ν K) ρ s γ ε Rf + C * ((b : ℝ) ^ ν) ^ (-c)))

/-- the terminal quantity is power-small (INT §7–§8 for the pair family). OPEN. -/
def LowMCPP (b d : ℕ) (γ : ℝ) (D q : ℕ) (u : ℝ) : Prop :=
  PRegimeUP d (fun pp => ∀ Nmax : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ η : ℝ, 0 < η ∧
    ForPPU b d u pp (fun P pcs => ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b u ν K →
      ∀ Rf : ℕ → ℕ → ℝ[X], (∀ k1 k2, (Rf k1 k2).natDegree ≤ D) →
      ∀ ρ : (Fin q → Bool) → ℤ, FamOKP b ν η ρ → ∀ ε : (Fin q → Bool) → ℕ,
      ∀ N ≤ Nmax, ∀ s : PMSched (pcs ν K).H N q, PMC.SchedOKPP (pcs ν K) s →
        PMC.termPP (pcs ν K) ρ s γ ε Rf ≤ C * ((b : ℝ) ^ ν) ^ (-c)))

/-! ## The assembly -/

/-- **PROVED**: the all-pair corner-family bound at radix scales from the separation node and
the three family claims (the `pairCoreU_of_claims` proof, with `η = min` of the three). -/
theorem mcPairCoreU_of_claims (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (γ : ℝ) (u : ℝ)
    (hu : 0 < u) (D q : ℕ) (hsep : SepPPlusExists d) (hS : SamplingMCPP b d γ D q u)
    (hH : HighMCPP b d γ D q u) (hL : LowMCPP b d γ D q u) : MCPairCoreU b d γ D q u := by
  obtain ⟨m, E, hE⟩ := claim_haight_exists d (by omega)
  obtain ⟨a0, c0, hc0, l', hs⟩ := hsep m E hE
  obtain ⟨pp, ⟨⟨c1, hc1, ηS, hηS, FS⟩, ⟨p, hp, Nmax, c2, hc2, ηH, hηH, FH⟩, FL⟩, hm, hEE, ha0,
      hk⟩ := pregimeUP_pick (pregimeUP_and hS (pregimeUP_and hH hL)) m E hE a0 c0 l' hs hc0
  obtain ⟨c3, hc3, ηL, hηL, FL'⟩ := FL Nmax
  have hc' : 0 < min c2 c3 := lt_min hc2 hc3
  set η := min ηS (min ηH ηL) with hηdef
  have hη : 0 < η := lt_min hηS (lt_min hηH hηL)
  refine ⟨min c1 (min c2 c3 / p), lt_min hc1 (div_pos hc' (by exact_mod_cast hp)), η, hη, ?_⟩
  intro P hPd hlead
  obtain ⟨CP, hCP⟩ := claimP_CP_exists_holds b hb P
  have hd' : 3 ≤ P.natDegree := hPd ▸ hd
  have hE' : HaightOK P.natDegree (pwithCP pp CP).m (pwithCP pp CP).E := by
    show HaightOK P.natDegree pp.m pp.E
    rw [hm, hEE, hPd]; exact hE
  have ha' : ∀ s : ℝ, 0 ≤ s → s ≤ 2 → lam P.natDegree ≤ (pwithCP pp CP).a0 s ∧
      (pwithCP pp CP).a0 s ≤ 2 * lam P.natDegree := by
    intro s h0 h2
    show lam P.natDegree ≤ pp.a0 s ∧ pp.a0 s ≤ 2 * lam P.natDegree
    rw [ha0, hPd]; exact ⟨(hs s h0 h2).1, (hs s h0 h2).2.1⟩
  obtain ⟨ν1, bands, hbands⟩ :=
    claimP_bands_exist_holds claimP_separation_exists_holds b hb P hd' u hu (pwithCP pp CP)
      hE' ha' hk
  obtain ⟨C1, hC1, ν01, hS'⟩ := FS P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨C2, hC2, ν02, hH'⟩ := FH P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨C3, hC3, ν03, hL'⟩ := FL' P hPd hlead CP hCP ν1 bands hbands
  set K1 : ℝ := (b : ℝ) ^ p * (C2 * C3 + C2) with hK1
  have hK10 : 0 ≤ K1 := by positivity
  refine ⟨4 * K1 ^ ((p : ℝ)⁻¹) + C1, max ν01 (max ν02 ν03), ?_⟩
  intro ν hν K hK a a' haa Rf hRf ρ hρ hρb ε
  have hν1 : ν01 ≤ ν := le_trans (le_max_left _ _) hν
  have hν2 : ν02 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν
  have hν3 : ν03 ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hν
  have hX : (1 : ℝ) ≤ (b : ℝ) ^ ν := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ b))
  have hF : FamOKP b ν η ρ := ⟨hρ, hρb⟩
  have hFS : FamOKP b ν ηS ρ := famOKP_mono (by omega) (min_le_left _ _) hF
  have hFH : FamOKP b ν ηH ρ :=
    famOKP_mono (by omega) ((min_le_right _ _).trans (min_le_left _ _)) hF
  have hFL : FamOKP b ν ηL ρ :=
    famOKP_mono (by omega) ((min_le_right _ _).trans (min_le_right _ _)) hF
  have h1 := hS' ν hν1 K hK a a' haa Rf hRf ρ hFS ε
  obtain ⟨N, hN, s, hs, h2⟩ := hH' ν hν2 K hK a a' haa Rf hRf ρ hFH ε
  have h3 := hL' ν hν3 K hK Rf hRf ρ hFL ε N hN s hs
  set pc : PCtx := ⟨b, P, (pwithCP pp CP).at b ν K, ν, K, bands ν K⟩ with hpc
  set Mo : ℝ := (b : ℝ) * PMC.modelPP pc ρ γ ε Rf a a' with hMo
  have h2' : (PMC.modelPP pc ρ γ ε Rf a a') ^ p
      ≤ (C2 * C3 + C2) * ((b : ℝ) ^ ν) ^ (-(min c2 c3)) := by
    have e3 : ((b : ℝ) ^ ν) ^ (-c3) ≤ ((b : ℝ) ^ ν) ^ (-(min c2 c3)) :=
      Real.rpow_le_rpow_of_exponent_le hX (by have := min_le_right c2 c3; linarith)
    have e2 : ((b : ℝ) ^ ν) ^ (-c2) ≤ ((b : ℝ) ^ ν) ^ (-(min c2 c3)) :=
      Real.rpow_le_rpow_of_exponent_le hX (by have := min_le_left c2 c3; linarith)
    have := mul_le_mul_of_nonneg_left h3 hC2
    have := mul_le_mul_of_nonneg_left e3 (mul_nonneg hC2 hC3)
    have := mul_le_mul_of_nonneg_left e2 hC2
    nlinarith
  have h2'' : Mo ^ p ≤ K1 * ((b : ℝ) ^ ν) ^ (-(min c2 c3)) := by
    rw [hMo, mul_pow, hK1, mul_assoc]
    exact mul_le_mul_of_nonneg_left h2' (by positivity)
  have hfb := final_bound ((b : ℝ) ^ ν) Mo (4 * (b : ℝ) ^ ν * Mo + C1 * ((b : ℝ) ^ ν) ^ (1 - c1))
    C1 c1 K1 (min c2 c3) p hX hp hC1 hK10 le_rfl h2''
  have hK2 : (0 : ℝ) ≤ (K : ℝ) ^ 2 := by positivity
  have hrw : 4 * (b : ℝ) * (b : ℝ) ^ ν * PMC.modelPP pc ρ γ ε Rf a a'
      = 4 * (b : ℝ) ^ ν * Mo := by rw [hMo]; ring
  rw [hrw] at h1
  calc _ ≤ _ := h1
    _ ≤ (K : ℝ) ^ 2 * ((4 * K1 ^ ((p : ℝ)⁻¹) + C1) *
          ((b : ℝ) ^ ν) ^ (1 - min c1 (min c2 c3 / p))) := mul_le_mul_of_nonneg_left hfb hK2
    _ = _ := by ring

/-- **The pair skeleton** (`d ≥ 3`): the separation node and the three family claims (no twist
needed) give `MCPair` for every `P` of degree `d`, with the saving and the offset exponent chosen
before `P` (for each `u > 0`), as `PureDigitCubeRestMC` asks. -/
theorem mcPair_of_claims (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (γ : ℝ) (q : ℕ) (u : ℝ)
    (hu : 0 < u) (hsep : SepPPlusExists d) (hS : SamplingMCPP b d γ 0 q u)
    (hH : HighMCPP b d γ 0 q u) (hL : LowMCPP b d γ 0 q u) :
    ∃ c : ℝ, 0 < c ∧ ∃ η : ℝ, 0 < η ∧
      ∀ P : ℤ[X], P.natDegree = d → 0 < P.leadingCoeff → MCPair b P γ q u c η :=
  mcPair_of_core b hb d γ q u hu (mcPairCoreU_of_claims b hb d hd γ u hu 0 q hsep hS hH hL)

end

end H4P.HL.UR.DC.IntMCP

#print axioms H4P.HL.UR.DC.IntMCP.sepOKP_of_plus
#print axioms H4P.HL.UR.DC.IntMCP.pregimeUP_of_U
#print axioms H4P.HL.UR.DC.IntMCP.pregimeUP_and
#print axioms H4P.HL.UR.DC.IntMCP.pregimeUP_mono
#print axioms H4P.HL.UR.DC.IntMCP.pregimeUP_pick
#print axioms H4P.HL.UR.DC.IntMCP.famOKP_mono
#print axioms H4P.HL.UR.DC.IntMCP.mcPairCoreU_of_claims
#print axioms H4P.HL.UR.DC.IntMCP.mcPair_of_claims
