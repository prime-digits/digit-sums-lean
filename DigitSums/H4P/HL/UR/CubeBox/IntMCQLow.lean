import DigitSums.H4P.HL.UR.CubeBox.IntMCQ
import DigitSums.H4.IntQUniformA

/-!
# App. G, degree 2: `LowMCQ` split (law mass PROVED; §7, §8 and the new terminal open)

Written check: `notes/duet/lean-E-1219/G3-CORNERS.md` §15.3–15.4.

* `MCQ.lawWQ_nonneg`, `MCQ.lawMassQ_le` (port of `MC.lawMassP_le`), and
  **`lawMassMCQ_holds`** (PROVED, no input: at d = 2 the law of `(x, M)` is the IntQ law `C2.jw`,
  whose mass is `H4.IntQU.massQU_holds`; no `S⁺`, no offset condition).
* `Eq9MCQ` (OPEN): failing samples of the d = 2 tests `MCQ.pass9Q` (identity line excluded at
  path `0` for every label).
* the d = 2 terminal (G3-CORNERS §15.4): at d = 2 the `U`-blocks of the path-0 labels cannot be
  separated by `y`-differencing (their slopes differ by the constant `κ_ι = 2a₂mσ_ι`), so they are
  all retained and the terminal cube is the cube of the label product
  `v ↦ Π_ι conj^{ε_ι} f(v + ⌊σ_ι φ⌋)`, `φ = L · frac(P'(m z_0 + ρ_0)/(QU))`:
  `cfgCube` (one sample), `MCQ.phiQ` (the sample's `φ`), `cfgCarry` (`φ` averaged over a grid).
* `BlockDelMCQ` (OPEN, §8 per passing sample, with the `cfgCube` terminal), `TermAvgQ` (OPEN, the
  law-average of the terminal is `≤ C L^{-c}`; from `TerminalCfgQ` + equidistribution of `φ`),
  `TerminalCfgQ` (OPEN, the configuration carry-automaton estimate; falsify-first in
  `scripts/mcq_cfg_test.py`; uses non-degeneracy). Both terminal nodes carry the hypothesis
  `GammaOK b γ` (`(b - 1)γ ∉ ℤ`, as for `d ≥ 3`; Duet D, 20 Dec): the unguarded form
  `TerminalCfgQ_unguarded` is false at `γ = 0` (`IntMCQD_Counter`).
* **`lowMCQ_of_parts : GammaOK → Eq9MCQ → BlockDelMCQ → TermAvgQ → LawMassMCQ → LowMCQ`** (PROVED; the
  `lowMC_of_parts` proof with the per-sample terminal bound replaced by an average one:
  `t ≤ δ + t^p δ^{1-p}` for `0 ≤ t ≤ 1`), and `mcSingleQ_of_low`.
-/

open Finset Polynomial

namespace H4P.HL.UR.DC.IntMCQ

open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.MultiCorner H4P.HL.UR.DC.IntMC
open H4.Int (Prm Ctx Sched lam HaightOK CPOK)
open H4.IntU (withCP ForPU)
open H4.IntQ
open H4.IntQU (RegimeQU regimeQU_and regimeQU_mono LGrowthQU lGrowthQU_holds MassQU massQU_holds)
open scoped Classical

namespace MCQ

variable (ct : Ctx) {q : ℕ} (m : ℕ) (ρ : (Fin q → Bool) → ℤ)

theorem lawWQ_nonneg {N : ℕ} (ms : MSched ct.H N q) (x : ℤ) (M : ℕ) (u : Fin ct.H → ℕ)
    (t t' : Fin N → ℕ) : 0 ≤ lawWQ ct m ρ ms x M u t t' := by
  unfold lawWQ
  refine mul_nonneg (mul_nonneg (C2.jw_nonneg ct x M) ?_) ?_
  · exact Finset.prod_nonneg fun _ _ => by positivity
  · exact Finset.prod_nonneg fun i _ =>
      mul_nonneg (Ctx.dlaw_nonneg _ _ _ _ _ _) (Ctx.dlaw_nonneg _ _ _ _ _ _)

/-- **PROVED** (port of `MC.lawMassP_le`): the d = 2 family sampling law on `x ∈ [X, 2X)` has
mass at most the `(x, M)`-mass of `C2.jw`. -/
theorem lawMassQ_le {N : ℕ} (ms : MSched ct.H N q) (hs : ct.SchedOK ms.s) :
    lawMassQ ct m ρ ms ≤ ∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ C2.Mset ct, C2.jw ct x M := by
  have hjw : ∀ x M, 0 ≤ C2.jw ct x M := C2.jw_nonneg ct
  have hdraw : ∀ (x : ℤ) (M : ℕ) (u : Fin ct.H → ℕ),
      ∑ t ∈ ct.tbox ms.s, ∑ t' ∈ ct.tbox ms.s, ∏ i,
        ((MC.labCtx ct m ρ (ms.lab i)).dlaw (ms.s.band i) M (ms.s.hi i)
            (ct.cornerPos ms.s x M u t t' i) (t i) *
          (MC.labCtx ct m ρ (ms.lab i)).dlaw (ms.s.band i) M (ms.s.hi i)
            (ct.cornerPos ms.s x M u t t' i) (t' i)) ≤ 1 := by
    intro x M u
    have hdw0 : ∀ (ι : Fin q → Bool) (hb : Fin ct.H) (M p : ℕ) (c : ℤ) (t : ℕ),
        0 ≤ (MC.labCtx ct m ρ ι).dwt hb M p c t := fun ι hb M p c t =>
      Finset.prod_nonneg fun _ _ => le_max_left _ _
    have hdl1 : ∀ (ι : Fin q → Bool) (hb : Fin ct.H) (M p : ℕ) (c : ℤ),
        ∑ t ∈ Finset.range (ct.G hb), (MC.labCtx ct m ρ ι).dlaw hb M p c t ≤ 1 := by
      intro ι hb M p c
      unfold Ctx.dlaw
      rw [← Finset.sum_div]
      exact div_le_one_of_le₀ le_rfl (Finset.sum_nonneg fun _ _ => hdw0 _ _ _ _ _ _)
    refine H4.Int.claim_law_mass_abs (fun i => Finset.range (ct.G (ms.s.band i)))
      (fun i => (ms.s.band i : ℕ))
      (fun i t t' => (MC.labCtx ct m ρ (ms.lab i)).dlaw (ms.s.band i) M (ms.s.hi i)
          (ct.cornerPos ms.s x M u t t' i) (t i) *
        (MC.labCtx ct m ρ (ms.lab i)).dlaw (ms.s.band i) M (ms.s.hi i)
          (ct.cornerPos ms.s x M u t t' i) (t' i))
      (fun i t t' => mul_nonneg (Ctx.dlaw_nonneg _ _ _ _ _ _) (Ctx.dlaw_nonneg _ _ _ _ _ _)) ?_ ?_
    · intro i t t' t2 t2' h
      have hc : ct.cornerPos ms.s x M u t t' i = ct.cornerPos ms.s x M u t2 t2' i := by
        unfold Ctx.cornerPos
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : ms.s.corner i j = true
        · have hlt := (hs i).2.2.2.2 j hj
          have := h j (Or.inl (by exact_mod_cast hlt))
          simp [hj, this.1, this.2]
        · simp [hj]
      rw [hc, (h i (Or.inr rfl)).1, (h i (Or.inr rfl)).2]
    · intro i t t'
      have hc : ∀ a b, ct.cornerPos ms.s x M u (Function.update t i a) (Function.update t' i b) i
          = ct.cornerPos ms.s x M u t t' i := by
        intro a b
        unfold Ctx.cornerPos
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hji : j = i
        · subst hji
          have : ms.s.corner j j = false := by
            by_contra hh
            have := (hs j).2.2.2.2 j (by simpa using hh)
            exact lt_irrefl _ this
          simp [this]
        · simp [Function.update_of_ne hji]
      simp only [hc, Function.update_self]
      rw [← Finset.sum_mul_sum]
      exact mul_le_one₀ (hdl1 _ _ _ _ _) (Finset.sum_nonneg fun _ _ => Ctx.dlaw_nonneg _ _ _ _ _ _)
        (hdl1 _ _ _ _ _)
  have hux : ∀ (x : ℤ) (M : ℕ), ∑ u ∈ ct.ubox, ∑ t ∈ ct.tbox ms.s, ∑ t' ∈ ct.tbox ms.s,
      lawWQ ct m ρ ms x M u t t' ≤ C2.jw ct x M := by
    intro x M
    have hA : ∀ u, ∑ t ∈ ct.tbox ms.s, ∑ t' ∈ ct.tbox ms.s, lawWQ ct m ρ ms x M u t t'
        ≤ C2.jw ct x M * ∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹ := by
      intro u
      have hA0 : 0 ≤ C2.jw ct x M * ∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹ :=
        mul_nonneg (hjw _ _) (Finset.prod_nonneg fun _ _ => inv_nonneg.2 (Nat.cast_nonneg _))
      calc ∑ t ∈ ct.tbox ms.s, ∑ t' ∈ ct.tbox ms.s, lawWQ ct m ρ ms x M u t t'
          = (C2.jw ct x M * ∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹) *
            ∑ t ∈ ct.tbox ms.s, ∑ t' ∈ ct.tbox ms.s, ∏ i,
              ((MC.labCtx ct m ρ (ms.lab i)).dlaw (ms.s.band i) M (ms.s.hi i)
                (ct.cornerPos ms.s x M u t t' i) (t i) *
              (MC.labCtx ct m ρ (ms.lab i)).dlaw (ms.s.band i) M (ms.s.hi i)
                (ct.cornerPos ms.s x M u t t' i) (t' i)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [Finset.mul_sum]
            rfl
        _ ≤ (C2.jw ct x M * ∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹) * 1 :=
            mul_le_mul_of_nonneg_left (hdraw x M u) hA0
        _ = _ := mul_one _
    have hsumu : ∑ u ∈ ct.ubox, ∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹ ≤ 1 := by
      unfold Ctx.ubox
      rw [← Finset.prod_univ_sum (ι := Fin ct.H) (fun h => Finset.range (ct.R h))
        (fun h (_ : ℕ) => ((ct.R h : ℝ))⁻¹)]
      refine Finset.prod_le_one₀ (fun h _ => ?_) fun h _ => ?_
      · exact Finset.sum_nonneg fun _ _ => inv_nonneg.2 (Nat.cast_nonneg _)
      · simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        by_cases h0 : (ct.R h : ℝ) = 0
        · simp [h0]
        · rw [mul_inv_cancel₀ h0]
    calc ∑ u ∈ ct.ubox, ∑ t ∈ ct.tbox ms.s, ∑ t' ∈ ct.tbox ms.s, lawWQ ct m ρ ms x M u t t'
        ≤ ∑ u ∈ ct.ubox, C2.jw ct x M * ∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹ :=
          Finset.sum_le_sum fun u _ => hA u
      _ = C2.jw ct x M * ∑ u ∈ ct.ubox, ∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹ := by
          rw [Finset.mul_sum]
      _ ≤ C2.jw ct x M * 1 := mul_le_mul_of_nonneg_left hsumu (hjw _ _)
      _ = _ := mul_one _
  unfold lawMassQ
  calc _ ≤ ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ C2.Mset ct, C2.jw ct x M :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun M _ => hux x M
    _ ≤ _ := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun x _ _ =>
          Finset.sum_nonneg fun M _ => hjw _ _
        intro x hx
        simp only [Finset.mem_Ico, Finset.mem_range] at hx ⊢
        omega

/-- the sample's label-shift parameter `φ = L · frac(P'(m z_0 + ρ_0) / (Q U))` (G3-CORNERS
§15.4): the `U`-block of label `ι` at path `0` is that of label `lab0` shifted by `⌊σ_ι φ⌋`
(up to carries). -/
noncomputable def phiQ {N : ℕ} (ms : MSched ct.H N q) (ℓ : ℝ) (x : ℤ) (M : ℕ)
    (u : Fin ct.H → ℕ) (t t' : Fin N → ℕ) : ℝ :=
  (ct.L ℓ : ℝ) * Int.fract
    ((((derivative ct.P).eval ((m : ℤ) * ct.zc ms.s x M u t t' (fun _ => false) + ρ (lab0 q)) : ℤ)
        : ℝ) / ((ct.Q : ℝ) * (ct.b : ℝ) ^ C2.B ct))

end MCQ

/-! ### The d = 2 terminal: cube of the label product -/

/-- the uniform-direction average of the absolute base mean of the `K'`-cube of the label product
`v ↦ Π_ι conj^{ε ι} f(v + ⌊σ_ι φ⌋)` on `ℤ/L`, `f(v) = e(γ s_b(v))`, with a fixed array of
vertex/label carries `κ` (G3-CORNERS §15.4; `q = 0` labels-free and `σ = 0`: INT's
`cubeCarry`). -/
noncomputable def cfgCube (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (Lx K' : ℕ) {q : ℕ}
    (σ : (Fin q → Bool) → ℤ) (ε : (Fin q → Bool) → ℕ) (φ : ℝ)
    (κ : (Fin K' → Bool) → (Fin q → Bool) → ℕ) : ℝ :=
  haveI : NeZero (b ^ Lx) := ⟨pow_ne_zero _ (by omega)⟩
  ((b ^ Lx : ℕ) : ℝ)⁻¹ ^ K' * ∑ hh : Fin K' → ZMod (b ^ Lx),
    ‖((b ^ Lx : ℕ) : ℂ)⁻¹ * ∑ x : ZMod (b ^ Lx), ∏ ω : Fin K' → Bool,
      H4.cpow ω (∏ ι : Fin q → Bool, conjPow (ε ι)
        (H4.Spec.e (γ * ((Nat.digits b (H4.cvert x hh ω + ((⌊(σ ι : ℝ) * φ⌋ : ℤ) : ZMod (b ^ Lx))
          + (κ ω ι : ZMod (b ^ Lx))).val).sum : ℝ))))‖

theorem cfgCube_nonneg (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (Lx K' : ℕ) {q : ℕ}
    (σ : (Fin q → Bool) → ℤ) (ε : (Fin q → Bool) → ℕ) (φ : ℝ)
    (κ : (Fin K' → Bool) → (Fin q → Bool) → ℕ) : 0 ≤ cfgCube b hb γ Lx K' σ ε φ κ := by
  unfold cfgCube
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => norm_nonneg _)

/-- `cfgCube` averaged over `φ` on the grid `{j/G : 0 ≤ j < G L}` of `[0, L)`. -/
noncomputable def cfgCarry (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (Lx K' : ℕ) {q : ℕ}
    (σ : (Fin q → Bool) → ℤ) (ε : (Fin q → Bool) → ℕ) (G : ℕ)
    (κ : (Fin K' → Bool) → (Fin q → Bool) → ℕ) : ℝ :=
  ((G * b ^ Lx : ℕ) : ℝ)⁻¹ * ∑ j ∈ Finset.range (G * b ^ Lx),
    cfgCube b hb γ Lx K' σ ε ((j : ℝ) / G) κ

/-- the generic-`γ` condition `(b - 1)γ ∉ ℤ` (as in `H4.Int.terminal_uniform` and
`IntMCD.mcSingle_deg3_holds`). Without it the d = 2 terminal nodes are false: at `γ = 0` the
digit function is `≡ 1` (`IntMCQD_Counter.not_terminalCfgQ_unguarded_zero`), and numerically
whenever `(b - 1)γ ∈ ℤ` (then `e(γ s_b(v)) = e(γ v)` up to wrap-around). -/
def GammaOK (b : ℕ) (γ : ℝ) : Prop := ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z

/-- **The d = 2 terminal estimate** (OPEN; G3-CORNERS §15.4): for generic `γ` (`GammaOK b γ`),
the label-product cube, averaged over the shift parameter, is power-small in `L = b^{Lx}`,
uniformly in injective label offsets `|σ| ≤ L^{ε₀}`, conjugation patterns, carry arrays and grids
`G ≥ 1`. The INT carry automaton read on the configuration `v + ω·h + σ_ι W`. Needs injectivity:
`σ = (0, 0)`, `ε = (0, 1)` gives `1`. Needs `GammaOK` (Duet D, 20 Dec): without it the node is
false (`TerminalCfgQ_unguarded`, `not_terminalCfgQ_unguarded_zero`). -/
def TerminalCfgQ (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (q : ℕ) : Prop :=
  GammaOK b γ →
  ∀ Kmax : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ C : ℝ, 0 ≤ C ∧
    ∀ K', 1 ≤ K' → K' ≤ Kmax → ∀ Lx : ℕ, ∀ σ : (Fin q → Bool) → ℤ, Function.Injective σ →
    (∀ ι, ((|σ ι| : ℤ) : ℝ) ≤ ((b : ℝ) ^ Lx) ^ ε₀) → ∀ ε : (Fin q → Bool) → ℕ,
    ∀ G : ℕ, 1 ≤ G → ∀ κ : (Fin K' → Bool) → (Fin q → Bool) → ℕ,
      cfgCarry b hb γ Lx K' σ ε G κ ≤ C * ((b : ℝ) ^ Lx) ^ (-c)

/-- the original, unguarded form of `TerminalCfgQ` (no condition on `γ`). FALSE at `γ = 0`
(`IntMCQD_Counter.not_terminalCfgQ_unguarded_zero`); kept on record only. -/
def TerminalCfgQ_unguarded (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (q : ℕ) : Prop :=
  ∀ Kmax : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ C : ℝ, 0 ≤ C ∧
    ∀ K', 1 ≤ K' → K' ≤ Kmax → ∀ Lx : ℕ, ∀ σ : (Fin q → Bool) → ℤ, Function.Injective σ →
    (∀ ι, ((|σ ι| : ℤ) : ℝ) ≤ ((b : ℝ) ^ Lx) ^ ε₀) → ∀ ε : (Fin q → Bool) → ℕ,
    ∀ G : ℕ, 1 ≤ G → ∀ κ : (Fin K' → Bool) → (Fin q → Bool) → ℕ,
      cfgCarry b hb γ Lx K' σ ε G κ ≤ C * ((b : ℝ) ^ Lx) ^ (-c)

/-- the fixed node is the unguarded body under `GammaOK` (definitional). -/
theorem terminalCfgQ_iff (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (q : ℕ) :
    TerminalCfgQ b hb γ q ↔ (GammaOK b γ → TerminalCfgQ_unguarded b hb γ q) := Iff.rfl

/-- the per-sample terminal functional: all cube dimensions `K' ≤ Kmax`, all carry arrays with
entries `≤ K' + 1`. -/
noncomputable def termCfg (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (Lx Kmax : ℕ) {q : ℕ}
    (σ : (Fin q → Bool) → ℤ) (ε : (Fin q → Bool) → ℕ) (φ : ℝ) : ℝ :=
  ∑ K' ∈ Finset.range (Kmax + 1), ∑ κ : (Fin K' → Bool) → (Fin q → Bool) → Fin (K' + 2),
    cfgCube b hb γ Lx K' σ ε φ (fun ω ι => (κ ω ι : ℕ))

theorem termCfg_nonneg (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (Lx Kmax : ℕ) {q : ℕ}
    (σ : (Fin q → Bool) → ℤ) (ε : (Fin q → Bool) → ℕ) (φ : ℝ) :
    0 ≤ termCfg b hb γ Lx Kmax σ ε φ :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => cfgCube_nonneg _ _ _ _ _ _ _ _ _

theorem cfgCube_le_termCfg (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (Lx Kmax K' : ℕ) (hK : K' ≤ Kmax)
    {q : ℕ} (σ : (Fin q → Bool) → ℤ) (ε : (Fin q → Bool) → ℕ) (φ : ℝ) :
    ∑ κ : (Fin K' → Bool) → (Fin q → Bool) → Fin (K' + 2),
      cfgCube b hb γ Lx K' σ ε φ (fun ω ι => (κ ω ι : ℕ)) ≤ termCfg b hb γ Lx Kmax σ ε φ := by
  unfold termCfg
  exact Finset.single_le_sum
    (f := fun K' => ∑ κ : (Fin K' → Bool) → (Fin q → Bool) → Fin (K' + 2),
      cfgCube b hb γ Lx K' σ ε φ (fun ω ι => (κ ω ι : ℕ)))
    (fun _ _ => Finset.sum_nonneg fun _ _ => cfgCube_nonneg _ _ _ _ _ _ _ _ _)
    (Finset.mem_range.2 (by omega))

/-! ### The open nodes of §7, §8 for the d = 2 family, and the law mass (PROVED) -/

/-- `claim_law_mass` for the d = 2 family. -/
def LawMassMCQ (b q : ℕ) : Prop :=
  RegimeQU 2 (fun pr => ForPU b 2 pr (fun _ cts => ∀ Nmax : ℕ, ∃ ν0 : ℕ,
    ∀ ν, ν0 ≤ ν → ∀ m : ℕ, ∀ ρ : (Fin q → Bool) → ℤ,
      ∀ N ≤ Nmax, ∀ ms : MSched (cts ν).H N q, (cts ν).SchedOK ms.s →
        MCQ.lawMassQ (cts ν) m ρ ms ≤ 2))

/-- **PROVED** (no input): the d = 2 family law mass, from the IntQ mass bound
`H4.IntQU.massQU_holds` (the `(x, M)` law is `C2.jw`; labels change only the draw laws, which are
probabilities). -/
theorem lawMassMCQ_holds (b : ℕ) (hb : 2 ≤ b) (q : ℕ) : LawMassMCQ b q := by
  refine regimeQU_mono (massQU_holds b hb) ?_
  intro pr ⟨c, hc, F⟩
  refine fun P hPd hlead CP hCP ν1 bands hbands Nmax => ?_
  obtain ⟨C, hC, ν02, H2⟩ := F P hPd hlead CP hCP ν1 bands hbands
  have hlim : Filter.Tendsto (fun ν : ℕ => C * ((b : ℝ) ^ ν) ^ (-c)) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun ν : ℕ => (b : ℝ) ^ ν) Filter.atTop Filter.atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast hb)
    have h2 := (tendsto_rpow_neg_atTop hc).comp h1
    simpa using h2.const_mul C
  obtain ⟨ν03, H3⟩ := Filter.eventually_atTop.1 (hlim.eventually (gt_mem_nhds one_pos))
  refine ⟨max ν02 ν03, fun ν hν m ρ N _ ms hs => ?_⟩
  have hm := (H2 ν (le_trans (le_max_left _ _) hν)).1
  have h3 := H3 ν (le_trans (le_max_right _ _) hν)
  have hl := MCQ.lawMassQ_le _ m ρ ms hs
  have := (abs_le.1 hm).2
  linarith

/-- (9) for the d = 2 family with the d = 2 test set `MCQ.pass9Q`: failing samples carry
power-small law mass. OPEN (G3-CORNERS §15.3: the IntQ cases F1–F4, and F5 off the identity
line, a degree-1 base event). -/
def Eq9MCQ (b q : ℕ) : Prop :=
  RegimeQU 2 (fun pr => ∃ ℓ0 : ℝ, 0 < ℓ0 ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ0 → ∀ Nmax : ℕ,
    ∃ c : ℝ, 0 < c ∧ ∃ η : ℝ, 0 < η ∧
    ForPU b 2 pr (fun _ cts => ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
      ∀ m : ℕ, ∀ ρ : (Fin q → Bool) → ℤ, FamOK b ν η m ρ →
      ∀ N ≤ Nmax, ∀ ms : MSched (cts ν).H N q, (cts ν).SchedOK ms.s →
        MCQ.failMassQ (cts ν) m ρ ms ℓ ≤ C * ((b : ℝ) ^ ν) ^ (-c)))

/-- INT §8 for the d = 2 family, per passing sample (OPEN; G3-CORNERS §15.4): blocks of every
corner except the `U`-blocks of the path-0 labels are deleted (same-corner model at `(0, ι)`);
the terminal is the cube of the label product, with label offsets `σ_ι = ρ_ι - ρ_{lab0}` and the
sample's shift parameter `MCQ.phiQ`. -/
def BlockDelMCQ (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (D q : ℕ) : Prop :=
  RegimeQU 2 (fun pr => ∃ ℓ0 : ℝ, 0 < ℓ0 ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ0 →
    ∀ Nmax : ℕ, ∃ Kmax : ℕ, ∀ ϱ : ℝ, 0 < ϱ → ϱ < 1 / 10 → ∃ c : ℝ, 0 < c ∧ ∃ η : ℝ, 0 < η ∧
    ForPU b 2 pr (fun _ cts => ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
      ∀ Rp : ℝ[X], Rp.natDegree ≤ D → ∀ m : ℕ, ∀ ρ : (Fin q → Bool) → ℤ, FamOK b ν η m ρ →
      ∀ ε : (Fin q → Bool) → ℕ, ∀ N ≤ Nmax, ∀ ms : MSched (cts ν).H N q,
        (cts ν).SchedOK ms.s →
        ∀ x ∈ Finset.Ico (cts ν).Xn (2 * (cts ν).Xn), ∀ M ∈ C2.Mset (cts ν), ∀ u ∈ (cts ν).ubox,
        ∀ t ∈ (cts ν).tbox ms.s, ∀ t' ∈ (cts ν).tbox ms.s,
          MCQ.pass9Q (cts ν) m ρ ms ℓ x M u t t' →
          ∃ K', 1 ≤ K' ∧ K' ≤ Kmax ∧
            (MC.tmeanP (cts ν) m ρ ms ε γ Rp x M u t t') ^ (2 ^ K')
              ≤ C * ((cts ν).L ℓ : ℝ) ^ ((K' : ℝ) * ϱ) *
                  ∑ κ : (Fin K' → Bool) → (Fin q → Bool) → Fin (K' + 2),
                    cfgCube b hb γ ((cts ν).lexp ℓ) K' (fun ι => ρ ι - ρ (lab0 q)) ε
                      (MCQ.phiQ (cts ν) m ρ ms ℓ x M u t t') (fun ω ι => (κ ω ι : ℕ))
                + C * ((b : ℝ) ^ ν) ^ (-c)))

/-- the law-average of the d = 2 terminal is power-small in `L` (OPEN; from `TerminalCfgQ` and
the equidistribution of `MCQ.phiQ` under the sampling law: `phiQ / L` is the fractional part of
a degree-1 polynomial in `z_0` with leading coefficient `2a₂m²/(QU)`, a base event (3)). The
saving `c` is chosen before the restriction exponent `ϱ` of `BlockDelMCQ`. Claimed only for
generic `γ` (`GammaOK b γ`; Duet D, 20 Dec: at `γ = 0` the terminal is `≥ 1`). -/
def TermAvgQ (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (q : ℕ) : Prop :=
  GammaOK b γ → RegimeQU 2 (fun pr => ∀ ℓ : ℝ, 0 < ℓ → ∀ Nmax Kmax : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ η : ℝ, 0 < η ∧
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

/-- `t ≤ δ + t^p δ^{1-p}` on `[0, 1]`. -/
theorem le_delta_add (t δ : ℝ) (p : ℕ) (hp : 1 ≤ p) (ht : 0 ≤ t) (hδ : 0 < δ) :
    t ≤ δ + t ^ p / δ ^ (p - 1) := by
  have hδp : 0 < δ ^ (p - 1) := pow_pos hδ _
  rcases le_or_gt t δ with h | h
  · have : 0 ≤ t ^ p / δ ^ (p - 1) := div_nonneg (pow_nonneg ht _) hδp.le
    linarith
  · have hpow : δ ^ (p - 1) ≤ t ^ (p - 1) := pow_le_pow_left₀ hδ.le h.le _
    have e : t ^ p = t * t ^ (p - 1) := by
      rw [← pow_succ']; congr 1; omega
    have : t * δ ^ (p - 1) ≤ t ^ p := by rw [e]; exact mul_le_mul_of_nonneg_left hpow ht
    have : t ≤ t ^ p / δ ^ (p - 1) := (le_div_iff₀ hδp).2 this
    linarith

end H4P.HL.UR.DC.IntMCQ

#print axioms H4P.HL.UR.DC.IntMCQ.MCQ.lawWQ_nonneg
#print axioms H4P.HL.UR.DC.IntMCQ.MCQ.lawMassQ_le
#print axioms H4P.HL.UR.DC.IntMCQ.terminalCfgQ_iff
#print axioms H4P.HL.UR.DC.IntMCQ.cfgCube_nonneg
#print axioms H4P.HL.UR.DC.IntMCQ.termCfg_nonneg
#print axioms H4P.HL.UR.DC.IntMCQ.cfgCube_le_termCfg
#print axioms H4P.HL.UR.DC.IntMCQ.lawMassMCQ_holds
#print axioms H4P.HL.UR.DC.IntMCQ.le_delta_add
