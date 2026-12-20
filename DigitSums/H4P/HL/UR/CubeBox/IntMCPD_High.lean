import DigitSums.H4P.HL.UR.CubeBox.IntMCPD_Open
import DigitSums.H4P.HL.UR.CubeBox.IntMCPD_Marg

/-!
# App. G, pairs (`d ≥ 3`): `HighMCPP` split along `highMCM_of_parts` (G3-CORNERS §18, row §6)

The §6 stage quantity of the pair corner family: labels `(i, ι)` (dilate `k_i`, corner `ι`),
schedule `PMSched` (`lab : Fin N → Bool × (Fin q → Bool)`), the phase `FpF` with, for every label,
the deleted words of `P(k_i (n + ρ ι))` removed (`FdPP`), the draw law (8) of the step's label
`labC (kOf k1 k2 i) ι` (`lawKPP`), and the stage quantity `PhiPP` summed over the pair
`(k₁, k₂) ∈ [K, 2K)²` and `x ∈ [X, 2bX)` (as the public `claimP_high_bands_deleted_Phit`).

Open nodes (closed `Prop`s over `PRegimeUP`, savings and `η` before `P`):
`HSchedMCPP`, `HStartMonoMCPP`, `HCauchyMCPP`, `HCancelMCPP`, `HFinishMCPP`.

PROVED: `lawKPP_nonneg`, `PhiPP_nonneg`, `modelPP_nonneg`, `modelPP_le` (model `≤` law mass),
**`highMCPP_of_parts`** (`HSchedMCPP → HStartMonoMCPP → MassMCPP → HCauchyMCPP → HCancelMCPP →
HFinishMCPP → HighMCPP`, the `highMCM_of_parts` proof with `p = 2^Nmax`).
-/

open Finset Polynomial
open scoped Classical
set_option linter.unusedVariables false

namespace H4P.HL.UR.DC.IntMCPD

open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.MultiCorner H4P.HL.UR.DC.IntMC H4P.HL.UR.DC.IntMCP
open H4 H4.Int H4.IntP H4.IntPU

noncomputable section

namespace PH

variable (pc : PCtx) {q : ℕ} (ρ : (Fin q → Bool) → ℤ)

/-- the words of label `lb` deleted from copy `ω` by the first `kd` steps. -/
def delsPP {N : ℕ} (s : PMSched pc.H N q) (kd : ℕ) (ω : Fin N → Bool)
    (lb : Bool × (Fin q → Bool)) : Finset (ℕ × ℕ) :=
  (Finset.univ.filter fun i : Fin N => (i : ℕ) < kd ∧
      claim_high_bands_deleted_acts pc.base s.toSched i ω ∧ s.lab i = lb).image
    fun i => (s.lo i, s.hi i)

/-- the phase of copy `ω` after the deletions of the first `kd` steps: `FpF` times, for every
corner `ι`, `conj^{ε ι} e(-(γ Σ_{words of (false, ι)} s_b − γ Σ_{words of (true, ι)} s_b))`. -/
def FdPP {N : ℕ} (s : PMSched pc.H N q) (kd : ℕ) (ω : Fin N → Bool) (γ : ℝ)
    (ε : (Fin q → Bool) → ℕ) (Rp : ℝ[X]) (k1 k2 : ℕ) (n : ℤ) : ℂ :=
  PMC.FpF pc ρ γ ε Rp k1 k2 n * ∏ ι : Fin q → Bool, conjPow (ε ι)
    (e (-(γ * ∑ w ∈ delsPP pc s kd ω (false, ι),
          (sb pc.b (H4.word pc.b w.1 w.2 (pc.P.eval ((k1 : ℤ) * (n + ρ ι)))) : ℝ)
        - γ * ∑ w ∈ delsPP pc s kd ω (true, ι),
          (sb pc.b (H4.word pc.b w.1 w.2 (pc.P.eval ((k2 : ℤ) * (n + ρ ι)))) : ℝ))))

/-- the law after `k` steps (draws of step `i` from (8) of its label `(i, ι)`). -/
def lawKPP {N : ℕ} (s : PMSched pc.H N q) (k : ℕ) (x : ℤ) (M k1 k2 : ℕ)
    (u : Fin pc.H → ℕ) (t t' : Fin N → ℕ) : ℝ :=
  PMC.jwPP pc ρ x M k1 k2 * (∏ h : Fin pc.H, ((pc.base.R h : ℝ))⁻¹) *
    ∏ i : Fin N, (if (i : ℕ) < k then
        (PMC.labC pc ρ (kOf k1 k2 (s.lab i).1) (s.lab i).2).dlaw (s.band i) M (s.hi i)
            (pc.base.cornerPos s.toSched x M u t t' i) (t i) *
          (PMC.labC pc ρ (kOf k1 k2 (s.lab i).1) (s.lab i).2).dlaw (s.band i) M (s.hi i)
            (pc.base.cornerPos s.toSched x M u t t' i) (t' i)
      else if t i = 0 ∧ t' i = 0 then 1 else 0)

/-- the inner rectangular mean over `u_h` (`h ≥ hc`) and `y` of the product over the copies. -/
def innerPP {N : ℕ} (s : PMSched pc.H N q) (k kd hc : ℕ) (γ : ℝ) (ε : (Fin q → Bool) → ℕ)
    (Rp : ℝ[X]) (x : ℤ) (M k1 k2 : ℕ) (u : Fin pc.H → ℕ) (t t' : Fin N → ℕ) : ℂ :=
  ((∏ h : Fin pc.H, (if hc ≤ (h : ℕ) then (pc.base.R h : ℂ) else 1)) * (pc.base.Y : ℂ))⁻¹ *
    ∑ u' ∈ pc.base.ubox.filter (fun u' => ∀ h : Fin pc.H, (h : ℕ) < hc → u' h = u h),
      ∑ y ∈ Finset.range pc.base.Y,
        ∏ ω ∈ Finset.univ.filter (fun ω : Fin N → Bool => ∀ i : Fin N, k ≤ (i : ℕ) → ω i = false),
          H4.cpow ω (FdPP pc ρ s kd ω γ ε Rp k1 k2
            (pc.base.zc s.toSched x M u' t t' ω + (pc.base.Q : ℤ) * y))

/-- the pair family stage quantity (summed over the pair, `x ∈ [X, 2bX)`). -/
def PhiPP {N : ℕ} (s : PMSched pc.H N q) (k kd hc : ℕ) (γ : ℝ) (ε : (Fin q → Bool) → ℕ)
    (Rf : ℕ → ℕ → ℝ[X]) : ℝ :=
  ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ pc.xret, ∑ M ∈ pc.base.Mset, ∑ u ∈ pc.base.ubox,
    ∑ t ∈ PMC.tboxPP pc s, ∑ t' ∈ PMC.tboxPP pc s,
      lawKPP pc ρ s k x M k1 k2 u t t' * ‖innerPP pc ρ s k kd hc γ ε (Rf k1 k2) x M k1 k2 u t t'‖

/-- the current band before step `k` (`H` after the last step). -/
def hcPP {N : ℕ} (s : PMSched pc.H N q) (k : ℕ) : ℕ :=
  if h : k < N then (s.band ⟨k, h⟩ : ℕ) else pc.H

/-- the pair family schedule: sorted bands, widths `≤ 3 w_h`, and for every copy `ω` and every
label `(i, ι)` the words of that label acting on `ω` tile `[2A, top)`. -/
def INTPP {N : ℕ} (s : PMSched pc.H N q) : Prop :=
  (∀ i j : Fin N, i ≤ j → s.band i ≤ s.band j) ∧
  (∀ i : Fin N, (s.hi i : ℝ) - s.lo i ≤ 3 * pc.base.wd (s.band i)) ∧
  ∀ ω : Fin N → Bool, ∀ lb : Bool × (Fin q → Bool),
    (∀ w ∈ delsPP pc s N ω lb, 2 * pc.base.A ≤ w.1 ∧ w.1 < w.2 ∧ w.2 ≤ pc.top) ∧
    ∀ n : ℕ, 2 * pc.base.A ≤ n → n < pc.top →
      ∃! w : ℕ × ℕ, w ∈ delsPP pc s N ω lb ∧ w.1 ≤ n ∧ n < w.2

theorem lawKPP_nonneg {N : ℕ} (s : PMSched pc.H N q) (k : ℕ) (x : ℤ) (M k1 k2 : ℕ)
    (u : Fin pc.H → ℕ) (t t' : Fin N → ℕ) : 0 ≤ lawKPP pc ρ s k x M k1 k2 u t t' := by
  unfold lawKPP
  refine mul_nonneg (mul_nonneg (jwPP_nonneg pc ρ x M k1 k2)
    (Finset.prod_nonneg fun _ _ => by positivity)) (Finset.prod_nonneg fun i _ => ?_)
  split_ifs
  · exact mul_nonneg (Ctx.dlaw_nonneg _ _ _ _ _ _) (Ctx.dlaw_nonneg _ _ _ _ _ _)
  · exact zero_le_one
  · exact le_rfl

theorem PhiPP_nonneg {N : ℕ} (s : PMSched pc.H N q) (k kd hc : ℕ) (γ : ℝ)
    (ε : (Fin q → Bool) → ℕ) (Rf : ℕ → ℕ → ℝ[X]) : 0 ≤ PhiPP pc ρ s k kd hc γ ε Rf := by
  unfold PhiPP
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => mul_nonneg (lawKPP_nonneg pc ρ s k _ _ _ _ _ _ _) (norm_nonneg _)

theorem norm_FpF (γ : ℝ) (ε : (Fin q → Bool) → ℕ) (Rp : ℝ[X]) (k1 k2 : ℕ) (n : ℤ) :
    ‖PMC.FpF pc ρ γ ε Rp k1 k2 n‖ = 1 := by
  unfold PMC.FpF
  rw [norm_mul, norm_prod, norm_eP, one_mul]
  exact Finset.prod_eq_one fun ι _ => by rw [norm_conjPow, norm_eP]

theorem modelPP_avg_le (γ : ℝ) (ε : (Fin q → Bool) → ℕ) (Rp : ℝ[X]) (k1 k2 : ℕ) (x M : ℕ) :
    ‖((∏ h : Fin pc.H, (pc.base.R h : ℂ)) * pc.base.Y)⁻¹ *
        ∑ u ∈ pc.base.ubox, ∑ y ∈ Finset.range pc.base.Y,
          PMC.FpF pc ρ γ ε Rp k1 k2 (pc.base.pos x M u y)‖ ≤ 1 := by
  have hcard : ((pc.base.ubox.card * pc.base.Y : ℕ) : ℂ)
      = (∏ h : Fin pc.H, (pc.base.R h : ℂ)) * pc.base.Y := by
    rw [Ctx.ubox, Fintype.card_piFinset]; simp; exact Or.inl rfl
  have hS : ‖∑ u ∈ pc.base.ubox, ∑ y ∈ Finset.range pc.base.Y,
      PMC.FpF pc ρ γ ε Rp k1 k2 (pc.base.pos x M u y)‖
        ≤ ((pc.base.ubox.card * pc.base.Y : ℕ) : ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun u _ => norm_sum_le _ _).trans (le_of_eq ?_)
    simp [norm_FpF]
  rw [← hcard, norm_mul, norm_inv, Complex.norm_natCast]
  rcases Nat.eq_zero_or_pos (pc.base.ubox.card * pc.base.Y) with h0 | hpos
  · simp [h0]
  · calc ((pc.base.ubox.card * pc.base.Y : ℕ) : ℝ)⁻¹ * _
        ≤ ((pc.base.ubox.card * pc.base.Y : ℕ) : ℝ)⁻¹
            * ((pc.base.ubox.card * pc.base.Y : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hS (by positivity)
      _ = 1 := inv_mul_cancel₀ (by positivity)

theorem modelPP_nonneg (γ : ℝ) (ε : (Fin q → Bool) → ℕ) (Rf : ℕ → ℕ → ℝ[X])
    (a a' : ℕ → ℕ → ℕ) : 0 ≤ PMC.modelPP pc ρ γ ε Rf a a' := by
  unfold PMC.modelPP
  refine Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun x _ =>
    Finset.sum_nonneg fun M _ => mul_nonneg (mul_nonneg (jwPP_nonneg pc ρ _ _ _ _) ?_)
      (norm_nonneg _)
  split_ifs <;> norm_num

theorem modelPP_le (γ : ℝ) (ε : (Fin q → Bool) → ℕ) (Rf : ℕ → ℕ → ℝ[X]) (a a' : ℕ → ℕ → ℕ) :
    PMC.modelPP pc ρ γ ε Rf a a'
      ≤ ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN, ∑ M ∈ pc.base.Mset,
          PMC.jwPP pc ρ x M k1 k2 := by
  unfold PMC.modelPP
  refine Finset.sum_le_sum fun k1 _ => Finset.sum_le_sum fun k2 _ =>
    Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun M _ => ?_
  have h0 := jwPP_nonneg pc ρ (x : ℤ) M k1 k2
  have h1 := modelPP_avg_le pc ρ γ ε (Rf k1 k2) k1 k2 x M
  have h2 := norm_nonneg (((∏ h : Fin pc.H, (pc.base.R h : ℂ)) * pc.base.Y)⁻¹ *
        ∑ u ∈ pc.base.ubox, ∑ y ∈ Finset.range pc.base.Y,
          PMC.FpF pc ρ γ ε (Rf k1 k2) k1 k2 (pc.base.pos x M u y))
  split_ifs <;> nlinarith

end PH

/-! ## The open §6 nodes for the pair family -/

/-- schedule existence (one step per word × earlier path × label `(i, ι)`), `Nmax` before `P`.
OPEN (port of `hSchedMC_holds` with `2 · 2^q` virtual words per band; the public pair schedule
`claimP_high_bands_deleted_sched`). -/
def HSchedMCPP (b d q : ℕ) (u : ℝ) : Prop :=
  PRegimeUP d (fun pp => ∃ Nmax : ℕ, ForPPU b d u pp (fun P pcs =>
    ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b u ν K → ∃ N ≤ Nmax, ∃ s : PMSched (pcs ν K).H N q,
      PMC.SchedOKPP (pcs ν K) s ∧ PH.INTPP (pcs ν K) s))

/-- start (`model ≤ Φ₀`) and monotonicity in the current band. OPEN (structural; port of
`hStartMonoMC_holds` / `claimP_high_bands_deleted_start`, `_mono`). -/
def HStartMonoMCPP (b d : ℕ) (γ : ℝ) (q : ℕ) (u : ℝ) : Prop :=
  PRegimeUP d (fun pp => ForPPU b d u pp (fun P pcs => ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
    ∀ K, Kok b u ν K → ∀ ρ : (Fin q → Bool) → ℤ, ∀ ε : (Fin q → Bool) → ℕ,
    ∀ Rf : ℕ → ℕ → ℝ[X], ∀ N : ℕ, ∀ s : PMSched (pcs ν K).H N q,
      (∀ a a' : ℕ → ℕ → ℕ, (∀ k1 k2, b ^ ν ≤ a k1 k2 ∧ a' k1 k2 ≤ 2 * b ^ (ν + 1)) →
        PMC.modelPP (pcs ν K) ρ γ ε Rf a a' ≤ PH.PhiPP (pcs ν K) ρ s 0 0 0 γ ε Rf) ∧
      ∀ k kd hc hc' : ℕ, hc ≤ hc' → (∀ i : Fin N, (i : ℕ) < k → (s.band i : ℕ) ≤ hc) →
        PH.PhiPP (pcs ν K) ρ s k kd hc γ ε Rf ≤ PH.PhiPP (pcs ν K) ρ s k kd hc' γ ε Rf))

/-- the §6 Cauchy stage (guards of every label) with the saving before `P`. OPEN (port of
`hCauchyMC_of_mass`, input `MassMCPP`). -/
def HCauchyMCPP (b d : ℕ) (γ : ℝ) (q : ℕ) (u : ℝ) : Prop :=
  PRegimeUP d (fun pp => ∀ Nmax : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ η : ℝ, 0 < η ∧
    ForPPU b d u pp (fun P pcs => ∃ C : ℝ, 1 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b u ν K →
      ∀ Rf : ℕ → ℕ → ℝ[X], ∀ ρ : (Fin q → Bool) → ℤ, FamOKP b ν η ρ →
      ∀ ε : (Fin q → Bool) → ℕ, ∀ N ≤ Nmax, ∀ s : PMSched (pcs ν K).H N q,
        PMC.SchedOKPP (pcs ν K) s → PH.INTPP (pcs ν K) s → ∀ k < N,
          PH.PhiPP (pcs ν K) ρ s k k (PH.hcPP (pcs ν K) s k) γ ε Rf ^ 2
            ≤ C * PH.PhiPP (pcs ν K) ρ s (k + 1) k (PH.hcPP (pcs ν K) s k) γ ε Rf
              + C * ((b : ℝ) ^ ν) ^ (-c)))

/-- the §6 cancellation stage ((6) for the step's label `(i, ι)` on the `S⁺` pair support)
with the saving before `P`. OPEN (port of `hCancelMC_of_parts`). -/
def HCancelMCPP (b d : ℕ) (γ : ℝ) (q : ℕ) (u : ℝ) : Prop :=
  PRegimeUP d (fun pp => ∀ Nmax : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ η : ℝ, 0 < η ∧
    ForPPU b d u pp (fun P pcs => ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b u ν K →
      ∀ Rf : ℕ → ℕ → ℝ[X], ∀ ρ : (Fin q → Bool) → ℤ, FamOKP b ν η ρ →
      ∀ ε : (Fin q → Bool) → ℕ, ∀ N ≤ Nmax, ∀ s : PMSched (pcs ν K).H N q,
        PMC.SchedOKPP (pcs ν K) s → PH.INTPP (pcs ν K) s → ∀ k < N,
          PH.PhiPP (pcs ν K) ρ s (k + 1) k (PH.hcPP (pcs ν K) s k) γ ε Rf
            ≤ PH.PhiPP (pcs ν K) ρ s (k + 1) (k + 1) (PH.hcPP (pcs ν K) s k) γ ε Rf
              + C * ((b : ℝ) ^ ν) ^ (-c)))

/-- the §6 finish: after all steps only the digits below `2A` of every label remain. OPEN
(port of `hFinishMC_holds`; label arguments `k_i (z + ρ ι) ≤ 16 b² X^{1+t}`, inside `CPOKP`). -/
def HFinishMCPP (b d : ℕ) (γ : ℝ) (q : ℕ) (u : ℝ) : Prop :=
  PRegimeUP d (fun pp => ∃ η : ℝ, 0 < η ∧ ForPPU b d u pp (fun P pcs => ∀ Nmax : ℕ,
    ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b u ν K → ∀ Rf : ℕ → ℕ → ℝ[X],
      ∀ ρ : (Fin q → Bool) → ℤ, FamOKP b ν η ρ → ∀ ε : (Fin q → Bool) → ℕ,
      ∀ N ≤ Nmax, ∀ s : PMSched (pcs ν K).H N q,
        PMC.SchedOKPP (pcs ν K) s → PH.INTPP (pcs ν K) s →
          PH.PhiPP (pcs ν K) ρ s N N (pcs ν K).H γ ε Rf ≤ PMC.termPP (pcs ν K) ρ s γ ε Rf))

set_option maxHeartbeats 4000000 in
/-- **PROVED** (conditional on the five §6 pair nodes and `MassMCPP`): `HighMCPP` (the proof of
`highMCM_of_parts` / `highU_of_parts`, with `p = 2^Nmax`, summed over the pair). -/
theorem highMCPP_of_parts (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (γ : ℝ) (D q : ℕ) (u : ℝ)
    (hSU : HSchedMCPP b d q u) (hSM : HStartMonoMCPP b d γ q u) (hMa : MassMCPP b d q u)
    (hCU : HCauchyMCPP b d γ q u) (hNU : HCancelMCPP b d γ q u) (hFU : HFinishMCPP b d γ q u) :
    HighMCPP b d γ D q u := by
  have H := pregimeUP_and hSU (pregimeUP_and hSM (pregimeUP_and hMa
    (pregimeUP_and hCU (pregimeUP_and hNU hFU))))
  refine pregimeUP_mono H ?_
  rintro pp ⟨⟨Nmax, hS⟩, hSMa, ⟨cM, hcM, ηM, hηM, hMa'⟩, hCa, hCn, ⟨ηF, hηF, hF⟩⟩
  obtain ⟨c3, hc3, η3, hη3, hCa'⟩ := hCa Nmax
  obtain ⟨c4, hc4, η4, hη4, hCn'⟩ := hCn Nmax
  set c : ℝ := min c3 c4 with hc
  have hc0 : 0 < c := lt_min hc3 hc4
  set η : ℝ := min (min ηM ηF) (min η3 η4) with hηdef
  have hηpos : 0 < η := lt_min (lt_min hηM hηF) (lt_min hη3 hη4)
  refine ⟨2 ^ Nmax, Nat.one_le_two_pow, Nmax, c, hc0, η, hηpos, ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨νS, hSν⟩ := hS P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨νB, hBν⟩ := hSMa P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨CM, hCM, νM, hMν⟩ := hMa' P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨C3, hC3, ν3, h3⟩ := hCa' P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨C4, hC4, ν4, h4⟩ := hCn' P hPd hlead CP hCP ν1 bands hbands
  have hFν := hF P hPd hlead CP hCP ν1 bands hbands Nmax
  obtain ⟨νF, hFν⟩ := hFν
  obtain ⟨νL, HL⟩ := claim_high_bands_deleted_small b hb CM cM hcM
  set Cs : ℝ := C3 * (1 + C4) with hCs
  have hCs1 : 1 ≤ Cs := by nlinarith
  set GG : ℝ := claim_high_bands_deleted_G Cs Nmax with hGG
  have hGG1 : 1 ≤ GG := claim_high_bands_deleted_G_one_le Cs hCs1 Nmax
  refine ⟨2 ^ (2 ^ Nmax) * GG, by positivity,
    max (max νS νB) (max (max ν3 ν4) (max νF (max νM νL))), ?_⟩
  intro ν hν K hK a a' haa Rf hRf ρ hFam ε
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
  have hFM : FamOKP b ν ηM ρ := famOKP_mono hb1' eM hFam
  have hFF : FamOKP b ν ηF ρ := famOKP_mono hb1' eF hFam
  have hF3 : FamOKP b ν η3 ρ := famOKP_mono hb1' e3' hFam
  have hF4 : FamOKP b ν η4 ρ := famOKP_mono hb1' e4' hFam
  set pc : PCtx := ⟨b, P, (pwithCP pp CP).at b ν K, ν, K, bands ν K⟩ with hpc
  obtain ⟨N, hN, s, hsOK, hsINT⟩ := hSν ν hνS K hK
  obtain ⟨hstart0, hmono⟩ := hBν ν hνB K hK ρ ε Rf N s
  have hmass : ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN, ∑ M ∈ pc.base.Mset,
      PMC.jwPP pc ρ x M k1 k2 ≤ 2 := by
    have hm := hMν ν hνM K hK ρ hFM
    have := (abs_le.1 hm).2
    have h3' := HL ν hνL
    linarith
  have hmod0 := PH.modelPP_nonneg pc ρ γ ε Rf a a'
  have hmod2 : PMC.modelPP pc ρ γ ε Rf a a' ≤ 2 :=
    (PH.modelPP_le pc ρ γ ε Rf a a').trans hmass
  refine ⟨N, hN, s, hsOK, ?_⟩
  have hb1 : (1 : ℝ) ≤ (b : ℝ) ^ ν := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ b))
  set E : ℝ := ((b : ℝ) ^ ν) ^ (-c) with hE
  have hE0 : 0 ≤ E := Real.rpow_nonneg (by positivity) _
  have hE1 : E ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hb1 (by linarith)
  have hE3 : ((b : ℝ) ^ ν) ^ (-c3) ≤ E :=
    Real.rpow_le_rpow_of_exponent_le hb1 (by simp only [neg_le_neg_iff]; exact min_le_left _ _)
  have hE4 : ((b : ℝ) ^ ν) ^ (-c4) ≤ E :=
    Real.rpow_le_rpow_of_exponent_le hb1 (by simp only [neg_le_neg_iff]; exact min_le_right _ _)
  set Φ : ℕ → ℝ := fun k => PH.PhiPP pc ρ s k k (PH.hcPP pc s k) γ ε Rf with hΦ
  have hΦ0 : ∀ k, 0 ≤ Φ k := fun k => PH.PhiPP_nonneg pc ρ s _ _ _ γ ε Rf
  have hstep : ∀ k < N, Φ k ^ 2 ≤ Cs * (Φ (k + 1) + E) := by
    intro k hk
    have e3 := h3 ν hν3 K hK Rf ρ hF3 ε N hN s hsOK hsINT k hk
    have e4 := h4 ν hν4 K hK Rf ρ hF4 ε N hN s hsOK hsINT k hk
    have hmono' : PH.PhiPP pc ρ s (k + 1) (k + 1) (PH.hcPP pc s k) γ ε Rf ≤ Φ (k + 1) := by
      apply hmono
      · unfold PH.hcPP
        rw [dif_pos hk]
        by_cases hk1 : k + 1 < N
        · rw [dif_pos hk1]
          exact hsINT.1 _ _ (Fin.mk_le_mk.2 (by omega))
        · rw [dif_neg hk1]; exact le_of_lt (s.band ⟨k, hk⟩).2
      · intro i hi
        unfold PH.hcPP
        rw [dif_pos hk]
        exact hsINT.1 _ _ (Fin.mk_le_mk.2 (by omega))
    have hC4E : C4 * ((b : ℝ) ^ ν) ^ (-c4) ≤ C4 * E := mul_le_mul_of_nonneg_left hE4 hC4
    have hC3E : C3 * ((b : ℝ) ^ ν) ^ (-c3) ≤ C3 * E :=
      mul_le_mul_of_nonneg_left hE3 (by linarith)
    have hΦk1 := hΦ0 (k + 1)
    calc Φ k ^ 2 ≤ C3 * PH.PhiPP pc ρ s (k + 1) k (PH.hcPP pc s k) γ ε Rf
              + C3 * ((b : ℝ) ^ ν) ^ (-c3) := e3
      _ ≤ C3 * (Φ (k + 1) + C4 * E) + C3 * E := by
          have := mul_le_mul_of_nonneg_left (e4.trans (add_le_add hmono' le_rfl))
            (by linarith : (0 : ℝ) ≤ C3)
          nlinarith
      _ ≤ Cs * (Φ (k + 1) + E) := by
          rw [hCs]; nlinarith [mul_nonneg hC4 hΦk1, mul_nonneg (by linarith : (0:ℝ) ≤ C3) hΦk1]
  have hit := claim_high_bands_deleted_iter Φ Cs E hCs1 hE0 hE1 hΦ0 N hstep N 0 (by omega)
  have hstart : PMC.modelPP pc ρ γ ε Rf a a' ≤ Φ 0 :=
    (hstart0 a a' haa).trans
      (hmono 0 0 0 _ (Nat.zero_le _) (fun i hi => absurd hi (Nat.not_lt_zero _)))
  have hfin : Φ N ≤ PMC.termPP pc ρ s γ ε Rf := by
    have := hFν ν hνF K hK Rf ρ hFF ε N hN s hsOK hsINT
    simp only [hΦ, PH.hcPP, lt_irrefl, dif_neg, not_false_eq_true]
    exact this
  have hlift := claim_high_bands_deleted_lift _ _ hmod0 hmod2 hstart N Nmax hN
  have hGN : claim_high_bands_deleted_G Cs N ≤ GG := claim_high_bands_deleted_G_mono Cs hCs1 hN
  simp only [zero_add] at hit
  have hterm0 : 0 ≤ PMC.termPP pc ρ s γ ε Rf := (hΦ0 N).trans hfin
  calc PMC.modelPP pc ρ γ ε Rf a a' ^ 2 ^ Nmax ≤ 2 ^ (2 ^ Nmax) * Φ 0 ^ (2 ^ N) := hlift
    _ ≤ 2 ^ (2 ^ Nmax) * (claim_high_bands_deleted_G Cs N * (Φ N + E)) :=
        mul_le_mul_of_nonneg_left hit (by positivity)
    _ ≤ 2 ^ (2 ^ Nmax) * (GG * (PMC.termPP pc ρ s γ ε Rf + E)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul hGN (add_le_add hfin le_rfl) (add_nonneg (hΦ0 N) hE0) (by linarith)
    _ = 2 ^ (2 ^ Nmax) * GG * PMC.termPP pc ρ s γ ε Rf + 2 ^ (2 ^ Nmax) * GG * E := by
        ring

end

end H4P.HL.UR.DC.IntMCPD

#print axioms H4P.HL.UR.DC.IntMCPD.PH.lawKPP_nonneg
#print axioms H4P.HL.UR.DC.IntMCPD.PH.PhiPP_nonneg
#print axioms H4P.HL.UR.DC.IntMCPD.PH.modelPP_le
#print axioms H4P.HL.UR.DC.IntMCPD.highMCPP_of_parts
