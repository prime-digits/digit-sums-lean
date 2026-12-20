import DigitSums.H4P.HL.UR.CubeBox.IntMCSampling

/-!
# G4 (App. G plan): `HighMC` split along `H4.IntU.highU_of_parts`

Written check: `notes/duet/lean-E-1219/G3-CORNERS.md` (§6, and §2 addendum `C_P⁺`).

**Finding (G3-CORNERS §2 addendum, CHANGED).** The labels are `P(m x + ρ ι)` with `m < b`; at the
sample positions (`z ≤ 3X`) their values reach `|P(n)|` for `n ≤ 4bX`, i.e. up to
`b^{dν + C_P + d}`, while INT's bands stop at `dν + C_P` with `C_P` valid on `[0, 4X]` (`CPOK`).
So the family statements of §6 need `C_P` valid on `[0, 4bX]` (`CPOKM`, here a guard inside
`ForPU`); `CPOK b P C_P → CPOKM b P (C_P + d)` (`cpokM_of_cpok`), and the assembly
`mcIntU_of_claimsM` builds the bands with `C_P + d`. (`IntMC.HighMC` quantifies over every
`CPOK` value of `C_P`; it is superseded by `HighMCM`.)

Here:
* the family stage quantity of INT §6: `MC.delsP` (words of label `ι` deleted from copy `ω`),
  `MC.FdP`, `MC.lawKP`, `MC.innerP`, `MC.PhiP`, and the family schedule shape `MC.INTP`
  (for every copy and every label the words tile `[2A, dν + C_P)`);
* PROVED basics: `MC.lawKP_nonneg`, `MC.PhiP_nonneg`, `MC.modelMC_nonneg`, `MC.modelMC_le`;
* open nodes (closed `Prop`s, savings/`η` before `P`): `HSchedMC`, `HStartMonoMC` (start and
  monotonicity of the stage quantity: structural, port of `claim_high_bands_deleted_start/mono`),
  `HCauchyMC` (the guard/Cauchy stage), `HCancelMC` (the cancellation stage, (6) per label),
  `HFinishMC`;
* `highMCM_of_parts` (PROVED, port of `highU_of_parts`), `mcIntU_of_claimsM` (PROVED),
  `mcSingle_of_open` (PROVED): the eleven open family nodes give `MCSingle` (`d ≥ 3`).
-/

open Finset Polynomial

namespace H4P.HL.UR.DC.IntMC

open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.MultiCorner
open H4.Int H4.IntU
open scoped Classical

/-- `b^{dν + C_P}` bounds `|P|` on `[0, 4bX]` (the arguments `m z + ρ` of the labels). -/
def CPOKM (b : ℕ) (P : ℤ[X]) (CP : ℕ) : Prop :=
  ∀ ν : ℕ, ∀ n : ℤ, 0 ≤ n → n ≤ 4 * (b : ℤ) ^ (ν + 1) →
    |P.eval n| < (b : ℤ) ^ (P.natDegree * ν + CP)

theorem cpokM_of_cpok (b : ℕ) (P : ℤ[X]) (CP : ℕ) (h : CPOK b P CP) :
    CPOKM b P (CP + P.natDegree) := by
  intro ν n h0 h1
  have := h (ν + 1) n h0 h1
  have e : P.natDegree * (ν + 1) + CP = P.natDegree * ν + (CP + P.natDegree) := by ring
  rwa [e] at this

theorem cpok_add (b : ℕ) (hb : 1 ≤ b) (P : ℤ[X]) (CP e : ℕ) (h : CPOK b P CP) :
    CPOK b P (CP + e) := by
  intro ν n h0 h1
  refine lt_of_lt_of_le (h ν n h0 h1) ?_
  exact pow_le_pow_right₀ (by exact_mod_cast hb) (by omega)

namespace MC

variable (ct : Ctx) {q : ℕ} (m : ℕ) (ρ : (Fin q → Bool) → ℤ)

/-- the words of label `ι` deleted from copy `ω` by the first `kd` steps. -/
noncomputable def delsP {N : ℕ} (ms : MSched ct.H N q) (kd : ℕ) (ω : Fin N → Bool) (ι : Fin q → Bool) :
    Finset (ℕ × ℕ) :=
  (Finset.univ.filter fun i : Fin N => (i : ℕ) < kd ∧
      claim_high_bands_deleted_acts ct ms.s i ω ∧ ms.lab i = ι).image
    fun i => (ms.s.lo i, ms.s.hi i)

/-- the phase of copy `ω` after the deletions of the first `kd` steps: the family summand times,
for every label `ι`, `conj^{ε ι} e(-γ Σ_{deleted words of ι} s_b(word of P(m n + ρ ι)))`. -/
noncomputable def FdP {N : ℕ} (ms : MSched ct.H N q) (kd : ℕ) (ω : Fin N → Bool)
    (ε : (Fin q → Bool) → ℕ) (γ : ℝ) (Rp : ℝ[X]) (n : ℤ) : ℂ :=
  famF ct.b ct.P γ m ρ ε Rp n.toNat * ∏ ι : Fin q → Bool, conjPow (ε ι)
    (H4.Spec.e (-(γ * ∑ w ∈ delsP ct ms kd ω ι,
      (H4.Spec.sb ct.b (H4.word ct.b w.1 w.2 (ct.P.eval ((m : ℤ) * n + ρ ι))) : ℝ))))

/-- the law after `k` steps (draws of step `i` from (8) of its label). -/
noncomputable def lawKP {N : ℕ} (ms : MSched ct.H N q) (k : ℕ) (x : ℤ) (M : ℕ)
    (u : Fin ct.H → ℕ) (t t' : Fin N → ℕ) : ℝ :=
  jwP ct m ρ x M * (∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹) *
    ∏ i : Fin N, (if (i : ℕ) < k then
        (labCtx ct m ρ (ms.lab i)).dlaw (ms.s.band i) M (ms.s.hi i)
            (ct.cornerPos ms.s x M u t t' i) (t i) *
          (labCtx ct m ρ (ms.lab i)).dlaw (ms.s.band i) M (ms.s.hi i)
            (ct.cornerPos ms.s x M u t t' i) (t' i)
      else if t i = 0 ∧ t' i = 0 then 1 else 0)

/-- the inner rectangular mean over `u_h` (`h ≥ hc`) and `y` of the product over the copies. -/
noncomputable def innerP {N : ℕ} (ms : MSched ct.H N q) (k kd hc : ℕ) (ε : (Fin q → Bool) → ℕ)
    (γ : ℝ) (Rp : ℝ[X]) (x : ℤ) (M : ℕ) (u : Fin ct.H → ℕ) (t t' : Fin N → ℕ) : ℂ :=
  ((∏ h : Fin ct.H, (if hc ≤ (h : ℕ) then (ct.R h : ℂ) else 1)) * (ct.Y : ℂ))⁻¹ *
    ∑ u' ∈ ct.ubox.filter (fun u' => ∀ h : Fin ct.H, (h : ℕ) < hc → u' h = u h),
      ∑ y ∈ Finset.range ct.Y,
        ∏ ω ∈ Finset.univ.filter (fun ω : Fin N → Bool => ∀ i : Fin N, k ≤ (i : ℕ) → ω i = false),
          H4.cpow ω (FdP ct m ρ ms kd ω ε γ Rp (ct.zc ms.s x M u' t t' ω + (ct.Q : ℤ) * y))

/-- the family stage quantity. -/
noncomputable def PhiP {N : ℕ} (ms : MSched ct.H N q) (k kd hc : ℕ) (ε : (Fin q → Bool) → ℕ)
    (γ : ℝ) (Rp : ℝ[X]) : ℝ :=
  ∑ x ∈ Finset.Ico (ct.Xn : ℤ) (2 * ct.Xn), ∑ M ∈ ct.Mset, ∑ u ∈ ct.ubox, ∑ t ∈ ct.tbox ms.s,
    ∑ t' ∈ ct.tbox ms.s, lawKP ct m ρ ms k x M u t t' *
      ‖innerP ct m ρ ms k kd hc ε γ Rp x M u t t'‖

/-- the family schedule (§6 ¶4, G3-CORNERS §6): steps in increasing band order, word widths at
most `3 w_h`, and for every copy `ω` **and every label `ι`** the words of the steps of label
`ι` acting on `ω` tile `[2A, dν + C_P)`. -/
def INTP {N : ℕ} (ms : MSched ct.H N q) : Prop :=
  (∀ i j : Fin N, i ≤ j → ms.s.band i ≤ ms.s.band j) ∧
  (∀ i : Fin N, (ms.s.hi i : ℝ) - ms.s.lo i ≤ 3 * ct.wd (ms.s.band i)) ∧
  ∀ ω : Fin N → Bool, ∀ ι : Fin q → Bool,
    (∀ w ∈ delsP ct ms N ω ι, 2 * ct.A ≤ w.1 ∧ w.1 < w.2 ∧ w.2 ≤ ct.d * ct.ν + ct.pr.CP) ∧
    ∀ n : ℕ, 2 * ct.A ≤ n → n < ct.d * ct.ν + ct.pr.CP →
      ∃! w : ℕ × ℕ, w ∈ delsP ct ms N ω ι ∧ w.1 ≤ n ∧ n < w.2

theorem lawKP_nonneg {N : ℕ} (ms : MSched ct.H N q) (k : ℕ) (x : ℤ) (M : ℕ)
    (u : Fin ct.H → ℕ) (t t' : Fin N → ℕ) : 0 ≤ lawKP ct m ρ ms k x M u t t' := by
  unfold lawKP
  refine mul_nonneg (mul_nonneg (jwP_nonneg ct m ρ x M)
    (Finset.prod_nonneg fun _ _ => by positivity)) (Finset.prod_nonneg fun i _ => ?_)
  split_ifs
  · exact mul_nonneg (Ctx.dlaw_nonneg _ _ _ _ _ _) (Ctx.dlaw_nonneg _ _ _ _ _ _)
  · exact zero_le_one
  · exact le_rfl

theorem PhiP_nonneg {N : ℕ} (ms : MSched ct.H N q) (k kd hc : ℕ) (ε : (Fin q → Bool) → ℕ)
    (γ : ℝ) (Rp : ℝ[X]) : 0 ≤ PhiP ct m ρ ms k kd hc ε γ Rp := by
  unfold PhiP
  exact Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun M _ => Finset.sum_nonneg fun u _ =>
    Finset.sum_nonneg fun t _ => Finset.sum_nonneg fun t' _ =>
      mul_nonneg (lawKP_nonneg ct m ρ ms k x M u t t') (norm_nonneg _)

theorem modelMC_avg_le (ε : (Fin q → Bool) → ℕ) (γ : ℝ) (Rp : ℝ[X]) (x : ℕ) (M : ℕ) :
    ‖((∏ h : Fin ct.H, (ct.R h : ℂ)) * ct.Y)⁻¹ *
        ∑ u ∈ ct.ubox, ∑ y ∈ Finset.range ct.Y,
          famF ct.b ct.P γ m ρ ε Rp (ct.pos x M u y).toNat‖ ≤ 1 := by
  have hcard : ((ct.ubox.card * ct.Y : ℕ) : ℂ) = (∏ h : Fin ct.H, (ct.R h : ℂ)) * ct.Y := by
    rw [Ctx.ubox, Fintype.card_piFinset]; simp
  have hS : ‖∑ u ∈ ct.ubox, ∑ y ∈ Finset.range ct.Y,
      famF ct.b ct.P γ m ρ ε Rp (ct.pos x M u y).toNat‖ ≤ ((ct.ubox.card * ct.Y : ℕ) : ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun u _ => norm_sum_le _ _).trans (le_of_eq ?_)
    simp [norm_famF]
  rw [← hcard, norm_mul, norm_inv, Complex.norm_natCast]
  rcases Nat.eq_zero_or_pos (ct.ubox.card * ct.Y) with h0 | hpos
  · simp [h0]
  · calc ((ct.ubox.card * ct.Y : ℕ) : ℝ)⁻¹ * _
        ≤ ((ct.ubox.card * ct.Y : ℕ) : ℝ)⁻¹ * ((ct.ubox.card * ct.Y : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hS (by positivity)
      _ = 1 := inv_mul_cancel₀ (by positivity)

theorem modelMC_nonneg (ε : (Fin q → Bool) → ℕ) (γ : ℝ) (Rp : ℝ[X]) (a a' : ℕ) :
    0 ≤ modelMC ct m ρ ε γ Rp a a' := by
  unfold modelMC
  refine Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun M _ =>
    mul_nonneg (mul_nonneg (jwP_nonneg ct m ρ x M) ?_) (norm_nonneg _)
  split_ifs <;> norm_num

theorem modelMC_le (ε : (Fin q → Bool) → ℕ) (γ : ℝ) (Rp : ℝ[X]) (a a' : ℕ) :
    modelMC ct m ρ ε γ Rp a a'
      ≤ ∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ ct.Mset, jwP ct m ρ x M := by
  unfold modelMC
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun M _ => ?_
  have h0 := jwP_nonneg ct m ρ x M
  have h1 := modelMC_avg_le ct m ρ ε γ Rp x M
  have h2 := norm_nonneg (((∏ h : Fin ct.H, (ct.R h : ℂ)) * ct.Y)⁻¹ *
        ∑ u ∈ ct.ubox, ∑ y ∈ Finset.range ct.Y,
          famF ct.b ct.P γ m ρ ε Rp (ct.pos x M u y).toNat)
  split_ifs <;> nlinarith

end MC

/-! ### The open §6 nodes for the family (guard `CPOKM` inside `ForPU`) -/

/-- schedule existence with `Nmax` before `P` (every word × earlier path × label). OPEN. -/
def HSchedMC (b d q : ℕ) : Prop :=
  RegimeU d (fun pr => ∃ Nmax : ℕ, ForPU b d pr (fun P cts => CPOKM b P (cts 0).pr.CP →
    ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∃ N ≤ Nmax, ∃ ms : MSched (cts ν).H N q,
      (cts ν).SchedOK ms.s ∧ MC.INTP (cts ν) ms))

/-- start (`model ≤ Φ₀`) and monotonicity in the current band of the family stage quantity.
OPEN (structural: the proofs of `claim_high_bands_deleted_start`/`_mono` with `FdP`, `lawKP`). -/
def HStartMonoMC (b d : ℕ) (γ : ℝ) (q : ℕ) : Prop :=
  RegimeU d (fun pr => ForPU b d pr (fun _ cts => ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
    ∀ m : ℕ, ∀ ρ : (Fin q → Bool) → ℤ, ∀ ε : (Fin q → Bool) → ℕ, ∀ Rp : ℝ[X], ∀ N : ℕ,
    ∀ ms : MSched (cts ν).H N q,
      (∀ a a' : ℕ, b ^ ν ≤ a → a' ≤ 2 * b ^ ν →
        MC.modelMC (cts ν) m ρ ε γ Rp a a' ≤ MC.PhiP (cts ν) m ρ ms 0 0 0 ε γ Rp) ∧
      ∀ k kd hc hc' : ℕ, hc ≤ hc' → (∀ i : Fin N, (i : ℕ) < k → (ms.s.band i : ℕ) ≤ hc) →
        MC.PhiP (cts ν) m ρ ms k kd hc ε γ Rp ≤ MC.PhiP (cts ν) m ρ ms k kd hc' ε γ Rp))

/-- the §6 Cauchy stage (guards for every label) with the saving before `P`. OPEN. -/
def HCauchyMC (b d : ℕ) (γ : ℝ) (q : ℕ) : Prop :=
  RegimeU d (fun pr => ∀ Nmax : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ η : ℝ, 0 < η ∧
    ForPU b d pr (fun P cts => CPOKM b P (cts 0).pr.CP → ∃ C : ℝ, 1 ≤ C ∧
      ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ Rp : ℝ[X], ∀ m : ℕ, ∀ ρ : (Fin q → Bool) → ℤ,
      FamOK b ν η m ρ → ∀ ε : (Fin q → Bool) → ℕ, ∀ N ≤ Nmax, ∀ ms : MSched (cts ν).H N q,
        (cts ν).SchedOK ms.s → MC.INTP (cts ν) ms → ∀ k < N,
          MC.PhiP (cts ν) m ρ ms k k (claim_high_bands_deleted_hc (cts ν) ms.s k) ε γ Rp ^ 2
            ≤ C * MC.PhiP (cts ν) m ρ ms (k + 1) k
                (claim_high_bands_deleted_hc (cts ν) ms.s k) ε γ Rp
              + C * ((b : ℝ) ^ ν) ^ (-c)))

/-- the §6 cancellation stage ((6) for the step's label on the `S⁺` support) with the saving
before `P`. OPEN. -/
def HCancelMC (b d : ℕ) (γ : ℝ) (q : ℕ) : Prop :=
  RegimeU d (fun pr => ∀ Nmax : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ η : ℝ, 0 < η ∧
    ForPU b d pr (fun P cts => CPOKM b P (cts 0).pr.CP → ∃ C : ℝ, 0 ≤ C ∧
      ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ Rp : ℝ[X], ∀ m : ℕ, ∀ ρ : (Fin q → Bool) → ℤ,
      FamOK b ν η m ρ → ∀ ε : (Fin q → Bool) → ℕ, ∀ N ≤ Nmax, ∀ ms : MSched (cts ν).H N q,
        (cts ν).SchedOK ms.s → MC.INTP (cts ν) ms → ∀ k < N,
          MC.PhiP (cts ν) m ρ ms (k + 1) k (claim_high_bands_deleted_hc (cts ν) ms.s k) ε γ Rp
            ≤ MC.PhiP (cts ν) m ρ ms (k + 1) (k + 1)
                (claim_high_bands_deleted_hc (cts ν) ms.s k) ε γ Rp
              + C * ((b : ℝ) ^ ν) ^ (-c)))

/-- the §6 finish: after all steps only the digits below `2A` of every label remain. OPEN. -/
def HFinishMC (b d : ℕ) (γ : ℝ) (q : ℕ) : Prop :=
  RegimeU d (fun pr => ∃ η : ℝ, 0 < η ∧ ForPU b d pr (fun P cts => CPOKM b P (cts 0).pr.CP →
    ∀ Nmax : ℕ, ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ Rp : ℝ[X], ∀ m : ℕ, ∀ ρ : (Fin q → Bool) → ℤ,
      FamOK b ν η m ρ → ∀ ε : (Fin q → Bool) → ℕ, ∀ N ≤ Nmax, ∀ ms : MSched (cts ν).H N q,
        (cts ν).SchedOK ms.s → MC.INTP (cts ν) ms →
          MC.PhiP (cts ν) m ρ ms N N (cts ν).H ε γ Rp ≤ MC.termP (cts ν) m ρ ms ε γ Rp))

/-- `HighMC` with the `C_P⁺` guard (supersedes `IntMC.HighMC`). -/
def HighMCM (b d : ℕ) (γ : ℝ) (D q : ℕ) : Prop :=
  RegimeU d (fun pr => ∃ p : ℕ, 1 ≤ p ∧ ∃ Nmax : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ η : ℝ, 0 < η ∧
    ForPU b d pr (fun P cts => CPOKM b P (cts 0).pr.CP → ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ,
      ∀ ν, ν0 ≤ ν → ∀ a a' : ℕ, b ^ ν ≤ a → a' ≤ 2 * b ^ ν → ∀ Rp : ℝ[X], Rp.natDegree ≤ D →
      ∀ m : ℕ, ∀ ρ : (Fin q → Bool) → ℤ, FamOK b ν η m ρ → ∀ ε : (Fin q → Bool) → ℕ,
        ∃ N ≤ Nmax, ∃ ms : MSched (cts ν).H N q, (cts ν).SchedOK ms.s ∧
          (MC.modelMC (cts ν) m ρ ε γ Rp a a') ^ p
            ≤ C * MC.termP (cts ν) m ρ ms ε γ Rp + C * ((b : ℝ) ^ ν) ^ (-c)))

set_option maxHeartbeats 2000000 in
/-- **PROVED** (conditional on the five §6 family nodes and `MassMC`): `HighMCM` (the proof of
`highU_of_parts`, with `p = 2^Nmax`). -/
theorem highMCM_of_parts (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (γ : ℝ) (D q : ℕ)
    (hSU : HSchedMC b d q) (hSM : HStartMonoMC b d γ q) (hMa : MassMC b d q)
    (hCU : HCauchyMC b d γ q) (hNU : HCancelMC b d γ q) (hFU : HFinishMC b d γ q) :
    HighMCM b d γ D q := by
  have H := regimeU_and hSU (regimeU_and hSM (regimeU_and hMa
    (regimeU_and hCU (regimeU_and hNU hFU))))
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

/-- **Middle-layer assembly with `C_P⁺ = C_P + d`** (PROVED): `SamplingMC`, `HighMCM`,
`LowMC` give `MCIntU`. -/
theorem mcIntU_of_claimsM (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (γ : ℝ) (D q : ℕ)
    (hS : SamplingMC b d γ D q) (hH : HighMCM b d γ D q) (hL : LowMC b d γ D q) :
    MCIntU b d γ D q := by
  obtain ⟨m, E, hE⟩ := claim_haight_exists d (by omega)
  obtain ⟨a0, ha1, ha2, c0, hc0, l', hs⟩ := claim_separation_exists d hd m E hE
  obtain ⟨pr, ⟨⟨c1, hc1, ηS, hηS, FS⟩, ⟨p, hp, Nmax, c2, hc2, ηH, hηH, FH⟩, FL⟩, hm, hEE, ha0, hk⟩ :=
    regimeU_pick (regimeU_and hS (regimeU_and hH hL)) m E hE a0 c0 l' ha1 ha2 hc0 hs
  obtain ⟨c3, hc3, ηL, hηL, FL'⟩ := FL Nmax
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
    rw [ha0, hPd]; exact ha1
  have ha2' : (withCP pr CP).a0 ≤ 2 * lam P.natDegree := by
    show pr.a0 ≤ 2 * lam P.natDegree
    rw [ha0, hPd]; exact ha2
  obtain ⟨ν1, bands, hbands⟩ := claim_bands_exist b hb P hd' (withCP pr CP) hE' ha1' ha2' hk
  obtain ⟨C1, hC1, ν01, hS'⟩ := FS P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨C2, hC2, ν02, hH'⟩ := FH P hPd hlead CP hCP ν1 bands hbands hCPM
  obtain ⟨C3, hC3, ν03, hL'⟩ := FL' P hPd hlead CP hCP ν1 bands hbands
  refine ⟨4 * (C2 * C3 + C2) ^ ((p : ℝ)⁻¹) + C1, max ν01 (max ν02 ν03), ?_⟩
  intro ν hν a a' ha ha' R hR mm hm1 hm2 ρ hρ hρb ε
  have hν1 : ν01 ≤ ν := le_trans (le_max_left _ _) hν
  have hν2 : ν02 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν
  have hν3 : ν03 ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hν
  have hX : (1 : ℝ) ≤ (b : ℝ) ^ ν := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ b))
  have hF : FamOK b ν η mm ρ := ⟨hm1, hm2, hρ, hρb⟩
  have hFS : FamOK b ν ηS mm ρ := famOK_mono (by omega) (min_le_left _ _) hF
  have hFH : FamOK b ν ηH mm ρ :=
    famOK_mono (by omega) ((min_le_right _ _).trans (min_le_left _ _)) hF
  have hFL : FamOK b ν ηL mm ρ :=
    famOK_mono (by omega) ((min_le_right _ _).trans (min_le_right _ _)) hF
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

/-- **G4 assembly** (PROVED): the eleven open family nodes give `MCSingle` for every `P` of
degree `d ≥ 3`, with `u₀`, the saving and the offset exponent before `P`. -/
theorem mcSingle_of_open (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (γ : ℝ)
    (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (q : ℕ)
    (hMa : MassMC b d q) (hSt : StabilityMC b d q)
    (hSch : HSchedMC b d q) (hSM : HStartMonoMC b d γ q) (hCa : HCauchyMC b d γ q)
    (hCn : HCancelMC b d γ q) (hFi : HFinishMC b d γ q)
    (h9 : Eq9MC b d q) (hbd : BlockDelMC b hb d γ 1 q) :
    ∃ u₀ : ℝ, 0 < u₀ ∧ ∃ c : ℝ, 0 < c ∧ ∃ η : ℝ, 0 < η ∧
      ∀ P : ℤ[X], P.natDegree = d → 0 < P.leadingCoeff → MCSingle b P γ q u₀ c η :=
  mcSingle_of_mcInt b hb d γ q
    (mcIntU_of_claimsM b hb d hd γ 1 q (samplingMC_of_parts b hb d hd γ 1 q hMa hSt)
      (highMCM_of_parts b hb d γ 1 q hSch hSM hMa hCa hCn hFi)
      (lowMC_of_parts b hb d hd γ hγ 1 q h9 hbd (lawMassMC_of_mass b hb d q hMa)))

end H4P.HL.UR.DC.IntMC

#print axioms H4P.HL.UR.DC.IntMC.cpokM_of_cpok
#print axioms H4P.HL.UR.DC.IntMC.cpok_add
#print axioms H4P.HL.UR.DC.IntMC.MC.lawKP_nonneg
#print axioms H4P.HL.UR.DC.IntMC.MC.PhiP_nonneg
#print axioms H4P.HL.UR.DC.IntMC.MC.modelMC_avg_le
#print axioms H4P.HL.UR.DC.IntMC.MC.modelMC_nonneg
#print axioms H4P.HL.UR.DC.IntMC.MC.modelMC_le
#print axioms H4P.HL.UR.DC.IntMC.highMCM_of_parts
#print axioms H4P.HL.UR.DC.IntMC.mcIntU_of_claimsM
#print axioms H4P.HL.UR.DC.IntMC.mcSingle_of_open
