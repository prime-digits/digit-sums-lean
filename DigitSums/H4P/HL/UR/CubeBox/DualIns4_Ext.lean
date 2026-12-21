import DigitSums.H4P.HL.UR.CubeBox.DualIns4_High

/-!
# DualIns4 (N6b applied): the weighted terminal from the dual-free extended `(N + r)`-cube terminal

At the `q = 0` terminal the carried factor is the dual product `∏_ω 𝒞^{|ω|} W(zc ω + Q y)`
(`W = dualW`, a `Bool`-indexed dual product, `dualW_eq_dualProdI`).  `term_dual_elim` removes it
with `r` unrestricted `y`-shift steps, per sample, uniformly in `M, g₁, g₂`; the law average is
then controlled by the law mass (`LawMassMCPQ`, PROVED) and `T ≤ δ + T^m / δ^{m-1}`.

Here (no `sorry`):
* `tmeanExt`, `termExtQ0` (the DUAL-FREE terminal of the `(N + r)`-cube: Fejér `r`-cube in `y`,
  steps `Q σ_j`, `σ ∈ (-J, J)^r`, of the low-digit terminal product);
* `ExtDualQ0` (OPEN, dual-free, `M`-free): `termExtQ0 ≤ C X^{-c}` for some `1 ≤ J ≤ Y`;
* **`tmean_dw_pow_le`**: per sample, `tmean_dw^{2^r} ≤ 2^{2^r} · tmeanExt` (uniform in `M, g`);
* **`lowDualQ0_of_ext`**: `ExtDualQ0 → LowDualQ0`;
* **`deg2DualPairGe3_of_ext`** and the rows `ur_uniform_holds_of_ext`,
  `prime_tuples_holds_of_ext`, `dual_insert_holds_of_ext` from `ExtDualQ0All`.

What remains (N6c): `ExtDualQ0All`.  It is NOT an instance of the public core `BCorePQU`: per
fixed `σ` the `r` new directions are `y`-translates of the corners, their abstract slopes agree
with the zero corner's modulo the block modulus, and the identity-line clause of
`claimPQ_block_deletion_T9` fails at the corners `(0, ω')`, `ω' ≠ 0` (the glued situation of
IntMCPQ9_Glued).  The resonant terms carry a linear phase in `σ` whose frequency obeys the first
`T9` clause, so the Fejér average over `σ` kills them (`DualIns4_Fejer.fejer_phase_le`); the core
argument (`BDeletePQU`/`BUniformPQU`) has to be redone with these averaged glued directions.
Toy numerics: `d1220-scripts/dualins4_ext_check.py` (non-degenerate part decays, no falsification).
-/

open Finset Polynomial
open scoped Classical
set_option linter.unusedVariables false

namespace H4P.HL.UR.DC.DualIns4

open H4P.HL.UR.DC.MultiCorner H4P.HL.UR.DC.IntMC H4P.HL.UR.DC.IntMCP
open H4P.HL.UR.DC.IntMCPQ
open H4 H4.Int H4.IntP H4.IntPU H4.IntPQ H4.IntPQU
open H4P.SpecHL (dualFn conjPow cubeWeight)
open H4P.HL.UR (fejerWeight cubeProdZ)

noncomputable section

theorem dualW_eq_dualProdI (r M : ℕ) [NeZero M] (g₁ g₂ : ZMod M → ℂ) (k1 k2 : ℕ) (n : ℤ) :
    dualW r M g₁ g₂ k1 k2 n
      = dualProdI (ι := Bool) r M (fun i => if i then g₂ else g₁) (fun i => if i then 1 else 0)
          (fun _ => 0) (fun i => if i then (k2 : ZMod M) else (k1 : ZMod M)) n := by
  unfold dualW dualProdI
  rw [Fintype.prod_bool]
  simp only [ite_true, Bool.false_eq_true, ite_false, zero_add]
  have h0 : ∀ z : ℂ, conjPow 0 z = z := fun z => by unfold conjPow; simp
  have h1 : ∀ z : ℂ, conjPow 1 z = starRingEnd ℂ z := fun z => by unfold conjPow; simp
  rw [h0, h1]
  ring

theorem FlowF_dw_twW (pc : PCtx) {q : ℕ} (ρ : (Fin q → Bool) → ℤ) (γ : ℝ)
    (ε : (Fin q → Bool) → ℕ) (Rf : ℕ → ℕ → ℝ[X]) (W : ℕ → ℕ → ℤ → ℂ)
    (hW : ∀ k1 k2 n, ‖W k1 k2 n‖ ≤ 1) (k1 k2 : ℕ) (n : ℤ) :
    PMC.FlowF_dw pc ρ γ ε (twW Rf W k1 k2) k1 k2 n
      = PMC.FlowF pc ρ γ ε (Rf k1 k2) k1 k2 n * W k1 k2 n := by
  unfold PMC.FlowF_dw PMC.FlowF
  rw [twU_of_le _ (fun m => norm_twW_le Rf W hW k1 k2 m)]
  unfold twW
  ring

/-- the dual-free extended terminal mean of one sample. -/
def tmeanExt (pc : PCtx) {N : ℕ} (s : PMSched pc.H N 0) (γ : ℝ) (Rp : ℝ[X]) (r J : ℕ) (x : ℤ)
    (M k1 k2 : ℕ) (u : Fin pc.H → ℕ) (t t' : Fin N → ℕ) : ℝ :=
  ∑ σ ∈ Fintype.piFinset (fun _ : Fin r => Ioo (-(J : ℤ)) J),
    (∏ j : Fin r, fejerWeight J (σ j)) *
      ‖((pc.base.Y : ℂ))⁻¹ * ∑ y ∈ Ico (0 : ℤ) pc.base.Y,
        cubeProdZ (termA N (fun ω => pc.base.zc s.toSched x M u t t' ω) (pc.base.Q : ℤ)
          (PMC.FlowF pc (fun _ : Fin 0 → Bool => (0 : ℤ)) γ (fun _ => 0) Rp k1 k2) pc.base.Y)
          y σ‖

theorem tmeanExt_nonneg (pc : PCtx) {N : ℕ} (s : PMSched pc.H N 0) (γ : ℝ) (Rp : ℝ[X])
    (r J : ℕ) (x : ℤ) (M k1 k2 : ℕ) (u : Fin pc.H → ℕ) (t t' : Fin N → ℕ) :
    0 ≤ tmeanExt pc s γ Rp r J x M k1 k2 u t t' := by
  unfold tmeanExt
  exact Finset.sum_nonneg fun σ _ => mul_nonneg
    (Finset.prod_nonneg fun j _ => fejerWeight_nonneg J (σ j)) (norm_nonneg _)

/-- the dual-free extended terminal quantity (law-averaged). -/
def termExtQ0 (pc : PCtx) {N : ℕ} (s : PMSched pc.H N 0) (γ : ℝ) (Rf : ℕ → ℕ → ℝ[X])
    (r J : ℕ) : ℝ :=
  ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ pc.xret, ∑ M ∈ Q2.Mset pc, ∑ u ∈ pc.base.ubox,
    ∑ t ∈ PMC.tboxPP pc s, ∑ t' ∈ PMC.tboxPP pc s,
      PMCQ.lawWPPQ pc (fun _ : Fin 0 → Bool => (0 : ℤ)) s x M k1 k2 u t t' *
        tmeanExt pc s γ (Rf k1 k2) r J x M k1 k2 u t t'

/-- **OPEN (N6c, dual-free and `M`-free)**: the terminal of the `(N + r)`-cube (the `N` schedule
directions and `r` unrestricted `y`-shift directions `Q σ_j`, Fejér weights) is power-small for
some Fejér scale `1 ≤ J ≤ Y`. -/
def ExtDualQ0 (b : ℕ) (γ : ℝ) (D r : ℕ) (u : ℝ) : Prop :=
  PRegimeQU 2 (fun pp => ∀ Nmax : ℕ, ∃ c : ℝ, 0 < c ∧ ForPPU b 2 u pp (fun P pcs =>
    ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b u ν K →
      ∀ Rf : ℕ → ℕ → ℝ[X], (∀ k1 k2, (Rf k1 k2).natDegree ≤ D) →
      ∀ N ≤ Nmax, ∀ s : PMSched (pcs ν K).H N 0, PMC.SchedOKPP (pcs ν K) s →
        ∃ J : ℕ, 1 ≤ J ∧ J ≤ (pcs ν K).base.Y ∧
          termExtQ0 (pcs ν K) s γ Rf r J ≤ C * ((b : ℝ) ^ ν) ^ (-c)))

/-- **OPEN**: `ExtDualQ0` for every admissible `(b, γ, D, r ≥ 3, u > 0)`. -/
def ExtDualQ0All : Prop :=
  ∀ b : ℕ, 2 ≤ b → ∀ γ : ℝ, (∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) → ∀ D r : ℕ, 3 ≤ r →
    ∀ u : ℝ, 0 < u → ExtDualQ0 b γ D r u

set_option maxHeartbeats 4000000 in
/-- **PROVED (N6b at the real terminal)**: per sample, uniformly in `M, g₁, g₂`,
`tmean_dw^{2^r} ≤ 2^{2^r} tmeanExt` for every Fejér scale `1 ≤ J ≤ Y`. -/
theorem tmean_dw_pow_le (pc : PCtx) {N : ℕ} (s : PMSched pc.H N 0) (γ : ℝ)
    (Rf : ℕ → ℕ → ℝ[X]) (r M : ℕ) [NeZero M] (g₁ g₂ : ZMod M → ℂ) (hg₁ : ∀ x, ‖g₁ x‖ ≤ 1)
    (hg₂ : ∀ x, ‖g₂ x‖ ≤ 1) (J : ℕ) (hJ : 1 ≤ J) (hJY : J ≤ pc.base.Y) (x : ℤ) (M' k1 k2 : ℕ)
    (u : Fin pc.H → ℕ) (t t' : Fin N → ℕ) :
    (PMC.tmeanPP_dw pc (fun _ : Fin 0 → Bool => (0 : ℤ)) s γ (fun _ => 0)
        (twW Rf (dualW r M g₁ g₂) k1 k2) x M' k1 k2 u t t') ^ (2 ^ r)
      ≤ 2 ^ (2 ^ r) * tmeanExt pc s γ (Rf k1 k2) r J x M' k1 k2 u t t' := by
  have hW : ∀ k1 k2 n, ‖dualW r M g₁ g₂ k1 k2 n‖ ≤ 1 :=
    fun k1 k2 n => norm_dualW_le r M g₁ g₂ hg₁ hg₂ k1 k2 n
  have hY : 1 ≤ pc.base.Y := le_trans hJ hJY
  set F : ℤ → ℂ := PMC.FlowF pc (fun _ : Fin 0 → Bool => (0 : ℤ)) γ (fun _ => 0) (Rf k1 k2) k1 k2
    with hFdef
  set z : (Fin N → Bool) → ℤ := fun ω => pc.base.zc s.toSched x M' u t t' ω with hz
  set Qz : ℤ := (pc.base.Q : ℤ) with hQz
  have hF : ∀ n, PMC.FlowF_dw pc (fun _ : Fin 0 → Bool => (0 : ℤ)) γ (fun _ => 0)
      (twW Rf (dualW r M g₁ g₂) k1 k2) k1 k2 n
      = F n * dualProdI (ι := Bool) r M (fun i => if i then g₂ else g₁)
          (fun i => if i then 1 else 0) (fun _ => 0)
          (fun i => if i then (k2 : ZMod M) else (k1 : ZMod M)) n := by
    intro n
    rw [FlowF_dw_twW pc _ γ _ Rf _ hW, dualW_eq_dualProdI]
  have heq : PMC.tmeanPP_dw pc (fun _ : Fin 0 → Bool => (0 : ℤ)) s γ (fun _ => 0)
        (twW Rf (dualW r M g₁ g₂) k1 k2) x M' k1 k2 u t t'
      = ‖((pc.base.Y : ℂ))⁻¹ * ∑ y ∈ Ico (0 : ℤ) pc.base.Y, ∏ ω : Fin N → Bool,
          H4.cpow ω (F (z ω + Qz * y) * dualProdI (ι := Bool) r M
            (fun i => if i then g₂ else g₁) (fun i => if i then 1 else 0) (fun _ => 0)
            (fun i => if i then (k2 : ZMod M) else (k1 : ZMod M)) (z ω + Qz * y))‖ := by
    unfold PMC.tmeanPP_dw
    congr 2
    refine Finset.sum_nbij' (fun y : ℕ => (y : ℤ)) (fun y : ℤ => y.toNat) ?_ ?_ ?_ ?_ ?_
    · intro y hy
      simp only [Finset.mem_range, Finset.mem_Ico] at hy ⊢
      omega
    · intro y hy
      simp only [Finset.mem_range, Finset.mem_Ico] at hy ⊢
      omega
    · intro y hy; simp
    · intro y hy
      simp only [Finset.mem_Ico] at hy
      exact Int.toNat_of_nonneg hy.1
    · intro y hy
      exact Finset.prod_congr rfl fun ω _ => by rw [hF]
  rw [heq]
  have hel := term_dual_elim r M (ι := Bool) (fun i => if i then g₂ else g₁)
    (fun i x => by cases i <;> simp [hg₁, hg₂]) (fun i => if i then 1 else 0) (fun _ => 0)
    (fun i => if i then (k2 : ZMod M) else (k1 : ZMod M)) N z Qz F pc.base.Y J hY hJ
  refine hel.trans ?_
  have hY0 : (0 : ℝ) < pc.base.Y := by exact_mod_cast hY
  have hbase0 : 0 ≤ 1 + ((J : ℝ) - 1) / (pc.base.Y : ℝ) := by
    have : (1 : ℝ) ≤ J := by exact_mod_cast hJ
    have : 0 ≤ ((J : ℝ) - 1) / (pc.base.Y : ℝ) := div_nonneg (by linarith) hY0.le
    linarith
  have hbase : 1 + ((J : ℝ) - 1) / (pc.base.Y : ℝ) ≤ 2 := by
    have hJY' : (J : ℝ) ≤ pc.base.Y := by exact_mod_cast hJY
    have : ((J : ℝ) - 1) / (pc.base.Y : ℝ) ≤ 1 := by
      rw [div_le_one hY0]; linarith
    linarith
  have hfac : (1 + ((J : ℝ) - 1) / (pc.base.Y : ℝ)) ^ (2 ^ r - 1) ≤ 2 ^ (2 ^ r) :=
    calc (1 + ((J : ℝ) - 1) / (pc.base.Y : ℝ)) ^ (2 ^ r - 1) ≤ 2 ^ (2 ^ r - 1) :=
          pow_le_pow_left₀ hbase0 hbase _
      _ ≤ 2 ^ (2 ^ r) := pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
  have hE := tmeanExt_nonneg pc s γ (Rf k1 k2) r J x M' k1 k2 u t t'
  unfold tmeanExt at hE ⊢
  exact mul_le_mul_of_nonneg_right hfac hE

/-- `T ≤ δ + T^m / δ^(m-1)` for `T ≥ 0`, `δ > 0`, `m ≥ 1`. -/
theorem le_delta_add (T δ : ℝ) (hT : 0 ≤ T) (hδ : 0 < δ) (m : ℕ) (hm : 1 ≤ m) :
    T ≤ δ + T ^ m / δ ^ (m - 1) := by
  have hδm : 0 < δ ^ (m - 1) := pow_pos hδ _
  rcases le_or_gt T δ with h | h
  · have : 0 ≤ T ^ m / δ ^ (m - 1) := div_nonneg (pow_nonneg hT m) hδm.le
    linarith
  · have h1 : δ ^ (m - 1) ≤ T ^ (m - 1) := pow_le_pow_left₀ hδ.le h.le _
    have h2 : T * δ ^ (m - 1) ≤ T ^ m := by
      calc T * δ ^ (m - 1) ≤ T * T ^ (m - 1) := mul_le_mul_of_nonneg_left h1 hT
        _ = T ^ m := by rw [← pow_succ']; congr 1; omega
    have h3 : T ≤ T ^ m / δ ^ (m - 1) := by rw [le_div_iff₀ hδm]; exact h2
    linarith [hδ.le]

set_option maxHeartbeats 8000000 in
/-- **PROVED**: `ExtDualQ0 → LowDualQ0` (per-sample elimination `tmean_dw_pow_le`, law mass
`LawMassMCPQ`, and `T ≤ δ + T^m/δ^{m-1}` with `δ = X^{-c/m}`, `m = 2^r`). -/
theorem lowDualQ0_of_ext (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (D r : ℕ) (u : ℝ) (hu : 0 < u)
    (hE : ExtDualQ0 b γ D r u) : LowDualQ0 b γ D r u := by
  have hLM : LawMassMCPQ b 0 u :=
    lawMassMCPQ_of_mass b hb 0 u (massMCPQ_of_marg b 0 u (margMCPQ_holds b hb 0 u hu))
  refine pregimeQU_mono (pregimeQU_and hE hLM) ?_
  rintro pp ⟨FE, η, hη, FM⟩ Nmax
  obtain ⟨c, hc, FE'⟩ := FE Nmax
  set m : ℕ := 2 ^ r with hmdef
  have hm1 : 1 ≤ m := Nat.one_le_two_pow
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  refine ⟨c / m, div_pos hc hm0, ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨C, hC, ν0, H⟩ := FE' P hPd hlead CP hCP ν1 bands hbands
  have FM' := FM P hPd hlead CP hCP ν1 bands hbands Nmax
  obtain ⟨ν0', HM⟩ := FM'
  refine ⟨2 + 2 ^ m * C, by positivity, max ν0 ν0', ?_⟩
  intro ν hν K hK Rf hRf M _ g₁ g₂ hg₁ hg₂ N hN s hs
  have hν0 : ν0 ≤ ν := le_trans (le_max_left _ _) hν
  have hν0' : ν0' ≤ ν := le_trans (le_max_right _ _) hν
  obtain ⟨J, hJ1, hJY, hExt⟩ := H ν hν0 K hK Rf hRf N hN s hs
  have hinj : Function.Injective (fun _ : Fin 0 → Bool => (0 : ℤ)) :=
    fun ω ω' _ => Subsingleton.elim ω ω'
  have hρ : FamOKP b ν η (fun _ : Fin 0 → Bool => (0 : ℤ)) :=
    ⟨hinj, fun ω => by simp; positivity⟩
  have hmass := HM ν hν0' K hK (fun _ => 0) hρ N hN s hs
  set pc : PCtx := ⟨b, P, (pwithCP pp CP).at b ν K, ν, K, bands ν K⟩ with hpc
  set X : ℝ := (b : ℝ) ^ ν with hXdef
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
  have hX : (1 : ℝ) ≤ X := one_le_pow₀ hb1
  have hX0 : (0 : ℝ) < X := by linarith
  set δ : ℝ := X ^ (-(c / m)) with hδdef
  have hδ : 0 < δ := Real.rpow_pos_of_pos hX0 _
  set κ : ℝ := 2 ^ m / δ ^ (m - 1) with hκdef
  have hκ : 0 ≤ κ := by positivity
  set ρ0 : (Fin 0 → Bool) → ℤ := fun _ => 0 with hρ0
  set Wt := twW Rf (dualW r M g₁ g₂) with hWt
  have hpt : ∀ k1 k2 (x : ℤ) (M' : ℕ) (uu : Fin pc.H → ℕ) (tt tt' : Fin N → ℕ),
      PMCQ.lawWPPQ pc ρ0 s x M' k1 k2 uu tt tt' *
          PMC.tmeanPP_dw pc ρ0 s γ (fun _ => 0) (Wt k1 k2) x M' k1 k2 uu tt tt'
        ≤ δ * PMCQ.lawWPPQ pc ρ0 s x M' k1 k2 uu tt tt'
          + κ * (PMCQ.lawWPPQ pc ρ0 s x M' k1 k2 uu tt tt' *
              tmeanExt pc s γ (Rf k1 k2) r J x M' k1 k2 uu tt tt') := by
    intro k1 k2 x M' uu tt tt'
    have hL := PMCQ.lawWPPQ_nonneg pc ρ0 s x M' k1 k2 uu tt tt'
    set T := PMC.tmeanPP_dw pc ρ0 s γ (fun _ => 0) (Wt k1 k2) x M' k1 k2 uu tt tt' with hT
    have hT0 : 0 ≤ T := by rw [hT]; unfold PMC.tmeanPP_dw; exact norm_nonneg _
    have h1 := le_delta_add T δ hT0 hδ m hm1
    have h2 : T ^ m ≤ 2 ^ m * tmeanExt pc s γ (Rf k1 k2) r J x M' k1 k2 uu tt tt' :=
      tmean_dw_pow_le pc s γ Rf r M g₁ g₂ hg₁ hg₂ J hJ1 hJY x M' k1 k2 uu tt tt'
    have h3 : T ≤ δ + κ * tmeanExt pc s γ (Rf k1 k2) r J x M' k1 k2 uu tt tt' := by
      refine h1.trans (add_le_add le_rfl ?_)
      rw [hκdef, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right h2 (pow_pos hδ _).le
    calc _ ≤ PMCQ.lawWPPQ pc ρ0 s x M' k1 k2 uu tt tt' *
          (δ + κ * tmeanExt pc s γ (Rf k1 k2) r J x M' k1 k2 uu tt tt') :=
          mul_le_mul_of_nonneg_left h3 hL
      _ = _ := by ring
  have hsum : PMCQ.termPPQ_dw pc ρ0 s γ (fun _ => 0) Wt
      ≤ δ * PMCQ.lawMassPPQ pc ρ0 s + κ * termExtQ0 pc s γ Rf r J := by
    unfold PMCQ.termPPQ_dw PMCQ.lawMassPPQ termExtQ0
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun k1 _ => Finset.sum_le_sum fun k2 _ =>
      Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun M' _ => Finset.sum_le_sum fun uu _ =>
        Finset.sum_le_sum fun tt _ => Finset.sum_le_sum fun tt' _ => hpt k1 k2 x M' uu tt tt'
  have hκX : κ * X ^ (-c) = 2 ^ m * X ^ (-(c / m)) := by
    have hpow : δ ^ (m - 1) = X ^ (-(c / m) * ((m - 1 : ℕ) : ℝ)) := by
      rw [hδdef, ← Real.rpow_natCast, ← Real.rpow_mul hX0.le]
    have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      rw [Nat.cast_sub hm1]; simp
    rw [hκdef, hpow, hcast, div_mul_eq_mul_div, mul_div_assoc, ← Real.rpow_sub hX0]
    congr 2
    field_simp
    ring
  calc PMCQ.termPPQ_dw pc ρ0 s γ (fun _ => 0) Wt
      ≤ δ * PMCQ.lawMassPPQ pc ρ0 s + κ * termExtQ0 pc s γ Rf r J := hsum
    _ ≤ δ * 2 + κ * (C * X ^ (-c)) :=
        add_le_add (mul_le_mul_of_nonneg_left hmass hδ.le) (mul_le_mul_of_nonneg_left hExt hκ)
    _ = 2 * X ^ (-(c / m)) + C * (κ * X ^ (-c)) := by rw [hδdef]; ring
    _ = (2 + 2 ^ m * C) * X ^ (-(c / m)) := by rw [hκX]; ring

/-- **PROVED**: `Deg2DualPairGe3` from the dual-free extended-terminal node `ExtDualQ0All`. -/
theorem deg2DualPairGe3_of_ext (h : ExtDualQ0All) : DualIns3.Deg2DualPairGe3 :=
  deg2DualPairGe3_of_low fun b hb γ hγ D r hr u hu =>
    lowDualQ0_of_ext b hb γ D r u hu (h b hb γ hγ D r hr u hu)

/-- **Row 1.3 / 1.4: `thm:ur-uniform`** (frozen spec) from `ExtDualQ0All`. -/
theorem ur_uniform_holds_of_ext (h : ExtDualQ0All) : type_of% @H4P.SpecHL.ur_uniform :=
  DualIns3.ur_uniform_holds_or_reduced3 (deg2DualPairGe3_of_ext h)

/-- **Row 4.1: `cor:prime-tuples`** (frozen spec) from `ExtDualQ0All` and [KKL26]. -/
theorem prime_tuples_holds_of_ext (h : ExtDualQ0All) (hKKL : H4P.HL.UR.KKL26_PolyPET) :
    type_of% @H4P.SpecHL.prime_tuples :=
  DualIns3.prime_tuples_holds_or_reduced3 (deg2DualPairGe3_of_ext h) hKKL

/-- **`lem:dual-insert`** (`DualBoxInput`) from `ExtDualQ0All`. -/
theorem dual_insert_holds_of_ext (h : ExtDualQ0All) : DualBoxInput :=
  DualIns3.dual_insert_holds_or_reduced3 (deg2DualPairGe3_of_ext h)

end

end H4P.HL.UR.DC.DualIns4

#print axioms H4P.HL.UR.DC.DualIns4.tmean_dw_pow_le
#print axioms H4P.HL.UR.DC.DualIns4.lowDualQ0_of_ext
#print axioms H4P.HL.UR.DC.DualIns4.deg2DualPairGe3_of_ext
#print axioms H4P.HL.UR.DC.DualIns4.ur_uniform_holds_of_ext
#print axioms H4P.HL.UR.DC.DualIns4.prime_tuples_holds_of_ext
#print axioms H4P.HL.UR.DC.DualIns4.dual_insert_holds_of_ext
