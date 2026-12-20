import DigitSums.H4.IntQUniformD
import DigitSums.H4.IntQUniformSingle
import DigitSums.H4.IntQC_eq9

/-!
# G2 for degree 2: §7 (eq. (9)) assembly in uniform form, and the quadratic theorem

Port of the assembly part of `IntQC_eq9.lean` (`eq9_bnd_max`, `eq9_bnd_mono`, `eq9_easy`,
`eq9_single`, `eq9_dist`, `eq9_mixed_same`, `eq9_proof`), following the `d ≥ 3` uniform port in
`H4.IntU` (`eq9_bnd_maxU`, …, `eq9U_of_parts`): `θ`, `ℓ1`, `ℓ0` and the saving before `P`.
OPEN (closed `def Prop`s): `Eq9BaseQUd` (`eq9_base`), `Eq9SinglePathQUd` (`eq9_single_path`),
`Eq9MixedPathQUd` (`eq9_mixed_path`, through `eq9_dlaw_unif`, `eq9_mixed_harm`, `claimQ_eq5quad`).
-/

open Finset Polynomial
open scoped Classical

namespace H4.IntQU

open H4.Int
open H4.IntQ
open H4.IntU (withCP ForPU)

noncomputable section

/-- `claimQ_eq9` (failing samples), uniform form, degree variable `d`. -/
def Eq9QUd (b d : ℕ) : Prop :=
  RegimeQU d (fun pr => ∃ ℓ0 : ℝ, 0 < ℓ0 ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ0 → ∀ Nmax : ℕ, ∃ c : ℝ, 0 < c ∧
    ForPU b d pr (fun _ cts => ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
      ∀ N ≤ Nmax, ∀ s : Sched (cts ν).H N, (cts ν).SchedOK s →
        C2.failMass (cts ν) s ℓ ≤ C * ((b : ℝ) ^ ν) ^ (-c)))

/-- `eq9_Bnd`, uniform form: `θ` and `ℓ1` before `P`. -/
def Eq9BndQUd (b d : ℕ)
    (F : (ct : Ctx) → ℝ → (N : ℕ) → Sched ct.H N → ℤ → ℤ → ℕ → (Fin N → Bool) → ℝ) : Prop :=
  RegimeQU d (fun pr => ∃ θ : ℝ, 0 < θ ∧ ∃ ℓ1 : ℝ, 0 < ℓ1 ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ1 →
    ∀ Nmax : ℕ, ForPU b d pr (fun _ cts =>
    ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ N ≤ Nmax, ∀ s : Sched (cts ν).H N,
      (cts ν).SchedOK s → ∀ l n : ℤ, 1 ≤ |l| → |l| ≤ ((cts ν).L ℓ : ℤ) ^ 100 → 1 ≤ |n| →
        |n| ≤ ((cts ν).L ℓ : ℤ) ^ 100 → ∀ v ∈ C2.endpts (cts ν) ℓ, ∀ ω : Fin N → Bool,
          F (cts ν) ℓ N s l n v ω ≤ C * (cts ν).Xr ^ (-θ)))

/-- `eq9_bnd_max`, uniform form. -/
theorem eq9_bnd_maxQUd (b : ℕ) (hb : 2 ≤ b) (d : ℕ)
    (F G : (ct : Ctx) → ℝ → (N : ℕ) → Sched ct.H N → ℤ → ℤ → ℕ → (Fin N → Bool) → ℝ)
    (hF : Eq9BndQUd b d F) (hG : Eq9BndQUd b d G) :
    Eq9BndQUd b d (fun ct ℓ N s l n v ω => max (F ct ℓ N s l n v ω) (G ct ℓ N s l n v ω)) := by
  refine regimeQU_mono (regimeQU_and hF hG) ?_
  rintro pr ⟨⟨θ1, hθ1, ℓ1, hℓ1, H1⟩, ⟨θ2, hθ2, ℓ2, hℓ2, H2⟩⟩
  refine ⟨min θ1 θ2, lt_min hθ1 hθ2, min ℓ1 ℓ2, lt_min hℓ1 hℓ2, fun ℓ hℓ hℓ' Nmax => ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨C1, hC1, ν1', K1⟩ :=
    H1 ℓ hℓ (lt_of_lt_of_le hℓ' (min_le_left _ _)) Nmax P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨Cb, hCb, ν2, K2⟩ :=
    H2 ℓ hℓ (lt_of_lt_of_le hℓ' (min_le_right _ _)) Nmax P hPd hlead CP hCP ν1 bands hbands
  refine ⟨max C1 Cb, le_trans hC1 (le_max_left _ _), max ν1' ν2,
    fun ν hν N hN s hs l n h1 h2 h3 h4 v hv ω => ?_⟩
  set ct : Ctx := ⟨b, P, withCP pr CP, ν, bands ν⟩ with hct
  have hX : 1 ≤ ct.Xr := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ b))
  have hX0 : 0 ≤ ct.Xr := by linarith
  have mono : ∀ θ, min θ1 θ2 ≤ θ → ∀ C0, C0 ≤ max C1 Cb → 0 ≤ C0 →
      C0 * ct.Xr ^ (-θ) ≤ max C1 Cb * ct.Xr ^ (-min θ1 θ2) := by
    intro θ hθ C0 hC0 hC00
    exact mul_le_mul hC0 (Real.rpow_le_rpow_of_exponent_le hX (by linarith))
      (Real.rpow_nonneg hX0 _) (le_trans hC00 hC0)
  exact max_le
    ((K1 ν (le_of_max_le_left hν) N hN s hs l n h1 h2 h3 h4 v hv ω).trans
      (mono θ1 (min_le_left _ _) C1 (le_max_left _ _) hC1))
    ((K2 ν (le_of_max_le_right hν) N hN s hs l n h1 h2 h3 h4 v hv ω).trans
      (mono θ2 (min_le_right _ _) Cb (le_max_right _ _) hCb))

set_option maxHeartbeats 2000000 in
/-- **PROVED** (conditional on the four per-test bounds in the uniform form): `Eq9U`, by the proof
of `claim_eq9` with `ℓ0 = min ℓ1 (θ/(800η₁))` and the saving `θ/2` before `P`. -/
theorem eq9QUd_of_bnds (b : ℕ) (hb : 2 ≤ b) (d : ℕ)
    (h1 : Eq9BndQUd b d eq9_F1) (h2 : Eq9BndQUd b d eq9_F2)
    (h3 : Eq9BndQUd b d eq9_F3) (h4 : Eq9BndQUd b d eq9_F4) : Eq9QUd b d := by
  have hbas : RegimeQU d (fun pr => 0 < pr.η1 ∧ 0 < pr.χ ∧ pr.χ ≤ 1) := by
    intro m E hE a0 c0 l' ha1 ha2 hc0 hs
    exact ⟨0, fun k _ _ => ⟨1, one_pos, fun η1 h1 _ => ⟨1, one_pos, fun χ h3 h4 => ⟨h1, h3, h4.le⟩⟩⟩⟩
  refine regimeQU_mono (regimeQU_and hbas (eq9_bnd_maxQUd b hb d _ _
    (eq9_bnd_maxQUd b hb d _ _ (eq9_bnd_maxQUd b hb d _ _ h1 h2) h3) h4)) ?_
  rintro pr ⟨⟨hη, hχ, hχ1⟩, ⟨θ, hθ, ℓ1, hℓ1, H⟩⟩
  refine ⟨min ℓ1 (θ / (800 * pr.η1)), lt_min hℓ1 (by positivity), fun ℓ hℓ hℓ0 Nmax => ?_⟩
  have hℓθ : 100 * (ℓ * pr.η1) ≤ θ / 8 := by
    have h := lt_of_lt_of_le hℓ0 (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at h
    nlinarith
  refine ⟨θ / 2, by positivity, ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨C, hC, ν0, HC⟩ :=
    H ℓ hℓ (lt_of_lt_of_le hℓ0 (min_le_left _ _)) Nmax P hPd hlead CP hCP ν1 bands hbands
  set cts : ℕ → Ctx := fun ν => ⟨b, P, withCP pr CP, ν, bands ν⟩ with hcts
  refine ⟨36 * (2 + 1 / (θ / 4 * Real.log 2)) * 2 ^ Nmax * C, ?_, ν0,
    fun ν hν N hN s hs => ?_⟩
  · have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  exact eq9_step (cts ν) hb hη hχ hχ1 θ ℓ hθ hℓ hℓθ C hC Nmax hN s
    (fun l n a1 a2 a3 a4 v hv ω => HC ν hν N hN s hs l n a1 a2 a3 a4 v hv ω)

/-- `eq9_bnd_mono`, uniform form. -/
theorem eq9_bnd_monoQUd (b d : ℕ)
    (F G : (ct : Ctx) → ℝ → (N : ℕ) → Sched ct.H N → ℤ → ℤ → ℕ → (Fin N → Bool) → ℝ)
    (hFG : ∀ ct ℓ N s l n v ω, F ct ℓ N s l n v ω ≤ G ct ℓ N s l n v ω)
    (hG : Eq9BndQUd b d G) : Eq9BndQUd b d F := by
  refine regimeQU_mono hG ?_
  rintro pr ⟨θ, hθ, ℓ1, hℓ1, H⟩
  refine ⟨θ, hθ, ℓ1, hℓ1, fun ℓ hℓ hℓ' Nmax => ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨C, hC, ν0, K⟩ := H ℓ hℓ hℓ' Nmax P hPd hlead CP hCP ν1 bands hbands
  exact ⟨C, hC, ν0, fun ν hν N hN s hs l n h1 h2 h3 h4 v hv ω =>
    (hFG _ _ _ _ _ _ _ _).trans (K ν hν N hN s hs l n h1 h2 h3 h4 v hv ω)⟩

/-- `eq9_base`, uniform form: `θ` before `P` (open; from `eq9_transfer` and the leaf
`eq9_count`, whose `θ` must also be stated before `P`). -/
def Eq9BaseQUd (b d : ℕ) : Prop :=
  RegimeQU d (fun pr => ∃ θ : ℝ, 0 < θ ∧ ForPU b d pr (fun _ cts => ∃ C : ℝ, 0 ≤ C ∧
      ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ (k : ℤ) (w : ℕ), k ≠ 0 → w ≤ (cts ν).A →
        (|k| : ℝ) * ((cts ν).Y : ℝ) ^ (0.008 : ℝ) ≤ ((cts ν).b : ℝ) ^ w →
        eq9_bmass (cts ν) k w ≤ C * (cts ν).Xr ^ (-θ)))

set_option maxHeartbeats 2000000 in
/-- `eq9_easy`, uniform form, **PROVED** from `Eq9BaseQUd`. -/
theorem eq9EasyQUd_of_base (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : d = 2) (hB : Eq9BaseQUd b d) :
    Eq9BndQUd b d (fun ct ℓ N s l n v ω => max (max (eq9_F1z ct ℓ N s l n v ω)
        (eq9_F2 ct ℓ N s l n v ω)) (eq9_F3 ct ℓ N s l n v ω)) := by
  have hb2 : RegimeQU d (fun pr => 0 < pr.η1 ∧ pr.η1 ≤ 1 / 1000 ∧ 0 < pr.χ ∧ pr.χ ≤ 1) := by
    intro m E hE a0 c0 l' ha1 ha2 hc0 hs
    exact ⟨0, fun k _ _ => ⟨1 / 1000, by norm_num, fun η1 h1 h2 =>
      ⟨1, one_pos, fun χ h3 h4 => ⟨h1, h2.le, h3, h4.le⟩⟩⟩⟩
  refine regimeQU_mono (regimeQU_and hb2 (regimeQU_and hB (lGrowthQU_holds b hb d (by omega)))) ?_
  rintro pr ⟨⟨hη, hη', hχ, hχ1⟩, ⟨θ, hθ, hbase⟩, hLg⟩
  refine ⟨θ, hθ, 1 / 100000, by norm_num, fun ℓ hℓ hℓ' Nmax => ?_⟩
  obtain ⟨θ', hθ', HL0⟩ := hLg ℓ hℓ
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨C, hC, νb, HB⟩ := hbase P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨νL, HL⟩ := HL0 P hPd hlead CP hCP ν1 bands hbands
  refine ⟨C, hC, max (max νb νL) 100, fun ν hν => ?_⟩
  have hνb : νb ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hν
  have hνL : νL ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hν
  have hν100 : 100 ≤ ν := le_trans (le_max_right _ _) hν
  set ct : Ctx := ⟨b, P, withCP pr CP, ν, bands ν⟩ with hct
  intro N hN s hs l n hl1 hl2 hn1 hn2 v hv ω
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have hlexp : 1 ≤ ct.lexp ℓ := by
    by_contra h0
    have h0' : ct.lexp ℓ = 0 := by omega
    have hL := HL ν hνL
    have hL1 : (ct.L ℓ : ℝ) = 1 := by
      show ((b ^ ct.lexp ℓ : ℕ) : ℝ) = 1
      rw [h0']; simp
    have hX : (1 : ℝ) < (b : ℝ) ^ ν := one_lt_pow₀ hb1 (by omega)
    have := Real.one_lt_rpow hX hθ'
    rw [hL1] at hL
    linarith
  have hE0 : 0 ≤ C * ct.Xr ^ (-θ) := by
    have : (0 : ℝ) ≤ ct.Xr := by show (0 : ℝ) ≤ (b : ℝ) ^ ν; positivity
    positivity
  obtain ⟨e1, e2, e3⟩ := eq9_easy_ct ct hb hη' hη hχ hχ1 ℓ hℓ hℓ'.le hlexp hν100 s hs
    l n hl1 hl2 hn1 hn2 v hv ω _ hE0 (fun k w hk hw hkw => HB ν hνb k w hk hw hkw)
  exact max_le (max_le e1 e2) e3


/-- `eq9_single_path` (corners `ω ≠ 0` of the first test), uniform form (open). -/
def Eq9SinglePathQUd (b d : ℕ) : Prop := Eq9BndQUd b d eq9_F1p

/-- `eq9_mixed_path` (the fourth test), uniform form (open). -/
def Eq9MixedPathQUd (b d : ℕ) : Prop := Eq9BndQUd b d eq9_F4

/-- **PROVED** (conditional on the three remaining §7 nodes): `Eq9U`, through the uniform forms of
`eq9_single`, `eq9_dist`, `eq9_mixed_same` and the assembly. -/
theorem eq9QUd_of_parts (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : d = 2)
    (hB : Eq9BaseQUd b d) (hSP : Eq9SinglePathQUd b d) (hMP : Eq9MixedPathQUd b d) : Eq9QUd b d := by
  have hE := eq9EasyQUd_of_base b hb d hd hB
  have hz := eq9_bnd_monoQUd b d eq9_F1z _
    (fun ct ℓ N s l n v ω => (le_max_left _ _).trans (le_max_left _ _)) hE
  have h1 : Eq9BndQUd b d eq9_F1 := by
    refine eq9_bnd_monoQUd b d eq9_F1 _ ?_ (eq9_bnd_maxQUd b hb d _ _ hz hSP)
    intro ct ℓ N s l n v ω
    by_cases hω : ω = fun _ => false
    · refine le_trans (le_of_eq ?_) (le_max_left _ _)
      unfold eq9_F1 eq9_F1z eq9_smass
      simp [hω]
    · refine le_trans (le_of_eq ?_) (le_max_right _ _)
      unfold eq9_F1 eq9_F1p eq9_smass
      simp [hω]
  have h2 : Eq9BndQUd b d eq9_F2 := eq9_bnd_monoQUd b d eq9_F2 _
    (fun _ _ _ _ _ _ _ _ => (le_max_right _ _).trans (le_max_left _ _)) hE
  have h3 : Eq9BndQUd b d eq9_F3 := eq9_bnd_monoQUd b d eq9_F3 _
    (fun _ _ _ _ _ _ _ _ => le_max_right _ _) hE
  exact eq9QUd_of_bnds b hb d h1 h2 h3 hMP

theorem eq9QU_of_d (b : ℕ) (γ : ℝ) (h : Eq9QUd b 2) : Eq9QU b γ := h

/-- **G2, degree 2 (target statement)**: the bound of `H4.integers_quadratic` with the saving `c`
chosen before `P`, from the three open §7 nodes (everything else is proved:
`samplingQU_holds`, `highQU_holds`, `blockDelQU_holds`, `lawMassQU_holds`, `lowQU_of`). -/
theorem integers_quadratic_uniform_of_eq9 (b : ℕ) (hb : 2 ≤ b) (γ : ℝ)
    (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ)
    (hB : Eq9BaseQUd b 2) (hSP : Eq9SinglePathQUd b 2) (hMP : Eq9MixedPathQUd b 2) :
    ∃ c : ℝ, 0 < c ∧ ∀ P : ℤ[X], P.natDegree = 2 → 0 < P.leadingCoeff →
      ∃ C : ℝ, ∃ ν₀ : ℕ, ∀ ν : ℕ, ν₀ ≤ ν → ∀ a a' : ℕ, b ^ ν ≤ a → a' ≤ 2 * b ^ ν →
      ∀ R : ℝ[X], R.natDegree ≤ D →
        ‖∑ n ∈ Ico a a', Spec.e (γ * (Spec.sb b (P.eval (n : ℤ)) : ℝ) + R.eval (n : ℝ))‖
          ≤ C * ((b : ℝ) ^ ν) ^ (1 - c) :=
  integers_quadratic_uniform_of_high_eq9_blockDel b hb γ hγ D (highQU_holds b hb γ D)
    (eq9QU_of_d b γ (eq9QUd_of_parts b hb 2 rfl hB hSP hMP)) (blockDelQU_holds b hb γ hγ D)

/-- the uniform dilated single estimate in degree 2 (`single_quad_uniform`), from the same three
open nodes. -/
theorem single_quad_uniform_of_eq9 (b : ℕ) (hb : 2 ≤ b) (γ : ℝ)
    (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ)
    (hB : Eq9BaseQUd b 2) (hSP : Eq9SinglePathQUd b 2) (hMP : Eq9MixedPathQUd b 2) :
    ∃ u₀ : ℝ, 0 < u₀ ∧ ∃ c : ℝ, 0 < c ∧ ∀ P : ℤ[X], P.natDegree = 2 → 0 < P.leadingCoeff →
      H4.SingleEstDC b P γ u₀ c D :=
  H4.single_quad_uniform b hb γ D (integers_quadratic_uniform_of_eq9 b hb γ hγ (D + 1) hB hSP hMP)

end

end H4.IntQU

#print axioms H4.IntQU.eq9_bnd_maxQUd
#print axioms H4.IntQU.eq9QUd_of_bnds
#print axioms H4.IntQU.eq9_bnd_monoQUd
#print axioms H4.IntQU.eq9EasyQUd_of_base
#print axioms H4.IntQU.eq9QUd_of_parts
#print axioms H4.IntQU.eq9QU_of_d
#print axioms H4.IntQU.integers_quadratic_uniform_of_eq9
#print axioms H4.IntQU.single_quad_uniform_of_eq9
