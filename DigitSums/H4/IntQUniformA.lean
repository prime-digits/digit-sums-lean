import DigitSums.H4.IntQUniform
import DigitSums.H4.IntQC_eq4
import DigitSums.H4.IntQC_eq5quad
import DigitSums.H4.IntQC_mass
import DigitSums.H4.IntQC_stability
import DigitSums.H4.IntQC_sampling
import DigitSums.H4.IntQC_law_mass

/-!
# G2 for degree 2: eq. (4), mass, stability, sampling, law mass in uniform form

Ports (savings before `P`) of `claimQ_eq4_holds`, `claimQ_mass_of`, `claimQ_stability_of`,
`claimQ_sampling_of`, `claimQ_law_mass_of`.  Closes the uniform nodes `SamplingQU` and
`LawMassQU` of `IntQUniform`.

`eq4QU_holds` does not port the 1,250-line variance proof: at `d = 2` no slot is active once
`ν ≥ 10` (`H4.IntQ.eq5quad_active_empty`, proved publicly), so `W ≡ 1`, `Z = 1`, and the
variance in (4) is `0` (any saving works; we take `c₁ = 1`, `C = 0`).
-/

open Finset Polynomial
open scoped Classical

namespace H4.IntQU

open H4.Int
open H4.IntQ
open H4.IntU (withCP ForPU)

noncomputable section

/-- `claimQ_eq4`, uniform form. -/
def Eq4QU (b : ℕ) : Prop :=
  RegimeQU 2 (fun pr => ∃ c1 : ℝ, 0 < c1 ∧ ForPU b 2 pr (fun _ cts => ∃ C : ℝ, 0 ≤ C ∧
      ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
        (∀ w ∈ ({1, 4} : Finset ℝ),
          ((4 * (cts ν).Xn : ℕ) : ℝ)⁻¹ * ∑ x ∈ Finset.range (4 * (cts ν).Xn),
            (((C2.Mset (cts ν)).card : ℝ)⁻¹ * ∑ M ∈ C2.Mset (cts ν), C2.W (cts ν) w x M
              - C2.Z (cts ν) w) ^ 2
          ≤ C * ((b : ℝ) ^ ν) ^ (-c1)) ∧
        C2.Z (cts ν) 4 ≤ C2.Z (cts ν) 1 ∧ 1 ≤ C2.Z (cts ν) 1))

/-- `claimQ_mass`, uniform form. -/
def MassQU (b : ℕ) : Prop :=
  RegimeQU 2 (fun pr => ∃ c : ℝ, 0 < c ∧ ForPU b 2 pr (fun _ cts => ∃ C : ℝ, 0 ≤ C ∧
      ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
        |∑ x ∈ Finset.range (4 * (cts ν).Xn), ∑ M ∈ C2.Mset (cts ν), C2.jw (cts ν) x M - 1|
          ≤ C * ((b : ℝ) ^ ν) ^ (-c) ∧
        ∑ x ∈ Finset.range (4 * (cts ν).Xn),
            |∑ M ∈ C2.Mset (cts ν), C2.jw (cts ν) x M - ((4 * (cts ν).Xn : ℕ) : ℝ)⁻¹|
          ≤ C * ((b : ℝ) ^ ν) ^ (-c)))

/-- `claimQ_stability`, uniform form. -/
def StabilityQU (b : ℕ) : Prop :=
  RegimeQU 2 (fun pr => ∃ c2 : ℝ, 0 < c2 ∧ ForPU b 2 pr (fun _ cts => ∃ C : ℝ, 0 ≤ C ∧
      ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ (u : Fin (cts ν).H → ℕ → ℤ) (y : ℕ → ℤ),
        (∀ h M, (|u h M| : ℝ) ≤ ((b : ℝ) ^ ν) ^ ((cts ν).Δ / 10)) →
        (∀ M, (|y M| : ℝ) ≤ ((b : ℝ) ^ ν) ^ ((cts ν).Δ / 10)) →
        ∑ x ∈ Finset.Ico (-((cts ν).Xn : ℤ)) (5 * (cts ν).Xn), ∑ M ∈ C2.Mset (cts ν),
          |C2.Wext (cts ν) 1 (x + ∑ h : Fin (cts ν).H, (cts ν).q h M * u h M + ((cts ν).Q : ℤ) * y M) M
            - C2.Wext (cts ν) 1 x M| / C2.Z (cts ν) 1 / (4 * ((cts ν).Xn : ℝ) * (C2.Mset (cts ν)).card)
          ≤ C * ((b : ℝ) ^ ν) ^ (-c2)))

/-- with no active slot, `Z_w = 1` for every `w` (the proof of `eq5quad_Z`, any `w`). -/
theorem Zw_eq_one (ct : Ctx) (hempty : ∀ τ ∈ C2.active ct, False) (w : ℝ) : C2.Z ct w = 1 := by
  haveI : IsEmpty (C2.active ct) := ⟨fun τ => hempty τ.1 τ.2⟩
  unfold C2.Z
  let n0 : C2.active ct → ℤ := fun τ => isEmptyElim τ
  have hu : ∀ n : C2.active ct → ℤ, n = n0 := fun n => _root_.funext fun τ => isEmptyElim τ
  rw [tsum_eq_single n0 (fun n hn => absurd (hu n) hn)]
  have hz : C2.zeroMode ct n0 := by intro r j; simp
  rw [if_pos hz]
  simp

/-- **PROVED**: (4) at `d = 2` in uniform form (no active slot for `ν ≥ 10`). -/
theorem eq4QU_holds (b : ℕ) (hb : 2 ≤ b) : Eq4QU b := by
  intro m E hE a0 c0 l' ha1 ha2 hc0 hs
  refine ⟨0, fun k _ _ => ⟨1, one_pos, fun η1 _ _ => ⟨1, one_pos, fun χ _ _ => ?_⟩⟩⟩
  refine ⟨1, one_pos, fun P hd hlead CP hCP ν1 bands hbands => ?_⟩
  refine ⟨0, le_rfl, max ν1 10, fun ν hν => ?_⟩
  beta_reduce
  set ct : Ctx := ⟨b, P, withCP ⟨m, E, a0, k, 0, η1, χ⟩ CP, ν, bands ν⟩ with hct
  have hempty : ∀ τ ∈ C2.active ct, False :=
    eq5quad_active_empty ct hd (by show HaightOK P.natDegree m E; rw [hd]; exact hE)
      (by show lam P.natDegree ≤ a0; rw [hd]; exact ha1)
      (by show a0 ≤ 2 * lam P.natDegree; rw [hd]; exact ha2)
      (hbands ν (le_trans (le_max_left _ _) hν)) (le_trans (le_max_right _ _) hν)
  refine ⟨fun w _ => ?_, eq4_Z_four_le ct hb, eq4_Z_one_le ct hb⟩
  have hZ : C2.Z ct w = 1 := Zw_eq_one ct hempty w
  have hW : ∀ x M, C2.W ct w x M = 1 := fun x M => by
    unfold C2.W; exact Finset.prod_eq_one (fun τ hτ => (hempty τ hτ).elim)
  have hne := eq4_Mset_nonempty ct hb
  have hcard : ((C2.Mset ct).card : ℝ) ≠ 0 := by exact_mod_cast hne.card_pos.ne'
  simp [hW, hZ, hcard]

set_option maxHeartbeats 1000000 in
theorem massQU_of (b : ℕ) (hb : 2 ≤ b) (h4q : Eq4QU b) : MassQU b := by
  refine regimeQU_mono h4q ?_
  intro pr ⟨c1, hc1, F⟩
  refine ⟨c1 / 2, by positivity, fun P hd hlead CP hCP ν1 bands hB => ?_⟩
  obtain ⟨C, hC, ν0, H⟩ := F P hd hlead CP hCP ν1 bands hB
  refine ⟨Real.sqrt C, Real.sqrt_nonneg _, ν0, fun ν hν => ?_⟩
  obtain ⟨h4, -, hZ1⟩ := H ν hν
  have h4' := h4 1 (by simp)
  set ct : H4.Int.Ctx := ⟨b, P, withCP pr CP, ν, bands ν⟩ with hct
  have hXn : ct.Xn = b ^ ν := rfl
  have hNpos : 0 < 4 * ct.Xn := by
    rw [hXn]; have : 0 < b ^ ν := pow_pos (by omega) _; omega
  set Z := C2.Z ct 1 with hZdef
  set f : ℕ → ℝ := fun x => ((C2.Mset ct).card : ℝ)⁻¹ * ∑ M ∈ C2.Mset ct, C2.W ct 1 (x : ℤ) M with hf
  have hjw : ∀ x ∈ Finset.range (4 * ct.Xn),
      ∑ M ∈ C2.Mset ct, C2.jw ct (x : ℤ) M = f x / Z / ((4 * ct.Xn : ℕ) : ℝ) := by
    intro x hx
    have hx' : 0 ≤ (x : ℤ) ∧ (x : ℤ) < 4 * (ct.Xn : ℤ) := by
      rw [Finset.mem_range] at hx
      constructor
      · positivity
      · exact_mod_cast hx
    simp only [C2.jw, C2.Wext, if_pos hx', hf]
    rw [← Finset.sum_div, ← Finset.sum_div]
    push_cast
    have hZ0 : C2.Z ct 1 ≠ 0 := by have : (1:ℝ) ≤ C2.Z ct 1 := hZ1; linarith
    have hX0 : (ct.Xn : ℝ) ≠ 0 := by
      have : 0 < ct.Xn := by rw [hXn]; exact pow_pos (by omega) _
      exact_mod_cast this.ne'
    by_cases hc : ((C2.Mset ct).card : ℝ) = 0
    · simp [hc]
    · field_simp
      rfl
  have hS : ((((4 * ct.Xn : ℕ)) : ℝ))⁻¹ * ∑ x ∈ Finset.range (4 * ct.Xn), (f x - Z) ^ 2
      ≤ C * ((b : ℝ) ^ ν) ^ (-c1) := h4'
  obtain ⟨hm1, hm2⟩ := H4.Int.claim_mass_core (4 * ct.Xn) hNpos f Z _ hZ1 hS
  have hsq : Real.sqrt (C * ((b : ℝ) ^ ν) ^ (-c1))
      = Real.sqrt C * ((b : ℝ) ^ ν) ^ (-(c1 / 2)) := by
    rw [Real.sqrt_mul hC, Real.sqrt_eq_rpow (((b : ℝ) ^ ν) ^ (-c1)),
      ← Real.rpow_mul (by positivity)]
    congr 2
    ring
  rw [hsq] at hm1 hm2
  have hNr : (0 : ℝ) < ((4 * ct.Xn : ℕ) : ℝ) := by exact_mod_cast hNpos
  constructor
  · have e1 : ∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ C2.Mset ct, C2.jw ct (x : ℤ) M - 1
        = ((4 * ct.Xn : ℕ) : ℝ)⁻¹ * ∑ x ∈ Finset.range (4 * ct.Xn), (f x / Z - 1) := by
      rw [Finset.sum_congr rfl hjw, Finset.sum_sub_distrib]
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [← Finset.sum_div]
      field_simp
    rw [e1]; exact hm1
  · have e2 : ∀ x ∈ Finset.range (4 * ct.Xn),
        |∑ M ∈ C2.Mset ct, C2.jw ct (x : ℤ) M - ((4 * ct.Xn : ℕ) : ℝ)⁻¹|
          = ((4 * ct.Xn : ℕ) : ℝ)⁻¹ * |f x / Z - 1| := by
      intro x hx
      rw [hjw x hx]
      have : f x / Z / ((4 * ct.Xn : ℕ) : ℝ) - ((4 * ct.Xn : ℕ) : ℝ)⁻¹
          = ((4 * ct.Xn : ℕ) : ℝ)⁻¹ * (f x / Z - 1) := by ring
      rw [this, abs_mul, abs_of_pos (inv_pos.mpr hNr)]
    rw [Finset.sum_congr rfl e2, ← Finset.mul_sum]
    exact hm2



set_option maxHeartbeats 4000000 in
theorem stabilityQU_of (b : ℕ) (hb : 2 ≤ b) (hmass : MassQU b) : StabilityQU b := by
  intro m E hE a0 c0 l' ha1 ha2 hc0 hs
  obtain ⟨k0, hk⟩ := hmass m E hE a0 c0 l' ha1 ha2 hc0 hs
  refine ⟨k0, fun k hk1 hk2 => ?_⟩
  obtain ⟨η0, hη0, H⟩ := hk k hk1 hk2
  refine ⟨η0, hη0, fun η1 h1 h2 => ?_⟩
  obtain ⟨χ0, hχ0, G⟩ := H η1 h1 h2
  refine ⟨χ0, hχ0, fun χ h3 h4 => ?_⟩
  obtain ⟨c, hc, FM⟩ := G χ h3 h4
  refine ⟨0.09, by norm_num, fun P hd hlead CP hCP ν1 bands hbands => ?_⟩
  obtain ⟨C, hC, ν0, Hm⟩ := FM P hd hlead CP hCP ν1 bands hbands
  dsimp (config := { zeta := false }) only [withCP] at Hm hbands ⊢
  have hE : HaightOK P.natDegree m E := by rw [hd]; exact hE
  have ha1 : lam P.natDegree ≤ a0 := by rw [hd]; exact ha1
  have ha2 : a0 ≤ 2 * lam P.natDegree := by rw [hd]; exact ha2
  set pr : Prm := ⟨m, E, a0, k, CP, η1, χ⟩ with hpr
  have hm1 : 1 ≤ m := hE.1
  have hlam : lam P.natDegree = 1 / 2000 := by rw [hd]; unfold lam; norm_num
  have hmk1 : (1 : ℝ) ≤ (m : ℝ) ^ k := one_le_pow₀ (by exact_mod_cast hm1)
  have hΔdef : Dl P.natDegree pr = 2 * lam P.natDegree / (m : ℝ) ^ k := rfl
  have hΔ0 : 0 < Dl P.natDegree pr := by rw [hΔdef, hlam]; positivity
  have hΔ1 : Dl P.natDegree pr ≤ 1 / 1000 := by
    rw [hΔdef, hlam, div_le_iff₀ (by linarith)]; nlinarith
  set Δ : ℝ := Dl P.natDegree pr with hΔset
  refine ⟨(24 / Δ + 1) * (1 + C), by positivity,
    max ν0 (max ν1 (max CP 1)), fun ν hν => ?_⟩
  have hν0 : ν0 ≤ ν := le_trans (le_max_left _ _) hν
  have hν1 : ν1 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν
  have hνCP : CP ≤ ν :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hν
  have hνone : 1 ≤ ν :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hν
  set ct : Ctx := ⟨b, P, pr, ν, bands ν⟩ with hct
  intro u y hu hy
  have hband := hbands ν hν1
  have hctd : ct.P.natDegree = 2 := hd
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
  set X : ℝ := (b : ℝ) ^ ν with hXdef
  have hX1 : 1 ≤ X := one_le_pow₀ hb1
  have hX0 : 0 < X := by linarith
  have hXr : ct.Xr = X := rfl
  have hXn : (ct.Xn : ℝ) = X := by show ((b ^ ν : ℕ) : ℝ) = _; push_cast; rfl
  have hνR : (1 : ℝ) ≤ ν := by exact_mod_cast hνone
  -- number of bands
  have hHb : (ct.H : ℝ) ≤ 12 / Δ := by
    have h0 := H4.Int.claim_stability_H_bound P pr ν (bands ν) hband
    have hCPR : (CP : ℝ) ≤ ν := by exact_mod_cast hνCP
    have hdR : (P.natDegree : ℝ) = 2 := by exact_mod_cast hd
    have hH0 : (0 : ℝ) ≤ ct.H := Nat.cast_nonneg _
    have h3 : ((ct.H : ℝ) * Δ) * ν ≤ 12 * ν := by
      have : (ct.H : ℝ) * (Δ * ν / 4) ≤ 2 * ν + CP := by
        have h0' : ((bands ν).H : ℝ) * (Δ * ν / 4) ≤ (P.natDegree : ℝ) * ν + CP := h0
        rw [hdR] at h0'; exact h0'
      nlinarith
    rw [le_div_iff₀ hΔ0]
    exact le_of_mul_le_mul_right h3 (by linarith)
  -- valuations
  have hag : ∀ g : Fin ct.H, (b : ℝ) ^ (ct.bd.a g) ≤ X ^ (3 * lam P.natDegree) := by
    intro g
    have hl0 : 0 ≤ lam P.natDegree := by rw [hlam]; norm_num
    have ha0 : 0 ≤ a0 := le_trans hl0 ha1
    have := H4.Int.claim_stability_a_le P pr ν (bands ν) hband hE.2.1 hm1 ha0 ha2 hl0 g g.2
    exact H4.Int.claim_stability_bpow_le ct hb _ _ this
  have hQ : (ct.Q : ℝ) ≤ X ^ (0.9 : ℝ) := by
    have hA : (ct.A : ℝ) ≤ 0.9 * ct.ν := Nat.floor_le (by positivity)
    have := H4.Int.claim_stability_bpow_le ct hb ct.A 0.9 hA
    have e : (ct.Q : ℝ) = (b : ℝ) ^ ct.A := by show ((b ^ ct.A : ℕ) : ℝ) = _; push_cast; rfl
    rw [e]; exact this
  -- shift bound
  have hS : ∀ M ∈ C2.Mset ct,
      |(((∑ h : Fin ct.H, ct.q h M * u h M + (ct.Q : ℤ) * y M : ℤ)) : ℝ)|
        ≤ (24 / Δ + 1) * X ^ (0.91 : ℝ) := by
    intro M hM
    have hMb : (M : ℝ) ≤ 2 * X ^ (0.05 : ℝ) := by
      have hM' := (Finset.mem_Icc.1 hM).2
      have h0 : (0 : ℝ) ≤ 2 * X ^ (0.05 : ℝ) := by positivity
      have : M ≤ ⌊2 * X ^ (0.05 : ℝ)⌋₊ := by
        have h := hM'; unfold muQ at h; exact h
      exact (Nat.le_floor_iff h0).1 this
    have hterm : ∀ g : Fin ct.H, |((ct.q g M : ℤ) : ℝ) * (u g M : ℝ)| ≤ 2 * X ^ (0.91 : ℝ) := by
      intro g
      have eq : ((ct.q g M : ℤ) : ℝ) = (b : ℝ) ^ (ct.bd.a g) * M := by
        unfold H4.Int.Ctx.q; push_cast; rfl
      rw [abs_mul, eq, abs_of_nonneg (by positivity)]
      have hu' : |(u g M : ℝ)| ≤ X ^ (Δ / 10) := hu g M
      calc (b : ℝ) ^ (ct.bd.a g) * M * |(u g M : ℝ)|
          ≤ X ^ (3 * lam P.natDegree) * (2 * X ^ (0.05 : ℝ)) * X ^ (Δ / 10) := by
            apply mul_le_mul (mul_le_mul (hag g) hMb (by positivity) (by positivity)) hu'
              (abs_nonneg _) (by positivity)
        _ = 2 * X ^ (3 * lam P.natDegree + 0.05 + Δ / 10) := by
            rw [Real.rpow_add hX0, Real.rpow_add hX0]; ring
        _ ≤ 2 * X ^ (0.91 : ℝ) := by
            gcongr
            rw [hlam]; linarith
    have hyb : |((ct.Q : ℤ) : ℝ) * (y M : ℝ)| ≤ X ^ (0.91 : ℝ) := by
      rw [abs_mul]
      have hy' : |(y M : ℝ)| ≤ X ^ (Δ / 10) := hy M
      have e : ((ct.Q : ℤ) : ℝ) = (ct.Q : ℝ) := by push_cast; rfl
      rw [e, abs_of_nonneg (Nat.cast_nonneg _)]
      calc (ct.Q : ℝ) * |(y M : ℝ)| ≤ X ^ (0.9 : ℝ) * X ^ (Δ / 10) :=
            mul_le_mul hQ hy' (abs_nonneg _) (by positivity)
        _ = X ^ ((0.9 : ℝ) + Δ / 10) := (Real.rpow_add hX0 _ _).symm
        _ ≤ X ^ (0.91 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
    push_cast
    calc |∑ h : Fin ct.H, ((ct.q h M : ℤ) : ℝ) * (u h M : ℝ) + ((ct.Q : ℤ) : ℝ) * (y M : ℝ)|
        ≤ |∑ h : Fin ct.H, ((ct.q h M : ℤ) : ℝ) * (u h M : ℝ)| + |((ct.Q : ℤ) : ℝ) * (y M : ℝ)| :=
          abs_add_le _ _
      _ ≤ ∑ h : Fin ct.H, |((ct.q h M : ℤ) : ℝ) * (u h M : ℝ)| + X ^ (0.91 : ℝ) :=
          add_le_add (Finset.abs_sum_le_sum_abs _ _) hyb
      _ ≤ ∑ _h : Fin ct.H, 2 * X ^ (0.91 : ℝ) + X ^ (0.91 : ℝ) :=
          add_le_add (Finset.sum_le_sum fun g _ => hterm g) le_rfl
      _ = (2 * (ct.H : ℝ) + 1) * X ^ (0.91 : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ (24 / Δ + 1) * X ^ (0.91 : ℝ) := by
          have e : (24 : ℝ) / Δ = 2 * (12 / Δ) := by ring
          have : 2 * (ct.H : ℝ) + 1 ≤ 24 / Δ + 1 := by rw [e]; linarith
          exact mul_le_mul_of_nonneg_right this (by positivity)
  -- mass
  have hmassM : ∑ M ∈ C2.Mset ct,
      C2.W ct 1 0 M / C2.Z ct 1 / (4 * (ct.Xn : ℝ) * (C2.Mset ct).card) ≤ (1 + C) / (4 * X) := by
    obtain ⟨hm1', -⟩ := Hm ν hν0
    have hsum : ∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ C2.Mset ct, C2.jw ct x M
        = (4 * X) * ∑ M ∈ C2.Mset ct,
            C2.W ct 1 0 M / C2.Z ct 1 / (4 * (ct.Xn : ℝ) * (C2.Mset ct).card) := by
      have hx : ∀ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ C2.Mset ct, C2.jw ct x M
          = ∑ M ∈ C2.Mset ct,
            C2.W ct 1 0 M / C2.Z ct 1 / (4 * (ct.Xn : ℝ) * (C2.Mset ct).card) := by
        intro x hx
        refine Finset.sum_congr rfl fun M _ => ?_
        have hx' : 0 ≤ (x : ℤ) ∧ (x : ℤ) < 4 * (ct.Xn : ℤ) := by
          rw [Finset.mem_range] at hx
          exact ⟨by positivity, by exact_mod_cast hx⟩
        unfold C2.jw C2.Wext
        rw [if_pos hx', stability_W_const ct hctd (x : ℤ) 0 M]
      rw [Finset.sum_congr rfl hx, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast
      rw [hXn]
    have hXc : X ^ (-c) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hX1 (by linarith)
    have hle : ∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ C2.Mset ct, C2.jw ct x M ≤ 1 + C := by
      have := (abs_le.1 hm1').2
      have : C * X ^ (-c) ≤ C := by nlinarith
      linarith
    rw [hsum] at hle
    rw [le_div_iff₀ (by positivity)]
    linarith
  -- assemble
  have hZ0 : 0 ≤ C2.Z ct 1 := C2.Z_nonneg ct 1
  have hD0 : 0 ≤ 4 * (ct.Xn : ℝ) * (C2.Mset ct).card := by positivity
  set Smax : ℝ := (24 / Δ + 1) * X ^ (0.91 : ℝ) with hSmax
  show ∑ x ∈ Finset.Ico (-(ct.Xn : ℤ)) (5 * ct.Xn), ∑ M ∈ C2.Mset ct,
      |C2.Wext ct 1 (x + ∑ h : Fin ct.H, ct.q h M * u h M + (ct.Q : ℤ) * y M) M
        - C2.Wext ct 1 x M| / C2.Z ct 1 / (4 * (ct.Xn : ℝ) * (C2.Mset ct).card)
      ≤ (24 / Δ + 1) * (1 + C) * X ^ (-(0.09 : ℝ))
  rw [Finset.sum_comm]
  calc ∑ M ∈ C2.Mset ct, ∑ x ∈ Finset.Ico (-(ct.Xn : ℤ)) (5 * ct.Xn),
      |C2.Wext ct 1 (x + ∑ h : Fin ct.H, ct.q h M * u h M + (ct.Q : ℤ) * y M) M
        - C2.Wext ct 1 x M| / C2.Z ct 1 / (4 * (ct.Xn : ℝ) * (C2.Mset ct).card)
      ≤ ∑ M ∈ C2.Mset ct,
          (4 * Smax * C2.W ct 1 0 M) / C2.Z ct 1 / (4 * (ct.Xn : ℝ) * (C2.Mset ct).card) := by
        refine Finset.sum_le_sum fun M hM => ?_
        rw [← Finset.sum_div, ← Finset.sum_div]
        refine div_le_div_of_nonneg_right (div_le_div_of_nonneg_right ?_ hZ0) hD0
        have h1 := stability_perM ct hctd M (∑ h : Fin ct.H, ct.q h M * u h M + (ct.Q : ℤ) * y M)
        have h2 := hS M hM
        have hw := stability_W_nonneg ct 0 M
        have h3 : 4 * |(((∑ h : Fin ct.H, ct.q h M * u h M + (ct.Q : ℤ) * y M : ℤ)) : ℝ)|
            * C2.W ct 1 0 M ≤ 4 * Smax * C2.W ct 1 0 M :=
          mul_le_mul_of_nonneg_right (by linarith) hw
        refine le_trans (le_of_eq ?_) (h1.trans h3)
        refine Finset.sum_congr rfl fun x _ => ?_
        congr 3
        ring
    _ = 4 * Smax * ∑ M ∈ C2.Mset ct,
          C2.W ct 1 0 M / C2.Z ct 1 / (4 * (ct.Xn : ℝ) * (C2.Mset ct).card) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun M _ => ?_
        ring
    _ ≤ 4 * Smax * ((1 + C) / (4 * X)) :=
        mul_le_mul_of_nonneg_left hmassM (by positivity)
    _ = (24 / Δ + 1) * (1 + C) * X ^ (-(0.09 : ℝ)) := by
        have e : X ^ (0.91 : ℝ) = X ^ (-(0.09 : ℝ)) * X := by
          rw [← Real.rpow_add_one hX0.ne']; norm_num
        rw [hSmax, e]
        field_simp


set_option maxHeartbeats 2000000 in
theorem samplingQU_of (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (D : ℕ)
    (hmass : MassQU b) (hstab : StabilityQU b) : SamplingQU b γ D := by
  have hreg := regimeQU_and hmass hstab
  intro m E hE a0 c0 l' ha1 ha2 hc0 hs
  obtain ⟨k0, hk⟩ := hreg m E hE a0 c0 l' ha1 ha2 hc0 hs
  refine ⟨k0, fun k hk0 hkl => ?_⟩
  obtain ⟨η0, hη0, H⟩ := hk k hk0 hkl
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hE.1
  have hlamv2 : lam 2 = 1 / 2000 := by unfold lam; norm_num
  set Δ2 : ℝ := 2 * lam 2 / (m : ℝ) ^ k with hΔ2def
  have hΔ2 : 0 < Δ2 := by rw [hΔ2def, hlamv2]; positivity
  refine ⟨min η0 (min (Δ2 / 10) (1 / 1000)),
    lt_min hη0 (lt_min (by positivity) (by norm_num)), fun η1 h1 h2 => ?_⟩
  have h2a : η1 < η0 := lt_of_lt_of_le h2 (min_le_left _ _)
  have h2b2 : η1 < Δ2 / 10 := lt_of_lt_of_le h2 ((min_le_right _ _).trans (min_le_left _ _))
  have h2c : η1 < 1 / 1000 := lt_of_lt_of_le h2 ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨χ0, hχ0, G⟩ := H η1 h1 h2a
  refine ⟨min χ0 1, lt_min hχ0 one_pos, fun χ hχ hχ' => ?_⟩
  obtain ⟨⟨cm, hcm, FM⟩, ⟨c2, hc2, FS⟩⟩ := G χ hχ (lt_of_lt_of_le hχ' (min_le_left _ _))
  have hχ1 : χ ≤ 1 := (lt_of_lt_of_le hχ' (min_le_right _ _)).le
  have hc : 0 < min (min cm c2) (1 / 20) := lt_min (lt_min hcm hc2) (by norm_num)
  refine ⟨min (min cm c2) (1 / 20), hc, fun P hd hlead CP hCP ν1 bands hbands => ?_⟩
  obtain ⟨Cm, hCm, νm, HM⟩ := FM P hd hlead CP hCP ν1 bands hbands
  obtain ⟨Cs, hCs, νs, HS⟩ := FS P hd hlead CP hCP ν1 bands hbands
  dsimp (config := { zeta := false }) only [withCP] at HM HS hbands ⊢
  have hE : HaightOK P.natDegree m E := by rw [hd]; exact hE
  have ha1 : lam P.natDegree ≤ a0 := by rw [hd]; exact ha1
  have ha2 : a0 ≤ 2 * lam P.natDegree := by rw [hd]; exact ha2
  have hlamv : lam P.natDegree = 1 / 2000 := by rw [hd]; exact hlamv2
  have hlam : 0 < lam P.natDegree := by rw [hlamv]; norm_num
  set Δ : ℝ := 2 * lam P.natDegree / (m : ℝ) ^ k with hΔdef
  have hΔ : 0 < Δ := by positivity
  have hΔΔ2 : Δ = Δ2 := by rw [hΔdef, hΔ2def, hd]
  have h2b : η1 < Δ / 10 := by rw [hΔΔ2]; exact h2b2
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
  obtain ⟨νb, hνb⟩ := tend 0.848 (by norm_num) (4 * HB + 1)
  refine ⟨8 * Cm + 4 * Cs + 8, by positivity,
    max (max ν1 (max CP 1)) (max (max νm νs) (max νa νb)), ?_⟩
  intro ν hν a a' ha ha' Rp hRp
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
  -- sizes of `b^{a_h}` (`a_h ≤ 3λν = .0015ν ≤ .002ν` at `d = 2`), `M`, `Q`, `H`
  have hal : ∀ h : Fin ct.H, (b : ℝ) ^ (ct.bd.a h) ≤ X ^ (1 / 500 : ℝ) := by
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
    show ((bands ν).a h : ℝ) ≤ 1 / 500 * ν
    rw [hae]
    refine (Nat.floor_le hlo).trans ?_
    have : lam P.natDegree * e / (m : ℝ) ^ k ≤ lam P.natDegree := by
      rw [mul_div_assoc]; nlinarith
    have hs3 : a0 + lam P.natDegree * e / (m : ℝ) ^ k ≤ 1 / 500 := by
      have ha2' := ha2
      rw [hlamv] at this ha2' ⊢
      linarith
    exact mul_le_mul_of_nonneg_right hs3 hν0
  have hMle : ∀ M ∈ C2.Mset ct, (M : ℝ) ≤ 2 * X ^ (1 / 20 : ℝ) := by
    intro M hM
    rw [C2.Mset, Finset.mem_Icc] at hM
    have h1 : (M : ℝ) ≤ 2 * ct.Xr ^ muQ :=
      (Nat.cast_le.2 hM.2).trans (Nat.floor_le (by unfold Ctx.Xr; positivity))
    rw [hXr, show muQ = (1 / 20 : ℝ) by unfold muQ; norm_num] at h1
    exact h1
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
  have hS : ∀ M ∈ C2.Mset ct, ∀ u ∈ ct.ubox, ∀ y < ct.Y,
      ((∑ h : Fin ct.H, ct.q h M * (u h : ℤ) + (ct.Q : ℤ) * y : ℤ) : ℝ) < ct.Xr ^ (0.95 : ℝ) ∧
      ∑ h : Fin ct.H, ct.q h M * (u h : ℤ) + (ct.Q : ℤ) * y ≤ ct.Xn := by
    intro M hM u hu y hy
    have hterm : ∀ h : Fin ct.H, ((ct.q h M * (u h : ℤ) : ℤ) : ℝ) ≤ 2 * X ^ (0.053 : ℝ) := by
      intro h
      have e1 : ((ct.q h M * (u h : ℤ) : ℤ) : ℝ) = (b : ℝ) ^ (ct.bd.a h) * M * u h := by
        unfold Ctx.q; push_cast; rfl
      rw [e1]
      have hp : X ^ (1 / 500 : ℝ) * (2 * X ^ (1 / 20 : ℝ)) * X ^ (1 / 1000 : ℝ)
          = 2 * X ^ (0.053 : ℝ) := by
        rw [show (0.053 : ℝ) = 1 / 500 + 1 / 20 + 1 / 1000 by norm_num,
          Real.rpow_add hX0, Real.rpow_add hX0]
        ring
      rw [← hp]
      have hu0 : (0 : ℝ) ≤ u h := by positivity
      have hM0 : (0 : ℝ) ≤ M := by positivity
      exact mul_le_mul (mul_le_mul (hal h) (hMle M hM) hM0 (by positivity)) (huX u hu h) hu0
        (by positivity)
    have hsum : ((∑ h : Fin ct.H, ct.q h M * (u h : ℤ) : ℤ) : ℝ) ≤ HB * (2 * X ^ (0.053 : ℝ)) := by
      rw [Int.cast_sum]
      calc ∑ h : Fin ct.H, ((ct.q h M * (u h : ℤ) : ℤ) : ℝ)
          ≤ ∑ h : Fin ct.H, 2 * X ^ (0.053 : ℝ) := Finset.sum_le_sum fun h _ => hterm h
        _ = (ct.H : ℝ) * (2 * X ^ (0.053 : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ HB * (2 * X ^ (0.053 : ℝ)) := mul_le_mul_of_nonneg_right hHle (by positivity)
    have hQy : (((ct.Q : ℤ) * y : ℤ) : ℝ) ≤ X ^ (0.901 : ℝ) := by
      push_cast
      have hp : X ^ (0.9 : ℝ) * X ^ (1 / 1000 : ℝ) = X ^ (0.901 : ℝ) := by
        rw [← Real.rpow_add hX0]; norm_num
      rw [← hp]
      exact mul_le_mul (hQ) (hyX y hy) (by positivity) (by positivity)
    have hsplit1 : X ^ (0.901 : ℝ) = X ^ (0.848 : ℝ) * X ^ (0.053 : ℝ) := by
      rw [← Real.rpow_add hX0]; norm_num
    have hsplit2 : X ^ (0.95 : ℝ) = X ^ (0.049 : ℝ) * X ^ (0.901 : ℝ) := by
      rw [← Real.rpow_add hX0]; norm_num
    have hp53 : 0 < X ^ (0.053 : ℝ) := by positivity
    have hp901 : 0 < X ^ (0.901 : ℝ) := by positivity
    have k1 : HB * (2 * X ^ (0.053 : ℝ)) ≤ X ^ (0.901 : ℝ) / 2 := by
      rw [hsplit1]
      have := mul_le_mul_of_nonneg_right hXb hp53.le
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
    have : ((∑ h : Fin ct.H, ct.q h M * (u h : ℤ) + (ct.Q : ℤ) * y : ℤ) : ℝ)
        ≤ ((ct.Xn : ℤ) : ℝ) := by
      rw [Int.cast_natCast, hXnr]; linarith
    exact_mod_cast this
  -- the sampling step at scale `ν`
  have hmain := sampling_atQ ct γ Rp a a' hXn1 ha ha' (Cm * X ^ (-cm)) (Cs * X ^ (-c2))
    (HM ν hνm).2 (fun u y hu hy => HS ν hνs u y hu hy) hu hy hS hR1 (hR1 _)
  have hF : ∑ n ∈ Ico a a', ct.F γ Rp n
      = ∑ n ∈ Ico a a', Spec.e (γ * (Spec.sb b (P.eval (n : ℤ)) : ℝ) + Rp.eval (n : ℝ)) := by
    refine Finset.sum_congr rfl fun n _ => ?_
    simp [Ctx.F, ct]
  rw [hF, hXnr, hXr] at hmain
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


set_option maxHeartbeats 1000000 in
theorem lawMassQU_of (b : ℕ) (hb : 2 ≤ b) (h4q : Eq4QU b) (hmq : MassQU b) : LawMassQU b := by
  have h := regimeQU_and h4q hmq
  intro m E hE a0 c0 l' ha1 ha2 hc0 hs
  obtain ⟨k0, hk⟩ := h m E hE a0 c0 l' ha1 ha2 hc0 hs
  refine ⟨k0, fun k hk1 hk2 => ?_⟩
  obtain ⟨η0, hη0, H⟩ := hk k hk1 hk2
  refine ⟨η0, hη0, fun η1 h1 h2 => ?_⟩
  obtain ⟨χ0, hχ0, G⟩ := H η1 h1 h2
  refine ⟨χ0, hχ0, fun χ hχ hχ' => ?_⟩
  obtain ⟨⟨c1, hc1, G1⟩, ⟨c, hc, G2⟩⟩ := G χ hχ hχ'
  intro P hd hlead CP hCP ν1 bands hbands Nmax
  obtain ⟨C1, hC1, ν01, H1⟩ := G1 P hd hlead CP hCP ν1 bands hbands
  obtain ⟨C, hC, ν02, H2⟩ := G2 P hd hlead CP hCP ν1 bands hbands
  dsimp (config := { zeta := false }) only [withCP] at H1 H2 ⊢
  have hlim : Filter.Tendsto (fun ν : ℕ => C * ((b : ℝ) ^ ν) ^ (-c)) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun ν : ℕ => (b : ℝ) ^ ν) Filter.atTop Filter.atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast hb)
    have h2 := (tendsto_rpow_neg_atTop hc).comp h1
    simpa using h2.const_mul C
  obtain ⟨ν03, H3⟩ := Filter.eventually_atTop.1 (hlim.eventually (gt_mem_nhds one_pos))
  refine ⟨max (max ν01 ν02) ν03, fun ν hν N _ => ?_⟩
  have hν1 : ν01 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hν
  have hν2 : ν02 ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hν
  have hν3 : ν03 ≤ ν := le_trans (le_max_right _ _) hν
  set ct : H4.Int.Ctx := ⟨b, P, ⟨m, E, a0, k, CP, η1, χ⟩, ν, bands ν⟩ with hct
  intro s hs
  have hZ : 1 ≤ C2.Z ct 1 := (H1 ν hν1).2.2
  have hm := (H2 ν hν2).1
  have hl := law_mass_ctx ct (by linarith) s hs
  have h3 := H3 ν hν3
  have h5 := (abs_le.1 hm).2
  exact le_trans hl (by linarith)

/-! ## Closed uniform nodes -/

theorem massQU_holds (b : ℕ) (hb : 2 ≤ b) : MassQU b := massQU_of b hb (eq4QU_holds b hb)

theorem stabilityQU_holds (b : ℕ) (hb : 2 ≤ b) : StabilityQU b :=
  stabilityQU_of b hb (massQU_holds b hb)

/-- **PROVED**: `SamplingQU` (uniform `claimQ_sampling`). -/
theorem samplingQU_holds (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (D : ℕ) : SamplingQU b γ D :=
  samplingQU_of b hb γ D (massQU_holds b hb) (stabilityQU_holds b hb)

/-- **PROVED**: `LawMassQU` (uniform `claimQ_law_mass`). -/
theorem lawMassQU_holds (b : ℕ) (hb : 2 ≤ b) : LawMassQU b :=
  lawMassQU_of b hb (eq4QU_holds b hb) (massQU_holds b hb)

/-- **G2, degree 2, current state**: the quadratic integer bound with `c` before `P`, from the
three remaining open uniform nodes `HighQU`, `Eq9QU`, `BlockDelQU`. -/
theorem integers_quadratic_uniform_of_high_eq9_blockDel (b : ℕ) (hb : 2 ≤ b) (γ : ℝ)
    (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ)
    (hH : HighQU b γ D) (h9 : Eq9QU b γ) (hbd : BlockDelQU b hb γ D) :
    ∃ c : ℝ, 0 < c ∧ ∀ P : ℤ[X], P.natDegree = 2 → 0 < P.leadingCoeff →
      ∃ C : ℝ, ∃ ν₀ : ℕ, ∀ ν : ℕ, ν₀ ≤ ν → ∀ a a' : ℕ, b ^ ν ≤ a → a' ≤ 2 * b ^ ν →
      ∀ R : ℝ[X], R.natDegree ≤ D →
        ‖∑ n ∈ Ico a a', Spec.e (γ * (Spec.sb b (P.eval (n : ℤ)) : ℝ) + R.eval (n : ℝ))‖
          ≤ C * ((b : ℝ) ^ ν) ^ (1 - c) :=
  integers_quadratic_uniform_of_open b hb γ hγ D (samplingQU_holds b hb γ D) hH h9 hbd
    (lawMassQU_holds b hb)

end

end H4.IntQU

#print axioms H4.IntQU.Zw_eq_one
#print axioms H4.IntQU.eq4QU_holds
#print axioms H4.IntQU.massQU_of
#print axioms H4.IntQU.stabilityQU_of
#print axioms H4.IntQU.samplingQU_of
#print axioms H4.IntQU.lawMassQU_of
#print axioms H4.IntQU.massQU_holds
#print axioms H4.IntQU.stabilityQU_holds
#print axioms H4.IntQU.samplingQU_holds
#print axioms H4.IntQU.lawMassQU_holds
#print axioms H4.IntQU.integers_quadratic_uniform_of_high_eq9_blockDel
