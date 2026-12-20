import DigitSums.H4.IntQUniformB
import DigitSums.H4.IntQC_high_bands_deleted

/-!
# G2 for degree 2: §6 (high bands deleted) in uniform form

Port of the Regime-level part of `IntQC_high_bands_deleted.lean` (`basics`, `ratio`, `sched`,
`range`, `finish`, `cauchy`, `cancel_point`, `guard_stage`, `cancel`, `proof`): each proof is the
three-way merge of the public degree-2 proof with the `d ≥ 3` uniform port in `H4.IntU`
(`hBasicsU_holds`, …, `highU_of_parts`), i.e. the same moves (savings, `p`, `Nmax` before `P`;
the band count through the explicit `⌈4(d+1)/Δ⌉` with the threshold `ν ≥ C_P`).  The ct-level
lemmas `H4.IntQ.high_bands_deleted_*` are used unchanged.  Statements carry a degree variable `d`
with `d = 2`.
-/

open Finset Polynomial
open scoped Classical

namespace H4.IntQU

open H4.Int
open H4.IntQ
open H4.IntU (withCP ForPU guard_countU)

noncomputable section

def Eq4QUd (b d : ℕ) : Prop :=
  RegimeQU d (fun pr => ∃ c1 : ℝ, 0 < c1 ∧ ForPU b d pr (fun _ cts => ∃ C : ℝ, 0 ≤ C ∧
      ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
        (∀ w ∈ ({1, 4} : Finset ℝ),
          ((4 * (cts ν).Xn : ℕ) : ℝ)⁻¹ * ∑ x ∈ Finset.range (4 * (cts ν).Xn),
            (((C2.Mset (cts ν)).card : ℝ)⁻¹ * ∑ M ∈ C2.Mset (cts ν), C2.W (cts ν) w x M
              - C2.Z (cts ν) w) ^ 2
          ≤ C * ((b : ℝ) ^ ν) ^ (-c1)) ∧
        C2.Z (cts ν) 4 ≤ C2.Z (cts ν) 1 ∧ 1 ≤ C2.Z (cts ν) 1))

theorem eq4QUd_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : d = 2) : Eq4QUd b d := by
  subst hd; exact eq4QU_holds b hb

def HighQUd (b d : ℕ) (γ : ℝ) (D : ℕ) : Prop :=
  RegimeQU d (fun pr => ∃ p : ℕ, 1 ≤ p ∧ ∃ Nmax : ℕ, ∃ c : ℝ, 0 < c ∧
    ForPU b d pr (fun _ cts => ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
      ∀ a a' : ℕ, b ^ ν ≤ a → a' ≤ 2 * b ^ ν → ∀ Rp : ℝ[X], Rp.natDegree ≤ D →
        ∃ N ≤ Nmax, ∃ s : Sched (cts ν).H N, (cts ν).SchedOK s ∧
          (C2.model (cts ν) γ Rp a a') ^ p
            ≤ C * C2.term (cts ν) s γ Rp + C * ((b : ℝ) ^ ν) ^ (-c)))

def HSchedQUd (b d : ℕ) : Prop :=
  RegimeQU d (fun pr => ∃ Nmax : ℕ, ForPU b d pr (fun _ cts => ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
      ∃ N ≤ Nmax, ∃ s : Sched (cts ν).H N, (cts ν).SchedOK s ∧
        claim_high_bands_deleted_INT (cts ν) s))

def HBasicsQUd (b d : ℕ) (γ : ℝ) : Prop :=
  RegimeQU d (fun pr => ForPU b d pr (fun _ cts => ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
      0 ≤ C2.Z (cts ν) 1 ∧ (∀ h, 1 ≤ (cts ν).R h) ∧ (∀ h, 1 ≤ (cts ν).G h) ∧ 1 ≤ (cts ν).Y ∧
      (∑ x ∈ Finset.range (4 * (cts ν).Xn), ∑ M ∈ C2.Mset (cts ν), C2.jw (cts ν) x M ≤ 2) ∧
      ∀ (a a' : ℕ) (Rp : ℝ[X]), 0 ≤ C2.model (cts ν) γ Rp a a' ∧ C2.model (cts ν) γ Rp a a' ≤ 2))

def HCauchyQUd (b d : ℕ) (γ : ℝ) : Prop :=
  RegimeQU d (fun pr => ∀ Nmax : ℕ, ∃ c : ℝ, 0 < c ∧ ForPU b d pr (fun _ cts => ∃ C : ℝ, 1 ≤ C ∧
      ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ Rp : ℝ[X], ∀ N ≤ Nmax, ∀ s : Sched (cts ν).H N,
        (cts ν).SchedOK s → claim_high_bands_deleted_INT (cts ν) s → ∀ k < N,
          high_bands_deleted_Phi (cts ν) s k k (claim_high_bands_deleted_hc (cts ν) s k) γ Rp ^ 2
            ≤ C * high_bands_deleted_Phi (cts ν) s (k + 1) k
                (claim_high_bands_deleted_hc (cts ν) s k) γ Rp + C * ((b : ℝ) ^ ν) ^ (-c)))

def HCancelQUd (b d : ℕ) (γ : ℝ) : Prop :=
  RegimeQU d (fun pr => ∀ Nmax : ℕ, ∃ c : ℝ, 0 < c ∧ ForPU b d pr (fun _ cts => ∃ C : ℝ, 0 ≤ C ∧
      ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ Rp : ℝ[X], ∀ N ≤ Nmax, ∀ s : Sched (cts ν).H N,
        (cts ν).SchedOK s → claim_high_bands_deleted_INT (cts ν) s → ∀ k < N,
          high_bands_deleted_Phi (cts ν) s (k + 1) k (claim_high_bands_deleted_hc (cts ν) s k) γ Rp
            ≤ high_bands_deleted_Phi (cts ν) s (k + 1) (k + 1)
                (claim_high_bands_deleted_hc (cts ν) s k) γ Rp + C * ((b : ℝ) ^ ν) ^ (-c)))

def HFinishQUd (b d : ℕ) (γ : ℝ) : Prop :=
  RegimeQU d (fun pr => ForPU b d pr (fun _ cts => ∀ Nmax : ℕ, ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
      ∀ Rp : ℝ[X], ∀ N ≤ Nmax, ∀ s : Sched (cts ν).H N,
        (cts ν).SchedOK s → claim_high_bands_deleted_INT (cts ν) s →
          high_bands_deleted_Phi (cts ν) s N N (cts ν).H γ Rp ≤ C2.term (cts ν) s γ Rp))

def HRangeQUd (b d : ℕ) : Prop :=
  RegimeQU d (fun pr => ForPU b d pr (fun P cts => ∀ Nmax : ℕ, ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
      ∀ N ≤ Nmax, ∀ s : Sched (cts ν).H N, ∀ x ∈ Finset.Ico ((cts ν).Xn : ℤ) (2 * (cts ν).Xn),
      ∀ M ∈ C2.Mset (cts ν), ∀ u ∈ (cts ν).ubox, ∀ t ∈ (cts ν).tbox s, ∀ t' ∈ (cts ν).tbox s,
      ∀ ω : Fin N → Bool, ∀ y < (cts ν).Y,
        0 ≤ P.eval ((cts ν).zc s x M u t t' ω + ((cts ν).Q : ℤ) * y) ∧
        P.eval ((cts ν).zc s x M u t t' ω + ((cts ν).Q : ℤ) * y)
          < (b : ℤ) ^ (P.natDegree * ν + (cts ν).pr.CP)))

def HRatioQUd (b d : ℕ) : Prop :=
  RegimeQU d (fun pr => ∃ c : ℝ, 0 < c ∧ ForPU b d pr (fun _ cts => ∃ C : ℝ, 0 ≤ C ∧
      ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ h < (cts ν).H,
        ((cts ν).G h : ℝ) / (cts ν).R h ≤ C * ((b : ℝ) ^ ν) ^ (-c)))

def HCancelPointQUd (b d : ℕ) (γ : ℝ) : Prop :=
  RegimeQU d (fun pr => ∃ c40 : ℝ, 0 < c40 ∧ ∀ c4 : ℝ, 0 < c4 → c4 < c40 →
    ForPU b d pr (fun P cts => ∀ Nmax : ℕ, ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ Rp : ℝ[X], ∀ N ≤ Nmax,
        ∀ s : Sched (cts ν).H N, (cts ν).SchedOK s → claim_high_bands_deleted_INT (cts ν) s →
        ∀ k : Fin N, ∀ (x : ℤ) (M : ℕ), M ∈ C2.Mset (cts ν) → ∀ (u : Fin (cts ν).H → ℕ),
        u ∈ (cts ν).ubox → ∀ t ∈ (cts ν).tbox s, ∀ t' ∈ (cts ν).tbox s,
        high_bands_deleted_lawK (cts ν) s ((k : ℕ) + 1) x M u t t' ≠ 0 →
          ‖claim_high_bands_deleted_inner (cts ν) s ((k : ℕ) + 1) k (s.band k) γ Rp x M u t t'‖ ≤
            ‖claim_high_bands_deleted_inner (cts ν) s ((k : ℕ) + 1) ((k : ℕ) + 1) (s.band k) γ Rp
                x M u t t'‖ + 2 * claim_high_bands_deleted_mfrac (cts ν) s k c4 x M u t t'))

def HGuardStageQUd (b d : ℕ) : Prop :=
  RegimeQU d (fun pr => ∃ c40 : ℝ, 0 < c40 ∧ ∀ c4 : ℝ, 0 < c4 → c4 < c40 → ∀ Nmax : ℕ,
    ∃ c : ℝ, 0 < c ∧ ForPU b d pr (fun _ cts => ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
        ∀ N ≤ Nmax, ∀ s : Sched (cts ν).H N, (cts ν).SchedOK s →
        claim_high_bands_deleted_INT (cts ν) s → ∀ k : Fin N,
          ∑ x ∈ Finset.Ico ((cts ν).Xn : ℤ) (2 * (cts ν).Xn), ∑ M ∈ C2.Mset (cts ν),
            ∑ u ∈ (cts ν).ubox, ∑ t ∈ (cts ν).tbox s, ∑ t' ∈ (cts ν).tbox s,
              high_bands_deleted_lawK (cts ν) s ((k : ℕ) + 1) x M u t t' *
                claim_high_bands_deleted_mfrac (cts ν) s k c4 x M u t t'
            ≤ C * ((b : ℝ) ^ ν) ^ (-c)))

theorem hbound_explicitQU (P : ℤ[X]) (hd : P.natDegree = 2) (pr : Prm)
    (hm : 1 ≤ pr.m) (ν1 : ℕ) (bands : ℕ → Bands)
    (hbands : ∀ ν, ν1 ≤ ν → BandsOK P pr ν (bands ν)) :
    ∀ ν, ν1 ≤ ν → pr.CP ≤ ν → 1 ≤ ν →
      (bands ν).H ≤ ⌈4 * ((P.natDegree : ℝ) + 1) / Dl P.natDegree pr⌉₊ := by
  have hd0 : (0 : ℝ) < P.natDegree := by exact_mod_cast (by omega : 0 < P.natDegree)
  have hm1 : (1 : ℝ) ≤ pr.m := by exact_mod_cast hm
  have hΔ : 0 < Dl P.natDegree pr := by unfold Dl lam; positivity
  intro ν hν hCPν hν1
  obtain ⟨hH1, hbot, htop, hcont, hlen⟩ := hbands ν hν
  have tele : ∀ n, n < (bands ν).H → ∑ h ∈ Finset.range (n + 1),
      (((bands ν).top h : ℝ) - (bands ν).bot h) = (bands ν).top n - (bands ν).bot 0 := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      rw [Finset.sum_range_succ, ih (by omega), hcont n (by omega)]
      ring
  have hsum := tele ((bands ν).H - 1) (by omega)
  rw [show (bands ν).H - 1 + 1 = (bands ν).H by omega, htop, hbot] at hsum
  have hlow : ∀ h ∈ Finset.range (bands ν).H,
      Dl P.natDegree pr * ν / 4 ≤ ((bands ν).top h : ℝ) - (bands ν).bot h :=
    fun h hh => (hlen h (Finset.mem_range.1 hh)).1
  have hcn := Finset.card_nsmul_le_sum _ _ _ hlow
  rw [Finset.card_range, nsmul_eq_mul, hsum] at hcn
  have hνr : (1 : ℝ) ≤ ν := by exact_mod_cast hν1
  have hCPr : (pr.CP : ℝ) ≤ ν := by exact_mod_cast hCPν
  have hA : (0 : ℝ) ≤ ((2 * Aex ν : ℕ) : ℝ) := by positivity
  push_cast at hcn hA
  have key : ((bands ν).H : ℝ) * (Dl P.natDegree pr * ν) ≤
      4 * (((P.natDegree : ℝ) + 1) * ν) := by nlinarith
  have hle : ((bands ν).H : ℝ) ≤ 4 * ((P.natDegree : ℝ) + 1) / Dl P.natDegree pr := by
    rw [le_div_iff₀ hΔ]
    have hν0 : (0 : ℝ) < ν := by linarith
    nlinarith
  exact Nat.cast_le.1 (hle.trans (Nat.le_ceil _))

theorem hParamsQUd (d : ℕ) (hd : d = 2) :
    RegimeQU d (fun pr => 0 < pr.η1 ∧ pr.η1 ≤ Dl d pr / 80 ∧ 0 < pr.χ ∧ pr.χ ≤ 1) := by
  intro m E hE a0 c0 l' ha1 ha2 hc0 hs
  have hm : (0 : ℝ) < m := by exact_mod_cast hE.1
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  refine ⟨0, fun k _ _ => ⟨2 * lam d / (m : ℝ) ^ k / 80, by unfold lam; positivity,
    fun η1 h1 h2 => ⟨1, one_pos, fun χ h3 h4 => ⟨h1, ?_, h3, h4.le⟩⟩⟩⟩
  show η1 ≤ 2 * lam d / (m : ℝ) ^ k / 80
  exact h2.le

theorem hMfactsQUd (d : ℕ) :
    RegimeQU d (fun pr => 1 ≤ pr.m ∧ lam d ≤ pr.a0 ∧ pr.a0 ≤ 2 * lam d) := by
  intro m E hE a0 c0 l' ha1 ha2 hc0 hs
  exact ⟨0, fun k _ _ => ⟨1, one_pos, fun η1 _ _ => ⟨1, one_pos, fun χ _ _ => ⟨hE.1, ha1, ha2⟩⟩⟩⟩

set_option maxHeartbeats 2000000 in
theorem hSchedQUd_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : d = 2) : HSchedQUd b d := by
  intro m E hE a0 c0 l' ha1 ha2 hc0 hs
  have hm : (0 : ℝ) < m := by exact_mod_cast hE.1
  have hd0' : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  refine ⟨0, fun k _ _ => ⟨2 * lam d / (m : ℝ) ^ k / 80, by unfold lam; positivity,
    fun η1 hη1 hη1' => ⟨1, one_pos, fun χ hχ hχ1 => ?_⟩⟩⟩
  set Δ : ℝ := 2 * lam d / (m : ℝ) ^ k with hΔe'
  have hΔ : 0 < Δ := by rw [hΔe']; unfold lam; positivity
  set Hmax : ℕ := ⌈4 * ((d : ℝ) + 1) / Δ⌉₊ with hHmaxdef
  set cs : ℝ := χ ^ (2 * Hmax + 1) * η1 with hcs
  have hcs0 : 0 < cs := by positivity
  set Kn : ℕ := ⌈3 * Δ / cs⌉₊ with hKn
  refine ⟨claim_high_bands_deleted_Bk Kn Hmax, ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  subst hPd
  dsimp (config := { zeta := false }) only [withCP] at hbands ⊢
  set pr : Prm := ⟨m, E, a0, k, CP, η1, χ⟩ with hpr
  have hΔdef : Δ = Dl P.natDegree pr := rfl
  have hΔe : Δ = 2 * lam P.natDegree / (m : ℝ) ^ k := rfl
  have hηΔ : η1 ≤ Δ / 80 := by rw [hΔe]; exact hη1'.le
  have hHmax : ∀ ν, ν1 ≤ ν → CP ≤ ν → 1 ≤ ν → (bands ν).H ≤ Hmax :=
    hbound_explicitQU P hd pr hE.1 ν1 bands hbands
  refine ⟨max (max ν1 (max CP 1)) (max ⌈2 / cs⌉₊ (⌈80 / (19 * Δ)⌉₊ + 1)), fun ν hν => ?_⟩
  have hν1 : ν1 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hν
  have hνCP : CP ≤ ν :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hν
  have hνone : 1 ≤ ν :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hν
  have hνc : ⌈2 / cs⌉₊ ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν
  have hνd : ⌈80 / (19 * Δ)⌉₊ + 1 ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hν
  have hH := hHmax ν hν1 hνCP hνone
  have hBOK := hbands ν hν1
  obtain ⟨hH1, hbot, htop, hcont, hlen⟩ := hBOK
  set ct : Ctx := ⟨b, P, pr, ν, bands ν⟩ with hct
  have hνr : (0 : ℝ) < ν := by exact_mod_cast (by omega : 0 < ν)
  -- word widths
  have hwd_lo : ∀ h : Fin ct.H, cs * ν ≤ ct.wd h := by
    intro h
    show χ ^ (2 * Hmax + 1) * η1 * ν ≤ χ * (χ ^ (2 * (h : ℕ)) * η1) * ν
    have hh : (h : ℕ) ≤ Hmax := by have := h.2; have : ct.H = (bands ν).H := rfl; omega
    have : χ ^ (2 * Hmax + 1) ≤ χ * χ ^ (2 * (h : ℕ)) := by
      rw [pow_succ, mul_comm]
      apply mul_le_mul_of_nonneg_left _ hχ.le
      exact pow_le_of_le_one' hχ.le hχ1.le (by omega)
    have := mul_le_mul_of_nonneg_right this hη1.le
    nlinarith
  have hwd_hi : ∀ h : Fin ct.H, ct.wd h ≤ Δ / 80 * ν := by
    intro h
    show χ * (χ ^ (2 * (h : ℕ)) * η1) * ν ≤ Δ / 80 * ν
    have h1 : χ ^ (2 * (h : ℕ)) ≤ 1 := pow_le_one₀ hχ.le hχ1.le
    have h2 : χ * (χ ^ (2 * (h : ℕ)) * η1) ≤ η1 := by
      have : χ ^ (2 * (h : ℕ)) * η1 ≤ η1 := by nlinarith
      nlinarith
    nlinarith
  have hwd2 : ∀ h : Fin ct.H, 2 ≤ ct.wd h := by
    intro h
    have := hwd_lo h
    have h2 : 2 / cs ≤ ν := (Nat.le_ceil _).trans (by exact_mod_cast hνc)
    have : 2 ≤ cs * ν := by rw [div_le_iff₀ hcs0] at h2; linarith
    linarith
  set ω0 : Fin ct.H → ℕ := fun h => ⌈ct.wd h⌉₊ with hω0
  have hω0lo : ∀ h : Fin ct.H, ct.wd h ≤ ω0 h := fun h => Nat.le_ceil _
  have hω0hi : ∀ h : Fin ct.H, (ω0 h : ℝ) < ct.wd h + 1 := fun h =>
    Nat.ceil_lt_add_one (by linarith [hwd2 h])
  have hω01 : ∀ h : Fin ct.H, 1 ≤ ω0 h := fun h => by
    have := hω0lo h; have := hwd2 h
    exact_mod_cast (show (1 : ℝ) ≤ ω0 h by linarith)
  have hlenlo : ∀ h : Fin ct.H, Δ * ν / 4 ≤ ((bands ν).top h : ℝ) - (bands ν).bot h :=
    fun h => (hlen h h.2).1
  have hfit : ∀ h : Fin ct.H, (bands ν).bot h + ω0 h ≤ (bands ν).top h := by
    intro h
    have h1 := hω0hi h
    have h2 := hwd_hi h
    have h3 := hlenlo h
    have h4 : 80 / (19 * Δ) < ν := by
      have := Nat.le_ceil (80 / (19 * Δ))
      have : ((⌈80 / (19 * Δ)⌉₊ : ℕ) : ℝ) + 1 ≤ ν := by exact_mod_cast hνd
      linarith
    have h5 : 80 < 19 * Δ * ν := by
      rw [div_lt_iff₀ (by positivity)] at h4; linarith
    have : ((bands ν).bot h : ℝ) + ω0 h ≤ (bands ν).top h := by nlinarith
    exact_mod_cast this
  set nW : Fin ct.H → ℕ := fun h => ((bands ν).top h - (bands ν).bot h) / ω0 h with hnW
  have hWd := fun h : Fin ct.H => H4.Int.claim_high_bands_deleted_words ((bands ν).bot h) ((bands ν).top h)
    (ω0 h) (hω01 h) (hfit h)
  have hnWK : ∀ h, nW h ≤ Kn := by
    intro h
    have h1 : nW h * ω0 h ≤ (bands ν).top h - (bands ν).bot h := Nat.div_mul_le_self _ _
    have h2 := (hlen h h.2).2.1
    rw [← hΔdef] at h2
    have h3 : ((bands ν).top h - (bands ν).bot h : ℕ) = ((bands ν).top h : ℝ) - (bands ν).bot h := by
      have := hfit h; push_cast [Nat.cast_sub (by omega : (bands ν).bot h ≤ (bands ν).top h)]; ring
    have h4 : (nW h : ℝ) * ω0 h ≤ 3 * Δ * ν := by
      have : ((nW h * ω0 h : ℕ) : ℝ) ≤ ((((bands ν).top h - (bands ν).bot h : ℕ)) : ℝ) := by
        exact_mod_cast h1
      push_cast at this; rw [h3] at this; linarith
    have h5 : cs * ν ≤ ω0 h := (hwd_lo h).trans (hω0lo h)
    have h6 : (nW h : ℝ) * (cs * ν) ≤ 3 * Δ * ν :=
      le_trans (mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg _)) h4
    have h7 : (nW h : ℝ) ≤ 3 * Δ / cs := by
      rw [le_div_iff₀ hcs0]; nlinarith
    exact_mod_cast h7.trans (Nat.le_ceil _)
  set st := H4.Int.claim_high_bands_deleted_stg nW ct.H with hst
  obtain ⟨J1, J2, J3, J4, J5⟩ := H4.Int.claim_high_bands_deleted_Inv_stg nW ct.H le_rfl
  have hN : st.S ≤ H4.Int.claim_high_bands_deleted_Bk Kn Hmax :=
    (H4.Int.claim_high_bands_deleted_stg_S nW Kn hnWK ct.H).trans (H4.Int.claim_high_bands_deleted_Bk_mono Kn hH)
  set sch : Sched ct.H st.S := ⟨st.band,
    fun i => H4.Int.claim_high_bands_deleted_wlo ((bands ν).bot (st.band i)) (ω0 (st.band i)) (st.word i),
    fun i => H4.Int.claim_high_bands_deleted_whi ((bands ν).bot (st.band i)) ((bands ν).top (st.band i))
      (ω0 (st.band i)) (st.word i), st.corner⟩ with hsch
  have hwp : ∀ i : Fin st.S, (bands ν).bot (st.band i) ≤ sch.lo i ∧ sch.lo i + ω0 (st.band i) ≤ sch.hi i ∧
      sch.hi i < sch.lo i + 2 * ω0 (st.band i) ∧ sch.hi i ≤ (bands ν).top (st.band i) :=
    fun i => (hWd (st.band i)).2.1 (st.word i) (J4 i)
  refine ⟨st.S, hN, sch, ?_, ?_⟩
  · intro i
    obtain ⟨w1, w2, w3, w4⟩ := hwp i
    refine ⟨w1, by have := hω01 (st.band i); omega, w4, ?_, fun j hj => J3 i j hj⟩
    have : ((sch.lo i + ω0 (st.band i) : ℕ) : ℝ) ≤ sch.hi i := by exact_mod_cast w2
    push_cast at this
    have := hω0lo (st.band i)
    show ct.wd (st.band i) ≤ (sch.hi i : ℝ) - sch.lo i
    linarith
  · refine ⟨J2, ?_, ?_⟩
    · intro i
      obtain ⟨w1, w2, w3, w4⟩ := hwp i
      have h1 : (sch.hi i : ℝ) < sch.lo i + 2 * ω0 (st.band i) := by exact_mod_cast w3
      have h2 := hω0hi (st.band i)
      have h3 := hwd2 (st.band i)
      show (sch.hi i : ℝ) - sch.lo i ≤ 3 * ct.wd (st.band i)
      linarith
    · intro ω
      have hmemd : ∀ w, w ∈ H4.Int.claim_high_bands_deleted_dels ct sch st.S ω ↔
          ∃ i : Fin st.S, H4.Int.claim_high_bands_deleted_actsS st i ω ∧ (sch.lo i, sch.hi i) = w := by
        intro w
        unfold H4.Int.claim_high_bands_deleted_dels
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, ⟨_, ha⟩, rfl⟩; exact ⟨i, ha, rfl⟩
        · rintro ⟨i, ha, rfl⟩; exact ⟨i, ⟨i.2, ha⟩, rfl⟩
      constructor
      · intro w hw
        obtain ⟨i, _, rfl⟩ := (hmemd w).1 hw
        obtain ⟨w1, w2, w3, w4⟩ := hwp i
        have hb := H4.Int.claim_high_bands_deleted_bot_ge P pr ν (bands ν) ⟨hH1, hbot, htop, hcont, hlen⟩
          (st.band i) (st.band i).2
        have ht := H4.Int.claim_high_bands_deleted_top_le P pr ν (bands ν) ⟨hH1, hbot, htop, hcont, hlen⟩
          (st.band i) (st.band i).2
        have := hω01 (st.band i)
        exact ⟨by show 2 * Aex ν ≤ _; omega, by omega, by show _ ≤ P.natDegree * ν + pr.CP; omega⟩
      · intro mm hm1 hm2
        obtain ⟨hb, ⟨hbH, hb1, hb2⟩, hbu⟩ := H4.Int.claim_high_bands_deleted_bands_tile P pr ν (bands ν)
          ⟨hH1, hbot, htop, hcont, hlen⟩ mm hm1 hm2
        set hbF : Fin ct.H := ⟨hb, hbH⟩ with hhbF
        obtain ⟨wi, ⟨hwi, hwi1, hwi2⟩, hwiu⟩ := (hWd hbF).2.2 mm hb1 hb2
        obtain ⟨i, hact, hbi, hwdi⟩ := J5 ω hbF (by have := hbF.2; exact this) wi hwi
        refine ⟨(sch.lo i, sch.hi i), ⟨(hmemd _).2 ⟨i, hact, rfl⟩, ?_, ?_⟩, ?_⟩
        · show H4.Int.claim_high_bands_deleted_wlo _ _ (st.word i) ≤ mm
          rw [hbi, hwdi]; exact hwi1
        · show mm < H4.Int.claim_high_bands_deleted_whi _ _ _ (st.word i)
          rw [hbi, hwdi]; exact hwi2
        · rintro w' ⟨hw', hw'1, hw'2⟩
          obtain ⟨i', _, rfl⟩ := (hmemd w').1 hw'
          obtain ⟨v1, v2, v3, v4⟩ := hwp i'
          have hband' : (st.band i' : ℕ) = hb := hbu (st.band i') ⟨(st.band i').2,
            le_trans v1 hw'1, lt_of_lt_of_le hw'2 v4⟩
          have hbF' : st.band i' = hbF := Fin.ext hband'
          have hword' : st.word i' = wi := by
            refine hwiu (st.word i') ⟨?_, ?_, ?_⟩
            · have := J4 i'; rw [hbF'] at this; exact this
            · have : sch.lo i' ≤ mm := hw'1
              simp only [hsch] at this; rw [hbF'] at this; exact this
            · have : mm < sch.hi i' := hw'2
              simp only [hsch] at this; rw [hbF'] at this; exact this
          show (sch.lo i', sch.hi i') = (sch.lo i, sch.hi i)
          simp only [hsch]
          rw [hbF', hword', hbi, hwdi]

theorem hBasicsQUd_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : d = 2) (γ : ℝ) : HBasicsQUd b d γ := by
  have H := regimeQU_and (eq4QUd_holds b hb d hd) (massQUd_holds b hb d hd)
  intro m E hE a0 c0 l' ha1 ha2 hc0 hs
  obtain ⟨k0, hk⟩ := H m E hE a0 c0 l' ha1 ha2 hc0 hs
  refine ⟨k0, fun k hk1 hk2 => ?_⟩
  obtain ⟨η0, hη0, H2⟩ := hk k hk1 hk2
  refine ⟨η0, hη0, fun η1 h1 h2 => ?_⟩
  obtain ⟨χ0, hχ0, G⟩ := H2 η1 h1 h2
  refine ⟨χ0, hχ0, fun χ h3 h4 => ?_⟩
  obtain ⟨⟨c1, hc1, G1⟩, ⟨c, hc, G2⟩⟩ := G χ h3 h4
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨C1, hC1, ν2, h4'⟩ := G1 P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨C, hC, ν3, h5⟩ := G2 P hPd hlead CP hCP ν1 bands hbands
  dsimp (config := { zeta := false }) only [withCP] at h4' h5 ⊢
  obtain ⟨ν4, h6⟩ := claim_high_bands_deleted_small b hb C c hc
  refine ⟨max ν2 (max ν3 ν4), fun ν hν => ?_⟩
  have hν2 : ν2 ≤ ν := le_trans (le_max_left _ _) hν
  have hν3 : ν3 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν
  have hν4 : ν4 ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hν
  set ct : Ctx := ⟨b, P, ⟨m, E, a0, k, CP, η1, χ⟩, ν, bands ν⟩ with hct
  have hb1 : 1 ≤ ct.b := by simp only [hct]; omega
  have hη : 0 ≤ ct.pr.η1 := by simp only [hct]; linarith
  have hZ : 0 ≤ (C2.Z ct) 1 := by linarith [(h4' ν hν2).2.2]
  have hjw : ∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ (C2.Mset ct), (C2.jw ct) x M ≤ 2 := by
    have hm := (h5 ν hν3).1
    have hsm := h6 ν hν4
    have := (abs_le.1 hm).2
    simp only [hct] at this ⊢
    linarith
  refine ⟨hZ, H4.Int.claim_high_bands_deleted_R_one_le ct hb1 hη,
    H4.Int.claim_high_bands_deleted_G_one_le' ct hb1 hη, H4.Int.claim_high_bands_deleted_R_one_le ct hb1 hη _,
    hjw, fun a a' Rp => ?_⟩
  have hterm : ∀ x ∈ Finset.range (4 * ct.Xn), ∀ M ∈ (C2.Mset ct),
      0 ≤ (C2.jw ct) x M * (if (a : ℝ) + ct.Xr ^ (0.95 : ℝ) ≤ x ∧ (x : ℝ) + ct.Xr ^ (0.95 : ℝ) ≤ a'
          then 1 else 0) *
        ‖((∏ h : Fin ct.H, (ct.R h : ℂ)) * ct.Y)⁻¹ *
          ∑ u ∈ ct.ubox, ∑ y ∈ Finset.range ct.Y, ct.F γ Rp (ct.pos x M u y)‖ ∧
      (C2.jw ct) x M * (if (a : ℝ) + ct.Xr ^ (0.95 : ℝ) ≤ x ∧ (x : ℝ) + ct.Xr ^ (0.95 : ℝ) ≤ a'
          then 1 else 0) *
        ‖((∏ h : Fin ct.H, (ct.R h : ℂ)) * ct.Y)⁻¹ *
          ∑ u ∈ ct.ubox, ∑ y ∈ Finset.range ct.Y, ct.F γ Rp (ct.pos x M u y)‖ ≤ (C2.jw ct) x M := by
    intro x _ M _
    have hj := high_bands_deleted_jw_nonneg ct hZ x M
    have hn := H4.Int.claim_high_bands_deleted_avg_le_one ct (fun u y => ct.F γ Rp (ct.pos x M u y))
      (fun u y => by unfold Ctx.F; rw [H4.norm_e])
    have hi0 : (0 : ℝ) ≤ (if (a : ℝ) + ct.Xr ^ (0.95 : ℝ) ≤ x ∧ (x : ℝ) + ct.Xr ^ (0.95 : ℝ) ≤ a'
          then 1 else 0) := by split_ifs <;> norm_num
    have hi1 : (if (a : ℝ) + ct.Xr ^ (0.95 : ℝ) ≤ x ∧ (x : ℝ) + ct.Xr ^ (0.95 : ℝ) ≤ a'
          then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
    refine ⟨by positivity, ?_⟩
    calc _ ≤ (C2.jw ct) x M * 1 * 1 := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hi1 hj) hn (norm_nonneg _) (by positivity)
      _ = (C2.jw ct) x M := by ring
  constructor
  · unfold C2.model
    exact Finset.sum_nonneg fun x hx => Finset.sum_nonneg fun M hM => (hterm x hx M hM).1
  · have hle : (C2.model ct) γ Rp a a' ≤
        ∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ (C2.Mset ct), (C2.jw ct) x M := by
      unfold C2.model
      exact Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun M hM => (hterm x hx M hM).2
    exact hle.trans hjw

set_option maxHeartbeats 2000000 in
theorem hRangeQUd_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : d = 2) : HRangeQUd b d := by
  intro m E hE a0 c0 l' ha1 ha2 hc0 hs
  refine ⟨0, fun k _ _ => ⟨1 / 100, by norm_num, fun η1 hη1 hη1' =>
    ⟨1, one_pos, fun χ hχ hχ1 => ?_⟩⟩⟩
  intro P hPd hlead CP hCP ν1 bands hbands Nmax
  subst hPd
  dsimp (config := { zeta := false }) only [withCP] at hbands ⊢
  set pr : Prm := ⟨m, E, a0, k, CP, η1, χ⟩ with hpr
  set d := P.natDegree with hdd
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hE.1
  have hΔ : 0 < Dl d pr := by
    unfold Dl lam; simp only [hpr]; positivity
  set Hmax : ℕ := ⌈4 * ((d : ℝ) + 1) / Dl d pr⌉₊ with hHmax
  have hHb : ∀ ν, ν1 ≤ ν → CP ≤ ν → 1 ≤ ν → (bands ν).H ≤ Hmax := by
    intro ν hν hCPν hν1
    obtain ⟨hH1, hbot, htop, hcont, hlen⟩ := hbands ν hν
    have tele : ∀ n, n < (bands ν).H → ∑ h ∈ Finset.range (n + 1),
        (((bands ν).top h : ℝ) - (bands ν).bot h) = (bands ν).top n - (bands ν).bot 0 := by
      intro n
      induction n with
      | zero => intro _; simp
      | succ n ih =>
        intro hn
        rw [Finset.sum_range_succ, ih (by omega), hcont n (by omega)]
        ring
    have hsum := tele ((bands ν).H - 1) (by omega)
    rw [show (bands ν).H - 1 + 1 = (bands ν).H by omega, htop, hbot] at hsum
    have hlow : ∀ h ∈ Finset.range (bands ν).H,
        Dl d pr * ν / 4 ≤ ((bands ν).top h : ℝ) - (bands ν).bot h :=
      fun h hh => (hlen h (Finset.mem_range.1 hh)).1
    have hcn := Finset.card_nsmul_le_sum _ _ _ hlow
    rw [Finset.card_range, nsmul_eq_mul, hsum] at hcn
    have hνr : (1 : ℝ) ≤ ν := by exact_mod_cast hν1
    have hCPr : (CP : ℝ) ≤ ν := by exact_mod_cast hCPν
    have hA : (0 : ℝ) ≤ ((2 * Aex ν : ℕ) : ℝ) := by positivity
    push_cast at hcn hA
    have key : ((bands ν).H : ℝ) * (Dl d pr * ν) ≤ 4 * (((d : ℝ) + 1) * ν) := by
      nlinarith
    have hle : ((bands ν).H : ℝ) ≤ 4 * ((d : ℝ) + 1) / Dl d pr := by
      rw [le_div_iff₀ hΔ]
      have hν0 : (0 : ℝ) < ν := by linarith
      nlinarith
    exact Nat.cast_le.1 (hle.trans (Nat.le_ceil _))
  -- exponents
  have hlam : lam d ≤ 1 / 2000 := by
    unfold lam
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (2 : ℝ) ≤ d := by have h2 : d = 2 := hd; rw [h2]; norm_num
    nlinarith
  have hlam0 : 0 ≤ lam d := by unfold lam; positivity
  have hmu : muQ ≤ 1 / 20 := by unfold muQ; norm_num
  have hmu0 : 0 ≤ muQ := by unfold muQ; norm_num
  set e1 : ℝ := 3 * lam d + muQ with he1
  have he1le : e1 + η1 ≤ 0.91 := by rw [he1]; linarith
  have he2le : (0.9 : ℝ) + η1 ≤ 0.91 := by linarith
  set K : ℝ := 2 * (Hmax : ℝ) + 2 * Nmax + 1 with hK
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have ht1 : Filter.Tendsto (fun ν : ℕ => ((b : ℝ) ^ ν) ^ (0.09 : ℝ)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp (tendsto_pow_atTop_atTop_of_one_lt hb1)
  obtain ⟨νa, hνa⟩ := Filter.eventually_atTop.1 (ht1.eventually_ge_atTop (2 * K))
  obtain ⟨r0, hr0⟩ := H4.Int.claim_high_bands_deleted_P_nonneg P (by omega) hlead
  have ht2 : Filter.Tendsto (fun ν : ℕ => ((b : ℝ) ^ ν)) Filter.atTop Filter.atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hb1
  obtain ⟨νr, hνr⟩ := Filter.eventually_atTop.1 (ht2.eventually_ge_atTop (2 * |r0|))
  refine ⟨max (max ν1 (max CP 1)) (max νa νr), fun ν hν => ?_⟩
  have hν1 : ν1 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hν
  have hνCP : CP ≤ ν :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hν
  have hνone : 1 ≤ ν :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hν
  have hνa' : νa ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν
  have hνr' : νr ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hν
  have hH := hHb ν hν1 hνCP hνone
  set ct : Ctx := ⟨b, P, pr, ν, bands ν⟩ with hct
  intro N hN s x hx M hM u hu t ht t' ht' ω y hy
  set X : ℝ := (b : ℝ) ^ ν with hX
  have hX1 : 1 ≤ X := one_le_pow₀ hb1.le
  have hX0 : 0 < X := by linarith
  have hXr : ct.Xr = X := rfl
  have hBOK := hbands ν hν1
  -- the pieces
  have hq : ∀ h : Fin ct.H, (ct.q h M : ℝ) ≤ 2 * X ^ e1 := by
    intro h
    have ha := H4.Int.claim_high_bands_deleted_a_le P pr ν (bands ν) hE ha1 ha2 hBOK h h.2
    have hbp : (b : ℝ) ^ ((bands ν).a h) ≤ X ^ (3 * lam d) :=
      H4.Int.claim_high_bands_deleted_rpow_nat b (by omega) _ ν _ ha
    have hMle : (M : ℝ) ≤ 2 * X ^ muQ := by
      have := (Finset.mem_Icc.1 hM).2
      have h2 : (0 : ℝ) ≤ 2 * X ^ muQ := by positivity
      exact (Nat.cast_le.2 this).trans (Nat.floor_le h2)
    show (((b : ℤ) ^ ((bands ν).a h) * (M : ℤ) : ℤ) : ℝ) ≤ 2 * X ^ e1
    push_cast
    rw [he1, Real.rpow_add hX0]
    calc (b : ℝ) ^ ((bands ν).a h) * M ≤ X ^ (3 * lam d) * (2 * X ^ muQ) :=
          mul_le_mul hbp hMle (by positivity) (by positivity)
      _ = 2 * (X ^ (3 * lam d) * X ^ muQ) := by ring
  have hηh : ∀ h : ℕ, ct.η h ≤ η1 := by
    intro h
    show χ ^ (2 * h) * η1 ≤ η1
    have : χ ^ (2 * h) ≤ 1 := pow_le_one₀ hχ.le hχ1.le
    nlinarith
  have hηh0 : ∀ h : ℕ, 0 ≤ ct.η h := fun h => by
    show 0 ≤ χ ^ (2 * h) * η1
    positivity
  have hXrn : 0 ≤ ct.Xr := by rw [hXr]; exact hX0.le
  have hR : ∀ h : ℕ, (ct.R h : ℝ) ≤ X ^ η1 := by
    intro h
    refine (Nat.floor_le (Real.rpow_nonneg hXrn _)).trans ?_
    exact Real.rpow_le_rpow_of_exponent_le hX1 (hηh h)
  have hG : ∀ h : ℕ, (ct.G h : ℝ) ≤ X ^ η1 := by
    intro h
    refine (Nat.floor_le (Real.rpow_nonneg hXrn _)).trans ?_
    exact Real.rpow_le_rpow_of_exponent_le hX1 (by linarith [hηh h, hηh0 h])
  have hQ : (ct.Q : ℝ) ≤ X ^ (0.9 : ℝ) := by
    show ((b ^ Aex ν : ℕ) : ℝ) ≤ X ^ (0.9 : ℝ)
    push_cast
    apply H4.Int.claim_high_bands_deleted_rpow_nat b (by omega)
    exact Nat.floor_le (by positivity)
  have hE1 : X ^ (e1 + η1) ≤ X ^ (0.91 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 he1le
  have hE2 : X ^ ((0.9 : ℝ) + η1) ≤ X ^ (0.91 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 he2le
  -- the displacement
  have hS1 : |((∑ h : Fin ct.H, ct.q h M * (u h : ℤ) : ℤ) : ℝ)| ≤ Hmax * (2 * X ^ (0.91 : ℝ)) := by
    push_cast
    calc _ ≤ ∑ h : Fin ct.H, |(ct.q h M : ℝ) * (u h : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ h : Fin ct.H, 2 * X ^ (0.91 : ℝ) := by
          refine Finset.sum_le_sum fun h _ => ?_
          have hu' : (u h : ℝ) ≤ X ^ η1 := by
            have := (Fintype.mem_piFinset.1 hu) h
            exact (Nat.cast_le.2 (Finset.mem_range.1 this).le).trans (hR h)
          have hq0 : (0 : ℝ) ≤ ct.q h M := by
            show (0 : ℝ) ≤ (((b : ℤ) ^ ((bands ν).a h) * (M : ℤ) : ℤ) : ℝ)
            push_cast; positivity
          rw [abs_of_nonneg (mul_nonneg hq0 (Nat.cast_nonneg _))]
          calc (ct.q h M : ℝ) * u h ≤ 2 * X ^ e1 * X ^ η1 :=
                mul_le_mul (hq h) hu' (Nat.cast_nonneg _) (by positivity)
            _ = 2 * X ^ (e1 + η1) := by rw [mul_assoc, ← Real.rpow_add hX0]
            _ ≤ 2 * X ^ (0.91 : ℝ) := by linarith
      _ = ct.H * (2 * X ^ (0.91 : ℝ)) := by simp
      _ ≤ Hmax * (2 * X ^ (0.91 : ℝ)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast hH
  have hS2 : |((∑ i : Fin N, (if ω i then ct.q (s.band i) M * ((t i : ℤ) - t' i) else 0) : ℤ) : ℝ)|
      ≤ Nmax * (2 * X ^ (0.91 : ℝ)) := by
    push_cast
    calc _ ≤ ∑ i : Fin N, |(if ω i then (ct.q (s.band i) M : ℝ) * ((t i : ℝ) - t' i) else 0)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin N, 2 * X ^ (0.91 : ℝ) := by
          refine Finset.sum_le_sum fun i _ => ?_
          split_ifs
          · have hti : (t i : ℝ) ≤ X ^ η1 :=
              (Nat.cast_le.2 (Finset.mem_range.1 ((Fintype.mem_piFinset.1 ht) i)).le).trans (hG _)
            have hti' : (t' i : ℝ) ≤ X ^ η1 :=
              (Nat.cast_le.2 (Finset.mem_range.1 ((Fintype.mem_piFinset.1 ht') i)).le).trans (hG _)
            have hd' : |(t i : ℝ) - t' i| ≤ X ^ η1 := by
              rw [abs_le]; constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (t i),
                Nat.cast_nonneg (α := ℝ) (t' i)]
            have hq0 : (0 : ℝ) ≤ ct.q (s.band i) M := by
              show (0 : ℝ) ≤ (((b : ℤ) ^ ((bands ν).a (s.band i)) * (M : ℤ) : ℤ) : ℝ)
              push_cast; positivity
            rw [abs_mul, abs_of_nonneg hq0]
            calc (ct.q (s.band i) M : ℝ) * |(t i : ℝ) - t' i| ≤ 2 * X ^ e1 * X ^ η1 :=
                  mul_le_mul (hq _) hd' (abs_nonneg _) (by positivity)
              _ = 2 * X ^ (e1 + η1) := by rw [mul_assoc, ← Real.rpow_add hX0]
              _ ≤ 2 * X ^ (0.91 : ℝ) := by linarith
          · simp; positivity
      _ = N * (2 * X ^ (0.91 : ℝ)) := by simp
      _ ≤ Nmax * (2 * X ^ (0.91 : ℝ)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast hN
  have hS3 : |(((ct.Q : ℤ) * (y : ℤ) : ℤ) : ℝ)| ≤ X ^ (0.91 : ℝ) := by
    push_cast
    rw [abs_of_nonneg (by positivity)]
    have hy' : (y : ℝ) ≤ X ^ η1 := (Nat.cast_le.2 hy.le).trans (hR _)
    calc (ct.Q : ℝ) * y ≤ X ^ (0.9 : ℝ) * X ^ η1 :=
          mul_le_mul hQ hy' (Nat.cast_nonneg _) (by positivity)
      _ = X ^ ((0.9 : ℝ) + η1) := by rw [Real.rpow_add hX0]
      _ ≤ _ := hE2
  -- the position
  set n : ℤ := ct.zc s x M u t t' ω + (ct.Q : ℤ) * y with hn
  have hnx : |(n : ℝ) - x| ≤ K * X ^ (0.91 : ℝ) := by
    have e : (n : ℝ) - x = ((∑ h : Fin ct.H, ct.q h M * (u h : ℤ) : ℤ) : ℝ) +
        ((∑ i : Fin N, (if ω i then ct.q (s.band i) M * ((t i : ℤ) - t' i) else 0) : ℤ) : ℝ) +
        (((ct.Q : ℤ) * (y : ℤ) : ℤ) : ℝ) := by
      rw [hn]; unfold Ctx.zc; push_cast; ring
    rw [e]
    calc _ ≤ |((∑ h : Fin ct.H, ct.q h M * (u h : ℤ) : ℤ) : ℝ)| +
          |((∑ i : Fin N, (if ω i then ct.q (s.band i) M * ((t i : ℤ) - t' i) else 0) : ℤ) : ℝ)| +
          |(((ct.Q : ℤ) * (y : ℤ) : ℤ) : ℝ)| := abs_add_three _ _ _
      _ ≤ Hmax * (2 * X ^ (0.91 : ℝ)) + Nmax * (2 * X ^ (0.91 : ℝ)) + X ^ (0.91 : ℝ) := by
          linarith
      _ = K * X ^ (0.91 : ℝ) := by rw [hK]; ring
  have hsmall : K * X ^ (0.91 : ℝ) ≤ X / 2 := by
    have h1 := hνa ν hνa'
    have hsplit : X = X ^ (0.91 : ℝ) * X ^ (0.09 : ℝ) := by
      rw [← Real.rpow_add hX0]; norm_num
    have h91 : 0 ≤ X ^ (0.91 : ℝ) := by positivity
    have : K * X ^ (0.91 : ℝ) * 2 ≤ X ^ (0.91 : ℝ) * X ^ (0.09 : ℝ) := by
      nlinarith [mul_le_mul_of_nonneg_left h1 h91]
    rw [← hsplit] at this
    linarith
  have hxr : (ct.Xn : ℝ) = X := by show ((b ^ ν : ℕ) : ℝ) = X; push_cast; rfl
  have hx1 : X ≤ (x : ℝ) := by
    have := (Finset.mem_Ico.1 hx).1
    rw [← hxr]; exact_mod_cast this
  have hx2 : (x : ℝ) < 2 * X := by
    have := (Finset.mem_Ico.1 hx).2
    rw [← hxr]; exact_mod_cast this
  have hn1 : X / 2 ≤ (n : ℝ) := by
    have := (abs_le.1 hnx).1; linarith
  have hn2 : (n : ℝ) ≤ 4 * X := by
    have := (abs_le.1 hnx).2; linarith
  constructor
  · apply hr0 n
    have := hνr ν hνr'
    have : r0 ≤ |r0| := le_abs_self _
    linarith
  · have hn0 : 0 ≤ n := by
      have : (0 : ℝ) ≤ n := by linarith
      exact_mod_cast this
    have hn4 : n ≤ 4 * (b : ℤ) ^ ν := by
      have : (n : ℝ) ≤ 4 * ((b : ℤ) ^ ν : ℤ) := by push_cast; rw [← hX]; exact hn2
      exact_mod_cast this
    have := hCP ν n hn0 hn4
    exact lt_of_le_of_lt (le_abs_self _) this

set_option maxHeartbeats 2000000 in
theorem hFinishQUd_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : d = 2) (γ : ℝ) : HFinishQUd b d γ := by
  intro m E hE a0 c0 l' ha1 ha2 hc0 hs
  obtain ⟨k0, hk⟩ := hRangeQUd_holds b hb d hd m E hE a0 c0 l' ha1 ha2 hc0 hs
  refine ⟨k0, fun k hk1 hk2 => ?_⟩
  obtain ⟨η0, hη0, H⟩ := hk k hk1 hk2
  refine ⟨η0, hη0, fun η1 hη1a hη1b => ?_⟩
  obtain ⟨χ0, hχ0, G⟩ := H η1 hη1a hη1b
  refine ⟨χ0, hχ0, fun χ hχa hχb => ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands Nmax
  obtain ⟨ν0, h0⟩ := G χ hχa hχb P hPd hlead CP hCP ν1 bands hbands Nmax
  dsimp (config := { zeta := false }) only [withCP] at h0 ⊢
  set pr : Prm := ⟨m, E, a0, k, CP, η1, χ⟩ with hpr
  refine ⟨ν0, fun ν hν => ?_⟩
  set ct : Ctx := ⟨b, P, pr, ν, bands ν⟩ with hct
  intro Rp N hN s _ hsINT
  apply le_of_eq
  have hbct : 2 ≤ ct.b := hb
  unfold high_bands_deleted_Phi C2.term
  rw [show (2 * (ct.Xn : ℤ)) = ((2 * ct.Xn : ℕ) : ℤ) by push_cast; ring,
    H4.Int.claim_high_bands_deleted_Ico_cast]
  apply Finset.sum_congr rfl; intro x hx'
  have hx : (x : ℤ) ∈ Finset.Ico (ct.Xn : ℤ) (2 * ct.Xn) := by
    rw [Finset.mem_Ico] at hx' ⊢
    exact ⟨by exact_mod_cast hx'.1, by push_cast at hx'; exact_mod_cast hx'.2⟩
  apply Finset.sum_congr rfl; intro M hM
  apply Finset.sum_congr rfl; intro u hu
  apply Finset.sum_congr rfl; intro t ht
  apply Finset.sum_congr rfl; intro t' ht'
  have hlaw : high_bands_deleted_lawK ct s N x M u t t' = (C2.lawW ct) s x M u t t' := by
    unfold high_bands_deleted_lawK C2.lawW
    exact congrArg (HMul.hMul _) (Finset.prod_congr rfl fun i _ => if_pos i.2)
  have hT : H4.Int.claim_high_bands_deleted_T ct ct.H u = {u} := by
    rw [H4.Int.claim_high_bands_deleted_T_eq ct ct.H u hu]
    rw [show (fun h : Fin ct.H => if (h : ℕ) < ct.H then ({u h} : Finset ℕ) else Finset.range (ct.R h))
        = fun h => {u h} from funext fun h => if_pos h.2]
    exact Fintype.piFinset_singleton u
  have hPc : H4.Int.claim_high_bands_deleted_Pc ct ct.H = 1 := by
    unfold H4.Int.claim_high_bands_deleted_Pc
    exact Finset.prod_eq_one fun h _ => if_neg (by have := h.2; omega)
  have hω : (Finset.univ.filter fun ω : Fin N → Bool => ∀ i : Fin N, N ≤ (i : ℕ) → ω i = false)
      = Finset.univ := Finset.filter_true_of_mem fun ω _ i hi => absurd i.2 (by omega)
  have hinner : H4.Int.claim_high_bands_deleted_inner ct s N N ct.H γ Rp x M u t t' =
      ((ct.Y : ℂ))⁻¹ * ∑ y ∈ Finset.range ct.Y,
        ∏ ω : Fin N → Bool, cpow ω (ct.Flow γ Rp (ct.zc s x M u t t' ω + (ct.Q : ℤ) * y)) := by
    rw [H4.Int.claim_high_bands_deleted_inner_eq, hT, Finset.sum_singleton, hPc, one_mul]
    unfold H4.Int.claim_high_bands_deleted_S
    rw [hω]
    push_cast
    refine congrArg (HMul.hMul _) (Finset.sum_congr rfl fun y hy => Finset.prod_congr rfl fun ω _ => ?_)
    have hr := h0 ν hν N hN s x hx M hM u hu t ht t' ht' ω y (Finset.mem_range.1 hy)
    rw [H4.Int.claim_high_bands_deleted_Fd_eq_Flow ct hbct s ω γ Rp _ (hsINT.2.2 ω).1 (hsINT.2.2 ω).2
      hr.1 hr.2]
  rw [hlaw, hinner]
  rfl

set_option maxHeartbeats 2000000 in
theorem hRatioQUd_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : d = 2) : HRatioQUd b d := by
  intro m E hE a0 c0 l' ha1 ha2 hc0 hs
  refine ⟨0, fun k _ _ => ⟨1, one_pos, fun η1 hη1 _ => ⟨1, one_pos, fun χ hχ _ => ?_⟩⟩⟩
  set Hmax : ℕ := ⌈4 * ((d : ℝ) + 1) / (2 * lam d / (m : ℝ) ^ k)⌉₊ with hHmax
  set χm : ℝ := min 1 χ with hχm
  have hχm0 : 0 < χm := lt_min one_pos hχ
  have hχm1 : χm ≤ 1 := min_le_left _ _
  set ηs : ℝ := χm ^ (2 * Hmax) * η1 with hηs
  have hηs : 0 < ηs := by positivity
  refine ⟨ηs / 2, by positivity, ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  subst hPd
  dsimp (config := { zeta := false }) only [withCP] at hbands ⊢
  set pr : Prm := ⟨m, E, a0, k, CP, η1, χ⟩ with hpr
  have hHb : ∀ ν, ν1 ≤ ν → CP ≤ ν → 1 ≤ ν → (bands ν).H ≤ Hmax :=
    hbound_explicitQU P hd pr hE.1 ν1 bands hbands
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have ht : Filter.Tendsto (fun ν : ℕ => ((b : ℝ) ^ ν) ^ ηs) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hηs).comp (tendsto_pow_atTop_atTop_of_one_lt hb1)
  obtain ⟨νa, hνa⟩ := Filter.eventually_atTop.1 (ht.eventually_ge_atTop 2)
  refine ⟨2, by norm_num, max (max ν1 (max CP 1)) νa, fun ν hν h hh => ?_⟩
  have hν1 : ν1 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hν
  have hνCP : CP ≤ ν :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hν
  have hνone : 1 ≤ ν :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hν
  have hνa' : νa ≤ ν := le_trans (le_max_right _ _) hν
  have hH := hHb ν hν1 hνCP hνone
  have hhH : h < (bands ν).H := hh
  set X : ℝ := (b : ℝ) ^ ν with hX
  have hX1 : 1 ≤ X := one_le_pow₀ hb1.le
  have hX0 : 0 < X := by linarith
  set ηh : ℝ := χ ^ (2 * h) * η1 with hηh
  have hηle : ηs ≤ ηh := by
    apply mul_le_mul_of_nonneg_right _ hη1.le
    calc χm ^ (2 * Hmax) ≤ χm ^ (2 * h) := pow_le_of_le_one' hχm0.le hχm1 (by omega)
      _ ≤ χ ^ (2 * h) := pow_le_pow_left₀ hχm0.le (min_le_right _ _) _
  have hηh0 : 0 < ηh := lt_of_lt_of_le hηs hηle
  have h2 : 2 ≤ X ^ ηh := (hνa ν hνa').trans (Real.rpow_le_rpow_of_exponent_le hX1 hηle)
  have eG : ((⟨b, P, pr, ν, bands ν⟩ : Ctx).G h : ℝ) = (⌊X ^ (ηh / 2)⌋₊ : ℝ) := rfl
  have eR : ((⟨b, P, pr, ν, bands ν⟩ : Ctx).R h : ℝ) = (⌊X ^ ηh⌋₊ : ℝ) := rfl
  show ((⟨b, P, pr, ν, bands ν⟩ : Ctx).G h : ℝ) / (⟨b, P, pr, ν, bands ν⟩ : Ctx).R h ≤ 2 * X ^ (-(ηs / 2))
  rw [eG, eR]
  have hGle : (⌊X ^ (ηh / 2)⌋₊ : ℝ) ≤ X ^ (ηh / 2) := Nat.floor_le (by positivity)
  have hRge : X ^ ηh / 2 ≤ (⌊X ^ ηh⌋₊ : ℝ) := by
    have := Nat.sub_one_lt_floor (X ^ ηh); linarith
  have hsq : X ^ ηh = X ^ (ηh / 2) * X ^ (ηh / 2) := by
    rw [← Real.rpow_add hX0]; congr 1; ring
  have hh0 : 0 < X ^ (ηh / 2) := Real.rpow_pos_of_pos hX0 _
  have hRpos : 0 < (⌊X ^ ηh⌋₊ : ℝ) := by linarith
  have hneg : X ^ (-(ηh / 2)) = (X ^ (ηh / 2))⁻¹ := Real.rpow_neg hX0.le _
  have hmono : X ^ (-(ηh / 2)) ≤ X ^ (-(ηs / 2)) :=
    Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  rw [div_le_iff₀ hRpos]
  have h1 : X ^ (ηh / 2) ≤ 2 * X ^ (-(ηh / 2)) * (X ^ ηh / 2) := by
    rw [hneg, hsq]; field_simp; rfl
  calc (⌊X ^ (ηh / 2)⌋₊ : ℝ) ≤ X ^ (ηh / 2) := hGle
    _ ≤ 2 * X ^ (-(ηh / 2)) * (X ^ ηh / 2) := h1
    _ ≤ 2 * X ^ (-(ηs / 2)) * (⌊X ^ ηh⌋₊ : ℝ) := by
        apply mul_le_mul (by linarith) hRge (by positivity) (by positivity)

set_option maxHeartbeats 2000000 in
theorem hCauchyQUd_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : d = 2) (γ : ℝ) : HCauchyQUd b d γ := by
  have H := regimeQU_and (hBasicsQUd_holds b hb d hd γ) (hRatioQUd_holds b hb d hd)
  intro m E hE a0 c0 l' ha1 ha2 hc0 hs
  obtain ⟨k0, hk⟩ := H m E hE a0 c0 l' ha1 ha2 hc0 hs
  refine ⟨k0, fun k hk1 hk2 => ?_⟩
  obtain ⟨η0, hη0, H2⟩ := hk k hk1 hk2
  refine ⟨η0, hη0, fun η1 hη1a hη1b => ?_⟩
  obtain ⟨χ0, hχ0, G⟩ := H2 η1 hη1a hη1b
  refine ⟨χ0, hχ0, fun χ hχa hχb => ?_⟩
  obtain ⟨hBa, ⟨cr, hcr, hRa⟩⟩ := G χ hχa hχb
  intro Nmax
  refine ⟨cr, hcr, ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨νB, hBν⟩ := hBa P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨Cr, hCr, νR, hRν⟩ := hRa P hPd hlead CP hCP ν1 bands hbands
  dsimp (config := { zeta := false }) only [withCP] at hBν hRν ⊢
  set pr : Prm := ⟨m, E, a0, k, CP, η1, χ⟩ with hpr
  refine ⟨2 + 64 * Cr, by linarith, max νB νR, fun ν hν Rp N hN s hsOK hsINT k hk => ?_⟩
  obtain ⟨hZ, hR, hG, hY, hjw, _⟩ := hBν ν (le_trans (le_max_left _ _) hν)
  have hrat := hRν ν (le_trans (le_max_right _ _) hν) (s.band ⟨k, hk⟩) (s.band ⟨k, hk⟩).2
  have hstep := high_bands_deleted_cauchy_ct _ hZ hR hG hY hjw s hsOK hsINT.1 ⟨k, hk⟩ γ Rp
  have hhc : H4.Int.claim_high_bands_deleted_hc (⟨b, P, pr, ν, bands ν⟩ : Ctx) s k
      = (s.band ⟨k, hk⟩ : ℕ) := by
    unfold H4.Int.claim_high_bands_deleted_hc; rw [dif_pos hk]
  simp only [] at hstep hrat ⊢
  rw [hhc]
  have hXc : 0 ≤ ((b : ℝ) ^ ν) ^ (-cr) := Real.rpow_nonneg (by positivity) _
  have hP1 := high_bands_deleted_Phi_nonneg (⟨b, P, pr, ν, bands ν⟩ : Ctx) hZ s (k + 1) k
    (s.band ⟨k, hk⟩) γ Rp
  have hE : 16 * ((⟨b, P, pr, ν, bands ν⟩ : Ctx).G (s.band ⟨k, hk⟩) : ℝ) /
      (⟨b, P, pr, ν, bands ν⟩ : Ctx).R (s.band ⟨k, hk⟩) ≤ 16 * (Cr * ((b : ℝ) ^ ν) ^ (-cr)) := by
    rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hrat (by norm_num)
  refine hstep.trans ?_
  nlinarith [mul_nonneg hCr hP1, mul_nonneg hCr hXc]

set_option maxHeartbeats 2000000 in
theorem hCancelPointQUd_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : d = 2) (γ : ℝ) :
    HCancelPointQUd b d γ := by
  have H := regimeQU_and (cauchyQUd_holds b hb d hd)
    (regimeQU_and (hParamsQUd d hd) (hBasicsQUd_holds b hb d hd γ))
  intro m E hE a0 c0 l' ha1 ha2 hc0 hs
  obtain ⟨k0, hk⟩ := H m E hE a0 c0 l' ha1 ha2 hc0 hs
  refine ⟨k0, fun k hk1 hk2 => ?_⟩
  obtain ⟨η0', hη0', H2⟩ := hk k hk1 hk2
  refine ⟨η0', hη0', fun η1 hη1a hη1b => ?_⟩
  obtain ⟨χ0', hχ0', G⟩ := H2 η1 hη1a hη1b
  refine ⟨χ0', hχ0', fun χ hχa hχb => ?_⟩
  obtain ⟨⟨c40, hc40, hcs⟩, ⟨hη0, hηΔ, hχ0, hχ1⟩, hBa⟩ := G χ hχa hχb
  refine ⟨c40, hc40, fun c4 hc4 hc4' => ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands Nmax
  subst hPd
  obtain ⟨ν2, hcsν⟩ := hcs c4 hc4 hc4' P rfl hlead CP hCP ν1 bands hbands
  obtain ⟨νB, hBν⟩ := hBa P rfl hlead CP hCP ν1 bands hbands
  dsimp (config := { zeta := false }) only [withCP] at hbands hcsν hBν hη0 hηΔ hχ0 hχ1 ⊢
  set pr : Prm := ⟨m, E, a0, k, CP, η1, χ⟩ with hpr
  replace hη0 : 0 < pr.η1 := hη0
  replace hηΔ : pr.η1 ≤ Dl P.natDegree pr / 80 := hηΔ
  replace hχ0 : 0 < pr.χ := hχ0
  replace hχ1 : pr.χ ≤ 1 := hχ1
  set Δ : ℝ := Dl P.natDegree pr with hΔdef
  have hΔ : 0 < Δ := by linarith
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have ht1 : Filter.Tendsto (fun ν : ℕ => ((b : ℝ) ^ ν) ^ (3 * Δ / 80)) Filter.atTop
      Filter.atTop := (tendsto_rpow_atTop (by positivity)).comp (tendsto_pow_atTop_atTop_of_one_lt hb1)
  obtain ⟨νa, hνa⟩ := Filter.eventually_atTop.1 (ht1.eventually_ge_atTop (1 + (Nmax : ℝ)))
  refine ⟨max ν2 (max νB νa), fun ν hν => ?_⟩
  have hν2 : ν2 ≤ ν := le_trans (le_max_left _ _) hν
  have hνB : νB ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν
  have hνa' : νa ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hν
  obtain ⟨hZ, hR, hG, hY, _, _⟩ := hBν ν hνB
  set ct : Ctx := ⟨b, P, pr, ν, bands ν⟩ with hct
  intro Rp N hN s hsOK hsINT k x M hM u hu t ht t' ht' hL
  set X : ℝ := (b : ℝ) ^ ν with hX
  have hX1 : 1 ≤ X := one_le_pow₀ hb1.le
  have hX0 : 0 < X := by linarith
  have hXrn : 0 ≤ ct.Xr := hX0.le
  have hηh : ∀ h : ℕ, ct.η h ≤ pr.η1 := by
    intro h
    show pr.χ ^ (2 * h) * pr.η1 ≤ pr.η1
    have : pr.χ ^ (2 * h) ≤ 1 := pow_le_one₀ hχ0.le hχ1
    nlinarith
  have hηh0 : ∀ h : ℕ, 0 ≤ ct.η h := fun h => by
    show 0 ≤ pr.χ ^ (2 * h) * pr.η1
    positivity
  have hRle : ∀ h : ℕ, (ct.R h : ℝ) ≤ X ^ (Δ / 80) := by
    intro h
    refine (Nat.floor_le (Real.rpow_nonneg hXrn _)).trans ?_
    exact Real.rpow_le_rpow_of_exponent_le hX1 ((hηh h).trans hηΔ)
  have hGle : ∀ h : ℕ, (ct.G h : ℝ) ≤ X ^ (Δ / 80) := by
    intro h
    refine (Nat.floor_le (Real.rpow_nonneg hXrn _)).trans ?_
    exact Real.rpow_le_rpow_of_exponent_le hX1 (by linarith [hηh h, hηh0 h])
  have hsmall : ∀ i : Fin ct.H, (ct.R i : ℝ) + N * ct.G i ≤ ((ct.b : ℝ) ^ ct.ν) ^ (ct.Δ / 20) := by
    intro i
    have hNr : (N : ℝ) ≤ Nmax := by exact_mod_cast hN
    have h1 := hνa ν hνa'
    have hsplit : X ^ (Δ / 20) = X ^ (Δ / 80) * X ^ (3 * Δ / 80) := by
      rw [← Real.rpow_add hX0]; congr 1; ring
    have h80 : 0 ≤ X ^ (Δ / 80) := by positivity
    show (ct.R i : ℝ) + N * ct.G i ≤ X ^ (Δ / 20)
    rw [hsplit]
    calc (ct.R i : ℝ) + N * ct.G i ≤ X ^ (Δ / 80) + Nmax * X ^ (Δ / 80) := by
          have := hGle i
          have := hRle i
          nlinarith [Nat.cast_nonneg (α := ℝ) (ct.G i), Nat.cast_nonneg (α := ℝ) N]
      _ = X ^ (Δ / 80) * (1 + Nmax) := by ring
      _ ≤ X ^ (Δ / 80) * X ^ (3 * Δ / 80) := mul_le_mul_of_nonneg_left h1 h80
  have hb2 : 2 ≤ ct.b := hb
  have hW := high_bands_deleted_word_agree ct hb2 hR hY s hsOK hsINT k c4 x M hM u t t' ht ht'
    hL hsmall (hcsν ν hν2)
  exact H4.Int.claim_high_bands_deleted_inner_diff ct hR hY s hsINT.1 k γ Rp c4 x M u t t' hW

set_option maxHeartbeats 2000000 in
theorem hGuardStageQUd_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : d = 2) : HGuardStageQUd b d := by
  have H := regimeQU_and (guardQUd_holds b hb d hd)
    (regimeQU_and (hRatioQUd_holds b hb d hd)
      (regimeQU_and (hParamsQUd d hd)
        (regimeQU_and (hBasicsQUd_holds b hb d hd 0) (hMfactsQUd d))))
  intro m E hE a0 c0 l' ha1 ha2 hc0 hs
  obtain ⟨k0, hk⟩ := H m E hE a0 c0 l' ha1 ha2 hc0 hs
  refine ⟨k0, fun k hk1 hk2 => ?_⟩
  obtain ⟨η0', hη0', H2⟩ := hk k hk1 hk2
  refine ⟨η0', hη0', fun η1 hη1a hη1b => ?_⟩
  obtain ⟨χ0', hχ0', G⟩ := H2 η1 hη1a hη1b
  refine ⟨χ0', hχ0', fun χ hχa hχb => ?_⟩
  obtain ⟨⟨c40, hc40, hgd⟩, ⟨cr, hcr, hRa⟩, ⟨hη0, hηΔ, hχ0, hχ1⟩, hBa, hm1, _, _⟩ := G χ hχa hχb
  refine ⟨c40, hc40, fun c4 hc4 hc4' Nmax => ?_⟩
  obtain ⟨c, hc, hg0⟩ := hgd c4 hc4 hc4'
  refine ⟨min c cr, lt_min hc hcr, ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  subst hPd
  obtain ⟨C, hC, ν2, hg⟩ := hg0 P rfl hlead CP hCP ν1 bands hbands
  obtain ⟨Cr, hCr, ν3, hr⟩ := hRa P rfl hlead CP hCP ν1 bands hbands
  obtain ⟨νB, hB⟩ := hBa P rfl hlead CP hCP ν1 bands hbands
  dsimp (config := { zeta := false }) only [withCP] at hbands hg hr hB hη0 hηΔ hχ0 hχ1 hm1 ⊢
  set pr : Prm := ⟨m, E, a0, k, CP, η1, χ⟩ with hpr
  replace hη0 : 0 < pr.η1 := hη0
  replace hηΔ : pr.η1 ≤ Dl P.natDegree pr / 80 := hηΔ
  replace hχ0 : 0 < pr.χ := hχ0
  replace hχ1 : pr.χ ≤ 1 := hχ1
  replace hm1 : 1 ≤ pr.m := hm1
  obtain ⟨Hmax, hHmax⟩ := high_bands_deleted_Hbound P hd pr hm1 ν1 bands hbands
  refine ⟨2 ^ Nmax * (C + 8 * Nmax * (Hmax * Cr)), by positivity,
    max (max ν1 (max pr.CP 200)) (max ν2 (max ν3 νB)), fun ν hν => ?_⟩
  have hν1 : ν1 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hν
  have hνCP : pr.CP ≤ ν :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hν
  have hν200 : 200 ≤ ν :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hν
  have hν2 : ν2 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν
  have hν3 : ν3 ≤ ν :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hν
  have hνB : νB ≤ ν :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hν
  obtain ⟨hZ, hR, hG, hY, hjw, _⟩ := hB ν hνB
  have hH := hHmax ν hν1 hνCP (by omega)
  have hBOK := hbands ν hν1
  set ct : Ctx := ⟨b, P, pr, ν, bands ν⟩ with hct
  intro N hN s hOK hINT k
  have hback := high_bands_deleted_guard_backward ct hZ hR hG hY hjw s hOK hINT k c4
  -- the guard at `lo_k`
  have hlo1 : (1.79 : ℝ) * ν ≤ s.lo k := by
    have h1 := (hOK k).1
    have h2 := H4.Int.claim_high_bands_deleted_bot_ge P pr ν (bands ν) hBOK (s.band k) (s.band k).2
    have h3 : (0.9 : ℝ) * ν - 1 ≤ (Aex ν : ℝ) := by
      unfold Aex; have := Nat.sub_one_lt_floor ((0.9 : ℝ) * ν); linarith
    have h4 : ((2 * Aex ν : ℕ) : ℝ) ≤ s.lo k := by exact_mod_cast h2.trans h1
    push_cast at h4
    have h5 : (200 : ℝ) ≤ ν := by exact_mod_cast hν200
    linarith
  have hlo2 : (s.lo k : ℝ) + ct.wd (ct.H - 1) ≤ P.natDegree * ν + pr.CP := by
    have h1 := (hOK k).2.2.2.1
    have h2 := (hOK k).2.2.1
    have h3 := H4.Int.claim_high_bands_deleted_top_le P pr ν (bands ν) hBOK (s.band k) (s.band k).2
    have hwd : ct.wd (ct.H - 1) ≤ ct.wd (s.band k) := by
      show pr.χ * (pr.χ ^ (2 * (ct.H - 1)) * pr.η1) * ν ≤ pr.χ * (pr.χ ^ (2 * (s.band k : ℕ)) * pr.η1) * ν
      have hk' : (s.band k : ℕ) ≤ ct.H - 1 := Nat.le_sub_one_of_lt (s.band k).2
      have : pr.χ ^ (2 * (ct.H - 1)) ≤ pr.χ ^ (2 * (s.band k : ℕ)) :=
        pow_le_of_le_one' hχ0.le hχ1 (Nat.mul_le_mul_left 2 hk')
      have hν0 : (0 : ℝ) ≤ ν := Nat.cast_nonneg _
      have : pr.χ * (pr.χ ^ (2 * (ct.H - 1)) * pr.η1) ≤ pr.χ * (pr.χ ^ (2 * (s.band k : ℕ)) * pr.η1) := by
        apply mul_le_mul_of_nonneg_left _ hχ0.le
        exact mul_le_mul_of_nonneg_right this hη0.le
      exact mul_le_mul_of_nonneg_right this hν0
    have h4 : (s.hi k : ℝ) ≤ P.natDegree * ν + pr.CP := by exact_mod_cast h2.trans h3
    linarith
  have hgk := hg ν hν2 (s.lo k) hlo1 hlo2
  -- the ratios
  have hrat : ∑ h : Fin ct.H, (ct.G h : ℝ) / ct.R h ≤ Hmax * (Cr * ((b : ℝ) ^ ν) ^ (-cr)) := by
    calc _ ≤ ∑ h : Fin ct.H, Cr * ((b : ℝ) ^ ν) ^ (-cr) :=
          Finset.sum_le_sum fun h _ => hr ν hν3 h h.2
      _ = ct.H * (Cr * ((b : ℝ) ^ ν) ^ (-cr)) := by simp
      _ ≤ Hmax * (Cr * ((b : ℝ) ^ ν) ^ (-cr)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast hH
  have hb1 : (1 : ℝ) ≤ (b : ℝ) ^ ν := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ b))
  have hXc : ((b : ℝ) ^ ν) ^ (-c) ≤ ((b : ℝ) ^ ν) ^ (-min c cr) :=
    Real.rpow_le_rpow_of_exponent_le hb1 (by simp only [neg_le_neg_iff]; exact min_le_left _ _)
  have hXcr : ((b : ℝ) ^ ν) ^ (-cr) ≤ ((b : ℝ) ^ ν) ^ (-min c cr) :=
    Real.rpow_le_rpow_of_exponent_le hb1 (by simp only [neg_le_neg_iff]; exact min_le_right _ _)
  have hX0 : 0 ≤ ((b : ℝ) ^ ν) ^ (-min c cr) := Real.rpow_nonneg (by positivity) _
  have hNr : (N : ℝ) ≤ Nmax := by exact_mod_cast hN
  have h2N : (2 : ℝ) ^ N ≤ 2 ^ Nmax := pow_le_pow_right₀ (by norm_num) hN
  refine hback.trans ?_
  have hin : (∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ (C2.Mset ct), (C2.jw ct) x M *
          (((ct.ubox ×ˢ Finset.range ct.Y).filter (fun uy =>
            dist1 (((ct.P.eval (ct.pos x M uy.1 uy.2) : ℤ) : ℝ) / (ct.b : ℝ) ^ (s.lo k))
              ≤ ((ct.b : ℝ) ^ ct.ν) ^ (-c4))).card : ℝ) /
            ((∏ h : Fin ct.H, (ct.R h : ℝ)) * ct.Y)
        + 8 * N * ∑ h : Fin ct.H, (ct.G h : ℝ) / ct.R h) ≤
      (C + 8 * Nmax * (Hmax * Cr)) * ((b : ℝ) ^ ν) ^ (-min c cr) := by
    have e1 := mul_le_mul_of_nonneg_left hXc hC
    have e2 : 8 * (N : ℝ) * ∑ h : Fin ct.H, (ct.G h : ℝ) / ct.R h ≤
        8 * Nmax * (Hmax * Cr) * ((b : ℝ) ^ ν) ^ (-min c cr) := by
      have hs0 : 0 ≤ ∑ h : Fin ct.H, (ct.G h : ℝ) / ct.R h := by positivity
      calc 8 * (N : ℝ) * ∑ h : Fin ct.H, (ct.G h : ℝ) / ct.R h
          ≤ 8 * Nmax * (Hmax * (Cr * ((b : ℝ) ^ ν) ^ (-cr))) :=
            mul_le_mul (by linarith) hrat hs0 (by positivity)
        _ ≤ 8 * Nmax * (Hmax * (Cr * ((b : ℝ) ^ ν) ^ (-min c cr))) := by
            gcongr
        _ = _ := by ring
    have : ∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ (C2.Mset ct), (C2.jw ct) x M *
          (((ct.ubox ×ˢ Finset.range ct.Y).filter (fun uy =>
            dist1 (((ct.P.eval (ct.pos x M uy.1 uy.2) : ℤ) : ℝ) / (ct.b : ℝ) ^ (s.lo k))
              ≤ ((ct.b : ℝ) ^ ct.ν) ^ (-c4))).card : ℝ) /
            ((∏ h : Fin ct.H, (ct.R h : ℝ)) * ct.Y) ≤ C * ((b : ℝ) ^ ν) ^ (-c) := hgk
    nlinarith
  have hin0 : 0 ≤ (C + 8 * Nmax * (Hmax * Cr)) * ((b : ℝ) ^ ν) ^ (-min c cr) := by positivity
  calc _ ≤ (2 : ℝ) ^ N * ((C + 8 * Nmax * (Hmax * Cr)) * ((b : ℝ) ^ ν) ^ (-min c cr)) :=
        mul_le_mul_of_nonneg_left hin (by positivity)
    _ ≤ (2 : ℝ) ^ Nmax * ((C + 8 * Nmax * (Hmax * Cr)) * ((b : ℝ) ^ ν) ^ (-min c cr)) :=
        mul_le_mul_of_nonneg_right h2N hin0
    _ = _ := by ring

set_option maxHeartbeats 2000000 in
theorem hCancelQUd_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : d = 2) (γ : ℝ) : HCancelQUd b d γ := by
  have H := regimeQU_and (hCancelPointQUd_holds b hb d hd γ)
    (regimeQU_and (hGuardStageQUd_holds b hb d hd) (hBasicsQUd_holds b hb d hd γ))
  intro m E hE a0 c0 l' ha1 ha2 hc0 hs
  obtain ⟨k0, hk⟩ := H m E hE a0 c0 l' ha1 ha2 hc0 hs
  refine ⟨k0, fun k hk1 hk2 => ?_⟩
  obtain ⟨η0', hη0', H2⟩ := hk k hk1 hk2
  refine ⟨η0', hη0', fun η1 hη1a hη1b => ?_⟩
  obtain ⟨χ0', hχ0', G⟩ := H2 η1 hη1a hη1b
  refine ⟨χ0', hχ0', fun χ hχa hχb => ?_⟩
  obtain ⟨⟨c40, hc40, hcp⟩, ⟨c40', hc40', hgs⟩, hBa⟩ := G χ hχa hχb
  intro Nmax
  set c4 : ℝ := min c40 c40' / 2 with hc4
  have hc4p : 0 < c4 := by positivity
  have hc4a : c4 < c40 := by
    have := min_le_left c40 c40'; rw [hc4]; linarith
  have hc4b : c4 < c40' := by
    have := min_le_right c40 c40'; rw [hc4]; linarith
  obtain ⟨c, hc, hg0⟩ := hgs c4 hc4p hc4b Nmax
  refine ⟨c, hc, ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨ν2, hp⟩ := hcp c4 hc4p hc4a P hPd hlead CP hCP ν1 bands hbands Nmax
  obtain ⟨C, hC, ν3, hg⟩ := hg0 P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨νB, hBν⟩ := hBa P hPd hlead CP hCP ν1 bands hbands
  dsimp (config := { zeta := false }) only [withCP] at hp hg hBν ⊢
  set pr : Prm := ⟨m, E, a0, k, CP, η1, χ⟩ with hpr
  refine ⟨2 * C, by positivity, max ν2 (max ν3 νB),
    fun ν hν => ?_⟩
  have hν2 : ν2 ≤ ν := le_trans (le_max_left _ _) hν
  have hν3 : ν3 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν
  have hνB : νB ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hν
  obtain ⟨hZ, _, _, _, _, _⟩ := hBν ν hνB
  set ct : Ctx := ⟨b, P, pr, ν, bands ν⟩ with hct
  intro Rp N hN s hsOK hsINT k hk
  have hpt := hp ν hν2 Rp N hN s hsOK hsINT ⟨k, hk⟩
  have hgm := hg ν hν3 N hN s hsOK hsINT ⟨k, hk⟩
  have hhc : claim_high_bands_deleted_hc ct s k
      = (s.band ⟨k, hk⟩ : ℕ) := by
    unfold H4.Int.claim_high_bands_deleted_hc; rw [dif_pos hk]
  simp only [] at hpt hgm hZ ⊢
  rw [hhc]
  set kk : Fin N := ⟨k, hk⟩ with hkk
  unfold high_bands_deleted_Phi
  have hstep : ∀ x M u t t', M ∈ (C2.Mset ct) → u ∈ ct.ubox → t ∈ ct.tbox s → t' ∈ ct.tbox s →
      high_bands_deleted_lawK ct s ((k : ℕ) + 1) x M u t t' *
        ‖H4.Int.claim_high_bands_deleted_inner ct s ((k : ℕ) + 1) k (s.band kk) γ Rp x M u t t'‖ ≤
      high_bands_deleted_lawK ct s ((k : ℕ) + 1) x M u t t' *
        ‖H4.Int.claim_high_bands_deleted_inner ct s ((k : ℕ) + 1) ((k : ℕ) + 1) (s.band kk) γ Rp x M u t t'‖ +
      2 * (high_bands_deleted_lawK ct s ((k : ℕ) + 1) x M u t t' *
        H4.Int.claim_high_bands_deleted_mfrac ct s kk c4 x M u t t') := by
    intro x M u t t' hM hu ht ht'
    have hL0 := high_bands_deleted_lawK_nonneg ct hZ s ((k : ℕ) + 1) x M u t t'
    by_cases hL : high_bands_deleted_lawK ct s ((k : ℕ) + 1) x M u t t' = 0
    · rw [hL]; simp
    · have := mul_le_mul_of_nonneg_left (hpt x M hM u hu t ht t' ht' hL) hL0
      linarith
  have h1 := Finset.sum_le_sum fun x (_ : x ∈ Finset.Ico (ct.Xn : ℤ) (2 * ct.Xn)) =>
    Finset.sum_le_sum fun M (hM : M ∈ (C2.Mset ct)) => Finset.sum_le_sum fun u (hu : u ∈ ct.ubox) =>
      Finset.sum_le_sum fun t (ht : t ∈ ct.tbox s) => Finset.sum_le_sum fun t' (ht' : t' ∈ ct.tbox s) =>
        hstep x M u t t' hM hu ht ht'
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h1
  have := mul_le_mul_of_nonneg_left hgm (by norm_num : (0 : ℝ) ≤ 2)
  linarith

theorem highQUd_of_parts (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (γ : ℝ) (D : ℕ)
    (hSU : HSchedQUd b d) (hBU : HBasicsQUd b d γ) (hCU : HCauchyQUd b d γ) (hNU : HCancelQUd b d γ)
    (hFU : HFinishQUd b d γ) : HighQUd b d γ D := by
  have H := regimeQU_and hSU (regimeQU_and hBU (regimeQU_and hCU (regimeQU_and hNU hFU)))
  intro m Eh hEh a0 c0 l' ha1 ha2 hc0' hsep
  obtain ⟨k0, hk⟩ := H m Eh hEh a0 c0 l' ha1 ha2 hc0' hsep
  refine ⟨k0, fun k hk0 hl => ?_⟩
  obtain ⟨η0, hη0, H1⟩ := hk k hk0 hl
  refine ⟨η0, hη0, fun η1 hη1a hη1b => ?_⟩
  obtain ⟨χ0, hχ0, G⟩ := H1 η1 hη1a hη1b
  refine ⟨χ0, hχ0, fun χ hχa hχb => ?_⟩
  obtain ⟨⟨Nmax, hS⟩, hBa, hCa, hCn, hF⟩ := G χ hχa hχb
  obtain ⟨c3, hc3, hCa'⟩ := hCa Nmax
  obtain ⟨c4, hc4, hCn'⟩ := hCn Nmax
  set c : ℝ := min c3 c4 with hc
  have hc0 : 0 < c := lt_min hc3 hc4
  refine ⟨2 ^ Nmax, Nat.one_le_two_pow, Nmax, c, hc0, ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨νS, hSν⟩ := hS P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨νB, hBν⟩ := hBa P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨C3, hC3, ν3, h3⟩ := hCa' P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨C4, hC4, ν4, h4⟩ := hCn' P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨νF, hFν⟩ := hF P hPd hlead CP hCP ν1 bands hbands Nmax
  set cts : ℕ → Ctx := fun ν => ⟨b, P, withCP ⟨m, Eh, a0, k, 0, η1, χ⟩ CP, ν, bands ν⟩ with hcts
  set Cs : ℝ := C3 * (1 + C4) with hCs
  have hCs1 : 1 ≤ Cs := by nlinarith
  set GG : ℝ := claim_high_bands_deleted_G Cs Nmax with hGG
  have hGG1 : 1 ≤ GG := claim_high_bands_deleted_G_one_le Cs hCs1 Nmax
  refine ⟨2 ^ (2 ^ Nmax) * GG, by positivity,
    max νS (max νB (max ν3 (max ν4 νF))), ?_⟩
  intro ν hν a a' ha ha' Rp _hRp
  have hνS : νS ≤ ν := le_trans (le_max_left _ _) hν
  have hνB : νB ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν
  have hν3 : ν3 ≤ ν := le_trans (le_trans (le_max_left _ _)
    (le_trans (le_max_right _ _) (le_max_right _ _))) hν
  have hν4 : ν4 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_max_right _ _)))) hν
  have hνF : νF ≤ ν := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_max_right _ _)))) hν
  obtain ⟨N, hN, s, hsOK, hsINT⟩ := hSν ν hνS
  obtain ⟨hZ, hR, hG, hY, _, hmod⟩ := hBν ν hνB
  refine ⟨N, hN, s, hsOK, ?_⟩
  -- the scale
  have hb1 : (1 : ℝ) ≤ (b : ℝ) ^ ν := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ b))
  set E : ℝ := ((b : ℝ) ^ ν) ^ (-c) with hE
  have hE0 : 0 ≤ E := Real.rpow_nonneg (by positivity) _
  have hE1 : E ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hb1 (by linarith)
  have hE3 : ((b : ℝ) ^ ν) ^ (-c3) ≤ E :=
    Real.rpow_le_rpow_of_exponent_le hb1 (by simp only [neg_le_neg_iff]; exact min_le_left _ _)
  have hE4 : ((b : ℝ) ^ ν) ^ (-c4) ≤ E :=
    Real.rpow_le_rpow_of_exponent_le hb1 (by simp only [neg_le_neg_iff]; exact min_le_right _ _)
  -- the stage sequence
  set Φ : ℕ → ℝ := fun k => high_bands_deleted_Phi (cts ν) s k k
    (H4.Int.claim_high_bands_deleted_hc (cts ν) s k) γ Rp with hΦ
  have hΦ0 : ∀ k, 0 ≤ Φ k := fun k => high_bands_deleted_Phi_nonneg _ hZ s _ _ _ γ Rp
  have hstep : ∀ k < N, Φ k ^ 2 ≤ Cs * (Φ (k + 1) + E) := by
    intro k hk
    have e3 := h3 ν hν3 Rp N hN s hsOK hsINT k hk
    have e4 := h4 ν hν4 Rp N hN s hsOK hsINT k hk
    have hmono : high_bands_deleted_Phi (cts ν) s (k + 1) (k + 1)
        (H4.Int.claim_high_bands_deleted_hc (cts ν) s k) γ Rp ≤ Φ (k + 1) := by
      apply high_bands_deleted_mono (cts ν) hZ hR hY s _ _ _ _ γ Rp
      · unfold H4.Int.claim_high_bands_deleted_hc
        rw [dif_pos hk]
        by_cases hk1 : k + 1 < N
        · rw [dif_pos hk1]
          exact hsINT.1 _ _ (Fin.mk_le_mk.2 (by omega))
        · rw [dif_neg hk1]; exact le_of_lt (s.band ⟨k, hk⟩).2
      · intro i hi
        unfold H4.Int.claim_high_bands_deleted_hc
        rw [dif_pos hk]
        exact hsINT.1 _ _ (Fin.mk_le_mk.2 (by omega))
    have hC4E : C4 * ((b : ℝ) ^ ν) ^ (-c4) ≤ C4 * E := mul_le_mul_of_nonneg_left hE4 hC4
    have hC3E : C3 * ((b : ℝ) ^ ν) ^ (-c3) ≤ C3 * E :=
      mul_le_mul_of_nonneg_left hE3 (by linarith)
    have hΦk1 := hΦ0 (k + 1)
    calc Φ k ^ 2 ≤ C3 * high_bands_deleted_Phi (cts ν) s (k + 1) k
            (H4.Int.claim_high_bands_deleted_hc (cts ν) s k) γ Rp + C3 * ((b : ℝ) ^ ν) ^ (-c3) := e3
      _ ≤ C3 * (Φ (k + 1) + C4 * E) + C3 * E := by
          have := mul_le_mul_of_nonneg_left (e4.trans (add_le_add hmono le_rfl))
            (by linarith : (0 : ℝ) ≤ C3)
          nlinarith
      _ ≤ Cs * (Φ (k + 1) + E) := by
          rw [hCs]; nlinarith [mul_nonneg hC4 hΦk1, mul_nonneg (by linarith : (0:ℝ) ≤ C3) hΦk1]
  have hit := H4.Int.claim_high_bands_deleted_iter Φ Cs E hCs1 hE0 hE1 hΦ0 N hstep N 0 (by omega)
  -- start and finish
  have hstart : (C2.model (cts ν)) γ Rp a a' ≤ Φ 0 := by
    refine (high_bands_deleted_start (cts ν) (show 1 ≤ b by omega) hZ hR hG s γ Rp a a' ha ha').trans ?_
    exact high_bands_deleted_mono (cts ν) hZ hR hY s 0 0 0 _ γ Rp (Nat.zero_le _)
      (fun i hi => absurd hi (Nat.not_lt_zero _))
  have hfin : Φ N ≤ (C2.term (cts ν)) s γ Rp := by
    have := hFν ν hνF Rp N hN s hsOK hsINT
    simp only [hΦ, H4.Int.claim_high_bands_deleted_hc, lt_irrefl, dif_neg, not_false_eq_true]
    exact this
  have hlift := H4.Int.claim_high_bands_deleted_lift _ _ (hmod a a' Rp).1 (hmod a a' Rp).2 hstart N Nmax hN
  have hGN : H4.Int.claim_high_bands_deleted_G Cs N ≤ GG := H4.Int.claim_high_bands_deleted_G_mono Cs hCs1 hN
  simp only [zero_add] at hit
  have hterm0 : 0 ≤ (C2.term (cts ν)) s γ Rp := (hΦ0 N).trans hfin
  calc (C2.model (cts ν)) γ Rp a a' ^ 2 ^ Nmax ≤ 2 ^ (2 ^ Nmax) * Φ 0 ^ (2 ^ N) := hlift
    _ ≤ 2 ^ (2 ^ Nmax) * (H4.Int.claim_high_bands_deleted_G Cs N * (Φ N + E)) :=
        mul_le_mul_of_nonneg_left hit (by positivity)
    _ ≤ 2 ^ (2 ^ Nmax) * (GG * ((C2.term (cts ν)) s γ Rp + E)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul hGN (add_le_add hfin le_rfl) (add_nonneg (hΦ0 N) hE0) (by linarith)
    _ = 2 ^ (2 ^ Nmax) * GG * (C2.term (cts ν)) s γ Rp + 2 ^ (2 ^ Nmax) * GG * E := by ring

/-- **PROVED**: `HighQU` (uniform `claimQ_high_bands_deleted`). -/
theorem highQU_holds (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (D : ℕ) : HighQU b γ D :=
  highQUd_of_parts b hb 2 γ D (hSchedQUd_holds b hb 2 rfl) (hBasicsQUd_holds b hb 2 rfl γ)
    (hCauchyQUd_holds b hb 2 rfl γ) (hCancelQUd_holds b hb 2 rfl γ) (hFinishQUd_holds b hb 2 rfl γ)

end

end H4.IntQU

#print axioms H4.IntQU.eq4QUd_holds
#print axioms H4.IntQU.hbound_explicitQU
#print axioms H4.IntQU.hParamsQUd
#print axioms H4.IntQU.hMfactsQUd
#print axioms H4.IntQU.hSchedQUd_holds
#print axioms H4.IntQU.hBasicsQUd_holds
#print axioms H4.IntQU.hRangeQUd_holds
#print axioms H4.IntQU.hFinishQUd_holds
#print axioms H4.IntQU.hRatioQUd_holds
#print axioms H4.IntQU.hCauchyQUd_holds
#print axioms H4.IntQU.hCancelPointQUd_holds
#print axioms H4.IntQU.hGuardStageQUd_holds
#print axioms H4.IntQU.hCancelQUd_holds
#print axioms H4.IntQU.highQUd_of_parts
#print axioms H4.IntQU.highQU_holds
