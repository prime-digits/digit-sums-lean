import DigitSums.H4.IntQUniformA
import DigitSums.H4.IntQC_eq6
import DigitSums.H4.IntQC_guard
import DigitSums.H4.IntQC_cauchy_step

/-!
# G2 for degree 2: eq. (6), guards and the Cauchy step in uniform form

Ports of `claimQ_eq6_holds`, `claimQ_guard_of`, `claimQ_cauchy_step_of` (inputs of
`claimQ_high_bands_deleted`).  The guard and Cauchy-step ports are three-way merges of the public
degree-2 proofs with the `d ≥ 3` uniform ports `H4.IntU.guardU_holds`, `H4.IntU.cauchyU_holds`
(same changes: the guard count `H4.IntU.guard_countU` with `τ` before `P`; the Cauchy step's `c40`
uses the `C_P`-free band bound `⌈4(d+1)/Δ⌉` with the threshold `ν ≥ C_P`).  Statements are
written for a degree variable `d` with `d = 2` (so that `P.natDegree = d` can be substituted).
-/

open Finset Polynomial
open scoped Classical

namespace H4.IntQU

open H4.Int
open H4.IntQ
open H4.IntU (withCP ForPU guard_countU)

noncomputable section

def MassQUd (b d : ℕ) : Prop :=
  RegimeQU d (fun pr => ∃ c : ℝ, 0 < c ∧ ForPU b d pr (fun _ cts => ∃ C : ℝ, 0 ≤ C ∧
      ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
        |∑ x ∈ Finset.range (4 * (cts ν).Xn), ∑ M ∈ C2.Mset (cts ν), C2.jw (cts ν) x M - 1|
          ≤ C * ((b : ℝ) ^ ν) ^ (-c) ∧
        ∑ x ∈ Finset.range (4 * (cts ν).Xn),
            |∑ M ∈ C2.Mset (cts ν), C2.jw (cts ν) x M - ((4 * (cts ν).Xn : ℕ) : ℝ)⁻¹|
          ≤ C * ((b : ℝ) ^ ν) ^ (-c)))

def StabilityQUd (b d : ℕ) : Prop :=
  RegimeQU d (fun pr => ∃ c2 : ℝ, 0 < c2 ∧ ForPU b d pr (fun _ cts => ∃ C : ℝ, 0 ≤ C ∧
      ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ (u : Fin (cts ν).H → ℕ → ℤ) (y : ℕ → ℤ),
        (∀ h M, (|u h M| : ℝ) ≤ ((b : ℝ) ^ ν) ^ ((cts ν).Δ / 10)) →
        (∀ M, (|y M| : ℝ) ≤ ((b : ℝ) ^ ν) ^ ((cts ν).Δ / 10)) →
        ∑ x ∈ Finset.Ico (-((cts ν).Xn : ℤ)) (5 * (cts ν).Xn), ∑ M ∈ C2.Mset (cts ν),
          |C2.Wext (cts ν) 1 (x + ∑ h : Fin (cts ν).H, (cts ν).q h M * u h M + ((cts ν).Q : ℤ) * y M) M
            - C2.Wext (cts ν) 1 x M| / C2.Z (cts ν) 1 / (4 * ((cts ν).Xn : ℝ) * (C2.Mset (cts ν)).card)
          ≤ C * ((b : ℝ) ^ ν) ^ (-c2)))

theorem massQUd_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : d = 2) : MassQUd b d := by
  subst hd; exact massQU_holds b hb

theorem stabilityQUd_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : d = 2) : StabilityQUd b d := by
  subst hd; exact stabilityQU_holds b hb

/-- `claimQ_eq6`, uniform form (no saving). -/
def Eq6QUd (b d : ℕ) : Prop :=
  RegimeQU d (fun pr => ForPU b d pr (fun P cts => ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
      ∀ x : ℤ, 0 ≤ x → x < 4 * ((cts ν).Xn : ℤ) → ∀ M ∈ C2.Mset (cts ν), C2.W (cts ν) 1 x M ≠ 0 →
      ∀ h : Fin (cts ν).H, ∀ (u : Fin (cts ν).H → ℤ) (y : ℤ),
        (∀ i, (|u i| : ℝ) ≤ ((b : ℝ) ^ ν) ^ ((cts ν).Δ / 10)) →
        (|y| : ℝ) ≤ ((b : ℝ) ^ ν) ^ ((cts ν).Δ / 10) →
        let z : ℤ := x + ∑ i : Fin (cts ν).H, (if i = h then 0 else (cts ν).q i M * u i)
          + ((cts ν).Q : ℤ) * y
        dist1 (((P.eval (z + (cts ν).q h M * u h) - P.eval z
            - (cts ν).q h M * u h * (derivative P).eval z : ℤ) : ℝ) / (b : ℝ) ^ ((cts ν).bd.p h))
          ≤ ((b : ℝ) ^ ν) ^ (-(15 * (cts ν).Δ))))

set_option maxHeartbeats 2000000 in
theorem eq6QUd_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : d = 2) : Eq6QUd b d := by
  subst hd
  intro m E hE a0 c0 l' ha1 ha2 hc0 hs
  have hm2 : 2 ≤ m := eq6_m_ge m E hE
  have hlam : lam 2 = 1 / 2000 := by unfold lam; norm_num
  set K : ℝ := 64 * lam 2 / c0 with hK
  refine ⟨⌈K⌉₊, fun k hk hl' => ⟨1, one_pos, fun η1 hη1 _ => ⟨1, one_pos, fun χ hχ _ => ?_⟩⟩⟩
  intro P hd hlead CP hCP ν1 bands hbands
  dsimp (config := { zeta := false }) only [withCP] at hbands ⊢
  set pr : Prm := ⟨m, E, a0, k, CP, η1, χ⟩ with hpr
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm2
  have hmk : (0 : ℝ) < (m : ℝ) ^ k := by positivity
  have hΔdef : Dl P.natDegree pr = 2 * lam 2 / (m : ℝ) ^ k := by rw [hd]; rfl
  have hΔ : 0 < Dl P.natDegree pr := by rw [hΔdef, hlam]; positivity
  have hkK : K < (m : ℝ) ^ k := by
    have h1 : (k : ℝ) < 2 ^ k := by exact_mod_cast Nat.lt_two_pow_self
    have h2 : (2 : ℝ) ^ k ≤ (m : ℝ) ^ k := pow_le_pow_left₀ (by norm_num) hmR k
    have h3 : K ≤ (k : ℝ) := (Nat.le_ceil K).trans (by exact_mod_cast hk)
    linarith
  have hgap : 32 * Dl P.natDegree pr < c0 := by
    have h1 : 64 * lam 2 < (m : ℝ) ^ k * c0 := (div_lt_iff₀ hc0).1 hkK
    have h2 : 32 * (2 * lam 2 / (m : ℝ) ^ k) = (64 * lam 2) / (m : ℝ) ^ k := by ring
    rw [hΔdef, h2, div_lt_iff₀ hmk]
    linarith
  set Δ : ℝ := Dl P.natDegree pr with hΔset
  set cr : ℝ := (P.leadingCoeff : ℝ) with hcr
  obtain ⟨νa, hνa⟩ := H4.Int.claim_eq6_tend b hb (c0 / 2) (by positivity) (4 * |cr|)
  obtain ⟨νc, hνc⟩ : ∃ νc : ℕ, ∀ ν : ℕ, νc ≤ ν → (3 : ℝ) < c0 * ν := by
    refine ⟨⌈(3 : ℝ) / c0⌉₊ + 1, fun ν hν => ?_⟩
    have h1 : (3 : ℝ) / c0 ≤ ⌈(3 : ℝ) / c0⌉₊ := Nat.le_ceil _
    have h2 : (⌈(3 : ℝ) / c0⌉₊ : ℝ) + 1 ≤ ν := by exact_mod_cast hν
    have := (div_le_iff₀ hc0).1 h1
    nlinarith
  refine ⟨max (max ν1 1) (max νa νc), fun ν hν => ?_⟩
  have hν1 : ν1 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hν
  have hνone : 1 ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hν
  have hνa' : νa ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν
  have hνc' : νc ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hν
  set ct : Ctx := ⟨b, P, pr, ν, bands ν⟩ with hct
  intro x hx0 hx4 M hM hW h u y hu hy' z
  have hband := hbands ν hν1
  obtain ⟨l, hl0, hl1, e, he, e', he', hpe, hae⟩ := (hband.2.2.2.2 h h.2).2.2.2.2
  set p : ℕ := (bands ν).p h with hpdef
  set a : ℕ := (bands ν).a h with hadef
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
  set X : ℝ := (b : ℝ) ^ ν with hXdef
  have hX1 : 1 ≤ X := one_le_pow₀ hb1
  have hX0 : 0 < X := by linarith
  have hRHS : 0 ≤ X ^ (-(15 * Δ)) := by positivity
  rw [eq6_quad P hd z]
  have hq : ct.q h M = (b : ℤ) ^ a * M := rfl
  -- u bound
  have hU : ((u h : ℝ)) ^ 2 ≤ X ^ (Δ / 5) := by
    have h1 : |(u h : ℝ)| ≤ X ^ (Δ / 10) := hu h
    have h2 : ((u h : ℝ)) ^ 2 = |(u h : ℝ)| ^ 2 := (sq_abs _).symm
    have h3 : (X ^ (Δ / 10)) ^ 2 = X ^ (Δ / 5) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hX0.le]; congr 1; push_cast; ring
    rw [h2, ← h3]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hU0 : 0 ≤ ((u h : ℝ)) ^ 2 := sq_nonneg _
  rcases le_or_gt p (2 * a) with hpa | hpa
  · -- integer case
    have hval : (((P.leadingCoeff * (ct.q h M * u h) ^ 2 : ℤ) : ℝ) / (b : ℝ) ^ p) =
        ((P.leadingCoeff * (M : ℤ) ^ 2 * u h ^ 2 * (b : ℤ) ^ (2 * a - p) : ℤ) : ℝ) := by
      rw [hq]
      have hpw : (b : ℝ) ^ (2 * a) = (b : ℝ) ^ p * (b : ℝ) ^ (2 * a - p) := by
        rw [← pow_add]; congr 1; omega
      push_cast
      rw [div_eq_iff (by positivity)]
      calc (P.leadingCoeff : ℝ) * ((b : ℝ) ^ a * (M : ℝ) * (u h : ℝ)) ^ 2
          = (P.leadingCoeff : ℝ) * (M : ℝ) ^ 2 * (u h : ℝ) ^ 2 * (b : ℝ) ^ (2 * a) := by ring
        _ = _ := by rw [hpw]; ring
    show H4.dist1 (((P.leadingCoeff * (ct.q h M * u h) ^ 2 : ℤ) : ℝ) / (b : ℝ) ^ p) ≤ _
    rw [hval, H4.Int.claim_eq6_dist1_int]
    exact hRHS
  · -- D = p - 2a > 0
    set Dn : ℕ := p - 2 * a with hDn
    have hpw : (b : ℝ) ^ p = (b : ℝ) ^ (2 * a) * (b : ℝ) ^ Dn := by
      rw [← pow_add]; congr 1; omega
    have hval : (((P.leadingCoeff * (ct.q h M * u h) ^ 2 : ℤ) : ℝ) / (b : ℝ) ^ p) =
        (((u h ^ 2 : ℤ)) : ℝ) * ((M : ℝ) ^ 2 * cr / (b : ℝ) ^ Dn) := by
      rw [hq, hpw]
      push_cast
      have : (b : ℝ) ^ Dn ≠ 0 := by positivity
      have : (b : ℝ) ^ (2 * a) ≠ 0 := by positivity
      field_simp
      ring
    show H4.dist1 (((P.leadingCoeff * (ct.q h M * u h) ^ 2 : ℤ) : ℝ) / (b : ℝ) ^ p) ≤ _
    rw [hval]
    have hDz : (p : ℤ) - 2 * (a : ℤ) = ((Dn : ℕ) : ℤ) := by omega
    rcases lt_or_ge (Dn : ℝ) (0.1 * ν) with hact | hinact
    · -- active slot
      set τ : ℕ × ℕ × ℤ := (2, 0, (p : ℤ) - 2 * (a : ℤ)) with hτ
      have hτs : τ ∈ ct.slots := by
        have := H4.Int.claim_eq6_slot ct h [] 0 (by show 0 + 2 + 0 ≤ P.natDegree; omega)
        simpa using this
      have hτa : τ ∈ C2.active ct := by
        refine Finset.mem_filter.2 ⟨hτs, ?_, ?_⟩
        · show 0 < (p : ℤ) - 2 * (a : ℤ); omega
        · show (((p : ℤ) - 2 * (a : ℤ) : ℤ) : ℝ) <
            (((P.natDegree : ℕ) : ℝ) - ((2 : ℕ) : ℝ) - ((0 : ℕ) : ℝ) + ((2 : ℕ) : ℝ) * muQ) * ν
          rw [hDz, hd]
          unfold muQ
          push_cast
          linarith
      have h1 := Finset.prod_ne_zero_iff.1 hW τ hτa
      have hsig : 0 < ct.sig τ := by
        unfold H4.Int.Ctx.sig H4.Int.Ctx.Xr; positivity
      rw [one_mul] at h1
      have h2 := H4.Int.claim_eq6_ptent _ _ hsig h1
      have hphi : ct.phi τ x M = (M : ℝ) ^ 2 * cr / (b : ℝ) ^ Dn := by
        unfold H4.Int.Ctx.phi
        simp only [hτ, add_zero]
        rw [eq6_hasse P hd, hDz, zpow_natCast]
      have hsig' : ct.sig τ = X ^ (-(10 * ((2 : ℝ) + 0) * Δ)) := by
        unfold H4.Int.Ctx.sig
        simp [hτ]
        rfl
      rw [hphi, hsig'] at h2
      calc H4.dist1 (((u h ^ 2 : ℤ) : ℝ) * ((M : ℝ) ^ 2 * cr / (b : ℝ) ^ Dn))
          ≤ |((u h ^ 2 : ℤ) : ℝ)| * H4.dist1 ((M : ℝ) ^ 2 * cr / (b : ℝ) ^ Dn) :=
            H4.Int.claim_eq6_dist1_intmul _ _
        _ = ((u h : ℝ)) ^ 2 * H4.dist1 ((M : ℝ) ^ 2 * cr / (b : ℝ) ^ Dn) := by
            push_cast; rw [abs_of_nonneg hU0]
        _ ≤ X ^ (-(15 * Δ)) := eq6_fin_act X Δ _ _ hX1 hΔ hU0 hU (H4.Int.claim_eq6_dist1_nonneg _) h2
    · -- inactive: separation
      have hmem : e' + e' ∈ H4.nfold (H4.digitSet m E k) 2 := by
        have := H4.Int.claim_eq6_nfold_two (H4.digitSet m E k)
          (fun i : Fin 0 => Fin.elim0 i) (fun i => Fin.elim0 i) [] e' he'
        simpa using this
      have hsep := (hs k hl' 2 0 le_rfl (by norm_num) l hl0 (by rw [← hd]; exact hl1) (e' + e')
        hmem).2
      set v : ℝ := 2 * lam 2 * (l : ℝ) - 2 * a0 - lam 2 * ((e' + e' : ℕ) : ℝ) / (m : ℝ) ^ k
        with hv
      have hsep' : c0 ≤ |v - 0.1| := by
        rw [hv]
        convert hsep using 2
        unfold muQ; push_cast; ring
      have harg1 : 0 ≤ (a0 + lam 2 * (e : ℝ) / (m : ℝ) ^ k) * ν := by
        have : 0 < lam 2 := by rw [hlam]; norm_num
        have : 0 < a0 := lt_of_lt_of_le this ha1
        positivity
      have hpe2 : (p : ℝ) =
          ((⌈2 * lam 2 * ((l : ℝ) + ((e : ℝ) - e') / (m : ℝ) ^ k) * ν⌉₊ : ℕ) : ℝ) := by
        rw [hd] at hpe; exact_mod_cast hpe
      have hae2 : (a : ℝ) = ((⌊(a0 + lam 2 * (e : ℝ) / (m : ℝ) ^ k) * ν⌋₊ : ℕ) : ℝ) := by
        rw [hd] at hae; exact_mod_cast hae
      have hp_lo : 2 * lam 2 * ((l : ℝ) + ((e : ℝ) - e') / (m : ℝ) ^ k) * ν ≤ (p : ℝ) :=
        le_of_le_of_eq (Nat.le_ceil _) hpe2.symm
      have ha_hi : (a : ℝ) ≤ (a0 + lam 2 * (e : ℝ) / (m : ℝ) ^ k) * ν :=
        le_of_eq_of_le hae2 (Nat.floor_le harg1)
      have ha_lo : (a0 + lam 2 * (e : ℝ) / (m : ℝ) ^ k) * ν < (a : ℝ) + 1 :=
        lt_of_lt_of_eq (Nat.lt_floor_add_one _) (by rw [hae2])
      have hppos : 0 < p := by omega
      have hp_hi : (p : ℝ) < 2 * lam 2 * ((l : ℝ) + ((e : ℝ) - e') / (m : ℝ) ^ k) * ν + 1 := by
        have hpos : 0 < 2 * lam 2 * ((l : ℝ) + ((e : ℝ) - e') / (m : ℝ) ^ k) * ν := by
          have h0 : (0 : ℝ) < ((⌈2 * lam 2 * ((l : ℝ) + ((e : ℝ) - e') / (m : ℝ) ^ k) * ν⌉₊ : ℕ) : ℝ) :=
            lt_of_lt_of_eq (by exact_mod_cast hppos : (0 : ℝ) < p) hpe2
          exact Nat.ceil_pos.1 (by exact_mod_cast h0)
        exact lt_of_eq_of_lt hpe2 (Nat.ceil_lt_add_one hpos.le)
      have hDnR : (Dn : ℝ) = (p : ℝ) - 2 * (a : ℝ) := by
        rw [hDn]; push_cast [show 2 * a ≤ p by omega]; ring
      have hvν : v * ν = 2 * lam 2 * ((l : ℝ) + ((e : ℝ) - e') / (m : ℝ) ^ k) * ν
          - 2 * ((a0 + lam 2 * (e : ℝ) / (m : ℝ) ^ k) * ν) := by
        rw [hv]; push_cast; ring
      have hlo : v * ν ≤ (Dn : ℝ) := by rw [hDnR]; linarith
      have hhi : (Dn : ℝ) < v * ν + 3 := by rw [hDnR]; linarith
      have hDbig := eq6_sep (Dn : ℝ) v ν c0 (by positivity) hlo hhi hsep' (hνc ν hνc') hinact
      -- magnitudes
      have hMb : (M : ℝ) ≤ 2 * X ^ (0.05 : ℝ) := by
        have hM' := (Finset.mem_Icc.1 hM).2
        have h0 : (0 : ℝ) ≤ 2 * X ^ (0.05 : ℝ) := by positivity
        calc (M : ℝ) ≤ (⌊2 * X ^ (0.05 : ℝ)⌋₊ : ℝ) := by
              have : M ≤ ⌊2 * ct.Xr ^ muQ⌋₊ := hM'
              unfold muQ at this
              exact_mod_cast this
          _ ≤ 2 * X ^ (0.05 : ℝ) := Nat.floor_le h0
      have hbD : X ^ (0.1 + c0) ≤ (b : ℝ) ^ Dn := by
        rw [hXdef, ← Real.rpow_natCast (b : ℝ) ν, ← Real.rpow_mul hb0.le,
          ← Real.rpow_natCast (b : ℝ) Dn]
        exact Real.rpow_le_rpow_of_exponent_le hb1 (by linarith)
      calc H4.dist1 (((u h ^ 2 : ℤ) : ℝ) * ((M : ℝ) ^ 2 * cr / (b : ℝ) ^ Dn))
          ≤ |((u h ^ 2 : ℤ) : ℝ) * ((M : ℝ) ^ 2 * cr / (b : ℝ) ^ Dn)| :=
            H4.Int.claim_eq6_dist1_le_abs' _
        _ = |cr| * (M : ℝ) ^ 2 * ((u h : ℝ)) ^ 2 / (b : ℝ) ^ Dn := by
            push_cast
            rw [abs_mul, abs_div, abs_mul, abs_of_nonneg hU0,
              abs_of_nonneg (sq_nonneg (M : ℝ)), abs_of_pos (by positivity : (0 : ℝ) < (b : ℝ) ^ Dn)]
            ring
        _ ≤ X ^ (-(15 * Δ)) :=
            eq6_fin_inact X Δ c0 |cr| (M : ℝ) _ _ hX1 hΔ (abs_nonneg _) (hνa ν hνa')
              (Nat.cast_nonneg _) hMb hU0 hU hbD hgap


/-- `claimQ_guard`, uniform form (`c40` and the saving before `P`). -/
def GuardQUd (b d : ℕ) : Prop :=
  RegimeQU d (fun pr => ∃ c40 : ℝ, 0 < c40 ∧ ∀ c4 : ℝ, 0 < c4 → c4 < c40 → ∃ c : ℝ, 0 < c ∧
    ForPU b d pr (fun P cts => ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
        ∀ l : ℕ, (1.79 : ℝ) * ν ≤ l →
          (l : ℝ) + (cts ν).wd ((cts ν).H - 1) ≤ P.natDegree * ν + (cts ν).pr.CP →
          ∑ x ∈ Finset.range (4 * (cts ν).Xn), ∑ M ∈ C2.Mset (cts ν), C2.jw (cts ν) x M *
            ((((cts ν).ubox ×ˢ Finset.range (cts ν).Y).filter (fun uy =>
              dist1 (((P.eval ((cts ν).pos x M uy.1 uy.2) : ℤ) : ℝ) / (b : ℝ) ^ l)
                ≤ ((b : ℝ) ^ ν) ^ (-c4))).card : ℝ) /
              ((∏ h : Fin (cts ν).H, ((cts ν).R h : ℝ)) * (cts ν).Y)
          ≤ C * ((b : ℝ) ^ ν) ^ (-c)))

set_option maxHeartbeats 2000000 in
theorem guardQUd_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : d = 2) : GuardQUd b d := by
  have hms := regimeQU_and (massQUd_holds b hb d hd) (stabilityQUd_holds b hb d hd)
  intro m E hE a0 c0 l' ha1 ha2 hc0 hs
  obtain ⟨k0, hk⟩ := hms m E hE a0 c0 l' ha1 ha2 hc0 hs
  refine ⟨k0, fun k hk1 hk2 => ?_⟩
  obtain ⟨η0, hη0, H⟩ := hk k hk1 hk2
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hE.1
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  set Δk : ℝ := 2 * lam d / (m : ℝ) ^ k with hΔk
  have hΔk0 : 0 < Δk := by rw [hΔk]; unfold lam; positivity
  refine ⟨min η0 (min (1 / 2) (Δk / 10)), lt_min hη0 (lt_min (by norm_num) (by positivity)),
    fun η1 hη1 hη1' => ?_⟩
  obtain ⟨χ0, hχ0, G⟩ := H η1 hη1 (lt_of_lt_of_le hη1' (min_le_left _ _))
  have hη1h : η1 ≤ 1 / 2 :=
    (lt_of_lt_of_le hη1' (le_trans (min_le_right _ _) (min_le_left _ _))).le
  have hη1Δ : η1 ≤ Δk / 10 :=
    (lt_of_lt_of_le hη1' (le_trans (min_le_right _ _) (min_le_right _ _))).le
  refine ⟨min χ0 1, lt_min hχ0 one_pos, fun χ hχ hχ' => ?_⟩
  obtain ⟨⟨cm, hcm, Gm⟩, ⟨c2, hc2, Gs⟩⟩ := G χ hχ (lt_of_lt_of_le hχ' (min_le_left _ _))
  have hχ1 : χ ≤ 1 := (lt_of_lt_of_le hχ' (min_le_right _ _)).le
  set HmaxU : ℕ := ⌈4 * ((d : ℝ) + 1) / Δk⌉₊ with hHmaxU
  set εU : ℝ := χ * χ ^ (2 * HmaxU) * η1 with hεU
  have hεU0 : 0 < εU := by positivity
  have hεU1 : εU ≤ 1 := by
    have h1 : χ * χ ^ (2 * HmaxU) ≤ 1 := mul_le_one₀ hχ1 (by positivity) (pow_le_one₀ hχ.le hχ1)
    calc εU ≤ 1 * η1 := mul_le_mul_of_nonneg_right h1 hη1.le
      _ ≤ 1 := by linarith
  obtain ⟨τ, hτ, Hg0⟩ := guard_countU b hb d (by omega) εU hεU0 hεU1
  refine ⟨1, one_pos, fun c4 hc4 _ => ?_⟩
  set c : ℝ := min (min c4 τ) (min cm c2) with hc
  have hc0 : 0 < c := lt_min (lt_min hc4 hτ) (lt_min hcm hc2)
  refine ⟨c, hc0, ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  subst hPd
  obtain ⟨Cm, hCm, νm, Hm⟩ := Gm P rfl hlead CP hCP ν1 bands hbands
  obtain ⟨Cs, hCs, νs, Hs⟩ := Gs P rfl hlead CP hCP ν1 bands hbands
  obtain ⟨νg, Hg⟩ := Hg0 P rfl hlead CP
  dsimp (config := { zeta := false }) only [withCP] at hbands Hm Hs ⊢
  set pr : Prm := ⟨m, E, a0, k, CP, η1, χ⟩ with hpr
  have hΔ : 0 < Dl P.natDegree pr := hΔk0
  -- the band count is bounded (as in `claim_L_growth`)
  set Hmax : ℕ := ⌈4 * ((P.natDegree : ℝ) + 1) / Dl P.natDegree pr⌉₊ with hHmax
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
        Dl P.natDegree pr * ν / 4 ≤ ((bands ν).top h : ℝ) - (bands ν).bot h :=
      fun h hh => (hlen h (Finset.mem_range.1 hh)).1
    have hcn := Finset.card_nsmul_le_sum _ _ _ hlow
    rw [Finset.card_range, nsmul_eq_mul, hsum] at hcn
    have hνr : (1 : ℝ) ≤ ν := by exact_mod_cast hν1
    have hCPr : (CP : ℝ) ≤ ν := by exact_mod_cast hCPν
    have hA : (0 : ℝ) ≤ ((2 * Aex ν : ℕ) : ℝ) := by positivity
    push_cast at hcn hA
    have key : ((bands ν).H : ℝ) * (Dl P.natDegree pr * ν) ≤ 4 * (((P.natDegree : ℝ) + 1) * ν) := by
      nlinarith
    have hle : ((bands ν).H : ℝ) ≤ 4 * ((P.natDegree : ℝ) + 1) / Dl P.natDegree pr := by
      rw [le_div_iff₀ hΔ]
      have hν0 : (0 : ℝ) < ν := by linarith
      nlinarith
    exact Nat.cast_le.1 (hle.trans (Nat.le_ceil _))
  -- the guard margin `ε`
  set ε : ℝ := χ * χ ^ (2 * Hmax) * η1 with hε
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := by
    have h1 : χ * χ ^ (2 * Hmax) ≤ 1 := mul_le_one₀ hχ1 (by positivity) (pow_le_one₀ hχ.le hχ1)
    calc ε ≤ 1 * η1 := mul_le_mul_of_nonneg_right h1 hη1.le
      _ ≤ 1 := by linarith
  have hεε : ε = εU := rfl
  refine ⟨2 + 12 + Cm + Cs, by positivity,
    max (max ν1 (max CP 1)) (max νg (max νm νs)), fun ν hν l hl1 hl2 => ?_⟩
  have hν1 : ν1 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hν
  have hνCP : CP ≤ ν :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hν
  have hνone : 1 ≤ ν :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hν
  have hνg : νg ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν
  have hνm : νm ≤ ν :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hν
  have hνs : νs ≤ ν :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hν
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  set X : ℝ := (b : ℝ) ^ ν with hX
  have hX1 : 1 ≤ X := one_le_pow₀ hb1.le
  have hX0 : 0 < X := by linarith
  set ct : Ctx := ⟨b, P, pr, ν, bands ν⟩ with hct
  -- `η_h ≤ η₁ ≤ Δ/10`, so the box coordinates are within the stability range
  have hRb : ∀ h : ℕ, (ct.R h : ℝ) ≤ X ^ (Δk / 10) := by
    intro h
    have hηh : ct.η h ≤ Δk / 10 := by
      show χ ^ (2 * h) * η1 ≤ Δk / 10
      have : χ ^ (2 * h) ≤ 1 := pow_le_one₀ hχ.le hχ1
      nlinarith
    calc (ct.R h : ℝ) ≤ X ^ ct.η h := Nat.floor_le (Real.rpow_nonneg hX0.le _)
      _ ≤ X ^ (Δk / 10) := Real.rpow_le_rpow_of_exponent_le hX1 hηh
  have hstab : ∀ u ∈ ct.ubox, ∀ y < ct.Y, ∑ x ∈ Ico (-(ct.Xn : ℤ)) (5 * ct.Xn), ∑ M ∈ C2.Mset ct,
        |C2.Wext ct 1 (ct.pos x M u y) M - C2.Wext ct 1 x M| / C2.Z ct 1 /
          (4 * (ct.Xn : ℝ) * (C2.Mset ct).card) ≤ Cs * X ^ (-c2) := by
    intro u hu y hy
    rw [Ctx.ubox, Fintype.mem_piFinset] at hu
    refine Hs ν hνs (fun h _ => (u h : ℤ)) (fun _ => (y : ℤ)) (fun h _ => ?_) (fun _ => ?_)
    · have h1 : ((u h : ℤ) : ℝ) ≤ ct.R h := by
        have := Finset.mem_range.1 (hu h)
        exact_mod_cast this.le
      rw [abs_of_nonneg (by positivity)]
      exact h1.trans (hRb h)
    · have h1 : ((y : ℤ) : ℝ) ≤ ct.Y := by exact_mod_cast hy.le
      rw [abs_of_nonneg (by positivity)]
      exact h1.trans (hRb _)
  have hmass := (Hm ν hνm).2
  -- the lower edge is at distance `≥ εν` below the top
  have hwd : ε * ν ≤ ct.wd (ct.H - 1) := by
    show χ * χ ^ (2 * Hmax) * η1 * ν ≤ χ * (χ ^ (2 * ((bands ν).H - 1)) * η1) * ν
    have hH := hHb ν hν1 hνCP hνone
    have : χ ^ (2 * Hmax) ≤ χ ^ (2 * ((bands ν).H - 1)) :=
      pow_le_pow_of_le_one hχ.le hχ1 (by omega)
    have hνr : (0 : ℝ) ≤ ν := by positivity
    have := mul_le_mul_of_nonneg_left this hχ.le
    have := mul_le_mul_of_nonneg_right this hη1.le
    have := mul_le_mul_of_nonneg_right this hνr
    nlinarith
  have hl1' : (ν : ℝ) ≤ l := by
    have : (0 : ℝ) ≤ ν := by positivity
    linarith
  have hl2' : (l : ℝ) ≤ P.natDegree * ν + CP - ε * ν := by
    have : (l : ℝ) + ct.wd (ct.H - 1) ≤ P.natDegree * ν + CP := hl2
    linarith
  have hcount := Hg ν hνg l hl1' hl2' (X ^ (-c4)) (by positivity)
  have hmain := guard_main ct l (X ^ (-c4)) (Cm * X ^ (-cm)) (Cs * X ^ (-c2))
    (2 * X ^ (-c4) + 12 * X ^ (-τ)) hmass hstab hcount (by positivity)
  refine le_trans hmain ?_
  have hpow : ∀ a : ℝ, c ≤ a → X ^ (-a) ≤ X ^ (-c) := fun a ha =>
    Real.rpow_le_rpow_of_exponent_le hX1 (neg_le_neg ha)
  have e1 := hpow c4 (le_trans (min_le_left _ _) (min_le_left _ _))
  have e2 := hpow τ (le_trans (min_le_left _ _) (min_le_right _ _))
  have e3 := hpow cm (le_trans (min_le_right _ _) (min_le_left _ _))
  have e4 := hpow c2 (le_trans (min_le_right _ _) (min_le_right _ _))
  have f3 := mul_le_mul_of_nonneg_left e3 hCm
  have f4 := mul_le_mul_of_nonneg_left e4 hCs
  nlinarith

/-- `claimQ_cauchy_step`, uniform form (`c40` before `P` and `C_P`). -/
def CauchyQUd (b d : ℕ) : Prop :=
  RegimeQU d (fun pr => ∃ c40 : ℝ, 0 < c40 ∧ ∀ c4 : ℝ, 0 < c4 → c4 < c40 →
    ForPU b d pr (fun P cts => ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
      ∀ x : ℤ, 0 ≤ x → x < 4 * ((cts ν).Xn : ℤ) → ∀ M ∈ C2.Mset (cts ν), C2.W (cts ν) 1 x M ≠ 0 →
      ∀ (hh : Fin (cts ν).H) (lo hi : ℕ), (cts ν).bd.bot hh ≤ lo → hi ≤ (cts ν).bd.top hh →
        (cts ν).wd hh ≤ (hi : ℝ) - lo → (hi : ℝ) - lo ≤ 3 * (cts ν).wd hh →
      ∀ (v : Fin (cts ν).H → ℤ), (∀ i, (|v i| : ℝ) ≤ ((b : ℝ) ^ ν) ^ ((cts ν).Δ / 20)) →
      ∀ (uh : ℤ), (|uh| : ℝ) ≤ ((b : ℝ) ^ ν) ^ ((cts ν).Δ / 20) →
      ∀ (ul : Fin (cts ν).H → ℕ), (∀ i, ul i < (cts ν).R i) → ∀ y < (cts ν).Y,
      ∀ Δt : ℤ, |Δt| < (cts ν).G hh →
        let c : ℤ := x + ∑ i : Fin (cts ν).H, (if i < hh then (cts ν).q i M * v i else 0)
        let n : ℤ := c + (cts ν).q hh M * uh
          + ∑ i : Fin (cts ν).H, (if hh < i then (cts ν).q i M * (ul i : ℤ) else 0)
          + ((cts ν).Q : ℤ) * y
        (∀ α ∈ (cts ν).monos hh, dist1 ((cts ν).fco hh M hi c α * Δt) ≤ 2 * (cts ν).dco hh α) →
        ((b : ℝ) ^ ν) ^ (-c4) < dist1 (((P.eval n : ℤ) : ℝ) / (b : ℝ) ^ lo) →
        H4.word b lo hi (P.eval (n + (cts ν).q hh M * Δt)) = H4.word b lo hi (P.eval n)))

set_option maxHeartbeats 2000000 in
theorem cauchyQUd_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : d = 2) : CauchyQUd b d := by
  intro m E hE a0 c0 l' ha1 ha2 hc0 hs
  obtain ⟨k0, hk⟩ := eq6QUd_holds b hb d hd m E hE a0 c0 l' ha1 ha2 hc0 hs
  refine ⟨k0, fun k hk0 hl => ?_⟩
  obtain ⟨η0, hη0, H⟩ := hk k hk0 hl
  have hm : 1 ≤ m := hE.1
  have hlam : 0 < lam d := by
    unfold lam
    have : (2 : ℝ) ≤ d := by rw [hd]; norm_num
    positivity
  set Δ0 : ℝ := 2 * lam d / (m : ℝ) ^ k with hΔ0
  have hΔ0pos : 0 < Δ0 := by
    have : (0 : ℝ) < m := by exact_mod_cast hm
    positivity
  refine ⟨min η0 (Δ0 / 20), lt_min hη0 (by positivity), fun η1 hη1pos hη1lt => ?_⟩
  obtain ⟨χ0, hχ0, G⟩ := H η1 hη1pos (lt_of_lt_of_le hη1lt (min_le_left _ _))
  have hη1Δ : η1 ≤ Δ0 / 20 := (hη1lt.trans_le (min_le_right _ _)).le
  refine ⟨min χ0 1, lt_min hχ0 one_pos, fun χ hχpos hχlt => ?_⟩
  have eq6 := G χ hχpos (lt_of_lt_of_le hχlt (min_le_left _ _))
  have hχ1 : χ ≤ 1 := (hχlt.trans_le (min_le_right _ _)).le
  set C0 : ℕ := ⌈4 * ((d : ℝ) + 1) / Δ0⌉₊ with hC0
  set c40 : ℝ := χ ^ (2 * C0 + 1) * η1 / 2 with hc40
  have hc40pos : 0 < c40 := by positivity
  refine ⟨c40, hc40pos, fun c4 hc4 hc4lt => ?_⟩
  intro P hPd hlead CP hCP ν1 bands hB
  subst hPd
  obtain ⟨ν6, h6⟩ := eq6 P rfl hlead CP hCP ν1 bands hB
  dsimp (config := { zeta := false }) only [withCP] at hB h6 ⊢
  set pr : Prm := ⟨m, E, a0, k, CP, η1, χ⟩ with hpr
  have hDl : Dl P.natDegree pr = Δ0 := rfl
  have hHb0 : ∀ ν, ν1 ≤ ν → CP ≤ ν → 1 ≤ ν → (bands ν).H ≤ C0 := by
    intro ν hν hCPν hν1
    obtain ⟨hH1, hbot, htop, hcont, hlen⟩ := hB ν hν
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
    have hCPr : (CP : ℝ) ≤ ν := by exact_mod_cast hCPν
    have hA : (0 : ℝ) ≤ ((2 * Aex ν : ℕ) : ℝ) := by positivity
    push_cast at hcn hA
    have hΔ : 0 < Dl P.natDegree pr := by rw [hDl]; exact hΔ0pos
    have key : ((bands ν).H : ℝ) * (Dl P.natDegree pr * ν) ≤ 4 * (((P.natDegree : ℝ) + 1) * ν) := by
      nlinarith
    have hle : ((bands ν).H : ℝ) ≤ 4 * ((P.natDegree : ℝ) + 1) / Dl P.natDegree pr := by
      rw [le_div_iff₀ hΔ]
      have hν0 : (0 : ℝ) < ν := by linarith
      nlinarith
    rw [hDl] at hle
    exact Nat.cast_le.1 (hle.trans (Nat.le_ceil _))
  have hHb : ∀ ν, max ν1 (max CP 1) ≤ ν → (bands ν).H ≤ C0 := fun ν hν =>
    hHb0 ν (le_trans (le_max_left _ _) hν) (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν)
      (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hν)
  set d : ℕ := P.natDegree with hdd
  obtain ⟨n1, hn1⟩ := claim_cauchy_step_large b hb c4 (4 * ((d * d ^ (C0 + 1) : ℕ) : ℝ)) hc4
  obtain ⟨n2, hn2⟩ := claim_cauchy_step_large b hb Δ0 4 hΔ0pos
  obtain ⟨n3, hn3⟩ := claim_cauchy_step_large b hb (Δ0 / 20) 2 (by positivity)
  refine ⟨max (max ν1 ν6) (max (max CP 1) (max n1 (max n2 n3))), fun ν hν => ?_⟩
  have hν1 : ν1 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hν
  have hν6 : ν6 ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hν
  have hνCP1 : max CP 1 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν
  have hν01 : 1 ≤ ν := le_trans (le_max_right _ _) hνCP1
  have hνn1 : n1 ≤ ν := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hν
  have hνn2 : n2 ≤ ν := le_trans (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_max_right _ _)) (le_max_right _ _)) hν
  have hνn3 : n3 ≤ ν := le_trans (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
    (le_max_right _ _)) (le_max_right _ _)) hν
  have hHν : (bands ν).H ≤ C0 := hHb ν (max_le hν1 hνCP1)
  have hd0 : 1 ≤ d := by omega
  have hKmono : (d * d ^ ((bands ν).H + 1) : ℕ) ≤ d * d ^ (C0 + 1) :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hd0 (by omega))
  have hKR : (((d * d ^ ((bands ν).H + 1) : ℕ)) : ℝ) ≤ ((d * d ^ (C0 + 1) : ℕ) : ℝ) := by
    exact_mod_cast hKmono
  have hc40le : c40 ≤ η1 / 2 := by
    have : χ ^ (2 * C0 + 1) ≤ 1 := pow_le_one₀ hχpos.le hχ1
    rw [hc40]; nlinarith
  refine cauchy_step_nu (⟨b, P, pr, ν, bands ν⟩ : Ctx) hb (by show P.natDegree ≠ 0; omega) c4 hc4 (hB ν hν1)
    ?_ hη1pos ?_ hχpos hχ1 ?_ ?_ ?_ ?_ ?_ (h6 ν hν6)
  · show 0 < Dl P.natDegree pr
    rw [hDl]; exact hΔ0pos
  · show η1 ≤ Dl P.natDegree pr / 20
    rw [hDl]; exact hη1Δ
  · intro h
    show 2 * c4 ≤ χ * (χ ^ (2 * (h : ℕ)) * η1)
    have hhC : (h : ℕ) ≤ C0 := le_trans (Nat.le_of_lt h.isLt) hHν
    have h1 : χ ^ (2 * C0 + 1) ≤ χ ^ (2 * (h : ℕ) + 1) :=
      pow_le_pow_of_le_one hχpos.le hχ1 (by omega)
    have : χ * (χ ^ (2 * (h : ℕ)) * η1) = χ ^ (2 * (h : ℕ) + 1) * η1 := by ring
    rw [this]
    have := mul_le_mul_of_nonneg_right h1 hη1pos.le
    rw [hc40] at hc4lt
    linarith
  · show c4 ≤ 10 * Dl P.natDegree pr
    rw [hDl]; linarith
  · show 4 * (((d * d ^ ((bands ν).H + 1) : ℕ) : ℝ)) ≤ ((b : ℝ) ^ ν) ^ c4
    have := hn1 ν hνn1
    linarith
  · show 4 ≤ ((b : ℝ) ^ ν) ^ (Dl P.natDegree pr)
    rw [hDl]; exact hn2 ν hνn2
  · show 2 ≤ ((b : ℝ) ^ ν) ^ (Dl P.natDegree pr / 20)
    rw [hDl]; exact hn3 ν hνn3

/-- the degree-2 instances. -/
def Eq6QU (b : ℕ) : Prop := Eq6QUd b 2
def GuardQU (b : ℕ) : Prop := GuardQUd b 2
def CauchyQU (b : ℕ) : Prop := CauchyQUd b 2

theorem eq6QU_holds (b : ℕ) (hb : 2 ≤ b) : Eq6QU b := eq6QUd_holds b hb 2 rfl
theorem guardQU_holds (b : ℕ) (hb : 2 ≤ b) : GuardQU b := guardQUd_holds b hb 2 rfl
theorem cauchyQU_holds (b : ℕ) (hb : 2 ≤ b) : CauchyQU b := cauchyQUd_holds b hb 2 rfl

end

end H4.IntQU

#print axioms H4.IntQU.massQUd_holds
#print axioms H4.IntQU.stabilityQUd_holds
#print axioms H4.IntQU.eq6QUd_holds
#print axioms H4.IntQU.guardQUd_holds
#print axioms H4.IntQU.cauchyQUd_holds
#print axioms H4.IntQU.eq6QU_holds
#print axioms H4.IntQU.guardQU_holds
#print axioms H4.IntQU.cauchyQU_holds
