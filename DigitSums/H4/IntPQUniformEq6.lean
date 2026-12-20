import Mathlib
import DigitSums.H4.IntPQUniform
import DigitSums.H4.IntPQC_eq6
import DigitSums.H4.IntPQC_cauchy_step

/-!
# G2 pairs `d = 2`: `claimPQ_eq6` and `claimPQ_cauchy_step` with choices before `P`

Ports of `claimPQ_eq6_holds` (no saving; `k ≥ ⌈64 λ_2 / c0⌉`) and `claimPQ_cauchy_step_of`
(`c40 = χ^{2H_max+1} η₁/2`, `H_max = ⌈4(3d+2)/Δ⌉`, `η₁ ≤ Δ/20`, `χ ≤ 1`), with `P` introduced
after the regime choices and `c40`.
-/

open Finset Polynomial
open scoped Classical
set_option linter.unusedVariables false

namespace H4.IntPQU

open H4.Int H4.IntPQ H4.IntPU
open H4.IntP hiding claimP_eq4_Ico_sum claimP_eq4_R3 claimP_eq4_Xi claimP_eq4_e1 claimP_eq4_e2 claimP_eq4_e3 claimP_eq4_e4 claimP_eq4_hasse_eval claimP_eq4_kbox_card claimP_eq4_mono claimP_eq4_pc claimP_eq4_sum_pi5
open H4.IntQ (muQ BexQ)
noncomputable section

/-- `claimPQ_eq6`, uniform form (no saving; the regime thresholds before `P`). -/
def Eq6PQU (b d : ℕ) (u : ℝ) : Prop :=
  PRegimeQU d (fun pp => ForPPU b d u pp (fun P pcs => ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
      ∀ K, Kok b u ν K →
      ∀ x : ℤ, 0 ≤ x → x < ((pcs ν K).xN : ℤ) → ∀ M ∈ Q2.Mset (pcs ν K),
      ∀ k1 ∈ (pcs ν K).kbox, ∀ k2 ∈ (pcs ν K).kbox, Q2.W (pcs ν K) 1 x M k1 k2 ≠ 0 →
      ∀ ii : Bool, ∀ h : Fin (pcs ν K).H, ∀ (uu : Fin (pcs ν K).H → ℤ) (y : ℤ),
        (∀ i, (|uu i| : ℝ) ≤ ((b : ℝ) ^ ν) ^ ((pcs ν K).base.Δ / 10)) →
        (|y| : ℝ) ≤ ((b : ℝ) ^ ν) ^ ((pcs ν K).base.Δ / 10) →
        let z : ℤ := x + ∑ i : Fin (pcs ν K).H,
          (if i = h then 0 else (pcs ν K).base.q i M * uu i) + ((pcs ν K).base.Q : ℤ) * y
        dist1 ((((Pk P (kOf k1 k2 ii)).eval (z + (pcs ν K).base.q h M * uu h)
            - (Pk P (kOf k1 k2 ii)).eval z
            - (pcs ν K).base.q h M * uu h * (derivative (Pk P (kOf k1 k2 ii))).eval z : ℤ) : ℝ) /
              (b : ℝ) ^ ((pcs ν K).bd.p h))
          ≤ ((b : ℝ) ^ ν) ^ (-(15 * (pcs ν K).base.Δ))))

set_option maxHeartbeats 4000000 in
/-- **PROVED**: `Eq6PQU` (proof of `claimPQ_eq6_holds`, regime before `P`). -/
theorem eq6PQU_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd2 : d = 2) (u : ℝ) (hu : 0 < u) :
    Eq6PQU b d u := by
  intro m E hE a0 c0 l' ha hc0
  have hlam : lam 2 = 1 / 2000 := by unfold lam; norm_num
  set K : ℝ := 64 * lam 2 / c0 with hK
  refine ⟨⌈K⌉₊, fun k hk hl' => ⟨1, one_pos, fun η1 hη1 _ => ⟨1, one_pos, fun χ hχ _ => ?_⟩⟩⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  subst hPd
  have hd : P.natDegree = 2 := hd2
  dsimp (config := { zeta := false, beta := false }) only [pwithCP] at hbands ⊢
  have hE2 : HaightOK 2 m E := by rw [← hd]; exact hE
  have hm2 : 2 ≤ m := H4.IntQ.eq6_m_ge m E hE2
  set pp : PPrm := ⟨m, E, a0, k, CP, η1, χ⟩ with hpp
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm2
  have hmk : (0 : ℝ) < (m : ℝ) ^ k := by positivity
  set Δ : ℝ := 2 * lam 2 / (m : ℝ) ^ k with hΔset
  have hΔ : 0 < Δ := by rw [hΔset, hlam]; positivity
  have hkK : K < (m : ℝ) ^ k := by
    have h1 : (k : ℝ) < 2 ^ k := by exact_mod_cast Nat.lt_two_pow_self
    have h2 : (2 : ℝ) ^ k ≤ (m : ℝ) ^ k := pow_le_pow_left₀ (by norm_num) hmR k
    have h3 : K ≤ (k : ℝ) := (Nat.le_ceil K).trans (by exact_mod_cast hk)
    linarith
  have hgap : 32 * Δ < c0 := by
    have h1 : 64 * lam 2 < (m : ℝ) ^ k * c0 := (div_lt_iff₀ hc0).1 hkK
    have h2 : 32 * (2 * lam 2 / (m : ℝ) ^ k) = (64 * lam 2) / (m : ℝ) ^ k := by ring
    rw [hΔset, h2, div_lt_iff₀ hmk]
    linarith
  set c : ℝ := (P.leadingCoeff : ℝ) with hcdef
  obtain ⟨νa, hνa⟩ := H4.Int.claim_eq6_tend b hb (c0 / 2) (by positivity) (4 * (4 * |c|))
  obtain ⟨νc, hνc⟩ : ∃ νc : ℕ, ∀ ν : ℕ, νc ≤ ν → (3 : ℝ) < c0 * ν := by
    refine ⟨⌈(3 : ℝ) / c0⌉₊ + 1, fun ν hν => ?_⟩
    have h1 : (3 : ℝ) / c0 ≤ ⌈(3 : ℝ) / c0⌉₊ := Nat.le_ceil _
    have h2 : (⌈(3 : ℝ) / c0⌉₊ : ℝ) + 1 ≤ ν := by exact_mod_cast hν
    have := (div_le_iff₀ hc0).1 h1
    nlinarith
  refine ⟨max (max ν1 1) (max νa νc),
    fun ν hν KK hKK x hx0 hx4 M hM k1 hk1 k2 hk2 hW ii h uu y hu' hy' => ?_⟩
  have hν1 : ν1 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hν
  have hνone : 1 ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hν
  have hνa' : νa ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν
  have hνc' : νc ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hν
  set pc : PCtx := ⟨b, P, pp.at b ν KK, ν, KK, bands ν KK⟩ with hpc
  have hKK1 : 1 ≤ KK := Kok_one_le hb hu hKK
  obtain ⟨ht0, ht2⟩ := tv_bounds hb hνone hKK1 hKK.2
  set tt : ℝ := tv b ν KK with htt
  have hB : BandsOKP P (pp.at b ν KK) ν tt (bands ν KK) := hbands ν hν1 KK hKK
  obtain ⟨ha1, ha2, hS⟩ := ha tt ht0 ht2
  rw [hd] at ha1 hS
  set X : ℝ := (b : ℝ) ^ ν with hXdef
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hb1' : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have hb1 : (1 : ℝ) ≤ b := hb1'.le
  have hX1 : 1 ≤ X := one_le_pow₀ hb1
  have hX0 : 0 < X := by linarith
  have hXne : X ≠ 1 := by rw [hXdef]; exact ne_of_gt (one_lt_pow₀ hb1' (by omega))
  have hKX : (KK : ℝ) = X ^ tt := by
    rw [htt]; unfold tv; rw [Real.rpow_logb hX0 hXne (by exact_mod_cast hKK1)]
  have hRHS : 0 ≤ X ^ (-(15 * Δ)) := by positivity
  have hΔeq : pc.base.Δ = Δ := by
    show Dl P.natDegree (pp.at b ν KK) = _
    rw [hd]; rfl
  -- the label
  have hkmem : ∀ kk ∈ pc.kbox, KK ≤ kk ∧ kk < 2 * KK := fun kk hk => by
    unfold PCtx.kbox at hk; exact Finset.mem_Ico.mp hk
  have hkkb : KK ≤ kOf k1 k2 ii ∧ kOf k1 k2 ii < 2 * KK := by
    unfold kOf; split_ifs
    · exact hkmem k2 hk2
    · exact hkmem k1 hk1
  have hk0 : kOf k1 k2 ii ≠ 0 := by omega
  have hdeg : (Pk P (kOf k1 k2 ii)).natDegree = 2 := by
    rw [claimP_eq6_Pk_deg P _ hk0, hd]
  set cr : ℝ := ((Pk P (kOf k1 k2 ii)).leadingCoeff : ℝ) with hcrdef
  have hcrabs : |cr| ≤ (4 * |c|) * X ^ (2 * tt) := by
    rw [hcrdef, claimPQ_eq6_lc P hd _ hk0]
    push_cast
    rw [abs_mul, abs_pow, Nat.abs_cast]
    have hk2r : ((kOf k1 k2 ii : ℕ) : ℝ) ≤ 2 * X ^ tt := by
      rw [← hKX]; exact_mod_cast (by omega : kOf k1 k2 ii ≤ 2 * KK)
    have hsq : ((kOf k1 k2 ii : ℕ) : ℝ) ^ 2 ≤ 4 * X ^ (2 * tt) := by
      have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) hk2r 2
      have h2 : (X ^ tt) ^ 2 = X ^ (2 * tt) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hX0.le]; congr 1; push_cast; ring
      nlinarith
    calc |c| * ((kOf k1 k2 ii : ℕ) : ℝ) ^ 2 ≤ |c| * (4 * X ^ (2 * tt)) :=
          mul_le_mul_of_nonneg_left hsq (abs_nonneg _)
      _ = _ := by ring
  -- band data
  obtain ⟨l, hl0, hl1, e, he, e', he', hpe, hae⟩ := (hB.2.2.2.2 h h.2).2.2.2.2
  set p : ℕ := (bands ν KK).p h with hpdef
  set a : ℕ := (bands ν KK).a h with hadef
  intro z
  beta_reduce
  rw [H4.IntQ.eq6_quad (Pk P (kOf k1 k2 ii)) hdeg z]
  rw [hΔeq]
  have hq : pc.base.q h M = (b : ℤ) ^ a * M := rfl
  have hpp' : pc.bd.p h = p := rfl
  -- u bound
  have hU : ((uu h : ℝ)) ^ 2 ≤ X ^ (Δ / 5) := by
    have h1 : |(uu h : ℝ)| ≤ X ^ (Δ / 10) := by rw [← hΔeq]; exact hu' h
    have h2 : ((uu h : ℝ)) ^ 2 = |(uu h : ℝ)| ^ 2 := (sq_abs _).symm
    have h3 : (X ^ (Δ / 10)) ^ 2 = X ^ (Δ / 5) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hX0.le]; congr 1; push_cast; ring
    rw [h2, ← h3]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hU0 : 0 ≤ ((uu h : ℝ)) ^ 2 := sq_nonneg _
  rcases le_or_gt p (2 * a) with hpa | hpa
  · -- integer case
    have hval : ((((Pk P (kOf k1 k2 ii)).leadingCoeff * (pc.base.q h M * uu h) ^ 2 : ℤ) : ℝ)
          / (b : ℝ) ^ p) =
        (((Pk P (kOf k1 k2 ii)).leadingCoeff * (M : ℤ) ^ 2 * uu h ^ 2 * (b : ℤ) ^ (2 * a - p) : ℤ)
          : ℝ) := by
      rw [hq]
      have hpw : (b : ℝ) ^ (2 * a) = (b : ℝ) ^ p * (b : ℝ) ^ (2 * a - p) := by
        rw [← pow_add]; congr 1; omega
      push_cast
      rw [div_eq_iff (by positivity)]
      calc (((Pk P (kOf k1 k2 ii)).leadingCoeff : ℤ) : ℝ) * ((b : ℝ) ^ a * (M : ℝ) * (uu h : ℝ)) ^ 2
          = (((Pk P (kOf k1 k2 ii)).leadingCoeff : ℤ) : ℝ) * (M : ℝ) ^ 2 * (uu h : ℝ) ^ 2
              * (b : ℝ) ^ (2 * a) := by ring
        _ = _ := by rw [hpw]; ring
    rw [hval, H4.Int.claim_eq6_dist1_int]
    exact hRHS
  · -- D = p - 2a > 0
    set Dn : ℕ := p - 2 * a with hDn
    have hpw : (b : ℝ) ^ p = (b : ℝ) ^ (2 * a) * (b : ℝ) ^ Dn := by
      rw [← pow_add]; congr 1; omega
    have hval : ((((Pk P (kOf k1 k2 ii)).leadingCoeff * (pc.base.q h M * uu h) ^ 2 : ℤ) : ℝ)
          / (b : ℝ) ^ p) =
        (((uu h ^ 2 : ℤ)) : ℝ) * ((M : ℝ) ^ 2 * cr / (b : ℝ) ^ Dn) := by
      rw [hq, hpw, hcrdef]
      push_cast
      have : (b : ℝ) ^ Dn ≠ 0 := by positivity
      have : (b : ℝ) ^ (2 * a) ≠ 0 := by positivity
      field_simp
      ring
    rw [hval]
    have hDz : (p : ℤ) - 2 * (a : ℤ) = ((Dn : ℕ) : ℤ) := by omega
    rcases lt_or_ge (Dn : ℝ) ((0.1 + 2 * tt) * ν) with hact | hinact
    · -- active slot
      set τ : ℕ × ℕ × ℤ := (2, 0, (p : ℤ) - 2 * (a : ℤ)) with hτ
      have hτs : τ ∈ pc.base.slots := by
        have := H4.Int.claim_eq6_slot pc.base h [] 0
          (by show 0 + 2 + 0 ≤ P.natDegree; omega)
        simp only [List.map_nil, List.sum_nil, List.length_nil, Nat.cast_zero, CharP.cast_eq_zero,
          zero_mul, sub_zero, zero_add] at this
        exact this
      have hτa : τ ∈ Q2.activeP pc := by
        refine Finset.mem_filter.2 ⟨hτs, ?_, ?_⟩
        · show 0 < (p : ℤ) - 2 * (a : ℤ); omega
        · show (((p : ℤ) - 2 * (a : ℤ) : ℤ) : ℝ) <
            (((P.natDegree : ℕ) : ℝ) - ((2 : ℕ) : ℝ) - ((0 : ℕ) : ℝ) + ((2 : ℕ) : ℝ) * muQ
              + ((P.natDegree : ℕ) : ℝ) * tv b ν KK) * ν
          rw [hDz, hd]
          unfold muQ
          push_cast
          rw [← htt]
          linarith
      have h1 := Finset.prod_ne_zero_iff.1 hW τ hτa
      have hsig : 0 < pc.base.sig τ := claim_stability_sig_pos pc.base hb τ
      have h1' : ptent (1 * pc.base.sig τ) ((pc.lab (kOf k1 k2 ii)).phi τ x M) ≠ 0 := by
        cases ii
        · exact left_ne_zero_of_mul h1
        · exact right_ne_zero_of_mul h1
      rw [one_mul] at h1'
      have h2 := H4.Int.claim_eq6_ptent _ _ hsig h1'
      have hphi : (pc.lab (kOf k1 k2 ii)).phi τ x M = (M : ℝ) ^ 2 * cr / (b : ℝ) ^ Dn := by
        show (M : ℝ) ^ 2 * (((hasseDeriv (2 + 0) (Pk P (kOf k1 k2 ii))).eval x : ℤ) : ℝ) /
          (b : ℝ) ^ ((p : ℤ) - 2 * (a : ℤ)) = _
        rw [add_zero, H4.IntQ.eq6_hasse _ hdeg, hDz, zpow_natCast]
      have hsig' : pc.base.sig τ = X ^ (-(10 * ((2 : ℝ) + 0) * Δ)) := by
        rw [← hΔeq]
        unfold H4.Int.Ctx.sig
        simp [hτ]
        rfl
      rw [hphi, hsig'] at h2
      calc H4.dist1 (((uu h ^ 2 : ℤ) : ℝ) * ((M : ℝ) ^ 2 * cr / (b : ℝ) ^ Dn))
          ≤ |((uu h ^ 2 : ℤ) : ℝ)| * H4.dist1 ((M : ℝ) ^ 2 * cr / (b : ℝ) ^ Dn) :=
            H4.Int.claim_eq6_dist1_intmul _ _
        _ = ((uu h : ℝ)) ^ 2 * H4.dist1 ((M : ℝ) ^ 2 * cr / (b : ℝ) ^ Dn) := by
            push_cast; rw [abs_of_nonneg hU0]
        _ ≤ X ^ (-(15 * Δ)) :=
            H4.IntQ.eq6_fin_act X Δ _ _ hX1 hΔ hU0 hU (H4.Int.claim_eq6_dist1_nonneg _) h2
    · -- inactive: separation (second target `.1 + 2t`)
      have hmem : e' + e' ∈ H4.nfold (H4.digitSet m E k) 2 := by
        have := H4.Int.claim_eq6_nfold_two (H4.digitSet m E k)
          (fun i : Fin 0 => Fin.elim0 i) (fun i => Fin.elim0 i) [] e' he'
        simpa using this
      have hsep := (hS k hl' 2 0 le_rfl (by norm_num) l hl0 (by rw [← hd]; exact hl1) (e' + e')
        hmem).2
      set v : ℝ := 2 * lam 2 * (l : ℝ) - 2 * a0 tt - lam 2 * ((e' + e' : ℕ) : ℝ) / (m : ℝ) ^ k
        with hv
      have hsep' : c0 ≤ |v - (0.1 + 2 * tt)| := by
        rw [hv]
        convert hsep using 2
        unfold muQ; push_cast; ring
      have harg1 : 0 ≤ (a0 tt + lam 2 * (e : ℝ) / (m : ℝ) ^ k) * ν := by
        have : 0 < lam 2 := by rw [hlam]; norm_num
        have : 0 < a0 tt := lt_of_lt_of_le this ha1
        positivity
      have hpe2 : (p : ℝ) =
          ((⌈2 * lam 2 * ((l : ℝ) + ((e : ℝ) - e') / (m : ℝ) ^ k) * ν⌉₊ : ℕ) : ℝ) := by
        rw [hd] at hpe; exact_mod_cast hpe
      have hae2 : (a : ℝ) = ((⌊(a0 tt + lam 2 * (e : ℝ) / (m : ℝ) ^ k) * ν⌋₊ : ℕ) : ℝ) := by
        rw [hd] at hae; exact_mod_cast hae
      have hp_lo : 2 * lam 2 * ((l : ℝ) + ((e : ℝ) - e') / (m : ℝ) ^ k) * ν ≤ (p : ℝ) :=
        le_of_le_of_eq (Nat.le_ceil _) hpe2.symm
      have ha_hi : (a : ℝ) ≤ (a0 tt + lam 2 * (e : ℝ) / (m : ℝ) ^ k) * ν :=
        le_of_eq_of_le hae2 (Nat.floor_le harg1)
      have ha_lo : (a0 tt + lam 2 * (e : ℝ) / (m : ℝ) ^ k) * ν < (a : ℝ) + 1 :=
        lt_of_lt_of_eq (Nat.lt_floor_add_one _) (by rw [hae2])
      have hppos : 0 < p := by omega
      have hp_hi : (p : ℝ) < 2 * lam 2 * ((l : ℝ) + ((e : ℝ) - e') / (m : ℝ) ^ k) * ν + 1 := by
        have hpos : 0 < 2 * lam 2 * ((l : ℝ) + ((e : ℝ) - e') / (m : ℝ) ^ k) * ν := by
          have h0 : (0 : ℝ) <
              ((⌈2 * lam 2 * ((l : ℝ) + ((e : ℝ) - e') / (m : ℝ) ^ k) * ν⌉₊ : ℕ) : ℝ) :=
            lt_of_lt_of_eq (by exact_mod_cast hppos : (0 : ℝ) < p) hpe2
          exact Nat.ceil_pos.1 (by exact_mod_cast h0)
        exact lt_of_eq_of_lt hpe2 (Nat.ceil_lt_add_one hpos.le)
      have hDnR : (Dn : ℝ) = (p : ℝ) - 2 * (a : ℝ) := by
        rw [hDn]; push_cast [show 2 * a ≤ p by omega]; ring
      have hvν : v * ν = 2 * lam 2 * ((l : ℝ) + ((e : ℝ) - e') / (m : ℝ) ^ k) * ν
          - 2 * ((a0 tt + lam 2 * (e : ℝ) / (m : ℝ) ^ k) * ν) := by
        rw [hv]; push_cast; ring
      have hlo : v * ν ≤ (Dn : ℝ) := by rw [hDnR]; linarith
      have hhi : (Dn : ℝ) < v * ν + 3 := by rw [hDnR]; linarith
      have hDbig := claimPQ_eq6_sep (Dn : ℝ) v ν c0 (0.1 + 2 * tt) (by positivity) hlo hhi hsep'
        (hνc ν hνc') hinact
      -- magnitudes
      have hMb : (M : ℝ) ≤ 2 * X ^ (0.05 : ℝ) := by
        have hM' := (Finset.mem_Icc.1 hM).2
        have h0 : (0 : ℝ) ≤ 2 * X ^ (0.05 : ℝ) := by positivity
        calc (M : ℝ) ≤ (⌊2 * X ^ (0.05 : ℝ)⌋₊ : ℝ) := by
              have : M ≤ ⌊2 * pc.base.Xr ^ muQ⌋₊ := hM'
              unfold muQ at this
              exact_mod_cast this
          _ ≤ 2 * X ^ (0.05 : ℝ) := Nat.floor_le h0
      have hbD : X ^ (0.1 + 2 * tt + c0) ≤ (b : ℝ) ^ Dn := by
        rw [hXdef, ← Real.rpow_natCast (b : ℝ) ν, ← Real.rpow_mul hb0.le,
          ← Real.rpow_natCast (b : ℝ) Dn]
        exact Real.rpow_le_rpow_of_exponent_le hb1 (by linarith)
      calc H4.dist1 (((uu h ^ 2 : ℤ) : ℝ) * ((M : ℝ) ^ 2 * cr / (b : ℝ) ^ Dn))
          ≤ |((uu h ^ 2 : ℤ) : ℝ) * ((M : ℝ) ^ 2 * cr / (b : ℝ) ^ Dn)| :=
            H4.Int.claim_eq6_dist1_le_abs' _
        _ = |cr| * (M : ℝ) ^ 2 * ((uu h : ℝ)) ^ 2 / (b : ℝ) ^ Dn := by
            push_cast
            rw [abs_mul, abs_div, abs_mul, abs_of_nonneg hU0,
              abs_of_nonneg (sq_nonneg (M : ℝ)),
              abs_of_pos (by positivity : (0 : ℝ) < (b : ℝ) ^ Dn)]
            ring
        _ ≤ X ^ (-(15 * Δ)) :=
            claimPQ_eq6_fin_inact X Δ c0 tt (4 * |c|) |cr| (M : ℝ) _ _ hX1 hΔ (abs_nonneg _)
              hcrabs (by positivity) (hνa ν hνa') (Nat.cast_nonneg _) hMb hU0 hU hbD hgap

/-- `claimPQ_cauchy_step`, uniform form: `c40` before `P`. -/
def CauchyPQU (b d : ℕ) (u : ℝ) : Prop :=
  PRegimeQU d (fun pp => ∃ c40 : ℝ, 0 < c40 ∧ ∀ c4 : ℝ, 0 < c4 → c4 < c40 →
    ForPPU b d u pp (fun P pcs => ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b u ν K →
      ∀ x : ℤ, 0 ≤ x → x < ((pcs ν K).xN : ℤ) → ∀ M ∈ Q2.Mset (pcs ν K),
      ∀ k1 ∈ (pcs ν K).kbox, ∀ k2 ∈ (pcs ν K).kbox, Q2.W (pcs ν K) 1 x M k1 k2 ≠ 0 → ∀ ii : Bool,
      ∀ (hh : Fin (pcs ν K).H) (lo hi : ℕ), (pcs ν K).bd.bot hh ≤ lo → hi ≤ (pcs ν K).bd.top hh →
        (pcs ν K).base.wd hh ≤ (hi : ℝ) - lo → (hi : ℝ) - lo ≤ 3 * (pcs ν K).base.wd hh →
      ∀ (v : Fin (pcs ν K).H → ℤ), (∀ i, (|v i| : ℝ) ≤ ((b : ℝ) ^ ν) ^ ((pcs ν K).base.Δ / 20)) →
      ∀ (uh : ℤ), (|uh| : ℝ) ≤ ((b : ℝ) ^ ν) ^ ((pcs ν K).base.Δ / 20) →
      ∀ (ul : Fin (pcs ν K).H → ℕ), (∀ i, ul i < (pcs ν K).base.R i) → ∀ y < (pcs ν K).base.Y,
      ∀ Δt : ℤ, |Δt| < (pcs ν K).base.G hh →
        let c : ℤ := x + ∑ i : Fin (pcs ν K).H, (if i < hh then (pcs ν K).base.q i M * v i else 0)
        let n : ℤ := c + (pcs ν K).base.q hh M * uh
          + ∑ i : Fin (pcs ν K).H, (if hh < i then (pcs ν K).base.q i M * (ul i : ℤ) else 0)
          + ((pcs ν K).base.Q : ℤ) * y
        (∀ α ∈ ((pcs ν K).lab (kOf k1 k2 ii)).monos hh,
          dist1 (((pcs ν K).lab (kOf k1 k2 ii)).fco hh M hi c α * Δt)
            ≤ 2 * ((pcs ν K).lab (kOf k1 k2 ii)).dco hh α) →
        ((b : ℝ) ^ ν) ^ (-c4) < dist1 ((((Pk P (kOf k1 k2 ii)).eval n : ℤ) : ℝ) / (b : ℝ) ^ lo) →
        H4.word b lo hi ((Pk P (kOf k1 k2 ii)).eval (n + (pcs ν K).base.q hh M * Δt))
          = H4.word b lo hi ((Pk P (kOf k1 k2 ii)).eval n)))

set_option maxHeartbeats 4000000 in
/-- **PROVED**: `CauchyPQU` (proof of `claimPQ_cauchy_step_of`, `c40` before `P`). -/
theorem cauchyPQU_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd2 : d = 2) (u : ℝ) (hu : 0 < u) :
    CauchyPQU b d u := by
  intro m E hE a0 c0 l' ha hc0
  obtain ⟨k0, hk⟩ := eq6PQU_holds b hb d hd2 u hu m E hE a0 c0 l' ha hc0
  refine ⟨k0, fun k hk0 hl => ?_⟩
  obtain ⟨η0, hη0, H⟩ := hk k hk0 hl
  have hm : 1 ≤ m := hE.1
  have hlam : 0 < lam d := by
    unfold lam
    rw [hd2]; norm_num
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
  set Hmax : ℕ := ⌈4 * (3 * (d : ℝ) + 2) / Δ0⌉₊ with hHmax
  set c40 : ℝ := χ ^ (2 * Hmax + 1) * η1 / 2 with hc40
  have hc40pos : 0 < c40 := by positivity
  refine ⟨c40, hc40pos, fun c4 hc4 hc4lt => ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  subst hPd
  have hd : P.natDegree = 2 := hd2
  dsimp (config := { zeta := false }) only [pwithCP] at hbands ⊢
  obtain ⟨ν6, h6⟩ := eq6 P rfl hlead CP hCP ν1 bands hbands
  dsimp only [pwithCP] at h6
  set pp : PPrm := ⟨m, E, a0, k, CP, η1, χ⟩ with hpp
  have hDl : ∀ ν K, Dl P.natDegree (pp.at b ν K) = Δ0 := fun ν K => rfl
  have hHb : ∀ ν, ν1 ≤ ν → CP + 1 ≤ ν → ∀ K, Kok b u ν K → (bands ν K).H ≤ Hmax := by
    intro ν hν hCPν K hK
    obtain ⟨hH1, hbot, htop, hcont, hlen⟩ := hbands ν hν K hK
    rw [hDl] at hlen
    have tele : ∀ n, n < (bands ν K).H → ∑ h ∈ Finset.range (n + 1),
        (((bands ν K).top h : ℝ) - (bands ν K).bot h) = (bands ν K).top n - (bands ν K).bot 0 := by
      intro n
      induction n with
      | zero => intro _; simp
      | succ n ih =>
        intro hn
        rw [Finset.sum_range_succ, ih (by omega), hcont n (by omega)]
        ring
    have hsum := tele ((bands ν K).H - 1) (by omega)
    rw [show (bands ν K).H - 1 + 1 = (bands ν K).H by omega, htop, hbot] at hsum
    have hlow : ∀ h ∈ Finset.range (bands ν K).H,
        Δ0 * ν / 4 ≤ ((bands ν K).top h : ℝ) - (bands ν K).bot h :=
      fun h hh => (hlen h (Finset.mem_range.1 hh)).1
    have hcn := Finset.card_nsmul_le_sum _ _ _ hlow
    rw [Finset.card_range, nsmul_eq_mul, hsum] at hcn
    have hνr : (1 : ℝ) ≤ ν := by exact_mod_cast (by omega : 1 ≤ ν)
    have hCPr : (CP : ℝ) + 1 ≤ ν := by exact_mod_cast hCPν
    obtain ⟨ht0, ht2⟩ := tv_bounds hb (by omega) (Kok_one_le hb hu hK) hK.2
    have hceil : ((⌈(P.natDegree : ℝ) * (1 + tv b ν K) * ν⌉₊ : ℕ) : ℝ)
        ≤ (P.natDegree : ℝ) * (1 + tv b ν K) * ν + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have htv : (P.natDegree : ℝ) * (1 + tv b ν K) * ν ≤ 3 * (P.natDegree : ℝ) * ν := by
      have : (1 + tv b ν K) ≤ 3 := by linarith
      have h0 : (0 : ℝ) ≤ P.natDegree * ν := by positivity
      nlinarith
    have hA : (0 : ℝ) ≤ ((2 * Aex ν : ℕ) : ℝ) := by positivity
    unfold topP at hcn
    push_cast at hcn hA hceil
    have hCPe : (((pp.at b ν K).CP : ℕ) : ℝ) = CP := rfl
    rw [hCPe] at hcn
    have key : ((bands ν K).H : ℝ) * (Δ0 * ν) ≤ 4 * ((3 * (P.natDegree : ℝ) + 2) * ν) := by
      nlinarith
    have hle : ((bands ν K).H : ℝ) ≤ 4 * (3 * (P.natDegree : ℝ) + 2) / Δ0 := by
      rw [le_div_iff₀ hΔ0pos]
      have hν0 : (0 : ℝ) < ν := by linarith
      nlinarith
    exact Nat.cast_le.1 (hle.trans (Nat.le_ceil _))
  set d : ℕ := P.natDegree with hdd
  obtain ⟨n1, hn1⟩ := claim_cauchy_step_large b hb c4 (4 * ((d * d ^ (Hmax + 1) : ℕ) : ℝ)) hc4
  obtain ⟨n2, hn2⟩ := claim_cauchy_step_large b hb Δ0 4 hΔ0pos
  obtain ⟨n3, hn3⟩ := claim_cauchy_step_large b hb (Δ0 / 20) 2 (by positivity)
  refine ⟨max (max ν1 ν6) (max (CP + 1) (max n1 (max n2 n3))), fun ν hν K hK => ?_⟩
  have hν1 : ν1 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hν
  have hν6 : ν6 ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hν
  have hνCP : CP + 1 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν
  have hνn1 : n1 ≤ ν := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_max_right _ _)) hν
  have hνn2 : n2 ≤ ν := le_trans (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_max_right _ _)) (le_max_right _ _)) hν
  have hνn3 : n3 ≤ ν := le_trans (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
    (le_max_right _ _)) (le_max_right _ _)) hν
  have hHν : (bands ν K).H ≤ Hmax := hHb ν hν1 hνCP K hK
  have hK1 : 1 ≤ K := Kok_one_le hb hu hK
  have hc40le : c40 ≤ η1 / 2 := by
    have : χ ^ (2 * Hmax + 1) ≤ 1 := pow_le_one₀ hχpos.le hχ1
    rw [hc40]; nlinarith
  intro x hx0 hx1 M hM k1 hk1 k2 hk2 hW ii
  set kk : ℕ := kOf k1 k2 ii with hkkdef
  have hkk : 1 ≤ kk := by
    have h1 : K ≤ k1 := (Finset.mem_Ico.1 hk1).1
    have h2 : K ≤ k2 := (Finset.mem_Ico.1 hk2).1
    simp only [hkkdef, kOf]
    split_ifs <;> omega
  have hdeg : (Pk P kk).natDegree = d := by
    unfold Pk
    rw [natDegree_comp, natDegree_C_mul_X _ (by exact_mod_cast (by omega : kk ≠ 0)), mul_one]
  have E6 := h6 ν hν6 K hK x hx0 hx1 M hM k1 hk1 k2 hk2 hW ii
  obtain ⟨-, -, -, -, hall⟩ := hbands ν hν1 K hK
  refine H4.IntP.claimP_cauchy_step_nu
    ((⟨b, P, pp.at b ν K, ν, K, bands ν K⟩ : PCtx).lab kk) Δ0 hb ?_ c4 hc4 ?_ hΔ0pos hη1pos hη1Δ
    hχpos hχ1 ?_ ?_ ?_ (hn2 ν hνn2) (hn3 ν hνn3) x M E6
  · show (Pk P kk).natDegree ≠ 0
    rw [hdeg]; omega
  · intro h
    obtain ⟨-, -, htp, hpb, -⟩ := hall h.val h.isLt
    exact ⟨htp, hpb⟩
  · intro h
    show 2 * c4 ≤ χ * (χ ^ (2 * (h : ℕ)) * η1)
    have hhC : (h : ℕ) ≤ Hmax := le_trans (Nat.le_of_lt h.isLt) hHν
    have h1 : χ ^ (2 * Hmax + 1) ≤ χ ^ (2 * (h : ℕ) + 1) :=
      pow_le_pow_of_le_one hχpos.le hχ1 (by omega)
    have : χ * (χ ^ (2 * (h : ℕ)) * η1) = χ ^ (2 * (h : ℕ) + 1) * η1 := by ring
    rw [this]
    have := mul_le_mul_of_nonneg_right h1 hη1pos.le
    rw [hc40] at hc4lt
    linarith
  · linarith
  · show 4 * ((((Pk P kk).natDegree * (Pk P kk).natDegree ^ ((bands ν K).H + 1) : ℕ)) : ℝ)
      ≤ ((b : ℝ) ^ ν) ^ c4
    rw [hdeg]
    have hd0 : 1 ≤ d := by omega
    have hKmono : (d * d ^ ((bands ν K).H + 1) : ℕ) ≤ d * d ^ (Hmax + 1) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hd0 (by omega))
    have hKR : (((d * d ^ ((bands ν K).H + 1) : ℕ)) : ℝ) ≤ ((d * d ^ (Hmax + 1) : ℕ) : ℝ) := by
      exact_mod_cast hKmono
    have := hn1 ν hνn1
    linarith

end

end H4.IntPQU

#print axioms H4.IntPQU.eq6PQU_holds
#print axioms H4.IntPQU.cauchyPQU_holds
