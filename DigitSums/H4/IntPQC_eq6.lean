import Mathlib
import DigitSums.H4.IntPairQuadSkeleton
import DigitSums.H4.IntQC_eq6
import DigitSums.H4.IntPC_eq6

/-!
# Q8010b-IntPQ: `claimPQ_eq6` (INT eq. (6) for each label of the pair, `d = 2`)

For label `k` the polynomial is `P(kx)` of degree 2 with leading coefficient `c k²`, so
`P_k(z + w) - P_k(z) - w P_k'(z) = c k² w²` exactly; `w = q_h u_h = b^{a_h} M u_h`, and the
quantity is `u_h² · M² c k² / b^D`, `D = p_h - 2a_h`.
* `D ≤ 0`: an integer.
* `0 < D < (.1 + 2t)ν`: the slot `(2, 0, D)` is active for the pair; `W ≠ 0` gives
  `‖M² c k²/b^D‖ < X^{-20Δ}` for both labels, and `u_h² ≤ X^{Δ/5}`.
* `D ≥ (.1 + 2t)ν`: separation (`SepOKPQ`, second target, `r = 2`, `j = 0`, `σ = 2e'`) gives
  `D ≥ (.1 + 2t + c0)ν`, so `|c| k² M² u² / b^D ≤ 16|c| X^{2t} X^{.1} X^{Δ/5} / X^{.1+2t+c0}`;
  `k` (the INT digit-set level) is chosen with `32Δ < c0`.
-/

open Finset Polynomial
open scoped Classical
set_option linter.unusedVariables false

namespace H4.IntPQ

open H4.Int H4.IntP
open H4.IntQ (muQ BexQ)

noncomputable section

lemma claimPQ_eq6_sep (Dn v ν c0 T : ℝ) (hν : 0 ≤ ν) (hlo : v * ν ≤ Dn) (hhi : Dn < v * ν + 3)
    (hsep : c0 ≤ |v - T|) (hc : 3 < c0 * ν) (hD : T * ν ≤ Dn) : (T + c0) * ν ≤ Dn := by
  rcases le_or_gt 0 (v - T) with h | h
  · rw [abs_of_nonneg h] at hsep
    have : (T + c0) * ν ≤ v * ν := mul_le_mul_of_nonneg_right (by linarith) hν
    linarith
  · rw [abs_of_neg h] at hsep
    have : v * ν ≤ (T - c0) * ν := mul_le_mul_of_nonneg_right (by linarith) hν
    nlinarith

lemma claimPQ_eq6_fin_inact (X Δ c0 t Kc cr Mr U bD : ℝ) (hX : 1 ≤ X) (hΔ : 0 < Δ)
    (hcr0 : 0 ≤ cr) (hcr : cr ≤ Kc * X ^ (2 * t)) (hKc0 : 0 ≤ Kc)
    (hK : 4 * Kc ≤ X ^ (c0 / 2)) (hM0 : 0 ≤ Mr) (hM : Mr ≤ 2 * X ^ (0.05 : ℝ)) (hU0 : 0 ≤ U)
    (hU : U ≤ X ^ (Δ / 5)) (hbD : X ^ (0.1 + 2 * t + c0) ≤ bD) (hgap : 32 * Δ < c0) :
    cr * Mr ^ 2 * U / bD ≤ X ^ (-(15 * Δ)) := by
  have hX0 : 0 < X := by linarith
  have hbD0 : 0 < bD := lt_of_lt_of_le (by positivity) hbD
  rw [div_le_iff₀ hbD0]
  have hM2 : Mr ^ 2 ≤ 4 * X ^ (0.1 : ℝ) := by
    have h1 : Mr ^ 2 ≤ (2 * X ^ (0.05 : ℝ)) ^ 2 := pow_le_pow_left₀ hM0 hM 2
    have h2 : (X ^ (0.05 : ℝ)) ^ 2 = X ^ (0.1 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hX0.le]; norm_num
    nlinarith
  have hT0 : 0 ≤ X ^ (2 * t) := by positivity
  have hA : cr * Mr ^ 2 * U ≤ X ^ (c0 / 2) * X ^ (2 * t) * X ^ (0.1 : ℝ) * X ^ (Δ / 5) := by
    have e1 : cr * Mr ^ 2 ≤ (Kc * X ^ (2 * t)) * (4 * X ^ (0.1 : ℝ)) :=
      mul_le_mul hcr hM2 (sq_nonneg _) (by positivity)
    have e2 : (Kc * X ^ (2 * t)) * (4 * X ^ (0.1 : ℝ)) ≤
        X ^ (c0 / 2) * X ^ (2 * t) * X ^ (0.1 : ℝ) := by
      have : 0 ≤ X ^ (0.1 : ℝ) := by positivity
      have h3 : (4 * Kc) * X ^ (2 * t) ≤ X ^ (c0 / 2) * X ^ (2 * t) :=
        mul_le_mul_of_nonneg_right hK hT0
      nlinarith
    calc cr * Mr ^ 2 * U ≤ (X ^ (c0 / 2) * X ^ (2 * t) * X ^ (0.1 : ℝ)) * U :=
          mul_le_mul_of_nonneg_right (e1.trans e2) hU0
      _ ≤ X ^ (c0 / 2) * X ^ (2 * t) * X ^ (0.1 : ℝ) * X ^ (Δ / 5) :=
          mul_le_mul_of_nonneg_left hU (by positivity)
  have hB : X ^ (c0 / 2) * X ^ (2 * t) * X ^ (0.1 : ℝ) * X ^ (Δ / 5) ≤
      X ^ (-(15 * Δ)) * X ^ (0.1 + 2 * t + c0) := by
    rw [← Real.rpow_add hX0, ← Real.rpow_add hX0, ← Real.rpow_add hX0, ← Real.rpow_add hX0]
    exact Real.rpow_le_rpow_of_exponent_le hX (by linarith)
  calc cr * Mr ^ 2 * U ≤ X ^ (-(15 * Δ)) * X ^ (0.1 + 2 * t + c0) := hA.trans hB
    _ ≤ X ^ (-(15 * Δ)) * bD := mul_le_mul_of_nonneg_left hbD (by positivity)

lemma claimPQ_eq6_lc (P : ℤ[X]) (hd : P.natDegree = 2) (k : ℕ) (hk : k ≠ 0) :
    (Pk P k).leadingCoeff = P.leadingCoeff * (k : ℤ) ^ 2 := by
  unfold Pk
  rw [leadingCoeff_comp (by rw [natDegree_C_mul_X _ (by exact_mod_cast hk)]; norm_num), hd,
    leadingCoeff_C_mul_X]

set_option maxHeartbeats 4000000 in
theorem claimPQ_eq6_holds : claimPQ_eq6 := by
  intro b hb P hd hlead γ hγ D u hu
  intro m E hE a0 c0 l' ha hc0 CP hCP
  have hE2 : HaightOK 2 m E := by rw [← hd]; exact hE
  have hm2 : 2 ≤ m := H4.IntQ.eq6_m_ge m E hE2
  have hlam : lam 2 = 1 / 2000 := by unfold lam; norm_num
  set K : ℝ := 64 * lam 2 / c0 with hK
  refine ⟨⌈K⌉₊, fun k hk hl' => ⟨1, one_pos, fun η1 hη1 _ => ⟨1, one_pos, fun χ hχ _ => ?_⟩⟩⟩
  intro ν1 bands hbands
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

end

end H4.IntPQ
