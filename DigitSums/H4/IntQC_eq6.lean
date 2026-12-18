import Mathlib
import DigitSums.H4.IntQuadSkeleton

/-!
# Q8010b-IntQ: `claimQ_eq6` (INT eq. (6) at `d = 2`)

At `d = 2`, `P(z + w) - P(z) - w P'(z) = c w²` exactly (`c` the leading coefficient), so with
`w = q_h u_h = b^{a_h} M u_h` the quantity is `u_h² · M² c / b^{D}`, `D = p_h - 2a_h`.
* `D ≤ 0`: an integer.
* `0 < D < .1ν`: the slot `(2, 0, D)` is active; `W ≠ 0` gives `‖M² c/b^D‖ < X^{-20Δ}`, and
  `u_h² ≤ X^{Δ/5}`.
* `D ≥ .1ν`: separation (`SepOKQ`, `r = 2`, `j = 0`, `σ = 2e'`) gives `D ≥ (.1 + c0)ν`, so
  `|c| M² u² / b^D ≤ 4|c| X^{Δ/5 - c0}`; `k` is chosen with `32Δ < c0`.
-/

open Finset Polynomial
open scoped Classical

namespace H4.IntQ

open H4.Int (Prm Bands lam Aex Dl lmax HaightOK CPOK BandsOK Ctx ForBands)

noncomputable section

lemma eq6_quad (P : ℤ[X]) (hd : P.natDegree = 2) (z w : ℤ) :
    P.eval (z + w) - P.eval z - w * (derivative P).eval z = P.leadingCoeff * w ^ 2 := by
  have h1 : ∀ t : ℤ, P.eval t = P.coeff 0 + P.coeff 1 * t + P.coeff 2 * t ^ 2 := by
    intro t
    rw [eval_eq_sum_range, hd]
    simp [Finset.sum_range_succ]
  have hdd : (derivative P).natDegree < 2 := by
    have := natDegree_derivative_le P
    rw [hd] at this
    omega
  have h2 : (derivative P).eval z = P.coeff 1 + 2 * P.coeff 2 * z := by
    rw [eval_eq_sum_range' hdd]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, coeff_derivative, zero_add,
      pow_zero, pow_one, mul_one]
    push_cast
    ring
  rw [h1, h1, h2, leadingCoeff, hd]
  ring

lemma eq6_hasse (P : ℤ[X]) (hd : P.natDegree = 2) (x : ℤ) :
    (hasseDeriv 2 P).eval x = P.leadingCoeff := by
  have hn : (hasseDeriv 2 P).natDegree < 1 := by rw [natDegree_hasseDeriv, hd]; norm_num
  rw [eval_eq_sum_range' hn]
  simp [hasseDeriv_coeff, leadingCoeff, hd]

lemma eq6_m_ge (m : ℕ) (E : Finset ℕ) (hE : HaightOK 2 m E) : 2 ≤ m := by
  obtain ⟨_, _, h0, _, h5⟩ := hE
  have hcard : 0 < ((H4.nfold E 2).image (· % m)).card :=
    Finset.card_pos.2 ⟨0 % m, mem_image.2 ⟨0, H4.Int.claim_eq6_nfold0 E h0 2, rfl⟩⟩
  omega

lemma eq6_sep (Dn v ν c0 : ℝ) (hν : 0 ≤ ν) (hlo : v * ν ≤ Dn) (hhi : Dn < v * ν + 3)
    (hsep : c0 ≤ |v - 0.1|) (hc : 3 < c0 * ν) (hD : 0.1 * ν ≤ Dn) : (0.1 + c0) * ν ≤ Dn := by
  rcases le_or_gt 0 (v - 0.1) with h | h
  · rw [abs_of_nonneg h] at hsep
    have : (0.1 + c0) * ν ≤ v * ν := mul_le_mul_of_nonneg_right (by linarith) hν
    linarith
  · rw [abs_of_neg h] at hsep
    have : v * ν ≤ (0.1 - c0) * ν := mul_le_mul_of_nonneg_right (by linarith) hν
    nlinarith

lemma eq6_fin_act (X Δ U φ : ℝ) (hX : 1 ≤ X) (hΔ : 0 < Δ) (hU0 : 0 ≤ U)
    (hU : U ≤ X ^ (Δ / 5)) (hφ0 : 0 ≤ φ) (hφ : φ < X ^ (-(10 * ((2 : ℝ) + 0) * Δ))) :
    U * φ ≤ X ^ (-(15 * Δ)) := by
  have hX0 : 0 < X := by linarith
  calc U * φ ≤ X ^ (Δ / 5) * X ^ (-(10 * ((2 : ℝ) + 0) * Δ)) :=
        mul_le_mul hU hφ.le hφ0 (by positivity)
    _ = X ^ (Δ / 5 + -(10 * ((2 : ℝ) + 0) * Δ)) := (Real.rpow_add hX0 _ _).symm
    _ ≤ X ^ (-(15 * Δ)) := Real.rpow_le_rpow_of_exponent_le hX (by linarith)

lemma eq6_fin_inact (X Δ c0 K Mr U bD : ℝ) (hX : 1 ≤ X) (hΔ : 0 < Δ) (hK0 : 0 ≤ K)
    (hK : 4 * K ≤ X ^ (c0 / 2)) (hM0 : 0 ≤ Mr) (hM : Mr ≤ 2 * X ^ (0.05 : ℝ)) (hU0 : 0 ≤ U)
    (hU : U ≤ X ^ (Δ / 5)) (hbD : X ^ (0.1 + c0) ≤ bD) (hgap : 32 * Δ < c0) :
    K * Mr ^ 2 * U / bD ≤ X ^ (-(15 * Δ)) := by
  have hX0 : 0 < X := by linarith
  have hbD0 : 0 < bD := lt_of_lt_of_le (by positivity) hbD
  rw [div_le_iff₀ hbD0]
  have hM2 : Mr ^ 2 ≤ 4 * X ^ (0.1 : ℝ) := by
    have h1 : Mr ^ 2 ≤ (2 * X ^ (0.05 : ℝ)) ^ 2 := pow_le_pow_left₀ hM0 hM 2
    have h2 : (X ^ (0.05 : ℝ)) ^ 2 = X ^ (0.1 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hX0.le]; norm_num
    nlinarith
  have hA : K * Mr ^ 2 * U ≤ X ^ (c0 / 2) * X ^ (0.1 : ℝ) * X ^ (Δ / 5) := by
    have e1 : K * Mr ^ 2 ≤ K * (4 * X ^ (0.1 : ℝ)) := mul_le_mul_of_nonneg_left hM2 hK0
    have e2 : K * (4 * X ^ (0.1 : ℝ)) ≤ X ^ (c0 / 2) * X ^ (0.1 : ℝ) := by
      have : 0 ≤ X ^ (0.1 : ℝ) := by positivity
      nlinarith
    calc K * Mr ^ 2 * U ≤ (X ^ (c0 / 2) * X ^ (0.1 : ℝ)) * U :=
          mul_le_mul_of_nonneg_right (e1.trans e2) hU0
      _ ≤ X ^ (c0 / 2) * X ^ (0.1 : ℝ) * X ^ (Δ / 5) :=
          mul_le_mul_of_nonneg_left hU (by positivity)
  have hB : X ^ (c0 / 2) * X ^ (0.1 : ℝ) * X ^ (Δ / 5) ≤ X ^ (-(15 * Δ)) * X ^ (0.1 + c0) := by
    rw [← Real.rpow_add hX0, ← Real.rpow_add hX0, ← Real.rpow_add hX0]
    exact Real.rpow_le_rpow_of_exponent_le hX (by linarith)
  calc K * Mr ^ 2 * U ≤ X ^ (-(15 * Δ)) * X ^ (0.1 + c0) := hA.trans hB
    _ ≤ X ^ (-(15 * Δ)) * bD := mul_le_mul_of_nonneg_left hbD (by positivity)

set_option maxHeartbeats 4000000 in
theorem claimQ_eq6_holds : claimQ_eq6 := by
  intro b hb P hd hlead
  intro m E hE a0 c0 l' ha1 ha2 hc0 hs CP hCP
  rw [hd] at hE ha1 ha2 hs
  have hm2 : 2 ≤ m := eq6_m_ge m E hE
  have hlam : lam 2 = 1 / 2000 := by unfold lam; norm_num
  set K : ℝ := 64 * lam 2 / c0 with hK
  refine ⟨⌈K⌉₊, fun k hk hl' => ⟨1, one_pos, fun η1 hη1 _ => ⟨1, one_pos, fun χ hχ _ => ?_⟩⟩⟩
  intro ν1 bands hbands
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
  refine ⟨max (max ν1 1) (max νa νc), fun ν hν x hx0 hx4 M hM hW h u y hu hy' => ?_⟩
  have hν1 : ν1 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hν
  have hνone : 1 ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hν
  have hνa' : νa ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν
  have hνc' : νc ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hν
  intro z
  set ct : Ctx := ⟨b, P, pr, ν, bands ν⟩ with hct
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

end

end H4.IntQ
