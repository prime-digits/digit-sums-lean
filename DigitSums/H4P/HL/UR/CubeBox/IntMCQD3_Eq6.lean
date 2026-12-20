import DigitSums.H4P.HL.UR.CubeBox.IntMCQD3_Guard

/-!
# App. G, d = 2 (MCQD3): INT (6) for the label polynomials on the support of `C2.W`

At d = 2 the second-order remainder of a label polynomial `Q = P(m · + r)` is
`Q(z + w) - Q(z) - w Q'(z) = a₂ m² w² = a₂ (m w)²` (`eq6_quad`, `labPoly_facts`), i.e. the
remainder of `P` itself at the increment `m w`. With `1 ≤ m < b` (`FamOK`), `|m u| ≤ b X^{Δ/10}`,
so the proof of `H4.IntQU.eq6QUd_holds` goes through with `u² ≤ X^{Δ/5}` replaced by
`(m u)² ≤ b² X^{Δ/5} ≤ X^{2Δ/5}` (one more largeness threshold `b² ≤ X^{Δ/5}`):
* active slot `(2, 0, D)` of `P` (the support `C2.W ≠ 0`): `X^{2Δ/5} X^{-20Δ} ≤ X^{-15Δ}`;
* inactive (`D ≥ .1ν`, separation `D ≥ (.1 + c0)ν`, `32Δ < c0`): `4|a₂| X^{.1 + 2Δ/5 + c0/2}
  ≤ X^{-15Δ} b^D`.

* `eq6_fin_act2`, `eq6_fin_inact2` (the two final inequalities with `2Δ/5`);
* **`eq6LabQd_holds : Eq6LabQd b d`** (`d = 2`, PROVED, no input).
-/

open Finset Polynomial
open scoped Classical

namespace H4P.HL.UR.DC.IntMCQD2

open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.MultiCorner H4P.HL.UR.DC.IntMC
open H4 H4.Int H4.IntQ
open H4.IntU (withCP ForPU)
open H4.IntQU (RegimeQU)

lemma eq6_fin_act2 (X Δ U φ : ℝ) (hX : 1 ≤ X) (hΔ : 0 < Δ) (hU0 : 0 ≤ U)
    (hU : U ≤ X ^ (2 * Δ / 5)) (hφ0 : 0 ≤ φ) (hφ : φ < X ^ (-(10 * ((2 : ℝ) + 0) * Δ))) :
    U * φ ≤ X ^ (-(15 * Δ)) := by
  have hX0 : 0 < X := by linarith
  calc U * φ ≤ X ^ (2 * Δ / 5) * X ^ (-(10 * ((2 : ℝ) + 0) * Δ)) :=
        mul_le_mul hU hφ.le hφ0 (by positivity)
    _ = X ^ (2 * Δ / 5 + -(10 * ((2 : ℝ) + 0) * Δ)) := (Real.rpow_add hX0 _ _).symm
    _ ≤ X ^ (-(15 * Δ)) := Real.rpow_le_rpow_of_exponent_le hX (by linarith)

lemma eq6_fin_inact2 (X Δ c0 K Mr U bD : ℝ) (hX : 1 ≤ X) (hΔ : 0 < Δ) (hK0 : 0 ≤ K)
    (hK : 4 * K ≤ X ^ (c0 / 2)) (hM0 : 0 ≤ Mr) (hM : Mr ≤ 2 * X ^ (0.05 : ℝ)) (hU0 : 0 ≤ U)
    (hU : U ≤ X ^ (2 * Δ / 5)) (hbD : X ^ (0.1 + c0) ≤ bD) (hgap : 32 * Δ < c0) :
    K * Mr ^ 2 * U / bD ≤ X ^ (-(15 * Δ)) := by
  have hX0 : 0 < X := by linarith
  have hbD0 : 0 < bD := lt_of_lt_of_le (by positivity) hbD
  rw [div_le_iff₀ hbD0]
  have hM2 : Mr ^ 2 ≤ 4 * X ^ (0.1 : ℝ) := by
    have h1 : Mr ^ 2 ≤ (2 * X ^ (0.05 : ℝ)) ^ 2 := pow_le_pow_left₀ hM0 hM 2
    have h2 : (X ^ (0.05 : ℝ)) ^ 2 = X ^ (0.1 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hX0.le]; norm_num
    nlinarith
  have hA : K * Mr ^ 2 * U ≤ X ^ (c0 / 2) * X ^ (0.1 : ℝ) * X ^ (2 * Δ / 5) := by
    have e1 : K * Mr ^ 2 ≤ K * (4 * X ^ (0.1 : ℝ)) := mul_le_mul_of_nonneg_left hM2 hK0
    have e2 : K * (4 * X ^ (0.1 : ℝ)) ≤ X ^ (c0 / 2) * X ^ (0.1 : ℝ) := by
      have : 0 ≤ X ^ (0.1 : ℝ) := by positivity
      nlinarith
    calc K * Mr ^ 2 * U ≤ (X ^ (c0 / 2) * X ^ (0.1 : ℝ)) * U :=
          mul_le_mul_of_nonneg_right (e1.trans e2) hU0
      _ ≤ X ^ (c0 / 2) * X ^ (0.1 : ℝ) * X ^ (2 * Δ / 5) :=
          mul_le_mul_of_nonneg_left hU (by positivity)
  have hB : X ^ (c0 / 2) * X ^ (0.1 : ℝ) * X ^ (2 * Δ / 5) ≤ X ^ (-(15 * Δ)) * X ^ (0.1 + c0) := by
    rw [← Real.rpow_add hX0, ← Real.rpow_add hX0, ← Real.rpow_add hX0]
    exact Real.rpow_le_rpow_of_exponent_le hX (by linarith)
  calc K * Mr ^ 2 * U ≤ X ^ (-(15 * Δ)) * X ^ (0.1 + c0) := hA.trans hB
    _ ≤ X ^ (-(15 * Δ)) * bD := mul_le_mul_of_nonneg_left hbD (by positivity)

/-- INT (6) at d = 2 for every label polynomial `P(m · + r)`, `1 ≤ m < b`, on the support of the
IntQ weight `C2.W` of `P`. -/
def Eq6LabQd (b d : ℕ) : Prop :=
  RegimeQU d (fun pr => ForPU b d pr (fun P cts => ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
      ∀ mf : ℕ, 1 ≤ mf → mf < b → ∀ r : ℤ,
      ∀ x : ℤ, 0 ≤ x → x < 4 * ((cts ν).Xn : ℤ) → ∀ M ∈ C2.Mset (cts ν), C2.W (cts ν) 1 x M ≠ 0 →
      ∀ h : Fin (cts ν).H, ∀ (u : Fin (cts ν).H → ℤ) (y : ℤ),
        (∀ i, (|u i| : ℝ) ≤ ((b : ℝ) ^ ν) ^ ((cts ν).Δ / 10)) →
        (|y| : ℝ) ≤ ((b : ℝ) ^ ν) ^ ((cts ν).Δ / 10) →
        let Q : ℤ[X] := P.comp (Polynomial.C (mf : ℤ) * Polynomial.X + Polynomial.C r)
        let z : ℤ := x + ∑ i : Fin (cts ν).H, (if i = h then 0 else (cts ν).q i M * u i)
          + ((cts ν).Q : ℤ) * y
        dist1 (((Q.eval (z + (cts ν).q h M * u h) - Q.eval z
            - (cts ν).q h M * u h * (derivative Q).eval z : ℤ) : ℝ) / (b : ℝ) ^ ((cts ν).bd.p h))
          ≤ ((b : ℝ) ^ ν) ^ (-(15 * (cts ν).Δ))))

set_option maxHeartbeats 2000000 in
/-- **PROVED**: INT (6) for the d = 2 label polynomials on the support of `C2.W`. -/
theorem eq6LabQd_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : d = 2) : Eq6LabQd b d := by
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
  obtain ⟨νb, hνb⟩ := H4.Int.claim_eq6_tend b hb (Δ / 5) (by positivity) ((b : ℝ) ^ 2)
  obtain ⟨νc, hνc⟩ : ∃ νc : ℕ, ∀ ν : ℕ, νc ≤ ν → (3 : ℝ) < c0 * ν := by
    refine ⟨⌈(3 : ℝ) / c0⌉₊ + 1, fun ν hν => ?_⟩
    have h1 : (3 : ℝ) / c0 ≤ ⌈(3 : ℝ) / c0⌉₊ := Nat.le_ceil _
    have h2 : (⌈(3 : ℝ) / c0⌉₊ : ℝ) + 1 ≤ ν := by exact_mod_cast hν
    have := (div_le_iff₀ hc0).1 h1
    nlinarith
  refine ⟨ν1 + 1 + νa + νb + νc, fun ν hν => ?_⟩
  have hν1 : ν1 ≤ ν := by omega
  have hνone : 1 ≤ ν := by omega
  have hνa' : νa ≤ ν := by omega
  have hνb' : νb ≤ ν := by omega
  have hνc' : νc ≤ ν := by omega
  set ct : Ctx := ⟨b, P, pr, ν, bands ν⟩ with hct
  intro mf hmf1 hmfb r x hx0 hx4 M hM hW h u y hu hy' Q z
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
  obtain ⟨hQd, hQl⟩ := labPoly_facts P mf r hmf1
  rw [eq6_quad Q (hQd.trans hd) z, hQl, hd]
  have ew : P.leadingCoeff * (mf : ℤ) ^ 2 * (ct.q h M * u h) ^ 2 =
      P.leadingCoeff * (ct.q h M * ((mf : ℤ) * u h)) ^ 2 := by ring
  rw [ew]
  set w : ℤ := (mf : ℤ) * u h with hwdef
  have hq : ct.q h M = (b : ℤ) ^ a * M := rfl
  -- u bound
  have hw : |(w : ℝ)| ≤ (b : ℝ) * X ^ (Δ / 10) := by
    have e : (w : ℝ) = (mf : ℝ) * (u h : ℝ) := by rw [hwdef]; push_cast; ring
    rw [e, abs_mul, abs_of_nonneg (Nat.cast_nonneg mf)]
    exact mul_le_mul (by exact_mod_cast hmfb.le) (hu h) (abs_nonneg _) (by positivity)
  have hU : ((w : ℝ)) ^ 2 ≤ X ^ (2 * Δ / 5) := by
    have h3 : ((b : ℝ) * X ^ (Δ / 10)) ^ 2 = (b : ℝ) ^ 2 * X ^ (Δ / 5) := by
      rw [mul_pow, ← Real.rpow_natCast (X ^ (Δ / 10)), ← Real.rpow_mul hX0.le]
      congr 2; push_cast; ring
    have h4 : (b : ℝ) ^ 2 * X ^ (Δ / 5) ≤ X ^ (Δ / 5) * X ^ (Δ / 5) :=
      mul_le_mul_of_nonneg_right (hνb ν hνb') (by positivity)
    have h5 : X ^ (Δ / 5) * X ^ (Δ / 5) = X ^ (2 * Δ / 5) := by
      rw [← Real.rpow_add hX0]; ring_nf
    calc ((w : ℝ)) ^ 2 = |(w : ℝ)| ^ 2 := (sq_abs _).symm
      _ ≤ ((b : ℝ) * X ^ (Δ / 10)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hw 2
      _ = (b : ℝ) ^ 2 * X ^ (Δ / 5) := h3
      _ ≤ X ^ (Δ / 5) * X ^ (Δ / 5) := h4
      _ = X ^ (2 * Δ / 5) := h5
  have hU0 : 0 ≤ ((w : ℝ)) ^ 2 := sq_nonneg _
  rcases le_or_gt p (2 * a) with hpa | hpa
  · -- integer case
    have hval : (((P.leadingCoeff * (ct.q h M * w) ^ 2 : ℤ) : ℝ) / (b : ℝ) ^ p) =
        ((P.leadingCoeff * (M : ℤ) ^ 2 * w ^ 2 * (b : ℤ) ^ (2 * a - p) : ℤ) : ℝ) := by
      rw [hq]
      have hpw : (b : ℝ) ^ (2 * a) = (b : ℝ) ^ p * (b : ℝ) ^ (2 * a - p) := by
        rw [← pow_add]; congr 1; omega
      push_cast
      rw [div_eq_iff (by positivity)]
      calc (P.leadingCoeff : ℝ) * ((b : ℝ) ^ a * (M : ℝ) * (w : ℝ)) ^ 2
          = (P.leadingCoeff : ℝ) * (M : ℝ) ^ 2 * (w : ℝ) ^ 2 * (b : ℝ) ^ (2 * a) := by ring
        _ = _ := by rw [hpw]; ring
    show H4.dist1 (((P.leadingCoeff * (ct.q h M * w) ^ 2 : ℤ) : ℝ) / (b : ℝ) ^ p) ≤ _
    rw [hval, H4.Int.claim_eq6_dist1_int]
    exact hRHS
  · -- D = p - 2a > 0
    set Dn : ℕ := p - 2 * a with hDn
    have hpw : (b : ℝ) ^ p = (b : ℝ) ^ (2 * a) * (b : ℝ) ^ Dn := by
      rw [← pow_add]; congr 1; omega
    have hval : (((P.leadingCoeff * (ct.q h M * w) ^ 2 : ℤ) : ℝ) / (b : ℝ) ^ p) =
        (((w ^ 2 : ℤ)) : ℝ) * ((M : ℝ) ^ 2 * cr / (b : ℝ) ^ Dn) := by
      rw [hq, hpw]
      push_cast
      have : (b : ℝ) ^ Dn ≠ 0 := by positivity
      have : (b : ℝ) ^ (2 * a) ≠ 0 := by positivity
      field_simp
      ring
    show H4.dist1 (((P.leadingCoeff * (ct.q h M * w) ^ 2 : ℤ) : ℝ) / (b : ℝ) ^ p) ≤ _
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
      calc H4.dist1 (((w ^ 2 : ℤ) : ℝ) * ((M : ℝ) ^ 2 * cr / (b : ℝ) ^ Dn))
          ≤ |((w ^ 2 : ℤ) : ℝ)| * H4.dist1 ((M : ℝ) ^ 2 * cr / (b : ℝ) ^ Dn) :=
            H4.Int.claim_eq6_dist1_intmul _ _
        _ = ((w : ℝ)) ^ 2 * H4.dist1 ((M : ℝ) ^ 2 * cr / (b : ℝ) ^ Dn) := by
            push_cast; rw [abs_of_nonneg hU0]
        _ ≤ X ^ (-(15 * Δ)) := eq6_fin_act2 X Δ _ _ hX1 hΔ hU0 hU (H4.Int.claim_eq6_dist1_nonneg _) h2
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
      calc H4.dist1 (((w ^ 2 : ℤ) : ℝ) * ((M : ℝ) ^ 2 * cr / (b : ℝ) ^ Dn))
          ≤ |((w ^ 2 : ℤ) : ℝ) * ((M : ℝ) ^ 2 * cr / (b : ℝ) ^ Dn)| :=
            H4.Int.claim_eq6_dist1_le_abs' _
        _ = |cr| * (M : ℝ) ^ 2 * ((w : ℝ)) ^ 2 / (b : ℝ) ^ Dn := by
            push_cast
            rw [abs_mul, abs_div, abs_mul, abs_of_nonneg hU0,
              abs_of_nonneg (sq_nonneg (M : ℝ)), abs_of_pos (by positivity : (0 : ℝ) < (b : ℝ) ^ Dn)]
            ring
        _ ≤ X ^ (-(15 * Δ)) :=
            eq6_fin_inact2 X Δ c0 |cr| (M : ℝ) _ _ hX1 hΔ (abs_nonneg _) (hνa ν hνa')
              (Nat.cast_nonneg _) hMb hU0 hU hbD hgap

end H4P.HL.UR.DC.IntMCQD2

#print axioms H4P.HL.UR.DC.IntMCQD2.eq6LabQd_holds
