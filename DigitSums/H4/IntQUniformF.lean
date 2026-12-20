import DigitSums.H4.IntQUniformE

/-!
# G2 for degree 2: the §7 base estimate `Eq9BaseQUd` (PROVED)

Ports of `eq9_basic3`, `eq9_transfer` (stability and mass savings before `P`), the leaf
`eq9_count` (`eq9_countU`: its saving `min(θ_Y/4, τ/2)`, `τ` from `poly_arc_count 1` and the
degree `2`, chosen before `P`) and `eq9_base`.
-/

open Finset Polynomial
open scoped Classical

namespace H4.IntQU

open H4.Int
open H4.IntQ
open H4.IntU (withCP ForPU)

noncomputable section

theorem eq9_basic3QUd (d : ℕ) (hd : d = 2) :
    RegimeQU d (fun pr => 0 < pr.η1 ∧ pr.η1 ≤ Dl d pr / 10 ∧ 0 < pr.χ ∧ pr.χ ≤ 1) := by
  subst hd
  intro m E hE a0 c0 l' ha1 ha2 hc0 hs
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast hE.1
  refine ⟨0, fun k _ _ => ⟨Dl 2 ⟨m, E, a0, k, 0, 0, 0⟩ / 10, ?_, fun η1 h1 h2 =>
    ⟨1, one_pos, fun χ h3 h4 => ⟨h1, h2.le, h3, h4.le⟩⟩⟩⟩
  unfold Dl lam
  have : (0 : ℝ) < (m : ℝ) ^ k := by positivity
  positivity

set_option maxHeartbeats 2000000 in
theorem eq9_transferQUd (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : d = 2) :
    RegimeQU d (fun pr => ∃ c : ℝ, 0 < c ∧ ForPU b d pr (fun _ cts => ∃ C : ℝ, 0 ≤ C ∧
      ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ F : ℤ → Prop,
        ∑ x ∈ Finset.Ico (cts ν).Xn (2 * (cts ν).Xn), ∑ M ∈ (C2.Mset (cts ν)), ∑ u ∈ (cts ν).ubox,
          (if F ((x : ℤ) + ∑ h : Fin (cts ν).H, (cts ν).q h M * (u h : ℤ)) then 0
            else C2.jw (cts ν) x M * ∏ h : Fin (cts ν).H, (((cts ν).R h : ℝ))⁻¹)
        ≤ (((Finset.range (4 * (cts ν).Xn)).filter (fun x : ℕ => ¬ F x)).card : ℝ) /
            ((4 * (cts ν).Xn : ℕ) : ℝ) + C * (cts ν).Xr ^ (-c))) := by
  refine regimeQU_mono (regimeQU_and (eq9_basic3QUd d hd)
    (regimeQU_and (stabilityQUd_holds b hb d hd) (massQUd_holds b hb d hd))) ?_
  rintro pr ⟨⟨hη, hηΔ, hχ, hχ1⟩, ⟨c2, hc2, hst⟩, ⟨cm, hcm, hms⟩⟩
  refine ⟨min c2 cm, lt_min hc2 hcm, fun P hPd hlead CP hCP ν1 bands hbands => ?_⟩
  obtain ⟨Cst2, hC2, ν2, H2⟩ := hst P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨Cm, hCm, νm, Hm⟩ := hms P hPd hlead CP hCP ν1 bands hbands
  subst hPd
  have hηΔ' : (withCP pr CP).η1 ≤ Dl P.natDegree (withCP pr CP) / 10 := hηΔ
  refine ⟨Cst2 + Cm, by positivity, max ν2 νm, fun ν hν F => ?_⟩
  set ct : Ctx := ⟨b, P, withCP pr CP, ν, bands ν⟩ with hct
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
  have hX1 : 1 ≤ ct.Xr := one_le_pow₀ hb1
  have hX0 : 0 ≤ ct.Xr := by linarith
  have hZ0 : 0 ≤ C2.Z ct 1 := C2.Z_nonneg ct 1
  set D : ℝ := 4 * (ct.Xn : ℝ) * (C2.Mset ct).card with hD
  have hD0 : 0 ≤ D := by positivity
  have hjw : ∀ (x : ℤ) M, C2.jw ct x M = C2.Wext ct 1 x M / C2.Z ct 1 / D := fun x M => rfl
  have hW0 : ∀ (x : ℤ) M, 0 ≤ C2.Wext ct 1 x M := by
    intro x M
    unfold C2.Wext
    split_ifs
    · unfold C2.W
      refine Finset.prod_nonneg fun τ _ => ?_
      unfold ptent
      have : 0 ≤ 1 * ct.sig τ := by unfold Ctx.sig Ctx.Xr; positivity
      exact mul_nonneg (inv_nonneg.2 this) (le_max_left _ _)
    · exact le_rfl
  have hWs : ∀ (x : ℤ) M, C2.Wext ct 1 x M ≠ 0 → 0 ≤ x ∧ x < 4 * (ct.Xn : ℤ) := by
    intro x M h
    unfold C2.Wext at h
    split_ifs at h with h1
    · exact h1
    · exact absurd rfl h
  -- the error bounds
  have hstab := H2 ν (le_trans (le_max_left _ _) hν)
  have hmass := (Hm ν (le_trans (le_max_right _ _) hν)).2
  set K : ℝ := (((Finset.range (4 * ct.Xn)).filter (fun x : ℕ => ¬ F x)).card : ℝ) /
      ((4 * ct.Xn : ℕ) : ℝ) + (Cst2 + Cm) * ct.Xr ^ (-min c2 cm) with hK
  have hpow : ∀ c, min c2 cm ≤ c → ct.Xr ^ (-c) ≤ ct.Xr ^ (-min c2 cm) := fun c hc =>
    Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  -- per u
  have hper : ∀ u ∈ ct.ubox, ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ (C2.Mset ct),
      (if F ((x : ℤ) + ∑ h : Fin ct.H, ct.q h M * (u h : ℤ)) then 0 else C2.jw ct x M) ≤ K := by
    intro u hu
    set S : ℕ → ℤ := fun M => ∑ h : Fin ct.H, ct.q h M * (u h : ℤ) with hS
    -- stability with the shift u
    have hu' : ∀ (h : Fin ct.H) (M : ℕ), (|((u h : ℕ) : ℤ)| : ℝ) ≤ ((b : ℝ) ^ ν) ^ (ct.Δ / 10) := by
      intro h M
      have hR : u h < ct.R h := by
        have := Fintype.mem_piFinset.1 hu h
        simpa using this
      have e1 : ((u h : ℕ) : ℝ) ≤ ct.Xr ^ ct.η h := by
        have : ((u h : ℕ) : ℝ) < (ct.R h : ℝ) := by exact_mod_cast hR
        have h2 : (ct.R h : ℝ) ≤ ct.Xr ^ ct.η h := by
          unfold Ctx.R; exact Nat.floor_le (Real.rpow_nonneg hX0 _)
        linarith
      have hηh : ct.η h ≤ ct.Δ / 10 := by
        unfold Ctx.η
        have : ct.pr.χ ^ (2 * (h : ℕ)) ≤ 1 := pow_le_one₀ hχ.le hχ1
        have : ct.pr.χ ^ (2 * (h : ℕ)) * ct.pr.η1 ≤ ct.pr.η1 := by
          have hη' : 0 ≤ ct.pr.η1 := hη.le
          nlinarith
        exact this.trans hηΔ'
      have e2 : ct.Xr ^ ct.η h ≤ ct.Xr ^ (ct.Δ / 10) :=
        Real.rpow_le_rpow_of_exponent_le hX1 hηh
      push_cast
      rw [abs_of_nonneg (Nat.cast_nonneg _)]
      exact e1.trans e2
    have hst' := hstab (fun h _ => ((u h : ℕ) : ℤ)) (fun _ => 0) hu' (fun _ => by
      simp only [abs_zero, Int.cast_zero]; positivity)
    simp only [mul_zero, add_zero] at hst'
    -- pointwise split
    have hsplit : ∀ (x : ℕ) M, (if F ((x : ℤ) + S M) then 0 else C2.jw ct x M) ≤
        (if F ((x : ℤ) + S M) then 0 else C2.Wext ct 1 ((x : ℤ) + S M) M / C2.Z ct 1 / D) +
        |C2.Wext ct 1 ((x : ℤ) + S M) M - C2.Wext ct 1 x M| / C2.Z ct 1 / D := by
      intro x M
      have hE : 0 ≤ |C2.Wext ct 1 ((x : ℤ) + S M) M - C2.Wext ct 1 x M| / C2.Z ct 1 / D := by positivity
      split_ifs
      · linarith
      · rw [hjw, ← add_div, ← add_div]
        refine div_le_div_of_nonneg_right (div_le_div_of_nonneg_right ?_ hZ0) hD0
        have := le_abs_self (C2.Wext ct 1 x M - C2.Wext ct 1 ((x : ℤ) + S M) M)
        rw [abs_sub_comm] at this
        linarith
    -- main part
    have hmain : ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ (C2.Mset ct),
        (if F ((x : ℤ) + S M) then 0 else C2.Wext ct 1 ((x : ℤ) + S M) M / C2.Z ct 1 / D)
        ≤ (((Finset.range (4 * ct.Xn)).filter (fun x : ℕ => ¬ F x)).card : ℝ) /
            ((4 * ct.Xn : ℕ) : ℝ) + Cm * ct.Xr ^ (-cm) := by
      rw [Finset.sum_comm]
      have h1 : ∀ M ∈ (C2.Mset ct), ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn),
          (if F ((x : ℤ) + S M) then 0 else C2.Wext ct 1 ((x : ℤ) + S M) M / C2.Z ct 1 / D)
          ≤ ∑ x ∈ Finset.range (4 * ct.Xn), (if F (x : ℤ) then 0 else C2.jw ct x M) := by
        intro M _
        refine eq9_shift _ (S M) (4 * ct.Xn)
          (fun z => if F z then 0 else C2.Wext ct 1 z M / C2.Z ct 1 / D) (fun z => ?_) (fun z hz => ?_)
        · split_ifs
          · exact le_rfl
          · exact div_nonneg (div_nonneg (hW0 _ _) hZ0) hD0
        · split_ifs at hz with hF
          · exact absurd rfl hz
          · have : C2.Wext ct 1 z M ≠ 0 := by
              intro h0; apply hz; rw [h0]; simp
            have := hWs z M this
            exact ⟨this.1, by exact_mod_cast this.2⟩
      refine (Finset.sum_le_sum h1).trans ?_
      rw [Finset.sum_comm]
      have h2 : ∀ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ (C2.Mset ct),
          (if F (x : ℤ) then 0 else C2.jw ct x M)
          ≤ (if F (x : ℤ) then 0 else ((4 * ct.Xn : ℕ) : ℝ)⁻¹) +
            |∑ M ∈ (C2.Mset ct), C2.jw ct x M - ((4 * ct.Xn : ℕ) : ℝ)⁻¹| := by
        intro x _
        split_ifs
        · simp
        · have := le_abs_self (∑ M ∈ (C2.Mset ct), C2.jw ct x M - ((4 * ct.Xn : ℕ) : ℝ)⁻¹)
          linarith
      refine (Finset.sum_le_sum h2).trans ?_
      rw [Finset.sum_add_distrib]
      refine add_le_add (le_of_eq ?_) hmass
      rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul,
        div_eq_mul_inv]
    -- error part
    have herr : ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ (C2.Mset ct),
        |C2.Wext ct 1 ((x : ℤ) + S M) M - C2.Wext ct 1 x M| / C2.Z ct 1 / D ≤ Cst2 * ct.Xr ^ (-c2) := by
      refine le_trans ?_ hst'
      have hinj : Set.InjOn (fun x : ℕ => (x : ℤ)) ((Finset.Ico ct.Xn (2 * ct.Xn) : Finset ℕ) : Set ℕ) := by
        intro x _ y _ h; simpa using h
      rw [← Finset.sum_image (f := fun z : ℤ => ∑ M ∈ (C2.Mset ct),
        |C2.Wext ct 1 (z + S M) M - C2.Wext ct 1 z M| / C2.Z ct 1 / D) hinj]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun z _ _ =>
        Finset.sum_nonneg fun M _ => by positivity)
      intro z hz
      simp only [Finset.mem_image, Finset.mem_Ico] at hz
      obtain ⟨x, ⟨h1, h2⟩, rfl⟩ := hz
      rw [Finset.mem_Ico]
      change -(ct.Xn : ℤ) ≤ (x : ℤ) ∧ (x : ℤ) < 5 * (ct.Xn : ℤ)
      constructor <;> omega
    calc ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ (C2.Mset ct),
          (if F ((x : ℤ) + S M) then 0 else C2.jw ct x M)
        ≤ ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ (C2.Mset ct),
          ((if F ((x : ℤ) + S M) then 0 else C2.Wext ct 1 ((x : ℤ) + S M) M / C2.Z ct 1 / D) +
            |C2.Wext ct 1 ((x : ℤ) + S M) M - C2.Wext ct 1 x M| / C2.Z ct 1 / D) :=
          Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun M _ => hsplit x M
      _ = _ + _ := by simp only [Finset.sum_add_distrib]
      _ ≤ _ := add_le_add hmain herr
      _ ≤ K := by
          rw [hK]
          have a1 := mul_le_mul_of_nonneg_left (hpow cm (min_le_right _ _)) hCm
          have a2 := mul_le_mul_of_nonneg_left (hpow c2 (min_le_left _ _)) hC2
          nlinarith
  -- average over u
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  have hsumu : ∑ u ∈ ct.ubox, ∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹ ≤ 1 := by
    unfold Ctx.ubox
    rw [← Finset.prod_univ_sum (ι := Fin ct.H) (fun h => Finset.range (ct.R h))
      (fun h (_ : ℕ) => ((ct.R h : ℝ))⁻¹)]
    refine Finset.prod_le_one₀ (fun h _ => ?_) fun h _ => ?_
    · exact Finset.sum_nonneg fun _ _ => inv_nonneg.2 (Nat.cast_nonneg _)
    · simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      by_cases h0 : (ct.R h : ℝ) = 0
      · simp [h0]
      · rw [mul_inv_cancel₀ h0]
  have hP0 : 0 ≤ ∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹ :=
    Finset.prod_nonneg fun _ _ => inv_nonneg.2 (Nat.cast_nonneg _)
  calc ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ (C2.Mset ct), ∑ u ∈ ct.ubox,
        (if F ((x : ℤ) + ∑ h : Fin ct.H, ct.q h M * (u h : ℤ)) then 0
          else C2.jw ct x M * ∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹)
      = ∑ u ∈ ct.ubox, (∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹) *
          ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ (C2.Mset ct),
            (if F ((x : ℤ) + ∑ h : Fin ct.H, ct.q h M * (u h : ℤ)) then 0 else C2.jw ct x M) := by
        refine Eq.trans (Finset.sum_congr rfl fun x _ => Finset.sum_comm) ?_
        refine Eq.trans Finset.sum_comm ?_
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun M _ => ?_
        split_ifs <;> ring
    _ ≤ ∑ u ∈ ct.ubox, (∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹) * K :=
        Finset.sum_le_sum fun u hu => mul_le_mul_of_nonneg_left (hper u hu) hP0
    _ = (∑ u ∈ ct.ubox, ∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹) * K := by rw [Finset.sum_mul]
    _ ≤ 1 * K := mul_le_mul_of_nonneg_right hsumu hK0
    _ = K := one_mul K

set_option maxHeartbeats 2000000 in
theorem eq9_countU (b : ℕ) (hb : 2 ≤ b) (θY : ℝ) (hθY : 0 < θY) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ P : ℤ[X], P.natDegree = 2 → ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ Y : ℝ,
      ((b : ℝ) ^ ν) ^ θY ≤ Y → ∀ (k : ℤ) (w : ℕ), k ≠ 0 →
        (b : ℝ) ^ w ≤ ((b : ℝ) ^ ν) ^ (0.9 : ℝ) → (|k| : ℝ) * Y ^ (0.008 : ℝ) ≤ (b : ℝ) ^ w →
        (((Finset.range (4 * b ^ ν)).filter (fun x : ℕ => ¬ (Y ^ (-(1 / 4 : ℝ)) ≤
          dist1 (k * (((derivative P).eval (x : ℤ) : ℤ) : ℝ) / (b : ℝ) ^ w)))).card : ℝ) /
          ((4 * b ^ ν : ℕ) : ℝ) ≤ C * ((b : ℝ) ^ ν) ^ (-θ) := by
  obtain ⟨C0, K0, hC0, hK0, hPAC⟩ := H4.poly_arc_count 1 (by norm_num)
  set τ0 : ℝ := min (θY / (1000 * (K0 + ((2 : ℕ) : ℝ)))) (1 / (100 * (K0 + ((2 : ℕ) : ℝ)))) with hτ0def
  have hτ0 : 0 < τ0 := lt_min (by positivity) (by positivity)
  refine ⟨min (θY / 4) (τ0 / 2), lt_min (by positivity) (by positivity), fun P hd => ?_⟩
  set h : ℕ := 1 with hh
  have hh2 : h = 1 := rfl
  have hhd : h + 1 = P.natDegree := by omega
  set A1 : ℤ := (derivative P).coeff h with hA1
  have hP0 : P ≠ 0 := by rintro rfl; simp at hd
  have hA1ne : A1 ≠ 0 := by
    rw [hA1, Polynomial.coeff_derivative, hhd]
    refine mul_ne_zero ?_ (by positivity)
    rw [Polynomial.coeff_natDegree]
    exact Polynomial.leadingCoeff_ne_zero.2 hP0
  set a1 : ℝ := |(A1 : ℝ)| with ha1def
  have ha1 : 1 ≤ a1 := by
    rw [ha1def, ← Int.cast_abs]; exact_mod_cast Int.one_le_abs hA1ne
  have hdR : (2 : ℝ) ≤ P.natDegree := by rw [hd]; norm_num
  have hhR : (h : ℝ) ≤ P.natDegree := by exact_mod_cast (by omega : h ≤ P.natDegree)
  have hh0R : (0 : ℝ) ≤ h := Nat.cast_nonneg _
  set τ : ℝ := min (θY / (1000 * (K0 + P.natDegree))) (1 / (100 * (K0 + P.natDegree))) with hτdef
  have hKd : 0 < K0 + P.natDegree := by positivity
  have hτ : 0 < τ := lt_min (by positivity) (by positivity)
  have hτ1 : τ * (K0 + 1) ≤ θY / 1000 := by
    have h1 : τ ≤ θY / (1000 * (K0 + P.natDegree)) := min_le_left _ _
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  have hτ2 : τ * (K0 + h) ≤ 1 / 100 := by
    have h1 : τ ≤ 1 / (100 * (K0 + P.natDegree)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  have hτK : τ * K0 ≤ 1 / 4 := by nlinarith
  have hττ0 : τ = τ0 := by rw [hτdef, hτ0def, hd]
  rw [← hττ0]
  refine ⟨16, by norm_num, ?_⟩
  obtain ⟨n1, H1⟩ := eq9_tend b hb τ hτ 2
  obtain ⟨n2, H2⟩ := eq9_tend b hb (1 / 100) (by norm_num) C0
  obtain ⟨n3, H3⟩ := eq9_tend b hb (0.007 * θY) (by positivity) (C0 * a1 + 1)
  refine ⟨max n1 (max n2 n3), fun ν hν Y hY k w hk hbw hkw => ?_⟩
  set X : ℝ := (b : ℝ) ^ ν with hXdef
  have hX00 : 0 ≤ X := by positivity
  have hXT : 2 ≤ X ^ τ := H1 ν (le_trans (le_max_left _ _) hν)
  have hX1 : 1 < X := by
    by_contra hc
    push_neg at hc
    have := Real.rpow_le_one hX00 hc hτ.le
    linarith
  have hX0 : 0 < X := by linarith
  have hC0X : C0 ≤ X ^ (1 / 100 : ℝ) := H2 ν (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν)
  have hC0a : C0 * a1 + 1 ≤ X ^ (0.007 * θY) :=
    H3 ν (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hν)
  set T : ℝ := X ^ τ with hT
  set Hn : ℕ := ⌊X ^ τ⌋₊ with hHn
  have hH1 : 1 ≤ Hn := Nat.le_floor (by push_cast; linarith)
  have hHle : (Hn : ℝ) ≤ X ^ τ := Nat.floor_le (by positivity)
  have hHlt : X ^ τ < Hn + 1 := Nat.lt_floor_add_one _
  set N : ℕ := 4 * b ^ ν with hNdef
  have hN : (N : ℝ) = 4 * X := by rw [hNdef]; push_cast; rfl
  have hTK : T ^ K0 = X ^ (τ * K0) := by rw [hT, ← Real.rpow_mul hX0.le]
  have hrp : ∀ e1 e2 : ℝ, e1 ≤ e2 → X ^ e1 ≤ X ^ e2 := fun e1 e2 he =>
    Real.rpow_le_rpow_of_exponent_le hX1.le he
  -- C0 T^K0 ≤ N
  have hcond1 : C0 * T ^ K0 ≤ N := by
    rw [hTK, hN]
    have a := hrp _ _ hτK
    calc C0 * X ^ (τ * K0) ≤ X ^ (1 / 100 : ℝ) * X ^ (1 / 4 : ℝ) :=
          mul_le_mul hC0X a (by positivity) (by positivity)
      _ = X ^ (26 / 100 : ℝ) := by rw [← Real.rpow_add hX0]; norm_num
      _ ≤ X ^ (1 : ℝ) := hrp _ _ (by norm_num)
      _ ≤ 4 * X := by rw [Real.rpow_one]; linarith
  -- coefficients
  set c : ℕ → ℝ := fun i => k * (((derivative P).coeff i : ℤ) : ℝ) / (b : ℝ) ^ w with hc
  have hpoly : ∀ x : ℕ, (k : ℝ) * (((derivative P).eval (x : ℤ) : ℤ) : ℝ) / (b : ℝ) ^ w =
      ∑ i ∈ Finset.range (h + 1), c i * (x : ℝ) ^ i - 0 := by
    intro x
    rw [Polynomial.eval_eq_sum_range' (n := h + 1) (by
      rw [hhd]; exact Polynomial.natDegree_derivative_lt (by omega))]
    push_cast
    rw [sub_zero, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hc]
    ring
  -- Diophantine condition
  have hdio : ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ C0 * T ^ K0 * Hn →
      C0 * T ^ K0 * Hn ^ h / (N : ℝ) ^ h < dist1 (q * c h) := by
    intro q hq1 hq
    have hq' : (q : ℝ) ≤ C0 * X ^ (τ * (K0 + 1)) := by
      calc (q : ℝ) ≤ C0 * T ^ K0 * Hn := hq
        _ ≤ C0 * X ^ (τ * K0) * X ^ τ := by rw [hTK]; gcongr
        _ = C0 * X ^ (τ * (K0 + 1)) := by
            rw [mul_assoc, ← Real.rpow_add hX0]; ring_nf
    have hXs : X ^ (τ * (K0 + 1)) ≤ X ^ (0.001 * θY) := hrp _ _ (by linarith)
    have hYp : X ^ (0.008 * θY) ≤ Y ^ (0.008 : ℝ) := by
      calc X ^ (0.008 * θY) = (X ^ θY) ^ (0.008 : ℝ) := by
            rw [← Real.rpow_mul hX0.le]; ring_nf
        _ ≤ Y ^ (0.008 : ℝ) := Real.rpow_le_rpow (by positivity) hY (by norm_num)
    have hqa : (q : ℝ) * a1 < Y ^ (0.008 : ℝ) := by
      have hpos : 0 < X ^ (0.001 * θY) := by positivity
      have e1 : X ^ (0.007 * θY) * X ^ (0.001 * θY) = X ^ (0.008 * θY) := by
        rw [← Real.rpow_add hX0]; ring_nf
      calc (q : ℝ) * a1 ≤ C0 * X ^ (τ * (K0 + 1)) * a1 := by gcongr
        _ ≤ C0 * X ^ (0.001 * θY) * a1 := by gcongr
        _ = (C0 * a1) * X ^ (0.001 * θY) := by ring
        _ < X ^ (0.007 * θY) * X ^ (0.001 * θY) := by
            apply mul_lt_mul_of_pos_right _ hpos; linarith
        _ = X ^ (0.008 * θY) := e1
        _ ≤ _ := hYp
    set m : ℤ := q * k * A1 with hm
    have hm0 : m ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by exact_mod_cast (by omega : q ≠ 0)) hk) hA1ne
    set Bn : ℤ := (b : ℤ) ^ w with hBn
    have hBpos : 0 < Bn := by rw [hBn]; positivity
    have hBnR : ((Bn : ℤ) : ℝ) = (b : ℝ) ^ w := by rw [hBn]; push_cast; rfl
    have hmB : |m| < Bn := by
      have hk1 : (0 : ℝ) < |(k : ℝ)| := by
        rw [← Int.cast_abs]; exact_mod_cast abs_pos.2 hk
      have hmR : |(m : ℝ)| = ((q : ℝ) * a1) * |(k : ℝ)| := by
        rw [hm, ha1def]; push_cast
        rw [abs_mul, abs_mul, Nat.abs_cast]; ring
      have : |(m : ℝ)| < (Bn : ℝ) := by
        rw [hmR, hBnR]
        calc (q : ℝ) * a1 * |(k : ℝ)| < Y ^ (0.008 : ℝ) * |(k : ℝ)| :=
              mul_lt_mul_of_pos_right hqa hk1
          _ = |(k : ℝ)| * Y ^ (0.008 : ℝ) := by ring
          _ ≤ (b : ℝ) ^ w := hkw
      rw [← Int.cast_abs] at this
      exact_mod_cast this
    have hd1 := eq9_dist1_int m Bn hBpos hm0 hmB
    have heq : (q : ℝ) * c h = (m : ℝ) / (Bn : ℝ) := by
      rw [hBnR, hm, hc]; push_cast; ring
    rw [heq]
    refine lt_of_lt_of_le ?_ hd1
    -- size of the left side
    have hHh : (Hn : ℝ) ^ h ≤ X ^ (τ * h) := by
      calc (Hn : ℝ) ^ h ≤ (X ^ τ) ^ h := pow_le_pow_left₀ (Nat.cast_nonneg _) hHle h
        _ = X ^ (τ * h) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hX0.le]
    have hNh : X ^ (1 : ℝ) ≤ (N : ℝ) ^ h := by
      rw [hN, hh2, pow_one, Real.rpow_one]; linarith
    have hX2 : 0 < X ^ (1 : ℝ) := by positivity
    have hlhs : C0 * T ^ K0 * Hn ^ h / (N : ℝ) ^ h ≤ X ^ (-(19 / 20 : ℝ)) := by
      rw [div_le_iff₀ (lt_of_lt_of_le hX2 hNh), hTK]
      calc C0 * X ^ (τ * K0) * (Hn : ℝ) ^ h ≤ X ^ (1 / 100 : ℝ) * X ^ (τ * K0) * X ^ (τ * h) := by
            gcongr
        _ = X ^ (1 / 100 + τ * K0 + τ * h) := by rw [Real.rpow_add hX0, Real.rpow_add hX0]
        _ ≤ X ^ (1 / 20 : ℝ) := hrp _ _ (by nlinarith)
        _ = X ^ (-(19 / 20 : ℝ)) * X ^ (1 : ℝ) := by rw [← Real.rpow_add hX0]; norm_num
        _ ≤ X ^ (-(19 / 20 : ℝ)) * (N : ℝ) ^ h := by gcongr
    have hlt : X ^ (-(19 / 20 : ℝ)) < X ^ (-(0.9 : ℝ)) :=
      Real.rpow_lt_rpow_of_exponent_lt hX1 (by norm_num)
    have hgeB : X ^ (-(0.9 : ℝ)) ≤ 1 / (Bn : ℝ) := by
      rw [hBnR, Real.rpow_neg hX0.le, one_div]
      exact inv_anti₀ (by positivity) hbw
    linarith
  have hcount := hPAC N Hn T (Y ^ (-(1 / 4 : ℝ))) 0 c hXT hcond1 hH1
    (Real.rpow_nonneg (le_trans (Real.rpow_nonneg hX00 _) hY) _) hdio
  have hsub : ((Finset.range N).filter (fun x : ℕ => ¬ (Y ^ (-(1 / 4 : ℝ)) ≤
      dist1 (k * (((derivative P).eval (x : ℤ) : ℤ) : ℝ) / (b : ℝ) ^ w)))).card ≤
      ((Finset.range N).filter (fun t : ℕ =>
        dist1 (∑ i ∈ Finset.range (h + 1), c i * (t : ℝ) ^ i - 0) ≤ Y ^ (-(1 / 4 : ℝ)))).card := by
    refine Finset.card_le_card fun x hx => ?_
    simp only [Finset.mem_filter] at hx ⊢
    refine ⟨hx.1, ?_⟩
    rw [← hpoly x]
    push_neg at hx
    exact hx.2.le
  have hsubR := (Nat.cast_le (α := ℝ)).2 hsub
  -- final numerics
  have hNpos : (0 : ℝ) < N := by rw [hN]; linarith
  set θ := min (θY / 4) (τ / 2) with hθ
  have hY0 : 0 < X ^ θY := by positivity
  have hη : Y ^ (-(1 / 4 : ℝ)) ≤ X ^ (-θ) := by
    calc Y ^ (-(1 / 4 : ℝ)) ≤ (X ^ θY) ^ (-(1 / 4 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos hY0 hY (by norm_num)
      _ = X ^ (-(θY / 4)) := by rw [← Real.rpow_mul hX0.le]; ring_nf
      _ ≤ X ^ (-θ) := hrp _ _ (by have := min_le_left (θY / 4) (τ / 2); linarith)
  have hHinv : 8 / ((Hn : ℝ) + 1) ≤ 8 * X ^ (-θ) := by
    have e1 : 8 / ((Hn : ℝ) + 1) ≤ 8 / X ^ τ :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) hHlt.le
    have e2 : 8 / X ^ τ = 8 * X ^ (-τ) := by rw [Real.rpow_neg hX0.le]; ring
    have e3 : X ^ (-τ) ≤ X ^ (-θ) := hrp _ _ (by have := min_le_right (θY / 4) (τ / 2); linarith)
    linarith
  have hlog : 2 * (1 + Real.log Hn) / T ≤ 6 * X ^ (-θ) := by
    have hl := Real.log_le_rpow_div (Nat.cast_nonneg Hn) (by norm_num : (0 : ℝ) < 1 / 2)
    have hs : (Hn : ℝ) ^ (1 / 2 : ℝ) ≤ X ^ (τ / 2) := by
      calc (Hn : ℝ) ^ (1 / 2 : ℝ) ≤ (X ^ τ) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hHle (by norm_num)
        _ = X ^ (τ / 2) := by rw [← Real.rpow_mul hX0.le]; ring_nf
    have h1 : 1 ≤ X ^ (τ / 2) := Real.one_le_rpow hX1.le (by positivity)
    have hTpos : 0 < T := by positivity
    have hsplit : T = X ^ (τ / 2) * X ^ (τ / 2) := by rw [hT, ← Real.rpow_add hX0]; ring_nf
    have e3 : X ^ (-(τ / 2)) ≤ X ^ (-θ) := hrp _ _ (by have := min_le_right (θY / 4) (τ / 2); linarith)
    have e4 : X ^ (-(τ / 2)) * X ^ (τ / 2) = 1 := by
      rw [← Real.rpow_add hX0]; simp
    rw [div_le_iff₀ hTpos, hsplit]
    have : 2 * (1 + Real.log Hn) ≤ 6 * X ^ (τ / 2) := by
      have : Real.log Hn ≤ 2 * X ^ (τ / 2) := by
        calc Real.log Hn ≤ (Hn : ℝ) ^ (1 / 2 : ℝ) / (1 / 2) := hl
          _ ≤ X ^ (τ / 2) / (1 / 2) := by gcongr
          _ = 2 * X ^ (τ / 2) := by ring
      linarith
    have hp : 0 < X ^ (τ / 2) := by positivity
    calc 2 * (1 + Real.log Hn) ≤ 6 * X ^ (τ / 2) := this
      _ = 6 * (X ^ (-(τ / 2)) * X ^ (τ / 2)) * X ^ (τ / 2) := by rw [e4]; ring
      _ ≤ 6 * (X ^ (-θ) * X ^ (τ / 2)) * X ^ (τ / 2) := by gcongr
      _ = 6 * X ^ (-θ) * (X ^ (τ / 2) * X ^ (τ / 2)) := by ring
  change (_ : ℝ) / (N : ℝ) ≤ 16 * X ^ (-θ)
  rw [div_le_iff₀ hNpos]
  have hX : 0 ≤ X ^ (-θ) := by positivity
  calc _ ≤ _ := hsubR
    _ ≤ 2 * Y ^ (-(1 / 4 : ℝ)) * N + 8 * N / ((Hn : ℝ) + 1) + 2 * N * (1 + Real.log Hn) / T :=
        hcount
    _ = (2 * Y ^ (-(1 / 4 : ℝ)) + 8 / ((Hn : ℝ) + 1) + 2 * (1 + Real.log Hn) / T) * N := by
        field_simp
    _ ≤ (2 * X ^ (-θ) + 8 * X ^ (-θ) + 6 * X ^ (-θ)) * N := by gcongr
    _ = 16 * X ^ (-θ) * N := by ring

set_option maxHeartbeats 2000000 in
theorem eq9_baseQUd (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : d = 2) :
    RegimeQU d (fun pr => ∃ θ : ℝ, 0 < θ ∧ ForPU b d pr (fun _ cts => ∃ C : ℝ, 0 ≤ C ∧
      ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ (k : ℤ) (w : ℕ), k ≠ 0 → w ≤ (cts ν).A →
        (|k| : ℝ) * ((cts ν).Y : ℝ) ^ (0.008 : ℝ) ≤ ((cts ν).b : ℝ) ^ w →
        eq9_bmass (cts ν) k w ≤ C * (cts ν).Xr ^ (-θ))) := by
  refine regimeQU_mono (regimeQU_and (eq9_transferQUd b hb d hd)
    (lGrowthQU_holds b hb d (by omega))) ?_
  rintro pr ⟨⟨c, hc, htr⟩, hLg⟩
  obtain ⟨θY, hθY, HL0⟩ := hLg 1 one_pos
  obtain ⟨θ, hθ, Hk0⟩ := eq9_countU b hb θY hθY
  refine ⟨min θ c, lt_min hθ hc, fun P hPd hlead CP hCP ν1 bands hbands => ?_⟩
  obtain ⟨C, hC, νt, Ht⟩ := htr P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨νL, HL⟩ := HL0 P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨Ck, hCk, νk, Hk⟩ := Hk0 P (hPd.trans hd)
  subst hPd
  have hd : P.natDegree = 2 := hd
  refine ⟨Ck + C, by positivity, max (max νt νL) (max νk 1),
    fun ν hν k w hk hw hkw => ?_⟩
  have hνt : νt ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hν
  have hνL : νL ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hν
  have hνk : νk ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν
  have hν1 : 1 ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hν
  set ct : Ctx := ⟨b, P, withCP pr CP, ν, bands ν⟩ with hct
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have hX1 : (1 : ℝ) ≤ (b : ℝ) ^ ν := one_le_pow₀ hb1.le
  have hY : ((b : ℝ) ^ ν) ^ θY ≤ (ct.Y : ℝ) := by
    have h1 := HL ν hνL
    have h2 := eq9_L_le_Y ct hb
    have h3 : 1 < ((b : ℝ) ^ ν) ^ θY := Real.one_lt_rpow (one_lt_pow₀ hb1 (by omega)) hθY
    by_contra hlt
    push_neg at hlt
    have : max 1 (ct.Y : ℝ) < ((b : ℝ) ^ ν) ^ θY := max_lt h3 hlt
    have : (ct.L 1 : ℝ) ≤ max 1 (ct.Y : ℝ) := h2
    linarith
  have hbw : (b : ℝ) ^ w ≤ ((b : ℝ) ^ ν) ^ (0.9 : ℝ) := by
    have hwA : w ≤ ⌊(0.9 : ℝ) * ν⌋₊ := hw
    calc (b : ℝ) ^ w ≤ (b : ℝ) ^ (⌊(0.9 : ℝ) * ν⌋₊) := pow_le_pow_right₀ hb1.le hwA
      _ = (b : ℝ) ^ ((⌊(0.9 : ℝ) * ν⌋₊ : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ (b : ℝ) ^ ((0.9 : ℝ) * ν) :=
          Real.rpow_le_rpow_of_exponent_le hb1.le (Nat.floor_le (by positivity))
      _ = ((b : ℝ) ^ ν) ^ (0.9 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_comm]
  have h1 := Ht ν hνt (fun z => eq9_Yq ct ≤
    dist1 (k * (((derivative P).eval z : ℤ) : ℝ) / (b : ℝ) ^ w))
  have h2 := Hk ν hνk (ct.Y : ℝ) hY k w hk hbw hkw
  have hpow : ∀ e, min θ c ≤ e → ((b : ℝ) ^ ν) ^ (-e) ≤ ((b : ℝ) ^ ν) ^ (-min θ c) :=
    fun e he => Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have a1 := mul_le_mul_of_nonneg_left (hpow θ (min_le_left _ _)) hCk
  have a2 := mul_le_mul_of_nonneg_left (hpow c (min_le_right _ _)) hC
  have h1' : eq9_bmass ct k w ≤ _ := h1
  have h2' : (((Finset.range (4 * ct.Xn)).filter (fun x : ℕ => ¬ (eq9_Yq ct ≤
      dist1 (k * (((derivative P).eval (x : ℤ) : ℤ) : ℝ) / (b : ℝ) ^ w)))).card : ℝ) /
      ((4 * ct.Xn : ℕ) : ℝ) ≤ Ck * ((b : ℝ) ^ ν) ^ (-θ) := h2
  show eq9_bmass ct k w ≤ (Ck + C) * ((b : ℝ) ^ ν) ^ (-min θ c)
  have h1'' : eq9_bmass ct k w ≤ _ + C * ((b : ℝ) ^ ν) ^ (-c) := h1'
  nlinarith

/-- **PROVED**: `Eq9BaseQUd b 2`. -/
theorem eq9BaseQU_holds (b : ℕ) (hb : 2 ≤ b) : Eq9BaseQUd b 2 := eq9_baseQUd b hb 2 rfl

/-- the quadratic uniform theorem from the two remaining open §7 nodes. -/
theorem integers_quadratic_uniform_of_paths (b : ℕ) (hb : 2 ≤ b) (γ : ℝ)
    (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ)
    (hSP : Eq9SinglePathQUd b 2) (hMP : Eq9MixedPathQUd b 2) :
    ∃ c : ℝ, 0 < c ∧ ∀ P : ℤ[X], P.natDegree = 2 → 0 < P.leadingCoeff →
      ∃ C : ℝ, ∃ ν₀ : ℕ, ∀ ν : ℕ, ν₀ ≤ ν → ∀ a a' : ℕ, b ^ ν ≤ a → a' ≤ 2 * b ^ ν →
      ∀ R : ℝ[X], R.natDegree ≤ D →
        ‖∑ n ∈ Ico a a', Spec.e (γ * (Spec.sb b (P.eval (n : ℤ)) : ℝ) + R.eval (n : ℝ))‖
          ≤ C * ((b : ℝ) ^ ν) ^ (1 - c) :=
  integers_quadratic_uniform_of_eq9 b hb γ hγ D (eq9BaseQU_holds b hb) hSP hMP

end

end H4.IntQU

#print axioms H4.IntQU.eq9_basic3QUd
#print axioms H4.IntQU.eq9_transferQUd
#print axioms H4.IntQU.eq9_countU
#print axioms H4.IntQU.eq9_baseQUd
#print axioms H4.IntQU.eq9BaseQU_holds
#print axioms H4.IntQU.integers_quadratic_uniform_of_paths
