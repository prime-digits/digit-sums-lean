import DigitSums.H4P.HL.UR.CubeBox.NR1Guard

/-!
# NR1RunB: the Fejér cube bound on one complete run of a good pair (saving before `P`)

`run_cubeUF`: for `b ≥ 2`, `(b-1)γ ∉ ℤ`, `q = q'+1`, `q₁ ≥ 1`: there is `q₂₁` such that for every
`q₂ ≥ q₂₁` one saving `c ∈ (0, 1/25]` serves every linear `P` (positive leading coefficient): for
`η` large, every good pair `(k₁, k₂)` and every run start `x₀ ≥ X`,
`E_{Fejér^q on [0,J)} ‖avg_H cube_q (u ↦ F(x₀ + u))‖ ≤ C H^{-c}` (`H = b^η`, `J = Jη b η`).

Chain: `fold_first` (first coordinate → shift `t < J`), per shift `run_t_generic` (placement of the
other `q'` Fejér coordinates on the free top coordinates of `PL.cube_coreUF`'s schedule with
`D := q'`, truncation `H → H - t`, replacement off the guard by `e(Psi0 t ·)`), the sum over `t`
is `PL.cube_coreUF`, then `fold_power`. Non-resonance is not used.
-/

open Finset

namespace H4P.HL.UR.DC.NR1

open H4 H4.PL

local notation "cubeK" => H4.Int.claim_block_deletion_cube
local notation "dstep" => H4.Int.claim_block_deletion_dstep
local notation "EE" => H4.Int.claim_block_deletion_E

set_option maxHeartbeats 1000000 in
/-- **the run bound** (saving before `P`). -/
theorem run_cubeUF (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z)
    (q' q₁ : ℕ) (hq₁ : 1 ≤ q₁) :
    ∃ q₂₁ : ℕ, ∀ q₂, q₂₁ ≤ q₂ → ∃ c : ℝ, 0 < c ∧ c ≤ 1 / 25 ∧
      ∀ P : Polynomial ℤ, P.natDegree = 1 → 0 < P.leadingCoeff →
      ∃ C : ℝ, 0 ≤ C ∧ ∃ η₀ : ℕ, ∀ η, η₀ ≤ η → ∀ X K : ℕ, Hr b η ^ 2 ≤ K → K ≤ X →
        K ≤ b ^ (q₁ * (η + 1)) → ∀ k₁ ∈ Ico K (2 * K), ∀ k₂ ∈ Ico K (2 * K),
        Good b (P.coeff 1).toNat η (η / q₂) K k₁ k₂ → ∀ x₀ : ℕ, X ≤ x₀ →
          EE (fun _ : Fin (q' + 1) => Ico (0 : ℤ) (Jη b η)) (fun _ _ => ((Jη b η : ℕ) : ℝ)⁻¹)
            (fun h => ‖avg (b ^ η) (cubeK (q' + 1) h (fun u : ℤ => PureDigitCube.e
              (γ * (PureDigitCube.sb b (P.eval ((k₁ * (x₀ + u.toNat) : ℕ) : ℤ)) : ℝ) -
                γ * (PureDigitCube.sb b (P.eval ((k₂ * (x₀ + u.toNat) : ℕ) : ℤ)) : ℝ))))‖)
            ≤ C * ((b ^ η : ℕ) : ℝ) ^ (-c) := by
  classical
  obtain ⟨q₂₁, hcore⟩ := cube_coreUF b hb γ hγ q' q₁ hq₁
  refine ⟨q₂₁, fun q₂ hq₂ => ?_⟩
  obtain ⟨K', hK', i₀, hi₀, c, hc, hP⟩ := hcore q₂ hq₂
  set Mn : ℕ := 2 ^ (K' - q') with hMn
  have hMn1 : 1 ≤ Mn := Nat.one_le_two_pow
  have hMr : (1 : ℝ) ≤ Mn := by exact_mod_cast hMn1
  set c₁ : ℝ := min c (1 / 25) with hc₁
  have hc₁0 : 0 < c₁ := lt_min hc (by norm_num)
  have hc₁c : c₁ ≤ c := min_le_left _ _
  have hc₁25 : c₁ ≤ 1 / 25 := min_le_right _ _
  have hcM : c₁ / Mn ≤ c₁ := div_le_self hc₁0.le hMr
  refine ⟨c₁ / Mn, by positivity, hcM.trans hc₁25, fun P hd hlead => ?_⟩
  obtain ⟨C, η₀, hG⟩ := hP P hd hlead
  set C₃ : ℝ := 10 * Mn + 1 + 8 * 2 ^ K' * K' + 64 * 2 ^ K' * b with hC₃
  have hC₃0 : 0 ≤ C₃ := by positivity
  set C₄ : ℝ := |C| + C₃ with hC₄
  have hC₄0 : 0 ≤ C₄ := by positivity
  refine ⟨2 * C₄ ^ ((1 : ℝ) / Mn) + 4, by positivity,
    max η₀ (1000 + (P.coeff 0).natAbs + 4 * K'), ?_⟩
  intro η hη X K hK hKX hKq k₁ hk₁ k₂ hk₂ hgood x₀ hx₀
  obtain ⟨T, π, h0, h1, hT, hfree, hsum⟩ := hG η (le_trans (le_max_left _ _) hη) X K hK hKX hKq
    k₁ hk₁ k₂ hk₂ hgood x₀ hx₀
  have hη2 : 1000 + (P.coeff 0).natAbs + 4 * K' ≤ η := le_trans (le_max_right _ _) hη
  set a := (P.coeff 1).toNat with ha_def
  have hlc : P.leadingCoeff = P.coeff 1 := by rw [Polynomial.leadingCoeff, hd]
  have ha : 1 ≤ a := by have := hlead; rw [hlc] at this; rw [ha_def]; omega
  set H := b ^ η with hH
  set J := Jη b η with hJ
  have hb1 : 1 < b := by omega
  have hJ1 : 1 ≤ J := Nat.one_le_pow _ _ (by omega)
  have hH1 : 1 ≤ H := Nat.one_le_pow _ _ (by omega)
  have hJ2 : J ^ 2 ≤ H := by
    rw [hJ, Jη, ← pow_mul]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have hJK : J * (2 * K') ≤ H := by
    set f := 18 * η / 100 with hf
    have h1' : 2 * K' < 2 ^ (2 * K') := Nat.lt_two_pow_self
    have h2' : 2 ^ (2 * K') ≤ 2 ^ (η - f) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3' : 2 ^ (η - f) ≤ b ^ (η - f) := Nat.pow_le_pow_left hb _
    have e : H = J * b ^ (η - f) := by
      rw [hH, hJ, Jη, ← pow_add]; congr 1; omega
    rw [e]; exact Nat.mul_le_mul_left _ (by omega)
  have h2JH' : 2 * J ≤ H := by
    have hm : 18 * η / 100 + 1 ≤ η := by omega
    calc 2 * J ≤ b * J := Nat.mul_le_mul_right _ hb
      _ = b ^ (18 * η / 100 + 1) := by rw [hJ, Jη, pow_succ, mul_comm]
      _ ≤ H := Nat.pow_le_pow_right (by omega) hm
  have hKH : H ≤ K := by
    have h1 := Hr_one_le b η hb
    have : Hr b η ≤ K := by nlinarith
    have : ((b ^ η : ℕ) : ℝ) ≤ K := by rw [Hr] at this; push_cast; exact this
    exact_mod_cast this
  have hc0 : (P.coeff 0).natAbs < H := by
    have := Nat.lt_pow_self (n := η) hb1
    omega
  have hpos : ∀ k, 1 ≤ k → ∀ y, 0 ≤ P.eval ((k * (x₀ + y) : ℕ) : ℤ) := by
    intro k hk y
    rw [lin_eval P hd]
    have hc1 : 1 ≤ P.coeff 1 := by have := hlead; rw [hlc] at this; omega
    have hn : x₀ ≤ k * (x₀ + y) := by nlinarith
    have : ((x₀ : ℕ) : ℤ) ≤ ((k * (x₀ + y) : ℕ) : ℤ) := by exact_mod_cast hn
    have hx : (H : ℤ) ≤ x₀ := by exact_mod_cast (le_trans hKH (le_trans hKX hx₀))
    have : -((P.coeff 0).natAbs : ℤ) ≤ P.coeff 0 := by omega
    have : ((P.coeff 0).natAbs : ℤ) < H := by exact_mod_cast hc0
    nlinarith
  rw [mem_Ico] at hk₁ hk₂
  have hk₁1 : 1 ≤ k₁ := by omega
  have hk₂1 : 1 ≤ k₂ := by omega
  -- the run function
  set F : ℤ → ℂ := fun u : ℤ => PureDigitCube.e
    (γ * (PureDigitCube.sb b (P.eval ((k₁ * (x₀ + u.toNat) : ℕ) : ℤ)) : ℝ) -
      γ * (PureDigitCube.sb b (P.eval ((k₂ * (x₀ + u.toNat) : ℕ) : ℤ)) : ℝ)) with hF
  have hFn : ∀ u, ‖F u‖ ≤ 1 := fun u => (PureDigitCube.norm_e _).le
  set g : ℕ → ℤ → ℂ := fun t u => Spec.e (Psi0 b P γ K η k₁ k₂ x₀ t u.toNat) with hg
  have hgn : ∀ t u, ‖g t u‖ ≤ 1 := fun t u => (PureDigitCube.norm_e _).le
  set V := Vtop b a K η with hV
  set Bad : ℕ → Prop := fun m => V ≤ rlow b P K η k₁ x₀ m + a * k₁ * J ∨
    V ≤ rlow b P K η k₂ x₀ m + a * k₂ * J with hBad
  -- real quantities
  set Hh : ℝ := ((b ^ η : ℕ) : ℝ) with hHh
  have hHhH : Hh = (H : ℝ) := rfl
  have hH1r : (1 : ℝ) ≤ Hh := by rw [hHh]; exact_mod_cast hH1
  have hHpos : (0 : ℝ) < Hh := by linarith
  have hJr : (0 : ℝ) < J := by exact_mod_cast hJ1
  set s : ℝ := Hh ^ (-(1 / 25 : ℝ)) with hs
  have hs0 : 0 ≤ s := by positivity
  have hJs : (J : ℝ) ≤ Hh ^ ((1 : ℝ) / 2) := by
    have h1' : ((J : ℝ) ^ 2) ^ ((1 : ℝ) / 2) ≤ Hh ^ ((1 : ℝ) / 2) :=
      Real.rpow_le_rpow (by positivity) (by rw [hHh]; exact_mod_cast hJ2) (by norm_num)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), show ((2 : ℕ) : ℝ) * (1 / 2) = 1 by
      norm_num, Real.rpow_one] at h1'
  have hJH : (J : ℝ) / Hh ≤ s := by
    have e1 : (J : ℝ) / Hh ≤ Hh ^ ((1 : ℝ) / 2) / Hh := div_le_div_of_nonneg_right hJs hHpos.le
    have e2 : Hh ^ ((1 : ℝ) / 2) / Hh = Hh ^ (-(1 / 2 : ℝ)) := by
      rw [div_eq_iff hHpos.ne', ← Real.rpow_add_one hHpos.ne']; norm_num
    rw [e2] at e1
    exact e1.trans (Real.rpow_le_rpow_of_exponent_le hH1r (by norm_num))
  have hJH0 : 0 ≤ (J : ℝ) / Hh := by positivity
  have hJH1 : (J : ℝ) / Hh ≤ 1 := by
    rw [div_le_one hHpos, hHh]; exact_mod_cast (le_trans (by omega : J ≤ 2 * J) h2JH')
  have h96 : Hh ^ ((96 : ℝ) / 100) / Hh = s := by
    rw [div_eq_iff hHpos.ne', hs, ← Real.rpow_add_one hHpos.ne']; norm_num
  -- per shift
  set x : ℕ → ℝ := fun n => EE (fun _ : Fin q' => Ico (0 : ℤ) J) (fun _ _ => (J : ℝ)⁻¹)
    (fun h => ‖avg H (cubeK q' h (dstep (n : ℤ) F))‖) with hx
  set y : ℕ → ℝ := fun n => EE (T n) (π n)
    (fun h => ‖avg (H - n) (cubeK K' h (g n))‖) with hy
  have hJinv : ∀ i : Fin q', ∑ t ∈ Ico (0 : ℤ) J, (fun _ _ => (J : ℝ)⁻¹ : Fin q' → ℤ → ℝ) i t = 1 := by
    intro i
    rw [sum_const, Int.card_Ico]; simp only [sub_zero, Int.toNat_natCast, nsmul_eq_mul]; field_simp
  have hx0 : ∀ n, 0 ≤ x n := fun n => E_nonneg _ _ (fun _ _ => by positivity) _ (fun _ => norm_nonneg _)
  have hxy : ∀ n ∈ range J, x n ^ Mn ≤ y n + C₃ * s := by
    intro n hn
    rw [mem_range] at hn
    have hag : ∀ u : ℤ, 0 ≤ u → ¬ Bad u.toNat → dstep (n : ℤ) F u = g n u := by
      intro u hu hbad
      simp only [hBad, not_or] at hbad
      exact dstep_off_guard b hb P hd hlead γ K η k₁ k₂ x₀ n hk₁1 hk₂1 hpos hn u hu hbad.1 hbad.2
    have hfree' : ∀ i : Fin K', i₀ ≤ (i : ℕ) → T n i = Ico (0 : ℤ) J ∧ π n i = fun _ => (J : ℝ)⁻¹ := by
      intro i hi
      obtain ⟨e1, e2⟩ := hfree n i hi
      exact ⟨e1.trans (TfreeJ_eq b η), e2⟩
    have hrt := run_t_generic H J n K' i₀ q' hJ1 (by omega) (by omega) F (g n) hFn (hgn n) (T n) (π n)
      (h0 n) (h1 n) (hT n) hfree' Bad hag
    refine hrt.trans (add_le_add le_rfl ?_)
    -- the error is `≤ C₃ s`
    have hcnt : (((range (H - n + K' * (2 * J))).filter Bad).card : ℝ) ≤
        16 * b * Hh ^ ((96 : ℝ) / 100) := by
      have hsub : (range (H - n + K' * (2 * J))).filter Bad ⊆
          (range (2 * H)).filter (fun m => V ≤ rlow b P K η k₁ x₀ m + a * k₁ * J) ∪
            (range (2 * H)).filter (fun m => V ≤ rlow b P K η k₂ x₀ m + a * k₂ * J) := by
        intro m hm
        rw [mem_filter, mem_range] at hm
        rw [mem_union, mem_filter, mem_filter, mem_range]
        have : m < 2 * H := by
          have : K' * (2 * J) = J * (2 * K') := by ring
          omega
        rcases hm.2 with h | h
        · exact Or.inl ⟨this, h⟩
        · exact Or.inr ⟨this, h⟩
      have hc1 := guard_count2 b hb P hd hlead K η k₁ x₀ hk₁1 (by omega) (hpos k₁ hk₁1)
      have hc2 := guard_count2 b hb P hd hlead K η k₂ x₀ hk₂1 (by omega) (hpos k₂ hk₂1)
      have := (card_le_card hsub).trans (card_union_le _ _)
      have h' : (((range (H - n + K' * (2 * J))).filter Bad).card : ℝ) ≤
          (((range (2 * H)).filter (fun m => V ≤ rlow b P K η k₁ x₀ m + a * k₁ * J)).card : ℝ) +
          (((range (2 * H)).filter (fun m => V ≤ rlow b P K η k₂ x₀ m + a * k₂ * J)).card : ℝ) := by
        exact_mod_cast this
      linarith
    have hHn : Hh ≤ 2 * ((H - n : ℕ) : ℝ) := by
      have : H ≤ 2 * (H - n) := by omega
      rw [hHh]; exact_mod_cast this
    have hHn0 : (0 : ℝ) < ((H - n : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < H - n)
    have hnr : (n : ℝ) / H ≤ (J : ℝ) / Hh := by
      rw [← hHhH]; gcongr
    have herrS : errS J H ≤ 10 * s := by
      unfold errS
      rw [← hHhH]
      have e6 : 6 * (J : ℝ) / Hh = 6 * ((J : ℝ) / Hh) := by ring
      rw [e6]
      nlinarith
    have hlast : 2 * 2 ^ K' * (((K' * (2 * J) : ℕ) : ℝ) +
        (((range (H - n + K' * (2 * J))).filter Bad).card : ℝ)) / (H - n : ℕ) ≤
        (8 * 2 ^ K' * K' + 64 * 2 ^ K' * b) * s := by
      have hnum0 : (0 : ℝ) ≤ 2 * 2 ^ K' * (((K' * (2 * J) : ℕ) : ℝ) +
          (((range (H - n + K' * (2 * J))).filter Bad).card : ℝ)) := by positivity
      have step1 : 2 * 2 ^ K' * (((K' * (2 * J) : ℕ) : ℝ) +
          (((range (H - n + K' * (2 * J))).filter Bad).card : ℝ)) / (H - n : ℕ) ≤
          2 * 2 ^ K' * (((K' * (2 * J) : ℕ) : ℝ) + 16 * b * Hh ^ ((96 : ℝ) / 100)) * (2 / Hh) := by
        rw [div_eq_mul_inv]
        have hinv : (((H - n : ℕ) : ℝ))⁻¹ ≤ 2 / Hh := by
          rw [inv_le_comm₀ hHn0 (by positivity)]; rw [inv_div]; linarith
        have : 2 * 2 ^ K' * (((K' * (2 * J) : ℕ) : ℝ) +
            (((range (H - n + K' * (2 * J))).filter Bad).card : ℝ)) ≤
            2 * 2 ^ K' * (((K' * (2 * J) : ℕ) : ℝ) + 16 * b * Hh ^ ((96 : ℝ) / 100)) := by
          gcongr
        exact mul_le_mul this hinv (by positivity) (by positivity)
      calc _ ≤ _ := step1
        _ = 8 * 2 ^ K' * K' * ((J : ℝ) / Hh) + 64 * 2 ^ K' * b * (Hh ^ ((96 : ℝ) / 100) / Hh) := by
            push_cast; field_simp; ring
        _ ≤ (8 * 2 ^ K' * K' + 64 * 2 ^ K' * b) * s := by
            rw [h96]
            have : 8 * 2 ^ K' * (K' : ℝ) * ((J : ℝ) / Hh) ≤ 8 * 2 ^ K' * K' * s := by gcongr
            nlinarith
    have hMs : (Mn : ℝ) * errS J H ≤ 10 * Mn * s := by
      have := mul_le_mul_of_nonneg_left herrS (by positivity : (0 : ℝ) ≤ Mn); linarith
    have hMn' : ((2 : ℝ) ^ (K' - q')) = (Mn : ℝ) := by rw [hMn]; push_cast; ring
    rw [hMn']
    have : (n : ℝ) / H ≤ s := hnr.trans hJH
    rw [hC₃]
    nlinarith
  -- the sum over the shifts
  have hysum : ∑ n ∈ range J, y n ≤ J * (C * Hh ^ (-c)) := by
    have := hsum
    simp only [hy, hg]
    linarith
  -- the fold
  have hcT : (fun _ : Fin (q' + 1) => Ico (0 : ℤ) J) =
      (Fin.cons (Ico (0 : ℤ) J) (fun _ : Fin q' => Ico (0 : ℤ) J) : Fin (q' + 1) → Finset ℤ) := by
    funext i; refine Fin.cases rfl (fun i => rfl) i
  have hcπ : (fun _ : Fin (q' + 1) => fun _ : ℤ => (J : ℝ)⁻¹) =
      (Fin.cons (fun _ : ℤ => (J : ℝ)⁻¹) (fun _ : Fin q' => fun _ : ℤ => (J : ℝ)⁻¹) :
        Fin (q' + 1) → ℤ → ℝ) := by
    funext i; refine Fin.cases rfl (fun i => rfl) i
  have hfold := fold_first H hH1 F hFn J hJ1 q' (fun _ => Ico (0 : ℤ) J) (fun _ _ => (J : ℝ)⁻¹)
    (fun _ _ => by positivity) hJinv
  rw [← hcT, ← hcπ, sum_Ico_int_eq_range] at hfold
  -- the bound
  have hW : C * Hh ^ (-c) + C₃ * s ≤ C₄ * Hh ^ (-c₁) := by
    have a1 : Hh ^ (-c) ≤ Hh ^ (-c₁) := Real.rpow_le_rpow_of_exponent_le hH1r (by linarith)
    have a2 : s ≤ Hh ^ (-c₁) := Real.rpow_le_rpow_of_exponent_le hH1r (by linarith)
    have a3 : C * Hh ^ (-c) ≤ |C| * Hh ^ (-c₁) := by
      calc C * Hh ^ (-c) ≤ |C| * Hh ^ (-c) :=
            mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
        _ ≤ |C| * Hh ^ (-c₁) := mul_le_mul_of_nonneg_left a1 (abs_nonneg C)
    have a4 : C₃ * s ≤ C₃ * Hh ^ (-c₁) := mul_le_mul_of_nonneg_left a2 hC₃0
    rw [hC₄]; linarith
  have hfp := fold_power J Mn hJ1 hMn1 _ x hx0 y (C₃ * s) (C * Hh ^ (-c)) (C₄ * Hh ^ (-c₁))
    (4 * J / H) hfold hxy hysum hW
  have hroot : (C₄ * Hh ^ (-c₁)) ^ ((1 : ℝ) / Mn) = C₄ ^ ((1 : ℝ) / Mn) * Hh ^ (-(c₁ / Mn)) := by
    rw [Real.mul_rpow hC₄0 (by positivity), ← Real.rpow_mul hHpos.le]; congr 2; ring
  rw [hroot] at hfp
  have h4J : 4 * (J : ℝ) / H ≤ 4 * Hh ^ (-(c₁ / Mn)) := by
    rw [← hHhH, mul_div_assoc]
    have : s ≤ Hh ^ (-(c₁ / Mn)) := Real.rpow_le_rpow_of_exponent_le hH1r (by linarith)
    linarith
  calc _ ≤ 2 * (C₄ ^ ((1 : ℝ) / Mn) * Hh ^ (-(c₁ / Mn))) + 4 * J / H := hfp
    _ ≤ 2 * (C₄ ^ ((1 : ℝ) / Mn) * Hh ^ (-(c₁ / Mn))) + 4 * Hh ^ (-(c₁ / Mn)) := by linarith
    _ = (2 * C₄ ^ ((1 : ℝ) / Mn) + 4) * Hh ^ (-(c₁ / Mn)) := by ring

end H4P.HL.UR.DC.NR1

#print axioms H4P.HL.UR.DC.NR1.run_cubeUF
