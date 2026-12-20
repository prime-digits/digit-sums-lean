import DigitSums.H4P.HL.UR.CubeBox.NR1Loc

/-!
# NR1Fold: one Fejér coordinate folded into a one-sided shift

`fold_first`: a first coordinate uniform on `[0, J)` (law of `τ - τ'`, the Fejér weight) is
folded into a one-sided shift `t ∈ [0, J)` (as in `PL.cube_core`'s `∑_{t<J}`), at the cost of a
factor `2` and `4J/Y`:
`E_{(Ico 0 J) :: T} ‖avg_Y cube_{K+1} G‖ ≤ (2/J) ∑_{t ∈ [0,J)} E_T ‖avg_Y cube_K (dstep t G)‖ + 4J/Y`.
Ingredients: `cube_shift`, `cube_conj`, `dstep_neg` (`Δ_{-c} G = conj (Δ_c G)(· - c)`), `fold_neg`.
-/

open Finset

namespace H4P.HL.UR.DC.NR1

open H4

local notation "cubeK" => H4.Int.claim_block_deletion_cube
local notation "dstep" => H4.Int.claim_block_deletion_dstep
local notation "EE" => H4.Int.claim_block_deletion_E

lemma cube_shift (s : ℤ) : ∀ (K : ℕ) (h : Fin K → ℤ) (G : ℤ → ℂ),
    cubeK K h (fun u => G (u + s)) = fun u => cubeK K h G (u + s) := by
  intro K
  induction K with
  | zero => intro h G; rfl
  | succ K ih =>
    intro h G
    show cubeK K (Fin.tail h) (dstep (h 0) (fun u => G (u + s))) =
      fun u => cubeK K (Fin.tail h) (dstep (h 0) G) (u + s)
    have : dstep (h 0) (fun u => G (u + s)) = fun u => dstep (h 0) G (u + s) := by
      funext u; simp only [H4.Int.claim_block_deletion_dstep]; rw [add_right_comm]
    rw [this, ih]

lemma cube_conj : ∀ (K : ℕ) (h : Fin K → ℤ) (G : ℤ → ℂ),
    cubeK K h (fun u => starRingEnd ℂ (G u)) = fun u => starRingEnd ℂ (cubeK K h G u) := by
  intro K
  induction K with
  | zero => intro h G; rfl
  | succ K ih =>
    intro h G
    show cubeK K (Fin.tail h) (dstep (h 0) (fun u => starRingEnd ℂ (G u))) =
      fun u => starRingEnd ℂ (cubeK K (Fin.tail h) (dstep (h 0) G) u)
    have : dstep (h 0) (fun u => starRingEnd ℂ (G u)) = fun u => starRingEnd ℂ (dstep (h 0) G u) := by
      funext u; simp only [H4.Int.claim_block_deletion_dstep, map_mul]
    rw [this, ih]

lemma dstep_neg (c : ℤ) (G : ℤ → ℂ) :
    dstep (-c) G = fun u => starRingEnd ℂ (dstep c G (u + -c)) := by
  funext u
  simp only [H4.Int.claim_block_deletion_dstep, map_mul, Complex.conj_conj]
  rw [show u + -c + c = u by ring, ← sub_eq_add_neg]
  ring

lemma fold_neg (Y : ℕ) (hY : 1 ≤ Y) (G : ℤ → ℂ) (hG : ∀ u, ‖G u‖ ≤ 1) (K : ℕ) (h : Fin K → ℤ)
    (c : ℤ) : ‖avg Y (cubeK K h (dstep (-c) G))‖ ≤
      ‖avg Y (cubeK K h (dstep c G))‖ + 2 * |(c : ℝ)| / Y := by
  set C := cubeK K h (dstep c G) with hC
  have hCb : ∀ u, ‖C u‖ ≤ 1 :=
    H4.Int.claim_block_deletion_cube_norm K h _ (H4.Int.claim_block_deletion_norm_dstep G hG c)
  have e1 : cubeK K h (dstep (-c) G) = fun u => starRingEnd ℂ (C (u + -c)) := by
    rw [dstep_neg, cube_conj, cube_shift]
  have e2 : avg Y (fun u => starRingEnd ℂ (C (u + -c))) =
      starRingEnd ℂ (avg Y (fun u => C (u + -c))) := by
    unfold avg; rw [map_mul, map_sum, map_inv₀, Complex.conj_natCast]
  rw [e1, e2, Complex.norm_conj]
  have hs := avg_shift Y hY C 1 hCb (-c)
  have : ‖avg Y (fun u => C (u + -c))‖ ≤ ‖avg Y C‖ + ‖avg Y (fun u => C (u + -c)) - avg Y C‖ := by
    have := norm_add_le (avg Y C) (avg Y (fun u => C (u + -c)) - avg Y C)
    simpa using this
  have hneg : |((-c : ℤ) : ℝ)| = |(c : ℝ)| := by push_cast; exact abs_neg _
  rw [hneg, mul_one] at hs
  linarith

/-- a new first direction `c` of the cube is a differencing of the function. -/
lemma cube_cons (K : ℕ) (c : ℤ) (h : Fin K → ℤ) (G : ℤ → ℂ) :
    cubeK (K + 1) (Fin.cons c h) G = cubeK K h (dstep c G) := by
  show cubeK K (Fin.tail (Fin.cons c h : Fin (K + 1) → ℤ)) (dstep ((Fin.cons c h : Fin (K + 1) → ℤ) 0) G) = _
  rw [Fin.tail_cons, Fin.cons_zero]

lemma fejer_le (J : ℕ) (hJ : 1 ≤ J) (d : ℤ) : PureDigitCube.fejerWeight J d ≤ (J : ℝ)⁻¹ := by
  unfold PureDigitCube.fejerWeight
  have hJr : (0 : ℝ) < J := by exact_mod_cast hJ
  split_ifs
  · rw [div_le_iff₀ (by positivity)]
    have : (0 : ℝ) ≤ |(d : ℝ)| := abs_nonneg _
    have e : (J : ℝ)⁻¹ * (J : ℝ) ^ 2 = J := by field_simp
    nlinarith
  · positivity

/-- **fold**: the first uniform coordinate becomes a one-sided shift. -/
theorem fold_first (Y : ℕ) (hY : 1 ≤ Y) (G : ℤ → ℂ) (hG : ∀ u, ‖G u‖ ≤ 1) (J : ℕ) (hJ : 1 ≤ J)
    (K : ℕ) (T : Fin K → Finset ℤ) (π : Fin K → ℤ → ℝ) (h0 : ∀ i t, 0 ≤ π i t)
    (h1 : ∀ i, ∑ t ∈ T i, π i t = 1) :
    EE (Fin.cons (Ico (0 : ℤ) J) T : Fin (K + 1) → Finset ℤ)
        (Fin.cons (fun _ => (J : ℝ)⁻¹) π : Fin (K + 1) → ℤ → ℝ)
        (fun h => ‖avg Y (cubeK (K + 1) h G)‖)
      ≤ 2 / J * ∑ t ∈ Ico (0 : ℤ) J, EE T π (fun h => ‖avg Y (cubeK K h (dstep t G))‖)
        + 4 * J / Y := by
  have hJr : (0 : ℝ) < J := by exact_mod_cast hJ
  have hYr : (0 : ℝ) < Y := by exact_mod_cast hY
  set Ψ : ℤ → ℝ := fun c => EE T π (fun h => ‖avg Y (cubeK K h (dstep c G))‖) with hΨ
  have hΨ0 : ∀ c, 0 ≤ Ψ c := fun c => E_nonneg T π h0 _ (fun _ => norm_nonneg _)
  rw [E_cons]
  simp_rw [cube_cons]
  set D := Ioo (-(J : ℤ)) J with hD
  have hDm : ∀ a ∈ Ico (0 : ℤ) J, ∀ a' ∈ Ico (0 : ℤ) J, a - a' ∈ D := by
    intro a ha a' ha'; rw [mem_Ico] at ha ha'; rw [hD, mem_Ioo]; constructor <;> omega
  have hmix := diff_mix (Ico (0 : ℤ) J) D (fun _ => (J : ℝ)⁻¹) Ψ hDm
  simp only [hΨ] at hmix
  rw [hmix]
  -- each weight is at most `1/J`
  have hw : ∀ d ∈ D, (∑ a ∈ Ico (0 : ℤ) J, ∑ a' ∈ Ico (0 : ℤ) J,
      if a - a' = d then (J : ℝ)⁻¹ * (J : ℝ)⁻¹ else 0) * Ψ d ≤ (J : ℝ)⁻¹ * Ψ d := by
    intro d hd
    rw [fejer_count J hJ d hd]
    exact mul_le_mul_of_nonneg_right (fejer_le J hJ d) (hΨ0 d)
  refine (sum_le_sum hw).trans ?_
  rw [← mul_sum]
  -- split the differences by sign
  rw [← sum_filter_add_sum_filter_not D (fun d => 0 ≤ d)]
  have hpos : D.filter (fun d => 0 ≤ d) = Ico (0 : ℤ) J := by
    ext d; simp only [hD, mem_filter, mem_Ioo, mem_Ico]; omega
  rw [hpos]
  set Dn := D.filter (fun d => ¬ 0 ≤ d) with hDn
  have hneg : ∀ d ∈ Dn, Ψ d ≤ Ψ (-d) + 2 * J / Y := by
    intro d hd
    rw [hDn, mem_filter, hD, mem_Ioo] at hd
    have hb : ∀ h : Fin K → ℤ, ‖avg Y (cubeK K h (dstep d G))‖ ≤
        ‖avg Y (cubeK K h (dstep (-d) G))‖ + 2 * J / Y := by
      intro h
      have := fold_neg Y hY G hG K h (-d)
      rw [neg_neg] at this
      refine this.trans (add_le_add le_rfl ?_)
      have habs : |((-d : ℤ) : ℝ)| ≤ J := by
        push_cast; rw [abs_neg, abs_le]; constructor
        · have : (-(J : ℤ) : ℝ) < (d : ℝ) := by exact_mod_cast hd.1.1
          push_cast at this; linarith
        · have : (d : ℝ) < ((J : ℤ) : ℝ) := by exact_mod_cast hd.1.2
          push_cast at this; linarith
      exact div_le_div_of_nonneg_right (by linarith) hYr.le
    have := H4.Int.claim_block_deletion_E_mono T π h0 (fun h => ‖avg Y (cubeK K h (dstep d G))‖)
      (fun h => ‖avg Y (cubeK K h (dstep (-d) G))‖ + 2 * J / Y) (fun t _ t' _ => hb (t - t'))
    rw [H4.Int.claim_block_deletion_E_const T π h1] at this
    exact this
  have hsumneg : ∑ d ∈ Dn, Ψ d ≤ ∑ t ∈ Ico (0 : ℤ) J, Ψ t + 2 * J * (2 * J / Y) := by
    calc ∑ d ∈ Dn, Ψ d ≤ ∑ d ∈ Dn, (Ψ (-d) + 2 * J / Y) := sum_le_sum hneg
      _ = ∑ t ∈ Dn.image (fun d => -d), Ψ t + Dn.card * (2 * J / Y) := by
          rw [sum_add_distrib, sum_const, nsmul_eq_mul,
            sum_image (fun x _ y _ hxy => neg_injective hxy)]
      _ ≤ ∑ t ∈ Ico (0 : ℤ) J, Ψ t + 2 * J * (2 * J / Y) := by
          refine add_le_add ?_ ?_
          · refine sum_le_sum_of_subset_of_nonneg ?_ (fun t _ _ => hΨ0 t)
            intro t ht
            rw [mem_image] at ht
            obtain ⟨d, hd, rfl⟩ := ht
            rw [hDn, mem_filter, hD, mem_Ioo] at hd
            rw [mem_Ico]; constructor <;> omega
          · refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have hc : Dn.card ≤ 2 * J := by
              refine (card_filter_le _ _).trans ?_
              rw [hD, Int.card_Ioo]; omega
            exact_mod_cast hc
  have hS0 : 0 ≤ ∑ t ∈ Ico (0 : ℤ) J, Ψ t := sum_nonneg (fun t _ => hΨ0 t)
  calc (J : ℝ)⁻¹ * (∑ d ∈ Ico (0 : ℤ) J, Ψ d + ∑ d ∈ Dn, Ψ d)
      ≤ (J : ℝ)⁻¹ * (∑ d ∈ Ico (0 : ℤ) J, Ψ d + (∑ t ∈ Ico (0 : ℤ) J, Ψ t + 2 * J * (2 * J / Y))) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl hsumneg) (by positivity)
    _ = 2 / J * ∑ t ∈ Ico (0 : ℤ) J, Ψ t + 4 * J / Y := by
        field_simp; ring

end H4P.HL.UR.DC.NR1

#print axioms H4P.HL.UR.DC.NR1.fold_neg
#print axioms H4P.HL.UR.DC.NR1.fold_first
