import DigitSums.H4P.HL.UR.CubeBox.NR1Glue
import DigitSums.H4P.HL.UR.CubeBox.Q11843

/-!
# NR1Loc: `locCube` is the draw expectation with uniform laws on `[0, J)`

`locCube_eq_E`: for `J ≥ 1`,
`PureDigitCube.locCube q A Y J = E_{(Ico 0 J, 1/J)^q} ‖avg_Y cube_q(h) A‖`,
the object of `PL.cube_core` with `q` free coordinates (the Fejér weight `(J-|s|)/J²` is the law
of `τ - τ'`, `τ, τ'` independent uniform on `[0, J)`; the conjugation pattern of `cubeProdZ` and of the
recursive cube differ by a global conjugation when `q` is odd, which the norm does not see).
-/

open Finset

namespace H4P.HL.UR.DC.NR1

open H4

local notation "cubeK" => H4.Int.claim_block_deletion_cube
local notation "EE" => H4.Int.claim_block_deletion_E

/-- the recursive cube against `cubeProdZ`. -/
lemma cube_eq_cubeProdZ (q : ℕ) (s : Fin q → ℤ) (A : ℤ → ℂ) (y : ℤ) :
    cubeK q s A y = if Even q then PureDigitCube.cubeProdZ A y s
      else starRingEnd ℂ (PureDigitCube.cubeProdZ A y s) := by
  rw [H4.Int.claim_block_deletion_cube_closed]
  unfold PureDigitCube.cubeProdZ
  have hpar : ∀ S : Fin q → Bool, (univ.filter (fun i => S i = false)).card
      + PureDigitCube.cubeWeight S = q := by
    intro S
    unfold PureDigitCube.cubeWeight
    have := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin q)))
      (p := fun i => S i = true)
    simp only [card_univ, Fintype.card_fin, Bool.not_eq_true] at this
    omega
  have hz : ∀ (S : Fin q → Bool) (z : ℂ), H4.Int.claim_block_deletion_cq S z =
      if Even q then PureDigitCube.conjPow (PureDigitCube.cubeWeight S) z
        else starRingEnd ℂ (PureDigitCube.conjPow (PureDigitCube.cubeWeight S) z) := by
    intro S z
    have h := hpar S
    unfold H4.Int.claim_block_deletion_cq PureDigitCube.conjPow
    set a := (univ.filter (fun i => S i = false)).card
    set c := PureDigitCube.cubeWeight S
    rw [← h]
    by_cases ha : Even a <;> by_cases hc : Even c <;>
      simp [ha, hc, Nat.even_add]
  split_ifs with hq
  · refine prod_congr rfl (fun S _ => ?_)
    rw [hz, if_pos hq]
  · rw [map_prod]
    refine prod_congr rfl (fun S _ => ?_)
    rw [hz, if_neg hq]

/-- the norm of the window average. -/
lemma norm_avg_cube (q : ℕ) (s : Fin q → ℤ) (A : ℤ → ℂ) (Y : ℕ) :
    ‖avg Y (cubeK q s A)‖ =
      ‖((Y : ℂ)⁻¹) * ∑ y ∈ Ico (0 : ℤ) Y, PureDigitCube.cubeProdZ A y s‖ := by
  unfold avg
  simp_rw [cube_eq_cubeProdZ]
  split_ifs
  · rfl
  · rw [← map_sum, norm_mul, norm_mul, Complex.norm_conj]

/-- a mixture over differences: `∑_{a,a'} w(a) w(a') G(a-a') = ∑_{d∈D} ν(d) G(d)`. -/
lemma diff_mix (T0 D : Finset ℤ) (w : ℤ → ℝ) (G : ℤ → ℝ) (hD : ∀ a ∈ T0, ∀ a' ∈ T0, a - a' ∈ D) :
    ∑ a ∈ T0, ∑ a' ∈ T0, w a * w a' * G (a - a') =
      ∑ d ∈ D, (∑ a ∈ T0, ∑ a' ∈ T0, if a - a' = d then w a * w a' else 0) * G d := by
  simp_rw [Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine sum_congr rfl (fun a ha => ?_)
  conv_rhs => rw [Finset.sum_comm]
  refine sum_congr rfl (fun a' ha' => ?_)
  simp_rw [ite_mul, zero_mul]
  rw [Finset.sum_ite_eq D (a - a') (fun d => w a * w a' * G d), if_pos (hD a ha a' ha')]

/-- the draw expectation with one law in every coordinate, as a sum over differences. -/
theorem E_const_law (T0 D : Finset ℤ) (w : ℤ → ℝ) (hD : ∀ a ∈ T0, ∀ a' ∈ T0, a - a' ∈ D) :
    ∀ (K : ℕ) (Φ : (Fin K → ℤ) → ℝ),
    EE (fun _ : Fin K => T0) (fun _ => w) Φ =
      ∑ s ∈ Fintype.piFinset (fun _ : Fin K => D),
        (∏ i, (∑ a ∈ T0, ∑ a' ∈ T0, if a - a' = s i then w a * w a' else 0)) * Φ s := by
  intro K
  induction K with
  | zero =>
    intro Φ
    unfold H4.Int.claim_block_deletion_E
    simp only [univ_eq_empty, prod_empty, one_mul]
    have h1 : ∀ (X : Finset (Fin 0 → ℤ)) (f : (Fin 0 → ℤ) → ℝ), X = Fintype.piFinset
        (fun _ : Fin 0 => T0) → ∑ t ∈ X, f t = f (fun i => i.elim0) := by
      intro X f hX
      rw [hX]
      have : Fintype.piFinset (fun _ : Fin 0 => T0) = {fun i => i.elim0} := by
        ext t; simp only [Fintype.mem_piFinset, IsEmpty.forall_iff, mem_singleton, true_iff]
        funext i; exact i.elim0
      rw [this, sum_singleton]
    have h2 : Fintype.piFinset (fun _ : Fin 0 => D) = {fun i => i.elim0} := by
      ext t; simp only [Fintype.mem_piFinset, IsEmpty.forall_iff, mem_singleton, true_iff]
      funext i; exact i.elim0
    rw [h1 _ _ rfl, h1 _ _ rfl, h2, sum_singleton]
    congr 1; funext i; exact i.elim0
  | succ K ih =>
    intro Φ
    rw [H4.Int.claim_block_deletion_E_succ]
    have ht : (Fin.tail (fun _ : Fin (K + 1) => T0)) = fun _ : Fin K => T0 := rfl
    simp only [ht]
    simp_rw [ih]
    rw [H4.Int.claim_block_deletion_sum_pi_succ]
    -- move the inner `s`-sum out
    have hmix := diff_mix T0 D w (fun d => ∑ s ∈ Fintype.piFinset (fun _ : Fin K => D),
        (∏ i, (∑ a ∈ T0, ∑ a' ∈ T0, if a - a' = s i then w a * w a' else 0)) *
          Φ (Fin.cons d s)) hD
    rw [hmix]
    refine sum_congr rfl (fun d _ => ?_)
    rw [Finset.mul_sum]
    refine sum_congr rfl (fun r _ => ?_)
    rw [Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    ring

/-- the law of `τ - τ'` for `τ, τ'` uniform on `[0, J)` is the Fejér weight. -/
lemma fejer_count (J : ℕ) (hJ : 1 ≤ J) (d : ℤ) (hd : d ∈ Ioo (-(J : ℤ)) J) :
    (∑ a ∈ Ico (0 : ℤ) J, ∑ a' ∈ Ico (0 : ℤ) J,
        if a - a' = d then (J : ℝ)⁻¹ * (J : ℝ)⁻¹ else 0) = PureDigitCube.fejerWeight J d := by
  rw [mem_Ioo] at hd
  have hin : ∀ a : ℤ, (∑ a' ∈ Ico (0 : ℤ) J, if a - a' = d then (J : ℝ)⁻¹ * (J : ℝ)⁻¹ else 0)
      = if a - d ∈ Ico (0 : ℤ) J then (J : ℝ)⁻¹ * (J : ℝ)⁻¹ else 0 := by
    intro a
    have : ∀ a' : ℤ, (a - a' = d) = (a - d = a') := by
      intro a'; apply propext; constructor <;> intro h <;> omega
    simp_rw [this]
    rw [Finset.sum_ite_eq]
  simp_rw [hin]
  rw [← Finset.sum_filter, sum_const, nsmul_eq_mul]
  have hfil : (Ico (0 : ℤ) J).filter (fun a => a - d ∈ Ico (0 : ℤ) J) =
      Ico (max 0 d) (min (J : ℤ) (J + d)) := by
    ext a
    simp only [mem_filter, mem_Ico]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨max_le h1 (by omega), lt_min h2 (by omega)⟩
    · rintro ⟨h1, h2⟩
      have := le_of_max_le_left h1; have := le_of_max_le_right h1
      have := lt_of_lt_of_le h2 (min_le_left _ _); have := lt_of_lt_of_le h2 (min_le_right _ _)
      exact ⟨⟨by omega, by omega⟩, by omega, by omega⟩
  rw [hfil, Int.card_Ico]
  unfold PureDigitCube.fejerWeight
  have habs : |d| < (J : ℤ) := abs_lt.mpr ⟨hd.1, hd.2⟩
  rw [if_pos habs]
  have hval : min (J : ℤ) (J + d) - max 0 d = J - |d| := by
    rcases le_or_gt 0 d with h | h
    · rw [abs_of_nonneg h, min_eq_left (by omega), max_eq_right h]
    · rw [abs_of_neg h, min_eq_right (by omega), max_eq_left h.le]; ring
  rw [hval]
  have hnn : (0 : ℤ) ≤ J - |d| := by omega
  have hc : (((J - |d|).toNat : ℕ) : ℝ) = (J : ℝ) - |(d : ℝ)| := by
    have h1 : (((J - |d|).toNat : ℕ) : ℤ) = J - |d| := Int.toNat_of_nonneg hnn
    have h2 : ((((J - |d|).toNat : ℕ) : ℤ) : ℝ) = (((J : ℤ) - |d| : ℤ) : ℝ) := by rw [h1]
    push_cast at h2
    rw [← h2]
  rw [hc]
  have hJ0 : (J : ℝ) ≠ 0 := by exact_mod_cast (by omega : J ≠ 0)
  field_simp

/-- **`locCube` is the draw expectation with `q` uniform coordinates on `[0, J)`.** -/
theorem locCube_eq_E (q : ℕ) (A : ℤ → ℂ) (Y J : ℕ) (hJ : 1 ≤ J) :
    PureDigitCube.locCube q A Y J =
      EE (fun _ : Fin q => Ico (0 : ℤ) J) (fun _ _ => (J : ℝ)⁻¹)
        (fun h => ‖avg Y (cubeK q h A)‖) := by
  have hD : ∀ a ∈ Ico (0 : ℤ) J, ∀ a' ∈ Ico (0 : ℤ) J, a - a' ∈ Ioo (-(J : ℤ)) J := by
    intro a ha a' ha'
    rw [mem_Ico] at ha ha'; rw [mem_Ioo]; constructor <;> omega
  rw [E_const_law (Ico (0 : ℤ) J) (Ioo (-(J : ℤ)) J) (fun _ => (J : ℝ)⁻¹) hD q]
  unfold PureDigitCube.locCube
  refine sum_congr rfl (fun s hs => ?_)
  rw [Fintype.mem_piFinset] at hs
  rw [norm_avg_cube]
  congr 1
  refine prod_congr rfl (fun i _ => ?_)
  exact (fejer_count J hJ (s i) (hs i)).symm

end H4P.HL.UR.DC.NR1

#print axioms H4P.HL.UR.DC.NR1.locCube_eq_E
#print axioms H4P.HL.UR.DC.NR1.E_const_law
