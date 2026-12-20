import DigitSums.H4P.HL.UR.CubeBox.NR1Fold
import DigitSums.H4.PairLinear

/-!
# NR1Run: runs split of `locCube` and replacement of the cube off a bad set (generic)

* `avg_trunc`: `‖avg_Y f‖ ≤ ‖avg_{Y-t} f‖ + t/Y` for `‖f‖ ≤ 1`, `t < Y`.
* `cube_agree`, `cube_replace`: if `φ = ψ` at every `u ≥ 0` with `¬ Bad u`, the window averages of
  the cubes differ by at most `2·2^K (R + #{n < Y+R : Bad n}) / Y` (vertex offsets `≤ R`).
* `avg_runs`: `‖avg_Y c‖ ≤ (H/Y) ∑_{m < Y/H} ‖avg_H c(mH + ·)‖ + H/Y`.
* `locCube_runs`: `locCube q (win F a Y) Y J ≤ B + 4·2^q qJ/H + H/Y` as soon as every complete run
  `a + mH + [0, H)` has Fejér cube average `≤ B` (the run function `u ↦ F(a + mH + u)`).
-/

open Finset

namespace H4P.HL.UR.DC.NR1

open H4

local notation "cubeK" => H4.Int.claim_block_deletion_cube
local notation "dstep" => H4.Int.claim_block_deletion_dstep
local notation "EE" => H4.Int.claim_block_deletion_E

/-- truncating the window average. -/
lemma avg_trunc (Y t : ℕ) (ht : t < Y) (f : ℤ → ℂ) (hf : ∀ u, ‖f u‖ ≤ 1) :
    ‖avg Y f‖ ≤ ‖avg (Y - t) f‖ + t / Y := by
  have hY : (0 : ℝ) < Y := by exact_mod_cast (by omega : 0 < Y)
  have hYt : (0 : ℝ) < ((Y - t : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < Y - t)
  have hsplit : ∑ u ∈ Ico (0 : ℤ) Y, f u = ∑ u ∈ Ico (0 : ℤ) ((Y - t : ℕ) : ℤ), f u +
      ∑ u ∈ Ico ((Y - t : ℕ) : ℤ) Y, f u := by
    rw [← sum_union (Ico_disjoint_Ico_consecutive _ _ _),
      Ico_union_Ico_eq_Ico (by positivity) (by push_cast; omega)]
  have hcard : ((Ico ((Y - t : ℕ) : ℤ) Y).card : ℝ) = t := by
    rw [Int.card_Ico]
    have : (Y : ℤ) - ((Y - t : ℕ) : ℤ) = t := by push_cast [Nat.cast_sub ht.le]; ring
    rw [this, Int.toNat_natCast]
  have hR : ‖∑ u ∈ Ico ((Y - t : ℕ) : ℤ) Y, f u‖ ≤ t := by
    refine (norm_sum_le _ _).trans ?_
    refine (sum_le_sum (fun u _ => hf u)).trans ?_
    rw [sum_const, nsmul_eq_mul, mul_one, hcard]
  have hA : ‖∑ u ∈ Ico (0 : ℤ) ((Y - t : ℕ) : ℤ), f u‖ = ((Y - t : ℕ) : ℝ) * ‖avg (Y - t) f‖ := by
    unfold avg
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    field_simp
  have e1 : ‖avg Y f‖ = (Y : ℝ)⁻¹ * ‖∑ u ∈ Ico (0 : ℤ) Y, f u‖ := by
    unfold avg; rw [norm_mul, norm_inv, Complex.norm_natCast]
  rw [e1, hsplit]
  have h2 : ‖∑ u ∈ Ico (0 : ℤ) ((Y - t : ℕ) : ℤ), f u + ∑ u ∈ Ico ((Y - t : ℕ) : ℤ) Y, f u‖
      ≤ ((Y - t : ℕ) : ℝ) * ‖avg (Y - t) f‖ + t := by
    rw [← hA]; exact (norm_add_le _ _).trans (add_le_add le_rfl hR)
  have h3 : ((Y - t : ℕ) : ℝ) ≤ Y := by exact_mod_cast Nat.sub_le Y t
  have h4 : 0 ≤ ‖avg (Y - t) f‖ := norm_nonneg _
  calc (Y : ℝ)⁻¹ * ‖∑ u ∈ Ico (0 : ℤ) ((Y - t : ℕ) : ℤ), f u + ∑ u ∈ Ico ((Y - t : ℕ) : ℤ) Y, f u‖
      ≤ (Y : ℝ)⁻¹ * (((Y - t : ℕ) : ℝ) * ‖avg (Y - t) f‖ + t) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ ≤ (Y : ℝ)⁻¹ * ((Y : ℝ) * ‖avg (Y - t) f‖ + t) := by gcongr
    _ = ‖avg (Y - t) f‖ + t / Y := by field_simp

/-- the cube at `y` only sees the vertices `y + ∑_{S} h`. -/
lemma cube_agree (K : ℕ) (h : Fin K → ℤ) (φ ψ : ℤ → ℂ) (y : ℤ)
    (hag : ∀ S : Fin K → Bool,
      φ (y + ∑ i, if S i then h i else 0) = ψ (y + ∑ i, if S i then h i else 0)) :
    cubeK K h φ y = cubeK K h ψ y := by
  rw [H4.Int.claim_block_deletion_cube_closed, H4.Int.claim_block_deletion_cube_closed]
  exact prod_congr rfl (fun S _ => by rw [hag S])

/-- the `y < Y` whose shifted vertex `y + v` is negative or bad. -/
lemma card_vertex_bad (Y R : ℕ) (v : ℤ) (hv : |v| ≤ R) (Bad : ℕ → Prop) [DecidablePred Bad] :
    (((Ico (0 : ℤ) Y).filter (fun y => y + v < 0 ∨ Bad (y + v).toNat)).card : ℝ)
      ≤ R + (((range (Y + R)).filter Bad).card : ℝ) := by
  have hsub : (Ico (0 : ℤ) Y).filter (fun y => y + v < 0 ∨ Bad (y + v).toNat) ⊆
      Ico (0 : ℤ) R ∪ ((range (Y + R)).filter Bad).image (fun n : ℕ => (n : ℤ) - v) := by
    intro y hy
    rw [mem_filter, mem_Ico] at hy
    rw [mem_union, mem_Ico, mem_image]
    rw [abs_le] at hv
    by_cases hneg : y + v < 0
    · left; constructor <;> omega
    · right
      have hB := hy.2.resolve_left hneg
      refine ⟨(y + v).toNat, ?_, by omega⟩
      rw [mem_filter, mem_range]
      exact ⟨by omega, hB⟩
  have h1 := card_le_card hsub
  have h2 := card_union_le (Ico (0 : ℤ) R) (((range (Y + R)).filter Bad).image (fun n : ℕ => (n : ℤ) - v))
  have h3 := card_image_le (s := (range (Y + R)).filter Bad) (f := fun n : ℕ => (n : ℤ) - v)
  have h4 : (Ico (0 : ℤ) R).card = R := by simp
  have : ((Ico (0 : ℤ) Y).filter (fun y => y + v < 0 ∨ Bad (y + v).toNat)).card ≤
      R + ((range (Y + R)).filter Bad).card := by omega
  exact_mod_cast this

/-- **replacement off a bad set**. -/
theorem cube_replace (Y : ℕ) (hY : 1 ≤ Y) (K : ℕ) (h : Fin K → ℤ) (R : ℕ)
    (hR : ∀ S : Fin K → Bool, |∑ i, if S i then h i else 0| ≤ R)
    (φ ψ : ℤ → ℂ) (hφ : ∀ u, ‖φ u‖ ≤ 1) (hψ : ∀ u, ‖ψ u‖ ≤ 1) (Bad : ℕ → Prop)
    [DecidablePred Bad] (hag : ∀ u : ℤ, 0 ≤ u → ¬ Bad u.toNat → φ u = ψ u) :
    ‖avg Y (cubeK K h φ)‖ ≤ ‖avg Y (cubeK K h ψ)‖ +
      2 * 2 ^ K * ((R : ℝ) + (((range (Y + R)).filter Bad).card : ℝ)) / Y := by
  classical
  have hYr : (0 : ℝ) < Y := by exact_mod_cast hY
  set v : (Fin K → Bool) → ℤ := fun S => ∑ i, if S i then h i else 0 with hv
  set Pd : ℤ → Prop := fun y => ∃ S, y + v S < 0 ∨ Bad (y + v S).toNat with hPd
  have hoff : ∀ y, ¬ Pd y → cubeK K h φ y = cubeK K h ψ y := by
    intro y hy
    refine cube_agree K h φ ψ y (fun S => ?_)
    have h1 : ¬ (y + v S < 0 ∨ Bad (y + v S).toNat) := fun hh => hy ⟨S, hh⟩
    push_neg at h1
    exact hag _ (by have := h1.1; simpa [hv] using this) (by simpa [hv] using h1.2)
  have hdiff : avg Y (cubeK K h φ) - avg Y (cubeK K h ψ) =
      (Y : ℂ)⁻¹ * ∑ y ∈ Ico (0 : ℤ) Y, (cubeK K h φ y - cubeK K h ψ y) := by
    unfold avg; rw [sum_sub_distrib]; ring
  have hpt : ∀ y ∈ Ico (0 : ℤ) Y, ‖cubeK K h φ y - cubeK K h ψ y‖ ≤ if Pd y then 2 else 0 := by
    intro y _
    split_ifs with hp
    · refine (norm_sub_le _ _).trans ?_
      have := cube_norm_le K h φ hφ y
      have := cube_norm_le K h ψ hψ y
      linarith
    · rw [hoff y hp, sub_self, norm_zero]
  have hsum : ‖∑ y ∈ Ico (0 : ℤ) Y, (cubeK K h φ y - cubeK K h ψ y)‖ ≤
      2 * (((Ico (0 : ℤ) Y).filter Pd).card : ℝ) := by
    refine (norm_sum_le _ _).trans ((sum_le_sum hpt).trans ?_)
    rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul]; ring_nf; rfl
  have hcard : (((Ico (0 : ℤ) Y).filter Pd).card : ℝ) ≤
      2 ^ K * ((R : ℝ) + (((range (Y + R)).filter Bad).card : ℝ)) := by
    have hsub : (Ico (0 : ℤ) Y).filter Pd ⊆ (univ : Finset (Fin K → Bool)).biUnion
        (fun S => (Ico (0 : ℤ) Y).filter (fun y => y + v S < 0 ∨ Bad (y + v S).toNat)) := by
      intro y hy
      rw [mem_filter] at hy
      obtain ⟨S, hS⟩ := hy.2
      rw [mem_biUnion]
      exact ⟨S, mem_univ _, mem_filter.mpr ⟨hy.1, hS⟩⟩
    have h1 := (card_le_card hsub).trans card_biUnion_le
    have h2 : (((Ico (0 : ℤ) Y).filter Pd).card : ℝ) ≤ ∑ S : Fin K → Bool,
        (((Ico (0 : ℤ) Y).filter (fun y => y + v S < 0 ∨ Bad (y + v S).toNat)).card : ℝ) := by
      exact_mod_cast h1
    refine h2.trans ?_
    refine (sum_le_sum (fun S _ => card_vertex_bad Y R (v S) (hR S) Bad)).trans ?_
    rw [sum_const, card_univ, nsmul_eq_mul]
    simp
  have e1 : ‖avg Y (cubeK K h φ)‖ ≤ ‖avg Y (cubeK K h ψ)‖ +
      ‖avg Y (cubeK K h φ) - avg Y (cubeK K h ψ)‖ := by
    have := norm_add_le (avg Y (cubeK K h ψ)) (avg Y (cubeK K h φ) - avg Y (cubeK K h ψ))
    simpa using this
  refine e1.trans (add_le_add le_rfl ?_)
  rw [hdiff, norm_mul, norm_inv, Complex.norm_natCast]
  calc (Y : ℝ)⁻¹ * ‖∑ y ∈ Ico (0 : ℤ) Y, (cubeK K h φ y - cubeK K h ψ y)‖
      ≤ (Y : ℝ)⁻¹ * (2 * (2 ^ K * ((R : ℝ) + (((range (Y + R)).filter Bad).card : ℝ)))) := by
        refine mul_le_mul_of_nonneg_left (hsum.trans ?_) (by positivity)
        linarith
    _ = _ := by field_simp

/-- **runs split** of a window average. -/
theorem avg_runs (Y H : ℕ) (hH : 1 ≤ H) (hHY : H ≤ Y) (c : ℤ → ℂ) (hc : ∀ u, ‖c u‖ ≤ 1) :
    ‖avg Y c‖ ≤ (H : ℝ) / Y * ∑ m ∈ range (Y / H), ‖avg H (fun u => c (m * H + u))‖ + H / Y := by
  have hY : 1 ≤ Y := le_trans hH hHY
  have hYr : (0 : ℝ) < Y := by exact_mod_cast hY
  have hHr : (0 : ℝ) < H := by exact_mod_cast hH
  set M := Y / H with hM
  have hMH : M * H ≤ Y := Nat.div_mul_le_self Y H
  have hrem : Y - M * H < H := by
    have h1 := Nat.mod_add_div Y H
    have h2 := Nat.mod_lt Y (by omega : 0 < H)
    rw [← hM] at h1
    have : M * H = H * M := Nat.mul_comm _ _
    omega
  set f : ℕ → ℂ := fun n => c n with hf
  have hsum : ∑ u ∈ Ico (0 : ℤ) Y, c u = ∑ m ∈ range M, ∑ y ∈ range H, f (0 + m * H + y) +
      ∑ n ∈ Ico (M * H) Y, f n := by
    rw [Ico_sum_eq_range, ← sum_range_add_sum_Ico _ hMH, range_eq_Ico,
      show M * H = 0 + M * H by ring, PL.runs_split f 0 H M]
  have hrun : ∀ m, ∑ y ∈ range H, f (0 + m * H + y) = (H : ℂ) * avg H (fun u => c (m * H + u)) := by
    intro m
    unfold avg
    rw [Ico_sum_eq_range]
    have hH0 : (H : ℂ) ≠ 0 := by exact_mod_cast (by omega : H ≠ 0)
    rw [← mul_assoc, mul_inv_cancel₀ hH0, one_mul]
    refine sum_congr rfl (fun y _ => ?_)
    simp only [hf]; push_cast; ring_nf
  have hR : ‖∑ n ∈ Ico (M * H) Y, f n‖ ≤ H := by
    refine (norm_sum_le _ _).trans ?_
    refine (sum_le_sum (fun n _ => (show ‖f n‖ ≤ 1 from hc (n : ℤ)))).trans ?_
    rw [sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
    exact_mod_cast hrem.le
  have e1 : ‖avg Y c‖ = (Y : ℝ)⁻¹ * ‖∑ u ∈ Ico (0 : ℤ) Y, c u‖ := by
    unfold avg; rw [norm_mul, norm_inv, Complex.norm_natCast]
  rw [e1, hsum]
  simp_rw [hrun]
  have h2 : ‖∑ m ∈ range M, (H : ℂ) * avg H (fun u => c (m * H + u)) + ∑ n ∈ Ico (M * H) Y, f n‖
      ≤ (H : ℝ) * ∑ m ∈ range M, ‖avg H (fun u => c (m * H + u))‖ + H := by
    refine (norm_add_le _ _).trans (add_le_add ?_ hR)
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    rw [mul_sum]
    refine sum_congr rfl (fun m _ => ?_)
    rw [norm_mul, Complex.norm_natCast]
  calc (Y : ℝ)⁻¹ * ‖∑ m ∈ range M, (H : ℂ) * avg H (fun u => c (m * H + u)) + ∑ n ∈ Ico (M * H) Y, f n‖
      ≤ (Y : ℝ)⁻¹ * ((H : ℝ) * ∑ m ∈ range M, ‖avg H (fun u => c (m * H + u))‖ + H) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by field_simp

/-- vertex offsets of a direction vector with `|h i| ≤ s`. -/
lemma vertex_le (K : ℕ) (h : Fin K → ℤ) (s : ℕ) (hh : ∀ i, |h i| ≤ s) (S : Fin K → Bool) :
    |∑ i, (if S i then h i else 0)| ≤ ((K * s : ℕ) : ℤ) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i, |(if S i then h i else 0)| ≤ ∑ _i : Fin K, (s : ℤ) := by
        refine sum_le_sum (fun i _ => ?_)
        split_ifs
        · exact hh i
        · rw [abs_zero]; positivity
    _ = ((K * s : ℕ) : ℤ) := by simp

/-- `locCube ≥ 0`. -/
lemma locCube_nonneg (q : ℕ) (A : ℤ → ℂ) (Y J : ℕ) : 0 ≤ PureDigitCube.locCube q A Y J := by
  unfold PureDigitCube.locCube
  refine sum_nonneg (fun s _ => mul_nonneg (prod_nonneg (fun j _ => ?_)) (norm_nonneg _))
  unfold PureDigitCube.fejerWeight
  split_ifs with h
  · have : |((s j : ℤ) : ℝ)| ≤ (J : ℝ) := by
      have : ((|s j| : ℤ) : ℝ) ≤ ((J : ℤ) : ℝ) := by exact_mod_cast h.le
      push_cast at this; exact this
    exact div_nonneg (by linarith) (by positivity)
  · exact le_rfl

lemma win_norm (F : ℕ → ℂ) (hF : ∀ x, ‖F x‖ ≤ 1) (a Y : ℕ) (y : ℤ) :
    ‖PureDigitCube.win F a Y y‖ ≤ 1 := by
  unfold PureDigitCube.win; split_ifs
  · exact hF _
  · simp

/-- `locCube ≤ 1` for a window of a bounded function. -/
lemma locCube_le_one (q : ℕ) (F : ℕ → ℂ) (hF : ∀ x, ‖F x‖ ≤ 1) (a Y J : ℕ) (hY : 1 ≤ Y)
    (hJ : 1 ≤ J) : PureDigitCube.locCube q (PureDigitCube.win F a Y) Y J ≤ 1 := by
  rw [locCube_eq_E q _ Y J hJ]
  have hJr : (0 : ℝ) < J := by exact_mod_cast hJ
  refine E_le_one _ _ (fun _ _ => by positivity) (fun i => ?_) _
    (fun h => cube_avg_le Y hY q h _ (win_norm F hF a Y))
  rw [sum_const, Int.card_Ico]; simp only [sub_zero, Int.toNat_natCast, nsmul_eq_mul]; field_simp

/-- **`locCube` from the runs**. -/
theorem locCube_runs (q : ℕ) (F : ℕ → ℂ) (hF : ∀ x, ‖F x‖ ≤ 1) (a Y H J : ℕ) (hH : 1 ≤ H)
    (hHY : H ≤ Y) (hJ : 1 ≤ J) (B : ℝ) (hB : 0 ≤ B)
    (hrun : ∀ m, (m + 1) * H ≤ Y → EE (fun _ : Fin q => Ico (0 : ℤ) J) (fun _ _ => (J : ℝ)⁻¹)
      (fun h => ‖avg H (cubeK q h (fun u : ℤ => F (a + m * H + u.toNat)))‖) ≤ B) :
    PureDigitCube.locCube q (PureDigitCube.win F a Y) Y J ≤
      B + 4 * 2 ^ q * ((q * J : ℕ) : ℝ) / H + H / Y := by
  classical
  have hY : 1 ≤ Y := le_trans hH hHY
  have hYr : (0 : ℝ) < Y := by exact_mod_cast hY
  have hHr : (0 : ℝ) < H := by exact_mod_cast hH
  have hJr : (0 : ℝ) < J := by exact_mod_cast hJ
  set A := PureDigitCube.win F a Y with hA
  have hAn : ∀ u, ‖A u‖ ≤ 1 := win_norm F hF a Y
  set G : ℕ → ℤ → ℂ := fun m u => F (a + m * H + u.toNat) with hG
  have hGn : ∀ m u, ‖G m u‖ ≤ 1 := fun m u => hF _
  set err : ℝ := 4 * 2 ^ q * ((q * J : ℕ) : ℝ) / H with herr
  have herr0 : 0 ≤ err := by positivity
  set T : Fin q → Finset ℤ := fun _ => Ico (0 : ℤ) J with hT
  set π : Fin q → ℤ → ℝ := fun _ _ => (J : ℝ)⁻¹ with hπ
  have h0 : ∀ i t, 0 ≤ π i t := fun _ _ => by positivity
  have h1 : ∀ i, ∑ t ∈ T i, π i t = 1 := by
    intro i; simp only [hT, hπ]
    rw [sum_const, Int.card_Ico]; simp only [sub_zero, Int.toNat_natCast, nsmul_eq_mul]; field_simp
  rw [locCube_eq_E q A Y J hJ]
  -- pointwise in the direction vector
  have hpt : ∀ τ ∈ Fintype.piFinset T, ∀ τ' ∈ Fintype.piFinset T,
      ‖avg Y (cubeK q (τ - τ') A)‖ ≤
        (H : ℝ) / Y * ∑ m ∈ range (Y / H), (‖avg H (cubeK q (τ - τ') (G m))‖ + err) + H / Y := by
    intro τ hτ τ' hτ'
    rw [Fintype.mem_piFinset] at hτ hτ'
    have hh : ∀ i, |(τ - τ') i| ≤ (J : ℕ) := by
      intro i
      have a1 := hτ i; have a2 := hτ' i
      simp only [hT, mem_Ico] at a1 a2
      rw [Pi.sub_apply, abs_le]; constructor <;> push_cast <;> omega
    have hR := vertex_le q (τ - τ') J hh
    refine (avg_runs Y H hH hHY _ (cube_norm_le q _ A hAn)).trans (add_le_add ?_ le_rfl)
    refine mul_le_mul_of_nonneg_left (sum_le_sum (fun m hm => ?_)) (by positivity)
    rw [mem_range] at hm
    have hmH : (m + 1) * H ≤ Y := by
      have : (m + 1) * H ≤ Y / H * H := Nat.mul_le_mul_right _ hm
      exact le_trans this (Nat.div_mul_le_self Y H)
    have hshift : (fun u => cubeK q (τ - τ') A ((m : ℤ) * H + u)) =
        cubeK q (τ - τ') (fun u => A (u + (m * H : ℤ))) := by
      rw [cube_shift]; funext u; rw [add_comm]
    have e0 : (fun u => cubeK q (τ - τ') A (((m : ℕ) : ℤ) * ((H : ℕ) : ℤ) + u)) =
        (fun u => cubeK q (τ - τ') A ((m : ℤ) * H + u)) := rfl
    rw [e0, hshift]
    have hrep := cube_replace H hH q (τ - τ') (q * J) hR (fun u => A (u + (m * H : ℤ))) (G m)
      (fun u => hAn _) (hGn m) (fun n => Y ≤ m * H + n) ?_
    · refine hrep.trans (add_le_add le_rfl ?_)
      have hc : (((range (H + q * J)).filter (fun n => Y ≤ m * H + n)).card : ℝ) ≤ ((q * J : ℕ) : ℝ) := by
        have hs : (range (H + q * J)).filter (fun n => Y ≤ m * H + n) ⊆ Ico H (H + q * J) := by
          intro n hn
          rw [mem_filter, mem_range] at hn
          rw [mem_Ico]
          have : m * H + H = (m + 1) * H := by ring
          omega
        have := card_le_card hs
        rw [Nat.card_Ico] at this
        exact_mod_cast (by omega : ((range (H + q * J)).filter (fun n => Y ≤ m * H + n)).card ≤ q * J)
      rw [herr]
      have : 2 * 2 ^ q * (((q * J : ℕ) : ℝ) + (((range (H + q * J)).filter
          (fun n => Y ≤ m * H + n)).card : ℝ)) / H ≤ 2 * 2 ^ q * (((q * J : ℕ) : ℝ) +
            ((q * J : ℕ) : ℝ)) / H := by gcongr
      refine this.trans (le_of_eq ?_)
      ring
    · intro u hu hb
      simp only [not_le] at hb
      simp only [hA, hG, PureDigitCube.win]
      have hlt : u + (m * H : ℤ) < Y := by
        have : ((m * H + u.toNat : ℕ) : ℤ) < Y := by exact_mod_cast hb
        push_cast at this; omega
      rw [if_pos ⟨by positivity, hlt⟩]
      congr 1
      have : (u + (m * H : ℤ)).toNat = m * H + u.toNat := by omega
      rw [this]; ring
  have hE := H4.Int.claim_block_deletion_E_mono T π h0 (fun h => ‖avg Y (cubeK q h A)‖)
    (fun h => (H : ℝ) / Y * ∑ m ∈ range (Y / H), (‖avg H (cubeK q h (G m))‖ + err) + H / Y) hpt
  refine hE.trans ?_
  rw [H4.Int.claim_block_deletion_E_const T π h1, E_smul, E_sum]
  simp_rw [H4.Int.claim_block_deletion_E_const T π h1]
  have hm : ∑ m ∈ range (Y / H), (EE T π (fun h => ‖avg H (cubeK q h (G m))‖) + err) ≤
      (Y / H : ℕ) * (B + err) := by
    have : ∀ m ∈ range (Y / H), EE T π (fun h => ‖avg H (cubeK q h (G m))‖) + err ≤ B + err := by
      intro m hm
      rw [mem_range] at hm
      have hmH : (m + 1) * H ≤ Y := by
        have : (m + 1) * H ≤ Y / H * H := Nat.mul_le_mul_right _ hm
        exact le_trans this (Nat.div_mul_le_self Y H)
      have := hrun m hmH
      simp only [hG] at this ⊢
      linarith
    refine (sum_le_sum this).trans (le_of_eq ?_)
    rw [sum_const, card_range, nsmul_eq_mul]
  have hMH : ((Y / H : ℕ) : ℝ) * H ≤ Y := by exact_mod_cast Nat.div_mul_le_self Y H
  have hBe : 0 ≤ B + err := by linarith
  calc (H : ℝ) / Y * ∑ m ∈ range (Y / H), (EE T π (fun h => ‖avg H (cubeK q h (G m))‖) + err) + H / Y
      ≤ (H : ℝ) / Y * ((Y / H : ℕ) * (B + err)) + H / Y := by gcongr
    _ ≤ (B + err) + H / Y := by
        have : (H : ℝ) / Y * ((Y / H : ℕ) * (B + err)) = (((Y / H : ℕ) : ℝ) * H / Y) * (B + err) := by ring
        rw [this]
        have h3 : ((Y / H : ℕ) : ℝ) * H / Y ≤ 1 := by rw [div_le_one hYr]; exact hMH
        have := mul_le_mul_of_nonneg_right h3 hBe
        linarith
    _ = _ := by rw [herr]

end H4P.HL.UR.DC.NR1

#print axioms H4P.HL.UR.DC.NR1.avg_trunc
#print axioms H4P.HL.UR.DC.NR1.cube_replace
#print axioms H4P.HL.UR.DC.NR1.avg_runs
#print axioms H4P.HL.UR.DC.NR1.locCube_runs
#print axioms H4P.HL.UR.DC.NR1.locCube_le_one
