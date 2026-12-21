import Mathlib

/-!
# N3.6 part 3: counting zeros in unit blocks

If at most `M` ordinates lie in every `[k,k+1)`, then `Σ_{j'} e^{-(γ_j-γ_j')²/4} ≤ M·Cκ` with the
absolute constant `Cκ = e^{1/4} Σ_{d∈ℤ} e^{-d²/8}`; `#{|γ_j| ≤ H} ≤ (2H+3) M`;
`Σ_{|γ_j|>H} γ_j^{-2} ≤ 6 M / H` for `H ≥ 1`.
-/

open Finset

namespace N36

theorem summable_gauss8 : Summable fun d : ℤ => Real.exp (-((d : ℝ) ^ 2) / 8) := by
  have hnat : Summable fun n : ℕ => Real.exp (-((n : ℝ) ^ 2) / 8) := by
    refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun n => ?_)
      (summable_geometric_of_lt_one (r := Real.exp (-1 / 8)) (Real.exp_pos _).le
        (by have := Real.exp_lt_exp.mpr (show (-1 / 8 : ℝ) < 0 by norm_num); simpa using this))
    rw [← Real.exp_natCast_mul]
    apply Real.exp_le_exp.mpr
    have : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
      rcases Nat.eq_zero_or_pos n with h | h
      · simp [h]
      · have : (1 : ℝ) ≤ n := by exact_mod_cast h
        nlinarith
    nlinarith
  refine Summable.of_nat_of_neg hnat ?_
  simpa using hnat

/-- the constant. -/
noncomputable def Ckap : ℝ := Real.exp (1 / 4) * ∑' d : ℤ, Real.exp (-((d : ℝ) ^ 2) / 8)

theorem Ckap_nonneg : 0 ≤ Ckap :=
  mul_nonneg (Real.exp_pos _).le (tsum_nonneg fun _ => (Real.exp_pos _).le)

theorem kernel_block (x y : ℝ) :
    Real.exp (-(x - y) ^ 2 / 4) ≤
      Real.exp (1 / 4) * Real.exp (-(((⌊x⌋ - ⌊y⌋ : ℤ) : ℝ)) ^ 2 / 8) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h1 : (⌊x⌋ : ℝ) ≤ x := Int.floor_le x
  have h2 : x < ⌊x⌋ + 1 := Int.lt_floor_add_one x
  have h3 : (⌊y⌋ : ℝ) ≤ y := Int.floor_le y
  have h4 : y < ⌊y⌋ + 1 := Int.lt_floor_add_one y
  push_cast
  set d : ℝ := (⌊x⌋ : ℝ) - ⌊y⌋ with hd
  -- |x - y| ≥ |d| - 1, so (x-y)^2 ≥ d^2/2 - 1
  have key : d ^ 2 / 2 - 1 ≤ (x - y) ^ 2 := by
    have hlo : d - 1 < x - y := by linarith
    have hhi : x - y < d + 1 := by linarith
    nlinarith [sq_nonneg (x - y - d), sq_nonneg (x - y), sq_nonneg (d - 2 * (x - y))]
  nlinarith

set_option maxHeartbeats 800000 in
theorem sum_kernel_le {ι : Type*} [Fintype ι] (γ : ι → ℝ) (M : ℝ)
    (hZ : ∀ k : ℤ, ((Finset.univ.filter fun j => ⌊γ j⌋ = k).card : ℝ) ≤ M) (j : ι) :
    ∑ j', Real.exp (-(γ j - γ j') ^ 2 / 4) ≤ M * Ckap := by
  classical
  set g : ℤ → ℝ := fun k => Real.exp (1 / 4) * Real.exp (-(((⌊γ j⌋ - k : ℤ) : ℝ)) ^ 2 / 8) with hg
  have hM : 0 ≤ M := le_trans (Nat.cast_nonneg _) (hZ 0)
  have h1 : ∑ j', Real.exp (-(γ j - γ j') ^ 2 / 4) ≤ ∑ j', g ⌊γ j'⌋ :=
    Finset.sum_le_sum fun j' _ => kernel_block _ _
  have h2 : ∑ j', g ⌊γ j'⌋ =
      ∑ k ∈ (Finset.univ : Finset ι).image (fun j' => ⌊γ j'⌋),
        ((Finset.univ.filter fun j' => ⌊γ j'⌋ = k).card : ℝ) * g k := by
    rw [Finset.sum_comp]
    simp [nsmul_eq_mul]
  have hgs : Summable g := by
    have : Summable fun k : ℤ => Real.exp (-(((⌊γ j⌋ - k : ℤ) : ℝ)) ^ 2 / 8) := by
      have := (Equiv.subLeft (⌊γ j⌋)).summable_iff.mpr summable_gauss8
      simpa [Function.comp_def] using this
    exact this.mul_left _
  have hg0 : ∀ k, 0 ≤ g k := fun k => by positivity
  have h3 : ∑ k ∈ (Finset.univ : Finset ι).image (fun j' => ⌊γ j'⌋),
      ((Finset.univ.filter fun j' => ⌊γ j'⌋ = k).card : ℝ) * g k
      ≤ ∑ k ∈ (Finset.univ : Finset ι).image (fun j' => ⌊γ j'⌋), M * g k :=
    Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hZ k) (hg0 k)
  have h4 : ∑ k ∈ (Finset.univ : Finset ι).image (fun j' => ⌊γ j'⌋), g k ≤ ∑' k, g k :=
    hgs.sum_le_tsum _ fun k _ => hg0 k
  have h5 : ∑' k, g k = Ckap := by
    have e := (Equiv.subLeft (⌊γ j⌋)).tsum_eq (fun d : ℤ => Real.exp (-((d : ℝ) ^ 2) / 8))
    simp only [Equiv.subLeft_apply] at e
    rw [hg, tsum_mul_left, Ckap, e]
  calc _ ≤ _ := h1
    _ = _ := h2
    _ ≤ _ := h3
    _ = M * ∑ k ∈ (Finset.univ : Finset ι).image (fun j' => ⌊γ j'⌋), g k := by rw [Finset.mul_sum]
    _ ≤ M * Ckap := by rw [← h5]; exact mul_le_mul_of_nonneg_left h4 hM

theorem card_low_le {ι : Type*} [Fintype ι] (γ : ι → ℝ) (M : ℝ)
    (hZ : ∀ k : ℤ, ((Finset.univ.filter fun j => ⌊γ j⌋ = k).card : ℝ) ≤ M) (H : ℝ) (hH : 0 ≤ H) :
    ((Finset.univ.filter fun j => |γ j| ≤ H).card : ℝ) ≤ (2 * H + 4) * M := by
  classical
  have hM : 0 ≤ M := le_trans (Nat.cast_nonneg _) (hZ 0)
  set s : Finset ι := Finset.univ.filter fun j => |γ j| ≤ H with hs
  set t : Finset ℤ := Finset.Icc (-⌈H⌉ - 1) ⌈H⌉ with ht
  have hmaps : ∀ j ∈ s, ⌊γ j⌋ ∈ t := by
    intro j hj
    have h := (Finset.mem_filter.mp hj).2
    have h1 : γ j ≤ H := (le_abs_self _).trans h
    have h2 : -H ≤ γ j := by linarith [neg_abs_le (γ j)]
    rw [ht, Finset.mem_Icc]
    constructor
    · have : (-(⌈H⌉ : ℝ) - 1) ≤ ⌊γ j⌋ := by
        have := Int.le_ceil H
        have := Int.lt_floor_add_one (γ j)
        linarith
      exact_mod_cast this
    · have : (⌊γ j⌋ : ℝ) ≤ ⌈H⌉ := by
        have := Int.floor_le (γ j)
        have := Int.le_ceil H
        linarith
      exact_mod_cast this
  have hcard := Finset.card_eq_sum_card_fiberwise hmaps
  have hle : ∀ k ∈ t, ((s.filter fun j => ⌊γ j⌋ = k).card : ℝ) ≤ M := by
    intro k _
    refine le_trans ?_ (hZ k)
    exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ s))
  have h1 : (s.card : ℝ) ≤ (t.card : ℝ) * M := by
    rw [hcard]; push_cast
    calc ∑ k ∈ t, ((s.filter fun j => ⌊γ j⌋ = k).card : ℝ) ≤ ∑ k ∈ t, M := Finset.sum_le_sum hle
      _ = (t.card : ℝ) * M := by simp
  have h2 : (t.card : ℝ) ≤ 2 * H + 4 := by
    rw [ht, Int.card_Icc]
    have hc : (⌈H⌉ : ℝ) < H + 1 := Int.ceil_lt_add_one H
    have : ((⌈H⌉ + 1 - (-⌈H⌉ - 1)).toNat : ℝ) = 2 * (⌈H⌉ : ℝ) + 2 := by
      have hnn : 0 ≤ ⌈H⌉ + 1 - (-⌈H⌉ - 1) := by
        have : 0 ≤ ⌈H⌉ := Int.ceil_nonneg hH
        omega
      have := Int.toNat_of_nonneg hnn
      have h3 : (((⌈H⌉ + 1 - (-⌈H⌉ - 1)).toNat : ℤ) : ℝ) = ((⌈H⌉ + 1 - (-⌈H⌉ - 1) : ℤ) : ℝ) := by
        rw [this]
      push_cast at h3 ⊢
      linarith
    rw [this]; linarith
  calc _ ≤ _ := h1
    _ ≤ (2 * H + 4) * M := mul_le_mul_of_nonneg_right h2 hM

/-- telescoping: `Σ_{k∈[-N,N]} (H+|k|)^{-2} ≤ H^{-2} + 2/H`. -/
theorem sum_Icc_inv_sq (H : ℝ) (hH : 1 ≤ H) (N : ℕ) :
    ∑ k ∈ Finset.Icc (-(N : ℤ)) N, 1 / (H + |(k : ℝ)|) ^ 2 ≤ 1 / H ^ 2 + 2 / H - 2 / (H + N) := by
  induction N with
  | zero => simp
  | succ n ih =>
    have hs : Finset.Icc (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ) =
        insert (-((n + 1 : ℕ) : ℤ)) (insert ((n + 1 : ℕ) : ℤ) (Finset.Icc (-(n : ℤ)) n)) := by
      ext k; simp only [Finset.mem_insert, Finset.mem_Icc]; push_cast; omega
    rw [hs, Finset.sum_insert (by simp <;> omega), Finset.sum_insert (by simp <;> omega)]
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have e1 : |(((-((n + 1 : ℕ) : ℤ)) : ℤ) : ℝ)| = (n : ℝ) + 1 := by
      push_cast; rw [abs_neg, abs_of_nonneg (by positivity)]
    have e2 : |((((n + 1 : ℕ) : ℤ)) : ℝ)| = (n : ℝ) + 1 := by
      push_cast; rw [abs_of_nonneg (by positivity)]
    rw [e1, e2]
    have hx : 0 < H + n := by linarith
    have step : 1 / (H + ((n : ℝ) + 1)) ^ 2 ≤ 1 / (H + n) - 1 / (H + (n + 1)) := by
      rw [div_sub_div _ _ hx.ne' (by linarith), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    push_cast
    have : (1 : ℝ) / (H + (↑n + 1)) ^ 2 + (1 / (H + (↑n + 1)) ^ 2 + ∑ k ∈ Finset.Icc (-(n : ℤ)) n, 1 / (H + |(k : ℝ)|) ^ 2) ≤
        1 / (H) ^ 2 + 2 / H - 2 / (H + ((n : ℝ) + 1)) := by
      have e3 : 2 / (H + (n : ℝ)) - 2 / (H + (n + 1)) = 2 * (1 / (H + n) - 1 / (H + (n + 1))) := by ring
      have e4 : 2 / (H + (n : ℝ)) = 2 * (1 / (H + n)) := by ring
      have e5 : 2 / (H + ((n : ℝ) + 1)) = 2 * (1 / (H + (n + 1))) := by ring
      rw [e5]
      rw [e4] at ih
      linarith
    exact this

end N36
