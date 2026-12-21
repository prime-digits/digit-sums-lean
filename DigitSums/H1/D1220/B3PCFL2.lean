import DigitSums.H1.D1220.B3PCFWin
import DigitSums.H1.D1220.B3PCFejerParts

/-!
# D1220 / (b3): Q13198, the `ℓ²` bound of the third bullet of PCF-6

`Σ_{w in a range} min(L, 1/(2‖c w/M‖))² ≤ 6 (K + M) L` for `(c, M) = 1`, where the terms with
`M ∣ c w` are dropped (they are excluded in the paper by `(w, D) = 1`, `w ≤ W^♯`).
-/

namespace D1220.B3

open SpecB1B5
open scoped BigOperators Classical
open Finset

/-- The truncated geometric-sum majorant `min(L, 1/(2‖β‖))` at `β = c w / M`, `0` if `M ∣ c w`. -/
noncomputable def tailG (c : ℤ) (M L : ℕ) (w : ℕ) : ℝ :=
  if (M : ℤ) ∣ c * w then 0 else min (L : ℝ) (1 / (2 * d1 ((c : ℝ) * w / M)))

theorem tailG_nonneg (c : ℤ) (M L w : ℕ) : 0 ≤ tailG c M L w := by
  unfold tailG
  split_ifs
  · exact le_rfl
  · exact le_min (Nat.cast_nonneg _) (by have := d1_nonneg ((c : ℝ) * w / M); positivity)

theorem tailG_le (c : ℤ) (M L w : ℕ) (hM : 1 ≤ M) (hL : 1 ≤ L) :
    tailG c M L w ≤ ((min L M : ℕ) : ℝ) := by
  unfold tailG
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM
  split_ifs with h
  · exact Nat.cast_nonneg _
  · have hge := d1_ge_inv_of_not_dvd (c * w) M hM h
    push_cast at hge
    have hd : 0 < d1 ((c : ℝ) * w / M) := lt_of_lt_of_le (by positivity) hge
    rw [Nat.cast_min]
    refine le_min (min_le_left _ _) ((min_le_right _ _).trans ?_)
    rw [div_le_iff₀ (by positivity)]
    have : 1 ≤ M * d1 ((c : ℝ) * w / M) := by
      rw [one_div, inv_le_iff_one_le_mul₀ hMR] at hge
      linarith
    nlinarith

theorem tailG_mul_d1 (c : ℤ) (M L w : ℕ) (hM : 1 ≤ M) :
    d1 ((c : ℝ) * w / M) * tailG c M L w ≤ 1 / 2 := by
  unfold tailG
  split_ifs with h
  · simp
  · have hge := d1_ge_inv_of_not_dvd (c * w) M hM h
    push_cast at hge
    have hMR : (0 : ℝ) < M := by exact_mod_cast hM
    have hd : 0 < d1 ((c : ℝ) * w / M) := lt_of_lt_of_le (by positivity) hge
    calc d1 ((c : ℝ) * w / M) * min (L : ℝ) (1 / (2 * d1 ((c : ℝ) * w / M)))
        ≤ d1 ((c : ℝ) * w / M) * (1 / (2 * d1 ((c : ℝ) * w / M))) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hd.le
      _ = 1 / 2 := by field_simp

/-- **`ℓ²` jump sum (bullet 3 core).** `Σ_{w0 ≤ w < w0+K} tailG² ≤ 6 (K + M) L`. -/
theorem tailG_sq_sum (c : ℤ) (M : ℕ) (hM : 1 ≤ M) (hc : Nat.Coprime c.natAbs M) (L : ℕ)
    (hL : 1 ≤ L) (w0 K : ℕ) :
    ∑ w ∈ Finset.Ico w0 (w0 + K), tailG c M L w ^ 2 ≤ 6 * ((K : ℝ) + M) * L := by
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM
  have hB : (0 : ℝ) < ((min L M : ℕ) : ℝ) := by
    exact_mod_cast Nat.lt_min.2 ⟨hL, hM⟩
  have h := jump_range_sum c M hM hc w0 K (tailG c M L) _ hB (tailG_nonneg c M L)
    (fun w => tailG_le c M L w hM hL) (fun w => tailG_mul_d1 c M L w hM)
  refine h.trans ?_
  set B : ℝ := ((min L M : ℕ) : ℝ) with hBd
  have hBL : B ≤ L := by rw [hBd, Nat.cast_min]; exact min_le_left _ _
  have hBM : B ≤ M := by rw [hBd, Nat.cast_min]; exact min_le_right _ _
  have hB1 : 1 ≤ B := by
    rw [hBd]; exact_mod_cast Nat.le_min.2 ⟨hL, hM⟩
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have e1 : 4 * B ^ 2 + 2 * B * M ≤ 6 * L * M := by nlinarith
  calc ((K : ℝ) / M + 1) * (4 * B ^ 2 + 2 * B * M) ≤ ((K : ℝ) / M + 1) * (6 * L * M) :=
        mul_le_mul_of_nonneg_left e1 (by positivity)
    _ = 6 * ((K : ℝ) + M) * L := by field_simp

end D1220.B3
