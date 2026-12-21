import Mathlib

/-!
# H4P.SpecD5.LMS_Kernel — `lem:kernel` (Paper 4, app:lms), node N3.7

Pointwise kernel domination, verbatim from the paper's proof (it never uses maximality of `u`):
for an integer `U ≥ 2`, `η ∈ ℝ`, and `u = 2^k` with `2u ≤ U` and `u‖η‖ ≤ 1`,

  `K_U(ξ+η) ≤ 8π² (U/u)² ∑_{j ≤ k} K_{2^j}(ξ)`,   `K_U(ξ) = sin²(πUξ)/sin²(πξ)`.

`K_U` is the Fejér-type kernel, continuously extended by `U²` at integers (`Kd`).
No literature input. The window corollary (second claim of the lemma) is the separate
statement `KernelWindowCorollary` below (needs the Parseval identity of l.1235; not proved here).
-/

open Finset Real

namespace H4P.SpecD5.LMS

/-- distance to the nearest integer, `‖x‖`. -/
noncomputable def nd (x : ℝ) : ℝ := |x - round x|

/-- `K_U(ξ) = sin²(πUξ)/sin²(πξ)`, with value `U²` where `sin(πξ) = 0`. -/
noncomputable def Kd (U : ℕ) (ξ : ℝ) : ℝ :=
  if sin (π * ξ) = 0 then (U : ℝ) ^ 2 else sin (π * U * ξ) ^ 2 / sin (π * ξ) ^ 2

lemma nd_nonneg (x : ℝ) : 0 ≤ nd x := abs_nonneg _

lemma nd_le_half (x : ℝ) : nd x ≤ 1 / 2 := by
  unfold nd; exact abs_sub_round x

lemma nd_le_abs_sub (x : ℝ) (z : ℤ) : nd x ≤ |x - z| := round_le x z

lemma nd_add_le (x y : ℝ) : nd (x + y) ≤ nd x + nd y := by
  have h := nd_le_abs_sub (x + y) (round x + round y)
  calc nd (x + y) ≤ |x + y - ((round x + round y : ℤ) : ℝ)| := h
    _ = |(x - round x) + (y - round y)| := by push_cast; ring_nf
    _ ≤ nd x + nd y := abs_add_le _ _

lemma nd_sub_le (x y : ℝ) : nd x ≤ nd (x + y) + nd y := by
  have h := nd_le_abs_sub x (round (x + y) - round y)
  calc nd x ≤ |x - ((round (x + y) - round y : ℤ) : ℝ)| := h
    _ = |((x + y) - round (x + y)) + (-(y - round y))| := by push_cast; ring_nf
    _ ≤ nd (x + y) + nd y := by
      calc _ ≤ |(x + y) - round (x + y)| + |-(y - round y)| := abs_add_le _ _
        _ = _ := by rw [abs_neg]; rfl

lemma sin_sq_add_int (x : ℝ) (n : ℤ) : sin (x + n * π) ^ 2 = sin x ^ 2 := by
  rw [Real.sin_add_int_mul_pi, mul_pow, ← zpow_natCast, ← zpow_mul,
    Even.neg_one_zpow (⟨n, by ring⟩ : Even (n * ((2 : ℕ) : ℤ))), one_mul]

lemma sin_sq_pi_eq (x : ℝ) : sin (π * x) ^ 2 = sin (π * (x - round x)) ^ 2 := by
  have : π * x = π * (x - round x) + (round x : ℤ) * π := by ring
  rw [this, sin_sq_add_int]

lemma sin_sq_pi_nat_eq (n : ℕ) (x : ℝ) :
    sin (π * n * x) ^ 2 = sin (π * n * (x - round x)) ^ 2 := by
  have : π * n * x = π * n * (x - round x) + ((n * round x : ℤ) : ℝ) * π := by push_cast; ring
  rw [this, sin_sq_add_int]

lemma sin_pi_abs (t : ℝ) (ht : |t| ≤ 1) : sin (π * |t|) = |sin (π * t)| := by
  rcases le_total 0 t with h | h
  · have h1 : π * t ≤ π := by nlinarith [Real.pi_pos, abs_of_nonneg h]
    rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi
      (by positivity) h1)]
  · have h1 : -π ≤ π * t := by nlinarith [Real.pi_pos, abs_of_nonpos h]
    rw [abs_of_nonpos h, mul_neg, Real.sin_neg, abs_of_nonpos
      (Real.sin_nonpos_of_nonpos_of_neg_pi_le (by nlinarith [Real.pi_pos]) h1)]

lemma abs_sin_ge (t : ℝ) (ht : |t| ≤ 1 / 2) : 2 * |t| ≤ |sin (π * t)| := by
  have h0 : 0 ≤ π * |t| := by positivity
  have h1 : π * |t| ≤ π / 2 := by nlinarith [Real.pi_pos]
  have := Real.mul_le_sin h0 h1
  rw [sin_pi_abs t (by linarith)] at this
  have e : 2 / π * (π * |t|) = 2 * |t| := by field_simp
  linarith

lemma abs_sin_le' (t : ℝ) : |sin (π * t)| ≤ π * |t| := by
  have := Real.abs_sin_le_abs (x := π * t)
  rwa [abs_mul, abs_of_pos Real.pi_pos] at this

lemma abs_sin_nat_mul_le (n : ℕ) (θ : ℝ) : |sin (n * θ)| ≤ n * |sin θ| := by
  induction n with
  | zero => simp
  | succ n ih =>
    have : sin (((n + 1 : ℕ) : ℝ) * θ) = sin (n * θ) * cos θ + cos (n * θ) * sin θ := by
      rw [← Real.sin_add]; push_cast; ring_nf
    rw [this]
    calc |sin (n * θ) * cos θ + cos (n * θ) * sin θ|
        ≤ |sin (n * θ) * cos θ| + |cos (n * θ) * sin θ| := abs_add_le _ _
      _ ≤ |sin (n * θ)| + |sin θ| := by
          rw [abs_mul, abs_mul]
          gcongr
          · calc |sin (n*θ)| * |cos θ| ≤ |sin (n*θ)| * 1 :=
                mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)
              _ = _ := mul_one _
          · calc |cos (n*θ)| * |sin θ| ≤ 1 * |sin θ| :=
                mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (abs_nonneg _)
              _ = _ := one_mul _
      _ ≤ ((n + 1 : ℕ) : ℝ) * |sin θ| := by push_cast; nlinarith

lemma Kd_nonneg (U : ℕ) (ξ : ℝ) : 0 ≤ Kd U ξ := by
  unfold Kd; split_ifs <;> positivity

lemma sin_ne_zero_of_nd_pos {ζ : ℝ} (h : 0 < nd ζ) : sin (π * ζ) ≠ 0 := by
  intro h0
  have h1 := sin_sq_pi_eq ζ
  rw [h0] at h1
  have h2 := abs_sin_ge (ζ - round ζ) (nd_le_half ζ)
  have h3 : sin (π * (ζ - round ζ)) = 0 := by nlinarith [sq_nonneg (sin (π * (ζ - round ζ)))]
  rw [h3] at h2; simp at h2; unfold nd at h; linarith

lemma nd_eq_zero_of_sin {ζ : ℝ} (h : sin (π * ζ) = 0) : nd ζ = 0 := by
  by_contra hne
  exact sin_ne_zero_of_nd_pos (lt_of_le_of_ne (nd_nonneg ζ) (Ne.symm hne)) h

lemma sin_sq_lower (ζ : ℝ) : 4 * nd ζ ^ 2 ≤ sin (π * ζ) ^ 2 := by
  rw [sin_sq_pi_eq]
  have h := abs_sin_ge _ (nd_le_half ζ)
  unfold nd
  rw [← sq_abs (sin _)]
  nlinarith [abs_nonneg (ζ - round ζ), abs_nonneg (sin (π * (ζ - round ζ)))]

lemma sin_sq_upper (ζ : ℝ) : sin (π * ζ) ^ 2 ≤ π ^ 2 * nd ζ ^ 2 := by
  rw [sin_sq_pi_eq]
  have h := abs_sin_le' (ζ - round ζ)
  unfold nd
  rw [← sq_abs (sin _)]
  have : 0 ≤ |sin (π * (ζ - round ζ))| := abs_nonneg _
  nlinarith [abs_nonneg (ζ - round ζ), Real.pi_pos]

lemma Kd_le_sq (U : ℕ) (ζ : ℝ) : Kd U ζ ≤ (U : ℝ) ^ 2 := by
  unfold Kd
  split_ifs with h
  · exact le_rfl
  · rw [div_le_iff₀ (by positivity)]
    have := abs_sin_nat_mul_le U (π * ζ)
    have e : π * (U : ℝ) * ζ = U * (π * ζ) := by ring
    rw [e, ← sq_abs (sin _)]
    have h0 := abs_nonneg (sin (U * (π * ζ)))
    calc |sin (U * (π * ζ))| ^ 2 ≤ (U * |sin (π * ζ)|) ^ 2 := pow_le_pow_left₀ h0 this 2
      _ = _ := by rw [mul_pow, sq_abs]

lemma Kd_le_inv (U : ℕ) (ζ : ℝ) (h : 0 < nd ζ) : Kd U ζ ≤ 1 / (4 * nd ζ ^ 2) := by
  have hs := sin_ne_zero_of_nd_pos h
  unfold Kd; rw [if_neg hs]
  have hl := sin_sq_lower ζ
  have hp : 0 < 4 * nd ζ ^ 2 := by positivity
  calc sin (π * U * ζ) ^ 2 / sin (π * ζ) ^ 2 ≤ 1 / sin (π * ζ) ^ 2 := by
        gcongr; exact Real.sin_sq_le_one _
    _ ≤ 1 / (4 * nd ζ ^ 2) := one_div_le_one_div_of_le hp hl

lemma nd_pos_of_sin {ζ : ℝ} (h : sin (π * ζ) ≠ 0) : 0 < nd ζ := by
  rcases (nd_nonneg ζ).lt_or_eq with h1 | h1
  · exact h1
  · exfalso; apply h
    have := sin_sq_upper ζ
    rw [← h1] at this
    nlinarith [sq_nonneg (sin (π * ζ))]

/-- `K_{U₁}(ξ) ≥ 4U₁²/π²` when `U₁‖ξ‖ ≤ 1/2`. -/
lemma Kd_lower1 {U : ℕ} (hU : 1 ≤ U) (ξ : ℝ) (h : (U : ℝ) * nd ξ ≤ 1 / 2) :
    4 * (U : ℝ) ^ 2 / π ^ 2 ≤ Kd U ξ := by
  have hU' : (1 : ℝ) ≤ U := by exact_mod_cast hU
  unfold Kd
  split_ifs with h0
  · rw [div_le_iff₀ (by positivity)]
    have h4 : 4 ≤ π ^ 2 := by nlinarith [Real.pi_gt_three]
    nlinarith [mul_le_mul_of_nonneg_left h4 (sq_nonneg (U : ℝ))]
  · have hn := nd_pos_of_sin h0
    have hnum : 4 * (U : ℝ) ^ 2 * nd ξ ^ 2 ≤ sin (π * U * ξ) ^ 2 := by
      rw [sin_sq_pi_nat_eq]
      have ht : |(U : ℝ) * (ξ - round ξ)| ≤ 1 / 2 := by
        rw [abs_mul, Nat.abs_cast]; unfold nd at h; exact h
      have := abs_sin_ge _ ht
      have e : π * (U : ℝ) * (ξ - round ξ) = π * ((U : ℝ) * (ξ - round ξ)) := by ring
      rw [e, ← sq_abs (sin _)]
      have h2 : 0 ≤ 2 * |(U : ℝ) * (ξ - round ξ)| := by positivity
      have h3 : 2 * |(U : ℝ) * (ξ - round ξ)| = 2 * U * nd ξ := by
        rw [abs_mul, Nat.abs_cast]; unfold nd; ring
      nlinarith [h3]
    have hden := sin_sq_upper ξ
    have hpos : 0 < sin (π * ξ) ^ 2 := by positivity
    rw [div_le_div_iff₀ (by positivity) hpos]
    calc 4 * (U : ℝ) ^ 2 * sin (π * ξ) ^ 2 ≤ 4 * (U : ℝ) ^ 2 * (π ^ 2 * nd ξ ^ 2) := by gcongr
      _ = π ^ 2 * (4 * (U : ℝ) ^ 2 * nd ξ ^ 2) := by ring
      _ ≤ sin (π * U * ξ) ^ 2 * π ^ 2 := by
          have := mul_le_mul_of_nonneg_left hnum (sq_nonneg π); linarith

/-- `K_{U₁}(ξ) ≥ 1/(2π²‖ξ‖²)` when `1/4 ≤ U₁‖ξ‖ ≤ 1/2`. -/
lemma Kd_lower2 {U : ℕ} (ξ : ℝ) (h1 : 1 / 4 ≤ (U : ℝ) * nd ξ) (h2 : (U : ℝ) * nd ξ ≤ 1 / 2) :
    1 / (2 * π ^ 2 * nd ξ ^ 2) ≤ Kd U ξ := by
  have hUpos : (0 : ℝ) < U := by
    rcases Nat.eq_zero_or_pos U with h | h
    · subst h; simp at h1; linarith
    · exact_mod_cast h
  have hn : 0 < nd ξ := by
    rcases (nd_nonneg ξ).lt_or_eq with h | h
    · exact h
    · rw [← h] at h1; simp at h1; linarith
  have hs := sin_ne_zero_of_nd_pos hn
  unfold Kd; rw [if_neg hs]
  have hnum : 1 / 2 ≤ sin (π * U * ξ) ^ 2 := by
    rw [sin_sq_pi_nat_eq]
    set t := (U : ℝ) * (ξ - round ξ) with ht
    have ht' : |t| = U * nd ξ := by rw [ht, abs_mul, Nat.abs_cast]; rfl
    have e : π * (U : ℝ) * (ξ - round ξ) = π * t := by rw [ht]; ring
    rw [e, ← sq_abs (sin _)]
    have e2 : sin (π * |t|) = |sin (π * t)| := sin_pi_abs t (by rw [ht']; linarith)
    rw [← e2]
    have hlo : π / 4 ≤ π * |t| := by rw [ht']; nlinarith [Real.pi_pos]
    have hhi : π * |t| ≤ π / 2 := by rw [ht']; nlinarith [Real.pi_pos]
    have := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hhi hlo
    rw [Real.sin_pi_div_four] at this
    have h22 : sin (π * |t|) ^ 2 ≥ (√2 / 2) ^ 2 := pow_le_pow_left₀ (by positivity) this 2
    have : (√2 / 2) ^ 2 = 1 / 2 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    linarith
  have hden := sin_sq_upper ξ
  have hpos : 0 < sin (π * ξ) ^ 2 := by positivity
  rw [div_le_div_iff₀ (by positivity) hpos]
  nlinarith [Real.pi_pos, sq_nonneg (π * nd ξ)]

/-- **N3.7 (`lem:kernel`, pointwise).** `U ≥ 2`, `u = 2^k` with `2u ≤ U` and `u‖η‖ ≤ 1`
(the paper takes `u` maximal; maximality is not used). -/
theorem kernel_domination {U : ℕ} (hU : 2 ≤ U) (η ξ : ℝ) {k : ℕ} (hk1 : 2 * 2 ^ k ≤ U)
    (hk2 : (2 : ℝ) ^ k * nd η ≤ 1) :
    Kd U (ξ + η) ≤
      8 * π ^ 2 * ((U : ℝ) / 2 ^ k) ^ 2 * ∑ j ∈ range (k + 1), Kd (2 ^ j) ξ := by
  set u : ℝ := 2 ^ k with hu
  have hu1 : 1 ≤ u := one_le_pow₀ (by norm_num)
  have hu0 : 0 < u := by linarith
  have hUu : 2 * u ≤ U := by rw [hu]; exact_mod_cast hk1
  have hU0 : (0 : ℝ) < U := by linarith
  set S := ∑ j ∈ range (k + 1), Kd (2 ^ j) ξ with hS
  have hSle : ∀ j, j < k + 1 → Kd (2 ^ j) ξ ≤ S := fun j hj =>
    single_le_sum (f := fun j => Kd (2 ^ j) ξ) (fun i _ => Kd_nonneg _ _) (mem_range.mpr hj)
  set R : ℝ := 8 * π ^ 2 * ((U : ℝ) / u) ^ 2 with hR
  have hR0 : 0 < R := by positivity
  have hUUu : 2 ≤ (U : ℝ) / u := by rw [le_div_iff₀ hu0]; linarith
  have hKU := Kd_le_sq U (ξ + η)
  suffices h : Kd U (ξ + η) ≤ R * S by simpa [hR, hS, mul_assoc] using h
  by_cases hA : u * nd ξ ≤ 1 / 2
  · have h1 := Kd_lower1 (U := 2 ^ k) (Nat.one_le_two_pow) ξ (by simpa [hu] using hA)
    have h2 := hSle k (by omega)
    have e : (((2 ^ k : ℕ)) : ℝ) = u := by rw [hu]; push_cast; rfl
    rw [e] at h1
    have h3 : R * (4 * u ^ 2 / π ^ 2) = 32 * (U : ℝ) ^ 2 := by
      rw [hR]; field_simp; ring
    have : R * (4 * u ^ 2 / π ^ 2) ≤ R * S := mul_le_mul_of_nonneg_left (h1.trans h2) hR0.le
    nlinarith [sq_nonneg (U : ℝ)]
  · push_neg at hA
    have hnξ : 0 < nd ξ := by
      rcases (nd_nonneg ξ).lt_or_eq with h | h
      · exact h
      · rw [← h] at hA; simp at hA; linarith
    have hinv : 1 / (2 * nd ξ) < u := by
      rw [div_lt_iff₀ (by positivity)]; linarith
    have hm1 : (1 : ℝ) ≤ 1 / (2 * nd ξ) := by
      rw [le_div_iff₀ (by positivity)]; linarith [nd_le_half ξ]
    set m := ⌊1 / (2 * nd ξ)⌋₊ with hm
    have hm1' : 1 ≤ m := Nat.le_floor (by simpa using hm1)
    set j := Nat.log 2 m with hj
    have hj1 : 2 ^ j ≤ m := Nat.pow_log_le_self 2 (by omega)
    have hj2 : m < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) m
    have hmle : (m : ℝ) ≤ 1 / (2 * nd ξ) := Nat.floor_le (by positivity)
    have hmlt : 1 / (2 * nd ξ) < (m : ℝ) + 1 := Nat.lt_floor_add_one _
    have hj1r : (2 : ℝ) ^ j ≤ m := by exact_mod_cast hj1
    have hj2r : (m : ℝ) + 1 ≤ 2 ^ (j + 1) := by exact_mod_cast hj2
    have hjk : j < k := by
      have : (2 : ℝ) ^ j < 2 ^ k := by linarith
      exact (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp this
    have hup : (2 : ℝ) ^ j * nd ξ ≤ 1 / 2 := by
      have : (2 : ℝ) ^ j ≤ 1 / (2 * nd ξ) := hj1r.trans hmle
      rw [le_div_iff₀ (by positivity)] at this; linarith
    have hlo : 1 / 4 ≤ (2 : ℝ) ^ j * nd ξ := by
      have h1 : 1 / (2 * nd ξ) < 2 ^ (j + 1) := by linarith
      rw [div_lt_iff₀ (by positivity), pow_succ] at h1; nlinarith
    have hK := Kd_lower2 (U := 2 ^ j) ξ (by simpa using hlo) (by simpa using hup)
    have hKS : 1 / (2 * π ^ 2 * nd ξ ^ 2) ≤ S :=
      hK.trans (hSle j (by omega))
    have hRS : 4 * ((U : ℝ) / u) ^ 2 / nd ξ ^ 2 ≤ R * S := by
      have : R * (1 / (2 * π ^ 2 * nd ξ ^ 2)) = 4 * ((U : ℝ) / u) ^ 2 / nd ξ ^ 2 := by
        rw [hR]; field_simp; ring
      rw [← this]; exact mul_le_mul_of_nonneg_left hKS hR0.le
    by_cases hB : 2 * nd η ≤ nd ξ
    · have hnd : nd ξ / 2 ≤ nd (ξ + η) := by
        have := nd_sub_le ξ η; linarith
      have hpos : 0 < nd (ξ + η) := by linarith
      have h1 := Kd_le_inv U (ξ + η) hpos
      have h2 : 1 / (4 * nd (ξ + η) ^ 2) ≤ 1 / nd ξ ^ 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
      have h3 : 1 / nd ξ ^ 2 ≤ 4 * ((U : ℝ) / u) ^ 2 / nd ξ ^ 2 := by
        apply div_le_div_of_nonneg_right _ (by positivity); nlinarith
      linarith
    · push_neg at hB
      have hnη : 0 < nd η := by
        rcases (nd_nonneg η).lt_or_eq with h | h
        · exact h
        · rw [← h] at hB; linarith
      have h1 : (U : ℝ) ^ 2 ≤ 4 * ((U : ℝ) / u) ^ 2 / nd ξ ^ 2 := by
        have e1 : 4 * ((U : ℝ) / u) ^ 2 / nd ξ ^ 2 ≥ 4 * ((U : ℝ) / u) ^ 2 / (2 * nd η) ^ 2 := by
          apply div_le_div_of_nonneg_left (by positivity) (by positivity)
          nlinarith
        have e2 : 4 * ((U : ℝ) / u) ^ 2 / (2 * nd η) ^ 2 = ((U : ℝ) / (u * nd η)) ^ 2 := by
          field_simp; ring
        have e3 : (U : ℝ) ≤ (U : ℝ) / (u * nd η) := by
          rw [le_div_iff₀ (by positivity)]; nlinarith
        have e4 : (U : ℝ) ^ 2 ≤ ((U : ℝ) / (u * nd η)) ^ 2 := pow_le_pow_left₀ hU0.le e3 2
        linarith
      linarith

end H4P.SpecD5.LMS

#print axioms H4P.SpecD5.LMS.kernel_domination
