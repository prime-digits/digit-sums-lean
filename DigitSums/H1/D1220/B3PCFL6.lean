import DigitSums.H1.D1220.B3PCFL5
import DigitSums.H1.D1220.B3Divisor

/-!
# D1220 / (b3): Q13198, Stage E: the small-`P` regime (second bullet of PCF-6)

If `2 J P ≤ D` then
`Σ_{a,b<J} ‖Σ_{t<Lc} e((a-b)P t/D)‖ ≤ J Lc + J D (1 + log J) / P`.
-/

namespace D1220.B3

open scoped BigOperators Classical
open Finset

/-- One-sided harmonic sums. -/
theorem inv_dist_below (J a : ℕ) (ha : a ≤ J) :
    ∑ b ∈ (range J).filter (· < a), (1 : ℝ) / ((a : ℝ) - b) ≤ 1 + Real.log J := by
  have hinj : Set.InjOn (fun b => a - b) (((range J).filter (· < a) : Finset ℕ) : Set ℕ) := by
    intro x hx y hy h
    simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hx hy
    simp only at h
    omega
  have e : ∑ b ∈ (range J).filter (· < a), (1 : ℝ) / ((a : ℝ) - b) =
      ∑ h ∈ ((range J).filter (· < a)).image (fun b => a - b), (1 : ℝ) / h := by
    rw [sum_image hinj]
    refine sum_congr rfl fun b hb => ?_
    rw [mem_filter] at hb
    rw [Nat.cast_sub hb.2.le]
  rw [e]
  refine le_trans ?_ (D1220.B3Div.sum_inv_le_log J)
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
  intro h hh
  rw [mem_image] at hh
  obtain ⟨b, hb, rfl⟩ := hh
  rw [mem_filter, mem_range] at hb
  rw [mem_Icc]
  omega

theorem inv_dist_above (J a : ℕ) :
    ∑ b ∈ (range J).filter (a < ·), (1 : ℝ) / ((b : ℝ) - a) ≤ 1 + Real.log J := by
  have hinj : Set.InjOn (fun b => b - a) (((range J).filter (a < ·) : Finset ℕ) : Set ℕ) := by
    intro x hx y hy h
    simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hx hy
    simp only at h
    omega
  have e : ∑ b ∈ (range J).filter (a < ·), (1 : ℝ) / ((b : ℝ) - a) =
      ∑ h ∈ ((range J).filter (a < ·)).image (fun b => b - a), (1 : ℝ) / h := by
    rw [sum_image hinj]
    refine sum_congr rfl fun b hb => ?_
    rw [mem_filter] at hb
    rw [Nat.cast_sub hb.2.le]
  rw [e]
  refine le_trans ?_ (D1220.B3Div.sum_inv_le_log J)
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
  intro h hh
  rw [mem_image] at hh
  obtain ⟨b, hb, rfl⟩ := hh
  rw [mem_filter, mem_range] at hb
  rw [mem_Icc]
  omega

/-- Per-pair bound in the small regime. -/
theorem pair_bound_small (J Lc P D a b : ℕ) (hP : 0 < P) (hD : 0 < D) (haJ : a < J) (hbJ : b < J)
    (hab : a ≠ b) (hsm : 2 * J * P ≤ D) :
    ‖∑ t ∈ range Lc, ep (((a : ℝ) - b) * (P : ℝ) / D * t)‖ ≤
      (D : ℝ) / (2 * P) * (1 / |(a : ℝ) - b|) := by
  have hPR : (0 : ℝ) < P := by exact_mod_cast hP
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  have hne : (a : ℝ) - b ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hab)
  have habs : 0 < |(a : ℝ) - b| := abs_pos.2 hne
  have hdist : |(a : ℝ) - b| ≤ J := by
    have h1 := (Nat.cast_lt (α := ℝ)).2 haJ
    have h2 := (Nat.cast_lt (α := ℝ)).2 hbJ
    have h3 := Nat.cast_nonneg (α := ℝ) a
    have h4 := Nat.cast_nonneg (α := ℝ) b
    rw [abs_le]; constructor <;> linarith
  set γ : ℝ := ((a : ℝ) - b) * (P : ℝ) / D with hγ
  have habsγ : |γ| = |(a : ℝ) - b| * P / D := by
    rw [hγ, abs_div, abs_mul, abs_of_pos hPR, abs_of_pos hDR]
  have hγhalf : |γ| ≤ 1 / 2 := by
    rw [habsγ, div_le_iff₀ hDR]
    have : (2 * J * P : ℝ) ≤ D := by exact_mod_cast hsm
    nlinarith
  have hd : d1 γ = |γ| := d1_eq_abs γ hγhalf
  have hg := (geom_sum_ep γ Lc).1
  rw [hd, habsγ] at hg
  have hpos : 0 < |(a : ℝ) - b| * P / D := by positivity
  have h2 : ‖∑ t ∈ range Lc, ep (γ * t)‖ ≤ 1 / (2 * (|(a : ℝ) - b| * P / D)) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  refine h2.trans (le_of_eq ?_)
  field_simp

theorem small_P_double_sum (J Lc P D : ℕ) (hP : 0 < P) (hD : 0 < D) (hsm : 2 * J * P ≤ D) :
    ∑ a ∈ range J, ∑ b ∈ range J, ‖∑ t ∈ range Lc, ep (((a : ℝ) - b) * (P : ℝ) / D * t)‖ ≤
      (J : ℝ) * Lc + (J : ℝ) * D * (1 + Real.log J) / P := by
  have hPR : (0 : ℝ) < P := by exact_mod_cast hP
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  have hper : ∀ a ∈ range J, ∑ b ∈ range J, ‖∑ t ∈ range Lc, ep (((a : ℝ) - b) * (P : ℝ) / D * t)‖ ≤
      (Lc : ℝ) + (D : ℝ) * (1 + Real.log J) / P := by
    intro a ha
    rw [mem_range] at ha
    have hterm : ∀ b ∈ range J, ‖∑ t ∈ range Lc, ep (((a : ℝ) - b) * (P : ℝ) / D * t)‖ ≤
        (if b = a then (Lc : ℝ) else 0) +
        ((D : ℝ) / (2 * P) * (if b < a then 1 / ((a : ℝ) - b) else 0) +
         (D : ℝ) / (2 * P) * (if a < b then 1 / ((b : ℝ) - a) else 0)) := by
      intro b hb
      rw [mem_range] at hb
      rcases lt_trichotomy b a with h | h | h
      · have hp := pair_bound_small J Lc P D a b hP hD ha hb (Ne.symm h.ne) hsm
        rw [abs_of_pos (by have := (Nat.cast_lt (α := ℝ)).2 h; linarith)] at hp
        rw [if_neg h.ne, if_pos h, if_neg (not_lt.2 h.le)]
        linarith
      · subst h
        have e : ∀ t : ℕ, ep (((b : ℝ) - b) * (P : ℝ) / D * t) = 1 := fun t => by simp [ep]
        rw [if_pos rfl, if_neg (lt_irrefl _)]
        simp [norm_ep]
      · have hp := pair_bound_small J Lc P D a b hP hD ha hb h.ne hsm
        rw [abs_of_neg (by have := (Nat.cast_lt (α := ℝ)).2 h; linarith), neg_sub] at hp
        rw [if_neg h.ne', if_neg (not_lt.2 h.le), if_pos h]
        linarith
    refine (sum_le_sum hterm).trans ?_
    have s1 : ∑ b ∈ range J, (if b = a then (Lc : ℝ) else 0) = Lc := by
      rw [sum_ite_eq']; simp [ha]
    have s2 : ∑ b ∈ range J, (if b < a then 1 / ((a : ℝ) - b) else 0) =
        ∑ b ∈ (range J).filter (· < a), 1 / ((a : ℝ) - b) := (sum_filter _ _).symm
    have s3 : ∑ b ∈ range J, (if a < b then 1 / ((b : ℝ) - a) else 0) =
        ∑ b ∈ (range J).filter (a < ·), 1 / ((b : ℝ) - a) := (sum_filter _ _).symm
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, s1, s2, s3]
    have h1 := inv_dist_below J a ha.le
    have h2 := inv_dist_above J a
    have hc : (0 : ℝ) ≤ (D : ℝ) / (2 * P) := by positivity
    have := mul_le_mul_of_nonneg_left h1 hc
    have := mul_le_mul_of_nonneg_left h2 hc
    have e : (D : ℝ) / (2 * P) * (1 + Real.log J) + (D : ℝ) / (2 * P) * (1 + Real.log J) =
        (D : ℝ) * (1 + Real.log J) / P := by field_simp; ring
    linarith
  refine (sum_le_sum hper).trans ?_
  simp only [sum_const, card_range, nsmul_eq_mul]
  have : (J : ℝ) * ((Lc : ℝ) + (D : ℝ) * (1 + Real.log J) / P) =
      (J : ℝ) * Lc + (J : ℝ) * D * (1 + Real.log J) / P := by ring
  linarith

/-- **Per-triple near count, small-`P` regime (Stage D + E).** For `2 J P ≤ D`, `η ≤ 1/(2J)`:
`#near ≤ (π²/(4J)) ((X/P + 1) + D (1 + log J)/P)`. -/
theorem near_class_small (A X P D J : ℕ) (hP : 0 < P) (hD : 0 < D) (hJ : 1 ≤ J) (hsm : 2 * J * P ≤ D)
    (k1 : ℤ) (c η : ℝ) (hη : η ≤ 1 / (2 * (J : ℝ))) :
    (((Ico A (A + X)).filter (fun k : ℕ =>
        (k : ℤ) ≡ k1 [ZMOD (P : ℤ)] ∧ d1 (((k : ℝ) + c) / D) < η)).card : ℝ) ≤
      Real.pi ^ 2 / (4 * (J : ℝ)) * (((X / P + 1 : ℕ) : ℝ) + (D : ℝ) * (1 + Real.log J) / P) := by
  have hJR : (0 : ℝ) < J := by exact_mod_cast hJ
  refine (near_class_count A X P D J hP hD hJ k1 c η hη).trans ?_
  have h := small_P_double_sum J (X / P + 1) P D hP hD hsm
  have hpi : 0 ≤ Real.pi ^ 2 / (4 * (J : ℝ) ^ 2) := by positivity
  refine (mul_le_mul_of_nonneg_left h hpi).trans (le_of_eq ?_)
  field_simp

end D1220.B3
