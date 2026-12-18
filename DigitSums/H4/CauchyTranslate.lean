import Mathlib
import DigitSums.H4.Spec
import DigitSums.H4.Defs

open Finset

namespace H4

/-- uniform average over the integers `0 ≤ u < R`. -/
noncomputable def avg (R : ℕ) (g : ℤ → ℂ) : ℂ := ((R : ℂ))⁻¹ * ∑ u ∈ Finset.Ico (0 : ℤ) R, g u

lemma Ico_sum_eq_range (R : ℕ) (f : ℤ → ℂ) :
    ∑ u ∈ Finset.Ico (0:ℤ) R, f u = ∑ i ∈ Finset.range R, f (i:ℤ) := by
  have : Finset.Ico (0:ℤ) R = (Finset.range R).image (fun i : ℕ => (i:ℤ)) := by
    ext x; simp only [mem_Ico, mem_image, mem_range]
    constructor
    · intro h; exact ⟨x.toNat, by omega, by omega⟩
    · rintro ⟨i, hi, rfl⟩; omega
  rw [this, Finset.sum_image]
  intro a _ b _ h
  have h' : (a:ℤ) = b := h
  exact_mod_cast h'

lemma norm_sum_Ico_le (R : ℕ) (g : ℤ → ℂ) (B : ℝ) (hg : ∀ u, ‖g u‖ ≤ B) :
    ‖∑ u ∈ Finset.Ico (0:ℤ) R, g u‖ ≤ R * B := by
  calc _ ≤ ∑ u ∈ Finset.Ico (0:ℤ) R, ‖g u‖ := norm_sum_le _ _
    _ ≤ ∑ u ∈ Finset.Ico (0:ℤ) R, B := sum_le_sum (fun u _ => hg u)
    _ = R * B := by simp

lemma norm_avg_le (R : ℕ) (hR : 1 ≤ R) (g : ℤ → ℂ) (B : ℝ) (hg : ∀ u, ‖g u‖ ≤ B) :
    ‖avg R g‖ ≤ B := by
  unfold avg
  have hR' : (0:ℝ) < R := by exact_mod_cast hR
  rw [norm_mul, norm_inv]
  have h1 : ‖(R:ℂ)‖ = R := by simp
  rw [h1]
  have := norm_sum_Ico_le R g B hg
  calc (R:ℝ)⁻¹ * ‖∑ u ∈ Finset.Ico (0:ℤ) R, g u‖ ≤ (R:ℝ)⁻¹ * (R * B) :=
        mul_le_mul_of_nonneg_left this (by positivity)
    _ = B := by field_simp

lemma shift_step (R : ℕ) (g : ℤ → ℂ) (B : ℝ) (hg : ∀ u, ‖g u‖ ≤ B) (s : ℤ) :
    ‖∑ u ∈ Finset.Ico (0:ℤ) R, g (u + (s + 1)) - ∑ u ∈ Finset.Ico (0:ℤ) R, g (u + s)‖ ≤ 2 * B := by
  rw [Ico_sum_eq_range, Ico_sum_eq_range]
  have key : ∑ i ∈ range R, g ((i:ℤ) + (s + 1)) - ∑ i ∈ range R, g ((i:ℤ) + s)
      = g ((R:ℤ) + s) - g (((0:ℕ):ℤ) + s) := by
    rw [← Finset.sum_sub_distrib]
    have := Finset.sum_range_sub (fun i : ℕ => g ((i:ℤ) + s)) R
    rw [← this]
    apply sum_congr rfl
    intro i _
    have : ((i + 1 : ℕ) : ℤ) + s = (i:ℤ) + (s + 1) := by push_cast; ring
    rw [this]
  rw [key]
  calc _ ≤ ‖g ((R:ℤ) + s)‖ + ‖g (((0:ℕ):ℤ) + s)‖ := norm_sub_le _ _
    _ ≤ B + B := add_le_add (hg _) (hg _)
    _ = 2 * B := by ring

lemma shift_chain (R : ℕ) (g : ℤ → ℂ) (B : ℝ) (hg : ∀ u, ‖g u‖ ≤ B) (s : ℤ) (n : ℕ) :
    ‖∑ u ∈ Finset.Ico (0:ℤ) R, g (u + (s + n)) - ∑ u ∈ Finset.Ico (0:ℤ) R, g (u + s)‖
      ≤ 2 * n * B := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := shift_step R g B hg (s + n)
    have e : ∀ u : ℤ, u + (s + ((n+1 : ℕ) : ℤ)) = u + (s + n + 1) := by
      intro u; push_cast; ring
    simp only [e]
    calc _ = ‖(∑ u ∈ Finset.Ico (0:ℤ) R, g (u + (s + n + 1)) - ∑ u ∈ Finset.Ico (0:ℤ) R, g (u + (s + n)))
              + (∑ u ∈ Finset.Ico (0:ℤ) R, g (u + (s + n)) - ∑ u ∈ Finset.Ico (0:ℤ) R, g (u + s))‖ := by
          congr 1; ring
      _ ≤ _ := norm_add_le _ _
      _ ≤ 2 * B + 2 * n * B := add_le_add h1 ih
      _ = 2 * ((n + 1 : ℕ) : ℝ) * B := by push_cast; ring

theorem avg_shift (R : ℕ) (hR : 1 ≤ R) (g : ℤ → ℂ) (B : ℝ) (hg : ∀ u, ‖g u‖ ≤ B) (s : ℤ) :
    ‖avg R (fun u => g (u + s)) - avg R g‖ ≤ 2 * |(s : ℝ)| * B / R := by
  have hR' : (0:ℝ) < R := by exact_mod_cast hR
  have hB : 0 ≤ B := le_trans (norm_nonneg _) (hg 0)
  have hdiff : avg R (fun u => g (u + s)) - avg R g
      = ((R:ℂ))⁻¹ * (∑ u ∈ Finset.Ico (0:ℤ) R, g (u + s) - ∑ u ∈ Finset.Ico (0:ℤ) R, g (u + 0)) := by
    unfold avg; simp only [add_zero]; ring
  have hnorm : ‖avg R (fun u => g (u + s)) - avg R g‖
      = ‖∑ u ∈ Finset.Ico (0:ℤ) R, g (u + s) - ∑ u ∈ Finset.Ico (0:ℤ) R, g (u + 0)‖ / R := by
    rw [hdiff, norm_mul, norm_inv]; simp [div_eq_inv_mul]
  rw [hnorm]
  apply div_le_div_of_nonneg_right _ hR'.le
  rcases le_total 0 s with hs | hs
  · have := shift_chain R g B hg 0 s.toNat
    have e : ((s.toNat : ℕ) : ℤ) = s := Int.toNat_of_nonneg hs
    rw [e] at this
    simp only [zero_add] at this
    have e2 : |(s:ℝ)| = s := abs_of_nonneg (by exact_mod_cast hs)
    rw [e2]
    have e3 : ((s.toNat : ℕ) : ℝ) = (s:ℝ) := by exact_mod_cast e
    rw [e3] at this
    simpa using this
  · have := shift_chain R g B hg s (-s).toNat
    have e : (((-s).toNat : ℕ) : ℤ) = -s := Int.toNat_of_nonneg (by omega)
    rw [e] at this
    simp only [add_neg_cancel] at this
    have e2 : |(s:ℝ)| = -s := abs_of_nonpos (by exact_mod_cast hs)
    rw [e2]
    have e3 : (((-s).toNat : ℕ) : ℝ) = -(s:ℝ) := by exact_mod_cast e
    rw [e3] at this
    rw [norm_sub_rev]
    simpa using this

lemma norm_sq_avg_le (R : ℕ) (hR : 1 ≤ R) (h : ℤ → ℂ) :
    ‖avg R h‖ ^ 2 ≤ (R : ℝ)⁻¹ * ∑ u ∈ Finset.Ico (0:ℤ) R, ‖h u‖ ^ 2 := by
  have hR' : (0:ℝ) < R := by exact_mod_cast hR
  unfold avg
  rw [norm_mul, norm_inv]
  have h1 : ‖(R:ℂ)‖ = R := by simp
  rw [h1]
  have c1 : ‖∑ u ∈ Finset.Ico (0:ℤ) R, h u‖ ≤ ∑ u ∈ Finset.Ico (0:ℤ) R, ‖h u‖ := norm_sum_le _ _
  have c2 : (∑ u ∈ Finset.Ico (0:ℤ) R, ‖h u‖) ^ 2
      ≤ (Finset.Ico (0:ℤ) R).card * ∑ u ∈ Finset.Ico (0:ℤ) R, ‖h u‖ ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have hc : ((Finset.Ico (0:ℤ) R).card : ℝ) = R := by simp
  rw [hc] at c2
  have c3 : ‖∑ u ∈ Finset.Ico (0:ℤ) R, h u‖ ^ 2 ≤ R * ∑ u ∈ Finset.Ico (0:ℤ) R, ‖h u‖ ^ 2 :=
    le_trans (pow_le_pow_left₀ (norm_nonneg _) c1 2) c2
  calc ((R:ℝ)⁻¹ * ‖∑ u ∈ Finset.Ico (0:ℤ) R, h u‖) ^ 2
      = (R:ℝ)⁻¹ ^ 2 * ‖∑ u ∈ Finset.Ico (0:ℤ) R, h u‖ ^ 2 := by ring
    _ ≤ (R:ℝ)⁻¹ ^ 2 * (R * ∑ u ∈ Finset.Ico (0:ℤ) R, ‖h u‖ ^ 2) :=
        mul_le_mul_of_nonneg_left c3 (by positivity)
    _ = _ := by field_simp

lemma avg_sum (R : ℕ) (T : Finset ℤ) (c : ℤ → ℂ) (f : ℤ → ℤ → ℂ) :
    avg R (fun u => ∑ t ∈ T, c t * f t u) = ∑ t ∈ T, c t * avg R (f t) := by
  simp only [avg]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply sum_congr rfl; intro t _
  rw [← Finset.mul_sum]; ring

theorem cauchy_translate (R : ℕ) (hR : 1 ≤ R) (T : Finset ℤ) (π : ℤ → ℝ)
    (hπ0 : ∀ t, 0 ≤ π t) (hπ1 : ∑ t ∈ T, π t = 1) (S : ℕ) (hT : ∀ t ∈ T, |t| ≤ S)
    (g : ℤ → ℂ) (hg : ∀ u, ‖g u‖ ≤ 1) :
    ‖avg R g‖ ^ 2 ≤
      ‖∑ t ∈ T, ∑ t' ∈ T, ((π t * π t' : ℝ) : ℂ) *
          avg R (fun u => g (u + t - t') * (starRingEnd ℂ) (g u))‖
        + 6 * (S : ℝ) / R + 4 * ((S : ℝ) / R) ^ 2 := by
  have hR' : (0:ℝ) < R := by exact_mod_cast hR
  set ε : ℝ := 2 * S / R with hε
  have hε0 : 0 ≤ ε := by positivity
  -- shift bound for |t| ≤ S
  have hshift : ∀ (k : ℤ → ℂ), (∀ u, ‖k u‖ ≤ 1) → ∀ t ∈ T,
      ‖avg R (fun u => k (u + t)) - avg R k‖ ≤ ε := by
    intro k hk t ht
    refine le_trans (avg_shift R hR k 1 hk t) ?_
    have : |(t:ℝ)| ≤ S := by
      have := hT t ht
      have h2 : ((|t| : ℤ) : ℝ) ≤ ((S : ℤ) : ℝ) := by exact_mod_cast this
      simpa using h2
    rw [hε]
    have : 2 * |(t:ℝ)| * 1 ≤ 2 * S := by linarith
    exact div_le_div_of_nonneg_right this hR'.le
  -- the mean m
  set m : ℂ := ∑ t ∈ T, ((π t : ℝ) : ℂ) * avg R (fun u => g (u + t)) with hm
  have hcast1 : ∑ t ∈ T, ((π t : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_sum, hπ1]; simp
  have he : ‖avg R g - m‖ ≤ ε := by
    have : avg R g - m = ∑ t ∈ T, ((π t : ℝ) : ℂ) * (avg R g - avg R (fun u => g (u + t))) := by
      simp only [mul_sub, Finset.sum_sub_distrib, hm, ← Finset.sum_mul, hcast1, one_mul]
    rw [this]
    calc _ ≤ ∑ t ∈ T, ‖((π t : ℝ) : ℂ) * (avg R g - avg R (fun u => g (u + t)))‖ := norm_sum_le _ _
      _ ≤ ∑ t ∈ T, π t * ε := by
          apply sum_le_sum; intro t ht
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hπ0 t), norm_sub_rev]
          exact mul_le_mul_of_nonneg_left (hshift g hg t ht) (hπ0 t)
      _ = ε := by rw [← Finset.sum_mul, hπ1, one_mul]
  have hm1 : ‖m‖ ≤ 1 := by
    calc _ ≤ ∑ t ∈ T, ‖((π t : ℝ) : ℂ) * avg R (fun u => g (u + t))‖ := norm_sum_le _ _
      _ ≤ ∑ t ∈ T, π t * 1 := by
          apply sum_le_sum; intro t ht
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hπ0 t)]
          exact mul_le_mul_of_nonneg_left
            (norm_avg_le R hR _ 1 (fun u => hg _)) (hπ0 t)
      _ = 1 := by rw [← Finset.sum_mul, hπ1, one_mul]
  -- m as an average
  set h : ℤ → ℂ := fun u => ∑ t ∈ T, ((π t : ℝ) : ℂ) * g (u + t) with hh
  have hmavg : m = avg R h := by
    rw [hm, hh]
    exact (avg_sum R T (fun t => ((π t : ℝ) : ℂ)) (fun t u => g (u + t))).symm
  have hpt : ∀ u, h u * (starRingEnd ℂ) (h u) = ∑ t ∈ T, ((π t : ℝ) : ℂ) *
      (∑ t' ∈ T, ((π t' : ℝ) : ℂ) * (g (u + t) * (starRingEnd ℂ) (g (u + t')))) := by
    intro u
    rw [hh]
    simp only [map_sum, map_mul, Complex.conj_ofReal]
    rw [Finset.sum_mul]
    apply sum_congr rfl; intro t _
    rw [Finset.mul_sum, Finset.mul_sum]
    apply sum_congr rfl; intro t' _
    ring
  have hQ : avg R (fun u => h u * (starRingEnd ℂ) (h u))
      = ∑ t ∈ T, ∑ t' ∈ T, ((π t * π t' : ℝ) : ℂ) *
          avg R (fun u => g (u + t) * (starRingEnd ℂ) (g (u + t'))) := by
    simp only [hpt]
    rw [avg_sum R T (fun t => ((π t : ℝ) : ℂ))
      (fun t u => ∑ t' ∈ T, ((π t' : ℝ) : ℂ) * (g (u + t) * (starRingEnd ℂ) (g (u + t'))))]
    apply sum_congr rfl; intro t _
    rw [avg_sum R T (fun t' => ((π t' : ℝ) : ℂ))
      (fun t' u => g (u + t) * (starRingEnd ℂ) (g (u + t')))]
    rw [Finset.mul_sum]
    apply sum_congr rfl; intro t' _
    push_cast; ring
  set Q : ℂ := ∑ t ∈ T, ∑ t' ∈ T, ((π t * π t' : ℝ) : ℂ) *
          avg R (fun u => g (u + t) * (starRingEnd ℂ) (g (u + t'))) with hQdef
  set Q' : ℂ := ∑ t ∈ T, ∑ t' ∈ T, ((π t * π t' : ℝ) : ℂ) *
          avg R (fun u => g (u + t - t') * (starRingEnd ℂ) (g u)) with hQ'def
  -- ‖m‖² ≤ ‖Q‖
  have hmQ : ‖m‖ ^ 2 ≤ ‖Q‖ := by
    have h1 := norm_sq_avg_le R hR h
    rw [← hmavg] at h1
    have h2 : avg R (fun u => h u * (starRingEnd ℂ) (h u))
        = (((R:ℝ)⁻¹ * ∑ u ∈ Finset.Ico (0:ℤ) R, ‖h u‖ ^ 2 : ℝ) : ℂ) := by
      unfold avg
      push_cast
      congr 1
      apply sum_congr rfl; intro u _
      rw [Complex.mul_conj']
    have h3 : 0 ≤ (R:ℝ)⁻¹ * ∑ u ∈ Finset.Ico (0:ℤ) R, ‖h u‖ ^ 2 := by positivity
    have h4 : ‖Q‖ = (R:ℝ)⁻¹ * ∑ u ∈ Finset.Ico (0:ℤ) R, ‖h u‖ ^ 2 := by
      rw [← hQ, h2, Complex.norm_real, Real.norm_of_nonneg h3]
    rw [h4]; exact h1
  -- ‖Q - Q'‖ ≤ ε
  have hQQ : ‖Q - Q'‖ ≤ ε := by
    have : Q - Q' = ∑ t ∈ T, ∑ t' ∈ T, ((π t * π t' : ℝ) : ℂ) *
        (avg R (fun u => g (u + t) * (starRingEnd ℂ) (g (u + t')))
          - avg R (fun u => g (u + t - t') * (starRingEnd ℂ) (g u))) := by
      simp only [hQdef, hQ'def, ← Finset.sum_sub_distrib, mul_sub]
    rw [this]
    calc _ ≤ ∑ t ∈ T, ‖∑ t' ∈ T, ((π t * π t' : ℝ) : ℂ) *
        (avg R (fun u => g (u + t) * (starRingEnd ℂ) (g (u + t')))
          - avg R (fun u => g (u + t - t') * (starRingEnd ℂ) (g u)))‖ := norm_sum_le _ _
      _ ≤ ∑ t ∈ T, ∑ t' ∈ T, π t * π t' * ε := by
          apply sum_le_sum; intro t ht
          refine le_trans (norm_sum_le _ _) ?_
          apply sum_le_sum; intro t' ht'
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (hπ0 t) (hπ0 t'))]
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hπ0 t) (hπ0 t'))
          set k : ℤ → ℂ := fun v => g (v + t - t') * (starRingEnd ℂ) (g v) with hk
          have hk1 : ∀ u, ‖k u‖ ≤ 1 := by
            intro u
            rw [hk]; simp only [norm_mul, Complex.norm_conj]
            calc ‖g (u + t - t')‖ * ‖g u‖ ≤ 1 * 1 :=
                  mul_le_mul (hg _) (hg _) (norm_nonneg _) zero_le_one
              _ = 1 := by norm_num
          have e : (fun u => g (u + t) * (starRingEnd ℂ) (g (u + t')))
              = fun u => k (u + t') := by
            funext u; simp only [hk]
            have : u + t' + t - t' = u + t := by ring
            rw [this]
          rw [e]
          exact hshift k hk1 t' ht'
      _ = ε := by
          have : ∀ t, ∑ t' ∈ T, π t * π t' * ε = π t * ε := by
            intro t; rw [← Finset.sum_mul, ← Finset.mul_sum, hπ1]; ring
          simp only [this]
          rw [← Finset.sum_mul, hπ1, one_mul]
  have hmQ' : ‖m‖ ^ 2 ≤ ‖Q'‖ + ε := by
    have : ‖Q‖ ≤ ‖Q'‖ + ‖Q - Q'‖ := by
      exact norm_le_norm_add_norm_sub' Q Q'
    linarith
  -- combine
  have hnorm : ‖avg R g‖ ≤ ‖m‖ + ε := by
    have := norm_le_norm_add_norm_sub' (avg R g) m
    linarith
  have hsq : ‖avg R g‖ ^ 2 ≤ ‖m‖ ^ 2 + 2 * ε + ε ^ 2 := by
    have h0 := norm_nonneg (avg R g)
    have : ‖avg R g‖ ^ 2 ≤ (‖m‖ + ε) ^ 2 := pow_le_pow_left₀ h0 hnorm 2
    nlinarith [norm_nonneg m]
  have hε2 : ε ^ 2 = 4 * ((S:ℝ) / R) ^ 2 := by rw [hε]; ring
  have hε1 : 2 * ε + ε = 6 * (S:ℝ) / R := by rw [hε]; ring
  nlinarith

end H4
