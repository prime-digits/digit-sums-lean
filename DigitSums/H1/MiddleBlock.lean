import Mathlib
import DigitSums.H1.SpecHeadline
import DigitSums.H1.IntervalFourier
import DigitSums.H1.InteriorAssembly

open Finset
open scoped BigOperators ComplexConjugate

noncomputable section

namespace DigitSums.H1.MiddleBlock

open DigitSums.H1.Spec DigitSums.H1.SpecHeadline

/-! ## A. Finite Fourier analysis on `ℤ/Pℤ` -/

lemma e_add' (x y : ℝ) : e (x + y) = e x * e y := IntervalFourier_aux_e_add x y

lemma e_zero' : e 0 = 1 := by simp [e]

lemma e_int (z : ℤ) : e z = 1 := by
  unfold e
  have : 2 * (Real.pi : ℂ) * Complex.I * (((z : ℝ)) : ℂ) = z * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [this]; exact Complex.exp_int_mul_two_pi_mul_I z

lemma norm_e' (x : ℝ) : ‖e x‖ = 1 := IntervalFourierAux.norm_e x

lemma conj_e (x : ℝ) : conj (e x) = e (-x) := by
  unfold e
  rw [← Complex.exp_conj]
  congr 1
  simp [Complex.conj_ofReal, map_ofNat]

lemma orth (P : ℕ) (hP : 1 ≤ P) (z : ℤ) :
    ∑ k ∈ range P, e ((k : ℝ) * z / P) = if (P : ℤ) ∣ z then (P : ℂ) else 0 :=
  IntervalFourier_aux_sum P hP z

/-- Fourier coefficient on `ℤ/Pℤ`. -/
def coef (P : ℕ) (F : ℕ → ℂ) (k : ℕ) : ℂ :=
  (1 / (P : ℂ)) * ∑ x ∈ range P, F x * e (-((k : ℝ) * x / P))

lemma dft_expand (P : ℕ) (hP : 1 ≤ P) (F : ℕ → ℂ) (hF : ∀ n, F n = F (n % P)) (n : ℕ) :
    F n = ∑ h ∈ range P, coef P F h * e ((h : ℝ) * n / P) := by
  have hP0 : (P : ℂ) ≠ 0 := by exact_mod_cast (show P ≠ 0 by omega)
  have step : ∀ h : ℕ, coef P F h * e ((h : ℝ) * n / P)
      = (1 / (P : ℂ)) * ∑ x ∈ range P, F x * e ((h : ℝ) * (((n : ℤ) - x : ℤ) : ℝ) / P) := by
    intro h
    rw [coef, mul_assoc, Finset.sum_mul]
    refine congrArg _ (sum_congr rfl (fun x _ => ?_))
    rw [mul_assoc, ← e_add']
    refine congrArg _ (congrArg e ?_)
    push_cast; ring
  simp_rw [step]
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp_rw [← Finset.mul_sum, orth P hP]
  rw [Finset.sum_eq_single (n % P)]
  · have : (P : ℤ) ∣ ((n : ℤ) - ((n % P : ℕ) : ℤ)) :=
      (Nat.modEq_iff_dvd).1 (Nat.mod_modEq n P)
    rw [if_pos this, ← hF]; field_simp
  · intro x hx hne
    rw [if_neg]
    · simp
    intro hd
    apply hne
    have h1 : x ≡ n [MOD P] := (Nat.modEq_iff_dvd).2 hd
    rw [mem_range] at hx
    rw [← Nat.mod_eq_of_lt hx]; exact h1
  · intro h; exfalso; exact h (mem_range.2 (Nat.mod_lt _ (by omega)))

lemma sum_range_mul_split {M : Type*} [AddCommMonoid M] (B D : ℕ) (φ : ℕ → M) :
    ∑ x ∈ range (B * D), φ x = ∑ u ∈ range D, ∑ v ∈ range B, φ (B * u + v) := by
  induction D with
  | zero => simp
  | succ D ih => rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ]

/-- `Ĝ(k)` on `ℤ/Dℤ`. -/
def ghat (D : ℕ) (G : ℕ → ℂ) (k : ℕ) : ℂ :=
  (1 / (D : ℂ)) * ∑ u ∈ range D, G u * e (-((k : ℝ) * u / D))

/-- `Φ_B(-k/P)`. -/
def dir (B P : ℕ) (k : ℕ) : ℂ :=
  (1 / (B : ℂ)) * ∑ v ∈ range B, e (-((k : ℝ) * v / P))

lemma coef_factor (B D : ℕ) (hB : 1 ≤ B) (hD : 1 ≤ D) (F G : ℕ → ℂ)
    (hFG : ∀ u v, v < B → F (B * u + v) = G u) (k : ℕ) :
    coef (B * D) F k = ghat D G k * dir B (B * D) k := by
  have hBr : (B : ℝ) ≠ 0 := by exact_mod_cast (show B ≠ 0 by omega)
  have hDr : (D : ℝ) ≠ 0 := by exact_mod_cast (show D ≠ 0 by omega)
  unfold coef ghat dir
  rw [sum_range_mul_split]
  have : ∀ u ∈ range D, ∑ v ∈ range B, F (B * u + v) * e (-((k : ℝ) * ((B * u + v : ℕ) : ℝ) / ((B * D : ℕ) : ℝ)))
      = G u * e (-((k : ℝ) * u / D)) * ∑ v ∈ range B, e (-((k : ℝ) * v / ((B * D : ℕ) : ℝ))) := by
    intro u _
    rw [Finset.mul_sum]
    refine sum_congr rfl (fun v hv => ?_)
    rw [hFG u v (mem_range.1 hv), mul_assoc, ← e_add']
    refine congrArg _ (congrArg e ?_)
    push_cast
    field_simp
    ring
  rw [sum_congr rfl this, ← Finset.sum_mul]
  push_cast
  field_simp

lemma dir_zero (B P : ℕ) (hB : 1 ≤ B) : dir B P 0 = 1 := by
  have hBc : (B : ℂ) ≠ 0 := by exact_mod_cast (show B ≠ 0 by omega)
  simp [dir, e_zero', hBc]

lemma dir_eq_zero (B D k : ℕ) (hB : 1 ≤ B) (hD : 1 ≤ D) (hk : D ∣ k) (hkP : ¬ (B * D) ∣ k) :
    dir B (B * D) k = 0 := by
  obtain ⟨k', rfl⟩ := hk
  have hDr : (D : ℝ) ≠ 0 := by exact_mod_cast (show D ≠ 0 by omega)
  have hBr : (B : ℝ) ≠ 0 := by exact_mod_cast (show B ≠ 0 by omega)
  unfold dir
  have : ∑ v ∈ range B, e (-(((D * k' : ℕ) : ℝ) * v / ((B * D : ℕ) : ℝ)))
      = ∑ v ∈ range B, e ((v : ℝ) * ((-(k' : ℤ) : ℤ) : ℝ) / B) := by
    refine sum_congr rfl (fun v _ => congrArg e ?_)
    push_cast; field_simp
  rw [this, orth B hB, if_neg]
  · simp
  · intro h
    apply hkP
    have : (B : ℤ) ∣ (k' : ℤ) := by
      have := (Int.dvd_neg).1 h; exact this
    have h2 : B ∣ k' := by exact_mod_cast this
    rw [mul_comm B D]; exact Nat.mul_dvd_mul_left D h2

lemma ghat_periodic (D : ℕ) (hD : 1 ≤ D) (G : ℕ → ℂ) (j h0 : ℕ) :
    ghat D G (D * j + h0) = ghat D G h0 := by
  have hDr : (D : ℝ) ≠ 0 := by exact_mod_cast (show D ≠ 0 by omega)
  unfold ghat
  refine congrArg _ (sum_congr rfl (fun u _ => congrArg _ ?_))
  have : -(((D * j + h0 : ℕ) : ℝ) * u / D) = ((-(j * u : ℤ) : ℤ) : ℝ) + -((h0 : ℝ) * u / D) := by
    push_cast; field_simp; ring
  rw [this, e_add', e_int, one_mul]

/-- `a_j = 1` for `j = 0`, `1/(2j)` otherwise. -/
def aw (j : ℕ) : ℝ := if j = 0 then 1 else 1 / (2 * (j : ℝ))

lemma aw_nonneg (j : ℕ) : 0 ≤ aw j := by unfold aw; split_ifs <;> positivity

lemma dnint_neg_lb (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1) : min x (1 - x) ≤ dnint (-x) := by
  unfold dnint
  set r := round (-x)
  rcases le_or_gt 0 r with h | h
  · have : (0 : ℝ) ≤ r := by exact_mod_cast h
    rw [abs_of_nonpos (by linarith)]
    linarith [min_le_left x (1 - x)]
  · have : (r : ℝ) ≤ -1 := by exact_mod_cast (show r ≤ -1 by omega)
    rw [abs_of_nonneg (by linarith)]
    linarith [min_le_right x (1 - x)]

lemma norm_dir_le_one (B P k : ℕ) (hB : 1 ≤ B) : ‖dir B P k‖ ≤ 1 := by
  unfold dir
  rw [norm_mul]
  have h1 : ‖∑ v ∈ range B, e (-((k : ℝ) * v / P))‖ ≤ B := by
    refine (norm_sum_le _ _).trans ?_
    simp [norm_e']
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  rw [norm_div, norm_one, Complex.norm_natCast]
  calc 1 / (B : ℝ) * ‖∑ v ∈ range B, e (-((k : ℝ) * v / P))‖ ≤ 1 / B * B := by gcongr
    _ = 1 := by field_simp

lemma norm_dir_le_geom (B P k : ℕ) (hB : 1 ≤ B) (s : ℝ) (hs : s = -((k : ℝ) / P))
    (hd : dnint s ≠ 0) : ‖dir B P k‖ ≤ 1 / (2 * (B * dnint s)) := by
  unfold dir
  have hsum : ∑ v ∈ range B, e (-((k : ℝ) * v / P)) = ∑ v ∈ Ico 0 B, e (v * s) := by
    rw [range_eq_Ico]; refine sum_congr rfl (fun v _ => congrArg e ?_); rw [hs]; ring
  rw [hsum, norm_mul]
  have hg := IntervalFourierAux.geom_dnint 0 B s hd
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  have hdpos : 0 < dnint s := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hd)
  rw [norm_div, norm_one, Complex.norm_natCast]
  calc 1 / (B : ℝ) * ‖∑ v ∈ Ico 0 B, e (v * s)‖ ≤ 1 / B * (1 / (2 * dnint s)) := by gcongr
    _ = 1 / (2 * (B * dnint s)) := by field_simp

lemma norm_dir_le_aw (B D j h0 : ℕ) (hB : 1 ≤ B) (hD : 1 ≤ D) (hj : j < B) (hh : h0 < D) :
    ‖dir B (B * D) (D * j + h0)‖ ≤ aw j + aw (B - 1 - j) := by
  set x : ℝ := ((D * j + h0 : ℕ) : ℝ) / ((B * D : ℕ) : ℝ) with hx
  have hBr : (0 : ℝ) < B := by exact_mod_cast hB
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  set w : ℝ := (h0 : ℝ) / D with hw
  have hw0 : 0 ≤ w := by positivity
  have hw1 : w < 1 := by rw [hw, div_lt_one hDr]; exact_mod_cast hh
  have hBx : (B : ℝ) * x = j + w := by rw [hx, hw]; push_cast; field_simp
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x < 1 := by
    have : (j : ℝ) + 1 ≤ B := by exact_mod_cast hj
    have : (B : ℝ) * x < B * 1 := by rw [hBx]; linarith
    exact lt_of_mul_lt_mul_left this hBr.le
  have hlb := dnint_neg_lb x hx0 hx1
  have hlbB : min ((j : ℝ) + w) (B - (j + w)) ≤ B * dnint (-x) := by
    have := mul_le_mul_of_nonneg_left hlb hBr.le
    rw [mul_min_of_nonneg _ _ hBr.le, mul_sub, mul_one, hBx] at this
    exact this
  have hs : -x = -(((D * j + h0 : ℕ) : ℝ) / ((B * D : ℕ) : ℝ)) := by rw [hx]
  have h1 := norm_dir_le_one B (B * D) (D * j + h0) hB
  have haw0 := aw_nonneg j
  have haw1 := aw_nonneg (B - 1 - j)
  have geo : ∀ t : ℝ, 0 < t → t ≤ B * dnint (-x) →
      ‖dir B (B * D) (D * j + h0)‖ ≤ 1 / (2 * t) := by
    intro t ht htle
    have hd : dnint (-x) ≠ 0 := by
      intro h0'; rw [h0', mul_zero] at htle; linarith
    refine (norm_dir_le_geom B (B * D) (D * j + h0) hB (-x) hs hd).trans ?_
    apply one_div_le_one_div_of_le (by positivity); linarith
  rcases le_or_gt ((j : ℝ) + w) (B - (j + w)) with hc | hc
  · rw [min_eq_left hc] at hlbB
    by_cases hj0 : j = 0
    · have : aw j = 1 := by simp [aw, hj0]
      linarith
    · have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hj0
      have h2 := geo j (by linarith) (by linarith)
      have : aw j = 1 / (2 * (j : ℝ)) := by simp [aw, hj0]
      linarith
  · rw [min_eq_right hc.le] at hlbB
    by_cases hjB : j = B - 1
    · have : aw (B - 1 - j) = 1 := by simp [aw, hjB]
      linarith
    · have hk : (1 : ℝ) ≤ ((B - 1 - j : ℕ) : ℝ) := by
        exact_mod_cast (show 1 ≤ B - 1 - j by omega)
      have hcast : ((B - 1 - j : ℕ) : ℝ) + j + 1 = B := by
        exact_mod_cast (show B - 1 - j + j + 1 = B by omega)
      have h2 := geo ((B - 1 - j : ℕ) : ℝ) (by linarith) (by linarith)
      have : aw (B - 1 - j) = 1 / (2 * ((B - 1 - j : ℕ) : ℝ)) := by
        simp [aw, show B - 1 - j ≠ 0 by omega]
      linarith

lemma sum_aw (B : ℕ) (hB : 1 ≤ B) : ∑ j ∈ range B, aw j ≤ 1 + (1 + Real.log B) / 2 := by
  rw [Finset.sum_range_eq_add_Ico _ (by omega : 0 < B)]
  have h0 : aw 0 = 1 := by simp [aw]
  rw [h0]
  have : ∑ j ∈ Ico 1 B, aw j = (∑ j ∈ Ico 1 B, (1 : ℝ) / j) / 2 := by
    rw [Finset.sum_div]; refine sum_congr rfl (fun j hj => ?_)
    have : j ≠ 0 := by simp at hj; omega
    simp only [aw, this, if_false]
    field_simp
  rw [this]
  have hsub : ∑ j ∈ Ico 1 B, (1 : ℝ) / j ≤ ∑ j ∈ Icc 1 B, (1 : ℝ) / j := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro k; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
    · intros; positivity
  have := IntervalFourierAux.harm_le B
  linarith

lemma sum_dir_le (B D h0 : ℕ) (hB : 1 ≤ B) (hD : 1 ≤ D) (hh : h0 < D) :
    ∑ j ∈ range B, ‖dir B (B * D) (D * j + h0)‖ ≤ 3 + Real.log B := by
  have h1 : ∑ j ∈ range B, ‖dir B (B * D) (D * j + h0)‖
      ≤ ∑ j ∈ range B, (aw j + aw (B - 1 - j)) :=
    sum_le_sum (fun j hj => norm_dir_le_aw B D j h0 hB hD (mem_range.1 hj) hh)
  rw [sum_add_distrib, Finset.sum_range_reflect aw B] at h1
  have := sum_aw B hB
  linarith

lemma parseval_range (D : ℕ) (hD : 1 ≤ D) (G : ℕ → ℂ) :
    ∑ k ∈ range D, ‖ghat D G k‖ ^ 2 = (1 / (D : ℝ)) * ∑ u ∈ range D, ‖G u‖ ^ 2 := by
  have hDc : (D : ℂ) ≠ 0 := by exact_mod_cast (show D ≠ 0 by omega)
  have nsq : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * conj z := by
    intro z; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have key : ∀ k : ℕ, ghat D G k * conj (ghat D G k) = (1 / (D : ℂ)) ^ 2 *
      ∑ u ∈ range D, ∑ u' ∈ range D,
        G u * conj (G u') * e ((k : ℝ) * (((u' : ℤ) - u : ℤ) : ℝ) / D) := by
    intro k
    unfold ghat
    rw [map_mul, map_sum]
    have hc : conj (1 / (D : ℂ)) = 1 / (D : ℂ) := by simp
    rw [hc]
    rw [show 1 / (D : ℂ) * (∑ u ∈ range D, G u * e (-((k : ℝ) * u / D))) *
          (1 / (D : ℂ) * ∑ u' ∈ range D, conj (G u' * e (-((k : ℝ) * u' / D))))
        = (1 / (D : ℂ)) ^ 2 * ((∑ u ∈ range D, G u * e (-((k : ℝ) * u / D))) *
          ∑ u' ∈ range D, conj (G u' * e (-((k : ℝ) * u' / D)))) by ring]
    rw [Finset.sum_mul_sum]
    refine congrArg _ (sum_congr rfl (fun u _ => sum_congr rfl (fun u' _ => ?_)))
    rw [map_mul, conj_e, show G u * e (-((k : ℝ) * u / D)) * (conj (G u') * e (-(-((k : ℝ) * u' / D))))
        = G u * conj (G u') * (e (-((k : ℝ) * u / D)) * e (-(-((k : ℝ) * u' / D)))) by ring,
      ← e_add']
    refine congrArg _ (congrArg e ?_)
    push_cast; ring
  have inner : ∀ u ∈ range D, ∑ k ∈ range D, ∑ u' ∈ range D,
      G u * conj (G u') * e ((k : ℝ) * (((u' : ℤ) - u : ℤ) : ℝ) / D) = D * (G u * conj (G u)) := by
    intro u hu
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, orth D hD]
    rw [Finset.sum_eq_single u]
    · simp only [sub_self, dvd_zero, if_true]; ring
    · intro u' hu' hne
      rw [if_neg]
      · simp
      intro hd
      apply hne
      have h1 : u ≡ u' [MOD D] := (Nat.modEq_iff_dvd).2 hd
      rw [mem_range] at hu hu'
      have := h1
      unfold Nat.ModEq at this
      rwa [Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hu', eq_comm] at this
    · intro h; exact absurd hu h
  apply Complex.ofReal_injective
  push_cast
  simp_rw [← Complex.ofReal_pow, nsq, key]
  rw [← Finset.mul_sum, Finset.sum_comm, sum_congr rfl inner, ← Finset.mul_sum]
  field_simp

lemma sum_ghat_le (D : ℕ) (hD : 1 ≤ D) (G : ℕ → ℂ) (hG : ∀ u, ‖G u‖ ≤ 1) :
    ∑ k ∈ range D, ‖ghat D G k‖ ≤ Real.sqrt D := by
  have hpar := parseval_range D hD G
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  have h2 : ∑ k ∈ range D, ‖ghat D G k‖ ^ 2 ≤ 1 := by
    rw [hpar]
    have : ∑ u ∈ range D, ‖G u‖ ^ 2 ≤ D := by
      calc ∑ u ∈ range D, ‖G u‖ ^ 2 ≤ ∑ u ∈ range D, (1 : ℝ) := sum_le_sum (fun u _ => by
              have := hG u; have := norm_nonneg (G u); nlinarith)
        _ = D := by simp
    rw [div_mul_eq_mul_div, one_mul, div_le_one hDr]; exact this
  have hcs := sq_sum_le_card_mul_sum_sq (s := range D) (f := fun k => ‖ghat D G k‖)
  rw [card_range] at hcs
  have hnn : 0 ≤ ∑ k ∈ range D, ‖ghat D G k‖ := sum_nonneg (fun _ _ => norm_nonneg _)
  rw [← Real.sqrt_sq hnn]
  apply Real.sqrt_le_sqrt
  nlinarith

lemma sum_coef_le (B D : ℕ) (hB : 1 ≤ B) (hD : 1 ≤ D) (F G : ℕ → ℂ)
    (hFG : ∀ u v, v < B → F (B * u + v) = G u) (hG : ∀ u, ‖G u‖ ≤ 1) :
    ∑ k ∈ range (B * D), ‖coef (B * D) F k‖ ≤ Real.sqrt D * (3 + Real.log B) := by
  simp_rw [coef_factor B D hB hD F G hFG, norm_mul]
  rw [show range (B * D) = range (D * B) by rw [mul_comm], sum_range_mul_split D B]
  simp_rw [ghat_periodic D hD G]
  rw [Finset.sum_comm]
  have hl : 0 ≤ 3 + Real.log B := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ B by exact_mod_cast hB); linarith
  calc ∑ h0 ∈ range D, ∑ j ∈ range B, ‖ghat D G h0‖ * ‖dir B (B * D) (D * j + h0)‖
      = ∑ h0 ∈ range D, ‖ghat D G h0‖ * ∑ j ∈ range B, ‖dir B (B * D) (D * j + h0)‖ := by
        simp_rw [Finset.mul_sum]
    _ ≤ ∑ h0 ∈ range D, ‖ghat D G h0‖ * (3 + Real.log B) := by
        apply sum_le_sum; intro h0 hh0
        exact mul_le_mul_of_nonneg_left (sum_dir_le B D h0 hB hD (mem_range.1 hh0)) (norm_nonneg _)
    _ = (∑ h0 ∈ range D, ‖ghat D G h0‖) * (3 + Real.log B) := by rw [Finset.sum_mul]
    _ ≤ Real.sqrt D * (3 + Real.log B) :=
        mul_le_mul_of_nonneg_right (sum_ghat_le D hD G hG) hl

/-! ## B. The middle-block function on `ℤ/b^{j₂}ℤ` -/

/-- The digit vector `(ε_0(u), …, ε_{m-1}(u))`. -/
def digitsF (b m u : ℕ) : Fin m → ℕ := fun i => u / b ^ (i : ℕ) % b

lemma blockFn_split (b j1 m : ℕ) (Ψ : (Fin m → ℕ) → ℂ) (hb : 1 ≤ b) (u v : ℕ)
    (hv : v < b ^ j1) : blockFn b j1 m Ψ (b ^ j1 * u + v) = Ψ (digitsF b m u) := by
  unfold blockFn digitsF digitAt
  congr 1
  funext i
  have hpos : 0 < b ^ j1 := pow_pos (by omega) _
  have h1 : (b ^ j1 * u + v) / b ^ j1 = u := by
    rw [add_comm, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hv, zero_add]
  rw [pow_add, ← Nat.div_div_eq_div_mul, h1]

lemma blockFn_periodic (b j1 m : ℕ) (Ψ : (Fin m → ℕ) → ℂ) (hb : 1 ≤ b) (n : ℕ) :
    blockFn b j1 m Ψ n = blockFn b j1 m Ψ (n % (b ^ j1 * b ^ m)) := by
  unfold blockFn digitAt
  congr 1
  funext i
  have hi : (i : ℕ) < m := i.isLt
  have hP : b ^ j1 * b ^ m = b ^ (j1 + i) * b ^ (m - i) := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  rw [hP, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd]
  exact dvd_pow_self b (by omega)

lemma digitsF_inj (b : ℕ) (hb : 1 ≤ b) : ∀ (m u u' : ℕ), u < b ^ m → u' < b ^ m →
    digitsF b m u = digitsF b m u' → u = u' := by
  intro m
  induction m with
  | zero => intro u u' hu hu' _; simp at hu hu'; omega
  | succ m ih =>
    intro u u' hu hu' hd
    have hdi : ∀ i < m + 1, u / b ^ i % b = u' / b ^ i % b := by
      intro i hi; exact congrFun hd ⟨i, hi⟩
    have h0 : u % b = u' % b := by simpa using hdi 0 (by omega)
    have hq : u / b = u' / b := by
      apply ih
      · rw [Nat.div_lt_iff_lt_mul (by omega), ← pow_succ]; exact hu
      · rw [Nat.div_lt_iff_lt_mul (by omega), ← pow_succ]; exact hu'
      · funext i
        unfold digitsF
        rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← pow_succ']
        exact hdi (i + 1) (by omega)
    rw [← Nat.div_add_mod u b, ← Nat.div_add_mod u' b, hq, h0]

lemma sum_digits_eq (b m : ℕ) (hb : 1 ≤ b) (Ψ : (Fin m → ℕ) → ℂ) :
    ∑ u ∈ range (b ^ m), Ψ (digitsF b m u)
      = ∑ t ∈ Fintype.piFinset (fun _ : Fin m => range b), Ψ t := by
  have hinj : Set.InjOn (digitsF b m) (range (b ^ m) : Set ℕ) := by
    intro u hu u' hu' h
    exact digitsF_inj b hb m u u' (mem_range.1 hu) (mem_range.1 hu') h
  have hsub : (range (b ^ m)).image (digitsF b m) ⊆ Fintype.piFinset (fun _ : Fin m => range b) := by
    intro t ht
    rw [mem_image] at ht
    obtain ⟨u, _, rfl⟩ := ht
    rw [Fintype.mem_piFinset]
    intro i; rw [mem_range]; exact Nat.mod_lt _ (by omega)
  have hcard : (Fintype.piFinset (fun _ : Fin m => range b)).card ≤ ((range (b ^ m)).image (digitsF b m)).card := by
    rw [card_image_of_injOn hinj, Fintype.card_piFinset]
    simp
  have heq := Finset.eq_of_subset_of_card_le hsub hcard
  rw [← heq, sum_image hinj]

lemma blockMean_eq (b m : ℕ) (hb : 1 ≤ b) (Ψ : (Fin m → ℕ) → ℂ) :
    blockMean b m Ψ = (1 / ((b ^ m : ℕ) : ℂ)) * ∑ u ∈ range (b ^ m), Ψ (digitsF b m u) := by
  rw [sum_digits_eq b m hb, blockMean]; push_cast; ring

lemma blockFn_expand (b j1 m : ℕ) (Ψ : (Fin m → ℕ) → ℂ) (hb : 1 ≤ b) (n : ℕ) :
    blockFn b j1 m Ψ n - blockMean b m Ψ
      = ∑ h ∈ Ico 1 (b ^ j1 * b ^ m), coef (b ^ j1 * b ^ m) (blockFn b j1 m Ψ) h
          * e ((h : ℝ) * n / ((b ^ j1 * b ^ m : ℕ) : ℝ)) := by
  have hB : 1 ≤ b ^ j1 := Nat.one_le_pow _ _ (by omega)
  have hD : 1 ≤ b ^ m := Nat.one_le_pow _ _ (by omega)
  have hP : 1 ≤ b ^ j1 * b ^ m := Nat.one_le_iff_ne_zero.mpr (by positivity)
  rw [dft_expand (b ^ j1 * b ^ m) hP _ (blockFn_periodic b j1 m Ψ hb) n,
    Finset.sum_range_eq_add_Ico _ (by omega : 0 < b ^ j1 * b ^ m)]
  have h0 : coef (b ^ j1 * b ^ m) (blockFn b j1 m Ψ) 0 = blockMean b m Ψ := by
    rw [coef_factor (b ^ j1) (b ^ m) hB hD _ (fun u => Ψ (digitsF b m u))
      (fun u v hv => blockFn_split b j1 m Ψ hb u v hv), dir_zero _ _ hB, mul_one,
      blockMean_eq b m hb, ghat]
    refine congrArg _ (sum_congr rfl (fun u _ => ?_))
    simp [e_zero']
  rw [h0]
  simp [e_zero']

/-! ## C. Heights of the surviving frequencies -/

lemma dvd_of_small (b j1 m h j : ℕ) (hb : 2 ≤ b) (hh : h ≠ 0) (hj : j ≠ 0)
    (hdiv : b ^ (j1 + m) ∣ j * h)
    (hsmall : ∀ p ∈ b.primeFactors, j < p ^ (b.factorization p * j1)) : b ^ m ∣ h := by
  have hbm : b ^ m ≠ 0 := pow_ne_zero _ (by omega)
  rw [← Nat.factorization_le_iff_dvd hbm hh]
  intro p
  rw [Nat.factorization_pow]
  simp only [Finsupp.smul_apply, smul_eq_mul]
  by_cases hp : p ∈ b.primeFactors
  · have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have h1 : (b ^ (j1 + m)).factorization p ≤ (j * h).factorization p :=
      (Nat.factorization_le_iff_dvd (pow_ne_zero _ (by omega)) (mul_ne_zero hj hh)).2 hdiv p
    rw [Nat.factorization_pow, Nat.factorization_mul hj hh] at h1
    simp only [Finsupp.smul_apply, smul_eq_mul, Finsupp.add_apply] at h1
    have h2 : p ^ (j.factorization p) ≤ j := Nat.ordProj_le p hj
    have h3 : j.factorization p < b.factorization p * j1 := by
      have := lt_of_le_of_lt h2 (hsmall p hp)
      exact (pow_lt_pow_iff_right₀ hpp.one_lt).1 this
    nlinarith [h1, h3]
  · have : b.factorization p = 0 := by
      rw [Nat.factorization_eq_zero_iff]
      simp only [Nat.mem_primeFactors, not_and] at hp
      by_cases hpp : p.Prime
      · right; left; intro hd; exact hp hpp hd (by omega)
      · left; exact hpp
    simp [this]

lemma small_of_rpow (b : ℕ) (hb : 2 ≤ b) (cm : ℝ) (hcm : IsCmin b cm) (j1 : ℕ) (R : ℝ) (j : ℕ)
    (hj : (j : ℝ) < R) (hR : R ≤ (b : ℝ) ^ (cm * j1)) :
    ∀ p ∈ b.primeFactors, j < p ^ (b.factorization p * j1) := by
  intro p hp
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hb1 : (1 : ℝ) < b := by exact_mod_cast hb
  have hlogb : 0 < Real.log b := Real.log_pos hb1
  have hp1 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
  have hc := hcm.1 p hp
  have hc' : cm * Real.log b ≤ (b.factorization p : ℝ) * Real.log p := by
    rwa [le_div_iff₀ hlogb] at hc
  have hmul := mul_le_mul_of_nonneg_left hc' (Nat.cast_nonneg j1 : (0 : ℝ) ≤ j1)
  have key : (b : ℝ) ^ (cm * j1) ≤ ((p ^ (b.factorization p * j1) : ℕ) : ℝ) := by
    rw [Real.rpow_def_of_pos (by linarith)]
    push_cast
    rw [← Real.exp_log (pow_pos hp1 (b.factorization p * j1)), Real.log_pow]
    apply Real.exp_le_exp.2
    push_cast
    nlinarith [hmul]
  exact_mod_cast (lt_of_lt_of_le hj (hR.trans key))

lemma dnint_ge_of_not_dvd (P : ℕ) (hP : 1 ≤ P) (z : ℤ) (hz : ¬ (P : ℤ) ∣ z) :
    1 / (P : ℝ) ≤ dnint ((z : ℝ) / P) := by
  unfold dnint
  have hPr : (0 : ℝ) < P := by exact_mod_cast hP
  set r := round ((z : ℝ) / P)
  have h1 : (z : ℝ) / P - r = ((z - P * r : ℤ) : ℝ) / P := by push_cast; field_simp
  rw [h1, abs_div, abs_of_pos hPr]
  apply div_le_div_of_nonneg_right _ hPr.le
  have hne : z - P * r ≠ 0 := by
    intro h; apply hz; exact ⟨r, by linarith⟩
  have : (1 : ℤ) ≤ |z - P * r| := Int.one_le_abs hne
  have h2 : ((1 : ℤ) : ℝ) ≤ ((|z - P * r| : ℤ) : ℝ) := by exact_mod_cast this
  push_cast at h2 ⊢
  exact h2

lemma height_ok (b j1 m h : ℕ) (hb : 2 ≤ b) (cm : ℝ) (hcm : IsCmin b cm)
    (hh1 : 1 ≤ h) (hhP : h < b ^ j1 * b ^ m) (hnd : ¬ b ^ m ∣ h)
    (M σ : ℝ) (hM : 1 ≤ M) (h1 : M ^ σ ≤ (b : ℝ) ^ (cm * j1))
    (h2 : ((b ^ j1 * b ^ m : ℕ) : ℝ) ≤ M ^ (1 - σ)) :
    heightAtLeast M ((h : ℝ) / ((b ^ j1 * b ^ m : ℕ) : ℝ)) (M ^ σ) := by
  intro j hj
  set P := b ^ j1 * b ^ m with hPdef
  have hP1 : 1 ≤ P := by omega
  have hPr : (0 : ℝ) < P := by exact_mod_cast hP1
  have hMpos : 0 < M := by linarith
  have hdn : 0 ≤ dnint ((j : ℝ) * (h / P)) := abs_nonneg _
  by_cases hjR : M ^ σ ≤ j
  · nlinarith [mul_nonneg hMpos.le hdn]
  · push_neg at hjR
    by_cases hd : (P : ℤ) ∣ ((j * h : ℕ) : ℤ)
    · exfalso
      apply hnd
      have hd' : b ^ (j1 + m) ∣ j * h := by rw [pow_add]; exact_mod_cast hd
      exact dvd_of_small b j1 m h j hb (by omega) (by omega) hd'
        (small_of_rpow b hb cm hcm j1 (M ^ σ) j hjR h1)
    · have hlb := dnint_ge_of_not_dvd P hP1 ((j * h : ℕ) : ℤ) hd
      have heq : (((j * h : ℕ) : ℤ) : ℝ) / P = (j : ℝ) * (h / P) := by push_cast; ring
      rw [heq] at hlb
      have hMP : M ^ σ ≤ M / P := by
        rw [le_div_iff₀ hPr]
        have hs0 : 0 ≤ M ^ σ := Real.rpow_nonneg hMpos.le _
        calc M ^ σ * P ≤ M ^ σ * M ^ (1 - σ) := by gcongr
          _ = M := by rw [← Real.rpow_add hMpos]; simp
      have h3 : M / P ≤ M * dnint ((j : ℝ) * (h / P)) := by
        rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hlb hMpos.le
      have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      linarith

/-! ## D. Progression sums from `thm:interior` on dyadic shells -/

/-- What `interiorAt θ'` gives at one `σ'`, with constants `c, K`. -/
def IntBound (θ' σ' c K : ℝ) : Prop :=
  ∀ (N Q ξ : ℝ), 2 ≤ N → 1 / 2 ≤ Q → Q ≤ N ^ θ' → heightAtLeast N ξ (N ^ σ') →
    ∀ f ∈ ({vonMangoldtC, moebiusC, liouville, primeInd} : Set (ℕ → ℂ)),
    ∀ (a : ℕ → ℕ), (∀ q, Nat.Coprime (a q) q) →
    ∀ (L U : ℕ → ℝ), (∀ q, N ≤ L q ∧ U q ≤ 2 * N) →
      SfChoice f N Q ξ a L U ≤ K * N ^ (1 - c)

/-- `Σ_{n ≤ y_q, n ≡ a_q (q)} f(n) e(ξ n)`. -/
def progSum (f : ℕ → ℂ) (ξ : ℝ) (y a : ℕ → ℕ) (q : ℕ) : ℂ :=
  ∑ n ∈ Icc 1 (y q), if n ≡ a q [MOD q] then f n * e (ξ * n) else 0

lemma dyadic_cover (Q0 : ℕ) (φ : ℕ → ℝ) (hφ : ∀ q, 0 ≤ φ q) :
    ∑ q ∈ Icc 1 Q0, φ q
      ≤ ∑ i ∈ range (Nat.log 2 Q0 + 2), ∑ q ∈ dyadic ((2 : ℝ) ^ i / 2), φ q := by
  have hmaps : ∀ q ∈ Icc 1 Q0, Nat.clog 2 q ∈ range (Nat.log 2 Q0 + 2) := by
    intro q hq
    rw [mem_Icc] at hq
    rw [mem_range]
    have h1 : q ≤ 2 ^ (Nat.log 2 Q0 + 1) :=
      le_trans hq.2 (Nat.lt_pow_succ_log_self (by norm_num) Q0).le
    have := Nat.clog_le_of_le_pow h1
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  apply sum_le_sum
  intro i _
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro q hq
    rw [mem_filter, mem_Icc] at hq
    obtain ⟨⟨hq1, _⟩, hqi⟩ := hq
    unfold dyadic
    rw [mem_Ioc]
    have h2 : (2 : ℝ) * ((2 : ℝ) ^ i / 2) = ((2 ^ i : ℕ) : ℝ) := by push_cast; ring
    rw [h2, Nat.floor_natCast]
    constructor
    · rcases Nat.eq_zero_or_pos i with h0 | hpos
      · rw [h0]; norm_num; omega
      · have hq2 : 1 < q := by
          by_contra hcon
          have : q = 1 := by omega
          rw [this] at hqi; simp at hqi; omega
        have h3 : (2 : ℝ) ^ i / 2 = ((2 ^ (i - 1) : ℕ) : ℝ) := by
          push_cast
          rw [show i = (i - 1) + 1 by omega, pow_succ]; simp
        rw [h3, Nat.floor_natCast]
        have := Nat.pow_pred_clog_lt_self 2 hq2
        rw [hqi] at this
        simpa using this
    · rw [← hqi]; exact Nat.le_pow_clog (by norm_num) q
  · intros; exact hφ _

lemma dyadic_Q_le (Q0 i : ℕ) (hQ0 : 1 ≤ Q0) (hi : i < Nat.log 2 Q0 + 2) :
    (2 : ℝ) ^ i / 2 ≤ Q0 := by
  have h1 : 2 ^ i ≤ 2 * 2 ^ Nat.log 2 Q0 := by
    rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 := Nat.pow_log_le_self 2 (show Q0 ≠ 0 by omega)
  have h3 : (2 : ℝ) ^ i ≤ 2 * Q0 := by exact_mod_cast le_trans h1 (by omega)
  linarith

lemma sum_ite_ext (s t : Finset ℕ) (P1 P2 : ℕ → Prop) [DecidablePred P1] [DecidablePred P2]
    (φ : ℕ → ℂ) (h : ∀ n, (n ∈ s ∧ P1 n) ↔ (n ∈ t ∧ P2 n)) :
    ∑ n ∈ s, (if P1 n then φ n else 0) = ∑ n ∈ t, (if P2 n then φ n else 0) := by
  rw [← sum_filter, ← sum_filter]
  refine sum_congr ?_ (fun _ _ => rfl)
  ext n; simp only [mem_filter]; exact h n

lemma shell_split (S : Finset ℕ) (R : ℕ → Prop) [DecidablePred R] (φ : ℕ → ℂ) (X : ℕ → ℝ)
    (hX : ∀ k, X (k + 1) ≤ X k) (hS : ∀ n ∈ S, (n : ℝ) ≤ X 0) (K : ℕ) :
    ∑ n ∈ S, (if R n then φ n else 0)
      = ∑ n ∈ S, (if (n : ℝ) ≤ X K ∧ R n then φ n else 0)
        + ∑ k ∈ range K, ∑ n ∈ S, (if (X (k + 1) < n ∧ (n : ℝ) ≤ X k) ∧ R n then φ n else 0) := by
  induction K with
  | zero =>
    simp only [range_zero, sum_empty, add_zero]
    refine sum_congr rfl (fun n hn => ?_)
    have := hS n hn
    by_cases hR : R n <;> simp [hR, this]
  | succ K ih =>
    rw [ih, sum_range_succ]
    have key : (∑ n ∈ S, if (n : ℝ) ≤ X K ∧ R n then φ n else 0)
        = (∑ n ∈ S, if (n : ℝ) ≤ X (K + 1) ∧ R n then φ n else 0)
          + ∑ n ∈ S, (if (X (K + 1) < n ∧ (n : ℝ) ≤ X K) ∧ R n then φ n else 0) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl (fun n _ => ?_)
      have hXK := hX K
      by_cases h1 : (n : ℝ) ≤ X (K + 1)
      · have h2 : (n : ℝ) ≤ X K := le_trans h1 hXK
        have h3 : ¬ X (K + 1) < n := not_lt.2 h1
        by_cases hR : R n <;> simp [h1, h2, h3, hR]
      · have h3 : X (K + 1) < n := lt_of_not_ge h1
        by_cases h2 : (n : ℝ) ≤ X K <;> by_cases hR : R n <;> simp [h1, h2, h3, hR]
    rw [key]; ring

lemma card_prog_le (Y q a : ℕ) (hq : 1 ≤ q) :
    (((Icc 1 Y).filter (fun n => n ≡ a [MOD q])).card : ℝ) ≤ (Y : ℝ) / q + 1 := by
  have hinj : Set.InjOn (fun n => n / q) (((Icc 1 Y).filter (fun n => n ≡ a [MOD q])) : Set ℕ) := by
    intro n hn n' hn' h
    simp only [coe_filter, Set.mem_setOf_eq, mem_Icc] at hn hn'
    have hm : n % q = n' % q := hn.2.trans hn'.2.symm
    simp only at h
    rw [← Nat.div_add_mod n q, ← Nat.div_add_mod n' q, h, hm]
  have hmaps : ∀ n ∈ (Icc 1 Y).filter (fun n => n ≡ a [MOD q]), n / q ∈ range (Y / q + 1) := by
    intro n hn
    rw [mem_filter, mem_Icc] at hn
    rw [mem_range]
    exact Nat.lt_succ_of_le (Nat.div_le_div_right hn.1.2)
  have hc := Finset.card_le_card_of_injOn _ hmaps hinj
  rw [card_range] at hc
  have h1 : (((Icc 1 Y).filter (fun n => n ≡ a [MOD q])).card : ℝ) ≤ ((Y / q : ℕ) : ℝ) + 1 := by
    exact_mod_cast hc
  have h2 : ((Y / q : ℕ) : ℝ) ≤ (Y : ℝ) / q := Nat.cast_div_le
  linarith

lemma norm_f_le (f : ℕ → ℂ) (hf : f ∈ ({vonMangoldtC, moebiusC, liouville} : Set (ℕ → ℂ)))
    (N n : ℕ) (hn1 : 1 ≤ n) (hnN : n ≤ N) : ‖f n‖ ≤ 1 + Real.log N := by
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast (le_trans hn1 hnN))
  rcases hf with rfl | rfl | rfl
  · unfold vonMangoldtC
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    have h1 := ArithmeticFunction.vonMangoldt_le_log (n := n)
    have h2 : Real.log n ≤ Real.log N :=
      Real.log_le_log (by exact_mod_cast hn1) (by exact_mod_cast hnN)
    linarith
  · unfold moebiusC
    have : ‖((ArithmeticFunction.moebius n : ℤ) : ℂ)‖ = |((ArithmeticFunction.moebius n : ℤ) : ℝ)| := by
      rw [Complex.norm_intCast]
    rw [this]
    have h1 : |(ArithmeticFunction.moebius n : ℤ)| ≤ 1 := ArithmeticFunction.abs_moebius_le_one
    have h2 : |((ArithmeticFunction.moebius n : ℤ) : ℝ)| ≤ 1 := by exact_mod_cast h1
    linarith
  · unfold liouville
    simp only [norm_pow, norm_neg, norm_one, one_pow]
    linarith

lemma shell_eq (f : ℕ → ℂ) (ξ : ℝ) (y a : ℕ → ℕ) (q : ℕ) (M : ℝ) (hM : 0 < M) :
    (∑ n ∈ Icc 1 (y q), if (M < n ∧ (n : ℝ) ≤ 2 * M) ∧ n ≡ a q [MOD q]
        then f n * e (ξ * n) else 0)
      = ∑ n ∈ Icc ⌈M⌉₊ ⌊2 * M⌋₊,
          if ((⌊M⌋₊ : ℝ) + 1) ≤ n ∧ (n : ℝ) ≤ min (y q : ℝ) (2 * M) ∧ n ≡ a q [MOD q]
          then f n * e (ξ * n) else 0 := by
  apply sum_ite_ext
  intro n
  simp only [mem_Icc, le_min_iff]
  constructor
  · rintro ⟨⟨_, hny⟩, ⟨h1, h2⟩, hR⟩
    have hfl : ⌊M⌋₊ < n := (Nat.floor_lt hM.le).2 h1
    refine ⟨⟨Nat.ceil_le.2 h1.le, (Nat.le_floor_iff (by linarith)).2 h2⟩, ?_, ⟨?_, h2⟩, hR⟩
    · exact_mod_cast (show ⌊M⌋₊ + 1 ≤ n by omega)
    · exact_mod_cast hny
  · rintro ⟨⟨_, _⟩, hL, ⟨hny, h2⟩, hR⟩
    have hfl : ⌊M⌋₊ < n := by
      have : ((⌊M⌋₊ + 1 : ℕ) : ℝ) ≤ n := by push_cast; exact hL
      have : ⌊M⌋₊ + 1 ≤ n := by exact_mod_cast this
      omega
    refine ⟨⟨by omega, by exact_mod_cast hny⟩, ⟨(Nat.floor_lt hM.le).1 hfl, h2⟩, hR⟩

lemma prog_bound (θ θ' σ' c K : ℝ) (hIB : IntBound θ' σ' c K) (hc1 : c ≤ 1) (hK : 0 ≤ K)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hθ'0 : 0 ≤ θ')
    (N : ℕ) (X0 : ℝ) (hX0 : 2 ≤ X0) (hX0N : X0 ≤ N) (hθ : (N : ℝ) ^ θ ≤ X0 ^ θ')
    (ξ : ℝ) (hξ : ∀ M : ℝ, X0 ≤ M → M ≤ N → heightAtLeast M ξ (M ^ σ'))
    (f : ℕ → ℂ) (hf : f ∈ ({vonMangoldtC, moebiusC, liouville} : Set (ℕ → ℂ)))
    (a : ℕ → ℕ) (ha : ∀ q, Nat.Coprime (a q) q) (y : ℕ → ℕ) (hy : ∀ q, y q ≤ N) :
    ∑ q ∈ Icc 1 ⌊(N : ℝ) ^ θ⌋₊, ‖progSum f ξ y a q‖
      ≤ (1 + Real.log N) * (2 * X0 * (1 + Real.log N) + (N : ℝ) ^ θ)
        + (Real.log N / Real.log 2) *
            ((2 + Real.log N / Real.log 2) * (K * (N : ℝ) ^ (1 - c))) := by
  have hN1 : (1 : ℝ) ≤ N := by linarith
  have hNpos : (0 : ℝ) < N := by linarith
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg hN1
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hf' : f ∈ ({vonMangoldtC, moebiusC, liouville, primeInd} : Set (ℕ → ℂ)) := by
    rcases hf with rfl | rfl | rfl <;> simp
  set Q0 := ⌊(N : ℝ) ^ θ⌋₊ with hQ0
  have hNθ1 : (1 : ℝ) ≤ (N : ℝ) ^ θ := Real.one_le_rpow hN1 hθ0
  have hQ01 : 1 ≤ Q0 := by
    rw [hQ0]; exact (Nat.le_floor_iff (by linarith)).2 (by exact_mod_cast hNθ1)
  have hQ0le : (Q0 : ℝ) ≤ (N : ℝ) ^ θ := Nat.floor_le (by linarith)
  have hNθN : (N : ℝ) ^ θ ≤ N := by
    calc (N : ℝ) ^ θ ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 hθ1
      _ = N := Real.rpow_one _
  have hlogQ0 : Real.log Q0 ≤ Real.log N :=
    Real.log_le_log (by exact_mod_cast hQ01) (le_trans hQ0le hNθN)
  -- shells
  set X : ℕ → ℝ := fun k => (N : ℝ) / 2 ^ k with hXdef
  have hX : ∀ k, X (k + 1) ≤ X k := by
    intro k; simp only [hXdef]
    apply div_le_div_of_nonneg_left hNpos.le (by positivity)
    rw [pow_succ]; have : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num); nlinarith
  have hXanti : Antitone X := antitone_nat_of_succ_le hX
  have hX2 : ∀ k, X k = 2 * X (k + 1) := by
    intro k; simp only [hXdef]; rw [pow_succ]; field_simp
  set r : ℝ := (N : ℝ) / X0 with hr
  have hr1 : 1 ≤ r := by rw [hr, le_div_iff₀ (by linarith)]; linarith
  have hfr1 : 1 ≤ ⌊r⌋₊ := (Nat.le_floor_iff (by linarith)).2 (by exact_mod_cast hr1)
  set Ks := Nat.log 2 ⌊r⌋₊ with hKs
  have hpowKs : ((2 : ℝ) ^ Ks) ≤ r := by
    have h1 := Nat.pow_log_le_self 2 (show ⌊r⌋₊ ≠ 0 by omega)
    have h2 : ((2 ^ Ks : ℕ) : ℝ) ≤ (⌊r⌋₊ : ℝ) := by exact_mod_cast h1
    push_cast at h2
    exact le_trans h2 (Nat.floor_le (by linarith))
  have hpowKs' : r < (2 : ℝ) ^ (Ks + 1) := by
    have h1 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) ⌊r⌋₊
    have h2 : ((⌊r⌋₊ : ℕ) : ℝ) + 1 ≤ ((2 ^ (Ks + 1) : ℕ) : ℝ) := by exact_mod_cast h1
    push_cast at h2
    have := Nat.lt_floor_add_one r
    linarith
  have hXKs_lo : X0 ≤ X Ks := by
    simp only [hXdef]
    rw [le_div_iff₀ (by positivity)]
    have : X0 * r = N := by rw [hr]; field_simp
    nlinarith [hpowKs, (show (0 : ℝ) ≤ X0 by linarith)]
  have hXKs_hi : X Ks ≤ 2 * X0 := by
    simp only [hXdef]
    rw [div_le_iff₀ (by positivity)]
    have : X0 * r = N := by rw [hr]; field_simp
    have h3 : (2 : ℝ) ^ (Ks + 1) = 2 * 2 ^ Ks := by rw [pow_succ]; ring
    nlinarith [hpowKs', (show (0 : ℝ) ≤ X0 by linarith)]
  have hKs_le : (Ks : ℝ) ≤ Real.log N / Real.log 2 := by
    rw [le_div_iff₀ hlog2]
    have h1 : (2 : ℝ) ^ Ks ≤ N := by
      refine le_trans hpowKs ?_
      rw [hr, div_le_iff₀ (by linarith)]; nlinarith
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_pow] at h2
    linarith
  -- q blocks
  set I := Nat.log 2 Q0 + 2 with hI
  have hI_le : (I : ℝ) ≤ 2 + Real.log N / Real.log 2 := by
    have h1 := Nat.pow_log_le_self 2 (show Q0 ≠ 0 by omega)
    have h2 : (2 : ℝ) ^ (Nat.log 2 Q0) ≤ Q0 := by exact_mod_cast h1
    have h3 := Real.log_le_log (by positivity) h2
    rw [Real.log_pow] at h3
    have h4 : (Nat.log 2 Q0 : ℝ) ≤ Real.log N / Real.log 2 := by
      rw [le_div_iff₀ hlog2]; linarith
    rw [hI]; push_cast; linarith
  -- the decomposition of each progression sum
  set R : ℕ → ℕ → Prop := fun q n => n ≡ a q [MOD q] with hRdef
  set φ : ℕ → ℂ := fun n => f n * e (ξ * n) with hφ
  set T : ℕ → ℂ := fun q => ∑ n ∈ Icc 1 (y q), (if ((n : ℕ) : ℝ) ≤ X Ks ∧ R q n then φ n else 0)
  set Sh : ℕ → ℕ → ℂ := fun k q => ∑ n ∈ Icc 1 (y q),
    (if (X (k + 1) < ((n : ℕ) : ℝ) ∧ ((n : ℕ) : ℝ) ≤ X k) ∧ R q n then φ n else 0)
  have hdec : ∀ q, progSum f ξ y a q = T q + ∑ k ∈ range Ks, Sh k q := by
    intro q
    have hS : ∀ n ∈ Icc 1 (y q), (n : ℝ) ≤ X 0 := by
      intro n hn; simp only [hXdef, pow_zero, div_one]
      rw [mem_Icc] at hn; exact_mod_cast le_trans hn.2 (hy q)
    exact shell_split (Icc 1 (y q)) (R q) φ X hX hS Ks
  have hB : ∀ n, 1 ≤ n → n ≤ N → ‖φ n‖ ≤ 1 + Real.log N := by
    intro n h1 h2
    simp only [hφ, norm_mul, norm_e', mul_one]
    exact norm_f_le f hf N n h1 h2
  -- trivial part
  have htriv : ∀ q ∈ Icc 1 Q0, ‖T q‖ ≤ (1 + Real.log N) * (2 * X0 / q + 1) := by
    intro q hq
    rw [mem_Icc] at hq
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq.1
    have h1 : ‖T q‖ ≤ ∑ n ∈ Icc 1 (y q),
        (if ((n : ℕ) : ℝ) ≤ X Ks ∧ R q n then (1 + Real.log N) else 0) := by
      refine (norm_sum_le _ _).trans (sum_le_sum (fun n hn => ?_))
      rw [mem_Icc] at hn
      split_ifs
      · exact hB n hn.1 (le_trans hn.2 (hy q))
      · simp
    have h2 : (∑ n ∈ Icc 1 (y q), (if ((n : ℕ) : ℝ) ≤ X Ks ∧ R q n then (1 + Real.log N) else 0))
        = (1 + Real.log N) * (((Icc 1 (y q)).filter (fun n : ℕ => (n : ℝ) ≤ X Ks ∧ R q n)).card : ℝ) := by
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    have h3 : (Icc 1 (y q)).filter (fun n : ℕ => (n : ℝ) ≤ X Ks ∧ R q n)
        ⊆ (Icc 1 ⌊X Ks⌋₊).filter (fun n => n ≡ a q [MOD q]) := by
      intro n hn
      simp only [mem_filter, mem_Icc] at hn ⊢
      refine ⟨⟨hn.1.1, (Nat.le_floor_iff (le_trans (by linarith) hXKs_lo)).2 hn.2.1⟩, hn.2.2⟩
    have h4 := card_prog_le ⌊X Ks⌋₊ q (a q) hq.1
    have h5 : (((Icc 1 (y q)).filter (fun n : ℕ => (n : ℝ) ≤ X Ks ∧ R q n)).card : ℝ)
        ≤ ((Icc 1 ⌊X Ks⌋₊).filter (fun n => n ≡ a q [MOD q])).card := by
      exact_mod_cast card_le_card h3
    have h6 : ((⌊X Ks⌋₊ : ℕ) : ℝ) / q ≤ 2 * X0 / q := by
      apply div_le_div_of_nonneg_right _ (by linarith)
      exact le_trans (Nat.floor_le (by linarith)) hXKs_hi
    rw [h2] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
    linarith
  have htriv_sum : ∑ q ∈ Icc 1 Q0, ‖T q‖
      ≤ (1 + Real.log N) * (2 * X0 * (1 + Real.log N) + (N : ℝ) ^ θ) := by
    refine (sum_le_sum htriv).trans ?_
    rw [← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    rw [sum_add_distrib]
    have hh := IntervalFourierAux.harm_le Q0
    have e1 : ∑ q ∈ Icc 1 Q0, 2 * X0 / (q : ℝ) = 2 * X0 * ∑ q ∈ Icc 1 Q0, (1 : ℝ) / q := by
      rw [mul_sum]; refine sum_congr rfl (fun q _ => ?_); ring
    have e2 : ∑ q ∈ Icc 1 Q0, (1 : ℝ) = Q0 := by simp
    rw [e1, e2]
    have : 2 * X0 * ∑ q ∈ Icc 1 Q0, (1 : ℝ) / q ≤ 2 * X0 * (1 + Real.log N) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  -- shells
  have hshell : ∀ k ∈ range Ks, ∑ q ∈ Icc 1 Q0, ‖Sh k q‖
      ≤ (2 + Real.log N / Real.log 2) * (K * (N : ℝ) ^ (1 - c)) := by
    intro k hk
    rw [mem_range] at hk
    set M := X (k + 1) with hM
    have hMlo : X0 ≤ M := le_trans hXKs_lo (hXanti (by omega))
    have hMhi : M ≤ N := by
      have := hXanti (show 0 ≤ k + 1 by omega)
      simp only [hXdef, pow_zero, div_one] at this
      exact this
    have hM2 : 2 ≤ M := le_trans hX0 hMlo
    have hMpos : 0 < M := by linarith
    have hcov := dyadic_cover Q0 (fun q => ‖Sh k q‖) (fun q => norm_nonneg _)
    refine hcov.trans ?_
    have hblock : ∀ i ∈ range I, ∑ q ∈ dyadic ((2 : ℝ) ^ i / 2), ‖Sh k q‖
        ≤ K * (N : ℝ) ^ (1 - c) := by
      intro i hi
      rw [mem_range] at hi
      have hQi := dyadic_Q_le Q0 i hQ01 hi
      have hQhalf : (1 : ℝ) / 2 ≤ (2 : ℝ) ^ i / 2 := by
        have : (1 : ℝ) ≤ 2 ^ i := one_le_pow₀ (by norm_num); linarith
      have hQle : (2 : ℝ) ^ i / 2 ≤ M ^ θ' := by
        refine le_trans hQi (le_trans hQ0le (le_trans hθ ?_))
        exact Real.rpow_le_rpow (by linarith) hMlo hθ'0
      have hLU : ∀ q : ℕ, M ≤ (fun _ : ℕ => ((⌊M⌋₊ : ℝ) + 1)) q ∧
          (fun q : ℕ => min (y q : ℝ) (2 * M)) q ≤ 2 * M := by
        intro q
        exact ⟨(Nat.lt_floor_add_one M).le, min_le_right _ _⟩
      have hS := hIB M ((2 : ℝ) ^ i / 2) ξ hM2 hQhalf hQle (hξ M hMlo hMhi) f hf' a ha
        (fun _ => ((⌊M⌋₊ : ℝ) + 1)) (fun q => min (y q : ℝ) (2 * M)) hLU
      have heq : ∑ q ∈ dyadic ((2 : ℝ) ^ i / 2), ‖Sh k q‖
          = SfChoice f M ((2 : ℝ) ^ i / 2) ξ a (fun _ => ((⌊M⌋₊ : ℝ) + 1))
              (fun q => min (y q : ℝ) (2 * M)) := by
        unfold SfChoice
        refine sum_congr rfl (fun q _ => ?_)
        have hSh : Sh k q = ∑ n ∈ Icc 1 (y q), if (M < n ∧ (n : ℝ) ≤ 2 * M) ∧ n ≡ a q [MOD q]
            then f n * e (ξ * n) else 0 := by
          simp only [Sh, hRdef, hφ]
          rw [← hX2 k]
        rw [hSh, shell_eq f ξ y a q M hMpos]
      rw [heq]
      refine hS.trans ?_
      apply mul_le_mul_of_nonneg_left _ hK
      exact Real.rpow_le_rpow hMpos.le hMhi (by linarith)
    calc ∑ i ∈ range I, ∑ q ∈ dyadic ((2 : ℝ) ^ i / 2), ‖Sh k q‖
        ≤ ∑ i ∈ range I, K * (N : ℝ) ^ (1 - c) := sum_le_sum hblock
      _ = (I : ℝ) * (K * (N : ℝ) ^ (1 - c)) := by rw [sum_const, card_range, nsmul_eq_mul]
      _ ≤ (2 + Real.log N / Real.log 2) * (K * (N : ℝ) ^ (1 - c)) := by
          apply mul_le_mul_of_nonneg_right hI_le
          exact mul_nonneg hK (Real.rpow_nonneg hNpos.le _)
  -- assemble
  have hKN : 0 ≤ (2 + Real.log N / Real.log 2) * (K * (N : ℝ) ^ (1 - c)) := by
    have : 0 ≤ Real.log N / Real.log 2 := div_nonneg hlogN hlog2.le
    exact mul_nonneg (by linarith) (mul_nonneg hK (Real.rpow_nonneg hNpos.le _))
  calc ∑ q ∈ Icc 1 Q0, ‖progSum f ξ y a q‖
      ≤ ∑ q ∈ Icc 1 Q0, (‖T q‖ + ∑ k ∈ range Ks, ‖Sh k q‖) := by
        refine sum_le_sum (fun q _ => ?_)
        rw [hdec q]
        exact (norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
    _ = ∑ q ∈ Icc 1 Q0, ‖T q‖ + ∑ k ∈ range Ks, ∑ q ∈ Icc 1 Q0, ‖Sh k q‖ := by
        rw [sum_add_distrib, sum_comm]
    _ ≤ (1 + Real.log N) * (2 * X0 * (1 + Real.log N) + (N : ℝ) ^ θ)
        + ∑ k ∈ range Ks, (2 + Real.log N / Real.log 2) * (K * (N : ℝ) ^ (1 - c)) :=
        add_le_add htriv_sum (sum_le_sum hshell)
    _ ≤ _ := by
        rw [sum_const, card_range, nsmul_eq_mul]
        have := mul_le_mul_of_nonneg_right hKs_le hKN
        linarith

/-! ## E. Assembly -/

lemma coef_eq_zero_of_dvd (b j1 m : ℕ) (Ψ : (Fin m → ℕ) → ℂ) (hb : 1 ≤ b) (h : ℕ)
    (hd : b ^ m ∣ h) (hh1 : 1 ≤ h) (hhP : h < b ^ j1 * b ^ m) :
    coef (b ^ j1 * b ^ m) (blockFn b j1 m Ψ) h = 0 := by
  have hB : 1 ≤ b ^ j1 := Nat.one_le_pow _ _ (by omega)
  have hD : 1 ≤ b ^ m := Nat.one_le_pow _ _ (by omega)
  rw [coef_factor (b ^ j1) (b ^ m) hB hD _ (fun u => Ψ (digitsF b m u))
    (fun u v hv => blockFn_split b j1 m Ψ hb u v hv) h]
  rw [dir_eq_zero (b ^ j1) (b ^ m) h hB hD hd (fun hP => by
    have := Nat.le_of_dvd (by omega) hP; omega), mul_zero]

lemma middle_le (b j1 m : ℕ) (hb : 2 ≤ b) (Ψ : (Fin m → ℕ) → ℂ) (hΨ : ∀ t, ‖Ψ t‖ ≤ 1)
    (f : ℕ → ℂ) (N : ℕ) (θ : ℝ) (a y : ℕ → ℕ) (Bnd : ℝ) (hBnd0 : 0 ≤ Bnd)
    (hBnd : ∀ h, 1 ≤ h → h < b ^ j1 * b ^ m → ¬ b ^ m ∣ h →
      ∑ q ∈ Icc 1 ⌊(N : ℝ) ^ θ⌋₊,
        ‖progSum f ((h : ℝ) / ((b ^ j1 * b ^ m : ℕ) : ℝ)) y a q‖ ≤ Bnd) :
    middleBlockSum f N θ b j1 m Ψ a y
      ≤ Real.sqrt ((b ^ m : ℕ) : ℝ) * (3 + Real.log ((b ^ j1 : ℕ) : ℝ)) * Bnd := by
  have hb1 : 1 ≤ b := by omega
  have hB : 1 ≤ b ^ j1 := Nat.one_le_pow _ _ (by omega)
  have hD : 1 ≤ b ^ m := Nat.one_le_pow _ _ (by omega)
  set P := b ^ j1 * b ^ m with hP
  set c : ℕ → ℂ := fun h => coef P (blockFn b j1 m Ψ) h with hc
  have hinner : ∀ q, (∑ n ∈ Icc 1 (y q), if n ≡ a q [MOD q]
      then f n * (blockFn b j1 m Ψ n - blockMean b m Ψ) else 0)
      = ∑ h ∈ Ico 1 P, c h * progSum f ((h : ℝ) / (P : ℝ)) y a q := by
    intro q
    unfold progSum
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine sum_congr rfl (fun n _ => ?_)
    rw [blockFn_expand b j1 m Ψ hb1 n]
    split_ifs
    · rw [Finset.mul_sum]
      refine sum_congr rfl (fun h _ => ?_)
      have : e ((h : ℝ) * n / ((b ^ j1 * b ^ m : ℕ) : ℝ)) = e ((h : ℝ) / (P : ℝ) * n) := by
        congr 1; rw [hP]; ring
      rw [this]; simp only [hc]; ring
    · simp
  have hq : ∀ q, ‖∑ n ∈ Icc 1 (y q), if n ≡ a q [MOD q]
      then f n * (blockFn b j1 m Ψ n - blockMean b m Ψ) else 0‖
      ≤ ∑ h ∈ Ico 1 P, ‖c h‖ * ‖progSum f ((h : ℝ) / (P : ℝ)) y a q‖ := by
    intro q
    rw [hinner q]
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    refine sum_congr rfl (fun h _ => ?_)
    rw [norm_mul]
  unfold middleBlockSum
  calc ∑ q ∈ Icc 1 ⌊(N : ℝ) ^ θ⌋₊, ‖∑ n ∈ Icc 1 (y q), if n ≡ a q [MOD q]
        then f n * (blockFn b j1 m Ψ n - blockMean b m Ψ) else 0‖
      ≤ ∑ q ∈ Icc 1 ⌊(N : ℝ) ^ θ⌋₊, ∑ h ∈ Ico 1 P,
          ‖c h‖ * ‖progSum f ((h : ℝ) / (P : ℝ)) y a q‖ := sum_le_sum (fun q _ => hq q)
    _ = ∑ h ∈ Ico 1 P, ‖c h‖ * ∑ q ∈ Icc 1 ⌊(N : ℝ) ^ θ⌋₊,
          ‖progSum f ((h : ℝ) / (P : ℝ)) y a q‖ := by
        rw [Finset.sum_comm]; simp_rw [Finset.mul_sum]
    _ ≤ ∑ h ∈ Ico 1 P, ‖c h‖ * Bnd := by
        refine sum_le_sum (fun h hh => ?_)
        rw [mem_Ico] at hh
        by_cases hd : b ^ m ∣ h
        · have : c h = 0 := coef_eq_zero_of_dvd b j1 m Ψ hb1 h hd hh.1 hh.2
          rw [this, norm_zero, zero_mul, zero_mul]
        · exact mul_le_mul_of_nonneg_left (hBnd h hh.1 hh.2 hd) (norm_nonneg _)
    _ = (∑ h ∈ Ico 1 P, ‖c h‖) * Bnd := by rw [Finset.sum_mul]
    _ ≤ (∑ h ∈ range P, ‖c h‖) * Bnd := by
        apply mul_le_mul_of_nonneg_right _ hBnd0
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro h; simp only [mem_Ico, mem_range]; omega
        · intros; exact norm_nonneg _
    _ ≤ Real.sqrt ((b ^ m : ℕ) : ℝ) * (3 + Real.log ((b ^ j1 : ℕ) : ℝ)) * Bnd := by
        apply mul_le_mul_of_nonneg_right _ hBnd0
        exact sum_coef_le (b ^ j1) (b ^ m) hB hD _ (fun u => Ψ (digitsF b m u))
          (fun u v hv => blockFn_split b j1 m Ψ hb1 u v hv) (fun u => hΨ _)

lemma cm_pos (b : ℕ) (hb : 2 ≤ b) (cm : ℝ) (hcm : IsCmin b cm) : 0 < cm := by
  obtain ⟨p, hp, rfl⟩ := hcm.2
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have he : 0 < b.factorization p :=
    hpp.factorization_pos_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)
  have h1 : (0 : ℝ) < b.factorization p := by exact_mod_cast he
  have h2 : 0 < Real.log p := Real.log_pos (by exact_mod_cast hpp.one_lt)
  have h3 : 0 < Real.log b := Real.log_pos (by exact_mod_cast hb)
  positivity

lemma le_rpow_of_root (α T x : ℝ) (hα : 0 < α) (hT : 0 ≤ T) (hx : T ^ (1 / α) ≤ x) :
    T ≤ x ^ α := by
  have h1 : (T ^ (1 / α)) ^ α ≤ x ^ α := Real.rpow_le_rpow (Real.rpow_nonneg hT _) hx hα.le
  rwa [← Real.rpow_mul hT, one_div_mul_cancel hα.ne', Real.rpow_one] at h1

lemma one_add_log_le (x ε : ℝ) (hx : 1 ≤ x) (hε : 0 < ε) :
    1 + Real.log x ≤ (1 + 1 / ε) * x ^ ε := by
  have h1 := Real.log_le_rpow_div (by linarith : (0 : ℝ) ≤ x) hε
  have h2 : 1 ≤ x ^ ε := Real.one_le_rpow hx hε.le
  have : x ^ ε / ε = (1 / ε) * x ^ ε := by ring
  nlinarith

lemma middle_trivial (b j1 m : ℕ) (hb : 2 ≤ b) (Ψ : (Fin m → ℕ) → ℂ) (hΨ : ∀ t, ‖Ψ t‖ ≤ 1)
    (f : ℕ → ℂ) (hf : f ∈ ({vonMangoldtC, moebiusC, liouville} : Set (ℕ → ℂ)))
    (N : ℕ) (hN : 1 ≤ N) (θ : ℝ) (hθ1 : θ ≤ 1) (a y : ℕ → ℕ) (hy : ∀ q, y q ≤ N) :
    middleBlockSum f N θ b j1 m Ψ a y ≤ 2 * (N : ℝ) ^ 3 := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hlog : 1 + Real.log N ≤ N := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < N); linarith
  have hlog0 : 0 ≤ Real.log N := Real.log_nonneg hN1
  have hmean : ‖blockMean b m Ψ‖ ≤ 1 := by
    rw [blockMean_eq b m (by omega)]
    have hD : (0 : ℝ) < ((b ^ m : ℕ) : ℝ) := by exact_mod_cast pow_pos (by omega) m
    rw [norm_mul]
    have h1 : ‖∑ u ∈ range (b ^ m), Ψ (digitsF b m u)‖ ≤ ((b ^ m : ℕ) : ℝ) := by
      refine (norm_sum_le _ _).trans ?_
      refine (sum_le_sum (fun u _ => hΨ _)).trans ?_
      simp
    rw [norm_div, norm_one, Complex.norm_natCast]
    calc 1 / ((b ^ m : ℕ) : ℝ) * ‖∑ u ∈ range (b ^ m), Ψ (digitsF b m u)‖
        ≤ 1 / ((b ^ m : ℕ) : ℝ) * ((b ^ m : ℕ) : ℝ) := by gcongr
      _ = 1 := by field_simp
  have hterm : ∀ q, ∀ n ∈ Icc 1 (y q), ‖(if n ≡ a q [MOD q]
      then f n * (blockFn b j1 m Ψ n - blockMean b m Ψ) else 0)‖ ≤ 2 * (N : ℝ) := by
    intro q n hn
    rw [mem_Icc] at hn
    split_ifs
    · rw [norm_mul]
      have h1 := norm_f_le f hf N n hn.1 (le_trans hn.2 (hy q))
      have h2 : ‖blockFn b j1 m Ψ n - blockMean b m Ψ‖ ≤ 2 := by
        refine (norm_sub_le _ _).trans ?_
        have : ‖blockFn b j1 m Ψ n‖ ≤ 1 := hΨ _
        linarith
      have h0 : 0 ≤ ‖f n‖ := norm_nonneg _
      have h3 : 0 ≤ ‖blockFn b j1 m Ψ n - blockMean b m Ψ‖ := norm_nonneg _
      nlinarith
    · simp
  have hQ0 : ((⌊(N : ℝ) ^ θ⌋₊ : ℕ) : ℝ) ≤ N := by
    refine le_trans (Nat.floor_le (by positivity)) ?_
    calc (N : ℝ) ^ θ ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 hθ1
      _ = N := Real.rpow_one _
  unfold middleBlockSum
  calc ∑ q ∈ Icc 1 ⌊(N : ℝ) ^ θ⌋₊, ‖∑ n ∈ Icc 1 (y q), if n ≡ a q [MOD q]
        then f n * (blockFn b j1 m Ψ n - blockMean b m Ψ) else 0‖
      ≤ ∑ q ∈ Icc 1 ⌊(N : ℝ) ^ θ⌋₊, (N : ℝ) * (2 * N) := by
        refine sum_le_sum (fun q _ => ?_)
        refine (norm_sum_le _ _).trans ?_
        refine (sum_le_sum (hterm q)).trans ?_
        rw [sum_const, Nat.card_Icc, nsmul_eq_mul]
        have : ((y q + 1 - 1 : ℕ) : ℝ) ≤ N := by simp; exact_mod_cast hy q
        nlinarith
    _ ≤ 2 * (N : ℝ) ^ 3 := by
        rw [sum_const, Nat.card_Icc, nsmul_eq_mul]
        have : ((⌊(N : ℝ) ^ θ⌋₊ + 1 - 1 : ℕ) : ℝ) ≤ N := by simpa using hQ0
        have h0 : (0 : ℝ) ≤ (N : ℝ) * (2 * N) := by positivity
        nlinarith

set_option maxHeartbeats 1000000 in
lemma large_case (b : ℕ) (hb : 2 ≤ b) (cm : ℝ) (hcm : IsCmin b cm) (hcm0 : 0 < cm)
    (θ θ' σ2 c K η0 δ0 ρ : ℝ) (hIB : IntBound θ' (σ2 / 2) c K) (hcle : c ≤ 1 / 2)
    (hK : 0 ≤ K) (hθ0 : 0 < θ) (hθ : θ < 4 / 9) (hθ'0 : 0 ≤ θ') (hσ0 : 0 < σ2)
    (hη0pos : 0 < η0) (hη0σ : η0 ≤ σ2 / 4) (hη0θ : θ ≤ (1 - η0) * θ')
    (hδ0 : 0 < δ0) (hδc : δ0 ≤ c / 4) (hδη : δ0 ≤ η0 / 4)
    (hρ0 : 0 < ρ) (hρ : ρ < 2 * δ0) (hρσ : σ2 < cm * (1 - ρ) / (1 + cm))
    (N : ℕ) (hN2 : 2 ≤ N)
    (hA : 2 ≤ (N : ℝ) ^ (1 - η0)) (hB : (b : ℝ) ≤ (N : ℝ) ^ (σ2 / 4))
    (hC : (b : ℝ) ^ cm ≤ (N : ℝ) ^ (σ2 / 2))
    (Ψ : (Fin ⌊ρ * (Nat.clog b N : ℝ)⌋₊ → ℕ) → ℂ) (hΨ : ∀ t, ‖Ψ t‖ ≤ 1)
    (f : ℕ → ℂ) (hf : f ∈ ({vonMangoldtC, moebiusC, liouville} : Set (ℕ → ℂ)))
    (a : ℕ → ℕ) (ha : ∀ q, Nat.Coprime (a q) q) (y : ℕ → ℕ) (hy : ∀ q, y q ≤ N) :
    middleBlockSum f N θ b
        (⌊(1 + cm * ρ) / (1 + cm) * (Nat.clog b N : ℝ)⌋₊ - ⌊ρ * (Nat.clog b N : ℝ)⌋₊)
        ⌊ρ * (Nat.clog b N : ℝ)⌋₊ Ψ a y
      ≤ (b * (3 + Real.log b) * (1 + 1 / (δ0 / 6)) ^ 3 * (3 + 8 * K)) * (N : ℝ) ^ (1 - δ0) := by
  generalize hm' : ⌊ρ * (Nat.clog b N : ℝ)⌋₊ = m at Ψ hΨ ⊢
  set L := Nat.clog b N with hL
  set a2 := (1 + cm * ρ) / (1 + cm) with ha2
  set j2 := ⌊a2 * (L : ℝ)⌋₊ with hj2
  set j1 := j2 - m with hj1
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
  have hb0 : (0 : ℝ) < b := by linarith
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hNpos : (0 : ℝ) < N := by linarith
  have hcm1 : (0 : ℝ) < 1 + cm := by linarith
  have hρ1 : ρ < 1 / 4 := by linarith
  have ha2ρ : a2 - ρ = (1 - ρ) / (1 + cm) := by rw [ha2]; field_simp; ring
  have h1a2 : 1 - a2 = cm * (1 - ρ) / (1 + cm) := by rw [ha2]; field_simp; ring
  have ha2le1 : a2 ≤ 1 := by
    have : 0 ≤ cm * (1 - ρ) / (1 + cm) := by apply div_nonneg _ hcm1.le; nlinarith
    linarith
  have ha2σ : a2 < 1 - σ2 := by linarith
  have hsσ : σ2 < cm * (a2 - ρ) := by rw [ha2ρ, mul_div_assoc']; exact hρσ
  have hρa2 : ρ ≤ a2 := by
    have : 0 < (1 - ρ) / (1 + cm) := div_pos (by linarith) hcm1
    linarith
  have hL1 : 1 ≤ L := Nat.clog_pos (by omega) (by omega)
  have hNbL : (N : ℝ) ≤ (b : ℝ) ^ L := by exact_mod_cast Nat.le_pow_clog (by omega) N
  have hbLN : (b : ℝ) ^ L ≤ b * N := by
    have h1 := Nat.pow_pred_clog_lt_self b (show 1 < N by omega)
    rw [Nat.pred_eq_sub_one] at h1
    have h2 : b ^ L = b * b ^ (L - 1) := by
      rw [← pow_succ']; congr 1; omega
    have h3 : b ^ L ≤ b * N := by rw [h2]; exact Nat.mul_le_mul_left b h1.le
    exact_mod_cast h3
  have hLr0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  have hmL : (m : ℝ) ≤ ρ * L := by rw [← hm']; exact Nat.floor_le (by positivity)
  have hj2L : (j2 : ℝ) ≤ a2 * L := Nat.floor_le (by nlinarith)
  have hj2lo : a2 * L - 1 < j2 := Nat.sub_one_lt_floor _
  have hmj2 : m ≤ j2 := by
    rw [← hm']; exact Nat.floor_mono (by nlinarith : ρ * (L : ℝ) ≤ a2 * L)
  have hj1r : (j1 : ℝ) = j2 - m := by rw [hj1, Nat.cast_sub hmj2]
  have hj1lo : (a2 - ρ) * L - 1 ≤ j1 := by rw [hj1r]; nlinarith
  have hj1L : j1 ≤ L := by
    have : (j2 : ℝ) ≤ L := by nlinarith
    have : j2 ≤ L := by exact_mod_cast this
    omega
  have hPj : b ^ j1 * b ^ m = b ^ j2 := by rw [← pow_add, hj1, Nat.sub_add_cancel hmj2]
  have hbpow : ∀ x : ℝ, (b : ℝ) ^ (x * L) = ((b : ℝ) ^ L) ^ x := by
    intro x; rw [mul_comm, Real.rpow_mul hb0.le, Real.rpow_natCast]
  have hbN0 : (0 : ℝ) ≤ b * N := by positivity
  have hP : (((b ^ j1 * b ^ m : ℕ)) : ℝ) ≤ b * (N : ℝ) ^ a2 := by
    rw [hPj]; push_cast
    calc (b : ℝ) ^ j2 = (b : ℝ) ^ (j2 : ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ (b : ℝ) ^ (a2 * L) := Real.rpow_le_rpow_of_exponent_le hb1 hj2L
      _ = ((b : ℝ) ^ L) ^ a2 := hbpow a2
      _ ≤ ((b : ℝ) * N) ^ a2 := Real.rpow_le_rpow (by positivity) hbLN (by linarith)
      _ = (b : ℝ) ^ a2 * (N : ℝ) ^ a2 := Real.mul_rpow hb0.le hNpos.le
      _ ≤ b * (N : ℝ) ^ a2 := by
          have : (b : ℝ) ^ a2 ≤ (b : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hb1 ha2le1
          rw [Real.rpow_one] at this
          exact mul_le_mul_of_nonneg_right this (Real.rpow_nonneg hNpos.le _)
  set X0 := (N : ℝ) ^ (1 - η0) with hX0
  have hPM : ∀ M : ℝ, X0 ≤ M → (((b ^ j1 * b ^ m : ℕ)) : ℝ) ≤ M ^ (1 - σ2 / 2) := by
    intro M hM
    have e1 : X0 ^ (1 - σ2 / 2) = (N : ℝ) ^ ((1 - η0) * (1 - σ2 / 2)) := by
      rw [hX0, ← Real.rpow_mul hNpos.le]
    have hexp : a2 + σ2 / 4 ≤ (1 - η0) * (1 - σ2 / 2) := by nlinarith [mul_pos hη0pos hσ0]
    calc _ ≤ b * (N : ℝ) ^ a2 := hP
      _ ≤ (N : ℝ) ^ (σ2 / 4) * (N : ℝ) ^ a2 :=
          mul_le_mul_of_nonneg_right hB (Real.rpow_nonneg hNpos.le _)
      _ = (N : ℝ) ^ (a2 + σ2 / 4) := by rw [← Real.rpow_add hNpos, add_comm]
      _ ≤ (N : ℝ) ^ ((1 - η0) * (1 - σ2 / 2)) := Real.rpow_le_rpow_of_exponent_le hN1 hexp
      _ = X0 ^ (1 - σ2 / 2) := e1.symm
      _ ≤ M ^ (1 - σ2 / 2) := Real.rpow_le_rpow (by positivity) hM (by linarith)
  have hMcm : ∀ M : ℝ, 0 ≤ M → M ≤ N → M ^ (σ2 / 2) ≤ (b : ℝ) ^ (cm * j1) := by
    intro M hM0 hMN
    set s := cm * (a2 - ρ) with hs
    have hs0 : 0 ≤ s := by linarith
    have h1 : s * L - cm ≤ cm * j1 := by
      have := mul_le_mul_of_nonneg_left hj1lo hcm0.le
      calc s * L - cm = cm * ((a2 - ρ) * L - 1) := by rw [hs]; ring
        _ ≤ cm * j1 := this
    have h2 : (b : ℝ) ^ (s * L - cm) ≤ (b : ℝ) ^ (cm * j1) :=
      Real.rpow_le_rpow_of_exponent_le hb1 h1
    have h3 : (b : ℝ) ^ (s * L - cm) = ((b : ℝ) ^ L) ^ s / (b : ℝ) ^ cm := by
      rw [Real.rpow_sub hb0, hbpow]
    have h4 : (N : ℝ) ^ s ≤ ((b : ℝ) ^ L) ^ s := Real.rpow_le_rpow hNpos.le hNbL hs0
    have h5 : (N : ℝ) ^ σ2 ≤ (N : ℝ) ^ s := Real.rpow_le_rpow_of_exponent_le hN1 hsσ.le
    have h6 : (N : ℝ) ^ σ2 = (N : ℝ) ^ (σ2 / 2) * (N : ℝ) ^ (σ2 / 2) := by
      rw [← Real.rpow_add hNpos]; ring_nf
    have h7 : M ^ (σ2 / 2) ≤ (N : ℝ) ^ (σ2 / 2) := Real.rpow_le_rpow hM0 hMN (by linarith)
    have hbc : 0 < (b : ℝ) ^ cm := Real.rpow_pos_of_pos hb0 _
    have h8 : (N : ℝ) ^ (σ2 / 2) ≤ ((b : ℝ) ^ L) ^ s / (b : ℝ) ^ cm := by
      rw [le_div_iff₀ hbc]
      calc (N : ℝ) ^ (σ2 / 2) * (b : ℝ) ^ cm ≤ (N : ℝ) ^ (σ2 / 2) * (N : ℝ) ^ (σ2 / 2) :=
            mul_le_mul_of_nonneg_left hC (Real.rpow_nonneg hNpos.le _)
        _ = (N : ℝ) ^ σ2 := h6.symm
        _ ≤ _ := h5.trans h4
    calc M ^ (σ2 / 2) ≤ (N : ℝ) ^ (σ2 / 2) := h7
      _ ≤ _ := h8
      _ = (b : ℝ) ^ (s * L - cm) := h3.symm
      _ ≤ _ := h2
  have hX0N : X0 ≤ N := by
    rw [hX0]
    calc (N : ℝ) ^ (1 - η0) ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
      _ = N := Real.rpow_one _
  have hθX : (N : ℝ) ^ θ ≤ X0 ^ θ' := by
    rw [hX0, ← Real.rpow_mul hNpos.le]; exact Real.rpow_le_rpow_of_exponent_le hN1 hη0θ
  have hlN : 0 ≤ Real.log N := Real.log_nonneg hN1
  have hl2 : (1 / 2 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  set ℓ := 1 + Real.log N with hℓ
  have hℓ1 : 1 ≤ ℓ := by linarith
  set Bnd := ℓ * (2 * X0 * ℓ + (N : ℝ) ^ θ)
    + (Real.log N / Real.log 2) * ((2 + Real.log N / Real.log 2) * (K * (N : ℝ) ^ (1 - c)))
    with hBnd
  have hu0 : 0 ≤ Real.log N / Real.log 2 := div_nonneg hlN (by linarith)
  have hKN : 0 ≤ K * (N : ℝ) ^ (1 - c) := mul_nonneg hK (Real.rpow_nonneg hNpos.le _)
  have hθ0' : 0 ≤ (N : ℝ) ^ θ := Real.rpow_nonneg hNpos.le _
  have hX00 : 0 ≤ X0 := (by norm_num : (0:ℝ) ≤ 2).trans hA
  have hBnd0 : 0 ≤ Bnd := by
    rw [hBnd]
    have : 0 ≤ ℓ * (2 * X0 * ℓ + (N : ℝ) ^ θ) := by positivity
    have : 0 ≤ (Real.log N / Real.log 2) * ((2 + Real.log N / Real.log 2) * (K * (N : ℝ) ^ (1 - c))) :=
      mul_nonneg hu0 (mul_nonneg (by linarith) hKN)
    linarith
  have hmid := middle_le b j1 m hb Ψ hΨ f N θ a y Bnd hBnd0 (fun h hh1 hhP hnd =>
    prog_bound θ θ' (σ2 / 2) c K hIB (by linarith) hK hθ0.le (by linarith) hθ'0 N X0 hA hX0N hθX _
      (fun M hM1 hM2 => height_ok b j1 m h hb cm hcm hh1 hhP hnd M (σ2 / 2) (by linarith)
        (hMcm M (by linarith) hM2) (hPM M hM1)) f hf a ha y hy)
  -- the three factors
  have hsq : Real.sqrt ((b ^ m : ℕ) : ℝ) ≤ b * (N : ℝ) ^ δ0 := by
    have h1 : ((b ^ m : ℕ) : ℝ) ≤ ((b : ℝ) * N) ^ ρ := by
      push_cast
      calc (b : ℝ) ^ m = (b : ℝ) ^ (m : ℝ) := (Real.rpow_natCast _ _).symm
        _ ≤ (b : ℝ) ^ (ρ * L) := Real.rpow_le_rpow_of_exponent_le hb1 hmL
        _ = ((b : ℝ) ^ L) ^ ρ := hbpow ρ
        _ ≤ ((b : ℝ) * N) ^ ρ := Real.rpow_le_rpow (by positivity) hbLN hρ0.le
    have hbN1 : (1 : ℝ) ≤ b * N := by nlinarith
    rw [Real.sqrt_eq_rpow]
    calc ((b ^ m : ℕ) : ℝ) ^ (1 / (2 : ℝ)) ≤ (((b : ℝ) * N) ^ ρ) ^ (1 / (2 : ℝ)) :=
          Real.rpow_le_rpow (by positivity) h1 (by norm_num)
      _ = ((b : ℝ) * N) ^ (ρ / 2) := by rw [← Real.rpow_mul hbN0]; ring_nf
      _ ≤ ((b : ℝ) * N) ^ δ0 := Real.rpow_le_rpow_of_exponent_le hbN1 (by linarith)
      _ = (b : ℝ) ^ δ0 * (N : ℝ) ^ δ0 := Real.mul_rpow hb0.le hNpos.le
      _ ≤ b * (N : ℝ) ^ δ0 := by
          have : (b : ℝ) ^ δ0 ≤ (b : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hb1 (by linarith)
          rw [Real.rpow_one] at this
          exact mul_le_mul_of_nonneg_right this (Real.rpow_nonneg hNpos.le _)
  have hlb : 0 ≤ Real.log b := Real.log_nonneg hb1
  have hlogj : 3 + Real.log ((b ^ j1 : ℕ) : ℝ) ≤ (3 + Real.log b) * ℓ := by
    have h1 : ((b ^ j1 : ℕ) : ℝ) ≤ b * N := by
      have : b ^ j1 ≤ b ^ L := Nat.pow_le_pow_right (by omega) hj1L
      calc ((b ^ j1 : ℕ) : ℝ) ≤ ((b ^ L : ℕ) : ℝ) := by exact_mod_cast this
        _ = (b : ℝ) ^ L := by push_cast; rfl
        _ ≤ _ := hbLN
    have h2 : Real.log ((b ^ j1 : ℕ) : ℝ) ≤ Real.log b + Real.log N := by
      rw [← Real.log_mul hb0.ne' hNpos.ne']
      exact Real.log_le_log (by positivity) h1
    rw [hℓ]; nlinarith
  have hlogj0 : 0 ≤ 3 + Real.log ((b ^ j1 : ℕ) : ℝ) := by
    have : 0 ≤ Real.log ((b ^ j1 : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast Nat.one_le_pow _ _ (by omega))
    linarith
  set W := 2 * X0 + (N : ℝ) ^ θ + 8 * (K * (N : ℝ) ^ (1 - c)) with hW
  have hW0 : 0 ≤ W := by rw [hW]; positivity
  have hBnd_le : Bnd ≤ ℓ ^ 2 * W := by
    have hu : Real.log N / Real.log 2 ≤ 2 * ℓ := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    have h1 : (Real.log N / Real.log 2) * (2 + Real.log N / Real.log 2) ≤ 8 * ℓ ^ 2 := by nlinarith
    have h2 : ℓ * (N : ℝ) ^ θ ≤ ℓ ^ 2 * (N : ℝ) ^ θ :=
      mul_le_mul_of_nonneg_right (by nlinarith) hθ0'
    have h3 := mul_le_mul_of_nonneg_right h1 hKN
    rw [hBnd, hW]
    linarith
  set ε := δ0 / 6 with hε
  have hℓ3 : ℓ ^ 3 ≤ (1 + 1 / ε) ^ 3 * (N : ℝ) ^ (δ0 / 2) := by
    have h1 := one_add_log_le N ε hN1 (by positivity)
    have h0 : 0 ≤ ℓ := by linarith
    have h2 := pow_le_pow_left₀ h0 h1 3
    have h3 : ((N : ℝ) ^ ε) ^ 3 = (N : ℝ) ^ (δ0 / 2) := by
      rw [← Real.rpow_mul_natCast hNpos.le]; congr 1; rw [hε]; push_cast; ring
    rw [mul_pow, h3] at h2
    exact h2
  have hNd : 0 ≤ (N : ℝ) ^ δ0 := Real.rpow_nonneg hNpos.le _
  have hkey : (N : ℝ) ^ (δ0 / 2) * (N : ℝ) ^ δ0 * W ≤ (3 + 8 * K) * (N : ℝ) ^ (1 - δ0) := by
    have hE : (N : ℝ) ^ (δ0 / 2) * (N : ℝ) ^ δ0 = (N : ℝ) ^ (3 * δ0 / 2) := by
      rw [← Real.rpow_add hNpos]; ring_nf
    rw [hE, hW]
    have e1 : (N : ℝ) ^ (3 * δ0 / 2) * X0 ≤ (N : ℝ) ^ (1 - δ0) := by
      rw [hX0, ← Real.rpow_add hNpos]
      exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    have e2 : (N : ℝ) ^ (3 * δ0 / 2) * (N : ℝ) ^ θ ≤ (N : ℝ) ^ (1 - δ0) := by
      rw [← Real.rpow_add hNpos]
      exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    have e3 : (N : ℝ) ^ (3 * δ0 / 2) * (N : ℝ) ^ (1 - c) ≤ (N : ℝ) ^ (1 - δ0) := by
      rw [← Real.rpow_add hNpos]
      exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    have e4 := mul_le_mul_of_nonneg_left e3 hK
    linarith
  have hpos1 : 0 ≤ (b : ℝ) * (3 + Real.log b) := by positivity
  calc middleBlockSum f N θ b j1 m Ψ a y
      ≤ Real.sqrt ((b ^ m : ℕ) : ℝ) * (3 + Real.log ((b ^ j1 : ℕ) : ℝ)) * Bnd := hmid
    _ ≤ (b * (N : ℝ) ^ δ0) * ((3 + Real.log b) * ℓ) * (ℓ ^ 2 * W) := by
        apply mul_le_mul _ hBnd_le hBnd0 (by positivity)
        exact mul_le_mul hsq hlogj hlogj0 (by positivity)
    _ = ((b : ℝ) * (3 + Real.log b)) * ℓ ^ 3 * ((N : ℝ) ^ δ0 * W) := by ring
    _ ≤ ((b : ℝ) * (3 + Real.log b)) * ((1 + 1 / ε) ^ 3 * (N : ℝ) ^ (δ0 / 2)) * ((N : ℝ) ^ δ0 * W) := by
        apply mul_le_mul_of_nonneg_right _ (mul_nonneg hNd hW0)
        exact mul_le_mul_of_nonneg_left hℓ3 hpos1
    _ = ((b : ℝ) * (3 + Real.log b) * (1 + 1 / ε) ^ 3) * ((N : ℝ) ^ (δ0 / 2) * (N : ℝ) ^ δ0 * W) := by
        ring
    _ ≤ ((b : ℝ) * (3 + Real.log b) * (1 + 1 / ε) ^ 3) * ((3 + 8 * K) * (N : ℝ) ^ (1 - δ0)) := by
        apply mul_le_mul_of_nonneg_left hkey
        have : 0 ≤ 1 + 1 / ε := by positivity
        positivity
    _ = _ := by ring

/-! ## F. The main theorems -/

lemma intBound_of (θ' σ' c0 K0 : ℝ)
    (h : ∀ (N Q ξ : ℝ), 2 ≤ N → 1 / 2 ≤ Q → Q ≤ N ^ θ' → heightAtLeast N ξ (N ^ σ') →
      ∀ f ∈ ({vonMangoldtC, moebiusC, liouville, primeInd} : Set (ℕ → ℂ)),
      ∀ (a : ℕ → ℕ), (∀ q, Nat.Coprime (a q) q) →
      ∀ (L U : ℕ → ℝ), (∀ q, N ≤ L q ∧ U q ≤ 2 * N) →
        SfChoice f N Q ξ a L U ≤ K0 * N ^ (1 - c0)) :
    IntBound θ' σ' (min c0 (1 / 2)) (max K0 0) := by
  intro N Q ξ hN hQ hQ' hh f hf a ha L U hLU
  refine (h N Q ξ hN hQ hQ' hh f hf a ha L U hLU).trans ?_
  have hN1 : (1 : ℝ) ≤ N := by linarith
  have h1 : N ^ (1 - c0) ≤ N ^ (1 - min c0 (1 / 2)) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by have := min_le_left c0 (1 / 2); linarith)
  have h0 : 0 ≤ N ^ (1 - c0) := Real.rpow_nonneg (by linarith) _
  exact mul_le_mul (le_max_left _ _) h1 h0 (le_max_right _ _)

theorem middleBlock_of (hI : headlineInterior) : headlineMiddleBlock := by
  intro b hb cm hcm θ σ2 hθ1 hθ2 hσ0 hσ1
  have hcm0 : 0 < cm := cm_pos b hb cm hcm
  set θ' := (θ + 4 / 9) / 2 with hθ'
  have hθ'0 : 0 < θ' := by rw [hθ']; linarith
  obtain ⟨c0, hc0, K0, hK0⟩ := hI θ' hθ'0 (by rw [hθ']; linarith) (σ2 / 2) (by linarith)
    (by linarith)
  have hIB := intBound_of θ' (σ2 / 2) c0 K0 hK0
  set c := min c0 (1 / 2) with hc
  set K := max K0 0 with hK
  have hcpos : 0 < c := lt_min hc0 (by norm_num)
  have hcle : c ≤ 1 / 2 := min_le_right _ _
  have hK0' : 0 ≤ K := le_max_right _ _
  set η0 := min (σ2 / 4) ((θ' - θ) / θ') with hη0
  have hη0pos : 0 < η0 := lt_min (by linarith) (div_pos (by rw [hθ']; linarith) hθ'0)
  have hη0σ : η0 ≤ σ2 / 4 := min_le_left _ _
  have hη0θ : θ ≤ (1 - η0) * θ' := by
    have h1 : η0 ≤ (θ' - θ) / θ' := min_le_right _ _
    have h2 : η0 * θ' ≤ θ' - θ := by rwa [le_div_iff₀ hθ'0] at h1
    nlinarith
  set δ0 := min c η0 / 4 with hδ0
  have hδ0pos : 0 < δ0 := by rw [hδ0]; have := lt_min hcpos hη0pos; linarith
  have hδc : δ0 ≤ c / 4 := by rw [hδ0]; have := min_le_left c η0; linarith
  have hδη : δ0 ≤ η0 / 4 := by rw [hδ0]; have := min_le_right c η0; linarith
  refine ⟨δ0, hδ0pos, ?_⟩
  intro ρ hρ0 hρ hρσ
  set N0 : ℝ := max (max ((2 : ℝ) ^ (1 / (1 - η0))) ((b : ℝ) ^ (1 / (σ2 / 4))))
    (((b : ℝ) ^ cm) ^ (1 / (σ2 / 2))) with hN0
  set Kbig : ℝ := b * (3 + Real.log b) * (1 + 1 / (δ0 / 6)) ^ 3 * (3 + 8 * K) with hKbig
  refine ⟨δ0, hδ0pos, max (2 * N0 ^ 3) Kbig, ?_⟩
  intro N hN2 Ψ hΨ f hf a ha y hy
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have hNd1 : 1 ≤ (N : ℝ) ^ (1 - δ0) := Real.one_le_rpow hN1 (by linarith)
  rcases lt_or_ge (N : ℝ) N0 with hlt | hge
  · have h1 := middle_trivial b
      (⌊(1 + cm * ρ) / (1 + cm) * (Nat.clog b N : ℝ)⌋₊ - ⌊ρ * (Nat.clog b N : ℝ)⌋₊)
      ⌊ρ * (Nat.clog b N : ℝ)⌋₊ hb Ψ hΨ f hf N (by omega) θ (by linarith) a y hy
    have h2 : (N : ℝ) ^ 3 ≤ N0 ^ 3 := pow_le_pow_left₀ (by linarith) hlt.le 3
    have h3 : 2 * (N : ℝ) ^ 3 ≤ max (2 * N0 ^ 3) Kbig := le_trans (by linarith) (le_max_left _ _)
    have h4 : 0 ≤ max (2 * N0 ^ 3) Kbig := le_trans (by positivity) h3
    calc _ ≤ 2 * (N : ℝ) ^ 3 := h1
      _ ≤ max (2 * N0 ^ 3) Kbig := h3
      _ = max (2 * N0 ^ 3) Kbig * 1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hNd1 h4
  · have hA : 2 ≤ (N : ℝ) ^ (1 - η0) :=
      le_rpow_of_root _ _ _ (by linarith) (by norm_num)
        (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hge)
    have hB : (b : ℝ) ≤ (N : ℝ) ^ (σ2 / 4) :=
      le_rpow_of_root _ _ _ (by linarith) hb0
        (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hge)
    have hC : (b : ℝ) ^ cm ≤ (N : ℝ) ^ (σ2 / 2) :=
      le_rpow_of_root _ _ _ (by linarith) (Real.rpow_nonneg hb0 _)
        (le_trans (le_max_right _ _) hge)
    have h1 := large_case b hb cm hcm hcm0 θ θ' σ2 c K η0 δ0 ρ hIB hcle hK0'
      (by linarith) hθ2 hθ'0.le hσ0 hη0pos hη0σ hη0θ hδ0pos hδc hδη hρ0 hρ hρσ N hN2 hA hB hC
      Ψ hΨ f hf a ha y hy
    refine h1.trans ?_
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (by linarith) _)

theorem headlineB6_of (hPB : RedM.propBothStatement) : headlineB6 :=
  ⟨IntAsm.interior_of hPB, middleBlock_of (IntAsm.interior_of hPB)⟩

end DigitSums.H1.MiddleBlock

#print axioms DigitSums.H1.MiddleBlock.middleBlock_of
#print axioms DigitSums.H1.MiddleBlock.headlineB6_of
