import DigitSums.H1.D1220.B3SubcaseA
import DigitSums.H1.D1220.B3SubcaseBCore

/-!
# D1220 / (b3): `Node_PCSubcaseB` (Paper 1 v4.4, Step 3, Subcase B) -- partial

Analytic core: `B3SubcaseBCore` (geometric sum, `δ`-separated points, Dirichlet block
separation, `range_sum`).  This file: the arithmetic-progression structure of the class sums.
-/

namespace D1220.B3

open SpecB1B5 D1220.B3Div
open scoped BigOperators Classical
open Finset

theorem ePhase_eq_ep (t : ℝ) : ePhase t = ep t := rfl

/-- The class sum over `A(a)` is `e(θ m_0)` times a geometric sum in the step `θ D`,
`D = lcm(u, B) q`, with `|A(a)| ≤ X/D + 1`. -/
theorem shiftSet_sum_bounds {s X B u q rz a : ℕ} (θ : ℝ) (hu : 0 < u) (hq : 0 < q) (hB : 0 < B)
    (hcop : Nat.Coprime (Nat.lcm u B) q) :
    ‖∑ m ∈ shiftSet s X B u q rz a, ePhase (θ * m)‖ ≤ (X : ℝ) / (Nat.lcm u B * q : ℕ) + 1 ∧
    2 * d1 (θ * ((Nat.lcm u B * q : ℕ) : ℝ)) * ‖∑ m ∈ shiftSet s X B u q rz a, ePhase (θ * m)‖ ≤ 1 := by
  set A := shiftSet s X B u q rz a with hA
  set D := Nat.lcm u B * q with hD
  have hL0 : 0 < Nat.lcm u B := Nat.lcm_pos hu hB
  have hD0 : 0 < D := Nat.mul_pos hL0 hq
  by_cases hne : A.Nonempty
  · set m0 := A.min' hne with hm0
    set mM := A.max' hne with hmM
    have hm0A : m0 ∈ A := Finset.min'_mem _ _
    have hmMA : mM ∈ A := Finset.max'_mem _ _
    have hmem : ∀ m, m ∈ A ↔ (m ∈ Finset.Ico s (s + X) ∧ m ≡ m0 [MOD D]) := by
      intro m
      constructor
      · intro hm
        refine ⟨?_, shiftSet_modEq hm hm0A hcop⟩
        simp only [hA, shiftSet, Finset.mem_filter] at hm; exact hm.1
      · rintro ⟨hI, hmod⟩
        have h0 := hm0A
        simp only [hA, shiftSet, Finset.mem_filter] at h0 ⊢
        have hu' : u ∣ D := (Nat.dvd_lcm_left u B).trans (Dvd.intro q rfl)
        have hB' : B ∣ D := (Nat.dvd_lcm_right u B).trans (Dvd.intro q rfl)
        have hq' : q ∣ D := Dvd.intro_left _ rfl
        have hmu : m ≡ m0 [MOD u] := Nat.ModEq.of_dvd hu' hmod
        have hmB : m ≡ m0 [MOD B] := Nat.ModEq.of_dvd hB' hmod
        have hmq : m ≡ m0 [MOD q] := Nat.ModEq.of_dvd hq' hmod
        refine ⟨hI, ?_, ?_, ?_⟩
        · exact (Nat.modEq_zero_iff_dvd.1 (hmu.trans (Nat.modEq_zero_iff_dvd.2 h0.2.1)))
        · unfold Nat.ModEq at hmq; rw [hmq]; exact h0.2.2.1
        · unfold Nat.ModEq at hmB; rw [hmB]; exact h0.2.2.2
    set K := (mM - m0) / D + 1 with hK
    have hm0le : ∀ m ∈ A, m0 ≤ m := fun m hm => Finset.min'_le _ _ hm
    have hmMle : ∀ m ∈ A, m ≤ mM := fun m hm => Finset.le_max' _ _ hm
    have himg : A = (Finset.range K).image (fun t => m0 + D * t) := by
      ext m
      simp only [Finset.mem_image, Finset.mem_range]
      constructor
      · intro hm
        have h1 := hm0le m hm
        have h2 := hmMle m hm
        have hmod := ((hmem m).1 hm).2
        have hdvd : D ∣ m - m0 := (Nat.modEq_iff_dvd' h1).1 hmod.symm
        obtain ⟨t, ht⟩ := hdvd
        refine ⟨t, ?_, by omega⟩
        have : D * t ≤ mM - m0 := by omega
        have : t ≤ (mM - m0) / D := (Nat.le_div_iff_mul_le hD0).2 (by linarith)
        omega
      · rintro ⟨t, ht, rfl⟩
        have h1 : D * t ≤ mM - m0 := by
          have : t ≤ (mM - m0) / D := by omega
          exact (Nat.le_div_iff_mul_le hD0).1 this |> fun h => by linarith
        have hmM' := ((hmem mM).1 hmMA).1
        have hm0' := ((hmem m0).1 hm0A).1
        rw [hmem]
        refine ⟨?_, ?_⟩
        · simp only [Finset.mem_Ico] at hmM' hm0' ⊢; omega
        · exact (Nat.modEq_iff_dvd' (by omega)).2 ⟨t, by omega⟩ |>.symm
    have hinj : Function.Injective (fun t : ℕ => m0 + D * t) := by
      intro t t' h; simp only at h
      exact Nat.eq_of_mul_eq_mul_left hD0 (by omega)
    have hcard : A.card = K := by rw [himg, Finset.card_image_of_injective _ hinj, Finset.card_range]
    have hsum : ∑ m ∈ A, ePhase (θ * m) = ePhase (θ * m0) * ∑ t ∈ Finset.range K, ep ((θ * D) * t) := by
      rw [himg, Finset.sum_image (fun x _ y _ h => hinj h), Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [ePhase_eq_ep, ePhase_eq_ep, ← ep_add]; congr 1; push_cast; ring
    have hnorm : ‖∑ m ∈ A, ePhase (θ * m)‖ = ‖∑ t ∈ Finset.range K, ep ((θ * D) * t)‖ := by
      rw [hsum, norm_mul, ePhase_eq_ep, norm_ep, one_mul]
    obtain ⟨g1, g2⟩ := geom_sum_ep (θ * D) K
    have hcardle := shiftSet_card_le (s := s) (X := X) (B := B) (u := u) (q := q) (rz := rz) (a := a)
      (A0 := s) (Y := X) A (le_refl _) (fun m hm => by
        have := ((hmem m).1 hm).1; simp only [Finset.mem_Ico] at this; omega) hcop hD0
    rw [hcard] at hcardle
    rw [hnorm]
    exact ⟨g2.trans hcardle, g1⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne]; simp only [Finset.sum_empty, norm_zero, mul_zero]
    refine ⟨by positivity, zero_le_one⟩


/-! ## From class-sum bounds to the Type I sum -/

/-- If every class sum `Σ_{m ∈ I, u ∣ m, m ≡ a (q)} G(m)` is `≤ f u q`, the Type I sum is at most
`Σ_q Σ_u ‖α_u‖ · 2 f(u,q)` (each term of the unit-centred discrepancy is a difference of two class
sums, `unit_avg_le`). -/
theorem typeISum_le_of_class_bound (W : ℕ) (G : ℕ → ℂ) (I : Finset ℕ) (U0 Q0 : ℕ) (α : ℕ → ℂ)
    (f : ℕ → ℕ → ℝ) (hf0 : ∀ u q, 0 ≤ f u q)
    (hf : ∀ q, 1 ≤ q → q ≤ Q0 → Nat.Coprime q W → ∀ u, 1 ≤ u → u ≤ U0 → Nat.Coprime u q → ∀ a,
      ‖∑ m ∈ I.filter (fun m => u ∣ m ∧ m % q = a % q), G m‖ ≤ f u q) :
    typeISum W G I U0 Q0 α ≤ ∑ q ∈ Finset.Icc 1 Q0, ∑ u ∈ Finset.Icc 1 U0, ‖α u‖ * (2 * f u q) := by
  have hnn : ∀ q, 0 ≤ ∑ u ∈ Finset.Icc 1 U0, ‖α u‖ * (2 * f u q) := fun q =>
    Finset.sum_nonneg fun u _ => mul_nonneg (norm_nonneg _) (by linarith [hf0 u q])
  unfold typeISum
  calc ∑ q ∈ (Finset.Icc 1 Q0).filter (fun q => Nat.Coprime q W),
        maxUnitNorm q (fun a => typeIDisc G I U0 α q a)
      ≤ ∑ q ∈ (Finset.Icc 1 Q0).filter (fun q => Nat.Coprime q W),
          ∑ u ∈ Finset.Icc 1 U0, ‖α u‖ * (2 * f u q) := by
        refine Finset.sum_le_sum fun q hq => ?_
        simp only [Finset.mem_filter, Finset.mem_Icc] at hq
        refine maxUnitNorm_le (hnn q) fun a _ => ?_
        unfold typeIDisc
        refine (norm_sum_le _ _).trans ?_
        refine le_trans (Finset.sum_le_sum fun u hu => ?_)
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun u _ _ => mul_nonneg (norm_nonneg _) (by linarith [hf0 u q])))
        simp only [Finset.mem_filter, Finset.mem_Icc] at hu
        rw [norm_mul]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        exact unit_avg_le G I u q a (by omega) (K := 2 * f u q) (fun a' =>
          (norm_sub_le _ _).trans (by
            have h1 := hf q hq.1.1 hq.1.2 hq.2 u hu.1.1 hu.1.2 hu.2 a
            have h2 := hf q hq.1.1 hq.1.2 hq.2 u hu.1.1 hu.1.2 hu.2 a'
            linarith))
    _ ≤ ∑ q ∈ Finset.Icc 1 Q0, ∑ u ∈ Finset.Icc 1 U0, ‖α u‖ * (2 * f u q) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun q _ _ => hnn q)


/-! ## The class sums of `expCell` -/

theorem lcm_eq_mul_div (u B : ℕ) : Nat.lcm u B = B * (u / Nat.gcd u B) := by
  rw [Nat.lcm, mul_comm u B]; exact Nat.mul_div_assoc B (Nat.gcd_dvd_left u B)

/-- With `w = (u / (u, b^l)) q`: every class sum of `e(θ m)` over the cell has norm
`≤ b^{n-l}/(b^l w) + 1` and `2 ‖(b^l θ) w‖ · norm ≤ 1`. -/
theorem expCell_class_bound {b n l : ℕ} (hb : 1 ≤ b) (f : TwCyl) (θ : ℝ) (I : Finset ℕ)
    (hJ : Finset.Ico (f.top * b ^ (n - l)) (f.top * b ^ (n - l) + b ^ (n - l)) ⊆ I)
    {u q : ℕ} (hu : 0 < u) (hq : 0 < q) (hqB : Nat.Coprime q (b ^ l)) (huq : Nat.Coprime u q)
    (a : ℕ) :
    ‖∑ m ∈ I.filter (fun m => u ∣ m ∧ m % q = a % q), expCell b n l f θ m‖ ≤
        ((b ^ (n - l) : ℕ) : ℝ) / (((b ^ l : ℕ) : ℝ) * (((u / Nat.gcd u (b ^ l)) * q : ℕ) : ℝ)) + 1 ∧
    2 * d1 (((b : ℝ) ^ l * θ) * (((u / Nat.gcd u (b ^ l)) * q : ℕ) : ℝ)) *
        ‖∑ m ∈ I.filter (fun m => u ∣ m ∧ m % q = a % q), expCell b n l f θ m‖ ≤ 1 := by
  have hB : 0 < b ^ l := pow_pos (by omega) l
  rw [sum_expCell_eq_shift hb f θ I hJ u q a]
  have hcop : Nat.Coprime (Nat.lcm u (b ^ l)) q := by
    have : Nat.Coprime (u * b ^ l) q := Nat.coprime_mul_iff_left.2 ⟨huq, hqB.symm⟩
    exact Nat.Coprime.coprime_dvd_left (Nat.lcm_dvd_mul u _) this
  have h := shiftSet_sum_bounds (s := f.top * b ^ (n - l)) (X := b ^ (n - l)) (u := u) (q := q)
    (rz := f.rz) (a := a) θ hu hq hB hcop
  rw [lcm_eq_mul_div] at h
  have e : (((b ^ l * (u / Nat.gcd u (b ^ l))) * q : ℕ) : ℝ) =
      ((b ^ l : ℕ) : ℝ) * (((u / Nat.gcd u (b ^ l)) * q : ℕ) : ℝ) := by push_cast; ring
  have e2 : θ * (((b ^ l : ℕ) : ℝ) * (((u / Nat.gcd u (b ^ l)) * q : ℕ) : ℝ)) =
      ((b : ℝ) ^ l * θ) * (((u / Nat.gcd u (b ^ l)) * q : ℕ) : ℝ) := by push_cast; ring
  rw [e, e2] at h
  exact h


/-! ## One dyadic range of the divisor-weighted sum -/

theorem sum_tauK_sq_Ico_le (k p P : ℕ) (hp : 1 ≤ p) (hpP : 2 * p ≤ 2 * P) :
    ∑ w ∈ Finset.Ico p (p + p), (tauK k w : ℝ) ^ 2 ≤ (2 * p : ℝ) * Lg (2 * P) ^ (k * k) := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  calc ∑ w ∈ Finset.Ico p (p + p), (tauK k w : ℝ) ^ 2
      ≤ ∑ w ∈ Finset.Icc 1 (2 * p), (2 * p : ℝ) * ((tauK k w : ℝ) ^ 2 / w) := by
        refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (t := Finset.Icc 1 (2 * p))
          (fun w hw => by simp only [Finset.mem_Ico, Finset.mem_Icc] at hw ⊢; omega)
          (fun w _ _ => by positivity)) ?_
        refine Finset.sum_le_sum fun w hw => ?_
        simp only [Finset.mem_Icc] at hw
        have hwR : (0 : ℝ) < w := by exact_mod_cast hw.1
        have hw2 : (w : ℝ) ≤ 2 * p := by exact_mod_cast hw.2
        rw [mul_div_assoc', le_div_iff₀ hwR]
        have := mul_le_mul_of_nonneg_left hw2 (sq_nonneg (tauK k w : ℝ))
        linarith
    _ = (2 * p : ℝ) * ∑ w ∈ Finset.Icc 1 (2 * p), (tauK k w : ℝ) ^ 2 / w := by rw [Finset.mul_sum]
    _ ≤ (2 * p : ℝ) * Lg (2 * p) ^ (k * k) :=
        mul_le_mul_of_nonneg_left (sum_tauK_sq_div_le (2 * p) k) (by positivity)
    _ ≤ (2 * p : ℝ) * Lg (2 * P) ^ (k * k) := by
        gcongr
        · exact zero_le_one.trans (one_le_Lg _)
        · exact Lg_mono (by omega)

theorem sum_tauK_Ico_le (k p P : ℕ) (hp : 1 ≤ p) (hpP : 2 * p ≤ 2 * P) :
    ∑ w ∈ Finset.Ico p (p + p), (tauK k w : ℝ) ≤ (2 * p : ℝ) * Lg (2 * P) ^ k := by
  calc ∑ w ∈ Finset.Ico p (p + p), (tauK k w : ℝ) ≤ ∑ w ∈ Finset.Icc 1 (2 * p), (tauK k w : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun w hw => by simp only [Finset.mem_Ico, Finset.mem_Icc] at hw ⊢; omega)
          (fun w _ _ => Nat.cast_nonneg _)
    _ ≤ ((2 * p : ℕ) : ℝ) * Lg (2 * p) ^ k := sum_tauK_le (2 * p) k
    _ ≤ (2 * p : ℝ) * Lg (2 * P) ^ k := by
        push_cast
        gcongr
        · exact zero_le_one.trans (one_le_Lg _)
        · exact Lg_mono (by omega)


/-- **One dyadic range** `w ∈ [p, 2p)`, `p = 2^j ≤ P`: `Σ τ_k(w) F(w) ≤ 15 L^{k²} Y / t`,
`L = Lg(2P)`, where `F(w) ≤ Y/w + 1` and `‖α w‖ F(w) ≤ 1/2`, and `a_1/v` is a Dirichlet
approximation of `α` with `t⁴ ≤ v ≤ X`, `v t⁸ ≤ Y`, `P t⁴ ≤ Y`. -/
theorem dyadic_piece (α X Y t : ℝ) (a1 : ℤ) (v k P j : ℕ) (hk : 1 ≤ k) (F : ℕ → ℝ)
    (ht : 2 ≤ t) (hv : t ^ 4 ≤ v) (hvX : (v : ℝ) ≤ X) (hcop : Nat.Coprime a1.natAbs v)
    (happ : |α - (a1 : ℝ) / v| ≤ 1 / ((v : ℝ) * X)) (hvY : (v : ℝ) * t ^ 8 ≤ Y)
    (hPY : (P : ℝ) * t ^ 4 ≤ Y) (hF0 : ∀ w, 0 ≤ F w)
    (hFB : ∀ w : ℕ, 1 ≤ w → F w ≤ Y / w + 1) (hFd : ∀ w : ℕ, d1 (α * w) * F w ≤ 1 / 2)
    (hj : 2 ^ j ≤ P) :
    ∑ w ∈ Finset.Ico (2 ^ j) (2 ^ j + 2 ^ j), (tauK k w : ℝ) * F w ≤
      15 * Lg (2 * P) ^ (k * k) * Y / t := by
  set p : ℕ := 2 ^ j with hp
  have hp1 : 1 ≤ p := Nat.one_le_two_pow
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp1
  have ht0 : 0 < t := by linarith
  have ht2 : 4 ≤ t ^ 2 := by nlinarith
  have ht4 : 16 ≤ t ^ 4 := by nlinarith
  have hv0 : (0 : ℝ) < v := by linarith
  have hv2 : 2 ≤ v := by
    have : (2 : ℝ) ≤ v := by linarith
    exact_mod_cast this
  have hpP : 2 * p ≤ 2 * P := by omega
  set L := Lg (2 * P) with hL
  have hL1 : 1 ≤ L := one_le_Lg _
  have hY0 : 0 < Y := by nlinarith [pow_pos ht0 8]
  have hRHS0 : 0 ≤ 15 * L ^ (k * k) * Y / t := by positivity
  by_cases hsmall : (2 * p : ℝ) ≤ t ^ 2
  · -- all `w < 2p ≤ t²`: `‖α w‖ ≥ 1/(2v)`, so `F w ≤ v`
    have hFv : ∀ w ∈ Finset.Ico p (p + p), F w ≤ v := by
      intro w hw
      simp only [Finset.mem_Ico] at hw
      have hwR : (w : ℝ) < t ^ 2 := by
        have : (w : ℝ) < 2 * p := by exact_mod_cast (by omega : w < 2 * p)
        linarith
      have hw1 : 1 ≤ w := by omega
      have hwZ : ((w : ℤ)) ≠ 0 := by omega
      have hsep := dirichlet_sep α X a1 v (by omega) hvX hcop happ (w : ℤ) hwZ (by
        have hab : |((w : ℤ) : ℝ)| = (w : ℝ) := by
          rw [Int.cast_natCast]; exact abs_of_nonneg (Nat.cast_nonneg _)
        rw [hab]
        nlinarith [mul_le_mul_of_nonneg_left hwR.le (by norm_num : (0 : ℝ) ≤ 2)])
      simp only [Int.cast_natCast] at hsep
      have hd := hFd w
      have hdpos : 0 < d1 (α * w) := lt_of_lt_of_le (by positivity) hsep
      have : F w ≤ 1 / (2 * d1 (α * w)) := by
        rw [le_div_iff₀ (by positivity)]; nlinarith
      refine this.trans ?_
      rw [div_le_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_left hsep (by positivity : (0 : ℝ) ≤ 2 * v)
      field_simp at this
      nlinarith
    calc ∑ w ∈ Finset.Ico p (p + p), (tauK k w : ℝ) * F w
        ≤ ∑ w ∈ Finset.Ico p (p + p), (tauK k w : ℝ) * v :=
          Finset.sum_le_sum fun w hw => mul_le_mul_of_nonneg_left (hFv w hw) (Nat.cast_nonneg _)
      _ = (∑ w ∈ Finset.Ico p (p + p), (tauK k w : ℝ)) * v := by rw [Finset.sum_mul]
      _ ≤ ((2 * p : ℝ) * L ^ k) * v :=
          mul_le_mul_of_nonneg_right (sum_tauK_Ico_le k p P hp1 hpP) hv0.le
      _ ≤ (t ^ 2 * L ^ k) * v := by gcongr
      _ = (v * t ^ 2) * L ^ k := by ring
      _ ≤ (Y / t ^ 6) * L ^ k := by
          gcongr
          rw [le_div_iff₀ (by positivity)]
          have : (v : ℝ) * t ^ 2 * t ^ 6 = v * t ^ 8 := by ring
          linarith
      _ ≤ (Y / t) * L ^ (k * k) := by
          have ht1 : t ≤ t ^ 6 := by
            calc t = t ^ 1 := (pow_one t).symm
              _ ≤ t ^ 6 := pow_le_pow_right₀ (by linarith) (by norm_num)
          have h1 : Y / t ^ 6 ≤ Y / t := div_le_div_of_nonneg_left hY0.le ht0 ht1
          have h2 : L ^ k ≤ L ^ (k * k) := pow_le_pow_right₀ hL1 (by nlinarith)
          exact mul_le_mul h1 h2 (by positivity) (by positivity)
      _ ≤ 15 * L ^ (k * k) * Y / t := by
          have : 0 ≤ L ^ (k * k) * (Y / t) := by positivity
          calc (Y / t) * L ^ (k * k) = L ^ (k * k) * (Y / t) := by ring
            _ ≤ 15 * (L ^ (k * k) * (Y / t)) := by linarith
            _ = _ := by ring
  · push Not at hsmall
    -- Cauchy–Schwarz with the range sum
    set B : ℝ := Y / p + 1 with hB
    have hB0 : 0 < B := by positivity
    set f' : ℕ → ℝ := fun w => if w ∈ Finset.Ico p (p + p) then F w else 0 with hf'
    have hrs := range_sum α X a1 v hv2 hvX hcop happ p p f' B hB0
      (fun w => by simp only [hf']; split_ifs <;> [exact hF0 w; exact le_refl _])
      (fun w => by
        simp only [hf']
        split_ifs with hw
        · simp only [Finset.mem_Ico] at hw
          refine (hFB w (by omega)).trans ?_
          rw [hB]
          have : Y / w ≤ Y / p := div_le_div_of_nonneg_left hY0.le hpR (by exact_mod_cast hw.1)
          linarith
        · exact hB0.le)
      (fun w => by
        simp only [hf']
        split_ifs
        · exact hFd w
        · simp)
    have hF2 : ∑ w ∈ Finset.Ico p (p + p), F w ^ 2 ≤ (3 * p / v + 1) * (4 * B ^ 2 + 4 * B * v) := by
      refine le_trans (le_of_eq ?_) hrs
      refine Finset.sum_congr rfl fun w hw => ?_
      simp only [hf', if_pos hw]
    have hCS := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Ico p (p + p)) (fun w => (tauK k w : ℝ)) F
    have hT2 := sum_tauK_sq_Ico_le k p P hp1 hpP
    have halg := dyadic_alg p v Y t ht hsmall.le hv hvY (by
      have : (p : ℝ) ≤ P := by exact_mod_cast hj
      nlinarith [pow_pos ht0 4])
    set S := ∑ w ∈ Finset.Ico p (p + p), (tauK k w : ℝ) * F w with hS
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun w _ => mul_nonneg (Nat.cast_nonneg _) (hF0 w)
    have hLk : 1 ≤ L ^ (k * k) := one_le_pow₀ hL1
    have hS2 : S ^ 2 ≤ (15 * L ^ (k * k) * Y / t) ^ 2 := by
      calc S ^ 2 ≤ (∑ w ∈ Finset.Ico p (p + p), (tauK k w : ℝ) ^ 2) *
            ∑ w ∈ Finset.Ico p (p + p), F w ^ 2 := hCS
        _ ≤ ((2 * p : ℝ) * L ^ (k * k)) * ((3 * p / v + 1) * (4 * B ^ 2 + 4 * B * v)) :=
            mul_le_mul hT2 hF2 (Finset.sum_nonneg fun w _ => sq_nonneg _) (by positivity)
        _ = L ^ (k * k) * ((2 * p) * (3 * p / v + 1) * (4 * B ^ 2 + 4 * B * v)) := by ring
        _ ≤ L ^ (k * k) * (208 * Y ^ 2 / t ^ 2) := mul_le_mul_of_nonneg_left halg (by positivity)
        _ ≤ (15 * L ^ (k * k) * Y / t) ^ 2 := by
            rw [div_pow, mul_pow, mul_pow, div_eq_mul_inv, div_eq_mul_inv]
            have h0 : 0 ≤ Y ^ 2 * (t ^ 2)⁻¹ := by positivity
            have : L ^ (k * k) ≤ (L ^ (k * k)) ^ 2 := by nlinarith
            nlinarith [mul_le_mul_of_nonneg_right this h0]
    exact le_of_sq_le_sq hS2 hRHS0 |> fun h => by simpa using h


/-- **The divisor-weighted sum over `w ≤ P`** (Subcase B, Cauchy–Schwarz over dyadic ranges). -/
theorem dyadic_total (α X Y t : ℝ) (a1 : ℤ) (v k P : ℕ) (hk : 1 ≤ k) (hP1 : 1 ≤ P) (F : ℕ → ℝ)
    (ht : 2 ≤ t) (hv : t ^ 4 ≤ v) (hvX : (v : ℝ) ≤ X) (hcop : Nat.Coprime a1.natAbs v)
    (happ : |α - (a1 : ℝ) / v| ≤ 1 / ((v : ℝ) * X)) (hvY : (v : ℝ) * t ^ 8 ≤ Y)
    (hPY : (P : ℝ) * t ^ 4 ≤ Y) (hF0 : ∀ w, 0 ≤ F w)
    (hFB : ∀ w : ℕ, 1 ≤ w → F w ≤ Y / w + 1) (hFd : ∀ w : ℕ, d1 (α * w) * F w ≤ 1 / 2) :
    ∑ w ∈ Finset.Icc 1 P, (tauK k w : ℝ) * F w ≤
      ((Nat.log 2 P : ℕ) + 1) * (15 * Lg (2 * P) ^ (k * k) * Y / t) := by
  set J := Nat.log 2 P with hJ
  have hmaps : ∀ w ∈ Finset.Icc 1 P, Nat.log 2 w ∈ Finset.range (J + 1) := by
    intro w hw
    simp only [Finset.mem_Icc] at hw
    simp only [Finset.mem_range]
    exact Nat.lt_succ_of_le (Nat.log_mono_right hw.2)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  calc ∑ j ∈ Finset.range (J + 1), ∑ w ∈ (Finset.Icc 1 P).filter (fun w => Nat.log 2 w = j),
        (tauK k w : ℝ) * F w
      ≤ ∑ j ∈ Finset.range (J + 1), (15 * Lg (2 * P) ^ (k * k) * Y / t) := by
        refine Finset.sum_le_sum fun j hj => ?_
        simp only [Finset.mem_range] at hj
        have hjP : 2 ^ j ≤ P := by
          calc 2 ^ j ≤ 2 ^ J := Nat.pow_le_pow_right (by norm_num) (by omega)
            _ ≤ P := Nat.pow_log_le_self 2 (by omega)
        refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (t := Finset.Ico (2 ^ j) (2 ^ j + 2 ^ j))
          ?_ (fun w _ _ => mul_nonneg (Nat.cast_nonneg _) (hF0 w))) ?_
        · intro w hw
          simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico] at hw ⊢
          have h1 := Nat.pow_log_le_self 2 (show w ≠ 0 by omega)
          have h2 := Nat.lt_pow_succ_log_self (show 1 < 2 by norm_num) w
          rw [hw.2] at h1 h2
          constructor
          · exact h1
          · rw [pow_succ] at h2; omega
        · exact dyadic_piece α X Y t a1 v k P j hk F ht hv hvX hcop happ hvY hPY hF0 hFB hFd hjP
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring


/-! ## Regrouping the pairs `(u, q)` by `w = (u / (u, B)) q` -/

theorem gcd_dvd_aux (u B : ℕ) : Nat.gcd u B ∣ u := Nat.gcd_dvd_left u B

/-- Regrouping: the fibre of `(u,q) ↦ (u/(u,B)) q` over `w` embeds in `divisors(w) × [1, D0]`. -/
theorem regroup (B C0 D0 U0 Q0 : ℕ) (hB : 0 < B) (wt F : ℕ → ℝ) (hwt0 : ∀ u, 0 ≤ wt u)
    (hwt : ∀ u, wt u ≤ (tauK C0 u : ℝ))
    (hD : ∀ u, 1 ≤ u → u ≤ U0 → wt u ≠ 0 → Nat.gcd u B ≤ D0) (hF0 : ∀ w, 0 ≤ F w) :
    ∑ q ∈ Finset.Icc 1 Q0, ∑ u ∈ Finset.Icc 1 U0, wt u * F ((u / Nat.gcd u B) * q) ≤
      ((D0 : ℝ) * Lg D0 ^ C0) * ∑ w ∈ Finset.Icc 1 (U0 * Q0), (tauK (C0 + 1) w : ℝ) * F w := by
  set ψ : ℕ × ℕ → ℕ := fun x => (x.2 / Nat.gcd x.2 B) * x.1 with hψ
  have hswap : ∑ q ∈ Finset.Icc 1 Q0, ∑ u ∈ Finset.Icc 1 U0, wt u * F ((u / Nat.gcd u B) * q) =
      ∑ x ∈ (Finset.Icc 1 Q0) ×ˢ (Finset.Icc 1 U0), wt x.2 * F (ψ x) := by
    rw [Finset.sum_product]
  rw [hswap]
  have hmaps : ∀ x ∈ (Finset.Icc 1 Q0) ×ˢ (Finset.Icc 1 U0), ψ x ∈ Finset.Icc 1 (U0 * Q0) := by
    intro x hx
    simp only [Finset.mem_product, Finset.mem_Icc] at hx
    simp only [hψ, Finset.mem_Icc]
    have hg : 0 < Nat.gcd x.2 B := Nat.gcd_pos_of_pos_right _ hB
    have hdiv : 0 < x.2 / Nat.gcd x.2 B := Nat.div_pos (Nat.le_of_dvd (by omega) (gcd_dvd_aux _ _)) hg
    refine ⟨Nat.mul_pos hdiv (by omega), ?_⟩
    calc (x.2 / Nat.gcd x.2 B) * x.1 ≤ x.2 * x.1 :=
          Nat.mul_le_mul_right _ (Nat.div_le_self _ _)
      _ ≤ U0 * Q0 := Nat.mul_le_mul hx.2.2 hx.1.2
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun w hw => ?_
  simp only [Finset.mem_Icc] at hw
  -- the fibre over `w`
  set Fib := ((Finset.Icc 1 Q0) ×ˢ (Finset.Icc 1 U0)).filter (fun x => ψ x = w) with hFib
  have hfib : ∑ x ∈ Fib, wt x.2 * F (ψ x) = F w * ∑ x ∈ Fib, wt x.2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    simp only [hFib, Finset.mem_filter] at hx
    rw [hx.2]; ring
  rw [hfib]
  set Fib' := Fib.filter (fun x => wt x.2 ≠ 0) with hFib'
  have hFw0 : 0 ≤ F w := hF0 w
  have hsumF : ∑ x ∈ Fib, wt x.2 = ∑ x ∈ Fib', wt x.2 :=
    (Finset.sum_subset (Finset.filter_subset _ _) (fun x hx hn => by
      simp only [hFib', Finset.mem_filter, not_and, not_not] at hn; exact hn hx)).symm
  rw [hsumF]
  have hmem : ∀ x : ℕ × ℕ, x ∈ Fib' ↔ ((1 ≤ x.1 ∧ x.1 ≤ Q0) ∧ (1 ≤ x.2 ∧ x.2 ≤ U0)) ∧
      ψ x = w ∧ wt x.2 ≠ 0 := by
    intro x
    simp only [hFib', hFib, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, and_assoc]
  set φ : ℕ × ℕ → ℕ × ℕ := fun x => (x.2 / Nat.gcd x.2 B, Nat.gcd x.2 B) with hφ
  have hinj : Set.InjOn φ Fib' := by
    intro x hx y hy hxy
    have hx' := (hmem x).1 hx
    have hy' := (hmem y).1 hy
    simp only [hφ, Prod.mk.injEq] at hxy
    obtain ⟨h1, h2⟩ := hxy
    have hu : x.2 = y.2 := by
      have e1 := Nat.div_mul_cancel (gcd_dvd_aux x.2 B)
      have e2 := Nat.div_mul_cancel (gcd_dvd_aux y.2 B)
      rw [← e1, ← e2, h1, h2]
    have hpos : 0 < y.2 / Nat.gcd y.2 B := Nat.div_pos
      (Nat.le_of_dvd (by omega) (gcd_dvd_aux _ _)) (Nat.gcd_pos_of_pos_right _ hB)
    have hq : x.1 = y.1 := by
      have e : (y.2 / Nat.gcd y.2 B) * x.1 = (y.2 / Nat.gcd y.2 B) * y.1 := by
        have a1 : ψ x = w := hx'.2.1
        have a2 : ψ y = w := hy'.2.1
        simp only [hψ] at a1 a2
        rw [hu] at a1; rw [a1, a2]
      exact Nat.eq_of_mul_eq_mul_left hpos e
    exact Prod.ext hq hu
  have hsub : Fib'.image φ ⊆ w.divisors ×ˢ Finset.Icc 1 D0 := by
    intro y hy
    rw [Finset.mem_image] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    have hx' := (hmem x).1 hx
    simp only [hφ, Finset.mem_product, Nat.mem_divisors, Finset.mem_Icc]
    have hg : 0 < Nat.gcd x.2 B := Nat.gcd_pos_of_pos_right _ hB
    have hψx : (x.2 / Nat.gcd x.2 B) * x.1 = w := hx'.2.1
    exact ⟨⟨⟨x.1, hψx.symm⟩, by omega⟩, hg, hD x.2 hx'.1.2.1 hx'.1.2.2 hx'.2.2⟩
  have hwt_le : ∀ x ∈ Fib', wt x.2 ≤ (tauK C0 (φ x).1 : ℝ) * (tauK C0 (φ x).2 : ℝ) := by
    intro x hx
    have hu : x.2 = (x.2 / Nat.gcd x.2 B) * Nat.gcd x.2 B := (Nat.div_mul_cancel (gcd_dvd_aux x.2 B)).symm
    calc wt x.2 ≤ (tauK C0 x.2 : ℝ) := hwt _
      _ = (tauK C0 ((x.2 / Nat.gcd x.2 B) * Nat.gcd x.2 B) : ℝ) := by rw [← hu]
      _ ≤ _ := tauK_mul_le_real _ _ _
  calc F w * ∑ x ∈ Fib', wt x.2
      ≤ F w * ∑ x ∈ Fib', (tauK C0 (φ x).1 : ℝ) * (tauK C0 (φ x).2 : ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hwt_le) hFw0
    _ = F w * ∑ y ∈ Fib'.image φ, (tauK C0 y.1 : ℝ) * (tauK C0 y.2 : ℝ) := by
        rw [Finset.sum_image hinj]
    _ ≤ F w * ∑ y ∈ w.divisors ×ˢ Finset.Icc 1 D0, (tauK C0 y.1 : ℝ) * (tauK C0 y.2 : ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun y _ _ => mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))) hFw0
    _ = F w * ((tauK (C0 + 1) w : ℝ) * ∑ d ∈ Finset.Icc 1 D0, (tauK C0 d : ℝ)) := by
        rw [Finset.sum_product]
        dsimp only
        rw [← Finset.sum_mul_sum]
        have : ∑ d ∈ w.divisors, (tauK C0 d : ℝ) = (tauK (C0 + 1) w : ℝ) := by
          rw [dv_tauK_succ]; push_cast; rfl
        rw [this]
    _ ≤ F w * ((tauK (C0 + 1) w : ℝ) * ((D0 : ℝ) * Lg D0 ^ C0)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) hFw0
        exact sum_tauK_le D0 C0
    _ = ((D0 : ℝ) * Lg D0 ^ C0) * ((tauK (C0 + 1) w : ℝ) * F w) := by ring


/-! ## `𝓜_F` against `e^{c√n}` -/

/-- `𝓜_F (log N)^{C_0} ≪ e^{c√n}` for every `0 < c ≤ 1` (`𝓜_F = exp(O(log n log log n))`). -/
theorem massF_Lg_le_c (b C0 : ℕ) (hb : 2 ≤ b) {Cθ BF : ℝ} (hCθ : 1 ≤ Cθ) (hBF : 0 < BF)
    {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) :
    ∃ K1 : ℝ, 0 < K1 ∧ ∀ n : ℕ, 1 ≤ n →
      massF Cθ BF n * Lg (b ^ n) ^ C0 ≤ K1 * Real.exp (c * Real.sqrt n) := by
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have hlb : 0 < Real.log b := Real.log_pos hb1
  set c3 := Real.log (1 + Real.log b) with hc3
  have hc3 : 0 ≤ c3 := Real.log_nonneg (by linarith)
  set A := Real.log Cθ + BF with hA
  have hlC : 0 ≤ Real.log Cθ := Real.log_nonneg hCθ
  have hA0 : 0 < A := by linarith
  set δ := c / (4 * Cθ * A + 2 * ((C0 : ℝ) + 1) * (1 + c3) + 1) with hδ
  have hden : 0 < 4 * Cθ * A + 2 * ((C0 : ℝ) + 1) * (1 + c3) + 1 := by positivity
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ * (4 * Cθ * A + 2 * ((C0 : ℝ) + 1) * (1 + c3) + 1) = c := by
    rw [hδ]; field_simp
  have hδle : δ ≤ 1 := by
    have : 0 ≤ δ * (4 * Cθ * A + 2 * ((C0 : ℝ) + 1) * (1 + c3)) := by positivity
    linarith [hδ1, this]
  have hδc : δ ≤ c := by
    have : 0 ≤ δ * (4 * Cθ * A + 2 * ((C0 : ℝ) + 1) * (1 + c3)) := by positivity
    linarith [hδ1, this]
  obtain ⟨N1, hN1⟩ := sa_eventually_log_le (r := 1 / 4) (by norm_num) hδ0
  set f : ℕ → ℝ := fun n => massF Cθ BF n * Lg (b ^ n) ^ C0 with hf
  have hf0 : ∀ n, 0 ≤ f n := by
    intro n
    have hL : 0 ≤ Lg (b ^ n) := Lg_nonneg _
    have hM : 0 ≤ Cθ * (1 + Real.log (MF BF n)) := by
      have : 0 ≤ Real.log (MF BF n) := by unfold MF; exact Real.log_natCast_nonneg _
      positivity
    exact mul_nonneg (Real.rpow_nonneg hM _) (pow_nonneg hL _)
  have large : ∀ n, max (max N1 ⌈(1 / δ) ^ 4⌉₊) 1 ≤ n → f n ≤ Real.exp (c * Real.sqrt n) := by
    intro n hn
    have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
    have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    set y := (n : ℝ) ^ ((1 : ℝ) / 4) with hy
    set lam := Real.log n with hlam
    have hlam0 : 0 ≤ lam := Real.log_nonneg hnR
    have hlamy : lam ≤ δ * y := hN1 n (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn)
    have hy1 : 1 / δ ≤ y := sa_quarter_ge (by positivity) n
      (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn)
    have hδy : 1 ≤ δ * y := by rwa [div_le_iff₀ hδ0, mul_comm] at hy1
    have hy0 : 1 ≤ y := by
      have : δ * y ≤ y := mul_le_of_le_one_left (by positivity) hδle
      linarith
    have hyy : y * y = Real.sqrt n := sa_quarter n
    -- the logarithm of `massF`
    have hM1 := sa_MF_ge_one hBF hn1
    have hlogM := sa_log_MF_le hBF hn1
    have hlogM0 : 0 ≤ Real.log (MF BF n) := Real.log_nonneg hM1
    have hbase : 1 ≤ Cθ * (1 + Real.log (MF BF n)) :=
      one_le_mul_of_one_le_of_one_le hCθ (by linarith)
    have hL1 : Real.log (Cθ * (1 + Real.log (MF BF n))) ≤ A * δ * y := by
      rw [Real.log_mul (by linarith) (by linarith)]
      have h1 : Real.log (1 + Real.log (MF BF n)) ≤ Real.log (MF BF n) := by
        have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 1 + Real.log (MF BF n) by linarith)
        linarith
      have h2 : Real.log Cθ ≤ Real.log Cθ * (δ * y) := le_mul_of_one_le_right hlC hδy
      have h3 : BF * lam ≤ BF * (δ * y) := mul_le_mul_of_nonneg_left hlamy hBF.le
      rw [hA]; linarith
    have hmass : massF Cθ BF n = Real.exp (Real.log (Cθ * (1 + Real.log (MF BF n))) *
        (Cθ * (1 + lam))) := by
      unfold massF; rw [Real.rpow_def_of_pos (by linarith)]
    -- the logarithm of `Lg`
    have hLg : Lg (b ^ n) = 1 + n * Real.log b := by
      unfold Lg; rw [Nat.cast_pow, Real.log_pow]
    have hLg1 : 1 ≤ Lg (b ^ n) := one_le_Lg _
    have hLgle : Real.log (Lg (b ^ n)) ≤ (1 + c3) * δ * y := by
      have h1 : Lg (b ^ n) ≤ n * (1 + Real.log b) := by rw [hLg]; linarith
      have h2 : Real.log (Lg (b ^ n)) ≤ lam + c3 := by
        calc Real.log (Lg (b ^ n)) ≤ Real.log (n * (1 + Real.log b)) :=
              Real.log_le_log (by linarith) h1
          _ = lam + c3 := by rw [Real.log_mul (by linarith) (by linarith)]
      have h3 : c3 ≤ c3 * (δ * y) := le_mul_of_one_le_right hc3 hδy
      linarith
    have hpow : Lg (b ^ n) ^ C0 = Real.exp (C0 * Real.log (Lg (b ^ n))) := by
      rw [← Real.log_pow, Real.exp_log (by positivity)]
    show f n ≤ Real.exp (c * Real.sqrt n)
    simp only [hf]
    rw [hmass, hpow, ← Real.exp_add, ← hyy]
    apply Real.exp_le_exp.2
    -- `Cθ (1 + λ) log(...) + C0 log Lg ≤ y^2`
    have hlog0 : 0 ≤ Real.log (Cθ * (1 + Real.log (MF BF n))) := Real.log_nonneg hbase
    have t1 : Real.log (Cθ * (1 + Real.log (MF BF n))) * (Cθ * (1 + lam)) ≤
        (A * δ * y) * (Cθ * (2 * δ * y)) := by
      apply mul_le_mul hL1 _ (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have t2 : (C0 : ℝ) * Real.log (Lg (b ^ n)) ≤ C0 * ((1 + c3) * δ * y) :=
      mul_le_mul_of_nonneg_left hLgle (Nat.cast_nonneg _)
    have hk1 : 4 * Cθ * A * δ ≤ c := by
      have : 0 ≤ δ * (2 * ((C0 : ℝ) + 1) * (1 + c3) + 1) := by positivity
      linarith [hδ1, this]
    have hk2 : 2 * ((C0 : ℝ) + 1) * (1 + c3) * δ ≤ c := by
      have : 0 ≤ δ * (4 * Cθ * A + 1) := by positivity
      linarith [hδ1, this]
    have e1 : (A * δ * y) * (Cθ * (2 * δ * y)) = (4 * Cθ * A * δ) * δ * (y * y) / 2 := by ring
    have e1' : (4 * Cθ * A * δ) * δ * (y * y) / 2 ≤ c * (y * y) / 2 := by
      have : (4 * Cθ * A * δ) * δ ≤ c := by
        calc (4 * Cθ * A * δ) * δ ≤ c * 1 := mul_le_mul hk1 hδle hδ0.le hc0.le
          _ = c := mul_one c
      have hyy0 : 0 ≤ y * y := by positivity
      have := mul_le_mul_of_nonneg_right this hyy0
      linarith
    have e2 : (C0 : ℝ) * ((1 + c3) * δ * y) ≤ c * (y * y) / 2 := by
      have h1 : (C0 : ℝ) * ((1 + c3) * δ) ≤ c / 2 := by
        have : (C0 : ℝ) * ((1 + c3) * δ) ≤ ((C0 : ℝ) + 1) * ((1 + c3) * δ) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        linarith
      have h2 : (C0 : ℝ) * ((1 + c3) * δ * y) ≤ c / 2 * y := by
        have := mul_le_mul_of_nonneg_right h1 (by linarith : (0:ℝ) ≤ y)
        linarith
      have h3 : c / 2 * y ≤ c * (y * y) / 2 := by
        have := mul_le_mul_of_nonneg_left hy0 (mul_nonneg hc0.le (by linarith) : (0:ℝ) ≤ c * y)
        linarith
      linarith
    linarith

  have hlarge : ∀ n, max (max N1 ⌈(1 / δ) ^ 4⌉₊) 1 ≤ n → f n ≤ Real.exp (c * Real.sqrt n) := by
    intro n hn
    exact large n hn
  obtain ⟨K, hK, hKb⟩ := sa_bound_of_ge (f := f) (g := fun n => Real.exp (c * Real.sqrt n)) hf0
    (fun n => Real.one_le_exp (by positivity)) (max (max N1 ⌈(1 / δ) ^ 4⌉₊) 1) hlarge
  exact ⟨K, hK, fun n _ => hKb n⟩



/-! ## The envelope function `Fb` -/

/-- `min(Y/w + 1, 1/(2‖α w‖))`, with the convention that it is `Y/w + 1` when `‖α w‖ = 0`. -/
noncomputable def Fb (α Y : ℝ) (w : ℕ) : ℝ :=
  if d1 (α * w) = 0 then Y / w + 1 else min (Y / w + 1) (1 / (2 * d1 (α * w)))

theorem Fb_nonneg {α Y : ℝ} (hY : 0 ≤ Y) (w : ℕ) : 0 ≤ Fb α Y w := by
  unfold Fb; split_ifs
  · exact add_nonneg (div_nonneg hY (Nat.cast_nonneg _)) zero_le_one
  · exact le_min (add_nonneg (div_nonneg hY (Nat.cast_nonneg _)) zero_le_one)
      (div_nonneg zero_le_one (by linarith [d1_nonneg (α * w)]))

theorem Fb_le {α Y : ℝ} (w : ℕ) : Fb α Y w ≤ Y / w + 1 := by
  unfold Fb; split_ifs
  · exact le_rfl
  · exact min_le_left _ _

theorem Fb_d1 {α Y : ℝ} (w : ℕ) : d1 (α * w) * Fb α Y w ≤ 1 / 2 := by
  unfold Fb; split_ifs with h
  · rw [h]; norm_num
  · have hpos : 0 < d1 (α * w) := lt_of_le_of_ne (d1_nonneg _) (Ne.symm h)
    calc d1 (α * w) * min (Y / w + 1) (1 / (2 * d1 (α * w))) ≤ d1 (α * w) * (1 / (2 * d1 (α * w))) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hpos.le
      _ = 1 / 2 := by field_simp

theorem le_Fb {α Y : ℝ} {x : ℝ} (w : ℕ) (h1 : x ≤ Y / w + 1) (h2 : 2 * d1 (α * w) * x ≤ 1) :
    x ≤ Fb α Y w := by
  unfold Fb; split_ifs with h
  · exact h1
  · have hpos : 0 < d1 (α * w) := lt_of_le_of_ne (d1_nonneg _) (Ne.symm h)
    refine le_min h1 ?_
    rw [le_div_iff₀ (by positivity)]; linarith


/-! ## The Type I sum of one frequency, large `n` -/

theorem Lg_le_succ (D : ℕ) (hD : 1 ≤ D) : Lg D ≤ (D : ℝ) + 1 := by
  unfold Lg
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have := Real.log_le_sub_one_of_pos hD'
  linarith

/-- `gcd(u, b^l) ≤ D_0` whenever the weight `α_low(u)` is non-zero. -/
theorem gcd_le_D0 {b l u : ℕ} {S : ℝ} {α : ℕ → ℂ} (hb : 1 ≤ b) (hu : 1 ≤ u)
    (hne : alphaLow b S α u ≠ 0) : Nat.gcd u (b ^ l) ≤ max ⌊S⌋₊ l := by
  have hs : (sPart b u : ℝ) ≤ S := by
    unfold alphaLow at hne; by_contra h; rw [if_neg h] at hne; exact hne rfl
  by_cases hlu : l ≤ u
  · have h1 : Nat.gcd u (b ^ l) ∣ sPart b u := by
      unfold sPart
      exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
        ((Nat.gcd_dvd_right _ _).trans (pow_dvd_pow b hlu))
    have h2 : Nat.gcd u (b ^ l) ≤ sPart b u :=
      Nat.le_of_dvd (by unfold sPart; exact Nat.gcd_pos_of_pos_left _ (by omega)) h1
    exact (h2.trans (Nat.le_floor hs)).trans (le_max_left _ _)
  · push Not at hlu
    exact (Nat.gcd_le_left _ (by omega)).trans (by omega)


set_option maxHeartbeats 1600000 in
/-- **Subcase B, large `n`**: the Type I sum of `e(θ m)` on the cell is at most
`2 (D_0+1)^{C_0+1} (log_2 P + 1) · 15 L^{(C_0+1)²} Y / t`, `P = U_0 Q_0`, `L = Lg(2P)`,
`Y = b^{n-l}/b^l`, `D_0 = max(⌊S_0⌋, l, 1)`, once `t⁴ ≤ v_1 ≤ X_0`, `v_1 t⁸ ≤ Y`, `P t⁴ ≤ Y`. -/
theorem sb_large {b r C0 : ℕ} {ε Kc : ℝ} {R0 : ℕ} {BF : ℝ} (hb : 2 ≤ b) (hr : 2 ≤ r)
    {n L R U0 Q0 : ℕ} {α : ℕ → ℂ} {f : TwCyl}
    (hctx : PCCtx b r C0 ε Kc R0 n L R U0 Q0 α f) (hP1 : 1 ≤ U0 * Q0)
    (θ : ℝ) (a1 : ℤ) (v1 : ℕ) (t Y : ℝ) (ht : 2 ≤ t) (hv : t ^ 4 ≤ v1)
    (hvX : (v1 : ℝ) ≤ X0D b n (collar b ε n)) (hcop : Nat.Coprime a1.natAbs v1)
    (happ : |(b : ℝ) ^ collar b ε n * θ - (a1 : ℝ) / v1| ≤ 1 / ((v1 : ℝ) * X0D b n (collar b ε n)))
    (hvY : (v1 : ℝ) * t ^ 8 ≤ Y) (hPY : ((U0 * Q0 : ℕ) : ℝ) * t ^ 4 ≤ Y)
    (hY : Y = ((b ^ (n - collar b ε n) : ℕ) : ℝ) / ((b ^ collar b ε n : ℕ) : ℝ)) :
    typeISum (radNat (b * r)) (expCell b n (collar b ε n) f θ) (Finset.Ico L R) U0 Q0
        (alphaLow b (S0F BF n) α) ≤
      2 * (((max (max ⌊S0F BF n⌋₊ (collar b ε n)) 1 : ℕ) : ℝ) + 1) ^ (C0 + 1) *
        (((Nat.log 2 (U0 * Q0) : ℕ) : ℝ) + 1) *
        (15 * Lg (2 * (U0 * Q0)) ^ ((C0 + 1) * (C0 + 1)) * Y / t) := by
  obtain ⟨hL, hLR, hR, hUQ, hα, hWF, hr0R, hint⟩ := hctx
  set l := collar b ε n with hl
  set S0 := S0F BF n with hS0
  set W := radNat (b * r)
  set D0 : ℕ := max (max ⌊S0⌋₊ l) 1 with hD0
  obtain ⟨htop, hrz, hr01, hr0b, hr0p, -, -, -, -⟩ := hWF
  have hJ : Finset.Ico (f.top * b ^ (n - l)) (f.top * b ^ (n - l) + b ^ (n - l)) ⊆ Finset.Ico L R := by
    intro m hm
    rw [Finset.mem_Ico] at hm ⊢
    have h1 := hint.1; have h2 := hint.2
    rw [Nat.add_mul, one_mul] at h2
    constructor <;> omega
  have hY0 : 0 ≤ Y := by
    have : 0 ≤ ((b ^ (n - l) : ℕ) : ℝ) / ((b ^ l : ℕ) : ℝ) := by positivity
    rw [hY]; exact this
  set αr : ℝ := (b : ℝ) ^ l * θ with hαr
  set Fv : ℕ → ℝ := fun w => Fb αr Y w with hFv
  have hcls : ∀ q, 1 ≤ q → q ≤ Q0 → Nat.Coprime q W → ∀ u, 1 ≤ u → u ≤ U0 → Nat.Coprime u q →
      ∀ a, ‖∑ m ∈ (Finset.Ico L R).filter (fun m => u ∣ m ∧ m % q = a % q), expCell b n l f θ m‖ ≤
        Fv (((u / Nat.gcd u (b ^ l)) * q : ℕ)) := by
    intro q hq1 _ hqW u hu1 _ huq a
    obtain ⟨hqb, _⟩ := sa_coprime_q hb hr hqW hr0p
    have hqB : Nat.Coprime q (b ^ l) := Nat.Coprime.pow_right l hqb
    obtain ⟨c1, c2⟩ := expCell_class_bound (by omega) f θ (Finset.Ico L R) hJ
      (by omega) (by omega) hqB huq a
    refine le_Fb _ ?_ ?_
    · rw [hY, div_div]; exact c1
    · exact c2
  have hf0 : ∀ u q, 0 ≤ Fv (((u / Nat.gcd u (b ^ l)) * q : ℕ)) := fun u q => Fb_nonneg hY0 _
  have h1 := typeISum_le_of_class_bound W (expCell b n l f θ) (Finset.Ico L R) U0 Q0
    (alphaLow b S0 α) (fun u q => Fv (((u / Nat.gcd u (b ^ l)) * q : ℕ))) hf0 hcls
  -- regroup
  have hreg := regroup (b ^ l) C0 D0 U0 Q0 (pow_pos (by omega) l) (fun u => ‖alphaLow b S0 α u‖) Fv
    (fun u => norm_nonneg _) (fun u => norm_alphaLow_le hα u)
    (fun u hu1 _ hne => by
      have := gcd_le_D0 (l := l) (b := b) (S := S0) (α := α) (by omega) hu1
        (fun h => hne (by rw [h, norm_zero]))
      exact this.trans (le_max_left _ _))
    (fun w => Fb_nonneg hY0 w)
  have hdy := dyadic_total αr (X0D b n l : ℝ) Y t a1 v1 (C0 + 1) (U0 * Q0) (by omega) hP1 Fv ht hv
    hvX hcop happ hvY hPY (fun w => Fb_nonneg hY0 w) (fun w _ => Fb_le w) (fun w => Fb_d1 w)
  have hD0le : (D0 : ℝ) * Lg D0 ^ C0 ≤ ((D0 : ℝ) + 1) ^ (C0 + 1) := by
    have hD1 : 1 ≤ D0 := le_max_right _ _
    have hLg := Lg_le_succ D0 hD1
    have h0 : 0 ≤ Lg D0 := Lg_nonneg _
    calc (D0 : ℝ) * Lg D0 ^ C0 ≤ ((D0 : ℝ) + 1) * ((D0 : ℝ) + 1) ^ C0 := by
          gcongr
          · linarith
        _ = _ := by ring
  have hpos : 0 ≤ (((Nat.log 2 (U0 * Q0) : ℕ) : ℝ) + 1) * (15 * Lg (2 * (U0 * Q0)) ^ ((C0 + 1) * (C0 + 1)) * Y / t) := by
    have : 0 ≤ Lg (2 * (U0 * Q0)) := Lg_nonneg _
    have ht0 : 0 < t := by linarith
    positivity
  calc typeISum W (expCell b n l f θ) (Finset.Ico L R) U0 Q0 (alphaLow b S0 α)
      ≤ ∑ q ∈ Finset.Icc 1 Q0, ∑ u ∈ Finset.Icc 1 U0, ‖alphaLow b S0 α u‖ *
          (2 * Fv (((u / Nat.gcd u (b ^ l)) * q : ℕ))) := h1
    _ = 2 * ∑ q ∈ Finset.Icc 1 Q0, ∑ u ∈ Finset.Icc 1 U0, ‖alphaLow b S0 α u‖ *
          Fv (((u / Nat.gcd u (b ^ l)) * q : ℕ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        ring
    _ ≤ 2 * (((D0 : ℝ) * Lg D0 ^ C0) * ∑ w ∈ Finset.Icc 1 (U0 * Q0), (tauK (C0 + 1) w : ℝ) * Fv w) :=
        mul_le_mul_of_nonneg_left hreg (by norm_num)
    _ ≤ 2 * (((D0 : ℝ) + 1) ^ (C0 + 1) * ((((Nat.log 2 (U0 * Q0) : ℕ) : ℝ) + 1) *
          (15 * Lg (2 * (U0 * Q0)) ^ ((C0 + 1) * (C0 + 1)) * Y / t))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        exact mul_le_mul hD0le hdy (Finset.sum_nonneg fun w _ => mul_nonneg (Nat.cast_nonneg _)
          (Fb_nonneg hY0 w)) (by positivity)
    _ = _ := by ring


/-! ## Polynomial size of the divisor factors -/

theorem collar_le_n (b : ℕ) (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1 / 100) (n : ℕ) : collar b ε n ≤ n := by
  unfold collar
  apply Nat.ceil_le.2
  have hk : kappaQ1 b ε ≤ 1 := by
    unfold kappaQ1
    exact (min_le_right _ _).trans ((min_le_left _ _).trans (by norm_num))
  have : kappaQ1 b ε * n ≤ 1 * n := mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg _)
  linarith

/-- `2 (D_0+1)^{C_0+1} (log_2 P + 1) 15 Lg(2P)^{(C_0+1)²} ≤ K n^E` for `P ≤ b^n`. -/
theorem sb_poly (b C0 : ℕ) (hb : 2 ≤ b) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1 / 100) {BF : ℝ}
    (hBF : 0 < BF) :
    ∃ (Kg : ℝ) (E : ℕ), 0 < Kg ∧ ∀ n : ℕ, 1 ≤ n → ∀ P : ℕ, 1 ≤ P → P ≤ b ^ n →
      2 * (((max (max ⌊S0F BF n⌋₊ (collar b ε n)) 1 : ℕ) : ℝ) + 1) ^ (C0 + 1) *
        (((Nat.log 2 P : ℕ) : ℝ) + 1) * (15 * Lg (2 * P) ^ ((C0 + 1) * (C0 + 1))) ≤
      Kg * (n : ℝ) ^ E := by
  set e1 : ℕ := max 1 ⌈BF / 8⌉₊ with he1
  set E : ℕ := e1 * (C0 + 1) + 1 + (C0 + 1) * (C0 + 1) with hE
  refine ⟨2 ^ (C0 + 1) * (b + 1) * (3 + b) ^ ((C0 + 1) * (C0 + 1)) * 30, E, by positivity, ?_⟩
  intro n hn P hP1 hPb
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  -- D0 + 1 ≤ 2 n^{e1}
  have hS0 : S0F BF n ≤ (n : ℝ) ^ (e1 : ℕ) := by
    unfold S0F MF
    have h1 : (⌊(n : ℝ) ^ BF⌋₊ : ℝ) ≤ (n : ℝ) ^ BF := Nat.floor_le (by positivity)
    have h2 : ((⌊(n : ℝ) ^ BF⌋₊ : ℝ)) ^ ((1 : ℝ) / 8) ≤ ((n : ℝ) ^ BF) ^ ((1 : ℝ) / 8) :=
      Real.rpow_le_rpow (by positivity) h1 (by norm_num)
    refine h2.trans ?_
    rw [← Real.rpow_mul hn0.le]
    have : BF * (1 / 8) ≤ (e1 : ℝ) := by
      have h3 : BF / 8 ≤ (⌈BF / 8⌉₊ : ℝ) := Nat.le_ceil _
      have h4 : (⌈BF / 8⌉₊ : ℝ) ≤ e1 := by exact_mod_cast le_max_right _ _
      linarith
    calc (n : ℝ) ^ (BF * (1 / 8)) ≤ (n : ℝ) ^ (e1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 this
      _ = (n : ℝ) ^ e1 := Real.rpow_natCast _ _
  have hne1 : (1 : ℝ) ≤ (n : ℝ) ^ e1 := one_le_pow₀ hn1
  have hne1' : (n : ℝ) ≤ (n : ℝ) ^ e1 := by
    calc (n : ℝ) = (n : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (n : ℝ) ^ e1 := pow_le_pow_right₀ hn1 (le_max_left _ _)
  have hD0 : (((max (max ⌊S0F BF n⌋₊ (collar b ε n)) 1 : ℕ) : ℝ) + 1) ≤ 2 * (n : ℝ) ^ e1 := by
    have hfl : (⌊S0F BF n⌋₊ : ℝ) ≤ (n : ℝ) ^ e1 :=
      (Nat.floor_le (by unfold S0F MF; positivity)).trans hS0
    have hl : (collar b ε n : ℝ) ≤ (n : ℝ) ^ e1 :=
      (by exact_mod_cast collar_le_n b ε hε hε1 n : (collar b ε n : ℝ) ≤ n).trans hne1'
    have : ((max (max ⌊S0F BF n⌋₊ (collar b ε n)) 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ e1 := by
      push_cast
      exact max_le (max_le hfl hl) hne1
    linarith
  -- the logarithms
  have hlog2 : (Nat.log 2 P : ℝ) ≤ b * n := by
    have h1 : Nat.log 2 P < b * n := by
      refine Nat.log_lt_of_lt_pow (by omega) ?_
      calc P ≤ b ^ n := hPb
        _ < (2 ^ b) ^ n := by
            apply Nat.pow_lt_pow_left (Nat.lt_two_pow_self) (by omega)
        _ = 2 ^ (b * n) := by rw [← pow_mul]
    exact_mod_cast h1.le
  have hLg : Lg (2 * P) ≤ (3 + b) * n := by
    unfold Lg
    have hP : (0 : ℝ) < P := by exact_mod_cast hP1
    have h1 : Real.log (2 * P) ≤ Real.log 2 + n * Real.log b := by
      rw [Real.log_mul (by norm_num) hP.ne']
      have : Real.log P ≤ Real.log ((b : ℝ) ^ n) :=
        Real.log_le_log hP (by exact_mod_cast hPb)
      rw [Real.log_pow] at this; linarith
    have hlb : Real.log b ≤ b := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < b by positivity); linarith
    have hl2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
    have h5 : (n : ℝ) * Real.log b ≤ n * b := mul_le_mul_of_nonneg_left hlb hn0.le
    have h4 : (2 : ℝ) ≤ 3 * n := by linarith
    have h6 : (3 + (b : ℝ)) * n = 3 * n + n * b := by ring
    rw [h6]; push_cast; linarith
  have hLg0 : 0 ≤ Lg (2 * P) := Lg_nonneg _
  have hlogn : ((Nat.log 2 P : ℕ) : ℝ) + 1 ≤ (b + 1) * n := by
    have : (1 : ℝ) ≤ n := hn1
    nlinarith
  -- assemble
  have hD0' : (((max (max ⌊S0F BF n⌋₊ (collar b ε n)) 1 : ℕ) : ℝ) + 1) ^ (C0 + 1) ≤
      2 ^ (C0 + 1) * (n : ℝ) ^ (e1 * (C0 + 1)) := by
    calc _ ≤ (2 * (n : ℝ) ^ e1) ^ (C0 + 1) := pow_le_pow_left₀ (by positivity) hD0 _
      _ = _ := by rw [mul_pow, ← pow_mul]
  have hL' : Lg (2 * P) ^ ((C0 + 1) * (C0 + 1)) ≤ (3 + b) ^ ((C0 + 1) * (C0 + 1)) *
      (n : ℝ) ^ ((C0 + 1) * (C0 + 1)) := by
    calc _ ≤ (((3 + b : ℝ)) * n) ^ ((C0 + 1) * (C0 + 1)) := pow_le_pow_left₀ hLg0 hLg _
      _ = _ := by rw [mul_pow]
  calc 2 * (((max (max ⌊S0F BF n⌋₊ (collar b ε n)) 1 : ℕ) : ℝ) + 1) ^ (C0 + 1) *
        (((Nat.log 2 P : ℕ) : ℝ) + 1) * (15 * Lg (2 * P) ^ ((C0 + 1) * (C0 + 1)))
      ≤ 2 * (2 ^ (C0 + 1) * (n : ℝ) ^ (e1 * (C0 + 1))) * ((b + 1) * n) *
          (15 * ((3 + b) ^ ((C0 + 1) * (C0 + 1)) * (n : ℝ) ^ ((C0 + 1) * (C0 + 1)))) := by
        gcongr
    _ = (2 ^ (C0 + 1) * (b + 1) * (3 + b) ^ ((C0 + 1) * (C0 + 1)) * 30) * (n : ℝ) ^ E := by
        rw [hE]; ring


/-! ## Small `n`: the trivial bound -/

theorem sb_small (b C0 n0 : ℕ) (hb : 2 ≤ b) (W : ℕ) (G : ℕ → ℂ) (hG : ∀ m, ‖G m‖ ≤ 1)
    (n : ℕ) (hn : 1 ≤ n) (hsmall : n < n0) (I : Finset ℕ) (hI : ∀ m ∈ I, m < b ^ n)
    (U0 Q0 : ℕ) (hU : 1 ≤ U0) (hQ : 1 ≤ Q0) (hUN : U0 ≤ b ^ n) (hQN : Q0 ≤ b ^ n)
    (β : ℕ → ℂ) (hβ : ∀ u, ‖β u‖ ≤ (tauK C0 u : ℝ)) :
    typeISum W G I U0 Q0 β ≤
      (2 * ((b ^ n0 : ℕ) : ℝ) * Lg (b ^ n0) ^ (C0 + 1) + 2 * Lg (b ^ n0) ^ C0) * ((U0 : ℝ) * Q0) := by
  set LB := Lg (b ^ n0) with hLB
  have hLB1 : 1 ≤ LB := one_le_Lg _
  have hU1 : (1 : ℝ) ≤ U0 := by exact_mod_cast hU
  have hQ1 : (1 : ℝ) ≤ Q0 := by exact_mod_cast hQ
  have htriv := typeISum_le_gen (X := b ^ n) W G I hI zero_le_one (fun m _ => hG m) U0 Q0 β
  have hbn : ((b ^ n : ℕ) : ℝ) ≤ ((b ^ n0 : ℕ) : ℝ) := by
    exact_mod_cast Nat.pow_le_pow_right (by omega) hsmall.le
  have hLgn : Lg (b ^ n) ≤ LB := Lg_mono (Nat.pow_le_pow_right (by omega) hsmall.le)
  have hLQ : Lg Q0 ≤ LB := (Lg_mono hQN).trans hLgn
  have hLU : Lg U0 ≤ LB := (Lg_mono hUN).trans hLgn
  have hdiv : ∑ u ∈ Finset.Icc 1 U0, ‖β u‖ / u ≤ LB ^ C0 := by
    calc ∑ u ∈ Finset.Icc 1 U0, ‖β u‖ / u ≤ ∑ u ∈ Finset.Icc 1 U0, (tauK C0 u : ℝ) / u :=
          Finset.sum_le_sum fun u _ => div_le_div_of_nonneg_right (hβ u) (Nat.cast_nonneg _)
      _ ≤ Lg U0 ^ C0 := sum_tauK_div_le U0 C0
      _ ≤ LB ^ C0 := pow_le_pow_left₀ (zero_le_one.trans (one_le_Lg _)) hLU C0
  have hsum1 : ∑ u ∈ Finset.Icc 1 U0, ‖β u‖ ≤ U0 * LB ^ C0 := by
    calc ∑ u ∈ Finset.Icc 1 U0, ‖β u‖ ≤ ∑ u ∈ Finset.Icc 1 U0, (tauK C0 u : ℝ) :=
          Finset.sum_le_sum fun u _ => hβ u
      _ ≤ U0 * Lg U0 ^ C0 := sum_tauK_le U0 C0
      _ ≤ U0 * LB ^ C0 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans (one_le_Lg _)) hLU C0) (Nat.cast_nonneg _)
  have hUQ1 : (1 : ℝ) ≤ (U0 : ℝ) * Q0 := one_le_mul_of_one_le_of_one_le hU1 hQ1
  refine htriv.trans ?_
  have hS0 : 0 ≤ ∑ u ∈ Finset.Icc 1 U0, ‖β u‖ / u :=
    Finset.sum_nonneg fun u _ => by positivity
  have t1 : 2 * 1 * ((b ^ n : ℕ) : ℝ) * Lg Q0 * (∑ u ∈ Finset.Icc 1 U0, ‖β u‖ / u) ≤
      2 * ((b ^ n0 : ℕ) : ℝ) * LB ^ (C0 + 1) * ((U0 : ℝ) * Q0) := by
    have := mul_le_mul (mul_le_mul hbn hLQ (by linarith [one_le_Lg Q0]) (by positivity)) hdiv
      hS0 (by positivity)
    rw [pow_succ]
    have hx0 : 0 ≤ ((b ^ n0 : ℕ) : ℝ) * LB * LB ^ C0 := by positivity
    nlinarith
  have t2 : 2 * 1 * (Q0 : ℝ) * ∑ u ∈ Finset.Icc 1 U0, ‖β u‖ ≤ 2 * LB ^ C0 * ((U0 : ℝ) * Q0) := by
    have := mul_le_mul_of_nonneg_left hsum1 (by positivity : (0 : ℝ) ≤ 2 * Q0)
    nlinarith
  nlinarith


/-! ## `Node_PCSubcaseB` -/

theorem V0_eq (n : ℕ) : V0 n = Real.exp (Real.sqrt n) := rfl

set_option maxHeartbeats 3200000 in
/-- **Node_PCSubcaseB is proved** (Paper 1 Step 3, Subcase B). -/
theorem node_pcSubcaseB (b r C0 : ℕ) : Node_PCSubcaseB b r C0 := by
  intro hb hr hC0 ε Kc hε hε1 R0 Cθ hCθ BF hBF
  obtain ⟨K1, hK1, hK1b⟩ := massF_Lg_le_c b C0 hb hCθ hBF (c := 1 / 8) (by norm_num) (by norm_num)
  obtain ⟨Kg, E, hKg, hKgb⟩ := sb_poly b C0 hb hε hε1 hBF
  obtain ⟨Kp, hKp, hKpb⟩ := poly_mul_exp_sqrt_le (E : ℝ) 0
  obtain ⟨Cq, hCq, hCqb⟩ := poly_mul_bpow_exp_sqrt_le b hb 0 1 ε hε
  set n1 : ℕ := max 16 ⌈(b : ℝ) ^ 2 * Cq⌉₊ with hn1
  set LB := Lg (b ^ n1) with hLB
  set Cs : ℝ := 2 * ((b ^ n1 : ℕ) : ℝ) * LB ^ (C0 + 1) + 2 * LB ^ C0 with hCs
  have hLB1 : 1 ≤ LB := one_le_Lg _
  have hCs0 : 0 ≤ Cs := by positivity
  set Zs : ℝ := K1 * Real.exp (Real.sqrt n1 / 8) * Cs * ((b ^ n1 : ℕ) : ℝ) with hZs
  refine ⟨K1 * Kg * Kp + Zs * Real.exp (Real.sqrt n1 / 16), by positivity, ?_⟩
  intro n hn L R U0 Q0 α f hctx θ hθ a1 v1 hv1 hcop happ hV hX
  have hctx0 := hctx
  obtain ⟨hL, hLR, hR, hUQ, hα, hWF, hr0R, hint⟩ := hctx0
  set l := collar b ε n with hl
  set W := radNat (b * r)
  set αL := alphaLow b (S0F BF n) α with hαL
  set N : ℝ := ((b ^ n : ℕ) : ℝ) with hN
  set Mz : ℝ := ((b ^ (n - 2 * l) : ℕ) : ℝ) with hMz
  have hM0 : 0 < massF Cθ BF n := massF_pos hCθ hBF n hn
  have hMz1 : 1 ≤ Mz := by
    simp only [hMz]; exact_mod_cast Nat.one_le_pow _ _ (by omega)
  have hsq0 : 0 ≤ Real.sqrt n := Real.sqrt_nonneg _
  -- `massF ≤ K1 e^{√n/8}`
  have hmass : massF Cθ BF n ≤ K1 * Real.exp (Real.sqrt n / 8) := by
    have h1 := hK1b n hn
    have h2 : massF Cθ BF n ≤ massF Cθ BF n * Lg (b ^ n) ^ C0 :=
      le_mul_of_one_le_right hM0.le (one_le_pow₀ (one_le_Lg _))
    have e : (1 / 8 : ℝ) * Real.sqrt n = Real.sqrt n / 8 := by ring
    rw [e] at h1; linarith
  have hCpos : 0 < K1 * Kg * Kp + Zs * Real.exp (Real.sqrt n1 / 16) := by positivity
  have hRHS0 : 0 ≤ (K1 * Kg * Kp + Zs * Real.exp (Real.sqrt n1 / 16)) * Mz * Real.exp (-Real.sqrt n / 16) := by
    positivity
  by_cases h0 : U0 = 0 ∨ Q0 = 0
  · rw [typeISum_eq_zero_of _ _ _ U0 Q0 _ h0, mul_zero]; exact hRHS0
  push Not at h0
  have hU1 : (1 : ℝ) ≤ U0 := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0.1
  have hQ1 : (1 : ℝ) ≤ Q0 := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0.2
  have hN1 : (1 : ℝ) ≤ N := by simp only [hN]; exact_mod_cast Nat.one_le_pow _ _ (by omega)
  have hNle : N ^ (1 - ε) ≤ N := by
    calc N ^ (1 - ε) ≤ N ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
      _ = N := Real.rpow_one _
  have hUN : U0 ≤ b ^ n := by
    have : (U0 : ℝ) ≤ N := by nlinarith
    exact_mod_cast (show (U0 : ℝ) ≤ ((b ^ n : ℕ) : ℝ) from this)
  have hQN : Q0 ≤ b ^ n := by
    have : (Q0 : ℝ) ≤ N := by nlinarith
    exact_mod_cast (show (Q0 : ℝ) ≤ ((b ^ n : ℕ) : ℝ) from this)
  have hUQN : U0 * Q0 ≤ b ^ n := by
    have : ((U0 * Q0 : ℕ) : ℝ) ≤ ((b ^ n : ℕ) : ℝ) := by
      show ((U0 * Q0 : ℕ) : ℝ) ≤ N
      push_cast; linarith [hUQ]
    exact_mod_cast this
  by_cases hsmall : n < n1
  · -- small `n`
    have hI : ∀ m ∈ Finset.Ico L R, m < b ^ n := fun m hm => by
      rw [Finset.mem_Ico] at hm; omega
    have hbeta : ∀ u, ‖αL u‖ ≤ (tauK C0 u : ℝ) := fun u => norm_alphaLow_le hα u
    have hT := sb_small b C0 n1 hb W (expCell b n l f θ) (fun m => sa_norm_expCell_le b n l f θ m)
      n hn hsmall (Finset.Ico L R) hI U0 Q0 (by omega) (by omega) hUN hQN αL hbeta
    have hUQb : (U0 : ℝ) * Q0 ≤ ((b ^ n1 : ℕ) : ℝ) := by
      refine hUQ.trans (hNle.trans ?_)
      simp only [hN]; exact_mod_cast Nat.pow_le_pow_right (by omega) hsmall.le
    have hexp : Real.exp (Real.sqrt n / 8) ≤ Real.exp (Real.sqrt n1 / 8) := by
      apply Real.exp_le_exp.2
      have : Real.sqrt n ≤ Real.sqrt n1 := Real.sqrt_le_sqrt (by exact_mod_cast hsmall.le)
      linarith
    have hexp2 : Real.exp (-Real.sqrt n1 / 16) ≤ Real.exp (-Real.sqrt n / 16) := by
      apply Real.exp_le_exp.2
      have : Real.sqrt n ≤ Real.sqrt n1 := Real.sqrt_le_sqrt (by exact_mod_cast hsmall.le)
      linarith
    have hCsUQ : Cs * ((U0 : ℝ) * Q0) ≤ Cs * ((b ^ n1 : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left hUQb hCs0
    have hZ : massF Cθ BF n * typeISum W (expCell b n l f θ) (Finset.Ico L R) U0 Q0 αL ≤ Zs := by
      calc massF Cθ BF n * typeISum W (expCell b n l f θ) (Finset.Ico L R) U0 Q0 αL
          ≤ (K1 * Real.exp (Real.sqrt n / 8)) * (Cs * ((U0 : ℝ) * Q0)) :=
            mul_le_mul hmass hT (typeISum_nonneg _ _ _ _ _ _) (by positivity)
        _ ≤ (K1 * Real.exp (Real.sqrt n1 / 8)) * (Cs * ((b ^ n1 : ℕ) : ℝ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hexp hK1.le) hCsUQ (by positivity) (by positivity)
        _ = Zs := by rw [hZs]; ring
    have hexpn1 : Real.exp (Real.sqrt n1 / 16) * Real.exp (-Real.sqrt n1 / 16) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    calc massF Cθ BF n * typeISum W (expCell b n l f θ) (Finset.Ico L R) U0 Q0 αL ≤ Zs := hZ
      _ = Zs * (Real.exp (Real.sqrt n1 / 16) * Real.exp (-Real.sqrt n1 / 16)) := by rw [hexpn1, mul_one]
      _ ≤ (Zs * Real.exp (Real.sqrt n1 / 16)) * Mz * Real.exp (-Real.sqrt n / 16) := by
          have h1 : Zs * Real.exp (Real.sqrt n1 / 16) * Real.exp (-Real.sqrt n1 / 16) ≤
              Zs * Real.exp (Real.sqrt n1 / 16) * Real.exp (-Real.sqrt n / 16) :=
            mul_le_mul_of_nonneg_left hexp2 (by positivity)
          have h2 : Zs * Real.exp (Real.sqrt n1 / 16) * Real.exp (-Real.sqrt n / 16) ≤
              Zs * Real.exp (Real.sqrt n1 / 16) * Mz * Real.exp (-Real.sqrt n / 16) := by
            have := mul_le_mul_of_nonneg_left hMz1 (by positivity : (0 : ℝ) ≤ Zs * Real.exp (Real.sqrt n1 / 16))
            nlinarith [Real.exp_pos (-Real.sqrt n / 16)]
          nlinarith
      _ ≤ _ := by
          have : 0 ≤ K1 * Kg * Kp * Mz * Real.exp (-Real.sqrt n / 16) := by positivity
          nlinarith
  push Not at hsmall
  -- large `n`
  have hn16 : 16 ≤ n := le_trans (le_max_left _ _) hsmall
  set V := V0 n with hVdef
  have hVe : V = Real.exp (Real.sqrt n) := rfl
  have hsqrt4 : 4 ≤ Real.sqrt n := by
    rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)]; exact_mod_cast (by omega : 4 ^ 2 ≤ n)
  set t : ℝ := Real.exp (Real.sqrt n / 4) with ht
  have ht4 : t ^ 4 = V := by
    rw [ht, ← Real.exp_nat_mul, hVe]; congr 1; push_cast; ring
  have ht8 : t ^ 8 = V ^ 2 := by
    rw [show t ^ 8 = (t ^ 4) ^ 2 by ring, ht4]
  have ht2 : 2 ≤ t := by
    have h1 : (1 : ℝ) ≤ Real.sqrt n / 4 := by linarith
    have h2 := Real.add_one_le_exp (Real.sqrt n / 4)
    linarith
  have hV2 : 2 ≤ V := by
    have := Real.add_one_le_exp (Real.sqrt n); rw [hVe]; linarith
  -- `v_1`
  have hv1R : V < (v1 : ℝ) := hV
  have hv12 : 2 ≤ v1 := by
    have : (1 : ℝ) < v1 := by linarith
    exact_mod_cast (by exact_mod_cast this : 1 < v1)
  set y : ℝ := Mz / V ^ 2 with hy
  have hX' : v1 ≤ max 1 ⌊y⌋₊ := hX
  have hv1fl : v1 ≤ ⌊y⌋₊ := by
    rcases le_max_iff.1 hX' with h | h
    · omega
    · exact h
  have hv1y : (v1 : ℝ) ≤ y := by
    have : (v1 : ℝ) ≤ (⌊y⌋₊ : ℝ) := by exact_mod_cast hv1fl
    exact this.trans (Nat.floor_le (by positivity))
  have hvY : (v1 : ℝ) * t ^ 8 ≤ Mz := by
    rw [ht8]
    have := mul_le_mul_of_nonneg_right hv1y (by positivity : (0 : ℝ) ≤ V ^ 2)
    rwa [hy, div_mul_cancel₀ _ (by positivity)] at this
  have hMz1' : 1 < Mz := by
    have : (1 : ℝ) < (v1 : ℝ) * V ^ 2 := by nlinarith
    nlinarith [hvY, ht8]
  have h2l : 2 * l ≤ n := by
    by_contra hcon
    push Not at hcon
    have : n - 2 * l = 0 := by omega
    simp only [hMz, this, pow_zero, Nat.cast_one] at hMz1'
    exact lt_irrefl _ hMz1'
  -- `Mz = b^{n-l} / b^l`
  have hbl : (0 : ℝ) < ((b ^ l : ℕ) : ℝ) := by exact_mod_cast pow_pos (by omega : 0 < b) l
  have hYeq : Mz = ((b ^ (n - l) : ℕ) : ℝ) / ((b ^ l : ℕ) : ℝ) := by
    rw [eq_div_iff hbl.ne']
    simp only [hMz]; rw [← Nat.cast_mul, ← pow_add]; congr 2; omega
  have hBM : ((b ^ l : ℕ) : ℝ) * ((b ^ l : ℕ) : ℝ) * Mz = N := by
    simp only [hMz, hN]; rw [← Nat.cast_mul, ← Nat.cast_mul, ← pow_add, ← pow_add]; congr 2; omega
  -- `U Q V ≤ Mz`
  set B2 : ℝ := ((b ^ l : ℕ) : ℝ) * ((b ^ l : ℕ) : ℝ) with hB2
  have hB20 : 0 < B2 := by positivity
  have hBU : B2 * ((U0 : ℝ) * Q0) ≤ (b : ℝ) ^ 2 * N * (b : ℝ) ^ (-(ε / 2 * n)) := by
    have h := cells_level hb hε n l le_rfl
    rw [Real.rpow_two] at h
    calc B2 * ((U0 : ℝ) * Q0) ≤ B2 * N ^ (1 - ε) := mul_le_mul_of_nonneg_left hUQ hB20.le
      _ ≤ _ := h
  have hq := hCqb n hn
  have hbe : (b : ℝ) ^ 2 * ((b : ℝ) ^ (-(ε / 2 * n)) * V) ≤ 1 := by
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have h1 : (b : ℝ) ^ (-(ε / 2 * n)) * V ≤ (b : ℝ) ^ (-(ε / 2 * n)) * Real.exp (3 * Real.sqrt n) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [hVe]; exact Real.exp_le_exp.2 (by linarith)
    have h2 : (b : ℝ) ^ (-(ε / 2 * n)) * Real.exp (3 * Real.sqrt n) ≤ Cq / n := by
      have := hq
      rw [Real.rpow_zero, one_mul, Real.rpow_neg_one] at this
      simpa [div_eq_mul_inv] using this
    have h3 : (b : ℝ) ^ 2 * Cq ≤ n := by
      have : (b : ℝ) ^ 2 * Cq ≤ (⌈(b : ℝ) ^ 2 * Cq⌉₊ : ℝ) := Nat.le_ceil _
      have h4 : (⌈(b : ℝ) ^ 2 * Cq⌉₊ : ℝ) ≤ n := by
        exact_mod_cast (le_max_right _ _).trans hsmall
      linarith
    have hb2 : (0 : ℝ) < (b : ℝ) ^ 2 := by positivity
    calc (b : ℝ) ^ 2 * ((b : ℝ) ^ (-(ε / 2 * n)) * V) ≤ (b : ℝ) ^ 2 * (Cq / n) :=
          mul_le_mul_of_nonneg_left (h1.trans h2) hb2.le
      _ ≤ 1 := by
          rw [← mul_div_assoc, div_le_one hn0]; exact h3
  have hPY : ((U0 * Q0 : ℕ) : ℝ) * t ^ 4 ≤ Mz := by
    rw [ht4]
    have h1 : B2 * (((U0 * Q0 : ℕ) : ℝ) * V) ≤ B2 * Mz := by
      calc B2 * (((U0 * Q0 : ℕ) : ℝ) * V) = (B2 * ((U0 : ℝ) * Q0)) * V := by push_cast; ring
        _ ≤ ((b : ℝ) ^ 2 * N * (b : ℝ) ^ (-(ε / 2 * n))) * V :=
            mul_le_mul_of_nonneg_right hBU (by positivity)
        _ = N * ((b : ℝ) ^ 2 * ((b : ℝ) ^ (-(ε / 2 * n)) * V)) := by ring
        _ ≤ N * 1 := mul_le_mul_of_nonneg_left hbe (by positivity)
        _ = B2 * Mz := by rw [mul_one, hB2, hBM]
    exact le_of_mul_le_mul_left h1 hB20
  have hP1 : 1 ≤ U0 * Q0 := Nat.mul_pos (by omega) (by omega)
  have hlarge := sb_large (BF := BF) hb hr hctx hP1 θ a1 v1 t Mz ht2 (by rw [ht4]; exact hv1R.le)
    (by exact_mod_cast hX) hcop happ hvY hPY hYeq
  have hpoly := hKgb n hn (U0 * Q0) hP1 hUQN
  have hKp' : (n : ℝ) ^ E * Real.exp (-Real.sqrt n / 16) ≤ Kp := by
    have := hKpb n hn
    rw [neg_zero, Real.rpow_zero, mul_one, Real.rpow_natCast] at this
    exact this
  set A1 : ℝ := (((max (max ⌊S0F BF n⌋₊ l) 1 : ℕ) : ℝ) + 1) ^ (C0 + 1) with hA1
  set A2 : ℝ := (((Nat.log 2 (U0 * Q0) : ℕ) : ℝ) + 1) with hA2
  set A3 : ℝ := Lg (2 * (U0 * Q0)) ^ ((C0 + 1) * (C0 + 1)) with hA3
  have hMt : Mz / t = Mz * Real.exp (-(Real.sqrt n / 4)) := by
    rw [Real.exp_neg, div_eq_mul_inv]
  have hT : typeISum W (expCell b n l f θ) (Finset.Ico L R) U0 Q0 αL ≤
      (Kg * (n : ℝ) ^ E) * (Mz * Real.exp (-(Real.sqrt n / 4))) := by
    refine hlarge.trans ?_
    have e : 2 * A1 * A2 * (15 * A3 * Mz / t) = (2 * A1 * A2 * (15 * A3)) * (Mz / t) := by ring
    rw [e, hMt]
    exact mul_le_mul_of_nonneg_right hpoly (by positivity)
  have hexp : Real.exp (Real.sqrt n / 8) * Real.exp (-(Real.sqrt n / 4)) =
      Real.exp (-Real.sqrt n / 16) * Real.exp (-Real.sqrt n / 16) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  calc massF Cθ BF n * typeISum W (expCell b n l f θ) (Finset.Ico L R) U0 Q0 αL
      ≤ (K1 * Real.exp (Real.sqrt n / 8)) * ((Kg * (n : ℝ) ^ E) * (Mz * Real.exp (-(Real.sqrt n / 4)))) :=
        mul_le_mul hmass hT (typeISum_nonneg _ _ _ _ _ _) (by positivity)
    _ = (K1 * Kg * Mz * (n : ℝ) ^ E) * (Real.exp (Real.sqrt n / 8) * Real.exp (-(Real.sqrt n / 4))) := by
        ring
    _ = (K1 * Kg * Mz) * (((n : ℝ) ^ E * Real.exp (-Real.sqrt n / 16)) * Real.exp (-Real.sqrt n / 16)) := by
        rw [hexp]; ring
    _ ≤ (K1 * Kg * Mz) * (Kp * Real.exp (-Real.sqrt n / 16)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hKp' (Real.exp_pos _).le) (by positivity)
    _ = (K1 * Kg * Kp) * Mz * Real.exp (-Real.sqrt n / 16) := by ring
    _ ≤ _ := by
        have : 0 ≤ Zs * Real.exp (Real.sqrt n1 / 16) * Mz * Real.exp (-Real.sqrt n / 16) := by positivity
        nlinarith


/-- **Reduction of `Node_TerminalR0` to Step 2 alone**: Subcases A and B are proved, so only the
Fejér truncation `Node_PCFejer` remains. -/
theorem node_terminalR0_of_fejer (b r C0 : ℕ) (hF : Node_PCFejer b r C0) : Node_TerminalR0 b r C0 :=
  node_terminalR0_of_fejer_subcaseB b r C0 hF (node_pcSubcaseB b r C0)

end D1220.B3
