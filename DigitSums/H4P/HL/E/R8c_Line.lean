import Mathlib

/-!
# Seat r8c: one-dimensional counting lemmas for the sieve reduction (R8.4)

Paper: `h4v73.tex` l.317 (wraparound freezing, cell count). The paper's cell count ("the zero
set of a polynomial of degree `≤ d` in `m + 1` real variables meets `O_{d,m}(T^m)` of the
`T^{m+1}` cells", stated without citation) is replaced here by an elementary line-by-line
argument: along any coordinate line, an indicator `1[α ≤ F(s)]` with `F` a polynomial of degree
`≤ d` changes value at most `d` times (`tv_poly_ge`), and a periodic function with vanishing
window sums has bounded partial sums (`window_partial`), so Abel summation (`line_bound`)
bounds its sum against such an indicator.

STATUS: PROVED (compiled by seat r8c); no Input.
-/

open Finset

namespace H4P.HL.E.R8c

/-! ## Abel summation -/

theorem abel_sum (f g : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ range n, f k * g k =
      f n * (∑ i ∈ range n, g i) -
        ∑ k ∈ range n, (f (k + 1) - f k) * ∑ i ∈ range (k + 1), g i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, sum_range_succ (fun k => (f (k + 1) - f k) * _),
      sum_range_succ g n]
    ring

theorem abel_bound (f g : ℕ → ℝ) (n : ℕ) {B : ℝ}
    (hB : ∀ k ≤ n, |∑ i ∈ range k, g i| ≤ B) :
    |∑ k ∈ range n, f k * g k| ≤ B * (|f n| + ∑ k ∈ range n, |f (k + 1) - f k|) := by
  rw [abel_sum]
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 (Nat.zero_le _))
  calc |f n * ∑ i ∈ range n, g i - ∑ k ∈ range n, (f (k + 1) - f k) * ∑ i ∈ range (k + 1), g i|
      ≤ |f n * ∑ i ∈ range n, g i| +
          |∑ k ∈ range n, (f (k + 1) - f k) * ∑ i ∈ range (k + 1), g i| := abs_sub _ _
    _ ≤ |f n| * B + ∑ k ∈ range n, |f (k + 1) - f k| * B := by
        gcongr
        · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hB n le_rfl) (abs_nonneg _)
        · refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hk => ?_)
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hB (k + 1) (mem_range.mp hk)) (abs_nonneg _)
    _ = B * (|f n| + ∑ k ∈ range n, |f (k + 1) - f k|) := by rw [← sum_mul]; ring

/-! ## Partial sums of a function with vanishing window sums -/

theorem window_partial {D : ℕ} (hD : 0 < D) (g : ℤ → ℝ) {G : ℝ} (hG : ∀ s, |g s| ≤ G)
    (hw : ∀ s, ∑ t ∈ range D, g (s + t) = 0) (n : ℕ) :
    ∀ a : ℤ, |∑ k ∈ range n, g (a + k)| ≤ D * G := by
  have hG0 : 0 ≤ G := (abs_nonneg _).trans (hG 0)
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a
    by_cases hn : n < D
    · calc |∑ k ∈ range n, g (a + k)| ≤ ∑ k ∈ range n, |g (a + k)| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k ∈ range n, G := sum_le_sum fun k _ => hG _
        _ = n * G := by rw [sum_const, card_range, nsmul_eq_mul]
        _ ≤ D * G := by gcongr
    · push Not at hn
      obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le hn
      rw [sum_range_add, hw a, zero_add]
      have := ih n' (by omega) (a + D)
      convert this using 3 with k
      push_cast; ring_nf

/-- **Line bound.** A function with vanishing window sums of length `D`, summed against a
weight `f` with `|f| ≤ 1`, is at most `D·G·(1 + TV(f))`. -/
theorem line_bound {D : ℕ} (hD : 0 < D) (g : ℤ → ℝ) {G : ℝ} (hG : ∀ s, |g s| ≤ G)
    (hw : ∀ s, ∑ t ∈ range D, g (s + t) = 0) (f : ℕ → ℝ) (a : ℤ) (n : ℕ)
    (hf : |f n| ≤ 1) :
    |∑ k ∈ range n, f k * g (a + k)| ≤
      D * G * (1 + ∑ k ∈ range n, |f (k + 1) - f k|) := by
  have hG0 : 0 ≤ G := (abs_nonneg _).trans (hG 0)
  refine (abel_bound f (fun k => g (a + k)) n
    (fun k _ => window_partial hD g hG hw k a)).trans ?_
  gcongr

/-! ## Total variation of products of `[0,1]`-valued sequences -/

/-- Total variation of `f` on `0, …, n`. -/
noncomputable def tv (f : ℕ → ℝ) (n : ℕ) : ℝ := ∑ k ∈ range n, |f (k + 1) - f k|

theorem tv_nonneg (f : ℕ → ℝ) (n : ℕ) : 0 ≤ tv f n :=
  sum_nonneg fun _ _ => abs_nonneg _

theorem tv_mul {f h : ℕ → ℝ} (hf : ∀ k, 0 ≤ f k ∧ f k ≤ 1) (hh : ∀ k, 0 ≤ h k ∧ h k ≤ 1)
    (n : ℕ) : tv (fun k => f k * h k) n ≤ tv f n + tv h n := by
  unfold tv
  rw [← sum_add_distrib]
  refine sum_le_sum fun k _ => ?_
  have e : f (k + 1) * h (k + 1) - f k * h k =
      f (k + 1) * (h (k + 1) - h k) + h k * (f (k + 1) - f k) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (hf (k + 1)).1, abs_of_nonneg (hh k).1]
  have h1 : f (k + 1) * |h (k + 1) - h k| ≤ |h (k + 1) - h k| :=
    mul_le_of_le_one_left (abs_nonneg _) (hf (k + 1)).2
  have h2 : h k * |f (k + 1) - f k| ≤ |f (k + 1) - f k| :=
    mul_le_of_le_one_left (abs_nonneg _) (hh k).2
  linarith

theorem tv_prod {ι : Type*} (s : Finset ι) (F : ι → ℕ → ℝ)
    (hF : ∀ i ∈ s, ∀ k, 0 ≤ F i k ∧ F i k ≤ 1) (n : ℕ) :
    tv (fun k => ∏ i ∈ s, F i k) n ≤ ∑ i ∈ s, tv (F i) n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tv]
  | insert j s hj ih =>
    simp only [prod_insert hj, sum_insert hj]
    have hs : ∀ i ∈ s, ∀ k, 0 ≤ F i k ∧ F i k ≤ 1 := fun i hi => hF i (mem_insert_of_mem hi)
    have hP : ∀ k, 0 ≤ ∏ i ∈ s, F i k ∧ ∏ i ∈ s, F i k ≤ 1 := fun k =>
      ⟨prod_nonneg fun i hi => (hs i hi k).1, prod_le_one₀ (fun i hi => (hs i hi k).1)
        fun i hi => (hs i hi k).2⟩
    calc tv (fun k => F j k * ∏ i ∈ s, F i k) n ≤ tv (F j) n + tv (fun k => ∏ i ∈ s, F i k) n :=
          tv_mul (hF j (mem_insert_self _ _)) hP n
      _ ≤ tv (F j) n + ∑ i ∈ s, tv (F i) n := by gcongr; exact ih hs

/-! ## Polynomial level crossings -/

/-- An indicator `1[α ≤ F(a+k)]`, with `F` integer valued and equal to a real polynomial of
degree `≤ d` at the integers, has total variation `≤ d` on any range. -/
theorem tv_poly_ge (Q : Polynomial ℝ) {d : ℕ} (hQ : Q.natDegree ≤ d) (F : ℤ → ℤ)
    (hF : ∀ s : ℤ, (F s : ℝ) = Q.eval (s : ℝ)) (α a : ℤ) (n : ℕ) :
    tv (fun k => if α ≤ F (a + k) then (1 : ℝ) else 0) n ≤ d := by
  classical
  set Q' : Polynomial ℝ := Q - Polynomial.C ((α : ℝ) - 1 / 2) with hQ'
  have hQ'eval : ∀ s : ℤ, Q'.eval (s : ℝ) = (F s : ℝ) - α + 1 / 2 := fun s => by
    rw [hQ', Polynomial.eval_sub, Polynomial.eval_C, ← hF]; ring
  have hne : ∀ s : ℤ, Q'.eval (s : ℝ) ≠ 0 := fun s => by
    rw [hQ'eval]
    intro h
    have : (2 : ℝ) * ((F s : ℝ) - α) = -1 := by linarith
    have h2 : (2 * (F s - α) : ℤ) = -1 := by exact_mod_cast this
    omega
  have hQ'0 : Q' ≠ 0 := fun h => hne 0 (by rw [h, Polynomial.eval_zero])
  have hdeg : Q'.natDegree ≤ d := by rw [hQ', Polynomial.natDegree_sub_C]; exact hQ
  -- the set of changes
  set K := (range n).filter fun k => (α ≤ F (a + (k + 1 : ℕ))) ≠ (α ≤ F (a + k)) with hK
  have hterm : ∀ k ∈ range n,
      |(if α ≤ F (a + (k + 1 : ℕ)) then (1 : ℝ) else 0) - (if α ≤ F (a + k) then 1 else 0)| =
        if (α ≤ F (a + (k + 1 : ℕ))) ≠ (α ≤ F (a + k)) then 1 else 0 := by
    intro k _
    by_cases h1 : α ≤ F (a + (k + 1 : ℕ)) <;> by_cases h2 : α ≤ F (a + k) <;>
      simp only [h1, h2, ite_true, ite_false, ne_eq, not_true_eq_false] <;>
      norm_num
  have htv : tv (fun k => if α ≤ F (a + k) then (1 : ℝ) else 0) n = K.card := by
    unfold tv
    rw [sum_congr rfl hterm, sum_boole]
  rw [htv]
  -- each change gives a root in `(a+k, a+k+1)`
  have hroot : ∀ k ∈ K, ∃ r : ℝ, r ∈ Set.Ioo ((a + k : ℤ) : ℝ) ((a + k : ℤ) + 1 : ℝ) ∧
      Q'.eval r = 0 := by
    intro k hk
    have hk' := (mem_filter.mp hk).2
    have hc : ContinuousOn (fun r => Q'.eval r)
        (Set.Icc ((a + k : ℤ) : ℝ) ((a + k : ℤ) + 1 : ℝ)) :=
      Q'.continuous.continuousOn
    have hle : ((a + k : ℤ) : ℝ) ≤ ((a + k : ℤ) + 1 : ℝ) := by linarith
    have e1 : ((a + (k + 1 : ℕ) : ℤ) : ℝ) = ((a + k : ℤ) : ℝ) + 1 := by push_cast; ring
    have v0 := hQ'eval (a + k)
    have v1 := hQ'eval (a + (k + 1 : ℕ))
    rw [e1] at v1
    by_cases h1 : α ≤ F (a + (k + 1 : ℕ))
    · have h2 : ¬ α ≤ F (a + k) := fun h => hk' (eq_iff_iff.mpr ⟨fun _ => h, fun _ => h1⟩)
      push Not at h2
      have a1 : (α : ℝ) ≤ F (a + (k + 1 : ℕ)) := by exact_mod_cast h1
      have a2 : (F (a + k) : ℝ) + 1 ≤ α := by exact_mod_cast h2
      have h0 : (0 : ℝ) ∈ Set.Ioo (Q'.eval ((a + k : ℤ) : ℝ)) (Q'.eval (((a + k : ℤ) : ℝ) + 1)) := by
        rw [v0, v1]; constructor <;> linarith
      obtain ⟨r, hr, hr0⟩ := intermediate_value_Ioo hle hc h0
      exact ⟨r, hr, hr0⟩
    · have h2 : α ≤ F (a + k) := by
        by_contra h; exact hk' (eq_iff_iff.mpr ⟨fun x => absurd x h1, fun x => absurd x h⟩)
      push Not at h1
      have a1 : (F (a + (k + 1 : ℕ)) : ℝ) + 1 ≤ α := by exact_mod_cast h1
      have a2 : (α : ℝ) ≤ F (a + k) := by exact_mod_cast h2
      have h0 : (0 : ℝ) ∈ Set.Ioo (Q'.eval (((a + k : ℤ) : ℝ) + 1)) (Q'.eval ((a + k : ℤ) : ℝ)) := by
        rw [v0, v1]; constructor <;> linarith
      obtain ⟨r, hr, hr0⟩ := intermediate_value_Ioo' hle hc h0
      exact ⟨r, hr, hr0⟩
  choose! rt hrt using hroot
  have hinj : Set.InjOn rt K := by
    intro k hk k' hk' he
    have r1 := (hrt k hk).1
    have r2 := (hrt k' hk').1
    rw [he] at r1
    have i1 := r1.1; have i2 := r1.2; have i3 := r2.1; have i4 := r2.2
    push_cast at i1 i2 i3 i4
    have : (k : ℝ) < k' + 1 := by linarith
    have : (k' : ℝ) < k + 1 := by linarith
    have h1 : k < k' + 1 := by exact_mod_cast (by linarith : (k : ℝ) < k' + 1)
    have h2 : k' < k + 1 := by exact_mod_cast (by linarith : (k' : ℝ) < k + 1)
    omega
  have hmaps : Set.MapsTo rt K Q'.roots.toFinset := by
    intro k hk
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hQ'0]
    exact (hrt k hk).2
  have := card_le_card_of_injOn rt hmaps hinj
  calc (K.card : ℝ) ≤ Q'.roots.toFinset.card := by exact_mod_cast this
    _ ≤ Multiset.card Q'.roots := by exact_mod_cast Multiset.toFinset_card_le _
    _ ≤ Q'.natDegree := by exact_mod_cast Polynomial.card_roots' Q'
    _ ≤ d := by exact_mod_cast hdeg

/-- The same for `1[F(a+k) ≤ β]`. -/
theorem tv_poly_le (Q : Polynomial ℝ) {d : ℕ} (hQ : Q.natDegree ≤ d) (F : ℤ → ℤ)
    (hF : ∀ s : ℤ, (F s : ℝ) = Q.eval (s : ℝ)) (β a : ℤ) (n : ℕ) :
    tv (fun k => if F (a + k) ≤ β then (1 : ℝ) else 0) n ≤ d := by
  have := tv_poly_ge (d := d) (-Q) (by rw [Polynomial.natDegree_neg]; exact hQ) (fun s => -F s)
    (fun s => by rw [Polynomial.eval_neg, ← hF]; push_cast; ring) (-β) a n
  convert this using 3 with k
  simp only [neg_le_neg_iff]

/-! ## Restricting a multivariate polynomial to a coordinate line -/

/-- `P` restricted to the line through `mv` in direction `j`, as a real polynomial. -/
noncomputable def specPoly {m : ℕ} (P : MvPolynomial (Fin m) ℤ) (mv : Fin m → ℤ) (j : Fin m) :
    Polynomial ℝ :=
  ∑ e ∈ P.support, Polynomial.C ((P.coeff e : ℤ) : ℝ) *
    ∏ i, (if i = j then Polynomial.X else Polynomial.C ((mv i : ℤ) : ℝ)) ^ e i

theorem specPoly_eval {m : ℕ} (P : MvPolynomial (Fin m) ℤ) (mv : Fin m → ℤ) (j : Fin m)
    (s : ℤ) :
    (specPoly P mv j).eval (s : ℝ) =
      ((MvPolynomial.eval (Function.update mv j s) P : ℤ) : ℝ) := by
  unfold specPoly
  rw [MvPolynomial.eval_eq', Polynomial.eval_finsetSum]
  push_cast
  refine sum_congr rfl fun e _ => ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
  congr 1
  refine prod_congr rfl fun i _ => ?_
  rw [Polynomial.eval_pow, Function.update_apply]
  split_ifs <;> simp

theorem specPoly_natDegree {m : ℕ} (P : MvPolynomial (Fin m) ℤ) (mv : Fin m → ℤ) (j : Fin m) :
    (specPoly P mv j).natDegree ≤ P.totalDegree := by
  unfold specPoly
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun e he => ?_
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  have hsum : ∑ i, e i ≤ P.totalDegree := by
    have := MvPolynomial.le_totalDegree he
    rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this
  refine le_trans (sum_le_sum fun i _ => ?_) hsum
  refine (Polynomial.natDegree_pow_le).trans ?_
  have : (if i = j then Polynomial.X else Polynomial.C ((mv i : ℤ) : ℝ)).natDegree ≤ 1 := by
    split_ifs
    · exact Polynomial.natDegree_X_le
    · rw [Polynomial.natDegree_C]; exact zero_le_one
  calc e i * (if i = j then Polynomial.X else Polynomial.C ((mv i : ℤ) : ℝ)).natDegree
      ≤ e i * 1 := Nat.mul_le_mul_left _ this
    _ = e i := mul_one _

end H4P.HL.E.R8c
