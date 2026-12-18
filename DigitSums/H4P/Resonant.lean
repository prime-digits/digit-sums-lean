import Mathlib
import DigitSums.H4P.Rates
open Polynomial Finset Filter
open H4L.Spec (sb e IsWeight)
namespace H4P.Spec

/-!
# `H4P.Resonant`: gap M5 (the resonant law, `P ∈ ℤ[x]`, power-saving error)

For `g = gcd(m, b − 1)` the characters `j` with `(m/g) ∣ j` are resonant; they reproduce the
count of `s_b(P(n)) ≡ a (mod g)`, i.e. of `P(n) ≡ a (mod g)` (for large `n`), which is periodic.
The other characters are non-integral frequencies and get a power saving from `glbound_all`.
-/

/-- `P(n) ≥ 0` for all large `n`. -/
lemma eventually_eval_nonneg (P : ℤ[X]) (hd : 1 ≤ P.natDegree) (hlead : 0 < P.leadingCoeff) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 0 ≤ P.eval (n : ℤ) := by
  set Q : ℝ[X] := P.map (Int.castRingHom ℝ) with hQ
  have hinj : Function.Injective (Int.castRingHom ℝ) := Int.cast_injective
  have hdeg : 0 < Q.degree := by
    rw [hQ, degree_map_eq_of_injective hinj]
    have : P.natDegree ≠ 0 := by omega
    rw [degree_eq_natDegree (fun h => by simp [h] at hd)]
    exact_mod_cast Nat.pos_of_ne_zero this
  have hlc : 0 ≤ Q.leadingCoeff := by
    rw [hQ, leadingCoeff_map_of_injective hinj]
    simp only [eq_intCast]; exact_mod_cast hlead.le
  have ht := (Q.tendsto_atTop_of_leadingCoeff_nonneg hdeg hlc).comp
    tendsto_natCast_atTop_atTop
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.1 (ht.eventually (eventually_ge_atTop 0))
  refine ⟨n₀, fun n hn => ?_⟩
  have h := hn₀ n hn
  simp only [Function.comp_apply] at h
  have : Q.eval ((n : ℝ)) = ((P.eval (n : ℤ) : ℤ) : ℝ) := by
    have h2 := eval_intCast_map (Int.castRingHom ℝ) P (n : ℤ)
    simp only [eq_intCast, Int.cast_natCast] at h2
    rw [hQ, h2]
  rw [this] at h
  exact_mod_cast h

/-- the non-resonant character sums are small: a version of `H4.gl_term_small` taking the
non-integrality of `(b − 1) j / m` directly (weight `1`, integer residue `a`). -/
lemma term_small_nonint (b : ℕ) (P : ℤ[X]) (hw : H4.GLBound .one b P) (m : ℕ) (a : ℤ)
    (j : ℕ) (hj : ∀ z : ℤ, ((b : ℝ) - 1) * ((j : ℝ) / m) ≠ z) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∃ C : ℝ, ∀ N : ℕ,
      ‖∑ n ∈ range N, H4.Spec.e
          ((j : ℝ) * ((((H4.Spec.sb b (P.eval (n : ℤ)) : ℤ) - a : ℤ) : ℝ)) / m)‖
        ≤ C * ((N : ℝ) + 1) ^ (1 - c) := by
  obtain ⟨c, hc, C, N₀, h⟩ := hw ((j : ℝ) / m) hj 0
  set f : ℕ → ℂ := fun n => H4.Spec.e (((j : ℝ) / m) * (H4.Spec.sb b (P.eval (n : ℤ)) : ℝ)
      + (Polynomial.C (-((j : ℝ) * a / m))).eval (n : ℝ)) with hf_def
  have hf : ∀ n, ‖f n‖ ≤ 1 := by
    intro n; simp only [f, H4.norm_e, le_refl]
  obtain ⟨c', hc', C', hC'⟩ := H4.dyadic_to_range f hf c C hc N₀ (by
    intro N hN a₁ a' ha ha'
    calc ‖∑ n ∈ Ico a₁ a', f n‖
        = ‖∑ n ∈ Ico a₁ a', ((H4.Spec.Weight.one.f n : ℝ) : ℂ) * H4.Spec.e
            (((j : ℝ) / m) * (H4.Spec.sb b (P.eval (n : ℤ)) : ℝ)
              + (Polynomial.C (-((j : ℝ) * a / m))).eval (n : ℝ))‖ := by
          congr 1; apply sum_congr rfl; intro n _; simp [f, H4.Spec.Weight.f]
      _ ≤ C * (N : ℝ) ^ (1 - c) := h N hN a₁ a' ha ha' _ (by simp))
  have key : ∀ n : ℕ, H4.Spec.e
        ((j : ℝ) * ((((H4.Spec.sb b (P.eval (n : ℤ)) : ℤ) - a : ℤ) : ℝ)) / m) = f n := by
    intro n; simp only [f]; congr 1; simp only [Polynomial.eval_C]; push_cast; ring
  refine ⟨min c' 1, lt_min hc' one_pos, min_le_right _ _, max C' 0, fun N => ?_⟩
  rw [sum_congr rfl (fun n _ => key n)]
  refine (hC' N).trans ?_
  have hx : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) N]
  have hexp : (N + 1 : ℝ) ^ (1 - c') ≤ ((N : ℝ) + 1) ^ (1 - min c' 1) :=
    Real.rpow_le_rpow_of_exponent_le hx (by have := min_le_left c' 1; linarith)
  calc C' * ((N : ℝ) + 1) ^ (1 - c') ≤ max C' 0 * ((N : ℝ) + 1) ^ (1 - c') :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    _ ≤ max C' 0 * ((N : ℝ) + 1) ^ (1 - min c' 1) :=
        mul_le_mul_of_nonneg_left hexp (le_max_right _ _)

/-- the characters `j < m` with `(m/g) ∤ j` are non-resonant: `(b − 1) j / m ∉ ℤ`. -/
lemma nonres_not_int (b m : ℕ) (hm : 1 ≤ m) (j : ℕ) (hj : ¬ (m / Nat.gcd m (b - 1)) ∣ j)
    (z : ℤ) (hb : 1 ≤ b) : ((b : ℝ) - 1) * ((j : ℝ) / m) ≠ z := by
  intro h
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have hb' : ((b - 1 : ℕ) : ℝ) = (b : ℝ) - 1 := by
    rw [Nat.cast_sub hb]; simp
  have h0 : ((b : ℝ) - 1) * j = z * m := by
    field_simp at h; linarith
  have h1 : (((b - 1 : ℕ) : ℤ) * j : ℤ) = z * m := by
    have : (((b - 1 : ℕ) : ℝ)) * j = z * m := by rw [hb']; exact h0
    exact_mod_cast this
  have h2 : (m : ℤ) ∣ ((b - 1 : ℕ) : ℤ) * j := ⟨z, by rw [h1]; ring⟩
  have h3 : m ∣ (b - 1) * j := by exact_mod_cast h2
  set g := Nat.gcd m (b - 1) with hg
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
  have hmq : g * (m / g) = m := Nat.mul_div_cancel' (Nat.gcd_dvd_left m (b - 1))
  have hbq : g * ((b - 1) / g) = b - 1 := Nat.mul_div_cancel' (Nat.gcd_dvd_right m (b - 1))
  have hcop : Nat.Coprime (m / g) ((b - 1) / g) := Nat.coprime_div_gcd_div_gcd hg0
  rw [← hmq, ← hbq, mul_assoc] at h3
  have h4 : m / g ∣ (b - 1) / g * j := Nat.dvd_of_mul_dvd_mul_left hg0 h3
  exact hj (hcop.dvd_of_dvd_mul_left h4)

/-- splitting the character expansion of `1[s ≡ a (m)]` into its resonant part
`(g/m) 1[s ≡ a (g)]` and the non-resonant characters, for `m = g q`. -/
lemma res_split (m g q : ℕ) (hg : 1 ≤ g) (hq : 1 ≤ q) (hmgq : m = g * q) (s a : ℤ) :
    (if s ≡ a [ZMOD m] then (1 : ℂ) else 0)
      = ((g : ℂ) / m) * (if s ≡ a [ZMOD g] then (1 : ℂ) else 0)
        + (1 / (m : ℂ)) * ∑ j ∈ (range m).filter (fun j => ¬ q ∣ j),
            H4.Spec.e ((j : ℝ) * ((s - a : ℤ) : ℝ) / m) := by
  have hm : 1 ≤ m := by rw [hmgq]; exact Nat.one_le_iff_ne_zero.2 (by positivity)
  rw [H4.indicator_modEq_eq_sum m hm s a, H4.indicator_modEq_eq_sum g hg s a,
    ← sum_filter_add_sum_filter_not (range m) (fun j => q ∣ j)]
  have himg : (range m).filter (fun j => q ∣ j) = (range g).image (fun t => t * q) := by
    ext j; simp only [mem_filter, mem_range, mem_image]
    constructor
    · rintro ⟨hj, t, rfl⟩
      refine ⟨t, ?_, by ring⟩
      rw [hmgq] at hj
      have h' : q * t < q * g := by rw [mul_comm q g]; exact hj
      exact Nat.lt_of_mul_lt_mul_left h'
    · rintro ⟨t, ht, rfl⟩
      refine ⟨?_, ⟨t, by ring⟩⟩
      rw [hmgq]; exact Nat.mul_lt_mul_of_pos_right ht (by omega)
  have hres : ∑ j ∈ (range m).filter (fun j => q ∣ j), H4.Spec.e ((j : ℝ) * ((s - a : ℤ) : ℝ) / m)
      = ∑ t ∈ range g, H4.Spec.e ((t : ℝ) * ((s - a : ℤ) : ℝ) / g) := by
    rw [himg, sum_image (fun t _ t' _ h => Nat.eq_of_mul_eq_mul_right (by omega) h)]
    apply sum_congr rfl; intro t _
    congr 1
    have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
    have hg0 : (g : ℝ) ≠ 0 := by exact_mod_cast (by omega : g ≠ 0)
    rw [hmgq]; push_cast; field_simp
  rw [hres]
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have hg0 : (g : ℂ) ≠ 0 := by exact_mod_cast (by omega : g ≠ 0)
  have hgm : ∀ X : ℂ, (g : ℂ) / m * (1 / g * X) = 1 / m * X := by
    intro X; field_simp
  rw [hgm, mul_add]

/-- the resonant reduction with a power-saving error:
`|#{n < N : s_b(P(n)) ≡ a (m)} − (g/m) #{n < N : s_b(P(n)) ≡ a (g)}| ≤ C (N+1)^{1−c}`. -/
theorem fourier_part (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hw : H4.GLBound .one b P) (m : ℕ)
    (hm : 1 ≤ m) (a : ℤ) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ,
      |(((range N).filter (fun n : ℕ =>
            ((H4.Spec.sb b (P.eval (n : ℤ)) : ℤ) ≡ a [ZMOD m]))).card : ℝ)
        - (Nat.gcd m (b - 1) : ℝ) / m * (((range N).filter (fun n : ℕ =>
            ((H4.Spec.sb b (P.eval (n : ℤ)) : ℤ) ≡ a [ZMOD (Nat.gcd m (b - 1))]))).card : ℝ)|
        ≤ C * ((N : ℝ) + 1) ^ (1 - c) := by
  set g := Nat.gcd m (b - 1) with hgdef
  set q := m / g with hqdef
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
  have hmq : m = g * q := (Nat.mul_div_cancel' (Nat.gcd_dvd_left m (b - 1))).symm
  have hq1 : 1 ≤ q := by
    rcases Nat.eq_zero_or_pos q with h | h
    · rw [h, mul_zero] at hmq; omega
    · exact h
  set J := (range m).filter (fun j => ¬ q ∣ j) with hJ
  set S : ℕ → ℕ → ℂ := fun j N => ∑ n ∈ range N, H4.Spec.e
      ((j : ℝ) * ((((H4.Spec.sb b (P.eval (n : ℤ)) : ℤ) - a : ℤ) : ℝ)) / m) with hS
  obtain ⟨c, hc, hc1, C, hC0, hC⟩ := uniform_terms S J (fun j hj => by
    have hj' := (mem_filter.1 hj).2
    exact term_small_nonint b P hw m a j (fun z => nonres_not_int b m hm j hj' z (by omega)))
  refine ⟨c, hc, hc1, C, hC0, fun N => ?_⟩
  have hcard : ∀ k : ℕ, ((((range N).filter (fun n : ℕ =>
      ((H4.Spec.sb b (P.eval (n : ℤ)) : ℤ) ≡ a [ZMOD k]))).card : ℝ) : ℂ)
      = ∑ n ∈ range N, (if ((H4.Spec.sb b (P.eval (n : ℤ)) : ℤ) ≡ a [ZMOD k])
          then (1 : ℂ) else 0) := by
    intro k; rw [card_filter, Complex.ofReal_natCast, Nat.cast_sum]
    apply sum_congr rfl; intro n _; split_ifs <;> simp
  have key : ((((((range N).filter (fun n : ℕ =>
            ((H4.Spec.sb b (P.eval (n : ℤ)) : ℤ) ≡ a [ZMOD m]))).card : ℝ)
        - (g : ℝ) / m * (((range N).filter (fun n : ℕ =>
            ((H4.Spec.sb b (P.eval (n : ℤ)) : ℤ) ≡ a [ZMOD g]))).card : ℝ)) : ℝ) : ℂ)
      = (1 / (m : ℂ)) * ∑ j ∈ J, S j N := by
    rw [Complex.ofReal_sub, Complex.ofReal_mul, hcard, hcard]
    rw [sum_congr rfl (fun n _ => res_split m g q hg0 hq1 hmq _ a), sum_add_distrib,
      ← mul_sum, ← mul_sum, sum_comm]
    simp only [S]
    push_cast
    ring
  have hnorm : ‖∑ j ∈ J, S j N‖ ≤ m * (C * ((N : ℝ) + 1) ^ (1 - c)) := by
    refine (norm_sum_le _ _).trans ?_
    have hJm : (J.card : ℝ) ≤ m := by
      have : J.card ≤ m := (card_filter_le _ _).trans (by simp)
      exact_mod_cast this
    calc ∑ j ∈ J, ‖S j N‖ ≤ ∑ j ∈ J, C * ((N : ℝ) + 1) ^ (1 - c) :=
          sum_le_sum (fun j hj => hC j hj N)
      _ = J.card * (C * ((N : ℝ) + 1) ^ (1 - c)) := by simp
      _ ≤ m * (C * ((N : ℝ) + 1) ^ (1 - c)) :=
          mul_le_mul_of_nonneg_right hJm (by positivity)
  rw [← Real.norm_eq_abs, ← Complex.norm_real, key, norm_mul]
  have h1m : ‖(1 / (m : ℂ))‖ = 1 / (m : ℝ) := by
    rw [norm_div, norm_one, Complex.norm_natCast]
  rw [h1m]
  have hm1 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  calc 1 / (m : ℝ) * ‖∑ j ∈ J, S j N‖ ≤ 1 / (m : ℝ) * (m * (C * ((N : ℝ) + 1) ^ (1 - c))) :=
        mul_le_mul_of_nonneg_left hnorm (by positivity)
    _ = C * ((N : ℝ) + 1) ^ (1 - c) := by field_simp

/-- for large `n`, `s_b(P(n)) ≡ a (g)` iff `P(n) ≡ a (g)` (`g ∣ b − 1`); so the two counts
differ by at most a constant. -/
lemma sb_count_close (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : 1 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) (g : ℕ) (hg : g ∣ b - 1) (a : ℤ) :
    ∃ n₀ : ℕ, ∀ N : ℕ,
      |(((range N).filter (fun n : ℕ =>
            ((H4.Spec.sb b (P.eval (n : ℤ)) : ℤ) ≡ a [ZMOD g]))).card : ℝ)
        - (((range N).filter (fun n : ℕ => P.eval (n : ℤ) ≡ a [ZMOD g])).card : ℝ)| ≤ n₀ := by
  obtain ⟨n₀, hn₀⟩ := eventually_eval_nonneg P hd hlead
  refine ⟨n₀, fun N => ?_⟩
  have hiff : ∀ n : ℕ, n₀ ≤ n → (((H4.Spec.sb b (P.eval (n : ℤ)) : ℤ) ≡ a [ZMOD g]) ↔
      (P.eval (n : ℤ) ≡ a [ZMOD g])) := by
    intro n hn
    have h0 := hn₀ n hn
    have h1 := H4.digitsSum_modEq b hb (P.eval (n : ℤ)).toNat
    have h2 : ((H4.Spec.sb b (P.eval (n : ℤ)) : ℤ)) ≡ P.eval (n : ℤ) [ZMOD (b - 1 : ℕ)] := by
      have := (Int.natCast_modEq_iff).2 h1
      rw [Int.toNat_of_nonneg h0] at this
      exact this
    have h3 : ((H4.Spec.sb b (P.eval (n : ℤ)) : ℤ)) ≡ P.eval (n : ℤ) [ZMOD g] :=
      h2.of_dvd (Int.natCast_dvd_natCast.2 hg)
    exact ⟨fun h => h3.symm.trans h, fun h => h3.trans h⟩
  set F1 := (range N).filter (fun n : ℕ => ((H4.Spec.sb b (P.eval (n : ℤ)) : ℤ) ≡ a [ZMOD g]))
  set F2 := (range N).filter (fun n : ℕ => P.eval (n : ℤ) ≡ a [ZMOD g])
  have hsub1 : F1 ⊆ F2 ∪ range n₀ := by
    intro n hn
    simp only [F1, F2, mem_filter, mem_union, mem_range] at hn ⊢
    by_cases h : n < n₀
    · exact Or.inr h
    · exact Or.inl ⟨hn.1, (hiff n (by omega)).1 hn.2⟩
  have hsub2 : F2 ⊆ F1 ∪ range n₀ := by
    intro n hn
    simp only [F1, F2, mem_filter, mem_union, mem_range] at hn ⊢
    by_cases h : n < n₀
    · exact Or.inr h
    · exact Or.inl ⟨hn.1, (hiff n (by omega)).2 hn.2⟩
  have c1 : F1.card ≤ F2.card + n₀ :=
    (card_le_card hsub1).trans ((card_union_le _ _).trans (by simp))
  have c2 : F2.card ≤ F1.card + n₀ :=
    (card_le_card hsub2).trans ((card_union_le _ _).trans (by simp))
  have c1' : (F1.card : ℝ) ≤ F2.card + n₀ := by exact_mod_cast c1
  have c2' : (F2.card : ℝ) ≤ F1.card + n₀ := by exact_mod_cast c2
  rw [abs_le]; constructor <;> linarith

/-- a `g`-periodic `[0,1]`-valued sequence has `|Σ_{n<N} f(n) − (N/g) Σ_{x<g} f(x)| ≤ g`. -/
lemma periodic_count (f : ℕ → ℝ) (g : ℕ) (hg : 1 ≤ g) (hper : ∀ n, f n = f (n % g))
    (h0 : ∀ n, 0 ≤ f n) (h1 : ∀ n, f n ≤ 1) (N : ℕ) :
    |∑ n ∈ range N, f n - (N : ℝ) / g * ∑ x ∈ range g, f x| ≤ g := by
  have hshift : ∀ k x, f (g * k + x) = f x := by
    intro k x; rw [hper (g * k + x), hper x, Nat.mul_add_mod]
  have hk : ∀ k : ℕ, ∑ n ∈ range (g * k), f n = k * ∑ x ∈ range g, f x := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show g * (k + 1) = g * k + g by ring, sum_range_add, ih]
      simp only [hshift]; push_cast; ring
  set R := ∑ x ∈ range g, f x with hR
  have hR0 : 0 ≤ R := sum_nonneg (fun x _ => h0 x)
  have hRg : R ≤ g := by
    calc R ≤ ∑ x ∈ range g, (1 : ℝ) := sum_le_sum (fun x _ => h1 x)
      _ = g := by simp
  have hN := Nat.div_add_mod N g
  set k := N / g
  set ρ := N % g
  have hρ : ρ < g := Nat.mod_lt _ (by omega)
  have hsum : ∑ n ∈ range N, f n = k * R + ∑ x ∈ range ρ, f (g * k + x) := by
    conv_lhs => rw [← hN]
    rw [sum_range_add, hk]
  set rem := ∑ x ∈ range ρ, f (g * k + x)
  have hrem0 : 0 ≤ rem := sum_nonneg (fun x _ => h0 _)
  have hrem1 : rem ≤ ρ := by
    calc rem ≤ ∑ x ∈ range ρ, (1 : ℝ) := sum_le_sum (fun x _ => h1 _)
      _ = ρ := by simp
  have hgR : (0 : ℝ) < g := by exact_mod_cast (show 0 < g by omega)
  have hNR : (N : ℝ) = g * k + ρ := by rw [← hN]; push_cast; ring
  have hρg : (ρ : ℝ) < g := by exact_mod_cast hρ
  have ht0 : 0 ≤ (ρ : ℝ) * R / g := by positivity
  have ht1 : (ρ : ℝ) * R / g ≤ ρ := by
    rw [div_le_iff₀ hgR]; exact mul_le_mul_of_nonneg_left hRg (by positivity)
  have hexpr : ∑ n ∈ range N, f n - (N : ℝ) / g * R = rem - (ρ : ℝ) * R / g := by
    rw [hsum, hNR]; field_simp; ring
  rw [hexpr, abs_le]
  constructor <;> linarith

/-- `#{n < N : P(n) ≡ a (g)} = (N/g) resCount + O(g)` (periodicity of `P` mod `g`). -/
lemma poly_count (P : ℤ[X]) (g : ℕ) (hg : 1 ≤ g) (a : ℤ) (N : ℕ) :
    |(((range N).filter (fun n : ℕ => P.eval (n : ℤ) ≡ a [ZMOD g])).card : ℝ)
      - (N : ℝ) / g * (resCount (fun n => P.eval n) a g g : ℝ)| ≤ g := by
  set f : ℕ → ℝ := fun n => if P.eval (n : ℤ) ≡ a [ZMOD g] then 1 else 0 with hf
  have hper : ∀ n, f n = f (n % g) := by
    intro n
    have hmod : P.eval ((n % g : ℕ) : ℤ) ≡ P.eval (n : ℤ) [ZMOD g] := by
      have hnm : ((n % g : ℕ) : ℤ) ≡ (n : ℤ) [ZMOD g] := by
        rw [Int.natCast_modEq_iff]; exact Nat.mod_modEq n g
      exact (Int.modEq_iff_dvd.2 (dvd_trans (Int.modEq_iff_dvd.1 hnm)
        (Polynomial.sub_dvd_eval_sub _ _ P)))
    simp only [f]
    by_cases h : P.eval (n : ℤ) ≡ a [ZMOD g]
    · have h2 : P.eval ((n % g : ℕ) : ℤ) ≡ a [ZMOD g] := hmod.trans h
      simp only [h, h2, ite_true]
    · have h2 : ¬ P.eval ((n % g : ℕ) : ℤ) ≡ a [ZMOD g] := fun h' => h (hmod.symm.trans h')
      simp only [h, h2, ite_false]
  have hc1 : (((range N).filter (fun n : ℕ => P.eval (n : ℤ) ≡ a [ZMOD g])).card : ℝ)
      = ∑ n ∈ range N, f n := by
    rw [card_filter]; push_cast; rfl
  have hc2 : (resCount (fun n => P.eval n) a g g : ℝ) = ∑ x ∈ range g, f x := by
    unfold resCount; rw [card_filter]; push_cast; rfl
  rw [hc1, hc2]
  exact periodic_count f g hg hper (fun n => by simp only [f]; split_ifs <;> norm_num)
    (fun n => by simp only [f]; split_ifs <;> norm_num) N

/-- `cor:res`, integer count, resonant law with a power-saving error, `P ∈ ℤ[x]`, every
degree `d ≥ 1`, every `m ≥ 2` (gap M5) (PROVED). -/
theorem res_integers_Z (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : 1 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) (m : ℕ) (hm : 2 ≤ m) (a : ℤ) :
    ∃ c' : ℝ, 0 < c' ∧ ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x →
      |(cntInt b m (fun n => P.eval n) a x : ℝ)
          - x / m * resCount (fun n => P.eval n) a (Nat.gcd m (b - 1)) (Nat.gcd m (b - 1))|
        ≤ C * x ^ (1 - c') := by
  set g := Nat.gcd m (b - 1) with hgdef
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
  have hgm : g ≤ m := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left m (b - 1))
  obtain ⟨c, hc, hc1, C, hC0, hC⟩ :=
    fourier_part b hb P (glbound_all b hb P hd hlead .one) m (by omega) a
  obtain ⟨n₀, hn₀⟩ := sb_count_close b hb P hd hlead g (Nat.gcd_dvd_right m (b - 1)) a
  refine ⟨c, hc, 2 * C + n₀ + g + 2, fun x hx => ?_⟩
  set X := ⌊x⌋₊ with hXdef
  set R : ℝ := (resCount (fun n => P.eval n) a g g : ℝ) with hRdef
  have hR0 : 0 ≤ R := Nat.cast_nonneg _
  have hRg : R ≤ g := by
    have : resCount (fun n => P.eval n) a g g ≤ g := by
      unfold resCount; exact (card_filter_le _ _).trans (by simp)
    rw [hRdef]; exact_mod_cast this
  have hfl : cntInt b m (fun n => P.eval n) a x = cntInt b m (fun n => P.eval n) a (X : ℝ) := by
    unfold cntInt; rw [Nat.floor_natCast]
  rw [hfl, cntInt_nat b m _ a X (fun n : ℕ => ((H4.Spec.sb b (P.eval (n : ℤ)) : ℤ) ≡ a [ZMOD m]))
    (fun n => Iff.rfl)]
  set A : ℝ := (((range (X + 1)).filter (fun n : ℕ =>
      ((H4.Spec.sb b (P.eval (n : ℤ)) : ℤ) ≡ a [ZMOD m]))).card : ℝ) with hA
  set B : ℝ := (((range (X + 1)).filter (fun n : ℕ =>
      ((H4.Spec.sb b (P.eval (n : ℤ)) : ℤ) ≡ a [ZMOD g]))).card : ℝ) with hB
  set Cc : ℝ := (((range (X + 1)).filter (fun n : ℕ =>
      P.eval (n : ℤ) ≡ a [ZMOD g])).card : ℝ) with hCc
  set t : ℝ := if ((H4.Spec.sb b (P.eval ((0 : ℕ) : ℤ)) : ℤ) ≡ a [ZMOD m]) then 1 else 0 with ht
  have ht01 : 0 ≤ t ∧ t ≤ 1 := by simp only [t]; split_ifs <;> norm_num
  have e1 : |A - (g : ℝ) / m * B| ≤ C * (((X + 1 : ℕ) : ℝ) + 1) ^ (1 - c) := hC (X + 1)
  have e2 : |B - Cc| ≤ n₀ := hn₀ (X + 1)
  have e3 : |Cc - ((X + 1 : ℕ) : ℝ) / g * R| ≤ g := poly_count P g hg0 a (X + 1)
  have hpow := floor_pow_le x hx c hc.le hc1
  have hx1 : 1 ≤ x ^ (1 - c) := Real.one_le_rpow (by linarith) (by linarith)
  have hXx : (X : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hxX : x < (X : ℝ) + 1 := Nat.lt_floor_add_one x
  have hmR : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hgR : (0 : ℝ) < g := by exact_mod_cast hg0
  have hgmR : (g : ℝ) ≤ m := by exact_mod_cast hgm
  have hgm1 : (g : ℝ) / m ≤ 1 := (div_le_one hmR).2 hgmR
  have hgm0 : 0 ≤ (g : ℝ) / m := by positivity
  -- decomposition
  have hdec : A - t - x / m * R
      = (A - (g : ℝ) / m * B) + (g : ℝ) / m * (B - Cc)
        + (g : ℝ) / m * (Cc - ((X + 1 : ℕ) : ℝ) / g * R)
        + (((X : ℝ) + 1 - x) / m * R) - t := by
    push_cast; field_simp; ring
  have b2 : |(g : ℝ) / m * (B - Cc)| ≤ n₀ := by
    rw [abs_mul, abs_of_nonneg hgm0]
    calc (g : ℝ) / m * |B - Cc| ≤ 1 * n₀ :=
          mul_le_mul hgm1 e2 (abs_nonneg _) zero_le_one
      _ = n₀ := one_mul _
  have b3 : |(g : ℝ) / m * (Cc - ((X + 1 : ℕ) : ℝ) / g * R)| ≤ g := by
    rw [abs_mul, abs_of_nonneg hgm0]
    calc (g : ℝ) / m * |Cc - ((X + 1 : ℕ) : ℝ) / g * R| ≤ 1 * g :=
          mul_le_mul hgm1 e3 (abs_nonneg _) zero_le_one
      _ = g := one_mul _
  have b4 : |((X : ℝ) + 1 - x) / m * R| ≤ 1 := by
    have h0 : 0 ≤ ((X : ℝ) + 1 - x) / m * R :=
      mul_nonneg (div_nonneg (by linarith) hmR.le) hR0
    rw [abs_of_nonneg h0]
    calc ((X : ℝ) + 1 - x) / m * R ≤ 1 / m * g := by
          apply mul_le_mul _ hRg hR0 (by positivity)
          exact div_le_div_of_nonneg_right (by linarith) hmR.le
      _ = (g : ℝ) / m := by ring
      _ ≤ 1 := hgm1
  have b1 : |A - (g : ℝ) / m * B| ≤ 2 * C * x ^ (1 - c) := by
    calc _ ≤ C * (((X + 1 : ℕ) : ℝ) + 1) ^ (1 - c) := e1
      _ ≤ C * (2 * x ^ (1 - c)) := mul_le_mul_of_nonneg_left hpow hC0
      _ = 2 * C * x ^ (1 - c) := by ring
  have hgoal : |A - t - x / m * R| ≤ 2 * C * x ^ (1 - c) + n₀ + g + 1 + 1 := by
    rw [hdec]
    have := abs_sub (A - (g : ℝ) / m * B + (g : ℝ) / m * (B - Cc)
        + (g : ℝ) / m * (Cc - ((X + 1 : ℕ) : ℝ) / g * R) + ((X : ℝ) + 1 - x) / m * R) t
    have h4 := abs_add_le (A - (g : ℝ) / m * B + (g : ℝ) / m * (B - Cc)
        + (g : ℝ) / m * (Cc - ((X + 1 : ℕ) : ℝ) / g * R)) (((X : ℝ) + 1 - x) / m * R)
    have h5 := abs_add_le (A - (g : ℝ) / m * B + (g : ℝ) / m * (B - Cc))
        ((g : ℝ) / m * (Cc - ((X + 1 : ℕ) : ℝ) / g * R))
    have h6 := abs_add_le (A - (g : ℝ) / m * B) ((g : ℝ) / m * (B - Cc))
    have ht' : |t| ≤ 1 := by rw [abs_le]; constructor <;> linarith [ht01.1, ht01.2]
    linarith
  calc |A - t - x / m * R| ≤ 2 * C * x ^ (1 - c) + n₀ + g + 1 + 1 := hgoal
    _ ≤ (2 * C + n₀ + g + 2) * x ^ (1 - c) := by
        have hn0 : (0 : ℝ) ≤ n₀ := Nat.cast_nonneg _
        nlinarith [hgR.le]

end H4P.Spec

#print axioms H4P.Spec.eventually_eval_nonneg
#print axioms H4P.Spec.fourier_part
#print axioms H4P.Spec.poly_count
#print axioms H4P.Spec.res_integers_Z
