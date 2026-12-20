import Mathlib
import DigitSums.H1A.SignedELiouId
import DigitSums.H1A.SignedEMobMinor
/-!
# Signed minor arcs for `λ`: the three non-trivial terms of `liou_triangle` (`SignedELiouMinor`)

On a progression `m ≡ x (q)` in `[X, X + Y)` (v4.3 ll. 1069–1072: "Type I rows reach `X^{3/10}`
(majorized by `τ₃`) … Type II has both factors `≫ X^{1/10}` … the extra square-supported Liouville
term has total absolute sum `O(X^{11/20})`"):

* `sq_term_le`: the square term `1_□ ⋆ μ_{≤R}` has total absolute sum `≤ R ⌊√N⌋`;
* `typeI_liou_inner`, `tau_typeI_s`, `typeI_liou_part`: the Type I term
  `sqLe R ⋆ ((μ_{≤R} ⋆ μ_{≤R}) ⋆ 1)`.  Instead of a `τ₃` moment, the square factor `s = d²` is
  kept outside: for each `d` the rows `a = d² k` (`k ≤ R²`, weight `τ(k)`) are bounded by
  Cauchy–Schwarz against the full `LetterRed.typeI_sum` on rows `≤ R³`, and the sum over `d`
  costs `Σ_{d ≤ √R} 1/d ≤ H(R)` (frequency term) and `√R` (constant term, giving rows `R³`);
* `typeII_total_liou`: the Type II term `(λ − sqLe R ⋆ μ_{≤R}) ⋆ (μ_{>R} ⋆ 1)`, the proof of
  `typeII_total_mob` with `|α| ≤ 2τ` (`Σ_{a ≤ K} |α|² ≤ 4 K H(K)³`), stated with a factor `√Γ`
  for any `Γ` with `4 K H(K)³ ≤ Γ K log² K` on the blocks that occur.
-/

namespace SignedE

open Finset DigitSums.H1A.Spec DigitSums.H1A.InternalSpecs D40dSampler ComplexConjugate
  H1AVaughan H1ADivisor LetterRed
open scoped BigOperators

noncomputable section

/-! ## The square term -/

lemma sum_sqR_le (N : ℕ) : ∑ a ∈ Icc 1 N, sqR a ≤ (Nat.sqrt N : ℝ) := by
  have e : ∑ a ∈ Icc 1 N, sqR a = ∑ a ∈ (Icc 1 N).filter (fun a => IsSquare a), (1 : ℝ) := by
    rw [sum_filter]
    refine sum_congr rfl fun a ha => ?_
    rw [sqR_apply]
    have : a ≠ 0 := by have := (mem_Icc.1 ha).1; omega
    by_cases h : IsSquare a
    · rw [if_pos ⟨this, h⟩, if_pos h]
    · rw [if_neg (fun h' => h h'.2), if_neg h]
  rw [e, sum_const, nsmul_eq_mul, mul_one]
  have hsub : (Icc 1 N).filter (fun a => IsSquare a) ⊆ (Icc 1 (Nat.sqrt N)).image (fun r => r * r) := by
    intro a ha
    obtain ⟨haI, r, hr⟩ := mem_filter.1 ha
    have h1 := mem_Icc.1 haI
    refine mem_image.2 ⟨r, mem_Icc.2 ⟨?_, ?_⟩, hr.symm⟩
    · rcases Nat.eq_zero_or_pos r with h | h
      · subst h; simp at hr; omega
      · exact h
    · exact Nat.le_sqrt.2 (by rw [← hr]; exact h1.2)
  have := (card_le_card hsub).trans card_image_le
  rw [Nat.card_Icc] at this
  exact_mod_cast (show _ ≤ Nat.sqrt N by omega)

/-- The square term of `liou_triangle` has total absolute sum `≤ R ⌊√N⌋`. -/
lemma sq_term_le (R N : ℕ) (E : ℕ → ℂ) (hE : ∀ n, ‖E n‖ ≤ 1) (S : Finset ℕ)
    (hS : ∀ m ∈ S, 1 ≤ m ∧ m ≤ N) :
    ‖∑ m ∈ S, (((sqR * muLe R) m : ℝ) : ℂ) * E m‖ ≤ (R : ℝ) * Nat.sqrt N := by
  rw [conv_sum_eq_bilinear sqR (muLe R) E S N hS]
  have hb : ∀ a ∈ Icc 1 N, ‖∑ b ∈ (Icc 1 N).filter (fun b => a * b ∈ S),
      (((sqR a * muLe R b : ℝ)) : ℂ) * E (a * b)‖ ≤ sqR a * R := by
    intro a _
    refine le_trans (norm_sum_le _ _) ?_
    have h1 : ∀ b ∈ (Icc 1 N).filter (fun b => a * b ∈ S),
        ‖(((sqR a * muLe R b : ℝ)) : ℂ) * E (a * b)‖ ≤ sqR a * (if b ≤ R then 1 else 0) := by
      intro b _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sqR_nonneg a)]
      have hm : |muLe R b| ≤ if b ≤ R then 1 else 0 := by
        show |(if b ≤ R then ((ArithmeticFunction.moebius b : ℤ) : ℝ) else 0)| ≤ _
        split_ifs
        · exact_mod_cast ArithmeticFunction.abs_moebius_le_one
        · simp
      have := hE (a * b)
      have h0 := sqR_nonneg a
      have : |muLe R b| * ‖E (a * b)‖ ≤ (if b ≤ R then 1 else 0) := by
        have : 0 ≤ |muLe R b| := abs_nonneg _
        nlinarith [norm_nonneg (E (a * b))]
      nlinarith [mul_le_mul_of_nonneg_left this h0]
    refine le_trans (sum_le_sum h1) ?_
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (sqR_nonneg a)
    calc ∑ b ∈ (Icc 1 N).filter (fun b => a * b ∈ S), (if b ≤ R then (1 : ℝ) else 0)
        ≤ ∑ b ∈ Icc 1 R, (1 : ℝ) := by
          rw [sum_ite, sum_const_zero, add_zero, sum_const, sum_const, nsmul_eq_mul,
            nsmul_eq_mul, mul_one, mul_one]
          refine Nat.cast_le.2 (card_le_card fun b hb => ?_)
          obtain ⟨hb1, hb2⟩ := mem_filter.1 hb
          exact mem_Icc.2 ⟨(mem_Icc.1 (mem_filter.1 hb1).1).1, hb2⟩
      _ = R := by simp
  calc ‖∑ a ∈ Icc 1 N, ∑ b ∈ (Icc 1 N).filter (fun b => a * b ∈ S),
        (((sqR a * muLe R b : ℝ)) : ℂ) * E (a * b)‖
      ≤ ∑ a ∈ Icc 1 N, sqR a * R := le_trans (norm_sum_le _ _) (sum_le_sum hb)
    _ = (R : ℝ) * ∑ a ∈ Icc 1 N, sqR a := by rw [← sum_mul, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_sqR_le N) (by positivity)

/-! ## Type I -/

/-- The Type I kernel at row `r`. -/
def Gr (Yq α : ℝ) (r : ℕ) : ℝ := kern (Yq / r + 3) (distInt ((r : ℝ) * α))

lemma Gr_nonneg {Yq : ℝ} (hYq : 0 ≤ Yq) (α : ℝ) (r : ℕ) : 0 ≤ Gr Yq α r :=
  kern_nonneg (by positivity) (D40dSampler.distInt_nonneg _)

lemma Gr_le {Yq : ℝ} (α : ℝ) (r : ℕ) : Gr Yq α r ≤ Yq / r + 3 := kern_le_U _ _

/-- The inner Type I sum at a fixed square factor `s`. -/
lemma typeI_liou_inner {N X Y q x R s : ℕ} (hX : 1 ≤ X) (hXY : X + Y ≤ N) (hq : 1 ≤ q)
    (hx : Nat.Coprime x q) (hs : 1 ≤ s) (hRN : R * R ≤ N) (θ : ℝ) :
    ‖∑ t ∈ (Icc 1 N).filter (fun t => s * t ∈ apS X Y q x),
        ((((muLe R * muLe R) * zR) t : ℝ) : ℂ) * eC (θ * ((s * t : ℕ) : ℝ))‖ ≤
      2 * ∑ k ∈ Icc 1 (R * R), (k.divisors.card : ℝ) * Gr ((Y : ℝ) / q) ((q : ℝ) * θ) (s * k) := by
  set T := (Icc 1 N).filter (fun t => s * t ∈ apS X Y q x) with hT
  have hTS : ∀ t ∈ T, 1 ≤ t ∧ t ≤ N := fun t ht => mem_Icc.1 (mem_filter.1 ht).1
  have hconv := conv_sum_eq_bilinear (muLe R * muLe R) zR
    (fun t => eC (θ * ((s * t : ℕ) : ℝ))) T N hTS
  rw [hconv]
  have hI := typeI_bound (fun a => (muLe R * muLe R) a) (fun b => zR b)
    (fun t => eC (θ * ((s * t : ℕ) : ℝ))) (Icc 1 N) (fun a => (Icc 1 N).filter (fun b => a * b ∈ T))
  refine le_trans hI ?_
  have hsub : Icc 1 (R * R) ⊆ Icc 1 N := Icc_subset_Icc le_rfl hRN
  rw [← sum_subset hsub (fun a ha hna => by
    have : R * R < a := by simp only [mem_Icc] at ha hna; omega
    rw [muLe_muLe_eq_zero this, abs_zero, zero_mul])]
  rw [mul_sum]
  refine sum_le_sum fun k hk => ?_
  have hk1 : 1 ≤ k := (mem_Icc.1 hk).1
  have hsk : 1 ≤ s * k := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hset : (Icc 1 N).filter (fun b => k * b ∈ T) =
      (Icc 1 N).filter (fun b => (s * k) * b ∈ apS X Y q x) := by
    ext b
    simp only [hT, mem_filter, mem_Icc]
    constructor
    · rintro ⟨hb, -, h⟩; exact ⟨hb, by rw [mul_assoc]; exact h⟩
    · rintro ⟨hb, h⟩
      refine ⟨hb, ⟨?_, ?_⟩, by rw [← mul_assoc]; exact h⟩
      · exact Nat.one_le_iff_ne_zero.2 (by have := hb.1; positivity)
      · have hm := (mem_Ico.1 (mem_filter.1 h).1).2
        have : k * b ≤ s * k * b := by
          rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ hs
        omega
  rw [hset]
  have hcol := colI (N := N) (X := X) (Y := Y) (q := q) (x := x) (a := s * k) hX hXY hsk hq hx
    (fun b => zR b) zeta_mono (by simp) (((s * k : ℕ) : ℝ) * θ)
  have e : ∑ b ∈ (Icc 1 N).filter (fun b => (s * k) * b ∈ apS X Y q x),
      ((zR b : ℝ) : ℂ) * eC (θ * ((s * (k * b) : ℕ) : ℝ)) =
      ∑ b ∈ (Icc 1 N).filter (fun b => (s * k) * b ∈ apS X Y q x),
      ((zR b : ℝ) : ℂ) * eC ((((s * k : ℕ) : ℝ) * θ) * b) := by
    refine sum_congr rfl fun b _ => ?_
    congr 2; push_cast; ring
  rw [e]
  have hN1 : 1 ≤ N := by omega
  have hzN : zR N = 1 := by rw [zeta_real_apply, if_neg (by omega)]
  have e2 : (Y : ℝ) / (((s * k : ℕ) : ℝ) * q) = ((Y : ℝ) / q) / ((s * k : ℕ) : ℝ) := by
    rw [div_div, mul_comm]
  have e3 : (q : ℝ) * (((s * k : ℕ) : ℝ) * θ) = ((s * k : ℕ) : ℝ) * ((q : ℝ) * θ) := by ring
  rw [e2, e3, hzN] at hcol
  have hG0 := Gr_nonneg (show (0 : ℝ) ≤ (Y : ℝ) / q by positivity) ((q : ℝ) * θ) (s * k)
  calc |(muLe R * muLe R) k| * ‖_‖ ≤ (k.divisors.card : ℝ) *
        (2 * 1 * Gr ((Y : ℝ) / q) ((q : ℝ) * θ) (s * k)) :=
        mul_le_mul (abs_muLe_muLe_le R k) hcol (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-- Cauchy–Schwarz at a fixed square factor `s`: rows `s k`, `k ≤ M₂`, inside `[1, M]`. -/
lemma tau_typeI_s (α : ℝ) (a₀ : ℤ) (v : ℕ) (hv : 2 ≤ v) (hcop : IsCoprime a₀ (v : ℤ))
    (happ : |α - a₀ / v| ≤ 1 / (v : ℝ) ^ 2) (Yq : ℝ) (hYq : 0 ≤ Yq) {s M₂ M : ℕ} (hs : 1 ≤ s)
    (hM : s * M₂ ≤ M) :
    ∑ k ∈ Icc 1 M₂, (k.divisors.card : ℝ) * Gr Yq α (s * k) ≤
      Real.sqrt ((Yq / s * (2 * ((Nat.log 2 M₂ : ℝ) + 1) * Hs (2 * M₂) ^ 3) + 3 * (M₂ * Hs M₂ ^ 3)) *
        (((Nat.log 2 M : ℝ) + 1) * (24 * Yq / v + 4 * v * Hv v + 6) + 112 * Hv v * M)) := by
  have hS := typeI_sum α a₀ v hv hcop happ Yq hYq M (Gr Yq α)
    (fun a _ => ⟨Gr_nonneg hYq α a, le_rfl⟩)
  set F : ℕ → ℝ := fun k => Gr Yq α (s * k) with hFdef
  have hF0 : ∀ k, 0 ≤ F k := fun k => Gr_nonneg hYq α _
  have hsR : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hFU : ∀ k ∈ Icc 1 M₂, F k ≤ Yq / s / k + 3 := by
    intro k _
    refine le_trans (Gr_le α _) (le_of_eq ?_)
    push_cast; rw [div_div]
  -- the subsum of `G` over rows `s k`
  have hsub : ∑ k ∈ Icc 1 M₂, F k ≤ ∑ r ∈ Icc 1 M, Gr Yq α r := by
    have hinj : Set.InjOn (fun k => s * k) (Icc 1 M₂ : Set ℕ) := by
      intro a _ b _ h; simp only at h; exact Nat.eq_of_mul_eq_mul_left (by omega) h
    rw [hFdef, ← sum_image (f := Gr Yq α) (fun a ha b hb h => hinj ha hb h)]
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun r _ _ => Gr_nonneg hYq α r)
    intro r hr
    obtain ⟨k, hk, rfl⟩ := mem_image.1 hr
    have := mem_Icc.1 hk
    refine mem_Icc.2 ⟨Nat.mul_pos (by omega) this.1, le_trans ?_ hM⟩
    exact Nat.mul_le_mul_left _ this.2
  have hCS := sum_mul_sq_le_sq_mul_sq (Icc 1 M₂) (fun k => (k.divisors.card : ℝ) * Real.sqrt (F k))
    (fun k => Real.sqrt (F k))
  have e1 : ∑ k ∈ Icc 1 M₂, (k.divisors.card : ℝ) * Real.sqrt (F k) * Real.sqrt (F k) =
      ∑ k ∈ Icc 1 M₂, (k.divisors.card : ℝ) * F k := by
    refine sum_congr rfl fun k _ => ?_
    rw [mul_assoc, Real.mul_self_sqrt (hF0 k)]
  have e2 : ∑ k ∈ Icc 1 M₂, ((k.divisors.card : ℝ) * Real.sqrt (F k)) ^ 2 =
      ∑ k ∈ Icc 1 M₂, (k.divisors.card : ℝ) ^ 2 * F k := by
    refine sum_congr rfl fun k _ => ?_
    rw [mul_pow, Real.sq_sqrt (hF0 k)]
  have e3 : ∑ k ∈ Icc 1 M₂, Real.sqrt (F k) ^ 2 = ∑ k ∈ Icc 1 M₂, F k :=
    sum_congr rfl fun k _ => Real.sq_sqrt (hF0 k)
  rw [e1, e2, e3] at hCS
  have hYs : 0 ≤ Yq / s := by positivity
  have hT2 : ∑ k ∈ Icc 1 M₂, (k.divisors.card : ℝ) ^ 2 * F k ≤
      Yq / s * (2 * ((Nat.log 2 M₂ : ℝ) + 1) * Hs (2 * M₂) ^ 3) + 3 * (M₂ * Hs M₂ ^ 3) := by
    calc ∑ k ∈ Icc 1 M₂, (k.divisors.card : ℝ) ^ 2 * F k
        ≤ ∑ k ∈ Icc 1 M₂, (Yq / s * ((k.divisors.card : ℝ) ^ 2 / k) +
            3 * (k.divisors.card : ℝ) ^ 2) := by
          refine sum_le_sum fun k hk => ?_
          have := mul_le_mul_of_nonneg_left (hFU k hk) (sq_nonneg (k.divisors.card : ℝ))
          have e : (k.divisors.card : ℝ) ^ 2 * (Yq / s / k + 3) =
              Yq / s * ((k.divisors.card : ℝ) ^ 2 / k) + 3 * (k.divisors.card : ℝ) ^ 2 := by ring
          linarith
      _ = Yq / s * ∑ k ∈ Icc 1 M₂, (k.divisors.card : ℝ) ^ 2 / k +
            3 * ∑ k ∈ Icc 1 M₂, (k.divisors.card : ℝ) ^ 2 := by
          rw [sum_add_distrib, mul_sum, mul_sum]
      _ ≤ _ := by
          gcongr
          · exact tau_sq_inv_sum M₂
          · exact divisor_sq_sum M₂
  have hP : 0 ≤ ∑ k ∈ Icc 1 M₂, (k.divisors.card : ℝ) * F k :=
    sum_nonneg fun k _ => mul_nonneg (by positivity) (hF0 k)
  have hSF : 0 ≤ ∑ k ∈ Icc 1 M₂, F k := sum_nonneg fun k _ => hF0 k
  apply Real.le_sqrt_of_sq_le
  refine le_trans hCS ?_
  exact mul_le_mul hT2 (hsub.trans hS) hSF (by
    have := H1ADivisor.Hs_nonneg M₂; have := H1ADivisor.Hs_nonneg (2 * M₂); positivity)

lemma sqLe_eq_zero_of_not_mem {R s : ℕ} (hs : 1 ≤ s)
    (h : s ∉ (Icc 1 (Nat.sqrt R)).image (fun d => d * d)) : sqLe R s = 0 := by
  rw [sqLe_apply]
  split_ifs with h2
  · rw [sqR_apply, if_neg]
    rintro ⟨-, r, hr⟩
    apply h
    refine mem_image.2 ⟨r, mem_Icc.2 ⟨?_, Nat.le_sqrt.2 (by rw [← hr]; exact h2)⟩, hr.symm⟩
    rcases Nat.eq_zero_or_pos r with h0 | h0
    · subst h0; simp at hr; omega
    · exact h0
  · rfl

/-- Sums over the square factor `s ≤ R` reindexed by `s = d²`. -/
lemma sum_sqLe_le (R N : ℕ) (f : ℕ → ℝ) (hf : ∀ s, 0 ≤ f s) :
    ∑ s ∈ Icc 1 N, |sqLe R s| * f s ≤ ∑ d ∈ Icc 1 (Nat.sqrt R), f (d * d) := by
  set I := (Icc 1 (Nat.sqrt R)).image (fun d => d * d) with hI
  have h1 : ∀ s ∈ Icc 1 N, |sqLe R s| * f s ≤ if s ∈ I then f s else 0 := by
    intro s hs
    by_cases hmem : s ∈ I
    · rw [if_pos hmem]
      exact mul_le_of_le_one_left (hf s) (abs_sqLe_le R s)
    · rw [if_neg hmem, sqLe_eq_zero_of_not_mem (mem_Icc.1 hs).1 hmem, abs_zero, zero_mul]
  refine le_trans (sum_le_sum h1) ?_
  rw [← sum_filter]
  refine le_trans (sum_le_sum_of_subset_of_nonneg (fun s hs => (mem_filter.1 hs).2) ?_) ?_
  · exact fun s _ _ => hf s
  · rw [hI, sum_image]
    intro a _ b _ h
    exact Nat.mul_self_inj.1 h

lemma sqrt_add_le' {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.sqrt (x + y) ≤ Real.sqrt x + Real.sqrt y := by
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith [Real.sq_sqrt hx, Real.sq_sqrt hy, Real.sqrt_nonneg x, Real.sqrt_nonneg y]

/-- **The Type I term of `liou_triangle`** on a progression: square factors `s = d² ≤ R`,
rows `d² k` with `k ≤ R²`, all rows `≤ R³`. -/
lemma typeI_liou_part {N X Y q x R : ℕ} (hX : 1 ≤ X) (hXY : X + Y ≤ N) (hq : 1 ≤ q)
    (hx : Nat.Coprime x q) (hRN : R * R ≤ N) (θ : ℝ) (a₀ : ℤ) (v : ℕ) (hv : 2 ≤ v)
    (hcop : IsCoprime a₀ (v : ℤ)) (happ : |(q : ℝ) * θ - a₀ / v| ≤ 1 / (v : ℝ) ^ 2) :
    ∑ s ∈ Icc 1 N, |sqLe R s| *
        ‖∑ t ∈ (Icc 1 N).filter (fun t => s * t ∈ apS X Y q x),
          ((((muLe R * muLe R) * zR) t : ℝ) : ℂ) * eC (θ * ((s * t : ℕ) : ℝ))‖ ≤
      2 * (Hs R + 1) * Real.sqrt (((Y : ℝ) / q * (2 * ((Nat.log 2 (R * R) : ℝ) + 1) *
          Hs (2 * (R * R)) ^ 3) + 3 * (R * ((R * R : ℕ) * Hs (R * R) ^ 3))) *
        (((Nat.log 2 (R * (R * R)) : ℝ) + 1) * (24 * ((Y : ℝ) / q) / v + 4 * v * Hv v + 6) +
          112 * Hv v * (R * (R * R) : ℕ))) := by
  set Yq : ℝ := (Y : ℝ) / q with hYq
  have hYq0 : 0 ≤ Yq := by positivity
  set A : ℝ := Yq * (2 * ((Nat.log 2 (R * R) : ℝ) + 1) * Hs (2 * (R * R)) ^ 3) with hA
  set B : ℝ := 3 * (((R * R : ℕ) : ℝ) * Hs (R * R) ^ 3) with hB
  set S : ℝ := ((Nat.log 2 (R * (R * R)) : ℝ) + 1) * (24 * Yq / v + 4 * v * Hv v + 6) +
          112 * Hv v * (R * (R * R) : ℕ) with hS
  have hA0 : 0 ≤ A := by have := H1ADivisor.Hs_nonneg (2 * (R * R)); positivity
  have hB0 : 0 ≤ B := by have := H1ADivisor.Hs_nonneg (R * R); positivity
  have hS0 : 0 ≤ S := by have := one_le_Hv v; positivity
  set f : ℕ → ℝ := fun s => 2 * ∑ k ∈ Icc 1 (R * R),
    (k.divisors.card : ℝ) * Gr Yq ((q : ℝ) * θ) (s * k) with hf
  have hf0 : ∀ s, 0 ≤ f s := fun s => by
    simp only [hf]
    exact mul_nonneg (by norm_num) (sum_nonneg fun k _ =>
      mul_nonneg (by positivity) (Gr_nonneg hYq0 _ _))
  have h1 : ∑ s ∈ Icc 1 N, |sqLe R s| *
        ‖∑ t ∈ (Icc 1 N).filter (fun t => s * t ∈ apS X Y q x),
          ((((muLe R * muLe R) * zR) t : ℝ) : ℂ) * eC (θ * ((s * t : ℕ) : ℝ))‖ ≤
      ∑ s ∈ Icc 1 N, |sqLe R s| * f s :=
    sum_le_sum fun s hs => mul_le_mul_of_nonneg_left
      (typeI_liou_inner hX hXY hq hx (mem_Icc.1 hs).1 hRN θ) (abs_nonneg _)
  refine le_trans h1 (le_trans (sum_sqLe_le R N f hf0) ?_)
  -- each square factor `d²`
  have hd : ∀ d ∈ Icc 1 (Nat.sqrt R), f (d * d) ≤
      2 * (Real.sqrt (A * S) / d + Real.sqrt (B * S)) := by
    intro d hd
    have hd1 : 1 ≤ d := (mem_Icc.1 hd).1
    have hdR : d * d ≤ R := Nat.le_sqrt.1 (mem_Icc.1 hd).2
    have hdd : 1 ≤ d * d := Nat.mul_pos hd1 hd1
    have hM : d * d * (R * R) ≤ R * (R * R) := Nat.mul_le_mul_right _ hdR
    have hc := tau_typeI_s ((q : ℝ) * θ) a₀ v hv hcop happ Yq hYq0 hdd hM
    have hdr : (0 : ℝ) < d := by exact_mod_cast hd1
    have e1 : (Yq / ((d * d : ℕ) : ℝ) * (2 * ((Nat.log 2 (R * R) : ℝ) + 1) * Hs (2 * (R * R)) ^ 3) +
        3 * ((R * R : ℕ) * Hs (R * R) ^ 3)) * S = A * S / ((d : ℝ) * d) + B * S := by
      rw [hA, hB]; push_cast; field_simp
    have e2 : Real.sqrt (A * S / ((d : ℝ) * d)) = Real.sqrt (A * S) / d := by
      rw [Real.sqrt_div' _ (by positivity), Real.sqrt_mul_self hdr.le]
    have hc' : ∑ k ∈ Icc 1 (R * R), (k.divisors.card : ℝ) * Gr Yq ((q : ℝ) * θ) (d * d * k) ≤
        Real.sqrt (A * S) / d + Real.sqrt (B * S) := by
      refine le_trans hc ?_
      rw [e1, ← e2]
      exact sqrt_add_le' (by positivity) (by positivity)
    simp only [hf]
    linarith
  refine le_trans (sum_le_sum hd) ?_
  rw [← mul_sum, sum_add_distrib, sum_const, Nat.card_Icc, nsmul_eq_mul]
  have hH : ∑ d ∈ Icc 1 (Nat.sqrt R), Real.sqrt (A * S) / d = Real.sqrt (A * S) * Hs (Nat.sqrt R) := by
    unfold Hs; rw [mul_sum]; refine sum_congr rfl fun d _ => by ring
  rw [hH]
  have hHs : Hs (Nat.sqrt R) ≤ Hs R := Hs_mono (Nat.sqrt_le_self R)
  have hHs0 := H1ADivisor.Hs_nonneg (Nat.sqrt R)
  have hT : Real.sqrt ((A + R * B) * S) = Real.sqrt ((Yq * (2 * ((Nat.log 2 (R * R) : ℝ) + 1) *
          Hs (2 * (R * R)) ^ 3) + 3 * (R * ((R * R : ℕ) * Hs (R * R) ^ 3))) * S) := by
    congr 1; rw [hA, hB]; ring
  rw [← hT]
  have hAS : Real.sqrt (A * S) ≤ Real.sqrt ((A + R * B) * S) :=
    Real.sqrt_le_sqrt (by have : (0 : ℝ) ≤ R * B := by positivity
                          nlinarith)
  have hBS : ((Nat.sqrt R + 1 - 1 : ℕ) : ℝ) * Real.sqrt (B * S) ≤ Real.sqrt ((A + R * B) * S) := by
    rw [show Nat.sqrt R + 1 - 1 = Nat.sqrt R by omega]
    have hsR : ((Nat.sqrt R : ℕ) : ℝ) ^ 2 ≤ R := by
      have := Nat.sqrt_le' R; exact_mod_cast this
    rw [← Real.sqrt_sq (show (0 : ℝ) ≤ Nat.sqrt R by positivity), ← Real.sqrt_mul (by positivity)]
    apply Real.sqrt_le_sqrt
    have : (Nat.sqrt R : ℝ) ^ 2 * (B * S) ≤ R * (B * S) :=
      mul_le_mul_of_nonneg_right hsR (by positivity)
    nlinarith
  have hq0 : 0 ≤ Real.sqrt ((A + R * B) * S) := Real.sqrt_nonneg _
  have hAS0 : 0 ≤ Real.sqrt (A * S) := Real.sqrt_nonneg _
  nlinarith [mul_le_mul hAS hHs hHs0 hq0]

/-! ## Type II -/

/-- **Type II for `λ`** (the proof of `typeII_total_mob` with `α = λ − sqLe R ⋆ μ_{≤R}`). -/
theorem typeII_total_liou {N X Y q x R : ℕ} (Γ : ℝ) (hΓ0 : 0 ≤ Γ)
    (hΓ : ∀ K : ℕ, R < K → K ≤ N → 4 * ((K : ℝ) * Hs K ^ 3) ≤ Γ * ((K : ℝ) * Real.log K ^ 2))
    (hN1 : 1 ≤ N) (hX : 1 ≤ X) (hNX : N ≤ 4 * X)
    (hXY : X + Y ≤ N) (hq : 1 ≤ q) (hx : Nat.Coprime x q) (θ : ℝ) (a₀ : ℤ) (v : ℕ) (hv : 2 ≤ v)
    (hcop : IsCoprime a₀ (v : ℤ)) (happ : |(q : ℝ) ^ 2 * θ - a₀ / v| ≤ 1 / (v : ℝ) ^ 2) :
    ‖∑ a ∈ Icc 1 N, (((liouR - sqLe R * muLe R) a : ℝ) : ℂ) *
        ∑ b ∈ (Icc 1 N).filter (fun b => a * b ∈ apS X Y q x),
          (((muGt R * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) b : ℝ) : ℂ) *
            eC (θ * ((a * b : ℕ) : ℝ))‖ ≤
      Real.sqrt Γ * ∑ j ∈ range (Nat.log 2 N + 1),
        (if R < 2 * 2 ^ j ∧ R < N / 2 ^ j then
          Real.sqrt (((N / 2 ^ j : ℕ) : ℝ) * Real.log ((N / 2 ^ j : ℕ) : ℝ) ^ 2 *
            (((2 * 2 ^ j : ℕ) : ℝ) * Hs (2 * 2 ^ j) ^ 3) * bracketII N Y q (2 ^ j) v)
        else 0) := by
  set α : ℕ → ℂ := fun a => (((liouR - sqLe R * muLe R) a : ℝ) : ℂ)
  set β : ℕ → ℂ := fun b =>
    (((muGt R * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) b : ℝ) : ℂ)
  have hinner : ∀ a ∈ Icc 1 N,
      ∑ b ∈ (Icc 1 N).filter (fun b => a * b ∈ apS X Y q x), β b * eC (θ * ((a * b : ℕ) : ℝ)) =
        ∑ b ∈ Icc 1 N, β b * Fs X Y q x θ (a * b) := by
    intro a _
    rw [sum_filter]
    refine sum_congr rfl fun b _ => ?_
    unfold Fs; split_ifs <;> simp
  rw [sum_congr rfl fun a ha => by rw [hinner a ha]]
  have hsplit : ∑ a ∈ Icc 1 N, α a * ∑ b ∈ Icc 1 N, β b * Fs X Y q x θ (a * b) =
      ∑ j ∈ range (Nat.log 2 N + 1), ∑ a ∈ Icc 1 N, α a *
        ∑ b ∈ H1AVinogradov.blk N j, β b * Fs X Y q x θ (a * b) := by
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [H1AVinogradov.sum_dyadic N (fun b => β b * Fs X Y q x θ (a * b)), mul_sum]
  rw [hsplit, mul_sum]
  simp_rw [mul_ite, mul_zero]
  refine le_trans (norm_sum_le _ _) (sum_le_sum fun j _ => ?_)
  set K := N / 2 ^ j
  set B := 2 ^ j
  have hB1 : 1 ≤ B := Nat.one_le_two_pow
  have hrestrict : ∑ a ∈ Icc 1 N, α a * ∑ b ∈ H1AVinogradov.blk N j, β b * Fs X Y q x θ (a * b) =
      ∑ a ∈ Icc 1 K, α a * ∑ b ∈ H1AVinogradov.blk N j, β b * Fs X Y q x θ (a * b) := by
    symm
    apply sum_subset
    · intro a ha; exact mem_Icc.mpr ⟨(mem_Icc.mp ha).1, le_trans (mem_Icc.mp ha).2 (Nat.div_le_self _ _)⟩
    · intro a haN haK
      have haK' : K < a := by
        by_contra h; push Not at h
        exact haK (mem_Icc.mpr ⟨(mem_Icc.mp haN).1, h⟩)
      refine mul_eq_zero_of_right _ (sum_eq_zero fun b hb => ?_)
      have hbB := (mem_Ico.mp (H1AVinogradov.blk_sub N j hb)).1
      unfold Fs
      rw [if_neg, mul_zero]
      intro hm
      have hm' := (mem_Ico.1 (mem_filter.1 hm).1).2
      have h2 : N < a * B := (Nat.div_lt_iff_lt_mul (by positivity)).mp haK'
      have : a * B ≤ a * b := Nat.mul_le_mul_left _ hbB
      omega
  rw [hrestrict]
  split_ifs with hcond
  swap
  · -- a vanishing block
    rw [not_and_or] at hcond
    rcases hcond with h | h
    · push Not at h
      rw [sum_eq_zero, norm_zero]
      intro a _
      refine mul_eq_zero_of_right _ (sum_eq_zero fun b hb => ?_)
      have hbB := (mem_Ico.mp (H1AVinogradov.blk_sub N j hb)).2
      simp only [β, H1AVinogradov.muGt_zeta_zero (show b ≤ R by omega)]; simp
    · push Not at h
      rw [sum_eq_zero, norm_zero]
      intro a ha
      have := (mem_Icc.1 ha).2
      simp only [α, liouMinus_eq_zero (show a ≤ R by omega)]; simp
  have hblock := typeII_block hN1 hX hNX hq hx hB1 (H1AVinogradov.blk N j)
    (H1AVinogradov.blk_sub N j) θ a₀ v hv hcop happ α β (K := K) (X := X) (Y := Y) (x := x)
  have hα : ∑ a ∈ Icc 1 K, ‖α a‖ ^ 2 ≤ Γ * ((K : ℝ) * Real.log K ^ 2) := by
    refine le_trans ?_ (hΓ K hcond.2 (Nat.div_le_self _ _))
    calc ∑ a ∈ Icc 1 K, ‖α a‖ ^ 2 ≤ ∑ a ∈ Icc 1 K, 4 * (a.divisors.card : ℝ) ^ 2 := by
          refine sum_le_sum fun a ha => ?_
          simp only [α]
          rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
          have h := abs_liouMinus_le R (mem_Icc.1 ha).1
          have h0 := abs_nonneg ((liouR - sqLe R * muLe R) a)
          nlinarith [sq_abs ((liouR - sqLe R * muLe R) a)]
      _ = 4 * ∑ a ∈ Icc 1 K, (a.divisors.card : ℝ) ^ 2 := by rw [mul_sum]
      _ ≤ 4 * ((K : ℝ) * Hs K ^ 3) := by gcongr; exact divisor_sq_sum K
  have hβpt : ∀ b, ‖β b‖ ^ 2 ≤ (b.divisors.card : ℝ) ^ 2 := by
    intro b
    simp only [β]
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have h := H1AVinogradov.abs_muGt_zeta_le R b
    have h0 := abs_nonneg ((muGt R * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) b)
    nlinarith [sq_abs ((muGt R * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) b)]
  have hβ : ∑ b ∈ H1AVinogradov.blk N j, ‖β b‖ ^ 2 ≤ ((2 * B : ℕ) : ℝ) * Hs (2 * B) ^ 3 := by
    calc ∑ b ∈ H1AVinogradov.blk N j, ‖β b‖ ^ 2
        ≤ ∑ b ∈ H1AVinogradov.blk N j, (b.divisors.card : ℝ) ^ 2 := sum_le_sum fun b _ => hβpt b
      _ ≤ ∑ b ∈ Icc 1 (2 * B), (b.divisors.card : ℝ) ^ 2 := by
          apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => sq_nonneg _)
          intro b hb
          have := mem_Ico.mp (H1AVinogradov.blk_sub N j hb)
          have h1 := (mem_Icc.mp (mem_filter.mp hb).1).1
          exact mem_Icc.mpr ⟨h1, by omega⟩
      _ ≤ _ := divisor_sq_sum _
  have hbr : 0 ≤ bracketII N Y q B v := by unfold bracketII Hv; positivity
  have hblock' : ‖∑ a ∈ Icc 1 K, α a * ∑ b ∈ H1AVinogradov.blk N j, β b * Fs X Y q x θ (a * b)‖ ^ 2 ≤
      (∑ a ∈ Icc 1 K, ‖α a‖ ^ 2) * (∑ b ∈ H1AVinogradov.blk N j, ‖β b‖ ^ 2) *
        bracketII N Y q B v := hblock
  rw [← Real.sqrt_mul hΓ0, ← Real.sqrt_sq (norm_nonneg _)]
  apply Real.sqrt_le_sqrt
  refine le_trans hblock' ?_
  calc (∑ a ∈ Icc 1 K, ‖α a‖ ^ 2) * (∑ b ∈ H1AVinogradov.blk N j, ‖β b‖ ^ 2) * bracketII N Y q B v
      ≤ (Γ * ((K : ℝ) * Real.log K ^ 2)) * (((2 * B : ℕ) : ℝ) * Hs (2 * B) ^ 3) *
          bracketII N Y q B v := by
        apply mul_le_mul_of_nonneg_right _ hbr
        exact mul_le_mul hα hβ (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    _ = _ := by ring


end

end SignedE

#print axioms SignedE.sq_term_le
#print axioms SignedE.typeI_liou_part
#print axioms SignedE.typeII_total_liou
