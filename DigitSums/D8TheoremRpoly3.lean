import DigitSums.D8TheoremRpoly2

/-!
# D8 §4: Theorem R^poly, the small frequencies — Lemma `lem:wg14-sup` (work package D8-R3)

Paper: `notes/round4-2026-11-25/papers-staging/D8-central-without-note/central_without_the_note.tex`,
Section `sec:few`, Lemma `lem:wg14-sup`.

The paper proves `sup_θ |ĝ(θ)| ≤ 2^{3/2} N ‖g‖_{U²[N]}` through `ĝ = ĝ * K`, Hölder in
`L⁴ × L^{4/3}` and `∫|K|^{4/3} ≤ 4N^{1/3}`. Here a discrete proof with a better constant:
`ĝ(θ)² = Σ_s G(s) e(sθ)` with `G(s) = Σ_{a+b=s} g(a) g(b)`, `s ∈ [2, 2N]`, so by Cauchy–Schwarz
`|ĝ(θ)|⁴ ≤ (2N-1) Σ_s |G(s)|²`, and `Σ_s |G(s)|² = ‖g‖⁴_{Ũ²(ℤ)}` (the Gowers sum, `U2pow4_eq`);
for `g = 1_{[1,N]}`, `1 ≤ Σ_s |G(s)|² ≤ N³`. Hence `|ĝ(θ)| ≤ 2^{1/4} N ‖g‖_{U²[N]}`
(`sup_le_U2`), and, expanding `H` on `ℤ/2^L`, the second statement (`sum_mul_le_U2`) with
`2^{1/4}` in place of `2^{3/2}`.

Also here: item 1(a), the Taylor remainder `|e(x) - Σ_{k<n} (2πix)^k/k!| ≤ (2π|x|)^n/n!`
(`norm_ee_sub_taylor`, by induction through the fundamental theorem of calculus), and the named
input `NoRealZeroSmallConductor` (item 5: no real zero in `(0,1)` for the real primitive
characters of conductor `1`, `4`, `8`; not in Mathlib).
-/

set_option autoImplicit false

namespace DigitSums.D8TheoremRpoly3

open Finset Real DigitSums
open DigitSums.D8TheoremRpoly (U2pow4 U2norm)

/-! ## Truncation and shifting -/

/-- `g = f 1_{[1,N]}`. -/
def gT (N : ℕ) (f : ℤ → ℂ) (x : ℤ) : ℂ := if 1 ≤ x ∧ x ≤ N then f x else 0

theorem gT_out {N : ℕ} {f : ℤ → ℂ} {x : ℤ} (h : x ∉ Icc (1 : ℤ) N) : gT N f x = 0 := by
  unfold gT; rw [if_neg]; simpa [mem_Icc] using h

/-- Reindexing a sum supported on a shifted copy of `I`. -/
theorem sum_shift {S I : Finset ℤ} (F : ℤ → ℂ) (c : ℤ) (hF : ∀ s ∈ S, s - c ∉ I → F s = 0)
    (hsub : ∀ d ∈ I, c + d ∈ S) : ∑ s ∈ S, F s = ∑ d ∈ I, F (c + d) := by
  have hmap : ∑ d ∈ I, F (c + d) = ∑ s ∈ I.map (addLeftEmbedding c), F s := by
    rw [sum_map]; rfl
  rw [hmap]
  symm
  apply sum_subset
  · intro s hs
    rw [mem_map] at hs
    obtain ⟨d, hd, rfl⟩ := hs
    exact hsub d hd
  · intro s hs hns
    apply hF s hs
    intro hI
    apply hns
    rw [mem_map]
    exact ⟨s - c, hI, by simp⟩

theorem U2pow4_unfold (N : ℕ) (f : ℤ → ℂ) :
    U2pow4 N f = ∑ x ∈ Icc (1 : ℤ) N, ∑ h₁ ∈ Icc (1 - (N : ℤ)) (N - 1),
      ∑ h₂ ∈ Icc (1 - (N : ℤ)) (N - 1),
        gT N f x * (starRingEnd ℂ) (gT N f (x + h₁)) * (starRingEnd ℂ) (gT N f (x + h₂)) *
          gT N f (x + h₁ + h₂) := rfl

/-- The Gowers sum as a sum over `x, c, d ∈ [1, N]`. -/
theorem U2pow4_xcd (N : ℕ) (f : ℤ → ℂ) :
    U2pow4 N f = ∑ x ∈ Icc (1 : ℤ) N, ∑ c ∈ Icc (1 : ℤ) N, ∑ d ∈ Icc (1 : ℤ) N,
      gT N f x * (starRingEnd ℂ) (gT N f c) * (starRingEnd ℂ) (gT N f d) *
        gT N f (c + d - x) := by
  rw [U2pow4_unfold]
  refine sum_congr rfl (fun x hx => ?_)
  have hx' := mem_Icc.1 hx
  -- inner sums
  have inner : ∀ h₁ : ℤ, ∑ h₂ ∈ Icc (1 - (N : ℤ)) (N - 1),
      gT N f x * (starRingEnd ℂ) (gT N f (x + h₁)) * (starRingEnd ℂ) (gT N f (x + h₂)) *
        gT N f (x + h₁ + h₂) =
      ∑ d ∈ Icc (1 : ℤ) N, gT N f x * (starRingEnd ℂ) (gT N f (x + h₁)) *
        (starRingEnd ℂ) (gT N f d) * gT N f (d + h₁) := by
    intro h₁
    rw [sum_shift (S := Icc (1 - (N : ℤ)) (N - 1)) (I := Icc (1 : ℤ) N) _ (-x)]
    · refine sum_congr rfl (fun d _ => ?_)
      congr 2 <;> ring_nf
    · intro s _ hs
      rw [show x + s = s - -x by ring, gT_out hs]; simp
    · intro d hd; have := mem_Icc.1 hd; rw [mem_Icc]; constructor <;> omega
  simp_rw [inner]
  rw [sum_shift (S := Icc (1 - (N : ℤ)) (N - 1)) (I := Icc (1 : ℤ) N) _ (-x)]
  · refine sum_congr rfl (fun c _ => sum_congr rfl (fun d _ => ?_))
    congr 2 <;> ring_nf
  · intro s _ hs
    refine sum_eq_zero (fun d _ => ?_)
    rw [show x + s = s - -x by ring, gT_out hs]; simp
  · intro d hd; have := mem_Icc.1 hd; rw [mem_Icc]; constructor <;> omega

/-- `G(s) = Σ_{a ∈ [1,N]} g(a) g(s - a)`. -/
def Gs (N : ℕ) (f : ℤ → ℂ) (s : ℤ) : ℂ := ∑ a ∈ Icc (1 : ℤ) N, gT N f a * gT N f (s - a)

/-- The range of `s`. -/
def Srange (N : ℕ) : Finset ℤ := Icc (2 : ℤ) (2 * N)

theorem shift_Srange {N : ℕ} (F : ℤ → ℂ) (a : ℤ) (ha : a ∈ Icc (1 : ℤ) N)
    (hF : ∀ s, s - a ∉ Icc (1 : ℤ) N → F s = 0) :
    ∑ s ∈ Srange N, F s = ∑ d ∈ Icc (1 : ℤ) N, F (a + d) := by
  apply sum_shift F a (fun s _ hs => hF s hs)
  intro d hd
  have := mem_Icc.1 hd; have := mem_Icc.1 ha
  unfold Srange; rw [mem_Icc]; constructor <;> omega

/-- **The Gowers sum is `Σ_s |G(s)|²`.** -/
theorem U2pow4_eq (N : ℕ) (f : ℤ → ℂ) :
    U2pow4 N f = ∑ s ∈ Srange N, Gs N f s * (starRingEnd ℂ) (Gs N f s) := by
  rw [U2pow4_xcd]
  unfold Gs
  simp_rw [map_sum, sum_mul, mul_sum]
  symm
  rw [sum_comm]
  refine sum_congr rfl (fun a ha => ?_)
  rw [sum_comm]
  refine sum_congr rfl (fun c hc => ?_)
  rw [shift_Srange _ c hc]
  · refine sum_congr rfl (fun d _ => ?_)
    rw [show c + d - c = d by ring, map_mul]
    ring
  · intro s hs
    rw [gT_out hs]; simp

theorem re_U2pow4 (N : ℕ) (f : ℤ → ℂ) :
    (U2pow4 N f).re = ∑ s ∈ Srange N, ‖Gs N f s‖ ^ 2 := by
  rw [U2pow4_eq, Complex.re_sum]
  refine sum_congr rfl (fun s _ => ?_)
  rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-- `ĝ(θ)² = Σ_s G(s) e(sθ)`. -/
theorem ghat_sq (N : ℕ) (f : ℤ → ℂ) (θ : ℝ) :
    (∑ a ∈ Icc (1 : ℤ) N, gT N f a * ee (θ * a)) ^ 2 =
      ∑ s ∈ Srange N, Gs N f s * ee (θ * s) := by
  rw [sq, sum_mul_sum]
  unfold Gs
  simp_rw [sum_mul]
  symm
  rw [sum_comm]
  refine sum_congr rfl (fun a ha => ?_)
  rw [shift_Srange _ a ha]
  · refine sum_congr rfl (fun d _ => ?_)
    rw [show a + d - a = d by ring]
    have : ee (θ * ((a + d : ℤ) : ℝ)) = ee (θ * a) * ee (θ * d) := by
      rw [← ee_add]; push_cast; ring_nf
    rw [this]; ring
  · intro s hs
    rw [gT_out hs]; simp

/-- **`|ĝ(θ)|⁴ ≤ (2N - 1) ‖g‖⁴_{Ũ²}`.** -/
theorem ghat_pow4_le (N : ℕ) (f : ℤ → ℂ) (θ : ℝ) :
    ‖∑ a ∈ Icc (1 : ℤ) N, gT N f a * ee (θ * a)‖ ^ 4 ≤ (Srange N).card * (U2pow4 N f).re := by
  have h1 : ‖∑ a ∈ Icc (1 : ℤ) N, gT N f a * ee (θ * a)‖ ^ 2 ≤ ∑ s ∈ Srange N, ‖Gs N f s‖ := by
    rw [← norm_pow, ghat_sq]
    refine (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl (fun s _ => ?_)))
    rw [norm_mul, norm_ee, mul_one]
  have h2 := sq_sum_le_card_mul_sum_sq (s := Srange N) (f := fun s => ‖Gs N f s‖)
  rw [re_U2pow4]
  have h0 : 0 ≤ ‖∑ a ∈ Icc (1 : ℤ) N, gT N f a * ee (θ * a)‖ ^ 2 := by positivity
  calc ‖∑ a ∈ Icc (1 : ℤ) N, gT N f a * ee (θ * a)‖ ^ 4
      = (‖∑ a ∈ Icc (1 : ℤ) N, gT N f a * ee (θ * a)‖ ^ 2) ^ 2 := by ring
    _ ≤ (∑ s ∈ Srange N, ‖Gs N f s‖) ^ 2 := pow_le_pow_left₀ h0 h1 2
    _ ≤ _ := h2

theorem card_Srange (N : ℕ) (hN : 1 ≤ N) : ((Srange N).card : ℝ) ≤ 2 * N := by
  unfold Srange
  rw [Int.card_Icc]
  have : (2 * (N : ℤ) + 1 - 2).toNat ≤ 2 * N := by omega
  exact_mod_cast this

/-! ## The norm of `1_{[1,N]}` -/

theorem norm_gT_one_le (N : ℕ) (x : ℤ) : ‖gT N (fun _ => 1) x‖ ≤ 1 := by
  unfold gT; split_ifs <;> simp

theorem norm_Gs_one_le (N : ℕ) (s : ℤ) : ‖Gs N (fun _ => 1) s‖ ≤ N := by
  unfold Gs
  refine (norm_sum_le _ _).trans ?_
  have : ∀ a ∈ Icc (1 : ℤ) N, ‖gT N (fun _ => 1) a * gT N (fun _ => 1) (s - a)‖ ≤ 1 := by
    intro a _
    rw [norm_mul]
    exact mul_le_one₀ (norm_gT_one_le N a) (norm_nonneg _) (norm_gT_one_le N _)
  refine (sum_le_sum this).trans ?_
  simp

theorem sum_norm_Gs_one_le (N : ℕ) : ∑ s ∈ Srange N, ‖Gs N (fun _ => 1) s‖ ≤ (N : ℝ) ^ 2 := by
  unfold Gs
  calc ∑ s ∈ Srange N, ‖∑ a ∈ Icc (1 : ℤ) N, gT N (fun _ => 1) a * gT N (fun _ => 1) (s - a)‖
      ≤ ∑ s ∈ Srange N, ∑ a ∈ Icc (1 : ℤ) N,
          ‖gT N (fun _ => 1) a‖ * ‖gT N (fun _ => 1) (s - a)‖ :=
        sum_le_sum (fun s _ => (norm_sum_le _ _).trans (le_of_eq (by simp_rw [norm_mul])))
    _ = ∑ a ∈ Icc (1 : ℤ) N, ∑ d ∈ Icc (1 : ℤ) N,
          ‖gT N (fun _ => 1) a‖ * ‖gT N (fun _ => 1) d‖ := by
        rw [sum_comm]
        refine sum_congr rfl (fun a ha => ?_)
        have := sum_shift (S := Srange N) (I := Icc (1 : ℤ) N)
          (fun s => ((‖gT N (fun _ => 1) a‖ * ‖gT N (fun _ => 1) (s - a)‖ : ℝ) : ℂ)) a
          (fun s _ hs => by simp [gT_out hs])
          (fun d hd => by
            have := mem_Icc.1 hd; have := mem_Icc.1 ha
            unfold Srange; rw [mem_Icc]; constructor <;> omega)
        simp only [add_sub_cancel_left] at this
        exact_mod_cast this
    _ ≤ ∑ _a ∈ Icc (1 : ℤ) N, ∑ _d ∈ Icc (1 : ℤ) N, (1 : ℝ) :=
        sum_le_sum (fun a _ => sum_le_sum (fun d _ =>
          mul_le_one₀ (norm_gT_one_le N a) (norm_nonneg _) (norm_gT_one_le N d)))
    _ = (N : ℝ) ^ 2 := by simp; ring

theorem U2pow4_one_le (N : ℕ) : (U2pow4 N (fun _ => 1)).re ≤ (N : ℝ) ^ 3 := by
  rw [re_U2pow4]
  calc ∑ s ∈ Srange N, ‖Gs N (fun _ => 1) s‖ ^ 2
      ≤ ∑ s ∈ Srange N, (N : ℝ) * ‖Gs N (fun _ => 1) s‖ :=
        sum_le_sum (fun s _ => by
          rw [sq]; exact mul_le_mul_of_nonneg_right (norm_Gs_one_le N s) (norm_nonneg _))
    _ = N * ∑ s ∈ Srange N, ‖Gs N (fun _ => 1) s‖ := by rw [mul_sum]
    _ ≤ N * (N : ℝ) ^ 2 := mul_le_mul_of_nonneg_left (sum_norm_Gs_one_le N) (by positivity)
    _ = (N : ℝ) ^ 3 := by ring

theorem one_le_U2pow4_one (N : ℕ) (hN : 1 ≤ N) : 1 ≤ (U2pow4 N (fun _ => 1)).re := by
  rw [re_U2pow4]
  have h2 : (2 : ℤ) ∈ Srange N := by unfold Srange; rw [mem_Icc]; constructor <;> omega
  have hG : Gs N (fun _ => 1) 2 = 1 := by
    unfold Gs
    rw [sum_eq_single (1 : ℤ)]
    · rw [show (2 : ℤ) - 1 = 1 by norm_num]
      unfold gT; rw [if_pos ⟨le_rfl, by exact_mod_cast hN⟩]; simp
    · intro b hb hb1
      have := mem_Icc.1 hb
      rw [gT_out (x := 2 - b) (by rw [mem_Icc]; omega)]; simp
    · intro h; exact absurd (by rw [mem_Icc]; constructor <;> omega) h
  have := single_le_sum (f := fun s => ‖Gs N (fun _ => 1) s‖ ^ 2)
    (fun s _ => by positivity) h2
  simp only [hG, norm_one, one_pow] at this
  exact this

/-! ## Lemma `lem:wg14-sup` -/

/-- **Lemma `lem:wg14-sup`, first statement** (with `2^{1/4}` in place of `2^{3/2}`): for
`g` supported on `[1, N]`, `sup_θ |ĝ(θ)| ≤ 2^{1/4} N ‖g‖_{U²[N]}`. -/
theorem sup_le_U2 (N : ℕ) (hN : 1 ≤ N) (f : ℤ → ℂ) (θ : ℝ) :
    ‖∑ a ∈ Icc (1 : ℤ) N, gT N f a * ee (θ * a)‖ ≤ 2 ^ ((1 : ℝ) / 4) * N * U2norm N f := by
  have hA : 0 ≤ (U2pow4 N f).re := by rw [re_U2pow4]; positivity
  set A := (U2pow4 N f).re
  set B := (U2pow4 N (fun _ => 1)).re
  have hB1 : 1 ≤ B := one_le_U2pow4_one N hN
  have hB3 : B ≤ (N : ℝ) ^ 3 := U2pow4_one_le N
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  set U := U2norm N f with hU
  have hU0 : 0 ≤ U := by
    rw [hU]; unfold U2norm
    exact div_nonneg (Real.rpow_nonneg hA _) (Real.rpow_nonneg (by linarith) _)
  -- A = U⁴ B
  have hA4 : A = U ^ 4 * B := by
    rw [hU]; unfold U2norm
    rw [div_pow, ← Real.rpow_natCast, ← Real.rpow_natCast (B ^ _),
      ← Real.rpow_mul hA, ← Real.rpow_mul (by linarith)]
    norm_num
    field_simp
  have h4 := ghat_pow4_le N f θ
  have hc := card_Srange N hN
  set X := ‖∑ a ∈ Icc (1 : ℤ) N, gT N f a * ee (θ * a)‖
  have hX : X ^ 4 ≤ 2 * (N : ℝ) ^ 4 * U ^ 4 := by
    calc X ^ 4 ≤ (Srange N).card * A := h4
      _ ≤ (2 * N) * (U ^ 4 * (N : ℝ) ^ 3) := by
          rw [hA4]
          exact mul_le_mul hc (mul_le_mul_of_nonneg_left hB3 (by positivity))
            (by positivity) (by positivity)
      _ = 2 * (N : ℝ) ^ 4 * U ^ 4 := by ring
  have h24 : ((2 : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 = 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have hR : (2 ^ ((1 : ℝ) / 4) * N * U) ^ 4 = 2 * (N : ℝ) ^ 4 * U ^ 4 := by
    rw [mul_pow, mul_pow, h24]
  have hR0 : 0 ≤ 2 ^ ((1 : ℝ) / 4) * (N : ℝ) * U := by positivity
  rw [← hR] at hX
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) hR0 (by norm_num : (4 : ℕ) ≠ 0)).1 hX

/-- The sum over `ℕ`-indices `1 ≤ m ≤ N` equals the truncated sum over `ℤ`. -/
theorem sum_nat_eq_int (N : ℕ) (f : ℤ → ℂ) (θ : ℝ) :
    ∑ m ∈ Icc 1 N, f m * ee (θ * m) = ∑ a ∈ Icc (1 : ℤ) N, gT N f a * ee (θ * a) := by
  refine sum_nbij' (fun m : ℕ => (m : ℤ)) (fun a : ℤ => a.toNat) ?_ ?_ ?_ ?_ ?_
  · intro m hm; have := mem_Icc.1 hm; rw [mem_Icc]; constructor <;> omega
  · intro a ha; have := mem_Icc.1 ha; rw [mem_Icc]; constructor <;> omega
  · intro m _; simp
  · intro a ha; have := mem_Icc.1 ha; omega
  · intro m hm
    have := mem_Icc.1 hm
    unfold gT; rw [if_pos (by constructor <;> omega)]; push_cast; rfl

/-- **Lemma `lem:wg14-sup`, second statement** (with `2^{1/4}` in place of `2^{3/2}`): for
`N < 2^L` and every `H` on `ℤ/2^L`,
`|Σ_{m ≤ N} f(m) H(m)| ≤ 2^{1/4} N ‖H‖_A ‖f‖_{U²[N]}`. -/
theorem sum_mul_le_U2 (N L : ℕ) (hN : 1 ≤ N) (hNL : N < 2 ^ L) (f : ℤ → ℂ) (H : ℕ → ℂ) :
    ‖∑ m ∈ Icc 1 N, f m * H m‖ ≤
      2 ^ ((1 : ℝ) / 4) * N * D8Analytic5.W (2 ^ L) H * U2norm N f := by
  have hP : 1 ≤ 2 ^ L := Nat.one_le_two_pow
  set c := D8Analytic5.coef (2 ^ L) H
  have hexp : ∑ m ∈ Icc 1 N, f m * H m =
      ∑ h ∈ range (2 ^ L), c h * ∑ m ∈ Icc 1 N, f m * ee (((h : ℝ) / 2 ^ L) * m) := by
    have : ∀ m ∈ Icc 1 N, f m * H m =
        ∑ h ∈ range (2 ^ L), c h * (f m * ee (((h : ℝ) / 2 ^ L) * m)) := by
      intro m hm
      have hm' := mem_Icc.1 hm
      rw [← D8Analytic5.inversion (2 ^ L) hP H m (by omega), mul_sum]
      refine sum_congr rfl (fun h _ => ?_)
      have : DigitSums.ClassicalIneq.eC ((h : ℝ) * m / ((2 ^ L : ℕ) : ℝ)) =
          ee ((h : ℝ) / 2 ^ L * m) := by
        unfold DigitSums.ClassicalIneq.eC ee; push_cast; ring_nf
      rw [this]; ring
    rw [sum_congr rfl this, sum_comm]
    exact sum_congr rfl (fun h _ => by rw [mul_sum])
  rw [hexp]
  refine (norm_sum_le _ _).trans ?_
  unfold D8Analytic5.W
  rw [mul_sum, sum_mul]
  refine sum_le_sum (fun h _ => ?_)
  rw [norm_mul]
  have hs := sup_le_U2 N hN f ((h : ℝ) / 2 ^ L)
  rw [← sum_nat_eq_int N f ((h : ℝ) / 2 ^ L)] at hs
  calc ‖c h‖ * ‖∑ m ∈ Icc 1 N, f m * ee (((h : ℝ) / 2 ^ L) * m)‖
      ≤ ‖c h‖ * (2 ^ ((1 : ℝ) / 4) * N * U2norm N f) :=
          mul_le_mul_of_nonneg_left hs (norm_nonneg _)
    _ = 2 ^ ((1 : ℝ) / 4) * N * ‖c h‖ * U2norm N f := by ring

/-! ## Item 1(a): the Taylor remainder of `e(x)` -/

/-- `R_n(y) = e^{iy} - Σ_{k<n} (iy)^k/k!`. -/
noncomputable def Rexp (n : ℕ) (y : ℝ) : ℂ :=
  Complex.exp (Complex.I * y) - ∑ k ∈ range n, (Complex.I * y) ^ k / k.factorial

theorem hasDerivAt_R (n : ℕ) (y : ℝ) : HasDerivAt (Rexp (n + 1)) (Complex.I * Rexp n y) y := by
  unfold Rexp
  have h1 : HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * t))
      (Complex.exp (Complex.I * y) * Complex.I) y := by
    have := ((hasDerivAt_id (y : ℝ)).ofReal_comp).const_mul Complex.I
    simpa using (this.cexp)
  have h2 : ∀ k : ℕ, HasDerivAt (fun t : ℝ => (Complex.I * t) ^ (k + 1) / ((k + 1).factorial : ℂ))
      (Complex.I * ((Complex.I * y) ^ k / k.factorial)) y := by
    intro k
    have hl : HasDerivAt (fun t : ℝ => Complex.I * (t : ℂ)) Complex.I y := by
      simpa using ((hasDerivAt_id (y : ℝ)).ofReal_comp).const_mul Complex.I
    have := (hl.pow (k + 1)).div_const ((k + 1).factorial : ℂ)
    convert this using 1
    rw [Nat.factorial_succ]; push_cast
    field_simp
  have hsum : HasDerivAt (fun t : ℝ => ∑ k ∈ range (n + 1), (Complex.I * t) ^ k / k.factorial)
      (Complex.I * ∑ k ∈ range n, (Complex.I * y) ^ k / k.factorial) y := by
    have e : (fun t : ℝ => ∑ k ∈ range (n + 1), (Complex.I * t) ^ k / k.factorial) =
        fun t : ℝ => 1 + ∑ k ∈ range n, (Complex.I * t) ^ (k + 1) / ((k + 1).factorial : ℂ) := by
      funext t; rw [sum_range_succ']; simp; ring
    rw [e, mul_sum]
    have := (HasDerivAt.sum (u := range n) (fun k _ => h2 k)).const_add 1
    convert this using 1
    funext t; simp
  convert h1.sub hsum using 1
  ring

theorem R_succ_zero (n : ℕ) : Rexp (n + 1) 0 = 0 := by
  unfold Rexp; rw [sum_range_succ']; simp

theorem norm_R_neg (n : ℕ) (y : ℝ) : ‖Rexp n (-y)‖ = ‖Rexp n y‖ := by
  have : Rexp n (-y) = (starRingEnd ℂ) (Rexp n y) := by
    unfold Rexp
    rw [map_sub, map_sum, ← Complex.exp_conj]
    congr 1
    · congr 1; simp [Complex.conj_ofReal]
    · refine sum_congr rfl (fun k _ => ?_)
      simp [map_div₀, Complex.conj_ofReal, map_pow]
  rw [this, Complex.norm_conj]

theorem norm_R_le_nonneg : ∀ (n : ℕ) (y : ℝ), 0 ≤ y → ‖Rexp n y‖ ≤ y ^ n / n.factorial
  | 0, y, _ => by
    unfold Rexp; simp [Complex.norm_exp_ofReal_mul_I, mul_comm Complex.I]
  | n + 1, y, hy => by
    have hint : ∀ t, Rexp (n + 1) t = ∫ s in (0 : ℝ)..t, Complex.I * Rexp n s := by
      intro t
      have hcont : Continuous (Rexp n) := by unfold Rexp; fun_prop
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hasDerivAt_R n s)
        ((continuous_const.mul hcont).intervalIntegrable _ _), R_succ_zero, sub_zero]
    rw [hint]
    have hb : ∀ s ∈ Set.Ioc (0 : ℝ) y, ‖Complex.I * Rexp n s‖ ≤ s ^ n / n.factorial := by
      intro s hs
      rw [norm_mul, Complex.norm_I, one_mul]
      exact norm_R_le_nonneg n s hs.1.le
    have := intervalIntegral.norm_integral_le_of_norm_le (μ := MeasureTheory.volume) hy
      (Filter.Eventually.of_forall (fun s hs => hb s hs))
      ((continuous_pow n).div_const _ |>.intervalIntegrable _ _)
    refine this.trans (le_of_eq ?_)
    rw [intervalIntegral.integral_div, integral_pow, Nat.factorial_succ]
    push_cast
    field_simp
    ring

/-- `|e^{iy} - Σ_{k<n} (iy)^k/k!| ≤ |y|^n/n!`. -/
theorem norm_R_le (n : ℕ) (y : ℝ) : ‖Rexp n y‖ ≤ |y| ^ n / n.factorial := by
  rcases le_total 0 y with hy | hy
  · rw [abs_of_nonneg hy]; exact norm_R_le_nonneg n y hy
  · rw [← norm_R_neg, abs_of_nonpos hy]; exact norm_R_le_nonneg n (-y) (by linarith)


/-- **The Taylor remainder** used in the proof of `thm:wg14-poly` ("`|ρ_K(x)| ≤ (2π|x|)^{2K}/(2K)!`"):
for every `n`, `|e(x) - Σ_{k<n} (2πix)^k/k!| ≤ (2π|x|)^n/n!`. -/
theorem norm_ee_sub_taylor (n : ℕ) (x : ℝ) :
    ‖ee x - ∑ k ∈ range n, (2 * Real.pi * Complex.I * x) ^ k / k.factorial‖ ≤
      (2 * Real.pi * |x|) ^ n / n.factorial := by
  have h := norm_R_le n (2 * Real.pi * x)
  have e1 : ee x - ∑ k ∈ range n, (2 * Real.pi * Complex.I * x) ^ k / k.factorial =
      Rexp n (2 * Real.pi * x) := by
    unfold Rexp ee; push_cast; congr 1
    · congr 1; ring
    · refine sum_congr rfl (fun k _ => ?_); congr 2; ring
  rw [e1]
  refine h.trans (le_of_eq ?_)
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]

/-! ## Item 5 (input): no real zero for the real characters of conductor `1`, `4`, `8` -/

/-- **No real zero in `(0, 1)` for the real primitive characters of conductor `1`, `4`, `8`**
(used in the proof of `thm:wg14-poly` for the Siegel term, "shown in Section `sec:fr-inputs`" of
Paper III). Classical: `ζ(σ) < 0` for `0 < σ < 1` (`(1 - 2^{1-σ}) ζ(σ) = Σ (-1)^{n-1} n^{-σ} > 0`,
[Titchmarsh, §2.12]), and `L(σ, χ) > 0` for the real characters modulo `4` and `8` (their
Dirichlet series are alternating-type sums with positive value for `σ > 0`; [Davenport, Ch. 1, 4]).
Mathlib's `LFunction` is the analytic continuation, and Mathlib has no result identifying it with
the conditionally convergent series on `(0, 1)` or excluding real zeros there, so this is taken as a
named input. -/
def NoRealZeroSmallConductor : Prop :=
  ∀ q : ℕ, (q = 1 ∨ q = 4 ∨ q = 8) → ∀ [NeZero q], ∀ χ : DirichletCharacter ℂ q,
    χ.IsPrimitive → (∀ a : ZMod q, (χ a).im = 0) →
    ∀ β : ℝ, 0 < β → β < 1 → DirichletCharacter.LFunction χ (β : ℂ) ≠ 0

end DigitSums.D8TheoremRpoly3

#print axioms DigitSums.D8TheoremRpoly3.U2pow4_eq
#print axioms DigitSums.D8TheoremRpoly3.sup_le_U2
#print axioms DigitSums.D8TheoremRpoly3.sum_mul_le_U2
#print axioms DigitSums.D8TheoremRpoly3.norm_ee_sub_taylor
