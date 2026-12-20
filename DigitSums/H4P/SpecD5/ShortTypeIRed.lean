import DigitSums.H4P.SpecD5.Window
import DigitSums.H4P.SpecD5.WindowSup

/-!
# H4P.SpecD5.ShortTypeIRed — `thm:short-typeI` from `thm:window-autocorr`

Paper 4 v8, App. L, proof of `thm:short-typeI` (l.1571–1584): block decomposition of `[0, ⌈H⌉)`
into blocks of length `H' = min(⌈H⌉, ⌊X^{δ₁^*}⌋)`, expansion of the square in each block, and the
autocorrelation bound at shifts `1 ≤ r < H'`. (We use Cauchy–Schwarz over the blocks where the
paper uses Minkowski; the constant changes, not the statement.)
-/

open Finset

namespace H4P.SpecD5.ShortTypeIRed

open H4P.SpecHL H4P.SpecD5

lemma norm_e (t : ℝ) : ‖e t‖ = 1 := by
  unfold e
  rw [show (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

lemma norm_gDig (b : ℕ) (γ : ℝ) (n : ℤ) : ‖gDig b γ n‖ = 1 := norm_e _

/-- Reindexing an average over `[lo, hi)` by a shift `s`. -/
lemma shift_avg (lo hi s : ℤ) (f : ℤ → ℂ) :
    ∑ x ∈ Ico lo hi, f (x + s) = ∑ y ∈ Ico (lo + s) (hi + s), f y := by
  rw [← Finset.map_add_right_Ico lo hi s, Finset.sum_map]
  rfl

lemma card_shift (lo hi s : ℤ) : (Ico (lo + s) (hi + s)).card = (Ico lo hi).card := by
  rw [← Finset.map_add_right_Ico lo hi s, Finset.card_map]

/-- Column `h` of a block: `z_h(x) = g(Q(x + a + h)) e(θ(a + h))`. -/
noncomputable def zf (b : ℕ) (γ : ℝ) (A B C : ℤ) (a : ℕ) (θ : ℝ) (h : ℕ) (x : ℤ) : ℂ :=
  gDig b γ (quadZ A B C (x + (a + h : ℕ))) * e (θ * (a + h : ℕ))

/-- Column correlation `T(h₁,h₂) = |I₀|⁻¹ ∑_{x∈I₀} z_{h₁}(x) \overline{z_{h₂}(x)}`. -/
noncomputable def Tf (b : ℕ) (γ : ℝ) (A B C lo hi : ℤ) (a : ℕ) (θ : ℝ) (h₁ h₂ : ℕ) : ℂ :=
  (1 / ((Ico lo hi).card : ℂ)) * ∑ x ∈ Ico lo hi,
    zf b γ A B C a θ h₁ x * (starRingEnd ℂ) (zf b γ A B C a θ h₂ x)

lemma norm_zf (b : ℕ) (γ : ℝ) (A B C : ℤ) (a : ℕ) (θ : ℝ) (h : ℕ) (x : ℤ) :
    ‖zf b γ A B C a θ h x‖ = 1 := by
  rw [zf, norm_mul, norm_gDig, norm_e, mul_one]

lemma Tf_diag (b : ℕ) (γ : ℝ) (A B C lo hi : ℤ) (a : ℕ) (θ : ℝ) (h : ℕ)
    (hcard : 0 < (Ico lo hi).card) : Tf b γ A B C lo hi a θ h h = 1 := by
  have h1 : ∀ x ∈ Ico lo hi, zf b γ A B C a θ h x * (starRingEnd ℂ) (zf b γ A B C a θ h x) = 1 := by
    intro x _
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_zf]; norm_num
  rw [Tf, Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
  have : ((Ico lo hi).card : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hcard)
  field_simp

lemma Tf_symm (b : ℕ) (γ : ℝ) (A B C lo hi : ℤ) (a : ℕ) (θ : ℝ) (h₁ h₂ : ℕ) :
    Tf b γ A B C lo hi a θ h₁ h₂ = (starRingEnd ℂ) (Tf b γ A B C lo hi a θ h₂ h₁) := by
  simp only [Tf, map_mul, map_sum, map_div₀, map_one, map_natCast, Complex.conj_conj]
  exact congrArg _ (Finset.sum_congr rfl (fun x _ => mul_comm _ _))

lemma Tf_off (b : ℕ) (γ : ℝ) (A B C lo hi : ℤ) (a : ℕ) (θ : ℝ) (k₁ k₂ : ℕ) :
    ‖Tf b γ A B C lo hi a θ k₁ k₂‖ =
      ‖autoCorr b γ A B C ((k₁ : ℤ) - k₂) (lo + (a + k₂ : ℕ)) (hi + (a + k₂ : ℕ))‖ := by
  have hfac : ∀ x, zf b γ A B C a θ k₁ x * (starRingEnd ℂ) (zf b γ A B C a θ k₂ x) =
      (e (θ * (a + k₁ : ℕ)) * (starRingEnd ℂ) (e (θ * (a + k₂ : ℕ)))) *
        (gDig b γ (quadZ A B C ((x + (a + k₂ : ℕ)) + ((k₁ : ℤ) - k₂))) *
          (starRingEnd ℂ) (gDig b γ (quadZ A B C (x + (a + k₂ : ℕ))))) := by
    intro x
    rw [zf, zf, map_mul]
    have : (x + ((a + k₂ : ℕ) : ℤ)) + ((k₁ : ℤ) - k₂) = x + ((a + k₁ : ℕ) : ℤ) := by
      push_cast; ring
    rw [this]; ring
  rw [Tf, Finset.sum_congr rfl (fun x _ => hfac x), ← Finset.mul_sum,
    shift_avg lo hi ((a + k₂ : ℕ) : ℤ)
      (fun y => gDig b γ (quadZ A B C (y + ((k₁ : ℤ) - k₂))) *
        (starRingEnd ℂ) (gDig b γ (quadZ A B C y)))]
  rw [autoCorr, card_shift, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_conj, norm_e,
    norm_e, one_mul, one_mul]

/-- One block: `|I₀|⁻¹ ∑_{x∈I₀} |∑_{h<M} g(Q(x+a+h)) e(θ(a+h))|² ≤ M + M² ε`, given the
autocorrelation bound `ε` on the shifted intervals `I₀ + a + h₂` at shifts `h₁ - h₂`. -/
lemma block_bound (b : ℕ) (γ : ℝ) (A B C lo hi : ℤ) (a M : ℕ) (θ ε : ℝ)
    (hcard : 0 < (Ico lo hi).card)
    (hauto : ∀ h₁ h₂ : ℕ, h₂ < h₁ → h₁ < M →
      ‖autoCorr b γ A B C ((h₁ : ℤ) - h₂) (lo + (a + h₂ : ℕ)) (hi + (a + h₂ : ℕ))‖ ≤ ε)
    (hε : 0 ≤ ε) :
    (1 / ((Ico lo hi).card : ℝ)) * ∑ x ∈ Ico lo hi,
        ‖∑ h ∈ range M, zf b γ A B C a θ h x‖ ^ 2 ≤ M + M ^ 2 * ε := by
  have hT_le : ∀ h₁ ∈ range M, ∀ h₂ ∈ range M,
      ‖Tf b γ A B C lo hi a θ h₁ h₂‖ ≤ (if h₁ = h₂ then 1 else 0) + ε := by
    intro h₁ hh₁ h₂ hh₂
    rcases lt_trichotomy h₁ h₂ with h | h | h
    · rw [Tf_symm, Complex.norm_conj, Tf_off, if_neg (ne_of_lt h), zero_add]
      exact hauto h₂ h₁ h (mem_range.1 hh₂)
    · subst h
      rw [if_pos rfl, Tf_diag _ _ _ _ _ _ _ _ _ _ hcard, norm_one]; linarith
    · rw [Tf_off, if_neg (ne_of_gt h), zero_add]
      exact hauto h₁ h₂ h (mem_range.1 hh₁)
  have hsq : ∀ x, (‖∑ h ∈ range M, zf b γ A B C a θ h x‖ ^ 2 : ℝ) =
      (∑ h₁ ∈ range M, ∑ h₂ ∈ range M,
        zf b γ A B C a θ h₁ x * (starRingEnd ℂ) (zf b γ A B C a θ h₂ x)).re := by
    intro x
    rw [← Finset.sum_mul_sum, ← map_sum, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    norm_cast
  have hre : (1 / ((Ico lo hi).card : ℝ)) * ∑ x ∈ Ico lo hi,
        ‖∑ h ∈ range M, zf b γ A B C a θ h x‖ ^ 2 =
      (∑ h₁ ∈ range M, ∑ h₂ ∈ range M, Tf b γ A B C lo hi a θ h₁ h₂).re := by
    have hTre : ∀ h₁ h₂, (Tf b γ A B C lo hi a θ h₁ h₂).re = (1 / ((Ico lo hi).card : ℝ)) *
        ∑ x ∈ Ico lo hi, (zf b γ A B C a θ h₁ x * (starRingEnd ℂ) (zf b γ A B C a θ h₂ x)).re := by
      intro h₁ h₂
      rw [Tf, show (1 / ((Ico lo hi).card : ℂ)) = (((1 / ((Ico lo hi).card : ℝ)) : ℝ) : ℂ) by
        push_cast; ring, Complex.re_ofReal_mul, Complex.re_sum]
    simp only [hsq, Complex.re_sum, hTre, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun h₁ _ => ?_)
    rw [Finset.sum_comm]
  have hcount : ∀ h₁ ∈ range M,
      ∑ h₂ ∈ range M, ((if h₁ = h₂ then (1 : ℝ) else 0) + ε) = 1 + M * ε := by
    intro h₁ hh
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq, if_pos hh, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
  calc (1 / ((Ico lo hi).card : ℝ)) * ∑ x ∈ Ico lo hi, ‖∑ h ∈ range M, zf b γ A B C a θ h x‖ ^ 2
      = (∑ h₁ ∈ range M, ∑ h₂ ∈ range M, Tf b γ A B C lo hi a θ h₁ h₂).re := hre
    _ ≤ ‖∑ h₁ ∈ range M, ∑ h₂ ∈ range M, Tf b γ A B C lo hi a θ h₁ h₂‖ := Complex.re_le_norm _
    _ ≤ ∑ h₁ ∈ range M, ∑ h₂ ∈ range M, ‖Tf b γ A B C lo hi a θ h₁ h₂‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum (fun h₁ _ => norm_sum_le _ _))
    _ ≤ ∑ h₁ ∈ range M, ∑ h₂ ∈ range M, ((if h₁ = h₂ then (1 : ℝ) else 0) + ε) :=
        Finset.sum_le_sum (fun h₁ hh₁ => Finset.sum_le_sum (fun h₂ hh₂ => hT_le h₁ hh₁ h₂ hh₂))
    _ = M + M ^ 2 * ε := by
        rw [Finset.sum_congr rfl hcount, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring

/-! ### Assembly -/

lemma sum_blocks (f : ℕ → ℂ) (Hp K R : ℕ) :
    ∑ h ∈ range (Hp * K + R), f h =
      ∑ j ∈ range K, ∑ h ∈ range Hp, f (j * Hp + h) + ∑ h ∈ range R, f (K * Hp + h) := by
  rw [Finset.sum_range_add]
  congr 1
  · induction K with
    | zero => simp
    | succ K ih =>
      rw [show Hp * (K + 1) = Hp * K + Hp by ring, Finset.sum_range_add, ih,
        Finset.sum_range_succ]
      congr 1
      refine Finset.sum_congr rfl (fun h _ => ?_)
      congr 1; ring
  · refine Finset.sum_congr rfl (fun h _ => ?_)
    congr 1; ring

lemma norm_sum_sq_le {ι : Type*} (s : Finset ι) (v : ι → ℂ) :
    ‖∑ j ∈ s, v j‖ ^ 2 ≤ s.card * ∑ j ∈ s, ‖v j‖ ^ 2 := by
  have h1 : ‖∑ j ∈ s, v j‖ ≤ ∑ j ∈ s, ‖v j‖ := norm_sum_le _ _
  have h2 := sq_sum_le_card_mul_sum_sq (s := s) (f := fun j => ‖v j‖)
  calc ‖∑ j ∈ s, v j‖ ^ 2 ≤ (∑ j ∈ s, ‖v j‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ _ := h2

lemma floor_ge_half (y : ℝ) (hy : 1 ≤ y) : y / 2 ≤ (⌊y⌋₊ : ℝ) := by
  have h1 := Nat.lt_floor_add_one y
  have h2 : (1 : ℝ) ≤ ⌊y⌋₊ := by exact_mod_cast Nat.one_le_floor_iff y |>.2 hy
  linarith

lemma delta1Star_nonneg (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) : 0 ≤ delta1Star b γ := by
  unfold delta1Star sigmaStar
  have hr := H4P.SpecD5.WindowSup.rhoStar_ge b hb γ
  have hr1 := H4P.SpecD5.WindowSup.rhoStar_le_one b hb γ
  have : 1 ≤ 1 / rhoStar b γ := by rw [le_div_iff₀ (by linarith)]; linarith
  have : 0 ≤ Real.logb b (1 / rhoStar b γ) :=
    Real.logb_nonneg (by exact_mod_cast (show 1 < b by omega)) this
  linarith

/-- **Reduction**: `thm:window-autocorr` (dyadic part) implies `thm:short-typeI`. -/
theorem short_typeI_of_window_autocorr : Spec_thm_window_autocorr → Spec_thm_short_typeI := by
  intro hW b γ hb hγ
  obtain ⟨X₀, hX₀, C, hdy, -⟩ := hW b γ hb hγ
  refine ⟨X₀, hX₀, 32 * (|C| + 1), ?_⟩
  intro X hX A B C' hQ H hH1 hHX θ lo hi hI hcardX
  set δ := delta1Star b γ with hδ
  set c := cStar b γ with hc
  have hX1 : (1 : ℝ) ≤ X := by linarith
  have hX0 : (0 : ℝ) < X := by linarith
  have hδ0 : 0 ≤ δ := delta1Star_nonneg b hb γ
  set ε := |C| * X ^ (-c) with hεdef
  have hε0 : 0 ≤ ε := by positivity
  have hXδ : (1 : ℝ) ≤ X ^ δ := Real.one_le_rpow hX1 hδ0
  set N := ⌈H⌉₊ with hNdef
  have hHN : H ≤ N := Nat.le_ceil H
  have hNH : (N : ℝ) < H + 1 := Nat.ceil_lt_add_one (by linarith)
  have hN1 : 1 ≤ N := by
    have : (0 : ℝ) < N := by linarith
    exact_mod_cast this
  set Hp := min N ⌊X ^ δ⌋₊ with hHpdef
  have hfl1 : 1 ≤ ⌊X ^ δ⌋₊ := Nat.one_le_floor_iff _ |>.2 hXδ
  have hHp1 : 1 ≤ Hp := le_min hN1 hfl1
  have hHpN : Hp ≤ N := min_le_left _ _
  have hHpX : (Hp : ℝ) ≤ X ^ δ :=
    (Nat.cast_le.2 (min_le_right _ _)).trans (Nat.floor_le (by positivity))
  set K := N / Hp with hK
  set R := N % Hp with hR
  have hNKR : N = Hp * K + R := (Nat.div_add_mod N Hp).symm
  have hRHp : R < Hp := Nat.mod_lt _ (by omega)
  have hcard : 0 < (Ico lo hi).card := by
    have : (0 : ℝ) < (Ico lo hi).card := by linarith
    exact_mod_cast this
  -- autocorrelation hypothesis for every block
  have hauto : ∀ (a M : ℕ), a + M ≤ N → M ≤ Hp → ∀ h₁ h₂ : ℕ, h₂ < h₁ → h₁ < M →
      ‖autoCorr b γ A B C' ((h₁ : ℤ) - h₂) (lo + (a + h₂ : ℕ)) (hi + (a + h₂ : ℕ))‖ ≤ ε := by
    intro a M haM hMHp h₁ h₂ h21 h1M
    have hsh : ((a + h₂ : ℕ) : ℝ) < X := by
      have : a + h₂ + 1 ≤ N := by omega
      have : ((a + h₂ : ℕ) : ℝ) + 1 ≤ N := by exact_mod_cast this
      linarith
    have hb1 := hdy X hX (lo + (a + h₂ : ℕ)) (hi + (a + h₂ : ℕ)) ?_ ?_ A B C' hQ
      ((h₁ : ℤ) - h₂) (by omega) ?_
    · calc _ ≤ C * X ^ (-c) := hb1
        _ ≤ ε := by
          rw [hεdef]; exact mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
    · intro y hy
      rw [← Finset.map_add_right_Ico] at hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 hy
      have := hI x hx
      have h0 : (0 : ℝ) ≤ ((a + h₂ : ℕ) : ℝ) := Nat.cast_nonneg _
      simp only [addRightEmbedding_apply, Int.cast_add, Int.cast_natCast]
      constructor <;> linarith [this.1, this.2]
    · rw [card_shift]; exact hcardX
    · have : ((h₁ : ℤ) - h₂ : ℤ) < Hp := by omega
      have : (((h₁ : ℤ) - h₂ : ℤ) : ℝ) < Hp := by exact_mod_cast this
      linarith
  -- block decomposition
  set f : ℤ → ℕ → ℂ := fun x h => gDig b γ (quadZ A B C' (x + h)) * e (θ * h) with hf
  have hfz : ∀ x (a h : ℕ), f x (a + h) = zf b γ A B C' a θ h x := by
    intro x a h; simp only [hf, zf]
  have hdec : ∀ x, ∑ h ∈ range N, f x h =
      ∑ j ∈ range (K + 1), ∑ h ∈ range (if j < K then Hp else R), zf b γ A B C' (j * Hp) θ h x := by
    intro x
    rw [hNKR, sum_blocks, Finset.sum_range_succ, if_neg (lt_irrefl K)]
    have e1 : ∑ j ∈ range K, ∑ h ∈ range Hp, f x (j * Hp + h) =
        ∑ j ∈ range K, ∑ h ∈ range (if j < K then Hp else R), zf b γ A B C' (j * Hp) θ h x := by
      refine Finset.sum_congr rfl (fun j hj => ?_)
      rw [if_pos (mem_range.1 hj)]
      exact Finset.sum_congr rfl (fun h _ => hfz x _ _)
    have e2 : ∑ h ∈ range R, f x (K * Hp + h) = ∑ h ∈ range R, zf b γ A B C' (K * Hp) θ h x :=
      Finset.sum_congr rfl (fun h _ => hfz x _ _)
    rw [e1, e2]
  -- per-block averages
  have hblock : ∀ j ∈ range (K + 1),
      (1 / ((Ico lo hi).card : ℝ)) * ∑ x ∈ Ico lo hi,
        ‖∑ h ∈ range (if j < K then Hp else R), zf b γ A B C' (j * Hp) θ h x‖ ^ 2
        ≤ Hp + Hp ^ 2 * ε := by
    intro j hj
    have hMle : (if j < K then Hp else R) ≤ Hp := by split_ifs <;> omega
    have haM : j * Hp + (if j < K then Hp else R) ≤ N := by
      have hjK := mem_range.1 hj
      split_ifs with h
      · have : j * Hp + Hp ≤ K * Hp := by nlinarith
        rw [hNKR]; nlinarith
      · have : j = K := by omega
        rw [this, hNKR]; ring_nf; omega
    have := block_bound b γ A B C' lo hi (j * Hp) (if j < K then Hp else R) θ ε hcard
      (hauto _ _ haM hMle) hε0
    have hM : ((if j < K then Hp else R : ℕ) : ℝ) ≤ Hp := by exact_mod_cast hMle
    calc _ ≤ _ := this
      _ ≤ (Hp : ℝ) + Hp ^ 2 * ε := by
        have h0 : (0 : ℝ) ≤ ((if j < K then Hp else R : ℕ) : ℝ) := Nat.cast_nonneg _
        have := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 hM 2) hε0
        linarith
  -- Cauchy–Schwarz over blocks and averaging
  have hmain : (1 / ((Ico lo hi).card : ℝ)) * ∑ x ∈ Ico lo hi, ‖∑ h ∈ range N, f x h‖ ^ 2
      ≤ ((K : ℝ) + 1) ^ 2 * (Hp + Hp ^ 2 * ε) := by
    have hcs : ∀ x, ‖∑ h ∈ range N, f x h‖ ^ 2 ≤ ((K : ℝ) + 1) *
        ∑ j ∈ range (K + 1),
          ‖∑ h ∈ range (if j < K then Hp else R), zf b γ A B C' (j * Hp) θ h x‖ ^ 2 := by
      intro x
      rw [hdec x]
      have := norm_sum_sq_le (range (K + 1))
        (fun j => ∑ h ∈ range (if j < K then Hp else R), zf b γ A B C' (j * Hp) θ h x)
      rw [Finset.card_range] at this; push_cast at this; exact this
    have hn : (0 : ℝ) < (Ico lo hi).card := by exact_mod_cast hcard
    calc (1 / ((Ico lo hi).card : ℝ)) * ∑ x ∈ Ico lo hi, ‖∑ h ∈ range N, f x h‖ ^ 2
        ≤ (1 / ((Ico lo hi).card : ℝ)) * ∑ x ∈ Ico lo hi, (((K : ℝ) + 1) *
            ∑ j ∈ range (K + 1),
              ‖∑ h ∈ range (if j < K then Hp else R), zf b γ A B C' (j * Hp) θ h x‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun x _ => hcs x))
            (div_nonneg zero_le_one (Nat.cast_nonneg _))
      _ = ((K : ℝ) + 1) * ∑ j ∈ range (K + 1), ((1 / ((Ico lo hi).card : ℝ)) *
            ∑ x ∈ Ico lo hi,
              ‖∑ h ∈ range (if j < K then Hp else R), zf b γ A B C' (j * Hp) θ h x‖ ^ 2) := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun x _ => by ring))
      _ ≤ ((K : ℝ) + 1) * ∑ j ∈ range (K + 1), ((Hp : ℝ) + Hp ^ 2 * ε) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hblock)
            (by have := (Nat.cast_nonneg (α := ℝ) K); linarith)
      _ = ((K : ℝ) + 1) ^ 2 * (Hp + Hp ^ 2 * ε) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  -- arithmetic
  have hKHp : ((K : ℝ) + 1) * Hp ≤ 2 * N := by
    have h1 : K * Hp ≤ N := by rw [hNKR]; nlinarith
    have h2 : (K : ℝ) * Hp ≤ N := by exact_mod_cast h1
    have h3 : (Hp : ℝ) ≤ N := by exact_mod_cast hHpN
    nlinarith
  have hHpm : min H (X ^ δ) / 2 ≤ Hp := by
    rw [hHpdef, Nat.cast_min]
    apply le_min
    · have := min_le_left H (X ^ δ); linarith
    · have := floor_ge_half (X ^ δ) hXδ; have := min_le_right H (X ^ δ); linarith
  have hm0 : 0 < min H (X ^ δ) := lt_min (by linarith) (by linarith)
  have hHp0 : (0 : ℝ) < Hp := by exact_mod_cast hHp1
  have hH0 : 0 < H := by linarith
  -- rewrite the goal
  have hgoal : (1 / ((Ico lo hi).card : ℝ)) * ∑ x ∈ Ico lo hi,
      ‖(1 / (H : ℂ)) * ∑ h ∈ range ⌈H⌉₊, gDig b γ (quadZ A B C' (x + h)) * e (θ * h)‖ ^ 2 =
      (1 / H ^ 2) * ((1 / ((Ico lo hi).card : ℝ)) * ∑ x ∈ Ico lo hi, ‖∑ h ∈ range N, f x h‖ ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [norm_mul, mul_pow, norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hH0]
    simp only [hf, hNdef]
    ring
  rw [hgoal]
  have hstep : (1 / H ^ 2) * ((K : ℝ) + 1) ^ 2 * (Hp + Hp ^ 2 * ε) ≤
      16 * (1 / Hp + ε) := by
    have hsq : ((K : ℝ) + 1) ^ 2 * Hp ^ 2 ≤ 16 * H ^ 2 := by
      have : ((K : ℝ) + 1) * Hp ≤ 4 * H := by linarith
      have h0 : 0 ≤ ((K : ℝ) + 1) * Hp := by positivity
      nlinarith
    have : ((K : ℝ) + 1) ^ 2 * (Hp + Hp ^ 2 * ε) = ((K : ℝ) + 1) ^ 2 * Hp ^ 2 * (1 / Hp + ε) := by
      field_simp
    rw [mul_assoc, this, ← mul_assoc, ← mul_assoc]
    have h1 : 1 / H ^ 2 * ((K : ℝ) + 1) ^ 2 * Hp ^ 2 ≤ 16 := by
      rw [div_mul_eq_mul_div, one_mul, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      linarith
    have h2 : 0 ≤ 1 / Hp + ε := by positivity
    nlinarith
  have hfin : 16 * (1 / (Hp : ℝ) + ε) ≤ 32 * (|C| + 1) * (X ^ (-c) + (min H (X ^ δ))⁻¹) := by
    have h1 : 1 / (Hp : ℝ) ≤ 2 * (min H (X ^ δ))⁻¹ := by
      rw [div_le_iff₀ hHp0]
      have : 2 * (min H (X ^ δ))⁻¹ * Hp ≥ 2 * (min H (X ^ δ))⁻¹ * (min H (X ^ δ) / 2) :=
        mul_le_mul_of_nonneg_left hHpm (by positivity)
      have : 2 * (min H (X ^ δ))⁻¹ * (min H (X ^ δ) / 2) = 1 := by field_simp
      linarith
    have hXc : 0 ≤ X ^ (-c) := by positivity
    have hmi : 0 ≤ (min H (X ^ δ))⁻¹ := by positivity
    have hC := abs_nonneg C
    rw [hεdef]
    nlinarith
  calc (1 / H ^ 2) * ((1 / ((Ico lo hi).card : ℝ)) * ∑ x ∈ Ico lo hi, ‖∑ h ∈ range N, f x h‖ ^ 2)
      ≤ (1 / H ^ 2) * (((K : ℝ) + 1) ^ 2 * (Hp + Hp ^ 2 * ε)) :=
        mul_le_mul_of_nonneg_left hmain (by positivity)
    _ = (1 / H ^ 2) * ((K : ℝ) + 1) ^ 2 * (Hp + Hp ^ 2 * ε) := by ring
    _ ≤ 16 * (1 / Hp + ε) := hstep
    _ ≤ _ := hfin

end H4P.SpecD5.ShortTypeIRed
