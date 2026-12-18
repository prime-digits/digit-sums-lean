import Mathlib
import DigitSums.H1A.Spacing
import DigitSums.H1A.VaughanTypeII
/-!
# Type II for linear phases: correlation bound and dyadic block (Q9117 persist round)

`corr_linear_bound`: for the linear phase `E(m) = e(mθ)` the Type II correlation over `a ≤ K` with
`ab, ab' ≤ N` is a geometric sum, so its norm is `≤ K` and `≤ 1/(2‖(b−b')θ‖)`.
`typeII_linear_block`: the Type II form over one dyadic block `b ∈ [B, 2B)`, `a ≤ N/B`, is bounded by
`(Σ_a |α_a|²) · Σ_{b,b'} |β_b||β_{b'}| · min-type correlation` (Cauchy–Schwarz + correlation).
These are the first steps of the Vinogradov minor-arc bound (RESIDUAL item 2).
-/

namespace H1AVinogradov

open Finset DigitSums.H1A.Spec DigitSums.H1A.InternalSpecs D40dSampler ComplexConjugate
open scoped BigOperators

noncomputable section

/-- Phase `e(mθ)` cut to `m ≤ N`. -/
def cutPhase (N : ℕ) (θ : ℝ) (m : ℕ) : ℂ := if m ≤ N then eC ((m : ℝ) * θ) else 0

theorem corr_linear_eq (N K b b' : ℕ) (θ : ℝ) :
    ∑ a ∈ Icc 1 K, cutPhase N θ (a * b) * conj (cutPhase N θ (a * b')) =
      ∑ a ∈ (Icc 1 K).filter (fun a => a * b ≤ N ∧ a * b' ≤ N),
        eC ((a : ℝ) * (((b : ℝ) - b') * θ)) := by
  rw [sum_filter]
  refine sum_congr rfl fun a _ => ?_
  unfold cutPhase
  by_cases h1 : a * b ≤ N <;> by_cases h2 : a * b' ≤ N <;> simp only [h1, h2, if_true, if_false,
    and_self, and_false, false_and, zero_mul, mul_zero, map_zero]
  rw [← eC_neg, ← eC_add]; congr 1; push_cast; ring

/-- The set `{a ≤ K : ab ≤ N, ab' ≤ N}` is an initial segment `[1, L]`, `L ≤ K`. -/
theorem filter_initial (N K b b' : ℕ) :
    ∃ L ≤ K, (Icc 1 K).filter (fun a => a * b ≤ N ∧ a * b' ≤ N) = Icc 1 L := by
  classical
  -- `a * b ≤ N` is downward closed in `a`
  let P : ℕ → Prop := fun a => a * b ≤ N ∧ a * b' ≤ N
  have hdown : ∀ a c, a ≤ c → P c → P a := fun a c hac hc =>
    ⟨le_trans (Nat.mul_le_mul_right _ hac) hc.1, le_trans (Nat.mul_le_mul_right _ hac) hc.2⟩
  let L := ((Icc 1 K).filter P).card
  refine ⟨L, le_trans (card_filter_le _ _) (by simp), ?_⟩
  -- the filter is an initial segment of [1, K]
  have hseg : ∀ a ∈ Icc 1 K, a ∈ (Icc 1 K).filter P ↔ a ≤ L := by
    intro a ha
    have hmono : ∀ c ∈ Icc 1 K, c ∈ (Icc 1 K).filter P → ∀ c' ∈ Icc 1 K, c' ≤ c →
        c' ∈ (Icc 1 K).filter P := fun c hc hcP c' hc' hle =>
      mem_filter.mpr ⟨hc', hdown c' c hle (mem_filter.mp hcP).2⟩
    by_cases hP : P a
    · have hsub : Icc 1 a ⊆ (Icc 1 K).filter P := fun c hc =>
        hmono a ha (mem_filter.mpr ⟨ha, hP⟩) c
          (mem_Icc.mpr ⟨(mem_Icc.mp hc).1, le_trans (mem_Icc.mp hc).2 (mem_Icc.mp ha).2⟩)
          (mem_Icc.mp hc).2
      have := card_le_card hsub
      simp only [Nat.card_Icc] at this
      exact ⟨fun _ => by omega, fun _ => mem_filter.mpr ⟨ha, hP⟩⟩
    · have hsub : (Icc 1 K).filter P ⊆ Icc 1 (a - 1) := by
        intro c hc
        have hc' := mem_filter.mp hc
        refine mem_Icc.mpr ⟨(mem_Icc.mp hc'.1).1, ?_⟩
        by_contra hgt
        exact hP (hdown a c (by omega) hc'.2)
      have := card_le_card hsub
      simp only [Nat.card_Icc] at this
      constructor
      · intro h; exact absurd (mem_filter.mp h).2 hP
      · intro h; have := (mem_Icc.mp ha).1; omega
  ext a
  constructor
  · intro h
    have ha := (mem_filter.mp h).1
    exact mem_Icc.mpr ⟨(mem_Icc.mp ha).1, (hseg a ha).mp h⟩
  · intro h
    have hL : L ≤ K := le_trans (card_filter_le _ _) (by simp)
    have ha : a ∈ Icc 1 K := mem_Icc.mpr ⟨(mem_Icc.mp h).1, le_trans (mem_Icc.mp h).2 hL⟩
    exact (hseg a ha).mpr (mem_Icc.mp h).2

/-- `‖Σ_{a=1}^{L} e(a x)‖ ≤ L` and `≤ 1/(2‖x‖)`. -/
theorem geom_Icc_bound (L : ℕ) (x : ℝ) :
    ‖∑ a ∈ Icc 1 L, eC ((a : ℝ) * x)‖ ≤ L ∧
      (distInt x ≠ 0 → ‖∑ a ∈ Icc 1 L, eC ((a : ℝ) * x)‖ ≤ 1 / (2 * distInt x)) := by
  have hshift : ∑ a ∈ Icc 1 L, eC ((a : ℝ) * x) = eC x * ∑ k ∈ range L, eC ((k : ℝ) * x) := by
    rw [mul_sum]
    have hI : Icc 1 L = Ico 1 (L + 1) := by ext a; simp only [mem_Icc, mem_Ico]; omega
    rw [hI, sum_Ico_eq_sum_range, Nat.add_sub_cancel]
    refine sum_congr rfl fun k _ => ?_
    rw [← eC_add]; congr 1; push_cast; ring
  have hg := geom_sum_eC_bound L x
  rw [hshift, norm_mul, eC_norm, one_mul]
  exact hg

/-- **Correlation bound for linear phases.** -/
theorem corr_linear_bound (N K b b' : ℕ) (θ : ℝ) :
    ‖∑ a ∈ Icc 1 K, cutPhase N θ (a * b) * conj (cutPhase N θ (a * b'))‖ ≤ K ∧
      (distInt (((b : ℝ) - b') * θ) ≠ 0 →
        ‖∑ a ∈ Icc 1 K, cutPhase N θ (a * b) * conj (cutPhase N θ (a * b'))‖ ≤
          1 / (2 * distInt (((b : ℝ) - b') * θ))) := by
  rw [corr_linear_eq]
  obtain ⟨L, hLK, hL⟩ := filter_initial N K b b'
  rw [hL]
  have hg := geom_Icc_bound L (((b : ℝ) - b') * θ)
  exact ⟨le_trans hg.1 (by exact_mod_cast hLK), hg.2⟩

/-- **Dyadic Type II block, linear phase** (Cauchy–Schwarz + correlation). -/
theorem typeII_linear_block (N K : ℕ) (Bs : Finset ℕ) (θ : ℝ) (α β : ℕ → ℂ) :
    ‖∑ a ∈ Icc 1 K, α a * ∑ b ∈ Bs, β b * cutPhase N θ (a * b)‖ ^ 2 ≤
      (∑ a ∈ Icc 1 K, ‖α a‖ ^ 2) *
        ∑ b ∈ Bs, ∑ b' ∈ Bs, ‖β b‖ * ‖β b'‖ *
          ‖∑ a ∈ Icc 1 K, cutPhase N θ (a * b) * conj (cutPhase N θ (a * b'))‖ :=
  le_trans (H1AVaughan.typeII_cauchy_schwarz (Icc 1 K) (fun _ => Bs) α
      (fun a b => β b * cutPhase N θ (a * b)))
    (mul_le_mul_of_nonneg_left
      (H1AVaughan.typeII_correlation (Icc 1 K) Bs β (fun a b => cutPhase N θ (a * b)))
      (sum_nonneg fun _ _ => sq_nonneg _))

theorem distInt_neg (y : ℝ) : distInt (-y) = distInt y := by
  apply le_antisymm
  · have := H1ASpacing.distInt_le_abs_sub_int (-y) (-round y)
    push_cast at this
    rw [show -y - -(round y : ℝ) = -(y - round y) by ring, abs_neg] at this
    exact this
  · have := H1ASpacing.distInt_le_abs_sub_int y (-round (-y))
    push_cast at this
    rw [show y - -(round (-y) : ℝ) = -(-y - round (-y)) by ring, abs_neg] at this
    exact this

/-- The correlation-size function of a difference `h`. -/
def Gf (K : ℕ) (θ : ℝ) (h : ℕ) : ℝ :=
  if distInt ((h : ℝ) * θ) = 0 then (K : ℝ) else min (K : ℝ) (1 / (2 * distInt ((h : ℝ) * θ)))

theorem Gf_nonneg (K : ℕ) (θ : ℝ) (h : ℕ) : 0 ≤ Gf K θ h := by
  unfold Gf; split_ifs with hd
  · positivity
  · exact le_min (by positivity) (by have := H1ASpacing.distInt_nonneg ((h : ℝ) * θ); positivity)

theorem corr_le_Gf (N K b b' : ℕ) (θ : ℝ) :
    ‖∑ a ∈ Icc 1 K, cutPhase N θ (a * b) * conj (cutPhase N θ (a * b'))‖ ≤
      Gf K θ ((b : ℤ) - b').natAbs := by
  have hc := corr_linear_bound N K b b' θ
  have hdist : distInt (((b : ℝ) - b') * θ) = distInt ((((b : ℤ) - b').natAbs : ℝ) * θ) := by
    rcases le_total b' b with h | h
    · congr 1; congr 1
      rw [show ((b : ℤ) - b').natAbs = b - b' by omega]; push_cast [h]; ring
    · rw [show ((b : ℤ) - b').natAbs = b' - b by omega, ← distInt_neg]
      congr 1; push_cast [h]; ring
  unfold Gf
  rw [← hdist]
  split_ifs with hd
  · exact hc.1
  · exact le_min hc.1 (hc.2 hd)

/-- Partner sum: `Σ_{b' ∈ Bs} G(|b − b'|) ≤ G 0 + 2 Σ_{1 ≤ h ≤ 2B} G h` for `Bs ⊆ [B, 2B)`. -/
theorem partner_sum (B : ℕ) (Bs : Finset ℕ) (hBs : Bs ⊆ Ico B (2 * B)) (b : ℕ) (hb : b ∈ Bs)
    (G : ℕ → ℝ) (hG : ∀ h, 0 ≤ G h) :
    ∑ b' ∈ Bs, G ((b : ℤ) - b').natAbs ≤ G 0 + 2 * ∑ h ∈ Icc 1 (2 * B), G h := by
  have hbI := mem_Ico.mp (hBs hb)
  rw [← sum_filter_add_sum_filter_not Bs (fun b' => b' = b)]
  have h0 : ∑ b' ∈ Bs.filter (fun b' => b' = b), G ((b : ℤ) - b').natAbs = G 0 := by
    rw [filter_eq' Bs b, if_pos hb, sum_singleton]; simp
  rw [h0]
  rw [← sum_filter_add_sum_filter_not (Bs.filter (fun b' => ¬ b' = b)) (fun b' => b < b')]
  have hup : ∑ b' ∈ (Bs.filter (fun b' => ¬ b' = b)).filter (fun b' => b < b'),
      G ((b : ℤ) - b').natAbs ≤ ∑ h ∈ Icc 1 (2 * B), G h := by
    calc _ = ∑ h ∈ ((Bs.filter (fun b' => ¬ b' = b)).filter (fun b' => b < b')).image (· - b), G h := by
          rw [sum_image]
          · refine sum_congr rfl fun b' hb' => ?_
            have := (mem_filter.mp hb').2; congr 1; omega
          · intro x hx y hy hxy
            have := (mem_filter.mp hx).2; have := (mem_filter.mp hy).2
            simp only at hxy; omega
      _ ≤ _ := by
          apply sum_le_sum_of_subset_of_nonneg _ (fun h _ _ => hG h)
          intro h hh
          obtain ⟨b', hb', rfl⟩ := mem_image.mp hh
          have h1 := (mem_filter.mp hb').2
          have h2 := mem_Ico.mp (hBs (mem_filter.mp (mem_filter.mp hb').1).1)
          exact mem_Icc.mpr ⟨by omega, by omega⟩
  have hdn : ∑ b' ∈ (Bs.filter (fun b' => ¬ b' = b)).filter (fun b' => ¬ b < b'),
      G ((b : ℤ) - b').natAbs ≤ ∑ h ∈ Icc 1 (2 * B), G h := by
    calc _ = ∑ h ∈ ((Bs.filter (fun b' => ¬ b' = b)).filter (fun b' => ¬ b < b')).image (b - ·), G h := by
          rw [sum_image]
          · refine sum_congr rfl fun b' hb' => ?_
            have := (mem_filter.mp hb').2; congr 1; omega
          · intro x hx y hy hxy
            have := (mem_filter.mp hx).2; have := (mem_filter.mp hy).2
            have := (mem_filter.mp (mem_filter.mp hx).1).2
            have := (mem_filter.mp (mem_filter.mp hy).1).2
            simp only at hxy; omega
      _ ≤ _ := by
          apply sum_le_sum_of_subset_of_nonneg _ (fun h _ _ => hG h)
          intro h hh
          obtain ⟨b', hb', rfl⟩ := mem_image.mp hh
          have h1 := (mem_filter.mp hb').2
          have h3 := (mem_filter.mp (mem_filter.mp hb').1).2
          have h2 := mem_Ico.mp (hBs (mem_filter.mp (mem_filter.mp hb').1).1)
          exact mem_Icc.mpr ⟨by omega, by omega⟩
  linarith

/-- AM–GM over pairs with a symmetric kernel. -/
theorem pair_amgm {Bs : Finset ℕ} (β : ℕ → ℂ) (c : ℕ → ℕ → ℝ) (hc : ∀ b b', 0 ≤ c b b')
    (hsym : ∀ b b', c b b' = c b' b) :
    ∑ b ∈ Bs, ∑ b' ∈ Bs, ‖β b‖ * ‖β b'‖ * c b b' ≤ ∑ b ∈ Bs, ‖β b‖ ^ 2 * ∑ b' ∈ Bs, c b b' := by
  have h1 : ∀ b b', ‖β b‖ * ‖β b'‖ * c b b' ≤ (‖β b‖ ^ 2 / 2) * c b b' + (‖β b'‖ ^ 2 / 2) * c b b' := by
    intro b b'
    have := two_mul_le_add_sq ‖β b‖ ‖β b'‖
    nlinarith [hc b b']
  calc _ ≤ ∑ b ∈ Bs, ∑ b' ∈ Bs, ((‖β b‖ ^ 2 / 2) * c b b' + (‖β b'‖ ^ 2 / 2) * c b b') :=
        sum_le_sum fun b _ => sum_le_sum fun b' _ => h1 b b'
    _ = ∑ b ∈ Bs, ‖β b‖ ^ 2 * ∑ b' ∈ Bs, c b b' := by
        have e1 : ∑ b ∈ Bs, ∑ b' ∈ Bs, ‖β b'‖ ^ 2 / 2 * c b b' =
            ∑ b ∈ Bs, ∑ b' ∈ Bs, ‖β b‖ ^ 2 / 2 * c b b' := by
          rw [sum_comm]
          exact sum_congr rfl fun b _ => sum_congr rfl fun b' _ => by rw [hsym]
        simp_rw [sum_add_distrib]
        rw [e1, ← sum_add_distrib]
        refine sum_congr rfl fun b _ => ?_
        rw [← sum_add_distrib, mul_sum]
        exact sum_congr rfl fun b' _ => by ring

/-- **Vinogradov Type II block for a linear phase.** For `Bs ⊆ [B, 2B)`, `B ≥ 1`, and
`|θ − a₀/v| ≤ 1/v²` with `(a₀, v) = 1`, `v ≥ 2`:
`‖Σ_{a ≤ K} α_a Σ_{b ∈ Bs} β_b e(abθ)1_{ab ≤ N}‖² ≤ (Σ|α|²)(Σ|β|²)(K + 2 (2B/⌊v/2⌋+1)(2K + 4v H_v))`. -/
theorem typeII_vinogradov_block (N K B : ℕ) (Bs : Finset ℕ) (hBs : Bs ⊆ Ico B (2 * B))
    (θ : ℝ) (a₀ : ℤ) (v : ℕ) (hv : 2 ≤ v) (hcop : IsCoprime a₀ (v : ℤ))
    (happ : |θ - a₀ / v| ≤ 1 / (v : ℝ) ^ 2) (α β : ℕ → ℂ) :
    ‖∑ a ∈ Icc 1 K, α a * ∑ b ∈ Bs, β b * cutPhase N θ (a * b)‖ ^ 2 ≤
      (∑ a ∈ Icc 1 K, ‖α a‖ ^ 2) * (∑ b ∈ Bs, ‖β b‖ ^ 2) *
        (K + 2 * ((((2 * B) / (v / 2) : ℕ) + 1 : ℝ) *
          (2 * K + 4 * v * ∑ k ∈ range (v + 1), 1 / ((k : ℝ) + 1)))) := by
  set c : ℕ → ℕ → ℝ := fun b b' =>
    ‖∑ a ∈ Icc 1 K, cutPhase N θ (a * b) * conj (cutPhase N θ (a * b'))‖
  have hcnn : ∀ b b', 0 ≤ c b b' := fun _ _ => norm_nonneg _
  have hsym : ∀ b b', c b b' = c b' b := by
    intro b b'
    simp only [c]
    rw [← Complex.norm_conj, map_sum]
    congr 1; refine sum_congr rfl fun a _ => ?_
    rw [map_mul, Complex.conj_conj, mul_comm]
  have hGsum : ∑ h ∈ Icc 1 (2 * B), Gf K θ h ≤
      ((((2 * B) / (v / 2) : ℕ) + 1 : ℝ) *
        (2 * K + 4 * v * ∑ k ∈ range (v + 1), 1 / ((k : ℝ) + 1))) := by
    refine H1ASpacing.min_sum_dirichlet_gen θ a₀ v hv hcop happ K (Nat.cast_nonneg K) (2 * B)
      (Gf K θ) ?_
    intro h _
    refine ⟨?_, fun hpos => ?_⟩
    · unfold Gf; split_ifs
      · exact le_rfl
      · exact min_le_left _ _
    · unfold Gf; rw [if_neg hpos.ne']
      refine le_trans (min_le_right _ _) ?_
      rw [div_le_div_iff₀ (by positivity) hpos]; linarith
  have hG0 : Gf K θ 0 ≤ K := by
    unfold Gf; split_ifs
    · exact le_rfl
    · exact min_le_left _ _
  have hinner : ∀ b ∈ Bs, ∑ b' ∈ Bs, c b b' ≤
      K + 2 * ((((2 * B) / (v / 2) : ℕ) + 1 : ℝ) *
        (2 * K + 4 * v * ∑ k ∈ range (v + 1), 1 / ((k : ℝ) + 1))) := by
    intro b hb
    calc ∑ b' ∈ Bs, c b b' ≤ ∑ b' ∈ Bs, Gf K θ ((b : ℤ) - b').natAbs :=
          sum_le_sum fun b' _ => corr_le_Gf N K b b' θ
      _ ≤ Gf K θ 0 + 2 * ∑ h ∈ Icc 1 (2 * B), Gf K θ h :=
          partner_sum B Bs hBs b hb (Gf K θ) (Gf_nonneg K θ)
      _ ≤ _ := by linarith
  calc _ ≤ (∑ a ∈ Icc 1 K, ‖α a‖ ^ 2) * ∑ b ∈ Bs, ∑ b' ∈ Bs, ‖β b‖ * ‖β b'‖ * c b b' :=
        typeII_linear_block N K Bs θ α β
    _ ≤ (∑ a ∈ Icc 1 K, ‖α a‖ ^ 2) * ∑ b ∈ Bs, ‖β b‖ ^ 2 * ∑ b' ∈ Bs, c b b' :=
        mul_le_mul_of_nonneg_left (pair_amgm β c hcnn hsym) (sum_nonneg fun _ _ => sq_nonneg _)
    _ ≤ (∑ a ∈ Icc 1 K, ‖α a‖ ^ 2) * ∑ b ∈ Bs, ‖β b‖ ^ 2 *
          (K + 2 * ((((2 * B) / (v / 2) : ℕ) + 1 : ℝ) *
            (2 * K + 4 * v * ∑ k ∈ range (v + 1), 1 / ((k : ℝ) + 1)))) := by
        apply mul_le_mul_of_nonneg_left _ (sum_nonneg fun _ _ => sq_nonneg _)
        exact sum_le_sum fun b hb => mul_le_mul_of_nonneg_left (hinner b hb) (sq_nonneg _)
    _ = _ := by rw [← sum_mul]; ring

/-- **Vinogradov Type I dyadic block for a linear phase.** For `As ⊆ [A, 2A)`, `A ≥ 1`,
coefficients `|c_a| ≤ C`, and `|θ − a₀/v| ≤ 1/v²`, `(a₀, v) = 1`, `v ≥ 2`:
`Σ_{a ∈ As} |c_a| ‖Σ_{1 ≤ b ≤ N/a} e(b a θ)‖ ≤ C (2A/⌊v/2⌋ + 1)(2⌊N/A⌋ + 4v H_v)`. -/
theorem typeI_vinogradov_block (N A : ℕ) (hA : 1 ≤ A) (As : Finset ℕ) (hAs : As ⊆ Ico A (2 * A))
    (θ : ℝ) (a₀ : ℤ) (v : ℕ) (hv : 2 ≤ v) (hcop : IsCoprime a₀ (v : ℤ))
    (happ : |θ - a₀ / v| ≤ 1 / (v : ℝ) ^ 2) (c : ℕ → ℂ) (C : ℝ) (hc : ∀ a, ‖c a‖ ≤ C) :
    ∑ a ∈ As, ‖c a‖ * ‖∑ b ∈ Icc 1 (N / a), eC ((b : ℝ) * ((a : ℝ) * θ))‖ ≤
      C * ((((2 * A) / (v / 2) : ℕ) + 1 : ℝ) *
        (2 * (N / A : ℕ) + 4 * v * ∑ k ∈ range (v + 1), 1 / ((k : ℝ) + 1))) := by
  have hC : 0 ≤ C := le_trans (norm_nonneg _) (hc 0)
  have hpt : ∀ a ∈ As, ‖∑ b ∈ Icc 1 (N / a), eC ((b : ℝ) * ((a : ℝ) * θ))‖ ≤ Gf (N / A) θ a := by
    intro a ha
    have haA := (mem_Ico.mp (hAs ha)).1
    have hlen : N / a ≤ N / A := Nat.div_le_div_left haA (by omega)
    have hg := geom_Icc_bound (N / a) ((a : ℝ) * θ)
    unfold Gf; split_ifs with hd
    · exact le_trans hg.1 (by exact_mod_cast hlen)
    · exact le_min (le_trans hg.1 (by exact_mod_cast hlen)) (hg.2 hd)
  have hsub : As ⊆ Icc 1 (2 * A) := fun a ha => by
    have := mem_Ico.mp (hAs ha); exact mem_Icc.mpr ⟨by omega, by omega⟩
  have hGsum : ∑ a ∈ Icc 1 (2 * A), Gf (N / A) θ a ≤
      ((((2 * A) / (v / 2) : ℕ) + 1 : ℝ) *
        (2 * (N / A : ℕ) + 4 * v * ∑ k ∈ range (v + 1), 1 / ((k : ℝ) + 1))) := by
    refine H1ASpacing.min_sum_dirichlet_gen θ a₀ v hv hcop happ (N / A : ℕ) (Nat.cast_nonneg _)
      (2 * A) (Gf (N / A) θ) ?_
    intro h _
    refine ⟨?_, fun hpos => ?_⟩
    · unfold Gf; split_ifs
      · exact le_rfl
      · exact min_le_left _ _
    · unfold Gf; rw [if_neg hpos.ne']
      refine le_trans (min_le_right _ _) ?_
      rw [div_le_div_iff₀ (by positivity) hpos]; linarith
  calc ∑ a ∈ As, ‖c a‖ * ‖∑ b ∈ Icc 1 (N / a), eC ((b : ℝ) * ((a : ℝ) * θ))‖
      ≤ ∑ a ∈ As, C * Gf (N / A) θ a :=
        sum_le_sum fun a ha => mul_le_mul (hc a) (hpt a ha) (norm_nonneg _) hC
    _ ≤ ∑ a ∈ Icc 1 (2 * A), C * Gf (N / A) θ a :=
        sum_le_sum_of_subset_of_nonneg hsub fun a _ _ => mul_nonneg hC (Gf_nonneg _ _ _)
    _ = C * ∑ a ∈ Icc 1 (2 * A), Gf (N / A) θ a := by rw [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left hGsum hC

/-- `‖cθ‖ ≥ 1/(2v)` for `0 < |c|`, `2|c| ≤ v`, when `|θ − a₀/v| ≤ 1/v²` and `(a₀, v) = 1`. -/
theorem dist_lower (θ : ℝ) (a₀ : ℤ) (v : ℕ) (hv : 2 ≤ v) (hcop : IsCoprime a₀ (v : ℤ))
    (happ : |θ - a₀ / v| ≤ 1 / (v : ℝ) ^ 2) (c : ℤ) (hc0 : c ≠ 0) (hcv : 2 * c.natAbs ≤ v) :
    1 / (2 * (v : ℝ)) ≤ distInt ((c : ℝ) * θ) := by
  have hvR : (0 : ℝ) < v := by exact_mod_cast (show 0 < v by omega)
  have hndvd : ¬ (v : ℤ) ∣ c * a₀ := by
    intro hd
    have hdc : (v : ℤ) ∣ c := hcop.symm.dvd_of_dvd_mul_right hd
    have := Int.natAbs_le_of_dvd_ne_zero hdc hc0
    simp at this; omega
  have hbase := H1ASpacing.distInt_ratio_ge (c := c * a₀) (show 0 < v by omega) hndvd
  have hpert : |(c : ℝ) * (θ - a₀ / v)| ≤ 1 / (2 * v) := by
    rw [abs_mul]
    have hcR : |(c : ℝ)| ≤ (v : ℝ) / 2 := by
      have e : |(c : ℝ)| = ((c.natAbs : ℕ) : ℝ) := by rw [Nat.cast_natAbs, Int.cast_abs]
      rw [e, le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
      have : ((2 * c.natAbs : ℕ) : ℝ) ≤ v := by exact_mod_cast hcv
      push_cast at this; linarith
    calc |(c : ℝ)| * |θ - a₀ / v| ≤ (v / 2) * (1 / v ^ 2) :=
          mul_le_mul hcR happ (abs_nonneg _) (by positivity)
      _ = 1 / (2 * v) := by field_simp; try ring
  have hsplit : (c : ℝ) * θ = ((c * a₀ : ℤ) : ℝ) / v + (c : ℝ) * (θ - a₀ / v) := by
    push_cast; field_simp; ring
  have := H1ASpacing.distInt_le_add (((c * a₀ : ℤ) : ℝ) / v) ((c : ℝ) * (θ - a₀ / v))
  rw [← hsplit] at this
  have e : 1 / (v : ℝ) - 1 / (2 * v) = 1 / (2 * v) := by field_simp; ring
  linarith

/-- **Type I block for small `A`** (`4A ≤ v`): no `N/A` term. -/
theorem typeI_small_block (N A : ℕ) (As : Finset ℕ) (hAs : As ⊆ Ico A (2 * A))
    (θ : ℝ) (a₀ : ℤ) (v : ℕ) (hv : 2 ≤ v) (h4A : 4 * A ≤ v) (hcop : IsCoprime a₀ (v : ℤ))
    (happ : |θ - a₀ / v| ≤ 1 / (v : ℝ) ^ 2) (c : ℕ → ℂ) (C : ℝ) (hc : ∀ a, ‖c a‖ ≤ C) :
    ∑ a ∈ As, ‖c a‖ * ‖∑ b ∈ Icc 1 (N / a), eC ((b : ℝ) * ((a : ℝ) * θ))‖ ≤
      C * (4 * v * ∑ k ∈ range (v + 1), 1 / ((k : ℝ) + 1)) := by
  have hC : 0 ≤ C := le_trans (norm_nonneg _) (hc 0)
  have hvR : (0 : ℝ) < v := by exact_mod_cast (show 0 < v by omega)
  have hδ : (0 : ℝ) < 1 / (2 * v) := by positivity
  have hpos : ∀ a ∈ As, 1 ≤ a := by
    intro a ha
    have := mem_Ico.mp (hAs ha)
    rcases Nat.eq_zero_or_pos A with h | h
    · subst h; simp at this
    · omega
  have hfar : ∀ a ∈ As, 1 / (2 * (v : ℝ)) ≤ distInt ((a : ℝ) * θ) := by
    intro a ha
    have h1 := hpos a ha; have h2 := mem_Ico.mp (hAs ha)
    have := dist_lower θ a₀ v hv hcop happ (a : ℤ) (by omega) (by simp; omega)
    simpa using this
  have hsep : ∀ a ∈ As, ∀ a' ∈ As, a ≠ a' →
      1 / (2 * (v : ℝ)) ≤ distInt ((a : ℝ) * θ - (a' : ℝ) * θ) := by
    intro a ha a' ha' hne
    have h1 := mem_Ico.mp (hAs ha); have h2 := mem_Ico.mp (hAs ha')
    have := dist_lower θ a₀ v hv hcop happ ((a : ℤ) - a') (by omega) (by omega)
    rw [show (a : ℝ) * θ - (a' : ℝ) * θ = (((a : ℤ) - a' : ℤ) : ℝ) * θ by push_cast; ring]
    exact this
  have hb := H1ASpacing.separated_sum_bound_far As (fun a => (a : ℝ) * θ)
    (fun a => ‖∑ b ∈ Icc 1 (N / a), eC ((b : ℝ) * ((a : ℝ) * θ))‖) (1 / (2 * v)) hδ hfar
    (fun a _ hd => by
      have hg := geom_Icc_bound (N / a) ((a : ℝ) * θ)
      refine le_trans (hg.2 hd.ne') ?_
      rw [div_le_div_iff₀ (by positivity) hd]; linarith) hsep
  have hM : ⌊1 / (2 * (1 / (2 * (v : ℝ))))⌋₊ + 1 = v + 1 := by
    have : 1 / (2 * (1 / (2 * (v : ℝ)))) = v := by field_simp
    rw [this, Nat.floor_natCast]
  rw [hM] at hb
  have e2 : 2 / (1 / (2 * (v : ℝ))) = 4 * v := by field_simp; ring
  rw [e2, mul_zero, zero_add] at hb
  calc ∑ a ∈ As, ‖c a‖ * ‖∑ b ∈ Icc 1 (N / a), eC ((b : ℝ) * ((a : ℝ) * θ))‖
      ≤ ∑ a ∈ As, C * ‖∑ b ∈ Icc 1 (N / a), eC ((b : ℝ) * ((a : ℝ) * θ))‖ :=
        sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (hc a) (norm_nonneg _)
    _ = C * ∑ a ∈ As, ‖∑ b ∈ Icc 1 (N / a), eC ((b : ℝ) * ((a : ℝ) * θ))‖ := by rw [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left hb hC

end

end H1AVinogradov

#print axioms H1AVinogradov.corr_linear_bound
#print axioms H1AVinogradov.typeII_linear_block
#print axioms H1AVinogradov.typeII_vinogradov_block
#print axioms H1AVinogradov.typeI_vinogradov_block
#print axioms H1AVinogradov.typeI_small_block
