import Mathlib
import DigitSums.H1A.LetterRedFreq
import DigitSums.H1A.LetterRedFejer
import DigitSums.H1A.VinogradovTypeI
import DigitSums.H1A.VinogradovAssembly
/-!
# Short-interval progression sums: Type I columns (for `MinorAPBound`)

`S = {m ∈ [X, X+Y) : m ≡ x (mod q)}` with `(x, q) = 1`.  For `(a, q) = 1` the column
`{b : ab ∈ S}` is a progression mod `q` in an interval of length `≤ Y/a + 1`, so
`|Σ_b w(b) e(abθ)| ≤ 2 w(N) min(Y/(aq) + 3, 1/‖a·qθ‖)` (`colI`).  Summing over `a ≤ M`
dyadically with a Dirichlet approximation of `α₁ = qθ` gives `typeI_sum`.
-/

namespace LetterRed

open Finset DigitSums.H1A.Spec DigitSums.H1A.InternalSpecs D40dSampler
open scoped BigOperators

noncomputable section

/-- `min(U, 1/d)` with the convention `U` at `d = 0`. -/
def kern (U d : ℝ) : ℝ := if d = 0 then U else min U (1 / d)

lemma kern_le_U (U d : ℝ) : kern U d ≤ U := by
  unfold kern; split_ifs
  · exact le_rfl
  · exact min_le_left _ _

lemma kern_le_inv {U d : ℝ} (hd : 0 < d) : kern U d ≤ 1 / d := by
  unfold kern; rw [if_neg hd.ne']; exact min_le_right _ _

lemma kern_nonneg {U d : ℝ} (hU : 0 ≤ U) (hd : 0 ≤ d) : 0 ≤ kern U d := by
  unfold kern; split_ifs
  · exact hU
  · exact le_min hU (by positivity)

lemma kern_mono {U U' d : ℝ} (h : U ≤ U') : kern U d ≤ kern U' d := by
  unfold kern; split_ifs
  · exact h
  · exact min_le_min_right _ h

/-- Exponential sums over a progression in an interval. -/
lemma ap_exp_le (lo hi q r : ℕ) (hq : 1 ≤ q) (φ : ℝ) :
    ‖∑ b ∈ (Ico lo hi).filter (fun b => b % q = r % q), eC (φ * b)‖ ≤
      kern (((hi - lo : ℕ) : ℝ) / q + 2) (distInt ((q : ℝ) * φ)) := by
  have hcnt : ‖∑ b ∈ (Ico lo hi).filter (fun b => b % q = r % q), eC (φ * b)‖ ≤
      ((hi - lo : ℕ) : ℝ) / q + 2 := by
    refine le_trans (norm_sum_le _ _) ?_
    simp_rw [eC_norm, sum_const, nsmul_eq_mul, mul_one]
    have h1 := card_filter_mod_le lo hi q (by omega) {r % q}
    have h2 : (Ico lo hi).filter (fun b => b % q ∈ ({r % q} : Finset ℕ)) =
        (Ico lo hi).filter (fun b => b % q = r % q) := by
      ext b; simp
    rw [h2, card_singleton, mul_one] at h1
    have h3 : (((hi - lo) / q : ℕ) : ℝ) ≤ ((hi - lo : ℕ) : ℝ) / q := Nat.cast_div_le
    have h4 : (((Ico lo hi).filter (fun b => b % q = r % q)).card : ℝ) ≤ ((hi - lo) / q + 2 : ℕ) := by
      exact_mod_cast h1
    push_cast at h4; linarith
  unfold kern
  split_ifs with hd
  · exact hcnt
  · exact le_min hcnt (ap_geom lo hi q r hq φ hd)

/-- Abel summation on `[lo, hi)`. -/
lemma abel_Ico (w : ℕ → ℝ) (hw : Monotone w) (hw0 : 0 ≤ w 0) (c : ℕ → ℂ) (lo hi : ℕ)
    (hlo : 1 ≤ lo) (hlh : lo ≤ hi) (M : ℝ)
    (hM : ∀ K, lo ≤ K → K ≤ hi → ‖∑ b ∈ Ico lo K, c b‖ ≤ M) :
    ‖∑ b ∈ Ico lo hi, ((w b : ℝ) : ℂ) * c b‖ ≤ 2 * w hi * M := by
  have h := H1AVinogradov.abel_bound (fun k => w (lo + k - 1)) (fun i j hij => hw (by omega))
    (hw0.trans (hw (Nat.zero_le _))) (fun k => c (lo + k - 1)) (hi - lo) M (by
      intro K hK
      have := hM (lo + K) (by omega) (by omega)
      rw [sum_Ico_eq_sum_range, show lo + K - lo = K by omega] at this
      have e : ∑ i ∈ range K, c (lo + (i + 1) - 1) = ∑ k ∈ range K, c (lo + k) :=
        sum_congr rfl fun i _ => by rw [show lo + (i + 1) - 1 = lo + i by omega]
      rw [e]; exact this)
  have e : ∑ b ∈ Ico lo hi, ((w b : ℝ) : ℂ) * c b =
      ∑ k ∈ range (hi - lo), ((w (lo + (k + 1) - 1) : ℝ) : ℂ) * c (lo + (k + 1) - 1) := by
    rw [sum_Ico_eq_sum_range]
    exact sum_congr rfl fun k _ => by rw [show lo + (k + 1) - 1 = lo + k by omega]
  rw [e]
  refine le_trans h ?_
  have : w (lo + (hi - lo) - 1) ≤ w hi := hw (by omega)
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM lo le_rfl hlh)
  nlinarith

lemma ceil_le_iff {X a b : ℕ} (ha : 1 ≤ a) : X ≤ a * b ↔ (X + a - 1) / a ≤ b := by
  rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
  generalize a * b = t; omega

lemma lt_ceil_iff {Z a b : ℕ} (ha : 1 ≤ a) : a * b < Z ↔ b < (Z + a - 1) / a := by
  rw [Nat.lt_iff_add_one_le (m := b), Nat.le_div_iff_mul_le (by omega), add_mul, one_mul,
    mul_comm b a]
  generalize a * b = t; omega

/-- The progression set `S = {m ∈ [X, X+Y) : m ≡ x (q)}`. -/
def apS (X Y q x : ℕ) : Finset ℕ := (Ico X (X + Y)).filter (fun m => m % q = x % q)

/-- `(a, q) = 1` is forced by a solution of `ab ≡ x (q)` with `(x, q) = 1`. -/
lemma coprime_of_mul_mod {a b q x : ℕ} (hx : Nat.Coprime x q) (h : (a * b) % q = x % q) :
    Nat.Coprime a q := by
  rw [Nat.coprime_iff_gcd_eq_one]
  set d := Nat.gcd a q
  have hd1 : d ∣ a * b := Dvd.dvd.mul_right (Nat.gcd_dvd_left a q) b
  have hd2 : d ∣ q := Nat.gcd_dvd_right a q
  have hdx : d ∣ x := by
    have h1 : d ∣ (a * b) % q := (Nat.dvd_mod_iff hd2).2 hd1
    rw [h] at h1; exact (Nat.dvd_mod_iff hd2).1 h1
  have := Nat.dvd_gcd hdx hd2
  rw [hx] at this
  exact Nat.dvd_one.1 this

/-- A single residue class: the solutions of `ab ≡ x (q)` in an interval. -/
lemma mul_mod_class {a q x b₀ : ℕ} (hcop : Nat.Coprime a q) (hb₀ : (a * b₀) % q = x % q) (b : ℕ) :
    (a * b) % q = x % q ↔ b % q = b₀ % q := by
  constructor
  · intro h
    have h1 : a * b ≡ a * b₀ [MOD q] := h.trans hb₀.symm
    exact Nat.ModEq.cancel_left_of_coprime (by rw [Nat.gcd_comm]; exact hcop) h1
  · intro h
    exact ((Nat.ModEq.mul_left a h).trans hb₀ : a * b ≡ x [MOD q])

/-- **Type I column bound.** -/
lemma colI {N X Y q x a : ℕ} (hX : 1 ≤ X) (hXY : X + Y ≤ N) (ha : 1 ≤ a) (hq : 1 ≤ q)
    (hx : Nat.Coprime x q) (w : ℕ → ℝ) (hw : Monotone w) (hw0 : 0 ≤ w 0) (φ : ℝ) :
    ‖∑ b ∈ (Icc 1 N).filter (fun b => a * b ∈ apS X Y q x), ((w b : ℝ) : ℂ) * eC (φ * b)‖ ≤
      2 * w N * kern ((Y : ℝ) / (a * q) + 3) (distInt ((q : ℝ) * φ)) := by
  set lo := (X + a - 1) / a with hlo
  set hi := (X + Y + a - 1) / a with hhi
  set d := distInt ((q : ℝ) * φ)
  have hM0 : 0 ≤ kern ((Y : ℝ) / (a * q) + 3) d := kern_nonneg (by positivity) (distInt_nonneg _)
  have hwN : 0 ≤ w N := hw0.trans (hw (Nat.zero_le _))
  have hset : (Icc 1 N).filter (fun b => a * b ∈ apS X Y q x) =
      (Ico lo hi).filter (fun b => (a * b) % q = x % q) := by
    ext b
    simp only [mem_filter, mem_Icc, mem_Ico, apS]
    rw [← ceil_le_iff ha, ← lt_ceil_iff ha]
    constructor
    · rintro ⟨-, ⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, h2⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨⟨?_, ?_⟩, ⟨h1, h2⟩, h3⟩
      · rcases Nat.eq_zero_or_pos b with hb | hb
        · subst hb; simp at h1; omega
        · exact hb
      · have : b ≤ a * b := Nat.le_mul_of_pos_left b ha
        omega
  rw [hset]
  by_cases hne : ((Ico lo hi).filter (fun b => (a * b) % q = x % q)).Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.1 hne, sum_empty, norm_zero]; positivity
  obtain ⟨b₀, hb₀⟩ := hne
  obtain ⟨hb₀I, hb₀c⟩ := mem_filter.1 hb₀
  have hcop := coprime_of_mul_mod hx hb₀c
  have hset2 : (Ico lo hi).filter (fun b => (a * b) % q = x % q) =
      (Ico lo hi).filter (fun b => b % q = b₀ % q) := by
    ext b; simp only [mem_filter]; rw [mul_mod_class hcop hb₀c]
  rw [hset2, sum_filter]
  have hlo1 : 1 ≤ lo := by
    rw [hlo]; exact (Nat.le_div_iff_mul_le ha).2 (by omega)
  have hlh : lo ≤ hi := by have := mem_Ico.1 hb₀I; omega
  have halo : X ≤ a * lo := (ceil_le_iff ha).2 le_rfl
  have hahi : a * hi ≤ X + Y + a - 1 := by rw [hhi, mul_comm]; exact Nat.div_mul_le_self _ _
  have hlen : ((hi - lo : ℕ) : ℝ) ≤ (Y : ℝ) / a + 1 := by
    have h1 : a * (hi - lo) < Y + a := by
      rw [Nat.mul_sub a hi lo]
      have : a * lo ≤ a * hi := Nat.mul_le_mul_left _ hlh
      generalize a * hi = P at *
      generalize a * lo = Q at *
      omega
    have h2 : ((a * (hi - lo) : ℕ) : ℝ) < (Y : ℝ) + a := by exact_mod_cast h1
    have haR : (0 : ℝ) < a := by exact_mod_cast ha
    push_cast at h2
    rw [div_add_one haR.ne', le_div_iff₀ haR]; linarith
  have hhiN : hi ≤ N := by
    rw [hhi, Nat.div_le_iff_le_mul_add_pred (by omega)]
    have : N ≤ a * N := Nat.le_mul_of_pos_left _ ha
    generalize a * N = P at *
    omega
  have e : ∀ b ∈ Ico lo hi, (if b % q = b₀ % q then ((w b : ℝ) : ℂ) * eC (φ * b) else 0) =
      ((w b : ℝ) : ℂ) * (if b % q = b₀ % q then eC (φ * b) else 0) := by
    intro b _; split_ifs <;> simp
  rw [sum_congr rfl e]
  refine le_trans (abel_Ico w hw hw0 _ lo hi hlo1 hlh (kern ((Y : ℝ) / (a * q) + 3) d) ?_) ?_
  · intro K hK1 hK2
    rw [← sum_filter]
    refine le_trans (ap_exp_le lo K q b₀ hq φ) (kern_mono ?_)
    have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have h1 : ((K - lo : ℕ) : ℝ) ≤ ((hi - lo : ℕ) : ℝ) := by exact_mod_cast (show K - lo ≤ hi - lo by omega)
    have h2 : ((K - lo : ℕ) : ℝ) / q ≤ ((Y : ℝ) / a + 1) / q :=
      div_le_div_of_nonneg_right (h1.trans hlen) (by positivity)
    have h3 : ((Y : ℝ) / a + 1) / q ≤ (Y : ℝ) / (a * q) + 1 := by
      rw [add_div, div_div]; have : 1 / (q : ℝ) ≤ 1 := by rw [div_le_one (by positivity)]; exact hqR
      linarith
    linarith
  · have := hw hhiN
    nlinarith

/-- `H_v = Σ_{k ≤ v} 1/(k+1)`. -/
def Hv (v : ℕ) : ℝ := ∑ k ∈ range (v + 1), 1 / ((k : ℝ) + 1)

lemma one_le_Hv (v : ℕ) : 1 ≤ Hv v := by
  unfold Hv
  calc (1 : ℝ) = 1 / ((0 : ℕ) + 1 : ℝ) := by norm_num
    _ ≤ _ := single_le_sum (f := fun k : ℕ => 1 / ((k : ℝ) + 1)) (fun _ _ => by positivity)
        (mem_range.2 (by omega))

lemma sum_dyadic_real (M : ℕ) (f : ℕ → ℝ) :
    ∑ b ∈ Icc 1 M, f b = ∑ j ∈ range (Nat.log 2 M + 1), ∑ b ∈ H1AVinogradov.blk M j, f b := by
  unfold H1AVinogradov.blk
  refine (sum_fiberwise_of_maps_to (g := fun b => Nat.log 2 b) ?_ f).symm
  intro b hb
  exact mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (mem_Icc.mp hb).2))

lemma sum_two_pow_le (M : ℕ) (hM : 1 ≤ M) : ∑ j ∈ range (Nat.log 2 M + 1), (2 : ℝ) ^ j ≤ 2 * M := by
  have h := geom_sum_eq (show (2 : ℝ) ≠ 1 by norm_num) (Nat.log 2 M + 1)
  rw [h]
  have h1 : (2 : ℝ) ^ Nat.log 2 M ≤ M := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  rw [pow_succ]; norm_num; linarith

/-- **Dyadic Type I sum.** -/
lemma typeI_sum (α : ℝ) (a₀ : ℤ) (v : ℕ) (hv : 2 ≤ v) (hcop : IsCoprime a₀ (v : ℤ))
    (happ : |α - a₀ / v| ≤ 1 / (v : ℝ) ^ 2) (Yq : ℝ) (hYq : 0 ≤ Yq) (M : ℕ) (F : ℕ → ℝ)
    (hF : ∀ a ∈ Icc 1 M, 0 ≤ F a ∧ F a ≤ kern (Yq / a + 3) (distInt ((a : ℝ) * α))) :
    ∑ a ∈ Icc 1 M, F a ≤
      ((Nat.log 2 M : ℝ) + 1) * (24 * Yq / v + 4 * v * Hv v + 6) + 112 * Hv v * M := by
  rcases Nat.eq_zero_or_pos M with hM0 | hM1
  · subst hM0; simp
    have := one_le_Hv v; positivity
  have hvR : (2 : ℝ) ≤ v := by exact_mod_cast hv
  have hH := one_le_Hv v
  rw [sum_dyadic_real]
  have hblock : ∀ j ∈ range (Nat.log 2 M + 1), ∑ a ∈ H1AVinogradov.blk M j, F a ≤
      24 * Yq / v + 4 * v * Hv v + 6 + 56 * Hv v * (2 : ℝ) ^ j := by
    intro j _
    set A := 2 ^ j with hA
    have hsub := H1AVinogradov.blk_sub M j
    have hApos : 1 ≤ A := Nat.one_le_two_pow
    have hmemI : ∀ a ∈ H1AVinogradov.blk M j, a ∈ Icc 1 M := fun a ha => (mem_filter.1 ha).1
    by_cases hsmall : 4 * A ≤ v
    · -- separated points far from 0
      have hδ : (0 : ℝ) < 1 / (2 * v) := by positivity
      have hb := H1ASpacing.separated_sum_bound_far (H1AVinogradov.blk M j) (fun a => (a : ℝ) * α) F
        (1 / (2 * v)) hδ
        (fun a ha => by
          have h1 := mem_Ico.1 (hsub ha)
          have := H1AVinogradov.dist_lower α a₀ v hv hcop happ (a : ℤ) (by omega) (by simp; omega)
          simpa using this)
        (fun a ha hd => le_trans (hF a (hmemI a ha)).2 (kern_le_inv hd))
        (fun a ha a' ha' hne => by
          have h1 := mem_Ico.1 (hsub ha); have h2 := mem_Ico.1 (hsub ha')
          have := H1AVinogradov.dist_lower α a₀ v hv hcop happ ((a : ℤ) - a') (by omega) (by omega)
          rw [show (a : ℝ) * α - (a' : ℝ) * α = (((a : ℤ) - a' : ℤ) : ℝ) * α by push_cast; ring]
          exact this)
      have hMv : ⌊1 / (2 * (1 / (2 * (v : ℝ))))⌋₊ + 1 = v + 1 := by
        have : 1 / (2 * (1 / (2 * (v : ℝ)))) = v := by field_simp
        rw [this, Nat.floor_natCast]
      rw [hMv] at hb
      have e2 : 2 / (1 / (2 * (v : ℝ))) = 4 * v := by field_simp; ring
      rw [e2, mul_zero, zero_add] at hb
      have h24 : 0 ≤ 24 * Yq / v := by positivity
      have h56 : 0 ≤ 56 * Hv v * (2 : ℝ) ^ j := by positivity
      unfold Hv at h56 ⊢; linarith
    · push Not at hsmall
      set U := Yq / A + 3 with hU
      have hbound := H1ASpacing.min_sum_dirichlet_gen α a₀ v hv hcop happ U (by positivity) (2 * A)
        (fun a => if a ∈ H1AVinogradov.blk M j then F a else 0) (by
          intro a _
          split_ifs with ha
          · have h1 := mem_Ico.1 (hsub ha)
            have haA : (A : ℝ) ≤ a := by exact_mod_cast h1.1
            refine ⟨le_trans (hF a (hmemI a ha)).2 (le_trans (kern_le_U _ _) ?_),
              fun hd => le_trans (hF a (hmemI a ha)).2 (kern_le_inv hd)⟩
            have : Yq / a ≤ Yq / A := div_le_div_of_nonneg_left hYq (by positivity) haA
            linarith
          · exact ⟨by positivity, fun hd => by positivity⟩)
      have hsum_eq : ∑ a ∈ Icc 1 (2 * A), (if a ∈ H1AVinogradov.blk M j then F a else 0) =
          ∑ a ∈ H1AVinogradov.blk M j, F a := by
        rw [← sum_filter]
        congr 1; ext a; simp only [mem_filter, mem_Icc]
        constructor
        · rintro ⟨-, h⟩; exact h
        · intro h; have := mem_Ico.1 (hsub h); exact ⟨⟨by omega, by omega⟩, h⟩
      rw [hsum_eq] at hbound
      refine le_trans hbound ?_
      -- numerics
      set w := v / 2 with hw
      have hw1 : 1 ≤ w := by omega
      have hwv : (v : ℝ) ≤ 3 * w := by
        have : v ≤ 3 * w := by omega
        exact_mod_cast this
      have hn1 : (((2 * A) / w : ℕ) : ℝ) ≤ 6 * A / v := by
        calc (((2 * A) / w : ℕ) : ℝ) ≤ ((2 * A : ℕ) : ℝ) / w := Nat.cast_div_le
          _ ≤ 6 * A / v := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            push_cast; nlinarith [(by positivity : (0 : ℝ) ≤ A)]
      have hAv : (v : ℝ) < 4 * A := by exact_mod_cast hsmall
      have hApR : (0 : ℝ) < A := by positivity
      have hYA : 2 * Yq / A ≤ 8 * Yq / v := by
        rw [div_le_div_iff₀ hApR (by positivity)]; nlinarith
      have e1 : (6 * A / v) * (2 * U) = 12 * Yq / v + 36 * A / v := by
        rw [hU]; field_simp; ring
      have h36 : 36 * (A : ℝ) / v ≤ 18 * A * Hv v := by
        have h2 : (2 : ℝ) ≤ Hv v * v := by nlinarith
        rw [div_le_iff₀ (by positivity)]; nlinarith
      have hfac : ((((2 * A) / w : ℕ) : ℝ) + 1) * (2 * U + 4 * v * Hv v) ≤
          (6 * A / v + 1) * (2 * U + 4 * v * Hv v) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      unfold Hv at hfac h36 ⊢
      set Hs := ∑ k ∈ range (v + 1), 1 / ((k : ℝ) + 1)
      have hHs : 1 ≤ Hs := hH
      have e3 : (6 * A / v) * (4 * v * Hs) = 24 * A * Hs := by field_simp; norm_num
      calc _ ≤ (6 * A / v + 1) * (2 * U + 4 * v * Hs) := hfac
        _ = (6 * A / v) * (2 * U) + (6 * A / v) * (4 * v * Hs) + 2 * U + 4 * v * Hs := by ring
        _ ≤ 24 * Yq / v + 4 * v * Hs + 6 + 56 * Hs * (A : ℝ) := by
            rw [e1, e3, hU]
            have : 2 * (Yq / A + 3) = 2 * Yq / A + 6 := by ring
            rw [this]
            have hy : 0 ≤ Yq / v := by positivity
            have hah : 0 ≤ (A : ℝ) * Hs := by positivity
            have : 12 * Yq / v + 2 * Yq / A ≤ 24 * Yq / v := by
              have : 12 * Yq / v = 12 * (Yq / v) := by ring
              have : 24 * Yq / v = 24 * (Yq / v) := by ring
              have : 8 * Yq / v = 8 * (Yq / v) := by ring
              linarith
            nlinarith
        _ = _ := by rw [hA]; push_cast; ring
  calc _ ≤ ∑ j ∈ range (Nat.log 2 M + 1), (24 * Yq / v + 4 * v * Hv v + 6 + 56 * Hv v * (2 : ℝ) ^ j) :=
        sum_le_sum hblock
    _ = ((Nat.log 2 M : ℝ) + 1) * (24 * Yq / v + 4 * v * Hv v + 6) +
          56 * Hv v * ∑ j ∈ range (Nat.log 2 M + 1), (2 : ℝ) ^ j := by
        rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum]; push_cast; ring
    _ ≤ _ := by
        have := sum_two_pow_le M hM1
        nlinarith

end

end LetterRed
