import Mathlib
import DigitSums.H1A.ColumnETK
import DigitSums.H1A.ColumnDecouple

/-!
# Equidistribution of one operand's block words on a progression piece (`ColumnEquid`)
-/

namespace ColumnCS

open Finset DigitSums.H1A.Spec DigitSums.H1A.InternalSpecs D40dSampler
open scoped BigOperators ComplexConjugate

noncomputable section

/-- The progression piece `{t₀ + s k : k < L}`. -/
def progPiece (t₀ s L : ℕ) : Finset ℕ := (range L).image (fun k => t₀ + s * k)

lemma progPiece_card {t₀ s L : ℕ} (hs : 0 < s) : (progPiece t₀ s L).card = L := by
  unfold progPiece
  rw [card_image_of_injective _ (fun k k' h => by
    have : s * k = s * k' := by simpa using h
    exact Nat.eq_of_mul_eq_mul_left hs this), card_range]

lemma progPiece_nonempty {t₀ s L : ℕ} (hL : 0 < L) : (progPiece t₀ s L).Nonempty :=
  (nonempty_range_iff.2 hL.ne').image _

/-- **Exponential sums on a progression piece.**  For `X t = a g t`, the average of
`e(Γ · X t)` over `t ∈ {t₀ + s k : k < L}` is at most `1/(2 L ‖a g s Γ‖)`. -/
lemma prog_avg_bound {t₀ s L : ℕ} (hs : 0 < s) (hL : 0 < L) (a g : ℕ) (Γ ε₀ : ℝ)
    (hε₀ : 0 < ε₀) (hd : ε₀ ≤ distInt ((a : ℝ) * ((g : ℝ) * s * Γ))) :
    ‖(∑ t ∈ progPiece t₀ s L, eC (((a * g * t : ℕ) : ℝ) * Γ)) / (progPiece t₀ s L).card‖ ≤
      1 / (2 * L * ε₀) := by
  rw [progPiece_card hs]
  have hinj : Set.InjOn (fun k => t₀ + s * k) (range L : Set ℕ) := fun k _ k' _ h => by
    have : s * k = s * k' := by simpa using h
    exact Nat.eq_of_mul_eq_mul_left hs this
  unfold progPiece
  rw [sum_image (fun k hk k' hk' h => hinj hk hk' h)]
  have e : ∀ k ∈ range L, eC (((a * g * (t₀ + s * k) : ℕ) : ℝ) * Γ) =
      eC (((a * g * t₀ : ℕ) : ℝ) * Γ) * eC ((k : ℝ) * ((a : ℝ) * ((g : ℝ) * s * Γ))) := by
    intro k _; rw [← eC_add]; congr 1; push_cast; ring
  rw [sum_congr rfl e, ← mul_sum, norm_div, norm_mul, eC_norm, one_mul, Complex.norm_natCast]
  have hdne : distInt ((a : ℝ) * ((g : ℝ) * s * Γ)) ≠ 0 := (lt_of_lt_of_le hε₀ hd).ne'
  have hb := (geom_sum_eC_bound L ((a : ℝ) * ((g : ℝ) * s * Γ))).2 hdne
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  rw [div_le_div_iff₀ hLr (by positivity)]
  calc ‖∑ k ∈ range L, eC ((k : ℝ) * ((a : ℝ) * ((g : ℝ) * s * Γ)))‖ * (2 * L * ε₀)
      ≤ 1 / (2 * distInt ((a : ℝ) * ((g : ℝ) * s * Γ))) * (2 * L * ε₀) :=
        mul_le_mul_of_nonneg_right hb (by positivity)
    _ ≤ 1 / (2 * ε₀) * (2 * L * ε₀) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact one_div_le_one_div_of_le (by positivity) (by linarith)
    _ = 1 * L := by field_simp

/-- **Exceptional slopes.**  For a finite family of nonzero frequencies `γ d` with
`γlo ≤ |γ d| ≤ γhi`, the number of `a ∈ [A, 2A)` with `‖a γ d‖ ≤ ε₀` for some `d` is at most
`#D · 6A (γhi + 1/A + ε₀ + ε₀/(A γlo))`. -/
lemma exceptional_slopes_card {κ : Type*} {A : ℕ} (hA : 1 ≤ A) (Dset : Finset κ) (γ : κ → ℝ)
    {γlo γhi ε₀ : ℝ} (hlo : 0 < γlo) (hγ : ∀ d ∈ Dset, γlo ≤ |γ d| ∧ |γ d| ≤ γhi)
    (hε0 : 0 ≤ ε₀) (hε1 : ε₀ ≤ 1 / 2) :
    (((Ico A (2 * A)).filter (fun a : ℕ => ∃ d ∈ Dset, distInt ((a : ℝ) * γ d) ≤ ε₀)).card : ℝ) ≤
      Dset.card * (6 * A * (γhi + 1 / A + ε₀ + ε₀ / (A * γlo))) := by
  classical
  have hAr : (1 : ℝ) ≤ A := by exact_mod_cast hA
  have hsub : (Ico A (2 * A)).filter (fun a : ℕ => ∃ d ∈ Dset, distInt ((a : ℝ) * γ d) ≤ ε₀) ⊆
      Dset.biUnion (fun d => (Ico A (2 * A)).filter (fun a : ℕ => distInt ((a : ℝ) * γ d) ≤ ε₀)) := by
    intro a ha
    obtain ⟨ha1, d, hd, hd2⟩ := mem_filter.1 ha
    exact mem_biUnion.2 ⟨d, hd, mem_filter.2 ⟨ha1, hd2⟩⟩
  have hone : ∀ d ∈ Dset, (((Ico A (2 * A)).filter
      (fun a : ℕ => distInt ((a : ℝ) * γ d) ≤ ε₀)).card : ℝ) ≤
        6 * A * (γhi + 1 / A + ε₀ + ε₀ / (A * γlo)) := by
    intro d hd
    obtain ⟨hl, hh⟩ := hγ d hd
    have hγ0 : γ d ≠ 0 := fun h => by rw [h, abs_zero] at hl; linarith
    have hcount := exceptional_row_count hA (β := γ d * A) hγ0 hε0 hε1
    have himg : (Ico A (2 * A)).filter (fun a : ℕ => distInt ((a : ℝ) * γ d) ≤ ε₀) =
        ((range A).filter (fun r : ℕ => distInt (γ d * (r : ℝ) + γ d * A) ≤ ε₀)).image
          (fun r => A + r) := by
      ext a
      simp only [mem_filter, mem_Ico, mem_image, mem_range]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        refine ⟨a - A, ⟨by omega, ?_⟩, by omega⟩
        have : ((a - A : ℕ) : ℝ) = (a : ℝ) - A := by rw [Nat.cast_sub h1]
        rw [this]; convert h3 using 2; ring
      · rintro ⟨r, ⟨hr, h3⟩, rfl⟩
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        convert h3 using 2; push_cast; ring
    rw [himg, card_image_of_injective _ (fun r r' h => by simpa using h)]
    have hAr0 : (0 : ℝ) < A := by linarith
    rw [div_le_iff₀ hAr0] at hcount
    have hmono : 6 * (|γ d| + 1 / (A : ℝ) + ε₀ + ε₀ / ((A : ℝ) * |γ d|)) ≤
        6 * (γhi + 1 / A + ε₀ + ε₀ / (A * γlo)) := by
      have : ε₀ / ((A : ℝ) * |γ d|) ≤ ε₀ / (A * γlo) :=
        div_le_div_of_nonneg_left hε0 (by positivity) (mul_le_mul_of_nonneg_left hl hAr0.le)
      linarith
    nlinarith
  calc _ ≤ ((Dset.biUnion (fun d => (Ico A (2 * A)).filter
          (fun a : ℕ => distInt ((a : ℝ) * γ d) ≤ ε₀))).card : ℝ) := by
        exact_mod_cast card_le_card hsub
    _ ≤ ∑ d ∈ Dset, (((Ico A (2 * A)).filter (fun a : ℕ => distInt ((a : ℝ) * γ d) ≤ ε₀)).card : ℝ) := by
        exact_mod_cast card_biUnion_le
    _ ≤ ∑ _d ∈ Dset, 6 * A * (γhi + 1 / A + ε₀ + ε₀ / (A * γlo)) := sum_le_sum hone
    _ = _ := by rw [sum_const, nsmul_eq_mul]

/-! ## Frequencies of separated components -/

/-- Upper bound for the frequency `∑_j d_j / 2^{q_j}`. -/
lemma freq_upper {m : ℕ} (q H : Fin m → ℕ) (d : Fin m → ℤ) (hdH : ∀ j, |d j| < H j) :
    |∑ j, (d j : ℝ) / 2 ^ q j| ≤ ∑ j, (H j : ℝ) / 2 ^ q j := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ q j)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have : |d j| ≤ H j := (hdH j).le
  exact_mod_cast (Int.cast_abs (R := ℝ) ▸ (by exact_mod_cast this : ((|d j| : ℤ) : ℝ) ≤ H j))

/-- **Separated components give nondegenerate frequencies**: if the tops `q_j` are distinct and
`2 m H_j 2^{q_i} ≤ 2^{q_j}` whenever `q_i < q_j`, then every nonzero `d` with `|d_j| < H_j`
has `|∑_j d_j/2^{q_j}| ≥ 2^{-(q_max+1)}`. -/
lemma freq_lower_supp {m : ℕ} (q H : Fin m → ℕ) (d : Fin m → ℤ)
    (hq : ∀ i j, d i ≠ 0 → d j ≠ 0 → q i = q j → i = j)
    (hsep : ∀ i j, d i ≠ 0 → d j ≠ 0 → q i < q j → 2 * m * H j * 2 ^ q i ≤ 2 ^ q j) (qmax : ℕ)
    (hqmax : ∀ j, q j ≤ qmax) (hd : d ≠ 0) (hdH : ∀ j, |d j| < H j) :
    1 / (2 : ℝ) ^ (qmax + 1) ≤ |∑ j, (d j : ℝ) / 2 ^ q j| := by
  classical
  have hS : (univ.filter (fun j => d j ≠ 0)).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty, filter_eq_empty_iff] at h
    exact hd (funext fun j => by simpa using h (mem_univ j))
  obtain ⟨i, hi, himin⟩ := exists_min_image _ q hS
  have hdi : d i ≠ 0 := (mem_filter.1 hi).2
  have hm : 0 < m := Fin.pos i
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hrest : ∀ j ∈ univ.erase i, |(d j : ℝ) / 2 ^ q j| ≤ 1 / (2 * m * 2 ^ q i) := by
    intro j hj
    have hji : j ≠ i := ne_of_mem_erase hj
    by_cases hdj : d j = 0
    · rw [hdj]; simp only [Int.cast_zero, zero_div, abs_zero]; positivity
    · have hle := himin j (mem_filter.2 ⟨mem_univ j, hdj⟩)
      have hlt : q i < q j := lt_of_le_of_ne hle (fun h => hji (hq i j hdi hdj h).symm)
      have hs := hsep i j hdi hdj hlt
      have hsr : 2 * (m : ℝ) * H j * 2 ^ q i ≤ 2 ^ q j := by exact_mod_cast hs
      have habs : |(d j : ℝ)| ≤ H j := by
        have := (hdH j).le; rw [← Int.cast_abs]; exact_mod_cast this
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ q j), div_le_div_iff₀ (by positivity)
        (by positivity)]
      calc |(d j : ℝ)| * (2 * m * 2 ^ q i) ≤ H j * (2 * m * 2 ^ q i) :=
            mul_le_mul_of_nonneg_right habs (by positivity)
        _ = 2 * (m : ℝ) * H j * 2 ^ q i := by ring
        _ ≤ 2 ^ q j := hsr
        _ = 1 * 2 ^ q j := (one_mul _).symm
  have hsum_rest : |∑ j ∈ univ.erase i, (d j : ℝ) / 2 ^ q j| ≤ 1 / (2 * 2 ^ q i) := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hrest).trans ?_)
    rw [sum_const, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin, nsmul_eq_mul]
    have : ((m - 1 : ℕ) : ℝ) ≤ m := by
      rw [Nat.cast_sub (by omega)]; linarith
    calc ((m - 1 : ℕ) : ℝ) * (1 / (2 * m * 2 ^ q i)) ≤ m * (1 / (2 * m * 2 ^ q i)) :=
          mul_le_mul_of_nonneg_right this (by positivity)
      _ = 1 / (2 * 2 ^ q i) := by field_simp
  have hmain : 1 / (2 : ℝ) ^ q i ≤ |(d i : ℝ) / 2 ^ q i| := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ q i)]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have : (1 : ℤ) ≤ |d i| := Int.one_le_abs hdi
    rw [← Int.cast_abs]; exact_mod_cast this
  rw [← add_sum_erase _ _ (mem_univ i)]
  have h1 : 1 / (2 : ℝ) ^ (qmax + 1) ≤ 1 / (2 * 2 ^ q i) := by
    have hp : (2 : ℝ) ^ (q i) ≤ 2 ^ qmax := pow_le_pow_right₀ (by norm_num) (hqmax i)
    apply one_div_le_one_div_of_le (by positivity)
    rw [pow_succ]; linarith
  have h2 : 1 / (2 * (2 : ℝ) ^ q i) = 1 / 2 ^ q i - 1 / (2 * 2 ^ q i) := by field_simp; ring
  set A0 := (d i : ℝ) / 2 ^ q i
  set B0 := ∑ j ∈ univ.erase i, (d j : ℝ) / 2 ^ q j
  have h3 : |A0| ≤ |A0 + B0| + |B0| := by
    calc |A0| = |(A0 + B0) + (-B0)| := by ring_nf
      _ ≤ |A0 + B0| + |-B0| := abs_add_le _ _
      _ = |A0 + B0| + |B0| := by rw [abs_neg]
  linarith

lemma freq_lower {m : ℕ} (q H : Fin m → ℕ) (hq : Function.Injective q)
    (hsep : ∀ i j, q i < q j → 2 * m * H j * 2 ^ q i ≤ 2 ^ q j) (qmax : ℕ)
    (hqmax : ∀ j, q j ≤ qmax) (d : Fin m → ℤ) (hd : d ≠ 0) (hdH : ∀ j, |d j| < H j) :
    1 / (2 : ℝ) ^ (qmax + 1) ≤ |∑ j, (d j : ℝ) / 2 ^ q j| :=
  freq_lower_supp q H d (fun _ _ _ _ h => hq h) (fun i j _ _ h => hsep i j h) qmax hqmax hd hdH

/-! ## Block words as bins -/

lemma blockWord_eq_binOf {b : ℕ} (lo hi : Fin b → ℕ) (j : Fin b) (hj : lo j ≤ hi j) (m : ℕ) :
    blockWord lo hi j m =
      ((binOf (2 ^ hi j) (2 ^ lo j) m : ℕ) : ZMod (2 ^ (hi j - lo j))) := by
  unfold blockWord binOf
  congr 1
  rw [show 2 ^ hi j = 2 ^ lo j * 2 ^ (hi j - lo j) by rw [← pow_add]; congr 1; omega,
    Nat.mod_mul_right_div_self]

/-! ## Conditional total variation from joint total variation -/

/-- **Conditioning on a complementary encoding.**  Suppose the operand's observed words form a
vector `V t ∈ Y`, the assigned coordinate is `X = f ∘ V` and the conditioning label is
`Z = g ∘ V`, where every `g`-fibre of `Y` is parametrized by `ZMod q` through `w` (so that the
uniform law on `Y` makes `X` uniform given `Z`).  Then the mean conditional total variation of
`X` given `Z` is at most twice the total variation of the law of `V` from uniform on `Y`. -/
theorem condTV_le_two_tv {β : Type*} [DecidableEq β] {q : ℕ} [NeZero q]
    (T : Finset ℕ) (hT : T.Nonempty) (Y : Finset β) (V : ℕ → β) (hV : ∀ t ∈ T, V t ∈ Y)
    (f : β → ZMod q) (g : β → ℕ) (w : ℕ → ZMod q → β)
    (hw1 : ∀ v ∈ Y, ∀ x, w (g v) x ∈ Y ∧ g (w (g v) x) = g v ∧ f (w (g v) x) = x)
    (hw2 : ∀ v ∈ Y, w (g v) (f v) = v) :
    condTV T (fun t => g (V t)) (fun t => f (V t)) ≤
      2 * ∑ v ∈ Y, |((T.filter (fun t => V t = v)).card : ℝ) / T.card - 1 / Y.card| := by
  classical
  set Z : ℕ → ℕ := fun t => g (V t) with hZ
  set X : ℕ → ZMod q := fun t => f (V t) with hX
  set n : β → ℝ := fun v => ((T.filter (fun t => V t = v)).card : ℝ) with hn
  have hTc : (0 : ℝ) < T.card := by exact_mod_cast hT.card_pos
  have hYne : Y.Nonempty := let ⟨t, ht⟩ := hT; ⟨V t, hV t ht⟩
  have hYc : (0 : ℝ) < Y.card := by exact_mod_cast hYne.card_pos
  set c0 : ℝ := (T.card : ℝ) / Y.card with hc0
  set G : ℕ → ℝ := fun z => ∑ x : ZMod q, |n (w z x) - c0| with hG
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hcardq : (univ : Finset (ZMod q)).card = q := by rw [card_univ, ZMod.card]
  -- (i) fibre counts
  have hi : ∀ ω ∈ T, ∀ x, (fib T Z ω).filter (fun t => X t = x) =
      T.filter (fun t => V t = w (Z ω) x) := by
    intro ω hω x
    ext t
    simp only [fib, mem_filter, hZ, hX]
    constructor
    · rintro ⟨⟨ht, hz⟩, hx⟩
      refine ⟨ht, ?_⟩
      rw [← hw2 (V t) (hV t ht), hz, hx]
    · rintro ⟨ht, hv⟩
      obtain ⟨_, h2, h3⟩ := hw1 (V ω) (hV ω hω) x
      exact ⟨⟨ht, by rw [hv, h2]⟩, by rw [hv, h3]⟩
  -- (ii) fibre sizes
  have hii : ∀ ω ∈ T, ((fib T Z ω).card : ℝ) = ∑ x : ZMod q, n (w (Z ω) x) := by
    intro ω hω
    rw [card_eq_sum_card_fiberwise (f := X) (t := univ) (fun _ _ => mem_coe.2 (mem_univ _))]
    push_cast
    exact sum_congr rfl fun x _ => by rw [hi ω hω x]
  -- (iii)-(iv) pointwise bound
  have hiv : ∀ ω ∈ T, ∑ x : ZMod q, |condDist T Z X ω x - 1 / (q : ℝ)| ≤
      2 / ((fib T Z ω).card : ℝ) * G (Z ω) := by
    intro ω hω
    have hN : (0 : ℝ) < (fib T Z ω).card := by exact_mod_cast fib_card_pos (Z := Z) hω
    set N : ℝ := ((fib T Z ω).card : ℝ)
    have hcd : ∀ x, condDist T Z X ω x = n (w (Z ω) x) / N := by
      intro x; unfold condDist; rw [hi ω hω x]
    have hNe : N = ∑ x : ZMod q, n (w (Z ω) x) := hii ω hω
    have hdev : |c0 - N / q| ≤ G (Z ω) / q := by
      rw [hNe]
      have : c0 - (∑ x : ZMod q, n (w (Z ω) x)) / q = (∑ x : ZMod q, (c0 - n (w (Z ω) x))) / q := by
        rw [sum_sub_distrib, sum_const, hcardq, nsmul_eq_mul]; field_simp
      rw [this, abs_div, abs_of_pos hq]
      apply div_le_div_of_nonneg_right _ hq.le
      refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun x _ => abs_sub_comm _ _))
    calc ∑ x : ZMod q, |condDist T Z X ω x - 1 / (q : ℝ)|
        = ∑ x : ZMod q, |n (w (Z ω) x) - N / q| / N := by
          refine sum_congr rfl fun x _ => ?_
          rw [hcd, show n (w (Z ω) x) / N - 1 / q = (n (w (Z ω) x) - N / q) / N by
            field_simp, abs_div, abs_of_pos hN]
      _ ≤ ∑ x : ZMod q, (|n (w (Z ω) x) - c0| + |c0 - N / q|) / N := by
          refine sum_le_sum fun x _ => div_le_div_of_nonneg_right ?_ hN.le
          calc |n (w (Z ω) x) - N / q| = |(n (w (Z ω) x) - c0) + (c0 - N / q)| := by ring_nf
            _ ≤ _ := abs_add_le _ _
      _ = (G (Z ω) + q * |c0 - N / q|) / N := by
          rw [← sum_div, sum_add_distrib, sum_const, hcardq, nsmul_eq_mul]
      _ ≤ (G (Z ω) + q * (G (Z ω) / q)) / N := by
          apply div_le_div_of_nonneg_right _ hN.le
          have := mul_le_mul_of_nonneg_left hdev hq.le
          linarith
      _ = 2 / N * G (Z ω) := by field_simp; ring
  -- (v) summing over fibres
  have hv : ∑ ω ∈ T, 2 / ((fib T Z ω).card : ℝ) * G (Z ω) = 2 * ∑ z ∈ T.image Z, G z := by
    rw [← sum_fiberwise_of_maps_to (g := Z) (t := T.image Z) (fun ω hω => mem_image_of_mem Z hω),
      mul_sum]
    refine sum_congr rfl fun z hz => ?_
    obtain ⟨ω0, hω0, rfl⟩ := mem_image.1 hz
    have hfe : ∀ ω ∈ T.filter (fun ω => Z ω = Z ω0), (fib T Z ω).card = (fib T Z ω0).card := by
      intro ω hω
      rw [fib_congr (mem_filter.1 hω).2]
    rw [sum_congr rfl fun ω hω => by rw [hfe ω hω, (mem_filter.1 hω).2]]
    rw [sum_const, nsmul_eq_mul]
    have : (T.filter (fun ω => Z ω = Z ω0)) = fib T Z ω0 := rfl
    rw [this]
    have hN : (0 : ℝ) < (fib T Z ω0).card := by exact_mod_cast fib_card_pos (Z := Z) hω0
    field_simp
  -- (vi) the parametrization is injective into `Y`
  have hvi : ∑ z ∈ T.image Z, G z ≤ ∑ v ∈ Y, |n v - c0| := by
    simp only [hG]
    rw [← sum_product' (f := fun z x => |n (w z x) - c0|)]
    have hinj : Set.InjOn (fun p : ℕ × ZMod q => w p.1 p.2) ((T.image Z ×ˢ (univ : Finset (ZMod q)) : Finset (ℕ × ZMod q)) : Set (ℕ × ZMod q)) := by
      rintro ⟨z, x⟩ hp ⟨z', x'⟩ hp' h
      obtain ⟨hp1, -⟩ := mem_product.1 (mem_coe.1 hp)
      obtain ⟨hp1', -⟩ := mem_product.1 (mem_coe.1 hp')
      obtain ⟨t, ht, rfl⟩ := mem_image.1 hp1
      obtain ⟨t', ht', rfl⟩ := mem_image.1 hp1'
      have e1 := hw1 (V t) (hV t ht) x
      have e2 := hw1 (V t') (hV t' ht') x'
      change w (g (V t)) x = w (g (V t')) x' at h
      have hz : g (V t) = g (V t') := by rw [← e1.2.1, ← e2.2.1, h]
      have hx : x = x' := by rw [← e1.2.2, ← e2.2.2, h]
      simp only [Prod.mk.injEq]
      exact ⟨hz, hx⟩
    rw [← sum_image (f := fun v => |n v - c0|) (fun p hp p' hp' h => hinj hp hp' h)]
    apply sum_le_sum_of_subset_of_nonneg
    · intro v hv
      obtain ⟨⟨z, x⟩, hp, rfl⟩ := mem_image.1 hv
      obtain ⟨hp1, -⟩ := mem_product.1 hp
      obtain ⟨t, ht, rfl⟩ := mem_image.1 hp1
      exact (hw1 (V t) (hV t ht) x).1
    · intro v _ _; exact abs_nonneg _
  -- (vii) conclude
  unfold condTV
  rw [div_le_iff₀ hTc]
  calc ∑ ω ∈ T, ∑ x : ZMod q, |condDist T Z X ω x - 1 / (q : ℝ)|
      ≤ ∑ ω ∈ T, 2 / ((fib T Z ω).card : ℝ) * G (Z ω) := sum_le_sum hiv
    _ = 2 * ∑ z ∈ T.image Z, G z := hv
    _ ≤ 2 * ∑ v ∈ Y, |n v - c0| := mul_le_mul_of_nonneg_left hvi (by norm_num)
    _ = 2 * ∑ v ∈ Y, |n v / T.card - 1 / Y.card| * T.card := by
        congr 1; refine sum_congr rfl fun v _ => ?_
        rw [show n v - c0 = (n v / T.card - 1 / Y.card) * T.card by
          simp only [hc0]; field_simp, abs_mul, abs_of_pos hTc]
    _ = _ := by rw [← sum_mul, mul_assoc]

/-! ## One operand, one slope, one progression piece -/

/-- Total-variation bound of `binned_tv_le`, as a function of the exponential-sum level `ε`. -/
def tvBound {m : ℕ} (Q H H' ρ : Fin m → ℕ) (ε : ℝ) : ℝ :=
  ∑ j, (2 * ((Q j : ℝ) ^ 2 / (8 * H j * (ρ j : ℝ) ^ 2)) + 2 * (4 / H' j + 4 * ε)) +
    (∏ j, (H j : ℝ)) * ε

/-- **Equidistribution of the component words of `a g t` on a progression piece**, for a slope
`a` that is good for every nonzero frequency of the box. Components are the bit ranges
`[p_j, q_j)`. -/
theorem prog_binned_tv {m : ℕ} (p q H H' ρ : Fin m → ℕ) (hpq : ∀ j, p j ≤ q j)
    (hH : ∀ j, 0 < H j) (hHQ : ∀ j, H j < 2 ^ q j)
    (hH' : ∀ j, 0 < H' j) (hH'R : ∀ j, H' j * 2 ^ (q j - p j) ≤ H j)
    (hρ : ∀ j, 0 < ρ j) (hρ7 : ∀ j, 7 * H' j * ρ j ≤ 2 ^ p j)
    {t₀ s L : ℕ} (hs : 0 < s) (hL : 0 < L) (a g : ℕ) (ε₀ : ℝ) (hε₀ : 0 < ε₀)
    (hgood : ∀ d : Fin m → ℤ, d ≠ 0 → (∀ j, |d j| < H j) →
      ε₀ ≤ distInt ((a : ℝ) * ((g : ℝ) * s * ∑ j, (d j : ℝ) / 2 ^ q j))) :
    ∑ y ∈ Fintype.piFinset (fun j => range (2 ^ (q j - p j))),
      |(((progPiece t₀ s L).filter (fun t =>
          binVec (fun j => 2 ^ q j) (fun j => 2 ^ p j) (fun _ => a * g * t) = y)).card : ℝ) /
          (progPiece t₀ s L).card - ∏ j, (1 / ((2 ^ (q j - p j) : ℕ) : ℝ))| ≤
      tvBound (fun j => 2 ^ q j) H H' ρ (1 / (2 * L * ε₀)) := by
  unfold tvBound
  refine binned_tv_le (fun j => 2 ^ q j) (fun j => 2 ^ p j) (fun j => 2 ^ (q j - p j)) H H' ρ
    (fun j => show 2 ^ q j = 2 ^ p j * 2 ^ (q j - p j) by rw [← pow_add, Nat.add_sub_cancel' (hpq j)])
    (fun j => by positivity) (fun j => by positivity) hH hHQ hH' hH'R hρ hρ7
    (progPiece t₀ s L) (progPiece_nonempty hL) (fun t _ => a * g * t) _ (by positivity) ?_
  intro d hd hdH
  have e : ∀ t ∈ progPiece t₀ s L, eC (∑ j, (d j : ℝ) * ((a * g * t : ℕ) : ℝ) / ((2 ^ q j : ℕ) : ℝ)) =
      eC (((a * g * t : ℕ) : ℝ) * ∑ j, (d j : ℝ) / 2 ^ q j) := by
    intro t _; congr 1; rw [mul_sum]; refine sum_congr rfl fun j _ => ?_; push_cast; ring
  rw [sum_congr rfl e]
  exact prog_avg_bound hs hL a g _ ε₀ hε₀ (hgood d hd hdH)

/-- **Conditional TV of one operand's assigned coordinate on a good slope.**  With the encoding
data `f, g, w` of `condTV_le_two_tv` on the component-word vectors, the mean conditional total
variation is at most `2 · tvBound(…, 1/(2Lε₀))`. -/
theorem prog_condTV_le {m : ℕ} (p q H H' ρ : Fin m → ℕ) (hpq : ∀ j, p j ≤ q j)
    (hH : ∀ j, 0 < H j) (hHQ : ∀ j, H j < 2 ^ q j)
    (hH' : ∀ j, 0 < H' j) (hH'R : ∀ j, H' j * 2 ^ (q j - p j) ≤ H j)
    (hρ : ∀ j, 0 < ρ j) (hρ7 : ∀ j, 7 * H' j * ρ j ≤ 2 ^ p j)
    {t₀ s L : ℕ} (hs : 0 < s) (hL : 0 < L) (a gg : ℕ) (ε₀ : ℝ) (hε₀ : 0 < ε₀)
    (hgood : ∀ d : Fin m → ℤ, d ≠ 0 → (∀ j, |d j| < H j) →
      ε₀ ≤ distInt ((a : ℝ) * ((gg : ℝ) * s * ∑ j, (d j : ℝ) / 2 ^ q j)))
    {k : ℕ} [NeZero k] (f : (Fin m → ℕ) → ZMod k) (g : (Fin m → ℕ) → ℕ)
    (w : ℕ → ZMod k → (Fin m → ℕ))
    (hw1 : ∀ v ∈ Fintype.piFinset (fun j => range (2 ^ (q j - p j))), ∀ x,
      w (g v) x ∈ Fintype.piFinset (fun j => range (2 ^ (q j - p j))) ∧
        g (w (g v) x) = g v ∧ f (w (g v) x) = x)
    (hw2 : ∀ v ∈ Fintype.piFinset (fun j => range (2 ^ (q j - p j))), w (g v) (f v) = v) :
    condTV (progPiece t₀ s L)
        (fun t => g (binVec (fun j => 2 ^ q j) (fun j => 2 ^ p j) (fun _ => a * gg * t)))
        (fun t => f (binVec (fun j => 2 ^ q j) (fun j => 2 ^ p j) (fun _ => a * gg * t))) ≤
      2 * tvBound (fun j => 2 ^ q j) H H' ρ (1 / (2 * L * ε₀)) := by
  classical
  set Y := Fintype.piFinset (fun j => range (2 ^ (q j - p j))) with hY
  have hV : ∀ t ∈ progPiece t₀ s L,
      binVec (fun j => 2 ^ q j) (fun j => 2 ^ p j) (fun _ => a * gg * t) ∈ Y := by
    intro t _
    exact Fintype.mem_piFinset.2 fun j => mem_range.2 (binOf_lt (Q := 2 ^ q j) (P := 2 ^ p j)
      (R := 2 ^ (q j - p j)) (by rw [← pow_add, Nat.add_sub_cancel' (hpq j)]) (by positivity)
      (by positivity) _)
  have h1 := condTV_le_two_tv (progPiece t₀ s L) (progPiece_nonempty hL) Y
    (fun t => binVec (fun j => 2 ^ q j) (fun j => 2 ^ p j) (fun _ => a * gg * t)) hV f g w hw1 hw2
  have h2 := prog_binned_tv p q H H' ρ hpq hH hHQ hH' hH'R hρ hρ7 hs hL (t₀ := t₀) a gg ε₀ hε₀ hgood
  have hYc : (1 : ℝ) / Y.card = ∏ j, (1 / ((2 ^ (q j - p j) : ℕ) : ℝ)) := by
    rw [hY, Fintype.card_piFinset]; simp only [card_range]; push_cast
    rw [one_div, ← prod_inv_distrib]; simp
  rw [hYc] at h1
  refine h1.trans ?_
  exact mul_le_mul_of_nonneg_left h2 (by norm_num)

/-! ## Exceptional slopes for a frequency box -/

/-- The nonzero frequency vectors of the box `|d_j| < H_j`. -/
def freqBox {m : ℕ} (H : Fin m → ℕ) : Finset (Fin m → ℤ) :=
  (Fintype.piFinset (fun j => Ioo (-(H j : ℤ)) (H j))).filter (fun d => d ≠ 0)

lemma mem_freqBox {m : ℕ} {H : Fin m → ℕ} {d : Fin m → ℤ} :
    d ∈ freqBox H ↔ d ≠ 0 ∧ ∀ j, |d j| < H j := by
  unfold freqBox
  simp only [mem_filter, Fintype.mem_piFinset, mem_Ioo, abs_lt]
  tauto

lemma card_freqBox_le {m : ℕ} (H : Fin m → ℕ) :
    ((freqBox H).card : ℝ) ≤ ∏ j, (2 * (H j : ℝ)) := by
  unfold freqBox
  calc ((((Fintype.piFinset (fun j => Ioo (-(H j : ℤ)) (H j))).filter (fun d => d ≠ 0)).card : ℕ) : ℝ)
      ≤ ((Fintype.piFinset (fun j => Ioo (-(H j : ℤ)) (H j))).card : ℝ) := by
        exact_mod_cast card_filter_le _ _
    _ = ∏ j, ((Ioo (-(H j : ℤ)) (H j)).card : ℝ) := by
        rw [Fintype.card_piFinset]; push_cast; rfl
    _ ≤ ∏ j, (2 * (H j : ℝ)) := by
        refine prod_le_prod₀ (fun j _ => by positivity) (fun j _ => ?_)
        rw [Int.card_Ioo]
        have : ((H j : ℤ) - -(H j : ℤ) - 1).toNat ≤ 2 * H j := by omega
        exact_mod_cast this

/-- **Exceptional slopes for separated components.**  With distinct component tops `q_j ≤ q_max`
separated as in `freq_lower`, the slopes `a ∈ [A,2A)` that are bad (`‖a g s Γ_d‖ ≤ ε₀`) for some
nonzero frequency `d` of the box number at most
`∏_j 2H_j · 6A (γhi + 1/A + ε₀ + ε₀/(A γlo))`, `γlo = g s 2^{-(q_max+1)}`,
`γhi = g s ∑_j H_j 2^{-q_j}`; every other slope satisfies the goodness hypothesis of
`prog_binned_tv`. -/
theorem exceptional_slopes_box {m : ℕ} (q H : Fin m → ℕ) (hq : Function.Injective q)
    (hsep : ∀ i j, q i < q j → 2 * m * H j * 2 ^ q i ≤ 2 ^ q j) (qmax : ℕ)
    (hqmax : ∀ j, q j ≤ qmax) {A : ℕ} (hA : 1 ≤ A) (g s : ℕ) (hg : 0 < g) (hs : 0 < s)
    {ε₀ : ℝ} (hε0 : 0 ≤ ε₀) (hε1 : ε₀ ≤ 1 / 2) :
    (((Ico A (2 * A)).filter (fun a : ℕ => ∃ d ∈ freqBox H,
        distInt ((a : ℝ) * ((g : ℝ) * s * ∑ j, (d j : ℝ) / 2 ^ q j)) ≤ ε₀)).card : ℝ) ≤
      (∏ j, (2 * (H j : ℝ))) * (6 * A * ((g : ℝ) * s * ∑ j, (H j : ℝ) / 2 ^ q j + 1 / A + ε₀ +
        ε₀ / (A * ((g : ℝ) * s / 2 ^ (qmax + 1))))) ∧
    ∀ a, ¬ (∃ d ∈ freqBox H, distInt ((a : ℝ) * ((g : ℝ) * s * ∑ j, (d j : ℝ) / 2 ^ q j)) ≤ ε₀) →
      ∀ d : Fin m → ℤ, d ≠ 0 → (∀ j, |d j| < H j) →
        ε₀ ≤ distInt ((a : ℝ) * ((g : ℝ) * s * ∑ j, (d j : ℝ) / 2 ^ q j)) := by
  have hgs : (0 : ℝ) < (g : ℝ) * s := by positivity
  constructor
  · have h := exceptional_slopes_card hA (freqBox H)
      (fun d => (g : ℝ) * s * ∑ j, (d j : ℝ) / 2 ^ q j)
      (γlo := (g : ℝ) * s / 2 ^ (qmax + 1)) (γhi := (g : ℝ) * s * ∑ j, (H j : ℝ) / 2 ^ q j)
      (by positivity) (fun d hd => by
        obtain ⟨hd0, hdH⟩ := mem_freqBox.1 hd
        rw [abs_mul, abs_of_pos hgs]
        constructor
        · have := freq_lower q H hq hsep qmax hqmax d hd0 hdH
          rw [div_eq_mul_one_div]
          exact mul_le_mul_of_nonneg_left this hgs.le
        · exact mul_le_mul_of_nonneg_left (freq_upper q H d hdH) hgs.le) hε0 hε1
    refine h.trans (mul_le_mul_of_nonneg_right (card_freqBox_le H) ?_)
    have : 0 ≤ (g : ℝ) * s * ∑ j, (H j : ℝ) / 2 ^ q j := by positivity
    positivity
  · intro a ha d hd hdH
    push Not at ha
    exact (ha d (mem_freqBox.2 ⟨hd, hdH⟩)).le

end

end ColumnCS
