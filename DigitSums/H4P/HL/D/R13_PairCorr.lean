import DigitSums.H4P.HL.D.R10_PeluseStep

/-!
# Node R13 (Duet D): `lem:parseval-sharp` in its all-`y` form, and what it implies for R15

Paper: `notes/duet/out/lean-h4c/final-papers/v7.1/H4-final-v7.1.tex`, `lem:parseval-sharp`
(l.414–447) and its use at l.552–556.

The proof of `lem:parseval-sharp` begins (l.424): "Extending `|y| < X'` to all `y ∈ ℤ` adds only
nonnegative terms. By exact Parseval in `z, y ∈ ℤ` …". So what the lemma actually establishes is
the bound for the sum over **all** `y, z ∈ ℤ`. Expanding the square, that sum is exactly
`L^{-2} ∑_{t,t' ∈ [L]} c_f(q(t'-t))²`, where `c_f(h) = ∑_n f(n) f(n+h)` is the autocorrelation
of `f` (`sum_avgT_sq_eq`). We call this the **all-`y` form of R13** (`PairCorrMS`): it is the
statement the paper's proof (Parseval in `z, y`, the major/minor arc analysis) proves.

## What this file proves (all elementary, no new inputs)

* `sum_avgT_sq_eq` — the exact identity
  `∑_{y∈ℤ} ∑_{z∈ℤ} |L⁻¹ ∑_{t∈T} f(z+qt) f(z+qt+y)|² = L^{-2} ∑_{t,t'∈T} c_f(q(t'-t))²`
  for any finite `T` (sums over finite windows containing the supports).
* `sum_avgT_sq_le` — hence the same sum over any finite `Y, Z` is `≤` the right side.
* `sum_U1_le` — **the U¹ window, strip included**: for any set `X₀` of `x` (the whole window
  `[1 - qL, N]`, the interior or the boundary strip),
  `∑_y ∑_u N⁻¹ ∑_{x∈X₀} |E_{t∈[L]} F_{k,u}^{(y)}(x+qt)|² ≤ L^{-2} ∑_{t,t'∈[L]} c_f(q(t'-t))²`.
  The truncation `1_{[N]}` turns the `t`-range into a subset `T_x ⊆ [L]`, and each `t` lies in
  `T_x` for at most `N` values of `x`.
* `parsevalSharp_of_pairCorr`, `boundaryStrip_of_pairCorr`, `parsevalSum_of_pairCorr` — the
  all-`y` form of R13 implies R15's `ParsevalSharp` (R13 as R15 states it), R15's
  `BoundaryStrip` and `ParsevalSum`.
* `vbuGoal_of_childrenP`, `headline_of_childrenP` — R15 with R10 discharged by Peluse's theorem
  and the boundary strip discharged by R13: the headline from the PUBLISHED inputs (Selberg sieve,
  Siegel–Walfisz, Peluse, GRH-side Case1/Case2) and the three open children `SecondMoment`,
  `TransferT1` (R9) and `PairCorrMS` (R13, all-`y` form).

## Finding (BoundaryStrip)

v7.1 l.553 bounds the boundary strip of the `U¹_{q[L_0]}` window by `lem:majorant-m4` (R8).
That is not needed: the strip is bounded by the same quantity as the interior (`sum_U1_le`), so it
follows from the all-`y` form of R13 with no use of the majorant, for every `q` and `L` (no
condition `qL_0 ≤ N_*` either).
-/

open Finset Filter Topology Real
open H4P.SpecHL H4P.HL2a H4P.HL H4P.HL.C3

namespace H4P.HL.D.R13

open R15

/-- The autocorrelation `c_f(h) = ∑_{n∈S} f(n) f(n+h)` (for `f` vanishing off `S`). -/
noncomputable def corr (S : Finset ℤ) (f : ℤ → ℝ) (h : ℤ) : ℝ := ∑ n ∈ S, f n * f (n + h)

/-- The autocorrelation `c_f(h) = ∑_{n∈ℤ} f(n) f(n+h)` (a `finsum`). -/
noncomputable def corrZ (f : ℤ → ℝ) (h : ℤ) : ℝ := ∑ᶠ n : ℤ, f n * f (n + h)

/-- `L⁻¹ ∑_{t∈T} f(z+qt) f(z+qt+y)`. -/
noncomputable def avgT (q L : ℕ) (T : Finset ℕ) (f : ℤ → ℝ) (y z : ℤ) : ℝ :=
  (1 / (L : ℝ)) * ∑ t ∈ T, f (z + (q : ℤ) * t) * f (z + (q : ℤ) * t + y)

/-- `Ψ = L^{-2} ∑_{t,t'∈T} c(q t' - q t)²`. -/
noncomputable def PsiT (q L : ℕ) (T : Finset ℕ) (c : ℤ → ℝ) : ℝ :=
  (1 / (L : ℝ) ^ 2) * ∑ t ∈ T, ∑ t' ∈ T, c ((q : ℤ) * t' - (q : ℤ) * t) ^ 2

/-- Sum of a function vanishing off `S` over the shifted range `c + Y ⊇ S` (as in `HL_Parseval`). -/
theorem sum_add_window {M : Type*} [AddCommMonoid M] (S Y : Finset ℤ) (c : ℤ) (φ : ℤ → M)
    (hφ : ∀ z, z ∉ S → φ z = 0) (hY : ∀ z ∈ S, z - c ∈ Y) :
    ∑ y ∈ Y, φ (c + y) = ∑ z ∈ S, φ z := by
  rw [← sum_image (s := Y) (g := fun y => c + y) (f := φ)
    (fun a _ b _ hab => by simpa using hab)]
  symm
  refine sum_subset (fun z hz => mem_image.2 ⟨z - c, hY z hz, by ring⟩) ?_
  intro z _ hz
  exact hφ z hz

theorem PsiT_nonneg (q L : ℕ) (T : Finset ℕ) (c : ℤ → ℝ) : 0 ≤ PsiT q L T c := by
  unfold PsiT; positivity

theorem corrZ_eq (S : Finset ℤ) (f : ℤ → ℝ) (hf : ∀ n, n ∉ S → f n = 0) (h : ℤ) :
    corrZ f h = corr S f h := by
  unfold corrZ corr
  apply finsum_eq_sum_of_support_subset
  intro n hn
  rw [Function.mem_support] at hn
  by_contra hnS
  exact hn (by rw [hf n hnS, zero_mul])

/-- **The exact identity** behind "Parseval in `z, y`": for `f` vanishing off `S`, `Y ⊇ S - S`
and `Z ⊇ S - qT`, `∑_{y∈Y} ∑_{z∈Z} |avgT|² = L^{-2} ∑_{t,t'∈T} c_f(q(t'-t))²`. -/
theorem sum_avgT_sq_eq (S : Finset ℤ) (f : ℤ → ℝ) (hf : ∀ n, n ∉ S → f n = 0) (q L : ℕ)
    (T : Finset ℕ) (Y Z : Finset ℤ) (hY : ∀ a ∈ S, ∀ b ∈ S, b - a ∈ Y)
    (hZ : ∀ n ∈ S, ∀ t ∈ T, n - (q : ℤ) * t ∈ Z) :
    ∑ y ∈ Y, ∑ z ∈ Z, avgT q L T f y z ^ 2 = PsiT q L T (corr S f) := by
  have expand : ∀ y z, avgT q L T f y z ^ 2 = (1 / (L : ℝ) ^ 2) * ∑ t ∈ T, ∑ t' ∈ T,
      f (z + (q : ℤ) * t) * f (z + (q : ℤ) * t + y) *
        (f (z + (q : ℤ) * t') * f (z + (q : ℤ) * t' + y)) := by
    intro y z
    unfold avgT
    rw [mul_pow, sq (∑ t ∈ T, _), sum_mul_sum, one_div_pow]
  -- the `(t,t')` term
  have hterm : ∀ t ∈ T, ∀ t' ∈ T, ∑ y ∈ Y, ∑ z ∈ Z,
      f (z + (q : ℤ) * t) * f (z + (q : ℤ) * t + y) *
        (f (z + (q : ℤ) * t') * f (z + (q : ℤ) * t' + y)) =
      corr S f ((q : ℤ) * t' - (q : ℤ) * t) ^ 2 := by
    intro t ht t' _
    set h : ℤ := (q : ℤ) * t' - (q : ℤ) * t
    have hz : ∀ y, ∑ z ∈ Z, f (z + (q : ℤ) * t) * f (z + (q : ℤ) * t + y) *
        (f (z + (q : ℤ) * t') * f (z + (q : ℤ) * t' + y)) =
        ∑ n ∈ S, f n * f (n + y) * (f (n + h) * f (n + h + y)) := by
      intro y
      rw [← sum_add_window S Z ((q : ℤ) * t)
        (fun n => f n * f (n + y) * (f (n + h) * f (n + h + y)))
        (fun n hn => by simp only [hf n hn, zero_mul]) (fun n hn => hZ n hn t ht)]
      refine sum_congr rfl fun z _ => ?_
      have e1 : z + (q : ℤ) * t = (q : ℤ) * t + z := by ring
      have e2 : z + (q : ℤ) * t' = (q : ℤ) * t + z + h := by simp only [h]; ring
      rw [e1, e2]
    simp only [hz]
    rw [sum_comm]
    have hy : ∀ n ∈ S, ∑ y ∈ Y, f n * f (n + y) * (f (n + h) * f (n + h + y)) =
        f n * f (n + h) * corr S f h := by
      intro n hn
      have hw := sum_add_window S Y n (fun m => f m * f (m + h))
        (fun m hm => by simp only [hf m hm, zero_mul]) (fun m hm => hY n hn m hm)
      unfold corr
      rw [← hw, mul_sum]
      refine sum_congr rfl fun y _ => ?_
      rw [show n + y + h = n + h + y by ring]; ring
    rw [sum_congr rfl hy, ← sum_mul]
    unfold corr; ring
  -- reorder `∑_y ∑_z ∑_t ∑_t'` to `∑_t ∑_t' ∑_y ∑_z`
  have hmain : ∑ y ∈ Y, ∑ z ∈ Z, ∑ t ∈ T, ∑ t' ∈ T,
        f (z + (q : ℤ) * t) * f (z + (q : ℤ) * t + y) *
          (f (z + (q : ℤ) * t') * f (z + (q : ℤ) * t' + y)) =
      ∑ t ∈ T, ∑ t' ∈ T, corr S f ((q : ℤ) * t' - (q : ℤ) * t) ^ 2 := by
    calc ∑ y ∈ Y, ∑ z ∈ Z, ∑ t ∈ T, ∑ t' ∈ T,
          f (z + (q : ℤ) * t) * f (z + (q : ℤ) * t + y) *
            (f (z + (q : ℤ) * t') * f (z + (q : ℤ) * t' + y))
        = ∑ y ∈ Y, ∑ t ∈ T, ∑ t' ∈ T, ∑ z ∈ Z,
          f (z + (q : ℤ) * t) * f (z + (q : ℤ) * t + y) *
            (f (z + (q : ℤ) * t') * f (z + (q : ℤ) * t' + y)) := by
          refine sum_congr rfl fun y _ => ?_
          rw [sum_comm]
          exact sum_congr rfl fun t _ => sum_comm
      _ = ∑ t ∈ T, ∑ t' ∈ T, ∑ y ∈ Y, ∑ z ∈ Z,
          f (z + (q : ℤ) * t) * f (z + (q : ℤ) * t + y) *
            (f (z + (q : ℤ) * t') * f (z + (q : ℤ) * t' + y)) := by
          rw [sum_comm]
          exact sum_congr rfl fun t _ => sum_comm
      _ = _ := sum_congr rfl fun t ht => sum_congr rfl fun t' ht' => hterm t ht t' ht'
  unfold PsiT
  simp only [expand]
  rw [← hmain, mul_sum]
  exact sum_congr rfl fun y _ => by rw [mul_sum]

/-- The same sum over **any** finite `Y, Z` is at most `L^{-2} ∑_{t,t'∈T} c_f(q(t'-t))²`
("extending to all `y, z` adds only nonnegative terms"). -/
theorem sum_avgT_sq_le (S : Finset ℤ) (f : ℤ → ℝ) (hf : ∀ n, n ∉ S → f n = 0) (q L : ℕ)
    (T : Finset ℕ) (Y Z : Finset ℤ) :
    ∑ y ∈ Y, ∑ z ∈ Z, avgT q L T f y z ^ 2 ≤ PsiT q L T (corr S f) := by
  classical
  set Y' := Y ∪ (S ×ˢ S).image (fun p => p.2 - p.1)
  set Z' := Z ∪ (S ×ˢ T).image (fun p => p.1 - (q : ℤ) * p.2)
  have hY : ∀ a ∈ S, ∀ b ∈ S, b - a ∈ Y' := fun a ha b hb =>
    mem_union_right _ (mem_image.2 ⟨(a, b), mem_product.2 ⟨ha, hb⟩, rfl⟩)
  have hZ : ∀ n ∈ S, ∀ t ∈ T, n - (q : ℤ) * t ∈ Z' := fun n hn t ht =>
    mem_union_right _ (mem_image.2 ⟨(n, t), mem_product.2 ⟨hn, ht⟩, rfl⟩)
  rw [← sum_avgT_sq_eq S f hf q L T Y' Z' hY hZ]
  calc ∑ y ∈ Y, ∑ z ∈ Z, avgT q L T f y z ^ 2 ≤ ∑ y ∈ Y', ∑ z ∈ Z, avgT q L T f y z ^ 2 :=
        sum_le_sum_of_subset_of_nonneg subset_union_left fun _ _ _ =>
          sum_nonneg fun _ _ => sq_nonneg _
    _ ≤ _ := sum_le_sum fun y _ =>
        sum_le_sum_of_subset_of_nonneg subset_union_left fun _ _ _ => sq_nonneg _

/-! ## The `U¹_{q[L]}` window of `F_{k,u}^{(y)}`, boundary strip included -/

/-- **The U¹ window is controlled by `Ψ`, strip included.** For `f` vanishing off `S`, any `N, q, L`,
any finite sets `X₀` (of `x`), `Y`, `U`:
`∑_{y∈Y} ∑_{u∈U} N⁻¹ ∑_{x∈X₀} |L⁻¹ ∑_{t∈[L]} F_u^{(y)}(x+qt)|² ≤ L^{-2} ∑_{t,t'∈[L]} c_f(q(t'-t))²`,
where `F_u^{(y)}(n) = f(u+n) f(u+n+y) 1_{[N]}(n)`. -/
theorem sum_U1_le (S : Finset ℤ) (f : ℤ → ℝ) (hf : ∀ n, n ∉ S → f n = 0) (N q L : ℕ)
    (X0 Y U : Finset ℤ) :
    ∑ y ∈ Y, ∑ u ∈ U, (1 / (N : ℝ)) * ∑ x ∈ X0,
        avgL q L (fun n => f (u + n) * f (u + n + y) * indN N n) x ^ 2 ≤
      PsiT q L (Icc 1 L) (corr S f) := by
  classical
  set P : ℤ → ℕ → Prop := fun x t => 1 ≤ x + (q : ℤ) * t ∧ x + (q : ℤ) * t ≤ N
  set Tx : ℤ → Finset ℕ := fun x => (Icc 1 L).filter (fun t => P x t)
  have hPsi0 := PsiT_nonneg q L (Icc 1 L) (corr S f)
  -- the truncated average is an `avgT` over `T_x`
  have havg : ∀ y u x, avgL q L (fun n => f (u + n) * f (u + n + y) * indN N n) x =
      avgT q L (Tx x) f y (u + x) := by
    intro y u x
    unfold avgL avgT
    congr 1
    rw [sum_filter]
    refine sum_congr rfl fun t _ => ?_
    unfold indN
    have hP : (1 ≤ x + (q : ℤ) * t ∧ x + (q : ℤ) * t ≤ N) ↔ P x t := Iff.rfl
    by_cases h : P x t
    · rw [if_pos h]
      beta_reduce
      rw [if_pos (hP.2 h), mul_one, show u + (x + (q : ℤ) * t) = u + x + (q : ℤ) * t by ring]
    · rw [if_neg h]
      beta_reduce
      rw [if_neg (fun h' => h (hP.1 h')), mul_zero]
  -- per `x`
  have hx : ∀ x, ∑ y ∈ Y, ∑ u ∈ U,
      avgL q L (fun n => f (u + n) * f (u + n + y) * indN N n) x ^ 2 ≤
      PsiT q L (Tx x) (corr S f) := by
    intro x
    refine le_trans (le_of_eq ?_) (sum_avgT_sq_le S f hf q L (Tx x) Y (U.image (· + x)))
    refine sum_congr rfl fun y _ => ?_
    rw [sum_image (fun a _ b _ hab => by simpa using hab)]
    exact sum_congr rfl fun u _ => by rw [havg]
  -- counting: each `t` lies in `T_x` for at most `N` values of `x`
  set G : ℕ → ℝ := fun t => ∑ t' ∈ Icc 1 L, corr S f ((q : ℤ) * t' - (q : ℤ) * t) ^ 2
  have hG0 : ∀ t, 0 ≤ G t := fun t => sum_nonneg fun _ _ => sq_nonneg _
  have hPx : ∀ x, PsiT q L (Tx x) (corr S f) ≤
      (1 / (L : ℝ) ^ 2) * ∑ t ∈ Icc 1 L, if P x t then G t else 0 := by
    intro x
    unfold PsiT
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← sum_filter]
    exact sum_le_sum fun t _ => sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      fun _ _ _ => sq_nonneg _
  have hcard : ∀ t : ℕ, ((#(X0.filter fun x => P x t) : ℕ) : ℝ) ≤ N := by
    intro t
    have hsub : X0.filter (fun x => P x t) ⊆ Icc (1 - (q : ℤ) * t) (N - (q : ℤ) * t) := by
      intro x hx
      obtain ⟨_, h1, h2⟩ := mem_filter.1 hx
      exact mem_Icc.2 ⟨by linarith, by linarith⟩
    have hc := card_le_card hsub
    rw [Int.card_Icc] at hc
    have : (N - (q : ℤ) * t + 1 - (1 - (q : ℤ) * t)).toNat = N := by omega
    rw [this] at hc
    exact_mod_cast hc
  have hcount : ∑ x ∈ X0, PsiT q L (Tx x) (corr S f) ≤ N * PsiT q L (Icc 1 L) (corr S f) := by
    calc ∑ x ∈ X0, PsiT q L (Tx x) (corr S f)
        ≤ ∑ x ∈ X0, (1 / (L : ℝ) ^ 2) * ∑ t ∈ Icc 1 L, if P x t then G t else 0 :=
          sum_le_sum fun x _ => hPx x
      _ = (1 / (L : ℝ) ^ 2) * ∑ t ∈ Icc 1 L, ((#(X0.filter fun x => P x t) : ℕ) : ℝ) * G t := by
          rw [← mul_sum, sum_comm]
          congr 1
          refine sum_congr rfl fun t _ => ?_
          rw [← sum_filter, sum_const, nsmul_eq_mul]
      _ ≤ (1 / (L : ℝ) ^ 2) * ∑ t ∈ Icc 1 L, (N : ℝ) * G t := by
          refine mul_le_mul_of_nonneg_left (sum_le_sum fun t _ => ?_) (by positivity)
          exact mul_le_mul_of_nonneg_right (hcard t) (hG0 t)
      _ = N * PsiT q L (Icc 1 L) (corr S f) := by
          unfold PsiT; rw [← mul_sum]; ring
  -- assemble
  calc ∑ y ∈ Y, ∑ u ∈ U, (1 / (N : ℝ)) * ∑ x ∈ X0,
        avgL q L (fun n => f (u + n) * f (u + n + y) * indN N n) x ^ 2
      = (1 / (N : ℝ)) * ∑ x ∈ X0, ∑ y ∈ Y, ∑ u ∈ U,
          avgL q L (fun n => f (u + n) * f (u + n + y) * indN N n) x ^ 2 := by
        simp only [mul_sum]
        conv_lhs => arg 2; ext y; rw [sum_comm]
        exact sum_comm
    _ ≤ (1 / (N : ℝ)) * ∑ x ∈ X0, PsiT q L (Tx x) (corr S f) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => hx x) (by positivity)
    _ ≤ (1 / (N : ℝ)) * (N * PsiT q L (Icc 1 L) (corr S f)) :=
        mul_le_mul_of_nonneg_left hcount (by positivity)
    _ ≤ PsiT q L (Icc 1 L) (corr S f) := by
        by_cases hN : (N : ℝ) = 0
        · rw [hN]; simp [hPsi0]
        · rw [← mul_assoc, one_div_mul_cancel hN, one_mul]

/-! ## In the objects of R15 -/

/-- The support window `[1, 2^{d+1} X']` of `f = (Λ̃_k - 1) 1_{(X', C_d X']}` (`C_d = 2^{d+1}`). -/
noncomputable def Sf (d w : ℕ) (X : ℝ) : Finset ℤ := Icc (1 : ℤ) ⌊2 ^ (d + 1) * Xp w X⌋₊

theorem fZ_support (d k w b r : ℕ) (X : ℝ) (hX : 0 < X) :
    ∀ n, n ∉ Sf d w X → fZ d k w b r X n = 0 := by
  intro n hn
  unfold fZ C3.R5BU.fbu
  rw [if_neg, mul_zero]
  rintro ⟨h1, h2⟩
  apply hn
  have hW : (0 : ℝ) < primorial w := by exact_mod_cast HL2a.primorial_pos w
  have hpos : (0 : ℝ) < X / primorial w := div_pos hX hW
  have hn1 : 1 ≤ n.toNat := by
    have : (0 : ℝ) < n.toNat := lt_trans hpos h1
    exact_mod_cast this
  have hle : n.toNat ≤ ⌊2 ^ (d + 1) * Xp w X⌋₊ := Nat.le_floor (by unfold Xp; exact h2)
  rw [Sf, mem_Icc]
  constructor <;> omega

/-- **Node R13, all-`y` form (`lem:parseval-sharp`, l.414–447, as its proof establishes it from
l.424 on)**: for fixed `Q, B`, uniformly in `q = q' W^{b'}` (`1 ≤ q' ≤ Q`, `1 ≤ b' ≤ B`) and in the
data of l.531, with `L = L_0`,
`X'^{-2} ∑_{y∈ℤ} ∑_{z∈ℤ} |E_{t∈[L]} f(z+qt) f(z+qt+y)|² = X'^{-2} L^{-2} ∑_{t,t'∈[L]} c_f(q(t'-t))²
 = o(1)`, where `c_f(h) = ∑_{n∈ℤ} f(n) f(n+h)` and `f = (Λ̃_k - 1) 1_{(X', C_d X']}` (the first
equality is `sum_avgT_sq_eq`). -/
def PairCorrMS (K : KappaData) (κ : ℝ) (d k : ℕ) (η : ℝ) (w : ℝ → ℕ) : Prop :=
  ∀ Q B : ℕ, ∀ ε : ℝ, 0 < ε → EvU d η w fun X H b r =>
    ∀ q' ∈ Icc 1 Q, ∀ b' ∈ Icc 1 B,
      PsiT (q' * primorial (w X) ^ b') (L0 K κ k (w X) H) (Icc 1 (L0 K κ k (w X) H))
        (corrZ (fZ d k (w X) b r X)) ≤ ε * Xp (w X) X ^ 2

theorem FkU_eq (d k w : ℕ) (X : ℝ) (H b r : ℕ) (y u : ℤ) :
    FkU d k w X H b r y u =
      fun n => fZ d k w b r X (u + n) * fZ d k w b r X (u + n + y) * indN (Ns d w H) n := by
  funext n
  simp [FkU, locU, Fy]

/-- The all-`y` form of R13 implies R13 as R15 states it (`ParsevalSharp`, `|y| < X'`). -/
theorem parsevalSharp_of_pairCorr (K : KappaData) (κ : ℝ) (d k : ℕ) (η : ℝ) (w : ℝ → ℕ)
    (h : PairCorrMS K κ d k η w) : ParsevalSharp K κ d k η w := by
  intro Q B ε hε
  filter_upwards [h Q B ε hε, eventually_gt_atTop (0 : ℝ)] with X hX hX0
  intro H b r hval q' hq' b' hb' Z
  have hfs := fZ_support d k (w X) b r X hX0
  have hcorr : corrZ (fZ d k (w X) b r X) = corr (Sf d (w X) X) (fZ d k (w X) b r X) :=
    funext (corrZ_eq _ _ hfs)
  have hle := sum_avgT_sq_le (Sf d (w X) X) (fZ d k (w X) b r X) hfs (q' * primorial (w X) ^ b')
    (L0 K κ k (w X) H) (Icc 1 (L0 K κ k (w X) H)) (yWin (Xp (w X) X)) Z
  rw [← hcorr] at hle
  exact le_trans hle (hX H b r hval q' hq' b' hb')

/-- **The boundary strip (l.553) follows from the all-`y` form of R13** (no use of R8). -/
theorem boundaryStrip_of_pairCorr (K : KappaData) (κ : ℝ) (d k : ℕ) (η : ℝ) (w : ℝ → ℕ)
    (h : PairCorrMS K κ d k η w) : BoundaryStrip K κ d k η w := by
  intro Q B ε hε
  filter_upwards [h Q B ε hε, eventually_gt_atTop (0 : ℝ)] with X hX hX0
  intro H b r hval q' hq' b' hb'
  have hfs := fZ_support d k (w X) b r X hX0
  have hcorr : corrZ (fZ d k (w X) b r X) = corr (Sf d (w X) X) (fZ d k (w X) b r X) :=
    funext (corrZ_eq _ _ hfs)
  simp only [FkU_eq]
  refine le_trans (sum_U1_le (Sf d (w X) X) (fZ d k (w X) b r X) hfs (Ns d (w X) H)
    (q' * primorial (w X) ^ b') (L0 K κ k (w X) H) _ _ _) ?_
  rw [← hcorr]
  exact hX H b r hval q' hq' b' hb'

/-- The all-`y` form of R13 gives R15's `ParsevalSum` directly (whole `U¹` window). -/
theorem parsevalSum_of_pairCorr (K : KappaData) (κ : ℝ) (d k : ℕ) (η : ℝ) (w : ℝ → ℕ)
    (h : PairCorrMS K κ d k η w) : ParsevalSum K κ d k η w := by
  intro Q B ε hε
  filter_upwards [h Q B ε hε, eventually_gt_atTop (0 : ℝ)] with X hX hX0
  intro H b r hval q' hq' b' hb'
  have hfs := fZ_support d k (w X) b r X hX0
  have hcorr : corrZ (fZ d k (w X) b r X) = corr (Sf d (w X) X) (fZ d k (w X) b r X) :=
    funext (corrZ_eq _ _ hfs)
  simp only [U1sq, FkU_eq]
  refine le_trans (sum_U1_le (Sf d (w X) X) (fZ d k (w X) b r X) hfs (Ns d (w X) H)
    (q' * primorial (w X) ^ b') (L0 K κ k (w X) H) _ _ _) ?_
  rw [← hcorr]
  exact hX H b r hval q' hq' b' hb'

/-! ## R15 with R10 and the boundary strip discharged -/

/-- **The open children of R15 after this file**: under `eq:all-center-L2` at level `θ`, for
every `d ≥ 2`, `η ∈ (θ, 1/d]` and every choice `(e, B_b)` of Peluse's exponent and `b`-bound
(which [Pel20] does not make explicit), there are `KappaData` with `C_Pel ≥ e`, `B_Pel ≥ B_b`, an
admissible `κ` and `w(X) → ∞` with `W(X) ≤ log X`, such that every `k ∈ [1,d]` has
`SecondMoment` (Selberg sieve slot of l.534), `TransferT1` (R9 with R8) and `PairCorrMS`
(R13, all-`y` form). -/
def R15ChildrenP : Prop :=
  ∀ θ : ℝ, 0 ≤ θ → θ < 1 / 3 → AllCenterL2 θ →
    ∀ d : ℕ, 2 ≤ d → ∀ η : ℝ, θ < η → η ≤ 1 / (d : ℝ) → ∀ e : ℝ, ∀ Bb : ℕ,
      ∃ K : KappaData, e ≤ K.Cpel ∧ (Bb : ℝ) ≤ K.Bpel ∧ ∃ κ : ℝ, K.Admissible κ ∧
        ∃ w : ℝ → ℕ, Tendsto w atTop atTop ∧
          (∀ᶠ X : ℝ in atTop, (primorial (w X) : ℝ) ≤ Real.log X) ∧
          ∀ k ∈ Icc 1 d, SecondMoment d k η w ∧ TransferT1 K κ d k η w ∧ PairCorrMS K κ d k η w

/-- R15's child statements from Peluse's theorem (R10) and the three open children. -/
theorem r15Children_of_childrenP (hP : Inputs.PeluseThm33) (h : R15ChildrenP) : R15Children := by
  intro θ hθ0 hθ hL d hd η hθη hη
  obtain ⟨e, _, Bb, hstep⟩ := peluseStep_of_input hP d
  obtain ⟨K, hKC, hKB, κ, hκ, w, hw, hW, hk⟩ := h θ hθ0 hθ hL d hd η hθη hη e Bb
  refine ⟨K, κ, hκ, w, hw, hW, fun k hk' => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hk k hk'
  have hk'' := mem_Icc.1 hk'
  exact ⟨h1, h2, hstep K hKC hKB k hk''.1 hk''.2 η (lt_of_le_of_lt hθ0 hθη) w hW,
    parsevalSharp_of_pairCorr K κ d k η w h3, boundaryStrip_of_pairCorr K κ d k η w h3⟩

/-- **R15 → `VbuGoal`** from Peluse's theorem and the three open children. -/
theorem vbuGoal_of_childrenP (hP : Inputs.PeluseThm33) (h : R15ChildrenP) : VbuGoal :=
  vbuGoal_of_nodes (r15Children_of_childrenP hP h)

/-- **The headline** from the PUBLISHED inputs (Selberg upper sieve, Siegel–Walfisz, Peluse
[Pel20, Thm 3.3]), the GRH cases of `lem:grh-L2` and the open children `SecondMoment`,
`TransferT1` (R9), `PairCorrMS` (R13). -/
theorem headline_of_childrenP (hsieve : ∀ d : ℕ, 2 ≤ d → C3.Inputs.SelbergUpperSieve d)
    (hSW : Inputs.SiegelWalfisz) (hP : Inputs.PeluseThm33) (h : R15ChildrenP)
    (h1 : H4P.SpecHL.Inputs.DirichletGRH → Case1) (h2 : H4P.SpecHL.Inputs.DirichletGRH → Case2) :
    H4P.HL.C2.Stmt.MainGRH ∧ H4P.HL.C2.Stmt.MainGRH_natural ∧ H4P.HL.C2.Stmt.MainGRH_ae ∧
      H4P.HL.C2.Stmt.SmallDegree ∧ H4P.HL.C2.Stmt.SmallDegree_natural :=
  headline_of_R15Children hsieve hSW (r15Children_of_childrenP hP h) h1 h2

end H4P.HL.D.R13
