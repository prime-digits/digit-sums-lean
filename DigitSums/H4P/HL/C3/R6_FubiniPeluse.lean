import Mathlib
import DigitSums.H4P.HL_YDiff

/-!
# Node R6 (Duet C3): the Fubini step `eq:fubini-peluse`

Paper: `notes/duet/out/lean-h4c/final-papers/v7.1/H4-final-v7.1.tex`, Section 3.4 (proof of
Theorem 1.2, bottom-up telescoping), lines 515–527, display `eq:fubini-peluse` at l.525; and the
interval identity behind `eq:y-m-avg` (l.336–341).

Set `H_*' = 2H'`, `N_* = W^{d-1}(H_*')^d`. Because `0 ≤ P_k(m) ≤ … ≤ P_d(m)` for `m ≥ 1` and
`P_d(m) ≤ N_*/2` for `1 ≤ m ≤ H'`, one has `(1 - P_d(m)/N_*)_+ ≥ 1/2` on `[1, H']`. Extending the
nonnegative `m`-sum from `[1,H']` to `[1,H_*']`, expanding the square with `y = x_2' - x_1'`, and
inserting the exact Fubini identity
`(1 - P_d(m)/N_*)_+ = N_*^{-1} ∑_{u∈ℤ} 1_{I_u}(x') ∏_{j=k}^d 1_{I_u}(x'+P_j(m))`, `I_u = (u,u+N_*]`,
gives (l.525)
```
  V_k^bu(X;b,r,w) ≤ (4/X') ∑_{|y|<X'} (1/X') ∑_{u∈(X'-N_*,2X']}
                     Λ^{N_*,H_*'}_{P_k,…,P_d}(F_{0,u}^{(y)}, F_{k,u}^{(y)}, …, F_{d,u}^{(y)}),
```
`F_{j,u}^{(y)}(n) = F_j^{(y)}(u+n) 1_{[N_*]}(n)`, `F_k^{(y)}(z) = f(z)f(z+y)`,
`F_j^{(y)}(z) = Λ̃_j(z)Λ̃_j(z+y)` (`j ≠ k`), and `Λ^{N,M}` Peluse's counting operator
[Pel20, display before Thm 3.3].

Contents.
* `interval_identity_card`, `interval_identity`, `interval_identity_finsum`: the exact
  identity `(1 - S/N)_+ = N^{-1} ∑_u 1_{I_u}(x) ∏_{j∈J} 1_{I_u}(x+s_j)` for shifts
  `0 ≤ s_j ≤ S = max_j s_j` (this is the identity of l.336 (`eq:y-m-avg`, top-down, `J = [1,k]`,
  `S = P_k(m)`) and of l.525 (bottom-up, `J = [k,d]`, `S = P_d(m)`)), over any finite `u`-range
  containing `[x-N, x-1]`, and over all of `ℤ` (`finsum`).
* `pelOp`: Peluse's operator, verbatim (`(NM)^{-1} ∑_{x∈ℤ} ∑_{y∈[M]} f_0(x) ∏_i f_i(x+P_i(y))`).
* `fubini_peluse_general`: `eq:fubini-peluse` for arbitrary real `Λ̃_0` supported on
  `(X',2X']`, arbitrary real `L_j`, integer shifts `P_j(m)` with `0 ≤ P_j ≤ P_{j_d}` on
  `[1,2H']` and `2P_{j_d} ≤ N` on `[1,H']`.
* `fubini_peluse`: the paper's statement with `P_j(m) = ((Wm+r)^j - r^j)/W`,
  `N_* = W^{d-1}(2H')^d`, `1 ≤ r ≤ W`, `2 ≤ d`, `1 ≤ k ≤ d`, `H' ≥ 3` (the paper's "for large
  `X`" is exactly the condition needed for `P_d(m) ≤ N_*/2` on `[1,H']`, which we prove from
  `H' ≥ 3`).
-/

open Finset

namespace H4P.HL.C3

/-! ## Indicators -/

/-- `1_{[N]}(n)`, `[N] = {1, …, N}`. -/
noncomputable def indN (N : ℕ) (n : ℤ) : ℝ := if 1 ≤ n ∧ n ≤ (N : ℤ) then 1 else 0

/-- `1_{I_u}(z)`, `I_u = (u, u+N]`. -/
noncomputable def indI (N : ℕ) (u z : ℤ) : ℝ := indN N (z - u)

lemma indN_nonneg (N : ℕ) (n : ℤ) : 0 ≤ indN N n := by
  unfold indN; split_ifs <;> norm_num

/-! ## The interval (Fubini) identity -/

/-- The summand of the interval identity is the indicator of `u ∈ [x+S-N, x-1]`. -/
lemma interval_summand {ι : Type*} (N : ℕ) (x : ℤ) (J : Finset ι) (s : ι → ℤ) (S : ℤ)
    (hs : ∀ j ∈ J, 0 ≤ s j ∧ s j ≤ S) (hS : ∃ j ∈ J, s j = S) (u : ℤ) :
    indI N u x * ∏ j ∈ J, indI N u (x + s j) =
      if u ∈ Icc (x + S - N) (x - 1) then 1 else 0 := by
  unfold indI indN
  rw [prod_boole, ite_zero_mul_ite_zero, one_mul]
  apply if_congr _ rfl rfl
  obtain ⟨j₀, hj₀, hj₀S⟩ := hS
  have hS0 : 0 ≤ S := hj₀S ▸ (hs j₀ hj₀).1
  rw [mem_Icc]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    have := (h3 j₀ hj₀).2
    rw [hj₀S] at this
    constructor <;> omega
  · rintro ⟨h1, h2⟩
    refine ⟨⟨by omega, by omega⟩, fun j hj => ?_⟩
    have := hs j hj
    constructor <;> omega

/-- **Interval identity, counting form.** For shifts `0 ≤ s_j ≤ S` (`j ∈ J`) with `S` attained,
and any finite `u`-range `U ⊇ [x-N, x-1]`,
`∑_{u∈U} 1_{I_u}(x) ∏_{j∈J} 1_{I_u}(x+s_j) = (N - S)_+`. -/
theorem interval_identity_card {ι : Type*} (N : ℕ) (x : ℤ) (J : Finset ι) (s : ι → ℤ) (S : ℤ)
    (hs : ∀ j ∈ J, 0 ≤ s j ∧ s j ≤ S) (hS : ∃ j ∈ J, s j = S)
    (U : Finset ℤ) (hU : Icc (x - N) (x - 1) ⊆ U) :
    ∑ u ∈ U, indI N u x * ∏ j ∈ J, indI N u (x + s j) = (((N : ℤ) - S).toNat : ℝ) := by
  obtain ⟨j₀, hj₀, hj₀S⟩ := hS
  have hS0 : 0 ≤ S := hj₀S ▸ (hs j₀ hj₀).1
  rw [sum_congr rfl fun u _ => interval_summand N x J s S hs ⟨j₀, hj₀, hj₀S⟩ u, sum_boole]
  have hsub : Icc (x + S - N) (x - 1) ⊆ U := fun u hu => hU (by
    simp only [mem_Icc] at hu ⊢; constructor <;> omega)
  rw [filter_mem_eq_inter, inter_eq_right.mpr hsub, Int.card_Icc]
  congr 2
  ring

/-- **Interval identity** (l.336 and l.525). For `N ≥ 1`, shifts `0 ≤ s_j ≤ S` (`j ∈ J`) with
`S = s_{j₀}` attained, and any finite `u`-range `U ⊇ [x-N, x-1]`:
`(1 - S/N)_+ = N^{-1} ∑_{u∈U} 1_{I_u}(x) ∏_{j∈J} 1_{I_u}(x+s_j)`. -/
theorem interval_identity {ι : Type*} (N : ℕ) (hN : 0 < N) (x : ℤ) (J : Finset ι)
    (s : ι → ℤ) (S : ℤ) (hs : ∀ j ∈ J, 0 ≤ s j ∧ s j ≤ S) (hS : ∃ j ∈ J, s j = S)
    (U : Finset ℤ) (hU : Icc (x - N) (x - 1) ⊆ U) :
    max (1 - (S : ℝ) / N) 0 = (1 / (N : ℝ)) * ∑ u ∈ U, indI N u x * ∏ j ∈ J, indI N u (x + s j) := by
  rw [interval_identity_card N x J s S hs hS U hU]
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have e : (((N : ℤ) - S).toNat : ℝ) = max ((N : ℝ) - S) 0 := by
    rw [← Int.cast_natCast, Int.toNat_eq_max]
    push_cast
    rfl
  have h1 : (1 : ℝ) - S / N = (1 / (N : ℝ)) * ((N : ℝ) - S) := by field_simp
  rw [e, h1, mul_max_of_nonneg _ _ (show (0 : ℝ) ≤ 1 / N by positivity), mul_zero]

/-- **Interval identity over all `u ∈ ℤ`** (the form printed at l.336 and l.525):
`(1 - S/N)_+ = N^{-1} ∑_{u∈ℤ} 1_{I_u}(x) ∏_{j∈J} 1_{I_u}(x+s_j)`. -/
theorem interval_identity_finsum {ι : Type*} (N : ℕ) (hN : 0 < N) (x : ℤ) (J : Finset ι)
    (s : ι → ℤ) (S : ℤ) (hs : ∀ j ∈ J, 0 ≤ s j ∧ s j ≤ S) (hS : ∃ j ∈ J, s j = S) :
    max (1 - (S : ℝ) / N) 0 = (1 / (N : ℝ)) * ∑ᶠ u : ℤ, indI N u x * ∏ j ∈ J, indI N u (x + s j) := by
  rw [finsum_eq_sum_of_support_subset (s := Icc (x - N) (x - 1))]
  · exact interval_identity N hN x J s S hs hS _ subset_rfl
  · intro u hu
    rw [Function.mem_support] at hu
    simp only [coe_Icc, Set.mem_Icc]
    unfold indI indN at hu
    by_contra hc
    apply hu
    rw [if_neg (by omega), zero_mul]

/-! ## Peluse's counting operator -/

/-- **Peluse's counting operator** [Pel20, §3, display just before Theorem 3.3] (the case
`ℓ = m`, no characters):
`Λ^{N,M}_{P_1,…,P_m}(f_0,…,f_m) = (NM)^{-1} ∑_{x∈ℤ} ∑_{y∈[M]} f_0(x) f_1(x+P_1(y)) ⋯ f_m(x+P_m(y))`,
with `[M] = {1,…,M}`. The polynomials are indexed by a finite set `J` (here `J = [k,d]`, so
`P_1,…,P_m` of [Pel20] are our `P_k,…,P_d`); the functions are real-valued (the paper's
`F_{j,u}^{(y)}` are real). -/
noncomputable def pelOp {ι : Type*} (N M : ℕ) (J : Finset ι) (P : ι → ℕ → ℤ) (f0 : ℤ → ℝ)
    (f : ι → ℤ → ℝ) : ℝ :=
  (1 / ((N : ℝ) * M)) * ∑ᶠ x : ℤ, ∑ y ∈ Icc 1 M, f0 x * ∏ i ∈ J, f i (x + P i y)

/-- For `f_0` supported on `[N]`, the `x`-sum in `pelOp` is over `[N]`. -/
lemma pelOp_eq_sum {ι : Type*} (N M : ℕ) (J : Finset ι) (P : ι → ℕ → ℤ) (f0 : ℤ → ℝ)
    (f : ι → ℤ → ℝ) (hf0 : ∀ x, x ∉ Icc (1 : ℤ) N → f0 x = 0) :
    pelOp N M J P f0 f =
      (1 / ((N : ℝ) * M)) * ∑ x ∈ Icc (1 : ℤ) N, ∑ y ∈ Icc 1 M, f0 x * ∏ i ∈ J, f i (x + P i y) := by
  unfold pelOp
  congr 1
  apply finsum_eq_sum_of_support_subset
  intro x hx
  by_contra hc
  apply hx
  have hc' : x ∉ Icc (1 : ℤ) N := fun h => hc (mem_coe.mpr h)
  simp only [hf0 x hc', zero_mul, sum_const_zero]

/-- The localisation `F_u(n) = F(u+n) 1_{[N]}(n)` (l.527). -/
noncomputable def locU (N : ℕ) (F : ℤ → ℝ) (u : ℤ) : ℤ → ℝ := fun n => F (u + n) * indN N n

/-- The `u`-range `(X' - N, 2X'] ∩ ℤ`. -/
noncomputable def uWin (X' : ℝ) (N : ℕ) : Finset ℤ := Ioc ⌊X' - N⌋ ⌊2 * X'⌋

/-! ## The Fubini step -/

open H4P.HL in
/-- For `x ∈ (X', 2X']`, `[x-N, x-1] ⊆ (X'-N, 2X']`. -/
lemma Icc_sub_uWin (X' : ℝ) (N : ℕ) (x : ℤ) (hx : x ∈ xWin X') :
    Icc (x - N) (x - 1) ⊆ uWin X' N := by
  intro u hu
  simp only [xWin, mem_Ioc] at hx
  simp only [mem_Icc] at hu
  simp only [uWin, mem_Ioc]
  constructor
  · have h1 := Int.floor_le (X' - N)
    have h2 := Int.lt_floor_add_one X'
    have h3 : ((⌊X'⌋ : ℤ) : ℝ) + 1 ≤ x := by exact_mod_cast hx.1
    have h4 : ((x : ℤ) : ℝ) - N ≤ u := by exact_mod_cast hu.1
    have : (⌊X' - N⌋ : ℝ) < u := by linarith
    exact_mod_cast this
  · omega

open H4P.HL in
/-- Expanding the square: `(∑_{x∈(X',2X']} G(x))^2 = ∑_{x} ∑_{|y|<X'} G(x) G(x+y)` for `G`
vanishing off `(X', 2X']`. -/
lemma sq_sum_eq_sum_shift (X' : ℝ) (G : ℤ → ℝ) (hG : ∀ x, x ∉ xWin X' → G x = 0) :
    (∑ x ∈ xWin X', G x) ^ 2 = ∑ x ∈ xWin X', ∑ y ∈ yWin X', G x * G (x + y) := by
  rw [sq, sum_mul]
  refine sum_congr rfl fun x hx => ?_
  rw [← mul_sum, sum_shift_window (xWin X') (yWin X') x G hG
    (fun z hz => xWin_sub_mem X' x z hx hz)]

open H4P.HL in
/-- **`eq:fubini-peluse` (l.525), general form.** Let `X' > 0` real, `H', N ∈ ℕ`, `N ≥ 1`,
`J` a finite index set with a top index `jd ∈ J`, `P_j(m) ∈ ℤ` with `0 ≤ P_j(m) ≤ P_{jd}(m)` for
`1 ≤ m ≤ 2H'`, `j ∈ J`, and `2 P_{jd}(m) ≤ N` for `1 ≤ m ≤ H'`. Let `Λ̃_0 : ℤ → ℝ` vanish off
`(X', 2X']` and `L_j : ℤ → ℝ` be arbitrary. Then
`(1/H') ∑_{m=1}^{H'} |(1/X') ∑_{x'∈(X',2X']} Λ̃_0(x') ∏_{j∈J} L_j(x'+P_j(m))|^2
   ≤ (4/X') ∑_{|y|<X'} (1/X') ∑_{u∈(X'-N,2X']} Λ^{N,2H'}_{(P_j)_{j∈J}}(F_{0,u}^{(y)}, (F_{j,u}^{(y)})_j)`
with `F_{0}^{(y)}(z) = Λ̃_0(z)Λ̃_0(z+y)`, `F_j^{(y)}(z) = L_j(z)L_j(z+y)`, localised by `locU`. -/
theorem fubini_peluse_general (X' : ℝ) (hX : 0 < X') (H' N : ℕ) (hN : 0 < N)
    (J : Finset ℕ) (jd : ℕ) (hjd : jd ∈ J) (P : ℕ → ℕ → ℤ)
    (hP : ∀ m ∈ Icc 1 (2 * H'), ∀ j ∈ J, 0 ≤ P j m ∧ P j m ≤ P jd m)
    (hPN : ∀ m ∈ Icc 1 H', 2 * P jd m ≤ N)
    (Λ0 : ℤ → ℝ) (hΛ0 : ∀ n, n ∉ xWin X' → Λ0 n = 0) (L : ℕ → ℤ → ℝ) :
    (1 / (H' : ℝ)) * ∑ m ∈ Icc 1 H',
        ((1 / X') * ∑ x ∈ xWin X', Λ0 x * ∏ j ∈ J, L j (x + P j m)) ^ 2 ≤
      (4 / X') * ∑ y ∈ yWin X', (1 / X') * ∑ u ∈ uWin X' N,
        pelOp N (2 * H') J P (locU N (fun z => Λ0 z * Λ0 (z + y)) u)
          (fun j => locU N (fun z => L j z * L j (z + y)) u) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  set G : ℕ → ℤ → ℝ := fun m x => Λ0 x * ∏ j ∈ J, L j (x + P j m) with hGdef
  set w : ℕ → ℝ := fun m => max (1 - (P jd m : ℝ) / N) 0 with hwdef
  -- the summand of the final sum
  set T : ℤ → ℤ → ℤ → ℕ → ℝ := fun y u n m =>
    locU N (fun z => Λ0 z * Λ0 (z + y)) u n *
      ∏ j ∈ J, locU N (fun z => L j z * L j (z + y)) u (n + P j m) with hTdef
  have hGsupp : ∀ m x, x ∉ xWin X' → G m x = 0 := fun m x hx => by
    simp only [hGdef, hΛ0 x hx, zero_mul]
  -- Step A: `1 ≤ 2 w(m)` on `[1,H']`, and extend to `[1,2H']`.
  have stepA : (1 / (H' : ℝ)) * ∑ m ∈ Icc 1 H', ((1 / X') * ∑ x ∈ xWin X', G m x) ^ 2 ≤
      (1 / (H' : ℝ)) * ∑ m ∈ Icc 1 (2 * H'),
        2 * (1 / X') ^ 2 * (w m * (∑ x ∈ xWin X', G m x) ^ 2) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc ∑ m ∈ Icc 1 H', ((1 / X') * ∑ x ∈ xWin X', G m x) ^ 2
        ≤ ∑ m ∈ Icc 1 H', 2 * (1 / X') ^ 2 * (w m * (∑ x ∈ xWin X', G m x) ^ 2) := by
          apply sum_le_sum
          intro m hm
          have h2 : (2 : ℝ) * (P jd m) ≤ N := by exact_mod_cast hPN m hm
          have hw : (1 : ℝ) / 2 ≤ w m := by
            simp only [hwdef]
            refine le_trans ?_ (le_max_left _ _)
            rw [le_sub_comm, div_le_iff₀ hNr]; linarith
          rw [mul_pow]
          have hs : 0 ≤ (1 / X') ^ 2 * (∑ x ∈ xWin X', G m x) ^ 2 := by positivity
          nlinarith
      _ ≤ ∑ m ∈ Icc 1 (2 * H'), 2 * (1 / X') ^ 2 * (w m * (∑ x ∈ xWin X', G m x) ^ 2) := by
          apply sum_le_sum_of_subset_of_nonneg
          · intro m; simp only [mem_Icc]; omega
          · intro m _ _
            have : 0 ≤ w m := le_max_right _ _
            positivity
  -- Step B: the Fubini identity for each `m ∈ [1, 2H']`.
  have stepB : ∀ m ∈ Icc 1 (2 * H'), w m * (∑ x ∈ xWin X', G m x) ^ 2 =
      (1 / (N : ℝ)) * ∑ y ∈ yWin X', ∑ u ∈ uWin X' N, ∑ n ∈ Icc (1 : ℤ) N, T y u n m := by
    intro m hm
    rw [sq_sum_eq_sum_shift X' (G m) (hGsupp m), mul_sum]
    -- insert the interval identity at each `x`
    have hins : ∀ x ∈ xWin X', w m * ∑ y ∈ yWin X', G m x * G m (x + y) =
        (1 / (N : ℝ)) * ∑ y ∈ yWin X', ∑ u ∈ uWin X' N,
          (indI N u x * ∏ j ∈ J, indI N u (x + P j m)) * (G m x * G m (x + y)) := by
      intro x hx
      rw [hwdef]
      simp only
      rw [interval_identity N hN x J (fun j => P j m) (P jd m) (hP m hm) ⟨jd, hjd, rfl⟩
        (uWin X' N) (Icc_sub_uWin X' N x hx)]
      rw [mul_assoc, sum_mul, sum_comm]
      congr 1
      apply sum_congr rfl; intro y _
      rw [mul_sum]
    rw [sum_congr rfl hins, ← mul_sum]
    congr 1
    rw [sum_comm]
    apply sum_congr rfl; intro y _
    rw [sum_comm]
    apply sum_congr rfl; intro u _
    -- for fixed `(y,u)`: change variables `x = u + n`
    set φ : ℤ → ℝ := fun x =>
      (indI N u x * ∏ j ∈ J, indI N u (x + P j m)) * (G m x * G m (x + y)) with hφ
    have hφx : ∀ x, x ∉ xWin X' → φ x = 0 := fun x hx => by
      simp only [hφ, hGsupp m x hx, zero_mul, mul_zero]
    have hφI : ∀ x, x ∉ Ioc u (u + N) → φ x = 0 := fun x hx => by
      simp only [hφ]
      have : indI N u x = 0 := by
        unfold indI indN
        rw [if_neg]
        simp only [mem_Ioc] at hx
        omega
      rw [this, zero_mul, zero_mul]
    have e1 : ∑ x ∈ xWin X', φ x = ∑ x ∈ Ioc u (u + N), φ x := by
      rw [sum_subset (subset_union_left (s₂ := Ioc u (u + N)))
        (fun x _ hx => hφx x hx),
        ← sum_subset (subset_union_right (s₁ := xWin X'))
        (fun x hx hx' => hφI x hx')]
    have e2 : ∑ x ∈ Ioc u (u + N), φ x = ∑ n ∈ Icc (1 : ℤ) N, φ (u + n) := by
      apply sum_nbij' (fun x => x - u) (fun n => u + n)
      · intro x hx; simp only [mem_Ioc, mem_Icc, coe_Ioc, coe_Icc, Set.mem_Ioc,
          Set.mem_Icc] at hx ⊢; omega
      · intro n hn; simp only [mem_Ioc, mem_Icc, coe_Ioc, coe_Icc, Set.mem_Ioc,
          Set.mem_Icc] at hn ⊢; omega
      · intro x _; ring
      · intro n _; ring
      · intro x _; congr 1; ring
    rw [e1, e2]
    apply sum_congr rfl; intro n _
    simp only [hφ, hTdef, hGdef, locU, indI]
    have a1 : u + n - u = n := by ring
    have a2 : ∀ j, u + n + P j m - u = n + P j m := fun j => by ring
    have a3 : ∀ j, u + n + y + P j m = u + (n + P j m) + y := fun j => by ring
    have a4 : ∀ j, u + n + P j m = u + (n + P j m) := fun j => by ring
    simp only [a1, a2, a3, a4, prod_mul_distrib]
    ring
  -- Assemble.
  have hLHS : (1 / (H' : ℝ)) * ∑ m ∈ Icc 1 H',
      ((1 / X') * ∑ x ∈ xWin X', Λ0 x * ∏ j ∈ J, L j (x + P j m)) ^ 2 =
      (1 / (H' : ℝ)) * ∑ m ∈ Icc 1 H', ((1 / X') * ∑ x ∈ xWin X', G m x) ^ 2 := rfl
  rw [hLHS]
  refine stepA.trans (le_of_eq ?_)
  rw [sum_congr rfl fun m hm => by rw [stepB m hm]]
  -- rewrite `pelOp` as a finite sum
  have hpel : ∀ y u, pelOp N (2 * H') J P (locU N (fun z => Λ0 z * Λ0 (z + y)) u)
      (fun j => locU N (fun z => L j z * L j (z + y)) u) =
      (1 / ((N : ℝ) * ((2 * H' : ℕ) : ℝ))) *
        ∑ n ∈ Icc (1 : ℤ) N, ∑ m ∈ Icc 1 (2 * H'), T y u n m := by
    intro y u
    rw [pelOp_eq_sum]
    intro x hx
    simp only [locU, indN]
    rw [if_neg (by simpa using hx), mul_zero]
  simp only [hpel]
  -- reorder the sums: `∑_m ∑_y ∑_u ∑_n = ∑_y ∑_u ∑_n ∑_m`
  have hord : ∑ m ∈ Icc 1 (2 * H'), ∑ y ∈ yWin X', ∑ u ∈ uWin X' N, ∑ n ∈ Icc (1 : ℤ) N,
      T y u n m = ∑ y ∈ yWin X', ∑ u ∈ uWin X' N, ∑ n ∈ Icc (1 : ℤ) N,
        ∑ m ∈ Icc 1 (2 * H'), T y u n m := by
    rw [sum_comm]
    apply sum_congr rfl; intro y _
    rw [sum_comm]
    apply sum_congr rfl; intro u _
    rw [sum_comm]
  have hpull : ∑ m ∈ Icc 1 (2 * H'), 2 * (1 / X') ^ 2 * (1 / (N : ℝ) *
        ∑ y ∈ yWin X', ∑ u ∈ uWin X' N, ∑ n ∈ Icc (1 : ℤ) N, T y u n m) =
      (2 * (1 / X') ^ 2 * (1 / (N : ℝ))) * ∑ m ∈ Icc 1 (2 * H'),
        ∑ y ∈ yWin X', ∑ u ∈ uWin X' N, ∑ n ∈ Icc (1 : ℤ) N, T y u n m := by
    rw [mul_sum]
    apply sum_congr rfl; intro m _; ring
  rw [hpull, hord]
  simp only [mul_sum]
  apply sum_congr rfl; intro y _
  apply sum_congr rfl; intro u _
  apply sum_congr rfl; intro n _
  apply sum_congr rfl; intro m _
  push_cast
  rcases Nat.eq_zero_or_pos H' with h0 | hpos
  · subst h0; simp
  · have hH : (0 : ℝ) < H' := by exact_mod_cast hpos
    field_simp
    ring

/-! ## The paper's polynomials and the paper's statement -/

/-- `P_j(m) = ((Wm+r)^j - r^j)/W ∈ ℤ` (l.517). -/
def Ppoly (W r : ℕ) (j m : ℕ) : ℤ := (((W : ℤ) * m + r) ^ j - (r : ℤ) ^ j) / W

lemma W_dvd (W r j m : ℕ) : (W : ℤ) ∣ ((W : ℤ) * m + r) ^ j - (r : ℤ) ^ j := by
  have h := sub_dvd_pow_sub_pow ((W : ℤ) * m + r) (r : ℤ) j
  rw [add_sub_cancel_right] at h
  exact (dvd_mul_right _ _).trans h

lemma W_mul_Ppoly (W r j m : ℕ) :
    (W : ℤ) * Ppoly W r j m = ((W : ℤ) * m + r) ^ j - (r : ℤ) ^ j :=
  Int.mul_ediv_cancel' (W_dvd W r j m)

lemma pow_sub_pow_mono (a b : ℤ) (hb : 1 ≤ b) (hab : b ≤ a) (j d : ℕ) (hjd : j ≤ d) :
    a ^ j - b ^ j ≤ a ^ d - b ^ d := by
  induction d, hjd using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih =>
    refine ih.trans ?_
    have h1 : b ^ n ≤ a ^ n := pow_le_pow_left₀ (by linarith) hab n
    have h2 : (0 : ℤ) ≤ b ^ n := by positivity
    have h3 : b ^ n * (b - 1) ≤ a ^ n * (a - 1) :=
      mul_le_mul h1 (by linarith) (by linarith) (by linarith)
    rw [pow_succ, pow_succ]
    nlinarith

lemma Ppoly_nonneg (W r j m : ℕ) : 0 ≤ Ppoly W r j m := by
  unfold Ppoly
  apply Int.ediv_nonneg _ (by positivity)
  have : (r : ℤ) ^ j ≤ ((W : ℤ) * m + r) ^ j :=
    pow_le_pow_left₀ (by positivity) (by nlinarith [Int.natCast_nonneg W, Int.natCast_nonneg m]) j
  linarith

lemma Ppoly_mono (W r : ℕ) (hr : 1 ≤ r) (hW : 1 ≤ W) (j d m : ℕ) (hjd : j ≤ d) :
    Ppoly W r j m ≤ Ppoly W r d m := by
  unfold Ppoly
  apply Int.ediv_le_ediv (by exact_mod_cast hW)
  apply pow_sub_pow_mono _ _ (by exact_mod_cast hr) _ j d hjd
  nlinarith [Int.natCast_nonneg W, Int.natCast_nonneg m]

lemma two_pow_bound (H : ℤ) (hH : 3 ≤ H) (d : ℕ) (hd : 2 ≤ d) :
    2 * (H + 1) ^ d ≤ 2 ^ d * H ^ d := by
  induction d, hd using Nat.le_induction with
  | base => nlinarith
  | succ n _ ih =>
    rw [pow_succ, pow_succ, pow_succ]
    have h0 : (0 : ℤ) ≤ (H + 1) ^ n := by positivity
    have : 2 * (H + 1) ^ n * (H + 1) ≤ 2 ^ n * H ^ n * (H + 1) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    have h4 : (0 : ℤ) ≤ 2 ^ n * H ^ n := by positivity
    nlinarith [mul_nonneg h4 (by linarith : (0 : ℤ) ≤ H - 1)]

/-- `P_d(m) ≤ N_*/2` for `1 ≤ m ≤ H'` (l.522; "for large `X`" = `H' ≥ 3`), where
`N_* = W^{d-1}(2H')^d`. -/
lemma two_Ppoly_le (W r : ℕ) (hr : 1 ≤ r) (hrW : r ≤ W) (d : ℕ) (hd : 2 ≤ d) (H' : ℕ)
    (hH : 3 ≤ H') (m : ℕ) (hm : m ≤ H') :
    2 * Ppoly W r d m ≤ ((W ^ (d - 1) * (2 * H') ^ d : ℕ) : ℤ) := by
  have hW : (1 : ℤ) ≤ W := by exact_mod_cast hr.trans hrW
  have hr' : (1 : ℤ) ≤ r := by exact_mod_cast hr
  have hrW' : (r : ℤ) ≤ W := by exact_mod_cast hrW
  have hm' : (m : ℤ) ≤ H' := by exact_mod_cast hm
  have hm0 : (0 : ℤ) ≤ m := by positivity
  have key := W_mul_Ppoly W r d m
  -- `W P < W^d (m+1)^d`
  have h1 : ((W : ℤ) * m + r) ^ d ≤ ((W : ℤ) * (m + 1)) ^ d :=
    pow_le_pow_left₀ (by positivity) (by nlinarith) d
  have h2 : (1 : ℤ) ≤ (r : ℤ) ^ d := one_le_pow₀ hr'
  have hd1 : d = (d - 1) + 1 := by omega
  have h3 : (W : ℤ) * Ppoly W r d m < (W : ℤ) * ((W : ℤ) ^ (d - 1) * (m + 1) ^ d) := by
    rw [key, ← mul_assoc, ← pow_succ', ← hd1, ← mul_pow]; linarith
  have h4 : Ppoly W r d m < (W : ℤ) ^ (d - 1) * (m + 1) ^ d :=
    lt_of_mul_lt_mul_left h3 (by linarith)
  have h5 : ((m : ℤ) + 1) ^ d ≤ ((H' : ℤ) + 1) ^ d :=
    pow_le_pow_left₀ (by positivity) (by linarith) d
  have h6 := two_pow_bound (H' : ℤ) (by exact_mod_cast hH) d hd
  have hWp : (0 : ℤ) ≤ (W : ℤ) ^ (d - 1) := by positivity
  push_cast
  rw [mul_pow]
  have h8 : 2 * ((m : ℤ) + 1) ^ d ≤ 2 ^ d * (H' : ℤ) ^ d := by linarith
  have h7 : 2 * ((W : ℤ) ^ (d - 1) * (m + 1) ^ d) ≤ (W : ℤ) ^ (d - 1) * (2 ^ d * (H' : ℤ) ^ d) := by
    calc 2 * ((W : ℤ) ^ (d - 1) * (m + 1) ^ d) = (W : ℤ) ^ (d - 1) * (2 * ((m : ℤ) + 1) ^ d) := by
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h8 hWp
  linarith

/-- The `y`-differenced functions of l.527: `F_k^{(y)}(z) = f(z)f(z+y)` and
`F_j^{(y)}(z) = Λ̃_j(z)Λ̃_j(z+y)` for `j ≠ k`. -/
noncomputable def Fy (k : ℕ) (f : ℤ → ℝ) (Λt : ℕ → ℤ → ℝ) (y : ℤ) (j : ℕ) (z : ℤ) : ℝ :=
  if j = k then f z * f (z + y) else Λt j z * Λt j (z + y)

open H4P.HL in
/-- **`eq:fubini-peluse` (v7.1 l.515–527), as written.** Let `X' > 0` (`X' = X/W`), `W, r ∈ ℕ`
with `1 ≤ r ≤ W`, `2 ≤ d`, `k ≤ d`, `H' ≥ 3` (`H' = ⌊H/W⌋`; the paper's "for large `X`"),
`H_*' = 2H'`, `N_* = W^{d-1}(H_*')^d`, `P_j(m) = ((Wm+r)^j - r^j)/W`. Let `Λ̃_j, f : ℤ → ℝ` with
`Λ̃_0` supported on `(X', 2X']`. Then
`V_k^bu := (1/H') ∑_{m=1}^{H'} |(1/X') ∑_{x'∈(X',2X']} Λ̃_0(x') f(x'+P_k(m)) ∏_{j=k+1}^d Λ̃_j(x'+P_j(m))|^2
   ≤ (4/X') ∑_{|y|<X'} (1/X') ∑_{u∈(X'-N_*,2X']}
        Λ^{N_*,H_*'}_{P_k,…,P_d}(F_{0,u}^{(y)}, F_{k,u}^{(y)}, …, F_{d,u}^{(y)})`,
with `F_{j,u}^{(y)}(n) = F_j^{(y)}(u+n) 1_{[N_*]}(n)` and `Λ^{N,M}` Peluse's operator. -/
theorem fubini_peluse (X' : ℝ) (hX : 0 < X') (W r : ℕ) (hr : 1 ≤ r) (hrW : r ≤ W)
    (d k : ℕ) (hd : 2 ≤ d) (hkd : k ≤ d) (H' : ℕ) (hH : 3 ≤ H')
    (Λt : ℕ → ℤ → ℝ) (f : ℤ → ℝ) (hΛ0 : ∀ n, n ∉ xWin X' → Λt 0 n = 0) :
    (1 / (H' : ℝ)) * ∑ m ∈ Icc 1 H',
        ((1 / X') * ∑ x ∈ xWin X',
          Λt 0 x * f (x + Ppoly W r k m) * ∏ j ∈ Ioc k d, Λt j (x + Ppoly W r j m)) ^ 2 ≤
      (4 / X') * ∑ y ∈ yWin X', (1 / X') * ∑ u ∈ uWin X' (W ^ (d - 1) * (2 * H') ^ d),
        pelOp (W ^ (d - 1) * (2 * H') ^ d) (2 * H') (Icc k d) (Ppoly W r)
          (locU (W ^ (d - 1) * (2 * H') ^ d) (fun z => Λt 0 z * Λt 0 (z + y)) u)
          (fun j => locU (W ^ (d - 1) * (2 * H') ^ d) (Fy k f Λt y j) u) := by
  have hW : 1 ≤ W := hr.trans hrW
  have hN : 0 < W ^ (d - 1) * (2 * H') ^ d :=
    Nat.mul_pos (pow_pos hW _) (pow_pos (by omega) _)
  set N := W ^ (d - 1) * (2 * H') ^ d with hNdef
  set L : ℕ → ℤ → ℝ := fun j => if j = k then f else Λt j with hL
  have hFy : ∀ y j, Fy k f Λt y j = fun z => L j z * L j (z + y) := by
    intro y j; funext z; simp only [Fy, hL]; split_ifs <;> rfl
  have hprod : ∀ x m, f (x + Ppoly W r k m) * ∏ j ∈ Ioc k d, Λt j (x + Ppoly W r j m) =
      ∏ j ∈ Icc k d, L j (x + Ppoly W r j m) := by
    intro x m
    rw [← Finset.insert_left_Ioc hkd, prod_insert (by simp)]
    congr 1
    · simp [hL]
    · apply prod_congr rfl; intro j hj
      have : j ≠ k := by simp only [mem_Ioc] at hj; omega
      simp [hL, this]
  have hgen := fubini_peluse_general X' hX H' N hN (Icc k d) d (by simp [hkd]) (Ppoly W r)
    (fun m _ j hj => ⟨Ppoly_nonneg W r j m,
      Ppoly_mono W r hr hW j d m (by simp only [mem_Icc] at hj; omega)⟩)
    (fun m hm => two_Ppoly_le W r hr hrW d hd H' hH m (by simp only [mem_Icc] at hm; omega))
    (Λt 0) hΛ0 L
  simp only [hFy]
  simp only [mul_assoc, hprod]
  simpa [mul_assoc] using hgen

end H4P.HL.C3
