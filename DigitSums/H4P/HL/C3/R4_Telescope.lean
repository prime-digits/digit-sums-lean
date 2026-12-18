import Mathlib
import DigitSums.H4P.SpecHL
import DigitSums.H4P.HL_Telescope
import DigitSums.H4P.HL.C2.Headline

/-!
# Node R4 (Duet C): the telescoping reduction to `HLUniform d η 2`

Paper: `notes/duet/out/lean-h4c/final-papers/v7.1/H4-final-v7.1.tex`.

* Top-down setting, `sec:telescoping` l.283–308: intermediate counts `T_{d,k}` (l.285–289),
  `𝔖_{d,W}` (l.293–297), base term (l.299–301), "By the triangle inequality in `L²(h ≤ H)` …
  `eq:telescope-goal`" (l.302–307).
* Bottom-up setting, `sec:bottom-up`, proof of Theorems 1.1/1.2, l.503–516: `w = w_d(X) → ∞`
  slowly, the bottom-up counts `S_{d,k}` (`1 ≤ k ≤ d+1`, l.505–510), `S_{d,1} = X^{-1} T_d`
  (l.512), base term `S_{d,d+1} = 𝔖_{d,w} + o(1)` with the *finite* truncation
  `𝔖_{d,w}(h) = ∏_{p ≤ w(X)} (1-ν_p(h)/p)/(1-1/p)^{d+1}` (l.512),
  `‖𝔖_{d,w} − 𝔖_d‖_{L²(h≤H)} = o(1)` (l.512), and "By the triangle inequality in `L²(h ≤ H)`,
  it suffices to show that for every fixed `k ∈ {1,…,d}`,
  `H^{-1} ∑_{h≤H} |S_{d,k} − S_{d,k+1}|² = o_{d,η}(1)`" (l.512–515).

Main theorems:
* `bottomUp_reduction` (the paper's primary proof, l.512–515): (i) base term
  `‖S_{d,d+1} − 𝔖_{d,w(X)}‖²_{L²} → 0`, (ii) `‖𝔖_{d,w(X)} − 𝔖_d‖²_{L²} → 0`, (iii) for each
  `k ∈ {1,…,d}`, `‖S_{d,k} − S_{d,k+1}‖²_{L²} → 0`, all uniformly in integers
  `X^η ≤ H ≤ X^{1/d}`  ⟹  `HLUniform d η 2`.
* `bottomUp_reduction_ptwise`: same with (i) in the paper's literal pointwise form
  "`S_{d,d+1}(X;h) = 𝔖_{d,w}(h) + o(1)` uniformly in `1 ≤ h ≤ H`".
* `topDown_reduction_wX`: the top-down form with `w = w(X)` requested in the node brief,
  using A's `Tdk`, `SdW` (base `T_{d,1}` vs `𝔖_{d,W(X)}`, differences `T_{d,k} − T_{d,k−1}`,
  `k = 2..d`).

The function `w : ℝ → ℕ` is arbitrary in all three statements: the reduction is pure Minkowski,
so no growth condition on `w` is needed here (it is needed to *prove* the hypotheses).
-/

open Finset Filter Topology
open H4P.SpecHL H4P.HL

namespace H4P.HL.C3

/-- The **bottom-up intermediate counts** of v7.1 l.505–510 (`1 ≤ k ≤ d+1`):
`S_{d,k}(X;h) = X^{-1} ∑_{X<x≤2X} Λ(x) (∏_{j=1}^{k-1} Λ_W(x+h^j)) (∏_{j=k}^{d} Λ(x+h^j))`,
`W = ∏_{p≤w} p`, `Λ_W(n) = (W/φ(W)) 1_{(n,W)=1}` (`LambdaW`). -/
noncomputable def Sdk (d k w : ℕ) (X : ℝ) (h : ℕ) : ℝ :=
  (1 / X) * ∑ x ∈ win X, vM x * (∏ j ∈ Ico 1 k, LambdaW w (x + shift h j)) *
    ∏ j ∈ Icc k d, vM (x + shift h j)

/-- The finite truncation `𝔖_{d,w}(h) = ∏_{p ≤ w} (1 - ν_p(h)/p)/(1 - 1/p)^{d+1}` of v7.1 l.309
and l.512. -/
noncomputable def SdTrunc (d w h : ℕ) : ℝ :=
  ∏ p ∈ (range (w + 1)).filter Nat.Prime,
    (1 - (nu d h p : ℝ) / (p : ℝ)) / (1 - 1 / (p : ℝ)) ^ (d + 1)

/-- v7.1 l.512: `S_{d,1}(X;h) = X^{-1} T_d(X;h)`. -/
theorem Sdk_one (d w : ℕ) (X : ℝ) (h : ℕ) : Sdk d 1 w X h = T d X h / X := by
  have hr : range (d + 1) = insert 0 (Icc 1 d) := by
    ext x; simp only [mem_range, mem_insert, mem_Icc]; omega
  have h0 : (0 : ℕ) ∉ Icc 1 d := by simp
  simp only [Sdk, T, Ico_self, prod_empty, mul_one, hr, prod_insert h0, shift, if_true,
    add_zero, div_eq_inv_mul, one_div]

/-- Telescoping `F 1 - F (d+1) = ∑_{k=1}^{d} (F k - F (k+1))`. -/
theorem telescope_up {G : Type*} [AddCommGroup G] (F : ℕ → G) (d : ℕ) :
    F 1 - F (d + 1) = ∑ k ∈ Icc 1 d, (F k - F (k + 1)) := by
  induction d with
  | zero => simp
  | succ n ih =>
    have hsplit : Icc 1 (n + 1) = insert (n + 1) (Icc 1 n) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    have hnot : n + 1 ∉ Icc 1 n := by simp
    rw [hsplit, sum_insert hnot, ← ih]
    abel

/-! ### Generic Minkowski bound in `L²(h ≤ H)` -/

/-- If `g = a + b + ∑_{k∈s} c_k` and each piece has `‖·‖²_{L²(h≤H)} ≤ δ`, then
`‖g‖²_{L²(h≤H)} ≤ (|s| + 2)² δ` (triangle inequality in `L²(h ≤ H)`, A's `L2n_add_le`,
`L2n_sum_le`). -/
theorem avgPow_le_of_decomp (H : ℕ) (g a b : ℕ → ℝ) {ι : Type*} (s : Finset ι)
    (c : ι → ℕ → ℝ) (hg : g = a + b + ∑ k ∈ s, c k) (δ : ℝ) (hδ : 0 ≤ δ)
    (ha : avgPow H 2 a ≤ δ) (hb : avgPow H 2 b ≤ δ) (hc : ∀ k ∈ s, avgPow H 2 (c k) ≤ δ) :
    avgPow H 2 g ≤ ((s.card : ℝ) + 2) ^ 2 * δ := by
  have hsq : ∀ f : ℕ → ℝ, avgPow H 2 f ≤ δ → L2n H f ≤ Real.sqrt δ := fun f hf => by
    rw [L2n]; exact Real.sqrt_le_sqrt hf
  have hmink : L2n H g ≤ L2n H a + L2n H b + ∑ k ∈ s, L2n H (c k) := by
    rw [hg]
    refine (L2n_add_le _ _ _).trans ?_
    gcongr
    · exact L2n_add_le _ _ _
    · exact L2n_sum_le _ _ _
  have hsum : ∑ k ∈ s, L2n H (c k) ≤ (s.card : ℝ) * Real.sqrt δ := by
    rw [← nsmul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun k hk => hsq _ (hc k hk)
  have hL : L2n H g ≤ ((s.card : ℝ) + 2) * Real.sqrt δ := by
    have := hsq _ ha; have := hsq _ hb
    nlinarith
  rw [← L2n_sq]
  calc L2n H g ^ 2 ≤ (((s.card : ℝ) + 2) * Real.sqrt δ) ^ 2 :=
        pow_le_pow_left₀ (L2n_nonneg _ _) hL 2
    _ = ((s.card : ℝ) + 2) ^ 2 * δ := by rw [mul_pow, Real.sq_sqrt hδ]

/-- The uniform-in-`H` "`o(1)` in `L²(h ≤ H)`" statement used for every hypothesis below:
for every `ε > 0`, for all large `X`, every integer `X^η ≤ H ≤ X^{1/d}` has
`H^{-1} ∑_{1≤h≤H} |g_X(h)|² ≤ ε`. -/
def UnifL2Small (d : ℕ) (η : ℝ) (g : ℝ → ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℝ in atTop, ∀ H : ℕ,
    X ^ η ≤ (H : ℝ) → (H : ℝ) ≤ X ^ (1 / (d : ℝ)) → avgPow H 2 (g X) ≤ ε

/-- Abstract form: if `T_d/X − 𝔖_d = a_X + b_X + ∑_{k∈s} c_{k,X}` pointwise and each piece is
`UnifL2Small`, then `HLUniform d η 2`. -/
theorem HLUniform_two_of_decomp (d : ℕ) (η : ℝ) (a b : ℝ → ℕ → ℝ) {ι : Type*} (s : Finset ι)
    (c : ι → ℝ → ℕ → ℝ)
    (hdec : ∀ X : ℝ, (fun h => T d X h / X - Sd d h) = a X + b X + ∑ k ∈ s, c k X)
    (ha : UnifL2Small d η a) (hb : UnifL2Small d η b)
    (hc : ∀ k ∈ s, UnifL2Small d η (c k)) :
    H4P.HL.C2.HLUniform d η 2 := by
  intro ε hε
  set n : ℝ := (s.card : ℝ) + 2 with hn
  have hnpos : 0 < n := by positivity
  set δ : ℝ := ε / n ^ 2 with hδ
  have hδpos : 0 < δ := by positivity
  have hcX := (Finset.eventually_all s).2 fun k hk => hc k hk δ hδpos
  filter_upwards [ha δ hδpos, hb δ hδpos, hcX] with X haX hbX hcX'
  intro H h1 h2
  have := avgPow_le_of_decomp H (fun h => T d X h / X - Sd d h) (a X) (b X) s
    (fun k => c k X) (hdec X) δ hδpos.le (haX H h1 h2) (hbX H h1 h2)
    (fun k hk => hcX' k hk H h1 h2)
  calc momentHL d 2 X H = avgPow H 2 (fun h => T d X h / X - Sd d h) := rfl
    _ ≤ n ^ 2 * δ := this
    _ = ε := by rw [hδ]; field_simp

/-! ### The bottom-up reduction (v7.1 l.503–516) -/

/-- Pointwise telescoping of the bottom-up chain (v7.1 l.512): `T_d/X − 𝔖_d =
(S_{d,d+1} − 𝔖_{d,w}) + (𝔖_{d,w} − 𝔖_d) + ∑_{k=1}^{d} (S_{d,k} − S_{d,k+1})`. -/
theorem bottomUp_decomp (d w : ℕ) (X : ℝ) (h : ℕ) :
    T d X h / X - Sd d h =
      (Sdk d (d + 1) w X h - SdTrunc d w h) + (SdTrunc d w h - Sd d h) +
        ∑ k ∈ Icc 1 d, (Sdk d k w X h - Sdk d (k + 1) w X h) := by
  rw [← telescope_up (fun k => Sdk d k w X h) d, Sdk_one]
  ring

/-- **Node R4, bottom-up form (v7.1 l.503–516).** Let `w = w(X)` be any function (the paper takes
`w = w_d(X) → ∞` slowly), `W = ∏_{p ≤ w(X)} p`. Suppose, uniformly over integers
`X^η ≤ H ≤ X^{1/d}`, as `X → ∞`:
(i) base term: `H^{-1} ∑_{h≤H} |S_{d,d+1}(X;h) − 𝔖_{d,w(X)}(h)|² → 0` (l.512);
(ii) `‖𝔖_{d,w(X)} − 𝔖_d‖²_{L²(h≤H)} → 0` (l.512);
(iii) for every `k ∈ {1,…,d}`: `H^{-1} ∑_{h≤H} |S_{d,k}(X;h) − S_{d,k+1}(X;h)|² → 0` (l.514).
Then `eq:HL-moment` holds at `s = 2`, i.e. `HLUniform d η 2`. -/
theorem bottomUp_reduction (d : ℕ) (η : ℝ) (w : ℝ → ℕ)
    (hbase : UnifL2Small d η fun X h => Sdk d (d + 1) (w X) X h - SdTrunc d (w X) h)
    (hsing : UnifL2Small d η fun X h => SdTrunc d (w X) h - Sd d h)
    (hstep : ∀ k ∈ Icc 1 d,
      UnifL2Small d η fun X h => Sdk d k (w X) X h - Sdk d (k + 1) (w X) X h) :
    H4P.HL.C2.HLUniform d η 2 := by
  refine HLUniform_two_of_decomp d η _ _ (Icc 1 d)
    (fun k X h => Sdk d k (w X) X h - Sdk d (k + 1) (w X) X h) ?_ hbase hsing hstep
  intro X
  funext h
  simp only [Pi.add_apply, Finset.sum_apply]
  exact bottomUp_decomp d (w X) X h

/-- A uniform pointwise bound gives the `L²` bound: if `|g(h)| ≤ ε` for `1 ≤ h ≤ H` then
`H^{-1} ∑_{h≤H} |g(h)|² ≤ ε²`. -/
theorem avgPow_two_le_of_abs_le (H : ℕ) (g : ℕ → ℝ) (ε : ℝ)
    (hg : ∀ h ∈ Icc 1 H, |g h| ≤ ε) : avgPow H 2 g ≤ ε ^ 2 := by
  rw [avgPow_two]
  rcases Nat.eq_zero_or_pos H with rfl | hH
  · simp; positivity
  have hHr : (0 : ℝ) < H := by exact_mod_cast hH
  have hsum : ∑ h ∈ Icc 1 H, g h ^ 2 ≤ ∑ _h ∈ Icc 1 H, ε ^ 2 := by
    refine sum_le_sum fun h hh => ?_
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hg h hh) 2
  rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] at hsum
  calc 1 / (H : ℝ) * ∑ h ∈ Icc 1 H, g h ^ 2 ≤ 1 / (H : ℝ) * ((H : ℝ) * ε ^ 2) := by
        gcongr
    _ = ε ^ 2 := by field_simp

/-- **Node R4, bottom-up form with the base term as printed (v7.1 l.512):**
"`S_{d,d+1}(X;h) = 𝔖_{d,w}(h) + o(1)` uniformly in `1 ≤ h ≤ H`" (here: uniformly in
`h ≤ H` and in integers `H ≤ X^{1/d}`), together with (ii), (iii) of `bottomUp_reduction`. -/
theorem bottomUp_reduction_ptwise (d : ℕ) (η : ℝ) (w : ℝ → ℕ)
    (hbase : ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℝ in atTop, ∀ h : ℕ, 1 ≤ h →
      (h : ℝ) ≤ X ^ (1 / (d : ℝ)) → |Sdk d (d + 1) (w X) X h - SdTrunc d (w X) h| ≤ ε)
    (hsing : UnifL2Small d η fun X h => SdTrunc d (w X) h - Sd d h)
    (hstep : ∀ k ∈ Icc 1 d,
      UnifL2Small d η fun X h => Sdk d k (w X) X h - Sdk d (k + 1) (w X) X h) :
    H4P.HL.C2.HLUniform d η 2 := by
  refine bottomUp_reduction d η w ?_ hsing hstep
  intro ε hε
  filter_upwards [hbase (Real.sqrt ε) (Real.sqrt_pos.2 hε)] with X hX
  intro H _ h2
  calc avgPow H 2 _ ≤ Real.sqrt ε ^ 2 := avgPow_two_le_of_abs_le H _ _ fun h hh => by
        rw [mem_Icc] at hh
        exact hX h hh.1 (le_trans (by exact_mod_cast hh.2) h2)
    _ = ε := Real.sq_sqrt hε.le

/-! ### The top-down form with `w = w(X)` (A's `Tdk`, `SdW`; v7.1 l.285–307) -/

/-- **Top-down form, `w = w(X)`** (node brief): (i) `‖T_{d,1} − 𝔖_{d,W(X)}‖²_{L²} → 0`,
(ii) `‖𝔖_{d,W(X)} − 𝔖_d‖²_{L²} → 0`, (iii) for each `k ∈ {2,…,d}`,
`‖T_{d,k} − T_{d,k−1}‖²_{L²} → 0`, all uniformly in integers `X^η ≤ H ≤ X^{1/d}`
⟹ `HLUniform d η 2`. Uses A's `telescope`, `Tdk_top` (`T_{d,d} = T_d/X`). -/
theorem topDown_reduction_wX (d : ℕ) (hd : 1 ≤ d) (η : ℝ) (w : ℝ → ℕ)
    (hbase : UnifL2Small d η fun X h => Tdk d 1 (w X) X h - SdW d (w X) h)
    (hsing : UnifL2Small d η fun X h => SdW d (w X) h - Sd d h)
    (hstep : ∀ k ∈ Icc 2 d,
      UnifL2Small d η fun X h => Tdk d k (w X) X h - Tdk d (k - 1) (w X) X h) :
    H4P.HL.C2.HLUniform d η 2 := by
  refine HLUniform_two_of_decomp d η _ _ (Icc 2 d)
    (fun k X h => Tdk d k (w X) X h - Tdk d (k - 1) (w X) X h) ?_ hbase hsing hstep
  intro X
  funext h
  simp only [Pi.add_apply, Finset.sum_apply]
  rw [← telescope d (w X) hd X h, Tdk_top]
  ring

end H4P.HL.C3
