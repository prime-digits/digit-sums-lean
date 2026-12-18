import DigitSums.H4P.HL2a_WTrick
import DigitSums.H4P.HL.C3.R4_Telescope

/-!
# Node R2 (Duet D): the base term `S_{d,d+1}(X;h) = 𝔖_{d,w}(h) + o(1)`

Paper: `notes/duet/out/lean-h4c/final-papers/v7.1/H4-final-v7.1.tex`, proof of Theorems 1.1/1.2,
l.512:

> For `k = d + 1`, splitting `x ≡ b (mod W)` makes `∏_{j=1}^d Λ_W(x + h^j)` constant on each
> residue class; since `W ≤ (log log X)^{1/100}`, Siegel–Walfisz yields
> `S_{d,d+1}(X; h) = 𝔖_{d,w}(h) + o(1)` uniformly in `1 ≤ h ≤ H`, where
> `𝔖_{d,w}(h) = ∏_{p ≤ w(X)} (1 - ν_p(h)/p)/(1 - 1/p)^{d+1}`.

`S_{d,k}` is `H4P.HL.C3.Sdk` (`R4_Telescope.lean`), `𝔖_{d,w}` is `H4P.HL.C3.SdTrunc` (same file).

## Input
`Inputs.SiegelWalfisz` (PUBLISHED leaf; **citation missing in v7.1**, which names
"Siegel–Walfisz" at l.382, 439, 512 without a source; a standard source is Davenport,
*Multiplicative Number Theory*, Ch. 22, (4)). It is a named hypothesis (a `Prop`), not an axiom.
We use the form: for every `N > 0` there is `C` such that for all `X ≥ 2`, all `1 ≤ q ≤ (log X)^N`
and all `b < q` with `(b, q) = 1`,
`|∑_{X < x ≤ 2X, x ≡ b (q)} Λ(x) − X/φ(q)| ≤ C X (log X)^{-N}`.
This is implied by the usual statement `ψ(x; q, a) = x/φ(q) + O_N(x exp(-c √log x))`
(`q ≤ (log x)^N`), applied at `2X` and `X`.

## Main results
* `Sdk_top_eq` : the exact decomposition `S_{d,d+1} = X^{-1} (W/φ(W))^d ∑_{b<W} g(b) ψ_b`, with
  `g(b) = 1[(b + h^j, W) = 1, 1 ≤ j ≤ d]` (the paper's "constant on each residue class").
* `abs_Sdk_top_sub_le` : the explicit bound, for `W ≤ X`, `X ≥ 2`, given the Siegel–Walfisz
  bound at modulus `W` with constant `C` and exponent `N`:
  `|S_{d,d+1}(X;h) − 𝔖_{d,w}(h)| ≤ ρ^d (W C (log X)^{-N} + 9 X^{-1/2} (log 4X)^2)`,
  `ρ = W/φ(W)`, uniformly in `h`.
* `baseTerm` (**R2**) : under `SiegelWalfisz`, for every `w : ℝ → ℕ` with
  `W(X) = ∏_{p ≤ w(X)} p ≤ log X` for all large `X` (implied by the paper's
  `W ≤ (log log X)^{1/100}`), `S_{d,d+1}(X;h) = 𝔖_{d,w(X)}(h) + o(1)` uniformly in **all**
  `h ∈ ℕ` (in particular in `1 ≤ h ≤ H`). This is exactly the hypothesis `hbase` of
  `R4_Telescope.bottomUp_reduction_ptwise`.
-/

open Finset Filter Topology Real
open H4P.SpecHL H4P.HL2a H4P.HL.C3

namespace H4P.HL.D

namespace Inputs

/-- **Siegel–Walfisz** (PUBLISHED; citation missing in v7.1, see the module docstring), in the
form used at v7.1 l.512: primes in a progression `b mod q` over the window `(X, 2X]`, for moduli
`q ≤ (log X)^N`, with error `≪_N X (log X)^{-N}`. -/
def SiegelWalfisz : Prop :=
  ∀ N : ℝ, 0 < N → ∃ C : ℝ, ∀ X : ℝ, 2 ≤ X → ∀ q b : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ N →
    b < q → Nat.Coprime b q →
      |∑ x ∈ (win X).filter (fun x => x % q = b), vM x - X / (Nat.totient q : ℝ)|
        ≤ C * X / Real.log X ^ N

end Inputs

/-! ### The product of the `Λ_W` factors is constant on residue classes -/

/-- `g(x) = 1[(x + h^j, W) = 1 for 1 ≤ j ≤ d]` as a proposition. -/
def GoodTop (d w h x : ℕ) : Prop := ∀ j ∈ Ico 1 (d + 1), Nat.Coprime (x + shift h j) (primorial w)

instance (d w h x : ℕ) : Decidable (GoodTop d w h x) := by unfold GoodTop; infer_instance

theorem prod_LambdaW_top (d w h x : ℕ) :
    ∏ j ∈ Ico 1 (d + 1), LambdaW w (x + shift h j) =
      rho w ^ d * (if GoodTop d w h x then 1 else 0) := by
  simp only [LambdaW_eq]
  rw [prod_mul_distrib, prod_const, Nat.card_Ico, Nat.add_sub_cancel, prod_boole]
  rfl

theorem goodTop_mod (d w h x : ℕ) : GoodTop d w h x ↔ GoodTop d w h (x % primorial w) := by
  unfold GoodTop
  refine forall₂_congr fun j _ => ?_
  have hx : x + shift h j = primorial w * (x / primorial w) + (x % primorial w + shift h j) := by
    have := Nat.div_add_mod x (primorial w); omega
  rw [hx, coprime_split]

/-- `S_{d,d+1}(X;h) = X^{-1} ρ^d ∑_{x∈(X,2X]} Λ(x) g(x)`. -/
theorem Sdk_top_eq_sum (d w : ℕ) (X : ℝ) (h : ℕ) :
    Sdk d (d + 1) w X h =
      (1 / X) * rho w ^ d * ∑ x ∈ win X, vM x * (if GoodTop d w h x then 1 else 0) := by
  unfold Sdk
  have he : Icc (d + 1) d = (∅ : Finset ℕ) := Finset.Icc_eq_empty (by omega)
  rw [he, mul_assoc]
  congr 1
  rw [mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [prod_empty, mul_one, prod_LambdaW_top]
  ring

/-- Splitting `x ≡ b (mod W)`: `∑_x Λ(x) g(x) = ∑_{b<W} g(b) ∑_{x ≡ b} Λ(x)`. -/
theorem sum_split_mod (d w h : ℕ) (X : ℝ) :
    ∑ x ∈ win X, vM x * (if GoodTop d w h x then 1 else 0) =
      ∑ b ∈ range (primorial w), (if GoodTop d w h b then 1 else 0) *
        ∑ x ∈ (win X).filter (fun x => x % primorial w = b), vM x := by
  have hW := HL2a.primorial_pos w
  rw [← sum_fiberwise_of_maps_to (g := fun x => x % primorial w)
    (fun x _ => mem_range.2 (Nat.mod_lt _ hW))
    (fun x => vM x * (if GoodTop d w h x then (1 : ℝ) else 0))]
  refine sum_congr rfl fun b hb => ?_
  rw [mul_sum]
  refine sum_congr rfl fun x hx => ?_
  have hxb : x % primorial w = b := (mem_filter.1 hx).2
  have : GoodTop d w h x ↔ GoodTop d w h b := by rw [goodTop_mod, hxb]
  by_cases hg : GoodTop d w h b
  · rw [if_pos (this.2 hg), if_pos hg]; ring
  · rw [if_neg (fun h' => hg (this.1 h')), if_neg hg]; ring

/-- The admissible residues of `R4`/`HL2a`: `b < W` with `(b, W) = 1` and `g(b)`. -/
theorem admSet_eq_filter (d w h : ℕ) :
    admSet d w h = (range (primorial w)).filter
      (fun b => Nat.Coprime b (primorial w) ∧ GoodTop d w h b) := by
  unfold admSet GoodTop
  refine filter_congr fun b _ => ?_
  constructor
  · intro H
    refine ⟨?_, fun j hj => H j (mem_range.2 (by have := mem_Ico.1 hj; omega))⟩
    have := H 0 (mem_range.2 (by omega))
    simpa [shift] using this
  · rintro ⟨h0, H⟩ j hj
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · simpa [shift] using h0
    · exact H j (mem_Ico.2 ⟨hjpos, by have := mem_range.1 hj; omega⟩)

/-! ### The non-coprime classes: only proper prime powers -/

/-- For `W ≤ X`, every `x ∈ (X, 2X]` with `(x, W) > 1` and `Λ(x) ≠ 0` is a proper prime power. -/
theorem noncop_ppow {w x : ℕ} {X : ℝ} (hWX : (primorial w : ℝ) ≤ X) (hx : x ∈ win X)
    (hc : ¬ Nat.Coprime x (primorial w)) (hv : vM x ≠ 0) : IsPrimePow x ∧ ¬ x.Prime := by
  refine ⟨ArithmeticFunction.vonMangoldt_ne_zero_iff.1 hv, fun hp => ?_⟩
  have hdvd : x ∣ primorial w := by
    by_contra hnd
    exact hc ((Nat.Prime.coprime_iff_not_dvd hp).2 hnd)
  have hle : x ≤ primorial w := Nat.le_of_dvd (HL2a.primorial_pos w) hdvd
  have hxX : X < x := by
    unfold win at hx
    have h1 := (mem_Ioc.1 hx).1
    have := Nat.lt_floor_add_one X
    have h2 : (⌊X⌋₊ : ℝ) + 1 ≤ x := by exact_mod_cast h1
    linarith
  have : (x : ℝ) ≤ primorial w := by exact_mod_cast hle
  linarith

theorem win_le_two {X : ℝ} (hX : 0 ≤ X) {x : ℕ} (hx : x ∈ win X) : (x : ℝ) ≤ 2 * X := by
  unfold win at hx
  exact (Nat.cast_le.2 (mem_Ioc.1 hx).2).trans (Nat.floor_le (by linarith))

/-- The total over the non-coprime classes is `≤ 9 √X (log 4X)^2`. -/
theorem noncop_sum_le (w : ℕ) {X : ℝ} (hX : 1 ≤ X) (hWX : (primorial w : ℝ) ≤ X) :
    ∑ x ∈ (win X).filter (fun x => ¬ Nat.Coprime x (primorial w)), vM x ≤
      9 * Real.sqrt X * Real.log (4 * X) ^ 2 := by
  set L := Real.log (4 * X)
  have hL1 : 1 ≤ L := one_le_log4X hX
  have hsub : ((win X).filter (fun x => ¬ Nat.Coprime x (primorial w))).filter (fun x => vM x ≠ 0)
      ⊆ PP ⌊4 * X⌋₊ := by
    intro x hx
    obtain ⟨hx1, hv⟩ := mem_filter.1 hx
    obtain ⟨hxw, hc⟩ := mem_filter.1 hx1
    have hpp := noncop_ppow hWX hxw hc hv
    refine mem_filter.2 ⟨mem_range.2 (Nat.lt_succ_of_le ?_), hpp⟩
    apply Nat.le_floor
    have := win_le_two (by linarith) hxw
    linarith
  rw [← sum_filter_ne_zero]
  calc ∑ x ∈ ((win X).filter (fun x => ¬ Nat.Coprime x (primorial w))).filter (fun x => vM x ≠ 0),
        vM x
      ≤ ∑ _x ∈ ((win X).filter (fun x => ¬ Nat.Coprime x (primorial w))).filter
          (fun x => vM x ≠ 0), L := by
        refine sum_le_sum fun x hx => ?_
        have hxw := (mem_filter.1 (mem_filter.1 hx).1).1
        have := win_le_two (by linarith) hxw
        exact (vM_bounds hX (by linarith)).2
    _ = (((win X).filter (fun x => ¬ Nat.Coprime x (primorial w))).filter
          (fun x => vM x ≠ 0)).card * L := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (PP ⌊4 * X⌋₊).card * L :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card hsub) (by linarith)
    _ ≤ (9 * Real.sqrt X * L) * L :=
        mul_le_mul_of_nonneg_right (card_PP_real X hX) (by linarith)
    _ = 9 * Real.sqrt X * L ^ 2 := by ring

/-! ### The explicit bound -/

theorem rho_le_W (w : ℕ) : rho w ≤ primorial w := by
  unfold rho
  have hφ : (1 : ℝ) ≤ Nat.totient (primorial w) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (totient_primorial_pos w).ne'
  exact div_le_self (Nat.cast_nonneg _) hφ

/-- The main term: `X^{-1} ρ^d · #adm · X/φ(W) = 𝔖_{d,w}(h)`. -/
theorem main_term_eq (d w h : ℕ) (X : ℝ) (hX : X ≠ 0) :
    (1 / X) * rho w ^ d * ((admSet d w h).card * (X / (Nat.totient (primorial w) : ℝ))) =
      SdTrunc d w h := by
  have hk := kappa_mul_card d w h
  have hW : (primorial w : ℝ) ≠ 0 := by exact_mod_cast (HL2a.primorial_pos w).ne'
  have hφ : (Nat.totient (primorial w) : ℝ) ≠ 0 := by
    exact_mod_cast (totient_primorial_pos w).ne'
  have hS : SdTrunc d w h = SdLoc d w h := rfl
  rw [hS, ← hk]
  unfold rho
  rw [pow_succ]
  field_simp

/-- **Explicit form of R2.** For `X ≥ 2`, `W ≤ X`, and the Siegel–Walfisz bound at modulus `W`
(constant `C`, exponent `N`), uniformly in `h`:
`|S_{d,d+1}(X;h) − 𝔖_{d,w}(h)| ≤ ρ^d (W C (log X)^{-N} + 9 X^{-1/2} (log 4X)^2)`. -/
theorem abs_Sdk_top_sub_le (d w h : ℕ) (N C : ℝ) (X : ℝ) (hX : 2 ≤ X)
    (hWX : (primorial w : ℝ) ≤ X)
    (hSW : ∀ b : ℕ, b < primorial w → Nat.Coprime b (primorial w) →
      |∑ x ∈ (win X).filter (fun x => x % primorial w = b), vM x -
          X / (Nat.totient (primorial w) : ℝ)| ≤ C * X / Real.log X ^ N) :
    |Sdk d (d + 1) w X h - SdTrunc d w h| ≤
      rho w ^ d * (primorial w * (C / Real.log X ^ N) +
        9 * Real.log (4 * X) ^ 2 / Real.sqrt X) := by
  set W := primorial w with hWdef
  have hX0 : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  have hW0 : 0 < W := HL2a.primorial_pos w
  set φ : ℝ := (Nat.totient W : ℝ) with hφdef
  set F : ℕ → ℝ := fun b => ∑ x ∈ (win X).filter (fun x => x % W = b), vM x with hFdef
  set A := (range W).filter (fun b => Nat.Coprime b W ∧ GoodTop d w h b) with hAdef
  set B := (range W).filter (fun b => ¬ Nat.Coprime b W ∧ GoodTop d w h b) with hBdef
  have hρ0 : 0 ≤ rho w := (rho_pos w).le
  -- the sum over residue classes
  have hsplit : ∑ b ∈ range W, (if GoodTop d w h b then 1 else 0) * F b =
      ∑ b ∈ A, F b + ∑ b ∈ B, F b := by
    rw [hAdef, hBdef, sum_filter, sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun b _ => ?_
    by_cases hg : GoodTop d w h b <;> by_cases hc : Nat.Coprime b W <;> simp [hg, hc]
  have hSdk : Sdk d (d + 1) w X h = (1 / X) * rho w ^ d * (∑ b ∈ A, F b + ∑ b ∈ B, F b) := by
    rw [Sdk_top_eq_sum, sum_split_mod, hsplit]
  have hA : A = admSet d w h := (admSet_eq_filter d w h).symm
  have hmain := main_term_eq d w h X hX0.ne'
  rw [← hA] at hmain
  -- error on the coprime classes
  have hEA : |∑ b ∈ A, (F b - X / φ)| ≤ W * (C * X / Real.log X ^ N) := by
    calc |∑ b ∈ A, (F b - X / φ)| ≤ ∑ b ∈ A, |F b - X / φ| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _b ∈ A, C * X / Real.log X ^ N := by
          refine sum_le_sum fun b hb => ?_
          obtain ⟨hbW, hc, _⟩ := mem_filter.1 hb
          exact hSW b (mem_range.1 hbW) hc
      _ = A.card * (C * X / Real.log X ^ N) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ W * (C * X / Real.log X ^ N) := by
          have hCnn : 0 ≤ C * X / Real.log X ^ N := by
            -- nonnegative since it bounds an absolute value (if `W ≥ 1` there is `b = 1`)
            have h1 : (1 : ℕ) < W ∨ W = 1 := by omega
            rcases h1 with h1 | h1
            · exact (abs_nonneg _).trans (hSW 1 h1 (Nat.coprime_one_left _))
            · have := hSW 0 (by omega) (by rw [h1]; exact Nat.coprime_one_right _)
              exact (abs_nonneg _).trans this
          have hAc : (A.card : ℝ) ≤ W := by
            have := card_filter_le (range W) (fun b => Nat.Coprime b W ∧ GoodTop d w h b)
            rw [card_range] at this; exact_mod_cast this
          exact mul_le_mul_of_nonneg_right hAc hCnn
  -- the non-coprime classes
  have hEB0 : 0 ≤ ∑ b ∈ B, F b :=
    sum_nonneg fun b _ => sum_nonneg fun x _ => ArithmeticFunction.vonMangoldt_nonneg
  have hEB : ∑ b ∈ B, F b ≤ 9 * Real.sqrt X * Real.log (4 * X) ^ 2 := by
    refine le_trans ?_ (noncop_sum_le w hX1 hWX)
    rw [hFdef]
    simp only
    rw [← sum_biUnion]
    · refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg
      intro x hx
      obtain ⟨b, hb, hxb⟩ := mem_biUnion.1 hx
      obtain ⟨hxw, hxmod⟩ := mem_filter.1 hxb
      obtain ⟨_, hbc, _⟩ := mem_filter.1 hb
      refine mem_filter.2 ⟨hxw, fun hc => hbc ?_⟩
      rw [← hxmod]
      have hx' : x = W * (x / W) + x % W := (Nat.div_add_mod x W).symm
      rw [hx', coprime_split] at hc
      exact hc
    · intro b₁ _ b₂ _ hne
      refine disjoint_left.2 fun x h1 h2 => hne ?_
      rw [← (mem_filter.1 h1).2, ← (mem_filter.1 h2).2]
  -- assemble
  have hdiff : Sdk d (d + 1) w X h - SdTrunc d w h =
      (1 / X) * rho w ^ d * (∑ b ∈ A, (F b - X / φ) + ∑ b ∈ B, F b) := by
    rw [hSdk, ← hmain, sum_sub_distrib, sum_const, nsmul_eq_mul]
    ring
  have hsX : 0 < Real.sqrt X := Real.sqrt_pos.2 hX0
  rw [hdiff, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (1 / X) * rho w ^ d)]
  have htri : |∑ b ∈ A, (F b - X / φ) + ∑ b ∈ B, F b| ≤
      W * (C * X / Real.log X ^ N) + 9 * Real.sqrt X * Real.log (4 * X) ^ 2 := by
    refine (abs_add_le _ _).trans (add_le_add hEA ?_)
    rw [abs_of_nonneg hEB0]; exact hEB
  calc (1 / X) * rho w ^ d * |∑ b ∈ A, (F b - X / φ) + ∑ b ∈ B, F b|
      ≤ (1 / X) * rho w ^ d * (W * (C * X / Real.log X ^ N) +
          9 * Real.sqrt X * Real.log (4 * X) ^ 2) :=
        mul_le_mul_of_nonneg_left htri (by positivity)
    _ = rho w ^ d * (W * (C / Real.log X ^ N) +
          9 * Real.log (4 * X) ^ 2 * (Real.sqrt X / X)) := by
        field_simp
    _ = rho w ^ d * (W * (C / Real.log X ^ N) + 9 * Real.log (4 * X) ^ 2 / Real.sqrt X) := by
        rw [Real.sqrt_div_self']; ring

/-! ### R2: the `o(1)` statement -/

/-- `(log X)^a (log 4X)^2 / √X → 0`. -/
theorem tendsto_logpow_div_sqrt (a : ℕ) :
    Tendsto (fun X : ℝ => Real.log X ^ a * (Real.log (4 * X) ^ 2 / Real.sqrt X)) atTop (𝓝 0) := by
  -- `(log X)^a (log 4X)^2 ≤ 4 (log X)^{a+2}` for `X ≥ 4`, and `(log X)^{a+2} = o(X^{1/2})`
  have hlo := isLittleO_log_rpow_rpow_atTop ((a : ℝ) + 2) (show (0 : ℝ) < 1 / 2 by norm_num)
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hb := hlo.bound (show (0 : ℝ) < ε / 8 by positivity)
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.1 hb
  refine ⟨max X₀ 4, fun X hX => ?_⟩
  have hX4 : 4 ≤ X := le_of_max_le_right hX
  have hX0 : 0 < X := by linarith
  have hlogX : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
  have hl3 : Real.log (4 * X) ≤ 2 * Real.log X := by
    rw [Real.log_mul (by norm_num) hX0.ne']
    have : Real.log 4 ≤ Real.log X := Real.log_le_log (by norm_num) hX4
    linarith
  have hl4 : 0 ≤ Real.log (4 * X) := Real.log_nonneg (by linarith)
  have hsX : 0 < Real.sqrt X := Real.sqrt_pos.2 hX0
  have hB := hX₀ X (le_of_max_le_left hX)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hlogX _),
    abs_of_nonneg (Real.rpow_nonneg hX0.le _),
    show ((a : ℝ) + 2) = ((a + 2 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast,
    ← Real.sqrt_eq_rpow] at hB
  have hnn : 0 ≤ Real.log X ^ a * (Real.log (4 * X) ^ 2 / Real.sqrt X) := by positivity
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  have h1 : Real.log X ^ a * Real.log (4 * X) ^ 2 ≤ 4 * Real.log X ^ (a + 2) := by
    have : Real.log (4 * X) ^ 2 ≤ (2 * Real.log X) ^ 2 := pow_le_pow_left₀ hl4 hl3 2
    calc Real.log X ^ a * Real.log (4 * X) ^ 2 ≤ Real.log X ^ a * (2 * Real.log X) ^ 2 :=
          mul_le_mul_of_nonneg_left this (pow_nonneg hlogX _)
      _ = 4 * Real.log X ^ (a + 2) := by ring
  calc Real.log X ^ a * (Real.log (4 * X) ^ 2 / Real.sqrt X)
      = (Real.log X ^ a * Real.log (4 * X) ^ 2) / Real.sqrt X := by ring
    _ ≤ (4 * Real.log X ^ (a + 2)) / Real.sqrt X := div_le_div_of_nonneg_right h1 hsX.le
    _ ≤ (4 * (ε / 8 * Real.sqrt X)) / Real.sqrt X :=
        div_le_div_of_nonneg_right (by linarith) hsX.le
    _ = ε / 2 := by field_simp; ring
    _ < ε := by linarith

/-- **Node R2 (v7.1 l.512).** Assume Siegel–Walfisz. Let `w : ℝ → ℕ` be any function with
`W(X) = ∏_{p ≤ w(X)} p ≤ log X` for all large `X` (the paper takes `W ≤ (log log X)^{1/100}`).
Then `S_{d,d+1}(X;h) = 𝔖_{d,w(X)}(h) + o(1)` uniformly in `h`: for every `ε > 0`, for all large
`X`, `|S_{d,d+1}(X;h) − 𝔖_{d,w(X)}(h)| ≤ ε` for every `h ∈ ℕ`. -/
theorem baseTerm (hSW : Inputs.SiegelWalfisz) (d : ℕ) (w : ℝ → ℕ)
    (hW : ∀ᶠ X : ℝ in atTop, (primorial (w X) : ℝ) ≤ Real.log X) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℝ in atTop, ∀ h : ℕ,
      |Sdk d (d + 1) (w X) X h - SdTrunc d (w X) h| ≤ ε := by
  intro ε hε
  obtain ⟨C, hC⟩ := hSW ((d : ℝ) + 2) (by positivity)
  set C' := max C 0
  -- the two error terms tend to `0`
  have h1 : Tendsto (fun X : ℝ => C' / Real.log X) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  have h2 := tendsto_logpow_div_sqrt d
  have hev1 := h1.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 2 by positivity))
  have hev2 := h2.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 18 by positivity))
  filter_upwards [hW, hev1, hev2, eventually_ge_atTop (Real.exp 1), eventually_ge_atTop (2 : ℝ)]
    with X hWX hX1 hX2 hXe hX2'
  intro h
  have hX0 : 0 < X := by linarith
  have hL1 : 1 ≤ Real.log X := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hXe
  have hL0 : 0 < Real.log X := by linarith
  have hWX' : (primorial (w X) : ℝ) ≤ X :=
    hWX.trans ((Real.log_le_sub_one_of_pos hX0).trans (by linarith))
  have hWN : (primorial (w X) : ℝ) ≤ Real.log X ^ ((d : ℝ) + 2) := by
    refine hWX.trans ?_
    calc Real.log X = Real.log X ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ Real.log X ^ ((d : ℝ) + 2) :=
          Real.rpow_le_rpow_of_exponent_le hL1 (by have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith)
  have hC'0 : 0 ≤ C' := le_max_right _ _
  have hb := abs_Sdk_top_sub_le d (w X) h ((d : ℝ) + 2) C' X hX2' hWX'
    (fun b hb hc => (hC X hX2' (primorial (w X)) b (HL2a.primorial_pos _) hWN hb hc).trans (by
      have : 0 ≤ X / Real.log X ^ ((d : ℝ) + 2) := by positivity
      have h := mul_le_mul_of_nonneg_right (le_max_left C 0) this
      simpa [mul_div_assoc] using h))
  refine hb.trans ?_
  -- `ρ^d (W C' L^{-(d+2)} + 9 (log 4X)^2/√X) ≤ C'/L + 9 L^d (log 4X)^2/√X`, using `ρ ≤ W ≤ L`
  set L := Real.log X with hLdef
  set W : ℝ := ((primorial (w X) : ℕ) : ℝ) with hWdef
  have hρ0 : 0 ≤ rho (w X) := (rho_pos _).le
  have hρL : rho (w X) ≤ L := (rho_le_W _).trans hWX
  have hW0 : 0 ≤ W := Nat.cast_nonneg _
  have hρd : rho (w X) ^ d ≤ L ^ d := pow_le_pow_left₀ hρ0 hρL d
  have hLpow : L ^ ((d : ℝ) + 2) = L ^ (d + 2) := by
    rw [show ((d : ℝ) + 2) = ((d + 2 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  rw [hLpow]
  have hLd : 0 < L ^ (d + 2) := pow_pos hL0 _
  have hsX : 0 < Real.sqrt X := Real.sqrt_pos.2 hX0
  have hin : W * (C' / L ^ (d + 2)) + 9 * Real.log (4 * X) ^ 2 / Real.sqrt X ≤
      L * (C' / L ^ (d + 2)) + 9 * Real.log (4 * X) ^ 2 / Real.sqrt X := by
    have := mul_le_mul_of_nonneg_right hWX (by positivity : 0 ≤ C' / L ^ (d + 2))
    linarith
  have hnn : 0 ≤ W * (C' / L ^ (d + 2)) + 9 * Real.log (4 * X) ^ 2 / Real.sqrt X := by positivity
  calc rho (w X) ^ d * (W * (C' / L ^ (d + 2)) + 9 * Real.log (4 * X) ^ 2 / Real.sqrt X)
      ≤ L ^ d * (L * (C' / L ^ (d + 2)) + 9 * Real.log (4 * X) ^ 2 / Real.sqrt X) :=
        mul_le_mul hρd hin hnn (pow_nonneg hL0.le _)
    _ = C' / L + 9 * (L ^ d * (Real.log (4 * X) ^ 2 / Real.sqrt X)) := by
        field_simp
        ring
    _ ≤ ε := by
        have e1 : C' / L < ε / 2 := hX1
        have e2 : L ^ d * (Real.log (4 * X) ^ 2 / Real.sqrt X) < ε / 18 := hX2
        linarith

end H4P.HL.D
