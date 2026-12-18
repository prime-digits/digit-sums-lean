import DigitSums.H4P.HL2a_UrRescale

/-!
# HL2a_UrDual — blueprint node U3 (the dual-function identity in the proof of `thm:ur-uniform`)

Paper: `notes/duet/inputs-h4-paper/H4-reframed-v3-r10362.tex` (v3), proof of `thm:ur-uniform`,
line 649:

> At `M_0 = 4N`, setting `g = F / log(2N)` (which is `1`-bounded since `|f_0(n)| ≤ log(2N)` on
> `[N, 2N)`), the dual-function identity gives
> `‖F‖_{U^r(ℤ/M_0ℤ)}^{2^r} = (log(2N))^{2^r - 1} (4N)^{-1} ∑_{n∈I} F(n) \overline{𝒟_r g(n)}`,
> where `𝒟_r g` is a `1`-bounded `U^r`-dual function on `ℤ/M_0ℤ`.

The paper does not define `𝒟_r g`; "`U^r`-dual function" is the averaged form of
`lem:dual-insert` (`SpecHL.dualFn`, v3 line 617). With that form the identity holds with
`𝒟_r g := dualFn r M_0 (conj ∘ g)` (the dual function built from the `1`-bounded `\bar g`), since
`\overline{dualFn(\bar g)} = dualFn(g)` (`conj_dualFn`).

What is PROVED here (complete proofs):
* `gowersSum_eq_dual`: `∑_{x,h} ∏_ω 𝒞^{|ω|}F(x+ω·h) = M^r ∑_x F(x) dualFn(F)(x)` (split off
  `ω = 0`).
* `dualFn_ofReal_mul`: `dualFn(L·g) = L^{2^r-1} dualFn(g)` for real `L` (`2^r - 1` factors).
* `conj_dualFn`, `norm_dualFn_le` (a dual function of a `1`-bounded `g` is `1`-bounded).
* `dual_identity`: for any `M ≥ 1`, real `L ≠ 0`, `F : ℕ → ℂ` vanishing off `I = [a, a')`,
  `a' ≤ M`, with `g(x) = F(x.val)/L` and `𝒟 = dualFn r M (conj ∘ g)`:
  `M^{-(r+1)} ∑_{x,h} ∏_ω 𝒞^{|ω|}F(x+ω·h) = L^{2^r-1} M^{-1} ∑_{n∈I} F(n) \overline{𝒟(n)}`
  (complex identity), hence `gowersPow r M F = Re(RHS)` (`gowersPow_dual_identity`; `gowersPow`
  is the real part by definition).
* `ur_dual_identity_Fur`: the paper's instance: `M_0 = 4N`, `L = log(2N)`, `F = Fur f₀ b P γ R a a'`
  with `N ≤ a`, `a' ≤ 2N`, `N ≥ 2`, and every weight `f₀ ∈ {1, Λ, 1_P, μ, λ}`; there `g` is
  `1`-bounded (`norm_Fur_div_log_le`), so `𝒟` is a `1`-bounded dual function.

Paper finding (PROVED, `Fur_not_one_bounded_at_N_one`): "`g = F/log(2N)` is `1`-bounded since
`|f₀(n)| ≤ log(2N)` on `[N, 2N)`" fails at `N = 1` for `f₀ ∈ {1, μ, λ}` (each has `|f₀(1)| = 1`;
`Λ(1) = 1_P(1) = 0`): e.g. `f₀ = 1`, `n = 1`: `|F(1)| = 1 > log 2`. It holds for every `N ≥ 2` (`log 4 > 1`), which is all the
asymptotic argument needs. The identity itself (`dual_identity`) needs no boundedness.
-/

open Finset

namespace H4P.HL2a

open H4P.SpecHL

/-! ### Algebra of `dualFn` -/

theorem cubeWeight_zero (r : ℕ) : cubeWeight (fun _ : Fin r => false) = 0 := by
  simp [cubeWeight]

theorem conjPow_zero (z : ℂ) : conjPow 0 z = z := by simp [conjPow]

/-- Splitting off the vertex `ω = 0`. -/
theorem gowersSum_eq_dual (r M : ℕ) [NeZero M] (F : ZMod M → ℂ) :
    gowersSum r M F = (M : ℂ) ^ r * ∑ x : ZMod M, F x * dualFn r M F x := by
  unfold gowersSum dualFn
  rw [mul_sum]
  refine sum_congr rfl fun x _ => ?_
  have hM : ((M : ℂ) ^ r) ≠ 0 := pow_ne_zero _ (by exact_mod_cast NeZero.ne M)
  rw [show (M : ℂ) ^ r * (F x * (((M : ℂ) ^ r)⁻¹ * ∑ h : Fin r → ZMod M,
      ∏ ω ∈ univ.filter (fun ω : Fin r → Bool => ω ≠ fun _ => false),
        conjPow (cubeWeight ω) (F (x + dotZ ω h)))) =
      F x * ∑ h : Fin r → ZMod M,
      ∏ ω ∈ univ.filter (fun ω : Fin r → Bool => ω ≠ fun _ => false),
        conjPow (cubeWeight ω) (F (x + dotZ ω h)) by field_simp]
  rw [mul_sum]
  refine sum_congr rfl fun h _ => ?_
  rw [filter_ne', ← mul_prod_erase univ _ (mem_univ (fun _ : Fin r => false)), cubeWeight_zero,
    conjPow_zero, dotZ_zero, add_zero]

theorem conjPow_ofReal_mul (k : ℕ) (L : ℝ) (z : ℂ) :
    conjPow k ((L : ℂ) * z) = (L : ℂ) * conjPow k z := by
  unfold conjPow
  split_ifs
  · rfl
  · rw [map_mul, Complex.conj_ofReal]

theorem card_nonzero_cube (r : ℕ) :
    (univ.filter (fun ω : Fin r → Bool => ω ≠ fun _ => false)).card = 2 ^ r - 1 := by
  rw [filter_ne', card_erase_of_mem (mem_univ _), card_univ]
  simp

/-- `dualFn(L·g) = L^{2^r - 1} dualFn(g)` for real `L`. -/
theorem dualFn_ofReal_mul (r M : ℕ) [NeZero M] (L : ℝ) (g : ZMod M → ℂ) (n : ZMod M) :
    dualFn r M (fun x => (L : ℂ) * g x) n = (L : ℂ) ^ (2 ^ r - 1) * dualFn r M g n := by
  unfold dualFn
  simp_rw [conjPow_ofReal_mul, prod_mul_distrib, prod_const, card_nonzero_cube, ← mul_sum]
  ring

theorem conj_conjPow (k : ℕ) (z : ℂ) :
    (starRingEnd ℂ) (conjPow k z) = conjPow k ((starRingEnd ℂ) z) := by
  unfold conjPow; split_ifs <;> rfl

/-- `\overline{dualFn(g)} = dualFn(\bar g)`. -/
theorem conj_dualFn (r M : ℕ) [NeZero M] (g : ZMod M → ℂ) (n : ZMod M) :
    (starRingEnd ℂ) (dualFn r M g n) = dualFn r M (fun x => (starRingEnd ℂ) (g x)) n := by
  unfold dualFn
  rw [map_mul, map_inv₀, map_pow, Complex.conj_natCast, map_sum]
  congr 1
  refine sum_congr rfl fun h _ => ?_
  rw [map_prod]
  exact prod_congr rfl fun ω _ => conj_conjPow _ _

theorem norm_conjPow (k : ℕ) (z : ℂ) : ‖conjPow k z‖ = ‖z‖ := by
  unfold conjPow; split_ifs
  · rfl
  · exact Complex.norm_conj z

/-- A dual function of a `1`-bounded `g` is `1`-bounded. -/
theorem norm_dualFn_le (r M : ℕ) [NeZero M] (g : ZMod M → ℂ) (hg : ∀ x, ‖g x‖ ≤ 1)
    (n : ZMod M) : ‖dualFn r M g n‖ ≤ 1 := by
  unfold dualFn
  rw [norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
  have hM : (0 : ℝ) < (M : ℝ) ^ r := pow_pos (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)) _
  rw [inv_mul_le_iff₀ hM, mul_one]
  refine (norm_sum_le _ _).trans ?_
  have hcard : (univ : Finset (Fin r → ZMod M)).card = M ^ r := by simp
  calc ∑ h : Fin r → ZMod M, ‖∏ ω ∈ univ.filter (fun ω : Fin r → Bool => ω ≠ fun _ => false),
          conjPow (cubeWeight ω) (g (n + dotZ ω h))‖
      ≤ ∑ _h : Fin r → ZMod M, (1 : ℝ) := by
        refine sum_le_sum fun h _ => ?_
        rw [norm_prod]
        refine prod_le_one₀ (fun _ _ => norm_nonneg _) fun ω _ => ?_
        rw [norm_conjPow]; exact hg _
    _ = (M : ℝ) ^ r := by rw [sum_const, hcard]; simp

/-! ### From `ℤ/Mℤ` to the interval `I` -/

theorem sum_zmod_eq_sum_range (M : ℕ) [NeZero M] (Ψ : ZMod M → ℂ) :
    ∑ x : ZMod M, Ψ x = ∑ n ∈ range M, Ψ (n : ZMod M) := by
  refine sum_nbij' (fun x => x.val) (fun n => (n : ZMod M)) ?_ ?_ ?_ ?_ ?_
  · intro x _; exact mem_range.2 (ZMod.val_lt x)
  · intro n _; exact mem_univ _
  · intro x _; exact ZMod.natCast_zmod_val x
  · intro n hn
    show ((n : ZMod M)).val = n
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (mem_range.1 hn)]
  · intro x _; rw [ZMod.natCast_zmod_val]

theorem sum_zmod_eq_sum_Ico (M : ℕ) [NeZero M] (a a' : ℕ) (ha' : a' ≤ M) (F : ℕ → ℂ)
    (hF : ∀ n, n ∉ Ico a a' → F n = 0) (Φ : ZMod M → ℂ) :
    ∑ x : ZMod M, F x.val * Φ x = ∑ n ∈ Ico a a', F n * Φ (n : ZMod M) := by
  rw [sum_zmod_eq_sum_range]
  have h1 : ∀ n ∈ range M, F ((n : ZMod M).val) * Φ (n : ZMod M) = F n * Φ (n : ZMod M) := by
    intro n hn; rw [ZMod.val_natCast, Nat.mod_eq_of_lt (mem_range.1 hn)]
  rw [sum_congr rfl h1]
  symm
  refine sum_subset (fun n hn => mem_range.2 (by have := mem_Ico.1 hn; omega)) ?_
  intro n _ hn; rw [hF n hn, zero_mul]

/-! ### The dual-function identity -/

/-- **U3, complex form.** For `M ≥ 1`, real `L ≠ 0`, `F` vanishing off `I = [a, a')`, `a' ≤ M`,
`g(x) = F(x.val)/L` and `𝒟 = dualFn r M (\bar g)`:
`M^{-(r+1)} ∑_{x,h} ∏_ω 𝒞^{|ω|}F(x+ω·h) = L^{2^r-1} M^{-1} ∑_{n∈I} F(n) \overline{𝒟(n)}`. -/
theorem dual_identity (r M : ℕ) [NeZero M] (L : ℝ) (hL : L ≠ 0) (a a' : ℕ) (ha' : a' ≤ M)
    (F : ℕ → ℂ) (hF : ∀ n, n ∉ Ico a a' → F n = 0) :
    ((M : ℂ) ^ (r + 1))⁻¹ * gowersSum r M (fun x => F x.val) =
      (L : ℂ) ^ (2 ^ r - 1) * (M : ℂ)⁻¹ *
        ∑ n ∈ Ico a a', F n * (starRingEnd ℂ)
          (dualFn r M (fun x => (starRingEnd ℂ) (F x.val / L)) (n : ZMod M)) := by
  have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL
  have hM : (M : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne M
  have hD : ∀ x : ZMod M, dualFn r M (fun y => F y.val) x =
      (L : ℂ) ^ (2 ^ r - 1) * (starRingEnd ℂ)
        (dualFn r M (fun y => (starRingEnd ℂ) (F y.val / L)) x) := by
    intro x
    rw [conj_dualFn]
    simp only [starRingEnd_self_apply]
    rw [← dualFn_ofReal_mul]
    congr 1; funext y; field_simp
  rw [gowersSum_eq_dual]
  simp_rw [hD]
  rw [sum_zmod_eq_sum_Ico M a a' ha' F hF (fun x => (L : ℂ) ^ (2 ^ r - 1) * (starRingEnd ℂ)
    (dualFn r M (fun y => (starRingEnd ℂ) (F y.val / L)) x))]
  rw [mul_sum, mul_sum, mul_sum]
  refine sum_congr rfl fun n _ => ?_
  rw [pow_succ]
  field_simp

/-- **U3 (v3 line 649), as stated for `gowersPow`.** Under the hypotheses of `dual_identity`,
`‖F‖_{U^r(ℤ/Mℤ)}^{2^r} = Re[L^{2^r-1} M^{-1} ∑_{n∈I} F(n) \overline{𝒟(n)}]`. -/
theorem gowersPow_dual_identity (r M : ℕ) [NeZero M] (L : ℝ) (hL : L ≠ 0) (a a' : ℕ)
    (ha' : a' ≤ M) (F : ℕ → ℂ) (hF : ∀ n, n ∉ Ico a a' → F n = 0) :
    gowersPow r M (fun x => F x.val) =
      ((L : ℂ) ^ (2 ^ r - 1) * (M : ℂ)⁻¹ *
        ∑ n ∈ Ico a a', F n * (starRingEnd ℂ)
          (dualFn r M (fun x => (starRingEnd ℂ) (F x.val / L)) (n : ZMod M))).re := by
  rw [gowersPow_eq, dual_identity r M L hL a a' ha' F hF]

/-! ### The paper's instance: `M_0 = 4N`, `L = log(2N)`, `F = Fur` -/

theorem one_lt_log_four : 1 < Real.log 4 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have := Real.exp_one_lt_d9
  linarith

theorem abs_weight_le (f₀ : ℕ → ℝ) (hf : IsWeight f₀) (N n : ℕ) (hN : 2 ≤ N) (hn1 : N ≤ n)
    (hn2 : n < 2 * N) : |f₀ n| ≤ Real.log (2 * N) := by
  have hlog4 : Real.log 4 ≤ Real.log (2 * N) :=
    Real.log_le_log (by norm_num) (by have : (2 : ℝ) ≤ N := (by exact_mod_cast hN); linarith)
  have h1 : (1 : ℝ) ≤ Real.log (2 * N) := by linarith [one_lt_log_four]
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · simpa using h1
  · rw [abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    refine ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log (by
      have : (2 : ℝ) ≤ n := by exact_mod_cast (hN.trans hn1)
      linarith) ?_)
    have : (n : ℝ) < 2 * N := by exact_mod_cast hn2
    linarith
  · dsimp only; split_ifs <;> simp <;> linarith
  · have := ArithmeticFunction.abs_moebius_le_one (n := n)
    have h2 : |((ArithmeticFunction.moebius n : ℤ) : ℝ)| ≤ 1 := by exact_mod_cast this
    exact h2.trans h1
  · have hn0 : n ≠ 0 := by omega
    have h2 : |((ArithmeticFunction.liouville n : ℤ) : ℝ)| ≤ 1 := by
      rw [ArithmeticFunction.liouville_apply hn0]
      simp
    exact h2.trans h1

theorem norm_Fur_le (f₀ : ℕ → ℝ) (b : ℕ) (P : Polynomial ℤ) (γ : ℝ) (R : Polynomial ℝ)
    (a a' n : ℕ) : ‖Fur f₀ b P γ R a a' n‖ ≤ (if n ∈ Ico a a' then |f₀ n| else 0) := by
  unfold Fur
  split_ifs
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    unfold e; rw [Complex.norm_exp]
    simp
  · simp

/-- `g = F/log(2N)` is `1`-bounded for `N ≥ 2`, `[a, a') ⊆ [N, 2N)` and every weight. -/
theorem norm_Fur_div_log_le (f₀ : ℕ → ℝ) (hf : IsWeight f₀) (b : ℕ) (P : Polynomial ℤ) (γ : ℝ)
    (R : Polynomial ℝ) (N a a' : ℕ) (hN : 2 ≤ N) (ha : N ≤ a) (ha' : a' ≤ 2 * N) (n : ℕ) :
    ‖Fur f₀ b P γ R a a' n / (Real.log (2 * N) : ℂ)‖ ≤ 1 := by
  have hlog : 0 < Real.log (2 * N) := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    exact Real.log_pos (by linarith)
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlog, div_le_one hlog]
  refine (norm_Fur_le f₀ b P γ R a a' n).trans ?_
  split_ifs with hI
  · have := mem_Ico.1 hI
    exact abs_weight_le f₀ hf N n hN (by omega) (by omega)
  · exact hlog.le

/-- **U3 for the function of `thm:ur-uniform` (v3 line 649).** For `N ≥ 2`, `[a, a') ⊆ [N, 2N)`,
`M_0 = 4N`, `L = log(2N)`, `F = Fur f₀ b P γ R a a'` with `f₀` a weight, `g = F/L`:
`‖F‖_{U^r(ℤ/M_0ℤ)}^{2^r} = Re[(log 2N)^{2^r-1} (4N)^{-1} ∑_{n∈I} F(n) \overline{𝒟_r g(n)}]`
with `𝒟_r g = dualFn r M_0 (\bar g)`, a dual function of the averaged form built from the
`1`-bounded `\bar g`, itself `1`-bounded. -/
theorem ur_dual_identity_Fur (r N : ℕ) (hN : 2 ≤ N) (f₀ : ℕ → ℝ) (hf : IsWeight f₀) (b : ℕ)
    (P : Polynomial ℤ) (γ : ℝ) (R : Polynomial ℝ) (a a' : ℕ) (ha : N ≤ a) (ha' : a' ≤ 2 * N) :
    haveI : NeZero (4 * N) := ⟨by omega⟩
    gowersPow r (4 * N) (fun x => Fur f₀ b P γ R a a' x.val) =
        ((Real.log (2 * N) : ℂ) ^ (2 ^ r - 1) * ((4 * N : ℕ) : ℂ)⁻¹ *
          ∑ n ∈ Ico a a', Fur f₀ b P γ R a a' n * (starRingEnd ℂ)
            (dualFn r (4 * N) (fun x => (starRingEnd ℂ)
              (Fur f₀ b P γ R a a' x.val / (Real.log (2 * N) : ℂ))) (n : ZMod (4 * N)))).re ∧
      (∀ x : ZMod (4 * N),
        ‖(starRingEnd ℂ) (Fur f₀ b P γ R a a' x.val / (Real.log (2 * N) : ℂ))‖ ≤ 1) ∧
      (∀ n : ZMod (4 * N), ‖dualFn r (4 * N) (fun x => (starRingEnd ℂ)
          (Fur f₀ b P γ R a a' x.val / (Real.log (2 * N) : ℂ))) n‖ ≤ 1) := by
  haveI : NeZero (4 * N) := ⟨by omega⟩
  have hlog : Real.log (2 * N) ≠ 0 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    exact (Real.log_pos (by linarith)).ne'
  have hg : ∀ x : ZMod (4 * N),
      ‖(starRingEnd ℂ) (Fur f₀ b P γ R a a' x.val / (Real.log (2 * N) : ℂ))‖ ≤ 1 := by
    intro x
    rw [Complex.norm_conj]
    exact norm_Fur_div_log_le f₀ hf b P γ R N a a' hN ha ha' _
  refine ⟨?_, hg, fun n => norm_dualFn_le r (4 * N) _ hg n⟩
  refine gowersPow_dual_identity r (4 * N) (Real.log (2 * N)) hlog a a' (by omega) _ ?_
  intro n hn
  unfold Fur; rw [if_neg hn]

/-- **Finding (v3 line 649).** At `N = 1` the bound `|f₀(n)| ≤ log(2N)` fails: with `f₀ = 1`,
`I = [1, 2)`, `n = 1`, `|F(1)| = 1 > log 2`, so `g = F/log(2N)` is not `1`-bounded. -/
theorem Fur_not_one_bounded_at_N_one (b : ℕ) (P : Polynomial ℤ) (γ : ℝ) (R : Polynomial ℝ) :
    Real.log (2 * (1 : ℕ)) < ‖Fur (fun _ => 1) b P γ R 1 2 1‖ := by
  have h1 : ‖Fur (fun _ => 1) b P γ R 1 2 1‖ = 1 := by
    unfold Fur
    rw [if_pos (by simp)]
    rw [norm_mul]
    unfold e; rw [Complex.norm_exp]
    simp
  rw [h1]
  have := Real.log_two_lt_d9
  norm_num
  linarith

end H4P.HL2a

#print axioms H4P.HL2a.gowersSum_eq_dual
#print axioms H4P.HL2a.dualFn_ofReal_mul
#print axioms H4P.HL2a.conj_dualFn
#print axioms H4P.HL2a.norm_dualFn_le
#print axioms H4P.HL2a.dual_identity
#print axioms H4P.HL2a.gowersPow_dual_identity
#print axioms H4P.HL2a.norm_Fur_div_log_le
#print axioms H4P.HL2a.ur_dual_identity_Fur
#print axioms H4P.HL2a.Fur_not_one_bounded_at_N_one
