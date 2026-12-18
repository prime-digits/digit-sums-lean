import DigitSums.H4P.HL.D.R15_Contradiction

/-!
# Node R10 (Duet D): applying Peluse [Pel20, Thm 3.3] at l.541–545

Paper: `notes/duet/out/lean-h4c/final-papers/v7.1/H4-final-v7.1.tex`, l.541–545 ("the lowest-degree
remaining polynomial `P_k` sits in the slot controlled verbatim by Peluse [Pel20, Theorem 3.3]").
Source of the published input: Peluse, *Bounds for sets with no polynomial progressions*,
arXiv:1909.00309 (`notes/duet/inputs-h4-paper/cited-sources/Peluse-1909.00309.tex`),
Definition 3.1 (l.222–225) and Theorem 3.3 (l.249–261).

## What this file contains

* `Inputs.HasCQCoeffs`, `Inputs.pelLam`, `Inputs.PeluseThm33` — a transcription of [Pel20,
  Def. 3.1 and Thm 3.3] as a named `Prop` (PUBLISHED; never an axiom). Reading choices:
  - the implied constants are made explicit: one exponent `e = e(D) ≥ 0` (all the `O_{deg P_m}(1)`
    exponents), one bound `B_b(D)` for `b ≪_{deg P_m} 1`, and one constant `K = K(C, D) > 0` (all
    the `≪_{C, deg P_m}` constants), where `D = deg P_m`. Taking one `e` and one `K` for all the
    bounds is equivalent to the printed statement, because every bound only weakens when `e` or
    `K` grows (`δ ≤ 1`, `q ≥ 1`);
  - `N` is a positive real, `[N] = {1, …, ⌊N⌋}`, `[M] = {1, …, ⌊M⌋}` with the normalisation
    `1/(NM)` of `Λ^{N,M}`; `∑_{x ∈ ℤ}` of a finitely supported function is `finsum`;
  - the polynomials are indexed by `Fin m` (`P_1, …, P_m` are `P 0, …, P (m-1)`), so `f_1` is
    `f 0` and `deg P_1` is `(P 0).natDegree`.
* `Qpoly`, the integer polynomials `P_j(m) = ((Wm + r)^j - r^j)/W` of l.515 (R6's `Ppoly`), with
  `Qpoly_eval : (Qpoly W r j).eval m = Ppoly W r j m`, `Qpoly_natDegree`, and the
  **`(C, q)`-coefficient check** `Qpoly_hasCQ : HasCQCoeffs (2^d) W (Qpoly W r j)` for
  `1 ≤ j ≤ d`, `1 ≤ r ≤ W`: the leading coefficient is `W^{j-1} = 1 · W^{j-1}` and every other
  coefficient is `binom(j,i) W^{i-1} r^{j-i} ≤ 2^j W^{j-1}`.
* `peluseStep_of_input` — **node R10**: from `PeluseThm33`, R15's `PeluseStep K d k η w` holds for
  every `1 ≤ k ≤ d` and every `KappaData` `K` whose `C_Pel ≥ e(d)` and `B_Pel ≥ B_b(d)`, for every
  `η > 0` and every `w` with `W(X) ≤ log X` eventually.
-/

open Finset Filter Topology Real Polynomial
open H4P.SpecHL H4P.HL2a H4P.HL H4P.HL.C3

namespace H4P.HL.D

namespace Inputs

/-- [Pel20, Definition 3.1]: `P = a_d y^d + ⋯ + a_1 y` has *`(C,q)`-coefficients* if
`|a_i| ≤ C |a_d|` for `i = 1, …, d-1` and `a_d = a_d' q^{d-1}` with `0 < |a_d'| ≤ C`. -/
def HasCQCoeffs (C : ℝ) (q : ℕ) (P : ℤ[X]) : Prop :=
  P.coeff 0 = 0 ∧
  (∀ i : ℕ, 1 ≤ i → i < P.natDegree → |(P.coeff i : ℝ)| ≤ C * |(P.leadingCoeff : ℝ)|) ∧
  ∃ a' : ℤ, P.leadingCoeff = a' * (q : ℤ) ^ (P.natDegree - 1) ∧ 0 < |a'| ∧ (|a'| : ℝ) ≤ C

/-- Peluse's average [Pel20, §3]:
`Λ^{N,M}_{P_1,…,P_m}(f_0,…,f_m) = (NM)^{-1} ∑_{x∈ℤ} ∑_{y∈[M]} f_0(x) f_1(x+P_1(y)) ⋯ f_m(x+P_m(y))`. -/
noncomputable def pelLam {m : ℕ} (N M : ℝ) (P : Fin m → ℤ[X]) (f0 : ℤ → ℂ)
    (f : Fin m → ℤ → ℂ) : ℂ :=
  (1 / ((N : ℂ) * (M : ℂ))) *
    ∑ᶠ x : ℤ, ∑ y ∈ Icc 1 ⌊M⌋₊, f0 x * ∏ i, f i (x + (P i).eval (y : ℤ))

/-- `M := (N / q^{deg P_m - 1})^{1/deg P_m}` of [Pel20, Thm 3.3]. -/
noncomputable def pelM (N : ℝ) (q D : ℕ) : ℝ := (N / (q : ℝ) ^ (D - 1)) ^ (1 / (D : ℝ))

/-- **[Pel20, Theorem 3.3]** (PUBLISHED; transcription, see the module docstring for the reading
of the implied constants). Let `N > 0`, `q ∈ ℕ`, and `P_1, …, P_m ∈ ℤ[y]` with
`(C,q)`-coefficients and `deg P_1 < ⋯ < deg P_m`. Set `M := (N/q^{deg P_m - 1})^{1/deg P_m}`. If
`f_0, …, f_m : ℤ → ℂ` are `1`-bounded, supported on `[N]`, and `|Λ^{N,M}(f_0,…,f_m)| ≥ δ`, then
there are positive integers `q', b, N'` with `q' ≪_{C,deg P_m} δ^{-O(1)}`, `b ≪_{deg P_m} 1`,
`M^{deg P_1} ≥ N' ≫_{C,deg P_m} M^{deg P_1} (δ/q)^{O(1)}` and
`N⁻¹ ∑_{x∈ℤ} |E_{y∈[N']} f_1(x + q' q^b y)| ≫_{C,deg P_m} δ^{O(1)}`, provided
`N ≫_{C,deg P_m} (q/δ)^{O(1)}`. -/
def PeluseThm33 : Prop :=
  ∀ D : ℕ, ∃ e : ℝ, 0 ≤ e ∧ ∃ Bb : ℕ, ∀ C : ℝ, 0 < C → ∃ K : ℝ, 0 < K ∧
    ∀ N : ℝ, 0 < N → ∀ q : ℕ, 1 ≤ q → ∀ m : ℕ, ∀ hm : 0 < m, ∀ P : Fin m → ℤ[X],
      (∀ i, HasCQCoeffs C q (P i)) → StrictMono (fun i => (P i).natDegree) →
      (P ⟨m - 1, by omega⟩).natDegree = D →
      ∀ f0 : ℤ → ℂ, ∀ f : Fin m → ℤ → ℂ,
        (∀ n, ‖f0 n‖ ≤ 1) → (∀ i n, ‖f i n‖ ≤ 1) →
        (∀ n, n ∉ Icc (1 : ℤ) ⌊N⌋₊ → f0 n = 0) → (∀ i n, n ∉ Icc (1 : ℤ) ⌊N⌋₊ → f i n = 0) →
        ∀ δ : ℝ, 0 < δ → δ ≤ ‖pelLam N (pelM N q D) P f0 f‖ → K * ((q : ℝ) / δ) ^ e ≤ N →
          ∃ q' b N' : ℕ, 1 ≤ q' ∧ 1 ≤ b ∧ 1 ≤ N' ∧ (q' : ℝ) ≤ K * δ ^ (-e) ∧ b ≤ Bb ∧
            (N' : ℝ) ≤ pelM N q D ^ (P ⟨0, hm⟩).natDegree ∧
            K⁻¹ * pelM N q D ^ (P ⟨0, hm⟩).natDegree * (δ / q) ^ e ≤ N' ∧
            K⁻¹ * δ ^ e ≤ (1 / N) * ∑ᶠ x : ℤ,
              ‖(1 / (N' : ℂ)) * ∑ y ∈ Icc 1 N', f ⟨0, hm⟩ (x + ((q' * q ^ b : ℕ) : ℤ) * y)‖

end Inputs

open Inputs
open R15 (Ns Hp pelG)

/-! ## The polynomials `P_j(m) = ((Wm + r)^j - r^j)/W` as elements of `ℤ[y]` -/

/-- The coefficient `binom(j, i+1) W^i r^{j-(i+1)}` of `y^{i+1}` in `P_j`. -/
def Qcoef (W r j i : ℕ) : ℕ := j.choose (i + 1) * W ^ i * r ^ (j - (i + 1))

/-- `P_j(y) = ∑_{i<j} binom(j,i+1) W^i r^{j-i-1} y^{i+1}`, so that `W P_j(y) = (Wy+r)^j - r^j`. -/
noncomputable def Qpoly (W r j : ℕ) : ℤ[X] :=
  ∑ i ∈ range j, C ((Qcoef W r j i : ℕ) : ℤ) * X ^ (i + 1)

theorem Qpoly_coeff (W r j n : ℕ) :
    (Qpoly W r j).coeff n = if 1 ≤ n ∧ n ≤ j then ((Qcoef W r j (n - 1) : ℕ) : ℤ) else 0 := by
  unfold Qpoly
  rw [finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rcases n with _ | n
  · simp
  · rw [Finset.sum_eq_single n]
    · simp only [ite_true, Nat.add_sub_cancel]
      by_cases h : n < j
      · rw [if_pos ⟨by omega, by omega⟩]
      · rw [if_neg (by omega)]
        have : n ∉ range j := by simpa using h
        simp [Qcoef]
        rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
    · intro i _ hi
      rw [if_neg (by omega)]
    · intro hn
      simp only [ite_true]
      have : j ≤ n := by simpa using hn
      simp [Qcoef, Nat.choose_eq_zero_of_lt (show j < n + 1 by omega)]

theorem Qcoef_top (W r j : ℕ) (hj : 1 ≤ j) : Qcoef W r j (j - 1) = W ^ (j - 1) := by
  unfold Qcoef
  rw [show j - 1 + 1 = j by omega, Nat.choose_self, Nat.sub_self, pow_zero, one_mul, mul_one]

theorem Qpoly_natDegree (W r j : ℕ) (hW : 1 ≤ W) (hj : 1 ≤ j) : (Qpoly W r j).natDegree = j := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro N hN
    rw [Qpoly_coeff, if_neg]
    have : j < N := by exact_mod_cast hN
    omega
  · rw [Qpoly_coeff, if_pos ⟨hj, le_rfl⟩, Qcoef_top W r j hj]
    exact_mod_cast (pow_pos (by omega : 0 < W) _).ne'

theorem Qpoly_leadingCoeff (W r j : ℕ) (hW : 1 ≤ W) (hj : 1 ≤ j) :
    (Qpoly W r j).leadingCoeff = (W : ℤ) ^ (j - 1) := by
  rw [leadingCoeff, Qpoly_natDegree W r j hW hj, Qpoly_coeff, if_pos ⟨hj, le_rfl⟩,
    Qcoef_top W r j hj]
  push_cast; rfl

theorem Qpoly_eval_mul (W r j : ℕ) (m : ℤ) :
    (W : ℤ) * (Qpoly W r j).eval m = ((W : ℤ) * m + r) ^ j - (r : ℤ) ^ j := by
  unfold Qpoly
  rw [eval_finsetSum, mul_sum, add_pow, sum_range_succ']
  simp only [eval_mul, eval_C, eval_pow, eval_X, pow_zero, one_mul, Nat.choose_zero_right,
    Nat.cast_one, mul_one, Nat.sub_zero]
  rw [add_sub_cancel_right]
  refine sum_congr rfl fun i _ => ?_
  unfold Qcoef; push_cast; ring

/-- `P_j(m) = ((Wm+r)^j - r^j)/W` (R6's `Ppoly`) is the value of the integer polynomial `Qpoly`. -/
theorem Qpoly_eval (W r j : ℕ) (hW : 1 ≤ W) (m : ℕ) :
    (Qpoly W r j).eval (m : ℤ) = Ppoly W r j m := by
  unfold Ppoly
  rw [← Qpoly_eval_mul W r j m, Int.mul_ediv_cancel_left]
  exact_mod_cast (by omega : W ≠ 0)

theorem Qcoef_le (W r j d i : ℕ) (hr : r ≤ W) (hjd : j ≤ d) (hi : i < j) :
    Qcoef W r j i ≤ 2 ^ d * W ^ (j - 1) := by
  unfold Qcoef
  have h1 : j.choose (i + 1) ≤ 2 ^ d :=
    (Nat.choose_le_two_pow j (i + 1)).trans (Nat.pow_le_pow_right (by norm_num) hjd)
  have h2 : r ^ (j - (i + 1)) ≤ W ^ (j - (i + 1)) := Nat.pow_le_pow_left hr _
  have h3 : W ^ i * W ^ (j - (i + 1)) = W ^ (j - 1) := by rw [← pow_add]; congr 1; omega
  calc j.choose (i + 1) * W ^ i * r ^ (j - (i + 1))
      ≤ 2 ^ d * W ^ i * W ^ (j - (i + 1)) := by gcongr
    _ = 2 ^ d * W ^ (j - 1) := by rw [mul_assoc, h3]

/-- **The `(C,q)`-coefficient check of l.545**: for `1 ≤ j ≤ d` and `0 ≤ r ≤ W`, `W ≥ 1`, the
polynomial `P_j(y) = ((Wy+r)^j - r^j)/W` has `(2^d, W)`-coefficients. -/
theorem Qpoly_hasCQ (W r j d : ℕ) (hW : 1 ≤ W) (hr : r ≤ W) (hj : 1 ≤ j) (hjd : j ≤ d) :
    HasCQCoeffs (2 ^ d) W (Qpoly W r j) := by
  rw [HasCQCoeffs, Qpoly_natDegree W r j hW hj, Qpoly_leadingCoeff W r j hW hj]
  refine ⟨?_, ?_, 1, by ring, by norm_num, by norm_num; exact one_le_pow₀ (by norm_num)⟩
  · rw [Qpoly_coeff, if_neg (by omega)]
  · intro i hi1 hij
    rw [Qpoly_coeff, if_pos ⟨hi1, hij.le⟩]
    push_cast
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    exact_mod_cast Qcoef_le W r j d (i - 1) hr hjd (by omega)

/-! ## Matching Peluse's average with R15's `pelG` -/

theorem Icc_eq_Ico_succ (k d : ℕ) : Icc k d = Ico k (d + 1) := by
  ext j; simp only [mem_Icc, mem_Ico]; omega

/-- `M = (N_*/W^{d-1})^{1/d} = H_*' = 2H'`: Peluse's `M` at `N = N_*`, `q = W` is R15's `2H'`. -/
theorem pelM_eq (d w H : ℕ) (hd : 1 ≤ d) :
    pelM (Ns d w H : ℝ) (primorial w) d = ((2 * Hp w H : ℕ) : ℝ) := by
  have hW0 : (0 : ℝ) < primorial w := by exact_mod_cast HL2a.primorial_pos w
  unfold pelM Ns
  push_cast
  rw [mul_div_cancel_left₀ _ (pow_ne_zero _ hW0.ne'), one_div,
    Real.pow_rpow_inv_natCast (by positivity) (by omega)]

/-- Peluse's `Λ^{N_*,M}_{P_k,…,P_d}(G_0, G_k, …, G_d)` (complex, `Fin`-indexed, polynomials in
`ℤ[y]`) equals R15's real `pelG`. -/
theorem pelLam_eq (d k w H r : ℕ) (G : ℕ → ℤ → ℝ)
    (hG0 : ∀ n, n ∉ Icc (1 : ℤ) (Ns d w H) → G 0 n = 0) :
    pelLam (Ns d w H : ℝ) ((2 * Hp w H : ℕ) : ℝ)
        (fun i : Fin (d + 1 - k) => Qpoly (primorial w) r (k + i)) (fun n => (G 0 n : ℂ))
        (fun i n => (G (k + i) n : ℂ)) = (pelG d k w H r G : ℂ) := by
  have hW : 1 ≤ primorial w := HL2a.primorial_pos w
  have hprod : ∀ (x : ℤ) (y : ℕ), ∏ i : Fin (d + 1 - k),
      ((G (k + i) (x + (Qpoly (primorial w) r (k + i)).eval (y : ℤ)) : ℝ) : ℂ) =
      ∏ j ∈ Icc k d, ((G j (x + Ppoly (primorial w) r j y) : ℝ) : ℂ) := by
    intro x y
    rw [Icc_eq_Ico_succ, prod_Ico_eq_prod_range,
      ← Fin.prod_univ_eq_prod_range (fun i => ((G (k + i) (x + Ppoly (primorial w) r (k + i) y) :
        ℝ) : ℂ))]
    refine prod_congr rfl fun i _ => ?_
    rw [Qpoly_eval _ _ _ hW]
  unfold pelLam pelG
  rw [pelOp_eq_sum _ _ _ _ _ _ hG0]
  rw [finsum_eq_sum_of_support_subset (s := Icc (1 : ℤ) (Ns d w H)) _ ?_]
  · rw [Nat.floor_natCast]
    push_cast
    congr 1
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [hprod x y]
  · intro x hx
    rw [Function.mem_support] at hx
    by_contra hxs
    apply hx
    rw [Finset.mem_coe] at hxs
    simp [hG0 x hxs]

/-- The `x`-sum of Peluse's conclusion is over the window `[1 - qN', N]` of R15's `PeluseStep`. -/
theorem finsum_window (N Q N' : ℕ) (g : ℤ → ℝ) (hg : ∀ n, n ∉ Icc (1 : ℤ) N → g n = 0) :
    ∑ᶠ x : ℤ, ‖(1 / (N' : ℂ)) * ∑ y ∈ Icc 1 N', ((g (x + (Q : ℤ) * y) : ℝ) : ℂ)‖ =
      ∑ x ∈ Icc (1 - ((Q * N' : ℕ) : ℤ)) N, |(1 / (N' : ℝ)) * ∑ y ∈ Icc 1 N', g (x + (Q : ℤ) * y)| := by
  have hterm : ∀ x : ℤ, ‖(1 / (N' : ℂ)) * ∑ y ∈ Icc 1 N', ((g (x + (Q : ℤ) * y) : ℝ) : ℂ)‖ =
      |(1 / (N' : ℝ)) * ∑ y ∈ Icc 1 N', g (x + (Q : ℤ) * y)| := by
    intro x
    have : (1 / (N' : ℂ)) * ∑ y ∈ Icc 1 N', ((g (x + (Q : ℤ) * y) : ℝ) : ℂ) =
        (((1 / (N' : ℝ)) * ∑ y ∈ Icc 1 N', g (x + (Q : ℤ) * y) : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.norm_real, Real.norm_eq_abs]
  simp only [hterm]
  apply finsum_eq_sum_of_support_subset
  intro x hx
  rw [Function.mem_support] at hx
  by_contra hxs
  apply hx
  rw [Finset.mem_coe, mem_Icc, not_and_or, not_le, not_le] at hxs
  rw [sum_eq_zero, mul_zero, abs_zero]
  intro y hy
  apply hg
  have hy' := mem_Icc.1 hy
  have hQ : (0 : ℤ) ≤ Q := Int.natCast_nonneg Q
  have h1 : (0 : ℤ) ≤ (Q : ℤ) * y := by positivity
  have h2 : (Q : ℤ) * y ≤ ((Q * N' : ℕ) : ℤ) := by
    push_cast; exact mul_le_mul_of_nonneg_left (by exact_mod_cast hy'.2) hQ
  rw [mem_Icc, not_and_or, not_le, not_le]
  rcases hxs with h | h
  · left; linarith
  · right; linarith

/-- Eventually `K δ^{-e} (log X)^{e+1} ≤ X^η`. -/
theorem ev_log_bound (η : ℝ) (hη : 0 < η) (e A : ℝ) (hA : 0 < A) :
    ∀ᶠ X : ℝ in atTop, A * Real.log X ^ (e + 1) ≤ X ^ η := by
  have h := (isLittleO_log_rpow_rpow_atTop (e + 1) hη).bound (inv_pos.2 hA)
  filter_upwards [h, tendsto_log_atTop.eventually_ge_atTop 1, eventually_ge_atTop (1 : ℝ)]
    with X hX hlog hX1
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by linarith) _),
    abs_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hX
  rw [← le_div_iff₀' hA, div_eq_inv_mul]
  exact hX

/-! ## Node R10 -/

/-- **Node R10 (l.541–545).** From Peluse's Theorem 3.3 (`PeluseThm33`, PUBLISHED), R15's
`PeluseStep K d k η w` holds for every `1 ≤ k ≤ d`, every `η > 0`, every `w` with `W(X) ≤ log X`
eventually, and every `KappaData` `K` with `C_Pel ≥ e(d)`, `B_Pel ≥ B_b(d)` (the exponent and the
`b`-bound of [Pel20, Thm 3.3] at `deg P_m = d`). The polynomials `P_k, …, P_d` have
`(2^d, W)`-coefficients (`Qpoly_hasCQ`), Peluse's `M` is `H_*' = 2H'` (`pelM_eq`), and the proviso
`N_* ≫ (W/δ)^{O(1)}` holds for large `X` because `N_* ≥ H/W ≥ X^η/log X`. -/
theorem peluseStep_of_input (hP : PeluseThm33) (d : ℕ) :
    ∃ e : ℝ, 0 ≤ e ∧ ∃ Bb : ℕ, ∀ K : KappaData, e ≤ K.Cpel → (Bb : ℝ) ≤ K.Bpel →
      ∀ k : ℕ, 1 ≤ k → k ≤ d → ∀ η : ℝ, 0 < η → ∀ w : ℝ → ℕ,
        (∀ᶠ X : ℝ in atTop, (primorial (w X) : ℝ) ≤ Real.log X) →
          R15.PeluseStep K d k η w := by
  obtain ⟨e, he, Bb, hC⟩ := hP d
  refine ⟨e, he, Bb, fun K heK hBK k hk hkd η hη w hWlog => ?_⟩
  obtain ⟨Kc, hKc, hmain⟩ := hC (2 ^ d) (by positivity)
  intro δ hδ hδ1
  have hδe : 0 < δ ^ (-e) := Real.rpow_pos_of_pos hδ _
  refine ⟨⌊Kc * δ ^ (-e)⌋₊, Kc⁻¹, Kc⁻¹ * δ ^ e, inv_pos.2 hKc,
    mul_pos (inv_pos.2 hKc) (Real.rpow_pos_of_pos hδ _), ?_⟩
  filter_upwards [hWlog, R15.ev_logs η hη 0, ev_log_bound η hη e (Kc * δ ^ (-e)) (by positivity)]
    with X hWX hlogs hb2
  obtain ⟨hlog, h2, h3⟩ := hlogs
  intro H b r hval G hGb hGδ
  obtain ⟨hX0, hXp1, hWXp, hHp3, hWe2, hNsX, hNs1⟩ :=
    R15.inst_facts d (by omega) X η 0 le_rfl (w X) H hlog h2 h3 hWX hval.1 hval.2.1
  set W := primorial (w X) with hWdef
  have hW1 : 1 ≤ W := HL2a.primorial_pos _
  have hWR : (1 : ℝ) ≤ W := by exact_mod_cast hW1
  have hrr : r ∈ Icc 1 W := by
    have hp := hval.2.2
    unfold C3.R5BU.admPairsBU at hp
    exact (mem_product.1 (mem_filter.1 hp).1).1
  set m := d + 1 - k with hmdef
  have hm : 0 < m := by omega
  set P : Fin m → ℤ[X] := fun i => Qpoly W r (k + i) with hPdef
  have hPdeg : ∀ i : Fin m, (P i).natDegree = k + i := fun i =>
    Qpoly_natDegree W r (k + i) hW1 (by omega)
  have hPcq : ∀ i, HasCQCoeffs (2 ^ d) W (P i) := fun i =>
    Qpoly_hasCQ W r (k + i) d hW1 (mem_Icc.1 hrr).2 (by omega) (by have := i.2; omega)
  have hmono : StrictMono (fun i => (P i).natDegree) := by
    intro i j hij
    simp only [hPdeg]
    have : (i : ℕ) < j := hij
    omega
  have htop : (P ⟨m - 1, by omega⟩).natDegree = d := by rw [hPdeg]; simp; omega
  have hbot : (P ⟨0, hm⟩).natDegree = k := by rw [hPdeg]; simp
  -- the functions
  set f0 : ℤ → ℂ := fun n => (G 0 n : ℂ)
  set f : Fin m → ℤ → ℂ := fun i n => (G (k + i) n : ℂ)
  have hNfl : ⌊(Ns d (w X) H : ℝ)⌋₊ = Ns d (w X) H := Nat.floor_natCast _
  have hb0 : ∀ n, ‖f0 n‖ ≤ 1 := fun n => by
    simp only [f0, Complex.norm_real, Real.norm_eq_abs]; exact hGb.1 0 n
  have hb : ∀ i n, ‖f i n‖ ≤ 1 := fun i n => by
    simp only [f, Complex.norm_real, Real.norm_eq_abs]; exact hGb.1 _ n
  have hs0 : ∀ n, n ∉ Icc (1 : ℤ) ⌊(Ns d (w X) H : ℝ)⌋₊ → f0 n = 0 := fun n hn => by
    rw [hNfl] at hn; simp [f0, hGb.2 0 n hn]
  have hs : ∀ i n, n ∉ Icc (1 : ℤ) ⌊(Ns d (w X) H : ℝ)⌋₊ → f i n = 0 := fun i n hn => by
    rw [hNfl] at hn; simp [f, hGb.2 _ n hn]
  have hMeq := pelM_eq d (w X) H (by omega)
  have hLam : pelLam (Ns d (w X) H : ℝ) (pelM (Ns d (w X) H : ℝ) W d) P f0 f =
      (R15.pelG d k (w X) H r G : ℂ) := by
    rw [hMeq]; exact pelLam_eq d k (w X) H r G (hGb.2 0)
  have hδ' : δ ≤ ‖pelLam (Ns d (w X) H : ℝ) (pelM (Ns d (w X) H : ℝ) W d) P f0 f‖ := by
    rw [hLam, Complex.norm_real, Real.norm_eq_abs]; exact hGδ
  -- the proviso `K (W/δ)^e ≤ N_*`
  have hW0 : (0 : ℝ) < W := by linarith
  have hL0 : 0 < Real.log X := by linarith
  have hHW : (H : ℝ) / W ≤ ((2 * Hp (w X) H : ℕ) : ℝ) := by
    have h1 := Nat.lt_floor_add_one ((H : ℝ) / W)
    have h3' : (3 : ℝ) ≤ Hp (w X) H := by exact_mod_cast hHp3
    unfold R15.Hp at h3'
    push_cast; unfold R15.Hp; linarith
  have h2Ns : ((2 * Hp (w X) H : ℕ) : ℝ) ≤ Ns d (w X) H := by
    have h2H : 1 ≤ 2 * Hp (w X) H := by omega
    have : 2 * Hp (w X) H ≤ Ns d (w X) H := by
      unfold R15.Ns
      calc 2 * Hp (w X) H = 1 * (2 * Hp (w X) H) ^ 1 := by ring
        _ ≤ primorial (w X) ^ (d - 1) * (2 * Hp (w X) H) ^ d :=
          Nat.mul_le_mul (Nat.one_le_pow _ _ (HL2a.primorial_pos _))
            (Nat.pow_le_pow_right h2H (by omega))
    exact_mod_cast this
  have hprov : Kc * ((W : ℝ) / δ) ^ e ≤ (Ns d (w X) H : ℝ) := by
    have hWe : (W : ℝ) ^ e ≤ Real.log X ^ e := Real.rpow_le_rpow hW0.le hWX he
    have hsplit : Kc * ((W : ℝ) / δ) ^ e = Kc * δ ^ (-e) * (W : ℝ) ^ e := by
      rw [Real.div_rpow hW0.le hδ.le, Real.rpow_neg hδ.le]; ring
    have hlogpow : Real.log X ^ (e + 1) = Real.log X ^ e * Real.log X :=
      Real.rpow_add_one hL0.ne' e
    calc Kc * ((W : ℝ) / δ) ^ e = Kc * δ ^ (-e) * (W : ℝ) ^ e := hsplit
      _ ≤ Kc * δ ^ (-e) * Real.log X ^ e := mul_le_mul_of_nonneg_left hWe (by positivity)
      _ = Kc * δ ^ (-e) * Real.log X ^ (e + 1) / Real.log X := by
          rw [hlogpow]; field_simp
      _ ≤ X ^ η / Real.log X := div_le_div_of_nonneg_right hb2 hL0.le
      _ ≤ (H : ℝ) / W := by
          apply div_le_div₀ (by positivity) hval.1 hW0 hWX
      _ ≤ _ := hHW.trans h2Ns
  obtain ⟨q', b', N', hq'1, hb'1, hN'1, hq'K, hb'B, -, hN'lo, hconc⟩ :=
    hmain (Ns d (w X) H : ℝ) (by exact_mod_cast hNs1) W hW1 m hm P hPcq hmono htop f0 f hb0 hb
      hs0 hs δ hδ hδ' hprov
  refine ⟨q', mem_Icc.2 ⟨hq'1, Nat.le_floor hq'K⟩, b', mem_Icc.2 ⟨hb'1, ?_⟩, N', hN'1, ?_, ?_⟩
  · exact Nat.le_floor ((Nat.cast_le.2 hb'B).trans hBK)
  · rw [hMeq, hbot] at hN'lo
    have hδW : 0 < δ / W := div_pos hδ hW0
    have hδW1 : δ / W ≤ 1 := (div_le_one hW0).2 (hδ1.trans hWR)
    have hpow : (δ / W) ^ K.Cpel ≤ (δ / W) ^ e :=
      Real.rpow_le_rpow_of_exponent_ge hδW hδW1 heK
    push_cast at hN'lo
    calc Kc⁻¹ * (2 * (Hp (w X) H : ℝ)) ^ k * (δ / W) ^ K.Cpel
        ≤ Kc⁻¹ * (2 * (Hp (w X) H : ℝ)) ^ k * (δ / W) ^ e :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ ≤ N' := hN'lo
  · have hfw := finsum_window (Ns d (w X) H) (q' * W ^ b') N' (G k) (hGb.2 k)
    have e1 : (fun x : ℤ => ‖(1 / (N' : ℂ)) * ∑ y ∈ Icc 1 N',
        f ⟨0, hm⟩ (x + ((q' * W ^ b' : ℕ) : ℤ) * y)‖) =
        fun x : ℤ => ‖(1 / (N' : ℂ)) * ∑ y ∈ Icc 1 N',
          ((G k (x + ((q' * W ^ b' : ℕ) : ℤ) * y) : ℝ) : ℂ)‖ := by
      funext x; simp [f]
    rw [e1, hfw] at hconc
    have ecast : ((q' * W ^ b' * N' : ℕ) : ℤ) = (((q' * W ^ b') * N' : ℕ) : ℤ) := rfl
    rw [ecast]
    exact hconc

end H4P.HL.D

