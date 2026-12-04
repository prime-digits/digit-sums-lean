import Mathlib
import DigitSums.D8RowResidual3
import DigitSums.D8RowMidband4

/-!
# D8-RES3: the Wiener half of the Taylor split (Step 1 of the proof of Theorem `thm:wgZ`)

Paper: D8 (`central_without_the_note.tex`, md5 `9f926721…`), proof of Theorem `pvcc-thm:residual`,
second paragraph: "By Lemma `pv-lem:wg115-E`, `‖Y‖_{A(ℤ/2^Lℤ)} ≤ 2Σ_{j<L}(j+3) ≤ 2L²`, so
`‖P_{D₀}(βY)‖_{A(ℤ/2^Lℤ)} ≤ (D₀+1)(4πL²)^{D₀} ≤ exp(O((ln L)²))`."

* `W_reflect`: the discrete Wiener norm on `ℤ/N` is not increased by `u ↦ (m - u) mod N`.
* `W_s_le`: `‖s‖_{A(ℤ/2^L)} ≤ Σ_{j<L}(j+2)` (each digit is a dyadic block
  indicator, `D8Analytic5.W_block`).
* `W_Y_le`: `‖Y‖_A ≤ 2Σ_{j<L}(j+2)` for `Y(u) = s(u) - s((n - u) mod 2^L)` (`D8RowMidband2.Yfun`).
  The paper's Lemma `pv-lem:wg115-E` gives `2Σ(j+3)`; ours is slightly smaller.
* `W_pow_le`, `W_P_le`: `‖Σ_{j≤D} (2πiβY)^j/j!‖_A ≤ Σ_{j≤D} (2π|β|‖Y‖_A)^j/j!`.
* `taylorWiener : TaylorWiener K A` for every `K`, `A` — PROVED. Hence `taylorSplit_all`
  (`TaylorSplit K A`, both halves), `taylorSplitStep1_all` (the mid-band writer's
  `TaylorSplitStep1 K`) and `taylorSplitAny_all` (`D8RowMidband4.TaylorSplitAny K`).
-/

set_option autoImplicit false

namespace DigitSums.D8RowResidual4

open Finset Real DigitSums DigitSums.D8Analytic5 DigitSums.ClassicalIneq
open Filter Topology

/-! ## Reflection invariance of the Wiener norm -/

/-- `u ↦ (m - u) mod N` on `[0, N)`, for `m < N`. -/
def refl (N m u : ℕ) : ℕ := if u ≤ m then m - u else m + N - u

/-- `h ↦ -h mod N`. -/
def negN (N h : ℕ) : ℕ := if h = 0 then 0 else N - h

theorem refl_lt {N m u : ℕ} (hm : m < N) (hu : u < N) : refl N m u < N := by
  unfold refl; split_ifs <;> omega

theorem refl_refl {N m u : ℕ} (hm : m < N) (hu : u < N) : refl N m (refl N m u) = u := by
  unfold refl; split_ifs <;> omega

theorem negN_lt {N h : ℕ} (hh : h < N) : negN N h < N := by
  unfold negN; split_ifs <;> omega

theorem negN_negN {N h : ℕ} (hh : h < N) : negN N (negN N h) = h := by
  unfold negN; split_ifs <;> omega

/-- `e(-h·refl(y)/N) = e(-hm/N) e(hy/N)`. -/
theorem eC_refl (N m h y : ℕ) (hN : 1 ≤ N) (hy : y < N) :
    eC (-((h : ℝ) * (refl N m y : ℕ) / N)) = eC (-((h : ℝ) * m / N)) * eC ((h : ℝ) * y / N) := by
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  rw [← eC_add]
  unfold refl
  split_ifs with h1
  · congr 1; rw [Nat.cast_sub h1]; field_simp; ring
  · have e : -((h : ℝ) * ((m + N - y : ℕ) : ℝ) / N) =
        (-((h : ℝ) * m / N) + (h : ℝ) * y / N) + ((-(h : ℤ) : ℤ) : ℝ) := by
      rw [Nat.cast_sub (by omega)]; push_cast; field_simp; ring
    rw [e, eC_add, eC_intCast, mul_one]

/-- `e(hy/N) = e(-negN(h)·y/N)`. -/
theorem eC_negN (N h y : ℕ) (hN : 1 ≤ N) (hh : h < N) :
    eC ((h : ℝ) * y / N) = eC (-((negN N h : ℕ) * (y : ℝ) / N)) := by
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  unfold negN
  split_ifs with h0
  · subst h0; simp
  · have e : -(((N - h : ℕ) : ℝ) * (y : ℝ) / N) = (h : ℝ) * y / N + ((-(y : ℤ) : ℤ) : ℝ) := by
      rw [Nat.cast_sub hh.le]; push_cast; field_simp; ring
    rw [e, eC_add, eC_intCast, mul_one]

theorem coef_refl (N m : ℕ) (hN : 1 ≤ N) (hm : m < N) (f : ℕ → ℂ) (h : ℕ) (hh : h < N) :
    coef N (fun x => f (refl N m x)) h = eC (-((h : ℝ) * m / N)) * coef N f (negN N h) := by
  unfold coef
  have hre : ∑ x ∈ range N, f (refl N m x) * eC (-((h : ℝ) * x / N)) =
      ∑ y ∈ range N, f y * eC (-((h : ℝ) * (refl N m y : ℕ) / N)) := by
    refine sum_nbij' (refl N m) (refl N m) (fun x hx => ?_) (fun x hx => ?_) (fun x hx => ?_)
      (fun x hx => ?_) (fun x hx => ?_)
    · exact mem_range.2 (refl_lt hm (mem_range.1 hx))
    · exact mem_range.2 (refl_lt hm (mem_range.1 hx))
    · exact refl_refl hm (mem_range.1 hx)
    · exact refl_refl hm (mem_range.1 hx)
    · rw [refl_refl hm (mem_range.1 hx)]
  rw [hre]
  have hs : ∀ y ∈ range N, f y * eC (-((h : ℝ) * (refl N m y : ℕ) / N)) =
      eC (-((h : ℝ) * m / N)) * (f y * eC (-((negN N h : ℕ) * (y : ℝ) / N))) := by
    intro y hy
    rw [eC_refl N m h y hN (mem_range.1 hy), eC_negN N h y hN hh]; ring
  rw [sum_congr rfl hs, ← mul_sum]; ring

/-- **The Wiener norm is invariant under `u ↦ (m - u) mod N`** (`m < N`). -/
theorem W_refl (N m : ℕ) (hN : 1 ≤ N) (hm : m < N) (f : ℕ → ℂ) :
    D8Analytic5.W N (fun x => f (refl N m x)) = D8Analytic5.W N f := by
  unfold D8Analytic5.W
  rw [sum_congr rfl (fun h hh => by rw [coef_refl N m hN hm f h (mem_range.1 hh), norm_mul,
    norm_eC, one_mul])]
  refine sum_nbij' (negN N) (negN N) (fun x hx => ?_) (fun x hx => ?_) (fun x hx => ?_)
    (fun x hx => ?_) (fun x hx => rfl)
  · exact mem_range.2 (negN_lt (mem_range.1 hx))
  · exact mem_range.2 (negN_lt (mem_range.1 hx))
  · exact negN_negN (mem_range.1 hx)
  · exact negN_negN (mem_range.1 hx)

/-! ## The Wiener norm of `Y` -/

theorem W_bit_le (L j : ℕ) (hj : j < L) :
    D8Analytic5.W (2 ^ L) (fun x => ((bit x j : ℕ) : ℂ)) ≤ (j : ℝ) + 2 := by
  have h := W_block L j 1 1 (by norm_num) (by omega)
  rw [W_congr (2 ^ L) (g := fun x => if (x / 2 ^ j) % 2 ^ 1 = 1 then 1 else 0) (fun x _ => ?_)]
  · push_cast at h; linarith
  · unfold bit
    rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ j) with h0 | h0 <;> simp [h0]

/-- `‖s‖_{A(ℤ/2^L)} ≤ Σ_{j<L} (j + 2)`. -/
theorem W_s_le (L : ℕ) :
    D8Analytic5.W (2 ^ L) (fun x => ((s x : ℕ) : ℂ)) ≤ ∑ j ∈ range L, ((j : ℝ) + 2) := by
  rw [W_congr (2 ^ L) (g := fun x => ∑ j ∈ range L, ((bit x j : ℕ) : ℂ)) (fun x hx => by
    rw [s_eq_sum_bit hx]; push_cast; rfl)]
  refine (W_sum _ _ _).trans (sum_le_sum (fun j hj => W_bit_le L j (mem_range.1 hj)))

theorem W_neg (N : ℕ) (f : ℕ → ℂ) : D8Analytic5.W N (fun x => -f x) = D8Analytic5.W N f := by
  have := W_smul N (-1) f
  simp only [neg_one_mul, norm_neg, norm_one, one_mul] at this
  exact this

/-- `Y` as a function on `ℤ/2^L`. -/
noncomputable def Yc (n L : ℕ) (u : ℕ) : ℂ := ((D8RowMidband2.Yfun n L u : ℝ) : ℂ)

/-- **Lemma `pv-lem:wg115-E` (form used here):** `‖Y‖_{A(ℤ/2^L)} ≤ 2Σ_{j<L}(j+2)` for `n < 2^L`. -/
theorem W_Y_le {n L : ℕ} (hn : n < 2 ^ L) :
    D8Analytic5.W (2 ^ L) (Yc n L) ≤ 2 * ∑ j ∈ range L, ((j : ℝ) + 2) := by
  have hN : 1 ≤ 2 ^ L := Nat.one_le_two_pow
  have hc : ∀ x < 2 ^ L, Yc n L x =
      ((s x : ℕ) : ℂ) + -(((s (refl (2 ^ L) n x) : ℕ) : ℂ)) := by
    intro x hx
    unfold Yc D8RowMidband2.Yfun refl
    have : (n + 2 ^ L - x) % 2 ^ L = if x ≤ n then n - x else n + 2 ^ L - x := by
      split_ifs with h1
      · rw [show n + 2 ^ L - x = (n - x) + 2 ^ L by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      · exact Nat.mod_eq_of_lt (by omega)
    rw [this]; push_cast; ring
  rw [W_congr _ hc]
  refine (W_add _ _ _).trans ?_
  rw [W_neg, W_refl (2 ^ L) n hN hn (fun y => ((s y : ℕ) : ℂ))]
  have := W_s_le L
  linarith

/-! ## The Wiener norm of the Taylor polynomial -/

theorem W_pow_le (L : ℕ) (f : ℕ → ℂ) :
    ∀ j : ℕ, D8Analytic5.W (2 ^ L) (fun x => f x ^ j) ≤ D8Analytic5.W (2 ^ L) f ^ j := by
  intro j
  induction j with
  | zero => simpa using W_one L
  | succ j ih =>
    have hN : 1 ≤ 2 ^ L := Nat.one_le_two_pow
    calc D8Analytic5.W (2 ^ L) (fun x => f x ^ (j + 1)) = D8Analytic5.W (2 ^ L) (fun x => f x ^ j * f x) := by
          simp only [pow_succ]
      _ ≤ D8Analytic5.W (2 ^ L) (fun x => f x ^ j) * D8Analytic5.W (2 ^ L) f := W_mul_le _ hN _ _
      _ ≤ D8Analytic5.W (2 ^ L) f ^ j * D8Analytic5.W (2 ^ L) f :=
          mul_le_mul_of_nonneg_right ih (W_nonneg _ _)
      _ = _ := by rw [pow_succ]

/-- `‖Σ_{j<D} (2πiβY)^j/j!‖_A ≤ Σ_{j<D} (2π|β|‖Y‖_A)^j/j!`. -/
theorem W_P_le (n L D : ℕ) (β : ℝ) :
    D8Analytic5.W (2 ^ L) (fun u => ∑ k ∈ range D,
      (2 * Real.pi * Complex.I * (β * D8RowMidband2.Yfun n L u)) ^ k / (k.factorial : ℂ)) ≤
      ∑ k ∈ range D, (2 * Real.pi * |β| * D8Analytic5.W (2 ^ L) (Yc n L)) ^ k / k.factorial := by
  have he : ∀ u, ∑ k ∈ range D,
      (2 * Real.pi * Complex.I * (β * D8RowMidband2.Yfun n L u)) ^ k / (k.factorial : ℂ) =
      ∑ k ∈ range D, ((2 * Real.pi * Complex.I * β) ^ k / (k.factorial : ℂ)) * Yc n L u ^ k := by
    intro u
    refine sum_congr rfl (fun k _ => ?_)
    unfold Yc; push_cast; rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow]; ring
  simp_rw [he]
  refine (W_sum _ _ _).trans (sum_le_sum (fun k _ => ?_))
  rw [W_smul]
  have hn : ‖(2 * Real.pi * Complex.I * β) ^ k / (k.factorial : ℂ)‖ =
      (2 * Real.pi * |β|) ^ k / k.factorial := by
    rw [norm_div, norm_pow, Complex.norm_natCast]
    congr 2
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    norm_num
  rw [hn]
  have hk := W_pow_le L (Yc n L) k
  have h0 : 0 ≤ (2 * Real.pi * |β|) ^ k := by positivity
  have hf : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  calc (2 * Real.pi * |β|) ^ k / k.factorial * D8Analytic5.W (2 ^ L) (fun x => Yc n L x ^ k)
      ≤ (2 * Real.pi * |β|) ^ k / k.factorial * D8Analytic5.W (2 ^ L) (Yc n L) ^ k :=
        mul_le_mul_of_nonneg_left hk (by positivity)
    _ = _ := by rw [mul_pow]; ring

/-- `Σ_{j<D+1} a^j/j! ≤ (D+1)(1+a)^D` for `a ≥ 0`. -/
theorem exp_partial_le (a : ℝ) (ha : 0 ≤ a) (D : ℕ) :
    ∑ k ∈ range (D + 1), a ^ k / k.factorial ≤ (D + 1) * (1 + a) ^ D := by
  calc ∑ k ∈ range (D + 1), a ^ k / k.factorial ≤ ∑ _k ∈ range (D + 1), (1 + a) ^ D := by
        refine sum_le_sum (fun k hk => ?_)
        have hk : k ≤ D := by have := mem_range.1 hk; omega
        have h1 : a ^ k / k.factorial ≤ a ^ k :=
          div_le_self (pow_nonneg ha k) (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero k))
        have h2 : a ^ k ≤ (1 + a) ^ k := pow_le_pow_left₀ ha (by linarith) k
        have h3 : (1 + a) ^ k ≤ (1 + a) ^ D := pow_le_pow_right₀ (by linarith) hk
        linarith
    _ = (D + 1) * (1 + a) ^ D := by simp

/-! ## `TaylorWiener K A` -/

/-- **The Wiener half of the Taylor split, PROVED** (`D8RowResidual3.TaylorWiener K A`, every
`K`, `A`). Paper: proof of Theorem `pvcc-thm:residual`, second paragraph,
"`‖P_{D₀}(βY)‖_{A(ℤ/2^Lℤ)} ≤ (D₀+1)(4πL²)^{D₀} ≤ exp(O((ln L)²))`". Constant
`C' = C(5 + ln(1 + 4π|K|))` with `C = max(16π²eK², (2A+10)/ln 2)`, for `L ≥ 3`. -/
theorem taylorWiener (K A : ℝ) : D8RowResidual3.TaylorWiener K A := by
  set C := max (16 * Real.pi ^ 2 * Real.exp 1 * K ^ 2) ((2 * A + 10) / Real.log 2) with hCdef
  refine ⟨C * (5 + Real.log (1 + 4 * Real.pi * |K|)), 3, fun L hL n hn β hβ => ?_⟩
  intro C₁ D₀ P
  have hC₁ : C₁ = C := rfl
  have hLr : (3 : ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := by linarith
  have hlog1 : 1 ≤ Real.log L := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hCpos : 0 ≤ C := le_trans (by positivity) (le_max_left _ _)
  -- `|β| ≤ |K|`
  have hsq1 : Real.sqrt (Real.log L / L) ≤ 1 := by
    rw [Real.sqrt_le_one]
    rw [div_le_one hL0]
    linarith [Real.log_le_sub_one_of_pos hL0]
  have hβK : |β| ≤ |K| := by
    have h0 : 0 ≤ Real.sqrt (Real.log L / L) := Real.sqrt_nonneg _
    have h1 : K * Real.sqrt (Real.log L / L) ≤ |K| * Real.sqrt (Real.log L / L) :=
      mul_le_mul_of_nonneg_right (le_abs_self K) h0
    have h2 : |K| * Real.sqrt (Real.log L / L) ≤ |K| :=
      mul_le_of_le_one_right (abs_nonneg _) hsq1
    linarith
  -- `‖Y‖_A ≤ (L+1)²`
  have hWY := W_Y_le hn.2
  have hsum : 2 * ∑ j ∈ range L, ((j : ℝ) + 2) ≤ 2 * ((L : ℝ) + 1) ^ 2 := by
    have : ∑ j ∈ range L, ((j : ℝ) + 2) ≤ ∑ _j ∈ range L, ((L : ℝ) + 1) :=
      sum_le_sum (fun j hj => by
        have : (j : ℝ) + 1 ≤ L := by exact_mod_cast mem_range.1 hj
        linarith)
    simp at this; nlinarith
  set a := 2 * Real.pi * |β| * D8Analytic5.W (2 ^ L) (Yc n L) with ha
  have ha0 : 0 ≤ a := by have := W_nonneg (2 ^ L) (Yc n L); positivity
  have ha1 : 1 + a ≤ (1 + 4 * Real.pi * |K|) * ((L : ℝ) + 1) ^ 2 := by
    have h1 : a ≤ 2 * Real.pi * |K| * (2 * ((L : ℝ) + 1) ^ 2) := by
      rw [ha]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hβK (by positivity)) (hWY.trans hsum)
        (W_nonneg _ _) (by positivity)
    have : (1 : ℝ) ≤ ((L : ℝ) + 1) ^ 2 := by nlinarith
    nlinarith [abs_nonneg K, Real.pi_pos]
  have hP := (W_P_le n L (D₀ + 1) β).trans (exp_partial_le a ha0 D₀)
  refine hP.trans ?_
  -- `D₀ ≤ C ln L`
  have hD : (D₀ : ℝ) ≤ C * Real.log L := by
    show ((⌈C * Real.log L⌉₊ - 1 : ℕ) : ℝ) ≤ C * Real.log L
    rcases Nat.eq_zero_or_pos ⌈C * Real.log L⌉₊ with h0 | h0
    · rw [h0]; simp; positivity
    · rw [Nat.cast_sub h0]
      have := Nat.ceil_lt_add_one (show 0 ≤ C * Real.log L by positivity)
      push_cast; linarith
  have hD0 : (0 : ℝ) ≤ D₀ := Nat.cast_nonneg _
  -- logs
  have hpos1 : 0 < 1 + a := by linarith
  rw [show ((D₀ : ℝ) + 1) * (1 + a) ^ D₀ =
      Real.exp (Real.log ((D₀ : ℝ) + 1) + D₀ * Real.log (1 + a)) by
    rw [Real.exp_add, Real.exp_log (by positivity), D8RowResidual2.pow_eq_exp hpos1]]
  rw [Real.exp_le_exp]
  have hl1 : Real.log ((D₀ : ℝ) + 1) ≤ D₀ := by
    have := Real.add_one_le_exp (D₀ : ℝ)
    rw [← Real.log_le_log_iff (by positivity) (Real.exp_pos _), Real.log_exp] at this
    exact this
  have hlK : 0 ≤ Real.log (1 + 4 * Real.pi * |K|) :=
    Real.log_nonneg (by nlinarith [abs_nonneg K, Real.pi_pos])
  have hl2 : Real.log (1 + a) ≤ Real.log (1 + 4 * Real.pi * |K|) + 4 * Real.log L := by
    refine (Real.log_le_log hpos1 ha1).trans (le_of_eq_of_le
      (Real.log_mul (by positivity) (by positivity)) ?_)
    rw [Real.log_pow]
    have : Real.log ((L : ℝ) + 1) ≤ 2 * Real.log L := by
      have e : 2 * Real.log L = Real.log ((L : ℝ) ^ 2) := by rw [Real.log_pow]; push_cast; ring
      rw [e]
      exact Real.log_le_log (by positivity) (by nlinarith)
    push_cast; linarith
  have hl0 : 0 ≤ Real.log (1 + a) := Real.log_nonneg (by linarith)
  calc Real.log ((D₀ : ℝ) + 1) + D₀ * Real.log (1 + a)
      ≤ D₀ * (1 + Real.log (1 + 4 * Real.pi * |K|) + 4 * Real.log L) := by nlinarith
    _ ≤ C * Real.log L * (1 + Real.log (1 + 4 * Real.pi * |K|) + 4 * Real.log L) :=
        mul_le_mul_of_nonneg_right hD (by positivity)
    _ ≤ C * (5 + Real.log (1 + 4 * Real.pi * |K|)) * Real.log L ^ 2 := by
        have h1 : C * Real.log L * 1 ≤ C * Real.log L * Real.log L :=
          mul_le_mul_of_nonneg_left hlog1 (by positivity)
        have h2 : C * Real.log L * Real.log (1 + 4 * Real.pi * |K|) ≤
            C * Real.log L * Real.log L * Real.log (1 + 4 * Real.pi * |K|) :=
          mul_le_mul_of_nonneg_right (by nlinarith) hlK
        nlinarith

/-- **The Taylor split, both halves, PROVED** (Step 1 of the proof of Theorem `thm:wgZ`, every
`K`, `A`). -/
theorem taylorSplit_all (K A : ℝ) : D8RowResidual2.TaylorSplit K A :=
  D8RowResidual3.taylorSplit_of_wiener (taylorWiener K A)

/-- The mid-band writer's `TaylorSplitStep1 K` (`A = 11`), PROVED. -/
theorem taylorSplitStep1_all (K : ℝ) : D8RowMidband2.TaylorSplitStep1 K :=
  D8RowResidual3.taylorSplitStep1_of_wiener (taylorWiener K 11)

/-- `D8RowMidband4.TaylorSplitAny K`, PROVED (Row 4's Taylor step). -/
theorem taylorSplitAny_all (K : ℝ) : D8RowMidband4.TaylorSplitAny K :=
  D8RowMidband4.taylorSplitAny_of_step1 K (taylorSplitStep1_all K)

/-- **Theorem `pvcc-thm:residual`** (form of Theorem 6.31) from `VinogradovDavenport` and
Proposition `pvcc-prop:hbot` on its printed range `κ ∈ (0, 1/4]` only. -/
theorem residual_of_hbot (hV : PublishedInputs.VinogradovDavenport)
    (hH : ∀ κ : ℝ, 0 < κ → κ ≤ 1 / 4 → D8RowResidual.PropHbot κ) :
    ∀ κ : ℝ, 0 < κ → ∀ C₄ : ℝ, 0 < C₄ → ∀ C_IV : ℝ, 0 ≤ C_IV →
      D8Coverage.Residual κ (C_IV + 1) C₄ :=
  D8RowResidual3.residual_of_vinogradov'' hV (taylorWiener _ _) hH

/-- **Theorem `pvmb-thm:midband`** (Row 4) from display `pvmb-eq:Flo_goal` alone (the Taylor
step is now proved). -/
theorem midBand_of_flo (C₀ C₄ : ℝ) (hF : D8RowMidband2.FloGoal C₄) : D8Coverage.MidBand C₀ C₄ :=
  D8RowMidband4.midBand_of_taylor_flo C₀ C₄ (taylorSplitAny_all _) hF

end DigitSums.D8RowResidual4

#print axioms DigitSums.D8RowResidual4.W_refl
#print axioms DigitSums.D8RowResidual4.W_Y_le
#print axioms DigitSums.D8RowResidual4.W_P_le
#print axioms DigitSums.D8RowResidual4.taylorWiener
#print axioms DigitSums.D8RowResidual4.taylorSplit_all
#print axioms DigitSums.D8RowResidual4.taylorSplitStep1_all
#print axioms DigitSums.D8RowResidual4.taylorSplitAny_all
#print axioms DigitSums.D8RowResidual4.residual_of_hbot
#print axioms DigitSums.D8RowResidual4.midBand_of_flo
