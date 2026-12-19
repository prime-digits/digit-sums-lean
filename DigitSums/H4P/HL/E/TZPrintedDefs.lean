import DigitSums.H4P.HL.E.R9f_TZ

/-!
# Tao–Ziegler 2018, Theorem 2.6 exactly as printed (`TZ18_Thm2_6_printed`)

Source: T. Tao, T. Ziegler, *Polynomial patterns in the primes*, Forum Math. Pi 6 (2018), e1;
arXiv:1603.07817 v1, §2, Theorem 2.6 ("Dual function approximation", `\label{dfa}`,
tex l.528–560). The printed statement (quoted from the tex, l.528–558):

> **Theorem 2.6 (Dual function approximation).** Let `d,r,D ≥ 1` be natural numbers; let `d_0`
> be an integer with `1 ≤ d_0 ≤ d`. Suppose that `D_* ≥ 1` is a natural number that is
> sufficiently large depending on `d,r,D`. Let `ε > 0`, and let `K > 0` be a quantity that is
> sufficiently large depending on `d,r,D,D_*,ε`. Let `A` be sufficiently large depending on
> `d,r,D,D_*,ε,K`. For each `j=1,…,D`, let `P_j ∈ ℤ[h_1,…,h_r]` be a polynomial of degree
> between `d_0-1` and `d-1` inclusive with coefficients that are integers of magnitude at most
> `A`. Let `M` be sufficiently large depending on `d,r,D,D_*,ε,K,A`, and let `M_0, N` be such
> that `A^{-1} M ≤ M_0 ≤ AM` and `N ≥ A^{-1} M^d`. Let `f : ℤ/Nℤ → ℝ` be a function bounded in
> magnitude by `1`, and define the "averaged dual function"
> `F := E_{h ∈ [M_0]^r} 𝒟^D_{P_1(h)[-M,M],…,P_D(h)[-M,M]}(f)`.   (2.4)
> Then one can find a function `F̃ : ℤ/Nℤ → [-2,2]` with `‖F - F̃‖_{L²(ℤ/Nℤ)} ≤ ε`   (2.5)
> such that `F̃` is a linear combination `F̃ = ∑_{i=1}^k c_i F_i`   (2.6)
> with `k ≤ K`, and for each `i=1,…,k`, `c_i` is a scalar with `|c_i| ≤ 1`, and
> `F_i : ℤ/Nℤ → ℂ` is a function of the form
> `F_i = ∏_{j=1}^{k_i} 𝒟^{D_*}_{q_{i,j}[A^{-2D_*} M^{d_0}]}(f_{i,j})`
> with `k_i ≤ K`, and for each `j=1,…,k`, `q_{i,j}` is a natural number with `q_{i,j} ≤ A^{D_*}`,
> and `f_{i,j} : ℤ/Nℤ → [-1,1]` is a function bounded in magnitude by `1`. As before, the
> progressions are viewed as multisets in `ℤ/Nℤ`.

Transcription choices (all literal):
* "degree between `d_0-1` and `d-1` inclusive": `P_j ≠ 0` (the zero polynomial has degree
  `-∞`; Mathlib's `totalDegree 0 = 0` would otherwise admit it when `d_0 = 1`, the defect of
  `R9_Requested.TZ18_Thm2_6` proved in `R9f.zero_poly_admitted_and_collapses_dual`) together
  with `d_0 - 1 ≤ totalDegree ≤ d - 1`.
* the dependency lists are kept: `M_thr` depends on `d,r,D,D_*,ε,K,A` only, so it is chosen
  *before* the polynomials (as printed; equivalent to choosing it after them, since there are
  finitely many admissible `P`).
* `[M_0] = {1,…,⌊M_0⌋}`, `[-M,M] = ℤ ∩ [-M,M]`, `q[L] = {q, 2q, …, ⌊L⌋q}`, multiset differences
  (`R9f.nI`, `R9f.dI`, `R9f.diffAvg`); `𝒟` is the single-function dual `R9f.dual`
  (`𝒟^d_{Q_1..Q_d}(f)(x) = E_{h_i ∈ Q_i - Q_i} ∏_{ω ≠ 0} f(x + ω·h)`, tex l.288–292).
* `L²(ℤ/Nℤ)` is the normalised norm `R9f.L2`; `F_i` is real-valued (all inputs are real).
-/

open Finset MvPolynomial

namespace H4P.HL.E.TZPrinted

open H4P.HL.E.R9f (avg dI nI dual L2)

/-- **[TZ18, Theorem 2.6] as printed** (single function `f`; see the module docstring for the
quoted statement). -/
def TZ18_Thm2_6_printed : Prop :=
  ∀ d r D : ℕ, 1 ≤ d → 1 ≤ r → 1 ≤ D → ∀ d₀ : ℕ, 1 ≤ d₀ → d₀ ≤ d →
  ∃ Dthr : ℕ, ∀ Dstar : ℕ, Dthr ≤ Dstar → 1 ≤ Dstar →
  ∀ ε : ℝ, 0 < ε →
  ∃ Kthr : ℝ, ∀ K : ℝ, Kthr ≤ K → 0 < K →
  ∃ Athr : ℝ, ∀ A : ℝ, Athr ≤ A →
  ∃ Mthr : ℝ,
  ∀ P : Fin D → MvPolynomial (Fin r) ℤ,
    (∀ j, P j ≠ 0 ∧ d₀ - 1 ≤ (P j).totalDegree ∧ (P j).totalDegree ≤ d - 1) →
    (∀ j s, |((P j).coeff s : ℝ)| ≤ A) →
  ∀ M : ℝ, Mthr ≤ M → ∀ M₀ : ℝ, A⁻¹ * M ≤ M₀ → M₀ ≤ A * M →
  ∀ (N : ℕ) [NeZero N], A⁻¹ * M ^ d ≤ (N : ℝ) →
  ∀ f : ZMod N → ℝ, (∀ x, |f x| ≤ 1) →
    ∃ (k : ℕ) (c : Fin k → ℝ) (kk : Fin k → ℕ) (q : (i : Fin k) → Fin (kk i) → ℕ)
      (g : (i : Fin k) → Fin (kk i) → ZMod N → ℝ),
      (k : ℝ) ≤ K ∧ (∀ i, |c i| ≤ 1) ∧ (∀ i, (kk i : ℝ) ≤ K) ∧
      (∀ i j, 1 ≤ q i j ∧ (q i j : ℝ) ≤ A ^ Dstar) ∧ (∀ i j x, |g i j x| ≤ 1) ∧
      (let Ft : ZMod N → ℝ := fun x => ∑ i, c i * ∏ j, dual (m := Dstar)
          (fun _ => (q i j : ℤ)) (fun _ => nI (A ^ (-(2 * (Dstar : ℝ))) * M ^ d₀)) (g i j) x
      let F : ZMod N → ℝ := fun x =>
        avg (Fintype.piFinset fun _ : Fin r => nI M₀) fun h =>
          dual (m := D) (fun j => MvPolynomial.eval h (P j)) (fun _ => dI (-M) M) f x
      (∀ x, |Ft x| ≤ 2) ∧ L2 (fun x => F x - Ft x) ≤ ε)

/-! ## Non-vacuity: the hypotheses of the printed input can all be met -/

theorem nI_nonempty {L : ℝ} (hL : 1 ≤ L) : (nI L).Nonempty :=
  ⟨1, by unfold nI; rw [mem_Icc]; exact ⟨le_rfl, Int.le_floor.2 (by exact_mod_cast hL)⟩⟩

theorem dI_nonempty {M : ℝ} (hM : 0 ≤ M) : (dI (-M) M).Nonempty :=
  ⟨0, by
    unfold dI; rw [mem_Icc]
    exact ⟨Int.ceil_le.2 (by simpa using hM), Int.le_floor.2 (by simpa using hM)⟩⟩

/-- **Non-vacuity of `TZ18_Thm2_6_printed`.** For all admissible `d, r, D, d_0` and all
thresholds, there are parameters meeting every hypothesis of the printed input (with nonzero
polynomials `P_j = h_1^{d_0 - 1}` of degree exactly `d_0 - 1`), for which moreover the averaging
sets `[M_0]^r`, `[-M,M]` and `[A^{-2D_*} M^{d_0}]` are nonempty, and every `1`-bounded `f`
(e.g. `f = 0`) is admissible. -/
theorem printed_hyps_satisfiable (d r D : ℕ) (hd : 1 ≤ d) (hr : 1 ≤ r) (_hD : 1 ≤ D)
    (d₀ : ℕ) (hd₀ : 1 ≤ d₀) (hd₀d : d₀ ≤ d) (Dthr : ℕ) (Kthr Athr Mthr : ℝ) :
    ∃ (Dstar : ℕ) (K A : ℝ) (P : Fin D → MvPolynomial (Fin r) ℤ) (M M₀ : ℝ) (N : ℕ),
      Dthr ≤ Dstar ∧ 1 ≤ Dstar ∧ Kthr ≤ K ∧ 0 < K ∧ Athr ≤ A ∧
      (∀ j, P j ≠ 0 ∧ d₀ - 1 ≤ (P j).totalDegree ∧ (P j).totalDegree ≤ d - 1) ∧
      (∀ j s, |((P j).coeff s : ℝ)| ≤ A) ∧
      Mthr ≤ M ∧ A⁻¹ * M ≤ M₀ ∧ M₀ ≤ A * M ∧ 1 ≤ N ∧ A⁻¹ * M ^ d ≤ (N : ℝ) ∧
      (Fintype.piFinset fun _ : Fin r => nI M₀).Nonempty ∧ (dI (-M) M).Nonempty ∧
      (nI (A ^ (-(2 * (Dstar : ℝ))) * M ^ d₀)).Nonempty ∧
      ∀ x : ZMod N, |(0 : ZMod N → ℝ) x| ≤ 1 := by
  set Dstar := max Dthr 1
  set A : ℝ := max Athr 1
  have hA1 : 1 ≤ A := le_max_right _ _
  have hA0 : 0 < A := by linarith
  set M : ℝ := max (max Mthr (A ^ (2 * Dstar))) 1
  have hM1 : 1 ≤ M := le_max_right _ _
  have hMA : A ^ (2 * Dstar) ≤ M := (le_max_right _ _).trans (le_max_left _ _)
  set N : ℕ := ⌈A⁻¹ * M ^ d⌉₊ + 1
  let i0 : Fin r := ⟨0, hr⟩
  refine ⟨Dstar, max Kthr 1, A, fun _ => X i0 ^ (d₀ - 1), M, M, N, le_max_left _ _,
    le_max_right _ _, le_max_left _ _, by positivity, le_max_left _ _, fun j => ⟨?_, ?_, ?_⟩,
    fun j s => ?_, (le_max_left _ _).trans (le_max_left _ _), ?_, ?_, by omega, ?_, ?_,
    dI_nonempty (by linarith), ?_, fun _ => by simp⟩
  · exact pow_ne_zero _ (X_ne_zero _)
  · rw [totalDegree_X_pow]
  · rw [totalDegree_X_pow]; omega
  · rw [coeff_X_pow]; split_ifs <;> simp <;> linarith
  · calc A⁻¹ * M ≤ 1 * M := mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hA1) (by linarith)
      _ = M := one_mul M
  · nlinarith
  · have := Nat.le_ceil (A⁻¹ * M ^ d)
    push_cast [N]; linarith
  · rw [Fintype.piFinset_nonempty]; exact fun _ => nI_nonempty (by linarith)
  · apply nI_nonempty
    rw [Real.rpow_neg hA0.le]
    have e : A ^ (2 * (Dstar : ℝ)) = A ^ (2 * Dstar) := by
      rw [← Real.rpow_natCast]; push_cast; rfl
    rw [e, inv_mul_eq_div, one_le_div (by positivity)]
    calc A ^ (2 * Dstar) ≤ M := hMA
      _ = M ^ 1 := (pow_one M).symm
      _ ≤ M ^ d₀ := pow_le_pow_right₀ hM1 hd₀

end H4P.HL.E.TZPrinted
