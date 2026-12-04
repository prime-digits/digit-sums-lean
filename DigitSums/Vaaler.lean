import Mathlib
import DigitSums.ErdosTuran
import DigitSums.D1Wiring

/-!
# Vaaler's theorem on the sawtooth (Vaaler 1985, Theorem 18) and the indicator form

Blueprint: `notes/round4-2026-11-25/lean-ledger/BLUEPRINT-USTAR.md`, §3 (`VaalerStrong`) and
packages W7–W11; used in MU26 (P1:L1 = MR15 Lemma 1, (16)–(17)) and in D1 (P4, Lemma 5.1).
Source: J. D. Vaaler, *Some extremal functions in Fourier analysis*, Bull. AMS 12 (1985),
183–216, Theorems 18–19.

Main results (all proved, no hypotheses):
* `vaaler_sawtooth`: for `H ≥ 1` and all real `x`, `|ψ(x) - ψ*_H(x)| ≤ K_H(x)/(2H+2)`, with
  `ψ(x) = {x} - 1/2`, `K_H` the Fejér kernel and Vaaler's polynomial
  `ψ*_H(x) = Σ_{1 ≤ |h| ≤ H} -(2πih)⁻¹ Ψ(|h|/(H+1)) e(hx)`, `Ψ(u) = πu(1-u)cot(πu) + u`
  (`cS_eq`); `|c_h| ≤ 1/(2π|h|)` (`psiStar_coeff_bound`, from `0 ≤ Ψ ≤ 1`, `Psi_mem`).
* `vaaler_indicator`: `|1_{{x}<α} - (α + ψ*(x-α) - ψ*(x))| ≤ (K_H(x-α) + K_H(x))/(2H+2)`.
* `vaalerStrong : VaalerStrong` — the coefficient form (MR15 (16)–(17)): `a_0 = α`,
  `|a_h| ≤ min(α, 1/(π|h|))`, `b_0 = 1/(H+1)`, `|b_h| ≤ (1/(H+1))(1 - |h|/(H+1))`.
* `P4_holds`: D1's Vaaler input `D1Wiring.P4` (after its 29 Nov correction: the bound on `b_h` for
  `|h| ≤ H` only; as first written for every `h ∈ ℤ` it was unsatisfiable) is a theorem.

Method (no Fourier analysis, no infinite series). Write `N = H + 1` and, on `[0,1]`,
`m(x) = K_H(x)/(2N) + ψ*_H(x) - x + 1/2`. Finite root-of-unity sums and the classical identity
`Σ_{h=1}^{N-1} cot(πh/N) sin(2πhj/N) = N - 2j` give `m(j/N) = m'(j/N) = 0` (`1 ≤ j ≤ H`),
`m(0) = 1`, `m(1) = 0`. `Q = m'` and `Q'` are trigonometric polynomials of degree `H` with nonzero
top coefficient, so each has at most `2H` zeros per period (`tp_zeros_card`, via a complex
polynomial of degree `2H`). Rolle's theorem already produces `2H` zeros of `Q` (the nodes and one
point between consecutive nodes) and `2H` zeros of `Q'`; hence these are all, `Q'` does not vanish
at the nodes, and a descent argument (`core_nonneg`) shows `m ≥ 0` on `[0,1]`. This is the upper
half of Vaaler's inequality; the lower half follows from `x ↦ 1 - x`.
-/

namespace DigitSums.Vaaler

open Finset Real

open DigitSums.ErdosTuran (e e_add e_int e_nat_mul norm_e)

/-! ## Real trigonometric polynomials -/

/-- `tp d α β x = Σ_{h=0}^{d} (α_h cos 2πhx + β_h sin 2πhx)`. -/
noncomputable def tp (d : ℕ) (α β : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ h ∈ range (d + 1), (α h * cos (2 * π * h * x) + β h * sin (2 * π * h * x))

/-- Coefficients of the derivative. -/
noncomputable def dα (β : ℕ → ℝ) (h : ℕ) : ℝ := 2 * π * h * β h
noncomputable def dβ (α : ℕ → ℝ) (h : ℕ) : ℝ := -(2 * π * h * α h)

lemma tp_hasDerivAt (d : ℕ) (α β : ℕ → ℝ) (x : ℝ) :
    HasDerivAt (tp d α β) (tp d (dα β) (dβ α) x) x := by
  unfold tp
  have : (fun y => ∑ h ∈ range (d + 1), (α h * cos (2 * π * h * y) + β h * sin (2 * π * h * y)))
      = fun y => ∑ h ∈ range (d + 1), (fun h y => α h * cos (2 * π * h * y) +
          β h * sin (2 * π * h * y)) h y := rfl
  rw [this]
  apply HasDerivAt.fun_sum
  intro h _
  have h1 : HasDerivAt (fun y : ℝ => 2 * π * h * y) (2 * π * h) x := by
    simpa using (hasDerivAt_id x).const_mul (2 * π * (h : ℝ))
  have := (h1.cos.const_mul (α h)).add (h1.sin.const_mul (β h))
  convert this using 1
  simp only [dα, dβ]; ring

lemma tp_continuous (d : ℕ) (α β : ℕ → ℝ) : Continuous (tp d α β) :=
  continuous_iff_continuousAt.2 fun x => (tp_hasDerivAt d α β x).continuousAt

lemma tp_add_one (d : ℕ) (α β : ℕ → ℝ) (x : ℝ) : tp d α β (x + 1) = tp d α β x := by
  unfold tp
  refine sum_congr rfl fun h _ => ?_
  have : 2 * π * h * (x + 1) = 2 * π * h * x + h * (2 * π) := by ring
  rw [this, cos_add_nat_mul_two_pi, sin_add_nat_mul_two_pi]

/-! ## `e` in terms of `cos`, `sin` -/

lemma e_eq (y : ℝ) : e y = (cos (2 * π * y) : ℂ) + (sin (2 * π * y) : ℂ) * Complex.I := by
  unfold e
  rw [mul_comm, Complex.exp_mul_I]
  push_cast; ring

lemma e_eq_one_iff_int {θ : ℝ} (h : e θ = 1) : ∃ n : ℤ, θ = n := by
  unfold e at h
  rw [Complex.exp_eq_one_iff] at h
  obtain ⟨n, hn⟩ := h
  refine ⟨n, ?_⟩
  have := congrArg Complex.im hn
  simp at this
  have hp : (0 : ℝ) < π := pi_pos
  nlinarith [this]

lemma e_injOn (a : ℝ) : Set.InjOn e (Set.Ico a (a + 1)) := by
  intro x hx y hy hxy
  have h1 : e (x - y) = 1 := by
    have : e x = e (x - y) * e y := by rw [← e_add]; ring_nf
    rw [this] at hxy
    have hy0 : e y ≠ 0 := by
      intro h0; have := norm_e y; rw [h0, norm_zero] at this; norm_num at this
    field_simp at hxy
    exact hxy
  obtain ⟨n, hn⟩ := e_eq_one_iff_int h1
  have hlt : |x - y| < 1 := by
    rw [abs_lt]; constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
  rw [hn] at hlt
  have : n = 0 := by
    have : |(n : ℝ)| < 1 := hlt
    rw [← Int.cast_abs] at this
    have : |n| < 1 := by exact_mod_cast this
    exact Int.abs_lt_one_iff.mp this
  rw [this] at hn; simp at hn; linarith

/-! ## Zero bound -/

open Polynomial in
/-- The polynomial `p` with `p(e(x)) = e(dx) · tp d α β x`. -/
noncomputable def tpPoly (d : ℕ) (α β : ℕ → ℝ) : ℂ[X] :=
  ∑ h ∈ range (d + 1), (C (((α h : ℂ) - (β h : ℂ) * Complex.I) / 2) * X ^ (d + h) +
    C (((α h : ℂ) + (β h : ℂ) * Complex.I) / 2) * X ^ (d - h))

open Polynomial in
lemma tpPoly_eval (d : ℕ) (α β : ℕ → ℝ) (x : ℝ) :
    (tpPoly d α β).eval (e x) = e (d * x) * (tp d α β x : ℂ) := by
  unfold tpPoly tp
  rw [eval_finsetSum]; push_cast
  rw [mul_sum]
  refine sum_congr rfl fun h hh => ?_
  have hhd : h ≤ d := Nat.lt_succ_iff.mp (mem_range.mp hh)
  simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X]
  rw [← e_nat_mul, ← e_nat_mul]
  have e1 : e (((d + h : ℕ) : ℝ) * x) = e (d * x) * e (h * x) := by
    rw [← e_add]; congr 1; push_cast; ring
  have e2 : e (((d - h : ℕ) : ℝ) * x) = e (d * x) * e (-(h * x)) := by
    rw [← e_add]; congr 1; push_cast [Nat.cast_sub hhd]; ring
  rw [e1, e2, e_eq (h * x), e_eq (-(h * x))]
  have c1 : 2 * π * -((h : ℝ) * x) = -(2 * π * h * x) := by ring
  have c2 : 2 * π * ((h : ℝ) * x) = 2 * π * h * x := by ring
  rw [c1, c2, cos_neg, sin_neg]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

open Polynomial in
lemma tpPoly_coeff (d : ℕ) (hd : 1 ≤ d) (α β : ℕ → ℝ) :
    (tpPoly d α β).coeff (2 * d) = ((α d : ℂ) - (β d : ℂ) * Complex.I) / 2 := by
  unfold tpPoly
  rw [finsetSum_coeff]
  rw [sum_eq_single d]
  · simp only [coeff_add, coeff_C_mul, coeff_X_pow]
    have : d ≠ 0 := by omega
    simp [this, show 2 * d = d + d by ring]
  · intro b hb hbd
    simp only [coeff_add, coeff_C_mul, coeff_X_pow]
    have h1 : ¬ (2 * d = d + b) := by omega
    have hb' : b ≤ d := Nat.lt_succ_iff.mp (mem_range.mp hb)
    have h2 : ¬ (2 * d = d - b) := by omega
    simp [h1, h2]
  · intro h; exact absurd (mem_range.mpr (Nat.lt_succ_self d)) h

open Polynomial in
lemma tpPoly_ne_zero (d : ℕ) (hd : 1 ≤ d) (α β : ℕ → ℝ) (hl : α d ≠ 0 ∨ β d ≠ 0) :
    tpPoly d α β ≠ 0 := by
  intro h0
  have := tpPoly_coeff d hd α β
  rw [h0, coeff_zero] at this
  have h2 : ((α d : ℂ) - (β d : ℂ) * Complex.I) = 0 := by
    have := this.symm; field_simp at this; linear_combination this
  have hre := congrArg Complex.re h2
  have him := congrArg Complex.im h2
  simp at hre him
  rcases hl with h | h
  · exact h hre
  · exact h him

open Polynomial in
lemma tpPoly_natDegree (d : ℕ) (α β : ℕ → ℝ) : (tpPoly d α β).natDegree ≤ 2 * d := by
  unfold tpPoly
  apply natDegree_sum_le_of_forall_le
  intro h hh
  have hhd : h ≤ d := Nat.lt_succ_iff.mp (mem_range.mp hh)
  refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
  · exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)
  · exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)

open Polynomial in
/-- **Zero bound.** A real trigonometric polynomial of degree `d ≥ 1` with `(α_d, β_d) ≠ 0`
has at most `2d` zeros in any half-open interval of length `1`. -/
theorem tp_zeros_card (d : ℕ) (hd : 1 ≤ d) (α β : ℕ → ℝ) (hl : α d ≠ 0 ∨ β d ≠ 0) (a : ℝ)
    (Z : Finset ℝ) (hZ : ∀ x ∈ Z, x ∈ Set.Ico a (a + 1) ∧ tp d α β x = 0) :
    Z.card ≤ 2 * d := by
  have hp := tpPoly_ne_zero d hd α β hl
  calc Z.card ≤ (tpPoly d α β).roots.toFinset.card := by
        apply Finset.card_le_card_of_injOn e
        · intro x hx
          rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hp, IsRoot.def, tpPoly_eval,
            (hZ x hx).2]
          simp
        · intro x hx y hy hxy
          exact e_injOn a (hZ x hx).1 (hZ y hy).1 hxy
    _ ≤ (tpPoly d α β).roots.card := Multiset.toFinset_card_le _
    _ ≤ (tpPoly d α β).natDegree := card_roots' _
    _ ≤ 2 * d := tpPoly_natDegree d α β

/-! ## Calculus helpers -/

lemma sign_const {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ} (h : ∀ x ∈ Set.Ioo a b, f x ≠ 0) :
    (∀ x ∈ Set.Ioo a b, 0 < f x) ∨ (∀ x ∈ Set.Ioo a b, f x < 0) := by
  by_contra hc
  push_neg at hc
  obtain ⟨⟨x1, hx1, h1⟩, ⟨x2, hx2, h2⟩⟩ := hc
  have h1' : f x1 < 0 := lt_of_le_of_ne h1 (h x1 hx1)
  have h2' : 0 < f x2 := lt_of_le_of_ne h2 (h x2 hx2).symm
  have hiv := intermediate_value_uIcc (a := x1) (b := x2) hf.continuousOn
  have h0 : (0:ℝ) ∈ Set.uIcc (f x1) (f x2) := Set.mem_uIcc.2 (Or.inl ⟨h1'.le, h2'.le⟩)
  obtain ⟨c, hc, hfc⟩ := hiv h0
  have hcab : c ∈ Set.Ioo a b := by
    rcases Set.mem_uIcc.1 hc with ⟨l, u⟩ | ⟨l, u⟩
    · exact ⟨by linarith [hx1.1], by linarith [hx2.2]⟩
    · exact ⟨by linarith [hx2.1], by linarith [hx1.2]⟩
  exact h c hcab hfc

lemma lt_of_deriv_pos {m Q : ℝ → ℝ} (hm : ∀ x, HasDerivAt m (Q x) x) {a b : ℝ} (hab : a < b)
    (hpos : ∀ x ∈ Set.Ioo a b, 0 < Q x) : m a < m b := by
  have hs : StrictMonoOn m (Set.Icc a b) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc a b)
    · exact fun x _ => (hm x).continuousAt.continuousWithinAt
    · intro x hx; rw [interior_Icc] at hx; rw [(hm x).deriv]; exact hpos x hx
  exact hs ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab

lemma antitoneOn_of_deriv_neg' {m Q : ℝ → ℝ} (hm : ∀ x, HasDerivAt m (Q x) x) {a b : ℝ}
    (hneg : ∀ x ∈ Set.Ioo a b, Q x < 0) : AntitoneOn m (Set.Icc a b) := by
  apply StrictAntiOn.antitoneOn
  apply strictAntiOn_of_deriv_neg (convex_Icc a b)
  · exact fun x _ => (hm x).continuousAt.continuousWithinAt
  · intro x hx; rw [interior_Icc] at hx; rw [(hm x).deriv]; exact hneg x hx

/-! ## The Rolle–zero-count argument (abstract form) -/

/-- **Core positivity.** Let `m' = Q`, `Q' = R`, `Q` of period `1`, and let `Q` and `R` have at
most `2H` zeros in every half-open interval of length `1`. If `m(0) > 0`, `m(1) = 0` and
`m(j/N) = Q(j/N) = 0` for `1 ≤ j ≤ H` (`N = H+1`), then `m ≥ 0` on `[0,1]`. -/
theorem core_nonneg (H : ℕ) (hH : 1 ≤ H) (m Q R : ℝ → ℝ)
    (hm : ∀ x, HasDerivAt m (Q x) x) (hQ : ∀ x, HasDerivAt Q (R x) x)
    (hQper : ∀ x, Q (x + 1) = Q x)
    (hQz : ∀ (a : ℝ) (Z : Finset ℝ), (∀ x ∈ Z, x ∈ Set.Ico a (a + 1) ∧ Q x = 0) →
      Z.card ≤ 2 * H)
    (hRz : ∀ (a : ℝ) (Z : Finset ℝ), (∀ x ∈ Z, x ∈ Set.Ico a (a + 1) ∧ R x = 0) →
      Z.card ≤ 2 * H)
    (hm0 : 0 < m 0) (hm1 : m 1 = 0)
    (hnode : ∀ j : ℕ, 1 ≤ j → j ≤ H → m (j / ((H : ℝ) + 1)) = 0 ∧ Q (j / ((H : ℝ) + 1)) = 0) :
    ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 ≤ m y := by
  set N : ℝ := (H : ℝ) + 1 with hN
  have hNpos : 0 < N := by positivity
  have hN1 : 1 < N := by have : (1:ℝ) ≤ H := by exact_mod_cast hH
                         linarith
  have hinvN : 1 / N < 1 := by rw [div_lt_one hNpos]; exact hN1
  have hmc : Continuous m := continuous_iff_continuousAt.2 fun x => (hm x).continuousAt
  have hQc : Continuous Q := continuous_iff_continuousAt.2 fun x => (hQ x).continuousAt
  have nd_lt : ∀ i j : ℕ, i < j → (i : ℝ) / N < j / N := fun i j h =>
    div_lt_div_of_pos_right (by exact_mod_cast h) hNpos
  have nd_le : ∀ i j : ℕ, i ≤ j → (i : ℝ) / N ≤ j / N := fun i j h =>
    div_le_div_of_nonneg_right (by exact_mod_cast h) hNpos.le
  have hHN : ((H + 1 : ℕ) : ℝ) / N = 1 := by rw [hN]; push_cast; field_simp
  have hmnode : ∀ j : ℕ, 1 ≤ j → j ≤ H + 1 → m (j / N) = 0 := by
    intro j h1 h2
    rcases Nat.lt_or_ge j (H + 1) with h | h
    · exact (hnode j h1 (by omega)).1
    · have : j = H + 1 := by omega
      subst this; rw [hHN]; exact hm1
  -- Rolle points of `m`
  have hr : ∀ j : ℕ, ∃ r : ℝ, r ∈ Set.Ioo ((j : ℝ) / N) ((j + 1 : ℕ) / N) ∧
      (1 ≤ j → j ≤ H → Q r = 0) := by
    intro j
    by_cases hj : 1 ≤ j ∧ j ≤ H
    · obtain ⟨c, hc, hQc0⟩ := exists_hasDerivAt_eq_zero (nd_lt j (j + 1) (by omega))
        hmc.continuousOn
        (by rw [hmnode j hj.1 (by omega), hmnode (j + 1) (by omega) (by omega)])
        (fun x _ => hm x)
      exact ⟨c, hc, fun _ _ => hQc0⟩
    · refine ⟨((j : ℝ) + 1 / 2) / N, ⟨?_, ?_⟩, fun h1 h2 => absurd ⟨h1, h2⟩ hj⟩
      · exact div_lt_div_of_pos_right (by linarith) hNpos
      · push_cast; exact div_lt_div_of_pos_right (by linarith) hNpos
  choose r hrI hrQ using hr
  -- the zeros `z` of `Q`: nodes and Rolle points, interlaced
  let z : ℕ → ℝ := fun i => if i % 2 = 0 then ((i / 2 + 1 : ℕ) : ℝ) / N else r (i / 2 + 1)
  have zev : ∀ k, z (2 * k) = ((k + 1 : ℕ) : ℝ) / N := by
    intro k; simp only [z]; rw [if_pos (by omega), show 2 * k / 2 = k by omega]
  have zod : ∀ k, z (2 * k + 1) = r (k + 1) := by
    intro k; simp only [z]; rw [if_neg (by omega), show (2 * k + 1) / 2 = k by omega]
  have zmono : StrictMono z := by
    apply strictMono_nat_of_lt_succ
    intro n
    obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
    · rw [zev, zod]; exact (hrI (k + 1)).1
    · rw [zod, show 2 * k + 1 + 1 = 2 * (k + 1) by ring, zev]; exact (hrI (k + 1)).2
  have z0 : z 0 = 1 / N := by have := zev 0; simpa using this
  have z2H : z (2 * H) = 1 := by rw [zev]; exact hHN
  have zQ : ∀ i, i < 2 * H → Q (z i) = 0 := by
    intro i hi
    obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' i
    · rw [zev]; exact (hnode (k + 1) (by omega) (by omega)).2
    · rw [zod]; exact hrQ (k + 1) (by omega) (by omega)
  have zwin : ∀ i, i < 2 * H → z i ∈ Set.Ico (1 / N) (1 / N + 1) := by
    intro i hi
    refine ⟨z0 ▸ zmono.monotone (Nat.zero_le i), ?_⟩
    have := zmono (show i < 2 * H from hi); rw [z2H] at this
    have : 0 < 1 / N := by positivity
    linarith
  -- (A) the zeros of `Q` in `[1/N, 1/N + 1)` are exactly the `z i`
  have claimA : ∀ y, y ∈ Set.Ico (1 / N) (1 / N + 1) → Q y = 0 → ∃ i < 2 * H, z i = y := by
    intro y hy hQy
    by_contra hne
    push_neg at hne
    have hnot : y ∉ (range (2 * H)).image z := by
      intro hmem
      obtain ⟨i, hi, hzi⟩ := mem_image.1 hmem
      exact hne i (mem_range.1 hi) hzi
    have hcard : (insert y ((range (2 * H)).image z)).card = 2 * H + 1 := by
      rw [card_insert_of_notMem hnot, card_image_of_injective _ zmono.injective, card_range]
    have := hQz (1 / N) (insert y ((range (2 * H)).image z)) (by
      intro x hx
      rcases mem_insert.1 hx with rfl | hx
      · exact ⟨hy, hQy⟩
      · obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
        exact ⟨zwin i (mem_range.1 hi), zQ i (mem_range.1 hi)⟩)
    omega
  have zlt1 : ∀ i, i < 2 * H → z i < 1 := fun i hi => z2H ▸ zmono hi
  -- (A1) no zero of `Q` in `(0, 1/N)`
  have A1 : ∀ y ∈ Set.Ioo 0 (1 / N), Q y ≠ 0 := by
    intro y hy hQy
    have hw : y + 1 ∈ Set.Ico (1 / N) (1 / N + 1) := ⟨by linarith [hy.1], by linarith [hy.2]⟩
    obtain ⟨i, hi, hzi⟩ := claimA (y + 1) hw (by rw [hQper]; exact hQy)
    have := zlt1 i hi; linarith [hy.1]
  -- (A2) in `(j/N, (j+1)/N)` the only zero of `Q` is `r j`
  have A2 : ∀ j : ℕ, 1 ≤ j → j ≤ H → ∀ y ∈ Set.Ioo ((j : ℝ) / N) ((j + 1 : ℕ) / N),
      Q y = 0 → y = r j := by
    intro j h1 h2 y hy hQy
    have hjN : (1 : ℝ) / N ≤ j / N := by
      have := nd_le 1 j h1; simpa using this
    have hj1 : ((j + 1 : ℕ) : ℝ) / N ≤ 1 := by rw [← hHN]; exact nd_le _ _ (by omega)
    have hNi : 0 < 1 / N := by positivity
    obtain ⟨i, hi, hzi⟩ := claimA y ⟨by linarith [hy.1], by linarith [hy.2]⟩ hQy
    have e1 : z (2 * (j - 1)) = (j : ℝ) / N := by
      rw [zev, show j - 1 + 1 = j by omega]
    have e2 : z (2 * j) = ((j + 1 : ℕ) : ℝ) / N := zev j
    have l1 : 2 * (j - 1) < i := zmono.lt_iff_lt.1 (by rw [e1, hzi]; exact hy.1)
    have l2 : i < 2 * j := zmono.lt_iff_lt.1 (by rw [e2, hzi]; exact hy.2)
    have : i = 2 * (j - 1) + 1 := by omega
    rw [← hzi, this, zod, show j - 1 + 1 = j by omega]
  -- gap endpoints `g` and the zeros `w` of `R`
  let g : ℕ → ℝ := fun i => if i < 2 * H then z i else 1 / N + 1 + ((i : ℝ) - 2 * H)
  have gmono : StrictMono g := by
    apply strictMono_nat_of_lt_succ
    intro n
    simp only [g]
    by_cases h1 : n + 1 < 2 * H
    · rw [if_pos h1, if_pos (by omega)]; exact zmono (Nat.lt_succ_self n)
    · rw [if_neg h1]
      by_cases h2 : n < 2 * H
      · rw [if_pos h2]
        have : n + 1 = 2 * H := by omega
        have := zlt1 n h2
        have : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) - 2 * H := by
          rw [show n + 1 = 2 * H from by omega]; push_cast; linarith
        have : 0 < 1 / N := by positivity
        linarith
      · rw [if_neg h2]; push_cast; linarith
  have gQ : ∀ i, i ≤ 2 * H → Q (g i) = 0 := by
    intro i hi
    simp only [g]
    by_cases h : i < 2 * H
    · rw [if_pos h]; exact zQ i h
    · rw [if_neg h, show i = 2 * H by omega]; push_cast
      rw [show 1 / N + 1 + (2 * (H : ℝ) - 2 * H) = 1 / N + 1 by ring, hQper]
      have := (hnode 1 le_rfl hH).2; simpa using this
  have g0 : g 0 = 1 / N := by simp only [g]; rw [if_pos (by omega)]; exact z0
  have g2H : g (2 * H) = 1 / N + 1 := by simp only [g]; rw [if_neg (by omega)]; push_cast; ring
  have hw : ∀ i : ℕ, ∃ w : ℝ, w ∈ Set.Ioo (g i) (g (i + 1)) ∧ (i < 2 * H → R w = 0) := by
    intro i
    by_cases hi : i < 2 * H
    · obtain ⟨c, hc, hRc⟩ := exists_hasDerivAt_eq_zero (gmono (Nat.lt_succ_self i))
        hQc.continuousOn (by rw [gQ i hi.le, gQ (i + 1) hi]) (fun x _ => hQ x)
      exact ⟨c, hc, fun _ => hRc⟩
    · have := gmono (Nat.lt_succ_self i)
      exact ⟨(g i + g (i + 1)) / 2, ⟨by linarith, by linarith⟩, fun h => absurd h hi⟩
  choose w hwI hwR using hw
  have wmono : StrictMono w := by
    apply strictMono_nat_of_lt_succ
    intro n; exact (hwI n).2.trans (hwI (n + 1)).1
  -- (B) `R` does not vanish at the nodes
  have claimB : ∀ j : ℕ, 1 ≤ j → j ≤ H → R ((j : ℝ) / N) ≠ 0 := by
    intro j h1 h2 hRc
    have hgc : g (2 * (j - 1)) = (j : ℝ) / N := by
      simp only [g]; rw [if_pos (by omega), zev, show j - 1 + 1 = j by omega]
    have hnot : (j : ℝ) / N ∉ (range (2 * H)).image w := by
      intro hmem
      obtain ⟨i, hi, hwi⟩ := mem_image.1 hmem
      have a1 := (hwI i).1; have a2 := (hwI i).2
      rw [hwi, ← hgc] at a1 a2
      have := gmono.lt_iff_lt.1 a1; have := gmono.lt_iff_lt.1 a2
      omega
    have hcard : (insert ((j : ℝ) / N) ((range (2 * H)).image w)).card = 2 * H + 1 := by
      rw [card_insert_of_notMem hnot, card_image_of_injective _ wmono.injective, card_range]
    have := hRz (1 / N) (insert ((j : ℝ) / N) ((range (2 * H)).image w)) (by
      intro x hx
      rcases mem_insert.1 hx with rfl | hx
      · refine ⟨⟨?_, ?_⟩, hRc⟩
        · have := nd_le 1 j h1; simpa using this
        · have := nd_lt j (H + 1) (by omega); rw [hHN] at this
          have : 0 < 1 / N := by positivity
          linarith
      · obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
        have hi' := mem_range.1 hi
        refine ⟨⟨?_, ?_⟩, hwR i hi'⟩
        · have := (hwI i).1; have := gmono.monotone (Nat.zero_le i); rw [g0] at this; linarith
        · have := (hwI i).2; have := gmono.monotone (show i + 1 ≤ 2 * H by omega)
          rw [g2H] at this; linarith)
    omega
  -- the sign of `Q` on `(0, 1/N)`
  have Qneg0 : ∀ x ∈ Set.Ioo 0 (1 / N), Q x < 0 := by
    rcases sign_const hQc A1 with h | h
    · exfalso
      have := lt_of_deriv_pos hm (by positivity : (0:ℝ) < 1 / N) h
      have h1 := (hmnode 1 le_rfl (by omega)); simp at h1
      rw [one_div, h1] at this; linarith
    · exact h
  -- local maximum lemma
  have locmax : ∀ (lo c hi : ℝ), lo < c → c < hi → Q c = 0 → (∀ x ∈ Set.Ioo lo c, Q x < 0) →
      (∀ x ∈ Set.Ioo c hi, Q x < 0) → R c = 0 := by
    intro lo c hi h1 h2 hc hl hr'
    have : IsLocalMax Q c := by
      apply Filter.mem_of_superset (Ioo_mem_nhds h1 h2)
      intro x hx
      show Q x ≤ Q c
      rw [hc]
      rcases lt_trichotomy x c with h | h | h
      · exact (hl x ⟨hx.1, h⟩).le
      · rw [h, hc]
      · exact (hr' x ⟨h, hx.2⟩).le
    exact this.hasDerivAt_eq_zero (hQ c)
  -- the descent: a negative value in `(j/N, (j+1)/N)` forces one in the previous interval
  have step : ∀ j : ℕ, 1 ≤ j → j ≤ H →
      (∃ y ∈ Set.Ioo ((j : ℝ) / N) ((j + 1 : ℕ) / N), m y < 0) →
      2 ≤ j ∧ ∃ y ∈ Set.Ioo (((j - 1 : ℕ) : ℝ) / N) ((j - 1 + 1 : ℕ) / N), m y < 0 := by
    intro j h1 h2 ⟨y, hy, hmy⟩
    have hab : (j : ℝ) / N < ((j + 1 : ℕ) : ℝ) / N := nd_lt _ _ (by omega)
    obtain ⟨p, hp, hpmin⟩ := (isCompact_Icc (a := (j : ℝ) / N) (b := ((j + 1 : ℕ) : ℝ) / N)
      ).exists_isMinOn ⟨_, Set.left_mem_Icc.2 hab.le⟩ hmc.continuousOn
    have hmp : m p < 0 := lt_of_le_of_lt (hpmin ⟨hy.1.le, hy.2.le⟩) hmy
    have hpI : p ∈ Set.Ioo ((j : ℝ) / N) ((j + 1 : ℕ) / N) := by
      refine ⟨lt_of_le_of_ne hp.1 ?_, lt_of_le_of_ne hp.2 ?_⟩
      · rintro rfl; rw [hmnode j h1 (by omega)] at hmp; exact lt_irrefl _ hmp
      · rintro rfl; rw [hmnode (j + 1) (by omega) (by omega)] at hmp; exact lt_irrefl _ hmp
    have hQp : Q p = 0 :=
      (hpmin.isLocalMin (Icc_mem_nhds hpI.1 hpI.2)).hasDerivAt_eq_zero (hm p)
    have hpr : p = r j := A2 j h1 h2 p hpI hQp
    have hrj := hrI j
    -- `Q < 0` on `(j/N, r j)`
    have hQright : ∀ x ∈ Set.Ioo ((j : ℝ) / N) (r j), Q x < 0 := by
      have hnz : ∀ x ∈ Set.Ioo ((j : ℝ) / N) (r j), Q x ≠ 0 := by
        intro x hx hQx
        have := A2 j h1 h2 x ⟨hx.1, hx.2.trans hrj.2⟩ hQx
        rw [this] at hx; exact lt_irrefl _ hx.2
      rcases sign_const hQc hnz with h | h
      · exfalso
        have := lt_of_deriv_pos hm hrj.1 h
        rw [hmnode j h1 (by omega), ← hpr] at this; linarith
      · exact h
    -- the interval to the left of `j/N`
    rcases Nat.lt_or_ge j 2 with hj | hj
    · -- `j = 1`
      exfalso
      have hj1 : j = 1 := by omega
      subst hj1
      apply claimB 1 le_rfl hH
      apply locmax 0 _ (r 1) (by positivity) (by simpa using hrj.1) (hnode 1 le_rfl hH).2
      · simpa using Qneg0
      · exact hQright
    · refine ⟨hj, ?_⟩
      have hj' : j - 1 + 1 = j := by omega
      have hrl := hrI (j - 1)
      rw [hj'] at hrl
      have hnz : ∀ x ∈ Set.Ioo (r (j - 1)) ((j : ℝ) / N), Q x ≠ 0 := by
        intro x hx hQx
        have := A2 (j - 1) (by omega) (by omega) x ⟨hrl.1.trans hx.1, by rw [hj']; exact hx.2⟩ hQx
        rw [this] at hx; exact lt_irrefl _ hx.1
      rcases sign_const hQc hnz with h | h
      · refine ⟨r (j - 1), ⟨hrl.1, by rw [hj']; exact hrl.2⟩, ?_⟩
        have := lt_of_deriv_pos hm hrl.2 h
        rwa [hmnode j h1 (by omega)] at this
      · exfalso
        exact claimB j h1 h2
          (locmax (r (j - 1)) _ (r j) hrl.2 hrj.1 (hnode j h1 h2).2 h hQright)
  have noneg : ∀ j : ℕ, 1 ≤ j → j ≤ H →
      ¬ ∃ y ∈ Set.Ioo ((j : ℝ) / N) ((j + 1 : ℕ) / N), m y < 0 := by
    intro j
    induction j with
    | zero => intro h; omega
    | succ k ih =>
      intro h1 h2 hP
      obtain ⟨hk, hP'⟩ := step (k + 1) h1 h2 hP
      simp only [Nat.add_sub_cancel] at hP'
      exact ih (by omega) (by omega) hP'
  -- conclusion
  intro y hy
  by_contra hneg
  push_neg at hneg
  rcases lt_or_ge y (1 / N) with hy1 | hy1
  · have hanti := antitoneOn_of_deriv_neg' hm Qneg0
    have := hanti ⟨hy.1, hy1.le⟩ ⟨by positivity, le_rfl⟩ hy1.le
    have h1 : m (1 / N) = 0 := by have := hmnode 1 le_rfl (by omega); simpa using this
    linarith
  · rcases eq_or_lt_of_le hy.2 with hy2 | hy2
    · rw [hy2, hm1] at hneg; exact lt_irrefl _ hneg
    · set j := ⌊y * N⌋₊ with hj
      have hyN : 0 ≤ y * N := by nlinarith [hy.1]
      have hj1 : (j : ℝ) ≤ y * N := Nat.floor_le hyN
      have hj2 : y * N < j + 1 := Nat.lt_floor_add_one _
      have hjge : 1 ≤ j := by
        apply Nat.le_floor
        have := (div_le_iff₀ hNpos).1 hy1
        push_cast; linarith
      have hjle : j ≤ H := by
        have : y * N < N := by nlinarith
        have : (j : ℝ) < H + 1 := by linarith
        exact_mod_cast Nat.lt_succ_iff.mp (by exact_mod_cast this)
      have hl : (j : ℝ) / N ≤ y := by rw [div_le_iff₀ hNpos]; exact hj1
      have hu : y < ((j + 1 : ℕ) : ℝ) / N := by rw [lt_div_iff₀ hNpos]; push_cast; exact hj2
      rcases eq_or_lt_of_le hl with he | hlt
      · rw [← he, (hnode j hjge hjle).1] at hneg; exact lt_irrefl _ hneg
      · exact noneg j hjge hjle ⟨y, ⟨hlt, hu⟩, hneg⟩

/-! ## Finite trigonometric identities at the nodes `j/N` -/

/-- Root-of-unity sums: for `1 ≤ m ≤ H`, `Σ_{h ≤ H} cos(2πh m/N) = Σ_{h ≤ H} sin(2πh m/N) = 0`. -/
lemma node_sums (H m : ℕ) (hm1 : 1 ≤ m) (hm2 : m ≤ H) :
    ∑ h ∈ range (H + 1), cos (2 * π * h * (m / ((H : ℝ) + 1))) = 0 ∧
    ∑ h ∈ range (H + 1), sin (2 * π * h * (m / ((H : ℝ) + 1))) = 0 := by
  set θ : ℝ := m / ((H : ℝ) + 1) with hθ
  have hNpos : (0 : ℝ) < (H : ℝ) + 1 := by positivity
  have hθ0 : 0 < θ := by rw [hθ]; have : (1:ℝ) ≤ m := by exact_mod_cast hm1
                         positivity
  have hθ1 : θ < 1 := by
    rw [hθ, div_lt_one hNpos]; have : (m:ℝ) ≤ H := by exact_mod_cast hm2
    linarith
  have hne : e θ ≠ 1 := by
    intro h
    obtain ⟨n, hn⟩ := e_eq_one_iff_int h
    have h1 : (0 : ℝ) < n := hn ▸ hθ0
    have h2 : (n : ℝ) < 1 := hn ▸ hθ1
    have h1' : 0 < n := by exact_mod_cast h1
    have h2' : n < 1 := by exact_mod_cast h2
    omega
  have hM : e (((H + 1 : ℕ) : ℝ) * θ) = 1 := by
    have : ((H + 1 : ℕ) : ℝ) * θ = ((m : ℤ) : ℝ) := by rw [hθ]; push_cast; field_simp
    rw [this]; exact e_int m
  have hs := DigitSums.ErdosTuran.geom_eq_zero θ hne (H + 1) hM
  have hre := congrArg Complex.re hs
  have him := congrArg Complex.im hs
  rw [Complex.re_sum] at hre
  rw [Complex.im_sum] at him
  simp only [e_eq, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero,
    add_zero, zero_add, Complex.zero_re, Complex.zero_im] at hre him
  constructor
  · rw [← hre]; refine sum_congr rfl fun h _ => ?_; ring_nf
  · rw [← him]; refine sum_congr rfl fun h _ => ?_; ring_nf

/-- The same sums with `h = 0` removed: `Σ_{h=1}^{H} cos(2πhm/N) = -1`. -/
lemma node_cos_sum (H m : ℕ) (hm1 : 1 ≤ m) (hm2 : m ≤ H) :
    ∑ h ∈ range H, cos (2 * π * ((h : ℝ) + 1) * (m / ((H : ℝ) + 1))) = -1 := by
  have := (node_sums H m hm1 hm2).1
  rw [sum_range_succ'] at this
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, mul_zero, zero_mul, cos_zero] at this
  linarith

lemma node_sin_sum (H m : ℕ) (hm1 : 1 ≤ m) (hm2 : m ≤ H) :
    ∑ h ∈ range H, sin (2 * π * ((h : ℝ) + 1) * (m / ((H : ℝ) + 1))) = 0 := by
  have := (node_sums H m hm1 hm2).2
  rw [sum_range_succ'] at this
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, mul_zero, zero_mul, sin_zero,
    add_zero] at this
  exact this

/-- Pairing `h ↔ N - h` on `{1, …, H}`. -/
lemma pair_sum (H : ℕ) (G : ℝ → ℝ) :
    ∑ h ∈ range H, G ((h : ℝ) + 1) =
      (1 / 2) * ∑ h ∈ range H, (G ((h : ℝ) + 1) + G ((H : ℝ) + 1 - ((h : ℝ) + 1))) := by
  have hr : ∑ h ∈ range H, G ((H : ℝ) + 1 - ((h : ℝ) + 1)) = ∑ h ∈ range H, G ((h : ℝ) + 1) := by
    rw [← sum_range_reflect (fun h : ℕ => G ((h : ℝ) + 1)) H]
    refine sum_congr rfl fun h hh => ?_
    have hh' := mem_range.1 hh
    congr 1
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  rw [sum_add_distrib, hr]; ring

/-- Reflection of the node angles: `cos(2π(N-t)·m/N) = cos(2πt·m/N)`. -/
lemma cos_refl (H m : ℕ) (t : ℝ) :
    cos (2 * π * ((H : ℝ) + 1 - t) * (m / ((H : ℝ) + 1))) = cos (2 * π * t * (m / ((H : ℝ) + 1))) := by
  have hN : (H : ℝ) + 1 ≠ 0 := by positivity
  have : 2 * π * ((H : ℝ) + 1 - t) * (m / ((H : ℝ) + 1)) =
      m * (2 * π) - 2 * π * t * (m / ((H : ℝ) + 1)) := by field_simp; try ring
  rw [this, cos_nat_mul_two_pi_sub]

lemma sin_refl (H m : ℕ) (t : ℝ) :
    sin (2 * π * ((H : ℝ) + 1 - t) * (m / ((H : ℝ) + 1))) =
      -sin (2 * π * t * (m / ((H : ℝ) + 1))) := by
  have hN : (H : ℝ) + 1 ≠ 0 := by positivity
  have : 2 * π * ((H : ℝ) + 1 - t) * (m / ((H : ℝ) + 1)) =
      m * (2 * π) - 2 * π * t * (m / ((H : ℝ) + 1)) := by field_simp; try ring
  rw [this, sin_nat_mul_two_pi_sub]

lemma cot_refl (H : ℕ) (t : ℝ) :
    cot (π * ((H : ℝ) + 1 - t) / ((H : ℝ) + 1)) = -cot (π * t / ((H : ℝ) + 1)) := by
  have hN : (H : ℝ) + 1 ≠ 0 := by positivity
  have : π * ((H : ℝ) + 1 - t) / ((H : ℝ) + 1) = π - π * t / ((H : ℝ) + 1) := by
    field_simp
  rw [this, cot_eq_cos_div_sin, cot_eq_cos_div_sin, cos_pi_sub, sin_pi_sub, neg_div]

/-- `sin(2(k+1)a) cos a = sin a (1 + cos(2(k+1)a) + 2 Σ_{m<k} cos(2(m+1)a))`. -/
lemma sin_mul_cos_identity (a : ℝ) (k : ℕ) :
    sin (2 * ((k : ℝ) + 1) * a) * cos a =
      sin a * (1 + cos (2 * ((k : ℝ) + 1) * a) +
        2 * ∑ i ∈ range k, cos (2 * ((i : ℝ) + 1) * a)) := by
  induction k with
  | zero =>
    simp only [Nat.cast_zero, zero_add, mul_one, range_zero, sum_empty, mul_zero, add_zero]
    rw [sin_two_mul, cos_two_mul]
    nlinarith [sin_sq_add_cos_sq a]
  | succ k ih =>
    rw [sum_range_succ]
    set u : ℝ := 2 * ((k : ℝ) + 1) * a with hu
    have e1 : 2 * (((k + 1 : ℕ) : ℝ) + 1) * a = u + 2 * a := by rw [hu]; push_cast; ring
    rw [e1]
    have key : sin (u + 2 * a) * cos a - sin u * cos a =
        sin a * (cos (u + 2 * a) + cos u) := by
      rw [sin_add, cos_add, sin_two_mul, cos_two_mul]
      linear_combination (2 * sin u * cos a) * (sin_sq_add_cos_sq a)
    linear_combination key + ih

/-- `Σ_{t=1}^{H} cot(πt/N) sin(2πt j/N) = N - 2j` for `1 ≤ j ≤ H`. -/
lemma cot_sin_sum (H j : ℕ) (hj1 : 1 ≤ j) (hj2 : j ≤ H) :
    ∑ h ∈ range H, cot (π * ((h : ℝ) + 1) / ((H : ℝ) + 1)) *
      sin (2 * π * ((h : ℝ) + 1) * (j / ((H : ℝ) + 1))) = (H : ℝ) + 1 - 2 * j := by
  have hNpos : (0 : ℝ) < (H : ℝ) + 1 := by positivity
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  have term : ∀ h ∈ range H, cot (π * ((h : ℝ) + 1) / ((H : ℝ) + 1)) *
      sin (2 * π * ((h : ℝ) + 1) * (((k + 1 : ℕ) : ℝ) / ((H : ℝ) + 1))) =
      1 + cos (2 * π * ((h : ℝ) + 1) * (((k + 1 : ℕ) : ℝ) / ((H : ℝ) + 1))) +
        2 * ∑ i ∈ range k, cos (2 * π * ((h : ℝ) + 1) * (((i + 1 : ℕ) : ℝ) / ((H : ℝ) + 1))) := by
    intro h hh
    have hh' := mem_range.1 hh
    set a : ℝ := π * ((h : ℝ) + 1) / ((H : ℝ) + 1) with ha
    have ha0 : 0 < a := by rw [ha]; positivity
    have haπ : a < π := by
      rw [ha, div_lt_iff₀ hNpos]
      have hlt : (h : ℝ) + 1 < (H : ℝ) + 1 := by
        have : (h:ℝ) < H := by exact_mod_cast hh'
        linarith
      nlinarith [pi_pos]
    have hsin : 0 < sin a := sin_pos_of_pos_of_lt_pi ha0 haπ
    have hid := sin_mul_cos_identity a k
    have r1 : ∀ n : ℕ, 2 * π * ((h : ℝ) + 1) * ((n : ℝ) / ((H : ℝ) + 1)) = 2 * (n : ℝ) * a := by
      intro n; rw [ha]; field_simp
    simp only [r1]
    push_cast
    rw [cot_eq_cos_div_sin]
    field_simp
    have hs : ∑ x ∈ range k, cos (2 * a * ((x : ℝ) + 1)) =
        ∑ i ∈ range k, cos (2 * ((i : ℝ) + 1) * a) := sum_congr rfl fun i _ => by ring_nf
    first
      | linear_combination hid
      | linear_combination hid + 2 * sin a * hs
      | linear_combination hid - 2 * sin a * hs
  rw [sum_congr rfl term, sum_add_distrib, sum_add_distrib, ← mul_sum, sum_comm]
  rw [sum_const, card_range, node_cos_sum H (k + 1) (by omega) hj2]
  have : ∀ i ∈ range k, ∑ h ∈ range H,
      cos (2 * π * ((h : ℝ) + 1) * (((i + 1 : ℕ) : ℝ) / ((H : ℝ) + 1))) = -1 := by
    intro i hi
    exact node_cos_sum H (i + 1) (by omega) (by have := mem_range.1 hi; omega)
  rw [sum_congr rfl this, sum_const, card_range]
  push_cast; simp; ring

/-! ## Vaaler's polynomial, the Fejér kernel and the majorant gap `mt` -/

lemma tp_split (d : ℕ) (α β : ℕ → ℝ) (x : ℝ) :
    tp d α β x = α 0 + ∑ h ∈ range d, (α (h + 1) * cos (2 * π * ((h : ℝ) + 1) * x) +
      β (h + 1) * sin (2 * π * ((h : ℝ) + 1) * x)) := by
  unfold tp
  rw [sum_range_succ']
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, mul_zero, zero_mul, cos_zero, sin_zero,
    mul_one]
  ring

/-- Vaaler's sine coefficients `b(t) = (1/N)(1 - t/N) cot(πt/N) + 1/(πN)`, `N = H + 1`;
equivalently `b(h) = Ψ(h/N)/(πh)` with `Ψ(u) = πu(1-u)cot(πu) + u`. -/
noncomputable def vb (H : ℕ) (t : ℝ) : ℝ :=
  (1 / ((H : ℝ) + 1)) * (1 - t / ((H : ℝ) + 1)) * cot (π * t / ((H : ℝ) + 1)) +
    1 / (π * ((H : ℝ) + 1))

/-- Cosine coefficients of the Fejér kernel `K_H(x) = 1 + 2 Σ_{h=1}^{H} (1 - h/N) cos 2πhx`. -/
noncomputable def fejα (H : ℕ) (h : ℕ) : ℝ := if h = 0 then 1 else 2 * (1 - h / ((H : ℝ) + 1))

/-- Sine coefficients of Vaaler's polynomial `ψ*_H(x) = -Σ_{h=1}^{H} b(h) sin 2πhx`. -/
noncomputable def vβ (H : ℕ) (h : ℕ) : ℝ := -vb H h

/-- The Fejér kernel `K_H(x) = Σ_{|h| ≤ H} (1 - |h|/(H+1)) e(hx)`. -/
noncomputable def fejer (H : ℕ) (x : ℝ) : ℝ := tp H (fejα H) 0 x

/-- Vaaler's trigonometric polynomial `ψ*_H`. -/
noncomputable def psiStar (H : ℕ) (x : ℝ) : ℝ := tp H 0 (vβ H) x

/-- The sawtooth `ψ(x) = {x} - 1/2`. -/
noncomputable def psi (x : ℝ) : ℝ := Int.fract x - 1 / 2

/-- Cosine coefficients of `K_H/(2N) + 1/2`. -/
noncomputable def mα (H : ℕ) (h : ℕ) : ℝ :=
  fejα H h / (2 * ((H : ℝ) + 1)) + if h = 0 then 1 / 2 else 0

/-- The gap `mt(x) = K_H(x)/(2N) + ψ*_H(x) - x + 1/2` (on `[0,1)`, this is `K/(2N) + ψ* - ψ`). -/
noncomputable def mt (H : ℕ) (x : ℝ) : ℝ := tp H (mα H) (vβ H) x - x

lemma fejα_succ (H h : ℕ) : fejα H (h + 1) = 2 * (1 - ((h : ℝ) + 1) / ((H : ℝ) + 1)) := by
  simp [fejα]

lemma mα_succ (H h : ℕ) :
    mα H (h + 1) = 2 * (1 - ((h : ℝ) + 1) / ((H : ℝ) + 1)) / (2 * ((H : ℝ) + 1)) := by
  simp [mα, fejα]

lemma mα_zero (H : ℕ) : mα H 0 = 1 / (2 * ((H : ℝ) + 1)) + 1 / 2 := by simp [mα, fejα]

lemma vβ_succ (H h : ℕ) : vβ H (h + 1) = -vb H ((h : ℝ) + 1) := by simp [vβ]

lemma mt_eq (H : ℕ) (x : ℝ) :
    mt H x = fejer H x / (2 * ((H : ℝ) + 1)) + psiStar H x - x + 1 / 2 := by
  unfold mt fejer psiStar
  rw [tp_split, tp_split, tp_split]
  simp only [mα_succ, mα_zero, fejα_succ, vβ_succ, Pi.zero_apply, zero_mul, add_zero, zero_add]
  simp only [fejα, if_true]
  rw [add_div, sum_div]
  have : ∀ h ∈ range H, 2 * (1 - ((h : ℝ) + 1) / ((H : ℝ) + 1)) / (2 * ((H : ℝ) + 1)) *
      cos (2 * π * ((h : ℝ) + 1) * x) + -vb H ((h : ℝ) + 1) * sin (2 * π * ((h : ℝ) + 1) * x) =
      2 * (1 - ((h : ℝ) + 1) / ((H : ℝ) + 1)) * cos (2 * π * ((h : ℝ) + 1) * x) /
        (2 * ((H : ℝ) + 1)) + -vb H ((h : ℝ) + 1) * sin (2 * π * ((h : ℝ) + 1) * x) :=
    fun h _ => by ring
  rw [sum_congr rfl this, sum_add_distrib]
  ring

lemma mt_hasDerivAt (H : ℕ) (x : ℝ) :
    HasDerivAt (mt H) (tp H (dα (vβ H)) (dβ (mα H)) x - 1) x :=
  (tp_hasDerivAt H (mα H) (vβ H) x).sub (hasDerivAt_id x)

/-- Cosine coefficients of `mt'`. -/
noncomputable def qα (H : ℕ) (h : ℕ) : ℝ := if h = 0 then dα (vβ H) h - 1 else dα (vβ H) h

lemma Q_eq (H : ℕ) (x : ℝ) :
    tp H (dα (vβ H)) (dβ (mα H)) x - 1 = tp H (qα H) (dβ (mα H)) x := by
  rw [tp_split, tp_split]
  simp only [qα, if_true, Nat.add_one_ne_zero, if_false]
  ring

/-- `mt` at the nodes: `mt(j/N) = 0`. -/
lemma mt_node (H j : ℕ) (hj1 : 1 ≤ j) (hj2 : j ≤ H) : mt H ((j : ℝ) / ((H : ℝ) + 1)) = 0 := by
  have hN : (H : ℝ) + 1 ≠ 0 := by positivity
  have hpi : π ≠ 0 := pi_ne_zero
  unfold mt
  rw [tp_split]
  simp only [mα_succ, mα_zero, vβ_succ]
  set G : ℝ → ℝ := fun t => 2 * (1 - t / ((H : ℝ) + 1)) / (2 * ((H : ℝ) + 1)) *
    cos (2 * π * t * ((j : ℝ) / ((H : ℝ) + 1))) +
    -vb H t * sin (2 * π * t * ((j : ℝ) / ((H : ℝ) + 1))) with hG
  have h1 : ∀ h ∈ range H, 2 * (1 - ((h : ℝ) + 1) / ((H : ℝ) + 1)) / (2 * ((H : ℝ) + 1)) *
      cos (2 * π * ((h : ℝ) + 1) * ((j : ℝ) / ((H : ℝ) + 1))) +
      -vb H ((h : ℝ) + 1) * sin (2 * π * ((h : ℝ) + 1) * ((j : ℝ) / ((H : ℝ) + 1))) =
      G ((h : ℝ) + 1) := fun h _ => rfl
  rw [sum_congr rfl h1, pair_sum]
  have h2 : ∀ h ∈ range H, G ((h : ℝ) + 1) + G ((H : ℝ) + 1 - ((h : ℝ) + 1)) =
      (1 / ((H : ℝ) + 1)) * cos (2 * π * ((h : ℝ) + 1) * ((j : ℝ) / ((H : ℝ) + 1))) -
      (1 / ((H : ℝ) + 1)) * (cot (π * ((h : ℝ) + 1) / ((H : ℝ) + 1)) *
        sin (2 * π * ((h : ℝ) + 1) * ((j : ℝ) / ((H : ℝ) + 1)))) := by
    intro h _
    simp only [hG, vb]
    rw [cos_refl, sin_refl, cot_refl]
    field_simp
    ring
  rw [sum_congr rfl h2, sum_sub_distrib, ← mul_sum, ← mul_sum, node_cos_sum H j hj1 hj2,
    cot_sin_sum H j hj1 hj2]
  field_simp
  ring

/-- `mt'` at the nodes: `tp H (dα vβ) (dβ mα) (j/N) = 1`. -/
lemma mtd_node (H j : ℕ) (hj1 : 1 ≤ j) (hj2 : j ≤ H) :
    tp H (dα (vβ H)) (dβ (mα H)) ((j : ℝ) / ((H : ℝ) + 1)) = 1 := by
  have hN : (H : ℝ) + 1 ≠ 0 := by positivity
  have hpi : π ≠ 0 := pi_ne_zero
  rw [tp_split]
  simp only [dα, dβ, mα_succ, vβ_succ, Nat.cast_zero, mul_zero, zero_mul, zero_add]
  push_cast
  set G : ℝ → ℝ := fun t => 2 * π * t * -vb H t * cos (2 * π * t * ((j : ℝ) / ((H : ℝ) + 1))) +
    -(2 * π * t * (2 * (1 - t / ((H : ℝ) + 1)) / (2 * ((H : ℝ) + 1)))) *
      sin (2 * π * t * ((j : ℝ) / ((H : ℝ) + 1))) with hG
  have h1 : ∀ h ∈ range H, 2 * π * ((h : ℝ) + 1) * -vb H ((h : ℝ) + 1) *
      cos (2 * π * ((h : ℝ) + 1) * ((j : ℝ) / ((H : ℝ) + 1))) +
      -(2 * π * ((h : ℝ) + 1) * (2 * (1 - ((h : ℝ) + 1) / ((H : ℝ) + 1)) / (2 * ((H : ℝ) + 1)))) *
      sin (2 * π * ((h : ℝ) + 1) * ((j : ℝ) / ((H : ℝ) + 1))) = G ((h : ℝ) + 1) := fun h _ => rfl
  rw [sum_congr rfl h1, pair_sum]
  have h2 : ∀ h ∈ range H, G ((h : ℝ) + 1) + G ((H : ℝ) + 1 - ((h : ℝ) + 1)) =
      -2 * cos (2 * π * ((h : ℝ) + 1) * ((j : ℝ) / ((H : ℝ) + 1))) := by
    intro h _
    simp only [hG, vb]
    rw [cos_refl, sin_refl, cot_refl]
    field_simp
    ring
  rw [sum_congr rfl h2, ← mul_sum, node_cos_sum H j hj1 hj2]
  ring

lemma mt_zero (H : ℕ) : mt H 0 = 1 := by
  have hN : (H : ℝ) + 1 ≠ 0 := by positivity
  unfold mt
  rw [tp_split]
  simp only [mα_succ, mα_zero, vβ_succ, mul_zero, cos_zero, sin_zero, mul_one, add_zero, sub_zero]
  set G : ℝ → ℝ := fun t => 2 * (1 - t / ((H : ℝ) + 1)) / (2 * ((H : ℝ) + 1)) with hG
  have h1 : ∀ h ∈ range H, 2 * (1 - ((h : ℝ) + 1) / ((H : ℝ) + 1)) / (2 * ((H : ℝ) + 1)) =
      G ((h : ℝ) + 1) := fun h _ => rfl
  rw [sum_congr rfl h1, pair_sum]
  have h2 : ∀ h ∈ range H, G ((h : ℝ) + 1) + G ((H : ℝ) + 1 - ((h : ℝ) + 1)) =
      1 / ((H : ℝ) + 1) := by
    intro h _; simp only [hG]; field_simp; ring
  rw [sum_congr rfl h2, sum_const, card_range, nsmul_eq_mul]
  field_simp
  ring

lemma mt_one (H : ℕ) : mt H 1 = 0 := by
  have h := mt_zero H
  unfold mt at h ⊢
  have := tp_add_one H (mα H) (vβ H) 0
  rw [zero_add] at this
  rw [this]; linarith

/-! ## Vaaler's inequality for the sawtooth -/

lemma mα_top (H : ℕ) (hH : 1 ≤ H) : mα H H = 1 / ((H : ℝ) + 1) ^ 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, H = k + 1 := ⟨H - 1, by omega⟩
  rw [mα_succ]
  have hN : ((k + 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
  push_cast at hN ⊢
  field_simp
  ring

/-- `mt ≥ 0` on `[0,1]`. -/
theorem mt_nonneg (H : ℕ) (hH : 1 ≤ H) : ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 ≤ mt H y := by
  have hlead : dβ (mα H) H ≠ 0 := by
    simp only [dβ, mα_top H hH]
    have : (1 : ℝ) ≤ H := by exact_mod_cast hH
    have : 0 < 2 * π * H * (1 / ((H : ℝ) + 1) ^ 2) := by positivity
    linarith
  have hlead2 : dα (dβ (mα H)) H ≠ 0 := by
    simp only [dα]
    have : (1 : ℝ) ≤ H := by exact_mod_cast hH
    exact mul_ne_zero (by positivity) hlead
  apply core_nonneg H hH (mt H) (tp H (qα H) (dβ (mα H)))
    (tp H (dα (dβ (mα H))) (dβ (qα H)))
  · intro x; rw [← Q_eq]; exact mt_hasDerivAt H x
  · intro x; exact tp_hasDerivAt H _ _ x
  · intro x; exact tp_add_one H _ _ x
  · intro a Z hZ; exact tp_zeros_card H hH _ _ (Or.inr hlead) a Z hZ
  · intro a Z hZ; exact tp_zeros_card H hH _ _ (Or.inl hlead2) a Z hZ
  · rw [mt_zero]; norm_num
  · exact mt_one H
  · intro j h1 h2
    refine ⟨mt_node H j h1 h2, ?_⟩
    rw [← Q_eq, mtd_node H j h1 h2, sub_self]

lemma tp_add_int (d : ℕ) (α β : ℕ → ℝ) (x : ℝ) (n : ℤ) : tp d α β (x + n) = tp d α β x := by
  unfold tp
  refine sum_congr rfl fun h _ => ?_
  have : 2 * π * h * (x + n) = 2 * π * h * x + ((h * n : ℤ) : ℝ) * (2 * π) := by push_cast; ring
  rw [this, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]

lemma tp_cos_refl (d : ℕ) (α : ℕ → ℝ) (y : ℝ) : tp d α 0 (1 - y) = tp d α 0 y := by
  unfold tp
  refine sum_congr rfl fun h _ => ?_
  have : 2 * π * h * (1 - y) = h * (2 * π) - 2 * π * h * y := by ring
  rw [this, cos_nat_mul_two_pi_sub]; simp

lemma tp_sin_refl (d : ℕ) (β : ℕ → ℝ) (y : ℝ) : tp d 0 β (1 - y) = -tp d 0 β y := by
  unfold tp
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun h _ => ?_
  have : 2 * π * h * (1 - y) = h * (2 * π) - 2 * π * h * y := by ring
  rw [this, sin_nat_mul_two_pi_sub]; simp

/-- **Vaaler's theorem** (Vaaler 1985, Theorem 18). Paper: MU26 P1:L1 input (blueprint
`BLUEPRINT-USTAR.md` §3, W8–W10); covers the full sawtooth inequality, all real `x`
(at integers `ψ = -1/2`; the convention `ψ(n) = 0` also satisfies it since `ψ*(n) = 0`). For `H ≥ 1` and every real `x`,
`|ψ(x) - ψ*_H(x)| ≤ K_H(x) / (2H + 2)`, where `ψ(x) = {x} - 1/2`,
`ψ*_H(x) = -Σ_{h=1}^{H} b(h) sin 2πhx` with `b(h) = Ψ(h/(H+1))/(πh)`,
`Ψ(u) = πu(1-u)cot(πu) + u`, and `K_H(x) = Σ_{|h| ≤ H} (1 - |h|/(H+1)) e(hx)` is the Fejér
kernel. In exponential form `ψ*_H(x) = Σ_{1 ≤ |h| ≤ H} -(2πih)⁻¹ Ψ(|h|/(H+1)) e(hx)`
(see `psiStar_coeff_bound` for the coefficient bound). -/
theorem vaaler_sawtooth (H : ℕ) (hH : 1 ≤ H) (x : ℝ) :
    |psi x - psiStar H x| ≤ fejer H x / (2 * ((H : ℝ) + 1)) := by
  set y := Int.fract x with hy
  have hx : x = y + (⌊x⌋ : ℤ) := by rw [hy, Int.fract]; ring
  have hy0 : 0 ≤ y := Int.fract_nonneg x
  have hy1 : y < 1 := Int.fract_lt_one x
  have hK : fejer H x = fejer H y := by unfold fejer; rw [hx, tp_add_int]
  have hS : psiStar H x = psiStar H y := by unfold psiStar; rw [hx, tp_add_int]
  have hpsi : psi x = y - 1 / 2 := rfl
  rw [hK, hS, hpsi, abs_le]
  have h1 := mt_nonneg H hH y ⟨hy0, hy1.le⟩
  have h2 := mt_nonneg H hH (1 - y) ⟨by linarith, by linarith⟩
  rw [mt_eq] at h1 h2
  have hK' : fejer H (1 - y) = fejer H y := tp_cos_refl _ _ _
  have hS' : psiStar H (1 - y) = -psiStar H y := tp_sin_refl _ _ _
  rw [hK', hS'] at h2
  constructor <;> linarith

/-! ## Bounds for Vaaler's coefficients: `0 ≤ b(h) ≤ 1/(πh)`, i.e. `0 ≤ Ψ ≤ 1` -/

lemma cot_le_inv {v : ℝ} (h0 : 0 < v) (hπ : v < π) : cot v ≤ 1 / v := by
  rcases lt_or_ge v (π / 2) with h | h
  · have ht := lt_tan h0 h
    have hc : 0 < cos v := cos_pos_of_mem_Ioo ⟨by linarith, h⟩
    rw [cot_eq_cos_div_sin, tan_eq_sin_div_cos] at *
    have hs : 0 < sin v := sin_pos_of_pos_of_lt_pi h0 hπ
    rw [div_le_div_iff₀ hs h0]
    rw [lt_div_iff₀ hc] at ht
    linarith
  · have hc : cos v ≤ 0 := cos_nonpos_of_pi_div_two_le_of_le h (by linarith)
    have hs : 0 < sin v := sin_pos_of_pos_of_lt_pi h0 hπ
    rw [cot_eq_cos_div_sin]
    have : cos v / sin v ≤ 0 := div_nonpos_of_nonpos_of_nonneg hc hs.le
    have : 0 < 1 / v := by positivity
    linarith

/-- `0 ≤ b(h)` for `1 ≤ h ≤ H`. -/
lemma vb_nonneg (H h : ℕ) (h1 : 1 ≤ h) (h2 : h ≤ H) : 0 ≤ vb H h := by
  have hN : (0 : ℝ) < (H : ℝ) + 1 := by positivity
  have hh1 : (1 : ℝ) ≤ h := by exact_mod_cast h1
  have hh2 : (h : ℝ) < (H : ℝ) + 1 := by have : (h : ℝ) ≤ H := by exact_mod_cast h2
                                         linarith
  set u : ℝ := h / ((H : ℝ) + 1) with hu
  have hu0 : 0 < u := by positivity
  have hu1 : u < 1 := by rw [hu, div_lt_one hN]; exact hh2
  have hc := cot_le_inv (v := π * (1 - u)) (by nlinarith [pi_pos]) (by nlinarith [pi_pos])
  have hrefl : cot (π * h / ((H : ℝ) + 1)) = -cot (π * (1 - u)) := by
    rw [show π * (1 - u) = π - π * h / ((H : ℝ) + 1) by rw [hu]; ring]
    rw [cot_eq_cos_div_sin, cot_eq_cos_div_sin, cos_pi_sub, sin_pi_sub, neg_div, neg_neg]
  unfold vb
  rw [hrefl, ← hu]
  have h1u : 0 < 1 - u := by linarith
  have : (1 - u) * cot (π * (1 - u)) ≤ 1 / π := by
    calc (1 - u) * cot (π * (1 - u)) ≤ (1 - u) * (1 / (π * (1 - u))) :=
          mul_le_mul_of_nonneg_left hc h1u.le
      _ = 1 / π := by field_simp
  have hpos : 0 < 1 / ((H : ℝ) + 1) := by positivity
  have := mul_le_mul_of_nonneg_left this hpos.le
  have e1 : 1 / ((H : ℝ) + 1) * (1 / π) = 1 / (π * ((H : ℝ) + 1)) := by field_simp
  nlinarith

/-- `b(h) ≤ 1/(πh)` for `1 ≤ h ≤ H`. -/
lemma vb_le (H h : ℕ) (h1 : 1 ≤ h) (h2 : h ≤ H) : vb H h ≤ 1 / (π * h) := by
  have hN : (0 : ℝ) < (H : ℝ) + 1 := by positivity
  have hh1 : (1 : ℝ) ≤ h := by exact_mod_cast h1
  have hh2 : (h : ℝ) < (H : ℝ) + 1 := by have : (h : ℝ) ≤ H := by exact_mod_cast h2
                                         linarith
  set u : ℝ := h / ((H : ℝ) + 1) with hu
  have hu0 : 0 < u := by positivity
  have hu1 : u < 1 := by rw [hu, div_lt_one hN]; exact hh2
  have hc := cot_le_inv (v := π * u) (by positivity) (by nlinarith [pi_pos])
  unfold vb
  rw [show π * (h : ℝ) / ((H : ℝ) + 1) = π * u by rw [hu]; ring, ← hu]
  have h1u : 0 < 1 - u := by linarith
  have key : (1 - u) * cot (π * u) ≤ (1 - u) * (1 / (π * u)) := mul_le_mul_of_nonneg_left hc h1u.le
  have hpos : 0 < 1 / ((H : ℝ) + 1) := by positivity
  have := mul_le_mul_of_nonneg_left key hpos.le
  have hpi := pi_pos
  have e1 : 1 / ((H : ℝ) + 1) * ((1 - u) * (1 / (π * u))) + 1 / (π * ((H : ℝ) + 1)) =
      1 / (π * h) := by
    rw [hu]; field_simp; ring
  rw [← e1]; nlinarith

/-! ## Exponential forms -/

lemma sum_Icc_symm (d : ℕ) (f : ℤ → ℂ) :
    ∑ h ∈ Icc (-(d : ℤ)) d, f h = f 0 + ∑ k ∈ range d, (f ((k : ℤ) + 1) + f (-((k : ℤ) + 1))) := by
  induction d with
  | zero => simp
  | succ n ih =>
    have hs : Icc (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ) =
        insert (-((n : ℤ) + 1)) (insert ((n : ℤ) + 1) (Icc (-(n : ℤ)) n)) := by
      ext x; simp only [mem_Icc, mem_insert]; push_cast; omega
    rw [hs, sum_insert (by simp only [mem_insert, mem_Icc]; omega),
      sum_insert (by simp only [mem_Icc]; omega), ih, sum_range_succ]
    ring

/-- Exponential coefficients of `ψ*_H`: `c_h = i·sgn(h)·b(|h|)/2`
(`= -(2πih)⁻¹ Ψ(|h|/(H+1))`). -/
noncomputable def cS (H : ℕ) (h : ℤ) : ℂ :=
  if h = 0 then 0 else
    Complex.I * (vb H (h.natAbs : ℝ) : ℂ) / 2 * (if 0 < h then 1 else -1)

/-- Exponential coefficients of the Fejér kernel: `1 - |h|/(H+1)`. -/
noncomputable def cK (H : ℕ) (h : ℤ) : ℂ := ((1 - (h.natAbs : ℝ) / ((H : ℝ) + 1) : ℝ) : ℂ)

lemma e_pair_sin (v t x : ℝ) :
    Complex.I * (v : ℂ) / 2 * 1 * e (t * x) + Complex.I * (v : ℂ) / 2 * (-1) * e (-t * x) =
      ((-v * sin (2 * π * t * x) : ℝ) : ℂ) := by
  rw [e_eq, e_eq]
  rw [show 2 * π * (-t * x) = -(2 * π * t * x) by ring, cos_neg, sin_neg,
    show 2 * π * (t * x) = 2 * π * t * x by ring]
  simp only [Complex.ofReal_neg, Complex.ofReal_mul]
  ring_nf
  rw [Complex.I_sq]; ring

lemma e_pair_cos (v t x : ℝ) :
    (v : ℂ) * e (t * x) + (v : ℂ) * e (-t * x) = ((2 * v * cos (2 * π * t * x) : ℝ) : ℂ) := by
  rw [e_eq, e_eq]
  rw [show 2 * π * (-t * x) = -(2 * π * t * x) by ring, cos_neg, sin_neg,
    show 2 * π * (t * x) = 2 * π * t * x by ring]
  simp only [Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_ofNat]
  ring

lemma int_cast_succ (k : ℕ) : (((k : ℤ) + 1 : ℤ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
lemma int_cast_neg_succ (k : ℕ) : ((-((k : ℤ) + 1) : ℤ) : ℝ) = -((k : ℝ) + 1) := by
  push_cast; ring

lemma psiStar_exp (H : ℕ) (x : ℝ) :
    (psiStar H x : ℂ) = ∑ h ∈ Icc (-(H : ℤ)) H, cS H h * e (h * x) := by
  rw [sum_Icc_symm]
  unfold psiStar
  rw [tp_split, Complex.ofReal_add, Complex.ofReal_sum]
  have h0 : cS H 0 * e (((0 : ℤ) : ℝ) * x) = 0 := by simp [cS]
  rw [h0]
  simp only [Pi.zero_apply, Complex.ofReal_zero, zero_add, zero_mul]
  refine sum_congr rfl fun k _ => ?_
  have h1 : ((k : ℤ) + 1) ≠ 0 := by omega
  have h2 : -((k : ℤ) + 1) ≠ 0 := by omega
  have h3 : (0 : ℤ) < (k : ℤ) + 1 := by omega
  have h4 : ¬ (0 : ℤ) < -((k : ℤ) + 1) := by omega
  have n1 : ((k : ℤ) + 1).natAbs = k + 1 := by omega
  have n2 : (-((k : ℤ) + 1)).natAbs = k + 1 := by omega
  simp only [cS, if_neg h1, if_neg h2, if_pos h3, if_neg h4, n1, n2, int_cast_succ,
    int_cast_neg_succ, vβ_succ, Nat.cast_add, Nat.cast_one]
  rw [show -((k : ℝ) + 1) * x = -((k : ℝ) + 1) * x from rfl, e_pair_sin]

lemma fejer_exp (H : ℕ) (x : ℝ) :
    (fejer H x : ℂ) = ∑ h ∈ Icc (-(H : ℤ)) H, cK H h * e (h * x) := by
  rw [sum_Icc_symm]
  unfold fejer
  rw [tp_split, Complex.ofReal_add, Complex.ofReal_sum]
  have h0 : cK H 0 * e (((0 : ℤ) : ℝ) * x) = 1 := by
    simp [cK, DigitSums.ErdosTuran.e_zero]
  have h0' : fejα H 0 = 1 := by simp [fejα]
  rw [h0, h0', Complex.ofReal_one]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  have n1 : ((k : ℤ) + 1).natAbs = k + 1 := by omega
  have n2 : (-((k : ℤ) + 1)).natAbs = k + 1 := by omega
  simp only [cK, n1, n2, int_cast_succ, int_cast_neg_succ, fejα_succ, Nat.cast_add,
    Nat.cast_one, Pi.zero_apply, zero_mul, add_zero]
  rw [e_pair_cos]

/-! ## The indicator of an interval (MR15 (16)–(17); Vaaler 1985 Theorem 19) -/

lemma natAbs_real (h : ℤ) : ((h.natAbs : ℕ) : ℝ) = |(h : ℝ)| := by
  rw [Nat.cast_natAbs, Int.cast_abs]

lemma indicator_eq (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1) (x : ℝ) :
    (if Int.fract x < α then 1 else 0 : ℝ) = α + psi (x - α) - psi x := by
  unfold psi
  have hf0 := Int.fract_nonneg x
  have hf1 := Int.fract_lt_one x
  split_ifs with h
  · have : Int.fract (x - α) = Int.fract x - α + 1 := by
      rw [Int.fract_eq_iff]
      refine ⟨by linarith, by linarith, ⌊x⌋ - 1, ?_⟩
      rw [Int.fract]; push_cast; ring
    rw [this]; ring
  · push_neg at h
    have : Int.fract (x - α) = Int.fract x - α := by
      rw [Int.fract_eq_iff]
      refine ⟨by linarith, by linarith, ⌊x⌋, ?_⟩
      rw [Int.fract]; ring
    rw [this]; ring

/-- **Vaaler's majorant/minorant for an interval** (real form). Paper: MR15 Lemma 1 / MU26
P1:L1, D1 Section 2 (P4). For `0 ≤ α ≤ 1`, `H ≥ 1`:
`|χ_α(x) - A(x)| ≤ B(x)` with `χ_α(x) = 1_{{x} < α}`, `A(x) = α + ψ*_H(x-α) - ψ*_H(x)`,
`B(x) = (K_H(x-α) + K_H(x))/(2H+2)`. -/
theorem vaaler_indicator (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1) (H : ℕ) (hH : 1 ≤ H) (x : ℝ) :
    |(if Int.fract x < α then 1 else 0 : ℝ) - (α + psiStar H (x - α) - psiStar H x)| ≤
      (fejer H (x - α) + fejer H x) / (2 * ((H : ℝ) + 1)) := by
  rw [indicator_eq α h0 h1 x, add_div]
  have e1 := vaaler_sawtooth H hH (x - α)
  have e2 := vaaler_sawtooth H hH x
  calc |α + psi (x - α) - psi x - (α + psiStar H (x - α) - psiStar H x)|
      = |(psi (x - α) - psiStar H (x - α)) - (psi x - psiStar H x)| := by ring_nf
    _ ≤ |psi (x - α) - psiStar H (x - α)| + |psi x - psiStar H x| := abs_sub _ _
    _ ≤ _ := add_le_add e1 e2

/-- Coefficients of `A_{α,H}`: `a_0 = α`, `a_h = c_h (e(-hα) - 1)` for `1 ≤ |h| ≤ H`. -/
noncomputable def coefA (α : ℝ) (H : ℕ) (h : ℤ) : ℂ :=
  if h ∈ Icc (-(H : ℤ)) H then (if h = 0 then (α : ℂ) else 0) + cS H h * (e (-(h * α)) - 1)
  else 0

/-- Coefficients of `B_{α,H}`: `b_h = (1 - |h|/(H+1)) (e(-hα) + 1) / (2H+2)` for `|h| ≤ H`. -/
noncomputable def coefB (α : ℝ) (H : ℕ) (h : ℤ) : ℂ :=
  if h ∈ Icc (-(H : ℤ)) H then cK H h * (e (-(h * α)) + 1) / ((2 * ((H : ℝ) + 1) : ℝ) : ℂ)
  else 0

lemma ee_eq_e (x : ℝ) : DigitSums.ee x = e x := by
  unfold DigitSums.ee e; congr 1; push_cast; ring

lemma e_shift (h : ℤ) (α x : ℝ) : e (-(h * α)) * e (h * x) = e (h * (x - α)) := by
  rw [← e_add]; congr 1; ring

lemma coefA_sum (α : ℝ) (H : ℕ) (x : ℝ) :
    ∑ h ∈ Icc (-(H : ℤ)) H, coefA α H h * DigitSums.ee (h * x) =
      ((α + psiStar H (x - α) - psiStar H x : ℝ) : ℂ) := by
  have h1 : ∀ h ∈ Icc (-(H : ℤ)) H, coefA α H h * DigitSums.ee (h * x) =
      (if h = 0 then (α : ℂ) else 0) + (cS H h * e (h * (x - α)) - cS H h * e (h * x)) := by
    intro h hh
    rw [coefA, if_pos hh, ee_eq_e, ← e_shift h α x]
    split_ifs with h0
    · subst h0; simp [DigitSums.ErdosTuran.e_zero]
    · ring
  rw [sum_congr rfl h1, sum_add_distrib, sum_sub_distrib, ← psiStar_exp, ← psiStar_exp,
    sum_ite_eq' (Icc (-(H : ℤ)) H) 0 (fun _ => (α : ℂ))]
  rw [if_pos (by simp)]
  push_cast; ring

lemma coefB_sum (α : ℝ) (H : ℕ) (x : ℝ) :
    ∑ h ∈ Icc (-(H : ℤ)) H, coefB α H h * DigitSums.ee (h * x) =
      (((fejer H (x - α) + fejer H x) / (2 * ((H : ℝ) + 1)) : ℝ) : ℂ) := by
  have h1 : ∀ h ∈ Icc (-(H : ℤ)) H, coefB α H h * DigitSums.ee (h * x) =
      (cK H h * e (h * (x - α)) + cK H h * e (h * x)) / ((2 * ((H : ℝ) + 1) : ℝ) : ℂ) := by
    intro h hh
    rw [coefB, if_pos hh, ee_eq_e, ← e_shift h α x]
    ring
  rw [sum_congr rfl h1, ← sum_div, sum_add_distrib, ← fejer_exp, ← fejer_exp]
  push_cast; ring

lemma norm_cS (H : ℕ) (h : ℤ) (hh : h ∈ Icc (-(H : ℤ)) H) (h0 : h ≠ 0) :
    ‖cS H h‖ = vb H (h.natAbs : ℝ) / 2 := by
  have hm := mem_Icc.1 hh
  have hv := vb_nonneg H h.natAbs (by omega) (by omega)
  have hv' : 0 ≤ vb H |(h : ℝ)| := by rw [← natAbs_real]; exact hv
  rw [cS, if_neg h0]
  split_ifs <;> simp [hv', abs_of_nonneg hv']

lemma norm_e_sub_one_le_two (y : ℝ) : ‖e y - 1‖ ≤ 2 := by
  calc ‖e y - 1‖ ≤ ‖e y‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = 2 := by rw [norm_e]; norm_num

/-- **`VaalerStrong`** — the strong (MU26 / MR15 (16)–(17)) form of Vaaler's theorem for the
indicator `χ_α(x) = 1_{{x} < α}` of an interval mod 1: for `0 ≤ α ≤ 1` and `H ≥ 1` there are
`a, b : ℤ → ℂ` supported on `|h| ≤ H` with `a_0 = α`, `b_0 = 1/(H+1)`,
`|a_h| ≤ min(α, 1/(π|h|))` (`h ≠ 0`), `|b_h| ≤ 1/(H+1)`, `|b_h| ≤ (1/(H+1))(1 - |h|/(H+1))`
(`|h| ≤ H`), `A = Σ a_h e(hx)` and `B = Σ b_h e(hx)` real-valued, and `|χ_α - A| ≤ B`.
(Blueprint `BLUEPRINT-USTAR.md` §3 proposes this with `α < 1`; here `α ≤ 1` is allowed and the
Fejér-shaped bound on `b_h` is added.) Source: J. D. Vaaler, Bull. AMS 12 (1985), Thm 18–19. -/
def VaalerStrong : Prop :=
  ∀ α : ℝ, 0 ≤ α → α ≤ 1 → ∀ H : ℕ, 1 ≤ H → ∃ a b : ℤ → ℂ,
    a 0 = α ∧ b 0 = 1 / ((H : ℝ) + 1) ∧
    (∀ h : ℤ, h ≠ 0 → ‖a h‖ ≤ min α (1 / (π * |(h : ℝ)|))) ∧
    (∀ h : ℤ, ‖b h‖ ≤ 1 / ((H : ℝ) + 1)) ∧
    (∀ h : ℤ, |h| ≤ H → ‖b h‖ ≤ 1 / ((H : ℝ) + 1) * (1 - |(h : ℝ)| / ((H : ℝ) + 1))) ∧
    (∀ h : ℤ, (H : ℤ) < |h| → a h = 0 ∧ b h = 0) ∧
    ∀ x : ℝ, (∑ h ∈ Icc (-(H : ℤ)) H, a h * DigitSums.ee (h * x)).im = 0 ∧
      (∑ h ∈ Icc (-(H : ℤ)) H, b h * DigitSums.ee (h * x)).im = 0 ∧
      ‖((if Int.fract x < α then 1 else 0 : ℝ) : ℂ) -
          ∑ h ∈ Icc (-(H : ℤ)) H, a h * DigitSums.ee (h * x)‖ ≤
        (∑ h ∈ Icc (-(H : ℤ)) H, b h * DigitSums.ee (h * x)).re

/-- `VaalerStrong` holds (Lean proof of Vaaler's theorem, no hypothesis). -/
theorem vaalerStrong : VaalerStrong := by
  intro α h0 h1 H hH
  have hN : (0 : ℝ) < (H : ℝ) + 1 := by positivity
  have hpi := pi_pos
  refine ⟨coefA α H, coefB α H, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [coefA, cS]
  · rw [coefB, if_pos (by simp)]
    simp only [cK, Int.natAbs_zero, Nat.cast_zero, zero_div, sub_zero, Complex.ofReal_one,
      one_mul, Int.cast_zero, zero_mul, neg_zero, DigitSums.ErdosTuran.e_zero]
    push_cast; field_simp; norm_num
  · intro h hne
    by_cases hh : h ∈ Icc (-(H : ℤ)) H
    · rw [coefA, if_pos hh, if_neg hne, zero_add, norm_mul, norm_cS H h hh hne]
      have hm := mem_Icc.1 hh
      have ha1 : 1 ≤ h.natAbs := by omega
      have hvb := vb_le H h.natAbs ha1 (by omega)
      have hvb0 := vb_nonneg H h.natAbs ha1 (by omega)
      rw [natAbs_real] at hvb hvb0 ⊢
      have habs : 0 < |(h : ℝ)| := by
        rw [abs_pos]; exact_mod_cast hne
      have hE1 : ‖e (-(h * α)) - 1‖ ≤ 2 * π * (|(h : ℝ)| * α) := by
        have := DigitSums.ErdosTuran.norm_e_sub_one_le (-(h * α))
        rwa [abs_neg, abs_mul, abs_of_nonneg h0] at this
      have hE2 := norm_e_sub_one_le_two (-(h * α))
      have hnn : 0 ≤ ‖e (-(h * α)) - 1‖ := norm_nonneg _
      have hb2 : vb H |(h : ℝ)| / 2 ≤ 1 / (π * |(h : ℝ)|) / 2 := by linarith
      apply le_min
      · calc vb H |(h : ℝ)| / 2 * ‖e (-(h * α)) - 1‖
            ≤ 1 / (π * |(h : ℝ)|) / 2 * (2 * π * (|(h : ℝ)| * α)) :=
              mul_le_mul hb2 hE1 hnn (by positivity)
          _ = α := by field_simp
      · calc vb H |(h : ℝ)| / 2 * ‖e (-(h * α)) - 1‖
            ≤ 1 / (π * |(h : ℝ)|) / 2 * 2 := mul_le_mul hb2 hE2 hnn (by positivity)
          _ = 1 / (π * |(h : ℝ)|) := by ring
    · rw [coefA, if_neg hh, norm_zero]
      apply le_min h0
      have : 0 < |(h : ℝ)| := by rw [abs_pos]; exact_mod_cast hne
      positivity
  · intro h
    by_cases hh : h ∈ Icc (-(H : ℤ)) H
    · rw [coefB, if_pos hh, norm_div, norm_mul, Complex.norm_real, cK, Complex.norm_real]
      have hm := mem_Icc.1 hh
      have hle : (h.natAbs : ℝ) ≤ H := by exact_mod_cast (by omega : h.natAbs ≤ H)
      have hw0 : 0 ≤ 1 - (h.natAbs : ℝ) / ((H : ℝ) + 1) := by
        rw [sub_nonneg, div_le_one hN]; linarith
      have hw1 : 1 - (h.natAbs : ℝ) / ((H : ℝ) + 1) ≤ 1 := by
        have : 0 ≤ (h.natAbs : ℝ) / ((H : ℝ) + 1) := by positivity
        linarith
      have hE : ‖e (-(h * α)) + 1‖ ≤ 2 := by
        calc _ ≤ ‖e (-(h * α))‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
          _ = 2 := by rw [norm_e]; norm_num
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hw0, abs_of_pos (by positivity)]
      rw [div_le_div_iff₀ (by positivity) hN]
      have := mul_le_mul hw1 hE (norm_nonneg _) zero_le_one
      nlinarith
    · rw [coefB, if_neg hh, norm_zero]; positivity
  · intro h hh
    have hmem : h ∈ Icc (-(H : ℤ)) H := by rw [mem_Icc]; constructor <;> cases abs_le.1 hh <;> omega
    rw [coefB, if_pos hmem, norm_div, norm_mul, Complex.norm_real, cK, Complex.norm_real]
    have hm := mem_Icc.1 hmem
    have hle : (h.natAbs : ℝ) ≤ H := by exact_mod_cast (by omega : h.natAbs ≤ H)
    have hw0 : 0 ≤ 1 - (h.natAbs : ℝ) / ((H : ℝ) + 1) := by
      rw [sub_nonneg, div_le_one hN]; linarith
    have hE : ‖e (-(h * α)) + 1‖ ≤ 2 := by
      calc _ ≤ ‖e (-(h * α))‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
        _ = 2 := by rw [norm_e]; norm_num
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hw0, abs_of_pos (by positivity),
      natAbs_real]
    rw [natAbs_real] at hw0
    rw [div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left hE hw0
    have e1 : 1 / ((H : ℝ) + 1) * (1 - |(h : ℝ)| / ((H : ℝ) + 1)) * (2 * ((H : ℝ) + 1)) =
        (1 - |(h : ℝ)| / ((H : ℝ) + 1)) * 2 := by field_simp
    rw [e1]; linarith
  · intro h hh
    have hn : h ∉ Icc (-(H : ℤ)) H := by
      rw [mem_Icc]; intro ⟨a1, a2⟩
      have : |h| ≤ H := abs_le.2 ⟨a1, a2⟩
      omega
    exact ⟨by rw [coefA, if_neg hn], by rw [coefB, if_neg hn]⟩
  · intro x
    rw [coefA_sum, coefB_sum, Complex.ofReal_im, Complex.ofReal_im, Complex.ofReal_re]
    refine ⟨rfl, rfl, ?_⟩
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact vaaler_indicator α h0 h1 H hH x

/-! ## D1's Vaaler input `P4` -/

/-- `P4` with the coefficient bound on `b_h` restricted to `|h| ≤ H` (the paper's intent:
`B_{α,H}` has degree `H`). Otherwise word for word `D1Wiring.P4`. -/
def P4fix : Prop :=
  ∀ α : ℝ, 0 ≤ α → α ≤ 1 → ∀ H : ℕ, 1 ≤ H → ∃ ah bh : ℤ → ℂ,
    ah 0 = α ∧ (∀ h : ℤ, h ≠ 0 → ‖ah h‖ ≤ 1 / (π * |(h : ℝ)|)) ∧
    (∀ h : ℤ, |h| ≤ H → ‖bh h‖ ≤ 1 / ((H : ℝ) + 1) * (1 - |(h : ℝ)| / ((H : ℝ) + 1))) ∧
    ∀ x : ℝ, (∑ h ∈ Icc (-(H : ℤ)) H, bh h * DigitSums.ee (h * x)).im = 0 ∧
      ‖((if Int.fract x < α then 1 else 0 : ℝ) : ℂ) -
          ∑ h ∈ Icc (-(H : ℤ)) H, ah h * DigitSums.ee (h * x)‖ ≤
        (∑ h ∈ Icc (-(H : ℤ)) H, bh h * DigitSums.ee (h * x)).re

theorem P4fix_of_vaalerStrong (hV : VaalerStrong) : P4fix := by
  intro α h0 h1 H hH
  obtain ⟨a, b, ha0, -, ha, -, hb, -, hx⟩ := hV α h0 h1 H hH
  refine ⟨a, b, ha0, fun h hh => (ha h hh).trans (min_le_right _ _), hb, fun x => ?_⟩
  obtain ⟨-, h2, h3⟩ := hx x
  exact ⟨h2, h3⟩

/-- D1's Vaaler input, corrected, is a theorem. -/
theorem P4fix_holds : P4fix := P4fix_of_vaalerStrong vaalerStrong

/-- `D1Wiring.P4` (corrected 29 Nov to bound `b_h` only for `|h| ≤ H`) is `P4fix`, hence a theorem. -/
theorem P4_holds : DigitSums.D1Wiring.P4 := P4fix_holds

/-! ## Vaaler's coefficient function `Ψ` and the exponential coefficients of `ψ*_H` -/

/-- Vaaler's `Ψ(u) = πu(1-u) cot(πu) + u`. -/
noncomputable def Psi (u : ℝ) : ℝ := π * u * (1 - u) * cot (π * u) + u

lemma vb_eq_Psi (H : ℕ) {t : ℝ} (ht : t ≠ 0) :
    vb H t = Psi (t / ((H : ℝ) + 1)) / (π * t) := by
  have hN : (H : ℝ) + 1 ≠ 0 := by positivity
  have hpi : π ≠ 0 := pi_ne_zero
  unfold vb Psi
  rw [show π * (t / ((H : ℝ) + 1)) = π * t / ((H : ℝ) + 1) by ring]
  field_simp
  try ring

/-- `0 ≤ Ψ(h/(H+1)) ≤ 1` for `1 ≤ h ≤ H`. -/
lemma Psi_mem (H h : ℕ) (h1 : 1 ≤ h) (h2 : h ≤ H) :
    0 ≤ Psi ((h : ℝ) / ((H : ℝ) + 1)) ∧ Psi ((h : ℝ) / ((H : ℝ) + 1)) ≤ 1 := by
  have hh : (0 : ℝ) < h := by exact_mod_cast h1
  have hpi := pi_pos
  have e := vb_eq_Psi H hh.ne'
  have a := vb_nonneg H h h1 h2
  have b := vb_le H h h1 h2
  rw [e] at a b
  have hp : 0 < π * h := by positivity
  constructor
  · exact (div_nonneg_iff.1 a).elim (fun x => x.1) (fun x => by linarith [x.2])
  · rw [div_le_div_iff_of_pos_right hp] at b; exact b

/-- The exponential coefficients of `ψ*_H` are Vaaler's: `c_h = -Ψ(|h|/(H+1)) / (2πih)`. -/
lemma cS_eq (H : ℕ) (h : ℤ) (h0 : h ≠ 0) :
    cS H h = -(Psi ((h.natAbs : ℝ) / ((H : ℝ) + 1)) : ℂ) / (2 * π * Complex.I * h) := by
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  have hh : (h : ℂ) ≠ 0 := by exact_mod_cast h0
  have ha : ((h.natAbs : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Int.natAbs_ne_zero.2 h0
  rw [cS, if_neg h0, vb_eq_Psi H ha]
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  split_ifs with hpos
  · have : ((h.natAbs : ℕ) : ℂ) = (h : ℂ) := by
      rw [Nat.cast_natAbs, abs_of_pos hpos]
    push_cast; rw [this]
    field_simp
    rw [Complex.I_sq]; ring
  · have : ((h.natAbs : ℕ) : ℂ) = -(h : ℂ) := by
      rw [Nat.cast_natAbs, abs_of_neg (by omega)]; push_cast; ring
    push_cast; rw [this]
    field_simp
    rw [Complex.I_sq]; ring

/-- `|c_h| ≤ 1/(2π|h|)` for `1 ≤ |h| ≤ H`. -/
theorem psiStar_coeff_bound (H : ℕ) (h : ℤ) (hh : h ∈ Icc (-(H : ℤ)) H) (h0 : h ≠ 0) :
    ‖cS H h‖ ≤ 1 / (2 * π * |(h : ℝ)|) := by
  rw [norm_cS H h hh h0]
  have hm := mem_Icc.1 hh
  have := vb_le H h.natAbs (by omega) (by omega)
  rw [natAbs_real] at this ⊢
  have e : 1 / (2 * π * |(h : ℝ)|) = 1 / (π * |(h : ℝ)|) / 2 := by ring
  rw [e]; linarith

end DigitSums.Vaaler

#print axioms DigitSums.Vaaler.tp_zeros_card
#print axioms DigitSums.Vaaler.core_nonneg
#print axioms DigitSums.Vaaler.mt_nonneg
#print axioms DigitSums.Vaaler.vaaler_sawtooth
#print axioms DigitSums.Vaaler.cS_eq
#print axioms DigitSums.Vaaler.psiStar_coeff_bound
#print axioms DigitSums.Vaaler.vaaler_indicator
#print axioms DigitSums.Vaaler.vaalerStrong
#print axioms DigitSums.Vaaler.P4_holds
#print axioms DigitSums.Vaaler.P4fix_holds
