import DigitSums.FewRunsTransfer

/-!
# Paper III, Section 9 (Theorem R): the model `V`, Taylor's bound, and Lemma `lem:moments2`

Paper: `papers/paper-III-every-n/prime_plus_integer_every_n.tex`, Sections `sec:fr-transfer` and
`sec:fr-moments`.

* `sum_odd_prod`: under `V` (uniform on the odd residues modulo `2^{m+1}`), the binary digits at
  positions `1, …, m` are independent and uniform: `Σ_{w < 2^m} Π_{j ∈ S} f_j(ε_j(2w+1)) =
  2^{m - |S|} Π_{j ∈ S} (f_j(0) + f_j(1))` for `S ⊆ {1, …, m}`.
* `taylor_cexp`: `|e^{it} - Σ_{k<n} (it)^k/k!| ≤ |t|^n/n!` for real `t` (Mathlib's bound carries
  a factor `e^{|t|}`); proved by the fencing theorem on `[0, |t|]`, by induction on `n`.
* `hasExp_Y`: `Y′ = Σ_{j ∈ I} (ε_j - 1/2)` has Fourier norm `≤ |I| (λ₀ + 2)` modulo `2^{λ₀}`.
* `EV_model`: `E[P(V) e(θ Y′(V))] = E P(V) · cos(πθ)^{|I|}` for `P` a product of single-digit
  functions on positions disjoint from `I`.
* `EVr_Y_pow`: `E Y′(V)^{2K} ≤ 2 (2K)! t^{-2K} cosh(t/2)^{|I|}` (the cosh moment bound, as in the paper).
* `moments`: **Lemma `lem:moments2`**. As in the paper, the digits are expanded exactly and the
  moment is bounded through `cosh`; the Lean digit norm is `λ₀ + 2` (`hasExp_bit`: `j + 2`, plus
  `1/2`) instead of the paper's `j + 1 ≤ λ₀`, so `Z` here is `2π|θ| |I| (λ₀ + 2)` against the
  paper's `2πℓ′η₁λ₀`.
  In the paper `P_ϖ` includes position `0`; here the weight lives on positions `≥ 1` (the
  oddness bit is split off when the lemma is applied).
-/

namespace DigitSums

open Finset Real ArithmeticFunction Complex
open scoped Nat

/-! ### Independence of the digits under `V` -/

theorem sum_odd_prod {R : Type*} [CommSemiring R] (f : ℕ → ℕ → R) :
    ∀ (m : ℕ) (S : Finset ℕ), S ⊆ Ico 1 (m + 1) →
      ∑ w ∈ range (2 ^ m), ∏ j ∈ S, f j (bit (2 * w + 1) j) =
        2 ^ (m - S.card) * ∏ j ∈ S, (f j 0 + f j 1) := by
  intro m
  induction m with
  | zero =>
    intro S hS
    have : S = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro j hj
      have := hS hj
      simp at this
    subst this; simp
  | succ m ih =>
    intro S hS
    have hlow : ∀ w < 2 ^ m, 2 * w + 1 < 2 ^ (m + 1) := fun w hw => by rw [pow_succ]; omega
    have hb_lo : ∀ w < 2 ^ m, ∀ j < m + 1, bit (2 * (2 ^ m + w) + 1) j = bit (2 * w + 1) j := by
      intro w _ j hj
      rw [show 2 * (2 ^ m + w) + 1 = (2 * w + 1) + 2 ^ (m + 1) * 1 by rw [pow_succ]; ring,
        bit_add_mul_lt hj]
    have hb_top0 : ∀ w < 2 ^ m, bit (2 * w + 1) (m + 1) = 0 := by
      intro w hw
      have := bit_add_mul_ge (r := 2 * w + 1) (q := 0) (hlow w hw) (le_refl (m + 1))
      simpa [bit] using this
    have hb_top1 : ∀ w < 2 ^ m, bit (2 * (2 ^ m + w) + 1) (m + 1) = 1 := by
      intro w hw
      rw [show 2 * (2 ^ m + w) + 1 = (2 * w + 1) + 2 ^ (m + 1) * 1 by rw [pow_succ]; ring,
        bit_add_mul_ge (hlow w hw) (le_refl (m + 1))]
      simp [bit]
    rw [show 2 ^ (m + 1) = 2 ^ m + 2 ^ m by rw [pow_succ]; ring, sum_range_add, ← sum_add_distrib]
    by_cases hm : m + 1 ∈ S
    · set S' := S.erase (m + 1) with hS'
      have hS'sub : S' ⊆ Ico 1 (m + 1) := by
        intro j hj
        rw [hS', mem_erase] at hj
        have := hS hj.2
        rw [mem_Ico] at this ⊢; omega
      have hcard : S'.card + 1 = S.card := card_erase_add_one hm
      have hterm : ∀ w ∈ range (2 ^ m), ∏ j ∈ S, f j (bit (2 * w + 1) j) +
          ∏ j ∈ S, f j (bit (2 * (2 ^ m + w) + 1) j) =
          (f (m + 1) 0 + f (m + 1) 1) * ∏ j ∈ S', f j (bit (2 * w + 1) j) := by
        intro w hw
        rw [mem_range] at hw
        rw [← mul_prod_erase S _ hm, ← mul_prod_erase S _ hm, ← hS', hb_top0 w hw,
          hb_top1 w hw]
        have : ∏ j ∈ S', f j (bit (2 * (2 ^ m + w) + 1) j) = ∏ j ∈ S', f j (bit (2 * w + 1) j) := by
          refine prod_congr rfl fun j hj => ?_
          have := hS'sub hj
          rw [mem_Ico] at this
          rw [hb_lo w hw j (by omega)]
        rw [this]; ring
      rw [sum_congr rfl hterm, ← mul_sum, ih S' hS'sub, ← mul_prod_erase S _ hm, ← hS']
      rw [show m + 1 - S.card = m - S'.card by omega]
      ring
    · have hSsub : S ⊆ Ico 1 (m + 1) := by
        intro j hj
        have := hS hj
        rw [mem_Ico] at this ⊢
        have : j ≠ m + 1 := fun h => hm (h ▸ hj)
        omega
      have hterm : ∀ w ∈ range (2 ^ m), ∏ j ∈ S, f j (bit (2 * w + 1) j) +
          ∏ j ∈ S, f j (bit (2 * (2 ^ m + w) + 1) j) = 2 * ∏ j ∈ S, f j (bit (2 * w + 1) j) := by
        intro w hw
        rw [mem_range] at hw
        have : ∏ j ∈ S, f j (bit (2 * (2 ^ m + w) + 1) j) = ∏ j ∈ S, f j (bit (2 * w + 1) j) := by
          refine prod_congr rfl fun j hj => ?_
          have := hSsub hj
          rw [mem_Ico] at this
          rw [hb_lo w hw j (by omega)]
        rw [this]; ring
      have hcard : S.card ≤ m := by
        have := card_le_card hSsub
        simpa using this
      rw [sum_congr rfl hterm, ← mul_sum, ih S hSsub, show m + 1 - S.card = (m - S.card) + 1 by
        omega, pow_succ]
      ring

/-! ### Taylor's bound for `e^{it}` -/

/-- `e^{it} - Σ_{k<n} (it)^k/k!`. -/
noncomputable def taylorRem (n : ℕ) (t : ℝ) : ℂ :=
  Complex.exp (I * t) - ∑ k ∈ range n, (I * t) ^ k / (k ! : ℂ)

theorem hasDerivAt_taylorRem (n : ℕ) (t : ℝ) :
    HasDerivAt (taylorRem (n + 1)) (I * taylorRem n t) t := by
  have hlin : HasDerivAt (fun s : ℝ => I * (s : ℂ)) (I * 1) t :=
    ((hasDerivAt_id t).ofReal_comp).const_mul I
  have hexp := hlin.cexp
  have hpoly : ∀ k ∈ range (n + 1), HasDerivAt (fun s : ℝ => (I * (s : ℂ)) ^ k / (k ! : ℂ))
      ((k : ℂ) * (I * t) ^ (k - 1) * (I * 1) / (k ! : ℂ)) t := fun k _ =>
    (hlin.pow k).div_const _
  have hsum := HasDerivAt.sum hpoly
  have h := hexp.sub hsum
  unfold taylorRem
  convert h using 1
  · ext s; simp
  · rw [sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, zero_div, add_zero, mul_one]
    rw [mul_sub, mul_sum]
    congr 1
    · ring
    · refine sum_congr rfl fun k _ => ?_
      rw [Nat.add_sub_cancel, Nat.factorial_succ]
      push_cast
      have hk : (k ! : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
      have hk1 : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
      field_simp

theorem taylorRem_zero (t : ℝ) : taylorRem 0 t = Complex.exp (I * t) := by simp [taylorRem]

theorem taylorRem_at_zero (n : ℕ) : taylorRem (n + 1) 0 = 0 := by
  unfold taylorRem
  rw [sum_range_succ']
  simp

theorem norm_taylorRem_nonneg_t : ∀ n : ℕ, ∀ t : ℝ, 0 ≤ t → ‖taylorRem n t‖ ≤ t ^ n / n ! := by
  intro n
  induction n with
  | zero =>
    intro t _
    rw [taylorRem_zero, show I * (t : ℂ) = (t : ℂ) * I by ring, Complex.norm_exp_ofReal_mul_I]
    simp
  | succ n ih =>
    intro t ht
    have hcont : Continuous (taylorRem (n + 1)) :=
      continuous_iff_continuousAt.2 fun s => (hasDerivAt_taylorRem n s).continuousAt
    have hB : ∀ s, HasDerivAt (fun s : ℝ => s ^ (n + 1) / ((n + 1) ! : ℝ)) (s ^ n / n !) s := by
      intro s
      have := ((hasDerivAt_pow (n + 1) s).div_const ((n + 1) ! : ℝ))
      convert this using 1
      rw [Nat.factorial_succ]
      push_cast
      have hk : (n ! : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
      field_simp
    have := image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := t)
      (f := taylorRem (n + 1)) (f' := fun s => I * taylorRem n s)
      hcont.continuousOn (fun s _ => (hasDerivAt_taylorRem n s).hasDerivWithinAt)
      (B := fun s => s ^ (n + 1) / ((n + 1) ! : ℝ)) (B' := fun s => s ^ n / n !)
      (by rw [taylorRem_at_zero]; simp) hB
      (fun s hs => by
        rw [norm_mul, Complex.norm_I, one_mul]
        exact ih s hs.1)
    exact this ⟨ht, le_refl t⟩

theorem taylorRem_neg (n : ℕ) (t : ℝ) : taylorRem n (-t) = starRingEnd ℂ (taylorRem n t) := by
  unfold taylorRem
  rw [map_sub, map_sum, ← Complex.exp_conj]
  congr 1
  · congr 1; simp [Complex.conj_ofReal]
  · refine sum_congr rfl fun k _ => ?_
    rw [map_div₀, map_pow, map_mul, Complex.conj_I, Complex.conj_ofReal, map_natCast]
    push_cast; ring

/-- **Taylor's bound**: `|e^{it} - Σ_{k<n} (it)^k/k!| ≤ |t|^n/n!`. -/
theorem taylor_cexp (n : ℕ) (t : ℝ) : ‖taylorRem n t‖ ≤ |t| ^ n / n ! := by
  rcases le_or_gt 0 t with ht | ht
  · rw [abs_of_nonneg ht]; exact norm_taylorRem_nonneg_t n t ht
  · have := norm_taylorRem_nonneg_t n (-t) (by linarith)
    rw [taylorRem_neg, Complex.norm_conj] at this
    rwa [abs_of_neg ht]

/-! ### More expansions -/

theorem HasExp.sum {N : ℕ} (hN : 0 < N) {ι : Type*} (S : Finset ι) (F : ι → ℕ → ℂ) (M : ι → ℝ)
    (h : ∀ i ∈ S, HasExp N (F i) (M i)) :
    HasExp N (fun u => ∑ i ∈ S, F i u) (∑ i ∈ S, M i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (HasExp.const hN 0)
  | insert a S ha ih =>
    simp_rw [sum_insert ha]
    exact (h a (mem_insert_self a S)).add (ih fun i hi => h i (mem_insert_of_mem hi))

theorem HasExp.pow {N : ℕ} (hN : 0 < N) {F : ℕ → ℂ} {M : ℝ} (h : HasExp N F M) :
    ∀ k : ℕ, HasExp N (fun u => F u ^ k) (M ^ k)
  | 0 => by simpa using HasExp.const hN 1
  | k + 1 => by
    simp_rw [pow_succ]
    exact (h.pow hN k).mul hN h

/-- `Y′(u) = Σ_{j ∈ I} (ε_j(u) - 1/2)` has an expansion modulo `2^{λ₀}` of norm `|I| (λ₀ + 2)`. -/
theorem hasExp_Y {lam0 : ℕ} {I : Finset ℕ} (hI : I ⊆ Ico 1 lam0) :
    HasExp (2 ^ lam0) (fun u => ∑ j ∈ I, ((bit u j : ℂ) - 1 / 2)) (I.card * (lam0 + 2)) := by
  have hN : 0 < 2 ^ lam0 := by positivity
  have h1 : ∀ j ∈ I, HasExp (2 ^ lam0) (fun u => (bit u j : ℂ) - 1 / 2) ((j + 2) + 1 / 2) := by
    intro j hj
    have hjl : j + 1 ≤ lam0 := by have := hI hj; rw [mem_Ico] at this; omega
    have := ((hasExp_bit j).lift_pow hjl).add (HasExp.const hN (-1 / 2 : ℂ))
    refine (this.congr fun u => by push_cast; ring).mono (le_of_eq ?_)
    rw [show ‖(-1 / 2 : ℂ)‖ = 1 / 2 by rw [norm_div, norm_neg, norm_one]; norm_num]
  refine (HasExp.sum hN I _ _ h1).mono ?_
  calc ∑ j ∈ I, ((j : ℝ) + 2 + 1 / 2) ≤ ∑ j ∈ I, ((lam0 : ℝ) + 2) := by
        apply sum_le_sum; intro j hj
        have := hI hj; rw [mem_Ico] at this
        have : (j : ℝ) + 1 ≤ lam0 := by exact_mod_cast (by omega : j + 1 ≤ lam0)
        linarith
    _ = I.card * (lam0 + 2) := by rw [sum_const, nsmul_eq_mul]

/-! ### Expectations under `V` -/

/-- The expectation of a real function under `V`. -/
noncomputable def EVr (lam0 : ℕ) (g : ℕ → ℝ) : ℝ :=
  (1 / 2 ^ (lam0 - 1) : ℝ) * ∑ w ∈ range (2 ^ (lam0 - 1)), g (2 * w + 1)

theorem EV_ofReal (lam0 : ℕ) (g : ℕ → ℝ) : EV lam0 (fun u => (g u : ℂ)) = (EVr lam0 g : ℂ) := by
  unfold EV EVr; push_cast; rfl

theorem EVr_mono {lam0 : ℕ} {f g : ℕ → ℝ} (h : ∀ u, f u ≤ g u) : EVr lam0 f ≤ EVr lam0 g := by
  unfold EVr
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun w _ => h _) (by positivity)

theorem EVr_add (lam0 : ℕ) (f g : ℕ → ℝ) :
    EVr lam0 (fun u => f u + g u) = EVr lam0 f + EVr lam0 g := by
  unfold EVr; rw [sum_add_distrib]; ring

theorem EVr_mul_const (lam0 : ℕ) (c : ℝ) (f : ℕ → ℝ) :
    EVr lam0 (fun u => c * f u) = c * EVr lam0 f := by
  unfold EVr; rw [← mul_sum]; ring

theorem norm_EV_le (lam0 : ℕ) (F : ℕ → ℂ) : ‖EV lam0 F‖ ≤ EVr lam0 (fun u => ‖F u‖) := by
  unfold EV EVr
  rw [norm_mul]
  have : ‖(1 / 2 ^ (lam0 - 1) : ℂ)‖ = 1 / 2 ^ (lam0 - 1) := by
    rw [norm_div, norm_one, norm_pow]; norm_num
  rw [this]
  exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)

theorem EV_prod {lam0 : ℕ} (hlam : 1 ≤ lam0) {S : Finset ℕ} (hS : S ⊆ Ico 1 lam0)
    (f : ℕ → ℕ → ℂ) :
    EV lam0 (fun u => ∏ j ∈ S, f j (bit u j)) = ∏ j ∈ S, ((f j 0 + f j 1) / 2) := by
  unfold EV
  have hS' : S ⊆ Ico 1 (lam0 - 1 + 1) := by rwa [Nat.sub_add_cancel hlam]
  rw [sum_odd_prod f (lam0 - 1) S hS']
  have hcard : S.card ≤ lam0 - 1 := by have := card_le_card hS'; simpa using this
  rw [prod_div_distrib, prod_const,
    show (2 : ℂ) ^ (lam0 - 1) = 2 ^ (lam0 - 1 - S.card) * 2 ^ S.card by
      rw [← pow_add, Nat.sub_add_cancel hcard]]
  field_simp

theorem EVr_prod {lam0 : ℕ} (hlam : 1 ≤ lam0) {S : Finset ℕ} (hS : S ⊆ Ico 1 lam0)
    (f : ℕ → ℕ → ℝ) :
    EVr lam0 (fun u => ∏ j ∈ S, f j (bit u j)) = ∏ j ∈ S, ((f j 0 + f j 1) / 2) := by
  unfold EVr
  have hS' : S ⊆ Ico 1 (lam0 - 1 + 1) := by rwa [Nat.sub_add_cancel hlam]
  rw [sum_odd_prod f (lam0 - 1) S hS']
  have hcard : S.card ≤ lam0 - 1 := by have := card_le_card hS'; simpa using this
  rw [prod_div_distrib, prod_const,
    show (2 : ℝ) ^ (lam0 - 1) = 2 ^ (lam0 - 1 - S.card) * 2 ^ S.card by
      rw [← pow_add, Nat.sub_add_cancel hcard]]
  field_simp

theorem ee_half_sum (θ : ℝ) :
    (ee (θ * ((0 : ℕ) - 1 / 2)) + ee (θ * ((1 : ℕ) - 1 / 2))) / 2 = (Real.cos (Real.pi * θ) : ℂ) := by
  rw [Complex.ofReal_cos, ee, ee, div_eq_iff two_ne_zero, mul_comm (Complex.cos _) 2,
    Complex.two_cos, add_comm]
  push_cast
  congr 1 <;> congr 1 <;> ring

/-- **The model value**: `E[P(V) e(θ Y′(V))] = E P(V) · cos(πθ)^{|I|}` when `P` is a product over
positions disjoint from `I`. -/
theorem EV_model {lam0 : ℕ} (hlam : 1 ≤ lam0) {I SP : Finset ℕ} (hI : I ⊆ Ico 1 lam0)
    (hSP : SP ⊆ Ico 1 lam0) (hdisj : Disjoint SP I) (p : ℕ → ℕ → ℝ) (θ : ℝ) :
    EV lam0 (fun u => ((∏ j ∈ SP, p j (bit u j) : ℝ) : ℂ) *
        ee (θ * ∑ j ∈ I, ((bit u j : ℝ) - 1 / 2))) =
      (EVr lam0 (fun u => ∏ j ∈ SP, p j (bit u j)) : ℂ) * (Real.cos (Real.pi * θ) : ℂ) ^ I.card := by
  classical
  set g : ℕ → ℕ → ℂ := fun j b => if j ∈ SP then (p j b : ℂ) else ee (θ * ((b : ℝ) - 1 / 2))
    with hg
  have hfun : (fun u => ((∏ j ∈ SP, p j (bit u j) : ℝ) : ℂ) *
      ee (θ * ∑ j ∈ I, ((bit u j : ℝ) - 1 / 2))) = fun u => ∏ j ∈ SP ∪ I, g j (bit u j) := by
    funext u
    rw [prod_union hdisj, Complex.ofReal_prod, mul_sum, ee_sum]
    congr 1
    · refine prod_congr rfl fun j hj => ?_
      rw [hg]; dsimp only; rw [if_pos hj]
    · refine prod_congr rfl fun j hj => ?_
      rw [hg]; dsimp only; rw [if_neg (disjoint_right.1 hdisj hj)]
  rw [hfun, EV_prod hlam (union_subset hSP hI), prod_union hdisj, EVr_prod hlam hSP,
    Complex.ofReal_prod]
  congr 1
  · refine prod_congr rfl fun j hj => ?_
    rw [hg]; dsimp only; rw [if_pos hj, if_pos hj]; push_cast; ring
  · rw [← ee_half_sum θ, ← prod_const]
    refine prod_congr rfl fun j hj => ?_
    rw [hg]; dsimp only; rw [if_neg (disjoint_right.1 hdisj hj), if_neg (disjoint_right.1 hdisj hj)]

theorem EVr_exp_Y {lam0 : ℕ} (hlam : 1 ≤ lam0) {I : Finset ℕ} (hI : I ⊆ Ico 1 lam0) (t : ℝ) :
    EVr lam0 (fun u => Real.exp (t * ∑ j ∈ I, ((bit u j : ℝ) - 1 / 2))) =
      Real.cosh (t / 2) ^ I.card := by
  have hfun : (fun u => Real.exp (t * ∑ j ∈ I, ((bit u j : ℝ) - 1 / 2))) =
      fun u => ∏ j ∈ I, (fun (_ : ℕ) (b : ℕ) => Real.exp (t * ((b : ℝ) - 1 / 2))) j (bit u j) := by
    funext u; rw [mul_sum, Real.exp_sum]
  rw [hfun, EVr_prod hlam hI (fun (_ : ℕ) (b : ℕ) => Real.exp (t * ((b : ℝ) - 1 / 2))),
    ← prod_const]
  refine prod_congr rfl fun j _ => ?_
  rw [Real.cosh_eq]
  push_cast
  rw [add_comm]
  congr 3 <;> ring

theorem pow_le_exp_add (y t : ℝ) (ht : 0 < t) (K : ℕ) :
    y ^ (2 * K) ≤ (2 * K)! / t ^ (2 * K) * (Real.exp (t * y) + Real.exp (-(t * y))) := by
  have h1 := Real.pow_div_factorial_le_exp (x := t * |y|) (by positivity) (2 * K)
  have h2 : Real.exp (t * |y|) ≤ Real.exp (t * y) + Real.exp (-(t * y)) := by
    rcases le_or_gt 0 y with hy | hy
    · rw [abs_of_nonneg hy]; linarith [Real.exp_pos (-(t * y))]
    · rw [abs_of_neg hy, mul_neg]; linarith [Real.exp_pos (t * y)]
  have hy2 : y ^ (2 * K) = |y| ^ (2 * K) := by rw [pow_mul, pow_mul, sq_abs]
  have hf : (0 : ℝ) < (2 * K)! := by exact_mod_cast Nat.factorial_pos _
  have htp : 0 < t ^ (2 * K) := by positivity
  rw [mul_pow] at h1
  rw [hy2, div_mul_eq_mul_div, le_div_iff₀ htp]
  rw [div_le_iff₀ hf] at h1
  nlinarith

/-- **The `2K`-th moment of `Y′` under `V`**: `E Y′(V)^{2K} ≤ 2 (2K)! t^{-2K} cosh(t/2)^{|I|}`. -/
theorem EVr_Y_pow {lam0 : ℕ} (hlam : 1 ≤ lam0) {I : Finset ℕ} (hI : I ⊆ Ico 1 lam0) {t : ℝ}
    (ht : 0 < t) (K : ℕ) :
    EVr lam0 (fun u => (∑ j ∈ I, ((bit u j : ℝ) - 1 / 2)) ^ (2 * K)) ≤
      2 * ((2 * K)! / t ^ (2 * K)) * Real.cosh (t / 2) ^ I.card := by
  set Y : ℕ → ℝ := fun u => ∑ j ∈ I, ((bit u j : ℝ) - 1 / 2) with hY
  calc EVr lam0 (fun u => Y u ^ (2 * K))
      ≤ EVr lam0 (fun u => (2 * K)! / t ^ (2 * K) * (Real.exp (t * Y u) + Real.exp (-t * Y u))) :=
        EVr_mono fun u => by rw [neg_mul]; exact pow_le_exp_add (Y u) t ht K
    _ = (2 * K)! / t ^ (2 * K) * (EVr lam0 (fun u => Real.exp (t * Y u)) +
          EVr lam0 (fun u => Real.exp (-t * Y u))) := by
        rw [EVr_mul_const, EVr_add]
    _ = 2 * ((2 * K)! / t ^ (2 * K)) * Real.cosh (t / 2) ^ I.card := by
        rw [hY, EVr_exp_Y hlam hI, EVr_exp_Y hlam hI, show -t / 2 = -(t / 2) by ring,
          Real.cosh_neg]
        ring

theorem EV_add (lam0 : ℕ) (F G : ℕ → ℂ) : EV lam0 (fun u => F u + G u) = EV lam0 F + EV lam0 G := by
  unfold EV; rw [sum_add_distrib]; ring

theorem psiJ_nonneg (y x : ℕ) : 0 ≤ psiJ y x := sum_nonneg fun _ _ => vonMangoldt_nonneg

/-- **Lemma `lem:moments2`**. Let
`T` be the transfer property of `lem:transfer2` for the interval `J` with the bound `B`; let
`Y′ = Σ_{j ∈ I} (ε_j - 1/2)` and `P = Π_{j ∈ S_P} p_j(ε_j)` with `0 ≤ p_j ≤ 1`, `I, S_P ⊆ [1, λ₀)`
disjoint, and `P` of Fourier norm `M_P`. Then for real `θ`, `t > 0` and `K ∈ ℕ`,
`|Σ_{u ∈ J} Λ(u) P(u) e(θ Y′(u)) - ψ(J) E P(V) cos(πθ)^{|I|}|` is at most
`M_P Σ_{k<2K} (2π|θ|A)^k/k! · B + M_P (2π|θ|A)^{2K}/(2K)! · B + 4 ψ(J) (2π|θ|/t)^{2K} cosh(t/2)^{|I|}`,
`A = |I| (λ₀ + 2)`. -/
theorem moments {lam0 : ℕ} (hlam : 1 ≤ lam0) {y x : ℕ} {B : ℝ}
    (hT : ∀ (F : ℕ → ℂ) (M : ℝ), HasExp (2 ^ lam0) F M →
      ‖∑ u ∈ Ioc y x, (Λ u : ℂ) * F u - (psiJ y x : ℂ) * EV lam0 F‖ ≤ M * B)
    (hB : 0 ≤ B) {I SP : Finset ℕ} (hI : I ⊆ Ico 1 lam0) (hSP : SP ⊆ Ico 1 lam0)
    (hdisj : Disjoint SP I) (p : ℕ → ℕ → ℝ) (hp0 : ∀ j b, 0 ≤ p j b) (hp1 : ∀ j b, p j b ≤ 1)
    {MP : ℝ} (hMP : HasExp (2 ^ lam0) (fun u => ((∏ j ∈ SP, p j (bit u j) : ℝ) : ℂ)) MP)
    (θ : ℝ) {t : ℝ} (ht : 0 < t) (K : ℕ) :
    ‖∑ u ∈ Ioc y x, (Λ u : ℂ) * (((∏ j ∈ SP, p j (bit u j) : ℝ) : ℂ) *
        ee (θ * ∑ j ∈ I, ((bit u j : ℝ) - 1 / 2))) -
      (psiJ y x : ℂ) * ((EVr lam0 (fun u => ∏ j ∈ SP, p j (bit u j)) : ℂ) *
        (Real.cos (Real.pi * θ) : ℂ) ^ I.card)‖ ≤
      MP * (∑ k ∈ range (2 * K), (2 * Real.pi * |θ| * (I.card * (lam0 + 2))) ^ k / k !) * B +
      MP * ((2 * Real.pi * |θ| * (I.card * (lam0 + 2))) ^ (2 * K) / (2 * K)!) * B +
      4 * psiJ y x * ((2 * Real.pi * |θ| / t) ^ (2 * K) * Real.cosh (t / 2) ^ I.card) := by
  set P : ℕ → ℝ := fun u => ∏ j ∈ SP, p j (bit u j) with hPdef
  set Y : ℕ → ℝ := fun u => ∑ j ∈ I, ((bit u j : ℝ) - 1 / 2) with hYdef
  set A : ℝ := I.card * (lam0 + 2) with hA
  have hN : 0 < 2 ^ lam0 := by positivity
  have hA0 : 0 ≤ A := by positivity
  have hP0 : ∀ u, 0 ≤ P u := fun u => prod_nonneg fun j _ => hp0 j _
  have hP1 : ∀ u, P u ≤ 1 := fun u => prod_le_one₀ (fun j _ => hp0 j _) (fun j _ => hp1 j _)
  have hψ := psiJ_nonneg y x
  have hYexp : HasExp (2 ^ lam0) (fun u => (Y u : ℂ)) A :=
    (hasExp_Y hI).congr fun u => by rw [hYdef]; push_cast; rfl
  -- the Taylor polynomial
  set c : ℕ → ℂ := fun k => (2 * Real.pi * Complex.I) ^ k / (k ! : ℂ) with hc
  have hcn : ∀ k, ‖c k‖ = (2 * Real.pi) ^ k / k ! := by
    intro k
    rw [hc]; dsimp only
    rw [norm_div, norm_pow, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_natCast]
    have : ‖(2 : ℂ)‖ = 2 := by simp
    rw [this, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  set Tf : ℕ → ℂ := fun u => (P u : ℂ) * ∑ k ∈ range (2 * K), c k * ((θ : ℂ) * Y u) ^ k with hTf
  have hTexp : HasExp (2 ^ lam0) Tf
      (MP * ∑ k ∈ range (2 * K), (2 * Real.pi * |θ| * A) ^ k / k !) := by
    have hXi : HasExp (2 ^ lam0) (fun u => (θ : ℂ) * Y u) (|θ| * A) := by
      have := hYexp.smul (θ : ℂ)
      rwa [Complex.norm_real, Real.norm_eq_abs] at this
    have hsum := HasExp.sum hN (range (2 * K)) (fun k u => c k * ((θ : ℂ) * Y u) ^ k)
      (fun k => ‖c k‖ * (|θ| * A) ^ k) (fun k _ => (hXi.pow hN k).smul (c k))
    have := hMP.mul hN hsum
    refine (this.congr fun u => rfl).mono (le_of_eq ?_)
    congr 1
    refine sum_congr rfl fun k _ => ?_
    rw [hcn, show 2 * Real.pi * |θ| * A = (2 * Real.pi) * (|θ| * A) by ring, mul_pow]
    ring
  set Rf : ℕ → ℂ := fun u => (P u : ℂ) * taylorRem (2 * K) (2 * Real.pi * (θ * Y u)) with hRf
  have hsplit : ∀ u, (P u : ℂ) * ee (θ * Y u) = Tf u + Rf u := by
    intro u
    rw [hTf, hRf]; dsimp only
    rw [← mul_add]
    congr 1
    unfold taylorRem ee
    have e1 : ∀ k ∈ range (2 * K), c k * ((θ : ℂ) * Y u) ^ k =
        (Complex.I * ((2 * Real.pi * (θ * Y u) : ℝ) : ℂ)) ^ k / (k ! : ℂ) := by
      intro k _
      rw [hc]; dsimp only; push_cast; ring
    rw [sum_congr rfl e1]
    push_cast
    ring_nf
  -- the decomposition
  have hEVsplit : EV lam0 (fun u => (P u : ℂ) * ee (θ * Y u)) = EV lam0 Tf + EV lam0 Rf := by
    rw [← EV_add]; congr 1; funext u; exact hsplit u
  have hmodel : EV lam0 (fun u => (P u : ℂ) * ee (θ * Y u)) =
      (EVr lam0 P : ℂ) * (Real.cos (Real.pi * θ) : ℂ) ^ I.card := EV_model hlam hI hSP hdisj p θ
  have hsumsplit : ∑ u ∈ Ioc y x, (Λ u : ℂ) * ((P u : ℂ) * ee (θ * Y u)) =
      ∑ u ∈ Ioc y x, (Λ u : ℂ) * Tf u + ∑ u ∈ Ioc y x, (Λ u : ℂ) * Rf u := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun u _ => by rw [hsplit u]; ring
  rw [hsumsplit, ← hmodel, hEVsplit]
  rw [show ∑ u ∈ Ioc y x, (Λ u : ℂ) * Tf u + ∑ u ∈ Ioc y x, (Λ u : ℂ) * Rf u -
      (psiJ y x : ℂ) * (EV lam0 Tf + EV lam0 Rf) =
      (∑ u ∈ Ioc y x, (Λ u : ℂ) * Tf u - (psiJ y x : ℂ) * EV lam0 Tf) +
        ∑ u ∈ Ioc y x, (Λ u : ℂ) * Rf u - (psiJ y x : ℂ) * EV lam0 Rf by ring]
  -- the pieces
  set cK : ℝ := (2 * Real.pi * |θ|) ^ (2 * K) / (2 * K)! with hcK
  have hcK0 : 0 ≤ cK := by positivity
  have hRfu : ∀ u, ‖Rf u‖ ≤ cK * (P u * Y u ^ (2 * K)) := by
    intro u
    rw [hRf]; dsimp only
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hP0 u)]
    have h := taylor_cexp (2 * K) (2 * Real.pi * (θ * Y u))
    have hpow : |2 * Real.pi * (θ * Y u)| ^ (2 * K) = (2 * Real.pi * |θ|) ^ (2 * K) * Y u ^ (2 * K) := by
      rw [show 2 * Real.pi * (θ * Y u) = (2 * Real.pi * θ) * Y u by ring, abs_mul, abs_mul,
        abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi), mul_pow, pow_mul |Y u|, sq_abs,
        ← pow_mul]
    rw [hpow] at h
    calc P u * ‖taylorRem (2 * K) (2 * Real.pi * (θ * Y u))‖
        ≤ P u * ((2 * Real.pi * |θ|) ^ (2 * K) * Y u ^ (2 * K) / (2 * K)!) :=
          mul_le_mul_of_nonneg_left h (hP0 u)
      _ = cK * (P u * Y u ^ (2 * K)) := by rw [hcK]; ring
  -- the moment `Σ_J Λ P Y^{2K}` through the transfer
  have hGexp : HasExp (2 ^ lam0) (fun u => ((P u * Y u ^ (2 * K) : ℝ) : ℂ)) (MP * A ^ (2 * K)) :=
    (hMP.mul hN (hYexp.pow hN (2 * K))).congr fun u => by simp only [hPdef]; push_cast; ring
  have hGT := hT _ _ hGexp
  rw [EV_ofReal] at hGT
  have hGreal : ∑ u ∈ Ioc y x, Λ u * (P u * Y u ^ (2 * K)) ≤
      psiJ y x * EVr lam0 (fun u => P u * Y u ^ (2 * K)) + MP * A ^ (2 * K) * B := by
    have : ∑ u ∈ Ioc y x, (Λ u : ℂ) * ((P u * Y u ^ (2 * K) : ℝ) : ℂ) -
        (psiJ y x : ℂ) * (EVr lam0 (fun u => P u * Y u ^ (2 * K)) : ℂ) =
        ((∑ u ∈ Ioc y x, Λ u * (P u * Y u ^ (2 * K)) -
          psiJ y x * EVr lam0 (fun u => P u * Y u ^ (2 * K)) : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.norm_real, Real.norm_eq_abs] at hGT
    linarith [le_abs_self (∑ u ∈ Ioc y x, Λ u * (P u * Y u ^ (2 * K)) -
      psiJ y x * EVr lam0 (fun u => P u * Y u ^ (2 * K)))]
  have hEY : EVr lam0 (fun u => P u * Y u ^ (2 * K)) ≤
      2 * ((2 * K)! / t ^ (2 * K)) * Real.cosh (t / 2) ^ I.card := by
    refine le_trans (EVr_mono fun u => ?_) (EVr_Y_pow hlam hI ht K)
    have hY2 : 0 ≤ Y u ^ (2 * K) := by rw [pow_mul]; positivity
    calc P u * Y u ^ (2 * K) ≤ 1 * Y u ^ (2 * K) := mul_le_mul_of_nonneg_right (hP1 u) hY2
      _ = _ := one_mul _
  have hR1 : ‖∑ u ∈ Ioc y x, (Λ u : ℂ) * Rf u‖ ≤
      cK * (psiJ y x * EVr lam0 (fun u => P u * Y u ^ (2 * K)) + MP * A ^ (2 * K) * B) := by
    calc ‖∑ u ∈ Ioc y x, (Λ u : ℂ) * Rf u‖ ≤ ∑ u ∈ Ioc y x, ‖(Λ u : ℂ) * Rf u‖ := norm_sum_le _ _
      _ ≤ ∑ u ∈ Ioc y x, cK * (Λ u * (P u * Y u ^ (2 * K))) := by
          apply sum_le_sum; intro u _
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg vonMangoldt_nonneg]
          calc Λ u * ‖Rf u‖ ≤ Λ u * (cK * (P u * Y u ^ (2 * K))) :=
                mul_le_mul_of_nonneg_left (hRfu u) vonMangoldt_nonneg
            _ = _ := by ring
      _ = cK * ∑ u ∈ Ioc y x, Λ u * (P u * Y u ^ (2 * K)) := by rw [mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left hGreal hcK0
  have hR2 : ‖(psiJ y x : ℂ) * EV lam0 Rf‖ ≤
      cK * (psiJ y x * EVr lam0 (fun u => P u * Y u ^ (2 * K))) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hψ]
    calc psiJ y x * ‖EV lam0 Rf‖ ≤ psiJ y x * EVr lam0 (fun u => ‖Rf u‖) :=
          mul_le_mul_of_nonneg_left (norm_EV_le _ _) hψ
      _ ≤ psiJ y x * EVr lam0 (fun u => cK * (P u * Y u ^ (2 * K))) :=
          mul_le_mul_of_nonneg_left (EVr_mono hRfu) hψ
      _ = _ := by rw [EVr_mul_const]; ring
  have hT1 := hT Tf _ hTexp
  have hfin : cK * ((2 * K)! / t ^ (2 * K)) = (2 * Real.pi * |θ| / t) ^ (2 * K) := by
    rw [hcK, div_pow]
    have : ((2 * K)! : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    field_simp
  have hfin2 : cK * A ^ (2 * K) = (2 * Real.pi * |θ| * A) ^ (2 * K) / (2 * K)! := by
    rw [hcK, mul_pow]; ring
  calc ‖(∑ u ∈ Ioc y x, (Λ u : ℂ) * Tf u - (psiJ y x : ℂ) * EV lam0 Tf) +
        ∑ u ∈ Ioc y x, (Λ u : ℂ) * Rf u - (psiJ y x : ℂ) * EV lam0 Rf‖
      ≤ ‖∑ u ∈ Ioc y x, (Λ u : ℂ) * Tf u - (psiJ y x : ℂ) * EV lam0 Tf‖ +
          ‖∑ u ∈ Ioc y x, (Λ u : ℂ) * Rf u‖ + ‖(psiJ y x : ℂ) * EV lam0 Rf‖ := by
        refine (norm_sub_le _ _).trans ?_
        gcongr
        exact norm_add_le _ _
    _ ≤ MP * (∑ k ∈ range (2 * K), (2 * Real.pi * |θ| * A) ^ k / k !) * B +
          cK * (psiJ y x * EVr lam0 (fun u => P u * Y u ^ (2 * K)) + MP * A ^ (2 * K) * B) +
          cK * (psiJ y x * EVr lam0 (fun u => P u * Y u ^ (2 * K))) := by
        gcongr
    _ = MP * (∑ k ∈ range (2 * K), (2 * Real.pi * |θ| * A) ^ k / k !) * B +
          MP * (cK * A ^ (2 * K)) * B +
          2 * psiJ y x * (cK * EVr lam0 (fun u => P u * Y u ^ (2 * K))) := by ring
    _ ≤ MP * (∑ k ∈ range (2 * K), (2 * Real.pi * |θ| * A) ^ k / k !) * B +
          MP * (cK * A ^ (2 * K)) * B +
          2 * psiJ y x * (cK * (2 * ((2 * K)! / t ^ (2 * K)) * Real.cosh (t / 2) ^ I.card)) := by
        gcongr
    _ = _ := by
        rw [hfin2]
        have : cK * (2 * ((2 * K)! / t ^ (2 * K)) * Real.cosh (t / 2) ^ I.card) =
            2 * ((cK * ((2 * K)! / t ^ (2 * K))) * Real.cosh (t / 2) ^ I.card) := by ring
        rw [this, hfin]
        ring

end DigitSums

#print axioms DigitSums.moments
#print axioms DigitSums.taylor_cexp
#print axioms DigitSums.EV_model
