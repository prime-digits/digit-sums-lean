import DigitSums.D5E34B
import DigitSums.FewRunsMoments

/-!
# D5 §14: towards Theorem `thm:e34-L` (a local law on average over the intervals)

Paper: `papers/D5-prime-plus-integer/prime_plus_integer_every_n.tex`, Section `sec:e34-proofL`.

Part 1 (`moment_method`): the moment method of step (c), abstractly. For weights `w` on a finite
set, digit positions `D ⊆ [1, λ₀)` and `Z = S_D = Σ_{j ∈ D} (ε_j - 1/2)`, if every Walsh
correlation `Σ w r_J` with `∅ ≠ J ⊆ D`, `|J| ≤ K` is at most `η`, then `Σ w e(βZ)` is
`cos^{|D|}(πβ) Σ w` up to explicit errors. As in the paper, `S_D^k = (-1/2)^k Σ_{t ∈ D^k} r_{J(t)}`
with `J(t)` the positions occurring an odd number of times; the model `V` (uniform odd residue,
`FewRunsMoments.EV`) has `E r_J = 0` for `J ≠ ∅` and `E e(βZ) = cos^{|D|}(πβ)`.

Status: Lean-checked (kernel); statement fidelity not yet refereed.
-/

namespace DigitSums.D5E34L

open Finset Real DigitSums ComplexConjugate
open scoped Nat

/-! ## Part 1. Walsh functions and the moment method -/

/-- `r_j(u) = (-1)^{ε_j(u)}`. -/
def rj (u j : ℕ) : ℝ := 1 - 2 * (bit u j : ℝ)

/-- `r_J(u) = Π_{j ∈ J} r_j(u)`. -/
def rJ (J : Finset ℕ) (u : ℕ) : ℝ := ∏ j ∈ J, rj u j

/-- `Z(u) = S_D(u) = Σ_{j ∈ D} (ε_j(u) - 1/2)`. -/
noncomputable def Zs (D : Finset ℕ) (u : ℕ) : ℝ := ∑ j ∈ D, ((bit u j : ℝ) - 1 / 2)

theorem bit_le_one (u j : ℕ) : bit u j ≤ 1 := by
  unfold bit; have := Nat.mod_lt (u / 2 ^ j) (show 0 < 2 by norm_num); omega

theorem rj_sq (u j : ℕ) : rj u j ^ 2 = 1 := by
  unfold rj
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (bit_le_one u j) with h | h <;> rw [h] <;> norm_num

theorem abs_rj (u j : ℕ) : |rj u j| = 1 := by
  have h := rj_sq u j
  have : |rj u j| ^ 2 = 1 := by rw [sq_abs]; exact h
  nlinarith [abs_nonneg (rj u j)]

theorem abs_rJ (J : Finset ℕ) (u : ℕ) : |rJ J u| = 1 := by
  unfold rJ; rw [Finset.abs_prod]; simp [abs_rj]

theorem Zs_eq (D : Finset ℕ) (u : ℕ) : Zs D u = -(1 / 2) * ∑ j ∈ D, rj u j := by
  unfold Zs rj; rw [mul_sum]; refine sum_congr rfl (fun j _ => ?_); ring

/-- The positions occurring an odd number of times in a tuple. -/
def oddSet (D : Finset ℕ) {k : ℕ} (t : Fin k → ℕ) : Finset ℕ :=
  D.filter (fun j => Odd (univ.filter (fun i => t i = j)).card)

theorem oddSet_card_le (D : Finset ℕ) {k : ℕ} (t : Fin k → ℕ) : (oddSet D t).card ≤ k := by
  classical
  have hsub : oddSet D t ⊆ univ.image t := by
    intro j hj
    simp only [oddSet, mem_filter] at hj
    obtain ⟨_, hodd⟩ := hj
    have : (univ.filter (fun i => t i = j)).Nonempty := by
      rw [← card_pos]; exact hodd.pos
    obtain ⟨i, hi⟩ := this
    exact mem_image.2 ⟨i, mem_univ _, (mem_filter.1 hi).2⟩
  calc (oddSet D t).card ≤ (univ.image t).card := card_le_card hsub
    _ ≤ (univ : Finset (Fin k)).card := card_image_le
    _ = k := by simp

theorem rj_pow (u j c : ℕ) : rj u j ^ c = if Odd c then rj u j else 1 := by
  obtain ⟨m, hm | hm⟩ := Nat.even_or_odd' c
  · subst hm
    rw [if_neg (Nat.not_odd_iff_even.2 (even_two_mul m)), pow_mul, rj_sq, one_pow]
  · subst hm
    rw [if_pos (odd_two_mul_add_one m), pow_succ, pow_mul, rj_sq, one_pow, one_mul]

/-- A product of Walsh functions over a tuple is the Walsh function of its odd set. -/
theorem prod_tuple (D : Finset ℕ) {k : ℕ} (t : Fin k → ℕ) (ht : ∀ i, t i ∈ D) (u : ℕ) :
    ∏ i, rj u (t i) = rJ (oddSet D t) u := by
  classical
  rw [prod_comp (s := univ) (fun j => rj u j) t]
  have himg : univ.image t ⊆ D := by
    intro j hj; obtain ⟨i, _, rfl⟩ := mem_image.1 hj; exact ht i
  rw [prod_subset himg (fun j _ hj => by
    have : (univ.filter (fun i => t i = j)) = ∅ := by
      ext i; simp only [mem_filter, mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro h; exact hj (mem_image.2 ⟨i, mem_univ _, h⟩)
    rw [this, card_empty, pow_zero])]
  simp_rw [rj_pow]
  unfold rJ oddSet
  rw [prod_filter]

/-- `Z^k = (-1/2)^k Σ_{t ∈ D^k} r_{J(t)}`. -/
theorem Zs_pow (D : Finset ℕ) (k : ℕ) (u : ℕ) :
    Zs D u ^ k = (-(1 / 2 : ℝ)) ^ k *
      ∑ t ∈ Fintype.piFinset (fun _ : Fin k => D), rJ (oddSet D t) u := by
  rw [Zs_eq, mul_pow]
  congr 1
  rw [← Fin.prod_const, prod_univ_sum]
  refine sum_congr rfl (fun t ht => ?_)
  exact prod_tuple D t (fun i => Fintype.mem_piFinset.1 ht i) u

theorem card_piFinset_const (D : Finset ℕ) (k : ℕ) :
    (Fintype.piFinset (fun _ : Fin k => D)).card = D.card ^ k := by
  rw [Fintype.card_piFinset]; simp

/-! ### The model -/

theorem EV_sum (lam0 : ℕ) {ι : Type*} (S : Finset ι) (F : ι → ℕ → ℂ) :
    EV lam0 (fun u => ∑ i ∈ S, F i u) = ∑ i ∈ S, EV lam0 (F i) := by
  unfold EV; rw [sum_comm, mul_sum]

theorem EV_smul (lam0 : ℕ) (c : ℂ) (F : ℕ → ℂ) :
    EV lam0 (fun u => c * F u) = c * EV lam0 F := by
  unfold EV; rw [← mul_sum]; ring

theorem EV_one {lam0 : ℕ} (hlam : 1 ≤ lam0) : EV lam0 (fun _ => 1) = 1 := by
  unfold EV; rw [sum_const, card_range, nsmul_eq_mul, mul_one]; push_cast; field_simp

/-- `E r_J = 0` for `∅ ≠ J ⊆ [1, λ₀)`. -/
theorem EV_rJ {lam0 : ℕ} (hlam : 1 ≤ lam0) {J : Finset ℕ} (hJ : J ⊆ Ico 1 lam0)
    (hne : J.Nonempty) : EV lam0 (fun u => (rJ J u : ℂ)) = 0 := by
  have h := EV_prod hlam hJ (fun _ b => ((1 : ℂ) - 2 * (b : ℂ)))
  have e : (fun u => (rJ J u : ℂ)) = fun u => ∏ j ∈ J, (fun _ b => ((1 : ℂ) - 2 * (b : ℂ))) j (bit u j) := by
    funext u; unfold rJ rj; push_cast; rfl
  rw [e, h]
  obtain ⟨j, hj⟩ := hne
  exact prod_eq_zero hj (by norm_num)

/-- The moment transfer: `|Σ w Z^k - (Σ w) E Z^k| ≤ (|D|/2)^k η` when every Walsh correlation
`Σ w r_J`, `∅ ≠ J ⊆ D`, `|J| ≤ k`, is at most `η`. -/
theorem moment_transfer {lam0 : ℕ} (hlam : 1 ≤ lam0) {D : Finset ℕ} (hD : D ⊆ Ico 1 lam0)
    (P : Finset ℕ) (w : ℕ → ℂ) {η : ℝ} (hη : 0 ≤ η) (k : ℕ)
    (hw : ∀ J ⊆ D, J.Nonempty → J.card ≤ k → ‖∑ n ∈ P, w n * (rJ J n : ℂ)‖ ≤ η) :
    ‖∑ n ∈ P, w n * (Zs D n : ℂ) ^ k - (∑ n ∈ P, w n) * EV lam0 (fun u => (Zs D u : ℂ) ^ k)‖ ≤
      ((D.card : ℝ) / 2) ^ k * η := by
  set T := Fintype.piFinset (fun _ : Fin k => D) with hT
  have hZ : ∀ u, (Zs D u : ℂ) ^ k = ((-(1 / 2 : ℝ)) ^ k : ℝ) * ∑ t ∈ T, (rJ (oddSet D t) u : ℂ) := by
    intro u; rw [← Complex.ofReal_pow, Zs_pow]; push_cast; rfl
  simp_rw [hZ]
  rw [EV_smul, EV_sum]
  have e : ∑ n ∈ P, w n * (((-(1 / 2 : ℝ)) ^ k : ℝ) * ∑ t ∈ T, (rJ (oddSet D t) n : ℂ)) -
      (∑ n ∈ P, w n) * ((((-(1 / 2 : ℝ)) ^ k : ℝ) : ℂ) *
        ∑ t ∈ T, EV lam0 (fun u => (rJ (oddSet D t) u : ℂ))) =
      (((-(1 / 2 : ℝ)) ^ k : ℝ) : ℂ) * ∑ t ∈ T, (∑ n ∈ P, w n * (rJ (oddSet D t) n : ℂ) -
        (∑ n ∈ P, w n) * EV lam0 (fun u => (rJ (oddSet D t) u : ℂ))) := by
    rw [sum_sub_distrib, mul_sub]
    congr 1
    · simp only [mul_sum]; rw [sum_comm]
      refine sum_congr rfl (fun t _ => sum_congr rfl (fun n _ => ?_)); ring
    · rw [mul_sum, mul_sum, mul_sum]; refine sum_congr rfl (fun t _ => ?_); ring
  rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_pow, abs_neg, abs_of_pos (by norm_num)]
  have hterm : ∀ t ∈ T, ‖∑ n ∈ P, w n * (rJ (oddSet D t) n : ℂ) -
      (∑ n ∈ P, w n) * EV lam0 (fun u => (rJ (oddSet D t) u : ℂ))‖ ≤ η := by
    intro t ht
    have htD : ∀ i, t i ∈ D := fun i => Fintype.mem_piFinset.1 ht i
    have hsub : oddSet D t ⊆ D := filter_subset _ _
    rcases (oddSet D t).eq_empty_or_nonempty with h0 | hne
    · rw [h0]
      have h1 : (fun u => (rJ ∅ u : ℂ)) = fun _ => 1 := by funext u; simp [rJ]
      rw [h1, EV_one hlam]
      simp [rJ, hη]
    · rw [EV_rJ hlam (hsub.trans hD) hne, mul_zero, sub_zero]
      exact hw _ hsub hne (oddSet_card_le D t)
  have hsum : ‖∑ t ∈ T, (∑ n ∈ P, w n * (rJ (oddSet D t) n : ℂ) -
      (∑ n ∈ P, w n) * EV lam0 (fun u => (rJ (oddSet D t) u : ℂ)))‖ ≤ (D.card : ℝ) ^ k * η := by
    refine (norm_sum_le _ _).trans ?_
    refine (sum_le_sum hterm).trans (le_of_eq ?_)
    rw [sum_const, hT, card_piFinset_const, nsmul_eq_mul]; push_cast; ring
  refine le_trans (mul_le_mul_of_nonneg_left hsum (by positivity)) (le_of_eq ?_)
  rw [div_pow, div_pow, one_pow]; ring

theorem EVr_one {lam0 : ℕ} (hlam : 1 ≤ lam0) : EVr lam0 (fun _ => 1) = 1 := by
  unfold EVr; rw [sum_const, card_range, nsmul_eq_mul, mul_one]; push_cast; field_simp

/-- `E e(βZ) = cos(πβ)^{|D|}`. -/
theorem EV_ee_Zs {lam0 : ℕ} (hlam : 1 ≤ lam0) {D : Finset ℕ} (hD : D ⊆ Ico 1 lam0) (β : ℝ) :
    EV lam0 (fun u => ee (β * Zs D u)) = (Real.cos (Real.pi * β) : ℂ) ^ D.card := by
  have h := EV_model hlam hD (empty_subset _) (disjoint_empty_left D) (fun _ _ => 1) β
  simp only [prod_empty, Complex.ofReal_one, one_mul] at h
  rw [EVr_one hlam, Complex.ofReal_one, one_mul] at h
  exact h

theorem ee_eq_exp (x : ℝ) : ee x = Complex.exp (Complex.I * ((2 * Real.pi * x : ℝ) : ℂ)) := by
  unfold ee; congr 1; push_cast; ring

/-- Taylor's expansion of `e(βZ)`. -/
theorem ee_taylor (β z : ℝ) (K : ℕ) :
    ee (β * z) = ∑ k ∈ range K, ((2 * Real.pi * β * Complex.I) ^ k / (k ! : ℂ)) * (z : ℂ) ^ k +
      taylorRem K (2 * Real.pi * (β * z)) := by
  rw [taylorRem, ee_eq_exp]
  have : ∑ k ∈ range K, ((2 * Real.pi * β * Complex.I) ^ k / (k ! : ℂ)) * (z : ℂ) ^ k =
      ∑ k ∈ range K, (Complex.I * ((2 * Real.pi * (β * z) : ℝ) : ℂ)) ^ k / (k ! : ℂ) :=
    sum_congr rfl (fun k _ => by push_cast; ring)
  rw [this]; ring

/-- **The moment method** (step (c) of the proof of `thm:e34-L`, abstract form). With `K = 2K'`,
if every Walsh correlation `Σ w r_J` and `Σ u r_J` (`∅ ≠ J ⊆ D`, `|J| ≤ K`) is at most `η`,
`|w| ≤ u`, then for real `β` and `t > 0`
`|Σ w e(βZ) - cos(πβ)^{|D|} Σ w| ≤ Σ_{k<K} (2π|β|)^k/k! (|D|/2)^k η
   + (2π|β|)^K/K! ((|D|/2)^K η + (Σ u + |Σ w|) · 2 K! t^{-K} cosh(t/2)^{|D|})`. -/
theorem moment_method {lam0 : ℕ} (hlam : 1 ≤ lam0) {D : Finset ℕ} (hD : D ⊆ Ico 1 lam0)
    (P : Finset ℕ) (w : ℕ → ℂ) (u : ℕ → ℝ) (hwu : ∀ n, ‖w n‖ ≤ u n) (η : ℕ → ℝ) (hη : ∀ k, 0 ≤ η k)
    (hmono : Monotone η)
    (K' : ℕ)
    (hw : ∀ J ⊆ D, J.Nonempty → J.card ≤ 2 * K' → ‖∑ n ∈ P, w n * (rJ J n : ℂ)‖ ≤ η J.card)
    (hu : ∀ J ⊆ D, J.Nonempty → J.card ≤ 2 * K' → ‖∑ n ∈ P, (u n : ℂ) * (rJ J n : ℂ)‖ ≤ η J.card)
    (β : ℝ) {t : ℝ} (ht : 0 < t) :
    ‖∑ n ∈ P, w n * ee (β * Zs D n) - (Real.cos (Real.pi * β) : ℂ) ^ D.card * ∑ n ∈ P, w n‖ ≤
      ∑ k ∈ range (2 * K'), (2 * Real.pi * |β|) ^ k / k ! * (((D.card : ℝ) / 2) ^ k * η k) +
      (2 * Real.pi * |β|) ^ (2 * K') / (2 * K')! * (((D.card : ℝ) / 2) ^ (2 * K') * η (2 * K') +
        (∑ n ∈ P, u n + ‖∑ n ∈ P, w n‖) *
          (2 * ((2 * K')! / t ^ (2 * K')) * Real.cosh (t / 2) ^ D.card)) := by
  set K := 2 * K' with hK
  set a : ℕ → ℂ := fun k => (2 * Real.pi * β * Complex.I) ^ k / (k ! : ℂ) with ha
  have hna : ∀ k, ‖a k‖ = (2 * Real.pi * |β|) ^ k / k ! := by
    intro k; simp only [ha]
    rw [norm_div, norm_pow, Complex.norm_natCast, norm_mul, Complex.norm_I, mul_one]
    congr 2
    rw [show (2 * (Real.pi : ℂ) * β) = ((2 * Real.pi * β : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
  set R : ℕ → ℂ := fun n => taylorRem K (2 * Real.pi * (β * Zs D n)) with hR
  have hRle : ∀ n, ‖R n‖ ≤ (2 * Real.pi * |β|) ^ K / K ! * Zs D n ^ K := by
    intro n
    refine (taylor_cexp K _).trans (le_of_eq ?_)
    rw [show |2 * Real.pi * (β * Zs D n)| = (2 * Real.pi * |β|) * |Zs D n| by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2), abs_of_pos Real.pi_pos]
      ring, mul_pow, (even_two_mul K').pow_abs]
    ring
  set E : ℝ := EVr lam0 (fun v => Zs D v ^ K) with hE
  have hE0 : 0 ≤ E := by
    unfold E EVr; apply mul_nonneg (by positivity)
    exact sum_nonneg (fun _ _ => (even_two_mul K').pow_nonneg _)
  have hEle : E ≤ 2 * ((2 * K')! / t ^ (2 * K')) * Real.cosh (t / 2) ^ D.card :=
    EVr_Y_pow hlam hD ht K'
  have hEC : EV lam0 (fun v => (Zs D v : ℂ) ^ K) = (E : ℂ) := by
    rw [hE, ← EV_ofReal]; congr 1; funext v; push_cast; rfl
  -- the decomposition
  have hpt : ∀ n, ee (β * Zs D n) = ∑ k ∈ range K, a k * (Zs D n : ℂ) ^ k + R n :=
    fun n => ee_taylor β (Zs D n) K
  have hEVee : (Real.cos (Real.pi * β) : ℂ) ^ D.card =
      ∑ k ∈ range K, a k * EV lam0 (fun v => (Zs D v : ℂ) ^ k) + EV lam0 R := by
    rw [← EV_ee_Zs hlam hD β]
    simp_rw [hpt]
    rw [EV_add, EV_sum]; simp_rw [EV_smul]
  set W := ∑ n ∈ P, w n with hW
  have hdec : ∑ n ∈ P, w n * ee (β * Zs D n) - (Real.cos (Real.pi * β) : ℂ) ^ D.card * W =
      ∑ k ∈ range K, a k * (∑ n ∈ P, w n * (Zs D n : ℂ) ^ k -
        W * EV lam0 (fun v => (Zs D v : ℂ) ^ k)) +
      (∑ n ∈ P, w n * R n - W * EV lam0 R) := by
    have h1 : ∑ n ∈ P, w n * ee (β * Zs D n) =
        ∑ k ∈ range K, a k * (∑ n ∈ P, w n * (Zs D n : ℂ) ^ k) + ∑ n ∈ P, w n * R n := by
      simp_rw [hpt]
      simp only [mul_add, sum_add_distrib, mul_sum]
      congr 1
      rw [sum_comm]
      exact sum_congr rfl (fun k _ => sum_congr rfl (fun n _ => by ring))
    have h2 : ∑ k ∈ range K, a k * (∑ n ∈ P, w n * (Zs D n : ℂ) ^ k -
        W * EV lam0 (fun v => (Zs D v : ℂ) ^ k)) =
        ∑ k ∈ range K, a k * (∑ n ∈ P, w n * (Zs D n : ℂ) ^ k) -
          (∑ k ∈ range K, a k * EV lam0 (fun v => (Zs D v : ℂ) ^ k)) * W := by
      rw [sum_mul, ← sum_sub_distrib]
      exact sum_congr rfl (fun k _ => by ring)
    rw [h1, hEVee, h2]; ring
  rw [hdec]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (norm_sum_le _ _).trans (sum_le_sum (fun k hk => ?_))
    rw [norm_mul, hna]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact moment_transfer hlam hD P w (hη k) k (fun J hJ hne hc =>
      (hw J hJ hne (hc.trans (mem_range.1 hk).le)).trans (hmono hc))
  · have hc0 : 0 ≤ (2 * Real.pi * |β|) ^ K / (K ! : ℝ) := by positivity
    -- `Σ u Z^K ≤ (Σ u) E + (|D|/2)^K η`
    have hmu := moment_transfer hlam hD P (fun n => (u n : ℂ)) (hη K) K
      (fun J hJ hne hcd => (hu J hJ hne hcd).trans (hmono hcd))
    rw [hEC] at hmu
    have hreal : ∑ n ∈ P, u n * Zs D n ^ K ≤ (∑ n ∈ P, u n) * E + ((D.card : ℝ) / 2) ^ K * η K := by
      have e : ∑ n ∈ P, (u n : ℂ) * (Zs D n : ℂ) ^ K - (∑ n ∈ P, (u n : ℂ)) * (E : ℂ) =
          (((∑ n ∈ P, u n * Zs D n ^ K) - (∑ n ∈ P, u n) * E : ℝ) : ℂ) := by push_cast; rfl
      rw [e, Complex.norm_real, Real.norm_eq_abs] at hmu
      have := le_abs_self ((∑ n ∈ P, u n * Zs D n ^ K) - (∑ n ∈ P, u n) * E)
      linarith
    have h1 : ‖∑ n ∈ P, w n * R n‖ ≤
        (2 * Real.pi * |β|) ^ K / K ! * ((∑ n ∈ P, u n) * E + ((D.card : ℝ) / 2) ^ K * η K) := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ n ∈ P, ‖w n * R n‖ ≤ ∑ n ∈ P, u n * ((2 * Real.pi * |β|) ^ K / K ! * Zs D n ^ K) := by
            refine sum_le_sum (fun n _ => ?_)
            rw [norm_mul]
            exact mul_le_mul (hwu n) (hRle n) (norm_nonneg _) ((norm_nonneg _).trans (hwu n))
        _ = (2 * Real.pi * |β|) ^ K / K ! * ∑ n ∈ P, u n * Zs D n ^ K := by
            rw [mul_sum]; refine sum_congr rfl (fun n _ => by ring)
        _ ≤ _ := mul_le_mul_of_nonneg_left hreal hc0
    have h2 : ‖W * EV lam0 R‖ ≤ ‖W‖ * ((2 * Real.pi * |β|) ^ K / K ! * E) := by
      rw [norm_mul]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      refine (norm_EV_le lam0 R).trans ?_
      refine (EVr_mono hRle).trans (le_of_eq ?_)
      rw [EVr_mul_const]
    have hu0 : 0 ≤ ∑ n ∈ P, u n := sum_nonneg (fun n _ => (norm_nonneg _).trans (hwu n))
    calc ‖∑ n ∈ P, w n * R n - W * EV lam0 R‖ ≤ ‖∑ n ∈ P, w n * R n‖ + ‖W * EV lam0 R‖ :=
          norm_sub_le _ _
      _ ≤ (2 * Real.pi * |β|) ^ K / K ! * (((D.card : ℝ) / 2) ^ K * η K + (∑ n ∈ P, u n + ‖W‖) * E) := by
          nlinarith
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ hc0
          apply add_le_add le_rfl
          exact mul_le_mul_of_nonneg_left hEle (by positivity)

/-! ## Part 2. Walsh functions as phases with odd numerators (step (b)) -/

/-- An expansion modulo `2^k` with odd frequencies only: `F(u) = Σ_{h<2^k, h odd} c_h e(hu/2^k)`,
`Σ |c_h| ≤ M`. -/
def OddExp (k : ℕ) (F : ℕ → ℂ) (M : ℝ) : Prop :=
  ∃ c : ℕ → ℂ, (∀ u, F u = ∑ h ∈ range (2 ^ k), c h * ee ((h : ℝ) * u / (2 ^ k : ℕ))) ∧
    (∀ h, Even h → c h = 0) ∧ ∑ h ∈ range (2 ^ k), ‖c h‖ ≤ M

/-- `Σ_{i<2^m} 1/(2i+1) ≤ 1 + m/2`. -/
theorem odd_harmonic : ∀ m : ℕ, ∑ i ∈ range (2 ^ m), (1 : ℝ) / (2 * i + 1) ≤ 1 + m / 2
  | 0 => by norm_num
  | m + 1 => by
    rw [pow_succ, mul_two, sum_range_add]
    have ih := odd_harmonic m
    have h2 : ∑ i ∈ range (2 ^ m), (1 : ℝ) / (2 * ((2 ^ m + i : ℕ) : ℝ) + 1) ≤ 1 / 2 := by
      have hP : (0 : ℝ) < 2 ^ m := by positivity
      calc ∑ i ∈ range (2 ^ m), (1 : ℝ) / (2 * ((2 ^ m + i : ℕ) : ℝ) + 1)
          ≤ ∑ i ∈ range (2 ^ m), (1 : ℝ) / (2 * 2 ^ m) := by
            refine sum_le_sum (fun i _ => ?_)
            apply one_div_le_one_div_of_le (by positivity)
            push_cast; have : (0 : ℝ) ≤ i := by positivity
            linarith
        _ = 1 / 2 := by
            rw [sum_const, card_range, nsmul_eq_mul]; push_cast; field_simp
    push_cast at ih h2 ⊢
    linarith

/-- **`r_j` is a combination of phases `e(hu/2^{j+1})` with `h` odd, of total weight `≤ j + 2`**
(the paper: `|r̂_j(h)| = 2^{-j}/|sin(πh/2^{j+1})|`, `Σ_h |r̂_j(h)| ≤ 2 + j ln 2`). -/
theorem oddExp_rj (j : ℕ) : OddExp (j + 1) (fun u => (rj u j : ℂ)) (j + 2) := by
  set N := 2 ^ (j + 1) with hNdef
  set B := 2 ^ j with hBdef
  have hB : 0 < B := by positivity
  have hN : 0 < N := by positivity
  have hNB : N = 2 * B := by rw [hNdef, hBdef, pow_succ]; ring
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  set c : ℕ → ℂ := fun h =>
    (1 / N : ℂ) * ∑ v ∈ range N, (rj v j : ℂ) * ee (-((h : ℝ) * v / N)) with hc
  have hper : ∀ u, (rj u j : ℂ) = (rj (u % N) j : ℂ) := by
    intro u; unfold rj; rw [hNdef, bit_mod_two_pow (by omega : j < j + 1)]
  have hsplit : ∀ h : ℕ, ∑ v ∈ range N, (rj v j : ℂ) * ee (-((h : ℝ) * v / N)) =
      (1 - ee (-((h : ℝ) * B / N))) * ∑ w ∈ range B, ee (-((h : ℝ) / N)) ^ w := by
    intro h
    rw [hNB, two_mul, sum_range_add, sub_mul, one_mul, mul_sum, sub_eq_add_neg, ← sum_neg_distrib]
    congr 1
    · refine sum_congr rfl (fun v hv => ?_)
      have hb : bit v j = 0 := by rw [bit, Nat.div_eq_of_lt (mem_range.1 hv)]
      rw [rj, hb, ← ee_mul_nat]; push_cast
      simp only [mul_zero, sub_zero, one_mul]; congr 1; ring
    · refine sum_congr rfl (fun w hw => ?_)
      have hb : bit (B + w) j = 1 := by
        unfold bit
        rw [← hBdef, add_comm, Nat.add_div_right _ hB, Nat.div_eq_of_lt (mem_range.1 hw)]
      rw [rj, hb, ← ee_mul_nat, ← ee_add,
        show (-((h : ℝ) * ((B + w : ℕ) : ℝ) / ((B + B : ℕ) : ℝ))) =
          -((h : ℝ) * (B : ℝ) / ((B + B : ℕ) : ℝ)) + (w : ℝ) * -((h : ℝ) / ((B + B : ℕ) : ℝ)) by
          push_cast; ring]
      push_cast; ring
  have hBN : ∀ h : ℕ, ee (-((h : ℝ) * B / N)) = (-1) ^ h := by
    intro h
    have : -((h : ℝ) * B / N) = h * (-(1 / 2)) := by
      rw [hNB]; push_cast; field_simp
    rw [this, ee_mul_nat]
    congr 1
    rw [show (-(1 / 2 : ℝ)) = (1 / 2) + ((-1 : ℤ) : ℝ) by push_cast; ring, ee_add, ee_half,
      UstarTypeIIa.ee_intCast]; ring
  refine ⟨c, fun u => ?_, fun h he => ?_, ?_⟩
  · exact dft_inversion hN (fun u => (rj u j : ℂ)) hper u
  · simp only [hc]; rw [hsplit, hBN, he.neg_one_pow]; simp
  · -- the odd coefficients
    have hodd : ∀ i < B, ‖c (2 * i + 1)‖ ≤ 1 / (2 * i + 1) + 1 / (2 * ((B - 1 - i : ℕ) : ℝ) + 1) := by
      intro i hi
      set h := 2 * i + 1 with hh
      have hhN : h < N := by omega
      set z := ee (-((h : ℝ) / N)) with hz
      have hzn : ‖z‖ = 1 := norm_ee _
      obtain ⟨hsin, hinv⟩ := UstarTypeI.inv_sin_le (Λ := N) (h := h) (by omega) hhN
      have hz1 : ‖z - 1‖ = 2 * Real.sin (Real.pi * (h / N)) := by
        rw [hz, norm_ee_sub_one, show Real.pi * -((h : ℝ) / N) = -(Real.pi * (h / N)) by ring,
          Real.sin_neg, abs_neg, abs_of_pos hsin]
      have hz1' : z ≠ 1 := by
        intro h1; rw [h1, sub_self, norm_zero] at hz1; linarith
      have hodd' : (-1 : ℂ) ^ h = -1 := (odd_two_mul_add_one i).neg_one_pow
      have hcn : ‖c h‖ ≤ (2 / N) * (Real.sin (Real.pi * (h / N)))⁻¹ := by
        simp only [hc]
        rw [hsplit, hBN, hodd', norm_mul, norm_mul]
        have hNC : ‖(1 / N : ℂ)‖ = 1 / N := by rw [norm_div, norm_one]; simp
        have h2 : ‖(1 : ℂ) - -1‖ = 2 := by norm_num
        rw [hNC, h2]
        have hg := DigitSums.norm_geom_le hzn hz1' B
        rw [hz1] at hg
        calc 1 / (N : ℝ) * (2 * ‖∑ w ∈ range B, z ^ w‖) ≤ 1 / N * (2 * (2 / (2 * Real.sin (Real.pi * (h / N))))) := by
              gcongr
          _ = _ := by field_simp
      refine hcn.trans ?_
      have hNh : ((N : ℝ) - h) = 2 * ((B - 1 - i : ℕ) : ℝ) + 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), hNB]; push_cast; rw [hh]; push_cast; ring
      have hhR : (h : ℝ) = 2 * i + 1 := by rw [hh]; push_cast; ring
      calc 2 / (N : ℝ) * (Real.sin (Real.pi * (h / N)))⁻¹
          ≤ 2 / N * (N / (2 * h) + N / (2 * ((N : ℝ) - h))) :=
            mul_le_mul_of_nonneg_left hinv (by positivity)
        _ = 1 / h + 1 / ((N : ℝ) - h) := by
            have : (0 : ℝ) < (N : ℝ) - h := by
              have : (h : ℝ) < N := by exact_mod_cast hhN
              linarith
            field_simp
        _ = _ := by rw [hNh, hhR]
    rw [show (2 : ℕ) ^ (j + 1) = 2 * B by rw [hBdef, pow_succ]; ring,
      D5FromUstarProof.sum_range_two_mul]
    have hev : ∀ i, c (2 * i) = 0 := by
      intro i; simp only [hc]; rw [hsplit, hBN, (even_two_mul i).neg_one_pow]; simp
    simp_rw [hev, norm_zero, zero_add]
    calc ∑ i ∈ range B, ‖c (2 * i + 1)‖
        ≤ ∑ i ∈ range B, (1 / (2 * (i : ℝ) + 1) + 1 / (2 * ((B - 1 - i : ℕ) : ℝ) + 1)) :=
          sum_le_sum (fun i hi => hodd i (mem_range.1 hi))
      _ = 2 * ∑ i ∈ range B, (1 : ℝ) / (2 * i + 1) := by
          rw [sum_add_distrib, two_mul]
          congr 1
          exact sum_range_reflect (fun i : ℕ => (1 : ℝ) / (2 * (i : ℝ) + 1)) B
      _ ≤ 2 * (1 + (j : ℝ) / 2) := by
          rw [hBdef]; exact mul_le_mul_of_nonneg_left (odd_harmonic j) (by norm_num)
      _ = j + 2 := by ring

theorem OddExp.hasExp {k : ℕ} {F : ℕ → ℂ} {M : ℝ} (h : OddExp k F M) : HasExp (2 ^ k) F M := by
  obtain ⟨c, hc, -, hn⟩ := h
  exact ⟨c, fun u => by rw [hc u], hn⟩

/-- Odd frequencies modulo `2^k` times any frequencies modulo `2^{k-1}` are odd frequencies
modulo `2^k`. -/
theorem OddExp.mul {k : ℕ} (hk : 1 ≤ k) {F G : ℕ → ℂ} {M M' : ℝ} (h1 : OddExp k F M)
    (h2 : HasExp (2 ^ (k - 1)) G M') : OddExp k (fun u => F u * G u) (M * M') := by
  classical
  obtain ⟨c, hc, hce, hn⟩ := h1
  obtain ⟨d, hd, hm⟩ := h2
  set N := 2 ^ k with hN
  set N' := 2 ^ (k - 1) with hN'
  have hN0 : 0 < N := by positivity
  have hNN : N = 2 * N' := by rw [hN, hN', ← pow_succ']; congr 1; omega
  set P := range N ×ˢ range N' with hP
  set f : ℕ × ℕ → ℕ := fun p => (p.1 + 2 * p.2) % N with hf
  have hfm : ∀ p ∈ P, f p ∈ range N := fun p _ => mem_range.2 (Nat.mod_lt _ hN0)
  refine ⟨fun g => ∑ p ∈ P.filter (fun p => f p = g), c p.1 * d p.2, fun u => ?_, ?_, ?_⟩
  · dsimp only
    rw [hc u, hd u, sum_mul_sum, ← sum_product']
    have key : ∀ g ∈ range N, (∑ p ∈ P.filter (fun p => f p = g), c p.1 * d p.2) *
        ee ((g : ℝ) * u / (N : ℕ)) = ∑ p ∈ P.filter (fun p => f p = g),
          c p.1 * ee ((p.1 : ℝ) * u / (N : ℕ)) * (d p.2 * ee ((p.2 : ℝ) * u / N')) := by
      intro g _
      rw [sum_mul]
      refine sum_congr rfl fun p hp => ?_
      rw [mem_filter] at hp
      rw [← hp.2, hf]
      dsimp only
      rw [ee_mod_mul hN0]
      have hN'R : (N' : ℝ) ≠ 0 := by positivity
      rw [show (((p.1 + 2 * p.2 : ℕ) : ℝ) * u / (N : ℕ)) = (p.1 : ℝ) * u / (N : ℕ) +
          (p.2 : ℝ) * u / N' by rw [hNN]; push_cast; field_simp, ee_add]
      ring
    rw [sum_congr rfl key, sum_fiberwise_of_maps_to hfm]
  · intro g hg
    refine sum_eq_zero (fun p hp => ?_)
    rw [mem_filter] at hp
    have h1 : Even (p.1 + 2 * p.2) := by
      have := Nat.mod_add_div (p.1 + 2 * p.2) N
      have hfg : (p.1 + 2 * p.2) % N = g := hp.2
      rw [← this, hfg, hNN]
      exact hg.add (by rw [mul_assoc]; exact even_two_mul _)
    have h2 : Even p.1 := by
      have := (Nat.even_add.1 h1).2 (even_two_mul _); exact this
    rw [hce _ h2, zero_mul]
  · calc ∑ g ∈ range N, ‖∑ p ∈ P.filter (fun p => f p = g), c p.1 * d p.2‖
        ≤ ∑ g ∈ range N, ∑ p ∈ P.filter (fun p => f p = g), ‖c p.1‖ * ‖d p.2‖ :=
          sum_le_sum fun g _ => (norm_sum_le _ _).trans (by simp_rw [norm_mul]; rfl)
      _ = ∑ p ∈ P, ‖c p.1‖ * ‖d p.2‖ := sum_fiberwise_of_maps_to hfm _
      _ = (∑ h ∈ range N, ‖c h‖) * ∑ h ∈ range N', ‖d h‖ := by
          rw [hP, sum_product, sum_mul_sum]
      _ ≤ M * M' := mul_le_mul hn hm (sum_nonneg fun _ _ => norm_nonneg _)
          ((sum_nonneg fun _ _ => norm_nonneg _).trans hn)

/-- **`r_J` for `J ≠ ∅`** is a combination of phases `e(au/2^k)`, `k = max J + 1`, `a` odd, with
total weight `≤ Π_{j ∈ J} (j + 2)`. -/
theorem oddExp_rJ (J : Finset ℕ) (hne : J.Nonempty) :
    OddExp (J.max' hne + 1) (fun u => (rJ J u : ℂ)) (∏ j ∈ J, ((j : ℝ) + 2)) := by
  set jm := J.max' hne with hjm
  have hmem : jm ∈ J := J.max'_mem hne
  have hG : HasExp (2 ^ jm) (fun u => ∏ j ∈ J.erase jm, (rj u j : ℂ))
      (∏ j ∈ J.erase jm, ((j : ℝ) + 2)) := by
    apply HasExp.prod (by positivity)
    intro j hj
    have hlt : j < jm := lt_of_le_of_ne (J.le_max' j (mem_of_mem_erase hj)) (ne_of_mem_erase hj)
    have := (oddExp_rj j).hasExp
    push_cast at this
    exact this.lift_pow (by omega)
  have h := (oddExp_rj jm).mul (by omega) (by simpa using hG)
  have e : (fun u => (rJ J u : ℂ)) = fun u => (rj u jm : ℂ) * ∏ j ∈ J.erase jm, (rj u j : ℂ) := by
    funext u; unfold rJ; push_cast
    exact (mul_prod_erase J (fun i => ((rj u i : ℝ) : ℂ)) hmem).symm
  rw [e, ← mul_prod_erase J (fun j => ((j : ℝ) + 2)) hmem]
  push_cast at h ⊢
  exact h

/-- A Walsh correlation through the phases: if every `|Σ w(n) e(an/2^k)|`, `a` odd, `a < 2^k`, is at
most `B`, then `|Σ w F| ≤ M B` for `F` with an odd expansion of weight `M`. -/
theorem OddExp.correl {k : ℕ} {F : ℕ → ℂ} {M : ℝ} (h : OddExp k F M) (P : Finset ℕ)
    (w : ℕ → ℂ) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ a : ℕ, a < 2 ^ k → Odd a → ‖∑ n ∈ P, w n * ee ((a : ℝ) * n / (2 ^ k : ℕ))‖ ≤ B) :
    ‖∑ n ∈ P, w n * F n‖ ≤ M * B := by
  obtain ⟨c, hc, hce, hn⟩ := h
  have e : ∑ n ∈ P, w n * F n = ∑ h ∈ range (2 ^ k), c h *
      ∑ n ∈ P, w n * ee ((h : ℝ) * n / (2 ^ k : ℕ)) := by
    simp_rw [hc, mul_sum]; rw [sum_comm]
    exact sum_congr rfl (fun h _ => sum_congr rfl (fun n _ => by ring))
  rw [e]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ h ∈ range (2 ^ k), ‖c h * ∑ n ∈ P, w n * ee ((h : ℝ) * n / (2 ^ k : ℕ))‖
      ≤ ∑ h ∈ range (2 ^ k), ‖c h‖ * B := by
        refine sum_le_sum (fun h hh => ?_)
        rw [norm_mul]
        rcases Nat.even_or_odd h with he | ho
        · rw [hce h he, norm_zero, zero_mul, zero_mul]
        · exact mul_le_mul_of_nonneg_left (hB h (mem_range.1 hh) ho) (norm_nonneg _)
    _ = (∑ h ∈ range (2 ^ k), ‖c h‖) * B := by rw [sum_mul]
    _ ≤ M * B := mul_le_mul_of_nonneg_right hn hB0

open DigitSums.D5E34B in
/-- **Step (b)** of the proof of `thm:e34-L` (with `Λ` in place of `log p`): for
`∅ ≠ J ⊆ D = {w-1, …, ℓ-3-2w-λ_L}`,
`|Σ_{n ∈ 𝔅_L} Λ(n) c(T(n)) r_J(n)| ≤ ℓ^{|J|} · 30 L³ 2^{L-w/2}`
(Theorem `thm:e34-B` applied to each phase of `r_J`). -/
theorem walsh_correl {c : ℕ → ℂ} (hc : ∀ t, ‖c t‖ ≤ 1) {L w ℓ : ℕ}
    (hL : 100 ≤ L) (hw2 : 2 ≤ w) (hwL : (w : ℝ) ≤ L / 20) (hℓ : (L : ℝ) / 2 + 2 + 2 * w ≤ ℓ)
    (hℓL : ℓ + 7 ≤ L) (J : Finset ℕ) (hJ : J ⊆ Icc (w - 1) (ℓ - 3 - 2 * w - lamL L))
    (hne : J.Nonempty) :
    ‖∑ n ∈ Ioc (2 ^ (L - 1)) (2 ^ L), ((ArithmeticFunction.vonMangoldt n : ℂ) * c (n / 2 ^ ℓ)) *
        (rJ J n : ℂ)‖ ≤
      (ℓ : ℝ) ^ J.card * (30 * (L : ℝ) ^ 3 * (2 : ℝ) ^ ((L : ℝ) - (w : ℝ) / 2)) := by
  have hmax := J.max'_mem hne
  have hjm := hJ hmax
  rw [mem_Icc] at hjm
  have hℓ' : L + 4 + 4 * w ≤ 2 * ℓ := by
    have : ((L + 4 + 4 * w : ℕ) : ℝ) ≤ ((2 * ℓ : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have hprod : ∏ j ∈ J, ((j : ℝ) + 2) ≤ (ℓ : ℝ) ^ J.card := by
    rw [← prod_const]
    apply Finset.prod_le_prod₀ (fun j _ => by positivity)
    intro j hj
    have := hJ hj; rw [mem_Icc] at this
    have : j + 2 ≤ ℓ := by omega
    exact_mod_cast this
  have hB0 : 0 ≤ 30 * (L : ℝ) ^ 3 * (2 : ℝ) ^ ((L : ℝ) - (w : ℝ) / 2) := by positivity
  refine le_trans ((oddExp_rJ J hne).correl _ _ hB0 (fun a ha hodd => ?_))
    (mul_le_mul_of_nonneg_right hprod hB0)
  have hk : ((J.max' hne + 1 : ℕ) : ℤ) ≤ min ((ℓ : ℤ) - 2) ((L : ℤ) - 9) - 2 * w - lamL L := by
    have := hjm.2; omega
  have hB := thm_e34_B hc (a := (a : ℤ)) (by exact_mod_cast hodd) (k := J.max' hne + 1) hL
    (by omega) hwL hℓ (by omega) (by omega) hk
  refine le_trans (le_of_eq (congrArg norm (sum_congr rfl (fun n _ => ?_)))) hB
  simp only [Int.cast_natCast, Nat.cast_pow, Nat.cast_ofNat]

end DigitSums.D5E34L

#print axioms DigitSums.D5E34L.moment_transfer
#print axioms DigitSums.D5E34L.moment_method
#print axioms DigitSums.D5E34L.oddExp_rj
#print axioms DigitSums.D5E34L.OddExp.mul
#print axioms DigitSums.D5E34L.oddExp_rJ
#print axioms DigitSums.D5E34L.OddExp.correl
#print axioms DigitSums.D5E34L.walsh_correl
