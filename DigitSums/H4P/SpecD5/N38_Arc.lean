import Mathlib
import DigitSums.H4P.SpecD5.LMS_KernelWindow

/-!
# N3.8 `lem:arc` (Paper 4, app:lms): the arc lemma (Q13045)

Source: `series/H4/Paper-4-rebuild-1220.tex`, `\begin{lemma}[Arc lemma]\label{lem:arc}`.

Statement formalised (window convention `Gw`: `m-U < n ≤ m`, the same norms as the paper's
`m < n ≤ m+U` after the shift `m ↦ m+U`; `Wsq s a N U = ∑_{m<N+U} |Gw s a U m|² = ‖W_U[a]‖²`).

Inputs (all named hypotheses, no axioms):
* `SelbergNode C1`   : N3.6, `lem:selberg` (Paper 4, same appendix); proved there from GRH for Dirichlet
                       L-functions (house rule: counts as proved); here a hypothesis node as instructed.
* `GaussBound`       : `|τ(ψ̄)| ≤ √q` for every character mod `q` (imprimitive included); classical
                       (Davenport, *Multiplicative Number Theory*, Ch. 9, via τ(ψ)=μ(q/f)ψ*(q/f)τ(ψ*)).
* `GaussTrivial`     : `τ(ψ̄₀) = μ(q)` (Ramanujan sum `c_q(1)`); classical (Davenport, Ch. 9 / Ch. 4).
-/

open Finset Real
open H4P.SpecHL H4P.HL.D.G10

namespace H4P.SpecD5.LMS
namespace Arc

open scoped Classical

/-! ### Window operator is linear -/

lemma Gw_add (s : Finset ℕ) (c d : ℕ → ℂ) (h m : ℕ) :
    Gw s (fun n => c n + d n) h m = Gw s c h m + Gw s d h m := by
  unfold Gw; rw [← sum_add_distrib]

lemma Gw_sub (s : Finset ℕ) (c d : ℕ → ℂ) (h m : ℕ) :
    Gw s (fun n => c n - d n) h m = Gw s c h m - Gw s d h m := by
  unfold Gw; rw [← sum_sub_distrib]

lemma Gw_smul (s : Finset ℕ) (r : ℂ) (c : ℕ → ℂ) (h m : ℕ) :
    Gw s (fun n => r * c n) h m = r * Gw s c h m := by
  unfold Gw; rw [mul_sum]

lemma Gw_sum {ι : Type*} (T : Finset ι) (s : Finset ℕ) (c : ι → ℕ → ℂ) (h m : ℕ) :
    Gw s (fun n => ∑ i ∈ T, c i n) h m = ∑ i ∈ T, Gw s (c i) h m := by
  unfold Gw; rw [sum_comm]

/-! ### Gauss sums and the additive character -/

noncomputable def tau {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) : ℂ :=
  ∑ b : ZMod q, ψ⁻¹ b * ZMod.stdAddChar b

/-- `e(k/q) = stdAddChar (k mod q)`. -/
lemma e_int_div (q : ℕ) [NeZero q] (k : ℤ) :
    e ((k : ℝ) / q) = ZMod.stdAddChar (k : ZMod q) := by
  rw [ZMod.stdAddChar_coe]; unfold e; congr 1; push_cast; ring

/-- Orthogonality (the Gauss-sum expansion of `e(c/q)` for a unit `c`). -/
lemma orth (q : ℕ) [NeZero q] (c : ZMod q) (hc : IsUnit c) :
    ∑ ψ : DirichletCharacter ℂ q, tau ψ * ψ c = (q.totient : ℂ) * ZMod.stdAddChar c := by
  unfold tau
  simp_rw [sum_mul]
  rw [sum_comm]
  have key : ∀ b : ZMod q, ∑ ψ : DirichletCharacter ℂ q, ψ⁻¹ b * ZMod.stdAddChar b * ψ c
      = if b = c then (q.totient : ℂ) * ZMod.stdAddChar c else 0 := by
    intro b
    by_cases hb : IsUnit b
    · obtain ⟨u, rfl⟩ := hb
      have h1 : ∀ ψ : DirichletCharacter ℂ q, ψ⁻¹ (u : ZMod q) * ZMod.stdAddChar (u : ZMod q) * ψ c
          = ZMod.stdAddChar (u : ZMod q) * ψ ((u⁻¹ : (ZMod q)ˣ) * c) := by
        intro ψ
        rw [MulChar.inv_apply, Ring.inverse_unit, map_mul]; ring
      simp_rw [h1]
      rw [← mul_sum, DirichletCharacter.sum_characters_eq]
      by_cases hbc : (u : ZMod q) = c
      · have : ((u⁻¹ : (ZMod q)ˣ) : ZMod q) * c = 1 := by rw [← hbc]; simp
        simp [this, hbc, mul_comm]
      · have : ((u⁻¹ : (ZMod q)ˣ) : ZMod q) * c ≠ 1 := by
          intro h; apply hbc
          have := congrArg (fun x => (u : ZMod q) * x) h
          simpa [← mul_assoc] using this.symm
        simp [this, hbc]
    · have hb0 : ∀ ψ : DirichletCharacter ℂ q, ψ⁻¹ b = 0 := fun ψ => MulChar.map_nonunit _ hb
      have hbc : b ≠ c := fun h => hb (h ▸ hc)
      simp [hb0, hbc]
  simp_rw [key]
  rw [sum_ite_eq' univ c]
  simp

/-! ### The sequences of the lemma -/

noncomputable def zSeq {q : ℕ} (ψ : DirichletCharacter ℂ q) (n : ℕ) : ℂ :=
  (ArithmeticFunction.vonMangoldt n : ℂ) * ψ (n : ZMod q) - (if ψ = 1 then 1 else 0)

/-- `Λ(n) e(nα)` with `α = a/q + η`. -/
noncomputable def aSeq (q : ℕ) (a : ℤ) (η : ℝ) (n : ℕ) : ℂ :=
  (ArithmeticFunction.vonMangoldt n : ℂ) * e ((n : ℝ) * ((a : ℝ) / q + η))

/-- `e(nη)`. -/
noncomputable def tSeq (η : ℝ) (n : ℕ) : ℂ := e ((n : ℝ) * η)

/-- the part of `a^{(α)}` on `(n,q) > 1`. -/
noncomputable def piSeq (q : ℕ) (a : ℤ) (η : ℝ) (n : ℕ) : ℂ :=
  if Nat.Coprime n q then 0 else aSeq q a η n

/-- The pointwise Gauss-sum decomposition (displayed formula in the proof of `lem:arc`). -/
theorem decomp (q : ℕ) [NeZero q] (hG2 : ∀ (q : ℕ) [NeZero q], tau (1 : DirichletCharacter ℂ q) = (ArithmeticFunction.moebius q : ℂ))
    (a : ℤ) (ha : Int.gcd a q = 1) (η : ℝ) (n : ℕ) :
    aSeq q a η n =
      ((ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)) * tSeq η n
      + (q.totient : ℂ)⁻¹ * ∑ ψ : DirichletCharacter ℂ q,
          tau ψ * ψ (a : ZMod q) * (zSeq ψ n * tSeq η n)
      + piSeq q a η n := by
  have hφ : (q.totient : ℂ) ≠ 0 := by
    have : 0 < q.totient := Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
    exact_mod_cast this.ne'
  have hau : IsUnit (a : ZMod q) := by
    rw [ZMod.isUnit_intCast_iff_isCoprime, Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]
    exact ha
  have hsplit : ∀ ψ : DirichletCharacter ℂ q,
      tau ψ * ψ (a : ZMod q) * (zSeq ψ n * tSeq η n)
        = tau ψ * ψ (a : ZMod q) * ((ArithmeticFunction.vonMangoldt n : ℂ) * ψ (n : ZMod q)) * tSeq η n
          - tau ψ * ψ (a : ZMod q) * (if ψ = 1 then 1 else 0) * tSeq η n := by
    intro ψ; unfold zSeq; ring
  simp_rw [hsplit]
  rw [sum_sub_distrib]
  have h2 : ∑ ψ : DirichletCharacter ℂ q,
      tau ψ * ψ (a : ZMod q) * (if ψ = 1 then (1 : ℂ) else 0) * tSeq η n
        = (ArithmeticFunction.moebius q : ℂ) * tSeq η n := by
    simp_rw [mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
    rw [sum_ite_eq' univ (1 : DirichletCharacter ℂ q)]
    simp [hG2 q, MulChar.one_apply hau]
  rw [h2]
  by_cases hn : Nat.Coprime n q
  · have hnu : IsUnit (n : ZMod q) := (ZMod.isUnit_iff_coprime n q).mpr hn
    have h3 : ∑ ψ : DirichletCharacter ℂ q,
        tau ψ * ψ (a : ZMod q) * ((ArithmeticFunction.vonMangoldt n : ℂ) * ψ (n : ZMod q)) * tSeq η n
        = (ArithmeticFunction.vonMangoldt n : ℂ) * tSeq η n *
            ∑ ψ : DirichletCharacter ℂ q, tau ψ * ψ ((a : ZMod q) * (n : ZMod q)) := by
      rw [mul_sum]; refine sum_congr rfl (fun ψ _ => ?_); rw [map_mul]; ring
    rw [h3, orth q _ (hau.mul hnu)]
    have h4 : e ((n : ℝ) * ((a : ℝ) / q + η)) =
        ZMod.stdAddChar ((a : ZMod q) * (n : ZMod q)) * e ((n : ℝ) * η) := by
      have : (n : ℝ) * ((a : ℝ) / q + η) = (((n * a : ℤ)) : ℝ) / q + (n : ℝ) * η := by
        push_cast; ring
      rw [this, DigitSums.H4P.HL.C.e_add, e_int_div]
      push_cast; rw [mul_comm (n : ZMod q) (a : ZMod q)]
    unfold aSeq piSeq tSeq
    rw [if_pos hn, h4]
    field_simp
    ring
  · have h0 : ∀ ψ : DirichletCharacter ℂ q, ψ (n : ZMod q) = 0 := fun ψ =>
      MulChar.map_nonunit _ (fun h => hn ((ZMod.isUnit_iff_coprime n q).mp h))
    simp only [h0, mul_zero, zero_mul, sum_const_zero]
    unfold piSeq tSeq; rw [if_neg hn]
    field_simp
    ring

/-! ### `ℓ¹` bound for window sums -/

theorem Wsq_le_l1 (s : Finset ℕ) (N : ℕ) (hs : s ⊆ range N) (c : ℕ → ℂ) (U : ℕ) :
    Wsq s c N U ≤ U * (∑ n ∈ s, ‖c n‖) ^ 2 := by
  set F : ℝ := ∑ n ∈ s, ‖c n‖ with hF
  set S : ℕ → ℝ := fun m => ∑ n ∈ s.filter (fun n => n ≤ m ∧ m < n + U), ‖c n‖ with hS
  have hS0 : ∀ m, 0 ≤ S m := fun m => sum_nonneg (fun _ _ => norm_nonneg _)
  have hSF : ∀ m, S m ≤ F := fun m =>
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => norm_nonneg _)
  have h1 : ∀ m, ‖Gw s c U m‖ ^ 2 ≤ F * S m := by
    intro m
    have hn : ‖Gw s c U m‖ ≤ S m := norm_sum_le _ _
    calc ‖Gw s c U m‖ ^ 2 ≤ S m ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hn 2
      _ = S m * S m := sq _
      _ ≤ F * S m := mul_le_mul_of_nonneg_right (hSF m) (hS0 m)
  have hsum : ∑ m ∈ range (N + U), S m = U * F := by
    simp only [hS]
    simp_rw [sum_filter]
    rw [sum_comm]
    rw [hF, mul_sum]
    refine sum_congr rfl (fun n hn => ?_)
    have hnN : n < N := mem_range.mp (hs hn)
    have : ∑ m ∈ range (N + U), (if n ≤ m ∧ m < n + U then ‖c n‖ else 0) =
        ∑ m ∈ Ico n (n + U), ‖c n‖ := by
      rw [← sum_filter]
      congr 1
      ext m; simp only [mem_filter, mem_range, mem_Ico]; omega
    rw [this]; simp
  calc Wsq s c N U = ∑ m ∈ range (N + U), ‖Gw s c U m‖ ^ 2 := rfl
    _ ≤ ∑ m ∈ range (N + U), F * S m := sum_le_sum (fun m _ => h1 m)
    _ = F * (U * F) := by rw [← mul_sum, hsum]
    _ = U * F ^ 2 := by ring

/-! ### Prime powers dividing `q` in `(X, 4X]` -/

lemma norm_e1 (x : ℝ) : ‖e x‖ = 1 := by
  rw [e_eq_exp_I]; exact Complex.norm_exp_I_mul_ofReal _ |>.trans rfl

lemma norm_piSeq (q : ℕ) (a : ℤ) (η : ℝ) (n : ℕ) :
    ‖piSeq q a η n‖ = if Nat.Coprime n q then 0 else ArithmeticFunction.vonMangoldt n := by
  unfold piSeq aSeq
  split_ifs with h
  · simp
  · rw [norm_mul, norm_e1, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]

lemma two_mul_le_of_lt {p x y : ℕ} (hp : p.Prime) (hx : IsPrimePow x) (hy : IsPrimePow y)
    (hx' : x.minFac = p) (hy' : y.minFac = p) (hxy : x < y) : 2 * x ≤ y := by
  obtain ⟨r, k, hr, hk, rfl⟩ := (isPrimePow_nat_iff x).mp hx
  obtain ⟨r', l, hr', hl, rfl⟩ := (isPrimePow_nat_iff y).mp hy
  rw [Nat.Prime.pow_minFac hr hk.ne'] at hx'
  rw [Nat.Prime.pow_minFac hr' hl.ne'] at hy'
  rw [hx', hy'] at hxy ⊢
  have hkl : k < l := (Nat.pow_lt_pow_iff_right hp.one_lt).mp hxy
  calc 2 * p ^ k ≤ p * p ^ k := Nat.mul_le_mul_right _ hp.two_le
    _ = p ^ (k + 1) := by ring
    _ ≤ p ^ l := Nat.pow_le_pow_right hp.pos hkl

lemma card_fiber_le_two (X p : ℕ) (hp : p.Prime) :
    ((Ioc X (4 * X)).filter (fun n => IsPrimePow n ∧ n.minFac = p)).card ≤ 2 := by
  by_contra hcon
  rw [not_le] at hcon
  obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card.mp hcon
  simp only [mem_filter, mem_Ioc] at hx hy hz
  have h2 : ∀ u v : ℕ, (IsPrimePow u ∧ u.minFac = p) → (IsPrimePow v ∧ v.minFac = p) → u < v → 2 * u ≤ v :=
    fun u v hu hv huv => two_mul_le_of_lt hp hu.1 hv.1 hu.2 hv.2 huv
  have := h2 x y hx.2 hy.2
  have := h2 x z hx.2 hz.2
  have := h2 y x hy.2 hx.2
  have := h2 y z hy.2 hz.2
  have := h2 z x hz.2 hx.2
  have := h2 z y hz.2 hy.2
  omega

theorem sum_pi_le (X q : ℕ) (hq : 1 ≤ q) :
    ∑ n ∈ Ioc X (4 * X), (if Nat.Coprime n q then (0:ℝ) else ArithmeticFunction.vonMangoldt n)
      ≤ 2 * Real.log q := by
  set T := (Ioc X (4 * X)).filter (fun n => IsPrimePow n ∧ ¬ Nat.Coprime n q) with hT
  have h1 : ∑ n ∈ Ioc X (4 * X), (if Nat.Coprime n q then (0:ℝ) else ArithmeticFunction.vonMangoldt n)
      = ∑ n ∈ T, Real.log (n.minFac : ℝ) := by
    rw [hT, sum_filter]
    refine sum_congr rfl (fun n _ => ?_)
    rw [ArithmeticFunction.vonMangoldt_apply]
    by_cases h1 : Nat.Coprime n q <;> by_cases h2 : IsPrimePow n <;> simp [h1, h2]
  have hmaps : ∀ n ∈ T, n.minFac ∈ q.primeFactors := by
    intro n hn
    simp only [hT, mem_filter, mem_Ioc] at hn
    obtain ⟨_, hpp, hnc⟩ := hn
    obtain ⟨r, k, hr, hk, rfl⟩ := (isPrimePow_nat_iff n).mp hpp
    rw [Nat.Prime.pow_minFac hr hk.ne']
    obtain ⟨t, ht, htn, htq⟩ := (Nat.Prime.not_coprime_iff_dvd).mp hnc
    have : t = r := (Nat.prime_dvd_prime_iff_eq ht hr).mp (ht.dvd_of_dvd_pow htn)
    subst this
    exact Nat.mem_primeFactors.mpr ⟨ht, htq, by omega⟩
  rw [h1, ← sum_fiberwise_of_maps_to hmaps]
  have h2 : ∀ p ∈ q.primeFactors, ∑ n ∈ T.filter (fun n => n.minFac = p), Real.log (n.minFac : ℝ)
      ≤ 2 * Real.log p := by
    intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hcard : (T.filter (fun n => n.minFac = p)).card ≤ 2 := by
      refine le_trans (card_le_card ?_) (card_fiber_le_two X p hpp)
      intro n hn
      simp only [hT, mem_filter] at hn ⊢
      exact ⟨hn.1.1, hn.1.2.1, hn.2⟩
    calc ∑ n ∈ T.filter (fun n => n.minFac = p), Real.log (n.minFac : ℝ)
        = ∑ n ∈ T.filter (fun n => n.minFac = p), Real.log (p : ℝ) := by
          refine sum_congr rfl (fun n hn => ?_)
          rw [(mem_filter.mp hn).2]
      _ = (T.filter (fun n => n.minFac = p)).card * Real.log p := by simp
      _ ≤ 2 * Real.log p := by
          have : (0:ℝ) ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) this
  calc ∑ p ∈ q.primeFactors, ∑ n ∈ T.filter (fun n => n.minFac = p), Real.log (n.minFac : ℝ)
      ≤ ∑ p ∈ q.primeFactors, 2 * Real.log p := sum_le_sum h2
    _ = 2 * Real.log (∏ p ∈ q.primeFactors, (p : ℝ)) := by
        rw [← mul_sum, Real.log_prod]
        intro p hp
        exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
    _ ≤ 2 * Real.log q := by
        have hprod : (∏ p ∈ q.primeFactors, (p : ℝ)) ≤ q := by
          have h := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd q)
          have h' : ((∏ p ∈ q.primeFactors, p : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast h
          rwa [Nat.cast_prod] at h'
        have hpos : 0 < ∏ p ∈ q.primeFactors, (p : ℝ) :=
          prod_pos (fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos)
        have := Real.log_le_log hpos hprod
        linarith

/-! ### The three input nodes (named hypotheses) -/

/-- **N3.6 `lem:selberg`** (hypothesis node; Paper 4 app:lms, proved there from GRH for Dirichlet
`L`-functions): `‖W_{U₁}[z_ψ]‖² ≤ C₁ U₁ X log⁴(2X)` for `q ≤ X`, `1 ≤ U₁ ≤ X`, with
`z_ψ(n) = Λ(n)ψ(n) − δ_ψ` on `X < n ≤ 4X`. -/
def SelbergNode (C1 : ℝ) : Prop :=
  ∀ (X q : ℕ), 2 ≤ X → 1 ≤ q → q ≤ X → ∀ ψ : DirichletCharacter ℂ q, ∀ U1 : ℕ, 1 ≤ U1 → U1 ≤ X →
    Wsq (Ioc X (4 * X)) (zSeq ψ) (4 * X + 1) U1 ≤ C1 * U1 * X * (Real.log (2 * X)) ^ 4

/-- `|τ(ψ̄)| ≤ √q` for every character `ψ` mod `q` (imprimitive included). Classical. -/
def GaussBound : Prop :=
  ∀ (q : ℕ) [NeZero q] (ψ : DirichletCharacter ℂ q), ‖tau ψ‖ ≤ Real.sqrt q

/-- `τ(ψ̄₀) = μ(q)`. Classical (Ramanujan sum `c_q(1)`). -/
def GaussTrivial : Prop :=
  ∀ (q : ℕ) [NeZero q], tau (1 : DirichletCharacter ℂ q) = (ArithmeticFunction.moebius q : ℂ)

/-! ### Choice of the scale `2^k` in the kernel lemma -/

lemma exists_scale (U : ℕ) (hU : 2 ≤ U) (η : ℝ) (hη : |η| ≤ 1 / 2) :
    ∃ k : ℕ, 2 * 2 ^ k ≤ U ∧ (2 : ℝ) ^ k * |η| ≤ 1 ∧ (1 : ℝ) / 2 ^ k ≤ 4 * (1 / U + |η|) := by
  classical
  let P : ℕ → Prop := fun k => 2 * 2 ^ k ≤ U ∧ (2 : ℝ) ^ k * |η| ≤ 1
  have hP0 : P 0 := ⟨by simpa using hU, by simpa using (by linarith : |η| ≤ 1)⟩
  set k := Nat.findGreatest P U with hk
  have hPk : P k := Nat.findGreatest_spec (P := P) (Nat.zero_le U) hP0
  have hk1 : ¬ P (k + 1) := by
    intro h
    have hle : k + 1 ≤ U := by
      have : k + 1 < 2 ^ (k + 1) := Nat.lt_two_pow_self
      have := h.1; omega
    exact absurd (Nat.le_findGreatest hle h) (by omega)
  refine ⟨k, hPk.1, hPk.2, ?_⟩
  have hU0 : (0 : ℝ) < U := by exact_mod_cast (by omega : 0 < U)
  have h2k : (0 : ℝ) < 2 ^ k := by positivity
  simp only [P, not_and_or, not_le] at hk1
  rcases hk1 with h | h
  · have h' : (U : ℝ) < 2 * 2 ^ (k + 1) := by exact_mod_cast h
    rw [pow_succ] at h'
    rw [div_le_iff₀ h2k]
    have : (1 : ℝ) ≤ 4 * (1 / U + |η|) * 2 ^ k := by
      have : 1 / (U : ℝ) * (4 * 2 ^ k) > 1 := by
        rw [one_div, inv_mul_eq_div, gt_iff_lt, one_lt_div hU0]; linarith
      nlinarith [abs_nonneg η, h2k]
    linarith
  · rw [div_le_iff₀ h2k]
    rw [pow_succ] at h
    have : (1 : ℝ) / U * 2 ^ k ≥ 0 := by positivity
    nlinarith [abs_nonneg η, h2k]

lemma geom_two_le (k : ℕ) : ∑ j ∈ range (k + 1), (2 : ℝ) ^ j ≤ 2 * 2 ^ k := by
  induction k with
  | zero => simp
  | succ n ih => rw [sum_range_succ, pow_succ]; linarith

/-! ### Main theorem -/

theorem arc_lemma {C1 : ℝ} (hC1 : 0 ≤ C1) (hS : SelbergNode C1) (hG1 : GaussBound)
    (hG2 : GaussTrivial) (X U q : ℕ) [NeZero q] (hU : 2 ≤ U) (hUX : U ≤ X) (hqX : q ≤ X)
    (a : ℤ) (ha : Int.gcd a q = 1) (η : ℝ) (hη : |η| ≤ 1 / 2) :
    ∑ m ∈ range (4 * X + 1 + U),
        ‖Gw (Ioc X (4 * X)) (aSeq q a η) U m
          - ((ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ))
              * Gw (Ioc X (4 * X)) (tSeq η) U m‖ ^ 2
      ≤ (128 * π ^ 2 * C1 + 8) * q * X * U ^ 2 * (1 / U + |η|) * (Real.log (2 * X)) ^ 4 := by
  classical
  set s := Ioc X (4 * X) with hs_def
  set N := 4 * X + 1 with hN
  have hsN : s ⊆ range N := by
    intro n hn; simp only [hs_def, mem_Ioc] at hn; simp only [hN, mem_range]; omega
  have hq1 : 1 ≤ q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hX2 : 2 ≤ X := le_trans hU hUX
  set L := Real.log (2 * X) with hL
  have hL1 : 1 ≤ L := by
    have h4 : (4 : ℝ) ≤ 2 * X := by
      have : (2 : ℝ) ≤ X := by exact_mod_cast hX2
      linarith
    have : Real.log 4 ≤ L := Real.log_le_log (by norm_num) h4
    have h2 : (1 : ℝ) ≤ Real.log 4 :=
      (Real.le_log_iff_exp_le (by norm_num)).mpr (by have := Real.exp_one_lt_d9; linarith)
    linarith
  set c : ℂ := (ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ) with hc
  set midSeq : ℕ → ℂ := fun n => (q.totient : ℂ)⁻¹ * ∑ ψ : DirichletCharacter ℂ q,
      tau ψ * ψ (a : ZMod q) * (zSeq ψ n * tSeq η n) with hmid
  have hdec : ∀ n, aSeq q a η n = (c * tSeq η n + midSeq n) + piSeq q a η n := fun n => by
    have := decomp q hG2 a ha η n
    rw [this]
  have hG : ∀ m, Gw s (aSeq q a η) U m - c * Gw s (tSeq η) U m
      = Gw s midSeq U m + Gw s (piSeq q a η) U m := by
    intro m
    have h1 : Gw s (aSeq q a η) U m
        = Gw s (fun n => (c * tSeq η n + midSeq n) + piSeq q a η n) U m := by
      unfold Gw; exact sum_congr rfl (fun n _ => hdec n)
    rw [h1, Gw_add s (fun n => c * tSeq η n + midSeq n) (piSeq q a η) U m,
      Gw_add s (fun n => c * tSeq η n) midSeq U m, Gw_smul]
    ring
  have hsq : ∀ m, ‖Gw s (aSeq q a η) U m - c * Gw s (tSeq η) U m‖ ^ 2
      ≤ 2 * ‖Gw s midSeq U m‖ ^ 2 + 2 * ‖Gw s (piSeq q a η) U m‖ ^ 2 := by
    intro m; rw [hG m]
    have h1 := norm_add_le (Gw s midSeq U m) (Gw s (piSeq q a η) U m)
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    nlinarith [sq_nonneg (‖Gw s midSeq U m‖ - ‖Gw s (piSeq q a η) U m‖)]
  have hsplit : ∑ m ∈ range (N + U), ‖Gw s (aSeq q a η) U m - c * Gw s (tSeq η) U m‖ ^ 2
      ≤ 2 * Wsq s midSeq N U + 2 * Wsq s (piSeq q a η) N U := by
    calc _ ≤ ∑ m ∈ range (N + U),
          (2 * ‖Gw s midSeq U m‖ ^ 2 + 2 * ‖Gw s (piSeq q a η) U m‖ ^ 2) :=
          sum_le_sum (fun m _ => hsq m)
      _ = _ := by rw [sum_add_distrib, ← mul_sum, ← mul_sum]; rfl
  -- the `π` part
  have hpi : Wsq s (piSeq q a η) N U ≤ 4 * U * L ^ 2 := by
    refine le_trans (Wsq_le_l1 s N hsN _ U) ?_
    have h1 : ∑ n ∈ s, ‖piSeq q a η n‖ ≤ 2 * Real.log q := by
      simp_rw [norm_piSeq]; exact sum_pi_le X q hq1
    have h0 : 0 ≤ ∑ n ∈ s, ‖piSeq q a η n‖ := sum_nonneg (fun _ _ => norm_nonneg _)
    have hlq : Real.log q ≤ L := Real.log_le_log (by exact_mod_cast hq1)
      (by have : (q : ℝ) ≤ X := by exact_mod_cast hqX
          have : (0 : ℝ) ≤ X := by positivity
          linarith)
    have hlq0 : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq1)
    have h2 : (∑ n ∈ s, ‖piSeq q a η n‖) ^ 2 ≤ (2 * L) ^ 2 :=
      pow_le_pow_left₀ h0 (by linarith) 2
    have hU0 : (0 : ℝ) ≤ U := by positivity
    calc (U : ℝ) * (∑ n ∈ s, ‖piSeq q a η n‖) ^ 2 ≤ U * (2 * L) ^ 2 :=
          mul_le_mul_of_nonneg_left h2 hU0
      _ = 4 * U * L ^ 2 := by ring
  -- the middle part
  obtain ⟨k, hk1, hk2, hk3⟩ := exists_scale U hU η hη
  have hnd : (2 : ℝ) ^ k * nd η ≤ 1 := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) hk2
    simpa using nd_le_abs_sub η 0
  set B : ℝ := 64 * π ^ 2 * C1 * X * U ^ 2 * (1 / U + |η|) * L ^ 4 with hB
  have hZ : ∀ ψ : DirichletCharacter ℂ q,
      Wsq s (fun n => zSeq ψ n * tSeq η n) N U ≤ B := by
    intro ψ
    have hkd := window_kernel_domination s N hsN (zSeq ψ) hU η hk1 hnd
    have hj : ∀ j ∈ range (k + 1), Wsq s (zSeq ψ) N (2 ^ j) ≤ C1 * 2 ^ j * X * L ^ 4 := by
      intro j hj
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
      have h2j : 2 ^ j ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hjk
      have := hS X q hX2 hq1 hqX ψ (2 ^ j) (Nat.one_le_two_pow) (by omega)
      simpa using this
    have hsum : ∑ j ∈ range (k + 1), Wsq s (zSeq ψ) N (2 ^ j)
        ≤ C1 * X * L ^ 4 * (2 * 2 ^ k) := by
      calc _ ≤ ∑ j ∈ range (k + 1), C1 * X * L ^ 4 * (2 : ℝ) ^ j :=
            sum_le_sum (fun j hj' => le_of_le_of_eq (hj j hj') (by ring))
        _ = C1 * X * L ^ 4 * ∑ j ∈ range (k + 1), (2 : ℝ) ^ j := by rw [← mul_sum]
        _ ≤ _ := mul_le_mul_of_nonneg_left (geom_two_le k) (by positivity)
    have hU0 : (0 : ℝ) < U := by exact_mod_cast (by omega : 0 < U)
    have h2k : (0 : ℝ) < 2 ^ k := by positivity
    calc Wsq s (fun n => zSeq ψ n * tSeq η n) N U
        ≤ 8 * π ^ 2 * ((U : ℝ) / 2 ^ k) ^ 2 * ∑ j ∈ range (k + 1), Wsq s (zSeq ψ) N (2 ^ j) := hkd
      _ ≤ 8 * π ^ 2 * ((U : ℝ) / 2 ^ k) ^ 2 * (C1 * X * L ^ 4 * (2 * 2 ^ k)) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 16 * π ^ 2 * C1 * X * L ^ 4 * ((U : ℝ) ^ 2 / 2 ^ k) := by field_simp; ring
      _ ≤ 16 * π ^ 2 * C1 * X * L ^ 4 * (4 * (U : ℝ) ^ 2 * (1 / U + |η|)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          calc (U : ℝ) ^ 2 / 2 ^ k = (U : ℝ) ^ 2 * (1 / 2 ^ k) := by ring
            _ ≤ (U : ℝ) ^ 2 * (4 * (1 / U + |η|)) := mul_le_mul_of_nonneg_left hk3 (by positivity)
            _ = 4 * (U : ℝ) ^ 2 * (1 / U + |η|) := by ring
      _ = B := by simp only [hB]; ring
  have hΦ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq1
  have hcard : (Fintype.card (DirichletCharacter ℂ q) : ℝ) = q.totient := by
    have : Fintype.card (DirichletCharacter ℂ q) = q.totient := by
      rw [Fintype.card_eq_nat_card]
      exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
    exact_mod_cast this
  have hmidpt : ∀ m, ‖Gw s midSeq U m‖ ^ 2 ≤ ((q : ℝ) / q.totient) *
      ∑ ψ : DirichletCharacter ℂ q, ‖Gw s (fun n => zSeq ψ n * tSeq η n) U m‖ ^ 2 := by
    intro m
    set g : DirichletCharacter ℂ q → ℝ := fun ψ => ‖Gw s (fun n => zSeq ψ n * tSeq η n) U m‖ with hg
    have e1 : Gw s midSeq U m = (q.totient : ℂ)⁻¹ * ∑ ψ : DirichletCharacter ℂ q,
        (tau ψ * ψ (a : ZMod q)) * Gw s (fun n => zSeq ψ n * tSeq η n) U m := by
      simp only [hmid]
      rw [Gw_smul, Gw_sum]
      congr 1
      refine sum_congr rfl (fun ψ _ => ?_)
      rw [Gw_smul]
    have e2 : ‖Gw s midSeq U m‖ ≤ (q.totient : ℝ)⁻¹ * ∑ ψ : DirichletCharacter ℂ q, Real.sqrt q * g ψ := by
      rw [e1, norm_mul, norm_inv, Complex.norm_natCast]
      refine mul_le_mul_of_nonneg_left (norm_sum_le_of_le _ (fun ψ _ => ?_)) (by positivity)
      rw [norm_mul, norm_mul]
      calc ‖tau ψ‖ * ‖ψ (a : ZMod q)‖ * ‖Gw s (fun n => zSeq ψ n * tSeq η n) U m‖
          ≤ Real.sqrt q * 1 * g ψ := by
            gcongr
            · exact hG1 q ψ
            · exact DirichletCharacter.norm_le_one ψ _
      _ = Real.sqrt q * g ψ := by ring
    have e3 : (∑ ψ : DirichletCharacter ℂ q, Real.sqrt q * g ψ) ^ 2
        ≤ q * (q.totient * ∑ ψ : DirichletCharacter ℂ q, g ψ ^ 2) := by
      rw [← mul_sum, mul_pow, Real.sq_sqrt (by positivity)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (DirichletCharacter ℂ q))) (f := g)
      rwa [card_univ, hcard] at this
    have e4 := pow_le_pow_left₀ (norm_nonneg _) e2 2
    calc ‖Gw s midSeq U m‖ ^ 2 ≤ ((q.totient : ℝ)⁻¹ * ∑ ψ : DirichletCharacter ℂ q, Real.sqrt q * g ψ) ^ 2 := e4
      _ = ((q.totient : ℝ)⁻¹) ^ 2 * (∑ ψ : DirichletCharacter ℂ q, Real.sqrt q * g ψ) ^ 2 := by ring
      _ ≤ ((q.totient : ℝ)⁻¹) ^ 2 * (q * (q.totient * ∑ ψ : DirichletCharacter ℂ q, g ψ ^ 2)) :=
          mul_le_mul_of_nonneg_left e3 (by positivity)
      _ = ((q : ℝ) / q.totient) * ∑ ψ : DirichletCharacter ℂ q, g ψ ^ 2 := by
          field_simp
  have hmidsum : Wsq s midSeq N U ≤ q * B := by
    calc Wsq s midSeq N U = ∑ m ∈ range (N + U), ‖Gw s midSeq U m‖ ^ 2 := rfl
      _ ≤ ∑ m ∈ range (N + U), ((q : ℝ) / q.totient) *
            ∑ ψ : DirichletCharacter ℂ q, ‖Gw s (fun n => zSeq ψ n * tSeq η n) U m‖ ^ 2 :=
          sum_le_sum (fun m _ => hmidpt m)
      _ = ((q : ℝ) / q.totient) * ∑ ψ : DirichletCharacter ℂ q,
            Wsq s (fun n => zSeq ψ n * tSeq η n) N U := by
          rw [← mul_sum, sum_comm]; rfl
      _ ≤ ((q : ℝ) / q.totient) * ∑ _ψ : DirichletCharacter ℂ q, B :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun ψ _ => hZ ψ) (by positivity)
      _ = q * B := by rw [sum_const, card_univ, nsmul_eq_mul, hcard]; field_simp
  -- assembly
  have hUpos : (0 : ℝ) < U := by exact_mod_cast (by omega : 0 < U)
  have hqX1 : (1 : ℝ) ≤ (q : ℝ) * X := by
    have h1 : (1 : ℝ) ≤ q := by exact_mod_cast hq1
    have h2 : (1 : ℝ) ≤ X := by exact_mod_cast (by omega : 1 ≤ X)
    nlinarith
  have hL24 : L ^ 2 ≤ L ^ 4 := pow_le_pow_right₀ hL1 (by norm_num)
  have hUT : (U : ℝ) ≤ (U : ℝ) ^ 2 * (1 / U + |η|) := by
    have : (U : ℝ) ^ 2 * (1 / U) = U := by field_simp
    nlinarith [abs_nonneg η, sq_nonneg (U : ℝ), mul_nonneg (sq_nonneg (U : ℝ)) (abs_nonneg η)]
  have hpi2 : (U : ℝ) * L ^ 2 ≤ ((U : ℝ) ^ 2 * (1 / U + |η|)) * (((q : ℝ) * X) * L ^ 4) :=
    mul_le_mul hUT (le_trans hL24 (le_mul_of_one_le_left (by positivity) hqX1)) (by positivity)
      (by positivity)
  have hBq : 2 * ((q : ℝ) * B) = 128 * π ^ 2 * C1 * ((U : ℝ) ^ 2 * (1 / U + |η|) * (((q : ℝ) * X) * L ^ 4)) := by
    simp only [hB]; ring
  calc _ ≤ 2 * Wsq s midSeq N U + 2 * Wsq s (piSeq q a η) N U := hsplit
    _ ≤ 2 * (q * B) + 2 * (4 * U * L ^ 2) := by gcongr
    _ ≤ _ := by nlinarith [hpi2, hBq]

end Arc
end H4P.SpecD5.LMS
